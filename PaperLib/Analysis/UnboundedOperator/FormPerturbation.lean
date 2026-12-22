/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj

/-!
# KLMN Form Perturbation, Norm-Resolvent Form Convergence, and Trotter–Kato Unitary Dynamics

Reusable unbounded-operator perturbation, norm-resolvent form convergence, Trotter–Kato unitary
dynamics, and unitary-conjugation / scalar-shift theory on complex Hilbert spaces:

1. **Semibounded Kato Form Operators & the KLMN Theorem**: scalar-shift invariance under
   `shiftedForm`, self-adjointness and resolvent of semibounded closed forms, and the
   Kato–Lions–Lax–Milgram–Nelson (KLMN) theorem for relative form bound `a < 1`.
2. **Norm-Resolvent Convergence from Uniform Form Convergence**: sharp Hermitian polarization
   bound, exact variational resolvent-difference identities, quantitative `H →L[ℂ] V` and
   `H →L[ℂ] H` norm bounds, and general-filter norm-resolvent convergence.
3. **Resolvent-Point Transfer & the Trotter–Kato Theorem**: algebraic resolvent-difference
   factorization, strong/norm resolvent-point transfer from any common resolvent point `z₀`
   (including real shifts `-μ`) to nonreal `z`, and general-filter strong convergence of the
   bounded continuous functional calculus and `pvmUnitaryGroup`.
4. **Unitary Conjugation & Real Scalar Shifts**: strong resolvent / unitary-group convergence
   under strongly convergent unitary equivalences (`LinearPMap.conj`), unitary-group conjugation,
   and unitary-group phase factorization for `subScalar`.
5. **Non-vacuity witness** on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `MagneticSchrodinger`: `formOperator_shiftedForm_eq_subScalar`,
  `isSelfAdjoint_formOperator_of_semibounded`, `resolvent_formOperator_neg_of_shiftedForm_coercive`,
  `isSesqCoercive_shiftedForm_add_of_relFormBound`,
  `isSelfAdjoint_formOperator_add_of_relFormBound`,
  `isSelfAdjoint_formOperator_add_of_abs_re_le`, `norm_apply_le_of_hermitian_abs_re_le`,
  `inner_formInv_sub_eq`, `inner_formInv_shiftedForm_sub_eq`, `norm_formInvV_sub_le`,
  `norm_formInv_sub_le`, `norm_resolvent_formOperator_sub_le`,
  `tendsto_norm_resolvent_formOperator_of_form_bound`,
  `tendsto_norm_resolvent_formOperator_of_re_bound`.
* `LinearPMap`: `resolvent_sub_resolvent_factor`, `HasLowerBound.ofReal_mem_resolventSet`,
  `tendsto_resolvent_of_tendsto_resolvent_at`,
  `tendsto_norm_resolvent_of_tendsto_norm_resolvent_at`,
  `tendsto_integral_realSpectralPVM_of_tendsto_resolvent`,
  `tendsto_pvmUnitaryGroup_of_tendsto_resolvent`, `tendsto_pvmUnitaryGroup_of_tendsto_resolvent_at`,
  `tendsto_symm_of_tendsto_linearIsometryEquiv`,
  `tendsto_resolvent_unitaryConj`, `pvmUnitaryGroup_realSpectralPVM_unitaryConj`,
  `tendsto_pvmUnitaryGroup_unitaryConj`, `isSelfAdjoint_subScalar_ofReal`,
  `realSpectralPVM_subScalar_ofReal`, `pvmUnitaryGroup_realSpectralPVM_subScalar_ofReal`,
  `exists_klmn_trotterKato_euclideanSpace_witness`.
-/

public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate LinearPMap

/-! ### Section 1: Semibounded Kato Form Operators & the KLMN Perturbation Theorem -/

namespace MagneticSchrodinger

section SemiboundedFormOperator

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma re_inner_self_eq_norm_sq (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private lemma re_shiftedForm_self (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (μ : ℝ) (v : V) :
    (shiftedForm ι q μ v v).re = (q v v).re + μ * ‖ι v‖ ^ 2 := by
  rw [shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, re_inner_self_eq_norm_sq]

/-- Shifting a sesquilinear form successively adds the shift parameters. -/
@[simp] theorem shiftedForm_shiftedForm (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (μ₁ μ₂ : ℝ) :
    shiftedForm ι (shiftedForm ι q μ₁) μ₂ = shiftedForm ι q (μ₁ + μ₂) := by
  ext u v; simp only [shiftedForm_apply, Complex.ofReal_add]; ring

/-- Shifting a sesquilinear form by `0` returns the original form. -/
@[simp] theorem shiftedForm_zero (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) :
    shiftedForm ι q 0 = q := by ext u v; simp [shiftedForm_apply]

/-- Shifting `q` by `μ` leaves `formOperatorDomain` unchanged. -/
@[simp] theorem formOperatorDomain_shiftedForm (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (μ : ℝ) :
    formOperatorDomain ι (shiftedForm ι q μ) = formOperatorDomain ι q := by
  ext u; refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl, f, hf⟩; refine ⟨x, rfl, f - (μ : ℂ) • ι x, fun v ↦ ?_⟩
    rw [inner_sub_right, inner_smul_right]
    exact eq_sub_of_add_eq (by simpa only [shiftedForm_apply] using hf v)
  · rintro ⟨x, rfl, f, hf⟩
    exact ⟨x, rfl, f + (μ : ℂ) • ι x, fun v ↦ by
      rw [shiftedForm_apply, inner_add_right, inner_smul_right, hf v]⟩

/-- Shifting `q` by `μ` leaves the domain of `formOperator` unchanged. -/
@[simp] theorem formOperator_shiftedForm_domain {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (μ : ℝ) :
    (formOperator ι (shiftedForm ι q μ) hι_inj hι_dense).domain =
      (formOperator ι q hι_inj hι_dense).domain := formOperatorDomain_shiftedForm ι q μ

/-- **Scalar-shift identity for `formOperator`**: the Kato operator of `shiftedForm ι q μ` is
`(formOperator ι q).subScalar (-(μ : ℂ))`, i.e., `H_q + μ I` on the same domain. -/
theorem formOperator_shiftedForm_eq_subScalar {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (μ : ℝ) :
    formOperator ι (shiftedForm ι q μ) hι_inj hι_dense =
      (formOperator ι q hι_inj hι_dense).subScalar (-(μ : ℂ)) := by
  refine LinearPMap.ext ((formOperator_shiftedForm_domain hι_inj hι_dense μ).trans
    ((formOperator ι q hι_inj hι_dense).subScalar_domain (-(μ : ℂ))).symm) fun u hu₁ _ ↦ ?_
  obtain ⟨x, hx, hfx⟩ := exists_preimage_formOperator hι_inj hι_dense
    ⟨u, (formOperator_shiftedForm_domain hι_inj hι_dense μ) ▸ hu₁⟩
  rw [LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add]
  exact formOperator_apply_eq hι_inj hι_dense ⟨u, hu₁⟩ hx fun v ↦ by
    rw [shiftedForm_apply, inner_add_right, inner_smul_right, hfx v, hx]

/-- Recovering `formOperator ι q` from the Kato operator of `shiftedForm ι q μ`. -/
theorem formOperator_eq_subScalar_shiftedForm {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (μ : ℝ) :
    formOperator ι q hι_inj hι_dense =
      (formOperator ι (shiftedForm ι q μ) hι_inj hι_dense).subScalar (μ : ℂ) := by
  rw [formOperator_shiftedForm_eq_subScalar, LinearPMap.subScalar_subScalar, neg_add_cancel,
    LinearPMap.subScalar_zero]

/-- Increasing or rescaling the real shift preserves coercivity of `shiftedForm` whenever
`(q u u).re` has lower bound `γ * ‖ι u‖^2` and `-γ < μ`. -/
theorem isSesqCoercive_shiftedForm_of_semibounded {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {γ μ₀ μ : ℝ} (hq_lb : ∀ v : V, γ * ‖ι v‖ ^ 2 ≤ (q v v).re)
    (hq_coer : (shiftedForm ι q μ₀).IsSesqCoercive) (hμ : -γ < μ) :
    (shiftedForm ι q μ).IsSesqCoercive := by
  obtain ⟨α, hα, hcoer⟩ := hq_coer
  by_cases hle : μ₀ ≤ μ
  · refine ⟨α, hα, fun v ↦ ?_⟩; have h0 := hcoer v
    rw [RCLike.re_to_complex, re_shiftedForm_self] at h0 ⊢; nlinarith [sq_nonneg ‖ι v‖]
  · push Not at hle; have hden : 0 < μ₀ + γ := by linarith
    set θ : ℝ := (μ + γ) / (μ₀ + γ); have hθ_pos : 0 < θ := div_pos (by linarith) hden
    have hθ_lt : θ < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨θ * α, mul_pos hθ_pos hα, fun v ↦ ?_⟩
    have h0 := mul_le_mul_of_nonneg_left (hcoer v) hθ_pos.le
    rw [RCLike.re_to_complex, re_shiftedForm_self] at h0 ⊢
    nlinarith [mul_le_mul_of_nonneg_left (hq_lb v) (sub_nonneg.mpr hθ_lt.le),
      div_mul_cancel₀ (μ + γ) hden.ne']

/-- If `(shiftedForm ι q μ).IsSesqCoercive`, then `-formInv ι (shiftedForm ι q μ)` is the resolvent
of `formOperator ι q` at `-(μ : ℂ)`. -/
theorem isResolventAt_neg_formInv_shiftedForm [CompleteSpace V] {ι : V →L[ℂ] H}
    {q : V →L⋆[ℂ] V →L[ℂ] ℂ} (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {μ : ℝ}
    (hq_coer : (shiftedForm ι q μ).IsSesqCoercive) :
    LinearPMap.IsResolventAt (formOperator ι q hι_inj hι_dense) (-(μ : ℂ))
      (-formInv ι (shiftedForm ι q μ) (shiftedForm_herm hq_herm μ) hq_coer) := by
  set R := formInv ι (shiftedForm ι q μ) (shiftedForm_herm hq_herm μ) hq_coer
  have hmem_s (F : H) := formInv_mem_domain (shiftedForm_herm hq_herm μ) hq_coer hι_inj hι_dense F
  have hmem (F : H) : R F ∈ (formOperator ι q hι_inj hι_dense).domain :=
    (formOperator_shiftedForm_domain hι_inj hι_dense μ) ▸ hmem_s F
  have hshift (w : H) (hw_s : w ∈ (formOperator ι (shiftedForm ι q μ) hι_inj hι_dense).domain)
      (hw : w ∈ (formOperator ι q hι_inj hι_dense).domain) :
      formOperator ι (shiftedForm ι q μ) hι_inj hι_dense ⟨w, hw_s⟩ =
        formOperator ι q hι_inj hι_dense ⟨w, hw⟩ + (μ : ℂ) • w := by
    obtain ⟨x, hx, hfx⟩ := exists_preimage_formOperator hι_inj hι_dense ⟨w, hw⟩
    exact formOperator_apply_eq hι_inj hι_dense ⟨w, hw_s⟩ hx fun v ↦ by
      rw [shiftedForm_apply, inner_add_right, inner_smul_right, hfx v, hx]
  refine ⟨fun F ↦ (formOperator ι q hι_inj hι_dense).domain.neg_mem (hmem F), fun F ↦ ?_,
    fun u ↦ ?_⟩
  · have hneg : (⟨(-R) F, (formOperator ι q hι_inj hι_dense).domain.neg_mem (hmem F)⟩ :
        (formOperator ι q hι_inj hι_dense).domain) = -⟨R F, hmem F⟩ := Subtype.ext rfl
    rw [hneg, (formOperator ι q hι_inj hι_dense).map_neg, neg_apply, neg_smul, smul_neg, neg_neg,
      sub_neg_eq_add, add_comm]
    exact (hshift (R F) (hmem_s F) (hmem F)).symm.trans
      (formOperator_formInv (shiftedForm_herm hq_herm μ) hq_coer hι_inj hι_dense F)
  · set u' : (formOperator ι (shiftedForm ι q μ) hι_inj hι_dense).domain :=
      ⟨(u : H), (formOperator_shiftedForm_domain hι_inj hι_dense μ).symm ▸ u.property⟩
    rw [neg_apply, neg_smul, ← neg_add', map_neg, neg_neg, add_comm, ← hshift
        (u : H) u'.property u.property]
    exact formInv_formOperator (shiftedForm_herm hq_herm μ) hq_coer hι_inj hι_dense u'

/-- When `shiftedForm ι q μ` is coercive, `-(μ : ℂ)` lies in
`(formOperator ι q).continuousResolventSet`. -/
theorem neg_ofReal_mem_resolventSet_formOperator [CompleteSpace V] {ι : V →L[ℂ] H}
    {q : V →L⋆[ℂ] V →L[ℂ] ℂ} (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {μ : ℝ}
    (hq_coer : (shiftedForm ι q μ).IsSesqCoercive) :
    -(μ : ℂ) ∈ (formOperator ι q hι_inj hι_dense).continuousResolventSet :=
  (isResolventAt_neg_formInv_shiftedForm hι_inj hι_dense hq_herm hq_coer).mem_continuousResolventSet

/-- Explicit formula for the resolvent of a semibounded `formOperator` at `-(μ : ℂ)`. -/
theorem resolvent_formOperator_neg_of_shiftedForm_coercive [CompleteSpace V] {ι : V →L[ℂ] H}
    {q : V →L⋆[ℂ] V →L[ℂ] ℂ} (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (hq_herm : ∀ u v : V, conj (q u v) = q v u) {μ : ℝ}
    (hq_coer : (shiftedForm ι q μ).IsSesqCoercive) :
    (formOperator ι q hι_inj hι_dense).resolvent (-(μ : ℂ)) =
      -formInv ι (shiftedForm ι q μ) (shiftedForm_herm hq_herm μ) hq_coer :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_neg_formInv_shiftedForm hι_inj hι_dense hq_herm hq_coer)

/-- **Self-adjointness of semibounded Kato form operators**: if `q` is Hermitian and
`shiftedForm ι q μ` is coercive on `V`, then `formOperator ι q hι_inj hι_dense` is self-adjoint. -/
theorem isSelfAdjoint_formOperator_of_semibounded [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ} (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι) (hq_herm : ∀ u v : V, conj (q u v) = q v u) {μ : ℝ}
    (hq_coer : (shiftedForm ι q μ).IsSesqCoercive) :
    IsSelfAdjoint (formOperator ι q hι_inj hι_dense) := by
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul
    (formOperator_isFormalAdjoint hι_inj hι_dense hq_herm) (μ := -μ) fun F ↦ ?_
  have hres := isResolventAt_neg_formInv_shiftedForm hι_inj hι_dense hq_herm hq_coer
  refine ⟨⟨(-formInv ι (shiftedForm ι q μ) (shiftedForm_herm hq_herm μ) hq_coer) (-F),
    hres.mem_domain (-F)⟩, ?_⟩
  have h1 := congrArg Neg.neg (hres.smul_sub_apply (-F)); rw [neg_sub, neg_neg] at h1
  dsimp only; rwa [RCLike.ofReal_neg]

/-- Density of `dom(formOperator)` for any semibounded closed Hermitian form. -/
theorem dense_formOperator_domain_of_semibounded [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ} (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι) (hq_herm : ∀ u v : V, conj (q u v) = q v u) {μ : ℝ}
    (hq_coer : (shiftedForm ι q μ).IsSesqCoercive) :
    Dense ((formOperator ι q hι_inj hι_dense).domain : Set H) :=
  (isSelfAdjoint_formOperator_of_semibounded hι_inj hι_dense hq_herm hq_coer).dense_domain

end SemiboundedFormOperator

/-! #### Kato–Lions–Lax–Milgram–Nelson (KLMN) Theorem -/

section KLMN

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma hermitian_add {q₀ b : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq₀ : ∀ u v : V, conj (q₀ u v) = q₀ v u) (hb : ∀ u v : V, conj (b u v) = b v u)
    (u v : V) : conj ((q₀ + b) u v) = (q₀ + b) v u := by simp only [add_apply, map_add, hq₀, hb]

/-- **KLMN lower bound**: if `γ * ‖ι v‖^2 ≤ (q₀ v v).re` and
`|(b v v).re| ≤ a * ((q₀ v v).re - γ * ‖ι v‖^2) + c * ‖ι v‖^2` with `a ≤ 1`, then
`(γ - c) * ‖ι v‖^2 ≤ ((q₀ + b) v v).re`. -/
theorem re_add_ge_of_relFormBound {ι : V →L[ℂ] H} {q₀ b : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {γ a c : ℝ} (hq₀_lb : ∀ v : V, γ * ‖ι v‖ ^ 2 ≤ (q₀ v v).re) (ha_le : a ≤ 1)
    (hb_bd : ∀ v : V, |(b v v).re| ≤ a * ((q₀ v v).re - γ * ‖ι v‖ ^ 2) + c * ‖ι v‖ ^ 2)
    (v : V) : (γ - c) * ‖ι v‖ ^ 2 ≤ ((q₀ + b) v v).re := by
  simp only [add_apply, Complex.add_re]
  nlinarith [neg_abs_le (b v v).re, hb_bd v,
    mul_nonneg (sub_nonneg.mpr ha_le) (sub_nonneg.mpr (hq₀_lb v))]

/-- **KLMN lower bound (unshifted form)**: if `γ * ‖ι v‖^2 ≤ (q₀ v v).re` and
`|(b v v).re| ≤ a * (q₀ v v).re + c * ‖ι v‖^2` with `a ≤ 1`, then
`((1 - a) * γ - c) * ‖ι v‖^2 ≤ ((q₀ + b) v v).re`. -/
theorem re_add_ge_of_abs_re_le {ι : V →L[ℂ] H} {q₀ b : V →L⋆[ℂ] V →L[ℂ] ℂ}
    {γ a c : ℝ} (hq₀_lb : ∀ v : V, γ * ‖ι v‖ ^ 2 ≤ (q₀ v v).re) (ha_le : a ≤ 1)
    (hb_bd : ∀ v : V, |(b v v).re| ≤ a * (q₀ v v).re + c * ‖ι v‖ ^ 2)
    (v : V) : ((1 - a) * γ - c) * ‖ι v‖ ^ 2 ≤ ((q₀ + b) v v).re := by
  simp only [add_apply, Complex.add_re]
  nlinarith [neg_abs_le (b v v).re, hb_bd v,
    mul_le_mul_of_nonneg_left (hq₀_lb v) (sub_nonneg.mpr ha_le)]

/-- **KLMN coercivity of the shifted perturbed form**: if `shiftedForm ι q₀ μ` is coercive on `V`
and `b` has relative form bound `a < 1`, then `shiftedForm ι (q₀ + b) μ'` is coercive on `V` for
every `μ' ≥ (1 - a) * μ - a * γ + c`. -/
theorem isSesqCoercive_shiftedForm_add_of_relFormBound {ι : V →L[ℂ] H}
    {q₀ b : V →L⋆[ℂ] V →L[ℂ] ℂ} {γ μ a c μ' : ℝ}
    (hq₀_coer : (shiftedForm ι q₀ μ).IsSesqCoercive) (ha_lt : a < 1)
    (hb_bd : ∀ v : V, |(b v v).re| ≤ a * ((q₀ v v).re - γ * ‖ι v‖ ^ 2) + c * ‖ι v‖ ^ 2)
    (hμ' : (1 - a) * μ - a * γ + c ≤ μ') :
    (shiftedForm ι (q₀ + b) μ').IsSesqCoercive := by
  obtain ⟨α, hα, hcoer⟩ := hq₀_coer
  refine ⟨(1 - a) * α, mul_pos (sub_pos.mpr ha_lt) hα, fun v ↦ ?_⟩
  have h0 := mul_le_mul_of_nonneg_left (hcoer v) (sub_nonneg.mpr ha_lt.le)
  rw [RCLike.re_to_complex, re_shiftedForm_self] at h0 ⊢
  simp only [add_apply, Complex.add_re]
  nlinarith [neg_abs_le (b v v).re, hb_bd v, mul_le_mul_of_nonneg_right hμ' (sq_nonneg ‖ι v‖)]

/-- **KLMN coercivity (unshifted bound)**: if `shiftedForm ι q₀ μ` is coercive on `V` and
`|(b v v).re| ≤ a * (q₀ v v).re + c * ‖ι v‖^2` with `a < 1`, then `shiftedForm ι (q₀ + b) μ'` is
coercive for every `μ' ≥ (1 - a) * μ + c`. -/
theorem isSesqCoercive_shiftedForm_add_of_abs_re_le {ι : V →L[ℂ] H}
    {q₀ b : V →L⋆[ℂ] V →L[ℂ] ℂ} {μ a c μ' : ℝ}
    (hq₀_coer : (shiftedForm ι q₀ μ).IsSesqCoercive) (ha_lt : a < 1)
    (hb_bd : ∀ v : V, |(b v v).re| ≤ a * (q₀ v v).re + c * ‖ι v‖ ^ 2)
    (hμ' : (1 - a) * μ + c ≤ μ') : (shiftedForm ι (q₀ + b) μ').IsSesqCoercive :=
  isSesqCoercive_shiftedForm_add_of_relFormBound (γ := 0) hq₀_coer ha_lt
    (fun v ↦ by simpa using hb_bd v) (by linarith)

/-- **KLMN Theorem (Kato–Lions–Lax–Milgram–Nelson)**: let `q₀` be a closed semibounded Hermitian
form with lower bound `γ` and coercive shift `shiftedForm ι q₀ μ`, and let `b` be a Hermitian form
on `V` satisfying `|(b v v).re| ≤ a * ((q₀ v v).re - γ * ‖ι v‖^2) + c * ‖ι v‖^2` with `a < 1`.
Then `formOperator ι (q₀ + b) hι_inj hι_dense` is self-adjoint with lower bound `γ - c`. -/
theorem isSelfAdjoint_formOperator_add_of_relFormBound [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℂ] H} {q₀ b : V →L⋆[ℂ] V →L[ℂ] ℂ} (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι) (hq₀_herm : ∀ u v : V, conj (q₀ u v) = q₀ v u)
    (hb_herm : ∀ u v : V, conj (b u v) = b v u) {γ μ a c : ℝ}
    (hq₀_lb : ∀ v : V, γ * ‖ι v‖ ^ 2 ≤ (q₀ v v).re)
    (hq₀_coer : (shiftedForm ι q₀ μ).IsSesqCoercive) (ha_lt : a < 1)
    (hb_bd : ∀ v : V, |(b v v).re| ≤ a * ((q₀ v v).re - γ * ‖ι v‖ ^ 2) + c * ‖ι v‖ ^ 2) :
    IsSelfAdjoint (formOperator ι (q₀ + b) hι_inj hι_dense) ∧
      (formOperator ι (q₀ + b) hι_inj hι_dense).HasLowerBound (γ - c) :=
  ⟨isSelfAdjoint_formOperator_of_semibounded hι_inj hι_dense (hermitian_add hq₀_herm hb_herm)
      (isSesqCoercive_shiftedForm_add_of_relFormBound hq₀_coer ha_lt hb_bd le_rfl),
    formOperator_hasLowerBound hι_inj hι_dense (re_add_ge_of_relFormBound hq₀_lb ha_lt.le hb_bd)⟩

/-- **KLMN Theorem (unshifted form bound)**: if `γ * ‖ι v‖^2 ≤ (q₀ v v).re`,
`(shiftedForm ι q₀ μ).IsSesqCoercive`, and `|(b v v).re| ≤ a * (q₀ v v).re + c * ‖ι v‖^2` with
`a < 1`, then `formOperator ι (q₀ + b) hι_inj hι_dense` is self-adjoint with lower bound
`(1 - a) * γ - c`. -/
theorem isSelfAdjoint_formOperator_add_of_abs_re_le [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℂ] H} {q₀ b : V →L⋆[ℂ] V →L[ℂ] ℂ} (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι) (hq₀_herm : ∀ u v : V, conj (q₀ u v) = q₀ v u)
    (hb_herm : ∀ u v : V, conj (b u v) = b v u) {γ μ a c : ℝ}
    (hq₀_lb : ∀ v : V, γ * ‖ι v‖ ^ 2 ≤ (q₀ v v).re)
    (hq₀_coer : (shiftedForm ι q₀ μ).IsSesqCoercive) (ha_lt : a < 1)
    (hb_bd : ∀ v : V, |(b v v).re| ≤ a * (q₀ v v).re + c * ‖ι v‖ ^ 2) :
    IsSelfAdjoint (formOperator ι (q₀ + b) hι_inj hι_dense) ∧
      (formOperator ι (q₀ + b) hι_inj hι_dense).HasLowerBound ((1 - a) * γ - c) :=
  ⟨isSelfAdjoint_formOperator_of_semibounded hι_inj hι_dense (hermitian_add hq₀_herm hb_herm)
      (isSesqCoercive_shiftedForm_add_of_abs_re_le hq₀_coer ha_lt hb_bd le_rfl),
    formOperator_hasLowerBound hι_inj hι_dense (re_add_ge_of_abs_re_le hq₀_lb ha_lt.le hb_bd)⟩

end KLMN

/-! ### Section 2: Norm-Resolvent Convergence from Uniform Form Convergence -/

section FormConvergence

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Sharp polarization bound for Hermitian sesquilinear forms**: if `d` is Hermitian on a complex
inner product space `V` and `|(d v v).re| ≤ C * ‖v‖^2` for all `v : V`, then
`‖d u v‖ ≤ C * ‖u‖ * ‖v‖` for all `u, v : V`. -/
theorem norm_apply_le_of_hermitian_abs_re_le {d : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hd_herm : ∀ u v : V, conj (d u v) = d v u) {C : ℝ} (hC : 0 ≤ C)
    (hd_diag : ∀ v : V, |(d v v).re| ≤ C * ‖v‖ ^ 2) (u v : V) :
    ‖d u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  by_cases hu : ‖u‖ = 0; · rw [norm_eq_zero.mp hu]; simp
  by_cases hv : ‖v‖ = 0; · rw [norm_eq_zero.mp hv]; simp
  by_cases hduv : d u v = 0; · rw [hduv, norm_zero]; positivity
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hduv_pos : 0 < ‖d u v‖ := norm_pos_iff.mpr hduv
  set u' : V := ((‖u‖ : ℂ)⁻¹) • u; set ω : ℂ := conj (d u v) / (‖d u v‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hduv_pos.le,
      div_self hduv_pos.ne']
  set v' : V := (ω * (‖v‖ : ℂ)⁻¹) • v
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
      inv_mul_cancel₀ hu_pos.ne']
  have hv'_norm : ‖v'‖ = 1 := by
    rw [norm_smul, norm_mul, hω_norm, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  have hval : d u' v' = ((‖d u v‖ / (‖u‖ * ‖v‖) : ℝ) : ℂ) := by
    simp only [u', v', map_smulₛₗ, smul_apply, RingHom.id_apply, smul_eq_mul,
      map_inv₀, Complex.conj_ofReal, ω, Complex.ofReal_div, Complex.ofReal_mul]
    have hne_d : (‖d u v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hduv_pos.ne'
    have hne_u : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hne_v : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
    calc (conj (d u v) / (‖d u v‖ : ℂ) * (‖v‖ : ℂ)⁻¹) * ((‖u‖ : ℂ)⁻¹ * d u v)
        = (conj (d u v) * d u v) / ((‖d u v‖ : ℂ) * (‖u‖ : ℂ) * (‖v‖ : ℂ)) := by
            field_simp [hne_d, hne_u, hne_v]
      _ = (‖d u v‖ : ℂ) / ((‖u‖ : ℂ) * (‖v‖ : ℂ)) := by
            rw [Complex.conj_mul' (d u v)]; field_simp [hne_d, hne_u, hne_v]
  have hpol : 4 * (d u' v').re = (d (u' + v') (u' + v')).re - (d (u' - v') (u' - v')).re := by
    have hsym : (d u' v' + d v' u').re = 2 * (d u' v').re := by
      rw [← hd_herm u' v', Complex.add_re, Complex.conj_re]; ring
    rw [show d (u' + v') (u' + v') = d u' u' + (d u' v' + d v' u') + d v' v' by
        simp only [map_add, add_apply]; ring,
      show d (u' - v') (u' - v') = d u' u' - (d u' v' + d v' u') + d v' v' by
        simp only [map_sub, sub_apply]; ring]
    simp only [Complex.add_re, Complex.sub_re, hsym]; ring
  have hp := parallelogram_law_with_norm ℂ u' v'; rw [hu'_norm, hv'_norm] at hp
  have h4le : 4 * (d u' v').re ≤ 4 * C := by
    nlinarith [le_abs_self (d (u' + v') (u' + v')).re, neg_abs_le (d (u' - v') (u' - v')).re,
      hd_diag (u' + v'), hd_diag (u' - v')]
  rw [hval, Complex.ofReal_re] at h4le; rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos hu_pos hv_pos)).mp (by linarith)

section CompleteV

variable [CompleteSpace V]

/-- **Exact variational resolvent-difference identity**: for coercive Hermitian forms `q₁, q₂`,
`⟪F, (formInv q₁ - formInv q₂) G⟫_ℂ = q₂ (formInvV q₁ F) (formInvV q₂ G) -
q₁ (formInvV q₁ F) (formInvV q₂ G)`. -/
theorem inner_formInv_sub_eq {ι : V →L[ℂ] H} {q₁ q₂ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq₁_herm : ∀ u v : V, conj (q₁ u v) = q₁ v u) (hq₁_coer : q₁.IsSesqCoercive)
    (hq₂_herm : ∀ u v : V, conj (q₂ u v) = q₂ v u) (hq₂_coer : q₂.IsSesqCoercive) (F G : H) :
    ⟪F, (formInv ι q₁ hq₁_herm hq₁_coer - formInv ι q₂ hq₂_herm hq₂_coer) G⟫_ℂ =
      q₂ (formInvV ι q₁ hq₁_herm hq₁_coer F) (formInvV ι q₂ hq₂_herm hq₂_coer G) -
        q₁ (formInvV ι q₁ hq₁_herm hq₁_coer F) (formInvV ι q₂ hq₂_herm hq₂_coer G) := by
  set u₁ := formInvV ι q₁ hq₁_herm hq₁_coer F; set u₂ := formInvV ι q₂ hq₂_herm hq₂_coer G
  rw [sub_apply, inner_sub_right]
  have h1 : ⟪F, formInv ι q₁ hq₁_herm hq₁_coer G⟫_ℂ = q₂ u₁ u₂ := by
    rw [← inner_conj_symm, formInv_apply, ← apply_formInvV hq₁_herm hq₁_coer F, hq₁_herm,
      apply_formInvV hq₁_herm hq₁_coer G u₁, ← apply_formInvV hq₂_herm hq₂_coer G u₁]
  have h2 : ⟪F, formInv ι q₂ hq₂_herm hq₂_coer G⟫_ℂ = q₁ u₁ u₂ := by
    rw [← inner_conj_symm, formInv_apply, ← apply_formInvV hq₁_herm hq₁_coer F u₂, hq₁_herm]
  rw [h1, h2]

/-- Variational resolvent-difference identity for `shiftedForm ι q₁ μ` and `shiftedForm ι q₂ μ`. -/
theorem inner_formInv_shiftedForm_sub_eq {ι : V →L[ℂ] H} {q₁ q₂ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq₁_herm : ∀ u v : V, conj (q₁ u v) = q₁ v u) (hq₂_herm : ∀ u v : V, conj (q₂ u v) = q₂ v u)
    {μ : ℝ} (hq₁_coer : (shiftedForm ι q₁ μ).IsSesqCoercive)
    (hq₂_coer : (shiftedForm ι q₂ μ).IsSesqCoercive) (F G : H) :
    ⟪F, (formInv ι (shiftedForm ι q₁ μ) (shiftedForm_herm hq₁_herm μ) hq₁_coer -
        formInv ι (shiftedForm ι q₂ μ) (shiftedForm_herm hq₂_herm μ) hq₂_coer) G⟫_ℂ =
      q₂ (formInvV ι (shiftedForm ι q₁ μ) (shiftedForm_herm hq₁_herm μ) hq₁_coer F)
          (formInvV ι (shiftedForm ι q₂ μ) (shiftedForm_herm hq₂_herm μ) hq₂_coer G) -
        q₁ (formInvV ι (shiftedForm ι q₁ μ) (shiftedForm_herm hq₁_herm μ) hq₁_coer F)
          (formInvV ι (shiftedForm ι q₂ μ) (shiftedForm_herm hq₂_herm μ) hq₂_coer G) := by
  rw [inner_formInv_sub_eq, shiftedForm_apply, shiftedForm_apply]; ring

/-- **Quantitative `H →L[ℂ] V` norm bound between variational inverses**: if `q₁, q₂` are coercive
with constant `α > 0` and `‖q₁ u v - q₂ u v‖ ≤ c * ‖u‖ * ‖v‖`, then
`‖formInvV q₁ - formInvV q₂‖ ≤ (c / α ^ 2) * ‖ι‖`. -/
theorem norm_formInvV_sub_le {ι : V →L[ℂ] H} {q₁ q₂ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq₁_herm : ∀ u v : V, conj (q₁ u v) = q₁ v u) (hq₁_coer : q₁.IsSesqCoercive)
    (hq₂_herm : ∀ u v : V, conj (q₂ u v) = q₂ v u) (hq₂_coer : q₂.IsSesqCoercive)
    {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (hq₁_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (q₁ v v).re) (hq₂_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (q₂ v v).re)
    (hdiff : ∀ u v : V, ‖q₁ u v - q₂ u v‖ ≤ c * ‖u‖ * ‖v‖) :
    ‖formInvV ι q₁ hq₁_herm hq₁_coer - formInvV ι q₂ hq₂_herm hq₂_coer‖ ≤ (c / α ^ 2) * ‖ι‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  set u₁ := formInvV ι q₁ hq₁_herm hq₁_coer F; set u₂ := formInvV ι q₂ hq₂_herm hq₂_coer F
  set w := u₁ - u₂
  have hsq : α * ‖w‖ ^ 2 ≤ c * ‖w‖ * ‖u₂‖ := (hq₁_α w).trans <| (Complex.re_le_norm _).trans <| by
    rw [show q₁ w w = q₁ w u₁ - q₁ w u₂ from map_sub (q₁ w) u₁ u₂,
      apply_formInvV hq₁_herm hq₁_coer F w, ← apply_formInvV hq₂_herm hq₂_coer F w, norm_sub_rev]
    exact hdiff w u₂
  have hu₂ : ‖u₂‖ ≤ α⁻¹ * ‖ι‖ * ‖F‖ := (ContinuousLinearMap.le_opNorm _ F).trans
    (mul_le_mul_of_nonneg_right (norm_formInvV_le hq₂_herm hq₂_coer hα hq₂_α) (norm_nonneg F))
  change ‖w‖ ≤ (c / α ^ 2) * ‖ι‖ * ‖F‖
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0]; positivity
  · exact ((le_inv_mul_iff₀ hα).mpr ((by nlinarith : α * ‖w‖ ≤ c * ‖u₂‖).trans
      (mul_le_mul_of_nonneg_left hu₂ hc))).trans_eq (by rw [div_eq_mul_inv, sq, mul_inv]; ring)

/-- **Quantitative `H →L[ℂ] H` norm bound between bounded form inverses**: under uniform coercivity
`α > 0` and `‖q₁ u v - q₂ u v‖ ≤ c * ‖u‖ * ‖v‖`,
`‖formInv q₁ - formInv q₂‖ ≤ (c / α ^ 2) * ‖ι‖ ^ 2`. -/
theorem norm_formInv_sub_le {ι : V →L[ℂ] H} {q₁ q₂ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq₁_herm : ∀ u v : V, conj (q₁ u v) = q₁ v u) (hq₁_coer : q₁.IsSesqCoercive)
    (hq₂_herm : ∀ u v : V, conj (q₂ u v) = q₂ v u) (hq₂_coer : q₂.IsSesqCoercive)
    {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (hq₁_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (q₁ v v).re) (hq₂_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (q₂ v v).re)
    (hdiff : ∀ u v : V, ‖q₁ u v - q₂ u v‖ ≤ c * ‖u‖ * ‖v‖) :
    ‖formInv ι q₁ hq₁_herm hq₁_coer - formInv ι q₂ hq₂_herm hq₂_coer‖ ≤
      (c / α ^ 2) * ‖ι‖ ^ 2 := by
  rw [show formInv ι q₁ hq₁_herm hq₁_coer - formInv ι q₂ hq₂_herm hq₂_coer =
      ι.comp (formInvV ι q₁ hq₁_herm hq₁_coer - formInvV ι q₂ hq₂_herm hq₂_coer) by
    ext G; simp [formInv_apply]]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul_of_nonneg_left
      (norm_formInvV_sub_le hq₁_herm hq₁_coer hq₂_herm hq₂_coer hα hc hq₁_α hq₂_α hdiff)
      (norm_nonneg ι)).trans_eq (by ring)

/-- **Norm-resolvent bound from form difference (Griesemer–Wünsch estimate)**: for Hermitian forms
`q₁, q₂` whose `μ`-shifts satisfy `α * ‖v‖^2 ≤ (shiftedForm ι q_k μ v v).re` (`α > 0`) and
`‖q₁ u v - q₂ u v‖ ≤ c * ‖u‖ * ‖v‖`, `‖R₁(-μ) - R₂(-μ)‖ ≤ (c / α ^ 2) * ‖ι‖ ^ 2`. -/
theorem norm_resolvent_formOperator_sub_le {ι : V →L[ℂ] H} {q₁ q₂ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (hq₁_herm : ∀ u v : V, conj (q₁ u v) = q₁ v u) (hq₂_herm : ∀ u v : V, conj (q₂ u v) = q₂ v u)
    {μ α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (hq₁_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (shiftedForm ι q₁ μ v v).re)
    (hq₂_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (shiftedForm ι q₂ μ v v).re)
    (hdiff : ∀ u v : V, ‖q₁ u v - q₂ u v‖ ≤ c * ‖u‖ * ‖v‖) :
    ‖(formOperator ι q₁ hι_inj hι_dense).resolvent (-(μ : ℂ)) -
        (formOperator ι q₂ hι_inj hι_dense).resolvent (-(μ : ℂ))‖ ≤ (c / α ^ 2) * ‖ι‖ ^ 2 := by
  have hc₁ : (shiftedForm ι q₁ μ).IsSesqCoercive := ⟨α, hα, hq₁_α⟩
  have hc₂ : (shiftedForm ι q₂ μ).IsSesqCoercive := ⟨α, hα, hq₂_α⟩
  rw [resolvent_formOperator_neg_of_shiftedForm_coercive hι_inj hι_dense hq₁_herm hc₁,
    resolvent_formOperator_neg_of_shiftedForm_coercive hι_inj hι_dense hq₂_herm hc₂,
    neg_sub_neg, norm_sub_rev]
  exact norm_formInv_sub_le (shiftedForm_herm hq₁_herm μ) hc₁ (shiftedForm_herm hq₂_herm μ) hc₂
    hα hc hq₁_α hq₂_α fun u v ↦ by
      simpa only [shiftedForm_apply, add_sub_add_right_eq_sub] using hdiff u v

private lemma tendsto_zero_of_le_max_div_mul {β : Type*} {l : Filter β}
    {f c : β → ℝ} (α M : ℝ) (hf_nn : ∀ i, 0 ≤ f i) (hc_lim : Tendsto c l (𝓝 0))
    (hle : ∀ᶠ i in l, f i ≤ (max (c i) 0 / α ^ 2) * M) : Tendsto f l (𝓝 0) :=
  have hmax : Tendsto (fun i ↦ max (c i) 0) l (𝓝 0) := by
    simpa only [max_self] using hc_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
  squeeze_zero' (Eventually.of_forall hf_nn) hle
    (by simpa using (hmax.div_const (α ^ 2)).mul_const M)

/-- **General-filter `H →L[ℂ] V` norm convergence of `formInvV`** from uniform coercivity and
vanishing sesquilinear form error `c i → 0`. -/
theorem tendsto_norm_formInvV_sub_of_form_bound {β : Type*} {l : Filter β} {ι : V →L[ℂ] H}
    {q : β → V →L⋆[ℂ] V →L[ℂ] ℂ} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq_herm : ∀ i u v, conj (q i u v) = q i v u) (hq_coer : ∀ i, (q i).IsSesqCoercive)
    (hq₀_herm : ∀ u v, conj (q₀ u v) = q₀ v u) (hq₀_coer : q₀.IsSesqCoercive)
    {α : ℝ} (hα : 0 < α) (hq_α : ∀ᶠ i in l, ∀ v : V, α * ‖v‖ ^ 2 ≤ (q i v v).re)
    (hq₀_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (q₀ v v).re) {c : β → ℝ} (hc_lim : Tendsto c l (𝓝 0))
    (hdiff : ∀ᶠ i in l, ∀ u v : V, ‖q i u v - q₀ u v‖ ≤ c i * ‖u‖ * ‖v‖) :
    Tendsto (fun i ↦ ‖formInvV ι (q i) (hq_herm i) (hq_coer i) -
      formInvV ι q₀ hq₀_herm hq₀_coer‖) l (𝓝 0) := by
  refine tendsto_zero_of_le_max_div_mul α ‖ι‖ (fun _ ↦ norm_nonneg _) hc_lim ?_
  filter_upwards [hq_α, hdiff] with i hi_α hi_diff
  exact norm_formInvV_sub_le (hq_herm i) (hq_coer i) hq₀_herm hq₀_coer hα (le_max_right _ _)
    hi_α hq₀_α fun u v ↦ (hi_diff u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
        (norm_nonneg v))

/-- Strong convergence in `V` of `formInvV (q i) F → formInvV q₀ F` along an arbitrary filter. -/
theorem tendsto_formInvV_of_form_bound {β : Type*} {l : Filter β} {ι : V →L[ℂ] H}
    {q : β → V →L⋆[ℂ] V →L[ℂ] ℂ} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq_herm : ∀ i u v, conj (q i u v) = q i v u) (hq_coer : ∀ i, (q i).IsSesqCoercive)
    (hq₀_herm : ∀ u v, conj (q₀ u v) = q₀ v u) (hq₀_coer : q₀.IsSesqCoercive)
    {α : ℝ} (hα : 0 < α) (hq_α : ∀ᶠ i in l, ∀ v : V, α * ‖v‖ ^ 2 ≤ (q i v v).re)
    (hq₀_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (q₀ v v).re) {c : β → ℝ} (hc_lim : Tendsto c l (𝓝 0))
    (hdiff : ∀ᶠ i in l, ∀ u v : V, ‖q i u v - q₀ u v‖ ≤ c i * ‖u‖ * ‖v‖) (F : H) :
    Tendsto (fun i ↦ formInvV ι (q i) (hq_herm i) (hq_coer i) F) l
      (𝓝 (formInvV ι q₀ hq₀_herm hq₀_coer F)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm := (tendsto_norm_formInvV_sub_of_form_bound (ι := ι) hq_herm hq_coer hq₀_herm
    hq₀_coer hα hq_α hq₀_α hc_lim hdiff).mul_const ‖F‖; rw [zero_mul] at hnorm
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hnorm
  simpa only [sub_apply] using
    (formInvV ι (q i) (hq_herm i) (hq_coer i) - formInvV ι q₀ hq₀_herm hq₀_coer).le_opNorm F

/-- **General-filter operator-norm convergence of `formInv`** from uniform coercivity and vanishing
form error `c i → 0`. -/
theorem tendsto_norm_formInv_sub_of_form_bound {β : Type*} {l : Filter β} {ι : V →L[ℂ] H}
    {q : β → V →L⋆[ℂ] V →L[ℂ] ℂ} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hq_herm : ∀ i u v, conj (q i u v) = q i v u) (hq_coer : ∀ i, (q i).IsSesqCoercive)
    (hq₀_herm : ∀ u v, conj (q₀ u v) = q₀ v u) (hq₀_coer : q₀.IsSesqCoercive)
    {α : ℝ} (hα : 0 < α) (hq_α : ∀ᶠ i in l, ∀ v : V, α * ‖v‖ ^ 2 ≤ (q i v v).re)
    (hq₀_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (q₀ v v).re) {c : β → ℝ} (hc_lim : Tendsto c l (𝓝 0))
    (hdiff : ∀ᶠ i in l, ∀ u v : V, ‖q i u v - q₀ u v‖ ≤ c i * ‖u‖ * ‖v‖) :
    Tendsto (fun i ↦ ‖formInv ι (q i) (hq_herm i) (hq_coer i) -
      formInv ι q₀ hq₀_herm hq₀_coer‖) l (𝓝 0) := by
  refine tendsto_zero_of_le_max_div_mul α (‖ι‖ ^ 2) (fun _ ↦ norm_nonneg _) hc_lim ?_
  filter_upwards [hq_α, hdiff] with i hi_α hi_diff
  exact norm_formInv_sub_le (hq_herm i) (hq_coer i) hq₀_herm hq₀_coer hα (le_max_right _ _)
    hi_α hq₀_α fun u v ↦ (hi_diff u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
        (norm_nonneg v))

/-- **Norm-Resolvent Convergence from Uniform Form Convergence (Griesemer–Wünsch Theorem)**:
along any filter `l` (such as `atTop` on `ℕ` or `ℝ`), if Hermitian forms `q i` and `q₀` are
uniformly coercive at shift `μ` (`α * ‖v‖^2 ≤ (shiftedForm ι (q i) μ v v).re` with `α > 0`) and
`‖q i u v - q₀ u v‖ ≤ c i * ‖u‖ * ‖v‖` with `c i → 0`, then the resolvents of `formOperator` at
`-(μ : ℂ)` converge in operator norm. -/
theorem tendsto_norm_resolvent_formOperator_of_form_bound {β : Type*} {l : Filter β} {ι : V →L[ℂ] H}
    {q : β → V →L⋆[ℂ] V →L[ℂ] ℂ} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (hq_herm : ∀ i u v, conj (q i u v) = q i v u) (hq₀_herm : ∀ u v, conj (q₀ u v) = q₀ v u)
    {μ α : ℝ} (hα : 0 < α)
    (hq_α : ∀ᶠ i in l, ∀ v : V, α * ‖v‖ ^ 2 ≤ (shiftedForm ι (q i) μ v v).re)
    (hq₀_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (shiftedForm ι q₀ μ v v).re)
    {c : β → ℝ} (hc_lim : Tendsto c l (𝓝 0))
    (hdiff : ∀ᶠ i in l, ∀ u v : V, ‖q i u v - q₀ u v‖ ≤ c i * ‖u‖ * ‖v‖) :
    Tendsto (fun i ↦ ‖(formOperator ι (q i) hι_inj hι_dense).resolvent (-(μ : ℂ)) -
      (formOperator ι q₀ hι_inj hι_dense).resolvent (-(μ : ℂ))‖) l (𝓝 0) := by
  refine tendsto_zero_of_le_max_div_mul α (‖ι‖ ^ 2) (fun _ ↦ norm_nonneg _) hc_lim ?_
  filter_upwards [hq_α, hdiff] with i hi_α hi_diff
  exact norm_resolvent_formOperator_sub_le hι_inj hι_dense (hq_herm i) hq₀_herm hα
    (le_max_right _ _) hi_α hq₀_α fun u v ↦ (hi_diff u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
        (norm_nonneg v))

/-- Quadratic-form version of `tendsto_norm_resolvent_formOperator_of_form_bound`: diagonal bounds
`|(q i v v - q₀ v v).re| ≤ c i * ‖v‖^2` suffice via Hermitian polarization. -/
theorem tendsto_norm_resolvent_formOperator_of_re_bound {β : Type*} {l : Filter β} {ι : V →L[ℂ] H}
    {q : β → V →L⋆[ℂ] V →L[ℂ] ℂ} {q₀ : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (hq_herm : ∀ i u v, conj (q i u v) = q i v u) (hq₀_herm : ∀ u v, conj (q₀ u v) = q₀ v u)
    {μ α : ℝ} (hα : 0 < α)
    (hq_α : ∀ᶠ i in l, ∀ v : V, α * ‖v‖ ^ 2 ≤ (shiftedForm ι (q i) μ v v).re)
    (hq₀_α : ∀ v : V, α * ‖v‖ ^ 2 ≤ (shiftedForm ι q₀ μ v v).re)
    {c : β → ℝ} (hc_lim : Tendsto c l (𝓝 0))
    (hdiag : ∀ᶠ i in l, ∀ v : V, |(q i v v - q₀ v v).re| ≤ c i * ‖v‖ ^ 2) :
    Tendsto (fun i ↦ ‖(formOperator ι (q i) hι_inj hι_dense).resolvent (-(μ : ℂ)) -
      (formOperator ι q₀ hι_inj hι_dense).resolvent (-(μ : ℂ))‖) l (𝓝 0) := by
  have hc_max : Tendsto (fun i ↦ max (c i) 0) l (𝓝 0) := by
    simpa only [max_self] using hc_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
  refine tendsto_norm_resolvent_formOperator_of_form_bound hι_inj hι_dense hq_herm hq₀_herm
    hα hq_α hq₀_α hc_max ?_
  filter_upwards [hdiag] with i hi u v
  have hsub_herm : ∀ x y : V, conj ((q i - q₀) x y) = (q i - q₀) y x := fun x y ↦ by
    simp only [sub_apply, map_sub, hq_herm i, hq₀_herm]
  simpa only [sub_apply] using norm_apply_le_of_hermitian_abs_re_le hsub_herm (le_max_right _ _)
    (fun w ↦ by
      simpa only [sub_apply, Complex.sub_re] using
        (hi w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖w‖))) u v

end CompleteV

end FormConvergence

end MagneticSchrodinger

/-! ### Section 3: Resolvent-Point Transfer & Trotter–Kato Unitary Group Convergence -/

namespace LinearPMap

open TauCeti (BoundedBorelFunction ProjValMeasure)
open TauCeti.ProjValMeasure (resolventSymbol expISymbol pvmUnitaryGroup)

section ResolventTransfer

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Exact algebraic resolvent-difference factorization**: for partial linear maps `T₁, T₂` and
common resolvent points `z, z₀`, `T₁.resolvent z - T₂.resolvent z =
(1 + (z₀ - z) • T₁.resolvent z) * (T₁.resolvent z₀ - T₂.resolvent z₀) *
(1 + (z₀ - z) • T₂.resolvent z)`, with no smallness condition on `z₀ - z`. -/
theorem resolvent_sub_resolvent_factor {T₁ T₂ : E →ₗ.[𝕜] E} {z z₀ : 𝕜}
    (hz₁ : z ∈ T₁.continuousResolventSet) (hz₀₁ : z₀ ∈ T₁.continuousResolventSet)
    (hz₂ : z ∈ T₂.continuousResolventSet) (hz₀₂ : z₀ ∈ T₂.continuousResolventSet) :
    T₁.resolvent z - T₂.resolvent z =
      (1 + (z₀ - z) • T₁.resolvent z) * (T₁.resolvent z₀ - T₂.resolvent z₀) *
        (1 + (z₀ - z) • T₂.resolvent z) := by
  have h1 : T₁.resolvent z - T₁.resolvent z₀ = (z₀ - z) • (T₁.resolvent z * T₁.resolvent z₀) :=
    resolvent_sub_resolvent hz₁ hz₀₁
  have h2 : T₂.resolvent z - T₂.resolvent z₀ = (z₀ - z) • (T₂.resolvent z * T₂.resolvent z₀) :=
    resolvent_sub_resolvent hz₂ hz₀₂
  have hcomm : T₂.resolvent z₀ * T₂.resolvent z = T₂.resolvent z * T₂.resolvent z₀ :=
    resolvent_comm hz₀₂ hz₂
  have hleft : (1 + (z₀ - z) • T₁.resolvent z) * T₁.resolvent z₀ = T₁.resolvent z := by
    rw [add_mul, one_mul, smul_mul_assoc, ← h1]; abel
  have hright : T₂.resolvent z₀ * (1 + (z₀ - z) • T₂.resolvent z) = T₂.resolvent z := by
    rw [mul_add, mul_one, mul_smul_comm, hcomm, ← h2]; abel
  calc T₁.resolvent z - T₂.resolvent z
      = T₁.resolvent z * (1 + (z₀ - z) • T₂.resolvent z) -
          (1 + (z₀ - z) • T₁.resolvent z) * T₂.resolvent z := by
            simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]; abel
    _ = (1 + (z₀ - z) • T₁.resolvent z) * T₁.resolvent z₀ * (1 + (z₀ - z) • T₂.resolvent z) -
          (1 + (z₀ - z) • T₁.resolvent z) *
            (T₂.resolvent z₀ * (1 + (z₀ - z) • T₂.resolvent z)) := by rw [hleft, hright]
    _ = _ := by rw [← mul_assoc _ (T₂.resolvent z₀), ← sub_mul, ← mul_sub]

variable [CompleteSpace E]

/-- Every real point `lam < γ` strictly below a lower bound `γ` of a self-adjoint operator `A`
belongs to `A.continuousResolventSet`. -/
theorem HasLowerBound.ofReal_mem_resolventSet {A : E →ₗ.[𝕜] E} {γ lam : ℝ}
    (hA_lb : A.HasLowerBound γ) (hA : IsSelfAdjoint A) (hlam : lam < γ) :
    (lam : 𝕜) ∈ A.continuousResolventSet :=
  hA.mem_continuousResolventSet_of_norm_le (sub_pos.mpr hlam) fun x ↦ by
    rw [norm_sub_rev]; exact hA_lb.mul_norm_le_norm_sub_smul lam x

private lemma norm_one_add_smul_resolvent_le {A : E →ₗ.[𝕜] E} (hA : IsSelfAdjoint A)
    (z₀ : 𝕜) {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    ‖(1 : E →L[𝕜] E) + (z₀ - z) • A.resolvent z‖ ≤ 1 + ‖z₀ - z‖ * |RCLike.im z|⁻¹ :=
  (norm_add_le _ _).trans <| by
    rw [norm_smul]; exact add_le_add ContinuousLinearMap.norm_id_le
      (mul_le_mul_of_nonneg_left (hA.norm_resolvent_le hz) (norm_nonneg _))

/-- **Strong resolvent-point transfer**: if self-adjoint operators `T i` and `T₀` have `z₀` in
their resolvent sets (eventually for `T i`) and `(T i).resolvent z₀ → T₀.resolvent z₀` strongly
along `l`, then `(T i).resolvent z → T₀.resolvent z` strongly at every nonreal `z` (`im z ≠ 0`). -/
theorem tendsto_resolvent_of_tendsto_resolvent_at {α : Type*} {l : Filter α}
    {T : α → E →ₗ.[𝕜] E} {T₀ : E →ₗ.[𝕜] E}
    (hT : ∀ᶠ i in l, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {z₀ : 𝕜} (hz₀ : ∀ᶠ i in l, z₀ ∈ (T i).continuousResolventSet)
    (hz₀_0 : z₀ ∈ T₀.continuousResolventSet)
    (hconv : ∀ x : E, Tendsto (fun i ↦ (T i).resolvent z₀ x) l (𝓝 (T₀.resolvent z₀ x)))
    {z : 𝕜} (hz : RCLike.im z ≠ 0) (x : E) :
    Tendsto (fun i ↦ (T i).resolvent z x) l (𝓝 (T₀.resolvent z x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set w : E := (1 + (z₀ - z) • T₀.resolvent z) x
  have hlim : Tendsto (fun i ↦ (1 + ‖z₀ - z‖ * |RCLike.im z|⁻¹) *
      ‖(T i).resolvent z₀ w - T₀.resolvent z₀ w‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hconv w)).const_mul _
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hT, hz₀] with i hi_sa hi_z₀
  have hfac := congrArg (fun M : E →L[𝕜] E ↦ M x)
    (resolvent_sub_resolvent_factor (hi_sa.mem_continuousResolventSet_of_im_ne_zero hz) hi_z₀
      (hT₀.mem_continuousResolventSet_of_im_ne_zero hz) hz₀_0)
  rw [show (T i).resolvent z x - T₀.resolvent z x =
      (1 + (z₀ - z) • (T i).resolvent z) ((T i).resolvent z₀ w - T₀.resolvent z₀ w) by
    simpa [w, _root_.sub_apply, mul_apply_eq_comp] using hfac]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_one_add_smul_resolvent_le hi_sa z₀ hz) (norm_nonneg _))

/-- **Norm resolvent-point transfer**: if self-adjoint operators `T i` and `T₀` satisfy
`‖(T i).resolvent z₀ - T₀.resolvent z₀‖ → 0` along `l` at any common resolvent point `z₀`
(real or nonreal), then `‖(T i).resolvent z - T₀.resolvent z‖ → 0` at every nonreal `z`. -/
theorem tendsto_norm_resolvent_of_tendsto_norm_resolvent_at {α : Type*} {l : Filter α}
    {T : α → E →ₗ.[𝕜] E} {T₀ : E →ₗ.[𝕜] E}
    (hT : ∀ᶠ i in l, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {z₀ : 𝕜} (hz₀ : ∀ᶠ i in l, z₀ ∈ (T i).continuousResolventSet)
    (hz₀_0 : z₀ ∈ T₀.continuousResolventSet)
    (hconv : Tendsto (fun i ↦ ‖(T i).resolvent z₀ - T₀.resolvent z₀‖) l (𝓝 0))
    {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    Tendsto (fun i ↦ ‖(T i).resolvent z - T₀.resolvent z‖) l (𝓝 0) := by
  set K : ℝ := 1 + ‖z₀ - z‖ * |RCLike.im z|⁻¹
  have hK_nn : 0 ≤ K := by positivity
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hconv.const_mul (K ^ 2))
  filter_upwards [hT, hz₀] with i hi_sa hi_z₀
  rw [resolvent_sub_resolvent_factor (hi_sa.mem_continuousResolventSet_of_im_ne_zero hz) hi_z₀
    (hT₀.mem_continuousResolventSet_of_im_ne_zero hz) hz₀_0]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_one_add_smul_resolvent_le hi_sa z₀ hz) (norm_nonneg _)))
      (norm_one_add_smul_resolvent_le hT₀ z₀ hz) (norm_nonneg _)
      (mul_nonneg hK_nn (norm_nonneg _)))).trans_eq (by ring)

end ResolventTransfer

/-! #### General-Filter Trotter–Kato Theorem for `realSpectralPVM` and `pvmUnitaryGroup` -/

section TrotterKato

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma neg_I_im_ne_zero' : (-Complex.I).im ≠ 0 := by simp

private def rNegISym : BoundedBorelFunction ℝ := resolventSymbol (-Complex.I) neg_I_im_ne_zero'

private lemma rNegISym_apply (t : ℝ) : rNegISym t = (-Complex.I - (t : ℂ))⁻¹ :=
  TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) neg_I_im_ne_zero' t

private def cayleyUnitSphere (t : ℝ) : Metric.sphere (0 : ℂ) 1 :=
  ⟨cayleyMap t, mem_sphere_zero_iff_norm.2 (norm_cayleyMap t)⟩

private lemma continuous_cayleyUnitSphere : Continuous cayleyUnitSphere :=
  continuous_cayleyMap.subtype_mk _

omit [CompleteSpace H] in
private lemma tendsto_mul_apply_strong {α : Type*} {l : Filter α}
    {S T : α → H →L[ℂ] H} {S₀ T₀ : H →L[ℂ] H} {M : ℝ} (hbd : ∀ᶠ i in l, ‖S i‖ ≤ M)
    (hS : ∀ y : H, Tendsto (fun i ↦ S i y) l (𝓝 (S₀ y)))
    (hT : ∀ y : H, Tendsto (fun i ↦ T i y) l (𝓝 (T₀ y))) (x : H) :
    Tendsto (fun i ↦ (S i * T i) x) l (𝓝 ((S₀ * T₀) x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun i ↦ ‖S i (T i x - T₀ x)‖) l (𝓝 0) :=
    squeeze_zero_norm' (a := fun i ↦ max M 0 * ‖T i x - T₀ x‖)
      (by filter_upwards [hbd] with i hi; rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (ContinuousLinearMap.le_opNorm (S i) _).trans
            (mul_le_mul_of_nonneg_right (hi.trans (le_max_left M 0)) (norm_nonneg _)))
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hT x)).const_mul (max M 0))
  have hlim : Tendsto (fun i ↦ ‖S i (T i x - T₀ x)‖ + ‖S i (T₀ x) - S₀ (T₀ x)‖) l (𝓝 0) := by
    simpa using h1.add (tendsto_iff_norm_sub_tendsto_zero.mp (hS (T₀ x)))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hlim
  rw [show (S i * T i) x - (S₀ * T₀) x = S i (T i x - T₀ x) + (S i (T₀ x) - S₀ (T₀ x)) by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, (S i).map_sub (T i x) (T₀ x)]; abel]
  exact norm_add_le _ _

private lemma tendsto_cayley_and_star_of_tendsto_resolvent_neg_I {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x))) :
    (∀ x : H, Tendsto (fun i ↦ (T i).cayley x) l (𝓝 (T₀.cayley x))) ∧
      (∀ x : H, Tendsto (fun i ↦ (star (T i).cayley) x) l (𝓝 ((star T₀.cayley) x))) := by
  have hcay : ∀ x : H, Tendsto (fun i ↦ (T i).cayley x) l (𝓝 (T₀.cayley x)) := fun x ↦ by
    simp only [cayley_apply]; exact tendsto_const_nhds.add ((hres x).const_smul (2 * Complex.I))
  refine ⟨hcay, fun x ↦ ?_⟩; rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq (i : α) : ‖(star (T i).cayley) x - (star T₀.cayley) x‖ =
      ‖(T i).cayley ((star T₀.cayley) x) - T₀.cayley ((star T₀.cayley) x)‖ := by
    have hiso : ‖(T i).cayley ((star (T i).cayley) x - (star T₀.cayley) x)‖ =
        ‖(star (T i).cayley) x - (star T₀.cayley) x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, RCLike.ofReal_pow,
          ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← mul_apply_eq_comp, Unitary.star_mul_self_of_mem (hT i).cayley_mem_unitary,
          one_apply_eq_self]
    have h1 : (T i).cayley ((star (T i).cayley) x) = x := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using
        congrArg (fun M : H →L[ℂ] H ↦ M x) (Unitary.mul_star_self_of_mem (hT i).cayley_mem_unitary)
    have h2 : T₀.cayley ((star T₀.cayley) x) = x := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using
        congrArg (fun M : H →L[ℂ] H ↦ M x) (Unitary.mul_star_self_of_mem hT₀.cayley_mem_unitary)
    rw [← hiso, (T i).cayley.map_sub, h1]; nth_rw 1 [← h2]; exact norm_sub_rev _ _
  simp_rw [hnorm_eq]; exact tendsto_iff_norm_sub_tendsto_zero.mp (hcay ((star T₀.cayley) x))

private lemma tendsto_integral_comp_cayleyUnitSphere {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)))
    (F₀ : C(Metric.sphere (0 : ℂ) 1, ℂ)) (x : H) :
    Tendsto (fun i ↦ (((T i).realSpectralPVM (hT i)).map cayleyUnitSphere
        continuous_cayleyUnitSphere.measurable).integral
          (BoundedBorelFunction.ofContinuousMap F₀) x) l
      (𝓝 (((T₀.realSpectralPVM hT₀).map cayleyUnitSphere
        continuous_cayleyUnitSphere.measurable).integral
          (BoundedBorelFunction.ofContinuousMap F₀) x)) := by
  let Φ (P : ProjValMeasure (Metric.sphere (0 : ℂ) 1) H) :
      C(Metric.sphere (0 : ℂ) 1, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    P.integral.comp BoundedBorelFunction.ofContinuousMap
  let Pc (i : α) :=
    ((T i).realSpectralPVM (hT i)).map cayleyUnitSphere continuous_cayleyUnitSphere.measurable
  let Pc₀ := (T₀.realSpectralPVM hT₀).map cayleyUnitSphere continuous_cayleyUnitSphere.measurable
  obtain ⟨hcay, hstar⟩ := tendsto_cayley_and_star_of_tendsto_resolvent_neg_I hT hT₀ hres
  let zId : C(Metric.sphere (0 : ℂ) 1, ℂ) := ⟨fun z ↦ (z : ℂ), continuous_subtypeVal⟩
  have hzId_eq (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
      Φ ((A.realSpectralPVM hA).map cayleyUnitSphere continuous_cayleyUnitSphere.measurable) zId =
        A.cayley := by
    change ((A.realSpectralPVM hA).map cayleyUnitSphere
      continuous_cayleyUnitSphere.measurable).integral
        (BoundedBorelFunction.ofContinuousMap zId) = A.cayley
    rw [ProjValMeasure.integral_map, show BoundedBorelFunction.compStarAlgHom' cayleyUnitSphere
        continuous_cayleyUnitSphere.measurable (BoundedBorelFunction.ofContinuousMap zId) =
        1 + (2 * Complex.I) • rNegISym by
      ext t; simpa [zId, cayleyUnitSphere, rNegISym_apply] using cayleyMap_eq_one_add t,
      _root_.map_add, map_one, _root_.map_smul,
      show (A.realSpectralPVM hA).integral rNegISym = A.resolvent (-Complex.I) from
        (resolvent_eq_integral_realSpectralPVM hA neg_I_im_ne_zero').symm]
    ext v; simp [cayley_apply]
  have hnorm_le (P : ProjValMeasure (Metric.sphere (0 : ℂ) 1) H)
      (g : C(Metric.sphere (0 : ℂ) 1, ℂ)) : ‖Φ P g‖ ≤ ‖g‖ :=
    P.norm_integral_le (f := BoundedBorelFunction.ofContinuousMap g) (norm_nonneg g) fun w ↦ by
      rw [BoundedBorelFunction.ofContinuousMap_apply]; exact g.norm_coe_le_norm w
  have hint_c (P : ProjValMeasure (Metric.sphere (0 : ℂ) 1) H) (c : ℂ) (y : H) :
      Φ P (algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) c) y = c • y := by
    rw [Algebra.algebraMap_eq_smul_one, _root_.map_smul, map_one, _root_.smul_apply,
      one_apply_eq_self]
  have hint_0 (P : ProjValMeasure (Metric.sphere (0 : ℂ) 1) H) (y : H) : Φ P 0 y = 0 := by
    rw [← RingHom.map_zero (algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ)), hint_c, zero_smul]
  let A_alg : StarSubalgebra ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) :=
    { carrier := {f | (∀ y, Tendsto (fun i ↦ Φ (Pc i) f y) l (𝓝 (Φ Pc₀ f y))) ∧
        (∀ y, Tendsto (fun i ↦ Φ (Pc i) (star f) y) l (𝓝 (Φ Pc₀ (star f) y)))}
      zero_mem' := ⟨fun _ ↦ by simp_rw [hint_0]; exact tendsto_const_nhds,
        fun _ ↦ by simp_rw [star_zero, hint_0]; exact tendsto_const_nhds⟩
      one_mem' := ⟨fun _ ↦ by simp only [map_one, one_apply_eq_self]; exact tendsto_const_nhds,
        fun _ ↦ by simp only [star_one, map_one, one_apply_eq_self]; exact tendsto_const_nhds⟩
      add_mem' := fun hf hg ↦
        ⟨fun y ↦ by simp only [_root_.map_add, _root_.add_apply]; exact (hf.1 y).add (hg.1 y),
          fun y ↦ by
            simp only [star_add, _root_.map_add, _root_.add_apply]; exact (hf.2 y).add (hg.2 y)⟩
      mul_mem' := fun {f g} hf hg ↦
        ⟨fun y ↦ by
            simp only [map_mul]
            exact tendsto_mul_apply_strong (Eventually.of_forall fun i ↦ hnorm_le (Pc i) f)
              hf.1 hg.1 y,
          fun y ↦ by
            simp only [star_mul, map_mul]
            exact tendsto_mul_apply_strong (Eventually.of_forall fun i ↦ hnorm_le (Pc i) (star g))
              hg.2 hf.2 y⟩
      algebraMap_mem' := fun c ↦
        ⟨fun _ ↦ by simp_rw [hint_c]; exact tendsto_const_nhds,
          fun _ ↦ by
            rw [show star (algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) c) =
                algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) (star c) by
              simp [Algebra.algebraMap_eq_smul_one]]
            simp_rw [hint_c]; exact tendsto_const_nhds⟩
      star_mem' := fun hf ↦ ⟨hf.2, by simpa only [star_star] using hf.1⟩ }
  have hzId_mem : zId ∈ A_alg :=
    ⟨fun y ↦ by simp only [Pc, Pc₀, hzId_eq]; exact hcay y,
      fun y ↦ by simp only [map_star, Pc, Pc₀, hzId_eq]; exact hstar y⟩
  have htop : A_alg.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A_alg
      fun z₁ z₂ hne ↦ ⟨zId, ⟨zId, hzId_mem, rfl⟩, fun heq ↦ hne (Subtype.ext heq)⟩
  have hmem_cl : F₀ ∈ (A_alg.topologicalClosure : Set C(Metric.sphere (0 : ℂ) 1, ℂ)) := by
    rw [htop]; trivial
  change Tendsto (fun i ↦ Φ (Pc i) F₀ x) l (𝓝 (Φ Pc₀ F₀ x))
  rw [Metric.tendsto_nhds]; intro ε hε
  by_cases hx0 : x = 0; · subst hx0; exact Eventually.of_forall fun _ ↦ by simpa using hε
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨G, hG_mem, hFG⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / (3 * ‖x‖)) (by positivity)
  rw [dist_eq_norm] at hFG
  have happrox (P : ProjValMeasure (Metric.sphere (0 : ℂ) 1) H) :
      ‖Φ P F₀ x - Φ P G x‖ ≤ ‖F₀ - G‖ * ‖x‖ := by
    rw [← _root_.sub_apply, ← _root_.map_sub]
    exact (ContinuousLinearMap.le_opNorm _ x).trans
      (mul_le_mul_of_nonneg_right (hnorm_le P (F₀ - G)) (norm_nonneg x))
  filter_upwards [Metric.tendsto_nhds.mp (hG_mem.1 x) (ε / 3) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have htri := (norm_sub_le_norm_sub_add_norm_sub (Φ (Pc i) F₀ x) (Φ (Pc i) G x)
    (Φ Pc₀ F₀ x)).trans (add_le_add_right
      (norm_sub_le_norm_sub_add_norm_sub _ (Φ Pc₀ G x) _) _)
  have h3 : ‖Φ Pc₀ G x - Φ Pc₀ F₀ x‖ ≤ ‖F₀ - G‖ * ‖x‖ := by rw [norm_sub_rev]; exact happrox Pc₀
  have hlt := mul_lt_mul_of_pos_right hFG hx_pos
  have heq_ε : (ε / (3 * ‖x‖)) * ‖x‖ + (ε / 3 + (ε / (3 * ‖x‖)) * ‖x‖) = ε := by
    field_simp [hx_pos.ne']; ring
  linarith [happrox (Pc i)]

private lemma exists_continuousMap_sphere_comp_eq_mul_rNegI (f : BoundedBorelFunction ℝ)
    (hf : Continuous ⇑f) :
    ∃ F : C(Metric.sphere (0 : ℂ) 1, ℂ),
      BoundedBorelFunction.compStarAlgHom' cayleyUnitSphere
        continuous_cayleyUnitSphere.measurable (BoundedBorelFunction.ofContinuousMap F) =
      f * rNegISym := by
  classical
  let F_fun : Metric.sphere (0 : ℂ) 1 → ℂ := fun w ↦
    if (w : ℂ) = 1 then 0 else f (cayleyInv (w : ℂ)) * ((w : ℂ) - 1) / (2 * Complex.I)
  have hF_cont : Continuous F_fun := by
    rw [continuous_iff_continuousAt]; intro w₀
    by_cases hw₀ : (w₀ : ℂ) = 1
    · rw [ContinuousAt, show F_fun w₀ = 0 by simp [F_fun, hw₀], Metric.tendsto_nhds]; intro ε hε
      refine Metric.eventually_nhds_iff.mpr ⟨2 * ε / (‖f‖ + 1), by positivity, fun w hw ↦ ?_⟩
      rw [dist_zero_right]
      by_cases hw1 : (w : ℂ) = 1; · simp [F_fun, hw1, hε]
      simp only [F_fun, hw1, ↓reduceIte]
      have hdist : ‖(w : ℂ) - 1‖ < 2 * ε / (‖f‖ + 1) := by
        simpa [Subtype.dist_eq, dist_eq_norm, hw₀] using hw
      have hne : ‖f‖ + 1 ≠ 0 := by positivity
      calc ‖f (cayleyInv (w : ℂ)) * ((w : ℂ) - 1) / (2 * Complex.I)‖
          = ‖f (cayleyInv (w : ℂ))‖ * ‖(w : ℂ) - 1‖ / 2 := by
              rw [norm_div, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I,
                mul_one]
        _ ≤ (‖f‖ + 1) * ‖(w : ℂ) - 1‖ / 2 := by
              gcongr; exact (f.norm_coe_le_norm _).trans (by linarith)
        _ < (‖f‖ + 1) * (2 * ε / (‖f‖ + 1)) / 2 :=
              div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdist (by positivity)) two_pos
        _ = ε := by field_simp [hne]
    · have hopen : IsOpen {w : Metric.sphere (0 : ℂ) 1 | (w : ℂ) ≠ 1} :=
        isOpen_ne.preimage continuous_subtypeVal
      have hkay : ContinuousAt (fun w : Metric.sphere (0 : ℂ) 1 ↦ cayleyInv (w : ℂ)) w₀ := by
        simp only [cayleyInv_def]
        exact Complex.continuous_re.continuousAt.comp
          (((continuous_const.mul (continuous_const.add continuous_subtypeVal)).continuousAt).div
            (continuous_const.sub continuous_subtypeVal).continuousAt
            (sub_ne_zero.mpr (Ne.symm hw₀)))
      exact ((((hf.continuousAt.comp hkay).mul
        (continuous_subtypeVal.sub (continuous_const (y := (1 : ℂ)))).continuousAt).div_const
        (2 * Complex.I))).congr (Filter.Eventually.mono (hopen.mem_nhds hw₀) fun w hw ↦ by
          simp [F_fun, show (w : ℂ) ≠ 1 from hw])
  refine ⟨⟨F_fun, hF_cont⟩, ?_⟩; ext t
  simp only [BoundedBorelFunction.compStarAlgHom'_apply, BoundedBorelFunction.ofContinuousMap_apply,
    ContinuousMap.coe_mk, cayleyUnitSphere, F_fun, cayleyMap_ne_one t, ↓reduceIte,
    cayleyInv_cayleyMap, _root_.mul_apply, rNegISym_apply]
  rw [cayleyMap_eq_one_add, add_sub_cancel_left]; field_simp [Complex.I_ne_zero]

/-- **General-filter strong convergence of the bounded continuous functional calculus**:
if `T : α → H →ₗ.[ℂ] H` and `T₀ : H →ₗ.[ℂ] H` are self-adjoint and `(T i).resolvent (-i) →
T₀.resolvent (-i)` strongly along `l`, then for every bounded continuous
`f : BoundedBorelFunction ℝ`, `((T i).realSpectralPVM (hT i)).integral f x →
(T₀.realSpectralPVM hT₀).integral f x` strongly. -/
theorem tendsto_integral_realSpectralPVM_of_tendsto_resolvent {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)))
    (f : BoundedBorelFunction ℝ) (hf : Continuous ⇑f) (x : H) :
    Tendsto (fun i ↦ ((T i).realSpectralPVM (hT i)).integral f x) l
      (𝓝 ((T₀.realSpectralPVM hT₀).integral f x)) := by
  obtain ⟨F, hF_comp⟩ := exists_continuousMap_sphere_comp_eq_mul_rNegI f hf
  let Ψ (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : H →L[ℂ] H :=
    ((A.realSpectralPVM hA).map cayleyUnitSphere continuous_cayleyUnitSphere.measurable).integral
      (BoundedBorelFunction.ofContinuousMap F)
  have hnorm_f (P : ProjValMeasure ℝ H) : ‖P.integral f‖ ≤ ‖f‖ :=
    P.norm_integral_le (norm_nonneg f) f.norm_coe_le_norm
  have hprod_eq (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (y : H) :
      (A.realSpectralPVM hA).integral f (A.resolvent (-Complex.I) y) = Ψ A hA y := by
    change _ = (((A.realSpectralPVM hA).map cayleyUnitSphere
      continuous_cayleyUnitSphere.measurable).integral (BoundedBorelFunction.ofContinuousMap F)) y
    rw [ProjValMeasure.integral_map, hF_comp, map_mul, mul_apply_eq_comp]
    exact congrArg ((A.realSpectralPVM hA).integral f)
      (congrArg (fun M : H →L[ℂ] H ↦ M y)
        (resolvent_eq_integral_realSpectralPVM hA neg_I_im_ne_zero'))
  have hdom_conv (u : T₀.domain) :
      Tendsto (fun i ↦ ((T i).realSpectralPVM (hT i)).integral f (u : H)) l
        (𝓝 ((T₀.realSpectralPVM hT₀).integral f (u : H))) := by
    set y : H := (-Complex.I) • (u : H) - T₀ u
    have hu_eq : (u : H) = T₀.resolvent (-Complex.I) y :=
      (resolvent_smul_sub_apply hT₀.neg_I_mem_continuousResolventSet u).symm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun i ↦ ‖f‖ * ‖(u : H) - (T i).resolvent (-Complex.I) y‖) l (𝓝 0) := by
      rw [hu_eq]; simpa only [mul_zero, norm_sub_rev] using
        (tendsto_iff_norm_sub_tendsto_zero.mp (hres y)).const_mul ‖f‖
    have h2 : Tendsto (fun i ↦ ‖Ψ (T i) (hT i) y - Ψ T₀ hT₀ y‖) l (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_integral_comp_cayleyUnitSphere hT hT₀ hres F y)
    have hsum : Tendsto (fun i ↦ ‖f‖ * ‖(u : H) - (T i).resolvent (-Complex.I) y‖ +
        ‖Ψ (T i) (hT i) y - Ψ T₀ hT₀ y‖) l (𝓝 0) := by simpa using h1.add h2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hsum
    rw [show ((T i).realSpectralPVM (hT i)).integral f (u : H) -
        (T₀.realSpectralPVM hT₀).integral f (u : H) =
        ((T i).realSpectralPVM (hT i)).integral f ((u : H) - (T i).resolvent (-Complex.I) y) +
          (Ψ (T i) (hT i) y - Ψ T₀ hT₀ y) by
      rw [(((T i).realSpectralPVM (hT i)).integral f).map_sub, ← hprod_eq (T i) (hT i) y,
        ← hprod_eq T₀ hT₀ y, ← hu_eq]; abel]
    exact (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hnorm_f ((T i).realSpectralPVM (hT i))) (norm_nonneg _))) le_rfl)
  rw [Metric.tendsto_nhds]; intro ε hε
  set M : ℝ := ‖f‖ + 1; have hM_pos : 0 < M := by positivity
  obtain ⟨u, hu_mem, hxu⟩ := Metric.mem_closure_iff.mp (hT₀.dense_domain x)
    (ε / (3 * M)) (by positivity)
  rw [dist_eq_norm] at hxu
  filter_upwards [Metric.tendsto_nhds.mp (hdom_conv ⟨u, hu_mem⟩) (ε / 3) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have hbd_P (P : ProjValMeasure ℝ H) : ‖P.integral f x - P.integral f u‖ ≤ M * ‖x - u‖ := by
    rw [← (P.integral f).map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hnorm_f P).trans (by linarith)) (norm_nonneg _))
  have htri := (norm_sub_le_norm_sub_add_norm_sub (((T i).realSpectralPVM (hT i)).integral f x)
      (((T i).realSpectralPVM (hT i)).integral f u) ((T₀.realSpectralPVM hT₀).integral f x)).trans
    (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _
      ((T₀.realSpectralPVM hT₀).integral f u) _) _)
  have h3 : ‖(T₀.realSpectralPVM hT₀).integral f u -
      (T₀.realSpectralPVM hT₀).integral f x‖ ≤ M * ‖x - u‖ := by
    rw [norm_sub_rev]; exact hbd_P (T₀.realSpectralPVM hT₀)
  have hlt := mul_lt_mul_of_pos_left hxu hM_pos
  have heq_ε : M * (ε / (3 * M)) + (ε / 3 + M * (ε / (3 * M))) = ε := by
    field_simp [hM_pos.ne']; ring
  linarith [hbd_P ((T i).realSpectralPVM (hT i))]

/-- **Trotter–Kato Unitary Group Theorem (at `-i`)**: if self-adjoint operators `T i` converge to
`T₀` in strong resolvent sense at `-i` along any filter `l`, then their unitary groups
`pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) t` converge strongly to
`pvmUnitaryGroup (T₀.realSpectralPVM hT₀) t` for every `t : ℝ`. -/
theorem tendsto_pvmUnitaryGroup_of_tendsto_resolvent {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x))) (t : ℝ) (x : H) :
    Tendsto (fun i ↦ pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) t x) l
      (𝓝 (pvmUnitaryGroup (T₀.realSpectralPVM hT₀) t x)) := by
  simp only [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]
  refine tendsto_integral_realSpectralPVM_of_tendsto_resolvent hT hT₀ hres (expISymbol t) ?_ x
  rw [show ⇑(expISymbol t) = fun s : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) from
    funext (TauCeti.ProjValMeasure.expISymbol_apply t)]
  fun_prop

/-- **Trotter–Kato Unitary Group Theorem (from any resolvent point `z₀`)**: if self-adjoint
operators `T i` and `T₀` have `z₀` in their resolvent sets (e.g., a real shift `z₀ = -(μ : ℂ)`) and
`(T i).resolvent z₀ → T₀.resolvent z₀` strongly along `l`, then
`pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) t x → pvmUnitaryGroup (T₀.realSpectralPVM hT₀) t x`
for every `t : ℝ` and `x : H`. -/
theorem tendsto_pvmUnitaryGroup_of_tendsto_resolvent_at {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {z₀ : ℂ} (hz₀ : ∀ᶠ i in l, z₀ ∈ (T i).continuousResolventSet)
    (hz₀_0 : z₀ ∈ T₀.continuousResolventSet)
    (hconv : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z₀ x) l (𝓝 (T₀.resolvent z₀ x)))
    (t : ℝ) (x : H) :
    Tendsto (fun i ↦ pvmUnitaryGroup ((T i).realSpectralPVM (hT i)) t x) l
      (𝓝 (pvmUnitaryGroup (T₀.realSpectralPVM hT₀) t x)) :=
  tendsto_pvmUnitaryGroup_of_tendsto_resolvent hT hT₀
    (fun y ↦ tendsto_resolvent_of_tendsto_resolvent_at (Eventually.of_forall hT) hT₀ hz₀ hz₀_0
      hconv neg_I_im_ne_zero' y) t x

end TrotterKato

/-! ### Section 4: Unitary Conjugation & Real Scalar Shifts of Resolvents and Unitary Groups -/

section UnitaryConjAndShift

section UnitaryConjResolvent

variable {𝕜 H H' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-- Strong convergence of linear isometric equivalences `U i → U₀` automatically implies strong
convergence of their inverses `(U i).symm → U₀.symm`. -/
theorem tendsto_symm_of_tendsto_linearIsometryEquiv {α : Type*} {l : Filter α}
    {U : α → H ≃ₗᵢ[𝕜] H'} {U₀ : H ≃ₗᵢ[𝕜] H'}
    (hU : ∀ x : H, Tendsto (fun i ↦ U i x) l (𝓝 (U₀ x))) (y : H') :
    Tendsto (fun i ↦ (U i).symm y) l (𝓝 (U₀.symm y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm (i : α) : ‖(U i).symm y - U₀.symm y‖ = ‖U i (U₀.symm y) - U₀ (U₀.symm y)‖ := by
    rw [← (U i).norm_map ((U i).symm y - U₀.symm y), (U i).map_sub, (U i).apply_symm_apply,
      norm_sub_rev, U₀.apply_symm_apply]
  simp_rw [hnorm]; exact tendsto_iff_norm_sub_tendsto_zero.mp (hU (U₀.symm y))

/-- **Strong resolvent convergence under unitary conjugation**: if `U i → U₀` strongly and
`T i → T₀` strongly at nonreal `z`, then `((T i).conj (U i)).resolvent z →
(T₀.conj U₀).resolvent z` strongly. -/
theorem tendsto_resolvent_unitaryConj [CompleteSpace H]
    {α : Type*} {l : Filter α}
    {U : α → H ≃ₗᵢ[𝕜] H'} {U₀ : H ≃ₗᵢ[𝕜] H'} {T : α → H →ₗ.[𝕜] H} {T₀ : H →ₗ.[𝕜] H}
    (hT : ∀ᶠ i in l, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hU : ∀ x : H, Tendsto (fun i ↦ U i x) l (𝓝 (U₀ x))) {z : 𝕜} (hz : RCLike.im z ≠ 0)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z x) l (𝓝 (T₀.resolvent z x))) (y : H') :
    Tendsto (fun i ↦ ((T i).conj ((U i : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).resolvent z y) l
      (𝓝 ((T₀.conj ((U₀ : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).resolvent z y)) := by
  have hUsym := tendsto_symm_of_tendsto_linearIsometryEquiv hU y; set x₀ : H := U₀.symm y
  rw [show (T₀.conj ((U₀ : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).resolvent z y = U₀ (T₀.resolvent z x₀) by
    rw [resolvent_conj (U₀ : H ≃L[𝕜] H') (hT₀.mem_continuousResolventSet_of_im_ne_zero hz)]; rfl,
    tendsto_iff_norm_sub_tendsto_zero]
  have hlim1 : Tendsto (fun i ↦ |RCLike.im z|⁻¹ * ‖(U i).symm y - x₀‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hUsym).const_mul |RCLike.im z|⁻¹
  have hsum : Tendsto (fun i ↦ |RCLike.im z|⁻¹ * ‖(U i).symm y - x₀‖ +
      ‖(T i).resolvent z x₀ - T₀.resolvent z x₀‖ +
      ‖U i (T₀.resolvent z x₀) - U₀ (T₀.resolvent z x₀)‖) l (𝓝 0) := by
    simpa using (hlim1.add (tendsto_iff_norm_sub_tendsto_zero.mp (hres x₀))).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (hU (T₀.resolvent z x₀)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum
  filter_upwards [hT] with i hi_sa
  rw [show ((T i).conj ((U i : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).resolvent z y =
      U i ((T i).resolvent z ((U i).symm y)) by
    rw [resolvent_conj (U i : H ≃L[𝕜] H') (hi_sa.mem_continuousResolventSet_of_im_ne_zero hz)]
    rfl]
  have htri : ‖U i ((T i).resolvent z ((U i).symm y)) - U₀ (T₀.resolvent z x₀)‖ ≤
      ‖U i ((T i).resolvent z ((U i).symm y)) - U i ((T i).resolvent z x₀)‖ +
        ‖U i ((T i).resolvent z x₀) - U i (T₀.resolvent z x₀)‖ +
        ‖U i (T₀.resolvent z x₀) - U₀ (T₀.resolvent z x₀)‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (U i ((T i).resolvent z ((U i).symm y)))
        (U i ((T i).resolvent z x₀)) (U₀ (T₀.resolvent z x₀)),
      norm_sub_le_norm_sub_add_norm_sub (U i ((T i).resolvent z x₀))
        (U i (T₀.resolvent z x₀)) (U₀ (T₀.resolvent z x₀))]
  refine htri.trans ?_
  rw [← (U i).map_sub, (U i).norm_map, ← ((T i).resolvent z).map_sub, ← (U i).map_sub,
    (U i).norm_map]; gcongr
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hi_sa.norm_resolvent_le hz) (norm_nonneg _))

end UnitaryConjResolvent

section ComplexUnitaryAndShift

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- **Unitary conjugation of `pvmUnitaryGroup`**: conjugating a self-adjoint operator `A` by
`U : H ≃ₗᵢ[ℂ] H'` conjugates its unitary group `pvmUnitaryGroup (A.realSpectralPVM hA) t`. -/
theorem pvmUnitaryGroup_realSpectralPVM_unitaryConj (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (t : ℝ) (y : H') :
    pvmUnitaryGroup ((A.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).realSpectralPVM (hA.conj U)) t y =
      U (pvmUnitaryGroup (A.realSpectralPVM hA) t (U.symm y)) := by
  rw [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply,
    realSpectralPVM_unitaryConj, ProjValMeasure.integral_unitaryConj,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

/-- **Strong unitary-group convergence under unitary conjugation**: if `U i → U₀` strongly and
`(T i).resolvent z₀ → T₀.resolvent z₀` strongly at any common resolvent point `z₀`, then the
unitary groups of `(T i).conj (U i)` converge strongly to that of `T₀.conj U₀`. -/
theorem tendsto_pvmUnitaryGroup_unitaryConj {α : Type*} {l : Filter α}
    {U : α → H ≃ₗᵢ[ℂ] H'} {U₀ : H ≃ₗᵢ[ℂ] H'} {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    (hU : ∀ x : H, Tendsto (fun i ↦ U i x) l (𝓝 (U₀ x)))
    {z₀ : ℂ} (hz₀ : ∀ᶠ i in l, z₀ ∈ (T i).continuousResolventSet)
    (hz₀_0 : z₀ ∈ T₀.continuousResolventSet)
    (hconv : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z₀ x) l (𝓝 (T₀.resolvent z₀ x)))
    (t : ℝ) (y : H') :
    Tendsto (fun i ↦ pvmUnitaryGroup (((T i).conj
      ((U i : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).realSpectralPVM ((hT i).conj (U i))) t y) l
      (𝓝 (pvmUnitaryGroup ((T₀.conj ((U₀ : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).realSpectralPVM
        (hT₀.conj U₀)) t y)) :=
  tendsto_pvmUnitaryGroup_of_tendsto_resolvent
    (fun i ↦ (hT i).conj (U i)) (hT₀.conj U₀)
    (fun v ↦ tendsto_resolvent_unitaryConj (Eventually.of_forall hT) hT₀ hU neg_I_im_ne_zero'
      (fun x ↦ tendsto_resolvent_of_tendsto_resolvent_at (Eventually.of_forall hT) hT₀ hz₀ hz₀_0
        hconv neg_I_im_ne_zero' x) v) t y

/-- Subtracting a real scalar `c : ℝ` (`A.subScalar (c : ℂ)`) preserves self-adjointness. -/
theorem isSelfAdjoint_subScalar_ofReal {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    IsSelfAdjoint (A.subScalar (c : ℂ)) := by
  rw [show A.subScalar (c : ℂ) = ((-(c : ℂ)) • (1 : H →L[ℂ] H)).toLinearMap +ᵥ A from
    LinearPMap.ext (by simp) fun x _ hx₂ ↦ by
      rw [subScalar_apply, vadd_apply]
      change A ⟨x, hx₂⟩ - (c : ℂ) • x = ((-(c : ℂ)) • (1 : H →L[ℂ] H)) x + A ⟨x, hx₂⟩
      rw [_root_.smul_apply, one_apply_eq_self]; module]
  refine isSelfAdjoint_perturb_bounded hA ?_
  rw [IsSelfAdjoint, star_smul, star_one, RCLike.star_def, _root_.map_neg, Complex.conj_ofReal]

/-- Subtracting a real scalar `c : ℝ` translates `realSpectralPVM` by `s ↦ s - c`. -/
theorem realSpectralPVM_subScalar_ofReal {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    (A.subScalar (c : ℂ)).realSpectralPVM (isSelfAdjoint_subScalar_ofReal hA c) =
      (A.realSpectralPVM hA).map (fun s : ℝ ↦ s - c)
        (continuous_id.sub continuous_const).measurable := by
  symm; refine eq_realSpectralPVM_of_integral_resolvent (isSelfAdjoint_subScalar_ofReal hA c)
    (hz := neg_I_im_ne_zero') ?_
  have hz' : (-Complex.I + (c : ℂ)).im ≠ 0 := by simp
  have hpull : BoundedBorelFunction.compStarAlgHom' (fun s : ℝ ↦ s - c)
      (continuous_id.sub continuous_const).measurable rNegISym =
      resolventSymbol (-Complex.I + (c : ℂ)) hz' := by
    ext s; simp only [BoundedBorelFunction.compStarAlgHom'_apply, rNegISym_apply,
      TauCeti.ProjValMeasure.resolventSymbol_apply, Complex.ofReal_sub]; congr 1; ring
  change ((A.realSpectralPVM hA).map (fun s : ℝ ↦ s - c) _).integral rNegISym = _
  rw [ProjValMeasure.integral_map, hpull, ← resolvent_eq_integral_realSpectralPVM hA hz']
  exact (resolvent_eq_of_isResolventAt (TauCeti.LinearPMap.isResolventAt_subScalar_iff.mpr
    (isResolventAt_resolvent (hA.mem_continuousResolventSet_of_im_ne_zero hz')))).symm

/-- **Unitary-group phase law under real scalar shifts**: for `c : ℝ`,
`pvmUnitaryGroup ((A.subScalar c).realSpectralPVM _) t x =
  exp (-i t c) • pvmUnitaryGroup (A.realSpectralPVM hA) t x`. -/
theorem pvmUnitaryGroup_realSpectralPVM_subScalar_ofReal {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (c t : ℝ) (x : H) :
    pvmUnitaryGroup ((A.subScalar (c : ℂ)).realSpectralPVM (isSelfAdjoint_subScalar_ofReal hA c))
        t x =
      Complex.exp (-Complex.I * (t : ℂ) * (c : ℂ)) •
        pvmUnitaryGroup (A.realSpectralPVM hA) t x := by
  rw [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply,
    realSpectralPVM_subScalar_ofReal (hA := hA) (c := c), ProjValMeasure.integral_map]
  have hfun : BoundedBorelFunction.compStarAlgHom' (fun s : ℝ ↦ s - c)
      (continuous_id.sub continuous_const).measurable (expISymbol t) =
      Complex.exp (-Complex.I * (t : ℂ) * (c : ℂ)) • expISymbol t := by
    ext s; simp only [BoundedBorelFunction.compStarAlgHom'_apply,
      TauCeti.ProjValMeasure.expISymbol_apply, _root_.smul_apply, smul_eq_mul,
      ← Complex.exp_add, Complex.ofReal_sub]; congr 1; ring
  rw [hfun, _root_.map_smul, _root_.smul_apply]

end ComplexUnitaryAndShift

/-! ### Section 5: Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private def diagLinOp (d₀ d₁ : ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(d₀ : ℂ) * v 0, (d₁ : ℂ) * v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private def diagSesqForm (d₀ d₁ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  ContinuousLinearMap.toSesqForm (diagLinOp d₀ d₁)

private lemma diagSesqForm_apply (d₀ d₁ : ℝ) (u v : EuclideanSpace ℂ (Fin 2)) :
    diagSesqForm d₀ d₁ u v =
      (d₀ : ℂ) * conj (u 0) * v 0 + (d₁ : ℂ) * conj (u 1) * v 1 := by
  change ⟪u, diagLinOp d₀ d₁ v⟫_ℂ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have h0 : (diagLinOp d₀ d₁ v) 0 = (d₀ : ℂ) * v 0 := rfl
  have h1 : (diagLinOp d₀ d₁ v) 1 = (d₁ : ℂ) * v 1 := rfl
  rw [Pi.star_apply, Pi.star_apply, RCLike.star_def, h0, h1]; ring

private lemma diagSesqForm_herm (d₀ d₁ : ℝ) (u v : EuclideanSpace ℂ (Fin 2)) :
    conj (diagSesqForm d₀ d₁ u v) = diagSesqForm d₀ d₁ v u := by
  rw [diagSesqForm_apply, diagSesqForm_apply, _root_.map_add, map_mul, map_mul, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, starRingEnd_self_apply, starRingEnd_self_apply]; ring

private lemma diagSesqForm_re_self (d₀ d₁ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    (diagSesqForm d₀ d₁ v v).re = d₀ * ‖v 0‖ ^ 2 + d₁ * ‖v 1‖ ^ 2 := by
  rw [diagSesqForm_apply, mul_assoc, mul_assoc, Complex.conj_mul', Complex.conj_mul',
    Complex.add_re]; simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`**: exhibits a concrete nontrivial Hilbert
space embedding, closed form `q₀`, KLMN-admissible indefinite perturbation `b`, approximating form
family `q n = q₀ + (n + 1)⁻¹ • b`, and unitary equivalence `U`, simultaneously witnessing KLMN
self-adjointness and lower bound, Griesemer–Wünsch norm-resolvent convergence, and Trotter–Kato
unitary-group convergence under unitary conjugation. -/
theorem exists_klmn_trotterKato_euclideanSpace_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ (ι : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (q₀ b : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)
        (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
        (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι),
        IsSelfAdjoint (MagneticSchrodinger.formOperator ι (q₀ + b) hι_inj hι_dense) ∧
        (MagneticSchrodinger.formOperator ι (q₀ + b) hι_inj hι_dense).HasLowerBound (3 / 2) ∧
        Tendsto (fun n : ℕ ↦
          ‖(MagneticSchrodinger.formOperator ι (q₀ + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • b)
              hι_inj hι_dense).resolvent (-(1 : ℂ)) -
            (MagneticSchrodinger.formOperator ι q₀ hι_inj hι_dense).resolvent (-(1 : ℂ))‖)
          atTop (𝓝 0) ∧
        ∀ (t : ℝ) (x : EuclideanSpace ℂ (Fin 2))
          (hsa : ∀ n : ℕ, IsSelfAdjoint (MagneticSchrodinger.formOperator ι
            (q₀ + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • b) hι_inj hι_dense))
          (hsa₀ : IsSelfAdjoint (MagneticSchrodinger.formOperator ι q₀ hι_inj hι_dense)),
          Tendsto (fun n : ℕ ↦ pvmUnitaryGroup
            (((MagneticSchrodinger.formOperator ι
              (q₀ + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • b) hι_inj hι_dense).conj
                ((U : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2)) :
                  EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2))).realSpectralPVM
              ((hsa n).conj U)) t x) atTop
            (𝓝 (pvmUnitaryGroup (((MagneticSchrodinger.formOperator ι q₀
              hι_inj hι_dense).conj
                ((U : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2)) :
                  EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2))).realSpectralPVM
              (hsa₀.conj U)) t x)) := by
  let ι : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := ContinuousLinearMap.id ℂ _
  have hι_inj : Function.Injective ι := Function.injective_id
  have hι_dense : DenseRange ι := Function.Surjective.denseRange Function.surjective_id
  have hnorm_sq (v : EuclideanSpace ℂ (Fin 2)) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hre_in (v : EuclideanSpace ℂ (Fin 2)) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  have hq₀_lb (v : EuclideanSpace ℂ (Fin 2)) : 2 * ‖ι v‖ ^ 2 ≤ (diagSesqForm 2 4 v v).re := by
    rw [ContinuousLinearMap.id_apply, hnorm_sq, diagSesqForm_re_self]; nlinarith [sq_nonneg ‖v 1‖]
  have hq₀_coer : (MagneticSchrodinger.shiftedForm ι (diagSesqForm 2 4) 0).IsSesqCoercive :=
    ⟨2, two_pos, fun v ↦ by rw [MagneticSchrodinger.shiftedForm_zero]; exact hq₀_lb v⟩
  have hb_bd (v : EuclideanSpace ℂ (Fin 2)) : |(diagSesqForm 2⁻¹ (-2⁻¹) v v).re| ≤
      (1 / 2) * ((diagSesqForm 2 4 v v).re - 2 * ‖ι v‖ ^ 2) + (1 / 2) * ‖ι v‖ ^ 2 := by
    rw [ContinuousLinearMap.id_apply, hnorm_sq, diagSesqForm_re_self, diagSesqForm_re_self, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  obtain ⟨hsa_add, hlb_add⟩ := MagneticSchrodinger.isSelfAdjoint_formOperator_add_of_relFormBound
    hι_inj hι_dense (diagSesqForm_herm 2 4) (diagSesqForm_herm 2⁻¹ (-2⁻¹)) hq₀_lb hq₀_coer
    (by norm_num : (1 / 2 : ℝ) < 1) hb_bd
  let qn (n : ℕ) := diagSesqForm 2 4 + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • diagSesqForm 2⁻¹ (-2⁻¹)
  have hqn_herm (n : ℕ) (u v : EuclideanSpace ℂ (Fin 2)) : conj (qn n u v) = qn n v u := by
    simp only [qn, _root_.add_apply, _root_.smul_apply, smul_eq_mul, _root_.map_add, map_mul,
      Complex.conj_ofReal]; rw [diagSesqForm_herm, diagSesqForm_herm]
  have hqn_coer (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) :
      1 * ‖v‖ ^ 2 ≤ (MagneticSchrodinger.shiftedForm ι (qn n) 1 v v).re := by
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [MagneticSchrodinger.shiftedForm_apply, ContinuousLinearMap.id_apply]
    simp only [qn, _root_.add_apply, _root_.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, diagSesqForm_re_self,
      hre_in, one_mul, hnorm_sq]
    have h0 : 0 ≤ ((n : ℝ) + 1)⁻¹ * ‖v 0‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hinv_le (sq_nonneg ‖v 1‖), sq_nonneg ‖v 0‖,
      sq_nonneg ‖v 1‖]
  have hq₀_coer1 (v : EuclideanSpace ℂ (Fin 2)) :
      1 * ‖v‖ ^ 2 ≤ (MagneticSchrodinger.shiftedForm ι (diagSesqForm 2 4) 1 v v).re := by
    rw [MagneticSchrodinger.shiftedForm_apply, ContinuousLinearMap.id_apply, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      diagSesqForm_re_self, hre_in, one_mul, hnorm_sq]; nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  have hnorm_res : Tendsto (fun n : ℕ ↦
      ‖(MagneticSchrodinger.formOperator ι (qn n) hι_inj hι_dense).resolvent (-(1 : ℂ)) -
        (MagneticSchrodinger.formOperator ι (diagSesqForm 2 4)
          hι_inj hι_dense).resolvent (-(1 : ℂ))‖) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_one] using
      MagneticSchrodinger.tendsto_norm_resolvent_formOperator_of_re_bound hι_inj hι_dense
        hqn_herm (diagSesqForm_herm 2 4) zero_lt_one (Eventually.of_forall hqn_coer) hq₀_coer1
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n v ↦ by
          have hnn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
          rw [show qn n v v - diagSesqForm 2 4 v v =
              ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * diagSesqForm 2⁻¹ (-2⁻¹) v v by simp [qn],
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            abs_mul, abs_of_nonneg hnn, diagSesqForm_re_self, hnorm_sq]
          refine mul_le_mul_of_nonneg_left ?_ hnn
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖])
  have hmem_n (n : ℕ) : -(1 : ℂ) ∈
      (MagneticSchrodinger.formOperator ι (qn n) hι_inj hι_dense).continuousResolventSet := by
    simpa only [Complex.ofReal_one] using
      MagneticSchrodinger.neg_ofReal_mem_resolventSet_formOperator hι_inj hι_dense (hqn_herm n)
        (μ := 1) ⟨1, zero_lt_one, hqn_coer n⟩
  have hmem_0 : -(1 : ℂ) ∈
      (MagneticSchrodinger.formOperator ι (diagSesqForm 2 4)
        hι_inj hι_dense).continuousResolventSet := by
    simpa only [Complex.ofReal_one] using
      MagneticSchrodinger.neg_ofReal_mem_resolventSet_formOperator hι_inj hι_dense
        (diagSesqForm_herm 2 4) (μ := 1) ⟨1, zero_lt_one, hq₀_coer1⟩
  refine ⟨inferInstance, ι, diagSesqForm 2 4, diagSesqForm 2⁻¹ (-2⁻¹),
    LinearIsometryEquiv.refl ℂ _, hι_inj, hι_dense, hsa_add,
    by simpa only [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] using hlb_add, hnorm_res,
    fun t x hsa hsa₀ ↦ ?_⟩
  refine tendsto_pvmUnitaryGroup_unitaryConj hsa hsa₀ (fun _ ↦ tendsto_const_nhds)
    (Eventually.of_forall hmem_n) hmem_0 (fun y ↦ ?_) t x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmul := hnorm_res.mul_const ‖y‖; rw [zero_mul] at hmul
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
    simpa only [_root_.sub_apply] using
      ((MagneticSchrodinger.formOperator ι (qn n) hι_inj hι_dense).resolvent (-(1 : ℂ)) -
        (MagneticSchrodinger.formOperator ι (diagSesqForm 2 4)
          hι_inj hι_dense).resolvent (-(1 : ℂ))).le_opNorm y) hmul

end Witnesses

end UnitaryConjAndShift

end LinearPMap
