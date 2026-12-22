module

public import PaperLib.Analysis.Complex.HalfPlaneCarleson.Blaschke

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Right Half-Plane Smirnov Class, Boundary-`L²` Principle, and Uniqueness

Develops the right half-plane Smirnov class `Complex.IsInHalfPlaneSmirnov` (`N⁺(ℂ_+)` equipped with
its boundary trace on `iℝ`), algebraic and bounded-multiplier closure rules, rational-growth and
Hardy-space membership criteria, exponential non-membership
(`Complex.not_isInHalfPlaneSmirnov_exp`), Smirnov's boundary-`L²` maximum principle
(`Complex.isInHalfPlaneSmirnov_div_add_one_of_memLp_boundary` and
`Complex.hasHalfPlaneVerticalL2Bound_of_isInHalfPlaneSmirnov_of_integrable`), and interior
uniqueness along injective non-Blaschke sequences
(`Complex.eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq`).

## References

* I. Chalendar, J.R. Partington, *Boundedness and compactness of weighted composition operators
  and monomial operators*, arXiv:2212.02172 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Complex

/-! ### Internal Helpers -/

section Helpers

private lemma vertical_mem_openRightHalfPlane {x : ℝ} (hx : 0 < x) (ω : ℝ) :
    (x : ℂ) + I * (ω : ℂ) ∈ openRightHalfPlane := by
  rw [mem_openRightHalfPlane_iff]; simp [hx]

private lemma imagAxis_mem_closedRightHalfPlane (ω : ℝ) :
    I * (ω : ℂ) ∈ closedRightHalfPlane := by
  rw [← imagAxisParam_def]
  exact imagAxisParam_mem_closedRightHalfPlane ω

private lemma continuous_vertical_slice {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F openRightHalfPlane) {x : ℝ} (hx : 0 < x) :
    Continuous (fun ω : ℝ ↦ F ((x : ℂ) + I * (ω : ℂ))) :=
  hF.continuousOn.comp_continuous
    (continuous_const.add (continuous_const.mul continuous_ofReal))
    (vertical_mem_openRightHalfPlane hx)

private lemma add_one_ne_zero_of_mem_closedRightHalfPlane {z : ℂ}
    (hz : z ∈ closedRightHalfPlane) : z + 1 ≠ 0 := by
  intro h0
  have hre : (z + 1).re = 0 := by rw [h0, zero_re]
  simp only [add_re, one_re] at hre
  linarith [mem_closedRightHalfPlane_iff.mp hz]

private lemma one_le_norm_add_one_of_mem_closedRightHalfPlane {z : ℂ}
    (hz : z ∈ closedRightHalfPlane) : 1 ≤ ‖z + 1‖ := by
  have hre : 1 ≤ (z + 1).re := by
    simp only [add_re, one_re]; linarith [mem_closedRightHalfPlane_iff.mp hz]
  exact hre.trans (Complex.re_le_norm _)

private lemma norm_inv_add_one_le_one_of_mem_closedRightHalfPlane {z : ℂ}
    (hz : z ∈ closedRightHalfPlane) : ‖(z + 1)⁻¹‖ ≤ 1 :=
  (norm_inv _).trans_le
    (inv_le_one_of_one_le₀ (one_le_norm_add_one_of_mem_closedRightHalfPlane hz))

private lemma le_norm_add_of_pos {a : ℝ} (_ : 0 < a) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    a ≤ ‖s + (a : ℂ)‖ := by
  have hre : a ≤ (s + (a : ℂ)).re := by
    simp only [add_re, ofReal_re]; linarith [mem_openRightHalfPlane_iff.mp hs]
  exact hre.trans (Complex.re_le_norm _)

private lemma add_ne_zero_of_pos {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    s + (a : ℂ) ≠ 0 := by
  intro h0
  have h := le_norm_add_of_pos ha hs
  rw [h0, norm_zero] at h; linarith

private lemma one_le_norm_one_add_mul_of_pos {δ : ℝ} (hδ : 0 < δ) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) : 1 ≤ ‖1 + (δ : ℂ) * s‖ := by
  have hre : 1 ≤ (1 + (δ : ℂ) * s).re := by
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith [mul_pos hδ (mem_openRightHalfPlane_iff.mp hs)]
  exact hre.trans (Complex.re_le_norm _)

private lemma one_add_mul_ne_zero_of_pos {δ : ℝ} (hδ : 0 < δ) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) : 1 + (δ : ℂ) * s ≠ 0 := by
  intro h0
  have h1 := one_le_norm_one_add_mul_of_pos hδ hs
  rw [h0, norm_zero] at h1; linarith

private lemma inv_nat_add_one_pos (k : ℕ) : 0 < ((k : ℝ) + 1)⁻¹ :=
  inv_pos.mpr (by positivity)

private lemma tendsto_inv_nat_add_one : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_ofReal_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
  rw [← Complex.ofReal_zero]
  exact (continuous_ofReal.tendsto 0).comp tendsto_inv_nat_add_one

private lemma aestronglyMeasurable_boundary_of_subseq {f : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ f openRightHalfPlane)
    (hlim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ f ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (f (I * (ω : ℂ))))) :
    AEStronglyMeasurable (fun ω : ℝ ↦ f (I * (ω : ℂ))) volume := by
  obtain ⟨sub, _, hae⟩ := hlim _ inv_nat_add_one_pos tendsto_inv_nat_add_one
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (continuous_vertical_slice hdiff (inv_nat_add_one_pos (sub k))).aestronglyMeasurable)
    hae

private lemma subseq_tendsto_of_ae_tendsto {f : ℂ → ℂ}
    (hae : ∀ᵐ ω : ℝ, Tendsto (fun η : ℝ ↦ f ((η : ℂ) + I * (ω : ℂ)))
      (𝓝[>] 0) (𝓝 (f (I * (ω : ℂ))))) :
    ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ f ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (f (I * (ω : ℂ)))) := fun _ hu_pos hu_lim ↦
  ⟨id, strictMono_id, hae.mono fun _ hω ↦
    hω.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_pos⟩)⟩

private lemma integral_norm_sq_Lp_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ a : α, ‖f a‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K, show (fun a : α ↦ ⟪f a, f a⟫_ℂ) =
      fun a : α ↦ ((‖f a‖ ^ 2 : ℝ) : ℂ) by ext a; simp [inner_self_eq_norm_sq_to_K],
    integral_complex_ofReal] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm

private lemma exists_seq_ae_of_tendsto_integral_sq {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf_mem : ∀ k : ℕ, MemLp (f k) 2 volume) (hg_mem : MemLp g 2 volume)
    (htend : Tendsto (fun k : ℕ ↦ ∫ ω : ℝ, ‖f k ω - g ω‖ ^ 2) atTop (𝓝 0)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ f (sub k) ω) atTop (𝓝 (g ω)) := by
  let F : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦ (hf_mem k).toLp (f k)
  let G : Lp ℂ 2 (volume : Measure ℝ) := hg_mem.toLp g
  have hF_tend : Tendsto F atTop (𝓝 G) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : (fun k : ℕ ↦ ‖F k - G‖) =
        fun k : ℕ ↦ Real.sqrt (∫ ω : ℝ, ‖f k ω - g ω‖ ^ 2) := funext fun k ↦ by
      have hsub_ae : ⇑(F k - G) =ᵐ[volume] fun ω ↦ f k ω - g ω := by
        filter_upwards [Lp.coeFn_sub (F k) G, (hf_mem k).coeFn_toLp, hg_mem.coeFn_toLp]
          with ω h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
      rw [← Real.sqrt_sq (norm_nonneg (F k - G)), ← integral_norm_sq_Lp_eq (F k - G)]
      exact congrArg Real.sqrt (integral_congr_ae (hsub_ae.mono fun _ h ↦ by dsimp only; rw [h]))
    rw [hnorm_eq]; simpa using htend.sqrt
  obtain ⟨sub, hsub_mono, hsub_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hF_tend).exists_seq_tendsto_ae
  refine ⟨sub, hsub_mono, ?_⟩
  filter_upwards [hsub_ae, ae_all_iff.mpr fun k ↦ (hf_mem (sub k)).coeFn_toLp,
    hg_mem.coeFn_toLp] with ω hlim hfk hg
  exact (hlim.congr' (Eventually.of_forall fun k ↦ hfk k)).trans (by rw [hg])

private lemma integral_norm_eval_sq_le_canonicalExt (F : HalfPlaneH2Space) {x : ℝ}
    (hx : 0 < x) :
    (∫ ω : ℝ, ‖HalfPlaneH2Space.eval F ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤
      ∫ ω : ℝ, ‖HalfPlaneH2Space.canonicalExt F (I * (ω : ℂ))‖ ^ 2 := by
  let σ := laplaceToHardyEquiv.symm F
  have hF_lap := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ)
  have hleft : (∫ ω : ℝ, ‖HalfPlaneH2Space.eval F ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) =
      ∫ ω : ℝ, ‖halfPlaneLaplaceExt (σ : ℝ → ℂ) ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ (vertical_mem_openRightHalfPlane hx ω),
      ← HalfPlaneH2Space.eval_def]
  have hae_bdry : ∀ᵐ ω : ℝ,
      HalfPlaneH2Space.canonicalExt F (I * (ω : ℂ)) =
        halfPlaneLaplaceExt (σ : ℝ → ℂ) (I * (ω : ℂ)) :=
    ae_imagAxisMeasure_iff.mp ((HalfPlaneH2Space.canonicalExt_ae_eq_coeLp F).trans (by
      simpa [σ] using coe_laplaceToHardyEquiv_ae σ))
  have hright : (∫ ω : ℝ, ‖halfPlaneLaplaceExt (σ : ℝ → ℂ) (I * (ω : ℂ))‖ ^ 2) =
      ∫ ω : ℝ, ‖HalfPlaneH2Space.canonicalExt F (I * (ω : ℂ))‖ ^ 2 :=
    integral_congr_ae (hae_bdry.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω])
  rw [hleft, ← hright]
  exact hF_lap.integral_norm_sq_vertical_le hx

end Helpers

/-! ### Right Half-Plane Smirnov Class -/

section SmirnovClass

/-- A function `h : ℂ → ℂ` belongs to the **right half-plane Smirnov class** `N⁺(ℂ_+)` (with its
boundary trace on `iℝ`) if `h` is holomorphic on `openRightHalfPlane`, `ω ↦ h (I * ω)` is Lebesgue
strongly measurable on `ℝ`, every positive sequence `u : ℕ → ℝ` tending to `0` admits a strictly
monotone subsequence along which `h (u (sub k) + I * ω) → h (I * ω)` almost everywhere on `ℝ`, and
there exists a sequence of nonvanishing contractive holomorphic multipliers `w k` on
`openRightHalfPlane` converging pointwise to `1` such that each `s ↦ w k s * h s / (s + 1)`
satisfies `HasHalfPlaneVerticalL2Bound`. -/
def IsInHalfPlaneSmirnov (h : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ h openRightHalfPlane ∧
    AEStronglyMeasurable (fun ω : ℝ ↦ h (I * (ω : ℂ))) volume ∧
    (∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ h ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (h (I * (ω : ℂ))))) ∧
    ∃ w : ℕ → ℂ → ℂ,
      (∀ k : ℕ, DifferentiableOn ℂ (w k) openRightHalfPlane) ∧
      (∀ k : ℕ, ∀ s ∈ openRightHalfPlane, w k s ≠ 0 ∧ ‖w k s‖ ≤ 1) ∧
      (∀ s ∈ openRightHalfPlane, Tendsto (fun k : ℕ ↦ w k s) atTop (𝓝 1)) ∧
      (∀ k : ℕ, HasHalfPlaneVerticalL2Bound (fun s : ℂ ↦ w k s * h s / (s + 1)))

/-- Definitional formula for `Complex.IsInHalfPlaneSmirnov`. -/
theorem isInHalfPlaneSmirnov_def (h : ℂ → ℂ) :
    IsInHalfPlaneSmirnov h =
      (DifferentiableOn ℂ h openRightHalfPlane ∧
        AEStronglyMeasurable (fun ω : ℝ ↦ h (I * (ω : ℂ))) volume ∧
        (∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
          ∃ sub : ℕ → ℕ, StrictMono sub ∧
            ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ h ((u (sub k) : ℂ) + I * (ω : ℂ)))
              atTop (𝓝 (h (I * (ω : ℂ))))) ∧
        ∃ w : ℕ → ℂ → ℂ,
          (∀ k : ℕ, DifferentiableOn ℂ (w k) openRightHalfPlane) ∧
          (∀ k : ℕ, ∀ s ∈ openRightHalfPlane, w k s ≠ 0 ∧ ‖w k s‖ ≤ 1) ∧
          (∀ s ∈ openRightHalfPlane, Tendsto (fun k : ℕ ↦ w k s) atTop (𝓝 1)) ∧
          (∀ k : ℕ, HasHalfPlaneVerticalL2Bound (fun s : ℂ ↦ w k s * h s / (s + 1)))) := by
  rw [IsInHalfPlaneSmirnov]

/-- Characterization of `Complex.IsInHalfPlaneSmirnov`. -/
@[simp, grind =]
theorem isInHalfPlaneSmirnov_iff {h : ℂ → ℂ} :
    IsInHalfPlaneSmirnov h ↔
      DifferentiableOn ℂ h openRightHalfPlane ∧
        AEStronglyMeasurable (fun ω : ℝ ↦ h (I * (ω : ℂ))) volume ∧
        (∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
          ∃ sub : ℕ → ℕ, StrictMono sub ∧
            ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ h ((u (sub k) : ℂ) + I * (ω : ℂ)))
              atTop (𝓝 (h (I * (ω : ℂ))))) ∧
        ∃ w : ℕ → ℂ → ℂ,
          (∀ k : ℕ, DifferentiableOn ℂ (w k) openRightHalfPlane) ∧
          (∀ k : ℕ, ∀ s ∈ openRightHalfPlane, w k s ≠ 0 ∧ ‖w k s‖ ≤ 1) ∧
          (∀ s ∈ openRightHalfPlane, Tendsto (fun k : ℕ ↦ w k s) atTop (𝓝 1)) ∧
          (∀ k : ℕ, HasHalfPlaneVerticalL2Bound (fun s : ℂ ↦ w k s * h s / (s + 1))) := by
  rw [IsInHalfPlaneSmirnov]

/-- Every member of `IsInHalfPlaneSmirnov` is holomorphic on `openRightHalfPlane`. -/
theorem IsInHalfPlaneSmirnov.differentiableOn {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h) :
    DifferentiableOn ℂ h openRightHalfPlane :=
  hh.1

/-- The boundary trace `ω ↦ h (I * ω)` of a member of `IsInHalfPlaneSmirnov` is Lebesgue
almost-everywhere strongly measurable. -/
theorem IsInHalfPlaneSmirnov.aestronglyMeasurable_boundary {h : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h) :
    AEStronglyMeasurable (fun ω : ℝ ↦ h (I * (ω : ℂ))) volume :=
  hh.2.1

/-- Every positive null sequence `u : ℕ → ℝ` admits a strictly monotone subsequence along which
vertical translates of `h` converge almost everywhere on `ℝ` to `ω ↦ h (I * ω)`. -/
theorem IsInHalfPlaneSmirnov.tendsto_boundary {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    {u : ℕ → ℝ} (hu_pos : ∀ k : ℕ, 0 < u k) (hu_lim : Tendsto u atTop (𝓝 0)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ h ((u (sub k) : ℂ) + I * (ω : ℂ)))
        atTop (𝓝 (h (I * (ω : ℂ)))) :=
  hh.2.2.1 u hu_pos hu_lim

/-- Existence of contractive nonvanishing holomorphic multipliers witnessing membership in
`IsInHalfPlaneSmirnov`. -/
theorem IsInHalfPlaneSmirnov.exists_multipliers {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h) :
    ∃ w : ℕ → ℂ → ℂ,
      (∀ k : ℕ, DifferentiableOn ℂ (w k) openRightHalfPlane) ∧
      (∀ k : ℕ, ∀ s ∈ openRightHalfPlane, w k s ≠ 0 ∧ ‖w k s‖ ≤ 1) ∧
      (∀ s ∈ openRightHalfPlane, Tendsto (fun k : ℕ ↦ w k s) atTop (𝓝 1)) ∧
      (∀ k : ℕ, HasHalfPlaneVerticalL2Bound (fun s : ℂ ↦ w k s * h s / (s + 1))) :=
  hh.2.2.2

/-- Two functions in `IsInHalfPlaneSmirnov` agreeing on `openRightHalfPlane` have almost-everywhere
equal boundary traces on `iℝ`. -/
theorem IsInHalfPlaneSmirnov.ae_eq_boundary_of_eqOn {h₁ h₂ : ℂ → ℂ}
    (hh₁ : IsInHalfPlaneSmirnov h₁) (hh₂ : IsInHalfPlaneSmirnov h₂)
    (heq : EqOn h₁ h₂ openRightHalfPlane) :
    ∀ᵐ ω : ℝ, h₁ (I * (ω : ℂ)) = h₂ (I * (ω : ℂ)) := by
  obtain ⟨sub₁, hsub₁, hae₁⟩ := hh₁.tendsto_boundary inv_nat_add_one_pos tendsto_inv_nat_add_one
  obtain ⟨sub₂, hsub₂, hae₂⟩ := hh₂.tendsto_boundary
    (fun k ↦ inv_nat_add_one_pos (sub₁ k)) (tendsto_inv_nat_add_one.comp hsub₁.tendsto_atTop)
  filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
  refine tendsto_nhds_unique ((hω₁.comp hsub₂.tendsto_atTop).congr fun k ↦
    heq (vertical_mem_openRightHalfPlane (inv_nat_add_one_pos (sub₁ (sub₂ k))) ω)) hω₂

/-- `IsInHalfPlaneSmirnov` is invariant under interior equality on `openRightHalfPlane` and
almost-everywhere boundary equality on `iℝ`. -/
theorem IsInHalfPlaneSmirnov.congr_ae {h₁ h₂ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h₁)
    (heq_open : EqOn h₁ h₂ openRightHalfPlane)
    (heq_bdry : ∀ᵐ ω : ℝ, h₁ (I * (ω : ℂ)) = h₂ (I * (ω : ℂ))) :
    IsInHalfPlaneSmirnov h₂ := by
  refine ⟨hh.differentiableOn.congr fun s hs ↦ (heq_open hs).symm,
    hh.aestronglyMeasurable_boundary.congr heq_bdry, ?_, ?_⟩
  · intro u hu_pos hu_lim
    obtain ⟨sub, hsub, hae⟩ := hh.tendsto_boundary hu_pos hu_lim
    refine ⟨sub, hsub, ?_⟩
    filter_upwards [hae, heq_bdry] with ω hω hbdry
    rw [← hbdry]
    exact hω.congr fun k ↦ heq_open (vertical_mem_openRightHalfPlane (hu_pos (sub k)) ω)
  · obtain ⟨w, hw_diff, hw_bound, hw_lim, hw_L2⟩ := hh.exists_multipliers
    refine ⟨w, hw_diff, hw_bound, hw_lim, fun k ↦ (hw_L2 k).congr fun s hs ↦ ?_⟩
    dsimp only
    rw [heq_open hs]

/-- `IsInHalfPlaneSmirnov` is invariant under equality on `closedRightHalfPlane`. -/
theorem IsInHalfPlaneSmirnov.congr {h₁ h₂ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h₁)
    (heq : EqOn h₁ h₂ closedRightHalfPlane) :
    IsInHalfPlaneSmirnov h₂ :=
  hh.congr_ae (heq.mono openRightHalfPlane_subset_closedRightHalfPlane)
    (Eventually.of_forall fun ω ↦ heq (imagAxis_mem_closedRightHalfPlane ω))

/-- The zero function belongs to `IsInHalfPlaneSmirnov`. -/
theorem isInHalfPlaneSmirnov_zero : IsInHalfPlaneSmirnov (fun _ : ℂ ↦ (0 : ℂ)) := by
  refine ⟨differentiableOn_const 0, aestronglyMeasurable_const, ?_, ?_⟩
  · intro _ _ _
    exact ⟨id, strictMono_id, Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩
  · refine ⟨fun _ _ ↦ 1, fun _ ↦ differentiableOn_const 1,
      fun _ _ _ ↦ ⟨one_ne_zero, by simp⟩, fun _ _ ↦ tendsto_const_nhds, fun _ ↦ ?_⟩
    exact hasHalfPlaneVerticalL2Bound_zero.congr fun _ _ ↦ by simp

/-- Every constant function belongs to `IsInHalfPlaneSmirnov`. -/
theorem isInHalfPlaneSmirnov_const (c : ℂ) : IsInHalfPlaneSmirnov (fun _ : ℂ ↦ c) := by
  refine ⟨differentiableOn_const c, aestronglyMeasurable_const, ?_, ?_⟩
  · intro _ _ _
    exact ⟨id, strictMono_id, Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩
  · refine ⟨fun _ _ ↦ 1, fun _ ↦ differentiableOn_const 1,
      fun _ _ _ ↦ ⟨one_ne_zero, by simp⟩, fun _ _ ↦ tendsto_const_nhds, fun _ ↦ ?_⟩
    have hinv : HasHalfPlaneVerticalL2Bound (fun s : ℂ ↦ (s + 1)⁻¹) :=
      isRealHalfPlaneHardy_inv_add_one.isInHalfPlaneHardy.hasHalfPlaneVerticalL2Bound
    exact (hinv.smul c).congr fun s _ ↦ by simp [div_eq_mul_inv]

/-- `IsInHalfPlaneSmirnov` is closed under scalar multiplication. -/
theorem IsInHalfPlaneSmirnov.smul (c : ℂ) {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h) :
    IsInHalfPlaneSmirnov (fun s : ℂ ↦ c * h s) := by
  refine ⟨hh.differentiableOn.const_mul c, hh.aestronglyMeasurable_boundary.const_mul c, ?_, ?_⟩
  · intro u hu_pos hu_lim
    obtain ⟨sub, hsub, hae⟩ := hh.tendsto_boundary hu_pos hu_lim
    refine ⟨sub, hsub, ?_⟩
    filter_upwards [hae] with ω hω
    exact hω.const_mul c
  · obtain ⟨w, hw_diff, hw_bound, hw_lim, hw_L2⟩ := hh.exists_multipliers
    refine ⟨w, hw_diff, hw_bound, hw_lim, fun k ↦ ((hw_L2 k).smul c).congr fun s _ ↦ ?_⟩
    dsimp only
    ring

/-- `IsInHalfPlaneSmirnov` is closed under negation. -/
theorem IsInHalfPlaneSmirnov.neg {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h) :
    IsInHalfPlaneSmirnov (fun s : ℂ ↦ -h s) :=
  (hh.smul (-1)).congr fun _ _ ↦ by simp

/-- `IsInHalfPlaneSmirnov` is closed under addition. -/
theorem IsInHalfPlaneSmirnov.add {h₁ h₂ : ℂ → ℂ} (hh₁ : IsInHalfPlaneSmirnov h₁)
    (hh₂ : IsInHalfPlaneSmirnov h₂) :
    IsInHalfPlaneSmirnov (fun s : ℂ ↦ h₁ s + h₂ s) := by
  refine ⟨hh₁.differentiableOn.add hh₂.differentiableOn,
    hh₁.aestronglyMeasurable_boundary.add hh₂.aestronglyMeasurable_boundary, ?_, ?_⟩
  · intro u hu_pos hu_lim
    obtain ⟨sub₁, hsub₁, hae₁⟩ := hh₁.tendsto_boundary hu_pos hu_lim
    obtain ⟨sub₂, hsub₂, hae₂⟩ :=
      hh₂.tendsto_boundary (fun k ↦ hu_pos (sub₁ k)) (hu_lim.comp hsub₁.tendsto_atTop)
    refine ⟨sub₁ ∘ sub₂, hsub₁.comp hsub₂, ?_⟩
    filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
    exact (hω₁.comp hsub₂.tendsto_atTop).add hω₂
  · obtain ⟨w₁, hw₁_diff, hw₁_bound, hw₁_lim, hw₁_L2⟩ := hh₁.exists_multipliers
    obtain ⟨w₂, hw₂_diff, hw₂_bound, hw₂_lim, hw₂_L2⟩ := hh₂.exists_multipliers
    refine ⟨fun k s ↦ w₁ k s * w₂ k s,
      fun k ↦ (hw₁_diff k).mul (hw₂_diff k),
      fun k s hs ↦ ⟨mul_ne_zero (hw₁_bound k s hs).1 (hw₂_bound k s hs).1, ?_⟩,
      fun s hs ↦ by simpa using (hw₁_lim s hs).mul (hw₂_lim s hs),
      fun k ↦ ?_⟩
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw₁_bound k s hs).2).trans
        (hw₂_bound k s hs).2
    · have ht₁ := (hw₁_L2 k).mul_of_norm_le (hw₂_diff k) (fun s hs ↦ (hw₂_bound k s hs).2)
      have ht₂ := (hw₂_L2 k).mul_of_norm_le (hw₁_diff k) (fun s hs ↦ (hw₁_bound k s hs).2)
      exact (ht₁.add ht₂).congr fun s _ ↦ by dsimp only; ring

/-- `IsInHalfPlaneSmirnov` is closed under subtraction. -/
theorem IsInHalfPlaneSmirnov.sub {h₁ h₂ : ℂ → ℂ} (hh₁ : IsInHalfPlaneSmirnov h₁)
    (hh₂ : IsInHalfPlaneSmirnov h₂) :
    IsInHalfPlaneSmirnov (fun s : ℂ ↦ h₁ s - h₂ s) :=
  (hh₁.add hh₂.neg).congr fun _ _ ↦ (sub_eq_add_neg _ _).symm

/-- `IsInHalfPlaneSmirnov` is closed under multiplication by any bounded holomorphic function on
`openRightHalfPlane` admitting vertical subsequence boundary limits. -/
theorem IsInHalfPlaneSmirnov.mul_of_bounded_holomorphic {m h : ℂ → ℂ} {B : ℝ}
    (hh : IsInHalfPlaneSmirnov h)
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B)
    (hm_lim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ m ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (m (I * (ω : ℂ))))) :
    IsInHalfPlaneSmirnov (fun s : ℂ ↦ m s * h s) := by
  have hm_meas := aestronglyMeasurable_boundary_of_subseq hm_diff hm_lim
  refine ⟨hm_diff.mul hh.differentiableOn, hm_meas.mul hh.aestronglyMeasurable_boundary, ?_, ?_⟩
  · intro u hu_pos hu_lim
    obtain ⟨sub₁, hsub₁, hae₁⟩ := hm_lim u hu_pos hu_lim
    obtain ⟨sub₂, hsub₂, hae₂⟩ :=
      hh.tendsto_boundary (fun k ↦ hu_pos (sub₁ k)) (hu_lim.comp hsub₁.tendsto_atTop)
    refine ⟨sub₁ ∘ sub₂, hsub₁.comp hsub₂, ?_⟩
    filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
    exact (hω₁.comp hsub₂.tendsto_atTop).mul hω₂
  · obtain ⟨w, hw_diff, hw_bound, hw_lim, hw_L2⟩ := hh.exists_multipliers
    refine ⟨w, hw_diff, hw_bound, hw_lim, fun k ↦ ?_⟩
    exact ((hw_L2 k).mul_of_norm_le hm_diff hm_le).congr fun s _ ↦ by dsimp only; ring

/-- `IsInHalfPlaneSmirnov` is closed under multiplication by any bounded holomorphic function on
`openRightHalfPlane` with almost-everywhere vertical boundary limits. -/
theorem IsInHalfPlaneSmirnov.mul_of_ae_tendsto_of_norm_le {m h : ℂ → ℂ} {B : ℝ}
    (hh : IsInHalfPlaneSmirnov h)
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B)
    (hm_lim : ∀ᵐ ω : ℝ, Tendsto (fun η : ℝ ↦ m ((η : ℂ) + I * (ω : ℂ)))
      (𝓝[>] 0) (𝓝 (m (I * (ω : ℂ))))) :
    IsInHalfPlaneSmirnov (fun s : ℂ ↦ m s * h s) :=
  hh.mul_of_bounded_holomorphic hm_diff hm_le (subseq_tendsto_of_ae_tendsto hm_lim)

/-- `IsInHalfPlaneSmirnov` is closed under multiplication by any function continuous on
`closedRightHalfPlane` and bounded and holomorphic on `openRightHalfPlane`. -/
theorem IsInHalfPlaneSmirnov.mul_of_continuousOn_of_norm_le {m h : ℂ → ℂ} {B : ℝ}
    (hh : IsInHalfPlaneSmirnov h)
    (hm_cont : ContinuousOn m closedRightHalfPlane)
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) :
    IsInHalfPlaneSmirnov (fun s : ℂ ↦ m s * h s) := by
  refine hh.mul_of_ae_tendsto_of_norm_le hm_diff hm_le (Eventually.of_forall fun ω ↦ ?_)
  have hmem : I * (ω : ℂ) ∈ closedRightHalfPlane := imagAxis_mem_closedRightHalfPlane ω
  have h0 : Tendsto (fun η : ℝ ↦ (η : ℂ) + I * (ω : ℂ)) (𝓝 0) (𝓝 (I * (ω : ℂ))) := by
    simpa using (continuous_ofReal.tendsto (0 : ℝ)).add tendsto_const_nhds
  have hpath : Tendsto (fun η : ℝ ↦ (η : ℂ) + I * (ω : ℂ)) (𝓝[>] 0)
      (𝓝[closedRightHalfPlane] (I * (ω : ℂ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦
        openRightHalfPlane_subset_closedRightHalfPlane (vertical_mem_openRightHalfPlane hη ω)⟩
  exact (hm_cont (I * (ω : ℂ)) hmem).tendsto.comp hpath

/-- Division by `φ + 1` preserves `IsInHalfPlaneSmirnov` whenever `φ` is holomorphic on
`openRightHalfPlane`, maps `openRightHalfPlane` into `closedRightHalfPlane`, and admits vertical
subsequence boundary limits. -/
theorem IsInHalfPlaneSmirnov.div_add_one {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ_diff : DifferentiableOn ℂ φ openRightHalfPlane)
    (hφ_maps : MapsTo φ openRightHalfPlane closedRightHalfPlane)
    (hφ_lim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ φ ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (φ (I * (ω : ℂ))))) :
    IsInHalfPlaneSmirnov (fun s : ℂ ↦ h s / (φ s + 1)) := by
  have hm_diff : DifferentiableOn ℂ (fun s : ℂ ↦ (φ s + 1)⁻¹) openRightHalfPlane :=
    (hφ_diff.add (differentiableOn_const 1)).inv fun s hs ↦
      add_one_ne_zero_of_mem_closedRightHalfPlane (hφ_maps hs)
  have hm_le : ∀ s ∈ openRightHalfPlane, ‖(φ s + 1)⁻¹‖ ≤ (1 : ℝ) := fun s hs ↦
    norm_inv_add_one_le_one_of_mem_closedRightHalfPlane (hφ_maps hs)
  have hm_lim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ (φ ((u (sub k) : ℂ) + I * (ω : ℂ)) + 1)⁻¹)
          atTop (𝓝 ((φ (I * (ω : ℂ)) + 1)⁻¹)) := by
    intro u hu_pos hu_lim
    obtain ⟨sub, hsub, hae⟩ := hφ_lim u hu_pos hu_lim
    refine ⟨sub, hsub, ?_⟩
    filter_upwards [hae] with ω hω
    have hre_lim : Tendsto (fun k : ℕ ↦ (φ ((u (sub k) : ℂ) + I * (ω : ℂ))).re)
        atTop (𝓝 ((φ (I * (ω : ℂ))).re)) :=
      Complex.continuous_re.continuousAt.tendsto.comp hω
    have hre_nonneg : 0 ≤ (φ (I * (ω : ℂ))).re :=
      ge_of_tendsto' hre_lim fun k ↦
        mem_closedRightHalfPlane_iff.mp
          (hφ_maps (vertical_mem_openRightHalfPlane (hu_pos (sub k)) ω))
    have hne : φ (I * (ω : ℂ)) + 1 ≠ 0 :=
      add_one_ne_zero_of_mem_closedRightHalfPlane (mem_closedRightHalfPlane_iff.mpr hre_nonneg)
    exact (hω.add tendsto_const_nhds).inv₀ hne
  exact (hh.mul_of_bounded_holomorphic hm_diff hm_le hm_lim).congr fun _ _ ↦
    (div_eq_inv_mul _ _).symm

end SmirnovClass

/-! ### Rational-Growth and Hardy Membership Criteria -/

section Membership

/-- Rational-growth criterion for `IsInHalfPlaneSmirnov`: if `h` is holomorphic on
`openRightHalfPlane` with vertical subsequence boundary limits on `iℝ` and `s ↦ s ^ r * h s /
(s + 1) ^ m` satisfies `HasHalfPlaneVerticalL2Bound` for some `r, m : ℕ`, then
`IsInHalfPlaneSmirnov h`. -/
theorem IsInHalfPlaneSmirnov.of_rational_hasHalfPlaneVerticalL2Bound {h : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ h openRightHalfPlane)
    (hlim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ h ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (h (I * (ω : ℂ)))))
    {r m : ℕ} (hbound : HasHalfPlaneVerticalL2Bound (fun s : ℂ ↦ s ^ r * h s / (s + 1) ^ m)) :
    IsInHalfPlaneSmirnov h := by
  refine ⟨hdiff, aestronglyMeasurable_boundary_of_subseq hdiff hlim, hlim, ?_⟩
  let N : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let δ : ℕ → ℝ := fun k ↦ (N k)⁻¹
  have hN_pos : ∀ k : ℕ, 0 < N k := fun k ↦ by dsimp [N]; positivity
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ inv_pos.mpr (hN_pos k)
  let w : ℕ → ℂ → ℂ := fun k s ↦
    (s / (s + (δ k : ℂ))) ^ r * ((N k : ℂ) / (s + (N k : ℂ))) ^ m
  have hs_ne : ∀ s ∈ openRightHalfPlane, s ≠ 0 := fun s hs h0 ↦ by
    have hre := mem_openRightHalfPlane_iff.mp hs; rw [h0, zero_re] at hre; linarith
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ((differentiableOn_id.div (differentiableOn_id.add (differentiableOn_const _))
      (fun _ hs ↦ add_ne_zero_of_pos (hδ_pos k) hs)).pow r).mul
      ((((differentiableOn_const _).div (differentiableOn_id.add (differentiableOn_const _))
        (fun _ hs ↦ add_ne_zero_of_pos (hN_pos k) hs))).pow m)
  · intro k s hs
    have hw_ne : w k s ≠ 0 :=
      mul_ne_zero (pow_ne_zero r (div_ne_zero (hs_ne s hs) (add_ne_zero_of_pos (hδ_pos k) hs)))
        (pow_ne_zero m (div_ne_zero (Complex.ofReal_ne_zero.mpr (hN_pos k).ne')
          (add_ne_zero_of_pos (hN_pos k) hs)))
    have hnorm₁ : ‖s / (s + (δ k : ℂ))‖ ≤ 1 := by
      rw [norm_div]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      simp only [Complex.normSq_apply, add_re, ofReal_re, add_im, ofReal_im, add_zero]
      nlinarith [mem_openRightHalfPlane_iff.mp hs, hδ_pos k]
    have hnorm₂ : ‖(N k : ℂ) / (s + (N k : ℂ))‖ ≤ 1 := by
      rw [norm_div, Complex.norm_of_nonneg (hN_pos k).le]
      exact div_le_one_of_le₀ (le_norm_add_of_pos (hN_pos k) hs) (norm_nonneg _)
    refine ⟨hw_ne, ?_⟩
    dsimp [w]; rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) m)
      (pow_le_one₀ (norm_nonneg _) hnorm₁)).trans (pow_le_one₀ (norm_nonneg _) hnorm₂)
  · intro s hs
    have hδ_c : Tendsto (fun k : ℕ ↦ (δ k : ℂ)) atTop (𝓝 0) := tendsto_ofReal_inv_nat_add_one
    have hlim₁ : Tendsto (fun k : ℕ ↦ (s / (s + (δ k : ℂ))) ^ r) atTop (𝓝 1) := by
      have hbase : Tendsto (fun k : ℕ ↦ s / (s + (δ k : ℂ))) atTop (𝓝 (s / (s + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hδ_c) (by simpa using hs_ne s hs)
      rw [add_zero, div_self (hs_ne s hs)] at hbase
      simpa using hbase.pow r
    have hlim₂ : Tendsto (fun k : ℕ ↦ ((N k : ℂ) / (s + (N k : ℂ))) ^ m) atTop (𝓝 1) := by
      have heq : ∀ k : ℕ, (N k : ℂ) / (s + (N k : ℂ)) = (s * (δ k : ℂ) + 1)⁻¹ := fun k ↦ by
        have hNk_ne : (N k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hN_pos k).ne'
        have hNδ : (N k : ℂ) * (δ k : ℂ) = 1 := by
          dsimp [δ]; rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hN_pos k).ne', Complex.ofReal_one]
        have hden : s + (N k : ℂ) = (N k : ℂ) * (s * (δ k : ℂ) + 1) := by
          calc s + (N k : ℂ) = s * ((N k : ℂ) * (δ k : ℂ)) + (N k : ℂ) := by rw [hNδ, mul_one]
            _ = (N k : ℂ) * (s * (δ k : ℂ) + 1) := by ring
        rw [hden, div_mul_eq_div_div, div_self hNk_ne, one_div]
      simp_rw [heq]
      have hbase : Tendsto (fun k : ℕ ↦ (s * (δ k : ℂ) + 1)⁻¹) atTop (𝓝 ((s * 0 + 1)⁻¹)) :=
        ((tendsto_const_nhds.mul hδ_c).add tendsto_const_nhds).inv₀ (by simp)
      simpa using hbase.pow m
    simpa [w] using hlim₁.mul hlim₂
  · intro k
    let R : ℂ → ℂ := fun s ↦
      (s + (δ k : ℂ))⁻¹ ^ r * (((N k : ℂ) * (s + 1)) / (s + (N k : ℂ))) ^ m * (s + 1)⁻¹
    have hR_diff : DifferentiableOn ℂ R openRightHalfPlane :=
      ((((differentiableOn_id.add (differentiableOn_const _)).inv
        (fun _ hs ↦ add_ne_zero_of_pos (hδ_pos k) hs)).pow r).mul
        ((((differentiableOn_const _).mul (differentiableOn_id.add (differentiableOn_const 1))).div
          (differentiableOn_id.add (differentiableOn_const _))
          (fun _ hs ↦ add_ne_zero_of_pos (hN_pos k) hs)).pow m)).mul
        ((differentiableOn_id.add (differentiableOn_const 1)).inv fun _ hs ↦
          add_one_ne_zero_of_mem_closedRightHalfPlane
            (openRightHalfPlane_subset_closedRightHalfPlane hs))
    have hR_le : ∀ s ∈ openRightHalfPlane, ‖R s‖ ≤ (N k) ^ r * (2 * N k) ^ m := by
      intro s hs
      have hb₁ : ‖(s + (δ k : ℂ))⁻¹‖ ≤ N k := by
        rw [norm_inv]; simpa [δ] using inv_anti₀ (hδ_pos k) (le_norm_add_of_pos (hδ_pos k) hs)
      have hb₂ : ‖((N k : ℂ) * (s + 1)) / (s + (N k : ℂ))‖ ≤ 2 * N k := by
        have hsplit : (s + 1) / (s + (N k : ℂ)) = 1 - (k : ℂ) / (s + (N k : ℂ)) := by
          rw [one_sub_div (add_ne_zero_of_pos (hN_pos k) hs)]
          congr 1; dsimp [N]; push_cast; ring
        have hk_div : ‖(k : ℂ) / (s + (N k : ℂ))‖ ≤ 1 := by
          rw [norm_div, Complex.norm_natCast]
          exact div_le_one_of_le₀
            ((by dsimp [N]; linarith : (k : ℝ) ≤ N k).trans (le_norm_add_of_pos (hN_pos k) hs))
            (norm_nonneg _)
        have hquo : ‖(s + 1) / (s + (N k : ℂ))‖ ≤ 2 := by
          rw [hsplit]
          calc ‖(1 : ℂ) - (k : ℂ) / (s + (N k : ℂ))‖
              ≤ ‖(1 : ℂ)‖ + ‖(k : ℂ) / (s + (N k : ℂ))‖ := norm_sub_le _ _
            _ ≤ 2 := by rw [norm_one]; linarith
        rw [mul_div_assoc, norm_mul, Complex.norm_of_nonneg (hN_pos k).le, mul_comm 2 (N k)]
        exact mul_le_mul_of_nonneg_left hquo (hN_pos k).le
      have hb₃ : ‖(s + 1)⁻¹‖ ≤ 1 :=
        norm_inv_add_one_le_one_of_mem_closedRightHalfPlane
          (openRightHalfPlane_subset_closedRightHalfPlane hs)
      dsimp [R]; rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc ‖(s + (δ k : ℂ))⁻¹‖ ^ r * ‖((N k : ℂ) * (s + 1)) / (s + (N k : ℂ))‖ ^ m * ‖(s + 1)⁻¹‖
          ≤ (N k) ^ r * (2 * N k) ^ m * 1 := by gcongr
        _ = (N k) ^ r * (2 * N k) ^ m := mul_one _
    refine (hbound.mul_of_norm_le hR_diff hR_le).congr fun s hs ↦ ?_
    dsimp [R, w]
    have hs1 : s + 1 ≠ 0 := add_one_ne_zero_of_mem_closedRightHalfPlane
      (openRightHalfPlane_subset_closedRightHalfPlane hs)
    have hsδ : s + (δ k : ℂ) ≠ 0 := add_ne_zero_of_pos (hδ_pos k) hs
    have hsN : s + (N k : ℂ) ≠ 0 := add_ne_zero_of_pos (hN_pos k) hs
    rw [inv_pow, div_pow, mul_pow, div_pow, div_pow]
    field_simp [hs1, hsδ, hsN]

/-- Rational-growth criterion for `IsInHalfPlaneSmirnov` under almost-everywhere vertical boundary
limits. -/
theorem IsInHalfPlaneSmirnov.of_ae_tendsto_of_rational_hasHalfPlaneVerticalL2Bound {h : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ h openRightHalfPlane)
    (hlim : ∀ᵐ ω : ℝ, Tendsto (fun η : ℝ ↦ h ((η : ℂ) + I * (ω : ℂ)))
      (𝓝[>] 0) (𝓝 (h (I * (ω : ℂ)))))
    {r m : ℕ} (hbound : HasHalfPlaneVerticalL2Bound (fun s : ℂ ↦ s ^ r * h s / (s + 1) ^ m)) :
    IsInHalfPlaneSmirnov h :=
  of_rational_hasHalfPlaneVerticalL2Bound hdiff (subseq_tendsto_of_ae_tendsto hlim) hbound

/-- Every function satisfying `HasHalfPlaneVerticalL2Bound` with vertical subsequence boundary
limits on `iℝ` belongs to `IsInHalfPlaneSmirnov`. -/
theorem isInHalfPlaneSmirnov_of_hasHalfPlaneVerticalL2Bound {h : ℂ → ℂ}
    (hbound : HasHalfPlaneVerticalL2Bound h)
    (hlim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ h ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (h (I * (ω : ℂ))))) :
    IsInHalfPlaneSmirnov h :=
  IsInHalfPlaneSmirnov.of_rational_hasHalfPlaneVerticalL2Bound
    (hasHalfPlaneVerticalL2Bound_iff.mp hbound).1 hlim
    (r := 0) (m := 0) (hbound.congr fun _ _ ↦ by simp)

/-- Every function in `IsInHalfPlaneHardy` belongs to `IsInHalfPlaneSmirnov`. -/
theorem IsInHalfPlaneHardy.isInHalfPlaneSmirnov {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    IsInHalfPlaneSmirnov F := by
  refine isInHalfPlaneSmirnov_of_hasHalfPlaneVerticalL2Bound hF.hasHalfPlaneVerticalL2Bound ?_
  intro u hu_pos hu_lim
  exact exists_seq_ae_of_tendsto_integral_sq
    (fun k ↦ (memLp_two_iff_integrable_sq_norm
      (hF.continuous_vertical (hu_pos k)).aestronglyMeasurable).mpr
      (hF.integrable_sq_vertical (hu_pos k)))
    ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable_boundary).mpr
      hF.integrable_sq_boundary)
    (hF.tendsto_boundary.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_pos⟩))

namespace HalfPlaneH2Space

/-- For every bundled Hardy element `F : HalfPlaneH2Space`, its canonical extension
`canonicalExt F` belongs to `IsInHalfPlaneSmirnov`. -/
theorem isInHalfPlaneSmirnov_canonicalExt (F : HalfPlaneH2Space) :
    IsInHalfPlaneSmirnov (canonicalExt F) := by
  have hvb : HasHalfPlaneVerticalL2Bound (canonicalExt F) :=
    (hasHalfPlaneVerticalL2Bound_eval F).congr fun s hs ↦
      (canonicalExt_of_mem_openRightHalfPlane F hs).symm
  refine isInHalfPlaneSmirnov_of_hasHalfPlaneVerticalL2Bound hvb ?_
  intro u hu_pos hu_lim
  have hmem_vert : ∀ k : ℕ,
      MemLp (fun ω : ℝ ↦ eval F ((u k : ℂ) + I * (ω : ℂ))) 2 volume := fun k ↦
    (memLp_two_iff_integrable_sq_norm
      (continuous_vertical_slice (differentiableOn_eval F) (hu_pos k)).aestronglyMeasurable).mpr
      (((hasHalfPlaneVerticalL2Bound_iff.mp
        (hasHalfPlaneVerticalL2Bound_eval F)).2.choose_spec.2 (u k) (hu_pos k)).1)
  have hmem_bdry : MemLp (fun ω : ℝ ↦ canonicalExt F (I * (ω : ℂ))) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      ((measurable_canonicalExt F).comp
        (continuous_const.mul continuous_ofReal).measurable).aestronglyMeasurable).mpr
      (integrable_norm_canonicalExt_sq F)
  obtain ⟨sub, hsub, hae⟩ := exists_seq_ae_of_tendsto_integral_sq hmem_vert hmem_bdry
    ((tendsto_integral_norm_eval_sub_canonicalExt_sq F).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_pos⟩))
  refine ⟨sub, hsub, ?_⟩
  filter_upwards [hae] with ω hω
  refine hω.congr fun k ↦ ?_
  exact (canonicalExt_of_mem_openRightHalfPlane F
    (vertical_mem_openRightHalfPlane (hu_pos (sub k)) ω)).symm

end HalfPlaneH2Space

end Membership

/-! ### Smirnov Boundary-`L²` Maximum Principle and Exponential Non-Membership -/

section SmirnovBoundaryL2

/-- **Smirnov boundary-`L²` theorem**: if `h` belongs to `IsInHalfPlaneSmirnov`, `φ` is holomorphic
on `openRightHalfPlane`, maps `openRightHalfPlane` into `closedRightHalfPlane`, and admits vertical
subsequence boundary limits on `iℝ`, and `ω ↦ ‖h (I * ω) / (φ (I * ω) + 1)‖ ^ 2` is Lebesgue
integrable on `ℝ`, then `s ↦ h s / (φ s + 1)` satisfies `HasHalfPlaneVerticalL2Bound` with uniform
vertical `L²` bound `∫ ω, ‖h (I * ω) / (φ (I * ω) + 1)‖ ^ 2`. -/
theorem isInHalfPlaneSmirnov_div_add_one_of_memLp_boundary {h φ : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h)
    (hφ_diff : DifferentiableOn ℂ φ openRightHalfPlane)
    (hφ_maps : MapsTo φ openRightHalfPlane closedRightHalfPlane)
    (hφ_lim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ φ ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (φ (I * (ω : ℂ)))))
    (hL2 : Integrable (fun ω : ℝ ↦ ‖h (I * (ω : ℂ)) / (φ (I * (ω : ℂ)) + 1)‖ ^ 2) volume) :
    HasHalfPlaneVerticalL2Bound (fun s : ℂ ↦ h s / (φ s + 1)) ∧
      ∀ x : ℝ, 0 < x →
        (∫ ω : ℝ, ‖h ((x : ℂ) + I * (ω : ℂ)) / (φ ((x : ℂ) + I * (ω : ℂ)) + 1)‖ ^ 2) ≤
          ∫ ω : ℝ, ‖h (I * (ω : ℂ)) / (φ (I * (ω : ℂ)) + 1)‖ ^ 2 := by
  obtain ⟨w, hw_diff, hw_bound, hw_lim, hw_L2⟩ := hh.exists_multipliers
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ inv_pos.mpr (by positivity)
  let ψ : ℕ → ℂ → ℂ := fun k s ↦
    (w k s / (1 + (δ k : ℂ) * s)) * (h s / (φ s + 1))
  have hψ_L2 : ∀ k : ℕ, HasHalfPlaneVerticalL2Bound (ψ k) := by
    intro k
    let mk : ℂ → ℂ := fun s ↦ ((s + 1) / (1 + (δ k : ℂ) * s)) * (φ s + 1)⁻¹
    have hmk_diff : DifferentiableOn ℂ mk openRightHalfPlane := by
      refine ((differentiableOn_id.add (differentiableOn_const 1)).div
        ((differentiableOn_const 1).add (differentiableOn_id.const_mul (δ k : ℂ)))
        (fun s hs ↦ one_add_mul_ne_zero_of_pos (hδ_pos k) hs)).mul
        ((hφ_diff.add (differentiableOn_const 1)).inv fun s hs ↦
          add_one_ne_zero_of_mem_closedRightHalfPlane (hφ_maps hs))
    have hmk_le : ∀ s ∈ openRightHalfPlane, ‖mk s‖ ≤ 2 * (k : ℝ) + 1 := by
      intro s hs
      have hNk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hδN : (((k : ℝ) + 1 : ℝ) : ℂ) * (δ k : ℂ) = 1 := by
        dsimp [δ]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hNk_pos.ne', Complex.ofReal_one]
      have hsplit : (s + 1) / (1 + (δ k : ℂ) * s) =
          ((k : ℝ) + 1 : ℂ) - (k : ℂ) / (1 + (δ k : ℂ) * s) := by
        have hden_ne := one_add_mul_ne_zero_of_pos (hδ_pos k) hs
        rw [sub_div' hden_ne]
        congr 1
        calc s + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) * (δ k : ℂ) * s + 1 := by rw [hδN, one_mul]
          _ = ((k : ℝ) + 1 : ℂ) * (1 + (δ k : ℂ) * s) - (k : ℂ) := by push_cast; ring
      have hquo : ‖(s + 1) / (1 + (δ k : ℂ) * s)‖ ≤ 2 * (k : ℝ) + 1 := by
        rw [hsplit]
        have hk_div : ‖(k : ℂ) / (1 + (δ k : ℂ) * s)‖ ≤ (k : ℝ) := by
          rw [norm_div, Complex.norm_natCast]
          exact div_le_self (Nat.cast_nonneg k) (one_le_norm_one_add_mul_of_pos (hδ_pos k) hs)
        have hN_norm : ‖((k : ℝ) + 1 : ℂ)‖ = (k : ℝ) + 1 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg hNk_pos.le]
        calc ‖((k : ℝ) + 1 : ℂ) - (k : ℂ) / (1 + (δ k : ℂ) * s)‖
            ≤ ‖((k : ℝ) + 1 : ℂ)‖ + ‖(k : ℂ) / (1 + (δ k : ℂ) * s)‖ := norm_sub_le _ _
          _ ≤ ((k : ℝ) + 1) + (k : ℝ) := by rw [hN_norm]; linarith
          _ = 2 * (k : ℝ) + 1 := by ring
      have hφ_inv : ‖(φ s + 1)⁻¹‖ ≤ 1 :=
        norm_inv_add_one_le_one_of_mem_closedRightHalfPlane (hφ_maps hs)
      dsimp [mk]
      rw [norm_mul]
      calc ‖(s + 1) / (1 + (δ k : ℂ) * s)‖ * ‖(φ s + 1)⁻¹‖
          ≤ (2 * (k : ℝ) + 1) * 1 :=
            mul_le_mul hquo hφ_inv (norm_nonneg _) (by positivity)
        _ = 2 * (k : ℝ) + 1 := mul_one _
    refine ((hw_L2 k).mul_of_norm_le hmk_diff hmk_le).congr fun s hs ↦ ?_
    dsimp [mk, ψ]
    have hs1 : s + 1 ≠ 0 := add_one_ne_zero_of_mem_closedRightHalfPlane
      (openRightHalfPlane_subset_closedRightHalfPlane hs)
    have hδs : 1 + (δ k : ℂ) * s ≠ 0 := one_add_mul_ne_zero_of_pos (hδ_pos k) hs
    have hφ1 : φ s + 1 ≠ 0 := add_one_ne_zero_of_mem_closedRightHalfPlane (hφ_maps hs)
    field_simp [hs1, hδs, hφ1]
  let M : ℝ := ∫ ω : ℝ, ‖h (I * (ω : ℂ)) / (φ (I * (ω : ℂ)) + 1)‖ ^ 2
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  have hψ_bound : ∀ k : ℕ, ∀ x : ℝ, 0 < x →
      (∫ ω : ℝ, ‖ψ k ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ M := by
    intro k x hx
    let Ψ : HalfPlaneH2Space := HalfPlaneH2Space.mkOfVerticalBound (hψ_L2 k)
    have heval_x : (∫ ω : ℝ, ‖ψ k ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) =
        ∫ ω : ℝ, ‖HalfPlaneH2Space.eval Ψ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [HalfPlaneH2Space.mkOfVerticalBound_eval (hψ_L2 k)
          (vertical_mem_openRightHalfPlane hx ω)])
    rw [heval_x]
    refine (integral_norm_eval_sq_le_canonicalExt Ψ hx).trans ?_
    obtain ⟨u, hu_pos, hu_lim, hu_ae⟩ :=
      HalfPlaneH2Space.exists_seq_tendsto_eval_canonicalExt_ae Ψ
    obtain ⟨sub₁, hsub₁, hh_ae⟩ := hh.tendsto_boundary hu_pos hu_lim
    obtain ⟨sub₂, hsub₂, hφ_ae⟩ :=
      hφ_lim (u ∘ sub₁) (fun n ↦ hu_pos (sub₁ n)) (hu_lim.comp hsub₁.tendsto_atTop)
    refine integral_mono_ae (HalfPlaneH2Space.integrable_norm_canonicalExt_sq Ψ) hL2 ?_
    filter_upwards [hu_ae, hh_ae, hφ_ae] with ω hω_Ψ hω_h hω_φ
    let v : ℕ → ℝ := fun n ↦ u (sub₁ (sub₂ n))
    have hv_pos : ∀ n : ℕ, 0 < v n := fun n ↦ hu_pos (sub₁ (sub₂ n))
    have hlim_left : Tendsto (fun n : ℕ ↦ ‖ψ k ((v n : ℂ) + I * (ω : ℂ))‖)
        atTop (𝓝 ‖HalfPlaneH2Space.canonicalExt Ψ (I * (ω : ℂ))‖) := by
      have hsub_Ψ := (hω_Ψ.comp (hsub₁.comp hsub₂).tendsto_atTop).norm
      refine hsub_Ψ.congr fun n ↦ ?_
      dsimp only [v, Function.comp_apply]
      rw [HalfPlaneH2Space.mkOfVerticalBound_eval (hψ_L2 k)
        (vertical_mem_openRightHalfPlane (hv_pos n) ω)]
    have hre_nonneg : 0 ≤ (φ (I * (ω : ℂ))).re :=
      ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hω_φ) fun n ↦
        mem_closedRightHalfPlane_iff.mp
          (hφ_maps (vertical_mem_openRightHalfPlane (hv_pos n) ω))
    have hφ_bdry_ne : φ (I * (ω : ℂ)) + 1 ≠ 0 :=
      add_one_ne_zero_of_mem_closedRightHalfPlane (mem_closedRightHalfPlane_iff.mpr hre_nonneg)
    have hlim_right : Tendsto
        (fun n : ℕ ↦ ‖h ((v n : ℂ) + I * (ω : ℂ)) / (φ ((v n : ℂ) + I * (ω : ℂ)) + 1)‖)
        atTop (𝓝 ‖h (I * (ω : ℂ)) / (φ (I * (ω : ℂ)) + 1)‖) :=
      (((hω_h.comp hsub₂.tendsto_atTop).div (hω_φ.add tendsto_const_nhds) hφ_bdry_ne)).norm
    have hstep : ∀ n : ℕ, ‖ψ k ((v n : ℂ) + I * (ω : ℂ))‖ ≤
        ‖h ((v n : ℂ) + I * (ω : ℂ)) / (φ ((v n : ℂ) + I * (ω : ℂ)) + 1)‖ := by
      intro n
      have hsn := vertical_mem_openRightHalfPlane (hv_pos n) ω
      have hw_le : ‖w k ((v n : ℂ) + I * (ω : ℂ)) /
          (1 + (δ k : ℂ) * ((v n : ℂ) + I * (ω : ℂ)))‖ ≤ 1 := by
        rw [norm_div]
        exact div_le_one_of_le₀
          ((hw_bound k _ hsn).2.trans (one_le_norm_one_add_mul_of_pos (hδ_pos k) hsn))
          (norm_nonneg _)
      dsimp only [ψ]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hw_le
    have hnorm_le := le_of_tendsto_of_tendsto hlim_left hlim_right (Eventually.of_forall hstep)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hg₀_diff : DifferentiableOn ℂ (fun s : ℂ ↦ h s / (φ s + 1)) openRightHalfPlane :=
    hh.differentiableOn.div (hφ_diff.add (differentiableOn_const 1)) fun s hs ↦
      add_one_ne_zero_of_mem_closedRightHalfPlane (hφ_maps hs)
  have hmain : ∀ x : ℝ, 0 < x →
      Integrable (fun ω : ℝ ↦
        ‖h ((x : ℂ) + I * (ω : ℂ)) / (φ ((x : ℂ) + I * (ω : ℂ)) + 1)‖ ^ 2) volume ∧
      (∫ ω : ℝ, ‖h ((x : ℂ) + I * (ω : ℂ)) / (φ ((x : ℂ) + I * (ω : ℂ)) + 1)‖ ^ 2) ≤ M := by
    intro x hx
    let g₀ : ℝ → ℝ := fun ω ↦
      ‖h ((x : ℂ) + I * (ω : ℂ)) / (φ ((x : ℂ) + I * (ω : ℂ)) + 1)‖ ^ 2
    let g : ℕ → ℝ → ℝ := fun k ω ↦ ‖ψ k ((x : ℂ) + I * (ω : ℂ))‖ ^ 2
    have hg₀_cont : Continuous g₀ :=
      (continuous_vertical_slice hg₀_diff hx).norm.pow 2
    have hg_meas : ∀ k : ℕ, Measurable (fun ω : ℝ ↦ ENNReal.ofReal (g k ω)) := fun k ↦
      ((continuous_vertical_slice
        (hasHalfPlaneVerticalL2Bound_iff.mp (hψ_L2 k)).1 hx).norm.pow 2).measurable.ennreal_ofReal
    have hpt : ∀ ω : ℝ,
        liminf (fun k : ℕ ↦ ENNReal.ofReal (g k ω)) atTop = ENNReal.ofReal (g₀ ω) := by
      intro ω
      let s : ℂ := (x : ℂ) + I * (ω : ℂ)
      have hs : s ∈ openRightHalfPlane := vertical_mem_openRightHalfPlane hx ω
      have hden_lim : Tendsto (fun k : ℕ ↦ 1 + (δ k : ℂ) * s) atTop (𝓝 1) := by
        simpa [δ] using
          tendsto_const_nhds.add (tendsto_ofReal_inv_nat_add_one.mul tendsto_const_nhds)
      have hmul_lim : Tendsto (fun k : ℕ ↦ w k s / (1 + (δ k : ℂ) * s)) atTop (𝓝 1) := by
        have h1 := (hw_lim s hs).div hden_lim one_ne_zero
        rwa [div_self one_ne_zero] at h1
      have hψ_lim : Tendsto (fun k : ℕ ↦ ψ k s) atTop (𝓝 (h s / (φ s + 1))) := by
        have h1 := hmul_lim.mul (tendsto_const_nhds (x := h s / (φ s + 1)))
        rwa [one_mul] at h1
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((hψ_lim.norm).pow 2)).liminf_eq
    have hlint_k : ∀ k : ℕ, (∫⁻ ω : ℝ, ENNReal.ofReal (g k ω)) ≤ ENNReal.ofReal M := by
      intro k
      have hk_int := ((hasHalfPlaneVerticalL2Bound_iff.mp (hψ_L2 k)).2.choose_spec.2 x hx).1
      rw [← ofReal_integral_eq_lintegral_ofReal hk_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hψ_bound k x hx)
    have hlint_le : (∫⁻ ω : ℝ, ENNReal.ofReal (g₀ ω)) ≤ ENNReal.ofReal M := by
      calc ∫⁻ ω : ℝ, ENNReal.ofReal (g₀ ω)
          = ∫⁻ ω : ℝ, liminf (fun k : ℕ ↦ ENNReal.ofReal (g k ω)) atTop := by
            simp_rw [hpt]
        _ ≤ liminf (fun k : ℕ ↦ ∫⁻ ω : ℝ, ENNReal.ofReal (g k ω)) atTop :=
            lintegral_liminf_le hg_meas
        _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal M) atTop :=
            liminf_le_liminf (Eventually.of_forall hlint_k)
        _ = ENNReal.ofReal M := liminf_const (ENNReal.ofReal M)
    have hg₀_int : Integrable g₀ volume := by
      refine ⟨hg₀_cont.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hg₀_int, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hM_nonneg,
      ofReal_integral_eq_lintegral_ofReal hg₀_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint_le
  exact ⟨hasHalfPlaneVerticalL2Bound_iff.mpr ⟨hg₀_diff, M, hM_nonneg, hmain⟩,
    fun x hx ↦ (hmain x hx).2⟩

/-- **Smirnov's Hardy-extension principle**: if `h` belongs to `IsInHalfPlaneSmirnov` and
`ω ↦ ‖h (I * ω)‖ ^ 2` is Lebesgue integrable on `ℝ`, then `HasHalfPlaneVerticalL2Bound h`. -/
theorem hasHalfPlaneVerticalL2Bound_of_isInHalfPlaneSmirnov_of_integrable {h : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h)
    (hL2 : Integrable (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) volume) :
    HasHalfPlaneVerticalL2Bound h := by
  have h := (isInHalfPlaneSmirnov_div_add_one_of_memLp_boundary hh
    (differentiableOn_const (0 : ℂ))
    (fun _ _ ↦ by rw [mem_closedRightHalfPlane_iff]; simp)
    (fun _ _ _ ↦ ⟨id, strictMono_id, Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩)
    (by simpa using hL2)).1
  exact h.congr fun _ _ ↦ by simp

/-- Vertical `L²` norm bound by the boundary `L²` integral for functions in `IsInHalfPlaneSmirnov`
with square-integrable boundary trace. -/
theorem integral_norm_sq_vertical_le_of_isInHalfPlaneSmirnov_of_integrable {h : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h)
    (hL2 : Integrable (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) volume) {x : ℝ} (hx : 0 < x) :
    (∫ ω : ℝ, ‖h ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ ∫ ω : ℝ, ‖h (I * (ω : ℂ))‖ ^ 2 := by
  have h := (isInHalfPlaneSmirnov_div_add_one_of_memLp_boundary hh
    (differentiableOn_const (0 : ℂ))
    (fun _ _ ↦ by rw [mem_closedRightHalfPlane_iff]; simp)
    (fun _ _ _ ↦ ⟨id, strictMono_id, Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩)
    (by simpa using hL2)).2 x hx
  simpa using h

/-- Realization in `HalfPlaneH2Space` of any member of `IsInHalfPlaneSmirnov` with
square-integrable boundary trace, matching both interior evaluations and almost-everywhere boundary
values. -/
theorem exists_halfPlaneH2Space_of_isInHalfPlaneSmirnov_of_integrable {h : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h)
    (hL2 : Integrable (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) volume) :
    ∃ F : HalfPlaneH2Space,
      (∀ s ∈ openRightHalfPlane, HalfPlaneH2Space.eval F s = h s) ∧
      (∀ᵐ ω : ℝ, HalfPlaneH2Space.canonicalExt F (I * (ω : ℂ)) = h (I * (ω : ℂ))) ∧
      ‖F‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖h (I * (ω : ℂ))‖ ^ 2 := by
  have hvb := hasHalfPlaneVerticalL2Bound_of_isInHalfPlaneSmirnov_of_integrable hh hL2
  let F : HalfPlaneH2Space := HalfPlaneH2Space.mkOfVerticalBound hvb
  have heval : ∀ s ∈ openRightHalfPlane, HalfPlaneH2Space.eval F s = h s := fun s hs ↦
    HalfPlaneH2Space.mkOfVerticalBound_eval hvb hs
  have hae : ∀ᵐ ω : ℝ, HalfPlaneH2Space.canonicalExt F (I * (ω : ℂ)) = h (I * (ω : ℂ)) :=
    (HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt F).ae_eq_boundary_of_eqOn hh
      fun s hs ↦ (HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane F hs).trans
        (heval s hs)
  refine ⟨F, heval, hae, ?_⟩
  rw [HalfPlaneH2Space.norm_sq_eq_integral_canonicalExt F]
  congr 1
  exact integral_congr_ae (hae.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω])

/-- The complex exponential `Complex.exp` does not belong to `IsInHalfPlaneSmirnov`. -/
theorem not_isInHalfPlaneSmirnov_exp : ¬ IsInHalfPlaneSmirnov Complex.exp := by
  intro hexp
  have hbdry_eq : (fun ω : ℝ ↦ ‖Complex.exp (I * (ω : ℂ)) / (I * (ω : ℂ) + 1)‖ ^ 2) =
      fun ω : ℝ ↦ ‖(I * (ω : ℂ) + 1)⁻¹‖ ^ 2 := funext fun ω ↦ by
    rw [norm_div, norm_inv, mul_comm I (ω : ℂ), Complex.norm_exp_ofReal_mul_I, one_div]
  have hL2 : Integrable (fun ω : ℝ ↦
      ‖Complex.exp (I * (ω : ℂ)) / (I * (ω : ℂ) + 1)‖ ^ 2) volume := by
    rw [hbdry_eq]
    exact isRealHalfPlaneHardy_inv_add_one.isInHalfPlaneHardy.integrable_sq_boundary
  have hvb : HasHalfPlaneVerticalL2Bound (fun s : ℂ ↦ Complex.exp s / (s + 1)) :=
    (isInHalfPlaneSmirnov_div_add_one_of_memLp_boundary hexp differentiableOn_id
      (fun _ hs ↦ openRightHalfPlane_subset_closedRightHalfPlane hs)
      (subseq_tendsto_of_ae_tendsto (Eventually.of_forall fun ω ↦ by
        have h0 : Tendsto (fun η : ℝ ↦ (η : ℂ) + I * (ω : ℂ)) (𝓝 0) (𝓝 (I * (ω : ℂ))) := by
          simpa using (continuous_ofReal.tendsto (0 : ℝ)).add tendsto_const_nhds
        exact h0.mono_left nhdsWithin_le_nhds))
      hL2).1
  obtain ⟨_, M, hM0, hM⟩ := hasHalfPlaneVerticalL2Bound_iff.mp hvb
  let x : ℝ := max 1 (3 * (M + 1))
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  obtain ⟨hint, hle⟩ := hM x hx0
  have hlow_pt : ∀ ω ∈ Icc (-1 : ℝ) 1,
      Real.exp (2 * x) / (2 * (x + 1) ^ 2) ≤
        ‖Complex.exp ((x : ℂ) + I * (ω : ℂ)) / ((x : ℂ) + I * (ω : ℂ) + 1)‖ ^ 2 := by
    intro ω hω
    have hω_sq : ω ^ 2 ≤ 1 := by
      rcases hω with ⟨h1, h2⟩
      nlinarith
    have hnum : ‖Complex.exp ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 = Real.exp (2 * x) := by
      rw [Complex.norm_exp, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_zero, add_zero, ← Real.exp_natCast_mul, Nat.cast_ofNat]
    have hden : ‖(x : ℂ) + I * (ω : ℂ) + 1‖ ^ 2 ≤ 2 * (x + 1) ^ 2 := by
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
        ofReal_im, mul_zero, sub_zero, one_re, add_im, ofReal_im, mul_im, one_mul, one_im,
        zero_add, add_zero]
      nlinarith
    have hden_pos : 0 < ‖(x : ℂ) + I * (ω : ℂ) + 1‖ ^ 2 := by
      have hne := add_one_ne_zero_of_mem_closedRightHalfPlane
        (openRightHalfPlane_subset_closedRightHalfPlane (vertical_mem_openRightHalfPlane hx0 ω))
      positivity
    rw [norm_div, div_pow, hnum]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden
  have hset_le : Real.exp (2 * x) / (x + 1) ^ 2 ≤
      ∫ ω : ℝ, ‖Complex.exp ((x : ℂ) + I * (ω : ℂ)) / ((x : ℂ) + I * (ω : ℂ) + 1)‖ ^ 2 := by
    have hint_on : IntegrableOn
        (fun ω : ℝ ↦ ‖Complex.exp ((x : ℂ) + I * (ω : ℂ)) / ((x : ℂ) + I * (ω : ℂ) + 1)‖ ^ 2)
        (Icc (-1 : ℝ) 1) volume := hint.integrableOn
    have hconst_int : IntegrableOn
        (fun _ : ℝ ↦ Real.exp (2 * x) / (2 * (x + 1) ^ 2)) (Icc (-1 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    have h1 := setIntegral_mono_on hconst_int hint_on measurableSet_Icc hlow_pt
    have h2 : (∫ ω in Icc (-1 : ℝ) 1,
        ‖Complex.exp ((x : ℂ) + I * (ω : ℂ)) / ((x : ℂ) + I * (ω : ℂ) + 1)‖ ^ 2) ≤
        ∫ ω : ℝ, ‖Complex.exp ((x : ℂ) + I * (ω : ℂ)) / ((x : ℂ) + I * (ω : ℂ) + 1)‖ ^ 2 :=
      setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h1
    have hsimp : ((1 : ℝ) - -1) • (Real.exp (2 * x) / (2 * (x + 1) ^ 2)) =
        Real.exp (2 * x) / (x + 1) ^ 2 := by
      rw [smul_eq_mul]
      field_simp
      ring
    rw [hsimp] at h1
    exact h1.trans h2
  have hexp_cube : (2 * x) ^ 3 / 6 ≤ Real.exp (2 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * x) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at hsum
    have hpos1 : 0 ≤ 2 * x := by positivity
    have hpos2 : 0 ≤ (2 * x) ^ 2 / 2 := by positivity
    linarith
  have hx_bound : x / 3 ≤ Real.exp (2 * x) / (x + 1) ^ 2 := by
    have hxp : 0 < (x + 1) ^ 2 := by positivity
    rw [le_div_iff₀ hxp]
    have hx_add_sq : (x + 1) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    calc x / 3 * (x + 1) ^ 2 ≤ x / 3 * (4 * x ^ 2) := by gcongr
      _ = (2 * x) ^ 3 / 6 := by ring
      _ ≤ Real.exp (2 * x) := hexp_cube
  have hxM : 3 * (M + 1) ≤ x := le_max_right _ _
  linarith [hx_bound.trans (hset_le.trans hle)]

end SmirnovBoundaryL2

/-! ### Uniqueness on Non-Blaschke Sequences -/

section Uniqueness

/-- **Non-Blaschke zero uniqueness in `IsInHalfPlaneSmirnov`**: if `h` belongs to
`IsInHalfPlaneSmirnov` and vanishes along an injective family `z : ι → ℂ` in
`openRightHalfPlane` that is not a half-plane Blaschke sequence, then `h` vanishes on
`openRightHalfPlane`. -/
theorem eqOn_zero_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq {ι : Type*}
    {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h) {z : ι → ℂ}
    (hinj : Function.Injective z) (hz : ¬ IsHalfPlaneBlaschkeSeq z)
    (hmem : ∀ i : ι, z i ∈ openRightHalfPlane) (hzero : ∀ i : ι, h (z i) = 0) :
    EqOn h 0 openRightHalfPlane := by
  obtain ⟨w, _, hw_bound, _, hw_L2⟩ := hh.exists_multipliers
  let D : HalfPlaneH2Space := HalfPlaneH2Space.mkOfVerticalBound (hw_L2 0)
  have hD_zero : ∀ i : ι, HalfPlaneH2Space.eval D (z i) = 0 := by
    intro i
    rw [HalfPlaneH2Space.mkOfVerticalBound_eval (hw_L2 0) (hmem i), hzero i, mul_zero,
      zero_div]
  have hD_eq : D = 0 :=
    HalfPlaneH2Space.eq_zero_of_not_isHalfPlaneBlaschkeSeq hinj hz hmem hD_zero
  intro s hs
  have heval_s : HalfPlaneH2Space.eval D s = 0 := by
    rw [hD_eq, HalfPlaneH2Space.eval_zero]
  rw [HalfPlaneH2Space.mkOfVerticalBound_eval (hw_L2 0) hs] at heval_s
  have hs1 : s + 1 ≠ 0 := add_one_ne_zero_of_mem_closedRightHalfPlane
    (openRightHalfPlane_subset_closedRightHalfPlane hs)
  have hw0 : w 0 s ≠ 0 := (hw_bound 0 s hs).1
  have hmul : w 0 s * h s = 0 := (div_eq_zero_iff.mp heval_s).resolve_right hs1
  exact (mul_eq_zero.mp hmul).resolve_left hw0

/-- **Uniqueness on non-Blaschke sequences in `IsInHalfPlaneSmirnov`**: if `h₁, h₂` belong to
`IsInHalfPlaneSmirnov` and agree on an injective family `z : ι → ℂ` in `openRightHalfPlane`
that is not a half-plane Blaschke sequence, then `h₁` and `h₂` agree on `openRightHalfPlane`. -/
theorem eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq {ι : Type*}
    {h₁ h₂ : ℂ → ℂ} (hh₁ : IsInHalfPlaneSmirnov h₁) (hh₂ : IsInHalfPlaneSmirnov h₂)
    {z : ι → ℂ} (hinj : Function.Injective z) (hz : ¬ IsHalfPlaneBlaschkeSeq z)
    (hmem : ∀ i : ι, z i ∈ openRightHalfPlane) (heq : ∀ i : ι, h₁ (z i) = h₂ (z i)) :
    EqOn h₁ h₂ openRightHalfPlane := by
  have hzero := eqOn_zero_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq
    (hh₁.sub hh₂) hinj hz hmem (fun i ↦ sub_eq_zero.mpr (heq i))
  intro s hs
  exact sub_eq_zero.mp (hzero hs)

end Uniqueness

end Complex
