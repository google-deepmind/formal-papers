module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Meromorphic.Order
import PaperLib.Analysis.UnivalentFunctions.ConvexPolygonApprox
import PaperLib.Analysis.UnivalentFunctions.PolygonExteriorConcave
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Field.Lemmas
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Normed.Group.LocallyBounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Analytic Concavity of Meromorphic Univalent Maps with Convex Complement

This module establishes the analytic concavity inequality for every meromorphic univalent function
on the punctured open unit disc `Metric.ball 0 1 \ {0}` with a simple pole at `0` whose omitted
set `(F '' (Metric.ball 0 1 \ {0}))ᶜ` is convex:
```
0 ≤ (-(1 + ζ * deriv (deriv F) ζ / deriv F ζ)).re
```
for every `ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}`
(`Complex.re_neg_one_add_mul_deriv_div_nonneg_of_convex_compl`).

The proof combines outer polygonal approximation (`Complex.exists_convexHalfPlanePolygon_approx`),
the strict concavity inequality for exterior conformal maps of convex polygons
(`Complex.exists_exterior_concave_map_of_convexHalfPlanePolygon`), and Carathéodory kernel
convergence via Montel's theorem and the equality case of Schwarz's lemma.

All proofs use standard Lean axioms only.
-/

public section

namespace Complex

open Filter Topology

/-! ### Nonemptiness, Compactness, and Normalized Inversion -/

private lemma compl_image_nonempty_of_injOn {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1 \ {0}))
    (hF_inj : Set.InjOn F (Metric.ball (0 : ℂ) 1 \ {0})) :
    (F '' (Metric.ball (0 : ℂ) 1 \ {0}))ᶜ.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  set U : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hinv_diff : Differentiable ℂ (Function.invFunOn F U) :=
    differentiableOn_univ.mp (h ▸ hF_diff.invFunOn hU_open hF_inj)
  have hinv_bdd : Bornology.IsBounded (Set.range (Function.invFunOn F U)) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨1, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hw : w ∈ F '' U := h.symm ▸ Set.mem_univ w
    exact Metric.ball_subset_closedBall (Function.invFunOn_mem hw).1
  have h14 : (1 / 4 : ℂ) ∈ U := ⟨by rw [Metric.mem_ball, dist_zero_right]; norm_num, by norm_num⟩
  have h12 : (1 / 2 : ℂ) ∈ U := ⟨by rw [Metric.mem_ball, dist_zero_right]; norm_num, by norm_num⟩
  have hconst := hinv_diff.apply_eq_apply_of_bounded hinv_bdd (F (1 / 4)) (F (1 / 2))
  rw [hF_inj.leftInvOn_invFunOn h14, hF_inj.leftInvOn_invFunOn h12] at hconst
  norm_num at hconst

private lemma exists_normalized_inv_and_compact_compl {F : ℂ → ℂ} {a : ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1 \ {0}))
    (hF_inj : Set.InjOn F (Metric.ball (0 : ℂ) 1 \ {0}))
    (hF_mero : MeromorphicAt F 0) (hF_ord : meromorphicOrderAt F 0 = (-1 : ℤ))
    (ha : a ∈ (F '' (Metric.ball (0 : ℂ) 1 \ {0}))ᶜ) :
    IsCompact (F '' (Metric.ball (0 : ℂ) 1 \ {0}))ᶜ ∧
      ∃ (u₀ : ℂ) (g₀ : ℂ → ℂ), ‖u₀‖ = 1 ∧ DifferentiableOn ℂ g₀ (Metric.ball 0 1) ∧
        Set.BijOn g₀ (Metric.ball 0 1)
          (insert 0 ((fun w : ℂ ↦ (w - a)⁻¹) '' (F '' (Metric.ball (0 : ℂ) 1 \ {0})))) ∧
        g₀ 0 = 0 ∧ 0 < (deriv g₀ 0).re ∧ (deriv g₀ 0).im = 0 ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0}, g₀ w ≠ 0 ∧ F (u₀ * w) = a + (g₀ w)⁻¹ := by
  set U : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
  set K : Set ℂ := (F '' U)ᶜ
  set Ω : Set ℂ := insert 0 ((fun w : ℂ ↦ (w - a)⁻¹) '' (F '' U))
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨h, hh_ana, hh0, hh_eq⟩ := (meromorphicOrderAt_eq_int_iff hF_mero).mp hF_ord
  let g : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (F z - a)⁻¹
  have hg_ev : g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z / (h z - z * a) := by
    have hden_ne : ∀ᶠ z in 𝓝 (0 : ℂ), h z - z * a ≠ 0 :=
      (hh_ana.continuousAt.sub (continuous_id.continuousAt.mul continuousAt_const)).eventually
        (isOpen_ne.mem_nhds (by simpa using hh0))
    have hF_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → F z = z⁻¹ * h z := by
      filter_upwards [eventually_nhdsWithin_iff.mp hh_eq] with z hz hzne
      simpa [zpow_neg_one, smul_eq_mul] using hz hzne
    filter_upwards [hF_ev, hden_ne] with z hzF hzden
    by_cases hz : z = 0
    · simp [g, hz]
    · simp only [g, hz, ↓reduceIte]
      rw [hzF hz, show z⁻¹ * h z - a = z⁻¹ * (h z - z * a) by field_simp [hz],
        mul_inv, inv_inv, div_eq_inv_mul, mul_comm]
  have hg_diff0 : DifferentiableAt ℂ g 0 :=
    (differentiableAt_id.div
      (hh_ana.differentiableAt.sub (differentiableAt_id.mul (differentiableAt_const a)))
      (by simpa using hh0)).congr_of_eventuallyEq hg_ev
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; exact hg_diff0.differentiableWithinAt
    · have hzU : z ∈ U := ⟨hz, hz0⟩
      have hFa : F z - a ≠ 0 := sub_ne_zero.mpr fun hEq ↦ ha ⟨z, hzU, hEq⟩
      have hev : g =ᶠ[𝓝 z] fun w ↦ (F w - a)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw; simp [g, hw]
      exact (((hF_diff.differentiableAt (hU_open.mem_nhds hzU)).sub
        (differentiableAt_const a)).inv hFa).congr_of_eventuallyEq hev |>.differentiableWithinAt
  have hg_ne0 : ∀ z ∈ U, g z ≠ 0 := fun z hz ↦ by
    have hz0 : z ≠ 0 := hz.2
    simp only [g, hz0, ↓reduceIte, ne_eq, inv_eq_zero]
    exact sub_ne_zero.mpr fun hEq ↦ ha ⟨z, hz, hEq⟩
  have hg_bij : Set.BijOn g (Metric.ball 0 1) Ω := by
    refine ⟨fun z hz ↦ ?_, fun z hz w hw hzw ↦ ?_, fun y hy ↦ ?_⟩
    · by_cases hz0 : z = 0
      · simp [g, hz0, Ω]
      · exact Set.mem_insert_of_mem 0 ⟨F z, ⟨z, ⟨hz, hz0⟩, rfl⟩, by simp [g, hz0]⟩
    · by_cases hz0 : z = 0
      · by_cases hw0 : w = 0
        · exact hz0.trans hw0.symm
        · exact absurd (hzw.symm.trans (by simp [g, hz0])) (hg_ne0 w ⟨hw, hw0⟩)
      · by_cases hw0 : w = 0
        · exact absurd (hzw.trans (by simp [g, hw0])) (hg_ne0 z ⟨hz, hz0⟩)
        · simp only [g, hz0, hw0, ↓reduceIte] at hzw
          exact hF_inj ⟨hz, hz0⟩ ⟨hw, hw0⟩ (sub_left_injective (inv_injective hzw))
    · rcases Set.mem_insert_iff.mp hy with rfl | ⟨_, ⟨z, hzU, rfl⟩, rfl⟩
      · exact ⟨0, Metric.mem_ball_self one_pos, by simp [g]⟩
      · have hz0 : z ≠ 0 := hzU.2; exact ⟨z, hzU.1, by simp [g, hz0]⟩
  have hK_closed : IsClosed K :=
    isClosed_compl_iff.mpr
      (TauCeti.isOpen_image_of_differentiableOn_of_injOn hU_open hF_diff hF_inj)
  have hΩ_open : IsOpen Ω := by
    rw [← hg_bij.image_eq]
    exact TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball hg_diff hg_bij.injOn
  have hK_bdd : Bornology.IsBounded K := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ_open 0 (Set.mem_insert 0 _)
    refine (Metric.isBounded_iff_subset_closedBall a).mpr ⟨δ⁻¹, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hwa : w = a
    · subst hwa; simpa using inv_nonneg.mpr hδ_pos.le
    · have hwa_ne : w - a ≠ 0 := sub_ne_zero.mpr hwa
      have hnot_mem : (w - a)⁻¹ ∉ Ω := by
        rintro (h0 | ⟨w', hw', hEq⟩)
        · exact inv_ne_zero hwa_ne h0
        · exact hw ((sub_left_injective (inv_injective hEq)) ▸ hw')
      have hle : δ ≤ ‖(w - a)⁻¹‖ := by
        by_contra hlt
        exact hnot_mem (hδ_sub (by simpa [Metric.mem_ball, dist_zero_right] using not_le.mp hlt))
      rw [norm_inv] at hle
      exact (le_inv_comm₀ hδ_pos (norm_pos_iff.mpr hwa_ne)).mp hle
  have hdg_ne : deriv g 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hg_diff Metric.isOpen_ball hg_bij.injOn
      (Metric.mem_ball_self one_pos)
  set d : ℂ := deriv g 0
  let u₀ : ℂ := starRingEnd ℂ d / (‖d‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg d),
      div_self (norm_ne_zero_iff.mpr hdg_ne)]
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; exact one_ne_zero)
  have hrot_bij : Set.BijOn (fun w : ℂ ↦ u₀ * w) (Metric.ball 0 1) (Metric.ball 0 1) :=
    ⟨fun w hw ↦ by simpa [Metric.mem_ball, dist_zero_right, hu₀_norm] using hw,
      fun _ _ _ _ h ↦ mul_left_cancel₀ hu₀_ne h,
      fun w hw ↦ ⟨u₀⁻¹ * w, by simpa [Metric.mem_ball, dist_zero_right, hu₀_norm] using hw,
        mul_inv_cancel_left₀ hu₀_ne w⟩⟩
  let g₀ : ℂ → ℂ := fun w ↦ g (u₀ * w)
  have hdg₀ : deriv g₀ 0 = (‖d‖ : ℂ) := by
    have hg_hd : HasDerivAt g d (u₀ * 0) := by
      simpa [d] using (hg_diff.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).hasDerivAt
    rw [(show HasDerivAt g₀ (d * u₀) 0 from hg_hd.comp 0
      (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul u₀)).deriv]
    have hdn : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hdg_ne)
    rw [show d * u₀ = (d * starRingEnd ℂ d) / (‖d‖ : ℂ) by dsimp [u₀]; ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; field_simp [hdn]
  refine ⟨Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd, u₀, g₀, hu₀_norm,
    hg_diff.comp ((differentiableOn_const u₀).mul differentiableOn_id) hrot_bij.mapsTo,
    hg_bij.comp hrot_bij, by simp [g₀, g],
    by rw [hdg₀]; simpa using norm_pos_iff.mpr hdg_ne, by rw [hdg₀]; simp, fun w hw ↦ ?_⟩
  have huw : u₀ * w ∈ U := ⟨hrot_bij.mapsTo hw.1, mul_ne_zero hu₀_ne hw.2⟩
  have huw0 : u₀ * w ≠ 0 := huw.2
  exact ⟨hg_ne0 (u₀ * w) huw, by simp only [g₀, g, huw0, ↓reduceIte, inv_inv, add_sub_cancel]⟩

/-! ### Quantitative Separation on Compact Subdiscs and Schwarz Equality -/

private lemma exists_pos_dist_to_compl_on_closedBall {F₀ g₀ : ℂ → ℂ} {K : Set ℂ} {a : ℂ} {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hK_comp : IsCompact K) (ha : a ∈ K)
    (hg₀_diff : DifferentiableOn ℂ g₀ (Metric.ball 0 1)) (hg₀0 : g₀ 0 = 0)
    (hF₀_diff : DifferentiableOn ℂ F₀ (Metric.ball (0 : ℂ) 1 \ {0}))
    (hF₀_disj : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, F₀ z ∉ K)
    (hF₀_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, g₀ z ≠ 0 ∧ F₀ z = a + (g₀ z)⁻¹) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) r \ {0}, ∀ y ∈ K, δ ≤ ‖F₀ z - y‖ := by
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall a).mp hK_comp.isBounded
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_ge : ∀ y ∈ K, ‖y - a‖ ≤ M := fun y hy ↦ by
    have := hM₀ hy
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    exact this.trans (le_max_left _ _)
  have hg₀_cont0 : ContinuousAt g₀ 0 :=
    (hg₀_diff.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).continuousAt
  have hinv_pos : 0 < (M + 1)⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.continuousAt_iff.mp hg₀_cont0 (M + 1)⁻¹ hinv_pos
  set ρ : ℝ := min (r / 2) ρ₀
  have hρ_pos : 0 < ρ := lt_min (half_pos hr.1) hρ₀_pos
  have hρ_lt_r : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr.1)
  set A : Set ℂ := Metric.closedBall (0 : ℂ) r \ Metric.ball 0 ρ
  have hA_sub : A ⊆ Metric.ball (0 : ℂ) 1 \ {0} := fun z hz ↦ by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1 : ‖z‖ ≤ r).trans_lt hr.2
    · intro hz0; subst hz0; exact hz.2 (Metric.mem_ball_self hρ_pos)
  have hA_comp : IsCompact A := (isCompact_closedBall (0 : ℂ) r).diff Metric.isOpen_ball
  have hA_ne : A.Nonempty := ⟨(r : ℂ), by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact not_lt.mpr hρ_lt_r.le⟩
  have hdist_cont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖F₀ p.1 - p.2‖) (A ×ˢ K) :=
    (((hF₀_diff.continuousOn.mono hA_sub).comp continuousOn_fst (fun _ hp ↦ hp.1 :
      Set.MapsTo Prod.fst (A ×ˢ K) A)).sub continuousOn_snd).norm
  obtain ⟨⟨z₁, y₁⟩, ⟨hz₁, hy₁⟩, hmin⟩ :=
    (hA_comp.prod hK_comp).exists_isMinOn (hA_ne.prod ⟨a, ha⟩) hdist_cont
  have hδ₁_pos : 0 < ‖F₀ z₁ - y₁‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ hF₀_disj z₁ (hA_sub hz₁) (hEq.symm ▸ hy₁))
  refine ⟨min 1 ‖F₀ z₁ - y₁‖, lt_min zero_lt_one hδ₁_pos, fun z hz y hy ↦ ?_⟩
  by_cases hzρ : z ∈ Metric.ball (0 : ℂ) ρ
  · refine (min_le_left _ _).trans ?_
    have hzU : z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
      ⟨Metric.closedBall_subset_ball hr.2 hz.1, hz.2⟩
    have ⟨hgne, hFeq⟩ := hF₀_eq z hzU
    have hg_lt : ‖g₀ z‖ < (M + 1)⁻¹ := by
      have h1 := hρ₀ (lt_of_lt_of_le (Metric.mem_ball.mp hzρ) (min_le_right _ _))
      simpa [hg₀0, dist_zero_right] using h1
    have hgt : M + 1 < ‖F₀ z - a‖ := by
      rw [hFeq, add_sub_cancel_left, norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hgne) (by linarith)).mp hg_lt
    have htri : ‖F₀ z - a‖ ≤ ‖F₀ z - y‖ + ‖y - a‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (F₀ z - y) (y - a)
    linarith [hM_ge y hy]
  · exact (min_le_right _ _).trans (hmin (show (z, y) ∈ A ×ˢ K from ⟨⟨hz.1, hzρ⟩, hy⟩))

private lemma schwarz_eq_id_of_deriv_one {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1) :
    Set.EqOn f id (Metric.ball (0 : ℂ) 1) := by
  have hmaps' : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
    simpa [hf0] using hmaps
  have heq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hmaps'
    (Metric.mem_ball_self one_pos) (by simp [dslope_same, hdf0])
  intro z hz
  simpa [hf0, dslope_same, hdf0] using heq hz

private lemma comp_tendstoLocallyUniformlyOn_ball {g₀ : ℂ → ℂ} {ψ : ℕ → ℂ → ℂ}
    (hg₀_diff : DifferentiableOn ℂ g₀ (Metric.ball 0 1))
    (hψ_lim : TendstoLocallyUniformlyOn ψ id atTop (Metric.ball 0 1)) :
    TendstoLocallyUniformlyOn (fun n z ↦ g₀ (ψ n z)) g₀ atTop (Metric.ball 0 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball] at hψ_lim ⊢
  intro C hC_sub hC_comp
  have hC_img : IsCompact (id '' C) := by simpa using hC_comp
  have hg₀_cont : ∀ y ∈ id '' C, ContinuousAt g₀ y := fun y hy ↦
    (hg₀_diff.differentiableAt
      (Metric.isOpen_ball.mem_nhds (hC_sub (by simpa using hy)))).continuousAt
  simpa using hC_img.comp_tendstoUniformlyOn hg₀_cont (hψ_lim C hC_sub hC_comp)

/-! ### Main Theorem -/

/-- Analytic concavity criterion for exterior conformal maps with convex complement: if `F` is
meromorphic at `0` with a simple pole (`meromorphicOrderAt F 0 = -1`), holomorphic and injective on
the punctured open unit disc `Metric.ball 0 1 \ {0}`, and the omitted set
`(F '' (Metric.ball 0 1 \ {0}))ᶜ` is convex, then
`0 ≤ (-(1 + ζ * deriv (deriv F) ζ / deriv F ζ)).re` for every `ζ ∈ Metric.ball 0 1 \ {0}`. -/
theorem re_neg_one_add_mul_deriv_div_nonneg_of_convex_compl {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1 \ {0}))
    (hF_inj : Set.InjOn F (Metric.ball 0 1 \ {0}))
    (hF_mero : MeromorphicAt F 0)
    (hF_ord : meromorphicOrderAt F 0 = (-1 : ℤ))
    (hconv : Convex ℝ (F '' (Metric.ball 0 1 \ {0}))ᶜ)
    {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    0 ≤ (-(1 + ζ * deriv (deriv F) ζ / deriv F ζ)).re := by
  set U : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
  set K : Set ℂ := (F '' U)ᶜ
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hK_ne : K.Nonempty := compl_image_nonempty_of_injOn hF_diff hF_inj
  obtain ⟨a, ha⟩ := hK_ne
  obtain ⟨hK_comp, u₀, g₀, hu₀_norm, hg₀_diff, hg₀_bij, hg₀0, hdg₀_re, hdg₀_im, hF₀_rel⟩ :=
    exists_normalized_inv_and_compact_compl hF_diff hF_inj hF_mero hF_ord ha
  set Ω : Set ℂ := insert 0 ((fun w : ℂ ↦ (w - a)⁻¹) '' (F '' U))
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; exact one_ne_zero)
  let F₀ : ℂ → ℂ := fun w ↦ F (u₀ * w)
  have hrot_U : Set.MapsTo (fun w : ℂ ↦ u₀ * w) U U := fun w hw ↦
    ⟨by simpa [Metric.mem_ball, dist_zero_right, hu₀_norm] using hw.1, mul_ne_zero hu₀_ne hw.2⟩
  have hF₀_diff : DifferentiableOn ℂ F₀ U :=
    hF_diff.comp ((differentiableOn_const u₀).mul differentiableOn_id) hrot_U
  have hF₀_inj : Set.InjOn F₀ U := fun z hz w hw hzw ↦
    mul_left_cancel₀ hu₀_ne (hF_inj (hrot_U hz) (hrot_U hw) hzw)
  have hF₀_disj : ∀ z ∈ U, F₀ z ∉ K := fun z hz hmem ↦ hmem ⟨u₀ * z, hrot_U hz, rfl⟩
  -- Outer polygonal approximation sequence and associated normalized Riemann maps
  have happrox : ∀ m : ℕ, ∃ (P : ConvexHalfPlanePolygon) (g : ℂ → ℂ),
      K ⊆ P.openSet ∧
      (∀ w ∈ P.polySet, ∃ z ∈ K, ‖w - z‖ < 1 / ((m : ℝ) + 1)) ∧
      DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      Set.BijOn g (Metric.ball 0 1) (insert 0 ((fun w : ℂ ↦ (w - a)⁻¹) '' P.polySetᶜ)) ∧
      g 0 = 0 ∧ 0 < (deriv g 0).re ∧ (deriv g 0).im = 0 ∧
      ∀ w ∈ U, 0 < (-(1 + w * deriv (deriv (fun z ↦ a + (g z)⁻¹)) w /
        deriv (fun z ↦ a + (g z)⁻¹) w)).re := fun m ↦ by
    obtain ⟨P, hKP, hP_close⟩ :=
      exists_convexHalfPlanePolygon_approx ⟨a, ha⟩ hK_comp hconv
        (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
    obtain ⟨g, hg_diff, hg_bij, hg0, hdg_re, hdg_im, hconc⟩ :=
      exists_exterior_concave_map_of_convexHalfPlanePolygon P (hKP ha)
    exact ⟨P, g, hKP, hP_close, hg_diff, hg_bij, hg0, hdg_re, hdg_im, hconc⟩
  choose P gm hKP hP_close hgm_diff hgm_bij hgm0 hdgm_re hdgm_im hgm_conc using happrox
  let Ωm : ℕ → Set ℂ := fun m ↦ insert 0 ((fun w : ℂ ↦ (w - a)⁻¹) '' (P m).polySetᶜ)
  have hΩm_sub : ∀ m, Ωm m ⊆ Ω := fun m ↦ by
    refine Set.insert_subset_insert (Set.image_mono fun w hw ↦ ?_)
    by_contra hnot
    have hwK : w ∈ K := hnot
    exact hw (((P m).mem_polySet w).mpr fun k ↦ le_of_lt (((P m).mem_openSet w).mp (hKP m hwK) k))
  -- Subordinate maps ψ m = g₀⁻¹ ∘ gm m on the open unit disc
  let invg₀ : ℂ → ℂ := Function.invFunOn g₀ (Metric.ball 0 1)
  have hinvg₀_diff : DifferentiableOn ℂ invg₀ Ω :=
    hg₀_bij.image_eq ▸ hg₀_diff.invFunOn Metric.isOpen_ball hg₀_bij.injOn
  let ψ : ℕ → ℂ → ℂ := fun m z ↦ invg₀ (gm m z)
  have hψ_maps : ∀ m, Set.MapsTo (ψ m) (Metric.ball 0 1) (Metric.ball 0 1) := fun m z hz ↦
    Function.invFunOn_mem (hg₀_bij.surjOn (hΩm_sub m ((hgm_bij m).mapsTo hz)))
  have hψ_diff : ∀ m, DifferentiableOn ℂ (ψ m) (Metric.ball 0 1) := fun m ↦
    hinvg₀_diff.comp (hgm_diff m) (fun z hz ↦ hΩm_sub m ((hgm_bij m).mapsTo hz))
  have hψ0 : ∀ m, ψ m 0 = 0 := fun m ↦ by
    have h0 : gm m 0 = g₀ 0 := (hgm0 m).trans hg₀0.symm
    change invg₀ (gm m 0) = 0
    rw [h0]
    exact hg₀_bij.injOn.leftInvOn_invFunOn (Metric.mem_ball_self one_pos)
  have hdψ0 : ∀ m, deriv (ψ m) 0 = deriv (gm m) 0 / deriv g₀ 0 := fun m ↦ by
    have h0 : gm m 0 = g₀ 0 := (hgm0 m).trans hg₀0.symm
    have h1 : HasDerivAt invg₀ (deriv g₀ 0)⁻¹ (gm m 0) := by
      rw [h0]
      exact TauCeti.hasDerivAt_invFunOn hg₀_diff Metric.isOpen_ball hg₀_bij.injOn
        (Metric.mem_ball_self one_pos)
    have h2 : HasDerivAt (gm m) (deriv (gm m) 0) 0 :=
      ((hgm_diff m).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).hasDerivAt
    rw [(show HasDerivAt (ψ m) ((deriv g₀ 0)⁻¹ * deriv (gm m) 0) 0 from h1.comp 0 h2).deriv,
      div_eq_inv_mul]
  have hdψ0_re : ∀ m, (deriv (ψ m) 0).re = (deriv (gm m) 0).re / (deriv g₀ 0).re ∧
      (deriv (ψ m) 0).im = 0 := fun m ↦ by
    have h1 : deriv g₀ 0 = ((deriv g₀ 0).re : ℂ) := Complex.ext (by simp) (by simpa using hdg₀_im)
    have h2 : deriv (gm m) 0 = ((deriv (gm m) 0).re : ℂ) :=
      Complex.ext (by simp) (by simpa using hdgm_im m)
    rw [hdψ0 m, h1, h2, ← Complex.ofReal_div]
    exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
  have hdψ0_le : ∀ m, (deriv (ψ m) 0).re ≤ 1 := fun m ↦
    (Complex.re_le_norm _).trans <| Complex.norm_deriv_le_one_of_mapsTo_ball (hψ_diff m)
      (fun z hz ↦ by simpa [hψ0 m] using Metric.ball_subset_closedBall (hψ_maps m hz)) one_pos
  -- Show deriv (ψ m) 0 → 1 using Schwarz's lemma on rescaled inverses
  have hdψ_tendsto : Tendsto (fun m ↦ deriv (ψ m) 0) atTop (𝓝 (1 : ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set r : ℝ := max (1 / 2) (1 - ε / 2)
    have hr : r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_to_compl_on_closedBall hr hK_comp ha hg₀_diff hg₀0
      hF₀_diff hF₀_disj hF₀_rel
    obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hstep : 1 / ((m : ℝ) + 1) < δ := by
      have hm_gt : δ⁻¹ < (m : ℝ) + 1 := by have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
      rw [one_div]; exact (inv_lt_comm₀ (by positivity) hδ_pos).mpr hm_gt
    have hg₀_sub_Ωm : Set.MapsTo g₀ (Metric.closedBall 0 r) (Ωm m) := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; simp [hg₀0, Ωm]
      · refine Set.mem_insert_of_mem 0 ⟨F₀ z, fun hmem ↦ ?_, ?_⟩
        · obtain ⟨y, hyK, hlt⟩ := hP_close m (F₀ z) hmem; linarith [hδ z ⟨hz, hz0⟩ y hyK]
        · have ⟨_, hFeq⟩ := hF₀_rel z ⟨Metric.closedBall_subset_ball hr.2 hz, hz0⟩
          dsimp only [F₀]; rw [hFeq, add_sub_cancel_left, inv_inv]
    let η : ℂ → ℂ := fun z ↦ Function.invFunOn (gm m) (Metric.ball 0 1) (g₀ ((r : ℂ) * z))
    have hr_maps : Set.MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 1) (Metric.closedBall 0 r) :=
      fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le]
        rw [Metric.mem_ball, dist_zero_right] at hz; nlinarith [hr.1]
    have hη_maps : Set.MapsTo η (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz ↦
      Metric.ball_subset_closedBall (Function.invFunOn_mem
        ((hgm_bij m).surjOn (hg₀_sub_Ωm (hr_maps hz))))
    have hη_diff : DifferentiableOn ℂ η (Metric.ball 0 1) := by
      have hinv_m : DifferentiableOn ℂ (Function.invFunOn (gm m) (Metric.ball 0 1)) (Ωm m) := by
        simpa only [(hgm_bij m).image_eq] using
          (hgm_diff m).invFunOn Metric.isOpen_ball (hgm_bij m).injOn
      exact hinv_m.comp (hg₀_diff.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id)
        (fun z hz ↦ Metric.closedBall_subset_ball hr.2 (hr_maps hz)))
        (fun z hz ↦ hg₀_sub_Ωm (hr_maps hz))
    have h0_eq : g₀ ((r : ℂ) * 0) = gm m 0 := by rw [mul_zero, hg₀0, hgm0 m]
    have hη0 : η 0 = 0 := by
      change Function.invFunOn (gm m) (Metric.ball 0 1) (g₀ ((r : ℂ) * 0)) = 0
      rw [h0_eq]; exact (hgm_bij m).injOn.leftInvOn_invFunOn (Metric.mem_ball_self one_pos)
    have hdη0 : deriv η 0 = (deriv (gm m) 0)⁻¹ * (deriv g₀ 0 * (r : ℂ)) := by
      have h1 : HasDerivAt (Function.invFunOn (gm m) (Metric.ball 0 1))
          (deriv (gm m) 0)⁻¹ (g₀ ((r : ℂ) * 0)) := by
        rw [h0_eq]
        exact TauCeti.hasDerivAt_invFunOn (hgm_diff m) Metric.isOpen_ball (hgm_bij m).injOn
          (Metric.mem_ball_self one_pos)
      have h2 : HasDerivAt g₀ (deriv g₀ 0) ((r : ℂ) * 0) := by
        simpa using (hg₀_diff.differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).hasDerivAt
      exact (h1.comp 0 (h2.comp 0 (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)))).deriv
    have hschwarz : ‖deriv η 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hη_diff (by simpa [hη0] using hη_maps) one_pos
    have hnorm_re : ∀ z : ℂ, 0 < z.re → z.im = 0 → ‖z‖ = z.re := fun z hre him ↦ by
      have hz : z = (z.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm (by simpa using him)
      conv_lhs => rw [hz]
      rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
    have hr_le : r ≤ (deriv (ψ m) 0).re := by
      rw [hdη0, norm_mul, norm_inv, norm_mul, hnorm_re _ hdg₀_re hdg₀_im,
        hnorm_re _ (hdgm_re m) (hdgm_im m), Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        ← div_eq_inv_mul] at hschwarz
      have hmul : (deriv g₀ 0).re * r ≤ (deriv (gm m) 0).re := (div_le_one (hdgm_re m)).mp hschwarz
      rw [(hdψ0_re m).1, le_div_iff₀ hdg₀_re]; linarith
    have hdiff_eq : deriv (ψ m) 0 - 1 = (((deriv (ψ m) 0).re - 1 : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [(hdψ0_re m).2])
    rw [dist_eq_norm, hdiff_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (hdψ0_le m))]
    linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]
  -- Extract a locally uniformly convergent subsequence by Montel's theorem and identify the limit
  have hψ_bdd : TauCeti.IsLocallyBoundedOn ψ (Metric.ball 0 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := 1) fun m z hz ↦
      le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hψ_maps m hz)
  obtain ⟨φ, ψ_lim, hφ_mono, hψ_lim_diff, hψ_lim⟩ :=
    TauCeti.montel Metric.isOpen_ball hψ_diff hψ_bdd
  have hψ_lim0 : ψ_lim 0 = 0 :=
    tendsto_nhds_unique (hψ_lim.tendsto_at (Metric.mem_ball_self one_pos)) (by simp [hψ0])
  have hψ_lim_maps : Set.MapsTo ψ_lim (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_tendsto (hψ_lim.tendsto_at hz).norm (Eventually.of_forall fun n ↦
      le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hψ_maps (φ n) hz))
  have hdψ_lim0 : deriv ψ_lim 0 = 1 :=
    tendsto_nhds_unique ((hψ_lim.deriv (Eventually.of_forall fun n ↦ hψ_diff (φ n))
      Metric.isOpen_ball).tendsto_at (Metric.mem_ball_self one_pos))
      (hdψ_tendsto.comp hφ_mono.tendsto_atTop)
  have hψ_id : TendstoLocallyUniformlyOn (fun n ↦ ψ (φ n)) id atTop (Metric.ball 0 1) :=
    hψ_lim.congr_right (schwarz_eq_id_of_deriv_one hψ_lim_diff hψ_lim_maps hψ_lim0 hdψ_lim0)
  -- Pass from ψ (φ n) → id to gm (φ n) → g₀, then to Fm (φ n) → F₀ and its derivatives on U
  have hgm_lim : TendstoLocallyUniformlyOn (fun n ↦ gm (φ n)) g₀ atTop (Metric.ball 0 1) :=
    (comp_tendstoLocallyUniformlyOn_ball hg₀_diff hψ_id).congr fun n z hz ↦
      Function.invFunOn_eq (hg₀_bij.surjOn (hΩm_sub (φ n) ((hgm_bij (φ n)).mapsTo hz)))
  let Fm : ℕ → ℂ → ℂ := fun m z ↦ a + (gm m z)⁻¹
  have hFm_diff : ∀ m, DifferentiableOn ℂ (Fm m) U := fun m ↦
    (differentiableOn_const a).add (((hgm_diff m).mono Set.sdiff_subset).inv fun z hz h0 ↦
      hz.2 ((hgm_bij m).injOn hz.1 (Metric.mem_ball_self one_pos) (h0.trans (hgm0 m).symm)))
  have hFm_lim : TendstoLocallyUniformlyOn (fun n ↦ Fm (φ n)) F₀ atTop U :=
    ((isometry_add_left a).uniformContinuous.comp_tendstoLocallyUniformlyOn
      ((hgm_lim.mono Set.sdiff_subset).inv₀ (hg₀_diff.continuousOn.mono Set.sdiff_subset)
        (fun z hz ↦ (hF₀_rel z hz).1))).congr_right fun z hz ↦ (hF₀_rel z hz).2.symm
  have hFm'_lim : TendstoLocallyUniformlyOn (fun n ↦ deriv (Fm (φ n))) (deriv F₀) atTop U :=
    hFm_lim.deriv (Eventually.of_forall fun n ↦ hFm_diff (φ n)) hU_open
  have hFm''_lim : TendstoLocallyUniformlyOn (fun n ↦ deriv (deriv (Fm (φ n))))
      (deriv (deriv F₀)) atTop U :=
    hFm'_lim.deriv (Eventually.of_forall fun n ↦ (hFm_diff (φ n)).deriv hU_open) hU_open
  -- Evaluate the limit inequality at w = u₀⁻¹ * ζ and transfer back to F at ζ
  set w : ℂ := u₀⁻¹ * ζ
  have hw : w ∈ U :=
    ⟨by simpa [w, Metric.mem_ball, dist_zero_right, hu₀_norm] using hζ.1,
      mul_ne_zero (inv_ne_zero hu₀_ne) hζ.2⟩
  have hF₀'_ne : deriv F₀ w ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hF₀_diff hU_open hF₀_inj hw
  have hlim_re : Tendsto (fun n ↦ (-(1 + w * deriv (deriv (Fm (φ n))) w /
      deriv (Fm (φ n)) w)).re) atTop (𝓝 (-(1 + w * deriv (deriv F₀) w / deriv F₀ w)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp <|
      (tendsto_const_nhds.add ((tendsto_const_nhds.mul (hFm''_lim.tendsto_at hw)).div
        (hFm'_lim.tendsto_at hw) hF₀'_ne)).neg
  have hF₀_nonneg : 0 ≤ (-(1 + w * deriv (deriv F₀) w / deriv F₀ w)).re :=
    ge_of_tendsto' hlim_re fun n ↦ le_of_lt (hgm_conc (φ n) w hw)
  have huw : u₀ * w = ζ := mul_inv_cancel_left₀ hu₀_ne ζ
  have hrot_eq := neg_one_add_mul_deriv_div_comp_mul hU_open hF_diff hu₀_ne (huw ▸ hζ)
    (TauCeti.deriv_ne_zero_of_injOn hF_diff hU_open hF_inj (huw ▸ hζ))
  rw [huw] at hrot_eq
  simpa only [F₀, hrot_eq] using hF₀_nonneg

end Complex
