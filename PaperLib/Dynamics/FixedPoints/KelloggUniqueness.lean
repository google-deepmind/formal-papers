module

public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Topology

/-!
# Kellogg's Uniqueness Theorem in the Schauder Fixed-Point Theorem

This module formalizes R. B. Kellogg's uniqueness theorem for compact continuously Fréchet
differentiable self-maps on convex open domains in real Banach spaces (and its finite-dimensional
specialization), together with its core functional-analytic ingredients:

1. **Krasnoselskii's derivative-compactness theorem**
   (`Dynamics.isCompactOperator_of_hasFDerivAt`): the Fréchet derivative of a map with compact
   image closure on an open neighborhood is a compact linear operator.
2. **Coercivity of `I - L`** (`Dynamics.exists_pos_norm_sub_le_of_isCompactOperator`): when `L` is
   compact and `1` is not an eigenvalue of `L`, `I - L` is bounded below.
3. **Convex-domain derivative index constancy**
   (`Dynamics.leraySchauderIndex_fderiv_eq_on_convex`): on an open convex set `D`, the unit-ball
   Leray–Schauder index of `fderiv ℝ F x` is constant in `x ∈ D` when `1` is never an eigenvalue.
4. **Isolated fixed-point index linearization**
   (`Dynamics.exists_ball_leraySchauderIndex_eq_fderiv`): every fixed point `a ∈ D` where `1` is
   not an eigenvalue of `fderiv ℝ F a` is isolated, and its local Leray–Schauder index agrees with
   the unit-ball index of `fderiv ℝ F a`.
5. **Kellogg's uniqueness theorem** (`Dynamics.existsUnique_fixedPoint_kellogg` and
   `Dynamics.existsUnique_fixedPoint_kellogg_finiteDimensional`), plus concrete base-case and
   sharpness witnesses on `ℝ`.

## Main declarations

- `Dynamics.isCompactOperator_of_hasFDerivAt`
- `Dynamics.exists_pos_norm_sub_le_of_isCompactOperator`
- `Dynamics.leraySchauderIndex_fderiv_eq_on_convex`
- `Dynamics.exists_ball_leraySchauderIndex_eq_fderiv`
- `Dynamics.existsUnique_fixedPoint_kellogg`
- `Dynamics.existsUnique_fixedPoint_kellogg_finiteDimensional`
- `Dynamics.existsUnique_fixedPoint_half_mul_Ioo`
- `Dynamics.kellogg_eigenvalue_sharpness_rational_Ioo`
- `Dynamics.kellogg_boundary_sharpness_affine_Ioo`

## References

* Claudia Fassino, Pierpaolo Uberti, *Some general results on risk budgeting portfolios*,
  arXiv:2603.15511 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Function Set Filter Topology Metric

section KrasnoselskiiAndCoercivity

/-- **Krasnoselskii's derivative-compactness theorem**: if `f : E → F` has compact image closure
`closure (f '' D)` on an open neighborhood `D` of `x` in a real Banach space `F` and admits
Fréchet derivative `L` at `x`, then `L` is a compact linear operator. -/
theorem isCompactOperator_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {D : Set E} (hD : IsOpen D)
    {x : E} (hx : x ∈ D) {f : E → F} {L : E →L[ℝ] F}
    (hcomp : IsCompact (closure (f '' D))) (hd : HasFDerivAt f L x) :
    IsCompactOperator L := by
  change IsCompactOperator (L : E →ₗ[ℝ] F)
  rw [isCompactOperator_iff_isCompact_closure_image_ball (L : E →ₗ[ℝ] F) zero_lt_one]
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closure
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.mp hD x hx
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ :=
    Metric.eventually_nhds_iff.mp (hd.isLittleO.bound (half_pos hε))
  let δ : ℝ := min (ρ / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hρ) (half_pos hδ₁)
  have hδ_lt_ρ : δ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
  let g : F → F := fun y ↦ δ⁻¹ • (y - f x)
  have hg_cont : Continuous g := continuous_const.smul (continuous_id.sub continuous_const)
  have hK_tb : TotallyBounded (g '' closure (f '' D)) := (hcomp.image hg_cont).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hK_tb (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv_norm : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
  have hxδ_ball : x + δ • v ∈ ball x ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    nlinarith
  have hxδ_δ₁ : dist (x + δ • v) x < δ₁ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    nlinarith
  have h_err : ‖f (x + δ • v) - f x - L (δ • v)‖ ≤ (ε / 2) * ‖δ • v‖ := by
    simpa [add_sub_cancel_left] using hδ₁_bound hxδ_δ₁
  have h_diff_lt : dist (L v) (g (f (x + δ • v))) < ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    have h_eq : g (f (x + δ • v)) - L v = δ⁻¹ • (f (x + δ • v) - f x - L (δ • v)) := by
      simp [g, map_smul, smul_sub, smul_smul, hδ_pos.ne']
    rw [h_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    calc
      δ⁻¹ * ‖f (x + δ • v) - f x - L (δ • v)‖
          ≤ δ⁻¹ * ((ε / 2) * ‖δ • v‖) := by gcongr
      _ = (ε / 2) * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
        field_simp [hδ_pos.ne']
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hv_norm (half_pos hε)
      _ = ε / 2 := mul_one _
  have h_mem : g (f (x + δ • v)) ∈ g '' closure (f '' D) :=
    ⟨f (x + δ • v), subset_closure ⟨x + δ • v, hρD hxδ_ball, rfl⟩, rfl⟩
  obtain ⟨y, hy, hy_ball⟩ := mem_iUnion₂.mp (ht_cov h_mem)
  exact mem_iUnion₂.mpr ⟨y, hy, mem_ball.mpr (by
    calc
      dist ((L : E →ₗ[ℝ] F) v) y
          ≤ dist (L v) (g (f (x + δ • v))) + dist (g (f (x + δ • v))) y := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h_diff_lt (mem_ball.mp hy_ball)
      _ = ε := add_halves ε)⟩

private lemma eq_zero_of_not_hasEigenvalue_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →L[ℝ] E} (heig : ¬ Module.End.HasEigenvalue L.toLinearMap 1)
    {v : E} (hLv : L v = v) : v = 0 := by
  by_contra hv0
  exact heig (Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨by simpa [Module.End.mem_eigenspace_iff] using hLv, hv0⟩))

/-- **Coercivity of `I - L`**: if `L : E →L[ℝ] E` is a compact linear operator and `1` is not an
eigenvalue of `L`, then `I - L` is bounded below, i.e., `∃ c > 0, ∀ v : E, c * ‖v‖ ≤ ‖v - L v‖`.
-/
theorem exists_pos_norm_sub_le_of_isCompactOperator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →L[ℝ] E} (hL : IsCompactOperator L)
    (heig : ¬ Module.End.HasEigenvalue L.toLinearMap 1) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ≤ ‖v - L v‖ := by
  by_contra hno
  push Not at hno
  choose u hu using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  have hu_pos (n : ℕ) : 0 < ‖u n‖ := by
    by_contra hle
    have h0 : ‖u n‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hlt := hu n
    rw [h0, norm_eq_zero.mp h0, map_zero, sub_zero, norm_zero, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  let v : ℕ → E := fun n ↦ ‖u n‖⁻¹ • u n
  have hv_norm (n : ℕ) : ‖v n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hu_pos n).le),
      inv_mul_cancel₀ (hu_pos n).ne']
  have hv_est (n : ℕ) : ‖v n - L (v n)‖ < 1 / ((n : ℝ) + 1) := by
    have h_eq : v n - L (v n) = ‖u n‖⁻¹ • (u n - L (u n)) := by
      simp [v, map_smul, smul_sub]
    rw [h_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hu_pos n).le),
      inv_mul_lt_iff₀ (hu_pos n)]
    simpa [mul_comm, mul_assoc] using hu n
  have hKc : IsCompact (closure ((L : E →ₗ[ℝ] E) '' closedBall 0 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall (L : E →ₗ[ℝ] E) zero_lt_one).mp hL
  obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ := hKc.tendsto_subseq (x := fun n ↦ L (v n)) fun n ↦
    subset_closure ⟨v n, mem_closedBall_zero_iff.mpr (hv_norm n).le, rfl⟩
  have h_sub_lim : Tendsto (fun k ↦ v (φ k) - L (v (φ k))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hv_est (φ k)).le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop))
  have hv_lim : Tendsto (fun k ↦ v (φ k)) atTop (𝓝 w) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using h_sub_lim.add hφ_lim
  have hv_one : Tendsto (fun k ↦ ‖v (φ k)‖) atTop (𝓝 1) := by
    simp [hv_norm]
  have hw_norm : ‖w‖ = 1 := tendsto_nhds_unique hv_lim.norm hv_one
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hLw : L w = w := tendsto_nhds_unique (L.continuous.tendsto w |>.comp hv_lim) hφ_lim
  exact hw_ne (eq_zero_of_not_hasEigenvalue_one heig hLw)

end KrasnoselskiiAndCoercivity

section LinearizationAndIndexConstancy

private lemma isCompactAdmissibleOn_clm_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] E} (hL : IsCompactOperator L)
    (heig : ¬ Module.End.HasEigenvalue L.toLinearMap 1) {r : ℝ} (hr : 0 < r) :
    IsCompactAdmissibleOn L (ball 0 r) := by
  refine ⟨isOpen_ball, L.continuous.continuousOn, ?_, ?_⟩
  · exact (isCompactOperator_iff_isCompact_closure_image_ball (L : E →ₗ[ℝ] E) hr).mp hL
  · have hfix : {x ∈ ball (0 : E) r | L x = x} = {0} := by
      ext x
      refine ⟨fun ⟨_, hLx⟩ ↦ eq_zero_of_not_hasEigenvalue_one heig hLx, fun hx ↦ ?_⟩
      rcases mem_singleton_iff.mp hx with rfl
      exact ⟨mem_ball_self hr, map_zero L⟩
    exact hfix ▸ isCompact_singleton

private lemma hasFDerivAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : IsOpen D) {F : E → E} (hF : ContDiffOn ℝ 1 F D) {x : E} (hx : x ∈ D) :
    HasFDerivAt F (fderiv ℝ F x) x :=
  ((hF.contDiffAt (hD.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt

/-- **Convex-domain derivative index constancy**: on an open convex subset `D` of a real Banach
space `E`, if `F : E → E` is `C¹` on `D` with `closure (F '' D)` compact and `1` is never an
eigenvalue of `fderiv ℝ F x` for `x ∈ D`, then
`leraySchauderIndex (fderiv ℝ F x) (Metric.ball 0 1)` is independent of `x ∈ D`. -/
theorem leraySchauderIndex_fderiv_eq_on_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {D : Set E} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) {F : E → E} (hF_comp : IsCompact (closure (F '' D)))
    (hF_diff : ContDiffOn ℝ 1 F D)
    (hF_eig : ∀ x ∈ D, ¬ Module.End.HasEigenvalue (fderiv ℝ F x).toLinearMap 1)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) :
    leraySchauderIndex (fderiv ℝ F x₁) (Metric.ball 0 1) =
      leraySchauderIndex (fderiv ℝ F x₂) (Metric.ball 0 1) := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x₁ + t • x₂
  have hγ_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ D :=
    hD_conv hx₁ hx₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let L : ℝ → (E →L[ℝ] E) := fun t ↦ fderiv ℝ F (γ t)
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) :=
    (hF_diff.continuousOn_fderiv_of_isOpen hD_open le_rfl).comp hγ_cont.continuousOn
      fun _ ht ↦ hγ_mem ht
  let H : ℝ → E → E := fun t v ↦ L t v
  have hH_cont : ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Metric.ball 0 1) :=
    (hL_cont.comp continuousOn_fst mapsTo_fst_prod).clm_apply continuousOn_snd
  have hH_comp : IsCompact (closure ((fun p : ℝ × E ↦ H p.1 p.2) ''
      (Icc (0 : ℝ) 1 ×ˢ Metric.ball 0 1))) := by
    refine (TotallyBounded.closure ?_).isCompact_of_isClosed isClosed_closure
    rw [Metric.totallyBounded_iff]
    intro ε hε
    classical
    have hL_comp : IsCompact (L '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hL_cont
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hL_comp.elim_finite_subcover_image
      (fun _ _ ↦ isOpen_ball) fun A hA ↦ mem_iUnion₂.mpr ⟨A, hA, mem_ball_self (half_pos hε)⟩
    let sFin : Finset (E →L[ℝ] E) := hs_fin.toFinset
    have h_tb (A : E →L[ℝ] E) (hA : A ∈ sFin) :
        ∃ F_A : Finset E, A '' Metric.ball 0 1 ⊆ ⋃ y ∈ F_A, Metric.ball y (ε / 2) := by
      rcases hs_sub (hs_fin.mem_toFinset.mp hA) with ⟨t, ht, rfl⟩
      have hAc : IsCompactOperator (L t) := isCompactOperator_of_hasFDerivAt hD_open (hγ_mem ht)
        hF_comp (hasFDerivAt_of_contDiffOn hD_open hF_diff (hγ_mem ht))
      have hAtb : TotallyBounded ((L t : E →ₗ[ℝ] E) '' Metric.ball 0 1) :=
        ((isCompactOperator_iff_isCompact_closure_image_ball (L t : E →ₗ[ℝ] E)
          zero_lt_one).mp hAc).totallyBounded.subset subset_closure
      obtain ⟨U, hU_fin, hU_cov⟩ := Metric.totallyBounded_iff.mp hAtb (ε / 2) (half_pos hε)
      exact ⟨hU_fin.toFinset, fun y hy ↦ by simpa using hU_cov hy⟩
    choose F_A hF_A using fun A : sFin ↦ h_tb A.val A.property
    let F_tot : Finset E := sFin.attach.biUnion F_A
    refine ⟨(F_tot : Set E), F_tot.finite_toSet, ?_⟩
    rintro _ ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
    obtain ⟨A, hAs, hLt_ball⟩ := mem_iUnion₂.mp (hs_cov ⟨t, ht, rfl⟩)
    have hAsFin : A ∈ sFin := hs_fin.mem_toFinset.mpr hAs
    obtain ⟨y, hyF, hy_ball⟩ := mem_iUnion₂.mp (hF_A ⟨A, hAsFin⟩ ⟨v, hv, rfl⟩)
    have hv_norm : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
    refine mem_iUnion₂.mpr ⟨y, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨⟨A, hAsFin⟩, Finset.mem_attach _ _, hyF⟩), mem_ball.mpr ?_⟩
    have h_dist_LA : dist (L t v) (A v) < ε / 2 := by
      rw [dist_eq_norm, ← sub_apply]
      calc
        ‖(L t - A) v‖ ≤ ‖L t - A‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖L t - A‖ * 1 := mul_le_mul_of_nonneg_left hv_norm.le (norm_nonneg _)
        _ = dist (L t) A := by rw [mul_one, dist_eq_norm]
        _ < ε / 2 := mem_ball.mp hLt_ball
    exact (dist_triangle (L t v) (A v) y).trans_lt (by
      linarith [mem_ball.mp hy_ball])
  have hH_fix : {v ∈ Metric.ball (0 : E) 1 | ∃ t ∈ Icc (0 : ℝ) 1, H t v = v} = {0} := by
    ext v
    refine ⟨fun ⟨_, t, ht, htv⟩ ↦ eq_zero_of_not_hasEigenvalue_one (hF_eig (γ t) (hγ_mem ht)) htv,
      fun hv ↦ ?_⟩
    rcases mem_singleton_iff.mp hv with rfl
    exact ⟨mem_ball_self zero_lt_one, 0, left_mem_Icc.mpr zero_le_one, map_zero (L 0)⟩
  have h_hom := leraySchauderIndex_homotopy
    ⟨isOpen_ball, hH_cont, hH_comp, hH_fix ▸ isCompact_singleton⟩
  have hγ0 : γ 0 = x₁ := by simp [γ]
  have hγ1 : γ 1 = x₂ := by simp [γ]
  simpa [H, L, hγ0, hγ1] using h_hom

/-- **Isolated fixed-point index linearization**: at any fixed point `a ∈ D` where `F` has compact
image closure on `D`, is `C¹` on `D`, and `1` is not an eigenvalue of `fderiv ℝ F a`, `a` is
isolated inside some closed ball `Metric.closedBall a r₀ ⊆ D`, and for every `r ∈ Set.Ioo 0 r₀`,
`leraySchauderIndex F (Metric.ball a r) = leraySchauderIndex (fderiv ℝ F a) (Metric.ball 0 1)`. -/
theorem exists_ball_leraySchauderIndex_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {D : Set E} (hD_open : IsOpen D)
    {F : E → E} (hF_comp : IsCompact (closure (F '' D))) (hF_diff : ContDiffOn ℝ 1 F D)
    {a : E} (ha : a ∈ D) (hF_fix : F a = a)
    (heig : ¬ Module.End.HasEigenvalue (fderiv ℝ F a).toLinearMap 1) :
    ∃ r₀ > 0, Metric.closedBall a r₀ ⊆ D ∧
      (∀ z ∈ Metric.closedBall a r₀ \ {a}, F z ≠ z) ∧
      ∀ r ∈ Set.Ioo 0 r₀,
        leraySchauderIndex F (Metric.ball a r) =
          leraySchauderIndex (fderiv ℝ F a) (Metric.ball 0 1) := by
  let L : E →L[ℝ] E := fderiv ℝ F a
  have hd : HasFDerivAt F L a := hasFDerivAt_of_contDiffOn hD_open hF_diff ha
  have hLc : IsCompactOperator L := isCompactOperator_of_hasFDerivAt hD_open ha hF_comp hd
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_norm_sub_le_of_isCompactOperator hLc heig
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.mp hD_open a ha
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.bound (half_pos hc))
  let r₀ : ℝ := min (ρ / 2) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hρ) (half_pos hδ)
  have hr₀_ρ : r₀ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hr₀_δ : r₀ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hcl_sub : Metric.closedBall a r₀ ⊆ D := (closedBall_subset_ball hr₀_ρ).trans hρD
  let H : ℝ → E → E := fun t z ↦ (1 - t) • (a + L (z - a)) + t • F z
  have h_lower (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : E) (hz : z ∈ Metric.closedBall a r₀) :
      (c / 2) * ‖z - a‖ ≤ ‖z - H t z‖ := by
    have hz_δ : dist z a < δ := (mem_closedBall.mp hz).trans_lt hr₀_δ
    have h_err : ‖F z - a - L (z - a)‖ ≤ (c / 2) * ‖z - a‖ := by
      simpa [hF_fix] using hδ_bound hz_δ
    have h_eq : z - H t z = (z - a - L (z - a)) - t • (F z - a - L (z - a)) := by
      dsimp only [H]
      rw [sub_smul, one_smul, smul_add, smul_sub, smul_sub]
      abel
    have h_smul_le : ‖t • (F z - a - L (z - a))‖ ≤ (c / 2) * ‖z - a‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc
        t * ‖F z - a - L (z - a)‖ ≤ 1 * ‖F z - a - L (z - a)‖ :=
          mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖F z - a - L (z - a)‖ := one_mul _
        _ ≤ (c / 2) * ‖z - a‖ := h_err
    have h_tri : ‖z - a - L (z - a)‖ - ‖t • (F z - a - L (z - a))‖ ≤ ‖z - H t z‖ := by
      rw [h_eq]
      exact sub_le_iff_le_add.mpr (norm_le_norm_sub_add _ _)
    linarith [hcoerc (z - a)]
  refine ⟨r₀, hr₀_pos, hcl_sub, fun z ⟨hz_cl, hza⟩ hFz ↦ ?_, fun r ⟨hr_pos, hr_lt⟩ ↦ ?_⟩
  · have h_low := h_lower 1 (right_mem_Icc.mpr zero_le_one) z hz_cl
    have h_zero : z - H 1 z = 0 := by simp [H, hFz]
    rw [h_zero, norm_zero] at h_low
    have h_pos : 0 < (c / 2) * ‖z - a‖ := mul_pos (half_pos hc) (norm_sub_pos_iff.mpr hza)
    linarith
  · have hball_sub : Metric.ball a r ⊆ D :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hr_lt.le)).trans hcl_sub
    have hL_ball_comp : IsCompact (closure ((L : E →ₗ[ℝ] E) '' Metric.ball 0 r)) :=
      (isCompactOperator_iff_isCompact_closure_image_ball (L : E →ₗ[ℝ] E) hr_pos).mp hLc
    have hH_cont : ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2)
        (Icc (0 : ℝ) 1 ×ˢ Metric.ball a r) := by
      have hF_ball : ContinuousOn (fun p : ℝ × E ↦ F p.2) (Icc (0 : ℝ) 1 ×ˢ Metric.ball a r) :=
        (hF_diff.continuousOn.mono hball_sub).comp continuousOn_snd mapsTo_snd_prod
      have hL_ball : ContinuousOn (fun p : ℝ × E ↦ a + L (p.2 - a))
          (Icc (0 : ℝ) 1 ×ˢ Metric.ball a r) :=
        (continuous_const.add
          (L.continuous.comp (continuous_id.sub continuous_const))).continuousOn.comp
          continuousOn_snd mapsTo_snd_prod
      exact (((continuousOn_const.sub continuousOn_fst).smul hL_ball).add
        (continuousOn_fst.smul hF_ball))
    have hH_comp : IsCompact (closure ((fun p : ℝ × E ↦ H p.1 p.2) ''
        (Icc (0 : ℝ) 1 ×ˢ Metric.ball a r))) := by
      let φ : ℝ × E × E → E := fun q ↦ (1 - q.1) • (a + q.2.1) + q.1 • q.2.2
      have hφ_cont : Continuous φ :=
        ((continuous_const.sub continuous_fst).smul
          (continuous_const.add (continuous_fst.comp continuous_snd))).add
          (continuous_fst.smul (continuous_snd.comp continuous_snd))
      have hK_comp : IsCompact (φ '' (Icc (0 : ℝ) 1 ×ˢ
          (closure ((L : E →ₗ[ℝ] E) '' Metric.ball 0 r) ×ˢ closure (F '' D)))) :=
        (isCompact_Icc.prod (hL_ball_comp.prod hF_comp)).image hφ_cont
      refine hK_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_comp.isClosed)
      rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
      exact ⟨(t, L (z - a), F z), ⟨ht, subset_closure ⟨z - a,
        by simpa [mem_ball, dist_eq_norm] using hz, rfl⟩,
        subset_closure ⟨z, hball_sub hz, rfl⟩⟩, rfl⟩
    have hH_fix : {z ∈ Metric.ball a r | ∃ t ∈ Icc (0 : ℝ) 1, H t z = z} = {a} := by
      ext z
      refine ⟨fun ⟨hz_ball, t, ht, htz⟩ ↦ ?_, fun hz ↦ ?_⟩
      · by_contra hza
        have hz_cl : z ∈ Metric.closedBall a r₀ :=
          closedBall_subset_closedBall hr_lt.le (ball_subset_closedBall hz_ball)
        have h_low := h_lower t ht z hz_cl
        rw [show z - H t z = 0 from sub_eq_zero.mpr htz.symm, norm_zero] at h_low
        have h_pos : 0 < (c / 2) * ‖z - a‖ := mul_pos (half_pos hc) (norm_sub_pos_iff.mpr hza)
        linarith
      · rcases mem_singleton_iff.mp hz with rfl
        exact ⟨mem_ball_self hr_pos, 0, left_mem_Icc.mpr zero_le_one, by simp [H]⟩
    have h_hom := leraySchauderIndex_homotopy
      ⟨isOpen_ball, hH_cont, hH_comp, hH_fix ▸ isCompact_singleton⟩
    have h_eq1 : leraySchauderIndex F (Metric.ball a r) =
        leraySchauderIndex (H 1) (Metric.ball a r) :=
      leraySchauderIndex_congr_eqOn fun z _ ↦ by simp [H]
    have h_eq0 : leraySchauderIndex (H 0) (Metric.ball a r) =
        leraySchauderIndex (fun z ↦ a + L (z - a)) (Metric.ball a r) :=
      leraySchauderIndex_congr_eqOn fun z _ ↦ by simp [H]
    have h_trans : leraySchauderIndex (fun z ↦ a + L (z - a)) (Metric.ball a r) =
        leraySchauderIndex L (Metric.ball 0 r) := by
      let f : E → E := fun z ↦ L (z - a)
      let g : E → E := fun v ↦ a + v
      have hU1_eq : Metric.ball a r ∩ f ⁻¹' (univ : Set E) = Metric.ball a r := by simp
      have hU2_eq : (univ : Set E) ∩ g ⁻¹' Metric.ball a r = Metric.ball 0 r := by
        ext v; simp [g, mem_ball, dist_eq_norm]
      have hf_comp : IsCompact (closure (f '' (Metric.ball a r ∩ f ⁻¹' univ))) := by
        rw [hU1_eq, show f '' Metric.ball a r = (L : E →ₗ[ℝ] E) '' Metric.ball 0 r by
          ext y
          refine ⟨fun ⟨z, hz, hfz⟩ ↦ ⟨z - a, by simpa [mem_ball, dist_eq_norm] using hz, hfz⟩,
            fun ⟨v, hv, hLv⟩ ↦ ⟨a + v, by simpa [mem_ball, dist_eq_norm] using hv,
              by simpa [f] using hLv⟩⟩]
        exact hL_ball_comp
      have hgf_adm : IsCompactAdmissibleOn (g ∘ f) (Metric.ball a r ∩ f ⁻¹' univ) := by
        rw [hU1_eq]
        refine ⟨isOpen_ball, (continuous_const.add
          (L.continuous.comp (continuous_id.sub continuous_const))).continuousOn, ?_, ?_⟩
        · have h_img : closure ((g ∘ f) '' Metric.ball a r) =
              g '' closure ((L : E →ₗ[ℝ] E) '' Metric.ball 0 r) := by
            have h_eq : (g ∘ f) '' Metric.ball a r =
                g '' ((L : E →ₗ[ℝ] E) '' Metric.ball 0 r) := by
              ext y
              refine ⟨fun ⟨z, hz, hgfz⟩ ↦ ⟨L (z - a), ⟨z - a,
                by simpa [mem_ball, dist_eq_norm] using hz, rfl⟩, hgfz⟩, ?_⟩
              rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
              exact ⟨a + v, by simpa [mem_ball, dist_eq_norm] using hv, by simp [f, g]⟩
            rw [h_eq]
            exact ((Homeomorph.addLeft a).image_closure _).symm
          rw [h_img]
          exact hL_ball_comp.image (continuous_const.add continuous_id)
        · have hfix : {z ∈ Metric.ball a r | (g ∘ f) z = z} = {a} := by
            ext z
            refine ⟨fun ⟨_, hgz⟩ ↦ ?_, fun hz ↦ ?_⟩
            · have hLz : L (z - a) = z - a := by
                have h1 : a + L (z - a) = z := by simpa [f, g] using hgz
                exact eq_sub_of_add_eq' h1
              exact eq_add_of_sub_eq' (eq_zero_of_not_hasEigenvalue_one heig hLz) |>.trans
                (by simp)
            · rcases mem_singleton_iff.mp hz with rfl
              exact ⟨mem_ball_self hr_pos, by simp [f, g]⟩
          exact hfix ▸ isCompact_singleton
      have hfg_adm : IsCompactAdmissibleOn (f ∘ g) ((univ : Set E) ∩ g ⁻¹' Metric.ball a r) := by
        rw [hU2_eq]
        have heq : f ∘ g = L := by ext v; simp [f, g]
        rw [heq]
        exact isCompactAdmissibleOn_clm_ball hLc heig hr_pos
      have hcomp := leraySchauderIndex_comp_eq isOpen_ball isOpen_univ (f := f) (g := g)
        (L.continuous.comp (continuous_id.sub continuous_const)).continuousOn
        (continuous_const.add continuous_id).continuousOn hgf_adm hfg_adm hf_comp
      have h_gf : g ∘ f = fun z ↦ a + L (z - a) := rfl
      have h_fg : f ∘ g = L := by ext v; simp [f, g]
      rw [hU1_eq, hU2_eq, h_gf, h_fg] at hcomp
      exact hcomp
    have hR_pos : 0 < max r 1 := lt_max_of_lt_right zero_lt_one
    have hL_adm_R := isCompactAdmissibleOn_clm_ball hLc heig hR_pos
    have hfix_sub (s : ℝ) (hs : 0 < s) :
        {x ∈ Metric.ball (0 : E) (max r 1) | L x = x} ⊆ Metric.ball 0 s := by
      intro x ⟨_, hLx⟩
      exact (eq_zero_of_not_hasEigenvalue_one heig hLx) ▸ mem_ball_self hs
    have hexc_r := leraySchauderIndex_excision hL_adm_R isOpen_ball
      (ball_subset_ball (le_max_left r 1)) (hfix_sub r hr_pos)
    have hexc_1 := leraySchauderIndex_excision hL_adm_R isOpen_ball
      (ball_subset_ball (le_max_right r 1)) (hfix_sub 1 zero_lt_one)
    exact h_eq1.trans (h_hom.symm.trans (h_eq0.trans (h_trans.trans (hexc_r.symm.trans hexc_1))))

end LinearizationAndIndexConstancy

section KelloggTheorem

/-- **Kellogg's uniqueness theorem (1976)**: let `D` be a nonempty open convex subset of a real
Banach space `E`, and let `F : E → E` map `closure D` continuously into `closure D` with compact
image closure `closure (F '' closure D)`. If `F` is `C¹` on `D`, `1` is never an eigenvalue of
`fderiv ℝ F x` for `x ∈ D`, and `F` has no fixed points on `frontier D`, then `F` has a unique
fixed point in `closure D`, and every fixed point of `F` in `closure D` lies in `D`. -/
theorem existsUnique_fixedPoint_kellogg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {D : Set E} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty) {F : E → E}
    (hF_maps : Set.MapsTo F (closure D) (closure D))
    (hF_cont : ContinuousOn F (closure D))
    (hF_comp : IsCompact (closure (F '' closure D))) (hF_diff : ContDiffOn ℝ 1 F D)
    (hF_eig : ∀ x ∈ D, ¬ Module.End.HasEigenvalue (fderiv ℝ F x).toLinearMap 1)
    (hF_bdry : ∀ x ∈ frontier D, F x ≠ x) :
    (∃! x, x ∈ closure D ∧ Function.IsFixedPt F x) ∧
      ∀ x ∈ closure D, Function.IsFixedPt F x → x ∈ D := by
  have hfix_interior : ∀ x ∈ closure D, Function.IsFixedPt F x → x ∈ D := by
    intro x hx_cl hFx
    by_contra hxD
    exact hF_bdry x ⟨hx_cl, by rwa [hD_open.interior_eq]⟩ hFx
  obtain ⟨x₀, hx₀⟩ := hD_ne
  let H : ℝ → E → E := fun t x ↦ (1 - t) • x₀ + t • F x
  have h_mem_D_of_fix {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ closure D)
      (hHtx : H t x = x) : x ∈ D := by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact hfix_interior x hx (by simpa [H, Function.IsFixedPt] using hHtx)
    · rw [← hHtx]
      have hx_int : (1 - t) • x₀ + t • F x ∈ interior D :=
        hD_conv.combo_interior_closure_mem_interior (by rwa [hD_open.interior_eq])
          (hF_maps hx) (sub_pos.mpr ht_lt) ht.1 (sub_add_cancel 1 t)
      rwa [hD_open.interior_eq] at hx_int
  let K : Set E :=
    (fun p : ℝ × E ↦ (1 - p.1) • x₀ + p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ closure (F '' closure D))
  have hK_cont : Continuous (fun p : ℝ × E ↦ (1 - p.1) • x₀ + p.1 • p.2) :=
    ((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul continuous_snd)
  have hK_comp : IsCompact K := (isCompact_Icc.prod hF_comp).image hK_cont
  have hH_cont : ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ D) :=
    ((continuousOn_const.sub continuousOn_fst).smul continuousOn_const).add
      (continuousOn_fst.smul
        ((hF_cont.mono subset_closure).comp continuousOn_snd mapsTo_snd_prod))
  have hH_comp : IsCompact (closure ((fun p : ℝ × E ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ D))) := by
    refine hK_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_comp.isClosed)
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact ⟨(t, F x), ⟨ht, subset_closure ⟨x, subset_closure hx, rfl⟩⟩, rfl⟩
  have hH_fix_comp : IsCompact {x ∈ D | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} := by
    let Z : Set (ℝ × E) := (Icc (0 : ℝ) 1 ×ˢ (closure D ∩ K)) ∩
      (fun p : ℝ × E ↦ (H p.1 p.2, p.2)) ⁻¹' diagonal E
    have hF_cl : ContinuousOn (fun p : ℝ × E ↦ F p.2) (Icc (0 : ℝ) 1 ×ˢ (closure D ∩ K)) :=
      hF_cont.comp continuousOn_snd fun _ hp ↦ hp.2.1
    have hH_cl_cont : ContinuousOn (fun p : ℝ × E ↦ (H p.1 p.2, p.2))
        (Icc (0 : ℝ) 1 ×ˢ (closure D ∩ K)) :=
      (((continuousOn_const.sub continuousOn_fst).smul continuousOn_const).add
        (continuousOn_fst.smul hF_cl)).prodMk continuousOn_snd
    have hZ_comp : IsCompact Z :=
      (isCompact_Icc.prod (hK_comp.inter_left isClosed_closure)).of_isClosed_subset
        (hH_cl_cont.preimage_isClosed_of_isClosed
          (isClosed_Icc.prod (isClosed_closure.inter hK_comp.isClosed)) isClosed_diagonal)
        inter_subset_left
    have hEq : {x ∈ D | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} = Prod.snd '' Z := by
      ext x
      refine ⟨fun ⟨hxD, t, ht, htx⟩ ↦ ⟨(t, x), ⟨⟨ht, subset_closure hxD, ?_⟩, htx⟩, rfl⟩, ?_⟩
      · rw [← htx]
        exact ⟨(t, F x), ⟨ht, subset_closure ⟨x, subset_closure hxD, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨t, y⟩, ⟨⟨ht, hy_cl, _⟩, hy_fix⟩, rfl⟩
        exact ⟨h_mem_D_of_fix ht hy_cl hy_fix, t, ht, hy_fix⟩
    exact hEq ▸ hZ_comp.image continuous_snd
  have hH_adm : IsCompactAdmissibleHomotopyOn H D := ⟨hD_open, hH_cont, hH_comp, hH_fix_comp⟩
  have hF_adm : IsCompactAdmissibleOn F D :=
    (hH_adm.at_mem (right_mem_Icc.mpr zero_le_one)).congr_eqOn fun x _ ↦ by simp [H]
  have h_idx_one : leraySchauderIndex F D = 1 := by
    have h0 : leraySchauderIndex (H 0) D = leraySchauderIndex (fun _ ↦ x₀) D :=
      leraySchauderIndex_congr_eqOn fun x _ ↦ by simp [H]
    have h1 : leraySchauderIndex (H 1) D = leraySchauderIndex F D :=
      leraySchauderIndex_congr_eqOn fun x _ ↦ by simp [H]
    rw [← h1, ← leraySchauderIndex_homotopy hH_adm, h0,
      leraySchauderIndex_const_of_mem hD_open hx₀]
  have hF_comp_D : IsCompact (closure (F '' D)) :=
    hF_comp.of_isClosed_subset isClosed_closure (closure_mono (image_mono subset_closure))
  let Fix : Set E := {x ∈ D | F x = x}
  have h_rad_pt (a : E) : ∃ r₀ > 0, (a ∈ Fix → Metric.closedBall a r₀ ⊆ D ∧
      (∀ z ∈ Metric.closedBall a r₀ \ {a}, F z ≠ z) ∧
      ∀ r ∈ Set.Ioo 0 r₀,
        leraySchauderIndex F (Metric.ball a r) =
          leraySchauderIndex (fderiv ℝ F a) (Metric.ball 0 1)) := by
    classical
    by_cases ha : a ∈ Fix
    · obtain ⟨r₀, hr₀, h1, h2, h3⟩ := exists_ball_leraySchauderIndex_eq_fderiv hD_open hF_comp_D
        hF_diff ha.1 ha.2 (hF_eig a ha.1)
      exact ⟨r₀, hr₀, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h ha⟩
  classical
  choose r₀ hr₀_pos hr₀_spec using h_rad_pt
  obtain ⟨t, ht_cov⟩ :=
      hF_adm.2.2.2.elim_finite_subcover (fun a : Fix ↦ Metric.ball a.val (r₀ a.val))
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr₀_pos x)⟩
  have hFix_sub_t : Fix ⊆ (t.image Subtype.val : Set E) := by
    intro x hx
    obtain ⟨a, ha_t, hxa⟩ := mem_iUnion₂.mp (ht_cov hx)
    have h_eq : x = a.val := by
      by_contra hne
      exact (hr₀_spec a.val a.property).2.1 x ⟨ball_subset_closedBall hxa, hne⟩ hx.2
    exact h_eq ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val ha_t)
  have hFix_fin : Fix.Finite := (t.image Subtype.val).finite_toSet.subset hFix_sub_t
  let s : Finset E := hFix_fin.toFinset
  let ρ : E → ℝ := fun a ↦ min (r₀ a / 2)
    (if h : (s.erase a).Nonempty then ((s.erase a).inf' h fun b ↦ dist a b) / 3 else 1)
  have hρ_pos (a : E) : 0 < ρ a := by
    dsimp only [ρ]
    refine lt_min (half_pos (hr₀_pos a)) ?_
    split_ifs with h
    · have h_inf : 0 < (s.erase a).inf' h fun b ↦ dist a b :=
        (Finset.lt_inf'_iff h).mpr fun b hb ↦ dist_pos.mpr (Finset.ne_of_mem_erase hb).symm
      linarith
    · exact zero_lt_one
  have hρ_lt (a : E) : ρ a < r₀ a := (min_le_left _ _).trans_lt (half_lt_self (hr₀_pos a))
  let m : ℤ := leraySchauderIndex (fderiv ℝ F x₀) (Metric.ball 0 1)
  have h_sum : leraySchauderIndex F D = ∑ a ∈ s, leraySchauderIndex F (Metric.ball a (ρ a)) := by
    refine leraySchauderIndex_eq_sum s hF_adm (fun _ _ ↦ isOpen_ball) (fun a ha ↦ ?_) ?_ ?_
    · have haFix : a ∈ Fix := hFix_fin.mem_toFinset.mp ha
      exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (hρ_lt a).le)).trans
        (hr₀_spec a haFix).1
    · intro a ha b hb hab
      have hba : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have hab' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
      have hρa : ρ a ≤ dist a b / 3 := by
        refine (min_le_right _ _).trans ?_
        split_ifs with h_ne
        · exact div_le_div_of_nonneg_right (Finset.inf'_le (fun c ↦ dist a c) hba) (by norm_num)
        · exact absurd ⟨b, hba⟩ h_ne
      have hρb : ρ b ≤ dist a b / 3 := by
        refine (min_le_right _ _).trans ?_
        split_ifs with h_ne
        · rw [dist_comm]
          exact div_le_div_of_nonneg_right (Finset.inf'_le (fun c ↦ dist b c) hab') (by norm_num)
        · exact absurd ⟨a, hab'⟩ h_ne
      exact Metric.ball_disjoint_ball (by linarith [dist_pos.mpr hab])
    · intro x hx
      exact mem_iUnion₂.mpr ⟨x, hFix_fin.mem_toFinset.mpr hx, mem_ball_self (hρ_pos x)⟩
  have h_term (a : E) (ha : a ∈ s) : leraySchauderIndex F (Metric.ball a (ρ a)) = m := by
    have haFix : a ∈ Fix := hFix_fin.mem_toFinset.mp ha
    rw [(hr₀_spec a haFix).2.2 (ρ a) ⟨hρ_pos a, hρ_lt a⟩]
    exact leraySchauderIndex_fderiv_eq_on_convex hD_open hD_conv hF_comp_D hF_diff hF_eig
      haFix.1 hx₀
  have h_prod : (s.card : ℤ) * m = 1 := by
    have h1 := h_idx_one.symm.trans h_sum
    rw [Finset.sum_congr rfl h_term, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.symm
  have h_card : s.card = 1 := by
    have h_abs := congrArg Int.natAbs h_prod
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h_abs
    exact Nat.dvd_one.mp ⟨m.natAbs, h_abs.symm⟩
  obtain ⟨a, ha_s⟩ := Finset.card_eq_one.mp h_card
  have ha_mem : a ∈ s := ha_s ▸ Finset.mem_singleton_self a
  have haFix : a ∈ Fix := hFix_fin.mem_toFinset.mp ha_mem
  refine ⟨⟨a, ⟨subset_closure haFix.1, haFix.2⟩, fun x ⟨hx_cl, hFx⟩ ↦ ?_⟩, hfix_interior⟩
  have hxFix : x ∈ Fix := ⟨hfix_interior x hx_cl hFx, hFx⟩
  have hx_s : x ∈ s := hFix_fin.mem_toFinset.mpr hxFix
  rw [ha_s, Finset.mem_singleton] at hx_s
  exact hx_s

/-- **Finite-dimensional Kellogg uniqueness theorem**: specialization of
`Dynamics.existsUnique_fixedPoint_kellogg` to a bounded nonempty open convex subset `D` of a
finite-dimensional real normed vector space `E`. -/
theorem existsUnique_fixedPoint_kellogg_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty)
    {F : E → E} (hF_maps : Set.MapsTo F (closure D) (closure D))
    (hF_cont : ContinuousOn F (closure D)) (hF_diff : ContDiffOn ℝ 1 F D)
    (hF_eig : ∀ x ∈ D, ¬ Module.End.HasEigenvalue (fderiv ℝ F x).toLinearMap 1)
    (hF_bdry : ∀ x ∈ frontier D, F x ≠ x) :
    (∃! x, x ∈ closure D ∧ Function.IsFixedPt F x) ∧
      ∀ x ∈ closure D, Function.IsFixedPt F x → x ∈ D := by
  have hD_cl_comp : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hD_bdd.closure
  have hF_img_comp : IsCompact (F '' closure D) := hD_cl_comp.image_of_continuousOn hF_cont
  have hF_comp : IsCompact (closure (F '' closure D)) := by
    rw [hF_img_comp.isClosed.closure_eq]
    exact hF_img_comp
  exact existsUnique_fixedPoint_kellogg hD_open hD_conv hD_ne hF_maps hF_cont hF_comp hF_diff
    hF_eig hF_bdry

end KelloggTheorem

section Witnesses

/-- Base-case witness on `ℝ`: the affine contraction `x ↦ (1 / 2) * x` on `(-1, 1)` satisfies
all hypotheses of `Dynamics.existsUnique_fixedPoint_kellogg_finiteDimensional` and hence admits a
unique fixed point in `[-1, 1]`, located inside `(-1, 1)`. -/
theorem existsUnique_fixedPoint_half_mul_Ioo :
    (∃! x : ℝ, x ∈ closure (Set.Ioo (-1 : ℝ) 1) ∧
      Function.IsFixedPt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) x) ∧
      (∀ x ∈ closure (Set.Ioo (-1 : ℝ) 1),
        Function.IsFixedPt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) x → x ∈ Set.Ioo (-1 : ℝ) 1) := by
  let D : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hcl : closure D = Set.Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  have hfr : frontier D = {-1, 1} := frontier_Ioo (by norm_num)
  refine existsUnique_fixedPoint_kellogg_finiteDimensional isOpen_Ioo
    (Metric.isBounded_Ioo (-1) 1) (convex_Ioo (-1) 1) ⟨0, by norm_num⟩ ?_
    (continuous_const.mul continuous_id).continuousOn (contDiff_const.mul contDiff_id).contDiffOn
    ?_ ?_
  · intro x hx
    rw [hcl] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x _ heig
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have h_deriv : deriv (fun y : ℝ ↦ (1 / 2 : ℝ) * y) x = 1 / 2 :=
      (hasDerivAt_const_mul (1 / 2 : ℝ)).deriv
    have h_eq : v * (1 / 2 : ℝ) = v := by
      simpa [h_deriv] using hv.apply_eq_smul
    exact hv.2 (by linarith)
  · intro x hx
    rw [hfr] at hx
    rcases hx with rfl | rfl <;> norm_num

/-- Sharpness witness for the eigenvalue condition on `ℝ`: `F x = 2 * x / (1 + x ^ 2)` on
`D = (-2, 2)` satisfies all hypotheses of Kellogg's theorem except the exclusion of eigenvalue `1`
(which is attained at `c = Real.sqrt (Real.sqrt 5 - 2) ∈ (-2, 2)`), and fails uniqueness by
fixing `-1`, `0`, and `1`. -/
theorem kellogg_eigenvalue_sharpness_rational_Ioo :
    IsOpen (Set.Ioo (-2 : ℝ) 2) ∧ Bornology.IsBounded (Set.Ioo (-2 : ℝ) 2) ∧
      Convex ℝ (Set.Ioo (-2 : ℝ) 2) ∧ (Set.Ioo (-2 : ℝ) 2).Nonempty ∧
      Set.MapsTo (fun x : ℝ ↦ 2 * x / (1 + x ^ 2))
        (closure (Set.Ioo (-2 : ℝ) 2)) (closure (Set.Ioo (-2 : ℝ) 2)) ∧
      ContinuousOn (fun x : ℝ ↦ 2 * x / (1 + x ^ 2)) (closure (Set.Ioo (-2 : ℝ) 2)) ∧
      ContDiffOn ℝ 1 (fun x : ℝ ↦ 2 * x / (1 + x ^ 2)) (Set.Ioo (-2 : ℝ) 2) ∧
      (∀ x ∈ frontier (Set.Ioo (-2 : ℝ) 2), 2 * x / (1 + x ^ 2) ≠ x) ∧
      (∃ c ∈ Set.Ioo (-2 : ℝ) 2,
        Module.End.HasEigenvalue
          (fderiv ℝ (fun x : ℝ ↦ 2 * x / (1 + x ^ 2)) c).toLinearMap 1) ∧
      Function.IsFixedPt (fun y : ℝ ↦ 2 * y / (1 + y ^ 2)) (-1) ∧
      Function.IsFixedPt (fun y : ℝ ↦ 2 * y / (1 + y ^ 2)) 0 ∧
      Function.IsFixedPt (fun y : ℝ ↦ 2 * y / (1 + y ^ 2)) 1 ∧
      ¬ (∃! x : ℝ, x ∈ closure (Set.Ioo (-2 : ℝ) 2) ∧
        Function.IsFixedPt (fun y : ℝ ↦ 2 * y / (1 + y ^ 2)) x) := by
  let F : ℝ → ℝ := fun x ↦ 2 * x / (1 + x ^ 2)
  have hden (x : ℝ) : 1 + x ^ 2 ≠ 0 := by positivity
  have h_bnd (x : ℝ) : -1 ≤ F x ∧ F x ≤ 1 := by
    have hpos : 0 < 1 + x ^ 2 := by positivity
    refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩ <;>
      nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]
  have hcl : closure (Set.Ioo (-2 : ℝ) 2) = Set.Icc (-2 : ℝ) 2 := closure_Ioo (by norm_num)
  have hfr : frontier (Set.Ioo (-2 : ℝ) 2) = {-2, 2} := frontier_Ioo (by norm_num)
  refine ⟨isOpen_Ioo, Metric.isBounded_Ioo (-2) 2, convex_Ioo (-2) 2, ⟨0, by norm_num⟩, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [hcl]
    exact ⟨by linarith [(h_bnd x).1], by linarith [(h_bnd x).2]⟩
  · exact ((continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) hden).continuousOn
  · exact ((contDiff_const.mul contDiff_id).div
      (contDiff_const.add (contDiff_id.pow 2)) hden).contDiffOn
  · intro x hx
    rw [hfr] at hx
    rcases hx with rfl | rfl <;> norm_num
  · have hs5_gt : 2 < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs5_lt : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    let c : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hc_sq : c ^ 2 = Real.sqrt 5 - 2 := Real.sq_sqrt (by linarith)
    have hc_lt : c < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hd_num : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 c := hasDerivAt_const_mul (2 : ℝ)
    have hd_den : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * c) c :=
      (hasDerivAt_const_add_iff (1 : ℝ)).mpr (by simpa using hasDerivAt_pow 2 c)
    have hdiv : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x ^ 2))
        ((2 * (1 + c ^ 2) - 2 * c * (2 * c)) / (1 + c ^ 2) ^ 2) c :=
      HasDerivAt.div hd_num hd_den (hden c)
    have h_slope : ((2 : ℝ) * (1 + c ^ 2) - 2 * c * (2 * c)) / (1 + c ^ 2) ^ 2 = 1 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h_id : (1 + c ^ 2) ^ 2 = 2 * (1 - c ^ 2) := by
        rw [hc_sq]
        nlinarith [h5]
      rw [h_id]
      field_simp [show (1 - c ^ 2 : ℝ) ≠ 0 by nlinarith]
      ring
    have h_deriv : deriv (fun x : ℝ ↦ 2 * x / (1 + x ^ 2)) c = 1 := hdiv.deriv.trans h_slope
    refine ⟨c, ⟨by linarith, by linarith⟩, Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨?_, one_ne_zero⟩)⟩
    rw [Module.End.mem_eigenspace_iff]
    simp [h_deriv]
  · norm_num [Function.IsFixedPt]
  · simp [Function.IsFixedPt]
  · norm_num [Function.IsFixedPt]
  · rintro ⟨x, _, hx_uniq⟩
    have h0 : (0 : ℝ) ∈ closure (Set.Ioo (-2 : ℝ) 2) ∧ Function.IsFixedPt F 0 :=
      ⟨subset_closure ⟨by norm_num, by norm_num⟩, by simp [Function.IsFixedPt, F]⟩
    have h1 : (1 : ℝ) ∈ closure (Set.Ioo (-2 : ℝ) 2) ∧ Function.IsFixedPt F 1 :=
      ⟨subset_closure ⟨by norm_num, by norm_num⟩, by norm_num [Function.IsFixedPt, F]⟩
    exact zero_ne_one ((hx_uniq 0 h0).trans (hx_uniq 1 h1).symm)

/-- Sharpness witness for the boundary-fixed-point condition on `ℝ`: `F x = (x + 1) / 2` on
`D = (-1, 1)` satisfies all smoothness, convexity, self-map, and non-unit-eigenvalue hypotheses
of Kellogg's theorem except `∀ x ∈ frontier D, F x ≠ x`, and its fixed point `1` lies in
`closure D \ D`. -/
theorem kellogg_boundary_sharpness_affine_Ioo :
    IsOpen (Set.Ioo (-1 : ℝ) 1) ∧ Bornology.IsBounded (Set.Ioo (-1 : ℝ) 1) ∧
      Convex ℝ (Set.Ioo (-1 : ℝ) 1) ∧ (Set.Ioo (-1 : ℝ) 1).Nonempty ∧
      Set.MapsTo (fun x : ℝ ↦ (x + 1) / 2)
        (closure (Set.Ioo (-1 : ℝ) 1)) (closure (Set.Ioo (-1 : ℝ) 1)) ∧
      ContinuousOn (fun x : ℝ ↦ (x + 1) / 2) (closure (Set.Ioo (-1 : ℝ) 1)) ∧
      ContDiffOn ℝ 1 (fun x : ℝ ↦ (x + 1) / 2) (Set.Ioo (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        ¬ Module.End.HasEigenvalue
          (fderiv ℝ (fun x : ℝ ↦ (x + 1) / 2) x).toLinearMap 1) ∧
      ((1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) ∧
        Function.IsFixedPt (fun x : ℝ ↦ (x + 1) / 2) 1 ∧ (1 : ℝ) ∉ Set.Ioo (-1 : ℝ) 1) := by
  have hcl : closure (Set.Ioo (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  refine ⟨isOpen_Ioo, Metric.isBounded_Ioo (-1) 1, convex_Ioo (-1) 1, ⟨0, by norm_num⟩, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro x hx
    rw [hcl] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact ((continuous_id.add continuous_const).div_const 2).continuousOn
  · exact ((contDiff_id.add contDiff_const).div_const 2).contDiffOn
  · intro x _ heig
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hd : HasDerivAt (fun y : ℝ ↦ (y + 1) / 2) (1 / 2 : ℝ) x := by
      simpa using HasDerivAt.div_const
        (HasDerivAt.add (hasDerivAt_id x) (hasDerivAt_const x (1 : ℝ))) (2 : ℝ)
    have h_deriv : deriv (fun y : ℝ ↦ (y + 1) / 2) x = 1 / 2 := hd.deriv
    have h_eq : v * (1 / 2 : ℝ) = v := by
      simpa [h_deriv] using hv.apply_eq_smul
    exact hv.2 (by linarith)
  · exact ⟨hcl ▸ (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1),
      by norm_num [Function.IsFixedPt], by norm_num⟩

end Witnesses

end Dynamics
