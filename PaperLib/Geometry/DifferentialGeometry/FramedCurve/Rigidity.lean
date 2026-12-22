module

public import PaperLib.Geometry.DifferentialGeometry.FramedCurve.SphericalLegendre

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Existence, Uniqueness, and Space-Curve Realization for Framed Curves

Existence, initial-value uniqueness, and $\mathrm{SO}(3) \ltimes \mathbb{R}^3$ congruence rigidity
for framed curves and spherical Legendre curves on nontrivial intervals $I \subseteq \mathbb{R}$,
together with the regular non-degenerate Frenet–Serret bridge, the unit-speed space-curve
realization theorem, and concrete witnesses separating $\mathrm{O}(3)$ from $\mathrm{SO}(3)$
congruence and singular from regular non-degenerate behavior under standard Lean axioms.

## Main declarations

- `InnerProductGeometry.eqOn_of_isFramedCurveOn_ivp`,
  `InnerProductGeometry.exists_isFramedCurveOn_ivp`,
  `InnerProductGeometry.exists_isFramedCurveOn_of_curvatures`,
  `InnerProductGeometry.eqOn_of_isSphericalLegendreOn_ivp`,
  `InnerProductGeometry.exists_isSphericalLegendreOn_ivp`,
  `InnerProductGeometry.exists_isSphericalLegendreOn_of_curvatures`
- `InnerProductGeometry.motion_eq_of_isFramedCongruentOn`,
  `InnerProductGeometry.congruent_explicit_of_curvatures_eq`,
  `InnerProductGeometry.isFramedCongruentOn_iff_curvatures_eq`,
  `InnerProductGeometry.exists_specialOrthogonal_iff_sphericalCurvatures_eq`
- `InnerProductGeometry.isFramedCurveOn_frenetWithin`,
  `InnerProductGeometry.framedMu_frenetWithin`,
  `InnerProductGeometry.framedCurvatures_frenetWithin`,
  `InnerProductGeometry.cross3_derivWithin_of_isFramedCurveOn`,
  `InnerProductGeometry.isRegularCurveWithin_iff_framedAlpha_ne_zero`,
  `InnerProductGeometry.isNonDegenerateCurveOn_iff_framedCurvatures`,
  `InnerProductGeometry.frenetCurvatureWithin_of_isFramedCurveOn`,
  `InnerProductGeometry.exists_unitSpeed_nonDegenerateCurveOn_of_curvature_torsion`,
  `InnerProductGeometry.isFramedCongruentOn_frenetWithin_iff`
- `InnerProductGeometry.isFramedCurveOn_circularHelix`,
  `InnerProductGeometry.framedCurvatures_circularHelix`,
  `InnerProductGeometry.not_isFramedCongruentOn_reflected_circularHelix_one_one`,
  `InnerProductGeometry.exists_singular_framedCurve_nonDegenerate_on_Ioi`

## References

* Nozomi Nakatsuyama, Masatomo Takahashi, *Bertrand types of regular curves and Bertrand framed
  curves in the Euclidean 3-space*, arXiv:2403.19138 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Matrix Set Topology WithLp
open scoped ContDiff Interval Matrix RealInnerProductSpace

namespace InnerProductGeometry

/-! ### 1. Linear Skew-Symmetric Matrix ODEs and Framed Curve Existence -/

section SkewMatrixODE
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma inner_eq_dot_rigidity (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma hasDerivWithinAt_euclidean_iff_rigidity {φ : ℝ → ℝ³} {φ' : ℝ³} {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt φ φ' I t ↔
      ∀ j : Fin 3, HasDerivWithinAt (fun s ↦ (φ s).ofLp j) (φ'.ofLp j) I t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun j ↦ ?_
  rw [show PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j ∘L ContinuousLinearMap.toSpanSingleton ℝ φ' =
    ContinuousLinearMap.toSpanSingleton ℝ (φ'.ofLp j) from by ext; simp,
    ← hasDerivWithinAt_iff_hasFDerivWithinAt]

private lemma hasDerivWithinAt_transpose_mul_self_zero {J : Set ℝ}
    {K X : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hskew : ∀ t ∈ J, (K t)ᵀ = -K t)
    (hX : ∀ t ∈ J, ∀ i j : Fin 3, HasDerivWithinAt (fun s ↦ X s i j) ((K t * X t) i j) J t)
    {t : ℝ} (ht : t ∈ J) (i j : Fin 3) :
    HasDerivWithinAt (fun s ↦ ((X s)ᵀ * X s) i j) 0 J t := by
  have hentry : ∀ r l : Fin 3, K t l r = -K t r l := fun r l ↦ by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun (hskew t ht) r) l
  have h00 : K t 0 0 = 0 := by linarith [hentry 0 0]
  have h11 : K t 1 1 = 0 := by linarith [hentry 1 1]
  have h22 : K t 2 2 = 0 := by linarith [hentry 2 2]
  have hraw := (((hX t ht 0 i).mul (hX t ht 0 j)).add
    ((hX t ht 1 i).mul (hX t ht 1 j))).add ((hX t ht 2 i).mul (hX t ht 2 j))
  have hzero : ((K t * X t) 0 i * X t 0 j + X t 0 i * (K t * X t) 0 j +
      ((K t * X t) 1 i * X t 1 j + X t 1 i * (K t * X t) 1 j)) +
      ((K t * X t) 2 i * X t 2 j + X t 2 i * (K t * X t) 2 j) = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, h00, h11, h22,
      hentry 0 1, hentry 0 2, hentry 1 2]; ring
  exact (hraw.congr_deriv hzero).congr
    (fun s _ ↦ by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])

private lemma transpose_mul_self_eq_const_of_skew {J : Set ℝ} (hJ : IsNontrivialInterval J)
    {K X : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hskew : ∀ t ∈ J, (K t)ᵀ = -K t)
    (hX : ∀ t ∈ J, ∀ i j : Fin 3, HasDerivWithinAt (fun s ↦ X s i j) ((K t * X t) i j) J t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) : (X t₁)ᵀ * X t₁ = (X t₂)ᵀ * X t₂ := by
  ext i j; exact eq_const_of_hasDerivWithinAt_zero hJ
    (fun t ht ↦ hasDerivWithinAt_transpose_mul_self_zero hskew hX ht i j) ht₁ ht₂

private lemma eqOn_of_hasDerivWithinAt_skew_mul {J : Set ℝ} (hJ : IsNontrivialInterval J)
    {K X₁ X₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hskew : ∀ t ∈ J, (K t)ᵀ = -K t)
    (hX₁ : ∀ t ∈ J, ∀ i j : Fin 3, HasDerivWithinAt (fun s ↦ X₁ s i j) ((K t * X₁ t) i j) J t)
    (hX₂ : ∀ t ∈ J, ∀ i j : Fin 3, HasDerivWithinAt (fun s ↦ X₂ s i j) ((K t * X₂ t) i j) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h₀ : X₁ t₀ = X₂ t₀) : ∀ t ∈ J, X₁ t = X₂ t := by
  let D : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ X₁ s - X₂ s
  have hD : ∀ t ∈ J, ∀ i j : Fin 3, HasDerivWithinAt (fun s ↦ D s i j) ((K t * D t) i j) J t :=
    fun t ht i j ↦ ((hX₁ t ht i j).sub (hX₂ t ht i j)).congr_deriv (by simp [D, mul_sub])
  have hD₀ : D t₀ = 0 := sub_eq_zero.mpr h₀
  intro t ht
  have hconst := transpose_mul_self_eq_const_of_skew hJ hskew hD ht ht₀
  rw [hD₀, transpose_zero, zero_mul] at hconst
  ext i j
  have hdiag : ((D t)ᵀ * D t) j j = 0 := by rw [hconst]; rfl
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hdiag; simp only [Matrix.transpose_apply] at hdiag
  have h0 : D t 0 j = 0 ∧ D t 1 j = 0 ∧ D t 2 j = 0 :=
    ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hij : D t i j = 0 := by fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2]
  exact sub_eq_zero.mp hij

private lemma mem_specialOrthogonalGroup_of_hasDerivWithinAt_skew_mul {J : Set ℝ}
    (hJ : IsNontrivialInterval J) {K X : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hskew : ∀ t ∈ J, (K t)ᵀ = -K t)
    (hX : ∀ t ∈ J, ∀ i j : Fin 3, HasDerivWithinAt (fun s ↦ X s i j) ((K t * X t) i j) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h₀ : X t₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∀ t ∈ J, X t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  obtain ⟨h₀_orth, h₀_det⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp h₀
  have horth : ∀ t ∈ J, X t ∈ Matrix.orthogonalGroup (Fin 3) ℝ := fun t ht ↦ by
    rw [Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ,
      transpose_mul_self_eq_const_of_skew hJ hskew hX ht ht₀]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp h₀_orth
  have hdet_pm : ∀ t ∈ J, (X t).det = 1 ∨ (X t).det = -1 := fun t ht ↦ by
    have h1 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (horth t ht))
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact mul_self_eq_one_iff.mp h1
  have hc : ∀ i j : Fin 3, ContinuousOn (fun s ↦ X s i j) J := fun i j t ht ↦
    (hX t ht i j).differentiableWithinAt.continuousWithinAt
  have hdet_cont : ContinuousOn (fun s ↦ (X s).det) J := by
    have h3 : (fun s ↦ (X s).det) = fun s ↦
        X s 0 0 * X s 1 1 * X s 2 2 - X s 0 0 * X s 1 2 * X s 2 1 -
          X s 0 1 * X s 1 0 * X s 2 2 + X s 0 1 * X s 1 2 * X s 2 0 +
          X s 0 2 * X s 1 0 * X s 2 1 - X s 0 2 * X s 1 1 * X s 2 0 :=
      funext fun s ↦ Matrix.det_fin_three (X s)
    rw [h3]
    exact (((((((hc 0 0).mul (hc 1 1)).mul (hc 2 2)).sub
      (((hc 0 0).mul (hc 1 2)).mul (hc 2 1))).sub
      (((hc 0 1).mul (hc 1 0)).mul (hc 2 2))).add
      (((hc 0 1).mul (hc 1 2)).mul (hc 2 0))).add
      (((hc 0 2).mul (hc 1 0)).mul (hc 2 1))).sub
      (((hc 0 2).mul (hc 1 1)).mul (hc 2 0))
  have hdet_norm : ∀ t ∈ J, ‖(X t).det‖ = 1 := fun t ht ↦ by
    rcases hdet_pm t ht with h1 | h1 <;> simp [h1]
  have hdet_eq : ∀ t ∈ J, (X t).det = 1 := by
    rcases eq_or_neg_const_on_interval hJ.isConnected hdet_cont continuousOn_const hdet_norm
        hdet_pm with hpos | hneg
    · exact hpos
    · exfalso; have hc₀ := hneg t₀ ht₀; rw [h₀_det] at hc₀; norm_num at hc₀
  exact fun t ht ↦ Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨horth t ht, hdet_eq t ht⟩

private def basisOpCLM (i r : Fin 3) : ℝ³ →L[ℝ] ℝ³ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 (Pi.single i (1 : ℝ)))).comp
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) r)

private def matrixOpCLM (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  ∑ i : Fin 3, ∑ r : Fin 3, A i r • basisOpCLM i r

private lemma matrixOpCLM_apply_ofLp (A : Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ³) (i : Fin 3) :
    (matrixOpCLM A v).ofLp i = ∑ r : Fin 3, A i r * v.ofLp r := by
  fin_cases i <;> simp [matrixOpCLM, basisOpCLM, Fin.sum_univ_three, mul_comm]

private def clampedMatrixSolution (K : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ)
    (E₀ : Matrix (Fin 3) (Fin 3) ℝ) (a b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (TauCeti.dysonSeriesLeft (fun s ↦ matrixOpCLM (K (max a (min b (s + t₀))))) (t - t₀)
      (toLp 2 fun r ↦ E₀ r j)).ofLp i

private lemma clampedMatrixSolution_at_base (K : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ)
    (E₀ : Matrix (Fin 3) (Fin 3) ℝ) (a b : ℝ) :
    clampedMatrixSolution K t₀ E₀ a b t₀ = E₀ := by
  ext i j; simp [clampedMatrixSolution]

private lemma continuous_sum_fin3 {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] {g : Fin 3 → ℝ → E} (hg : ∀ r : Fin 3, Continuous (g r)) :
    Continuous (fun s ↦ ∑ r : Fin 3, g r s) := by
  simp only [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)

private lemma hasDerivAt_clampedMatrixSolution_apply {I : Set ℝ}
    {K : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hK : ∀ i j : Fin 3, ContinuousOn (fun τ ↦ K τ i j) I)
    {t₀ : ℝ} (E₀ : Matrix (Fin 3) (Fin 3) ℝ) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    {t : ℝ} (ht : t ∈ Icc a b) (i j : Fin 3) :
    HasDerivAt (fun s ↦ clampedMatrixSolution K t₀ E₀ a b s i j)
      ((K t * clampedMatrixSolution K t₀ E₀ a b t) i j) t := by
  let M : ℝ → ℝ³ →L[ℝ] ℝ³ := fun s ↦ matrixOpCLM (K (max a (min b (s + t₀))))
  have hclamp_cont : Continuous (fun s : ℝ ↦ max a (min b (s + t₀))) :=
    continuous_const.max (continuous_const.min (continuous_id.add continuous_const))
  have hclamp_mem : ∀ s : ℝ, max a (min b (s + t₀)) ∈ I := fun s ↦
    hsub ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hM : Continuous M := continuous_sum_fin3 fun r ↦ continuous_sum_fin3 fun c ↦
    ((hK r c).comp_continuous hclamp_cont hclamp_mem).smul continuous_const
  let ej : ℝ³ := toLp 2 fun r ↦ E₀ r j
  have hd_col : HasDerivAt (fun s ↦ TauCeti.dysonSeriesLeft M (s - t₀) ej)
      (M (t - t₀) (TauCeti.dysonSeriesLeft M (t - t₀) ej)) t := by
    simpa [Function.comp_def, one_smul] using
      (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM ej (t - t₀)).scomp t
        ((hasDerivAt_id t).sub_const t₀)
  have hMt : M (t - t₀) = matrixOpCLM (K t) := by
    dsimp only [M]; rw [sub_add_cancel, min_eq_right ht.2, max_eq_right ht.1]
  have hd_i := hasDerivWithinAt_euclidean_iff_rigidity.mp (hasDerivWithinAt_univ.mpr hd_col) i
  rw [hasDerivWithinAt_univ, hMt, matrixOpCLM_apply_ofLp] at hd_i
  exact hd_i.congr_deriv (by simp [clampedMatrixSolution, M, ej, Matrix.mul_apply])

private lemma exists_compact_nhdsWithin_containing {I : Set ℝ} (hI : IsNontrivialInterval I)
    {t₀ s₁ x : ℝ} (ht₀ : t₀ ∈ I) (hs₁ : s₁ ∈ I) (hne : s₁ ≠ t₀) (hx : x ∈ I) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ I ∧ t₀ ∈ Icc c d ∧ s₁ ∈ Icc c d ∧ x ∈ Icc c d ∧
      Icc c d ∈ 𝓝[I] x := by
  rcases hI.subset_Ici_or_Iic_or_mem_interior x with hleft | hright | hint
  · let d := max t₀ s₁
    have hdI : d ∈ I := by rcases max_choice t₀ s₁ with h | h <;> simp only [d, h, ht₀, hs₁]
    have hcd : x < d := by
      refine lt_of_le_of_ne (mem_Ici.mp (hleft hdI)) fun heq ↦ hne ?_
      have h1 : t₀ ≤ x := (le_max_left t₀ s₁).trans heq.symm.le
      have h2 : s₁ ≤ x := (le_max_right t₀ s₁).trans heq.symm.le
      linarith [mem_Ici.mp (hleft ht₀), mem_Ici.mp (hleft hs₁)]
    exact ⟨x, d, hcd, hI.1.ordConnected.out hx hdI, ⟨hleft ht₀, le_max_left _ _⟩,
      ⟨hleft hs₁, le_max_right _ _⟩, ⟨le_rfl, hcd.le⟩,
      mem_nhdsWithin.mpr ⟨Iio d, isOpen_Iio, hcd, fun y hy ↦ ⟨hleft hy.2, hy.1.le⟩⟩⟩
  · let c := min t₀ s₁
    have hcI : c ∈ I := by rcases min_choice t₀ s₁ with h | h <;> simp only [c, h, ht₀, hs₁]
    have hcd : c < x := by
      refine lt_of_le_of_ne (mem_Iic.mp (hright hcI)) fun heq ↦ hne ?_
      have h1 : x ≤ t₀ := heq.symm.le.trans (min_le_left t₀ s₁)
      have h2 : x ≤ s₁ := heq.symm.le.trans (min_le_right t₀ s₁)
      linarith [mem_Iic.mp (hright ht₀), mem_Iic.mp (hright hs₁)]
    exact ⟨c, x, hcd, hI.1.ordConnected.out hcI hx, ⟨min_le_left _ _, hright ht₀⟩,
      ⟨min_le_right _ _, hright hs₁⟩, ⟨hcd.le, le_rfl⟩,
      mem_nhdsWithin.mpr ⟨Ioi c, isOpen_Ioi, hcd, fun y hy ↦ ⟨hy.1.le, hright hy.2⟩⟩⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
    let δ := r / 2; have hδ : 0 < δ := half_pos hr; have hδr : δ < r := half_lt_self hr
    have hxl : x - δ ∈ I := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact hδr))
    have hxr : x + δ ∈ I := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδr))
    let c := min (x - δ) (min t₀ s₁); let d := max (x + δ) (max t₀ s₁)
    have hcI : c ∈ I := by
      rcases min_choice (x - δ) (min t₀ s₁) with hc | hc
      · simp only [c, hc, hxl]
      · rcases min_choice t₀ s₁ with hm | hm <;> simp only [c, hc, hm, ht₀, hs₁]
    have hdI : d ∈ I := by
      rcases max_choice (x + δ) (max t₀ s₁) with hd | hd
      · simp only [d, hd, hxr]
      · rcases max_choice t₀ s₁ with hm | hm <;> simp only [d, hd, hm, ht₀, hs₁]
    have hcx : c < x := (min_le_left _ _).trans_lt (sub_lt_self x hδ)
    have hxd : x < d := (lt_add_of_pos_right x hδ).trans_le (le_max_left _ _)
    exact ⟨c, d, hcx.trans hxd, hI.1.ordConnected.out hcI hdI,
      ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩,
      ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩,
      ⟨hcx.le, hxd.le⟩,
      mem_nhdsWithin.mpr ⟨Ioo c d, isOpen_Ioo, ⟨hcx, hxd⟩, fun y hy ↦ ⟨hy.1.1.le, hy.1.2.le⟩⟩⟩

private lemma exists_smooth_specialOrthogonal_matrix_ode {I : Set ℝ} (hI : IsNontrivialInterval I)
    {K : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hK : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun t ↦ K t i j) I)
    (hskew : ∀ t ∈ I, (K t)ᵀ = -K t) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {E₀ : Matrix (Fin 3) (Fin 3) ℝ} (hE₀ : E₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ E : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun t ↦ E t i j) I) ∧ E t₀ = E₀ ∧
      (∀ t ∈ I, E t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t ∈ I, ∀ i j : Fin 3, HasDerivWithinAt (fun s ↦ E s i j) ((K t * E t) i j) I t) := by
  obtain ⟨s₁, hs₁, hne⟩ := hI.2.exists_ne t₀
  let a : ℝ → ℝ := fun t ↦ min t₀ (min s₁ t)
  let b : ℝ → ℝ := fun t ↦ max t₀ (max s₁ t)
  let E : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ clampedMatrixSolution K t₀ E₀ (a t) (b t) t
  have hK_cont : ∀ i j : Fin 3, ContinuousOn (fun τ ↦ K τ i j) I :=
    fun i j ↦ (hK i j).continuousOn
  have hab_lt : ∀ t : ℝ, a t < b t := fun t ↦ by
    have ha_t₀ : a t ≤ t₀ := min_le_left _ _; have ht₀_b : t₀ ≤ b t := le_max_left _ _
    have ha_s₁ : a t ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hs₁_b : s₁ ≤ b t := (le_max_left _ _).trans (le_max_right _ _)
    exact lt_of_le_of_ne (ha_t₀.trans ht₀_b) fun heq ↦ hne (by linarith)
  have heq_on_compact : ∀ {c d : ℝ}, c < d → Icc c d ⊆ I → t₀ ∈ Icc c d → s₁ ∈ Icc c d →
      ∀ t ∈ Icc c d, E t = clampedMatrixSolution K t₀ E₀ c d t := by
    intro c d hcd hcd_sub ht₀_cd hs₁_cd t ht_cd
    have hab_cd : Icc (a t) (b t) ⊆ Icc c d :=
      Icc_subset_Icc (le_min ht₀_cd.1 (le_min hs₁_cd.1 ht_cd.1))
        (max_le ht₀_cd.2 (max_le hs₁_cd.2 ht_cd.2))
    have hab_I : Icc (a t) (b t) ⊆ I := hab_cd.trans hcd_sub
    exact eqOn_of_hasDerivWithinAt_skew_mul (isNontrivialInterval_Icc (hab_lt t))
      (fun s hs ↦ hskew s (hab_I hs))
      (fun s hs i j ↦ (hasDerivAt_clampedMatrixSolution_apply hK_cont E₀ (hab_lt t).le hab_I hs
        i j).hasDerivWithinAt)
      (fun s hs i j ↦ (hasDerivAt_clampedMatrixSolution_apply hK_cont E₀ hcd.le hcd_sub
        (hab_cd hs) i j).hasDerivWithinAt) ⟨min_le_left _ _, le_max_left _ _⟩
      (by rw [clampedMatrixSolution_at_base, clampedMatrixSolution_at_base]) t
      ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hE_t₀ : E t₀ = E₀ := clampedMatrixSolution_at_base K t₀ E₀ (a t₀) (b t₀)
  have hE_deriv : ∀ x ∈ I, ∀ i j : Fin 3,
      HasDerivWithinAt (fun s ↦ E s i j) ((K x * E x) i j) I x := fun x hx i j ↦ by
    obtain ⟨c, d, hcd, hcd_sub, ht₀_cd, hs₁_cd, hx_cd, hnhds⟩ :=
      exists_compact_nhdsWithin_containing hI ht₀ hs₁ hne hx
    have hev : (fun s ↦ E s i j) =ᶠ[𝓝[I] x] fun s ↦ clampedMatrixSolution K t₀ E₀ c d s i j :=
      eventually_of_mem hnhds fun y hy ↦ congrFun (congrFun
        (heq_on_compact hcd hcd_sub ht₀_cd hs₁_cd y hy) i) j
    have hex : E x = clampedMatrixSolution K t₀ E₀ c d x :=
      heq_on_compact hcd hcd_sub ht₀_cd hs₁_cd x hx_cd
    rw [hex]
    exact ((hasDerivAt_clampedMatrixSolution_apply hK_cont E₀ hcd.le hcd_sub hx_cd
      i j).hasDerivWithinAt).congr_of_eventuallyEq hev (congrFun (congrFun hex i) j)
  have hE_so3 : ∀ t ∈ I, E t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_of_hasDerivWithinAt_skew_mul hI hskew hE_deriv ht₀
      (hE_t₀.symm ▸ hE₀)
  have hE_cd_nat : ∀ k : ℕ, ∀ i j : Fin 3, ContDiffOn ℝ k (fun t ↦ E t i j) I := by
    intro k; induction k with
    | zero =>
      exact fun i j ↦ contDiffOn_zero.mpr fun t ht ↦
        (hE_deriv t ht i j).differentiableWithinAt.continuousWithinAt
    | succ k ih =>
      intro i j; push_cast
      have hprod : ContDiffOn ℝ k (fun t ↦ ∑ r : Fin 3, K t i r * E t r j) I :=
        ContDiffOn.sum fun r _ ↦ ((hK i r).of_le (by simp)).mul (ih r j)
      exact (contDiffOn_succ_iff_derivWithin hI.uniqueDiffOn).mpr
        ⟨fun t ht ↦ (hE_deriv t ht i j).differentiableWithinAt, fun h ↦ by simp at h,
          hprod.congr fun t ht ↦ by
            rw [(hE_deriv t ht i j).derivWithin (hI.uniqueDiffOn t ht), Matrix.mul_apply]⟩
  exact ⟨E, fun i j ↦ contDiffOn_infty.mpr fun k ↦ hE_cd_nat k i j, hE_t₀, hE_so3, hE_deriv⟩

private lemma isRightHandedFrame3_rows_of_mem_specialOrthogonalGroup
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsRightHandedFrame3 (toLp 2 (M 0)) (toLp 2 (M 1)) (toLp 2 (M 2)) := by
  obtain ⟨hM_orth, hM_det⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hM
  have hMMt : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM_orth
  have hinner : ∀ i k : Fin 3, ⟪(toLp 2 (M i) : ℝ³), toLp 2 (M k)⟫ = (1 : Matrix _ _ ℝ) i k := by
    intro i k
    rw [inner_eq_dot_rigidity, ofLp_toLp, ofLp_toLp, ← hMMt, Matrix.mul_apply, dotProduct]; rfl
  have hnorm : ∀ i : Fin 3, ‖(toLp 2 (M i) : ℝ³)‖ = 1 := fun i ↦
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [one_pow, ← real_inner_self_eq_norm_sq, hinner i i, Matrix.one_apply_eq])
  have h01 : ⟪(toLp 2 (M 0) : ℝ³), toLp 2 (M 1)⟫ = 0 := by rw [hinner 0 1]; simp
  have h02 : ⟪(toLp 2 (M 0) : ℝ³), toLp 2 (M 2)⟫ = 0 := by rw [hinner 0 2]; simp
  have h12 : ⟪(toLp 2 (M 1) : ℝ³), toLp 2 (M 2)⟫ = 0 := by rw [hinner 1 2]; simp
  let c := cross3 (toLp 2 (M 0)) (toLp 2 (M 1))
  have hf_c : IsRightHandedFrame3 (toLp 2 (M 0)) (toLp 2 (M 1)) c :=
    (isRightHandedFrame3_iff _ _ _).mpr ⟨hnorm 0, hnorm 1, h01, rfl⟩
  have hdet1 : ⟪c, (toLp 2 (M 2) : ℝ³)⟫ = 1 := by
    have hmat : M = Matrix.of ![M 0, M 1, M 2] := by ext i j; fin_cases i <;> rfl
    calc ⟪c, (toLp 2 (M 2) : ℝ³)⟫
        = tripleProduct3 (toLp 2 (M 0)) (toLp 2 (M 1)) (toLp 2 (M 2)) :=
          (tripleProduct3_eq_inner_cross3_left _ _ _).symm
      _ = M.det := by
          rw [tripleProduct3_def, inner_eq_dot_rigidity, ofLp_cross3, ofLp_toLp, ofLp_toLp,
            ofLp_toLp, triple_product_eq_det, hmat]; rfl
      _ = 1 := hM_det
  have hexp := hf_c.eq_inner_smul_add (toLp 2 (M 2))
  rw [h02, h12, hdet1, zero_smul, zero_smul, one_smul, zero_add, zero_add] at hexp
  exact (isRightHandedFrame3_iff _ _ _).mpr ⟨hnorm 0, hnorm 1, h01, hexp⟩

/-- **Initial-value uniqueness for framed curves on a nontrivial interval**: if two framed curves
`(γ, ν₁, ν₂)` and `(γ', ν₁', ν₂')` on `I` share the same four curvatures `(ℓ, m, n, α)` on `I` and
agree at a basepoint `t₀ ∈ I`, then they coincide everywhere on `I`. -/
theorem eqOn_of_isFramedCurveOn_ivp {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hγ' : IsFramedCurveOn I γ' ν₁' ν₂') {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hℓ : ∀ t ∈ I, framedEll ν₁ ν₂ I t = framedEll ν₁' ν₂' I t)
    (hm : ∀ t ∈ I, framedM ν₁ ν₂ I t = framedM ν₁' ν₂' I t)
    (hn : ∀ t ∈ I, framedN ν₁ ν₂ I t = framedN ν₁' ν₂' I t)
    (hα : ∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t = framedAlpha γ' ν₁' ν₂' I t)
    (hγ₀ : γ t₀ = γ' t₀) (hν₁₀ : ν₁ t₀ = ν₁' t₀) (hν₂₀ : ν₂ t₀ = ν₂' t₀) :
    ∀ t ∈ I, γ t = γ' t ∧ ν₁ t = ν₁' t ∧ ν₂ t = ν₂' t := by
  let K : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
    framedSkewMatrix (framedEll ν₁ ν₂ I t) (framedM ν₁ ν₂ I t) (framedN ν₁ ν₂ I t)
  have hE₀ : framedRowMatrix ν₁ ν₂ t₀ = framedRowMatrix ν₁' ν₂' t₀ := by
    have hμ₀ : framedMu ν₁ ν₂ t₀ = framedMu ν₁' ν₂' t₀ := by
      rw [framedMu_def, framedMu_def, hν₁₀, hν₂₀]
    ext i j; fin_cases i <;> simp [hν₁₀, hν₂₀, hμ₀]
  have hE_eq : ∀ t ∈ I, framedRowMatrix ν₁ ν₂ t = framedRowMatrix ν₁' ν₂' t :=
    eqOn_of_hasDerivWithinAt_skew_mul hI (fun t _ ↦ transpose_framedSkewMatrix _ _ _)
      (fun t ht i j ↦ hasDerivWithinAt_framedRowMatrix_apply hγ hI ht i j)
      (fun t ht i j ↦ by
        simpa only [K, hℓ t ht, hm t ht, hn t ht] using
          hasDerivWithinAt_framedRowMatrix_apply hγ' hI ht i j) ht₀ hE₀
  have hν₁_eq : ∀ t ∈ I, ν₁ t = ν₁' t := fun t ht ↦ by
    ext j; simpa using congrFun (congrFun (hE_eq t ht) 0) j
  have hν₂_eq : ∀ t ∈ I, ν₂ t = ν₂' t := fun t ht ↦ by
    ext j; simpa using congrFun (congrFun (hE_eq t ht) 1) j
  have hμ_eq : ∀ t ∈ I, framedMu ν₁ ν₂ t = framedMu ν₁' ν₂' t := fun t ht ↦ by
    rw [framedMu_def, framedMu_def, hν₁_eq t ht, hν₂_eq t ht]
  have hdiff_zero : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ γ s - γ' s) 0 I t := fun t ht ↦
    ((hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ ht).sub
      (hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ' ht)).congr_deriv
      (by rw [hα t ht, hμ_eq t ht, sub_self])
  intro t ht
  exact ⟨sub_eq_zero.mp ((eq_const_of_hasDerivWithinAt_zero hI hdiff_zero ht ht₀).trans
    (sub_eq_zero.mpr hγ₀)), hν₁_eq t ht, hν₂_eq t ht⟩

/-- **Existence theorem for the framed-curve initial-value problem**: given smooth functions
`ℓ, m, n, α` on a nontrivial interval `I`, `t₀ ∈ I`, `p₀ ∈ ℝ³`, and an initial right-handed
orthonormal frame `(u₁, u₂, u₃)`, there exists a framed curve `(γ, ν₁, ν₂)` on `I` with curvature
`(ℓ, m, n, α)` and initial values `(p₀, u₁, u₂)` at `t₀`. -/
theorem exists_isFramedCurveOn_ivp {I : Set ℝ} (hI : IsNontrivialInterval I)
    {ℓ m n α : ℝ → ℝ} (hℓ : ContDiffOn ℝ ∞ ℓ I) (hm : ContDiffOn ℝ ∞ m I)
    (hn : ContDiffOn ℝ ∞ n I) (hα : ContDiffOn ℝ ∞ α I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (p₀ : ℝ³) {u₁ u₂ u₃ : ℝ³} (hu : IsRightHandedFrame3 u₁ u₂ u₃) :
    ∃ γ ν₁ ν₂ : ℝ → ℝ³, IsFramedCurveOn I γ ν₁ ν₂ ∧
      (γ t₀ = p₀ ∧ ν₁ t₀ = u₁ ∧ ν₂ t₀ = u₂) ∧
      ∀ t ∈ I, framedEll ν₁ ν₂ I t = ℓ t ∧ framedM ν₁ ν₂ I t = m t ∧
        framedN ν₁ ν₂ I t = n t ∧ framedAlpha γ ν₁ ν₂ I t = α t := by
  let K : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ framedSkewMatrix (ℓ t) (m t) (n t)
  have hK : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun t ↦ K t i j) I := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact (contDiffOn_const (c := (0 : ℝ))).congr fun t _ ↦
        framedSkewMatrix_apply_00 (ℓ t) (m t) (n t)
    · exact hℓ.congr fun t _ ↦ framedSkewMatrix_apply_01 (ℓ t) (m t) (n t)
    · exact hm.congr fun t _ ↦ framedSkewMatrix_apply_02 (ℓ t) (m t) (n t)
    · exact hℓ.neg.congr fun t _ ↦ framedSkewMatrix_apply_10 (ℓ t) (m t) (n t)
    · exact (contDiffOn_const (c := (0 : ℝ))).congr fun t _ ↦
        framedSkewMatrix_apply_11 (ℓ t) (m t) (n t)
    · exact hn.congr fun t _ ↦ framedSkewMatrix_apply_12 (ℓ t) (m t) (n t)
    · exact hm.neg.congr fun t _ ↦ framedSkewMatrix_apply_20 (ℓ t) (m t) (n t)
    · exact hn.neg.congr fun t _ ↦ framedSkewMatrix_apply_21 (ℓ t) (m t) (n t)
    · exact (contDiffOn_const (c := (0 : ℝ))).congr fun t _ ↦
        framedSkewMatrix_apply_22 (ℓ t) (m t) (n t)
  let E₀ : Matrix (Fin 3) (Fin 3) ℝ := framedRowMatrix (fun _ ↦ u₁) (fun _ ↦ u₂) t₀
  have hE₀ : E₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    framedRowMatrix_mem_specialOrthogonalGroup hu.norm_t hu.norm_n hu.inner_t_n
  obtain ⟨E, hE_cd, hE_t₀, hE_so3, hE_deriv⟩ :=
    exists_smooth_specialOrthogonal_matrix_ode hI hK
      (fun t _ ↦ transpose_framedSkewMatrix _ _ _) ht₀ hE₀
  let ν₁ : ℝ → ℝ³ := fun t ↦ toLp 2 (E t 0)
  let ν₂ : ℝ → ℝ³ := fun t ↦ toLp 2 (E t 1)
  let μstar : ℝ → ℝ³ := fun t ↦ toLp 2 (E t 2)
  let γ : ℝ → ℝ³ := fun t ↦ p₀ + ∫ τ in t₀..t, α τ • μstar τ
  have hν₁_cd : ContDiffOn ℝ ∞ ν₁ I := contDiffOn_euclidean.mpr fun j ↦ hE_cd 0 j
  have hν₂_cd : ContDiffOn ℝ ∞ ν₂ I := contDiffOn_euclidean.mpr fun j ↦ hE_cd 1 j
  have hμ_cd : ContDiffOn ℝ ∞ μstar I := contDiffOn_euclidean.mpr fun j ↦ hE_cd 2 j
  have hγ_cd : ContDiffOn ℝ ∞ γ I :=
    contDiffOn_const.add (contDiffOn_intervalIntegral hI (hα.smul hμ_cd) ht₀)
  have hf_rows : ∀ t ∈ I, IsRightHandedFrame3 (ν₁ t) (ν₂ t) (μstar t) :=
    fun t ht ↦ isRightHandedFrame3_rows_of_mem_specialOrthogonalGroup (hE_so3 t ht)
  have hμ_eq : ∀ t ∈ I, framedMu ν₁ ν₂ t = μstar t := fun t ht ↦ by
    rw [framedMu_def]; exact (hf_rows t ht).cross3_t_n
  have hγ_deriv : ∀ t ∈ I, derivWithin γ I t = α t • μstar t := fun t ht ↦
    ((hasDerivWithinAt_intervalIntegral hI (hα.smul hμ_cd).continuousOn ht₀ ht).const_add
      p₀).derivWithin (hI.uniqueDiffOn t ht)
  have hν₁_deriv : ∀ t ∈ I, derivWithin ν₁ I t = ℓ t • ν₂ t + m t • μstar t := fun t ht ↦
    (hasDerivWithinAt_euclidean_iff_rigidity.mpr fun j ↦ (hE_deriv t ht 0 j).congr_deriv
      (by simp [K, Matrix.mul_apply, Fin.sum_univ_three, ν₂, μstar])).derivWithin
      (hI.uniqueDiffOn t ht)
  have hν₂_deriv : ∀ t ∈ I, derivWithin ν₂ I t = (-ℓ t) • ν₁ t + n t • μstar t := fun t ht ↦
    (hasDerivWithinAt_euclidean_iff_rigidity.mpr fun j ↦ (hE_deriv t ht 1 j).congr_deriv
      (by simp [K, Matrix.mul_apply, Fin.sum_univ_three, ν₁, μstar])).derivWithin
      (hI.uniqueDiffOn t ht)
  have hfc : IsFramedCurveOn I γ ν₁ ν₂ := by
    rw [isFramedCurveOn_iff]
    refine ⟨hγ_cd, hν₁_cd, hν₂_cd,
      fun t ht ↦ ⟨(hf_rows t ht).norm_t, (hf_rows t ht).norm_n, (hf_rows t ht).inner_t_n⟩,
      fun t ht ↦ ?_⟩
    rw [hγ_deriv t ht, real_inner_smul_left, real_inner_smul_left,
      (hf_rows t ht).inner_b_t, (hf_rows t ht).inner_b_n, mul_zero]; exact ⟨rfl, rfl⟩
  have hinit : γ t₀ = p₀ ∧ ν₁ t₀ = u₁ ∧ ν₂ t₀ = u₂ :=
    ⟨by simp [γ], by ext j; simp [ν₁, hE_t₀, E₀], by ext j; simp [ν₂, hE_t₀, E₀]⟩
  refine ⟨γ, ν₁, ν₂, hfc, hinit, fun t ht ↦ ?_⟩
  have hf := hf_rows t ht
  exact ⟨by rw [framedEll_def, hν₁_deriv t ht, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hf.inner_n_n, hf.inner_b_n, mul_one, mul_zero, add_zero],
    by rw [framedM_def, hν₁_deriv t ht, hμ_eq t ht, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hf.inner_n_b, hf.inner_b_b, mul_zero, mul_one, zero_add],
    by rw [framedN_def, hν₂_deriv t ht, hμ_eq t ht, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hf.inner_t_b, hf.inner_b_b, mul_zero, mul_one, zero_add],
    by rw [framedAlpha_def, hγ_deriv t ht, hμ_eq t ht, real_inner_smul_left, hf.inner_b_b,
      mul_one]⟩

/-- **Curvature realization for framed curves**: every smooth quadruple `(ℓ, m, n, α)` on a
nontrivial interval `I` is realized as the curvature of some framed curve on `I`. -/
theorem exists_isFramedCurveOn_of_curvatures {I : Set ℝ} (hI : IsNontrivialInterval I)
    {ℓ m n α : ℝ → ℝ} (hℓ : ContDiffOn ℝ ∞ ℓ I) (hm : ContDiffOn ℝ ∞ m I)
    (hn : ContDiffOn ℝ ∞ n I) (hα : ContDiffOn ℝ ∞ α I) :
    ∃ γ ν₁ ν₂ : ℝ → ℝ³, IsFramedCurveOn I γ ν₁ ν₂ ∧
      ∀ t ∈ I, framedEll ν₁ ν₂ I t = ℓ t ∧ framedM ν₁ ν₂ I t = m t ∧
        framedN ν₁ ν₂ I t = n t ∧ framedAlpha γ ν₁ ν₂ I t = α t := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  obtain ⟨γ, ν₁, ν₂, hfc, _, hcurv⟩ :=
    exists_isFramedCurveOn_ivp hI hℓ hm hn hα ht₀ 0 isRightHandedFrame3_basisFun
  exact ⟨γ, ν₁, ν₂, hfc, hcurv⟩

/-- **Initial-value uniqueness for spherical Legendre curves**: two spherical Legendre curves on
a nontrivial interval `I` with identical spherical curvatures `(α_s, β_s)` on `I` and equal
values at `t₀ ∈ I` coincide everywhere on `I`. -/
theorem eqOn_of_isSphericalLegendreOn_ivp {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γs ν γs' ν' : ℝ → ℝ³} (hs : IsSphericalLegendreOn I γs ν)
    (hs' : IsSphericalLegendreOn I γs' ν') {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hα : ∀ t ∈ I, sphericalAlpha γs ν I t = sphericalAlpha γs' ν' I t)
    (hβ : ∀ t ∈ I, sphericalBeta γs ν I t = sphericalBeta γs' ν' I t)
    (hγ₀ : γs t₀ = γs' t₀) (hν₀ : ν t₀ = ν' t₀) :
    ∀ t ∈ I, γs t = γs' t ∧ ν t = ν' t := by
  have heq := eqOn_of_isFramedCurveOn_ivp hI (hs.isFramedCurveOn_self hI)
    (hs'.isFramedCurveOn_self hI) ht₀
    (fun t ht ↦ (framed_self_of_isSphericalLegendreOn hs ht).2.1.trans
      (framed_self_of_isSphericalLegendreOn hs' ht).2.1.symm)
    (fun t ht ↦ (framed_self_of_isSphericalLegendreOn hs ht).2.2.1.trans
      ((hα t ht).trans (framed_self_of_isSphericalLegendreOn hs' ht).2.2.1.symm))
    (fun t ht ↦ (framed_self_of_isSphericalLegendreOn hs ht).2.2.2.1.trans
      ((hβ t ht).trans (framed_self_of_isSphericalLegendreOn hs' ht).2.2.2.1.symm))
    (fun t ht ↦ (framed_self_of_isSphericalLegendreOn hs ht).2.2.2.2.trans
      ((hα t ht).trans (framed_self_of_isSphericalLegendreOn hs' ht).2.2.2.2.symm))
    hγ₀ hγ₀ hν₀
  exact fun t ht ↦ ⟨(heq t ht).1, (heq t ht).2.2⟩

/-- **Existence theorem for the spherical Legendre initial-value problem**: given smooth functions
`αs, βs` on a nontrivial interval `I`, `t₀ ∈ I`, and an initial right-handed orthonormal frame
`(u₁, u₂, u₃)`, there exists a spherical Legendre curve `(γs, ν)` on `I` with spherical curvatures
`(αs, βs)` satisfying `(γs t₀, ν t₀) = (u₁, u₂)`. -/
theorem exists_isSphericalLegendreOn_ivp {I : Set ℝ} (hI : IsNontrivialInterval I)
    {αs βs : ℝ → ℝ} (hαs : ContDiffOn ℝ ∞ αs I) (hβs : ContDiffOn ℝ ∞ βs I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {u₁ u₂ u₃ : ℝ³} (hu : IsRightHandedFrame3 u₁ u₂ u₃) :
    ∃ γs ν : ℝ → ℝ³, IsSphericalLegendreOn I γs ν ∧ (γs t₀ = u₁ ∧ ν t₀ = u₂) ∧
      ∀ t ∈ I, sphericalAlpha γs ν I t = αs t ∧ sphericalBeta γs ν I t = βs t := by
  obtain ⟨γ, ν₁, ν₂, hfc, ⟨hγ₀, hν₁₀, hν₂₀⟩, hcurv⟩ :=
    exists_isFramedCurveOn_ivp hI contDiffOn_const hαs hβs hαs ht₀ u₁ hu
  have heq : ∀ t ∈ I, γ t = ν₁ t :=
    (eqOn_nu1_iff_adapted_and_framedAlpha_eq_framedM hI hfc).mpr ⟨fun t ht ↦ (hcurv t ht).1,
      fun t ht ↦ (hcurv t ht).2.2.2.trans (hcurv t ht).2.1.symm, t₀, ht₀, hγ₀.trans hν₁₀.symm⟩
  obtain ⟨hsl, hα_eq, hβ_eq⟩ := isSphericalLegendreOn_of_eqOn_nu1 hI hfc heq
  exact ⟨γ, ν₂, hsl, ⟨hγ₀, hν₂₀⟩,
    fun t ht ↦ ⟨(hα_eq t ht).trans (hcurv t ht).2.1, (hβ_eq t ht).trans (hcurv t ht).2.2.1⟩⟩

/-- **Curvature realization for spherical Legendre curves**: every smooth pair `(αs, βs)` on a
nontrivial interval `I` is realized as spherical curvatures of some spherical Legendre curve. -/
theorem exists_isSphericalLegendreOn_of_curvatures {I : Set ℝ} (hI : IsNontrivialInterval I)
    {αs βs : ℝ → ℝ} (hαs : ContDiffOn ℝ ∞ αs I) (hβs : ContDiffOn ℝ ∞ βs I) :
    ∃ γs ν : ℝ → ℝ³, IsSphericalLegendreOn I γs ν ∧
      ∀ t ∈ I, sphericalAlpha γs ν I t = αs t ∧ sphericalBeta γs ν I t = βs t := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  obtain ⟨γs, ν, hsl, _, hcurv⟩ :=
    exists_isSphericalLegendreOn_ivp hI hαs hβs ht₀ isRightHandedFrame3_basisFun
  exact ⟨γs, ν, hsl, hcurv⟩

end SkewMatrixODE

/-! ### 2. Congruence Uniqueness for Framed Curves and Spherical Legendre Curves -/

section CongruenceUniqueness
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Uniqueness of the congruence motion `(A, b) ∈ SO(3) × ℝ³` at any basepoint `t₀ ∈ I`: if
`(γ', ν₁', ν₂') = (Aγ + b, Aν₁, Aν₂)` on `I`, then `A = (E'(t₀))ᵀ * E(t₀)` and
`b = γ'(t₀) - Aγ(t₀)`. -/
theorem motion_eq_of_isFramedCongruentOn {I : Set ℝ} {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³}
    (hγ : IsFramedCurveOn I γ ν₁ ν₂) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : ℝ³)
    (hEq : ∀ t ∈ I, γ' t = toLp 2 (A *ᵥ ofLp (γ t)) + b ∧
      ν₁' t = toLp 2 (A *ᵥ ofLp (ν₁ t)) ∧ ν₂' t = toLp 2 (A *ᵥ ofLp (ν₂ t))) :
    A = (framedRowMatrix ν₁' ν₂' t₀)ᵀ * framedRowMatrix ν₁ ν₂ t₀ ∧
      b = γ' t₀ - toLp 2 (A *ᵥ ofLp (γ t₀)) := by
  have hE₀ := (Matrix.mem_specialOrthogonalGroup_iff.mp
    (hγ.framedRowMatrix_mem_specialOrthogonalGroup ht₀)).1
  have htr := framedRowMatrix_transform hA (hEq t₀ ht₀).2.1 (hEq t₀ ht₀).2.2
  have hAt : Aᵀ = (framedRowMatrix ν₁ ν₂ t₀)ᵀ * framedRowMatrix ν₁' ν₂' t₀ := by
    rw [htr, ← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hE₀,
      Matrix.one_mul]
  refine ⟨?_, eq_sub_of_add_eq' (hEq t₀ ht₀).1.symm⟩
  calc A = Aᵀᵀ := (Matrix.transpose_transpose A).symm
    _ = ((framedRowMatrix ν₁ ν₂ t₀)ᵀ * framedRowMatrix ν₁' ν₂' t₀)ᵀ := by rw [hAt]
    _ = (framedRowMatrix ν₁' ν₂' t₀)ᵀ * framedRowMatrix ν₁ ν₂ t₀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Explicit Euclidean motion realizing congruence when curvatures match: at any `t₀ ∈ I`,
`A = (E'(t₀))ᵀ * E(t₀) ∈ SO(3)` and `b = γ'(t₀) - Aγ(t₀)` map `(γ, ν₁, ν₂)` onto `(γ', ν₁', ν₂')`
across all of `I`. -/
theorem congruent_explicit_of_curvatures_eq {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hγ' : IsFramedCurveOn I γ' ν₁' ν₂') {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hcurv : ∀ t ∈ I, framedEll ν₁ ν₂ I t = framedEll ν₁' ν₂' I t ∧
      framedM ν₁ ν₂ I t = framedM ν₁' ν₂' I t ∧
      framedN ν₁ ν₂ I t = framedN ν₁' ν₂' I t ∧
      framedAlpha γ ν₁ ν₂ I t = framedAlpha γ' ν₁' ν₂' I t) :
    let A := (framedRowMatrix ν₁' ν₂' t₀)ᵀ * framedRowMatrix ν₁ ν₂ t₀
    let b := γ' t₀ - toLp 2 (A *ᵥ ofLp (γ t₀))
    A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      ∀ t ∈ I, γ' t = toLp 2 (A *ᵥ ofLp (γ t)) + b ∧
        ν₁' t = toLp 2 (A *ᵥ ofLp (ν₁ t)) ∧ ν₂' t = toLp 2 (A *ᵥ ofLp (ν₂ t)) := by
  let E₀ := framedRowMatrix ν₁ ν₂ t₀; let E₀' := framedRowMatrix ν₁' ν₂' t₀
  obtain ⟨hE₀_orth, hE₀_det⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp
    (hγ.framedRowMatrix_mem_specialOrthogonalGroup ht₀)
  obtain ⟨hE₀'_orth, hE₀'_det⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp
    (hγ'.framedRowMatrix_mem_specialOrthogonalGroup ht₀)
  let A : Matrix (Fin 3) (Fin 3) ℝ := (E₀')ᵀ * E₀
  have hA_orth : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ]
    calc Aᵀ * A = (E₀ᵀ * E₀') * ((E₀')ᵀ * E₀) := by
          dsimp only [A]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = E₀ᵀ * (E₀' * (E₀')ᵀ) * E₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hE₀'_orth, Matrix.mul_one,
            (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hE₀_orth]
  have hA_det : A.det = 1 := by
    dsimp only [A]; rw [Matrix.det_mul, Matrix.det_transpose, hE₀'_det, hE₀_det, mul_one]
  have hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hA_orth, hA_det⟩
  let b : ℝ³ := γ' t₀ - toLp 2 (A *ᵥ ofLp (γ t₀))
  let γhat : ℝ → ℝ³ := fun t ↦ toLp 2 (A *ᵥ ofLp (γ t)) + b
  let ν₁hat : ℝ → ℝ³ := fun t ↦ toLp 2 (A *ᵥ ofLp (ν₁ t))
  let ν₂hat : ℝ → ℝ³ := fun t ↦ toLp 2 (A *ᵥ ofLp (ν₂ t))
  obtain ⟨hfchat, _, hℓhat, hmhat, hnhat, hαhat⟩ :=
    framedCurve_orthogonal_transform (γ' := γhat) (ν₁' := ν₁hat) (ν₂' := ν₂hat)
      hγ hA_orth b (fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
  have hEhat₀ : framedRowMatrix ν₁hat ν₂hat t₀ = E₀' := by
    rw [framedRowMatrix_transform hA (ν₁' := ν₁hat) (ν₂' := ν₂hat) rfl rfl]
    change E₀ * ((E₀')ᵀ * E₀)ᵀ = E₀'
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hE₀_orth, Matrix.one_mul]
  have hν₁hat₀ : ν₁hat t₀ = ν₁' t₀ := by ext j; simpa [E₀'] using congrFun (congrFun hEhat₀ 0) j
  have hν₂hat₀ : ν₂hat t₀ = ν₂' t₀ := by ext j; simpa [E₀'] using congrFun (congrFun hEhat₀ 1) j
  have heq := eqOn_of_isFramedCurveOn_ivp hI hfchat hγ' ht₀
    (fun t ht ↦ (hℓhat t ht).trans (hcurv t ht).1)
    (fun t ht ↦ by rw [hmhat t ht, hA_det, one_mul]; exact (hcurv t ht).2.1)
    (fun t ht ↦ by rw [hnhat t ht, hA_det, one_mul]; exact (hcurv t ht).2.2.1)
    (fun t ht ↦ by rw [hαhat t ht, hA_det, one_mul]; exact (hcurv t ht).2.2.2)
    (by simp [γhat, b]) hν₁hat₀ hν₂hat₀
  exact ⟨hA, fun t ht ↦ ⟨(heq t ht).1.symm, (heq t ht).2.1.symm, (heq t ht).2.2.symm⟩⟩

/-- **Congruence uniqueness theorem for framed curves**: two framed curves on a nontrivial
interval `I` are congruent via `SO(3) ⋉ ℝ³` if and only if their four curvatures `(ℓ, m, n, α)`
coincide everywhere on `I`. -/
theorem isFramedCongruentOn_iff_curvatures_eq {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hγ' : IsFramedCurveOn I γ' ν₁' ν₂') :
    IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂' ↔
      ∀ t ∈ I, framedEll ν₁ ν₂ I t = framedEll ν₁' ν₂' I t ∧
        framedM ν₁ ν₂ I t = framedM ν₁' ν₂' I t ∧
        framedN ν₁ ν₂ I t = framedN ν₁' ν₂' I t ∧
        framedAlpha γ ν₁ ν₂ I t = framedAlpha γ' ν₁' ν₂' I t := by
  refine ⟨fun hc t ht ↦ ⟨(hc.framedEll_eq hγ ht).symm, (hc.framedM_eq hγ ht).symm,
    (hc.framedN_eq hγ ht).symm, (hc.framedAlpha_eq hγ ht).symm⟩, fun hcurv ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  have hexp := congruent_explicit_of_curvatures_eq hI hγ hγ' ht₀ hcurv
  exact isFramedCongruentOn_iff.mpr ⟨_, hexp.1, _, hexp.2⟩

/-- **Congruence uniqueness theorem for spherical Legendre curves**: two spherical Legendre curves
on a nontrivial interval `I` are related by a proper rotation `A ∈ SO(3)` if and only if their
spherical curvatures `(α_s, β_s)` coincide everywhere on `I`. -/
theorem exists_specialOrthogonal_iff_sphericalCurvatures_eq {I : Set ℝ}
    (hI : IsNontrivialInterval I) {γs ν γs' ν' : ℝ → ℝ³}
    (hs : IsSphericalLegendreOn I γs ν) (hs' : IsSphericalLegendreOn I γs' ν') :
    (∃ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ t ∈ I,
      γs' t = toLp 2 (A *ᵥ ofLp (γs t)) ∧ ν' t = toLp 2 (A *ᵥ ofLp (ν t))) ↔
    ∀ t ∈ I, sphericalAlpha γs ν I t = sphericalAlpha γs' ν' I t ∧
      sphericalBeta γs ν I t = sphericalBeta γs' ν' I t := by
  have hfc := hs.isFramedCurveOn_self hI; have hfc' := hs'.isFramedCurveOn_self hI
  constructor
  · rintro ⟨A, hA, hEq⟩ t ht
    have hcong : IsFramedCongruentOn I γs γs ν γs' γs' ν' := isFramedCongruentOn_iff.mpr
      ⟨A, hA, 0, fun s hsm ↦ ⟨by simp [(hEq s hsm).1], (hEq s hsm).1, (hEq s hsm).2⟩⟩
    have hc := (isFramedCongruentOn_iff_curvatures_eq hI hfc hfc').mp hcong t ht
    have h1 := framed_self_of_isSphericalLegendreOn hs ht
    have h2 := framed_self_of_isSphericalLegendreOn hs' ht
    exact ⟨h1.2.2.1.symm.trans (hc.2.1.trans h2.2.2.1),
      h1.2.2.2.1.symm.trans (hc.2.2.1.trans h2.2.2.2.1)⟩
  · intro hcurv
    refine exists_specialOrthogonal_of_isFramedCongruentOn_spherical hI
      ((isFramedCongruentOn_iff_curvatures_eq hI hfc hfc').mpr fun t ht ↦ ?_)
    have h1 := framed_self_of_isSphericalLegendreOn hs ht
    have h2 := framed_self_of_isSphericalLegendreOn hs' ht
    exact ⟨h1.2.1.trans h2.2.1.symm, h1.2.2.1.trans ((hcurv t ht).1.trans h2.2.2.1.symm),
      h1.2.2.2.1.trans ((hcurv t ht).2.trans h2.2.2.2.1.symm),
      h1.2.2.2.2.trans ((hcurv t ht).1.trans h2.2.2.2.2.symm)⟩

end CongruenceUniqueness

/-! ### 3. Regular Non-Degenerate Frenet Bridge and Unit-Speed Realization -/

section FrenetBridge
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma derivWithin_eq_norm_smul_curveTangentWithin {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsRegularCurveWithin I γ) {t : ℝ} (ht : t ∈ I) :
    derivWithin γ I t = ‖derivWithin γ I t‖ • curveTangentWithin γ I t := by
  rw [curveTangentWithin_def, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hγ.2 t ht)), one_smul]

section NonDegenerateToFramed
variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ)
include hI hγ

/-- **Regular non-degenerate Frenet bridge**: for a non-degenerate curve `γ` on a nontrivial
interval `I`, `(γ, principalNormalWithin γ I, curveBinormalWithin γ I)` is a framed curve. -/
theorem isFramedCurveOn_frenetWithin :
    IsFramedCurveOn I γ (principalNormalWithin γ I) (curveBinormalWithin γ I) := by
  rw [isFramedCurveOn_iff]
  refine ⟨hγ.1, contDiffOn_principalNormalWithin hI hγ, contDiffOn_curveBinormalWithin hI hγ,
    fun t ht ↦ ⟨(isRightHandedFrame3_frenetWithin hγ ht).norm_n,
      (isRightHandedFrame3_frenetWithin hγ ht).norm_b,
      (isRightHandedFrame3_frenetWithin hγ ht).inner_n_b⟩, fun t ht ↦ ?_⟩
  rw [derivWithin_eq_norm_smul_curveTangentWithin hγ.isRegularCurveWithin ht]
  simp [real_inner_smul_left]

omit hI in
/-- For a non-degenerate curve `γ` on `I`, the tangent frame vector of
`(principalNormalWithin γ I, curveBinormalWithin γ I)` equals `curveTangentWithin γ I`. -/
theorem framedMu_frenetWithin {t : ℝ} (ht : t ∈ I) :
    framedMu (principalNormalWithin γ I) (curveBinormalWithin γ I) t =
      curveTangentWithin γ I t := by
  rw [framedMu_def]; exact (isRightHandedFrame3_frenetWithin hγ ht).cross3_n_b

/-- Normal-plane connection curvature `ℓ = ‖γ'_I‖ * τ` of the Frenet framed curve on `I`. -/
theorem framedEll_frenetWithin {t : ℝ} (ht : t ∈ I) :
    framedEll (principalNormalWithin γ I) (curveBinormalWithin γ I) I t =
      ‖derivWithin γ I t‖ * frenetTorsionWithin γ I t := by
  have hf := isRightHandedFrame3_frenetWithin hγ ht
  rw [framedEll_def, derivWithin_principalNormalWithin hI hγ ht, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hf.inner_t_b, hf.inner_b_b,
    mul_zero, mul_one, zero_add]

/-- First normal curvature `m = -‖γ'_I‖ * κ` of the Frenet framed curve on `I`. -/
theorem framedM_frenetWithin {t : ℝ} (ht : t ∈ I) :
    framedM (principalNormalWithin γ I) (curveBinormalWithin γ I) I t =
      -‖derivWithin γ I t‖ * frenetCurvatureWithin γ I t := by
  have hf := isRightHandedFrame3_frenetWithin hγ ht
  rw [framedM_def, framedMu_frenetWithin hγ ht, derivWithin_principalNormalWithin hI hγ ht,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, hf.inner_t_t, hf.inner_b_t,
    mul_one, mul_zero, add_zero, neg_mul]

/-- Second normal curvature `n = 0` of the Frenet framed curve on `I`. -/
theorem framedN_frenetWithin {t : ℝ} (ht : t ∈ I) :
    framedN (principalNormalWithin γ I) (curveBinormalWithin γ I) I t = 0 := by
  have hf := isRightHandedFrame3_frenetWithin hγ ht
  rw [framedN_def, framedMu_frenetWithin hγ ht, derivWithin_curveBinormalWithin hI hγ ht,
    real_inner_smul_left, hf.inner_n_t, mul_zero]

omit hI in
/-- Speed curvature `α = ‖γ'_I‖` of the Frenet framed curve on `I`. -/
theorem framedAlpha_frenetWithin {t : ℝ} (ht : t ∈ I) :
    framedAlpha γ (principalNormalWithin γ I) (curveBinormalWithin γ I) I t =
      ‖derivWithin γ I t‖ := by
  have hf := isRightHandedFrame3_frenetWithin hγ ht
  rw [framedAlpha_def, framedMu_frenetWithin hγ ht]
  nth_rw 1 [derivWithin_eq_norm_smul_curveTangentWithin hγ.isRegularCurveWithin ht]
  rw [real_inner_smul_left, hf.inner_t_t, mul_one]

/-- Combined curvature formulas `(‖γ'_I‖ * τ, -‖γ'_I‖ * κ, 0, ‖γ'_I‖)` for the Frenet framed curve
`(γ, principalNormalWithin γ I, curveBinormalWithin γ I)` on `I`. -/
theorem framedCurvatures_frenetWithin {t : ℝ} (ht : t ∈ I) :
    framedEll (principalNormalWithin γ I) (curveBinormalWithin γ I) I t =
        ‖derivWithin γ I t‖ * frenetTorsionWithin γ I t ∧
      framedM (principalNormalWithin γ I) (curveBinormalWithin γ I) I t =
        -‖derivWithin γ I t‖ * frenetCurvatureWithin γ I t ∧
      framedN (principalNormalWithin γ I) (curveBinormalWithin γ I) I t = 0 ∧
      framedAlpha γ (principalNormalWithin γ I) (curveBinormalWithin γ I) I t =
        ‖derivWithin γ I t‖ :=
  ⟨framedEll_frenetWithin hI hγ ht, framedM_frenetWithin hI hγ ht,
    framedN_frenetWithin hI hγ ht, framedAlpha_frenetWithin hγ ht⟩

end NonDegenerateToFramed

section FramedToNonDegenerate
variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ ν₁ ν₂ : ℝ → ℝ³}
  (hγ : IsFramedCurveOn I γ ν₁ ν₂)
include hI hγ

omit hI in
/-- The base curve `γ` of a framed curve `(γ, ν₁, ν₂)` on `I` is regular on `I` if and only if
`framedAlpha γ ν₁ ν₂ I t ≠ 0` for all `t ∈ I`. -/
theorem isRegularCurveWithin_iff_framedAlpha_ne_zero :
    IsRegularCurveWithin I γ ↔ ∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t ≠ 0 := by
  rw [isRegularCurveWithin_iff]
  exact ⟨fun hreg t ht ↦
      mt (derivWithin_eq_zero_iff_framedAlpha_eq_zero hγ ht).mpr (hreg.2 t ht),
    fun hα ↦ ⟨hγ.contDiffOn_base,
      fun t ht ↦ mt (derivWithin_eq_zero_iff_framedAlpha_eq_zero hγ ht).mp (hα t ht)⟩⟩

/-- Second-derivative cross-product formula for a framed curve `(γ, ν₁, ν₂)` on `I`:
`γ'_I(t) × γ''_I(t) = α(t)² • (n(t) • ν₁(t) - m(t) • ν₂(t))`. -/
theorem cross3_derivWithin_of_isFramedCurveOn {t : ℝ} (ht : t ∈ I) :
    cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t) =
      framedAlpha γ ν₁ ν₂ I t ^ 2 •
        (framedN ν₁ ν₂ I t • ν₁ t - framedM ν₁ ν₂ I t • ν₂ t) := by
  have hα_d := (((contDiffOn_framedAlpha hγ hI).differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hd2 := ((hα_d.smul (hasDerivWithinAt_framedMu hγ hI ht)).congr
    (fun s hs ↦ derivWithin_eq_framedAlpha_smul_framedMu hγ hs)
    (derivWithin_eq_framedAlpha_smul_framedMu hγ ht)).derivWithin (hI.uniqueDiffOn t ht)
  have hf := isRightHandedFrame3_framed hγ ht
  rw [derivWithin_eq_framedAlpha_smul_framedMu hγ ht, hd2]
  simp only [smul_add, neg_smul, cross3_add_right, cross3_smul_left, cross3_smul_right,
    cross3_neg_right, cross3_self, hf.cross3_b_t, hf.cross3_b_n, smul_zero, add_zero,
    neg_neg, smul_smul, sub_eq_add_neg, smul_neg]
  module

private lemma norm_cross3_derivWithin_sq_of_isFramedCurveOn {t : ℝ} (ht : t ∈ I) :
    ‖cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t)‖ ^ 2 =
      framedAlpha γ ν₁ ν₂ I t ^ 4 * (framedM ν₁ ν₂ I t ^ 2 + framedN ν₁ ν₂ I t ^ 2) := by
  have hf := isRightHandedFrame3_framed hγ ht
  rw [cross3_derivWithin_of_isFramedCurveOn hI hγ ht, ← real_inner_self_eq_norm_sq]
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    RCLike.conj_to_real, hf.inner_t_t, hf.inner_n_n, hf.inner_t_n, hf.inner_n_t]; ring

/-- The base curve `γ` of a framed curve `(γ, ν₁, ν₂)` on `I` is non-degenerate on `I` if and only
if `α(t) ≠ 0` and `m(t)² + n(t)² > 0` for every `t ∈ I`. -/
theorem isNonDegenerateCurveOn_iff_framedCurvatures :
    IsNonDegenerateCurveOn I γ ↔
      ∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t ≠ 0 ∧
        0 < framedM ν₁ ν₂ I t ^ 2 + framedN ν₁ ν₂ I t ^ 2 := by
  rw [isNonDegenerateCurveOn_iff]
  refine ⟨fun hnd t ht ↦ ?_, fun hmn ↦ ⟨hγ.contDiffOn_base, fun t ht h0 ↦ ?_⟩⟩
  · have hpos : 0 < ‖cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t)‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (hnd.2 t ht)) 2
    rw [norm_cross3_derivWithin_sq_of_isFramedCurveOn hI hγ ht] at hpos
    refine ⟨fun hα0 ↦ by rw [hα0] at hpos; norm_num at hpos, ?_⟩
    by_contra hle
    have h0 : framedM ν₁ ν₂ I t ^ 2 + framedN ν₁ ν₂ I t ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (by positivity)
    rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  · have hsq := norm_cross3_derivWithin_sq_of_isFramedCurveOn hI hγ ht
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    linarith [mul_pos (Even.pow_pos (by decide : Even 4) (hmn t ht).1) (hmn t ht).2]

/-- Frenet curvature of a framed base curve at a regular point `t ∈ I` (`α(t) ≠ 0`):
`κ_{γ, I}(t) = √(m(t)² + n(t)²) / |α(t)|`. -/
theorem frenetCurvatureWithin_of_isFramedCurveOn {t : ℝ} (ht : t ∈ I)
    (hα : framedAlpha γ ν₁ ν₂ I t ≠ 0) :
    frenetCurvatureWithin γ I t =
      √(framedM ν₁ ν₂ I t ^ 2 + framedN ν₁ ν₂ I t ^ 2) / |framedAlpha γ ν₁ ν₂ I t| := by
  have hnorm_γ : ‖derivWithin γ I t‖ = |framedAlpha γ ν₁ ν₂ I t| := by
    rw [derivWithin_eq_framedAlpha_smul_framedMu hγ ht, norm_smul, Real.norm_eq_abs,
      (isRightHandedFrame3_framed hγ ht).norm_b, mul_one]
  have hnorm_cross : ‖cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t)‖ =
      framedAlpha γ ν₁ ν₂ I t ^ 2 * √(framedM ν₁ ν₂ I t ^ 2 + framedN ν₁ ν₂ I t ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_cross3_derivWithin_sq_of_isFramedCurveOn hI hγ ht, mul_pow,
      Real.sq_sqrt (by positivity)]; ring
  have habs_ne : |framedAlpha γ ν₁ ν₂ I t| ≠ 0 := abs_ne_zero.mpr hα
  rw [frenetCurvatureWithin_eq_norm_cross3_div, hnorm_cross, hnorm_γ, ← sq_abs]
  field_simp [habs_ne]

end FramedToNonDegenerate

/-- **Fundamental existence theorem for unit-speed space curves on an interval**: given smooth
functions `κ, τ` on a nontrivial interval `I` with `0 < κ s` on `I`, there exists a smooth
non-degenerate unit-speed curve `γ : ℝ → ℝ³` on `I` whose within-interval Frenet curvature and
torsion equal `κ` and `τ`. -/
theorem exists_unitSpeed_nonDegenerateCurveOn_of_curvature_torsion {I : Set ℝ}
    (hI : IsNontrivialInterval I) {κ τ : ℝ → ℝ} (hκ : ContDiffOn ℝ ∞ κ I)
    (hτ : ContDiffOn ℝ ∞ τ I) (hκ_pos : ∀ s ∈ I, 0 < κ s) :
    ∃ γ : ℝ → ℝ³, IsNonDegenerateCurveOn I γ ∧ IsUnitSpeedOn I γ ∧
      ∀ s ∈ I, frenetCurvatureWithin γ I s = κ s ∧ frenetTorsionWithin γ I s = τ s := by
  obtain ⟨γ, ν₁, ν₂, hfc, hcurv⟩ := exists_isFramedCurveOn_of_curvatures hI hτ hκ.neg
    contDiffOn_const (contDiffOn_const (c := (1 : ℝ)))
  have hγ1 : ∀ s ∈ I, derivWithin γ I s = framedMu ν₁ ν₂ s := fun s hs ↦ by
    rw [derivWithin_eq_framedAlpha_smul_framedMu hfc hs, (hcurv s hs).2.2.2, one_smul]
  have hunit : IsUnitSpeedOn I γ := isUnitSpeedOn_iff.mpr fun s hs ↦ by
    rw [hγ1 s hs]; exact (isRightHandedFrame3_framed hfc hs).norm_b
  have hγ2 : ∀ s ∈ I, derivWithin (derivWithin γ I) I s = κ s • ν₁ s := fun s hs ↦ by
    rw [derivWithin_congr hγ1 (hγ1 s hs), derivWithin_framedMu hfc hI hs,
      (hcurv s hs).2.1, (hcurv s hs).2.2.1, neg_neg, neg_zero, zero_smul, add_zero]
  have hnd : IsNonDegenerateCurveOn I γ :=
    (isNonDegenerateCurveOn_iff_framedCurvatures hI hfc).mpr fun s hs ↦ by
      rw [(hcurv s hs).2.2.2, (hcurv s hs).2.1, (hcurv s hs).2.2.1]
      exact ⟨one_ne_zero, by nlinarith [hκ_pos s hs]⟩
  have hκ_eq : ∀ s ∈ I, frenetCurvatureWithin γ I s = κ s := fun s hs ↦ by
    rw [frenetCurvatureWithin_of_isUnitSpeedOn hI hfc.contDiffOn_base hunit hs, hγ2 s hs,
      norm_smul, Real.norm_eq_abs, abs_of_pos (hκ_pos s hs), hfc.norm_nu1 hs, mul_one]
  have hN_eq : ∀ s ∈ I, principalNormalWithin γ I s = ν₁ s := fun s hs ↦ by
    rw [principalNormalWithin_def,
      curveNormalAccelWithin_of_isUnitSpeedOn hI hfc.contDiffOn_base hunit hs, hγ2 s hs,
      norm_smul, Real.norm_eq_abs, abs_of_pos (hκ_pos s hs), hfc.norm_nu1 hs, mul_one,
      smul_smul, inv_mul_cancel₀ (hκ_pos s hs).ne', one_smul]
  have hB_eq : ∀ s ∈ I, curveBinormalWithin γ I s = ν₂ s := fun s hs ↦ by
    rw [curveBinormalWithin_def, curveTangentWithin_of_isUnitSpeedOn hunit hs, hγ1 s hs,
      hN_eq s hs]; exact (isRightHandedFrame3_framed hfc hs).cross3_b_t
  have hτ_eq : ∀ s ∈ I, frenetTorsionWithin γ I s = τ s := fun s hs ↦ by
    have hBd : derivWithin (curveBinormalWithin γ I) I s = (-τ s) • ν₁ s := by
      rw [derivWithin_congr hB_eq (hB_eq s hs), derivWithin_framedNu2 hfc hI hs,
        (hcurv s hs).1, (hcurv s hs).2.2.1, zero_smul, add_zero]
    rw [frenetTorsionWithin_def, hunit s hs, inv_one, neg_one_mul, hBd, hN_eq s hs,
      real_inner_smul_left, (isRightHandedFrame3_framed hfc hs).inner_t_t, mul_one, neg_neg]
  exact ⟨γ, hnd, hunit, fun s hs ↦ ⟨hκ_eq s hs, hτ_eq s hs⟩⟩

/-- **Fundamental congruence theorem for unit-speed space curves on an interval**: two unit-speed
non-degenerate curves `γ` and `γ'` on `I` have congruent Frenet framed curves on `I` if and only
if their within-interval Frenet curvatures and torsions coincide on `I`. -/
theorem isFramedCongruentOn_frenetWithin_iff {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ γ' : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ) (hγ' : IsNonDegenerateCurveOn I γ')
    (hunit : IsUnitSpeedOn I γ) (hunit' : IsUnitSpeedOn I γ') :
    IsFramedCongruentOn I γ (principalNormalWithin γ I) (curveBinormalWithin γ I)
        γ' (principalNormalWithin γ' I) (curveBinormalWithin γ' I) ↔
      ∀ s ∈ I, frenetCurvatureWithin γ I s = frenetCurvatureWithin γ' I s ∧
        frenetTorsionWithin γ I s = frenetTorsionWithin γ' I s := by
  rw [isFramedCongruentOn_iff_curvatures_eq hI (isFramedCurveOn_frenetWithin hI hγ)
    (isFramedCurveOn_frenetWithin hI hγ')]
  refine forall₂_congr fun s hs ↦ ?_
  have hc := framedCurvatures_frenetWithin hI hγ hs
  have hc' := framedCurvatures_frenetWithin hI hγ' hs
  rw [hc.1, hc'.1, hc.2.1, hc'.2.1, hc.2.2.1, hc'.2.2.1, hc.2.2.2, hc'.2.2.2,
    isUnitSpeedOn_iff.mp hunit s hs, isUnitSpeedOn_iff.mp hunit' s hs,
    one_mul, one_mul, neg_one_mul, neg_one_mul, neg_inj]
  exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, rfl, rfl⟩⟩

end FrenetBridge

/-! ### 4. Circular Helix, Orientation-Separating Reflection, and Singular Witnesses -/

section RigidityWitnesses
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma inner_toLp_vec3_rigidity (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [inner_eq_dot_rigidity, ofLp_toLp, ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma hasDerivAt_circularHelix_rigidity (r h t : ℝ) :
    HasDerivAt (circularHelix r h) (toLp 2 ![-r * Real.sin t, r * Real.cos t, h]) t := by
  rw [show circularHelix r h = _ from funext (circularHelix_def r h), ← hasDerivWithinAt_univ,
    hasDerivWithinAt_euclidean_iff_rigidity]
  intro j; rw [hasDerivWithinAt_univ]; fin_cases j
  · exact ((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by simp)
  · exact ((Real.hasDerivAt_sin t).const_mul r).congr_deriv (by simp)
  · exact ((hasDerivAt_id' t).const_mul h).congr_deriv (by simp)

private lemma norm_derivWithin_circularHelix {I : Set ℝ} (hI : IsNontrivialInterval I)
    (r h : ℝ) {t : ℝ} (ht : t ∈ I) :
    ‖derivWithin (circularHelix r h) I t‖ = √(r ^ 2 + h ^ 2) := by
  have hd : derivWithin (circularHelix r h) I t = toLp 2 ![-r * Real.sin t, r * Real.cos t, h] :=
    (hasDerivAt_circularHelix_rigidity r h t).hasDerivWithinAt.derivWithin (hI.uniqueDiffOn t ht)
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, hd, inner_toLp_vec3_rigidity, Real.sq_sqrt (by positivity)]
  calc (-r * Real.sin t) * (-r * Real.sin t) + r * Real.cos t * (r * Real.cos t) + h * h
      = r ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + h ^ 2 := by ring
    _ = r ^ 2 + h ^ 2 := by rw [Real.sin_sq_add_cos_sq t]; ring

private lemma isNonDegenerateCurveOn_circularHelix_of_interval {I : Set ℝ}
    (hI : IsNontrivialInterval I) {r : ℝ} (hr : 0 < r) (h : ℝ) :
    IsNonDegenerateCurveOn I (circularHelix r h) := by
  have hcd : ContDiff ℝ ∞ (circularHelix r h) := contDiff_circularHelix r h
  have hd1_eq : EqOn (derivWithin (circularHelix r h) I) (deriv (circularHelix r h)) I :=
    fun s hs ↦ ((hcd.differentiable (by simp)) s).hasDerivAt.hasDerivWithinAt.derivWithin
      (hI.uniqueDiffOn s hs)
  refine isNonDegenerateCurveOn_iff.mpr ⟨hcd.contDiffOn, fun t ht ↦ ?_⟩
  have hd2_eq : derivWithin (derivWithin (circularHelix r h) I) I t =
      deriv (deriv (circularHelix r h)) t :=
    (((((hcd.of_le (m := 2) (by simp)).deriv' (n := 1)).differentiable one_ne_zero t).hasDerivAt
      |>.hasDerivWithinAt).congr hd1_eq (hd1_eq ht)).derivWithin (hI.uniqueDiffOn t ht)
  simpa only [derivWithin_univ, hd1_eq ht, hd2_eq] using
    (isNonDegenerateCurveOn_iff.mp (isNonDegenerateCurveOn_circularHelix hr h)).2 t (mem_univ t)

/-- Positive witness: on any nontrivial interval `I` and for `r > 0`, the circular helix
`circularHelix r h` induces a Frenet framed curve on `I`. -/
theorem isFramedCurveOn_circularHelix {I : Set ℝ} (hI : IsNontrivialInterval I)
    {r : ℝ} (hr : 0 < r) (h : ℝ) :
    IsFramedCurveOn I (circularHelix r h) (principalNormalWithin (circularHelix r h) I)
      (curveBinormalWithin (circularHelix r h) I) :=
  isFramedCurveOn_frenetWithin hI (isNonDegenerateCurveOn_circularHelix_of_interval hI hr h)

/-- Explicit constant curvature quadruple `(h / √(r² + h²), -r / √(r² + h²), 0, √(r² + h²))` of
the circular helix Frenet framed curve on a nontrivial interval `I`. -/
theorem framedCurvatures_circularHelix {I : Set ℝ} (hI : IsNontrivialInterval I)
    {r : ℝ} (hr : 0 < r) (h : ℝ) {t : ℝ} (ht : t ∈ I) :
    framedEll (principalNormalWithin (circularHelix r h) I)
        (curveBinormalWithin (circularHelix r h) I) I t = h / √(r ^ 2 + h ^ 2) ∧
      framedM (principalNormalWithin (circularHelix r h) I)
        (curveBinormalWithin (circularHelix r h) I) I t = -r / √(r ^ 2 + h ^ 2) ∧
      framedN (principalNormalWithin (circularHelix r h) I)
        (curveBinormalWithin (circularHelix r h) I) I t = 0 ∧
      framedAlpha (circularHelix r h) (principalNormalWithin (circularHelix r h) I)
        (curveBinormalWithin (circularHelix r h) I) I t = √(r ^ 2 + h ^ 2) := by
  have hc := framedCurvatures_frenetWithin hI
    (isNonDegenerateCurveOn_circularHelix_of_interval hI hr h) ht
  have hv := norm_derivWithin_circularHelix hI r h ht
  have hcd3 : ContDiff ℝ 3 (circularHelix r h) := contDiff_circularHelix r h
  have hκ : frenetCurvatureWithin (circularHelix r h) I t = r / (r ^ 2 + h ^ 2) := by
    rw [frenetCurvatureWithin_eq_frenetCurvature_of_uniqueDiffOn hcd3 hI.uniqueDiffOn ht,
      frenetCurvature_circularHelix hr]
  have hτ : frenetTorsionWithin (circularHelix r h) I t = h / (r ^ 2 + h ^ 2) := by
    rw [frenetTorsionWithin_eq_frenetTorsion_of_uniqueDiffOn hcd3 hI.uniqueDiffOn ht,
      frenetTorsion_circularHelix hr]
  have hpos : 0 < r ^ 2 + h ^ 2 := by positivity
  have hsqrt_ne : √(r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : √(r ^ 2 + h ^ 2) * √(r ^ 2 + h ^ 2) = r ^ 2 + h ^ 2 := Real.mul_self_sqrt hpos.le
  refine ⟨?_, ?_, hc.2.2.1, hc.2.2.2.trans hv⟩
  · rw [hc.1, hv, hτ, mul_div_assoc', div_eq_div_iff hpos.ne' hsqrt_ne]
    calc √(r ^ 2 + h ^ 2) * h * √(r ^ 2 + h ^ 2)
        = h * (√(r ^ 2 + h ^ 2) * √(r ^ 2 + h ^ 2)) := by ring
      _ = h * (r ^ 2 + h ^ 2) := by rw [hsq]
  · rw [hc.2.1, hv, hκ, mul_div_assoc', div_eq_div_iff hpos.ne' hsqrt_ne]
    calc -√(r ^ 2 + h ^ 2) * r * √(r ^ 2 + h ^ 2)
        = -r * (√(r ^ 2 + h ^ 2) * √(r ^ 2 + h ^ 2)) := by ring
      _ = -r * (r ^ 2 + h ^ 2) := by rw [hsq]

/-- Orientation-separating witness: applying the reflection `R = diag(1, 1, -1) ∈ O(3) \ SO(3)` to
the Frenet framed curve of `circularHelix 1 1` on any nontrivial interval `I` produces an
`O(3)`-related framed curve on `I` that is **not** congruent via `SO(3) ⋉ ℝ³` to the original
framed curve. -/
theorem not_isFramedCongruentOn_reflected_circularHelix_one_one {I : Set ℝ}
    (hI : IsNontrivialInterval I) :
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
    let γ := circularHelix 1 1
    let ν₁ := principalNormalWithin γ I; let ν₂ := curveBinormalWithin γ I
    let γR : ℝ → ℝ³ := fun t ↦ toLp 2 (R *ᵥ ofLp (γ t))
    let ν₁R : ℝ → ℝ³ := fun t ↦ toLp 2 (R *ᵥ ofLp (ν₁ t))
    let ν₂R : ℝ → ℝ³ := fun t ↦ toLp 2 (R *ᵥ ofLp (ν₂ t))
    R ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ R ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      IsFramedCurveOn I γR ν₁R ν₂R ∧ ¬ IsFramedCongruentOn I γ ν₁ ν₂ γR ν₁R ν₂R := by
  intro R γ ν₁ ν₂ γR ν₁R ν₂R
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ]; ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Matrix.diagonal_apply]
  have hR_det : R.det = -1 := by simp [R, Matrix.det_diagonal, Fin.prod_univ_three]
  have hR_not_so3 : R ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun hso ↦ by
    have h1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hso).2; rw [hR_det] at h1; norm_num at h1
  have hfc : IsFramedCurveOn I γ ν₁ ν₂ := isFramedCurveOn_circularHelix hI zero_lt_one 1
  obtain ⟨hfcR, _, _, _, _, hαR⟩ :=
    framedCurve_orthogonal_transform (γ' := γR) (ν₁' := ν₁R) (ν₂' := ν₂R) hfc hR_orth 0
      (fun _ _ ↦ ⟨(add_zero _).symm, rfl, rfl⟩)
  refine ⟨hR_orth, hR_not_so3, hfcR, fun hcong ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  have hα_eq := ((isFramedCongruentOn_iff_curvatures_eq hI hfc hfcR).mp hcong t₀ ht₀).2.2.2
  have hα_val : framedAlpha γ ν₁ ν₂ I t₀ = √2 := by
    have hraw := (framedCurvatures_circularHelix hI zero_lt_one 1 ht₀).2.2.2
    norm_num at hraw; exact hraw
  rw [hα_val, hαR t₀ ht₀, hR_det, hα_val, neg_one_mul] at hα_eq
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Singular-branch witness: there exists a framed curve `(γ, ν₁, ν₂)` on `univ` with curvature
`(1 / √2, -1 / √2, 0, fun t ↦ t)` that fails to be regular on `univ` (having `γ'(0) = 0`) yet
restricts to a regular non-degenerate space curve on `Ioi 0` with curvature `(√2 * t)⁻¹`. -/
theorem exists_singular_framedCurve_nonDegenerate_on_Ioi :
    ∃ γ ν₁ ν₂ : ℝ → ℝ³, IsFramedCurveOn univ γ ν₁ ν₂ ∧
      (∀ t : ℝ, framedEll ν₁ ν₂ univ t = 1 / √2 ∧ framedM ν₁ ν₂ univ t = -1 / √2 ∧
        framedN ν₁ ν₂ univ t = 0 ∧ framedAlpha γ ν₁ ν₂ univ t = t) ∧
      ¬ IsRegularCurveWithin univ γ ∧ IsNonDegenerateCurveOn (Ioi (0 : ℝ)) γ ∧
      ∀ t ∈ Ioi (0 : ℝ), frenetCurvatureWithin γ (Ioi 0) t = (√2 * t)⁻¹ := by
  obtain ⟨γ, ν₁, ν₂, hfc, hcurv⟩ := exists_isFramedCurveOn_of_curvatures isNontrivialInterval_univ
    (contDiffOn_const (c := (1 : ℝ) / √2)) (contDiffOn_const (c := -(1 : ℝ) / √2))
    (contDiffOn_const (c := (0 : ℝ))) contDiffOn_id
  have hnot_reg : ¬ IsRegularCurveWithin univ γ := fun hreg ↦
    (isRegularCurveWithin_iff_framedAlpha_ne_zero hfc).mp hreg 0 (mem_univ 0)
      ((hcurv 0 (mem_univ 0)).2.2.2)
  have hIoi : IsNontrivialInterval (Ioi (0 : ℝ)) :=
    isNontrivialInterval_iff.mpr ⟨convex_Ioi 0, ⟨1, by simp, 2, by simp, by norm_num⟩⟩
  have hfc_pos : IsFramedCurveOn (Ioi 0) γ ν₁ ν₂ := hfc.mono (subset_univ _)
  have hm_pos : ∀ t ∈ Ioi (0 : ℝ), framedM ν₁ ν₂ (Ioi 0) t = -1 / √2 := fun t ht ↦ by
    rw [framedM_def, derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht), ← derivWithin_univ,
      ← framedM_def, (hcurv t (mem_univ t)).2.1]
  have hn_pos : ∀ t ∈ Ioi (0 : ℝ), framedN ν₁ ν₂ (Ioi 0) t = 0 := fun t ht ↦ by
    rw [framedN_def, derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht), ← derivWithin_univ,
      ← framedN_def, (hcurv t (mem_univ t)).2.2.1]
  have hα_pos : ∀ t ∈ Ioi (0 : ℝ), framedAlpha γ ν₁ ν₂ (Ioi 0) t = t := fun t ht ↦ by
    rw [framedAlpha_def, derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht), ← derivWithin_univ,
      ← framedAlpha_def, (hcurv t (mem_univ t)).2.2.2]; rfl
  have hmn_sq : ∀ t ∈ Ioi (0 : ℝ),
      framedM ν₁ ν₂ (Ioi 0) t ^ 2 + framedN ν₁ ν₂ (Ioi 0) t ^ 2 = 1 / 2 := fun t ht ↦ by
    rw [hm_pos t ht, hn_pos t ht]
    calc (-1 / √2) ^ 2 + (0 : ℝ) ^ 2 = 1 / (√2) ^ 2 := by ring
      _ = 1 / 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hnd_pos : IsNonDegenerateCurveOn (Ioi 0) γ :=
    (isNonDegenerateCurveOn_iff_framedCurvatures hIoi hfc_pos).mpr fun t ht ↦
      ⟨by rw [hα_pos t ht]; exact (mem_Ioi.mp ht).ne', by rw [hmn_sq t ht]; norm_num⟩
  refine ⟨γ, ν₁, ν₂, hfc, fun t ↦ hcurv t (mem_univ t), hnot_reg, hnd_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [frenetCurvatureWithin_of_isFramedCurveOn hIoi hfc_pos ht
      (by rw [hα_pos t ht]; exact ht_pos.ne'),
    hmn_sq t ht, hα_pos t ht, abs_of_pos ht_pos, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [hsqrt_pos.ne', ht_pos.ne']

end RigidityWitnesses
end InnerProductGeometry
