module

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Vector-to-Subspace Angles, Condition-Number Distortion, and Limsup Envelopes

This module develops three foundational tools for Lyapunov spectrum and Oseledets filtration
estimates:

1. **Vector-to-subspace angle (`InnerProductGeometry.subspaceAngle`)**: the infimal unoriented
   angle `sInf { θ | ∃ q ∈ V, q ≠ 0 ∧ θ = angle p q }` between a vector `p` and nonzero vectors in
   a real inner product submodule `V`, together with its range `[0, π / 2]`, orthogonal-projection
   `sin`/`cos`/`arcsin` identities, strict positivity outside `V`, and one-dimensional span
   formulas.
2. **Hyperplane angle distortion and oblique-projection norm (`Matrix.subspaceAngle_map_ge` and
   `Matrix.norm_obliqueProj_eq_inv_sin_subspaceAngle`)**: quantitative lower bounds on
   `subspaceAngle (X p) (V.map X)` for nonsingular `X : Matrix (Fin s) (Fin s) ℝ` and hyperplanes
   `V` via `Matrix.l2CondNumber X` and Jordan's inequality, plus the exact `ℓ₂` operator-norm
   identity `‖H‖ = (Real.sin (subspaceAngle p V))⁻¹` for oblique projections along `V` onto `p`.
3. **Limsup growth envelopes (`Dynamics.limsupEnvelope`)**: convexity, global Lipschitz continuity,
   subsequence slope lower bounds, strict monotonicity on `[0, ∞)`, and intermediate-value
   attainment for `μ ↦ Filter.limsup (fun k : ℕ+ ↦ a k + μ * b k) Filter.atTop` with bounded
   sequences `a, b : ℕ+ → ℝ`.

## Main declarations

- `InnerProductGeometry.subspaceAngle`, `InnerProductGeometry.subspaceAngle_def`,
  `InnerProductGeometry.subspaceAngle_bot`, `InnerProductGeometry.subspaceAngle_nonneg`,
  `InnerProductGeometry.subspaceAngle_le_pi_div_two`,
  `InnerProductGeometry.sin_subspaceAngle_eq`, `InnerProductGeometry.cos_subspaceAngle_eq`,
  `InnerProductGeometry.subspaceAngle_eq_arcsin`,
  `InnerProductGeometry.subspaceAngle_pos_of_notMem`,
  `InnerProductGeometry.sin_subspaceAngle_pos_of_notMem`,
  `InnerProductGeometry.subspaceAngle_span_singleton`,
  `InnerProductGeometry.cos_subspaceAngle_span_singleton`.
- `Matrix.subspaceAngle_map_ge`, `Matrix.norm_obliqueProj_eq_inv_sin_subspaceAngle`.
- `Dynamics.limsupEnvelope`, `Dynamics.limsupEnvelope_def`, `Dynamics.limsupEnvelope_zero`,
  `Dynamics.convexOn_limsupEnvelope`, `Dynamics.lipschitzWith_limsupEnvelope`,
  `Dynamics.limsupEnvelope_sub_ge`, `Dynamics.strictMonoOn_limsupEnvelope_Ici`,
  `Dynamics.exists_limsupEnvelope_eq`.

## References

* Adam Czornik, Evgenii Makarov, Michal Niezabitowski, Svetlana Popova, Vasilii Zaitsev,
  *Lyapunov spectra behavior for linear discrete-time systems under small perturbations*,
  arXiv:2106.14691 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace

/-! ### Vector-to-subspace angles in real inner product spaces -/

namespace InnerProductGeometry

section SubspaceAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The infimal unoriented angle between a vector `p : E` and nonzero vectors in a submodule
`V : Submodule ℝ E` (defaulting to `0` when `V = ⊥`). -/
noncomputable def subspaceAngle (p : E) (V : Submodule ℝ E) : ℝ :=
  sInf { θ : ℝ | ∃ q ∈ V, q ≠ 0 ∧ θ = angle p q }

/-- Definitional expansion of `InnerProductGeometry.subspaceAngle`. -/
theorem subspaceAngle_def (p : E) (V : Submodule ℝ E) :
    subspaceAngle p V = sInf { θ : ℝ | ∃ q ∈ V, q ≠ 0 ∧ θ = angle p q } := by rfl

/-- The angle between any vector and the trivial submodule `⊥` is `0`. -/
@[simp, grind =] theorem subspaceAngle_bot (p : E) : subspaceAngle p (⊥ : Submodule ℝ E) = 0 := by
  have hempty : { θ : ℝ | ∃ q ∈ (⊥ : Submodule ℝ E), q ≠ 0 ∧ θ = angle p q } = ∅ := by
    ext θ; simp
  rw [subspaceAngle_def, hempty, Real.sInf_empty]

/-- Every vector-to-subspace angle is nonnegative. -/
theorem subspaceAngle_nonneg (p : E) (V : Submodule ℝ E) : 0 ≤ subspaceAngle p V := by
  rw [subspaceAngle_def]
  exact Real.sInf_nonneg fun θ ⟨_, _, _, hθ⟩ ↦ hθ ▸ angle_nonneg p _

private lemma bddBelow_angleSet (p : E) (V : Submodule ℝ E) :
    BddBelow { θ : ℝ | ∃ q ∈ V, q ≠ 0 ∧ θ = angle p q } :=
  ⟨0, fun _ ⟨_, _, _, hθ⟩ ↦ hθ ▸ angle_nonneg p _⟩

section SubmoduleBounds

variable {p : E} {V : Submodule ℝ E}

/-- For any nontrivial submodule `V ≠ ⊥`, `subspaceAngle p V ≤ π / 2`. -/
theorem subspaceAngle_le_pi_div_two (hV : V ≠ ⊥) : subspaceAngle p V ≤ Real.pi / 2 := by
  obtain ⟨q, hqV, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hbdd := bddBelow_angleSet p V
  have hle1 : subspaceAngle p V ≤ angle p q := csInf_le hbdd ⟨q, hqV, hq0, rfl⟩
  have hle2 : subspaceAngle p V ≤ angle p (-q) :=
    csInf_le hbdd ⟨-q, V.neg_mem hqV, neg_ne_zero.mpr hq0, rfl⟩
  rw [angle_neg_right] at hle2
  linarith

private lemma subspaceAngle_eq_pi_div_two_of_starProjection_eq_zero [V.HasOrthogonalProjection]
    (hV : V ≠ ⊥) (h0 : V.starProjection p = 0) : subspaceAngle p V = Real.pi / 2 := by
  obtain ⟨q₀, hq₀V, hq₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hset : { θ : ℝ | ∃ q ∈ V, q ≠ 0 ∧ θ = angle p q } = {Real.pi / 2} := by
    ext θ; constructor
    · rintro ⟨q, hqV, _, rfl⟩
      rw [Set.mem_singleton_iff, ← inner_eq_zero_iff_angle_eq_pi_div_two]
      simpa [h0] using V.starProjection_inner_eq_zero p q hqV
    · rintro rfl
      refine ⟨q₀, hq₀V, hq₀_ne, ((inner_eq_zero_iff_angle_eq_pi_div_two p q₀).1 ?_).symm⟩
      simpa [h0] using V.starProjection_inner_eq_zero p q₀ hq₀V
  rw [subspaceAngle_def, hset, csInf_singleton]

private lemma inner_self_starProjection (p : E) (V : Submodule ℝ E) [V.HasOrthogonalProjection] :
    ⟪p, V.starProjection p⟫ = ‖V.starProjection p‖ ^ 2 := by
  have horth := V.starProjection_inner_eq_zero p (V.starProjection p) (V.starProjection_apply_mem p)
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [horth, real_inner_self_eq_norm_sq]

private lemma subspaceAngle_eq_of_starProjection_ne_zero [V.HasOrthogonalProjection]
    (hp : p ≠ 0) (h0 : V.starProjection p ≠ 0) :
    subspaceAngle p V = angle p (V.starProjection p) := by
  set p₀ : E := V.starProjection p
  have hp₀V : p₀ ∈ V := V.starProjection_apply_mem p
  have hle : subspaceAngle p V ≤ angle p p₀ :=
    csInf_le (bddBelow_angleSet p V) ⟨p₀, hp₀V, h0, rfl⟩
  refine le_antisymm hle (le_csInf ⟨angle p p₀, p₀, hp₀V, h0, rfl⟩ ?_)
  rintro θ ⟨q, hqV, hq0, rfl⟩
  rw [← Real.strictAntiOn_cos.le_iff_ge ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩]
  have hinner_q : ⟪p, q⟫ = ⟪p₀, q⟫ := by
    have horth := V.starProjection_inner_eq_zero p q hqV
    rwa [inner_sub_left, sub_eq_zero] at horth
  have hcos_p₀ : Real.cos (angle p p₀) = ‖p₀‖ / ‖p‖ := by
    rw [cos_angle, inner_self_starProjection p V]
    change ‖p₀‖ ^ 2 / (‖p‖ * ‖p₀‖) = ‖p₀‖ / ‖p‖
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hp₀_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr h0
    field_simp
  have hcos_q : Real.cos (angle p q) ≤ ‖p₀‖ / ‖p‖ := by
    rw [cos_angle, hinner_q]
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    calc
      ⟪p₀, q⟫ / (‖p‖ * ‖q‖) ≤ (‖p₀‖ * ‖q‖) / (‖p‖ * ‖q‖) :=
        div_le_div_of_nonneg_right (real_inner_le_norm p₀ q) (mul_pos hp_pos hq_pos).le
      _ = ‖p₀‖ / ‖p‖ := by field_simp
  exact hcos_q.trans_eq hcos_p₀.symm

/-- For `p ≠ 0` and `V ≠ ⊥` admitting an orthogonal projection,
`Real.sin (subspaceAngle p V) = ‖Vᗮ.starProjection p‖ / ‖p‖`. -/
theorem sin_subspaceAngle_eq [V.HasOrthogonalProjection] (hp : p ≠ 0) (hV : V ≠ ⊥) :
    Real.sin (subspaceAngle p V) = ‖Vᗮ.starProjection p‖ / ‖p‖ := by
  by_cases h0 : V.starProjection p = 0
  · rw [subspaceAngle_eq_pi_div_two_of_starProjection_eq_zero hV h0, Real.sin_pi_div_two,
      V.starProjection_orthogonal_val, h0, sub_zero, div_self (norm_ne_zero_iff.mpr hp)]
  · rw [subspaceAngle_eq_of_starProjection_ne_zero hp h0]
    set p₀ : E := V.starProjection p
    have hinner : ⟪p, p₀⟫ = ‖p₀‖ ^ 2 := inner_self_starProjection p V
    have hpyth : ‖p‖ ^ 2 = ‖p₀‖ ^ 2 + ‖Vᗮ.starProjection p‖ ^ 2 :=
      V.norm_sq_eq_add_norm_sq_starProjection p
    have hsub : ‖p‖ ^ 2 * ‖p₀‖ ^ 2 - ⟪p, p₀⟫ ^ 2 = (‖Vᗮ.starProjection p‖ * ‖p₀‖) ^ 2 := by
      rw [hinner]
      linear_combination (‖p₀‖ ^ 2) * hpyth
    rw [sin_angle hp h0]
    simp only [real_inner_self_eq_norm_sq, ← sq]
    rw [hsub, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hp₀_ne : ‖p₀‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    field_simp

/-- For `p ≠ 0` and `V ≠ ⊥` admitting an orthogonal projection,
`Real.cos (subspaceAngle p V) = ‖V.starProjection p‖ / ‖p‖`. -/
theorem cos_subspaceAngle_eq [V.HasOrthogonalProjection] (hp : p ≠ 0) (hV : V ≠ ⊥) :
    Real.cos (subspaceAngle p V) = ‖V.starProjection p‖ / ‖p‖ := by
  by_cases h0 : V.starProjection p = 0
  · rw [subspaceAngle_eq_pi_div_two_of_starProjection_eq_zero hV h0, Real.cos_pi_div_two,
      h0, norm_zero, zero_div]
  · rw [subspaceAngle_eq_of_starProjection_ne_zero hp h0, cos_angle, inner_self_starProjection p V]
    have hne : ‖V.starProjection p‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    field_simp

/-- For `p ≠ 0` and `V ≠ ⊥` admitting an orthogonal projection,
`subspaceAngle p V = Real.arcsin (‖Vᗮ.starProjection p‖ / ‖p‖)`. -/
theorem subspaceAngle_eq_arcsin [V.HasOrthogonalProjection] (hp : p ≠ 0) (hV : V ≠ ⊥) :
    subspaceAngle p V = Real.arcsin (‖Vᗮ.starProjection p‖ / ‖p‖) := by
  rw [← sin_subspaceAngle_eq hp hV]
  exact (Real.arcsin_sin (by linarith [subspaceAngle_nonneg p V, Real.pi_pos])
    (subspaceAngle_le_pi_div_two hV)).symm

/-- If `V ≠ ⊥` admits an orthogonal projection and `p ∉ V`, then
`0 < Real.sin (subspaceAngle p V)`. -/
theorem sin_subspaceAngle_pos_of_notMem [V.HasOrthogonalProjection] (hV : V ≠ ⊥) (hp : p ∉ V) :
    0 < Real.sin (subspaceAngle p V) := by
  have hp0 : p ≠ 0 := fun h ↦ hp (h ▸ V.zero_mem)
  rw [sin_subspaceAngle_eq hp0 hV]
  have hw0 : Vᗮ.starProjection p ≠ 0 := by
    rw [V.starProjection_orthogonal_val, sub_ne_zero]
    exact fun h ↦ hp (V.starProjection_eq_self_iff.mp h.symm)
  exact div_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hp0)

/-- If `V ≠ ⊥` admits an orthogonal projection and `p ∉ V`, then `0 < subspaceAngle p V`. -/
theorem subspaceAngle_pos_of_notMem [V.HasOrthogonalProjection] (hV : V ≠ ⊥) (hp : p ∉ V) :
    0 < subspaceAngle p V := by
  refine lt_of_le_of_ne (subspaceAngle_nonneg p V) fun h0 ↦ ?_
  have hsin := sin_subspaceAngle_pos_of_notMem hV hp
  rw [← h0, Real.sin_zero] at hsin
  exact lt_irrefl 0 hsin

end SubmoduleBounds

/-- The angle between `p` and the one-dimensional span `Submodule.span ℝ {q}` equals
`min (angle p q) (angle p (-q))`. -/
theorem subspaceAngle_span_singleton (p : E) {q : E} (hq : q ≠ 0) :
    subspaceAngle p (Submodule.span ℝ {q}) = min (angle p q) (angle p (-q)) := by
  set V := Submodule.span ℝ ({q} : Set E)
  have hqV : q ∈ V := Submodule.subset_span (Set.mem_singleton q)
  have hbdd := bddBelow_angleSet p V
  have hle : subspaceAngle p V ≤ min (angle p q) (angle p (-q)) :=
    le_min (csInf_le hbdd ⟨q, hqV, hq, rfl⟩)
      (csInf_le hbdd ⟨-q, V.neg_mem hqV, neg_ne_zero.mpr hq, rfl⟩)
  refine le_antisymm hle (le_csInf ⟨angle p q, q, hqV, hq, rfl⟩ ?_)
  rintro θ ⟨v, hvV, hv0, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvV
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [angle_smul_right_of_neg p q hr]
    exact min_le_right _ _
  · simp at hv0
  · rw [angle_smul_right_of_pos p q hr]
    exact min_le_left _ _

/-- For nonzero vectors `p, q : E`,
`Real.cos (subspaceAngle p (Submodule.span ℝ {q})) = |⟪p, q⟫| / (‖p‖ * ‖q‖)`. -/
theorem cos_subspaceAngle_span_singleton {p : E} (hp : p ≠ 0) {q : E} (hq : q ≠ 0) :
    Real.cos (subspaceAngle p (Submodule.span ℝ {q})) = |⟪p, q⟫| / (‖p‖ * ‖q‖) := by
  have hpq_pos : 0 < ‖p‖ * ‖q‖ := mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq)
  rw [subspaceAngle_span_singleton p hq]
  rcases le_total 0 ⟪p, q⟫ with hinner | hinner
  · have hle : angle p q ≤ Real.pi / 2 := by
      rw [← Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨angle_nonneg _ _, angle_le_pi _ _⟩, Real.cos_pi_div_two, cos_angle]
      exact div_nonneg hinner hpq_pos.le
    have hmin : min (angle p q) (angle p (-q)) = angle p q := by
      rw [angle_neg_right]
      exact min_eq_left (by linarith)
    rw [hmin, cos_angle, abs_of_nonneg hinner]
  · have hge : Real.pi / 2 ≤ angle p q := inner_nonpos_iff_pi_div_two_le_angle.mp hinner
    have hmin : min (angle p q) (angle p (-q)) = angle p (-q) := by
      rw [angle_neg_right]
      exact min_eq_right (by linarith)
    rw [hmin, cos_angle, inner_neg_right, norm_neg, abs_of_nonpos hinner]

end SubspaceAngle

end InnerProductGeometry

/-! ### Hyperplane angle distortion and oblique-projection norms for matrices -/

namespace Matrix

open scoped Matrix.Norms.L2Operator InnerProductSpace

section EuclideanHyperplane

private lemma span_singleton_sup_eq_top_of_finrank {s : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin s))) (hdim : Module.finrank ℝ V = s - 1)
    (hs : 1 ≤ s) {p : EuclideanSpace ℝ (Fin s)} (hp : p ∉ V) :
    Submodule.span ℝ ({p} : Set (EuclideanSpace ℝ (Fin s))) ⊔ V = ⊤ := by
  have hp0 : p ≠ 0 := fun h ↦ hp (h ▸ V.zero_mem)
  have hinf : Submodule.span ℝ ({p} : Set (EuclideanSpace ℝ (Fin s))) ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxp, hxV⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxp
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have hpV : p ∈ V := by
        simpa [smul_smul, inv_mul_cancel₀ hc] using V.smul_mem c⁻¹ hxV
      exact hp hpV
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ ({p} : Set (EuclideanSpace ℝ (Fin s)))) V
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hp0, hdim] at hsum
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_euclideanSpace_fin]
  omega

private lemma norm_orthogonal_starProjection_map_ge {s : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin s))) (p : EuclideanSpace ℝ (Fin s))
    {X : Matrix (Fin s) (Fin s) ℝ} (hX : IsUnit X) :
    ‖Vᗮ.starProjection p‖ ≤
      ‖X⁻¹‖ * ‖(V.map (Matrix.toEuclideanLin X))ᗮ.starProjection (Matrix.toEuclideanLin X p)‖ := by
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin s)) := V.map (Matrix.toEuclideanLin X)
  set T : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s) :=
    Matrix.toEuclideanCLM (n := Fin s) (𝕜 := ℝ) X
  set Tinv : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s) :=
    Matrix.toEuclideanCLM (n := Fin s) (𝕜 := ℝ) X⁻¹
  obtain ⟨v, hvV, hv_eq⟩ := Submodule.mem_map.mp (W.starProjection_apply_mem (T p))
  have hmin : ‖Vᗮ.starProjection p‖ ≤ ‖p - v‖ := by
    have hsub : Vᗮ.starProjection p = Vᗮ.starProjection (p - v) := by
      rw [map_sub, V.starProjection_orthogonal_apply_eq_zero hvV, sub_zero]
    rw [hsub]
    exact Vᗮ.norm_starProjection_apply_le (p - v)
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hTinv_T : ∀ z : EuclideanSpace ℝ (Fin s), Tinv (T z) = z := fun z ↦ by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul X hdet, Matrix.one_mulVec]
  have hpv : p - v = Tinv (Wᗮ.starProjection (T p)) := by
    rw [W.starProjection_orthogonal_val, ← hv_eq]
    change p - v = Tinv (T p - T v)
    rw [← map_sub, hTinv_T]
  calc
    ‖Vᗮ.starProjection p‖ ≤ ‖p - v‖ := hmin
    _ = ‖Tinv (Wᗮ.starProjection (T p))‖ := congr_arg norm hpv
    _ ≤ ‖Tinv‖ * ‖Wᗮ.starProjection (T p)‖ := Tinv.le_opNorm _
    _ = ‖X⁻¹‖ * ‖Wᗮ.starProjection (Matrix.toEuclideanLin X p)‖ := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]; rfl

private lemma finrank_pos_of_ne_bot {s : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin s))} (hV : V ≠ ⊥) :
    0 < Module.finrank ℝ V := by
  obtain ⟨q, hqV, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({q} : Set (EuclideanSpace ℝ (Fin s)))) ≤
      Module.finrank ℝ V :=
    Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hqV))
  rwa [finrank_span_singleton hq0] at h1

/-- **Hyperplane angle distortion under nonsingular matrices**: for any subspace
`V ⊆ EuclideanSpace ℝ (Fin s)` of dimension `s - 1`, any `p ∉ V`, and any nonsingular matrix
`X : Matrix (Fin s) (Fin s) ℝ`,
`(2 / π) * subspaceAngle p V * (l2CondNumber X) ^ (1 - (s : ℤ)) ≤ subspaceAngle (X p) (X V)`. -/
theorem subspaceAngle_map_ge {s : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin s)))
    (hdim : Module.finrank ℝ V = s - 1) {p : EuclideanSpace ℝ (Fin s)} (hp : p ∉ V)
    {X : Matrix (Fin s) (Fin s) ℝ} (hX : IsUnit X) :
    (2 / Real.pi) * InnerProductGeometry.subspaceAngle p V *
        (Matrix.l2CondNumber X) ^ (1 - (s : ℤ)) ≤
      InnerProductGeometry.subspaceAngle (Matrix.toEuclideanLin X p)
        (V.map (Matrix.toEuclideanLin X)) := by
  by_cases hV : V = ⊥
  · rw [hV, InnerProductGeometry.subspaceAngle_bot, mul_zero, zero_mul]
    exact InnerProductGeometry.subspaceAngle_nonneg _ _
  have hfin_pos : 0 < Module.finrank ℝ V := finrank_pos_of_ne_bot hV
  have hs2 : 2 ≤ s := by omega
  let : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin s)) := V.map (Matrix.toEuclideanLin X)
  set T : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s) :=
    Matrix.toEuclideanCLM (n := Fin s) (𝕜 := ℝ) X
  have hT_inj : Function.Injective (Matrix.toEuclideanLin X) := fun u v huv ↦ by
    apply WithLp.ofLp_injective 2
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hX) (congr_arg WithLp.ofLp huv)
  have hW : W ≠ ⊥ := fun hbot ↦ by
    obtain ⟨q, hqV, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have hmem : Matrix.toEuclideanLin X q ∈ W := Submodule.mem_map_of_mem hqV
    rw [hbot, Submodule.mem_bot] at hmem
    exact hq0 (hT_inj (by simpa using hmem))
  have hTp_notMem : Matrix.toEuclideanLin X p ∉ W := by
    rintro ⟨v, hvV, hv_eq⟩
    exact hp (hT_inj hv_eq ▸ hvV)
  have hp0 : p ≠ 0 := fun h ↦ hp (h ▸ V.zero_mem)
  have hTp0 : Matrix.toEuclideanLin X p ≠ 0 := fun h ↦ hTp_notMem (h ▸ W.zero_mem)
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hTp_pos : 0 < ‖Matrix.toEuclideanLin X p‖ := norm_pos_iff.mpr hTp0
  have hcond_ge : 1 ≤ Matrix.l2CondNumber X := Matrix.one_le_l2CondNumber hX
  have hcond_pos : 0 < Matrix.l2CondNumber X := zero_lt_one.trans_le hcond_ge
  have hzpow : (Matrix.l2CondNumber X) ^ (1 - (s : ℤ)) ≤ (Matrix.l2CondNumber X)⁻¹ := by
    simpa using zpow_le_zpow_right₀ hcond_ge (show (1 : ℤ) - (s : ℤ) ≤ -1 by omega)
  have hsin_le : Real.sin (InnerProductGeometry.subspaceAngle p V) ≤
      Matrix.l2CondNumber X *
        Real.sin (InnerProductGeometry.subspaceAngle (Matrix.toEuclideanLin X p) W) := by
    rw [InnerProductGeometry.sin_subspaceAngle_eq hp0 hV,
      InnerProductGeometry.sin_subspaceAngle_eq hTp0 hW, Matrix.l2CondNumber_def]
    have hproj := norm_orthogonal_starProjection_map_ge V p hX
    have hnorm_Tp : ‖Matrix.toEuclideanLin X p‖ ≤ ‖X‖ * ‖p‖ := by
      change ‖T p‖ ≤ ‖T‖ * ‖p‖
      exact T.le_opNorm p
    have hmul : ‖Vᗮ.starProjection p‖ * ‖Matrix.toEuclideanLin X p‖ ≤
        (‖X‖ * ‖X⁻¹‖) * (‖Wᗮ.starProjection (Matrix.toEuclideanLin X p)‖ * ‖p‖) := by
      calc
        ‖Vᗮ.starProjection p‖ * ‖Matrix.toEuclideanLin X p‖
            ≤ (‖X⁻¹‖ * ‖Wᗮ.starProjection (Matrix.toEuclideanLin X p)‖) * (‖X‖ * ‖p‖) :=
          mul_le_mul hproj hnorm_Tp (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (‖X‖ * ‖X⁻¹‖) * (‖Wᗮ.starProjection (Matrix.toEuclideanLin X p)‖ * ‖p‖) := by ring
    rw [div_le_iff₀ hp_pos]
    calc
      ‖Vᗮ.starProjection p‖ =
          (‖Vᗮ.starProjection p‖ * ‖Matrix.toEuclideanLin X p‖) /
            ‖Matrix.toEuclideanLin X p‖ := by field_simp
      _ ≤ ((‖X‖ * ‖X⁻¹‖) * (‖Wᗮ.starProjection (Matrix.toEuclideanLin X p)‖ * ‖p‖)) /
            ‖Matrix.toEuclideanLin X p‖ :=
          div_le_div_of_nonneg_right hmul hTp_pos.le
      _ = ‖X‖ * ‖X⁻¹‖ * (‖Wᗮ.starProjection (Matrix.toEuclideanLin X p)‖ /
            ‖Matrix.toEuclideanLin X p‖) * ‖p‖ := by ring
  have hjordan : (2 / Real.pi) * InnerProductGeometry.subspaceAngle p V ≤
      Real.sin (InnerProductGeometry.subspaceAngle p V) :=
    Real.mul_le_sin (InnerProductGeometry.subspaceAngle_nonneg p V)
      (InnerProductGeometry.subspaceAngle_le_pi_div_two hV)
  have hsin_map : Real.sin (InnerProductGeometry.subspaceAngle (Matrix.toEuclideanLin X p) W) ≤
      InnerProductGeometry.subspaceAngle (Matrix.toEuclideanLin X p) W :=
    Real.sin_le (InnerProductGeometry.subspaceAngle_nonneg _ _)
  have hθ_nonneg : 0 ≤ (2 / Real.pi) * InnerProductGeometry.subspaceAngle p V :=
    mul_nonneg (by positivity) (InnerProductGeometry.subspaceAngle_nonneg p V)
  calc
    (2 / Real.pi) * InnerProductGeometry.subspaceAngle p V *
        (Matrix.l2CondNumber X) ^ (1 - (s : ℤ))
        ≤ (2 / Real.pi) * InnerProductGeometry.subspaceAngle p V *
            (Matrix.l2CondNumber X)⁻¹ :=
          mul_le_mul_of_nonneg_left hzpow hθ_nonneg
    _ ≤ Real.sin (InnerProductGeometry.subspaceAngle p V) * (Matrix.l2CondNumber X)⁻¹ :=
          mul_le_mul_of_nonneg_right hjordan (inv_nonneg.mpr hcond_pos.le)
    _ ≤ Real.sin (InnerProductGeometry.subspaceAngle (Matrix.toEuclideanLin X p) W) := by
          rw [mul_inv_le_iff₀ hcond_pos, mul_comm]
          exact hsin_le
    _ ≤ InnerProductGeometry.subspaceAngle (Matrix.toEuclideanLin X p) W := hsin_map

/-- **Operator norm of an oblique hyperplane projection**: if `V ⊆ EuclideanSpace ℝ (Fin s)` is a
nontrivial `(s - 1)`-dimensional subspace, `p ∉ V`, and `H : Matrix (Fin s) (Fin s) ℝ` fixes `p`
while annihilating `V`, then `‖H‖ = (Real.sin (InnerProductGeometry.subspaceAngle p V))⁻¹`. -/
theorem norm_obliqueProj_eq_inv_sin_subspaceAngle {s : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin s))) (hV : V ≠ ⊥)
    (hdim : Module.finrank ℝ V = s - 1) {p : EuclideanSpace ℝ (Fin s)} (hp : p ∉ V)
    {H : Matrix (Fin s) (Fin s) ℝ} (hHp : Matrix.toEuclideanLin H p = p)
    (hHV : ∀ x ∈ V, Matrix.toEuclideanLin H x = 0) :
    ‖H‖ = (Real.sin (InnerProductGeometry.subspaceAngle p V))⁻¹ := by
  have hfin_pos : 0 < Module.finrank ℝ V := finrank_pos_of_ne_bot hV
  have hs1 : 1 ≤ s := by omega
  have hp0 : p ≠ 0 := fun h ↦ hp (h ▸ V.zero_mem)
  set w : EuclideanSpace ℝ (Fin s) := Vᗮ.starProjection p
  have hw_eq : w = p - V.starProjection p := V.starProjection_orthogonal_val p
  have hw0 : w ≠ 0 := by
    rw [hw_eq, sub_ne_zero]
    exact fun h ↦ hp (V.starProjection_eq_self_iff.mp h.symm)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set T : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s) :=
    Matrix.toEuclideanCLM (n := Fin s) (𝕜 := ℝ) H
  have hT_eq : ∀ z, T z = Matrix.toEuclideanLin H z := fun _ ↦ rfl
  have htop : Submodule.span ℝ ({p} : Set (EuclideanSpace ℝ (Fin s))) ⊔ V = ⊤ :=
    span_singleton_sup_eq_top_of_finrank V hdim hs1 hp
  have hle : ‖T‖ ≤ ‖p‖ / ‖w‖ := by
    refine T.opNorm_le_bound (div_nonneg (norm_nonneg p) hw_pos.le) fun z ↦ ?_
    have hz_mem : z ∈ Submodule.span ℝ ({p} : Set (EuclideanSpace ℝ (Fin s))) ⊔ V := by
      rw [htop]; trivial
    obtain ⟨u, hu, v, hvV, rfl⟩ := Submodule.mem_sup.mp hz_mem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hTz : T (c • p + v) = c • p := by
      rw [map_add, map_smul, hT_eq p, hT_eq v, hHp, hHV v hvV, add_zero]
    have hwp : ⟪w, p⟫ = ‖w‖ ^ 2 := by
      have hp_split : p = V.starProjection p + w :=
        (V.starProjection_add_starProjection_orthogonal p).symm
      have horth : ⟪w, V.starProjection p⟫ = 0 :=
        (V.mem_orthogonal' w).mp (Vᗮ.starProjection_apply_mem p) _ (V.starProjection_apply_mem p)
      conv_lhs => rw [hp_split]
      rw [inner_add_right, horth, zero_add, real_inner_self_eq_norm_sq]
    have hwv : ⟪w, v⟫ = 0 :=
      (V.mem_orthogonal' w).mp (Vᗮ.starProjection_apply_mem p) v hvV
    have hwz : ⟪w, c • p + v⟫ = c * ‖w‖ ^ 2 := by
      rw [inner_add_right, inner_smul_right, hwp, hwv, add_zero]
    have hc_le : |c| * ‖w‖ ≤ ‖c • p + v‖ := by
      have hcs := abs_real_inner_le_norm w (c • p + v)
      rw [hwz, abs_mul, abs_sq] at hcs
      have hmul : (|c| * ‖w‖) * ‖w‖ ≤ ‖c • p + v‖ * ‖w‖ := by
        calc
          (|c| * ‖w‖) * ‖w‖ = |c| * ‖w‖ ^ 2 := by ring
          _ ≤ ‖w‖ * ‖c • p + v‖ := hcs
          _ = ‖c • p + v‖ * ‖w‖ := mul_comm _ _
      exact le_of_mul_le_mul_right hmul hw_pos
    rw [hTz, norm_smul, Real.norm_eq_abs]
    calc
      |c| * ‖p‖ = (‖p‖ / ‖w‖) * (|c| * ‖w‖) := by field_simp
      _ ≤ (‖p‖ / ‖w‖) * ‖c • p + v‖ :=
        mul_le_mul_of_nonneg_left hc_le (div_nonneg (norm_nonneg p) hw_pos.le)
  have hge : ‖p‖ / ‖w‖ ≤ ‖T‖ := by
    have hTw : T w = p := by
      rw [hw_eq, map_sub, hT_eq p, hT_eq (V.starProjection p), hHp,
        hHV _ (V.starProjection_apply_mem p), sub_zero]
    rw [div_le_iff₀ hw_pos, ← hTw]
    exact T.le_opNorm w
  have hT_norm : ‖H‖ = ‖p‖ / ‖w‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin s) (𝕜 := ℝ) H]
    exact le_antisymm hle hge
  rw [hT_norm, InnerProductGeometry.sin_subspaceAngle_eq hp0 hV, inv_div]

end EuclideanHyperplane

end Matrix

/-! ### Convexity, Lipschitz continuity, and monotonicity of limsup envelopes -/

namespace Dynamics

open Filter
open scoped Topology NNReal

section LimsupEnvelope

/-- The parameterized limsup envelope
`μ ↦ Filter.limsup (fun k : ℕ+ ↦ a k + μ * b k) Filter.atTop`. -/
noncomputable def limsupEnvelope (a b : ℕ+ → ℝ) (μ : ℝ) : ℝ :=
  Filter.limsup (fun k : ℕ+ ↦ a k + μ * b k) Filter.atTop

/-- Definitional expansion of `Dynamics.limsupEnvelope`. -/
theorem limsupEnvelope_def (a b : ℕ+ → ℝ) (μ : ℝ) :
    limsupEnvelope a b μ = Filter.limsup (fun k : ℕ+ ↦ a k + μ * b k) Filter.atTop := by rfl

/-- At `μ = 0`, `limsupEnvelope a b 0` reduces to `Filter.limsup a Filter.atTop`. -/
@[simp, grind =] theorem limsupEnvelope_zero (a b : ℕ+ → ℝ) :
    limsupEnvelope a b 0 = Filter.limsup a Filter.atTop := by
  simp [limsupEnvelope_def]

private lemma abs_le_of_isBounded_range {a : ℕ+ → ℝ} (ha : Bornology.IsBounded (Set.range a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ+, |a k| ≤ C := by
  obtain ⟨C, hC⟩ := ha.subset_closedBall (0 : ℝ)
  have hk : ∀ k : ℕ+, |a k| ≤ C := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self k)
  exact ⟨C, (abs_nonneg (a 1)).trans (hk 1), hk⟩

private lemma isBoundedUnder_linear {a b : ℕ+ → ℝ} (ha : Bornology.IsBounded (Set.range a))
    (hb : Bornology.IsBounded (Set.range b)) (μ : ℝ) :
    Filter.atTop.IsBoundedUnder (· ≤ ·) (fun k : ℕ+ ↦ a k + μ * b k) ∧
      Filter.atTop.IsBoundedUnder (· ≥ ·) (fun k : ℕ+ ↦ a k + μ * b k) := by
  obtain ⟨Ca, _, haC⟩ := abs_le_of_isBounded_range ha
  obtain ⟨Cb, _, hbC⟩ := abs_le_of_isBounded_range hb
  refine ⟨isBoundedUnder_of ⟨Ca + |μ| * Cb, fun k ↦ ?_⟩,
    isBoundedUnder_of ⟨-(Ca + |μ| * Cb), fun k ↦ ?_⟩⟩
  · have h1 := (abs_le.mp (haC k)).2
    have h2 : μ * b k ≤ |μ| * Cb :=
      (le_abs_self (μ * b k)).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbC k) (abs_nonneg μ))
    linarith
  · have h1 := (abs_le.mp (haC k)).1
    have h2 : -(|μ| * Cb) ≤ μ * b k :=
      neg_le_of_abs_le (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbC k) (abs_nonneg μ))
    linarith

private lemma limsup_const_mul_of_nonneg {u : ℕ+ → ℝ}
    (hu_le : Filter.atTop.IsBoundedUnder (· ≤ ·) u)
    (hu_ge : Filter.atTop.IsBoundedUnder (· ≥ ·) u) {c : ℝ} (hc : 0 ≤ c) :
    Filter.limsup (fun k : ℕ+ ↦ c * u k) Filter.atTop = c * Filter.limsup u Filter.atTop := by
  have hmono : Monotone (fun x : ℝ ↦ c * x) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
  exact (hmono.map_limsup_of_continuousAt u (continuous_const_mul c).continuousAt hu_le
    hu_ge.isCoboundedUnder_le).symm

private lemma isBoundedUnder_const_mul {u : ℕ+ → ℝ}
    (hu_le : Filter.atTop.IsBoundedUnder (· ≤ ·) u)
    (hu_ge : Filter.atTop.IsBoundedUnder (· ≥ ·) u) {c : ℝ} (hc : 0 ≤ c) :
    Filter.atTop.IsBoundedUnder (· ≤ ·) (fun k : ℕ+ ↦ c * u k) ∧
      Filter.atTop.IsBoundedUnder (· ≥ ·) (fun k : ℕ+ ↦ c * u k) := by
  obtain ⟨M₁, hM₁⟩ := hu_le
  obtain ⟨M₂, hM₂⟩ := hu_ge
  exact ⟨⟨c * M₁, hM₁.mono fun _ hk ↦ mul_le_mul_of_nonneg_left hk hc⟩,
    ⟨c * M₂, hM₂.mono fun _ hk ↦ mul_le_mul_of_nonneg_left hk hc⟩⟩

/-- For bounded sequences `a, b : ℕ+ → ℝ`, `limsupEnvelope a b` is convex on `ℝ`. -/
theorem convexOn_limsupEnvelope {a b : ℕ+ → ℝ} (ha : Bornology.IsBounded (Set.range a))
    (hb : Bornology.IsBounded (Set.range b)) :
    ConvexOn ℝ Set.univ (limsupEnvelope a b) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  simp only [smul_eq_mul, limsupEnvelope_def]
  have hcongr : (fun k : ℕ+ ↦ a k + (t₁ * x + t₂ * y) * b k) =
      (fun k : ℕ+ ↦ t₁ * (a k + x * b k) + t₂ * (a k + y * b k)) := by
    ext k
    calc
      a k + (t₁ * x + t₂ * y) * b k = (t₁ + t₂) * a k + (t₁ * x + t₂ * y) * b k := by
        rw [ht12, one_mul]
      _ = t₁ * (a k + x * b k) + t₂ * (a k + y * b k) := by ring
  rw [hcongr]
  obtain ⟨hx_le, hx_ge⟩ := isBoundedUnder_linear ha hb x
  obtain ⟨hy_le, hy_ge⟩ := isBoundedUnder_linear ha hb y
  obtain ⟨hu1_le, hu1_ge⟩ := isBoundedUnder_const_mul hx_le hx_ge ht₁
  obtain ⟨hu2_le, hu2_ge⟩ := isBoundedUnder_const_mul hy_le hy_ge ht₂
  have hadd := limsup_add_le hu1_ge hu1_le hu2_ge.isCoboundedUnder_le hu2_le
  rw [limsup_const_mul_of_nonneg hx_le hx_ge ht₁,
    limsup_const_mul_of_nonneg hy_le hy_ge ht₂] at hadd
  exact hadd

/-- For bounded sequences `a, b : ℕ+ → ℝ`, `limsupEnvelope a b` is globally Lipschitz. -/
theorem lipschitzWith_limsupEnvelope {a b : ℕ+ → ℝ} (ha : Bornology.IsBounded (Set.range a))
    (hb : Bornology.IsBounded (Set.range b)) :
    ∃ K : ℝ≥0, LipschitzWith K (limsupEnvelope a b) := by
  obtain ⟨Cb, hCb_nonneg, hbC⟩ := abs_le_of_isBounded_range hb
  refine ⟨⟨Cb, hCb_nonneg⟩, LipschitzWith.of_dist_le_mul fun μ₁ μ₂ ↦ ?_⟩
  have hle : ∀ x y : ℝ, limsupEnvelope a b x - limsupEnvelope a b y ≤ Cb * |x - y| := by
    intro x y
    obtain ⟨hx_le, hx_ge⟩ := isBoundedUnder_linear ha hb x
    obtain ⟨hy_le, hy_ge⟩ := isBoundedUnder_linear ha hb y
    have hpt : ∀ k : ℕ+, a k + x * b k ≤ (a k + y * b k) + Cb * |x - y| := fun k ↦ by
      have hdiff : (x - y) * b k ≤ Cb * |x - y| :=
        (le_abs_self _).trans (by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hbC k) (abs_nonneg (x - y)))
      have heq : a k + x * b k = (a k + y * b k) + (x - y) * b k := by ring
      linarith
    have hy_shift : Filter.atTop.IsBoundedUnder (· ≤ ·)
        (fun k : ℕ+ ↦ (a k + y * b k) + Cb * |x - y|) := by
      obtain ⟨M, hM⟩ := hy_le
      rw [Filter.eventually_map] at hM
      refine ⟨M + Cb * |x - y|, Filter.eventually_map.mpr (hM.mono fun k hk ↦ ?_)⟩
      dsimp only at hk ⊢
      linarith
    have hls := limsup_le_limsup (Eventually.of_forall hpt) hx_ge.isCoboundedUnder_le hy_shift
    rw [limsup_add_const Filter.atTop (fun k : ℕ+ ↦ a k + y * b k) (Cb * |x - y|) hy_le
      hy_ge.isCoboundedUnder_le] at hls
    exact sub_le_iff_le_add'.mpr hls
  rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  exact ⟨hle μ₁ μ₂, by rw [abs_sub_comm]; exact hle μ₂ μ₁⟩

/-- Subsequence slope lower bound for `limsupEnvelope`: if `a (k j) → limsupEnvelope a b 0` and
`b (k j) → ρ` along `k j → ∞`, then `ρ * μ ≤ limsupEnvelope a b μ - limsupEnvelope a b 0` for
every `0 ≤ μ`. -/
theorem limsupEnvelope_sub_ge {a b : ℕ+ → ℝ} (ha : Bornology.IsBounded (Set.range a))
    (hb : Bornology.IsBounded (Set.range b)) {k : ℕ+ → ℕ+}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hlim_a : Filter.Tendsto (fun j ↦ a (k j)) Filter.atTop (𝓝 (limsupEnvelope a b 0)))
    {ρ : ℝ} (hlim_b : Filter.Tendsto (fun j ↦ b (k j)) Filter.atTop (𝓝 ρ))
    {μ : ℝ} (hμ : 0 ≤ μ) :
    ρ * μ ≤ limsupEnvelope a b μ - limsupEnvelope a b 0 := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · simp
  · have htend : Filter.Tendsto (fun j : ℕ+ ↦ a (k j) + μ * b (k j)) Filter.atTop
        (𝓝 (limsupEnvelope a b 0 + μ * ρ)) := hlim_a.add (hlim_b.const_mul μ)
    have hsub_eq : Filter.limsup (fun j : ℕ+ ↦ a (k j) + μ * b (k j)) Filter.atTop =
        limsupEnvelope a b 0 + μ * ρ := htend.limsup_eq
    obtain ⟨h_le, h_ge⟩ := isBoundedUnder_linear ha hb μ
    have hmap_ge : (Filter.map k Filter.atTop).IsBoundedUnder (· ≥ ·)
        (fun n : ℕ+ ↦ a n + μ * b n) := by
      obtain ⟨M, hM⟩ := h_ge
      rw [Filter.eventually_map] at hM
      refine ⟨M, ?_⟩
      rw [Filter.eventually_map]
      exact hk.eventually hM
    have hcomp : Filter.limsup ((fun n : ℕ+ ↦ a n + μ * b n) ∘ k) Filter.atTop ≤
        Filter.limsup (fun n : ℕ+ ↦ a n + μ * b n) Filter.atTop :=
      hk.limsup_comp_le_limsup hmap_ge.isCoboundedUnder_le h_le
    change Filter.limsup (fun j : ℕ+ ↦ a (k j) + μ * b (k j)) Filter.atTop ≤
      limsupEnvelope a b μ at hcomp
    rw [hsub_eq] at hcomp
    linarith [hμ_pos]

/-- If `a (k j) → limsupEnvelope a b 0` and `b (k j) → ρ` with `0 < ρ` along `k j → ∞`, then
`limsupEnvelope a b` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_limsupEnvelope_Ici {a b : ℕ+ → ℝ} (ha : Bornology.IsBounded (Set.range a))
    (hb : Bornology.IsBounded (Set.range b)) {k : ℕ+ → ℕ+}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hlim_a : Filter.Tendsto (fun j ↦ a (k j)) Filter.atTop (𝓝 (limsupEnvelope a b 0)))
    {ρ : ℝ} (hlim_b : Filter.Tendsto (fun j ↦ b (k j)) Filter.atTop (𝓝 ρ)) (hρ : 0 < ρ) :
    StrictMonoOn (limsupEnvelope a b) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy_pos : (0 : ℝ) < y := hx0.trans_lt hxy
  have hf0_lt : limsupEnvelope a b 0 < limsupEnvelope a b y := by
    have hsub := limsupEnvelope_sub_ge ha hb hk hlim_a hlim_b hy_pos.le
    nlinarith
  let t : ℝ := x / y
  have ht0 : 0 ≤ t := div_nonneg hx0 hy_pos.le
  have ht1 : t < 1 := (div_lt_one hy_pos).mpr hxy
  have h1mt0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  have hconv := (convexOn_limsupEnvelope ha hb).2 (Set.mem_univ 0) (Set.mem_univ y)
    h1mt0 ht0 (sub_add_cancel 1 t)
  have hcomb : (1 - t) • (0 : ℝ) + t • y = x := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    exact div_mul_cancel₀ x hy_pos.ne'
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hlt : (1 - t) * limsupEnvelope a b 0 + t * limsupEnvelope a b y <
      (1 - t) * limsupEnvelope a b y + t * limsupEnvelope a b y := by
    linarith [mul_lt_mul_of_pos_left hf0_lt h1mt_pos]
  have hsum : (1 - t) * limsupEnvelope a b y + t * limsupEnvelope a b y = limsupEnvelope a b y := by
    ring
  exact hconv.trans_lt (hlt.trans_eq hsum)

/-- Intermediate-value attainment for `limsupEnvelope`: under the positive-slope subsequence
hypothesis `0 < ρ`, for every `0 ≤ t` there exists `μ ∈ [0, t / ρ]` with
`limsupEnvelope a b μ = limsupEnvelope a b 0 + t`. -/
theorem exists_limsupEnvelope_eq {a b : ℕ+ → ℝ} (ha : Bornology.IsBounded (Set.range a))
    (hb : Bornology.IsBounded (Set.range b)) {k : ℕ+ → ℕ+}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hlim_a : Filter.Tendsto (fun j ↦ a (k j)) Filter.atTop (𝓝 (limsupEnvelope a b 0)))
    {ρ : ℝ} (hlim_b : Filter.Tendsto (fun j ↦ b (k j)) Filter.atTop (𝓝 ρ)) (hρ : 0 < ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ μ ∈ Set.Icc 0 (t / ρ), limsupEnvelope a b μ = limsupEnvelope a b 0 + t := by
  obtain ⟨K, hK⟩ := lipschitzWith_limsupEnvelope ha hb
  have hab : 0 ≤ t / ρ := div_nonneg ht hρ.le
  have hsub := limsupEnvelope_sub_ge ha hb hk hlim_a hlim_b hab
  have hmul : ρ * (t / ρ) = t := mul_div_cancel₀ t hρ.ne'
  rw [hmul] at hsub
  have hmem : limsupEnvelope a b 0 + t ∈
      Set.Icc (limsupEnvelope a b 0) (limsupEnvelope a b (t / ρ)) :=
    ⟨by linarith, by linarith⟩
  exact intermediate_value_Icc hab hK.continuous.continuousOn hmem

end LimsupEnvelope

end Dynamics
