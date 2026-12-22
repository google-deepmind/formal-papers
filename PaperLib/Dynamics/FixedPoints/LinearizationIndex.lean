module

public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Dynamics.FixedPoints.Linearization
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Fréchet Linearization and Finite-Rank Projection Formulas for the Leray–Schauder Index

Linearization invariance and finite-rank spectral-projection determinant-sign evaluation for
`Dynamics.leraySchauderIndex`:
1. **Finite-dimensional linear index**: `Dynamics.finiteDimFixedPointIndex_linear_of_mem` evaluates
   `Dynamics.finiteDimFixedPointIndex L U` for any linear endomorphism `L: V →ₗ[ℝ] V` with
   `LinearMap.det (LinearMap.id - L) ≠ 0` on any open set `U ⊆ V` containing `0` as
   `SignType.sign (LinearMap.det (LinearMap.id - L))`.
2. **Coercivity & compact Fréchet derivatives**: `Dynamics.exists_pos_norm_le_norm_sub_of_isCompact`
   shows `I - K` is bounded below whenever `K: E →L[ℝ] E` maps `closedBall 0 1` into a precompact
   set and `I - K` is injective, and `Dynamics.isCompact_closure_fderiv_image_of_isCompact` proves
   that the Fréchet derivative of a locally compact map on a Banach space is compact.
3. **Commuting finite-rank projections**: `Dynamics.leraySchauderIndex_linear_of_projection`
   homotopes `(1 - t) K + t (P ∘ K)` to compute `Dynamics.leraySchauderIndex K (Metric.ball 0 r)`
   as `SignType.sign (LinearMap.det (LinearMap.id - K|_{V₀}))` whenever `P` projects onto
   finite-dimensional `V₀`, commutes with `K`, and satisfies `‖K.comp (id - P)‖ < 1`.
4. **Fréchet linearization**: `Dynamics.leraySchauderIndex_eq_linear_of_hasFDerivAt` equates the
   local Leray–Schauder index of a locally compact map `T` at an isolated fixed point `x₀` with
   `Function.Injective (fun v ↦ v - K v)` to the index of `K` and (under a commuting finite-rank
   projection) to the sign of `LinearMap.det (LinearMap.id - K|_{V₀})`.

## Main declarations

- `Dynamics.finiteDimFixedPointIndex_linear_ball`,
  `Dynamics.finiteDimFixedPointIndex_linear_of_mem`: determinant-sign formula for linear maps on
  finite-dimensional real normed spaces.
- `Dynamics.exists_pos_norm_le_norm_sub_of_isCompact`: coercivity of `I - K` for compact injective
  operators.
- `Dynamics.isCompact_closure_fderiv_image_of_isCompact`: compactness of the Fréchet derivative of
  a locally compact map on a real Banach space.
- `Dynamics.leraySchauderIndex_linear_of_projection`: finite-rank commuting projection sign formula.
- `Dynamics.leraySchauderIndex_eq_linear_of_hasFDerivAt`,
  `Dynamics.leraySchauderIndex_eq_sign_det_of_hasFDerivAt`: Fréchet linearization invariance and
  combined projection index formula.

K. Deimling, *Nonlinear Functional Analysis*, Springer, 1985, Theorem 8.9;
E. Zeidler, *Nonlinear Functional Analysis and its Applications I*, Springer, 1986,
Proposition 14.5:

-
  -
    `Dynamics.finiteDimFixedPointIndex_linear_ball`,
    `Dynamics.finiteDimFixedPointIndex_linear_of_mem`.
  -
    `Dynamics.injective_sub_iff_forall_eq_zero`,
    `Dynamics.exists_pos_norm_le_norm_sub_of_isCompact`,
    `Dynamics.isCompact_closure_fderiv_image_of_isCompact`.
  -
    `Dynamics.leraySchauderIndex_linear_of_projection`.
  -
    `Dynamics.leraySchauderIndex_eq_linear_of_hasFDerivAt`,
    `Dynamics.leraySchauderIndex_eq_sign_det_of_hasFDerivAt`.
  -
    `Dynamics.leraySchauderIndex_real_quad_negHalf`,
    `Dynamics.leraySchauderIndex_real_quad_two`,
    `Dynamics.leraySchauderIndex_prod_split_projection`,
    `Dynamics.not_injective_sub_id_real`.

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology Metric

section FiniteDimLinearIndex

private lemma inj_of_det_id_sub_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] V} (hdet : LinearMap.det (LinearMap.id - L) ≠ 0) :
    ∀ x : V, L x = x → x = 0 := by
  have hu : IsUnit (LinearMap.id - L) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  intro x hx
  have hker0 : (LinearMap.id (R := ℝ) (M := V) - L) x = 0 := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, hx, sub_self]
  exact (LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hu))
    (hker0.trans (map_zero _).symm)

/-- On any finite-dimensional real normed space `V`, a linear endomorphism `L : V →ₗ[ℝ] V` with
`LinearMap.det (LinearMap.id - L) ≠ 0` has `finiteDimFixedPointIndex L (Metric.ball 0 r)` equal
to `(SignType.sign (LinearMap.det (LinearMap.id - L)) : ℤ)` for every `0 < r`. -/
theorem finiteDimFixedPointIndex_linear_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] V} (hdet : LinearMap.det (LinearMap.id - L) ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    finiteDimFixedPointIndex L (Metric.ball 0 r) =
      (SignType.sign (LinearMap.det (LinearMap.id - L)) : ℤ) := by
  let d : ℕ := Module.finrank ℝ V
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin d) := finiteDimEuclideanEquiv V
  let M₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    e.toLinearMap ∘ₗ L ∘ₗ e.symm.toLinearMap
  have hconj : LinearMap.id - M₀ =
      (e.toLinearEquiv : V →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∘ₗ (LinearMap.id - L) ∘ₗ
        (e.toLinearEquiv.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] V) := by
    ext x i
    simp [M₀]
  have hdetM : LinearMap.det (LinearMap.id - M₀) = LinearMap.det (LinearMap.id - L) := by
    rw [hconj]
    exact LinearMap.det_conj (LinearMap.id - L) e.toLinearEquiv
  have hdetM_ne : LinearMap.det (LinearMap.id - M₀) ≠ 0 := hdetM.symm ▸ hdet
  have hinjL : ∀ x : V, L x = x → x = 0 := inj_of_det_id_sub_ne_zero hdet
  have hinjM : ∀ y : EuclideanSpace ℝ (Fin d), M₀ y = y → y = 0 :=
    inj_of_det_id_sub_ne_zero hdetM_ne
  have hcontL : Continuous L := L.continuous_of_finiteDimensional
  have hcontM : Continuous M₀ := M₀.continuous_of_finiteDimensional
  have hlocL : iterateFixedLocus 1 L (Metric.ball (0 : V) r) = {0} := by
    ext x
    simp only [mem_iterateFixedLocus, iterate_one, mem_singleton_iff]
    exact ⟨fun hx ↦ hinjL x hx.1,
      by rintro rfl; exact ⟨map_zero L, subset_closure (Metric.mem_ball_self hr)⟩⟩
  have hadmL : IsIterateAdmissiblePair 1 L (Metric.ball (0 : V) r) :=
    ⟨Metric.isOpen_ball, by simpa using hcontL.continuousOn,
      hlocL ▸ singleton_subset_iff.mpr (Metric.mem_ball_self hr), hlocL ▸ isCompact_singleton⟩
  have hWopen : IsOpen (e.symm ⁻¹' Metric.ball (0 : V) r) :=
    Metric.isOpen_ball.preimage e.symm.continuous
  have h0W : (0 : EuclideanSpace ℝ (Fin d)) ∈ e.symm ⁻¹' Metric.ball (0 : V) r := by
    simpa using (Metric.mem_ball_self hr : (0 : V) ∈ Metric.ball 0 r)
  have hlocM : iterateFixedLocus 1 M₀ (e.symm ⁻¹' Metric.ball (0 : V) r) = {0} := by
    ext y
    simp only [mem_iterateFixedLocus, iterate_one, mem_singleton_iff]
    exact ⟨fun hy ↦ hinjM y hy.1, by rintro rfl; exact ⟨map_zero M₀, subset_closure h0W⟩⟩
  have hadmM : IsIterateAdmissiblePair 1 M₀ (e.symm ⁻¹' Metric.ball (0 : V) r) :=
    ⟨hWopen, by simpa using hcontM.continuousOn,
      hlocM ▸ singleton_subset_iff.mpr h0W, hlocM ▸ isCompact_singleton⟩
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp hWopen 0 h0W
  have hexc : euclideanFixedPointIndex d M₀ (e.symm ⁻¹' Metric.ball (0 : V) r) =
      euclideanFixedPointIndex d M₀ (Metric.ball 0 r') :=
    (isFixedPointIndex_euclideanFixedPointIndex d).excision hadmM Metric.isOpen_ball hr'_sub
      (hlocM ▸ singleton_subset_iff.mpr (Metric.mem_ball_self hr'_pos))
  let idSubM : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.id (R := ℝ) - M₀
  have hdeg : brouwerDegree idSubM (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r') 0 =
      euclideanFixedPointIndex d M₀ (Metric.ball 0 r') := by
    rw [brouwerDegree_euclideanSpace_eq, brouwerTopologicalDegree_euclideanSpace_apply]
    refine euclideanFixedPointIndex_congr_eqOn fun y _ ↦ ?_
    simp [displacementMap_apply, idSubM]
  rw [finiteDimFixedPointIndex_eq_of_cle e hadmL,
    show (⇑e ∘ ⇑L ∘ ⇑e.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = M₀ from rfl,
    hexc, ← hdeg, PaperLib.Dynamics.brouwerDegree_linearMap_ball hdetM_ne hr'_pos, hdetM]

/-- On any finite-dimensional real normed space `V`, if `L : V →ₗ[ℝ] V` satisfies
`LinearMap.det (LinearMap.id - L) ≠ 0`, then for any open set `U ⊆ V` with `0 ∈ U`, `(L, U)` is
compact-admissible and `finiteDimFixedPointIndex L U =
(SignType.sign (LinearMap.det (LinearMap.id - L)) : ℤ)`. -/
theorem finiteDimFixedPointIndex_linear_of_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] V} (hdet : LinearMap.det (LinearMap.id - L) ≠ 0)
    {U : Set V} (hU : IsOpen U) (h0 : (0 : V) ∈ U) :
    IsIterateAdmissiblePair 1 L U ∧
      finiteDimFixedPointIndex L U =
        (SignType.sign (LinearMap.det (LinearMap.id - L)) : ℤ) := by
  have hinj : ∀ x : V, L x = x → x = 0 := inj_of_det_id_sub_ne_zero hdet
  have hcont : Continuous L := L.continuous_of_finiteDimensional
  have hloc : iterateFixedLocus 1 L U = {0} := by
    ext x
    simp only [mem_iterateFixedLocus, iterate_one, mem_singleton_iff]
    exact ⟨fun hx ↦ hinj x hx.1, by rintro rfl; exact ⟨map_zero L, subset_closure h0⟩⟩
  have hadm : IsIterateAdmissiblePair 1 L U :=
    ⟨hU, by simpa using hcont.continuousOn, hloc ▸ singleton_subset_iff.mpr h0,
      hloc ▸ isCompact_singleton⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hexc :=
    (isFixedPointIndex_finiteDimFixedPointIndex V).excision hadm Metric.isOpen_ball hr_sub
      (hloc ▸ singleton_subset_iff.mpr (Metric.mem_ball_self hr_pos))
  exact ⟨hadm, hexc.trans (finiteDimFixedPointIndex_linear_ball hdet hr_pos)⟩

end FiniteDimLinearIndex

section CompactLinearOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a continuous linear map `K : E →L[ℝ] E`, injectivity of `v ↦ v - K v` is equivalent to
triviality of `{v | K v = v}`. -/
@[simp]
theorem injective_sub_iff_forall_eq_zero (K : E →L[ℝ] E) :
    Function.Injective (fun v : E ↦ v - K v) ↔ ∀ v : E, K v = v → v = 0 := by
  constructor
  · intro hinj v hv
    exact hinj (by simp [hv])
  · intro hzero v₁ v₂ hEq
    have hdiff : K (v₁ - v₂) = v₁ - v₂ := by
      have h0 : (v₁ - v₂) - K (v₁ - v₂) = 0 := by
        rw [map_sub]
        calc
          v₁ - v₂ - (K v₁ - K v₂) = (v₁ - K v₁) - (v₂ - K v₂) := by abel
          _ = 0 := sub_eq_zero.mpr hEq
      exact (sub_eq_zero.mp h0).symm
    exact sub_eq_zero.mp (hzero (v₁ - v₂) hdiff)

/-- If `K : E →L[ℝ] E` maps `Metric.closedBall 0 1` into a precompact set and `v ↦ v - K v` is
injective, then `I - K` is bounded below: `∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖v - K v‖`. -/
theorem exists_pos_norm_le_norm_sub_of_isCompact {K : E →L[ℝ] E}
    (hK_comp : IsCompact (closure (K '' Metric.closedBall 0 1)))
    (hinj : Function.Injective (fun v : E ↦ v - K v)) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ≤ ‖v - K v‖ := by
  have hzero := (injective_sub_iff_forall_eq_zero K).mp hinj
  by_contra hno
  push Not at hno
  choose v hv using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  have hv_ne (n : ℕ) : v n ≠ 0 := fun hv0 ↦ by
    have h := hv n
    rw [hv0, norm_zero, mul_zero, map_zero, sub_zero, norm_zero] at h
    exact lt_irrefl _ h
  let w : ℕ → E := fun n ↦ ‖v n‖⁻¹ • v n
  have hw_norm (n : ℕ) : ‖w n‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne n))]
  have hw_sub (n : ℕ) : ‖w n - K (w n)‖ < 1 / ((n : ℝ) + 1) := by
    have hpos : 0 < ‖v n‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hv_ne n))
    calc
      ‖w n - K (w n)‖ = ‖v n‖⁻¹ * ‖v n - K (v n)‖ := by
        rw [show w n - K (w n) = ‖v n‖⁻¹ • (v n - K (v n)) by
          simp [w, map_smul, smul_sub], norm_smul, Real.norm_of_nonneg hpos.le]
      _ < ‖v n‖⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖v n‖) := mul_lt_mul_of_pos_left (hv n) hpos
      _ = 1 / ((n : ℝ) + 1) := by
        rw [← mul_assoc, mul_comm (‖v n‖⁻¹), mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne n)), mul_one]
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ :=
    hK_comp.tendsto_subseq (x := fun n ↦ K (w n)) fun n ↦
      subset_closure ⟨w n, mem_closedBall_zero_iff.mpr (hw_norm n).le, rfl⟩
  have hdiff_lim : Tendsto (fun k ↦ w (φ k) - K (w (φ k))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hw_sub (φ k)).le)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  have hφ_lim' : Tendsto (fun k ↦ K (w (φ k))) atTop (𝓝 y) := hφ_lim
  have hw_lim : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 y) := by
    simpa only [zero_add, sub_add_cancel] using hdiff_lim.add hφ_lim'
  have hy_norm : ‖y‖ = 1 :=
    tendsto_nhds_unique ((continuous_norm.tendsto y).comp hw_lim)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hw_norm (φ k)).symm))
  have hKy_lim : Tendsto (fun k ↦ K (w (φ k))) atTop (𝓝 (K y)) :=
    (K.continuous.tendsto y).comp hw_lim
  have hKy : K y = y := tendsto_nhds_unique hKy_lim hφ_lim'
  have hy0 := hzero y hKy
  rw [hy0, norm_zero] at hy_norm
  norm_num at hy_norm

/-- On a real Banach space `E`, if `T : E → E` maps `Metric.ball x₀ r₀` (`0 < r₀`) into a
precompact set and has Fréchet derivative `K : E →L[ℝ] E` at `x₀`, then `K` maps
`Metric.closedBall 0 1` into a precompact set. -/
theorem isCompact_closure_fderiv_image_of_isCompact [CompleteSpace E] {T : E → E}
    {K : E →L[ℝ] E} {x₀ : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hT_comp : IsCompact (closure (T '' Metric.ball x₀ r₀))) (hd : HasFDerivAt T K x₀) :
    IsCompact (closure (K '' Metric.closedBall 0 1)) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨totallyBounded_closure.mpr ?_,
    isClosed_closure.isComplete⟩
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  rcases Metric.eventually_nhds_iff.mp (hd.isLittleO.bound (show (0 : ℝ) < ε / 4 by positivity))
    with ⟨δ₁, hδ₁_pos, hδ₁⟩
  let δ : ℝ := min (δ₁ / 2) (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hr₀)
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hδ_lt_r₀ : δ < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (hT_comp.totallyBounded.subset subset_closure)
      (δ * (ε / 4)) (by positivity)
  refine ⟨(fun y : E ↦ δ⁻¹ • (y - T x₀)) '' t, ht_fin.image _, fun z hz ↦ ?_⟩
  rcases hz with ⟨v, hv, rfl⟩
  have hv_norm : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  let h : E := δ • v
  have hh_norm : ‖h‖ ≤ δ := by
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
    exact mul_le_of_le_one_right hδ_pos.le hv_norm
  have hxh_mem : x₀ + h ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hh_norm.trans_lt hδ_lt_r₀
  obtain ⟨y, hy_mem, hy_ball⟩ := mem_iUnion₂.mp (ht_cov ⟨x₀ + h, hxh_mem, rfl⟩)
  refine mem_iUnion₂.mpr ⟨δ⁻¹ • (y - T x₀), ⟨y, hy_mem, rfl⟩, Metric.mem_ball.mpr ?_⟩
  have hh_diff : ‖T (x₀ + h) - T x₀ - K h‖ ≤ (ε / 4) * ‖h‖ := by
    have hdist : dist (x₀ + h) x₀ < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hh_norm.trans_lt hδ_lt_δ₁
    simpa [add_sub_cancel_left] using hδ₁ hdist
  have hsplit : K v - δ⁻¹ • (y - T x₀) =
      δ⁻¹ • (T (x₀ + h) - y) - δ⁻¹ • (T (x₀ + h) - T x₀ - K h) := by
    have hKv : K v = δ⁻¹ • K h := by
      rw [show h = δ • v from rfl, map_smul, inv_smul_smul₀ hδ_pos.ne']
    rw [hKv, ← smul_sub, ← smul_sub]
    congr 1
    abel
  rw [dist_eq_norm, hsplit]
  have h1 : ‖δ⁻¹ • (T (x₀ + h) - y)‖ < ε / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le), ← dist_eq_norm]
    calc
      δ⁻¹ * dist (T (x₀ + h)) y < δ⁻¹ * (δ * (ε / 4)) :=
        mul_lt_mul_of_pos_left (Metric.mem_ball.mp hy_ball) (inv_pos.mpr hδ_pos)
      _ = ε / 4 := inv_mul_cancel_left₀ hδ_pos.ne' (ε / 4)
  have h2 : ‖δ⁻¹ • (T (x₀ + h) - T x₀ - K h)‖ ≤ ε / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    calc
      δ⁻¹ * ‖T (x₀ + h) - T x₀ - K h‖ ≤ δ⁻¹ * ((ε / 4) * ‖h‖) :=
        mul_le_mul_of_nonneg_left hh_diff (inv_nonneg.mpr hδ_pos.le)
      _ ≤ δ⁻¹ * ((ε / 4) * δ) := by gcongr
      _ = δ⁻¹ * (δ * (ε / 4)) := by ring
      _ = ε / 4 := inv_mul_cancel_left₀ hδ_pos.ne' (ε / 4)
  exact (norm_sub_le _ _).trans_lt (by linarith)

private lemma isCompact_closure_linear_image_ball (K : E →L[ℝ] E)
    (hK_comp : IsCompact (closure (K '' Metric.closedBall 0 1))) {r : ℝ} (hr : 0 < r) :
    IsCompact (closure (K '' Metric.ball 0 r)) := by
  let S : Set E := (fun y : E ↦ r • y) '' closure (K '' Metric.closedBall 0 1)
  have hS_comp : IsCompact S := hK_comp.image (continuous_const_smul r)
  refine hS_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS_comp.isClosed)
  rintro _ ⟨x, hx, rfl⟩
  have hmem : r⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr, mul_one]
    exact (mem_ball_zero_iff.mp hx).le
  refine ⟨K (r⁻¹ • x), subset_closure ⟨r⁻¹ • x, hmem, rfl⟩, ?_⟩
  dsimp only
  rw [map_smul, smul_inv_smul₀ hr.ne']

/-- Finite-rank commuting projection determinant-sign formula for `leraySchauderIndex K (ball 0 r)`:
if `K : E →L[ℝ] E` is compact on `closedBall 0 1`, `I - K` is injective, and `P : E →L[ℝ] E`
projects idempotently onto finite-dimensional `V₀`, commutes with `K`, and satisfies
`‖K.comp (id - P)‖ < 1`, then `(K, Metric.ball 0 r)` is compact-admissible and its Leray–Schauder
index equals `SignType.sign (LinearMap.det (LinearMap.id - K|_{V₀}))` for every `0 < r`. -/
theorem leraySchauderIndex_linear_of_projection {K : E →L[ℝ] E}
    (hK_comp : IsCompact (closure (K '' Metric.closedBall 0 1)))
    (hinj : Function.Injective (fun v : E ↦ v - K v)) {V₀ : Submodule ℝ E}
    [FiniteDimensional ℝ V₀] (P : E →L[ℝ] E) (hP_mem : ∀ x : E, P x ∈ V₀)
    (hP_fix : ∀ x ∈ V₀, P x = x) (hcomm : K.comp P = P.comp K)
    (hrem : ‖K.comp (ContinuousLinearMap.id ℝ E - P)‖ < 1) {r : ℝ} (hr : 0 < r) :
    IsCompactAdmissibleOn K (Metric.ball 0 r) ∧
      leraySchauderIndex K (Metric.ball 0 r) =
        (SignType.sign (LinearMap.det (LinearMap.id -
          (K : E →ₗ[ℝ] E).restrict (p := V₀) (q := V₀) fun x hx ↦ by
            simpa [hP_fix x hx, ContinuousLinearMap.comp_apply] using
              show K (P x) ∈ V₀ from by
                have hc : K (P x) = P (K x) := DFunLike.congr_fun hcomm x
                rw [hc]
                exact hP_mem (K x))) : ℤ) := by
  have hzero := (injective_sub_iff_forall_eq_zero K).mp hinj
  have hinv : ∀ x ∈ V₀, K x ∈ V₀ := fun x hx ↦ by
    rw [← hP_fix x hx, show K (P x) = P (K x) from DFunLike.congr_fun hcomm x]
    exact hP_mem (K x)
  let K₀ : V₀ →ₗ[ℝ] V₀ := (K : E →ₗ[ℝ] E).restrict hinv
  have hlocK : {x ∈ Metric.ball (0 : E) r | K x = x} = {0} := by
    ext x
    exact ⟨fun hx ↦ hzero x hx.2, by rintro rfl; exact ⟨Metric.mem_ball_self hr, map_zero K⟩⟩
  have hK_img_comp := isCompact_closure_linear_image_ball K hK_comp hr
  have hK_adm : IsCompactAdmissibleOn K (Metric.ball 0 r) :=
    ⟨Metric.isOpen_ball, K.continuous.continuousOn, hK_img_comp, hlocK ▸ isCompact_singleton⟩
  let H : ℝ → E → E := fun t x ↦ (1 - t) • K x + t • P (K x)
  let Φ : ℝ × closure (K '' Metric.ball (0 : E) r) → E :=
    fun q ↦ (1 - q.1) • q.2.val + q.1 • P q.2.val
  have hΦ_cont : Continuous Φ :=
    ((continuous_const.sub continuous_fst).smul (continuous_subtypeVal.comp continuous_snd)).add
      (continuous_fst.smul (P.continuous.comp (continuous_subtypeVal.comp continuous_snd)))
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompactSpace (closure (K '' Metric.ball (0 : E) r)) :=
    isCompact_iff_compactSpace.mp hK_img_comp
  let C_H : Set E := (fun q : Icc (0 : ℝ) 1 × closure (K '' Metric.ball (0 : E) r) ↦
    Φ (q.1.val, q.2)) '' Set.univ
  have hCH_comp : IsCompact C_H :=
    isCompact_univ.image (hΦ_cont.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      continuous_snd))
  have hH_img : (fun p : ℝ × E ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ Metric.ball 0 r) ⊆ C_H := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact ⟨(⟨t, ht⟩, ⟨K x, subset_closure ⟨x, hx, rfl⟩⟩), trivial, rfl⟩
  have hH_fix (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hfix : H t x = x) : x = 0 := by
    have hPK : P (H t x) = K (P x) := by
      have hPP : P (P (K x)) = P (K x) := hP_fix _ (hP_mem (K x))
      have hcommx : P (K x) = K (P x) := (DFunLike.congr_fun hcomm x).symm
      rw [show H t x = (1 - t) • K x + t • P (K x) from rfl, map_add, map_smul, map_smul, hPP,
        hcommx, ← add_smul, sub_add_cancel, one_smul]
    have hPx0 : P x = 0 := hzero (P x) (hPK.symm.trans (congrArg P hfix))
    have hPx_fix : K (P x) = 0 := by rw [hPx0, map_zero]
    have hPKx0 : P (K x) = 0 := by
      change (P.comp K) x = 0
      rw [← hcomm]
      exact hPx_fix
    have hKx_eq : K ((ContinuousLinearMap.id ℝ E - P) x) = K x := by
      rw [sub_apply, ContinuousLinearMap.id_apply, map_sub, hPx_fix, sub_zero]
    have hx_eq : x = (1 - t) • (K.comp (ContinuousLinearMap.id ℝ E - P) x) := by
      calc
        x = H t x := hfix.symm
        _ = (1 - t) • K x := by simp [H, hPKx0]
        _ = (1 - t) • (K.comp (ContinuousLinearMap.id ℝ E - P) x) := by
          rw [ContinuousLinearMap.comp_apply, hKx_eq]
    by_contra hx0
    have hnorm : ‖x‖ ≤ ‖K.comp (ContinuousLinearMap.id ℝ E - P)‖ * ‖x‖ := by
      have h01 : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      calc
        ‖x‖ = |1 - t| * ‖K.comp (ContinuousLinearMap.id ℝ E - P) x‖ := by
          conv_lhs => rw [hx_eq]
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * (‖K.comp (ContinuousLinearMap.id ℝ E - P)‖ * ‖x‖) :=
          mul_le_mul h01 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
        _ = ‖K.comp (ContinuousLinearMap.id ℝ E - P)‖ * ‖x‖ := one_mul _
    have hlt : ‖K.comp (ContinuousLinearMap.id ℝ E - P)‖ * ‖x‖ < ‖x‖ :=
      mul_lt_of_lt_one_left (norm_pos_iff.mpr hx0) hrem
    linarith
  have hH_loc : {x ∈ Metric.ball (0 : E) r | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} = {0} := by
    ext x
    exact ⟨fun ⟨_, t, ht, hfix⟩ ↦ hH_fix t ht x hfix, by
      rintro rfl
      exact ⟨Metric.mem_ball_self hr, 0, left_mem_Icc.mpr zero_le_one, by simp [H]⟩⟩
  have hH_cont : ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Metric.ball 0 r) :=
    ((continuous_const.sub continuous_fst).smul (K.continuous.comp continuous_snd)).add
      (continuous_fst.smul (P.continuous.comp (K.continuous.comp continuous_snd))) |>.continuousOn
  have hH_adm : IsCompactAdmissibleHomotopyOn H (Metric.ball 0 r) :=
    ⟨Metric.isOpen_ball, hH_cont, hCH_comp.of_isClosed_subset isClosed_closure
      (closure_minimal hH_img hCH_comp.isClosed), hH_loc ▸ isCompact_singleton⟩
  have hhom : leraySchauderIndex K (Metric.ball 0 r) =
      leraySchauderIndex (P.comp K) (Metric.ball 0 r) := by
    have h0 : H 0 = K := by ext x; simp [H]
    have h1 : H 1 = P.comp K := by ext x; simp [H]
    simpa [h0, h1] using leraySchauderIndex_homotopy hH_adm
  have hPK_eq : ∀ x : E, P (K x) ∈ V₀ := fun x ↦ hP_mem (K x)
  have hPK_adm : IsCompactAdmissibleOn (P.comp K) (Metric.ball 0 r) :=
    (show H 1 = P.comp K by ext x; simp [H]) ▸ hH_adm.at_mem (right_mem_Icc.mpr zero_le_one)
  have hA : IsLeraySchauderApprox (P.comp K) (Metric.ball 0 r) (Metric.ball 0 (r / 2)) V₀
      (P.comp K) := by
    refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, fun x ⟨_, hfix⟩ ↦ ?_,
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (half_lt_self hr)),
      inferInstance, (P.comp K).continuous.continuousOn, fun x _ ↦ hPK_eq x, fun x hx ↦ ?_⟩
    · have hx0 : x = 0 := hH_fix 1 (right_mem_Icc.mpr zero_le_one) x (by simpa [H] using hfix)
      exact hx0 ▸ Metric.mem_ball_self (half_pos hr)
    · rw [sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
      intro hfix
      have hx0 : x = 0 :=
        hH_fix 1 (right_mem_Icc.mpr zero_le_one) x (by simpa [H] using hfix.symm)
      have hx_not := hx.2
      rw [Metric.isOpen_ball.interior_eq] at hx_not
      exact hx_not (hx0 ▸ Metric.mem_ball_self (half_pos hr))
  have hres_eq : restrictToSubmodule V₀ (P.comp K) = K₀ := by
    ext x : 1
    apply Subtype.ext
    rw [restrictToSubmodule_coe (g := P.comp K) (hPK_eq x.val)]
    calc
      (P.comp K) x.val = P (K x.val) := rfl
      _ = K (P x.val) := (DFunLike.congr_fun hcomm x.val).symm
      _ = K x.val := by rw [hP_fix x.val x.property]
      _ = (K₀ x : E) := rfl
  have hdet_ne : LinearMap.det (LinearMap.id - K₀) ≠ 0 := by
    intro h0
    have hnot : ¬ IsUnit (LinearMap.id - K₀) := fun hu ↦
      (LinearMap.isUnit_iff_isUnit_det _).mp hu |>.ne_zero h0
    rw [LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨x, hker, hx0⟩
    have hx_eq : K x.val = x.val := by
      have hsub : ((LinearMap.id (R := ℝ) (M := V₀) - K₀) x : E) = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hker)
      exact (sub_eq_zero.mp hsub).symm
    exact hx0 (Subtype.ext (hzero x.val hx_eq))
  have hball_pre : (Subtype.val : V₀ → E) ⁻¹' Metric.ball (0 : E) (r / 2) =
      Metric.ball (0 : V₀) (r / 2) := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  refine ⟨hK_adm, hhom.trans ((leraySchauderIndex_eq_of_approx hPK_adm hA).trans ?_)⟩
  rw [hres_eq, hball_pre]
  exact finiteDimFixedPointIndex_linear_ball hdet_ne (half_pos hr)

end CompactLinearOperators

section FrechetLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifted-center compact-admissibility and Leray–Schauder Fréchet linearization: if `T : E → E`
is locally compact and continuous on `Metric.ball x₀ r₀`, `T x₀ = x₀`, `HasFDerivAt T K x₀` with
`K` compact on `Metric.closedBall 0 1`, and `v ↦ v - K v` is injective, then for sufficiently small
`r > 0`, `{x ∈ Metric.closedBall x₀ r | T x = x} = {x₀}`, `(T, Metric.ball x₀ r)` is
compact-admissible, and `leraySchauderIndex T (Metric.ball x₀ r) =
leraySchauderIndex K (Metric.ball 0 r)`. -/
theorem leraySchauderIndex_eq_linear_of_hasFDerivAt {T : E → E} {K : E →L[ℝ] E} {x₀ : E}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hT_cont : ContinuousOn T (Metric.ball x₀ r₀))
    (hT_comp : IsCompact (closure (T '' Metric.ball x₀ r₀))) (hfix : T x₀ = x₀)
    (hd : HasFDerivAt T K x₀) (hK_comp : IsCompact (closure (K '' Metric.closedBall 0 1)))
    (hinj : Function.Injective (fun v : E ↦ v - K v)) :
    ∃ r₁ > 0, r₁ ≤ r₀ ∧ ∀ r ∈ Set.Ioo 0 r₁,
      Metric.ball x₀ r ⊆ Metric.ball x₀ r₀ ∧
      (∀ x ∈ Metric.closedBall x₀ r, T x = x → x = x₀) ∧
      IsCompactAdmissibleOn T (Metric.ball x₀ r) ∧
      leraySchauderIndex T (Metric.ball x₀ r) = leraySchauderIndex K (Metric.ball 0 r) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_norm_le_norm_sub_of_isCompact hK_comp hinj
  rcases Metric.eventually_nhds_iff.mp (hd.isLittleO.bound (half_pos hc_pos)) with
    ⟨δ, hδ_pos, hδ⟩
  refine ⟨min (δ / 2) r₀, lt_min (half_pos hδ_pos) hr₀, min_le_right _ _, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hr_lt_r₀ : r < r₀ := hr.2.trans_le (min_le_right _ _)
  have hr_lt_δ : r < δ := hr.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
  have hsub_r₀ : Metric.ball x₀ r ⊆ Metric.ball x₀ r₀ := Metric.ball_subset_ball hr_lt_r₀.le
  let g₀ : E → E := fun y ↦ T (x₀ + y) - x₀
  have hT_sub_K (y : E) (hy : ‖y‖ ≤ r) : ‖g₀ y - K y‖ ≤ (c / 2) * ‖y‖ := by
    have h_lt : dist (x₀ + y) x₀ < δ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hy.trans_lt hr_lt_δ
    simpa [g₀, hfix, add_sub_cancel_left] using hδ h_lt
  let H : ℝ → E → E := fun t y ↦ (1 - t) • g₀ y + t • K y
  have hH_fix (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : E) (hy : ‖y‖ ≤ r) (hHy : H t y = y) :
      y = 0 := by
    have hnorm : c * ‖y‖ ≤ ‖y - K y‖ := hc y
    have hdiff : y - K y = (1 - t) • (g₀ y - K y) := by
      have h0 : H t y - K y = (1 - t) • (g₀ y - K y) := by
        dsimp [H]
        rw [smul_sub, sub_smul, one_smul]
        module
      rwa [hHy] at h0
    have hle : ‖y - K y‖ ≤ (c / 2) * ‖y‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      calc
        (1 - t) * ‖g₀ y - K y‖ ≤ 1 * ((c / 2) * ‖y‖) :=
          mul_le_mul (by linarith [ht.1]) (hT_sub_K y hy) (norm_nonneg _) zero_le_one
        _ = (c / 2) * ‖y‖ := one_mul _
    have hc_y : c * ‖y‖ ≤ (c / 2) * ‖y‖ := hnorm.trans hle
    have hy_norm0 : ‖y‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.mp hy_norm0
  have hfix_ball : ∀ x ∈ Metric.closedBall x₀ r, T x = x → x = x₀ := fun x hx hTx ↦ by
    have h0 : x - x₀ = 0 := hH_fix 0 (left_mem_Icc.mpr zero_le_one) (x - x₀)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
      (by simp [H, g₀, hTx])
    exact sub_eq_zero.mp h0
  have hT_loc : {x ∈ Metric.ball x₀ r | T x = x} = {x₀} := by
    ext x
    exact ⟨fun ⟨hx, hTx⟩ ↦ hfix_ball x (Metric.ball_subset_closedBall hx) hTx, by
      rintro rfl; exact ⟨Metric.mem_ball_self hr_pos, hfix⟩⟩
  have hT_img_comp : IsCompact (closure (T '' Metric.ball x₀ r)) :=
    hT_comp.of_isClosed_subset isClosed_closure (closure_mono (image_mono hsub_r₀))
  have hT_adm : IsCompactAdmissibleOn T (Metric.ball x₀ r) :=
    ⟨Metric.isOpen_ball, hT_cont.mono hsub_r₀, hT_img_comp, hT_loc ▸ isCompact_singleton⟩
  let f : E → E := fun y ↦ T (x₀ + y)
  let g : E → E := fun z ↦ z - x₀
  have hf_cont : ContinuousOn f (Metric.ball 0 r) :=
    hT_cont.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦ by
      have hx : x₀ + y ∈ Metric.ball x₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact hsub_r₀ hx
  have hg_cont : ContinuousOn g (Metric.ball x₀ r) :=
    (continuous_id.sub continuous_const).continuousOn
  have hg₀_cont : ContinuousOn g₀ (Metric.ball 0 r) := hf_cont.sub continuousOn_const
  let K_g : Set E := (fun z ↦ z - x₀) '' closure (T '' Metric.ball x₀ r)
  have hKg_comp : IsCompact K_g := hT_img_comp.image (continuous_id.sub continuous_const)
  have hg₀_img : g₀ '' Metric.ball 0 r ⊆ K_g := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨T (x₀ + y), subset_closure ⟨x₀ + y, by
      simpa [Metric.mem_ball, dist_eq_norm] using hy, rfl⟩, rfl⟩
  have hg₀_comp : IsCompact (closure (g₀ '' Metric.ball 0 r)) :=
    hKg_comp.of_isClosed_subset isClosed_closure (closure_minimal hg₀_img hKg_comp.isClosed)
  have hg₀_loc : {y ∈ Metric.ball (0 : E) r | g₀ y = y} = {0} := by
    ext y
    exact ⟨fun ⟨hy, hy_fix⟩ ↦ hH_fix 0 (left_mem_Icc.mpr zero_le_one) y
      (mem_ball_zero_iff.mp hy).le (by simpa [H] using hy_fix), by
      rintro rfl
      refine ⟨Metric.mem_ball_self hr_pos, ?_⟩
      dsimp [g₀]
      rw [add_zero, hfix, sub_self]⟩
  have hg₀_adm : IsCompactAdmissibleOn g₀ (Metric.ball 0 r) :=
    ⟨Metric.isOpen_ball, hg₀_cont, hg₀_comp, hg₀_loc ▸ isCompact_singleton⟩
  let V₁ : Set E := Metric.ball 0 r ∩ f ⁻¹' Metric.ball x₀ r
  have hV₁_open : IsOpen V₁ := hf_cont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have h0_V₁ : (0 : E) ∈ V₁ := ⟨Metric.mem_ball_self hr_pos, by
    change T (x₀ + 0) ∈ Metric.ball x₀ r
    rw [add_zero, hfix]
    exact Metric.mem_ball_self hr_pos⟩
  have hgf_eq : g ∘ f = g₀ := rfl
  have hfg_eq : f ∘ g = T := by
    ext z
    simp [f, g]
  have hU₂_eq : Metric.ball x₀ r ∩ g ⁻¹' Metric.ball 0 r = Metric.ball x₀ r := by
    ext z
    simp [g, Metric.mem_ball, dist_eq_norm]
  have hV₁_exc : leraySchauderIndex g₀ (Metric.ball 0 r) = leraySchauderIndex g₀ V₁ := by
    refine leraySchauderIndex_excision hg₀_adm hV₁_open inter_subset_left fun y hy ↦ ?_
    have hy0 : y = 0 := by
      have hy' : y ∈ {y ∈ Metric.ball (0 : E) r | g₀ y = y} := hy
      rwa [hg₀_loc, mem_singleton_iff] at hy'
    exact hy0 ▸ h0_V₁
  have hgf_adm : IsCompactAdmissibleOn (g ∘ f) V₁ := by
    rw [hgf_eq]
    exact hg₀_adm.excision hV₁_open inter_subset_left fun y hy ↦ by
      have hy' : y ∈ {y ∈ Metric.ball (0 : E) r | g₀ y = y} := hy
      rw [hg₀_loc, mem_singleton_iff] at hy'
      exact hy' ▸ h0_V₁
  have hfg_adm : IsCompactAdmissibleOn (f ∘ g) (Metric.ball x₀ r ∩ g ⁻¹' Metric.ball 0 r) := by
    rw [hU₂_eq, hfg_eq]
    exact hT_adm
  have hf_img_comp : IsCompact (closure (f '' V₁)) :=
    hT_img_comp.of_isClosed_subset isClosed_closure <| closure_minimal
      (fun z ⟨y, hy, hyEq⟩ ↦ subset_closure ⟨x₀ + y, by
        simpa [Metric.mem_ball, dist_eq_norm] using hy.1, hyEq⟩) isClosed_closure
  have hshift :
      leraySchauderIndex T (Metric.ball x₀ r) = leraySchauderIndex g₀ (Metric.ball 0 r) := by
    have hcomp := leraySchauderIndex_comp_eq Metric.isOpen_ball Metric.isOpen_ball hf_cont hg_cont
      hgf_adm hfg_adm hf_img_comp
    rw [hU₂_eq, hfg_eq, hgf_eq] at hcomp
    exact hcomp.symm.trans hV₁_exc.symm
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompactSpace (closure (g₀ '' Metric.ball 0 r)) :=
    isCompact_iff_compactSpace.mp hg₀_comp
  let _ : CompactSpace (closure (K '' Metric.ball 0 r)) :=
    isCompact_iff_compactSpace.mp (isCompact_closure_linear_image_ball K hK_comp hr_pos)
  let Φ_H : Icc (0 : ℝ) 1 × closure (g₀ '' Metric.ball 0 r) × closure (K '' Metric.ball 0 r) → E :=
    fun q ↦ (1 - q.1.val) • q.2.1.val + q.1.val • q.2.2.val
  have hΦH_cont : Continuous Φ_H :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))).add
      ((continuous_subtypeVal.comp continuous_fst).smul
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
  let C_H : Set E := Φ_H '' Set.univ
  have hCH_comp : IsCompact C_H := isCompact_univ.image hΦH_cont
  have hH_img : (fun p : ℝ × E ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ Metric.ball 0 r) ⊆ C_H := by
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact ⟨(⟨t, ht⟩, ⟨g₀ y, subset_closure ⟨y, hy, rfl⟩⟩,
      ⟨K y, subset_closure ⟨y, hy, rfl⟩⟩), trivial, rfl⟩
  have hH_loc : {y ∈ Metric.ball (0 : E) r | ∃ t ∈ Icc (0 : ℝ) 1, H t y = y} = {0} := by
    ext y
    refine ⟨fun ⟨hy, t, ht, hHy⟩ ↦ hH_fix t ht y (mem_ball_zero_iff.mp hy).le hHy, by
      rintro rfl
      refine ⟨Metric.mem_ball_self hr_pos, 0, left_mem_Icc.mpr zero_le_one, ?_⟩
      dsimp [H, g₀]
      rw [add_zero, hfix, sub_self, map_zero, smul_zero, zero_smul, add_zero]⟩
  have hH_cont : ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Metric.ball 0 r) :=
    ((continuousOn_const.sub continuousOn_fst).smul
      (hg₀_cont.comp continuousOn_snd mapsTo_snd_prod)).add
      (continuousOn_fst.smul (K.continuous.comp continuous_snd).continuousOn)
  have hH_adm : IsCompactAdmissibleHomotopyOn H (Metric.ball 0 r) :=
    ⟨Metric.isOpen_ball, hH_cont, hCH_comp.of_isClosed_subset isClosed_closure
      (closure_minimal hH_img hCH_comp.isClosed), hH_loc ▸ isCompact_singleton⟩
  have hhom : leraySchauderIndex g₀ (Metric.ball 0 r) = leraySchauderIndex K (Metric.ball 0 r) := by
    have h0 : H 0 = g₀ := by ext y; simp [H]
    have h1 : H 1 = K := by ext y; simp [H]
    simpa [h0, h1] using leraySchauderIndex_homotopy hH_adm
  exact ⟨hsub_r₀, hfix_ball, hT_adm, hshift.trans hhom⟩

/-- Combined Fréchet linearization and finite-rank commuting projection index formula for locally
compact maps on a real normed space. -/
theorem leraySchauderIndex_eq_sign_det_of_hasFDerivAt {T : E → E} {K : E →L[ℝ] E} {x₀ : E}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hT_cont : ContinuousOn T (Metric.ball x₀ r₀))
    (hT_comp : IsCompact (closure (T '' Metric.ball x₀ r₀))) (hfix : T x₀ = x₀)
    (hd : HasFDerivAt T K x₀) (hK_comp : IsCompact (closure (K '' Metric.closedBall 0 1)))
    (hinj : Function.Injective (fun v : E ↦ v - K v)) {V₀ : Submodule ℝ E}
    [FiniteDimensional ℝ V₀] (P : E →L[ℝ] E) (hP_mem : ∀ x : E, P x ∈ V₀)
    (hP_fix : ∀ x ∈ V₀, P x = x) (hcomm : K.comp P = P.comp K)
    (hrem : ‖K.comp (ContinuousLinearMap.id ℝ E - P)‖ < 1) :
    ∃ r₁ > 0, r₁ ≤ r₀ ∧ ∀ r ∈ Set.Ioo 0 r₁,
      Metric.ball x₀ r ⊆ Metric.ball x₀ r₀ ∧
      (∀ x ∈ Metric.closedBall x₀ r, T x = x → x = x₀) ∧
      IsCompactAdmissibleOn T (Metric.ball x₀ r) ∧
      leraySchauderIndex T (Metric.ball x₀ r) =
        (SignType.sign (LinearMap.det (LinearMap.id -
          (K : E →ₗ[ℝ] E).restrict (p := V₀) (q := V₀) fun x hx ↦ by
            simpa [hP_fix x hx, ContinuousLinearMap.comp_apply] using
              show K (P x) ∈ V₀ from by
                have hc : K (P x) = P (K x) := DFunLike.congr_fun hcomm x
                rw [hc]
                exact hP_mem (K x))) : ℤ) := by
  obtain ⟨r₁, hr₁_pos, hr₁_le, hlin⟩ :=
    leraySchauderIndex_eq_linear_of_hasFDerivAt hr₀ hT_cont hT_comp hfix hd hK_comp hinj
  refine ⟨r₁, hr₁_pos, hr₁_le, fun r hr ↦ ?_⟩
  obtain ⟨hsub, huniq, hadm, hidx⟩ := hlin r hr
  refine ⟨hsub, huniq, hadm, hidx.trans ?_⟩
  exact (leraySchauderIndex_linear_of_projection hK_comp hinj P hP_mem hP_fix hcomm hrem hr.1).2

end FrechetLinearization

section Witnesses

/-- Real scalar witness with index `+1`: `T(x) = -x/2 + x²` near `x₀ = 0` has `1 - K = 3/2 > 0`
and local Leray–Schauder index `1`. -/
theorem leraySchauderIndex_real_quad_negHalf :
    ∃ r₁ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₁,
      leraySchauderIndex (fun x : ℝ ↦ (-1 / 2 : ℝ) * x + x ^ 2) (Metric.ball 0 r) = 1 := by
  let T : ℝ → ℝ := fun x ↦ (-1 / 2 : ℝ) * x + x ^ 2
  let K : ℝ →L[ℝ] ℝ := (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hT_cont : ContinuousOn T (Metric.ball 0 1) := by fun_prop
  have hcontT : Continuous T := by dsimp [T]; fun_prop
  have hT_comp : IsCompact (closure (T '' Metric.ball 0 1)) :=
    ((isCompact_closedBall (0 : ℝ) 1).image hcontT).of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono Metric.ball_subset_closedBall)
        ((isCompact_closedBall (0 : ℝ) 1).image hcontT).isClosed)
  have hK_comp : IsCompact (closure (K '' Metric.closedBall 0 1)) :=
    ((isCompact_closedBall (0 : ℝ) 1).image K.continuous).closure
  have hd : HasFDerivAt T K 0 := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    have hlt : ‖h‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hEq : T h - T 0 - K h = h * h := by
      simp [T, K]
      ring
    rw [sub_zero, hEq, norm_mul]
    exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg h)
  have hinj : Function.Injective (fun v : ℝ ↦ v - K v) := by
    intro v₁ v₂ hEq
    simp only [K, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hEq
    linarith
  have hcomm : K.comp (ContinuousLinearMap.id ℝ ℝ) =
      (ContinuousLinearMap.id ℝ ℝ).comp K := rfl
  have hrem : ‖K.comp (ContinuousLinearMap.id ℝ ℝ - ContinuousLinearMap.id ℝ ℝ)‖ < 1 := by
    simp
  obtain ⟨r₁, hr₁_pos, _, h⟩ := leraySchauderIndex_eq_sign_det_of_hasFDerivAt (x₀ := 0) (r₀ := 1)
    zero_lt_one hT_cont hT_comp (by norm_num [T]) hd hK_comp hinj (V₀ := (⊤ : Submodule ℝ ℝ))
    (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ trivial) (fun _ _ ↦ rfl) hcomm hrem
  refine ⟨r₁, hr₁_pos, fun r hr ↦ ?_⟩
  rw [(h r hr).2.2.2]
  let e : (⊤ : Submodule ℝ ℝ) ≃ₗ[ℝ] ℝ := Submodule.topEquiv
  have hdet : LinearMap.det (LinearMap.id -
      (K : ℝ →ₗ[ℝ] ℝ).restrict (p := ⊤) (q := ⊤) fun _ _ ↦ trivial) = (3 / 2 : ℝ) := by
    have hconj : e.toLinearMap ∘ₗ
        (LinearMap.id - (K : ℝ →ₗ[ℝ] ℝ).restrict (p := ⊤) (q := ⊤) fun _ _ ↦ trivial) ∘ₗ
        e.symm.toLinearMap = (3 / 2 : ℝ) • LinearMap.id := by
      ext
      simp [e, K]
      norm_num
    rw [← LinearMap.det_conj _ e, hconj, LinearMap.det_smul, Module.finrank_self, pow_one,
      LinearMap.det_id, mul_one]
  rw [hdet, sign_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  rfl

/-- Real scalar witness with index `-1`: `T(x) = 2x + x²` near `x₀ = 0` has `1 - K = -1 < 0` and
local Leray–Schauder index `-1`. -/
theorem leraySchauderIndex_real_quad_two :
    ∃ r₁ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₁,
      leraySchauderIndex (fun x : ℝ ↦ (2 : ℝ) * x + x ^ 2) (Metric.ball 0 r) = -1 := by
  let T : ℝ → ℝ := fun x ↦ (2 : ℝ) * x + x ^ 2
  let K : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hT_cont : ContinuousOn T (Metric.ball 0 1) := by fun_prop
  have hcontT : Continuous T := by dsimp [T]; fun_prop
  have hT_comp : IsCompact (closure (T '' Metric.ball 0 1)) :=
    ((isCompact_closedBall (0 : ℝ) 1).image hcontT).of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono Metric.ball_subset_closedBall)
        ((isCompact_closedBall (0 : ℝ) 1).image hcontT).isClosed)
  have hK_comp : IsCompact (closure (K '' Metric.closedBall 0 1)) :=
    ((isCompact_closedBall (0 : ℝ) 1).image K.continuous).closure
  have hd : HasFDerivAt T K 0 := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    have hlt : ‖h‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hEq : T h - T 0 - K h = h * h := by
      simp [T, K]
      ring
    rw [sub_zero, hEq, norm_mul]
    exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg h)
  have hinj : Function.Injective (fun v : ℝ ↦ v - K v) := by
    intro v₁ v₂ hEq
    simp only [K, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hEq
    linarith
  have hcomm : K.comp (ContinuousLinearMap.id ℝ ℝ) =
      (ContinuousLinearMap.id ℝ ℝ).comp K := rfl
  have hrem : ‖K.comp (ContinuousLinearMap.id ℝ ℝ - ContinuousLinearMap.id ℝ ℝ)‖ < 1 := by
    simp
  obtain ⟨r₁, hr₁_pos, _, h⟩ := leraySchauderIndex_eq_sign_det_of_hasFDerivAt (x₀ := 0) (r₀ := 1)
    zero_lt_one hT_cont hT_comp (by norm_num [T]) hd hK_comp hinj (V₀ := (⊤ : Submodule ℝ ℝ))
    (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ trivial) (fun _ _ ↦ rfl) hcomm hrem
  refine ⟨r₁, hr₁_pos, fun r hr ↦ ?_⟩
  rw [(h r hr).2.2.2]
  let e : (⊤ : Submodule ℝ ℝ) ≃ₗ[ℝ] ℝ := Submodule.topEquiv
  have hdet : LinearMap.det (LinearMap.id -
      (K : ℝ →ₗ[ℝ] ℝ).restrict (p := ⊤) (q := ⊤) fun _ _ ↦ trivial) = (-1 : ℝ) := by
    have hconj : e.toLinearMap ∘ₗ
        (LinearMap.id - (K : ℝ →ₗ[ℝ] ℝ).restrict (p := ⊤) (q := ⊤) fun _ _ ↦ trivial) ∘ₗ
        e.symm.toLinearMap = (-1 : ℝ) • LinearMap.id := by
      ext
      simp [e, K]
      norm_num
    rw [← LinearMap.det_conj _ e, hconj, LinearMap.det_smul, Module.finrank_self, pow_one,
      LinearMap.det_id, mul_one]
  rw [hdet, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  rfl

/-- Proper-subspace projection witness on `ℝ × ℝ`: projecting `(x, y) ↦ (x, 0)` onto
`V₀ = span {(1, 0)}` for `K(x, y) = (2x, y/2)` satisfies `‖K ∘ (I - P)‖ ≤ 1/2 < 1` and yields
`leraySchauderIndex K (Metric.ball 0 1) = -1`. -/
theorem leraySchauderIndex_prod_split_projection :
    let K : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ContinuousLinearMap.prod ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    leraySchauderIndex K (Metric.ball 0 1) = -1 := by
  intro K
  let V₀ : Submodule ℝ (ℝ × ℝ) :=
    LinearMap.ker (ContinuousLinearMap.snd ℝ ℝ ℝ : ℝ × ℝ →ₗ[ℝ] ℝ)
  have hV₀_eq : V₀ = Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := by
    ext ⟨x, y⟩
    simp only [V₀, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Submodule.mem_span_singleton, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    exact ⟨fun hy ↦ ⟨x, Prod.ext rfl (by simpa using hy.symm)⟩, fun ⟨a, ha⟩ ↦ by
      have h := congrArg Prod.snd ha; simpa using h.symm⟩
  have hV₀_fin : FiniteDimensional ℝ V₀ := by
    rw [hV₀_eq]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  let P : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
  have hP_mem (p : ℝ × ℝ) : P p ∈ V₀ := by
    simp [V₀, P]
  have hP_fix (p : ℝ × ℝ) (hp : p ∈ V₀) : P p = p := by
    have hy : p.2 = 0 := by simpa [V₀] using hp
    exact Prod.ext rfl hy.symm
  have hcomm : K.comp P = P.comp K := by
    apply ContinuousLinearMap.ext
    intro p
    simp [K, P]
  have hrem : ‖K.comp (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P)‖ < 1 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 2) fun p ↦ ?_)
      |>.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
    have hval : K.comp (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) p = (0, (1 / 2 : ℝ) * p.2) := by
      simp [K, P]
    rw [hval, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs p.2).symm.trans_le (le_max_right ‖p.1‖ ‖p.2‖)) (by norm_num)
  have hK_comp : IsCompact (closure (K '' Metric.closedBall 0 1)) :=
    ((isCompact_closedBall (0 : ℝ × ℝ) 1).image K.continuous).closure
  have hinj : Function.Injective (fun v : ℝ × ℝ ↦ v - K v) := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    simp [K] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  have hres := (leraySchauderIndex_linear_of_projection hK_comp hinj P hP_mem hP_fix hcomm hrem
    zero_lt_one).2
  rw [hres]
  let e : V₀ ≃ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.val.1
      invFun := fun x ↦ ⟨(x, 0), by simp [V₀]⟩
      left_inv := fun ⟨⟨x, y⟩, hy⟩ ↦ by
        have hy0 : y = 0 := by simpa [V₀] using hy
        exact Subtype.ext (Prod.ext rfl hy0.symm)
      right_inv := fun x ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdet : LinearMap.det (LinearMap.id -
      (K : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).restrict (p := V₀) (q := V₀) fun x hx ↦ by
        have hy0 : x.2 = 0 := by simpa [V₀] using hx
        simp [V₀, K, hy0]) = (-1 : ℝ) := by
    have hconj : e.toLinearMap ∘ₗ
        (LinearMap.id - (K : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).restrict (p := V₀) (q := V₀) fun x hx ↦ by
          have hy0 : x.2 = 0 := by simpa [V₀] using hx
          simp [V₀, K, hy0]) ∘ₗ e.symm.toLinearMap = (-1 : ℝ) • LinearMap.id := by
      ext
      simp [e, K]
      norm_num
    rw [← LinearMap.det_conj _ e, hconj, LinearMap.det_smul, Module.finrank_self, pow_one,
      LinearMap.det_id, mul_one]
  rw [hdet, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  rfl

/-- Hypothesis sharpness witness: when `K = id` on `ℝ`, `v ↦ v - K v` fails injectivity, and
`I - K` has zero coercivity constant. -/
theorem not_injective_sub_id_real :
    ¬ Function.Injective (fun v : ℝ ↦ v - ContinuousLinearMap.id ℝ ℝ v) := by
  intro hinj
  have h01 : (0 : ℝ) - ContinuousLinearMap.id ℝ ℝ 0 = (1 : ℝ) - ContinuousLinearMap.id ℝ ℝ 1 := by
    simp
  exact zero_ne_one (hinj h01)

end Witnesses

end Dynamics
