module

public import PaperLib.Analysis.PolyhedralBanach.ExtremeContraction
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.OpNormDefect

/-!
# Norm-Attainment Subspaces and Connectedness in Inner Product Spaces

This module investigates the linear and topological structure of operator norm-attainment sets on
inner product spaces, proving the Sain--Paul connectedness theorem without finite-dimensionality or
completeness hypotheses.

Using `TauCeti`'s defect Cauchy--Schwarz inequality
`ContinuousLinearMap.sq_opNorm_sq_mul_re_inner_sub_re_inner_le`, vectors satisfying
`‖T x‖ = ‖T‖ * ‖x‖` form a closed `𝕜`-linear subspace
`ContinuousLinearMap.normAttainmentSubspace T`, whose unit sphere projects onto
`T.normAttainmentSet`. Over `ℝ`, whenever `T.normAttainmentSet` is nonempty and not a single
antipodal pair `{y, -y}` (equivalently `1 < Module.rank ℝ T.normAttainmentSubspace`), the
norm-attainment set is path-connected and connected. We also record the unit-sphere Cauchy--Schwarz
rigidity characterization for `|⟪x, A y⟫_ℝ| = ‖A‖` needed for bilinear forms on Hilbert spaces,
together with finite-dimensional and `ℓ²(ℕ, ℝ)` witnesses.

## Main declarations

* `ContinuousLinearMap.norm_mul_re_inner_eq_re_inner_map`,
  `ContinuousLinearMap.norm_add_eq_of_norm_eq_mul_norm`: defect-equality orthogonality identity and
  additive norm-attainment closure over any `[RCLike 𝕜]`.
* `ContinuousLinearMap.normAttainmentSubspace`,
  `ContinuousLinearMap.isClosed_normAttainmentSubspace`,
  `ContinuousLinearMap.image_val_sphere_normAttainmentSubspace`: the closed norm-attainment subspace
  whose unit sphere is `T.normAttainmentSet`.
* `ContinuousLinearMap.inner_map_eq_sq_norm_mul_inner_of_mem_normAttainmentSubspace`,
  `ContinuousLinearMap.one_lt_rank_normAttainmentSubspace_iff`,
  `ContinuousLinearMap.isPathConnected_normAttainmentSet_of_one_lt_rank`,
  `ContinuousLinearMap.isConnected_normAttainmentSet_of_one_lt_rank`,
  `ContinuousLinearMap.isPathConnected_normAttainmentSet_of_ne_pair`,
  `ContinuousLinearMap.isConnected_normAttainmentSet_of_ne_pair`,
  `ContinuousLinearMap.eq_pair_or_isConnected_normAttainmentSet`,
  `ContinuousLinearMap.isConnected_normAttainmentSet_iff_one_lt_rank`,
  `ContinuousLinearMap.isConnected_normAttainmentSet_iff_nonempty_and_ne_pair`: Sain--Paul
  connectedness theorem and antipodal dichotomy for `T.normAttainmentSet`.
* `ContinuousLinearMap.mem_normAttainmentSet_and_eq_or_eq_neg_of_abs_inner_eq_opNorm`,
  `ContinuousLinearMap.mem_sphere_and_abs_inner_eq_opNorm_iff`: unit-sphere Cauchy--Schwarz
  rigidity for `|⟪x, A y⟫_ℝ| = ‖A‖`.
* `ContinuousLinearMap.isConnected_normAttainmentSet_id_finTwo`,
  `ContinuousLinearMap.not_isConnected_normAttainmentSet_proj0FinTwo`,
  `ContinuousLinearMap.isConnected_normAttainmentSet_id_l2Nat`: nontrivial finite-dimensional and
  infinite-dimensional positive and sharpness witnesses.

## References

* Saikat Roy, Tanusri Senapati, Debmalya Sain, *Orthogonality of bilinear forms and application
  to matrices*, arXiv:2407.13713 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace InnerProductSpace

namespace ContinuousLinearMap

/-! ### Section 1: Norm-attainment subspaces via the operator defect inequality -/

section Subspace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- If `x` attains `‖T x‖ = ‖T‖ * ‖x‖`, then `TauCeti`'s operator defect inequality forces
`RCLike.re ⟪T x, T w⟫_𝕜 = ‖T‖ ^ 2 * RCLike.re ⟪x, w⟫_𝕜` for every `w : E`. -/
theorem norm_mul_re_inner_eq_re_inner_map (T : E →L[𝕜] F) {x : E}
    (hx : ‖T x‖ = ‖T‖ * ‖x‖) (w : E) :
    RCLike.re ⟪T x, T w⟫_𝕜 = ‖T‖ ^ 2 * RCLike.re ⟪x, w⟫_𝕜 := by
  have hsq : (‖T‖ ^ 2 * RCLike.re ⟪x, w⟫_𝕜 - RCLike.re ⟪T x, T w⟫_𝕜) ^ 2 ≤ 0 := by
    refine (T.sq_mul_re_inner_sub_re_inner_sq_le_of_opNorm_le le_rfl x w).trans_eq ?_
    rw [hx, mul_pow, sub_self, zero_mul]
  have hzero : ‖T‖ ^ 2 * RCLike.re ⟪x, w⟫_𝕜 - RCLike.re ⟪T x, T w⟫_𝕜 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact (sub_eq_zero.mp hzero).symm

/-- Additive closure of operator norm attainment in inner product spaces: if `‖T x‖ = ‖T‖ * ‖x‖`
and `‖T y‖ = ‖T‖ * ‖y‖`, then `‖T (x + y)‖ = ‖T‖ * ‖x + y‖`. -/
theorem norm_add_eq_of_norm_eq_mul_norm (T : E →L[𝕜] F) {x y : E}
    (hx : ‖T x‖ = ‖T‖ * ‖x‖) (hy : ‖T y‖ = ‖T‖ * ‖y‖) :
    ‖T (x + y)‖ = ‖T‖ * ‖x + y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg _))).mp ?_
  rw [map_add, mul_pow, norm_add_sq (𝕜 := 𝕜), norm_add_sq (𝕜 := 𝕜),
    norm_mul_re_inner_eq_re_inner_map T hx y, hx, hy]
  ring

/-- The **norm-attainment subspace** of a continuous linear operator `T : E →L[𝕜] F` between inner
product spaces, consisting of all `x : E` satisfying `‖T x‖ = ‖T‖ * ‖x‖`. -/
def normAttainmentSubspace (T : E →L[𝕜] F) : Submodule 𝕜 E where
  carrier := {x : E | ‖T x‖ = ‖T‖ * ‖x‖}
  zero_mem' := by simp
  add_mem' hx hy := T.norm_add_eq_of_norm_eq_mul_norm hx hy
  smul_mem' c x hx := by
    change ‖T (c • x)‖ = ‖T‖ * ‖c • x‖
    rw [map_smul, norm_smul, norm_smul, hx]
    ring

/-- Definitional characterization of `ContinuousLinearMap.normAttainmentSubspace`. -/
theorem normAttainmentSubspace_def (T : E →L[𝕜] F) :
    (T.normAttainmentSubspace : Set E) = {x : E | ‖T x‖ = ‖T‖ * ‖x‖} :=
  rfl

@[simp, grind =]
theorem mem_normAttainmentSubspace_iff (T : E →L[𝕜] F) {x : E} :
    x ∈ T.normAttainmentSubspace ↔ ‖T x‖ = ‖T‖ * ‖x‖ :=
  Iff.rfl

/-- Every element of `T.normAttainmentSet` belongs to `T.normAttainmentSubspace`. -/
theorem mem_normAttainmentSubspace_of_mem_normAttainmentSet {T : E →L[𝕜] F} {x : E}
    (hx : x ∈ T.normAttainmentSet) : x ∈ T.normAttainmentSubspace := by
  rw [mem_normAttainmentSet_iff] at hx
  rw [mem_normAttainmentSubspace_iff, hx.1, mul_one, hx.2]

/-- The norm-attainment subspace of the zero operator is the whole ambient space. -/
@[simp]
theorem normAttainmentSubspace_zero : (0 : E →L[𝕜] F).normAttainmentSubspace = ⊤ := by
  ext x
  simp

/-- Negating an operator preserves its norm-attainment subspace. -/
@[simp]
theorem normAttainmentSubspace_neg (T : E →L[𝕜] F) :
    (-T).normAttainmentSubspace = T.normAttainmentSubspace := by
  ext x
  simp

/-- Scaling an operator by a nonzero scalar preserves its norm-attainment subspace. -/
theorem normAttainmentSubspace_smul_of_ne_zero (T : E →L[𝕜] F) {c : 𝕜} (hc : c ≠ 0) :
    (c • T).normAttainmentSubspace = T.normAttainmentSubspace := by
  ext x
  simp only [mem_normAttainmentSubspace_iff, smul_apply, norm_smul, mul_assoc]
  exact ⟨fun h ↦ mul_left_cancel₀ (norm_ne_zero_iff.mpr hc) h, fun h ↦ by rw [h]⟩

/-- The norm-attainment subspace of `T : E →L[𝕜] F` is closed in `E`. -/
theorem isClosed_normAttainmentSubspace (T : E →L[𝕜] F) :
    IsClosed (T.normAttainmentSubspace : Set E) := by
  have hpre : (T.normAttainmentSubspace : Set E) = (fun x : E ↦ ‖T x‖ - ‖T‖ * ‖x‖) ⁻¹' {0} := by
    ext x
    simp [sub_eq_zero]
  rw [hpre]
  exact isClosed_singleton.preimage (by fun_prop)

/-- A vector lies in `T.normAttainmentSet` if and only if it belongs to `T.normAttainmentSubspace`
and has norm `1`. -/
theorem mem_normAttainmentSet_iff_mem_normAttainmentSubspace (T : E →L[𝕜] F) {x : E} :
    x ∈ T.normAttainmentSet ↔ x ∈ T.normAttainmentSubspace ∧ ‖x‖ = 1 := by
  rw [mem_normAttainmentSet_iff, mem_normAttainmentSubspace_iff]
  refine ⟨fun ⟨hx1, hxT⟩ ↦ ⟨by rw [hx1, mul_one, hxT], hx1⟩,
    fun ⟨hxSub, hx1⟩ ↦ ⟨hx1, by simpa [hx1] using hxSub⟩⟩

/-- The norm-attainment set of `T` equals the unit sphere of `T.normAttainmentSubspace` embedded
into `E`. -/
theorem image_val_sphere_normAttainmentSubspace (T : E →L[𝕜] F) :
    Subtype.val '' Metric.sphere (0 : T.normAttainmentSubspace) 1 = T.normAttainmentSet := by
  ext x
  simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, Subtype.exists,
    mem_normAttainmentSet_iff_mem_normAttainmentSubspace]
  refine ⟨?_, fun ⟨hxSub, hx1⟩ ↦ ⟨x, hxSub, hx1, rfl⟩⟩
  rintro ⟨y, hySub, hy1, rfl⟩
  exact ⟨hySub, hy1⟩

end Subspace

/-! ### Section 2: Connectedness of norm-attainment sets over `ℝ` (Sain--Paul) -/

section RealConnectedness

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Over `ℝ`, every vector `x ∈ T.normAttainmentSubspace` satisfies
`⟪T x, T w⟫_ℝ = ‖T‖ ^ 2 * ⟪x, w⟫_ℝ` for all `w : E`. -/
theorem inner_map_eq_sq_norm_mul_inner_of_mem_normAttainmentSubspace (T : E →L[ℝ] F) {x : E}
    (hx : x ∈ T.normAttainmentSubspace) (w : E) :
    ⟪T x, T w⟫_ℝ = ‖T‖ ^ 2 * ⟪x, w⟫_ℝ := by
  simpa using T.norm_mul_re_inner_eq_re_inner_map hx w

/-- Over `ℝ`, every unit norm-attaining vector `x ∈ T.normAttainmentSet` satisfies
`⟪T x, T w⟫_ℝ = ‖T‖ ^ 2 * ⟪x, w⟫_ℝ` for all `w : E`. -/
theorem inner_map_eq_sq_norm_mul_inner_of_mem_normAttainmentSet (T : E →L[ℝ] F) {x : E}
    (hx : x ∈ T.normAttainmentSet) (w : E) :
    ⟪T x, T w⟫_ℝ = ‖T‖ ^ 2 * ⟪x, w⟫_ℝ :=
  T.inner_map_eq_sq_norm_mul_inner_of_mem_normAttainmentSubspace
    (mem_normAttainmentSubspace_of_mem_normAttainmentSet hx) w

/-- Two non-antipodal unit vectors are linearly independent over `ℝ`. -/
private lemma linearIndependent_pair_of_ne_neg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hyx : y ≠ x) (hyneg : y ≠ -x) :
    LinearIndependent ℝ ![x, y] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcomb : c 0 • x + c 1 • y = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have hnorm_zero : ∀ {v : V} {a : ℝ}, ‖v‖ = 1 → a • v = 0 → a = 0 := fun {v a} hv ha ↦ by
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
    exact (smul_eq_zero.mp ha).resolve_right hv0
  have hc1 : c 1 = 0 := by
    by_contra hc1_ne
    have hy_eq : y = (-c 0 / c 1) • x := by
      have hsub : c 1 • y = (-c 0) • x := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hcomb
      calc
        y = (c 1)⁻¹ • (c 1 • y) := by rw [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul]
        _ = (c 1)⁻¹ • ((-c 0) • x) := by rw [hsub]
        _ = (-c 0 / c 1) • x := by rw [smul_smul, div_eq_inv_mul]
    have habs : |-c 0 / c 1| = 1 := by
      have h1 := congrArg norm hy_eq
      rw [hy, norm_smul, Real.norm_eq_abs, hx, mul_one] at h1
      exact h1.symm
    rcases (abs_eq zero_le_one).mp habs with hpos | hneg
    · exact hyx (by rw [hy_eq, hpos, one_smul])
    · exact hyneg (by rw [hy_eq, hneg, neg_one_smul])
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hcomb
    exact hnorm_zero hx hcomb
  fin_cases i <;> assumption

/-- Characterization of `1 < Module.rank ℝ T.normAttainmentSubspace` by the existence of two
non-antipodal vectors in `T.normAttainmentSet`. -/
theorem one_lt_rank_normAttainmentSubspace_iff (T : E →L[ℝ] F) :
    1 < Module.rank ℝ T.normAttainmentSubspace ↔
      ∃ x ∈ T.normAttainmentSet, ∃ y ∈ T.normAttainmentSet, y ≠ x ∧ y ≠ -x := by
  constructor
  · intro h
    have hnt : Nontrivial T.normAttainmentSubspace :=
      (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans h)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : T.normAttainmentSubspace)
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    let u : T.normAttainmentSubspace := ‖v₀‖⁻¹ • v₀
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hv₀_pos.ne']
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
    obtain ⟨w₀, hw₀⟩ := exists_linearIndependent_pair_of_one_lt_rank h hu_ne
    have hw₀_ne : w₀ ≠ 0 := hw₀.ne_zero (i := 1)
    have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    let v : T.normAttainmentSubspace := ‖w₀‖⁻¹ • w₀
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hw₀_pos.ne']
    have hne1 : (v : E) ≠ (u : E) := by
      intro heq
      have hveq : v = u := Subtype.ext heq
      have hrel : (1 : ℝ) • u + (-‖w₀‖⁻¹) • w₀ = 0 := by
        calc
          (1 : ℝ) • u + (-‖w₀‖⁻¹) • w₀ = u - v := by rw [one_smul, neg_smul, ← sub_eq_add_neg]
          _ = 0 := sub_eq_zero.mpr hveq.symm
      have hc := Fintype.linearIndependent_iff.mp hw₀ ![1, -‖w₀‖⁻¹]
        (by simpa [Fin.sum_univ_two] using hrel) 0
      norm_num at hc
    have hne2 : (v : E) ≠ -(u : E) := by
      intro heq
      have hveq : v = -u := Subtype.ext heq
      have hrel : (1 : ℝ) • u + (‖w₀‖⁻¹) • w₀ = 0 := by
        calc
          (1 : ℝ) • u + (‖w₀‖⁻¹) • w₀ = u + v := by rw [one_smul]
          _ = 0 := by rw [hveq, add_neg_cancel]
      have hc := Fintype.linearIndependent_iff.mp hw₀ ![1, ‖w₀‖⁻¹]
        (by simpa [Fin.sum_univ_two] using hrel) 0
      norm_num at hc
    refine ⟨u.val,
      (mem_normAttainmentSet_iff_mem_normAttainmentSubspace T).mpr ⟨u.property, hu_norm⟩,
      v.val,
      (mem_normAttainmentSet_iff_mem_normAttainmentSubspace T).mpr ⟨v.property, hv_norm⟩,
      hne1, hne2⟩
  · rintro ⟨x, hx, y, hy, hyx, hyneg⟩
    have hxSub := mem_normAttainmentSubspace_of_mem_normAttainmentSet hx
    have hySub := mem_normAttainmentSubspace_of_mem_normAttainmentSet hy
    let ux : T.normAttainmentSubspace := ⟨x, hxSub⟩
    let uy : T.normAttainmentSubspace := ⟨y, hySub⟩
    have hux : ‖ux‖ = 1 := ((mem_normAttainmentSet_iff T).mp hx).1
    have huy : ‖uy‖ = 1 := ((mem_normAttainmentSet_iff T).mp hy).1
    have hli : LinearIndependent ℝ ![ux, uy] :=
      linearIndependent_pair_of_ne_neg hux huy (fun h ↦ hyx (congrArg Subtype.val h))
        (fun h ↦ hyneg (congrArg Subtype.val h))
    have hcard : Cardinal.lift.{u_1, 0} (2 : Cardinal.{0}) ≤
        Cardinal.lift.{0, u_1} (Module.rank ℝ T.normAttainmentSubspace) := by
      simpa using hli.cardinal_lift_le_rank
    have hlt : Cardinal.lift.{u_1, 0} (1 : Cardinal.{0}) <
        Cardinal.lift.{0, u_1} (Module.rank ℝ T.normAttainmentSubspace) :=
      lt_of_lt_of_le (Cardinal.lift_lt.mpr Cardinal.one_lt_two) hcard
    simpa using hlt

/-- If `1 < Module.rank ℝ T.normAttainmentSubspace`, then `T.normAttainmentSet` is
path-connected. -/
theorem isPathConnected_normAttainmentSet_of_one_lt_rank (T : E →L[ℝ] F)
    (h : 1 < Module.rank ℝ T.normAttainmentSubspace) :
    IsPathConnected T.normAttainmentSet := by
  rw [← image_val_sphere_normAttainmentSubspace]
  exact (isPathConnected_sphere h (0 : T.normAttainmentSubspace) zero_le_one).image
    continuous_subtypeVal

/-- If `1 < Module.rank ℝ T.normAttainmentSubspace`, then `T.normAttainmentSet` is connected. -/
theorem isConnected_normAttainmentSet_of_one_lt_rank (T : E →L[ℝ] F)
    (h : 1 < Module.rank ℝ T.normAttainmentSubspace) :
    IsConnected T.normAttainmentSet :=
  (T.isPathConnected_normAttainmentSet_of_one_lt_rank h).isConnected

/-- **Sain--Paul connectedness theorem (path-connected form)**: if `T.normAttainmentSet` is
nonempty and not of the form `{y, -y}`, then `T.normAttainmentSet` is path-connected. -/
theorem isPathConnected_normAttainmentSet_of_ne_pair (T : E →L[ℝ] F)
    (hne : T.normAttainmentSet.Nonempty) (hpair : ∀ y : E, T.normAttainmentSet ≠ {y, -y}) :
    IsPathConnected T.normAttainmentSet := by
  obtain ⟨x, hx⟩ := hne
  have hsub : ({x, -x} : Set E) ⊆ T.normAttainmentSet := by
    rintro z (rfl | rfl)
    · exact hx
    · exact (neg_mem_normAttainmentSet_iff T).mpr hx
  have hnot : ¬ T.normAttainmentSet ⊆ {x, -x} := fun hrev ↦
    hpair x (Set.Subset.antisymm hrev hsub)
  rw [Set.not_subset] at hnot
  obtain ⟨y, hyM, hy_not⟩ := hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
  exact T.isPathConnected_normAttainmentSet_of_one_lt_rank
    ((one_lt_rank_normAttainmentSubspace_iff T).mpr ⟨x, hx, y, hyM, hy_not.1, hy_not.2⟩)

/-- **Sain--Paul connectedness theorem**: if `T.normAttainmentSet` is nonempty and not of the form
`{y, -y}`, then `T.normAttainmentSet` is connected. -/
theorem isConnected_normAttainmentSet_of_ne_pair (T : E →L[ℝ] F)
    (hne : T.normAttainmentSet.Nonempty) (hpair : ∀ y : E, T.normAttainmentSet ≠ {y, -y}) :
    IsConnected T.normAttainmentSet :=
  (T.isPathConnected_normAttainmentSet_of_ne_pair hne hpair).isConnected

/-- Any two-element antipodal pair `{y, -y}` on the unit sphere is disconnected in `E`. -/
theorem not_isPreconnected_pair_neg {y : E} (hy : ‖y‖ = 1) :
    ¬ IsPreconnected ({y, -y} : Set E) := by
  intro hpre
  let U₁ : Set E := {z : E | 0 < ⟪y, z⟫_ℝ}
  let U₂ : Set E := {z : E | ⟪y, z⟫_ℝ < 0}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hU₂ : IsOpen U₂ := isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro z (hz1 : 0 < ⟪y, z⟫_ℝ) (hz2 : ⟪y, z⟫_ℝ < 0)
    exact lt_asymm hz1 hz2
  have hsub : ({y, -y} : Set E) ⊆ U₁ ∪ U₂ := by
    rintro z (hz | hz)
    · rw [hz]
      left
      change 0 < ⟪y, y⟫_ℝ
      rw [real_inner_self_eq_norm_sq, hy]
      norm_num
    · rw [hz]
      right
      change ⟪y, -y⟫_ℝ < 0
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hy]
      norm_num
  rcases hpre.subset_or_subset hU₁ hU₂ hdisj hsub with h1 | h2
  · have hbad : 0 < ⟪y, -y⟫_ℝ := h1 (by simp)
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hy] at hbad
    norm_num at hbad
  · have hbad : ⟪y, y⟫_ℝ < 0 := h2 (by simp)
    rw [real_inner_self_eq_norm_sq, hy] at hbad
    norm_num at hbad

/-- Complete Sain--Paul characterization: `T.normAttainmentSet` is connected if and only if
`1 < Module.rank ℝ T.normAttainmentSubspace`. -/
theorem isConnected_normAttainmentSet_iff_one_lt_rank (T : E →L[ℝ] F) :
    IsConnected T.normAttainmentSet ↔ 1 < Module.rank ℝ T.normAttainmentSubspace := by
  constructor
  · intro hconn
    obtain ⟨x, hx⟩ := hconn.nonempty
    have hne : ∀ y : E, T.normAttainmentSet ≠ {y, -y} := fun y heq ↦ by
      have hyM : y ∈ T.normAttainmentSet := by rw [heq]; exact Or.inl rfl
      have hy_norm : ‖y‖ = 1 := ((mem_normAttainmentSet_iff T).mp hyM).1
      exact not_isPreconnected_pair_neg hy_norm (heq ▸ hconn.isPreconnected)
    have hsub : ({x, -x} : Set E) ⊆ T.normAttainmentSet := by
      rintro z (rfl | rfl)
      · exact hx
      · exact (neg_mem_normAttainmentSet_iff T).mpr hx
    have hnot : ¬ T.normAttainmentSet ⊆ {x, -x} := fun hrev ↦
      hne x (Set.Subset.antisymm hrev hsub)
    rw [Set.not_subset] at hnot
    obtain ⟨y, hyM, hy_not⟩ := hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
    exact (one_lt_rank_normAttainmentSubspace_iff T).mpr ⟨x, hx, y, hyM, hy_not.1, hy_not.2⟩
  · exact T.isConnected_normAttainmentSet_of_one_lt_rank

/-- Complete Sain--Paul characterization: `T.normAttainmentSet` is connected if and only if it is
nonempty and not an antipodal pair `{y, -y}`. -/
theorem isConnected_normAttainmentSet_iff_nonempty_and_ne_pair (T : E →L[ℝ] F) :
    IsConnected T.normAttainmentSet ↔
      T.normAttainmentSet.Nonempty ∧ ∀ y : E, T.normAttainmentSet ≠ {y, -y} := by
  constructor
  · intro hconn
    refine ⟨hconn.nonempty, fun y heq ↦ ?_⟩
    have hyM : y ∈ T.normAttainmentSet := by rw [heq]; exact Or.inl rfl
    have hy_norm : ‖y‖ = 1 := ((mem_normAttainmentSet_iff T).mp hyM).1
    exact not_isPreconnected_pair_neg hy_norm (heq ▸ hconn.isPreconnected)
  · rintro ⟨hne, hpair⟩
    exact T.isConnected_normAttainmentSet_of_ne_pair hne hpair

/-- **Antipodal-pair vs connectedness dichotomy**: whenever `T.normAttainmentSet` is nonempty,
either `T.normAttainmentSet = {y, -y}` for some `y ∈ T.normAttainmentSet`, or
`T.normAttainmentSet` is connected. -/
theorem eq_pair_or_isConnected_normAttainmentSet (T : E →L[ℝ] F)
    (hne : T.normAttainmentSet.Nonempty) :
    (∃ y ∈ T.normAttainmentSet, T.normAttainmentSet = {y, -y}) ∨
      IsConnected T.normAttainmentSet := by
  by_cases hpair : ∃ y : E, T.normAttainmentSet = {y, -y}
  · obtain ⟨y, heq⟩ := hpair
    exact Or.inl ⟨y, by rw [heq]; exact Or.inl rfl, heq⟩
  · push Not at hpair
    exact Or.inr (T.isConnected_normAttainmentSet_of_ne_pair hne hpair)

/-- On a proper nontrivial real inner product space, every operator `T : E →L[ℝ] F` has either a
single antipodal norm-attainment pair `{y, -y}` or a connected norm-attainment set. -/
theorem eq_pair_or_isConnected_normAttainmentSet_of_properSpace [ProperSpace E] [Nontrivial E]
    (T : E →L[ℝ] F) :
    (∃ y ∈ T.normAttainmentSet, T.normAttainmentSet = {y, -y}) ∨
      IsConnected T.normAttainmentSet :=
  T.eq_pair_or_isConnected_normAttainmentSet T.normAttainmentSet_nonempty

end RealConnectedness

/-! ### Section 3: Unit-sphere Cauchy--Schwarz rigidity -/

section CauchySchwarzRigidity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If `A ≠ 0` and unit vectors `x ∈ S_F`, `y ∈ S_E` satisfy `|⟪x, A y⟫_ℝ| = ‖A‖`, then
`y ∈ A.normAttainmentSet` and `x = ± (‖A‖⁻¹ • A y)`. -/
theorem mem_normAttainmentSet_and_eq_or_eq_neg_of_abs_inner_eq_opNorm {A : E →L[ℝ] F} (hA : A ≠ 0)
    {x : F} {y : E} (hx : x ∈ Metric.sphere (0 : F) 1) (hy : y ∈ Metric.sphere (0 : E) 1)
    (heq : |⟪x, A y⟫_ℝ| = ‖A‖) :
    y ∈ A.normAttainmentSet ∧ (x = ‖A‖⁻¹ • A y ∨ x = -(‖A‖⁻¹ • A y)) := by
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hAy_le : ‖A y‖ ≤ ‖A‖ := by simpa [hy_norm] using A.le_opNorm y
  have hAy_ge : ‖A‖ ≤ ‖A y‖ := by
    calc
      ‖A‖ = |⟪x, A y⟫_ℝ| := heq.symm
      _ ≤ ‖x‖ * ‖A y‖ := abs_real_inner_le_norm x (A y)
      _ = ‖A y‖ := by rw [hx_norm, one_mul]
  have hAy_norm : ‖A y‖ = ‖A‖ := le_antisymm hAy_le hAy_ge
  let u : F := ‖A‖⁻¹ • A y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le), hAy_norm,
      inv_mul_cancel₀ hA_pos.ne']
  have hyM : y ∈ A.normAttainmentSet := (mem_normAttainmentSet_iff A).mpr ⟨hy_norm, hAy_norm⟩
  refine ⟨hyM, ?_⟩
  rcases (abs_eq hA_pos.le).mp heq with hpos | hneg
  · left
    have hxu : ⟪x, u⟫_ℝ = 1 := by
      dsimp [u]
      rw [inner_smul_right, hpos, inv_mul_cancel₀ hA_pos.ne']
    have hsq : ‖x - u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hx_norm, hu_norm, hxu]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · right
    have hxu : ⟪x, u⟫_ℝ = -1 := by
      dsimp [u]
      rw [inner_smul_right, hneg, mul_neg, inv_mul_cancel₀ hA_pos.ne']
    have hsq : ‖x + u‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hx_norm, hu_norm, hxu]
      ring
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Characterization of maximal unit-sphere pairing `|⟪x, A y⟫_ℝ| = ‖A‖` for `A ≠ 0`: unit vectors
`(x, y) ∈ S_F × S_E` achieve `|⟪x, A y⟫_ℝ| = ‖A‖` if and only if `y ∈ A.normAttainmentSet` and
`x = ± (‖A‖⁻¹ • A y)`. -/
theorem mem_sphere_and_abs_inner_eq_opNorm_iff {A : E →L[ℝ] F} (hA : A ≠ 0) {x : F} {y : E} :
    (x ∈ Metric.sphere (0 : F) 1 ∧ y ∈ Metric.sphere (0 : E) 1 ∧ |⟪x, A y⟫_ℝ| = ‖A‖) ↔
      (y ∈ A.normAttainmentSet ∧ (x = ‖A‖⁻¹ • A y ∨ x = -(‖A‖⁻¹ • A y))) := by
  constructor
  · rintro ⟨hx, hy, heq⟩
    exact mem_normAttainmentSet_and_eq_or_eq_neg_of_abs_inner_eq_opNorm hA hx hy heq
  · rintro ⟨hyM, rfl | rfl⟩
    · have hyS : y ∈ Metric.sphere (0 : E) 1 := normAttainmentSet_subset_sphere A hyM
      have hAy : ‖A y‖ = ‖A‖ := ((mem_normAttainmentSet_iff A).mp hyM).2
      have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
      have hx_norm : ‖‖A‖⁻¹ • A y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le), hAy,
          inv_mul_cancel₀ hA_pos.ne']
      have heq : |⟪‖A‖⁻¹ • A y, A y⟫_ℝ| = ‖A‖ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hAy,
          show ‖A‖⁻¹ * ‖A‖ ^ 2 = ‖A‖ by field_simp [hA_pos.ne'], abs_of_pos hA_pos]
      exact ⟨mem_sphere_zero_iff_norm.mpr hx_norm, hyS, heq⟩
    · have hyS : y ∈ Metric.sphere (0 : E) 1 := normAttainmentSet_subset_sphere A hyM
      have hAy : ‖A y‖ = ‖A‖ := ((mem_normAttainmentSet_iff A).mp hyM).2
      have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
      have hx_norm : ‖-(‖A‖⁻¹ • A y)‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le), hAy,
          inv_mul_cancel₀ hA_pos.ne']
      have heq : |⟪-(‖A‖⁻¹ • A y), A y⟫_ℝ| = ‖A‖ := by
        rw [inner_neg_left, abs_neg, real_inner_smul_left, real_inner_self_eq_norm_sq, hAy,
          show ‖A‖⁻¹ * ‖A‖ ^ 2 = ‖A‖ by field_simp [hA_pos.ne'], abs_of_pos hA_pos]
      exact ⟨mem_sphere_zero_iff_norm.mpr hx_norm, hyS, heq⟩

end CauchySchwarzRigidity

/-! ### Section 4: Nontrivial finite-dimensional and infinite-dimensional witnesses -/

section Witnesses

private noncomputable def proj0Fin2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma norm_proj0Fin2_apply (x : EuclideanSpace ℝ (Fin 2)) : ‖proj0Fin2 x‖ = |x 0| := by
  rw [proj0Fin2, smulRight_apply, EuclideanSpace.coe_proj, norm_smul,
    PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]

private lemma norm_proj0Fin2 : ‖proj0Fin2‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [norm_proj0Fin2_apply, one_mul]
    have hx := PiLp.norm_apply_le x (0 : Fin 2)
    simpa [Real.norm_eq_abs] using hx
  · have hle := proj0Fin2.le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    rw [norm_proj0Fin2_apply, he0, mul_one, PiLp.single_eq_same, abs_one] at hle
    exact hle

/-- **Connected positive witness on `EuclideanSpace ℝ (Fin 2)`**: the identity operator has
connected (in fact full-sphere) norm-attainment set. -/
theorem isConnected_normAttainmentSet_id_finTwo :
    IsConnected (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).normAttainmentSet := by
  refine isConnected_normAttainmentSet_of_one_lt_rank _ ?_
  have htop : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).normAttainmentSubspace = ⊤ := by
    have hnorm : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      ContinuousLinearMap.norm_id
    ext x
    simp [hnorm]
  rw [htop, rank_top, ← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- **Disconnected antipodal-pair sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: the rank-one
first-coordinate projection has `normAttainmentSet = {e₀, -e₀}`, which is not connected. -/
theorem not_isConnected_normAttainmentSet_proj0FinTwo :
    ¬ IsConnected
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).normAttainmentSet ∧
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).normAttainmentSet =
        {EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))} := by
  change ¬ IsConnected proj0Fin2.normAttainmentSet ∧ proj0Fin2.normAttainmentSet = _
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hM : proj0Fin2.normAttainmentSet =
      {EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))} := by
    ext x
    rw [mem_normAttainmentSet_iff, norm_proj0Fin2, norm_proj0Fin2_apply,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx_norm, hx0_abs⟩
      have hsq : ∑ i : Fin 2, x i ^ 2 = 1 := by
        have hxS : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
          mem_sphere_zero_iff_norm.mpr hx_norm
        rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at hxS
        simpa using hxS
      have hsq2 : x 0 ^ 2 + x 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hsq
      have hx0_sq : x 0 ^ 2 = 1 := by
        calc
          x 0 ^ 2 = |x 0| ^ 2 := (sq_abs _).symm
          _ = 1 := by rw [hx0_abs, one_pow]
      have hx1_zero : x 1 = 0 := by nlinarith
      rcases (abs_eq zero_le_one).mp hx0_abs with hx0 | hx0
      · left
        ext i
        fin_cases i
        · simp [hx0]
        · simp [hx1_zero]
      · right
        ext i
        fin_cases i
        · simp [hx0]
        · simp [hx1_zero]
    · rintro (rfl | rfl)
      · exact ⟨he0_norm, by simp⟩
      · exact ⟨by simp, by simp⟩
  refine ⟨fun hconn ↦ ?_, hM⟩
  exact not_isPreconnected_pair_neg he0_norm (hM ▸ hconn.isPreconnected)

/-- **Infinite-dimensional positive witness on `ℓ²(ℕ, ℝ)`**: the identity operator on
`lp (fun _ : ℕ ↦ ℝ) 2` has connected norm-attainment set. -/
theorem isConnected_normAttainmentSet_id_l2Nat :
    IsConnected (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).normAttainmentSet := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀, lp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by
    simp [e₁, lp.norm_single]
  have hne0 : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨⟨e₀, 0, hne0⟩⟩
  have hid : ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 :=
    ContinuousLinearMap.norm_id
  have hmem₀ : e₀ ∈ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).normAttainmentSet := by
    simp [hid, he₀]
  have hmem₁ : e₁ ∈ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).normAttainmentSet := by
    simp [hid, he₁]
  have hne : e₁ ≠ e₀ := by
    intro heq
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) heq
    simp [e₀, e₁] at h0
  have hne_neg : e₁ ≠ -e₀ := by
    intro heq
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) heq
    simp [e₀, e₁] at h0
  exact isConnected_normAttainmentSet_of_one_lt_rank _
    ((one_lt_rank_normAttainmentSubspace_iff _).mpr ⟨e₀, hmem₀, e₁, hmem₁, hne, hne_neg⟩)

end Witnesses

end ContinuousLinearMap
