module

public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
public import TauCeti.Analysis.InnerProductSpace.Frame.Examples
public import TauCeti.Analysis.InnerProductSpace.Frame.Function
public import TauCeti.Analysis.InnerProductSpace.Frame.Map
public import TauCeti.Analysis.InnerProductSpace.Frame.Multiplicity
public import TauCeti.Analysis.InnerProductSpace.Frame.RankBound
public import TauCeti.Analysis.InnerProductSpace.Frame.Restriction

/-!
# Ball--Prodromou Quadratic Form Theorem on Parseval Cube Sections

Reusable geometry and spectral theory of symmetric cube sections cut out by Parseval frames in
real inner product spaces, culminating in the Ball--Prodromou quadratic form theorem:

- **Parseval cube sections** (`InnerProductSpace.cubeSectionSet`): for any family `u : ι → E` in a
  real inner product space `E`, `cubeSectionSet u = {w : E | ∀ j, |⟪w, u j⟫_ℝ| ≤ 1}` is closed,
  convex, origin-symmetric, and contains `0`. When `ι` is finite and `u` satisfies the Parseval
  identity `∀ x, ∑ j, ⟪x, u j⟫_ℝ • u j = x` (equivalently `TauCeti.frameOperator ℝ u = id`), the
  squared norm decomposes as `‖x‖ ^ 2 = ∑ j, ⟪x, u j⟫_ℝ ^ 2`, every frame vector has norm at most
  `1`, the closed unit ball lies inside `cubeSectionSet u`, every `w ∈ cubeSectionSet u` satisfies
  `‖w‖ ^ 2 ≤ Fintype.card ι`, and `cubeSectionSet u` is bounded (hence compact when `E` is
  finite-dimensional). Orthogonal projection onto any subspace `V` admitting an orthogonal
  projection preserves both the Parseval identity and membership in `cubeSectionSet`.
- **Active facet bound at norm-maximal quadratic maximizers**
  (`InnerProductSpace.exists_isMaxOn_cubeSectionSet_card_active_ge`): for any linear operator `R`
  on a finite-dimensional real inner product space `E` with `∀ x, 0 ≤ ⟪R x, x⟫_ℝ`, any maximizer of
  `w ↦ ‖w‖ ^ 2` among the global maximizers of `w ↦ ⟪R w, w⟫_ℝ` on `cubeSectionSet u` has at least
  `Module.finrank ℝ E` active constraints `|⟪w, u j⟫_ℝ| = 1`, and hence satisfies
  `(Module.finrank ℝ E : ℝ) ≤ ‖w‖ ^ 2`.
- **Ball--Prodromou theorem** (`InnerProductSpace.exists_mem_cubeSectionSet_trace_le_inner`,
  `InnerProductSpace.exists_abs_inner_le_one_and_trace_le_inner`,
  `InnerProductSpace.exists_mem_cubeSectionSet_trace_le_inner_of_isPositive`): for any finite
  Parseval frame `u` in a finite-dimensional real inner product space `E` and any symmetric
  positive semidefinite operator `Q : E →ₗ[ℝ] E`, there exists `w ∈ cubeSectionSet u` such that
  `LinearMap.trace ℝ E Q ≤ ⟪Q w, w⟫_ℝ`.
- **Tightness, non-basis Parseval frame, and hypothesis sharpness**
  (`InnerProductSpace.allOnesEuclidean`, `InnerProductSpace.mercedesBenzCubeFrame`,
  `InnerProductSpace.scaledSingleFrameFinOne`): tightness for `Q = LinearMap.id` on the standard
  cube in `EuclideanSpace ℝ (Fin d)`, a linearly dependent 3-vector Mercedes--Benz Parseval frame
  witness in `EuclideanSpace ℝ (Fin 2)`, and failure of the trace bound in
  `EuclideanSpace ℝ (Fin 1)` when the Parseval normalization is violated.

## Main declarations

- `InnerProductSpace.cubeSectionSet`, `InnerProductSpace.cubeSectionSet_def`,
  `InnerProductSpace.mem_cubeSectionSet_iff`, `InnerProductSpace.zero_mem_cubeSectionSet`,
  `InnerProductSpace.cubeSectionSet_nonempty`, `InnerProductSpace.neg_mem_cubeSectionSet`,
  `InnerProductSpace.neg_mem_cubeSectionSet_iff`, `InnerProductSpace.convex_cubeSectionSet`,
  `InnerProductSpace.isClosed_cubeSectionSet`.
- `InnerProductSpace.frameOperator_eq_id_iff_sum_inner_smul`,
  `InnerProductSpace.norm_sq_eq_sum_inner_sq_of_parseval`,
  `InnerProductSpace.norm_le_one_of_parseval`, `InnerProductSpace.closedBall_subset_cubeSectionSet`,
  `InnerProductSpace.norm_sq_le_card_of_mem_cubeSectionSet`,
  `InnerProductSpace.isBounded_cubeSectionSet`, `InnerProductSpace.isCompact_cubeSectionSet`,
  `InnerProductSpace.mem_cubeSectionSet_orthogonalProjectionOnto_iff`,
  `InnerProductSpace.sum_inner_smul_orthogonalProjectionOnto_of_parseval`.
- `InnerProductSpace.exists_isMaxOn_cubeSectionSet_card_active_ge`,
  `InnerProductSpace.exists_mem_cubeSectionSet_trace_le_inner`,
  `InnerProductSpace.exists_abs_inner_le_one_and_trace_le_inner`,
  `InnerProductSpace.exists_mem_cubeSectionSet_trace_le_inner_of_isPositive`.
- `InnerProductSpace.mem_cubeSectionSet_basisFun_iff`,
  `InnerProductSpace.inner_id_le_trace_of_mem_cubeSectionSet_basisFun`,
  `InnerProductSpace.allOnesEuclidean`,
  `InnerProductSpace.allOnesEuclidean_mem_cubeSectionSet_basisFun`,
  `InnerProductSpace.inner_id_allOnesEuclidean_eq_trace`,
  `InnerProductSpace.mercedesBenzCubeFrame`,
  `InnerProductSpace.sum_mercedesBenzCubeFrame_eq_zero`,
  `InnerProductSpace.not_linearIndependent_mercedesBenzCubeFrame`,
  `InnerProductSpace.sum_inner_smul_mercedesBenzCubeFrame`,
  `InnerProductSpace.frameOperator_mercedesBenzCubeFrame`,
  `InnerProductSpace.exists_mem_cubeSectionSet_mercedesBenzCubeFrame_trace_le_inner`,
  `InnerProductSpace.scaledSingleFrameFinOne`,
  `InnerProductSpace.frameOperator_scaledSingleFrameFinOne_ne_id`,
  `InnerProductSpace.inner_id_le_quarter_of_mem_cubeSectionSet_scaledSingleFrameFinOne`,
  `InnerProductSpace.not_exists_mem_cubeSectionSet_scaledSingleFrameFinOne_trace_le_inner`.

## References

* Lukas Liehr, Mitchell A. Taylor, Peiyang Yu, *Grothendieck's theorem for Bessel sequences*,
  arXiv:2608.12280 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace

namespace InnerProductSpace

/-! ### 1. Symmetric cube sections and Parseval frames -/

section General

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symmetric cube section `{w : E | ∀ j, |⟪w, u j⟫_ℝ| ≤ 1}` cut out in a real inner product
space `E` by an indexed family of vectors `u : ι → E`. -/
def cubeSectionSet (u : ι → E) : Set E := {w : E | ∀ j, |⟪w, u j⟫_ℝ| ≤ 1}

lemma cubeSectionSet_def (u : ι → E) : cubeSectionSet u = {w : E | ∀ j, |⟪w, u j⟫_ℝ| ≤ 1} := rfl

@[simp, grind =]
lemma mem_cubeSectionSet_iff {u : ι → E} {w : E} :
    w ∈ cubeSectionSet u ↔ ∀ j, |⟪w, u j⟫_ℝ| ≤ 1 := Iff.rfl

/-- The origin belongs to every symmetric cube section. -/
theorem zero_mem_cubeSectionSet (u : ι → E) : (0 : E) ∈ cubeSectionSet u := fun _ ↦ by simp

/-- Every symmetric cube section is nonempty. -/
theorem cubeSectionSet_nonempty (u : ι → E) : (cubeSectionSet u).Nonempty :=
  ⟨0, zero_mem_cubeSectionSet u⟩

/-- Symmetric cube sections are invariant under negation. -/
theorem neg_mem_cubeSectionSet {u : ι → E} {w : E} (hw : w ∈ cubeSectionSet u) :
    -w ∈ cubeSectionSet u := fun j ↦ by simpa only [inner_neg_left, abs_neg] using hw j

/-- Negation equivalence for membership in a symmetric cube section. -/
lemma neg_mem_cubeSectionSet_iff {u : ι → E} {w : E} :
    -w ∈ cubeSectionSet u ↔ w ∈ cubeSectionSet u :=
  ⟨fun h ↦ neg_neg w ▸ neg_mem_cubeSectionSet h, neg_mem_cubeSectionSet⟩

/-- Every symmetric cube section is convex. -/
theorem convex_cubeSectionSet (u : ι → E) : Convex ℝ (cubeSectionSet u) := by
  intro x hx y hy a b ha hb hab j
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  calc |a * ⟪x, u j⟫_ℝ + b * ⟪y, u j⟫_ℝ|
      ≤ |a * ⟪x, u j⟫_ℝ| + |b * ⟪y, u j⟫_ℝ| := abs_add_le _ _
    _ = a * |⟪x, u j⟫_ℝ| + b * |⟪y, u j⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
        (mul_le_mul_of_nonneg_left (hy j) hb)
    _ = 1 := by linarith

/-- Every symmetric cube section is closed. -/
theorem isClosed_cubeSectionSet (u : ι → E) : IsClosed (cubeSectionSet u) := by
  rw [show cubeSectionSet u = ⋂ j : ι, {w : E | |⟪w, u j⟫_ℝ| ≤ 1} by ext w; simp]
  exact isClosed_iInter fun _ ↦
    isClosed_le (continuous_id.inner continuous_const).abs continuous_const

/-- Orthogonal projection of a family onto a subspace `V` preserves membership in the symmetric
cube section for vectors in `V`. -/
theorem mem_cubeSectionSet_orthogonalProjectionOnto_iff (u : ι → E) (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (v : V) :
    v ∈ cubeSectionSet (fun j ↦ V.orthogonalProjectionOnto (u j)) ↔
      (v : E) ∈ cubeSectionSet u := by simp

end General

section Parseval

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Over `ℝ`, the frame operator of a finite family `u : ι → E` equals `LinearMap.id` if and only
if `∑ j, ⟪x, u j⟫_ℝ • u j = x` for every `x : E`. -/
theorem frameOperator_eq_id_iff_sum_inner_smul (u : ι → E) :
    TauCeti.frameOperator ℝ u = LinearMap.id ↔ ∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x := by
  rw [LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [TauCeti.frameOperator_apply, LinearMap.id_apply]
  exact Eq.congr_left (Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm])

/-- Parseval norm-square identity: if `∑ j, ⟪x, u j⟫_ℝ • u j = x` for all `x : E`, then
`‖x‖ ^ 2 = ∑ j, ⟪x, u j⟫_ℝ ^ 2`. -/
theorem norm_sq_eq_sum_inner_sq_of_parseval {u : ι → E}
    (hu : ∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x) (x : E) :
    ‖x‖ ^ 2 = ∑ j : ι, ⟪x, u j⟫_ℝ ^ 2 := by
  calc ‖x‖ ^ 2 = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
    _ = ⟪x, ∑ j : ι, ⟪x, u j⟫_ℝ • u j⟫_ℝ := by nth_rw 2 [← hu x]
    _ = ∑ j : ι, ⟪x, u j⟫_ℝ ^ 2 := by
        rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, sq]

/-- Every vector in a finite Parseval frame has Euclidean norm at most `1`. -/
theorem norm_le_one_of_parseval {u : ι → E}
    (hu : ∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x) (j : ι) :
    ‖u j‖ ≤ 1 := by
  have hsum := norm_sq_eq_sum_inner_sq_of_parseval hu (u j)
  have hle : ⟪u j, u j⟫_ℝ ^ 2 ≤ ∑ k : ι, ⟪u j, u k⟫_ℝ ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ ⟪u j, u k⟫_ℝ ^ 2) (fun k _ ↦ sq_nonneg _)
      (Finset.mem_univ j)
  rw [← hsum, real_inner_self_eq_norm_sq] at hle
  by_contra! hgt
  have hsq : 1 < ‖u j‖ ^ 2 := one_lt_pow₀ hgt two_ne_zero
  nlinarith

/-- For a finite Parseval frame `u`, the closed unit ball `Metric.closedBall 0 1` is contained in
`cubeSectionSet u`. -/
theorem closedBall_subset_cubeSectionSet {u : ι → E}
    (hu : ∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x) :
    Metric.closedBall (0 : E) 1 ⊆ cubeSectionSet u := by
  intro w hw j
  have hw_norm : ‖w‖ ≤ 1 := by simpa using hw
  calc |⟪w, u j⟫_ℝ| ≤ ‖w‖ * ‖u j‖ := abs_real_inner_le_norm w (u j)
    _ ≤ 1 * 1 := mul_le_mul hw_norm (norm_le_one_of_parseval hu j) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Every point `w` in the cube section of a finite Parseval frame `u : ι → E` satisfies
`‖w‖ ^ 2 ≤ Fintype.card ι`. -/
theorem norm_sq_le_card_of_mem_cubeSectionSet {u : ι → E}
    (hu : ∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x) {w : E} (hw : w ∈ cubeSectionSet u) :
    ‖w‖ ^ 2 ≤ Fintype.card ι := by
  rw [norm_sq_eq_sum_inner_sq_of_parseval hu w]
  calc ∑ j : ι, ⟪w, u j⟫_ℝ ^ 2
      ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hw j)
    _ = Fintype.card ι := by simp

/-- The symmetric cube section of a finite Parseval frame is bounded. -/
theorem isBounded_cubeSectionSet {u : ι → E}
    (hu : ∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x) :
    Bornology.IsBounded (cubeSectionSet u) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨√(Fintype.card ι), fun w hw ↦ ?_⟩
  exact Real.le_sqrt_of_sq_le (norm_sq_le_card_of_mem_cubeSectionSet hu hw)

/-- Orthogonal projection of a finite Parseval frame onto a subspace `V` admitting an orthogonal
projection yields a Parseval frame in `V`. -/
theorem sum_inner_smul_orthogonalProjectionOnto_of_parseval {u : ι → E}
    (hu : ∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x) (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (v : V) :
    ∑ j : ι, ⟪v, V.orthogonalProjectionOnto (u j)⟫_ℝ • V.orthogonalProjectionOnto (u j) = v := by
  have h := congrArg V.orthogonalProjectionOnto (hu (v : E))
  simpa only [map_sum, map_smul, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    V.orthogonalProjectionOnto_mem_subspace_eq_self] using h

end Parseval

section CompactCubeSection

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- In a finite-dimensional real inner product space, the cube section of a finite Parseval frame
is compact. -/
theorem isCompact_cubeSectionSet {u : ι → E}
    (hu : ∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x) :
    IsCompact (cubeSectionSet u) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_cubeSectionSet u) (isBounded_cubeSectionSet hu)

end CompactCubeSection

/-! ### 2. Active facet count and the Ball--Prodromou theorem -/

section BallProdromou

private lemma inner_apply_self_add_sub_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (R : E →ₗ[ℝ] E) (w z : E) (t : ℝ) :
    ⟪R (w + t • z), w + t • z⟫_ℝ + ⟪R (w - t • z), w - t • z⟫_ℝ =
      2 * ⟪R w, w⟫_ℝ + 2 * t ^ 2 * ⟪R z, z⟫_ℝ := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

private lemma norm_sq_add_sub_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w z : E) (t : ℝ) :
    ‖w + t • z‖ ^ 2 + ‖w - t • z‖ ^ 2 = 2 * ‖w‖ ^ 2 + 2 * t ^ 2 * ‖z‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_comm z w]
  ring

/-- Active-facet lemma for quadratic maximization on a Parseval cube section: if `E` is
finite-dimensional, `u : ι → E` is a finite Parseval frame, and `R : E →ₗ[ℝ] E` satisfies
`0 ≤ ⟪R x, x⟫_ℝ` for all `x : E`, then `x ↦ ⟪R x, x⟫_ℝ` attains its maximum on `cubeSectionSet u`
at a point `w` with at least `Module.finrank ℝ E` active constraints `|⟪w, u j⟫_ℝ| = 1`, and hence
`(Module.finrank ℝ E : ℝ) ≤ ‖w‖ ^ 2`. -/
theorem exists_isMaxOn_cubeSectionSet_card_active_ge
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {u : ι → E} (hu : ∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x)
    {R : E →ₗ[ℝ] E} (hR_nonneg : ∀ x : E, 0 ≤ ⟪R x, x⟫_ℝ) :
    ∃ w ∈ cubeSectionSet u,
      IsMaxOn (fun x ↦ ⟪R x, x⟫_ℝ) (cubeSectionSet u) w ∧
      Module.finrank ℝ E ≤ {j : ι | |⟪w, u j⟫_ℝ| = 1}.ncard ∧
      (Module.finrank ℝ E : ℝ) ≤ ‖w‖ ^ 2 := by
  classical
  have hK_compact : IsCompact (cubeSectionSet u) := isCompact_cubeSectionSet hu
  have hR_cont : Continuous (fun x : E ↦ ⟪R x, x⟫_ℝ) :=
    R.continuous_of_finiteDimensional.inner continuous_id
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ :=
    hK_compact.exists_isMaxOn (cubeSectionSet_nonempty u) hR_cont.continuousOn
  let M : ℝ := ⟪R w₀, w₀⟫_ℝ
  let S : Set E := cubeSectionSet u ∩ {x : E | ⟪R x, x⟫_ℝ = M}
  have hS_nonempty : S.Nonempty := ⟨w₀, hw₀_mem, rfl⟩
  have hS_compact : IsCompact S :=
    hK_compact.inter_right (isClosed_eq hR_cont continuous_const)
  obtain ⟨w, ⟨hw_K, hw_M⟩, hw_norm_max⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty (continuous_norm.pow 2).continuousOn
  have hw_max : IsMaxOn (fun x ↦ ⟪R x, x⟫_ℝ) (cubeSectionSet u) w := by
    rw [isMaxOn_iff] at hw₀_max ⊢
    intro x hx
    rw [hw_M]
    exact hw₀_max x hx
  let B : Finset ι := Finset.univ.filter fun j ↦ |⟪w, u j⟫_ℝ| = 1
  have hB_card : Module.finrank ℝ E ≤ B.card := by
    by_contra! hlt
    let W : Submodule ℝ E := Submodule.span ℝ ((B.image u : Finset E) : Set E)
    have hW_dim : Module.finrank ℝ W ≤ B.card := by
      refine (finrank_span_le_card (R := ℝ) ((B.image u : Finset E) : Set E)).trans ?_
      simpa only [Finset.toFinset_coe] using Finset.card_image_le
    have hW_orth_pos : 0 < Module.finrank ℝ Wᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal W
      omega
    have hW_orth_nontriv : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos hW_orth_pos
    obtain ⟨z₀, hz₀_ne⟩ := exists_ne (0 : Wᗮ)
    let z : E := z₀
    have hz_ne : z ≠ 0 := by
      intro h0
      exact hz₀_ne (Subtype.ext h0)
    have hz_orth : ∀ j ∈ B, ⟪z, u j⟫_ℝ = 0 := by
      intro j hj
      have huj : u j ∈ W :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem u hj))
      rw [real_inner_comm]
      exact (W.mem_orthogonal z).mp z₀.property (u j) huj
    let δ : ι → ℝ := fun j ↦ (1 - |⟪w, u j⟫_ℝ|) / (|⟪z, u j⟫_ℝ| + 1)
    have hδ_pos : ∀ j ∈ Finset.univ \ B, 0 < δ j := by
      intro j hj
      have hjB : j ∉ B := (Finset.mem_sdiff.mp hj).2
      have hne : |⟪w, u j⟫_ℝ| ≠ 1 := by
        simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hjB
      have hlt1 : |⟪w, u j⟫_ℝ| < 1 := lt_of_le_of_ne (hw_K j) hne
      exact div_pos (sub_pos.mpr hlt1) (by positivity)
    let T : Finset ℝ := insert 1 ((Finset.univ \ B).image δ)
    have hT_ne : T.Nonempty := Finset.insert_nonempty 1 _
    let t : ℝ := T.min' hT_ne
    have ht_pos : 0 < t := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr_img
      · exact zero_lt_one
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr_img
        exact hδ_pos j hj
    have hpert_mem : ∀ s : ℝ, |s| = t → w + s • z ∈ cubeSectionSet u := by
      intro s hs j
      by_cases hj : j ∈ B
      · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hz_orth j hj, mul_zero,
          add_zero]
        exact hw_K j
      · have hj_sdiff : j ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        have ht_le : t ≤ δ j :=
          Finset.min'_le T (δ j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ hj_sdiff))
        have hdenom_pos : 0 < |⟪z, u j⟫_ℝ| + 1 := by positivity
        have hmul : t * |⟪z, u j⟫_ℝ| ≤ 1 - |⟪w, u j⟫_ℝ| := by
          calc t * |⟪z, u j⟫_ℝ|
              ≤ t * (|⟪z, u j⟫_ℝ| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
            _ ≤ δ j * (|⟪z, u j⟫_ℝ| + 1) :=
                mul_le_mul_of_nonneg_right ht_le hdenom_pos.le
            _ = 1 - |⟪w, u j⟫_ℝ| := div_mul_cancel₀ _ hdenom_pos.ne'
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
        calc |⟪w, u j⟫_ℝ + s * ⟪z, u j⟫_ℝ|
            ≤ |⟪w, u j⟫_ℝ| + |s * ⟪z, u j⟫_ℝ| := abs_add_le _ _
          _ = |⟪w, u j⟫_ℝ| + t * |⟪z, u j⟫_ℝ| := by rw [abs_mul, hs]
          _ ≤ 1 := by linarith
    have hw_plus_K : w + t • z ∈ cubeSectionSet u := hpert_mem t (abs_of_pos ht_pos)
    have hw_minus_K : w - t • z ∈ cubeSectionSet u := by
      simpa only [sub_eq_add_neg, neg_smul] using
        hpert_mem (-t) (by rw [abs_neg, abs_of_pos ht_pos])
    have hR_plus_le : ⟪R (w + t • z), w + t • z⟫_ℝ ≤ M := hw₀_max hw_plus_K
    have hR_minus_le : ⟪R (w - t • z), w - t • z⟫_ℝ ≤ M := hw₀_max hw_minus_K
    have hR_sum : ⟪R (w + t • z), w + t • z⟫_ℝ + ⟪R (w - t • z), w - t • z⟫_ℝ =
        2 * M + 2 * t ^ 2 * ⟪R z, z⟫_ℝ := by
      rw [inner_apply_self_add_sub_smul, show ⟪R w, w⟫_ℝ = M from hw_M]
    have hR_z_nonneg : 0 ≤ 2 * t ^ 2 * ⟪R z, z⟫_ℝ :=
      mul_nonneg (by positivity) (hR_nonneg z)
    have hw_plus_S : w + t • z ∈ S :=
      ⟨hw_plus_K, show ⟪R (w + t • z), w + t • z⟫_ℝ = M by linarith⟩
    have hw_minus_S : w - t • z ∈ S :=
      ⟨hw_minus_K, show ⟪R (w - t • z), w - t • z⟫_ℝ = M by linarith⟩
    have hnorm_plus : ‖w + t • z‖ ^ 2 ≤ ‖w‖ ^ 2 := isMaxOn_iff.mp hw_norm_max _ hw_plus_S
    have hnorm_minus : ‖w - t • z‖ ^ 2 ≤ ‖w‖ ^ 2 := isMaxOn_iff.mp hw_norm_max _ hw_minus_S
    have hnorm_sum := norm_sq_add_sub_smul w z t
    have hz_pos : 0 < 2 * t ^ 2 * ‖z‖ ^ 2 := by
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      positivity
    linarith
  have hncard_eq : {j : ι | |⟪w, u j⟫_ℝ| = 1}.ncard = B.card := by
    rw [← Set.ncard_coe_finset B]
    congr 1
    ext j
    simp [B]
  have hnorm_ge : (Module.finrank ℝ E : ℝ) ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_eq_sum_inner_sq_of_parseval hu w]
    calc (Module.finrank ℝ E : ℝ)
        ≤ (B.card : ℝ) := by exact_mod_cast hB_card
      _ = ∑ _j ∈ B, (1 : ℝ) := by simp
      _ = ∑ j ∈ B, ⟪w, u j⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : |⟪w, u j⟫_ℝ| = 1 := (Finset.mem_filter.mp hj).2
          rw [← sq_abs, hj1, one_pow]
      _ ≤ ∑ j : ι, ⟪w, u j⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun j _ _ ↦ sq_nonneg _
  exact ⟨w, hw_K, hw_max, hncard_eq ▸ hB_card, hnorm_ge⟩

private lemma trace_eq_trace_restrict_orthogonal_span_singleton
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E →ₗ[ℝ] E} {e₀ : E} (hR_e₀ : R e₀ = 0)
    (hV : ∀ v ∈ (ℝ ∙ e₀)ᗮ, R v ∈ (ℝ ∙ e₀)ᗮ) :
    LinearMap.trace ℝ E R = LinearMap.trace ℝ (ℝ ∙ e₀)ᗮ (R.restrict hV) := by
  set K : Submodule ℝ E := ℝ ∙ e₀
  set V : Submodule ℝ E := Kᗮ
  have hK : ∀ x ∈ K, R x ∈ K := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hR_e₀, smul_zero]
    exact K.zero_mem
  have hK_zero : R.restrict hK = 0 := by
    ext ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [hR_e₀]
  let e : (K × V) ≃ₗ[ℝ] E := K.prodEquivOfIsCompl V K.isCompl_orthogonal
  have hconj : e.conj (LinearMap.prodMap (R.restrict hK) (R.restrict hV)) = R := by
    ext y
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := e.surjective y
    simp [e, LinearEquiv.conj_apply]
  conv_lhs => rw [← hconj]
  rw [LinearMap.trace_conj', LinearMap.trace_prodMap', hK_zero, map_zero, zero_add]

private lemma exists_mem_cubeSectionSet_trace_le_inner_aux :
    ∀ (d : ℕ) {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ {u : ι → E}, (∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x) →
      ∀ {Q : E →ₗ[ℝ] E}, Q.IsSymmetric → (∀ x : E, 0 ≤ ⟪Q x, x⟫_ℝ) →
      ∃ w ∈ cubeSectionSet u, LinearMap.trace ℝ E Q ≤ ⟪Q w, w⟫_ℝ
  | 0, ι, _, E, _, _, _, hd, u, _, Q, _, _ => by
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd
      refine ⟨0, zero_mem_cubeSectionSet u, ?_⟩
      simp [Subsingleton.elim Q 0]
  | m + 1, ι, _, E, _, _, _, hd, u, hu, Q, hQ_symm, hQ_nonneg => by
      let b : OrthonormalBasis (Fin (m + 1)) ℝ E := hQ_symm.eigenvectorBasis hd
      let μ : Fin (m + 1) → ℝ := hQ_symm.eigenvalues hd
      obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
      let lam : ℝ := μ i₀
      let e₀ : E := b i₀
      have he₀_norm : ‖e₀‖ = 1 := b.orthonormal.1 i₀
      have he₀_ne : e₀ ≠ 0 := b.orthonormal.ne_zero i₀
      have hQ_bi : ∀ i : Fin (m + 1), Q (b i) = μ i • b i := fun i ↦
        hQ_symm.apply_eigenvectorBasis hd i
      have hQ_e₀ : Q e₀ = lam • e₀ := hQ_bi i₀
      have hlam_nonneg : 0 ≤ lam := by
        have h0 := hQ_nonneg e₀
        rw [hQ_e₀, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀_norm,
          one_pow, mul_one] at h0
        exact h0
      let R : E →ₗ[ℝ] E := Q - lam • LinearMap.id
      have hR_symm : R.IsSymmetric := by
        intro x y
        simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        rw [hQ_symm x y]
      have hR_e₀ : R e₀ = 0 := by
        simp [R, hQ_e₀]
      have hR_bi : ∀ i : Fin (m + 1), R (b i) = (μ i - lam) • b i := by
        intro i
        simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hQ_bi i,
          sub_smul]
      have hR_nonneg : ∀ x : E, 0 ≤ ⟪R x, x⟫_ℝ := by
        intro x
        rw [← b.repr.inner_map_map (R x) x, PiLp.inner_apply]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hcoord : b.repr (R x) i = (μ i - lam) * b.repr x i := by
          rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
            ← hR_symm (b i) x, hR_bi i, inner_smul_left, RCLike.conj_to_real]
        rw [RCLike.inner_apply, RCLike.conj_to_real, hcoord]
        have hμ_ge : 0 ≤ μ i - lam := sub_nonneg.mpr (hi₀_min i (Finset.mem_univ i))
        have hsq : b.repr x i * ((μ i - lam) * b.repr x i) = (μ i - lam) * (b.repr x i) ^ 2 := by
          ring
        rw [hsq]
        exact mul_nonneg hμ_ge (sq_nonneg _)
      let V : Submodule ℝ E := (ℝ ∙ e₀)ᗮ
      have hdim_V : Module.finrank ℝ V = m := by
        have hspan : Module.finrank ℝ (ℝ ∙ e₀) = 1 := finrank_span_singleton he₀_ne
        have hadd : Module.finrank ℝ (ℝ ∙ e₀) + Module.finrank ℝ V = Module.finrank ℝ E :=
          Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₀)
        omega
      have hV_inv : ∀ v ∈ V, R v ∈ V := by
        intro v _
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hR_symm v e₀, hR_e₀,
          inner_zero_right]
      let R_V : V →ₗ[ℝ] V := R.restrict hV_inv
      have hRV_symm : R_V.IsSymmetric := fun x y ↦ hR_symm x y
      have hRV_nonneg : ∀ x : V, 0 ≤ ⟪R_V x, x⟫_ℝ := fun x ↦ hR_nonneg x
      have htrace_Q : LinearMap.trace ℝ E Q = LinearMap.trace ℝ V R_V + (m + 1 : ℝ) * lam := by
        have hQ_eq : Q = R + lam • LinearMap.id := by simp [R]
        rw [hQ_eq, map_add, map_smul, smul_eq_mul, LinearMap.trace_id, hd, Nat.cast_add,
          Nat.cast_one, trace_eq_trace_restrict_orthogonal_span_singleton hR_e₀ hV_inv]
        ring
      let u' : ι → V := fun j ↦ V.orthogonalProjectionOnto (u j)
      have hu' : ∀ v : V, ∑ j : ι, ⟪v, u' j⟫_ℝ • u' j = v :=
        sum_inner_smul_orthogonalProjectionOnto_of_parseval hu V
      obtain ⟨v₀, hv₀_mem, hv₀_tr⟩ :=
        exists_mem_cubeSectionSet_trace_le_inner_aux m hdim_V hu' hRV_symm hRV_nonneg
      have hv₀_mem_E : (v₀ : E) ∈ cubeSectionSet u :=
        (mem_cubeSectionSet_orthogonalProjectionOnto_iff u V v₀).mp hv₀_mem
      obtain ⟨w, hw_mem, hw_max, -, hw_norm_sq⟩ :=
        exists_isMaxOn_cubeSectionSet_card_active_ge hu hR_nonneg
      have hR_le : LinearMap.trace ℝ V R_V ≤ ⟪R w, w⟫_ℝ :=
        hv₀_tr.trans (isMaxOn_iff.mp hw_max (v₀ : E) hv₀_mem_E)
      have hw_norm_m : (m + 1 : ℝ) ≤ ‖w‖ ^ 2 := by
        simpa only [hd, Nat.cast_add, Nat.cast_one] using hw_norm_sq
      have hlam_mul : (m + 1 : ℝ) * lam ≤ ‖w‖ ^ 2 * lam :=
        mul_le_mul_of_nonneg_right hw_norm_m hlam_nonneg
      have hQ_w : ⟪Q w, w⟫_ℝ = ⟪R w, w⟫_ℝ + ‖w‖ ^ 2 * lam := by
        have hQw_eq : Q w = R w + lam • w := by simp [R]
        rw [hQw_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, mul_comm]
      refine ⟨w, hw_mem, ?_⟩
      linarith

/-- **Ball--Prodromou Theorem** on symmetric cube sections: in a finite-dimensional real inner
product space `E`, for any finite Parseval frame `u : ι → E` satisfying
`∀ x, ∑ j, ⟪x, u j⟫_ℝ • u j = x` and any symmetric positive semidefinite linear operator
`Q : E →ₗ[ℝ] E`, there exists `w ∈ cubeSectionSet u` such that
`LinearMap.trace ℝ E Q ≤ ⟪Q w, w⟫_ℝ`. -/
theorem exists_mem_cubeSectionSet_trace_le_inner
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {u : ι → E} (hu : ∀ x : E, ∑ j : ι, ⟪x, u j⟫_ℝ • u j = x)
    {Q : E →ₗ[ℝ] E} (hQ_symm : Q.IsSymmetric) (hQ_nonneg : ∀ x : E, 0 ≤ ⟪Q x, x⟫_ℝ) :
    ∃ w ∈ cubeSectionSet u, LinearMap.trace ℝ E Q ≤ ⟪Q w, w⟫_ℝ :=
  exists_mem_cubeSectionSet_trace_le_inner_aux (Module.finrank ℝ E) rfl hu hQ_symm hQ_nonneg

/-- **Ball--Prodromou Theorem** for `Fin N`-indexed Parseval frames in unpackaged form: in a
finite-dimensional real inner product space `E`, if `u : Fin N → E` satisfies
`∀ x, ∑ j, ⟪x, u j⟫_ℝ • u j = x` and `Q : E →ₗ[ℝ] E` is symmetric and positive semidefinite, then
there exists `w : E` such that `LinearMap.trace ℝ E Q ≤ ⟪Q w, w⟫_ℝ` and `|⟪w, u j⟫_ℝ| ≤ 1` for
all `j : Fin N`. -/
theorem exists_abs_inner_le_one_and_trace_le_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} {u : Fin N → E} (hu : ∀ x : E, ∑ j : Fin N, ⟪x, u j⟫_ℝ • u j = x)
    {Q : E →ₗ[ℝ] E} (hQ_symm : Q.IsSymmetric) (hQ_nonneg : ∀ x : E, 0 ≤ ⟪Q x, x⟫_ℝ) :
    ∃ w : E, LinearMap.trace ℝ E Q ≤ ⟪Q w, w⟫_ℝ ∧ ∀ j : Fin N, |⟪w, u j⟫_ℝ| ≤ 1 := by
  obtain ⟨w, hw_mem, hw_tr⟩ := exists_mem_cubeSectionSet_trace_le_inner hu hQ_symm hQ_nonneg
  exact ⟨w, hw_tr, hw_mem⟩

/-- **Ball--Prodromou Theorem** phrased via `TauCeti.frameOperator` and `LinearMap.IsPositive`:
if `TauCeti.frameOperator ℝ u = LinearMap.id` and `Q.IsPositive`, then there exists
`w ∈ cubeSectionSet u` such that `LinearMap.trace ℝ E Q ≤ ⟪Q w, w⟫_ℝ`. -/
theorem exists_mem_cubeSectionSet_trace_le_inner_of_isPositive
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {u : ι → E} (hu : TauCeti.frameOperator ℝ u = LinearMap.id)
    {Q : E →ₗ[ℝ] E} (hQ : Q.IsPositive) :
    ∃ w ∈ cubeSectionSet u, LinearMap.trace ℝ E Q ≤ ⟪Q w, w⟫_ℝ :=
  exists_mem_cubeSectionSet_trace_le_inner ((frameOperator_eq_id_iff_sum_inner_smul u).mp hu)
    hQ.isSymmetric hQ.inner_nonneg_left

end BallProdromou

/-! ### 3. Tightness, non-basis Parseval frame, and hypothesis sharpness -/

section Witnesses

/-- For the standard orthonormal basis of `EuclideanSpace ℝ (Fin d)`, `cubeSectionSet` is the
coordinate hypercube `[-1, 1]^d`. -/
@[grind =]
theorem mem_cubeSectionSet_basisFun_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ cubeSectionSet (EuclideanSpace.basisFun (Fin d) ℝ) ↔ ∀ j : Fin d, |w j| ≤ 1 := by
  rw [mem_cubeSectionSet_iff]
  refine forall_congr' fun j ↦ ?_
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul,
    RCLike.conj_to_real]

/-- Tightness upper bound on the standard cube: for `Q = LinearMap.id` on
`EuclideanSpace ℝ (Fin d)`, every `w ∈ cubeSectionSet (EuclideanSpace.basisFun (Fin d) ℝ)`
satisfies `⟪LinearMap.id w, w⟫_ℝ ≤ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) LinearMap.id`. -/
theorem inner_id_le_trace_of_mem_cubeSectionSet_basisFun {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ cubeSectionSet (EuclideanSpace.basisFun (Fin d) ℝ)) :
    ⟪(LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) w, w⟫_ℝ ≤
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) LinearMap.id := by
  have hparseval : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ j : Fin d, ⟪x, EuclideanSpace.basisFun (Fin d) ℝ j⟫_ℝ •
        EuclideanSpace.basisFun (Fin d) ℝ j = x :=
    (frameOperator_eq_id_iff_sum_inner_smul _).mp
      (OrthonormalBasis.frameOperator_eq_id (EuclideanSpace.basisFun (Fin d) ℝ))
  rw [LinearMap.id_apply, real_inner_self_eq_norm_sq, LinearMap.trace_id,
    finrank_euclideanSpace_fin]
  simpa using norm_sq_le_card_of_mem_cubeSectionSet hparseval hw

/-- The all-ones vertex `(1, …, 1)` in `EuclideanSpace ℝ (Fin d)`. -/
def allOnesEuclidean (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)

lemma allOnesEuclidean_def (d : ℕ) :
    allOnesEuclidean d = WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ) := rfl

@[simp, grind =]
lemma allOnesEuclidean_apply (d : ℕ) (j : Fin d) : allOnesEuclidean d j = 1 := rfl

/-- The all-ones vertex belongs to the standard cube section in `EuclideanSpace ℝ (Fin d)`. -/
theorem allOnesEuclidean_mem_cubeSectionSet_basisFun (d : ℕ) :
    allOnesEuclidean d ∈ cubeSectionSet (EuclideanSpace.basisFun (Fin d) ℝ) := by
  rw [mem_cubeSectionSet_basisFun_iff]; intro; simp

/-- The all-ones vertex attains exact equality `⟪LinearMap.id w, w⟫_ℝ = trace(LinearMap.id) = d`
in the Ball--Prodromou inequality on `EuclideanSpace ℝ (Fin d)`. -/
theorem inner_id_allOnesEuclidean_eq_trace (d : ℕ) :
    ⟪(LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
        (allOnesEuclidean d), allOnesEuclidean d⟫_ℝ =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) LinearMap.id := by
  rw [LinearMap.id_apply, PiLp.inner_apply, LinearMap.trace_id, finrank_euclideanSpace_fin]; simp

/-- The 3-element equiangular Mercedes--Benz Parseval frame in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mercedesBenzCubeFrame : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![√(2 / 3), 0]
  | 1 => WithLp.toLp 2 ![-√(2 / 3) / 2, √2 / 2]
  | 2 => WithLp.toLp 2 ![-√(2 / 3) / 2, -(√2 / 2)]

@[simp, grind =]
lemma mercedesBenzCubeFrame_zero : mercedesBenzCubeFrame 0 = WithLp.toLp 2 ![√(2 / 3), 0] := rfl

@[simp, grind =]
lemma mercedesBenzCubeFrame_one :
    mercedesBenzCubeFrame 1 = WithLp.toLp 2 ![-√(2 / 3) / 2, √2 / 2] := rfl

@[simp, grind =]
lemma mercedesBenzCubeFrame_two :
    mercedesBenzCubeFrame 2 = WithLp.toLp 2 ![-√(2 / 3) / 2, -(√2 / 2)] := rfl

/-- The three vectors of the Mercedes--Benz frame sum to zero. -/
theorem sum_mercedesBenzCubeFrame_eq_zero : ∑ j : Fin 3, mercedesBenzCubeFrame j = 0 := by
  ext i; fin_cases i
  · simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.zero_apply, mercedesBenzCubeFrame_zero,
      mercedesBenzCubeFrame_one, mercedesBenzCubeFrame_two, Fin.zero_eta,
      Matrix.cons_val_zero]; ring
  · simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.zero_apply, mercedesBenzCubeFrame_zero,
      mercedesBenzCubeFrame_one, mercedesBenzCubeFrame_two, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]; ring

/-- The Mercedes--Benz frame in `EuclideanSpace ℝ (Fin 2)` is linearly dependent. -/
theorem not_linearIndependent_mercedesBenzCubeFrame :
    ¬ LinearIndependent ℝ mercedesBenzCubeFrame := by
  intro hli
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard; omega

/-- The Mercedes--Benz frame satisfies the Parseval reconstruction identity in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem sum_inner_smul_mercedesBenzCubeFrame (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 3, ⟪x, mercedesBenzCubeFrame j⟫_ℝ • mercedesBenzCubeFrame j = x := by
  have h23 : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by positivity)
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  ext i
  fin_cases i
  · simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
      mercedesBenzCubeFrame_zero, mercedesBenzCubeFrame_one, mercedesBenzCubeFrame_two,
      PiLp.toLp_apply, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (3 / 2 * x 0) * h23
  · simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
      mercedesBenzCubeFrame_zero, mercedesBenzCubeFrame_one, mercedesBenzCubeFrame_two,
      PiLp.toLp_apply, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (x 1 / 2) * h2

/-- The frame operator of `mercedesBenzCubeFrame` is the identity on
`EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem frameOperator_mercedesBenzCubeFrame :
    TauCeti.frameOperator ℝ mercedesBenzCubeFrame = LinearMap.id :=
  (frameOperator_eq_id_iff_sum_inner_smul mercedesBenzCubeFrame).mpr
    sum_inner_smul_mercedesBenzCubeFrame

/-- Non-vacuity witness on a non-basis Parseval frame: for every symmetric positive semidefinite
operator `Q` on `EuclideanSpace ℝ (Fin 2)`, the regular hexagonal cube section
`cubeSectionSet mercedesBenzCubeFrame` contains a vector `w` with `trace Q ≤ ⟪Q w, w⟫_ℝ`. -/
theorem exists_mem_cubeSectionSet_mercedesBenzCubeFrame_trace_le_inner
    {Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)} (hQ_symm : Q.IsSymmetric)
    (hQ_nonneg : ∀ x, 0 ≤ ⟪Q x, x⟫_ℝ) :
    ∃ w ∈ cubeSectionSet mercedesBenzCubeFrame,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) Q ≤ ⟪Q w, w⟫_ℝ :=
  exists_mem_cubeSectionSet_trace_le_inner sum_inner_smul_mercedesBenzCubeFrame hQ_symm hQ_nonneg

/-- Single-vector non-Parseval family `j ↦ 2 • e₀` in `EuclideanSpace ℝ (Fin 1)` witnessing the
necessity of the Parseval normalization in the Ball--Prodromou theorem. -/
noncomputable def scaledSingleFrameFinOne : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)

lemma scaledSingleFrameFinOne_def :
    scaledSingleFrameFinOne = fun _ : Fin 1 ↦ (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := rfl

@[simp, grind =]
lemma scaledSingleFrameFinOne_apply (j : Fin 1) :
    scaledSingleFrameFinOne j = (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := rfl

/-- The family `scaledSingleFrameFinOne` violates the Parseval condition
`TauCeti.frameOperator ℝ u = LinearMap.id`. -/
theorem frameOperator_scaledSingleFrameFinOne_ne_id :
    TauCeti.frameOperator ℝ scaledSingleFrameFinOne ≠ LinearMap.id := by
  intro h
  have h1 := LinearMap.ext_iff.mp h (EuclideanSpace.single 0 (1 : ℝ))
  have h10 := congrArg (fun v ↦ ⟪v, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ) h1
  simp only [TauCeti.frameOperator_apply, Fin.sum_univ_one, scaledSingleFrameFinOne_apply,
    inner_smul_left, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul,
    LinearMap.id_apply] at h10
  norm_num at h10

/-- Every vector in `cubeSectionSet scaledSingleFrameFinOne` satisfies `⟪id w, w⟫_ℝ ≤ 1 / 4`. -/
theorem inner_id_le_quarter_of_mem_cubeSectionSet_scaledSingleFrameFinOne
    {w : EuclideanSpace ℝ (Fin 1)} (hw : w ∈ cubeSectionSet scaledSingleFrameFinOne) :
    ⟪(LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) w, w⟫_ℝ ≤ 1 / 4 := by
  have hw0 : |⟪w, scaledSingleFrameFinOne 0⟫_ℝ| ≤ 1 := hw 0
  simp only [scaledSingleFrameFinOne_apply, inner_smul_right, EuclideanSpace.inner_single_right,
    one_mul, RCLike.conj_to_real, abs_mul, Nat.abs_ofNat] at hw0
  rw [LinearMap.id_apply, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
    RCLike.conj_to_real]
  have habs : |w 0| ≤ 1 / 2 := by linarith
  have hsq : |w 0| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq
  nlinarith

/-- Sharpness of the Parseval hypothesis: for `scaledSingleFrameFinOne` and the positive operator
`Q = LinearMap.id` on `EuclideanSpace ℝ (Fin 1)`, no `w ∈ cubeSectionSet scaledSingleFrameFinOne`
achieves `trace(LinearMap.id) ≤ ⟪LinearMap.id w, w⟫_ℝ`. -/
theorem not_exists_mem_cubeSectionSet_scaledSingleFrameFinOne_trace_le_inner :
    ¬ ∃ w ∈ cubeSectionSet scaledSingleFrameFinOne,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 1)) LinearMap.id ≤
        ⟪(LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) w, w⟫_ℝ := by
  rintro ⟨w, hw_mem, hw_tr⟩
  have hle := inner_id_le_quarter_of_mem_cubeSectionSet_scaledSingleFrameFinOne hw_mem
  rw [LinearMap.trace_id, finrank_euclideanSpace_fin, Nat.cast_one] at hw_tr
  linarith

end Witnesses

end InnerProductSpace
