module

public import PaperLib.Geometry.Convex.MixedVolume.SimplePolytopeCone
public import PaperLib.Geometry.Convex.SupportFunction

import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Simultaneous Simple Polytope Approximation of Convex Bodies

Simultaneous Hausdorff approximation of finite families of convex bodies in
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) by simple convex polytopes belonging to the open support-vector
cone of a single combinatorial type (`Convex.SimplePolytopeType`), following Schneider
(*Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., §2.4).

## Main declarations

- `Convex.exists_simplePolytopeType_cone_nonempty`: every positive dimension `1 ≤ n` admits a
  `Convex.SimplePolytopeType` with nonempty realization cone.
- `Convex.exists_simplePolytopeType_approx`: for `1 ≤ n`, any finite family
  `K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))`, and `0 < ε`, there exists a simple polytope
  type `T : Convex.SimplePolytopeType n N` and support vectors `h : Fin m → Fin N → ℝ` in `T.cone`
  approximating each `K r` within Hausdorff distance `ε`.
- `Convex.exists_simplePolytopeType_approx_closedBall_fin_two`: `[Nontrivial]` concrete witness
  approximating the closed unit disk `ConvexBody.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)`
  within Hausdorff distance `1`.
-/

public section

noncomputable section

open Set Finset Filter Module
open scoped RealInnerProductSpace Pointwise Topology NNReal

namespace Convex

private abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Polytope approximation and Minkowski summands -/

section PolytopeApprox

private lemma exists_polytope_dist_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ConvexBody E, IsPolytope (P : Set E) ∧ dist K P < ε := by
  obtain ⟨t, ht_cov⟩ := K.isCompact.elim_nhds_subcover'
    (fun x _ ↦ Metric.ball x (ε / 2)) fun x _ ↦ Metric.ball_mem_nhds x (half_pos hε)
  obtain ⟨x₀, hx₀⟩ := K.nonempty; classical
  let S : Finset E := insert x₀ (t.image Subtype.val)
  have hS_sub : (S : Set E) ⊆ (K : Set E) := fun y hy ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
    · exact hx₀
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy'; exact z.property
  have hS_ne : (S : Set E).Nonempty := ⟨x₀, Finset.mem_coe.mpr (Finset.mem_insert_self x₀ _)⟩
  have hpoly : IsPolytope (convexHull ℝ (S : Set E)) := ⟨S, rfl⟩
  refine ⟨⟨convexHull ℝ (S : Set E), convex_convexHull ℝ _, hpoly.isCompact, hS_ne.convexHull⟩,
    hpoly, ?_⟩
  rw [← ConvexBody.hausdorffDist_coe]
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_
    fun y hy ↦ ⟨y, convexHull_min hS_sub K.convex hy, by simp [(half_pos hε).le]⟩) (half_lt_self hε)
  intro x hx; obtain ⟨y, hy_t, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
  exact ⟨y.val, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem Subtype.val hy_t))), (Metric.mem_ball.mp hxy).le⟩

private def crossPolytopeBody {n : ℕ} (hn : 1 ≤ n) : ConvexBody (En n) :=
  ⟨convexHull ℝ (crossPolytopeVertices n : Set (En n)), convex_convexHull ℝ _,
    (crossPolytopeVertices n).finite_toSet.isCompact_convexHull ℝ,
    ⟨0, interior_subset (zero_mem_interior_convexHull_crossPolytopeVertices hn)⟩⟩

private lemma isPolytope_crossPolytopeBody {n : ℕ} (hn : 1 ≤ n) :
    IsPolytope (crossPolytopeBody hn : Set (En n)) := ⟨crossPolytopeVertices n, rfl⟩

private lemma nonempty_interior_crossPolytopeBody {n : ℕ} (hn : 1 ≤ n) :
    (interior (crossPolytopeBody hn : Set (En n))).Nonempty :=
  ⟨0, zero_mem_interior_convexHull_crossPolytopeVertices hn⟩

private lemma isPolytope_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → ConvexBody E)
    (hf : ∀ i ∈ s, IsPolytope (f i : Set E)) :
    IsPolytope ((∑ i ∈ s, f i : ConvexBody E) : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isPolytope_singleton (0 : E)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ConvexBody.coe_add]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma innerSupportFun_add_apply {n : ℕ} (A B : ConvexBody (En n)) (u : En n) :
    (A + B).innerSupportFun u = A.innerSupportFun u + B.innerSupportFun u := by
  simp_rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add]

private lemma innerSupportFun_smul_apply {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (A : ConvexBody (En n))
    (u : En n) : (c • A).innerSupportFun u = c * A.innerSupportFun u := by
  simp_rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.supportFun_smul_eq_mul_of_nonneg hc]

private lemma dist_add_smul_le {n : ℕ} (A B : ConvexBody (En n)) {η : ℝ} (hη : 0 ≤ η)
    {R : ℝ} (hR : 0 ≤ R) (hB : ∀ x ∈ B, ‖x‖ ≤ R) : dist A (A + η • B) ≤ η * R := by
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩; dsimp only
  let u : En n := (InnerProductSpace.toDual ℝ (En n)).symm f
  have hu : ‖u‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ f).trans_le (mem_closedBall_zero_iff.mp hf)
  have hf_eq (C : ConvexBody (En n)) : C.supportFun f = C.innerSupportFun u := by
    rw [C.innerSupportFun_eq_supportFun_toDual u, LinearIsometryEquiv.apply_symm_apply]
  rw [hf_eq A, hf_eq (A + η • B), innerSupportFun_add_apply, innerSupportFun_smul_apply hη,
    show A.innerSupportFun u - (A.innerSupportFun u + η * B.innerSupportFun u) =
      -(η * B.innerSupportFun u) by ring, abs_neg, abs_mul, abs_of_nonneg hη]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) hη
  obtain ⟨y₀, hy₀⟩ := B.nonempty
  have hbd (y : En n) (hy : y ∈ B) : |⟪y, u⟫| ≤ R := (abs_real_inner_le_norm y u).trans
    ((mul_le_mul (hB y hy) hu (norm_nonneg u) hR).trans_eq (mul_one R))
  exact ⟨by linarith [neg_abs_le ⟪y₀, u⟫, hbd y₀ hy₀, B.inner_le_innerSupportFun u hy₀],
    B.innerSupportFun_le_iff.mpr fun y hy ↦ (le_abs_self _).trans (hbd y hy)⟩

private def supportFaceDir {n : ℕ} (A : ConvexBody (En n)) (u : En n) : Set (En n) :=
  {x ∈ (A : Set (En n)) | ⟪x, u⟫ = A.innerSupportFun u}

private lemma supportFaceDir_nonempty {n : ℕ} (A : ConvexBody (En n)) (u : En n) :
    (supportFaceDir A u).Nonempty :=
  let ⟨x, hx, hxu⟩ := A.exists_mem_inner_eq_innerSupportFun u; ⟨x, hx, hxu⟩

private lemma supportFaceDir_add {n : ℕ} (A B : ConvexBody (En n)) (u : En n) :
    supportFaceDir (A + B) u = supportFaceDir A u + supportFaceDir B u := by
  ext z; simp only [supportFaceDir, mem_ofPred_eq, ConvexBody.coe_add, innerSupportFun_add_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hsum⟩; rw [inner_add_left] at hsum
    exact ⟨x, ⟨hx, by linarith [A.inner_le_innerSupportFun u hx, B.inner_le_innerSupportFun u hy]⟩,
      y, ⟨hy, by linarith [A.inner_le_innerSupportFun u hx, B.inner_le_innerSupportFun u hy]⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxu⟩, y, ⟨hy, hyu⟩, rfl⟩
    exact ⟨Set.add_mem_add hx hy, by rw [inner_add_left, hxu, hyu]⟩

private lemma supportFaceDir_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (A : ConvexBody (En n)) (u : En n) :
    supportFaceDir (c • A) u = c • supportFaceDir A u := by
  ext z; simp only [supportFaceDir, mem_ofPred_eq, ConvexBody.coe_smul,
    innerSupportFun_smul_apply hc.le, Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne',
    real_inner_smul_left]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by rw [h, inv_mul_cancel_left₀ hc.ne'],
    fun h ↦ by rw [← h, mul_inv_cancel_left₀ hc.ne']⟩

private lemma supportFaceDir_summand_mono {n : ℕ} {A R Q : ConvexBody (En n)} (hQ : Q = A + R)
    {v₁ v₂ : En n} (h : supportFaceDir Q v₁ ⊆ supportFaceDir Q v₂) :
    supportFaceDir A v₁ ⊆ supportFaceDir A v₂ := fun x hx ↦ by
  obtain ⟨y, hy⟩ := supportFaceDir_nonempty R v₁
  have hxy : x + y ∈ supportFaceDir Q v₂ := h (by
    rw [hQ, supportFaceDir_add]; exact Set.add_mem_add hx hy)
  rw [hQ, supportFaceDir_add] at hxy
  obtain ⟨x', hx', y', hy', heq⟩ := hxy
  have h1 : ⟪x + y, v₂⟫ = A.innerSupportFun v₂ + R.innerSupportFun v₂ := by
    rw [← heq, inner_add_left, hx'.2, hy'.2]
  rw [inner_add_left] at h1
  exact ⟨hx.1, by linarith [A.inner_le_innerSupportFun v₂ hx.1, R.inner_le_innerSupportFun v₂ hy.1]⟩

private lemma supportFaceDir_congr_of_summand {n : ℕ} {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q) {u w : En n}
    (huw : supportFaceDir Q u = supportFaceDir Q w) : supportFaceDir P u = supportFaceDir P w := by
  have hA := Subset.antisymm (supportFaceDir_summand_mono hQ huw.subset)
    (supportFaceDir_summand_mono hQ huw.symm.subset)
  rw [hP, supportFaceDir_add, supportFaceDir_add, supportFaceDir_smul hη, supportFaceDir_smul hη,
    hA, huw]

private lemma supportFaceDir_inter_eq_add {n : ℕ} (A : ConvexBody (En n)) {u₁ u₂ : En n}
    (hne : (supportFaceDir A u₁ ∩ supportFaceDir A u₂).Nonempty) :
    supportFaceDir A u₁ ∩ supportFaceDir A u₂ = supportFaceDir A (u₁ + u₂) := by
  obtain ⟨z₀, hz₀₁, hz₀₂⟩ := hne
  have hsupp_eq : A.innerSupportFun (u₁ + u₂) = A.innerSupportFun u₁ + A.innerSupportFun u₂ :=
    le_antisymm (A.innerSupportFun_le_iff.mpr fun x hx ↦ by
      rw [inner_add_right]
      exact add_le_add (A.inner_le_innerSupportFun u₁ hx) (A.inner_le_innerSupportFun u₂ hx))
      (by have := A.inner_le_innerSupportFun (u₁ + u₂) hz₀₁.1
          rwa [inner_add_right, hz₀₁.2, hz₀₂.2] at this)
  ext x; simp only [Set.mem_inter_iff, supportFaceDir, mem_ofPred_eq, hsupp_eq, inner_add_right]
  exact ⟨fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, _⟩ ↦
    ⟨⟨hx, by linarith [A.inner_le_innerSupportFun u₁ hx, A.inner_le_innerSupportFun u₂ hx]⟩,
     ⟨hx, by linarith [A.inner_le_innerSupportFun u₁ hx, A.inner_le_innerSupportFun u₂ hx]⟩⟩⟩

private lemma vectorSpan_add {n : ℕ} {S T : Set (En n)} (hS : S.Nonempty) (hT : T.Nonempty) :
    vectorSpan ℝ (S + T) = vectorSpan ℝ S ⊔ vectorSpan ℝ T := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨s₁, hs₁, t₁, ht₁, rfl⟩, _, ⟨s₂, hs₂, t₂, ht₂, rfl⟩, rfl⟩
    change (s₁ + t₁) - (s₂ + t₂) ∈ vectorSpan ℝ S ⊔ vectorSpan ℝ T
    rw [show (s₁ + t₁) - (s₂ + t₂) = (s₁ - s₂) + (t₁ - t₂) by abel]
    exact Submodule.add_mem_sup (vsub_mem_vectorSpan ℝ hs₁ hs₂) (vsub_mem_vectorSpan ℝ ht₁ ht₂)
  · obtain ⟨t₀, ht₀⟩ := hT; rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩; change s₁ - s₂ ∈ vectorSpan ℝ (S + T)
    rw [show s₁ - s₂ = (s₁ + t₀) - (s₂ + t₀) by abel]
    exact vsub_mem_vectorSpan ℝ (Set.add_mem_add hs₁ ht₀) (Set.add_mem_add hs₂ ht₀)
  · obtain ⟨s₀, hs₀⟩ := hS; rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩; change t₁ - t₂ ∈ vectorSpan ℝ (S + T)
    rw [show t₁ - t₂ = (s₀ + t₁) - (s₀ + t₂) by abel]
    exact vsub_mem_vectorSpan ℝ (Set.add_mem_add hs₀ ht₁) (Set.add_mem_add hs₀ ht₂)

private lemma vectorSpan_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (S : Set (En n)) :
    vectorSpan ℝ (c • S) = vectorSpan ℝ S := by
  refine le_antisymm ?_ ?_ <;> rw [vectorSpan_def, Submodule.span_le]
  · rintro _ ⟨_, ⟨s₁, hs₁, rfl⟩, _, ⟨s₂, hs₂, rfl⟩, rfl⟩
    change c • s₁ - c • s₂ ∈ vectorSpan ℝ S; rw [← smul_sub]
    exact (vectorSpan ℝ S).smul_mem c (vsub_mem_vectorSpan ℝ hs₁ hs₂)
  · rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    have hmem : c • s₁ - c • s₂ ∈ vectorSpan ℝ (c • S) :=
      vsub_mem_vectorSpan ℝ (Set.smul_mem_smul_set hs₁) (Set.smul_mem_smul_set hs₂)
    rw [← smul_sub] at hmem
    simpa [inv_smul_smul₀ hc] using (vectorSpan ℝ (c • S)).smul_mem c⁻¹ hmem

private lemma vectorSpan_supportFaceDir_eq {n : ℕ} {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q) (u : En n) :
    vectorSpan ℝ (supportFaceDir P u) = vectorSpan ℝ (supportFaceDir Q u) := by
  have hQ_span : vectorSpan ℝ (supportFaceDir Q u) =
      vectorSpan ℝ (supportFaceDir A u) ⊔ vectorSpan ℝ (supportFaceDir R u) := by
    rw [hQ, supportFaceDir_add]
    exact vectorSpan_add (supportFaceDir_nonempty A u) (supportFaceDir_nonempty R u)
  rw [hP, supportFaceDir_add, vectorSpan_add (supportFaceDir_nonempty A u)
    (supportFaceDir_nonempty (η • Q) u), supportFaceDir_smul hη, vectorSpan_smul hη.ne']
  exact sup_eq_right.mpr (hQ_span ▸ le_sup_left)

end PolytopeApprox

/-! ### Section 2: Proper faces of a full-dimensional polytope and flag omnitruncation type -/

section ProperFaces

private lemma isFace_supportFaceDir {n : ℕ} (A : ConvexBody (En n)) (u : En n) :
    IsFace (A : Set (En n)) (supportFaceDir A u) := fun _ ↦ by
  refine ⟨InnerProductSpace.toDual ℝ (En n) u, ?_⟩
  ext x; simp only [supportFaceDir, mem_ofPred_eq, InnerProductSpace.toDual_apply_apply]
  refine and_congr_right fun hxA ↦ ⟨fun hxu y hyA ↦ ?_, fun hmax ↦ ?_⟩
  · change ⟪u, y⟫ ≤ ⟪u, x⟫
    rw [real_inner_comm y u, real_inner_comm x u, hxu]; exact A.inner_le_innerSupportFun u hyA
  · obtain ⟨z, hzA, hzu⟩ := A.exists_mem_inner_eq_innerSupportFun u
    have h1 : ⟪u, z⟫ ≤ ⟪u, x⟫ := hmax z hzA
    rw [real_inner_comm z u, real_inner_comm x u] at h1
    linarith [A.inner_le_innerSupportFun u hxA]

private lemma exists_unit_normal_supportFaceDir_eq {n : ℕ} {Q : ConvexBody (En n)}
    {F : Set (En n)} (hF : IsFace (Q : Set (En n)) F) (hFne : F.Nonempty)
    (hFP : F ≠ (Q : Set (En n))) : ∃ u : En n, ‖u‖ = 1 ∧ F = supportFaceDir Q u := by
  obtain ⟨l, hl⟩ := hF hFne
  have hl_ne : l ≠ 0 := by rintro rfl; exact hFP (by rw [hl]; ext; simp)
  let w : En n := (InnerProductSpace.toDual ℝ (En n)).symm l
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ hl_ne
    ((InnerProductSpace.toDual ℝ (En n)).symm.injective (h0.trans (map_zero _).symm))
  let u : En n := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hl_apply (x : En n) : l x = ‖w‖ * ⟪x, u⟫ := by
    have h1 : l x = ⟪w, x⟫ := by
      rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [h1, real_inner_comm, show u = ‖w‖⁻¹ • w from rfl, real_inner_smul_right,
      mul_inv_cancel_left₀ hw_pos.ne']
  refine ⟨u, hu_norm, ?_⟩
  rw [hl]; ext x; simp only [supportFaceDir, mem_ofPred_eq]
  refine and_congr_right fun hxQ ↦ ⟨fun hmax ↦ ?_, fun hxu y hyQ ↦ ?_⟩
  · obtain ⟨z, hzQ, hzu⟩ := Q.exists_mem_inner_eq_innerSupportFun u
    have h1 := hmax z hzQ; rw [hl_apply z, hl_apply x] at h1
    linarith [le_of_mul_le_mul_left h1 hw_pos, Q.inner_le_innerSupportFun u hxQ]
  · rw [hl_apply y, hl_apply x, hxu]
    exact mul_le_mul_of_nonneg_left (Q.inner_le_innerSupportFun u hyQ) hw_pos.le

private lemma affineDim_eq_finrank_of_interior_nonempty {n : ℕ} {S : Set (En n)}
    (hint : (interior S).Nonempty) : affineDim S = n := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  refine le_antisymm ((Submodule.finrank_le _).trans_eq
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))) ?_
  have h1 := affineDim_mono ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)
  rwa [affineDim_closedBall_eq_finrank x₀ (half_pos hr), finrank_euclideanSpace_fin] at h1

private lemma affineDim_lt_of_proper_face {n : ℕ} {P F : Set (En n)} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) : affineDim F < affineDim P := by
  obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hP hF hFne hFP
  have hle := affineDim_mono hFH; have := hH.2.2.2; omega

private def properFacesFinset {n : ℕ} {Q : ConvexBody (En n)} (hQ : IsPolytope (Q : Set (En n))) :
    Finset (Set (En n)) := by
  classical exact hQ.finite_faces.toFinset.filter fun F ↦ F.Nonempty ∧ F ≠ (Q : Set (En n))

private lemma mem_properFacesFinset_iff {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) {F : Set (En n)} :
    F ∈ properFacesFinset hQ ↔ IsFace (Q : Set (En n)) F ∧ F.Nonempty ∧ F ≠ (Q : Set (En n)) := by
  classical simp [properFacesFinset]

private lemma affineDim_lt_of_mem_properFacesFinset {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) (hint : (interior (Q : Set (En n))).Nonempty)
    {F : Set (En n)} (hF : F ∈ properFacesFinset hQ) : affineDim F < n := by
  obtain ⟨hface, hne, hneq⟩ := (mem_properFacesFinset_iff hQ).mp hF
  simpa [affineDim_eq_finrank_of_interior_nonempty hint] using
    affineDim_lt_of_proper_face hQ hface hne hneq

private def faceOfIdx {n : ℕ} {Q : ConvexBody (En n)} (hQ : IsPolytope (Q : Set (En n)))
    (i : Fin (properFacesFinset hQ).card) : Set (En n) :=
  ((properFacesFinset hQ).equivFin.symm i).val

private lemma faceOfIdx_injective {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) : Function.Injective (faceOfIdx hQ) :=
  Subtype.val_injective.comp (properFacesFinset hQ).equivFin.symm.injective

private lemma faceOfIdx_mem {n : ℕ} {Q : ConvexBody (En n)} (hQ : IsPolytope (Q : Set (En n)))
    (i : Fin (properFacesFinset hQ).card) : IsFace (Q : Set (En n)) (faceOfIdx hQ i) ∧
      (faceOfIdx hQ i).Nonempty ∧ faceOfIdx hQ i ≠ (Q : Set (En n)) :=
  (mem_properFacesFinset_iff hQ).mp ((properFacesFinset hQ).equivFin.symm i).property

private lemma exists_idx_of_properFace {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) {F : Set (En n)} (hF : IsFace (Q : Set (En n)) F)
    (hFne : F.Nonempty) (hFP : F ≠ (Q : Set (En n))) :
    ∃ i : Fin (properFacesFinset hQ).card, faceOfIdx hQ i = F :=
  ⟨(properFacesFinset hQ).equivFin ⟨F, (mem_properFacesFinset_iff hQ).mpr ⟨hF, hFne, hFP⟩⟩,
    by simp [faceOfIdx]⟩

private def faceNormal {n : ℕ} {Q : ConvexBody (En n)} (hQ : IsPolytope (Q : Set (En n)))
    (i : Fin (properFacesFinset hQ).card) : En n :=
  (exists_unit_normal_supportFaceDir_eq (faceOfIdx_mem hQ i).1
    (faceOfIdx_mem hQ i).2.1 (faceOfIdx_mem hQ i).2.2).choose

private lemma norm_faceNormal {n : ℕ} {Q : ConvexBody (En n)} (hQ : IsPolytope (Q : Set (En n)))
    (i : Fin (properFacesFinset hQ).card) : ‖faceNormal hQ i‖ = 1 :=
  (exists_unit_normal_supportFaceDir_eq (faceOfIdx_mem hQ i).1
    (faceOfIdx_mem hQ i).2.1 (faceOfIdx_mem hQ i).2.2).choose_spec.1

private lemma faceOfIdx_eq_supportFaceDir {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) (i : Fin (properFacesFinset hQ).card) :
    faceOfIdx hQ i = supportFaceDir Q (faceNormal hQ i) :=
  (exists_unit_normal_supportFaceDir_eq (faceOfIdx_mem hQ i).1
    (faceOfIdx_mem hQ i).2.1 (faceOfIdx_mem hQ i).2.2).choose_spec.2

private def flagVerticesFinset {n : ℕ} {Q : ConvexBody (En n)} (hQ : IsPolytope (Q : Set (En n))) :
    Finset (Finset (Fin (properFacesFinset hQ).card)) := by
  classical exact Finset.univ.filter fun I ↦ I.card = n ∧ ∀ i ∈ I, ∀ j ∈ I,
    faceOfIdx hQ i ⊆ faceOfIdx hQ j ∨ faceOfIdx hQ j ⊆ faceOfIdx hQ i

private lemma mem_flagVerticesFinset_iff {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) {I : Finset (Fin (properFacesFinset hQ).card)} :
    I ∈ flagVerticesFinset hQ ↔ I.card = n ∧ ∀ i ∈ I, ∀ j ∈ I,
      faceOfIdx hQ i ⊆ faceOfIdx hQ j ∨ faceOfIdx hQ j ⊆ faceOfIdx hQ i := by
  classical simp [flagVerticesFinset]

private lemma affineDim_strictMono_of_ssubset {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) {F₁ F₂ : Set (En n)} (hF₁ : IsFace (Q : Set (En n)) F₁)
    (hF₁ne : F₁.Nonempty) (hF₂ : IsFace (Q : Set (En n)) F₂) (hss : F₁ ⊂ F₂) :
    affineDim F₁ < affineDim F₂ :=
  affineDim_lt_of_proper_face (hQ.of_isFace hF₂) (hF₁.mono hF₂.subset hss.subset) hF₁ne hss.ne

private lemma affineDim_faceOfIdx_lt {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) (hint : (interior (Q : Set (En n))).Nonempty)
    (i : Fin (properFacesFinset hQ).card) : affineDim (faceOfIdx hQ i) < n :=
  affineDim_lt_of_mem_properFacesFinset hQ hint ((properFacesFinset hQ).equivFin.symm i).property

private lemma inj_affineDim_of_chain {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) {I : Finset (Fin (properFacesFinset hQ).card)}
    (hchain : ∀ i ∈ I, ∀ j ∈ I, faceOfIdx hQ i ⊆ faceOfIdx hQ j ∨ faceOfIdx hQ j ⊆ faceOfIdx hQ i) :
    ∀ i ∈ I, ∀ j ∈ I, affineDim (faceOfIdx hQ i) = affineDim (faceOfIdx hQ j) → i = j := by
  intro i hi j hj hdim; by_contra hij
  have hne := (faceOfIdx_injective hQ).ne hij
  rcases hchain i hi j hj with hsub | hsub
  · have := affineDim_strictMono_of_ssubset hQ (faceOfIdx_mem hQ i).1 (faceOfIdx_mem hQ i).2.1
      (faceOfIdx_mem hQ j).1 (hsub.ssubset_of_ne hne); omega
  · have := affineDim_strictMono_of_ssubset hQ (faceOfIdx_mem hQ j).1 (faceOfIdx_mem hQ j).2.1
      (faceOfIdx_mem hQ i).1 (hsub.ssubset_of_ne hne.symm); omega

private lemma exists_idx_of_flag_dim {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) (hint : (interior (Q : Set (En n))).Nonempty)
    {I : Finset (Fin (properFacesFinset hQ).card)} (hI : I ∈ flagVerticesFinset hQ) :
    (∀ i ∈ I, ∀ j ∈ I, affineDim (faceOfIdx hQ i) = affineDim (faceOfIdx hQ j) → i = j) ∧
      (∀ k : Fin n, ∃ i ∈ I, affineDim (faceOfIdx hQ i) = k.val) ∧
      (∀ i ∈ I, ∀ j ∈ I, affineDim (faceOfIdx hQ i) ≤ affineDim (faceOfIdx hQ j) ↔
        faceOfIdx hQ i ⊆ faceOfIdx hQ j) := by
  classical
  obtain ⟨hcard, hchain⟩ := (mem_flagVerticesFinset_iff hQ).mp hI
  have hinj := inj_affineDim_of_chain hQ hchain
  let dimMap : I → Fin n :=
    fun x ↦ ⟨affineDim (faceOfIdx hQ x.val), affineDim_faceOfIdx_lt hQ hint x.val⟩
  have hbij : Function.Bijective dimMap := (Fintype.bijective_iff_injective_and_card dimMap).mpr
    ⟨fun x y hxy ↦ Subtype.ext (hinj x.val x.property y.val y.property (congrArg Fin.val hxy)),
     by rw [Fintype.card_coe, Fintype.card_fin, hcard]⟩
  refine ⟨hinj, fun k ↦ let ⟨⟨i, hi⟩, hik⟩ := hbij.2 k; ⟨i, hi, congrArg Fin.val hik⟩,
    fun i hi j hj ↦ ⟨fun hle ↦ ?_, affineDim_mono⟩⟩
  rcases hchain i hi j hj with hsub | hsub
  · exact hsub
  · by_cases hij : i = j
    · exact hij ▸ Set.Subset.rfl
    · have := affineDim_strictMono_of_ssubset hQ (faceOfIdx_mem hQ j).1 (faceOfIdx_mem hQ j).2.1
        (faceOfIdx_mem hQ i).1 (hsub.ssubset_of_ne ((faceOfIdx_injective hQ).ne hij).symm); omega

private lemma linIndep_faceNormal_of_flag {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) (hint : (interior (Q : Set (En n))).Nonempty)
    {I : Finset (Fin (properFacesFinset hQ).card)} (hI : I ∈ flagVerticesFinset hQ) :
    LinearIndependent ℝ (fun i : I ↦ faceNormal hQ i.val) := by
  obtain ⟨hinj_dim, hex_k, hmono⟩ := exists_idx_of_flag_dim hQ hint hI
  choose idx hidxI hidx_dim using hex_k
  have hex_pt : ∀ k : Fin n, ∃ y : En n,
      (if h : k.val + 1 < n then y ∈ faceOfIdx hQ (idx ⟨k.val + 1, h⟩) else y ∈ (Q : Set (En n))) ∧
      y ∉ faceOfIdx hQ (idx k) := fun k ↦ by
    by_cases hk : k.val + 1 < n
    · simp only [hk, ↓reduceDIte]
      have hsub : faceOfIdx hQ (idx k) ⊆ faceOfIdx hQ (idx ⟨k.val + 1, hk⟩) :=
        (hmono _ (hidxI k) _ (hidxI ⟨k.val + 1, hk⟩)).mp
          (by rw [hidx_dim k, hidx_dim ⟨k.val + 1, hk⟩]; exact Nat.le_succ _)
      refine Set.exists_of_ssubset (hsub.ssubset_of_ne fun heq ↦ ?_)
      have h1 := congrArg affineDim heq; rw [hidx_dim k, hidx_dim ⟨k.val + 1, hk⟩] at h1
      change k.val = k.val + 1 at h1; omega
    · simp only [hk, ↓reduceDIte]
      exact Set.exists_of_ssubset ((faceOfIdx_mem hQ (idx k)).1.subset.ssubset_of_ne
        (faceOfIdx_mem hQ (idx k)).2.2)
  choose y hy_in hy_not using hex_pt
  choose z hz_mem using fun k : Fin n ↦ (faceOfIdx_mem hQ (idx k)).2.1
  rw [Fintype.linearIndependent_iff]; intro g hsum
  suffices h0 : ∀ d < n, ∀ x : I, affineDim (faceOfIdx hQ x.val) = d → g x = 0 from
    fun x ↦ h0 _ (affineDim_faceOfIdx_lt hQ hint x.val) x rfl
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd x hx_dim
    let k : Fin n := ⟨d, hd⟩
    have hxk : x.val = idx k :=
      hinj_dim x.val x.property (idx k) (hidxI k) (by rw [hx_dim, hidx_dim k])
    have hy_Q : y k ∈ (Q : Set (En n)) := by
      have hyk := hy_in k; by_cases hk : k.val + 1 < n
      · simp only [hk, ↓reduceDIte] at hyk
        exact (faceOfIdx_mem hQ (idx ⟨k.val + 1, hk⟩)).1.subset hyk
      · simpa [hk] using hyk
    have hpair : ∑ j : I, g j * ⟪y k - z k, faceNormal hQ j.val⟫ = 0 := by
      simpa [inner_sum, real_inner_smul_right] using congrArg (fun v : En n ↦ ⟪y k - z k, v⟫) hsum
    rw [Finset.sum_eq_single x] at hpair
    · have hzx : z k ∈ supportFaceDir Q (faceNormal hQ x.val) := by
        rw [← faceOfIdx_eq_supportFaceDir hQ x.val, hxk]; exact hz_mem k
      have hyx_not : y k ∉ supportFaceDir Q (faceNormal hQ x.val) := by
        rw [← faceOfIdx_eq_supportFaceDir hQ x.val, hxk]; exact hy_not k
      have hy_lt := lt_of_le_of_ne (Q.inner_le_innerSupportFun _ hy_Q) fun heq ↦ hyx_not ⟨hy_Q, heq⟩
      exact (mul_eq_zero.mp hpair).resolve_right (by rw [inner_sub_left, hzx.2]; linarith)
    · intro j _ hjx
      have hne_dim : affineDim (faceOfIdx hQ j.val) ≠ d := fun heq ↦
        hjx (Subtype.ext (hinj_dim j.val j.property x.val x.property (heq.trans hx_dim.symm)))
      by_cases hlt : affineDim (faceOfIdx hQ j.val) < d
      · rw [ih _ hlt (by omega) j rfl, zero_mul]
      · have hgt : d + 1 ≤ affineDim (faceOfIdx hQ j.val) := by omega
        have hj_lt_n := affineDim_faceOfIdx_lt hQ hint j.val
        have hk : k.val + 1 < n := by change d + 1 < n; omega
        have hyj : y k ∈ supportFaceDir Q (faceNormal hQ j.val) := by
          rw [← faceOfIdx_eq_supportFaceDir hQ j.val]
          have hyk := hy_in k; simp only [hk, ↓reduceDIte] at hyk
          exact (hmono _ (hidxI ⟨k.val + 1, hk⟩) _ j.property).mp
            (by rw [hidx_dim ⟨k.val + 1, hk⟩]; exact hgt) hyk
        have hzj : z k ∈ supportFaceDir Q (faceNormal hQ j.val) := by
          rw [← faceOfIdx_eq_supportFaceDir hQ j.val]
          exact (hmono _ (hidxI k) _ j.property).mp
            (by rw [hidx_dim k]; change d ≤ _; omega) (hz_mem k)
        rw [inner_sub_left, hyj.2, hzj.2, sub_self, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ x) h

private lemma nonempty_extremePoints_of_isPolytope {n : ℕ} {P : Set (En n)}
    (hP : IsPolytope P) (hne : P.Nonempty) : (P.extremePoints ℝ).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h := hP.convexHull_extremePoints; rw [hemp, convexHull_empty] at h; exact hne.ne_empty h

private lemma exists_downward_chain {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) :
    ∀ (d : ℕ) (F : Set (En n)), IsKFace (Q : Set (En n)) d F →
      ∃ C : ℕ → Set (En n), C d = F ∧ (∀ a ≤ d, IsKFace (Q : Set (En n)) a (C a)) ∧
        (∀ a b, a ≤ b → b ≤ d → C a ⊆ C b)
  | 0, F, hF => ⟨fun _ ↦ F, rfl, fun a ha ↦ Nat.le_zero.mp ha ▸ hF, fun _ _ _ _ ↦ Set.Subset.rfl⟩
  | d + 1, F, hF => by
    have hFp := hQ.of_isFace hF.1
    obtain ⟨v, hv_ext⟩ := nonempty_extremePoints_of_isPolytope hFp hF.2.1
    obtain ⟨H, hH, _⟩ := exists_isFacet_superset hFp
      ((hFp.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv_ext))
      (singleton_nonempty v) fun heq ↦ by
        have := hF.2.2; rw [← heq, affineDim_singleton] at this; omega
    obtain ⟨C₀, hC₀_top, hC₀_k, hC₀_mono⟩ := exists_downward_chain hQ d H
      ⟨hF.1.trans hQ hH.1, hH.2.1, by have := hH.2.2.2; rw [hF.2.2] at this; omega⟩
    refine ⟨fun a ↦ if a ≤ d then C₀ a else F, by simp, fun a ha ↦ ?_, fun a b hab hbd ↦ ?_⟩
    · dsimp only; split_ifs with had; · exact hC₀_k a had
      · rwa [show a = d + 1 by omega]
    · dsimp only; split_ifs with had hbd' hbd'
      · exact hC₀_mono a b hab hbd'
      · exact (hC₀_mono a d had le_rfl).trans (hC₀_top.symm ▸ hH.1.subset)
      · omega
      · exact Set.Subset.rfl

private lemma exists_upward_chain {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) (hint : (interior (Q : Set (En n))).Nonempty) :
    ∀ (r d : ℕ) (F : Set (En n)), d + r = n - 1 → d < n → IsKFace (Q : Set (En n)) d F →
      ∃ U : ℕ → Set (En n), U 0 = F ∧ (∀ a ≤ r, IsKFace (Q : Set (En n)) (d + a) (U a)) ∧
        (∀ a b, a ≤ b → b ≤ r → U a ⊆ U b)
  | 0, _, F, _, _, hF =>
    ⟨fun _ ↦ F, rfl, fun a ha ↦ by obtain rfl := Nat.le_zero.mp ha; simpa using hF,
      fun _ _ _ _ ↦ Set.Subset.rfl⟩
  | r + 1, d, F, _, _, hF => by
    obtain ⟨G, hFG, hG⟩ := exists_isKFace_succ_of_isKFace hQ hF
      (by rw [affineDim_eq_finrank_of_interior_nonempty hint]; omega)
    obtain ⟨U₀, hU₀_0, hU₀_k, hU₀_mono⟩ :=
      exists_upward_chain hQ hint r (d + 1) G (by omega) (by omega) hG
    refine ⟨fun a ↦ if a = 0 then F else U₀ (a - 1), by simp, fun a ha ↦ ?_, fun a b hab hbr ↦ ?_⟩
    · dsimp only; split_ifs with ha0; · simpa [ha0] using hF
      · rw [show d + a = d + 1 + (a - 1) by omega]; exact hU₀_k (a - 1) (by omega)
    · dsimp only; split_ifs with ha0 hb0 hb0
      · exact Set.Subset.rfl
      · exact hFG.trans (hU₀_0 ▸ hU₀_mono 0 (b - 1) (Nat.zero_le _) (by omega))
      · omega
      · exact hU₀_mono (a - 1) (b - 1) (by omega) (by omega)

private lemma exists_flag_containing_idx {n : ℕ} {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) (hint : (interior (Q : Set (En n))).Nonempty)
    (i : Fin (properFacesFinset hQ).card) : ∃ I ∈ flagVerticesFinset hQ, i ∈ I := by
  classical
  let F := faceOfIdx hQ i; have hF_mem := faceOfIdx_mem hQ i; let d := affineDim F
  have hd_lt : d < n := affineDim_faceOfIdx_lt hQ hint i
  have hFk : IsKFace (Q : Set (En n)) d F := ⟨hF_mem.1, hF_mem.2.1, rfl⟩
  obtain ⟨C, hC_top, hC_k, hC_mono⟩ := exists_downward_chain hQ d F hFk
  obtain ⟨U, hU_bot, hU_k, hU_mono⟩ :=
    exists_upward_chain hQ hint (n - 1 - d) d F (by omega) hd_lt hFk
  let Ch : Fin n → Set (En n) := fun k ↦ if k.val ≤ d then C k.val else U (k.val - d)
  have hCh_k : ∀ k : Fin n, IsKFace (Q : Set (En n)) k.val (Ch k) := fun k ↦ by
    dsimp only [Ch]; split_ifs with hk; · exact hC_k k.val hk
    · simpa [show d + (k.val - d) = k.val by omega] using hU_k (k.val - d) (by omega)
  have hCh_mono : ∀ a b : Fin n, a ≤ b → Ch a ⊆ Ch b := fun a b hab ↦ by
    dsimp only [Ch]; split_ifs with ha hb hb
    · exact hC_mono a.val b.val hab hb
    · exact ((hC_mono a.val d ha le_rfl).trans hC_top.subset).trans
        (hU_bot ▸ hU_mono 0 (b.val - d) (Nat.zero_le _) (by omega))
    · omega
    · exact hU_mono (a.val - d) (b.val - d) (by omega) (by omega)
  have hCh_prop : ∀ k : Fin n, ∃ j, faceOfIdx hQ j = Ch k := fun k ↦
    exists_idx_of_properFace hQ (hCh_k k).1 (hCh_k k).2.1 fun heq ↦ by
      have h := (hCh_k k).2.2; rw [heq, affineDim_eq_finrank_of_interior_nonempty hint] at h
      exact k.isLt.ne h.symm
  choose jOf hjOf using hCh_prop
  have hjOf_inj : Function.Injective jOf := fun a b hab ↦ by
    have ha := (hCh_k a).2.2; have hb := (hCh_k b).2.2
    rw [← hjOf a, hab, hjOf b] at ha; exact Fin.ext (ha.symm.trans hb)
  refine ⟨Finset.univ.image jOf, (mem_flagVerticesFinset_iff hQ).mpr
    ⟨by rw [Finset.card_image_of_injective _ hjOf_inj, Finset.card_fin], fun x hx y hy ↦ ?_⟩, ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hjOf a, hjOf b]; exact (le_total a b).imp (hCh_mono a b) (hCh_mono b a)
  · have hi_eq : jOf ⟨d, hd_lt⟩ = i :=
      faceOfIdx_injective hQ (by rw [hjOf]; simp [Ch, hC_top, F])
    exact hi_eq ▸ Finset.mem_image_of_mem jOf (Finset.mem_univ _)

private lemma flagVerticesFinset_nonempty {n : ℕ} (hn : 1 ≤ n) {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) (hint : (interior (Q : Set (En n))).Nonempty) :
    (flagVerticesFinset hQ).Nonempty := by
  obtain ⟨v, hv_ext⟩ := nonempty_extremePoints_of_isPolytope hQ Q.nonempty
  obtain ⟨i, _⟩ := exists_idx_of_properFace hQ
    ((hQ.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv_ext))
    (singleton_nonempty v) fun heq ↦ by
      have := heq ▸ affineDim_eq_finrank_of_interior_nonempty hint
      rw [affineDim_singleton] at this; omega
  exact let ⟨I, hI, _⟩ := exists_flag_containing_idx hQ hint i; ⟨I, hI⟩

private def omnitruncationType {n : ℕ} (hn : 1 ≤ n) {Q : ConvexBody (En n)}
    (hQ : IsPolytope (Q : Set (En n))) (hint : (interior (Q : Set (En n))).Nonempty) :
    SimplePolytopeType n (properFacesFinset hQ).card where
  normals := faceNormal hQ
  norm_normals := norm_faceNormal hQ
  vertices := flagVerticesFinset hQ
  vertices_nonempty := flagVerticesFinset_nonempty hn hQ hint
  card_vertex _ hI := ((mem_flagVerticesFinset_iff hQ).mp hI).1
  linIndep_vertex _ hI := linIndep_faceNormal_of_flag hQ hint hI
  incident_facet := exists_flag_containing_idx hQ hint

end ProperFaces

/-! ### Section 3: Summand face lattice, flag vertex trajectory, and sequential depth selection -/

section OmnitruncationDepths

private lemma supportFaceDir_subset_iff_of_summand {n : ℕ} {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q) {u₁ u₂ : En n} :
    supportFaceDir P u₁ ⊆ supportFaceDir P u₂ ↔ supportFaceDir Q u₁ ⊆ supportFaceDir Q u₂ := by
  refine ⟨fun h x hx ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨y, hy⟩ := supportFaceDir_nonempty A u₁
    have hzy : y + η • x ∈ supportFaceDir P u₂ := h (by
      rw [hP, supportFaceDir_add, supportFaceDir_smul hη]
      exact Set.add_mem_add hy (Set.smul_mem_smul_set hx))
    rw [hP, supportFaceDir_add, supportFaceDir_smul hη] at hzy
    obtain ⟨y', hy', _, ⟨x', hx', rfl⟩, heq⟩ := hzy
    have h1 : ⟪y + η • x, u₂⟫ = A.innerSupportFun u₂ + η * Q.innerSupportFun u₂ := by
      rw [← heq, inner_add_left, real_inner_smul_left, hy'.2, hx'.2]
    rw [inner_add_left, real_inner_smul_left] at h1
    exact ⟨hx.1, by nlinarith [A.inner_le_innerSupportFun u₂ hy.1,
      Q.inner_le_innerSupportFun u₂ hx.1]⟩
  · rw [hP, supportFaceDir_add, supportFaceDir_smul hη] at hz ⊢
    obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := hz
    exact Set.add_mem_add (supportFaceDir_summand_mono hQ h hx) (Set.smul_mem_smul_set (h hy))

private lemma supportFaceDir_inter_empty_of_summand {n : ℕ} {A Q P : ConvexBody (En n)} {η : ℝ}
    (hη : 0 < η) (hP : P = A + η • Q) {u₁ u₂ : En n}
    (hdisj : supportFaceDir Q u₁ ∩ supportFaceDir Q u₂ = ∅) :
    supportFaceDir P u₁ ∩ supportFaceDir P u₂ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem] at hdisj ⊢
  rintro z ⟨⟨hzP, h1⟩, hz₂⟩; have h2 := hz₂.2
  rw [hP, ConvexBody.coe_add, ConvexBody.coe_smul] at hzP
  obtain ⟨x, hxA, _, ⟨y, hyQ, rfl⟩, rfl⟩ := hzP
  rw [hP, innerSupportFun_add_apply, innerSupportFun_smul_apply hη.le, inner_add_left,
    real_inner_smul_left] at h1 h2
  have hy₁ : y ∈ supportFaceDir Q u₁ :=
    ⟨hyQ, by nlinarith [A.inner_le_innerSupportFun u₁ hxA, Q.inner_le_innerSupportFun u₁ hyQ]⟩
  have hy₂ : y ∈ supportFaceDir Q u₂ :=
    ⟨hyQ, by nlinarith [A.inner_le_innerSupportFun u₂ hxA, Q.inner_le_innerSupportFun u₂ hyQ]⟩
  exact hdisj y ⟨hy₁, hy₂⟩

private lemma supportFaceDir_inter_eq_of_summand {n : ℕ} {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q) {u₁ u₂ u₃ : En n}
    (hne : (supportFaceDir Q u₁ ∩ supportFaceDir Q u₂).Nonempty)
    (heqQ : supportFaceDir Q u₁ ∩ supportFaceDir Q u₂ = supportFaceDir Q u₃) :
    supportFaceDir P u₁ ∩ supportFaceDir P u₂ = supportFaceDir P u₃ := by
  obtain ⟨y₀, hy₀₁, hy₀₂⟩ := hne
  obtain ⟨x₀, hx₀⟩ := supportFaceDir_nonempty A (u₁ + u₂)
  have hsubQ := (supportFaceDir_inter_eq_add Q ⟨y₀, hy₀₁, hy₀₂⟩).symm
  have hx₀₁ := supportFaceDir_summand_mono hQ (hsubQ.subset.trans Set.inter_subset_left) hx₀
  have hx₀₂ := supportFaceDir_summand_mono hQ (hsubQ.subset.trans Set.inter_subset_right) hx₀
  have hneP : (supportFaceDir P u₁ ∩ supportFaceDir P u₂).Nonempty := ⟨x₀ + η • y₀,
    by rw [hP, supportFaceDir_add, supportFaceDir_smul hη]
       exact Set.add_mem_add hx₀₁ (Set.smul_mem_smul_set hy₀₁),
    by rw [hP, supportFaceDir_add, supportFaceDir_smul hη]
       exact Set.add_mem_add hx₀₂ (Set.smul_mem_smul_set hy₀₂)⟩
  rw [supportFaceDir_inter_eq_add P hneP]
  exact supportFaceDir_congr_of_summand hQ hη hP (hsubQ.trans heqQ)

private lemma nonempty_interior_of_summand {n : ℕ} {A Q P : ConvexBody (En n)} {η : ℝ}
    (hintQ : (interior (Q : Set (En n))).Nonempty) (hη : 0 < η) (hP : P = A + η • Q) :
    (interior (P : Set (En n))).Nonempty := by
  obtain ⟨y₀, hy₀Q⟩ := hintQ; obtain ⟨a₀, ha₀A⟩ := A.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀Q)
  refine ⟨a₀ + η • y₀, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨η * r, mul_pos hη hr, fun z hz ↦ ?_⟩)⟩
  rw [hP, ConvexBody.coe_add, ConvexBody.coe_smul]
  refine ⟨a₀, ha₀A, η • (y₀ + η⁻¹ • (z - (a₀ + η • y₀))), Set.smul_mem_smul_set (hball ?_), ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
    exact (inv_mul_lt_iff₀ hη).mpr (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
  · rw [smul_add, smul_inv_smul₀ hη.ne']; abel_nf

private lemma coe_eq_iInter_facets_of_summand {n : ℕ} {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQpoly : IsPolytope (Q : Set (En n))) (hintQ : (interior (Q : Set (En n))).Nonempty)
    (hA : IsPolytope (A : Set (En n))) (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q) :
    (P : Set (En n)) =
      {x : En n | ∀ i : Fin (properFacesFinset hQpoly).card,
        affineDim (faceOfIdx hQpoly i) = n - 1 →
        ⟪x, faceNormal hQpoly i⟫ ≤ P.innerSupportFun (faceNormal hQpoly i)} := by
  have hPpoly : IsPolytope (P : Set (En n)) := by
    rw [hP, ConvexBody.coe_add, ConvexBody.coe_smul]
    exact hA.add (hQpoly.image_linearMap (η • LinearMap.id))
  have hintP := nonempty_interior_of_summand hintQ hη hP
  obtain ⟨p₀, hp₀_int⟩ := nonempty_interior_of_summand hintQ hη hP
  have haffP : affineSpan ℝ (P : Set (En n)) = ⊤ :=
    P.convex.interior_nonempty_iff_affineSpan_eq_top.mp hintP
  refine Set.Subset.antisymm (fun x hx i _ ↦ P.inner_le_innerSupportFun _ hx) fun x hx ↦ ?_
  by_contra hxnot
  let ray : ℝ → En n := fun s ↦ (1 - s) • p₀ + s • x
  have hray_c : Continuous ray := by fun_prop
  let S_t : Set ℝ := {s : ℝ | 0 ≤ s ∧ ray s ∈ (P : Set (En n))}
  have h0S : (0 : ℝ) ∈ S_t := ⟨le_rfl, by simpa [ray] using interior_subset hp₀_int⟩
  have hle1 : ∀ s ∈ S_t, s ≤ 1 := fun s hs ↦ by_contra fun hgt ↦ hxnot (by
    push Not at hgt; have hs0 : s ≠ 0 := by linarith
    have hid : x = (1 - s⁻¹) • p₀ + s⁻¹ • ray s := by
      simp only [ray, smul_add, smul_smul]
      rw [show s⁻¹ * (1 - s) = s⁻¹ - 1 by field_simp [hs0], inv_mul_cancel₀ hs0]; module
    exact hid ▸ P.convex (interior_subset hp₀_int) hs.2
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)) (by positivity) (sub_add_cancel 1 s⁻¹))
  let s₀ := sSup S_t
  have hs₀_mem : s₀ ∈ S_t := (isClosed_Ici.inter (P.isClosed.preimage hray_c)).csSup_mem
    ⟨0, h0S⟩ ⟨1, hle1⟩
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne (csSup_le ⟨0, h0S⟩ hle1) fun he ↦ by
    have h1P : ray 1 ∈ (P : Set (En n)) := he ▸ hs₀_mem.2
    simp only [ray, sub_self, zero_smul, zero_add, one_smul] at h1P; exact hxnot h1P
  let y := ray s₀
  have hy_not_int : y ∉ interior (P : Set (En n)) := fun hyi ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
      (hray_c.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hyi))
    have hm : s₀ + δ / 2 ∈ S_t := ⟨by linarith [hs₀_mem.1], hb (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)⟩
    linarith [le_csSup ⟨1, hle1⟩ hm]
  have hMP_ne : minimalFace (P : Set (En n)) y ≠ (P : Set (En n)) := fun heq ↦ hy_not_int (by
    have hy_ii := mem_intrinsicInterior_minimalFace hPpoly hs₀_mem.2
    rw [heq, TauCeti.mem_intrinsicInterior_iff_eventually] at hy_ii
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [hy_ii.2] with z hz using hz (by rw [haffP]; trivial))
  obtain ⟨H, hH, hyH⟩ := exists_isFacet_superset hPpoly (isFace_minimalFace hPpoly hs₀_mem.2)
    (minimalFace_nonempty _ y) hMP_ne
  obtain ⟨uH, _, hH_eq⟩ := exists_unit_normal_supportFaceDir_eq hH.1 hH.2.1 hH.2.2.1
  have hHQ_dim : affineDim (supportFaceDir Q uH) = n - 1 := by
    rw [affineDim_def, ← vectorSpan_supportFaceDir_eq hQ hη hP uH, ← affineDim_def, ← hH_eq]
    have := affineDim_eq_finrank_of_interior_nonempty hintP; have := hH.2.2.2; omega
  obtain ⟨i, hi_eq⟩ := exists_idx_of_properFace hQpoly (isFace_supportFaceDir Q uH)
    (supportFaceDir_nonempty Q uH) fun heq ↦ by
      have h1 := affineDim_eq_finrank_of_interior_nonempty hintQ
      have h2 := affineDim_eq_finrank_of_interior_nonempty hintP; have := hH.2.2.2
      rw [heq, h1] at hHQ_dim; omega
  have hy_i : y ∈ supportFaceDir P (faceNormal hQpoly i) :=
    (supportFaceDir_congr_of_summand hQ hη hP
      ((faceOfIdx_eq_supportFaceDir hQpoly i).symm.trans hi_eq).symm) ▸
      (hH_eq ▸ hyH (mem_minimalFace _ y))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀_int)
  let u_i := faceNormal hQpoly i
  have hp₀_u : ⟪p₀, u_i⟫ < P.innerSupportFun u_i := by
    have hmem : p₀ + (r / 2) • u_i ∈ (P : Set (En n)) := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_faceNormal,
        mul_one, Real.norm_of_nonneg (half_pos hr).le]; exact half_lt_self hr)
    have hle := P.inner_le_innerSupportFun u_i hmem
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_faceNormal, one_pow, mul_one] at hle; linarith
  have hy_val : ⟪y, u_i⟫ = (1 - s₀) * ⟪p₀, u_i⟫ + s₀ * ⟪x, u_i⟫ := by
    simp [y, ray, inner_add_left, real_inner_smul_left]
  nlinarith [hy_i.2, hx i (hi_eq ▸ hHQ_dim), hs₀_mem.1]

private lemma affineSpan_inter_hyperplane_eq {n : ℕ} {F G : Set (En n)} {u : En n} {c : ℝ}
    (hFG : F ⊆ G) (hFne : F.Nonempty) (hdim : affineDim F + 1 = affineDim G)
    (hFeq : ∀ x ∈ F, ⟪x, u⟫ = c) (hnot : ∃ y ∈ G, ⟪y, u⟫ < c) :
    {x : En n | x ∈ affineSpan ℝ G ∧ ⟪x, u⟫ = c} = (affineSpan ℝ F : Set (En n)) := by
  obtain ⟨x₀, hx₀F⟩ := hFne; obtain ⟨y₀, hy₀G, hy₀_lt⟩ := hnot; have hx₀G := hFG hx₀F
  let L : vectorSpan ℝ G →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap.comp (vectorSpan ℝ G).subtype
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0 ⟨y₀ - x₀, vsub_mem_vectorSpan ℝ hy₀G hx₀G⟩
    simp only [L, LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, LinearMap.zero_apply] at hev
    rw [real_inner_comm, inner_sub_left, hFeq x₀ hx₀F] at hev; linarith
  have hker_eq : vectorSpan ℝ F = (LinearMap.ker L).map (vectorSpan ℝ G).subtype := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, haF, b, hbF, rfl⟩
      refine ⟨⟨a - b, vsub_mem_vectorSpan ℝ (hFG haF) (hFG hbF)⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change ⟪u, a - b⟫ = 0; rw [real_inner_comm, inner_sub_left, hFeq a haF, hFeq b hbF, sub_self]
    · rw [Submodule.finrank_map_subtype_eq]
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne
      rw [affineDim_def, affineDim_def] at hdim; omega
  ext x; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun ⟨hxG, hxu⟩ ↦ ?_, fun hxF ↦ ⟨affineSpan_mono ℝ hFG hxF, ?_⟩⟩
  · have hm : x - x₀ ∈ (LinearMap.ker L).map (vectorSpan ℝ G).subtype :=
      ⟨⟨x - x₀, direction_affineSpan ℝ G ▸
        AffineSubspace.vsub_mem_direction hxG (subset_affineSpan ℝ G hx₀G)⟩,
        LinearMap.mem_ker.mpr (by change ⟪u, x - x₀⟫ = 0; rw [real_inner_comm, inner_sub_left,
          hxu, hFeq x₀ hx₀F, sub_self]), rfl⟩
    rw [← hker_eq, ← direction_affineSpan] at hm
    simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction hm (subset_affineSpan ℝ F hx₀F)
  · have hm : x - x₀ ∈ (LinearMap.ker L).map (vectorSpan ℝ G).subtype := by
      rw [← hker_eq, ← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hxF (subset_affineSpan ℝ F hx₀F)
    obtain ⟨v, hker, heq⟩ := hm
    have h0 : ⟪u, x - x₀⟫ = 0 := heq ▸ LinearMap.mem_ker.mp hker
    rw [real_inner_comm, inner_sub_left, hFeq x₀ hx₀F] at h0; linarith

private lemma eventually_mem_intrinsicInterior_of_facet_step {n : ℕ} {F G : Set (En n)}
    {u : En n} {c : ℝ} {z : En n} (hGpoly : IsPolytope G) (hFG : F ⊆ G)
    (hz_ii : z ∈ intrinsicInterior ℝ F) (hdim : affineDim F + 1 = affineDim G)
    (hFeq : F = {x ∈ G | ⟪x, u⟫ = c}) (hGle : ∀ y ∈ G, ⟪y, u⟫ ≤ c)
    (hnot : ∃ y ∈ G, ⟪y, u⟫ < c) :
    ∀ᶠ w in 𝓝 z, w ∈ affineSpan ℝ G → ⟪w, u⟫ < c → w ∈ intrinsicInterior ℝ G := by
  have hzF := intrinsicInterior_subset hz_ii; have hzG := hFG hzF
  obtain ⟨m, g, hG_pres⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨⟨z, hzG⟩, hGpoly⟩).isConvexPolyhedron
  have hF_pres : ∀ j : Fin m, g j z = 0 → ∀ y ∈ affineSpan ℝ G, ⟪y, u⟫ = c → g j y = 0 := by
    intro j hgz0 y hyA hyu
    have hFj_face : IsExposed ℝ F {x ∈ F | g j x = 0} := fun ⟨x₁, hx₁F, hx₁0⟩ ↦ by
      refine ⟨(g j).contLinear, ?_⟩
      have hval (w : En n) : g j w = (g j).contLinear w + g j 0 := by
        have := (g j).contLinear_apply_vsub w 0; simp only [vsub_eq_sub, sub_zero] at this; linarith
      ext w; refine and_congr_right fun hwF ↦ ⟨fun hw0 q hqF ↦ ?_, fun hmax ↦ ?_⟩
      · have hqG := hFG hqF; rw [hG_pres] at hqG; linarith [hqG j, hval q, hval w]
      · have hwG := hFG hwF; rw [hG_pres] at hwG; linarith [hwG j, hmax x₁ hx₁F, hval x₁, hval w]
    have hFj_eq := hFj_face.eq_of_mem_intrinsicInterior ⟨hzF, hgz0⟩ hz_ii
    have hyF_aff : y ∈ affineSpan ℝ F := (Set.ext_iff.mp (affineSpan_inter_hyperplane_eq hFG
      ⟨z, hzF⟩ hdim (fun x hx ↦ by rw [hFeq] at hx; exact hx.2) hnot) y).mp ⟨hyA, hyu⟩
    exact AffineMap.eqOn_affineSpan (f := (g j).toAffineMap) (g := (0 : En n →ᵃ[ℝ] ℝ))
      (fun x hx ↦ ((Set.ext_iff.mp hFj_eq x).mpr hx).2) hyF_aff
  have hact_neg : ∀ j : Fin m, (∃ p ∈ G, g j p < 0) → g j z = 0 →
      ∀ w ∈ affineSpan ℝ G, ⟪w, u⟫ < c → g j w < 0 := fun j ⟨p, hpG, hgp_lt⟩ hgz0 w hwA hwu_lt ↦ by
    have hpu_lt : ⟪p, u⟫ < c := lt_of_le_of_ne (hGle p hpG) fun hpeq ↦
      hgp_lt.ne (hF_pres j hgz0 p (subset_affineSpan ℝ G hpG) hpeq)
    let t : ℝ := (c - ⟪w, u⟫) / (c - ⟪p, u⟫)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    let q : En n := ((w - z) - t • (p - z)) + z
    have hqA : q ∈ affineSpan ℝ G := AffineSubspace.vadd_mem_of_mem_direction
      (sub_mem (AffineSubspace.vsub_mem_direction hwA (subset_affineSpan ℝ G hzG))
        (Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ G hpG) (subset_affineSpan ℝ G hzG)))) (subset_affineSpan ℝ G hzG)
    have hqu : ⟪q, u⟫ = c := by
      have hzu : ⟪z, u⟫ = c := by rw [hFeq] at hzF; exact hzF.2
      simp only [q, inner_sub_left, inner_add_left, real_inner_smul_left, hzu]
      dsimp [t]; field_simp [(by linarith : c - ⟪p, u⟫ ≠ 0)]; ring
    have hgq0 := hF_pres j hgz0 q hqA hqu
    have h1 := (g j).contLinear_apply_vsub w q; have h2 := (g j).contLinear_apply_vsub p z
    rw [show w -ᵥ q = t • (p -ᵥ z) by simp only [q, vsub_eq_sub]; module,
      map_smul, smul_eq_mul, h2] at h1
    simp only [vsub_eq_sub] at h1; nlinarith
  classical
  have hev : ∀ᶠ w in 𝓝 z, ∀ j ∈ Finset.univ.filter (fun j ↦ g j z < 0), g j w < 0 :=
    (Filter.eventually_all_finset _).mpr fun j hj ↦
      (g j).continuous.continuousAt.eventually_lt continuousAt_const (Finset.mem_filter.mp hj).2
  have hG_rel : G = {x | x ∈ affineSpan ℝ G ∧ ∀ j, g j x ≤ 0} :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨subset_affineSpan ℝ G hx, by rwa [hG_pres] at hx⟩,
      fun ⟨_, h⟩ ↦ hG_pres.symm ▸ h⟩
  filter_upwards [hev] with w hw hwA hwu_lt
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt g hG_rel]
  have hlt_ex (j : Fin m) (hj_ex : ∃ p ∈ G, g j p < 0) : g j w < 0 :=
    if hj_in : g j z < 0 then hw j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_in⟩)
    else hact_neg j hj_ex (le_antisymm (by rw [hG_pres] at hzG; exact hzG j) (not_lt.mp hj_in))
      w hwA hwu_lt
  refine ⟨?_, hlt_ex⟩; rw [hG_pres]; intro j
  by_cases hj_ex : ∃ p ∈ G, g j p < 0
  · exact (hlt_ex j hj_ex).le
  · push Not at hj_ex
    exact le_of_eq (AffineMap.eqOn_affineSpan (f := (g j).toAffineMap) (g := (0 : En n →ᵃ[ℝ] ℝ))
      (fun p hp ↦ le_antisymm (by rw [hG_pres] at hp; exact hp j) (hj_ex p hp)) hwA)

private lemma not_orth_of_extremePoint_halfspacePolytope {n N : ℕ}
    {u : Fin N → En n} {h : Fin N → ℝ} {x : En n}
    (hx : x ∈ (halfspacePolytope u h).extremePoints ℝ)
    {w : En n} (hw : ∀ i : Fin N, ⟪x, u i⟫ = h i → ⟪w, u i⟫ = 0) : w = 0 := by
  classical
  let Inact : Finset (Fin N) := Finset.univ.filter fun i ↦ ⟪x, u i⟫ < h i
  let S : ℝ := ∑ i ∈ Inact, |⟪w, u i⟫| / (h i - ⟪x, u i⟫)
  have hterm : ∀ i ∈ Inact, 0 ≤ |⟪w, u i⟫| / (h i - ⟪x, u i⟫) := fun i hi ↦
    div_nonneg (abs_nonneg _) (sub_pos.mpr (Finset.mem_filter.mp hi).2).le
  have h1S : 0 < 1 + S := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm)
  let t : ℝ := (1 + S)⁻¹; have ht_pos : 0 < t := inv_pos.mpr h1S
  have hmem : ∀ s : ℝ, |s| ≤ t → x + s • w ∈ halfspacePolytope u h := fun s hs i ↦ by
    rw [inner_add_left, real_inner_smul_left]
    by_cases hi : ⟪x, u i⟫ = h i
    · rw [hi, hw i hi, mul_zero, add_zero]
    · have hi_lt := lt_of_le_of_ne (hx.1 i) hi
      have hle_S := Finset.single_le_sum hterm (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩)
      rw [div_le_iff₀ (sub_pos.mpr hi_lt)] at hle_S
      have hmul : t * |⟪w, u i⟫| ≤ h i - ⟪x, u i⟫ := by
        rw [inv_mul_le_iff₀ h1S]; nlinarith [abs_nonneg ⟪w, u i⟫]
      have hs_le : s * ⟪w, u i⟫ ≤ t * |⟪w, u i⟫| :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
      linarith
  have heq := hx.2 (hmem t (abs_of_pos ht_pos).le) (hmem (-t) (by simp [abs_of_pos ht_pos]))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  exact (smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left ht_pos.ne'

private def omnitruncationVec {n : ℕ} {Q : ConvexBody (En n)} (hQpoly : IsPolytope (Q : Set (En n)))
    (P : ConvexBody (En n)) (d : ℕ → ℝ) (i : Fin (properFacesFinset hQpoly).card) : ℝ :=
  P.innerSupportFun (faceNormal hQpoly i) - d (affineDim (faceOfIdx hQpoly i))

private lemma vertexPoint_mem_affineSpan_of_zero_above {n : ℕ} (hn : 1 ≤ n)
    {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQpoly : IsPolytope (Q : Set (En n))) (hintQ : (interior (Q : Set (En n))).Nonempty)
    (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q)
    {d : ℕ → ℝ} {k : ℕ} (hk : k ≤ n - 1) (hd_zero : ∀ m ≥ k, d m = 0)
    {I : Finset (Fin (properFacesFinset hQpoly).card)}
    (hI : I ∈ (omnitruncationType hn hQpoly hintQ).vertices)
    {i_k : Fin (properFacesFinset hQpoly).card} (hi_k : i_k ∈ I)
    (hik_dim : affineDim (faceOfIdx hQpoly i_k) = k) :
    (omnitruncationType hn hQpoly hintQ).vertexPoint I (omnitruncationVec hQpoly P d) ∈
      affineSpan ℝ (supportFaceDir P (faceNormal hQpoly i_k)) := by
  let T := omnitruncationType hn hQpoly hintQ; let u := faceNormal hQpoly
  have hintP := nonempty_interior_of_summand hintQ hη hP
  obtain ⟨p₀, hp₀_int⟩ := nonempty_interior_of_summand hintQ hη hP
  obtain ⟨r₀, hr₀, hball_p₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀_int)
  have hp₀_lt : ∀ i, ⟪p₀, u i⟫ < P.innerSupportFun (u i) := fun i ↦ by
    have hmem : p₀ + (r₀ / 2) • u i ∈ (P : Set (En n)) := hball_p₀ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_faceNormal,
        mul_one, Real.norm_of_nonneg (half_pos hr₀).le]; exact half_lt_self hr₀)
    have hle := P.inner_le_innerSupportFun (u i) hmem
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_faceNormal,
      one_pow, mul_one] at hle; linarith
  have hdim_P : ∀ i, affineDim (supportFaceDir P (u i)) = affineDim (faceOfIdx hQpoly i) := fun i ↦
    by rw [affineDim_def, vectorSpan_supportFaceDir_eq hQ hη hP (u i), ← affineDim_def,
         faceOfIdx_eq_supportFaceDir]
  obtain ⟨hinj_dim, hex_m, hmono⟩ := exists_idx_of_flag_dim hQpoly hintQ hI
  choose idx hidxI hidx_dim using hex_m
  have hdown : ∀ r ≤ n - 1 - k, T.vertexPoint I (omnitruncationVec hQpoly P d) ∈
      affineSpan ℝ (supportFaceDir P (u (idx ⟨n - 1 - r, by omega⟩))) := by
    intro r; induction r with
    | zero =>
      intro _; let mFin : Fin n := ⟨n - 1 - 0, by omega⟩
      have hF_dim : affineDim (supportFaceDir P (u (idx mFin))) + 1 =
          affineDim (P : Set (En n)) := by
        rw [hdim_P, hidx_dim mFin, affineDim_eq_finrank_of_interior_nonempty hintP]
        change (n - 1 - 0) + 1 = n; omega
      have h_eq := affineSpan_inter_hyperplane_eq (F := supportFaceDir P (u (idx mFin)))
        (G := (P : Set (En n))) (fun _ hx ↦ hx.1) (supportFaceDir_nonempty P _)
        hF_dim (fun _ hx ↦ hx.2) ⟨p₀, interior_subset hp₀_int, hp₀_lt (idx mFin)⟩
      have hv_u : ⟪T.vertexPoint I (omnitruncationVec hQpoly P d), u (idx mFin)⟫ =
          P.innerSupportFun (u (idx mFin)) := by
        change ⟪T.vertexPoint I _, T.normals (idx mFin)⟫ = _
        rw [T.inner_vertexPoint_eq hI _ (hidxI mFin)]; dsimp only [omnitruncationVec]
        rw [hidx_dim mFin, hd_zero _ (by dsimp only [mFin]; omega), sub_zero]
      exact (Set.ext_iff.mp h_eq _).mp
        ⟨by rw [P.convex.interior_nonempty_iff_affineSpan_eq_top.mp hintP]; trivial, hv_u⟩
    | succ r ih =>
      intro hr; let m_hi : Fin n := ⟨n - 1 - r, by omega⟩
      let m_lo : Fin n := ⟨n - 1 - (r + 1), by omega⟩
      have hsubQ : faceOfIdx hQpoly (idx m_lo) ⊆ faceOfIdx hQpoly (idx m_hi) :=
        (hmono _ (hidxI m_lo) _ (hidxI m_hi)).mp (by
          rw [hidx_dim m_lo, hidx_dim m_hi]; change n - 1 - (r + 1) ≤ n - 1 - r; omega)
      have hsubP : supportFaceDir P (u (idx m_lo)) ⊆ supportFaceDir P (u (idx m_hi)) :=
        (supportFaceDir_subset_iff_of_summand hQ hη hP).mpr
          (by simpa [faceOfIdx_eq_supportFaceDir] using hsubQ)
      have hdim_step : affineDim (supportFaceDir P (u (idx m_lo))) + 1 =
          affineDim (supportFaceDir P (u (idx m_hi))) := by
        rw [hdim_P, hdim_P, hidx_dim m_lo, hidx_dim m_hi]
        change (n - 1 - (r + 1)) + 1 = n - 1 - r; omega
      have hnot_all : ∃ y ∈ supportFaceDir P (u (idx m_hi)),
          ⟪y, u (idx m_lo)⟫ < P.innerSupportFun (u (idx m_lo)) := by
        by_contra hall; push Not at hall
        have heqP : supportFaceDir P (u (idx m_hi)) = supportFaceDir P (u (idx m_lo)) :=
          Subset.antisymm (fun y hy ↦ ⟨hy.1, le_antisymm (P.inner_le_innerSupportFun _ hy.1)
            (hall y hy)⟩) hsubP
        have := congrArg affineDim heqP; omega
      have h_eq := affineSpan_inter_hyperplane_eq hsubP (supportFaceDir_nonempty P _)
        hdim_step (fun _ hx ↦ hx.2) hnot_all
      have hv_u : ⟪T.vertexPoint I (omnitruncationVec hQpoly P d), u (idx m_lo)⟫ =
          P.innerSupportFun (u (idx m_lo)) := by
        change ⟪T.vertexPoint I _, T.normals (idx m_lo)⟫ = _
        rw [T.inner_vertexPoint_eq hI _ (hidxI m_lo)]; dsimp only [omnitruncationVec]
        rw [hidx_dim m_lo, hd_zero _ (by dsimp only [m_lo]; omega), sub_zero]
      exact (Set.ext_iff.mp h_eq _).mp ⟨ih (by omega), hv_u⟩
  rw [hinj_dim i_k hi_k _ (hidxI ⟨k, by omega⟩) (by rw [hik_dim, hidx_dim])]
  have hk_fin : (⟨k, by omega⟩ : Fin n) = ⟨n - 1 - (n - 1 - k), by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hk_fin]; exact hdown (n - 1 - k) le_rfl

private lemma slack_of_mem_intrinsicInterior_face {n : ℕ}
    {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQpoly : IsPolytope (Q : Set (En n))) (hPpoly : IsPolytope (P : Set (En n)))
    (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q)
    {v : En n} {i j : Fin (properFacesFinset hQpoly).card}
    (hv_ii : v ∈ intrinsicInterior ℝ (supportFaceDir P (faceNormal hQpoly i)))
    (hd_le : affineDim (faceOfIdx hQpoly j) ≤ affineDim (faceOfIdx hQpoly i)) (hne : j ≠ i) :
    ⟪v, faceNormal hQpoly j⟫ < P.innerSupportFun (faceNormal hQpoly j) := by
  have hvP : v ∈ (P : Set (En n)) := (intrinsicInterior_subset hv_ii).1
  refine lt_of_le_of_ne (P.inner_le_innerSupportFun _ hvP) fun heq ↦ hne ?_
  have hFi_min := (eq_minimalFace_iff_mem_intrinsicInterior hPpoly
    (isFace_supportFaceDir P (faceNormal hQpoly i)) hvP).mpr hv_ii
  have hsub_P : supportFaceDir P (faceNormal hQpoly i) ⊆ supportFaceDir P (faceNormal hQpoly j) :=
    hFi_min ▸ minimalFace_subset (isFace_supportFaceDir P (faceNormal hQpoly j)) ⟨hvP, heq⟩
  have hsub_Q : faceOfIdx hQpoly i ⊆ faceOfIdx hQpoly j := by
    rw [faceOfIdx_eq_supportFaceDir, faceOfIdx_eq_supportFaceDir]
    exact (supportFaceDir_subset_iff_of_summand hQ hη hP).mp hsub_P
  refine (faceOfIdx_injective hQpoly ?_).symm
  by_contra hne_Q
  have := affineDim_strictMono_of_ssubset hQpoly (faceOfIdx_mem hQpoly i).1
    (faceOfIdx_mem hQpoly i).2.1 (faceOfIdx_mem hQpoly j).1 (hsub_Q.ssubset_of_ne hne_Q)
  omega

private lemma not_mem_inter_supportFaceDir_of_lt_depth {n : ℕ}
    {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQpoly : IsPolytope (Q : Set (En n))) (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q)
    {d : ℕ → ℝ} {k : ℕ} (hd_pos : ∀ m < k, 0 < d m) {x : En n}
    (hx_le : ∀ j, affineDim (faceOfIdx hQpoly j) < k →
      ⟪x, faceNormal hQpoly j⟫ ≤ omnitruncationVec hQpoly P d j)
    {i₁ i₂ : Fin (properFacesFinset hQpoly).card}
    (hi1_dim : affineDim (faceOfIdx hQpoly i₁) = k)
    (hn12 : ¬ (faceOfIdx hQpoly i₁ ⊆ faceOfIdx hQpoly i₂))
    (hx1 : x ∈ supportFaceDir P (faceNormal hQpoly i₁))
    (hx2 : x ∈ supportFaceDir P (faceNormal hQpoly i₂)) : False := by
  let G := faceOfIdx hQpoly i₁ ∩ faceOfIdx hQpoly i₂
  rcases G.eq_empty_or_nonempty with hG_emp | hG_ne
  · exact Set.eq_empty_iff_forall_notMem.mp (supportFaceDir_inter_empty_of_summand hη hP
      (by simpa [G, faceOfIdx_eq_supportFaceDir] using hG_emp)) x ⟨hx1, hx2⟩
  · have hG_face := (faceOfIdx_mem hQpoly i₁).1.inter (faceOfIdx_mem hQpoly i₂).1
    have hG_ss : G ⊂ faceOfIdx hQpoly i₁ :=
      Set.inter_subset_left.ssubset_of_ne fun heq ↦ hn12 (heq ▸ Set.inter_subset_right)
    have hG_neqQ : G ≠ (Q : Set (En n)) := fun heq ↦ (faceOfIdx_mem hQpoly i₁).2.2
      (Subset.antisymm (faceOfIdx_mem hQpoly i₁).1.subset (heq ▸ Set.inter_subset_left))
    obtain ⟨jG, hjG⟩ := exists_idx_of_properFace hQpoly hG_face hG_ne hG_neqQ
    have hjG_lt : affineDim (faceOfIdx hQpoly jG) < k := hjG ▸ hi1_dim ▸
      affineDim_strictMono_of_ssubset hQpoly hG_face hG_ne (faceOfIdx_mem hQpoly i₁).1 hG_ss
    have hinterP := supportFaceDir_inter_eq_of_summand hQ hη hP
      (by simpa [G, faceOfIdx_eq_supportFaceDir] using hG_ne)
      (by simpa [G, faceOfIdx_eq_supportFaceDir] using hjG.symm)
    have hxjG : x ∈ supportFaceDir P (faceNormal hQpoly jG) := hinterP ▸ ⟨hx1, hx2⟩
    have hle := hx_le jG hjG_lt; dsimp [omnitruncationVec] at hle
    linarith [hxjG.2, hd_pos _ hjG_lt]

private lemma exists_incomp_slack_bound {n : ℕ}
    {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQpoly : IsPolytope (Q : Set (En n))) (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q)
    {K_lt : Set (En n)} (hK_comp : IsCompact K_lt) (hK_ne : K_lt.Nonempty)
    (hK_sub : K_lt ⊆ (P : Set (En n))) {d₀ : ℕ → ℝ} {k : ℕ}
    (hd₀_pos : ∀ m < k, 0 < d₀ m)
    (hK_le : ∀ x ∈ K_lt, ∀ j, affineDim (faceOfIdx hQpoly j) < k →
      ⟪x, faceNormal hQpoly j⟫ ≤ omnitruncationVec hQpoly P d₀ j) :
    ∃ t₁ > 0, ∀ x ∈ K_lt, ∀ i₁ i₂,
      affineDim (faceOfIdx hQpoly i₁) = k → k ≤ affineDim (faceOfIdx hQpoly i₂) →
      ¬ (faceOfIdx hQpoly i₁ ⊆ faceOfIdx hQpoly i₂) →
      ¬ (faceOfIdx hQpoly i₂ ⊆ faceOfIdx hQpoly i₁) →
      t₁ < max (P.innerSupportFun (faceNormal hQpoly i₁) - ⟪x, faceNormal hQpoly i₁⟫)
        (P.innerSupportFun (faceNormal hQpoly i₂) - ⟪x, faceNormal hQpoly i₂⟫) := by
  classical
  let u := faceNormal hQpoly; let hP₀ (i) := P.innerSupportFun (u i)
  let Pairs := (Finset.univ ×ˢ Finset.univ).filter
    fun p : Fin (properFacesFinset hQpoly).card × Fin (properFacesFinset hQpoly).card ↦
      affineDim (faceOfIdx hQpoly p.1) = k ∧ k ≤ affineDim (faceOfIdx hQpoly p.2) ∧
      ¬ (faceOfIdx hQpoly p.1 ⊆ faceOfIdx hQpoly p.2) ∧
      ¬ (faceOfIdx hQpoly p.2 ⊆ faceOfIdx hQpoly p.1)
  have hpair_pos : ∀ p ∈ Pairs, ∃ μ > 0, ∀ x ∈ K_lt,
      μ < max (hP₀ p.1 - ⟪x, u p.1⟫) (hP₀ p.2 - ⟪x, u p.2⟫) := fun p hp ↦ by
    obtain ⟨_, hk1, _, hn12, _⟩ := Finset.mem_filter.mp hp
    let φ : En n → ℝ := fun x ↦ max (hP₀ p.1 - ⟪x, u p.1⟫) (hP₀ p.2 - ⟪x, u p.2⟫)
    have hφ_c : Continuous φ := (continuous_const.sub (continuous_id.inner continuous_const)).max
      (continuous_const.sub (continuous_id.inner continuous_const))
    obtain ⟨x_m, hx_m, hmin⟩ := hK_comp.exists_isMinOn hK_ne hφ_c.continuousOn
    have hxP := hK_sub hx_m
    have hpos : 0 < φ x_m := lt_of_le_of_ne
      ((sub_nonneg.mpr (P.inner_le_innerSupportFun _ hxP)).trans (le_max_left _ _)) fun heq0 ↦ by
        have hx1 : x_m ∈ supportFaceDir P (u p.1) := ⟨hxP, by
          have : hP₀ p.1 - ⟪x_m, u p.1⟫ ≤ 0 := heq0.symm ▸ le_max_left _ _
          linarith [P.inner_le_innerSupportFun (u p.1) hxP]⟩
        have hx2 : x_m ∈ supportFaceDir P (u p.2) := ⟨hxP, by
          have : hP₀ p.2 - ⟪x_m, u p.2⟫ ≤ 0 := heq0.symm ▸ le_max_right _ _
          linarith [P.inner_le_innerSupportFun (u p.2) hxP]⟩
        exact not_mem_inter_supportFaceDir_of_lt_depth hQpoly hQ hη hP hd₀_pos (hK_le x_m hx_m)
          hk1 hn12 hx1 hx2
    exact ⟨φ x_m / 2, half_pos hpos, fun x hx ↦ (half_lt_self hpos).trans_le (hmin hx)⟩
  by_cases hPne : Pairs.Nonempty
  · choose μ hμ_pos hμ_lt using hpair_pos
    let f (p) := if hp : p ∈ Pairs then μ p hp else 1
    refine ⟨Pairs.inf' hPne f, (Finset.lt_inf'_iff hPne).mpr fun p hp ↦ by simp [f, hp, hμ_pos],
      fun x hx i₁ i₂ h1 h2 hn1 hn2 ↦ ?_⟩
    have hp : (i₁, i₂) ∈ Pairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h1, h2, hn1, hn2⟩
    have hle : Pairs.inf' hPne f ≤ μ (i₁, i₂) hp := by
      have h1 := Finset.inf'_le f hp
      simp only [f, hp, ↓reduceDIte] at h1; exact h1
    exact lt_of_le_of_lt hle (hμ_lt (i₁, i₂) hp x hx)
  · exact ⟨1, zero_lt_one, fun _ _ i₁ i₂ h1 h2 hn1 hn2 ↦ absurd ⟨(i₁, i₂), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h1, h2, hn1, hn2⟩⟩ hPne⟩

private lemma exists_vertex_step_bound {n : ℕ} (hn : 1 ≤ n)
    {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQpoly : IsPolytope (Q : Set (En n))) (hintQ : (interior (Q : Set (En n))).Nonempty)
    (hPpoly : IsPolytope (P : Set (En n))) (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q)
    {d₀ : ℕ → ℝ} {k : ℕ} (hk_succ : k + 1 ≤ n - 1) (hd₀_zero : ∀ m ≥ k, d₀ m = 0)
    {I : Finset (Fin (properFacesFinset hQpoly).card)}
    (hI : I ∈ (omnitruncationType hn hQpoly hintQ).vertices)
    (hi_k_ex : ∃ i_k ∈ I, affineDim (faceOfIdx hQpoly i_k) = k ∧
      (omnitruncationType hn hQpoly hintQ).vertexPoint I (omnitruncationVec hQpoly P d₀) ∈
        intrinsicInterior ℝ (supportFaceDir P (faceNormal hQpoly i_k)))
    (hv₀_slack : ∀ j, affineDim (faceOfIdx hQpoly j) < k → j ∉ I →
      ⟪(omnitruncationType hn hQpoly hintQ).vertexPoint I (omnitruncationVec hQpoly P d₀),
        faceNormal hQpoly j⟫ < omnitruncationVec hQpoly P d₀ j) :
    let T := omnitruncationType hn hQpoly hintQ
    ∃ t_I > 0, ∀ t, 0 < t → t < t_I →
      (∃ i_next ∈ I, affineDim (faceOfIdx hQpoly i_next) = k + 1 ∧
        T.vertexPoint I (omnitruncationVec hQpoly P (Function.update d₀ k t)) ∈
          intrinsicInterior ℝ (supportFaceDir P (faceNormal hQpoly i_next))) ∧
      (∀ j, affineDim (faceOfIdx hQpoly j) < k + 1 → j ∉ I →
        ⟪T.vertexPoint I (omnitruncationVec hQpoly P (Function.update d₀ k t)),
          faceNormal hQpoly j⟫ < omnitruncationVec hQpoly P (Function.update d₀ k t) j) := by
  intro T; let u := faceNormal hQpoly; let dUpd (t : ℝ) := Function.update d₀ k t
  have hdim_P : ∀ i, affineDim (supportFaceDir P (u i)) = affineDim (faceOfIdx hQpoly i) := fun i ↦
    by rw [affineDim_def, vectorSpan_supportFaceDir_eq hQ hη hP (u i), ← affineDim_def,
         faceOfIdx_eq_supportFaceDir]
  have hcont_δ : Continuous (fun s : ℝ ↦ omnitruncationVec hQpoly P (dUpd s)) :=
    continuous_pi fun i ↦ continuous_const.sub (by
      by_cases hi : affineDim (faceOfIdx hQpoly i) = k
      · simp only [dUpd, hi, Function.update_self]; exact continuous_id
      · simp only [dUpd, Function.update_of_ne hi]; exact continuous_const)
  obtain ⟨i_k, hi_kI, hik_dim, hv₀_ii⟩ := hi_k_ex
  obtain ⟨_, hex_m, hmono⟩ := exists_idx_of_flag_dim hQpoly hintQ hI
  obtain ⟨i_next, hi_nextI, hinext_dim⟩ := hex_m ⟨k + 1, by omega⟩
  let F_k := supportFaceDir P (u i_k); let F_next := supportFaceDir P (u i_next)
  have hsubQ : faceOfIdx hQpoly i_k ⊆ faceOfIdx hQpoly i_next :=
    (hmono _ hi_kI _ hi_nextI).mp (by rw [hik_dim, hinext_dim]; exact Nat.le_succ k)
  have hsubP : F_k ⊆ F_next := (supportFaceDir_subset_iff_of_summand hQ hη hP).mpr
    (by simpa [u, faceOfIdx_eq_supportFaceDir] using hsubQ)
  have hdim_step : affineDim F_k + 1 = affineDim F_next := by
    rw [hdim_P, hdim_P, hik_dim, hinext_dim]
  have hnot_all : ∃ y ∈ F_next, ⟪y, u i_k⟫ < P.innerSupportFun (u i_k) := by
    by_contra hall; push Not at hall
    have heqP : F_next = F_k := Subset.antisymm (fun y hy ↦ ⟨hy.1,
      le_antisymm (P.inner_le_innerSupportFun _ hy.1) (hall y hy)⟩) hsubP
    have := congrArg affineDim heqP; omega
  have hev_step := eventually_mem_intrinsicInterior_of_facet_step
    (hPpoly.of_isFace (isFace_supportFaceDir P (u i_next))) hsubP hv₀_ii hdim_step
    (Subset.antisymm (fun x hx ↦ ⟨hsubP hx, hx.2⟩) (fun x hx ↦ ⟨hx.1.1, hx.2⟩))
    (fun y hy ↦ P.inner_le_innerSupportFun _ hy.1) hnot_all
  let vPath : ℝ → En n := fun t ↦ T.vertexPoint I (omnitruncationVec hQpoly P (dUpd t))
  have hv0_eq : omnitruncationVec hQpoly P (dUpd 0) = omnitruncationVec hQpoly P d₀ := by
    ext j; dsimp only [omnitruncationVec, dUpd]
    by_cases hm : affineDim (faceOfIdx hQpoly j) = k
    · rw [hm, Function.update_self, hd₀_zero k le_rfl]
    · rw [Function.update_of_ne hm]
  have hvPath0 : vPath 0 = T.vertexPoint I (omnitruncationVec hQpoly P d₀) :=
    congrArg (T.vertexPoint I) hv0_eq
  have hvPath_c : Continuous vPath := (T.continuous_vertexPoint I).comp hcont_δ
  have hev_ii := hvPath_c.continuousAt.eventually (hvPath0.symm ▸ hev_step)
  classical
  let Jset := Finset.univ.filter fun j ↦ affineDim (faceOfIdx hQpoly j) < k + 1 ∧ j ∉ I
  have hev_sl : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ Jset,
      ⟪vPath t, u j⟫ < omnitruncationVec hQpoly P (dUpd t) j :=
    (Filter.eventually_all_finset Jset).mpr fun j hj ↦ by
      obtain ⟨_, hj_lt, hjI⟩ := Finset.mem_filter.mp hj
      have h0_lt : ⟪vPath 0, u j⟫ < omnitruncationVec hQpoly P (dUpd 0) j := by
        rw [hvPath0, hv0_eq]
        by_cases hlt : affineDim (faceOfIdx hQpoly j) < k
        · exact hv₀_slack j hlt hjI
        · have hjk : affineDim (faceOfIdx hQpoly j) = k := by omega
          simp only [omnitruncationVec, hjk, hd₀_zero k le_rfl, sub_zero]
          exact slack_of_mem_intrinsicInterior_face hQpoly hPpoly hQ hη hP hv₀_ii
            (by omega) fun hjeq ↦ hjI (hjeq ▸ hi_kI)
      exact (hvPath_c.inner continuous_const).continuousAt.eventually_lt
        ((continuous_apply j).comp hcont_δ).continuousAt h0_lt
  obtain ⟨t_I, ht_I_pos, ht_I_ball⟩ := Metric.mem_nhds_iff.mp (hev_ii.and hev_sl)
  refine ⟨t_I, ht_I_pos, fun t ht_pos ht_lt ↦ ?_⟩
  obtain ⟨hii_imp, hslack_t⟩ := ht_I_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt)
  have hv_aff : vPath t ∈ affineSpan ℝ F_next :=
    vertexPoint_mem_affineSpan_of_zero_above hn hQpoly hintQ hQ hη hP hk_succ
      (fun m hm ↦ by
        dsimp only [dUpd]; rw [Function.update_of_ne (by omega), hd₀_zero m (by omega)])
      hI hi_nextI hinext_dim
  have hv_lt : ⟪vPath t, u i_k⟫ < P.innerSupportFun (u i_k) := by
    change ⟪T.vertexPoint I _, T.normals i_k⟫ < _
    rw [T.inner_vertexPoint_eq hI _ hi_kI]
    simp only [omnitruncationVec, hik_dim, dUpd, Function.update_self]; linarith
  exact ⟨⟨i_next, hi_nextI, hinext_dim, hii_imp hv_aff hv_lt⟩,
    fun j hj hjI ↦ hslack_t j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hjI⟩)⟩

private lemma exists_omnitruncation_depths {n : ℕ} (hn : 1 ≤ n)
    {A R Q P : ConvexBody (En n)} {η δCap : ℝ}
    (hQpoly : IsPolytope (Q : Set (En n))) (hintQ : (interior (Q : Set (En n))).Nonempty)
    (hPpoly : IsPolytope (P : Set (En n))) (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q)
    (hδCap_pos : 0 < δCap) {p₀ : En n} (hp₀P : p₀ ∈ (P : Set (En n)))
    (hp₀_slack : ∀ i, δCap < P.innerSupportFun (faceNormal hQpoly i) - ⟪p₀, faceNormal hQpoly i⟫) :
    ∀ k ≤ n - 1, ∃ d : ℕ → ℝ,
      (∀ m < k, 0 < d m ∧ d m < δCap) ∧ (∀ m ≥ k, d m = 0) ∧ Antitone d ∧
      (∀ x ∈ (P : Set (En n)),
        (∀ j, affineDim (faceOfIdx hQpoly j) < k →
          ⟪x, faceNormal hQpoly j⟫ ≤ omnitruncationVec hQpoly P d j) →
        ∀ i₁ i₂, affineDim (faceOfIdx hQpoly i₁) < k →
          affineDim (faceOfIdx hQpoly i₁) ≤ affineDim (faceOfIdx hQpoly i₂) →
          ¬ (faceOfIdx hQpoly i₁ ⊆ faceOfIdx hQpoly i₂) →
          ¬ (faceOfIdx hQpoly i₂ ⊆ faceOfIdx hQpoly i₁) →
          ⟪x, faceNormal hQpoly i₁⟫ < omnitruncationVec hQpoly P d i₁ ∨
            ⟪x, faceNormal hQpoly i₂⟫ <
              P.innerSupportFun (faceNormal hQpoly i₂) - d (affineDim (faceOfIdx hQpoly i₁))) ∧
      (∀ I ∈ (omnitruncationType hn hQpoly hintQ).vertices,
        (∃ i_k ∈ I, affineDim (faceOfIdx hQpoly i_k) = k ∧
          (omnitruncationType hn hQpoly hintQ).vertexPoint I (omnitruncationVec hQpoly P d) ∈
            intrinsicInterior ℝ (supportFaceDir P (faceNormal hQpoly i_k))) ∧
        (∀ j, affineDim (faceOfIdx hQpoly j) < k → j ∉ I →
          ⟪(omnitruncationType hn hQpoly hintQ).vertexPoint I (omnitruncationVec hQpoly P d),
            faceNormal hQpoly j⟫ < omnitruncationVec hQpoly P d j)) := by
  let T := omnitruncationType hn hQpoly hintQ; let u := faceNormal hQpoly
  have hdim_P : ∀ i, affineDim (supportFaceDir P (u i)) = affineDim (faceOfIdx hQpoly i) := fun i ↦
    by rw [affineDim_def, vectorSpan_supportFaceDir_eq hQ hη hP (u i), ← affineDim_def,
         faceOfIdx_eq_supportFaceDir]
  intro k; induction k with
  | zero =>
    intro _; refine ⟨fun _ ↦ 0, fun _ hm ↦ absurd hm (Nat.not_lt_zero _), fun _ _ ↦ rfl,
      antitone_const, fun _ _ _ _ _ hm ↦ absurd hm (Nat.not_lt_zero _),
      fun I hI ↦ ⟨?_, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩⟩
    obtain ⟨_, hex_m, _⟩ := exists_idx_of_flag_dim hQpoly hintQ hI
    obtain ⟨i₀, hi₀I, hi₀_dim⟩ := hex_m ⟨0, by omega⟩
    have hsub0 := affineDim_eq_zero_iff_subsingleton.mp (by rw [hdim_P, hi₀_dim])
    obtain ⟨z₀, hz₀⟩ := supportFaceDir_nonempty P (u i₀)
    have heq_sng : supportFaceDir P (u i₀) = {z₀} := Subset.antisymm
      (fun y hy ↦ Set.mem_singleton_iff.mpr (hsub0 hy hz₀)) (Set.singleton_subset_iff.mpr hz₀)
    have hv_aff := vertexPoint_mem_affineSpan_of_zero_above hn hQpoly hintQ hQ hη hP
      (Nat.zero_le _) (fun _ _ ↦ rfl) hI hi₀I hi₀_dim
    have hv_z0 : T.vertexPoint I (omnitruncationVec hQpoly P fun _ ↦ 0) = z₀ := by
      simpa [T, u, heq_sng] using hv_aff
    exact ⟨i₀, hi₀I, hi₀_dim, by rw [heq_sng, hv_z0, intrinsicInterior_singleton]; rfl⟩
  | succ k ih =>
    intro hk_succ
    obtain ⟨d₀, hd₀_pos, hd₀_zero, hd₀_anti, hd₀_incomp, hd₀_vtx⟩ := ih (by omega)
    let dUpd (t : ℝ) : ℕ → ℝ := Function.update d₀ k t
    let K_lt : Set (En n) := (P : Set (En n)) ∩
      ⋂ (j : Fin (properFacesFinset hQpoly).card) (_ : affineDim (faceOfIdx hQpoly j) < k),
        {x : En n | ⟪x, u j⟫ ≤ omnitruncationVec hQpoly P d₀ j}
    have hK_comp : IsCompact K_lt := P.isCompact.inter_right (isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ isClosed_le (continuous_id.inner continuous_const) continuous_const)
    have hp₀_K : p₀ ∈ K_lt := ⟨hp₀P, Set.mem_iInter₂.mpr fun j hj ↦ by
      change ⟪p₀, u j⟫ ≤ P.innerSupportFun (u j) - d₀ (affineDim (faceOfIdx hQpoly j))
      linarith [hp₀_slack j, (hd₀_pos _ hj).2]⟩
    obtain ⟨t₁, ht₁_pos, ht₁_incomp⟩ := exists_incomp_slack_bound hQpoly hQ hη hP hK_comp
      ⟨p₀, hp₀_K⟩ Set.inter_subset_left (fun m hm ↦ (hd₀_pos m hm).1)
      (fun _ hx j hj ↦ Set.mem_iInter₂.mp hx.2 j hj)
    have hex_vtx := fun I hI ↦ exists_vertex_step_bound hn hQpoly hintQ hPpoly hQ hη hP hk_succ
      hd₀_zero hI (hd₀_vtx I hI).1 (hd₀_vtx I hI).2
    classical
    choose tI htI_pos htI_spec using hex_vtx
    let t_vtx : ℝ := T.vertices.attach.inf' T.vertices_nonempty.attach fun I ↦ tI I.val I.property
    have ht_vtx_pos : 0 < t_vtx := (Finset.lt_inf'_iff _).mpr fun I _ ↦ htI_pos I.val I.property
    let prevMin : ℝ := if 0 < k then d₀ (k - 1) else δCap
    have hprev_pos : 0 < prevMin := by
      dsimp only [prevMin]; split_ifs with hk0
      · exact (hd₀_pos (k - 1) (by omega)).1
      · exact hδCap_pos
    let rawMin : ℝ := min (min δCap prevMin) (min t₁ t_vtx)
    have hraw_pos : 0 < rawMin := lt_min (lt_min hδCap_pos hprev_pos) (lt_min ht₁_pos ht_vtx_pos)
    let tk : ℝ := rawMin / 2; have htk_pos : 0 < tk := half_pos hraw_pos
    have htk_cap : tk < δCap :=
      (half_lt_self hraw_pos).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have htk_prev : tk < prevMin :=
      (half_lt_self hraw_pos).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have htk_t1 : tk < t₁ :=
      (half_lt_self hraw_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have htk_vtx : tk < t_vtx :=
      (half_lt_self hraw_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨dUpd tk, fun m hm ↦ ?_, fun m hm ↦ by
      simp [dUpd, show m ≠ k by omega, hd₀_zero m (by omega)], fun a b hab ↦ ?_,
      fun x hxP hx_le i₁ i₂ hi1_lt hi12 hn12 hn21 ↦ ?_, fun I hI ↦ htI_spec I hI tk htk_pos
        (lt_of_lt_of_le htk_vtx (Finset.inf'_le
          (f := fun J : {J // J ∈ T.vertices} ↦ tI J.val J.property)
          (Finset.mem_attach _ ⟨I, hI⟩)))⟩
    · by_cases hmk : m = k
      · subst hmk; simp [dUpd, htk_pos, htk_cap]
      · simp only [dUpd, Function.update_of_ne hmk]; exact hd₀_pos m (by omega)
    · dsimp only [dUpd]; by_cases hak : a = k
      · rw [hak, Function.update_self]; by_cases hbk : b = k
        · rw [hbk, Function.update_self]
        · rw [Function.update_of_ne hbk, hd₀_zero b (by omega)]; exact htk_pos.le
      · rw [Function.update_of_ne hak]; by_cases hbk : b = k
        · rw [hbk, Function.update_self]
          have hk0 : 0 < k := by omega
          exact (by simpa [prevMin, hk0] using htk_prev.le : tk ≤ d₀ (k - 1)).trans
            (hd₀_anti (by omega))
        · rw [Function.update_of_ne hbk]; exact hd₀_anti hab
    · have hx_le0 : ∀ j, affineDim (faceOfIdx hQpoly j) < k →
          ⟪x, u j⟫ ≤ omnitruncationVec hQpoly P d₀ j := fun j hj ↦ by
        simpa [omnitruncationVec, dUpd, Function.update_of_ne (ne_of_lt hj)] using
          hx_le j (by omega)
      by_cases hi1_k : affineDim (faceOfIdx hQpoly i₁) = k
      · rcases lt_max_iff.mp (lt_trans htk_t1
          (ht₁_incomp x ⟨hxP, Set.mem_iInter₂.mpr hx_le0⟩ i₁ i₂ hi1_k (hi1_k ▸ hi12) hn12 hn21))
          with h1 | h2
        · exact Or.inl (by simp only [omnitruncationVec, hi1_k, dUpd, Function.update_self]
                           linarith)
        · exact Or.inr (by simp only [hi1_k, dUpd, Function.update_self]; linarith)
      · have hi1_lt_k : affineDim (faceOfIdx hQpoly i₁) < k := by omega
        simpa [omnitruncationVec, dUpd, Function.update_of_ne (ne_of_lt hi1_lt_k)] using
          hd₀_incomp x hxP hx_le0 i₁ i₂ hi1_lt_k hi12 hn12 hn21

private lemma halfspacePolytope_eq_convexHull_flagVertices {n : ℕ} (hn : 1 ≤ n)
    {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQpoly : IsPolytope (Q : Set (En n))) (hintQ : (interior (Q : Set (En n))).Nonempty)
    (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q) {d : ℕ → ℝ}
    (hd_pos : ∀ m < n - 1, 0 < d m) (hd_zero : ∀ m ≥ n - 1, d m = 0) (hd_anti : Antitone d)
    (hd_incomp : ∀ x ∈ (P : Set (En n)),
      (∀ j, affineDim (faceOfIdx hQpoly j) < n - 1 →
        ⟪x, faceNormal hQpoly j⟫ ≤ omnitruncationVec hQpoly P d j) →
      ∀ i₁ i₂, affineDim (faceOfIdx hQpoly i₁) < n - 1 →
        affineDim (faceOfIdx hQpoly i₁) ≤ affineDim (faceOfIdx hQpoly i₂) →
        ¬ (faceOfIdx hQpoly i₁ ⊆ faceOfIdx hQpoly i₂) →
        ¬ (faceOfIdx hQpoly i₂ ⊆ faceOfIdx hQpoly i₁) →
        ⟪x, faceNormal hQpoly i₁⟫ < omnitruncationVec hQpoly P d i₁ ∨
          ⟪x, faceNormal hQpoly i₂⟫ <
            P.innerSupportFun (faceNormal hQpoly i₂) - d (affineDim (faceOfIdx hQpoly i₁)))
    (hsub_P : halfspacePolytope (omnitruncationType hn hQpoly hintQ).normals
      (omnitruncationVec hQpoly P d) ⊆ (P : Set (En n)))
    (hslack_all : ∀ I ∈ (omnitruncationType hn hQpoly hintQ).vertices, ∀ j ∉ I,
      ⟪(omnitruncationType hn hQpoly hintQ).vertexPoint I (omnitruncationVec hQpoly P d),
        (omnitruncationType hn hQpoly hintQ).normals j⟫ < omnitruncationVec hQpoly P d j) :
    let T := omnitruncationType hn hQpoly hintQ
    let h := omnitruncationVec hQpoly P d
    halfspacePolytope T.normals h =
      convexHull ℝ ((fun I ↦ T.vertexPoint I h) '' (T.vertices : Set _)) := by
  intro T h; let u := faceNormal hQpoly
  have hPh_comp := P.isCompact.of_isClosed_subset (isClosed_halfspacePolytope T.normals h) hsub_P
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_halfspacePolytope T.normals h))
  · rw [← hPh_comp.convexHull_extremePoints (convex_halfspacePolytope T.normals h)]
    refine convexHull_mono fun x hx_ext ↦ ?_
    have hx_mem := extremePoints_subset hx_ext; have hxP := hsub_P hx_mem
    classical
    let Act := Finset.univ.filter fun i ↦ ⟪x, T.normals i⟫ = h i
    have hAct_chain : ∀ i ∈ Act, ∀ j ∈ Act,
        faceOfIdx hQpoly i ⊆ faceOfIdx hQpoly j ∨ faceOfIdx hQpoly j ⊆ faceOfIdx hQpoly i := by
      intro i hi j hj; by_contra hnot; push Not at hnot; obtain ⟨hn1, hn2⟩ := hnot
      wlog hle : affineDim (faceOfIdx hQpoly i) ≤ affineDim (faceOfIdx hQpoly j) generalizing i j
      · exact this j hj i hi hn2 hn1 (by omega)
      have hxi : ⟪x, u i⟫ = h i := (Finset.mem_filter.mp hi).2
      have hxj : ⟪x, u j⟫ = h j := (Finset.mem_filter.mp hj).2
      by_cases hi_lt : affineDim (faceOfIdx hQpoly i) < n - 1
      · rcases hd_incomp x hxP (fun m _ ↦ hx_mem m) i j hi_lt hle hn1 hn2 with hlt1 | hlt2
        · linarith [show h i = omnitruncationVec hQpoly P d i from rfl]
        · linarith [hd_anti hle, show h j = P.innerSupportFun (u j) -
            d (affineDim (faceOfIdx hQpoly j)) from rfl]
      · have hi_lt_n := affineDim_faceOfIdx_lt hQpoly hintQ i
        have hj_lt_n := affineDim_faceOfIdx_lt hQpoly hintQ j
        have hi_eq : affineDim (faceOfIdx hQpoly i) = n - 1 := by omega
        have hj_eq : affineDim (faceOfIdx hQpoly j) = n - 1 := by omega
        exact not_mem_inter_supportFaceDir_of_lt_depth hQpoly hQ hη hP hd_pos
          (fun m _ ↦ hx_mem m) hi_eq hn1
          ⟨hxP, by simpa [h, omnitruncationVec, hi_eq, hd_zero (n - 1) le_rfl] using hxi⟩
          ⟨hxP, by simpa [h, omnitruncationVec, hj_eq, hd_zero (n - 1) le_rfl] using hxj⟩
    have hAct_le : Act.card ≤ n := by
      let dimOnAct : Act → Fin n :=
        fun a ↦ ⟨affineDim (faceOfIdx hQpoly a.val), affineDim_faceOfIdx_lt hQpoly hintQ a.val⟩
      simpa using Fintype.card_le_of_injective dimOnAct fun a b hab ↦ Subtype.ext
        (inj_affineDim_of_chain hQpoly hAct_chain a.val a.property b.val b.property
          (congrArg Fin.val hab))
    have hAct_ge : n ≤ Act.card := by
      let S_span := Submodule.span ℝ (T.normals '' (Act : Set _))
      have htop : S_span = ⊤ := by_contra fun hnot_top ↦ by
        have hbot_orth : S_spanᗮ ≠ ⊥ := fun hbot ↦ hnot_top (Submodule.eq_top_of_finrank_eq (by
          have h1 := Submodule.finrank_add_finrank_orthogonal S_span
          rwa [hbot, finrank_bot, add_zero] at h1))
        obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot_orth
        refine hw_ne (not_orth_of_extremePoint_halfspacePolytope hx_ext fun i hi ↦ ?_)
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S_span w).mp hw_mem (T.normals i)
          (Submodule.subset_span ⟨i, Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), rfl⟩)
      let combMap : (Act → ℝ) →ₗ[ℝ] En n :=
        { toFun := fun c ↦ ∑ a : Act, c a • T.normals a.val
          map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
      have hle_rng : S_span ≤ LinearMap.range combMap := by
        rw [Submodule.span_le]; rintro _ ⟨i, hiA, rfl⟩
        let a₀ : Act := ⟨i, Finset.mem_coe.mp hiA⟩
        refine ⟨fun a ↦ if a = a₀ then 1 else 0, ?_⟩
        change (∑ a : Act, (if a = a₀ then (1 : ℝ) else 0) • T.normals a.val) = T.normals i
        rw [Finset.sum_eq_single a₀]; · simp [a₀]
        · intro b _ hba; simp [hba]
        · exact fun ha ↦ absurd (Finset.mem_univ a₀) ha
      calc n = finrank ℝ (En n) := (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
        _ = finrank ℝ S_span := by rw [htop, finrank_top]
        _ ≤ finrank ℝ (LinearMap.range combMap) := Submodule.finrank_mono hle_rng
        _ ≤ finrank ℝ (Act → ℝ) := LinearMap.finrank_range_le combMap
        _ = Act.card := by simp
    have hAct_mem : Act ∈ T.vertices :=
      (mem_flagVerticesFinset_iff hQpoly).mpr ⟨le_antisymm hAct_le hAct_ge, hAct_chain⟩
    exact ⟨Act, hAct_mem,
      (T.eq_vertexPoint_of_inner_eq hAct_mem fun i hi ↦ (Finset.mem_filter.mp hi).2).symm⟩
  · rintro _ ⟨I, hI, rfl⟩ j
    exact if hj : j ∈ I then (T.inner_vertexPoint_eq hI h hj).le else (hslack_all I hI j hj).le

private lemma exists_omnitruncation_in_cone {n : ℕ} (hn : 1 ≤ n)
    {A R Q P : ConvexBody (En n)} {η : ℝ}
    (hQpoly : IsPolytope (Q : Set (En n))) (hintQ : (interior (Q : Set (En n))).Nonempty)
    (hA : IsPolytope (A : Set (En n))) (hQ : Q = A + R) (hη : 0 < η) (hP : P = A + η • Q)
    {ε' : ℝ} (hε' : 0 < ε') :
    let T := omnitruncationType hn hQpoly hintQ
    ∃ (h : Fin (properFacesFinset hQpoly).card → ℝ) (hh : h ∈ T.cone),
      dist P (T.convexBodyOfCone hh) < ε' := by
  intro T; let u := faceNormal hQpoly
  have hPpoly : IsPolytope (P : Set (En n)) := by
    rw [hP, ConvexBody.coe_add, ConvexBody.coe_smul]
    exact hA.add (hQpoly.image_linearMap (η • LinearMap.id))
  obtain ⟨p₀, hp₀_int⟩ := nonempty_interior_of_summand hintQ hη hP
  obtain ⟨r₀, hr₀, hball_p₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀_int)
  obtain ⟨M, hM⟩ := P.isBounded.subset_closedBall p₀
  let R_diam : ℝ := max M 1; have hR_pos : 0 < R_diam := by positivity
  have hR_diam : ∀ x ∈ P, ‖x - p₀‖ ≤ R_diam := fun x hx ↦
    (Metric.mem_closedBall.mp (hM hx)).trans (le_max_left M 1)
  have hp₀_slack : ∀ i, r₀ / 2 < P.innerSupportFun (u i) - ⟪p₀, u i⟫ := fun i ↦ by
    have hmem : p₀ + (r₀ * (3 / 4)) • u i ∈ (P : Set (En n)) := hball_p₀ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_faceNormal,
        mul_one, Real.norm_of_nonneg (by positivity)]; linarith)
    have hle := P.inner_le_innerSupportFun (u i) hmem
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_faceNormal,
      one_pow, mul_one] at hle; linarith
  let δCap : ℝ := min (r₀ / 4) (ε' * r₀ / (8 * R_diam))
  have hδCap_pos : 0 < δCap := lt_min (by positivity) (by positivity)
  obtain ⟨d, hd_pos, hd_zero, hd_anti, hd_incomp, hd_vtx⟩ :=
    exists_omnitruncation_depths hn hQpoly hintQ hPpoly hQ hη hP hδCap_pos (interior_subset hp₀_int)
      (fun i ↦ lt_of_le_of_lt (min_le_left _ _) (by linarith [hp₀_slack i])) (n - 1) le_rfl
  let h := omnitruncationVec hQpoly P d
  have hsub_P : halfspacePolytope T.normals h ⊆ (P : Set (En n)) := fun x hx ↦ by
    rw [coe_eq_iInter_facets_of_summand hQpoly hintQ hA hQ hη hP]; intro i hi_dim
    simpa [T, omnitruncationType, h, omnitruncationVec, hi_dim, hd_zero (n - 1) le_rfl] using hx i
  have hslack_all : ∀ I ∈ T.vertices, ∀ j ∉ I, ⟪T.vertexPoint I h, T.normals j⟫ < h j := by
    intro I hI j hjI
    obtain ⟨⟨i_top, hi_topI, hitop_dim, hv_ii⟩, hv_sl⟩ := hd_vtx I hI
    have hj_lt_n := affineDim_faceOfIdx_lt hQpoly hintQ j
    by_cases hlt : affineDim (faceOfIdx hQpoly j) < n - 1
    · exact hv_sl j hlt hjI
    · have hjeq : affineDim (faceOfIdx hQpoly j) = n - 1 := by omega
      simp only [h, omnitruncationVec, hjeq, hd_zero (n - 1) le_rfl, sub_zero]
      exact slack_of_mem_intrinsicInterior_face hQpoly hPpoly hQ hη hP hv_ii (by omega)
        fun hjeq' ↦ hjI (hjeq' ▸ hi_topI)
  have hp₀_in_int : p₀ ∈ interior (halfspacePolytope T.normals h) := by
    rw [T.mem_interior_halfspacePolytope_iff]; intro i
    change ⟪p₀, u i⟫ < P.innerSupportFun (u i) - d (affineDim (faceOfIdx hQpoly i))
    by_cases hi : affineDim (faceOfIdx hQpoly i) < n - 1
    · linarith [hp₀_slack i, (hd_pos _ hi).2, min_le_left (r₀ / 4) (ε' * r₀ / (8 * R_diam))]
    · rw [hd_zero _ (by omega)]; linarith [hp₀_slack i]
  have hPh_hull := halfspacePolytope_eq_convexHull_flagVertices hn hQpoly hintQ hQ hη hP
    (fun m hm ↦ (hd_pos m hm).1) hd_zero hd_anti hd_incomp hsub_P hslack_all
  have hh_cone : h ∈ T.cone := ⟨hslack_all, hPh_hull, ⟨p₀, hp₀_in_int⟩⟩
  refine ⟨h, hh_cone, ?_⟩
  rw [← ConvexBody.hausdorffDist_coe, T.coe_convexBodyOfCone]
  let lam : ℝ := ε' / (2 * R_diam); have hlam_pos : 0 < lam := by positivity
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos hε').le ?_
    fun y hy ↦ ⟨y, hsub_P hy, by simp [(half_pos hε').le]⟩) (half_lt_self hε')
  intro x hx
  by_cases hlam_ge1 : 1 ≤ lam
  · refine ⟨p₀, interior_subset hp₀_in_int, ?_⟩
    have h1 : R_diam ≤ ε' / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R_diam)] at hlam_ge1; linarith
    rw [dist_eq_norm]; exact (hR_diam x hx).trans h1
  · push Not at hlam_ge1
    refine ⟨lam • p₀ + (1 - lam) • x, fun i ↦ ?_, ?_⟩
    · change ⟪lam • p₀ + (1 - lam) • x, u i⟫ ≤
        P.innerSupportFun (u i) - d (affineDim (faceOfIdx hQpoly i))
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hx_le := P.inner_le_innerSupportFun (u i) hx; have hp₀_lt := hp₀_slack i
      by_cases hi : affineDim (faceOfIdx hQpoly i) < n - 1
      · have hd_lt := (hd_pos _ hi).2.trans_le (min_le_right _ _)
        have hlam_r0 : ε' * r₀ / (8 * R_diam) < lam * (r₀ / 2) := by
          dsimp [lam]; field_simp [hR_pos.ne']; nlinarith
        nlinarith [sub_pos.mpr hlam_ge1]
      · rw [hd_zero _ (by omega)]; nlinarith [sub_pos.mpr hlam_ge1]
    · rw [dist_eq_norm, show x - (lam • p₀ + (1 - lam) • x) = lam • (x - p₀) by module,
        norm_smul, Real.norm_of_nonneg hlam_pos.le]
      calc lam * ‖x - p₀‖ ≤ lam * R_diam := mul_le_mul_of_nonneg_left (hR_diam x hx) hlam_pos.le
        _ = ε' / 2 := by dsimp [lam]; field_simp [hR_pos.ne']

end OmnitruncationDepths

/-! ### Section 4: Simultaneous simple polytope approximation and concrete witness -/

section MainApproximation

/-- Every positive dimension `1 ≤ n` admits a `SimplePolytopeType` with nonempty realization
cone. -/
theorem exists_simplePolytopeType_cone_nonempty {n : ℕ} (hn : 1 ≤ n) :
    ∃ (N : ℕ) (T : SimplePolytopeType n N), T.cone.Nonempty := by
  let Q := crossPolytopeBody hn
  have hQpoly := isPolytope_crossPolytopeBody hn
  have hintQ := nonempty_interior_crossPolytopeBody hn
  obtain ⟨h, hh, _⟩ := exists_omnitruncation_in_cone hn hQpoly hintQ hQpoly (add_zero Q).symm
    zero_lt_one (rfl : Q + (1 : ℝ) • Q = Q + (1 : ℝ) • Q) zero_lt_one
  exact ⟨(properFacesFinset hQpoly).card, omnitruncationType hn hQpoly hintQ, ⟨h, hh⟩⟩

/-- **Schneider's Simultaneous Simple Polytope Approximation Theorem** (Schneider, *Convex Bodies:
The Brunn–Minkowski Theory*, 2nd ed., Theorem 2.4.15; Proposition `prop:mv-simple-polytope-props`
(iv)): for `1 ≤ n`, any finite family `K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))`, and any
`0 < ε`, there exists a single simple polytope combinatorial type `T : SimplePolytopeType n N` and
support vectors `h : Fin m → Fin N → ℝ` in the open cone `T.cone` approximating each `K r` within
Hausdorff distance `ε`. -/
theorem exists_simplePolytopeType_approx {n m : ℕ} (hn : 1 ≤ n)
    (K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (T : SimplePolytopeType n N) (h : Fin m → (Fin N → ℝ)),
      ∃ hh : ∀ r : Fin m, h r ∈ T.cone,
        ∀ r : Fin m, dist (K r) (T.convexBodyOfCone (hh r)) < ε := by
  have hε3 : 0 < ε / 3 := by positivity
  choose Qr hQr_poly hQr_dist using fun r : Fin m ↦ exists_polytope_dist_lt (K r) hε3
  let Q : ConvexBody (En n) := crossPolytopeBody hn + ∑ s : Fin m, Qr s
  have hQpoly : IsPolytope (Q : Set (En n)) := by
    rw [ConvexBody.coe_add]; exact (isPolytope_crossPolytopeBody hn).add
      (isPolytope_finset_sum Finset.univ Qr fun s _ ↦ hQr_poly s)
  have hintQ : (interior (Q : Set (En n))).Nonempty :=
    nonempty_interior_of_summand (nonempty_interior_crossPolytopeBody hn) zero_lt_one
      (by rw [one_smul, add_comm] : Q = (∑ s : Fin m, Qr s) + (1 : ℝ) • crossPolytopeBody hn)
  obtain ⟨M, hM⟩ := Q.isBounded.subset_closedBall (0 : En n)
  let R_Q : ℝ := max M 1; have hRQ_pos : 0 < R_Q := by positivity
  have hQ_norm : ∀ x ∈ Q, ‖x‖ ≤ R_Q := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hM hx)).trans (le_max_left M 1)
  let η : ℝ := ε / (6 * R_Q); have hη_pos : 0 < η := by positivity
  let T := omnitruncationType hn hQpoly hintQ
  have hex_r : ∀ r : Fin m, ∃ (hr : Fin (properFacesFinset hQpoly).card → ℝ) (hhr : hr ∈ T.cone),
      dist (K r) (T.convexBodyOfCone hhr) < ε := fun r ↦ by
    classical
    let Rr : ConvexBody (En n) := crossPolytopeBody hn + ∑ s ∈ Finset.univ.erase r, Qr s
    have hQ_decomp : Q = Qr r + Rr := by
      dsimp only [Q, Rr]; rw [← Finset.add_sum_erase Finset.univ Qr (Finset.mem_univ r)]; abel
    let Pr : ConvexBody (En n) := Qr r + η • Q
    have hdist_QP : dist (Qr r) Pr < ε / 3 := by
      have hle := dist_add_smul_le (Qr r) Q hη_pos.le hRQ_pos.le hQ_norm
      have heq : η * R_Q = ε / 6 := by dsimp [η]; field_simp [hRQ_pos.ne']
      linarith
    obtain ⟨hr, hhr, hdist_PT⟩ :=
      exists_omnitruncation_in_cone hn hQpoly hintQ (hQr_poly r) hQ_decomp hη_pos rfl hε3
    exact ⟨hr, hhr, (dist_triangle4 (K r) (Qr r) Pr (T.convexBodyOfCone hhr)).trans_lt
      (by linarith [hQr_dist r])⟩
  choose h hh hdist using hex_r
  exact ⟨(properFacesFinset hQpoly).card, T, h, hh, hdist⟩

/-- Concrete 2D `[Nontrivial]` witness: the closed unit disk `ConvexBody.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)` can be approximated within Hausdorff distance `1` by a simple polytope
realized in the open cone of a `SimplePolytopeType`. -/
theorem exists_simplePolytopeType_approx_closedBall_fin_two :
    ∃ (N : ℕ) (T : SimplePolytopeType 2 N) (h : Fin N → ℝ) (hh : h ∈ T.cone),
      dist (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one)
        (T.convexBodyOfCone hh) < 1 := by
  obtain ⟨N, T, h, hh, hdist⟩ := exists_simplePolytopeType_approx (by decide : 1 ≤ 2)
    (fun _ : Fin 1 ↦ ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) zero_lt_one
  exact ⟨N, T, h 0, hh 0, hdist 0⟩

end MainApproximation

end Convex
