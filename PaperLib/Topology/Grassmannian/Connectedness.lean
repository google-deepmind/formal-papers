module

public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Grassmannian
public import TauCeti.Topology.Grassmannian.Infinite.Basic
public import TauCeti.Topology.Grassmannian.Infinite.Classification
public import TauCeti.Topology.Grassmannian.Infinite.ClassifyingCoordinates
public import TauCeti.Topology.Grassmannian.Infinite.Projectivization
public import TauCeti.Topology.Grassmannian.Infinite.Representable
public import TauCeti.Topology.Grassmannian.Infinite.Stabilization
public import TauCeti.Topology.Grassmannian.Infinite.Tautological
public import TauCeti.Topology.Grassmannian.Oriented
public import TauCeti.Topology.Grassmannian.Orthonormal
public import TauCeti.Topology.Grassmannian.StiefelFibration.ForgetLast

import PaperLib.Topology.Grassmannian.Homogeneous

/-!
# Connectedness, Rank-One Covers, and Infinite Grassmannian Topology

This module establishes the connectedness dichotomies of finite real and complex Stiefel manifolds,
unoriented Grassmannians, and oriented real Grassmannians; compares rank-one real Grassmannian and
oriented Grassmannian models with real projective space and the unit sphere; and proves
path-connectedness, compact-stage exhaustion and factorization, and positive-rank nontriviality for
the infinite Grassmannians.

## Main declarations

- `TauCeti.finiteOrthonormalFrame.instUniqueZero`,
  `TauCeti.finiteOrthonormalFrame.isEmpty_iff_lt`,
  `TauCeti.finiteOrthonormalFrame.tfae_pathConnectedSpace_complex`,
  `TauCeti.finiteOrthonormalFrame.pathConnectedSpace_complex_iff`,
  `TauCeti.finiteOrthonormalFrame.connectedSpace_complex_iff`,
  `TauCeti.finiteOrthonormalFrame.not_connectedSpace_real_self_of_pos`,
  `TauCeti.finiteOrthonormalFrame.tfae_pathConnectedSpace_real`,
  `TauCeti.finiteOrthonormalFrame.pathConnectedSpace_real_iff`,
  `TauCeti.finiteOrthonormalFrame.connectedSpace_real_iff`: connectedness regimes of complex and
  real Stiefel manifolds $V_r(\mathbb{K}^N)$.
- `TauCeti.finiteGrassmannian.instPreconnectedSpaceReal`,
  `TauCeti.finiteGrassmannian.instPreconnectedSpaceComplex`,
  `TauCeti.finiteGrassmannian.tfae_pathConnectedSpace_real`,
  `TauCeti.finiteGrassmannian.pathConnectedSpace_real_iff`,
  `TauCeti.finiteGrassmannian.connectedSpace_real_iff`,
  `TauCeti.finiteGrassmannian.pathConnectedSpace_real_of_le`,
  `TauCeti.finiteGrassmannian.tfae_pathConnectedSpace_complex`,
  `TauCeti.finiteGrassmannian.pathConnectedSpace_complex_iff`,
  `TauCeti.finiteGrassmannian.connectedSpace_complex_iff`,
  `TauCeti.finiteGrassmannian.pathConnectedSpace_complex_of_le`: preconnectedness and connectedness
  dichotomies of finite unoriented Grassmannians $\mathrm{Gr}_r(\mathbb{K}^N)$.
- `TauCeti.finiteOrientedGrassmannian.nonempty_iff_le`,
  `TauCeti.finiteOrientedGrassmannian.isEmpty_iff_lt`,
  `TauCeti.finiteOrientedGrassmannian.finite_fullRank`,
  `TauCeti.finiteOrientedGrassmannian.discreteTopology_fullRank`,
  `TauCeti.finiteOrientedGrassmannian.nontrivial_fullRank`,
  `TauCeti.finiteOrientedGrassmannian.not_connectedSpace_fullRank`,
  `TauCeti.finiteOrientedGrassmannian.tfae_pathConnectedSpace`,
  `TauCeti.finiteOrientedGrassmannian.pathConnectedSpace_iff`,
  `TauCeti.finiteOrientedGrassmannian.connectedSpace_iff`,
  `TauCeti.finiteOrientedGrassmannian.pathConnectedSpace_of_lt`: full-rank two-point discreteness
  and connectedness dichotomy of finite oriented real Grassmannians
  $\widetilde{\mathrm{Gr}}_r(\mathbb{R}^N)$.
- `TauCeti.RealProjectiveSpace.homeomorphFiniteGrassmannian_mk_eq_frameSpan`,
  `TauCeti.RealProjectiveSpace.homeomorphFiniteGrassmannian_symm_frameSpan`,
  `TauCeti.RealProjectiveSpace.mem_toEuclidean_homeomorphFiniteGrassmannian_mk`,
  `TauCeti.finiteOrientedGrassmannian.sphereHomeomorph`,
  `TauCeti.finiteOrientedGrassmannian.sphereHomeomorph_apply`,
  `TauCeti.finiteOrientedGrassmannian.sphereHomeomorph_symm_orientedFrameSpan`,
  `TauCeti.finiteOrientedGrassmannian.forget_sphereHomeomorph`,
  `TauCeti.finiteOrientedGrassmannian.sphereHomeomorph_neg`: rank-one frame/Euclidean formulas for
  $\mathbb{RP}^n \simeq_t \mathrm{Gr}_1(\mathbb{R}^{n+1})$ and the homeomorphism
  $S^n \simeq_t \widetilde{\mathrm{Gr}}_1(\mathbb{R}^{n+1})$ intertwining the antipodal quotient and
  orientation-reversing deck involution.
- `TauCeti.infiniteGrassmannian.instPathConnectedSpaceReal`,
  `TauCeti.infiniteGrassmannian.instPathConnectedSpaceComplex`,
  `TauCeti.infiniteGrassmannian.exists_subset_range_toInfinite_of_isCompact`,
  `TauCeti.infiniteGrassmannian.exists_continuous_factor_toInfinite`,
  `TauCeti.infiniteGrassmannian.instNontrivialSucc`: path-connectedness, compact-stage exhaustion
  and factorization, and positive-rank nontriviality of $\mathrm{Gr}_k(\mathbb{K}^\infty)$.

## References

* Shingyu Leung, *Geodesic Interpolation on the Grassmann Manifold: GLERP and Recursive GIDER
  Interpolants*, arXiv:2606.16463 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix Metric Set Topology

namespace TauCeti

/-! ### 1. Connectedness dichotomies for Stiefel and Grassmannian spaces -/

namespace finiteOrthonormalFrame

section General

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

variable (𝕜 N) in
/-- In rank zero, the empty tuple is the unique orthonormal frame in `Fin N → 𝕜`. -/
instance instUniqueZero : Unique (finiteOrthonormalFrame 𝕜 0 N) :=
  uniqueOfSubsingleton (standard 𝕜 (Nat.zero_le N))

/-- There is no orthonormal `r`-frame in `Fin N → 𝕜` if and only if `N < r`. -/
theorem isEmpty_iff_lt : IsEmpty (finiteOrthonormalFrame 𝕜 r N) ↔ N < r := by
  rw [← not_nonempty_iff, nonempty_iff_le, not_le]

end General

section Complex

/-- Equivalence of path-connectedness, connectedness, and `r ≤ N` for the complex Stiefel manifold
`finiteOrthonormalFrame ℂ r N`. -/
theorem tfae_pathConnectedSpace_complex (r N : ℕ) :
    List.TFAE
      [PathConnectedSpace (finiteOrthonormalFrame ℂ r N),
       ConnectedSpace (finiteOrthonormalFrame ℂ r N),
       r ≤ N] := by
  tfae_have 1 → 2 := fun h ↦ @PathConnectedSpace.connectedSpace _ _ h
  tfae_have 2 → 3 := fun h ↦ nonempty_iff_le.1 h.toNonempty
  tfae_have 3 → 1 := pathConnectedSpace_complex
  tfae_finish

/-- The complex Stiefel manifold `finiteOrthonormalFrame ℂ r N` is path-connected if and only if
`r ≤ N`. -/
theorem pathConnectedSpace_complex_iff {r N : ℕ} :
    PathConnectedSpace (finiteOrthonormalFrame ℂ r N) ↔ r ≤ N :=
  (tfae_pathConnectedSpace_complex r N).out 1 3

/-- The complex Stiefel manifold `finiteOrthonormalFrame ℂ r N` is connected if and only if
`r ≤ N`. -/
theorem connectedSpace_complex_iff {r N : ℕ} :
    ConnectedSpace (finiteOrthonormalFrame ℂ r N) ↔ r ≤ N :=
  (tfae_pathConnectedSpace_complex r N).out 2 3

end Complex

section Real

/-- For `0 < N`, the full-rank real Stiefel manifold `finiteOrthonormalFrame ℝ N N` is
disconnected, since `O(N) ≃ₜ V_N(ℝ^N)` carries `det` onto both `+1` and `-1`. -/
theorem not_connectedSpace_real_self_of_pos {N : ℕ} (hN : 0 < N) :
    ¬ ConnectedSpace (finiteOrthonormalFrame ℝ N N) := by
  intro hconn
  have : ConnectedSpace (unitaryGroup (Fin N) ℝ) :=
    (unitaryHomeomorph ℝ N).symm.surjective.connectedSpace
      (unitaryHomeomorph ℝ N).symm.continuous
  let i₀ : Fin N := ⟨0, hN⟩
  let d : Fin N → ℝ := Function.update 1 i₀ (-1)
  have hd (i : Fin N) : d i * d i = 1 := by
    by_cases hi : i = i₀
    · simp [d, hi]
    · simp [d, Function.update_of_ne hi]
  let R : unitaryGroup (Fin N) ℝ := ⟨diagonal d, mem_unitaryGroup_iff.2 <| by
    rw [star_eq_conjTranspose, diagonal_conjTranspose, star_trivial,
      diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hd)⟩
  have hdetR : (R : Matrix (Fin N) (Fin N) ℝ).det = -1 := by
    simp [R, d, det_diagonal, Finset.prod_update_of_mem]
  have hcont : Continuous fun A : unitaryGroup (Fin N) ℝ ↦
      (A : Matrix (Fin N) (Fin N) ℝ).det :=
    continuous_subtypeVal.matrix_det
  obtain ⟨A, hA0⟩ : (0 : ℝ) ∈ range fun A : unitaryGroup (Fin N) ℝ ↦
      (A : Matrix (Fin N) (Fin N) ℝ).det :=
    intermediate_value_univ R 1 hcont (by simp [hdetR])
  have hsq : (A : Matrix (Fin N) (Fin N) ℝ).det * (A : Matrix (Fin N) (Fin N) ℝ).det = 1 := by
    simpa using (det_of_mem_unitary A.property).2
  dsimp only at hA0
  rw [hA0, zero_mul] at hsq
  exact zero_ne_one hsq

/-- Equivalence of path-connectedness, connectedness, and `r = 0 ∨ r < N` for the real Stiefel
manifold `finiteOrthonormalFrame ℝ r N`. -/
theorem tfae_pathConnectedSpace_real (r N : ℕ) :
    List.TFAE
      [PathConnectedSpace (finiteOrthonormalFrame ℝ r N),
       ConnectedSpace (finiteOrthonormalFrame ℝ r N),
       r = 0 ∨ r < N] := by
  tfae_have 1 → 2 := fun h ↦ @PathConnectedSpace.connectedSpace _ _ h
  tfae_have 2 → 3 := by
    intro h
    have hle : r ≤ N := nonempty_iff_le.1 h.toNonempty
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inl rfl
    · refine Or.inr (lt_of_le_of_ne hle ?_)
      rintro rfl
      exact not_connectedSpace_real_self_of_pos (Nat.pos_of_ne_zero hr0) h
  tfae_have 3 → 1 := by
    rintro (rfl | hlt)
    · infer_instance
    · exact pathConnectedSpace hlt
  tfae_finish

/-- The real Stiefel manifold `finiteOrthonormalFrame ℝ r N` is path-connected if and only if
`r = 0 ∨ r < N`. -/
theorem pathConnectedSpace_real_iff {r N : ℕ} :
    PathConnectedSpace (finiteOrthonormalFrame ℝ r N) ↔ r = 0 ∨ r < N :=
  (tfae_pathConnectedSpace_real r N).out 1 3

/-- The real Stiefel manifold `finiteOrthonormalFrame ℝ r N` is connected if and only if
`r = 0 ∨ r < N`. -/
theorem connectedSpace_real_iff {r N : ℕ} :
    ConnectedSpace (finiteOrthonormalFrame ℝ r N) ↔ r = 0 ∨ r < N :=
  (tfae_pathConnectedSpace_real r N).out 2 3

end Real

end finiteOrthonormalFrame

namespace finiteGrassmannian

section Connectedness

variable {r N : ℕ}

/-- For `r ≤ N`, the finite real Grassmannian `finiteGrassmannian ℝ r N` is path-connected. -/
theorem pathConnectedSpace_real_of_le (h : r ≤ N) :
    PathConnectedSpace (finiteGrassmannian ℝ r N) := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · have : PathConnectedSpace (finiteOrthonormalFrame ℝ r N) :=
      finiteOrthonormalFrame.pathConnectedSpace hlt
    exact frameSpan_toFullRankFrame_surjective.pathConnectedSpace
      (continuous_frameSpan.comp finiteOrthonormalFrame.continuous_toFullRankFrame)
  · have : Unique (finiteGrassmannian ℝ r r) :=
      uniqueOfSubsingleton ((nonempty_iff_le (𝕜 := ℝ)).2 le_rfl).some
    infer_instance

/-- For `r ≤ N`, the finite complex Grassmannian `finiteGrassmannian ℂ r N` is
path-connected. -/
theorem pathConnectedSpace_complex_of_le (h : r ≤ N) :
    PathConnectedSpace (finiteGrassmannian ℂ r N) := by
  have : PathConnectedSpace (finiteOrthonormalFrame ℂ r N) :=
    finiteOrthonormalFrame.pathConnectedSpace_complex h
  exact frameSpan_toFullRankFrame_surjective.pathConnectedSpace
    (continuous_frameSpan.comp finiteOrthonormalFrame.continuous_toFullRankFrame)

/-- Every finite real Grassmannian `finiteGrassmannian ℝ r N` is preconnected (including the empty
ranks `N < r`). -/
instance instPreconnectedSpaceReal (r N : ℕ) :
    PreconnectedSpace (finiteGrassmannian ℝ r N) := by
  rcases le_or_gt r N with h | h
  · have := pathConnectedSpace_real_of_le h
    infer_instance
  · have := isEmpty_of_lt (𝕜 := ℝ) h
    infer_instance

/-- Every finite complex Grassmannian `finiteGrassmannian ℂ r N` is preconnected (including the
empty ranks `N < r`). -/
instance instPreconnectedSpaceComplex (r N : ℕ) :
    PreconnectedSpace (finiteGrassmannian ℂ r N) := by
  rcases le_or_gt r N with h | h
  · have := pathConnectedSpace_complex_of_le h
    infer_instance
  · have := isEmpty_of_lt (𝕜 := ℂ) h
    infer_instance

/-- Equivalence of path-connectedness, connectedness, and `r ≤ N` for the finite real Grassmannian
`finiteGrassmannian ℝ r N`. -/
theorem tfae_pathConnectedSpace_real (r N : ℕ) :
    List.TFAE
      [PathConnectedSpace (finiteGrassmannian ℝ r N),
       ConnectedSpace (finiteGrassmannian ℝ r N),
       r ≤ N] := by
  tfae_have 1 → 2 := fun h ↦ @PathConnectedSpace.connectedSpace _ _ h
  tfae_have 2 → 3 := fun h ↦ nonempty_iff_le.1 h.toNonempty
  tfae_have 3 → 1 := pathConnectedSpace_real_of_le
  tfae_finish

/-- The finite real Grassmannian `finiteGrassmannian ℝ r N` is path-connected if and only if
`r ≤ N`. -/
theorem pathConnectedSpace_real_iff {r N : ℕ} :
    PathConnectedSpace (finiteGrassmannian ℝ r N) ↔ r ≤ N :=
  (tfae_pathConnectedSpace_real r N).out 1 3

/-- The finite real Grassmannian `finiteGrassmannian ℝ r N` is connected if and only if
`r ≤ N`. -/
theorem connectedSpace_real_iff {r N : ℕ} :
    ConnectedSpace (finiteGrassmannian ℝ r N) ↔ r ≤ N :=
  (tfae_pathConnectedSpace_real r N).out 2 3

/-- Equivalence of path-connectedness, connectedness, and `r ≤ N` for the finite complex
Grassmannian `finiteGrassmannian ℂ r N`. -/
theorem tfae_pathConnectedSpace_complex (r N : ℕ) :
    List.TFAE
      [PathConnectedSpace (finiteGrassmannian ℂ r N),
       ConnectedSpace (finiteGrassmannian ℂ r N),
       r ≤ N] := by
  tfae_have 1 → 2 := fun h ↦ @PathConnectedSpace.connectedSpace _ _ h
  tfae_have 2 → 3 := fun h ↦ nonempty_iff_le.1 h.toNonempty
  tfae_have 3 → 1 := pathConnectedSpace_complex_of_le
  tfae_finish

/-- The finite complex Grassmannian `finiteGrassmannian ℂ r N` is path-connected if and only if
`r ≤ N`. -/
theorem pathConnectedSpace_complex_iff {r N : ℕ} :
    PathConnectedSpace (finiteGrassmannian ℂ r N) ↔ r ≤ N :=
  (tfae_pathConnectedSpace_complex r N).out 1 3

/-- The finite complex Grassmannian `finiteGrassmannian ℂ r N` is connected if and only if
`r ≤ N`. -/
theorem connectedSpace_complex_iff {r N : ℕ} :
    ConnectedSpace (finiteGrassmannian ℂ r N) ↔ r ≤ N :=
  (tfae_pathConnectedSpace_complex r N).out 2 3

end Connectedness

end finiteGrassmannian

namespace finiteOrientedGrassmannian

section Connectedness

variable {r : ℕ+} {N : ℕ}

/-- The finite oriented real Grassmannian `finiteOrientedGrassmannian r N` is nonempty if and only
if `(r : ℕ) ≤ N`. -/
theorem nonempty_iff_le : Nonempty (finiteOrientedGrassmannian r N) ↔ (r : ℕ) ≤ N :=
  ⟨fun ⟨p⟩ ↦ (finiteGrassmannian.nonempty_iff_le (𝕜 := ℝ)).1 ⟨forget p⟩,
    fun h ↦ ⟨orientedFrameSpan (finiteOrthonormalFrame.standard ℝ h).toFullRankFrame⟩⟩

/-- The finite oriented real Grassmannian `finiteOrientedGrassmannian r N` is empty if and only if
`N < (r : ℕ)`. -/
theorem isEmpty_iff_lt : IsEmpty (finiteOrientedGrassmannian r N) ↔ N < (r : ℕ) := by
  rw [← not_nonempty_iff, nonempty_iff_le, not_le]

/-- In full ambient rank, `finiteOrientedGrassmannian r r` is finite (of cardinality `2`). -/
theorem finite_fullRank : Finite (finiteOrientedGrassmannian r r) :=
  finite_univ_iff.1 (finite_of_encard_eq_coe encard_univ_fullRank)

/-- In full ambient rank, `finiteOrientedGrassmannian r r` carries the discrete topology. -/
theorem discreteTopology_fullRank : DiscreteTopology (finiteOrientedGrassmannian r r) :=
  have := finite_fullRank (r := r)
  inferInstance

/-- In full ambient rank, `finiteOrientedGrassmannian r r` has two distinct orientations. -/
theorem nontrivial_fullRank : Nontrivial (finiteOrientedGrassmannian r r) := by
  obtain ⟨x, y, hxy, -⟩ := encard_eq_two.1 (encard_univ_fullRank (r := r))
  exact ⟨x, y, hxy⟩

/-- In full ambient rank, `finiteOrientedGrassmannian r r` is disconnected. -/
theorem not_connectedSpace_fullRank : ¬ ConnectedSpace (finiteOrientedGrassmannian r r) := by
  have := discreteTopology_fullRank (r := r)
  obtain ⟨x, y, hxy⟩ := nontrivial_fullRank (r := r)
  intro hconn
  exact hxy (isPreconnected_univ.constant (Y := finiteOrientedGrassmannian r r)
    continuousOn_id trivial trivial)

/-- For `(r : ℕ) < N`, the finite oriented real Grassmannian `finiteOrientedGrassmannian r N` is
path-connected as the continuous image of `finiteOrthonormalFrame ℝ r N`. -/
theorem pathConnectedSpace_of_lt (h : (r : ℕ) < N) :
    PathConnectedSpace (finiteOrientedGrassmannian r N) := by
  have : PathConnectedSpace (finiteOrthonormalFrame ℝ r N) :=
    finiteOrthonormalFrame.pathConnectedSpace h
  exact surjective_orientedFrameSpan_toFullRankFrame.pathConnectedSpace
    (continuous_orientedFrameSpan.comp finiteOrthonormalFrame.continuous_toFullRankFrame)

/-- Equivalence of path-connectedness, connectedness, and `(r : ℕ) < N` for the finite oriented
real Grassmannian `finiteOrientedGrassmannian r N`. -/
theorem tfae_pathConnectedSpace (r : ℕ+) (N : ℕ) :
    List.TFAE
      [PathConnectedSpace (finiteOrientedGrassmannian r N),
       ConnectedSpace (finiteOrientedGrassmannian r N),
       (r : ℕ) < N] := by
  tfae_have 1 → 2 := fun h ↦ @PathConnectedSpace.connectedSpace _ _ h
  tfae_have 2 → 3 := by
    intro h
    have hle : (r : ℕ) ≤ N := nonempty_iff_le.1 h.toNonempty
    refine lt_of_le_of_ne hle ?_
    rintro rfl
    exact not_connectedSpace_fullRank h
  tfae_have 3 → 1 := pathConnectedSpace_of_lt
  tfae_finish

/-- The finite oriented real Grassmannian `finiteOrientedGrassmannian r N` is path-connected if and
only if `(r : ℕ) < N`. -/
theorem pathConnectedSpace_iff {r : ℕ+} {N : ℕ} :
    PathConnectedSpace (finiteOrientedGrassmannian r N) ↔ (r : ℕ) < N :=
  (tfae_pathConnectedSpace r N).out 1 3

/-- The finite oriented real Grassmannian `finiteOrientedGrassmannian r N` is connected if and only
if `(r : ℕ) < N`. -/
theorem connectedSpace_iff {r : ℕ+} {N : ℕ} :
    ConnectedSpace (finiteOrientedGrassmannian r N) ↔ (r : ℕ) < N :=
  (tfae_pathConnectedSpace r N).out 2 3

end Connectedness

end finiteOrientedGrassmannian

/-! ### 2. Rank-one real projective and sphere orientation-cover comparisons -/

namespace RealProjectiveSpace

section RankOneReal

/-- Evaluating `RealProjectiveSpace.homeomorphFiniteGrassmannian n` on
`RealProjectiveSpace.mk n u` yields the frame span of the one-vector orthonormal frame
corresponding to `u`. -/
theorem homeomorphFiniteGrassmannian_mk_eq_frameSpan {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    homeomorphFiniteGrassmannian n (mk n u) =
      finiteGrassmannian.frameSpan
        ((finiteOrthonormalFrame.sphereHomeomorph ℝ (n + 1)).symm u).toFullRankFrame :=
  Subtype.ext <| by
    simp [range_unique]

/-- The inverse of `RealProjectiveSpace.homeomorphFiniteGrassmannian n` sends the span of a
one-vector orthonormal frame `f` to the projective class of its unit vector. -/
@[simp, grind =]
theorem homeomorphFiniteGrassmannian_symm_frameSpan {n : ℕ}
    (f : finiteOrthonormalFrame ℝ 1 (n + 1)) :
    (homeomorphFiniteGrassmannian n).symm (finiteGrassmannian.frameSpan f.toFullRankFrame) =
      mk n (finiteOrthonormalFrame.sphereHomeomorph ℝ (n + 1) f) :=
  (homeomorphFiniteGrassmannian n).symm_apply_eq.2 <| by
    rw [homeomorphFiniteGrassmannian_mk_eq_frameSpan, Homeomorph.symm_apply_apply]

/-- Euclidean membership criterion for
`RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u)`. -/
@[grind =]
theorem mem_toEuclidean_homeomorphFiniteGrassmannian_mk {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ (homeomorphFiniteGrassmannian n (mk n u)).toEuclidean ↔
      x ∈ ℝ ∙ (u : EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [finiteGrassmannian.mem_toEuclidean, coe_homeomorphFiniteGrassmannian_mk,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ by
    rw [← WithLp.ofLp_smul, (WithLp.ofLp_injective 2).eq_iff]

end RankOneReal

end RealProjectiveSpace

namespace finiteOrientedGrassmannian

section RankOneSphere

private lemma subsingleton_specialOrthogonalGroup_one :
    Subsingleton (specialOrthogonalGroup (Fin 1) ℝ) := by
  refine ⟨fun A B ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_⟩
  fin_cases i
  fin_cases j
  have hA := (mem_specialUnitaryGroup_iff.1 A.property).2
  have hB := (mem_specialUnitaryGroup_iff.1 B.property).2
  simpa [det_fin_one] using hA.trans hB.symm

/-- Homeomorphism `S^n ≃ₜ finiteOrientedGrassmannian 1 (n + 1)` sending a unit vector `u` to the
oriented line spanned by the one-vector frame `(u)`. -/
def sphereHomeomorph (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ finiteOrientedGrassmannian 1 (n + 1) :=
  have : Subsingleton (specialOrthogonalGroup (Fin (1 : ℕ+)) ℝ) :=
    subsingleton_specialOrthogonalGroup_one
  let qHomeo : finiteOrthonormalFrame ℝ (1 : ℕ+) (n + 1) ≃ₜ
      MulAction.orbitRel.Quotient (specialOrthogonalGroup (Fin (1 : ℕ+)) ℝ)
        (finiteOrthonormalFrame ℝ (1 : ℕ+) (n + 1)) :=
    { toFun := Quotient.mk _
      invFun := Quotient.lift id fun a b hab ↦ by
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 hab
        dsimp only at hg ⊢
        rw [← hg, Subsingleton.elim g 1, one_smul]
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      continuous_toFun := continuous_quotient_mk'
      continuous_invFun := continuous_quot_lift _ continuous_id }
  (finiteOrthonormalFrame.sphereHomeomorph ℝ (n + 1)).symm.trans
    (qHomeo.trans (specialOrthogonalOrbitHomeomorph 1 (n + 1)))

/-- Evaluating `sphereHomeomorph n` on a unit vector `u` yields the oriented span of the
corresponding one-vector orthonormal frame. -/
@[simp, grind =]
theorem sphereHomeomorph_apply {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereHomeomorph n u =
      orientedFrameSpan (r := 1)
        ((finiteOrthonormalFrame.sphereHomeomorph ℝ (n + 1)).symm u).toFullRankFrame := by
  simp only [sphereHomeomorph]
  exact specialOrthogonalOrbitHomeomorph_mk (r := 1) (N := n + 1)
    ((finiteOrthonormalFrame.sphereHomeomorph ℝ (n + 1)).symm u)

/-- The inverse of `sphereHomeomorph n` sends the oriented span of a one-vector orthonormal frame
`f` back to its unit vector on `S^n`. -/
@[simp, grind =]
theorem sphereHomeomorph_symm_orientedFrameSpan {n : ℕ}
    (f : finiteOrthonormalFrame ℝ 1 (n + 1)) :
    (sphereHomeomorph n).symm (orientedFrameSpan (r := 1) f.toFullRankFrame) =
      finiteOrthonormalFrame.sphereHomeomorph ℝ (n + 1) f :=
  (sphereHomeomorph n).symm_apply_eq.2 <| by
    rw [sphereHomeomorph_apply, Homeomorph.symm_apply_apply]

/-- Forgetting the orientation of `sphereHomeomorph n u` recovers the projective line
`RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u)`. -/
theorem forget_sphereHomeomorph {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    forget (sphereHomeomorph n u) =
      RealProjectiveSpace.homeomorphFiniteGrassmannian n (RealProjectiveSpace.mk n u) := by
  rw [sphereHomeomorph_apply, forget_apply,
    RealProjectiveSpace.homeomorphFiniteGrassmannian_mk_eq_frameSpan]
  exact proj_orientedFrameSpan (r := 1)
    ((finiteOrthonormalFrame.sphereHomeomorph ℝ (n + 1)).symm u).toFullRankFrame

/-- Antipodal negation on `S^n` corresponds under `sphereHomeomorph n` to the orientation-reversing
deck involution `VectorBundleOrientationCover.deck`. -/
theorem sphereHomeomorph_neg {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereHomeomorph n (-u) =
      VectorBundleOrientationCover.deck (sphereHomeomorph n u) := by
  rw [sphereHomeomorph_apply, sphereHomeomorph_apply]
  let fpos : finiteFullRankFrame ℝ 1 (n + 1) :=
    ((finiteOrthonormalFrame.sphereHomeomorph ℝ (n + 1)).symm u).toFullRankFrame
  let fneg : finiteFullRankFrame ℝ 1 (n + 1) :=
    ((finiteOrthonormalFrame.sphereHomeomorph ℝ (n + 1)).symm (-u)).toFullRankFrame
  let g : GL (Fin 1) ℝ := Units.mkOfMulEqOne (-1) (-1) (by norm_num)
  have hg_coe : (g : Matrix (Fin 1) (Fin 1) ℝ) = -1 := rfl
  have hsmul : g • fpos = fneg := by
    refine Subtype.ext <| funext fun i ↦ ?_
    fin_cases i
    ext j
    simp [fpos, fneg, finiteFullRankFrame.coe_smul, hg_coe]
  have hdet : (g : Matrix (Fin 1) (Fin 1) ℝ).det < 0 := by
    rw [hg_coe, det_fin_one]
    simp
  change orientedFrameSpan (r := 1) fneg =
    VectorBundleOrientationCover.deck (orientedFrameSpan (r := 1) fpos)
  rw [← hsmul]
  exact orientedFrameSpan_smul_of_det_neg (r := 1) hdet fpos

end RankOneSphere

end finiteOrientedGrassmannian

/-! ### 3. Path-connectedness and compact exhaustion of infinite Grassmannians -/

namespace infiniteGrassmannian

open finiteGrassmannian

section PathConnected

private lemma joined_of_forall_le_pathConnected {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    {k : ℕ} (hpc : ∀ N, k ≤ N → PathConnectedSpace (finiteGrassmannian 𝕜 k N))
    (W₁ W₂ : infiniteGrassmannian 𝕜 k) :
    Joined W₁ W₂ := by
  obtain ⟨n₁, V₁, rfl⟩ := exists_toInfinite_eq W₁
  obtain ⟨n₂, V₂, rfl⟩ := exists_toInfinite_eq W₂
  let N := max k (max n₁ n₂)
  have hkN : k ≤ N := le_max_left _ _
  have hn₁ : n₁ ≤ N := (le_max_left n₁ n₂).trans (le_max_right _ _)
  have hn₂ : n₂ ≤ N := (le_max_right n₁ n₂).trans (le_max_right _ _)
  have := hpc N hkN
  rw [← toInfinite_ambientInclusion hn₁ V₁, ← toInfinite_ambientInclusion hn₂ V₂]
  exact (PathConnectedSpace.joined
    (ambientInclusion hn₁ V₁) (ambientInclusion hn₂ V₂)).map continuous_toInfinite

/-- The infinite real Grassmannian `infiniteGrassmannian ℝ k` is unconditionally path-connected
for every rank `k : ℕ`. -/
instance instPathConnectedSpaceReal (k : ℕ) :
    PathConnectedSpace (infiniteGrassmannian ℝ k) :=
  ⟨⟨basepoint ℝ k⟩,
    joined_of_forall_le_pathConnected fun _ ↦ pathConnectedSpace_real_of_le⟩

/-- The infinite complex Grassmannian `infiniteGrassmannian ℂ k` is unconditionally path-connected
for every rank `k : ℕ`. -/
instance instPathConnectedSpaceComplex (k : ℕ) :
    PathConnectedSpace (infiniteGrassmannian ℂ k) :=
  ⟨⟨basepoint ℂ k⟩,
    joined_of_forall_le_pathConnected fun _ ↦ pathConnectedSpace_complex_of_le⟩

end PathConnected

section Exhaustion

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}

/-- Every compact subset of `infiniteGrassmannian 𝕜 k` is contained in the image of some finite
coordinate stage `finiteGrassmannian 𝕜 k n`. -/
theorem exists_subset_range_toInfinite_of_isCompact {K : Set (infiniteGrassmannian 𝕜 k)}
    (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ range (toInfinite (𝕜 := 𝕜) (k := k) (n := n)) := by
  classical
  by_contra! hnot
  let W : ℕ → Set (infiniteGrassmannian 𝕜 k) :=
    fun n ↦ range (toInfinite (𝕜 := 𝕜) (k := k) (n := n))
  have hW_mono : Monotone W := by
    intro m n hmn _ ⟨V, hV⟩
    exact ⟨ambientInclusion hmn V, (toInfinite_ambientInclusion hmn V).trans hV⟩
  have hstep : ∀ n : ℕ, ∃ x ∈ K \ W n, ∃ m > n, x ∈ W m := fun n ↦ by
    obtain ⟨x, hxK, hxW⟩ := not_subset.1 (hnot n)
    obtain ⟨m, V, hV⟩ := exists_toInfinite_eq x
    refine ⟨x, ⟨hxK, hxW⟩, max (n + 1) m, by omega, ?_⟩
    exact hW_mono (le_max_right (n + 1) m) ⟨V, hV⟩
  choose xval hxval mval hm_gt hm_mem using hstep
  let seq : ℕ → ℕ × infiniteGrassmannian 𝕜 k := fun j ↦
    Nat.rec (⟨mval 0, xval 0⟩) (fun _ prev ↦ ⟨mval prev.1, xval prev.1⟩) j
  let idx : ℕ → ℕ := fun j ↦ (seq j).1
  let pt : ℕ → infiniteGrassmannian 𝕜 k := fun j ↦ (seq j).2
  have hidx_succ : ∀ j, idx (j + 1) = mval (idx j) := fun _ ↦ rfl
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun j ↦ by
    rw [hidx_succ]
    exact hm_gt (idx j)
  have hidx_ge : ∀ j, j + 1 ≤ idx j := by
    intro j
    induction j with
    | zero => exact hm_gt 0
    | succ j ih =>
      have hgt : idx j < idx (j + 1) := hidx_strict (Nat.lt_succ_self j)
      omega
  have hpt_K : ∀ j, pt j ∈ K := fun j ↦ by
    cases j with
    | zero => exact (hxval 0).1
    | succ j => exact (hxval (idx j)).1
  have hpt_in : ∀ j, pt j ∈ W (idx j) := fun j ↦ by
    cases j with
    | zero => exact hm_mem 0
    | succ j => exact hm_mem (idx j)
  have hpt_out_succ : ∀ j, pt (j + 1) ∉ W (idx j) := fun j ↦ (hxval (idx j)).2
  have hpt_inj : Function.Injective pt := by
    have hlt : ∀ {i j}, i < j → pt i ≠ pt j := by
      intro i j hij h_eq
      cases j with
      | zero => omega
      | succ j =>
        have hi_le : idx i ≤ idx j := hidx_strict.monotone (Nat.le_of_lt_succ hij)
        exact hpt_out_succ j (h_eq ▸ hW_mono hi_le (hpt_in i))
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hlt h)
    · rfl
    · exact absurd hij.symm (hlt h)
  have hclosed_sub : ∀ S ⊆ range pt, IsClosed S := by
    intro S hS
    refine isClosed_iff.2 fun N ↦ ?_
    refine Set.Finite.isClosed ?_
    refine (((Finset.range (N + 1)).finite_toSet.image pt).preimage
      toInfinite_injective.injOn).subset fun V hV ↦ ?_
    obtain ⟨j, hj⟩ := hS hV
    rw [mem_preimage, ← hj]
    refine mem_image_of_mem pt (Finset.mem_coe.2 (Finset.mem_range.2 ?_))
    by_contra! hNle
    cases j with
    | zero => omega
    | succ j =>
      have hN_idx : N ≤ idx j := le_trans (by omega : N ≤ j + 1) (hidx_ge j)
      exact hpt_out_succ j (hW_mono hN_idx ⟨V, hj.symm⟩)
  have hD_closed : IsClosed (range pt) := hclosed_sub (range pt) Subset.rfl
  have hD_compact : IsCompact (range pt) :=
    hK.of_isClosed_subset hD_closed (range_subset_iff.2 hpt_K)
  have hD_disc : IsDiscrete (range pt) := by
    rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_forall_isClosed]
    intro T
    refine isClosed_induced_iff.2 ⟨Subtype.val '' T,
      hclosed_sub _ (Subtype.coe_image_subset (range pt) T), ?_⟩
    ext ⟨y, hy⟩
    simp
  exact infinite_range_of_injective hpt_inj (hD_compact.finite hD_disc)

/-- Every continuous map from a compact topological space into `infiniteGrassmannian 𝕜 k` factors
continuously through some finite coordinate stage `finiteGrassmannian 𝕜 k n`. -/
theorem exists_continuous_factor_toInfinite {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → infiniteGrassmannian 𝕜 k} (hf : Continuous f) :
    ∃ (n : ℕ) (g : C(X, finiteGrassmannian 𝕜 k n)), ∀ x, toInfinite (g x) = f x := by
  obtain ⟨n, hn⟩ := exists_subset_range_toInfinite_of_isCompact (isCompact_range hf)
  have hex : ∀ x, ∃ V : finiteGrassmannian 𝕜 k n, toInfinite V = f x :=
    fun x ↦ hn (mem_range_self x)
  choose g hg using hex
  have hg_cont : Continuous g :=
    isClosedEmbedding_toInfinite.isEmbedding.continuous_iff.2 <| by
      simpa only [Function.comp_def, hg] using hf
  exact ⟨n, ⟨g, hg_cont⟩, hg⟩

end Exhaustion

section Nontrivial

/-- Over any field `𝕜`, the infinite Grassmannian of positive rank `k + 1` has at least two
distinct subspaces (witnessed at coordinate stage `k + 2` by two distinct coordinate graphs). -/
instance instNontrivialSucc {𝕜 : Type*} [Field 𝕜] {k : ℕ} :
    Nontrivial (infiniteGrassmannian 𝕜 (k + 1)) :=
  ⟨⟨toInfinite (graph (0 : Matrix (Fin (k + 1)) (Fin 1) 𝕜)),
    toInfinite (graph (Matrix.single (0 : Fin (k + 1)) (0 : Fin 1) 1)),
    toInfinite_injective.ne graph_zero_ne_graph_single⟩⟩

end Nontrivial

end infiniteGrassmannian

end TauCeti
