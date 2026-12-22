module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Order.Lattice.Nat

/-!
# Crescent Configurations and General Position in Euclidean Space

This module develops general-position predicates for point sets in $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), combinatorial pairwise-distance multiplicities in metric spaces,
and Erdős crescent configurations:

* **General position in $\mathbb{R}^d$**: `EuclideanSpace.InAffineGeneralPosition` (no $d + 1$
  points in a proper affine subspace, characterized via `AffineIndependent`, normal-vector
  hyperplanes, codimension-one affine subspaces, and in $\mathbb{R}^3$ via `Coplanar` and plane
  equations), `EuclideanSpace.InSphericalGeneralPosition` (no $d + 2$ cospherical points), and
  `EuclideanSpace.InCrescentGeneralPosition` (both conditions, invariant under translations,
  linear isometries, and nonzero dilations).
* **Pairwise distance multiplicities**: `Metric.unorderedPairs`, `Metric.pairDist`,
  `Metric.distSet`, `Metric.distMultiplicity`, and `Metric.HasCrescentMultiplicities` on finite
  sets in general pseudometric and metric spaces, with off-diagonal double-counting, multiset
  characterization, isometry and scaling invariance, and the gap-distance master lemma.
* **Crescent configurations and witnesses**: `EuclideanSpace.IsCrescentConfig`,
  `EuclideanSpace.minCrescentDim`, and explicit planar positive and negative witnesses proving
  `minCrescentDim 3 = 2` and separating all three defining conditions.

## Main declarations

* `EuclideanSpace.InAffineGeneralPosition`, `EuclideanSpace.InSphericalGeneralPosition`,
  `EuclideanSpace.InCrescentGeneralPosition`, `EuclideanSpace.IsCrescentConfig`,
  `EuclideanSpace.minCrescentDim`.
* `EuclideanSpace.inAffineGeneralPosition_iff_affineIndependent`,
  `EuclideanSpace.inAffineGeneralPosition_iff_forall_inner`,
  `EuclideanSpace.inAffineGeneralPosition_iff_not_exists_hyperplane`,
  `EuclideanSpace.inAffineGeneralPosition_iff_forall_finrank_eq_sub_one`,
  `EuclideanSpace.inAffineGeneralPosition_fin_three_iff_not_coplanar`,
  `EuclideanSpace.inAffineGeneralPosition_fin_three_iff_no_plane`,
  `EuclideanSpace.inSphericalGeneralPosition_iff_not_cospherical_card_eq`.
* `Metric.unorderedPairs`, `Metric.pairDist`, `Metric.distSet`, `Metric.distMultiplicity`,
  `Metric.HasCrescentMultiplicities`, `Metric.card_unorderedPairs`,
  `Metric.two_mul_distMultiplicity_eq_card_offDiag`, `Metric.sum_distMultiplicity_eq_choose`,
  `Metric.hasCrescentMultiplicities_iff_multiset`,
  `Metric.hasCrescentMultiplicities_image_of_isometry`,
  `Metric.hasCrescentMultiplicities_image_smul`,
  `Metric.distSet_of_gap_dist`, `Metric.distMultiplicity_of_gap_dist`,
  `Metric.hasCrescentMultiplicities_of_gap_dist`.
* `EuclideanSpace.crescentWitness3`, `EuclideanSpace.isCrescentConfig_crescentWitness3`,
  `EuclideanSpace.minCrescentDim_three`, `EuclideanSpace.collinearWitness3`,
  `EuclideanSpace.unitSquareWitness`, `EuclideanSpace.scaleneWitness3`.
-/

@[expose] public section

open scoped Finset RealInnerProductSpace

/-! ### General Position in Euclidean Space -/

namespace EuclideanSpace

section GeneralPosition

variable {d : ℕ}

/-- A subset $S \subseteq \mathbb{R}^d$ is in affine general position if no $d + 1$ points of $S$
lie in a proper affine subspace of $\mathbb{R}^d$. -/
def InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H ≠ ⊤ →
    ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
      (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set (EuclideanSpace ℝ (Fin d))) → #T ≤ d

theorem inAffineGeneralPosition_def (S : Set (EuclideanSpace ℝ (Fin d))) :
    InAffineGeneralPosition S =
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H ≠ ⊤ →
        ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
          (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set (EuclideanSpace ℝ (Fin d))) → #T ≤ d :=
  rfl

@[simp, grind =]
theorem inAffineGeneralPosition_iff {S : Set (EuclideanSpace ℝ (Fin d))} :
    InAffineGeneralPosition S ↔
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H ≠ ⊤ →
        ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
          (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set (EuclideanSpace ℝ (Fin d))) → #T ≤ d :=
  Iff.rfl

/-- Every subset of a set in affine general position is in affine general position. -/
theorem InAffineGeneralPosition.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₂ : InAffineGeneralPosition S₂) (hsub : S₁ ⊆ S₂) : InAffineGeneralPosition S₁ :=
  fun H hH T hTS₁ hTH ↦ hS₂ H hH T (hTS₁.trans hsub) hTH

/-- A subset $S \subseteq \mathbb{R}^d$ is in affine general position if and only if every
$(d + 1)$-element finite subset of $S$ is affinely independent. -/
theorem inAffineGeneralPosition_iff_affineIndependent (S : Set (EuclideanSpace ℝ (Fin d))) :
    InAffineGeneralPosition S ↔
      ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
        #T = d + 1 → AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) := by
  constructor
  · intro hS T hTS hcard
    by_contra hnot
    have hH_ne : affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
      intro htop
      have hdir : vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
        rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
      have hrange : Set.range ((↑) : T → EuclideanSpace ℝ (Fin d)) =
          (T : Set (EuclideanSpace ℝ (Fin d))) := Subtype.range_coe
      have hfr : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → EuclideanSpace ℝ (Fin d)))) =
          d := by
        rw [hrange, hdir, finrank_top, finrank_euclideanSpace_fin]
      exact hnot ((affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (by simp [hcard])).mpr hfr)
    have hle := hS (affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) hH_ne T hTS
      (subset_affineSpan ℝ _)
    omega
  · intro hInd H hH T hTS hTH
    by_contra hgt
    obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt (not_le.mp hgt))
    have hi := hInd T' ((Finset.coe_subset.mpr hT'T).trans hTS) hT'card
    have hrange : Set.range ((↑) : T' → EuclideanSpace ℝ (Fin d)) =
        (T' : Set (EuclideanSpace ℝ (Fin d))) := Subtype.range_coe
    have hfr : Module.finrank ℝ (vectorSpan ℝ (T' : Set (EuclideanSpace ℝ (Fin d)))) = d := by
      rw [← hrange]
      exact (affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (by simp [hT'card])).mp hi
    have hdir_top : vectorSpan ℝ (T' : Set (EuclideanSpace ℝ (Fin d))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfr, finrank_euclideanSpace_fin])
    have hspan_ne : (affineSpan ℝ (T' : Set (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      (Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))).mono (subset_affineSpan ℝ _)
    have hspan_top : affineSpan ℝ (T' : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hspan_ne, direction_affineSpan]
      exact hdir_top
    have hle_H : affineSpan ℝ (T' : Set (EuclideanSpace ℝ (Fin d))) ≤ H :=
      affineSpan_le.mpr ((Finset.coe_subset.mpr hT'T).trans hTH)
    rw [hspan_top] at hle_H
    exact hH (top_unique hle_H)

/-- A subset $S \subseteq \mathbb{R}^d$ is in affine general position if and only if no affine
hyperplane $\{x \in \mathbb{R}^d \mid \langle v, x \rangle = c\}$ ($v \ne 0$) contains more than
$d$ points of $S$. -/
theorem inAffineGeneralPosition_iff_forall_inner (S : Set (EuclideanSpace ℝ (Fin d))) :
    InAffineGeneralPosition S ↔
      ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∀ c : ℝ,
        ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
          (∀ x ∈ T, inner ℝ v x = c) → #T ≤ d := by
  constructor
  · intro hS v hv c T hTS hinner
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      AffineSubspace.mk' x₀ (LinearMap.ker (innerSL ℝ v).toLinearMap)
    have hH_ne : H ≠ ⊤ := by
      intro htop
      have hmem : x₀ + v ∈ H := by rw [htop]; trivial
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply, vsub_eq_sub, add_sub_cancel_left] at hmem
      exact hv (inner_self_eq_zero.mp hmem)
    refine hS H hH_ne T hTS fun x hx ↦ ?_
    rw [Finset.mem_coe] at hx
    change x ∈ H
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, vsub_eq_sub, inner_sub_right, hinner x hx, hinner x₀ hx₀, sub_self]
  · intro hinner H hH T hTS hTH
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    have hx₀H : x₀ ∈ H := hTH (Finset.mem_coe.mpr hx₀)
    have hdir_ne : H.direction ≠ ⊤ := fun htop ↦
      hH ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, hx₀H⟩).mp htop)
    have horth_ne : H.directionᗮ ≠ ⊥ := fun hbot ↦
      hdir_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    refine hinner v hv_ne (inner ℝ v x₀) T hTS fun x hx ↦ ?_
    have hsub : x - x₀ ∈ H.direction :=
      AffineSubspace.vsub_mem_direction (hTH (Finset.mem_coe.mpr hx)) hx₀H
    have horth : inner ℝ v (x - x₀) = 0 :=
      (Submodule.mem_orthogonal' H.direction v).mp hv_mem (x - x₀) hsub
    rw [inner_sub_right] at horth
    linarith

/-- A subset $S \subseteq \mathbb{R}^d$ is in affine general position if and only if no nonzero
normal vector $v$, scalar $c$, and $(d + 1)$-element subset $T \subseteq S$ satisfy
$\langle v, x \rangle = c$ for all $x \in T$. -/
theorem inAffineGeneralPosition_iff_not_exists_hyperplane (S : Set (EuclideanSpace ℝ (Fin d))) :
    InAffineGeneralPosition S ↔
      ¬ ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ ∃ c : ℝ,
        ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
          (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧ #T = d + 1 ∧
          ∀ x ∈ T, inner ℝ v x = c := by
  rw [inAffineGeneralPosition_iff_forall_inner]
  constructor
  · rintro h ⟨v, hv, c, T, hTS, hcard, hT⟩
    have hle := h v hv c T hTS hT
    omega
  · intro hno v hv c T hTS hT
    by_contra hgt
    obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt (not_le.mp hgt))
    exact hno ⟨v, hv, c, T', (Finset.coe_subset.mpr hT'T).trans hTS, hT'card,
      fun x hx ↦ hT x (hT'T hx)⟩

/-- In dimension $d \ge 1$, a subset $S \subseteq \mathbb{R}^d$ is in affine general position if
and only if no nonempty affine hyperplane (direction of `Module.finrank` $d - 1$) contains more
than $d$ points of $S$. -/
theorem inAffineGeneralPosition_iff_forall_finrank_eq_sub_one (hd : 1 ≤ d)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    InAffineGeneralPosition S ↔
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        (H : Set (EuclideanSpace ℝ (Fin d))).Nonempty → Module.finrank ℝ H.direction = d - 1 →
        ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
          (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set (EuclideanSpace ℝ (Fin d))) → #T ≤ d := by
  constructor
  · intro hS H _ hfr T hTS hTH
    refine hS H (fun htop ↦ ?_) T hTS hTH
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hfr
    omega
  · intro hH
    rw [inAffineGeneralPosition_iff_forall_inner]
    intro v hv c T hTS hinner
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' x₀ (LinearMap.ker L)
    have hL_range : LinearMap.range L = ⊤ := by
      rw [eq_top_iff]
      intro r _
      have hpos : inner ℝ v v ≠ 0 := (real_inner_self_pos.mpr hv).ne'
      refine ⟨(r / inner ℝ v v) • v, ?_⟩
      change inner ℝ v ((r / inner ℝ v v) • v) = r
      rw [inner_smul_right, div_mul_cancel₀ _ hpos]
    have hfr : Module.finrank ℝ H.direction = d - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [hL_range, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrn
      rw [show H.direction = LinearMap.ker L from AffineSubspace.direction_mk' x₀ _]
      omega
    refine hH H ⟨x₀, AffineSubspace.self_mem_mk' x₀ _⟩ hfr T hTS fun x hx ↦ ?_
    rw [Finset.mem_coe] at hx
    change x ∈ H
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
    change inner ℝ v (x - x₀) = 0
    rw [inner_sub_right, hinner x hx, hinner x₀ hx₀, sub_self]

/-- In $\mathbb{R}^3$, a subset $S$ is in affine general position if and only if no four points of
$S$ are coplanar. -/
theorem inAffineGeneralPosition_fin_three_iff_not_coplanar
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    InAffineGeneralPosition S ↔
      ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (T : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S →
        #T = 4 → ¬ Coplanar ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [inAffineGeneralPosition_iff_affineIndependent]
  refine forall_congr' fun T ↦ imp_congr_right fun _ ↦ imp_congr_right fun hcard ↦ ?_
  have hcard' : Fintype.card T = 2 + 2 := by simp [hcard]
  have hvs : vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) =
      vectorSpan ℝ (Set.range ((↑) : T → EuclideanSpace ℝ (Fin 3))) := by
    rw [Subtype.range_coe]
  rw [coplanar_iff_finrank_le_two,
    affineIndependent_iff_not_finrank_vectorSpan_le ℝ ((↑) : T → EuclideanSpace ℝ (Fin 3)) hcard']
  exact not_congr (by rw [hvs])

/-- In $\mathbb{R}^3$, a subset $S$ is in affine general position if and only if no affine plane
$a x_0 + b x_1 + c x_2 + d_0 = 0$ with $(a, b, c) \ne (0, 0, 0)$ contains more than $3$ points
of $S$. -/
theorem inAffineGeneralPosition_fin_three_iff_no_plane (S : Set (EuclideanSpace ℝ (Fin 3))) :
    InAffineGeneralPosition S ↔
      ∀ a b c d₀ : ℝ, (a, b, c) ≠ (0, 0, 0) →
        ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (T : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S →
          (∀ p ∈ T, a * p 0 + b * p 1 + c * p 2 + d₀ = 0) → #T ≤ 3 := by
  rw [inAffineGeneralPosition_iff_forall_inner]
  have hinner3 : ∀ (v p : EuclideanSpace ℝ (Fin 3)),
      inner ℝ v p = v 0 * p 0 + v 1 * p 1 + v 2 * p 2 := by
    intro v p
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial]
    ring
  constructor
  · intro h a b c d₀ habc T hTS hplane
    let v : EuclideanSpace ℝ (Fin 3) := !₂[a, b, c]
    have hv : v ≠ 0 := fun hv0 ↦ habc <| by
      have h0 : v 0 = 0 := by rw [hv0]; rfl
      have h1 : v 1 = 0 := by rw [hv0]; rfl
      have h2 : v 2 = 0 := by rw [hv0]; rfl
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      exact Prod.ext h0 (Prod.ext h1 h2)
    refine h v hv (-d₀) T hTS fun p hp ↦ ?_
    rw [hinner3]
    have hp0 := hplane p hp
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · intro h v hv c T hTS hT
    have hv3 : (v 0, v 1, v 2) ≠ (0, 0, 0) := fun h0 ↦ hv <| by
      ext i
      fin_cases i
      · exact congrArg Prod.fst h0
      · exact congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) h0
      · exact congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) h0
    refine h (v 0) (v 1) (v 2) (-c) hv3 T hTS fun p hp ↦ ?_
    have hp0 := hT p hp
    rw [hinner3] at hp0
    linarith

/-- A subset $S \subseteq \mathbb{R}^d$ is in spherical general position if no $d + 2$ points of
$S$ lie on a common sphere. -/
def InSphericalGeneralPosition (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
    EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin d))) → #T ≤ d + 1

theorem inSphericalGeneralPosition_def (S : Set (EuclideanSpace ℝ (Fin d))) :
    InSphericalGeneralPosition S =
      ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
        EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin d))) → #T ≤ d + 1 :=
  rfl

@[simp, grind =]
theorem inSphericalGeneralPosition_iff {S : Set (EuclideanSpace ℝ (Fin d))} :
    InSphericalGeneralPosition S ↔
      ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
        EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin d))) → #T ≤ d + 1 :=
  Iff.rfl

/-- Every subset of a set in spherical general position is in spherical general position. -/
theorem InSphericalGeneralPosition.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₂ : InSphericalGeneralPosition S₂) (hsub : S₁ ⊆ S₂) : InSphericalGeneralPosition S₁ :=
  fun T hTS₁ hcosph ↦ hS₂ T (hTS₁.trans hsub) hcosph

/-- A subset $S \subseteq \mathbb{R}^d$ is in spherical general position if and only if no
$(d + 2)$-element subset of $S$ is cospherical. -/
theorem inSphericalGeneralPosition_iff_not_cospherical_card_eq
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    InSphericalGeneralPosition S ↔
      ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
        #T = d + 2 → ¬ EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin d))) := by
  constructor
  · intro hS T hTS hcard hcosph
    have hle := hS T hTS hcosph
    omega
  · intro hno T hTS hcosph
    by_contra hgt
    obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt (not_le.mp hgt))
    exact hno T' ((Finset.coe_subset.mpr hT'T).trans hTS) hT'card
      (hcosph.subset (Finset.coe_subset.mpr hT'T))

/-- A subset $S \subseteq \mathbb{R}^d$ is in crescent general position if it is in both affine
general position and spherical general position. -/
def InCrescentGeneralPosition (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  InAffineGeneralPosition S ∧ InSphericalGeneralPosition S

theorem inCrescentGeneralPosition_def (S : Set (EuclideanSpace ℝ (Fin d))) :
    InCrescentGeneralPosition S =
      (InAffineGeneralPosition S ∧ InSphericalGeneralPosition S) :=
  rfl

@[simp, grind =]
theorem inCrescentGeneralPosition_iff {S : Set (EuclideanSpace ℝ (Fin d))} :
    InCrescentGeneralPosition S ↔
      InAffineGeneralPosition S ∧ InSphericalGeneralPosition S :=
  Iff.rfl

/-- Every subset of a set in crescent general position is in crescent general position. -/
theorem InCrescentGeneralPosition.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₂ : InCrescentGeneralPosition S₂) (hsub : S₁ ⊆ S₂) : InCrescentGeneralPosition S₁ :=
  ⟨hS₂.1.subset hsub, hS₂.2.subset hsub⟩

private lemma exists_finset_preimage {α β : Type*} {f : α → β} {S : Set α} {T : Finset β}
    (hT : (T : Set β) ⊆ f '' S) :
    ∃ U : Finset α, (U : Set α) ⊆ S ∧ #U = #T ∧ ∀ x ∈ U, f x ∈ T := by
  classical
  have hmem : ∀ y : T, ∃ x ∈ S, f x = y := fun y ↦ hT (Finset.mem_coe.mpr y.property)
  choose g hgS hgf using hmem
  have hginj : Function.Injective g := fun y₁ y₂ h ↦ Subtype.ext (by rw [← hgf y₁, ← hgf y₂, h])
  refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
    exact hgS y
  · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    rw [hgf y]
    exact y.property

private lemma iff_of_invol {α : Type*} {P : Set α → Prop} {f g : α → α}
    (hgf : ∀ x, g (f x) = x) (hf : ∀ A, P A → P (f '' A)) (hg : ∀ A, P A → P (g '' A))
    (S : Set α) : P (f '' S) ↔ P S :=
  ⟨fun h ↦ by
    have h' := hg (f '' S) h
    rwa [Set.image_image, show (fun x ↦ g (f x)) = id from funext hgf, Set.image_id] at h',
   hf S⟩

/-- Right translation preserves `EuclideanSpace.InAffineGeneralPosition`. -/
theorem inAffineGeneralPosition_image_add_right (S : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    InAffineGeneralPosition ((· + t) '' S) ↔ InAffineGeneralPosition S := by
  have hfwd : ∀ (u : EuclideanSpace ℝ (Fin d)) (A : Set (EuclideanSpace ℝ (Fin d))),
      InAffineGeneralPosition A → InAffineGeneralPosition ((· + u) '' A) := by
    intro u A hA
    rw [inAffineGeneralPosition_iff_forall_inner] at hA ⊢
    intro v hv c T hTA hT
    obtain ⟨U, hUA, hcard, hUmap⟩ := exists_finset_preimage hTA
    rw [← hcard]
    refine hA v hv (c - inner ℝ v u) U hUA fun x hx ↦ ?_
    have hxu := hT (x + u) (hUmap x hx)
    rw [inner_add_right] at hxu
    linarith
  exact iff_of_invol (fun x ↦ add_neg_cancel_right x t) (hfwd t) (hfwd (-t)) S

/-- Right translation preserves `EuclideanSpace.InSphericalGeneralPosition`. -/
theorem inSphericalGeneralPosition_image_add_right (S : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    InSphericalGeneralPosition ((· + t) '' S) ↔ InSphericalGeneralPosition S := by
  have hfwd : ∀ (u : EuclideanSpace ℝ (Fin d)) (A : Set (EuclideanSpace ℝ (Fin d))),
      InSphericalGeneralPosition A → InSphericalGeneralPosition ((· + u) '' A) := by
    intro u A hA T hTA ⟨center, radius, hrad⟩
    obtain ⟨U, hUA, hcard, hUmap⟩ := exists_finset_preimage hTA
    rw [← hcard]
    refine hA U hUA ⟨center - u, radius, fun x hx ↦ ?_⟩
    have h := hrad (x + u) (Finset.mem_coe.mpr (hUmap x (Finset.mem_coe.mp hx)))
    have hsub : x - (center - u) = x + u - center := by abel
    rw [dist_eq_norm, hsub, ← dist_eq_norm]
    exact h
  exact iff_of_invol (fun x ↦ add_neg_cancel_right x t) (hfwd t) (hfwd (-t)) S

/-- Right translation preserves `EuclideanSpace.InCrescentGeneralPosition`. -/
theorem inCrescentGeneralPosition_image_add_right (S : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    InCrescentGeneralPosition ((· + t) '' S) ↔ InCrescentGeneralPosition S := by
  simp only [inCrescentGeneralPosition_iff, inAffineGeneralPosition_image_add_right,
    inSphericalGeneralPosition_image_add_right]

/-- Every linear isometry equivalence on $\mathbb{R}^d$ preserves
`EuclideanSpace.InAffineGeneralPosition`. -/
theorem inAffineGeneralPosition_image_linearIsometryEquiv
    (f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    InAffineGeneralPosition (f '' S) ↔ InAffineGeneralPosition S := by
  have hfwd : ∀ (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (A : Set (EuclideanSpace ℝ (Fin d))),
      InAffineGeneralPosition A → InAffineGeneralPosition (g '' A) := by
    intro g A hA
    rw [inAffineGeneralPosition_iff_forall_inner] at hA ⊢
    intro v hv c T hTA hT
    obtain ⟨U, hUA, hcard, hUmap⟩ := exists_finset_preimage hTA
    rw [← hcard]
    have hgv : g.symm v ≠ 0 := fun h0 ↦ hv (by simpa using congrArg g h0)
    refine hA (g.symm v) hgv c U hUA fun x hx ↦ ?_
    rw [← g.inner_map_map (g.symm v) x, g.apply_symm_apply]
    exact hT (g x) (hUmap x hx)
  exact iff_of_invol f.symm_apply_apply (hfwd f) (hfwd f.symm) S

/-- Every linear isometry equivalence on $\mathbb{R}^d$ preserves
`EuclideanSpace.InSphericalGeneralPosition`. -/
theorem inSphericalGeneralPosition_image_linearIsometryEquiv
    (f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    InSphericalGeneralPosition (f '' S) ↔ InSphericalGeneralPosition S := by
  have hfwd : ∀ (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (A : Set (EuclideanSpace ℝ (Fin d))),
      InSphericalGeneralPosition A → InSphericalGeneralPosition (g '' A) := by
    intro g A hA T hTA ⟨center, radius, hrad⟩
    obtain ⟨U, hUA, hcard, hUmap⟩ := exists_finset_preimage hTA
    rw [← hcard]
    refine hA U hUA ⟨g.symm center, radius, fun x hx ↦ ?_⟩
    rw [← g.dist_map x (g.symm center), g.apply_symm_apply]
    exact hrad (g x) (Finset.mem_coe.mpr (hUmap x (Finset.mem_coe.mp hx)))
  exact iff_of_invol f.symm_apply_apply (hfwd f) (hfwd f.symm) S

/-- Every linear isometry equivalence on $\mathbb{R}^d$ preserves
`EuclideanSpace.InCrescentGeneralPosition`. -/
theorem inCrescentGeneralPosition_image_linearIsometryEquiv
    (f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    InCrescentGeneralPosition (f '' S) ↔ InCrescentGeneralPosition S := by
  simp only [inCrescentGeneralPosition_iff, inAffineGeneralPosition_image_linearIsometryEquiv,
    inSphericalGeneralPosition_image_linearIsometryEquiv]

/-- Nonzero scalar dilation preserves `EuclideanSpace.InAffineGeneralPosition`. -/
theorem inAffineGeneralPosition_image_smul {c : ℝ} (hc : c ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    InAffineGeneralPosition ((c • ·) '' S) ↔ InAffineGeneralPosition S := by
  have hfwd : ∀ (r : ℝ), r ≠ 0 → ∀ (A : Set (EuclideanSpace ℝ (Fin d))),
      InAffineGeneralPosition A → InAffineGeneralPosition ((r • ·) '' A) := by
    intro r hr A hA
    rw [inAffineGeneralPosition_iff_forall_inner] at hA ⊢
    intro v hv b T hTA hT
    obtain ⟨U, hUA, hcard, hUmap⟩ := exists_finset_preimage hTA
    rw [← hcard]
    refine hA v hv (b / r) U hUA fun x hx ↦ ?_
    have hrx := hT (r • x) (hUmap x hx)
    rw [inner_smul_right] at hrx
    exact (eq_div_iff hr).mpr (by linarith)
  exact iff_of_invol (fun x ↦ inv_smul_smul₀ hc x) (hfwd c hc) (hfwd c⁻¹ (inv_ne_zero hc)) S

/-- Nonzero scalar dilation preserves `EuclideanSpace.InSphericalGeneralPosition`. -/
theorem inSphericalGeneralPosition_image_smul {c : ℝ} (hc : c ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    InSphericalGeneralPosition ((c • ·) '' S) ↔ InSphericalGeneralPosition S := by
  have hfwd : ∀ (r : ℝ), r ≠ 0 → ∀ (A : Set (EuclideanSpace ℝ (Fin d))),
      InSphericalGeneralPosition A → InSphericalGeneralPosition ((r • ·) '' A) := by
    intro r hr A hA T hTA ⟨center, radius, hrad⟩
    obtain ⟨U, hUA, hcard, hUmap⟩ := exists_finset_preimage hTA
    rw [← hcard]
    refine hA U hUA ⟨r⁻¹ • center, radius / |r|, fun x hx ↦ ?_⟩
    have h := hrad (r • x) (Finset.mem_coe.mpr (hUmap x (Finset.mem_coe.mp hx)))
    have hdist : |r| * dist x (r⁻¹ • center) = radius := by
      calc
        |r| * dist x (r⁻¹ • center) = ‖r • (x - r⁻¹ • center)‖ := by
          rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
        _ = ‖r • x - center‖ := by rw [smul_sub, smul_inv_smul₀ hr]
        _ = radius := by simpa only [dist_eq_norm] using h
    exact (eq_div_iff (abs_ne_zero.mpr hr)).mpr (by linarith)
  exact iff_of_invol (fun x ↦ inv_smul_smul₀ hc x) (hfwd c hc) (hfwd c⁻¹ (inv_ne_zero hc)) S

/-- Nonzero scalar dilation preserves `EuclideanSpace.InCrescentGeneralPosition`. -/
theorem inCrescentGeneralPosition_image_smul {c : ℝ} (hc : c ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    InCrescentGeneralPosition ((c • ·) '' S) ↔ InCrescentGeneralPosition S := by
  simp only [inCrescentGeneralPosition_iff, inAffineGeneralPosition_image_smul hc,
    inSphericalGeneralPosition_image_smul hc]

end GeneralPosition

end EuclideanSpace

/-! ### Metric-Space Distance Multiplicities and Crescent Condition -/

namespace Metric

section UnorderedPairs

variable {α : Type*}

/-- The finset of unordered pairs of distinct elements of a finite set $S$. -/
noncomputable def unorderedPairs (S : Finset α) : Finset (Sym2 α) := by
  classical exact S.sym2.filter (fun e ↦ ¬ e.IsDiag)

theorem unorderedPairs_def (S : Finset α) :
    unorderedPairs S = by classical exact S.sym2.filter (fun e ↦ ¬ e.IsDiag) :=
  rfl

@[simp, grind =]
theorem mem_unorderedPairs_iff {S : Finset α} {e : Sym2 α} :
    e ∈ unorderedPairs S ↔ (∀ x ∈ e, x ∈ S) ∧ ¬ e.IsDiag := by
  classical
  simp [unorderedPairs]

theorem mk_mem_unorderedPairs_iff {S : Finset α} {x y : α} :
    s(x, y) ∈ unorderedPairs S ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  simp [and_assoc]

/-- The number of unordered pairs of distinct elements in $S$ is $\binom{|S|}{2}$. -/
theorem card_unorderedPairs (S : Finset α) : #(unorderedPairs S) = (#S).choose 2 := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := S.sym2) (p := Sym2.IsDiag)
  have hdiag : S.sym2.filter Sym2.IsDiag = S.image Sym2.diag := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff, forall_eq_or_imp,
        forall_eq, Sym2.mk_isDiag_iff, Finset.mem_image, Sym2.diag, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩
      · rintro ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨⟨hz, hz⟩, rfl⟩
  have hdiag_card : #(S.sym2.filter Sym2.IsDiag) = #S := by
    rw [hdiag, Finset.card_image_of_injective _ Sym2.diag_injective]
  have hsym2 : #S.sym2 = (#S + 1).choose 2 := Finset.card_sym2 S
  have hchoose : (#S + 1).choose 2 = #S + (#S).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  change #(S.sym2.filter (fun e ↦ ¬ e.IsDiag)) = (#S).choose 2
  omega

private lemma two_mul_card_filter_unorderedPairs (S : Finset α) (P : Sym2 α → Prop)
    [DecidablePred P] [DecidablePred (fun p : α × α ↦ P s(p.1, p.2))] :
    2 * #((unorderedPairs S).filter P) = #(S.offDiag.filter (fun p ↦ P s(p.1, p.2))) := by
  classical
  let A : Finset (α × α) := S.offDiag.filter (fun p ↦ P s(p.1, p.2))
  let B : Finset (Sym2 α) := (unorderedPairs S).filter P
  have hmaps : ∀ p ∈ A, s(p.1, p.2) ∈ B := by
    rintro ⟨x, y⟩ hp
    simp only [A, B, Finset.mem_filter, Finset.mem_offDiag, mk_mem_unorderedPairs_iff] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2⟩, hp.2⟩
  have hfib : ∀ e ∈ B, #(A.filter (fun p ↦ s(p.1, p.2) = e)) = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [B, Finset.mem_filter, mk_mem_unorderedPairs_iff] at he
      rcases he with ⟨⟨hx, hy, hxy⟩, hP⟩
      have hset : A.filter (fun p ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
        ext ⟨u, v⟩
        simp only [A, Finset.mem_filter, Finset.mem_offDiag, Sym2.eq, Sym2.rel_iff',
          Prod.mk.injEq, Prod.swap_prod_mk, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hx, hy, hxy⟩, hP⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hy, hx, hxy.symm⟩, by simpa [Sym2.eq_swap] using hP⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair (fun heq ↦ hxy (congrArg Prod.fst heq))]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, mul_comm]

private lemma unorderedPairs_image {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (S : Finset α) :
    unorderedPairs (S.image f) = by classical exact (unorderedPairs S).image (Sym2.map f) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mk_mem_unorderedPairs_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩
      exact ⟨s(x, y), mk_mem_unorderedPairs_iff.mpr ⟨hx, hy, fun h ↦ hne (congrArg f h)⟩, rfl⟩
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with
      | _ x y =>
        rcases mk_mem_unorderedPairs_iff.mp he' with ⟨hx, hy, hxy⟩
        have hmap' : s(f x, f y) = s(u, v) := hmap
        rw [Sym2.eq_iff] at hmap'
        rcases hmap' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hf.ne hxy⟩
        · exact ⟨⟨y, hy, rfl⟩, ⟨x, hx, rfl⟩, hf.ne hxy.symm⟩

end UnorderedPairs

section PseudoMetricAPI

variable {E : Type*} [PseudoMetricSpace E]

/-- The distance between the two endpoints of an unordered pair in a pseudometric space. -/
noncomputable def pairDist (e : Sym2 E) : ℝ :=
  Sym2.lift ⟨dist, dist_comm⟩ e

theorem pairDist_def (e : Sym2 E) : pairDist e = Sym2.lift ⟨dist, dist_comm⟩ e :=
  rfl

@[simp, grind =]
theorem pairDist_mk (x y : E) : pairDist s(x, y) = dist x y :=
  rfl

/-- The finite set of pairwise distances determined by pairs of distinct points in $S$. -/
noncomputable def distSet (S : Finset E) : Finset ℝ := by
  classical exact (unorderedPairs S).image pairDist

theorem distSet_def (S : Finset E) :
    distSet S = by classical exact (unorderedPairs S).image pairDist :=
  rfl

@[simp, grind =]
theorem mem_distSet_iff {S : Finset E} {r : ℝ} :
    r ∈ distSet S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = r := by
  classical
  simp only [distSet, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases mk_mem_unorderedPairs_iff.mp he with ⟨hx, hy, hxy⟩
      exact ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨s(x, y), mk_mem_unorderedPairs_iff.mpr ⟨hx, hy, hxy⟩, rfl⟩

/-- The multiplicity of a distance $r$ in $S$, counting unordered pairs of distinct points at
distance $r$. -/
noncomputable def distMultiplicity (S : Finset E) (r : ℝ) : ℕ := by
  classical exact #((unorderedPairs S).filter (fun e ↦ pairDist e = r))

theorem distMultiplicity_def (S : Finset E) (r : ℝ) :
    distMultiplicity S r =
      by classical exact #((unorderedPairs S).filter (fun e ↦ pairDist e = r)) :=
  rfl

/-- Twice the distance multiplicity of $r$ equals the number of off-diagonal ordered pairs
$(x, y) \in S \times S$ with $x \ne y$ and $d(x, y) = r$. -/
theorem two_mul_distMultiplicity_eq_card_offDiag [DecidableEq ℝ] (S : Finset E) (r : ℝ) :
    2 * distMultiplicity S r = #(S.offDiag.filter (fun p ↦ dist p.1 p.2 = r)) := by
  classical
  have h := two_mul_card_filter_unorderedPairs S (fun e ↦ pairDist e = r)
  have hl : distMultiplicity S r = #((unorderedPairs S).filter (fun e ↦ pairDist e = r)) := by
    rw [distMultiplicity]
    congr 1
    ext e
    simp only [Finset.mem_filter]
  have hr : #(S.offDiag.filter (fun p ↦ pairDist s(p.1, p.2) = r)) =
      #(S.offDiag.filter (fun p ↦ dist p.1 p.2 = r)) := by
    congr 1
  rw [hl, h, hr]

/-- The distance multiplicities over `Metric.distSet S` sum to $\binom{|S|}{2}$. -/
theorem sum_distMultiplicity_eq_choose (S : Finset E) :
    ∑ r ∈ distSet S, distMultiplicity S r = (#S).choose 2 := by
  classical
  rw [← card_unorderedPairs S]
  exact (Finset.card_eq_sum_card_fiberwise
    (fun e he ↦ Finset.mem_image_of_mem pairDist he)).symm

/-- A distance $r$ has positive multiplicity in $S$ if and only if $r \in \mathrm{distSet}(S)$. -/
theorem distMultiplicity_pos_iff_mem_distSet {S : Finset E} {r : ℝ} :
    0 < distMultiplicity S r ↔ r ∈ distSet S := by
  classical
  simp [distMultiplicity, distSet, Finset.card_pos, Finset.filter_nonempty_iff]

/-- Any real number outside `Metric.distSet S` has distance multiplicity $0$. -/
theorem distMultiplicity_eq_zero_of_notMem {S : Finset E} {r : ℝ} (hr : r ∉ distSet S) :
    distMultiplicity S r = 0 := by
  have h := mt distMultiplicity_pos_iff_mem_distSet.mp hr
  omega

/-- A finite set $S$ has crescent distance multiplicities if it determines $|S| - 1$ distinct
pairwise distances whose multiplicities form $\{1, 2, \dots, |S| - 1\}$. -/
def HasCrescentMultiplicities (S : Finset E) : Prop :=
  #(distSet S) = #S - 1 ∧ (distSet S).image (distMultiplicity S) = Finset.Icc 1 (#S - 1)

theorem hasCrescentMultiplicities_def (S : Finset E) :
    HasCrescentMultiplicities S =
      (#(distSet S) = #S - 1 ∧ (distSet S).image (distMultiplicity S) = Finset.Icc 1 (#S - 1)) :=
  rfl

@[simp, grind =]
theorem hasCrescentMultiplicities_iff {S : Finset E} :
    HasCrescentMultiplicities S ↔
      #(distSet S) = #S - 1 ∧ (distSet S).image (distMultiplicity S) = Finset.Icc 1 (#S - 1) :=
  Iff.rfl

/-- `Metric.HasCrescentMultiplicities S` holds if and only if the multiset of distance
multiplicities over `Metric.distSet S` equals the multiset of integers in $\{1, \dots, |S| - 1\}$.
-/
theorem hasCrescentMultiplicities_iff_multiset (S : Finset E) :
    HasCrescentMultiplicities S ↔
      (distSet S).val.map (distMultiplicity S) = (Finset.Icc 1 (#S - 1)).val := by
  constructor
  · rintro ⟨hcard, himg⟩
    have hinj : Set.InjOn (distMultiplicity S) (distSet S : Set ℝ) :=
      Finset.injOn_of_card_image_eq (by rw [himg, Nat.card_Icc, add_tsub_cancel_right, hcard])
    rw [← himg, Finset.image_val, Multiset.dedup_eq_self.mpr ((distSet S).nodup.map_on hinj)]
  · intro hms
    have hcard : #(distSet S) = #S - 1 := by
      have h1 := congrArg Multiset.card hms
      simp only [Multiset.card_map, Finset.card_val, Nat.card_Icc, add_tsub_cancel_right] at h1
      exact h1
    refine ⟨hcard, Finset.val_injective ?_⟩
    rw [Finset.image_val, Multiset.dedup_eq_self.mpr (hms ▸ (Finset.Icc 1 (#S - 1)).nodup), hms]

/-- **Gap-distance characterization of `Metric.distSet`**: if $p \colon \mathrm{Fin}\;n \to E$ is
injective and $d(p_i, p_j) = g(|i - j|)$ for all $i \ne j$, then the pairwise distance set of
$p(\mathrm{Fin}\;n)$ equals $g(\{1, \dots, n - 1\})$. -/
theorem distSet_of_gap_dist [DecidableEq E] [DecidableEq ℝ] {n : ℕ} {p : Fin n → E} {g : ℕ → ℝ}
    (hp : Function.Injective p)
    (hdist : ∀ i j : Fin n, i ≠ j → dist (p i) (p j) = g (Int.natAbs ((i : ℤ) - j))) :
    distSet (Finset.univ.image p) = (Finset.Icc 1 (n - 1)).image g := by
  ext r
  simp only [mem_distSet_iff, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg p h)
    have hne' : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    exact ⟨Int.natAbs ((i : ℤ) - j), ⟨by omega, by have := i.isLt; have := j.isLt; omega⟩,
      (hdist i j hij).symm⟩
  · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
    have h0 : 0 < n := by omega
    have hk : k < n := by omega
    have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨k, hk⟩ := by simp [Fin.ext_iff]; omega
    exact ⟨p ⟨0, h0⟩, ⟨⟨0, h0⟩, rfl⟩, p ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, hp.ne hne, by
      rw [hdist _ _ hne]; simp⟩

/-- **Gap-distance multiplicity formula**: under the hypotheses of `Metric.distSet_of_gap_dist`, if
$g$ is injective on $[1, n - 1]$, then each gap distance $g(k)$ ($1 \le k \le n - 1$) occurs with
exact multiplicity $n - k$. -/
theorem distMultiplicity_of_gap_dist [DecidableEq E] {n : ℕ} {p : Fin n → E} {g : ℕ → ℝ}
    (hp : Function.Injective p) (hg : Set.InjOn g (Set.Icc 1 (n - 1)))
    (hdist : ∀ i j : Fin n, i ≠ j → dist (p i) (p j) = g (Int.natAbs ((i : ℤ) - j)))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (n - 1)) :
    distMultiplicity (Finset.univ.image p) (g k) = n - k := by
  classical
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
  have hk_lt : k < n := by omega
  let S : Finset E := Finset.univ.image p
  let I : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n)).offDiag.filter (fun q ↦ Int.natAbs ((q.1 : ℤ) - q.2) = k)
  have heq : S.offDiag.filter (fun q ↦ dist q.1 q.2 = g k) = I.image (Prod.map p p) := by
    ext ⟨x, y⟩
    simp only [S, I, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩, hne⟩, hd⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg p h)
      have hne' : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      rw [hdist i j hij] at hd
      have hgap : Int.natAbs ((i : ℤ) - j) = k :=
        hg ⟨by omega, by have := i.isLt; have := j.isLt; omega⟩ ⟨hk1, hkn⟩ hd
      exact ⟨(i, j), ⟨hij, hgap⟩, rfl⟩
    · rintro ⟨⟨i, j⟩, ⟨hij, hgap⟩, hmap⟩
      have hx : p i = x := congrArg Prod.fst hmap
      have hy : p j = y := congrArg Prod.snd hmap
      rw [← hx, ← hy]
      exact ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩, hp.ne hij⟩, by rw [hdist i j hij, hgap]⟩
  let fPos : Fin (n - k) → Fin n × Fin n := fun i ↦ (⟨i.val, by omega⟩, ⟨i.val + k, by omega⟩)
  let fNeg : Fin (n - k) → Fin n × Fin n := fun j ↦ (⟨j.val + k, by omega⟩, ⟨j.val, by omega⟩)
  have hfPos : Function.Injective fPos := fun a b h ↦
    Fin.ext (by simpa [fPos] using congrArg (fun q : Fin n × Fin n ↦ (q.1 : ℕ)) h)
  have hfNeg : Function.Injective fNeg := fun a b h ↦
    Fin.ext (by simpa [fNeg] using congrArg (fun q : Fin n × Fin n ↦ (q.2 : ℕ)) h)
  have hIeq : I = Finset.univ.image fPos ∪ Finset.univ.image fNeg := by
    ext ⟨i, j⟩
    simp only [I, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, fPos, fNeg, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨_, hgap⟩
      by_cases hle : (i : ℕ) ≤ (j : ℕ)
      · have hj : (i : ℕ) + k = (j : ℕ) := by omega
        exact Or.inl ⟨⟨i.val, by omega⟩, rfl, hj⟩
      · have hi : (j : ℕ) + k = (i : ℕ) := by omega
        exact Or.inr ⟨⟨j.val, by omega⟩, hi, rfl⟩
    · rintro (⟨a, ha1, ha2⟩ | ⟨b, hb1, hb2⟩) <;>
        exact ⟨by intro h; simp [Fin.ext_iff] at h; omega, by omega⟩
  have hdisj : Disjoint (Finset.univ.image fPos) (Finset.univ.image fNeg) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
    have h1' : (b : ℕ) + k = (a : ℕ) := congrArg (fun r : Fin n × Fin n ↦ (r.1 : ℕ)) hb
    have h2' : (b : ℕ) = (a : ℕ) + k := congrArg (fun r : Fin n × Fin n ↦ (r.2 : ℕ)) hb
    omega
  have h2 := two_mul_distMultiplicity_eq_card_offDiag S (g k)
  have hcard_off : #(S.offDiag.filter (fun q ↦ dist q.1 q.2 = g k)) = 2 * (n - k) := by
    rw [heq, Finset.card_image_of_injective _ (hp.prodMap hp), hIeq,
      Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfPos,
      Finset.card_image_of_injective _ hfNeg, Finset.card_univ, Fintype.card_fin]
    omega
  change 2 * distMultiplicity (Finset.univ.image p) (g k) = _ at h2
  rw [show S.offDiag.filter (fun q ↦ dist q.1 q.2 = g k) =
      S.offDiag.filter (fun p ↦ dist p.1 p.2 = g k) from rfl] at hcard_off
  omega

/-- **Gap-distance master lemma**: if $p \colon \mathrm{Fin}\;n \to E$ is injective, $g$ is
injective on $[1, n - 1]$, and $d(p_i, p_j) = g(|i - j|)$ for all $i \ne j$, then the image
$S = p(\mathrm{Fin}\;n)$ satisfies `Metric.HasCrescentMultiplicities S`. -/
theorem hasCrescentMultiplicities_of_gap_dist [DecidableEq E] {n : ℕ} {p : Fin n → E}
    {g : ℕ → ℝ} (hp : Function.Injective p) (hg : Set.InjOn g (Set.Icc 1 (n - 1)))
    (hdist : ∀ i j : Fin n, i ≠ j → dist (p i) (p j) = g (Int.natAbs ((i : ℤ) - j))) :
    HasCrescentMultiplicities (Finset.univ.image p) := by
  classical
  have hScard : #(Finset.univ.image p) = n := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hdistSet : distSet (Finset.univ.image p) = (Finset.Icc 1 (n - 1)).image g :=
    distSet_of_gap_dist hp hdist
  refine ⟨?_, ?_⟩
  · rw [hdistSet, Finset.card_image_of_injOn (by simpa only [Finset.coe_Icc] using hg),
      Nat.card_Icc, hScard]
    omega
  · rw [hdistSet, hScard, Finset.image_image]
    ext m
    simp only [Finset.mem_image, Finset.mem_Icc, Function.comp_apply]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [distMultiplicity_of_gap_dist hp hg hdist (Finset.mem_Icc.mpr hk)]
      omega
    · rintro ⟨hm1, hmn⟩
      refine ⟨n - m, ⟨by omega, by omega⟩, ?_⟩
      rw [distMultiplicity_of_gap_dist hp hg hdist (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      omega

end PseudoMetricAPI

section MetricAndNormedInvariance

/-- Every distance in `Metric.distSet S` in a metric space is strictly positive. -/
theorem pos_of_mem_distSet {E : Type*} [MetricSpace E] {S : Finset E} {r : ℝ}
    (hr : r ∈ distSet S) : 0 < r := by
  rcases mem_distSet_iff.mp hr with ⟨x, _, y, _, hxy, rfl⟩
  exact dist_pos.mpr hxy

/-- An isometry preserves `Metric.distSet`. -/
theorem distSet_image_of_isometry {E F : Type*} [MetricSpace E] [PseudoMetricSpace F]
    [DecidableEq F] {f : E → F} (hf : Isometry f) (S : Finset E) :
    distSet (S.image f) = distSet S := by
  ext r
  simp only [mem_distSet_iff, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, rfl⟩
    exact ⟨x, hx, y, hy, fun h ↦ hne (congrArg f h), (hf.dist_eq x y).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, hf.injective.ne hxy, hf.dist_eq x y⟩

/-- An isometry preserves `Metric.distMultiplicity`. -/
theorem distMultiplicity_image_of_isometry {E F : Type*} [MetricSpace E] [PseudoMetricSpace F]
    [DecidableEq F] {f : E → F} (hf : Isometry f) (S : Finset E) (r : ℝ) :
    distMultiplicity (S.image f) r = distMultiplicity S r := by
  classical
  have hpair : ∀ e : Sym2 E, pairDist (Sym2.map f e) = pairDist e := fun e ↦ by
    induction e using Sym2.ind with | _ x y => exact hf.dist_eq x y
  have hfilt : (unorderedPairs (S.image f)).filter (fun e ↦ pairDist e = r) =
      ((unorderedPairs S).filter (fun e ↦ pairDist e = r)).image (Sym2.map f) := by
    rw [unorderedPairs_image hf.injective S, Finset.filter_image]
    congr 1; ext e; simp [hpair e]
  change #((unorderedPairs (S.image f)).filter (fun e ↦ pairDist e = r)) =
    #((unorderedPairs S).filter (fun e ↦ pairDist e = r))
  rw [hfilt, Finset.card_image_of_injective _ (Sym2.map.injective hf.injective)]

/-- An isometry preserves `Metric.HasCrescentMultiplicities`. -/
theorem hasCrescentMultiplicities_image_of_isometry {E F : Type*} [MetricSpace E]
    [PseudoMetricSpace F] [DecidableEq F] {f : E → F} (hf : Isometry f) (S : Finset E) :
    HasCrescentMultiplicities (S.image f) ↔ HasCrescentMultiplicities S := by
  simp only [hasCrescentMultiplicities_iff, distSet_image_of_isometry hf,
    Finset.card_image_of_injective _ hf.injective]
  rw [Finset.image_congr fun r _ ↦ distMultiplicity_image_of_isometry hf S r]

/-- Scaling by a nonzero real scalar scales `Metric.distSet` by `|c|`. -/
theorem distSet_image_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] [DecidableEq ℝ] {c : ℝ} (hc : c ≠ 0) (S : Finset E) :
    distSet (S.image (c • ·)) = (distSet S).image (|c| * ·) := by
  ext r
  simp only [mem_distSet_iff, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, rfl⟩
    exact ⟨dist x y, ⟨x, hx, y, hy, fun h ↦ hne (congrArg (c • ·) h), rfl⟩,
      by rw [dist_smul₀, Real.norm_eq_abs]⟩
  · rintro ⟨d, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
    exact ⟨c • x, ⟨x, hx, rfl⟩, c • y, ⟨y, hy, rfl⟩, (smul_right_injective E hc).ne hxy,
      by rw [dist_smul₀, Real.norm_eq_abs]⟩

/-- Scaling by a nonzero real scalar preserves distance multiplicities at scaled distances. -/
theorem distMultiplicity_image_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {c : ℝ} (hc : c ≠ 0) (S : Finset E) (r : ℝ) :
    distMultiplicity (S.image (c • ·)) (|c| * r) = distMultiplicity S r := by
  classical
  have hpair : ∀ e : Sym2 E, pairDist (Sym2.map (c • ·) e) = |c| * pairDist e := fun e ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      change pairDist s(c • x, c • y) = |c| * pairDist s(x, y)
      rw [pairDist_mk, pairDist_mk, dist_smul₀, Real.norm_eq_abs]
  have hmul_inj : Function.Injective (fun t : ℝ ↦ |c| * t) :=
    mul_right_injective₀ (abs_ne_zero.mpr hc)
  have hfilt : (unorderedPairs (S.image (c • ·))).filter (fun e ↦ pairDist e = |c| * r) =
      ((unorderedPairs S).filter (fun e ↦ pairDist e = r)).image (Sym2.map (c • ·)) := by
    rw [unorderedPairs_image (smul_right_injective E hc) S, Finset.filter_image]
    congr 1; ext e; simp [hpair e, hmul_inj.eq_iff]
  change #((unorderedPairs (S.image (c • ·))).filter (fun e ↦ pairDist e = |c| * r)) =
    #((unorderedPairs S).filter (fun e ↦ pairDist e = r))
  rw [hfilt, Finset.card_image_of_injective _ (Sym2.map.injective (smul_right_injective E hc))]

/-- Scaling by a nonzero real scalar preserves `Metric.HasCrescentMultiplicities`. -/
theorem hasCrescentMultiplicities_image_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] {c : ℝ} (hc : c ≠ 0) (S : Finset E) :
    HasCrescentMultiplicities (S.image (c • ·)) ↔ HasCrescentMultiplicities S := by
  classical
  have hcard : #(S.image (c • ·)) = #S :=
    Finset.card_image_of_injective _ (smul_right_injective E hc)
  have hdist : distSet (S.image (c • ·)) = (distSet S).image (|c| * ·) :=
    distSet_image_smul hc S
  have hdist_card : #(distSet (S.image (c • ·))) = #(distSet S) := by
    rw [hdist, Finset.card_image_of_injective _ (mul_right_injective₀ (abs_ne_zero.mpr hc))]
  have himg : (distSet (S.image (c • ·))).image (distMultiplicity (S.image (c • ·))) =
      (distSet S).image (distMultiplicity S) := by
    rw [hdist, Finset.image_image]
    exact Finset.image_congr fun r _ ↦ distMultiplicity_image_smul hc S r
  simp only [hasCrescentMultiplicities_iff, hcard, hdist_card, himg]

end MetricAndNormedInvariance

end Metric

/-! ### Crescent Configurations and Minimum Crescent Dimension -/

namespace EuclideanSpace

section CrescentConfig

variable {d : ℕ}

/-- A finite subset $S \subset \mathbb{R}^d$ is a crescent configuration if it lies in crescent
general position and its pairwise Euclidean distances satisfy `Metric.HasCrescentMultiplicities`.
-/
def IsCrescentConfig (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  InCrescentGeneralPosition (S : Set (EuclideanSpace ℝ (Fin d))) ∧
    Metric.HasCrescentMultiplicities S

theorem isCrescentConfig_def (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsCrescentConfig S =
      (InCrescentGeneralPosition (S : Set (EuclideanSpace ℝ (Fin d))) ∧
        Metric.HasCrescentMultiplicities S) :=
  rfl

@[simp, grind =]
theorem isCrescentConfig_iff {S : Finset (EuclideanSpace ℝ (Fin d))} :
    IsCrescentConfig S ↔
      InCrescentGeneralPosition (S : Set (EuclideanSpace ℝ (Fin d))) ∧
        Metric.HasCrescentMultiplicities S :=
  Iff.rfl

/-- Right translation preserves `EuclideanSpace.IsCrescentConfig`. -/
theorem isCrescentConfig_image_add_right [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (S : Finset (EuclideanSpace ℝ (Fin d))) (t : EuclideanSpace ℝ (Fin d)) :
    IsCrescentConfig (S.image (· + t)) ↔ IsCrescentConfig S := by
  simp only [isCrescentConfig_iff, Finset.coe_image, inCrescentGeneralPosition_image_add_right,
    Metric.hasCrescentMultiplicities_image_of_isometry (isometry_add_right t)]

/-- Every linear isometry equivalence on $\mathbb{R}^d$ preserves
`EuclideanSpace.IsCrescentConfig`. -/
theorem isCrescentConfig_image_linearIsometryEquiv [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsCrescentConfig (S.image f) ↔ IsCrescentConfig S := by
  simp only [isCrescentConfig_iff, Finset.coe_image,
    inCrescentGeneralPosition_image_linearIsometryEquiv,
    Metric.hasCrescentMultiplicities_image_of_isometry f.isometry]

/-- Nonzero scalar dilation preserves `EuclideanSpace.IsCrescentConfig`. -/
theorem isCrescentConfig_image_smul [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {c : ℝ} (hc : c ≠ 0) (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsCrescentConfig (S.image (c • ·)) ↔ IsCrescentConfig S := by
  simp only [isCrescentConfig_iff, Finset.coe_image, inCrescentGeneralPosition_image_smul hc,
    Metric.hasCrescentMultiplicities_image_smul hc]

/-- The minimum dimension $d \ge 2$ in which an $n$-point crescent configuration exists in
$\mathbb{R}^d$ (taking the `Nat` `sInf` convention $0$ when the set is empty). -/
noncomputable def minCrescentDim (n : ℕ) : ℕ :=
  sInf {d : ℕ | 2 ≤ d ∧ ∃ S : Finset (EuclideanSpace ℝ (Fin d)), #S = n ∧ IsCrescentConfig S}

theorem minCrescentDim_def (n : ℕ) :
    minCrescentDim n =
      sInf {d : ℕ | 2 ≤ d ∧
        ∃ S : Finset (EuclideanSpace ℝ (Fin d)), #S = n ∧ IsCrescentConfig S} :=
  rfl

/-- Any $n$-point crescent configuration in $\mathbb{R}^d$ with $d \ge 2$ yields
`EuclideanSpace.minCrescentDim n ≤ d`. -/
theorem minCrescentDim_le {n d : ℕ} (hd : 2 ≤ d)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hcard : #S = n) (hS : IsCrescentConfig S) :
    minCrescentDim n ≤ d :=
  Nat.sInf_le ⟨hd, S, hcard, hS⟩

/-- Whenever an $n$-point crescent configuration exists in some dimension $d \ge 2$, the minimum
crescent dimension satisfies `2 ≤ EuclideanSpace.minCrescentDim n`. -/
theorem two_le_minCrescentDim {n : ℕ}
    (h : ∃ d, 2 ≤ d ∧ ∃ S : Finset (EuclideanSpace ℝ (Fin d)), #S = n ∧ IsCrescentConfig S) :
    2 ≤ minCrescentDim n :=
  (Nat.sInf_mem (s := {d : ℕ | 2 ≤ d ∧
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)), #S = n ∧ IsCrescentConfig S}) h).1

/-- Whenever an $n$-point crescent configuration exists in some dimension $d \ge 2$, there exists
an $n$-point crescent configuration in $\mathbb{R}^{\mathrm{minCrescentDim}(n)}$. -/
theorem exists_isCrescentConfig_minCrescentDim {n : ℕ}
    (h : ∃ d, 2 ≤ d ∧ ∃ S : Finset (EuclideanSpace ℝ (Fin d)), #S = n ∧ IsCrescentConfig S) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin (minCrescentDim n))), #S = n ∧ IsCrescentConfig S :=
  (Nat.sInf_mem (s := {d : ℕ | 2 ≤ d ∧
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)), #S = n ∧ IsCrescentConfig S}) h).2

end CrescentConfig

/-! ### Planar Positive and Negative Witnesses -/

section Witnesses

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma dist_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma fin_two_ne_of_coord {x y : EuclideanSpace ℝ (Fin 2)} (i : Fin 2)
    (h : x i ≠ y i) : x ≠ y :=
  fun hxy ↦ h (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hxy)

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : #({a, b, c} : Finset α) = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete $3$-point crescent configuration $\{(0, 0), (2, 0), (1, 2)\} \subset \mathbb{R}^2$. -/
noncomputable def crescentWitness3 : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact {!₂[(0 : ℝ), 0], !₂[(2 : ℝ), 0], !₂[(1 : ℝ), 2]}

theorem crescentWitness3_def :
    crescentWitness3 = by classical exact {!₂[(0 : ℝ), 0], !₂[(2 : ℝ), 0], !₂[(1 : ℝ), 2]} :=
  rfl

/-- `EuclideanSpace.crescentWitness3` has cardinality $3$. -/
theorem card_crescentWitness3 : #crescentWitness3 = 3 := by
  classical
  exact card_triple_of_ne (fin_two_ne_of_coord 0 (by norm_num))
    (fin_two_ne_of_coord 0 (by norm_num)) (fin_two_ne_of_coord 0 (by norm_num))

/-- The planar isosceles triangle `EuclideanSpace.crescentWitness3` is a crescent configuration
in $\mathbb{R}^2$. -/
theorem isCrescentConfig_crescentWitness3 : IsCrescentConfig crescentWitness3 := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [inAffineGeneralPosition_iff_forall_inner]
    intro v hv c T hTS hT
    by_contra hgt
    have hTeq : T = crescentWitness3 :=
      Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hTS)
        (by rw [card_crescentWitness3]; omega)
    subst hTeq
    have h0 := hT (!₂[(0 : ℝ), 0]) (by simp [crescentWitness3])
    have h1 := hT (!₂[(2 : ℝ), 0]) (by simp [crescentWitness3])
    have h2 := hT (!₂[(1 : ℝ), 2]) (by simp [crescentWitness3])
    simp only [inner_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    exact hv (by ext i; fin_cases i <;> simp <;> linarith)
  · intro T hTS _
    have hle : #T ≤ #crescentWitness3 := Finset.card_le_card (Finset.coe_subset.mp hTS)
    rw [card_crescentWitness3] at hle
    omega
  · let p : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 2], !₂[(2 : ℝ), 0]]
    let g : ℕ → ℝ := fun k ↦ if k = 1 then Real.sqrt 5 else 2
    have hSeq : crescentWitness3 = Finset.univ.image p := by
      ext x
      simp only [crescentWitness3, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, p]
      tauto
    have hp : Function.Injective p := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact (fin_two_ne_of_coord 0 (by dsimp only [p]; norm_num) hij).elim
    have hg : Set.InjOn g (Set.Icc 1 (3 - 1)) := by
      intro a ha b hb hab
      have ha' : a = 1 ∨ a = 2 := by simp only [Set.mem_Icc] at ha; omega
      have hb' : b = 1 ∨ b = 2 := by simp only [Set.mem_Icc] at hb; omega
      have hne : Real.sqrt 5 ≠ (2 : ℝ) := fun h ↦ by
        have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h; norm_num at hsq
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · suffices Real.sqrt 5 = 2 from (hne this).elim
        simpa [g] using hab
      · suffices (2 : ℝ) = Real.sqrt 5 from (hne this.symm).elim
        simpa [g] using hab
      · rfl
    have hdist : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = g (Int.natAbs ((i : ℤ) - j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals try exact (hij rfl).elim
      all_goals
        simp only [p, g, dist_fin_two, Fin.isValue]
        norm_num [sqrt_four]
    rw [hSeq]
    exact Metric.hasCrescentMultiplicities_of_gap_dist hp hg hdist

/-- The minimum crescent dimension for $n = 3$ points is $2$. -/
theorem minCrescentDim_three : minCrescentDim 3 = 2 :=
  le_antisymm
    (minCrescentDim_le le_rfl crescentWitness3 card_crescentWitness3
      isCrescentConfig_crescentWitness3)
    (two_le_minCrescentDim
      ⟨2, le_rfl, crescentWitness3, card_crescentWitness3, isCrescentConfig_crescentWitness3⟩)

/-- Three collinear points $\{(0, 0), (1, 0), (2, 0)\} \subset \mathbb{R}^2$, witnessing failure
of `EuclideanSpace.InAffineGeneralPosition`. -/
noncomputable def collinearWitness3 : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(2 : ℝ), 0]}

theorem collinearWitness3_def :
    collinearWitness3 = by classical exact {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(2 : ℝ), 0]} :=
  rfl

/-- `EuclideanSpace.collinearWitness3` has cardinality $3$. -/
theorem card_collinearWitness3 : #collinearWitness3 = 3 := by
  classical
  exact card_triple_of_ne (fin_two_ne_of_coord 0 (by norm_num))
    (fin_two_ne_of_coord 0 (by norm_num)) (fin_two_ne_of_coord 0 (by norm_num))

/-- The collinear triple `EuclideanSpace.collinearWitness3` is not in affine general position. -/
theorem not_inAffineGeneralPosition_collinearWitness3 :
    ¬ InAffineGeneralPosition (collinearWitness3 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [inAffineGeneralPosition_iff_forall_inner]
  intro h
  have hv : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    fin_two_ne_of_coord 1 (by norm_num)
  have hle := h !₂[(0 : ℝ), 1] hv 0 collinearWitness3 Set.Subset.rfl fun x hx ↦ by
    simp only [collinearWitness3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [inner_fin_two]
  rw [card_collinearWitness3] at hle
  omega

/-- The four vertices $\{(0, 0), (1, 0), (0, 1), (1, 1)\} \subset \mathbb{R}^2$ of the unit square,
which lie in affine general position but not spherical general position. -/
noncomputable def unitSquareWitness : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1], !₂[(1 : ℝ), 1]}

theorem unitSquareWitness_def :
    unitSquareWitness = by
      classical exact {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1], !₂[(1 : ℝ), 1]} :=
  rfl

/-- `EuclideanSpace.unitSquareWitness` has cardinality $4$. -/
theorem card_unitSquareWitness : #unitSquareWitness = 4 := by
  classical
  have h01 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(1 : ℝ), 0] :=
    fin_two_ne_of_coord 0 (by norm_num)
  have h02 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(0 : ℝ), 1] :=
    fin_two_ne_of_coord 1 (by norm_num)
  have h03 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(1 : ℝ), 1] :=
    fin_two_ne_of_coord 0 (by norm_num)
  change #({!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1], !₂[(1 : ℝ), 1]} : Finset _) = 4
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    card_triple_of_ne (fin_two_ne_of_coord 0 (by norm_num))
      (fin_two_ne_of_coord 1 (by norm_num)) (fin_two_ne_of_coord 0 (by norm_num))]

/-- No three vertices of `EuclideanSpace.unitSquareWitness` are collinear, so it is in affine
general position in $\mathbb{R}^2$. -/
theorem inAffineGeneralPosition_unitSquareWitness :
    InAffineGeneralPosition (unitSquareWitness : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rw [inAffineGeneralPosition_iff_forall_inner]
  intro v hv c T hTS hT
  by_contra hgt
  have hsub : T ⊆ unitSquareWitness := Finset.coe_subset.mp hTS
  have herase : ∀ q ∈ unitSquareWitness, q ∉ T → T = unitSquareWitness.erase q := fun q hq hqT ↦
    Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hsub, hqT⟩)
      (by rw [Finset.card_erase_of_mem hq, card_unitSquareWitness]; omega)
  have hne01_0 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(1 : ℝ), 0] :=
    fin_two_ne_of_coord 0 (by norm_num)
  have hne02_1 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(0 : ℝ), 1] :=
    fin_two_ne_of_coord 1 (by norm_num)
  have hne03_0 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(1 : ℝ), 1] :=
    fin_two_ne_of_coord 0 (by norm_num)
  have hne12_0 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(0 : ℝ), 1] :=
    fin_two_ne_of_coord 0 (by norm_num)
  have hne13_1 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(1 : ℝ), 1] :=
    fin_two_ne_of_coord 1 (by norm_num)
  have hne23_0 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(1 : ℝ), 1] :=
    fin_two_ne_of_coord 0 (by norm_num)
  apply hv
  by_cases h11 : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ T
  · by_cases h01 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ T
    · by_cases h10 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ T
      · have e1 := hT _ h10; have e2 := hT _ h01; have e3 := hT _ h11
        simp only [inner_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2 e3
        ext i; fin_cases i <;> simp <;> linarith
      · have hTeq := herase _ (by simp [unitSquareWitness]) h10
        have e0 := hT (!₂[(0 : ℝ), 0]) (by rw [hTeq]; simp [unitSquareWitness, hne01_0])
        have e2 := hT _ h01; have e3 := hT _ h11
        simp only [inner_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e2 e3
        ext i; fin_cases i <;> simp <;> linarith
    · have hTeq := herase _ (by simp [unitSquareWitness]) h01
      have e0 := hT (!₂[(0 : ℝ), 0]) (by rw [hTeq]; simp [unitSquareWitness, hne02_1])
      have e1 := hT (!₂[(1 : ℝ), 0]) (by rw [hTeq]; simp [unitSquareWitness, hne12_0])
      have e3 := hT _ h11
      simp only [inner_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1 e3
      ext i; fin_cases i <;> simp <;> linarith
  · have hTeq := herase _ (by simp [unitSquareWitness]) h11
    have e0 := hT (!₂[(0 : ℝ), 0]) (by rw [hTeq]; simp [unitSquareWitness, hne03_0])
    have e1 := hT (!₂[(1 : ℝ), 0]) (by rw [hTeq]; simp [unitSquareWitness, hne13_1])
    have e2 := hT (!₂[(0 : ℝ), 1]) (by rw [hTeq]; simp [unitSquareWitness, hne23_0])
    simp only [inner_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1 e2
    ext i; fin_cases i <;> simp <;> linarith

/-- The four vertices of `EuclideanSpace.unitSquareWitness` are concyclic, witnessing failure of
`EuclideanSpace.InSphericalGeneralPosition`. -/
theorem not_inSphericalGeneralPosition_unitSquareWitness :
    ¬ InSphericalGeneralPosition (unitSquareWitness : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have hcosph : EuclideanGeometry.Cospherical
      (unitSquareWitness : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨!₂[(1 / 2 : ℝ), 1 / 2], Real.sqrt (1 / 2), fun p hp ↦ ?_⟩
    simp only [Finset.mem_coe, unitSquareWitness, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [dist_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hle := h unitSquareWitness Set.Subset.rfl hcosph
  rw [card_unitSquareWitness] at hle
  omega

/-- A scalene right triangle $\{(0, 0), (1, 0), (0, 2)\} \subset \mathbb{R}^2$, lying in crescent
general position but failing `Metric.HasCrescentMultiplicities`. -/
noncomputable def scaleneWitness3 : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 2]}

theorem scaleneWitness3_def :
    scaleneWitness3 = by classical exact {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 2]} :=
  rfl

/-- `EuclideanSpace.scaleneWitness3` has cardinality $3$. -/
theorem card_scaleneWitness3 : #scaleneWitness3 = 3 := by
  classical
  exact card_triple_of_ne (fin_two_ne_of_coord 0 (by norm_num))
    (fin_two_ne_of_coord 1 (by norm_num)) (fin_two_ne_of_coord 0 (by norm_num))

/-- `EuclideanSpace.scaleneWitness3` is in crescent general position in $\mathbb{R}^2$. -/
theorem inCrescentGeneralPosition_scaleneWitness3 :
    InCrescentGeneralPosition (scaleneWitness3 : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_, ?_⟩
  · rw [inAffineGeneralPosition_iff_forall_inner]
    intro v hv c T hTS hT
    by_contra hgt
    have hTeq : T = scaleneWitness3 :=
      Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hTS)
        (by rw [card_scaleneWitness3]; omega)
    subst hTeq
    have h0 := hT (!₂[(0 : ℝ), 0]) (by simp [scaleneWitness3])
    have h1 := hT (!₂[(1 : ℝ), 0]) (by simp [scaleneWitness3])
    have h2 := hT (!₂[(0 : ℝ), 2]) (by simp [scaleneWitness3])
    simp only [inner_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    exact hv (by ext i; fin_cases i <;> simp <;> linarith)
  · intro T hTS _
    have hle : #T ≤ #scaleneWitness3 := Finset.card_le_card (Finset.coe_subset.mp hTS)
    rw [card_scaleneWitness3] at hle
    omega

/-- `EuclideanSpace.scaleneWitness3` determines three distinct distances ($1$, $2$, $\sqrt{5}$),
hence does not satisfy `Metric.HasCrescentMultiplicities`. -/
theorem not_hasCrescentMultiplicities_scaleneWitness3 :
    ¬ Metric.HasCrescentMultiplicities scaleneWitness3 := by
  classical
  intro ⟨hcard, _⟩
  have h1 : (1 : ℝ) ∈ Metric.distSet scaleneWitness3 :=
    Metric.mem_distSet_iff.mpr ⟨!₂[(0 : ℝ), 0], by simp [scaleneWitness3], !₂[(1 : ℝ), 0],
      by simp [scaleneWitness3], fin_two_ne_of_coord 0 (by norm_num),
      by simp only [dist_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num⟩
  have h2 : (2 : ℝ) ∈ Metric.distSet scaleneWitness3 :=
    Metric.mem_distSet_iff.mpr ⟨!₂[(0 : ℝ), 0], by simp [scaleneWitness3], !₂[(0 : ℝ), 2],
      by simp [scaleneWitness3], fin_two_ne_of_coord 1 (by norm_num),
      by simp only [dist_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num [sqrt_four]⟩
  have h5 : Real.sqrt 5 ∈ Metric.distSet scaleneWitness3 :=
    Metric.mem_distSet_iff.mpr ⟨!₂[(1 : ℝ), 0], by simp [scaleneWitness3], !₂[(0 : ℝ), 2],
      by simp [scaleneWitness3], fin_two_ne_of_coord 0 (by norm_num),
      by simp only [dist_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num⟩
  have hne15 : (1 : ℝ) ≠ Real.sqrt 5 := fun h ↦ by
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h; norm_num at hsq
  have hne25 : (2 : ℝ) ≠ Real.sqrt 5 := fun h ↦ by
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h; norm_num at hsq
  have hsub : ({(1 : ℝ), 2, Real.sqrt 5} : Finset ℝ) ⊆ Metric.distSet scaleneWitness3 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h5
  have h3le : 3 ≤ #(Metric.distSet scaleneWitness3) := by
    calc
      3 = #({(1 : ℝ), 2, Real.sqrt 5} : Finset ℝ) :=
        (card_triple_of_ne (by norm_num) hne15 hne25).symm
      _ ≤ #(Metric.distSet scaleneWitness3) := Finset.card_le_card hsub
  rw [card_scaleneWitness3] at hcard
  omega

end Witnesses

end EuclideanSpace
