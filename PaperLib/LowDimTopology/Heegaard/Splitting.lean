module

public import TauCeti.LowDimTopology.Heegaard.LensSpace.Splitting

import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Topological Classification of Handlebodies, Heegaard Surfaces, and Lens Space Genus

This module develops the topological classification of standard handlebodies by free-group rank,
the point-set and 3-manifold topology of Heegaard surfaces and pieces of a Heegaard splitting,
the unconditional Heegaard genus dichotomy and Waldhausen rank-versus-genus identity across all
three-dimensional lens spaces $L(m; \ell_0, \ell_1)$ ($m \ge 1$), and finite-quotient lower bounds
on Heegaard genus.

1. **Exact free-group rank and topological classification of standard handlebodies**:
   building on `TauCeti.rank_freeGroup` (from `TauCeti.GroupTheory.FreeGroup.Rank`)
   and `TauCeti.nonempty_fundamentalGroup_handlebody_mulEquiv_freeGroup`, we prove the exact
   rank formula `TauCeti.rank_fundamentalGroup_planarSurface`, deduce (together with upstream
   `TauCeti.rank_fundamentalGroup_handlebody`) the homeomorphism classification
   `TauCeti.nonempty_homeomorph_handlebody_iff` (`Nonempty (handlebody g₁ ≃ₜ handlebody g₂) ↔
   g₁ = g₂`), establish uniqueness of the splitting genus from either piece
   (`TauCeti.HeegaardSplitting.eq_genus_of_nonempty_homeomorph_left` and
   `TauCeti.HeegaardSplitting.eq_genus_of_nonempty_homeomorph_right`), and exhibit explicit
   non-vacuity separation witnesses (`IsEmpty (handlebody 0 ≃ₜ handlebody 1)` and
   `IsEmpty (SolidTorus ≃ₜ handlebody 2)`).
2. **Heegaard surface `HeegaardSplitting.surface`, interior-complement duality, and regular
   closedness**:
   on an arbitrary topological space `M`, we define `TauCeti.HeegaardSplitting.surface` as
   `s.left ∩ s.right` with its membership, symmetry, homeomorphism-transport, frontier, closedness,
   and compactness API (`isCompact_left`, `isCompact_right`, `isCompact_surface`,
   `HeegaardSplitting.compactSpace`), together with interior-complement duality
   (`compl_interior_left`, `compl_interior_right`, `interior_left_eq_compl_right`,
   `interior_right_eq_compl_left`, `disjoint_interior_left_interior_right`,
   `left_diff_surface_eq_interior_left`, `right_diff_surface_eq_interior_right`). When `M` is a
   3-manifold without boundary (`Module.finrank ℝ E = 3`), invariance of domain yields the explicit
   homeomorphisms `TauCeti.HeegaardSplitting.surfaceHomeomorphFrontierLeft` and
   `TauCeti.HeegaardSplitting.surfaceHomeomorphFrontierRight` onto `frontier (handlebody s.genus)`,
   from which we deduce nonemptiness and path-connectedness of `s.surface` and regular closedness
   `closure (interior s.left) = s.left` and `closure (interior s.right) = s.right`.
3. **Unconditional lens space Heegaard genus dichotomy and finite-quotient genus bounds**:
   we construct the explicit homeomorphism `TauCeti.LensSpace.homeomorphSphereOne` between the unit
   3-sphere in `ℂ²` and `LensSpace 1 ℓ`, compute `heegaardGenus (LensSpace 1 ℓ) = 0` and
   `Group.rank (FundamentalGroup (LensSpace 1 ℓ) x) = 0`, and combine them with the `m ≠ 1` theory
   of `TauCeti.LowDimTopology.Heegaard.LensSpace.Splitting` to obtain unconditional closed formulas
   for every `m : ℕ` with `[NeZero m]`: `heegaardGenus_eq_ite`, `rank_fundamentalGroup_eq_ite`,
   `heegaardGenus_eq_rank_fundamentalGroup`, `heegaardGenus_eq_zero_iff`, and
   `heegaardGenus_eq_one_iff`. Finally, we prove the finite-homomorphism rank bound
   `Nat.card (G →* Q) ≤ (Nat.card Q) ^ Group.rank G` and deduce both
   `TauCeti.card_monoidHom_fundamentalGroup_le_pow_heegaardGenus` and the elementary abelian
   $p$-quotient bound `k ≤ heegaardGenus M`
   (`TauCeti.le_heegaardGenus_of_surjective_pi_zmod`).

## Main declarations

* `TauCeti.rank_fundamentalGroup_planarSurface`,
  `TauCeti.nonempty_homeomorph_handlebody_iff`, `TauCeti.isEmpty_homeomorph_handlebody_of_ne`,
  `TauCeti.isEmpty_homeomorph_handlebody_zero_one`,
  `TauCeti.isEmpty_homeomorph_solidTorus_handlebody_two`:
  exact planar-surface fundamental-group rank and homeomorphism classification of standard
  handlebodies.
* `TauCeti.closure_interior_planarSurface`, `TauCeti.closure_interior_handlebody`:
  regular closedness of standard planar surfaces and handlebodies.
* `TauCeti.HeegaardSplitting.eq_genus_of_nonempty_homeomorph_left`,
  `TauCeti.HeegaardSplitting.eq_genus_of_nonempty_homeomorph_right`:
  intrinsic determination of the genus of a Heegaard splitting by either handlebody piece.
* `TauCeti.HeegaardSplitting.surface`, `TauCeti.HeegaardSplitting.surface_def`,
  `TauCeti.HeegaardSplitting.mem_surface_iff`, `TauCeti.HeegaardSplitting.surface_symm`,
  `TauCeti.HeegaardSplitting.surface_transHomeomorph`,
  `TauCeti.HeegaardSplitting.surface_eq_frontier_left`,
  `TauCeti.HeegaardSplitting.surface_eq_frontier_right`,
  `TauCeti.HeegaardSplitting.isClosed_surface`, `TauCeti.HeegaardSplitting.isCompact_left`,
  `TauCeti.HeegaardSplitting.isCompact_right`, `TauCeti.HeegaardSplitting.isCompact_surface`,
  `TauCeti.HeegaardSplitting.compactSpace`:
  the Heegaard surface and compactness of pieces, surface, and ambient space.
* `TauCeti.HeegaardSplitting.compl_interior_left`,
  `TauCeti.HeegaardSplitting.compl_interior_right`,
  `TauCeti.HeegaardSplitting.interior_left_eq_compl_right`,
  `TauCeti.HeegaardSplitting.interior_right_eq_compl_left`,
  `TauCeti.HeegaardSplitting.disjoint_interior_left_interior_right`,
  `TauCeti.HeegaardSplitting.left_diff_surface_eq_interior_left`,
  `TauCeti.HeegaardSplitting.right_diff_surface_eq_interior_right`:
  general point-set interior-complement duality for Heegaard splittings.
* `TauCeti.HeegaardSplitting.surfaceHomeomorphFrontierLeft`,
  `TauCeti.HeegaardSplitting.surfaceHomeomorphFrontierRight`,
  `TauCeti.HeegaardSplitting.nonempty_surface_homeomorph_frontier_handlebody`,
  `TauCeti.HeegaardSplitting.nonempty_surface`,
  `TauCeti.HeegaardSplitting.isPathConnected_surface`,
  `TauCeti.HeegaardSplitting.closure_interior_left`,
  `TauCeti.HeegaardSplitting.closure_interior_right`:
  3-manifold boundary identification, path-connectedness, and regular closedness.
* `TauCeti.LensSpace.homeomorphSphereOne`, `TauCeti.LensSpace.heegaardGenus_one`,
  `TauCeti.LensSpace.rank_fundamentalGroup_one`, `TauCeti.LensSpace.heegaardGenus_eq_ite`,
  `TauCeti.LensSpace.rank_fundamentalGroup_eq_ite`,
  `TauCeti.LensSpace.heegaardGenus_eq_rank_fundamentalGroup`,
  `TauCeti.LensSpace.heegaardGenus_eq_zero_iff`, `TauCeti.LensSpace.heegaardGenus_eq_one_iff`:
  unconditional lens space Heegaard genus dichotomy and Waldhausen identity for all `m ≥ 1`.
* `TauCeti.card_monoidHom_le_pow_rank`,
  `TauCeti.card_monoidHom_fundamentalGroup_le_pow_heegaardGenus`,
  `TauCeti.le_heegaardGenus_of_surjective_pi_zmod`,
  `TauCeti.one_le_heegaardGenus_lensSpace_prime`:
  finite-quotient and elementary abelian `p`-rank lower bounds on Heegaard genus.
-/

@[expose] public section

noncomputable section

open Metric Set Module Function Topology

namespace TauCeti

/-! ### 1. Exact Free-Group Rank and Topological Classification of Standard Handlebodies -/

section HandlebodyClassification

/-- The fundamental group of the standard planar surface `planarSurface g` (a closed disc with `g`
open holes removed) is finitely generated at every basepoint. -/
instance instFGFundamentalGroupPlanarSurface (g : ℕ) (z : planarSurface g) :
    Group.FG (FundamentalGroup (planarSurface g) z) :=
  let e := (nonempty_fundamentalGroup_planarSurface_mulEquiv_freeGroup z).some
  Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

/-- The fundamental group of the standard planar surface `planarSurface g` has rank `g` at every
basepoint `z`. -/
@[simp]
theorem rank_fundamentalGroup_planarSurface (g : ℕ) (z : planarSurface g) :
    Group.rank (FundamentalGroup (planarSurface g) z) = g := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_planarSurface_mulEquiv_freeGroup z
  rw [Group.rank_congr e, rank_freeGroup, Nat.card_fin]

/-- **Topological classification of standard handlebodies**: two standard handlebodies
`handlebody g₁` and `handlebody g₂` are homeomorphic if and only if `g₁ = g₂`. -/
@[simp]
theorem nonempty_homeomorph_handlebody_iff {g₁ g₂ : ℕ} :
    Nonempty (handlebody g₁ ≃ₜ handlebody g₂) ↔ g₁ = g₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Homeomorph.refl _⟩⟩
  let x : handlebody g₁ := Classical.arbitrary _
  rw [← rank_fundamentalGroup_handlebody x, ← rank_fundamentalGroup_handlebody (e x)]
  exact Group.rank_congr (FundamentalGroup.homeomorphMulEquiv e x)

/-- Standard handlebodies of distinct genera `g₁ ≠ g₂` admit no homeomorphism between them. -/
theorem isEmpty_homeomorph_handlebody_of_ne {g₁ g₂ : ℕ} (h : g₁ ≠ g₂) :
    IsEmpty (handlebody g₁ ≃ₜ handlebody g₂) := by
  rw [← not_nonempty_iff, nonempty_homeomorph_handlebody_iff]
  exact h

/-- Non-vacuity separation witness: the closed 3-ball `handlebody 0` and the genus-one handlebody
`handlebody 1` are not homeomorphic. -/
theorem isEmpty_homeomorph_handlebody_zero_one : IsEmpty (handlebody 0 ≃ₜ handlebody 1) :=
  isEmpty_homeomorph_handlebody_of_ne Nat.zero_ne_one

/-- Non-vacuity separation witness: the solid torus `D² × S¹` (`SolidTorus`) and the genus-two
handlebody `handlebody 2` are not homeomorphic. -/
theorem isEmpty_homeomorph_solidTorus_handlebody_two : IsEmpty (SolidTorus ≃ₜ handlebody 2) := by
  rw [← not_nonempty_iff]
  rintro ⟨e⟩
  obtain ⟨e₁⟩ := nonempty_homeomorph_handlebody_one
  exact absurd (nonempty_homeomorph_handlebody_iff.1 ⟨e₁.trans e⟩) (by omega)

/-- Standard handlebodies are nontrivial topological spaces in every genus `g` (witnessed by the
distinct vertical heights `-1` and `1` over the outer boundary point `(g + 1 : ℂ)`). -/
instance instNontrivialHandlebody (g : ℕ) : Nontrivial (handlebody g) := by
  have hz : ((g + 1 : ℝ) : ℂ) ∈ planarSurface g := by
    have hn : ‖((g + 1 : ℝ) : ℂ)‖ = g + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine mem_planarSurface.2 ⟨hn.le, fun k ↦ ?_⟩
    have hc := planarSurface.norm_holeCenter_le k
    have htri := norm_sub_norm_le ((g + 1 : ℝ) : ℂ) (planarSurface.holeCenter g k : ℂ)
    linarith
  refine ⟨⟨(((g + 1 : ℝ) : ℂ), -1), mem_handlebody.2 ⟨hz, le_rfl, by norm_num⟩⟩,
    ⟨(((g + 1 : ℝ) : ℂ), 1), mem_handlebody.2 ⟨hz, by norm_num, le_rfl⟩⟩, ?_⟩
  intro h
  have h2 := congrArg (fun p : handlebody g ↦ p.val.2) h
  norm_num at h2

end HandlebodyClassification

/-! ### Regular Closedness of Standard Planar Surfaces and Handlebodies -/

section HandlebodyRegularClosed

/-- Every point of `planarSurface g` is a limit of points in the open punctured disc
`ball 0 (g + 1) \ ⋃ k, closedBall c_k (1 / 2)`, so lies in `closure (interior (planarSurface g))`.
-/
private theorem mem_closure_interior_planarSurface {g : ℕ} {z : ℂ} (hz : z ∈ planarSurface g) :
    z ∈ closure (interior (planarSurface g)) := by
  have hzM := mem_planarSurface.1 hz
  let O : Set ℂ :=
    ball 0 (g + 1) ∩ ⋂ k : Fin g, (closedBall (planarSurface.holeCenter g k : ℂ) 2⁻¹)ᶜ
  have hOopen : IsOpen O :=
    isOpen_ball.inter (isOpen_iInter_of_finite fun _ ↦ isClosed_closedBall.isOpen_compl)
  have hOsub : O ⊆ interior (planarSurface g) := by
    refine interior_maximal (fun w hw ↦ ?_) hOopen
    rw [mem_inter_iff, mem_ball_zero_iff, mem_iInter] at hw
    refine mem_planarSurface.2 ⟨hw.1.le, fun k ↦ ?_⟩
    have hwk := hw.2 k
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hwk
    exact hwk.le
  refine closure_mono hOsub ?_
  by_cases hhole : ∃ k : Fin g, ‖z - (planarSurface.holeCenter g k : ℂ)‖ < 3 / 4
  · obtain ⟨k₀, hk₀⟩ := hhole
    let c₀ : ℂ := (planarSurface.holeCenter g k₀ : ℂ)
    have hzc₀_ge : 2⁻¹ ≤ ‖z - c₀‖ := hzM.2 k₀
    let seq : ℕ → ℂ := fun n ↦ c₀ + (1 + (4 * (n + 1 : ℝ))⁻¹) • (z - c₀)
    have htend : Filter.Tendsto seq Filter.atTop (𝓝 z) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 + (4 * (n + 1 : ℝ))⁻¹ : ℝ)) Filter.atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp
            ((Filter.tendsto_atTop_add_const_right _ (1 : ℝ)
              tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 4)))
      have h2 := tendsto_const_nhds (x := c₀).add (h1.smul_const (z - c₀))
      rwa [one_smul, add_sub_cancel] at h2
    refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < (4 * (n + 1 : ℝ))⁻¹ := by positivity
    have hn_le : (4 * (n + 1 : ℝ))⁻¹ ≤ 4⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hdiff : seq n - c₀ = (1 + (4 * (n + 1 : ℝ))⁻¹) • (z - c₀) := by simp [seq]
    have hnorm_diff : ‖seq n - c₀‖ = (1 + (4 * (n + 1 : ℝ))⁻¹) * ‖z - c₀‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine ⟨mem_ball_zero_iff.2 ?_, mem_iInter.2 fun k ↦ ?_⟩
    · have htri := norm_le_norm_add_norm_sub' (seq n) c₀
      have hc0 := planarSurface.norm_holeCenter_le k₀
      nlinarith
    · rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      rcases eq_or_ne k k₀ with rfl | hkk
      · change 2⁻¹ < ‖seq n - c₀‖
        rw [hnorm_diff]
        nlinarith
      · have hsep : 2 ≤ ‖(planarSurface.holeCenter g k : ℂ) - c₀‖ :=
          planarSurface.two_le_norm_holeCenter_sub hkk
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (planarSurface.holeCenter g k : ℂ) (seq n) c₀
        rw [norm_sub_rev (planarSurface.holeCenter g k : ℂ) (seq n)] at htri
        nlinarith
  · simp only [not_exists, not_lt] at hhole
    let seq : ℕ → ℂ := fun n ↦ (1 - (8 * (g + 1 : ℝ) * (n + 1 : ℝ))⁻¹) • z
    have htend : Filter.Tendsto seq Filter.atTop (𝓝 z) := by
      have hgpos : (0 : ℝ) < 8 * (g + 1 : ℝ) := by positivity
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 - (8 * (g + 1 : ℝ) * (n + 1 : ℝ))⁻¹ : ℝ))
          Filter.atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp
            ((Filter.tendsto_atTop_add_const_right _ (1 : ℝ)
              tendsto_natCast_atTop_atTop).const_mul_atTop hgpos))
      have h2 := h1.smul_const z
      rwa [one_smul] at h2
    refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    set δ : ℝ := (8 * (g + 1 : ℝ) * (n + 1 : ℝ))⁻¹
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ (8 * (g + 1 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have hδ_lt_one : δ < 1 := by
      have : (8 * (g + 1 : ℝ))⁻¹ ≤ 8⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
      linarith
    have hnorm_seq : ‖seq n‖ = (1 - δ) * ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    refine ⟨mem_ball_zero_iff.2 ?_, mem_iInter.2 fun k ↦ ?_⟩
    · rw [hnorm_seq]
      nlinarith [hzM.1, norm_nonneg z, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      have hstep : ‖seq n - z‖ ≤ 8⁻¹ := by
        have hsub : seq n - z = (-δ) • z := by simp [seq, δ, sub_smul]
        rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg hδ_pos.le]
        calc δ * ‖z‖ ≤ (8 * (g + 1 : ℝ))⁻¹ * ((g : ℝ) + 1) :=
              mul_le_mul hδ_le hzM.1 (norm_nonneg z) (by positivity)
          _ = 8⁻¹ := by field_simp
      have htri := norm_sub_le_norm_sub_add_norm_sub z (seq n) (planarSurface.holeCenter g k : ℂ)
      rw [norm_sub_rev z (seq n)] at htri
      linarith [hhole k]

/-- The standard planar surface `planarSurface g` is regular closed in `ℂ`: it equals the closure
of its interior. -/
@[simp]
theorem closure_interior_planarSurface (g : ℕ) :
    closure (interior (planarSurface g)) = planarSurface g :=
  Subset.antisymm (closure_minimal interior_subset (isCompact_planarSurface g).isClosed)
    fun _ hz ↦ mem_closure_interior_planarSurface hz

/-- The standard genus-`g` handlebody `handlebody g` is regular closed in `ℂ × ℝ`: it equals the
closure of its interior. -/
@[simp]
theorem closure_interior_handlebody (g : ℕ) :
    closure (interior (handlebody g)) = handlebody g := by
  have hH : handlebody g = planarSurface g ×ˢ Icc (-1 : ℝ) 1 :=
    Set.ext fun _ ↦ mem_handlebody.trans mem_prod.symm
  rw [hH, interior_prod_eq, closure_prod_eq, closure_interior_planarSurface, interior_Icc,
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

end HandlebodyRegularClosed

/-! ### 2. Heegaard Surface, Interior-Complement Duality, and Regular Closedness -/

namespace HeegaardSplitting

section General

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (s : HeegaardSplitting M)

/-- The genus of a Heegaard splitting is uniquely determined by the topological type of its first
handlebody piece: if `s.left` is homeomorphic to `handlebody g`, then `g = s.genus`. -/
theorem eq_genus_of_nonempty_homeomorph_left {g : ℕ} (h : Nonempty (s.left ≃ₜ handlebody g)) :
    g = s.genus := by
  obtain ⟨e₁⟩ := h
  obtain ⟨e₂⟩ := s.nonempty_homeomorph_left
  exact nonempty_homeomorph_handlebody_iff.1 ⟨e₁.symm.trans e₂⟩

/-- The genus of a Heegaard splitting is uniquely determined by the topological type of its second
handlebody piece: if `s.right` is homeomorphic to `handlebody g`, then `g = s.genus`. -/
theorem eq_genus_of_nonempty_homeomorph_right {g : ℕ} (h : Nonempty (s.right ≃ₜ handlebody g)) :
    g = s.genus := by
  obtain ⟨e₁⟩ := h
  obtain ⟨e₂⟩ := s.nonempty_homeomorph_right
  exact nonempty_homeomorph_handlebody_iff.1 ⟨e₁.symm.trans e₂⟩

/-- The **Heegaard surface** of a Heegaard splitting `s`: the intersection `s.left ∩ s.right`
along which the two handlebodies meet. -/
def surface : Set M := s.left ∩ s.right

/-- Definitional expansion of `TauCeti.HeegaardSplitting.surface`. -/
theorem surface_def : s.surface = s.left ∩ s.right := rfl

/-- A point belongs to the Heegaard surface `s.surface` if and only if it belongs to both
handlebodies `s.left` and `s.right`. -/
@[simp, grind =]
theorem mem_surface_iff {x : M} : x ∈ s.surface ↔ x ∈ s.left ∧ x ∈ s.right := Iff.rfl

/-- Exchanging the two handlebodies of a Heegaard splitting preserves its Heegaard surface. -/
@[simp, grind =]
theorem surface_symm : s.symm.surface = s.surface := by
  rw [surface_def, surface_def, symm_left, symm_right, inter_comm]

/-- Transporting a Heegaard splitting along a homeomorphism `e` maps its Heegaard surface by `e`.
-/
@[simp, grind =]
theorem surface_transHomeomorph (e : M ≃ₜ N) :
    (s.transHomeomorph e).surface = ⇑e '' s.surface := by
  rw [surface_def, surface_def, transHomeomorph_left, transHomeomorph_right,
    ← image_inter e.injective]

/-- Under `HeegaardSplitting.ofIsClosed`, the Heegaard surface is the intersection `L ∩ R`. -/
@[simp]
theorem ofIsClosed_surface {L R : Set M} (g : ℕ) (hL : IsClosed L) (hR : IsClosed R)
    (hLR hLc hRc eL eR) :
    (ofIsClosed g hL hR hLR hLc hRc eL eR : HeegaardSplitting M).surface = L ∩ R := by
  rw [surface_def, ofIsClosed_left, ofIsClosed_right]

/-- Under `HeegaardSplitting.ofIsOpenQuotientMap`, the Heegaard surface is the image of the
upstairs Heegaard surface. -/
@[simp]
theorem ofIsOpenQuotientMap_surface {π : M → N} (hπ : IsOpenQuotientMap π) (hl hr) (g : ℕ)
    (el er) : (s.ofIsOpenQuotientMap hπ hl hr g el er).surface = π '' s.surface := by
  rw [surface_def, ofIsOpenQuotientMap_left, ofIsOpenQuotientMap_right, ← image_inter_preimage, hr,
    surface_def]

/-- The Heegaard surface equals the frontier of the first handlebody. -/
theorem surface_eq_frontier_left : s.surface = frontier s.left := s.inter_eq_frontier_left

/-- The Heegaard surface equals the frontier of the second handlebody. -/
theorem surface_eq_frontier_right : s.surface = frontier s.right := s.inter_eq_frontier_right

/-- The Heegaard surface of any Heegaard splitting is closed. -/
theorem isClosed_surface : IsClosed s.surface := s.isClosed_left.inter s.isClosed_right

/-- The first handlebody of any Heegaard splitting is compact. -/
theorem isCompact_left : IsCompact s.left := by
  obtain ⟨e⟩ := s.nonempty_homeomorph_left
  have : CompactSpace (handlebody s.genus) := isCompact_iff_compactSpace.1 (isCompact_handlebody _)
  exact isCompact_iff_compactSpace.2 e.symm.compactSpace

/-- The second handlebody of any Heegaard splitting is compact. -/
theorem isCompact_right : IsCompact s.right := by
  simpa using s.symm.isCompact_left

/-- The Heegaard surface of any Heegaard splitting is compact. -/
theorem isCompact_surface : IsCompact s.surface :=
  s.isCompact_left.of_isClosed_subset s.isClosed_surface inter_subset_left

include s in
/-- Every topological space admitting a Heegaard splitting is compact, being covered by two
compact handlebodies. -/
protected theorem compactSpace : CompactSpace M :=
  ⟨s.union_eq_univ ▸ s.isCompact_left.union s.isCompact_right⟩

/-- **Interior-complement duality (left piece)**: in any topological space `M`, the complement of
the interior of `s.left` is `s.right`. -/
@[simp]
theorem compl_interior_left : (interior s.left)ᶜ = s.right := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx hInt ↦ ?_)
  · rcases (s.union_eq_univ ▸ mem_univ x : x ∈ s.left ∪ s.right) with hxL | hxR
    · have hxF : x ∈ frontier s.left := ⟨subset_closure hxL, hx⟩
      exact (s.inter_eq_frontier_left ▸ hxF).2
    · exact hxR
  · have hxS : x ∈ s.left ∩ s.right := ⟨interior_subset hInt, hx⟩
    rw [s.inter_eq_frontier_left] at hxS
    exact hxS.2 hInt

/-- **Interior-complement duality (right piece)**: in any topological space `M`, the complement of
the interior of `s.right` is `s.left`. -/
@[simp]
theorem compl_interior_right : (interior s.right)ᶜ = s.left := by
  simpa using s.symm.compl_interior_left

/-- The interior of the first handlebody is the complement of the second handlebody. -/
theorem interior_left_eq_compl_right : interior s.left = s.rightᶜ := by
  rw [← s.compl_interior_left, compl_compl]

/-- The interior of the second handlebody is the complement of the first handlebody. -/
theorem interior_right_eq_compl_left : interior s.right = s.leftᶜ := by
  simpa using s.symm.interior_left_eq_compl_right

/-- The interiors of the two handlebodies of a Heegaard splitting are disjoint. -/
theorem disjoint_interior_left_interior_right : Disjoint (interior s.left) (interior s.right) := by
  rw [s.interior_left_eq_compl_right]
  exact disjoint_compl_left.mono_right interior_subset

/-- Removing the Heegaard surface from the first handlebody leaves its interior. -/
@[simp]
theorem left_diff_surface_eq_interior_left : s.left \ s.surface = interior s.left := by
  rw [s.surface_eq_frontier_left, self_sdiff_frontier]

/-- Removing the Heegaard surface from the second handlebody leaves its interior. -/
@[simp]
theorem right_diff_surface_eq_interior_right : s.right \ s.surface = interior s.right := by
  simpa using s.symm.left_diff_surface_eq_interior_left

end General

section ThreeManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] (s : HeegaardSplitting M)

/-- On a 3-manifold without boundary (`Module.finrank ℝ E = 3`), any homeomorphism
`e : s.left ≃ₜ handlebody s.genus` restricts (via invariance of domain,
`TauCeti.HeegaardSplitting.coe_mem_right_iff`) to a homeomorphism between the Heegaard surface
`s.surface` and the standard closed genus-`s.genus` boundary surface
`frontier (handlebody s.genus)`. -/
def surfaceHomeomorphFrontierLeft (hE : finrank ℝ E = 3) (e : s.left ≃ₜ handlebody s.genus) :
    s.surface ≃ₜ frontier (handlebody s.genus) where
  toFun x := ⟨e ⟨x.val, x.property.1⟩,
      (s.coe_mem_right_iff hE e ⟨x.val, x.property.1⟩).1 x.property.2⟩
  invFun y := ⟨e.symm ⟨y.val, (isClosed_handlebody s.genus).frontier_subset y.property⟩,
    (e.symm ⟨y.val, (isClosed_handlebody s.genus).frontier_subset y.property⟩).property, by
    rw [s.coe_mem_right_iff hE e, e.apply_symm_apply]
    exact y.property⟩
  left_inv x := by
    apply Subtype.ext
    change ((e.symm (e ⟨x.val, x.property.1⟩) : s.left) : M) = x.val
    rw [e.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    change (e (e.symm ⟨y.val,
        (isClosed_handlebody s.genus).frontier_subset y.property⟩) : ℂ × ℝ) = y.val
    rw [e.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Underlying point of `surfaceHomeomorphFrontierLeft hE e x` in `ℂ × ℝ`. -/
@[simp]
theorem coe_surfaceHomeomorphFrontierLeft_apply (hE : finrank ℝ E = 3)
    (e : s.left ≃ₜ handlebody s.genus) (x : s.surface) :
    (s.surfaceHomeomorphFrontierLeft hE e x : ℂ × ℝ) = e ⟨x.val, x.property.1⟩ := rfl

/-- Underlying point of `(surfaceHomeomorphFrontierLeft hE e).symm y` in `M`. -/
@[simp]
theorem coe_surfaceHomeomorphFrontierLeft_symm_apply (hE : finrank ℝ E = 3)
    (e : s.left ≃ₜ handlebody s.genus) (y : frontier (handlebody s.genus)) :
    ((s.surfaceHomeomorphFrontierLeft hE e).symm y : M) =
      e.symm ⟨y.val, (isClosed_handlebody s.genus).frontier_subset y.property⟩ := rfl

/-- Symmetric counterpart of `surfaceHomeomorphFrontierLeft`: on a 3-manifold without boundary,
any homeomorphism `e : s.right ≃ₜ handlebody s.genus` restricts to a homeomorphism
`s.surface ≃ₜ frontier (handlebody s.genus)`. -/
def surfaceHomeomorphFrontierRight (hE : finrank ℝ E = 3) (e : s.right ≃ₜ handlebody s.genus) :
    s.surface ≃ₜ frontier (handlebody s.genus) where
  toFun x := ⟨e ⟨x.val, x.property.2⟩,
      (s.coe_mem_left_iff hE e ⟨x.val, x.property.2⟩).1 x.property.1⟩
  invFun y := ⟨e.symm ⟨y.val, (isClosed_handlebody s.genus).frontier_subset y.property⟩, by
    rw [s.coe_mem_left_iff hE e, e.apply_symm_apply]
    exact y.property, (e.symm ⟨y.val,
        (isClosed_handlebody s.genus).frontier_subset y.property⟩).property⟩
  left_inv x := by
    apply Subtype.ext
    change ((e.symm (e ⟨x.val, x.property.2⟩) : s.right) : M) = x.val
    rw [e.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    change (e (e.symm ⟨y.val,
        (isClosed_handlebody s.genus).frontier_subset y.property⟩) : ℂ × ℝ) = y.val
    rw [e.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Underlying point of `surfaceHomeomorphFrontierRight hE e x` in `ℂ × ℝ`. -/
@[simp]
theorem coe_surfaceHomeomorphFrontierRight_apply (hE : finrank ℝ E = 3)
    (e : s.right ≃ₜ handlebody s.genus) (x : s.surface) :
    (s.surfaceHomeomorphFrontierRight hE e x : ℂ × ℝ) = e ⟨x.val, x.property.2⟩ := rfl

/-- Underlying point of `(surfaceHomeomorphFrontierRight hE e).symm y` in `M`. -/
@[simp]
theorem coe_surfaceHomeomorphFrontierRight_symm_apply (hE : finrank ℝ E = 3)
    (e : s.right ≃ₜ handlebody s.genus) (y : frontier (handlebody s.genus)) :
    ((s.surfaceHomeomorphFrontierRight hE e).symm y : M) =
      e.symm ⟨y.val, (isClosed_handlebody s.genus).frontier_subset y.property⟩ := rfl

/-- On a 3-manifold without boundary, the Heegaard surface `s.surface` is homeomorphic to the
standard closed orientable surface `frontier (handlebody s.genus)` of genus `s.genus`. -/
theorem nonempty_surface_homeomorph_frontier_handlebody (hE : finrank ℝ E = 3) :
    Nonempty (s.surface ≃ₜ frontier (handlebody s.genus)) :=
  s.nonempty_homeomorph_left.map (s.surfaceHomeomorphFrontierLeft hE)

/-- On a 3-manifold without boundary, the Heegaard surface `s.surface` is path-connected. -/
theorem isPathConnected_surface (hE : finrank ℝ E = 3) : IsPathConnected s.surface :=
  s.isPathConnected_left_inter_right hE

/-- On a 3-manifold without boundary, the Heegaard surface `s.surface` is nonempty. -/
theorem nonempty_surface (hE : finrank ℝ E = 3) : s.surface.Nonempty :=
  (s.isPathConnected_surface hE).nonempty

/-- **Regular closedness (left piece)**: on a 3-manifold without boundary, the first handlebody of
a Heegaard splitting equals the closure of its interior. -/
theorem closure_interior_left (hE : finrank ℝ E = 3) : closure (interior s.left) = s.left := by
  refine Subset.antisymm (closure_minimal interior_subset s.isClosed_left) fun x hx ↦ ?_
  obtain ⟨e⟩ := s.nonempty_homeomorph_left
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have hdim : finrank ℝ E = finrank ℝ (ℂ × ℝ) := by simp [hE, finrank_prod]
  let U : Set (handlebody s.genus) := (↑) ⁻¹' interior (handlebody s.genus)
  have hUcl : closure U = univ := by
    refine eq_univ_of_forall fun p ↦ ?_
    rw [_root_.mem_closure_iff]
    intro V hV hpV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have hpcl : (p : ℂ × ℝ) ∈ closure (interior (handlebody s.genus)) := by
      rw [closure_interior_handlebody]
      exact p.property
    obtain ⟨y, hyW, hyI⟩ := _root_.mem_closure_iff.1 hpcl W hW hpV
    exact ⟨⟨y, interior_subset hyI⟩, hyW, hyI⟩
  have hpre : ⇑e.symm '' U ⊆ (↑) ⁻¹' interior s.left := by
    rintro _ ⟨q, hq, rfl⟩
    change ((e.symm q : s.left) : M) ∈ interior s.left
    rw [← e.coe_apply_mem_interior_iff hdim (e.symm q), e.apply_symm_apply]
    exact hq
  have hxcl : (⟨x, hx⟩ : s.left) ∈ closure ((↑) ⁻¹' interior s.left : Set s.left) := by
    refine closure_mono hpre ?_
    have : (⟨x, hx⟩ : s.left) ∈ ⇑e.symm '' closure U := by
      rw [hUcl, image_univ, e.symm.range_coe]
      exact mem_univ _
    exact image_closure_subset_closure_image e.symm.continuous this
  exact closure_mono (image_preimage_subset _ _)
    (image_closure_subset_closure_image continuous_subtypeVal ⟨⟨x, hx⟩, hxcl, rfl⟩)

/-- **Regular closedness (right piece)**: on a 3-manifold without boundary, the second handlebody
of a Heegaard splitting equals the closure of its interior. -/
theorem closure_interior_right (hE : finrank ℝ E = 3) : closure (interior s.right) = s.right := by
  simpa using s.symm.closure_interior_left hE

end ThreeManifold

end HeegaardSplitting

/-! ### 3. Unconditional Lens Space Heegaard Genus Dichotomy and Finite-Quotient Bounds -/

namespace LensSpace

section OrderOne

/-- For `m = 1`, the acting group `Multiplicative (ZMod 1)` is trivial, so the orbit projection
`LensSpace.mk 1 ℓ` from the unit sphere in `ℂ^{k + 1}` onto `LensSpace 1 ℓ` is bijective. -/
theorem mk_one_bijective {k : ℕ} (ℓ : Fin (k + 1) → (ZMod 1)ˣ) :
    Bijective (mk 1 ℓ) := by
  refine ⟨fun x y hxy ↦ ?_, mk_surjective 1 ℓ⟩
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff 1 ℓ x y).1 hxy
  have ha1 : a = 1 := Subsingleton.elim a 1
  rw [ha1, map_one, LinearIsometryEquiv.coe_one, id_eq] at ha
  exact Subtype.ext ha.symm

/-- **A lens space of order one is homeomorphic to the 3-sphere**: the open quotient projection
`LensSpace.mk 1 ℓ` is a homeomorphism from the unit sphere of `ℂ²` onto `LensSpace 1 ℓ`. -/
def homeomorphSphereOne (ℓ : Fin 2 → (ZMod 1)ˣ) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ LensSpace 1 ℓ :=
  (Equiv.ofBijective (mk 1 ℓ) (mk_one_bijective ℓ)).toHomeomorphOfContinuousOpen
    (continuous_mk 1 ℓ) (isOpenQuotientMap_mk 1 ℓ).isOpenMap

/-- Definitional formula for `TauCeti.LensSpace.homeomorphSphereOne`. -/
theorem homeomorphSphereOne_def (ℓ : Fin 2 → (ZMod 1)ˣ) :
    homeomorphSphereOne ℓ =
      (Equiv.ofBijective (mk 1 ℓ) (mk_one_bijective ℓ)).toHomeomorphOfContinuousOpen
        (continuous_mk 1 ℓ) (isOpenQuotientMap_mk 1 ℓ).isOpenMap := rfl

/-- Evaluation of `homeomorphSphereOne ℓ` equals the quotient projection `LensSpace.mk 1 ℓ`. -/
@[simp]
theorem homeomorphSphereOne_apply (ℓ : Fin 2 → (ZMod 1)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    homeomorphSphereOne ℓ x = mk 1 ℓ x := rfl

/-- Left inverse cancellation of `(homeomorphSphereOne ℓ).symm` on `LensSpace.mk 1 ℓ x`. -/
@[simp]
theorem homeomorphSphereOne_symm_mk (ℓ : Fin 2 → (ZMod 1)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (homeomorphSphereOne ℓ).symm (mk 1 ℓ x) = x :=
  (homeomorphSphereOne ℓ).symm_apply_apply x

/-- Right inverse cancellation of `LensSpace.mk 1 ℓ` on `(homeomorphSphereOne ℓ).symm y`. -/
@[simp]
theorem mk_homeomorphSphereOne_symm (ℓ : Fin 2 → (ZMod 1)ˣ) (y : LensSpace 1 ℓ) :
    mk 1 ℓ ((homeomorphSphereOne ℓ).symm y) = y :=
  (homeomorphSphereOne ℓ).apply_symm_apply y

/-- **A lens space of order one has Heegaard genus zero**, as it is homeomorphic to `S³`. -/
@[simp]
theorem heegaardGenus_one (ℓ : Fin 2 → (ZMod 1)ˣ) : heegaardGenus (LensSpace 1 ℓ) = 0 := by
  rw [← heegaardGenus_congr (homeomorphSphereOne ℓ)]
  exact heegaardGenus_sphere

/-- The fundamental group of a three-dimensional lens space of order one has rank zero at every
basepoint `x`. -/
@[simp]
theorem rank_fundamentalGroup_one (ℓ : Fin 2 → (ZMod 1)ˣ) (x : LensSpace 1 ℓ) :
    Group.rank (FundamentalGroup (LensSpace 1 ℓ) x) = 0 := by
  have : SimplyConnectedSpace (LensSpace 1 ℓ) := (simplyConnectedSpace_iff 1 ℓ le_rfl).2 rfl
  exact Group.rank_eq_zero _

end OrderOne

section Dichotomy

variable (m : ℕ) [NeZero m] (ℓ : Fin 2 → (ZMod m)ˣ)

/-- **Complete Heegaard genus dichotomy for three-dimensional lens spaces**: for every `m ≥ 1`,
`heegaardGenus (LensSpace m ℓ)` is `0` when `m = 1` (where `L(1; ℓ) ≅ S³`) and `1` when `m ≠ 1`.
-/
theorem heegaardGenus_eq_ite : heegaardGenus (LensSpace m ℓ) = if m = 1 then 0 else 1 := by
  split_ifs with hm
  · subst hm
    exact heegaardGenus_one ℓ
  · exact heegaardGenus_eq_one m ℓ hm

/-- **Complete fundamental-group rank dichotomy for three-dimensional lens spaces**: for every
`m ≥ 1` and every basepoint `x`, `Group.rank (FundamentalGroup (LensSpace m ℓ) x)` is `0` when
`m = 1` and `1` when `m ≠ 1`. -/
theorem rank_fundamentalGroup_eq_ite (x : LensSpace m ℓ) :
    Group.rank (FundamentalGroup (LensSpace m ℓ) x) = if m = 1 then 0 else 1 := by
  split_ifs with hm
  · subst hm
    exact rank_fundamentalGroup_one ℓ x
  · exact rank_fundamentalGroup_eq_one m ℓ hm x

/-- **Unconditional Waldhausen rank-versus-genus equation for lens spaces**: for *every* positive
modulus `m` (including `m = 1`), the Heegaard genus of `LensSpace m ℓ` equals the rank of its
fundamental group at every basepoint `x`. -/
theorem heegaardGenus_eq_rank_fundamentalGroup (x : LensSpace m ℓ) :
    heegaardGenus (LensSpace m ℓ) = Group.rank (FundamentalGroup (LensSpace m ℓ) x) := by
  rw [heegaardGenus_eq_ite, rank_fundamentalGroup_eq_ite]

/-- A three-dimensional lens space `LensSpace m ℓ` has Heegaard genus zero if and only if `m = 1`.
-/
@[simp]
theorem heegaardGenus_eq_zero_iff : heegaardGenus (LensSpace m ℓ) = 0 ↔ m = 1 := by
  rw [heegaardGenus_eq_ite]
  split_ifs with hm <;> simp [hm]

/-- A three-dimensional lens space `LensSpace m ℓ` has Heegaard genus one if and only if `m ≠ 1`.
-/
@[simp]
theorem heegaardGenus_eq_one_iff : heegaardGenus (LensSpace m ℓ) = 1 ↔ m ≠ 1 := by
  rw [heegaardGenus_eq_ite]
  split_ifs with hm <;> simp [hm]

end Dichotomy

end LensSpace

section FiniteQuotientBounds

/-- Restricting homomorphisms `G →* Q` to a generating finset `S` of `G` is injective. -/
private theorem injective_restrict_generating_finset {G Q : Type*} [Group G] [Group Q]
    {S : Finset G} (hSgen : Subgroup.closure (S : Set G) = ⊤) :
    Injective (fun (φ : G →* Q) (s : ↥S) ↦ φ s.val) := fun φ₁ φ₂ h ↦ by
  have htop : (⊤ : Subgroup G) ≤ MonoidHom.eqLocus φ₁ φ₂ := by
    rw [← hSgen, Subgroup.closure_le]
    exact fun s hs ↦ congrFun h ⟨s, hs⟩
  exact MonoidHom.ext fun g ↦ htop (Subgroup.mem_top g)

/-- **Finite-target homomorphism bound by group rank**: if `G` is finitely generated and `Q` is a
finite group, then `Nat.card (G →* Q) ≤ (Nat.card Q) ^ Group.rank G`, since every homomorphism out
of `G` is uniquely determined by its values on a minimal generating set of size `Group.rank G`. -/
theorem card_monoidHom_le_pow_rank (G Q : Type*) [Group G] [Group.FG G] [Group Q] [Finite Q] :
    Nat.card (G →* Q) ≤ (Nat.card Q) ^ Group.rank G := by
  classical
  obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec G
  refine (Nat.card_le_card_of_injective _ (injective_restrict_generating_finset hSgen)).trans_eq ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hScard]

/-- **Finite-quotient lower bound on Heegaard genus (homomorphism-counting form)**: for any
3-manifold `M` without boundary (`Module.finrank ℝ E = 3`) admitting a Heegaard splitting, any
basepoint `x : M`, and any finite group `Q`,
`Nat.card (FundamentalGroup M x →* Q) ≤ (Nat.card Q) ^ heegaardGenus M`. -/
theorem card_monoidHom_fundamentalGroup_le_pow_heegaardGenus {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (hE : finrank ℝ E = 3) [Nonempty (HeegaardSplitting M)] (x : M)
    (Q : Type*) [Group Q] [Finite Q] :
    Nat.card (FundamentalGroup M x →* Q) ≤ (Nat.card Q) ^ heegaardGenus M := by
  have : Group.FG (FundamentalGroup M x) :=
    (Classical.arbitrary (HeegaardSplitting M)).fg_fundamentalGroup hE x
  refine (card_monoidHom_le_pow_rank (FundamentalGroup M x) Q).trans ?_
  exact Nat.pow_le_pow_right Nat.card_pos (rank_fundamentalGroup_le_heegaardGenus hE x)

/-- **Elementary abelian `p`-quotient lower bound on Heegaard genus**: if `M` is a 3-manifold
without boundary (`Module.finrank ℝ E = 3`) admitting a Heegaard splitting and `π₁(M, x)` surjects
onto `(ℤ/pℤ)^k` (`Fin k → Multiplicative (ZMod p)`) for a prime `p`, then `k ≤ heegaardGenus M`. -/
theorem le_heegaardGenus_of_surjective_pi_zmod {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (hE : finrank ℝ E = 3) [Nonempty (HeegaardSplitting M)] {x : M} {p k : ℕ}
    [Fact p.Prime] {φ : FundamentalGroup M x →* (Fin k → Multiplicative (ZMod p))}
    (hφ : Surjective φ) : k ≤ heegaardGenus M := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have : Group.FG (FundamentalGroup M x) :=
    (Classical.arbitrary (HeegaardSplitting M)).fg_fundamentalGroup hE x
  have : Finite (FundamentalGroup M x →* Multiplicative (ZMod p)) := IsMulFG.finite_monoidHom
  let V := Fin k → Multiplicative (ZMod p)
  have hcomp : Injective (fun ψ : V →* Multiplicative (ZMod p) ↦ ψ.comp φ) :=
    fun ψ₁ ψ₂ h ↦ (MonoidHom.cancel_right hφ).1 h
  have hupper := card_monoidHom_fundamentalGroup_le_pow_heegaardGenus hE x (Multiplicative (ZMod p))
  have hlower : p ^ k ≤ Nat.card (FundamentalGroup M x →* Multiplicative (ZMod p)) := by
    let coordHom : (Fin k → Multiplicative (ZMod p)) → (V →* Multiplicative (ZMod p)) :=
      fun c ↦
        { toFun := fun v ↦ ∏ i : Fin k, Multiplicative.ofAdd ((c i).toAdd * (v i).toAdd)
          map_one' := Finset.prod_eq_one fun i _ ↦ by
            rw [Pi.one_apply, toAdd_one, mul_zero, ofAdd_zero]
          map_mul' := fun u v ↦ by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Pi.mul_apply, toAdd_mul, mul_add, ofAdd_add] }
    have hcoord_inj : Injective coordHom := fun c₁ c₂ hc ↦ by
      funext j
      classical
      let ej : V := Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod p))
      have hj := DFunLike.congr_fun hc ej
      change (∏ i : Fin k, Multiplicative.ofAdd ((c₁ i).toAdd * (ej i).toAdd)) =
        ∏ i : Fin k, Multiplicative.ofAdd ((c₂ i).toAdd * (ej i).toAdd) at hj
      rw [Finset.prod_eq_single j, Finset.prod_eq_single j] at hj
      · simpa [ej, Pi.mulSingle_eq_same] using hj
      · intro i _ hij
        simp [ej, Pi.mulSingle_eq_of_ne hij]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
      · intro i _ hij
        simp [ej, Pi.mulSingle_eq_of_ne hij]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    calc p ^ k = Nat.card V := by
          rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      _ ≤ Nat.card (FundamentalGroup M x →* Multiplicative (ZMod p)) :=
          Nat.card_le_card_of_injective _ (hcomp.comp hcoord_inj)
  have hcardP : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hcardP] at hupper
  exact (Nat.pow_le_pow_iff_right hp).1 (hlower.trans hupper)

/-- Active non-vacuity witness for the elementary abelian `p`-quotient bound: for every prime `p`
and weight tuple `ℓ`, `LensSpace p ℓ` satisfies `1 ≤ heegaardGenus (LensSpace p ℓ)` via a
surjective homomorphism `π₁(LensSpace p ℓ, x) →* (Fin 1 → Multiplicative (ZMod p))`, matching its
exact Heegaard genus `1`. -/
theorem one_le_heegaardGenus_lensSpace_prime (p : ℕ) [Fact p.Prime] (ℓ : Fin 2 → (ZMod p)ˣ) :
    1 ≤ heegaardGenus (LensSpace p ℓ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let e : FundamentalGroup (LensSpace p ℓ) (LensSpace.mk p ℓ y) ≃*
      (Fin 1 → Multiplicative (ZMod p)) :=
    (LensSpace.fundamentalGroupMulEquiv p ℓ le_rfl ⟨y, rfl⟩).trans
      (MulEquiv.piUnique fun _ : Fin 1 ↦ Multiplicative (ZMod p)).symm
  exact le_heegaardGenus_of_surjective_pi_zmod (E := EuclideanSpace ℝ (Fin 3)) (by simp)
    (φ := e.toMonoidHom) e.surjective

end FiniteQuotientBounds

end TauCeti
