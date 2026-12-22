module

public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# Gershgorin Regions, Cluster Multiplicity, Component Diameter Bounds, and Matched Eigenvalues

This module extends `PaperLib.LinearAlgebra.Matrix.GershgorinDisc` from single isolated discs to
arbitrary separated clusters and connected components of the Gershgorin union region:

1. **Gershgorin union region (`Matrix.gershgorinRegion`)**: the union `⋃ i : n, A.gershgorinDisc i`
   of row Gershgorin discs over `[SeminormedAddCommGroup 𝕜]`, with membership, diagonal-center
   inclusion, simultaneous row-column reindexing invariance, diagonal-matrix evaluation,
   closedness, compactness in proper spaces, and spectral/characteristic-root containment over
   `[NormedField 𝕜]`.
2. **Separated-cluster multiplicity theorem over `ℂ`**: for any closed disjoint sets `U, V : Set ℂ`
   covering `A.gershgorinRegion` (and equivalently any `S : Set ℂ` such that both `S` and
   `A.gershgorinRegion \ S` are closed), Rouché local constancy along the off-diagonal homotopy
   `t ↦ diag(A) + t • offDiag(A)` on `[0, 1]` proves that the number of roots of `A.charpoly` in
   `U` counted with algebraic multiplicity equals `(Finset.univ.filter fun i ↦ A i i ∈ U).card`.
3. **Connected components, diameter bound, and matched eigenvalue enumeration**: over any normed
   real vector space `[SeminormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]`, every connected component
   `connectedComponentIn A.gershgorinRegion z` equals the union of the discs reachable by chains of
   overlapping Gershgorin discs, is both closed and relatively open in `A.gershgorinRegion`, and has
   diameter bounded by `2 * ∑ j ∈ {j | A j j ∈ C}, A.offDiagRowSum j`. Over `ℂ`, every connected
   component `C` contains `(Finset.univ.filter fun j ↦ A j j ∈ C).card` roots counted with
   multiplicity (at least one when `C` is nonempty), and gluing component bijections yields an
   enumeration `eig : n → ℂ` of `A.charpoly.roots` with
   `eig i ∈ connectedComponentIn A.gershgorinRegion (A i i)` for all `i : n`.
4. **Concrete benchmark and sharpness witnesses**: a `3 × 3` matrix with an overlapping two-disc
   cluster of multiplicity `2` separated from a singleton disc of multiplicity `1`, and a `2 × 2`
   matrix attaining equality `‖z - w‖ = 2 * ∑ j, A.offDiagRowSum j` in the component diameter bound.

## Main declarations

- `Matrix.gershgorinRegion`, `Matrix.mem_gershgorinRegion_iff`,
  `Matrix.gershgorinDisc_subset_gershgorinRegion`, `Matrix.diag_mem_gershgorinRegion`,
  `Matrix.isClosed_gershgorinRegion`, `Matrix.isCompact_gershgorinRegion`,
  `Matrix.isRoot_charpoly_mem_gershgorinRegion`, `Matrix.spectrum_subset_gershgorinRegion`.
- `Matrix.card_roots_charpoly_filter_eq_of_isClosed_disjoint_cover`,
  `Matrix.sum_rootMultiplicity_charpoly_eq_of_isClosed_disjoint_cover`,
  `Matrix.card_roots_charpoly_filter_eq_of_isClosed_sdiff_gershgorinRegion`,
  `Matrix.sum_rootMultiplicity_charpoly_eq_of_isClosed_sdiff_gershgorinRegion`,
  `Matrix.finsum_rootMultiplicity_charpoly_eq_of_isClosed_disjoint_cover`.
- `Matrix.gershgorinOverlap`, `Matrix.isConnected_gershgorinDisc`,
  `Matrix.diag_mem_connectedComponentIn_iff_reflTransGen`,
  `Matrix.connectedComponentIn_gershgorinRegion_eq_biUnion`,
  `Matrix.isClosed_connectedComponentIn_gershgorinRegion`,
  `Matrix.isClosed_sdiff_connectedComponentIn_gershgorinRegion`,
  `Matrix.finite_image_connectedComponentIn_gershgorinRegion`,
  `Matrix.ncard_image_connectedComponentIn_gershgorinRegion_le`,
  `Matrix.norm_sub_le_two_mul_sum_offDiagRowSum_of_mem_connectedComponentIn`,
  `Matrix.card_roots_charpoly_mem_connectedComponentIn_gershgorinRegion`,
  `Matrix.exists_isRoot_charpoly_mem_connectedComponentIn_gershgorinRegion`,
  `Matrix.exists_map_univ_eq_roots_charpoly_and_mem_connectedComponentIn`.
- `Matrix.gershgorinRegion_cluster_threeByThree_witness`,
  `Matrix.gershgorinRegion_diameter_sharpness_twoByTwo_witness`.

## References

* Daniel Falkowski, Carl-Fredrik Lidgren, *Conjugating by singular operators: On the boundedness
  of similarity transforms near singular points*, arXiv:2410.19161 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### The Gershgorin union region -/

section GershgorinRegion

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup 𝕜]

/-- The (row) Gershgorin region `⋃ i : n, A.gershgorinDisc i` of a square matrix
`A : Matrix n n 𝕜`. -/
noncomputable def gershgorinRegion (A : Matrix n n 𝕜) : Set 𝕜 :=
  ⋃ i : n, A.gershgorinDisc i

/-- Definitional expansion of `Matrix.gershgorinRegion` as the indexed union of row Gershgorin
discs. -/
theorem gershgorinRegion_def (A : Matrix n n 𝕜) :
    A.gershgorinRegion = ⋃ i : n, A.gershgorinDisc i := rfl

/-- Membership characterization for `Matrix.gershgorinRegion`: `μ ∈ A.gershgorinRegion` iff `μ`
belongs to `A.gershgorinDisc i` for some `i : n`. -/
@[simp, grind =] theorem mem_gershgorinRegion_iff {A : Matrix n n 𝕜} {μ : 𝕜} :
    μ ∈ A.gershgorinRegion ↔ ∃ i : n, μ ∈ A.gershgorinDisc i :=
  Set.mem_iUnion

/-- Each row Gershgorin disc `A.gershgorinDisc i` is contained in `A.gershgorinRegion`. -/
theorem gershgorinDisc_subset_gershgorinRegion (A : Matrix n n 𝕜) (i : n) :
    A.gershgorinDisc i ⊆ A.gershgorinRegion :=
  Set.subset_iUnion A.gershgorinDisc i

/-- Every diagonal entry `A i i` lies in `A.gershgorinRegion`. -/
theorem diag_mem_gershgorinRegion (A : Matrix n n 𝕜) (i : n) :
    A i i ∈ A.gershgorinRegion :=
  A.gershgorinDisc_subset_gershgorinRegion i (A.self_mem_gershgorinDisc i)

/-- Over an empty index type, `A.gershgorinRegion` is empty. -/
@[simp, grind =] theorem gershgorinRegion_empty [IsEmpty n] (A : Matrix n n 𝕜) :
    A.gershgorinRegion = ∅ := by
  ext μ; simp

/-- Over a nonempty index type, `A.gershgorinRegion` is nonempty. -/
theorem gershgorinRegion_nonempty [Nonempty n] (A : Matrix n n 𝕜) :
    A.gershgorinRegion.Nonempty :=
  let ⟨i⟩ := ‹Nonempty n›
  ⟨A i i, A.diag_mem_gershgorinRegion i⟩

/-- For any finite index type, `A.gershgorinRegion` is a closed subset of `𝕜`. -/
theorem isClosed_gershgorinRegion (A : Matrix n n 𝕜) :
    IsClosed A.gershgorinRegion :=
  isClosed_iUnion_of_finite fun i ↦ A.isClosed_gershgorinDisc i

/-- Over a proper seminormed additive group, `A.gershgorinRegion` is compact. -/
theorem isCompact_gershgorinRegion [ProperSpace 𝕜] (A : Matrix n n 𝕜) :
    IsCompact A.gershgorinRegion :=
  isCompact_iUnion fun i ↦ A.isCompact_gershgorinDisc i

end GershgorinRegion

section GershgorinRegionReindexAndSpectrum

variable {m n 𝕜 : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Simultaneous row-column reindexing along `e : m ≃ n` preserves `Matrix.gershgorinRegion`. -/
@[simp, grind =] theorem gershgorinRegion_submatrix_equiv [SeminormedAddCommGroup 𝕜]
    (A : Matrix n n 𝕜) (e : m ≃ n) :
    (A.submatrix e e).gershgorinRegion = A.gershgorinRegion := by
  ext μ
  simp only [mem_gershgorinRegion_iff, gershgorinDisc_submatrix_equiv]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

/-- Over a normed additive group, the Gershgorin region of `diagonal d` is `Set.range d`. -/
@[simp, grind =] theorem gershgorinRegion_diagonal [NormedAddCommGroup 𝕜] (d : n → 𝕜) :
    (diagonal d).gershgorinRegion = Set.range d := by
  ext μ; simp [eq_comm]

/-- Every eigenvalue of `Matrix.toLin' A` over a normed field belongs to `A.gershgorinRegion`. -/
theorem eigenvalue_mem_gershgorinRegion [NormedField 𝕜] {A : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    μ ∈ A.gershgorinRegion :=
  eigenvalue_mem_iUnion_gershgorinDisc hμ

/-- Every root of `A.charpoly` over a normed field belongs to `A.gershgorinRegion`. -/
theorem isRoot_charpoly_mem_gershgorinRegion [NormedField 𝕜] {A : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : A.charpoly.IsRoot μ) :
    μ ∈ A.gershgorinRegion :=
  isRoot_charpoly_mem_iUnion_gershgorinDisc hμ

/-- Over a normed field, `spectrum 𝕜 A` is contained in `A.gershgorinRegion`. -/
theorem spectrum_subset_gershgorinRegion [NormedField 𝕜] (A : Matrix n n 𝕜) :
    spectrum 𝕜 A ⊆ A.gershgorinRegion :=
  A.spectrum_subset_iUnion_gershgorinDisc

end GershgorinRegionReindexAndSpectrum

/-! ### Separated-cluster multiplicity theorem over `ℂ` -/

section ClusterMultiplicityComplex

open Polynomial Metric

section HomotopyDefs

variable {n : Type*} [DecidableEq n]

private def gershgorinHomotopy (A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.of fun r s ↦ if r = s then A r r else (t : ℂ) * A r s

private lemma gershgorinHomotopy_zero (A : Matrix n n ℂ) :
    gershgorinHomotopy A 0 = diagonal fun r ↦ A r r := by
  ext r s; by_cases hrs : r = s <;> simp [gershgorinHomotopy, hrs]

private lemma gershgorinHomotopy_one (A : Matrix n n ℂ) :
    gershgorinHomotopy A 1 = A := by
  ext r s; by_cases hrs : r = s <;> simp [gershgorinHomotopy, hrs]

private lemma gershgorinHomotopy_diag (A : Matrix n n ℂ) (t : ℝ) (r : n) :
    gershgorinHomotopy A t r r = A r r := by
  simp [gershgorinHomotopy]

end HomotopyDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma offDiagRowSum_gershgorinHomotopy (A : Matrix n n ℂ) (t : ℝ) (r : n) :
    (gershgorinHomotopy A t).offDiagRowSum r = |t| * A.offDiagRowSum r := by
  rw [offDiagRowSum_def, offDiagRowSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [gershgorinHomotopy, (Finset.mem_erase.mp hs).1.symm, Complex.norm_real]

private lemma gershgorinRegion_gershgorinHomotopy_subset {A : Matrix n n ℂ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (gershgorinHomotopy A t).gershgorinRegion ⊆ A.gershgorinRegion := by
  intro z hz
  obtain ⟨r, hr⟩ := mem_gershgorinRegion_iff.mp hz
  refine mem_gershgorinRegion_iff.mpr ⟨r, ?_⟩
  rw [mem_gershgorinDisc_iff, gershgorinHomotopy_diag, offDiagRowSum_gershgorinHomotopy,
    abs_of_nonneg ht.1] at hr
  exact mem_gershgorinDisc_iff.mpr
    (hr.trans (mul_le_of_le_one_left (A.offDiagRowSum_nonneg r) ht.2))

private lemma continuous_eval_charpoly_gershgorinHomotopy (A : Matrix n n ℂ) :
    Continuous fun q : ℝ × ℂ ↦ (gershgorinHomotopy A q.1).charpoly.eval q.2 := by
  have heq : (fun q : ℝ × ℂ ↦ (gershgorinHomotopy A q.1).charpoly.eval q.2) =
      fun q : ℝ × ℂ ↦ (Matrix.scalar n q.2 - gershgorinHomotopy A q.1).det :=
    funext fun q ↦ Matrix.eval_charpoly (gershgorinHomotopy A q.1) q.2
  rw [heq]
  refine Continuous.matrix_det (continuous_matrix fun r s ↦ ?_)
  by_cases hrs : r = s
  · subst hrs
    have hentry : (fun q : ℝ × ℂ ↦ (Matrix.scalar n q.2 - gershgorinHomotopy A q.1) r r) =
        fun q : ℝ × ℂ ↦ q.2 - A r r := by ext q; simp [gershgorinHomotopy]
    exact hentry ▸ continuous_snd.sub continuous_const
  · have hentry : (fun q : ℝ × ℂ ↦ (Matrix.scalar n q.2 - gershgorinHomotopy A q.1) r s) =
        fun q : ℝ × ℂ ↦ -((q.1 : ℂ) * A r s) := by ext q; simp [gershgorinHomotopy, hrs]
    exact hentry ▸ ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).neg

private lemma analyticOrderNatAt_eval_eq_rootMultiplicity {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun w : ℂ ↦ p.eval w) z = p.rootMultiplicity z := by
  rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hp z, ENat.toNat_natCast]

private lemma card_roots_filter_eq_sum_rootMultiplicity (p : ℂ[X]) (S : Set ℂ)
    [DecidablePred (· ∈ S)] :
    (p.roots.filter (· ∈ S)).card =
      ∑ μ ∈ p.roots.toFinset with μ ∈ S, p.rootMultiplicity μ := by
  rw [← Multiset.toFinset_sum_count_eq (p.roots.filter (· ∈ S)), Multiset.toFinset_filter]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [Multiset.count_filter_of_pos (Finset.mem_filter.mp hμ).2, Polynomial.count_roots]

private lemma finsum_analyticOrderNatAt_ball_eq_sum_rootMultiplicity {p : ℂ[X]} (hp : p ≠ 0)
    (c : ℂ) (ε : ℝ) [DecidablePred (· ∈ ball c ε)] :
    (∑ᶠ z ∈ ball c ε, analyticOrderNatAt (fun w : ℂ ↦ p.eval w) z) =
      ∑ z ∈ p.roots.toFinset.filter (· ∈ ball c ε), p.rootMultiplicity z := by
  have hf := finsum_mem_eq_sum_of_subset
    (fun w : ℂ ↦ analyticOrderNatAt (fun u : ℂ ↦ p.eval u) w)
    (s := ball c ε) (t := p.roots.toFinset.filter (· ∈ ball c ε))
    (fun z ⟨hzb, hzs⟩ ↦ by
      rw [Function.mem_support, analyticOrderNatAt_eval_eq_rootMultiplicity hp z] at hzs
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr ?_),
        hzb⟩
      by_contra hnr
      exact hzs (Polynomial.rootMultiplicity_eq_zero hnr))
    (fun z hz ↦ (Finset.mem_filter.mp hz).2)
  exact hf.trans (Finset.sum_congr rfl fun z _ ↦ analyticOrderNatAt_eval_eq_rootMultiplicity hp z)

private lemma exists_pos_forall_le_finset {α : Type*} (F : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ F, 0 < f x) :
    ∃ ε > 0, ∀ x ∈ F, ε ≤ f x := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, hle⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    refine ⟨min ε (f a), lt_min hε (hf a (Finset.mem_insert_self a s)), fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle x hxs)

private lemma exists_separating_radius (R₀ : Finset ℂ) {S T : Set ℂ}
    (hS : IsClosed S) (hT : IsClosed T) (hdisj : Disjoint S T) :
    ∃ ε > 0,
      (∀ μ ∈ R₀, μ ∈ S → closedBall μ ε ⊆ Tᶜ) ∧
      (∀ μ ∈ R₀, μ ∉ S → closedBall μ ε ⊆ Sᶜ) ∧
      (∀ μ ∈ R₀, ∀ ν ∈ R₀, μ ≠ ν → Disjoint (closedBall μ ε) (closedBall ν ε)) := by
  classical
  have hex_sep : ∀ μ ∈ R₀, ∃ r > 0,
      (μ ∈ S → closedBall μ r ⊆ Tᶜ) ∧ (μ ∉ S → closedBall μ r ⊆ Sᶜ) := fun μ _ ↦ by
    by_cases hμS : μ ∈ S
    · have hμT : μ ∈ Tᶜ := Set.disjoint_left.mp hdisj hμS
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (hT.isOpen_compl.mem_nhds hμT)
      exact ⟨r, hr_pos, fun _ ↦ hr_sub, fun h ↦ (h hμS).elim⟩
    · obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (hS.isOpen_compl.mem_nhds hμS)
      exact ⟨r, hr_pos, fun h ↦ (hμS h).elim, fun _ ↦ hr_sub⟩
  let rSep : ℂ → ℝ := fun μ ↦
    if hμ : μ ∈ R₀ then (hex_sep μ hμ).choose else 1
  have hrSep_pos : ∀ μ ∈ R₀, 0 < rSep μ := fun μ hμ ↦ by
    simp only [rSep, hμ, ↓reduceDIte]; exact (hex_sep μ hμ).choose_spec.1
  obtain ⟨ε₁, hε₁_pos, hε₁_le⟩ := exists_pos_forall_le_finset R₀ rSep hrSep_pos
  obtain ⟨ε₂, hε₂_pos, hε₂_le⟩ := exists_pos_forall_le_finset R₀.offDiag
    (fun q ↦ dist q.1 q.2 / 3)
    (fun q hq ↦ div_pos (dist_pos.mpr (Finset.mem_offDiag.mp hq).2.2) (by norm_num))
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, ?_, ?_, ?_⟩
  · intro μ hμ hμS
    have hle : min ε₁ ε₂ ≤ (hex_sep μ hμ).choose := by
      have h := (min_le_left ε₁ ε₂).trans (hε₁_le μ hμ)
      simpa only [rSep, hμ, ↓reduceDIte] using h
    exact (closedBall_subset_closedBall hle).trans ((hex_sep μ hμ).choose_spec.2.1 hμS)
  · intro μ hμ hμS
    have hle : min ε₁ ε₂ ≤ (hex_sep μ hμ).choose := by
      have h := (min_le_left ε₁ ε₂).trans (hε₁_le μ hμ)
      simpa only [rSep, hμ, ↓reduceDIte] using h
    exact (closedBall_subset_closedBall hle).trans ((hex_sep μ hμ).choose_spec.2.2 hμS)
  · intro μ hμ ν hν hne
    have hq : (μ, ν) ∈ R₀.offDiag := Finset.mem_offDiag.mpr ⟨hμ, hν, hne⟩
    have hle : min ε₁ ε₂ ≤ dist μ ν / 3 := (min_le_right ε₁ ε₂).trans (hε₂_le (μ, ν) hq)
    have hpos : 0 < dist μ ν := dist_pos.mpr hne
    rw [disjoint_closedBall_closedBall_iff (lt_min hε₁_pos hε₂_pos).le
      (lt_min hε₁_pos hε₂_pos).le]
    linarith

private lemma locally_constant_homotopy_root_count (A : Matrix n n ℂ) {S T : Set ℂ}
    [DecidablePred (· ∈ S)] (hS : IsClosed S) (hT : IsClosed T) (hdisj : Disjoint S T)
    (hcov : A.gershgorinRegion ⊆ S ∪ T) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist t t₀ < δ →
      (((gershgorinHomotopy A t).charpoly.roots.filter (· ∈ S)).card) =
        (((gershgorinHomotopy A t₀).charpoly.roots.filter (· ∈ S)).card) := by
  classical
  set p₀ : ℂ[X] := (gershgorinHomotopy A t₀).charpoly
  have hp₀_ne : p₀ ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  let R₀ : Finset ℂ := p₀.roots.toFinset
  obtain ⟨ε, hε_pos, hsepT, hsepS, hpair⟩ := exists_separating_radius R₀ hS hT hdisj
  let L : Set ℂ :=
    (A.gershgorinRegion \ ⋃ μ ∈ R₀, ball μ ε) ∪ ⋃ μ ∈ R₀, sphere μ ε
  have hL_comp : IsCompact L :=
    (A.isCompact_gershgorinRegion.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)).union
      (R₀.finite_toSet.isCompact_biUnion fun μ _ ↦ isCompact_sphere μ ε)
  have hp₀_ne_L : ∀ z ∈ L, p₀.eval z ≠ 0 := by
    intro z hz heval
    have hzR₀ : z ∈ R₀ := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₀_ne).mpr heval)
    rcases hz with ⟨_, hz_not_ball⟩ | hz_sph
    · exact hz_not_ball (Set.mem_biUnion hzR₀ (mem_ball_self hε_pos))
    · obtain ⟨μ, hμR₀, hzμ⟩ := Set.mem_iUnion₂.mp hz_sph
      by_cases hz_eq : z = μ
      · subst hz_eq
        rw [mem_sphere, dist_self] at hzμ
        linarith
      · exact Set.disjoint_left.mp (hpair μ hμR₀ z hzR₀ (Ne.symm hz_eq))
          (sphere_subset_closedBall hzμ) (mem_closedBall_self hε_pos.le)
  by_cases hL_ne : L.Nonempty
  · let F : ℝ × ℂ → ℂ := fun q ↦ (gershgorinHomotopy A q.1).charpoly.eval q.2
    have hF_cont : Continuous F := continuous_eval_charpoly_gershgorinHomotopy A
    have hp₀_cont : Continuous fun z : ℂ ↦ p₀.eval z :=
      hF_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨z₀, hz₀L, hz₀_min⟩ := hL_comp.exists_isMinOn hL_ne
      (continuous_norm.comp hp₀_cont).continuousOn
    set m : ℝ := ‖p₀.eval z₀‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hp₀_ne_L z₀ hz₀L)
    let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) 1 ×ˢ L
    have hK_comp : IsCompact K := isCompact_Icc.prod hL_comp
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous hF_cont.continuousOn) m hm_pos
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    set pt : ℂ[X] := (gershgorinHomotopy A t).charpoly
    have hpt_ne : pt ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    let Rt : Finset ℂ := pt.roots.toFinset
    have hdiff_lt : ∀ z ∈ L, ‖p₀.eval z - pt.eval z‖ < ‖p₀.eval z‖ := fun z hz ↦ by
      have hlt_m : ‖p₀.eval z - pt.eval z‖ < m := by
        simpa [F, p₀, pt, dist_eq_norm] using
          hδ (t₀, z) ⟨ht₀, hz⟩ (t, z) ⟨ht, hz⟩
            (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]; exact hdist)
      exact hlt_m.trans_le (hz₀_min hz)
    have hRt_in_balls : ∀ z ∈ Rt, ∃ μ ∈ R₀, z ∈ ball μ ε := fun z hz ↦ by
      have hroot : pt.IsRoot z := (Polynomial.mem_roots hpt_ne).mp (Multiset.mem_toFinset.mp hz)
      have hzG : z ∈ A.gershgorinRegion :=
        gershgorinRegion_gershgorinHomotopy_subset ht (isRoot_charpoly_mem_gershgorinRegion hroot)
      by_contra hnot
      have hzL : z ∈ L := Or.inl ⟨hzG, fun hmem ↦ by
        obtain ⟨μ, hμ, hzb⟩ := Set.mem_iUnion₂.mp hmem
        exact hnot ⟨μ, hμ, hzb⟩⟩
      have hlt := hdiff_lt z hzL
      rw [Polynomial.IsRoot.def.mp hroot, sub_zero] at hlt
      exact lt_irrefl _ hlt
    have hrouche_ball : ∀ μ ∈ R₀,
        (∑ z ∈ Rt.filter (· ∈ ball μ ε), pt.rootMultiplicity z) = p₀.rootMultiplicity μ := by
      intro μ hμ
      have hr := TauCeti.rouche (c := μ) (R := ε)
        (f := fun w ↦ p₀.eval w) (g := fun w ↦ pt.eval w)
        ((AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _))
        ((AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _))
        (fun z hz ↦ hdiff_lt z (Or.inr (Set.mem_biUnion hμ hz)))
      rw [finsum_analyticOrderNatAt_ball_eq_sum_rootMultiplicity hp₀_ne,
        finsum_analyticOrderNatAt_ball_eq_sum_rootMultiplicity hpt_ne] at hr
      have hfilter_p₀ : R₀.filter (· ∈ ball μ ε) = {μ} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hzR₀, hzb⟩ ↦ ?_, ?_⟩
        · by_contra hne
          exact Set.disjoint_left.mp (hpair μ hμ z hzR₀ (Ne.symm hne))
            (ball_subset_closedBall hzb) (mem_closedBall_self hε_pos.le)
        · rintro rfl
          exact ⟨hμ, mem_ball_self hε_pos⟩
      change (∑ z ∈ R₀.filter (· ∈ ball μ ε), p₀.rootMultiplicity z) =
        ∑ z ∈ Rt.filter (· ∈ ball μ ε), pt.rootMultiplicity z at hr
      rw [hfilter_p₀, Finset.sum_singleton] at hr
      exact hr.symm
    have hRt_filter_eq : Rt.filter (fun z ↦ z ∈ S) =
        (R₀.filter (fun μ ↦ μ ∈ S)).biUnion (fun μ ↦ Rt.filter (· ∈ ball μ ε)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      refine ⟨fun ⟨hzRt, hzS⟩ ↦ ?_, fun ⟨μ, ⟨hμR₀, hμS⟩, hzRt, hzb⟩ ↦ ⟨hzRt, ?_⟩⟩
      · obtain ⟨μ, hμR₀, hzb⟩ := hRt_in_balls z hzRt
        refine ⟨μ, ⟨hμR₀, ?_⟩, hzRt, hzb⟩
        by_contra hμ_notS
        exact hsepS μ hμR₀ hμ_notS (ball_subset_closedBall hzb) hzS
      · have hroot : pt.IsRoot z :=
          (Polynomial.mem_roots hpt_ne).mp (Multiset.mem_toFinset.mp hzRt)
        have hzG : z ∈ A.gershgorinRegion :=
          gershgorinRegion_gershgorinHomotopy_subset ht (isRoot_charpoly_mem_gershgorinRegion hroot)
        rcases hcov hzG with hzS | hzT
        · exact hzS
        · exact (hsepT μ hμR₀ hμS (ball_subset_closedBall hzb) hzT).elim
    have hdisj_balls : Set.PairwiseDisjoint (↑(R₀.filter (fun μ ↦ μ ∈ S)))
        (fun μ ↦ Rt.filter (· ∈ ball μ ε)) := by
      intro μ hμ ν hν hne
      refine Finset.disjoint_filter.mpr fun z _ hzbμ hzbν ↦ ?_
      exact Set.disjoint_left.mp
        (hpair μ (Finset.mem_filter.mp hμ).1 ν (Finset.mem_filter.mp hν).1 hne)
        (ball_subset_closedBall hzbμ) (ball_subset_closedBall hzbν)
    rw [card_roots_filter_eq_sum_rootMultiplicity pt S,
      card_roots_filter_eq_sum_rootMultiplicity p₀ S]
    have hcongr_t : pt.roots.toFinset.filter (· ∈ S) = Rt.filter (fun z ↦ z ∈ S) := by
      ext z; simp [Rt]
    have hcongr_0 : p₀.roots.toFinset.filter (· ∈ S) = R₀.filter (fun μ ↦ μ ∈ S) := by
      ext z; simp [R₀]
    rw [hcongr_t, hcongr_0, hRt_filter_eq, Finset.sum_biUnion hdisj_balls]
    exact Finset.sum_congr rfl fun μ hμ ↦ hrouche_ball μ (Finset.mem_filter.mp hμ).1
  · rw [Set.not_nonempty_iff_eq_empty] at hL_ne
    have hR₀_empty : R₀ = ∅ := by
      by_contra hne
      obtain ⟨μ, hμ⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hpt : μ + (ε : ℂ) ∈ L := Or.inr (Set.mem_biUnion hμ (by
        rw [mem_sphere_iff_norm]; simp [Complex.norm_real, abs_of_pos hε_pos]))
      rw [hL_ne] at hpt
      exact hpt
    have hG_empty : A.gershgorinRegion = ∅ := by
      have hdiff_empty : A.gershgorinRegion \ (⋃ μ ∈ R₀, ball μ ε) = ∅ :=
        Set.eq_empty_of_subset Set.subset_union_left hL_ne
      simpa [hR₀_empty] using hdiff_empty
    refine ⟨1, zero_lt_one, fun t ht _ ↦ ?_⟩
    have hempty_roots : ∀ u ∈ Set.Icc (0 : ℝ) 1, (gershgorinHomotopy A u).charpoly.roots = 0 := by
      intro u hu
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro z hz
      have hroot : (gershgorinHomotopy A u).charpoly.IsRoot z :=
        (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
      have hzG := gershgorinRegion_gershgorinHomotopy_subset hu
        (isRoot_charpoly_mem_gershgorinRegion hroot)
      rw [hG_empty] at hzG
      exact hzG
    rw [hempty_roots t ht, show p₀.roots = 0 from hempty_roots t₀ ht₀]

private lemma eq_on_Icc_zero_one_of_locally_constant {f : ℝ → ℕ}
    (hloc : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist t t₀ < δ →
      f t = f t₀) :
    f 1 = f 0 := by
  let g : Set.Icc (0 : ℝ) 1 → ℕ := fun x ↦ f x.val
  let W : Set (Set.Icc (0 : ℝ) 1) := {x | g x = f 0}
  have hW_open : IsOpen W := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨δ, hδ_pos, hδ⟩ := hloc x.val x.property
    exact ⟨δ, hδ_pos, fun y hy ↦ (hδ y.val y.property hy).trans hx⟩
  have hW_closed : IsClosed W := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    obtain ⟨δ, hδ_pos, hδ⟩ := hloc x.val x.property
    exact ⟨δ, hδ_pos, fun y hy hgy ↦ hx ((hδ y.val y.property hy).symm.trans hgy)⟩
  have hpre : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hW_ne : W.Nonempty := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, rfl⟩
  have hW_univ : W = Set.univ := @IsClopen.eq_univ _ _ hpre W ⟨hW_closed, hW_open⟩ hW_ne
  have h1 : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ W :=
    hW_univ ▸ Set.mem_univ _
  exact h1

/-- **Gershgorin's separated-cluster multiplicity theorem over `ℂ` (`Multiset.filter` form)**:
if `U` and `V` are disjoint closed subsets of `ℂ` covering `A.gershgorinRegion`, then the number of
roots of `A.charpoly` in `U` counted with algebraic multiplicity equals the number of diagonal
indices `i : n` with `A i i ∈ U`. -/
theorem card_roots_charpoly_filter_eq_of_isClosed_disjoint_cover
    {A : Matrix n n ℂ} {U V : Set ℂ} [DecidablePred (· ∈ U)]
    (hU : IsClosed U) (hV : IsClosed V) (hdisj : Disjoint U V)
    (hcov : A.gershgorinRegion ⊆ U ∪ V) :
    (A.charpoly.roots.filter (· ∈ U)).card =
      (Finset.univ.filter fun i : n ↦ A i i ∈ U).card := by
  classical
  let S : Set ℂ := A.gershgorinRegion ∩ U
  let T : Set ℂ := A.gershgorinRegion ∩ V
  have hS_closed : IsClosed S := A.isClosed_gershgorinRegion.inter hU
  have hT_closed : IsClosed T := A.isClosed_gershgorinRegion.inter hV
  have hST_disj : Disjoint S T :=
    hdisj.mono Set.inter_subset_right Set.inter_subset_right
  have hST_cov : A.gershgorinRegion ⊆ S ∪ T := fun z hz ↦ by
    rcases hcov hz with hzU | hzV
    · exact Or.inl ⟨hz, hzU⟩
    · exact Or.inr ⟨hz, hzV⟩
  have h10 := eq_on_Icc_zero_one_of_locally_constant
    (f := fun t ↦ ((gershgorinHomotopy A t).charpoly.roots.filter (· ∈ S)).card)
    (fun t₀ ht₀ ↦ locally_constant_homotopy_root_count A hS_closed hT_closed hST_disj hST_cov ht₀)
  rw [gershgorinHomotopy_one, gershgorinHomotopy_zero] at h10
  have h_one : (A.charpoly.roots.filter (· ∈ U)).card =
      (A.charpoly.roots.filter (· ∈ S)).card := by
    congr 1
    refine Multiset.filter_congr fun z hz ↦ ?_
    have hzG : z ∈ A.gershgorinRegion := isRoot_charpoly_mem_gershgorinRegion
      ((Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hz)
    exact ⟨fun hzU ↦ ⟨hzG, hzU⟩, fun hzS ↦ hzS.2⟩
  have h_diag_roots : (diagonal fun r ↦ A r r).charpoly.roots =
      Finset.univ.val.map fun r ↦ A r r := by
    rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
      show Multiset.map (fun i ↦ X - C (A i i)) Finset.univ.val =
          (Finset.univ.val.map fun r ↦ A r r).map (fun a ↦ X - C a) by
        rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  have h_zero : ((diagonal fun r ↦ A r r).charpoly.roots.filter (· ∈ S)).card =
      (Finset.univ.filter fun i : n ↦ A i i ∈ U).card := by
    rw [h_diag_roots, Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter fun i : n ↦ A i i ∈ S).card =
      (Finset.univ.filter fun i : n ↦ A i i ∈ U).card
    refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    exact ⟨fun hiS ↦ hiS.2, fun hiU ↦ ⟨A.diag_mem_gershgorinRegion i, hiU⟩⟩
  exact h_one.trans (h10.trans h_zero)

/-- **Gershgorin's separated-cluster multiplicity theorem over `ℂ` (`rootMultiplicity` sum form)**:
if `U` and `V` are disjoint closed subsets of `ℂ` covering `A.gershgorinRegion`, then the sum of
`A.charpoly.rootMultiplicity μ` over distinct roots `μ ∈ U` equals
`(Finset.univ.filter fun i : n ↦ A i i ∈ U).card`. -/
theorem sum_rootMultiplicity_charpoly_eq_of_isClosed_disjoint_cover
    {A : Matrix n n ℂ} {U V : Set ℂ} [DecidablePred (· ∈ U)]
    (hU : IsClosed U) (hV : IsClosed V) (hdisj : Disjoint U V)
    (hcov : A.gershgorinRegion ⊆ U ∪ V) :
    (∑ μ ∈ A.charpoly.roots.toFinset with μ ∈ U, A.charpoly.rootMultiplicity μ) =
      (Finset.univ.filter fun i : n ↦ A i i ∈ U).card := by
  rw [← card_roots_filter_eq_sum_rootMultiplicity A.charpoly U]
  exact card_roots_charpoly_filter_eq_of_isClosed_disjoint_cover hU hV hdisj hcov

/-- **Gershgorin's clopen-cluster multiplicity theorem over `ℂ` (`Multiset.filter` form)**:
if both `S` and `A.gershgorinRegion \ S` are closed in `ℂ`, then the number of roots of
`A.charpoly` in `S` counted with algebraic multiplicity equals
`(Finset.univ.filter fun i : n ↦ A i i ∈ S).card`. -/
theorem card_roots_charpoly_filter_eq_of_isClosed_sdiff_gershgorinRegion
    {A : Matrix n n ℂ} {S : Set ℂ} [DecidablePred (· ∈ S)]
    (hS : IsClosed S) (hSc : IsClosed (A.gershgorinRegion \ S)) :
    (A.charpoly.roots.filter (· ∈ S)).card =
      (Finset.univ.filter fun i : n ↦ A i i ∈ S).card :=
  card_roots_charpoly_filter_eq_of_isClosed_disjoint_cover hS hSc disjoint_sdiff_self_right
    fun z hz ↦ by by_cases hzS : z ∈ S <;> [exact Or.inl hzS; exact Or.inr ⟨hz, hzS⟩]

/-- **Gershgorin's clopen-cluster multiplicity theorem over `ℂ` (`rootMultiplicity` sum form)**:
if both `S` and `A.gershgorinRegion \ S` are closed in `ℂ`, then the sum of
`A.charpoly.rootMultiplicity μ` over distinct roots `μ ∈ S` equals
`(Finset.univ.filter fun i : n ↦ A i i ∈ S).card`. -/
theorem sum_rootMultiplicity_charpoly_eq_of_isClosed_sdiff_gershgorinRegion
    {A : Matrix n n ℂ} {S : Set ℂ} [DecidablePred (· ∈ S)]
    (hS : IsClosed S) (hSc : IsClosed (A.gershgorinRegion \ S)) :
    (∑ μ ∈ A.charpoly.roots.toFinset with μ ∈ S, A.charpoly.rootMultiplicity μ) =
      (Finset.univ.filter fun i : n ↦ A i i ∈ S).card := by
  rw [← card_roots_filter_eq_sum_rootMultiplicity A.charpoly S]
  exact card_roots_charpoly_filter_eq_of_isClosed_sdiff_gershgorinRegion hS hSc

/-- **Gershgorin's separated-cluster multiplicity theorem over `ℂ` (`finsum` / `Nat.card` form)**:
for disjoint closed subsets `U, V : Set ℂ` covering `A.gershgorinRegion`, the finitely supported sum
`∑ᶠ μ ∈ U, A.charpoly.rootMultiplicity μ` equals `Nat.card {i : n // A i i ∈ U}`. -/
theorem finsum_rootMultiplicity_charpoly_eq_of_isClosed_disjoint_cover
    {A : Matrix n n ℂ} {U V : Set ℂ}
    (hU : IsClosed U) (hV : IsClosed V) (hdisj : Disjoint U V)
    (hcov : A.gershgorinRegion ⊆ U ∪ V) :
    (∑ᶠ μ ∈ U, A.charpoly.rootMultiplicity μ) = Nat.card {i : n // A i i ∈ U} := by
  classical
  have hp_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hf := finsum_mem_eq_sum_of_subset
    (fun μ : ℂ ↦ A.charpoly.rootMultiplicity μ)
    (s := U) (t := A.charpoly.roots.toFinset.filter (· ∈ U))
    (fun μ ⟨hμU, hμs⟩ ↦ Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (by
        by_contra hnr
        exact hμs (Polynomial.rootMultiplicity_eq_zero hnr))), hμU⟩)
    (fun μ hμ ↦ (Finset.mem_filter.mp hμ).2)
  rw [hf, sum_rootMultiplicity_charpoly_eq_of_isClosed_disjoint_cover hU hV hdisj hcov,
    Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter fun i : n ↦ A i i ∈ U) (by simp)]

end ClusterMultiplicityComplex

/-! ### Connected components of `gershgorinRegion`, diameter bound, and matched eigenvalues -/

section GershgorinOverlap

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup 𝕜]

/-- Two indices `i, j : n` overlap in the Gershgorin disc graph of `A` if their row Gershgorin
discs have nonempty intersection: `(A.gershgorinDisc i ∩ A.gershgorinDisc j).Nonempty`. -/
def gershgorinOverlap (A : Matrix n n 𝕜) (i j : n) : Prop :=
  (A.gershgorinDisc i ∩ A.gershgorinDisc j).Nonempty

/-- Definitional characterization of `Matrix.gershgorinOverlap`. -/
@[simp, grind =] theorem gershgorinOverlap_iff (A : Matrix n n 𝕜) (i j : n) :
    A.gershgorinOverlap i j ↔ (A.gershgorinDisc i ∩ A.gershgorinDisc j).Nonempty :=
  Iff.rfl

/-- Symmetry of the Gershgorin disc-overlap relation `Matrix.gershgorinOverlap`. -/
theorem gershgorinOverlap_symm {A : Matrix n n 𝕜} {i j : n}
    (h : A.gershgorinOverlap i j) : A.gershgorinOverlap j i := by
  rwa [gershgorinOverlap, Set.inter_comm]

end GershgorinOverlap

section ConnectedComponentsNormedSpace

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]

/-- Over a seminormed real vector space, every row Gershgorin disc `A.gershgorinDisc i` is
connected. -/
theorem isConnected_gershgorinDisc (A : Matrix n n 𝕜) (i : n) :
    IsConnected (A.gershgorinDisc i) :=
  ⟨⟨A i i, A.self_mem_gershgorinDisc i⟩,
    A.gershgorinDisc_def i ▸ (convex_closedBall (A i i) (A.offDiagRowSum i)).isPreconnected⟩

/-- Every row Gershgorin disc `A.gershgorinDisc i` is contained in the connected component
`connectedComponentIn A.gershgorinRegion (A i i)`. -/
theorem gershgorinDisc_subset_connectedComponentIn_gershgorinRegion (A : Matrix n n 𝕜) (i : n) :
    A.gershgorinDisc i ⊆ connectedComponentIn A.gershgorinRegion (A i i) :=
  (A.isConnected_gershgorinDisc i).isPreconnected.subset_connectedComponentIn
    (A.self_mem_gershgorinDisc i) (A.gershgorinDisc_subset_gershgorinRegion i)

/-- Every connected component of `A.gershgorinRegion` at a point `z ∈ A.gershgorinRegion` coincides
with `connectedComponentIn A.gershgorinRegion (A i i)` for some `i : n`. -/
theorem exists_diag_connectedComponentIn_gershgorinRegion_eq {A : Matrix n n 𝕜} {z : 𝕜}
    (hz : z ∈ A.gershgorinRegion) :
    ∃ i : n,
      connectedComponentIn A.gershgorinRegion z =
        connectedComponentIn A.gershgorinRegion (A i i) := by
  obtain ⟨i, hi⟩ := mem_gershgorinRegion_iff.mp hz
  exact ⟨i, (connectedComponentIn_eq
    (A.gershgorinDisc_subset_connectedComponentIn_gershgorinRegion i hi)).symm⟩

private lemma gershgorinDisc_subset_connectedComponentIn_of_reflTransGen {A : Matrix n n 𝕜}
    {i j : n} (h : Relation.ReflTransGen (gershgorinOverlap A) i j) :
    A.gershgorinDisc j ⊆ connectedComponentIn A.gershgorinRegion (A i i) := by
  induction h with
  | refl => exact A.gershgorinDisc_subset_connectedComponentIn_gershgorinRegion i
  | @tail b c _ hbc ih =>
    obtain ⟨w, hwb, hwc⟩ := hbc
    have hwC : w ∈ connectedComponentIn A.gershgorinRegion (A i i) := ih hwb
    rw [connectedComponentIn_eq hwC]
    exact (A.isConnected_gershgorinDisc c).isPreconnected.subset_connectedComponentIn
      hwc (A.gershgorinDisc_subset_gershgorinRegion c)

private lemma connectedComponentIn_diag_eq_biUnion_reach (A : Matrix n n 𝕜) (i : n) :
    connectedComponentIn A.gershgorinRegion (A i i) =
      ⋃ j ∈ {j : n | Relation.ReflTransGen (gershgorinOverlap A) i j}, A.gershgorinDisc j ∧
    A.gershgorinRegion \ connectedComponentIn A.gershgorinRegion (A i i) =
      ⋃ j ∈ {j : n | ¬ Relation.ReflTransGen (gershgorinOverlap A) i j}, A.gershgorinDisc j ∧
    ∀ j : n, A j j ∈ connectedComponentIn A.gershgorinRegion (A i i) ↔
      Relation.ReflTransGen (gershgorinOverlap A) i j := by
  let reach : Set n := {j : n | Relation.ReflTransGen (gershgorinOverlap A) i j}
  let U₁ : Set 𝕜 := ⋃ j ∈ reach, A.gershgorinDisc j
  let U₂ : Set 𝕜 := ⋃ j ∈ reachᶜ, A.gershgorinDisc j
  have hU₁_closed : IsClosed U₁ :=
    (Set.toFinite reach).isClosed_biUnion fun j _ ↦ A.isClosed_gershgorinDisc j
  have hU₂_closed : IsClosed U₂ :=
    (Set.toFinite reachᶜ).isClosed_biUnion fun j _ ↦ A.isClosed_gershgorinDisc j
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨b, hb, hzb⟩ := Set.mem_iUnion₂.mp hz₁
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hz₂
    exact hc (hb.tail ⟨z, hzb, hzc⟩)
  have hcov : U₁ ∪ U₂ = A.gershgorinRegion := by
    ext z
    simp only [Set.mem_union, Set.mem_iUnion₂, mem_gershgorinRegion_iff, U₁, U₂]
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · rintro (⟨j, -, hj⟩ | ⟨j, -, hj⟩) <;> exact ⟨j, hj⟩
    · by_cases hjr : j ∈ reach
      · exact Or.inl ⟨j, hjr, hj⟩
      · exact Or.inr ⟨j, hjr, hj⟩
  have hU₁_sub : U₁ ⊆ connectedComponentIn A.gershgorinRegion (A i i) :=
    Set.iUnion₂_subset fun j hj ↦ gershgorinDisc_subset_connectedComponentIn_of_reflTransGen hj
  have hiU₁ : A i i ∈ U₁ :=
    Set.mem_biUnion (show i ∈ reach from Relation.ReflTransGen.refl) (A.self_mem_gershgorinDisc i)
  have hC_sub_U₁ : connectedComponentIn A.gershgorinRegion (A i i) ⊆ U₁ := by
    intro z hz
    have hzG : z ∈ A.gershgorinRegion := connectedComponentIn_subset _ _ hz
    rcases hcov ▸ hzG with hz₁ | hz₂
    · exact hz₁
    · exfalso
      have hpre := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn U₁ U₂
        hU₁_closed hU₂_closed (hcov ▸ connectedComponentIn_subset _ _)
        ⟨A i i, mem_connectedComponentIn (A.diag_mem_gershgorinRegion i), hiU₁⟩
        ⟨z, hz, hz₂⟩
      obtain ⟨w, -, hw₁, hw₂⟩ := hpre
      exact Set.disjoint_left.mp hdisj hw₁ hw₂
  have hC_eq : connectedComponentIn A.gershgorinRegion (A i i) = U₁ :=
    Set.Subset.antisymm hC_sub_U₁ hU₁_sub
  have hsdiff_eq : A.gershgorinRegion \ connectedComponentIn A.gershgorinRegion (A i i) = U₂ := by
    rw [hC_eq, ← hcov]
    ext z
    simp only [Set.mem_sdiff, Set.mem_union]
    exact ⟨fun ⟨h12, hn1⟩ ↦ h12.resolve_left hn1,
      fun h2 ↦ ⟨Or.inr h2, fun h1 ↦ Set.disjoint_left.mp hdisj h1 h2⟩⟩
  have hiff : ∀ j : n, A j j ∈ connectedComponentIn A.gershgorinRegion (A i i) ↔ j ∈ reach := by
    intro j
    rw [hC_eq]
    refine ⟨fun hj ↦ ?_, fun hj ↦ Set.mem_biUnion hj (A.self_mem_gershgorinDisc j)⟩
    by_contra hjr
    exact Set.disjoint_left.mp hdisj hj (Set.mem_biUnion hjr (A.self_mem_gershgorinDisc j))
  exact ⟨hC_eq, hsdiff_eq, hiff⟩

/-- A diagonal center `A j j` belongs to `connectedComponentIn A.gershgorinRegion (A i i)` iff
`j` is reachable from `i` in the reflexive-transitive closure `Relation.ReflTransGen` of
`Matrix.gershgorinOverlap A`. -/
theorem diag_mem_connectedComponentIn_iff_reflTransGen (A : Matrix n n 𝕜) (i j : n) :
    A j j ∈ connectedComponentIn A.gershgorinRegion (A i i) ↔
      Relation.ReflTransGen (gershgorinOverlap A) i j :=
  (connectedComponentIn_diag_eq_biUnion_reach A i).2.2 j

/-- Every connected component `connectedComponentIn A.gershgorinRegion z` equals the union of the
row Gershgorin discs `A.gershgorinDisc j` whose centers `A j j` lie in that component. -/
theorem connectedComponentIn_gershgorinRegion_eq_biUnion (A : Matrix n n 𝕜) (z : 𝕜) :
    connectedComponentIn A.gershgorinRegion z =
      ⋃ j ∈ {j : n | A j j ∈ connectedComponentIn A.gershgorinRegion z}, A.gershgorinDisc j := by
  by_cases hz : z ∈ A.gershgorinRegion
  · obtain ⟨i, hi_eq⟩ := exists_diag_connectedComponentIn_gershgorinRegion_eq hz
    obtain ⟨hC, -, hiff⟩ := connectedComponentIn_diag_eq_biUnion_reach A i
    conv_lhs => rw [hi_eq, hC]
    simp only [hi_eq]
    ext w
    simp only [Set.mem_iUnion₂]
    exact exists_congr fun j ↦
      ⟨fun ⟨hj, hw⟩ ↦ ⟨(hiff j).mpr hj, hw⟩, fun ⟨hj, hw⟩ ↦ ⟨(hiff j).mp hj, hw⟩⟩
  · simp [connectedComponentIn_eq_empty hz]

/-- The complement `A.gershgorinRegion \ connectedComponentIn A.gershgorinRegion z` equals the union
of the row Gershgorin discs `A.gershgorinDisc j` whose centers `A j j` lie outside that
component. -/
theorem sdiff_connectedComponentIn_gershgorinRegion_eq_biUnion (A : Matrix n n 𝕜) (z : 𝕜) :
    A.gershgorinRegion \ connectedComponentIn A.gershgorinRegion z =
      ⋃ j ∈ {j : n | A j j ∉ connectedComponentIn A.gershgorinRegion z}, A.gershgorinDisc j := by
  by_cases hz : z ∈ A.gershgorinRegion
  · obtain ⟨i, hi_eq⟩ := exists_diag_connectedComponentIn_gershgorinRegion_eq hz
    obtain ⟨-, hsdiff, hiff⟩ := connectedComponentIn_diag_eq_biUnion_reach A i
    rw [hi_eq, hsdiff]
    ext w
    simp only [Set.mem_iUnion₂]
    exact exists_congr fun j ↦
      ⟨fun ⟨hj, hw⟩ ↦ ⟨hj ∘ (hiff j).mp, hw⟩, fun ⟨hj, hw⟩ ↦ ⟨hj ∘ (hiff j).mpr, hw⟩⟩
  · rw [connectedComponentIn_eq_empty hz, Set.sdiff_empty, gershgorinRegion_def]
    ext w; simp

/-- Every connected component `connectedComponentIn A.gershgorinRegion z` is closed in `𝕜`. -/
theorem isClosed_connectedComponentIn_gershgorinRegion (A : Matrix n n 𝕜) (z : 𝕜) :
    IsClosed (connectedComponentIn A.gershgorinRegion z) := by
  rw [A.connectedComponentIn_gershgorinRegion_eq_biUnion z]
  exact (Set.toFinite _).isClosed_biUnion fun j _ ↦ A.isClosed_gershgorinDisc j

/-- The complement `A.gershgorinRegion \ connectedComponentIn A.gershgorinRegion z` of any connected
component in `A.gershgorinRegion` is closed in `𝕜` (so every connected component is clopen in the
subtype topology on `A.gershgorinRegion`). -/
theorem isClosed_sdiff_connectedComponentIn_gershgorinRegion (A : Matrix n n 𝕜) (z : 𝕜) :
    IsClosed (A.gershgorinRegion \ connectedComponentIn A.gershgorinRegion z) := by
  rw [A.sdiff_connectedComponentIn_gershgorinRegion_eq_biUnion z]
  exact (Set.toFinite _).isClosed_biUnion fun j _ ↦ A.isClosed_gershgorinDisc j

/-- Over a proper seminormed real vector space, every connected component
`connectedComponentIn A.gershgorinRegion z` is compact. -/
theorem isCompact_connectedComponentIn_gershgorinRegion [ProperSpace 𝕜] (A : Matrix n n 𝕜) (z : 𝕜) :
    IsCompact (connectedComponentIn A.gershgorinRegion z) :=
  A.isCompact_gershgorinRegion.of_isClosed_subset
    (A.isClosed_connectedComponentIn_gershgorinRegion z)
    (connectedComponentIn_subset _ _)

/-- The Gershgorin region `A.gershgorinRegion` has finitely many connected components. -/
theorem finite_image_connectedComponentIn_gershgorinRegion (A : Matrix n n 𝕜) :
    (connectedComponentIn A.gershgorinRegion '' A.gershgorinRegion).Finite := by
  refine (Set.finite_range fun i : n ↦ connectedComponentIn A.gershgorinRegion (A i i)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨i, hi⟩ := exists_diag_connectedComponentIn_gershgorinRegion_eq hz
  exact ⟨i, hi.symm⟩

/-- The Gershgorin region `A.gershgorinRegion` has at most `Fintype.card n` connected components. -/
theorem ncard_image_connectedComponentIn_gershgorinRegion_le (A : Matrix n n 𝕜) :
    (connectedComponentIn A.gershgorinRegion '' A.gershgorinRegion).ncard ≤ Fintype.card n := by
  have hsub : connectedComponentIn A.gershgorinRegion '' A.gershgorinRegion ⊆
      Set.range fun i : n ↦ connectedComponentIn A.gershgorinRegion (A i i) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := exists_diag_connectedComponentIn_gershgorinRegion_eq hz
    exact ⟨i, hi.symm⟩
  calc
    (connectedComponentIn A.gershgorinRegion '' A.gershgorinRegion).ncard
      ≤ (Set.range fun i : n ↦ connectedComponentIn A.gershgorinRegion (A i i)).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_range _)
    _ = ((fun i : n ↦ connectedComponentIn A.gershgorinRegion (A i i)) '' Set.univ).ncard := by
        rw [Set.image_univ]
    _ ≤ (Set.univ : Set n).ncard := Set.ncard_image_le (Set.toFinite Set.univ)
    _ = Fintype.card n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

omit [NormedSpace ℝ 𝕜] in
private lemma norm_sub_le_two_mul_offDiagRowSum_of_mem_disc {A : Matrix n n 𝕜} {j : n} {z w : 𝕜}
    (hz : z ∈ A.gershgorinDisc j) (hw : w ∈ A.gershgorinDisc j) :
    ‖z - w‖ ≤ 2 * A.offDiagRowSum j := by
  rw [mem_gershgorinDisc_iff] at hz hw
  have htri : ‖z - w‖ ≤ ‖z - A j j‖ + ‖w - A j j‖ := by
    simpa only [norm_sub_rev (A j j) w] using norm_sub_le_norm_sub_add_norm_sub z (A j j) w
  linarith

omit [NormedSpace ℝ 𝕜] in
private lemma norm_sub_le_two_mul_sum_of_reflTransGen_on_finset (A : Matrix n n 𝕜) :
    ∀ (k : ℕ) (S : Finset n), S.card = k → ∀ {a b : n}, a ∈ S → b ∈ S →
      Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ gershgorinOverlap A x y) a b →
      ∀ {z w : 𝕜}, z ∈ A.gershgorinDisc a → w ∈ A.gershgorinDisc b →
        ‖z - w‖ ≤ 2 * ∑ j ∈ S, A.offDiagRowSum j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hScard a b haS hbS hpath z w hza hwb
    by_cases hab : a = b
    · subst hab
      have hsingle : A.offDiagRowSum a ≤ ∑ j ∈ S, A.offDiagRowSum j :=
        Finset.single_le_sum (fun j _ ↦ A.offDiagRowSum_nonneg j) haS
      linarith [norm_sub_le_two_mul_offDiagRowSum_of_mem_disc hza hwb]
    · let S' : Finset n := S.erase b
      let R' : n → n → Prop := fun x y ↦ x ∈ S' ∧ y ∈ S' ∧ gershgorinOverlap A x y
      have hfirst : ∀ {y : n},
          Relation.ReflTransGen (fun x u ↦ x ∈ S ∧ u ∈ S ∧ gershgorinOverlap A x u) a y →
          (y ∈ S' ∧ Relation.ReflTransGen R' a y) ∨
            ∃ c ∈ S', Relation.ReflTransGen R' a c ∧ gershgorinOverlap A c b := by
        intro y hy
        induction hy with
        | refl =>
          exact Or.inl ⟨Finset.mem_erase.mpr ⟨hab, haS⟩, Relation.ReflTransGen.refl⟩
        | @tail c d _ hcd ih_step =>
          rcases ih_step with ⟨hcS', hpath'⟩ | hdone
          · by_cases hdb : d = b
            · subst hdb
              exact Or.inr ⟨c, hcS', hpath', hcd.2.2⟩
            · have hdS' : d ∈ S' := Finset.mem_erase.mpr ⟨hdb, hcd.2.1⟩
              exact Or.inl ⟨hdS', hpath'.tail ⟨hcS', hdS', hcd.2.2⟩⟩
          · exact Or.inr hdone
      rcases hfirst hpath with ⟨hbS', -⟩ | ⟨c, hcS', hpath', u, huc, hub⟩
      · exact (Finset.notMem_erase b S hbS').elim
      · have hcard' : S'.card < k := by
          rw [← hScard]; exact Finset.card_erase_lt_of_mem hbS
        have hzu : ‖z - u‖ ≤ 2 * ∑ j ∈ S', A.offDiagRowSum j :=
          ih S'.card hcard' S' rfl (Finset.mem_erase.mpr ⟨hab, haS⟩) hcS' hpath' hza huc
        have huw : ‖u - w‖ ≤ 2 * A.offDiagRowSum b :=
          norm_sub_le_two_mul_offDiagRowSum_of_mem_disc hub hwb
        have hsum : (∑ j ∈ S', A.offDiagRowSum j) + A.offDiagRowSum b =
            ∑ j ∈ S, A.offDiagRowSum j := by
          rw [add_comm]; exact Finset.add_sum_erase S (fun j ↦ A.offDiagRowSum j) hbS
        have htri : ‖z - w‖ ≤ ‖z - u‖ + ‖u - w‖ := norm_sub_le_norm_sub_add_norm_sub z u w
        linarith

/-- **Gershgorin component diameter bound**: for any points `z, w` belonging to the same connected
component `C := connectedComponentIn A.gershgorinRegion c` of `A.gershgorinRegion`,
`‖z - w‖ ≤ 2 * ∑ j ∈ {j | A j j ∈ C}, A.offDiagRowSum j`. -/
theorem norm_sub_le_two_mul_sum_offDiagRowSum_of_mem_connectedComponentIn
    (A : Matrix n n 𝕜) (c : 𝕜) {z w : 𝕜}
    [DecidablePred (· ∈ connectedComponentIn A.gershgorinRegion c)]
    (hz : z ∈ connectedComponentIn A.gershgorinRegion c)
    (hw : w ∈ connectedComponentIn A.gershgorinRegion c) :
    ‖z - w‖ ≤
      2 * ∑ j ∈ Finset.univ.filter (fun j : n ↦ A j j ∈ connectedComponentIn A.gershgorinRegion c),
        A.offDiagRowSum j := by
  have hc : c ∈ A.gershgorinRegion := by
    by_contra hnc
    rw [connectedComponentIn_eq_empty hnc] at hz
    exact hz
  obtain ⟨i, hi_eq⟩ := exists_diag_connectedComponentIn_gershgorinRegion_eq hc
  obtain ⟨hC_reach, -, hiff⟩ := connectedComponentIn_diag_eq_biUnion_reach A i
  let S : Finset n :=
    Finset.univ.filter (fun j : n ↦ A j j ∈ connectedComponentIn A.gershgorinRegion c)
  have hmemS : ∀ j : n, j ∈ S ↔ Relation.ReflTransGen (gershgorinOverlap A) i j := fun j ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hi_eq, hiff]
  have hz' : z ∈ ⋃ j ∈ {j : n | Relation.ReflTransGen (gershgorinOverlap A) i j},
      A.gershgorinDisc j := by rwa [← hC_reach, ← hi_eq]
  have hw' : w ∈ ⋃ j ∈ {j : n | Relation.ReflTransGen (gershgorinOverlap A) i j},
      A.gershgorinDisc j := by rwa [← hC_reach, ← hi_eq]
  obtain ⟨a, ha_reach, hza⟩ := Set.mem_iUnion₂.mp hz'
  obtain ⟨b, hb_reach, hwb⟩ := Set.mem_iUnion₂.mp hw'
  have hrev : ∀ {u v : n}, Relation.ReflTransGen (gershgorinOverlap A) u v →
      Relation.ReflTransGen (gershgorinOverlap A) v u := by
    intro u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact (Relation.ReflTransGen.single (gershgorinOverlap_symm hxy)).trans ih
  have hab : Relation.ReflTransGen (gershgorinOverlap A) a b := (hrev ha_reach).trans hb_reach
  have hpathS : Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ gershgorinOverlap A x y) a b := by
    have hsub : ∀ {y : n}, Relation.ReflTransGen (gershgorinOverlap A) a y →
        y ∈ S ∧ Relation.ReflTransGen
          (fun x u ↦ x ∈ S ∧ u ∈ S ∧ gershgorinOverlap A x u) a y := by
      intro y hy
      induction hy with
      | refl => exact ⟨(hmemS a).mpr ha_reach, Relation.ReflTransGen.refl⟩
      | @tail u v _ huv ih =>
        have hv_reach : Relation.ReflTransGen (gershgorinOverlap A) i v :=
          ((hmemS u).mp ih.1).tail huv
        have hvS : v ∈ S := (hmemS v).mpr hv_reach
        exact ⟨hvS, ih.2.tail ⟨ih.1, hvS, huv⟩⟩
    exact (hsub hab).2
  exact norm_sub_le_two_mul_sum_of_reflTransGen_on_finset A S.card S rfl
    ((hmemS a).mpr ha_reach) ((hmemS b).mpr hb_reach) hpathS hza hwb

/-- **Global Gershgorin component diameter bound**: any two points `z, w` in the same connected
component of `A.gershgorinRegion` satisfy `‖z - w‖ ≤ 2 * ∑ j : n, A.offDiagRowSum j`. -/
theorem norm_sub_le_two_mul_sum_offDiagRowSum_univ_of_mem_connectedComponentIn
    {A : Matrix n n 𝕜} {c z w : 𝕜}
    (hz : z ∈ connectedComponentIn A.gershgorinRegion c)
    (hw : w ∈ connectedComponentIn A.gershgorinRegion c) :
    ‖z - w‖ ≤ 2 * ∑ j : n, A.offDiagRowSum j := by
  classical
  have hle := norm_sub_le_two_mul_sum_offDiagRowSum_of_mem_connectedComponentIn A c hz hw
  have hsub : (∑ j ∈ Finset.univ.filter
        (fun j : n ↦ A j j ∈ connectedComponentIn A.gershgorinRegion c), A.offDiagRowSum j) ≤
      ∑ j : n, A.offDiagRowSum j :=
    Finset.sum_le_univ_sum_of_nonneg fun j ↦ A.offDiagRowSum_nonneg j
  linarith

end ConnectedComponentsNormedSpace

section ConnectedComponentsComplex

open Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Gershgorin's connected-component multiplicity theorem over `ℂ` (`Multiset.filter` form)**:
for any `z : ℂ`, the number of roots of `A.charpoly` in
`connectedComponentIn A.gershgorinRegion z` counted with algebraic multiplicity equals the number of
diagonal indices `j : n` with `A j j ∈ connectedComponentIn A.gershgorinRegion z`. -/
theorem card_roots_charpoly_mem_connectedComponentIn_gershgorinRegion
    (A : Matrix n n ℂ) (z : ℂ)
    [DecidablePred (· ∈ connectedComponentIn A.gershgorinRegion z)] :
    (A.charpoly.roots.filter (· ∈ connectedComponentIn A.gershgorinRegion z)).card =
      (Finset.univ.filter fun j : n ↦ A j j ∈ connectedComponentIn A.gershgorinRegion z).card :=
  card_roots_charpoly_filter_eq_of_isClosed_sdiff_gershgorinRegion
    (A.isClosed_connectedComponentIn_gershgorinRegion z)
    (A.isClosed_sdiff_connectedComponentIn_gershgorinRegion z)

/-- **Gershgorin's connected-component multiplicity theorem over `ℂ` (`rootMultiplicity` sum
form)**: for any `z : ℂ`, the sum of `A.charpoly.rootMultiplicity μ` over distinct roots
`μ ∈ connectedComponentIn A.gershgorinRegion z` equals
`(Finset.univ.filter fun j : n ↦ A j j ∈ connectedComponentIn A.gershgorinRegion z).card`. -/
theorem sum_rootMultiplicity_mem_connectedComponentIn_gershgorinRegion
    (A : Matrix n n ℂ) (z : ℂ)
    [DecidablePred (· ∈ connectedComponentIn A.gershgorinRegion z)] :
    (∑ μ ∈ A.charpoly.roots.toFinset with μ ∈ connectedComponentIn A.gershgorinRegion z,
        A.charpoly.rootMultiplicity μ) =
      (Finset.univ.filter fun j : n ↦ A j j ∈ connectedComponentIn A.gershgorinRegion z).card :=
  sum_rootMultiplicity_charpoly_eq_of_isClosed_sdiff_gershgorinRegion
    (A.isClosed_connectedComponentIn_gershgorinRegion z)
    (A.isClosed_sdiff_connectedComponentIn_gershgorinRegion z)

/-- Every connected component of `A.gershgorinRegion` (`A : Matrix n n ℂ`) at any point
`z ∈ A.gershgorinRegion` contains at least one root of `A.charpoly`. -/
theorem exists_isRoot_charpoly_mem_connectedComponentIn_gershgorinRegion
    {A : Matrix n n ℂ} {z : ℂ} (hz : z ∈ A.gershgorinRegion) :
    ∃ μ ∈ connectedComponentIn A.gershgorinRegion z, A.charpoly.IsRoot μ := by
  classical
  obtain ⟨i, hi_eq⟩ := exists_diag_connectedComponentIn_gershgorinRegion_eq hz
  have hi_mem : A i i ∈ connectedComponentIn A.gershgorinRegion z := by
    rw [hi_eq]; exact mem_connectedComponentIn (A.diag_mem_gershgorinRegion i)
  have hpos : 0 < (Finset.univ.filter
      fun j : n ↦ A j j ∈ connectedComponentIn A.gershgorinRegion z).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_mem⟩⟩
  rw [← A.card_roots_charpoly_mem_connectedComponentIn_gershgorinRegion z,
    Multiset.card_pos_iff_exists_mem] at hpos
  obtain ⟨μ, hμ⟩ := hpos
  obtain ⟨hμ_roots, hμ_comp⟩ := Multiset.mem_filter.mp hμ
  exact ⟨μ, hμ_comp, (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hμ_roots⟩

/-- Every connected component of `A.gershgorinRegion` (`A : Matrix n n ℂ`) at any point
`z ∈ A.gershgorinRegion` contains at least one eigenvalue of `Matrix.toLin' A`. -/
theorem exists_eigenvalue_mem_connectedComponentIn_gershgorinRegion
    {A : Matrix n n ℂ} {z : ℂ} (hz : z ∈ A.gershgorinRegion) :
    ∃ μ ∈ connectedComponentIn A.gershgorinRegion z,
      Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  obtain ⟨μ, hμC, hroot⟩ := exists_isRoot_charpoly_mem_connectedComponentIn_gershgorinRegion hz
  refine ⟨μ, hμC, ?_⟩
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.toLin'_apply', Matrix.spectrum_mulVecLin,
    Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact hroot

private lemma exists_map_finset_eq_multiset {α : Type*} (B : Finset α)
    (N : Multiset ℂ) (hcard : N.card = B.card) :
    ∃ f : α → ℂ, B.val.map f = N ∧ ∀ a ∈ B, f a ∈ N := by
  classical
  induction B using Finset.induction generalizing N with
  | empty =>
    rw [Finset.card_empty, Multiset.card_eq_zero] at hcard
    subst hcard
    exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | insert a₀ B' ha₀ ih =>
    rw [Finset.card_insert_of_notMem ha₀] at hcard
    obtain ⟨z₀, hz₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < N.card)
    have hcons : z₀ ::ₘ N.erase z₀ = N := Multiset.cons_erase hz₀
    have hcard' : (N.erase z₀).card = B'.card := by
      have hc := congrArg Multiset.card hcons
      rw [Multiset.card_cons] at hc
      omega
    obtain ⟨f', hf'_map, hf'_mem⟩ := ih (N.erase z₀) hcard'
    refine ⟨fun a ↦ if a = a₀ then z₀ else f' a, ?_, ?_⟩
    · rw [Finset.insert_val_of_notMem ha₀, Multiset.map_cons]
      have hhead : (if a₀ = a₀ then z₀ else f' a₀) = z₀ := by simp
      have hmap_eq : B'.val.map (fun a ↦ if a = a₀ then z₀ else f' a) = B'.val.map f' :=
        Multiset.map_congr rfl fun a ha ↦
          ite_eq_right_iff.mpr fun (h : a = a₀) ↦ (ha₀ (h ▸ ha)).elim
      rw [hhead, hmap_eq, hf'_map, hcons]
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haB'
      · simp [hz₀]
      · dsimp only
        rw [ite_eq_right_iff.mpr fun (h : a = a₀) ↦ (ha₀ (h ▸ haB')).elim]
        exact Multiset.mem_of_mem_erase (hf'_mem a haB')

/-- **Matched Gershgorin eigenvalue enumeration**: for any `A : Matrix n n ℂ`, there exists an
indexing `eig : n → ℂ` of the roots of `A.charpoly` counted with algebraic multiplicity such that
`eig i ∈ connectedComponentIn A.gershgorinRegion (A i i)` for every `i : n`. -/
theorem exists_map_univ_eq_roots_charpoly_and_mem_connectedComponentIn (A : Matrix n n ℂ) :
    ∃ eig : n → ℂ,
      Multiset.map eig Finset.univ.val = A.charpoly.roots ∧
      ∀ i : n, eig i ∈ connectedComponentIn A.gershgorinRegion (A i i) := by
  classical
  let comp : n → Set ℂ := fun i ↦ connectedComponentIn A.gershgorinRegion (A i i)
  let B : Set ℂ → Finset n := fun C ↦ Finset.univ.filter fun i : n ↦ comp i = C
  let M : Set ℂ → Multiset ℂ := fun C ↦ A.charpoly.roots.filter (· ∈ C)
  let 𝒞 : Finset (Set ℂ) := Finset.univ.image comp
  have hcomp_iff : ∀ C ∈ 𝒞, ∀ j : n, comp j = C ↔ A j j ∈ C := by
    intro C hC j
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨fun h ↦ h ▸ mem_connectedComponentIn (A.diag_mem_gershgorinRegion j),
      fun hj ↦ (connectedComponentIn_eq hj).symm⟩
  have hcard_eq : ∀ C ∈ 𝒞, (M C).card = (B C).card := by
    intro C hC
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hC
    rw [show M (comp i₀) =
        A.charpoly.roots.filter (· ∈ connectedComponentIn A.gershgorinRegion (A i₀ i₀)) from rfl,
      A.card_roots_charpoly_mem_connectedComponentIn_gershgorinRegion (A i₀ i₀)]
    exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ (hcomp_iff (comp i₀) hC j).symm)
  have hglue : ∀ 𝒟 : Finset (Set ℂ), 𝒟 ⊆ 𝒞 →
      ∃ eig : n → ℂ,
        (𝒟.biUnion B).val.map eig = (∑ C ∈ 𝒟, M C) ∧
        ∀ C ∈ 𝒟, ∀ i ∈ B C, eig i ∈ C := by
    intro 𝒟 h𝒟
    induction 𝒟 using Finset.induction with
    | empty => exact ⟨fun _ ↦ 0, by simp, by simp⟩
    | insert C₀ 𝒟' hC₀ ih =>
      have hC₀_mem : C₀ ∈ 𝒞 := h𝒟 (Finset.mem_insert_self C₀ 𝒟')
      obtain ⟨eig', heig'_map, heig'_mem⟩ :=
        ih (fun C hC ↦ h𝒟 (Finset.mem_insert_of_mem hC))
      obtain ⟨f₀, hf₀_map, hf₀_mem⟩ :=
        exists_map_finset_eq_multiset (B C₀) (M C₀) (hcard_eq C₀ hC₀_mem)
      have hdisj_B : Disjoint (B C₀) (𝒟'.biUnion B) := by
        rw [Finset.disjoint_left]
        intro i hi₀ hi'
        obtain ⟨C, hC, hiC⟩ := Finset.mem_biUnion.mp hi'
        have heq : C₀ = C := (Finset.mem_filter.mp hi₀).2.symm.trans (Finset.mem_filter.mp hiC).2
        exact hC₀ (heq ▸ hC)
      have hval_union : (B C₀ ∪ 𝒟'.biUnion B).val = (B C₀).val + (𝒟'.biUnion B).val := by
        ext i
        rw [Multiset.count_add]
        by_cases hi₀ : i ∈ B C₀
        · have hi' : i ∉ 𝒟'.biUnion B := Finset.disjoint_left.mp hdisj_B hi₀
          have hiu : i ∈ B C₀ ∪ 𝒟'.biUnion B := Finset.mem_union_left _ hi₀
          rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hiu,
            Multiset.count_eq_one_of_mem (Finset.nodup _) hi₀,
            Multiset.count_eq_zero.mpr hi']
        · by_cases hi' : i ∈ 𝒟'.biUnion B
          · have hiu : i ∈ B C₀ ∪ 𝒟'.biUnion B := Finset.mem_union_right _ hi'
            rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hiu,
              Multiset.count_eq_zero.mpr hi₀,
              Multiset.count_eq_one_of_mem (Finset.nodup _) hi']
          · have hiu : i ∉ B C₀ ∪ 𝒟'.biUnion B := by simp [hi₀, hi']
            rw [Multiset.count_eq_zero.mpr hiu, Multiset.count_eq_zero.mpr hi₀,
              Multiset.count_eq_zero.mpr hi']
      let eig : n → ℂ := fun i ↦ if i ∈ B C₀ then f₀ i else eig' i
      refine ⟨eig, ?_, ?_⟩
      · rw [Finset.biUnion_insert, hval_union, Multiset.map_add, Finset.sum_insert hC₀]
        have hmap₀ : (B C₀).val.map eig = M C₀ :=
          (Multiset.map_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ (h hi).elim).trans hf₀_map
        have hmap' : (𝒟'.biUnion B).val.map eig = ∑ C ∈ 𝒟', M C :=
          (Multiset.map_congr rfl fun i hi ↦
            ite_eq_right_iff.mpr fun h ↦
              (Finset.disjoint_right.mp hdisj_B hi h).elim).trans heig'_map
        rw [hmap₀, hmap']
      · intro C hC i hiB
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · dsimp only [eig]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hiB).elim]
          exact (Multiset.mem_filter.mp (hf₀_mem i hiB)).2
        · have hi_union : i ∈ 𝒟'.biUnion B := Finset.mem_biUnion.mpr ⟨C, hC', hiB⟩
          dsimp only [eig]
          rw [ite_eq_right_iff.mpr fun h ↦ (Finset.disjoint_right.mp hdisj_B hi_union h).elim]
          exact heig'_mem C hC' i hiB
  obtain ⟨eig, heig_map, heig_mem⟩ := hglue 𝒞 Finset.Subset.rfl
  have hbiUnion_univ : 𝒞.biUnion B = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨comp i, Finset.mem_image_of_mem comp (Finset.mem_univ i),
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hsum_roots : (∑ C ∈ 𝒞, M C) = A.charpoly.roots := by
    ext z
    rw [Multiset.count_sum']
    by_cases hz : z ∈ A.charpoly.roots
    · have hroot : A.charpoly.IsRoot z :=
        (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hz
      obtain ⟨i₀, hi₀⟩ := exists_diag_connectedComponentIn_gershgorinRegion_eq
        (isRoot_charpoly_mem_gershgorinRegion hroot)
      have hC₀_mem : comp i₀ ∈ 𝒞 := Finset.mem_image_of_mem comp (Finset.mem_univ i₀)
      have hz_mem_C₀ : z ∈ comp i₀ := by
        dsimp only [comp]
        rw [← hi₀]
        exact mem_connectedComponentIn (isRoot_charpoly_mem_gershgorinRegion hroot)
      rw [Finset.sum_eq_single (comp i₀)]
      · exact Multiset.count_filter_of_pos hz_mem_C₀
      · intro C hC hne
        refine Multiset.count_filter_of_neg fun hzC ↦ hne ?_
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hC
        exact (connectedComponentIn_eq hzC).trans hi₀
      · exact fun h ↦ (h hC₀_mem).elim
    · rw [Multiset.count_eq_zero.mpr hz, Finset.sum_eq_zero]
      intro C _
      exact Multiset.count_eq_zero.mpr fun h ↦ hz (Multiset.mem_of_mem_filter h)
  rw [hbiUnion_univ, hsum_roots] at heig_map
  refine ⟨eig, heig_map, fun i ↦ ?_⟩
  exact heig_mem (comp i) (Finset.mem_image_of_mem comp (Finset.mem_univ i)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

/-- **Matched Gershgorin eigenvalue distance bound**: for any `A : Matrix n n ℂ`, there exists an
indexing `eig : n → ℂ` of `A.charpoly.roots` counted with algebraic multiplicity such that
`‖A i i - eig i‖ ≤ 2 * ∑ j : n, A.offDiagRowSum j` for every `i : n`. -/
theorem exists_map_univ_eq_roots_charpoly_and_norm_diag_sub_le (A : Matrix n n ℂ) :
    ∃ eig : n → ℂ,
      Multiset.map eig Finset.univ.val = A.charpoly.roots ∧
      ∀ i : n, ‖A i i - eig i‖ ≤ 2 * ∑ j : n, A.offDiagRowSum j := by
  obtain ⟨eig, hroots, hmem⟩ := exists_map_univ_eq_roots_charpoly_and_mem_connectedComponentIn A
  exact ⟨eig, hroots, fun i ↦
    norm_sub_le_two_mul_sum_offDiagRowSum_univ_of_mem_connectedComponentIn
      (mem_connectedComponentIn (A.diag_mem_gershgorinRegion i)) (hmem i)⟩

end ConnectedComponentsComplex

/-! ### Concrete cluster-multiplicity and diameter-sharpness witnesses -/

section Witnesses

private lemma offDiagRowSum_fin2_zero {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    (M : Matrix (Fin 2) (Fin 2) 𝕜) : M.offDiagRowSum 0 = ‖M 0 1‖ := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 2 ↦ ‖M 0 j‖) (Finset.mem_univ 0)
  rw [Fin.sum_univ_two, ← offDiagRowSum_def] at h; linarith

private lemma offDiagRowSum_fin2_one {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    (M : Matrix (Fin 2) (Fin 2) 𝕜) : M.offDiagRowSum 1 = ‖M 1 0‖ := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 2 ↦ ‖M 1 j‖) (Finset.mem_univ 1)
  rw [Fin.sum_univ_two, ← offDiagRowSum_def] at h; linarith

private lemma offDiagRowSum_fin3 {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    (M : Matrix (Fin 3) (Fin 3) 𝕜) (i : Fin 3) :
    M.offDiagRowSum i = (∑ j : Fin 3, ‖M i j‖) - ‖M i i‖ := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 3 ↦ ‖M i j‖) (Finset.mem_univ i)
  rw [← offDiagRowSum_def] at h; linarith

/-- **Concrete `3 × 3` cluster-multiplicity witness**: the block matrix
`[[0, 1, 0], [1, 1, 0], [0, 0, 5]]` over `ℂ` has two overlapping Gershgorin discs
`Metric.closedBall 0 1` and `Metric.closedBall 1 1` forming one connected component of root
multiplicity `2`, together with a disjoint singleton disc `{5}` forming a second connected component
of root multiplicity `1`. -/
theorem gershgorinRegion_cluster_threeByThree_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then 1 else 0)
        else if i = 1 then (if j = 0 ∨ j = 1 then 1 else 0)
        else (if j = 2 then 5 else 0)
    A.gershgorinDisc 0 = Metric.closedBall 0 1 ∧
      A.gershgorinDisc 1 = Metric.closedBall 1 1 ∧
      A.gershgorinDisc 2 = {5} ∧
      ¬ Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) ∧
      connectedComponentIn A.gershgorinRegion (A 0 0) =
        Metric.closedBall 0 1 ∪ Metric.closedBall 1 1 ∧
      connectedComponentIn A.gershgorinRegion (A 2 2) = {5} ∧
      Disjoint (connectedComponentIn A.gershgorinRegion (A 0 0))
        (connectedComponentIn A.gershgorinRegion (A 2 2)) ∧
      (∑ᶠ μ ∈ Metric.closedBall (0 : ℂ) 1 ∪ Metric.closedBall 1 1,
        A.charpoly.rootMultiplicity μ) = 2 ∧
      (∑ᶠ μ ∈ ({(5 : ℂ)} : Set ℂ), A.charpoly.rootMultiplicity μ) = 1 := by
  dsimp only
  classical
  set A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 1 then 1 else 0)
      else if i = 1 then (if j = 0 ∨ j = 1 then 1 else 0)
      else (if j = 2 then 5 else 0)
  have hr0 : A.offDiagRowSum 0 = 1 := by
    rw [offDiagRowSum_fin3, Fin.sum_univ_three]; norm_num [A]
  have hr1 : A.offDiagRowSum 1 = 1 := by
    rw [offDiagRowSum_fin3, Fin.sum_univ_three]; norm_num [A]
  have hr2 : A.offDiagRowSum 2 = 0 := by
    rw [offDiagRowSum_fin3, Fin.sum_univ_three]; norm_num [A]
  have hd0 : A.gershgorinDisc 0 = Metric.closedBall 0 1 := by
    rw [gershgorinDisc_def, hr0]; simp [A]
  have hd1 : A.gershgorinDisc 1 = Metric.closedBall 1 1 := by
    rw [gershgorinDisc_def, hr1]; simp [A]
  have hd2 : A.gershgorinDisc 2 = {5} := by
    rw [gershgorinDisc_def, hr2]; simp [A]
  have h1_in_0 : (1 : ℂ) ∈ A.gershgorinDisc 0 := by rw [hd0]; simp
  have h1_in_1 : (1 : ℂ) ∈ A.gershgorinDisc 1 := by rw [hd1]; simp
  have hnot_disj01 : ¬ Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) :=
    Set.not_disjoint_iff.mpr ⟨1, h1_in_0, h1_in_1⟩
  let U : Set ℂ := Metric.closedBall 0 1 ∪ Metric.closedBall 1 1
  let V : Set ℂ := {5}
  have hdisj_UV : Disjoint U V := by
    rw [Set.disjoint_singleton_right]
    rintro (h0 | h1)
    · rw [Metric.mem_closedBall, dist_zero_right] at h0; norm_num at h0
    · rw [Metric.mem_closedBall, dist_eq_norm] at h1
      have hn : ‖(5 : ℂ) - 1‖ = 4 := by norm_num
      linarith
  have hG_eq : A.gershgorinRegion = U ∪ V := by
    ext z
    simp only [mem_gershgorinRegion_iff, U, V, Set.mem_union]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · fin_cases i
      · exact Or.inl (Or.inl (hd0 ▸ hi))
      · exact Or.inl (Or.inr (hd1 ▸ hi))
      · exact Or.inr (hd2 ▸ hi)
    · rintro ((h0 | h1) | h2)
      · exact ⟨0, hd0.symm ▸ h0⟩
      · exact ⟨1, hd1.symm ▸ h1⟩
      · exact ⟨2, hd2.symm ▸ h2⟩
  have hU_closed : IsClosed U := Metric.isClosed_closedBall.union Metric.isClosed_closedBall
  have hV_closed : IsClosed V := isClosed_singleton
  have hU_pre : IsPreconnected U :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected.union' ⟨1, by simp [hd0 ▸ h1_in_0, hd1 ▸ h1_in_1]⟩
      (convex_closedBall (1 : ℂ) 1).isPreconnected
  have hC0_sub : connectedComponentIn A.gershgorinRegion (A 0 0) ⊆ U := by
    intro z hz
    have hzG : z ∈ U ∪ V := hG_eq ▸ connectedComponentIn_subset _ _ hz
    rcases hzG with hzU | hzV
    · exact hzU
    · exfalso
      have h0U : A 0 0 ∈ U := Or.inl (by simp [A])
      obtain ⟨w, -, hwU, hwV⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
        U V hU_closed hV_closed (hG_eq ▸ connectedComponentIn_subset _ _)
        ⟨A 0 0, mem_connectedComponentIn (A.diag_mem_gershgorinRegion 0), h0U⟩ ⟨z, hz, hzV⟩
      exact Set.disjoint_left.mp hdisj_UV hwU hwV
  have hU_sub_C0 : U ⊆ connectedComponentIn A.gershgorinRegion (A 0 0) :=
    hU_pre.subset_connectedComponentIn (Or.inl (by simp [A]))
      (by rw [hG_eq]; exact Set.subset_union_left)
  have hC0 : connectedComponentIn A.gershgorinRegion (A 0 0) = U :=
    Set.Subset.antisymm hC0_sub hU_sub_C0
  have hC2_sub : connectedComponentIn A.gershgorinRegion (A 2 2) ⊆ V := by
    intro z hz
    have hzG : z ∈ U ∪ V := hG_eq ▸ connectedComponentIn_subset _ _ hz
    rcases hzG with hzU | hzV
    · exfalso
      have h2V : A 2 2 ∈ V := by simp [A, V]
      obtain ⟨w, -, hwU, hwV⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
        U V hU_closed hV_closed (hG_eq ▸ connectedComponentIn_subset _ _) ⟨z, hz, hzU⟩
        ⟨A 2 2, mem_connectedComponentIn (A.diag_mem_gershgorinRegion 2), h2V⟩
      exact Set.disjoint_left.mp hdisj_UV hwU hwV
    · exact hzV
  have hV_sub_C2 : V ⊆ connectedComponentIn A.gershgorinRegion (A 2 2) := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, show (5 : ℂ) = A 2 2 by simp [A]]
    exact mem_connectedComponentIn (A.diag_mem_gershgorinRegion 2)
  have hC2 : connectedComponentIn A.gershgorinRegion (A 2 2) = V :=
    Set.Subset.antisymm hC2_sub hV_sub_C2
  have hmultU : (∑ᶠ μ ∈ U, A.charpoly.rootMultiplicity μ) = 2 := by
    rw [finsum_rootMultiplicity_charpoly_eq_of_isClosed_disjoint_cover hU_closed hV_closed hdisj_UV
      hG_eq.le, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.filter fun i : Fin 3 ↦ A i i ∈ U) (by simp)]
    have hcard : (Finset.univ.filter fun i : Fin 3 ↦ A i i ∈ U) = {0, 1} := by
      ext i
      fin_cases i
      · simp [A, U]
      · simp [A, U]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hA22 : A 2 2 = 5 := by simp [A]
        have h5_not_U : (5 : ℂ) ∉ U := Set.disjoint_right.mp hdisj_UV (Set.mem_singleton 5)
        exact ⟨fun h ↦ (h5_not_U (hA22 ▸ h)).elim, by decide⟩
    rw [hcard]; decide
  have hmultV : (∑ᶠ μ ∈ V, A.charpoly.rootMultiplicity μ) = 1 := by
    rw [finsum_rootMultiplicity_charpoly_eq_of_isClosed_disjoint_cover hV_closed hU_closed
      hdisj_UV.symm (by rw [Set.union_comm]; exact hG_eq.le), Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.filter fun i : Fin 3 ↦ A i i ∈ V) (by simp)]
    have hcard : (Finset.univ.filter fun i : Fin 3 ↦ A i i ∈ V) = {2} := by
      ext i; fin_cases i <;> simp [A, V]
    rw [hcard]; decide
  exact ⟨hd0, hd1, hd2, hnot_disj01, hC0, hC2, hC0.symm ▸ hC2.symm ▸ hdisj_UV, hmultU, hmultV⟩

/-- **Sharpness witness for the `2 * ∑ R_j` component diameter bound**: the `2 × 2` matrix
`[[0, 1], [1, 2]]` over `ℂ` has connected Gershgorin region
`Metric.closedBall 0 1 ∪ Metric.closedBall 2 1`, and the boundary points `z = -1` and `w = 3` in
`connectedComponentIn B.gershgorinRegion (B 0 0)` attain exact equality
`‖z - w‖ = 4 = 2 * ∑ j : Fin 2, B.offDiagRowSum j`. -/
theorem gershgorinRegion_diameter_sharpness_twoByTwo_witness :
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 2)
    (-1 : ℂ) ∈ connectedComponentIn B.gershgorinRegion (B 0 0) ∧
      (3 : ℂ) ∈ connectedComponentIn B.gershgorinRegion (B 0 0) ∧
      ‖(-1 : ℂ) - 3‖ = 2 * ∑ j : Fin 2, B.offDiagRowSum j ∧
      2 * ∑ j : Fin 2, B.offDiagRowSum j = 4 := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 2)
  have hr0 : B.offDiagRowSum 0 = 1 := by rw [offDiagRowSum_fin2_zero]; simp [B]
  have hr1 : B.offDiagRowSum 1 = 1 := by rw [offDiagRowSum_fin2_one]; simp [B]
  have hd0 : B.gershgorinDisc 0 = Metric.closedBall 0 1 := by
    rw [gershgorinDisc_def, hr0]; simp [B]
  have hd1 : B.gershgorinDisc 1 = Metric.closedBall 2 1 := by
    rw [gershgorinDisc_def, hr1]; simp [B]
  have h1_in_0 : (1 : ℂ) ∈ B.gershgorinDisc 0 := by rw [hd0]; simp
  have h1_in_1 : (1 : ℂ) ∈ B.gershgorinDisc 1 := by
    rw [hd1, Metric.mem_closedBall, dist_eq_norm]; norm_num
  have hm1_in_C0 : (-1 : ℂ) ∈ connectedComponentIn B.gershgorinRegion (B 0 0) :=
    B.gershgorinDisc_subset_connectedComponentIn_gershgorinRegion 0 (by rw [hd0]; simp)
  have h1_in_C0 : (1 : ℂ) ∈ connectedComponentIn B.gershgorinRegion (B 0 0) :=
    B.gershgorinDisc_subset_connectedComponentIn_gershgorinRegion 0 h1_in_0
  have h3_in_d1 : (3 : ℂ) ∈ B.gershgorinDisc 1 := by
    rw [hd1, Metric.mem_closedBall, dist_eq_norm]; norm_num
  have h3_in_C0 : (3 : ℂ) ∈ connectedComponentIn B.gershgorinRegion (B 0 0) := by
    rw [connectedComponentIn_eq h1_in_C0]
    exact (B.isConnected_gershgorinDisc 1).isPreconnected.subset_connectedComponentIn
      h1_in_1 (B.gershgorinDisc_subset_gershgorinRegion 1) h3_in_d1
  have hsum : 2 * ∑ j : Fin 2, B.offDiagRowSum j = 4 := by
    rw [Fin.sum_univ_two, hr0, hr1]; norm_num
  have hnorm : ‖(-1 : ℂ) - 3‖ = 4 := by norm_num
  exact ⟨hm1_in_C0, h3_in_C0, hnorm.trans hsum.symm, hsum⟩

end Witnesses

end Matrix
