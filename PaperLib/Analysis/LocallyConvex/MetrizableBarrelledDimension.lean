module

public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Metrizable.Basic

import PaperLib.Analysis.LocallyConvex.Bornological
import PaperLib.Topology.SelectionPrinciples.QuasiNormal
import Mathlib.Analysis.LocallyConvex.Polar
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Hamel Dimension of Infinite-Dimensional Metrizable Barrelled Spaces

This module formalizes the Sánchez Ruiz–Saxon theorem (1995) showing that over `𝕜`
(`RCLike 𝕜`, i.e., `ℝ` or `ℂ`), there exists an infinite-dimensional metrizable barrelled
locally convex space whose algebraic (Hamel) dimension equals the bounding number
`Cardinal.boundingNumber` (`𝔟`).

## Main Results

- `NormedSpace.exists_metrizable_barrelledSpace_rank_eq_boundingNumber`: there exists a
  metrizable barrelled `𝕜`-submodule `E ⊆ (ℕ → 𝕜)` which is infinite-dimensional and satisfies
  `Module.rank 𝕜 E = Cardinal.lift Cardinal.boundingNumber`.
- `NormedSpace.exists_locallyConvex_metrizable_barrelledSpace_rank_eq_boundingNumber`: abstract
  existential form packaging a Hausdorff metrizable locally convex barrelled topological vector
  space `E : Type u` over `𝕜` of Hamel dimension `Cardinal.lift Cardinal.boundingNumber`.
- `NormedSpace.not_barrelledSpace_finiteSupport_pi_nat`: sharpness counterexample showing that
  the countable-dimensional subspace of finitely supported sequences in `ℕ → 𝕜` is metrizable
  and has rank `ℵ₀`, yet is not barrelled.

## References

- L. M. Sánchez Ruiz and S. A. Saxon, *Optimal nuclear-like properties*, Proc. Amer. Math. Soc.
  **123** (1995), 3417–3424.
- S. A. Saxon and L. M. Sánchez Ruiz, *Optimal cardinals for metrizable barrelled spaces*,
  J. London Math. Soc. (2) **51** (1995), 137–147.

All proofs use standard Lean axioms only.
* Damian Sobota, *A small remark on small-dimensional normed barrelled spaces*, arXiv:2511.13355
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace NormedSpace

open scoped Cardinal Topology

universe u

section Helpers

/-- The `n`-th standard coordinate unit vector in `ℕ → 𝕜`. -/
private noncomputable def stdBasisVec (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) : ℕ → 𝕜 :=
  Pi.single n (1 : 𝕜)

/-- Running maximum of a sequence `f : ℕ → ℕ`, ensuring monotonicity with `f n ≤ monoSeq f n`. -/
private def monoSeq (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup f

private lemma le_monoSeq (f : ℕ → ℕ) (n : ℕ) : f n ≤ monoSeq f n :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self n))

private lemma monotone_monoSeq (f : ℕ → ℕ) : Monotone (monoSeq f) := by
  intro m n hmn
  exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))

/-- Cumulative growth factor `cumSum f n = 1 + ∑_{j < n} seqVec f j`. -/
private def cumSum (f : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((monoSeq f n : ℝ) + 2) * cumSum f n

/-- Rapidly growing positive real sequence associated to `f : ℕ → ℕ`. -/
private def seqVec (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((monoSeq f n : ℝ) + 1) * cumSum f n

/-- Embedding of `seqVec f` into `ℕ → 𝕜`. -/
private def coeSeq (𝕜 : Type u) [RCLike 𝕜] (f : ℕ → ℕ) : ℕ → 𝕜 :=
  fun k ↦ ((seqVec f k : ℝ) : 𝕜)

private lemma one_le_cumSum (f : ℕ → ℕ) : ∀ n, 1 ≤ cumSum f n
  | 0 => le_rfl
  | n + 1 => by
    have ih := one_le_cumSum f n
    have hfac : (1 : ℝ) ≤ (monoSeq f n : ℝ) + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (monoSeq f n)]
    simpa [cumSum] using mul_le_mul hfac ih (by positivity) (by positivity)

private lemma seqVec_nonneg (f : ℕ → ℕ) (n : ℕ) : 0 ≤ seqVec f n := by
  have h1 := one_le_cumSum f n
  unfold seqVec
  positivity

private lemma one_add_sum_seqVec (f : ℕ → ℕ) :
    ∀ n, 1 + ∑ j ∈ Finset.range n, seqVec f j = cumSum f n
  | 0 => by simp [cumSum]
  | n + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, one_add_sum_seqVec f n, cumSum, seqVec]
    ring

private lemma sum_seqVec_le_cumSum (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, seqVec f j ≤ cumSum f n := by
  linarith [one_add_sum_seqVec f n]

private lemma sum_mul_seqVec_le {f : ℕ → ℕ} {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (n : ℕ) :
    ∑ j ∈ Finset.range n, M j * seqVec f j ≤ (∑ i ∈ Finset.range n, M i) * cumSum f n := by
  have h1 : ∑ j ∈ Finset.range n, M j * seqVec f j ≤
      ∑ j ∈ Finset.range n, (∑ i ∈ Finset.range n, M i) * seqVec f j := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦ hM i) hj) (seqVec_nonneg f j)
  rw [← Finset.mul_sum] at h1
  have hS : 0 ≤ ∑ i ∈ Finset.range n, M i := Finset.sum_nonneg (fun i _ ↦ hM i)
  exact h1.trans (mul_le_mul_of_nonneg_left (sum_seqVec_le_cumSum f n) hS)

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Every submodule of `ℕ → 𝕜` inherits metrizability from the countable product `ℕ → 𝕜`. -/
private lemma metrizableSpace_submodule_pi_nat (E : Submodule 𝕜 (ℕ → 𝕜)) :
    TopologicalSpace.MetrizableSpace E := by
  have : TopologicalSpace.MetrizableSpace (ℕ → 𝕜) := UniformSpace.metrizableSpace
  exact Topology.IsEmbedding.subtypeVal.metrizableSpace

/-- Every `𝕜`-submodule of `ℕ → 𝕜` inherits real local convexity from `ℕ → 𝕜`. -/
private lemma locallyConvexSpace_real_submodule_pi_nat (E : Submodule 𝕜 (ℕ → 𝕜)) :
    LocallyConvexSpace ℝ E :=
  Topology.IsInducing.subtypeVal.locallyConvexSpace (f := E.subtype.restrictScalars ℝ)

/-- Basic neighborhood characterization at `0` in any submodule of `ℕ → 𝕜`. -/
private lemma exists_nat_pos_subset_of_mem_nhds_zero {E : Submodule 𝕜 (ℕ → 𝕜)}
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ {y : E | ∀ j < N, ‖y.val j‖ < δ} ⊆ U := by
  classical
  rw [nhds_induced] at hU
  rcases hU with ⟨V, hV, hVU⟩
  change V ∈ 𝓝 (0 : ℕ → 𝕜) at hV
  rw [nhds_pi, Filter.mem_pi'] at hV
  rcases hV with ⟨I, t, ht, htV⟩
  have hball : ∀ i ∈ I, ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : 𝕜) r ⊆ t i := by
    intro i _
    exact Metric.mem_nhds_iff.mp (ht i)
  choose r hr_pos hr_sub using hball
  let δ : ℝ := if hI : I.Nonempty then (I.attach.image (fun i ↦ r i.val i.property)).min'
    (by
      rcases hI with ⟨i, hi⟩
      exact ⟨r i hi, Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩⟩) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hI
    · rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨i, hi⟩, _, rfl⟩
      exact hr_pos i hi
    · exact one_pos
  have hδ_le : ∀ i (hi : i ∈ I), δ ≤ r i hi := by
    intro i hi
    dsimp only [δ]
    split_ifs with hI
    · exact Finset.min'_le (I.attach.image (fun j ↦ r j.val j.property)) (r i hi)
        (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
    · exact absurd ⟨i, hi⟩ hI
  rcases Finset.exists_nat_subset_range I with ⟨N, hIN⟩
  refine ⟨N, δ, hδ_pos, ?_⟩
  intro y hy
  apply hVU
  apply htV
  intro i hi
  apply hr_sub i hi
  rw [Metric.mem_ball, dist_zero_right]
  exact (hy i (Finset.mem_range.mp (hIN hi))).trans_le (hδ_le i hi)

/-- Any continuous linear functional on a submodule of `ℕ → 𝕜` containing all standard basis
vectors depends only on finitely many coordinates. -/
private lemma strongDual_finite_coord {E : Submodule 𝕜 (ℕ → 𝕜)}
    (he : ∀ n : ℕ, stdBasisVec 𝕜 n ∈ E) (φ : StrongDual 𝕜 E) :
    ∃ N : ℕ, (∀ y : E, φ y = ∑ j ∈ Finset.range N, y.val j * φ ⟨stdBasisVec 𝕜 j, he j⟩) ∧
      (∀ j ≥ N, φ ⟨stdBasisVec 𝕜 j, he j⟩ = 0) := by
  have hnhds : φ ⁻¹' Metric.closedBall (0 : 𝕜) 1 ∈ 𝓝 (0 : E) := by
    have hcont : Filter.Tendsto φ (𝓝 (0 : E)) (𝓝 (0 : 𝕜)) := by
      rw [← map_zero φ]
      exact φ.continuous.continuousAt
    exact hcont (Metric.closedBall_mem_nhds 0 one_pos)
  rcases exists_nat_pos_subset_of_mem_nhds_zero hnhds with ⟨N, δ, hδ, hsub⟩
  have hzero : ∀ z : E, (∀ j < N, z.val j = 0) → φ z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < ‖φ z‖ := norm_pos_iff.mpr hne
    let c : 𝕜 := ((2 / ‖φ z‖ : ℝ) : 𝕜)
    have hcz : c • z ∈ φ ⁻¹' Metric.closedBall (0 : 𝕜) 1 := by
      apply hsub
      intro j hj
      change ‖c * z.val j‖ < δ
      rw [hz j hj, mul_zero, norm_zero]
      exact hδ
    have hnorm : ‖φ (c • z)‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hcz
    rw [map_smul, smul_eq_mul, norm_mul] at hnorm
    have hc_norm : ‖c‖ = 2 / ‖φ z‖ := by
      simp only [c, RCLike.norm_ofReal, abs_of_pos (div_pos two_pos hpos)]
    rw [hc_norm, div_mul_cancel₀ _ (ne_of_gt hpos)] at hnorm
    linarith
  have hformula : ∀ y : E, φ y = ∑ j ∈ Finset.range N, y.val j * φ ⟨stdBasisVec 𝕜 j, he j⟩ := by
    intro y
    let s : E := ∑ j ∈ Finset.range N, (y.val j) • (⟨stdBasisVec 𝕜 j, he j⟩ : E)
    have hys : φ (y - s) = 0 := by
      apply hzero
      intro i hi
      simp only [s, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum, Finset.sum_apply,
        Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, stdBasisVec]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi'
        exact absurd (Finset.mem_range.mpr hi) hi'
    have hφeq : φ y = φ s := sub_eq_zero.mp (by rw [← map_sub, hys])
    rw [hφeq]
    simp only [s, map_sum, map_smul, smul_eq_mul]
  refine ⟨N, hformula, ?_⟩
  intro j hj
  rw [hformula ⟨stdBasisVec 𝕜 j, he j⟩]
  apply Finset.sum_eq_zero
  intro i hi
  have hij : i ≠ j := ne_of_lt ((Finset.mem_range.mp hi).trans_le hj)
  simp [stdBasisVec, Pi.single_eq_of_ne hij]

/-- If `φ : StrongDual 𝕜 E` vanishes on all `e_j` for `j ≥ N`, its coordinate expansion
truncates at `N`. -/
private lemma strongDual_apply_eq_sum_of_vanish {E : Submodule 𝕜 (ℕ → 𝕜)}
    (he : ∀ n : ℕ, stdBasisVec 𝕜 n ∈ E) (φ : StrongDual 𝕜 E) {N : ℕ}
    (hvan : ∀ j ≥ N, φ ⟨stdBasisVec 𝕜 j, he j⟩ = 0) (y : E) :
    φ y = ∑ j ∈ Finset.range N, y.val j * φ ⟨stdBasisVec 𝕜 j, he j⟩ := by
  rcases strongDual_finite_coord he φ with ⟨N₀, hform, hvan₀⟩
  let K := max N N₀
  have h1 : ∑ j ∈ Finset.range N₀, y.val j * φ ⟨stdBasisVec 𝕜 j, he j⟩ =
      ∑ j ∈ Finset.range K, y.val j * φ ⟨stdBasisVec 𝕜 j, he j⟩ := by
    apply Finset.sum_subset (Finset.range_mono (le_max_right N N₀))
    intro j _ hj
    have hjge : N₀ ≤ j := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hj)
    rw [hvan₀ j hjge, mul_zero]
  have h2 : ∑ j ∈ Finset.range N, y.val j * φ ⟨stdBasisVec 𝕜 j, he j⟩ =
      ∑ j ∈ Finset.range K, y.val j * φ ⟨stdBasisVec 𝕜 j, he j⟩ := by
    apply Finset.sum_subset (Finset.range_mono (le_max_left N N₀))
    intro j _ hj
    have hjge : N ≤ j := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hj)
    rw [hvan j hjge, mul_zero]
  rw [hform y, h1, ← h2]

/-- The standard basis vectors `Pi.single n 1` are linearly independent in `ℕ → 𝕜`. -/
private lemma linearIndependent_stdBasisVec : LinearIndependent 𝕜 (stdBasisVec 𝕜) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hval := congr_fun hg i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, stdBasisVec] at hval
  rw [Finset.sum_eq_single i] at hval
  · simpa using hval
  · intro j _ hji
    simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · intro hi'
    exact absurd hi hi'

/-- Coordinate projection functional `y ↦ c * y.1 n` as a continuous linear functional on `E`. -/
private noncomputable def coordFunctional (E : Submodule 𝕜 (ℕ → 𝕜)) (n : ℕ) (c : 𝕜) :
    StrongDual 𝕜 E :=
  c • ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ℕ ↦ 𝕜) n).comp E.subtypeL)

private lemma coordFunctional_apply (E : Submodule 𝕜 (ℕ → 𝕜)) (n : ℕ) (c : 𝕜) (y : E) :
    coordFunctional E n c y = c * y.val n := by
  simp [coordFunctional]

/-- Any barrelled submodule of `ℕ → 𝕜` containing all standard basis vectors has Hamel
dimension at least `Cardinal.lift Cardinal.boundingNumber`. -/
private lemma lift_boundingNumber_le_rank_of_barrelled {E : Submodule 𝕜 (ℕ → 𝕜)}
    (he : ∀ n : ℕ, stdBasisVec 𝕜 n ∈ E) [BarrelledSpace 𝕜 E] :
    Cardinal.lift.{u, 0} Cardinal.boundingNumber ≤ Module.rank 𝕜 E := by
  by_contra hlt
  push Not at hlt
  let b := Module.Basis.ofVectorSpace 𝕜 E
  let ι := Module.Basis.ofVectorSpaceIndex 𝕜 E
  have hrank : #ι = Module.rank 𝕜 E := by
    simpa [ι] using (Module.Basis.mk_eq_rank'' b)
  let ψ : ι → (ℕ → ℕ) := fun w n ↦ Nat.ceil ‖(b w).val n‖
  let 𝒢 : Set (ℕ → ℕ) := Set.range ψ
  have hcard_lt : #𝒢 < Cardinal.boundingNumber := by
    have h1 : Cardinal.lift.{u, 0} #𝒢 ≤ Cardinal.lift.{0, u} #ι := Cardinal.mk_range_le_lift
    simp only [Cardinal.lift_id'] at h1
    have h2 : Cardinal.lift.{u, 0} #𝒢 < Cardinal.lift.{u, 0} Cardinal.boundingNumber :=
      h1.trans_lt (hrank.symm ▸ hlt)
    exact Cardinal.lift_lt.mp h2
  have hbdd := Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hcard_lt
  rw [Topology.isEventuallyBoundedSeq_iff] at hbdd
  rcases hbdd with ⟨h, hh⟩
  let φ : ℕ → StrongDual 𝕜 E := fun n ↦
    coordFunctional E n (((((h n : ℝ) + 1)⁻¹ : ℝ) : 𝕜))
  let H : Set (StrongDual 𝕜 E) := Set.range φ
  have hpt : ∀ y : E, BddAbove ((fun f : StrongDual 𝕜 E ↦ ‖f y‖) '' H) := by
    have hbasis : ∀ w : ι, ∃ C : ℝ, ∀ n : ℕ, ‖φ n (b w)‖ ≤ C := by
      intro w
      have hw := hh (ψ w) ⟨w, rfl⟩
      rw [Filter.eventually_atTop] at hw
      rcases hw with ⟨N, hN⟩
      refine ⟨1 + ∑ j ∈ Finset.range N, ‖φ j (b w)‖, fun n ↦ ?_⟩
      by_cases hn : n < N
      · have hle : ‖φ n (b w)‖ ≤ ∑ j ∈ Finset.range N, ‖φ j (b w)‖ :=
          Finset.single_le_sum (f := fun j ↦ ‖φ j (b w)‖)
            (fun j _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
        linarith
      · have hge : N ≤ n := Nat.le_of_not_lt hn
        have hψ : ‖(b w).val n‖ ≤ (h n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hN n hge)
        have hpos : (0 : ℝ) < (h n : ℝ) + 1 := by positivity
        have hval : ‖φ n (b w)‖ = ((h n : ℝ) + 1)⁻¹ * ‖(b w).val n‖ := by
          simp only [φ, coordFunctional_apply, norm_mul, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.mpr hpos)]
        have hle1 : ‖φ n (b w)‖ ≤ 1 := by
          rw [hval, inv_mul_le_iff₀ hpos, mul_one]
          linarith
        have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, ‖φ j (b w)‖ :=
          Finset.sum_nonneg (fun j _ ↦ norm_nonneg _)
        linarith
    choose C hC using hbasis
    intro y
    refine ⟨∑ w ∈ (b.repr y).support, ‖b.repr y w‖ * C w, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hy : y = ∑ w ∈ (b.repr y).support, (b.repr y w) • b w := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr y).symm
    calc ‖φ n y‖
        = ‖∑ w ∈ (b.repr y).support, (b.repr y w) * φ n (b w)‖ := by
          conv_lhs => rw [hy]
          simp [map_sum, map_smul, smul_eq_mul]
      _ ≤ ∑ w ∈ (b.repr y).support, ‖(b.repr y w) * φ n (b w)‖ := norm_sum_le _ _
      _ ≤ ∑ w ∈ (b.repr y).support, ‖b.repr y w‖ * C w := by
          apply Finset.sum_le_sum
          intro w _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hC w n) (norm_nonneg _)
  have := locallyConvexSpace_real_submodule_pi_nat E
  have hpol := (barrelledSpace_iff_polar_of_pointwise_bddAbove (𝕜 := 𝕜) (E := E)).mp
    inferInstance H hpt
  rcases hpol with ⟨U, hU, hHU⟩
  rcases exists_nat_pos_subset_of_mem_nhds_zero hU with ⟨N, δ, hδ, hsub⟩
  let y : E := ((2 * ((h N : ℝ) + 1) : ℝ) : 𝕜) • ⟨stdBasisVec 𝕜 N, he N⟩
  have hyU : y ∈ U := by
    apply hsub
    intro j hj
    change ‖((2 * ((h N : ℝ) + 1) : ℝ) : 𝕜) * stdBasisVec 𝕜 N j‖ < δ
    rw [stdBasisVec, Pi.single_eq_of_ne (ne_of_lt hj), mul_zero, norm_zero]
    exact hδ
  have hle1 : ‖φ N y‖ ≤ 1 := (StrongDual.mem_polar_iff 𝕜 U).mp (hHU ⟨N, rfl⟩) y hyU
  have hpos : (0 : ℝ) < (h N : ℝ) + 1 := by positivity
  have hcalc : φ N y = ((2 : ℝ) : 𝕜) := by
    rw [coordFunctional_apply]
    change (((((h N : ℝ) + 1)⁻¹ : ℝ) : 𝕜)) *
      ((((2 * ((h N : ℝ) + 1) : ℝ) : 𝕜)) * stdBasisVec 𝕜 N N) = ((2 : ℝ) : 𝕜)
    rw [stdBasisVec, Pi.single_eq_same, mul_one, ← RCLike.ofReal_mul]
    have hreal : ((h N : ℝ) + 1)⁻¹ * (2 * ((h N : ℝ) + 1)) = 2 := by
      field_simp [ne_of_gt hpos]
    rw [hreal]
  rw [hcalc, RCLike.norm_ofReal, abs_of_pos two_pos] at hle1
  linarith

/-- Given an unbounded family `ℱ : Set (ℕ → ℕ)`, the span of the standard basis vectors and
the fast-growing sequences `coeSeq 𝕜 f` (`f ∈ ℱ`) is barrelled. -/
private lemma barrelledSpace_span_unbounded {ℱ : Set (ℕ → ℕ)}
    (hℱ : ¬ Topology.IsEventuallyBoundedSeq ℱ) :
    BarrelledSpace 𝕜
      (Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜) ∪ Set.range (fun f : ℱ ↦ coeSeq 𝕜 f.val))) := by
  let E : Submodule 𝕜 (ℕ → 𝕜) :=
    Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜) ∪ Set.range (fun f : ℱ ↦ coeSeq 𝕜 f.val))
  have he : ∀ n : ℕ, stdBasisVec 𝕜 n ∈ E := fun n ↦
    Submodule.subset_span (Or.inl ⟨n, rfl⟩)
  have hf_mem : ∀ f : ℱ, coeSeq 𝕜 f.val ∈ E := fun f ↦
    Submodule.subset_span (Or.inr ⟨f, rfl⟩)
  have := locallyConvexSpace_real_submodule_pi_nat E
  rw [barrelledSpace_iff_polar_of_pointwise_bddAbove]
  intro H hH
  have hcoord_bdd : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ φ ∈ H, ‖φ ⟨stdBasisVec 𝕜 j, he j⟩‖ ≤ M := by
    intro j
    rcases hH ⟨stdBasisVec 𝕜 j, he j⟩ with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, fun φ hφ ↦ ?_⟩
    exact (hC ⟨φ, hφ, rfl⟩).trans (le_max_left _ _)
  choose M hM_nonneg hM using hcoord_bdd
  have hfin_supp : ∃ N : ℕ, ∀ φ ∈ H, ∀ j ≥ N, φ ⟨stdBasisVec 𝕜 j, he j⟩ = 0 := by
    by_contra hinf
    push Not at hinf
    have hstep : ∀ N : ℕ, ∃ φ ∈ H, ∃ m ≥ N,
        φ ⟨stdBasisVec 𝕜 m, he m⟩ ≠ 0 ∧ ∀ j > m, φ ⟨stdBasisVec 𝕜 j, he j⟩ = 0 := by
      intro N
      rcases hinf N with ⟨φ, hφH, j₀, hj₀N, hne⟩
      rcases strongDual_finite_coord he φ with ⟨Nφ, _, hvan⟩
      let S := (Finset.range Nφ).filter (fun j ↦ φ ⟨stdBasisVec 𝕜 j, he j⟩ ≠ 0)
      have hj₀S : j₀ ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hne⟩
        by_contra hge
        exact hne (hvan j₀ (Nat.le_of_not_lt hge))
      let m := S.max' ⟨j₀, hj₀S⟩
      have hmS : m ∈ S := Finset.max'_mem S ⟨j₀, hj₀S⟩
      refine ⟨φ, hφH, m, hj₀N.trans (Finset.le_max' S j₀ hj₀S), (Finset.mem_filter.mp hmS).2, ?_⟩
      intro j hjm
      by_cases hjlt : j < Nφ
      · by_contra hne'
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, hne'⟩
        exact Nat.not_lt.mpr (Finset.le_max' S j hjS) hjm
      · exact hvan j (Nat.le_of_not_lt hjlt)
    let pick : ℕ → {p : ℕ × StrongDual 𝕜 E //
        p.2 ∈ H ∧ p.2 ⟨stdBasisVec 𝕜 p.1, he p.1⟩ ≠ 0 ∧
        ∀ j > p.1, p.2 ⟨stdBasisVec 𝕜 j, he j⟩ = 0} :=
      Nat.rec
        (by
          have h0 := hstep 0
          exact ⟨(h0.choose_spec.2.choose, h0.choose),
            h0.choose_spec.1, h0.choose_spec.2.choose_spec.2.1,
            h0.choose_spec.2.choose_spec.2.2⟩)
        (fun _ prev ↦ by
          have hk := hstep (prev.val.1 + 1)
          exact ⟨(hk.choose_spec.2.choose, hk.choose),
            hk.choose_spec.1, hk.choose_spec.2.choose_spec.2.1,
            hk.choose_spec.2.choose_spec.2.2⟩)
    let n : ℕ → ℕ := fun k ↦ (pick k).val.1
    let φs : ℕ → StrongDual 𝕜 E := fun k ↦ (pick k).val.2
    have hφs_mem : ∀ k, φs k ∈ H := fun k ↦ (pick k).property.1
    have hφs_ne : ∀ k, φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩ ≠ 0 := fun k ↦ (pick k).property.2.1
    have hφs_van : ∀ k, ∀ j > n k, φs k ⟨stdBasisVec 𝕜 j, he j⟩ = 0 := fun k ↦ (pick k).property.2.2
    have hn_strict : StrictMono n := by
      refine strictMono_nat_of_lt_succ (fun k ↦ ?_)
      have hk := hstep ((pick k).val.1 + 1)
      exact Nat.lt_of_succ_le hk.choose_spec.2.choose_spec.1
    have hex_ge : ∀ m : ℕ, ∃ k : ℕ, m ≤ n k := fun m ↦ ⟨m, hn_strict.id_le m⟩
    let g' : ℕ → ℕ := fun k ↦
      Nat.ceil (((k : ℝ) + 1 + ∑ j ∈ Finset.range (n k), M j) /
        ‖φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖)
    let g : ℕ → ℕ := fun m ↦ g' (Nat.find (hex_ge m))
    have hnot_dom : ∃ f ∈ ℱ, ∀ N : ℕ, ∃ m ≥ N, g m < f m := by
      by_contra hdom
      push Not at hdom
      apply hℱ
      rw [Topology.isEventuallyBoundedSeq_iff]
      refine ⟨g, fun f hf ↦ ?_⟩
      rw [Filter.eventually_atTop]
      exact hdom f hf
    rcases hnot_dom with ⟨f, hfℱ, hfreq⟩
    rcases hH ⟨coeSeq 𝕜 f, hf_mem ⟨f, hfℱ⟩⟩ with ⟨C, hC⟩
    let K : ℕ := Nat.ceil C
    rcases hfreq (n K + 1) with ⟨m, hm, hgf⟩
    let k : ℕ := Nat.find (hex_ge m)
    have hmk : m ≤ n k := Nat.find_spec (hex_ge m)
    have hKk : K < k :=
      hn_strict.lt_iff_lt.mp (lt_of_lt_of_le (Nat.lt_succ_self (n K)) (hm.trans hmk))
    have hg'_lt : g' k < monoSeq f (n k) := by
      have h1 : g' k = g m := rfl
      rw [h1]
      exact hgf.trans_le ((le_monoSeq f m).trans (monotone_monoSeq f hmk))
    have hnorm_pos : 0 < ‖φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖ :=
      norm_pos_iff.mpr (hφs_ne k)
    have hS_bound : ((k : ℝ) + 1) + ∑ j ∈ Finset.range (n k), M j ≤
        ((monoSeq f (n k) : ℝ) + 1) * ‖φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖ := by
      have hceil : (((k : ℝ) + 1 + ∑ j ∈ Finset.range (n k), M j) /
          ‖φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖) ≤ (g' k : ℝ) := Nat.le_ceil _
      have hcast : (g' k : ℝ) ≤ (monoSeq f (n k) : ℝ) + 1 := by
        have : (g' k : ℝ) < (monoSeq f (n k) : ℝ) := by exact_mod_cast hg'_lt
        linarith
      exact (div_le_iff₀ hnorm_pos).mp (hceil.trans hcast)
    have hvan_succ : ∀ j ≥ n k + 1, φs k ⟨stdBasisVec 𝕜 j, he j⟩ = 0 :=
      fun j hj ↦ hφs_van k j (Nat.lt_of_succ_le hj)
    have hexpand : φs k ⟨coeSeq 𝕜 f, hf_mem ⟨f, hfℱ⟩⟩ =
        coeSeq 𝕜 f (n k) * φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩ +
          ∑ j ∈ Finset.range (n k), coeSeq 𝕜 f j * φs k ⟨stdBasisVec 𝕜 j, he j⟩ := by
      rw [strongDual_apply_eq_sum_of_vanish he (φs k) hvan_succ, Finset.sum_range_succ, add_comm]
    have htail : ‖∑ j ∈ Finset.range (n k), coeSeq 𝕜 f j * φs k ⟨stdBasisVec 𝕜 j, he j⟩‖ ≤
        (∑ j ∈ Finset.range (n k), M j) * cumSum f (n k) := by
      calc ‖∑ j ∈ Finset.range (n k), coeSeq 𝕜 f j * φs k ⟨stdBasisVec 𝕜 j, he j⟩‖
          ≤ ∑ j ∈ Finset.range (n k), ‖coeSeq 𝕜 f j * φs k ⟨stdBasisVec 𝕜 j, he j⟩‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (n k), M j * seqVec f j := by
            apply Finset.sum_le_sum
            intro j _
            rw [norm_mul, coeSeq, RCLike.norm_ofReal, abs_of_nonneg (seqVec_nonneg f j), mul_comm]
            exact mul_le_mul_of_nonneg_right (hM j (φs k) (hφs_mem k)) (seqVec_nonneg f j)
        _ ≤ (∑ j ∈ Finset.range (n k), M j) * cumSum f (n k) :=
            sum_mul_seqVec_le hM_nonneg (n k)
    have hhead : ‖coeSeq 𝕜 f (n k) * φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖ =
        (((monoSeq f (n k) : ℝ) + 1) * ‖φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖) *
          cumSum f (n k) := by
      rw [norm_mul, coeSeq, RCLike.norm_ofReal, abs_of_nonneg (seqVec_nonneg f (n k)), seqVec]
      ring
    have hrev : ‖coeSeq 𝕜 f (n k) * φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖ -
        ‖∑ j ∈ Finset.range (n k), coeSeq 𝕜 f j * φs k ⟨stdBasisVec 𝕜 j, he j⟩‖ ≤
        ‖φs k ⟨coeSeq 𝕜 f, hf_mem ⟨f, hfℱ⟩⟩‖ := by
      rw [hexpand]
      have htri := norm_sub_le
        (coeSeq 𝕜 f (n k) * φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩ +
          ∑ j ∈ Finset.range (n k), coeSeq 𝕜 f j * φs k ⟨stdBasisVec 𝕜 j, he j⟩)
        (∑ j ∈ Finset.range (n k), coeSeq 𝕜 f j * φs k ⟨stdBasisVec 𝕜 j, he j⟩)
      simp only [add_sub_cancel_right] at htri
      linarith
    have hbig : (k : ℝ) + 1 ≤ ‖φs k ⟨coeSeq 𝕜 f, hf_mem ⟨f, hfℱ⟩⟩‖ := by
      have hcum : 1 ≤ cumSum f (n k) := one_le_cumSum f (n k)
      have hdiff : (k : ℝ) + 1 ≤
          ((monoSeq f (n k) : ℝ) + 1) * ‖φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖ -
            ∑ j ∈ Finset.range (n k), M j := by linarith
      have hdiff_nonneg : 0 ≤
          ((monoSeq f (n k) : ℝ) + 1) * ‖φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖ -
            ∑ j ∈ Finset.range (n k), M j := by
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hmul : (k : ℝ) + 1 ≤
          (((monoSeq f (n k) : ℝ) + 1) * ‖φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖ -
            ∑ j ∈ Finset.range (n k), M j) * cumSum f (n k) := by
        calc (k : ℝ) + 1 = ((k : ℝ) + 1) * 1 := (mul_one _).symm
          _ ≤ (((monoSeq f (n k) : ℝ) + 1) * ‖φs k ⟨stdBasisVec 𝕜 (n k), he (n k)⟩‖ -
                ∑ j ∈ Finset.range (n k), M j) * cumSum f (n k) :=
              mul_le_mul hdiff hcum zero_le_one hdiff_nonneg
      linarith
    have hleC : ‖φs k ⟨coeSeq 𝕜 f, hf_mem ⟨f, hfℱ⟩⟩‖ ≤ C := hC ⟨φs k, hφs_mem k, rfl⟩
    have hCK : C ≤ (K : ℝ) := Nat.le_ceil C
    have hKkR : (K : ℝ) < (k : ℝ) := by exact_mod_cast hKk
    linarith
  rcases hfin_supp with ⟨N, hN⟩
  let r : ℕ → ℝ := fun j ↦ 1 / (((N : ℝ) + 1) * (M j + 1))
  let U : Set E := ⋂ j ∈ Finset.range N, {y : E | ‖y.val j‖ < r j}
  have hU_nhds : U ∈ 𝓝 (0 : E) := by
    rw [Filter.biInter_finset_mem]
    intro j _
    have hr_pos : 0 < r j := by
      have := hM_nonneg j
      dsimp only [r]
      positivity
    have hcont : Continuous (fun y : E ↦ y.val j) :=
      (continuous_apply j).comp continuous_subtypeVal
    have hpre : (fun y : E ↦ y.val j) ⁻¹' Metric.ball (0 : 𝕜) (r j) ∈ 𝓝 (0 : E) := by
      have h0 := hcont.continuousAt (x := (0 : E))
      exact h0.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0 : 𝕜) hr_pos)
    convert hpre using 1
    ext y
    simp [Metric.mem_ball, dist_zero_right]
  refine ⟨U, hU_nhds, ?_⟩
  intro φ hφ
  rw [StrongDual.mem_polar_iff]
  intro y hy
  rw [strongDual_apply_eq_sum_of_vanish he φ (hN φ hφ) y]
  calc ‖∑ j ∈ Finset.range N, y.val j * φ ⟨stdBasisVec 𝕜 j, he j⟩‖
      ≤ ∑ j ∈ Finset.range N, ‖y.val j * φ ⟨stdBasisVec 𝕜 j, he j⟩‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range N, (1 / ((N : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hyj : ‖y.val j‖ < r j := by
          have := Set.mem_iInter₂.mp hy j hj
          exact this
        have hMj : 0 ≤ M j := hM_nonneg j
        have hφj : ‖φ ⟨stdBasisVec 𝕜 j, he j⟩‖ ≤ M j := hM j φ hφ
        rw [norm_mul]
        calc ‖y.val j‖ * ‖φ ⟨stdBasisVec 𝕜 j, he j⟩‖
            ≤ r j * M j := mul_le_mul hyj.le hφj (norm_nonneg _) (by dsimp [r]; positivity)
          _ ≤ 1 / ((N : ℝ) + 1) := by
              dsimp only [r]
              have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
              have hM1 : (0 : ℝ) < M j + 1 := by positivity
              rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (mul_pos hN1 hM1) hN1]
              nlinarith
    _ = (N : ℝ) / ((N : ℝ) + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith

end Helpers

/-- **Sánchez Ruiz–Saxon Theorem (1995)**: Over `𝕜` (`RCLike 𝕜`), there exists a metrizable,
infinite-dimensional, barrelled `𝕜`-submodule `E ⊆ (ℕ → 𝕜)` whose Hamel dimension equals the
bounding number `Cardinal.boundingNumber`. -/
theorem exists_metrizable_barrelledSpace_rank_eq_boundingNumber (𝕜 : Type u) [RCLike 𝕜] :
    ∃ E : Submodule 𝕜 (ℕ → 𝕜),
      TopologicalSpace.MetrizableSpace E ∧
      BarrelledSpace 𝕜 E ∧
      ¬ FiniteDimensional 𝕜 E ∧
      Module.rank 𝕜 E = Cardinal.lift.{u, 0} Cardinal.boundingNumber := by
  rcases Cardinal.exists_not_isEventuallyBoundedSeq_card_eq with ⟨ℱ, hℱ_unbdd, hℱ_card⟩
  let E : Submodule 𝕜 (ℕ → 𝕜) :=
    Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜) ∪ Set.range (fun f : ℱ ↦ coeSeq 𝕜 f.val))
  have he : ∀ n : ℕ, stdBasisVec 𝕜 n ∈ E := fun n ↦
    Submodule.subset_span (Or.inl ⟨n, rfl⟩)
  have hmet : TopologicalSpace.MetrizableSpace E := metrizableSpace_submodule_pi_nat E
  have hbar : BarrelledSpace 𝕜 E := barrelledSpace_span_unbounded hℱ_unbdd
  have hrank_ge : Cardinal.lift.{u, 0} Cardinal.boundingNumber ≤ Module.rank 𝕜 E :=
    lift_boundingNumber_le_rank_of_barrelled he
  have hrank_le : Module.rank 𝕜 E ≤ Cardinal.lift.{u, 0} Cardinal.boundingNumber := by
    have h1 : Module.rank 𝕜 E ≤
        #(Set.range (stdBasisVec 𝕜) ∪ Set.range (fun f : ℱ ↦ coeSeq 𝕜 f.val) : Set (ℕ → 𝕜)) :=
      rank_span_le _
    have h2 : #(Set.range (stdBasisVec 𝕜) ∪ Set.range (fun f : ℱ ↦ coeSeq 𝕜 f.val) : Set (ℕ → 𝕜)) ≤
        #(Set.range (stdBasisVec 𝕜)) + #(Set.range (fun f : ℱ ↦ coeSeq 𝕜 f.val)) :=
      Cardinal.mk_union_le _ _
    have h3 : #(Set.range (stdBasisVec 𝕜)) ≤ Cardinal.lift.{u, 0} Cardinal.aleph0 := by
      have hr : Cardinal.lift.{0, u} #(Set.range (stdBasisVec 𝕜)) ≤ Cardinal.lift.{u, 0} #ℕ :=
        Cardinal.mk_range_le_lift
      simpa using hr
    have h4 : #(Set.range (fun f : ℱ ↦ coeSeq 𝕜 f.val)) ≤
        Cardinal.lift.{u, 0} Cardinal.boundingNumber := by
      have hr : Cardinal.lift.{0, u} #(Set.range (fun f : ℱ ↦ coeSeq 𝕜 f.val)) ≤
          Cardinal.lift.{u, 0} #ℱ :=
        Cardinal.mk_range_le_lift
      simpa [hℱ_card] using hr
    have haleph : Cardinal.aleph0 ≤ Cardinal.boundingNumber :=
      (Cardinal.aleph0_le_aleph 1).trans Cardinal.aleph_one_le_boundingNumber
    have haleph_lift : Cardinal.lift.{u, 0} Cardinal.aleph0 ≤
        Cardinal.lift.{u, 0} Cardinal.boundingNumber :=
      Cardinal.lift_le.mpr haleph
    have hinf : Cardinal.aleph0.{u} ≤ Cardinal.lift.{u, 0} Cardinal.boundingNumber := by
      simpa using haleph_lift
    calc Module.rank 𝕜 E
        ≤ #(Set.range (stdBasisVec 𝕜)) + #(Set.range (fun f : ℱ ↦ coeSeq 𝕜 f.val)) := h1.trans h2
      _ ≤ Cardinal.lift.{u, 0} Cardinal.boundingNumber +
            Cardinal.lift.{u, 0} Cardinal.boundingNumber :=
          add_le_add (h3.trans haleph_lift) h4
      _ = Cardinal.lift.{u, 0} Cardinal.boundingNumber :=
          Cardinal.add_eq_self hinf
  have hrank : Module.rank 𝕜 E = Cardinal.lift.{u, 0} Cardinal.boundingNumber :=
    le_antisymm hrank_le hrank_ge
  have hinf : ¬ FiniteDimensional 𝕜 E := by
    intro hfin
    have hlt := Module.rank_lt_aleph0 (R := 𝕜) (M := E)
    rw [hrank] at hlt
    have haleph : Cardinal.aleph0 ≤ Cardinal.boundingNumber :=
      (Cardinal.aleph0_le_aleph 1).trans Cardinal.aleph_one_le_boundingNumber
    have hle : Cardinal.aleph0.{u} ≤ Cardinal.lift.{u, 0} Cardinal.boundingNumber := by
      simpa using (Cardinal.lift_le.{u, 0}.mpr haleph)
    exact not_lt_of_ge hle hlt
  exact ⟨E, hmet, hbar, hinf, hrank⟩

/-- Abstract existence form of the Sánchez Ruiz–Saxon theorem: over `𝕜` (`RCLike 𝕜`), there
exists a Hausdorff, metrizable, locally convex, barrelled, infinite-dimensional topological
vector space `E : Type u` over `𝕜` with Hamel dimension equal to the bounding number. -/
theorem exists_locallyConvex_metrizable_barrelledSpace_rank_eq_boundingNumber
    (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module 𝕜 E) (_ : Module ℝ E)
      (_ : IsScalarTower ℝ 𝕜 E) (_ : TopologicalSpace E),
      IsTopologicalAddGroup E ∧
      ContinuousSMul 𝕜 E ∧
      LocallyConvexSpace ℝ E ∧
      T2Space E ∧
      TopologicalSpace.MetrizableSpace E ∧
      BarrelledSpace 𝕜 E ∧
      ¬ FiniteDimensional 𝕜 E ∧
      Module.rank 𝕜 E = Cardinal.lift.{u, 0} Cardinal.boundingNumber := by
  rcases exists_metrizable_barrelledSpace_rank_eq_boundingNumber 𝕜 with
    ⟨E, hmet, hbar, hinf, hrank⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, locallyConvexSpace_real_submodule_pi_nat E, inferInstance,
    hmet, hbar, hinf, hrank⟩

private lemma rank_finiteSupport_pi_nat (𝕜 : Type u) [RCLike 𝕜] :
    Module.rank 𝕜 (Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜))) = Cardinal.aleph0.{u} := by
  rw [rank_span linearIndependent_stdBasisVec]
  have hinj : Function.Injective (stdBasisVec 𝕜) := linearIndependent_stdBasisVec.injective
  have heq : ℕ ≃ Set.range (stdBasisVec 𝕜) := Equiv.ofInjective (stdBasisVec 𝕜) hinj
  simpa using (Cardinal.lift_mk_eq'.mpr ⟨heq⟩).symm

private lemma not_barrelled_finiteSupport_pi_nat (𝕜 : Type u) [RCLike 𝕜] :
    ¬ BarrelledSpace 𝕜 (Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜))) := by
  let E : Submodule 𝕜 (ℕ → 𝕜) := Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜))
  have he : ∀ n : ℕ, stdBasisVec 𝕜 n ∈ E := fun n ↦ Submodule.subset_span ⟨n, rfl⟩
  intro hbar
  let φ : ℕ → StrongDual 𝕜 E := fun n ↦ coordFunctional E n (((n : ℝ) + 1 : ℝ) : 𝕜)
  let H : Set (StrongDual 𝕜 E) := Set.range φ
  have hpt : ∀ y : E, BddAbove ((fun f : StrongDual 𝕜 E ↦ ‖f y‖) '' H) := by
    intro y
    have hy : y.val ∈ Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜)) := y.property
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
    rcases hy with ⟨c, hc⟩
    have hzero : ∀ n ∉ c.support, y.val n = 0 := by
      intro n hn
      rw [← hc]
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec]
      apply Finset.sum_eq_zero
      intro j hj
      have hjn : j ≠ n := fun h ↦ hn (h ▸ hj)
      simp [Pi.single_eq_of_ne (Ne.symm hjn)]
    refine ⟨∑ j ∈ c.support, ‖φ j y‖, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    by_cases hn : n ∈ c.support
    · exact Finset.single_le_sum (f := fun j ↦ ‖φ j y‖) (fun j _ ↦ norm_nonneg _) hn
    · dsimp only [φ]
      rw [coordFunctional_apply, hzero n hn, mul_zero, norm_zero]
      exact Finset.sum_nonneg (fun j _ ↦ norm_nonneg _)
  have := locallyConvexSpace_real_submodule_pi_nat E
  have hpol := (barrelledSpace_iff_polar_of_pointwise_bddAbove (𝕜 := 𝕜) (E := E)).mp
    hbar H hpt
  rcases hpol with ⟨U, hU, hHU⟩
  rcases exists_nat_pos_subset_of_mem_nhds_zero hU with ⟨N, δ, hδ, hsub⟩
  let y : E := ((2 : ℝ) : 𝕜) • ⟨stdBasisVec 𝕜 N, he N⟩
  have hyU : y ∈ U := by
    apply hsub
    intro j hj
    change ‖((2 : ℝ) : 𝕜) * stdBasisVec 𝕜 N j‖ < δ
    rw [stdBasisVec, Pi.single_eq_of_ne (ne_of_lt hj), mul_zero, norm_zero]
    exact hδ
  have hle1 : ‖φ N y‖ ≤ 1 := (StrongDual.mem_polar_iff 𝕜 U).mp (hHU ⟨N, rfl⟩) y hyU
  have hcalc : ‖φ N y‖ = 2 * ((N : ℝ) + 1) := by
    dsimp only [φ]
    rw [coordFunctional_apply]
    change ‖(((N : ℝ) + 1 : ℝ) : 𝕜) * (((2 : ℝ) : 𝕜) * stdBasisVec 𝕜 N N)‖ = 2 * ((N : ℝ) + 1)
    rw [stdBasisVec, Pi.single_eq_same, mul_one, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos (by positivity), abs_of_pos two_pos, mul_comm]
  rw [hcalc] at hle1
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- Sharpness counterexample: the countable-dimensional subspace of finitely supported sequences
in `ℕ → 𝕜` is metrizable and infinite-dimensional of Hamel dimension `ℵ₀`, yet fails to be
barrelled. -/
theorem not_barrelledSpace_finiteSupport_pi_nat (𝕜 : Type u) [RCLike 𝕜] :
    let E : Submodule 𝕜 (ℕ → 𝕜) := Submodule.span 𝕜 (Set.range (fun n : ℕ ↦ Pi.single n (1 : 𝕜)))
    TopologicalSpace.MetrizableSpace E ∧
    ¬ FiniteDimensional 𝕜 E ∧
    Module.rank 𝕜 E = Cardinal.aleph0.{u} ∧
    ¬ BarrelledSpace 𝕜 E := by
  dsimp only
  have hmet : TopologicalSpace.MetrizableSpace
      (Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜))) :=
    metrizableSpace_submodule_pi_nat _
  have hrank : Module.rank 𝕜 (Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜))) =
      Cardinal.aleph0.{u} :=
    rank_finiteSupport_pi_nat 𝕜
  have hinf : ¬ FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜))) := by
    intro hfin
    have hlt := Module.rank_lt_aleph0 (R := 𝕜)
      (M := Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜)))
    rw [hrank] at hlt
    exact lt_irrefl _ hlt
  have hnot_bar : ¬ BarrelledSpace 𝕜 (Submodule.span 𝕜 (Set.range (stdBasisVec 𝕜))) :=
    not_barrelled_finiteSupport_pi_nat 𝕜
  exact ⟨hmet, hinf, hrank, hnot_bar⟩

end NormedSpace
