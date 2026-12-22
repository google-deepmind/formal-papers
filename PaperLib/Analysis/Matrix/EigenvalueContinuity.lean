/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity of Matrix Eigenvalues and Persistence of Simple Spectrum

This module establishes the continuity of matrix eigenvalues (Horn and Johnson, *Matrix Analysis*,
2nd ed., Theorem 2.4.9.2 and Theorem D.2) for finite square matrices over `ℂ` and `ℝ`, together
with persistence of simple spectrum, local constancy of the real eigenvalue count at real matrices
with simple complex spectrum, and stability balls in the `ℓ²` operator norm `Matrix.l2OpNorm`.

## Main declarations

- `Matrix.eventually_rel_roots_charpoly_of_tendsto`,
  `Matrix.eventually_rel_roots_charpoly_real_of_tendsto`:
  bijective multiset matching of characteristic roots within `ε` under matrix convergence.
- `Matrix.eventually_countP_roots_charpoly_mem_ball_of_tendsto`,
  `Matrix.eventually_countP_roots_charpoly_real_mem_ball_of_tendsto`:
  exact conservation of algebraic multiplicity inside separated open discs around distinct roots.
- `Matrix.nodup_roots_charpoly_iff_card_toFinset`,
  `Matrix.nodup_roots_charpoly_real_iff_card_toFinset`,
  `Matrix.card_roots_charpoly_eq_countP_im_eq_zero`:
  cardinality characterizations of simple spectrum and real root counting via complexified roots.
- `Matrix.eventually_nodup_roots_charpoly_of_nodup`, `Matrix.isOpen_setOf_nodup_roots_charpoly`,
  `Matrix.eventually_nodup_roots_charpoly_real_of_nodup`,
  `Matrix.isOpen_setOf_nodup_roots_charpoly_real`:
  persistence of simple spectrum and openness of simple-spectrum matrices.
- `Matrix.eventually_countP_im_eq_zero_roots_charpoly_real_eq_of_nodup`,
  `Matrix.eventually_card_real_roots_eq_of_nodup`:
  local constancy of the number of real eigenvalues at real matrices with simple complex spectrum.
- `Matrix.exists_pos_l2_opNorm_ball_subset_nhds`,
  `Matrix.exists_pos_l2_opNorm_ball_nodup_roots_charpoly`,
  `Matrix.exists_pos_l2_opNorm_ball_nodup_roots_charpoly_real`:
  `ℓ²` operator-norm ball neighborhoods preserving simple spectrum and real eigenvalue count.
- `Matrix.exists_simple_spectrum_persistence_witness_fin_two`,
  `Matrix.exists_root_collision_witness_fin_two`:
  `2 × 2` witnesses for simple-spectrum persistence and eigenvalue-collision discontinuity.

## References

* Fernando De Terán, Froilán M. Dopico, *Generic real Jordan canonical forms*, arXiv:2601.15033
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Polynomial Topology

namespace Matrix

/-! ### Eigenvalue Continuity via Multiset Matching and Separated Discs -/

section ContinuityOfEigenvalues

private lemma continuous_map_ofReal {ι : Type*} :
    Continuous (fun A : Matrix ι ι ℝ ↦ A.map (algebraMap ℝ ℂ)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

/-- **Continuity of eigenvalues (complex multiset matching)**: if `M x → M₀` entrywise in
`Matrix ι ι ℂ`, then eventually the characteristic root multisets of `M₀` and `M x` are
related bijectively with paired roots within `ε`. -/
theorem eventually_rel_roots_charpoly_of_tendsto {ι B : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter B} {M : B → Matrix ι ι ℂ} {M₀ : Matrix ι ι ℂ}
    (hM : Tendsto M l (𝓝 M₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, M₀.charpoly.roots.Rel (fun z w ↦ ‖z - w‖ < ε) (M x).charpoly.roots := by
  have hF : ∀ i ≤ Fintype.card ι,
      ContinuousAt (fun A : Matrix ι ι ℂ ↦ A.charpoly.coeff i) M₀ :=
    fun i _ ↦ (Matrix.continuous_charpoly_coeff i).continuousAt
  have hdeg : ∀ᶠ A : Matrix ι ι ℂ in 𝓝 M₀, A.charpoly.degree = (Fintype.card ι : ℕ) :=
    Eventually.of_forall fun A ↦ by
      rw [Polynomial.degree_eq_natDegree A.charpoly_monic.ne_zero, charpoly_natDegree_eq_dim]
  exact hM.eventually (Polynomial.eventually_rel_roots_norm_sub_lt hF hdeg hε)

/-- **Continuity of eigenvalues for real matrices**: if `M x → M₀` entrywise in `Matrix ι ι ℝ`,
then eventually the complexified characteristic root multisets match within `ε`. -/
theorem eventually_rel_roots_charpoly_real_of_tendsto {ι B : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter B} {M : B → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    (hM : Tendsto M l (𝓝 M₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l,
      (M₀.map (algebraMap ℝ ℂ)).charpoly.roots.Rel (fun z w ↦ ‖z - w‖ < ε)
        ((M x).map (algebraMap ℝ ℂ)).charpoly.roots :=
  eventually_rel_roots_charpoly_of_tendsto
    ((continuous_map_ofReal.tendsto M₀).comp hM) hε

/-- **Separated-disc multiplicity preservation (complex)**: if `2 * ε ≤ ‖z - w‖` for all
distinct characteristic roots `z ≠ w` of `M₀ : Matrix ι ι ℂ` and `M x → M₀`, then eventually every
open disc `ball z ε` contains `M₀.charpoly.rootMultiplicity z` roots of `(M x).charpoly` counted
with multiplicity, and every root of `(M x).charpoly` lies within `ε` of some root of `M₀`. -/
theorem eventually_countP_roots_charpoly_mem_ball_of_tendsto {ι B : Type*} [Fintype ι]
    [DecidableEq ι] {l : Filter B} {M : B → Matrix ι ι ℂ}
    {M₀ : Matrix ι ι ℂ} (hM : Tendsto M l (𝓝 M₀)) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ z ∈ M₀.charpoly.roots, ∀ w ∈ M₀.charpoly.roots, z ≠ w → 2 * ε ≤ ‖z - w‖) :
    ∀ᶠ x in l,
      (∀ z ∈ M₀.charpoly.roots,
        @Multiset.countP ℂ (· ∈ ball z ε) (Classical.decPred _) (M x).charpoly.roots =
          M₀.charpoly.rootMultiplicity z) ∧
      ∀ w ∈ (M x).charpoly.roots, ∃ z ∈ M₀.charpoly.roots, ‖w - z‖ < ε := by
  classical
  filter_upwards [eventually_rel_roots_charpoly_of_tendsto hM hε] with x hx
  exact (Polynomial.rel_roots_iff_countP_roots_mem_ball hsep).mp hx

/-- **Separated-disc multiplicity preservation (real)**: if `2 * ε ≤ ‖z - w‖` for all distinct
complex characteristic roots of `M₀ : Matrix ι ι ℝ` and `M x → M₀`, then eventually each disc
`ball z ε` preserves the complex algebraic multiplicity and captures every perturbed root. -/
theorem eventually_countP_roots_charpoly_real_mem_ball_of_tendsto {ι B : Type*} [Fintype ι]
    [DecidableEq ι] {l : Filter B} {M : B → Matrix ι ι ℝ}
    {M₀ : Matrix ι ι ℝ} (hM : Tendsto M l (𝓝 M₀)) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ z ∈ (M₀.map (algebraMap ℝ ℂ)).charpoly.roots,
      ∀ w ∈ (M₀.map (algebraMap ℝ ℂ)).charpoly.roots, z ≠ w → 2 * ε ≤ ‖z - w‖) :
    ∀ᶠ x in l,
      (∀ z ∈ (M₀.map (algebraMap ℝ ℂ)).charpoly.roots,
        @Multiset.countP ℂ (· ∈ ball z ε) (Classical.decPred _)
          ((M x).map (algebraMap ℝ ℂ)).charpoly.roots =
          (M₀.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity z) ∧
      ∀ w ∈ ((M x).map (algebraMap ℝ ℂ)).charpoly.roots,
        ∃ z ∈ (M₀.map (algebraMap ℝ ℂ)).charpoly.roots, ‖w - z‖ < ε :=
  eventually_countP_roots_charpoly_mem_ball_of_tendsto
    ((continuous_map_ofReal.tendsto M₀).comp hM) hε hsep

end ContinuityOfEigenvalues

/-! ### Simple Spectrum Characterization and Real-Root Counting -/

section SimpleSpectrumAndRealCount

/-- A complex matrix `M : Matrix ι ι ℂ` has duplicate-free characteristic root multiset if and only
if the finite set of distinct roots of `M.charpoly` has cardinality `Fintype.card ι`. -/
theorem nodup_roots_charpoly_iff_card_toFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    M.charpoly.roots.Nodup ↔
      (@Multiset.toFinset ℂ (Classical.decEq ℂ) M.charpoly.roots).card = Fintype.card ι := by
  classical
  have hcard : M.charpoly.roots.card = Fintype.card ι := by
    rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  rw [← hcard]
  constructor
  · intro h
    rw [Multiset.toFinset_card_of_nodup h]
  · intro h
    exact Multiset.dedup_eq_self.mp (Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) h.symm.le)

/-- A real matrix `M : Matrix ι ι ℝ` has duplicate-free complex characteristic root multiset if and
only if `(M.map (algebraMap ℝ ℂ)).charpoly.roots.toFinset` has cardinality `Fintype.card ι`. -/
theorem nodup_roots_charpoly_real_iff_card_toFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup ↔
      (@Multiset.toFinset ℂ (Classical.decEq ℂ)
        (M.map (algebraMap ℝ ℂ)).charpoly.roots).card = Fintype.card ι :=
  nodup_roots_charpoly_iff_card_toFinset (M.map (algebraMap ℝ ℂ))

private lemma rootMultiplicity_map_ofReal (p : ℝ[X]) (r : ℝ) :
    (p.map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) = p.rootMultiplicity r := by
  by_cases hp : p = 0
  · subst hp; simp
  have hpC : p.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hp
  refine Nat.le_antisymm ?_ ?_
  · rw [Polynomial.le_rootMultiplicity_iff hp]
    have hdvd : (X - C (r : ℂ)) ^ (p.map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) ∣
        p.map (algebraMap ℝ ℂ) := Polynomial.pow_rootMultiplicity_dvd _ _
    have hmonic : ((X - C r) ^ (p.map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ)).Monic :=
      (Polynomial.monic_X_sub_C r).pow _
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmonic]
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    rw [Polynomial.map_modByMonic _ hmonic, Polynomial.map_zero,
      Polynomial.modByMonic_eq_zero_iff_dvd (hmonic.map _)]
    simpa [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hdvd
  · rw [Polynomial.le_rootMultiplicity_iff hpC]
    simpa [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using
      Polynomial.map_dvd (algebraMap ℝ ℂ) (Polynomial.pow_rootMultiplicity_dvd p r)

/-- For any real matrix `M : Matrix ι ι ℝ`, the number of real eigenvalues (counted with algebraic
multiplicity in `M.charpoly.roots`) equals the count of roots `z` of
`(M.map (algebraMap ℝ ℂ)).charpoly` satisfying `z.im = 0`. -/
theorem card_roots_charpoly_eq_countP_im_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    M.charpoly.roots.card =
      @Multiset.countP ℂ (fun z : ℂ ↦ z.im = 0) (Classical.decPred _)
        (M.map (algebraMap ℝ ℂ)).charpoly.roots := by
  classical
  have hmult :
      M.charpoly.roots.map (algebraMap ℝ ℂ) =
        ((M.map (algebraMap ℝ ℂ)).charpoly.roots.filter (fun z : ℂ ↦ z.im = 0)) := by
    ext z
    by_cases him : z.im = 0
    · have hz : (algebraMap ℝ ℂ) z.re = z := Complex.ext rfl him.symm
      rw [← hz, Multiset.count_map_eq_count' _ _ (algebraMap ℝ ℂ).injective, Multiset.count_filter,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by simp : ((algebraMap ℝ ℂ) z.re).im = 0) h),
        Polynomial.count_roots, Polynomial.count_roots, Matrix.charpoly_map]
      exact (rootMultiplicity_map_ofReal M.charpoly z.re).symm
    · have hnotin : z ∉ M.charpoly.roots.map (algebraMap ℝ ℂ) := by
        intro h
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp h
        exact him (Complex.ofReal_im r)
      rw [Multiset.count_eq_zero.mpr hnotin, Multiset.count_filter,
        ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
  calc
    M.charpoly.roots.card = (M.charpoly.roots.map (algebraMap ℝ ℂ)).card :=
      (Multiset.card_map _ _).symm
    _ = ((M.map (algebraMap ℝ ℂ)).charpoly.roots.filter (fun z : ℂ ↦ z.im = 0)).card := by
      rw [hmult]
    _ = @Multiset.countP ℂ (fun z : ℂ ↦ z.im = 0) (Classical.decPred _)
          (M.map (algebraMap ℝ ℂ)).charpoly.roots :=
      (Multiset.countP_eq_card_filter _ _).symm

end SimpleSpectrumAndRealCount

/-! ### Openness of Simple Spectrum and Local Constancy of Real Eigenvalue Count -/

section OpennessAndLocalConstancy

private lemma exists_pos_sep_roots (s : Finset ℂ) :
    ∃ ε > 0, ∀ z ∈ s, ∀ w ∈ s, z ≠ w → 2 * ε < ‖z - w‖ := by
  classical
  let pairs := (s.product s).filter (fun p : ℂ × ℂ ↦ p.1 ≠ p.2)
  by_cases hne : pairs.Nonempty
  · let m : ℝ := pairs.inf' hne (fun p ↦ ‖p.1 - p.2‖)
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      rintro ⟨z, w⟩ hp
      have hzw : z ≠ w := (Finset.mem_filter.mp hp).2
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    refine ⟨m / 3, by linarith, fun z hz w hw hzw ↦ ?_⟩
    have hm_le : m ≤ ‖z - w‖ :=
      Finset.inf'_le (b := (z, w)) (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, hzw⟩)
    linarith
  · refine ⟨1, zero_lt_one, fun z hz w hw hzw ↦ ?_⟩
    exact False.elim (hne ⟨(z, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, hzw⟩⟩)

private lemma roots_charpoly_real_star_mem_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (z : ℂ) :
    star z ∈ (M.map (algebraMap ℝ ℂ)).charpoly.roots ↔
      z ∈ (M.map (algebraMap ℝ ℂ)).charpoly.roots := by
  rw [Matrix.charpoly_map]
  have hne : M.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    (M.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  simp only [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap,
    Polynomial.aeval_def]
  have hconj : Polynomial.eval₂ (algebraMap ℝ ℂ) (star z) M.charpoly =
      starRingEnd ℂ (Polynomial.eval₂ (algebraMap ℝ ℂ) z M.charpoly) := by
    rw [Complex.star_def, Polynomial.hom_eval₂ M.charpoly (algebraMap ℝ ℂ) (starRingEnd ℂ) z]
    congr 1
    ext r
    simp
  constructor
  · intro h
    rw [hconj, map_eq_zero] at h
    exact h
  · intro h
    rw [hconj, h, map_zero]

/-- If `M x → M₀` entrywise in `Matrix ι ι ℂ` and `M₀` has simple characteristic roots, then
eventually `(M x).charpoly` has simple characteristic roots. -/
theorem eventually_nodup_roots_charpoly_of_nodup {ι B : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter B} {M : B → Matrix ι ι ℂ} {M₀ : Matrix ι ι ℂ}
    (hM : Tendsto M l (𝓝 M₀)) (hM₀ : M₀.charpoly.roots.Nodup) :
    ∀ᶠ x in l, (M x).charpoly.roots.Nodup := by
  classical
  obtain ⟨ε, hε, hsep⟩ := exists_pos_sep_roots M₀.charpoly.roots.toFinset
  have hsep' : ∀ z ∈ M₀.charpoly.roots, ∀ w ∈ M₀.charpoly.roots, z ≠ w → 2 * ε ≤ ‖z - w‖ :=
    fun z hz w hw hzw ↦ (hsep z (Multiset.mem_toFinset.mpr hz) w
      (Multiset.mem_toFinset.mpr hw) hzw).le
  filter_upwards [eventually_countP_roots_charpoly_mem_ball_of_tendsto hM hε hsep'] with x
    ⟨hcount, hmem⟩
  refine Multiset.nodup_iff_count_le_one.mpr fun w ↦ ?_
  by_cases hw : w ∈ (M x).charpoly.roots
  · obtain ⟨z, hz, hwz⟩ := hmem w hw
    have hmult : M₀.charpoly.rootMultiplicity z = 1 := by
      rw [← Polynomial.count_roots]
      exact le_antisymm (Multiset.nodup_iff_count_le_one.mp hM₀ z) (Multiset.count_pos.mpr hz)
    have hcnt : (M x).charpoly.roots.count w ≤
        (M x).charpoly.roots.countP (· ∈ ball z ε) := by
      rw [Multiset.countP_eq_card_filter,
        ← Multiset.card_replicate ((M x).charpoly.roots.count w) w]
      exact Multiset.card_le_card (Multiset.le_iff_count.mpr fun y ↦ by
        by_cases hy : y = w
        · subst hy
          have hball : dist y z < ε := by simpa [dist_eq_norm] using hwz
          simp [hball]
        · have hy' : w ≠ y := Ne.symm hy
          simp [Multiset.count_replicate, hy'])
    have hcz := hcount z hz
    rw [hmult] at hcz
    linarith
  · simp [Multiset.count_eq_zero.mpr hw]

/-- The set of complex `ι × ι` matrices with simple characteristic roots is open. -/
theorem isOpen_setOf_nodup_roots_charpoly (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsOpen {M : Matrix ι ι ℂ | M.charpoly.roots.Nodup} :=
  isOpen_iff_mem_nhds.mpr fun _ hM₀ ↦
    eventually_nodup_roots_charpoly_of_nodup tendsto_id hM₀

/-- If `M x → M₀` entrywise in `Matrix ι ι ℝ` and `(M₀.map (algebraMap ℝ ℂ)).charpoly` has simple
roots, then eventually `(M x).map (algebraMap ℝ ℂ)` has simple characteristic roots. -/
theorem eventually_nodup_roots_charpoly_real_of_nodup {ι B : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter B} {M : B → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hM₀ : (M₀.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup) :
    ∀ᶠ x in l, ((M x).map (algebraMap ℝ ℂ)).charpoly.roots.Nodup :=
  eventually_nodup_roots_charpoly_of_nodup ((continuous_map_ofReal.tendsto M₀).comp hM) hM₀

/-- The set of real `ι × ι` matrices whose complexified characteristic polynomial has simple roots
is open in `Matrix ι ι ℝ`. -/
theorem isOpen_setOf_nodup_roots_charpoly_real (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsOpen {M : Matrix ι ι ℝ | (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup} :=
  (isOpen_setOf_nodup_roots_charpoly ι).preimage continuous_map_ofReal

/-- **Local constancy of real-root count under simple complex spectrum**: if `M x → M₀` entrywise
in `Matrix ι ι ℝ` and `M₀` has simple complex characteristic roots, then eventually the count of
complex eigenvalues of `M x` with zero imaginary part equals that of `M₀`. -/
theorem eventually_countP_im_eq_zero_roots_charpoly_real_eq_of_nodup {ι B : Type*} [Fintype ι]
    [DecidableEq ι] {l : Filter B} {M : B → Matrix ι ι ℝ}
    {M₀ : Matrix ι ι ℝ} (hM : Tendsto M l (𝓝 M₀))
    (hM₀ : (M₀.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup) :
    ∀ᶠ x in l,
      @Multiset.countP ℂ (fun z : ℂ ↦ z.im = 0) (Classical.decPred _)
        ((M x).map (algebraMap ℝ ℂ)).charpoly.roots =
      @Multiset.countP ℂ (fun z : ℂ ↦ z.im = 0) (Classical.decPred _)
        (M₀.map (algebraMap ℝ ℂ)).charpoly.roots := by
  classical
  let f₀ := (M₀.map (algebraMap ℝ ℂ)).charpoly
  obtain ⟨ε, hε, hsep⟩ := exists_pos_sep_roots f₀.roots.toFinset
  have hsep' : ∀ z ∈ f₀.roots, ∀ w ∈ f₀.roots, z ≠ w → 2 * ε ≤ ‖z - w‖ :=
    fun z hz w hw hzw ↦ (hsep z (Multiset.mem_toFinset.mpr hz) w
      (Multiset.mem_toFinset.mpr hw) hzw).le
  filter_upwards [eventually_countP_roots_charpoly_real_mem_ball_of_tendsto hM hε hsep',
    eventually_nodup_roots_charpoly_real_of_nodup hM hM₀] with x ⟨hcount, hmem⟩ hx_nodup
  let fx := ((M x).map (algebraMap ℝ ℂ)).charpoly
  let R₀ : Finset ℂ := f₀.roots.toFinset.filter (fun z : ℂ ↦ z.im = 0)
  let Rx : Finset ℂ := fx.roots.toFinset.filter (fun w : ℂ ↦ w.im = 0)
  have hR₀_count : f₀.roots.countP (fun z : ℂ ↦ z.im = 0) = R₀.card := by
    rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_card_of_nodup
      (hM₀.filter (fun z : ℂ ↦ z.im = 0))]
    congr 1
    dsimp only [R₀]
    ext z
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_filter]
    rfl
  have hRx_count : fx.roots.countP (fun w : ℂ ↦ w.im = 0) = Rx.card := by
    rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_card_of_nodup
      (hx_nodup.filter (fun w : ℂ ↦ w.im = 0))]
    congr 1
    dsimp only [Rx]
    ext w
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_filter]
    rfl
  change @Multiset.countP ℂ (fun z : ℂ ↦ z.im = 0) (Classical.decPred _) fx.roots =
    @Multiset.countP ℂ (fun z : ℂ ↦ z.im = 0) (Classical.decPred _) f₀.roots
  rw [hR₀_count, hRx_count]
  have huniq (z : ℂ) (hz : z ∈ f₀.roots) :
      ∃! w : ℂ, w ∈ fx.roots ∧ ‖w - z‖ < ε := by
    have hcnt : fx.roots.countP (· ∈ ball z ε) = 1 := by
      rw [hcount z hz, ← Polynomial.count_roots]
      exact le_antisymm (Multiset.nodup_iff_count_le_one.mp hM₀ z) (Multiset.count_pos.mpr hz)
    have hcard_flt : (fx.roots.filter (· ∈ ball z ε)).card = 1 := by
      simpa [Multiset.countP_eq_card_filter] using hcnt
    obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hcard_flt
    have hw_mem : w ∈ fx.roots.filter (· ∈ ball z ε) := by rw [hw]; simp
    rw [Multiset.mem_filter, mem_ball, dist_eq_norm] at hw_mem
    refine ⟨w, hw_mem, fun w' hw' ↦ ?_⟩
    have hw'_mem : w' ∈ fx.roots.filter (· ∈ ball z ε) :=
      Multiset.mem_filter.mpr ⟨hw'.1, by simpa [mem_ball, dist_eq_norm] using hw'.2⟩
    rw [hw, Multiset.mem_singleton] at hw'_mem
    exact hw'_mem
  refine (Finset.card_bij (fun z hz ↦ Classical.choose (huniq z
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1))) ?_ ?_ ?_).symm
  · intro z hz
    have hz_roots : z ∈ f₀.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
    have hz_im : z.im = 0 := (Finset.mem_filter.mp hz).2
    have hw_spec := Classical.choose_spec (huniq z hz_roots)
    let w := Classical.choose (huniq z hz_roots)
    change w ∈ Rx
    have hstar_mem : star w ∈ fx.roots := (roots_charpoly_real_star_mem_iff (M x) w).mpr hw_spec.1.1
    have hstar_z : star z = z := Complex.conj_eq_iff_im.mpr hz_im
    have hstar_dist : ‖star w - z‖ < ε := by
      calc ‖star w - z‖ = ‖star w - star z‖ := by rw [hstar_z]
        _ = ‖star (w - z)‖ := by rw [← star_sub]
        _ = ‖w - z‖ := norm_star _
        _ < ε := hw_spec.1.2
    have hw_star : star w = w := hw_spec.2 (star w) ⟨hstar_mem, hstar_dist⟩
    have hw_im : w.im = 0 := Complex.conj_eq_iff_im.mp hw_star
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hw_spec.1.1, hw_im⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have hz₁_roots : z₁ ∈ f₀.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz₁).1
    have hz₂_roots : z₂ ∈ f₀.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz₂).1
    have hw₁ := (Classical.choose_spec (huniq z₁ hz₁_roots)).1.2
    have hw₂ := (Classical.choose_spec (huniq z₂ hz₂_roots)).1.2
    dsimp only at heq
    rw [heq] at hw₁
    by_contra hne
    have h2ε := hsep z₁ (Multiset.mem_toFinset.mpr hz₁_roots) z₂
      (Multiset.mem_toFinset.mpr hz₂_roots) hne
    have htri : ‖z₁ - z₂‖ ≤ ‖Classical.choose (huniq z₂ hz₂_roots) - z₁‖ +
        ‖Classical.choose (huniq z₂ hz₂_roots) - z₂‖ := by
      have := norm_sub_le (z₁ - Classical.choose (huniq z₂ hz₂_roots))
        (z₂ - Classical.choose (huniq z₂ hz₂_roots))
      rw [norm_sub_rev z₁ _, norm_sub_rev z₂ _] at this
      simpa [sub_sub_sub_cancel_right] using this
    linarith
  · intro w hw
    have hw_roots : w ∈ fx.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hw).1
    have hw_im : w.im = 0 := (Finset.mem_filter.mp hw).2
    obtain ⟨z, hz, hwz⟩ := hmem w hw_roots
    have hstar_z_mem : star z ∈ f₀.roots := (roots_charpoly_real_star_mem_iff M₀ z).mpr hz
    have hstar_w : star w = w := Complex.conj_eq_iff_im.mpr hw_im
    have hstar_dist : ‖w - star z‖ < ε := by
      calc ‖w - star z‖ = ‖star w - star z‖ := by rw [hstar_w]
        _ = ‖star (w - z)‖ := by rw [← star_sub]
        _ = ‖w - z‖ := norm_star _
        _ < ε := hwz
    have hz_eq_star : z = star z := by
      by_contra hne
      have h2ε := hsep z (Multiset.mem_toFinset.mpr hz) (star z)
        (Multiset.mem_toFinset.mpr hstar_z_mem) hne
      have htri : ‖z - star z‖ ≤ ‖w - z‖ + ‖w - star z‖ := by
        have := norm_sub_le (w - star z) (w - z)
        simpa [sub_sub_sub_cancel_left, add_comm] using this
      linarith
    have hz_im : z.im = 0 := Complex.conj_eq_iff_im.mp hz_eq_star.symm
    refine ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz, hz_im⟩, ?_⟩
    exact ((Classical.choose_spec (huniq z hz)).2 w ⟨hw_roots, hwz⟩).symm

/-- **Local constancy of the real eigenvalue count**: if `M x → M₀` in `Matrix ι ι ℝ` and
`(M₀.map (algebraMap ℝ ℂ)).charpoly` has simple roots, then eventually
`(M x).charpoly.roots.card = M₀.charpoly.roots.card`. -/
theorem eventually_card_real_roots_eq_of_nodup {ι B : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter B} {M : B → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hM₀ : (M₀.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup) :
    ∀ᶠ x in l, (M x).charpoly.roots.card = M₀.charpoly.roots.card := by
  filter_upwards [eventually_countP_im_eq_zero_roots_charpoly_real_eq_of_nodup hM hM₀] with x hx
  rw [card_roots_charpoly_eq_countP_im_eq_zero, card_roots_charpoly_eq_countP_im_eq_zero, hx]

end OpennessAndLocalConstancy

/-! ### Operator-Norm Stability Balls -/

section OperatorNormBalls

/-- Every neighborhood `U ∈ 𝓝 M₀` of `M₀ : Matrix ι ι 𝕜` in the entrywise topology contains an
open `Matrix.l2OpNorm`-ball `{M | Matrix.l2OpNorm (M - M₀) < ε}` for some `ε > 0`. -/
theorem exists_pos_l2_opNorm_ball_subset_nhds {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {M₀ : Matrix ι ι 𝕜} {U : Set (Matrix ι ι 𝕜)} (hU : U ∈ 𝓝 M₀) :
    ∃ ε > 0, ∀ M : Matrix ι ι 𝕜, Matrix.l2OpNorm (M - M₀) < ε → M ∈ U := by
  let U' : Set (ι → ι → 𝕜) := U
  have hev : U' ∈ @nhds (ι → ι → 𝕜) Pi.topologicalSpace (fun i j ↦ M₀ i j) := hU
  rw [nhds_pi, Filter.mem_pi'] at hev
  obtain ⟨I, t, hI, hsub⟩ := hev
  have hpi : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧
      ∀ v : ι → 𝕜, (∀ j : ι, ‖v j - M₀ i j‖ < δ) → v ∈ t i := by
    intro i
    have hIi : t i ∈ 𝓝 (fun j ↦ M₀ i j) := hI i
    rw [nhds_pi, Filter.mem_pi'] at hIi
    obtain ⟨J, u, hJ, hsubJ⟩ := hIi
    have hball : ∀ j : ι, ∃ r > 0, Metric.ball (M₀ i j) r ⊆ u j :=
      fun j ↦ Metric.mem_nhds_iff.mp (hJ j)
    choose r hr hsubr using hball
    let δ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨i⟩) r
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hr j
    refine ⟨δ, hδ_pos, fun v hv ↦ hsubJ fun j _ ↦ hsubr j ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le (hv j) (Finset.inf'_le (b := j) r (Finset.mem_univ j))
  by_cases hne : Nonempty ι
  · choose δ hδ hδ_sub using hpi
    obtain ⟨i₀⟩ := hne
    let ε : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ δ
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ i
    refine ⟨ε, hε_pos, fun M hM ↦ hsub fun i _ ↦ hδ_sub i (M i) fun j ↦ ?_⟩
    have hnorm := Matrix.norm_entry_le_l2OpNorm (M - M₀) i j
    have hle : ε ≤ δ i := Finset.inf'_le (b := i) δ (Finset.mem_univ i)
    have hsub_ij : (M - M₀) i j = M i j - M₀ i j := rfl
    rw [hsub_ij] at hnorm
    linarith
  · refine ⟨1, zero_lt_one, fun M _ ↦ hsub fun i _ ↦ False.elim (hne ⟨i⟩)⟩

/-- Any complex matrix `M₀ : Matrix ι ι ℂ` with simple characteristic roots admits an `ε > 0`
such that every `M` with `Matrix.l2OpNorm (M - M₀) < ε` also has simple characteristic roots. -/
theorem exists_pos_l2_opNorm_ball_nodup_roots_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ : Matrix ι ι ℂ} (hM₀ : M₀.charpoly.roots.Nodup) :
    ∃ ε > 0, ∀ M : Matrix ι ι ℂ, Matrix.l2OpNorm (M - M₀) < ε → M.charpoly.roots.Nodup :=
  exists_pos_l2_opNorm_ball_subset_nhds
    ((isOpen_setOf_nodup_roots_charpoly ι).mem_nhds hM₀)

/-- Any real matrix `M₀ : Matrix ι ι ℝ` with simple complex characteristic roots admits an `ε > 0`
such that every `M : Matrix ι ι ℝ` with `Matrix.l2OpNorm (M - M₀) < ε` has simple complex
characteristic roots and the exact same number of real eigenvalues as `M₀`. -/
theorem exists_pos_l2_opNorm_ball_nodup_roots_charpoly_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ : Matrix ι ι ℝ} (hM₀ : (M₀.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup) :
    ∃ ε > 0, ∀ M : Matrix ι ι ℝ, Matrix.l2OpNorm (M - M₀) < ε →
      (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup ∧
      M.charpoly.roots.card = M₀.charpoly.roots.card := by
  have hmem : {M : Matrix ι ι ℝ | (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup ∧
      M.charpoly.roots.card = M₀.charpoly.roots.card} ∈ 𝓝 M₀ :=
    Filter.Eventually.and
      ((isOpen_setOf_nodup_roots_charpoly_real ι).mem_nhds hM₀)
      (eventually_card_real_roots_eq_of_nodup tendsto_id hM₀)
  exact exists_pos_l2_opNorm_ball_subset_nhds hmem

end OperatorNormBalls

/-! ### Low-Dimensional Persistence and Eigenvalue-Collision Witnesses -/

section Witnesses

private lemma charpoly_of_two_by_two (a b c d : ℝ) :
    (Matrix.of ![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      X ^ 2 - C (a + d) * X + C (a * d - b * c) := by
  rw [Matrix.charpoly_fin_two]
  simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]

/-- Simple-spectrum persistence witness on `Fin 2`: the non-symmetric upper-triangular matrix
`M₀ = Matrix.of ![![1, 1], ![0, -1]]` has simple complex eigenvalues and `2` real eigenvalues, and
this persists on an open `Matrix.l2OpNorm`-ball around `M₀`. -/
theorem exists_simple_spectrum_persistence_witness_fin_two :
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, -1]]
    M₀ ≠ M₀ᵀ ∧
    (M₀.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup ∧
    M₀.charpoly.roots.card = 2 ∧
    ∃ ε > 0, ∀ M : Matrix (Fin 2) (Fin 2) ℝ, Matrix.l2OpNorm (M - M₀) < ε →
      (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup ∧ M.charpoly.roots.card = 2 := by
  dsimp only
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, -1]]
  have hchar : M₀.charpoly = (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) := by
    rw [show M₀ = Matrix.of ![![1, 1], ![0, -1]] from rfl, charpoly_of_two_by_two]
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero]
    ring
  have hroots_real : M₀.charpoly.roots = ({1, -1} : Multiset ℝ) := by
    rw [hchar, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hroots_complex : (M₀.map (algebraMap ℝ ℂ)).charpoly.roots = ({1, -1} : Multiset ℂ) := by
    rw [Matrix.charpoly_map, hchar]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap, Complex.ofReal_one, Complex.ofReal_neg]
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hnodup : (M₀.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup := by
    rw [hroots_complex, Multiset.nodup_iff_count_le_one]
    intro z
    by_cases hz1 : z = 1
    · subst hz1; simp [show (1 : ℂ) ≠ -1 by norm_num]
    · by_cases hzm : z = -1
      · subst hzm; simp [show (-1 : ℂ) ≠ 1 by norm_num]
      · simp [hz1, hzm]
  have hcard : M₀.charpoly.roots.card = 2 := by
    rw [hroots_real]
    rfl
  obtain ⟨ε, hε, hball⟩ := exists_pos_l2_opNorm_ball_nodup_roots_charpoly_real hnodup
  refine ⟨?_, hnodup, hcard, ε, hε, fun M hM ↦ ?_⟩
  · intro hsym
    have h01 := congrFun (congrFun hsym 0) 1
    simp at h01
  · obtain ⟨hnodup_M, hcard_M⟩ := hball M hM
    exact ⟨hnodup_M, hcard_M.trans hcard⟩

/-- Eigenvalue-collision sharpness witness on `Fin 2`: both `A m` (with `2` distinct real
eigenvalues) and `B m` (with `0` real eigenvalues and `2` distinct purely imaginary eigenvalues)
converge to `A₀ = Matrix.of ![![0, 1], ![0, 0]] ≠ 0`, whose characteristic polynomial `X ^ 2` has a
repeated root `0`. -/
theorem exists_root_collision_witness_fin_two :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦ Matrix.of ![![0, 1], ![((m : ℝ) + 1)⁻¹, 0]]
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦ Matrix.of ![![0, 1], ![-((m : ℝ) + 1)⁻¹, 0]]
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    A₀ ≠ 0 ∧
    Tendsto A atTop (𝓝 A₀) ∧
    Tendsto B atTop (𝓝 A₀) ∧
    (∀ m : ℕ, ((A m).map (algebraMap ℝ ℂ)).charpoly.roots.Nodup ∧
      (A m).charpoly.roots.card = 2) ∧
    (∀ m : ℕ, ((B m).map (algebraMap ℝ ℂ)).charpoly.roots.Nodup ∧
      (B m).charpoly.roots.card = 0) ∧
    ¬ ((A₀.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup) ∧
    A₀.charpoly.roots.card = 2 := by
  dsimp only
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦ Matrix.of ![![0, 1], ![((m : ℝ) + 1)⁻¹, 0]]
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦ Matrix.of ![![0, 1], ![-((m : ℝ) + 1)⁻¹, 0]]
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have htend_inv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hA_tend : Tendsto A atTop (𝓝 A₀) := by
    have h : Tendsto (fun m i j ↦ A m i j) atTop
        (@nhds (Fin 2 → Fin 2 → ℝ) Pi.topologicalSpace fun i j ↦ A₀ i j) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      fin_cases i <;> fin_cases j <;> simp [A, A₀, htend_inv]
    exact h
  have hB_tend : Tendsto B atTop (𝓝 A₀) := by
    have h : Tendsto (fun m i j ↦ B m i j) atTop
        (@nhds (Fin 2 → Fin 2 → ℝ) Pi.topologicalSpace fun i j ↦ A₀ i j) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      fin_cases i <;> fin_cases j
      · simp [B, A₀]
      · simp [B, A₀]
      · simpa [B, A₀] using htend_inv.neg
      · simp [B, A₀]
    exact h
  have hA_prop (m : ℕ) :
      ((A m).map (algebraMap ℝ ℂ)).charpoly.roots.Nodup ∧ (A m).charpoly.roots.card = 2 := by
    let r : ℝ := Real.sqrt ((m : ℝ) + 1)⁻¹
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hm_pos
    have hr_sq : r ^ 2 = ((m : ℝ) + 1)⁻¹ := Real.sq_sqrt hm_pos.le
    have hchar : (A m).charpoly = (X - C r) * (X - C (-r)) := by
      rw [show A m = Matrix.of ![![0, 1], ![((m : ℝ) + 1)⁻¹, 0]] from rfl, charpoly_of_two_by_two]
      simp only [zero_add, zero_mul, one_mul, zero_sub, map_neg, map_zero, ← hr_sq, map_pow]
      ring
    have hroots_r : (A m).charpoly.roots = ({r, -r} : Multiset ℝ) := by
      rw [hchar, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        roots_X_sub_C, roots_X_sub_C]
      rfl
    have hroots_c : ((A m).map (algebraMap ℝ ℂ)).charpoly.roots =
        ({(r : ℂ), -(r : ℂ)} : Multiset ℂ) := by
      rw [Matrix.charpoly_map, hchar]
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Complex.coe_algebraMap, Complex.ofReal_neg]
      rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        roots_X_sub_C, roots_X_sub_C]
      rfl
    have hne : (r : ℂ) ≠ -(r : ℂ) := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    refine ⟨?_, ?_⟩
    · rw [hroots_c, Multiset.nodup_iff_count_le_one]
      intro z
      by_cases hz1 : z = (r : ℂ)
      · subst hz1; simp [hne]
      · by_cases hz2 : z = -(r : ℂ)
        · subst hz2; simp [hne.symm]
        · simp [hz1, hz2]
    · rw [hroots_r]; rfl
  have hB_prop (m : ℕ) :
      ((B m).map (algebraMap ℝ ℂ)).charpoly.roots.Nodup ∧ (B m).charpoly.roots.card = 0 := by
    let r : ℝ := Real.sqrt ((m : ℝ) + 1)⁻¹
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hm_pos
    have hr_sq : r ^ 2 = ((m : ℝ) + 1)⁻¹ := Real.sq_sqrt hm_pos.le
    have hchar : (B m).charpoly = X ^ 2 + C (((m : ℝ) + 1)⁻¹) := by
      rw [show B m = Matrix.of ![![0, 1], ![-((m : ℝ) + 1)⁻¹, 0]] from rfl, charpoly_of_two_by_two]
      simp only [zero_add, zero_mul, one_mul, mul_neg, sub_neg_eq_add, map_zero]
      ring
    have hroots_r : (B m).charpoly.roots = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      have hne : (B m).charpoly ≠ 0 := (B m).charpoly_monic.ne_zero
      have hev := (Polynomial.mem_roots hne).mp hx
      rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hev
      nlinarith [sq_nonneg x]
    have hchar_c : ((B m).map (algebraMap ℝ ℂ)).charpoly =
        (X - C ((r : ℂ) * Complex.I)) * (X - C (-((r : ℂ) * Complex.I))) := by
      rw [Matrix.charpoly_map, hchar, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Complex.coe_algebraMap, ← hr_sq, Complex.ofReal_pow]
      have hmul : (X - C ((r : ℂ) * Complex.I)) * (X - C (-((r : ℂ) * Complex.I))) =
          X ^ 2 - C (((r : ℂ) * Complex.I) ^ 2) := by
        simp only [C_neg, map_pow, map_mul]
        ring
      rw [hmul, mul_pow, Complex.I_sq]
      simp only [mul_neg, mul_one, map_neg]
      ring
    have hroots_c : ((B m).map (algebraMap ℝ ℂ)).charpoly.roots =
        ({(r : ℂ) * Complex.I, -((r : ℂ) * Complex.I)} : Multiset ℂ) := by
      rw [hchar_c, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        roots_X_sub_C, roots_X_sub_C]
      rfl
    have hne : (r : ℂ) * Complex.I ≠ -((r : ℂ) * Complex.I) := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      linarith
    refine ⟨?_, ?_⟩
    · rw [hroots_c, Multiset.nodup_iff_count_le_one]
      intro z
      by_cases hz1 : z = (r : ℂ) * Complex.I
      · subst hz1; simp [hne]
      · by_cases hz2 : z = -((r : ℂ) * Complex.I)
        · subst hz2; simp [hne.symm]
        · simp [hz1, hz2]
    · rw [hroots_r]; rfl
  have hA₀_char : A₀.charpoly = X ^ 2 := by
    rw [show A₀ = Matrix.of ![![0, 1], ![0, 0]] from rfl, charpoly_of_two_by_two]
    simp
  have hA₀_roots_r : A₀.charpoly.roots = ({0, 0} : Multiset ℝ) := by
    rw [hA₀_char, roots_pow, roots_X]
    rfl
  have hA₀_roots_c : (A₀.map (algebraMap ℝ ℂ)).charpoly.roots = ({0, 0} : Multiset ℂ) := by
    rw [Matrix.charpoly_map, hA₀_char, Polynomial.map_pow, Polynomial.map_X, roots_pow, roots_X]
    rfl
  refine ⟨?_, hA_tend, hB_tend, hA_prop, hB_prop, ?_, ?_⟩
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp at h01
  · intro hnodup
    rw [hA₀_roots_c] at hnodup
    have hle := Multiset.nodup_iff_count_le_one.mp hnodup 0
    simp at hle
  · rw [hA₀_roots_r]; rfl

end Witnesses

end Matrix
