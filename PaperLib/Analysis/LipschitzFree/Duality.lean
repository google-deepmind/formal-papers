module

public import PaperLib.Analysis.Normed.DiameterTwo.Basic
public import PaperLib.Analysis.LipschitzFree.CompactMap

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Molecules, Basepoint Invariance, and Separable Obstructions for Lipschitz-Free Spaces

This module extends `PaperLib.Analysis.LipschitzFree` with elementary molecules
`LipschitzFree.molecule`, canonical basepoint-change linear isometric equivalences, the finite
molecular convex-hull theorem on finite Dirac spans, and the separable obstruction showing that
Lipschitz-free spaces over nontrivial separable metric spaces fail both `HasADLD2P` and the
perfect Daugavet property.

## Main declarations

* `LipZeroMap.le_norm_of_mul_dist_le`, `LipZeroMap.norm_distSubSMul_one_eq_one`,
  `LipZeroMap.nontrivial_iff`, `LipZeroMap.shiftEquiv`: pointed Lipschitz lower bounds,
  distance-functional unit norm, nontriviality characterization, and basepoint-shift isometry.
* `LipschitzFree.molecule`, `LipschitzFree.molecule_def`, `LipschitzFree.coe_molecule_apply`,
  `LipschitzFree.dualEquiv_symm_molecule`, `LipschitzFree.molecule_self`,
  `LipschitzFree.molecule_symm`, `LipschitzFree.norm_molecule_le_one`,
  `LipschitzFree.norm_molecule_eq_one`, `LipschitzFree.sub_dirac_eq_dist_smul_molecule`,
  `LipschitzFree.dense_span_range_dirac`, `LipschitzFree.nontrivial_lipschitzFree_iff`:
  elementary molecules and Dirac-span density in `LipschitzFree M o`.
* `LipschitzFree.basepointEquiv`, `LipschitzFree.basepointEquiv_apply`,
  `LipschitzFree.basepointEquiv_symm_eq`, `LipschitzFree.basepointEquiv_dirac`,
  `LipschitzFree.basepointEquiv_molecule`: basepoint-change linear isometric equivalences.
* `LipschitzFree.mem_convexHull_molecules_of_mem_span_norm_le_one`: unit-ball elements in the
  linear span of Dirac functionals lie in the convex hull of elementary molecules.
* `LipschitzFree.exists_unique_norming_of_separableSpace`,
  `NormedSpace.not_hasADLD2P_lipschitzFree_of_separableSpace`,
  `NormedSpace.not_hasPerfectDaugavetProperty_lipschitzFree_of_separableSpace`,
  `NormedSpace.not_hasADLD2P_lipschitzFree_real`,
  `NormedSpace.not_hasPerfectDaugavetProperty_lipschitzFree_real`,
  `NormedSpace.hasPerfectDaugavetProperty_lipschitzFree_punit`: separable obstruction to
  attaining diametral local diameter-two and perfect Daugavet properties, concrete witness on `ℝ`,
  and subsingleton base case on `PUnit`.

## References

* Jaan Kristjan Kaasik, *A note on attaining diameter two properties in Lipschitz-free spaces*,
  arXiv:2604.05569 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

section LipZeroExtras

namespace LipZeroMap

/-- Lower bound for `‖f‖` from a single pair `(p, q)` with `0 < dist p q`. -/
theorem le_norm_of_mul_dist_le {M : Type*} [PseudoMetricSpace M] {o : M}
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {f : LipZeroMap M o X} {p q : M} {C : ℝ}
    (hpq : 0 < dist p q) (hC : C * dist p q ≤ ‖f p - f q‖) : C ≤ ‖f‖ := by
  rw [norm_def]
  exact le_lipschitzSeminorm_of_mul_dist_le f.isLipschitz hpq (by simpa [dist_eq_norm] using hC)

/-- On a nontrivial metric space, the unit-step pointed distance functional
`LipZeroMap.distSubSMul q (1 : ℝ)` has Lipschitz norm equal to `1`. -/
theorem norm_distSubSMul_one_eq_one {M : Type*} [MetricSpace M] [Nontrivial M] (o q : M) :
    ‖distSubSMul (o := o) q (1 : ℝ)‖ = 1 := by
  refine le_antisymm (by simpa using norm_distSubSMul_le (o := o) q (1 : ℝ)) ?_
  obtain ⟨p, hpq⟩ := exists_ne q
  have hpq_pos : 0 < dist p q := dist_pos.mpr hpq
  refine le_norm_of_mul_dist_le hpq_pos ?_
  simp [distSubSMul_apply, Real.norm_eq_abs, abs_of_pos hpq_pos]

/-- On a metric space `M`, `LipZeroMap M o ℝ` is nontrivial if and only if `M` is nontrivial. -/
theorem nontrivial_iff {M : Type*} [MetricSpace M] (o : M) :
    Nontrivial (LipZeroMap M o ℝ) ↔ Nontrivial M := by
  constructor
  · rintro ⟨⟨f, g, hfg⟩⟩
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    apply hfg
    ext x
    have hx : x = o := Subsingleton.elim x o
    simp [hx]
  · intro hM
    refine ⟨⟨distSubSMul (o := o) o (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have hnorm := congrArg norm h
    rw [norm_distSubSMul_one_eq_one o o, norm_zero] at hnorm
    exact one_ne_zero hnorm

section ShiftEquiv

variable {M : Type*} [PseudoMetricSpace M]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Canonical real linear isometric equivalence between pointed Lipschitz spaces at different
basepoints, sending `f : LipZeroMap M o₁ X` to `x ↦ f x - f o₀` in `LipZeroMap M o₀ X`. -/
noncomputable def shiftEquiv (o₀ o₁ : M) :
    LipZeroMap M o₁ X ≃ₗᵢ[ℝ] LipZeroMap M o₀ X where
  toFun f := mkOfIsLipschitz (fun x ↦ f x - f o₀)
    (f.isLipschitz.sub (isLipschitz_const _)) (sub_self _)
  invFun g := mkOfIsLipschitz (fun x ↦ g x - g o₁)
    (g.isLipschitz.sub (isLipschitz_const _)) (sub_self _)
  left_inv f := ext fun x ↦ by simp
  right_inv g := ext fun x ↦ by simp
  map_add' f g := ext fun x ↦ by simp [sub_eq_add_neg]; abel
  map_smul' c f := ext fun x ↦ by simp [smul_sub]
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · refine (norm_le_iff (norm_nonneg f)).mpr fun x y ↦ ?_
      change ‖(f x - f o₀) - (f y - f o₀)‖ ≤ ‖f‖ * dist x y
      rw [sub_sub_sub_cancel_right]
      exact f.norm_sub_apply_le x y
    · refine (norm_le_iff (norm_nonneg _)).mpr fun x y ↦ ?_
      let g : LipZeroMap M o₀ X := mkOfIsLipschitz (fun z ↦ f z - f o₀)
        (f.isLipschitz.sub (isLipschitz_const _)) (sub_self _)
      have h := g.norm_sub_apply_le x y
      change ‖(f x - f o₀) - (f y - f o₀)‖ ≤ ‖g‖ * dist x y at h
      rw [sub_sub_sub_cancel_right] at h
      exact h

/-- Evaluation formula for `LipZeroMap.shiftEquiv`: `shiftEquiv o₀ o₁ f x = f x - f o₀`. -/
@[simp, grind =]
theorem shiftEquiv_apply (o₀ o₁ : M) (f : LipZeroMap M o₁ X) (x : M) :
    shiftEquiv o₀ o₁ f x = f x - f o₀ :=
  rfl

/-- Evaluation formula for `(LipZeroMap.shiftEquiv o₀ o₁).symm`:
`(shiftEquiv o₀ o₁).symm g x = g x - g o₁`. -/
@[simp, grind =]
theorem shiftEquiv_symm_apply (o₀ o₁ : M) (g : LipZeroMap M o₀ X) (x : M) :
    (shiftEquiv o₀ o₁).symm g x = g x - g o₁ :=
  rfl

/-- Symmetry identity `(LipZeroMap.shiftEquiv o₀ o₁).symm = LipZeroMap.shiftEquiv o₁ o₀`. -/
theorem shiftEquiv_symm_eq (o₀ o₁ : M) :
    (shiftEquiv o₀ o₁ : LipZeroMap M o₁ X ≃ₗᵢ[ℝ] LipZeroMap M o₀ X).symm = shiftEquiv o₁ o₀ :=
  rfl

end ShiftEquiv

end LipZeroMap

end LipZeroExtras

section MoleculesAndDensity

namespace LipschitzFree

variable {M : Type*} [PseudoMetricSpace M]

/-- Elementary molecule `(dist p q)⁻¹ • (dirac o p - dirac o q)` in `LipschitzFree M o`.
When `dist p q = 0` (in particular when `p = q`), Lean's totalized inverse `0⁻¹ = 0` makes
`molecule o p q = 0`. -/
noncomputable def molecule (o p q : M) : LipschitzFree M o :=
  (dist p q)⁻¹ • (dirac o p - dirac o q)

/-- Definitional unfolding of `LipschitzFree.molecule`. -/
theorem molecule_def (o p q : M) :
    molecule o p q = (dist p q)⁻¹ • (dirac o p - dirac o q) :=
  rfl

/-- Evaluation of `molecule o p q` against a scalar pointed Lipschitz function
`f : LipZeroMap M o ℝ`. -/
@[simp, grind =]
theorem coe_molecule_apply (o p q : M) (f : LipZeroMap M o ℝ) :
    ((molecule o p q : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f =
      (dist p q)⁻¹ * (f p - f q) := by
  rw [molecule_def]
  simp only [Submodule.coe_smul, Submodule.coe_sub, smul_apply, sub_apply, coe_dirac_apply,
    smul_eq_mul]

/-- Pairing `(dualEquiv M o).symm f` with an elementary molecule `molecule o p q` gives
`(dist p q)⁻¹ * (f p - f q)`. -/
@[simp]
theorem dualEquiv_symm_molecule (o : M) (f : LipZeroMap M o ℝ) (p q : M) :
    (dualEquiv M o).symm f (molecule o p q) = (dist p q)⁻¹ * (f p - f q) := by
  rw [dualEquiv_symm_eq_eval, coe_molecule_apply]

/-- Self-molecule vanishes: `molecule o p p = 0`. -/
@[simp, grind =]
theorem molecule_self (o p : M) : molecule o p p = 0 := by
  simp [molecule_def]

/-- Antisymmetry of elementary molecules: `molecule o p q = -molecule o q p`. -/
theorem molecule_symm (o p q : M) : molecule o p q = -molecule o q p := by
  rw [molecule_def, molecule_def, dist_comm q p, ← neg_sub (dirac o q) (dirac o p), smul_neg]

/-- Every elementary molecule has norm at most `1`. -/
theorem norm_molecule_le_one (o p q : M) : ‖molecule o p q‖ ≤ 1 := by
  rw [molecule_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg dist_nonneg,
    ← dist_eq_norm, dist_dirac]
  rcases eq_or_ne (dist p q) 0 with hd | hd
  · simp [hd]
  · rw [inv_mul_cancel₀ hd]

/-- On a metric space `M`, every molecule `molecule o p q` with `p ≠ q` has norm `1`. -/
theorem norm_molecule_eq_one {N : Type*} [MetricSpace N] (o : N) {p q : N} (hpq : p ≠ q) :
    ‖molecule o p q‖ = 1 := by
  rw [molecule_def]
  exact norm_molecule (dist_ne_zero.mpr hpq)

/-- Expressing a Dirac difference in terms of an elementary molecule:
`dirac o p - dirac o q = dist p q • molecule o p q`. -/
theorem sub_dirac_eq_dist_smul_molecule (o p q : M) :
    dirac o p - dirac o q = dist p q • molecule o p q := by
  rcases eq_or_ne (dist p q) 0 with hd | hd
  · have hnorm : ‖dirac o p - dirac o q‖ = 0 := by
      rw [← dist_eq_norm, dist_dirac, hd]
    rw [norm_eq_zero.mp hnorm, hd, zero_smul]
  · rw [molecule_def, smul_smul, mul_inv_cancel₀ hd, one_smul]

/-- The linear span of `Set.range (dirac o)` is norm-dense in `LipschitzFree M o`. -/
theorem dense_span_range_dirac (o : M) :
    Dense (Submodule.span ℝ (Set.range (dirac o)) : Set (LipschitzFree M o)) := by
  have hsub : Set.range (finsuppDirac o) ⊆
      (Submodule.span ℝ (Set.range (dirac o)) : Set (LipschitzFree M o)) := by
    rintro _ ⟨c, rfl⟩
    refine Finsupp.induction c (by simp) (fun x a f _ _ ih ↦ ?_)
    rw [map_add, finsuppDirac_single]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)) ih
  exact (denseRange_finsuppDirac o).mono hsub

/-- On a metric space `M`, `LipschitzFree M o` is nontrivial if and only if `M` is nontrivial. -/
theorem nontrivial_lipschitzFree_iff {N : Type*} [MetricSpace N] (o : N) :
    Nontrivial (LipschitzFree N o) ↔ Nontrivial N := by
  constructor
  · rintro ⟨⟨μ, ν, hμν⟩⟩
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    apply hμν
    ext f
    have hf0 : f = 0 := LipZeroMap.ext fun x ↦ by
      have hx : x = o := Subsingleton.elim x o
      simp [hx]
    simp [hf0]
  · intro hN
    obtain ⟨p, q, hpq⟩ := exists_pair_ne N
    refine ⟨⟨molecule o p q, 0, fun h ↦ ?_⟩⟩
    have hnorm := congrArg norm h
    rw [norm_molecule_eq_one o hpq, norm_zero] at hnorm
    exact one_ne_zero hnorm

end LipschitzFree

end MoleculesAndDensity

section BasepointInvariance

namespace LipschitzFree

variable {M : Type*} [PseudoMetricSpace M]

/-- Canonical continuous linear basepoint-change map `LipschitzFree M o₀ →L[ℝ] LipschitzFree M o₁`
obtained by linearizing `x ↦ dirac o₁ x - dirac o₁ o₀`. -/
noncomputable def basepointMap (o₀ o₁ : M) :
    LipschitzFree M o₀ →L[ℝ] LipschitzFree M o₁ :=
  lift (LipZeroMap.mkOfIsLipschitz (fun x ↦ dirac o₁ x - dirac o₁ o₀)
    (Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦ by
      rw [one_mul, dist_sub_right, dist_dirac]⟩)
    (sub_self _))

/-- Action of `LipschitzFree.basepointMap` on Dirac elements. -/
@[simp]
theorem basepointMap_dirac (o₀ o₁ x : M) :
    basepointMap o₀ o₁ (dirac o₀ x) = dirac o₁ x - dirac o₁ o₀ :=
  lift_dirac _ x

/-- Operator norm bound `‖basepointMap o₀ o₁‖ ≤ 1`. -/
theorem norm_basepointMap_le_one (o₀ o₁ : M) :
    ‖basepointMap o₀ o₁‖ ≤ 1 := by
  rw [basepointMap, norm_lift]
  refine (LipZeroMap.norm_le_iff zero_le_one).mpr fun x y ↦ ?_
  simp only [LipZeroMap.coe_mkOfIsLipschitz, one_mul, sub_sub_sub_cancel_right,
    ← dist_eq_norm, dist_dirac]
  exact le_rfl

/-- Composition of forward and backward `LipschitzFree.basepointMap` equals the identity. -/
theorem basepointMap_comp (o₀ o₁ : M) :
    (basepointMap o₁ o₀).comp (basepointMap o₀ o₁) =
      ContinuousLinearMap.id ℝ (LipschitzFree M o₀) := by
  refine ext_dirac fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    basepointMap_dirac, map_sub, dirac_basepoint]
  abel

/-- Canonical real linear isometric equivalence between Lipschitz-free spaces with different
basepoints `o₀` and `o₁` over the same pseudometric space `M`. -/
noncomputable def basepointEquiv (o₀ o₁ : M) :
    LipschitzFree M o₀ ≃ₗᵢ[ℝ] LipschitzFree M o₁ where
  toLinearMap := (basepointMap o₀ o₁).toLinearMap
  invFun := basepointMap o₁ o₀
  left_inv μ := DFunLike.congr_fun (basepointMap_comp o₀ o₁) μ
  right_inv ν := DFunLike.congr_fun (basepointMap_comp o₁ o₀) ν
  norm_map' μ := by
    refine le_antisymm ?_ ?_
    · calc ‖basepointMap o₀ o₁ μ‖
        _ ≤ ‖basepointMap o₀ o₁‖ * ‖μ‖ := (basepointMap o₀ o₁).le_opNorm μ
        _ ≤ 1 * ‖μ‖ := mul_le_mul_of_nonneg_right (norm_basepointMap_le_one o₀ o₁) (norm_nonneg μ)
        _ = ‖μ‖ := one_mul _
    · calc ‖μ‖
        _ = ‖basepointMap o₁ o₀ (basepointMap o₀ o₁ μ)‖ := by
            rw [← ContinuousLinearMap.comp_apply, basepointMap_comp,
              ContinuousLinearMap.id_apply]
        _ ≤ ‖basepointMap o₁ o₀‖ * ‖basepointMap o₀ o₁ μ‖ :=
            (basepointMap o₁ o₀).le_opNorm _
        _ ≤ 1 * ‖basepointMap o₀ o₁ μ‖ :=
            mul_le_mul_of_nonneg_right (norm_basepointMap_le_one o₁ o₀) (norm_nonneg _)
        _ = ‖basepointMap o₀ o₁ μ‖ := one_mul _

/-- Evaluation compatibility for `LipschitzFree.basepointEquiv`:
`(basepointEquiv o₀ o₁ μ : StrongDual ℝ (LipZeroMap M o₁ ℝ)) f =
  (μ : StrongDual ℝ (LipZeroMap M o₀ ℝ)) (LipZeroMap.shiftEquiv o₀ o₁ f)`. -/
@[simp, grind =]
theorem basepointEquiv_apply (o₀ o₁ : M) (μ : LipschitzFree M o₀) (f : LipZeroMap M o₁ ℝ) :
    ((basepointEquiv o₀ o₁ μ : LipschitzFree M o₁) : StrongDual ℝ (LipZeroMap M o₁ ℝ)) f =
      (μ : StrongDual ℝ (LipZeroMap M o₀ ℝ)) (LipZeroMap.shiftEquiv o₀ o₁ f) := by
  let S : StrongDual ℝ (LipschitzFree M o₀) :=
    ((dualEquiv M o₁).symm f).comp (basepointMap o₀ o₁)
  let T : StrongDual ℝ (LipschitzFree M o₀) :=
    (dualEquiv M o₀).symm (LipZeroMap.shiftEquiv o₀ o₁ f)
  have hST : S = T := ext_dirac fun x ↦ by
    simp only [S, T, ContinuousLinearMap.comp_apply, basepointMap_dirac, map_sub,
      dualEquiv_symm_dirac, LipZeroMap.shiftEquiv_apply]
  have hval := DFunLike.congr_fun hST μ
  have hS : S μ = (dualEquiv M o₁).symm f (basepointEquiv o₀ o₁ μ) := rfl
  have hT : T μ = (dualEquiv M o₀).symm (LipZeroMap.shiftEquiv o₀ o₁ f) μ := rfl
  rw [hS, hT, dualEquiv_symm_eq_eval, dualEquiv_symm_eq_eval] at hval
  exact hval

/-- Symmetry identity `(LipschitzFree.basepointEquiv o₀ o₁).symm = basepointEquiv o₁ o₀`. -/
theorem basepointEquiv_symm_eq (o₀ o₁ : M) :
    (basepointEquiv o₀ o₁).symm = basepointEquiv o₁ o₀ := by
  refine LinearIsometryEquiv.ext fun ν ↦ ?_
  exact (basepointEquiv o₀ o₁).symm_apply_eq.mpr
    (DFunLike.congr_fun (basepointMap_comp o₁ o₀) ν).symm

/-- Action of `LipschitzFree.basepointEquiv` on Dirac elements: `basepointEquiv o₀ o₁` maps
`dirac o₀ x` to `dirac o₁ x - dirac o₁ o₀`. -/
@[simp, grind =]
theorem basepointEquiv_dirac (o₀ o₁ x : M) :
    basepointEquiv o₀ o₁ (dirac o₀ x) = dirac o₁ x - dirac o₁ o₀ :=
  basepointMap_dirac o₀ o₁ x

/-- `LipschitzFree.basepointEquiv` preserves elementary molecules:
`basepointEquiv o₀ o₁ (molecule o₀ p q) = molecule o₁ p q`. -/
@[simp, grind =]
theorem basepointEquiv_molecule (o₀ o₁ p q : M) :
    basepointEquiv o₀ o₁ (molecule o₀ p q) = molecule o₁ p q := by
  ext f
  simp only [basepointEquiv_apply, coe_molecule_apply, LipZeroMap.shiftEquiv_apply,
    sub_sub_sub_cancel_right]

end LipschitzFree

end BasepointInvariance

section ConvexHullMolecules

namespace LipschitzFree

/-- Every element in the linear span of Dirac functionals of norm at most `1` on a nontrivial
metric space belongs to the convex hull of the elementary molecules. -/
theorem mem_convexHull_molecules_of_mem_span_norm_le_one {M : Type*} [MetricSpace M]
    [Nontrivial M] (o : M) {μ : LipschitzFree M o}
    (hμ_span : μ ∈ Submodule.span ℝ (Set.range (dirac o)))
    (hμ_norm : ‖μ‖ ≤ 1) :
    μ ∈ convexHull ℝ { m : LipschitzFree M o | ∃ p q : M, p ≠ q ∧ m = molecule o p q } := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hμ_span
  obtain ⟨p₁, hp₁⟩ := exists_ne o
  let F : Finset M := insert o (insert p₁ c.support)
  let s : Set M := F
  have hoF : o ∈ F := Finset.mem_insert_self _ _
  have hp₁F : p₁ ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hos : o ∈ s := hoF
  have hp₁s : p₁ ∈ s := hp₁F
  have hc_sub : c.support ⊆ F :=
    Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
  let V : Submodule ℝ (LipschitzFree M o) := Submodule.span ℝ (dirac o '' s)
  have hdelta_mem : ∀ x ∈ F, dirac o x ∈ V := fun x hx ↦
    Submodule.subset_span ⟨x, hx, rfl⟩
  have hmol_mem : ∀ p ∈ F, ∀ q ∈ F, molecule o p q ∈ V := fun p hp q hq ↦ by
    rw [molecule_def]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hdelta_mem p hp) (hdelta_mem q hq))
  have hc_sum : (∑ x ∈ F, c x • dirac o x) = μ := by
    rw [← hc]
    symm
    exact Finset.sum_subset hc_sub fun x _ hx ↦ by
      simp [Finsupp.notMem_support_iff.mp hx]
  have hμV : μ ∈ V := by
    rw [← hc_sum]
    exact Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ (hdelta_mem x hx)
  let deltaV : s → V := fun x ↦ ⟨dirac o x.val, hdelta_mem x.val x.property⟩
  let molV : s → s → V :=
      fun x y ↦ ⟨molecule o x.val y.val, hmol_mem x.val x.property y.val y.property⟩
  let S_V : Set V :=
    { m : V | ∃ p ∈ F, ∃ q ∈ F, p ≠ q ∧ (m : LipschitzFree M o) = molecule o p q }
  have hs_fin : Finite s := F.finite_toSet
  have hS_V_fin : S_V.Finite :=
    (Set.finite_range fun pq : s × s ↦ molV pq.1 pq.2).subset
      fun m ⟨p, hp, q, hq, _, hm⟩ ↦ ⟨(⟨p, hp⟩, ⟨q, hq⟩), Subtype.ext hm.symm⟩
  let K_V : Set V := convexHull ℝ S_V
  have hzero_K : (0 : V) ∈ K_V := by
    let m₁ : V := molV ⟨o, hos⟩ ⟨p₁, hp₁s⟩
    let m₂ : V := molV ⟨p₁, hp₁s⟩ ⟨o, hos⟩
    have hm₁ : m₁ ∈ K_V := subset_convexHull ℝ S_V ⟨o, hoF, p₁, hp₁F, hp₁.symm, rfl⟩
    have hm₂ : m₂ ∈ K_V := subset_convexHull ℝ S_V ⟨p₁, hp₁F, o, hoF, hp₁, rfl⟩
    have hcomb : (1 / 2 : ℝ) • m₁ + (1 / 2 : ℝ) • m₂ = 0 := Subtype.ext <| by
      change (1 / 2 : ℝ) • molecule o o p₁ + (1 / 2 : ℝ) • molecule o p₁ o = 0
      rw [molecule_symm o p₁ o, smul_neg, add_neg_cancel]
    rw [← hcomb]
    exact convex_convexHull ℝ S_V hm₁ hm₂ (by norm_num) (by norm_num) (by norm_num)
  have hμK : (⟨μ, hμV⟩ : V) ∈ K_V := by
    by_contra hnot
    obtain ⟨φ, u, hφ_K, hφ_μ⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ S_V)
        (hS_V_fin.isClosed_convexHull ℝ) hnot
    have hu_pos : 0 < u := by
      simpa using hφ_K 0 hzero_K
    let g : s → ℝ := fun x ↦ u⁻¹ * φ (deltaV x)
    have hg₀ : g ⟨o, hos⟩ = 0 := by
      have hdelta0 : deltaV ⟨o, hos⟩ = 0 := Subtype.ext (dirac_basepoint o)
      simp [g, hdelta0]
    have hg_lip_bound : ∀ x y : s, dist (g x) (g y) ≤ 1 * dist x y := by
      intro x y
      rw [one_mul, Real.dist_eq, Subtype.dist_eq]
      rcases eq_or_ne x.val y.val with hxy | hxy
      · simp [g, deltaV, hxy]
      · have hdiff_V : deltaV x - deltaV y = dist x.val y.val • molV x y :=
          Subtype.ext (sub_dirac_eq_dist_smul_molecule o x.val y.val)
        have hphi_diff : φ (deltaV x) - φ (deltaV y) = dist x.val y.val * φ (molV x y) := by
          rw [← map_sub, hdiff_V, map_smul, smul_eq_mul]
        have hm_xy : molV x y ∈ K_V :=
            subset_convexHull ℝ S_V ⟨x.val, x.property, y.val, y.property, hxy, rfl⟩
        have hm_yx : molV y x ∈ K_V :=
          subset_convexHull ℝ S_V ⟨y.val, y.property, x.val, x.property, hxy.symm, rfl⟩
        have hsymm_V : molV y x = -molV x y := Subtype.ext (molecule_symm o y.val x.val)
        have hlt₁ : φ (molV x y) < u := hφ_K (molV x y) hm_xy
        have hlt₂ : -φ (molV x y) < u := by
          simpa [hsymm_V] using hφ_K (molV y x) hm_yx
        have habs_phi : |φ (molV x y)| ≤ u := abs_le.mpr ⟨by linarith, hlt₁.le⟩
        have hg_diff : g x - g y = u⁻¹ * (dist x.val y.val * φ (molV x y)) := by
          simp only [g]
          rw [← mul_sub, hphi_diff]
        rw [hg_diff, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hu_pos),
          abs_of_nonneg dist_nonneg]
        calc
          u⁻¹ * (dist x.val y.val * |φ (molV x y)|) ≤ u⁻¹ * (dist x.val y.val * u) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left habs_phi dist_nonneg) (inv_pos.mpr hu_pos).le
          _ = dist x.val y.val := by field_simp [hu_pos.ne']
    have hg_lip : Metric.IsLipschitz g :=
      Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, hg_lip_bound⟩
    have hg_norm : Metric.lipschitzSeminorm g ≤ 1 :=
      Metric.lipschitzSeminorm_le_of_forall zero_le_one hg_lip_bound
    obtain ⟨fraw, hflip, hfsemi, hfext⟩ := hg_lip.exists_extension_lipschitzSeminorm_eq
    have hfo : fraw o = 0 := by simpa [hg₀] using hfext ⟨o, hos⟩
    let f : LipZeroMap M o ℝ := LipZeroMap.mkOfIsLipschitz fraw hflip hfo
    have hf_norm : ‖f‖ ≤ 1 := by
      rw [LipZeroMap.norm_def, LipZeroMap.coe_mkOfIsLipschitz, hfsemi]
      exact hg_norm
    have hf_eval : ∀ x : F, f x.val = u⁻¹ * φ (deltaV ⟨x.val, x.property⟩) := fun x ↦ by
      simpa [f] using hfext ⟨x.val, x.property⟩
    have hμV_sum : (⟨μ, hμV⟩ : V) = ∑ x ∈ F.attach, c x.val • deltaV ⟨x.val, x.property⟩ := by
      ext
      simp [deltaV, Finset.sum_attach F (fun x ↦ c x • dirac o x), hc_sum]
    have hμf_eq : ((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f =
        u⁻¹ * φ ⟨μ, hμV⟩ := by
      have h1 : ((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f =
          ∑ x ∈ F.attach, c x.val * f x.val := by
        rw [← dualEquiv_symm_eq_eval f μ, ← hc_sum, map_sum]
        simp only [map_smul, smul_eq_mul, dualEquiv_symm_dirac]
        exact (Finset.sum_attach F (fun x ↦ c x * f x)).symm
      rw [h1, hμV_sum, map_sum]
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hf_eval x]
      ring
    have hμf_gt : 1 < ((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f := by
      rw [hμf_eq]
      calc
        1 = u⁻¹ * u := (inv_mul_cancel₀ hu_pos.ne').symm
        _ < u⁻¹ * φ ⟨μ, hμV⟩ := mul_lt_mul_of_pos_left hφ_μ (inv_pos.mpr hu_pos)
    have hμf_le : ((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f ≤ 1 := by
      calc
        ((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f
            ≤ |((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f| := le_abs_self _
        _ ≤ ‖(μ : LipschitzFree M o)‖ * ‖f‖ :=
            (μ : StrongDual ℝ (LipZeroMap M o ℝ)).le_opNorm f
        _ ≤ 1 * 1 := mul_le_mul hμ_norm hf_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    linarith
  have hsub : (V.subtype '' S_V) ⊆
      { m : LipschitzFree M o | ∃ p q : M, p ≠ q ∧ m = molecule o p q } := by
    rintro _ ⟨m, ⟨p, _, q, _, hpq, hm⟩, rfl⟩
    exact ⟨p, q, hpq, hm⟩
  have himg : μ ∈ V.subtype '' K_V := ⟨⟨μ, hμV⟩, hμK, rfl⟩
  rw [V.subtype.image_convexHull S_V] at himg
  exact convexHull_mono hsub himg

end LipschitzFree

end ConvexHullMolecules

section SeparableObstruction

private lemma exists_dense_seq_ne {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [Nontrivial M] (o : M) :
    ∃ p : ℕ → M, (∀ n : ℕ, p n ≠ o) ∧ { x : M | x ≠ o } ⊆ closure (Set.range p) := by
  have : TopologicalSpace.SeparableSpace ({ x : M | x ≠ o } : Set M) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.separableSpace
  obtain ⟨x₁, hx₁⟩ := exists_ne o
  have : Nonempty ({ x : M | x ≠ o } : Set M) := ⟨⟨x₁, hx₁⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ({ x : M | x ≠ o } : Set M)
  refine ⟨fun n ↦ (u n).val, fun n ↦ (u n).property, fun x hx ↦ ?_⟩
  have hmem : (⟨x, hx⟩ : ({ x : M | x ≠ o } : Set M)) ∈ closure (Set.range u) :=
    hu.closure_eq.symm ▸ Set.mem_univ _
  have himg : x ∈ Subtype.val '' closure (Set.range u) := ⟨⟨x, hx⟩, hmem, rfl⟩
  have hsub : Subtype.val '' closure (Set.range u) ⊆
      closure (Subtype.val '' Set.range u) :=
    image_closure_subset_closure_image continuous_subtypeVal
  simpa [← Set.range_comp, Function.comp_def] using hsub himg

namespace LipschitzFree

/-- On every nontrivial separable metric space `(M, o)`, there exists a norm-one vector
`μ ∈ Metric.sphere (0 : LipschitzFree M o) 1` for which `LipZeroMap.distSubSMul (o := o) o 1`
is the unique norming functional in `Metric.sphere (0 : LipZeroMap M o ℝ) 1`. -/
theorem exists_unique_norming_of_separableSpace {M : Type*} [MetricSpace M]
    [TopologicalSpace.SeparableSpace M] [Nontrivial M] (o : M) :
    ∃ μ ∈ Metric.sphere (0 : LipschitzFree M o) 1,
      ((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ))
          (LipZeroMap.distSubSMul (o := o) o (1 : ℝ)) = 1 ∧
        ∀ f ∈ Metric.sphere (0 : LipZeroMap M o ℝ) 1,
          ((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f = 1 →
            f = LipZeroMap.distSubSMul (o := o) o (1 : ℝ) := by
  obtain ⟨p, hp_ne, hp_dense⟩ := exists_dense_seq_ne o
  let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ pow_pos (by norm_num) (n + 1)
  have hw_hasSum : HasSum w 1 := by
    have h := hasSum_geometric_two.mul_left (2 : ℝ)⁻¹
    simpa [w, pow_succ', one_div] using h
  have hw_summable : Summable w := hw_hasSum.summable
  have hw_tsum : ∑' n : ℕ, w n = 1 := hw_hasSum.tsum_eq
  let u : ℕ → LipschitzFree M o := fun n ↦ w n • molecule o (p n) o
  have hu_norm : ∀ n : ℕ, ‖u n‖ = w n := fun n ↦ by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (hw_pos n),
      norm_molecule_eq_one o (hp_ne n), mul_one]
  have hu_norm_summable : Summable (fun n : ℕ ↦ ‖u n‖) := by
    simpa [hu_norm] using hw_summable
  have hu_summable : Summable u := Summable.of_norm_bounded hw_summable fun n ↦ (hu_norm n).le
  let μ : LipschitzFree M o := ∑' n : ℕ, u n
  let f₀ : LipZeroMap M o ℝ := LipZeroMap.distSubSMul (o := o) o (1 : ℝ)
  have hf₀_norm : ‖f₀‖ = 1 := LipZeroMap.norm_distSubSMul_one_eq_one o o
  have eval_hasSum : ∀ f : LipZeroMap M o ℝ,
      HasSum (fun n : ℕ ↦ w n *
        ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f)
        (((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f) := fun f ↦ by
    let φ : StrongDual ℝ (LipschitzFree M o) := (dualEquiv M o).symm f
    have hmap := hu_summable.hasSum.map φ.toLinearMap.toAddMonoidHom φ.continuous
    convert hmap using 1
    · ext n
      change w n * ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f =
        φ (w n • molecule o (p n) o)
      rw [map_smul, smul_eq_mul, dualEquiv_symm_eq_eval]
    · exact (dualEquiv_symm_eq_eval f μ).symm
  have eval_μ : ∀ f : LipZeroMap M o ℝ,
      ((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f =
        ∑' n : ℕ, w n *
          ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f :=
    fun f ↦ (eval_hasSum f).tsum_eq.symm
  have eval_summable : ∀ f : LipZeroMap M o ℝ,
      Summable (fun n : ℕ ↦ w n *
        ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f) :=
    fun f ↦ (eval_hasSum f).summable
  have hμf₀ : ((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f₀ = 1 := by
    rw [eval_μ f₀]
    have hterm : ∀ n : ℕ,
        w n * ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f₀ =
          w n := fun n ↦ by
      have hdist_ne : dist (p n) o ≠ 0 := dist_ne_zero.mpr (hp_ne n)
      simp [f₀, hdist_ne]
    simp_rw [hterm]
    exact hw_tsum
  have hμ_norm : ‖μ‖ = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        ‖μ‖ ≤ ∑' n : ℕ, ‖u n‖ := norm_tsum_le_tsum_norm hu_norm_summable
        _ = ∑' n : ℕ, w n := by simp_rw [hu_norm]
        _ = 1 := hw_tsum
    · calc
        (1 : ℝ) = |((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f₀| := by
          simp [hμf₀]
        _ ≤ ‖(μ : StrongDual ℝ (LipZeroMap M o ℝ))‖ * ‖f₀‖ :=
          (μ : StrongDual ℝ (LipZeroMap M o ℝ)).le_opNorm f₀
        _ = ‖μ‖ := by rw [hf₀_norm, mul_one]; rfl
  refine ⟨μ, mem_sphere_zero_iff_norm.mpr hμ_norm, hμf₀, fun f hf_sphere hμf ↦ ?_⟩
  have hf_norm : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf_sphere
  have hmol_le : ∀ n : ℕ,
      ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f ≤ 1 :=
    fun n ↦ by
      have hle :
          |((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f| ≤ 1 := by
        calc
          |((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f|
              ≤ ‖((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ))‖ *
                  ‖f‖ :=
                ((molecule o (p n) o : LipschitzFree M o) :
                  StrongDual ℝ (LipZeroMap M o ℝ)).le_opNorm f
          _ = 1 := by
              change ‖molecule o (p n) o‖ * ‖f‖ = 1
              rw [norm_molecule_eq_one o (hp_ne n), hf_norm, mul_one]
      exact (abs_le.mp hle).2
  let gap : ℕ → ℝ := fun n ↦
    w n - w n * ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f
  have hgap_nonneg : ∀ n : ℕ, 0 ≤ gap n := fun n ↦ by
    have hmul :
        w n * ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f ≤
          w n * 1 :=
      mul_le_mul_of_nonneg_left (hmol_le n) (hw_pos n).le
    exact sub_nonneg.mpr (hmul.trans_eq (mul_one (w n)))
  have hgap_summable : Summable gap := hw_summable.sub (eval_summable f)
  have hgap_tsum : ∑' n : ℕ, gap n = 0 := by
    change ∑' n : ℕ, (w n - w n *
      ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f) = 0
    rw [hw_summable.tsum_sub (eval_summable f), hw_tsum, ← eval_μ f, hμf, sub_self]
  have hgap_zero : ∀ n : ℕ, gap n = 0 := fun n ↦
    le_antisymm (hgap_tsum ▸ hgap_summable.le_tsum n fun k _ ↦ hgap_nonneg k) (hgap_nonneg n)
  have hfp_eq : ∀ n : ℕ, f (p n) = f₀ (p n) := fun n ↦ by
    have hn : gap n = 0 := hgap_zero n
    have hmul1 :
        ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f = 1 := by
      have hsub0 : w n * (1 -
          ((molecule o (p n) o : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f) = 0 := by
        dsimp [gap] at hn
        linarith
      rcases mul_eq_zero.mp hsub0 with hw0 | h1
      · exact False.elim ((hw_pos n).ne' hw0)
      · linarith
    have hdist_ne : dist (p n) o ≠ 0 := dist_ne_zero.mpr (hp_ne n)
    rw [coe_molecule_apply, f.map_basepoint, sub_zero] at hmul1
    have hfp : f (p n) = dist (p n) o := by
      calc
        f (p n) = dist (p n) o * ((dist (p n) o)⁻¹ * f (p n)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hdist_ne, one_mul]
        _ = dist (p n) o * 1 := by rw [hmul1]
        _ = dist (p n) o := mul_one _
    simpa [f₀] using hfp
  have heq_closure : Set.EqOn (f : M → ℝ) (f₀ : M → ℝ) (closure (Set.range p)) :=
    Set.EqOn.closure (fun _ ⟨n, hn⟩ ↦ hn ▸ hfp_eq n) f.continuous f₀.continuous
  refine LipZeroMap.ext fun x ↦ ?_
  rcases eq_or_ne x o with rfl | hx
  · simp
  · exact heq_closure (hp_dense hx)

end LipschitzFree

namespace NormedSpace

/-- No nontrivial separable metric space has a Lipschitz-free space with the attaining diametral
local diameter-two property (`HasADLD2P`). -/
theorem not_hasADLD2P_lipschitzFree_of_separableSpace {M : Type*} [MetricSpace M]
    [TopologicalSpace.SeparableSpace M] [Nontrivial M] (o : M) :
    ¬ PaperLib.NormedSpace.HasADLD2P (LipschitzFree M o) := by
  intro hADLD2P
  obtain ⟨μ, hμ_sphere, hμf₀, huniq⟩ :=
    LipschitzFree.exists_unique_norming_of_separableSpace o
  let f₀ : LipZeroMap M o ℝ := LipZeroMap.distSubSMul (o := o) o (1 : ℝ)
  let xStar : StrongDual ℝ (LipschitzFree M o) := (LipschitzFree.dualEquiv M o).symm f₀
  have hxStar_sphere : xStar ∈ Metric.sphere (0 : StrongDual ℝ (LipschitzFree M o)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simpa [xStar] using LipZeroMap.norm_distSubSMul_one_eq_one o o
  have hμ_norm : ‖μ‖ = 1 := mem_sphere_zero_iff_norm.mp hμ_sphere
  have hμ_slice : μ ∈ PaperLib.NormedSpace.slice xStar 1 := by
    refine ⟨hμ_norm.le, ?_⟩
    simpa [xStar, LipschitzFree.dualEquiv_symm_eq_eval, f₀] using hμf₀.symm ▸ zero_lt_one
  obtain ⟨ν, hν_slice, hdist⟩ :=
    hADLD2P xStar hxStar_sphere 1 zero_lt_one μ ⟨hμ_slice, hμ_sphere⟩
  have hdiff_ne : ‖μ - ν‖ ≠ 0 := by rw [hdist]; norm_num
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℝ (μ - ν) hdiff_ne
  rw [hdist, map_sub] at hφ_val
  have hφ_sub : φ μ - φ ν = 2 := by simpa using hφ_val
  have hν_norm : ‖ν‖ ≤ 1 := hν_slice.1
  have hφμ_le : φ μ ≤ 1 := by
    calc
      φ μ ≤ ‖φ μ‖ := le_abs_self _
      _ ≤ ‖φ‖ * ‖μ‖ := φ.le_opNorm μ
      _ = 1 := by rw [hφ_norm, hμ_norm, mul_one]
  have hφν_ge : -1 ≤ φ ν := by
    have hneg : -φ ν ≤ 1 := by
      calc
        -φ ν = φ (-ν) := (map_neg φ ν).symm
        _ ≤ ‖φ (-ν)‖ := le_abs_self _
        _ ≤ ‖φ‖ * ‖-ν‖ := φ.le_opNorm (-ν)
        _ ≤ 1 * 1 := mul_le_mul hφ_norm.le (by simpa [norm_neg] using hν_norm)
          (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    linarith
  have hφμ_eq : φ μ = 1 := by linarith
  have hφν_eq : φ ν = -1 := by linarith
  let f : LipZeroMap M o ℝ := LipschitzFree.dualEquiv M o φ
  have hf_sphere : f ∈ Metric.sphere (0 : LipZeroMap M o ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simpa [f] using hφ_norm
  have hμf_eq : ((μ : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f = 1 := by
    rw [← LipschitzFree.dualEquiv_symm_eq_eval f μ]
    dsimp only [f]
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hφμ_eq
  have hf_eq_f₀ : f = f₀ := huniq f hf_sphere hμf_eq
  have hxStar_ν : xStar ν = -1 := by
    rw [show xStar ν = ((ν : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f₀ from
        LipschitzFree.dualEquiv_symm_eq_eval f₀ ν,
      ← hf_eq_f₀, ← LipschitzFree.dualEquiv_symm_eq_eval f ν]
    dsimp only [f]
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hφν_eq
  have hxStar_pos : 0 < xStar ν := by simpa using hν_slice.2
  linarith

/-- No nontrivial separable metric space has a Lipschitz-free space with the perfect Daugavet
property. -/
theorem not_hasPerfectDaugavetProperty_lipschitzFree_of_separableSpace {M : Type*} [MetricSpace M]
    [TopologicalSpace.SeparableSpace M] [Nontrivial M] (o : M) :
    ¬ PaperLib.NormedSpace.HasPerfectDaugavetProperty (LipschitzFree M o) :=
  fun h ↦ not_hasADLD2P_lipschitzFree_of_separableSpace o h.hasADLD2P

/-- Concrete separable obstruction witness: `LipschitzFree ℝ (0 : ℝ)` does not have `HasADLD2P`.
-/
theorem not_hasADLD2P_lipschitzFree_real :
    ¬ PaperLib.NormedSpace.HasADLD2P (LipschitzFree ℝ (0 : ℝ)) :=
  not_hasADLD2P_lipschitzFree_of_separableSpace (0 : ℝ)

/-- Concrete separable obstruction witness: `LipschitzFree ℝ (0 : ℝ)` does not have
`HasPerfectDaugavetProperty`. -/
theorem not_hasPerfectDaugavetProperty_lipschitzFree_real :
    ¬ PaperLib.NormedSpace.HasPerfectDaugavetProperty (LipschitzFree ℝ (0 : ℝ)) :=
  not_hasPerfectDaugavetProperty_lipschitzFree_of_separableSpace (0 : ℝ)

/-- Sharpness witness for `[Nontrivial M]`: on `PUnit`, `LipschitzFree PUnit PUnit.unit` is a
subsingleton and vacuously satisfies `HasPerfectDaugavetProperty`. -/
theorem hasPerfectDaugavetProperty_lipschitzFree_punit :
    PaperLib.NormedSpace.HasPerfectDaugavetProperty (LipschitzFree PUnit PUnit.unit) :=
  fun x hx ↦
  False.elim <| by
    have hsub : Subsingleton (LipschitzFree PUnit PUnit.unit) := by
      rw [← not_nontrivial_iff_subsingleton, LipschitzFree.nontrivial_lipschitzFree_iff,
        not_nontrivial_iff_subsingleton]
      infer_instance
    have hx0 : x = 0 := @Subsingleton.elim _ hsub x 0
    simp [hx0] at hx

end NormedSpace

end SeparableObstruction
