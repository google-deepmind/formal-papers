module

public import PaperLib.Combinatorics.Matroid.CovectorComplex.Minors
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Realizable Affine and Linear Covector Complexes

This module develops realizable affine halfspace covector complexes `affinePointComplex v` and
central linear covector complexes `linearVectorComplex v` associated to point configurations
`v : E → V` in an arbitrary real vector space `V`, together with their oriented-matroid structure,
simplicity from injectivity, the exact affine shattering-rank formula `Module.finrank ℝ V + 1`,
the cyclic-difference realization of `directedCircuit (Fin n)`, and the collinear four-point minor
comparison.

## Main declarations

- **Covector sets and axioms**: `CovectorComplex.affineCovectors`,
  `CovectorComplex.linearCovectors`, `CovectorComplex.linearCovectors_subset_affineCovectors`,
  `CovectorComplex.hasStrongElimination_affineCovectors`,
  `CovectorComplex.hasStrongElimination_linearCovectors`,
  `CovectorComplex.hasFaceSymmetry_affineCovectors`,
  `CovectorComplex.hasFaceSymmetry_linearCovectors`.
- **Realizable covector complexes & invariance**: `CovectorComplex.affinePointComplex`,
  `CovectorComplex.linearVectorComplex`, `CovectorComplex.affinePointComplex_comp_linearEquiv`,
  `CovectorComplex.linearVectorComplex_comp_linearEquiv`,
  `CovectorComplex.affinePointComplex_add_const`, `CovectorComplex.affinePointComplex_restrict`,
  `CovectorComplex.linearVectorComplex_restrict`,
  `CovectorComplex.mem_affinePointComplex_euclideanSpace_iff`,
  `CovectorComplex.mem_linearVectorComplex_euclideanSpace_iff`.
- **OM structure, simplicity, and shattering rank**:
  `CovectorComplex.isOrientedMatroid_affinePointComplex`,
  `CovectorComplex.isOrientedMatroid_linearVectorComplex`,
  `CovectorComplex.covectors_affinePointComplex_nonempty`,
  `CovectorComplex.covectors_linearVectorComplex_nonempty`,
  `CovectorComplex.isSimple_affinePointComplex`,
  `CovectorComplex.rank_linearVectorComplex_le_finrank`,
  `CovectorComplex.rank_affinePointComplex_le_finrank_add_one`,
  `CovectorComplex.finrank_add_one_le_rank_affinePointComplex_of_affineSpan_eq_top`,
  `CovectorComplex.rank_affinePointComplex_eq_finrank_add_one`.
- **Cyclic-difference and collinear realizations**: `CovectorComplex.cycleBasisDiff`,
  `CovectorComplex.sum_cycleBasisDiff`, `CovectorComplex.linearVectorComplex_cycleBasisDiff_eq`,
  `CovectorComplex.allPos_mem_topes_affinePointComplex_cycleBasisDiff`,
  `CovectorComplex.not_linearIndependent_cycleBasisDiff`,
  `CovectorComplex.linearIndependent_cycleBasisDiff_of_lt`,
  `CovectorComplex.linearIndependent_cycleBasisDiff_of_card_eq_sub_one`,
  `CovectorComplex.collinearFour`, `CovectorComplex.rank_affinePointComplex_collinearFour`,
  `CovectorComplex.rank_delete_collinearFour_one`,
  `CovectorComplex.posPosNeg_mem_delete_collinearFour_one`,
  `CovectorComplex.posPosNeg_notMem_contract_collinearFour_one`,
  `CovectorComplex.mem_contract_collinearFour_one_iff`,
  `CovectorComplex.rank_contract_collinearFour_one`,
  `CovectorComplex.allPos_mem_topes_affinePointComplex_collinearFour`,
  `CovectorComplex.allPos_notMem_topes_contract_collinearFour_one`,
  `CovectorComplex.allPos_notMem_topes_contract_collinearFour_compl_pair`,
  `CovectorComplex.allPos_mem_topes_contract_collinearFour_compl_triple`.

## References

* Winfried Hochstättler, Sophia Keip, Kolja Knauer, *Kirchberger's Theorem for Complexes of
  Oriented Matroids*, arXiv:2112.03589 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped InnerProductSpace

namespace CovectorComplex

/-! ### 1. Realizable Covector Sets and Axioms -/

section RealizableSets

variable {E V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem sign_neg_real (t : ℝ) : SignType.sign (-t) = -SignType.sign t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have hp : 0 < -t := neg_pos.mpr h
    rw [sign_neg h, sign_pos hp]
    rfl
  · simp
  · have hn : -t < 0 := neg_lt_zero.mpr h
    rw [sign_pos h, sign_neg hn]

private theorem sign_pos_mul {r : ℝ} (hr : 0 < r) (t : ℝ) :
    SignType.sign (r * t) = SignType.sign t := by
  rw [sign_mul, sign_pos hr, one_mul]

private theorem mul_pos_of_sign_eq {s t : ℝ} (hs : s ≠ 0)
    (heq : SignType.sign t = SignType.sign s) : 0 < s * t := by
  rcases lt_trichotomy s 0 with hsneg | hs0 | hspos
  · rw [sign_neg hsneg] at heq
    have ht : t < 0 := sign_eq_neg_one_iff.mp heq
    exact mul_pos_of_neg_of_neg hsneg ht
  · exact False.elim (hs hs0)
  · rw [sign_pos hspos] at heq
    have ht : 0 < t := sign_eq_one_iff.mp heq
    exact mul_pos hspos ht

private theorem exists_pos_shrink_finset (a b : E → ℝ) (S : Finset E) :
    ∃ η : ℝ, 0 < η ∧ ∀ e ∈ S, a e ≠ 0 → η * |b e| < |a e| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert e S he ih =>
    obtain ⟨η₀, hη₀, hS⟩ := ih
    by_cases ha : a e = 0
    · refine ⟨η₀, hη₀, fun x hx hax ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact False.elim (hax ha)
      · exact hS x hxS hax
    · have ha_pos : 0 < |a e| := abs_pos.mpr ha
      have hden_pos : 0 < 2 * (|b e| + 1) := by positivity
      let η₁ : ℝ := |a e| / (2 * (|b e| + 1))
      have hη₁ : 0 < η₁ := div_pos ha_pos hden_pos
      refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun x hx hax ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · have hle : min η₀ η₁ ≤ η₁ := min_le_right _ _
        have hmul_le : min η₀ η₁ * |b x| ≤ η₁ * |b x| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        have heq1 : η₁ * (|b x| + 1) = |a x| / 2 := by
          dsimp only [η₁]
          have hne : |b x| + 1 ≠ 0 := by positivity
          field_simp [hne]
        linarith
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (hS x hxS hax)

private theorem sign_faceSymm_step {η a b : ℝ} (hη : 0 < η)
    (hsmall : a ≠ 0 → η * |b| < |a|) :
    SignType.sign (a - η * b) = comp (fun _ : Unit ↦ SignType.sign a)
      (-(fun _ : Unit ↦ SignType.sign b)) () := by
  by_cases ha : a = 0
  · subst ha
    have heq : (0 : ℝ) - η * b = -(η * b) := by ring
    rw [heq, sign_neg_real, sign_pos_mul hη b]
    simp [comp_apply]
  · have hlt : η * |b| < |a| := hsmall ha
    have hbd : -(η * |b|) ≤ η * b ∧ η * b ≤ η * |b| := by
      have h := abs_le.mp (le_refl |b|)
      constructor
      · nlinarith [h.1]
      · nlinarith [h.2]
    have hsign : SignType.sign (a - η * b) = SignType.sign a := by
      rcases lt_or_gt_of_ne ha with haneg | hapos
      · have hneg : a - η * b < 0 := by
          have habs : |a| = -a := abs_of_neg haneg
          linarith [hbd.1]
        rw [sign_neg hneg, sign_neg haneg]
      · have hpos : 0 < a - η * b := by
          have habs : |a| = a := abs_of_pos hapos
          linarith [hbd.2]
        rw [sign_pos hpos, sign_pos hapos]
    rw [hsign]
    have hne : SignType.sign a ≠ 0 := fun h ↦ ha (sign_eq_zero_iff.mp h)
    simp [comp_apply, hne]

private theorem sign_elim_step {aₑ bₑ a b : ℝ} (hS : SignType.sign aₑ = -SignType.sign bₑ ∧
    SignType.sign aₑ ≠ 0) (hneS : ¬ (SignType.sign a = -SignType.sign b ∧ SignType.sign a ≠ 0)) :
    SignType.sign (|bₑ| * a + |aₑ| * b) =
      comp (fun _ : Unit ↦ SignType.sign a) (fun _ : Unit ↦ SignType.sign b) () := by
  have haₑ : aₑ ≠ 0 := fun h ↦ hS.2 (by simp [h])
  have hbₑ : bₑ ≠ 0 := fun h ↦ by
    have := hS.1
    rw [h, sign_zero, neg_zero] at this
    exact hS.2 this
  have haa : 0 < |aₑ| := abs_pos.mpr haₑ
  have hba : 0 < |bₑ| := abs_pos.mpr hbₑ
  rcases lt_trichotomy a 0 with haneg | rfl | hapos
  · have hb_nonpos : b ≤ 0 := by
      by_contra! hbpos
      exact hneS ⟨by rw [sign_neg haneg, sign_pos hbpos], by rw [sign_neg haneg]; decide⟩
    have hsum : |bₑ| * a + |aₑ| * b < 0 := by nlinarith
    rw [sign_neg hsum, comp_apply_of_ne_zero _ (by rw [sign_neg haneg]; decide), sign_neg haneg]
  · rw [mul_zero, zero_add, sign_pos_mul haa b]
    simp [comp_apply]
  · have hb_nonneg : 0 ≤ b := by
      by_contra! hbneg
      exact hneS ⟨by rw [sign_pos hapos, sign_neg hbneg]; decide, by rw [sign_pos hapos]; decide⟩
    have hsum : 0 < |bₑ| * a + |aₑ| * b := by nlinarith
    rw [sign_pos hsum, comp_apply_of_ne_zero _ (by rw [sign_pos hapos]; decide), sign_pos hapos]

private theorem abs_mul_add_abs_mul_eq_zero {x y : ℝ}
    (hSe : SignType.sign x = -SignType.sign y ∧ SignType.sign x ≠ 0) :
    |y| * x + |x| * y = 0 := by
  rcases lt_trichotomy x 0 with hx | hx0 | hx
  · have hy : 0 < y := by
      rw [sign_neg hx] at hSe
      exact sign_eq_one_iff.mp (neg_eq_iff_eq_neg.mp hSe.1.symm)
    rw [abs_of_neg hx, abs_of_pos hy]
    ring
  · exact False.elim (hSe.2 (by simp [hx0]))
  · have hy : y < 0 := by
      rw [sign_pos hx] at hSe
      exact sign_eq_neg_one_iff.mp (neg_eq_iff_eq_neg.mp hSe.1.symm)
    rw [abs_of_pos hx, abs_of_neg hy]
    ring

/-- The set of covectors realized by affine halfspaces `{f(v_e) - α}` for `f ∈ Module.Dual ℝ V`
and `α : ℝ`. -/
@[expose]
def affineCovectors (v : E → V) : Set (E → SignType) :=
  {X | ∃ (f : V →ₗ[ℝ] ℝ) (α : ℝ), ∀ e, X e = SignType.sign (f (v e) - α)}

/-- Definitional unfolding of `CovectorComplex.affineCovectors`. -/
theorem affineCovectors_def (v : E → V) :
    affineCovectors v =
      {X | ∃ (f : V →ₗ[ℝ] ℝ) (α : ℝ), ∀ e, X e = SignType.sign (f (v e) - α)} := rfl

/-- Membership characterization for `CovectorComplex.affineCovectors`. -/
@[grind =]
theorem mem_affineCovectors_iff (v : E → V) (X : E → SignType) :
    X ∈ affineCovectors v ↔ ∃ (f : V →ₗ[ℝ] ℝ) (α : ℝ), ∀ e, X e = SignType.sign (f (v e) - α) :=
  Iff.rfl

/-- The set of covectors realized by central linear hyperplanes `{f(v_e)}` for
`f ∈ Module.Dual ℝ V`. -/
@[expose]
def linearCovectors (v : E → V) : Set (E → SignType) :=
  {X | ∃ f : V →ₗ[ℝ] ℝ, ∀ e, X e = SignType.sign (f (v e))}

/-- Definitional unfolding of `CovectorComplex.linearCovectors`. -/
theorem linearCovectors_def (v : E → V) :
    linearCovectors v = {X | ∃ f : V →ₗ[ℝ] ℝ, ∀ e, X e = SignType.sign (f (v e))} := rfl

/-- Membership characterization for `CovectorComplex.linearCovectors`. -/
@[grind =]
theorem mem_linearCovectors_iff (v : E → V) (X : E → SignType) :
    X ∈ linearCovectors v ↔ ∃ f : V →ₗ[ℝ] ℝ, ∀ e, X e = SignType.sign (f (v e)) :=
  Iff.rfl

/-- Every central linear covector is an affine halfspace covector (with threshold `0`). -/
theorem linearCovectors_subset_affineCovectors (v : E → V) :
    linearCovectors v ⊆ affineCovectors v := by
  rintro X ⟨f, hf⟩
  exact ⟨f, 0, fun e ↦ by simp [hf e]⟩

/-- The zero sign vector belongs to `affineCovectors v`. -/
theorem zero_mem_affineCovectors (v : E → V) : (0 : E → SignType) ∈ affineCovectors v :=
  ⟨0, 0, fun _ ↦ by simp⟩

/-- The zero sign vector belongs to `linearCovectors v`. -/
theorem zero_mem_linearCovectors (v : E → V) : (0 : E → SignType) ∈ linearCovectors v :=
  ⟨0, fun _ ↦ by simp⟩

/-- `affineCovectors v` satisfies Strong Elimination `(SE)` for any ground type `E` and any real
vector space `V`. -/
theorem hasStrongElimination_affineCovectors (v : E → V) :
    HasStrongElimination (affineCovectors v) := by
  rintro X ⟨f, α, hX⟩ Y ⟨g, β, hY⟩ e he
  let a : E → ℝ := fun x ↦ f (v x) - α
  let b : E → ℝ := fun x ↦ g (v x) - β
  have hSe : SignType.sign (a e) = -SignType.sign (b e) ∧ SignType.sign (a e) ≠ 0 := by
    simpa [a, b, hX e, hY e] using he
  have hcomb_e : |b e| * a e + |a e| * b e = 0 := abs_mul_add_abs_mul_eq_zero hSe
  let h : V →ₗ[ℝ] ℝ := |b e| • f + |a e| • g
  let γ : ℝ := |b e| * α + |a e| * β
  have hmap : ∀ x, h (v x) - γ = |b e| * a x + |a e| * b x := fun x ↦ by
    simp only [h, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, γ, a, b]
    ring
  refine ⟨fun x ↦ SignType.sign (h (v x) - γ), ⟨h, γ, fun _ ↦ rfl⟩, ?_, fun x hx ↦ ?_⟩
  · simp [hmap e, hcomb_e]
  · have hneS : ¬ (SignType.sign (a x) = -SignType.sign (b x) ∧ SignType.sign (a x) ≠ 0) := by
      simpa [a, b, hX x, hY x] using hx
    have hstep := sign_elim_step hSe hneS
    simpa [hmap x, hX x, hY x, comp_apply] using hstep

/-- `linearCovectors v` satisfies Strong Elimination `(SE)` for any ground type `E` and any real
vector space `V`. -/
theorem hasStrongElimination_linearCovectors (v : E → V) :
    HasStrongElimination (linearCovectors v) := by
  rintro X ⟨f, hX⟩ Y ⟨g, hY⟩ e he
  let a : E → ℝ := fun x ↦ f (v x)
  let b : E → ℝ := fun x ↦ g (v x)
  have hSe : SignType.sign (a e) = -SignType.sign (b e) ∧ SignType.sign (a e) ≠ 0 := by
    simpa [a, b, hX e, hY e] using he
  have hcomb_e : |b e| * a e + |a e| * b e = 0 := abs_mul_add_abs_mul_eq_zero hSe
  let h : V →ₗ[ℝ] ℝ := |b e| • f + |a e| • g
  have hmap : ∀ x, h (v x) = |b e| * a x + |a e| * b x := fun x ↦ by
    simp [h, a, b]
  refine ⟨fun x ↦ SignType.sign (h (v x)), ⟨h, fun _ ↦ rfl⟩, ?_, fun x hx ↦ ?_⟩
  · simp [hmap e, hcomb_e]
  · have hneS : ¬ (SignType.sign (a x) = -SignType.sign (b x) ∧ SignType.sign (a x) ≠ 0) := by
      simpa [a, b, hX x, hY x] using hx
    have hstep := sign_elim_step hSe hneS
    simpa [hmap x, hX x, hY x, comp_apply] using hstep

/-- On any finite ground type `E`, `affineCovectors v` satisfies Face Symmetry `(FS)`. -/
theorem hasFaceSymmetry_affineCovectors [Finite E] (v : E → V) :
    HasFaceSymmetry (affineCovectors v) := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  rintro X ⟨f, α, hX⟩ Y ⟨g, β, hY⟩
  let a : E → ℝ := fun e ↦ f (v e) - α
  let b : E → ℝ := fun e ↦ g (v e) - β
  obtain ⟨η, hη, hsmall⟩ := exists_pos_shrink_finset a b Finset.univ
  let h : V →ₗ[ℝ] ℝ := f - η • g
  let γ : ℝ := α - η * β
  refine ⟨h, γ, fun e ↦ ?_⟩
  have hmap : h (v e) - γ = a e - η * b e := by
    simp only [h, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, γ, a, b]
    ring
  rw [hmap]
  have hstep := sign_faceSymm_step hη (fun ha ↦ hsmall e (Finset.mem_univ e) ha)
  simpa [a, b, hX e, hY e, comp_apply] using hstep.symm

/-- On any finite ground type `E`, `linearCovectors v` satisfies Face Symmetry `(FS)`. -/
theorem hasFaceSymmetry_linearCovectors [Finite E] (v : E → V) :
    HasFaceSymmetry (linearCovectors v) := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  rintro X ⟨f, hX⟩ Y ⟨g, hY⟩
  let a : E → ℝ := fun e ↦ f (v e)
  let b : E → ℝ := fun e ↦ g (v e)
  obtain ⟨η, hη, hsmall⟩ := exists_pos_shrink_finset a b Finset.univ
  let h : V →ₗ[ℝ] ℝ := f - η • g
  refine ⟨h, fun e ↦ ?_⟩
  have hmap : h (v e) = a e - η * b e := by simp [h, a, b]
  rw [hmap]
  have hstep := sign_faceSymm_step hη (fun ha ↦ hsmall e (Finset.mem_univ e) ha)
  simpa [a, b, hX e, hY e, comp_apply] using hstep.symm

end RealizableSets

/-! ### 2. Realizable Covector Complexes and Transport Properties -/

section RealizableComplexes

variable {E V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **affine halfspace covector complex** `affinePointComplex v` realized by a finite point
configuration `v : E → V` in a real vector space `V`. -/
@[expose]
def affinePointComplex [Finite E] (v : E → V) : CovectorComplex E where
  covectors := affineCovectors v
  faceSymmetry := hasFaceSymmetry_affineCovectors v
  strongElimination := hasStrongElimination_affineCovectors v

/-- Definitional unfolding of `CovectorComplex.affinePointComplex`. -/
theorem affinePointComplex_def [Finite E] (v : E → V) :
    (affinePointComplex v).covectors = affineCovectors v := rfl

/-- Membership characterization for `CovectorComplex.affinePointComplex`. -/
@[grind =]
theorem mem_affinePointComplex_iff [Finite E] (v : E → V) (X : E → SignType) :
    X ∈ affinePointComplex v ↔
      ∃ (f : V →ₗ[ℝ] ℝ) (α : ℝ), ∀ e, X e = SignType.sign (f (v e) - α) :=
  Iff.rfl

/-- The **central linear covector complex** `linearVectorComplex v` realized by a finite vector
configuration `v : E → V` in a real vector space `V`. -/
@[expose]
def linearVectorComplex [Finite E] (v : E → V) : CovectorComplex E where
  covectors := linearCovectors v
  faceSymmetry := hasFaceSymmetry_linearCovectors v
  strongElimination := hasStrongElimination_linearCovectors v

/-- Definitional unfolding of `CovectorComplex.linearVectorComplex`. -/
theorem linearVectorComplex_def [Finite E] (v : E → V) :
    (linearVectorComplex v).covectors = linearCovectors v := rfl

/-- Membership characterization for `CovectorComplex.linearVectorComplex`. -/
@[grind =]
theorem mem_linearVectorComplex_iff [Finite E] (v : E → V) (X : E → SignType) :
    X ∈ linearVectorComplex v ↔ ∃ f : V →ₗ[ℝ] ℝ, ∀ e, X e = SignType.sign (f (v e)) :=
  Iff.rfl

/-- Every affine halfspace covector complex is an oriented matroid (`0 ∈ covectors`). -/
theorem isOrientedMatroid_affinePointComplex [Finite E] (v : E → V) :
    (affinePointComplex v).IsOrientedMatroid :=
  zero_mem_affineCovectors v

/-- Every central linear covector complex is an oriented matroid (`0 ∈ covectors`). -/
theorem isOrientedMatroid_linearVectorComplex [Finite E] (v : E → V) :
    (linearVectorComplex v).IsOrientedMatroid :=
  zero_mem_linearCovectors v

/-- The covector set of `affinePointComplex v` is nonempty. -/
theorem covectors_affinePointComplex_nonempty [Finite E] (v : E → V) :
    (affinePointComplex v).covectors.Nonempty :=
  ⟨0, zero_mem_affineCovectors v⟩

/-- The covector set of `linearVectorComplex v` is nonempty. -/
theorem covectors_linearVectorComplex_nonempty [Finite E] (v : E → V) :
    (linearVectorComplex v).covectors.Nonempty :=
  ⟨0, zero_mem_linearCovectors v⟩

/-- Affine halfspace covector complexes are invariant under linear equivalences of `V`. -/
theorem affinePointComplex_comp_linearEquiv [Finite E] {W : Type*} [AddCommGroup W]
    [Module ℝ W] (e : V ≃ₗ[ℝ] W) (v : E → V) :
    affinePointComplex (fun x ↦ e (v x)) = affinePointComplex v := by
  ext X
  simp only [mem_covectors_iff, mem_affinePointComplex_iff]
  constructor
  · rintro ⟨f, α, h⟩
    exact ⟨f.comp e.toLinearMap, α, fun x ↦ by simpa using h x⟩
  · rintro ⟨f, α, h⟩
    exact ⟨f.comp e.symm.toLinearMap, α, fun x ↦ by simpa using h x⟩

/-- Central linear covector complexes are invariant under linear equivalences of `V`. -/
theorem linearVectorComplex_comp_linearEquiv [Finite E] {W : Type*} [AddCommGroup W]
    [Module ℝ W] (e : V ≃ₗ[ℝ] W) (v : E → V) :
    linearVectorComplex (fun x ↦ e (v x)) = linearVectorComplex v := by
  ext X
  simp only [mem_covectors_iff, mem_linearVectorComplex_iff]
  constructor
  · rintro ⟨f, h⟩
    exact ⟨f.comp e.toLinearMap, fun x ↦ by simpa using h x⟩
  · rintro ⟨f, h⟩
    exact ⟨f.comp e.symm.toLinearMap, fun x ↦ by simpa using h x⟩

/-- Affine halfspace covector complexes are translation-invariant. -/
@[simp]
theorem affinePointComplex_add_const [Finite E] (v : E → V) (c : V) :
    affinePointComplex (fun x ↦ v x + c) = affinePointComplex v := by
  ext X
  simp only [mem_covectors_iff, mem_affinePointComplex_iff]
  constructor
  · rintro ⟨f, α, h⟩
    refine ⟨f, α - f c, fun x ↦ ?_⟩
    have := h x
    rw [map_add] at this
    convert this using 2
    ring
  · rintro ⟨f, α, h⟩
    refine ⟨f, α + f c, fun x ↦ ?_⟩
    have := h x
    convert this using 2
    rw [map_add]
    ring

/-- Restricting `affinePointComplex v` to a subset `A : Set E` coincides with
`affinePointComplex` of the restricted configuration `fun a : A ↦ v a.1`. -/
theorem affinePointComplex_restrict [Finite E] (v : E → V) (A : Set E) :
    (affinePointComplex v).restrict A = affinePointComplex (fun a : A ↦ v a.val) := by
  ext Y
  simp only [mem_covectors_iff, mem_restrict_iff, mem_affinePointComplex_iff]
  constructor
  · rintro ⟨X, ⟨f, α, hX⟩, hYX⟩
    exact ⟨f, α, fun a ↦ by rw [hYX a, hX a.val]⟩
  · rintro ⟨f, α, hY⟩
    exact ⟨fun e ↦ SignType.sign (f (v e) - α), ⟨f, α, fun _ ↦ rfl⟩, fun a ↦ hY a⟩

/-- Restricting `linearVectorComplex v` to a subset `A : Set E` coincides with
`linearVectorComplex` of the restricted configuration `fun a : A ↦ v a.1`. -/
theorem linearVectorComplex_restrict [Finite E] (v : E → V) (A : Set E) :
    (linearVectorComplex v).restrict A = linearVectorComplex (fun a : A ↦ v a.val) := by
  ext Y
  simp only [mem_covectors_iff, mem_restrict_iff, mem_linearVectorComplex_iff]
  constructor
  · rintro ⟨X, ⟨f, hX⟩, hYX⟩
    exact ⟨f, fun a ↦ by rw [hYX a, hX a.val]⟩
  · rintro ⟨f, hY⟩
    exact ⟨fun e ↦ SignType.sign (f (v e)), ⟨f, fun _ ↦ rfl⟩, fun a ↦ hY a⟩

/-- Membership characterization of `affinePointComplex` on `EuclideanSpace ℝ (Fin n)` via the
Fréchet–Riesz isomorphism `InnerProductSpace.toDual ℝ`. -/
theorem mem_affinePointComplex_euclideanSpace_iff {n : ℕ} [Finite E]
    (v : E → EuclideanSpace ℝ (Fin n)) (X : E → SignType) :
    X ∈ affinePointComplex v ↔
      ∃ (a : EuclideanSpace ℝ (Fin n)) (α : ℝ),
        ∀ e, X e = SignType.sign (⟪a, v e⟫_ℝ - α) := by
  rw [mem_affinePointComplex_iff]
  constructor
  · rintro ⟨f, α, hX⟩
    let a : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f.toContinuousLinearMap
    refine ⟨a, α, fun e ↦ ?_⟩
    simpa [a] using hX e
  · rintro ⟨a, α, hX⟩
    refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) a).toLinearMap, α, fun e ↦ ?_⟩
    simpa using hX e

/-- Membership characterization of `linearVectorComplex` on `EuclideanSpace ℝ (Fin n)` via the
Fréchet–Riesz isomorphism `InnerProductSpace.toDual ℝ`. -/
theorem mem_linearVectorComplex_euclideanSpace_iff {n : ℕ} [Finite E]
    (v : E → EuclideanSpace ℝ (Fin n)) (X : E → SignType) :
    X ∈ linearVectorComplex v ↔
      ∃ a : EuclideanSpace ℝ (Fin n), ∀ e, X e = SignType.sign ⟪a, v e⟫_ℝ := by
  rw [mem_linearVectorComplex_iff]
  constructor
  · rintro ⟨f, hX⟩
    let a : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f.toContinuousLinearMap
    refine ⟨a, fun e ↦ ?_⟩
    simpa [a] using hX e
  · rintro ⟨a, hX⟩
    refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) a).toLinearMap, fun e ↦ ?_⟩
    simpa using hX e

end RealizableComplexes

/-! ### 3. Simplicity and Shattering Rank -/

section SimplicityAndRank

variable {E V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If `v : E → V` is injective into an arbitrary real vector space `V`, then
`affinePointComplex v` is simple. -/
theorem isSimple_affinePointComplex [Finite E] {v : E → V} (hv : Function.Injective v) :
    (affinePointComplex v).IsSimple := by
  let _ : Module.Free ℝ V := Module.Free.of_divisionRing ℝ V
  rw [isSimple_iff]
  constructor
  · intro e s
    rcases SignType.trichotomy s with rfl | rfl | rfl
    · refine ⟨fun x ↦ SignType.sign ((0 : V →ₗ[ℝ] ℝ) (v x) - 1), ⟨0, 1, fun _ ↦ rfl⟩, by simp⟩
    · refine ⟨fun x ↦ SignType.sign ((0 : V →ₗ[ℝ] ℝ) (v x) - 0), ⟨0, 0, fun _ ↦ rfl⟩, by simp⟩
    · refine ⟨fun x ↦ SignType.sign ((0 : V →ₗ[ℝ] ℝ) (v x) - (-1)),
        ⟨0, -1, fun _ ↦ rfl⟩, by simp⟩
  · intro e e' hee' s
    rcases SignType.trichotomy s with rfl | rfl | rfl
    · have hne : v e - v e' ≠ 0 := sub_ne_zero.mpr (hv.ne hee')
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ hne
      have hfne : f (v e) ≠ f (v e') := fun heq ↦ hf (by simp [heq])
      let α : ℝ := (f (v e) + f (v e')) / 2
      refine ⟨fun x ↦ SignType.sign (f (v x) - α), ⟨f, α, fun _ ↦ rfl⟩, ?_⟩
      dsimp only
      rcases lt_or_gt_of_ne hfne with hlt | hgt
      · have he_neg : f (v e) - α < 0 := by dsimp [α]; linarith
        have he'_pos : 0 < f (v e') - α := by dsimp [α]; linarith
        rw [sign_neg he_neg, sign_pos he'_pos]
        rfl
      · have he_pos : 0 < f (v e) - α := by dsimp [α]; linarith
        have he'_neg : f (v e') - α < 0 := by dsimp [α]; linarith
        rw [sign_pos he_pos, sign_neg he'_neg]
        rfl
    · refine ⟨fun x ↦ SignType.sign ((0 : V →ₗ[ℝ] ℝ) (v x) - 0), ⟨0, 0, fun _ ↦ rfl⟩, by simp⟩
    · refine ⟨fun x ↦ SignType.sign ((0 : V →ₗ[ℝ] ℝ) (v x) - (-1)),
        ⟨0, -1, fun _ ↦ rfl⟩, by simp⟩

/-- The shattering rank of a central linear covector complex `linearVectorComplex v` in a
finite-dimensional real vector space `V` is at most `Module.finrank ℝ V`. -/
theorem rank_linearVectorComplex_le_finrank [Finite E] [FiniteDimensional ℝ V] (v : E → V) :
    (linearVectorComplex v).rank ≤ Module.finrank ℝ V := by
  classical
  rw [rank_eq_sSup]
  refine csSup_le' ?_
  rintro _ ⟨A, rfl, hAshat⟩
  by_contra! hgt
  have hnot : ¬ LinearIndependent ℝ (fun a : A ↦ v a.val) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨w, hsum, a₀, ha₀⟩ := hnot
  rw [shatters_iff] at hAshat
  obtain ⟨X, hX, hXY⟩ := hAshat (fun a : A ↦ SignType.sign (w a))
  rw [mem_linearVectorComplex_iff] at hX
  obtain ⟨f, hXf⟩ := hX
  have hsign : ∀ a : A, SignType.sign (f (v a.val)) = SignType.sign (w a) := fun a ↦ by
    rw [← hXf a.val, hXY a]
  have hnonneg : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ w a * f (v a.val) := fun a _ ↦ by
    by_cases hwa : w a = 0
    · simp [hwa]
    · exact (mul_pos_of_sign_eq hwa (hsign a)).le
  have hpos : 0 < w a₀ * f (v a₀.val) := mul_pos_of_sign_eq ha₀ (hsign a₀)
  have hsum_pos : 0 < ∑ a : A, w a * f (v a.val) :=
    Finset.sum_pos' hnonneg ⟨a₀, Finset.mem_univ a₀, hpos⟩
  have hsum_zero : (∑ a : A, w a * f (v a.val)) = 0 := by
    calc
      (∑ a : A, w a * f (v a.val)) = f (∑ a : A, w a • v a.val) := by
        simp [map_sum, smul_eq_mul]
      _ = f 0 := by rw [hsum]
      _ = 0 := map_zero f
  linarith

/-- The shattering rank of an affine halfspace covector complex `affinePointComplex v` in a
finite-dimensional real vector space `V` is at most `Module.finrank ℝ V + 1`. -/
theorem rank_affinePointComplex_le_finrank_add_one [Finite E] [FiniteDimensional ℝ V]
    (v : E → V) :
    (affinePointComplex v).rank ≤ Module.finrank ℝ V + 1 := by
  classical
  rw [rank_eq_sSup]
  refine csSup_le' ?_
  rintro _ ⟨A, rfl, hAshat⟩
  by_contra! hgt
  let _ : Module.Free ℝ V := Module.Free.of_divisionRing ℝ V
  have hnot : ¬ LinearIndependent ℝ (fun a : A ↦ (v a.val, (1 : ℝ))) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Module.finrank_prod, Module.finrank_self, Fintype.card_coe] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨w, hsum, a₀, ha₀⟩ := hnot
  have hsumV : (∑ a : A, w a • v a.val) = 0 := by
    have h1 := congrArg Prod.fst hsum
    simpa [Prod.fst_sum] using h1
  have hsumR : (∑ a : A, w a) = 0 := by
    have h2 := congrArg Prod.snd hsum
    simpa [Prod.snd_sum, smul_eq_mul] using h2
  rw [shatters_iff] at hAshat
  obtain ⟨X, hX, hXY⟩ := hAshat (fun a : A ↦ SignType.sign (w a))
  rw [mem_affinePointComplex_iff] at hX
  obtain ⟨f, α, hXf⟩ := hX
  have hsign : ∀ a : A, SignType.sign (f (v a.val) - α) = SignType.sign (w a) := fun a ↦ by
    rw [← hXf a.val, hXY a]
  have hnonneg : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ w a * (f (v a.val) - α) := fun a _ ↦ by
    by_cases hwa : w a = 0
    · simp [hwa]
    · exact (mul_pos_of_sign_eq hwa (hsign a)).le
  have hpos : 0 < w a₀ * (f (v a₀.val) - α) := mul_pos_of_sign_eq ha₀ (hsign a₀)
  have hsum_pos : 0 < ∑ a : A, w a * (f (v a.val) - α) :=
    Finset.sum_pos' hnonneg ⟨a₀, Finset.mem_univ a₀, hpos⟩
  have hsum_zero : (∑ a : A, w a * (f (v a.val) - α)) = 0 := by
    calc
      (∑ a : A, w a * (f (v a.val) - α))
          = (∑ a : A, w a * f (v a.val)) - α * (∑ a : A, w a) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_comm α]
      _ = f (∑ a : A, w a • v a.val) - α * (∑ a : A, w a) := by
        simp [map_sum, smul_eq_mul]
      _ = 0 := by rw [hsumV, map_zero, hsumR, mul_zero, sub_zero]
  linarith

/-- If the image of `v : E → V` affinely spans `V`, then `(affinePointComplex v).rank` is at
least `Module.finrank ℝ V + 1`. -/
theorem finrank_add_one_le_rank_affinePointComplex_of_affineSpan_eq_top [Finite E]
    {v : E → V} (hspan : affineSpan ℝ (Set.range v) = ⊤) :
    Module.finrank ℝ V + 1 ≤ (affinePointComplex v).rank := by
  classical
  obtain ⟨s, hs_sub, b, hb_eq⟩ := AffineBasis.exists_affine_subbasis (k := ℝ) (V := V) hspan
  have hs_fin : s.Finite := (Set.finite_range v).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  have hcard_s : Fintype.card s = Module.finrank ℝ V + 1 := b.card_eq_finrank_add_one
  have hpick : ∀ x : s, ∃ e : E, v e = x.val := fun x ↦ hs_sub x.property
  let g : s → E := fun x ↦ (hpick x).choose
  have hg_spec : ∀ x : s, v (g x) = x.val := fun x ↦ (hpick x).choose_spec
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ hx
    apply Subtype.ext
    rw [← hg_spec x₁, ← hg_spec x₂, hx]
  let A : Finset E := Finset.univ.image g
  have hAcard : A.card = Module.finrank ℝ V + 1 := by
    rw [Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_univ, hcard_s]
  have hAshat : (affinePointComplex v).Shatters (A : Set E) := by
    rw [shatters_iff]
    intro Y
    have ha_pre : ∀ a : A, ∃ x : s, g x = a.val := fun a ↦ by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp a.property
      exact ⟨x, hx⟩
    let invA : A → s := fun a ↦ (ha_pre a).choose
    have hinvA : ∀ a : A, g (invA a) = a.val := fun a ↦ (ha_pre a).choose_spec
    let ys : s → ℝ := fun x ↦ if hx : g x ∈ A then ((Y ⟨g x, hx⟩ : ℤ) : ℝ) else 0
    have hys_eq : ∀ a : A, ys (invA a) = ((Y a : ℤ) : ℝ) := fun a ↦ by
      have hmem : g (invA a) ∈ A := (hinvA a).symm ▸ a.property
      simp only [ys, hmem, dite_true]
      exact congrArg (fun u ↦ ((Y u : ℤ) : ℝ)) (Subtype.ext (hinvA a))
    have hs_ne : Nonempty s := by
      rw [← Fintype.card_pos_iff, hcard_s]
      exact Nat.succ_pos _
    obtain ⟨x₀⟩ := hs_ne
    let basis0 := b.basisOf x₀
    let f : V →ₗ[ℝ] ℝ := basis0.constr ℝ (fun j ↦ ys j.val - ys x₀)
    let α : ℝ := f (b x₀) - ys x₀
    refine ⟨fun e ↦ SignType.sign (f (v e) - α), ⟨f, α, fun _ ↦ rfl⟩, fun a ↦ ?_⟩
    have hba : v a.val = b (invA a) := by
      have hv1 : v a.val = v (g (invA a)) := by rw [hinvA a]
      rw [hv1, hg_spec (invA a), hb_eq]
    have heval : f (b (invA a)) - α = ((Y a : ℤ) : ℝ) := by
      rw [← hys_eq a]
      by_cases hax : invA a = x₀
      · rw [hax]; ring
      · have hbasis : b (invA a) - b x₀ = basis0 ⟨invA a, hax⟩ := by
          rw [b.basisOf_apply x₀ ⟨invA a, hax⟩, vsub_eq_sub]
        have hmap : f (b (invA a) - b x₀) = ys (invA a) - ys x₀ := by
          rw [hbasis]
          simp [f]
        rw [map_sub] at hmap
        dsimp only [α]
        linarith
    dsimp only
    rw [hba, heval]
    rcases SignType.trichotomy (Y a) with h | h | h <;> simp [h]
  exact hAcard ▸ card_le_rank_of_shatters hAshat

/-- If the image of `v : E → V` affinely spans a finite-dimensional real vector space `V`, then
`(affinePointComplex v).rank = Module.finrank ℝ V + 1`. -/
theorem rank_affinePointComplex_eq_finrank_add_one [Finite E] [FiniteDimensional ℝ V]
    {v : E → V} (hspan : affineSpan ℝ (Set.range v) = ⊤) :
    (affinePointComplex v).rank = Module.finrank ℝ V + 1 :=
  le_antisymm (rank_affinePointComplex_le_finrank_add_one v)
    (finrank_add_one_le_rank_affinePointComplex_of_affineSpan_eq_top hspan)

end SimplicityAndRank

/-! ### 4. Cyclic-Difference Realization of `directedCircuit` and Collinear Minors -/

section CycleAndCollinear

private def finNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

private def finPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ i.pos⟩

private lemma finNext_finPrev {n : ℕ} (i : Fin n) : finNext (finPrev i) = i := by
  apply Fin.ext
  have hn : 1 ≤ n := i.pos
  dsimp only [finNext, finPrev]
  rw [Nat.mod_add_mod, show i.val + (n - 1) + 1 = i.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma finPrev_finNext {n : ℕ} (i : Fin n) : finPrev (finNext i) = i := by
  apply Fin.ext
  have hn : 1 ≤ n := i.pos
  dsimp only [finNext, finPrev]
  rw [Nat.mod_add_mod, show i.val + 1 + (n - 1) = i.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private def finNextEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := finNext
  invFun := finPrev
  left_inv := finPrev_finNext
  right_inv := finNext_finPrev

/-- The **cyclic-difference configuration** `e_i - e_{i + 1 mod n}` on `Fin n` in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def cycleBasisDiff (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1 - EuclideanSpace.single ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ 1

/-- Definitional unfolding of `CovectorComplex.cycleBasisDiff`. -/
theorem cycleBasisDiff_def (n : ℕ) (i : Fin n) :
    cycleBasisDiff n i =
      EuclideanSpace.single i 1 -
        EuclideanSpace.single ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ 1 := rfl

private theorem cycleBasisDiff_eq (n : ℕ) (i : Fin n) :
    cycleBasisDiff n i = EuclideanSpace.single i 1 - EuclideanSpace.single (finNext i) 1 := rfl

/-- The inner product of `a : EuclideanSpace ℝ (Fin n)` with `cycleBasisDiff n i` equals
`a i - a ⟨(i.val + 1) % n, ...⟩`. -/
theorem inner_cycleBasisDiff (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪a, cycleBasisDiff n i⟫_ℝ = a i - a ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := by
  simp [cycleBasisDiff, inner_sub_right, EuclideanSpace.inner_single_right]

/-- The cyclic-difference vectors sum to zero: `∑ i : Fin n, cycleBasisDiff n i = 0`. -/
theorem sum_cycleBasisDiff (n : ℕ) : (∑ i : Fin n, cycleBasisDiff n i) = 0 := by
  simp_rw [cycleBasisDiff_eq, Finset.sum_sub_distrib]
  have heq : (∑ i : Fin n, EuclideanSpace.single (finNext i) (1 : ℝ)) =
      ∑ j : Fin n, EuclideanSpace.single j (1 : ℝ) :=
    Fintype.sum_equiv (finNextEquiv n) _ _ (fun _ ↦ rfl)
  rw [heq, sub_self]

/-- The central linear covector complex of `cycleBasisDiff n` equals `directedCircuit (Fin n)`. -/
theorem linearVectorComplex_cycleBasisDiff_eq (n : ℕ) :
    linearVectorComplex (cycleBasisDiff n) = directedCircuit (Fin n) := by
  classical
  ext X
  rw [mem_covectors_iff, mem_linearVectorComplex_euclideanSpace_iff, mem_covectors_iff,
    mem_directedCircuit_iff]
  constructor
  · rintro ⟨a, hX⟩
    by_cases hzero : ∀ i : Fin n, ⟪a, cycleBasisDiff n i⟫_ℝ = 0
    · left
      ext i
      rw [hX i, hzero i, sign_zero, Pi.zero_apply]
    · push Not at hzero
      obtain ⟨k, hk⟩ := hzero
      have hsum : (∑ i : Fin n, ⟪a, cycleBasisDiff n i⟫_ℝ) = 0 := by
        rw [← inner_sum, sum_cycleBasisDiff, inner_zero_right]
      have hex_neg_pos :
          (∃ i : Fin n, 0 < ⟪a, cycleBasisDiff n i⟫_ℝ) ∧
            (∃ j : Fin n, ⟪a, cycleBasisDiff n j⟫_ℝ < 0) := by
        rcases lt_or_gt_of_ne hk with hkn | hkp
        · refine ⟨?_, ⟨k, hkn⟩⟩
          by_contra! hnonpos
          have hle : ∑ i : Fin n, ⟪a, cycleBasisDiff n i⟫_ℝ < 0 :=
            Finset.sum_neg' (fun i _ ↦ hnonpos i) ⟨k, Finset.mem_univ k, hkn⟩
          linarith
        · refine ⟨⟨k, hkp⟩, ?_⟩
          by_contra! hnonneg
          have hgt : 0 < ∑ i : Fin n, ⟪a, cycleBasisDiff n i⟫_ℝ :=
            Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨k, Finset.mem_univ k, hkp⟩
          linarith
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hex_neg_pos
      exact Or.inr ⟨⟨i, by rw [hX i, sign_pos hi]⟩, ⟨j, by rw [hX j, sign_neg hj]⟩⟩
  · rintro (rfl | ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩⟩)
    · exact ⟨0, fun i ↦ by simp⟩
    · let Pfin : Finset (Fin n) := Finset.univ.filter (fun i ↦ X i = 1)
      let Nfin : Finset (Fin n) := Finset.univ.filter (fun i ↦ X i = -1)
      have hPne : Pfin.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩⟩
      have hNne : Nfin.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
      have hPpos : (0 : ℝ) < Pfin.card := Nat.cast_pos.mpr hPne.card_pos
      have hNpos : (0 : ℝ) < Nfin.card := Nat.cast_pos.mpr hNne.card_pos
      let d : Fin n → ℝ := fun i ↦
        if X i = 1 then (1 : ℝ) / Pfin.card else if X i = -1 then -(1 : ℝ) / Nfin.card else 0
      have hd_sign : ∀ i, SignType.sign (d i) = X i := fun i ↦ by
        rcases SignType.trichotomy (X i) with h | h | h
        · have hneg : -(1 : ℝ) / Nfin.card < 0 := div_neg_of_neg_of_pos (by norm_num) hNpos
          rw [show d i = -(1 : ℝ) / Nfin.card by simp [d, h]]
          exact (sign_neg hneg).trans h.symm
        · simp [d, h]
        · have hpos : (0 : ℝ) < (1 : ℝ) / Pfin.card := div_pos one_pos hPpos
          rw [show d i = (1 : ℝ) / Pfin.card by simp [d, h]]
          exact (sign_pos hpos).trans h.symm
      have hd_sum : (∑ i : Fin n, d i) = 0 := by
        have hsplit : ∀ i : Fin n,
            d i = (if i ∈ Pfin then (1 : ℝ) / Pfin.card else 0) +
              (if i ∈ Nfin then -(1 : ℝ) / Nfin.card else 0) := fun i ↦ by
          by_cases h1 : X i = 1
          · have _hn1 : X i ≠ -1 := by rw [h1]; decide
            simp [d, Pfin, Nfin, h1]
          · by_cases hn1 : X i = -1 <;> simp [d, Pfin, Nfin, h1, hn1]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hP0 : (Pfin.card : ℝ) ≠ 0 := hPpos.ne'
        have hN0 : (Nfin.card : ℝ) ≠ 0 := hNpos.ne'
        field_simp [hP0, hN0]
        ring
      let pref : ℕ → ℝ := fun k ↦ ∑ j : Fin n, if j.val < k then -d j else 0
      have hpref_zero : pref 0 = 0 := by simp [pref]
      have hpref_n : pref n = 0 := by
        have hlt : ∀ j : Fin n, j.val < n := Fin.isLt
        simp [pref, hlt, hd_sum]
      have hpref_step : ∀ k, k < n → ∀ j : Fin n, j.val = k →
          pref k - pref (k + 1) = d j := fun k _ j hj ↦ by
        have hlt_succ : ∀ x : Fin n,
            (if x.val < k + 1 then -d x else 0) =
              (if x.val < k then -d x else 0) + (if x = j then -d x else 0) := fun x ↦ by
          by_cases hxj : x = j
          · subst hxj; simp [hj]
          · have hxne : x.val ≠ k := fun h ↦ hxj (Fin.ext (h.trans hj.symm))
            split_ifs with h1 h2
            · simp
            · omega
            · omega
            · simp
        simp only [pref, hlt_succ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        ring
      let a : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ pref i.val)
      refine ⟨a, fun i ↦ ?_⟩
      rw [inner_cycleBasisDiff]
      have hai : a i = pref i.val := rfl
      have hanext : a ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ = pref ((i.val + 1) % n) := rfl
      rw [hai, hanext]
      have hdiff : pref i.val - pref ((i.val + 1) % n) = d i := by
        by_cases hlast : i.val + 1 = n
        · rw [hlast, Nat.mod_self, hpref_zero, sub_zero]
          have := hpref_step i.val i.isLt i rfl
          rw [hlast, hpref_n, sub_zero] at this
          exact this
        · have hlt : i.val + 1 < n := lt_of_le_of_ne i.isLt hlast
          rw [Nat.mod_eq_of_lt hlt]
          exact hpref_step i.val i.isLt i rfl
      rw [hdiff, hd_sign i]

/-- For every `n : ℕ`, `allPos (Fin n)` is a tope of `affinePointComplex (cycleBasisDiff n)`. -/
theorem allPos_mem_topes_affinePointComplex_cycleBasisDiff (n : ℕ) :
    allPos (Fin n) ∈ (affinePointComplex (cycleBasisDiff n)).topes := by
  refine ⟨⟨0, -1, fun i ↦ ?_⟩, isFullSupport_allPos (Fin n)⟩
  simp

/-- For `1 ≤ n`, the full cyclic-difference family `cycleBasisDiff n` is linearly dependent. -/
theorem not_linearIndependent_cycleBasisDiff {n : ℕ} (hn : 1 ≤ n) :
    ¬ LinearIndependent ℝ (cycleBasisDiff n) := by
  intro hli
  rw [Fintype.linearIndependent_iff] at hli
  have hone : (1 : Fin n → ℝ) ⟨0, hn⟩ = 0 :=
    hli 1 (by simpa using sum_cycleBasisDiff n) ⟨0, hn⟩
  norm_num at hone

/-- Any proper subset `S` (`S.card < n`) of `cycleBasisDiff n` is linearly independent. -/
theorem linearIndependent_cycleBasisDiff_of_lt {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n) :
    LinearIndependent ℝ (fun s : S ↦ cycleBasisDiff n s.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum s₀
  have hlt_univ : S.card < (Finset.univ : Finset (Fin n)).card := by simpa using hS
  obtain ⟨k₀, -, hk₀S⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  let c' : Fin n → ℝ := fun i ↦ if h : i ∈ S then c ⟨i, h⟩ else 0
  have hc'_k0 : c' k₀ = 0 := by simp [c', hk₀S]
  have hsum_full : (∑ i : Fin n, c' i • cycleBasisDiff n i) = 0 := by
    have hsub : (∑ i : Fin n, c' i • cycleBasisDiff n i) =
        ∑ s : S, c s • cycleBasisDiff n s.val := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [c', hi]),
        ← Finset.sum_coe_sort S (fun i ↦ c' i • cycleBasisDiff n i)]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [c', s.property]
    rw [hsub, hsum]
  have hstep : ∀ i : Fin n, c' (finNext i) = c' i := by
    intro i
    have hsplit : (∑ j : Fin n, c' j • cycleBasisDiff n j) =
        ∑ j : Fin n, (c' j - c' (finPrev j)) • EuclideanSpace.single j (1 : ℝ) := by
      simp_rw [cycleBasisDiff_eq, smul_sub, Finset.sum_sub_distrib]
      have hre : (∑ j : Fin n, c' j • EuclideanSpace.single (finNext j) (1 : ℝ)) =
          ∑ j : Fin n, c' (finPrev j) • EuclideanSpace.single j (1 : ℝ) :=
        Fintype.sum_equiv (finNextEquiv n) _ _ fun j ↦ by
          change c' j • EuclideanSpace.single (finNext j) (1 : ℝ) =
            c' (finPrev (finNext j)) • EuclideanSpace.single (finNext j) (1 : ℝ)
          rw [finPrev_finNext]
      rw [hre, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_smul]
    rw [hsplit] at hsum_full
    have hdot := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦
      ⟪EuclideanSpace.single (finNext i) (1 : ℝ), v⟫_ℝ) hsum_full
    simp only [inner_sum, inner_smul_right, EuclideanSpace.inner_single_left, inner_zero_right]
      at hdot
    have hsingle : ∀ j : Fin n, (c' j - c' (finPrev j)) *
        ((starRingEnd ℝ) 1 * (EuclideanSpace.single j (1 : ℝ) :
          EuclideanSpace ℝ (Fin n)).ofLp (finNext i)) =
          if j = finNext i then c' (finNext i) - c' i else 0 := fun j ↦ by
      by_cases hj : j = finNext i
      · subst hj; simp [finPrev_finNext]
      · simp [hj, Ne.symm hj]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
    linarith
  have hconst : ∀ m : ℕ, c' ⟨(k₀.val + m) % n, Nat.mod_lt _ k₀.pos⟩ = 0 := by
    intro m
    induction m with
    | zero => simpa [Nat.mod_eq_of_lt k₀.isLt] using hc'_k0
    | succ m ih =>
      have heq : (⟨(k₀.val + (m + 1)) % n, Nat.mod_lt _ k₀.pos⟩ : Fin n) =
          finNext ⟨(k₀.val + m) % n, Nat.mod_lt _ k₀.pos⟩ := by
        apply Fin.ext
        dsimp only [finNext, Fin.val_mk]
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      rw [heq, hstep, ih]
  have hs_val := hconst ((n - k₀.val) + s₀.val.val)
  have hmod : (k₀.val + ((n - k₀.val) + s₀.val.val)) % n = s₀.val.val := by
    have _hle : k₀.val ≤ n := k₀.isLt.le
    rw [show k₀.val + ((n - k₀.val) + s₀.val.val) = n + s₀.val.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt s₀.val.isLt]
  have hs0_eq : (⟨(k₀.val + ((n - k₀.val) + s₀.val.val)) % n, Nat.mod_lt _ k₀.pos⟩ : Fin n) =
      s₀.val := Fin.ext hmod
  rw [hs0_eq] at hs_val
  simpa [c', s₀.property] using hs_val

/-- For `1 ≤ n`, any `(n - 1)`-element subset of `cycleBasisDiff n` is linearly independent. -/
theorem linearIndependent_cycleBasisDiff_of_card_eq_sub_one {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n)} (hS : S.card = n - 1) :
    LinearIndependent ℝ (fun s : S ↦ cycleBasisDiff n s.val) :=
  linearIndependent_cycleBasisDiff_of_lt (by omega)

/-- The **collinear four-point configuration** `{1, 2, 3, 4} ⊂ ℝ` indexed by `Fin 4`. -/
@[expose]
def collinearFour : Fin 4 → ℝ := fun i ↦ (i.val + 1 : ℝ)

/-- Definitional unfolding of `CovectorComplex.collinearFour`. -/
theorem collinearFour_def (i : Fin 4) : collinearFour i = (i.val + 1 : ℝ) := rfl

private lemma collinearFour_val :
    collinearFour 0 = 1 ∧ collinearFour 1 = 2 ∧ collinearFour 2 = 3 ∧ collinearFour 3 = 4 := by
  simp only [collinearFour]
  norm_num

/-- `collinearFour` is injective. -/
theorem collinearFour_injective : Function.Injective collinearFour := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> (try rfl) <;> norm_num [collinearFour_val] at hij

/-- The image of `collinearFour` affinely spans `ℝ`. -/
theorem affineSpan_range_collinearFour : affineSpan ℝ (Set.range collinearFour) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx0 : collinearFour 0 ∈ affineSpan ℝ (Set.range collinearFour) :=
    subset_affineSpan ℝ _ ⟨0, rfl⟩
  have hx1 : collinearFour 1 ∈ affineSpan ℝ (Set.range collinearFour) :=
    subset_affineSpan ℝ _ ⟨1, rfl⟩
  have heq : x = (x - 1) • (collinearFour 1 -ᵥ collinearFour 0) +ᵥ collinearFour 0 := by
    simp [collinearFour_val, vsub_eq_sub, vadd_eq_add]
    ring
  rw [heq]
  exact AffineSubspace.vadd_mem_of_mem_direction
    ((affineSpan ℝ (Set.range collinearFour)).direction.smul_mem _
      (AffineSubspace.vsub_mem_direction hx1 hx0)) hx0

/-- `affinePointComplex collinearFour` has shattering rank `2`. -/
theorem rank_affinePointComplex_collinearFour : (affinePointComplex collinearFour).rank = 2 := by
  rw [rank_affinePointComplex_eq_finrank_add_one affineSpan_range_collinearFour,
    Module.finrank_self]

/-- Deleting index `1` (`v₁ = 2`) from `affinePointComplex collinearFour` preserves rank `2`. -/
theorem rank_delete_collinearFour_one :
    ((affinePointComplex collinearFour).delete ({(1 : Fin 4)} : Set (Fin 4))).rank = 2 := by
  rw [delete_eq_restrict, affinePointComplex_restrict]
  refine rank_affinePointComplex_eq_finrank_add_one ?_ |>.trans (by simp [Module.finrank_self])
  rw [eq_top_iff]
  intro x _
  let S : Set ℝ := Set.range fun a : ↥(({(1 : Fin 4)} : Set (Fin 4))ᶜ) ↦ collinearFour a.val
  have hx0 : collinearFour 0 ∈ affineSpan ℝ S := subset_affineSpan ℝ _ ⟨⟨0, by decide⟩, rfl⟩
  have hx2 : collinearFour 2 ∈ affineSpan ℝ S := subset_affineSpan ℝ _ ⟨⟨2, by decide⟩, rfl⟩
  have heq : x = ((x - 1) / 2) • (collinearFour 2 -ᵥ collinearFour 0) +ᵥ collinearFour 0 := by
    simp [collinearFour_val, vsub_eq_sub, vadd_eq_add]
    ring
  rw [heq]
  exact AffineSubspace.vadd_mem_of_mem_direction
    ((affineSpan ℝ S).direction.smul_mem _ (AffineSubspace.vsub_mem_direction hx2 hx0)) hx0

/-- The pattern `(+, +, -)` on `{1, 3, 4}` belongs to
`(affinePointComplex collinearFour).delete {1}`. -/
theorem posPosNeg_mem_delete_collinearFour_one :
    (fun e : ↥(({(1 : Fin 4)} : Set (Fin 4))ᶜ) ↦ if e.val = 3 then (-1 : SignType) else 1) ∈
      (affinePointComplex collinearFour).delete ({(1 : Fin 4)} : Set (Fin 4)) := by
  refine ⟨fun x ↦ SignType.sign ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (collinearFour x) - (-7 / 2)),
    ⟨-LinearMap.id, -7 / 2, fun _ ↦ rfl⟩, ?_⟩
  intro ⟨i, hi⟩
  have hi1 : i ≠ 1 := fun h ↦ hi (by subst h; exact Set.mem_singleton 1)
  fin_cases i
  · dsimp only [collinearFour, LinearMap.neg_apply, LinearMap.id_apply]
    rw [sign_pos (by norm_num)]; simp
  · exact False.elim (hi1 rfl)
  · dsimp only [collinearFour, LinearMap.neg_apply, LinearMap.id_apply]
    rw [sign_pos (by norm_num)]; simp
  · dsimp only [collinearFour, LinearMap.neg_apply, LinearMap.id_apply]
    rw [sign_neg (by norm_num)]; simp

private lemma collinearFour_contract_one_alpha {X : Fin 4 → SignType} {f : ℝ →ₗ[ℝ] ℝ} {α : ℝ}
    (hX : ∀ e, X e = SignType.sign (f (collinearFour e) - α))
    (hzero : ∀ e ∈ ({(1 : Fin 4)} : Set (Fin 4)), X e = 0) : α = f 2 := by
  have h1 : SignType.sign (f 2 - α) = 0 := by
    have h0 := hzero 1 (Set.mem_singleton 1)
    rw [hX 1, collinearFour_val.2.1] at h0
    exact h0
  linarith [sign_eq_zero_iff.mp h1]

/-- The pattern `(+, +, -)` on `{1, 3, 4}` does not belong to
`(affinePointComplex collinearFour).contract {1}`. -/
theorem posPosNeg_notMem_contract_collinearFour_one :
    (fun e : ↥(({(1 : Fin 4)} : Set (Fin 4))ᶜ) ↦ if e.val = 3 then (-1 : SignType) else 1) ∉
      (affinePointComplex collinearFour).contract ({(1 : Fin 4)} : Set (Fin 4)) := by
  rintro ⟨X, ⟨f, α, hX⟩, hzero, hY⟩
  have hα := collinearFour_contract_one_alpha hX hzero
  have h0 : SignType.sign (f 1 - f 2) = 1 := by
    have := hY ⟨0, by decide⟩
    rw [hX 0, collinearFour_val.1, hα] at this
    simpa using this.symm
  have h2 : SignType.sign (f 3 - f 2) = 1 := by
    have := hY ⟨2, by decide⟩
    rw [hX 2, collinearFour_val.2.2.1, hα] at this
    simpa using this.symm
  have hf1 : 0 < f 1 - f 2 := sign_eq_one_iff.mp h0
  have hf3 : 0 < f 3 - f 2 := sign_eq_one_iff.mp h2
  have hlin : (f 1 - f 2) + (f 3 - f 2) = 0 := by
    calc
      (f 1 - f 2) + (f 3 - f 2) = f ((1 + 3) - (2 + 2)) := by
        simp only [map_sub, map_add]; ring
      _ = f 0 := by norm_num
      _ = 0 := map_zero f
  linarith

/-- Exact characterization of the covectors of `(affinePointComplex collinearFour).contract {1}`:
precisely `{0, (-, +, +), (+, -, -)}` on `{0, 2, 3}` (points `1, 3, 4`). -/
theorem mem_contract_collinearFour_one_iff
    (Y : ↥(({(1 : Fin 4)} : Set (Fin 4))ᶜ) → SignType) :
    Y ∈ (affinePointComplex collinearFour).contract ({(1 : Fin 4)} : Set (Fin 4)) ↔
      Y = 0 ∨
        Y = (fun e ↦ if e.val = 0 then -1 else 1) ∨
        Y = (fun e ↦ if e.val = 0 then 1 else -1) := by
  constructor
  · rintro ⟨X, ⟨f, α, hX⟩, hzero, hY⟩
    have hα := collinearFour_contract_one_alpha hX hzero
    have hmul : ∀ t : ℝ, f t = t * f 1 := fun t ↦ by
      simpa [smul_eq_mul] using map_smul f t 1
    have hval : ∀ i : Fin 4, X i = SignType.sign ((collinearFour i - 2) * f 1) := fun i ↦ by
      rw [hX i, hα, hmul (collinearFour i), hmul 2]
      ring_nf
    rcases lt_trichotomy (f 1) 0 with hfneg | hf0 | hfpos
    · right; right
      ext ⟨i, hi⟩
      rw [hY ⟨i, hi⟩, hval i]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, collinearFour_val.1]
        exact sign_pos (by linarith)
      · exact False.elim (hi (Set.mem_singleton 1))
      · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, collinearFour_val.2.2.1]
        exact sign_neg (by linarith)
      · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, collinearFour_val.2.2.2]
        exact sign_neg (by linarith)
    · left
      ext ⟨i, hi⟩
      rw [hY ⟨i, hi⟩, hval i, hf0]
      simp
    · right; left
      ext ⟨i, hi⟩
      rw [hY ⟨i, hi⟩, hval i]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, collinearFour_val.1]
        exact sign_neg (by linarith)
      · exact False.elim (hi (Set.mem_singleton 1))
      · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, collinearFour_val.2.2.1]
        exact sign_pos (by linarith)
      · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, collinearFour_val.2.2.2]
        exact sign_pos (by linarith)
  · rintro (rfl | rfl | rfl)
    · exact isOrientedMatroid_contract (isOrientedMatroid_affinePointComplex collinearFour) _
    · refine ⟨fun i ↦ SignType.sign ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (collinearFour i) - 2),
        ⟨LinearMap.id, 2, fun _ ↦ rfl⟩, ?_, ?_⟩
      · intro i hi; rw [Set.mem_singleton_iff.mp hi]; simp [collinearFour_val]
      · intro ⟨i, hi⟩
        have hi1 : i ≠ 1 := fun h ↦ hi (by subst h; exact Set.mem_singleton 1)
        fin_cases i
        · dsimp only [collinearFour, LinearMap.id_apply]; rw [sign_neg (by norm_num)]; simp
        · exact False.elim (hi1 rfl)
        · dsimp only [collinearFour, LinearMap.id_apply]; rw [sign_pos (by norm_num)]; simp
        · dsimp only [collinearFour, LinearMap.id_apply]; rw [sign_pos (by norm_num)]; simp
    · refine ⟨fun i ↦ SignType.sign ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (collinearFour i) - (-2)),
        ⟨-LinearMap.id, -2, fun _ ↦ rfl⟩, ?_, ?_⟩
      · intro i hi; rw [Set.mem_singleton_iff.mp hi]; simp [collinearFour_val]
      · intro ⟨i, hi⟩
        have hi1 : i ≠ 1 := fun h ↦ hi (by subst h; exact Set.mem_singleton 1)
        fin_cases i
        · dsimp only [collinearFour, LinearMap.neg_apply, LinearMap.id_apply]
          rw [sign_pos (by norm_num)]; simp
        · exact False.elim (hi1 rfl)
        · dsimp only [collinearFour, LinearMap.neg_apply, LinearMap.id_apply]
          rw [sign_neg (by norm_num)]; simp
        · dsimp only [collinearFour, LinearMap.neg_apply, LinearMap.id_apply]
          rw [sign_neg (by norm_num)]; simp

/-- Contracting `{1}` (`v₁ = 2`) in `affinePointComplex collinearFour` drops the shattering rank
from `2` to `1`. -/
theorem rank_contract_collinearFour_one :
    ((affinePointComplex collinearFour).contract ({(1 : Fin 4)} : Set (Fin 4))).rank = 1 := by
  classical
  let e0 : ↥(({(1 : Fin 4)} : Set (Fin 4))ᶜ) := ⟨0, by decide⟩
  have h1_le : 1 ≤ ((affinePointComplex collinearFour).contract
      ({(1 : Fin 4)} : Set (Fin 4))).rank := by
    have hshat : ((affinePointComplex collinearFour).contract
        ({(1 : Fin 4)} : Set (Fin 4))).Shatters (({e0} : Finset _) : Set _) := by
      rw [shatters_iff]
      intro Z
      have he0mem : e0 ∈ ({e0} : Finset _) := Finset.mem_singleton_self e0
      rcases SignType.trichotomy (Z ⟨e0, he0mem⟩) with h | h | h
      · refine ⟨fun e ↦ if e.val = 0 then -1 else 1,
          (mem_contract_collinearFour_one_iff _).mpr (Or.inr (Or.inl rfl)), fun a ↦ ?_⟩
        have ha : a = ⟨e0, he0mem⟩ := Subtype.ext (Finset.mem_singleton.mp a.property)
        rw [ha, h]; rfl
      · refine ⟨0, (mem_contract_collinearFour_one_iff _).mpr (Or.inl rfl), fun a ↦ ?_⟩
        have ha : a = ⟨e0, he0mem⟩ := Subtype.ext (Finset.mem_singleton.mp a.property)
        rw [ha, h]; rfl
      · refine ⟨fun e ↦ if e.val = 0 then 1 else -1,
          (mem_contract_collinearFour_one_iff _).mpr (Or.inr (Or.inr rfl)), fun a ↦ ?_⟩
        have ha : a = ⟨e0, he0mem⟩ := Subtype.ext (Finset.mem_singleton.mp a.property)
        rw [ha, h]; rfl
    simpa using card_le_rank_of_shatters hshat
  have h_le1 : ((affinePointComplex collinearFour).contract
      ({(1 : Fin 4)} : Set (Fin 4))).rank ≤ 1 := by
    rw [rank_eq_sSup]
    refine csSup_le' ?_
    rintro _ ⟨A, rfl, hAshat⟩
    by_contra! hgt
    obtain ⟨a, haA, b, hbA, hab⟩ := Finset.one_lt_card.mp hgt
    rw [shatters_iff] at hAshat
    obtain ⟨Y, hY, hYab⟩ := hAshat (fun x : A ↦ if x.val = a then 1 else 0)
    have hYa : Y a = 1 := by simpa using hYab ⟨a, haA⟩
    have hYb : Y b = 0 := by simpa [hab.symm] using hYab ⟨b, hbA⟩
    rcases (mem_contract_collinearFour_one_iff Y).mp hY with rfl | rfl | rfl
    · simp at hYa
    · by_cases hb0 : b.val = 0 <;> simp [hb0] at hYb
    · by_cases hb0 : b.val = 0 <;> simp [hb0] at hYb
  exact le_antisymm h_le1 h1_le

/-- `allPos (Fin 4)` is a tope of `affinePointComplex collinearFour`. -/
theorem allPos_mem_topes_affinePointComplex_collinearFour :
    allPos (Fin 4) ∈ (affinePointComplex collinearFour).topes :=
  ⟨⟨0, -1, fun _ ↦ by simp⟩, isFullSupport_allPos (Fin 4)⟩

/-- `allPos` fails to be a tope of `(affinePointComplex collinearFour).contract {1}` even though
`allPos (Fin 4)` is a tope of `affinePointComplex collinearFour`. -/
theorem allPos_notMem_topes_contract_collinearFour_one :
    allPos ↥(({(1 : Fin 4)} : Set (Fin 4))ᶜ) ∉
      ((affinePointComplex collinearFour).contract ({(1 : Fin 4)} : Set (Fin 4))).topes := by
  intro hmem
  rcases (mem_contract_collinearFour_one_iff _).mp hmem.1 with h0 | h1 | h2
  · have := congr_fun h0 ⟨0, by decide⟩; simp at this
  · have := congr_fun h1 ⟨0, by decide⟩; simp at this
  · have := congr_fun h2 ⟨2, by decide⟩; simp at this

/-- For `D = {0, 1}` in `collinearFour`, `allPos` is not a tope of the contraction by `Dᶜ = {2, 3}`,
because an affine function on `ℝ` vanishing at `3` and `4` must vanish identically. -/
theorem allPos_notMem_topes_contract_collinearFour_compl_pair :
    allPos ↥((({(0 : Fin 4), 1} : Set (Fin 4))ᶜ)ᶜ) ∉
      ((affinePointComplex collinearFour).contract
        (({(0 : Fin 4), 1} : Set (Fin 4))ᶜ)).topes := by
  intro hmem
  obtain ⟨X, ⟨f, α, hX⟩, hzero, hpos⟩ := (allPos_mem_topes_contract_iff _ _).mp hmem
  have h2 : f 3 - α = 0 := by
    have h := hzero 2 (by simp)
    rw [hX 2, collinearFour_val.2.2.1] at h
    exact sign_eq_zero_iff.mp h
  have h3 : f 4 - α = 0 := by
    have h := hzero 3 (by simp)
    rw [hX 3, collinearFour_val.2.2.2] at h
    exact sign_eq_zero_iff.mp h
  have hf1 : f 1 = 0 := by
    have hf34 : f 4 - f 3 = 0 := by linarith
    have heq : (4 : ℝ) - 3 = 1 := by norm_num
    rw [← map_sub, heq] at hf34
    exact hf34
  have hf3 : f 3 = 0 := by
    have := map_smul f (3 : ℝ) 1
    simpa [smul_eq_mul, hf1] using this
  have hα : α = 0 := by linarith
  have h0_eq := hpos 0 (by simp)
  rw [hX 0, collinearFour_val.1, hf1, hα, sub_zero, sign_zero] at h0_eq
  cases h0_eq

/-- For `C = {0, 1, 2}` in `collinearFour`, `allPos` IS a tope of the contraction by `Cᶜ = {3}`,
witnessing non-monotonicity of contraction separation (`D ⊆ C` with `allPos ∉ M / Dᶜ` yet
`allPos ∈ M / Cᶜ`). -/
theorem allPos_mem_topes_contract_collinearFour_compl_triple :
    allPos ↥((({(0 : Fin 4), 1, 2} : Set (Fin 4))ᶜ)ᶜ) ∈
      ((affinePointComplex collinearFour).contract
        (({(0 : Fin 4), 1, 2} : Set (Fin 4))ᶜ)).topes := by
  refine (allPos_mem_topes_contract_iff _ _).mpr ?_
  refine ⟨fun i ↦ SignType.sign ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (collinearFour i) - (-4)),
    ⟨-LinearMap.id, -4, fun _ ↦ rfl⟩, ?_, ?_⟩
  · intro i hi
    have hi3 : i = 3 := by fin_cases i <;> simp at hi ⊢
    subst hi3
    simp [collinearFour_val]
  · intro i hi
    simp only [Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl <;>
    · dsimp only [collinearFour, LinearMap.neg_apply, LinearMap.id_apply]
      exact sign_pos (by norm_num)

end CycleAndCollinear

end CovectorComplex

end PaperLib

end
