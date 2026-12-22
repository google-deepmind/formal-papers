module

public import PaperLib.GroupTheory.Coxeter.AffineDominance
public import PaperLib.GroupTheory.Coxeter.FiniteCriterion
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Compact Hyperbolic Coxeter Matrices and Humphreys' Classification

This module develops Lorentzian and compact hyperbolic Coxeter matrices together with Humphreys'
classification (Humphreys 1990, Section 6.8) of finitely generated irreducible Coxeter groups
whose proper standard parabolic subgroups are all finite, completely under standard Lean axioms.

## Main declarations

* `CoxeterMatrix.IsLorentzianGeometricForm`, `CoxeterMatrix.isLorentzianGeometricForm_def`,
  `CoxeterMatrix.isLorentzianGeometricForm_iff`: Lorentzian signature `(n - 1, 1)` of the
  canonical bilinear form `M.geometricForm` on `B →₀ ℝ`, nondegeneracy
  (`CoxeterMatrix.IsLorentzianGeometricForm.nondegenerate`,
  `CoxeterMatrix.IsLorentzianGeometricForm.toDual`), and positive definiteness on the orthogonal
  complement of any negative vector.
* `CoxeterMatrix.IsCompactHyperbolic`, `CoxeterMatrix.isCompactHyperbolic_def`,
  `CoxeterMatrix.isCompactHyperbolic_iff`: irreducible Lorentzian Coxeter matrices whose dual cone
  lies strictly inside the negative cone of `M.geometricForm`, together with the chamber bridge
  `CoxeterSystem.isCompactHyperbolic_iff_fundamentalChamber` and mutual exclusivity results against
  positive-definite and irreducible affine types.
* `CoxeterMatrix.IsPosDefGeometricForm.comap`,
  `CoxeterMatrix.IsIrreducibleAffine.isPosDefGeometricForm_comap_of_ssubset`,
  `CoxeterMatrix.IsCompactHyperbolic.isPosDefGeometricForm_comap_of_ne_univ`,
  `CoxeterSystem.finite_parabolic_of_isIrreducibleAffine_of_ne_univ`,
  `CoxeterSystem.finite_parabolic_of_isCompactHyperbolic_of_ne_univ`: finiteness of all proper
  standard parabolic subgroups for finite, irreducible affine, and compact hyperbolic types.
* `CoxeterMatrix.isPosDef_or_isIrreducibleAffine_or_isCompactHyperbolic_of_forall_proper_isPosDef`,
  `CoxeterMatrix.forall_proper_isPosDef_iff`,
  `CoxeterSystem.forall_proper_parabolic_finite_iff`: Humphreys' trichotomy characterizing
  irreducible finite-rank Coxeter systems whose proper parabolic subgroups are all finite.
* Non-vacuity and sharpness witnesses under standard Lean axioms: the compact hyperbolic `(2, 3, 7)`
  triangle group (`CoxeterMatrix.triangle237`, `CoxeterMatrix.isCompactHyperbolic_triangle237`),
  the non-compact hyperbolic `(2, 3, ∞)` triangle group (`CoxeterMatrix.triangle23Inf`, Lorentzian
  yet not compact hyperbolic), and negative witnesses on `CoxeterMatrix.infiniteDihedral` and
  `CoxeterMatrix.A 2`.

## References

* Robert Nicolaides, Peter Rowley, *The Deletion Order and Coxeter Groups*, arXiv:2407.07881
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterMatrix

section LorentzianAndCompactHyperbolic

variable {B : Type*}

/-- A Coxeter matrix `M : CoxeterMatrix B` has a Lorentzian geometric form if there exists a
timelike vector `v₀ : B →₀ ℝ` (`M.geometricForm v₀ v₀ < 0`) whose `M.geometricForm`-orthogonal
complement is positive definite. -/
def IsLorentzianGeometricForm (M : CoxeterMatrix B) : Prop :=
  ∃ v₀ : B →₀ ℝ, M.geometricForm v₀ v₀ < 0 ∧
    ∀ u : B →₀ ℝ, u ≠ 0 → M.geometricForm v₀ u = 0 → 0 < M.geometricForm u u

theorem isLorentzianGeometricForm_def (M : CoxeterMatrix B) :
    M.IsLorentzianGeometricForm =
      (∃ v₀ : B →₀ ℝ, M.geometricForm v₀ v₀ < 0 ∧
        ∀ u : B →₀ ℝ, u ≠ 0 → M.geometricForm v₀ u = 0 → 0 < M.geometricForm u u) := (rfl)

theorem isLorentzianGeometricForm_iff {M : CoxeterMatrix B} :
    M.IsLorentzianGeometricForm ↔
      ∃ v₀ : B →₀ ℝ, M.geometricForm v₀ v₀ < 0 ∧
        ∀ u : B →₀ ℝ, u ≠ 0 → M.geometricForm v₀ u = 0 → 0 < M.geometricForm u u := Iff.rfl

/-- A Lorentzian geometric form is nondegenerate: any vector orthogonal to all of `B →₀ ℝ` is
zero. -/
theorem IsLorentzianGeometricForm.nondegenerate {M : CoxeterMatrix B}
    (hL : M.IsLorentzianGeometricForm) (x : B →₀ ℝ)
    (hx : ∀ y : B →₀ ℝ, M.geometricForm x y = 0) : x = 0 := by
  obtain ⟨v₀, -, hv₀_pos⟩ := hL
  by_contra hne
  have hv₀x : M.geometricForm v₀ x = 0 := (M.geometricForm_comm v₀ x).trans (hx v₀)
  have hxx : M.geometricForm x x = 0 := hx x
  linarith [hv₀_pos x hne hv₀x]

/-- Bundled `LinearMap.BilinForm.Nondegenerate` witness for a Lorentzian geometric form. -/
theorem IsLorentzianGeometricForm.geometricForm_nondegenerate {M : CoxeterMatrix B}
    (hL : M.IsLorentzianGeometricForm) : M.geometricForm.Nondegenerate :=
  ⟨fun x hx ↦ hL.nondegenerate x hx,
   fun y hy ↦ hL.nondegenerate y fun x ↦ (M.geometricForm_comm y x).trans (hy x)⟩

/-- For finite `B`, a Lorentzian geometric form induces a canonical linear equivalence
`(B →₀ ℝ) ≃ₗ[ℝ] Module.Dual ℝ (B →₀ ℝ)`. -/
noncomputable def IsLorentzianGeometricForm.toDual [Finite B] {M : CoxeterMatrix B}
    (hL : M.IsLorentzianGeometricForm) : (B →₀ ℝ) ≃ₗ[ℝ] Module.Dual ℝ (B →₀ ℝ) :=
  M.geometricForm.toDual hL.geometricForm_nondegenerate

@[simp, grind =]
theorem IsLorentzianGeometricForm.toDual_apply [Finite B] {M : CoxeterMatrix B}
    (hL : M.IsLorentzianGeometricForm) (x y : B →₀ ℝ) :
    hL.toDual x y = M.geometricForm x y := (rfl)

@[simp]
theorem IsLorentzianGeometricForm.apply_toDual_symm_apply [Finite B] {M : CoxeterMatrix B}
    (hL : M.IsLorentzianGeometricForm) (φ : Module.Dual ℝ (B →₀ ℝ)) (y : B →₀ ℝ) :
    M.geometricForm (hL.toDual.symm φ) y = φ y :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := hL.geometricForm_nondegenerate) φ y

/-- On a Lorentzian geometric form, the orthogonal complement of *any* timelike vector `w`
(`M.geometricForm w w < 0`) is positive definite. -/
theorem IsLorentzianGeometricForm.pos_of_geometricForm_eq_zero_of_lt_zero
    {M : CoxeterMatrix B} (hL : M.IsLorentzianGeometricForm) {w u : B →₀ ℝ}
    (hw : M.geometricForm w w < 0) (hu : u ≠ 0) (hwu : M.geometricForm w u = 0) :
    0 < M.geometricForm u u := by
  obtain ⟨v₀, -, hv₀_pos⟩ := hL
  let z : B →₀ ℝ := M.geometricForm v₀ u • w - M.geometricForm v₀ w • u
  by_cases hz : z = 0
  · have hzw : M.geometricForm w z = 0 := by rw [hz, map_zero]
    simp only [z, map_sub, map_smul, smul_eq_mul, hwu, mul_zero, sub_zero,
      mul_eq_zero] at hzw
    have hv₀u : M.geometricForm v₀ u = 0 := hzw.resolve_right hw.ne
    exact hv₀_pos u hu hv₀u
  · have hv₀z : M.geometricForm v₀ z = 0 := by
      simp only [z, map_sub, map_smul, smul_eq_mul]
      ring
    have hzz_pos : 0 < M.geometricForm z z := hv₀_pos z hz hv₀z
    have huw : M.geometricForm u w = 0 := (M.geometricForm_comm u w).trans hwu
    have hzz_eq : M.geometricForm z z =
        M.geometricForm v₀ u ^ 2 * M.geometricForm w w +
          M.geometricForm v₀ w ^ 2 * M.geometricForm u u := by
      simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hwu, huw]
      ring
    have hneg : M.geometricForm v₀ u ^ 2 * M.geometricForm w w ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hw.le
    have hmul_pos : 0 < M.geometricForm v₀ w ^ 2 * M.geometricForm u u := by linarith
    exact pos_of_mul_pos_right hmul_pos (sq_nonneg _)

/-- A Coxeter matrix `M : CoxeterMatrix B` is compact hyperbolic if it is irreducible, its
canonical bilinear form is Lorentzian, and every nonzero vector `x : B →₀ ℝ` pairing nonnegatively
with all simple roots satisfies `M.geometricForm x x < 0`. -/
def IsCompactHyperbolic (M : CoxeterMatrix B) : Prop :=
  M.IsIrreducible ∧ M.IsLorentzianGeometricForm ∧
    ∀ x : B →₀ ℝ, x ≠ 0 → (∀ i : B, 0 ≤ M.geometricForm x (Finsupp.single i 1)) →
      M.geometricForm x x < 0

theorem isCompactHyperbolic_def (M : CoxeterMatrix B) :
    M.IsCompactHyperbolic =
      (M.IsIrreducible ∧ M.IsLorentzianGeometricForm ∧
        ∀ x : B →₀ ℝ, x ≠ 0 → (∀ i : B, 0 ≤ M.geometricForm x (Finsupp.single i 1)) →
          M.geometricForm x x < 0) := (rfl)

theorem isCompactHyperbolic_iff {M : CoxeterMatrix B} :
    M.IsCompactHyperbolic ↔
      M.IsIrreducible ∧ M.IsLorentzianGeometricForm ∧
        ∀ x : B →₀ ℝ, x ≠ 0 → (∀ i : B, 0 ≤ M.geometricForm x (Finsupp.single i 1)) →
          M.geometricForm x x < 0 := Iff.rfl

/-- A compact hyperbolic Coxeter matrix cannot have a positive-definite geometric form. -/
theorem IsCompactHyperbolic.not_isPosDefGeometricForm {M : CoxeterMatrix B}
    (hM : M.IsCompactHyperbolic) : ¬ M.IsPosDefGeometricForm := by
  intro hpos
  obtain ⟨-, ⟨v₀, hv₀_lt, -⟩, -⟩ := hM
  have hv₀_ne : v₀ ≠ 0 := by
    rintro rfl
    simp at hv₀_lt
  linarith [(isPosDefGeometricForm_iff M).mp hpos v₀ hv₀_ne]

/-- A compact hyperbolic Coxeter matrix cannot be positive semidefinite. -/
theorem IsCompactHyperbolic.not_isPosSemidef {M : CoxeterMatrix B}
    (hM : M.IsCompactHyperbolic) : ¬ M.IsPosSemidef := by
  intro hpsd
  obtain ⟨-, ⟨v₀, hv₀_lt, -⟩, -⟩ := hM
  linarith [hpsd v₀]

/-- A compact hyperbolic Coxeter matrix cannot be irreducible affine. -/
theorem IsCompactHyperbolic.not_isIrreducibleAffine {M : CoxeterMatrix B}
    (hM : M.IsCompactHyperbolic) : ¬ M.IsIrreducibleAffine :=
  fun haff ↦ hM.not_isPosSemidef haff.2.1

/-- A positive-definite Coxeter matrix cannot be irreducible affine. -/
theorem IsPosDefGeometricForm.not_isIrreducibleAffine {M : CoxeterMatrix B}
    (hpos : M.IsPosDefGeometricForm) : ¬ M.IsIrreducibleAffine := by
  rintro ⟨-, -, v, hv0, hvv⟩
  linarith [(isPosDefGeometricForm_iff M).mp hpos v hv0]

end LorentzianAndCompactHyperbolic

end CoxeterMatrix

namespace CoxeterSystem

section CompactHyperbolicBridge

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Characterization of compact hyperbolicity in terms of `cs.fundamentalChamber` via
`M.geometricForm.toDual`. -/
theorem isCompactHyperbolic_iff_fundamentalChamber [Finite B] :
    M.IsCompactHyperbolic ↔
      M.IsIrreducible ∧
        ∃ hL : M.IsLorentzianGeometricForm,
          ∀ φ ∈ cs.fundamentalChamber, φ ≠ 0 →
            M.geometricForm ((M.geometricForm.toDual hL.geometricForm_nondegenerate).symm φ)
              ((M.geometricForm.toDual hL.geometricForm_nondegenerate).symm φ) < 0 := by
  refine ⟨fun ⟨hirr, hL, hcone⟩ ↦ ⟨hirr, hL, fun φ hφ hφ0 ↦ ?_⟩, ?_⟩
  · let e := M.geometricForm.toDual hL.geometricForm_nondegenerate
    have hx0 : e.symm φ ≠ 0 := fun h0 ↦ hφ0 (by simpa [e] using congrArg e h0)
    have hnn : ∀ i : B, 0 ≤ M.geometricForm (e.symm φ) (Finsupp.single i 1) := fun i ↦ by
      rw [LinearMap.BilinForm.apply_toDual_symm_apply]
      exact cs.mem_fundamentalChamber.mp hφ i
    exact hcone (e.symm φ) hx0 hnn
  · rintro ⟨hirr, hL, hch⟩
    refine ⟨hirr, hL, fun x hx hnn ↦ ?_⟩
    let e := M.geometricForm.toDual hL.geometricForm_nondegenerate
    have hφ_mem : e x ∈ cs.fundamentalChamber := cs.mem_fundamentalChamber.mpr fun i ↦ hnn i
    have hφ_ne : e x ≠ 0 := fun h0 ↦ hx (e.injective (by simpa using h0))
    have hlt := hch (e x) hφ_mem hφ_ne
    simpa [e] using hlt

include cs in
/-- A Coxeter system of compact hyperbolic type cannot have a finite Coxeter group. -/
theorem not_finite_of_isCompactHyperbolic (hM : M.IsCompactHyperbolic) : ¬ Finite W :=
  fun _ ↦ hM.not_isPosDefGeometricForm cs.isPosDefGeometricForm_of_finite

end CompactHyperbolicBridge

end CoxeterSystem

namespace CoxeterMatrix

section ForwardProperParabolic

variable {B : Type*}

private lemma geometricForm_single_single_nonpos_of_ne (M : CoxeterMatrix B) {i j : B}
    (hij : i ≠ j) : M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) ≤ 0 := by
  rw [M.geometricForm_single_single, one_mul, one_mul, neg_nonpos]
  have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
  rcases eq_or_ne (M i j) 0 with h0 | hne0
  · simp [h0]
  · have hge2 : (2 : ℝ) ≤ M i j := by exact_mod_cast (by omega : 2 ≤ M i j)
    have hpi_nn : 0 ≤ Real.pi / M i j := div_nonneg Real.pi_pos.le (by linarith)
    have hpi_le : Real.pi / M i j ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le two_pos hge2
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hpi_nn], hpi_le⟩

private lemma geometricForm_mapDomain_subtype {M : CoxeterMatrix B} (J : Set B)
    (u v : J →₀ ℝ) :
    M.geometricForm (u.mapDomain Subtype.val) (v.mapDomain Subtype.val) =
      (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).geometricForm u v :=
  CoxeterMatrix.geometricForm_mapDomain_mapDomain
    (M := M.comap (f := (Subtype.val : J → B)) Subtype.val_injective)
    (M' := M) (f := (Subtype.val : J → B)) (fun i j ↦ CoxeterMatrix.comap_apply M _ i j) u v

private lemma mapDomain_subtypeDomain_eq_of_support_subset {J : Set B} {u : B →₀ ℝ}
    (hJ : ∀ i ∈ u.support, i ∈ J) :
    (u.subtypeDomain (· ∈ J)).mapDomain Subtype.val = u := by
  ext i
  by_cases hi : i ∈ J
  · simpa using Finsupp.mapDomain_apply_of_injective
      (Subtype.val_injective : Function.Injective (Subtype.val : J → B))
      (u.subtypeDomain (· ∈ J)) ⟨i, hi⟩
  · have hnot_range : i ∉ Set.range (Subtype.val : J → B) := by simpa using hi
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot_range]
    exact (Finsupp.notMem_support_iff.mp fun hmem ↦ hi (hJ i hmem)).symm

private lemma geometricForm_abs_le {M : CoxeterMatrix B} (v : B →₀ ℝ) :
    M.geometricForm (v.mapRange abs abs_zero) (v.mapRange abs abs_zero) ≤
      M.geometricForm v v := by
  classical
  let av : B →₀ ℝ := v.mapRange abs abs_zero
  have hav_eq : ∀ i, av i = |v i| := fun i ↦ Finsupp.mapRange_apply
  have hv_sum : v = ∑ i ∈ v.support, v i • Finsupp.single i (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single v]
    simp [Finsupp.sum]
  have hav_sum : av = ∑ i ∈ v.support, av i • Finsupp.single i (1 : ℝ) := by
    have hsub : av.support ⊆ v.support := Finsupp.support_mapRange
    conv_lhs => rw [← Finsupp.sum_single av]
    rw [Finsupp.sum, ← Finset.sum_subset hsub fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]]
    simp
  have hsum_v : M.geometricForm v v =
      ∑ i ∈ v.support, ∑ j ∈ v.support,
        v i * v j * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) := by
    conv_lhs => rw [hv_sum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [M.geometricForm_comm (Finsupp.single j 1) (Finsupp.single i 1)]
    ring
  have hsum_av : M.geometricForm av av =
      ∑ i ∈ v.support, ∑ j ∈ v.support,
        av i * av j * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) := by
    conv_lhs => rw [hav_sum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [M.geometricForm_comm (Finsupp.single j 1) (Finsupp.single i 1)]
    ring
  rw [hsum_av, hsum_v]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [hav_eq]
  · have hle : v i * v j ≤ av i * av j := by
      rw [hav_eq i, hav_eq j, ← abs_mul]
      exact le_abs_self _
    exact mul_le_mul_of_nonpos_right hle (M.geometricForm_single_single_nonpos_of_ne hij)

private lemma walk_eq_zero_of_isPosSemidef {M : CoxeterMatrix B}
    {v : B →₀ ℝ} (hnn : ∀ i : B, 0 ≤ v i)
    (horth : ∀ i : B, M.geometricForm v (Finsupp.single i 1) = 0)
    {i j : B} (p : M.graph.Walk i j) (hi : v i = 0) : v j = 0 := by
  classical
  induction p with
  | nil => exact hi
  | @cons i k _ hadj _ ih =>
    have hk0 : v k = 0 := by
      have hsum : M.geometricForm v (Finsupp.single i 1) =
          ∑ m ∈ v.support, v m * M.geometricForm (Finsupp.single m 1) (Finsupp.single i 1) := by
        have hv_sum : v = ∑ m ∈ v.support, v m • Finsupp.single m (1 : ℝ) := by
          conv_lhs => rw [← Finsupp.sum_single v]
          simp [Finsupp.sum]
        conv_lhs => rw [hv_sum]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have hzero_sum : ∑ m ∈ v.support,
          v m * (-M.geometricForm (Finsupp.single m 1) (Finsupp.single i 1)) = 0 := by
        have h0 := horth i
        rw [hsum] at h0
        simp only [mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
        exact h0
      have hterm_nn : ∀ m ∈ v.support,
          0 ≤ v m * (-M.geometricForm (Finsupp.single m 1) (Finsupp.single i 1)) := by
        intro m hm
        have hne : m ≠ i := fun h ↦ Finsupp.mem_support_iff.mp hm (h ▸ hi)
        exact mul_nonneg (hnn m) (neg_nonneg.mpr (M.geometricForm_single_single_nonpos_of_ne hne))
      by_cases hmem : k ∈ v.support
      · have hprod := Finset.sum_eq_zero_iff_of_nonneg hterm_nn |>.mp hzero_sum k hmem
        have hneg := M.geometricForm_single_single_neg_of_adj hadj.symm
        rcases mul_eq_zero.mp hprod with hvk | hbad
        · exact hvk
        · linarith
      · exact Finsupp.notMem_support_iff.mp hmem
    exact ih hk0

private lemma eq_zero_of_exists_apply_eq_zero_of_isIrreducibleAffine {M : CoxeterMatrix B}
    (hM : M.IsIrreducibleAffine) {u : B →₀ ℝ} (hu : M.geometricForm u u = 0)
    {k : B} (hk : u k = 0) : u = 0 := by
  obtain ⟨hirr, hpsd, -⟩ := hM
  let au : B →₀ ℝ := u.mapRange abs abs_zero
  have hau_le : M.geometricForm au au ≤ 0 := (geometricForm_abs_le u).trans_eq hu
  have hau_zero : M.geometricForm au au = 0 := le_antisymm hau_le (hpsd au)
  have horth : ∀ i : B, M.geometricForm au (Finsupp.single i 1) = 0 :=
    fun i ↦ hpsd.geometricForm_eq_zero_of_self_eq_zero hau_zero _
  have hauk : au k = 0 := by simp [au, hk]
  ext j
  obtain ⟨p⟩ := hirr.reachable k j
  have hauj : au j = 0 :=
    walk_eq_zero_of_isPosSemidef (fun i ↦ abs_nonneg (u i)) horth p hauk
  simpa [au] using hauj

/-- Pulling back a positive-definite Coxeter matrix along an injective map preserves positive
definiteness. -/
theorem IsPosDefGeometricForm.comap {M : CoxeterMatrix B} (hpos : M.IsPosDefGeometricForm)
    {B' : Type*} {f : B' → B} (hf : Function.Injective f) :
    (M.comap hf).IsPosDefGeometricForm := by
  rw [isPosDefGeometricForm_iff]
  intro v hv
  have hv' : v.mapDomain f ≠ 0 := by
    intro h0
    exact hv (Finsupp.mapDomain_injective hf (by simpa using h0))
  rw [← CoxeterMatrix.geometricForm_mapDomain_mapDomain
    (M := M.comap hf) (M' := M) (f := f) (fun i j ↦ M.comap_apply hf i j) v v]
  exact (isPosDefGeometricForm_iff M).mp hpos _ hv'

/-- Every proper restriction of an irreducible affine Coxeter matrix is positive definite. -/
theorem IsIrreducibleAffine.isPosDefGeometricForm_comap_of_ssubset {M : CoxeterMatrix B}
    (hM : M.IsIrreducibleAffine) {J : Set B} (hJ : J ≠ Set.univ) :
    (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).IsPosDefGeometricForm := by
  obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem J).mp hJ
  rw [isPosDefGeometricForm_iff]
  intro u hu
  let u' : B →₀ ℝ := u.mapDomain Subtype.val
  have hu' : u' ≠ 0 := fun h0 ↦
    hu (Finsupp.mapDomain_injective Subtype.val_injective (by simpa [u'] using h0))
  have huk : u' k = 0 :=
    Finsupp.mapDomain_of_notMem_range u k (by simpa using hk)
  have hge : 0 ≤
      (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).geometricForm u u := by
    rw [← geometricForm_mapDomain_subtype]
    exact hM.2.1 u'
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  rw [← geometricForm_mapDomain_subtype] at h0
  exact hu' (eq_zero_of_exists_apply_eq_zero_of_isIrreducibleAffine hM h0.symm huk)

/-- Every proper restriction of a compact hyperbolic Coxeter matrix (on a finite index set) is
positive definite. -/
theorem IsCompactHyperbolic.isPosDefGeometricForm_comap_of_ne_univ [Finite B]
    {M : CoxeterMatrix B} (hM : M.IsCompactHyperbolic) {J : Set B} (hJ : J ≠ Set.univ) :
    (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).IsPosDefGeometricForm := by
  classical
  obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem J).mp hJ
  obtain ⟨-, hL, hcone⟩ := hM
  let φk : Module.Dual ℝ (B →₀ ℝ) :=
    Finsupp.linearCombination ℝ (fun i : B ↦ if i = k then (1 : ℝ) else 0)
  let wk : B →₀ ℝ := hL.toDual.symm φk
  have hwk_eval : ∀ i : B, M.geometricForm wk (Finsupp.single i 1) = if i = k then 1 else 0 := by
    intro i
    rw [hL.apply_toDual_symm_apply]
    simp [φk]
  have hwk_ne : wk ≠ 0 := by
    intro h0
    have h1 := hwk_eval k
    rw [h0, map_zero, LinearMap.zero_apply] at h1
    simp at h1
  have hwk_nn : ∀ i : B, 0 ≤ M.geometricForm wk (Finsupp.single i 1) := fun i ↦ by
    rw [hwk_eval]
    split_ifs <;> norm_num
  have hwk_lt : M.geometricForm wk wk < 0 := hcone wk hwk_ne hwk_nn
  rw [isPosDefGeometricForm_iff]
  intro u hu
  let u' : B →₀ ℝ := u.mapDomain Subtype.val
  have hu' : u' ≠ 0 := fun h0 ↦
    hu (Finsupp.mapDomain_injective Subtype.val_injective (by simpa [u'] using h0))
  have huk : u' k = 0 :=
    Finsupp.mapDomain_of_notMem_range u k (by simpa using hk)
  have hwu : M.geometricForm wk u' = 0 := by
    rw [hL.apply_toDual_symm_apply]
    have hu'_sum : u' = ∑ i ∈ u'.support, u' i • Finsupp.single i (1 : ℝ) := by
      conv_lhs => rw [← Finsupp.sum_single u']
      simp [Finsupp.sum]
    rw [hu'_sum, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [map_smul, smul_eq_mul, φk, Finsupp.linearCombination_single]
    have hik : i ≠ k := fun h ↦ Finsupp.mem_support_iff.mp hi (h ▸ huk)
    simp [hik]
  rw [← geometricForm_mapDomain_subtype]
  exact hL.pos_of_geometricForm_eq_zero_of_lt_zero hwk_lt hu' hwu

end ForwardProperParabolic

end CoxeterMatrix

namespace CoxeterSystem

section ForwardParabolicFinite

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every proper standard parabolic subgroup of an irreducible affine Coxeter system (on a finite
index set) is finite. -/
theorem finite_parabolic_of_isIrreducibleAffine_of_ne_univ [Finite B]
    (hM : M.IsIrreducibleAffine) {J : Set B} (hJ : J ≠ Set.univ) :
    Finite (cs.parabolic J) :=
  (cs.parabolicSystem J).finite_of_isPosDefGeometricForm
    (hM.isPosDefGeometricForm_comap_of_ssubset hJ)

/-- Every proper standard parabolic subgroup of a compact hyperbolic Coxeter system (on a finite
index set) is finite. -/
theorem finite_parabolic_of_isCompactHyperbolic_of_ne_univ [Finite B]
    (hM : M.IsCompactHyperbolic) {J : Set B} (hJ : J ≠ Set.univ) :
    Finite (cs.parabolic J) :=
  (cs.parabolicSystem J).finite_of_isPosDefGeometricForm
    (hM.isPosDefGeometricForm_comap_of_ne_univ hJ)

end ForwardParabolicFinite

end CoxeterSystem

namespace CoxeterMatrix

section HumphreysClassification

variable {B : Type*}

private lemma quadratic_nonneg_imp_linear_eq_zero {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * b * t + a * t ^ 2) : b = 0 := by
  by_contra hb
  let t : ℝ := -b / (|a| + 1)
  have hden : |a| + 1 ≠ 0 := by positivity
  have hval : 2 * b * t + a * t ^ 2 = (a - 2 * (|a| + 1)) * (b / (|a| + 1)) ^ 2 := by
    simp only [t]
    field_simp
    ring
  have h1 : a - 2 * (|a| + 1) < 0 := by linarith [le_abs_self a, abs_nonneg a]
  have h2 : 0 < (b / (|a| + 1)) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hb hden)
  linarith [hval, h t, mul_neg_of_neg_of_pos h1 h2]

private lemma geometricForm_posPart_negPart_nonpos {M : CoxeterMatrix B} (u : B →₀ ℝ) :
    let uPos : B →₀ ℝ := u.mapRange (fun r ↦ max r 0) (max_self 0)
    let uNeg : B →₀ ℝ := u.mapRange (fun r ↦ max (-r) 0) (by simp)
    M.geometricForm uPos uNeg ≤ 0 := by
  classical
  intro uPos uNeg
  let s : Finset B := uPos.support ∪ uNeg.support
  have huPos_sum : uPos = ∑ i ∈ s, uPos i • Finsupp.single i (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single uPos]
    rw [Finsupp.sum, ← Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]]
    simp
  have huNeg_sum : uNeg = ∑ j ∈ s, uNeg j • Finsupp.single j (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single uNeg]
    rw [Finsupp.sum, ← Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]]
    simp
  conv_lhs => rw [huPos_sum, huNeg_sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  have hpi : 0 ≤ uPos j := by simp [uPos]
  have hni : 0 ≤ uNeg i := by simp [uNeg]
  rcases eq_or_ne i j with rfl | hij
  · have hprod : uNeg i * uPos i = 0 := by
      simp only [uPos, uNeg, Finsupp.mapRange_apply]
      rcases le_total (u i) 0 with h | h <;> simp [h]
    rw [← mul_assoc, hprod, zero_mul]
  · rw [← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hni hpi)
      (M.geometricForm_single_single_nonpos_of_ne hij.symm)

private lemma geometricForm_pos_of_support_subset_ne_univ {M : CoxeterMatrix B}
    (hprop : ∀ J : Set B, J ≠ Set.univ →
      (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).IsPosDefGeometricForm)
    {v : B →₀ ℝ} (hv : v ≠ 0) {k : B} (hk : v k = 0) :
    0 < M.geometricForm v v := by
  let J : Set B := {i : B | i ≠ k}
  have hJ : J ≠ Set.univ := fun heq ↦ by
    have hmem : k ∈ J := heq ▸ Set.mem_univ k
    exact hmem rfl
  have hsupp : ∀ i ∈ v.support, i ∈ J := fun i hi heq ↦
    Finsupp.mem_support_iff.mp hi (heq ▸ hk)
  let vJ : J →₀ ℝ := v.subtypeDomain (· ∈ J)
  have hvJ_map : vJ.mapDomain Subtype.val = v :=
    mapDomain_subtypeDomain_eq_of_support_subset hsupp
  have hvJ_ne : vJ ≠ 0 := fun h0 ↦ hv (by rw [← hvJ_map, h0, Finsupp.mapDomain_zero])
  rw [← hvJ_map, geometricForm_mapDomain_subtype]
  exact (isPosDefGeometricForm_iff _).mp (hprop J hJ) vJ hvJ_ne

private lemma exists_positive_sphere_eigenpair [Fintype B] {M : CoxeterMatrix B}
    (hM : M.IsIrreducible) :
    ∃ (v : B →₀ ℝ) (lam : ℝ),
      (∀ i : B, 0 < v i) ∧
      M.geometricForm v v = lam ∧
      (∀ i : B, M.geometricForm v (Finsupp.single i 1) = lam * v i) ∧
      (∀ x : B →₀ ℝ, lam * (∑ i : B, x i ^ 2) ≤ M.geometricForm x x) := by
  classical
  have : Nonempty B := hM.nonempty
  let vec : (B → ℝ) → (B →₀ ℝ) := fun u ↦ ∑ i : B, u i • Finsupp.single i (1 : ℝ)
  have hvec_apply : ∀ (u : B → ℝ) (i : B), vec u i = u i := fun u i ↦ by
    simp [vec, sum_apply, Finsupp.single_apply]
  have hvec_smul : ∀ (r : ℝ) (u : B → ℝ), vec (fun i ↦ r * u i) = r • vec u := fun r u ↦ by
    ext i; simp [hvec_apply]
  have hvec_add : ∀ (u w : B → ℝ) (t : ℝ), vec (fun i ↦ u i + t * w i) = vec u + t • vec w :=
    fun u w t ↦ by ext i; simp [hvec_apply]
  have hvec_sub : ∀ (u w : B → ℝ) (c : ℝ), vec (fun i ↦ u i - c * w i) = vec u - c • vec w :=
    fun u w c ↦ by ext i; simp [hvec_apply]
  let Bfun : (B → ℝ) → (B → ℝ) → ℝ := fun u v ↦ M.geometricForm (vec u) (vec v)
  let Q : (B → ℝ) → ℝ := fun v ↦ Bfun v v
  let S : Set (B → ℝ) := {v : B → ℝ | ∑ i : B, v i ^ 2 = 1}
  have hS_ne : S.Nonempty := by
    obtain ⟨b₀⟩ := ‹Nonempty B›
    exact ⟨fun i ↦ if i = b₀ then 1 else 0, by simp [S]⟩
  have hS_sub : S ⊆ Set.univ.pi (fun _ : B ↦ Set.Icc (-1 : ℝ) 1) := by
    intro v hv i _
    have h1 : v i ^ 2 ≤ ∑ j : B, v j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
    have hsq_le : v i ^ 2 ≤ 1 := h1.trans_eq hv
    exact abs_le.mp (by nlinarith [sq_abs (v i)])
  have hS_closed : IsClosed S :=
    isClosed_singleton.preimage
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hBfun_eq : ∀ u v : B → ℝ,
      Bfun u v = ∑ i : B, ∑ j : B,
        u i * v j * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) := by
    intro u v
    simp only [Bfun, vec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hQ_cont : Continuous Q := by
    have hQ_eq : Q = fun v : B → ℝ ↦ ∑ i : B, ∑ j : B,
        v i * v j * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) :=
      funext fun v ↦ hBfun_eq v v
    rw [hQ_eq]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_compact.exists_isMinOn hS_ne hQ_cont.continuousOn
  let v₁ : B → ℝ := fun i ↦ |v₀ i|
  have hv₁S : v₁ ∈ S := by
    simp only [S, Set.mem_ofPred_eq, v₁, sq_abs]
    exact hv₀S
  have hQv₁_le : Q v₁ ≤ Q v₀ := by
    change Bfun v₁ v₁ ≤ Bfun v₀ v₀
    rw [hBfun_eq, hBfun_eq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [v₁]
    · have hle : v₀ i * v₀ j ≤ v₁ i * v₁ j := by
        simp only [v₁, ← abs_mul]
        exact le_abs_self _
      exact mul_le_mul_of_nonpos_right hle (M.geometricForm_single_single_nonpos_of_ne hij)
  have hv₁_min : IsMinOn Q S v₁ := fun v hv ↦ hQv₁_le.trans (hv₀_min hv)
  let lam : ℝ := Q v₁
  have hQ_scale : ∀ u : B → ℝ, lam * (∑ i : B, u i ^ 2) ≤ Q u := by
    intro u
    by_cases hu : ∑ i : B, u i ^ 2 = 0
    · have hu0 : u = 0 := funext fun i ↦ by
        have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hu) (sq_nonneg _))
      have hvec0 : vec u = 0 := by ext i; simp [hvec_apply, hu0]
      simp [Q, Bfun, hu, hvec0]
    · have hu_pos : 0 < ∑ i : B, u i ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hu)
      let r : ℝ := Real.sqrt (∑ i : B, u i ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
      have hr_sq : r ^ 2 = ∑ i : B, u i ^ 2 := Real.sq_sqrt hu_pos.le
      let uS : B → ℝ := fun i ↦ r⁻¹ * u i
      have huS_mem : uS ∈ S := by
        simp only [S, Set.mem_ofPred_eq, uS, mul_pow, ← Finset.mul_sum, ← hr_sq]
        field_simp
      have hmin : lam ≤ Q uS := hv₁_min huS_mem
      have hQuS : Q uS = r⁻¹ ^ 2 * Q u := by
        simp only [Q, Bfun, uS, hvec_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hQuS] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg r)
      have hr_ne : r ≠ 0 := hr_pos.ne'
      calc lam * (∑ i : B, u i ^ 2) = r ^ 2 * lam := by rw [hr_sq, mul_comm]
        _ ≤ r ^ 2 * (r⁻¹ ^ 2 * Q u) := hmul
        _ = Q u := by field_simp
  have hEL_vec : ∀ u : B → ℝ, Bfun v₁ u = lam * (∑ i : B, v₁ i * u i) := by
    intro u
    let c : ℝ := ∑ i : B, v₁ i * u i
    let w : B → ℝ := fun i ↦ u i - c * v₁ i
    have hw_orth : ∑ i : B, v₁ i * w i = 0 := by
      have h1 : ∑ i : B, v₁ i * (u i - c * v₁ i) =
          (∑ i : B, v₁ i * u i) - c * (∑ i : B, v₁ i ^ 2) := by
        calc ∑ i : B, v₁ i * (u i - c * v₁ i)
            = ∑ i : B, (v₁ i * u i - c * (v₁ i ^ 2)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i : B, v₁ i * u i) - c * (∑ i : B, v₁ i ^ 2) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [show (∑ i : B, v₁ i ^ 2) = 1 from hv₁S, mul_one] at h1
      exact h1.trans (sub_self c)
    have hquad : ∀ t : ℝ, 0 ≤ 2 * (Bfun v₁ w) * t +
        (Q w - lam * (∑ i : B, w i ^ 2)) * t ^ 2 := by
      intro t
      let vt : B → ℝ := fun i ↦ v₁ i + t * w i
      have hvt_norm : ∑ i : B, vt i ^ 2 = 1 + t ^ 2 * (∑ i : B, w i ^ 2) := by
        have hsum : ∑ i : B, (v₁ i + t * w i) ^ 2 =
            (∑ i : B, v₁ i ^ 2) + 2 * t * (∑ i : B, v₁ i * w i) +
              t ^ 2 * (∑ i : B, w i ^ 2) := by
          calc ∑ i : B, (v₁ i + t * w i) ^ 2
              = ∑ i : B, (v₁ i ^ 2 + 2 * t * (v₁ i * w i) + t ^ 2 * w i ^ 2) :=
                Finset.sum_congr rfl fun i _ ↦ by ring
            _ = (∑ i : B, v₁ i ^ 2) + 2 * t * (∑ i : B, v₁ i * w i) +
                  t ^ 2 * (∑ i : B, w i ^ 2) := by
                simp only [Finset.sum_add_distrib, Finset.mul_sum]
        rw [show (∑ i : B, v₁ i ^ 2) = 1 from hv₁S, hw_orth, mul_zero, add_zero] at hsum
        exact hsum
      have hQvt : Q vt = lam + 2 * t * Bfun v₁ w + t ^ 2 * Q w := by
        have hcomm : M.geometricForm (vec w) (vec v₁) = Bfun v₁ w := M.geometricForm_comm _ _
        simp only [Q, Bfun, vt, hvec_add, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hcomm]
        change lam + t * Bfun v₁ w + t * (Bfun v₁ w + t * Q w) =
          lam + 2 * t * Bfun v₁ w + t ^ 2 * Q w
        ring
      have hle := hQ_scale vt
      rw [hvt_norm, hQvt] at hle
      linarith
    have hBw0 : Bfun v₁ w = 0 := quadratic_nonneg_imp_linear_eq_zero hquad
    have hBw_expand : Bfun v₁ w = Bfun v₁ u - c * lam := by
      simp only [Bfun, w, hvec_sub, map_sub, map_smul, smul_eq_mul]
      rfl
    linarith
  have hEL : ∀ i : B, M.geometricForm (vec v₁) (Finsupp.single i 1) = lam * v₁ i := by
    intro i
    have h := hEL_vec (fun j ↦ if j = i then 1 else 0)
    have hvec_e : vec (fun j : B ↦ if j = i then 1 else 0) = Finsupp.single i 1 := by
      ext j; simp [hvec_apply, Finsupp.single_apply, eq_comm]
    have hsum_i : (∑ j : B, v₁ j * if j = i then (1 : ℝ) else 0) = v₁ i := by simp
    simpa [Bfun, hvec_e, hsum_i] using h
  have hv₁_pos : ∀ i : B, 0 < v₁ i := by
    have hv₁_ne0 : ∃ j₀ : B, v₁ j₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      have hsum0 : ∑ i : B, v₁ i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
      rw [show (∑ i : B, v₁ i ^ 2) = 1 from hv₁S] at hsum0
      norm_num at hsum0
    have hwalk : ∀ {i j : B}, M.graph.Walk i j → v₁ i = 0 → v₁ j = 0 := by
      intro i j p
      induction p with
      | nil => exact id
      | @cons i k _ hadj _ ih =>
        intro hi0
        have hk0 : v₁ k = 0 := by
          have horth_i : M.geometricForm (vec v₁) (Finsupp.single i 1) = 0 := by
            rw [hEL i, hi0, mul_zero]
          have hsum_i : M.geometricForm (vec v₁) (Finsupp.single i 1) =
              ∑ m : B, v₁ m * M.geometricForm (Finsupp.single m 1) (Finsupp.single i 1) := by
            simp only [vec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
              smul_eq_mul]
          have hzero_sum : ∑ m ∈ Finset.univ.erase i,
              v₁ m * (-M.geometricForm (Finsupp.single m 1) (Finsupp.single i 1)) = 0 := by
            rw [hsum_i, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi0, zero_mul,
              zero_add] at horth_i
            simp only [mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
            exact horth_i
          have hterm_nn : ∀ m ∈ Finset.univ.erase i,
              0 ≤ v₁ m * (-M.geometricForm (Finsupp.single m 1) (Finsupp.single i 1)) := by
            intro m hm
            exact mul_nonneg (abs_nonneg _)
              (neg_nonneg.mpr (M.geometricForm_single_single_nonpos_of_ne
                (Finset.ne_of_mem_erase hm)))
          have hk_mem : k ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ k⟩
          have hprod := Finset.sum_eq_zero_iff_of_nonneg hterm_nn |>.mp hzero_sum k hk_mem
          have hneg := M.geometricForm_single_single_neg_of_adj hadj.symm
          rcases mul_eq_zero.mp hprod with hvk | hbad
          · exact hvk
          · linarith
        exact ih hk0
    intro i
    refine lt_of_le_of_ne (abs_nonneg _) (fun hi0 ↦ ?_)
    obtain ⟨j₀, hj₀⟩ := hv₁_ne0
    obtain ⟨p⟩ := hM.reachable i j₀
    exact hj₀ (hwalk p hi0.symm)
  refine ⟨vec v₁, lam, fun i ↦ ?_, rfl, fun i ↦ ?_, fun x ↦ ?_⟩
  · simpa [hvec_apply] using hv₁_pos i
  · simpa [hvec_apply] using hEL i
  · have hx_vec : vec (fun i ↦ x i) = x := by ext i; simp [hvec_apply]
    have hle := hQ_scale (fun i ↦ x i)
    simpa [Q, Bfun, hx_vec] using hle

private lemma geometricForm_eigenpair_apply [Fintype B] {M : CoxeterMatrix B}
    {v : B →₀ ℝ} {lam : ℝ}
    (hEL : ∀ i : B, M.geometricForm v (Finsupp.single i 1) = lam * v i) (u : B →₀ ℝ) :
    M.geometricForm v u = lam * ∑ i : B, v i * u i := by
  have hu_sum : u = ∑ i : B, u i • Finsupp.single i (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single u]
    simp [Finsupp.sum, Finset.sum_subset (Finset.subset_univ u.support)]
  conv_lhs => rw [hu_sum]
  simp only [map_sum, map_smul, smul_eq_mul, hEL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma isLorentzian_of_neg_eigenpair [Finite B] {M : CoxeterMatrix B}
    (hprop : ∀ J : Set B, J ≠ Set.univ →
      (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).IsPosDefGeometricForm)
    {v : B →₀ ℝ} {lam : ℝ} (hv_pos : ∀ i : B, 0 < v i)
    (hvv : M.geometricForm v v = lam)
    (hEL : ∀ i : B, M.geometricForm v (Finsupp.single i 1) = lam * v i)
    (hlam_neg : lam < 0) : M.IsLorentzianGeometricForm := by
  cases nonempty_fintype B
  refine ⟨v, hvv ▸ hlam_neg, fun u hu horth ↦ ?_⟩
  rw [geometricForm_eigenpair_apply hEL] at horth
  have hsum0 : ∑ i : B, v i * u i = 0 := (mul_eq_zero.mp horth).resolve_left hlam_neg.ne
  have hi₁ : ∃ i₁ : B, u i₁ < 0 := by
    by_contra hnn
    push Not at hnn
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hu
    have hi₀_pos : 0 < u i₀ := lt_of_le_of_ne (hnn i₀)
      (Ne.symm (Finsupp.mem_support_iff.mp hi₀))
    have hpos_sum : 0 < ∑ i : B, v i * u i :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hv_pos i).le (hnn i))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hv_pos i₀) hi₀_pos⟩
    linarith
  have hi₂ : ∃ i₂ : B, 0 < u i₂ := by
    by_contra hnp
    push Not at hnp
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hu
    have hi₀_neg : u i₀ < 0 := lt_of_le_of_ne (hnp i₀) (Finsupp.mem_support_iff.mp hi₀)
    have hneg_sum : ∑ i : B, v i * u i < 0 := by
      have hpos_sum : 0 < ∑ i : B, v i * (-u i) :=
        Finset.sum_pos' (fun i _ ↦ mul_nonneg (hv_pos i).le (neg_nonneg.mpr (hnp i)))
          ⟨i₀, Finset.mem_univ i₀, mul_pos (hv_pos i₀) (neg_pos.mpr hi₀_neg)⟩
      simp only [mul_neg, Finset.sum_neg_distrib] at hpos_sum
      linarith
    linarith
  obtain ⟨i₁, hi₁⟩ := hi₁
  obtain ⟨i₂, hi₂⟩ := hi₂
  let uPos : B →₀ ℝ := u.mapRange (fun r ↦ max r 0) (max_self 0)
  let uNeg : B →₀ ℝ := u.mapRange (fun r ↦ max (-r) 0) (by simp)
  have hu_eq : u = uPos - uNeg := by
    ext i
    simp only [FunLike.coe_sub, Pi.sub_apply, uPos, uNeg, Finsupp.mapRange_apply]
    rcases le_total (u i) 0 with h | h <;> simp [h]
  have huPos_ne : uPos ≠ 0 := fun h0 ↦ by
    have h2 := DFunLike.congr_fun h0 i₂
    simp [uPos, hi₂.le] at h2
    linarith
  have huNeg_ne : uNeg ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 i₁
    simp [uNeg, hi₁.le] at h1
    linarith
  have huPos_i₁ : uPos i₁ = 0 := by simp [uPos, hi₁.le]
  have huNeg_i₂ : uNeg i₂ = 0 := by simp [uNeg, hi₂.le]
  have hpos1 : 0 < M.geometricForm uPos uPos :=
    geometricForm_pos_of_support_subset_ne_univ hprop huPos_ne huPos_i₁
  have hpos2 : 0 < M.geometricForm uNeg uNeg :=
    geometricForm_pos_of_support_subset_ne_univ hprop huNeg_ne huNeg_i₂
  have hcross : M.geometricForm uPos uNeg ≤ 0 := geometricForm_posPart_negPart_nonpos (M := M) u
  have hexpand : M.geometricForm u u =
      M.geometricForm uPos uPos + M.geometricForm uNeg uNeg -
        2 * M.geometricForm uPos uNeg := by
    simp only [hu_eq, map_sub, LinearMap.sub_apply, M.geometricForm_comm uNeg uPos]
    ring
  linarith

private lemma geometricForm_cone_neg_of_neg_eigenpair [Finite B] [Nonempty B]
    {M : CoxeterMatrix B}
    (hprop : ∀ J : Set B, J ≠ Set.univ →
      (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).IsPosDefGeometricForm)
    {v : B →₀ ℝ} {lam : ℝ} (hv_pos : ∀ i : B, 0 < v i)
    (hEL : ∀ i : B, M.geometricForm v (Finsupp.single i 1) = lam * v i)
    (hlam_neg : lam < 0) {x : B →₀ ℝ} (hx : x ≠ 0)
    (hx_cone : ∀ i : B, 0 ≤ M.geometricForm x (Finsupp.single i 1)) :
    M.geometricForm x x < 0 := by
  cases nonempty_fintype B
  let xPos : B →₀ ℝ := x.mapRange (fun r ↦ max r 0) (max_self 0)
  let xNeg : B →₀ ℝ := x.mapRange (fun r ↦ max (-r) 0) (by simp)
  have hx_eq : x = xPos - xNeg := by
    ext i
    simp only [FunLike.coe_sub, Pi.sub_apply, xPos, xNeg, Finsupp.mapRange_apply]
    rcases le_total (x i) 0 with h | h <;> simp [h]
  have hx_xNeg_nn : 0 ≤ M.geometricForm x xNeg := by
    have hxNeg_sum : xNeg = ∑ i : B, xNeg i • Finsupp.single i (1 : ℝ) := by
      conv_lhs => rw [← Finsupp.sum_single xNeg]
      simp [Finsupp.sum, Finset.sum_subset (Finset.subset_univ xNeg.support)]
    rw [hxNeg_sum, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (by simp [xNeg]) (hx_cone i)
  have hxNeg_le : M.geometricForm xNeg xNeg ≤ 0 := by
    have hexp : M.geometricForm x xNeg =
        M.geometricForm xPos xNeg - M.geometricForm xNeg xNeg := by
      rw [hx_eq, map_sub, LinearMap.sub_apply]
    linarith [geometricForm_posPart_negPart_nonpos (M := M) x]
  have hxNeg_ne : xNeg ≠ 0 := by
    intro hxNeg0
    have hx_eq_pos : x = xPos := by rw [hx_eq, hxNeg0, sub_zero]
    have hx_nn : ∀ i : B, 0 ≤ x i := fun i ↦ by rw [hx_eq_pos]; simp [xPos]
    have hv_sum : v = ∑ i : B, v i • Finsupp.single i (1 : ℝ) := by
      conv_lhs => rw [← Finsupp.sum_single v]
      simp [Finsupp.sum, Finset.sum_subset (Finset.subset_univ v.support)]
    have hvx_nn : 0 ≤ M.geometricForm v x := by
      rw [M.geometricForm_comm, hv_sum, map_sum]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (hv_pos i).le (hx_cone i)
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
    have hi₀_pos : 0 < x i₀ := lt_of_le_of_ne (hx_nn i₀)
      (Ne.symm (Finsupp.mem_support_iff.mp hi₀))
    have hvx_neg : M.geometricForm v x < 0 := by
      rw [geometricForm_eigenpair_apply hEL]
      have hsum_pos : 0 < ∑ i : B, v i * x i :=
        Finset.sum_pos' (fun i _ ↦ mul_nonneg (hv_pos i).le (hx_nn i))
          ⟨i₀, Finset.mem_univ i₀, mul_pos (hv_pos i₀) hi₀_pos⟩
      exact mul_neg_of_neg_of_pos hlam_neg hsum_pos
    linarith
  have hxNeg_all_pos : ∀ i : B, 0 < xNeg i := fun i ↦
    lt_of_le_of_ne (by simp [xNeg]) fun hi0 ↦ by
      linarith [geometricForm_pos_of_support_subset_ne_univ hprop hxNeg_ne hi0.symm]
  have hx_all_neg : ∀ i : B, x i < 0 := fun i ↦ by
    have hi := hxNeg_all_pos i
    simp only [xNeg, Finsupp.mapRange_apply, lt_max_iff] at hi
    rcases hi with hi | hi <;> linarith
  have hxPos0 : xPos = 0 := by ext i; simp [xPos, (hx_all_neg i).le]
  have hxx_le : M.geometricForm x x ≤ 0 := by
    have hx_neg_eq : x = -xNeg := by rw [hx_eq, hxPos0, zero_sub]
    simpa [hx_neg_eq] using hxNeg_le
  refine lt_of_le_of_ne hxx_le fun h0 ↦ ?_
  have hx_sum : x = ∑ i : B, x i • Finsupp.single i (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    simp [Finsupp.sum, Finset.sum_subset (Finset.subset_univ x.support)]
  have hxx_sum : ∑ i : B, x i * M.geometricForm x (Finsupp.single i 1) = 0 := by
    have heq : M.geometricForm x x = ∑ i : B, x i * M.geometricForm x (Finsupp.single i 1) := by
      conv_rhs => arg 2; ext i; rw [← smul_eq_mul, ← map_smul]
      rw [← map_sum, ← hx_sum]
    exact heq.symm.trans h0
  have hall0 : ∀ i : B, M.geometricForm x (Finsupp.single i 1) = 0 := fun i ↦ by
    have hterm_nn : ∀ j ∈ Finset.univ, 0 ≤ -(x j * M.geometricForm x (Finsupp.single j 1)) :=
      fun j _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hx_all_neg j).le (hx_cone j))
    have hneg_sum : ∑ j : B, -(x j * M.geometricForm x (Finsupp.single j 1)) = 0 := by
      simp [Finset.sum_neg_distrib, hxx_sum]
    have hprod := Finset.sum_eq_zero_iff_of_nonneg hterm_nn |>.mp hneg_sum i (Finset.mem_univ i)
    rw [neg_eq_zero] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left (hx_all_neg i).ne
  have hvx0 : M.geometricForm v x = 0 := by
    have hv_sum : v = ∑ i : B, v i • Finsupp.single i (1 : ℝ) := by
      conv_lhs => rw [← Finsupp.sum_single v]
      simp [Finsupp.sum, Finset.sum_subset (Finset.subset_univ v.support)]
    rw [M.geometricForm_comm, hv_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, hall0 i, mul_zero]
  have hvx_pos : 0 < M.geometricForm v x := by
    rw [geometricForm_eigenpair_apply hEL]
    obtain ⟨b₀⟩ := ‹Nonempty B›
    have hneg_sum : ∑ i : B, v i * x i < 0 := by
      have hpos_sum : 0 < ∑ i : B, v i * (-x i) :=
        Finset.sum_pos' (fun i _ ↦ mul_nonneg (hv_pos i).le (neg_nonneg.mpr (hx_all_neg i).le))
          ⟨b₀, Finset.mem_univ b₀, mul_pos (hv_pos b₀) (neg_pos.mpr (hx_all_neg b₀))⟩
      simp only [mul_neg, Finset.sum_neg_distrib] at hpos_sum
      linarith
    exact mul_pos_of_neg_of_neg hlam_neg hneg_sum
  linarith

/-- **Humphreys' classification (forward & converse)**: if `M` is an irreducible Coxeter matrix on
a finite index set `B` whose every proper restriction is positive definite, then `M` is either
positive definite, irreducible affine, or compact hyperbolic. -/
theorem isPosDef_or_isIrreducibleAffine_or_isCompactHyperbolic_of_forall_proper_isPosDef
    [Finite B] {M : CoxeterMatrix B} (hM : M.IsIrreducible)
    (hprop : ∀ J : Set B, J ≠ Set.univ →
      (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).IsPosDefGeometricForm) :
    M.IsPosDefGeometricForm ∨ M.IsIrreducibleAffine ∨ M.IsCompactHyperbolic := by
  classical
  cases nonempty_fintype B
  have : Nonempty B := hM.nonempty
  obtain ⟨v, lam, hv_pos, hvv, hEL, hscale⟩ := exists_positive_sphere_eigenpair hM
  rcases lt_trichotomy 0 lam with hlam_pos | hlam_zero | hlam_neg
  · left
    rw [isPosDefGeometricForm_iff]
    intro x hx
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
    have hx_sum_pos : 0 < ∑ i : B, x i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)⟩
    exact (mul_pos hlam_pos hx_sum_pos).trans_le (hscale x)
  · right; left
    refine ⟨hM, fun x ↦ ?_, v, ?_, ?_⟩
    · simpa [← hlam_zero] using hscale x
    · intro h0
      obtain ⟨b₀⟩ := ‹Nonempty B›
      exact (hv_pos b₀).ne' (by simp [h0])
    · exact hvv.trans hlam_zero.symm
  · right; right
    refine ⟨hM, isLorentzian_of_neg_eigenpair hprop hv_pos hvv hEL hlam_neg, fun x hx hx_cone ↦ ?_⟩
    exact geometricForm_cone_neg_of_neg_eigenpair hprop hv_pos hEL hlam_neg hx hx_cone

/-- Characterization of irreducible finite-rank Coxeter matrices whose proper restrictions are all
positive definite. -/
theorem forall_proper_isPosDef_iff [Finite B] {M : CoxeterMatrix B} (hM : M.IsIrreducible) :
    (∀ J : Set B, J ≠ Set.univ →
        (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).IsPosDefGeometricForm) ↔
      M.IsPosDefGeometricForm ∨ M.IsIrreducibleAffine ∨ M.IsCompactHyperbolic := by
  refine ⟨isPosDef_or_isIrreducibleAffine_or_isCompactHyperbolic_of_forall_proper_isPosDef hM, ?_⟩
  rintro (hpos | haff | hch) J hJ
  · exact hpos.comap Subtype.val_injective
  · exact haff.isPosDefGeometricForm_comap_of_ssubset hJ
  · exact hch.isPosDefGeometricForm_comap_of_ne_univ hJ

end HumphreysClassification

end CoxeterMatrix

namespace CoxeterSystem

section HumphreysSystemClassification

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Humphreys' classification (Section 6.8)**: for a finitely generated irreducible Coxeter system
`cs : CoxeterSystem M W`, every proper standard parabolic subgroup `cs.parabolic J` (`J ≠ Set.univ`)
is finite if and only if `W` is finite, `M` is irreducible affine, or `M` is compact hyperbolic. -/
theorem forall_proper_parabolic_finite_iff [Finite B] (hM : M.IsIrreducible) :
    (∀ J : Set B, J ≠ Set.univ → Finite (cs.parabolic J)) ↔
      Finite W ∨ M.IsIrreducibleAffine ∨ M.IsCompactHyperbolic := by
  have hpar : ∀ J : Set B,
      Finite (cs.parabolic J) ↔
        (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).IsPosDefGeometricForm :=
    fun J ↦ (cs.parabolicSystem J).finite_iff_isPosDefGeometricForm
  simp_rw [hpar, cs.finite_iff_isPosDefGeometricForm]
  exact CoxeterMatrix.forall_proper_isPosDef_iff hM

end HumphreysSystemClassification

end CoxeterSystem

/-! ### Non-vacuity and sharpness witnesses under standard Lean axioms -/

namespace CoxeterMatrix

/-- The hyperbolic `(2, 3, 7)` triangle Coxeter matrix on `Fin 3`. -/
def triangle237 : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j : Fin 3 ↦
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 3
    else 7
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢

theorem triangle237_def :
    triangle237.M = Matrix.of (fun i j : Fin 3 ↦
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 3
      else 7) := (rfl)

@[simp, grind =]
theorem triangle237_apply (i j : Fin 3) :
    triangle237 i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 3
      else 7 := (rfl)

private lemma dihedral_posDef_of_two_le {m : ℕ} (hm : 2 ≤ m) {x y : ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + y ^ 2 - 2 * x * y * Real.cos (Real.pi / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpi_div_pos : 0 < Real.pi / m := div_pos Real.pi_pos hm0
  have hpi_div_le : Real.pi / m ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast hm)
  have hcos_nn : 0 ≤ Real.cos (Real.pi / m) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi_div_le⟩
  have hcos_lt : Real.cos (Real.pi / m) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hpi_div_pos
  have hsum_pos : 0 < x ^ 2 + y ^ 2 := by
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
  have h2xy : 2 * x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hmul : 2 * x * y * Real.cos (Real.pi / m) ≤ (x ^ 2 + y ^ 2) * Real.cos (Real.pi / m) :=
    mul_le_mul_of_nonneg_right h2xy hcos_nn
  nlinarith [mul_pos (sub_pos.mpr hcos_lt) hsum_pos]

private lemma triangle237_isIrreducible : triangle237.IsIrreducible := by
  rw [isIrreducible_iff, SimpleGraph.connected_iff]
  refine ⟨fun i j ↦ ?_, ⟨2⟩⟩
  have h02 : triangle237.graph.Adj 0 2 := by simp [graph_adj]
  have h12 : triangle237.graph.Adj 1 2 := by simp [graph_adj]
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.refl 0
  · exact h02.reachable.trans h12.symm.reachable
  · exact h02.reachable
  · exact h12.reachable.trans h02.symm.reachable
  · exact SimpleGraph.Reachable.refl 1
  · exact h12.reachable
  · exact h02.symm.reachable
  · exact h12.symm.reachable
  · exact SimpleGraph.Reachable.refl 2

/-- Positive non-vacuity witness: `CoxeterMatrix.triangle237` is compact hyperbolic. -/
theorem isCompactHyperbolic_triangle237 : triangle237.IsCompactHyperbolic := by
  have hirr : triangle237.IsIrreducible := triangle237_isIrreducible
  have hprop : ∀ J : Set (Fin 3), J ≠ Set.univ →
      (triangle237.comap (f := (Subtype.val : J → Fin 3))
        Subtype.val_injective).IsPosDefGeometricForm := by
    intro J hJ
    rw [isPosDefGeometricForm_iff]
    intro u hu
    obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem J).mp hJ
    let u' : Fin 3 →₀ ℝ := u.mapDomain Subtype.val
    have hu' : u' ≠ 0 := fun h0 ↦
      hu (Finsupp.mapDomain_injective Subtype.val_injective (by simpa [u'] using h0))
    have huk : u' k = 0 :=
      Finsupp.mapDomain_of_notMem_range u k (by simpa using hk)
    have hu'_sum : u' =
        u' 0 • Finsupp.single 0 1 + u' 1 • Finsupp.single 1 1 + u' 2 • Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp
    have h01 : triangle237.geometricForm (Finsupp.single 0 1) (Finsupp.single 1 1) = 0 := by
      simp [geometricForm_single_single, Real.cos_pi_div_two]
    have h02 : triangle237.geometricForm (Finsupp.single 0 1) (Finsupp.single 2 1) =
        -Real.cos (Real.pi / 3) := by
      simp [geometricForm_single_single]
    have h12 : triangle237.geometricForm (Finsupp.single 1 1) (Finsupp.single 2 1) =
        -Real.cos (Real.pi / 7) := by
      simp [geometricForm_single_single]
    have hform : triangle237.geometricForm u' u' =
        u' 0 ^ 2 + u' 1 ^ 2 + u' 2 ^ 2 -
          2 * u' 0 * u' 2 * Real.cos (Real.pi / 3) -
          2 * u' 1 * u' 2 * Real.cos (Real.pi / 7) := by
      conv_lhs => rw [hu'_sum]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        geometricForm_single_self, h01, h02, h12, geometricForm_comm (M := triangle237)]
      ring
    rw [← geometricForm_mapDomain_subtype]
    change 0 < triangle237.geometricForm u' u'
    rw [hform]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · have hne : u' 1 ≠ 0 ∨ u' 2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hu' (by rw [hu'_sum, huk, h.1, h.2]; simp)
      rw [huk]
      simpa using dihedral_posDef_of_two_le (m := 7) (by decide) hne
    · have hne : u' 0 ≠ 0 ∨ u' 2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hu' (by rw [hu'_sum, huk, h.1, h.2]; simp)
      rw [huk]
      simpa using dihedral_posDef_of_two_le (m := 3) (by decide) hne
    · have hne : u' 0 ≠ 0 ∨ u' 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hu' (by rw [hu'_sum, huk, h.1, h.2]; simp)
      rw [huk]
      simpa using dihedral_posDef_of_two_le (m := 2) (by decide) hne
  let v : Fin 3 →₀ ℝ :=
    (1 / 2 : ℝ) • Finsupp.single 0 1 + (Real.sqrt 3 / 2) • Finsupp.single 1 1 +
      Finsupp.single 2 1
  have hv_ne : v ≠ 0 := by
    intro h0
    have h2 := DFunLike.congr_fun h0 2
    simp [v] at h2
  have hv_lt : triangle237.geometricForm v v < 0 := by
    have h01 : triangle237.geometricForm (Finsupp.single 0 1) (Finsupp.single 1 1) = 0 := by
      simp [geometricForm_single_single, Real.cos_pi_div_two]
    have h02 : triangle237.geometricForm (Finsupp.single 0 1) (Finsupp.single 2 1) = -1 / 2 := by
      simp [geometricForm_single_single, Real.cos_pi_div_three]; norm_num
    have h12 : triangle237.geometricForm (Finsupp.single 1 1) (Finsupp.single 2 1) =
        -Real.cos (Real.pi / 7) := by
      simp [geometricForm_single_single]
    have hval : triangle237.geometricForm v v =
        3 / 2 - Real.sqrt 3 * Real.cos (Real.pi / 7) := by
      simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        geometricForm_single_self, h01, h02, h12, geometricForm_comm (M := triangle237)]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    have hcos_lt : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 7) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num))
    rw [Real.cos_pi_div_six] at hcos_lt
    have hmul : 3 / 2 < Real.sqrt 3 * Real.cos (Real.pi / 7) := by
      have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsq : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [mul_lt_mul_of_pos_left hcos_lt hsqrt_pos]
    linarith
  rcases isPosDef_or_isIrreducibleAffine_or_isCompactHyperbolic_of_forall_proper_isPosDef
      hirr hprop with hpos | haff | hch
  · exfalso; linarith [(isPosDefGeometricForm_iff triangle237).mp hpos v hv_ne]
  · exfalso; linarith [haff.2.1 v]
  · exact hch

/-- The non-compact hyperbolic `(2, 3, ∞)` triangle Coxeter matrix on `Fin 3`, with entry
`triangle23Inf 1 2 = 0` representing `∞`. -/
def triangle23Inf : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j : Fin 3 ↦
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 3
    else 0
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢

theorem triangle23Inf_def :
    triangle23Inf.M = Matrix.of (fun i j : Fin 3 ↦
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 3
      else 0) := (rfl)

@[simp, grind =]
theorem triangle23Inf_apply (i j : Fin 3) :
    triangle23Inf i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 3
      else 0 := (rfl)

/-- Sharpness witness: `CoxeterMatrix.triangle23Inf` has a Lorentzian geometric form. -/
theorem isLorentzianGeometricForm_triangle23Inf : triangle23Inf.IsLorentzianGeometricForm := by
  let v₀ : Fin 3 →₀ ℝ :=
    Finsupp.single 0 1 + (2 : ℝ) • Finsupp.single 1 1 + (2 : ℝ) • Finsupp.single 2 1
  have h01 : triangle23Inf.geometricForm (Finsupp.single 0 1) (Finsupp.single 1 1) = 0 := by
    simp [geometricForm_single_single, Real.cos_pi_div_two]
  have h02 : triangle23Inf.geometricForm (Finsupp.single 0 1) (Finsupp.single 2 1) = -1 / 2 := by
    simp [geometricForm_single_single, Real.cos_pi_div_three]; norm_num
  have h12 : triangle23Inf.geometricForm (Finsupp.single 1 1) (Finsupp.single 2 1) = -1 := by
    simp [geometricForm_single_single]
  refine ⟨v₀, ?_, fun u hu horth ↦ ?_⟩
  · have hval : triangle23Inf.geometricForm v₀ v₀ = -1 := by
      simp only [v₀, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        geometricForm_single_self, h01, h02, h12, geometricForm_comm (M := triangle23Inf)]
      norm_num
    linarith
  · have hu_sum : u =
        u 0 • Finsupp.single 0 1 + u 1 • Finsupp.single 1 1 + u 2 • Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp
    have horth_eq : triangle23Inf.geometricForm v₀ u = -(1 / 2 : ℝ) * u 2 := by
      conv_lhs => rw [hu_sum]
      simp only [v₀, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        geometricForm_single_self, h01, h02, h12, geometricForm_comm (M := triangle23Inf)]
      ring
    have hu2 : u 2 = 0 := by linarith
    have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (by rw [hu_sum, h.1, h.2, hu2]; simp)
    have hform : triangle23Inf.geometricForm u u = u 0 ^ 2 + u 1 ^ 2 := by
      conv_lhs => rw [hu_sum]
      rw [hu2, zero_smul, add_zero]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        geometricForm_single_self, h01, geometricForm_comm (M := triangle23Inf)]
      ring
    rw [hform]
    rcases hu01 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

/-- Sharpness witness: `CoxeterMatrix.triangle23Inf` is Lorentzian yet NOT compact hyperbolic,
because the proper parabolic restriction to `{1, 2}` has an infinite dihedral group. -/
theorem not_isCompactHyperbolic_triangle23Inf : ¬ triangle23Inf.IsCompactHyperbolic := by
  intro hch
  let J : Set (Fin 3) := {1, 2}
  have hJ : J ≠ Set.univ := fun heq ↦ by
    have h0 : (0 : Fin 3) ∈ J := heq ▸ Set.mem_univ 0
    simp only [J, Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    exact absurd h0 (by decide)
  let u : J →₀ ℝ := Finsupp.single ⟨1, by simp [J]⟩ 1 + Finsupp.single ⟨2, by simp [J]⟩ 1
  have hu : u ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 ⟨1, by simp [J]⟩
    simp [u] at h1
  have hpos :=
    (isPosDefGeometricForm_iff _).mp (hch.isPosDefGeometricForm_comap_of_ne_univ hJ) u hu
  have hzero :
      (triangle23Inf.comap (f := (Subtype.val : J → Fin 3)) Subtype.val_injective).geometricForm
        u u = 0 := by
    simp only [u, map_add, LinearMap.add_apply, geometricForm_single_single, comap_apply,
      triangle23Inf_apply]
    norm_num
  linarith

/-- Negative witness: the affine matrix `CoxeterMatrix.infiniteDihedral` is not compact
hyperbolic. -/
theorem not_isCompactHyperbolic_infiniteDihedral : ¬ infiniteDihedral.IsCompactHyperbolic :=
  fun hch ↦ hch.not_isIrreducibleAffine isIrreducibleAffine_infiniteDihedral

/-- Negative witness: the finite-type matrix `CoxeterMatrix.A 2` is not compact hyperbolic. -/
theorem not_isCompactHyperbolic_A_two : ¬ (CoxeterMatrix.A 2).IsCompactHyperbolic :=
  fun hch ↦ hch.not_isPosDefGeometricForm isPosDefGeometricForm_A_two

end CoxeterMatrix

end
