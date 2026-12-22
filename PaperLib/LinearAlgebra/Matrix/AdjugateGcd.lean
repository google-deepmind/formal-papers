module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Adjugate Content, Quotient Cyclicity, and Two-Dimensional Lattice Multiplicity

This module develops the adjugate content (`Matrix.adjugateGcd`) of square integer matrices,
its unimodular invariance and equivalence with quotient cyclicity via Smith normal form and
invariant-factor theory, and the intrinsic basis-free multiplicity
(`AddSubgroup.latticeMultiplicity2D`), rescaling (`AddSubgroup.rescaleLattice2D`),
invariant-factor product decomposition, and uniqueness criterion for finite-index sublattices of
`Fin 2 → ℤ`.

## Main declarations

* `Matrix.adjugateGcd`, `Matrix.adjugateGcd_def`, `Matrix.dvd_adjugateGcd_iff`,
  `Matrix.int_dvd_adjugateGcd_iff`, `Matrix.adjugateGcd_dvd_natAbs_adjugate`,
  `Matrix.adjugateGcd_dvd_adjugate`, `Matrix.adjugateGcd_transpose`,
  `Matrix.adjugateGcd_submatrix_equiv_self`, `Matrix.adjugateGcd_of_isEmpty`,
  `Matrix.adjugateGcd_one`, `Matrix.adjugateGcd_fin_two`, `Matrix.adjugateGcd_dvd_mul_left`,
  `Matrix.adjugateGcd_dvd_mul_right`, `Matrix.adjugateGcd_mul_left_of_isUnit_det`,
  `Matrix.adjugateGcd_mul_right_of_isUnit_det`, `Matrix.adjugateGcd_mul_of_isUnit_det`:
  adjugate entry gcd and unimodular invariance.
* `Matrix.isAddCyclic_quotient_range_mulVecLin_iff_adjugateGcd_eq_one`,
  `Matrix.isAddCyclic_quotient_range_mulVecLin_fin_two_iff`: quotient cyclicity iff unit adjugate
  content for nonempty finite nonsingular integer matrices, and its `2 × 2` specialization.
* `AddSubgroup.coordIdeal2D`, `AddSubgroup.coordIdeal2D_def`,
  `AddSubgroup.latticeMultiplicity2D`, `AddSubgroup.latticeMultiplicity2D_def`,
  `AddSubgroup.int_dvd_latticeMultiplicity2D_iff`, `AddSubgroup.dvd_latticeMultiplicity2D_iff`,
  `AddSubgroup.latticeMultiplicity2D_dvd_coord`,
  `AddSubgroup.latticeMultiplicity2D_range_mulVecLin_fin_two`,
  `AddSubgroup.latticeMultiplicity2D_range_mulVecLin`, `AddSubgroup.rescaleLattice2D`,
  `AddSubgroup.rescaleLattice2D_def`, `AddSubgroup.mem_rescaleLattice2D_iff`,
  `AddSubgroup.latticeMultiplicity2D_pos`, `AddSubgroup.instFiniteIndexRescaleLattice2D`,
  `AddSubgroup.index_rescaleLattice2D_mul_sq`, `AddSubgroup.latticeMultiplicity2D_sq_dvd_index`,
  `AddSubgroup.latticeMultiplicity2D_rescaleLattice2D`, `AddSubgroup.eq_of_rescaleLattice2D_eq`,
  `AddSubgroup.isAddCyclic_quotient_rescaleLattice2D`,
  `AddSubgroup.isAddCyclic_quotient_iff_latticeMultiplicity2D_eq_one`,
  `AddSubgroup.nonempty_quotient_addEquiv_zmod_prod_zmod`,
  `AddSubgroup.latticeMultiplicity2D_eq_one_of_squarefree_index`,
  `AddSubgroup.isAddCyclic_quotient_of_squarefree_index`: 2D multiplicity and quotient structure.
* `AddSubgroup.exists_mem_gcd_natAbs_eq_latticeMultiplicity2D`,
  `AddSubgroup.eq_of_latticeMultiplicity2D_eq_of_index_eq`: primitive-multiplicity vector and
  lattice uniqueness.
* `Matrix.isAddCyclic_quotient_range_mulVecLin_fin_zero`,
  `Matrix.not_isAddCyclic_quotient_iff_adjugateGcd_eq_one_fin_zero`,
  `Matrix.isAddCyclic_quotient_range_mulVecLin_fin_two_witness`,
  `Matrix.not_isAddCyclic_quotient_range_mulVecLin_fin_two_witness`,
  `AddSubgroup.exists_ne_of_latticeMultiplicity2D_eq_of_index_eq_of_mem`,
  `AddSubgroup.exists_not_isAddCyclic_quotient_multiplicity_two`: sharpness and non-vacuity
  witnesses.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### Adjugate content and unimodular invariance -/

section AdjugateGcd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The greatest common divisor of the absolute values of all entries of the classical adjugate
of a square integer matrix `N`. -/
def adjugateGcd (N : Matrix ι ι ℤ) : ℕ :=
  Finset.univ.gcd fun p : ι × ι ↦ (N.adjugate p.1 p.2).natAbs

/-- Definitional equation for `Matrix.adjugateGcd`. -/
theorem adjugateGcd_def (N : Matrix ι ι ℤ) :
    N.adjugateGcd = Finset.univ.gcd fun p : ι × ι ↦ (N.adjugate p.1 p.2).natAbs :=
  rfl

/-- A natural number divides `N.adjugateGcd` if and only if it divides `|(N.adjugate i j)|`
for all indices `i` and `j`. -/
@[simp, grind =]
theorem dvd_adjugateGcd_iff {N : Matrix ι ι ℤ} {k : ℕ} :
    k ∣ N.adjugateGcd ↔ ∀ i j : ι, k ∣ (N.adjugate i j).natAbs := by
  rw [adjugateGcd_def, Finset.dvd_gcd_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h ⟨i, j⟩ _ ↦ h i j⟩

/-- An integer divides `(N.adjugateGcd : ℤ)` if and only if it divides every entry of
`N.adjugate`. -/
theorem int_dvd_adjugateGcd_iff {N : Matrix ι ι ℤ} {z : ℤ} :
    z ∣ (N.adjugateGcd : ℤ) ↔ ∀ i j : ι, z ∣ N.adjugate i j := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, dvd_adjugateGcd_iff]
  simp_rw [Int.natAbs_dvd_natAbs]

/-- `N.adjugateGcd` divides `|(N.adjugate i j)|` for every `(i, j)`. -/
theorem adjugateGcd_dvd_natAbs_adjugate (N : Matrix ι ι ℤ) (i j : ι) :
    N.adjugateGcd ∣ (N.adjugate i j).natAbs :=
  dvd_adjugateGcd_iff.mp dvd_rfl i j

/-- `(N.adjugateGcd : ℤ)` divides every entry `N.adjugate i j`. -/
theorem adjugateGcd_dvd_adjugate (N : Matrix ι ι ℤ) (i j : ι) :
    (N.adjugateGcd : ℤ) ∣ N.adjugate i j :=
  Int.natCast_dvd.mpr (N.adjugateGcd_dvd_natAbs_adjugate i j)

/-- Transposition preserves `Matrix.adjugateGcd`. -/
@[simp]
theorem adjugateGcd_transpose (N : Matrix ι ι ℤ) : Nᵀ.adjugateGcd = N.adjugateGcd := by
  apply Nat.dvd_antisymm
  · rw [dvd_adjugateGcd_iff]
    intro i j
    have hij : N.adjugate i j = Nᵀ.adjugate j i :=
      congr_fun₂ (Matrix.adjugate_transpose N) j i
    rw [hij]
    exact Nᵀ.adjugateGcd_dvd_natAbs_adjugate j i
  · rw [dvd_adjugateGcd_iff]
    intro i j
    have hij : Nᵀ.adjugate i j = N.adjugate j i :=
      (congr_fun₂ (Matrix.adjugate_transpose N) i j).symm
    rw [hij]
    exact N.adjugateGcd_dvd_natAbs_adjugate j i

/-- Reindexing rows and columns by a bijection preserves `Matrix.adjugateGcd`. -/
theorem adjugateGcd_submatrix_equiv_self {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (N : Matrix ι ι ℤ) : (N.submatrix e e).adjugateGcd = N.adjugateGcd := by
  apply Nat.dvd_antisymm
  · rw [dvd_adjugateGcd_iff]
    intro i j
    have h := (N.submatrix e e).adjugateGcd_dvd_natAbs_adjugate (e.symm i) (e.symm j)
    simpa [Matrix.adjugate_submatrix_equiv_self] using h
  · rw [dvd_adjugateGcd_iff]
    intro i j
    simpa [Matrix.adjugate_submatrix_equiv_self] using N.adjugateGcd_dvd_natAbs_adjugate (e i) (e j)

/-- On an empty index type, `Matrix.adjugateGcd` vanishes. -/
@[simp]
theorem adjugateGcd_of_isEmpty [IsEmpty ι] (N : Matrix ι ι ℤ) : N.adjugateGcd = 0 := by
  simp [adjugateGcd_def]

/-- The adjugate content of the identity matrix on a nonempty finite index type is `1`. -/
@[simp]
theorem adjugateGcd_one [Nonempty ι] : adjugateGcd (1 : Matrix ι ι ℤ) = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := (1 : Matrix ι ι ℤ).adjugateGcd_dvd_natAbs_adjugate i i
  rw [Matrix.adjugate_one, Matrix.one_apply_eq] at h
  exact Nat.eq_one_of_dvd_one h

/-- Multiplying on the left preserves divisibility by `N.adjugateGcd`. -/
theorem adjugateGcd_dvd_mul_left (U N : Matrix ι ι ℤ) : N.adjugateGcd ∣ (U * N).adjugateGcd := by
  rw [dvd_adjugateGcd_iff]
  intro i j
  rw [← Int.natCast_dvd, Matrix.adjugate_mul_distrib]
  simpa using Matrix.dvd_mul_mul_apply (N.adjugateGcd_dvd_adjugate) (1 : Matrix ι ι ℤ)
    U.adjugate i j

/-- Multiplying on the right preserves divisibility by `N.adjugateGcd`. -/
theorem adjugateGcd_dvd_mul_right (N U : Matrix ι ι ℤ) : N.adjugateGcd ∣ (N * U).adjugateGcd := by
  rw [dvd_adjugateGcd_iff]
  intro i j
  rw [← Int.natCast_dvd, Matrix.adjugate_mul_distrib]
  simpa using Matrix.dvd_mul_mul_apply (N.adjugateGcd_dvd_adjugate) U.adjugate
    (1 : Matrix ι ι ℤ) i j

/-- Left multiplication by a unimodular integer matrix preserves `Matrix.adjugateGcd`. -/
theorem adjugateGcd_mul_left_of_isUnit_det {U N : Matrix ι ι ℤ} (hU : IsUnit U.det) :
    (U * N).adjugateGcd = N.adjugateGcd := by
  refine Nat.dvd_antisymm ?_ (adjugateGcd_dvd_mul_left U N)
  have h := adjugateGcd_dvd_mul_left U⁻¹ (U * N)
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul] at h

/-- Right multiplication by a unimodular integer matrix preserves `Matrix.adjugateGcd`. -/
theorem adjugateGcd_mul_right_of_isUnit_det {N U : Matrix ι ι ℤ} (hU : IsUnit U.det) :
    (N * U).adjugateGcd = N.adjugateGcd := by
  refine Nat.dvd_antisymm ?_ (adjugateGcd_dvd_mul_right N U)
  have h := adjugateGcd_dvd_mul_right (N * U) U⁻¹
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one] at h

/-- Two-sided multiplication by unimodular integer matrices preserves `Matrix.adjugateGcd`. -/
theorem adjugateGcd_mul_of_isUnit_det {U₁ N U₂ : Matrix ι ι ℤ} (hU₁ : IsUnit U₁.det)
    (hU₂ : IsUnit U₂.det) : (U₁ * N * U₂).adjugateGcd = N.adjugateGcd := by
  rw [adjugateGcd_mul_right_of_isUnit_det hU₂, adjugateGcd_mul_left_of_isUnit_det hU₁]

/-- Explicit greatest common divisor formula for `Matrix.adjugateGcd` on `2 × 2` integer
matrices. -/
theorem adjugateGcd_fin_two (a b c d : ℤ) :
    adjugateGcd !![a, c; b, d] =
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) (Nat.gcd c.natAbs d.natAbs) := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa [Matrix.adjugate_fin_two_of] using
        adjugateGcd_dvd_natAbs_adjugate !![a, c; b, d] 1 1
    · simpa [Matrix.adjugate_fin_two_of] using
        adjugateGcd_dvd_natAbs_adjugate !![a, c; b, d] 1 0
    · simpa [Matrix.adjugate_fin_two_of] using
        adjugateGcd_dvd_natAbs_adjugate !![a, c; b, d] 0 1
    · simpa [Matrix.adjugate_fin_two_of] using
        adjugateGcd_dvd_natAbs_adjugate !![a, c; b, d] 0 0
  · rw [dvd_adjugateGcd_iff, Matrix.adjugate_fin_two_of]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    · simpa using dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · simpa using dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    · simpa using dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)

end AdjugateGcd

/-! ### Quotient cyclicity via adjugate content -/

section QuotientCyclicity

private lemma isUnit_det_gl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.GeneralLinearGroup ι ℤ) : IsUnit (U : Matrix ι ι ℤ).det :=
  Matrix.isUnit_det_of_right_inverse (show (U : Matrix ι ι ℤ) * (↑U⁻¹ : Matrix ι ι ℤ) = 1 by simp)

private lemma adjugateGcd_diagonal_chain {d : ℕ} [NeZero d] {a : Fin d → ℤ}
    (ha_dvd : ∀ ⦃i j : Fin d⦄, i ≤ j → a i ∣ a j) :
    (Matrix.diagonal a).adjugateGcd =
      ∏ j ∈ Finset.univ.erase ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩, (a j).natAbs := by
  let ilast : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  have hilast : ∀ i : Fin d, i ≤ ilast := fun i ↦ Nat.le_sub_one_of_lt i.isLt
  apply Nat.dvd_antisymm
  · have h := (Matrix.diagonal a).adjugateGcd_dvd_natAbs_adjugate ilast ilast
    simpa [Matrix.adjugate_diagonal] using h
  · rw [dvd_adjugateGcd_iff]
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.adjugate_diagonal, Matrix.diagonal_apply_eq, Int.natAbs_prod]
      by_cases hi : i = ilast
      · subst hi; exact dvd_rfl
      · have hprod₁ := Finset.mul_prod_erase (Finset.univ.erase ilast) (fun k ↦ (a k).natAbs)
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
        have hprod₂ := Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ (a k).natAbs)
          (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩)
        have herase : (Finset.univ.erase ilast).erase i = (Finset.univ.erase i).erase ilast := by
          ext k
          simp [and_comm]
        rw [← hprod₁, ← hprod₂, herase]
        exact mul_dvd_mul_right (Int.natAbs_dvd_natAbs.mpr (ha_dvd (hilast i))) _
    · rw [Matrix.adjugate_diagonal, Matrix.diagonal_apply_ne _ hij, Int.natAbs_zero]
      exact dvd_zero _

private noncomputable def quotientRangeMulVecEquivPiZMod {d : ℕ} (N : Matrix (Fin d) (Fin d) ℤ)
    (L R : Matrix.GeneralLinearGroup (Fin d) ℤ) (a : Fin d → ℤ) (ha_pos : ∀ i, 0 < a i)
    (hsnf : (L : Matrix (Fin d) (Fin d) ℤ) * N * (R : Matrix (Fin d) (Fin d) ℤ) =
      Matrix.diagonal a) :
    ((Fin d → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup) ≃+
      (∀ i : Fin d, ZMod (a i).natAbs) := by
  let φ : (Fin d → ℤ) →+ (∀ i : Fin d, ZMod (a i).natAbs) :=
    { toFun := fun x i ↦ (((L : Matrix (Fin d) (Fin d) ℤ) *ᵥ x) i : ZMod (a i).natAbs)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add] }
  have hφ_surj : Function.Surjective φ := by
    intro y
    choose z hz using fun i ↦ ZMod.intCast_surjective (y i)
    refine ⟨(↑L⁻¹ : Matrix (Fin d) (Fin d) ℤ) *ᵥ z, funext fun i ↦ ?_⟩
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec_mulVec]
    have hL : (L : Matrix (Fin d) (Fin d) ℤ) * (↑L⁻¹ : Matrix (Fin d) (Fin d) ℤ) = 1 := by simp
    rw [hL, Matrix.one_mulVec]
    exact hz i
  have hker : φ.ker = (LinearMap.range N.mulVecLin).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, funext_iff, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.mem_toAddSubgroup,
      LinearMap.mem_range, Matrix.mulVecLin_apply]
    have hnat : ∀ i, ((a i).natAbs : ℤ) = a i := fun i ↦ Int.natAbs_of_nonneg (ha_pos i).le
    simp_rw [hnat]
    constructor
    · intro hx
      choose u hu using hx
      refine ⟨(R : Matrix (Fin d) (Fin d) ℤ) *ᵥ u, fun i ↦ ?_⟩
      have hmul : (L : Matrix (Fin d) (Fin d) ℤ) *ᵥ (N *ᵥ ((R : Matrix (Fin d) (Fin d) ℤ) *ᵥ u)) =
          (L : Matrix (Fin d) (Fin d) ℤ) *ᵥ x := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsnf]
        ext j
        simp [Matrix.mulVec_diagonal, hu j]
      have hL : (↑L⁻¹ : Matrix (Fin d) (Fin d) ℤ) * (L : Matrix (Fin d) (Fin d) ℤ) = 1 := by simp
      have hinj := congrArg ((↑L⁻¹ : Matrix (Fin d) (Fin d) ℤ) *ᵥ ·) hmul
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hL, Matrix.one_mul,
        Matrix.one_mulVec] at hinj
      rw [← Matrix.mulVec_mulVec] at hinj
      exact congrFun hinj i
    · rintro ⟨v, hv⟩ i
      have hv' : N *ᵥ v = x := funext hv
      subst hv'
      have hR : (R : Matrix (Fin d) (Fin d) ℤ) * (↑R⁻¹ : Matrix (Fin d) (Fin d) ℤ) = 1 := by simp
      have hmul : (L : Matrix (Fin d) (Fin d) ℤ) *ᵥ (N *ᵥ v) =
          Matrix.diagonal a *ᵥ ((↑R⁻¹ : Matrix (Fin d) (Fin d) ℤ) *ᵥ v) := by
        calc (L : Matrix (Fin d) (Fin d) ℤ) *ᵥ (N *ᵥ v)
            = ((L : Matrix (Fin d) (Fin d) ℤ) * N) *ᵥ (((R : Matrix (Fin d) (Fin d) ℤ) *
                (↑R⁻¹ : Matrix (Fin d) (Fin d) ℤ)) *ᵥ v) := by
              rw [hR, Matrix.one_mulVec, Matrix.mulVec_mulVec]
          _ = Matrix.diagonal a *ᵥ ((↑R⁻¹ : Matrix (Fin d) (Fin d) ℤ) *ᵥ v) := by
              simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hsnf]
      rw [congrFun hmul i, Matrix.mulVec_diagonal]
      exact dvd_mul_right _ _
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)

private lemma isAddCyclic_quotient_range_mulVecLin_fin_iff_adjugateGcd_eq_one
    {d : ℕ} [NeZero d] (N : Matrix (Fin d) (Fin d) ℤ) (hN : N.det ≠ 0) :
    IsAddCyclic ((Fin d → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup) ↔
      N.adjugateGcd = 1 := by
  obtain ⟨L, R, a, ha_pos, ha_dvd, hsnf⟩ := Matrix.exists_smith_normal_form_of_det_ne_zero N hN
  let e := quotientRangeMulVecEquivPiZMod N L R a ha_pos hsnf
  have hfinite : ∀ i : Fin d, Finite (ZMod (a i).natAbs) := fun i ↦ by
    have : NeZero (a i).natAbs := ⟨Int.natAbs_ne_zero.mpr (ha_pos i).ne'⟩
    infer_instance
  rw [e.isAddCyclic, IsAddCyclic.iff_exponent_eq_card]
  have hgcd : N.adjugateGcd = (Matrix.diagonal a).adjugateGcd := by
    rw [← hsnf, adjugateGcd_mul_of_isUnit_det (isUnit_det_gl L) (isUnit_det_gl R)]
  rw [hgcd, adjugateGcd_diagonal_chain ha_dvd]
  let ilast : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  have hexp : AddMonoid.exponent (∀ i : Fin d, ZMod (a i).natAbs) = (a ilast).natAbs := by
    rw [AddMonoid.exponent_pi]
    simp_rw [ZMod.exponent]
    apply Nat.dvd_antisymm
    · exact Finset.lcm_dvd fun i _ ↦
        Int.natAbs_dvd_natAbs.mpr (ha_dvd (Nat.le_sub_one_of_lt i.isLt))
    · exact Finset.dvd_lcm (Finset.mem_univ ilast)
  have hcard : Nat.card (∀ i : Fin d, ZMod (a i).natAbs) =
      (a ilast).natAbs * ∏ j ∈ Finset.univ.erase ilast, (a j).natAbs := by
    rw [Nat.card_pi]
    simp_rw [Nat.card_zmod]
    exact (Finset.mul_prod_erase Finset.univ (fun j ↦ (a j).natAbs) (Finset.mem_univ ilast)).symm
  rw [hexp, hcard]
  have hpos : 0 < (a ilast).natAbs := Int.natAbs_pos.mpr (ha_pos ilast).ne'
  constructor
  · intro h
    exact (mul_left_cancel₀ hpos.ne' (by simpa using h.symm))
  · intro h
    rw [h, mul_one]

/-- **Quotient cyclicity via adjugate content.** For a nonempty finite index type `ι` and a
nonsingular square integer matrix `N : Matrix ι ι ℤ`, the cokernel quotient
`(ι → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup` is cyclic if and only if
`N.adjugateGcd = 1`. -/
theorem isAddCyclic_quotient_range_mulVecLin_iff_adjugateGcd_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (N : Matrix ι ι ℤ) (hN : N.det ≠ 0) :
    IsAddCyclic ((ι → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup) ↔ N.adjugateGcd = 1 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hne : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  let N' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℤ := N.submatrix e.symm e.symm
  have hN' : N'.det ≠ 0 := by
    simpa [N', Matrix.det_submatrix_equiv_self] using hN
  let ψ : (ι → ℤ) ≃+ (Fin (Fintype.card ι) → ℤ) :=
    { toFun := fun v i ↦ v (e.symm i)
      invFun := fun w j ↦ w (e j)
      left_inv := fun v ↦ by ext j; simp
      right_inv := fun w ↦ by ext i; simp
      map_add' := fun _ _ ↦ rfl }
  have hmap : (LinearMap.range N.mulVecLin).toAddSubgroup.map ψ.toAddMonoidHom =
      (LinearMap.range N'.mulVecLin).toAddSubgroup := by
    ext w
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
      Matrix.mulVecLin_apply, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨x, ⟨v, rfl⟩, rfl⟩
      refine ⟨ψ v, funext fun i ↦ ?_⟩
      simp [ψ, N', Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
    · rintro ⟨u, rfl⟩
      refine ⟨N *ᵥ (ψ.symm u), ⟨ψ.symm u, rfl⟩, funext fun i ↦ ?_⟩
      simp [ψ, N', Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
  let qEquiv : ((ι → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup) ≃+
      ((Fin (Fintype.card ι) → ℤ) ⧸ (LinearMap.range N'.mulVecLin).toAddSubgroup) :=
    QuotientAddGroup.congr (LinearMap.range N.mulVecLin).toAddSubgroup
      (LinearMap.range N'.mulVecLin).toAddSubgroup ψ hmap
  rw [qEquiv.isAddCyclic, isAddCyclic_quotient_range_mulVecLin_fin_iff_adjugateGcd_eq_one N' hN',
    ← adjugateGcd_submatrix_equiv_self e.symm N]

/-- Specialization of `Matrix.isAddCyclic_quotient_range_mulVecLin_iff_adjugateGcd_eq_one` to
nonsingular `2 × 2` integer matrices `!![a, c; b, d]`. -/
theorem isAddCyclic_quotient_range_mulVecLin_fin_two_iff {a b c d : ℤ}
    (hdet : (!![a, c; b, d] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0) :
    IsAddCyclic ((Fin 2 → ℤ) ⧸
        (LinearMap.range (!![a, c; b, d] : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin).toAddSubgroup) ↔
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) (Nat.gcd c.natAbs d.natAbs) = 1 := by
  rw [isAddCyclic_quotient_range_mulVecLin_iff_adjugateGcd_eq_one _ hdet, adjugateGcd_fin_two]

end QuotientCyclicity

end Matrix

/-! ### Intrinsic basis-free 2D lattice multiplicity, rescaling, and uniqueness -/

namespace AddSubgroup

section MultiplicityDefs

/-- The coordinate ideal of a sublattice `L ≤ (Fin 2 → ℤ)`, defined intrinsically without bases as
the supremum of its projections onto the two coordinates. -/
def coordIdeal2D (L : AddSubgroup (Fin 2 → ℤ)) : Ideal ℤ :=
  L.toIntSubmodule.map (LinearMap.proj 0) ⊔ L.toIntSubmodule.map (LinearMap.proj 1)

/-- Definitional equation for `AddSubgroup.coordIdeal2D`. -/
theorem coordIdeal2D_def (L : AddSubgroup (Fin 2 → ℤ)) :
    L.coordIdeal2D =
      L.toIntSubmodule.map (LinearMap.proj 0) ⊔ L.toIntSubmodule.map (LinearMap.proj 1) :=
  rfl

/-- The intrinsic multiplicity `e(L)` of a sublattice `L ≤ (Fin 2 → ℤ)`, defined as the
nonnegative generator of `L.coordIdeal2D`. -/
noncomputable def latticeMultiplicity2D (L : AddSubgroup (Fin 2 → ℤ)) : ℕ :=
  (Submodule.IsPrincipal.generator L.coordIdeal2D).natAbs

/-- Definitional equation for `AddSubgroup.latticeMultiplicity2D`. -/
theorem latticeMultiplicity2D_def (L : AddSubgroup (Fin 2 → ℤ)) :
    L.latticeMultiplicity2D = (Submodule.IsPrincipal.generator L.coordIdeal2D).natAbs :=
  rfl

/-- An integer divides `(L.latticeMultiplicity2D : ℤ)` if and only if it divides both
coordinates of every vector in `L`. -/
theorem int_dvd_latticeMultiplicity2D_iff {L : AddSubgroup (Fin 2 → ℤ)} {d : ℤ} :
    d ∣ (L.latticeMultiplicity2D : ℤ) ↔ ∀ v ∈ L, d ∣ v 0 ∧ d ∣ v 1 := by
  rw [latticeMultiplicity2D_def, Int.dvd_natAbs, ← Ideal.mem_span_singleton]
  set g := Submodule.IsPrincipal.generator L.coordIdeal2D
  have hspan : Ideal.span {g} = L.coordIdeal2D := Ideal.span_singleton_generator L.coordIdeal2D
  have hmem : g ∈ Ideal.span {d} ↔ L.coordIdeal2D ≤ Ideal.span {d} := by
    constructor
    · intro h
      rw [← hspan, Ideal.span_le]
      exact Set.singleton_subset_iff.mpr h
    · intro h
      exact h (hspan ▸ Ideal.subset_span (Set.mem_singleton g))
  have hle : L.coordIdeal2D ≤ Ideal.span {d} ↔ ∀ v ∈ L, d ∣ v 0 ∧ d ∣ v 1 := by
    rw [coordIdeal2D_def, sup_le_iff, Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
    constructor
    · rintro ⟨h0, h1⟩ v hv
      exact ⟨Ideal.mem_span_singleton.mp (h0 hv), Ideal.mem_span_singleton.mp (h1 hv)⟩
    · intro h
      exact ⟨fun v hv ↦ Ideal.mem_span_singleton.mpr (h v hv).1,
        fun v hv ↦ Ideal.mem_span_singleton.mpr (h v hv).2⟩
  exact hmem.trans hle

/-- A natural number divides `L.latticeMultiplicity2D` if and only if its integer cast divides
both coordinates of every vector in `L`. -/
theorem dvd_latticeMultiplicity2D_iff {L : AddSubgroup (Fin 2 → ℤ)} {k : ℕ} :
    k ∣ L.latticeMultiplicity2D ↔ ∀ v ∈ L, (k : ℤ) ∣ v 0 ∧ (k : ℤ) ∣ v 1 := by
  rw [← Int.natCast_dvd_natCast, int_dvd_latticeMultiplicity2D_iff]

/-- The multiplicity `L.latticeMultiplicity2D` divides both coordinates of every vector `v ∈ L`. -/
theorem latticeMultiplicity2D_dvd_coord (L : AddSubgroup (Fin 2 → ℤ)) (v : Fin 2 → ℤ)
    (hv : v ∈ L) : (L.latticeMultiplicity2D : ℤ) ∣ v 0 ∧ (L.latticeMultiplicity2D : ℤ) ∣ v 1 :=
  dvd_latticeMultiplicity2D_iff.mp dvd_rfl v hv

/-- Explicit gcd formula for `AddSubgroup.latticeMultiplicity2D` on the column span of a `2 × 2`
integer matrix `!![a, c; b, d]`. -/
theorem latticeMultiplicity2D_range_mulVecLin_fin_two (a b c d : ℤ) :
    latticeMultiplicity2D
        (LinearMap.range (!![a, c; b, d] : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin).toAddSubgroup =
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) (Nat.gcd c.natAbs d.natAbs) := by
  set L := (LinearMap.range (!![a, c; b, d] : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin).toAddSubgroup
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    have h1 := L.latticeMultiplicity2D_dvd_coord ![a, b]
      ⟨![1, 0], by ext i; fin_cases i <;> simp [Matrix.mulVec]⟩
    have h2 := L.latticeMultiplicity2D_dvd_coord ![c, d]
      ⟨![0, 1], by ext i; fin_cases i <;> simp [Matrix.mulVec]⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact Int.natCast_dvd.mp h1.1
    · exact Int.natCast_dvd.mp h1.2
    · exact Int.natCast_dvd.mp h2.1
    · exact Int.natCast_dvd.mp h2.2
  · rw [dvd_latticeMultiplicity2D_iff]
    rintro v ⟨x, rfl⟩
    have ha : (Nat.gcd (Nat.gcd a.natAbs b.natAbs) (Nat.gcd c.natAbs d.natAbs) : ℤ) ∣ a :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have hb : (Nat.gcd (Nat.gcd a.natAbs b.natAbs) (Nat.gcd c.natAbs d.natAbs) : ℤ) ∣ b :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hc : (Nat.gcd (Nat.gcd a.natAbs b.natAbs) (Nat.gcd c.natAbs d.natAbs) : ℤ) ∣ c :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hd : (Nat.gcd (Nat.gcd a.natAbs b.natAbs) (Nat.gcd c.natAbs d.natAbs) : ℤ) ∣ d :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    exact ⟨dvd_add (ha.mul_right _) (hc.mul_right _), dvd_add (hb.mul_right _) (hd.mul_right _)⟩

/-- The multiplicity of the column span of a `2 × 2` integer matrix equals its adjugate gcd. -/
theorem latticeMultiplicity2D_range_mulVecLin (N : Matrix (Fin 2) (Fin 2) ℤ) :
    latticeMultiplicity2D (LinearMap.range N.mulVecLin).toAddSubgroup = N.adjugateGcd := by
  have hN : N = !![N 0 0, N 0 1; N 1 0, N 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  conv_lhs => rw [hN, latticeMultiplicity2D_range_mulVecLin_fin_two]
  conv_rhs => rw [hN, Matrix.adjugateGcd_fin_two]

/-- The rescaled sublattice `(1 / e) L := {w ∈ ℤ² | e • w ∈ L}`, where
`e = L.latticeMultiplicity2D`. -/
noncomputable def rescaleLattice2D (L : AddSubgroup (Fin 2 → ℤ)) : AddSubgroup (Fin 2 → ℤ) where
  carrier := {w | (L.latticeMultiplicity2D : ℤ) • w ∈ L}
  zero_mem' := by simp
  add_mem' ha hb := by simpa only [Set.mem_ofPred_eq, smul_add] using L.add_mem ha hb
  neg_mem' ha := by simpa only [Set.mem_ofPred_eq, smul_neg] using L.neg_mem ha

/-- Definitional carrier characterization of `AddSubgroup.rescaleLattice2D`. -/
theorem rescaleLattice2D_def (L : AddSubgroup (Fin 2 → ℤ)) :
    (L.rescaleLattice2D : Set (Fin 2 → ℤ)) = {w | (L.latticeMultiplicity2D : ℤ) • w ∈ L} :=
  rfl

/-- Membership characterization for `AddSubgroup.rescaleLattice2D`. -/
@[simp, grind =]
theorem mem_rescaleLattice2D_iff {L : AddSubgroup (Fin 2 → ℤ)} {w : Fin 2 → ℤ} :
    w ∈ L.rescaleLattice2D ↔ (L.latticeMultiplicity2D : ℤ) • w ∈ L :=
  Iff.rfl

end MultiplicityDefs

section FiniteIndexStructure

private lemma exists_smul_eq_of_mem_latticeMultiplicity2D {L : AddSubgroup (Fin 2 → ℤ)}
    {v : Fin 2 → ℤ} (hv : v ∈ L) :
    ∃ w : Fin 2 → ℤ, (L.latticeMultiplicity2D : ℤ) • w = v := by
  have hdiv := L.latticeMultiplicity2D_dvd_coord v hv
  refine ⟨![v 0 / (L.latticeMultiplicity2D : ℤ), v 1 / (L.latticeMultiplicity2D : ℤ)], ?_⟩
  ext i
  fin_cases i
  · exact Int.mul_ediv_cancel' hdiv.1
  · exact Int.mul_ediv_cancel' hdiv.2

private lemma index_range_mulVecLin_eq_natAbs_det {d : ℕ} {N : Matrix (Fin d) (Fin d) ℤ}
    (_hN : N.det ≠ 0) :
    (LinearMap.range N.mulVecLin).toAddSubgroup.index = N.det.natAbs := by
  have h := LinearMap.index_range_eq_natAbs_det_toMatrix (Pi.basisFun ℤ (Fin d))
    (Pi.basisFun ℤ (Fin d)) N.mulVecLin
  rwa [LinearMap.det_toMatrix, Matrix.det_mulVecLin] at h

private lemma exists_matrix_range_mulVecLin_of_finiteIndex (L : AddSubgroup (Fin 2 → ℤ))
    [L.FiniteIndex] :
    ∃ N : Matrix (Fin 2) (Fin 2) ℤ,
      N.det ≠ 0 ∧ L = (LinearMap.range N.mulVecLin).toAddSubgroup ∧ L.index = N.det.natAbs := by
  obtain ⟨e⟩ := Int.addSubgroup_index_ne_zero_iff.mp (AddSubgroup.index_ne_zero_of_finite (H := L))
  let f : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    (L.subtype.comp e.symm.toAddMonoidHom).toIntLinearMap
  have hrange : (LinearMap.range f).toAddSubgroup = L := by
    ext x
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
      AddEquiv.coe_toAddMonoidHom, f]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (e.symm y).property, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  let N : Matrix (Fin 2) (Fin 2) ℤ := LinearMap.toMatrix' f
  have hN_lin : N.mulVecLin = f := LinearMap.mulVecLin_toMatrix' f
  have hidx : L.index = N.det.natAbs := by
    have h := LinearMap.index_range_eq_natAbs_det_toMatrix (Pi.basisFun ℤ (Fin 2))
      (Pi.basisFun ℤ (Fin 2)) f
    rw [LinearMap.det_toMatrix] at h
    rw [← hrange, h, ← hN_lin, Matrix.det_mulVecLin]
  have hN_det : N.det ≠ 0 := by
    rw [← Int.natAbs_ne_zero, ← hidx]; exact AddSubgroup.index_ne_zero_of_finite
  exact ⟨N, hN_det, by rw [hN_lin, hrange], hidx⟩

/-- A finite-index sublattice of `Fin 2 → ℤ` has positive multiplicity. -/
theorem latticeMultiplicity2D_pos (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    0 < L.latticeMultiplicity2D := by
  have hmem : (L.index : ℤ) • Pi.single 0 (1 : ℤ) ∈ L := by
    simpa only [natCast_zsmul] using L.nsmul_index_mem (Pi.single 0 (1 : ℤ))
  have hdvd : L.latticeMultiplicity2D ∣ L.index := by
    simpa [Int.natCast_dvd_natCast] using (L.latticeMultiplicity2D_dvd_coord _ hmem).1
  exact Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)

private lemma exists_rescaled_matrix_of_finiteIndex (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.det ≠ 0 ∧ L.rescaleLattice2D = (LinearMap.range M.mulVecLin).toAddSubgroup ∧
      L.index = M.det.natAbs * L.latticeMultiplicity2D ^ 2 := by
  obtain ⟨N, hN_det, hL_eq, hL_idx⟩ := exists_matrix_range_mulVecLin_of_finiteIndex L
  set e := L.latticeMultiplicity2D
  have he_ne : (e : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr L.latticeMultiplicity2D_pos.ne'
  have hedvd : ∀ i j : Fin 2, (e : ℤ) ∣ N i j := fun i j ↦ by
    have hc := L.latticeMultiplicity2D_dvd_coord (N *ᵥ Pi.single j 1)
      (hL_eq ▸ ⟨Pi.single j 1, rfl⟩)
    fin_cases i
    · simpa [Matrix.mulVec_single] using hc.1
    · simpa [Matrix.mulVec_single] using hc.2
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ N i j / (e : ℤ)
  have hN_eq : N = (e : ℤ) • M := by ext i j; simp [M, Int.mul_ediv_cancel' (hedvd i j)]
  have hdet_eq : N.det = (e : ℤ) ^ 2 * M.det := by rw [hN_eq, Matrix.det_smul, Fintype.card_fin]
  have hM_det : M.det ≠ 0 := fun h0 ↦ hN_det (by rw [hdet_eq, h0, mul_zero])
  have hresc_eq : L.rescaleLattice2D = (LinearMap.range M.mulVecLin).toAddSubgroup := by
    ext w
    rw [mem_rescaleLattice2D_iff]
    change (e : ℤ) • w ∈ L ↔ _
    rw [hL_eq]
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, funext fun i ↦ mul_left_cancel₀ he_ne ?_⟩
      have hx' : (e : ℤ) • (M *ᵥ x) = (e : ℤ) • w := by
        simpa only [hN_eq, Matrix.smul_mulVec] using hx
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hx' i
    · rintro ⟨x, rfl⟩
      exact ⟨x, by rw [hN_eq, Matrix.smul_mulVec]⟩
  exact ⟨M, hM_det, hresc_eq, by
    rw [hL_idx, hdet_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_comm]⟩

/-- The rescaled lattice `L.rescaleLattice2D` has finite index whenever `L` has finite index. -/
instance instFiniteIndexRescaleLattice2D (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    L.rescaleLattice2D.FiniteIndex := by
  obtain ⟨M, hM_det, hresc_eq, _⟩ := exists_rescaled_matrix_of_finiteIndex L
  refine AddSubgroup.finiteIndex_iff.mpr ?_
  rwa [hresc_eq, index_range_mulVecLin_eq_natAbs_det hM_det, Int.natAbs_ne_zero]

/-- The index of `L.rescaleLattice2D` satisfies
`L.rescaleLattice2D.index * L.latticeMultiplicity2D ^ 2 = L.index`. -/
theorem index_rescaleLattice2D_mul_sq (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    L.rescaleLattice2D.index * L.latticeMultiplicity2D ^ 2 = L.index := by
  obtain ⟨M, hM_det, hresc_eq, hidx_eq⟩ := exists_rescaled_matrix_of_finiteIndex L
  rw [hresc_eq, index_range_mulVecLin_eq_natAbs_det hM_det, ← hidx_eq]

/-- `L.latticeMultiplicity2D ^ 2` divides `L.index` for every finite-index sublattice `L` of
`Fin 2 → ℤ`. -/
theorem latticeMultiplicity2D_sq_dvd_index (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    L.latticeMultiplicity2D ^ 2 ∣ L.index :=
  ⟨L.rescaleLattice2D.index, by rw [mul_comm, index_rescaleLattice2D_mul_sq]⟩

/-- The rescaled sublattice `L.rescaleLattice2D` is primitive: its multiplicity equals `1`. -/
theorem latticeMultiplicity2D_rescaleLattice2D (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    L.rescaleLattice2D.latticeMultiplicity2D = 1 := by
  set e := L.latticeMultiplicity2D
  set k := L.rescaleLattice2D.latticeMultiplicity2D
  have hkdvd : k * e ∣ e := by
    rw [dvd_latticeMultiplicity2D_iff]
    intro v hv
    obtain ⟨w, hw_eq⟩ := exists_smul_eq_of_mem_latticeMultiplicity2D hv
    have hkw := L.rescaleLattice2D.latticeMultiplicity2D_dvd_coord w
      (mem_rescaleLattice2D_iff.mpr (hw_eq.symm ▸ hv))
    have hmul : ∀ i : Fin 2, (k : ℤ) * (e : ℤ) ∣ v i := fun i ↦ by
      rw [← congrFun hw_eq i, Pi.smul_apply, smul_eq_mul, mul_comm (e : ℤ)]
      exact mul_dvd_mul_right (by fin_cases i <;> [exact hkw.1; exact hkw.2]) (e : ℤ)
    simpa [Nat.cast_mul] using ⟨hmul 0, hmul 1⟩
  exact Nat.eq_one_of_dvd_one <| (Nat.mul_dvd_mul_iff_right L.latticeMultiplicity2D_pos).mp
    (by simpa using hkdvd)

/-- Two sublattices of `Fin 2 → ℤ` with equal multiplicities and equal rescaled lattices are
equal. -/
theorem eq_of_rescaleLattice2D_eq (L₁ L₂ : AddSubgroup (Fin 2 → ℤ))
    (he : L₁.latticeMultiplicity2D = L₂.latticeMultiplicity2D)
    (hresc : L₁.rescaleLattice2D = L₂.rescaleLattice2D) : L₁ = L₂ := by
  ext v
  have step : ∀ A B : AddSubgroup (Fin 2 → ℤ),
      A.latticeMultiplicity2D = B.latticeMultiplicity2D →
      A.rescaleLattice2D = B.rescaleLattice2D → v ∈ A → v ∈ B := by
    intro A B hAB hAB_resc hv
    obtain ⟨w, hw_eq⟩ := exists_smul_eq_of_mem_latticeMultiplicity2D hv
    have hwA : w ∈ A.rescaleLattice2D := by rwa [mem_rescaleLattice2D_iff, hw_eq]
    have hwB : w ∈ B.rescaleLattice2D := hAB_resc ▸ hwA
    rwa [mem_rescaleLattice2D_iff, ← hAB, hw_eq] at hwB
  exact ⟨step L₁ L₂ he hresc, step L₂ L₁ he.symm hresc.symm⟩

/-- The quotient `(Fin 2 → ℤ) ⧸ L.rescaleLattice2D` is cyclic for every finite-index sublattice
`L ≤ Fin 2 → ℤ`. -/
theorem isAddCyclic_quotient_rescaleLattice2D (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    IsAddCyclic ((Fin 2 → ℤ) ⧸ L.rescaleLattice2D) := by
  obtain ⟨M, hM_det, hresc_eq, _⟩ := exists_rescaled_matrix_of_finiteIndex L
  rw [hresc_eq, Matrix.isAddCyclic_quotient_range_mulVecLin_iff_adjugateGcd_eq_one M hM_det,
    ← latticeMultiplicity2D_range_mulVecLin M, ← hresc_eq]
  exact L.latticeMultiplicity2D_rescaleLattice2D

private lemma smithNormalForm_fin_two_entries_eq (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    ∃ (U₁ U₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (N : Matrix (Fin 2) (Fin 2) ℤ)
      (a : Fin 2 → ℤ),
      N.det ≠ 0 ∧
      L = (LinearMap.range N.mulVecLin).toAddSubgroup ∧
      L.index = N.det.natAbs ∧
      (∀ i, 0 < a i) ∧
      (∀ ⦃i j : Fin 2⦄, i ≤ j → a i ∣ a j) ∧
      (U₁ : Matrix (Fin 2) (Fin 2) ℤ) * N * (U₂ : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.diagonal a ∧
      (a 0).natAbs = L.latticeMultiplicity2D ∧
      (a 1).natAbs = L.index / L.latticeMultiplicity2D := by
  obtain ⟨N, hN_det, hL_eq, hL_idx⟩ := exists_matrix_range_mulVecLin_of_finiteIndex L
  obtain ⟨U₁, U₂, a, ha_pos, ha_dvd, hsnf⟩ :=
    Matrix.exists_smith_normal_form_of_det_ne_zero N hN_det
  have ha0 : (a 0).natAbs = L.latticeMultiplicity2D := by
    have h1 : (a 0).natAbs = (Matrix.diagonal a).adjugateGcd := by
      have hd := Matrix.adjugateGcd_diagonal_chain ha_dvd
      have h01 : (Finset.univ.erase (⟨2 - 1, by decide⟩ : Fin 2)) = {0} := by decide
      rw [h01, Finset.prod_singleton] at hd
      exact hd.symm
    have h2 : (Matrix.diagonal a).adjugateGcd = N.adjugateGcd := by
      rw [← hsnf, Matrix.adjugateGcd_mul_of_isUnit_det (Matrix.isUnit_det_gl U₁)
        (Matrix.isUnit_det_gl U₂)]
    rw [h1, h2, ← latticeMultiplicity2D_range_mulVecLin N, ← hL_eq]
  have ha1 : (a 1).natAbs = L.index / L.latticeMultiplicity2D := by
    have hdet_snf : ((U₁ : Matrix (Fin 2) (Fin 2) ℤ) * N * (U₂ : Matrix (Fin 2) (Fin 2) ℤ)).det =
        a 0 * a 1 := by
      rw [hsnf, Matrix.det_diagonal, Fin.prod_univ_two]
    have hu1 : ((U₁ : Matrix (Fin 2) (Fin 2) ℤ).det).natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.mp (Matrix.isUnit_det_gl U₁)
    have hu2 : ((U₂ : Matrix (Fin 2) (Fin 2) ℤ).det).natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.mp (Matrix.isUnit_det_gl U₂)
    have hmul : (a 0).natAbs * (a 1).natAbs = L.index := by
      rw [← Int.natAbs_mul, ← hdet_snf, Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul,
        Int.natAbs_mul, hu1, one_mul, hu2, mul_one, ← hL_idx]
    rw [← ha0, ← hmul, Nat.mul_div_right _ (Int.natAbs_pos.mpr (ha_pos 0).ne')]
  exact ⟨U₁, U₂, N, a, hN_det, hL_eq, hL_idx, ha_pos, ha_dvd, hsnf, ha0, ha1⟩

/-- **Invariant-factor decomposition of a 2D lattice quotient.** Every finite-index sublattice
`L ≤ Fin 2 → ℤ` satisfies `(Fin 2 → ℤ) ⧸ L ≃+ ZMod L.latticeMultiplicity2D ×
ZMod (L.index / L.latticeMultiplicity2D)`. -/
theorem nonempty_quotient_addEquiv_zmod_prod_zmod (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    Nonempty (((Fin 2 → ℤ) ⧸ L) ≃+
      ZMod L.latticeMultiplicity2D × ZMod (L.index / L.latticeMultiplicity2D)) := by
  obtain ⟨U₁, U₂, N, a, _, hL_eq, _, ha_pos, _, hsnf, ha0, ha1⟩ :=
    smithNormalForm_fin_two_entries_eq L
  let qEquiv := Matrix.quotientRangeMulVecEquivPiZMod N U₁ U₂ a ha_pos hsnf
  let c₀ : ZMod (a 0).natAbs ≃+ ZMod L.latticeMultiplicity2D :=
    (ZMod.ringEquivCongr ha0).toAddEquiv
  let c₁ : ZMod (a 1).natAbs ≃+ ZMod (L.index / L.latticeMultiplicity2D) :=
    (ZMod.ringEquivCongr ha1).toAddEquiv
  let piEquiv : (∀ i : Fin 2, ZMod (a i).natAbs) ≃+
      ZMod L.latticeMultiplicity2D × ZMod (L.index / L.latticeMultiplicity2D) :=
    { toFun := fun f ↦ (c₀ (f 0), c₁ (f 1))
      invFun := fun p ↦ Fin.cons (c₀.symm p.1) (Fin.cons (c₁.symm p.2) finZeroElim)
      left_inv := fun f ↦ by
        ext i
        fin_cases i <;> simp
      right_inv := fun ⟨x, y⟩ ↦ by simp
      map_add' := fun f g ↦ by ext <;> simp }
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hL_eq).trans (qEquiv.trans piEquiv)⟩

/-- A finite-index sublattice `L ≤ Fin 2 → ℤ` has cyclic quotient `(Fin 2 → ℤ) ⧸ L` if and only
if `L.latticeMultiplicity2D = 1`. -/
theorem isAddCyclic_quotient_iff_latticeMultiplicity2D_eq_one
    (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    IsAddCyclic ((Fin 2 → ℤ) ⧸ L) ↔ L.latticeMultiplicity2D = 1 := by
  obtain ⟨eIso⟩ := nonempty_quotient_addEquiv_zmod_prod_zmod L
  set e := L.latticeMultiplicity2D
  set q := L.index / e
  have he_pos : 0 < e := L.latticeMultiplicity2D_pos
  obtain ⟨m, hm⟩ := L.latticeMultiplicity2D_sq_dvd_index
  have hq_eq : q = e * m := by
    dsimp only [q]
    rw [hm, sq, mul_assoc, Nat.mul_div_right _ he_pos]
  have hedvd : e ∣ q := ⟨m, hq_eq⟩
  have hq_pos : 0 < q := by
    have hLpos : 0 < L.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
    have hm_pos : 0 < m := by
      rcases m.eq_zero_or_pos with rfl | hm_pos
      · simp at hm; omega
      · exact hm_pos
    rw [hq_eq]
    exact Nat.mul_pos he_pos hm_pos
  have : NeZero e := ⟨he_pos.ne'⟩
  have : NeZero q := ⟨hq_pos.ne'⟩
  rw [eIso.isAddCyclic]
  constructor
  · intro hcyc
    by_contra hne
    have he_gt : 1 < e := lt_of_le_of_ne he_pos (Ne.symm hne)
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : addOrderOf g = e * q := by
      rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, Nat.card_eq_fintype_card,
        Fintype.card_prod, ZMod.card, ZMod.card]
    have hqg : q • g = 0 := Prod.ext
      (by rw [Prod.smul_fst, nsmul_eq_mul, Prod.fst_zero,
        (ZMod.natCast_eq_zero_iff q e).mpr hedvd, zero_mul])
      (by rw [Prod.smul_snd, nsmul_eq_mul, Prod.snd_zero, ZMod.natCast_self, zero_mul])
    have hle : e * q ≤ q := Nat.le_of_dvd hq_pos (hord ▸ addOrderOf_dvd_of_nsmul_eq_zero hqg)
    nlinarith
  · intro he1
    let hprod : (ZMod e × ZMod q) ≃+ ZMod q :=
      { toFun := fun p ↦ p.2
        invFun := fun y ↦ (0, y)
        left_inv := fun ⟨x, y⟩ ↦ by
          have : Subsingleton (ZMod e) := by rw [he1]; infer_instance
          exact Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact hprod.isAddCyclic.mpr inferInstance

/-- If `L.index` is squarefree, then `L.latticeMultiplicity2D = 1`. -/
theorem latticeMultiplicity2D_eq_one_of_squarefree_index (L : AddSubgroup (Fin 2 → ℤ))
    (hsq : Squarefree L.index) : L.latticeMultiplicity2D = 1 := by
  have : L.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr hsq.ne_zero
  exact Nat.eq_one_of_dvd_one <| by
    simpa using hsq L.latticeMultiplicity2D
      (by simpa [sq] using L.latticeMultiplicity2D_sq_dvd_index)

/-- If `L.index` is squarefree, then the quotient `(Fin 2 → ℤ) ⧸ L` is cyclic. -/
theorem isAddCyclic_quotient_of_squarefree_index (L : AddSubgroup (Fin 2 → ℤ))
    (hsq : Squarefree L.index) : IsAddCyclic ((Fin 2 → ℤ) ⧸ L) := by
  have : L.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr hsq.ne_zero
  exact (isAddCyclic_quotient_iff_latticeMultiplicity2D_eq_one L).mpr
    (latticeMultiplicity2D_eq_one_of_squarefree_index L hsq)

end FiniteIndexStructure

section Uniqueness

/-- Every finite-index sublattice `L ≤ Fin 2 → ℤ` contains a vector `w` whose coordinate gcd
equals `L.latticeMultiplicity2D`. -/
theorem exists_mem_gcd_natAbs_eq_latticeMultiplicity2D (L : AddSubgroup (Fin 2 → ℤ))
    [L.FiniteIndex] :
    ∃ w ∈ L, Nat.gcd (w 0).natAbs (w 1).natAbs = L.latticeMultiplicity2D := by
  obtain ⟨U₁, U₂, N, a, _, hL_eq, _, _, _, hsnf, ha0, _⟩ :=
    smithNormalForm_fin_two_entries_eq L
  let w : Fin 2 → ℤ := (↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ Pi.single 0 (a 0)
  have hw_mem : w ∈ L := by
    rw [hL_eq]
    refine ⟨(U₂ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ Pi.single 0 1, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    calc N *ᵥ ((U₂ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ Pi.single 0 1)
        = (N * (U₂ : Matrix (Fin 2) (Fin 2) ℤ)) *ᵥ Pi.single 0 1 := by
          rw [Matrix.mulVec_mulVec]
      _ = ((↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            ((U₁ : Matrix (Fin 2) (Fin 2) ℤ) * N * (U₂ : Matrix (Fin 2) (Fin 2) ℤ))) *ᵥ
            Pi.single 0 1 := by
          have hU₁ : (↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * (U₁ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
            simp
          rw [← Matrix.mul_assoc (↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)
            ((U₁ : Matrix (Fin 2) (Fin 2) ℤ) * N) (U₂ : Matrix (Fin 2) (Fin 2) ℤ),
            ← Matrix.mul_assoc (↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)
            (U₁ : Matrix (Fin 2) (Fin 2) ℤ) N, hU₁, Matrix.one_mul]
      _ = (↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ (Matrix.diagonal a *ᵥ Pi.single 0 1) := by
          rw [hsnf, Matrix.mulVec_mulVec]
      _ = w := by
          dsimp only [w]
          congr 1
          ext i
          fin_cases i <;> simp [Matrix.mulVec_diagonal]
  refine ⟨w, hw_mem, Nat.dvd_antisymm ?_ ?_⟩
  · have hUw : (U₁ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w = Pi.single 0 (a 0) := by
      dsimp only [w]
      have hU₁ : (U₁ : Matrix (Fin 2) (Fin 2) ℤ) * (↑U₁⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
        simp
      rw [Matrix.mulVec_mulVec, hU₁, Matrix.one_mulVec]
    have hdvd : ∀ j : Fin 2, (Nat.gcd (w 0).natAbs (w 1).natAbs : ℤ) ∣ w j := fun j ↦ by
      fin_cases j
      · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have h0 : (Nat.gcd (w 0).natAbs (w 1).natAbs : ℤ) ∣ a 0 := by
      simpa [hUw] using Matrix.dvd_mulVec_apply hdvd (U₁ : Matrix (Fin 2) (Fin 2) ℤ) 0
    rw [← ha0]
    exact Int.natCast_dvd.mp h0
  · have hcoord := L.latticeMultiplicity2D_dvd_coord w hw_mem
    exact Nat.dvd_gcd (Int.natCast_dvd.mp hcoord.1) (Int.natCast_dvd.mp hcoord.2)

private lemma addSubgroup_int_eq_zmultiples_index (H : AddSubgroup ℤ) :
    H = AddSubgroup.zmultiples (H.index : ℤ) := by
  let g := Submodule.IsPrincipal.generator H.toIntSubmodule
  have hH : H = AddSubgroup.zmultiples g := by
    ext x
    change x ∈ H.toIntSubmodule ↔ x ∈ AddSubgroup.zmultiples g
    rw [Submodule.IsPrincipal.mem_iff_eq_smul_generator, AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by simpa using hc.symm⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, by simpa using hc.symm⟩⟩
  rw [hH, Int.index_zmultiples, Int.zmultiples_natAbs]

private lemma mem_iff_index_dvd_of_mem_coprime (L : AddSubgroup (Fin 2 → ℤ))
    {w : Fin 2 → ℤ} (hw : w ∈ L) (hcop : Nat.gcd (w 0).natAbs (w 1).natAbs = 1)
    (v : Fin 2 → ℤ) :
    v ∈ L ↔ (L.index : ℤ) ∣ w 0 * v 1 - w 1 * v 0 := by
  let φ : (Fin 2 → ℤ) →+ ℤ :=
    { toFun := fun u ↦ w 0 * u 1 - w 1 * u 0
      map_zero' := by simp
      map_add' := fun x y ↦ by dsimp only [Pi.add_apply]; ring }
  let s := (w 0).gcdA (w 1)
  let t := (w 0).gcdB (w 1)
  have hbez : w 0 * s + w 1 * t = 1 := by
    have h := Int.gcd_eq_gcd_ab (w 0) (w 1)
    rw [Int.gcd, hcop] at h
    simpa [s, t] using h.symm
  have hφ_surj : Function.Surjective φ := fun z ↦
    ⟨![-z * t, z * s], by
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      calc w 0 * (z * s) - w 1 * (-z * t)
          = z * (w 0 * s + w 1 * t) := by ring
        _ = z := by rw [hbez, mul_one]⟩
  have hker : φ.ker ≤ L := by
    intro u hu
    simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_eq_zero] at hu
    let k := s * u 0 + t * u 1
    have h0 : (k • w) 0 = u 0 := by
      calc (s * u 0 + t * u 1) * w 0
          = s * w 0 * u 0 + t * (w 0 * u 1) := by ring
        _ = s * w 0 * u 0 + t * (w 1 * u 0) := by rw [hu]
        _ = (w 0 * s + w 1 * t) * u 0 := by ring
        _ = u 0 := by rw [hbez, one_mul]
    have h1 : (k • w) 1 = u 1 := by
      calc (s * u 0 + t * u 1) * w 1
          = s * (w 1 * u 0) + t * w 1 * u 1 := by ring
        _ = s * (w 0 * u 1) + t * w 1 * u 1 := by rw [← hu]
        _ = (w 0 * s + w 1 * t) * u 1 := by ring
        _ = u 1 := by rw [hbez, one_mul]
    have hkw : k • w = u := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
    exact hkw ▸ L.zsmul_mem hw k
  have hcomap : (L.map φ).comap φ = L := by
    ext u
    simp only [AddSubgroup.mem_comap, AddSubgroup.mem_map]
    refine ⟨?_, fun hu ↦ ⟨u, hu, rfl⟩⟩
    rintro ⟨y, hy, hyu⟩
    have hsub : u - y ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hyu, sub_self]
    simpa using L.add_mem (hker hsub) hy
  have hmap_idx : (L.map φ).index = L.index := by
    rw [← (L.map φ).index_comap_of_surjective hφ_surj, hcomap]
  have hmap_eq : L.map φ = AddSubgroup.zmultiples (L.index : ℤ) := by
    rw [← hmap_idx]
    exact addSubgroup_int_eq_zmultiples_index (L.map φ)
  calc v ∈ L
      ↔ v ∈ (L.map φ).comap φ := by rw [hcomap]
    _ ↔ φ v ∈ AddSubgroup.zmultiples (L.index : ℤ) := by rw [AddSubgroup.mem_comap, hmap_eq]
    _ ↔ (L.index : ℤ) ∣ w 0 * v 1 - w 1 * v 0 := by
      rw [AddSubgroup.mem_zmultiples_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [φ, smul_eq_mul, mul_comm] using hk.symm⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, by simpa [φ, smul_eq_mul, mul_comm] using hk.symm⟩⟩

/-- **Uniqueness criterion for 2D lattices.** If two finite-index sublattices `L₁, L₂ ≤ Fin 2 → ℤ`
have equal multiplicities, equal indices, and share a vector `w ∈ L₁ ∩ L₂` satisfying
`Nat.gcd (w 0).natAbs (w 1).natAbs = L₁.latticeMultiplicity2D`, then `L₁ = L₂`. -/
theorem eq_of_latticeMultiplicity2D_eq_of_index_eq (L₁ L₂ : AddSubgroup (Fin 2 → ℤ))
    [L₁.FiniteIndex] [L₂.FiniteIndex] (he : L₁.latticeMultiplicity2D = L₂.latticeMultiplicity2D)
    (hidx : L₁.index = L₂.index) {w : Fin 2 → ℤ} (hw₁ : w ∈ L₁) (hw₂ : w ∈ L₂)
    (hw : Nat.gcd (w 0).natAbs (w 1).natAbs = L₁.latticeMultiplicity2D) : L₁ = L₂ := by
  set e := L₁.latticeMultiplicity2D
  have he_pos : 0 < e := L₁.latticeMultiplicity2D_pos
  obtain ⟨w', hw'_eq⟩ := exists_smul_eq_of_mem_latticeMultiplicity2D hw₁
  have hw'₁ : w' ∈ L₁.rescaleLattice2D := by rwa [mem_rescaleLattice2D_iff, hw'_eq]
  have hw'₂ : w' ∈ L₂.rescaleLattice2D := by rwa [mem_rescaleLattice2D_iff, ← he, hw'_eq]
  have hw'_gcd : Nat.gcd (w' 0).natAbs (w' 1).natAbs = 1 := by
    apply mul_left_cancel₀ he_pos.ne'
    calc e * Nat.gcd (w' 0).natAbs (w' 1).natAbs
        = Nat.gcd (e * (w' 0).natAbs) (e * (w' 1).natAbs) := (Nat.gcd_mul_left _ _ _).symm
      _ = Nat.gcd (w 0).natAbs (w 1).natAbs := by
          have h0 : ((e : ℤ) * w' 0).natAbs = (w 0).natAbs :=
            congrArg Int.natAbs (congrFun hw'_eq 0)
          have h1 : ((e : ℤ) * w' 1).natAbs = (w 1).natAbs :=
            congrArg Int.natAbs (congrFun hw'_eq 1)
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at h0 h1
          rw [h0, h1]
      _ = e * 1 := by rw [hw, mul_one]
  have hresc_idx : L₁.rescaleLattice2D.index = L₂.rescaleLattice2D.index := by
    apply mul_right_cancel₀ (pow_ne_zero 2 he_pos.ne')
    calc L₁.rescaleLattice2D.index * e ^ 2
        = L₁.index := index_rescaleLattice2D_mul_sq L₁
      _ = L₂.index := hidx
      _ = L₂.rescaleLattice2D.index * e ^ 2 := by
          rw [he]; exact (index_rescaleLattice2D_mul_sq L₂).symm
  have hresc_eq : L₁.rescaleLattice2D = L₂.rescaleLattice2D := by
    ext v
    rw [mem_iff_index_dvd_of_mem_coprime L₁.rescaleLattice2D hw'₁ hw'_gcd v,
      mem_iff_index_dvd_of_mem_coprime L₂.rescaleLattice2D hw'₂ hw'_gcd v, hresc_idx]
  exact eq_of_rescaleLattice2D_eq L₁ L₂ he hresc_eq

end Uniqueness

end AddSubgroup

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

namespace Matrix

/-- For `d = 0`, the quotient `(Fin 0 → ℤ) ⧸ LinearMap.range ![]` is trivial and hence cyclic. -/
theorem isAddCyclic_quotient_range_mulVecLin_fin_zero :
    IsAddCyclic ((Fin 0 → ℤ) ⧸
      (LinearMap.range (Matrix.mulVecLin (![] : Matrix (Fin 0) (Fin 0) ℤ))).toAddSubgroup) := by
  have : Subsingleton ((Fin 0 → ℤ) ⧸
      (LinearMap.range (Matrix.mulVecLin (![] : Matrix (Fin 0) (Fin 0) ℤ))).toAddSubgroup) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦
      congrArg QuotientAddGroup.mk (Subsingleton.elim x y)⟩
  infer_instance

/-- Boundary sharpness at `d = 0`: the quotient cyclicity vs. `adjugateGcd = 1` equivalence fails
for the `0 × 0` matrix because `adjugateGcd ![] = 0 ≠ 1` while the quotient is cyclic. -/
theorem not_isAddCyclic_quotient_iff_adjugateGcd_eq_one_fin_zero :
    ¬ (IsAddCyclic ((Fin 0 → ℤ) ⧸
          (LinearMap.range (Matrix.mulVecLin (![] : Matrix (Fin 0) (Fin 0) ℤ))).toAddSubgroup) ↔
      Matrix.adjugateGcd (![] : Matrix (Fin 0) (Fin 0) ℤ) = 1) := by
  intro h
  have heq : Matrix.adjugateGcd (![] : Matrix (Fin 0) (Fin 0) ℤ) = 1 :=
    h.mp isAddCyclic_quotient_range_mulVecLin_fin_zero
  have hzero : Matrix.adjugateGcd (![] : Matrix (Fin 0) (Fin 0) ℤ) = 0 :=
    Matrix.adjugateGcd_of_isEmpty _
  omega

/-- Concrete `2 × 2` cyclic quotient witness: `!![2, 0; 0, 1]` has `adjugateGcd = 1` and cyclic
quotient. -/
theorem isAddCyclic_quotient_range_mulVecLin_fin_two_witness :
    IsAddCyclic ((Fin 2 → ℤ) ⧸
      (LinearMap.range (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin).toAddSubgroup) := by
  have hdet : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    decide
  rw [isAddCyclic_quotient_range_mulVecLin_fin_two_iff hdet]
  decide

/-- Concrete `2 × 2` non-cyclic quotient witness: `!![2, 0; 0, 2]` has `adjugateGcd = 2` and
non-cyclic quotient. -/
theorem not_isAddCyclic_quotient_range_mulVecLin_fin_two_witness :
    ¬ IsAddCyclic ((Fin 2 → ℤ) ⧸
      (LinearMap.range (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin).toAddSubgroup) := by
  have hdet : (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    decide
  rw [isAddCyclic_quotient_range_mulVecLin_fin_two_iff hdet]
  decide

end Matrix

namespace AddSubgroup

/-- Sharpness witness for `AddSubgroup.eq_of_latticeMultiplicity2D_eq_of_index_eq`: the distinct
lattices `2ℤ × ℤ` and `ℤ × 2ℤ` both have index `2` and multiplicity `1` and share `![2, 2]`,
whose coordinate gcd is `2 ≠ 1`. -/
theorem exists_ne_of_latticeMultiplicity2D_eq_of_index_eq_of_mem :
    ∃ (L₁ L₂ : AddSubgroup (Fin 2 → ℤ)) (_ : L₁.FiniteIndex) (_ : L₂.FiniteIndex)
      (w : Fin 2 → ℤ),
      L₁.latticeMultiplicity2D = L₂.latticeMultiplicity2D ∧
      L₁.index = L₂.index ∧
      w ∈ L₁ ∧ w ∈ L₂ ∧
      Nat.gcd (w 0).natAbs (w 1).natAbs ≠ L₁.latticeMultiplicity2D ∧
      L₁ ≠ L₂ := by
  let L₁ := (LinearMap.range (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin).toAddSubgroup
  let L₂ := (LinearMap.range (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin).toAddSubgroup
  have hdet₁ : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; decide
  have hdet₂ : (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; decide
  have hidx₁ : L₁.index = 2 := by
    rw [index_range_mulVecLin_eq_natAbs_det hdet₁, Matrix.det_fin_two_of]; decide
  have hidx₂ : L₂.index = 2 := by
    rw [index_range_mulVecLin_eq_natAbs_det hdet₂, Matrix.det_fin_two_of]; decide
  have hfin₁ : L₁.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr (by omega)
  have hfin₂ : L₂.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr (by omega)
  have hm₁ : L₁.latticeMultiplicity2D = 1 := by
    rw [latticeMultiplicity2D_range_mulVecLin_fin_two]; decide
  have hm₂ : L₂.latticeMultiplicity2D = 1 := by
    rw [latticeMultiplicity2D_range_mulVecLin_fin_two]; decide
  refine ⟨L₁, L₂, hfin₁, hfin₂, ![2, 2], hm₁.trans hm₂.symm, hidx₁.trans hidx₂.symm, ?_, ?_, ?_, ?_⟩
  · refine ⟨![1, 2], funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct]⟩
  · refine ⟨![2, 1], funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct]⟩
  · rw [hm₁]; decide
  · intro heq
    have hin : ![1, 0] ∈ L₂ :=
      ⟨![1, 0], funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct]⟩
    have hmem : ![1, 0] ∈ L₁ := heq ▸ hin
    rcases hmem with ⟨x, hx⟩
    have hx0 := congrFun hx 0
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'] at hx0
    omega

/-- Non-vacuity witness with nontrivial multiplicity `2` and index `8`: `2ℤ × 4ℤ` has
multiplicity `2`, non-cyclic quotient, and cyclic rescaled lattice `ℤ × 2ℤ`. -/
theorem exists_not_isAddCyclic_quotient_multiplicity_two :
    ∃ (L : AddSubgroup (Fin 2 → ℤ)) (_ : L.FiniteIndex),
      L.latticeMultiplicity2D = 2 ∧ L.index = 8 ∧
      ¬ IsAddCyclic ((Fin 2 → ℤ) ⧸ L) ∧
      IsAddCyclic ((Fin 2 → ℤ) ⧸ L.rescaleLattice2D) := by
  let L := (LinearMap.range (!![2, 0; 0, 4] : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin).toAddSubgroup
  have hdet : (!![2, 0; 0, 4] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; decide
  have hidx : L.index = 8 := by
    rw [index_range_mulVecLin_eq_natAbs_det hdet, Matrix.det_fin_two_of]; decide
  have hfin : L.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr (by omega)
  have hm : L.latticeMultiplicity2D = 2 := by
    rw [latticeMultiplicity2D_range_mulVecLin_fin_two]; decide
  refine ⟨L, hfin, hm, hidx, ?_, L.isAddCyclic_quotient_rescaleLattice2D⟩
  rw [L.isAddCyclic_quotient_iff_latticeMultiplicity2D_eq_one, hm]
  decide

end AddSubgroup

end Witnesses

end
