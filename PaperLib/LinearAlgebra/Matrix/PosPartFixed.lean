module

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Substochastic Resolvents and Positive-Part Linear Fixed-Point Equations

Resolvent bounds for row-substochastic matrices without eigenvalue `1` and unique solvability,
comparison, monotonicity, and global convexity of the positive-part affine fixed-point equation
`v = (y + B *ᵥ v)⁺` for entrywise nonnegative matrices `B` with `perronRoot B < 1`.

## Main declarations

- **Substochastic Perron–Frobenius and resolvent bounds**:
  `Matrix.IsRowSubstochastic.perronRoot_le_one`,
  `Matrix.IsRowSubstochastic.perronRoot_lt_one_of_ne_one`,
  `Matrix.IsRowSubstochastic.isUnit_one_sub_of_ne_one`,
  `Matrix.IsRowSubstochastic.inv_one_sub_nonneg_of_ne_one`,
  `Matrix.IsRowSubstochastic.perronRoot_lt_one_of_le`,
  `Matrix.isRowSubstochastic_of_rowSum_lt_one`,
  `Matrix.perronRoot_lt_one_of_rowSum_lt_one`,
  `Matrix.no_eig_one_of_rowSum_lt_one`.
- **Positive-part linear fixed-point solver**:
  `Matrix.posPartLinearComparison`,
  `Matrix.existsUnique_eq_posPart_add_mulVec`,
  `Matrix.posPartFixedSol`,
  `Matrix.posPartFixedSol_spec`,
  `Matrix.posPartFixedSol_eq`,
  `Matrix.posPartFixedSol_nonneg`,
  `Matrix.posPartFixedSol_le_of_le`,
  `Matrix.le_posPartFixedSol_of_le`,
  `Matrix.monotone_posPartFixedSol`,
  `Matrix.convexOn_posPartFixedSol`.

## References

* Yuri Kabanov, Arthur Sidorenko, *An Axiomatic Viewpoint on the Rogers--Veraart and
  Suzuki--Elsinger Models of Systemic Risk*, arXiv:2212.13188 (2022) (source licensed under CC0
  1.0).
-/

public section

open scoped Matrix

namespace Matrix

section SubstochasticResolvent

variable {ι : Type*} [Fintype ι]

/-- Every row-substochastic matrix has Perron root at most `1`. -/
theorem IsRowSubstochastic.perronRoot_le_one {A : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) : perronRoot A ≤ 1 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => rw [perronRoot_eq_zero_of_isEmpty]; exact zero_le_one
  | inr _ =>
    obtain ⟨r, hr0, hspec, v, hv0, hvne, hAv⟩ :=
      exists_mulVec_eq_smul_of_nonneg (A := A) hA.nonneg
    have hr_eq : perronRoot A = r := by
      rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    have hA1 : A *ᵥ (1 : ι → ℝ) ≤ (1 : ℝ) • (1 : ι → ℝ) := fun i ↦ by
      simpa [mulVec, dotProduct] using hA.rowSum_le_one i
    have hr_le : r ≤ 1 :=
      le_of_smul_le_mulVec hA.nonneg (fun _ ↦ zero_lt_one) hA1 hv0 hvne hAv.ge
    linarith

/-- If `A` is row-substochastic and `1` is not an eigenvalue of `A`, then `perronRoot A < 1`. -/
theorem IsRowSubstochastic.perronRoot_lt_one_of_ne_one {A : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, A *ᵥ v = v → v = 0) :
    perronRoot A < 1 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => rw [perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  | inr _ =>
    refine lt_of_le_of_ne hA.perronRoot_le_one fun heq ↦ ?_
    obtain ⟨r, hr0, hspec, v, _, hvne, hAv⟩ :=
      exists_mulVec_eq_smul_of_nonneg (A := A) hA.nonneg
    have hr_eq : perronRoot A = r := by
      rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    have hr1 : r = 1 := hr_eq.symm.trans heq
    rw [hr1, one_smul] at hAv
    exact hvne (hEig v hAv)

/-- If `A` is row-substochastic and `1` is not an eigenvalue of `A`, then `1 - A` is a unit. -/
theorem IsRowSubstochastic.isUnit_one_sub_of_ne_one [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, A *ᵥ v = v → v = 0) :
    IsUnit ((1 : Matrix ι ι ℝ) - A) :=
  isUnit_one_sub_of_perronRoot_lt_one (hA.perronRoot_lt_one_of_ne_one hEig)

/-- If `A` is row-substochastic and `1` is not an eigenvalue of `A`, then `(1 - A)⁻¹` is
entrywise nonnegative. -/
theorem IsRowSubstochastic.inv_one_sub_nonneg_of_ne_one [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, A *ᵥ v = v → v = 0) :
    ((1 : Matrix ι ι ℝ) - A)⁻¹.IsEntrywiseNonneg :=
  inv_one_sub_nonneg_of_perronRoot_lt_one hA.nonneg (hA.perronRoot_lt_one_of_ne_one hEig)

/-- Any entrywise nonnegative matrix `B ≤ A` dominated by a row-substochastic matrix `A` without
eigenvalue `1` satisfies `perronRoot B < 1`. -/
theorem IsRowSubstochastic.perronRoot_lt_one_of_le {A B : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, A *ᵥ v = v → v = 0)
    (hB0 : B.IsEntrywiseNonneg) (hBA : ∀ i j, B i j ≤ A i j) :
    perronRoot B < 1 :=
  (perronRoot_le_of_entrywise_le hB0 hBA).trans_lt (hA.perronRoot_lt_one_of_ne_one hEig)

/-- An entrywise nonnegative matrix whose row sums are strictly less than `1` is
row-substochastic. -/
theorem isRowSubstochastic_of_rowSum_lt_one {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hsum : ∀ i, ∑ j, A i j < 1) :
    A.IsRowSubstochastic :=
  isRowSubstochastic_iff.mpr ⟨hA, fun i ↦ (hsum i).le⟩

/-- An entrywise nonnegative matrix whose row sums are strictly less than `1` has Perron root
strictly less than `1`. -/
theorem perronRoot_lt_one_of_rowSum_lt_one {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hsum : ∀ i, ∑ j, A i j < 1) :
    perronRoot A < 1 := by
  refine perronRoot_lt_of_exists_pos_mulVec_lt hA zero_lt_one (fun _ ↦ zero_lt_one) fun i ↦ ?_
  simpa [mulVec, dotProduct] using hsum i

/-- An entrywise nonnegative matrix whose row sums are strictly less than `1` does not have
eigenvalue `1`. -/
theorem no_eig_one_of_rowSum_lt_one {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hsum : ∀ i, ∑ j, A i j < 1) :
    ∀ v : ι → ℝ, A *ᵥ v = v → v = 0 := by
  classical
  intro v hv
  have hu : IsUnit ((1 : Matrix ι ι ℝ) - A) :=
    isUnit_one_sub_of_perronRoot_lt_one (perronRoot_lt_one_of_rowSum_lt_one hA hsum)
  have hsub : ((1 : Matrix ι ι ℝ) - A) *ᵥ v = 0 := by
    rw [sub_mulVec, one_mulVec, hv, sub_self]
  have hmul : ((1 : Matrix ι ι ℝ) - A)⁻¹ * ((1 : Matrix ι ι ℝ) - A) = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu)
  calc v = (((1 : Matrix ι ι ℝ) - A)⁻¹ * ((1 : Matrix ι ι ℝ) - A)) *ᵥ v := by
        rw [hmul, one_mulVec]
    _ = ((1 : Matrix ι ι ℝ) - A)⁻¹ *ᵥ (((1 : Matrix ι ι ℝ) - A) *ᵥ v) := by
        rw [mulVec_mulVec]
    _ = 0 := by rw [hsub, mulVec_zero]

end SubstochasticResolvent

section PosPartFixedPt

variable {ι : Type*} [Fintype ι]

/-- **Comparison principle for `v ↦ (y + B *ᵥ v)⁺`**: if `0 ≤ B` with `perronRoot B < 1`,
`v₁ ≤ (y₁ + B *ᵥ v₁)⁺`, `(y₂ + B *ᵥ v₂)⁺ ≤ v₂`, and `y₁ ≤ y₂`, then `v₁ ≤ v₂`. -/
theorem posPartLinearComparison {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hρ : perronRoot B < 1) {y₁ y₂ v₁ v₂ : ι → ℝ} (hy : y₁ ≤ y₂)
    (hv₁ : ∀ i, v₁ i ≤ max (y₁ i + (B *ᵥ v₁) i) 0)
    (hv₂ : ∀ i, max (y₂ i + (B *ᵥ v₂) i) 0 ≤ v₂ i) :
    v₁ ≤ v₂ := by
  classical
  let u : ι → ℝ := fun i ↦ max (v₁ i - v₂ i) 0
  have hu0 : ∀ i, 0 ≤ u i := fun i ↦ le_max_right _ _
  have hu_le : u ≤ B *ᵥ u := fun i ↦ by
    by_cases h12 : v₁ i ≤ v₂ i
    · dsimp only [u]
      rw [max_eq_right (sub_nonpos.mpr h12)]
      exact mulVec_nonneg hB hu0 i
    · have h21 : v₂ i < v₁ i := lt_of_not_ge h12
      have hv2_nonneg : 0 ≤ v₂ i := (le_max_right _ 0).trans (hv₂ i)
      have hv1_pos : 0 < v₁ i := lt_of_le_of_lt hv2_nonneg h21
      have hmax1 : max (y₁ i + (B *ᵥ v₁) i) 0 = y₁ i + (B *ᵥ v₁) i := by
        rcases le_total (y₁ i + (B *ᵥ v₁) i) 0 with hle | hge
        · exfalso
          have hvi := hv₁ i
          rw [max_eq_right hle] at hvi
          exact hv1_pos.not_ge hvi
        · exact max_eq_left hge
      have h1_ineq : v₁ i ≤ y₁ i + (B *ᵥ v₁) i := by simpa [hmax1] using hv₁ i
      have h2_ineq : y₂ i + (B *ᵥ v₂) i ≤ v₂ i := (le_max_left _ 0).trans (hv₂ i)
      have hy_diff : y₁ i - y₂ i ≤ 0 := sub_nonpos.mpr (hy i)
      have hB_diff : (B *ᵥ v₁) i - (B *ᵥ v₂) i ≤ (B *ᵥ u) i := by
        rw [← Pi.sub_apply, ← mulVec_sub]
        exact mulVec_mono hB (fun j ↦ le_max_left (v₁ j - v₂ j) 0) i
      dsimp only [u]
      rw [max_eq_left (sub_pos.mpr h21).le]
      linarith
  have hsub : ((1 : Matrix ι ι ℝ) - B) *ᵥ u ≤ 0 := fun i ↦ by
    change (((1 : Matrix ι ι ℝ) - B) *ᵥ u) i ≤ 0
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_nonpos]
    exact hu_le i
  have hUnit : IsUnit ((1 : Matrix ι ι ℝ) - B) := isUnit_one_sub_of_perronRoot_lt_one hρ
  have hInv : ((1 : Matrix ι ι ℝ) - B)⁻¹.IsEntrywiseNonneg :=
    inv_one_sub_nonneg_of_perronRoot_lt_one hB hρ
  have hmul : ((1 : Matrix ι ι ℝ) - B)⁻¹ * ((1 : Matrix ι ι ℝ) - B) = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hUnit)
  intro i
  have hprod : (((1 : Matrix ι ι ℝ) - B)⁻¹ *ᵥ (((1 : Matrix ι ι ℝ) - B) *ᵥ u)) i ≤ 0 := by
    calc (((1 : Matrix ι ι ℝ) - B)⁻¹ *ᵥ (((1 : Matrix ι ι ℝ) - B) *ᵥ u)) i
        ≤ (((1 : Matrix ι ι ℝ) - B)⁻¹ *ᵥ (0 : ι → ℝ)) i :=
          mulVec_mono hInv hsub i
      _ = 0 := by simp
  rw [mulVec_mulVec, hmul, one_mulVec] at hprod
  exact sub_nonpos.mp ((le_max_left (v₁ i - v₂ i) 0).trans hprod)

private lemma exists_eq_posPart_add_mulVec {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hρ : perronRoot B < 1) (y : ι → ℝ) :
    ∃ v : ι → ℝ, ∀ i, v i = max (y i + (B *ᵥ v) i) 0 := by
  classical
  have hUnit : IsUnit ((1 : Matrix ι ι ℝ) - B) := isUnit_one_sub_of_perronRoot_lt_one hρ
  have hInv : ((1 : Matrix ι ι ℝ) - B)⁻¹.IsEntrywiseNonneg :=
    inv_one_sub_nonneg_of_perronRoot_lt_one hB hρ
  let yPos : ι → ℝ := fun i ↦ max (y i) 0
  have hyPos0 : 0 ≤ yPos := fun i ↦ le_max_right _ 0
  let K : ι → ℝ := ((1 : Matrix ι ι ℝ) - B)⁻¹ *ᵥ yPos
  have hK0 : 0 ≤ K := mulVec_nonneg hInv hyPos0
  have hKe : K = yPos + B *ᵥ K := by
    have hmul : ((1 : Matrix ι ι ℝ) - B) * ((1 : Matrix ι ι ℝ) - B)⁻¹ = 1 :=
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hUnit)
    have h1 : ((1 : Matrix ι ι ℝ) - B) *ᵥ K = yPos := by
      rw [show K = ((1 : Matrix ι ι ℝ) - B)⁻¹ *ᵥ yPos from rfl, mulVec_mulVec, hmul,
        one_mulVec]
    ext i
    have hi := congrFun h1 i
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply] at hi
    simp only [Pi.add_apply]
    linarith
  have hFactK : Fact ((0 : ι → ℝ) ≤ K) := ⟨hK0⟩
  let step : Set.Icc (0 : ι → ℝ) K →o Set.Icc (0 : ι → ℝ) K :=
    { toFun := fun v ↦
        ⟨fun i ↦ max (y i + (B *ᵥ v.val) i) 0,
          fun i ↦ le_max_right _ 0,
          fun i ↦ max_le (by
            have hBv : (B *ᵥ v.val) i ≤ (B *ᵥ K) i := mulVec_mono hB v.property.2 i
            have hKi := congrFun hKe i
            simp only [Pi.add_apply] at hKi
            linarith [le_max_left (y i) 0]) (hK0 i)⟩
      monotone' := fun v₁ v₂ hv i ↦
        max_le_max_right 0 (add_le_add le_rfl (mulVec_mono hB hv i)) }
  refine ⟨(OrderHom.lfp step).val, fun i ↦ ?_⟩
  exact (congrFun (congrArg Subtype.val step.map_lfp) i).symm

/-- Existence and uniqueness of the fixed point `v = (y + B *ᵥ v)⁺` when `0 ≤ B` and
`perronRoot B < 1`. -/
theorem existsUnique_eq_posPart_add_mulVec {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hρ : perronRoot B < 1) (y : ι → ℝ) :
    ∃! v : ι → ℝ, ∀ i, v i = max (y i + (B *ᵥ v) i) 0 := by
  obtain ⟨v, hv⟩ := exists_eq_posPart_add_mulVec hB hρ y
  refine ⟨v, hv, fun w hw ↦ le_antisymm ?_ ?_⟩
  · exact posPartLinearComparison hB hρ le_rfl (fun i ↦ (hw i).le) (fun i ↦ (hv i).ge)
  · exact posPartLinearComparison hB hρ le_rfl (fun i ↦ (hv i).le) (fun i ↦ (hw i).ge)

/-- Canonical solution `v(y)` of `v = (y + B *ᵥ v)⁺` when `0 ≤ B` and `perronRoot B < 1`
(totalized via `Classical.epsilon` outside that domain). -/
@[expose] noncomputable def posPartFixedSol (B : Matrix ι ι ℝ) (y : ι → ℝ) : ι → ℝ :=
  Classical.epsilon fun v ↦ ∀ i, v i = max (y i + (B *ᵥ v) i) 0

/-- Definitional formula for `Matrix.posPartFixedSol`. -/
theorem posPartFixedSol_def (B : Matrix ι ι ℝ) (y : ι → ℝ) :
    posPartFixedSol B y = Classical.epsilon fun v ↦ ∀ i, v i = max (y i + (B *ᵥ v) i) 0 := rfl

/-- Fixed-point specification of `Matrix.posPartFixedSol` when `0 ≤ B` and `perronRoot B < 1`. -/
theorem posPartFixedSol_spec {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hρ : perronRoot B < 1) (y : ι → ℝ) (i : ι) :
    posPartFixedSol B y i = max (y i + (B *ᵥ posPartFixedSol B y) i) 0 :=
  Classical.epsilon_spec (existsUnique_eq_posPart_add_mulVec hB hρ y).exists i

/-- Uniqueness characterization of `Matrix.posPartFixedSol`. -/
theorem posPartFixedSol_eq {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hρ : perronRoot B < 1) {y v : ι → ℝ}
    (hv : ∀ i, v i = max (y i + (B *ᵥ v) i) 0) :
    v = posPartFixedSol B y :=
  (existsUnique_eq_posPart_add_mulVec hB hρ y).unique hv (posPartFixedSol_spec hB hρ y)

/-- `posPartFixedSol B y` is entrywise nonnegative when `0 ≤ B` and `perronRoot B < 1`. -/
theorem posPartFixedSol_nonneg {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hρ : perronRoot B < 1) (y : ι → ℝ) :
    0 ≤ posPartFixedSol B y := fun i ↦ by
  rw [posPartFixedSol_spec hB hρ y i]
  exact le_max_right _ 0

/-- Any super-solution `w ≥ (y + B *ᵥ w)⁺` bounds `posPartFixedSol B y` from above. -/
theorem posPartFixedSol_le_of_le {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hρ : perronRoot B < 1) {y w : ι → ℝ}
    (hw : ∀ i, max (y i + (B *ᵥ w) i) 0 ≤ w i) :
    posPartFixedSol B y ≤ w :=
  posPartLinearComparison hB hρ le_rfl (fun i ↦ (posPartFixedSol_spec hB hρ y i).le) hw

/-- Any sub-solution `w ≤ (y + B *ᵥ w)⁺` bounds `posPartFixedSol B y` from below. -/
theorem le_posPartFixedSol_of_le {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hρ : perronRoot B < 1) {y w : ι → ℝ}
    (hw : ∀ i, w i ≤ max (y i + (B *ᵥ w) i) 0) :
    w ≤ posPartFixedSol B y :=
  posPartLinearComparison hB hρ le_rfl hw (fun i ↦ (posPartFixedSol_spec hB hρ y i).ge)

/-- Monotonicity of `y ↦ posPartFixedSol B y` when `0 ≤ B` and `perronRoot B < 1`. -/
theorem monotone_posPartFixedSol {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hρ : perronRoot B < 1) :
    Monotone (posPartFixedSol B) := fun _ _ hy ↦
  posPartLinearComparison hB hρ hy
    (fun i ↦ (posPartFixedSol_spec hB hρ _ i).le)
    (fun i ↦ (posPartFixedSol_spec hB hρ _ i).ge)

/-- Convexity of `y ↦ posPartFixedSol B y` on `ℝ^ι` when `0 ≤ B` and `perronRoot B < 1`. -/
theorem convexOn_posPartFixedSol {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hρ : perronRoot B < 1) :
    ConvexOn ℝ Set.univ (posPartFixedSol B) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  refine posPartFixedSol_le_of_le hB hρ fun i ↦ ?_
  have h1 := posPartFixedSol_spec hB hρ y₁ i
  have h2 := posPartFixedSol_spec hB hρ y₂ i
  have hmul : (B *ᵥ (a • posPartFixedSol B y₁ + b • posPartFixedSol B y₂)) i =
      a * (B *ᵥ posPartFixedSol B y₁) i + b * (B *ᵥ posPartFixedSol B y₂) i := by
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : (a • y₁ + b • y₂) i +
      (B *ᵥ (a • posPartFixedSol B y₁ + b • posPartFixedSol B y₂)) i =
      a * (y₁ i + (B *ᵥ posPartFixedSol B y₁) i) +
        b * (y₂ i + (B *ᵥ posPartFixedSol B y₂) i) := by
    rw [hmul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  refine max_le ?_ ?_
  · have h_le1 : a * (y₁ i + (B *ᵥ posPartFixedSol B y₁) i) ≤ a * posPartFixedSol B y₁ i :=
      mul_le_mul_of_nonneg_left (h1 ▸ le_max_left _ 0) ha
    have h_le2 : b * (y₂ i + (B *ᵥ posPartFixedSol B y₂) i) ≤ b * posPartFixedSol B y₂ i :=
      mul_le_mul_of_nonneg_left (h2 ▸ le_max_left _ 0) hb
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using add_le_add h_le1 h_le2
  · have h_nonneg1 : 0 ≤ a * posPartFixedSol B y₁ i :=
      mul_nonneg ha (posPartFixedSol_nonneg hB hρ y₁ i)
    have h_nonneg2 : 0 ≤ b * posPartFixedSol B y₂ i :=
      mul_nonneg hb (posPartFixedSol_nonneg hB hρ y₂ i)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using add_nonneg h_nonneg1 h_nonneg2

end PosPartFixedPt

end Matrix
