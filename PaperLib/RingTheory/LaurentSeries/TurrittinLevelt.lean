module

public import PaperLib.RingTheory.LaurentSeries.FuchsianSystem
public import PaperLib.FieldTheory.DifferentialGalois.System
public import PaperLib.RingTheory.LaurentSeries.NilssonExponential
public import TauCeti.RingTheory.LaurentSeries.Ramified

import PaperLib.FieldTheory.DifferentialGalois.CyclicVector
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RingTheory.Derivation.Wronskian.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Formal Hukuhara–Turrittin–Levelt Theorem

Formal classification and existence of homogeneous fundamental solution matrices in
`HahnSeries.NilssonExpRing` for arbitrary first-order linear Euler differential systems
`θ Y = B Y` over `LaurentSeries ℂ` (`θ = t d/dt`), together with the corresponding basis
theorem for monic scalar Euler differential operators.
-/

open scoped Matrix Polynomial

public section

namespace PaperLib.LaurentSeries

open _root_.LaurentSeries

/-! ### 1. Homogeneous fundamental matrices and closure properties -/

/-- A pair `(Q, V)` consisting of irregular exponential factors `Q : Fin N → HahnSeries.IrregPoly`
and a nonsingular Nilsson-ring matrix `V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing` is a
homogeneous fundamental matrix for the Euler system `θ Y = B Y` if `det V ≠ 0` and each column
`i ↦ V i j · exp(Q j)` solves `θ Y = B Y` in `HahnSeries.NilssonExpRing`. -/
def IsHomogFundamentalEuler {N : ℕ} (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (Q : Fin N → HahnSeries.IrregPoly)
    (V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing) : Prop :=
  Matrix.det V ≠ 0 ∧
    ∀ j : Fin N, HahnSeries.eulerDerivExp.IsVecSolution (B.map HahnSeries.laurentToExp)
      (fun i ↦ AddMonoidAlgebra.single (Q j) (V i j))

/-- Definitional unfolding of `IsHomogFundamentalEuler`. -/
theorem isHomogFundamentalEuler_def {N : ℕ} (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (Q : Fin N → HahnSeries.IrregPoly)
    (V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing) :
    IsHomogFundamentalEuler B Q V ↔
      Matrix.det V ≠ 0 ∧
        ∀ j : Fin N, HahnSeries.eulerDerivExp.IsVecSolution (B.map HahnSeries.laurentToExp)
          (fun i ↦ AddMonoidAlgebra.single (Q j) (V i j)) := Iff.rfl

/-- Characterization of `IsHomogFundamentalEuler` by determinant nonvanishing and column solutions.
-/
theorem isHomogFundamentalEuler_iff {N : ℕ}
    (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (Q : Fin N → HahnSeries.IrregPoly)
    (V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing) :
    IsHomogFundamentalEuler B Q V ↔
      Matrix.det V ≠ 0 ∧
        ∀ j : Fin N, HahnSeries.eulerDerivExp.IsVecSolution (B.map HahnSeries.laurentToExp)
          (fun i ↦ AddMonoidAlgebra.single (Q j) (V i j)) := Iff.rfl

private lemma addMonoidAlgebra_single_sum {ι : Type*} (s : Finset ι)
    (q : HahnSeries.IrregPoly) (f : ι → HahnSeries.NilssonRing) :
    (∑ k ∈ s, AddMonoidAlgebra.single q (f k)) =
      AddMonoidAlgebra.single q (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, AddMonoidAlgebra.single_add]

private lemma laurentToExp_mul_single (f : LaurentSeries ℂ) (q : HahnSeries.IrregPoly)
    (p : HahnSeries.NilssonRing) :
    HahnSeries.laurentToExp f * AddMonoidAlgebra.single q p =
      AddMonoidAlgebra.single q (HahnSeries.laurentToNilsson f * p) := by
  rw [HahnSeries.laurentToExp_apply, AddMonoidAlgebra.single_mul_single, zero_add]

/-- Coordinate characterization of `IsHomogFundamentalEuler` in terms of the shifted Euler
operators `HahnSeries.shiftedEulerOp (Q j)` on `HahnSeries.NilssonRing`. -/
theorem isHomogFundamentalEuler_iff_shiftedEulerOp {N : ℕ}
    (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (Q : Fin N → HahnSeries.IrregPoly)
    (V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing) :
    IsHomogFundamentalEuler B Q V ↔
      Matrix.det V ≠ 0 ∧
        ∀ i j : Fin N, HahnSeries.shiftedEulerOp (Q j) (V i j) =
          ∑ k : Fin N, HahnSeries.laurentToNilsson (B i k) * V k j := by
  rw [isHomogFundamentalEuler_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h i j
    have hj := congrFun (Derivation.isVecSolution_iff.mp (h j)) i
    simp only [Derivation.mapVec_apply, HahnSeries.eulerDerivExp_single, Matrix.mulVec,
      dotProduct, Matrix.map_apply, laurentToExp_mul_single, addMonoidAlgebra_single_sum] at hj
    exact AddMonoidAlgebra.single_right_injective hj
  · intro h j
    rw [Derivation.isVecSolution_iff]
    funext i
    simp only [Derivation.mapVec_apply, HahnSeries.eulerDerivExp_single, Matrix.mulVec,
      dotProduct, Matrix.map_apply, laurentToExp_mul_single, addMonoidAlgebra_single_sum]
    rw [h i j]

private lemma isVecSolution_map_mulVec_euler {N : ℕ}
    {P B C : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hP : IsUnit P) (hEq : P.map eulerDerivLaurent + P * B = C * P)
    (Y : Fin N → HahnSeries.NilssonExpRing) :
    HahnSeries.eulerDerivExp.IsVecSolution (B.map HahnSeries.laurentToExp) Y ↔
      HahnSeries.eulerDerivExp.IsVecSolution (C.map HahnSeries.laurentToExp)
        (P.map HahnSeries.laurentToExp *ᵥ Y) := by
  have hPmap : (P.map HahnSeries.laurentToExp).map HahnSeries.eulerDerivExp =
      (P.map eulerDerivLaurent).map HahnSeries.laurentToExp :=
    Matrix.ext fun i j ↦ laurentToExp_eulerDerivLaurent (P i j)
  have hmap_eq : (P.map eulerDerivLaurent).map HahnSeries.laurentToExp +
      P.map HahnSeries.laurentToExp * B.map HahnSeries.laurentToExp =
      C.map HahnSeries.laurentToExp * P.map HahnSeries.laurentToExp := by
    have h := congrArg (RingHom.mapMatrix HahnSeries.laurentToExp.toRingHom) hEq
    simpa [RingHom.mapMatrix_apply, map_add, map_mul] using h
  rw [Derivation.isVecSolution_iff, Derivation.isVecSolution_iff,
    Derivation.mapVec_mulVec, hPmap]
  constructor
  · intro hY
    rw [hY, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hmap_eq]
  · intro hPY
    have hPinv : P⁻¹ * P = 1 :=
      Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
    have hPinv_exp : P⁻¹.map HahnSeries.laurentToExp * P.map HahnSeries.laurentToExp = 1 := by
      have h := congrArg (RingHom.mapMatrix HahnSeries.laurentToExp.toRingHom) hPinv
      simpa [RingHom.mapMatrix_apply, map_mul, map_one] using h
    have hsub : P.map HahnSeries.laurentToExp *ᵥ HahnSeries.eulerDerivExp.mapVec Y =
        P.map HahnSeries.laurentToExp *ᵥ (B.map HahnSeries.laurentToExp *ᵥ Y) := by
      have h1 : (P.map eulerDerivLaurent).map HahnSeries.laurentToExp *ᵥ Y +
          P.map HahnSeries.laurentToExp *ᵥ HahnSeries.eulerDerivExp.mapVec Y =
          (P.map eulerDerivLaurent).map HahnSeries.laurentToExp *ᵥ Y +
            P.map HahnSeries.laurentToExp *ᵥ (B.map HahnSeries.laurentToExp *ᵥ Y) := by
        rw [hPY, Matrix.mulVec_mulVec, ← hmap_eq, Matrix.add_mulVec, Matrix.mulVec_mulVec]
      exact add_left_cancel h1
    have hmul := congrArg (P⁻¹.map HahnSeries.laurentToExp *ᵥ ·) hsub
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPinv_exp] using hmul

private lemma mul_single_eq_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (q : HahnSeries.IrregPoly) (V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing) (j : Fin N) :
    (fun i ↦ AddMonoidAlgebra.single q ((M.map HahnSeries.laurentToNilsson * V) i j)) =
      M.map HahnSeries.laurentToExp *ᵥ (fun i ↦ AddMonoidAlgebra.single q (V i j)) := by
  funext i
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    laurentToExp_mul_single, addMonoidAlgebra_single_sum]

/-- Backward gauge invariance: if `P` is an invertible gauge matrix with
`P.map eulerDerivLaurent + P * B = C * P`, then any homogeneous fundamental matrix `(Q, V)` for
`C` pulls back to `P⁻¹.map laurentToNilsson * V` for `B`. -/
theorem isHomogFundamentalEuler_of_gaugeEquiv {N : ℕ}
    {P B C : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hP : IsUnit P) (hEq : P.map eulerDerivLaurent + P * B = C * P)
    {Q : Fin N → HahnSeries.IrregPoly}
    {V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing}
    (hC : IsHomogFundamentalEuler C Q V) :
    IsHomogFundamentalEuler B Q (P⁻¹.map HahnSeries.laurentToNilsson * V) := by
  have hPmul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  have hdetPinv : P⁻¹.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hPmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact one_ne_zero h1.symm
  rw [isHomogFundamentalEuler_def] at hC ⊢
  refine ⟨?_, fun j ↦ ?_⟩
  · have hdet : (P⁻¹.map HahnSeries.laurentToNilsson).det = HahnSeries.laurentToNilsson P⁻¹.det :=
      (RingHom.map_det HahnSeries.laurentToNilsson.toRingHom P⁻¹).symm
    rw [Matrix.det_mul, hdet]
    exact mul_ne_zero
      (fun h0 ↦ hdetPinv (HahnSeries.laurentToNilsson_injective (by simpa using h0))) hC.1
  · rw [isVecSolution_map_mulVec_euler hP hEq, mul_single_eq_mulVec, Matrix.mulVec_mulVec]
    have hmul_exp : P.map HahnSeries.laurentToExp * P⁻¹.map HahnSeries.laurentToExp = 1 := by
      have h := congrArg (RingHom.mapMatrix HahnSeries.laurentToExp.toRingHom) hPmul
      simpa [RingHom.mapMatrix_apply, map_mul, map_one] using h
    rw [hmul_exp, Matrix.one_mulVec]
    exact hC.2 j

/-- Forward gauge invariance: if `P` is an invertible gauge matrix with
`P.map eulerDerivLaurent + P * B = C * P`, then any homogeneous fundamental matrix `(Q, V)` for
`B` pushes forward to `P.map laurentToNilsson * V` for `C`. -/
theorem isHomogFundamentalEuler_of_gaugeEquiv_fwd {N : ℕ}
    {P B C : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hP : IsUnit P) (hEq : P.map eulerDerivLaurent + P * B = C * P)
    {Q : Fin N → HahnSeries.IrregPoly}
    {V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing}
    (hB : IsHomogFundamentalEuler B Q V) :
    IsHomogFundamentalEuler C Q (P.map HahnSeries.laurentToNilsson * V) := by
  have hdetP : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
  rw [isHomogFundamentalEuler_def] at hB ⊢
  refine ⟨?_, fun j ↦ ?_⟩
  · have hdet : (P.map HahnSeries.laurentToNilsson).det = HahnSeries.laurentToNilsson P.det :=
      (RingHom.map_det HahnSeries.laurentToNilsson.toRingHom P).symm
    rw [Matrix.det_mul, hdet]
    exact mul_ne_zero
      (fun h0 ↦ hdetP (HahnSeries.laurentToNilsson_injective (by simpa using h0))) hB.1
  · rw [mul_single_eq_mulVec]
    exact (isVecSolution_map_mulVec_euler hP hEq _).mp (hB.2 j)

/-- Block-diagonal combination: homogeneous fundamental matrices on two blocks combine into a
homogeneous fundamental matrix on the reindexed block-diagonal system. -/
theorem isHomogFundamentalEuler_fromBlocks_reindex {n₁ n₂ N : ℕ}
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin N)
    {B₁ : Matrix (Fin n₁) (Fin n₁) (LaurentSeries ℂ)}
    {B₂ : Matrix (Fin n₂) (Fin n₂) (LaurentSeries ℂ)}
    {Q₁ : Fin n₁ → HahnSeries.IrregPoly} {Q₂ : Fin n₂ → HahnSeries.IrregPoly}
    {V₁ : Matrix (Fin n₁) (Fin n₁) HahnSeries.NilssonRing}
    {V₂ : Matrix (Fin n₂) (Fin n₂) HahnSeries.NilssonRing}
    (h₁ : IsHomogFundamentalEuler B₁ Q₁ V₁)
    (h₂ : IsHomogFundamentalEuler B₂ Q₂ V₂) :
    IsHomogFundamentalEuler ((Matrix.fromBlocks B₁ 0 0 B₂).reindex e e)
      (Sum.elim Q₁ Q₂ ∘ e.symm)
      ((Matrix.fromBlocks V₁ 0 0 V₂).reindex e e) := by
  rw [isHomogFundamentalEuler_iff_shiftedEulerOp] at h₁ h₂ ⊢
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero h₁.1 h₂.1
  · simp only [Function.comp_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    cases hi : e.symm i with
    | inl i₁ =>
      cases hj : e.symm j with
      | inl j₁ =>
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          h₁.2 i₁ j₁]
      | inr j₂ =>
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
          HahnSeries.shiftedEulerOp_zero]
    | inr i₂ =>
      cases hj : e.symm j with
      | inl j₁ =>
        simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
          HahnSeries.shiftedEulerOp_zero]
      | inr j₂ =>
        simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
          h₂.2 i₂ j₂]

/-- Fuchsian base case: every Fuchsian Euler system admits a homogeneous fundamental matrix with
trivial exponential factors `Q = 0`. -/
theorem exists_homog_fundamental_fuchsian {N : ℕ}
    (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (hB : IsFuchsian B) :
    ∃ V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing,
      IsHomogFundamentalEuler B 0 V := by
  obtain ⟨V, hdet, hsol⟩ := exists_fundamental_fuchsian B hB
  refine ⟨V, (isHomogFundamentalEuler_iff_shiftedEulerOp B 0 V).mpr ⟨hdet, fun i j ↦ ?_⟩⟩
  have hij := congrFun (congrFun hsol i) j
  simpa [HahnSeries.shiftedEulerOp_zero_weight, Matrix.map_apply, Matrix.mul_apply] using hij

private lemma irregPolyEulerDeriv_single_neg_nat {p : ℕ} (hp : 1 ≤ p) (c : ℂ) :
    HahnSeries.irregPolyEulerDeriv
      (Finsupp.single ⟨-(p : ℚ), neg_lt_zero.mpr (Nat.cast_pos.mpr hp)⟩ (-(c / (p : ℂ)))) =
      HahnSeries.single (-(p : ℚ)) c := by
  ext q
  rw [HahnSeries.coeff_irregPolyEulerDeriv]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hq : q = -(p : ℚ)
  · subst hq
    have hlt : (-(p : ℚ) : ℚ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hp)
    simp only [hlt, ↓reduceDIte, Finsupp.single_eq_same, HahnSeries.coeff_single_same]
    push_cast
    field_simp [hp0]
  · rw [HahnSeries.coeff_single_of_ne hq]
    by_cases hlt : q < 0
    · simp only [hlt, ↓reduceDIte]
      have hne : (⟨-(p : ℚ), neg_lt_zero.mpr (Nat.cast_pos.mpr hp)⟩ : {r : ℚ // r < 0}) ≠
          ⟨q, hlt⟩ := fun h ↦ hq (congrArg Subtype.val h).symm
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · simp only [hlt, ↓reduceDIte]

private lemma ratHahnToComplexHahn_single_neg_nat (p : ℕ) (c : ℂ) :
    HahnSeries.ratHahnToComplexHahn (HahnSeries.single (-(p : ℚ)) c) =
      HahnSeries.laurentToComplexHahn (HahnSeries.single (-(p : ℤ)) c) := by
  rw [HahnSeries.ratHahnToComplexHahn_single, HahnSeries.laurentToComplexHahn_single]
  have hcast : (-(p : ℚ) : ℚ) = ((-(p : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  rw [hcast, HahnSeries.ratToLexComplex_intCast]

/-- Exponential shift closure: if `(Q, V)` is a homogeneous fundamental matrix for the shifted
system `B - (c t^{-p}) • 1` (`1 ≤ p`), then adding the irregular exponential factor
`-c / (p t^p)` to every `Q j` yields a homogeneous fundamental matrix for `B`. -/
theorem isHomogFundamentalEuler_expShift {N p : ℕ} (hp : 1 ≤ p) (c : ℂ)
    {B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    {Q : Fin N → HahnSeries.IrregPoly}
    {V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing}
    (h : IsHomogFundamentalEuler
      (B - HahnSeries.single (-(p : ℤ)) c • (1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))) Q V) :
    IsHomogFundamentalEuler B
      (fun j ↦ Q j + Finsupp.single ⟨-(p : ℚ), neg_lt_zero.mpr (Nat.cast_pos.mpr hp)⟩
        (-(c / (p : ℂ)))) V := by
  rw [isHomogFundamentalEuler_iff_shiftedEulerOp] at h ⊢
  refine ⟨h.1, fun i j ↦ ?_⟩
  have hij := h.2 i j
  rw [HahnSeries.shiftedEulerOp_def, map_add, map_add, map_add, add_mul, ← add_assoc,
    ← HahnSeries.shiftedEulerOp_def, hij, irregPolyEulerDeriv_single_neg_nat hp c,
    ratHahnToComplexHahn_single_neg_nat, ← HahnSeries.laurentToNilsson_apply]
  have hsum : (∑ k : Fin N, HahnSeries.laurentToNilsson
      ((B - HahnSeries.single (-(p : ℤ)) c •
        (1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))) i k) * V k j) =
      (∑ k : Fin N, HahnSeries.laurentToNilsson (B i k) * V k j) -
        HahnSeries.laurentToNilsson (HahnSeries.single (-(p : ℤ)) c) * V i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, map_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, sub_add_cancel]

/-- Ramification pullback: if `(Q, V)` is a homogeneous fundamental matrix for the ramified Euler
system `q • B.map (expand ℂ q)`, then applying `HahnSeries.ramifyIrregPoly q` and
`HahnSeries.ramifyNilsson q` yields a homogeneous fundamental matrix for `B`. -/
theorem isHomogFundamentalEuler_of_ramify {N : ℕ} (q : ℕ+)
    {B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    {Q : Fin N → HahnSeries.IrregPoly}
    {V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing}
    (h : IsHomogFundamentalEuler ((q : ℂ) • B.map (LaurentSeries.expand ℂ q)) Q V) :
    IsHomogFundamentalEuler B
      (fun j ↦ HahnSeries.ramifyIrregPoly q (Q j))
      (V.map (HahnSeries.ramifyNilsson q)) := by
  rw [isHomogFundamentalEuler_def] at h ⊢
  refine ⟨?_, fun j ↦ ?_⟩
  · have hdet : (V.map (HahnSeries.ramifyNilsson q)).det = HahnSeries.ramifyNilsson q V.det :=
      (RingHom.map_det (HahnSeries.ramifyNilsson q).toRingHom V).symm
    rw [hdet]
    intro h0
    exact h.1 ((HahnSeries.ramifyNilsson q).injective
      (h0.trans (map_zero (HahnSeries.ramifyNilsson q).toRingHom).symm))
  · rw [Derivation.isVecSolution_iff]
    have hj := Derivation.isVecSolution_iff.mp (h.2 j)
    funext i
    have hij := congrFun hj i
    simp only [Derivation.mapVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.smul_apply] at hij ⊢
    rw [← HahnSeries.ramifyNilssonExp_single, HahnSeries.ramifyNilssonExp_eulerDerivExp, hij,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsmul : HahnSeries.laurentToExp ((q : ℂ) • LaurentSeries.expand ℂ q (B i k)) =
        (q : ℂ) • HahnSeries.laurentToExp (LaurentSeries.expand ℂ q (B i k)) := by
      rw [Nat.cast_smul_eq_nsmul ℂ (q : ℕ), Nat.cast_smul_eq_nsmul ℂ (q : ℕ), map_nsmul]
    rw [hsmul, map_mul, map_smul, HahnSeries.ramifyNilssonExp_laurentToExp_expand,
      HahnSeries.ramifyNilssonExp_single, Algebra.smul_mul_assoc, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr q.ne_zero), one_smul]

/-! ### 2. Characteristic polynomial of companion matrices and complex factorization -/

private lemma charpoly_diffCompanion {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (c : Fin (n + 1) → R),
      (Derivation.diffCompanion c).charpoly =
        Polynomial.X ^ (n + 1) -
          ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ k.val
  | 0, c => by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq,
      Derivation.diffCompanion_apply_of_not_lt c 0 (by simp)]
    simp
  | n + 1, c => by
    rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have htail : (∑ i : Fin (n + 1), (-1 : Polynomial R) ^ (i.succ : ℕ) *
        Matrix.charmatrix (Derivation.diffCompanion c) i.succ 0 *
        ((Matrix.charmatrix (Derivation.diffCompanion c)).submatrix i.succ.succAbove
          Fin.succ).det) = -Polynomial.C (c 0) := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · have hentry : Matrix.charmatrix (Derivation.diffCompanion c) (Fin.last n).succ 0 =
            -Polynomial.C (c 0) := by
          rw [Matrix.charmatrix_apply_ne (h := Fin.succ_ne_zero _),
            Derivation.diffCompanion_apply_of_not_lt c 0 (by simp)]
        have hlast_ab : ∀ i : Fin (n + 1), (Fin.last n).succ.succAbove i = i.castSucc := fun i ↦ by
          have : (Fin.last n).succ = Fin.last (n + 1) := rfl
          rw [this, Fin.succAbove_last]
        have hsub_tri : ((Matrix.charmatrix (Derivation.diffCompanion c)).submatrix
            (Fin.last n).succ.succAbove Fin.succ).IsLowerTriangular := by
          intro i j hij
          have hlt : i.val < j.val := hij
          rw [Matrix.submatrix_apply, hlast_ab, Matrix.charmatrix_apply_ne (h := by
              intro h; have := congrArg Fin.val h; simp at this; omega),
            Derivation.diffCompanion_apply_of_lt c j.succ (by simp; omega)]
          have hne : j.val ≠ i.val := by omega
          simp [hne]
        have hsub_det : ((Matrix.charmatrix (Derivation.diffCompanion c)).submatrix
            (Fin.last n).succ.succAbove Fin.succ).det = (-1 : Polynomial R) ^ (n + 1) := by
          rw [Matrix.det_of_isLowerTriangular _ hsub_tri]
          have hdiag : ∀ i : Fin (n + 1),
              ((Matrix.charmatrix (Derivation.diffCompanion c)).submatrix
                (Fin.last n).succ.succAbove Fin.succ) i i = -1 := fun i ↦ by
            rw [Matrix.submatrix_apply, hlast_ab, Matrix.charmatrix_apply_ne (h := by
                intro h; have := congrArg Fin.val h; simp at this),
              Derivation.diffCompanion_apply_of_lt c i.succ (by simp; omega)]
            simp
          simp only [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hentry, hsub_det]
        simp only [Fin.val_succ, Fin.val_last]
        calc (-1 : Polynomial R) ^ (n + 1) * (-Polynomial.C (c 0)) * (-1 : Polynomial R) ^ (n + 1)
            = ((-1 : Polynomial R) * (-1 : Polynomial R)) ^ (n + 1) * (-Polynomial.C (c 0)) := by
              rw [mul_pow]; ring
          _ = -Polynomial.C (c 0) := by simp
      · intro i _ hi
        have hlt : i.succ.val + 1 < n + 2 := by
          have : i.val ≠ n := fun h ↦ hi (Fin.ext h)
          have := i.isLt
          simp only [Fin.val_succ]; omega
        rw [Matrix.charmatrix_apply_ne (h := Fin.succ_ne_zero i),
          Derivation.diffCompanion_apply_of_lt c 0 hlt]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hhead_entry : Matrix.charmatrix (Derivation.diffCompanion c) 0 0 = Polynomial.X := by
      rw [Matrix.charmatrix_apply_eq, Derivation.diffCompanion_apply_of_lt c 0 (by simp)]
      simp
    have hhead_sub : (Matrix.charmatrix (Derivation.diffCompanion c)).submatrix
        (0 : Fin (n + 2)).succAbove Fin.succ =
        Matrix.charmatrix (Derivation.diffCompanion (c ∘ Fin.succ)) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq]
        by_cases hi : i.val + 1 < n + 1
        · rw [Derivation.diffCompanion_apply_of_lt c i.succ (by simp; omega),
            Derivation.diffCompanion_apply_of_lt (c ∘ Fin.succ) i hi]
          simp
        · rw [Derivation.diffCompanion_apply_of_not_lt c i.succ (by simp; omega),
            Derivation.diffCompanion_apply_of_not_lt (c ∘ Fin.succ) i hi]
          rfl
      · rw [Matrix.charmatrix_apply_ne (h := fun h ↦ hij (Fin.succ_inj.mp h)),
          Matrix.charmatrix_apply_ne (h := hij)]
        by_cases hi : i.val + 1 < n + 1
        · rw [Derivation.diffCompanion_apply_of_lt c j.succ (by simp; omega),
            Derivation.diffCompanion_apply_of_lt (c ∘ Fin.succ) j hi]
          simp
        · rw [Derivation.diffCompanion_apply_of_not_lt c j.succ (by simp; omega),
            Derivation.diffCompanion_apply_of_not_lt (c ∘ Fin.succ) j hi]
          rfl
    rw [htail, hhead_entry, hhead_sub]
    have hih := charpoly_diffCompanion (c ∘ Fin.succ)
    rw [Matrix.charpoly] at hih
    rw [hih, Fin.sum_univ_succ (f :=
      fun k : Fin (n + 2) ↦ Polynomial.C (c k) * Polynomial.X ^ k.val)]
    simp only [Fin.val_zero, pow_zero, one_mul, Function.comp_apply, Fin.val_succ, mul_one,
      pow_succ]
    rw [mul_sub, Finset.mul_sum]
    have hsum_eq : (∑ x : Fin (n + 1), Polynomial.X * (Polynomial.C (c x.succ) *
        Polynomial.X ^ x.val)) =
        ∑ x : Fin (n + 1), Polynomial.C (c x.succ) * (Polynomial.X ^ x.val * Polynomial.X) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]
    ring

private lemma eq_X_sub_C_pow_or_exists_coprime_mul {n : ℕ} {χ : Polynomial ℂ}
    (hmon : χ.Monic) (hdeg : χ.natDegree = n + 1) :
    (∃ μ : ℂ, χ = (Polynomial.X - Polynomial.C μ) ^ (n + 1)) ∨
      ∃ p₁ p₂ : Polynomial ℂ, p₁.Monic ∧ p₂.Monic ∧ IsCoprime p₁ p₂ ∧
        1 ≤ p₁.natDegree ∧ 1 ≤ p₂.natDegree ∧ χ = p₁ * p₂ := by
  have hdeg_ne : χ.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast Nat.succ_ne_zero n
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root χ hdeg_ne
  set m := χ.rootMultiplicity r
  have hm_pos : 1 ≤ m := by
    have := (Polynomial.rootMultiplicity_pos hmon.ne_zero).mpr hr
    omega
  set p₁ : Polynomial ℂ := (Polynomial.X - Polynomial.C r) ^ m
  have hp₁_mon : p₁.Monic := (Polynomial.monic_X_sub_C r).pow m
  have hp₁_deg : p₁.natDegree = m := by simp [p₁, Polynomial.natDegree_pow]
  obtain ⟨p₂, hfac⟩ := Polynomial.pow_rootMultiplicity_dvd χ r
  have hp₂_mon : p₂.Monic := by
    have hlc : χ.leadingCoeff = p₁.leadingCoeff * p₂.leadingCoeff := by
      rw [hfac, Polynomial.leadingCoeff_mul]
    rw [hmon.leadingCoeff, hp₁_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hdeg_sum : p₁.natDegree + p₂.natDegree = n + 1 := by
    rw [← Polynomial.natDegree_mul hp₁_mon.ne_zero hp₂_mon.ne_zero, ← hfac, hdeg]
  by_cases hp₂_zero : p₂.natDegree = 0
  · left
    have hp₂_one : p₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp₂_mon hp₂_zero
    have hm_eq : m = n + 1 := by omega
    exact ⟨r, by rw [hfac, hp₂_one, mul_one, ← hm_eq]⟩
  · right
    have hp₂_pos : 1 ≤ p₂.natDegree := by omega
    have hr_not : p₂.eval r ≠ 0 := by
      intro h0
      have hdvd : (Polynomial.X - Polynomial.C r) ∣ p₂ := Polynomial.dvd_iff_isRoot.mpr h0
      have hpow : (Polynomial.X - Polynomial.C r) ^ (m + 1) ∣ χ := by
        rw [hfac, pow_succ]
        exact mul_dvd_mul_left p₁ hdvd
      have hle := (Polynomial.le_rootMultiplicity_iff hmon.ne_zero).mpr hpow
      omega
    have hcop_lin : IsCoprime (Polynomial.X - Polynomial.C r) p₂ := by
      refine ⟨-Polynomial.C (p₂.eval r)⁻¹ * (p₂ /ₘ (Polynomial.X - Polynomial.C r)),
        Polynomial.C (p₂.eval r)⁻¹, ?_⟩
      have hdiv := Polynomial.modByMonic_add_div p₂ (Polynomial.X - Polynomial.C r)
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
      have h1 : Polynomial.C (p₂.eval r) =
          p₂ - (Polynomial.X - Polynomial.C r) * (p₂ /ₘ (Polynomial.X - Polynomial.C r)) :=
        eq_sub_of_add_eq hdiv
      calc (-Polynomial.C (p₂.eval r)⁻¹ * (p₂ /ₘ (Polynomial.X - Polynomial.C r))) *
            (Polynomial.X - Polynomial.C r) + Polynomial.C (p₂.eval r)⁻¹ * p₂
          = Polynomial.C (p₂.eval r)⁻¹ *
              (p₂ - (Polynomial.X - Polynomial.C r) * (p₂ /ₘ (Polynomial.X - Polynomial.C r))) := by
              ring
        _ = Polynomial.C (p₂.eval r)⁻¹ * Polynomial.C (p₂.eval r) := by rw [← h1]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hr_not, map_one]
    exact ⟨p₁, p₂, hp₁_mon, hp₂_mon, hcop_lin.pow_left, by omega, hp₂_pos, hfac⟩

private lemma coeff_X_sub_C_pow (μ : ℂ) (m j : ℕ) :
    ((Polynomial.X - Polynomial.C μ) ^ m).coeff j =
      if j ≤ m then (m.choose j : ℂ) * (-μ) ^ (m - j) else 0 := by
  have hsub : Polynomial.X - Polynomial.C μ = Polynomial.X + Polynomial.C (-μ) := by
    rw [map_neg, sub_eq_add_neg]
  rw [hsub, add_pow]
  change Polynomial.lcoeff ℂ j _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · rw [← map_pow, ← map_natCast Polynomial.C, mul_assoc, ← map_mul, mul_comm,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, mul_comm]
    · intro k _ hkj
      rw [← map_pow, ← map_natCast Polynomial.C, mul_assoc, ← map_mul, mul_comm,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < m + 1 := Finset.mem_range.mp hk
    rw [← map_pow, ← map_natCast Polynomial.C, mul_assoc, ← map_mul, mul_comm,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma exists_coprime_mul_of_last_eq_zero {n : ℕ} {c : Fin (n + 1) → ℂ}
    (hlast : c (Fin.last n) = 0) (hne : ∃ k : Fin (n + 1), c k ≠ 0) :
    ∃ p₁ p₂ : Polynomial ℂ, p₁.Monic ∧ p₂.Monic ∧ IsCoprime p₁ p₂ ∧
      1 ≤ p₁.natDegree ∧ 1 ≤ p₂.natDegree ∧
      (Derivation.diffCompanion c).charpoly = p₁ * p₂ := by
  have hmon : (Derivation.diffCompanion c).charpoly.Monic := Matrix.charpoly_monic _
  have hdeg : (Derivation.diffCompanion c).charpoly.natDegree = n + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rcases eq_X_sub_C_pow_or_exists_coprime_mul hmon hdeg with ⟨μ, hμ⟩ | hsplit
  · exfalso
    rw [charpoly_diffCompanion] at hμ
    have hsum_coeff : ∀ j : Fin (n + 1),
        (∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ k.val).coeff j.val = c j := by
      intro j
      change Polynomial.lcoeff ℂ j.val _ = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro k _ hk
        have hne_val : j.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne_val]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hn_coeff : (Polynomial.X ^ (n + 1) -
        ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ k.val).coeff n = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_sub]
      have h := hsum_coeff (Fin.last n)
      simp only [Fin.val_last, hlast] at h
      rw [h, neg_zero]
    have hμ_coeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) hμ
    rw [hn_coeff, coeff_X_sub_C_pow, ite_eq_left_iff.mpr (by omega)] at hμ_coeff
    have hchoose : (n + 1).choose n = n + 1 := by
      rw [Nat.choose_symm_add, Nat.choose_one_right]
    simp only [hchoose, Nat.add_sub_cancel_left, pow_one, Nat.cast_add, Nat.cast_one] at hμ_coeff
    have hμ0 : μ = 0 := by
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact neg_eq_zero.mp ((mul_eq_zero.mp hμ_coeff.symm).resolve_left hn1)
    rw [hμ0, map_zero, sub_zero] at hμ
    obtain ⟨k₀, hk₀⟩ := hne
    have hk₀_coeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff k₀.val) hμ
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_sub,
      hsum_coeff k₀, neg_eq_zero] at hk₀_coeff
    exact hk₀ hk₀_coeff
  · exact hsplit

/-! ### 3. Shearing, ramification, and exponential-shift gauges -/

private lemma le_orderTop_iff_coeff_eq_zero {f : LaurentSeries ℂ} {m : ℤ} :
    (m : WithTop ℤ) ≤ f.orderTop ↔ ∀ k : ℤ, k < m → f.coeff k = 0 := by
  constructor
  · intro hm k hk
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hk) hm)
  · intro h
    by_cases hf : f = 0
    · subst hf; simp
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, WithTop.coe_le_coe]
      by_contra hlt
      push Not at hlt
      have hlc := HahnSeries.leadingCoeff_ne_zero.mpr hf
      rw [HahnSeries.leadingCoeff_eq] at hlc
      exact hlc (h f.order hlt)

private lemma le_orderTop_add {f g : LaurentSeries ℂ} {m : ℤ}
    (hf : (m : WithTop ℤ) ≤ f.orderTop) (hg : (m : WithTop ℤ) ≤ g.orderTop) :
    (m : WithTop ℤ) ≤ (f + g).orderTop := by
  rw [le_orderTop_iff_coeff_eq_zero] at hf hg ⊢
  intro k hk
  rw [HahnSeries.coeff_add, hf k hk, hg k hk, add_zero]

private lemma le_orderTop_sub {f g : LaurentSeries ℂ} {m : ℤ}
    (hf : (m : WithTop ℤ) ≤ f.orderTop) (hg : (m : WithTop ℤ) ≤ g.orderTop) :
    (m : WithTop ℤ) ≤ (f - g).orderTop := by
  rw [le_orderTop_iff_coeff_eq_zero] at hf hg ⊢
  intro k hk
  rw [HahnSeries.coeff_sub, hf k hk, hg k hk, sub_zero]

private lemma le_orderTop_sum {ι : Type*} {s : Finset ι} {f : ι → LaurentSeries ℂ} {m : ℤ}
    (hf : ∀ i ∈ s, (m : WithTop ℤ) ≤ (f i).orderTop) :
    (m : WithTop ℤ) ≤ (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_orderTop_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma le_orderTop_mul {f g : LaurentSeries ℂ} {u v : ℤ}
    (hf : (u : WithTop ℤ) ≤ f.orderTop) (hg : (v : WithTop ℤ) ≤ g.orderTop) :
    ((u + v : ℤ) : WithTop ℤ) ≤ (f * g).orderTop := by
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add hf hg

private lemma le_orderTop_add_one_of_coeff_eq_zero {f : LaurentSeries ℂ} {m : ℤ}
    (hm : (m : WithTop ℤ) ≤ f.orderTop) (hc : f.coeff m = 0) :
    ((m + 1 : ℤ) : WithTop ℤ) ≤ f.orderTop := by
  rw [le_orderTop_iff_coeff_eq_zero] at hm ⊢
  intro k hk
  by_cases hkm : k = m
  · subst hkm; exact hc
  · exact hm k (by omega)

private lemma coeff_mul_add_of_le_orderTop {f g : LaurentSeries ℂ} {u v : ℤ}
    (hf : (u : WithTop ℤ) ≤ f.orderTop) (hg : (v : WithTop ℤ) ≤ g.orderTop) :
    (f * g).coeff (u + v) = f.coeff u * g.coeff v := by
  have hord : ∀ {h : LaurentSeries ℂ} {w : ℤ}, (w : WithTop ℤ) ≤ h.orderTop → h.coeff w ≠ 0 →
      h.order = w := fun {h w} hw hc ↦ by
    have h0 : h ≠ 0 := fun hz ↦ hc (by simp [hz])
    have h1 : w ≤ h.order := by
      rwa [← HahnSeries.order_eq_orderTop_of_ne_zero h0, WithTop.coe_le_coe] at hw
    have h2 : h.order ≤ w := by
      have hle := HahnSeries.orderTop_le_of_coeff_ne_zero hc
      rwa [← HahnSeries.order_eq_orderTop_of_ne_zero h0, WithTop.coe_le_coe] at hle
    omega
  by_cases hfu : f.coeff u = 0
  · rw [hfu, zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega))
        (le_orderTop_mul (le_orderTop_add_one_of_coeff_eq_zero hf hfu) hg))
  · by_cases hgv : g.coeff v = 0
    · rw [hgv, mul_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega))
          (le_orderTop_mul hf (le_orderTop_add_one_of_coeff_eq_zero hg hgv)))
    · rw [← hord hf hfu, ← hord hg hgv, HahnSeries.coeff_mul_order_add_order,
        HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq]

private lemma eulerDerivLaurent_single (m : ℤ) (c : ℂ) :
    eulerDerivLaurent (HahnSeries.single m c) = HahnSeries.single m ((m : ℂ) * c) := by
  ext k; rw [coeff_eulerDerivLaurent]
  by_cases hk : k = m
  · subst hk; simp
  · simp [HahnSeries.coeff_single_of_ne hk]

private lemma eulerDerivLaurent_C (c : ℂ) : eulerDerivLaurent (HahnSeries.C c) = 0 := by
  rw [HahnSeries.C_apply, eulerDerivLaurent_single]; simp

private lemma coeff_sum_laurent' {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℂ) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, HahnSeries.coeff_add, ih]

/-- Shearing gauge for a companion matrix: for `r ≥ 1` and `∀ k, -r (n + 1 - k) ≤ (a k).orderTop`,
`D = diag(1, t^r, ..., t^{nr})` transforms `diffCompanion a` into `B_sh` of pole order at most `r`
whose leading matrix at `t^{-r}` is `diffCompanion (fun j ↦ (a j).coeff (-r (n + 1 - j)))`. -/
private lemma exists_shearing_gauge_diffCompanion {n r : ℕ} (hr : 1 ≤ r)
    (a : Fin (n + 1) → LaurentSeries ℂ)
    (ha : ∀ k : Fin (n + 1),
      ((-(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (a k).orderTop) :
    ∃ (D B_sh : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentSeries ℂ)),
      IsUnit D ∧
      D.map eulerDerivLaurent + D * Derivation.diffCompanion a = B_sh * D ∧
      (∀ i j, ((-(r : ℤ) : ℤ) : WithTop ℤ) ≤ (B_sh i j).orderTop) ∧
      B_sh.map (fun f ↦ f.coeff (-(r : ℤ))) =
        Derivation.diffCompanion
          (fun j : Fin (n + 1) ↦ (a j).coeff (-(r : ℤ) * ((n + 1 - j.val : ℕ) : ℤ))) := by
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentSeries ℂ) :=
    Matrix.diagonal fun i : Fin (n + 1) ↦ HahnSeries.single ((r : ℤ) * i.val) (1 : ℂ)
  let Dinv : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentSeries ℂ) :=
    Matrix.diagonal fun i : Fin (n + 1) ↦ HahnSeries.single (-((r : ℤ) * i.val)) (1 : ℂ)
  have hDDinv : D * Dinv = 1 := Matrix.ext fun i j ↦ by
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp [HahnSeries.single_mul_single, HahnSeries.single_zero_one]
  have hDinvD : Dinv * D = 1 := Matrix.ext fun i j ↦ by
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp [HahnSeries.single_mul_single, HahnSeries.single_zero_one]
  let B_sh : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentSeries ℂ) :=
    D.map eulerDerivLaurent * Dinv + D * Derivation.diffCompanion a * Dinv
  have hDderiv : D.map eulerDerivLaurent * Dinv =
      Matrix.diagonal fun i : Fin (n + 1) ↦
        HahnSeries.single (0 : ℤ) (((r : ℤ) * i.val : ℤ) : ℂ) := by
    have hmap : D.map eulerDerivLaurent = Matrix.diagonal fun i : Fin (n + 1) ↦
        HahnSeries.single ((r : ℤ) * i.val) (((r : ℤ) * i.val : ℤ) : ℂ) := Matrix.ext fun i j ↦ by
      simp only [D, Matrix.map_apply, Matrix.diagonal_apply]
      split_ifs
      · rw [eulerDerivLaurent_single, mul_one]
      · simp
    rw [hmap]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp [HahnSeries.single_mul_single]
  have hBsh_apply : ∀ i j : Fin (n + 1), B_sh i j =
      (if i = j then HahnSeries.single (0 : ℤ) (((r : ℤ) * i.val : ℤ) : ℂ) else 0) +
      HahnSeries.single ((r : ℤ) * ((i.val : ℤ) - j.val)) (1 : ℂ) *
        Derivation.diffCompanion a i j := fun i j ↦ by
    simp only [B_sh, Matrix.add_apply, hDderiv, Matrix.diagonal_apply]
    congr 1
    simp only [D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [mul_comm (HahnSeries.single ((r : ℤ) * i.val) 1), mul_assoc,
      mul_comm (Derivation.diffCompanion a i j), HahnSeries.single_mul_single, one_mul]
    congr 2; ring
  refine ⟨D, B_sh, ⟨⟨D, Dinv, hDDinv, hDinvD⟩, rfl⟩,
    by simp only [B_sh, Matrix.add_mul, Matrix.mul_assoc, hDinvD, Matrix.mul_one], ?_, ?_⟩
  · intro i j
    rw [hBsh_apply i j]
    refine le_orderTop_add ?_ ?_
    · split_ifs
      · exact le_orderTop_iff_coeff_eq_zero.mpr fun k hk ↦
          HahnSeries.coeff_single_of_ne (by omega)
      · simp
    · by_cases hi : i.val + 1 < n + 1
      · rw [Derivation.diffCompanion_apply_of_lt a j hi]
        split_ifs with hji
        · rw [mul_one, le_orderTop_iff_coeff_eq_zero]
          intro k hk
          have hexp : (r : ℤ) * ((i.val : ℤ) - j.val) = -(r : ℤ) := by rw [hji]; push_cast; ring
          rw [hexp]; exact HahnSeries.coeff_single_of_ne (by omega)
        · simp
      · rw [Derivation.diffCompanion_apply_of_not_lt a j hi]
        have hi_eq : i.val = n := by have := i.isLt; omega
        have h1 : (((r : ℤ) * ((i.val : ℤ) - j.val) : ℤ) : WithTop ℤ) ≤
            (HahnSeries.single ((r : ℤ) * ((i.val : ℤ) - j.val)) (1 : ℂ)).orderTop :=
          le_orderTop_iff_coeff_eq_zero.mpr fun k hk ↦ HahnSeries.coeff_single_of_ne (by omega)
        have hmul := le_orderTop_mul h1 (ha j)
        have hexp : (r : ℤ) * ((i.val : ℤ) - j.val) +
            -(r : ℤ) * ((n + 1 - j.val : ℕ) : ℤ) = -(r : ℤ) := by
          have hj : j.val ≤ n := by have := j.isLt; omega
          zify [hj, show j.val ≤ n + 1 by omega]; rw [hi_eq]; ring
        rwa [hexp] at hmul
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, hBsh_apply i j, HahnSeries.coeff_add]
    have hdiag0 : (if i = j then HahnSeries.single (0 : ℤ) (((r : ℤ) * i.val : ℤ) : ℂ)
        else 0).coeff (-(r : ℤ)) = 0 := by
      split_ifs
      · exact HahnSeries.coeff_single_of_ne (by omega)
      · simp
    rw [hdiag0, zero_add]
    by_cases hi : i.val + 1 < n + 1
    · rw [Derivation.diffCompanion_apply_of_lt a j hi,
        Derivation.diffCompanion_apply_of_lt _ j hi]
      split_ifs with hji
      · have hexp : (r : ℤ) * ((i.val : ℤ) - j.val) = -(r : ℤ) := by rw [hji]; push_cast; ring
        rw [mul_one, hexp, HahnSeries.coeff_single_same]
      · simp
    · rw [Derivation.diffCompanion_apply_of_not_lt a j hi,
        Derivation.diffCompanion_apply_of_not_lt _ j hi, HahnSeries.coeff_single_mul, one_mul]
      have hi_eq : i.val = n := by have := i.isLt; omega
      have hj : j.val ≤ n := by have := j.isLt; omega
      congr 1; zify [hj, show j.val ≤ n + 1 by omega]; rw [hi_eq]; ring

/-- Ramification gauge for a companion matrix: `S = diag(1, q, q^2, ..., q^n)` conjugates the
ramified companion system `q • (diffCompanion a).map (expand ℂ q)` to `diffCompanion a_ram` with
`a_ram j = (q : ℂ)^(n + 1 - j) • expand ℂ q (a j)`. -/
private lemma exists_ramify_gauge_diffCompanion {n : ℕ} (q : ℕ+)
    (a : Fin (n + 1) → LaurentSeries ℂ) :
    ∃ S : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentSeries ℂ),
      IsUnit S ∧
      S.map eulerDerivLaurent +
        S * ((q : ℂ) • (Derivation.diffCompanion a).map (LaurentSeries.expand ℂ q)) =
        Derivation.diffCompanion
          (fun j : Fin (n + 1) ↦ ((q : ℂ) ^ (n + 1 - j.val)) •
            LaurentSeries.expand ℂ q (a j)) * S := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentSeries ℂ) :=
    Matrix.diagonal fun i : Fin (n + 1) ↦ HahnSeries.C ((q : ℂ) ^ i.val)
  let Sinv : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentSeries ℂ) :=
    Matrix.diagonal fun i : Fin (n + 1) ↦ HahnSeries.C (((q : ℂ) ^ i.val)⁻¹)
  have hSSinv : S * Sinv = 1 := Matrix.ext fun i j ↦ by
    simp only [S, Sinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hq0), map_one]
    · rfl
  have hSinvS : Sinv * S = 1 := Matrix.ext fun i j ↦ by
    simp only [S, Sinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hq0), map_one]
    · rfl
  have hS_deriv : S.map eulerDerivLaurent = 0 := Matrix.ext fun i j ↦ by
    simp only [S, Matrix.map_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs
    · exact eulerDerivLaurent_C _
    · simp
  refine ⟨S, ⟨⟨S, Sinv, hSSinv, hSinvS⟩, rfl⟩, ?_⟩
  rw [hS_deriv, zero_add]
  refine Matrix.ext fun i j ↦ ?_
  simp only [S, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.map_apply]
  have hC_smul : ∀ (c : ℂ) (f : LaurentSeries ℂ), HahnSeries.C c * f = c • f := fun c f ↦ by
    ext k; simp [HahnSeries.C_apply]
  have hmul_C : ∀ (c : ℂ) (f : LaurentSeries ℂ), f * HahnSeries.C c = c • f := fun c f ↦ by
    rw [mul_comm, hC_smul]
  by_cases hi : i.val + 1 < n + 1
  · rw [Derivation.diffCompanion_apply_of_lt a j hi,
      Derivation.diffCompanion_apply_of_lt _ j hi]
    split_ifs with hji
    · rw [map_one, hC_smul, hmul_C, smul_smul, hji, pow_succ]
    · simp
  · rw [Derivation.diffCompanion_apply_of_not_lt a j hi,
      Derivation.diffCompanion_apply_of_not_lt _ j hi,
      hC_smul, hmul_C, smul_smul, smul_smul]
    have hi_eq : i.val = n := by have := i.isLt; omega
    have hj : j.val ≤ n + 1 := by have := j.isLt; omega
    rw [hi_eq, ← pow_succ, ← pow_add, Nat.add_sub_of_le hj]

/-- Recursive entries of the unit lower-triangular change-of-basis matrix for shifting the Euler
operator `θ ↦ θ + λ t^{-r}`. -/
private noncomputable def expShiftCoeff (r : ℕ) (μ : ℂ) : ℕ → ℕ → LaurentSeries ℂ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j =>
    eulerDerivLaurent (expShiftCoeff r μ k j) +
      HahnSeries.single (-(r : ℤ)) μ * expShiftCoeff r μ k j +
      if j = 0 then 0 else expShiftCoeff r μ k (j - 1)

private lemma expShiftCoeff_eq_zero_of_lt (r : ℕ) (μ : ℂ) :
    ∀ k j : ℕ, k < j → expShiftCoeff r μ k j = 0
  | 0, j, h => by simp [expShiftCoeff, show j ≠ 0 by omega]
  | k + 1, j, h => by
    simp only [expShiftCoeff]
    rw [expShiftCoeff_eq_zero_of_lt r μ k j (by omega), map_zero, mul_zero, add_zero, zero_add]
    split_ifs with hj
    · rfl
    · exact expShiftCoeff_eq_zero_of_lt r μ k (j - 1) (by omega)

private lemma expShiftCoeff_diag (r : ℕ) (μ : ℂ) :
    ∀ k : ℕ, expShiftCoeff r μ k k = 1
  | 0 => by simp [expShiftCoeff]
  | k + 1 => by
    simp only [expShiftCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [expShiftCoeff_eq_zero_of_lt r μ k (k + 1) (by omega), map_zero, mul_zero, add_zero,
      zero_add, expShiftCoeff_diag r μ k]

private lemma expShiftCoeff_order_and_coeff {r : ℕ} (hr : 1 ≤ r) (μ : ℂ) :
    ∀ k j : ℕ, j ≤ k →
      ((-(r : ℤ) * ((k - j : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (expShiftCoeff r μ k j).orderTop ∧
      (expShiftCoeff r μ k j).coeff (-(r : ℤ) * ((k - j : ℕ) : ℤ)) =
        (k.choose j : ℂ) * μ ^ (k - j)
  | 0, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp [expShiftCoeff, HahnSeries.orderTop_one]
  | k + 1, j, hj => by
    by_cases hjk : j = k + 1
    · subst hjk
      simp [expShiftCoeff_diag, HahnSeries.orderTop_one]
    · have hjk_le : j ≤ k := by omega
      obtain ⟨hord_kj, hcoeff_kj⟩ := expShiftCoeff_order_and_coeff hr μ k j hjk_le
      have hm_eq : -(r : ℤ) * ((k + 1 - j : ℕ) : ℤ) =
          -(r : ℤ) + -(r : ℤ) * ((k - j : ℕ) : ℤ) := by
        zify [hjk_le, hj]; ring
      have hderiv_ord : ((-(r : ℤ) * ((k - j : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
          (eulerDerivLaurent (expShiftCoeff r μ k j)).orderTop :=
        hord_kj.trans (orderTop_eulerDerivLaurent_ge _)
      have hderiv_ord' : ((-(r : ℤ) * ((k + 1 - j : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
          (eulerDerivLaurent (expShiftCoeff r μ k j)).orderTop :=
        le_trans (WithTop.coe_le_coe.mpr (by rw [hm_eq]; omega)) hderiv_ord
      have hderiv_coeff : (eulerDerivLaurent (expShiftCoeff r μ k j)).coeff
          (-(r : ℤ) * ((k + 1 - j : ℕ) : ℤ)) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by rw [hm_eq]; omega)) hderiv_ord)
      have hw_ord : ((-(r : ℤ) : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (-(r : ℤ)) μ).orderTop := by
        rw [le_orderTop_iff_coeff_eq_zero]
        intro m hm
        exact HahnSeries.coeff_single_of_ne (by omega)
      have hmul_ord : ((-(r : ℤ) * ((k + 1 - j : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
          (HahnSeries.single (-(r : ℤ)) μ * expShiftCoeff r μ k j).orderTop := by
        rw [hm_eq]
        exact le_orderTop_mul hw_ord hord_kj
      have hmul_coeff : (HahnSeries.single (-(r : ℤ)) μ * expShiftCoeff r μ k j).coeff
          (-(r : ℤ) * ((k + 1 - j : ℕ) : ℤ)) = (k.choose j : ℂ) * μ ^ (k + 1 - j) := by
        rw [HahnSeries.coeff_single_mul]
        have hsub : -(r : ℤ) * ((k + 1 - j : ℕ) : ℤ) - -(r : ℤ) =
            -(r : ℤ) * ((k - j : ℕ) : ℤ) := by
          zify [hjk_le, hj]; ring
        rw [hsub, hcoeff_kj, show k + 1 - j = (k - j) + 1 by omega, pow_succ]
        ring
      simp only [expShiftCoeff]
      cases j with
      | zero =>
        simp only [↓reduceIte, add_zero]
        refine ⟨le_orderTop_add hderiv_ord' hmul_ord, ?_⟩
        rw [HahnSeries.coeff_add, hderiv_coeff, zero_add, hmul_coeff]
        simp
      | succ j' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hj'_le : j' ≤ k := by omega
        have hsub_eq : k - j' = k + 1 - (j' + 1) := by omega
        obtain ⟨hord_prev, hcoeff_prev⟩ := expShiftCoeff_order_and_coeff hr μ k j' hj'_le
        rw [hsub_eq] at hord_prev hcoeff_prev
        refine ⟨le_orderTop_add (le_orderTop_add hderiv_ord' hmul_ord) hord_prev, ?_⟩
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hderiv_coeff, zero_add, hmul_coeff,
          hcoeff_prev, ← add_mul, Nat.choose_succ_succ, Nat.cast_add, add_comm]

private lemma exists_expShift_gauge_diffCompanion {n r : ℕ} (hr : 1 ≤ r) (μ : ℂ)
    (a : Fin (n + 1) → LaurentSeries ℂ)
    (ha : ∀ k : Fin (n + 1),
      ((-(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (a k).orderTop)
    (hchar : (Derivation.diffCompanion
      (fun j : Fin (n + 1) ↦ (a j).coeff (-(r : ℤ) * ((n + 1 - j.val : ℕ) : ℤ)))).charpoly =
      (Polynomial.X - Polynomial.C μ) ^ (n + 1)) :
    ∃ (U : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentSeries ℂ))
      (a' : Fin (n + 1) → LaurentSeries ℂ),
      IsUnit U ∧
      U.map eulerDerivLaurent + U * Derivation.diffCompanion a' =
        (Derivation.diffCompanion a - HahnSeries.single (-(r : ℤ)) μ • 1) * U ∧
      ∀ j : Fin (n + 1),
        ((-(r : ℤ) * ((n + 1 - j.val : ℕ) : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ (a' j).orderTop := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentSeries ℂ) :=
    Matrix.of fun i j ↦ expShiftCoeff r μ i.val j.val
  let a' : Fin (n + 1) → LaurentSeries ℂ := fun j ↦
    (∑ k : Fin (n + 1), a k * expShiftCoeff r μ k.val j.val) - expShiftCoeff r μ (n + 1) j.val
  have hU_tri : U.IsLowerTriangular := fun i j hij ↦
    expShiftCoeff_eq_zero_of_lt r μ i.val j.val hij
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    simp [U, expShiftCoeff_diag]
  have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (by rw [hU_det]; exact isUnit_one)
  have hEq : U.map eulerDerivLaurent + U * Derivation.diffCompanion a' =
      (Derivation.diffCompanion a - HahnSeries.single (-(r : ℤ)) μ • 1) * U := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_mul, U, Matrix.of_apply]
    have hU_comp : (∑ k : Fin (n + 1), expShiftCoeff r μ i.val k.val *
        Derivation.diffCompanion a' k j) =
        (if j.val = 0 then 0 else expShiftCoeff r μ i.val (j.val - 1)) +
          expShiftCoeff r μ i.val n * a' j := by
      rw [Fin.sum_univ_castSucc, Derivation.diffCompanion_apply_of_not_lt a' j (by simp),
        Fin.val_last]
      congr 1
      have hlt_sum : (∑ k : Fin n, expShiftCoeff r μ i.val k.castSucc.val *
          Derivation.diffCompanion a' k.castSucc j) =
          ∑ k : Fin n, expShiftCoeff r μ i.val k.val * (if j.val = k.val + 1 then 1 else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Derivation.diffCompanion_apply_of_lt a' j (by simp)]
          rfl
      rw [hlt_sum]
      cases hj : j.val with
      | zero => simp
      | succ j' =>
        have hj'lt : j' < n := by have := j.isLt; omega
        rw [Finset.sum_eq_single ⟨j', hj'lt⟩]
        · simp
        · intro k _ hk
          have hne : j' ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hU_comp]
    have hsub_sum : (∑ k : Fin (n +
      1), (Derivation.diffCompanion a i k * expShiftCoeff r μ k.val j.val -
        (HahnSeries.single (-(r : ℤ)) μ * if i =
          k then 1 else 0) * expShiftCoeff r μ k.val j.val)) =
        (∑ k : Fin (n + 1), Derivation.diffCompanion a i k * expShiftCoeff r μ k.val j.val) -
          HahnSeries.single (-(r : ℤ)) μ * expShiftCoeff r μ i.val j.val := by
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsub_sum]
    by_cases hi : i.val + 1 < n + 1
    · have hUn0 : expShiftCoeff r μ i.val n = 0 :=
        expShiftCoeff_eq_zero_of_lt r μ i.val n (by omega)
      have hrow : (∑ k : Fin (n + 1), Derivation.diffCompanion a i k *
          expShiftCoeff r μ k.val j.val) = expShiftCoeff r μ (i.val + 1) j.val := by
        rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
        · rw [Derivation.diffCompanion_apply_of_lt a _ hi]; simp
        · intro k _ hk
          rw [Derivation.diffCompanion_apply_of_lt a k hi]
          have hne : k.val ≠ i.val + 1 := fun h ↦ hk (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hUn0, zero_mul, add_zero, hrow, expShiftCoeff]
      ring
    · have hi_eq : i.val = n := by have := i.isLt; omega
      have hrow : (∑ k : Fin (n + 1), Derivation.diffCompanion a i k *
          expShiftCoeff r μ k.val j.val) =
          ∑ k : Fin (n + 1), a k * expShiftCoeff r μ k.val j.val :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Derivation.diffCompanion_apply_of_not_lt a k hi]
      rw [hrow, hi_eq, expShiftCoeff_diag, one_mul]
      simp only [a']
      have hexp : expShiftCoeff r μ (n + 1) j.val =
          eulerDerivLaurent (expShiftCoeff r μ n j.val) +
            HahnSeries.single (-(r : ℤ)) μ * expShiftCoeff r μ n j.val +
            if j.val = 0 then 0 else expShiftCoeff r μ n (j.val - 1) := rfl
      rw [hexp]; ring
  refine ⟨U, a', hU_unit, hEq, fun j ↦ ?_⟩
  let m : ℤ := -(r : ℤ) * ((n + 1 - j.val : ℕ) : ℤ)
  have hord_sum : (m : WithTop ℤ) ≤
      (∑ k : Fin (n + 1), a k * expShiftCoeff r μ k.val j.val).orderTop := by
    refine le_orderTop_sum fun k _ ↦ ?_
    by_cases hjk : j.val ≤ k.val
    · obtain ⟨hord_kj, _⟩ := expShiftCoeff_order_and_coeff hr μ k.val j.val hjk
      have hmul := le_orderTop_mul (ha k) hord_kj
      have hexp : -(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) +
          -(r : ℤ) * ((k.val - j.val : ℕ) : ℤ) = m := by
        have hk : k.val ≤ n + 1 := by have := k.isLt; omega
        have hj : j.val ≤ n + 1 := by have := j.isLt; omega
        simp only [m]; zify [hk, hj, hjk]; ring
      rwa [hexp] at hmul
    · rw [expShiftCoeff_eq_zero_of_lt r μ k.val j.val (by omega), mul_zero]; simp
  obtain ⟨hord_n1, hcoeff_n1⟩ :=
    expShiftCoeff_order_and_coeff hr μ (n + 1) j.val (by have := j.isLt; omega)
  have hord_a' : (m : WithTop ℤ) ≤ (a' j).orderTop := le_orderTop_sub hord_sum hord_n1
  refine le_orderTop_add_one_of_coeff_eq_zero hord_a' ?_
  simp only [a', HahnSeries.coeff_sub, coeff_sum_laurent']
  rw [hcoeff_n1]
  have hterm : ∀ k : Fin (n + 1),
      (a k * expShiftCoeff r μ k.val j.val).coeff m =
        (a k).coeff (-(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ)) *
          ((k.val.choose j.val : ℂ) * μ ^ (k.val - j.val)) := by
    intro k
    by_cases hjk : j.val ≤ k.val
    · obtain ⟨hord_kj, hcoeff_kj⟩ := expShiftCoeff_order_and_coeff hr μ k.val j.val hjk
      have hexp : m = -(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) +
          -(r : ℤ) * ((k.val - j.val : ℕ) : ℤ) := by
        have hk : k.val ≤ n + 1 := by have := k.isLt; omega
        have hj : j.val ≤ n + 1 := by have := j.isLt; omega
        simp only [m]; zify [hk, hj, hjk]; ring
      rw [hexp, coeff_mul_add_of_le_orderTop (ha k) hord_kj, hcoeff_kj]
    · rw [expShiftCoeff_eq_zero_of_lt r μ k.val j.val (by omega), mul_zero,
        HahnSeries.coeff_zero, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  let c : Fin (n + 1) → ℂ := fun k ↦ (a k).coeff (-(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ))
  rw [charpoly_diffCompanion] at hchar
  have hcomp := congrArg (fun p : Polynomial ℂ ↦ (p.comp (Polynomial.X +
    Polynomial.C μ)).coeff j.val)
    hchar
  have hrhs : (((Polynomial.X - Polynomial.C μ) ^ (n + 1)).comp
      (Polynomial.X + Polynomial.C μ)).coeff j.val = 0 := by
    rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_sub_cancel_right, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (by have := j.isLt; omega)]
  have hpow_coeff : ∀ (d : ℕ), ((Polynomial.X + Polynomial.C μ) ^ d).coeff j.val =
      if j.val ≤ d then (d.choose j.val : ℂ) * μ ^ (d - j.val) else 0 := fun d ↦ by
    simpa [sub_neg_eq_add] using coeff_X_sub_C_pow (-μ) d j.val
  have hsum_coeff : (∑ k : Fin (n + 1), (Polynomial.C (c k) * Polynomial.X ^ k.val).comp
      (Polynomial.X + Polynomial.C μ)).coeff j.val =
      ∑ k : Fin (n + 1), c k * ((k.val.choose j.val : ℂ) * μ ^ (k.val - j.val)) := by
    change Polynomial.lcoeff ℂ j.val _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul, hpow_coeff k.val]
    split_ifs with hjk
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hrhs, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sum_comp,
    Polynomial.coeff_sub, hpow_coeff (n + 1),
    ite_eq_left_iff.mpr (by have := j.isLt; omega), hsum_coeff] at hcomp
  exact sub_eq_zero.mpr (sub_eq_zero.mp hcomp).symm

/-! ### 4. Katz slope and the Formal Hukuhara–Turrittin–Levelt Theorem -/

private noncomputable def katzSlope {n : ℕ} (a : Fin (n + 1) → LaurentSeries ℂ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (n + 1) ↦
    max 0 ((-(a k).order : ℚ) / ((n + 1 - k.val : ℕ) : ℚ))

private lemma orderTop_ge_of_katzSlope_le_div {n r : ℕ} {q : ℕ+}
    {a : Fin (n + 1) → LaurentSeries ℂ}
    (hs : katzSlope a ≤ (r : ℚ) / (q : ℚ)) (k : Fin (n + 1)) :
    ((-(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      (LaurentSeries.expand ℂ q (a k)).orderTop := by
  by_cases hak : a k = 0
  · simp [hak]
  · have hle : (-(a k).order : ℚ) / ((n + 1 - k.val : ℕ) : ℚ) ≤ (r : ℚ) / (q : ℚ) := by
      have h1 := Finset.le_sup' (f := fun j : Fin (n + 1) ↦
        max 0 ((-(a j).order : ℚ) / ((n + 1 - j.val : ℕ) : ℚ))) (Finset.mem_univ k)
      exact le_trans (le_max_right _ _) (le_trans h1 hs)
    have hden_pos : (0 : ℚ) < ((n + 1 - k.val : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < n + 1 - k.val by have := k.isLt; omega)
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast q.pos
    rw [div_le_div_iff₀ hden_pos hq_pos] at hle
    have hint : -(a k).order * (q : ℤ) ≤ (r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) := by
      exact_mod_cast hle
    have hexp_ne : LaurentSeries.expand ℂ q (a k) ≠ 0 :=
      fun h0 ↦ hak (LaurentSeries.expand_injective q (by simpa using h0))
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hexp_ne, LaurentSeries.order_expand,
      WithTop.coe_le_coe]
    linarith

private lemma orderTop_ge_of_katzSlope_le {n r : ℕ} {a : Fin (n + 1) → LaurentSeries ℂ}
    (hs : katzSlope a ≤ (r : ℚ)) (k : Fin (n + 1)) :
    ((-(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (a k).orderTop := by
  have h := orderTop_ge_of_katzSlope_le_div (q := 1) (by simpa using hs) k
  simpa [LaurentSeries.expand_one] using h

private lemma exists_coeff_ne_zero_of_katzSlope_eq_div {n r : ℕ} {q : ℕ+}
    {a : Fin (n + 1) → LaurentSeries ℂ} (hpos : 0 < katzSlope a)
    (hs : katzSlope a = (r : ℚ) / (q : ℚ)) :
    ∃ k : Fin (n + 1),
      (LaurentSeries.expand ℂ q (a k)).coeff (-(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ)) ≠ 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin (n + 1) ↦
    max 0 ((-(a k).order : ℚ) / ((n + 1 - k.val : ℕ) : ℚ)))
  change katzSlope a = _ at hk
  have hak : a k ≠ 0 := by
    intro h0
    simp only [h0, HahnSeries.order_zero, neg_zero, Int.cast_zero, zero_div, max_self] at hk
    linarith [hpos, hk]
  have hdiv_eq : (-(a k).order : ℚ) / ((n + 1 - k.val : ℕ) : ℚ) = (r : ℚ) / (q : ℚ) := by
    have hpos' : 0 < max 0 ((-(a k).order : ℚ) / ((n + 1 - k.val : ℕ) : ℚ)) := by
      linarith [hpos, hk]
    have hpos'' : 0 < (-(a k).order : ℚ) / ((n + 1 - k.val : ℕ) : ℚ) := by
      by_contra hle
      push Not at hle
      rw [max_eq_left hle] at hpos'
      exact lt_irrefl _ hpos'
    rw [max_eq_right (le_of_lt hpos'')] at hk
    linarith [hk, hs]
  have hden_pos : (0 : ℚ) < ((n + 1 - k.val : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < n + 1 - k.val by have := k.isLt; omega)
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast q.pos
  rw [div_eq_div_iff (ne_of_gt hden_pos) (ne_of_gt hq_pos)] at hdiv_eq
  have hint : -(a k).order * (q : ℤ) = (r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) := by
    exact_mod_cast hdiv_eq
  have hexp_ne : LaurentSeries.expand ℂ q (a k) ≠ 0 :=
    fun h0 ↦ hak (LaurentSeries.expand_injective q (by simpa using h0))
  refine ⟨k, ?_⟩
  have hord_eq : (LaurentSeries.expand ℂ q (a k)).order =
      -(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) := by
    rw [LaurentSeries.order_expand]; linarith
  rw [← hord_eq, ← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.mpr hexp_ne

private lemma katzSlope_lt_of_orderTop_ge_add_one {n r : ℕ} (hr : 1 ≤ r)
    {a : Fin (n + 1) → LaurentSeries ℂ}
    (ha : ∀ j : Fin (n + 1),
      ((-(r : ℤ) * ((n + 1 - j.val : ℕ) : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ (a j).orderTop) :
    katzSlope a < (r : ℚ) := by
  rw [katzSlope, Finset.sup'_lt_iff]
  intro j _
  by_cases haj : a j = 0
  · simp only [haj, HahnSeries.order_zero, neg_zero, Int.cast_zero, zero_div, max_self]
    exact_mod_cast (show 0 < r by omega)
  · rw [max_lt_iff]
    refine ⟨by exact_mod_cast (show 0 < r by omega), ?_⟩
    have hord := ha j
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero haj, WithTop.coe_le_coe] at hord
    have hden_pos : (0 : ℚ) < ((n + 1 - j.val : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < n + 1 - j.val by have := j.isLt; omega)
    rw [div_lt_iff₀ hden_pos]
    have hint : -(a j).order < (r : ℤ) * ((n + 1 - j.val : ℕ) : ℤ) := by linarith
    exact_mod_cast hint

/-- **Formal Hukuhara–Turrittin–Levelt Theorem**: every `N × N` linear Euler differential system
`θ Y = B Y` over `LaurentSeries ℂ` admits a homogeneous fundamental solution matrix `(Q, V)` in
`HahnSeries.NilssonExpRing`. -/
theorem exists_homog_fundamental_euler :
    ∀ {N : ℕ} (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)),
      ∃ (Q : Fin N → HahnSeries.IrregPoly)
        (V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing),
        IsHomogFundamentalEuler B Q V := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N hIH =>
    cases N with
    | zero =>
      intro B
      refine ⟨Fin.elim0, Matrix.of Fin.elim0, ?_⟩
      rw [isHomogFundamentalEuler_iff_shiftedEulerOp]
      exact ⟨by simp, fun i ↦ Fin.elim0 i⟩
    | succ n =>
      have hSplit : ∀ {r : ℕ} (hr : 1 ≤ r) (a : Fin (n + 1) → LaurentSeries ℂ)
          (ha : ∀ k : Fin (n + 1),
            ((-(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (a k).orderTop)
          {p₁ p₂ : Polynomial ℂ} (hp₁ : p₁.Monic) (hp₂ : p₂.Monic)
          (hcop : IsCoprime p₁ p₂) (hp₁_deg : 1 ≤ p₁.natDegree) (hp₂_deg : 1 ≤ p₂.natDegree)
          (hchar : (Derivation.diffCompanion (fun j : Fin (n + 1) ↦
            (a j).coeff (-(r : ℤ) * ((n + 1 - j.val : ℕ) : ℤ)))).charpoly = p₁ * p₂),
          ∃ Q V, IsHomogFundamentalEuler (Derivation.diffCompanion a) Q V := by
        intro r hr a ha p₁ p₂ hp₁ hp₂ hcop hp₁_deg hp₂_deg hchar
        obtain ⟨D, B_sh, hD_unit, hD_eq, hBsh_ord, hBsh_lead⟩ :=
          exists_shearing_gauge_diffCompanion hr a ha
        have hBsh_char : (B_sh.map (fun f ↦ f.coeff (-(r : ℤ)))).charpoly = p₁ * p₂ := by
          rw [hBsh_lead, hchar]
        obtain ⟨e, P, B₁, B₂, hP_unit, hP_eq⟩ :=
          exists_splitting_gauge_of_coprime_charpoly hr B_sh
            (fun i j ↦ by simpa using hBsh_ord i j) hp₁ hp₂ hcop hBsh_char
        have hdeg_sum : p₁.natDegree + p₂.natDegree = n + 1 := by
          have h := congrArg Polynomial.natDegree hBsh_char
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
            Polynomial.natDegree_mul hp₁.ne_zero hp₂.ne_zero] at h
          exact h.symm
        obtain ⟨Q₁, V₁, h₁⟩ := hIH p₁.natDegree (by omega) B₁
        obtain ⟨Q₂, V₂, h₂⟩ := hIH p₂.natDegree (by omega) B₂
        exact ⟨_, _, isHomogFundamentalEuler_of_gaugeEquiv hD_unit hD_eq
          (isHomogFundamentalEuler_of_gaugeEquiv hP_unit hP_eq
            (isHomogFundamentalEuler_fromBlocks_reindex e h₁ h₂))⟩
      have hRamSplit : ∀ (a : Fin (n + 1) → LaurentSeries ℂ),
          0 < katzSlope a → 2 ≤ (katzSlope a).den →
          ∃ Q V, IsHomogFundamentalEuler (Derivation.diffCompanion a) Q V := by
        intro a hpos hden
        set s := katzSlope a
        let q : ℕ+ := ⟨s.den, s.pos⟩
        let r : ℕ := s.num.toNat
        have hnum_pos : 0 < s.num := Rat.num_pos.mpr hpos
        have hr_pos : 1 ≤ r := by omega
        have hs_eq : s = (r : ℚ) / (q : ℚ) := by
          have hcast : (r : ℤ) = s.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
          rw [← Rat.num_div_den s]; simp [q, ← hcast]
        let a_ram : Fin (n + 1) → LaurentSeries ℂ :=
          fun j ↦ ((q : ℂ) ^ (n + 1 - j.val)) • LaurentSeries.expand ℂ q (a j)
        have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
        have ha_ram_ord : ∀ k : Fin (n + 1),
            ((-(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (a_ram k).orderTop := by
          intro k
          have hord := orderTop_ge_of_katzSlope_le_div (le_of_eq hs_eq) k
          rw [le_orderTop_iff_coeff_eq_zero] at hord ⊢
          intro m hm
          simp only [a_ram, HahnSeries.coeff_smul, smul_eq_mul, hord m hm, mul_zero]
        have hlast_zero : (a_ram (Fin.last n)).coeff
            (-(r : ℤ) * ((n + 1 - (Fin.last n).val : ℕ) : ℤ)) = 0 := by
          simp only [a_ram, Fin.val_last, Nat.add_sub_cancel_left, pow_one, Nat.cast_one, mul_one,
            HahnSeries.coeff_smul, smul_eq_mul]
          have hndvd : ¬ ((q : ℤ) ∣ -(r : ℤ)) := by
            intro hdvd
            have hdvd_nat : q.val ∣ r := Int.ofNat_dvd.mp (dvd_neg.mp hdvd)
            have hcop : Nat.Coprime r q.val := by
              have hred := s.reduced
              have hnat : s.num.natAbs = r := by omega
              rwa [hnat] at hred
            have h1 : q.val ∣ 1 := by
              rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hdvd_nat dvd_rfl
            have hle : q.val ≤ 1 := Nat.le_of_dvd one_pos h1
            exact absurd hle (by change ¬ s.den ≤ 1; omega)
          rw [LaurentSeries.coeff_expand_of_not_dvd q (a (Fin.last n)) hndvd, mul_zero]
        have hne_coeff : ∃ k : Fin (n + 1),
            (a_ram k).coeff (-(r : ℤ) * ((n + 1 - k.val : ℕ) : ℤ)) ≠ 0 := by
          obtain ⟨k, hk⟩ := exists_coeff_ne_zero_of_katzSlope_eq_div hpos hs_eq
          refine ⟨k, ?_⟩
          simp only [a_ram, HahnSeries.coeff_smul, smul_eq_mul]
          exact mul_ne_zero (pow_ne_zero _ hq0) hk
        obtain ⟨p₁, p₂, hp₁, hp₂, hcop, hp₁_deg, hp₂_deg, hchar⟩ :=
          exists_coprime_mul_of_last_eq_zero hlast_zero hne_coeff
        obtain ⟨Q_r, V_r, h_r⟩ :=
          hSplit hr_pos a_ram ha_ram_ord hp₁ hp₂ hcop hp₁_deg hp₂_deg hchar
        obtain ⟨S, hS_unit, hS_eq⟩ := exists_ramify_gauge_diffCompanion q a
        exact ⟨_, _, isHomogFundamentalEuler_of_ramify q
          (isHomogFundamentalEuler_of_gaugeEquiv hS_unit hS_eq h_r)⟩
      have hCompanion : ∀ (M : ℕ) (a : Fin (n + 1) → LaurentSeries ℂ),
          katzSlope a ≤ (M : ℚ) →
          ∃ Q V, IsHomogFundamentalEuler (Derivation.diffCompanion a) Q V := by
        intro M
        induction M with
        | zero =>
          intro a ha0
          have hF : IsFuchsian (Derivation.diffCompanion a) := by
            rw [isFuchsian_iff]
            intro i j
            by_cases hi : i.val + 1 < n + 1
            · rw [Derivation.diffCompanion_apply_of_lt a j hi]
              split_ifs
              · simp [HahnSeries.orderTop_one]
              · simp
            · rw [Derivation.diffCompanion_apply_of_not_lt a j hi]
              simpa using orderTop_ge_of_katzSlope_le ha0 j
          obtain ⟨V, hV⟩ := exists_homog_fundamental_fuchsian (Derivation.diffCompanion a) hF
          exact ⟨0, V, hV⟩
        | succ p hIH_M =>
          intro a haM
          by_cases hle : katzSlope a ≤ (p : ℚ)
          · exact hIH_M a hle
          · push Not at hle
            have hpos : 0 < katzSlope a := lt_of_le_of_lt (Nat.cast_nonneg p) hle
            by_cases hden : 2 ≤ (katzSlope a).den
            · exact hRamSplit a hpos hden
            · have hden1 : (katzSlope a).den = 1 := by have := (katzSlope a).pos; omega
              have hs_eq_int : katzSlope a = ((katzSlope a).num : ℚ) := by
                rw [← Rat.num_div_den (katzSlope a), hden1]; simp
              have hnum_gt : (p : ℤ) < (katzSlope a).num := by
                rw [hs_eq_int] at hle; exact_mod_cast hle
              have hnum_le : (katzSlope a).num ≤ (p + 1 : ℤ) := by
                rw [hs_eq_int] at haM; exact_mod_cast haM
              have hs_eq : katzSlope a = ((p + 1 : ℕ) : ℚ) := by
                rw [hs_eq_int, show (katzSlope a).num = (p + 1 : ℤ) by omega]; push_cast; rfl
              have hr : 1 ≤ p + 1 := Nat.succ_pos p
              have ha_ord : ∀ k : Fin (n + 1),
                  ((-((p + 1 : ℕ) : ℤ) * ((n + 1 - k.val : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
                    (a k).orderTop :=
                orderTop_ge_of_katzSlope_le (le_of_eq hs_eq)
              let c : Fin (n + 1) → ℂ := fun j ↦
                (a j).coeff (-((p + 1 : ℕ) : ℤ) * ((n + 1 - j.val : ℕ) : ℤ))
              have hmon : (Derivation.diffCompanion c).charpoly.Monic := Matrix.charpoly_monic _
              have hdeg : (Derivation.diffCompanion c).charpoly.natDegree = n + 1 := by
                rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
              rcases eq_X_sub_C_pow_or_exists_coprime_mul hmon hdeg with ⟨μ, hμ⟩ | hfac
              · obtain ⟨U, a', hU_unit, hU_eq, ha'_ord⟩ :=
                  exists_expShift_gauge_diffCompanion hr μ a ha_ord hμ
                have hs'_lt : katzSlope a' < ((p + 1 : ℕ) : ℚ) :=
                  katzSlope_lt_of_orderTop_ge_add_one hr ha'_ord
                have ha'_sol : ∃ Q V,
                  IsHomogFundamentalEuler (Derivation.diffCompanion a') Q V := by
                  by_cases hle' : katzSlope a' ≤ (p : ℚ)
                  · exact hIH_M a' hle'
                  · push Not at hle'
                    have hpos' : 0 < katzSlope a' := lt_of_le_of_lt (Nat.cast_nonneg p) hle'
                    have hden' : 2 ≤ (katzSlope a').den := by
                      by_contra hlt2
                      have hd1 : (katzSlope a').den = 1 := by have := (katzSlope a').pos; omega
                      have heq_int : katzSlope a' = ((katzSlope a').num : ℚ) := by
                        rw [← Rat.num_div_den (katzSlope a'), hd1]; simp
                      have h1 : (p : ℤ) < (katzSlope a').num := by
                        rw [heq_int] at hle'; exact_mod_cast hle'
                      have h2 : (katzSlope a').num < (p + 1 : ℤ) := by
                        rw [heq_int] at hs'_lt; exact_mod_cast hs'_lt
                      omega
                    exact hRamSplit a' hpos' hden'
                obtain ⟨Q', V', hV'⟩ := ha'_sol
                exact ⟨_, _, isHomogFundamentalEuler_expShift hr μ
                  (isHomogFundamentalEuler_of_gaugeEquiv_fwd hU_unit hU_eq hV')⟩
              · obtain ⟨p₁, p₂, hp₁, hp₂, hcop, hp₁_deg, hp₂_deg, hchar⟩ := hfac
                exact hSplit hr a ha_ord hp₁ hp₂ hcop hp₁_deg hp₂_deg hchar
      intro B
      have : CharZero (LaurentSeries ℂ) := Algebra.charZero_of_charZero ℂ (LaurentSeries ℂ)
      let t : LaurentSeries ℂ := HahnSeries.single (1 : ℤ) (1 : ℂ)
      have ht : TauCeti.laurentSeriesAlgebraDerivation ℂ t = 1 := by
        rw [TauCeti.laurentSeriesAlgebraDerivation_apply]
        ext k
        rw [LaurentSeries.coeff_derivative]
        by_cases hk : k = 0
        · subst hk; simp [t]
        · have hne : k + 1 ≠ 1 := by omega
          simp [t, HahnSeries.coeff_single_of_ne hne, HahnSeries.coeff_one, hk]
      have ht0 : t ≠ 0 := fun h0 ↦ by
        have := congrArg (fun f : LaurentSeries ℂ ↦ f.coeff 1) h0
        simp [t] at this
      let D_alg := t • TauCeti.laurentSeriesAlgebraDerivation ℂ
      have hD_alg : ∀ f : LaurentSeries ℂ,
          D_alg f = t * TauCeti.laurentSeriesAlgebraDerivation ℂ f := fun f ↦ by
        simp [D_alg]
      obtain ⟨P, a, hP_unit, hP_eq⟩ :=
        Derivation.exists_gaugeEquiv_diffCompanion_euler
          (TauCeti.laurentSeriesAlgebraDerivation ℂ) D_alg t ht ht0 hD_alg B
      have hP_eq' : P.map eulerDerivLaurent + P * B = Derivation.diffCompanion a * P := by
        have hmap : P.map D_alg = P.map eulerDerivLaurent :=
          Matrix.ext fun i j ↦ by
            simp only [Matrix.map_apply, D_alg, smul_apply, smul_eq_mul,
              TauCeti.laurentSeriesAlgebraDerivation_apply, eulerDerivLaurent_apply, t]
        rwa [hmap] at hP_eq
      obtain ⟨Q, V, hV⟩ := hCompanion ⌈katzSlope a⌉₊ a (Nat.le_ceil _)
      exact ⟨Q, P⁻¹.map HahnSeries.laurentToNilsson * V,
        isHomogFundamentalEuler_of_gaugeEquiv hP_unit hP_eq' hV⟩

/-! ### 5. Basis of homogeneous solutions for monic scalar Euler operators -/

/-- Every monic `(n + 1)`-th order scalar Euler differential operator over `LaurentSeries ℂ`
admits `n + 1` `ℂ`-linearly independent homogeneous solutions in `HahnSeries.NilssonExpRing`. -/
theorem exists_homog_basis_scalarDiffOp_euler {n : ℕ}
    (a : Fin (n + 1) → LaurentSeries ℂ) :
    ∃ (Q : Fin (n + 1) → HahnSeries.IrregPoly)
      (g : Fin (n + 1) → HahnSeries.NilssonRing),
      LinearIndependent ℂ
        (fun j : Fin (n + 1) ↦ AddMonoidAlgebra.single (Q j) (g j)) ∧
      ∀ j : Fin (n + 1),
        AddMonoidAlgebra.single (Q j) (g j) ∈
          LinearMap.ker (HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a)) := by
  obtain ⟨Q, V, hV⟩ := exists_homog_fundamental_euler (Derivation.diffCompanion a)
  rw [isHomogFundamentalEuler_def] at hV
  have hmap : (Derivation.diffCompanion a).map HahnSeries.laurentToExp =
      Derivation.diffCompanion (HahnSeries.laurentToExp ∘ a) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply]
    by_cases hi : i.val + 1 < n + 1
    · rw [Derivation.diffCompanion_apply_of_lt a j hi,
        Derivation.diffCompanion_apply_of_lt _ j hi]
      split_ifs <;> simp [AddMonoidAlgebra.one_def]
    · rw [Derivation.diffCompanion_apply_of_not_lt a j hi,
        Derivation.diffCompanion_apply_of_not_lt _ j hi]
      rfl
  let g : Fin (n + 1) → HahnSeries.NilssonRing := fun j ↦ V 0 j
  have hsol : ∀ j : Fin (n + 1),
      HahnSeries.eulerDerivExp.IsVecSolution
        (Derivation.diffCompanion (HahnSeries.laurentToExp ∘ a))
        (fun i ↦ AddMonoidAlgebra.single (Q j) (V i j)) := fun j ↦ by
    rw [← hmap]; exact hV.2 j
  have hker : ∀ j : Fin (n + 1),
      AddMonoidAlgebra.single (Q j) (g j) ∈
        LinearMap.ker (HahnSeries.eulerDerivExp.scalarDiffOp (HahnSeries.laurentToExp ∘ a)) :=
    fun j ↦ HahnSeries.eulerDerivExp.eval_zero_mem_ker_scalarDiffOp
      ⟨fun i ↦ AddMonoidAlgebra.single (Q j) (V i j), hsol j⟩
  have hV_eq : V = Matrix.of fun i j : Fin (n + 1) ↦
      (HahnSeries.shiftedEulerOp (Q j))^[i.val] (g j) := by
    refine Matrix.ext fun i j ↦ ?_
    have hi := Derivation.apply_eq_iterate_of_isVecSolution_diffCompanion
      HahnSeries.eulerDerivExp (hsol j) i
    rw [HahnSeries.eulerDerivExp_iterate_single] at hi
    exact AddMonoidAlgebra.single_right_injective hi
  have hwr : HahnSeries.eulerDerivExp.wronskian
      (fun j : Fin (n + 1) ↦ AddMonoidAlgebra.single (Q j) (g j)) ∈
      nonZeroDivisors HahnSeries.NilssonExpRing := by
    rw [HahnSeries.wronskian_eulerDerivExp_homog, ← hV_eq]
    exact TauCeti.AddMonoidAlgebra.single_mem_nonZeroDivisors_iff.mpr
      (mem_nonZeroDivisors_of_ne_zero hV.1)
  exact ⟨Q, g,
    Derivation.linearIndependent_of_wronskian_mem_nonZeroDivisors HahnSeries.eulerDerivExp hwr,
    hker⟩

end PaperLib.LaurentSeries
