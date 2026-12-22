/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.CompactRealForm
public import PaperLib.Algebra.Lie.RelativeCohomology
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan

import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Lie.AlternatingMap
import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# Relative Cohomology of Symmetric Lie Pairs

This module proves Cartan's vanishing theorem for the relative Chevalley--Eilenberg
differential of a symmetric Lie pair `(𝔤, 𝔨)` with trivial coefficients under standard Lean
axioms, and constructs concrete witnesses for compact and complex rank-one symmetric pairs:

1. **Symmetric-pair vanishing**: Given a symmetric decomposition `(𝔨, 𝔭)` of a Lie algebra `𝔤`
   over a commutative ring `R` and a trivial `𝔤`-module `M`, every `𝔨`-basic alternating
   cochain in `C^n(𝔤, 𝔨; M)` has vanishing relative differential `d ω = 0`. Consequently, the
   relative cohomology `H^n(𝔤, 𝔨; M)` is canonically `R`-linearly equivalent to `C^n(𝔤, 𝔨; M)`
   in every degree `n`.
2. **Compact witness `(sl₂(ℂ), su(2))`**: Applying symmetric-pair vanishing to the
   conjugate-linear Cartan involution `A ↦ -Aᴴ` yields `d = 0` and
   `H^n(sl₂(ℂ), su(2); ℂ) ≃ₗ[ℝ] C^n(sl₂(ℂ), su(2); ℂ)`.
3. **Complex Cartan witness `(sl₂(ℂ), 𝔥)` and non-triviality in degree `2`**: Conjugation by
   `diag(1, -1)` is an involutive `ℂ`-Lie automorphism of `sl₂(ℂ)` whose fixed subalgebra is
   `TauCeti.slTwoDiagonalCartan ℂ`, giving `d = 0` and
   `H^n(sl₂(ℂ), 𝔥; ℂ) ≃ₗ[ℂ] C^n(sl₂(ℂ), 𝔥; ℂ)`. The basic `2`-cochain
   `(X, Y) ↦ X₀₁ Y₁₀ - Y₀₁ X₁₀` is nonzero on `(E₀₁, E₁₀)`, proving `H²(sl₂(ℂ), 𝔥; ℂ)` is
   nontrivial.

## Main definitions

* `PaperLib.Algebra.Lie.SymmetricPairCohomology.symmetricCohomologyEquivCochain`:
  canonical `R`-linear isomorphism `H^n(𝔤, 𝔨; M) ≃ₗ[R] C^n(𝔤, 𝔨; M)` for a symmetric pair.
* `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCompactCohomologyEquivCochain`:
  canonical `ℝ`-linear isomorphism `H^n(sl₂(ℂ), su(2); ℂ) ≃ₗ[ℝ] C^n(sl₂(ℂ), su(2); ℂ)`.
* `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution`:
  involutive `ℂ`-Lie algebra automorphism `A ↦ diag(1, -1) * A * diag(1, -1)` of `sl₂(ℂ)`.
* `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanCohomologyEquivCochain`:
  canonical `ℂ`-linear isomorphism `H^n(sl₂(ℂ), 𝔥; ℂ) ≃ₗ[ℂ] C^n(sl₂(ℂ), 𝔥; ℂ)`.
* `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanTwoCochain`:
  nonzero `𝔥`-basic `2`-cochain `(X, Y) ↦ X₀₁ Y₁₀ - Y₀₁ X₁₀` on `sl₂(ℂ)`.

## Main results

* `PaperLib.Algebra.Lie.SymmetricPairCohomology.d_eq_zero_of_isSymmetricDecomposition`,
  `PaperLib.Algebra.Lie.SymmetricPairCohomology.symmetricCohomologyEquivCochain_homologyPi`
* `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCompact_d_eq_zero`,
  `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCompactCohomologyEquivCochain_homologyPi`
* `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution_apply_val`,
  `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanInvolution_symm`,
  `PaperLib.Algebra.Lie.SymmetricPairCohomology.isInvolutive_slTwoCartanInvolution`,
  `PaperLib.Algebra.Lie.SymmetricPairCohomology.fixedSubalgebra_slTwoCartanInvolution`,
  `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartan_isSymmetricDecomposition`,
  `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartan_d_eq_zero`,
  `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanCohomologyEquivCochain_homologyPi`
* `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanTwoCochain_apply`,
  `PaperLib.Algebra.Lie.SymmetricPairCohomology.slTwoCartanTwoCochain_ne_zero`,
  `PaperLib.Algebra.Lie.SymmetricPairCohomology.nontrivial_slTwoCartan_cohomology_two`

## References

* C. Chevalley and S. Eilenberg, *Cohomology theory of Lie groups and Lie algebras*,
  Trans. Amer. Math. Soc. **63** (1948), 85–124, `doi:10.2307/1990637`.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*,
  Graduate Studies in Mathematics, vol. 34, AMS, Providence, RI, 2001, `doi:10.1090/gsm/034`.
* A. W. Knapp, *Lie Groups Beyond an Introduction*,
  Progress in Mathematics, vol. 140, Birkhäuser, Boston, MA, 1996,
  `doi:10.1007/978-1-4757-2453-0`.
* C. A. Weibel, *An Introduction to Homological Algebra*,
  Cambridge Studies in Advanced Mathematics, vol. 38, Cambridge University Press, 1994,
  `doi:10.1017/cbo9781139644136`.
* Kieran Calvert, Karmen Grizelj, Andrey Krutov, Pavle Pandžić, *Clifford algebras and
  Littlewood-Richardson coefficients*, arXiv:2411.11663 (2024) (source licensed under CC BY
  4.0).
-/

public section

open CategoryTheory LieAlgebra LieModule.RelativeCohomology

namespace PaperLib.Algebra.Lie.SymmetricPairCohomology

/-! ### 1. Cartan's symmetric-pair vanishing theorem -/

section SymmetricPairVanishing

private lemma alternatingMap_eq_zero_of_isCompl_of_forall_mem
    {R 𝔤 M : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤]
    {𝔨 : LieSubalgebra R 𝔤} {𝔭 : Submodule R 𝔤} (hcomp : IsCompl 𝔨.toSubmodule 𝔭)
    [AddCommGroup M] [Module R M] {m : ℕ} (f : 𝔤 [⋀^Fin (m + 1)]→ₗ[R] M)
    (hf : ∀ x ∈ 𝔨, f.curryLeft x = 0)
    (hP : ∀ v : Fin (m + 1) → 𝔤, (∀ i, v i ∈ 𝔭) → f v = 0) : f = 0 := by
  have hstep : ∀ s ≤ m + 1, ∀ (v : Fin (m + 1) → 𝔤),
      (∀ i : Fin (m + 1), s ≤ (i : ℕ) → v i ∈ 𝔭) → f v = 0 := by
    intro s hs
    induction s with
    | zero =>
      intro v hv
      exact hP v fun i ↦ hv i (Nat.zero_le _)
    | succ s ih =>
      intro v hv
      let j : Fin (m + 1) := ⟨s, by omega⟩
      obtain ⟨k, p, hkp, -⟩ := Submodule.existsUnique_add_of_isCompl hcomp (v j)
      have hv_eq : v = Function.update v j ((k : 𝔤) + (p : 𝔤)) := by
        ext i
        rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self, hkp]
        · rw [Function.update_of_ne hij]
      have hk : f (Function.update v j (k : 𝔤)) = 0 :=
        AlternatingMap.map_eq_zero_of_curryLeft_eq_zero (hf k k.property)
          (Function.update_self j (k : 𝔤) v)
      have hp : f (Function.update v j (p : 𝔤)) = 0 := by
        refine ih (Nat.le_of_succ_le hs) (Function.update v j (p : 𝔤)) fun i hi ↦ ?_
        rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self]; exact p.property
        · rw [Function.update_of_ne hij]
          refine hv i ?_
          have hne : (i : ℕ) ≠ s := fun h ↦ hij (Fin.ext h)
          omega
      rw [hv_eq, f.map_update_add, hk, hp, zero_add]
  ext v
  exact hstep (m + 1) le_rfl v fun i hi ↦ absurd i.isLt (not_lt.mpr hi)

/-- Cartan's vanishing theorem for the relative differential of a symmetric pair: if `(𝔨, 𝔭)` is
a symmetric decomposition of `𝔤` and `M` is a trivial `𝔤`-module, then the relative
Chevalley--Eilenberg differential `d` vanishes identically on `C^n(𝔤, 𝔨; M)`. -/
theorem d_eq_zero_of_isSymmetricDecomposition
    {R 𝔤 M : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤]
    {𝔨 : LieSubalgebra R 𝔤} {𝔭 : Submodule R 𝔤} (h : IsSymmetricDecomposition 𝔨 𝔭)
    [AddCommGroup M] [Module R M] [LieRingModule 𝔤 M] [LieModule R 𝔤 M] [LieModule.IsTrivial 𝔤 M]
    (n : ℕ) (ω : cochain R 𝔤 𝔨 M n) : d R 𝔤 𝔨 M n ω = 0 := by
  cases n with
  | zero =>
    apply Subtype.ext
    ext v
    rw [ZeroMemClass.coe_zero, coe_d, TauCeti.LieModule.Cohomology.d_zero_apply,
      _root_.trivial_lie_zero]
    rfl
  | succ m =>
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, coe_d]
    refine alternatingMap_eq_zero_of_isCompl_of_forall_mem h.isCompl _
      ((mem_cochain_succ_iff R 𝔤 𝔨 M _).mp (d_mem_cochain ω.property)).1 fun w hw ↦ ?_
    rw [TauCeti.LieModule.Cohomology.d_succ_apply]
    have h1 : ∀ i : Fin (m + 2),
        (-1 : ℤ) ^ (i : ℕ) • ⁅w i, ω.val (i.removeNth w)⁆ = 0 := fun i ↦ by
      rw [_root_.trivial_lie_zero, smul_zero]
    have h2 : ∀ (i : Fin (m + 1)) (j : Fin (m + 1)),
        (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          ω.val (Matrix.vecCons ⁅w i.castSucc, w j.succ⁆
            (j.removeNth (i.castSucc.removeNth w))) = 0 := fun i j ↦ by
      have hbr : ⁅w i.castSucc, w j.succ⁆ ∈ 𝔨 :=
        h.lie_mem_left (hw i.castSucc) (hw j.succ)
      have hcur : ω.val.curryLeft ⁅w i.castSucc, w j.succ⁆ = 0 :=
        ((mem_cochain_succ_iff R 𝔤 𝔨 M _).mp ω.property).1 _ hbr
      rw [AlternatingMap.map_eq_zero_of_curryLeft_eq_zero hcur (j := 0) rfl, smul_zero]
    simp [h1, h2]

private lemma cochainComplex_d_succ_eq_zero
    {R 𝔤 M : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤]
    {𝔨 : LieSubalgebra R 𝔤} {𝔭 : Submodule R 𝔤} (h : IsSymmetricDecomposition 𝔨 𝔭)
    [AddCommGroup M] [Module R M] [LieRingModule 𝔤 M] [LieModule R 𝔤 M] [LieModule.IsTrivial 𝔤 M]
    (k : ℕ) : (cochainComplex R 𝔤 𝔨 M).d k (k + 1) = 0 := by
  have hd_zero : d R 𝔤 𝔨 M k = 0 :=
    LinearMap.ext (d_eq_zero_of_isSymmetricDecomposition h k)
  rw [cochainComplex_d_succ, hd_zero]
  ext
  rfl

private lemma cochainComplex_d_prev_eq_zero
    {R 𝔤 M : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤]
    {𝔨 : LieSubalgebra R 𝔤} {𝔭 : Submodule R 𝔤} (h : IsSymmetricDecomposition 𝔨 𝔭)
    [AddCommGroup M] [Module R M] [LieRingModule 𝔤 M] [LieModule R 𝔤 M] [LieModule.IsTrivial 𝔤 M]
    (n : ℕ) : (cochainComplex R 𝔤 𝔨 M).d ((ComplexShape.up ℕ).prev n) n = 0 := by
  cases n with
  | zero => exact (cochainComplex R 𝔤 𝔨 M).shape _ _ (by simp)
  | succ m =>
    rw [(ComplexShape.up ℕ).prev_eq' (i := m + 1) (j := m) rfl]
    exact cochainComplex_d_succ_eq_zero h m

/-- Because the relative differential vanishes identically for a symmetric decomposition `(𝔨, 𝔭)`
with trivial coefficients `M`, relative cohomology `H^n(𝔤, 𝔨; M)` is canonically `R`-linearly
equivalent to the relative cochain module `C^n(𝔤, 𝔨; M)` in every degree `n`. -/
noncomputable def symmetricCohomologyEquivCochain
    {R 𝔤 M : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤]
    {𝔨 : LieSubalgebra R 𝔤} {𝔭 : Submodule R 𝔤} (h : IsSymmetricDecomposition 𝔨 𝔭)
    [AddCommGroup M] [Module R M] [LieRingModule 𝔤 M] [LieModule R 𝔤 M] [LieModule.IsTrivial 𝔤 M]
    (n : ℕ) : cohomology R 𝔤 𝔨 M n ≃ₗ[R] cochain R 𝔤 𝔨 M n :=
  (((cochainComplex R 𝔤 𝔨 M).isoHomologyπ ((ComplexShape.up ℕ).prev n) n rfl
      (cochainComplex_d_prev_eq_zero h n)).symm ≪≫
    (cochainComplex R 𝔤 𝔨 M).iCyclesIso n (n + 1) ((ComplexShape.up ℕ).next_eq' rfl)
      (cochainComplex_d_succ_eq_zero h n)).toLinearEquiv

/-- On a homology class represented by a cycle `z`, `symmetricCohomologyEquivCochain` extracts the
underlying relative cochain. -/
theorem symmetricCohomologyEquivCochain_homologyPi
    {R 𝔤 M : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤]
    {𝔨 : LieSubalgebra R 𝔤} {𝔭 : Submodule R 𝔤} (h : IsSymmetricDecomposition 𝔨 𝔭)
    [AddCommGroup M] [Module R M] [LieRingModule 𝔤 M] [LieModule R 𝔤 M] [LieModule.IsTrivial 𝔤 M]
    (n : ℕ) (z : (cochainComplex R 𝔤 𝔨 M).cycles n) :
    symmetricCohomologyEquivCochain h n ((cochainComplex R 𝔤 𝔨 M).homologyπ n z) =
      (cochainComplex R 𝔤 𝔨 M).iCycles n z := by
  have h1 : symmetricCohomologyEquivCochain h n
      ((cochainComplex R 𝔤 𝔨 M).homologyπ n z) =
    (ConcreteCategory.hom
      (((cochainComplex R 𝔤 𝔨 M).isoHomologyπ ((ComplexShape.up ℕ).prev n) n rfl
          (cochainComplex_d_prev_eq_zero h n)).symm ≪≫
        (cochainComplex R 𝔤 𝔨 M).iCyclesIso n (n + 1) ((ComplexShape.up ℕ).next_eq' rfl)
          (cochainComplex_d_succ_eq_zero h n)).hom)
      ((cochainComplex R 𝔤 𝔨 M).homologyπ n z) :=
    Iso.toLinearEquiv_apply _ _
  rw [h1, Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (f := (cochainComplex R 𝔤 𝔨 M).homologyπ n)
      (g := ((cochainComplex R 𝔤 𝔨 M).isoHomologyπ ((ComplexShape.up ℕ).prev n) n rfl
        (cochainComplex_d_prev_eq_zero h n)).inv),
    ← (cochainComplex R 𝔤 𝔨 M).isoHomologyπ_hom ((ComplexShape.up ℕ).prev n) n rfl
      (cochainComplex_d_prev_eq_zero h n),
    Iso.hom_inv_id, ConcreteCategory.id_apply, HomologicalComplex.iCyclesIso_hom]

end SymmetricPairVanishing

/-! ### 2. Concrete symmetric-pair witnesses on `sl₂(ℂ)` -/

section SlTwoCompactWitness

private theorem slTwoCompact_isSymmetricDecomposition :
    IsSymmetricDecomposition (suSl (Fin 2))
      (slConjInvolution (Fin 2)).antiFixedRealSubmodule := by
  rw [suSl_def]
  exact (slConjInvolution (Fin 2)).isSymmetricDecomposition_fixedRealSubalgebra

/-- The relative Chevalley--Eilenberg differential vanishes on `C^n(sl₂(ℂ), su(2); ℂ)`. -/
@[simp] theorem slTwoCompact_d_eq_zero (n : ℕ)
    (ω : cochain ℝ (SpecialLinear.sl (Fin 2) ℂ) (suSl (Fin 2))
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin 2) ℂ) ℂ) n) :
    d ℝ (SpecialLinear.sl (Fin 2) ℂ) (suSl (Fin 2))
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin 2) ℂ) ℂ) n ω = 0 :=
  d_eq_zero_of_isSymmetricDecomposition slTwoCompact_isSymmetricDecomposition n ω

/-- For the compact pair `(sl₂(ℂ), su(2))`, relative cohomology coincides `ℝ`-linearly with the
relative cochain module in every degree `n`. -/
noncomputable def slTwoCompactCohomologyEquivCochain (n : ℕ) :
    cohomology ℝ (SpecialLinear.sl (Fin 2) ℂ) (suSl (Fin 2))
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin 2) ℂ) ℂ) n ≃ₗ[ℝ]
      cochain ℝ (SpecialLinear.sl (Fin 2) ℂ) (suSl (Fin 2))
        (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin 2) ℂ) ℂ) n :=
  symmetricCohomologyEquivCochain slTwoCompact_isSymmetricDecomposition n

/-- On a homology class represented by a cycle `z`, `slTwoCompactCohomologyEquivCochain` extracts
the underlying relative cochain. -/
theorem slTwoCompactCohomologyEquivCochain_homologyPi (n : ℕ)
    (z : (cochainComplex ℝ (SpecialLinear.sl (Fin 2) ℂ) (suSl (Fin 2))
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin 2) ℂ) ℂ)).cycles n) :
    slTwoCompactCohomologyEquivCochain n
        ((cochainComplex ℝ (SpecialLinear.sl (Fin 2) ℂ) (suSl (Fin 2))
          (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin 2) ℂ) ℂ)).homologyπ n z) =
      (cochainComplex ℝ (SpecialLinear.sl (Fin 2) ℂ) (suSl (Fin 2))
        (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin 2) ℂ) ℂ)).iCycles n z :=
  symmetricCohomologyEquivCochain_homologyPi slTwoCompact_isSymmetricDecomposition n z

end SlTwoCompactWitness

section SlTwoCartanWitness

open scoped Matrix

private noncomputable def slTwoCartanDiagMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), -1]

private lemma slTwoCartanDiagMatrix_sq :
    slTwoCartanDiagMatrix * slTwoCartanDiagMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slTwoCartanDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma slTwoCartanDiagMatrix_invol (A : Matrix (Fin 2) (Fin 2) ℂ) :
    slTwoCartanDiagMatrix * (slTwoCartanDiagMatrix * A * slTwoCartanDiagMatrix) *
      slTwoCartanDiagMatrix = A := by
  calc
    slTwoCartanDiagMatrix * (slTwoCartanDiagMatrix * A * slTwoCartanDiagMatrix) *
        slTwoCartanDiagMatrix
      = (slTwoCartanDiagMatrix * slTwoCartanDiagMatrix) * A *
          (slTwoCartanDiagMatrix * slTwoCartanDiagMatrix) := by noncomm_ring
    _ = A := by rw [slTwoCartanDiagMatrix_sq, Matrix.one_mul, Matrix.mul_one]

private lemma trace_conj_slTwoCartanDiagMatrix (A : SpecialLinear.sl (Fin 2) ℂ) :
    Matrix.trace (slTwoCartanDiagMatrix * A.val * slTwoCartanDiagMatrix) = 0 := by
  rw [Matrix.trace_mul_comm (slTwoCartanDiagMatrix * A.val) slTwoCartanDiagMatrix,
    ← Matrix.mul_assoc, slTwoCartanDiagMatrix_sq, Matrix.one_mul]
  exact A.property

/-- The involutive `ℂ`-Lie algebra automorphism `A ↦ diag(1, -1) * A * diag(1, -1)` of `sl₂(ℂ)`
fixing the diagonal Cartan subalgebra and negating the off-diagonal root spaces. -/
noncomputable def slTwoCartanInvolution :
    SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ where
  toFun A := ⟨slTwoCartanDiagMatrix * A.val * slTwoCartanDiagMatrix,
    trace_conj_slTwoCartanDiagMatrix A⟩
  invFun A := ⟨slTwoCartanDiagMatrix * A.val * slTwoCartanDiagMatrix,
    trace_conj_slTwoCartanDiagMatrix A⟩
  left_inv A := Subtype.ext (slTwoCartanDiagMatrix_invol A.val)
  right_inv A := Subtype.ext (slTwoCartanDiagMatrix_invol A.val)
  map_add' A B := Subtype.ext <| by
    simp only [AddMemClass.coe_add]
    noncomm_ring
  map_smul' c A := Subtype.ext <| by
    simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]
  map_lie' {A B} := Subtype.ext <| by
    change slTwoCartanDiagMatrix * (A.val * B.val - B.val * A.val) * slTwoCartanDiagMatrix =
      (slTwoCartanDiagMatrix * A.val * slTwoCartanDiagMatrix) *
        (slTwoCartanDiagMatrix * B.val * slTwoCartanDiagMatrix) -
      (slTwoCartanDiagMatrix * B.val * slTwoCartanDiagMatrix) *
        (slTwoCartanDiagMatrix * A.val * slTwoCartanDiagMatrix)
    calc
      slTwoCartanDiagMatrix * (A.val * B.val - B.val * A.val) * slTwoCartanDiagMatrix
        = slTwoCartanDiagMatrix * (A.val * (1 * B.val) - B.val * (1 * A.val)) *
            slTwoCartanDiagMatrix := by simp
      _ = slTwoCartanDiagMatrix * (A.val * (slTwoCartanDiagMatrix * slTwoCartanDiagMatrix * B.val) -
            B.val * (slTwoCartanDiagMatrix * slTwoCartanDiagMatrix * A.val)) *
            slTwoCartanDiagMatrix := by rw [slTwoCartanDiagMatrix_sq]
      _ = (slTwoCartanDiagMatrix * A.val * slTwoCartanDiagMatrix) *
            (slTwoCartanDiagMatrix * B.val * slTwoCartanDiagMatrix) -
          (slTwoCartanDiagMatrix * B.val * slTwoCartanDiagMatrix) *
            (slTwoCartanDiagMatrix * A.val * slTwoCartanDiagMatrix) := by noncomm_ring

/-- Underlying matrix formula for `slTwoCartanInvolution`. -/
@[simp] theorem slTwoCartanInvolution_apply_val (A : SpecialLinear.sl (Fin 2) ℂ) :
    (slTwoCartanInvolution A : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(1 : ℂ), -1] * (A : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal ![(1 : ℂ), -1] := by
  rfl

/-- `slTwoCartanInvolution` is its own inverse. -/
@[simp] theorem slTwoCartanInvolution_symm :
    slTwoCartanInvolution.symm = slTwoCartanInvolution := by
  ext A
  rfl

/-- `slTwoCartanInvolution` is involutive. -/
theorem isInvolutive_slTwoCartanInvolution : slTwoCartanInvolution.IsInvolutive :=
  fun A ↦ slTwoCartanInvolution.left_inv A

/-- The fixed subalgebra of `slTwoCartanInvolution` is `TauCeti.slTwoDiagonalCartan ℂ`. -/
theorem fixedSubalgebra_slTwoCartanInvolution :
    slTwoCartanInvolution.toLieHom.fixedSubalgebra = TauCeti.slTwoDiagonalCartan ℂ := by
  ext A
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, Subtype.ext_iff,
    slTwoCartanInvolution_apply_val, TauCeti.mem_slTwoDiagonalCartan_iff_isDiag]
  constructor
  · intro h i j hij
    have hij' := congrFun (congrFun h i) j
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero, one_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, mul_one] at hij' ⊢
      exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination -hij')
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue, Fin.zero_eta,
        Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_mul, one_mul, Matrix.cons_val_zero, mul_one] at hij' ⊢
      exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination -hij')
    · exact absurd rfl hij
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, h zero_ne_one, h one_ne_zero]

/-- The diagonal Cartan subalgebra `TauCeti.slTwoDiagonalCartan ℂ` and the anti-fixed
root-space submodule `slTwoCartanInvolution.antiFixedSubmodule` form a symmetric decomposition
of `sl₂(ℂ)`. -/
theorem slTwoCartan_isSymmetricDecomposition :
    IsSymmetricDecomposition (TauCeti.slTwoDiagonalCartan ℂ)
      slTwoCartanInvolution.antiFixedSubmodule := by
  rw [← fixedSubalgebra_slTwoCartanInvolution]
  exact isInvolutive_slTwoCartanInvolution.isSymmetricDecomposition (by norm_num : IsUnit (2 : ℂ))

/-- The relative Chevalley--Eilenberg differential vanishes on `C^n(sl₂(ℂ), 𝔥; ℂ)`. -/
@[simp] theorem slTwoCartan_d_eq_zero (n : ℕ)
    (ω : cochain ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
      (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ) n) :
    d ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
      (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ) n ω = 0 :=
  d_eq_zero_of_isSymmetricDecomposition slTwoCartan_isSymmetricDecomposition n ω

/-- For the complex Cartan pair `(sl₂(ℂ), 𝔥)`, relative cohomology coincides `ℂ`-linearly with the
relative cochain module in every degree `n`. -/
noncomputable def slTwoCartanCohomologyEquivCochain (n : ℕ) :
    cohomology ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
      (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ) n ≃ₗ[ℂ]
      cochain ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
        (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ) n :=
  symmetricCohomologyEquivCochain slTwoCartan_isSymmetricDecomposition n

/-- On a homology class represented by a cycle `z`, `slTwoCartanCohomologyEquivCochain` extracts
the underlying relative cochain. -/
theorem slTwoCartanCohomologyEquivCochain_homologyPi (n : ℕ)
    (z : (cochainComplex ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
      (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ)).cycles n) :
    slTwoCartanCohomologyEquivCochain n
        ((cochainComplex ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
          (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ)).homologyπ n z) =
      (cochainComplex ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
        (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ)).iCycles n z :=
  symmetricCohomologyEquivCochain_homologyPi slTwoCartan_isSymmetricDecomposition n z

/-! ### 3. Genuine non-triviality witness `H²(sl₂(ℂ), 𝔥; ℂ) ≠ 0` -/

private def slTwoCartanTwoAlt :
    SpecialLinear.sl (Fin 2) ℂ [⋀^Fin 2]→ₗ[ℂ]
      _root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ where
  toFun v :=
    (_root_.TrivialLieModule.equiv ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ).symm
      ((v 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (v 1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 -
        (v 1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (v 0 : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
  map_update_add' v i x y := by
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Function.update_self, AddMemClass.coe_add,
        Matrix.add_apply, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
      rw [← map_add]
      congr 1
      ring
    · simp only [Fin.mk_one, Fin.isValue, Function.update_self, AddMemClass.coe_add,
        Matrix.add_apply, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
      rw [← map_add]
      congr 1
      ring
  map_update_smul' v i c x := by
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Function.update_self, SetLike.val_smul,
        Matrix.smul_apply, smul_eq_mul, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne, RingHom.id_apply]
      rw [← map_smul]
      congr 1
      ring
    · simp only [Fin.mk_one, Fin.isValue, Function.update_self, SetLike.val_smul,
        Matrix.smul_apply, smul_eq_mul, ne_eq, zero_ne_one, not_false_eq_true,
        Function.update_of_ne, RingHom.id_apply]
      rw [← map_smul]
      congr 1
      ring
  map_eq_zero_of_eq' v i j hij hne := by
    have hv : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact hij
      · exact hij.symm
      · exact absurd rfl hne
    rw [hv, sub_self, map_zero]

private lemma slTwoCartanTwoAlt_mem_cochain :
    slTwoCartanTwoAlt ∈
      cochain ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
        (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ) 2 := by
  rw [mem_cochain_succ_iff]
  refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · have hdiag := TauCeti.mem_slTwoDiagonalCartan_iff_isDiag.mp hX
    ext u
    rw [AlternatingMap.curryLeft_apply_apply, zero_apply]
    change (_root_.TrivialLieModule.equiv ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ).symm
      ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (u 0 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 -
        (u 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (X : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0
    rw [hdiag zero_ne_one, hdiag one_ne_zero, zero_mul, mul_zero, sub_self, map_zero]
  · have hdiag := TauCeti.mem_slTwoDiagonalCartan_iff_isDiag.mp hX
    have h01 : X.val 0 1 = 0 := hdiag zero_ne_one
    have h10 : X.val 1 0 = 0 := hdiag one_ne_zero
    have h11 : X.val 1 1 = -X.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero X
    have hbr01 (Y : SpecialLinear.sl (Fin 2) ℂ) :
        ⁅X, Y⁆.val 0 1 = 2 * X.val 0 0 * Y.val 0 1 := by
      rw [SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, h01, h11]
      ring
    have hbr10 (Y : SpecialLinear.sl (Fin 2) ℂ) :
        ⁅X, Y⁆.val 1 0 = -(2 * X.val 0 0 * Y.val 1 0) := by
      rw [SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, h10, h11]
      ring
    ext v
    simp only [AlternatingMap.lie_apply, _root_.trivial_lie_zero, zero_sub, Fin.sum_univ_two,
      zero_apply, neg_eq_zero]
    change (_root_.TrivialLieModule.equiv ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ).symm
        (⁅X, v 0⁆.val 0 1 * (v 1).val 1 0 - (v 1).val 0 1 * ⁅X, v 0⁆.val 1 0) +
      (_root_.TrivialLieModule.equiv ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ).symm
        ((v 0).val 0 1 * ⁅X, v 1⁆.val 1 0 - ⁅X, v 1⁆.val 0 1 * (v 0).val 1 0) = 0
    rw [← map_add, hbr01 (v 0), hbr10 (v 0), hbr01 (v 1), hbr10 (v 1)]
    have hring :
        (2 * X.val 0 0 * (v 0).val 0 1 * (v 1).val 1 0 -
          (v 1).val 0 1 * -(2 * X.val 0 0 * (v 0).val 1 0)) +
        ((v 0).val 0 1 * -(2 * X.val 0 0 * (v 1).val 1 0) -
          2 * X.val 0 0 * (v 1).val 0 1 * (v 0).val 1 0) = 0 := by ring
    rw [hring, map_zero]

/-- The nonzero `TauCeti.slTwoDiagonalCartan ℂ`-basic `2`-cochain
`(X, Y) ↦ X₀₁ Y₁₀ - Y₀₁ X₁₀` on `sl₂(ℂ)` with trivial coefficients `ℂ`. -/
def slTwoCartanTwoCochain :
    cochain ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
      (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ) 2 :=
  ⟨slTwoCartanTwoAlt, slTwoCartanTwoAlt_mem_cochain⟩

/-- Pointwise evaluation formula for `slTwoCartanTwoCochain`. -/
@[simp] theorem slTwoCartanTwoCochain_apply (v : Fin 2 → SpecialLinear.sl (Fin 2) ℂ) :
    slTwoCartanTwoCochain.val v =
      (_root_.TrivialLieModule.equiv ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ).symm
        ((v 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (v 1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 -
          (v 1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (v 0 : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  rfl

/-- `slTwoCartanTwoCochain` is nonzero, evaluating to `1` on `(E₀₁, E₁₀)`. -/
theorem slTwoCartanTwoCochain_ne_zero : slTwoCartanTwoCochain ≠ 0 := by
  intro h0
  let E : SpecialLinear.sl (Fin 2) ℂ := SpecialLinear.single 0 1 zero_ne_one 1
  let F : SpecialLinear.sl (Fin 2) ℂ := SpecialLinear.single 1 0 one_ne_zero 1
  have hv := congrArg
    (fun η : cochain ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
        (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ) 2 ↦
      _root_.TrivialLieModule.equiv ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ (η.val ![E, F])) h0
  simp [E, F] at hv

/-- The degree-`2` relative cohomology `H²(sl₂(ℂ), 𝔥; ℂ)` is nontrivial. -/
theorem nontrivial_slTwoCartan_cohomology_two :
    Nontrivial (cohomology ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
      (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ) 2) := by
  have : Nontrivial (cochain ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.slTwoDiagonalCartan ℂ)
      (_root_.TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ) 2) :=
    ⟨⟨slTwoCartanTwoCochain, 0, slTwoCartanTwoCochain_ne_zero⟩⟩
  exact (slTwoCartanCohomologyEquivCochain 2).symm.injective.nontrivial

end SlTwoCartanWitness

end PaperLib.Algebra.Lie.SymmetricPairCohomology
