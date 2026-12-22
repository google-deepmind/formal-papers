/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import PaperLib.RepresentationTheory.ClassicalGroups.RationalPieri
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.SchurWeyl
public import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Matrix.Normal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

/-!
# Matrix Schur Polynomials, Trace-to-Schur Expansion, and Unitary Haar Averaging

This module develops the evaluation of symmetric polynomials and Schur polynomials on square complex
matrices `Matrix (Fin N) (Fin N) ℂ` via the characteristic-polynomial root multiset, together with
power-sum trace expansions, Weyl character identification on `GL (Fin N) ℂ`, and unitary Haar
averaging over `Matrix.unitaryGroup (Fin N) ℂ`.

## Main declarations

* **Symmetric and Schur evaluation on complex matrices**: `Matrix.symmetricEval`,
  `Matrix.symmetricEval_def`, `Matrix.symmetricEval_diagonal`, `Matrix.symmetricEval_conj`,
  `Matrix.symmetricEval_unitary_conj`, `Matrix.continuous_symmetricEval`,
  `Matrix.symmetricEval_sumPolynomial_X_pow`, `Matrix.schurPoly`, `Matrix.schurPoly_def`,
  `Matrix.schurPoly_diagonal`, `Matrix.schurPoly_conj`, `Matrix.schurPoly_unitary_conj`,
  `Matrix.continuous_schurPoly`, `Matrix.schurPoly_one`, `Matrix.schurPoly_eq_zero_of_lt_colLen`,
  `Matrix.schurPoly_projector`.
* **Trace-to-Schur and trace-power expansions**: `Matrix.trace_pow_eq_sum_schurPoly` and
  `Matrix.trace_pow_sum_eq_sum_schurPoly`.
* **Weyl character identification and unitary Haar averaging**:
  `Matrix.char_weylRepOfShape_eq_matrixSchurPoly`,
  `Matrix.integral_haarProb_unitaryGroup_schurPoly_mul_eq`, and
  `Matrix.integral_haarProb_unitaryGroup_schurPoly_mul`.
* **Non-vacuity and sharpness witnesses (`N = 2`)**:
  `Matrix.finTwoWitnessMatrix`, `Matrix.finTwoRankOneProjector`,
  `Matrix.schurPoly_fin_two_witness`, `Matrix.schurPoly_projector_fin_two_witness`,
  `Matrix.trace_pow_eq_sum_schurPoly_fin_two_witness`,
  `Matrix.integral_haarProb_unitaryGroup_schurPoly_mul_fin_two_witness`, and
  `Matrix.schurPoly_fin_two_ones_three_eq_zero`.

## References

* Marcel Novaes, *Semiclassical approach to $S$ matrix energy correlations and time delay in
  chaotic systems*, arXiv:2202.08609 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal InnerProductSpace Matrix TensorProduct Topology

namespace Matrix

/-! ### Canonical symmetric and Schur polynomial evaluation on complex matrices -/

section Eval

/-- Canonical evaluation of a symmetric polynomial `p ∈ MvPolynomial.symmetricSubalgebra (Fin N) ℂ`
on a complex `N × N` matrix `A` via the root multiset of `A.charpoly`. -/
noncomputable def symmetricEval (N : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin N) ℂ A.charpoly.roots p

/-- Definitional unfolding of `Matrix.symmetricEval`. -/
theorem symmetricEval_def (N : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N p A =
      MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin N) ℂ A.charpoly.roots p :=
  (rfl)

/-- `Matrix.symmetricEval N · A` bundled as a `ℂ`-algebra homomorphism. -/
noncomputable def symmetricEvalAlgHom (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    MvPolynomial.symmetricSubalgebra (Fin N) ℂ →ₐ[ℂ] ℂ :=
  MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin N) ℂ A.charpoly.roots

@[simp, grind =]
theorem coe_symmetricEvalAlgHom (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ⇑(symmetricEvalAlgHom N A) = fun p ↦ symmetricEval N p A :=
  (rfl)

@[simp, grind =]
theorem symmetricEval_zero (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N 0 A = 0 :=
  (symmetricEvalAlgHom N A).map_zero

@[simp, grind =]
theorem symmetricEval_one (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N 1 A = 1 :=
  (symmetricEvalAlgHom N A).map_one

@[simp, grind =]
theorem symmetricEval_add (N : ℕ)
    (p q : MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N (p + q) A = symmetricEval N p A + symmetricEval N q A :=
  (symmetricEvalAlgHom N A).map_add p q

@[simp, grind =]
theorem symmetricEval_sub (N : ℕ)
    (p q : MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N (p - q) A = symmetricEval N p A - symmetricEval N q A :=
  (symmetricEvalAlgHom N A).map_sub p q

@[simp, grind =]
theorem symmetricEval_neg (N : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N (-p) A = -symmetricEval N p A :=
  (symmetricEvalAlgHom N A).map_neg p

@[simp, grind =]
theorem symmetricEval_mul (N : ℕ)
    (p q : MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N (p * q) A = symmetricEval N p A * symmetricEval N q A :=
  (symmetricEvalAlgHom N A).map_mul p q

@[simp, grind =]
theorem symmetricEval_smul (N : ℕ) (c : ℂ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N (c • p) A = c * symmetricEval N p A :=
  map_smul (symmetricEvalAlgHom N A) c p

@[grind =]
theorem symmetricEval_zsmul (N : ℕ) (k : ℤ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N (k • p) A = k * symmetricEval N p A := by
  rw [symmetricEval_def, map_zsmul, zsmul_eq_mul, symmetricEval_def]

@[simp, grind =]
theorem symmetricEval_pow (N : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ) (k : ℕ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N (p ^ k) A = symmetricEval N p A ^ k :=
  (symmetricEvalAlgHom N A).map_pow p k

theorem symmetricEval_sum {ι : Type*} (s : Finset ι) (N : ℕ)
    (f : ι → MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N (∑ i ∈ s, f i) A = ∑ i ∈ s, symmetricEval N (f i) A :=
  map_sum (symmetricEvalAlgHom N A) f s

/-- Evaluating `Matrix.symmetricEval` on a diagonal matrix recovers polynomial evaluation at the
diagonal entries. -/
@[simp, grind =]
theorem symmetricEval_diagonal (N : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ) (d : Fin N → ℂ) :
    symmetricEval N p (Matrix.diagonal d) =
      MvPolynomial.eval d (p : MvPolynomial (Fin N) ℂ) := by
  have hroots : (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (d i)
  rw [symmetricEval_def, hroots, MvPolynomial.symmetricSubalgebra.aevalMultiset_map,
    MvPolynomial.aeval_eq_eval]

/-- `Matrix.symmetricEval` is invariant under conjugation by invertible matrices
`g : GL (Fin N) ℂ`. -/
@[simp, grind =]
theorem symmetricEval_conj (N : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (g : GL (Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N p
        ((g : Matrix (Fin N) (Fin N) ℂ) * A * (g : Matrix (Fin N) (Fin N) ℂ)⁻¹) =
      symmetricEval N p A := by
  rw [symmetricEval_def, symmetricEval_def, Matrix.charpoly_units_conj]

/-- `Matrix.symmetricEval` is invariant under unitary conjugation `U * A * star U`. -/
@[simp, grind =]
theorem symmetricEval_unitary_conj (N : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N p
        ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) =
      symmetricEval N p A := by
  have hcp : ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)).charpoly =
      A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [symmetricEval_def, symmetricEval_def, hcp]

private theorem exists_mvPolynomial_symmetricEval (N : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ) :
    ∃ Q : MvPolynomial (Fin N × Fin N) ℂ, ∀ A : Matrix (Fin N) (Fin N) ℂ,
      symmetricEval N p A = MvPolynomial.eval (fun ij ↦ A ij.1 ij.2) Q := by
  let Xmat := Matrix.mvPolynomialX (Fin N) (Fin N) ℂ
  let Q₀ := (MvPolynomial.esymmAlgEquiv (Fin N) ℂ rfl).symm p
  let f : Fin (Fintype.card (Fin N)) → MvPolynomial (Fin N × Fin N) ℂ := fun i ↦
    MvPolynomial.C ((-1 : ℂ) ^ ((i : ℕ) + 1)) * Xmat.charpoly.coeff (N - ((i : ℕ) + 1))
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C f Q₀, fun A ↦ ?_⟩
  let evA : MvPolynomial (Fin N × Fin N) ℂ →+* ℂ :=
    MvPolynomial.eval fun ij : Fin N × Fin N ↦ A ij.1 ij.2
  have hcp : A.charpoly = Xmat.charpoly.map evA := by
    have hA : Xmat.map evA = A := by
      ext i j
      simp [Xmat, evA]
    rw [← hA, Matrix.charpoly_map]
  have hesymm : ∀ i : Fin (Fintype.card (Fin N)),
      evA (f i) = A.charpoly.roots.esymm ((i : ℕ) + 1) := fun i ↦ by
    have hroots : Multiset.card A.charpoly.roots = A.charpoly.natDegree :=
      (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm
    have hdeg : A.charpoly.natDegree = N :=
      (Matrix.charpoly_natDegree_eq_dim A).trans (Fintype.card_fin N)
    have hi : (i : ℕ) < N := by simpa using i.isLt
    have hle : N - ((i : ℕ) + 1) ≤ A.charpoly.natDegree := by omega
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hroots hle
    have hsub : A.charpoly.natDegree - (N - ((i : ℕ) + 1)) = (i : ℕ) + 1 := by omega
    rw [hsub, A.charpoly_monic.leadingCoeff, one_mul] at hvieta
    simp only [f, map_mul]
    rw [MvPolynomial.eval_C, ← Polynomial.coeff_map, ← hcp, hvieta, ← mul_assoc, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul]
  have hcomp : evA.comp (MvPolynomial.C : ℂ →+* MvPolynomial (Fin N × Fin N) ℂ) =
      RingHom.id ℂ := by
    ext x
    simp [evA]
  have heval := MvPolynomial.hom_eval₂ Q₀
    (MvPolynomial.C : ℂ →+* MvPolynomial (Fin N × Fin N) ℂ) evA f
  rw [hcomp, funext hesymm] at heval
  rw [symmetricEval_def, MvPolynomial.symmetricSubalgebra.aevalMultiset_apply,
    MvPolynomial.aeval_def]
  exact heval.symm

private theorem continuous_eval_matrix {ι : Type*} (Q : MvPolynomial (ι × ι) ℂ) :
    Continuous fun A : Matrix ι ι ℂ ↦ MvPolynomial.eval (fun ij ↦ A ij.1 ij.2) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p ij hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((continuous_apply ij.2).comp (continuous_apply ij.1))

/-- `Matrix.symmetricEval N p` is continuous in the matrix argument. -/
@[fun_prop]
theorem continuous_symmetricEval (N : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin N) ℂ) :
    Continuous (symmetricEval N p) := by
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_symmetricEval N p
  rw [show symmetricEval N p = fun A ↦ MvPolynomial.eval (fun ij ↦ A ij.1 ij.2) Q from
    funext hQ]
  exact continuous_eval_matrix Q

/-- Canonical evaluation of the Schur polynomial `s_λ` of a Young diagram `lam` on a complex
`N × N` matrix `A`. -/
noncomputable def schurPoly (N : ℕ) (lam : YoungDiagram)
    (A : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  symmetricEval N
    ⟨TauCeti.diagramSchurPoly N ℂ lam, TauCeti.isSymmetric_diagramSchurPoly N ℂ lam⟩ A

/-- Definitional unfolding of `Matrix.schurPoly`. -/
theorem schurPoly_def (N : ℕ) (lam : YoungDiagram) (A : Matrix (Fin N) (Fin N) ℂ) :
    schurPoly N lam A =
      symmetricEval N
        ⟨TauCeti.diagramSchurPoly N ℂ lam, TauCeti.isSymmetric_diagramSchurPoly N ℂ lam⟩ A :=
  (rfl)

/-- The matrix Schur polynomial of the empty Young diagram `⊥` is identically `1`. -/
@[simp, grind =]
theorem schurPoly_bot (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    schurPoly N ⊥ A = 1 := by
  have h0 : (⟨TauCeti.diagramSchurPoly N ℂ ⊥,
      TauCeti.isSymmetric_diagramSchurPoly N ℂ ⊥⟩ :
      MvPolynomial.symmetricSubalgebra (Fin N) ℂ) = 1 := by
    ext
    simp
  rw [schurPoly_def, h0, symmetricEval_one]

/-- Evaluating `Matrix.schurPoly` on a diagonal matrix recovers polynomial evaluation of
`TauCeti.diagramSchurPoly` at the diagonal entries. -/
@[simp, grind =]
theorem schurPoly_diagonal (N : ℕ) (lam : YoungDiagram) (d : Fin N → ℂ) :
    schurPoly N lam (Matrix.diagonal d) =
      MvPolynomial.eval d (TauCeti.diagramSchurPoly N ℂ lam) := by
  rw [schurPoly_def, symmetricEval_diagonal]

/-- `Matrix.schurPoly` is invariant under conjugation by invertible matrices `g : GL (Fin N) ℂ`. -/
@[simp, grind =]
theorem schurPoly_conj (N : ℕ) (lam : YoungDiagram)
    (g : GL (Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    schurPoly N lam
        ((g : Matrix (Fin N) (Fin N) ℂ) * A * (g : Matrix (Fin N) (Fin N) ℂ)⁻¹) =
      schurPoly N lam A := by
  rw [schurPoly_def, symmetricEval_conj, ← schurPoly_def]

/-- `Matrix.schurPoly` is invariant under unitary conjugation `U * A * star U`. -/
@[simp, grind =]
theorem schurPoly_unitary_conj (N : ℕ) (lam : YoungDiagram)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    schurPoly N lam
        ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) =
      schurPoly N lam A := by
  rw [schurPoly_def, symmetricEval_unitary_conj, ← schurPoly_def]

/-- `Matrix.schurPoly N lam` is continuous in the matrix argument. -/
@[fun_prop]
theorem continuous_schurPoly (N : ℕ) (lam : YoungDiagram) :
    Continuous (schurPoly N lam) := by
  rw [show schurPoly N lam = symmetricEval N
    ⟨TauCeti.diagramSchurPoly N ℂ lam, TauCeti.isSymmetric_diagramSchurPoly N ℂ lam⟩ from rfl]
  exact continuous_symmetricEval N _

/-- Evaluating `Matrix.schurPoly N lam` at the identity matrix `1` evaluates
`TauCeti.diagramSchurPoly N ℂ lam` at `1`. -/
theorem schurPoly_one (N : ℕ) (lam : YoungDiagram) :
    schurPoly N lam 1 = MvPolynomial.eval 1 (TauCeti.diagramSchurPoly N ℂ lam) := by
  rw [← Matrix.diagonal_one, schurPoly_diagonal]
  rfl

/-- Evaluating `Matrix.schurPoly N lam` at the identity matrix counts bounded semistandard Young
tableaux of shape `lam` in `{0, …, N - 1}`. -/
theorem schurPoly_one_eq_natCard (N : ℕ) (lam : YoungDiagram) :
    schurPoly N lam 1 = (Nat.card (TauCeti.BoundedSSYT N lam) : ℂ) := by
  rw [schurPoly_one]
  simpa only [Pi.one_def] using
    (TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT (R := ℂ) N lam)

/-- `Matrix.schurPoly N lam 1` vanishes if and only if `N < lam.colLen 0`. -/
theorem schurPoly_one_eq_zero_iff (N : ℕ) (lam : YoungDiagram) :
    schurPoly N lam 1 = 0 ↔ N < lam.colLen 0 := by
  rw [schurPoly_one_eq_natCard, Nat.cast_eq_zero, ← TauCeti.finrank_weylModuleOfShape ℂ N lam]
  have hfin : Module.Finite ℂ (TauCeti.weylModuleOfShape ℂ N lam).toSubmodule :=
    (TauCeti.isPolynomialRep_weylRepOfShape N lam).isRationalRep.finite
  have hfree : Module.Free ℂ (TauCeti.weylModuleOfShape ℂ N lam).toSubmodule :=
    Module.Free.of_divisionRing (K := ℂ)
      (V := ↥(TauCeti.weylModuleOfShape ℂ N lam).toSubmodule)
  constructor
  · intro h0
    by_contra hle
    push Not at hle
    have : Nontrivial ↥(TauCeti.weylModuleOfShape ℂ N lam).toSubmodule :=
      TauCeti.nontrivial_weylModuleOfShape ℂ N lam hle
    exact (Module.finrank_pos (R := ℂ)
      (M := ↥(TauCeti.weylModuleOfShape ℂ N lam).toSubmodule)).ne' h0
  · intro hn
    rw [(TauCeti.weylModuleOfShape_eq_bot_iff ℂ N lam).mpr hn, Subrepresentation.toSubmodule_bot,
      finrank_bot]

/-- `Matrix.schurPoly N lam 1` is nonzero whenever `lam.colLen 0 ≤ N`. -/
theorem schurPoly_one_ne_zero {N : ℕ} {lam : YoungDiagram} (h : lam.colLen 0 ≤ N) :
    schurPoly N lam 1 ≠ 0 :=
  fun h0 ↦ not_lt_of_ge h ((schurPoly_one_eq_zero_iff N lam).mp h0)

/-- `Matrix.schurPoly N lam A` vanishes identically whenever `N < lam.colLen 0`. -/
theorem schurPoly_eq_zero_of_lt_colLen {N : ℕ} {lam : YoungDiagram}
    (h : N < lam.colLen 0) (A : Matrix (Fin N) (Fin N) ℂ) :
    schurPoly N lam A = 0 := by
  have hzero : (⟨TauCeti.diagramSchurPoly N ℂ lam,
      TauCeti.isSymmetric_diagramSchurPoly N ℂ lam⟩ :
      MvPolynomial.symmetricSubalgebra (Fin N) ℂ) = 0 := by
    ext
    simp [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (R := ℂ) h]
  rw [schurPoly_def, hzero, symmetricEval_zero]

private theorem eval_extendZero_diagramSchurPoly (M k : ℕ) (lam : YoungDiagram) (x : Fin M → ℂ) :
    MvPolynomial.eval (fun i : Fin (M + k) ↦ if h : (i : ℕ) < M then x ⟨i, h⟩ else 0)
        (TauCeti.diagramSchurPoly (M + k) ℂ lam) =
      MvPolynomial.eval x (TauCeti.diagramSchurPoly M ℂ lam) := by
  induction k with
  | zero =>
    have h : ∀ (n : ℕ) (_ : n = M)
        (x' : Fin n → ℂ), (∀ (i : Fin n) (hi : i.val < M), x' i = x ⟨i.val, hi⟩) →
        MvPolynomial.eval x' (TauCeti.diagramSchurPoly n ℂ lam) =
          MvPolynomial.eval x (TauCeti.diagramSchurPoly M ℂ lam) := by
      rintro n rfl x' hx'
      exact congrArg (fun g ↦ MvPolynomial.eval g (TauCeti.diagramSchurPoly n ℂ lam))
        (funext fun i ↦ hx' i i.isLt)
    exact h (M + 0) (Nat.add_zero M) _ fun i hi ↦ dite_eq_left hi
  | succ k ih =>
    let y : Fin (M + k) → ℂ := fun i ↦ if h : (i : ℕ) < M then x ⟨i, h⟩ else 0
    have hsnoc : Fin.snoc y (0 : ℂ) =
        fun i : Fin ((M + k) + 1) ↦ if h : (i : ℕ) < M then x ⟨i, h⟩ else 0 := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [not_lt.mpr (Nat.le_add_right M k)]
      · simp [y, Fin.val_castSucc]
    have hcomp : MvPolynomial.eval (Fin.snoc y (0 : ℂ))
        (TauCeti.diagramSchurPoly ((M + k) + 1) ℂ lam) =
        MvPolynomial.eval y (TauCeti.diagramSchurPoly (M + k) ℂ lam) := by
      have hstab := congrArg (MvPolynomial.eval y)
        (TauCeti.aeval_snoc_zero_diagramSchurPoly (R := ℂ) (M + k) lam)
      have hca := AlgHom.congr_fun
        (MvPolynomial.comp_aeval (Fin.snoc (MvPolynomial.X : Fin (M + k) → _) 0)
          (MvPolynomial.aeval y))
        (TauCeti.diagramSchurPoly ((M + k) + 1) ℂ lam)
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_eq_eval] at hca
      rw [← hstab, hca]
      refine congrArg (fun g ↦ MvPolynomial.eval g
        (TauCeti.diagramSchurPoly ((M + k) + 1) ℂ lam)) (funext fun i ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    change MvPolynomial.eval (fun i : Fin ((M + k) + 1) ↦ if h : (i : ℕ) < M then x ⟨i, h⟩ else 0)
      (TauCeti.diagramSchurPoly ((M + k) + 1) ℂ lam) = _
    rw [← hsnoc, hcomp, ih]

/-- **Projector evaluation of matrix Schur polynomials**: if `P : Matrix (Fin N) (Fin N) ℂ` is
similar to the rank-`M` diagonal projector `diag(1, …, 1, 0, …, 0)` with `M ≤ N`, then
`Matrix.schurPoly N lam P = MvPolynomial.eval 1 (TauCeti.diagramSchurPoly M ℂ lam)`. -/
theorem schurPoly_projector {N M : ℕ} (hM : M ≤ N) (lam : YoungDiagram)
    {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsConj P (Matrix.diagonal fun i : Fin N ↦ if (i : ℕ) < M then (1 : ℂ) else 0)) :
    schurPoly N lam P = MvPolynomial.eval 1 (TauCeti.diagramSchurPoly M ℂ lam) := by
  obtain ⟨g, hg⟩ := hP.symm
  have hPeq : (g : Matrix (Fin N) (Fin N) ℂ) *
      (Matrix.diagonal fun i : Fin N ↦ if (i : ℕ) < M then (1 : ℂ) else 0) *
      (g : Matrix (Fin N) (Fin N) ℂ)⁻¹ = P := by
    rw [hg.eq, Matrix.mul_assoc, ← Matrix.coe_units_inv, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.mul_one]
  rw [← hPeq, schurPoly_conj, schurPoly_diagonal]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  have h1 : (fun i : Fin (M + k) ↦ if (i : ℕ) < M then (1 : ℂ) else 0) =
      fun i : Fin (M + k) ↦ if h : (i : ℕ) < M then (1 : Fin M → ℂ) ⟨i, h⟩ else 0 := by
    funext i
    split_ifs <;> rfl
  rw [h1]
  exact eval_extendZero_diagramSchurPoly M k lam 1

private theorem eq_mvPolynomial_of_unitary_diagonal {N : ℕ}
    (Q₁ Q₂ : MvPolynomial (Fin N × Fin N) ℂ)
    (h : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (d : Fin N → ℂ),
      MvPolynomial.eval (fun ij ↦
        ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
          star (U : Matrix (Fin N) (Fin N) ℂ)) ij.1 ij.2) Q₁ =
      MvPolynomial.eval (fun ij ↦
        ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
          star (U : Matrix (Fin N) (Fin N) ℂ)) ij.1 ij.2) Q₂) :
    Q₁ = Q₂ := by
  refine MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun U hU ↦ ?_
  have hnorm : IsStarNormal U :=
    ⟨by rw [Commute, SemiconjBy, mem_unitaryGroup_iff.mp hU, mem_unitaryGroup_iff'.mp hU]⟩
  obtain ⟨V, hV, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal U
  let V' : Matrix.unitaryGroup (Fin N) ℂ := ⟨V, hV⟩
  have hUeq : U = (V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
      star (V' : Matrix (Fin N) (Fin N) ℂ) := by
    calc
      U = ((V' : Matrix (Fin N) (Fin N) ℂ) * star (V' : Matrix (Fin N) (Fin N) ℂ)) * U *
            ((V' : Matrix (Fin N) (Fin N) ℂ) * star (V' : Matrix (Fin N) (Fin N) ℂ)) := by
        rw [← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mul, Matrix.mul_one]
      _ = (V' : Matrix (Fin N) (Fin N) ℂ) * (star V * U * V) *
            star (V' : Matrix (Fin N) (Fin N) ℂ) := by
        simp only [V', Matrix.mul_assoc]
      _ = (V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
            star (V' : Matrix (Fin N) (Fin N) ℂ) := by
        rw [hd]
  rw [hUeq]
  exact h V' d

private theorem unitary_conj_diagonal_pow {N : ℕ} (n : ℕ)
    (V' : Matrix.unitaryGroup (Fin N) ℂ) (d : Fin N → ℂ) :
    ((V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
        star (V' : Matrix (Fin N) (Fin N) ℂ)) ^ n =
      (V' : Matrix (Fin N) (Fin N) ℂ) * (Matrix.diagonal d) ^ n *
        star (V' : Matrix (Fin N) (Fin N) ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    calc
      ((V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d ^ k *
            star (V' : Matrix (Fin N) (Fin N) ℂ)) *
          ((V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
            star (V' : Matrix (Fin N) (Fin N) ℂ))
        = (V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d ^ k *
            (star (V' : Matrix (Fin N) (Fin N) ℂ) * (V' : Matrix (Fin N) (Fin N) ℂ)) *
            Matrix.diagonal d * star (V' : Matrix (Fin N) (Fin N) ℂ) := by
        simp only [Matrix.mul_assoc]
      _ = (V' : Matrix (Fin N) (Fin N) ℂ) * (Matrix.diagonal d) ^ (k + 1) *
            star (V' : Matrix (Fin N) (Fin N) ℂ) := by
        rw [Unitary.coe_star_mul_self, Matrix.mul_one, pow_succ]
        simp only [Matrix.mul_assoc]

/-- Evaluating `Matrix.symmetricEval` on the power-sum polynomial
`MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin N) (Polynomial.X ^ n)` gives
`(A ^ n).trace`. -/
theorem symmetricEval_sumPolynomial_X_pow (N n : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N
        (MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin N) (Polynomial.X ^ n)) A =
      (A ^ n).trace := by
  obtain ⟨Q₁, hQ₁⟩ := exists_mvPolynomial_symmetricEval N
    (MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin N) (Polynomial.X ^ n))
  let Q₂ : MvPolynomial (Fin N × Fin N) ℂ :=
    (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ n).trace
  have hQ₂ : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      (M ^ n).trace = MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) Q₂ := fun M ↦ by
    let evM : MvPolynomial (Fin N × Fin N) ℂ →+* ℂ :=
      MvPolynomial.eval fun ij : Fin N × Fin N ↦ M ij.1 ij.2
    have hmap : evM.mapMatrix (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ n) = M ^ n := by
      rw [RingHom.mapMatrix_apply, Matrix.map_pow]
      congr 1
      ext i j
      simp [evM]
    rw [← hmap]
    simp [Q₂, evM, Matrix.trace, map_sum]
  have hQeq : Q₁ = Q₂ := eq_mvPolynomial_of_unitary_diagonal Q₁ Q₂ fun V' d ↦ by
    let U : Matrix (Fin N) (Fin N) ℂ :=
      (V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d * star (V' : Matrix (Fin N) (Fin N) ℂ)
    rw [← hQ₁ U, ← hQ₂ U]
    dsimp only [U]
    rw [symmetricEval_unitary_conj, symmetricEval_diagonal,
      MvPolynomial.symmetricSubalgebra.coe_sumPolynomial, map_sum,
      unitary_conj_diagonal_pow n V' d, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.aeval_X_pow]
  rw [hQ₁ A, hQeq, ← hQ₂ A]

/-- At `n = 0` (`Polynomial.X ^ 0 = 1`), `Matrix.symmetricEval` on `sumPolynomial` equals `N`. -/
@[simp, grind =]
theorem symmetricEval_sumPolynomial_one (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    symmetricEval N (MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin N) 1) A = N := by
  have h := symmetricEval_sumPolynomial_X_pow N 0 A
  simpa using h

end Eval

/-! ### Trace-to-Schur and trace-power Schur expansions -/

section TraceExpansions

private theorem schurPoly_fin_eq_diagramSchurPoly (N d : ℕ) (mu : d.Partition) :
    TauCeti.schurPoly (Fin N) ℂ mu =
      TauCeti.diagramSchurPoly N ℂ (YoungDiagram.ofPartition mu) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

/-- **Trace-to-Schur expansion**: for all `N : ℕ`, `n : ℕ` with `0 < n`, and
`A : Matrix (Fin N) (Fin N) ℂ`,
`(A ^ n).trace = ∑ λ ⊢ n, χ^λ((n)) · s_λ(A)`. -/
theorem trace_pow_eq_sum_schurPoly (N n : ℕ) (hn : 0 < n) (A : Matrix (Fin N) (Fin N) ℂ) :
    (A ^ n).trace =
      ∑ lam : n.Partition,
        (TauCeti.spechtCharValue lam (Nat.Partition.indiscrete n) : ℂ) *
          schurPoly N (YoungDiagram.ofPartition lam) A := by
  rw [← symmetricEval_sumPolynomial_X_pow N n A]
  have hfrob :
      (MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin N) (Polynomial.X ^ n) :
        MvPolynomial.symmetricSubalgebra (Fin N) ℂ) =
      ∑ lam : n.Partition,
        TauCeti.spechtCharValue lam (Nat.Partition.indiscrete n) •
          ⟨TauCeti.diagramSchurPoly N ℂ (YoungDiagram.ofPartition lam),
            TauCeti.isSymmetric_diagramSchurPoly N ℂ (YoungDiagram.ofPartition lam)⟩ := by
    ext1
    push_cast
    rw [MvPolynomial.symmetricSubalgebra.coe_sumPolynomial]
    have hpsum :
        (∑ i : Fin N, Polynomial.aeval (MvPolynomial.X i) (Polynomial.X ^ n : Polynomial ℂ)) =
          MvPolynomial.psumPart (Fin N) ℂ (Nat.Partition.indiscrete n) := by
      rw [MvPolynomial.psumPart_indiscrete (Fin N) ℂ hn.ne', MvPolynomial.psum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hpsum, TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly (σ := Fin N) ℂ
      (Nat.Partition.indiscrete n)]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [schurPoly_fin_eq_diagramSchurPoly]
  rw [hfrob, symmetricEval_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [symmetricEval_zsmul, ← schurPoly_def]

/-- **Trace-power Schur expansion**: for all `N m : ℕ` and `Y : Matrix (Fin N) (Fin N) ℂ`,
`(Y.trace) ^ m = ∑ μ ⊢ m, dim_ℚ(S^μ) · s_μ(Y)`. -/
theorem trace_pow_sum_eq_sum_schurPoly (N m : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    (Y.trace) ^ m =
      ∑ mu : m.Partition,
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) mu) : ℂ) *
          schurPoly N (YoungDiagram.ofPartition mu) Y := by
  have htr : Y.trace =
      symmetricEval N (MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin N) (Polynomial.X ^ 1))
        Y := by
    simpa using (symmetricEval_sumPolynomial_X_pow N 1 Y).symm
  rw [htr, ← symmetricEval_pow]
  have hfrob :
      (MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin N) (Polynomial.X ^ 1) ^ m :
        MvPolynomial.symmetricSubalgebra (Fin N) ℂ) =
      ∑ mu : m.Partition,
        TauCeti.spechtCharValue mu (TauCeti.Nat.Partition.ones m) •
          ⟨TauCeti.diagramSchurPoly N ℂ (YoungDiagram.ofPartition mu),
            TauCeti.isSymmetric_diagramSchurPoly N ℂ (YoungDiagram.ofPartition mu)⟩ := by
    ext1
    push_cast
    rw [MvPolynomial.symmetricSubalgebra.coe_sumPolynomial]
    have hpsum :
        (∑ i : Fin N, Polynomial.aeval (MvPolynomial.X i)
            (Polynomial.X ^ 1 : Polynomial ℂ)) ^ m =
          MvPolynomial.psumPart (Fin N) ℂ (TauCeti.Nat.Partition.ones m) := by
      rw [MvPolynomial.psumPart, TauCeti.Nat.Partition.ones_parts, Multiset.map_replicate,
        Multiset.prod_replicate, MvPolynomial.psum_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hpsum, TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly (σ := Fin N) ℂ
      (TauCeti.Nat.Partition.ones m)]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [schurPoly_fin_eq_diagramSchurPoly]
  have hconj : ConjClasses.mk (1 : Equiv.Perm (Fin m)) =
      TauCeti.partitionEquivConjClasses m (TauCeti.Nat.Partition.ones m) := by
    apply TauCeti.permConjClassPartition_injective
    rw [TauCeti.permConjClassPartition_mk,
      TauCeti.permConjClassPartition_partitionEquivConjClasses]
    apply Nat.Partition.ext
    rw [TauCeti.parts_equivCast (Fintype.card_fin m).symm, Equiv.Perm.parts_partition,
      Equiv.Perm.cycleType_one]
    simp [TauCeti.Nat.Partition.ones_parts]
  rw [hfrob, symmetricEval_sum]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [TauCeti.spechtCharValue_eq_spechtChar mu (TauCeti.Nat.Partition.ones m) hconj,
    TauCeti.spechtChar_one, symmetricEval_zsmul, Int.cast_natCast, ← schurPoly_def]

end TraceExpansions

end Matrix

/-! ### Weyl character identification and unitary Haar averaging -/

namespace Matrix

/-- **Weyl character identification**: for every `N d : ℕ`, `mu : d.Partition`, and
`g : GL (Fin N) ℂ`, the character of the complex Weyl module
`TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition mu)` at `g` equals
`Matrix.schurPoly N (YoungDiagram.ofPartition mu) (g : Matrix (Fin N) (Fin N) ℂ)`. -/
theorem char_weylRepOfShape_eq_matrixSchurPoly (N d : ℕ) (mu : d.Partition)
    (g : GL (Fin N) ℂ) :
    Representation.character
        (V := ↥(TauCeti.weylModuleOfShape ℂ N (YoungDiagram.ofPartition mu)).toSubmodule)
        (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition mu)) g =
      schurPoly N (YoungDiagram.ofPartition mu) (g : Matrix (Fin N) (Fin N) ℂ) := by
  have hrat : TauCeti.IsRationalRep (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition mu)) :=
    (TauCeti.isPolynomialRep_weylRepOfShape N (YoungDiagram.ofPartition mu)).isRationalRep
  have hfin : Module.Finite ℂ
      ↥(TauCeti.weylModuleOfShape ℂ N (YoungDiagram.ofPartition mu)).toSubmodule :=
    hrat.finite
  have hfree : Module.Free ℂ
      ↥(TauCeti.weylModuleOfShape ℂ N (YoungDiagram.ofPartition mu)).toSubmodule :=
    Module.Free.of_divisionRing (K := ℂ)
      (V := ↥(TauCeti.weylModuleOfShape ℂ N (YoungDiagram.ofPartition mu)).toSubmodule)
  let f₁ : GL (Fin N) ℂ → ℂ := fun x ↦
    Representation.character
      (V := ↥(TauCeti.weylModuleOfShape ℂ N (YoungDiagram.ofPartition mu)).toSubmodule)
      (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition mu)) x
  let f₂ : GL (Fin N) ℂ → ℂ := fun x ↦
    schurPoly N (YoungDiagram.ofPartition mu) (x : Matrix (Fin N) (Fin N) ℂ)
  have hf₁ : f₁ ∈ TauCeti.Matrix.GeneralLinearGroup.rationalFunctions ℂ N := by
    let b := Module.finBasis ℂ
      ↥(TauCeti.weylModuleOfShape ℂ N (YoungDiagram.ofPartition mu)).toSubmodule
    have hb := (TauCeti.isRationalRep_iff_forall_mem_rationalFunctions b).mp hrat
    have hsum : f₁ = ∑ i, fun x : GL (Fin N) ℂ ↦
        LinearMap.toMatrix b b
          (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition mu) x) i i := by
      funext x
      rw [Finset.sum_apply]
      dsimp only [f₁]
      rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
      rfl
    rw [hsum]
    exact Subalgebra.sum_mem _ fun i _ ↦ hb i i
  have hf₂ : f₂ ∈ TauCeti.Matrix.GeneralLinearGroup.rationalFunctions ℂ N := by
    obtain ⟨Q, hQ⟩ := exists_mvPolynomial_symmetricEval N
      ⟨TauCeti.diagramSchurPoly N ℂ (YoungDiagram.ofPartition mu),
        TauCeti.isSymmetric_diagramSchurPoly N ℂ (YoungDiagram.ofPartition mu)⟩
    refine TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions_le_rationalFunctions
      (TauCeti.Matrix.GeneralLinearGroup.mem_polynomialFunctions.mpr ⟨Q, fun x ↦ ?_⟩)
    rw [← hQ (x : Matrix (Fin N) (Fin N) ℂ), ← schurPoly_def]
  have hunitary : ∀ u : Matrix.unitaryGroup (Fin N) ℂ,
      f₁ (Unitary.toUnits u) = f₂ (Unitary.toUnits u) := fun u ↦ by
    obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom u
    obtain ⟨c, hc⟩ := isConj_iff.mp hz
    have h1 : f₁ (Unitary.toUnits u) =
        MvPolynomial.eval (fun i ↦ ((Circle.toUnits (z i) : ℂˣ) : ℂ))
          (TauCeti.schurPoly (Fin N) ℂ mu) := by
      have hconj : Unitary.toUnits c * Unitary.toUnits u * (Unitary.toUnits c)⁻¹ =
          Unitary.toUnits (TauCeti.unitaryTorusHom (Fin N) z) := by
        rw [← map_inv, ← map_mul, ← map_mul, hc]
      have hchar : Representation.character
          (V := ↥(TauCeti.weylModuleOfShape ℂ N (YoungDiagram.ofPartition mu)).toSubmodule)
          (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition mu))
          (Unitary.toUnits c * Unitary.toUnits u * (Unitary.toUnits c)⁻¹) =
        Representation.character
          (V := ↥(TauCeti.weylModuleOfShape ℂ N (YoungDiagram.ofPartition mu)).toSubmodule)
          (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition mu)) (Unitary.toUnits u) := by
        simp only [Representation.character, map_mul]
        rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      rw [hconj, TauCeti.toUnits_unitaryTorusHom] at hchar
      simpa only [f₁, ← hchar] using TauCeti.char_weylRepOfShape_ofPartition_diagonal ℂ N mu
        (fun i ↦ Circle.toUnits (z i))
    have h2 : f₂ (Unitary.toUnits u) =
        MvPolynomial.eval (fun i ↦ ((Circle.toUnits (z i) : ℂˣ) : ℂ))
          (TauCeti.schurPoly (Fin N) ℂ mu) := by
      have hmat : (TauCeti.unitaryTorusHom (Fin N) z : Matrix (Fin N) (Fin N) ℂ) =
          (c : Matrix (Fin N) (Fin N) ℂ) * (u : Matrix (Fin N) (Fin N) ℂ) *
            star (c : Matrix (Fin N) (Fin N) ℂ) := by
        have hcoe := congrArg Subtype.val hc
        simpa [Unitary.star_eq_inv] using hcoe.symm
      have hsch := schurPoly_unitary_conj N (YoungDiagram.ofPartition mu) c u
      rw [← hmat, TauCeti.coe_unitaryTorusHom, schurPoly_diagonal] at hsch
      have hu_coe : ((Unitary.toUnits u : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
          (u : Matrix (Fin N) (Fin N) ℂ) :=
        rfl
      dsimp only [f₂]
      rw [hu_coe, ← hsch, schurPoly_fin_eq_diagramSchurPoly]
      rfl
    exact h1.trans h2.symm
  exact congrFun
    (TauCeti.Matrix.GeneralLinearGroup.eq_of_mem_rationalFunctions_of_forall_unitary
      hf₁ hf₂ hunitary) g

private theorem char_weylRepOfShape_diagram_eq_matrixSchurPoly (N : ℕ) (lam : YoungDiagram)
    (g : GL (Fin N) ℂ) :
    Representation.character
        (V := ↥(TauCeti.weylModuleOfShape ℂ N lam).toSubmodule)
        (TauCeti.weylRepOfShape ℂ N lam) g =
      schurPoly N lam (g : Matrix (Fin N) (Fin N) ℂ) := by
  obtain ⟨d, mu, rfl⟩ : ∃ (d : ℕ) (mu : d.Partition), YoungDiagram.ofPartition mu = lam :=
    ⟨lam.card, TauCeti.shapePartition lam, TauCeti.ofPartition_shapePartition lam⟩
  exact char_weylRepOfShape_eq_matrixSchurPoly N d mu g

end Matrix

namespace Matrix

section UnitaryHaarAveraging

private noncomputable def weylEuclideanEquiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (hfin : Module.Finite ℂ W) :
    W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
  have : Module.Free ℂ W := Module.Free.of_divisionRing (K := ℂ) (V := W)
  (Module.finBasis ℂ W).equivFun.trans (EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv

private noncomputable def weylUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : TauCeti.IsRationalRep ρ) :
    ContRepresentation ℂ (Matrix.unitaryGroup (Fin N) ℂ)
      (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) :=
  let e := weylEuclideanEquiv hρ.finite
  .ofMonoidHom
    { toFun U := LinearMap.toContinuousLinearMap (e.conj (ρ (Unitary.toUnits U)))
      map_one' := by ext x; simp [LinearEquiv.conj_apply]
      map_mul' U V := by ext x; simp [LinearEquiv.conj_apply, map_mul] }

private theorem continuous_weylUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : TauCeti.IsRationalRep ρ) :
    Continuous (weylUnitaryContRep hρ) := by
  have hfin : Module.Finite ℂ W := hρ.finite
  have hfree : Module.Free ℂ W := Module.Free.of_divisionRing (K := ℂ) (V := W)
  refine continuous_clm_apply.mpr fun y ↦
    (EuclideanSpace.equiv _ ℂ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact hρ.continuous_dual_apply_toUnits ((Module.finBasis ℂ W).coord i)
    ((weylEuclideanEquiv hρ.finite).symm y)

private theorem isIrreducible_weylUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : TauCeti.IsRationalRep ρ)
    (hirrGL : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible (weylUnitaryContRep hρ).toRepresentation := by
  have hirrU : Representation.IsIrreducible
      (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ)) :=
    hρ.isIrreducible_comp_toUnits_iff.mpr hirrGL
  refine Representation.isIrreducible_of_linearEquiv
    (weylEuclideanEquiv hρ.finite) (fun U x ↦ ?_) hirrU
  simp [weylUnitaryContRep, LinearEquiv.conj_apply]

private theorem integral_haarProb_unitaryGroup_rationalRep_character_mul
    {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : TauCeti.IsRationalRep ρ)
    (hirrGL : Representation.IsIrreducible ρ) (gA gB : GL (Fin N) ℂ) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ρ.character (Unitary.toUnits U * gA * (Unitary.toUnits U)⁻¹ * gB)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
      (ρ.character gA * ρ.character gB) / (Module.finrank ℂ W : ℂ) := by
  let V := EuclideanSpace ℂ (Fin (Module.finrank ℂ W))
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have : CompleteSpace (V →L[ℂ] V) := FiniteDimensional.completeSpace ℂ (V →L[ℂ] V)
  let e := weylEuclideanEquiv hρ.finite
  let π : ContRepresentation ℂ (Matrix.unitaryGroup (Fin N) ℂ) V := weylUnitaryContRep hρ
  have hπ : Continuous π := continuous_weylUnitaryContRep hρ
  have hπs : ∀ v : V, Continuous fun U ↦ π U v := continuous_clm_apply.mp hπ
  have hirr : π.toRepresentation.IsIrreducible := isIrreducible_weylUnitaryContRep hρ hirrGL
  let op : GL (Fin N) ℂ → (V →L[ℂ] V) := fun g ↦
    LinearMap.toContinuousLinearMap (e.conj (ρ g))
  have hop_mul : ∀ g₁ g₂ : GL (Fin N) ℂ, op (g₁ * g₂) = (op g₁).comp (op g₂) := by
    intro g₁ g₂
    ext x
    simp [op, LinearEquiv.conj_apply, map_mul]
  have hop_trace : ∀ g : GL (Fin N) ℂ,
      TauCeti.traceCLM ℂ V (op g) = ρ.character g := fun g ↦
    (TauCeti.traceCLM_apply (op g)).trans (LinearMap.trace_conj' (ρ g) e)
  let conjOp : Matrix.unitaryGroup (Fin N) ℂ → (V →L[ℂ] V) := fun U ↦
    (π U⁻¹).comp (((op gA).comp (π U)).comp (op gB))
  have hcont_op : Continuous conjOp :=
    (hπ.comp continuous_inv).clm_comp ((Continuous.clm_comp continuous_const hπ).clm_comp
      continuous_const)
  have hint_op : Integrable conjOp (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
    TauCeti.integrable_continuousMap _ ⟨_, hcont_op⟩
  have havg_op :
      (ContRepresentation.averageOperator π hπs π hπs (op gA)).comp (op gB) =
        ∫ U : Matrix.unitaryGroup (Fin N) ℂ, conjOp U
          ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) := by
    ext v
    have hint_v : Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ conjOp U v)
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
      (ContinuousLinearMap.apply ℂ V v).integrable_comp hint_op
    have happ_v :
        (∫ U : Matrix.unitaryGroup (Fin N) ℂ, conjOp U
            ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ))) v =
          ∫ U : Matrix.unitaryGroup (Fin N) ℂ, conjOp U v
            ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
      ((ContinuousLinearMap.apply ℂ V v).integral_comp_comm hint_op).symm
    rw [ContinuousLinearMap.comp_apply, ContRepresentation.averageOperator_apply, happ_v]
    rfl
  have htrace_avg :
      TauCeti.traceCLM ℂ V
          ((ContRepresentation.averageOperator π hπs π hπs (op gA)).comp (op gB)) =
        ∫ U : Matrix.unitaryGroup (Fin N) ℂ, TauCeti.traceCLM ℂ V (conjOp U)
          ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
    (congrArg (TauCeti.traceCLM ℂ V) havg_op).trans
      ((TauCeti.traceCLM ℂ V).integral_comp_comm hint_op).symm
  have hchar_avg :
      TauCeti.traceCLM ℂ V
          ((ContRepresentation.averageOperator π hπs π hπs (op gA)).comp (op gB)) =
        (ρ.character gA * ρ.character gB) / (Module.finrank ℂ W : ℂ) := by
    rw [ContRepresentation.averageOperator_eq_finrank_inv_mul_trace_smul_id π hπs hirr (op gA),
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, map_smul, smul_eq_mul,
      ← TauCeti.traceCLM_apply (op gA), hop_trace gA, hop_trace gB, finrank_euclideanSpace_fin]
    ring
  have htrace_integrand : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
      TauCeti.traceCLM ℂ V (conjOp U) =
        ρ.character (Unitary.toUnits U⁻¹ * gA * (Unitary.toUnits U⁻¹)⁻¹ * gB) := fun U ↦ by
    have hpiU : ∀ V' : Matrix.unitaryGroup (Fin N) ℂ, π V' = op (Unitary.toUnits V') :=
      fun _ ↦ rfl
    dsimp only [conjOp]
    rw [hpiU U⁻¹, hpiU U, ← hop_mul, ← hop_mul, ← hop_mul, hop_trace, map_inv, inv_inv]
    simp only [mul_assoc]
  have hinv_int :
      (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ρ.character (Unitary.toUnits U * gA * (Unitary.toUnits U)⁻¹ * gB)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ))) =
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ρ.character (Unitary.toUnits U⁻¹ * gA * (Unitary.toUnits U⁻¹)⁻¹ * gB)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
    (MeasureTheory.integral_inv_eq_self (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      ρ.character (Unitary.toUnits U * gA * (Unitary.toUnits U)⁻¹ * gB))
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ))).symm
  rw [hinv_int]
  simp_rw [← htrace_integrand]
  exact htrace_avg.symm.trans hchar_avg

private theorem integral_haarProb_unitaryGroup_schurPoly_mul_gl
    (N : ℕ) (lam : YoungDiagram) (hlam : lam.colLen 0 ≤ N)
    (gA gB : GL (Fin N) ℂ) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        schurPoly N lam
          ((U : Matrix (Fin N) (Fin N) ℂ) * (gA : Matrix (Fin N) (Fin N) ℂ) *
            star (U : Matrix (Fin N) (Fin N) ℂ) * (gB : Matrix (Fin N) (Fin N) ℂ))
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
      (schurPoly N lam (gA : Matrix (Fin N) (Fin N) ℂ) *
        schurPoly N lam (gB : Matrix (Fin N) (Fin N) ℂ)) / schurPoly N lam 1 := by
  have hrat : TauCeti.IsRationalRep (TauCeti.weylRepOfShape ℂ N lam) :=
    (TauCeti.isPolynomialRep_weylRepOfShape N lam).isRationalRep
  have hirrGL : Representation.IsIrreducible
      (V := ↥(TauCeti.weylModuleOfShape ℂ N lam).toSubmodule)
      (TauCeti.weylRepOfShape ℂ N lam) :=
    (TauCeti.isIrreducible_weylRepOfShape_iff (k := ℂ) lam).mpr hlam
  have hint := integral_haarProb_unitaryGroup_rationalRep_character_mul
    (W := ↥(TauCeti.weylModuleOfShape ℂ N lam).toSubmodule)
    (ρ := TauCeti.weylRepOfShape ℂ N lam) hrat hirrGL gA gB
  have hdim : (Module.finrank ℂ ↥(TauCeti.weylModuleOfShape ℂ N lam).toSubmodule : ℂ) =
      schurPoly N lam 1 := by
    rw [TauCeti.finrank_weylModuleOfShape ℂ N lam, schurPoly_one_eq_natCard]
  rw [char_weylRepOfShape_diagram_eq_matrixSchurPoly N lam gA,
    char_weylRepOfShape_diagram_eq_matrixSchurPoly N lam gB, hdim] at hint
  rw [← hint]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [char_weylRepOfShape_diagram_eq_matrixSchurPoly N lam]
  congr 1

private theorem exists_pos_forall_det_add_smul_ne_zero {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      (M + (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det ≠ 0 := by
  classical
  let S : Finset ℝ := (M.charpoly.roots.toFinset.filter (· ≠ 0)).image norm
  refine ⟨if hS : S.Nonempty then S.min' hS else 1, ?_, fun t ht0 htδ hdet ↦ ?_⟩
  · split_ifs with hS
    · obtain ⟨r, hr, hrnorm⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
      rw [← hrnorm]
      exact norm_pos_iff.mpr (Finset.mem_filter.mp hr).2
    · exact one_pos
  · have hmat : M + (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        -(Matrix.scalar (Fin N) (-(t : ℂ)) - M) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    have heval : M.charpoly.eval (-(t : ℂ)) = 0 := by
      rw [Matrix.eval_charpoly]
      have hdet' : (-(Matrix.scalar (Fin N) (-(t : ℂ)) - M)).det = 0 := hmat ▸ hdet
      rw [Matrix.det_neg, mul_eq_zero] at hdet'
      exact hdet'.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hmem : -(t : ℂ) ∈ M.charpoly.roots :=
      (Polynomial.mem_roots M.charpoly_monic.ne_zero).mpr heval
    have hne : (-(t : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht0.ne')
    have htS : t ∈ S := by
      refine Finset.mem_image.mpr ⟨-(t : ℂ),
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, hne⟩, ?_⟩
      simp [abs_of_pos ht0]
    have hS : S.Nonempty := ⟨t, htS⟩
    split_ifs at htδ
    exact absurd (Finset.min'_le S t htS) (not_le_of_gt htδ)

private theorem exists_bound_continuous_unitaryGroup {N : ℕ}
    (F : ℝ → Matrix.unitaryGroup (Fin N) ℂ → ℂ) (hF : Continuous (Function.uncurry F)) :
    ∃ C : ℝ, ∀ (s : ℝ) (U : Matrix.unitaryGroup (Fin N) ℂ),
      s ∈ Set.Icc (0 : ℝ) 1 → ‖F s U‖ ≤ C := by
  have hK_compact : IsCompact
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (Matrix.unitaryGroup (Fin N) ℂ))) :=
    isCompact_Icc.prod isCompact_univ
  have hK_nonempty : (Set.Icc (0 : ℝ) 1 ×ˢ
      (Set.univ : Set (Matrix.unitaryGroup (Fin N) ℂ))).Nonempty :=
    ⟨((0 : ℝ), (1 : Matrix.unitaryGroup (Fin N) ℂ)), ⟨le_rfl, zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨⟨s₀, U₀⟩, _, hs₀U₀⟩ := hK_compact.exists_isMaxOn hK_nonempty hF.norm.continuousOn
  exact ⟨‖F s₀ U₀‖, fun s U hs ↦ hs₀U₀ (a := (s, U)) ⟨hs, Set.mem_univ U⟩⟩

private theorem tendsto_integral_unitaryGroup_of_continuous {N : ℕ}
    (F : ℝ → Matrix.unitaryGroup (Fin N) ℂ → ℂ) (hF : Continuous (Function.uncurry F))
    (t : ℕ → ℝ) (ht0 : ∀ n, 0 ≤ t n) (ht1 : ∀ n, t n ≤ 1)
    (ht_lim : Tendsto t atTop (nhds 0)) :
    Tendsto (fun n ↦ ∫ U, F (t n) U ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)))
      atTop (nhds (∫ U, F 0 U ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)))) := by
  obtain ⟨C, hC⟩ := exists_bound_continuous_unitaryGroup F hF
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_const C)
    (fun n ↦ Eventually.of_forall fun U ↦ hC (t n) U ⟨ht0 n, ht1 n⟩)
    (Eventually.of_forall fun U ↦ ?_)
  exact (hF.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp ht_lim

/-- **Unitary Haar averaging of Schur polynomials (division form)**: when `lam.colLen 0 ≤ N`, for
all complex `N × N` matrices `A` and `B` (including singular matrices),
`∫_{U(N)} s_λ(U A U^* B) dU = s_λ(A) s_λ(B) / s_λ(I_N)`. -/
theorem integral_haarProb_unitaryGroup_schurPoly_mul (N : ℕ) (lam : YoungDiagram)
    (hlam : lam.colLen 0 ≤ N) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        schurPoly N lam
          ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ) * B)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
      (schurPoly N lam A * schurPoly N lam B) / schurPoly N lam 1 := by
  obtain ⟨δA, hδA, hdetA⟩ := exists_pos_forall_det_add_smul_ne_zero A
  obtain ⟨δB, hδB, hdetB⟩ := exists_pos_forall_det_add_smul_ne_zero B
  set δ : ℝ := min 1 (min δA δB)
  have hδ : 0 < δ := lt_min one_pos (lt_min hδA hδB)
  let t : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ div_pos hδ (by positivity)
  have ht_lt : ∀ n : ℕ, t n < δ := fun n ↦
    div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht_tendsto : Tendsto t atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℝ → Matrix.unitaryGroup (Fin N) ℂ → ℂ := fun s U ↦
    schurPoly N lam
      ((U : Matrix (Fin N) (Fin N) ℂ) * (A + (s : ℂ) • 1) *
        star (U : Matrix (Fin N) (Fin N) ℂ) * (B + (s : ℂ) • 1))
  have hF_cont : Continuous (Function.uncurry F) := by
    have hs : Continuous (fun p : ℝ × Matrix.unitaryGroup (Fin N) ℂ ↦ (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    have hU : Continuous (fun p : ℝ × Matrix.unitaryGroup (Fin N) ℂ ↦
        (p.2 : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_subtypeVal.comp continuous_snd
    have hA : Continuous (fun p : ℝ × Matrix.unitaryGroup (Fin N) ℂ ↦
        A + (p.1 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_const.add (hs.smul continuous_const)
    have hB : Continuous (fun p : ℝ × Matrix.unitaryGroup (Fin N) ℂ ↦
        B + (p.1 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_const.add (hs.smul continuous_const)
    exact (continuous_schurPoly N lam).comp (((hU.mul hA).mul (continuous_star.comp hU)).mul hB)
  have htend_int : Tendsto
      (fun n ↦ ∫ U, F (t n) U ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)))
      atTop
      (nhds (∫ U, F 0 U ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)))) :=
    tendsto_integral_unitaryGroup_of_continuous F hF_cont t
      (fun n ↦ (ht_pos n).le) (fun n ↦ (ht_lt n).le.trans (min_le_left _ _)) ht_tendsto
  have heq_n : ∀ n : ℕ,
      (∫ U, F (t n) U ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ))) =
        (schurPoly N lam (A + (t n : ℂ) • 1) * schurPoly N lam (B + (t n : ℂ) • 1)) /
          schurPoly N lam 1 := fun n ↦ by
    have hA_unit : IsUnit (A + (t n : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) :=
      (_root_.Matrix.isUnit_iff_isUnit_det _).mpr
        (Ne.isUnit (hdetA (t n) (ht_pos n) ((ht_lt n).trans_le
          ((min_le_right _ _).trans (min_le_left _ _)))))
    have hB_unit : IsUnit (B + (t n : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) :=
      (_root_.Matrix.isUnit_iff_isUnit_det _).mpr
        (Ne.isUnit (hdetB (t n) (ht_pos n) ((ht_lt n).trans_le
          ((min_le_right _ _).trans (min_le_right _ _)))))
    obtain ⟨gA, hgA⟩ : ∃ g : GL (Fin N) ℂ,
        (g : Matrix (Fin N) (Fin N) ℂ) = A + (t n : ℂ) • 1 :=
      ⟨hA_unit.unit, hA_unit.unit_spec⟩
    obtain ⟨gB, hgB⟩ : ∃ g : GL (Fin N) ℂ,
        (g : Matrix (Fin N) (Fin N) ℂ) = B + (t n : ℂ) • 1 :=
      ⟨hB_unit.unit, hB_unit.unit_spec⟩
    dsimp only [F]
    rw [← hgA, ← hgB]
    exact integral_haarProb_unitaryGroup_schurPoly_mul_gl N lam hlam gA gB
  have htend_rhs : Tendsto
      (fun n ↦ (schurPoly N lam (A + (t n : ℂ) • 1) *
        schurPoly N lam (B + (t n : ℂ) • 1)) / schurPoly N lam 1)
      atTop
      (nhds ((schurPoly N lam A * schurPoly N lam B) / schurPoly N lam 1)) := by
    have hcontA : Continuous (fun s : ℝ ↦ schurPoly N lam (A + (s : ℂ) • 1)) :=
      (continuous_schurPoly N lam).comp
        (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
    have hcontB : Continuous (fun s : ℝ ↦ schurPoly N lam (B + (s : ℂ) • 1)) :=
      (continuous_schurPoly N lam).comp
        (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
    have h0A : (fun s : ℝ ↦ schurPoly N lam (A + (s : ℂ) • 1)) 0 = schurPoly N lam A := by
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
    have h0B : (fun s : ℝ ↦ schurPoly N lam (B + (s : ℂ) • 1)) 0 = schurPoly N lam B := by
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
    have hlimA : Tendsto (fun n ↦ schurPoly N lam (A + (t n : ℂ) • 1)) atTop
        (nhds (schurPoly N lam A)) :=
      h0A ▸ hcontA.continuousAt.tendsto.comp ht_tendsto
    have hlimB : Tendsto (fun n ↦ schurPoly N lam (B + (t n : ℂ) • 1)) atTop
        (nhds (schurPoly N lam B)) :=
      h0B ▸ hcontB.continuousAt.tendsto.comp ht_tendsto
    exact (hlimA.mul hlimB).div_const (schurPoly N lam 1)
  have htend_int' : Tendsto
      (fun n ↦ (schurPoly N lam (A + (t n : ℂ) • 1) *
        schurPoly N lam (B + (t n : ℂ) • 1)) / schurPoly N lam 1)
      atTop
      (nhds (∫ U, F 0 U ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)))) := by
    rw [← funext heq_n]
    exact htend_int
  have hF0 : (fun U ↦ F 0 U) = fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      schurPoly N lam
        ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ) * B) := by
    funext U
    simp only [F, Complex.ofReal_zero, zero_smul, add_zero]
  rw [← hF0]
  exact tendsto_nhds_unique htend_int' htend_rhs

/-- **Unitary Haar averaging of Schur polynomials (cleared-denominator form)**: for all `N : ℕ`,
`lam : YoungDiagram`, and all `A B : Matrix (Fin N) (Fin N) ℂ`,
`s_λ(I_N) · ∫_{U(N)} s_λ(U A U^* B) dU = s_λ(A) · s_λ(B)`. -/
theorem integral_haarProb_unitaryGroup_schurPoly_mul_eq (N : ℕ) (lam : YoungDiagram)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    schurPoly N lam 1 *
        ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          schurPoly N lam
            ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ) * B)
          ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
      schurPoly N lam A * schurPoly N lam B := by
  rcases le_or_gt (lam.colLen 0) N with hlam | hlam
  · rw [integral_haarProb_unitaryGroup_schurPoly_mul N lam hlam A B,
      mul_div_cancel₀ _ (schurPoly_one_ne_zero hlam)]
  · rw [schurPoly_eq_zero_of_lt_colLen hlam 1, schurPoly_eq_zero_of_lt_colLen hlam A,
      schurPoly_eq_zero_of_lt_colLen hlam B, zero_mul, zero_mul]

end UnitaryHaarAveraging

/-! ### Non-vacuity and sharpness witnesses for `N = 2` -/

section Witnesses

private theorem eval_diagramSchurPoly_fin_two_indiscrete (d : ℕ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval x
        (TauCeti.diagramSchurPoly 2 ℂ (YoungDiagram.ofPartition (Nat.Partition.indiscrete d))) =
      ∑ i ∈ Finset.range (d + 1), x 0 ^ i * x 1 ^ (d - i) := by
  have h := TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one (R := ℂ) (N := 2)
    (YoungDiagram.colLen_ofPartition_indiscrete_le_one d)
  rw [YoungDiagram.card_ofPartition] at h
  rw [h, TauCeti.eval_hsymm_fin_two]

private theorem eval_diagramSchurPoly_fin_two_ones_two (x : Fin 2 → ℂ) :
    MvPolynomial.eval x
        (TauCeti.diagramSchurPoly 2 ℂ
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))) =
      x 0 * x 1 := by
  have h := TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one (R := ℂ) (N := 2)
    (YoungDiagram.rowLen_ofPartition_ones_le_one 2 0)
  rw [YoungDiagram.card_ofPartition] at h
  rw [h, MvPolynomial.esymm, map_sum]
  have huniv : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} :=
    Finset.powersetCard_self Finset.univ
  rw [huniv, Finset.sum_singleton, map_prod, Fin.prod_univ_two, MvPolynomial.eval_X,
    MvPolynomial.eval_X]

/-- Explicit non-diagonal `2 × 2` test matrix `[[1, 2], [3, 4]]` for rank-`2` witnesses. -/
noncomputable def finTwoWitnessMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 3 else 4)

/-- Explicit non-diagonal orthogonal rank-`1` projector `[[1/2, 1/2], [1/2, 1/2]]` in `2 × 2`. -/
noncomputable def finTwoRankOneProjector : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℂ)

private theorem isConj_finTwoRankOneProjector :
    IsConj finTwoRankOneProjector
      (Matrix.diagonal fun i : Fin 2 ↦ if (i : ℕ) < 1 then (1 : ℂ) else 0) := by
  let gMat : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else -1) else 1
  let gInv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (1 / 2 : ℂ) else (if j = 0 then -1 / 2 else 1 / 2)
  have h1 : gMat * gInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gMat, gInv, Matrix.mul_apply] <;> norm_num
  have h2 : gInv * gMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gMat, gInv, Matrix.mul_apply] <;> norm_num
  let g : GL (Fin 2) ℂ := ⟨gMat, gInv, h1, h2⟩
  refine ⟨g⁻¹, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, gMat, gInv, finTwoRankOneProjector, Matrix.mul_apply] <;> norm_num

/-- Non-vacuity witness for `Matrix.schurPoly` in dimension `N = 2` on the symmetric-square shape
`(2)`: `s_{(2)}(diag(2, 3)) = 19 ≠ 0` and `s_{(2)}(I_2) = 3`. -/
theorem schurPoly_fin_two_witness :
    schurPoly 2 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2))
        (Matrix.diagonal ![2, 3]) = 19 ∧
      schurPoly 2 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)) 1 = 3 := by
  rw [schurPoly_diagonal, schurPoly_one, eval_diagramSchurPoly_fin_two_indiscrete,
    eval_diagramSchurPoly_fin_two_indiscrete]
  simp [Finset.sum_range_succ]
  norm_num

/-- Non-vacuity witness for `Matrix.schurPoly_projector` on a non-diagonal rank-`1` projector in
`2 × 2`: `s_{(2)}(P) = 1` and `s_{(1,1)}(P) = 0`. -/
theorem schurPoly_projector_fin_two_witness :
    schurPoly 2 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2))
        finTwoRankOneProjector = 1 ∧
      schurPoly 2 (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))
        finTwoRankOneProjector = 0 := by
  refine ⟨?_, ?_⟩
  · rw [schurPoly_projector (by norm_num : 1 ≤ 2) _ isConj_finTwoRankOneProjector]
    have h := TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one (R := ℂ) (N := 1)
      (YoungDiagram.colLen_ofPartition_indiscrete_le_one 2)
    rw [YoungDiagram.card_ofPartition] at h
    rw [h, TauCeti.eval_hsymm, Fintype.sum_unique]
    simp
  · rw [schurPoly_projector (by norm_num : 1 ≤ 2) _ isConj_finTwoRankOneProjector]
    have hlt : 1 < (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).colLen 0 := by
      rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
        Multiset.card_replicate]
      norm_num
    rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hlt, map_zero]

/-- Non-vacuity witness for `Matrix.trace_pow_eq_sum_schurPoly` at `N = 2`, `n = 2` on a
non-diagonal matrix: `tr(A²) = 29 = 1 · 27 + (-1) · (-2)`. -/
theorem trace_pow_eq_sum_schurPoly_fin_two_witness :
    (finTwoWitnessMatrix ^ 2).trace = 29 ∧
      TauCeti.spechtCharValue (Nat.Partition.indiscrete 2) (Nat.Partition.indiscrete 2) = 1 ∧
      TauCeti.spechtCharValue (TauCeti.Nat.Partition.ones 2) (Nat.Partition.indiscrete 2) = -1 ∧
      schurPoly 2 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2))
        finTwoWitnessMatrix = 27 ∧
      schurPoly 2 (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))
        finTwoWitnessMatrix = -2 := by
  have htr : (finTwoWitnessMatrix ^ 2).trace = 29 := by
    rw [sq, Matrix.trace]
    simp [finTwoWitnessMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdet : finTwoWitnessMatrix.det = -2 := by
    rw [Matrix.det_fin_two]
    simp [finTwoWitnessMatrix]
    norm_num
  have htr1 : finTwoWitnessMatrix.trace = 5 := by
    simp [finTwoWitnessMatrix, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hspecht :
      TauCeti.spechtCharValue (Nat.Partition.indiscrete 2) (Nat.Partition.indiscrete 2) = 1 ∧
        TauCeti.spechtCharValue
          (TauCeti.Nat.Partition.ones 2) (Nat.Partition.indiscrete 2) = -1 := by
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_partition_eq (α := Fin 2) (Nat.Partition.indiscrete 2)
    have hne1 : σ ≠ 1 := by
      rintro rfl
      have hparts := congrArg Nat.Partition.parts hσ
      rw [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one] at hparts
      have hcard := congrArg Multiset.card hparts
      simp at hcard
    have hswap : σ = Equiv.swap 0 1 := by
      have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      ext i
      fin_cases i
      · rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0
        · rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
          · exact absurd (h0.trans h1.symm) h01
          · exact absurd (Equiv.ext fun j ↦ by fin_cases j <;> simp [h0, h1]) hne1
        · simp [h0]
      · rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0
        · rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
          · exact absurd (h0.trans h1.symm) h01
          · exact absurd (Equiv.ext fun j ↦ by fin_cases j <;> simp [h0, h1]) hne1
        · rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
          · simp [h1]
          · exact absurd (h0.trans h1.symm) h01
    have hconj : ConjClasses.mk σ =
        TauCeti.partitionEquivConjClasses 2 (Nat.Partition.indiscrete 2) := by
      apply TauCeti.permConjClassPartition_injective
      rw [TauCeti.permConjClassPartition_mk,
        TauCeti.permConjClassPartition_partitionEquivConjClasses]
      exact Nat.Partition.ext (by rw [TauCeti.parts_equivCast (Fintype.card_fin 2).symm, hσ])
    rw [TauCeti.spechtCharValue_eq_spechtChar _ _ hconj,
      TauCeti.spechtCharValue_eq_spechtChar _ _ hconj,
      TauCeti.spechtChar_indiscrete, TauCeti.spechtChar_ones, hswap]
    decide
  have heval_ind2 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      schurPoly 2 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)) A =
        A.trace ^ 2 - A.det := fun A ↦ by
    obtain ⟨Q, hQ⟩ := exists_mvPolynomial_symmetricEval 2
      ⟨TauCeti.diagramSchurPoly 2 ℂ (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)),
        TauCeti.isSymmetric_diagramSchurPoly 2 ℂ _⟩
    let Q' : MvPolynomial (Fin 2 × Fin 2) ℂ :=
      (Matrix.mvPolynomialX (Fin 2) (Fin 2) ℂ).trace ^ 2 -
        (Matrix.mvPolynomialX (Fin 2) (Fin 2) ℂ).det
    have hQ' : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        M.trace ^ 2 - M.det = MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) Q' := fun M ↦ by
      simp [Q', Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    have hQeq : Q = Q' := eq_mvPolynomial_of_unitary_diagonal Q Q' fun V' d ↦ by
      let U : Matrix (Fin 2) (Fin 2) ℂ :=
        (V' : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal d * star (V' : Matrix (Fin 2) (Fin 2) ℂ)
      rw [← hQ U, ← hQ' U]
      dsimp only [U]
      rw [← schurPoly_def, schurPoly_unitary_conj, schurPoly_diagonal,
        eval_diagramSchurPoly_fin_two_indiscrete, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.det_mul, Matrix.det_mul,
        mul_comm (V' : Matrix (Fin 2) (Fin 2) ℂ).det, mul_assoc, ← Matrix.det_mul,
        ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one, mul_one,
        Matrix.trace_diagonal, Matrix.det_diagonal]
      simp [Finset.sum_range_succ, Fin.prod_univ_two, Fin.sum_univ_two]
      ring
    rw [schurPoly_def, hQ A, hQeq, ← hQ' A]
  have heval_ones2 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      schurPoly 2 (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)) A = A.det := fun A ↦ by
    obtain ⟨Q, hQ⟩ := exists_mvPolynomial_symmetricEval 2
      ⟨TauCeti.diagramSchurPoly 2 ℂ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)),
        TauCeti.isSymmetric_diagramSchurPoly 2 ℂ _⟩
    let Q' : MvPolynomial (Fin 2 × Fin 2) ℂ := (Matrix.mvPolynomialX (Fin 2) (Fin 2) ℂ).det
    have hQ' : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        M.det = MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) Q' := fun M ↦ by
      simp [Q', Matrix.det_fin_two]
    have hQeq : Q = Q' := eq_mvPolynomial_of_unitary_diagonal Q Q' fun V' d ↦ by
      let U : Matrix (Fin 2) (Fin 2) ℂ :=
        (V' : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal d * star (V' : Matrix (Fin 2) (Fin 2) ℂ)
      rw [← hQ U, ← hQ' U]
      dsimp only [U]
      rw [← schurPoly_def, schurPoly_unitary_conj, schurPoly_diagonal,
        eval_diagramSchurPoly_fin_two_ones_two, Matrix.det_mul, Matrix.det_mul,
        mul_comm (V' : Matrix (Fin 2) (Fin 2) ℂ).det, mul_assoc, ← Matrix.det_mul,
        ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one, mul_one,
        Matrix.det_diagonal, Fin.prod_univ_two]
    rw [schurPoly_def, hQ A, hQeq, ← hQ' A]
  refine ⟨htr, hspecht.1, hspecht.2, ?_, ?_⟩
  · rw [heval_ind2, htr1, hdet]
    norm_num
  · rw [heval_ones2, hdet]

/-- Non-vacuity witness for `Matrix.integral_haarProb_unitaryGroup_schurPoly_mul` in dimension
`N = 2` on the singular rank-`1` projector `P` and symmetric-square representation `(2)`:
`∫_{U(2)} s_{(2)}(U P U^* P) dU = 1 / 3`. -/
theorem integral_haarProb_unitaryGroup_schurPoly_mul_fin_two_witness :
    ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
        schurPoly 2 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2))
          ((U : Matrix (Fin 2) (Fin 2) ℂ) * finTwoRankOneProjector *
            star (U : Matrix (Fin 2) (Fin 2) ℂ) * finTwoRankOneProjector)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) =
      1 / 3 := by
  have hcol : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)).colLen 0 ≤ 2 :=
    (YoungDiagram.colLen_ofPartition_indiscrete_le_one 2).trans (by norm_num)
  rw [integral_haarProb_unitaryGroup_schurPoly_mul 2 _ hcol,
    schurPoly_projector_fin_two_witness.1, schurPoly_fin_two_witness.2, mul_one]

/-- Sharpness witness in dimension `N = 2`: the single-column partition `(1, 1, 1)` has
`colLen 0 = 3 > 2`, so `Matrix.schurPoly 2` vanishes identically on all `2 × 2` matrices
(including `1`). -/
theorem schurPoly_fin_two_ones_three_eq_zero (A : Matrix (Fin 2) (Fin 2) ℂ) :
    schurPoly 2 (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)) A = 0 := by
  have hlt : 2 < (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)).colLen 0 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
    norm_num
  exact schurPoly_eq_zero_of_lt_colLen hlt A

end Witnesses

end Matrix
