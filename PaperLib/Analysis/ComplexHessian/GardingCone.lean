/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.NonlinearPotentialPDE.GardingConeDuality
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Hermitian Gårding Cones and the Complex $m$-Hessian Operator

Elementary symmetric invariants `Complex.hermitianElemSymm` of complex $n \times n$ matrices,
closed and open Hermitian Gårding cones `Complex.IsHermitianGarding` and
`Complex.IsStrictHermitianGarding`, Hermitian Gårding monotonicity under positive semidefinite
addition, and the complex $m$-Hessian differential operator `Complex.complexHessianOp` on
`EuclideanSpace ℂ (Fin n)` with its $m = 1$ Laplacian bridge.

## Main declarations

* **Hermitian elementary symmetric invariants**: `Complex.hermitianElemSymm`,
  `Complex.hermitianElemSymm_one`, `Complex.hermitianElemSymm_self`,
  `Complex.hermitianElemSymm_one_matrix`, `Complex.hermitianElemSymm_zero_matrix`,
  `Complex.hermitianElemSymm_smul`, `Complex.hermitianElemSymm_conj_unitary`,
  `Complex.hermitianElemSymm_map_ofReal`, `Complex.hermitianElemSymm_diagonal`,
  `Complex.hermitianElemSymm_eq_sum_eigenvalues`.
* **Hermitian Gårding cones & PSD monotonicity**: `Complex.IsHermitianGarding`,
  `Complex.IsStrictHermitianGarding`, `Complex.IsHermitianGarding.mono_order`,
  `Complex.isHermitianGarding_of_posSemidef`, `Complex.isStrictHermitianGarding_of_posDef`,
  `Complex.IsHermitianGarding.smul`, `Complex.IsHermitianGarding.conj_unitary`,
  `Complex.IsHermitianGarding.add_posSemidef`, `Complex.hermitianElemSymm_le_add_posSemidef`.
* **Complex $m$-Hessian operator**: `Complex.complexHessianOp`, `Complex.complexHessianOp_const`,
  `Complex.complexHessianOp_zero`, `Complex.complexHessianOp_norm_sq`,
  `Complex.complexHessianOp_add_const`, `Complex.complexHessianOp_smul`,
  `Complex.complexHessianOp_one_eq_quarter_laplacian`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset Matrix Polynomial
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Matrix Topology

namespace Complex

/-! ### Hermitian Elementary Symmetric Invariants -/

section HermitianElemSymm

variable {n : ℕ}

/-- The $k$-th real-part elementary symmetric invariant of an $n \times n$ complex matrix $A$:
$\mathrm{Re}\bigl((-1)^k [X^{n - k}] \chi_A(X)\bigr)$ for $k \le n$ and $0$ for $k > n$.
For Hermitian $A$, this equals the $k$-th elementary symmetric polynomial of its real eigenvalues.
-/
def hermitianElemSymm (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  if k ≤ n then ((-1 : ℂ) ^ k * A.charpoly.coeff (n - k)).re else 0

/-- Explicit unfolding of `Complex.hermitianElemSymm`. -/
theorem hermitianElemSymm_def (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianElemSymm k A =
      if k ≤ n then ((-1 : ℂ) ^ k * A.charpoly.coeff (n - k)).re else 0 := rfl

/-- Evaluation of `Complex.hermitianElemSymm` when `k ≤ n`. -/
theorem hermitianElemSymm_of_le {k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianElemSymm k A = ((-1 : ℂ) ^ k * A.charpoly.coeff (n - k)).re := by
  simp [hermitianElemSymm_def, hk]

/-- For `n < k`, `Complex.hermitianElemSymm k A` vanishes. -/
@[simp]
theorem hermitianElemSymm_of_gt {k : ℕ} (hk : n < k) (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianElemSymm k A = 0 := by
  simp [hermitianElemSymm_def, Nat.not_le.mpr hk]

/-- The `0`-th Hermitian elementary symmetric invariant is identically `1`. -/
@[simp]
theorem hermitianElemSymm_zero (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianElemSymm 0 A = 1 := by
  rw [hermitianElemSymm_of_le (Nat.zero_le n)]
  have hdeg : A.charpoly.natDegree = n := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hlead : A.charpoly.coeff n = 1 :=
    (congrArg A.charpoly.coeff hdeg.symm).trans A.charpoly_monic.leadingCoeff
  simp [hlead]

/-- For `1 ≤ n`, the `1`-st Hermitian elementary symmetric invariant equals the real part of the
trace. -/
theorem hermitianElemSymm_one (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianElemSymm 1 A = A.trace.re := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rw [hermitianElemSymm_of_le hn]
  have htr : A.trace = -A.charpoly.coeff (n - 1) := by
    simpa using Matrix.trace_eq_neg_charpoly_coeff A
  simp [htr]

/-- The `n`-th Hermitian elementary symmetric invariant equals the real part of the determinant. -/
theorem hermitianElemSymm_self (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianElemSymm n A = A.det.re := by
  rw [hermitianElemSymm_of_le le_rfl, Nat.sub_self]
  have hdet : (-1 : ℂ) ^ n * A.charpoly.coeff 0 = A.det := by
    simpa using (Matrix.det_eq_sign_charpoly_coeff A).symm
  rw [hdet]

/-- For `1 ≤ k`, the `k`-th Hermitian elementary symmetric invariant of the zero matrix vanishes.
-/
@[simp]
theorem hermitianElemSymm_zero_matrix {k : ℕ} (hk : 1 ≤ k) :
    hermitianElemSymm k (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  by_cases hkn : k ≤ n
  · rw [hermitianElemSymm_of_le hkn, Matrix.charpoly_zero, Fintype.card_fin, Polynomial.coeff_X_pow]
    have hne : n - k ≠ n := by omega
    simp [hne]
  · exact hermitianElemSymm_of_gt (Nat.lt_of_not_ge hkn) 0

/-- Real scalar homogeneity of `Complex.hermitianElemSymm`:
`S_k(c A) = c ^ k * S_k(A)` for every real `c` and complex matrix `A`. -/
theorem hermitianElemSymm_smul (k : ℕ) (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianElemSymm k ((c : ℂ) • A) = c ^ k * hermitianElemSymm k A := by
  by_cases hkn : k ≤ n
  · rcases eq_or_ne c 0 with rfl | hc
    · simp only [Complex.ofReal_zero, zero_smul]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · rw [hermitianElemSymm_zero_matrix hk1, zero_pow hk1.ne', zero_mul]
    · have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      have hch : ∀ w : ℂ,
          ((c : ℂ) • A).charpoly.eval ((c : ℂ) * w) = (c : ℂ) ^ n * A.charpoly.eval w := by
        intro w
        rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
        have hmat : Matrix.scalar (Fin n) ((c : ℂ) * w) - (c : ℂ) • A =
            (c : ℂ) • (Matrix.scalar (Fin n) w - A) := by
          ext i j
          by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply, mul_sub]
        rw [hmat, Matrix.det_smul, Fintype.card_fin]
      let p₁ : Polynomial ℂ := ((c : ℂ) • A).charpoly.comp (Polynomial.C (c : ℂ) * Polynomial.X)
      let p₂ : Polynomial ℂ := Polynomial.C ((c : ℂ) ^ n) * A.charpoly
      have hp : p₁ = p₂ := Polynomial.funext fun w ↦ by
        simp only [p₁, p₂, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        exact hch w
      have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (n - k)) hp
      have hcomp : p₁.coeff (n - k) = (c : ℂ) ^ (n - k) * ((c : ℂ) • A).charpoly.coeff (n - k) := by
        simp only [p₁]
        rw [Polynomial.comp_C_mul_X_coeff]
        ring
      rw [hcomp, Polynomial.coeff_C_mul] at hcoeff
      have hmul : (c : ℂ) ^ (n - k) * ((c : ℂ) • A).charpoly.coeff (n - k) =
          (c : ℂ) ^ (n - k) * ((c : ℂ) ^ k * A.charpoly.coeff (n - k)) := by
        rw [hcoeff, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]
      have hfin := mul_left_cancel₀ (pow_ne_zero (n - k) hcc) hmul
      rw [hermitianElemSymm_of_le hkn, hermitianElemSymm_of_le hkn, hfin]
      have hre : ((-1 : ℂ) ^ k * ((c : ℂ) ^ k * A.charpoly.coeff (n - k))).re =
          ((c ^ k : ℝ) * ((-1 : ℂ) ^ k * A.charpoly.coeff (n - k))).re := by
        congr 1; push_cast; ring
      rw [hre, Complex.re_ofReal_mul]
  · rw [hermitianElemSymm_of_gt (Nat.lt_of_not_ge hkn),
      hermitianElemSymm_of_gt (Nat.lt_of_not_ge hkn), mul_zero]

/-- Unitary conjugation invariance of `Complex.hermitianElemSymm`. -/
theorem hermitianElemSymm_conj_unitary (k : ℕ) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianElemSymm k (U * A * star U) = hermitianElemSymm k A := by
  have hch : (U * A * star U).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hU, one_mul]
  simp only [hermitianElemSymm_def, hch]

/-- Unitary conjugation invariance in `star U * A * U` form. -/
theorem hermitianElemSymm_conj_star_unitary (k : ℕ) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianElemSymm k (star U * A * U) = hermitianElemSymm k A := by
  have hch : (star U * A * U).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU, one_mul]
  simp only [hermitianElemSymm_def, hch]

/-- Agreement with `TauCeti.PDE.elemSymmMatrix` on real matrices embedded into `ℂ`. -/
theorem hermitianElemSymm_map_ofReal (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    hermitianElemSymm k (A.map Complex.ofReal) = TauCeti.PDE.elemSymmMatrix k A := by
  by_cases hkn : k ≤ n
  · rw [hermitianElemSymm_of_le hkn, TauCeti.PDE.elemSymmMatrix_of_le hkn]
    have hmap := Matrix.charpoly_map A Complex.ofRealHom
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (n - k)) hmap
    rw [Polynomial.coeff_map] at hc
    change ((-1 : ℂ) ^ k * (A.map Complex.ofRealHom).charpoly.coeff (n - k)).re = _
    rw [hc]
    have hcast : (-1 : ℂ) ^ k * Complex.ofRealHom (A.charpoly.coeff (n - k)) =
        (((-1 : ℝ) ^ k * A.charpoly.coeff (n - k) : ℝ) : ℂ) := by
      change (-1 : ℂ) ^ k * (A.charpoly.coeff (n - k) : ℂ) = _
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  · rw [hermitianElemSymm_of_gt (Nat.lt_of_not_ge hkn),
      TauCeti.PDE.elemSymmMatrix_of_gt (Nat.lt_of_not_ge hkn)]

/-- Elementary symmetric formula for real diagonal matrices embedded in `ℂ`. -/
theorem hermitianElemSymm_diagonal (k : ℕ) (d : Fin n → ℝ) :
    hermitianElemSymm k (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      ∑ s ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ s, d i := by
  set s : Multiset ℂ := Finset.univ.val.map fun i ↦ (d i : ℂ)
  have hcard : Multiset.card s = n := by simp [s]
  by_cases hkn : k ≤ n
  · rw [hermitianElemSymm_of_le hkn]
    have hpoly : (Matrix.diagonal fun i ↦ (d i : ℂ)).charpoly =
        (s.map fun t : ℂ ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [Matrix.charpoly_diagonal]
      simp [s, Finset.prod_eq_multiset_prod, Function.comp_def]
    rw [hpoly, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hkn, ← mul_assoc,
      ← mul_pow]
    simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul, s, Finset.esymm_map_val]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hprod : (∏ i ∈ t, (d i : ℂ)) = ((∏ i ∈ t, d i : ℝ) : ℂ) := by push_cast; rfl
    rw [hprod, Complex.ofReal_re]
  · rw [hermitianElemSymm_of_gt (Nat.lt_of_not_ge hkn)]
    have hemp : Finset.powersetCard k (Finset.univ : Finset (Fin n)) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge hkn)
    rw [hemp, Finset.sum_empty]

/-- **Spectral formula for Hermitian matrices**: for any Hermitian matrix `A`,
`hermitianElemSymm k A` equals the `k`-th elementary symmetric polynomial of its eigenvalues. -/
theorem hermitianElemSymm_eq_sum_eigenvalues {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (k : ℕ) :
    hermitianElemSymm k A = ∑ s ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ s, hA.eigenvalues i := by
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [hermitianElemSymm_conj_unitary k hA.eigenvectorUnitary.property, hermitianElemSymm_diagonal]

/-- The `k`-th Hermitian elementary symmetric invariant of the identity matrix is `n.choose k`. -/
@[simp]
theorem hermitianElemSymm_one_matrix (k : ℕ) :
    hermitianElemSymm k (1 : Matrix (Fin n) (Fin n) ℂ) = (n.choose k : ℝ) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal fun _ : Fin n ↦ ((1 : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [h1, hermitianElemSymm_diagonal]
  simp [Finset.card_powersetCard]

end HermitianElemSymm

/-! ### Hermitian Gårding Cones and Positive Semidefinite Monotonicity -/

section HermitianGardingCone

variable {n : ℕ}

/-- The closed Hermitian Gårding cone $\overline{\Gamma}_m$: Hermitian $n \times n$ complex
matrices $A$ with `0 ≤ hermitianElemSymm j A` for all `1 ≤ j ≤ m`. -/
def IsHermitianGarding (m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 ≤ hermitianElemSymm j A

/-- Explicit unfolding of `Complex.IsHermitianGarding`. -/
theorem isHermitianGarding_def (m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    IsHermitianGarding m A =
      (A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 ≤ hermitianElemSymm j A) := rfl

/-- Characterization of `Complex.IsHermitianGarding`. -/
@[simp]
theorem isHermitianGarding_iff (m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    IsHermitianGarding m A ↔
      A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 ≤ hermitianElemSymm j A := Iff.rfl

/-- The open (strict) Hermitian Gårding cone $\Gamma_m$: Hermitian $n \times n$ complex
matrices $A$ with `0 < hermitianElemSymm j A` for all `1 ≤ j ≤ m`. -/
def IsStrictHermitianGarding (m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 < hermitianElemSymm j A

/-- Explicit unfolding of `Complex.IsStrictHermitianGarding`. -/
theorem isStrictHermitianGarding_def (m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    IsStrictHermitianGarding m A =
      (A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 < hermitianElemSymm j A) := rfl

/-- Characterization of `Complex.IsStrictHermitianGarding`. -/
@[simp]
theorem isStrictHermitianGarding_iff (m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    IsStrictHermitianGarding m A ↔
      A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 < hermitianElemSymm j A := Iff.rfl

/-- Every matrix in the open Hermitian Gårding cone lies in the closed cone. -/
theorem IsStrictHermitianGarding.isHermitianGarding {m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsStrictHermitianGarding m A) : IsHermitianGarding m A :=
  ⟨hA.1, fun j hj1 hjm ↦ (hA.2 j hj1 hjm).le⟩

/-- Order monotonicity of closed Hermitian Gårding cones: $\overline{\Gamma}_{m_2} \subseteq
\overline{\Gamma}_{m_1}$ for `m₁ ≤ m₂`. -/
theorem IsHermitianGarding.mono_order {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsHermitianGarding m₂ A) : IsHermitianGarding m₁ A :=
  ⟨hA.1, fun j hj1 hjm ↦ hA.2 j hj1 (hjm.trans hm)⟩

/-- Order monotonicity of open Hermitian Gårding cones: $\Gamma_{m_2} \subseteq \Gamma_{m_1}$
for `m₁ ≤ m₂`. -/
theorem IsStrictHermitianGarding.mono_order {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsStrictHermitianGarding m₂ A) :
    IsStrictHermitianGarding m₁ A :=
  ⟨hA.1, fun j hj1 hjm ↦ hA.2 j hj1 (hjm.trans hm)⟩

/-- The zero matrix belongs to $\overline{\Gamma}_m$ for every `m`. -/
theorem isHermitianGarding_zero (m : ℕ) :
    IsHermitianGarding m (0 : Matrix (Fin n) (Fin n) ℂ) :=
  ⟨Matrix.isHermitian_zero, fun _ hj _ ↦ by rw [hermitianElemSymm_zero_matrix hj]⟩

/-- The identity matrix belongs to $\overline{\Gamma}_m$ for every `m`. -/
theorem isHermitianGarding_one_matrix (m : ℕ) :
    IsHermitianGarding m (1 : Matrix (Fin n) (Fin n) ℂ) :=
  ⟨Matrix.isHermitian_one, fun j _ _ ↦ by
    rw [hermitianElemSymm_one_matrix]; exact Nat.cast_nonneg _⟩

/-- The identity matrix belongs to $\Gamma_m$ whenever `m ≤ n`. -/
theorem isStrictHermitianGarding_one_matrix {m : ℕ} (hm : m ≤ n) :
    IsStrictHermitianGarding m (1 : Matrix (Fin n) (Fin n) ℂ) :=
  ⟨Matrix.isHermitian_one, fun j _ hjm ↦ by
    rw [hermitianElemSymm_one_matrix]
    exact Nat.cast_pos.mpr (Nat.choose_pos (hjm.trans hm))⟩

/-- Every Hermitian positive semidefinite matrix belongs to $\overline{\Gamma}_m$. -/
theorem isHermitianGarding_of_posSemidef (m : ℕ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : IsHermitianGarding m A := by
  refine ⟨hA.isHermitian, fun j _ _ ↦ ?_⟩
  rw [hermitianElemSymm_eq_sum_eigenvalues hA.isHermitian]
  exact Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun i _ ↦ hA.eigenvalues_nonneg i

/-- Every Hermitian positive definite matrix belongs to $\Gamma_m$ whenever `m ≤ n`. -/
theorem isStrictHermitianGarding_of_posDef {m : ℕ} (hm : m ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) : IsStrictHermitianGarding m A := by
  refine ⟨hA.isHermitian, fun j _ hjm ↦ ?_⟩
  rw [hermitianElemSymm_eq_sum_eigenvalues hA.isHermitian]
  have hne : (Finset.powersetCard j (Finset.univ : Finset (Fin n))).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.powersetCard_eq_empty]
    simpa using Nat.not_lt_of_ge (hjm.trans hm)
  exact Finset.sum_pos (fun s _ ↦ Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i) hne

/-- Nonnegative real scaling preserves the closed Hermitian Gårding cone. -/
theorem IsHermitianGarding.smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsHermitianGarding m A) : IsHermitianGarding m ((c : ℂ) • A) := by
  refine ⟨hA.1.smul (by simp [IsSelfAdjoint]), fun j hj1 hjm ↦ ?_⟩
  rw [hermitianElemSymm_smul]
  exact mul_nonneg (pow_nonneg hc j) (hA.2 j hj1 hjm)

/-- Positive real scaling preserves the open Hermitian Gårding cone. -/
theorem IsStrictHermitianGarding.smul {m : ℕ} {c : ℝ} (hc : 0 < c) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsStrictHermitianGarding m A) : IsStrictHermitianGarding m ((c : ℂ) • A) := by
  refine ⟨hA.1.smul (by simp [IsSelfAdjoint]), fun j hj1 hjm ↦ ?_⟩
  rw [hermitianElemSymm_smul]
  exact mul_pos (pow_pos hc j) (hA.2 j hj1 hjm)

private lemma isHermitian_conj_star_right (U : Matrix (Fin n) (Fin n) ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : (U * A * star U).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star,
    Matrix.star_eq_conjTranspose, hA.eq, mul_assoc]

/-- Unitary conjugation preserves the closed Hermitian Gårding cone. -/
theorem IsHermitianGarding.conj_unitary {m : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsHermitianGarding m A) : IsHermitianGarding m (U * A * star U) :=
  ⟨isHermitian_conj_star_right U hA.1, fun j hj1 hjm ↦ by
    rw [hermitianElemSymm_conj_unitary j hU]; exact hA.2 j hj1 hjm⟩

/-- Unitary conjugation in `star U * A * U` form preserves the closed Hermitian Gårding cone. -/
theorem IsHermitianGarding.conj_star_unitary {m : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsHermitianGarding m A) : IsHermitianGarding m (star U * A * U) := by
  have hstar : star U ∈ Matrix.unitaryGroup (Fin n) ℂ := Unitary.star_mem hU
  simpa using hA.conj_unitary hstar

/-- Unitary conjugation preserves the open Hermitian Gårding cone. -/
theorem IsStrictHermitianGarding.conj_unitary {m : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsStrictHermitianGarding m A) : IsStrictHermitianGarding m (U * A * star U) :=
  ⟨isHermitian_conj_star_right U hA.1, fun j hj1 hjm ↦ by
    rw [hermitianElemSymm_conj_unitary j hU]; exact hA.2 j hj1 hjm⟩

/-- Block unitary lifting a unitary matrix `V` on `{i : Fin n // i ≠ k}` to `Fin n` while fixing
coordinate `k`. -/
private def blockLift (k : Fin n) (V : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if hi : i = k then
      if j = k then 1 else 0
    else if hj : j = k then 0
    else V ⟨i, hi⟩ ⟨j, hj⟩

private lemma blockLift_star (k : Fin n)
    (V : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ) :
    star (blockLift k V) = blockLift k (star V) := by
  ext i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, blockLift, Matrix.of_apply]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]

private lemma sum_fin_eq_sum_subtype_ne (k : Fin n) (f : Fin n → ℂ) (hf : f k = 0) :
    (∑ l : Fin n, f l) = ∑ x : {l : Fin n // l ≠ k}, f x.val := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f k, hf, zero_add]

private lemma blockLift_mul (k : Fin n)
    (V W : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ) :
    blockLift k V * blockLift k W = blockLift k (V * W) := by
  ext i j
  simp only [Matrix.mul_apply, blockLift, Matrix.of_apply]
  by_cases hi : i = k <;> by_cases hj : j = k
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (by simp)]
    simp
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
    exact Finset.sum_eq_zero fun l _ ↦ by by_cases hlk : l = k <;> simp [hlk]
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
    exact Finset.sum_eq_zero fun l _ ↦ by by_cases hlk : l = k <;> simp [hlk]
  · simp only [hi, hj, ↓reduceDIte]
    rw [sum_fin_eq_sum_subtype_ne k _ (by simp)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [x.property]

private lemma blockLift_one (k : Fin n) :
    blockLift k (1 : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ) = 1 := by
  ext i j
  by_cases hi : i = k <;> by_cases hj : j = k
  · simp [blockLift, hi, hj, Matrix.one_apply]
  · simp [blockLift, hi, hj, Ne.symm hj, Matrix.one_apply]
  · simp [blockLift, hi, hj, Matrix.one_apply]
  · simp only [blockLift, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.one_apply, Subtype.mk.injEq]

private lemma blockLift_mem_unitaryGroup (k : Fin n)
    {V : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ}
    (hV : V ∈ Matrix.unitaryGroup {i : Fin n // i ≠ k} ℂ) :
    blockLift k V ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, blockLift_star, blockLift_mul,
    Matrix.mem_unitaryGroup_iff.mp hV, blockLift_one]

private lemma blockLift_conj_single (k : Fin n)
    (V : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ) (c : ℂ) :
    star (blockLift k V) * Matrix.single k k c * blockLift k V = Matrix.single k k c := by
  ext i j
  rw [blockLift_star]
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, blockLift]
  by_cases hi : i = k <;> by_cases hj : j = k
  · simp only [hi, hj, ↓reduceDIte, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
      rw [Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hlk], zero_mul]) (by simp),
      Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk]) (by simp)]
    simp
  · simp only [hi, hj, ↓reduceDIte, Ne.symm hj, and_false, ↓reduceIte]
    exact Finset.sum_eq_zero fun l _ ↦ by
      by_cases hlk : l = k
      · simp [hlk]
      · rw [Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hlk], zero_mul]
  · simp only [hi, hj, ↓reduceDIte, Ne.symm hi, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Finset.sum_eq_zero fun m _ ↦ by
        by_cases hmk : m = k
        · simp [hmk]
        · simp [Ne.symm hmk], zero_mul]
  · simp only [hi, hj, ↓reduceDIte, Ne.symm hi, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Finset.sum_eq_zero fun m _ ↦ by
        by_cases hmk : m = k
        · simp [hmk]
        · simp [Ne.symm hmk], zero_mul]

/-- Every Hermitian matrix `H` can be conjugated by a unitary matrix fixing `Matrix.single k k 1`
to a real symmetric matrix `R.map Complex.ofReal`. -/
private lemma exists_unitary_conj_ofReal_fixing_single {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (k : Fin n) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      U * H * star U = R.map Complex.ofReal ∧
      R.IsHermitian ∧
      ∀ c : ℂ, U * Matrix.single k k c * star U = Matrix.single k k c := by
  let S : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ := H.submatrix Subtype.val Subtype.val
  have hS : S.IsHermitian := hH.submatrix Subtype.val
  let V : Matrix {i : Fin n // i ≠ k} {i : Fin n // i ≠ k} ℂ := hS.eigenvectorUnitary
  have hV_mem : V ∈ Matrix.unitaryGroup {i : Fin n // i ≠ k} ℂ := hS.eigenvectorUnitary.property
  let W : Matrix (Fin n) (Fin n) ℂ := blockLift k V
  have hW_mem : W ∈ Matrix.unitaryGroup (Fin n) ℂ := blockLift_mem_unitaryGroup k hV_mem
  let H₁ : Matrix (Fin n) (Fin n) ℂ := star W * H * W
  have hH₁_sub : H₁.submatrix Subtype.val Subtype.val =
      Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
    rw [← hS.conjStarAlgAut_star_eigenvectorUnitary, Unitary.conjStarAlgAut_star_apply]
    ext a b
    simp only [Matrix.submatrix_apply, H₁, W, Matrix.mul_apply, S]
    rw [sum_fin_eq_sum_subtype_ne k _ (by simp [blockLift, b.property])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hbx : blockLift k V x.val b.val = V x b := by simp [blockLift, x.property, b.property]
    rw [hbx]
    congr 1
    rw [sum_fin_eq_sum_subtype_ne k _ (by rw [blockLift_star]; simp [blockLift, a.property])]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hay : (star (blockLift k V)) a.val y.val = (star V) a y := by
      rw [blockLift_star]; simp [blockLift, a.property, y.property]
    rw [hay]
  let d : Fin n → ℂ := fun i ↦
    if i = k then 1 else if H₁ k i = 0 then 1 else H₁ k i / (‖H₁ k i‖ : ℂ)
  have hd_unit : ∀ i : Fin n, d i * conj (d i) = 1 := fun i ↦ by
    simp only [d]
    split_ifs with hik h0
    · simp
    · simp
    · have hnorm : (‖H₁ k i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [map_div₀, Complex.conj_ofReal]
      have hmul : H₁ k i * conj (H₁ k i) = (‖H₁ k i‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      field_simp [hnorm]
      exact hmul
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  have hD_mem : D ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [D, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
    by_cases hij : i = j <;> simp [hij, hd_unit]
  let U : Matrix (Fin n) (Fin n) ℂ := D * star W
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    mul_mem hD_mem (Unitary.star_mem hW_mem)
  let H₂ : Matrix (Fin n) (Fin n) ℂ := U * H * star U
  have hH₂_eq : H₂ = D * H₁ * star D := by
    simp only [H₂, H₁, U, star_mul, star_star, mul_assoc]
  have hH₂_herm : H₂.IsHermitian := isHermitian_conj_star_right U hH
  have hH₂_im : ∀ i j : Fin n, (H₂ i j).im = 0 := by
    have hdiag_im : ∀ i : Fin n, (H₂ i i).im = 0 := fun i ↦ by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hH₂_herm.eq
      simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
      have him := congrArg Complex.im h
      simp only [Complex.conj_im] at him
      linarith
    have hH₂_entry : ∀ i j : Fin n, H₂ i j = d i * H₁ i j * conj (d j) := fun i j ↦ by
      rw [hH₂_eq, Matrix.star_eq_conjTranspose]
      simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Pi.star_apply, RCLike.star_def]
    have hrow_k : ∀ j : Fin n, (H₂ k j).im = 0 := fun j ↦ by
      by_cases hjk : j = k
      · rw [hjk]; exact hdiag_im k
      · rw [hH₂_entry k j]
        have hdk : d k = 1 := by simp [d]
        rw [hdk, one_mul]
        by_cases h0 : H₁ k j = 0
        · simp [h0]
        · have hdj : d j = H₁ k j / (‖H₁ k j‖ : ℂ) := by simp [d, hjk, h0]
          rw [hdj, map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
            Complex.normSq_eq_norm_sq, sq]
          have hnorm : (‖H₁ k j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          have hsimp : ((‖H₁ k j‖ * ‖H₁ k j‖ : ℝ) : ℂ) / (‖H₁ k j‖ : ℂ) = (‖H₁ k j‖ : ℂ) := by
            push_cast; field_simp [hnorm]
          rw [hsimp, Complex.ofReal_im]
    intro i j
    by_cases hij : i = j
    · rw [hij]; exact hdiag_im j
    · by_cases hik : i = k
      · rw [hik]; exact hrow_k j
      · by_cases hjk : j = k
        · rw [hjk]
          have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i k) hH₂_herm.eq
          simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
          rw [← h, Complex.conj_im, hrow_k i, neg_zero]
        · have hzero : H₁ i j = 0 := by
            have he := congrArg (fun M ↦ M ⟨i, hik⟩ ⟨j, hjk⟩) hH₁_sub
            have hne : (⟨i, hik⟩ : {l : Fin n // l ≠ k}) ≠ ⟨j, hjk⟩ :=
              fun h ↦ hij (congrArg Subtype.val h)
            simpa [Matrix.diagonal_apply, hne] using he
          rw [hH₂_entry i j, hzero, mul_zero, zero_mul, Complex.zero_im]
  let R : Matrix (Fin n) (Fin n) ℝ := H₂.map Complex.re
  have hR_map : H₂ = R.map Complex.ofReal := by
    ext i j
    apply Complex.ext
    · simp [R]
    · simp [hH₂_im i j]
  have hR_herm : R.IsHermitian := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i j).re) hH₂_herm.eq
    simpa [R, Matrix.conjTranspose_apply, RCLike.star_def] using h
  refine ⟨U, R, hU_mem, hR_map, hR_herm, fun c ↦ ?_⟩
  have hstep : U * Matrix.single k k c * star U =
      D * (star W * Matrix.single k k c * W) * star D := by
    simp only [U, star_mul, star_star, mul_assoc]
  rw [hstep, blockLift_conj_single k V c]
  ext i j
  rw [Matrix.star_eq_conjTranspose]
  simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.single, Matrix.of_apply, Pi.star_apply, RCLike.star_def]
  by_cases hi : i = k <;> by_cases hj : j = k
  · simp [d, hi, hj]
  · simp [Ne.symm hj]
  · simp [Ne.symm hi]
  · simp [Ne.symm hi]

/-- Single rank-1 diagonal PSD step: adding `(t : ℂ) • Matrix.single k k 1` (`0 ≤ t`) preserves
`IsHermitianGarding m` and increases `hermitianElemSymm j` for `1 ≤ j ≤ m ≤ n`. -/
private lemma add_single_posSemidef_step {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : IsHermitianGarding m H)
    (k : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    IsHermitianGarding m (H + Matrix.single k k (t : ℂ)) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        hermitianElemSymm j H ≤ hermitianElemSymm j (H + Matrix.single k k (t : ℂ)) := by
  obtain ⟨U, R, hU_mem, hUR, hR_herm, hUsingle⟩ :=
    exists_unitary_conj_ofReal_fixing_single hH.1 k
  have hR_adm : TauCeti.PDE.IsKAdmissibleMatrix m R := by
    refine (TauCeti.PDE.isKAdmissibleMatrix_iff m R).mpr ⟨hR_herm, fun j hj1 hjm ↦ ?_⟩
    rw [← hermitianElemSymm_map_ofReal, ← hUR, hermitianElemSymm_conj_unitary j hU_mem]
    exact hH.2 j hj1 hjm
  let B₀ : Matrix (Fin n) (Fin n) ℝ :=
    t • Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ))
  have hB₀_adm : TauCeti.PDE.IsKAdmissibleMatrix m B₀ :=
    (TauCeti.PDE.isKAdmissibleMatrix_vecMulVec_self hm1 hmn (Pi.single k (1 : ℝ))).smul ht
  have hB₀_map : B₀.map Complex.ofReal = Matrix.single k k (t : ℂ) := by
    ext i j
    simp only [B₀, Matrix.map_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_apply,
      Matrix.single, Matrix.of_apply, smul_eq_mul]
    by_cases hi : i = k <;> by_cases hj : j = k
    · simp [hi, hj]
    · simp [hi, hj, Ne.symm hj]
    · simp [hi, Ne.symm hi]
    · simp [hi, Ne.symm hi]
  have hconj_add : U * (H + Matrix.single k k (t : ℂ)) * star U = (R + B₀).map Complex.ofReal := by
    rw [mul_add, add_mul, hUR, hUsingle]
    ext i j
    simp [← hB₀_map]
  have hRB_adm : TauCeti.PDE.IsKAdmissibleMatrix m (R + B₀) := hR_adm.add hm1 hmn hB₀_adm
  have hsingle_herm : (Matrix.single k k (t : ℂ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply, RCLike.star_def]
    by_cases hi : i = k <;> by_cases hj : j = k
    · simp [hi, hj]
    · simp [hi, Ne.symm hj]
    · simp [Ne.symm hi, hj]
    · simp [Ne.symm hi, Ne.symm hj]
  refine ⟨⟨hH.1.add hsingle_herm, fun j hj1 hjm ↦ ?_⟩, fun j hj1 hjm ↦ ?_⟩
  · rw [← hermitianElemSymm_conj_unitary j hU_mem, hconj_add, hermitianElemSymm_map_ofReal]
    exact ((TauCeti.PDE.isKAdmissibleMatrix_iff m (R + B₀)).mp hRB_adm).2 j hj1 hjm
  · rw [← hermitianElemSymm_conj_unitary j hU_mem H, hUR, hermitianElemSymm_map_ofReal,
      ← hermitianElemSymm_conj_unitary j hU_mem (H + Matrix.single k k (t : ℂ)), hconj_add,
      hermitianElemSymm_map_ofReal]
    exact TauCeti.PDE.elemSymmMatrix_le_add hj1 hjm hmn hR_adm hB₀_adm

/-- Diagonal nonnegative perturbation preserves `IsHermitianGarding m` and increases every
`hermitianElemSymm j` for `1 ≤ j ≤ m ≤ n`. -/
private lemma add_diagonal_nonneg_step {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsHermitianGarding m A)
    {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 ≤ d i) :
    IsHermitianGarding m (A + Matrix.diagonal fun i ↦ (d i : ℂ)) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        hermitianElemSymm j A ≤ hermitianElemSymm j (A + Matrix.diagonal fun i ↦ (d i : ℂ)) := by
  have hsum : ∀ s : Finset (Fin n),
      IsHermitianGarding m (A + ∑ k ∈ s, Matrix.single k k (d k : ℂ)) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ m →
          hermitianElemSymm j A ≤
            hermitianElemSymm j (A + ∑ k ∈ s, Matrix.single k k (d k : ℂ)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, add_zero]
      exact ⟨hA, fun _ _ _ ↦ le_rfl⟩
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, add_comm (Matrix.single k k (d k : ℂ)), ← add_assoc]
      have hstep := add_single_posSemidef_step hm1 hmn ih.1 k (hd k)
      exact ⟨hstep.1, fun j hj1 hjm ↦ (ih.2 j hj1 hjm).trans (hstep.2 j hj1 hjm)⟩
  have hdiag : (∑ k : Fin n, Matrix.single k k (d k : ℂ)) =
      Matrix.diagonal fun i ↦ (d i : ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp)]
      simp
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
  simpa only [hdiag] using hsum Finset.univ

/-- **Hermitian Gårding cone stability under PSD addition**: if `A ∈ \overline{\Gamma}_m`,
`B` is Hermitian positive semidefinite, and `m ≤ n`, then `A + B ∈ \overline{\Gamma}_m`. -/
theorem IsHermitianGarding.add_posSemidef {m : ℕ} (hm : m ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : IsHermitianGarding m A) (hB : B.PosSemidef) :
    IsHermitianGarding m (A + B) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · exact ⟨hA.1.add hB.isHermitian, fun _ hj1 hj0 ↦ by omega⟩
  · let U : Matrix (Fin n) (Fin n) ℂ := hB.isHermitian.eigenvectorUnitary
    have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := hB.isHermitian.eigenvectorUnitary.property
    have hB_diag : star U * B * U = Matrix.diagonal fun i ↦ (hB.isHermitian.eigenvalues i : ℂ) := by
      simpa [U, Unitary.conjStarAlgAut_star_apply, Function.comp_def] using
        hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hA' : IsHermitianGarding m (star U * A * U) := hA.conj_star_unitary hU
    have hstep := (add_diagonal_nonneg_step hm1 hm hA' hB.eigenvalues_nonneg).1
    have hconj : U * (star U * A * U + Matrix.diagonal fun i ↦ (hB.isHermitian.eigenvalues i : ℂ)) *
        star U = A + B := by
      rw [← hB_diag, ← add_mul, ← mul_add, ← mul_assoc, ← mul_assoc,
        Matrix.mem_unitaryGroup_iff.mp hU, one_mul, mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU,
        mul_one]
    rw [← hconj]
    exact hstep.conj_unitary hU

/-- **Hermitian Gårding monotonicity under PSD addition**: if `A ∈ \overline{\Gamma}_m`,
`B` is Hermitian positive semidefinite, and `1 ≤ j ≤ m ≤ n`, then
`hermitianElemSymm j A ≤ hermitianElemSymm j (A + B)`. -/
theorem hermitianElemSymm_le_add_posSemidef {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (hm : m ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : IsHermitianGarding m A) (hB : B.PosSemidef) :
    hermitianElemSymm j A ≤ hermitianElemSymm j (A + B) := by
  have hm1 : 1 ≤ m := hj1.trans hjm
  let U : Matrix (Fin n) (Fin n) ℂ := hB.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := hB.isHermitian.eigenvectorUnitary.property
  have hB_diag : star U * B * U = Matrix.diagonal fun i ↦ (hB.isHermitian.eigenvalues i : ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Function.comp_def] using
      hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hA' : IsHermitianGarding m (star U * A * U) := hA.conj_star_unitary hU
  have hle := (add_diagonal_nonneg_step hm1 hm hA' hB.eigenvalues_nonneg).2 j hj1 hjm
  have hconj : star U * (A + B) * U =
      star U * A * U + Matrix.diagonal fun i ↦ (hB.isHermitian.eigenvalues i : ℂ) := by
    rw [mul_add, add_mul, hB_diag]
  rw [← hermitianElemSymm_conj_star_unitary j hU A,
    ← hermitianElemSymm_conj_star_unitary j hU (A + B), hconj]
  exact hle

end HermitianGardingCone

/-! ### The Complex $m$-Hessian Differential Operator -/

section ComplexHessianOperator

variable {n : ℕ}

/-- The complex $m$-Hessian differential operator
$(dd^c u)^m \wedge \beta^{n-m} / \beta^n \leftrightarrow S_m(\partial\bar\partial u)$ on
`EuclideanSpace ℂ (Fin n)`, defined canonically as `hermitianElemSymm m (Complex.leviMatrix u z)`.
-/
def complexHessianOp (m : ℕ) (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  hermitianElemSymm m (leviMatrix u z)

/-- Explicit unfolding of `Complex.complexHessianOp`. -/
theorem complexHessianOp_def (m : ℕ) (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    complexHessianOp m u z = hermitianElemSymm m (leviMatrix u z) := rfl

/-- The `0`-th complex Hessian operator is identically `1`. -/
@[simp]
theorem complexHessianOp_zero_deg (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    complexHessianOp 0 u z = 1 := by
  rw [complexHessianOp_def, hermitianElemSymm_zero]

/-- For `1 ≤ m`, the complex `m`-Hessian of a constant function vanishes. -/
@[simp]
theorem complexHessianOp_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    complexHessianOp m (fun _ ↦ c) z = 0 := by
  rw [complexHessianOp_def, leviMatrix_const, hermitianElemSymm_zero_matrix hm]

/-- For `1 ≤ m`, the complex `m`-Hessian of the zero function vanishes. -/
@[simp]
theorem complexHessianOp_zero {m : ℕ} (hm : 1 ≤ m) (z : EuclideanSpace ℂ (Fin n)) :
    complexHessianOp m (0 : EuclideanSpace ℂ (Fin n) → ℝ) z = 0 :=
  complexHessianOp_const hm 0 z

/-- The complex `m`-Hessian of `w ↦ ‖w‖ ^ 2` equals `n.choose m`. -/
theorem complexHessianOp_norm_sq (m : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    complexHessianOp m (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) z = (n.choose m : ℝ) := by
  rw [complexHessianOp_def, leviMatrix_norm_sq, hermitianElemSymm_one_matrix]

/-- Adding a constant to `u` leaves `Complex.leviMatrix u z` unchanged. -/
@[simp]
theorem leviMatrix_add_const (u : EuclideanSpace ℂ (Fin n) → ℝ) (c : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    leviMatrix (fun w ↦ u w + c) z = leviMatrix u z := by
  ext i j
  have hf : fderiv ℝ (fun w ↦ u w + c) = fderiv ℝ u := funext fun w ↦ fderiv_add_const c
  apply Complex.ext <;>
    simp [leviMatrix_apply, TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply, hf]

/-- Adding a constant to `u` leaves `Complex.complexHessianOp m u z` unchanged. -/
@[simp]
theorem complexHessianOp_add_const (m : ℕ) (u : EuclideanSpace ℂ (Fin n) → ℝ) (c : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    complexHessianOp m (fun w ↦ u w + c) z = complexHessianOp m u z := by
  rw [complexHessianOp_def, leviMatrix_add_const, complexHessianOp_def]

/-- Real scalar homogeneity of `Complex.leviMatrix`. -/
theorem leviMatrix_smul (c : ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    leviMatrix (c • u) z = (c : ℂ) • leviMatrix u z := by
  ext i j
  simp [leviMatrix_apply, TauCeti.leviForm_smul]

/-- Translation invariance of `Complex.leviMatrix`. -/
theorem leviMatrix_comp_add_right (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (a z : EuclideanSpace ℂ (Fin n)) :
    leviMatrix (fun w ↦ u (w + a)) z = leviMatrix u (z + a) := by
  have h1 : fderiv ℝ (fun w ↦ u (w + a)) = fun w ↦ fderiv ℝ u (w + a) :=
    funext fun w ↦ fderiv_comp_add_right a
  have h2 : fderiv ℝ (fderiv ℝ (fun w ↦ u (w + a))) z = fderiv ℝ (fderiv ℝ u) (z + a) := by
    rw [h1]; exact fderiv_comp_add_right a
  ext i j
  apply Complex.ext <;>
    simp [leviMatrix_apply, TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply, h2]

/-- Real scalar homogeneity of `Complex.complexHessianOp`:
`complexHessianOp m (c • u) z = c ^ m * complexHessianOp m u z`. -/
theorem complexHessianOp_smul (m : ℕ) (c : ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    complexHessianOp m (c • u) z = c ^ m * complexHessianOp m u z := by
  rw [complexHessianOp_def, leviMatrix_smul, hermitianElemSymm_smul, complexHessianOp_def]

private lemma real_inner_single_single (i j : Fin n) (a b : ℂ) :
    ⟪(EuclideanSpace.single i a : EuclideanSpace ℂ (Fin n)),
      (EuclideanSpace.single j b : EuclideanSpace ℂ (Fin n))⟫_ℝ =
      if i = j then (b * conj a).re else 0 := by
  rw [PiLp.inner_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp)]
    simp [Complex.inner]
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

/-- Standard real orthonormal basis `{e_i, I • e_i}` of `EuclideanSpace ℂ (Fin n)` over `ℝ`,
indexed by `Fin n ⊕ Fin n`, for `1 ≤ n`. -/
private def realOrthonormalBasis (hn : 1 ≤ n) :
    OrthonormalBasis (Fin n ⊕ Fin n) ℝ (EuclideanSpace ℂ (Fin n)) := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  let v : Fin n ⊕ Fin n → EuclideanSpace ℂ (Fin n) :=
    Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℂ))
      (fun i ↦ EuclideanSpace.single i Complex.I)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [v, Sum.elim_inl, real_inner_single_single, Sum.inl.injEq]
        by_cases hij : i = j <;> simp [hij]
      | inr j =>
        simp only [v, Sum.elim_inl, Sum.elim_inr, real_inner_single_single, reduceCtorEq,
          ↓reduceIte]
        by_cases hij : i = j <;> simp [hij]
    | inr i =>
      cases b with
      | inl j =>
        simp only [v, Sum.elim_inr, Sum.elim_inl, real_inner_single_single, reduceCtorEq,
          ↓reduceIte]
        by_cases hij : i = j <;> simp [hij]
      | inr j =>
        simp only [v, Sum.elim_inr, real_inner_single_single, Sum.inr.injEq]
        by_cases hij : i = j <;> simp [hij]
  have hcard : Fintype.card (Fin n ⊕ Fin n) = Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) := by
    rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, finrank_euclideanSpace_fin,
      Fintype.card_sum, Fintype.card_fin]
    omega
  exact OrthonormalBasis.mk hv_ortho (by
    rw [← coe_basisOfOrthonormalOfCardEqFinrank hv_ortho hcard,
      (basisOfOrthonormalOfCardEqFinrank hv_ortho hcard).span_eq])

/-- **Laplacian bridge ($m = 1$)**: on `EuclideanSpace ℂ (Fin n)`, the complex `1`-Hessian
operator equals one quarter of the real Euclidean Laplacian `Laplacian.laplacian`. -/
theorem complexHessianOp_one_eq_quarter_laplacian (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    complexHessianOp 1 u z = (1 / 4 : ℝ) * Laplacian.laplacian u z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [complexHessianOp_def, hermitianElemSymm_of_gt (by omega)]
    have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin 0)) = 0 := by
      rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, finrank_euclideanSpace_fin]
    rw [TauCeti.laplacian_eq_traceL, ContinuousLinearMap.traceL_apply]
    have hemp : IsEmpty (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin 0)))) := by
      rw [hfin]; exact Fin.isEmpty
    simp
  · rw [complexHessianOp_def, hermitianElemSymm_one hn, Matrix.trace, Complex.re_sum]
    simp_rw [Matrix.diag_apply]
    have hlap := congrFun
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (realOrthonormalBasis hn))
      z
    rw [hlap]
    have hbasis : (realOrthonormalBasis hn : Fin n ⊕ Fin n → EuclideanSpace ℂ (Fin n)) =
        Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℂ))
          (fun i ↦ EuclideanSpace.single i Complex.I) := by
      ext x; simp [realOrthonormalBasis]
    simp_rw [hbasis, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      leviMatrix_apply, TauCeti.re_leviForm_apply]
    have hI : ∀ i : Fin n,
        Complex.I • (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin n)) =
          EuclideanSpace.single i Complex.I := fun i ↦ by
      ext k; simp [PiLp.single_apply]
    simp_rw [hI, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    ring

end ComplexHessianOperator

end Complex
