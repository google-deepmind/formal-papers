module

public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Algebraic Schur Upper-Triangularization of Sylvester Companion Matrices

Given a commutative ring `R`, a scalar `w : R`, bottom-row coefficients `b : Fin m → R`, and
characteristic roots `lam : ℕ → R` satisfying the factored characteristic polynomial identity
`X ^ m - ∑ j : Fin m, C (b j * w ^ (m - 1 - j)) * X ^ j = ∏ k : Fin m, (X - C (lam k))`,
we construct the lower-unitriangular Schur transformation
`PseudodifferentialHyperbolic.schurCompanionTransform` and its explicit closed-form inverse
`PseudodifferentialHyperbolic.schurCompanionInv`.

When `w` has a two-sided inverse `wInv` (`wInv * w = 1`), we prove:
- `T` is lower unitriangular (`T i j = 0` for `i < j`, `T i i = 1`) with `T.det = 1`;
- `T * TInv = 1` and `TInv * T = 1`, together with the closed-form elementary symmetric
  formula `(T⁻¹)_{i, j} = (-1)^{i - j} e_{i - j}(λ_0, ..., λ_{i - 1}) wInv^{i - j}` (`j ≤ i`);
- `sylvesterCompanion w b * T = T * upperTriangularPrincipal w lam` and
  `TInv * sylvesterCompanion w b * T = upperTriangularPrincipal w lam`;
- invariance `TInv * B = B` on matrices supported only in the last row, and explicit entry
  formulas for `TInv * B * T`;
- non-unitarity witnesses over `ℂ` showing that `T` is in general not unitary (`Tᴴ * T ≠ 1`) and
  that no unitary matrix `U` satisfies `Uᴴ * A * U = J`.

## Main declarations

- `PseudodifferentialHyperbolic.completeHomog`, `PseudodifferentialHyperbolic.elemSymm`:
  complete homogeneous and elementary symmetric polynomials in the first `k` entries of
  `lam : ℕ → R`, defined directly via `PaperLib.Multiset.hsymm` and `Multiset.esymm`, with
  monotonicity and orthogonality identities (`completeHomog_eq_sum_monotone`,
  `sum_elemSymm_mul_completeHomog_eq_zero`, `sum_coeff_mul_completeHomog_eq`).
- `PseudodifferentialHyperbolic.sylvesterCompanion`,
  `PseudodifferentialHyperbolic.upperTriangularPrincipal`: the `m × m` Sylvester companion matrix
  and upper-triangular principal matrix with superdiagonal `w`.
- `PseudodifferentialHyperbolic.schurCompanionTransform`,
  `PseudodifferentialHyperbolic.schurCompanionInv`: lower-unitriangular transformation matrix `T`
  and its inverse `T⁻¹`.
- `PseudodifferentialHyperbolic.sylvesterCompanion_mul_schurCompanionTransform`,
  `PseudodifferentialHyperbolic.schurCompanionInv_mul_sylvesterCompanion_mul_transform`: algebraic
  upper-triangularization.
- `PseudodifferentialHyperbolic.schurCompanionInv_mul_lastRowMatrix`: invariance `T⁻¹ B = B` on
  last-row matrices.
- `PseudodifferentialHyperbolic.not_unitary_schurCompanionTransform_two`,
  `not_exists_unitary_conj_sylvesterCompanion_eq_upperTriangularPrincipal`: non-unitarity witnesses.

## References

* Claudia Garetto, Bolys Sabitbek, *$C^\infty$ well-posedness of higher order hyperbolic
  pseudo-differential equations with multiplicities*, arXiv:2405.04927 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PseudodifferentialHyperbolic

open Polynomial Finset
open scoped Matrix

section SymmetricPolys

variable {R : Type*}

private def rootMultiset (k : ℕ) (lam : ℕ → R) : Multiset R :=
  (List.ofFn fun i : Fin k ↦ lam i.val : Multiset R)

private theorem rootMultiset_zero (lam : ℕ → R) : rootMultiset 0 lam = 0 := by
  simp [rootMultiset]

private theorem rootMultiset_succ (k : ℕ) (lam : ℕ → R) :
    rootMultiset (k + 1) lam = lam k ::ₘ rootMultiset k lam := by
  simp only [rootMultiset, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc,
    Fin.val_last, ← Multiset.coe_add, add_comm _ ([lam k] : Multiset R)]
  rfl

private theorem rootMultiset_card (k : ℕ) (lam : ℕ → R) :
    (rootMultiset k lam).card = k := by
  simp [rootMultiset]

private theorem rootMultiset_le {a b : ℕ} (hab : a ≤ b) (lam : ℕ → R) :
    rootMultiset a lam ≤ rootMultiset b lam := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rw [rootMultiset_succ]
    exact ih.trans (Multiset.le_cons_self _ _)

private theorem rootMultiset_eq_map_univ (k : ℕ) (lam : ℕ → R) :
    rootMultiset k lam = Finset.univ.val.map fun i : Fin k ↦ lam i.val := by
  rw [rootMultiset, List.ofFn_eq_map, Fin.univ_def]
  rfl

variable [CommRing R]

/-- Complete homogeneous symmetric polynomial `h_d(lam 0, ..., lam (k - 1))` of degree `d` in
the first `k` variables `lam : ℕ → R`, realized via `PaperLib.Multiset.hsymm`. -/
noncomputable def completeHomog (k d : ℕ) (lam : ℕ → R) : R :=
  PaperLib.Multiset.hsymm (rootMultiset k lam) d

/-- Bridge between `completeHomog` and `PaperLib.Multiset.hsymm`. -/
theorem completeHomog_eq_hsymm (k d : ℕ) (lam : ℕ → R) :
    completeHomog k d lam =
      PaperLib.Multiset.hsymm (List.ofFn fun i : Fin k ↦ lam i.val : Multiset R) d := by
  rw [completeHomog, rootMultiset]

@[simp] theorem completeHomog_zero_deg (k : ℕ) (lam : ℕ → R) :
    completeHomog k 0 lam = 1 := by
  rw [completeHomog, PaperLib.Multiset.hsymm_zero_degree]

@[simp] theorem completeHomog_zero_vars_succ (d : ℕ) (lam : ℕ → R) :
    completeHomog 0 (d + 1) lam = 0 := by
  rw [completeHomog, rootMultiset_zero, PaperLib.Multiset.zero_hsymm]
  rfl

@[simp] theorem completeHomog_succ_succ (k d : ℕ) (lam : ℕ → R) :
    completeHomog (k + 1) (d + 1) lam =
      completeHomog k (d + 1) lam + lam k * completeHomog (k + 1) d lam := by
  rw [completeHomog, rootMultiset_succ, PaperLib.Multiset.hsymm_cons, ← rootMultiset_succ]
  rfl

@[simp] theorem completeHomog_one (d : ℕ) (lam : ℕ → R) :
    completeHomog 1 d lam = lam 0 ^ d := by
  rw [completeHomog, rootMultiset_succ, rootMultiset_zero]
  exact PaperLib.Multiset.hsymm_singleton (lam 0) d

theorem completeHomog_two_one (lam : ℕ → R) :
    completeHomog 2 1 lam = lam 0 + lam 1 := by
  simp

theorem completeHomog_two_two (lam : ℕ → R) :
    completeHomog 2 2 lam = lam 0 ^ 2 + lam 0 * lam 1 + lam 1 ^ 2 := by
  simp
  ring

theorem completeHomog_three_one (lam : ℕ → R) :
    completeHomog 3 1 lam = lam 0 + lam 1 + lam 2 := by
  simp [add_assoc]

/-- Monotone multi-index sum characterization of `completeHomog k d lam`:
`h_d(λ_0, ..., λ_{k-1}) = ∑_{0 ≤ j_0 ≤ ... ≤ j_{d-1} < k} ∏_{i < d} λ_{j_i}`. -/
theorem completeHomog_eq_sum_monotone (k d : ℕ) (lam : ℕ → R) :
    completeHomog k d lam =
      ∑ j : { j : Fin d → Fin k // Monotone j }, ∏ i : Fin d, lam (j.val i : ℕ) := by
  rw [completeHomog, rootMultiset_eq_map_univ,
    PaperLib.Multiset.hsymm_map_fin_eq_sum_monotone]

/-- Elementary symmetric polynomial `e_d(lam 0, ..., lam (k - 1))` of degree `d` in the first `k`
variables `lam : ℕ → R`, realized via `Multiset.esymm`. -/
def elemSymm (k d : ℕ) (lam : ℕ → R) : R :=
  (rootMultiset k lam).esymm d

/-- Bridge between `elemSymm` and `Multiset.esymm`. -/
theorem elemSymm_eq_esymm (k d : ℕ) (lam : ℕ → R) :
    elemSymm k d lam = (List.ofFn fun i : Fin k ↦ lam i.val : Multiset R).esymm d := by
  rw [elemSymm, rootMultiset]

@[simp] theorem elemSymm_zero_deg (k : ℕ) (lam : ℕ → R) :
    elemSymm k 0 lam = 1 := by
  rw [elemSymm, Multiset.esymm_zero]

@[simp] theorem elemSymm_zero_vars_succ (d : ℕ) (lam : ℕ → R) :
    elemSymm 0 (d + 1) lam = 0 := by
  rw [elemSymm, Multiset.esymm_of_card_lt (by simp [rootMultiset_card])]

@[simp] theorem elemSymm_succ_succ (k d : ℕ) (lam : ℕ → R) :
    elemSymm (k + 1) (d + 1) lam =
      elemSymm k (d + 1) lam + lam k * elemSymm k d lam := by
  rw [elemSymm, rootMultiset_succ, Multiset.esymm_cons]
  rfl

theorem elemSymm_eq_zero_of_lt {k d : ℕ} (hkd : k < d) (lam : ℕ → R) :
    elemSymm k d lam = 0 := by
  rw [elemSymm, Multiset.esymm_of_card_lt]
  simpa [rootMultiset_card] using hkd

theorem elemSymm_one_one (lam : ℕ → R) :
    elemSymm 1 1 lam = lam 0 := by simp

theorem elemSymm_two_one (lam : ℕ → R) :
    elemSymm 2 1 lam = lam 0 + lam 1 := by simp

theorem elemSymm_two_two (lam : ℕ → R) :
    elemSymm 2 2 lam = lam 0 * lam 1 := by
  simp [elemSymm_eq_zero_of_lt, mul_comm]

theorem elemSymm_three_one (lam : ℕ → R) :
    elemSymm 3 1 lam = lam 0 + lam 1 + lam 2 := by
  simp [add_assoc]

theorem elemSymm_three_two (lam : ℕ → R) :
    elemSymm 3 2 lam = lam 0 * lam 1 + lam 0 * lam 2 + lam 1 * lam 2 := by
  simp [elemSymm_eq_zero_of_lt]; ring

theorem elemSymm_three_three (lam : ℕ → R) :
    elemSymm 3 3 lam = lam 0 * lam 1 * lam 2 := by
  simp [elemSymm_eq_zero_of_lt]; ring

/-- Orthogonality between `elemSymm` and `completeHomog`: for `k < i`,
`∑_{k ≤ r ≤ i} (-1)^{i - r} e_{i - r}(λ_0,...,λ_{i-1}) h_{r - k}(λ_0,...,λ_k) = 0`. -/
theorem sum_elemSymm_mul_completeHomog_eq_zero {k i : ℕ} (hki : k < i) (lam : ℕ → R) :
    ∑ r ∈ Finset.Icc k i, (-1 : R) ^ (i - r) * elemSymm i (i - r) lam *
        completeHomog (k + 1) (r - k) lam = 0 := by
  have hJY : rootMultiset (k + 1) lam ≤ rootMultiset i lam := rootMultiset_le hki lam
  have hm : (rootMultiset i lam).card - (rootMultiset (k + 1) lam).card < i - k := by
    rw [rootMultiset_card, rootMultiset_card]
    omega
  have h0 := congrArg ((-1 : R) ^ (i - k) * ·)
    (PaperLib.Multiset.sum_neg_one_pow_mul_hsymm_mul_esymm_eq_zero_of_lt hJY hm)
  rw [mul_zero, Finset.mul_sum] at h0
  rw [← h0]
  refine Finset.sum_bij (fun r _ ↦ r - k) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Icc] at hr
    exact Finset.mem_range.mpr (by omega)
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_Icc] at hr₁ hr₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨k + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    have hsign : (-1 : R) ^ (i - k) * (-1 : R) ^ (r - k) = (-1 : R) ^ (i - r) := by
      rw [← pow_add, show i - k + (r - k) = (i - r) + 2 * (r - k) by omega, pow_add, pow_mul]
      norm_num
    have hsub : i - k - (r - k) = i - r := by omega
    rw [hsub]
    calc (-1 : R) ^ (i - r) * elemSymm i (i - r) lam * completeHomog (k + 1) (r - k) lam
        = ((-1 : R) ^ (i - k) * (-1 : R) ^ (r - k)) * (rootMultiset i lam).esymm (i - r) *
            PaperLib.Multiset.hsymm (rootMultiset (k + 1) lam) (r - k) := by rw [hsign]; rfl
      _ = (-1 : R) ^ (i - k) * ((-1 : R) ^ (r - k) *
            PaperLib.Multiset.hsymm (rootMultiset (k + 1) lam) (r - k) *
            (rootMultiset i lam).esymm (i - r)) := by ring

/-- Bottom-row companion identity over any commutative ring `R`: if
`X^m - ∑ j : Fin m, C (c j) * X^j = ∏ r : Fin m, (X - C (lam r))`, then for every `k < m`,
`∑_{k ≤ j < m} c_j * h_{j - k}(λ_0, ..., λ_k) = h_{m - k}(λ_0, ..., λ_k)`. -/
theorem sum_coeff_mul_completeHomog_eq {m : ℕ} {c : Fin m → R} {lam : ℕ → R}
    (hchar : Polynomial.X ^ m - ∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) =
      ∏ r : Fin m, (Polynomial.X - Polynomial.C (lam r)))
    {k : ℕ} (hk : k < m) :
    ∑ j : Fin m, (if k ≤ (j : ℕ) then c j * completeHomog (k + 1) ((j : ℕ) - k) lam else 0) =
      completeHomog (k + 1) (m - k) lam := by
  have hJY : rootMultiset (k + 1) lam ≤ rootMultiset m lam := rootMultiset_le hk lam
  have hm : (rootMultiset m lam).card - (rootMultiset (k + 1) lam).card < m - k := by
    rw [rootMultiset_card, rootMultiset_card]
    omega
  have h0 := congrArg ((-1 : R) ^ (m - k) * ·)
    (PaperLib.Multiset.sum_neg_one_pow_mul_hsymm_mul_esymm_eq_zero_of_lt hJY hm)
  rw [mul_zero, Finset.mul_sum] at h0
  have hprod : ((rootMultiset m lam).map fun t ↦ Polynomial.X - Polynomial.C t).prod =
      ∏ r : Fin m, (Polynomial.X - Polynomial.C (lam r)) := by
    rw [rootMultiset_eq_map_univ, Multiset.map_map]
    exact (Finset.prod_eq_multiset_prod (Finset.univ : Finset (Fin m))
      (fun r ↦ Polynomial.X - Polynomial.C (lam r))).symm
  have hesymm : ∀ u : ℕ, ∀ hu1 : 1 ≤ u, ∀ hum : u ≤ m,
      (-1 : R) ^ u * (rootMultiset m lam).esymm u = -c ⟨m - u, by omega⟩ := by
    intro u hu1 hum
    have hv := Multiset.prod_X_sub_C_coeff (rootMultiset m lam) (k := m - u)
      (by rw [rootMultiset_card]; omega)
    rw [rootMultiset_card, show m - (m - u) = u by omega, hprod, ← hchar,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow] at hv
    have hne : m - u ≠ m := by omega
    have hsum_coeff : (∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).coeff (m - u) =
        c ⟨m - u, by omega⟩ := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      rw [Finset.sum_eq_single ⟨m - u, by omega⟩]
      · simp [Polynomial.lcoeff_apply]
      · intro j _ hj
        have hj' : m - u ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [Polynomial.lcoeff_apply, hj']
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    rw [ite_eq_right hne, hsum_coeff, zero_sub] at hv
    exact hv.symm
  rw [Finset.sum_range_succ] at h0
  have htop : (-1 : R) ^ (m - k) * ((-1 : R) ^ (m - k) *
      PaperLib.Multiset.hsymm (rootMultiset (k + 1) lam) (m - k) *
      (rootMultiset m lam).esymm (m - k - (m - k))) =
      completeHomog (k + 1) (m - k) lam := by
    rw [Nat.sub_self, Multiset.esymm_zero, mul_one, ← mul_assoc, ← pow_add,
      show m - k + (m - k) = 2 * (m - k) by omega, pow_mul]
    norm_num [completeHomog]
  have hrest : ∑ j ∈ Finset.range (m - k),
      (-1 : R) ^ (m - k) * ((-1 : R) ^ j *
        PaperLib.Multiset.hsymm (rootMultiset (k + 1) lam) j *
        (rootMultiset m lam).esymm (m - k - j)) =
      -∑ j : Fin m,
        (if k ≤ (j : ℕ) then c j * completeHomog (k + 1) ((j : ℕ) - k) lam else 0) := by
    have hfilter : ∑ j : Fin m,
          (if k ≤ (j : ℕ) then c j * completeHomog (k + 1) ((j : ℕ) - k) lam else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ (j : ℕ)),
          c j * completeHomog (k + 1) ((j : ℕ) - k) lam := by
      rw [Finset.sum_filter]
    rw [hfilter, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j hj ↦ ⟨k + j, by rw [Finset.mem_range] at hj; omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro j₁ _ j₂ _ heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨(j : ℕ) - k, Finset.mem_range.mpr (by have := j.isLt; omega), ?_⟩
      ext; dsimp; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hsign : (-1 : R) ^ (m - k) * (-1 : R) ^ j = (-1 : R) ^ (m - k - j) := by
        rw [← pow_add, show m - k + j = (m - k - j) + 2 * j by omega, pow_add, pow_mul]
        norm_num
      have he := hesymm (m - k - j) (by omega) (by omega)
      have hidx : (⟨m - (m - k - j), by omega⟩ : Fin m) = ⟨k + j, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx] at he
      calc (-1 : R) ^ (m - k) * ((-1 : R) ^ j *
            PaperLib.Multiset.hsymm (rootMultiset (k + 1) lam) j *
            (rootMultiset m lam).esymm (m - k - j))
          = PaperLib.Multiset.hsymm (rootMultiset (k + 1) lam) j *
              (((-1 : R) ^ (m - k) * (-1 : R) ^ j) * (rootMultiset m lam).esymm (m - k - j)) := by
            ring
        _ = completeHomog (k + 1) j lam * (-c ⟨k + j, by omega⟩) := by
            rw [hsign, he]; rfl
        _ = -(c ⟨k + j, by omega⟩ * completeHomog (k + 1) ((k + j : ℕ) - k) lam) := by
            rw [show (k + j : ℕ) - k = j by omega]; ring
  rw [htop, hrest] at h0
  exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h0)).symm

end SymmetricPolys

section CompanionMatrices

variable {R : Type*} [CommRing R]

/-- The `m × m` Sylvester companion matrix `A` with superdiagonal entries `w` and bottom row `b`. -/
def sylvesterCompanion {m : ℕ} (w : R) (b : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 < m then
      if (j : ℕ) = (i : ℕ) + 1 then w else 0
    else
      b j

@[simp] theorem sylvesterCompanion_apply_of_lt {m : ℕ} (w : R) (b : Fin m → R)
    {i j : Fin m} (hi : (i : ℕ) + 1 < m) :
    sylvesterCompanion w b i j = if (j : ℕ) = (i : ℕ) + 1 then w else 0 := by
  simp [sylvesterCompanion, hi]

@[simp] theorem sylvesterCompanion_apply_last {m : ℕ} (w : R) (b : Fin m → R)
    {i j : Fin m} (hi : (i : ℕ) + 1 = m) :
    sylvesterCompanion w b i j = b j := by
  simp [sylvesterCompanion, show ¬((i : ℕ) + 1 < m) by omega]

/-- The `m × m` upper-triangular principal matrix `J` with diagonal `lam` and superdiagonal `w`. -/
def upperTriangularPrincipal {m : ℕ} (w : R) (lam : Fin m → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if i = j then lam i
    else if (j : ℕ) = (i : ℕ) + 1 then w
    else 0

@[simp] theorem upperTriangularPrincipal_apply_diag {m : ℕ} (w : R) (lam : Fin m → R) (i : Fin m) :
    upperTriangularPrincipal w lam i i = lam i := by
  simp [upperTriangularPrincipal]

@[simp] theorem upperTriangularPrincipal_apply_super {m : ℕ} (w : R) (lam : Fin m → R)
    {i j : Fin m} (hij : (j : ℕ) = (i : ℕ) + 1) :
    upperTriangularPrincipal w lam i j = w := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [upperTriangularPrincipal, hne, hij]

@[simp] theorem upperTriangularPrincipal_apply_other {m : ℕ} (w : R) (lam : Fin m → R)
    {i j : Fin m} (h1 : i ≠ j) (h2 : (j : ℕ) ≠ (i : ℕ) + 1) :
    upperTriangularPrincipal w lam i j = 0 := by
  simp [upperTriangularPrincipal, h1, h2]

/-- Entry `(i, j)` of the lower-unitriangular Schur transformation `T` with inverse weight `wInv`:
`h_{i - j}(λ_0, ..., λ_j) * wInv ^ (i - j)` for `j ≤ i`, and `0` otherwise. -/
noncomputable def schurEntry {m : ℕ} (wInv : R) (lam : ℕ → R) (i j : Fin m) : R :=
  if (j : ℕ) ≤ (i : ℕ) then
    completeHomog ((j : ℕ) + 1) ((i : ℕ) - (j : ℕ)) lam * wInv ^ ((i : ℕ) - (j : ℕ))
  else 0

@[simp] theorem schurEntry_diag {m : ℕ} (wInv : R) (lam : ℕ → R) (i : Fin m) :
    schurEntry wInv lam i i = 1 := by
  simp [schurEntry]

@[simp] theorem schurEntry_of_lt {m : ℕ} (wInv : R) (lam : ℕ → R) {i j : Fin m}
    (hij : (i : ℕ) < (j : ℕ)) : schurEntry wInv lam i j = 0 := by
  simp [schurEntry, show ¬((j : ℕ) ≤ (i : ℕ)) by omega]

theorem schurEntry_of_le {m : ℕ} (wInv : R) (lam : ℕ → R) {i j : Fin m}
    (hji : (j : ℕ) ≤ (i : ℕ)) :
    schurEntry wInv lam i j =
      completeHomog ((j : ℕ) + 1) ((i : ℕ) - (j : ℕ)) lam * wInv ^ ((i : ℕ) - (j : ℕ)) := by
  simp [schurEntry, hji]

/-- The lower-unitriangular Schur transformation matrix `T` with entries `schurEntry wInv lam`. -/
noncomputable def schurCompanionTransform {m : ℕ} (wInv : R) (lam : ℕ → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of (schurEntry wInv lam)

@[simp] theorem schurCompanionTransform_apply {m : ℕ} (wInv : R) (lam : ℕ → R) (i j : Fin m) :
    schurCompanionTransform wInv lam i j = schurEntry wInv lam i j := by
  rw [schurCompanionTransform, Matrix.of_apply]

/-- Closed-form inverse `T⁻¹` of `schurCompanionTransform`, also satisfying the downward
recursion (`schurCompanionInv_eq_rec`). -/
def schurCompanionInv {m : ℕ} (wInv : R) (lam : ℕ → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if (j : ℕ) ≤ (i : ℕ) then
      (-1 : R) ^ ((i : ℕ) - (j : ℕ)) * elemSymm (i : ℕ) ((i : ℕ) - (j : ℕ)) lam *
        wInv ^ ((i : ℕ) - (j : ℕ))
    else 0

@[simp] theorem schurCompanionInv_diag {m : ℕ} (wInv : R) (lam : ℕ → R) (i : Fin m) :
    schurCompanionInv wInv lam i i = 1 := by
  simp [schurCompanionInv]

@[simp] theorem schurCompanionInv_of_lt {m : ℕ} (wInv : R) (lam : ℕ → R) {i j : Fin m}
    (hij : (i : ℕ) < (j : ℕ)) : schurCompanionInv wInv lam i j = 0 := by
  have hnot : ¬((j : ℕ) ≤ (i : ℕ)) := by omega
  simp only [schurCompanionInv, Matrix.of_apply, hnot, ↓reduceIte]

theorem schurCompanionInv_of_le {m : ℕ} (wInv : R) (lam : ℕ → R) {i j : Fin m}
    (hji : (j : ℕ) ≤ (i : ℕ)) :
    schurCompanionInv wInv lam i j =
      (-1 : R) ^ ((i : ℕ) - (j : ℕ)) * elemSymm (i : ℕ) ((i : ℕ) - (j : ℕ)) lam *
        wInv ^ ((i : ℕ) - (j : ℕ)) := by
  simp only [schurCompanionInv, Matrix.of_apply, hji, ↓reduceIte]

/-- Left inverse identity: `T⁻¹ * T = 1`. -/
theorem schurCompanionInv_mul_transform (m : ℕ) (wInv : R) (lam : ℕ → R) :
    (schurCompanionInv wInv lam : Matrix (Fin m) (Fin m) R) * schurCompanionTransform wInv lam =
      1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases Nat.lt_trichotomy (j : ℕ) (i : ℕ) with hji | hji | hij
  · simp only [show ¬(i = j) from fun h ↦ by subst h; exact hji.ne rfl, ↓reduceIte]
    have hsum : ∑ k : Fin m, schurCompanionInv wInv lam i k *
          schurCompanionTransform wInv lam k j =
        ∑ k ∈ Finset.Icc (j : ℕ) (i : ℕ),
          ((-1 : R) ^ ((i : ℕ) - k) * elemSymm (i : ℕ) ((i : ℕ) - k) lam *
            completeHomog ((j : ℕ) + 1) (k - (j : ℕ)) lam) * wInv ^ ((i : ℕ) - (j : ℕ)) := by
      have hfilt : ∑ k : Fin m, schurCompanionInv wInv lam i k *
            schurCompanionTransform wInv lam k j =
          ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (i : ℕ)),
            schurCompanionInv wInv lam i k * schurCompanionTransform wInv lam k j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (i : ℕ)
        · simp only [hk.1, hk.2, and_self, ↓reduceIte]
        · simp only [hk, ↓reduceIte]
          rcases not_and_or.mp hk with hjk | hki
          · rw [schurCompanionTransform_apply, schurEntry_of_lt wInv lam (by omega), mul_zero]
          · rw [schurCompanionInv_of_lt wInv lam (by omega), zero_mul]
      rw [hfilt]
      refine Finset.sum_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_Icc.mpr hk.2
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      · intro k hk
        rw [Finset.mem_filter] at hk
        rw [schurCompanionInv_of_le wInv lam hk.2.2, schurCompanionTransform_apply,
          schurEntry_of_le wInv lam hk.2.1]
        have hpow : wInv ^ ((i : ℕ) - (k : ℕ)) * wInv ^ ((k : ℕ) - (j : ℕ)) =
            wInv ^ ((i : ℕ) - (j : ℕ)) := by
          rw [← pow_add]; congr 1; omega
        calc ((-1 : R) ^ ((i : ℕ) - (k : ℕ)) * elemSymm (i : ℕ) ((i : ℕ) - (k : ℕ)) lam *
              wInv ^ ((i : ℕ) - (k : ℕ))) *
            (completeHomog ((j : ℕ) + 1) ((k : ℕ) - (j : ℕ)) lam *
              wInv ^ ((k : ℕ) - (j : ℕ)))
            = ((-1 : R) ^ ((i : ℕ) - (k : ℕ)) * elemSymm (i : ℕ) ((i : ℕ) - (k : ℕ)) lam *
                completeHomog ((j : ℕ) + 1) ((k : ℕ) - (j : ℕ)) lam) *
              (wInv ^ ((i : ℕ) - (k : ℕ)) * wInv ^ ((k : ℕ) - (j : ℕ))) := by ring
          _ = _ := by rw [hpow]
    rw [hsum, ← Finset.sum_mul, sum_elemSymm_mul_completeHomog_eq_zero hji lam, zero_mul]
  · have hij' : j = i := Fin.ext hji
    subst hij'
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hkj (Fin.ext h)) with hlt | hgt
      · rw [schurCompanionTransform_apply, schurEntry_of_lt wInv lam hlt, mul_zero]
      · rw [schurCompanionInv_of_lt wInv lam hgt, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [show ¬(i = j) from fun h ↦ by subst h; exact hij.ne rfl, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : (k : ℕ) < (j : ℕ)
    · rw [schurCompanionTransform_apply, schurEntry_of_lt wInv lam hkj, mul_zero]
    · rw [schurCompanionInv_of_lt wInv lam (by omega), zero_mul]

/-- Determinant of the lower-unitriangular Schur transformation `T` is `1`. -/
theorem det_schurCompanionTransform (m : ℕ) (wInv : R) (lam : ℕ → R) :
    (schurCompanionTransform wInv lam : Matrix (Fin m) (Fin m) R).det = 1 := by
  have htri : (schurCompanionTransform wInv lam : Matrix (Fin m) (Fin m) R).IsLowerTriangular := by
    intro i j hij
    exact schurEntry_of_lt wInv lam hij
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp

/-- Right inverse identity: `T * T⁻¹ = 1`. -/
theorem schurCompanionTransform_mul_inv (m : ℕ) (wInv : R) (lam : ℕ → R) :
    (schurCompanionTransform wInv lam : Matrix (Fin m) (Fin m) R) * schurCompanionInv wInv lam =
      1 := by
  let T : Matrix (Fin m) (Fin m) R := schurCompanionTransform wInv lam
  let TInv : Matrix (Fin m) (Fin m) R := schurCompanionInv wInv lam
  have hdet : IsUnit T.det := by
    rw [det_schurCompanionTransform m wInv lam]
    exact isUnit_one
  have hTInv : TInv = T⁻¹ := by
    calc TInv = TInv * (T * T⁻¹) := by rw [Matrix.mul_nonsing_inv T hdet, Matrix.mul_one]
      _ = (TInv * T) * T⁻¹ := by rw [Matrix.mul_assoc]
      _ = T⁻¹ := by rw [schurCompanionInv_mul_transform m wInv lam, Matrix.one_mul]
  rw [show schurCompanionTransform wInv lam = T from rfl,
    show schurCompanionInv wInv lam = TInv from rfl, hTInv, Matrix.mul_nonsing_inv T hdet]

/-- Recursive formula for `(T⁻¹)_{i, j}` (`i > j`):
`(T⁻¹)_{i, j} = - ω_{i, j} - ∑_{j < k < i} ω_{i, k} (T⁻¹)_{k, j}`. -/
theorem schurCompanionInv_eq_rec {m : ℕ} (wInv : R) (lam : ℕ → R) {i j : Fin m}
    (hij : (j : ℕ) < (i : ℕ)) :
    schurCompanionInv wInv lam i j =
      -schurEntry wInv lam i j -
        ∑ k : Fin m, if (j : ℕ) < (k : ℕ) ∧ (k : ℕ) < (i : ℕ) then
          schurEntry wInv lam i k * schurCompanionInv wInv lam k j else 0 := by
  have h0 := congrArg (fun M : Matrix (Fin m) (Fin m) R ↦ M i j)
    (schurCompanionTransform_mul_inv m wInv lam)
  rw [Matrix.mul_apply, Matrix.one_apply_ne (fun h ↦ by subst h; exact hij.ne rfl)] at h0
  have hsplit : ∑ k : Fin m,
        schurCompanionTransform wInv lam i k * schurCompanionInv wInv lam k j =
      schurEntry wInv lam i j + schurCompanionInv wInv lam i j +
        ∑ k : Fin m, if (j : ℕ) < (k : ℕ) ∧ (k : ℕ) < (i : ℕ) then
          schurEntry wInv lam i k * schurCompanionInv wInv lam k j else 0 := by
    have hsub : ∀ k : Fin m,
        schurCompanionTransform wInv lam i k * schurCompanionInv wInv lam k j =
          (if k = j then schurEntry wInv lam i j else 0) +
            (if k = i then schurCompanionInv wInv lam i j else 0) +
            (if (j : ℕ) < (k : ℕ) ∧ (k : ℕ) < (i : ℕ) then
              schurEntry wInv lam i k * schurCompanionInv wInv lam k j else 0) := by
      intro k
      rcases Nat.lt_trichotomy (k : ℕ) (j : ℕ) with hkj | hkj | hjk
      · have hne1 : k ≠ j := fun h ↦ by subst h; omega
        have hne2 : k ≠ i := fun h ↦ by subst h; omega
        have hnot : ¬((j : ℕ) < (k : ℕ) ∧ (k : ℕ) < (i : ℕ)) := by omega
        simp only [hne1, hne2, hnot, ↓reduceIte, schurCompanionInv_of_lt wInv lam hkj,
          mul_zero, add_zero]
      · obtain rfl : k = j := Fin.ext hkj
        have hne2 : k ≠ i := fun h ↦ by subst h; exact hij.ne rfl
        have hnot : ¬((k : ℕ) < (k : ℕ) ∧ (k : ℕ) < (i : ℕ)) := by omega
        simp only [hne2, hnot, ↓reduceIte, schurCompanionTransform_apply, schurCompanionInv_diag,
          mul_one, add_zero]
      · rcases Nat.lt_trichotomy (k : ℕ) (i : ℕ) with hki | hki | hik
        · have hne1 : k ≠ j := fun h ↦ by subst h; omega
          have hne2 : k ≠ i := fun h ↦ by subst h; omega
          simp [hne1, hne2, hjk, hki]
        · obtain rfl : k = i := Fin.ext hki
          have hne1 : k ≠ j := fun h ↦ by subst h; exact hij.ne rfl
          have hnot : ¬((j : ℕ) < (k : ℕ) ∧ (k : ℕ) < (k : ℕ)) := by omega
          simp only [hne1, hnot, ↓reduceIte, schurCompanionTransform_apply, schurEntry_diag,
            one_mul, zero_add, add_zero]
        · have hne1 : k ≠ j := fun h ↦ by subst h; omega
          have hne2 : k ≠ i := fun h ↦ by subst h; omega
          have hnot : ¬((j : ℕ) < (k : ℕ) ∧ (k : ℕ) < (i : ℕ)) := by omega
          simp only [hne1, hne2, hnot, ↓reduceIte, schurCompanionTransform_apply,
            schurEntry_of_lt wInv lam hik, zero_mul, add_zero]
    simp_rw [hsub, Finset.sum_add_distrib]
    simp
  rw [hsplit] at h0
  rw [eq_sub_iff_add_eq]
  calc schurCompanionInv wInv lam i j +
        ∑ k : Fin m, (if (j : ℕ) < (k : ℕ) ∧ (k : ℕ) < (i : ℕ) then
          schurEntry wInv lam i k * schurCompanionInv wInv lam k j else 0)
      = (schurEntry wInv lam i j + schurCompanionInv wInv lam i j +
          ∑ k : Fin m, (if (j : ℕ) < (k : ℕ) ∧ (k : ℕ) < (i : ℕ) then
            schurEntry wInv lam i k * schurCompanionInv wInv lam k j else 0)) -
          schurEntry wInv lam i j := by ring
    _ = 0 - schurEntry wInv lam i j := by rw [h0]
    _ = -schurEntry wInv lam i j := by ring

/-- **Constructive Schur upper-triangularization** (`AT = TJ`):
if `wInv * w = 1` in `R` and the characteristic polynomial of `b` factors as `∏ k, (X - lam k)`,
then `sylvesterCompanion w b * T = T * upperTriangularPrincipal w lam`. -/
theorem sylvesterCompanion_mul_schurCompanionTransform {m : ℕ} {w wInv : R} (hw : wInv * w = 1)
    {b : Fin m → R} {lam : ℕ → R}
    (hchar : Polynomial.X ^ m -
        ∑ j : Fin m, Polynomial.C (b j * w ^ (m - 1 - (j : ℕ))) * Polynomial.X ^ (j : ℕ) =
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (lam k))) :
    sylvesterCompanion w b * schurCompanionTransform wInv lam =
      schurCompanionTransform wInv lam *
        upperTriangularPrincipal w (fun k : Fin m ↦ lam k) := by
  have hw' : w * wInv = 1 := by rw [mul_comm]; exact hw
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hRHS : ∑ r : Fin m, schurCompanionTransform wInv lam i r *
        upperTriangularPrincipal w (fun k : Fin m ↦ lam k) r k =
      lam k * schurEntry wInv lam i k +
        if hk0 : 0 < (k : ℕ) then
          w * schurEntry wInv lam i ⟨(k : ℕ) - 1, by omega⟩
        else 0 := by
    by_cases hk0 : 0 < (k : ℕ)
    · simp only [hk0, ↓reduceDIte]
      let km1 : Fin m := ⟨(k : ℕ) - 1, by omega⟩
      have hne : km1 ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [km1] at this; omega
      have hterm : ∀ r : Fin m, schurCompanionTransform wInv lam i r *
            upperTriangularPrincipal w (fun j : Fin m ↦ lam j) r k =
          (if r = k then lam k * schurEntry wInv lam i k else 0) +
            (if r = km1 then w * schurEntry wInv lam i km1 else 0) := by
        intro r
        by_cases hrk : r = k
        · subst hrk; simp [hne.symm, mul_comm]
        · by_cases hrkm1 : r = km1
          · subst hrkm1
            simp only [hrk, ↓reduceIte, zero_add, schurCompanionTransform_apply,
              upperTriangularPrincipal_apply_super w (fun j : Fin m ↦ lam j)
                (show (k : ℕ) = (km1 : ℕ) + 1 by dsimp [km1]; omega), mul_comm]
          · have hsup : (k : ℕ) ≠ (r : ℕ) + 1 := fun h ↦
              hrkm1 (Fin.ext (by dsimp [km1]; omega))
            simp only [hrk, hrkm1, ↓reduceIte, add_zero,
              upperTriangularPrincipal_apply_other w (fun j : Fin m ↦ lam j) hrk hsup, mul_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp [km1]
    · simp only [hk0, ↓reduceDIte, add_zero]
      rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro r _ hrk
        have hsup : (k : ℕ) ≠ (r : ℕ) + 1 := by omega
        rw [upperTriangularPrincipal_apply_other w (fun j : Fin m ↦ lam j) hrk hsup, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hRHS]
  by_cases hi : (i : ℕ) + 1 < m
  · let ip1 : Fin m := ⟨(i : ℕ) + 1, hi⟩
    have hLHS : ∑ r : Fin m, sylvesterCompanion w b i r *
          schurCompanionTransform wInv lam r k =
        w * schurEntry wInv lam ip1 k := by
      rw [Finset.sum_eq_single ip1]
      · simp [sylvesterCompanion_apply_of_lt w b hi, ip1]
      · intro r _ hr
        have hr' : (r : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hr (Fin.ext h)
        simp [sylvesterCompanion_apply_of_lt w b hi, hr']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hLHS]
    rcases Nat.lt_trichotomy (i : ℕ) (k : ℕ) with hik | hik | hki
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hik) with hip1k | hip1k
      · have hk0 : 0 < (k : ℕ) := by omega
        simp only [hk0, ↓reduceDIte, schurEntry_of_lt wInv lam hik, mul_zero, zero_add]
        have heq1 : ip1 = k := Fin.ext hip1k
        have heq2 : (⟨(k : ℕ) - 1, by omega⟩ : Fin m) = i := by
          ext; dsimp; exact Nat.sub_eq_of_eq_add hip1k.symm
        rw [heq1, heq2, schurEntry_diag, schurEntry_diag]
      · have hk0 : 0 < (k : ℕ) := by omega
        have hip1_lt : (ip1 : ℕ) < (k : ℕ) := by dsimp [ip1]; omega
        have hi_lt : (i : ℕ) < (⟨(k : ℕ) - 1, by omega⟩ : Fin m).val := by dsimp; omega
        simp only [hk0, ↓reduceDIte, schurEntry_of_lt wInv lam hik,
          schurEntry_of_lt wInv lam hip1_lt, schurEntry_of_lt wInv lam hi_lt, mul_zero, add_zero]
    · obtain rfl : i = k := Fin.ext hik
      rw [schurEntry_diag, mul_one, schurEntry_of_le wInv lam (by dsimp [ip1]; omega)]
      have hip1_sub : (ip1 : ℕ) - (i : ℕ) = 1 := by dsimp [ip1]; omega
      rw [hip1_sub, pow_one]
      by_cases hk0 : 0 < (i : ℕ)
      · simp only [hk0, ↓reduceDIte]
        rw [schurEntry_of_le wInv lam (by dsimp; omega)]
        have hsub : (i : ℕ) - ((i : ℕ) - 1) = 1 := by omega
        have hidx : ((⟨(i : ℕ) - 1, by omega⟩ : Fin m) : ℕ) + 1 = (i : ℕ) := by dsimp; omega
        rw [hsub, hidx, pow_one]
        obtain ⟨k0, hk0'⟩ : ∃ k0, (i : ℕ) = k0 + 1 := Nat.exists_eq_succ_of_ne_zero hk0.ne'
        rw [hk0']
        have h1 : w * ((completeHomog (k0 + 1 + 1) 1 lam) * wInv) =
            completeHomog (k0 + 1 + 1) 1 lam := by
          calc w * ((completeHomog (k0 + 1 + 1) 1 lam) * wInv)
              = completeHomog (k0 + 1 + 1) 1 lam * (w * wInv) := by ring
            _ = completeHomog (k0 + 1 + 1) 1 lam := by rw [hw', mul_one]
        have h2 : w * (completeHomog (k0 + 1) 1 lam * wInv) =
            completeHomog (k0 + 1) 1 lam := by
          calc w * (completeHomog (k0 + 1) 1 lam * wInv)
              = completeHomog (k0 + 1) 1 lam * (w * wInv) := by ring
            _ = completeHomog (k0 + 1) 1 lam := by rw [hw', mul_one]
        rw [h1, h2]
        rw [show (1 : ℕ) = 0 + 1 from rfl, completeHomog_succ_succ, completeHomog_zero_deg]
        ring
      · simp only [hk0, ↓reduceDIte, add_zero]
        have hi0 : (i : ℕ) = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hi0, zero_add, completeHomog_one, pow_one]
        calc w * (lam 0 * wInv) = lam 0 * (w * wInv) := by ring
          _ = lam 0 := by rw [hw', mul_one]
    · rw [schurEntry_of_le wInv lam (by dsimp [ip1]; omega),
        schurEntry_of_le wInv lam hki.le]
      have hpow1 : (ip1 : ℕ) - (k : ℕ) = ((i : ℕ) - (k : ℕ)) + 1 := by dsimp [ip1]; omega
      rw [hpow1, pow_succ]
      have hw_cancel : ∀ x : R, w * (x * (wInv ^ ((i : ℕ) - (k : ℕ)) * wInv)) =
          x * wInv ^ ((i : ℕ) - (k : ℕ)) := fun x ↦ by
        calc w * (x * (wInv ^ ((i : ℕ) - (k : ℕ)) * wInv))
            = x * wInv ^ ((i : ℕ) - (k : ℕ)) * (w * wInv) := by ring
          _ = x * wInv ^ ((i : ℕ) - (k : ℕ)) := by rw [hw', mul_one]
      rw [hw_cancel]
      by_cases hk0 : 0 < (k : ℕ)
      · simp only [hk0, ↓reduceDIte]
        rw [schurEntry_of_le wInv lam (by dsimp; omega)]
        have hpow2 : (i : ℕ) - ((k : ℕ) - 1) = ((i : ℕ) - (k : ℕ)) + 1 := by omega
        have hidx : ((⟨(k : ℕ) - 1, by omega⟩ : Fin m) : ℕ) + 1 = (k : ℕ) := by dsimp; omega
        rw [hpow2, hidx, pow_succ, hw_cancel]
        obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) - (k : ℕ) = d + 1 :=
          Nat.exists_eq_succ_of_ne_zero (by omega)
        obtain ⟨k0, hk0'⟩ : ∃ k0, (k : ℕ) = k0 + 1 :=
          Nat.exists_eq_succ_of_ne_zero hk0.ne'
        rw [hd, hk0', completeHomog_succ_succ]
        ring
      · simp only [hk0, ↓reduceDIte, add_zero]
        have hk0_eq : (k : ℕ) = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk0_eq, zero_add, completeHomog_one, completeHomog_one, pow_succ']
        ring
  · have hilast : (i : ℕ) + 1 = m := by have := i.isLt; omega
    have hLHS : ∑ r : Fin m, sylvesterCompanion w b i r *
          schurCompanionTransform wInv lam r k =
        ∑ r : Fin m, b r * schurEntry wInv lam r k := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sylvesterCompanion_apply_last w b hilast, schurCompanionTransform_apply]
    rw [hLHS]
    have hsum_eq : ∑ r : Fin m, b r * schurEntry wInv lam r k =
        wInv ^ (m - 1 - (k : ℕ)) * ∑ r : Fin m,
          (if (k : ℕ) ≤ (r : ℕ) then
            (b r * w ^ (m - 1 - (r : ℕ))) * completeHomog ((k : ℕ) + 1) ((r : ℕ) - (k : ℕ)) lam
          else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hkr : (k : ℕ) ≤ (r : ℕ)
      · simp only [hkr, ↓reduceIte]
        rw [schurEntry_of_le wInv lam hkr]
        have hexp : m - 1 - (k : ℕ) = (m - 1 - (r : ℕ)) + ((r : ℕ) - (k : ℕ)) := by
          have := r.isLt; omega
        have hLHS_r : b r * (completeHomog ((k : ℕ) + 1) ((r : ℕ) - (k : ℕ)) lam *
              wInv ^ ((r : ℕ) - (k : ℕ))) =
            wInv ^ (m - 1 - (k : ℕ)) * (b r * w ^ (m - 1 - (r : ℕ)) *
              completeHomog ((k : ℕ) + 1) ((r : ℕ) - (k : ℕ)) lam) := by
          calc b r * (completeHomog ((k : ℕ) + 1) ((r : ℕ) - (k : ℕ)) lam *
                wInv ^ ((r : ℕ) - (k : ℕ)))
              = b r * completeHomog ((k : ℕ) + 1) ((r : ℕ) - (k : ℕ)) lam *
                  (wInv ^ ((r : ℕ) - (k : ℕ)) * (wInv * w) ^ (m - 1 - (r : ℕ))) := by
                rw [hw, one_pow, mul_one, mul_assoc]
            _ = wInv ^ ((m - 1 - (r : ℕ)) + ((r : ℕ) - (k : ℕ))) *
                  ((b r * w ^ (m - 1 - (r : ℕ))) *
                    completeHomog ((k : ℕ) + 1) ((r : ℕ) - (k : ℕ)) lam) := by
                rw [mul_pow, pow_add]; ring
            _ = wInv ^ (m - 1 - (k : ℕ)) *
                  (b r * w ^ (m - 1 - (r : ℕ)) *
                    completeHomog ((k : ℕ) + 1) ((r : ℕ) - (k : ℕ)) lam) := by
                rw [← hexp]
        rw [hLHS_r, mul_assoc]
      · have hrk : (r : ℕ) < (k : ℕ) := by omega
        simp only [hkr, ↓reduceIte, mul_zero, schurEntry_of_lt wInv lam hrk]
    rw [hsum_eq, sum_coeff_mul_completeHomog_eq hchar k.isLt]
    rw [schurEntry_of_le wInv lam (by omega)]
    have himk : (i : ℕ) - (k : ℕ) = m - 1 - (k : ℕ) := by omega
    rw [himk]
    by_cases hk0 : 0 < (k : ℕ)
    · simp only [hk0, ↓reduceDIte]
      rw [schurEntry_of_le wInv lam (by dsimp; omega)]
      have hexp2 : (i : ℕ) - ((k : ℕ) - 1) = (m - 1 - (k : ℕ)) + 1 := by omega
      have hidx : ((⟨(k : ℕ) - 1, by omega⟩ : Fin m) : ℕ) + 1 = (k : ℕ) := by dsimp; omega
      have hm1 : m - 1 - (k : ℕ) + 1 = m - (k : ℕ) := by omega
      rw [hexp2, hidx, pow_succ, hm1]
      have hw_c : w * (completeHomog (k : ℕ) (m - (k : ℕ)) lam *
            (wInv ^ (m - 1 - (k : ℕ)) * wInv)) =
          wInv ^ (m - 1 - (k : ℕ)) * completeHomog (k : ℕ) (m - (k : ℕ)) lam := by
        calc w * (completeHomog (k : ℕ) (m - (k : ℕ)) lam * (wInv ^ (m - 1 - (k : ℕ)) * wInv))
            = wInv ^ (m - 1 - (k : ℕ)) * completeHomog (k : ℕ) (m - (k : ℕ)) lam *
                (w * wInv) := by ring
          _ = _ := by rw [hw', mul_one]
      rw [hw_c]
      obtain ⟨k0, hk0'⟩ : ∃ k0, (k : ℕ) = k0 + 1 := Nat.exists_eq_succ_of_ne_zero hk0.ne'
      obtain ⟨d, hd⟩ : ∃ d, m - (k : ℕ) = d + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by have := k.isLt; omega)
      have hm1k : m - 1 - (k : ℕ) = d := by omega
      rw [hd, hm1k, hk0', completeHomog_succ_succ]
      ring
    · simp only [hk0, ↓reduceDIte, add_zero]
      have hk0_eq : (k : ℕ) = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hk0_eq, zero_add, Nat.sub_zero, completeHomog_one, completeHomog_one]
      have hm_eq : m = (m - 1) + 1 := by have := k.isLt; omega
      have hpow : lam 0 ^ m = lam 0 ^ (m - 1) * lam 0 := by
        conv_lhs => rw [hm_eq, pow_succ]
      rw [Nat.sub_zero, hpow]
      ring

/-- Conjugation form `T⁻¹ A T = J`. -/
theorem schurCompanionInv_mul_sylvesterCompanion_mul_transform {m : ℕ} {w wInv : R}
    (hw : wInv * w = 1) {b : Fin m → R} {lam : ℕ → R}
    (hchar : Polynomial.X ^ m -
        ∑ j : Fin m, Polynomial.C (b j * w ^ (m - 1 - (j : ℕ))) * Polynomial.X ^ (j : ℕ) =
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (lam k))) :
    schurCompanionInv wInv lam * sylvesterCompanion w b * schurCompanionTransform wInv lam =
      upperTriangularPrincipal w (fun k : Fin m ↦ lam k) := by
  rw [Matrix.mul_assoc, sylvesterCompanion_mul_schurCompanionTransform hw hchar,
    ← Matrix.mul_assoc, schurCompanionInv_mul_transform m, Matrix.one_mul]

/-- Any matrix `B` supported solely in the last row (`B i j = 0` for `i + 1 < m`) satisfies
`T⁻¹ * B = B`. -/
theorem schurCompanionInv_mul_lastRowMatrix {m : ℕ} (wInv : R) (lam : ℕ → R)
    (B : Matrix (Fin m) (Fin m) R)
    (hB : ∀ i j : Fin m, (i : ℕ) + 1 < m → B i j = 0) :
    schurCompanionInv wInv lam * B = B := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) + 1 < m
  · rw [hB i j hi]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : (k : ℕ) + 1 < m
    · rw [hB k j hk, mul_zero]
    · rw [schurCompanionInv_of_lt wInv lam (by omega), zero_mul]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      by_cases hk : (k : ℕ) + 1 < m
      · rw [hB k j hk, mul_zero]
      · exact (hki (Fin.ext (by have := i.isLt; have := k.isLt; omega))).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Explicit entries of `D = T⁻¹ * B * T = B * T` when `B` is supported in the last row. -/
theorem schurCompanionInv_mul_lastRowMatrix_mul_transform_apply {m : ℕ} (wInv : R) (lam : ℕ → R)
    (B : Matrix (Fin m) (Fin m) R)
    (hB : ∀ i j : Fin m, (i : ℕ) + 1 < m → B i j = 0) (i k : Fin m) :
    ((schurCompanionInv wInv lam * B * schurCompanionTransform wInv lam :
        Matrix (Fin m) (Fin m) R)) i k =
      if (i : ℕ) + 1 < m then 0
      else ∑ j : Fin m, if (k : ℕ) ≤ (j : ℕ) then B i j * schurEntry wInv lam j k else 0 := by
  rw [schurCompanionInv_mul_lastRowMatrix wInv lam B hB, Matrix.mul_apply]
  by_cases hi : (i : ℕ) + 1 < m
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hB i j hi, zero_mul]
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hkj : (k : ℕ) ≤ (j : ℕ)
    · simp only [hkj, ↓reduceIte, schurCompanionTransform_apply]
    · have hjk : (j : ℕ) < (k : ℕ) := by omega
      simp only [hkj, ↓reduceIte, schurCompanionTransform_apply, schurEntry_of_lt wInv lam hjk,
        mul_zero]

end CompanionMatrices

section NonUnitarityWitnesses

/-- Witness refuting unitarity of `T`: for `m = 2`, `lam 0 = 1`, `lam 1 = 1`, and `wInv = 1`,
`Tᴴ * T ≠ 1`. -/
theorem not_unitary_schurCompanionTransform_two :
    let T : Matrix (Fin 2) (Fin 2) ℂ :=
      schurCompanionTransform (1 : ℂ) (fun _ ↦ (1 : ℂ))
    Tᴴ * T ≠ 1 := by
  intro T h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h11
  simp only [T, Matrix.conjTranspose_apply, schurCompanionTransform_apply, schurEntry_diag,
    star_one, mul_one,
    schurEntry_of_le (1 : ℂ) (fun _ ↦ (1 : ℂ)) (by decide : ((0 : Fin 2) : ℕ) ≤ ((1 : Fin 2) : ℕ)),
    Fin.val_one, Fin.val_zero, tsub_zero, pow_one] at h11
  norm_num at h11

/-- Stronger witness refuting any unitary Schur similarity `U⁻¹ A U = J` for `m = 2`,
`lam 0 = 1`, `lam 1 = 1`, `w = 1`: `tr(Aᴴ * A) = 6 ≠ 3 = tr(Jᴴ * J)`, whereas unitary conjugation
preserves `tr(Mᴴ * M)`. -/
theorem not_exists_unitary_conj_sylvesterCompanion_eq_upperTriangularPrincipal :
    let w : ℂ := 1
    let lam : ℕ → ℂ := fun _ ↦ 1
    let b : Fin 2 → ℂ := ![-1, 2]
    let A := sylvesterCompanion w b
    let J := upperTriangularPrincipal w (fun k : Fin 2 ↦ lam k)
    ¬ ∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * A * U = J := by
  intro w lam b A J ⟨U, _, hU2, hconj⟩
  have htr : (Jᴴ * J).trace = (Aᴴ * A).trace := by
    have hJ : Jᴴ * J = Uᴴ * (Aᴴ * A) * U := by
      rw [← hconj]
      calc (Uᴴ * A * U)ᴴ * (Uᴴ * A * U)
          = (Uᴴ * (Aᴴ * Uᴴᴴ)) * (Uᴴ * A * U) := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Uᴴ * Aᴴ * (U * Uᴴ) * A * U := by
            simp [Matrix.mul_assoc]
        _ = Uᴴ * (Aᴴ * A) * U := by
            rw [hU2, Matrix.mul_one]
            simp [Matrix.mul_assoc]
    rw [hJ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  have hA_tr : (Aᴴ * A).trace = 6 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, A, w, b, Matrix.mul_apply,
      Matrix.conjTranspose_apply, sylvesterCompanion, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_neg]
  have hJ_tr : (Jᴴ * J).trace = 3 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, J, w, lam, Matrix.mul_apply,
      Matrix.conjTranspose_apply, upperTriangularPrincipal, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one]
    norm_num [star_one]
  rw [hJ_tr, hA_tr] at htr
  norm_num at htr

end NonUnitarityWitnesses

end PseudodifferentialHyperbolic
