module

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Pfaffian Adjugate, Arbitrary-Row Cofactor Expansion, and Jacobi Differential Formula

Building on `PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal`, this module develops the
characteristic-free Pfaffian adjugate and the Fréchet differential calculus of `Matrix.pfaffian`:

* **Pfaffian adjugate (`Matrix.pfaffianAdjugate`)**: for any commutative ring `R` and any `2m × 2m`
  matrix `A`, `pfaffianAdjugate A` is the alternating `2m × 2m` matrix whose lower-triangular entry
  `(j, i)` (`i < j`) is the signed complementary principal sub-Pfaffian
  `(-1) ^ (j - i - 1) * A.principalSubPfaffian (univ \ {i, j})`, matching the evaluated formal
  partial derivative of the generic Pfaffian polynomial with respect to `X_{i, j}`.
* **Arbitrary-row expansion, repeated-row vanishing, and adjugate identities**: over every
  commutative ring `R`, any alternating matrix `A` expands along every row `i` as
  `A.pfaffian = ∑ k, pfaffianAdjugate A i k * A k i`, vanishes whenever two distinct rows
  coincide, and satisfies the left and right adjugate identities
  `pfaffianAdjugate A * A = A.pfaffian • 1` and `A * pfaffianAdjugate A = A.pfaffian • 1`
  (yielding `pfaffianAdjugate A = A.pfaffian • A⁻¹` whenever `IsUnit A.det`).
* **Jacobi differential formula for the Pfaffian**: over any nontrivially normed field `𝕜` (with
  `Matrix.Norms.Operator`), `Matrix.pfaffian` is everywhere Fréchet differentiable with derivative
  `H ↦ ∑ i, ∑ j, if i < j then pfaffianAdjugate A j i * H i j else 0`. For every alternating
  direction `H`, `2 • (pfaffianDerivLinearMap A H) = (pfaffianAdjugate A * H).trace` holds
  characteristic-freely over any commutative ring, yielding the classical trace formula
  `D Pf(A)(H) = (1 / 2) * trace (pfaffianAdjugate A * H)` (and along differentiable alternating
  maps and curves) whenever `[NeZero (2 : 𝕜)]`.

## Main declarations

* `Matrix.EvenFinset.univ`, `Matrix.EvenFinset.val_univ`, `Matrix.EvenFinset.erasePair_comm`,
  `Matrix.principalSubPfaffian_univ`: full even index set and identification with `Matrix.pfaffian`.
* `Matrix.pfaffianAdjugate`, `Matrix.pfaffianAdjugate_def`, `Matrix.isAlternating_pfaffianAdjugate`,
  `Matrix.pfaffianAdjugate_apply_diag`, `Matrix.pfaffianAdjugate_apply_of_lt`,
  `Matrix.pfaffianAdjugate_apply_of_gt`, `Matrix.eval_pderiv_genericPrincipalSubPfaffian_univ`,
  `Matrix.pfaffianAdjugate_fin_two`, `Matrix.pfaffianAdjugate_smul`,
  `RingHom.map_pfaffianAdjugate`: characteristic-free Pfaffian adjugate and basic API.
* `Matrix.pfaffian_eq_sum_pfaffianAdjugate`, `Matrix.pfaffian_eq_zero_of_row_eq`,
  `Matrix.pfaffianAdjugate_mul`, `Matrix.mul_pfaffianAdjugate`,
  `Matrix.pfaffianAdjugate_eq_pfaffian_smul_inv`: arbitrary-row expansion, repeated-row vanishing,
  left/right adjugate identities, and inverse formula.
* `Matrix.pfaffianDerivLinearMap`, `Matrix.pfaffianDerivLinearMap_def`,
  `Matrix.pfaffianDerivLinearMap_apply`, `Matrix.two_nsmul_pfaffianDeriv_eq_trace`: algebraic
  Pfaffian derivative and characteristic-free doubled trace identity on alternating directions.
* `Matrix.pfaffianDerivCLM`, `Matrix.pfaffianDerivCLM_def`, `Matrix.pfaffianDerivCLM_apply`,
  `Matrix.hasFDerivAt_pfaffian`, `Matrix.differentiable_pfaffian`, `Matrix.fderiv_pfaffian_apply`,
  `Matrix.fderiv_pfaffian_apply_of_isAlternating`,
  `Matrix.fderiv_pfaffian_apply_inv_of_isAlternating`,
  `Matrix.isAlternating_fderiv_of_forall_isAlternating`,
  `Matrix.hasFDerivAt_pfaffian_of_isAlternating`,
  `Matrix.fderiv_pfaffian_comp_apply_of_isAlternating`,
  `Matrix.hasDerivAt_pfaffian_of_isAlternating`: Fréchet and 1-parameter Jacobi formulas for
  `Matrix.pfaffian`.
* `Matrix.exists_isAlternating_four_pfaffianAdjugate_mul_and_pfaffian_ne_zero`,
  `Matrix.exists_not_isAlternating_two_pfaffianAdjugate_mul_ne`: `[Nontrivial]` positive and
  hypothesis-sharpness witnesses.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Full Even Index Set and Pfaffian Adjugate -/

section PfaffianAdjugate

namespace EvenFinset

/-- The full subset `Finset.univ : Finset (Fin (2 * m))`, which has even cardinality `2 * m`. -/
def univ {m : ℕ} : EvenFinset (2 * m) :=
  ⟨Finset.univ, by simp⟩

@[simp, grind =]
theorem val_univ {m : ℕ} : (univ (m := m)).val = Finset.univ := rfl

/-- Every index `i : Fin (2 * m)` belongs to `EvenFinset.univ`. -/
theorem mem_univ {m : ℕ} (i : Fin (2 * m)) : i ∈ (univ (m := m)).val :=
  Finset.mem_univ i

/-- Removing `{i, j}` from an `EvenFinset` is symmetric in `i` and `j`. -/
theorem erasePair_comm {h : ℕ} (S : EvenFinset h) {i j : Fin h}
    (hi : i ∈ S.val) (hj : j ∈ S.val) (hij : i ≠ j) :
    S.erasePair hi hj hij = S.erasePair hj hi hij.symm :=
  Subtype.ext Finset.erase_right_comm

end EvenFinset

variable {R : Type*} [CommRing R]

/-- The principal sub-Pfaffian on the full index set `EvenFinset.univ` equals `Matrix.pfaffian`. -/
@[simp, grind =]
theorem principalSubPfaffian_univ {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    A.principalSubPfaffian EvenFinset.univ = A.pfaffian := by
  rw [principalSubPfaffian_eq_of_strictMono A EvenFinset.univ (f := id)
    strictMono_id (fun _ ↦ EvenFinset.mem_univ _) (by simp)]
  rfl

/-- The **characteristic-free Pfaffian adjugate** `pfaffianAdjugate A` of a `2m × 2m` matrix `A`.
It is the alternating matrix whose lower-triangular entry `(j, i)` (`i < j`) is
`(-1) ^ (j - i - 1) * A.principalSubPfaffian (univ \ {i, j})`, equal to the evaluated partial
derivative `∂Pf / ∂X_{i, j}` at `A`. -/
noncomputable def pfaffianAdjugate {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  ofStrictUpper fun e : StrictUpperIdx (2 * m) ↦
    -((-1 : R) ^ ((e.val.2 : ℕ) - (e.val.1 : ℕ) - 1) *
      A.principalSubPfaffian
        (EvenFinset.univ.erasePair (EvenFinset.mem_univ e.val.1)
            (EvenFinset.mem_univ e.val.2) e.property.ne))

/-- Definitional unfolding of `Matrix.pfaffianAdjugate` via `Matrix.ofStrictUpper`. -/
theorem pfaffianAdjugate_def {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    pfaffianAdjugate A =
      ofStrictUpper fun e : StrictUpperIdx (2 * m) ↦
        -((-1 : R) ^ ((e.val.2 : ℕ) - (e.val.1 : ℕ) - 1) *
          A.principalSubPfaffian
            (EvenFinset.univ.erasePair
              (EvenFinset.mem_univ e.val.1) (EvenFinset.mem_univ e.val.2) e.property.ne)) :=
  rfl

/-- `Matrix.pfaffianAdjugate A` is always alternating (`Aᵀ = -A` and zero diagonal). -/
theorem isAlternating_pfaffianAdjugate {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (pfaffianAdjugate A).IsAlternating :=
  isAlternating_ofStrictUpper _

@[simp, grind =]
theorem pfaffianAdjugate_apply_diag {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (i : Fin (2 * m)) :
    pfaffianAdjugate A i i = 0 :=
  ofStrictUpper_apply_diag _ i

@[simp, grind =]
theorem pfaffianAdjugate_apply_of_lt {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    {i j : Fin (2 * m)} (hij : i < j) :
    pfaffianAdjugate A i j =
      -((-1 : R) ^ ((j : ℕ) - (i : ℕ) - 1) *
        A.principalSubPfaffian
          (EvenFinset.univ.erasePair (EvenFinset.mem_univ i) (EvenFinset.mem_univ j) hij.ne)) :=
  ofStrictUpper_apply_of_lt _ ⟨(i, j), hij⟩

@[simp, grind =]
theorem pfaffianAdjugate_apply_of_gt {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    {i j : Fin (2 * m)} (hji : j < i) :
    pfaffianAdjugate A i j =
      (-1 : R) ^ ((i : ℕ) - (j : ℕ) - 1) *
        A.principalSubPfaffian
          (EvenFinset.univ.erasePair (EvenFinset.mem_univ j) (EvenFinset.mem_univ i) hji.ne) := by
  rw [pfaffianAdjugate_def, ofStrictUpper_apply_of_gt _ ⟨(j, i), hji⟩, neg_neg]

/-- For `i < j`, evaluating the partial derivative of the generic `2m × 2m` Pfaffian polynomial
with respect to `X_{i, j}` at `strictUpperOfMatrix A` recovers `pfaffianAdjugate A j i`. -/
theorem eval_pderiv_genericPrincipalSubPfaffian_univ {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) {i j : Fin (2 * m)} (hij : i < j) :
    MvPolynomial.eval (strictUpperOfMatrix A)
        (MvPolynomial.pderiv (⟨(i, j), hij⟩ : StrictUpperIdx (2 * m))
          (genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ)) =
      pfaffianAdjugate A j i := by
  rw [eval_pderiv_genericPrincipalSubPfaffian_of_mem A EvenFinset.univ hij
      (EvenFinset.mem_univ i) (EvenFinset.mem_univ j),
    pfaffianAdjugate_apply_of_gt A hij]
  have hfi : ((EvenFinset.univ (m := m)).val.filter (· < i)).card = (i : ℕ) := by
    rw [EvenFinset.val_univ, show Finset.univ.filter (· < i) = Finset.Iio i by ext x; simp,
      Fin.card_Iio]
  have hfj : ((EvenFinset.univ (m := m)).val.filter (· < j)).card = (j : ℕ) := by
    rw [EvenFinset.val_univ, show Finset.univ.filter (· < j) = Finset.Iio j by ext x; simp,
      Fin.card_Iio]
  rw [hfi, hfj]

/-- Explicit `2 × 2` formula for `Matrix.pfaffianAdjugate`: the constant matrix with `-1` above
the diagonal, `1` below the diagonal, and `0` on the diagonal. -/
theorem pfaffianAdjugate_fin_two (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R) :
    pfaffianAdjugate A =
      Matrix.of fun i j : Fin (2 * 1) ↦ if i < j then (-1 : R) else if j < i then 1 else 0 := by
  ext i j
  rw [Matrix.of_apply]
  have hemp (a b : Fin (2 * 1)) (hab : a ≠ b) :
      EvenFinset.univ.erasePair (EvenFinset.mem_univ a) (EvenFinset.mem_univ b) hab =
        EvenFinset.empty := by
    apply Subtype.ext
    ext x
    simp only [EvenFinset.val_erasePair, EvenFinset.val_univ, EvenFinset.val_empty,
      Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_and_or,
      not_not]
    have ha := a.isLt; have hb := b.isLt; have hx := x.isLt
    have hab' : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
    by_cases hxb : x = b
    · exact Or.inl hxb
    · right; apply Fin.ext; have hxb' : (x : ℕ) ≠ (b : ℕ) := fun h ↦ hxb (Fin.ext h); omega
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hsub : (j : ℕ) - (i : ℕ) - 1 = 0 := by
      have hi := i.isLt; have hj := j.isLt; have : (i : ℕ) < (j : ℕ) := hij; omega
    simp [hij, hemp i j hij.ne, hsub]
  · simp
  · have hsub : (i : ℕ) - (j : ℕ) - 1 = 0 := by
      have hi := i.isLt; have hj := j.isLt; have : (j : ℕ) < (i : ℕ) := hji; omega
    simp [hji, hji.not_gt, hemp j i hji.ne, hsub]

/-- Scalar homogeneity of `Matrix.pfaffianAdjugate`: scaling a `2m × 2m` matrix `A` by `c : R`
scales its Pfaffian adjugate by `c ^ (m - 1)`. -/
@[simp, grind =]
theorem pfaffianAdjugate_smul {m : ℕ} (c : R) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    pfaffianAdjugate (c • A) = c ^ (m - 1) • pfaffianAdjugate A := by
  cases m with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m =>
    have hsub (a b : Fin (2 * (m + 1))) (hab : a ≠ b) :
        (c • A).principalSubPfaffian
            (EvenFinset.univ.erasePair (EvenFinset.mem_univ a) (EvenFinset.mem_univ b) hab) =
          c ^ m * A.principalSubPfaffian
            (EvenFinset.univ.erasePair (EvenFinset.mem_univ a) (EvenFinset.mem_univ b) hab) := by
      set S := EvenFinset.univ.erasePair (EvenFinset.mem_univ a) (EvenFinset.mem_univ b) hab
      have hcard : S.val.card = 2 * m := by
        rw [EvenFinset.card_erasePair EvenFinset.univ (EvenFinset.mem_univ a)
          (EvenFinset.mem_univ b) hab, EvenFinset.val_univ, Finset.card_univ, Fintype.card_fin]
        omega
      rw [principalSubPfaffian_eq_of_strictMono (c • A) S (S.val.orderEmbOfFin hcard).strictMono
            (fun k ↦ Finset.orderEmbOfFin_mem S.val hcard k) hcard,
          principalSubPfaffian_eq_of_strictMono A S (S.val.orderEmbOfFin hcard).strictMono
            (fun k ↦ Finset.orderEmbOfFin_mem S.val hcard k) hcard]
      have hsmul_sub : (c • A).submatrix (S.val.orderEmbOfFin hcard) (S.val.orderEmbOfFin hcard) =
          c • A.submatrix (S.val.orderEmbOfFin hcard) (S.val.orderEmbOfFin hcard) := rfl
      rw [hsmul_sub, pfaffian_smul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [pfaffianAdjugate_apply_of_lt _ hij, pfaffianAdjugate_apply_of_lt _ hij, hsub i j hij.ne]
      ring
    · simp
    · rw [pfaffianAdjugate_apply_of_gt _ hji, pfaffianAdjugate_apply_of_gt _ hji, hsub j i hji.ne]
      ring

end PfaffianAdjugate

end Matrix

namespace RingHom

/-- **Base-change naturality of `Matrix.pfaffianAdjugate`**: every ring homomorphism commutes
entrywise with the Pfaffian adjugate. -/
theorem map_pfaffianAdjugate {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (Matrix.pfaffianAdjugate A).map φ = Matrix.pfaffianAdjugate (A.map φ) := by
  ext i j
  rw [Matrix.map_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Matrix.pfaffianAdjugate_apply_of_lt A hij,
      Matrix.pfaffianAdjugate_apply_of_lt (A.map φ) hij,
      map_neg, map_mul, map_pow, map_neg, map_one, φ.map_principalSubPfaffian]
  · simp
  · rw [Matrix.pfaffianAdjugate_apply_of_gt A hji,
      Matrix.pfaffianAdjugate_apply_of_gt (A.map φ) hji,
      map_mul, map_pow, map_neg, map_one, φ.map_principalSubPfaffian]

end RingHom

/-! ### 2. Row Cofactor Expansion, Repeated-Row Vanishing, and Adjugate Identities -/

namespace Matrix

section AdjugateIdentities

variable {R : Type*} [CommRing R]

private theorem neg_one_pow_eq_of_even_diff (a b : ℕ) (h : ∃ k : ℕ, a + b = 2 * k) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  obtain ⟨k, hk⟩ := h
  have hprod : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
    rw [← pow_add, hk, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ a
      = (-1 : R) ^ a * ((-1 : R) ^ b * (-1 : R) ^ b) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = ((-1 : R) ^ a * (-1 : R) ^ b) * (-1 : R) ^ b := (mul_assoc _ _ _).symm
    _ = (-1 : R) ^ b := by rw [hprod, one_mul]

/-- **Arbitrary-row Pfaffian cofactor expansion.** For any alternating `2m × 2m` matrix `A` and any
row index `i : Fin (2 * m)`, `A.pfaffian = ∑ k, pfaffianAdjugate A i k * A k i`. -/
theorem pfaffian_eq_sum_pfaffianAdjugate {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : A.IsAlternating) (i : Fin (2 * m)) :
    A.pfaffian = ∑ k, pfaffianAdjugate A i k * A k i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    let σ : Equiv.Perm (Fin (2 * (m + 1))) := i.cycleRange.symm
    have hperm := pfaffian_submatrix_perm_of_isAlt hA.transpose_eq_neg hA.diag_eq_zero σ
    have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = (-1 : R) ^ (i : ℕ) := by
      rw [show Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (i : ℕ) by
        rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange]]
      simp
    have hA_eq : A.pfaffian = (-1 : R) ^ (i : ℕ) * (A.submatrix σ σ).pfaffian := by
      rw [hperm, hsign, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul]
    rw [hA_eq, pfaffian_succ, Finset.mul_sum]
    have hsum_succAbove :
        ∑ k : Fin (2 * (m + 1)), pfaffianAdjugate A i k * A k i =
          ∑ k : Fin (2 * m + 1), pfaffianAdjugate A i (i.succAbove k) * A (i.succAbove k) i := by
      have h := Fin.sum_univ_succAbove (n := 2 * m + 1)
        (fun k : Fin (2 * (m + 1)) ↦ pfaffianAdjugate A i k * A k i) i
      rw [pfaffianAdjugate_apply_diag, zero_mul, zero_add] at h
      exact h
    rw [hsum_succAbove]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set j : Fin (2 * (m + 1)) := i.succAbove k
    have hji_ne : j ≠ i := Fin.succAbove_ne i k
    have hsub_pf :
        ((A.submatrix σ σ).submatrix (Fin.succ ∘ k.succAbove)
          (Fin.succ ∘ k.succAbove)).pfaffian =
          A.principalSubPfaffian
            (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
              (EvenFinset.mem_univ j) hji_ne.symm) := by
      symm
      let g : Fin (2 * m) → Fin (2 * (m + 1)) := i.succAbove ∘ k.succAbove
      have hg_mono : StrictMono g := (Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove k)
      have hg_mem : ∀ r : Fin (2 * m),
          g r ∈ (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
            (EvenFinset.mem_univ j) hji_ne.symm).val :=
        fun r ↦ by
          rw [EvenFinset.val_erasePair, Finset.mem_erase, Finset.mem_erase]
          exact ⟨fun heq ↦ Fin.succAbove_ne k r (Fin.succAbove_right_injective heq),
            Fin.succAbove_ne i (k.succAbove r), EvenFinset.mem_univ _⟩
      have hcard :
          (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
            (EvenFinset.mem_univ j) hji_ne.symm).val.card = 2 * m := by
        rw [EvenFinset.card_erasePair, EvenFinset.val_univ, Finset.card_univ, Fintype.card_fin]
        omega
      rw [principalSubPfaffian_eq_of_strictMono A _ hg_mono hg_mem hcard]
      congr 1; ext a b; simp [σ, g, Fin.cycleRange_symm_succ]
    have h0k : (A.submatrix σ σ) 0 k.succ = A i j := by
      rw [submatrix_apply, Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ]
    rw [h0k, hsub_pf, hA.apply_symm j i]
    rcases lt_or_gt_of_ne hji_ne with hlt | hgt
    · have hkv : (k : ℕ) = (j : ℕ) := by
        have hcast : k.castSucc < i := by
          by_contra hle
          rw [not_lt] at hle
          have hj_eq : j = k.succ := Fin.succAbove_of_le_castSucc i k hle
          have : i < j := by rw [hj_eq]; exact lt_of_le_of_lt hle k.castSucc_lt_succ
          exact hlt.not_gt this
        have hj_eq : j = k.castSucc := Fin.succAbove_of_castSucc_lt i k hcast
        rw [hj_eq, Fin.val_castSucc]
      rw [pfaffianAdjugate_apply_of_gt A hlt,
        EvenFinset.erasePair_comm EvenFinset.univ (EvenFinset.mem_univ i)
          (EvenFinset.mem_univ j) hji_ne.symm]
      have hpow : (-1 : R) ^ ((i : ℕ) + (k : ℕ) + 1) = (-1 : R) ^ ((i : ℕ) - (j : ℕ) - 1) :=
        neg_one_pow_eq_of_even_diff _ _ ⟨(i : ℕ), by
          have : (j : ℕ) < (i : ℕ) := hlt; omega⟩
      calc (-1 : R) ^ (i : ℕ) * ((-1 : R) ^ (k : ℕ) * -A j i *
              A.principalSubPfaffian
                (EvenFinset.univ.erasePair (EvenFinset.mem_univ j)
                  (EvenFinset.mem_univ i) hlt.ne))
          = (-1 : R) ^ ((i : ℕ) + (k : ℕ) + 1) *
              A.principalSubPfaffian
                (EvenFinset.univ.erasePair (EvenFinset.mem_univ j)
                  (EvenFinset.mem_univ i) hlt.ne) *
              A j i := by rw [pow_succ, pow_add]; ring
        _ = (-1 : R) ^ ((i : ℕ) - (j : ℕ) - 1) *
              A.principalSubPfaffian
                (EvenFinset.univ.erasePair (EvenFinset.mem_univ j)
                  (EvenFinset.mem_univ i) hlt.ne) *
              A j i := by rw [hpow]
    · have hkv : (k : ℕ) + 1 = (j : ℕ) := by
        have hle : i ≤ k.castSucc := by
          by_contra hlt'
          rw [not_le] at hlt'
          have hj_eq : j = k.castSucc := Fin.succAbove_of_castSucc_lt i k hlt'
          have : j < i := by rw [hj_eq]; exact hlt'
          exact hgt.not_gt this
        have hj_eq : j = k.succ := Fin.succAbove_of_le_castSucc i k hle
        rw [hj_eq, Fin.val_succ]
      rw [pfaffianAdjugate_apply_of_lt A hgt]
      have hpow : (-1 : R) ^ ((i : ℕ) + (k : ℕ)) = (-1 : R) ^ ((j : ℕ) - (i : ℕ) - 1) :=
        neg_one_pow_eq_of_even_diff _ _ ⟨(j : ℕ) - 1, by
          have : (i : ℕ) < (j : ℕ) := hgt; omega⟩
      calc (-1 : R) ^ (i : ℕ) * ((-1 : R) ^ (k : ℕ) * -A j i *
              A.principalSubPfaffian
                (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
                  (EvenFinset.mem_univ j) hgt.ne))
          = -((-1 : R) ^ ((i : ℕ) + (k : ℕ)) *
              A.principalSubPfaffian
                (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
                  (EvenFinset.mem_univ j) hgt.ne)) *
              A j i := by rw [pow_add]; ring
        _ = -((-1 : R) ^ ((j : ℕ) - (i : ℕ) - 1) *
              A.principalSubPfaffian
                (EvenFinset.univ.erasePair (EvenFinset.mem_univ i)
                  (EvenFinset.mem_univ j) hgt.ne)) *
              A j i := by rw [hpow]

/-- **Repeated-row Pfaffian vanishing.** If an alternating `2m × 2m` matrix `A` has two distinct
identical rows `r ≠ s`, then `A.pfaffian = 0`. -/
theorem pfaffian_eq_zero_of_row_eq {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : A.IsAlternating) {r s : Fin (2 * m)} (hrs : r ≠ s) (hrow : ∀ k, A r k = A s k) :
    A.pfaffian = 0 := by
  cases m with
  | zero => exact Fin.elim0 r
  | succ m =>
    let B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R := transvection r s (-1)
    have hdet : B.det = 1 := det_transvection_of_ne r s hrs (-1)
    have hcong := pfaffian_transpose_mul_mul hA.transpose_eq_neg hA.diag_eq_zero B
    rw [hdet, one_mul] at hcong
    rw [← hcong]
    have hBAB_alt : (Bᵀ * A * B).IsAlternating :=
      isAlternating_iff.mpr
        ⟨transpose_transpose_mul_mul_of_isAlt hA.transpose_eq_neg B,
          diag_transpose_mul_mul_of_isAlt hA.transpose_eq_neg hA.diag_eq_zero B⟩
    refine pfaffian_eq_zero_of_row_zero hBAB_alt s fun k ↦ ?_
    have hBA : ∀ b, (Bᵀ * A) s b = 0 := fun b ↦ by
      rw [Matrix.mul_apply]
      have hB_col : ∀ a, Bᵀ s a = (if a = s then (1 : R) else 0) - (if a = r then 1 else 0) :=
        fun a ↦ by
          simp only [transpose_apply, B, transvection, Matrix.add_apply, Matrix.one_apply,
            Matrix.single_apply, eq_comm (a := a), and_true]
          split_ifs <;> ring
      simp only [hB_col, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hrow b, sub_self]
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [hBA b, zero_mul]

/-- **Left Pfaffian adjugate identity.** For every alternating `2m × 2m` matrix `A`,
`pfaffianAdjugate A * A = A.pfaffian • 1`. -/
theorem pfaffianAdjugate_mul {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : A.IsAlternating) :
    pfaffianAdjugate A * A = A.pfaffian • 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    exact (pfaffian_eq_sum_pfaffianAdjugate hA i).symm
  · simp only [hij, ↓reduceIte, mul_zero]
    let f : Fin (2 * m) → Fin (2 * m) := fun r ↦ if r = i then j else r
    let A' : Matrix (Fin (2 * m)) (Fin (2 * m)) R := A.submatrix f f
    have hA'_alt : A'.IsAlternating := hA.submatrix f
    have hA'_row : ∀ k, A' i k = A' j k := fun k ↦ by
      simp [A', f, Ne.symm hij]
    have hA'_pf : A'.pfaffian = 0 := pfaffian_eq_zero_of_row_eq hA'_alt hij hA'_row
    rw [pfaffian_eq_sum_pfaffianAdjugate hA'_alt i] at hA'_pf
    rw [← hA'_pf]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp
    · have hsub_eq (a b : Fin (2 * m)) (hab : a ≠ b) (hai : i = a ∨ i = b) :
          A'.principalSubPfaffian
              (EvenFinset.univ.erasePair (EvenFinset.mem_univ a) (EvenFinset.mem_univ b) hab) =
            A.principalSubPfaffian
              (EvenFinset.univ.erasePair (EvenFinset.mem_univ a) (EvenFinset.mem_univ b) hab) := by
        rw [principalSubPfaffian_def, principalSubPfaffian_def]
        congr 1; ext r s
        have hr_ne : (EvenFinset.univ.erasePair (EvenFinset.mem_univ a)
            (EvenFinset.mem_univ b) hab).orderEmb r ≠ i := by
          have hmem := EvenFinset.orderEmb_mem
            (EvenFinset.univ.erasePair (EvenFinset.mem_univ a) (EvenFinset.mem_univ b) hab) r
          simp only [EvenFinset.val_erasePair, Finset.mem_erase] at hmem
          rcases hai with rfl | rfl
          · exact hmem.2.1
          · exact hmem.1
        have hs_ne : (EvenFinset.univ.erasePair (EvenFinset.mem_univ a)
            (EvenFinset.mem_univ b) hab).orderEmb s ≠ i := by
          have hmem := EvenFinset.orderEmb_mem
            (EvenFinset.univ.erasePair (EvenFinset.mem_univ a) (EvenFinset.mem_univ b) hab) s
          simp only [EvenFinset.val_erasePair, Finset.mem_erase] at hmem
          rcases hai with rfl | rfl
          · exact hmem.2.1
          · exact hmem.1
        simp only [A', Matrix.submatrix_apply, f, hr_ne, hs_ne, ↓reduceIte]
      have hadj : pfaffianAdjugate A' i k = pfaffianAdjugate A i k := by
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [pfaffianAdjugate_apply_of_gt A' hlt, pfaffianAdjugate_apply_of_gt A hlt,
            hsub_eq k i hlt.ne (Or.inr rfl)]
        · rw [pfaffianAdjugate_apply_of_lt A' hgt, pfaffianAdjugate_apply_of_lt A hgt,
            hsub_eq i k hgt.ne (Or.inl rfl)]
      have hentry : A' k i = A k j := by simp [A', f, hki]
      rw [hadj, hentry]

/-- **Right Pfaffian adjugate identity.** For every alternating `2m × 2m` matrix `A`,
`A * pfaffianAdjugate A = A.pfaffian • 1`. -/
theorem mul_pfaffianAdjugate {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : A.IsAlternating) :
    A * pfaffianAdjugate A = A.pfaffian • 1 := by
  have h := congrArg Matrix.transpose (pfaffianAdjugate_mul hA)
  rw [transpose_mul, hA.transpose_eq_neg, (isAlternating_pfaffianAdjugate A).transpose_eq_neg,
    neg_mul_neg, transpose_smul, transpose_one] at h
  exact h

/-- When an alternating `2m × 2m` matrix `A` has unit determinant, its Pfaffian adjugate equals
`A.pfaffian • A⁻¹`. -/
theorem pfaffianAdjugate_eq_pfaffian_smul_inv {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating) (hu : IsUnit A.det) :
    pfaffianAdjugate A = A.pfaffian • A⁻¹ := by
  calc pfaffianAdjugate A
      = pfaffianAdjugate A * (A * A⁻¹) := by rw [mul_nonsing_inv A hu, Matrix.mul_one]
    _ = (pfaffianAdjugate A * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (A.pfaffian • 1) * A⁻¹ := by rw [pfaffianAdjugate_mul hA]
    _ = A.pfaffian • A⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]

end AdjugateIdentities

/-! ### 3. Algebraic Pfaffian Derivative and Trace Identity -/

section AlgebraicDeriv

variable {R : Type*} [CommRing R]

/-- The algebraic first-order differential linear map of `Matrix.pfaffian` at `A`, sending a
direction matrix `H` to `∑ i, ∑ j, if i < j then pfaffianAdjugate A j i * H i j else 0`. -/
noncomputable def pfaffianDerivLinearMap {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R →ₗ[R] R where
  toFun H := ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
    if i < j then pfaffianAdjugate A j i * H i j else 0
  map_add' H₁ H₂ := by
    simp only [Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  map_smul' c H := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring

/-- Definitional unfolding of `Matrix.pfaffianDerivLinearMap`. -/
theorem pfaffianDerivLinearMap_def {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (pfaffianDerivLinearMap A : Matrix (Fin (2 * m)) (Fin (2 * m)) R → R) =
      fun H ↦ ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        if i < j then pfaffianAdjugate A j i * H i j else 0 :=
  rfl

@[simp, grind =]
theorem pfaffianDerivLinearMap_apply {m : ℕ} (A H : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    pfaffianDerivLinearMap A H =
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        if i < j then pfaffianAdjugate A j i * H i j else 0 :=
  rfl

/-- **Characteristic-free doubled trace identity for the Pfaffian differential.** For any `2m × 2m`
matrix `A` and any alternating direction `H` over an arbitrary commutative ring `R`, doubling the
strictly upper-triangular Pfaffian differential recovers `(pfaffianAdjugate A * H).trace`. -/
theorem two_nsmul_pfaffianDeriv_eq_trace {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    {H : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hH : H.IsAlternating) :
    2 • (∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        if i < j then pfaffianAdjugate A j i * H i j else 0) =
      (pfaffianAdjugate A * H).trace := by
  rw [two_nsmul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hsplit (j i : Fin (2 * m)) :
      pfaffianAdjugate A j i * H i j =
        (if i < j then pfaffianAdjugate A j i * H i j else 0) +
          (if j < i then pfaffianAdjugate A i j * H j i else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, ↓reduceIte, hij.not_gt, add_zero]
    · simp only [lt_irrefl, ↓reduceIte, add_zero, pfaffianAdjugate_apply_diag, zero_mul]
    · simp only [hji.not_gt, ↓reduceIte, hji, zero_add]
      rw [(isAlternating_pfaffianAdjugate A).apply_symm i j, hH.apply_symm j i, neg_mul_neg]
  have hsum_j (j : Fin (2 * m)) :
      ∑ i : Fin (2 * m), pfaffianAdjugate A j i * H i j =
        (∑ i : Fin (2 * m), if i < j then pfaffianAdjugate A j i * H i j else 0) +
          (∑ i : Fin (2 * m), if j < i then pfaffianAdjugate A i j * H j i else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hsplit j i
  simp_rw [hsum_j, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ if i < j then pfaffianAdjugate A j i * H i j else 0)]

end AlgebraicDeriv

/-! ### 4. Jacobi Fréchet Differential Formula for `Matrix.pfaffian` -/

section JacobiDifferential

open scoped Matrix.Norms.Operator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The continuous linear map `Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 →L[𝕜] 𝕜` realizing
the Fréchet derivative of `Matrix.pfaffian` at `A`. -/
noncomputable def pfaffianDerivCLM {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 →L[𝕜] 𝕜 :=
  ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
    if i < j then
      pfaffianAdjugate A j i •
        ({ toFun := fun M : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 ↦ M i j
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl
           cont := (continuous_apply j).comp (continuous_apply i) } :
          Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 →L[𝕜] 𝕜)
    else 0

/-- Definitional unfolding of `Matrix.pfaffianDerivCLM` via `Matrix.pfaffianDerivLinearMap`. -/
theorem pfaffianDerivCLM_def {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜) :
    (pfaffianDerivCLM A : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 →ₗ[𝕜] 𝕜) =
      pfaffianDerivLinearMap A := by
  ext H
  simp only [ContinuousLinearMap.coe_coe, pfaffianDerivCLM, FunLike.coe_sum,
    Finset.sum_apply, pfaffianDerivLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

@[simp, grind =]
theorem pfaffianDerivCLM_apply {m : ℕ} (A H : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜) :
    pfaffianDerivCLM A H =
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        if i < j then pfaffianAdjugate A j i * H i j else 0 := by
  have h := congrArg (fun L : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 →ₗ[𝕜] 𝕜 ↦ L H)
    (pfaffianDerivCLM_def A)
  exact h

private def strictUpperCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] (StrictUpperIdx n → 𝕜) :=
  { toFun := strictUpperOfMatrix
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_pi fun e ↦ (continuous_apply e.val.2).comp (continuous_apply e.val.1) }

/-- **Jacobi Fréchet differential formula for `Matrix.pfaffian`.** Over any nontrivially normed
field `𝕜`, `M ↦ M.pfaffian` has Fréchet derivative `pfaffianDerivCLM A` at every `2m × 2m`
matrix `A`. -/
theorem hasFDerivAt_pfaffian {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜) :
    HasFDerivAt (fun M : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 ↦ M.pfaffian)
      (pfaffianDerivCLM A) A := by
  let p := genericPrincipalSubPfaffian 𝕜 (2 * m) EvenFinset.univ
  have heq : (fun M : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 ↦ M.pfaffian) =
      (fun u : StrictUpperIdx (2 * m) → 𝕜 ↦ MvPolynomial.eval u p) ∘
        strictUpperCLM (𝕜 := 𝕜) (2 * m) := by
    funext M
    simp only [Function.comp_apply, p]
    change M.pfaffian = MvPolynomial.eval (strictUpperOfMatrix M)
      (genericPrincipalSubPfaffian 𝕜 (2 * m) EvenFinset.univ)
    rw [eval_genericPrincipalSubPfaffian_strictUpperOfMatrix, principalSubPfaffian_univ]
  rw [heq]
  have hcomp := (MvPolynomial.hasFDerivAt_eval p (strictUpperCLM (𝕜 := 𝕜) (2 * m) A)).comp A
    (strictUpperCLM (𝕜 := 𝕜) (2 * m)).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext H
  change
      (∑ j, MvPolynomial.eval (strictUpperCLM (𝕜 := 𝕜) (2 * m) A)
        (MvPolynomial.pderiv j p) •
        (ContinuousLinearMap.proj j : (StrictUpperIdx (2 * m) → 𝕜) →L[𝕜] 𝕜))
        (strictUpperCLM (𝕜 := 𝕜) (2 * m) H) = pfaffianDerivCLM A H
  rw [pfaffianDerivCLM_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  change ∑ e : StrictUpperIdx (2 * m),
      MvPolynomial.eval (strictUpperOfMatrix A) (MvPolynomial.pderiv e p) * H e.val.1 e.val.2 =
    ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
      if i < j then pfaffianAdjugate A j i * H i j else 0
  have hterm (e : StrictUpperIdx (2 * m)) :
      MvPolynomial.eval (strictUpperOfMatrix A) (MvPolynomial.pderiv e p) * H e.val.1 e.val.2 =
        pfaffianAdjugate A e.val.2 e.val.1 * H e.val.1 e.val.2 := by
    rw [eval_pderiv_genericPrincipalSubPfaffian_univ A e.property]
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  calc ∑ e : StrictUpperIdx (2 * m), pfaffianAdjugate A e.val.2 e.val.1 * H e.val.1 e.val.2
      = ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * m) × Fin (2 * m) ↦ q.1 < q.2),
          pfaffianAdjugate A q.2 q.1 * H q.1 q.2 :=
        (Finset.sum_subtype
          (Finset.univ.filter fun q : Fin (2 * m) × Fin (2 * m) ↦ q.1 < q.2)
          (fun _ ↦ Finset.mem_filter_univ _)
          (fun q : Fin (2 * m) × Fin (2 * m) ↦ pfaffianAdjugate A q.2 q.1 * H q.1 q.2)).symm
    _ = ∑ q : Fin (2 * m) × Fin (2 * m),
          if q.1 < q.2 then pfaffianAdjugate A q.2 q.1 * H q.1 q.2 else 0 :=
        Finset.sum_filter _ _

/-- `Matrix.pfaffian` is everywhere differentiable over any nontrivially normed field `𝕜`. -/
theorem differentiable_pfaffian {m : ℕ} :
    Differentiable 𝕜 (fun M : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 ↦ M.pfaffian) :=
  fun A ↦ (hasFDerivAt_pfaffian A).differentiableAt

/-- Explicit directional Fréchet derivative of `Matrix.pfaffian` at `A` in direction `H`. -/
theorem fderiv_pfaffian_apply {m : ℕ} (A H : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜) :
    fderiv 𝕜 (fun M : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 ↦ M.pfaffian) A H =
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        if i < j then pfaffianAdjugate A j i * H i j else 0 := by
  rw [(hasFDerivAt_pfaffian A).fderiv, pfaffianDerivCLM_apply]

/-- **Jacobi trace formula for the Pfaffian differential on alternating directions.** When
`[NeZero (2 : 𝕜)]` and `H` is alternating,
`fderiv 𝕜 Matrix.pfaffian A H = (1 / 2) * trace (pfaffianAdjugate A * H)`. -/
theorem fderiv_pfaffian_apply_of_isAlternating [NeZero (2 : 𝕜)] {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜)
    {H : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜} (hH : H.IsAlternating) :
    fderiv 𝕜 (fun M : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 ↦ M.pfaffian) A H =
      (1 / 2 : 𝕜) * (pfaffianAdjugate A * H).trace := by
  rw [fderiv_pfaffian_apply, ← two_nsmul_pfaffianDeriv_eq_trace A hH, nsmul_eq_mul,
    Nat.cast_ofNat]
  have h2 : (2 : 𝕜) ≠ 0 := NeZero.ne (2 : 𝕜)
  field_simp [h2]

/-- **Jacobi inverse-trace formula for the Pfaffian differential.** For an invertible alternating
matrix `A` and alternating direction `H` over a field with `[NeZero (2 : 𝕜)]`,
`fderiv 𝕜 Matrix.pfaffian A H = (1 / 2) * A.pfaffian * trace (A⁻¹ * H)`. -/
theorem fderiv_pfaffian_apply_inv_of_isAlternating [NeZero (2 : 𝕜)] {m : ℕ}
    {A H : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜} (hA : A.IsAlternating) (hu : IsUnit A.det)
    (hH : H.IsAlternating) :
    fderiv 𝕜 (fun M : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 ↦ M.pfaffian) A H =
      (1 / 2 : 𝕜) * A.pfaffian * (A⁻¹ * H).trace := by
  rw [fderiv_pfaffian_apply_of_isAlternating A hH, pfaffianAdjugate_eq_pfaffian_smul_inv hA hu,
    Matrix.smul_mul, trace_smul, smul_eq_mul, mul_assoc]

/-- The Fréchet derivative of a map taking values in alternating matrices takes values in
alternating matrices. -/
theorem isAlternating_fderiv_of_forall_isAlternating {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {n : ℕ} {f : E → Matrix (Fin n) (Fin n) 𝕜}
    {f' : E →L[𝕜] Matrix (Fin n) (Fin n) 𝕜} {x : E}
    (hf : HasFDerivAt f f' x) (hAlt : ∀ y, (f y).IsAlternating) (v : E) :
    (f' v).IsAlternating := by
  let entry (i j : Fin n) : Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] 𝕜 :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hentry (i j : Fin n) : HasFDerivAt (fun y ↦ f y i j) ((entry i j).comp f') x :=
    (entry i j).hasFDerivAt.comp x hf
  refine isAlternating_iff.mpr ⟨?_, ?_⟩
  · ext i j
    rw [transpose_apply, Matrix.neg_apply]
    have hsum : HasFDerivAt (fun y ↦ f y j i + f y i j)
        ((entry j i).comp f' + (entry i j).comp f') x :=
      (hentry j i).add (hentry i j)
    have hzero : (fun y ↦ f y j i + f y i j) = fun _ ↦ (0 : 𝕜) := by
      funext y
      rw [(hAlt y).apply_symm i j, neg_add_cancel]
    rw [hzero] at hsum
    have h0 :=
      congrArg (fun L : E →L[𝕜] 𝕜 ↦ L v) (hsum.unique (hasFDerivAt_const (0 : 𝕜) x))
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · intro i
    have hdiag := hentry i i
    have hzero : (fun y ↦ f y i i) = fun _ ↦ (0 : 𝕜) := by
      funext y; exact (hAlt y).diag_eq_zero i
    rw [hzero] at hdiag
    have h0 :=
      congrArg (fun L : E →L[𝕜] 𝕜 ↦ L v) (hdiag.unique (hasFDerivAt_const (0 : 𝕜) x))
    rw [ContinuousLinearMap.comp_apply, zero_apply] at h0
    exact h0

/-- **Chain-rule Jacobi formula along maps with alternating derivatives.** If `f` has Fréchet
derivative `f'` at `x` with `∀ v, (f' v).IsAlternating` and `[NeZero (2 : 𝕜)]`, then
`y ↦ (f y).pfaffian` has Fréchet derivative
`v ↦ (1 / 2) * trace (pfaffianAdjugate (f x) * f' v)`. -/
theorem hasFDerivAt_pfaffian_of_isAlternating {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NeZero (2 : 𝕜)] {m : ℕ}
    {f : E → Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜}
    {f' : E →L[𝕜] Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜} {x : E}
    (hf : HasFDerivAt f f' x) (hAlt : ∀ v, (f' v).IsAlternating) :
    HasFDerivAt (fun y ↦ (f y).pfaffian)
      ((1 / 2 : 𝕜) •
        ((⟨Matrix.traceLinearMap (Fin (2 * m)) 𝕜 𝕜, continuous_id.matrix_trace⟩ :
            Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 →L[𝕜] 𝕜).comp
          ((ContinuousLinearMap.mul 𝕜 (Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜)
            (pfaffianAdjugate (f x))).comp f'))) x := by
  have hcomp := (hasFDerivAt_pfaffian (f x)).comp x hf
  refine hcomp.congr_fderiv ?_
  ext v
  change pfaffianDerivCLM (f x) (f' v) = (1 / 2 : 𝕜) * (pfaffianAdjugate (f x) * f' v).trace
  rw [pfaffianDerivCLM_apply, ← two_nsmul_pfaffianDeriv_eq_trace (f x) (hAlt v), nsmul_eq_mul,
    Nat.cast_ofNat]
  have h2 : (2 : 𝕜) ≠ 0 := NeZero.ne (2 : 𝕜)
  field_simp [h2]

/-- Pointwise evaluation of the chain-rule Jacobi formula for `y ↦ (f y).pfaffian`. -/
theorem fderiv_pfaffian_comp_apply_of_isAlternating {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NeZero (2 : 𝕜)] {m : ℕ}
    {f : E → Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜}
    {f' : E →L[𝕜] Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜} {x : E}
    (hf : HasFDerivAt f f' x) (hAlt : ∀ v, (f' v).IsAlternating) (v : E) :
    fderiv 𝕜 (fun y ↦ (f y).pfaffian) x v =
      (1 / 2 : 𝕜) * (pfaffianAdjugate (f x) * f' v).trace := by
  rw [(hasFDerivAt_pfaffian_of_isAlternating hf hAlt).fderiv]
  rfl

/-- **One-parameter Jacobi derivative formula for `Matrix.pfaffian`.** Along a differentiable curve
`γ : 𝕜 → Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜` with alternating velocity `γ'` at `t` and
`[NeZero (2 : 𝕜)]`, `s ↦ (γ s).pfaffian` has derivative
`(1 / 2) * trace (pfaffianAdjugate (γ t) * γ')` at `t`. -/
theorem hasDerivAt_pfaffian_of_isAlternating [NeZero (2 : 𝕜)] {m : ℕ}
    {γ : 𝕜 → Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜}
    {γ' : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜} {t : 𝕜}
    (hγ : HasDerivAt γ γ' t) (hAlt : γ'.IsAlternating) :
    HasDerivAt (fun s ↦ (γ s).pfaffian)
      ((1 / 2 : 𝕜) * (pfaffianAdjugate (γ t) * γ').trace) t := by
  have h := (hasFDerivAt_pfaffian_of_isAlternating hγ.hasFDerivAt
    (fun v ↦ by simpa using hAlt.smul v)).hasDerivAt
  have heval :
      ((1 / 2 : 𝕜) •
        ((⟨Matrix.traceLinearMap (Fin (2 * m)) 𝕜 𝕜, continuous_id.matrix_trace⟩ :
            Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜 →L[𝕜] 𝕜).comp
          ((ContinuousLinearMap.mul 𝕜 (Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜)
            (pfaffianAdjugate (γ t))).comp (ContinuousLinearMap.toSpanSingleton 𝕜 γ')))) 1 =
      (1 / 2 : 𝕜) * (pfaffianAdjugate (γ t) * γ').trace := by
    change (1 / 2 : 𝕜) * (pfaffianAdjugate (γ t) * ((1 : 𝕜) • γ')).trace = _
    rw [one_smul]
  exact heval ▸ h

end JacobiDifferential

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- **Positive `4 × 4` witness**: over every nontrivial commutative ring `R`, the standard `4 × 4`
block-diagonal symplectic matrix is alternating with nonzero Pfaffian `1` and satisfies
`pfaffianAdjugate A * A = A.pfaffian • 1`. -/
theorem exists_isAlternating_four_pfaffianAdjugate_mul_and_pfaffian_ne_zero :
    ∃ A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R,
      A.IsAlternating ∧ pfaffianAdjugate A * A = A.pfaffian • 1 ∧ A.pfaffian ≠ 0 := by
  refine ⟨symplecticBlockDiag 2 R, isAlternating_symplecticBlockDiag 2 R,
    pfaffianAdjugate_mul (isAlternating_symplecticBlockDiag 2 R), ?_⟩
  rw [← blockDiagSkew2_ones_eq_symplecticBlockDiag, pfaffian_blockDiagSkew2]
  simp

/-- **Sharpness witness for the alternating hypothesis**: over every nontrivial commutative ring
`R`, there exists a `2 × 2` non-alternating matrix `A` for which
`pfaffianAdjugate A * A ≠ A.pfaffian • 1`. -/
theorem exists_not_isAlternating_two_pfaffianAdjugate_mul_ne :
    ∃ A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R,
      ¬ A.IsAlternating ∧ pfaffianAdjugate A * A ≠ A.pfaffian • 1 := by
  let A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨A, ?_, ?_⟩
  · intro hA
    have h10 := hA.apply_symm 0 1
    have h10_val : A 1 0 = 0 := by simp [A]
    have h01_val : A 0 1 = 1 := by simp [A]
    rw [h10_val, h01_val] at h10
    exact zero_ne_one (neg_eq_zero.mp h10.symm).symm
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have hlhs : (pfaffianAdjugate A * A) 0 0 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, pfaffianAdjugate_apply_diag, zero_mul, zero_add]
      have h10 : A 1 0 = 0 := by simp [A]
      rw [h10, mul_zero]
    have hrhs : (A.pfaffian • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R)) 0 0 = 1 := by
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, pfaffian_fin_two]
      simp [A]
    rw [hlhs, hrhs] at h00
    exact zero_ne_one h00

end Witnesses

end Matrix
