module

public import PaperLib.LinearAlgebra.LeonardPair.SplitBasis
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Split-Basis Transition Matrix and Admissible Parameter Arrays

Split-basis polynomial transition matrices, universal $(\beta, \gamma)$-recurrence identities,
Terwilliger's five-condition admissibility predicate for parameter arrays over an arbitrary field
$K$, boundary identities, and $D_4$ and affine symmetries under standard Lean axioms:

1. **Upper-bidiagonal products and split-basis transition matrix**
   (`Matrix.splitUpperBidiag_mul_apply`, `Matrix.mul_splitUpperBidiag_apply`,
   `Module.End.splitTransCoeff`, `Module.End.splitTransMat`,
   `Module.End.etaPoly_eq_sum_splitTransCoeff_tauPoly`).
2. **Transformations and symmetric sums** (`Module.End.ParamArray.dual`,
   `Module.End.ParamArray.down`, `Module.End.ParamArray.ddown`, `Module.End.ParamArray.affine`,
   `Module.End.ParamArray.symSum`, `Module.End.symSum_mul_splitTransMat_eq`,
   `Module.End.splitTransMat_one_div_zero_eq_symSum`).
3. **Admissible parameter arrays, intertwining, and symmetries**
   (`Module.End.ParamArray.IsAdmissible`, `Module.End.ParamArray.isAdmissible_iff_ratio_indep`,
   `Module.End.ParamArray.IsAdmissible.splitUpperBidiag_mul_splitTransMat`,
   `Module.End.ParamArray.IsAdmissible.dual`, `Module.End.ParamArray.IsAdmissible.down`,
   `Module.End.ParamArray.IsAdmissible.ddown`, `Module.End.ParamArray.IsAdmissible.affine`).

## Main declarations

- `Matrix.splitUpperBidiag_mul_apply`, `Matrix.mul_splitUpperBidiag_apply`,
  `Module.End.splitTransCoeff`, `Module.End.splitTransMat`,
  `Module.End.etaPoly_eq_sum_splitTransCoeff_tauPoly`.
- `Module.End.ParamArray.dual`, `Module.End.ParamArray.down`, `Module.End.ParamArray.ddown`,
  `Module.End.ParamArray.affine`, `Module.End.ParamArray.symSum`,
  `Module.End.symSum_mul_splitTransMat_eq`, `Module.End.splitTransMat_one_div_zero_eq_symSum`.
- `Module.End.ParamArray.IsAdmissible`, `Module.End.ParamArray.isAdmissible_iff_ratio_indep`,
  `Module.End.ParamArray.IsAdmissible.eq_of_varphi_zero_eq`,
  `Module.End.ParamArray.IsAdmissible.splitUpperBidiag_mul_splitTransMat`,
  `Module.End.ParamArray.IsAdmissible.dual`, `Module.End.ParamArray.IsAdmissible.down`,
  `Module.End.ParamArray.IsAdmissible.ddown`, `Module.End.ParamArray.IsAdmissible.affine`.

## References

* Kazumasa Nomura, Paul Terwilliger, *Compatibility and companions for Leonard pairs*,
  arXiv:2112.13326 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Polynomial
open scoped Matrix

namespace Matrix

/-- Entry `(k, j)` of left multiplication by `Matrix.splitUpperBidiag θstar φ`. -/
theorem splitUpperBidiag_mul_apply {R : Type*} [Semiring R] {d : ℕ}
    (θstar : Fin (d + 1) → R) (φ : Fin d → R) (M : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (k j : Fin (d + 1)) :
    (Matrix.splitUpperBidiag θstar φ * M) k j = θstar k * M k j +
      if hk : (k : ℕ) < d then φ ⟨k, hk⟩ * M ⟨(k : ℕ) + 1, by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]; by_cases hk : (k : ℕ) < d
  · simp only [hk, ↓reduceDIte]
    rw [Fintype.sum_eq_add k ⟨(k : ℕ) + 1, by omega⟩ (Fin.ne_of_val_ne (by simp)) fun x hx ↦ by
      rw [Matrix.splitUpperBidiag_eq_zero_of_ne θstar φ hx.1.symm
        (fun h ↦ hx.2 (Fin.ext h.symm)), zero_mul], Matrix.splitUpperBidiag_diag,
      show Matrix.splitUpperBidiag θstar φ k ⟨(k : ℕ) + 1, by omega⟩ = φ ⟨k, hk⟩ from
        Matrix.splitUpperBidiag_superdiag θstar φ ⟨k, hk⟩]
  · simp only [hk, ↓reduceDIte, add_zero]; rw [sum_eq_single k (fun x _ hxk ↦ by
      have := k.isLt; have := x.isLt
      rw [Matrix.splitUpperBidiag_eq_zero_of_ne θstar φ hxk.symm (by omega), zero_mul]) (by simp),
      Matrix.splitUpperBidiag_diag]

/-- Entry `(k, j)` of right multiplication by `Matrix.splitUpperBidiag θstar ϕ`. -/
theorem mul_splitUpperBidiag_apply {R : Type*} [Semiring R] {d : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (θstar : Fin (d + 1) → R) (ϕ : Fin d → R)
    (k j : Fin (d + 1)) :
    (M * Matrix.splitUpperBidiag θstar ϕ) k j = M k j * θstar j + if hj : 1 ≤ (j : ℕ) then
      M k ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ * ϕ ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
      else 0 := by
  rw [Matrix.mul_apply]; by_cases hj : 1 ≤ (j : ℕ)
  · simp only [hj, ↓reduceDIte]
    have hj' : (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin d).succ = j :=
      Fin.ext (by simp; omega)
    rw [Fintype.sum_eq_add j ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
        (Fin.ne_of_val_ne (by simp; omega)) fun x hx ↦ by
          rw [Matrix.splitUpperBidiag_eq_zero_of_ne θstar ϕ hx.1
            (fun h ↦ hx.2 (Fin.ext (by simp; omega))), mul_zero], Matrix.splitUpperBidiag_diag,
      show Matrix.splitUpperBidiag θstar ϕ ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ j =
        ϕ ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ from
        hj' ▸ Matrix.splitUpperBidiag_superdiag θstar ϕ ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩]
  · simp only [hj, ↓reduceDIte, add_zero]; rw [sum_eq_single j (fun x _ hxj ↦ by
      rw [Matrix.splitUpperBidiag_eq_zero_of_ne θstar ϕ hxj (by omega), mul_zero]) (by simp),
      Matrix.splitUpperBidiag_diag]

end Matrix

namespace Module.End

private lemma fin_rev_mk {n i j : ℕ} (hi : i < n + 1) (h : i + j = n) :
    Fin.rev (⟨i, hi⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)

section SplitTransitionMatrix

/-- Entries $R_{k, j}$ of the upper-unitriangular transition matrix expanding
$\eta_j(X) = \sum_{k=0}^j R_{k, j} \tau_k(X)$ for `θ : Fin (d + 1) → R₀`. -/
def splitTransCoeff {R₀ : Type*} [CommRing R₀] {d : ℕ} (θ : Fin (d + 1) → R₀) : ℕ → ℕ → R₀
  | 0, 0 => 1 | _ + 1, 0 => 0
  | 0, j + 1 => if hj : j < d + 1 then (θ 0 - θ (Fin.rev ⟨j, hj⟩)) * splitTransCoeff θ 0 j else 0
  | k + 1, j + 1 => splitTransCoeff θ k j + if hk : k + 1 < d + 1 then if hj : j < d + 1 then
      (θ ⟨k + 1, hk⟩ - θ (Fin.rev ⟨j, hj⟩)) * splitTransCoeff θ (k + 1) j else 0 else 0

lemma splitTransCoeff_def {R₀ : Type*} [CommRing R₀] {d : ℕ} (θ : Fin (d + 1) → R₀) (k j : ℕ) :
    splitTransCoeff θ k j = match k, j with
      | 0, 0 => 1 | _ + 1, 0 => 0
      | 0, j + 1 =>
        if hj : j < d + 1 then (θ 0 - θ (Fin.rev ⟨j, hj⟩)) * splitTransCoeff θ 0 j else 0
      | k + 1, j + 1 => splitTransCoeff θ k j + if hk : k + 1 < d + 1 then if hj : j < d + 1 then
          (θ ⟨k + 1, hk⟩ - θ (Fin.rev ⟨j, hj⟩)) * splitTransCoeff θ (k + 1) j else 0 else 0 := by
  cases k <;> cases j <;> rfl

@[simp, grind =] lemma splitTransCoeff_zero_zero {R₀ : Type*} [CommRing R₀] {d : ℕ}
    (θ : Fin (d + 1) → R₀) : splitTransCoeff θ 0 0 = 1 := rfl

@[simp, grind =] lemma splitTransCoeff_succ_zero {R₀ : Type*} [CommRing R₀] {d : ℕ}
    (θ : Fin (d + 1) → R₀) (k : ℕ) : splitTransCoeff θ (k + 1) 0 = 0 := rfl

lemma splitTransCoeff_zero_succ {R₀ : Type*} [CommRing R₀] {d : ℕ} (θ : Fin (d + 1) → R₀)
    {j : ℕ} (hj : j < d + 1) :
    splitTransCoeff θ 0 (j + 1) = (θ 0 - θ (Fin.rev ⟨j, hj⟩)) * splitTransCoeff θ 0 j := by
  simp [splitTransCoeff, hj]

lemma splitTransCoeff_succ_succ {R₀ : Type*} [CommRing R₀] {d : ℕ} (θ : Fin (d + 1) → R₀)
    {k j : ℕ} (hk : k + 1 < d + 1) (hj : j < d + 1) : splitTransCoeff θ (k + 1) (j + 1) =
      splitTransCoeff θ k j + (θ ⟨k + 1, hk⟩ - θ (Fin.rev ⟨j, hj⟩)) *
        splitTransCoeff θ (k + 1) j := by simp [splitTransCoeff, hk, hj]

/-- Strict lower-triangular vanishing `splitTransCoeff θ k j = 0` for `j < k`. -/
theorem splitTransCoeff_eq_zero_of_lt {R₀ : Type*} [CommRing R₀] {d : ℕ}
    (θ : Fin (d + 1) → R₀) {k j : ℕ} (hjk : j < k) : splitTransCoeff θ k j = 0 := by
  induction j generalizing k with
  | zero => rcases k with _ | k <;> [omega; rfl]
  | succ j ih =>
    rcases k with _ | k; · omega
    simp only [splitTransCoeff]; rw [ih (by omega), zero_add]
    split_ifs <;> [rw [ih (by omega), mul_zero]; rfl; rfl]

/-- Unit diagonal `splitTransCoeff θ j j = 1` for all `j : ℕ`. -/
@[simp, grind =] theorem splitTransCoeff_self {R₀ : Type*} [CommRing R₀] {d : ℕ}
    (θ : Fin (d + 1) → R₀) (j : ℕ) : splitTransCoeff θ j j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [splitTransCoeff]; rw [ih, splitTransCoeff_eq_zero_of_lt θ (Nat.lt_succ_self j)]
    split_ifs <;> simp

private lemma map_splitTransCoeff {R₀ R₁ : Type*} [CommRing R₀] [CommRing R₁] {d : ℕ}
    (f : R₀ →+* R₁) (θ : Fin (d + 1) → R₀) (k j : ℕ) :
    f (splitTransCoeff θ k j) = splitTransCoeff (f ∘ θ) k j := by
  induction j generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ j ih =>
    rcases k with _ | k <;> simp only [splitTransCoeff]
    · split_ifs with hj <;> simp [ih 0]
    · split_ifs with hk hj <;> simp [ih k, ih (k + 1)]

/-- Upper-unitriangular `(d + 1) × (d + 1)` transition matrix `R k j = splitTransCoeff θ k j`. -/
def splitTransMat {R₀ : Type*} [CommRing R₀] {d : ℕ} (θ : Fin (d + 1) → R₀) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R₀ := Matrix.of fun k j ↦ splitTransCoeff θ k j

lemma splitTransMat_def {R₀ : Type*} [CommRing R₀] {d : ℕ} (θ : Fin (d + 1) → R₀) :
    splitTransMat θ = Matrix.of fun (k j : Fin (d + 1)) ↦ splitTransCoeff θ k j := rfl

@[simp, grind =] lemma splitTransMat_apply {R₀ : Type*} [CommRing R₀] {d : ℕ}
    (θ : Fin (d + 1) → R₀) (k j : Fin (d + 1)) :
    splitTransMat θ k j = splitTransCoeff θ k j := rfl

/-- Polynomial basis transition $\eta_j(X) = \sum_{k=0}^j R_{k, j} \tau_k(X)$ for `j ≤ d + 1`. -/
theorem etaPoly_eq_sum_splitTransCoeff_tauPoly {K : Type*} [Field K] {d : ℕ}
    (θ : Fin (d + 1) → K) {j : ℕ} (hj : j ≤ d + 1) :
    etaPoly θ j = ∑ k ∈ range (j + 1), C (splitTransCoeff θ k j) * tauPoly θ k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < d + 1 := hj
    rw [show j + 1 = (⟨j, hj_lt⟩ : Fin (d + 1)) + 1 from rfl, etaPoly_succ θ ⟨j, hj_lt⟩,
      ih hj_lt.le, sum_mul]
    have hterm : ∀ k ∈ range (j + 1),
        C (splitTransCoeff θ k j) * tauPoly θ k * (X - C (θ (Fin.rev ⟨j, hj_lt⟩))) =
          C (splitTransCoeff θ k j) * tauPoly θ (k + 1) + C ((if hk : k < d + 1 then
            θ ⟨k, hk⟩ - θ (Fin.rev ⟨j, hj_lt⟩) else 0) * splitTransCoeff θ k j) * tauPoly θ k :=
      fun k hk ↦ by
        have hk_lt : k < d + 1 := by have := mem_range.mp hk; omega
        have hsp : X - C (θ (Fin.rev ⟨j, hj_lt⟩)) =
            (X - C (θ ⟨k, hk_lt⟩)) + C (θ ⟨k, hk_lt⟩ - θ (Fin.rev ⟨j, hj_lt⟩)) := by
          simp [map_sub]
        simp only [hk_lt, ↓reduceDIte, map_mul]; linear_combination
          -C (splitTransCoeff θ k j) * tauPoly_succ θ ⟨k, hk_lt⟩ +
          C (splitTransCoeff θ k j) * tauPoly θ k * hsp
    rw [sum_congr rfl hterm, sum_add_distrib,
      show ∑ k ∈ range (j + 1), C (splitTransCoeff θ k j) * tauPoly θ (k + 1) =
        ∑ m ∈ range (j + 2), if m = 0 then 0 else C (splitTransCoeff θ (m - 1) j) * tauPoly θ m by
        symm; rw [sum_range_succ']; simp,
      show ∑ k ∈ range (j + 1), C ((if hk : k < d + 1 then θ ⟨k, hk⟩ - θ (Fin.rev ⟨j, hj_lt⟩)
          else 0) * splitTransCoeff θ k j) * tauPoly θ k = ∑ m ∈ range (j + 2),
        C ((if hm : m < d + 1 then θ ⟨m, hm⟩ - θ (Fin.rev ⟨j, hj_lt⟩) else 0) *
          splitTransCoeff θ m j) * tauPoly θ m by
        symm; rw [sum_range_succ, splitTransCoeff_eq_zero_of_lt θ (Nat.lt_succ_self j), mul_zero,
          map_zero, zero_mul, add_zero], ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    rcases m with _ | k; · simp [splitTransCoeff_zero_succ θ hj_lt]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [← add_mul, ← map_add]
    congr 2; split_ifs with hm <;> simp [splitTransCoeff, hm, hj_lt]

/-- Boundary evaluation $R_{0, m} = \eta_m(\theta_0)$ for all `m : Fin (d + 1)`. -/
theorem splitTransMat_zero_eq_eval_etaPoly {K : Type*} [Field K] {d : ℕ}
    (θ : Fin (d + 1) → K) (m : Fin (d + 1)) : splitTransMat θ 0 m = (etaPoly θ m).eval (θ 0) := by
  rw [splitTransMat_apply, Fin.val_zero, etaPoly_eq_sum_splitTransCoeff_tauPoly θ m.isLt.le,
    ← Polynomial.coe_evalRingHom, map_sum]; simp only [Polynomial.coe_evalRingHom]
  rw [sum_eq_single 0 (fun k _ hk0 ↦ by
    obtain ⟨q, hq⟩ := tauPoly_dvd_of_le θ (Nat.pos_of_ne_zero hk0)
    rw [hq, show tauPoly θ 1 = X - C (θ 0) by simpa using tauPoly_succ θ (0 : Fin (d + 1))]; simp)
    (by simp)]; simp

/-- When `θ` is injective, every top-row entry `splitTransMat θ 0 m` is nonzero. -/
theorem splitTransMat_zero_ne_zero {K : Type*} [Field K] {d : ℕ} {θ : Fin (d + 1) → K}
    (hθ : Function.Injective θ) (m : Fin (d + 1)) : splitTransMat θ 0 m ≠ 0 := by
  rw [splitTransMat_zero_eq_eval_etaPoly, etaPoly_def, tauPoly_def, eval_prod, prod_ne_zero_iff]
  intro j hj; simp only [mem_filter, mem_univ, true_and, Function.comp_apply, eval_sub, eval_X,
    eval_C, sub_ne_zero] at hj ⊢
  exact hθ.ne fun h0 ↦ by
    have hval := congrArg Fin.val h0; simp only [Fin.val_zero, Fin.val_rev] at hval
    have hm := m.isLt; omega

end SplitTransitionMatrix

section UniversalRecurrenceEngine
section QFieldIdentities
variable {F : Type*} [Field F]
private def qVal (q cP cM c0 : F) (r : ℕ) : F := cP * q ^ r + cM * (q⁻¹) ^ r + c0

private def qSym (q : F) (d m : ℕ) : F :=
  (1 - q ^ m) * (1 - q ^ (d + 1 - m)) / ((1 - q) * (1 - q ^ d))

private def polySymSumNum {R₀ : Type*} [CommRing R₀] {d : ℕ} (θ : Fin (d + 1) → R₀)
    (m : ℕ) : R₀ :=
  ∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < m), (θ l - θ (Fin.rev l))

private lemma map_polySymSumNum {R₀ R₁ : Type*} [CommRing R₀] [CommRing R₁] {d : ℕ}
    (f : R₀ →+* R₁) (θ : Fin (d + 1) → R₀) (m : ℕ) :
    f (polySymSumNum θ m) = polySymSumNum (f ∘ θ) m := by simp [polySymSumNum]

private lemma q_pow_sub {q : F} (hq : q ≠ 0) {a b : ℕ} (h : b ≤ a) :
    q ^ (a - b) = q ^ a / q ^ b :=
  eq_div_of_mul_eq (pow_ne_zero b hq) (by rw [← pow_add, Nat.sub_add_cancel h])

private lemma qVal_sub {q : F} (hq : q ≠ 0) (cP cM c0 : F) (a b : ℕ) :
  qVal q cP cM c0 a - qVal q cP cM c0 b = (q ^ a - q ^ b) * (cP - (q⁻¹) ^ (a + b) * cM) := by
  have := pow_ne_zero a hq; have := pow_ne_zero b hq; simp only [qVal, pow_add, inv_pow]
  field_simp; ring

private lemma qSym_ne_zero {q : F} (h1q : ∀ m, 1 ≤ m → 1 - q ^ m ≠ 0)
    {d m : ℕ} (hd : 1 ≤ d) (hm1 : 1 ≤ m) (hm2 : m ≤ d) : qSym q d m ≠ 0 :=
  div_ne_zero (mul_ne_zero (h1q m hm1) (h1q _ (by omega)))
    (mul_ne_zero (by simpa using h1q 1 (le_refl 1)) (h1q d hd))

private lemma polySymSumNum_qVal {q : F} (hq : q ≠ 0) (h1q : ∀ m, 1 ≤ m → 1 - q ^ m ≠ 0)
    (cP cM c0 : F) {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d + 1) :
    polySymSumNum (fun i : Fin (d + 1) ↦ qVal q cP cM c0 i) m =
      qSym q d m * (qVal q cP cM c0 0 - qVal q cP cM c0 d) := by
  have hsum : (1 - q) * (∑ l ∈ range m, (q ^ l - q ^ (d - l))) =
      (1 - q ^ m) * (1 - q ^ (d + 1 - m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih (by omega), show d + 1 - m = d - m + 1 by omega,
        show d + 1 - (m + 1) = d - m by omega, pow_succ, pow_succ]; ring
  have hfilter : polySymSumNum (fun i : Fin (d + 1) ↦ qVal q cP cM c0 i) m =
      (∑ l ∈ range m, (q ^ l - q ^ (d - l))) * (cP - (q⁻¹) ^ d * cM) := by
    rw [polySymSumNum, sum_mul]; refine sum_bij (fun (l : Fin (d + 1)) _ ↦ (l : ℕ))
      (fun l hl ↦ mem_range.mpr (mem_filter.mp hl).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := mem_range.mp hk; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩) fun l _ ↦ by
      rw [qVal_sub hq]; have := l.isLt; rw [show (l : ℕ) + (Fin.rev l : ℕ) = d by
        simp [Fin.val_rev]; omega, Fin.val_rev, show d + 1 - ((l : ℕ) + 1) = d - (l : ℕ) by omega]
  have hd0 := h1q d hd
  have hq1 : 1 - q ≠ 0 := by simpa using h1q 1 (le_refl 1)
  rw [hfilter, qVal_sub hq, zero_add, pow_zero, qSym]; apply mul_left_cancel₀ hq1
  rw [← mul_assoc, hsum]; field_simp

private lemma prod_qSym_shift (q : F) (d k j : ℕ) :
    (∏ m ∈ range (k + 1), qSym q d (j + 1 - m)) =
      (∏ m ∈ range k, qSym q d (j - m)) * qSym q d (j + 1) := by
  rw [prod_range_succ', Nat.sub_zero]; exact congrArg (· * qSym q d (j + 1))
    (prod_congr rfl fun m _ ↦ by rw [Nat.succ_sub_succ_eq_sub])

private lemma splitTransCoeff_qVal {q : F} (hq : q ≠ 0) (h1q : ∀ m, 1 ≤ m → 1 - q ^ m ≠ 0)
    (cP cM c0 : F) {d : ℕ} (hd : 1 ≤ d) (k j : ℕ) (hk : k ≤ j) (hj : j ≤ d) :
    splitTransCoeff (fun i : Fin (d + 1) ↦ qVal q cP cM c0 i) k j =
      (∏ m ∈ range k, (qSym q d (j - m) / qSym q d (m + 1))) *
        splitTransCoeff (fun i : Fin (d + 1) ↦ qVal q cP cM c0 i) 0 (j - k) := by
  let θq : Fin (d + 1) → F := fun i ↦ qVal q cP cM c0 i
  induction j generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ j ih =>
    rcases k with _ | k; · simp
    rcases eq_or_lt_of_le hk with heq | hlt
    · obtain rfl : k = j := by omega
      rw [splitTransCoeff_self, Nat.sub_self, splitTransCoeff_zero_zero, mul_one,
        prod_div_distrib, show (∏ m ∈ range (k + 1), qSym q d (k + 1 - m)) =
            ∏ m ∈ range (k + 1), qSym q d (m + 1) by
          rw [← prod_range_reflect (fun m ↦ qSym q d (m + 1)) (k + 1)]
          exact prod_congr rfl fun m hm ↦ by have := mem_range.mp hm; congr 1; omega,
        div_self (prod_ne_zero_iff.mpr fun m hm ↦
          qSym_ne_zero h1q hd (by omega) (by have := mem_range.mp hm; omega))]
    · have hk_lt : k + 1 < d + 1 := by omega
      have hj_lt : j < d + 1 := by omega
      have hjk_lt : j - (k + 1) < d + 1 := by omega
      rw [splitTransCoeff_succ_succ θq hk_lt hj_lt, ih k (by omega) (by omega),
        ih (k + 1) (by omega) (by omega), show j + 1 - (k + 1) = j - k by omega,
        show j - k = (j - (k + 1)) + 1 by omega, splitTransCoeff_zero_succ θq hjk_lt,
        prod_range_succ, show (∏ m ∈ range (k + 1), (qSym q d (j + 1 - m) / qSym q d (m + 1))) =
          (∏ m ∈ range k, (qSym q d (j - m) / qSym q d (m + 1))) *
            (qSym q d (j + 1) / qSym q d (k + 1)) by
          rw [prod_div_distrib, prod_qSym_shift, prod_range_succ, ← div_mul_div_comm,
            ← prod_div_distrib]]
      suffices hS_step : (θq 0 - θq (Fin.rev ⟨j - (k + 1), hjk_lt⟩)) +
            (θq ⟨k + 1, hk_lt⟩ - θq (Fin.rev ⟨j, hj_lt⟩)) *
              (qSym q d (j - k) / qSym q d (k + 1)) =
          (qSym q d (j + 1) / qSym q d (k + 1)) * (θq 0 - θq (Fin.rev ⟨j - (k + 1), hjk_lt⟩)) by
        linear_combination (∏ m ∈ range k, (qSym q d (j - m) / qSym q d (m + 1))) *
          splitTransCoeff θq 0 (j - (k + 1)) * hS_step
      have := h1q d hd; have := h1q (k + 1) (by omega); have := h1q (d - k) (by omega)
      have := pow_ne_zero k hq; have := pow_ne_zero j hq; have := pow_ne_zero d hq
      have hq1 : 1 - q ≠ 0 := by simpa using h1q 1 (le_refl 1)
      simp only [θq, Fin.val_zero, show (Fin.rev ⟨j, hj_lt⟩ : ℕ) = d - j by simp,
        show (Fin.rev ⟨j - (k + 1), hjk_lt⟩ : ℕ) = d + 1 + k - j by simp; omega,
        qVal_sub hq, qSym, show d + 1 - (j - k) = d + 1 + k - j by omega,
        show d + 1 - (k + 1) = d - k by omega, show d + 1 - (j + 1) = d - j by omega,
        show k + 1 + (d - j) = d + 1 + k - j by omega, zero_add, pow_zero]
      field_simp; rw [q_pow_sub hq (by omega : j ≤ d + 1 + k), q_pow_sub hq (by omega : k ≤ j),
        q_pow_sub hq (by omega : k ≤ d), q_pow_sub hq (by omega : j ≤ d), pow_add q (d + 1) k,
        pow_succ q d, pow_succ q k, pow_succ q j]; field_simp; ring
end QFieldIdentities

private abbrev UnivBase := MvPolynomial (Fin 6) ℤ

private abbrev UnivRing := Polynomial UnivBase

private abbrev UnivFrac := FractionRing UnivRing

private noncomputable def univQ : UnivFrac := algebraMap UnivRing UnivFrac X

private lemma univQ_ne_zero : univQ ≠ 0 := fun h ↦
  X_ne_zero (IsFractionRing.injective UnivRing UnivFrac (by rwa [map_zero]))

private lemma univ_one_sub_q_pow_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    (1 : UnivFrac) - univQ ^ m ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : UnivRing ↦ p.coeff m) (IsFractionRing.injective UnivRing UnivFrac
    (show algebraMap UnivRing UnivFrac (1 - X ^ m) = algebraMap UnivRing UnivFrac 0
      by simpa [univQ] using h))
  simp [coeff_one, show m ≠ 0 by omega] at hc

private lemma univ_q_sub_inv_ne_zero : univQ - univQ⁻¹ ≠ 0 := fun h ↦
  univ_one_sub_q_pow_ne_zero 2 (by omega)
    (by linear_combination -(congrArg (univQ * ·) h) - mul_inv_cancel₀ univQ_ne_zero)

private lemma univ_two_sub_q_sub_inv_ne_zero : (2 : UnivFrac) - univQ - univQ⁻¹ ≠ 0 := fun h ↦
  univ_one_sub_q_pow_ne_zero 1 (le_refl 1) (by
    have hsq : (univQ - 1) ^ 2 = 0 := by
      linear_combination -(congrArg (univQ * ·) h) - mul_inv_cancel₀ univQ_ne_zero
    linear_combination -eq_zero_of_pow_eq_zero hsq)

private noncomputable def univEmbed : UnivRing →+* UnivFrac :=
  eval₂RingHom ((algebraMap UnivRing UnivFrac).comp C) (univQ + univQ⁻¹)

private lemma injective_univEmbed : Function.Injective univEmbed := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp; by_contra hp_ne; let m := p.natDegree
  let Q : UnivRing := ∑ r ∈ range (m + 1), C (p.coeff r) * (X ^ 2 + 1) ^ r * X ^ (m - r)
  have hQ_zero : Q = 0 := IsFractionRing.injective UnivRing UnivFrac (by
    simp only [Q, map_sum, map_mul, map_pow, map_add, map_one, map_zero]
    have hterm : ∀ r ∈ range (m + 1),
        algebraMap UnivRing UnivFrac (C (p.coeff r)) * (univQ ^ 2 + 1) ^ r * univQ ^ (m - r) =
          univEmbed (C (p.coeff r)) * (univQ + univQ⁻¹) ^ r * univQ ^ m := fun r hr ↦ by
      have hpow : univQ ^ r * univQ ^ (m - r) = univQ ^ m := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hr))]
      rw [show univEmbed (C (p.coeff r)) = algebraMap UnivRing UnivFrac (C (p.coeff r))
          by simp [univEmbed], show univQ ^ 2 + 1 = univQ * (univQ + univQ⁻¹) by
          rw [mul_add, mul_inv_cancel₀ univQ_ne_zero]; ring, mul_pow]
      linear_combination
        algebraMap UnivRing UnivFrac (C (p.coeff r)) * (univQ + univQ⁻¹) ^ r * hpow
    change ∑ r ∈ range (m + 1), algebraMap UnivRing UnivFrac (C (p.coeff r)) *
      (univQ ^ 2 + 1) ^ r * univQ ^ (m - r) = 0
    rw [sum_congr rfl hterm, ← sum_mul, show ∑ r ∈ range (m + 1),
        univEmbed (C (p.coeff r)) * (univQ + univQ⁻¹) ^ r = univEmbed p by
      simpa [univEmbed] using (eval₂_eq_sum_range (f := (algebraMap UnivRing UnivFrac).comp C)
        (x := univQ + univQ⁻¹) (p := p)).symm, hp, zero_mul])
  have hc : (∑ r ∈ range (m + 1), (C (p.coeff r) * (X ^ 2 + 1) ^ r * X ^ (m - r)).coeff (2 * m))
      = 0 := by simpa [Q, map_sum] using congrArg (lcoeff UnivBase (2 * m)) hQ_zero
  rw [sum_eq_single m] at hc
  · simp only [Nat.sub_self, pow_zero, mul_one, coeff_C_mul] at hc
    have hdeg2 : ((X : UnivRing) ^ 2 + 1).natDegree = 2 := by compute_degree!
    have hmon : ((X : UnivRing) ^ 2 + 1).Monic := by
      rw [Monic, leadingCoeff, hdeg2]; simp [coeff_one]
    have hlc : (((X : UnivRing) ^ 2 + 1) ^ m).coeff (((X : UnivRing) ^ 2 + 1) ^ m).natDegree =
        1 := (hmon.pow m).leadingCoeff
    rw [show 2 * m = (((X : UnivRing) ^ 2 + 1) ^ m).natDegree by
      rw [hmon.natDegree_pow, hdeg2, mul_comm], hlc, mul_one] at hc
    exact leadingCoeff_ne_zero.mpr hp_ne hc
  · intro r hr _; have := mem_range.mp hr
    rw [mul_assoc, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
      (le_trans natDegree_mul_le (Nat.add_le_add (le_trans natDegree_pow_le (Nat.mul_le_mul_left r
        (by compute_degree! : ((X : UnivRing) ^ 2 + 1).natDegree ≤ 2))) (natDegree_X_pow_le _)))
      (by omega)), mul_zero]
  · simp

private noncomputable def univSeq (x₀ x₁ g : UnivRing) : ℕ → UnivRing
  | 0 => x₀ | 1 => x₁ | r + 2 => g + X * univSeq x₀ x₁ g (r + 1) - univSeq x₀ x₁ g r

private lemma map_univSeq_eq {K : Type*} [Field K] {d : ℕ} {β γ : K} {θ : Fin (d + 1) → K}
    (hd : 1 ≤ d) (hrec : IsBetaGammaRecurrent β γ θ) (ev : UnivRing →+* K) (hX : ev X = β)
    {x₀ x₁ g : UnivRing} (hx₀ : ev x₀ = θ 0) (hx₁ : ev x₁ = θ ⟨1, by omega⟩) (hg : ev g = γ) :
    ∀ (r : ℕ) (hr : r ≤ d), ev (univSeq x₀ x₁ g r) = θ ⟨r, by omega⟩ := by
  intro r; induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr; match r with
    | 0 => exact hx₀ | 1 => exact hx₁
    | r + 2 =>
      simp only [univSeq, map_sub, map_add, map_mul, hX, hg]
      rw [ih (r + 1) (by omega) (by omega), ih r (by omega) (by omega)]
      linear_combination -(hrec r (by omega))

private noncomputable def univC0 (g : UnivRing) : UnivFrac := univEmbed g / (2 - univQ - univQ⁻¹)

private noncomputable def univCPlus (x₀ x₁ g : UnivRing) : UnivFrac :=
  ((univEmbed x₁ - univC0 g) - univQ⁻¹ * (univEmbed x₀ - univC0 g)) / (univQ - univQ⁻¹)

private noncomputable def univCMinus (x₀ x₁ g : UnivRing) : UnivFrac :=
  (univQ * (univEmbed x₀ - univC0 g) - (univEmbed x₁ - univC0 g)) / (univQ - univQ⁻¹)

private lemma univEmbed_univSeq (x₀ x₁ g : UnivRing) (r : ℕ) :
    univEmbed (univSeq x₀ x₁ g r) =
      qVal univQ (univCPlus x₀ x₁ g) (univCMinus x₀ x₁ g) (univC0 g) r := by
  have hsub := univ_q_sub_inv_ne_zero
  have hg : univEmbed g = univC0 g * (2 - univQ - univQ⁻¹) := by
    simp [univC0, div_mul_cancel₀ _ univ_two_sub_q_sub_inv_ne_zero]
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 =>
      symm; simp only [univSeq, qVal, pow_zero, mul_one, univCPlus, univCMinus]
      apply mul_right_cancel₀ hsub
      rw [add_mul, add_mul, div_mul_cancel₀ _ hsub, div_mul_cancel₀ _ hsub]; ring
    | 1 =>
      symm; simp only [univSeq, qVal, pow_one, univCPlus, univCMinus]
      apply mul_right_cancel₀ hsub; rw [add_mul, add_mul, mul_right_comm _ univQ,
        div_mul_cancel₀ _ hsub, mul_right_comm _ univQ⁻¹, div_mul_cancel₀ _ hsub]; ring
    | r + 2 =>
      simp only [univSeq, map_sub, map_add, map_mul, show univEmbed X = univQ + univQ⁻¹
        by simp [univEmbed], ih (r + 1) (by omega), ih r (by omega), qVal, hg, pow_succ]
      linear_combination (univCPlus x₀ x₁ g * univQ ^ r + univCMinus x₀ x₁ g * (univQ⁻¹) ^ r) *
        mul_inv_cancel₀ univQ_ne_zero

private noncomputable abbrev uVar (i : Fin 6) : UnivRing := C (MvPolynomial.X i)

private noncomputable def univTheta : ℕ → UnivRing := univSeq (uVar 0) (uVar 1) (uVar 2)

private noncomputable def univThetaStar : ℕ → UnivRing := univSeq (uVar 3) (uVar 4) (uVar 5)

private noncomputable abbrev uTh (d : ℕ) : Fin (d + 1) → UnivRing := fun i ↦ univTheta i

private noncomputable abbrev qThVal : ℕ → UnivFrac :=
  qVal univQ (univCPlus (uVar 0) (uVar 1) (uVar 2))
    (univCMinus (uVar 0) (uVar 1) (uVar 2)) (univC0 (uVar 2))

private noncomputable abbrev qThsVal : ℕ → UnivFrac :=
  qVal univQ (univCPlus (uVar 3) (uVar 4) (uVar 5))
    (univCMinus (uVar 3) (uVar 4) (uVar 5)) (univC0 (uVar 5))

private lemma univEmbed_univTheta (r : ℕ) : univEmbed (univTheta r) = qThVal r :=
  univEmbed_univSeq _ _ _ r

private lemma univEmbed_univThetaStar (r : ℕ) : univEmbed (univThetaStar r) = qThsVal r :=
  univEmbed_univSeq _ _ _ r

private lemma univEmbed_comp_uTh (d : ℕ) :
    univEmbed ∘ uTh d = fun i : Fin (d + 1) ↦ qThVal i := funext fun i ↦ univEmbed_univTheta i

private lemma univ_symSumNum_mul_splitTransCoeff {d k j : ℕ} (hd : 1 ≤ d)
    (hk1 : 1 ≤ k) (hkj : k ≤ j) (hj2 : j ≤ d) :
    polySymSumNum (uTh d) k * splitTransCoeff (uTh d) k j =
      polySymSumNum (uTh d) j * splitTransCoeff (uTh d) (k - 1) (j - 1) := by
  apply injective_univEmbed; simp only [map_mul, map_splitTransCoeff, map_polySymSumNum]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [univEmbed_comp_uTh, Nat.add_sub_cancel, Nat.add_sub_cancel,
    splitTransCoeff_qVal univQ_ne_zero univ_one_sub_q_pow_ne_zero _ _ _ hd (k' + 1) (j' + 1) hkj
      hj2, splitTransCoeff_qVal univQ_ne_zero univ_one_sub_q_pow_ne_zero _ _ _ hd k' j' (by omega)
      (by omega), polySymSumNum_qVal univQ_ne_zero univ_one_sub_q_pow_ne_zero _ _ _ hd (by omega),
    polySymSumNum_qVal univQ_ne_zero univ_one_sub_q_pow_ne_zero _ _ _ hd (by omega),
    show j' + 1 - (k' + 1) = j' - k' by omega]
  have hP : qSym univQ d (k' + 1) *
        (∏ m ∈ range (k' + 1), (qSym univQ d (j' + 1 - m) / qSym univQ d (m + 1))) =
      qSym univQ d (j' + 1) *
        (∏ m ∈ range k', (qSym univQ d (j' - m) / qSym univQ d (m + 1))) := by
    have := qSym_ne_zero univ_one_sub_q_pow_ne_zero hd (m := k' + 1) (by omega) (by omega)
    rw [prod_div_distrib, prod_qSym_shift, prod_range_succ, ← div_mul_div_comm,
      ← prod_div_distrib]; field_simp
  linear_combination (qThVal 0 - qThVal d) *
    splitTransCoeff (fun i : Fin (d + 1) ↦ qThVal i) 0 (j' - k') * hP

private lemma univ_sym_diff_cross {d l : ℕ} (hl : l ≤ d) :
    (univTheta l - univTheta (d - l)) * (univThetaStar 0 - univThetaStar d) =
      (univThetaStar l - univThetaStar (d - l)) * (univTheta 0 - univTheta d) := by
  apply injective_univEmbed; simp only [map_mul, map_sub, univEmbed_univTheta,
    univEmbed_univThetaStar, qThVal, qThsVal, qVal_sub univQ_ne_zero,
    show l + (d - l) = 0 + d by omega]; ring

private lemma univ_bidiag_intertwine {d k j : ℕ} (hd : 1 ≤ d) (hkj : k < j) (hj : j ≤ d) :
    (univThetaStar (k + 1) - univThetaStar 0) * (univTheta k - univTheta d) *
        splitTransCoeff (uTh d) (k + 1) j -
      ((univThetaStar 1 - univThetaStar 0) * polySymSumNum (uTh d) j +
          (univThetaStar j - univThetaStar 0) * (univTheta (d + 1 - j) - univTheta 0)) *
        splitTransCoeff (uTh d) k (j - 1) =
      (univThetaStar j - univThetaStar k) * splitTransCoeff (uTh d) k j := by
  apply injective_univEmbed
  simp only [map_sub, map_add, map_mul, map_splitTransCoeff, map_polySymSumNum,
    univEmbed_comp_uTh, univEmbed_univTheta, univEmbed_univThetaStar]
  have hq := univQ_ne_zero; have h1q := univ_one_sub_q_pow_ne_zero
  let θq : Fin (d + 1) → UnivFrac := fun i ↦ qThVal i
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  let Rprev : UnivFrac := splitTransCoeff θq k j'
  have hRprev : Rprev = (∏ m ∈ range k, (qSym univQ d (j' - m) / qSym univQ d (m + 1))) *
      splitTransCoeff θq 0 (j' - k) := splitTransCoeff_qVal hq h1q _ _ _ hd k j' (by omega)
        (by omega)
  have hR_k1_j : splitTransCoeff θq (k + 1) (j' + 1) =
      (qSym univQ d (j' + 1) / qSym univQ d (k + 1)) * Rprev := by
    rw [splitTransCoeff_qVal hq h1q _ _ _ hd (k + 1) (j' + 1) hkj hj, hRprev,
      show j' + 1 - (k + 1) = j' - k by omega, prod_div_distrib, prod_qSym_shift, prod_range_succ,
      ← div_mul_div_comm, ← prod_div_distrib]; ring
  have hR_k_j : splitTransCoeff θq k (j' + 1) =
      (qSym univQ d (j' + 1) / qSym univQ d (j' + 1 - k)) *
        (qThVal 0 - qThVal (d + 1 + k - (j' + 1))) * Rprev := by
    rw [splitTransCoeff_qVal hq h1q _ _ _ hd k (j' + 1) (by omega) hj, hRprev]
    have hlt : j' - k < d + 1 := by omega
    have h0_step : splitTransCoeff θq 0 (j' + 1 - k) =
        (qThVal 0 - qThVal (d + 1 + k - (j' + 1))) * splitTransCoeff θq 0 (j' - k) := by
      rw [show j' + 1 - k = (j' - k) + 1 by omega, splitTransCoeff_zero_succ θq hlt]
      simp only [θq, Fin.val_zero, fin_rev_mk hlt (show j' - k + (d + 1 + k - (j' + 1)) = d by
        omega)]
    have hSjk := qSym_ne_zero h1q hd (m := j' + 1 - k) (by omega) (by omega)
    have hnum : (∏ m ∈ range k, qSym univQ d (j' + 1 - m)) = (qSym univQ d (j' + 1) /
        qSym univQ d (j' + 1 - k)) * ∏ m ∈ range k, qSym univQ d (j' - m) := by
      apply mul_right_cancel₀ hSjk
      rw [← prod_range_succ, prod_qSym_shift, mul_right_comm, div_mul_cancel₀ _ hSjk]; ring
    rw [h0_step, prod_div_distrib, prod_div_distrib, hnum]; ring
  change (qThsVal (k + 1) - qThsVal 0) * _ * splitTransCoeff θq (k + 1) (j' + 1) -
      ((qThsVal 1 - qThsVal 0) * polySymSumNum θq (j' + 1) + (qThsVal (j' + 1) - qThsVal 0) * _) *
        Rprev = (qThsVal (j' + 1) - qThsVal k) * splitTransCoeff θq k (j' + 1)
  rw [polySymSumNum_qVal hq h1q _ _ _ hd (by omega), hR_k1_j, hR_k_j]
  suffices hscalar : (qThsVal (k + 1) - qThsVal 0) * (qThVal k - qThVal d) *
        (1 / qSym univQ d (k + 1)) - ((qThsVal 1 - qThsVal 0) * (qThVal 0 - qThVal d) +
          (qThsVal (j' + 1) - qThsVal 0) * (qThVal (d + 1 - (j' + 1)) - qThVal 0) *
          (1 / qSym univQ d (j' + 1))) = (qThsVal (j' + 1) - qThsVal k) *
        (qThVal 0 - qThVal (d + 1 + k - (j' + 1))) * (1 / qSym univQ d (j' + 1 - k)) by
    linear_combination (qSym univQ d (j' + 1) * Rprev) * hscalar +
      ((qThsVal (j' + 1) - qThsVal 0) * (qThVal (d + 1 - (j' + 1)) - qThVal 0) * Rprev) *
        div_mul_cancel₀ (1 : UnivFrac) (qSym_ne_zero h1q hd (by omega) hj)
  have := h1q d hd; have := h1q (k + 1) (by omega); have := h1q (d - k) (by omega)
  have := h1q (j' + 1) (by omega); have := h1q (d - j') (by omega)
  have := h1q (j' + 1 - k) (by omega); have := h1q (d + k - j') (by omega)
  have := pow_ne_zero k hq; have := pow_ne_zero (j' + 1) hq; have := pow_ne_zero d hq
  have hq1 : 1 - univQ ≠ 0 := by simpa using h1q 1 (le_refl 1)
  simp only [qThVal, qThsVal, qVal_sub hq, qSym, show d + 1 - (k + 1) = d - k by omega,
    show d + 1 - (j' + 1) = d - j' by omega, show d + 1 + k - (j' + 1) = d + k - j' by omega,
    show d + 1 - (j' + 1 - k) = d + k - j' by omega, add_zero, zero_add, pow_zero, pow_one,
    inv_pow]
  field_simp; rw [q_pow_sub hq (by omega : k ≤ d), q_pow_sub hq (by omega : j' ≤ d),
    q_pow_sub hq (by omega : k ≤ j' + 1), q_pow_sub hq (by omega : j' ≤ d + k),
    pow_add univQ d k, pow_add univQ k d, pow_add univQ (j' + 1) k, pow_succ univQ j',
    pow_succ univQ k]
  have := pow_ne_zero j' hq; field_simp; ring

private lemma univ_dual_varphi_diff {d k : ℕ} (hd : 1 ≤ d) (hk : k < d) :
    ((univThetaStar 1 - univThetaStar 0) * (univTheta 0 - univTheta d) +
        (univThetaStar d - univThetaStar 0) * (univTheta 1 - univTheta 0)) *
      polySymSumNum (uTh d) (k + 1) +
      ((univTheta (k + 1) - univTheta 0) * (univThetaStar k - univThetaStar d) -
        (univThetaStar (k + 1) - univThetaStar 0) * (univTheta k - univTheta d)) *
      (univTheta 0 - univTheta d) = 0 := by
  apply injective_univEmbed; simp only [map_add, map_sub, map_mul, map_zero, map_polySymSumNum,
    univEmbed_comp_uTh, univEmbed_univTheta, univEmbed_univThetaStar]
  have hq := univQ_ne_zero; have h1q := univ_one_sub_q_pow_ne_zero
  rw [polySymSumNum_qVal hq h1q _ _ _ hd (by omega)]
  have := h1q d hd; have := pow_ne_zero k hq; have := pow_ne_zero d hq
  have hq1 : 1 - univQ ≠ 0 := by simpa using h1q 1 (le_refl 1)
  simp only [qThVal, qThsVal, qVal_sub hq, qSym, show d + 1 - (k + 1) = d - k by omega, add_zero,
    zero_add, pow_zero, pow_one, inv_pow]
  field_simp; rw [q_pow_sub hq (by omega : k ≤ d), pow_add univQ k d, pow_succ univQ k]
  field_simp; ring

private noncomputable def evalUniv {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    (β γ γstar : K) (θ θstar : Fin (d + 1) → K) : UnivRing →+* K :=
  eval₂RingHom (MvPolynomial.eval₂Hom (Int.castRingHom K)
    ![θ 0, θ ⟨1, by omega⟩, γ, θstar 0, θstar ⟨1, by omega⟩, γstar]) β

private lemma evalUniv_univTheta {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {β γ : K} (γstar : K) {θ : Fin (d + 1) → K} (θstar : Fin (d + 1) → K)
    (hrec : IsBetaGammaRecurrent β γ θ) {r : ℕ} (hr : r ≤ d) :
    evalUniv hd β γ γstar θ θstar (univTheta r) = θ ⟨r, by omega⟩ :=
  map_univSeq_eq hd hrec _ (by simp [evalUniv]) (by simp [evalUniv])
    (by simp [evalUniv]) (by simp [evalUniv]) r hr

private lemma evalUniv_univThetaStar {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {β γstar : K} (γ : K) (θ : Fin (d + 1) → K) {θstar : Fin (d + 1) → K}
    (hrec : IsBetaGammaRecurrent β γstar θstar) {r : ℕ} (hr : r ≤ d) :
    evalUniv hd β γ γstar θ θstar (univThetaStar r) = θstar ⟨r, by omega⟩ :=
  map_univSeq_eq hd hrec _ (by simp [evalUniv]) (by simp [evalUniv])
    (by simp [evalUniv]) (by simp [evalUniv]) r hr

private lemma evalUniv_comp_uTh {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {β γ : K} (γstar : K) {θ : Fin (d + 1) → K} (θstar : Fin (d + 1) → K)
    (hrec : IsBetaGammaRecurrent β γ θ) :
    evalUniv hd β γ γstar θ θstar ∘ uTh d = θ :=
  funext fun i ↦ evalUniv_univTheta hd γstar θstar hrec (Nat.lt_succ_iff.mp i.isLt)
end UniversalRecurrenceEngine

namespace ParamArray

/-- Dual array $\mathcal{P}^* = (\theta^*; \theta; \varphi; \phi \circ \mathrm{rev})$. -/
def dual {K : Type*} {d : ℕ} (P : ParamArray K d) : ParamArray K d :=
  ⟨P.thetaStar, P.theta, P.varphi, P.phi ∘ Fin.rev⟩

lemma dual_def {K : Type*} {d : ℕ} (P : ParamArray K d) :
    P.dual = ⟨P.thetaStar, P.theta, P.varphi, P.phi ∘ Fin.rev⟩ := rfl

/-- First inverted parameter array
$\mathcal{P}^\downarrow = (\theta; \theta^* \circ \mathrm{rev}; \phi \circ \mathrm{rev};
\varphi \circ \mathrm{rev})$. -/
def down {K : Type*} {d : ℕ} (P : ParamArray K d) : ParamArray K d :=
  ⟨P.theta, P.thetaStar ∘ Fin.rev, P.phi ∘ Fin.rev, P.varphi ∘ Fin.rev⟩

lemma down_def {K : Type*} {d : ℕ} (P : ParamArray K d) :
    P.down = ⟨P.theta, P.thetaStar ∘ Fin.rev, P.phi ∘ Fin.rev, P.varphi ∘ Fin.rev⟩ := rfl

/-- Second inverted parameter array
$\mathcal{P}^\Downarrow = (\theta \circ \mathrm{rev}; \theta^*; \phi; \varphi)$. -/
def ddown {K : Type*} {d : ℕ} (P : ParamArray K d) : ParamArray K d :=
  ⟨P.theta ∘ Fin.rev, P.thetaStar, P.phi, P.varphi⟩

lemma ddown_def {K : Type*} {d : ℕ} (P : ParamArray K d) :
    P.ddown = ⟨P.theta ∘ Fin.rev, P.thetaStar, P.phi, P.varphi⟩ := rfl

/-- Nondegenerate affine rescaling of a parameter array `P`. -/
def affine {K : Type*} [Ring K] {d : ℕ} (P : ParamArray K d) (ξ ζ ξstar ζstar : K) :
    ParamArray K d := ⟨fun i ↦ ξ * P.theta i + ζ, fun i ↦ ξstar * P.thetaStar i + ζstar,
  fun i ↦ ξ * ξstar * P.varphi i, fun i ↦ ξ * ξstar * P.phi i⟩

lemma affine_def {K : Type*} [Ring K] {d : ℕ} (P : ParamArray K d) (ξ ζ ξstar ζstar : K) :
    P.affine ξ ζ ξstar ζstar = ⟨fun i ↦ ξ * P.theta i + ζ, fun i ↦ ξstar * P.thetaStar i + ζstar,
      fun i ↦ ξ * ξstar * P.varphi i, fun i ↦ ξ * ξstar * P.phi i⟩ := rfl

end ParamArray

section AdmissibleParamArrays
variable {K : Type*} [Field K] {d : ℕ}
namespace ParamArray

/-- Normalized symmetric prefix sum
$S_i = \sum_{\ell < i} (\theta_\ell - \theta_{d-\ell}) / (\theta_0 - \theta_d)$ of `P`. -/
noncomputable def symSum (P : ParamArray K d) (i : ℕ) : K :=
  ∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < i),
    (P.theta l - P.theta (Fin.rev l)) / (P.theta 0 - P.theta (Fin.last d))

lemma symSum_def (P : ParamArray K d) (i : ℕ) :
    P.symSum i = ∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < i),
      (P.theta l - P.theta (Fin.rev l)) / (P.theta 0 - P.theta (Fin.last d)) := rfl

private lemma symSum_eq_polySymSumNum_div (P : ParamArray K d) (i : ℕ) :
    P.symSum i = polySymSumNum P.theta i / (P.theta 0 - P.theta (Fin.last d)) := by
  simp only [symSum, polySymSumNum, div_eq_mul_inv, ← sum_mul]

@[simp, grind =] lemma symSum_zero (P : ParamArray K d) : P.symSum 0 = 0 := by simp [symSum]

/-- When `P.theta 0 ≠ P.theta (Fin.last d)`, `P.symSum 1 = 1`. -/
lemma symSum_one (P : ParamArray K d) (hne : P.theta 0 ≠ P.theta (Fin.last d)) :
    P.symSum 1 = 1 := by
  have hf : univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < 1) = {0} := by
    ext l; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_zero]
    omega
  rw [symSum, hf, sum_singleton, Fin.rev_zero]; exact div_self (sub_ne_zero.mpr hne)

/-- Full symmetric sum `P.symSum (d + 1) = 0`. -/
@[simp, grind =] lemma symSum_length (P : ParamArray K d) : P.symSum (d + 1) = 0 := by
  have h0 : ∑ l : Fin (d + 1), (P.theta l - P.theta (Fin.rev l)) = 0 := by
    rw [sum_sub_distrib]; exact sub_eq_zero.mpr (Equiv.sum_comp Fin.revPerm P.theta).symm
  rw [symSum_eq_polySymSumNum_div, polySymSumNum,
    filter_true_of_mem fun l _ ↦ l.isLt, h0, zero_div]

/-- Palindromic reflection `P.symSum (d + 1 - m) = P.symSum m` for `m ≤ d + 1`. -/
theorem symSum_rev_succ (P : ParamArray K d) {m : ℕ} (hm : m ≤ d + 1) :
    P.symSum (d + 1 - m) = P.symSum m := by
  rw [symSum_eq_polySymSumNum_div, symSum_eq_polySymSumNum_div]; congr 1
  have htot : ∑ l : Fin (d + 1), (P.theta l - P.theta (Fin.rev l)) = 0 := by
    rw [sum_sub_distrib]; exact sub_eq_zero.mpr (Equiv.sum_comp Fin.revPerm P.theta).symm
  have hcomp : ∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ d + 1 - m ≤ (l : ℕ)),
        (P.theta l - P.theta (Fin.rev l)) = -polySymSumNum P.theta m := by
    rw [polySymSumNum, ← sum_neg_distrib]; refine sum_bij (fun l _ ↦ Fin.rev l) (fun l hl ↦ by
        have := (mem_filter.mp hl).2; have := l.isLt; simp [Fin.val_rev]; omega)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun l hl ↦ ⟨Fin.rev l, by
        have := (mem_filter.mp hl).2; have := l.isLt; simp [Fin.val_rev]; omega, Fin.rev_rev l⟩)
      (fun l _ ↦ by rw [Fin.rev_rev]; ring)
  have hsplit := sum_filter_add_sum_filter_not univ (fun l : Fin (d + 1) ↦ (l : ℕ) < d + 1 - m)
    (fun l ↦ P.theta l - P.theta (Fin.rev l))
  simp only [not_lt] at hsplit; change ∑ l ∈ _, (P.theta l - P.theta (Fin.rev l)) = _
  linear_combination hsplit - hcomp + htot

/-- When `1 ≤ d` and `P.theta 0 ≠ P.theta (Fin.last d)`, `P.symSum d = 1`. -/
lemma symSum_d_eq_one (P : ParamArray K d) (hd : 1 ≤ d)
    (hne : P.theta 0 ≠ P.theta (Fin.last d)) : P.symSum d = 1 := by
  have h := symSum_rev_succ P (m := 1) (by omega)
  rwa [show d + 1 - 1 = d by omega, symSum_one P hne] at h

@[simp, grind =] lemma down_symSum (P : ParamArray K d) (m : ℕ) : P.down.symSum m = P.symSum m :=
  rfl

/-- Invariance of `ParamArray.symSum` under `ParamArray.ddown`. -/
@[simp, grind =] theorem ddown_symSum (P : ParamArray K d) (m : ℕ) :
    P.ddown.symSum m = P.symSum m := by
  simp only [symSum, ddown, Function.comp_apply, Fin.rev_zero, Fin.rev_last, Fin.rev_rev]
  exact sum_congr rfl fun l _ ↦ by
    rw [← neg_sub (P.theta l), ← neg_sub (P.theta 0), neg_div_neg_eq]

private lemma ddown_theta_ratio (θ : Fin (d + 1) → K) {i : ℕ} (hi : i + 3 ≤ d) :
    (θ (Fin.rev ⟨i, by omega⟩) - θ (Fin.rev ⟨i + 3, by omega⟩)) /
      (θ (Fin.rev ⟨i + 1, by omega⟩) - θ (Fin.rev ⟨i + 2, by omega⟩)) =
    (θ ⟨d - 3 - i, by omega⟩ - θ ⟨d - 3 - i + 3, by omega⟩) /
      (θ ⟨d - 3 - i + 1, by omega⟩ - θ ⟨d - 3 - i + 2, by omega⟩) := by
  rw [fin_rev_mk (by omega) (show i + (d - 3 - i + 3) = d by omega),
    fin_rev_mk (by omega) (show i + 3 + (d - 3 - i) = d by omega),
    fin_rev_mk (by omega) (show i + 1 + (d - 3 - i + 2) = d by omega),
    fin_rev_mk (by omega) (show i + 2 + (d - 3 - i + 1) = d by omega),
    ← neg_sub (θ ⟨d - 3 - i, _⟩), ← neg_sub (θ ⟨d - 3 - i + 1, _⟩), neg_div_neg_eq]

private lemma affine_sub_div {ξ : K} (ζ a b c e : K) (hξ : ξ ≠ 0) :
    (ξ * a + ζ - (ξ * b + ζ)) / (ξ * c + ζ - (ξ * e + ζ)) = (a - b) / (c - e) := by
  rw [show ξ * a + ζ - (ξ * b + ζ) = ξ * (a - b) by ring,
    show ξ * c + ζ - (ξ * e + ζ) = ξ * (c - e) by ring, mul_div_mul_left _ _ hξ]

/-- Invariance of `ParamArray.symSum` under nondegenerate affine rescaling (`ξ ≠ 0`). -/
theorem affine_symSum (P : ParamArray K d) {ξ : K} (ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (m : ℕ) :
    (P.affine ξ ζ ξstar ζstar).symSum m = P.symSum m := by
  simp only [symSum, ParamArray.affine]; exact sum_congr rfl fun _ _ ↦ affine_sub_div ζ _ _ _ _ hξ

end ParamArray

/-- Recurrent transition identity $S_{k+1} R_{k+1, j+1} = S_{j+1} R_{k, j}$ (`k ≤ j`). -/
theorem symSum_mul_splitTransMat_eq (P : ParamArray K d) (hd : 1 ≤ d) {β : K}
    (hrec : IsBetaRecurrent β P.theta) {k j : Fin d} (hkj : k ≤ j) :
    P.symSum ((k : ℕ) + 1) * splitTransMat P.theta k.succ j.succ =
      P.symSum ((j : ℕ) + 1) * splitTransMat P.theta k.castSucc j.castSucc := by
  obtain ⟨γ, hγ⟩ := (isBetaRecurrent_iff_exists_isBetaGammaRecurrent β P.theta).mp hrec
  have hpol := congrArg (evalUniv hd β γ 0 P.theta P.theta)
    (univ_symSumNum_mul_splitTransCoeff hd (k := (k : ℕ) + 1) (j := (j : ℕ) + 1) (by omega)
      (by have : (k : ℕ) ≤ (j : ℕ) := hkj; omega) (by have := j.isLt; omega))
  simp only [map_mul, map_splitTransCoeff, map_polySymSumNum, Nat.add_sub_cancel] at hpol
  rw [evalUniv_comp_uTh hd 0 P.theta hγ] at hpol
  rw [ParamArray.symSum_eq_polySymSumNum_div, ParamArray.symSum_eq_polySymSumNum_div,
    splitTransMat_apply, splitTransMat_apply, Fin.val_succ, Fin.val_succ, Fin.val_castSucc,
    Fin.val_castSucc, div_mul_eq_mul_div, div_mul_eq_mul_div, hpol]

/-- First-row ratio identity $R_{1, j} / R_{0, j-1} = S_j$ for any $\beta$-recurrent injective
eigenvalue sequence `P.theta` (`1 ≤ d`). -/
theorem splitTransMat_one_div_zero_eq_symSum (P : ParamArray K d) (hd : 1 ≤ d)
    (hθ : Function.Injective P.theta) {β : K} (hrec : IsBetaRecurrent β P.theta) (k : Fin d) :
    splitTransMat P.theta ⟨1, by omega⟩ k.succ / splitTransMat P.theta 0 k.castSucc =
      P.symSum ((k : ℕ) + 1) := by
  have h := symSum_mul_splitTransMat_eq P hd hrec (k := ⟨0, hd⟩) (j := k) (Nat.zero_le _)
  rw [P.symSum_one (hθ.ne (Fin.ne_of_val_ne (by simp; omega))), one_mul] at h
  exact (div_eq_iff (splitTransMat_zero_ne_zero hθ k.castSucc)).mpr h

namespace ParamArray

/-- Terwilliger's five-condition admissibility predicate characterizing the parameter arrays of
Leonard systems of diameter `d` over a field `K`. -/
def IsAdmissible (P : ParamArray K d) : Prop :=
  (Function.Injective P.theta ∧ Function.Injective P.thetaStar) ∧
  ((∀ k : Fin d, P.varphi k ≠ 0) ∧ (∀ k : Fin d, P.phi k ≠ 0)) ∧
  (∀ (hd : 1 ≤ d) (k : Fin d), P.varphi k = P.phi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
    (P.thetaStar k.succ - P.thetaStar 0) * (P.theta k.castSucc - P.theta (Fin.last d))) ∧
  (∀ (hd : 1 ≤ d) (k : Fin d), P.phi k = P.varphi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
    (P.thetaStar k.succ - P.thetaStar 0) * (P.theta (Fin.rev k.castSucc) - P.theta 0)) ∧
  (∃ β : K, (∀ i (hi : i + 3 ≤ d), (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
      (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) = β + 1) ∧
    (∀ i (hi : i + 3 ≤ d), (P.thetaStar ⟨i, by omega⟩ - P.thetaStar ⟨i + 3, by omega⟩) /
      (P.thetaStar ⟨i + 1, by omega⟩ - P.thetaStar ⟨i + 2, by omega⟩) = β + 1))

lemma isAdmissible_def (P : ParamArray K d) : P.IsAdmissible ↔
    (Function.Injective P.theta ∧ Function.Injective P.thetaStar) ∧
    ((∀ k : Fin d, P.varphi k ≠ 0) ∧ (∀ k : Fin d, P.phi k ≠ 0)) ∧
    (∀ (hd : 1 ≤ d) (k : Fin d), P.varphi k = P.phi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta k.castSucc - P.theta (Fin.last d))) ∧
    (∀ (hd : 1 ≤ d) (k : Fin d), P.phi k = P.varphi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta (Fin.rev k.castSucc) - P.theta 0)) ∧
    (∃ β : K, (∀ i (hi : i + 3 ≤ d), (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
        (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) = β + 1) ∧
      (∀ i (hi : i + 3 ≤ d), (P.thetaStar ⟨i, by omega⟩ - P.thetaStar ⟨i + 3, by omega⟩) /
        (P.thetaStar ⟨i + 1, by omega⟩ - P.thetaStar ⟨i + 2, by omega⟩) = β + 1)) := Iff.rfl

/-- Equivalence between `∃ β, ... = β + 1` in condition (v) and direct equality and
index-independence of the four-term eigenvalue ratios. -/
theorem forall_ratio_eq_iff (P : ParamArray K d) :
    (∃ β : K, (∀ i (hi : i + 3 ≤ d), (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
        (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) = β + 1) ∧
      (∀ i (hi : i + 3 ≤ d), (P.thetaStar ⟨i, by omega⟩ - P.thetaStar ⟨i + 3, by omega⟩) /
        (P.thetaStar ⟨i + 1, by omega⟩ - P.thetaStar ⟨i + 2, by omega⟩) = β + 1)) ↔
    (∀ i (hi : i + 3 ≤ d), (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
        (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) =
      (P.thetaStar ⟨i, by omega⟩ - P.thetaStar ⟨i + 3, by omega⟩) /
        (P.thetaStar ⟨i + 1, by omega⟩ - P.thetaStar ⟨i + 2, by omega⟩)) ∧
    (∀ i j (hi : i + 3 ≤ d) (hj : j + 3 ≤ d),
      (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
        (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) =
      (P.theta ⟨j, by omega⟩ - P.theta ⟨j + 3, by omega⟩) /
        (P.theta ⟨j + 1, by omega⟩ - P.theta ⟨j + 2, by omega⟩)) := by
  refine ⟨fun ⟨_, hθ, hθs⟩ ↦ ⟨fun i hi ↦ (hθ i hi).trans (hθs i hi).symm,
    fun i j hi hj ↦ (hθ i hi).trans (hθ j hj).symm⟩, fun ⟨heq, hindep⟩ ↦ ?_⟩
  by_cases hd3 : 3 ≤ d
  · exact ⟨(P.theta ⟨0, by omega⟩ - P.theta ⟨3, by omega⟩) /
        (P.theta ⟨1, by omega⟩ - P.theta ⟨2, by omega⟩) - 1,
      fun i hi ↦ by rw [sub_add_cancel]; exact hindep i 0 hi (by omega),
      fun i hi ↦ by rw [sub_add_cancel, ← heq i hi]; exact hindep i 0 hi (by omega)⟩
  · exact ⟨0, fun i hi ↦ by omega, fun i hi ↦ by omega⟩

/-- Reformulation of `ParamArray.IsAdmissible` with explicit ratio-independence in condition (v).
-/
theorem isAdmissible_iff_ratio_indep (P : ParamArray K d) : P.IsAdmissible ↔
    (Function.Injective P.theta ∧ Function.Injective P.thetaStar) ∧
    ((∀ k : Fin d, P.varphi k ≠ 0) ∧ (∀ k : Fin d, P.phi k ≠ 0)) ∧
    (∀ (hd : 1 ≤ d) (k : Fin d), P.varphi k = P.phi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta k.castSucc - P.theta (Fin.last d))) ∧
    (∀ (hd : 1 ≤ d) (k : Fin d), P.phi k = P.varphi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta (Fin.rev k.castSucc) - P.theta 0)) ∧
    (∀ i (hi : i + 3 ≤ d), (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
        (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) =
      (P.thetaStar ⟨i, by omega⟩ - P.thetaStar ⟨i + 3, by omega⟩) /
        (P.thetaStar ⟨i + 1, by omega⟩ - P.thetaStar ⟨i + 2, by omega⟩)) ∧
    (∀ i j (hi : i + 3 ≤ d) (hj : j + 3 ≤ d),
      (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
        (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) =
      (P.theta ⟨j, by omega⟩ - P.theta ⟨j + 3, by omega⟩) /
        (P.theta ⟨j + 1, by omega⟩ - P.theta ⟨j + 2, by omega⟩)) := by
  rw [isAdmissible_def, forall_ratio_eq_iff]

/-- Any two parameter arrays of diameter `d ≥ 1` satisfying conditions (iii) and (iv) that agree
on `theta`, `thetaStar`, and `varphi ⟨0, hd⟩` are equal. -/
theorem eq_of_varphi_zero_eq {P Q : ParamArray K d} (hd : 1 ≤ d)
    (hP_iii : ∀ k : Fin d, P.varphi k = P.phi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta k.castSucc - P.theta (Fin.last d)))
    (hP_iv : ∀ k : Fin d, P.phi k = P.varphi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta (Fin.rev k.castSucc) - P.theta 0))
    (hQ_iii : ∀ k : Fin d, Q.varphi k = Q.phi ⟨0, hd⟩ * Q.symSum ((k : ℕ) + 1) +
      (Q.thetaStar k.succ - Q.thetaStar 0) * (Q.theta k.castSucc - Q.theta (Fin.last d)))
    (hQ_iv : ∀ k : Fin d, Q.phi k = Q.varphi ⟨0, hd⟩ * Q.symSum ((k : ℕ) + 1) +
      (Q.thetaStar k.succ - Q.thetaStar 0) * (Q.theta (Fin.rev k.castSucc) - Q.theta 0))
    (hθ : P.theta = Q.theta) (hθs : P.thetaStar = Q.thetaStar)
    (hφ0 : P.varphi ⟨0, hd⟩ = Q.varphi ⟨0, hd⟩) : P = Q := by
  have hS : ∀ m, P.symSum m = Q.symSum m := fun m ↦ by simp [symSum, hθ]
  have hϕ : P.phi = Q.phi := funext fun k ↦ by rw [hP_iv k, hQ_iv k, hφ0, hS, hθ, hθs]
  exact ParamArray.ext hθ hθs (funext fun k ↦ by rw [hP_iii k, hQ_iii k, hϕ, hS, hθ, hθs]) hϕ

/-- Two admissible parameter arrays of diameter `d ≥ 1` with the same `theta`, `thetaStar`, and
`varphi ⟨0, hd⟩` coincide. -/
theorem IsAdmissible.eq_of_varphi_zero_eq {P Q : ParamArray K d} (hP : P.IsAdmissible)
    (hQ : Q.IsAdmissible) (hd : 1 ≤ d) (hθ : P.theta = Q.theta) (hθs : P.thetaStar = Q.thetaStar)
    (hφ0 : P.varphi ⟨0, hd⟩ = Q.varphi ⟨0, hd⟩) : P = Q :=
  ParamArray.eq_of_varphi_zero_eq hd (hP.2.2.1 hd) (hP.2.2.2.1 hd) (hQ.2.2.1 hd) (hQ.2.2.2.1 hd)
    hθ hθs hφ0

/-- Boundary identity $\varphi_1 - \phi_1 = (\theta^*_1 - \theta^*_0)(\theta_0 - \theta_d)$. -/
theorem IsAdmissible.varphi_zero_sub_phi_zero {P : ParamArray K d} (hP : P.IsAdmissible)
    (hd : 1 ≤ d) : P.varphi ⟨0, hd⟩ - P.phi ⟨0, hd⟩ =
      (P.thetaStar ⟨1, by omega⟩ - P.thetaStar 0) * (P.theta 0 - P.theta (Fin.last d)) := by
  have h := hP.2.2.1 hd ⟨0, hd⟩
  rw [symSum_one P (hP.1.1.ne (Fin.ne_of_val_ne (by simp; omega))), mul_one,
    show (⟨0, hd⟩ : Fin d).succ = ⟨1, by omega⟩ from rfl,
    show (⟨0, hd⟩ : Fin d).castSucc = 0 from rfl] at h
  linear_combination h

/-- Boundary identity
$\varphi_d - \phi_1 = (\theta^*_d - \theta^*_0)(\theta_{d-1} - \theta_d)$. -/
theorem IsAdmissible.varphi_last_sub_phi_zero {P : ParamArray K d} (hP : P.IsAdmissible)
    (hd : 1 ≤ d) : P.varphi ⟨d - 1, by omega⟩ - P.phi ⟨0, hd⟩ =
      (P.thetaStar (Fin.last d) - P.thetaStar 0) *
        (P.theta ⟨d - 1, by omega⟩ - P.theta (Fin.last d)) := by
  have h := hP.2.2.1 hd ⟨d - 1, by omega⟩
  rw [show (⟨d - 1, by omega⟩ : Fin d).val + 1 = d by simp; omega,
    symSum_d_eq_one P hd (hP.1.1.ne (Fin.ne_of_val_ne (by simp; omega))), mul_one,
    show (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d from Fin.ext (by simp; omega),
    show (⟨d - 1, by omega⟩ : Fin d).castSucc = ⟨d - 1, by omega⟩ from rfl] at h
  linear_combination h

/-- Boundary identity $\phi_d - \varphi_1 = (\theta^*_d - \theta^*_0)(\theta_1 - \theta_0)$. -/
theorem IsAdmissible.phi_last_sub_varphi_zero {P : ParamArray K d} (hP : P.IsAdmissible)
    (hd : 1 ≤ d) : P.phi ⟨d - 1, by omega⟩ - P.varphi ⟨0, hd⟩ =
      (P.thetaStar (Fin.last d) - P.thetaStar 0) * (P.theta ⟨1, by omega⟩ - P.theta 0) := by
  have h := hP.2.2.2.1 hd ⟨d - 1, by omega⟩
  rw [show (⟨d - 1, by omega⟩ : Fin d).val + 1 = d by simp; omega,
    symSum_d_eq_one P hd (hP.1.1.ne (Fin.ne_of_val_ne (by simp; omega))), mul_one,
    show (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d from Fin.ext (by simp; omega),
    show Fin.rev (⟨d - 1, by omega⟩ : Fin d).castSucc = ⟨1, by omega⟩ from
      Fin.ext (by simp [Fin.val_rev]; omega)] at h
  linear_combination h

private lemma IsAdmissible.exists_isBetaGammaRecurrent {P : ParamArray K d}
    (hP : P.IsAdmissible) :
    ∃ β γ γstar : K,
      IsBetaGammaRecurrent β γ P.theta ∧ IsBetaGammaRecurrent β γstar P.thetaStar := by
  rcases hP.2.2.2.2 with ⟨β, hθ, hθs⟩
  obtain ⟨γ, hγ⟩ := (isBetaRecurrent_iff_exists_isBetaGammaRecurrent β P.theta).mp fun i hi ↦ by
    linear_combination (div_eq_iff (sub_ne_zero.mpr (hP.1.1.ne (Fin.ne_of_val_ne (by simp))))).mp
      (hθ i hi)
  obtain ⟨γstar, hγs⟩ := (isBetaRecurrent_iff_exists_isBetaGammaRecurrent β P.thetaStar).mp
    fun i hi ↦ by linear_combination (div_eq_iff (sub_ne_zero.mpr (hP.1.2.ne
      (Fin.ne_of_val_ne (by simp))))).mp (hθs i hi)
  exact ⟨β, γ, γstar, hγ, hγs⟩

/-- Symmetric ratio identity
$(\theta_\ell - \theta_{d-\ell}) / (\theta_0 - \theta_d) =
(\theta^*_\ell - \theta^*_{d-\ell}) / (\theta^*_0 - \theta^*_d)$ for any admissible array. -/
theorem IsAdmissible.theta_sub_rev_div_eq {P : ParamArray K d} (hP : P.IsAdmissible)
    (l : Fin (d + 1)) : (P.theta l - P.theta (Fin.rev l)) / (P.theta 0 - P.theta (Fin.last d)) =
      (P.thetaStar l - P.thetaStar (Fin.rev l)) / (P.thetaStar 0 - P.thetaStar (Fin.last d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd; · fin_cases l; simp
  obtain ⟨β, γ, γstar, hγ, hγs⟩ := hP.exists_isBetaGammaRecurrent; have := l.isLt
  have hpol := congrArg (evalUniv hd β γ γstar P.theta P.thetaStar)
    (univ_sym_diff_cross (d := d) (l := l) (by omega))
  simp only [map_mul, map_sub] at hpol
  repeat rw [evalUniv_univTheta hd γstar P.thetaStar hγ (by omega)] at hpol
  repeat rw [evalUniv_univThetaStar hd γ P.theta hγs (by omega)] at hpol
  rw [div_eq_div_iff (sub_ne_zero.mpr (hP.1.1.ne (Fin.ne_of_val_ne (by simp; omega))))
    (sub_ne_zero.mpr (hP.1.2.ne (Fin.ne_of_val_ne (by simp; omega))))]
  simpa [show (⟨d - (l : ℕ), by omega⟩ : Fin (d + 1)) = Fin.rev l from
    Fin.ext (by simp [Fin.val_rev]), Fin.last] using hpol

/-- Equality of normalized symmetric sums `P.dual.symSum i = P.symSum i` for `P.IsAdmissible`. -/
theorem IsAdmissible.dual_symSum_eq {P : ParamArray K d} (hP : P.IsAdmissible) (i : ℕ) :
    P.dual.symSum i = P.symSum i := by
  simp only [symSum, dual]; exact sum_congr rfl fun l _ ↦ (hP.theta_sub_rev_div_eq l).symm

/-- Upper-bidiagonal intertwining identity $M^*_\varphi R = R M^*_\phi$ for `P.IsAdmissible`. -/
theorem IsAdmissible.splitUpperBidiag_mul_splitTransMat {P : ParamArray K d}
    (hP : P.IsAdmissible) :
    Matrix.splitUpperBidiag P.thetaStar P.varphi * splitTransMat P.theta =
      splitTransMat P.theta * Matrix.splitUpperBidiag P.thetaStar P.phi := by
  ext k j; rw [Matrix.splitUpperBidiag_mul_apply, Matrix.mul_splitUpperBidiag_apply]
  rcases lt_or_ge (k : ℕ) (j : ℕ) with hgt | hle
  · have := k.isLt; have := j.isLt; have hd : 1 ≤ d := by omega
    have hk : (k : ℕ) < d := by omega
    have hj1 : 1 ≤ (j : ℕ) := by omega
    simp only [hk, hj1, ↓reduceDIte]
    obtain ⟨β, γ, γstar, hγ, hγs⟩ := hP.exists_isBetaGammaRecurrent
    let k' : Fin d := ⟨k, hk⟩; let j' : Fin d := ⟨(j : ℕ) - 1, by omega⟩
    have hj'_succ : j'.succ = j := Fin.ext (by simp [j']; omega)
    have hS_rel := symSum_mul_splitTransMat_eq P hd
      ((isBetaRecurrent_iff_exists_isBetaGammaRecurrent β P.theta).mpr ⟨γ, hγ⟩)
      (k := k') (j := j') (show k' ≤ j' by simp [k', j', Fin.le_def]; omega)
    simp only [k', j', hj'_succ, splitTransMat_apply, Fin.val_succ, Fin.val_castSucc,
      show (j : ℕ) - 1 + 1 = (j : ℕ) by omega] at hS_rel
    have hφk := hP.2.2.1 hd ⟨k, hk⟩; have hϕj := hP.2.2.2.1 hd ⟨(j : ℕ) - 1, by omega⟩
    have hφ0 := hP.varphi_zero_sub_phi_zero hd
    have hpol := congrArg (evalUniv hd β γ γstar P.theta P.thetaStar)
      (univ_bidiag_intertwine hd hgt (by omega))
    simp only [map_sub, map_add, map_mul, map_splitTransCoeff, map_polySymSumNum] at hpol
    rw [evalUniv_comp_uTh hd γstar P.thetaStar hγ] at hpol
    repeat rw [evalUniv_univTheta hd γstar P.thetaStar hγ (by omega)] at hpol
    repeat rw [evalUniv_univThetaStar hd γ P.theta hγs (by omega)] at hpol
    have hSj_num : P.symSum j * (P.theta 0 - P.theta (Fin.last d)) = polySymSumNum P.theta j := by
      rw [symSum_eq_polySymSumNum_div,
        div_mul_cancel₀ _ (sub_ne_zero.mpr (hP.1.1.ne (Fin.ne_of_val_ne (by simp; omega))))]
    simp only [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl,
      show (⟨(k : ℕ), by omega⟩ : Fin (d + 1)) = k from Fin.ext rfl,
      show (⟨(j : ℕ), by omega⟩ : Fin (d + 1)) = j from Fin.ext rfl] at hpol
    simp only [show (⟨k, hk⟩ : Fin d).succ = ⟨(k : ℕ) + 1, by omega⟩ from rfl,
      show (⟨k, hk⟩ : Fin d).castSucc = k from Fin.ext rfl] at hφk
    simp only [show ((⟨(j : ℕ) - 1, by omega⟩ : Fin d) : ℕ) + 1 = (j : ℕ) by simp; omega,
      show (⟨(j : ℕ) - 1, by omega⟩ : Fin d).succ = j from hj'_succ,
      show Fin.rev (⟨(j : ℕ) - 1, by omega⟩ : Fin d).castSucc = ⟨d + 1 - (j : ℕ), by omega⟩ from
        Fin.ext (by simp [Fin.val_rev]; omega)] at hϕj
    simp only [splitTransMat_apply]; simp only [Fin.last] at hφk hφ0 hSj_num
    change P.thetaStar k * _ + P.varphi ⟨k, hk⟩ * _ =
      _ * P.thetaStar j + _ * P.phi ⟨(j : ℕ) - 1, by omega⟩
    rw [hφk, hϕj]; linear_combination P.phi ⟨0, hd⟩ * hS_rel -
      (P.symSum j * splitTransCoeff P.theta k (j - 1)) * hφ0 -
      ((P.thetaStar ⟨1, by omega⟩ - P.thetaStar 0) * splitTransCoeff P.theta k (j - 1)) *
        hSj_num + hpol
  · have hL : (if hk : (k : ℕ) < d then
        P.varphi ⟨k, hk⟩ * splitTransMat P.theta ⟨(k : ℕ) + 1, by omega⟩ j else 0) = 0 := by
      split_ifs with hk
      · rw [splitTransMat_apply, splitTransCoeff_eq_zero_of_lt P.theta (by simp; omega), mul_zero]
      · rfl
    have hR : (if hj : 1 ≤ (j : ℕ) then splitTransMat P.theta k ⟨(j : ℕ) - 1, by
        have := j.isLt; omega⟩ * P.phi ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ else 0) = 0 := by
      split_ifs with hj
      · rw [splitTransMat_apply, splitTransCoeff_eq_zero_of_lt P.theta (by simp; omega), zero_mul]
      · rfl
    rw [hL, hR, add_zero, add_zero]
    rcases eq_or_lt_of_le hle with heq | hlt
    · obtain rfl : j = k := Fin.ext heq; exact mul_comm _ _
    · simp [splitTransCoeff_eq_zero_of_lt P.theta hlt]

/-- Admissibility of `P` is preserved under `ParamArray.ddown`. -/
theorem IsAdmissible.ddown {P : ParamArray K d} (hP : P.IsAdmissible) : P.ddown.IsAdmissible := by
  have hS := P.ddown_symSum; rcases hP with ⟨⟨hθ, hθs⟩, ⟨hφ, hϕ⟩, hiii, hiv, ⟨β, hrθ, hrθs⟩⟩
  exact ⟨⟨hθ.comp Fin.rev_injective, hθs⟩, ⟨hϕ, hφ⟩,
    fun hd k ↦ by rw [hS]; simpa [ParamArray.ddown, Fin.rev_last] using hiv hd k,
    fun hd k ↦ by rw [hS]; simpa [ParamArray.ddown, Fin.rev_rev, Fin.rev_zero] using hiii hd k,
    ⟨β, fun i hi ↦ (ddown_theta_ratio P.theta hi).trans (hrθ (d - 3 - i) (by omega)), hrθs⟩⟩

/-- Admissibility of `P` is preserved under `ParamArray.dual`. -/
theorem IsAdmissible.dual {P : ParamArray K d} (hP : P.IsAdmissible) : P.dual.IsAdmissible := by
  have hS := hP.dual_symSum_eq; have hP' := hP
  rcases hP with ⟨⟨hθ, hθs⟩, ⟨hφ, hϕ⟩, hiii, hiv, ⟨β, hrθ, hrθs⟩⟩
  refine ⟨⟨hθs, hθ⟩, ⟨hφ, fun k ↦ hϕ (Fin.rev k)⟩, ?_, ?_, ⟨β, hrθs, hrθ⟩⟩
  · intro hd k; have := k.isLt; obtain ⟨β', γ, γstar, hγ, hγs⟩ := hP'.exists_isBetaGammaRecurrent
    have hpol := congrArg (evalUniv hd β' γ γstar P.theta P.thetaStar)
      (univ_dual_varphi_diff hd k.isLt)
    simp only [map_add, map_sub, map_mul, map_zero, map_polySymSumNum] at hpol
    rw [evalUniv_comp_uTh hd γstar P.thetaStar hγ] at hpol
    repeat rw [evalUniv_univTheta hd γstar P.thetaStar hγ (by omega)] at hpol
    repeat rw [evalUniv_univThetaStar hd γ P.theta hγs (by omega)] at hpol
    have h0d : P.theta 0 - P.theta (Fin.last d) ≠ 0 :=
      sub_ne_zero.mpr (hθ.ne (Fin.ne_of_val_ne (by simp; omega)))
    have hdiff_phi : P.phi ⟨d - 1, by omega⟩ - P.phi ⟨0, hd⟩ =
        (P.thetaStar ⟨1, by omega⟩ - P.thetaStar 0) * (P.theta 0 - P.theta (Fin.last d)) +
          (P.thetaStar (Fin.last d) - P.thetaStar 0) * (P.theta ⟨1, by omega⟩ - P.theta 0) := by
      linear_combination hP'.varphi_zero_sub_phi_zero hd + hP'.phi_last_sub_varphi_zero hd
    have hSk : P.symSum ((k : ℕ) + 1) * (P.theta 0 - P.theta (Fin.last d)) =
        polySymSumNum P.theta ((k : ℕ) + 1) := by
      rw [symSum_eq_polySymSumNum_div, div_mul_cancel₀ _ h0d]
    rw [hS]; simp only [ParamArray.dual, Function.comp_apply,
      show Fin.rev (⟨0, hd⟩ : Fin d) = ⟨d - 1, by omega⟩ from Fin.ext (by simp [Fin.val_rev])]
    rw [hiii hd k]; apply mul_right_cancel₀ h0d
    simp only [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl,
      show (⟨(k : ℕ), by omega⟩ : Fin (d + 1)) = k.castSucc from rfl,
      show (⟨(k : ℕ) + 1, by omega⟩ : Fin (d + 1)) = k.succ from rfl] at hpol
    simp only [Fin.last] at hdiff_phi hSk ⊢
    linear_combination -P.symSum ((k : ℕ) + 1) * (P.theta 0 - P.theta ⟨d, by omega⟩) * hdiff_phi -
      ((P.thetaStar ⟨1, by omega⟩ - P.thetaStar 0) * (P.theta 0 - P.theta ⟨d, by omega⟩) +
        (P.thetaStar ⟨d, by omega⟩ - P.thetaStar 0) * (P.theta ⟨1, by omega⟩ - P.theta 0)) * hSk -
      hpol
  · intro hd k; have := k.isLt; have h := hiv hd (Fin.rev k)
    rw [hS]; simp only [ParamArray.dual, Function.comp_apply]
    rw [h, show (Fin.rev k : ℕ) + 1 = d + 1 - ((k : ℕ) + 1) by simp [Fin.val_rev]; omega,
      symSum_rev_succ P (by omega), show (Fin.rev k).succ = Fin.rev k.castSucc from
        Fin.ext (by simp [Fin.val_rev]; omega),
      show Fin.rev (Fin.rev k).castSucc = k.succ from Fin.ext (by simp [Fin.val_rev]; omega)]
    ring

/-- Admissibility of `P` is preserved under `ParamArray.down`. -/
theorem IsAdmissible.down {P : ParamArray K d} (hP : P.IsAdmissible) : P.down.IsAdmissible := by
  rw [show P.down = P.dual.ddown.dual by ext <;> rfl]; exact hP.dual.ddown.dual

/-- Admissibility of `P` is preserved under nondegenerate affine transformations (`ξ, ξstar ≠ 0`).
-/
theorem IsAdmissible.affine {P : ParamArray K d} (hP : P.IsAdmissible) {ξ ξstar : K}
    (ζ ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (P.affine ξ ζ ξstar ζstar).IsAdmissible := by
  have hS := P.affine_symSum ζ ξstar ζstar hξ
  rcases hP with ⟨⟨hθ, hθs⟩, ⟨hφ, hϕ⟩, hiii, hiv, ⟨β, hrθ, hrθs⟩⟩
  exact ⟨⟨fun i j h ↦ hθ (mul_left_cancel₀ hξ (add_right_cancel h)),
      fun i j h ↦ hθs (mul_left_cancel₀ hξstar (add_right_cancel h))⟩,
    ⟨fun k ↦ mul_ne_zero (mul_ne_zero hξ hξstar) (hφ k),
      fun k ↦ mul_ne_zero (mul_ne_zero hξ hξstar) (hϕ k)⟩,
    fun hd k ↦ by rw [hS]; simp only [ParamArray.affine]; rw [hiii hd k]; ring,
    fun hd k ↦ by rw [hS]; simp only [ParamArray.affine]; rw [hiv hd k]; ring,
    ⟨β, fun i hi ↦ (affine_sub_div ζ _ _ _ _ hξ).trans (hrθ i hi),
      fun i hi ↦ (affine_sub_div ζstar _ _ _ _ hξstar).trans (hrθs i hi)⟩⟩

end ParamArray
end AdmissibleParamArrays

section Witnesses
/-- Positive non-vacuity witness: an explicit diameter-`3` Krawtchouk-type parameter array over
`ℚ` satisfying all five clauses of `ParamArray.IsAdmissible`. -/
theorem ParamArray.exists_isAdmissible_three : ∃ P : ParamArray ℚ 3, P.IsAdmissible := by
  let P : ParamArray ℚ 3 := ⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![3, 4, 3], ![6, 8, 6]⟩
  have hS : P.symSum 1 = 1 ∧ P.symSum 2 = (4 : ℚ) / 3 ∧ P.symSum 3 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [ParamArray.symSum, Finset.sum_filter, Fin.sum_univ_four]; norm_num [P, Fin.rev])
  refine ⟨P, ⟨by decide, by decide⟩, ⟨fun k ↦ by fin_cases k <;> norm_num [P],
      fun k ↦ by fin_cases k <;> norm_num [P]⟩, ?_, ?_, ⟨2, ?_, ?_⟩⟩
  · intro _ k; fin_cases k <;> [rw [hS.1]; rw [hS.2.1]; rw [hS.2.2]] <;> norm_num [P]
  · intro _ k; fin_cases k <;> [rw [hS.1]; rw [hS.2.1]; rw [hS.2.2]] <;> norm_num [P]
  · intro i hi; obtain rfl : i = 0 := (by omega); norm_num [P]
  · intro i hi; obtain rfl : i = 0 := (by omega); norm_num [P]

/-- Negative witness: a diameter-`3` parameter array over `ℚ` with injective spectra and nonzero
split sequences that violates the split-sequence relation of `ParamArray.IsAdmissible`. -/
theorem ParamArray.exists_not_isAdmissible_three :
    ∃ P : ParamArray ℚ 3, Function.Injective P.theta ∧ Function.Injective P.thetaStar ∧
      (∀ k, P.varphi k ≠ 0) ∧ (∀ k, P.phi k ≠ 0) ∧ ¬ P.IsAdmissible := by
  refine ⟨⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 1, 1], ![1, 1, 1]⟩, by decide, by decide,
    fun k ↦ by fin_cases k <;> norm_num, fun k ↦ by fin_cases k <;> norm_num, fun hP ↦ ?_⟩
  have h0 := hP.varphi_zero_sub_phi_zero (by omega); norm_num at h0
end Witnesses
end Module.End
