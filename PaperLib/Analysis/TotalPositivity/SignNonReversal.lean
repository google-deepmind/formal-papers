module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.LinearAlgebra.Matrix.PMatrix

import PaperLib.Analysis.SignRegularity.Density
import PaperLib.LinearAlgebra.Determinant.Condensation

/-!
# Sign Non-Reversal, Koteljanskii's Inequality, and Karlin's Lemma

Sign non-reversal characterizations of order-bounded total positivity and total nonnegativity,
Koteljanskii's determinantal inequality, Schur complement total-positivity closure, Karlin's
nonsingular total-nonnegativity lemma, and concrete `Fin 2` / `Fin 3` witnesses.

## Main declarations

* `Matrix.HasSignNonReversalOn`, `Matrix.HasNonStrictSignNonReversalOn`, `Matrix.altSignOrthant`
  (`_def`, `_iff`, `.mono`, `.hasNonStrictSignNonReversalOn`), `Matrix.mem_altSignOrthant_ne_zero`,
  `Matrix.isPMatrix_iff_hasSignNonReversalOn_univ`, `Matrix.IsTotallyPositive.isPMatrix`,
  `Matrix.adjugate_col_zero_mem_altSignOrthant`, `Matrix.adjugate_col_zero_apply_zero_pos`.
* `Matrix.isTotallyPositiveOfOrder_tfae_signNonReversal`, `Matrix.principalMinor_add_diagonal_pos`,
  `Matrix.isPMatrix_add_smul_one_of_principalMinor_nonneg`,
  `Matrix.hasNonStrictSignNonReversalOn_univ_of_principalMinor_nonneg`,
  `Matrix.isTotallyNonnegOfOrder_tfae_nonStrictSignNonReversal`.
* `Matrix.IsTotallyPositive.det_le_topLeft_mul_det_succ`, `Matrix.schurComplementZero`,
  `Matrix.det_eq_topLeft_mul_det_schurComplementZero`,
  `Matrix.IsTotallyPositive.schurComplement_zero_isTotallyPositive`,
  `Matrix.IsTotallyPositive.det_le_principalMinor_mul_compl`,
  `Matrix.IsTotallyNonneg.det_le_principalMinor_mul_compl`,
  `Matrix.IsTotallyNonneg.isPMatrix_of_det_ne_zero`,
  `Matrix.IsTotallyNonneg.principalMinor_pos_of_det_ne_zero`.
* `Matrix.exists_isTotallyPositive_hasSignNonReversalOn_finTwo`,
  `Matrix.exists_isTotallyNonneg_not_hasSignNonReversalOn_finTwo`,
  `Matrix.exists_not_hasNonStrictSignNonReversalOn_finTwo`,
  `Matrix.exists_isTotallyPositiveOfOrder_two_not_hasSignNonReversalOn_finThree`,
  `Matrix.exists_isTotallyPositiveOfOrder_two_not_hasNonStrictSignNonReversalOn_finThree`,
  `Matrix.exists_koteljanskii_strict_finThree`, `Matrix.exists_nonneg_not_koteljanskii_finThree`,
  `Matrix.exists_isTotallyNonneg_not_isTotallyPositive_isPMatrix_finTwo`,
  `Matrix.exists_isTotallyNonneg_det_zero_not_isPMatrix_finTwo`,
  `Matrix.exists_det_ne_zero_not_isTotallyNonneg_not_isPMatrix_finTwo`.

## References

* Projesh Nath Choudhury, *Characterizing total positivity: Single vector tests via linear
  complementarity, sign non‐reversal and variation diminution*, arXiv:2103.05624 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Sign non-reversal predicates, alternating orthant, and adjugate column helpers -/

section SignNonReversalDefs

variable {ι R : Type*} [Fintype ι] [CommRing R] [PartialOrder R]

/-- A square matrix `A : Matrix ι ι R` has **sign non-reversal on `S`** if every nonzero vector
`x ∈ S` satisfies `0 < x i * (A *ᵥ x) i` for at least one coordinate `i`. -/
def HasSignNonReversalOn (A : Matrix ι ι R) (S : Set (ι → R)) : Prop :=
  ∀ x ∈ S, x ≠ 0 → ∃ i : ι, 0 < x i * (A *ᵥ x) i

theorem hasSignNonReversalOn_def (A : Matrix ι ι R) (S : Set (ι → R)) :
    A.HasSignNonReversalOn S ↔ ∀ x ∈ S, x ≠ 0 → ∃ i : ι, 0 < x i * (A *ᵥ x) i := Iff.rfl

@[simp, grind =]
theorem hasSignNonReversalOn_iff {A : Matrix ι ι R} {S : Set (ι → R)} :
    A.HasSignNonReversalOn S ↔ ∀ x ∈ S, x ≠ 0 → ∃ i : ι, 0 < x i * (A *ᵥ x) i := Iff.rfl

/-- A square matrix `A : Matrix ι ι R` has **non-strict sign non-reversal on `S`** if every nonzero
vector `x ∈ S` satisfies `x i ≠ 0` and `0 ≤ x i * (A *ᵥ x) i` at some coordinate `i`. -/
def HasNonStrictSignNonReversalOn (A : Matrix ι ι R) (S : Set (ι → R)) : Prop :=
  ∀ x ∈ S, x ≠ 0 → ∃ i : ι, x i ≠ 0 ∧ 0 ≤ x i * (A *ᵥ x) i

theorem hasNonStrictSignNonReversalOn_def (A : Matrix ι ι R) (S : Set (ι → R)) :
    A.HasNonStrictSignNonReversalOn S ↔
      ∀ x ∈ S, x ≠ 0 → ∃ i : ι, x i ≠ 0 ∧ 0 ≤ x i * (A *ᵥ x) i := Iff.rfl

@[simp, grind =]
theorem hasNonStrictSignNonReversalOn_iff {A : Matrix ι ι R} {S : Set (ι → R)} :
    A.HasNonStrictSignNonReversalOn S ↔
      ∀ x ∈ S, x ≠ 0 → ∃ i : ι, x i ≠ 0 ∧ 0 ≤ x i * (A *ᵥ x) i := Iff.rfl

/-- Downward subset monotonicity for `Matrix.HasSignNonReversalOn`. -/
theorem HasSignNonReversalOn.mono {A : Matrix ι ι R} {S₁ S₂ : Set (ι → R)}
    (hA : A.HasSignNonReversalOn S₂) (hS : S₁ ⊆ S₂) : A.HasSignNonReversalOn S₁ :=
  fun x hx hx0 ↦ hA x (hS hx) hx0

/-- Downward subset monotonicity for `Matrix.HasNonStrictSignNonReversalOn`. -/
theorem HasNonStrictSignNonReversalOn.mono {A : Matrix ι ι R} {S₁ S₂ : Set (ι → R)}
    (hA : A.HasNonStrictSignNonReversalOn S₂) (hS : S₁ ⊆ S₂) :
    A.HasNonStrictSignNonReversalOn S₁ := fun x hx hx0 ↦ hA x (hS hx) hx0

/-- Strict sign non-reversal on `S` implies non-strict sign non-reversal on `S`. -/
theorem HasSignNonReversalOn.hasNonStrictSignNonReversalOn {A : Matrix ι ι R} {S : Set (ι → R)}
    (hA : A.HasSignNonReversalOn S) : A.HasNonStrictSignNonReversalOn S := fun x hx hx0 ↦ by
  obtain ⟨i, hi⟩ := hA x hx hx0
  exact ⟨i, fun hxi ↦ by rw [hxi, zero_mul] at hi; exact lt_irrefl 0 hi, hi.le⟩

end SignNonReversalDefs

section AltSignOrthant

/-- The **strictly alternating-sign open orthant** in `Fin n → ℝ`: vectors with all coordinates
nonzero and strictly opposite signs on adjacent coordinates. -/
def altSignOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ≠ 0) ∧ ∀ i j : Fin n, i.val + 1 = j.val → x i * x j < 0}

theorem altSignOrthant_def (n : ℕ) :
    altSignOrthant n =
      {x : Fin n → ℝ | (∀ i, x i ≠ 0) ∧ ∀ i j : Fin n, i.val + 1 = j.val → x i * x j < 0} := rfl

@[simp, grind =]
theorem mem_altSignOrthant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ altSignOrthant n ↔
      (∀ i, x i ≠ 0) ∧ ∀ i j : Fin n, i.val + 1 = j.val → x i * x j < 0 := Iff.rfl

/-- Every vector in `altSignOrthant (n + 1)` is nonzero. -/
theorem mem_altSignOrthant_ne_zero {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ altSignOrthant (n + 1)) : x ≠ 0 :=
  fun h0 ↦ hx.1 0 (congrFun h0 0)

/-- **Fiedler–Pták sign-reversal equivalence**: a real square matrix is a P-matrix if and only if
it has strict sign non-reversal on `Set.univ`. -/
theorem isPMatrix_iff_hasSignNonReversalOn_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : A.IsPMatrix ↔ A.HasSignNonReversalOn Set.univ := by
  rw [isPMatrix_iff_forall_exists_mul_mulVec_pos, hasSignNonReversalOn_iff]; simp

private lemma principalMinor_eq_det_submatrix_orderEmbOfFin {ι R : Type*} [LinearOrder ι]
    [CommRing R] (A : Matrix ι ι R) (s : Finset ι) {k : ℕ} (hs : s.card = k) :
    A.principalMinor s = (A.submatrix (s.orderEmbOfFin hs) (s.orderEmbOfFin hs)).det := by
  rw [principalMinor_def, ← det_submatrix_equiv_self (s.orderIsoOfFin hs).toEquiv
    (A.submatrix (Subtype.val : s → ι) Subtype.val), submatrix_submatrix]; rfl

/-- Every finite square totally positive real matrix is a P-matrix. -/
theorem IsTotallyPositive.isPMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyPositive) : A.IsPMatrix := fun s _ ↦ by
  rw [principalMinor_eq_det_submatrix_orderEmbOfFin A s rfl]
  exact hA (s.orderEmbOfFin rfl).strictMono (s.orderEmbOfFin rfl).strictMono

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma mem_altSignOrthant_of_neg_one_pow_mul {r : ℕ} {c : Fin r → ℝ}
    (hc : ∀ i, 0 < c i) : (fun i : Fin r ↦ (-1 : ℝ) ^ i.val * c i) ∈ altSignOrthant r := by
  refine ⟨fun i ↦ mul_ne_zero (pow_ne_zero _ (by norm_num)) (hc i).ne', fun i j hij ↦ ?_⟩
  rw [show ((-1 : ℝ) ^ i.val * c i) * ((-1 : ℝ) ^ j.val * c j) =
      ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val) * (c i * c j) by ring,
    show (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val = -1 by
      rw [← hij, pow_add, pow_one, ← mul_assoc, neg_one_pow_mul_self, one_mul], neg_one_mul]
  exact neg_lt_zero.mpr (mul_pos (hc i) (hc j))

private lemma adjugate_col_zero_apply_eq {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (i : Fin (s + 1)) : (A.adjugate *ᵥ Pi.single 0 1) i =
      (-1 : ℝ) ^ i.val * (A.submatrix (0 : Fin (s + 1)).succAbove i.succAbove).det := by
  simp [mulVec_single, adjugate_fin_succ_eq_det_submatrix]

/-- For `r ≥ 1`, if every `(r - 1) × (r - 1)` minor of `A : Matrix (Fin r) (Fin r) ℝ` is strictly
positive, then `A.adjugate *ᵥ Pi.single ⟨0, hr⟩ 1 ∈ altSignOrthant r`. -/
theorem adjugate_col_zero_mem_altSignOrthant {r : ℕ} (hr : 1 ≤ r) {A : Matrix (Fin r) (Fin r) ℝ}
    (hmin : ∀ ⦃rows cols : Fin (r - 1) → Fin r⦄, StrictMono rows → StrictMono cols →
      0 < (A.submatrix rows cols).det) : A.adjugate *ᵥ Pi.single ⟨0, hr⟩ 1 ∈ altSignOrthant r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [show A.adjugate *ᵥ Pi.single (⟨0, hr⟩ : Fin (s + 1)) 1 = fun i : Fin (s + 1) ↦
      (-1 : ℝ) ^ i.val * (A.submatrix (0 : Fin (s + 1)).succAbove i.succAbove).det from
    funext (adjugate_col_zero_apply_eq A)]
  exact mem_altSignOrthant_of_neg_one_pow_mul fun i ↦
    hmin (Fin.strictMono_succAbove 0) (Fin.strictMono_succAbove i)

/-- Under the hypotheses of `Matrix.adjugate_col_zero_mem_altSignOrthant`, the zeroth entry of
`A.adjugate *ᵥ Pi.single ⟨0, hr⟩ 1` is strictly positive. -/
theorem adjugate_col_zero_apply_zero_pos {r : ℕ} (hr : 1 ≤ r) {A : Matrix (Fin r) (Fin r) ℝ}
    (hmin : ∀ ⦃rows cols : Fin (r - 1) → Fin r⦄, StrictMono rows → StrictMono cols →
      0 < (A.submatrix rows cols).det) :
    0 < (A.adjugate *ᵥ Pi.single ⟨0, hr⟩ 1) ⟨0, hr⟩ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  change 0 < (A.adjugate *ᵥ Pi.single (0 : Fin (s + 1)) 1) 0
  rw [adjugate_col_zero_apply_eq, Fin.val_zero, pow_zero, one_mul]
  exact hmin (Fin.strictMono_succAbove 0) (Fin.strictMono_succAbove 0)

end AltSignOrthant

/-! ### 2. Choudhury–Kannan–Khare (2021) theorem for `TP_k` -/

section SignNonReversalTP

/-- **Choudhury–Kannan–Khare theorem for `TP_k`**: a real `m × n` matrix is totally positive of
order `k` if and only if every `r × r` submatrix (`1 ≤ r ≤ k`) has strict sign non-reversal on
`Set.univ`, if and only if every contiguous `r × r` submatrix (`1 ≤ r ≤ k`) has strict sign
non-reversal on `altSignOrthant r`. -/
theorem isTotallyPositiveOfOrder_tfae_signNonReversal {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    List.TFAE [
      A.IsTotallyPositiveOfOrder k,
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
        StrictMono rows → StrictMono cols → (A.submatrix rows cols).HasSignNonReversalOn Set.univ,
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
        (A.contiguousSubmatrix r hi hj).HasSignNonReversalOn (altSignOrthant r)
    ] := by
  tfae_have 1 → 2 := fun hA r _ hrk rows cols hrows hcols ↦ by
    rw [← isPMatrix_iff_hasSignNonReversalOn_univ]
    exact ((isTotallyPositive_iff_ofOrder (A.submatrix rows cols) le_rfl).mpr
      ((hA.submatrix hrows hcols).mono (by simpa using hrk))).isPMatrix
  tfae_have 2 → 3 := fun h r hr1 hrk i₀ j₀ hi hj ↦ by
    rw [contiguousSubmatrix_def]
    exact (h hr1 hrk (fun a b hab ↦ by change i₀ + a.val < i₀ + b.val; omega)
      (fun a b hab ↦ by change j₀ + a.val < j₀ + b.val; omega)).mono (Set.subset_univ _)
  tfae_have 3 → 1 := fun h ↦ by
    rw [isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
    have hrec : ∀ t : ℕ, t ≤ k → A.HasPosContiguousMinorsOfOrder t := by
      intro t; induction t with
      | zero =>
        intro _ j hj _ _ _ _; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst hj0
        simp [det_isEmpty]
      | succ s ih =>
        intro hsk j hjs i₀ j₀ hi hj
        rcases lt_or_eq_of_le hjs with hlt | rfl
        · exact ih (Nat.le_of_succ_le hsk) (Nat.lt_succ_iff.mp hlt) hi hj
        · have hTPs : A.IsTotallyPositiveOfOrder s :=
            (isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder s A).mpr
              (ih (Nat.le_of_succ_le hsk))
          let B := A.contiguousSubmatrix (s + 1) hi hj
          have hB_TPs : B.IsTotallyPositiveOfOrder s := by
            dsimp only [B]; rw [contiguousSubmatrix_def]
            exact hTPs.submatrix (fun a b hab ↦ by change i₀ + a.val < i₀ + b.val; omega)
              (fun a b hab ↦ by change j₀ + a.val < j₀ + b.val; omega)
          let z : Fin (s + 1) → ℝ := B.adjugate *ᵥ Pi.single 0 1
          have hz_mem := adjugate_col_zero_mem_altSignOrthant (Nat.succ_pos s)
            (fun r c hr hc ↦ hB_TPs le_rfl hr hc)
          have hz0_pos := adjugate_col_zero_apply_zero_pos (Nat.succ_pos s)
            (fun r c hr hc ↦ hB_TPs le_rfl hr hc)
          obtain ⟨i, hi_pos⟩ := h (Nat.succ_pos s) hsk hi hj z hz_mem
            (mem_altSignOrthant_ne_zero hz_mem)
          have hBz : B *ᵥ z = B.det • Pi.single 0 1 := by
            rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
          have hi0 : i = 0 := by
            by_contra hne
            rw [show (B *ᵥ z) i = 0 by
              rw [hBz, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero], mul_zero] at hi_pos
            exact lt_irrefl 0 hi_pos
          subst hi0
          rw [show (B *ᵥ z) 0 = B.det by
            rw [hBz, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]] at hi_pos
          exact pos_of_mul_pos_right hi_pos hz0_pos.le
    exact hrec k le_rfl
  tfae_finish

end SignNonReversalTP

/-! ### 3. `P₀`-matrix sign non-reversal and Choudhury–Kannan–Khare (2021) for `TN_k` -/

section SignNonReversalTN

/-- If all principal minors of `A : Matrix ι ι ℝ` are nonnegative and `d : ι → ℝ` is strictly
positive everywhere, then every principal minor of `A + diagonal d` is strictly positive. -/
theorem principalMinor_add_diagonal_pos {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ t : Finset ι, 0 ≤ A.principalMinor t) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (s : Finset ι) : 0 < (A + diagonal d).principalMinor s := by
  let As : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  have hsub : (A + diagonal d).submatrix (Subtype.val : s → ι) Subtype.val =
      As + diagonal (fun j : s ↦ d j.val) := by ext r c; by_cases hrc : r = c <;> simp [As, hrc]
  rw [principalMinor_def, hsub, det_add_diagonal_eq_sum_principalMinor]
  have h0 : 0 < (∏ j ∈ (∅ : Finset s)ᶜ, d j.val) * As.principalMinor ∅ := by
    rw [principalMinor_empty, mul_one, Finset.compl_empty]
    exact Finset.prod_pos fun j _ ↦ hd j.val
  refine lt_of_lt_of_le h0 (Finset.single_le_sum
    (f := fun t : Finset s ↦ (∏ j ∈ tᶜ, d j.val) * As.principalMinor t) (fun t _ ↦ ?_)
    (Finset.mem_univ ∅))
  refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hd j.val).le) ?_
  let emb : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  change 0 ≤ (A.submatrix emb emb).principalMinor t
  rw [principalMinor_submatrix A emb t]; exact hA (t.map emb)

/-- Perturbing a `P₀`-matrix (all principal minors nonnegative) by `ε • 1` with `ε > 0` yields a
P-matrix. -/
theorem isPMatrix_add_smul_one_of_principalMinor_nonneg {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ s : Finset ι, 0 ≤ A.principalMinor s) {ε : ℝ} (hε : 0 < ε) :
    (A + ε • (1 : Matrix ι ι ℝ)).IsPMatrix := fun s _ ↦ by
  rw [show ε • (1 : Matrix ι ι ℝ) = diagonal (fun _ ↦ ε) by
    ext i j; by_cases hij : i = j <;> simp [hij]]
  exact principalMinor_add_diagonal_pos hA (fun _ ↦ hε) s

/-- Every real `P₀`-matrix (every principal minor is nonnegative) satisfies non-strict sign
non-reversal on `Set.univ`. -/
theorem hasNonStrictSignNonReversalOn_univ_of_principalMinor_nonneg {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ s : Finset ι, 0 ≤ A.principalMinor s) :
    A.HasNonStrictSignNonReversalOn Set.univ := by
  intro x _ hx
  have hstep (l : ℕ) : ∃ i : ι,
      0 < x i * ((A + (1 / ((l : ℝ) + 1)) • (1 : Matrix ι ι ℝ)) *ᵥ x) i :=
    (isPMatrix_add_smul_one_of_principalMinor_nonneg hA (by positivity)).exists_mul_mulVec_pos hx
  choose idx hidx using hstep
  obtain ⟨i₀, hi₀⟩ := Finite.exists_infinite_fiber idx
  have hinf : (idx ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hi₀
  obtain ⟨l₀, hl₀⟩ := hinf.nonempty
  have hpos0 := hidx l₀; rw [show idx l₀ = i₀ from hl₀] at hpos0
  have hx0 : x i₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hpos0; exact lt_irrefl 0 hpos0
  refine ⟨i₀, hx0, ?_⟩
  by_contra hneg; push Not at hneg
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (neg_pos.mpr hneg) (sq_pos_of_ne_zero hx0))
  obtain ⟨l, hl_mem, hl_gt⟩ := hinf.exists_gt N
  have hl_pos := hidx l
  rw [show idx l = i₀ from hl_mem, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_add] at hl_pos
  have hdiv : (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hl_gt.le 1)
  have hsq : 0 < x i₀ * x i₀ := mul_self_pos.mpr hx0
  have hmul : x i₀ * (1 / ((l : ℝ) + 1) * x i₀) < -(x i₀ * (A *ᵥ x) i₀) := by
    calc x i₀ * (1 / ((l : ℝ) + 1) * x i₀) = (1 / ((l : ℝ) + 1)) * (x i₀ * x i₀) := by ring
      _ ≤ (1 / ((N : ℝ) + 1)) * (x i₀ * x i₀) := mul_le_mul_of_nonneg_right hdiv hsq.le
      _ < (-(x i₀ * (A *ᵥ x) i₀) / x i₀ ^ 2) * (x i₀ * x i₀) := mul_lt_mul_of_pos_right hN hsq
      _ = -(x i₀ * (A *ᵥ x) i₀) := by rw [sq, div_mul_cancel₀ _ hsq.ne']
  linarith

/-- **Choudhury–Kannan–Khare theorem for `TN_k`**: a real `m × n` matrix is totally nonnegative of
order `k` if and only if every `r × r` submatrix (`1 ≤ r ≤ k`) has non-strict sign non-reversal on
`Set.univ`, if and only if every `r × r` submatrix (`1 ≤ r ≤ k`) has non-strict sign non-reversal
on `altSignOrthant r`. -/
theorem isTotallyNonnegOfOrder_tfae_nonStrictSignNonReversal {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    List.TFAE [
      A.IsTotallyNonnegOfOrder k,
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
        StrictMono rows → StrictMono cols →
          (A.submatrix rows cols).HasNonStrictSignNonReversalOn Set.univ,
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
        StrictMono rows → StrictMono cols →
          (A.submatrix rows cols).HasNonStrictSignNonReversalOn (altSignOrthant r)
    ] := by
  tfae_have 1 → 2 := fun hA r _ hrk rows cols hrows hcols ↦
    hasNonStrictSignNonReversalOn_univ_of_principalMinor_nonneg fun s ↦ by
      rw [principalMinor_eq_det_submatrix_orderEmbOfFin (A.submatrix rows cols) s rfl,
        submatrix_submatrix]
      exact hA (le_trans (by simpa using s.card_le_univ) hrk)
        (hrows.comp (s.orderEmbOfFin rfl).strictMono)
        (hcols.comp (s.orderEmbOfFin rfl).strictMono)
  tfae_have 2 → 3 := fun h _ hr1 hrk _ _ hrows hcols ↦
    (h hr1 hrk hrows hcols).mono (Set.subset_univ _)
  tfae_have 3 → 1 := fun h ↦ by
    have hrec : ∀ t : ℕ, t ≤ k → A.IsTotallyNonnegOfOrder t := by
      intro t; induction t with
      | zero =>
        intro _ j hj _ _ _ _; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst hj0
        simp [det_isEmpty]
      | succ s ih =>
        intro hsk j hjs rows cols hrows hcols
        rcases lt_or_eq_of_le hjs with hlt | rfl
        · exact ih (Nat.le_of_succ_le hsk) (Nat.lt_succ_iff.mp hlt) hrows hcols
        · let B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := A.submatrix rows cols
          have hB_t := (ih (Nat.le_of_succ_le hsk)).submatrix hrows hcols
          by_contra hneg; push Not at hneg
          let S (i : Fin (s + 1)) : ℝ :=
            ∑ j : Fin (s + 1), (B.submatrix j.succAbove i.succAbove).det
          have hnn (i j : Fin (s + 1)) : 0 ≤ (B.submatrix j.succAbove i.succAbove).det :=
            hB_t le_rfl (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove i)
          have hS_pos (i : Fin (s + 1)) : 0 < S i := by
            refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hnn i j) (fun hS0 ↦ ?_)
            have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn i j).mp hS0.symm
            have hrow0 (j : Fin (s + 1)) : B.adjugate i j = 0 := by
              rw [adjugate_fin_succ_eq_det_submatrix, hall0 j (Finset.mem_univ j), mul_zero]
            rw [← show (B.adjugate * B) i i = B.det by
              rw [adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one],
              Matrix.mul_apply] at hneg
            exact hneg.ne (Finset.sum_eq_zero fun j _ ↦ by rw [hrow0 j, zero_mul])
          let d : Fin (s + 1) → ℝ := fun j ↦ (-1 : ℝ) ^ j.val
          let z : Fin (s + 1) → ℝ := B.adjugate *ᵥ d
          have hz_eq : z = fun i ↦ (-1 : ℝ) ^ i.val * S i := by
            ext i; simp only [z, mulVec, dotProduct, d, S, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [adjugate_fin_succ_eq_det_submatrix, show (-1 : ℝ) ^ (j.val + i.val) *
                (B.submatrix j.succAbove i.succAbove).det * (-1 : ℝ) ^ j.val =
                ((-1 : ℝ) ^ i.val * ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val)) *
                  (B.submatrix j.succAbove i.succAbove).det by
                  rw [add_comm j.val i.val, pow_add]; ring,
              neg_one_pow_mul_self, mul_one]
          have hz_mem : z ∈ altSignOrthant (s + 1) :=
            hz_eq ▸ mem_altSignOrthant_of_neg_one_pow_mul hS_pos
          obtain ⟨i, _, hi_nn⟩ := h (Nat.succ_pos s) hsk hrows hcols z hz_mem
            (mem_altSignOrthant_ne_zero hz_mem)
          rw [show z i * (B *ᵥ z) i =
                ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) * (S i * B.det) by
              have hBz : B *ᵥ z = B.det • d := by
                rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
              rw [hBz, Pi.smul_apply, smul_eq_mul, hz_eq]; dsimp only [d]; ring,
            neg_one_pow_mul_self, one_mul] at hi_nn
          exact (not_lt_of_ge hi_nn) (mul_neg_of_pos_of_neg (hS_pos i) hneg)
    exact hrec k le_rfl
  tfae_finish

end SignNonReversalTN

/-! ### 4. Koteljanskii's inequality and Karlin's (1968) lemma -/

section KoteljanskiiAndKarlin

/-- For a square totally positive matrix `A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ`,
`A.det ≤ A 0 0 * (A.submatrix Fin.succ Fin.succ).det`. -/
theorem IsTotallyPositive.det_le_topLeft_mul_det_succ {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsTotallyPositive) :
    A.det ≤ A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  induction n with
  | zero => rw [det_fin_one, det_isEmpty, mul_one]
  | succ m ih =>
    have hTR_pos : 0 < (A.submatrix (Fin.last (m + 1)).succAbove
        (0 : Fin (m + 2)).succAbove).det :=
      hA (Fin.strictMono_succAbove _) (Fin.strictMono_succAbove _)
    have hBL_pos : 0 < (A.submatrix (0 : Fin (m + 2)).succAbove
        (Fin.last (m + 1)).succAbove).det :=
      hA (Fin.strictMono_succAbove _) (Fin.strictMono_succAbove _)
    let Alast := A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove
    have hle_DJ : (interiorCore A).det * A.det ≤
        Alast.det * (A.submatrix Fin.succ Fin.succ).det := by
      rw [← show A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove =
          A.submatrix Fin.succ Fin.succ by ext i j; simp, Matrix.det_interiorCore_mul_det]
      linarith [mul_pos hTR_pos hBL_pos]
    have hIH := ih (A := Alast)
      (hA.submatrix (Fin.strictMono_succAbove _) (Fin.strictMono_succAbove _))
    rw [show Alast 0 0 = A 0 0 by simp [Alast, Fin.succAbove_last],
      show Alast.submatrix Fin.succ Fin.succ = interiorCore A by
        ext i j; simp only [Alast, submatrix_apply, interiorCore_apply, Fin.succAbove_last,
          Fin.succ_castSucc]] at hIH
    have hsucc_pos : 0 < (A.submatrix Fin.succ Fin.succ).det :=
      hA Fin.strictMono_succ Fin.strictMono_succ
    have hcore_pos : 0 < (interiorCore A).det :=
      hA (Fin.strictMono_succ.comp Fin.strictMono_castSucc)
        (Fin.strictMono_succ.comp Fin.strictMono_castSucc)
    exact le_of_mul_le_mul_left (calc (interiorCore A).det * A.det
      _ ≤ Alast.det * (A.submatrix Fin.succ Fin.succ).det := hle_DJ
      _ ≤ (A 0 0 * (interiorCore A).det) * (A.submatrix Fin.succ Fin.succ).det :=
        mul_le_mul_of_nonneg_right hIH hsucc_pos.le
      _ = (interiorCore A).det * (A 0 0 * (A.submatrix Fin.succ Fin.succ).det) := by ring) hcore_pos

/-- The `(0, 0)`-pivot Schur complement of `A : Matrix (Fin (n + 1)) (Fin (n + 1)) R` with
`(i, j)`-entry `A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0`. -/
def schurComplementZero {n : ℕ} {R : Type*} [Field R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

theorem schurComplementZero_def {n : ℕ} {R : Type*} [Field R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.schurComplementZero =
      Matrix.of fun i j ↦ A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0 := rfl

@[simp, grind =]
theorem schurComplementZero_apply {n : ℕ} {R : Type*} [Field R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin n) :
    A.schurComplementZero i j = A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0 := rfl

/-- Schur determinant factorization around the `(0, 0)` pivot over a field: when `A 0 0 ≠ 0`,
`A.det = A 0 0 * A.schurComplementZero.det`. -/
theorem det_eq_topLeft_mul_det_schurComplementZero {n : ℕ} {R : Type*} [Field R]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h0 : A 0 0 ≠ 0) :
    A.det = A 0 0 * A.schurComplementZero.det := by
  let B := borderedMinor (of fun (_ _ : Fin 1) ↦ A 0 0) (of fun (_ : Fin 1) j ↦ A 0 j.succ)
    (of fun i (_ : Fin 1) ↦ A i.succ 0) (of fun i j : Fin n ↦ A i.succ j.succ)
  have hB_smul : B = A 0 0 • A.schurComplementZero := by
    ext i j
    simp only [B, borderedMinor_one_apply, of_apply, Matrix.smul_apply, smul_eq_mul,
      schurComplementZero_apply]
    field_simp [h0]
  have hchio := mul_det_borderedMinor_corner A
  change A 0 0 * B.det = A 0 0 ^ n * A.det at hchio
  rw [hB_smul, det_smul, Fintype.card_fin] at hchio
  exact mul_left_cancel₀ (pow_ne_zero n h0) (by linear_combination -hchio)

private lemma strictMono_cons_zero_succ {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    StrictMono (Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ f)) := fun a b hab ↦ by
  cases a using Fin.cases with
  | zero => cases b using Fin.cases with
    | zero => exact (lt_irrefl 0 hab).elim
    | succ _ => simp [Fin.succ_pos]
  | succ _ => cases b using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hab).elim
    | succ _ => exact Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp hab))

private lemma schurComplementZero_submatrix_cons {n k : ℕ} {R : Type*} [Field R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (rows cols : Fin k → Fin n) :
    (A.submatrix (Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ rows))
        (Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ cols))).schurComplementZero =
      A.schurComplementZero.submatrix rows cols := by ext i j; simp

/-- For a square totally positive matrix `A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ`, the
`(0, 0)`-pivot Schur complement `S = A.schurComplementZero` is totally positive, satisfies
`A.det = A 0 0 * S.det`, and has
`S.principalMinor J ≤ (A.submatrix Fin.succ Fin.succ).principalMinor J` for every
`J : Finset (Fin n)`. -/
theorem IsTotallyPositive.schurComplement_zero_isTotallyPositive {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsTotallyPositive) :
    A.schurComplementZero.IsTotallyPositive ∧
      A.det = A 0 0 * A.schurComplementZero.det ∧
      ∀ J : Finset (Fin n),
        A.schurComplementZero.principalMinor J ≤
          (A.submatrix Fin.succ Fin.succ).principalMinor J := by
  have hA00 : 0 < A 0 0 := hA.entry_pos 0 0
  have hTP : A.schurComplementZero.IsTotallyPositive := fun k rows cols hrows hcols ↦ by
    let rows' := Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ rows)
    let cols' := Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ cols)
    have hdet := det_eq_topLeft_mul_det_schurComplementZero (A := A.submatrix rows' cols')
      (by simpa [rows', cols'] using hA00.ne')
    rw [schurComplementZero_submatrix_cons,
      show (A.submatrix rows' cols') 0 0 = A 0 0 by simp [rows', cols']] at hdet
    exact pos_of_mul_pos_right (hdet ▸ (hA.submatrix (strictMono_cons_zero_succ hrows)
      (strictMono_cons_zero_succ hcols)).det_pos) hA00.le
  refine ⟨hTP, det_eq_topLeft_mul_det_schurComplementZero hA00.ne', fun J ↦ ?_⟩
  let e := J.orderEmbOfFin rfl
  let e' := Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ e)
  have hle := (hA.submatrix (strictMono_cons_zero_succ e.strictMono)
    (strictMono_cons_zero_succ e.strictMono)).det_le_topLeft_mul_det_succ
  have hdetB := det_eq_topLeft_mul_det_schurComplementZero (A := A.submatrix e' e')
    (by simpa [e'] using hA00.ne')
  rw [schurComplementZero_submatrix_cons] at hdetB
  rw [hdetB, show (A.submatrix e' e') 0 0 = A 0 0 by simp [e'],
    show (A.submatrix e' e').submatrix Fin.succ Fin.succ =
      (A.submatrix Fin.succ Fin.succ).submatrix e e by ext i j; simp [e'],
    ← principalMinor_eq_det_submatrix_orderEmbOfFin A.schurComplementZero J rfl,
    ← principalMinor_eq_det_submatrix_orderEmbOfFin (A.submatrix Fin.succ Fin.succ) J rfl] at hle
  exact le_of_mul_le_mul_left hle hA00

/-- **Koteljanskii's inequality (TP case)**: for every square totally positive matrix
`A : Matrix (Fin n) (Fin n) ℝ` and every index subset `s : Finset (Fin n)`,
`A.det ≤ A.principalMinor s * A.principalMinor sᶜ`. -/
theorem IsTotallyPositive.det_le_principalMinor_mul_compl {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyPositive) (s : Finset (Fin n)) :
    A.det ≤ A.principalMinor s * A.principalMinor sᶜ := by
  induction n with
  | zero => have hs : s = ∅ := Subsingleton.elim s ∅; subst hs; simp [det_isEmpty]
  | succ m ih =>
    suffices h0 : ∀ t : Finset (Fin (m + 1)), (0 : Fin (m + 1)) ∈ t →
        A.det ≤ A.principalMinor t * A.principalMinor tᶜ by
      by_cases ht : (0 : Fin (m + 1)) ∈ s
      · exact h0 s ht
      · have hsc := h0 sᶜ (Finset.mem_compl.mpr ht); rwa [compl_compl, mul_comm] at hsc
    intro t ht0
    let J : Finset (Fin m) := t.preimage Fin.succ (Fin.succ_injective m).injOn
    let e := J.orderEmbOfFin rfl
    let e' := Fin.cons (α := fun _ ↦ Fin (m + 1)) 0 (Fin.succ ∘ e)
    let φ : Fin (J.card + 1) ≃ t := Equiv.ofBijective
      (fun i ↦ ⟨e' i, by cases i using Fin.cases with
        | zero => simpa [e'] using ht0
        | succ j =>
          have hj : e j ∈ J := Finset.orderEmbOfFin_mem J rfl j; simpa [e', J] using hj⟩)
      ⟨fun _ _ h ↦ (strictMono_cons_zero_succ e.strictMono).injective (Subtype.ext_iff.mp h),
       fun ⟨x, hx⟩ ↦ by cases x using Fin.cases with
        | zero => exact ⟨0, Subtype.ext (by simp [e'])⟩
        | succ y =>
          let j := (J.orderIsoOfFin rfl).symm ⟨y, Finset.mem_preimage.mpr hx⟩
          exact ⟨j.succ, Subtype.ext (by simp [e', show e j = y from congrArg Subtype.val
            ((J.orderIsoOfFin rfl).apply_symm_apply ⟨y, Finset.mem_preimage.mpr hx⟩)])⟩⟩
    have hpm_t : A.principalMinor t = A 0 0 * A.schurComplementZero.principalMinor J := by
      rw [show A.principalMinor t = (A.submatrix e' e').det by
            rw [principalMinor_def, ← det_submatrix_equiv_self φ
              (A.submatrix (Subtype.val : t → Fin (m + 1)) Subtype.val), submatrix_submatrix]; rfl,
        det_eq_topLeft_mul_det_schurComplementZero (A := A.submatrix e' e')
          (by simpa [e'] using (hA.entry_pos 0 0).ne'), schurComplementZero_submatrix_cons,
        ← principalMinor_eq_det_submatrix_orderEmbOfFin A.schurComplementZero J rfl]; simp [e']
    have hpm_tc : A.principalMinor tᶜ = (A.submatrix Fin.succ Fin.succ).principalMinor Jᶜ := by
      rw [show tᶜ = Jᶜ.map ⟨Fin.succ, Fin.succ_injective m⟩ by
        ext x; cases x using Fin.cases <;> simp [J, ht0],
        ← principalMinor_submatrix A ⟨Fin.succ, Fin.succ_injective m⟩ Jᶜ]; rfl
    obtain ⟨hS_TP, hdet_eq, hS_pm⟩ := hA.schurComplement_zero_isTotallyPositive
    have hSJ_pos : 0 < A.schurComplementZero.principalMinor J := by
      rw [principalMinor_eq_det_submatrix_orderEmbOfFin A.schurComplementZero J rfl]
      exact hS_TP e.strictMono e.strictMono
    calc A.det = A 0 0 * A.schurComplementZero.det := hdet_eq
      _ ≤ A 0 0 * (A.schurComplementZero.principalMinor J *
            A.schurComplementZero.principalMinor Jᶜ) :=
        mul_le_mul_of_nonneg_left (ih hS_TP J) (hA.entry_pos 0 0).le
      _ = A.principalMinor t * A.schurComplementZero.principalMinor Jᶜ := by rw [hpm_t]; ring
      _ ≤ A.principalMinor t * (A.submatrix Fin.succ Fin.succ).principalMinor Jᶜ :=
        mul_le_mul_of_nonneg_left (hS_pm Jᶜ) (hpm_t ▸ (mul_pos (hA.entry_pos 0 0) hSJ_pos).le)
      _ = A.principalMinor t * A.principalMinor tᶜ := by rw [hpm_tc]

/-- **Koteljanskii's inequality (TN case)**: for every square totally nonnegative matrix
`A : Matrix (Fin n) (Fin n) ℝ` and every index subset `s : Finset (Fin n)`,
`A.det ≤ A.principalMinor s * A.principalMinor sᶜ`. -/
theorem IsTotallyNonneg.det_le_principalMinor_mul_compl {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (s : Finset (Fin n)) :
    A.det ≤ A.principalMinor s * A.principalMinor sᶜ := by
  have hSR : A.IsSignRegularWith 1 := (isSignRegularWith_one_iff_isTotallyNonnegRect A).mpr
    ((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hA)
  obtain ⟨B, hB_ssr, hB_tend⟩ := exists_tendsto_isStrictlySignRegularWith hSR
  have hcont_pm (t : Finset (Fin n)) :
      Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.principalMinor t := by
    simp only [principalMinor_def]
    exact (continuous_id.matrix_submatrix Subtype.val Subtype.val).matrix_det
  exact le_of_tendsto_of_tendsto' ((continuous_id.matrix_det.tendsto A).comp hB_tend)
    ((((hcont_pm s).tendsto A).mul ((hcont_pm sᶜ).tendsto A)).comp hB_tend) fun k ↦
      ((isStrictlySignRegularWith_one_iff_isTotallyPositive (B k)).mp
        (hB_ssr k)).det_le_principalMinor_mul_compl s

/-- **Karlin's lemma**: every nonsingular square totally nonnegative real matrix is a P-matrix. -/
theorem IsTotallyNonneg.isPMatrix_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) : A.IsPMatrix := by
  have hdet_pos : 0 < A.det := lt_of_le_of_ne
    (by simpa [submatrix_id_id] using hA strictMono_id strictMono_id) hdet.symm
  intro s _
  have hpm_nn : 0 ≤ A.principalMinor s := by
    rw [principalMinor_eq_det_submatrix_orderEmbOfFin A s rfl]
    exact hA (s.orderEmbOfFin rfl).strictMono (s.orderEmbOfFin rfl).strictMono
  have hkot := hA.det_le_principalMinor_mul_compl s
  refine lt_of_le_of_ne hpm_nn fun h0 ↦ ?_; rw [← h0, zero_mul] at hkot; linarith

/-- Every nonempty principal minor of a nonsingular square totally nonnegative real matrix is
strictly positive. -/
theorem IsTotallyNonneg.principalMinor_pos_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) {s : Finset (Fin n)} (hs : s.Nonempty) :
    0 < A.principalMinor s := (hA.isPMatrix_of_det_ne_zero hdet).principalMinor_pos hs

end KoteljanskiiAndKarlin

/-! ### 5. Concrete `Fin 2` and `Fin 3` witnesses -/

section Witnesses

private def finThreeMat (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i.val, j.val with
  | 0, 0 => a₀₀ | 0, 1 => a₀₁ | 0, 2 => a₀₂ | 1, 0 => a₁₀ | 1, 1 => a₁₁
  | 1, 2 => a₁₂ | 2, 0 => a₂₀ | 2, 1 => a₂₁ | _, _ => a₂₂

private lemma strictMono_fin_two_eq_id {f : Fin 2 → Fin 2} (hf : StrictMono f) : f = id := by
  have hlt : (f 0).val < (f 1).val := hf (by decide)
  ext i; fin_cases i <;> simp <;> omega

private lemma isTotallyNonneg_finTwo_of (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : ∀ i j, 0 ≤ A i j) (h2 : 0 ≤ A.det) : A.IsTotallyNonneg := fun k rows cols hr hc ↦ by
  have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective rows hr.injective
  interval_cases k
  · simp [det_isEmpty]
  · rw [det_fin_one]; exact h1 _ _
  · rw [strictMono_fin_two_eq_id hr, strictMono_fin_two_eq_id hc, submatrix_id_id]; exact h2

private lemma isTotallyPositiveOfOrder_two_finThree_of (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h1 : ∀ i j, 0 < A i j)
    (h2 : ∀ i j : Fin 2, 0 < A i.castSucc j.castSucc * A i.succ j.succ -
      A i.castSucc j.succ * A i.succ j.castSucc) : A.IsTotallyPositiveOfOrder 2 := by
  rw [isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
  intro k hk i₀ j₀ hi hj; interval_cases k
  · simp [contiguousSubmatrix_def, det_isEmpty]
  · rw [contiguousSubmatrix_def, det_fin_one]; exact h1 _ _
  · rw [contiguousSubmatrix_def, det_fin_two]
    have hi2 : i₀ < 2 := by omega
    have hj2 : j₀ < 2 := by omega
    simpa [Fin.castSucc, Fin.succ] using h2 ⟨i₀, hi2⟩ ⟨j₀, hj2⟩

private lemma principalMinor_pair {ι R : Type*} [LinearOrder ι] [CommRing R]
    (A : Matrix ι ι R) {a b : ι} (hab : a < b) :
    A.principalMinor {a, b} = A a a * A b b - A a b * A b a := by
  have hcard : ({a, b} : Finset ι).card = 2 := Finset.card_pair hab.ne
  let f : Fin 2 → ι := fun i ↦ if i = 0 then a else b
  have hsub : ⇑(({a, b} : Finset ι).orderEmbOfFin hcard) = f :=
    (Finset.orderEmbOfFin_unique hcard (fun i ↦ by fin_cases i <;> simp [f])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f])).symm
  rw [principalMinor_eq_det_submatrix_orderEmbOfFin A {a, b} hcard, hsub, det_fin_two]; simp [f]

private lemma finTwo_alt_mem :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1) ∈ altSignOrthant 2 :=
  ⟨fun i ↦ by fin_cases i <;> norm_num, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma finThree_alt_mem_of {a b c : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 < c) :
    (fun i : Fin 3 ↦ match i.val with | 0 => a | 1 => b | _ => c) ∈ altSignOrthant 3 :=
  ⟨fun i ↦ by fin_cases i <;> simp [ha.ne', hb.ne, hc.ne'], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos]⟩

private lemma isTotallyPositive_finTwo_of (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : ∀ i j, 0 < A i j) (h2 : 0 < A.det) : A.IsTotallyPositive := by
  rw [isTotallyPositive_iff_hasPosContiguousMinors]; intro k i₀ j₀ hi hj
  have hk : k ≤ 2 := by omega
  interval_cases k
  · simp [contiguousSubmatrix_def, det_isEmpty]
  · rw [contiguousSubmatrix_def, det_fin_one]; exact h1 _ _
  · have hi0 : i₀ = 0 := by omega
    have hj0 : j₀ = 0 := by omega
    subst hi0 hj0; rwa [show A.contiguousSubmatrix 2 hi hj = A by ext a b; simp]

/-- Positive `Fin 2` witness for `HasSignNonReversalOn`: `[[3, 1], [2, 2]]` is asymmetric and
totally positive, hence satisfies strict sign non-reversal on `Set.univ`. -/
theorem exists_isTotallyPositive_hasSignNonReversalOn_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsTotallyPositive ∧ A.HasSignNonReversalOn Set.univ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with | 0, 0 => 3 | 0, 1 => 1 | 1, 0 => 2 | _, _ => 2
  have hTP := isTotallyPositive_finTwo_of A
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]) (by rw [det_fin_two]; norm_num [A])
  exact ⟨A, hTP, (isPMatrix_iff_hasSignNonReversalOn_univ A).mp hTP.isPMatrix⟩

/-- Separation witness on `Fin 2`: the all-ones matrix is totally nonnegative (hence satisfies
`HasNonStrictSignNonReversalOn Set.univ`) yet fails `HasSignNonReversalOn (altSignOrthant 2)`. -/
theorem exists_isTotallyNonneg_not_hasSignNonReversalOn_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsTotallyNonneg ∧ A.HasNonStrictSignNonReversalOn Set.univ ∧
      ¬ A.HasSignNonReversalOn (altSignOrthant 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hTN := isTotallyNonneg_finTwo_of A
    (fun _ _ ↦ by norm_num [A]) (by rw [det_fin_two]; norm_num [A])
  have hns : A.HasNonStrictSignNonReversalOn Set.univ := by
    have hns2 : ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ 2 → ∀ ⦃rows cols : Fin r → Fin 2⦄, StrictMono rows →
        StrictMono cols → (A.submatrix rows cols).HasNonStrictSignNonReversalOn Set.univ :=
      ((isTotallyNonnegOfOrder_tfae_nonStrictSignNonReversal 2 A).out 1 2).mp
        (((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hTN).ofOrder 2)
    simpa [submatrix_id_id] using hns2 (by decide) le_rfl strictMono_id strictMono_id
  refine ⟨A, hTN, hns, fun hsnr ↦ ?_⟩
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  obtain ⟨i, hi⟩ := hsnr x finTwo_alt_mem (fun h0 ↦ by simpa [x] using congrFun h0 0)
  rw [show (A *ᵥ x) i = 0 by fin_cases i <;> simp [A, x, mulVec, dotProduct, Fin.sum_univ_two],
    mul_zero] at hi
  exact lt_irrefl 0 hi

/-- Negative witness on `Fin 2`: `[[1, 2], [2, 1]]` fails
`HasNonStrictSignNonReversalOn (altSignOrthant 2)` and is not totally nonnegative. -/
theorem exists_not_hasNonStrictSignNonReversalOn_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ A.HasNonStrictSignNonReversalOn (altSignOrthant 2) ∧ ¬ A.IsTotallyNonneg := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  refine ⟨A, fun hns ↦ ?_, fun hTN ↦ ?_⟩
  · let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    obtain ⟨i, _, hi⟩ := hns x finTwo_alt_mem (fun h0 ↦ by simpa [x] using congrFun h0 0)
    fin_cases i <;> simp [A, x, mulVec, dotProduct, Fin.sum_univ_two] at hi
  · have hdet := hTN (rows := id) (cols := id) strictMono_id strictMono_id
    rw [submatrix_id_id, det_fin_two] at hdet; norm_num [A] at hdet

/-- Order-separation witness on `Fin 3` for `TP_2` vs `TP_3`: `[[3, 2, 1], [2, 2, 2], [1, 2, 3]]`
satisfies order-2 strict sign non-reversal on `Set.univ` yet fails
`HasSignNonReversalOn (altSignOrthant 3)`. -/
theorem exists_isTotallyPositiveOfOrder_two_not_hasSignNonReversalOn_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsTotallyPositiveOfOrder 2 ∧
      (∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ 2 → ∀ ⦃rows cols : Fin r → Fin 3⦄, StrictMono rows →
        StrictMono cols → (A.submatrix rows cols).HasSignNonReversalOn Set.univ) ∧
      ¬ A.HasSignNonReversalOn (altSignOrthant 3) := by
  let A := finThreeMat 3 2 1 2 2 2 1 2 3
  have hTP2 := isTotallyPositiveOfOrder_two_finThree_of A
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A, finThreeMat])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A, finThreeMat])
  refine ⟨A, hTP2, ((isTotallyPositiveOfOrder_tfae_signNonReversal 2 A).out 1 2).mp hTP2,
    fun hsnr3 ↦ ?_⟩
  let x : Fin 3 → ℝ := fun i ↦ match i.val with | 0 => 1 | 1 => -2 | _ => 1
  obtain ⟨i, hi⟩ := hsnr3 x (finThree_alt_mem_of (by norm_num) (by norm_num) (by norm_num))
    (fun h0 ↦ by simpa [x] using congrFun h0 0)
  rw [show (A *ᵥ x) i = 0 by fin_cases i <;> simp [A, finThreeMat, x, mulVec, dotProduct,
    Fin.sum_univ_three] <;> norm_num, mul_zero] at hi
  exact lt_irrefl 0 hi

/-- Order-separation witness on `Fin 3` for `TN_2` vs `TN_3`: `[[6, 4, 2], [4, 4, 4], [2, 4, 5]]`
is `TP_2` (hence `TN_2`) yet has determinant `-8 < 0` and fails
`HasNonStrictSignNonReversalOn (altSignOrthant 3)`. -/
theorem exists_isTotallyPositiveOfOrder_two_not_hasNonStrictSignNonReversalOn_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsTotallyPositiveOfOrder 2 ∧ A.IsTotallyNonnegOfOrder 2 ∧
      ¬ A.HasNonStrictSignNonReversalOn (altSignOrthant 3) := by
  let A := finThreeMat 6 4 2 4 4 4 2 4 5
  have hTP2 := isTotallyPositiveOfOrder_two_finThree_of A
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A, finThreeMat])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A, finThreeMat])
  refine ⟨A, hTP2, hTP2.isTotallyNonnegOfOrder, fun hns ↦ ?_⟩
  let x : Fin 3 → ℝ := fun i ↦ match i.val with | 0 => 12 | 1 => -27 | _ => 16
  obtain ⟨i, _, hi⟩ := hns x (finThree_alt_mem_of (by norm_num) (by norm_num) (by norm_num))
    (fun h0 ↦ by simpa [x] using congrFun h0 0)
  fin_cases i <;> simp [A, finThreeMat, x, mulVec, dotProduct, Fin.sum_univ_three] at hi <;>
    norm_num at hi

/-- Active positive `Fin 3` witness for Koteljanskii's inequality: `[[4, 2, 1], [2, 2, 2],
[1, 2, 4]]` is totally positive and satisfies
`A.det < A.principalMinor {0, 2} * A.principalMinor {0, 2}ᶜ`. -/
theorem exists_koteljanskii_strict_finThree :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (s : Finset (Fin 3)),
      A.IsTotallyPositive ∧ A.det < A.principalMinor s * A.principalMinor sᶜ := by
  let A := finThreeMat 4 2 1 2 2 2 1 2 4
  have hTP2 := isTotallyPositiveOfOrder_two_finThree_of A
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A, finThreeMat])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A, finThreeMat])
  have hdet : A.det = 6 := by rw [det_fin_three]; norm_num [A, finThreeMat]
  have hTP : A.IsTotallyPositive := by
    rw [isTotallyPositive_iff_hasPosContiguousMinors]; intro k i₀ j₀ hi hj
    rcases Nat.lt_or_eq_of_le (show k ≤ 3 by omega) with hlt | rfl
    · exact (isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder 2 A).mp hTP2
        (Nat.lt_succ_iff.mp hlt) hi hj
    · have hi0 : i₀ = 0 := by omega
      have hj0 : j₀ = 0 := by omega
      subst hi0 hj0; rw [show A.contiguousSubmatrix 3 hi hj = A by ext a b; simp, hdet]; norm_num
  refine ⟨A, ({0, 2} : Finset (Fin 3)), hTP, ?_⟩
  rw [hdet, principalMinor_pair A (by decide : (0 : Fin 3) < 2),
    show ({0, 2} : Finset (Fin 3))ᶜ = {1} by decide, principalMinor_singleton]
  norm_num [A, finThreeMat]

/-- Negative / sharpness `Fin 3` witness for Koteljanskii's inequality: the cyclic permutation
matrix is entrywise nonnegative yet violates Koteljanskii's inequality (`1 > 0 * 0`) and is
therefore not totally nonnegative. -/
theorem exists_nonneg_not_koteljanskii_finThree :
    ∃ (B : Matrix (Fin 3) (Fin 3) ℝ) (s : Finset (Fin 3)), (∀ i j, 0 ≤ B i j) ∧
      B.principalMinor s * B.principalMinor sᶜ < B.det ∧ ¬ B.IsTotallyNonneg := by
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i.val + 1) % 3 = j.val then 1 else 0
  have hdet : B.det = 1 := by rw [det_fin_three]; norm_num [B]
  have hpm0 : B.principalMinor ({0} : Finset (Fin 3)) = 0 := by
    rw [principalMinor_singleton]; norm_num [B]
  have hcomp : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  have hpm12 : B.principalMinor ({1, 2} : Finset (Fin 3)) = 0 := by
    rw [principalMinor_pair B (by decide : (1 : Fin 3) < 2)]; norm_num [B]
  refine ⟨B, {0}, fun i j ↦ by dsimp [B]; split_ifs <;> norm_num,
    by rw [hpm0, hcomp, hpm12, hdet]; norm_num, fun hTN ↦ ?_⟩
  have hkot := hTN.det_le_principalMinor_mul_compl {0}
  rw [hpm0, hcomp, hpm12, hdet] at hkot; norm_num at hkot

/-- Positive witness for Karlin's lemma on `Fin 2`: the upper-triangular unipotent matrix
`[[1, 1], [0, 1]]` is totally nonnegative (but not totally positive) with nonzero determinant, and
is therefore a P-matrix. -/
theorem exists_isTotallyNonneg_not_isTotallyPositive_isPMatrix_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsTotallyNonneg ∧ ¬ A.IsTotallyPositive ∧ A.det ≠ 0 ∧ A.IsPMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val ≤ j.val then 1 else 0
  have hTN := isTotallyNonneg_finTwo_of A
    (fun i j ↦ by dsimp [A]; split_ifs <;> norm_num) (by rw [det_fin_two]; norm_num [A])
  have hdet : A.det ≠ 0 := by rw [det_fin_two]; norm_num [A]
  exact ⟨A, hTN, fun hTP ↦ by have hpos := hTP.entry_pos 1 0; norm_num [A] at hpos,
    hdet, hTN.isPMatrix_of_det_ne_zero hdet⟩

/-- Sharpness witness for the `A.det ≠ 0` hypothesis in Karlin's lemma: the all-ones `2 × 2`
matrix is totally nonnegative with `det = 0`, and is not a P-matrix. -/
theorem exists_isTotallyNonneg_det_zero_not_isPMatrix_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsTotallyNonneg ∧ A.det = 0 ∧ ¬ A.IsPMatrix := by
  obtain ⟨A, hTN, _, hnot_snr⟩ := exists_isTotallyNonneg_not_hasSignNonReversalOn_finTwo
  have hdet : A.det = 0 := by
    by_contra hne; exact hnot_snr (((isPMatrix_iff_hasSignNonReversalOn_univ A).mp
      (hTN.isPMatrix_of_det_ne_zero hne)).mono (Set.subset_univ _))
  exact ⟨A, hTN, hdet, fun hP ↦ hP.det_ne_zero hdet⟩

/-- Sharpness witness for the `IsTotallyNonneg` hypothesis in Karlin's lemma: `[[1, 2], [2, 1]]`
has nonzero determinant `-3` and positive entries, yet fails both `IsTotallyNonneg` and
`IsPMatrix`. -/
theorem exists_det_ne_zero_not_isTotallyNonneg_not_isPMatrix_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 < A i j) ∧ A.det ≠ 0 ∧ ¬ A.IsTotallyNonneg ∧ ¬ A.IsPMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  have hdet : A.det = -3 := by rw [det_fin_two]; norm_num [A]
  exact ⟨A, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A], by rw [hdet]; norm_num,
    fun hTN ↦ by have h0 := hTN (rows := id) (cols := id) strictMono_id strictMono_id
                 rw [submatrix_id_id, hdet] at h0; norm_num at h0,
    fun hP ↦ by have h0 := hP.det_pos; rw [hdet] at h0; norm_num at h0⟩

end Witnesses

end Matrix
