module

public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.MatrixGcd
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.CoprimeErasure

/-!
# Integral Preimage Sublattices of Rational `2 × 2` Matrices

This module develops explicit integral lattice bases for planar linear congruences and rational
`2 × 2` matrix preimage sublattices `{v ∈ ℤ² | Q *ᵥ v ∈ ℤ²}`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.linearCongruenceBasis`: constructive `2 × 2` integer basis matrix for
  `{v ∈ ℤ² | a v₀ + b v₁ ∈ c ℤ}`.
* `PaperLib.Matrix.unitDetRowBasis`: unimodular `2 × 2` integer matrix whose first column is
  `(Int.gcdA x y, Int.gcdB x y)` and whose second column is `(-y, x)`.
* `PaperLib.Matrix.rankOneRowPrimitive`: primitive integer row direction of a rank-one `2 × 2`
  integer matrix.
* `PaperLib.Matrix.ratPreimageBasis`: constructive `2 × 2` integer basis matrix for
  `{v ∈ ℤ² | Q *ᵥ v ∈ ℤ²}` across all three rank regimes.

## Main results

* `PaperLib.Matrix.range_mulVec_eq_iff_exists_unimodular` and
  `PaperLib.Matrix.range_mulVec_eq_and_det_pos_iff`: `GL₂(ℤ)` and oriented `SL₂(ℤ)` uniqueness
  of integer basis matrices spanning a given full-rank sublattice of `ℤ²`.
* `PaperLib.Matrix.det_linearCongruenceBasis`,
  `PaperLib.Matrix.range_mulVec_linearCongruenceBasis`, and
  `PaperLib.Matrix.linearCongruenceBasis_eq_of_ne_zero`: determinant formula, column-lattice
  characterization, and off-diagonal factorization over `ℚ` when `b ≠ 0` for
  `PaperLib.Matrix.linearCongruenceBasis`.
* `PaperLib.Matrix.det_ratPreimageBasis`, `PaperLib.Matrix.range_mulVec_ratPreimageBasis`,
  `PaperLib.Matrix.natAbs_det_eq_of_range_mulVec_ratPreimage`, and
  `PaperLib.Matrix.det_eq_of_range_mulVec_ratPreimage`: determinant formula
  `q_Q² / gcd(q_Q, |det Q̃|)`, column-lattice characterization, and `GL₂(ℤ)`/`SL₂(ℤ)` uniqueness
  for `{v ∈ ℤ² | Q *ᵥ v ∈ ℤ²}` across all three rank regimes (`Q = 0`,
  `Q ≠ 0 ∧ (primPart Q).det = 0`, and `(primPart Q).det ≠ 0`).

## References

* H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer, 1993.
  DOI: `10.1007/978-3-662-02945-9`.
* Y. Kitaoka, *Arithmetic of Quadratic Forms*, Cambridge University Press, 1993.
  DOI: `10.1017/cbo9780511666155`.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Springer, 1999.
  DOI: `10.1007/978-1-4757-6568-7`.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer, 1973.
  DOI: `10.1007/978-3-662-41922-9`.
* Seungwon Jung, *Stop using Landau gauge for Tight-binding Models*, arXiv:2410.11909 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

private lemma ediv_gcd_eq {x y k : ℤ} (hg_pos : 0 < (Int.gcd x y : ℤ))
    (hk : x = (Int.gcd x y : ℤ) * k) : x / (Int.gcd x y : ℤ) = k := by
  conv_lhs => arg 1; rw [hk]
  exact Int.mul_ediv_cancel_left k hg_pos.ne'

private lemma ediv_gcd_eq_right {x y k : ℤ} (hg_pos : 0 < (Int.gcd x y : ℤ))
    (hk : y = (Int.gcd x y : ℤ) * k) : y / (Int.gcd x y : ℤ) = k := by
  conv_lhs => arg 1; rw [hk]
  exact Int.mul_ediv_cancel_left k hg_pos.ne'

private lemma int_gcd_pos_right (x : ℤ) {y : ℤ} (hy : 0 < y) : 0 < (Int.gcd x y : ℤ) :=
  Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦
    hy.ne' (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2))

private lemma int_gcd_pos_left {x : ℤ} (hx : 0 < x) (y : ℤ) : 0 < (Int.gcd x y : ℤ) :=
  Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦
    hx.ne' (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1))

private lemma row_gcd_coprime (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : intGcd M = 1) :
    Int.gcd (Int.gcd (M 0 0) (M 0 1) : ℤ) (Int.gcd (M 1 0) (M 1 1) : ℤ) = 1 := by
  have hdvd : Int.gcd (Int.gcd (M 0 0) (M 0 1) : ℤ) (Int.gcd (M 1 0) (M 1 1) : ℤ) ∣
      intGcd M := by
    rw [intGcd_def]
    refine Finset.dvd_gcd fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.natCast_dvd.mp (Int.gcd_dvd_left _ _))
        (Int.natCast_dvd.mp (Int.gcd_dvd_left (M 0 0) (M 0 1)))
    · exact dvd_trans (Int.natCast_dvd.mp (Int.gcd_dvd_left _ _))
        (Int.natCast_dvd.mp (Int.gcd_dvd_right (M 0 0) (M 0 1)))
    · exact dvd_trans (Int.natCast_dvd.mp (Int.gcd_dvd_right _ _))
        (Int.natCast_dvd.mp (Int.gcd_dvd_left (M 1 0) (M 1 1)))
    · exact dvd_trans (Int.natCast_dvd.mp (Int.gcd_dvd_right _ _))
        (Int.natCast_dvd.mp (Int.gcd_dvd_right (M 1 0) (M 1 1)))
  rw [hM, Nat.dvd_one] at hdvd
  exact hdvd

private lemma int_gcd_div_eq_one {x y : ℤ} (hxy : ¬ (x = 0 ∧ y = 0)) :
    Int.gcd (x / (Int.gcd x y : ℤ)) (y / (Int.gcd x y : ℤ)) = 1 := by
  have hg_pos_nat : 0 < Int.gcd x y := Nat.pos_of_ne_zero fun h ↦
    hxy ⟨Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1,
         Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2⟩
  have hg_pos : (0 : ℤ) < Int.gcd x y := Int.natCast_pos.mpr hg_pos_nat
  obtain ⟨x', hx'⟩ := Int.gcd_dvd_left x y
  obtain ⟨y', hy'⟩ := Int.gcd_dvd_right x y
  rw [ediv_gcd_eq hg_pos hx', ediv_gcd_eq_right hg_pos hy']
  have hmul : Int.gcd x y * Int.gcd x' y' = Int.gcd x y * 1 := by
    change Int.gcd x y * Nat.gcd x'.natAbs y'.natAbs = Int.gcd x y * 1
    rw [← Nat.gcd_mul_left, ← Int.natAbs_natCast (Int.gcd x y), ← Int.natAbs_mul, ← hx',
      ← Int.natAbs_mul, ← hy', mul_one]
    rfl
  exact Nat.mul_left_cancel hg_pos_nat hmul

private lemma int_dvd_of_dvd_mul_left_coprime {a b c : ℤ}
    (hab : Int.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have hnat : a.natAbs ∣ b.natAbs * c.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp (by simpa using h)
  have hdvd : (a.natAbs : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.Coprime.dvd_of_dvd_mul_left hab hnat)
  rcases Int.natAbs_eq a with ha | ha
  · rwa [ha]
  · rw [ha]
    exact neg_dvd.mpr hdvd

section UnimodularAction

/-- Two `2 × 2` integer matrices, where `T₀.det ≠ 0`, span the same column lattice iff they differ
on the right by a `GL₂(ℤ)` matrix (`|det M| = 1`). -/
theorem range_mulVec_eq_iff_exists_unimodular (T₀ T : Matrix (Fin 2) (Fin 2) ℤ)
    (hT₀ : T₀.det ≠ 0) :
    Set.range (fun u : Fin 2 → ℤ ↦ T *ᵥ u) = Set.range (fun u : Fin 2 → ℤ ↦ T₀ *ᵥ u) ↔
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ, |M.det| = 1 ∧ T = T₀ * M := by
  constructor
  · intro hrange
    have hcol : ∀ j : Fin 2, ∃ u : Fin 2 → ℤ, T₀ *ᵥ u = fun i ↦ T i j := by
      intro j
      have hmem : (fun i ↦ T i j) ∈ Set.range (fun u : Fin 2 → ℤ ↦ T *ᵥ u) := by
        refine ⟨fun k ↦ if k = j then 1 else 0, ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct]
      rw [hrange] at hmem
      exact hmem
    choose u hu using hcol
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ u j i
    have hTM : T = T₀ * M := by
      ext i j
      have hij := congr_fun (hu j) i
      simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij.symm
    have hcol0 : ∀ j : Fin 2, ∃ v : Fin 2 → ℤ, T *ᵥ v = fun i ↦ T₀ i j := by
      intro j
      have hmem : (fun i ↦ T₀ i j) ∈ Set.range (fun v : Fin 2 → ℤ ↦ T₀ *ᵥ v) := by
        refine ⟨fun k ↦ if k = j then 1 else 0, ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct]
      rw [← hrange] at hmem
      exact hmem
    choose v hv using hcol0
    let N : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ v j i
    have hTN : T₀ = T * N := by
      ext i j
      have hij := congr_fun (hv j) i
      simpa [N, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij.symm
    have hdet_eq : T₀.det = T₀.det * (M.det * N.det) := by
      calc
        T₀.det = (T * N).det := by rw [← hTN]
        _ = (T₀ * M * N).det := by rw [hTM]
        _ = T₀.det * (M.det * N.det) := by simp [Matrix.det_mul, mul_assoc]
    have hMN1 : M.det * N.det = 1 :=
      mul_left_cancel₀ hT₀ (by simpa using hdet_eq.symm)
    have habs : |M.det| = 1 := by
      rcases Int.isUnit_eq_one_or (isUnit_iff_exists_inv.mpr ⟨N.det, hMN1⟩) with h | h <;>
        simp [h]
    exact ⟨M, habs, hTM⟩
  · rintro ⟨M, habs, rfl⟩
    have hM1 : M.det = 1 ∨ M.det = -1 := (abs_eq zero_le_one).mp habs
    have hMsq : M.det * M.det = 1 := by
      rcases hM1 with h | h <;> simp [h]
    let Minv : Matrix (Fin 2) (Fin 2) ℤ := M.det • M.adjugate
    have hMinv : M * Minv = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hMsq, one_smul]
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨M *ᵥ u, ?_⟩
      dsimp only
      rw [Matrix.mulVec_mulVec]
    · rintro ⟨u, rfl⟩
      refine ⟨Minv *ᵥ u, ?_⟩
      dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hMinv, Matrix.mul_one]

/-- Oriented `SL₂(ℤ)` uniqueness when `0 < T₀.det` and `0 < T.det`. -/
theorem range_mulVec_eq_and_det_pos_iff (T₀ T : Matrix (Fin 2) (Fin 2) ℤ)
    (hT₀ : 0 < T₀.det) :
    (Set.range (fun u : Fin 2 → ℤ ↦ T *ᵥ u) = Set.range (fun u : Fin 2 → ℤ ↦ T₀ *ᵥ u) ∧
      0 < T.det) ↔
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧ T = T₀ * M := by
  constructor
  · rintro ⟨hrange, hT_pos⟩
    obtain ⟨M, habs, hTM⟩ := (range_mulVec_eq_iff_exists_unimodular T₀ T hT₀.ne').mp hrange
    have hM_pos : 0 < M.det := by
      rw [hTM, Matrix.det_mul] at hT_pos
      nlinarith
    have hM1 : M.det = 1 := by
      rcases (abs_eq zero_le_one).mp habs with h | h <;> omega
    exact ⟨M, hM1, hTM⟩
  · rintro ⟨M, hM1, rfl⟩
    refine ⟨(range_mulVec_eq_iff_exists_unimodular T₀ (T₀ * M) hT₀.ne').mpr
      ⟨M, by rw [hM1, abs_one], rfl⟩, ?_⟩
    rw [Matrix.det_mul, hM1, mul_one]
    exact hT₀

end UnimodularAction

section LinearCongruenceLattice

/-- Constructive `2 × 2` integer basis matrix for `{v ∈ ℤ² | a v₀ + b v₁ ∈ c ℤ}`. -/
def linearCongruenceBasis (a b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if a = 0 ∧ b = 0 then 1
  else
    let g₁ : ℤ := Int.gcd a b
    let g₂ : ℤ := Int.gcd g₁ c
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then Int.gcdA a b * (c / g₂) else -(b / g₁))
      else (if j = 0 then Int.gcdB a b * (c / g₂) else a / g₁)

lemma linearCongruenceBasis_def (a b c : ℤ) :
    linearCongruenceBasis a b c =
      if a = 0 ∧ b = 0 then 1
      else
        let g₁ : ℤ := Int.gcd a b
        let g₂ : ℤ := Int.gcd g₁ c
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then Int.gcdA a b * (c / g₂) else -(b / g₁))
          else (if j = 0 then Int.gcdB a b * (c / g₂) else a / g₁) := by
  rw [linearCongruenceBasis]

@[simp]
theorem linearCongruenceBasis_zero (c : ℤ) : linearCongruenceBasis 0 0 c = 1 := by
  simp [linearCongruenceBasis]

/-- Exact determinant formula `(linearCongruenceBasis a b c).det = c / gcd(gcd(a, b), c)` when
`(a, b) ≠ (0, 0)` (and `1` when `a = b = 0`). -/
theorem det_linearCongruenceBasis (a b c : ℤ) :
    (linearCongruenceBasis a b c).det =
      if a = 0 ∧ b = 0 then 1 else c / Int.gcd (Int.gcd a b) c := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    simp
  · simp only [linearCongruenceBasis, hab, ↓reduceIte, Matrix.det_fin_two, Matrix.of_apply,
      Fin.reduceEq]
    let g₁ : ℤ := Int.gcd a b
    let g₂ : ℤ := Int.gcd g₁ c
    have hg₁_pos : 0 < g₁ := Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦
      hab ⟨Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1,
           Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2⟩)
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
    have ha'_eq : a / g₁ = a' := ediv_gcd_eq hg₁_pos ha'
    have hb'_eq : b / g₁ = b' := ediv_gcd_eq_right hg₁_pos hb'
    have hbez : g₁ = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    have hbez' : a' * Int.gcdA a b + b' * Int.gcdB a b = 1 := by
      have hmul : g₁ * (a' * Int.gcdA a b + b' * Int.gcdB a b) = g₁ * 1 := by
        calc
          g₁ * (a' * Int.gcdA a b + b' * Int.gcdB a b) =
              (g₁ * a') * Int.gcdA a b + (g₁ * b') * Int.gcdB a b := by ring
          _ = a * Int.gcdA a b + b * Int.gcdB a b := by rw [← ha', ← hb']
          _ = g₁ := hbez.symm
          _ = g₁ * 1 := (mul_one g₁).symm
      exact mul_left_cancel₀ hg₁_pos.ne' hmul
    rw [ha'_eq, hb'_eq]
    calc
      Int.gcdA a b * (c / g₂) * a' - -b' * (Int.gcdB a b * (c / g₂)) =
          (a' * Int.gcdA a b + b' * Int.gcdB a b) * (c / g₂) := by ring
      _ = 1 * (c / g₂) := by rw [hbez']
      _ = c / g₂ := one_mul _

/-- The column lattice of `linearCongruenceBasis a b c` equals
`{v ∈ ℤ² | a v₀ + b v₁ ∈ c ℤ}`. -/
theorem range_mulVec_linearCongruenceBasis (a b c : ℤ) :
    Set.range (fun u : Fin 2 → ℤ ↦ linearCongruenceBasis a b c *ᵥ u) =
      {v : Fin 2 → ℤ | ∃ k : ℤ, a * v 0 + b * v 1 = c * k} := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    ext v
    simp
  · set T := linearCongruenceBasis a b c
    let g₁ : ℤ := Int.gcd a b
    let g₂ : ℤ := Int.gcd g₁ c
    have hg₁_pos : 0 < g₁ := Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦
      hab ⟨Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1,
           Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2⟩)
    have hg₂_pos : 0 < g₂ := int_gcd_pos_left hg₁_pos c
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
    obtain ⟨g₁', hg₁'⟩ := Int.gcd_dvd_left g₁ c
    obtain ⟨c', hc'⟩ := Int.gcd_dvd_right g₁ c
    have ha'_eq : a / g₁ = a' := ediv_gcd_eq hg₁_pos ha'
    have hb'_eq : b / g₁ = b' := ediv_gcd_eq_right hg₁_pos hb'
    have hg₁'_eq : g₁ / g₂ = g₁' := ediv_gcd_eq hg₂_pos hg₁'
    have hc'_eq : c / g₂ = c' := ediv_gcd_eq_right hg₂_pos hc'
    have hbez : g₁ = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    have hbez' : a' * Int.gcdA a b + b' * Int.gcdB a b = 1 := by
      have hmul : g₁ * (a' * Int.gcdA a b + b' * Int.gcdB a b) = g₁ * 1 := by
        calc
          g₁ * (a' * Int.gcdA a b + b' * Int.gcdB a b) =
              (g₁ * a') * Int.gcdA a b + (g₁ * b') * Int.gcdB a b := by ring
          _ = a * Int.gcdA a b + b * Int.gcdB a b := by rw [← ha', ← hb']
          _ = g₁ := hbez.symm
          _ = g₁ * 1 := (mul_one g₁).symm
      exact mul_left_cancel₀ hg₁_pos.ne' hmul
    have hg₁c'_cop : Int.gcd g₁' c' = 1 := by
      rw [← hg₁'_eq, ← hc'_eq]
      exact int_gcd_div_eq_one fun h ↦ hg₁_pos.ne' h.1
    have hT_entry : ∀ u : Fin 2 → ℤ,
        (T *ᵥ u) 0 = Int.gcdA a b * c' * u 0 - b' * u 1 ∧
        (T *ᵥ u) 1 = Int.gcdB a b * c' * u 0 + a' * u 1 := by
      intro u
      simp only [T, linearCongruenceBasis, hab, ↓reduceIte, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Fin.reduceEq]
      rw [ha'_eq, hb'_eq, hc'_eq]
      constructor <;> ring
    have ha_mul : g₁ * a' = a := ha'.symm
    have hb_mul : g₁ * b' = b := hb'.symm
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨h0, h1⟩ := hT_entry u
      refine ⟨g₁' * u 0, ?_⟩
      calc
        a * (T *ᵥ u) 0 + b * (T *ᵥ u) 1 =
            (g₁ * a') * (T *ᵥ u) 0 + (g₁ * b') * (T *ᵥ u) 1 := by rw [ha_mul, hb_mul]
        _ = g₁ * (a' * (Int.gcdA a b * c' * u 0 - b' * u 1) +
            b' * (Int.gcdB a b * c' * u 0 + a' * u 1)) := by rw [h0, h1]; ring
        _ = g₁ * (a' * Int.gcdA a b + b' * Int.gcdB a b) * c' * u 0 := by ring
        _ = (g₂ * g₁') * 1 * c' * u 0 := by rw [hbez', hg₁']
        _ = (g₂ * c') * (g₁' * u 0) := by ring
        _ = c * (g₁' * u 0) := by rw [hc']
    · rintro ⟨t, ht⟩
      have hdvd_c't : g₁' ∣ c' * t := by
        have hmul : g₂ * (g₁' * (a' * v 0 + b' * v 1)) = g₂ * (c' * t) := by
          calc
            g₂ * (g₁' * (a' * v 0 + b' * v 1)) =
                (g₂ * g₁') * (a' * v 0 + b' * v 1) := by ring
            _ = (g₁ * a') * v 0 + (g₁ * b') * v 1 := by rw [hg₁']; ring
            _ = a * v 0 + b * v 1 := by rw [ha_mul, hb_mul]
            _ = c * t := ht
            _ = (g₂ * c') * t := by rw [hc']
            _ = g₂ * (c' * t) := by ring
        exact ⟨a' * v 0 + b' * v 1, (mul_left_cancel₀ hg₂_pos.ne' hmul).symm⟩
      obtain ⟨k, hk⟩ := int_dvd_of_dvd_mul_left_coprime hg₁c'_cop hdvd_c't
      have hcomb : a' * (v 0 - Int.gcdA a b * c' * k) +
          b' * (v 1 - Int.gcdB a b * c' * k) = 0 := by
        have h1 : g₁ * (a' * v 0 + b' * v 1) = g₁ * (c' * k) := by
          calc
            g₁ * (a' * v 0 + b' * v 1) = (g₁ * a') * v 0 + (g₁ * b') * v 1 := by ring
            _ = a * v 0 + b * v 1 := by rw [ha_mul, hb_mul]
            _ = c * t := ht
            _ = (g₂ * c') * (g₁' * k) := by rw [hc', hk]
            _ = (g₂ * g₁') * (c' * k) := by ring
            _ = g₁ * (c' * k) := by rw [hg₁']
        have h2 : a' * v 0 + b' * v 1 = c' * k := mul_left_cancel₀ hg₁_pos.ne' h1
        calc
          a' * (v 0 - Int.gcdA a b * c' * k) + b' * (v 1 - Int.gcdB a b * c' * k) =
              (a' * v 0 + b' * v 1) - (a' * Int.gcdA a b + b' * Int.gcdB a b) * c' * k := by ring
          _ = c' * k - 1 * c' * k := by rw [h2, hbez']
          _ = 0 := by ring
      have ha'b'_cop : Int.gcd a' b' = 1 := by
        rw [← ha'_eq, ← hb'_eq]
        exact int_gcd_div_eq_one hab
      by_cases hb'0 : b' = 0
      · rw [hb'0] at ha'b'_cop
        have ha'1 : a'.natAbs = 1 := by simpa [Int.gcd] using ha'b'_cop
        have ha'1' : a' = 1 ∨ a' = -1 := Int.natAbs_eq_natAbs_iff.mp ha'1
        have hv0 : v 0 = Int.gcdA a b * c' * k := by
          have hmul0 : a' * (v 0 - Int.gcdA a b * c' * k) = 0 := by
            linear_combination hcomb - hb'0 * (v 1 - Int.gcdB a b * c' * k)
          rcases ha'1' with rfl | rfl <;> omega
        have ha'sq : a' * a' = 1 := by
          rcases ha'1' with rfl | rfl <;> rfl
        let u : Fin 2 → ℤ := fun j ↦ if j = 0 then k else a' * (v 1 - Int.gcdB a b * c' * k)
        have hu0 : u 0 = k := rfl
        have hu1 : u 1 = a' * (v 1 - Int.gcdB a b * c' * k) := rfl
        refine ⟨u, ?_⟩
        obtain ⟨h0, h1⟩ := hT_entry u
        ext i
        fin_cases i
        · change (T *ᵥ u) 0 = v 0
          rw [h0, hu0, hu1, hb'0, zero_mul, sub_zero, hv0]
        · change (T *ᵥ u) 1 = v 1
          rw [h1, hu0, hu1]
          calc
            Int.gcdB a b * c' * k + a' * (a' * (v 1 - Int.gcdB a b * c' * k)) =
                Int.gcdB a b * c' * k + (a' * a') * (v 1 - Int.gcdB a b * c' * k) := by ring
            _ = v 1 := by rw [ha'sq]; ring
      · have hdvd_v0 : b' ∣ v 0 - Int.gcdA a b * c' * k := by
          have hdiv : b' ∣ a' * (v 0 - Int.gcdA a b * c' * k) :=
            ⟨-(v 1 - Int.gcdB a b * c' * k), by linear_combination hcomb⟩
          exact int_dvd_of_dvd_mul_left_coprime (Nat.Coprime.symm ha'b'_cop) hdiv
        obtain ⟨m, hm⟩ := hdvd_v0
        let u : Fin 2 → ℤ := fun j ↦ if j = 0 then k else -m
        have hu0 : u 0 = k := rfl
        have hu1 : u 1 = -m := rfl
        refine ⟨u, ?_⟩
        obtain ⟨h0, h1⟩ := hT_entry u
        ext i
        fin_cases i
        · change (T *ᵥ u) 0 = v 0
          rw [h0, hu0, hu1]
          linear_combination -hm
        · change (T *ᵥ u) 1 = v 1
          rw [h1, hu0, hu1]
          have hmul_b' : b' * (Int.gcdB a b * c' * k + a' * -m) = b' * v 1 := by
            calc
              b' * (Int.gcdB a b * c' * k + a' * -m) =
                  b' * Int.gcdB a b * c' * k - a' * (b' * m) := by ring
              _ = b' * Int.gcdB a b * c' * k - a' * (v 0 - Int.gcdA a b * c' * k) := by rw [← hm]
              _ = b' * v 1 := by linear_combination -hcomb
          exact mul_left_cancel₀ hb'0 hmul_b'

/-- Off-diagonal rationalization (Case 2-1) when `b ≠ 0`. -/
theorem linearCongruenceBasis_eq_of_ne_zero (a b c : ℤ) (hb : b ≠ 0) :
    let g₁ : ℤ := Int.gcd a b
    let g₂ : ℤ := Int.gcd g₁ c
    (linearCongruenceBasis a b c).map (Int.cast : ℤ → ℚ) =
      (Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else -b) else (if j = 0 then 1 else a))).map Int.cast *
      (Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then g₁ else 0) else (if j = 0 then -Int.gcdA a b else 1))).map
          Int.cast *
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (c : ℚ) / (b * g₂) else 1 / (g₁ : ℚ)) := by
  have hab : ¬ (a = 0 ∧ b = 0) := fun h ↦ hb h.2
  intro g₁ g₂
  have hg₁_pos : 0 < g₁ := Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦
    hb (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2))
  have hg₂_pos : 0 < g₂ := int_gcd_pos_left hg₁_pos c
  have hbez : g₁ = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
  obtain ⟨c', hc'⟩ := Int.gcd_dvd_right g₁ c
  have ha'_eq : ((a / g₁ : ℤ) : ℚ) = (a : ℚ) / (g₁ : ℚ) := by
    rw [ediv_gcd_eq hg₁_pos ha', ha']
    push_cast
    exact (mul_div_cancel_left₀ (a' : ℚ) (Int.cast_ne_zero.mpr hg₁_pos.ne')).symm
  have hb'_eq : ((b / g₁ : ℤ) : ℚ) = (b : ℚ) / (g₁ : ℚ) := by
    rw [ediv_gcd_eq_right hg₁_pos hb', hb']
    push_cast
    exact (mul_div_cancel_left₀ (b' : ℚ) (Int.cast_ne_zero.mpr hg₁_pos.ne')).symm
  have hc'_eq : ((c / g₂ : ℤ) : ℚ) = (c : ℚ) / (g₂ : ℚ) := by
    rw [ediv_gcd_eq_right hg₂_pos hc', hc']
    push_cast
    exact (mul_div_cancel_left₀ (c' : ℚ) (Int.cast_ne_zero.mpr hg₂_pos.ne')).symm
  have hb_q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hcancel : (b : ℚ) * ((c : ℚ) / ((b : ℚ) * (g₂ : ℚ))) = (c : ℚ) / (g₂ : ℚ) := by
    rw [mul_div_assoc', mul_div_mul_left _ _ hb_q]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · simp only [linearCongruenceBasis, hab, ↓reduceIte, Matrix.map_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
      Int.cast_mul, Int.cast_neg, Int.cast_zero, Int.cast_one, mul_zero, add_zero, mul_one]
    have hc'' : ((c / Int.gcd g₁ c : ℤ) : ℚ) = (c : ℚ) / (g₂ : ℚ) := hc'_eq
    rw [hc'']
    linear_combination - (Int.gcdA a b : ℚ) * hcancel
  · simp only [linearCongruenceBasis, hab, ↓reduceIte, Matrix.map_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
      Int.cast_neg, Int.cast_zero, Int.cast_one, mul_zero, zero_add, mul_one]
    have hb'' : ((b / Int.gcd a b : ℤ) : ℚ) = (b : ℚ) / (g₁ : ℚ) := hb'_eq
    rw [hb'']
    ring
  · simp only [linearCongruenceBasis, hab, ↓reduceIte, Matrix.map_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
      Int.cast_mul, Int.cast_neg, Int.cast_zero, Int.cast_one, mul_zero, add_zero, one_mul,
      mul_one]
    have hc'' : ((c / Int.gcd g₁ c : ℤ) : ℚ) = (c : ℚ) / (g₂ : ℚ) := hc'_eq
    rw [hc'']
    have hsub : (g₁ : ℚ) + (a : ℚ) * -(Int.gcdA a b : ℚ) =
        (b : ℚ) * (Int.gcdB a b : ℚ) := by
      have hbez_q : (g₁ : ℚ) = (a : ℚ) * (Int.gcdA a b : ℚ) + (b : ℚ) * (Int.gcdB a b : ℚ) := by
        exact_mod_cast hbez
      linarith
    rw [hsub]
    linear_combination - (Int.gcdB a b : ℚ) * hcancel
  · simp only [linearCongruenceBasis, hab, ↓reduceIte, Matrix.map_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
      Int.cast_zero, Int.cast_one, mul_zero, zero_add, mul_one]
    have ha'' : ((a / Int.gcd a b : ℤ) : ℚ) = (a : ℚ) / (g₁ : ℚ) := ha'_eq
    rw [ha'']
    ring

end LinearCongruenceLattice

section RationalPreimageLattice

/-- Unimodular `2 × 2` integer matrix whose first column is `(gcdA x y, gcdB x y)` and whose
second column is `(-y, x)`. -/
def unitDetRowBasis (x y : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Int.gcdA x y else -y)
    else (if j = 0 then Int.gcdB x y else x)

lemma unitDetRowBasis_def (x y : ℤ) :
    unitDetRowBasis x y =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then Int.gcdA x y else -y)
        else (if j = 0 then Int.gcdB x y else x) := by
  rw [unitDetRowBasis]

@[simp]
theorem unitDetRowBasis_apply (x y : ℤ) (i j : Fin 2) :
    unitDetRowBasis x y i j =
      if i = 0 then (if j = 0 then Int.gcdA x y else -y)
      else (if j = 0 then Int.gcdB x y else x) := by
  rw [unitDetRowBasis]
  rfl

private lemma det_unitDetRowBasis {x y : ℤ} (hxy : Int.gcd x y = 1) :
    (unitDetRowBasis x y).det = 1 := by
  simp only [Matrix.det_fin_two, unitDetRowBasis_apply, Fin.reduceEq, ↓reduceIte]
  have hbez : (Int.gcd x y : ℤ) = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
  rw [hxy, Nat.cast_one] at hbez
  linear_combination -hbez

private lemma range_mulVec_unitDetRowBasis_diag {x y : ℤ} (hxy : Int.gcd x y = 1) (m : ℤ) :
    Set.range (fun u : Fin 2 → ℤ ↦
      (unitDetRowBasis x y * Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then m else 1)) *ᵥ u) =
      {v : Fin 2 → ℤ | ∃ k : ℤ, x * v 0 + y * v 1 = m * k} := by
  have heq : unitDetRowBasis x y * Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then m else 1) =
      linearCongruenceBasis x y m := by
    have hxy_ne : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩
      simp at hxy
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearCongruenceBasis, hxy_ne, hxy, Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  exact range_mulVec_linearCongruenceBasis x y m

/-- Primitive integer row direction of a rank-one `2 × 2` integer matrix `M` (`M.det = 0`,
`intGcd M = 1`), preserving relative entry signs. -/
def rankOneRowPrimitive (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ × ℤ :=
  let r₁ : ℤ := Int.gcd (M 0 0) (M 0 1)
  if r₁ ≠ 0 then (M 0 0 / r₁, M 0 1 / r₁)
  else
    let r₂ : ℤ := Int.gcd (M 1 0) (M 1 1)
    (M 1 0 / r₂, M 1 1 / r₂)

lemma rankOneRowPrimitive_def (M : Matrix (Fin 2) (Fin 2) ℤ) :
    rankOneRowPrimitive M =
      let r₁ : ℤ := Int.gcd (M 0 0) (M 0 1)
      if r₁ ≠ 0 then (M 0 0 / r₁, M 0 1 / r₁)
      else
        let r₂ : ℤ := Int.gcd (M 1 0) (M 1 1)
        (M 1 0 / r₂, M 1 1 / r₂) := by
  rw [rankOneRowPrimitive]

private lemma rankOneRowPrimitive_spec (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM_det : M.det = 0) (hM_gcd : intGcd M = 1) :
    let w := rankOneRowPrimitive M
    Int.gcd w.1 w.2 = 1 ∧
      ∀ (q : ℤ) (v : Fin 2 → ℤ),
        (∀ i, q ∣ (M *ᵥ v) i) ↔ ∃ k : ℤ, w.1 * v 0 + w.2 * v 1 = q * k := by
  let r₁ : ℤ := Int.gcd (M 0 0) (M 0 1)
  let r₂ : ℤ := Int.gcd (M 1 0) (M 1 1)
  have hr_cop : Int.gcd r₁ r₂ = 1 := row_gcd_coprime M hM_gcd
  have hdet_zero : M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
    rw [Matrix.det_fin_two] at hM_det
    linarith
  by_cases hr₁0 : r₁ ≠ 0
  · have hw_def : rankOneRowPrimitive M = (M 0 0 / r₁, M 0 1 / r₁) := by
      rw [rankOneRowPrimitive_def]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hr₁0 h
    dsimp only
    rw [hw_def]
    have hr₁_pos : 0 < r₁ := by
      have : 0 ≤ r₁ := Int.natCast_nonneg _
      omega
    obtain ⟨w₁, hw₁⟩ := Int.gcd_dvd_left (M 0 0) (M 0 1)
    obtain ⟨w₂, hw₂⟩ := Int.gcd_dvd_right (M 0 0) (M 0 1)
    have hw₁_eq : M 0 0 / r₁ = w₁ := ediv_gcd_eq hr₁_pos hw₁
    have hw₂_eq : M 0 1 / r₁ = w₂ := ediv_gcd_eq_right hr₁_pos hw₂
    have hw_cop : Int.gcd w₁ w₂ = 1 := by
      rw [← hw₁_eq, ← hw₂_eq]
      exact int_gcd_div_eq_one fun ⟨h00, h01⟩ ↦ hr₁0 (by simp [r₁, h00, h01])
    have hrow1 : ∃ s : ℤ, M 1 0 = s * w₁ ∧ M 1 1 = s * w₂ ∧ Int.gcd r₁ s = 1 := by
      have hcross : w₁ * M 1 1 = w₂ * M 1 0 := by
        have hmul : r₁ * (w₁ * M 1 1) = r₁ * (w₂ * M 1 0) := by
          calc
            r₁ * (w₁ * M 1 1) = (r₁ * w₁) * M 1 1 := by ring
            _ = M 0 0 * M 1 1 := by rw [← hw₁]
            _ = M 0 1 * M 1 0 := hdet_zero
            _ = (r₁ * w₂) * M 1 0 := by rw [← hw₂]
            _ = r₁ * (w₂ * M 1 0) := by ring
        exact mul_left_cancel₀ hr₁_pos.ne' hmul
      by_cases hw₁0 : w₁ = 0
      · rw [hw₁0, zero_mul] at hcross
        rw [hw₁0, Int.gcd_zero_left] at hw_cop
        have hw₂_unit : w₂ = 1 ∨ w₂ = -1 := Int.natAbs_eq_natAbs_iff.mp hw_cop
        have hM10 : M 1 0 = 0 := by
          rcases hw₂_unit with rfl | rfl <;> omega
        rcases hw₂_unit with h2 | h2
        · refine ⟨M 1 1, by rw [hw₁0, mul_zero, hM10], by rw [h2, mul_one], ?_⟩
          have hr₂_nat : r₂.natAbs = (M 1 1).natAbs := by
            change (Int.gcd (M 1 0) (M 1 1) : ℤ).natAbs = (M 1 1).natAbs
            rw [Int.natAbs_natCast, hM10, Int.gcd_zero_left]
          change Nat.Coprime r₁.natAbs (M 1 1).natAbs
          rw [← hr₂_nat]
          exact hr_cop
        · refine ⟨-M 1 1, by rw [hw₁0, mul_zero, hM10], by rw [h2]; ring, ?_⟩
          have hr₂_nat : r₂.natAbs = (-M 1 1).natAbs := by
            change (Int.gcd (M 1 0) (M 1 1) : ℤ).natAbs = (-M 1 1).natAbs
            rw [Int.natAbs_natCast, hM10, Int.gcd_zero_left, Int.natAbs_neg]
          change Nat.Coprime r₁.natAbs (-M 1 1).natAbs
          rw [← hr₂_nat]
          exact hr_cop
      · have hw₁_dvd : w₁ ∣ M 1 0 :=
          int_dvd_of_dvd_mul_left_coprime hw_cop ⟨M 1 1, hcross.symm⟩
        obtain ⟨s, hs⟩ := hw₁_dvd
        have hs1 : M 1 1 = s * w₂ := by
          have hmul : w₁ * M 1 1 = w₁ * (s * w₂) := by
            calc
              w₁ * M 1 1 = w₂ * M 1 0 := hcross
              _ = w₂ * (w₁ * s) := by rw [hs]
              _ = w₁ * (s * w₂) := by ring
          exact mul_left_cancel₀ hw₁0 hmul
        have hr₂_nat : r₂.natAbs = s.natAbs := by
          dsimp [r₂]
          have hs' : M 1 0 = s * w₁ := by rw [hs, mul_comm]
          have hgcd_w : Nat.gcd w₁.natAbs w₂.natAbs = 1 := hw_cop
          change (Nat.gcd (M 1 0).natAbs (M 1 1).natAbs : ℤ).natAbs = s.natAbs
          rw [Int.natAbs_natCast, hs', hs1, Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left,
            hgcd_w, mul_one]
        refine ⟨s, by rw [hs, mul_comm], hs1, ?_⟩
        change Nat.Coprime r₁.natAbs s.natAbs
        rw [← hr₂_nat]
        exact hr_cop
    obtain ⟨s, hM10, hM11, hr₁s_cop⟩ := hrow1
    rw [hw₁_eq, hw₂_eq]
    refine ⟨hw_cop, fun q v ↦ ?_⟩
    have hv0 : (M *ᵥ v) 0 = r₁ * (w₁ * v 0 + w₂ * v 1) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change M 0 0 * v 0 + M 0 1 * v 1 = r₁ * (w₁ * v 0 + w₂ * v 1)
      have h00' : M 0 0 = r₁ * w₁ := hw₁
      have h01' : M 0 1 = r₁ * w₂ := hw₂
      rw [h00', h01']
      ring
    have hv1 : (M *ᵥ v) 1 = s * (w₁ * v 0 + w₂ * v 1) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change M 1 0 * v 0 + M 1 1 * v 1 = s * (w₁ * v 0 + w₂ * v 1)
      rw [hM10, hM11]
      ring
    constructor
    · intro h
      have h0 : q ∣ r₁ * (w₁ * v 0 + w₂ * v 1) := hv0 ▸ h 0
      have h1 : q ∣ s * (w₁ * v 0 + w₂ * v 1) := hv1 ▸ h 1
      have hbez : (Int.gcd r₁ s : ℤ) = r₁ * Int.gcdA r₁ s + s * Int.gcdB r₁ s :=
        Int.gcd_eq_gcd_ab r₁ s
      rw [hr₁s_cop, Nat.cast_one] at hbez
      have hcomb : w₁ * v 0 + w₂ * v 1 =
          Int.gcdA r₁ s * (r₁ * (w₁ * v 0 + w₂ * v 1)) +
          Int.gcdB r₁ s * (s * (w₁ * v 0 + w₂ * v 1)) := by
        linear_combination (w₁ * v 0 + w₂ * v 1) * hbez
      rw [hcomb]
      exact dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _)
    · rintro ⟨k, hk⟩ i
      fin_cases i
      · change q ∣ (M *ᵥ v) 0
        rw [hv0, hk]
        exact ⟨r₁ * k, by ring⟩
      · change q ∣ (M *ᵥ v) 1
        rw [hv1, hk]
        exact ⟨s * k, by ring⟩
  · have hw_def : rankOneRowPrimitive M = (M 1 0 / r₂, M 1 1 / r₂) := by
      rw [rankOneRowPrimitive_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hr₁0
    dsimp only
    rw [hw_def]
    push Not at hr₁0
    have h00 : M 0 0 = 0 :=
      Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp (Int.natCast_eq_zero.mp hr₁0)).1
    have h01 : M 0 1 = 0 :=
      Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp (Int.natCast_eq_zero.mp hr₁0)).2
    have hr₂_pos : 0 < r₂ := by
      by_contra hr₂_le
      have hr₂0 : r₂ = 0 := by omega
      have h10 : M 1 0 = 0 :=
        Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp (Int.natCast_eq_zero.mp hr₂0)).1
      have h11 : M 1 1 = 0 :=
        Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp (Int.natCast_eq_zero.mp hr₂0)).2
      have hM0 : M = 0 := by ext i j; fin_cases i <;> fin_cases j <;> assumption
      rw [hM0, intGcd_eq_zero_iff.mpr rfl] at hM_gcd
      exact one_ne_zero hM_gcd.symm
    obtain ⟨w₁, hw₁⟩ := Int.gcd_dvd_left (M 1 0) (M 1 1)
    obtain ⟨w₂, hw₂⟩ := Int.gcd_dvd_right (M 1 0) (M 1 1)
    have hw₁_eq : M 1 0 / r₂ = w₁ := ediv_gcd_eq hr₂_pos hw₁
    have hw₂_eq : M 1 1 / r₂ = w₂ := ediv_gcd_eq_right hr₂_pos hw₂
    have hw_cop : Int.gcd w₁ w₂ = 1 := by
      rw [← hw₁_eq, ← hw₂_eq]
      exact int_gcd_div_eq_one fun ⟨h10, h11⟩ ↦ hr₂_pos.ne' (by simp [r₂, h10, h11])
    have hr₂1 : r₂ = 1 := by
      rw [hr₁0, Int.gcd_zero_left] at hr_cop
      have : r₂.natAbs = 1 := hr_cop
      omega
    rw [hw₁_eq, hw₂_eq]
    refine ⟨hw_cop, fun q v ↦ ?_⟩
    have hv0 : (M *ᵥ v) 0 = 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
    have hv1 : (M *ᵥ v) 1 = w₁ * v 0 + w₂ * v 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change M 1 0 * v 0 + M 1 1 * v 1 = w₁ * v 0 + w₂ * v 1
      have h10' : M 1 0 = r₂ * w₁ := hw₁
      have h11' : M 1 1 = r₂ * w₂ := hw₂
      rw [h10', h11', hr₂1, one_mul, one_mul]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h 1
      rw [hv1] at hk
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩ i
      fin_cases i
      · change q ∣ (M *ᵥ v) 0
        rw [hv0]
        exact dvd_zero q
      · change q ∣ (M *ᵥ v) 1
        rw [hv1, hk]
        exact ⟨k, rfl⟩

/-- Constructive `2 × 2` integer basis matrix for `{v ∈ ℤ² | Q v ∈ ℤ²}` across all three rank
regimes. -/
def ratPreimageBasis (Q : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if Q = 0 then 1
  else
    let q : ℤ := (ratGcd Q).den
    let Qt : Matrix (Fin 2) (Fin 2) ℤ := primPart Q
    if Qt.det = 0 then
      let w := rankOneRowPrimitive Qt
      unitDetRowBasis w.1 w.2 * Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q else 1)
    else
      let r₁ : ℤ := Int.gcd (Qt 0 0) (Qt 0 1)
      let q₁ : ℤ := Int.gcd r₁ q
      let u₁₁ : ℤ := Qt 0 0 / r₁
      let u₁₂ : ℤ := Qt 0 1 / r₁
      let a : ℤ := (q / q₁) * (Qt 1 0 * Int.gcdA u₁₁ u₁₂ + Qt 1 1 * Int.gcdB u₁₁ u₁₂)
      let b : ℤ := Qt.det / r₁
      let g_ab : ℤ := Int.gcd a b
      let g_abq : ℤ := Int.gcd g_ab q
      unitDetRowBasis u₁₁ u₁₂ *
        Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q / q₁ else 1) *
        unitDetRowBasis (a / g_ab) (b / g_ab) *
        Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q / g_abq else 1)

lemma ratPreimageBasis_def (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    ratPreimageBasis Q =
      if Q = 0 then 1
      else
        let q : ℤ := (ratGcd Q).den
        let Qt : Matrix (Fin 2) (Fin 2) ℤ := primPart Q
        if Qt.det = 0 then
          let w := rankOneRowPrimitive Qt
          unitDetRowBasis w.1 w.2 * Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q else 1)
        else
          let r₁ : ℤ := Int.gcd (Qt 0 0) (Qt 0 1)
          let q₁ : ℤ := Int.gcd r₁ q
          let u₁₁ : ℤ := Qt 0 0 / r₁
          let u₁₂ : ℤ := Qt 0 1 / r₁
          let a : ℤ := (q / q₁) * (Qt 1 0 * Int.gcdA u₁₁ u₁₂ + Qt 1 1 * Int.gcdB u₁₁ u₁₂)
          let b : ℤ := Qt.det / r₁
          let g_ab : ℤ := Int.gcd a b
          let g_abq : ℤ := Int.gcd g_ab q
          unitDetRowBasis u₁₁ u₁₂ *
            Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q / q₁ else 1) *
            unitDetRowBasis (a / g_ab) (b / g_ab) *
            Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q / g_abq else 1) := by
  rw [ratPreimageBasis]

@[simp]
theorem ratPreimageBasis_zero : ratPreimageBasis (0 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
  simp [ratPreimageBasis]

private lemma ratPreimageBasis_of_det_eq_zero {Q : Matrix (Fin 2) (Fin 2) ℚ}
    (hQ : Q ≠ 0) (hdet : (primPart Q).det = 0) :
    ratPreimageBasis Q =
      unitDetRowBasis (rankOneRowPrimitive (primPart Q)).1
        (rankOneRowPrimitive (primPart Q)).2 *
        Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then ((ratGcd Q).den : ℤ) else 1) := by
  simp [ratPreimageBasis_def, hQ, hdet]

private lemma ratPreimageBasis_of_det_ne_zero {Q : Matrix (Fin 2) (Fin 2) ℚ}
    (hQ : Q ≠ 0) (hdet : (primPart Q).det ≠ 0) :
    let q : ℤ := (ratGcd Q).den
    let Qt : Matrix (Fin 2) (Fin 2) ℤ := primPart Q
    let r₁ : ℤ := Int.gcd (Qt 0 0) (Qt 0 1)
    let q₁ : ℤ := Int.gcd r₁ q
    let u₁₁ : ℤ := Qt 0 0 / r₁
    let u₁₂ : ℤ := Qt 0 1 / r₁
    let a : ℤ := (q / q₁) * (Qt 1 0 * Int.gcdA u₁₁ u₁₂ + Qt 1 1 * Int.gcdB u₁₁ u₁₂)
    let b : ℤ := Qt.det / r₁
    let g_ab : ℤ := Int.gcd a b
    let g_abq : ℤ := Int.gcd g_ab q
    ratPreimageBasis Q =
      unitDetRowBasis u₁₁ u₁₂ *
        Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q / q₁ else 1) *
        unitDetRowBasis (a / g_ab) (b / g_ab) *
        Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q / g_abq else 1) := by
  simp [ratPreimageBasis_def, hQ, hdet]

private lemma gcd_mul_gcd_eq_gcd_mul_of_coprime {q₁ q' r₂ M : ℤ}
    (hq'_pos : 0 < q') (hr₂q₁ : Int.gcd r₂ q₁ = 1) :
    Int.gcd (r₂ * (Int.gcd q' M : ℤ)) (q₁ * q') = Int.gcd q' (r₂ * M) := by
  let d : ℤ := Int.gcd q' M
  have hd_pos_nat : 0 < Int.gcd q' M := Nat.pos_of_ne_zero fun h ↦
    hq'_pos.ne' (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1)
  obtain ⟨q'', hq''⟩ := Int.gcd_dvd_left q' M
  obtain ⟨M', hM'⟩ := Int.gcd_dvd_right q' M
  have hq''M' : Int.gcd q'' M' = 1 := by
    have hmul : Int.gcd q' M * Int.gcd q'' M' = Int.gcd q' M * 1 := by
      change Int.gcd q' M * Nat.gcd q''.natAbs M'.natAbs = Int.gcd q' M * 1
      rw [← Nat.gcd_mul_left, ← Int.natAbs_natCast (Int.gcd q' M), ← Int.natAbs_mul, ← hq'',
        ← Int.natAbs_mul, ← hM', mul_one]
      rfl
    exact Nat.mul_left_cancel hd_pos_nat hmul
  have hlhs : Int.gcd (r₂ * d) (q₁ * q') = d.natAbs * Int.gcd r₂ (q₁ * q'') := by
    have h1 : r₂ * d = d * r₂ := mul_comm r₂ d
    have h2 : q₁ * q' = d * (q₁ * q'') := by rw [hq'']; ring
    change Nat.gcd (r₂ * d).natAbs (q₁ * q').natAbs = d.natAbs * Nat.gcd r₂.natAbs (q₁ * q'').natAbs
    rw [h1, h2, Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left]
  have hrhs : Int.gcd q' (r₂ * M) = d.natAbs * Int.gcd q'' (r₂ * M') := by
    have h2 : r₂ * M = d * (r₂ * M') := by rw [hM']; ring
    change Nat.gcd q'.natAbs (r₂ * M).natAbs = d.natAbs * Nat.gcd q''.natAbs (r₂ * M').natAbs
    rw [hq'', h2, Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left]
  have hcop1 : Int.gcd r₂ (q₁ * q'') = Int.gcd r₂ q'' := by
    change Nat.gcd r₂.natAbs (q₁ * q'').natAbs = Nat.gcd r₂.natAbs q''.natAbs
    rw [Int.natAbs_mul, Nat.gcd_comm r₂.natAbs, Nat.gcd_comm r₂.natAbs]
    exact Nat.Coprime.gcd_mul_left_cancel q''.natAbs (Nat.Coprime.symm hr₂q₁)
  have hcop2 : Int.gcd q'' (r₂ * M') = Int.gcd r₂ q'' := by
    change Nat.gcd q''.natAbs (r₂ * M').natAbs = Nat.gcd r₂.natAbs q''.natAbs
    rw [Int.natAbs_mul, mul_comm r₂.natAbs M'.natAbs, Nat.gcd_comm q''.natAbs]
    exact Nat.Coprime.gcd_mul_left_cancel r₂.natAbs (Nat.Coprime.symm hq''M')
  change Int.gcd (r₂ * d) (q₁ * q') = Int.gcd q' (r₂ * M)
  rw [hlhs, hrhs, hcop1, hcop2]

/-- Exact determinant formula `(ratPreimageBasis Q).det = q_Q² / gcd(q_Q, |det Q̃|)`. -/
theorem det_ratPreimageBasis (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    (ratPreimageBasis Q).det =
      ((ratGcd Q).den ^ 2 : ℤ) / Int.gcd ((ratGcd Q).den : ℤ) (primPart Q).det := by
  by_cases hQ : Q = 0
  · subst hQ
    simp [ratGcd_zero, primPart_zero]
  · let q : ℤ := ((ratGcd Q).den : ℤ)
    let Qt : Matrix (Fin 2) (Fin 2) ℤ := primPart Q
    have hq_pos : 0 < q := Int.natCast_pos.mpr (ratGcd Q).pos
    have hQt_gcd : intGcd Qt = 1 := intGcd_primPart hQ
    by_cases hdet : Qt.det = 0
    · rw [ratPreimageBasis_of_det_eq_zero hQ hdet]
      have hw_cop := (rankOneRowPrimitive_spec Qt hdet hQt_gcd).1
      rw [Matrix.det_mul, det_unitDetRowBasis hw_cop, one_mul, Matrix.det_diagonal]
      simp only [Fin.prod_univ_two, Fin.reduceEq, ↓reduceIte, mul_one]
      have hgcd_q : (Int.gcd q (0 : ℤ) : ℤ) = q := by
        rw [Int.gcd_zero_right, Int.natAbs_of_nonneg hq_pos.le]
      change q = q ^ 2 / Int.gcd q Qt.det
      rw [hdet, hgcd_q, sq, Int.mul_ediv_cancel_left q hq_pos.ne']
    · rw [ratPreimageBasis_of_det_ne_zero hQ hdet]
      let r₁ : ℤ := Int.gcd (Qt 0 0) (Qt 0 1)
      let r₂ : ℤ := Int.gcd (Qt 1 0) (Qt 1 1)
      have hr₁_pos : 0 < r₁ := by
        refine Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hdet ?_)
        have h00 : Qt 0 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1
        have h01 : Qt 0 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2
        rw [Matrix.det_fin_two, h00, h01]
        ring
      have hr₂_pos : 0 < r₂ := by
        refine Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hdet ?_)
        have h10 : Qt 1 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1
        have h11 : Qt 1 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2
        rw [Matrix.det_fin_two, h10, h11]
        ring
      obtain ⟨u₁₁, hu₁₁⟩ := Int.gcd_dvd_left (Qt 0 0) (Qt 0 1)
      obtain ⟨u₁₂, hu₁₂⟩ := Int.gcd_dvd_right (Qt 0 0) (Qt 0 1)
      obtain ⟨v₁₀, hv₁₀⟩ := Int.gcd_dvd_left (Qt 1 0) (Qt 1 1)
      obtain ⟨v₁₁, hv₁₁⟩ := Int.gcd_dvd_right (Qt 1 0) (Qt 1 1)
      have hu_cop : Int.gcd (Qt 0 0 / r₁) (Qt 0 1 / r₁) = 1 :=
        int_gcd_div_eq_one fun ⟨h00, h01⟩ ↦ hr₁_pos.ne' (by simp [r₁, h00, h01])
      have hv_cop : Int.gcd v₁₀ v₁₁ = 1 := by
        rw [← ediv_gcd_eq hr₂_pos hv₁₀, ← ediv_gcd_eq_right hr₂_pos hv₁₁]
        exact int_gcd_div_eq_one fun ⟨h10, h11⟩ ↦ hr₂_pos.ne' (by simp [r₂, h10, h11])
      let q₁ : ℤ := Int.gcd r₁ q
      let u₁₁' : ℤ := Qt 0 0 / r₁
      let u₁₂' : ℤ := Qt 0 1 / r₁
      let a : ℤ := (q / q₁) * (Qt 1 0 * Int.gcdA u₁₁' u₁₂' + Qt 1 1 * Int.gcdB u₁₁' u₁₂')
      let b : ℤ := Qt.det / r₁
      let g_ab : ℤ := Int.gcd a b
      let g_abq : ℤ := Int.gcd g_ab q
      have hu₁₁_eq : u₁₁' = u₁₁ := ediv_gcd_eq hr₁_pos hu₁₁
      have hu₁₂_eq : u₁₂' = u₁₂ := ediv_gcd_eq_right hr₁_pos hu₁₂
      have h00_u : Qt 0 0 = r₁ * u₁₁ := hu₁₁
      have h01_u : Qt 0 1 = r₁ * u₁₂ := hu₁₂
      have hQt_det_u : Qt.det = r₁ * (u₁₁ * Qt 1 1 - u₁₂ * Qt 1 0) := by
        calc
          Qt.det = Qt 0 0 * Qt 1 1 - Qt 0 1 * Qt 1 0 := Matrix.det_fin_two Qt
          _ = (r₁ * u₁₁) * Qt 1 1 - (r₁ * u₁₂) * Qt 1 0 := by rw [h00_u, h01_u]
          _ = r₁ * (u₁₁ * Qt 1 1 - u₁₂ * Qt 1 0) := by ring
      have hb_eq_u : b = u₁₁ * Qt 1 1 - u₁₂ * Qt 1 0 := by
        change Qt.det / r₁ = u₁₁ * Qt 1 1 - u₁₂ * Qt 1 0
        rw [hQt_det_u]
        exact Int.mul_ediv_cancel_left _ hr₁_pos.ne'
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [← hb_eq_u, hb0, mul_zero] at hQt_det_u
        exact hdet hQt_det_u
      have hab_cop : Int.gcd (a / g_ab) (b / g_ab) = 1 :=
        int_gcd_div_eq_one fun h ↦ hb_ne h.2
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_unitDetRowBasis hu_cop,
        det_unitDetRowBasis hab_cop, Matrix.det_diagonal, Matrix.det_diagonal]
      simp only [Fin.prod_univ_two, Fin.reduceEq, ↓reduceIte, mul_one, one_mul]
      have hq₁_pos : 0 < q₁ := int_gcd_pos_right r₁ hq_pos
      obtain ⟨r₁', hr₁'⟩ := Int.gcd_dvd_left r₁ q
      obtain ⟨q', hq'⟩ := Int.gcd_dvd_right r₁ q
      have hq'_pos : 0 < q' := by nlinarith
      have hr₁q'_cop : Int.gcd r₁' q' = 1 := by
        rw [← ediv_gcd_eq hq₁_pos hr₁', ← ediv_gcd_eq_right hq₁_pos hq']
        exact int_gcd_div_eq_one fun h ↦ hq_pos.ne' h.2
      have hr₁r₂_cop : Int.gcd r₁ r₂ = 1 := row_gcd_coprime Qt hQt_gcd
      have hr₂q₁_cop : Int.gcd r₂ q₁ = 1 := by
        have hq₁_dvd : q₁.natAbs ∣ r₁.natAbs := Int.natCast_dvd.mp (Int.gcd_dvd_left r₁ q)
        exact Nat.Coprime.coprime_dvd_right hq₁_dvd (Nat.Coprime.symm hr₁r₂_cop)
      let M : ℤ := u₁₁ * v₁₁ - u₁₂ * v₁₀
      let X : ℤ := v₁₀ * Int.gcdA u₁₁ u₁₂ + v₁₁ * Int.gcdB u₁₁ u₁₂
      have hMX_cop : Int.gcd M X = 1 := by
        have hu_cop' : Int.gcd u₁₁ u₁₂ = 1 := by rwa [← hu₁₁_eq, ← hu₁₂_eq]
        exact PaperLib.Int.gcd_det_mul_gcdA_add_gcdB hu_cop' hv_cop
      have hqq₁ : q / q₁ = q' := ediv_gcd_eq_right hq₁_pos hq'
      have ha_eq : a = r₂ * (q' * X) := by
        change (q / q₁) * (Qt 1 0 * Int.gcdA u₁₁' u₁₂' + Qt 1 1 * Int.gcdB u₁₁' u₁₂') =
          r₂ * (q' * X)
        rw [hqq₁, hu₁₁_eq, hu₁₂_eq]
        have h10_v : Qt 1 0 = r₂ * v₁₀ := hv₁₀
        have h11_v : Qt 1 1 = r₂ * v₁₁ := hv₁₁
        calc
          q' * (Qt 1 0 * Int.gcdA u₁₁ u₁₂ + Qt 1 1 * Int.gcdB u₁₁ u₁₂) =
              q' * ((r₂ * v₁₀) * Int.gcdA u₁₁ u₁₂ + (r₂ * v₁₁) * Int.gcdB u₁₁ u₁₂) := by
            rw [h10_v, h11_v]
          _ = r₂ * (q' * X) := by dsimp [X]; ring
      have hdet_eq : Qt.det = r₁ * r₂ * M := by
        have h10_v : Qt 1 0 = r₂ * v₁₀ := hv₁₀
        have h11_v : Qt 1 1 = r₂ * v₁₁ := hv₁₁
        calc
          Qt.det = Qt 0 0 * Qt 1 1 - Qt 0 1 * Qt 1 0 := Matrix.det_fin_two Qt
          _ = (r₁ * u₁₁) * (r₂ * v₁₁) - (r₁ * u₁₂) * (r₂ * v₁₀) := by
            rw [h00_u, h01_u, h10_v, h11_v]
          _ = r₁ * r₂ * M := by dsimp [M]; ring
      have hb_eq : b = r₂ * M := by
        change Qt.det / r₁ = r₂ * M
        have hdet_eq' : Qt.det = r₁ * (r₂ * M) := by rw [hdet_eq]; ring
        rw [hdet_eq']
        exact Int.mul_ediv_cancel_left (r₂ * M) hr₁_pos.ne'
      have hg_ab_eq : g_ab = r₂ * Int.gcd q' M := by
        change (Int.gcd a b : ℤ) = r₂ * Int.gcd q' M
        rw [ha_eq, hb_eq]
        change (Nat.gcd (r₂ * (q' * X)).natAbs (r₂ * M).natAbs : ℤ) =
          r₂ * (Nat.gcd q'.natAbs M.natAbs : ℤ)
        rw [Int.natAbs_mul r₂ (q' * X), Int.natAbs_mul r₂ M, Nat.gcd_mul_left,
          Nat.cast_mul, Int.natAbs_of_nonneg hr₂_pos.le]
        congr 1
        have hMX_gcd : Nat.gcd (q' * X).natAbs M.natAbs = Nat.gcd q'.natAbs M.natAbs := by
          rw [Int.natAbs_mul, mul_comm q'.natAbs X.natAbs]
          exact Nat.Coprime.gcd_mul_left_cancel q'.natAbs (Nat.Coprime.symm hMX_cop)
        rw [hMX_gcd]
      have hq₁_g_abq : q₁ * g_abq = Int.gcd q Qt.det := by
        have hkey := gcd_mul_gcd_eq_gcd_mul_of_coprime (M := M) hq'_pos hr₂q₁_cop
        have hrhs_eq : Int.gcd q' (r₂ * M) = Int.gcd q' (r₁' * (r₂ * M)) := by
          change Nat.gcd q'.natAbs (r₂ * M).natAbs = Nat.gcd q'.natAbs (r₁' * (r₂ * M)).natAbs
          rw [Int.natAbs_mul r₁' (r₂ * M), Nat.gcd_comm q'.natAbs (r₁'.natAbs * _)]
          exact (Nat.gcd_comm _ _).trans
            (Nat.Coprime.gcd_mul_left_cancel (r₂ * M).natAbs hr₁q'_cop).symm
        change q₁ * (Int.gcd g_ab q : ℤ) = (Int.gcd q Qt.det : ℤ)
        have hq_mul : q = q₁ * q' := hq'
        rw [hg_ab_eq]
        conv_lhs => rw [hq_mul]
        rw [hkey, hrhs_eq]
        have hdet_mul_q₁ : Qt.det = q₁ * (r₁' * (r₂ * M)) := by
          calc
            Qt.det = r₁ * r₂ * M := hdet_eq
            _ = (q₁ * r₁') * r₂ * M := by rw [hr₁']
            _ = q₁ * (r₁' * (r₂ * M)) := by ring
        conv_rhs => rw [hq_mul, hdet_mul_q₁]
        change q₁ * (Nat.gcd q'.natAbs (r₁' * (r₂ * M)).natAbs : ℤ) =
          (Nat.gcd (q₁ * q').natAbs (q₁ * (r₁' * (r₂ * M))).natAbs : ℤ)
        rw [Int.natAbs_mul q₁ q', Int.natAbs_mul q₁ (r₁' * (r₂ * M)), Nat.gcd_mul_left,
          Nat.cast_mul, Int.natAbs_of_nonneg hq₁_pos.le]
      have hg_abq_pos : 0 < g_abq := int_gcd_pos_right g_ab hq_pos
      obtain ⟨q₂, hq₂⟩ := Int.gcd_dvd_right g_ab q
      have h2 : q / g_abq = q₂ := ediv_gcd_eq_right hg_abq_pos hq₂
      change (q / q₁) * (q / g_abq) = q ^ 2 / Int.gcd q Qt.det
      rw [hqq₁, h2, ← hq₁_g_abq]
      have hnum : q ^ 2 = (q₁ * g_abq) * (q' * q₂) := by
        calc
          q ^ 2 = q * q := sq q
          _ = (q₁ * q') * (g_abq * q₂) := by rw [← hq', ← hq₂]
          _ = (q₁ * g_abq) * (q' * q₂) := by ring
      rw [hnum]
      exact (Int.mul_ediv_cancel_left (q' * q₂) (mul_ne_zero hq₁_pos.ne' hg_abq_pos.ne')).symm

/-- Column lattice of `ratPreimageBasis Q` equals `{v ∈ ℤ² | Q v ∈ ℤ²}`. -/
theorem range_mulVec_ratPreimageBasis (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    Set.range (fun u : Fin 2 → ℤ ↦ ratPreimageBasis Q *ᵥ u) =
      {v : Fin 2 → ℤ | ∀ i, ∃ z : ℤ, (Q *ᵥ (Int.cast ∘ v)) i = z} := by
  by_cases hQ : Q = 0
  · subst hQ
    ext v
    change v ∈ Set.range (fun u : Fin 2 → ℤ ↦ ratPreimageBasis 0 *ᵥ u) ↔
      ∀ i : Fin 2, ∃ z : ℤ, ((0 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (Int.cast ∘ v)) i = z
    simp only [ratPreimageBasis_zero, Matrix.one_mulVec, Set.mem_range, exists_apply_eq_apply,
      Matrix.zero_mulVec, Pi.zero_apply, true_iff]
    intro _
    exact ⟨0, Int.cast_zero.symm⟩
  · ext v
    change v ∈ Set.range (fun u : Fin 2 → ℤ ↦ ratPreimageBasis Q *ᵥ u) ↔
      ∀ i : Fin 2, ∃ z : ℤ, (Q *ᵥ (Int.cast ∘ v)) i = z
    rw [mulVec_mem_int_iff_primPart Q v]
    let q : ℤ := ((ratGcd Q).den : ℤ)
    let Qt : Matrix (Fin 2) (Fin 2) ℤ := primPart Q
    have hq_pos : 0 < q := Int.natCast_pos.mpr (ratGcd Q).pos
    have hQt_gcd : intGcd Qt = 1 := intGcd_primPart hQ
    by_cases hdet : Qt.det = 0
    · rw [ratPreimageBasis_of_det_eq_zero hQ hdet]
      have hspec := rankOneRowPrimitive_spec Qt hdet hQt_gcd
      rw [range_mulVec_unitDetRowBasis_diag hspec.1 q]
      exact (hspec.2 q v).symm
    · have hbasis := ratPreimageBasis_of_det_ne_zero hQ hdet
      dsimp only at hbasis
      let r₁ : ℤ := Int.gcd (Qt 0 0) (Qt 0 1)
      have hr₁_pos : 0 < r₁ := by
        refine Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hdet ?_)
        have h00 : Qt 0 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1
        have h01 : Qt 0 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2
        rw [Matrix.det_fin_two, h00, h01]
        ring
      obtain ⟨u₁₁, hu₁₁⟩ := Int.gcd_dvd_left (Qt 0 0) (Qt 0 1)
      obtain ⟨u₁₂, hu₁₂⟩ := Int.gcd_dvd_right (Qt 0 0) (Qt 0 1)
      let q₁ : ℤ := Int.gcd r₁ q
      let u₁₁' : ℤ := Qt 0 0 / r₁
      let u₁₂' : ℤ := Qt 0 1 / r₁
      let a : ℤ := (q / q₁) * (Qt 1 0 * Int.gcdA u₁₁' u₁₂' + Qt 1 1 * Int.gcdB u₁₁' u₁₂')
      let b : ℤ := Qt.det / r₁
      let g_ab : ℤ := Int.gcd a b
      let g_abq : ℤ := Int.gcd g_ab q
      have hu₁₁_eq : u₁₁' = u₁₁ := ediv_gcd_eq hr₁_pos hu₁₁
      have hu₁₂_eq : u₁₂' = u₁₂ := ediv_gcd_eq_right hr₁_pos hu₁₂
      have hu_cop : Int.gcd u₁₁' u₁₂' = 1 :=
        int_gcd_div_eq_one fun ⟨h00, h01⟩ ↦ hr₁_pos.ne' (by simp [r₁, h00, h01])
      have h00_u : Qt 0 0 = r₁ * u₁₁ := hu₁₁
      have h01_u : Qt 0 1 = r₁ * u₁₂ := hu₁₂
      have hQt_det_u : Qt.det = r₁ * (u₁₁' * Qt 1 1 - u₁₂' * Qt 1 0) := by
        rw [hu₁₁_eq, hu₁₂_eq]
        calc
          Qt.det = Qt 0 0 * Qt 1 1 - Qt 0 1 * Qt 1 0 := Matrix.det_fin_two Qt
          _ = (r₁ * u₁₁) * Qt 1 1 - (r₁ * u₁₂) * Qt 1 0 := by rw [h00_u, h01_u]
          _ = r₁ * (u₁₁ * Qt 1 1 - u₁₂ * Qt 1 0) := by ring
      have hb_eq_u : b = u₁₁' * Qt 1 1 - u₁₂' * Qt 1 0 := by
        change Qt.det / r₁ = u₁₁' * Qt 1 1 - u₁₂' * Qt 1 0
        rw [hQt_det_u]
        exact Int.mul_ediv_cancel_left _ hr₁_pos.ne'
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [← hb_eq_u, hb0, mul_zero] at hQt_det_u
        exact hdet hQt_det_u
      have hab_ne : ¬ (a = 0 ∧ b = 0) := fun h ↦ hb_ne h.2
      have hab_cop : Int.gcd (a / g_ab) (b / g_ab) = 1 := int_gcd_div_eq_one hab_ne
      have hg_ab_pos : 0 < g_ab := Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦
        hab_ne ⟨Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1,
                Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2⟩)
      have hg_abq_pos : 0 < g_abq := int_gcd_pos_right g_ab hq_pos
      obtain ⟨a_red, ha_red⟩ := Int.gcd_dvd_left a b
      obtain ⟨b_red, hb_red⟩ := Int.gcd_dvd_right a b
      obtain ⟨g_red, hg_red⟩ := Int.gcd_dvd_left g_ab q
      obtain ⟨q_red, hq_red⟩ := Int.gcd_dvd_right g_ab q
      have ha_red' : a = g_ab * a_red := ha_red
      have hb_red' : b = g_ab * b_red := hb_red
      have hg_red' : g_ab = g_abq * g_red := hg_red
      have hq_red' : q = g_abq * q_red := hq_red
      have ha_red_eq : a / g_ab = a_red := ediv_gcd_eq hg_ab_pos ha_red
      have hb_red_eq : b / g_ab = b_red := ediv_gcd_eq_right hg_ab_pos hb_red
      have hg_red_eq : g_ab / g_abq = g_red := ediv_gcd_eq hg_abq_pos hg_red
      have hq_red_eq : q / g_abq = q_red := ediv_gcd_eq_right hg_abq_pos hq_red
      have hgq_red_cop : Int.gcd g_red q_red = 1 := by
        rw [← hg_red_eq, ← hq_red_eq]
        exact int_gcd_div_eq_one fun h ↦ hq_pos.ne' h.2
      let T₁ : Matrix (Fin 2) (Fin 2) ℤ :=
        unitDetRowBasis u₁₁' u₁₂' *
          Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q / q₁ else 1)
      let T₂ : Matrix (Fin 2) (Fin 2) ℤ :=
        unitDetRowBasis (a / g_ab) (b / g_ab) *
          Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q / g_abq else 1)
      have hT₂_range : ∀ k : Fin 2 → ℤ,
          k ∈ Set.range (fun u : Fin 2 → ℤ ↦ T₂ *ᵥ u) ↔ q ∣ a * k 0 + b * k 1 := by
        intro k
        rw [show T₂ = unitDetRowBasis (a / g_ab) (b / g_ab) *
            Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q / g_abq else 1) from rfl,
          range_mulVec_unitDetRowBasis_diag hab_cop (q / g_abq), Set.mem_ofPred_eq,
          ha_red_eq, hb_red_eq, hq_red_eq]
        constructor
        · rintro ⟨m, hm⟩
          refine ⟨g_red * m, ?_⟩
          calc
            a * k 0 + b * k 1 = (g_ab * a_red) * k 0 + (g_ab * b_red) * k 1 := by
              rw [ha_red', hb_red']
            _ = g_ab * (a_red * k 0 + b_red * k 1) := by ring
            _ = (g_abq * g_red) * (q_red * m) := by rw [hm, hg_red']
            _ = (g_abq * q_red) * (g_red * m) := by ring
            _ = q * (g_red * m) := by rw [← hq_red']
        · rintro ⟨t, ht⟩
          have hmul : g_abq * (g_red * (a_red * k 0 + b_red * k 1)) = g_abq * (q_red * t) := by
            calc
              g_abq * (g_red * (a_red * k 0 + b_red * k 1)) =
                  (g_abq * g_red) * (a_red * k 0 + b_red * k 1) := by ring
              _ = g_ab * (a_red * k 0 + b_red * k 1) := by rw [← hg_red']
              _ = (g_ab * a_red) * k 0 + (g_ab * b_red) * k 1 := by ring
              _ = a * k 0 + b * k 1 := by rw [← ha_red', ← hb_red']
              _ = q * t := ht
              _ = (g_abq * q_red) * t := by rw [hq_red']
              _ = g_abq * (q_red * t) := by ring
          have hdvd_qt : g_red ∣ q_red * t :=
            ⟨a_red * k 0 + b_red * k 1, (mul_left_cancel₀ hg_abq_pos.ne' hmul).symm⟩
          obtain ⟨m, hm⟩ := int_dvd_of_dvd_mul_left_coprime hgq_red_cop hdvd_qt
          refine ⟨m, ?_⟩
          have hmul2 : g_ab * (a_red * k 0 + b_red * k 1) = g_ab * (q_red * m) := by
            calc
              g_ab * (a_red * k 0 + b_red * k 1) =
                  (g_ab * a_red) * k 0 + (g_ab * b_red) * k 1 := by ring
              _ = a * k 0 + b * k 1 := by rw [← ha_red', ← hb_red']
              _ = q * t := ht
              _ = (g_abq * q_red) * (g_red * m) := by rw [hq_red', hm]
              _ = (g_abq * g_red) * (q_red * m) := by ring
              _ = g_ab * (q_red * m) := by rw [← hg_red']
          exact mul_left_cancel₀ hg_ab_pos.ne' hmul2
      have hq₁_pos : 0 < q₁ := int_gcd_pos_right r₁ hq_pos
      obtain ⟨r₁', hr₁'⟩ := Int.gcd_dvd_left r₁ q
      obtain ⟨q', hq'⟩ := Int.gcd_dvd_right r₁ q
      have hr₁q'_cop : Int.gcd r₁' q' = 1 := by
        rw [← ediv_gcd_eq hq₁_pos hr₁', ← ediv_gcd_eq_right hq₁_pos hq']
        exact int_gcd_div_eq_one fun h ↦ hq_pos.ne' h.2
      have hq_div_q₁ : q / q₁ = q' := ediv_gcd_eq_right hq₁_pos hq'
      have hrow0_iff : ∀ w : Fin 2 → ℤ, (q ∣ (Qt *ᵥ w) 0) ↔ ∃ k : Fin 2 → ℤ, T₁ *ᵥ k = w := by
        intro w
        have hw0 : (Qt *ᵥ w) 0 = r₁ * (u₁₁' * w 0 + u₁₂' * w 1) := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          change Qt 0 0 * w 0 + Qt 0 1 * w 1 = r₁ * (u₁₁' * w 0 + u₁₂' * w 1)
          rw [hu₁₁_eq, hu₁₂_eq]
          calc
            Qt 0 0 * w 0 + Qt 0 1 * w 1 = (r₁ * u₁₁) * w 0 + (r₁ * u₁₂) * w 1 := by
              rw [h00_u, h01_u]
            _ = r₁ * (u₁₁ * w 0 + u₁₂ * w 1) := by ring
        have hdvd_iff : (q ∣ r₁ * (u₁₁' * w 0 + u₁₂' * w 1)) ↔
            ∃ m : ℤ, u₁₁' * w 0 + u₁₂' * w 1 = (q / q₁) * m := by
          rw [hq_div_q₁]
          constructor
          · rintro ⟨t, ht⟩
            have hmul : q₁ * (q' * t) = q₁ * (r₁' * (u₁₁' * w 0 + u₁₂' * w 1)) := by
              calc
                q₁ * (q' * t) = (q₁ * q') * t := by ring
                _ = q * t := by rw [← hq']
                _ = r₁ * (u₁₁' * w 0 + u₁₂' * w 1) := ht.symm
                _ = (q₁ * r₁') * (u₁₁' * w 0 + u₁₂' * w 1) := by rw [hr₁']
                _ = q₁ * (r₁' * (u₁₁' * w 0 + u₁₂' * w 1)) := by ring
            have hq't : q' * t = r₁' * (u₁₁' * w 0 + u₁₂' * w 1) :=
              mul_left_cancel₀ hq₁_pos.ne' hmul
            exact int_dvd_of_dvd_mul_left_coprime (Nat.Coprime.symm hr₁q'_cop) ⟨t, hq't.symm⟩
          · rintro ⟨m, hm⟩
            refine ⟨r₁' * m, ?_⟩
            calc
              r₁ * (u₁₁' * w 0 + u₁₂' * w 1) = (q₁ * r₁') * (q' * m) := by rw [hr₁', hm]
              _ = (q₁ * q') * (r₁' * m) := by ring
              _ = q * (r₁' * m) := by rw [← hq']
        have hrange := range_mulVec_unitDetRowBasis_diag hu_cop (q / q₁)
        have hmem : (∃ k : Fin 2 → ℤ, T₁ *ᵥ k = w) ↔ w ∈ Set.range (fun u : Fin 2 → ℤ ↦ T₁ *ᵥ u) :=
          Iff.rfl
        rw [hw0, hdvd_iff, hmem, hrange, Set.mem_ofPred_eq]
      have hrow1_eval : ∀ k : Fin 2 → ℤ, (Qt *ᵥ (T₁ *ᵥ k)) 1 = a * k 0 + b * k 1 := by
        intro k
        simp only [T₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
          Matrix.diagonal_apply, unitDetRowBasis_apply, Fin.reduceEq, ↓reduceIte]
        change Qt 1 0 * ((Int.gcdA u₁₁' u₁₂' * (q / q₁) + -u₁₂' * 0) * k 0 +
            (Int.gcdA u₁₁' u₁₂' * 0 + -u₁₂' * 1) * k 1) +
          Qt 1 1 * ((Int.gcdB u₁₁' u₁₂' * (q / q₁) + u₁₁' * 0) * k 0 +
            (Int.gcdB u₁₁' u₁₂' * 0 + u₁₁' * 1) * k 1) = a * k 0 + b * k 1
        rw [hb_eq_u]
        dsimp [a]
        ring
      have hbasis' : ratPreimageBasis Q = T₁ * T₂ :=
        hbasis.trans (Matrix.mul_assoc T₁
          (unitDetRowBasis (a / g_ab) (b / g_ab))
          (Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then q / g_abq else 1)))
      rw [hbasis']
      constructor
      · rintro ⟨u, rfl⟩
        dsimp only
        rw [← Matrix.mulVec_mulVec]
        have h0 : q ∣ (Qt *ᵥ (T₁ *ᵥ (T₂ *ᵥ u))) 0 :=
          (hrow0_iff (T₁ *ᵥ (T₂ *ᵥ u))).mpr ⟨T₂ *ᵥ u, rfl⟩
        have h1 : q ∣ (Qt *ᵥ (T₁ *ᵥ (T₂ *ᵥ u))) 1 := by
          rw [hrow1_eval]
          exact (hT₂_range (T₂ *ᵥ u)).mp ⟨u, rfl⟩
        intro i
        fin_cases i
        · change q ∣ (Qt *ᵥ (T₁ *ᵥ (T₂ *ᵥ u))) 0
          exact h0
        · change q ∣ (Qt *ᵥ (T₁ *ᵥ (T₂ *ᵥ u))) 1
          exact h1
      · intro hv
        obtain ⟨k, hk⟩ := (hrow0_iff v).mp (hv 0)
        have h1 : q ∣ a * k 0 + b * k 1 := by
          rw [← hrow1_eval k, hk]
          exact hv 1
        obtain ⟨u, hu⟩ := (hT₂_range k).mpr h1
        dsimp only at hu
        refine ⟨u, ?_⟩
        dsimp only
        rw [← Matrix.mulVec_mulVec, hu, hk]

/-- Any `T ∈ M₂(ℤ)` spanning `{v ∈ ℤ² | Q v ∈ ℤ²}` satisfies
`(T.det.natAbs : ℤ) = q_Q² / gcd(q_Q, |det Q̃|)` and `T = ratPreimageBasis Q * M` for some
`M ∈ GL₂(ℤ)`. -/
theorem natAbs_det_eq_of_range_mulVec_ratPreimage (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hT_range : Set.range (fun u : Fin 2 → ℤ ↦ T *ᵥ u) =
      {v : Fin 2 → ℤ | ∀ i, ∃ z : ℤ, (Q *ᵥ (Int.cast ∘ v)) i = z}) :
    (T.det.natAbs : ℤ) =
        ((ratGcd Q).den ^ 2 : ℤ) / Int.gcd ((ratGcd Q).den : ℤ) (primPart Q).det ∧
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ, |M.det| = 1 ∧ T = ratPreimageBasis Q * M := by
  set T₀ := ratPreimageBasis Q
  have hT₀_det : T₀.det =
      ((ratGcd Q).den ^ 2 : ℤ) / Int.gcd ((ratGcd Q).den : ℤ) (primPart Q).det :=
    det_ratPreimageBasis Q
  have hT₀_pos : 0 < T₀.det := by
    rw [hT₀_det]
    have hq_pos : (0 : ℤ) < (ratGcd Q).den := Int.natCast_pos.mpr (ratGcd Q).pos
    have hgcd_pos : (0 : ℤ) < Int.gcd ((ratGcd Q).den : ℤ) (primPart Q).det :=
      Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦
        hq_pos.ne' (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1))
    have hgcd_dvd :
        (Int.gcd ((ratGcd Q).den : ℤ) (primPart Q).det : ℤ) ∣ ((ratGcd Q).den ^ 2 : ℤ) :=
      dvd_trans (Int.gcd_dvd_left _ _) (dvd_pow_self _ (by decide))
    exact Int.ediv_pos_of_pos_of_dvd (sq_pos_of_pos hq_pos) hgcd_pos.le hgcd_dvd
  have hrange_eq : Set.range (fun u : Fin 2 → ℤ ↦ T *ᵥ u) =
      Set.range (fun u : Fin 2 → ℤ ↦ T₀ *ᵥ u) :=
    hT_range.trans (range_mulVec_ratPreimageBasis Q).symm
  obtain ⟨M, habs, hTM⟩ :=
    (range_mulVec_eq_iff_exists_unimodular T₀ T hT₀_pos.ne').mp hrange_eq
  refine ⟨?_, M, habs, hTM⟩
  have hT₀_abs : (T₀.det.natAbs : ℤ) = T₀.det := Int.natAbs_of_nonneg hT₀_pos.le
  calc
    (T.det.natAbs : ℤ) = ((T₀.det * M.det).natAbs : ℤ) := by rw [hTM, Matrix.det_mul]
    _ = (T₀.det.natAbs : ℤ) * |M.det| := by
        rw [Int.natAbs_mul, Nat.cast_mul, Int.abs_eq_natAbs]
    _ = T₀.det * 1 := by rw [hT₀_abs, habs]
    _ = ((ratGcd Q).den ^ 2 : ℤ) / Int.gcd ((ratGcd Q).den : ℤ) (primPart Q).det := by
        rw [mul_one, hT₀_det]

/-- Any `T ∈ M₂(ℤ)` with `0 < T.det` spanning `{v ∈ ℤ² | Q v ∈ ℤ²}` satisfies
`T.det = q_Q² / gcd(q_Q, |det Q̃|)` and `T = ratPreimageBasis Q * M` for some `M ∈ SL₂(ℤ)`. -/
theorem det_eq_of_range_mulVec_ratPreimage (Q : Matrix (Fin 2) (Fin 2) ℚ)
    {T : Matrix (Fin 2) (Fin 2) ℤ} (hT_pos : 0 < T.det)
    (hT_range : Set.range (fun u : Fin 2 → ℤ ↦ T *ᵥ u) =
      {v : Fin 2 → ℤ | ∀ i, ∃ z : ℤ, (Q *ᵥ (Int.cast ∘ v)) i = z}) :
    T.det = ((ratGcd Q).den ^ 2 : ℤ) / Int.gcd ((ratGcd Q).den : ℤ) (primPart Q).det ∧
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧ T = ratPreimageBasis Q * M := by
  obtain ⟨habs, M, hM_abs, hTM⟩ := natAbs_det_eq_of_range_mulVec_ratPreimage Q T hT_range
  have hT_abs : T.det = (T.det.natAbs : ℤ) := (Int.natAbs_of_nonneg hT_pos.le).symm
  have hT₀_pos : 0 < (ratPreimageBasis Q).det := by
    rw [det_ratPreimageBasis, ← habs]
    exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr hT_pos.ne')
  have hM_pos : 0 < M.det := by
    rw [hTM, Matrix.det_mul] at hT_pos
    nlinarith
  have hM1 : M.det = 1 := by
    rcases (abs_eq zero_le_one).mp hM_abs with h | h <;> omega
  exact ⟨hT_abs.trans habs, M, hM1, hTM⟩

end RationalPreimageLattice

end PaperLib.Matrix
