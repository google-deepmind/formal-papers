module

public import PaperLib.KnotTheory.BraidWord.Planarity
public import PaperLib.KnotTheory.JonesPolynomial.TorusLinks
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.KnotTheory.Markov.TristramLevine

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Canonical Seifert Matrix and Toeplitz Unitary Diagonalization of Two-Strand Torus Braids

This module constructs the canonical `m`-letter braid word `BraidWord.torusBraidWord m` for the
two-strand torus braid `MarkovBraid.twoStrand m = ⟨1, σ₀^m⟩`, identifies its `(m - 1) × (m - 1)`
lower-bidiagonal Toeplitz Seifert matrix `BraidWord.torusTwoSeifertMatrix (m - 1)`, and
diagonalizes its Hermitian Toeplitz tridiagonal Tristram--Levine form via phase-gauge conjugation
and the discrete sine transform `MarkovBraid.torusTwoUnitary`.

## Main declarations

* `TauCeti.BraidWord.torusBraidWord`, `TauCeti.BraidWord.usesAllLevels_torusBraidWord`,
  `TauCeti.BraidWord.isSeifertLoop_torusBraidWord_iff`,
  `TauCeti.BraidWord.seifertLoopsTorusBraidWordEquiv`,
  `TauCeti.BraidWord.torusTwoSeifertMatrix`,
  `TauCeti.BraidWord.submatrix_seifertMatrix_torusBraidWord`: canonical `m`-letter word `σ₀^m` and
  explicit `(m - 1) × (m - 1)` bidiagonal Toeplitz Seifert matrix.
* `TauCeti.MarkovBraid.tristramLevineSignature_twoStrand_one`: vanishing of the signature of
  `twoStrand m` at `ω = 1`.
* `TauCeti.MarkovBraid.torusTwoEigenvalue`, `TauCeti.MarkovBraid.torusTwoUnitary`,
  `TauCeti.MarkovBraid.conjTranspose_mul_torusTwoUnitary`,
  `TauCeti.MarkovBraid.isUnit_det_torusTwoUnitary`,
  `TauCeti.MarkovBraid.conjTranspose_torusTwoUnitary_mul_tristramLevineForm`: Toeplitz unitary
  diagonalization of `tristramLevineForm (torusTwoSeifertMatrix (m - 1))`.
-/

@[expose] public section

open scoped Finset Matrix ComplexConjugate Real
namespace TauCeti

/-! ### 1. Canonical word and bidiagonal Seifert matrix of two-strand torus braids -/

namespace BraidWord
open BraidGroup KnotTheory

/-- The `m`-letter positive two-strand torus braid word `[(0, 1), …, (0, 1)]` on `2` strands. -/
def torusBraidWord (m : ℕ) : BraidWord 2 := List.replicate m ((0 : Fin 1), (1 : ℤˣ))

/-- Defining equation for `BraidWord.torusBraidWord`. -/
theorem torusBraidWord_def (m : ℕ) :
    torusBraidWord m = List.replicate m ((0 : Fin 1), (1 : ℤˣ)) := rfl

/-- The word `torusBraidWord m` has length `m`. -/
@[simp, grind =] theorem length_torusBraidWord (m : ℕ) :
    List.length (α := Fin 1 × ℤˣ) (torusBraidWord m) = m := List.length_replicate

/-- The braid represented by `torusBraidWord m` is `sigma 0 ^ m`. -/
@[simp, grind =] theorem toBraid_torusBraidWord (m : ℕ) :
    (torusBraidWord m).toBraid = sigma 0 ^ m := by
  induction m with
  | zero => rw [torusBraidWord_def, List.replicate_zero, toBraid_nil, pow_zero]
  | succ m ih =>
    rw [torusBraidWord_def, List.replicate_succ, toBraid_cons, ← torusBraidWord_def, ih,
      Units.val_one, zpow_one, ← pow_succ']

/-- Whenever `1 ≤ m`, `torusBraidWord m` uses all generator levels (`Fin 1`). -/
theorem usesAllLevels_torusBraidWord {m : ℕ} (hm : 1 ≤ m) :
    (torusBraidWord m).UsesAllLevels := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [usesAllLevels_iff]
  intro i; fin_cases i
  exact ⟨((0 : Fin 1), (1 : ℤˣ)), by simp [torusBraidWord_def], rfl⟩

private lemma levelAt_torusBraidWord_of_lt {m k : ℕ} (hk : k < m) :
    (torusBraidWord m).levelAt k = some 0 := by
  rw [levelAt_def, torusBraidWord_def, List.getElem?_replicate,
    ite_eq_left_iff.mpr fun h ↦ absurd hk h]; rfl

private lemma signAt_torusBraidWord_of_lt {m k : ℕ} (hk : k < m) :
    (torusBraidWord m).signAt k = 1 := by
  rw [signAt_def, torusBraidWord_def, List.getElem?_replicate,
    ite_eq_left_iff.mpr fun h ↦ absurd hk h]; rfl

/-- Characterization of Seifert loops of `torusBraidWord m`: consecutive pairs `(a, a + 1)` with
`a + 1 < m`. -/
theorem isSeifertLoop_torusBraidWord_iff (m : ℕ) (p : ℕ × ℕ) :
    (torusBraidWord m).IsSeifertLoop p ↔ p.2 = p.1 + 1 ∧ p.1 + 1 < m := by
  rw [isSeifertLoop_iff, length_torusBraidWord]
  constructor
  · rintro ⟨hp12, hp2, -, hb⟩
    have heq : p.2 = p.1 + 1 := by
      by_contra hne
      have hk : p.1 + 1 < p.2 := by omega
      exact hb (p.1 + 1) hk (by omega)
        ((levelAt_torusBraidWord_of_lt (hk.trans hp2)).trans
          (levelAt_torusBraidWord_of_lt (hp12.trans hp2)).symm)
    exact ⟨heq, heq ▸ hp2⟩
  · rintro ⟨heq, hp2⟩
    refine ⟨by omega, by omega, ?_, fun k hk1 hk2 ↦ by omega⟩
    rw [heq, levelAt_torusBraidWord_of_lt hp2, levelAt_torusBraidWord_of_lt (by omega)]

/-- Ordered basis bijection `Fin (m - 1) ≃ (torusBraidWord m).seifertLoops` sending `a` to
`(a, a + 1)`. -/
def seifertLoopsTorusBraidWordEquiv (m : ℕ) :
    Fin (m - 1) ≃ (torusBraidWord m).seifertLoops where
  toFun a := ⟨(a.val, a.val + 1), (mem_seifertLoops _).2 <|
    (isSeifertLoop_torusBraidWord_iff m (a.val, a.val + 1)).2 ⟨rfl, by have := a.isLt; omega⟩⟩
  invFun p := ⟨p.val.1, by
    obtain ⟨_, hlt⟩ :=
        (isSeifertLoop_torusBraidWord_iff m p.val).1 ((mem_seifertLoops _).1 p.property)
    omega⟩
  left_inv a := by ext; rfl
  right_inv p := by
    obtain ⟨heq, _⟩ :=
        (isSeifertLoop_torusBraidWord_iff m p.val).1 ((mem_seifertLoops _).1 p.property)
    apply Subtype.ext; exact Prod.ext rfl heq.symm

/-- `seifertLoopsTorusBraidWordEquiv m` sends `a` to the consecutive loop `(a, a + 1)`. -/
@[simp] theorem seifertLoopsTorusBraidWordEquiv_apply (m : ℕ) (a : Fin (m - 1)) :
    (seifertLoopsTorusBraidWordEquiv m a : ℕ × ℕ) = (a.val, a.val + 1) := rfl

/-- The explicit `r × r` lower-bidiagonal Toeplitz integer Seifert matrix with `-1` on the main
diagonal, `1` on the first subdiagonal (`a = b + 1`), and `0` elsewhere. -/
def torusTwoSeifertMatrix (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun a b ↦ if a = b then -1 else if a.val = b.val + 1 then 1 else 0

/-- Defining formula for `BraidWord.torusTwoSeifertMatrix`. -/
theorem torusTwoSeifertMatrix_def (r : ℕ) :
    torusTwoSeifertMatrix r =
      Matrix.of fun a b ↦ if a = b then -1 else if a.val = b.val + 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `BraidWord.torusTwoSeifertMatrix`. -/
@[simp, grind =] theorem torusTwoSeifertMatrix_apply (r : ℕ) (a b : Fin r) :
    torusTwoSeifertMatrix r a b = if a = b then -1 else if a.val = b.val + 1 then 1 else 0 := rfl

/-- **Seifert matrix of `torusBraidWord m`** in the ordered loop basis:
`torusTwoSeifertMatrix (m - 1)`. -/
theorem submatrix_seifertMatrix_torusBraidWord (m : ℕ) :
    (torusBraidWord m).seifertMatrix.submatrix (seifertLoopsTorusBraidWordEquiv m)
      (seifertLoopsTorusBraidWordEquiv m) = torusTwoSeifertMatrix (m - 1) := by
  ext a b
  have ha := a.isLt; have hb := b.isLt
  have ha1 : a.val < m := by omega
  have ha2 : a.val + 1 < m := by omega
  have hb1 : b.val < m := by omega
  have heq : (seifertLoopsTorusBraidWordEquiv m a = seifertLoopsTorusBraidWordEquiv m b) ↔ a = b :=
    (seifertLoopsTorusBraidWordEquiv m).injective.eq_iff
  simp only [Matrix.submatrix_apply, seifertMatrix_apply, heq,
    seifertLoopsTorusBraidWordEquiv_apply, torusTwoSeifertMatrix_apply,
    levelAt_torusBraidWord_of_lt ha1, levelAt_torusBraidWord_of_lt hb1,
    signAt_torusBraidWord_of_lt ha1, signAt_torusBraidWord_of_lt ha2, ↓reduceIte]
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ↓reduceIte]
    by_cases hsub : a.val = b.val + 1
    · have h1 : ¬ a.val + 1 = b.val := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_left_iff.mpr fun h ↦ absurd hsub.symm h,
        ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
    · have h2 : ¬ b.val + 1 = a.val := by omega
      simp only [hsub, h2, ↓reduceIte]
      by_cases hsup : a.val + 1 = b.val <;> simp [hsup]

end BraidWord

/-! ### 2. Toeplitz unitary diagonalization via discrete sine transform -/

namespace MarkovBraid
open BraidGroup BraidWord KnotTheory

/-- At `ω = 1`, `(twoStrand m).tristramLevineSignature 1 = 0` for every integer `m`. -/
@[simp, grind =] theorem tristramLevineSignature_twoStrand_one (m : ℤ) :
    (twoStrand m).tristramLevineSignature 1 = 0 := by
  obtain ⟨w, hw⟩ := toBraid_surjective (twoStrand m).braid
  rw [tristramLevineSignature_eq_of_toBraid_eq hw, KnotTheory.tristramLevineSignature_one]

/-- The `j`-th real eigenvalue (`j : Fin (m - 1)`, representing index `j + 1`) of the Hermitian
Tristram--Levine form of `twoStrand m` at `ω : Circle`:
`λ_{j+1}(ω) = 4 c(ω) (cos ((j + 1) π / m) - c(ω))` where `c(ω) = ‖1 - ω‖ / 2`. -/
noncomputable def torusTwoEigenvalue (m : ℕ) (ω : Circle) (j : Fin (m - 1)) : ℝ :=
  4 * (‖(1 : ℂ) - (ω : ℂ)‖ / 2) *
    (Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / m) - ‖(1 : ℂ) - (ω : ℂ)‖ / 2)

/-- Defining formula for `MarkovBraid.torusTwoEigenvalue`. -/
theorem torusTwoEigenvalue_def (m : ℕ) (ω : Circle) (j : Fin (m - 1)) :
    torusTwoEigenvalue m ω j = 4 * (‖(1 : ℂ) - (ω : ℂ)‖ / 2) *
      (Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / m) - ‖(1 : ℂ) - (ω : ℂ)‖ / 2) := rfl

/-- The `(m - 1) × (m - 1)` unitary matrix `U(m, ω) = D_φ * S` diagonalizing the Toeplitz
tridiagonal Tristram--Levine form of `twoStrand m` (`ω ≠ 1`), combining the unit-modulus phase
powers `((1 - ω) / ‖1 - ω‖) ^ a` with the discrete sine transform
`√(2 / m) sin((a+1)(j+1)π / m)`. -/
noncomputable def torusTwoUnitary (m : ℕ) (ω : Circle) : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ :=
  Matrix.of fun a j ↦
    (((1 : ℂ) - (ω : ℂ)) / (‖(1 : ℂ) - (ω : ℂ)‖ : ℂ)) ^ a.val *
      ((Real.sqrt (2 / (m : ℝ)) *
        Real.sin (((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m) : ℝ) : ℂ)

/-- Entrywise defining formula for `MarkovBraid.torusTwoUnitary`. -/
theorem torusTwoUnitary_def (m : ℕ) (ω : Circle) (a j : Fin (m - 1)) :
    torusTwoUnitary m ω a j =
      (((1 : ℂ) - (ω : ℂ)) / (‖(1 : ℂ) - (ω : ℂ)‖ : ℂ)) ^ a.val *
        ((Real.sqrt (2 / (m : ℝ)) *
          Real.sin (((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m) : ℝ) : ℂ) := rfl

private lemma sum_cos_step_eq_neg_one {m k : ℕ} (hm : 2 ≤ m) (hk0 : 0 < k) (hkm : k < 2 * m) :
    ∑ a : Fin (m - 1), Real.cos (((a.val + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / m)) =
      if Even k then -1 else 0 := by
  set α : ℝ := (k : ℝ) * Real.pi / m
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsin_half : Real.sin (α / 2) ≠ 0 := by
    have hpos : 0 < α / 2 := by positivity
    have hlt : α / 2 < Real.pi := by
      simp only [α]
      rw [div_div, div_lt_iff₀ (by positivity)]
      have : (k : ℝ) < 2 * m := by exact_mod_cast hkm
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have hsum_range : ∑ n ∈ Finset.range m, Real.cos (α * n) =
      Real.sin ((m : ℝ) * α / 2) * Real.cos (((m : ℝ) - 1) * α / 2) / Real.sin (α / 2) := by
    simpa using Real.sum_cos m (a := α) (fun z hz ↦ hsin_half <| by
      rw [hz, show (z : ℝ) * (2 * Real.pi) / 2 = 0 + z * Real.pi by ring,
        Real.sin_add_int_mul_pi, Real.sin_zero, mul_zero]) 0
  have hma : (m : ℝ) * α = (k : ℝ) * Real.pi := by
    simp only [α]; field_simp [hm_pos.ne']
  have hrhs : Real.sin ((m : ℝ) * α / 2) * Real.cos (((m : ℝ) - 1) * α / 2) / Real.sin (α / 2) =
      if Even k then 0 else 1 := by
    rw [hma]
    by_cases hev : Even k
    · simp only [hev, ↓reduceIte]
      obtain ⟨q, rfl⟩ := hev
      rw [show ((q + q : ℕ) : ℝ) * Real.pi / 2 = 0 + (q : ℝ) * Real.pi by push_cast; ring,
        Real.sin_add_nat_mul_pi, Real.sin_zero, mul_zero, zero_mul, zero_div]
    · simp only [hev, ↓reduceIte]
      obtain ⟨q, rfl⟩ := Nat.not_even_iff_odd.mp hev
      have hprod : 2 * (Real.sin (((2 * q + 1 : ℕ) : ℝ) * Real.pi / 2) *
          Real.cos (((m : ℝ) - 1) * α / 2)) = 2 * Real.sin (α / 2) := by
        calc 2 * (Real.sin (((2 * q + 1 : ℕ) : ℝ) * Real.pi / 2) *
              Real.cos (((m : ℝ) - 1) * α / 2))
            = Real.sin (((2 * q + 1 : ℕ) : ℝ) * Real.pi / 2 + ((m : ℝ) - 1) * α / 2) +
                Real.sin (((2 * q + 1 : ℕ) : ℝ) * Real.pi / 2 - ((m : ℝ) - 1) * α / 2) := by
              rw [Real.sin_add, Real.sin_sub]; ring
          _ = Real.sin (-(α / 2) + ((2 * q + 1 : ℕ) : ℝ) * Real.pi) +
                Real.sin (α / 2) := by
              congr 2
              · linear_combination hma / 2
              · linear_combination -hma / 2
          _ = (-1 : ℝ) ^ (2 * q + 1) * Real.sin (-(α / 2)) + Real.sin (α / 2) := by
              rw [Real.sin_add_nat_mul_pi]
          _ = 2 * Real.sin (α / 2) := by
              rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, Real.sin_neg]
              ring
      rw [div_eq_one_iff_eq hsin_half]; linarith
  have hsplit : ∑ n ∈ Finset.range m, Real.cos (α * n) =
      1 + ∑ a : Fin (m - 1), Real.cos (((a.val + 1 : ℕ) : ℝ) * α) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hr' : m - 1 = r := by omega
    rw [hr', hr, Finset.sum_range_succ', Nat.cast_zero, mul_zero, Real.cos_zero, add_comm,
      ← Fin.sum_univ_eq_sum_range]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1; push_cast; ring
  rw [hsplit, hrhs] at hsum_range
  by_cases hev : Even k <;> simp only [hev, ↓reduceIte] at hsum_range ⊢ <;> linarith

private lemma discrete_sine_orthogonality {m : ℕ} (hm : 2 ≤ m) (i j : Fin (m - 1)) :
    ∑ a : Fin (m - 1),
      (Real.sqrt (2 / (m : ℝ)) *
        Real.sin (((a.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / m)) *
      (Real.sqrt (2 / (m : ℝ)) *
        Real.sin (((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)) =
      if i = j then 1 else 0 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsq : Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ)) = 2 / (m : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hterm (a : Fin (m - 1)) :
      (Real.sqrt (2 / (m : ℝ)) *
        Real.sin (((a.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / m)) *
      (Real.sqrt (2 / (m : ℝ)) *
        Real.sin (((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)) =
      (1 / (m : ℝ)) *
        (Real.cos (((a.val + 1 : ℕ) : ℝ) * (((i.val : ℝ) - (j.val : ℝ)) * Real.pi / m)) -
         Real.cos (((a.val + 1 : ℕ) : ℝ) * (((i.val + j.val + 2 : ℕ) : ℝ) * Real.pi / m))) := by
    set s₁ := Real.sin (((a.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / m)
    set s₂ := Real.sin (((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)
    have h2 : 2 * (s₁ * s₂) =
        Real.cos (((a.val + 1 : ℕ) : ℝ) * (((i.val : ℝ) - (j.val : ℝ)) * Real.pi / m)) -
        Real.cos (((a.val + 1 : ℕ) : ℝ) * (((i.val + j.val + 2 : ℕ) : ℝ) * Real.pi / m)) := by
      have hc1 := Real.cos_sub (((a.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / m)
        (((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)
      have hc2 := Real.cos_add (((a.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / m)
        (((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)
      have heq1 : ((a.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / m -
          ((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m =
          ((a.val + 1 : ℕ) : ℝ) * (((i.val : ℝ) - (j.val : ℝ)) * Real.pi / m) := by push_cast; ring
      have heq2 : ((a.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / m +
          ((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m =
          ((a.val + 1 : ℕ) : ℝ) * (((i.val + j.val + 2 : ℕ) : ℝ) * Real.pi / m) := by
              push_cast; ring
      rw [heq1] at hc1; rw [heq2] at hc2; linarith
    calc (Real.sqrt (2 / (m : ℝ)) * s₁) * (Real.sqrt (2 / (m : ℝ)) * s₂)
        = (Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ))) * (s₁ * s₂) := by ring
      _ = (1 / (m : ℝ)) * (2 * (s₁ * s₂)) := by rw [hsq]; ring
      _ = _ := by rw [h2]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hi := i.isLt; have hj := j.isLt
  have hsum_plus := sum_cos_step_eq_neg_one hm (k := i.val + j.val + 2) (by omega) (by omega)
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, zero_mul, zero_div, mul_zero, Real.cos_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ↓reduceIte]
    have hev : Even (i.val + i.val + 2) := ⟨i.val + 1, by omega⟩
    simp only [hsum_plus, hev, ↓reduceIte]
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
    rw [hm1]; field_simp [hm_pos.ne']; ring
  · simp only [hij, ↓reduceIte]
    have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hdiff_sum : ∑ a : Fin (m - 1),
        Real.cos (((a.val + 1 : ℕ) : ℝ) * (((i.val : ℝ) - (j.val : ℝ)) * Real.pi / m)) =
        if Even (i.val + j.val + 2) then -1 else 0 := by
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hcos_eq (a : Fin (m - 1)) :
            Real.cos (((a.val + 1 : ℕ) : ℝ) * (((i.val : ℝ) - (j.val : ℝ)) * Real.pi / m)) =
              Real.cos (((a.val + 1 : ℕ) : ℝ) * (((j.val - i.val : ℕ) : ℝ) * Real.pi / m)) := by
          rw [← Real.cos_neg]; congr 1
          have hsub : ((j.val - i.val : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) := Nat.cast_sub hlt.le
          rw [hsub]; ring
        simp_rw [hcos_eq]
        rw [sum_cos_step_eq_neg_one hm (k := j.val - i.val) (by omega) (by omega)]
        have hev_iff : Even (j.val - i.val) ↔ Even (i.val + j.val + 2) := by
          rw [Nat.even_iff, Nat.even_iff]; omega
        simp only [hev_iff]
      · have hcos_eq (a : Fin (m - 1)) :
            Real.cos (((a.val + 1 : ℕ) : ℝ) * (((i.val : ℝ) - (j.val : ℝ)) * Real.pi / m)) =
              Real.cos (((a.val + 1 : ℕ) : ℝ) * (((i.val - j.val : ℕ) : ℝ) * Real.pi / m)) := by
          congr 1
          have hsub : ((i.val - j.val : ℕ) : ℝ) = (i.val : ℝ) - (j.val : ℝ) := Nat.cast_sub hgt.le
          rw [hsub]
        simp_rw [hcos_eq]
        rw [sum_cos_step_eq_neg_one hm (k := i.val - j.val) (by omega) (by omega)]
        have hev_iff : Even (i.val - j.val) ↔ Even (i.val + j.val + 2) := by
          rw [Nat.even_iff, Nat.even_iff]; omega
        simp only [hev_iff]
    rw [hdiff_sum, hsum_plus, sub_self, mul_zero]

/-- **Unitarity of `torusTwoUnitary`**: away from `ω = 1`,
`(torusTwoUnitary m ω)ᴴ * torusTwoUnitary m ω = 1`. -/
theorem conjTranspose_mul_torusTwoUnitary {m : ℕ} {ω : Circle} (hω : ω ≠ 1) :
    (torusTwoUnitary m ω)ᴴ * torusTwoUnitary m ω = 1 := by
  rcases lt_or_ge m 2 with hm1 | hm2
  · have h0 : m - 1 = 0 := by omega
    ext i j; exact Fin.elim0 (Fin.cast h0 i)
  · have hne : (1 : ℂ) - (ω : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hω (Circle.ext h.symm)
    have hnrm : (‖(1 : ℂ) - (ω : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
    set φ : ℂ := ((1 : ℂ) - (ω : ℂ)) / (‖(1 : ℂ) - (ω : ℂ)‖ : ℂ)
    have hφ : conj φ * φ = 1 := by
      simp only [φ, map_div₀, Complex.conj_ofReal]
      rw [div_mul_div_comm, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, ← sq,
        div_self (pow_ne_zero 2 hnrm)]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm (a : Fin (m - 1)) :
        ((torusTwoUnitary m ω)ᴴ i a) * torusTwoUnitary m ω a j =
        (((Real.sqrt (2 / (m : ℝ)) *
            Real.sin (((a.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / m)) *
          (Real.sqrt (2 / (m : ℝ)) *
            Real.sin (((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)) : ℝ) : ℂ) := by
      have hp : (conj φ) ^ a.val * φ ^ a.val = 1 := by rw [← mul_pow, hφ, one_pow]
      rw [Matrix.conjTranspose_apply, RCLike.star_def, torusTwoUnitary_def, torusTwoUnitary_def]
      generalize (Real.sqrt (2 / (m : ℝ)) *
        Real.sin (((a.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * Real.pi / m)) = x₁
      generalize (Real.sqrt (2 / (m : ℝ)) *
        Real.sin (((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)) = x₂
      rw [map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_mul]
      change ((conj φ) ^ a.val * (x₁ : ℂ)) * (φ ^ a.val * (x₂ : ℂ)) = (x₁ : ℂ) * (x₂ : ℂ)
      linear_combination ((x₁ : ℂ) * (x₂ : ℂ)) * hp
    simp_rw [hterm, ← Complex.ofReal_sum, discrete_sine_orthogonality hm2 i j]
    split_ifs <;> simp

/-- Away from `ω = 1`, `torusTwoUnitary m ω` has unit determinant. -/
theorem isUnit_det_torusTwoUnitary {m : ℕ} {ω : Circle} (hω : ω ≠ 1) :
    IsUnit (torusTwoUnitary m ω).det := by
  have h := congrArg Matrix.det (conjTranspose_mul_torusTwoUnitary (m := m) hω)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact .of_mul_eq_one_right _ h

private lemma chebyshev_sine_step (m : ℕ) (a j : ℕ) :
    (if a = 0 then (0 : ℝ) else Real.sin ((a : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / m)) +
      (if a + 2 = m then 0 else Real.sin (((a + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / m)) =
      2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / m) *
        Real.sin (((a + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / m) := by
  set θ : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / m
  have h1 : (if a = 0 then (0 : ℝ) else Real.sin ((a : ℝ) * θ)) = Real.sin ((a : ℝ) * θ) := by
    split_ifs with h0
    · subst h0; simp
    · rfl
  have h2 : (if a + 2 = m then (0 : ℝ) else Real.sin (((a + 2 : ℕ) : ℝ) * θ)) =
      Real.sin (((a + 2 : ℕ) : ℝ) * θ) := by
    split_ifs with hm
    · rw [hm, show (m : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * Real.pi by
        simp only [θ]; rcases eq_or_ne m 0 with rfl | hne; · simp at hm
        field_simp [show (m : ℝ) ≠ 0 by positivity],
        show ((j + 1 : ℕ) : ℝ) * Real.pi = 0 + ((j + 1 : ℕ) : ℝ) * Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.sin_zero, mul_zero]
    · rfl
  have heq1 : (a : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / m = (a : ℝ) * θ := by simp only [θ]; ring
  have heq2 : ((a + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / m = ((a + 2 : ℕ) : ℝ) * θ := by
    simp only [θ]; ring
  have heq3 : ((a + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / m = ((a + 1 : ℕ) : ℝ) * θ := by
    simp only [θ]; ring
  rw [heq1, heq2, heq3, h1, h2]
  have hs1 := Real.sin_sub (((a + 1 : ℕ) : ℝ) * θ) θ
  have hs2 := Real.sin_add (((a + 1 : ℕ) : ℝ) * θ) θ
  have ha1 : ((a + 1 : ℕ) : ℝ) * θ - θ = (a : ℝ) * θ := by push_cast; ring
  have ha2 : ((a + 1 : ℕ) : ℝ) * θ + θ = ((a + 2 : ℕ) : ℝ) * θ := by push_cast; ring
  rw [ha1] at hs1; rw [ha2] at hs2; linarith

private lemma mul_torusTwoUnitary_apply {m : ℕ} {ω : Circle} (hω : ω ≠ 1)
    (a j : Fin (m - 1)) :
    (tristramLevineForm ((torusTwoSeifertMatrix (m - 1)).map ((↑) : ℤ → ℝ)) (ω : ℂ) *
      torusTwoUnitary m ω) a j =
      (torusTwoEigenvalue m ω j : ℂ) * torusTwoUnitary m ω a j := by
  have hm2 : 2 ≤ m := by have := a.isLt; omega
  have hne : (1 : ℂ) - (ω : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hω (Circle.ext h.symm)
  have hnrm : (‖(1 : ℂ) - (ω : ℂ)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  set c : ℝ := ‖(1 : ℂ) - (ω : ℂ)‖ / 2
  set φ : ℂ := ((1 : ℂ) - (ω : ℂ)) / (‖(1 : ℂ) - (ω : ℂ)‖ : ℂ)
  have h2c : (2 * c : ℝ) = ‖(1 : ℂ) - (ω : ℂ)‖ := by simp only [c]; ring
  have h1w : (1 : ℂ) - (ω : ℂ) = ((2 * c : ℝ) : ℂ) * φ := by
    rw [h2c]; simp only [φ]; exact (mul_div_cancel₀ _ hnrm).symm
  have hφ_conj : conj φ * φ = 1 := by
    simp only [φ, map_div₀, Complex.conj_ofReal]
    rw [div_mul_div_comm, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, ← sq,
      div_self (pow_ne_zero 2 hnrm)]
  have h1cw : (1 : ℂ) - conj (ω : ℂ) = ((2 * c : ℝ) : ℂ) * conj φ := by
    have hc := congrArg conj h1w
    rwa [map_sub, map_one, map_mul, Complex.conj_ofReal] at hc
  have hdiag : -((1 : ℂ) - (ω : ℂ)) - ((1 : ℂ) - conj (ω : ℂ)) = ((-4 * c ^ 2 : ℝ) : ℂ) := by
    have hsq := Complex.norm_sub_one_sq_eq_of_norm_eq_one ω.norm_coe
    rw [norm_sub_rev (ω : ℂ) 1] at hsq
    have h4c : (-4 * c ^ 2 : ℝ) = -2 * (1 - (ω : ℂ).re) := by simp only [c]; linarith
    have hadd := Complex.add_conj (ω : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hadd
    rw [h4c, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sub,
      Complex.ofReal_one]
    linear_combination hadd
  rw [Matrix.mul_apply]
  have hrow (b : Fin (m - 1)) :
      tristramLevineForm ((torusTwoSeifertMatrix (m - 1)).map ((↑) : ℤ → ℝ)) (ω : ℂ) a b *
        torusTwoUnitary m ω b j =
      if b = a then ((-4 * c ^ 2 : ℝ) : ℂ) * torusTwoUnitary m ω b j
      else if a.val = b.val + 1 then ((1 : ℂ) - (ω : ℂ)) * torusTwoUnitary m ω b j
      else if b.val = a.val + 1 then ((1 : ℂ) - conj (ω : ℂ)) * torusTwoUnitary m ω b j
      else 0 := by
    rw [tristramLevineForm_apply]
    simp only [Matrix.map_apply, torusTwoSeifertMatrix_apply]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte, Int.cast_neg, Int.cast_one, Complex.ofReal_neg,
        Complex.ofReal_one, mul_neg, mul_one, ← hdiag]
      ring
    · have hab : a ≠ b := Ne.symm hba
      simp only [hba, hab, ↓reduceIte]
      by_cases hsub : a.val = b.val + 1
      · have hsup : ¬ b.val = b.val + 1 + 1 := by omega
        simp only [hsub, hsup, ↓reduceIte]; simp
      · simp only [hsub, ↓reduceIte]
        by_cases hsup : b.val = a.val + 1 <;> simp only [hsup, ↓reduceIte] <;> simp
  simp_rw [hrow]
  have hsum_split :
      (∑ b : Fin (m - 1),
        if b = a then ((-4 * c ^ 2 : ℝ) : ℂ) * torusTwoUnitary m ω b j
        else if a.val = b.val + 1 then ((1 : ℂ) - (ω : ℂ)) * torusTwoUnitary m ω b j
        else if b.val = a.val + 1 then ((1 : ℂ) - conj (ω : ℂ)) * torusTwoUnitary m ω b j
        else 0) =
      ((-4 * c ^ 2 : ℝ) : ℂ) * torusTwoUnitary m ω a j +
      (∑ b : Fin (m - 1),
        if a.val = b.val + 1 then ((1 : ℂ) - (ω : ℂ)) * torusTwoUnitary m ω b j else 0) +
      (∑ b : Fin (m - 1),
        if b.val = a.val + 1 then ((1 : ℂ) - conj (ω : ℂ)) * torusTwoUnitary m ω b j else 0) := by
    have ha_sum : ((-4 * c ^ 2 : ℝ) : ℂ) * torusTwoUnitary m ω a j =
        ∑ b : Fin (m - 1),
          if b = a then ((-4 * c ^ 2 : ℝ) : ℂ) * torusTwoUnitary m ω b j else 0 := by
      simp
    rw [ha_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hba : b = a
    · subst hba
      have h1 : ¬ b.val = b.val + 1 := by omega
      simp only [↓reduceIte, h1, add_zero]
    · simp only [hba, ↓reduceIte, zero_add]
      by_cases hsub : a.val = b.val + 1
      · have hsup : ¬ b.val = b.val + 1 + 1 := by omega
        simp only [hsub, hsup, ↓reduceIte, add_zero]
      · simp only [hsub, ↓reduceIte, zero_add]
  rw [hsum_split]
  set r2m : ℝ := Real.sqrt (2 / (m : ℝ))
  have hsub_eval :
      (∑ b : Fin (m - 1),
        if a.val = b.val + 1 then ((1 : ℂ) - (ω : ℂ)) * torusTwoUnitary m ω b j else 0) =
      φ ^ a.val * ((2 * c * r2m *
        (if a.val = 0 then 0
         else Real.sin ((a.val : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)) : ℝ) : ℂ) := by
    by_cases ha0 : a.val = 0
    · simp [ha0]
    · let b₀ : Fin (m - 1) := ⟨a.val - 1, by omega⟩
      have hb_iff (b : Fin (m - 1)) : a.val = b.val + 1 ↔ b = b₀ := by
        rw [Fin.ext_iff]; dsimp only [b₀]; omega
      simp_rw [hb_iff]
      rw [Finset.sum_ite_eq' Finset.univ b₀]
      simp only [Finset.mem_univ, ↓reduceIte, ha0, h1w]
      have hu : torusTwoUnitary m ω b₀ j =
          φ ^ (a.val - 1) *
            ((r2m * Real.sin ((a.val : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m) : ℝ) : ℂ) := by
        rw [torusTwoUnitary_def]; dsimp only [b₀, r2m]
        rw [show a.val - 1 + 1 = a.val by omega]
      have hp : φ * φ ^ (a.val - 1) = φ ^ a.val := by
        conv_rhs => rw [show a.val = (a.val - 1) + 1 by omega, pow_succ']
      rw [hu]
      generalize Real.sin ((a.val : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m) = sv
      push_cast
      linear_combination (2 * (c : ℂ) * (r2m : ℂ) * (sv : ℂ)) * hp
  have hsup_eval :
      (∑ b : Fin (m - 1),
        if b.val = a.val + 1 then ((1 : ℂ) - conj (ω : ℂ)) * torusTwoUnitary m ω b j else 0) =
      φ ^ a.val * ((2 * c * r2m *
        (if a.val + 2 = m then 0
         else Real.sin (((a.val + 2 : ℕ) : ℝ) * ((j.val +
             1 : ℕ) : ℝ) * Real.pi / m)) : ℝ) : ℂ) := by
    have ha_lt := a.isLt
    by_cases ham : a.val + 2 = m
    · have hnone (b : Fin (m - 1)) : ¬ b.val = a.val + 1 := by have := b.isLt; omega
      simp [ham, hnone]
    · let b₁ : Fin (m - 1) := ⟨a.val + 1, by omega⟩
      have hb_iff (b : Fin (m - 1)) : b.val = a.val + 1 ↔ b = b₁ := by rw [Fin.ext_iff]
      simp_rw [hb_iff]
      rw [Finset.sum_ite_eq' Finset.univ b₁]
      simp only [Finset.mem_univ, ↓reduceIte, ham, h1cw]
      have hu : torusTwoUnitary m ω b₁ j =
          φ ^ (a.val + 1) *
            ((r2m * Real.sin (((a.val + 2 : ℕ) : ℝ) * ((j.val +
                1 : ℕ) : ℝ) * Real.pi / m) : ℝ) : ℂ) :=
        rfl
      have hp : conj φ * φ ^ (a.val + 1) = φ ^ a.val := by
        rw [pow_succ', ← mul_assoc, hφ_conj, one_mul]
      rw [hu]
      generalize Real.sin (((a.val + 2 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m) = sv
      push_cast
      linear_combination (2 * (c : ℂ) * (r2m : ℂ) * (sv : ℂ)) * hp
  rw [hsub_eval, hsup_eval]
  have hu_a : torusTwoUnitary m ω a j =
      φ ^ a.val *
        ((r2m * Real.sin (((a.val + 1 : ℕ) : ℝ) * ((j.val +
            1 : ℕ) : ℝ) * Real.pi / m) : ℝ) : ℂ) := rfl
  rw [hu_a]
  have hcheb := chebyshev_sine_step m a.val j.val
  have hreal_eq :
      (-4 * c ^ 2) * (r2m * Real.sin (((a.val + 1 : ℕ) : ℝ) * ((j.val +
          1 : ℕ) : ℝ) * Real.pi / m)) +
      2 * c * r2m *
        (if a.val = 0 then 0 else Real.sin ((a.val : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)) +
      2 * c * r2m * (if a.val + 2 = m then 0
        else Real.sin (((a.val + 2 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)) =
      torusTwoEigenvalue m ω j *
        (r2m * Real.sin (((a.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / m)) := by
    rw [torusTwoEigenvalue_def]
    change _ = 4 * c * (Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / m) - c) * _
    linear_combination 2 * c * r2m * hcheb
  have hcast := congrArg (fun r : ℝ ↦ φ ^ a.val * (r : ℂ)) hreal_eq
  push_cast at hcast ⊢
  linear_combination hcast

/-- **Toeplitz unitary diagonalization of the two-strand torus Tristram--Levine form**: for `ω ≠ 1`,
`(torusTwoUnitary m ω)ᴴ * H_{V_m}(ω) * torusTwoUnitary m ω = diag(torusTwoEigenvalue m ω)`. -/
theorem conjTranspose_torusTwoUnitary_mul_tristramLevineForm {m : ℕ} {ω : Circle} (hω : ω ≠ 1) :
    (torusTwoUnitary m ω)ᴴ *
      tristramLevineForm ((torusTwoSeifertMatrix (m - 1)).map ((↑) : ℤ → ℝ)) (ω : ℂ) *
      torusTwoUnitary m ω =
      (Matrix.diagonal (torusTwoEigenvalue m ω)).map ((↑) : ℝ → ℂ) := by
  have hmul : tristramLevineForm ((torusTwoSeifertMatrix (m - 1)).map ((↑) : ℤ → ℝ)) (ω : ℂ) *
      torusTwoUnitary m ω =
      torusTwoUnitary m ω * (Matrix.diagonal (torusTwoEigenvalue m ω)).map ((↑) : ℝ → ℂ) := by
    ext a j
    rw [mul_torusTwoUnitary_apply hω, Matrix.diagonal_map (by simp), Matrix.mul_diagonal, mul_comm]
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, conjTranspose_mul_torusTwoUnitary hω,
    Matrix.one_mul]

end MarkovBraid
end TauCeti
