module

public import PaperLib.Algebra.ContinuedFractions.PurePeriodic
public import Mathlib.NumberTheory.NumberField.Units.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Multiplier Orders and Fundamental Units of Purely Periodic Continued Fractions

Develops the multiplier ring `Real.multiplierSubring ξ` of the lattice `ℤ ⊕ ℤ ξ ⊆ ℝ` and proves
that for any purely periodic quadratic irrational `ξ` of primitive period `N`, the period unit
`Real.periodUnit ξ N = q_{N-1} ξ + q_{N-2} = ∏_{i=0}^{N-1} ξᵢ` is the fundamental unit (`> 1`)
generating all units of `Real.multiplierSubring ξ`, and embeds as a unit of norm `(-1)^N` in the
ring of integers `𝓞 (IntermediateField.adjoin ℚ {ξ})`:

1. **Multiplier subring (`Real.multiplierSubring`)**: intrinsic characterization
   `x ∈ ℤ + ℤ ξ ∧ x ξ ∈ ℤ + ℤ ξ`, unique `2 × 2` integer representation matrix
   `Real.multiplierMatrix`, integrality, embedding into the quadratic field
   `IntermediateField.adjoin ℚ {ξ}` (`[NumberField]`), and norm identification
   `Algebra.norm ℚ = det (multiplierMatrix)`.
2. **Period unit (`Real.periodUnit`)**: positivity `1 < Real.periodUnit ξ N`, complete-quotient
   product formula `Real.periodUnit ξ N = ∏ i ∈ Finset.range N, Dynamics.cfIter ξ i`, Galois
   norm `u * conj(u) = (-1)^N`, membership and invertibility in `Real.multiplierSubring ξ`, and
   embedding into `(𝓞 K)ˣ`.
3. **Fundamental unit theorem (`Real.exists_pow_eq_periodUnit_of_isPrimitivePeriod`)**: via
   `GenContFract.isReducedMatrix_of_eigen_slopes` and `GenContFract.cfMatrixProd_injective_of_pos`,
   every unit `v > 1` in `Real.multiplierSubring ξ` is a positive integer power `u ^ t` (`t ≥ 1`)
   of `Real.periodUnit ξ N` when `N` is the primitive period.

## Main declarations

- `Real.multiplierSubring`, `Real.multiplierSubring_def`, `Real.mem_multiplierSubring_iff`,
  `Real.multiplierMatrix`, `Real.multiplierMatrix_mulVec`,
  `Real.isIntegral_int_of_mem_multiplierSubring`, `Real.mem_adjoin_of_mem_multiplierSubring`,
  `Real.numberField_adjoin_of_isQuadraticIrrational`,
  `Real.finrank_adjoin_of_isQuadraticIrrational`, `Real.multiplierToIntRing`,
  `Real.multiplierUnitsToFieldUnits`, `Real.norm_multiplierToIntRing`.
- `Real.periodUnit`, `Real.periodUnit_def`, `Real.one_lt_periodUnit`,
  `Real.periodUnit_eq_prod_cfIter`, `Real.periodUnit_mul_conj`,
  `Real.periodUnit_mem_multiplierSubring`, `Real.isUnit_periodUnit_multiplierSubring`,
  `Real.norm_periodUnit_eq_neg_one_pow`.
- `Real.exists_pow_eq_periodUnit_of_isPrimitivePeriod`,
  `Real.exists_zpow_eq_or_neg_periodUnit_of_isPrimitivePeriod`.
- Witnesses: `Real.goldenRatio_periodUnit_witness`,
  `Real.two_add_sqrt_five_isPurelyPeriodicWith_one`,
  `Real.two_add_sqrt_five_multiplier_witness`.

## References

* Kevin Calderon, Nikita Kalinin, *Weighted error-sum identities for periodic continued
  fractions and their generalizations*, arXiv:2601.07862 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Matrix NumberField

namespace Real

/-! ### 1. Multiplier Subring and Quadratic-Field Embedding -/

section MultiplierSubring

private lemma mem_addSubgroup_closure_pair_iff (a b x : ℝ) :
    x ∈ AddSubgroup.closure ({a, b} : Set ℝ) ↔
      ∃ m n : ℤ, x = (m : ℝ) * a + (n : ℝ) * b := by
  constructor
  · intro hx
    refine AddSubgroup.closure_induction (p := fun y _ ↦ ∃ m n : ℤ, y = (m : ℝ) * a + (n : ℝ) * b)
      (fun y hy ↦ ?_) ⟨0, 0, by simp⟩
      (fun _ _ _ _ ⟨m₁, n₁, h₁⟩ ⟨m₂, n₂, h₂⟩ ↦ ⟨m₁ + m₂, n₁ + n₂, by push_cast; linarith⟩)
      (fun _ _ ⟨m, n, h⟩ ↦ ⟨-m, -n, by push_cast; linarith⟩) hx
    rcases Set.mem_insert_iff.mp hy with rfl | hb
    · exact ⟨1, 0, by simp⟩
    · rw [Set.mem_singleton_iff.mp hb]; exact ⟨0, 1, by simp⟩
  · rintro ⟨m, n, rfl⟩
    have ha : (m : ℝ) * a ∈ AddSubgroup.closure ({a, b} : Set ℝ) := by
      simpa [zsmul_eq_mul] using
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp : a ∈ ({a, b} : Set ℝ))) m
    have hb : (n : ℝ) * b ∈ AddSubgroup.closure ({a, b} : Set ℝ) := by
      simpa [zsmul_eq_mul] using
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp : b ∈ ({a, b} : Set ℝ))) n
    exact AddSubgroup.add_mem _ ha hb

private lemma irrational_int_add_int_mul_eq_iff {ξ : ℝ} (hξ : Irrational ξ) {m₁ n₁ m₂ n₂ : ℤ} :
    (m₁ : ℝ) + (n₁ : ℝ) * ξ = (m₂ : ℝ) + (n₂ : ℝ) * ξ ↔ m₁ = m₂ ∧ n₁ = n₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hn⟩ ↦ by rw [hm, hn]⟩
  have hn : n₁ = n₂ := by
    by_contra hne
    have h0 : (n₁ : ℝ) - n₂ ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    exact hξ ⟨-(m₁ - m₂ : ℚ) / (n₁ - n₂), by push_cast; field_simp [h0]; linarith⟩
  have hm : (m₁ : ℝ) = (m₂ : ℝ) := by rw [hn] at h; linarith
  exact ⟨Int.cast_injective hm, hn⟩

/-- The **multiplier subring** `𝒪_ξ := {x ∈ ℝ | x ∈ ℤ + ℤ ξ ∧ x * ξ ∈ ℤ + ℤ ξ}` of `ξ : ℝ`. -/
def multiplierSubring (ξ : ℝ) : Subring ℝ where
  carrier := {x : ℝ | x ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ) ∧
    x * ξ ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ)}
  mul_mem' {x y} hx hy := by
    obtain ⟨m₂, n₂, hy_eq⟩ := (mem_addSubgroup_closure_pair_iff 1 ξ y).mp hy.1
    rw [mul_one] at hy_eq
    have hxy : x * y ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ) := by
      rw [hy_eq, mul_add]
      have h1 : x * (m₂ : ℝ) ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ) := by
        simpa [mul_comm, zsmul_eq_mul] using AddSubgroup.zsmul_mem _ hx.1 m₂
      have h2 : x * ((n₂ : ℝ) * ξ) ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ) := by
        rw [show x * ((n₂ : ℝ) * ξ) = (n₂ : ℝ) * (x * ξ) by ring]
        simpa [zsmul_eq_mul] using AddSubgroup.zsmul_mem _ hx.2 n₂
      exact AddSubgroup.add_mem _ h1 h2
    obtain ⟨m₃, n₃, hyξ_eq⟩ := (mem_addSubgroup_closure_pair_iff 1 ξ (y * ξ)).mp hy.2
    rw [mul_one] at hyξ_eq
    have hxyξ : (x * y) * ξ ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ) := by
      rw [mul_assoc, hyξ_eq, mul_add]
      have h1 : x * (m₃ : ℝ) ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ) := by
        simpa [mul_comm, zsmul_eq_mul] using AddSubgroup.zsmul_mem _ hx.1 m₃
      have h2 : x * ((n₃ : ℝ) * ξ) ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ) := by
        rw [show x * ((n₃ : ℝ) * ξ) = (n₃ : ℝ) * (x * ξ) by ring]
        simpa [zsmul_eq_mul] using AddSubgroup.zsmul_mem _ hx.2 n₃
      exact AddSubgroup.add_mem _ h1 h2
    exact ⟨hxy, hxyξ⟩
  one_mem' := ⟨AddSubgroup.subset_closure (by simp),
    by rw [one_mul]; exact AddSubgroup.subset_closure (by simp)⟩
  add_mem' hx hy := ⟨AddSubgroup.add_mem _ hx.1 hy.1,
    by rw [add_mul]; exact AddSubgroup.add_mem _ hx.2 hy.2⟩
  zero_mem' := ⟨AddSubgroup.zero_mem _, by rw [zero_mul]; exact AddSubgroup.zero_mem _⟩
  neg_mem' hx := ⟨AddSubgroup.neg_mem _ hx.1,
    by rw [neg_mul]; exact AddSubgroup.neg_mem _ hx.2⟩

/-- Definitional membership set for `Real.multiplierSubring ξ`. -/
theorem multiplierSubring_def (ξ : ℝ) :
    (multiplierSubring ξ : Set ℝ) = {x : ℝ | x ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ) ∧
      x * ξ ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ)} := rfl

@[simp, grind =]
theorem mem_multiplierSubring_iff {ξ x : ℝ} :
    x ∈ multiplierSubring ξ ↔
      (∃ m n : ℤ, x = (m : ℝ) + (n : ℝ) * ξ) ∧
      (∃ r s : ℤ, x * ξ = (r : ℝ) + (s : ℝ) * ξ) := by
  change (x ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ) ∧
    x * ξ ∈ AddSubgroup.closure ({(1 : ℝ), ξ} : Set ℝ)) ↔ _
  simp only [mem_addSubgroup_closure_pair_iff, mul_one]

/-- Existence and uniqueness of the `2 × 2` integer representation matrix of
`x ∈ multiplierSubring ξ` in the `ℤ`-basis `(1, ξ)` for irrational `ξ`. -/
theorem existsUnique_multiplierMatrix {ξ : ℝ} (hξ : Irrational ξ)
    (x : multiplierSubring ξ) :
    ∃! M : Matrix (Fin 2) (Fin 2) ℤ,
      M.map (Int.cast : ℤ → ℝ) *ᵥ ![1, ξ] = (x : ℝ) • ![1, ξ] := by
  obtain ⟨⟨m, n, h1⟩, ⟨r, s, h2⟩⟩ := mem_multiplierSubring_iff.mp x.property
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => m | 0, 1 => n | 1, 0 => r | 1, 1 => s
  refine ⟨M, ?_, fun N hN ↦ ?_⟩
  · ext i
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply,
        smul_eq_mul]
      exact h1.symm
    · simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply,
        smul_eq_mul]
      exact h2.symm
  · have h0 : (N 0 0 : ℝ) + (N 0 1 : ℝ) * ξ = (m : ℝ) + (n : ℝ) * ξ := by
      have hn := congrFun hN 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul] at hn
      linarith
    have h1' : (N 1 0 : ℝ) + (N 1 1 : ℝ) * ξ = (r : ℝ) + (s : ℝ) * ξ := by
      have hn := congrFun hN 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul] at hn
      linarith
    obtain ⟨h00, h01⟩ := (irrational_int_add_int_mul_eq_iff hξ).mp h0
    obtain ⟨h10, h11⟩ := (irrational_int_add_int_mul_eq_iff hξ).mp h1'
    ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Unique integer representation matrix of `x ∈ multiplierSubring ξ` in the `ℤ`-basis `(1, ξ)`
when `ξ` is irrational, satisfying `M *ᵥ ![1, ξ] = x • ![1, ξ]`. -/
noncomputable def multiplierMatrix {ξ : ℝ} (hξ : Irrational ξ) (x : multiplierSubring ξ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  (existsUnique_multiplierMatrix hξ x).choose

/-- Left action identity `(multiplierMatrix hξ x).map Int.cast *ᵥ ![1, ξ] = (x : ℝ) • ![1, ξ]`.
-/
theorem multiplierMatrix_mulVec {ξ : ℝ} (hξ : Irrational ξ) (x : multiplierSubring ξ) :
    (multiplierMatrix hξ x).map (Int.cast : ℤ → ℝ) *ᵥ ![1, ξ] = (x : ℝ) • ![1, ξ] :=
  (existsUnique_multiplierMatrix hξ x).choose_spec.1

/-- Uniqueness characterization of `multiplierMatrix hξ x`: any `2 × 2` integer matrix `M` with
`M *ᵥ ![1, ξ] = (x : ℝ) • ![1, ξ]` equals `multiplierMatrix hξ x`. -/
theorem multiplierMatrix_eq_of_mulVec {ξ : ℝ} (hξ : Irrational ξ) (x : multiplierSubring ξ)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.map (Int.cast : ℤ → ℝ) *ᵥ ![1, ξ] = (x : ℝ) • ![1, ξ]) :
    M = multiplierMatrix hξ x :=
  (existsUnique_multiplierMatrix hξ x).choose_spec.2 M hM

@[simp]
theorem multiplierMatrix_one {ξ : ℝ} (hξ : Irrational ξ) :
    multiplierMatrix hξ 1 = 1 :=
  (multiplierMatrix_eq_of_mulVec hξ 1 (by simp [Matrix.one_mulVec])).symm

/-- Multiplicativity of the `ℤ`-basis representation matrix:
`multiplierMatrix hξ (x * y) = multiplierMatrix hξ x * multiplierMatrix hξ y`. -/
theorem multiplierMatrix_mul {ξ : ℝ} (hξ : Irrational ξ) (x y : multiplierSubring ξ) :
    multiplierMatrix hξ (x * y) = multiplierMatrix hξ x * multiplierMatrix hξ y := by
  refine (multiplierMatrix_eq_of_mulVec hξ (x * y) ?_).symm
  have hmul : (multiplierMatrix hξ x * multiplierMatrix hξ y).map (Int.cast : ℤ → ℝ) =
      (multiplierMatrix hξ x).map Int.cast * (multiplierMatrix hξ y).map Int.cast := by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul, ← Matrix.mulVec_mulVec, multiplierMatrix_mulVec hξ y, Matrix.mulVec_smul,
    multiplierMatrix_mulVec hξ x, smul_smul, Subring.coe_mul, mul_comm (x : ℝ) (y : ℝ)]

/-- Every unit `v : (multiplierSubring ξ)ˣ` has unimodular representation matrix (`det = ±1`). -/
theorem isUnit_det_multiplierMatrix_of_unit {ξ : ℝ} (hξ : Irrational ξ)
    (v : (multiplierSubring ξ)ˣ) : IsUnit (multiplierMatrix hξ (v : multiplierSubring ξ)).det := by
  have h1 : multiplierMatrix hξ (v : multiplierSubring ξ) *
      multiplierMatrix hξ ((v⁻¹ : (multiplierSubring ξ)ˣ) : multiplierSubring ξ) = 1 := by
    have hv1 :
        (v : multiplierSubring ξ) * ((v⁻¹ : (multiplierSubring ξ)ˣ) : multiplierSubring ξ) =
          1 := v.val_inv
    rw [← multiplierMatrix_mul, hv1, multiplierMatrix_one]
  exact isUnit_iff_exists_inv.mpr
    ⟨(multiplierMatrix hξ ((v⁻¹ : (multiplierSubring ξ)ˣ) : multiplierSubring ξ)).det,
      by rw [← Matrix.det_mul, h1, Matrix.det_one]⟩

private lemma cayley_hamilton_two {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M ^ 2 - M.trace • M + M.det • 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- Every element of `multiplierSubring ξ` (for irrational `ξ`) is integral over `ℤ` via its
characteristic polynomial `X² - tr(M) X + det(M)`. -/
theorem isIntegral_int_of_mem_multiplierSubring {ξ : ℝ} (hξ : Irrational ξ)
    {x : ℝ} (hx : x ∈ multiplierSubring ξ) : IsIntegral ℤ x := by
  set M := multiplierMatrix hξ ⟨x, hx⟩
  let P : Polynomial ℤ :=
    Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det
  refine ⟨P, ?_, ?_⟩
  · refine Polynomial.Monic.def.mpr ?_
    have h1 : (Polynomial.C M.trace * Polynomial.X - Polynomial.C M.det : Polynomial ℤ).degree <
        (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
      have hd1 : (Polynomial.C M.trace * Polynomial.X : Polynomial ℤ).degree ≤ 1 :=
        (Polynomial.degree_C_mul_X_le _).trans (by norm_num)
      have hd2 : (Polynomial.C M.det : Polynomial ℤ).degree ≤ 0 := Polynomial.degree_C_le
      have hsum : (Polynomial.C M.trace * Polynomial.X -
          Polynomial.C M.det : Polynomial ℤ).degree ≤ 1 :=
        (Polynomial.degree_sub_le _ _).trans (max_le hd1 (hd2.trans zero_le_one))
      exact lt_of_le_of_lt hsum (by simp)
    have hsub : P =
        Polynomial.X ^ 2 - (Polynomial.C M.trace * Polynomial.X - Polynomial.C M.det) := by
      dsimp [P]; ring
    rw [hsub, Polynomial.leadingCoeff_sub_of_degree_lt (by simpa using h1)]
    exact Polynomial.leadingCoeff_X_pow 2
  · have hM_mul : (M.map (Int.cast : ℤ → ℝ) ^ 2) *ᵥ ![1, ξ] = (x ^ 2) • ![1, ξ] := by
      rw [pow_two, ← Matrix.mulVec_mulVec, multiplierMatrix_mulVec, Matrix.mulVec_smul,
        multiplierMatrix_mulVec, smul_smul, ← pow_two]
    have hch := congrFun (congrArg (· *ᵥ (![1, ξ] : Fin 2 → ℝ))
      (cayley_hamilton_two (M := M.map (Int.cast : ℤ → ℝ)))) 0
    have htr : (M.map (Int.cast : ℤ → ℝ)).trace = (M.trace : ℝ) := by
      simp [Matrix.trace_fin_two]
    have hdet : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
      simp [Matrix.det_fin_two]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hch
    rw [hM_mul, multiplierMatrix_mulVec, htr, hdet] at hch
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at hch
    dsimp [P]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    change x ^ 2 - (M.trace : ℝ) * x + (M.det : ℝ) = 0
    exact hch

/-- Every element of `multiplierSubring ξ` belongs to `IntermediateField.adjoin ℚ {ξ}`. -/
theorem mem_adjoin_of_mem_multiplierSubring {ξ x : ℝ} (hx : x ∈ multiplierSubring ξ) :
    x ∈ IntermediateField.adjoin ℚ ({ξ} : Set ℝ) := by
  obtain ⟨⟨m, n, rfl⟩, _⟩ := mem_multiplierSubring_iff.mp hx
  exact add_mem (IntermediateField.intCast_mem _ m)
    (mul_mem (IntermediateField.intCast_mem _ n) (IntermediateField.mem_adjoin_simple_self ℚ ξ))

/-- Every real quadratic irrational `ξ` is integral over `ℚ`. -/
theorem IsQuadraticIrrational.isIntegral_rat {ξ : ℝ} (h : IsQuadraticIrrational ξ) :
    IsIntegral ℚ ξ := by
  obtain ⟨a, b, c, ha, heq⟩ := h.2
  refine ⟨Polynomial.X ^ 2 + (Polynomial.C ((b : ℚ) / a) * Polynomial.X +
      Polynomial.C ((c : ℚ) / a)), ?_, ?_⟩
  · have hsum : (Polynomial.C ((b : ℚ) / a) * Polynomial.X + Polynomial.C ((c : ℚ) / a) :
        Polynomial ℚ).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
      have hd1 : (Polynomial.C ((b : ℚ) / a) * Polynomial.X : Polynomial ℚ).degree ≤ 1 :=
        (Polynomial.degree_C_mul_X_le _).trans (by norm_num)
      have hd2 : (Polynomial.C ((c : ℚ) / a) : Polynomial ℚ).degree ≤ 0 := Polynomial.degree_C_le
      exact lt_of_le_of_lt ((Polynomial.degree_add_le _ _).trans
        (max_le hd1 (hd2.trans zero_le_one))) (by simp)
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_add_of_degree_lt' hsum,
      Polynomial.leadingCoeff_X_pow]
  · rw [← Polynomial.aeval_def]
    simp only [Polynomial.aeval_add, Polynomial.aeval_X_pow, Polynomial.aeval_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
    have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    push_cast; field_simp [haR]; linear_combination heq

/-- For any real quadratic irrational `ξ`, `IntermediateField.adjoin ℚ {ξ}` is a `NumberField`.
-/
theorem numberField_adjoin_of_isQuadraticIrrational {ξ : ℝ} (h : IsQuadraticIrrational ξ) :
    NumberField (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) where
  to_charZero := inferInstance
  to_finiteDimensional := IntermediateField.adjoin.finiteDimensional h.isIntegral_rat

/-- For any real quadratic irrational `ξ`, `IntermediateField.adjoin ℚ {ξ}` has `ℚ`-dimension `2`.
-/
theorem finrank_adjoin_of_isQuadraticIrrational {ξ : ℝ} (h : IsQuadraticIrrational ξ) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) = 2 := by
  have hint := h.isIntegral_rat
  rw [IntermediateField.adjoin.finrank hint]
  obtain ⟨a, b, c, ha, heq⟩ := h.2
  let P : Polynomial ℚ :=
    Polynomial.X ^ 2 + (Polynomial.C ((b : ℚ) / a) * Polynomial.X + Polynomial.C ((c : ℚ) / a))
  have hsum : (Polynomial.C ((b : ℚ) / a) * Polynomial.X + Polynomial.C ((c : ℚ) / a) :
      Polynomial ℚ).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree :=
    lt_of_le_of_lt ((Polynomial.degree_add_le _ _).trans
      (max_le ((Polynomial.degree_C_mul_X_le _).trans (by norm_num))
        (Polynomial.degree_C_le.trans zero_le_one))) (by simp)
  have hP_monic : P.Monic := by
    dsimp [P]; rw [Polynomial.Monic.def, Polynomial.leadingCoeff_add_of_degree_lt' hsum,
      Polynomial.leadingCoeff_X_pow]
  have hP_aeval : Polynomial.aeval ξ P = 0 := by
    dsimp [P]; simp only [Polynomial.aeval_add, Polynomial.aeval_X_pow, Polynomial.aeval_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
    have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    push_cast; field_simp [haR]; linear_combination heq
  have hdvd := minpoly.dvd ℚ ξ hP_aeval
  have hle : (minpoly ℚ ξ).natDegree ≤ 2 := by
    have hP_deg : P.natDegree = 2 := by
      dsimp [P]; rw [Polynomial.natDegree_add_eq_left_of_degree_lt hsum,
        Polynomial.natDegree_X_pow]
    exact hP_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
  have hpos := minpoly.natDegree_pos hint
  have hne1 : (minpoly ℚ ξ).natDegree ≠ 1 := fun h1 ↦ by
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h1
    exact h.irrational ⟨q, by simpa [eq_ratCast] using hq⟩
  omega

/-- Canonical injective ring homomorphism from `Real.multiplierSubring ξ` into the ring of integers
`𝓞 (IntermediateField.adjoin ℚ {ξ})`. -/
noncomputable def multiplierToIntRing {ξ : ℝ} (h : IsQuadraticIrrational ξ) :
    multiplierSubring ξ →+* 𝓞 (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) where
  toFun x :=
    let xK : IntermediateField.adjoin ℚ ({ξ} : Set ℝ) :=
      ⟨(x : ℝ), mem_adjoin_of_mem_multiplierSubring x.property⟩
    let hi := isIntegral_int_of_mem_multiplierSubring h.irrational x.property
    ⟨xK, by
      obtain ⟨P, hP_monic, hP_eval⟩ := hi
      refine ⟨P, hP_monic, Subtype.ext ?_⟩
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hP_eval⟩
  map_one' := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)
  map_zero' := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)

@[simp]
theorem coe_multiplierToIntRing {ξ : ℝ} (h : IsQuadraticIrrational ξ)
    (x : multiplierSubring ξ) :
    (((multiplierToIntRing h x : 𝓞 (IntermediateField.adjoin ℚ ({ξ} : Set ℝ))) :
      IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) : ℝ) = (x : ℝ) := rfl

/-- Injective group homomorphism from `(Real.multiplierSubring ξ)ˣ` into
`(𝓞 (IntermediateField.adjoin ℚ {ξ}))ˣ`. -/
noncomputable def multiplierUnitsToFieldUnits {ξ : ℝ} (h : IsQuadraticIrrational ξ) :
    (multiplierSubring ξ)ˣ →* (𝓞 (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)))ˣ :=
  Units.map (multiplierToIntRing h).toMonoidHom

@[simp]
theorem coe_multiplierUnitsToFieldUnits {ξ : ℝ} (h : IsQuadraticIrrational ξ)
    (v : (multiplierSubring ξ)ˣ) :
    ((((multiplierUnitsToFieldUnits h v :
      (𝓞 (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)))ˣ) :
        𝓞 (IntermediateField.adjoin ℚ ({ξ} : Set ℝ))) :
      IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) : ℝ) = (v : ℝ) := rfl

/-- The field norm `Algebra.norm ℚ` of `multiplierToIntRing h x` coincides with
`det (multiplierMatrix h.irrational x)`. -/
theorem norm_multiplierToIntRing {ξ : ℝ} (h : IsQuadraticIrrational ξ)
    (x : multiplierSubring ξ) :
    Algebra.norm ℚ ((multiplierToIntRing h x :
      𝓞 (IntermediateField.adjoin ℚ ({ξ} : Set ℝ))) :
        IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) =
      ((multiplierMatrix h.irrational x).det : ℚ) := by
  let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
  have hint := h.isIntegral_rat
  let pb := IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim = 2 := by
    change (IntermediateField.adjoin.powerBasis hint).dim = 2
    rw [IntermediateField.adjoin.powerBasis_dim, ← IntermediateField.adjoin.finrank hint]
    exact finrank_adjoin_of_isQuadraticIrrational h
  let b : Module.Basis (Fin 2) ℚ K := pb.basis.reindex (finCongr hdim)
  have hb0 : (b 0 : ℝ) = 1 := by simp [b, pb]
  have hb1 : (b 1 : ℝ) = ξ := by simp [b, pb]
  let xK : K := (multiplierToIntRing h x : 𝓞 K)
  let M := multiplierMatrix h.irrational x
  have hmulvec := multiplierMatrix_mulVec h.irrational x
  have h0_eq : (xK * b 0 : K) = (M 0 0 : ℚ) • b 0 + (M 0 1 : ℚ) • b 1 := by
    apply Subtype.ext
    have hrow := congrFun hmulvec 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul] at hrow
    simp only [IntermediateField.coe_mul, IntermediateField.coe_add,
      Rat.smul_def, hb0, hb1, mul_one, xK, coe_multiplierToIntRing]
    push_cast [M]; linarith
  have h1_eq : (xK * b 1 : K) = (M 1 0 : ℚ) • b 0 + (M 1 1 : ℚ) • b 1 := by
    apply Subtype.ext
    have hrow := congrFun hmulvec 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul] at hrow
    simp only [IntermediateField.coe_mul, IntermediateField.coe_add,
      Rat.smul_def, hb0, hb1, mul_one, xK, coe_multiplierToIntRing]
    push_cast [M]; linarith
  rw [Algebra.norm_eq_matrix_det b xK]
  have hmat : Algebra.leftMulMatrix b xK = (M.map (Int.cast : ℤ → ℚ))ᵀ := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul b xK]
    rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl
    · rw [h0_eq, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
      fin_cases i <;> simp
    · rw [h1_eq, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
      fin_cases i <;> simp
  rw [hmat, Matrix.det_transpose]
  simp [M, Matrix.det_fin_two]

end MultiplierSubring

/-! ### 2. Period Unit and Product Formula -/

section PeriodUnit

/-- The **period unit** `u = k_{N-1} ξ + k_{N-2}` associated to a purely `N`-periodic continued
fraction `ξ`. -/
noncomputable def periodUnit (ξ : ℝ) (N : ℕ) : ℝ :=
  (Dynamics.convDenPred ξ N : ℝ) * ξ + (Dynamics.convDenPred ξ (N - 1) : ℝ)

/-- Definitional formula for `Real.periodUnit`. -/
theorem periodUnit_def (ξ : ℝ) (N : ℕ) :
    periodUnit ξ N = (Dynamics.convDenPred ξ N : ℝ) * ξ + (Dynamics.convDenPred ξ (N - 1) : ℝ) :=
  rfl

/-- Positivity `1 < periodUnit ξ N` for every purely `N`-periodic continued fraction. -/
theorem one_lt_periodUnit {ξ : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith ξ N) :
    1 < periodUnit ξ N := by
  rw [periodUnit_def]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h.period_pos
  rw [hm, Dynamics.convDenPred_succ]
  have hq : (1 : ℝ) ≤ Dynamics.convDen ξ m := by
    exact_mod_cast Dynamics.one_le_convDen h.irrational m
  have hqp : (0 : ℝ) ≤ Dynamics.convDenPred ξ (m + 1 - 1) := Nat.cast_nonneg _
  nlinarith [h.one_lt]

private lemma err_mul_cfIter_eq_neg_one_pow {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ((PaperLib.Dynamics.convNum ξ n : ℝ) - ξ * (Dynamics.convDen ξ n : ℝ)) *
        (Dynamics.cfIter ξ (n + 1) * (Dynamics.convDen ξ n : ℝ) +
          (Dynamics.convDenPred ξ n : ℝ)) = (-1 : ℝ) ^ (n + 1) := by
  have hden_pos : 0 < Dynamics.cfIter ξ (n + 1) * (Dynamics.convDen ξ n : ℝ) +
      (Dynamics.convDenPred ξ n : ℝ) := by
    have h1 : 0 < Dynamics.cfIter ξ (n + 1) := zero_lt_one.trans (Dynamics.one_lt_cfIter_succ hξ n)
    have h2 : (0 : ℝ) < Dynamics.convDen ξ n := by exact_mod_cast Dynamics.one_le_convDen hξ n
    positivity
  have hmob := Dynamics.self_eq_mobius_cfIter hξ n
  have hcross : ξ * (Dynamics.cfIter ξ (n + 1) * (Dynamics.convDen ξ n : ℝ) +
      (Dynamics.convDenPred ξ n : ℝ)) =
      Dynamics.cfIter ξ (n + 1) * (PaperLib.Dynamics.convNum ξ n : ℝ) +
        (PaperLib.Dynamics.convNumPred ξ n : ℝ) := by
    have hm := congrArg (· * (Dynamics.cfIter ξ (n + 1) * (Dynamics.convDen ξ n : ℝ) +
      (Dynamics.convDenPred ξ n : ℝ))) hmob
    rwa [div_mul_cancel₀ _ hden_pos.ne'] at hm
  have hdet : (PaperLib.Dynamics.convNumPred ξ n : ℝ) * (Dynamics.convDen ξ n : ℝ) -
      (Dynamics.convDenPred ξ n : ℝ) * (PaperLib.Dynamics.convNum ξ n : ℝ) = (-1 : ℝ) ^ n := by
    exact_mod_cast PaperLib.Dynamics.convNumPred_mul_convDen_sub hξ n
  rw [pow_succ]
  linear_combination -hdet - (Dynamics.convDen ξ n : ℝ) * hcross

private lemma err_eq_neg_one_pow_div_prod {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ((PaperLib.Dynamics.convNum ξ n : ℝ) - ξ * (Dynamics.convDen ξ n : ℝ)) =
      (-1 : ℝ) ^ (n + 1) / ∏ i ∈ Finset.range (n + 1), Dynamics.cfIter ξ (i + 1) := by
  have hne : ∀ k : ℕ, Dynamics.cfIter ξ (k + 1) ≠ 0 :=
    fun k ↦ (zero_lt_one.trans (Dynamics.one_lt_cfIter_succ hξ k)).ne'
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp only [zero_add, Finset.range_one, Finset.prod_singleton, pow_one,
        PaperLib.Dynamics.convNum_zero, Dynamics.convDen_zero, Dynamics.cfPartQuot_zero,
        Nat.cast_one, mul_one]
      have hfr : Int.fract ξ ≠ 0 :=
        fun h0 ↦ hξ ⟨⌊ξ⌋, by push_cast; linarith [Int.floor_add_fract ξ]⟩
      rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, div_inv_eq_mul, Int.fract]
      ring
    · have ih0 := ih 0 (by omega)
      simp only [zero_add, Finset.range_one, Finset.prod_singleton, pow_one] at ih0
      have hprod2 : ∏ i ∈ Finset.range 2, Dynamics.cfIter ξ (i + 1) =
          Dynamics.cfIter ξ 1 * Dynamics.cfIter ξ 2 := by
        rw [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton]
      rw [hprod2, PaperLib.Dynamics.convNum_one, Dynamics.convDen_one]
      have ha1 : ((Dynamics.cfPartQuotNat ξ 1 : ℕ) : ℝ) = (Dynamics.cfPartQuot ξ 1 : ℝ) := by
        rw [Dynamics.cfPartQuotNat_def, ← Int.cast_natCast,
          Int.toNat_of_nonneg (by linarith [Dynamics.one_le_cfPartQuot_succ hξ 0])]
      have hstep : Dynamics.cfIter ξ 1 - (Dynamics.cfPartQuot ξ 1 : ℝ) =
          (Dynamics.cfIter ξ 2)⁻¹ := by
        have h2 : Dynamics.cfIter ξ 2 = (Int.fract (Dynamics.cfIter ξ 1))⁻¹ :=
          Dynamics.cfIter_succ ξ 1
        rw [h2, inv_inv, Dynamics.cfPartQuot_def, Int.fract]
      rw [PaperLib.Dynamics.convNum_zero, Dynamics.convDen_zero, Dynamics.cfPartQuot_zero] at ih0
      push_cast; rw [ha1, Dynamics.cfPartQuot_zero]
      have herr0 : (⌊ξ⌋ : ℝ) - ξ = -1 / Dynamics.cfIter ξ 1 := by
        simpa [Dynamics.cfPartQuot_zero] using ih0
      have heq1 : (Dynamics.cfPartQuot ξ 1 : ℝ) * ⌊ξ⌋ + 1 - ξ * (Dynamics.cfPartQuot ξ 1 : ℝ) =
          (Dynamics.cfPartQuot ξ 1 : ℝ) * (⌊ξ⌋ - ξ) + 1 := by ring
      have ht : ((Dynamics.cfPartQuot ξ 1 : ℝ) * (-1 / Dynamics.cfIter ξ 1) + 1) *
          (Dynamics.cfIter ξ 1 * Dynamics.cfIter ξ 2) =
          (Dynamics.cfIter ξ 1 - (Dynamics.cfPartQuot ξ 1 : ℝ)) * Dynamics.cfIter ξ 2 := by
        have hinv : (-1 / Dynamics.cfIter ξ 1) * Dynamics.cfIter ξ 1 = -1 := by
          rw [neg_div, neg_mul, one_div, inv_mul_cancel₀ (hne 0)]
        linear_combination (Dynamics.cfPartQuot ξ 1 : ℝ) * Dynamics.cfIter ξ 2 * hinv
      rw [heq1, herr0, eq_div_iff (mul_ne_zero (hne 0) (hne 1)), ht, hstep, inv_mul_cancel₀ (hne 1)]
      norm_num
    · have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hp0 : ∏ i ∈ Finset.range (k + 1), Dynamics.cfIter ξ (i + 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i
      have hc2 : Dynamics.cfIter ξ (k + 2) ≠ 0 := hne (k + 1)
      have hc3 : Dynamics.cfIter ξ (k + 3) ≠ 0 := hne (k + 2)
      have ha : ((Dynamics.cfPartQuotNat ξ (k + 2) : ℕ) : ℝ) =
          (Dynamics.cfPartQuot ξ (k + 2) : ℝ) := by
        rw [Dynamics.cfPartQuotNat_def, ← Int.cast_natCast,
          Int.toNat_of_nonneg (by linarith [Dynamics.one_le_cfPartQuot_succ hξ (k + 1)])]
      have hrec : (PaperLib.Dynamics.convNum ξ (k + 2) : ℝ) -
            ξ * (Dynamics.convDen ξ (k + 2) : ℝ) =
          (Dynamics.cfPartQuot ξ (k + 2) : ℝ) *
            ((PaperLib.Dynamics.convNum ξ (k + 1) : ℝ) - ξ * (Dynamics.convDen ξ (k + 1) : ℝ)) +
          ((PaperLib.Dynamics.convNum ξ k : ℝ) - ξ * (Dynamics.convDen ξ k : ℝ)) := by
        rw [PaperLib.Dynamics.convNum_add_two, Dynamics.convDen_add_two]
        push_cast; rw [ha]; ring
      have hstep : Dynamics.cfIter ξ (k + 2) - (Dynamics.cfPartQuot ξ (k + 2) : ℝ) =
          (Dynamics.cfIter ξ (k + 3))⁻¹ := by
        have h3 : Dynamics.cfIter ξ (k + 3) = (Int.fract (Dynamics.cfIter ξ (k + 2)))⁻¹ :=
          Dynamics.cfIter_succ ξ (k + 2)
        rw [h3, inv_inv, Dynamics.cfPartQuot_def, Int.fract]
      have hmul_step :
          (Dynamics.cfIter ξ (k + 2) - (Dynamics.cfPartQuot ξ (k + 2) : ℝ)) *
            Dynamics.cfIter ξ (k + 3) = 1 := by
        rw [hstep, inv_mul_cancel₀ hc3]
      have hprod_succ : ∏ i ∈ Finset.range (k + 2), Dynamics.cfIter ξ (i + 1) =
          (∏ i ∈ Finset.range (k + 1), Dynamics.cfIter ξ (i + 1)) * Dynamics.cfIter ξ (k + 2) :=
        Finset.prod_range_succ (fun i ↦ Dynamics.cfIter ξ (i + 1)) (k + 1)
      have hprod_succ2 : ∏ i ∈ Finset.range (k + 3), Dynamics.cfIter ξ (i + 1) =
          (∏ i ∈ Finset.range (k + 2), Dynamics.cfIter ξ (i + 1)) * Dynamics.cfIter ξ (k + 3) :=
        Finset.prod_range_succ (fun i ↦ Dynamics.cfIter ξ (i + 1)) (k + 2)
      rw [hprod_succ] at hk1
      rw [hrec, hk1, hk0, show k + 2 + 1 = k + 3 by omega, hprod_succ2, hprod_succ]
      set P := ∏ i ∈ Finset.range (k + 1), Dynamics.cfIter ξ (i + 1)
      have hden_ne : P * Dynamics.cfIter ξ (k + 2) * Dynamics.cfIter ξ (k + 3) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hp0 hc2) hc3
      rw [eq_div_iff hden_ne]
      have ht1 : ((-1 : ℝ) ^ (k + 2) / (P * Dynamics.cfIter ξ (k + 2))) *
          (P * Dynamics.cfIter ξ (k + 2) * Dynamics.cfIter ξ (k + 3)) =
          (-1 : ℝ) ^ (k + 2) * Dynamics.cfIter ξ (k + 3) := by
        field_simp [hp0, hc2]
      have ht2 : ((-1 : ℝ) ^ (k + 1) / P) *
          (P * Dynamics.cfIter ξ (k + 2) * Dynamics.cfIter ξ (k + 3)) =
          (-1 : ℝ) ^ (k + 1) * Dynamics.cfIter ξ (k + 2) * Dynamics.cfIter ξ (k + 3) := by
        field_simp [hp0]
      rw [add_mul, mul_assoc, ht1, ht2, pow_succ _ (k + 1), pow_succ _ (k + 2)]
      linear_combination (-1 : ℝ) ^ (k + 1) * hmul_step

/-- **Complete-quotient product identity**: for any purely `N`-periodic continued fraction `ξ`,
`periodUnit ξ N = ∏ i ∈ Finset.range N, Dynamics.cfIter ξ i`. -/
theorem periodUnit_eq_prod_cfIter {ξ : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith ξ N) :
    periodUnit ξ N = ∏ i ∈ Finset.range N, Dynamics.cfIter ξ i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h.period_pos
  have herr_m := err_mul_cfIter_eq_neg_one_pow h.irrational m
  have herr_p := err_eq_neg_one_pow_div_prod h.irrational m
  have h1 : (Dynamics.cfIter ξ (m + 1) * (Dynamics.convDen ξ m : ℝ) +
      (Dynamics.convDenPred ξ m : ℝ)) = periodUnit ξ N := by
    rw [periodUnit_def, show N = m + 1 by omega, show m + 1 - 1 = m by omega,
      Dynamics.convDenPred_succ, show m + 1 = N by omega, h.cfIter_eq_self]
    ring
  have hp_ne : ∏ i ∈ Finset.range (m + 1), Dynamics.cfIter ξ (i + 1) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    exact (zero_lt_one.trans (Dynamics.one_lt_cfIter_succ h.irrational i)).ne'
  rw [h1, herr_p] at herr_m
  have hu_eq : periodUnit ξ N = ∏ i ∈ Finset.range (m + 1), Dynamics.cfIter ξ (i + 1) := by
    have hpow_ne : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hp_ne, hpow_ne] at herr_m
    exact herr_m
  rw [hu_eq, hm, Finset.prod_range_succ, Finset.prod_range_succ']
  rw [Dynamics.cfIter_zero, ← hm, h.cfIter_eq_self, mul_comm]

/-- Characteristic Galois norm identity `u * ū = (-1)^N` for `u = periodUnit ξ N`. -/
theorem periodUnit_mul_conj {ξ : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith ξ N)
    (hqi : IsQuadraticIrrational ξ) :
    periodUnit ξ N * ((Dynamics.convDenPred ξ N : ℝ) * hqi.conj +
      (Dynamics.convDenPred ξ (N - 1) : ℝ)) = (-1 : ℝ) ^ N := by
  have hquad := h.quad_eq_zero
  set A : ℤ := (Dynamics.convDenPred ξ N : ℤ)
  set B : ℤ := (Dynamics.convDenPred ξ (N - 1) : ℤ) - PaperLib.Dynamics.convNumPred ξ N
  set C : ℤ := -PaperLib.Dynamics.convNumPred ξ (N - 1)
  have hA_ne : A ≠ 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h.period_pos
    dsimp only [A]; rw [hm, Dynamics.convDenPred_succ]
    exact_mod_cast Nat.ne_of_gt (Dynamics.one_le_convDen h.irrational m)
  have hquad' : (A : ℝ) * ξ ^ 2 + B * ξ + C = 0 := by
    dsimp only [A, B, C]; push_cast; linear_combination hquad
  have hsum := hqi.add_conj hA_ne hquad'
  have hmul := hqi.mul_conj hA_ne hquad'
  have hAR : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA_ne
  have hsumR : (A : ℝ) * (ξ + hqi.conj) = -(B : ℝ) := by rw [hsum]; field_simp [hAR]
  have hmulR : (A : ℝ) * (ξ * hqi.conj) = (C : ℝ) := by rw [hmul]; field_simp [hAR]
  have hdet : (PaperLib.Dynamics.convNumPred ξ N : ℝ) * (Dynamics.convDenPred ξ (N - 1) : ℝ) -
      (Dynamics.convDenPred ξ N : ℝ) * (PaperLib.Dynamics.convNumPred ξ (N - 1) : ℝ) =
      (-1 : ℝ) ^ N := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h.period_pos
    rw [hm, Nat.add_sub_cancel, PaperLib.Dynamics.convNumPred_succ, Dynamics.convDenPred_succ]
    have hdet' : (PaperLib.Dynamics.convNumPred ξ m : ℝ) * (Dynamics.convDen ξ m : ℝ) -
        (Dynamics.convDenPred ξ m : ℝ) * (PaperLib.Dynamics.convNum ξ m : ℝ) = (-1 : ℝ) ^ m := by
      exact_mod_cast PaperLib.Dynamics.convNumPred_mul_convDen_sub h.irrational m
    rw [pow_succ]; linear_combination -hdet'
  rw [periodUnit_def]
  dsimp only [A, B, C] at hsumR hmulR
  push_cast at hsumR hmulR
  have hexp : ((Dynamics.convDenPred ξ N : ℝ) * ξ + (Dynamics.convDenPred ξ (N - 1) : ℝ)) *
      ((Dynamics.convDenPred ξ N : ℝ) * hqi.conj + (Dynamics.convDenPred ξ (N - 1) : ℝ)) =
      (Dynamics.convDenPred ξ N : ℝ) * ((Dynamics.convDenPred ξ N : ℝ) * (ξ * hqi.conj)) +
      (Dynamics.convDenPred ξ (N - 1) : ℝ) * ((Dynamics.convDenPred ξ N : ℝ) * (ξ + hqi.conj)) +
      (Dynamics.convDenPred ξ (N - 1) : ℝ) ^ 2 := by ring
  rw [hexp, hmulR, hsumR]
  linear_combination hdet

private lemma periodUnit_mul_self_eq {ξ : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith ξ N) :
    periodUnit ξ N * ξ =
      (PaperLib.Dynamics.convNumPred ξ N : ℝ) * ξ +
        (PaperLib.Dynamics.convNumPred ξ (N - 1) : ℝ) := by
  have hden_pos : 0 < ξ * (Dynamics.convDenPred ξ N : ℝ) +
      (Dynamics.convDenPred ξ (N - 1) : ℝ) := by
    have hu := one_lt_periodUnit h; rw [periodUnit_def] at hu; linarith
  have hm := congrArg (· * (ξ * (Dynamics.convDenPred ξ N : ℝ) +
      (Dynamics.convDenPred ξ (N - 1) : ℝ))) h.mobius_eq
  rw [div_mul_cancel₀ _ hden_pos.ne'] at hm
  rw [periodUnit_def]; linear_combination hm

/-- `periodUnit ξ N` belongs to `Real.multiplierSubring ξ`. -/
theorem periodUnit_mem_multiplierSubring {ξ : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith ξ N) :
    periodUnit ξ N ∈ multiplierSubring ξ :=
  mem_multiplierSubring_iff.mpr
    ⟨⟨(Dynamics.convDenPred ξ (N - 1) : ℤ), (Dynamics.convDenPred ξ N : ℤ), by
        rw [periodUnit_def]; push_cast; ring⟩,
      ⟨PaperLib.Dynamics.convNumPred ξ (N - 1), PaperLib.Dynamics.convNumPred ξ N, by
        rw [periodUnit_mul_self_eq h]; ring⟩⟩

/-- `periodUnit ξ N` is a unit of `Real.multiplierSubring ξ` with representation matrix determinant
`(-1) ^ N`. -/
theorem isUnit_periodUnit_multiplierSubring {ξ : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith ξ N) :
    IsUnit (⟨periodUnit ξ N, periodUnit_mem_multiplierSubring h⟩ : multiplierSubring ξ) := by
  let u : multiplierSubring ξ := ⟨periodUnit ξ N, periodUnit_mem_multiplierSubring h⟩
  let M := multiplierMatrix h.irrational u
  have hM : M = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (Dynamics.convDenPred ξ (N - 1) : ℤ)
      | 0, 1 => (Dynamics.convDenPred ξ N : ℤ)
      | 1, 0 => PaperLib.Dynamics.convNumPred ξ (N - 1)
      | 1, 1 => PaperLib.Dynamics.convNumPred ξ N := by
    refine (multiplierMatrix_eq_of_mulVec h.irrational u ?_).symm
    ext i
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply,
        smul_eq_mul, u]
      rw [periodUnit_def]; push_cast; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply,
        smul_eq_mul, u]
      rw [periodUnit_mul_self_eq h]; ring
  have hdet : M.det = (-1 : ℤ) ^ N := by
    rw [hM, Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h.period_pos
    rw [hm, Nat.add_sub_cancel, PaperLib.Dynamics.convNumPred_succ, Dynamics.convDenPred_succ]
    have hdet' := PaperLib.Dynamics.convNumPred_mul_convDen_sub h.irrational m
    rw [pow_succ]; linear_combination -hdet'
  have hinv_mem : (periodUnit ξ N)⁻¹ ∈ multiplierSubring ξ := by
    have hne : periodUnit ξ N ≠ 0 := (zero_lt_one.trans (one_lt_periodUnit h)).ne'
    have hdetR : (M.det : ℝ) = (-1 : ℝ) ^ N := by exact_mod_cast hdet
    rw [hM, Matrix.det_fin_two] at hdetR
    simp only [Matrix.of_apply, Int.cast_sub, Int.cast_mul] at hdetR
    have hsq : ((-1 : ℤ) ^ N : ℝ) * (-1 : ℝ) ^ N = 1 := by
      push_cast; rw [← mul_pow]; norm_num
    have hu_eq1 : (periodUnit ξ N)⁻¹ =
        (-1 : ℤ) ^ N * ((PaperLib.Dynamics.convNumPred ξ N : ℝ) -
          (Dynamics.convDenPred ξ N : ℝ) * ξ) := by
      have hmul : (((-1 : ℤ) ^ N : ℝ) * ((PaperLib.Dynamics.convNumPred ξ N : ℝ) -
          (Dynamics.convDenPred ξ N : ℝ) * ξ)) * periodUnit ξ N = 1 := by
        have hmul_raw : ((PaperLib.Dynamics.convNumPred ξ N : ℝ) -
            (Dynamics.convDenPred ξ N : ℝ) * ξ) * periodUnit ξ N = (-1 : ℝ) ^ N := by
          have hp1 : ((PaperLib.Dynamics.convNumPred ξ N : ℝ) -
              (Dynamics.convDenPred ξ N : ℝ) * ξ) * periodUnit ξ N =
              (PaperLib.Dynamics.convNumPred ξ N : ℝ) * periodUnit ξ N -
                (Dynamics.convDenPred ξ N : ℝ) * (periodUnit ξ N * ξ) := by ring
          rw [hp1, periodUnit_mul_self_eq h, periodUnit_def]
          linear_combination hdetR
        rw [mul_assoc, hmul_raw]; exact hsq
      exact (eq_inv_of_mul_eq_one_left hmul).symm
    have hu_eq2 : (periodUnit ξ N)⁻¹ * ξ =
        (-1 : ℤ) ^ N * ((Dynamics.convDenPred ξ (N - 1) : ℝ) * ξ -
          (PaperLib.Dynamics.convNumPred ξ (N - 1) : ℝ)) := by
      have hmul : (((-1 : ℤ) ^ N : ℝ) * ((Dynamics.convDenPred ξ (N - 1) : ℝ) * ξ -
          (PaperLib.Dynamics.convNumPred ξ (N - 1) : ℝ))) * periodUnit ξ N = ξ := by
        have hmul_raw : ((Dynamics.convDenPred ξ (N - 1) : ℝ) * ξ -
            (PaperLib.Dynamics.convNumPred ξ (N - 1) : ℝ)) * periodUnit ξ N = (-1 : ℝ) ^ N * ξ := by
          have hp2 : ((Dynamics.convDenPred ξ (N - 1) : ℝ) * ξ -
              (PaperLib.Dynamics.convNumPred ξ (N - 1) : ℝ)) * periodUnit ξ N =
              (Dynamics.convDenPred ξ (N - 1) : ℝ) * (periodUnit ξ N * ξ) -
                (PaperLib.Dynamics.convNumPred ξ (N - 1) : ℝ) * periodUnit ξ N := by ring
          rw [hp2, periodUnit_mul_self_eq h, periodUnit_def]
          linear_combination ξ * hdetR
        rw [mul_assoc, hmul_raw]; linear_combination ξ * hsq
      have heq := (eq_mul_inv_iff_mul_eq₀ hne).mpr hmul
      linear_combination -heq
    refine mem_multiplierSubring_iff.mpr ⟨⟨(-1 : ℤ) ^ N * PaperLib.Dynamics.convNumPred ξ N,
      -((-1 : ℤ) ^ N * (Dynamics.convDenPred ξ N : ℤ)), by rw [hu_eq1]; push_cast; ring⟩,
      ⟨-((-1 : ℤ) ^ N * PaperLib.Dynamics.convNumPred ξ (N - 1)),
        (-1 : ℤ) ^ N * (Dynamics.convDenPred ξ (N - 1) : ℤ), by rw [hu_eq2]; push_cast; ring⟩⟩
  exact ⟨⟨u, ⟨(periodUnit ξ N)⁻¹, hinv_mem⟩,
    Subtype.ext (mul_inv_cancel₀ (zero_lt_one.trans (one_lt_periodUnit h)).ne'),
    Subtype.ext (inv_mul_cancel₀ (zero_lt_one.trans (one_lt_periodUnit h)).ne')⟩, rfl⟩

/-- The unit `periodUnit ξ N` in `𝓞 (IntermediateField.adjoin ℚ {ξ})` has field norm `(-1) ^ N`.
-/
theorem norm_periodUnit_eq_neg_one_pow {ξ : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith ξ N)
    (hqi : IsQuadraticIrrational ξ) :
    Algebra.norm ℚ ((multiplierToIntRing hqi
      ⟨periodUnit ξ N, periodUnit_mem_multiplierSubring h⟩ :
        𝓞 (IntermediateField.adjoin ℚ ({ξ} : Set ℝ))) :
      IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) = (-1 : ℚ) ^ N := by
  rw [norm_multiplierToIntRing]
  let u : multiplierSubring ξ := ⟨periodUnit ξ N, periodUnit_mem_multiplierSubring h⟩
  have hM : multiplierMatrix hqi.irrational u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (Dynamics.convDenPred ξ (N - 1) : ℤ)
      | 0, 1 => (Dynamics.convDenPred ξ N : ℤ)
      | 1, 0 => PaperLib.Dynamics.convNumPred ξ (N - 1)
      | 1, 1 => PaperLib.Dynamics.convNumPred ξ N := by
    refine (multiplierMatrix_eq_of_mulVec hqi.irrational u ?_).symm
    ext i
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply,
        smul_eq_mul, u]
      rw [periodUnit_def]; push_cast; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply,
        smul_eq_mul, u]
      rw [periodUnit_mul_self_eq h]; ring
  rw [hM, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h.period_pos
  rw [hm, Nat.add_sub_cancel, PaperLib.Dynamics.convNumPred_succ, Dynamics.convDenPred_succ]
  have hdet' := PaperLib.Dynamics.convNumPred_mul_convDen_sub h.irrational m
  have hZ : (Dynamics.convDenPred ξ m : ℤ) * PaperLib.Dynamics.convNum ξ m -
      (Dynamics.convDen ξ m : ℤ) * PaperLib.Dynamics.convNumPred ξ m = (-1 : ℤ) ^ (m + 1) := by
    rw [pow_succ]; linear_combination -hdet'
  exact_mod_cast hZ

end PeriodUnit

/-! ### 3. Fundamental Unit Theorem for `Real.multiplierSubring` -/

section FundamentalUnit

private lemma cfMatrixProd_mulVec_implies_cfIter_and_digits {l : List ℤ}
    (hl : GenContFract.IsPosNonemptyList l) {ξ v : ℝ} (hξ : 1 < ξ)
    (hM : (GenContFract.cfMatrixProd l).map (Int.cast : ℤ → ℝ) *ᵥ ![1, ξ] = v • ![1, ξ]) :
    Dynamics.cfIter ξ l.length = ξ ∧
      ∀ (i : ℕ) (hi : i < l.length), Dynamics.cfPartQuot ξ i = l[i] := by
  have hcont : (GenContFract.continuantMatrix l).map (Int.cast : ℤ → ℝ) *ᵥ ![ξ, 1] =
      v • ![ξ, 1] := by
    have hsw := GenContFract.cfMatrixProd_eq_conj_continuantMatrix l
    have hcast : ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        ((GenContFract.swapMatrix * A * GenContFract.swapMatrix).map (Int.cast : ℤ → ℝ)) =
        GenContFract.swapMatrix * A.map Int.cast * GenContFract.swapMatrix := fun A ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hsw, hcast] at hM
    have hsw2 :
        (GenContFract.swapMatrix : Matrix (Fin 2) (Fin 2) ℝ) * GenContFract.swapMatrix = 1 :=
      GenContFract.swapMatrix_mul_swapMatrix
    have hswv1 : (GenContFract.swapMatrix : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, ξ] = ![ξ, 1] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hmul := congrArg ((GenContFract.swapMatrix : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ·) hM
    have hswapL : (GenContFract.swapMatrix : Matrix (Fin 2) (Fin 2) ℝ) *
        (GenContFract.swapMatrix * (GenContFract.continuantMatrix l).map Int.cast *
          GenContFract.swapMatrix) =
        (GenContFract.continuantMatrix l).map Int.cast * GenContFract.swapMatrix := by
      simp only [← Matrix.mul_assoc, hsw2, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hswapL, ← Matrix.mulVec_mulVec, hswv1, Matrix.mulVec_smul,
      hswv1] at hmul
    exact hmul
  have hstep : ∀ (w : List ℤ) (x y : ℝ), (∀ a ∈ w, (1 : ℤ) ≤ a) → 1 < x → 1 < y →
      (∃ s : ℝ, (GenContFract.continuantMatrix w).map (Int.cast : ℤ → ℝ) *ᵥ ![x, 1] =
        s • ![y, 1]) →
      Dynamics.cfIter y w.length = x ∧
        ∀ (i : ℕ) (hi : i < w.length), Dynamics.cfPartQuot y i = w[i] := by
    intro w
    induction w with
    | nil =>
      intro x y _ _ _ ⟨s, hs⟩
      rw [GenContFract.continuantMatrix_nil, Matrix.map_one _ Int.cast_zero Int.cast_one,
        Matrix.one_mulVec] at hs
      have h1 := congrFun hs 1
      have h0 := congrFun hs 0
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
        smul_eq_mul, mul_one] at h0 h1
      rw [← h1] at h0
      exact ⟨by rw [List.length_nil, Dynamics.cfIter_zero, h0, one_mul],
        fun _ hi ↦ by simp at hi⟩
    | cons a rest ih =>
      intro x y ha hx hy ⟨s, hs⟩
      have ha_ge : (1 : ℤ) ≤ a := ha a List.mem_cons_self
      have hrest_ge : ∀ z ∈ rest, (1 : ℤ) ≤ z := fun z hz ↦ ha z (List.mem_cons_of_mem a hz)
      have hmul : (GenContFract.continuantMatrix (a :: rest)).map (Int.cast : ℤ → ℝ) =
          GenContFract.simpStepMatrix (a : ℝ) *
            (GenContFract.continuantMatrix rest).map Int.cast := by
        rw [GenContFract.continuantMatrix_cons]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul, ← Matrix.mulVec_mulVec] at hs
      set z := (GenContFract.continuantMatrix rest).map (Int.cast : ℤ → ℝ) *ᵥ ![x, 1]
      have hz1 : 0 < z 1 := by
        have hpos_entries :
            ∀ i j, 0 ≤ (GenContFract.continuantMatrix rest).map (Int.cast : ℤ → ℝ) i j :=
          fun i j ↦ Int.cast_nonneg (GenContFract.continuantMatrix_nonneg
            (fun u hu ↦ zero_le_one.trans (hrest_ge u hu)) i j)
        have hz11 : 1 ≤ ((GenContFract.continuantMatrix rest).map (Int.cast : ℤ → ℝ)) 1 0 * x +
            ((GenContFract.continuantMatrix rest).map (Int.cast : ℤ → ℝ)) 1 1 * 1 := by
          cases rest with
          | nil => simp
          | cons b tl =>
            have h10 : 1 ≤ GenContFract.continuantMatrix (b :: tl) 1 0 := by
              rw [GenContFract.continuantMatrix_one_zero]
              exact GenContFract.one_le_continuant
                (fun u hu ↦ hrest_ge u (List.mem_cons_of_mem b hu))
            have h10R : (1 : ℝ) ≤ ((GenContFract.continuantMatrix (b :: tl)).map Int.cast) 1 0 := by
              rw [Matrix.map_apply]; exact_mod_cast h10
            have h11R : (0 : ℝ) ≤ ((GenContFract.continuantMatrix (b :: tl)).map Int.cast) 1 1 :=
              hpos_entries 1 1
            nlinarith
        simp only [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue] at hz11 ⊢
        linarith
      have hz0 : z 0 = s := by
        have hrow1 := congrFun hs 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          GenContFract.simpStepMatrix_one_zero, GenContFract.simpStepMatrix_one_one, one_mul,
          zero_mul, add_zero, Pi.smul_apply, Matrix.cons_val_one, smul_eq_mul,
          Fin.isValue] at hrow1
        simpa using hrow1
      have hsy : (a : ℝ) * z 0 + z 1 = s * y := by
        have hrow0 := congrFun hs 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one, one_mul,
          Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, Fin.isValue] at hrow0
        exact hrow0
      have hs_pos : 0 < s := by
        have hpos_z0 : 0 < z 0 := by
          have h00 : 1 ≤ ((GenContFract.continuantMatrix rest).map (Int.cast : ℤ → ℝ)) 0 0 := by
            rw [Matrix.map_apply, GenContFract.continuantMatrix_zero_zero]
            exact_mod_cast GenContFract.one_le_continuant hrest_ge
          have h01 : 0 ≤ ((GenContFract.continuantMatrix rest).map (Int.cast : ℤ → ℝ)) 0 1 := by
            rw [Matrix.map_apply]
            exact Int.cast_nonneg (GenContFract.continuantMatrix_nonneg
              (fun u hu ↦ zero_le_one.trans (hrest_ge u hu)) 0 1)
          simp only [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.isValue]
          nlinarith
        linarith
      have h00_lt : z 1 < z 0 := by
        cases rest with
        | nil =>
          simp only [z, GenContFract.continuantMatrix_nil,
            Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec, Matrix.cons_val_one,
            Matrix.cons_val_zero, Fin.isValue]
          exact hx
        | cons b tl =>
          cases tl with
          | nil =>
            simp only [z, GenContFract.continuantMatrix_singleton,
              GenContFract.simpStepMatrix_def]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
            push_cast
            have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hrest_ge b List.mem_cons_self
            nlinarith
          | cons c tl' =>
            have h10_lt : GenContFract.continuantMatrix (b :: c :: tl') 1 0 <
                GenContFract.continuantMatrix (b :: c :: tl') 0 0 := by
              rw [GenContFract.continuantMatrix_zero_zero, GenContFract.continuantMatrix_one_zero]
              exact GenContFract.continuant_lt_cons (hrest_ge b List.mem_cons_self)
                (by simp) (fun u hu ↦ hrest_ge u (List.mem_cons_of_mem b hu))
            have h11_le : GenContFract.continuantMatrix (b :: c :: tl') 1 1 ≤
                GenContFract.continuantMatrix (b :: c :: tl') 0 1 := by
              rcases (c :: tl').eq_nil_or_concat with hnil | ⟨v, w', hvw⟩
              · exact absurd hnil (List.cons_ne_nil c tl')
              · rw [List.concat_eq_append] at hvw
                have hbt : b :: c :: tl' = (b :: v) ++ [w'] := by rw [hvw]; rfl
                rw [hbt, GenContFract.continuantMatrix_zero_one,
                  GenContFract.continuantMatrix_one_one]
                cases v with
                | nil =>
                  simp only [GenContFract.continuant_nil, GenContFract.continuant_singleton]
                  exact hrest_ge b List.mem_cons_self
                | cons d v' =>
                  refine (GenContFract.continuant_lt_cons (hrest_ge b List.mem_cons_self)
                    (by simp) fun u hu ↦ hrest_ge u ?_).le
                  rw [hbt]
                  simp only [List.mem_append, List.mem_cons]
                  exact Or.inl (Or.inr (List.mem_cons.mp hu))
            have h10R : ((GenContFract.continuantMatrix (b :: c :: tl')).map
                (Int.cast : ℤ → ℝ)) 1 0 <
                ((GenContFract.continuantMatrix (b :: c :: tl')).map
                  (Int.cast : ℤ → ℝ)) 0 0 := by
              rw [Matrix.map_apply, Matrix.map_apply]; exact_mod_cast h10_lt
            have h11R : ((GenContFract.continuantMatrix (b :: c :: tl')).map
                (Int.cast : ℤ → ℝ)) 1 1 ≤
                ((GenContFract.continuantMatrix (b :: c :: tl')).map
                  (Int.cast : ℤ → ℝ)) 0 1 := by
              rw [Matrix.map_apply, Matrix.map_apply]; exact_mod_cast h11_le
            simp only [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Fin.isValue]
            nlinarith
      have hy_eq : y = (a : ℝ) + z 1 / s := by
        rw [hz0] at hsy
        field_simp [hs_pos.ne']; linarith
      have hfrac_pos : 0 < z 1 / s := div_pos hz1 hs_pos
      have hfrac_lt1 : z 1 / s < 1 := (div_lt_one hs_pos).mpr (by rwa [← hz0])
      have hfl : ⌊y⌋ = a := Int.floor_eq_iff.mpr ⟨by linarith [hy_eq, hfrac_pos],
        by linarith [hy_eq, hfrac_lt1]⟩
      have hnext_y : Dynamics.cfIter y 1 = s / z 1 := by
        rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, Int.fract, hfl]
        have : y - (a : ℝ) = z 1 / s := by linarith
        rw [this, inv_div]
      have hs1_gt1 : 1 < s / z 1 := (one_lt_div hz1).mpr (by rwa [← hz0])
      have hvec_z : (GenContFract.continuantMatrix rest).map (Int.cast : ℤ → ℝ) *ᵥ ![x, 1] =
          z 1 • ![s / z 1, 1] := by
        change z = z 1 • ![s / z 1, 1]
        ext i; fin_cases i
        · simp [hz0, div_eq_mul_inv, mul_comm (z 1), mul_assoc, inv_mul_cancel₀ hz1.ne']
        · simp
      obtain ⟨ih_cf, ih_dig⟩ := ih x (s / z 1) hrest_ge hx hs1_gt1 ⟨z 1, hvec_z⟩
      refine ⟨?_, fun i hi ↦ ?_⟩
      · rw [List.length_cons, Nat.add_comm, Dynamics.cfIter_add, hnext_y]; exact ih_cf
      · cases i with
        | zero => simp [Dynamics.cfPartQuot_zero, hfl]
        | succ j =>
          have hj_lt : j < rest.length := by simp at hi; omega
          have h1 : Dynamics.cfPartQuot y (j + 1) =
              Dynamics.cfPartQuot (Dynamics.cfIter y 1) j := by
            rw [show j + 1 = 1 + j by omega, Dynamics.cfPartQuot_add]
          rw [h1, hnext_y, ih_dig j hj_lt]
          rfl
  exact hstep l ξ ξ hl.one_le hξ hξ ⟨v, hcont⟩

private lemma continuantMatrix_period_mulVec {ξ : ℝ} {N : ℕ} (h : IsPurelyPeriodicWith ξ N) :
    let p : List ℤ := (List.range N).map fun i ↦ Dynamics.cfPartQuot ξ i
    (GenContFract.cfMatrixProd p).map (Int.cast : ℤ → ℝ) *ᵥ ![1, ξ] =
      periodUnit ξ N • ![1, ξ] := by
  intro p
  have hcast_prod : ∀ l : List ℤ,
      (GenContFract.cfMatrixProd l).map (Int.cast : ℤ → ℝ) =
      GenContFract.swapMatrix * (GenContFract.continuantMatrix l).map (Int.cast : ℤ → ℝ) *
        GenContFract.swapMatrix := fun l ↦ by
    rw [GenContFract.cfMatrixProd_eq_conj_continuantMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hM_entries :
      GenContFract.continuantMatrix p 0 0 = PaperLib.Dynamics.convNumPred ξ N ∧
      GenContFract.continuantMatrix p 0 1 = PaperLib.Dynamics.convNumPred ξ (N - 1) ∧
      GenContFract.continuantMatrix p 1 0 = (Dynamics.convDenPred ξ N : ℤ) ∧
      GenContFract.continuantMatrix p 1 1 = (Dynamics.convDenPred ξ (N - 1) : ℤ) := by
    have hgen : ∀ k : ℕ, 1 ≤ k →
        let l := (List.range k).map fun i ↦ Dynamics.cfPartQuot ξ i
        GenContFract.continuantMatrix l 0 0 = PaperLib.Dynamics.convNumPred ξ k ∧
        GenContFract.continuantMatrix l 0 1 = PaperLib.Dynamics.convNumPred ξ (k - 1) ∧
        GenContFract.continuantMatrix l 1 0 = (Dynamics.convDenPred ξ k : ℤ) ∧
        GenContFract.continuantMatrix l 1 1 = (Dynamics.convDenPred ξ (k - 1) : ℤ) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp [GenContFract.continuantMatrix_cons, GenContFract.continuantMatrix_nil]
        | succ m =>
          obtain ⟨h00, h01, h10, h11⟩ := ih (by omega)
          intro l; dsimp only [l]
          rw [List.range_succ, List.map_append, List.map_singleton,
            GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_singleton]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, GenContFract.simpStepMatrix_zero_zero,
            GenContFract.simpStepMatrix_zero_one, GenContFract.simpStepMatrix_one_zero,
            GenContFract.simpStepMatrix_one_one, mul_one, mul_zero, add_zero, h00, h01, h10, h11,
            Nat.add_sub_cancel, PaperLib.Dynamics.convNumPred_succ, Dynamics.convDenPred_succ]
          have hnum := PaperLib.Dynamics.convNum_succ_eq ξ m
          have hden : (Dynamics.convDen ξ (m + 1) : ℤ) =
              Dynamics.cfPartQuot ξ (m + 1) * (Dynamics.convDen ξ m : ℤ) +
                (Dynamics.convDenPred ξ m : ℤ) := by
            have hd := Dynamics.convDen_succ_eq ξ m
            have ha : (Dynamics.cfPartQuotNat ξ (m + 1) : ℤ) = Dynamics.cfPartQuot ξ (m + 1) := by
              rw [Dynamics.cfPartQuotNat_def]
              exact Int.toNat_of_nonneg
                (by linarith [Dynamics.one_le_cfPartQuot_succ h.irrational m])
            exact_mod_cast (by
              have : ((Dynamics.convDen ξ (m + 1) : ℕ) : ℤ) =
                  ((Dynamics.cfPartQuotNat ξ (m + 1) : ℕ) : ℤ) * (Dynamics.convDen ξ m : ℤ) +
                    (Dynamics.convDenPred ξ m : ℤ) := by exact_mod_cast hd
              rwa [ha] at this)
          exact ⟨by rw [hnum]; ring, trivial, by rw [hden]; ring, trivial⟩
    exact hgen N h.period_pos
  rw [hcast_prod]
  ext i
  rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      GenContFract.swapMatrix_zero_zero, GenContFract.swapMatrix_zero_one,
      GenContFract.swapMatrix_one_zero, GenContFract.swapMatrix_one_one, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      hM_entries.2.2.1, hM_entries.2.2.2, zero_mul, one_mul, zero_add]
    rw [periodUnit_def]; push_cast; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      GenContFract.swapMatrix_zero_zero, GenContFract.swapMatrix_zero_one,
      GenContFract.swapMatrix_one_zero, GenContFract.swapMatrix_one_one, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      hM_entries.1, hM_entries.2.1, zero_mul, one_mul, add_zero]
    rw [periodUnit_mul_self_eq h]; ring

/-- **Fundamental unit theorem of the multiplier order**: if `N` is the primitive pure period of
`ξ`, then every unit `v` of `Real.multiplierSubring ξ` with `(v : ℝ) > 1` is a positive integer
power `u ^ t` (`t ≥ 1`) of `u = Real.periodUnit ξ N`. -/
theorem exists_pow_eq_periodUnit_of_isPrimitivePeriod {ξ : ℝ} {N : ℕ}
    (hprim : IsPrimitivePeriod ξ N) (hqi : IsQuadraticIrrational ξ)
    (v : (multiplierSubring ξ)ˣ) (hv : 1 < (v : ℝ)) :
    ∃ t : ℕ, 1 ≤ t ∧ (v : ℝ) = periodUnit ξ N ^ t := by
  have hper := hprim.1
  have hgal := IsPurelyPeriodic.conj_mem_Ioo ⟨N, hper⟩ hqi
  set M := multiplierMatrix hqi.irrational (v : multiplierSubring ξ)
  have hdet := isUnit_det_multiplierMatrix_of_unit hqi.irrational v
  have hMv := multiplierMatrix_mulVec hqi.irrational (v : multiplierSubring ξ)
  have h00_01 : (M 0 0 : ℝ) + (M 0 1 : ℝ) * ξ = (v : ℝ) := by
    have r0 := congrFun hMv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul] at r0
    exact r0
  have h10_11 : (M 1 0 : ℝ) + (M 1 1 : ℝ) * ξ = (v : ℝ) * ξ := by
    have r1 := congrFun hMv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul] at r1
    exact r1
  have hf_ξ : (M 0 1 : ℝ) * ξ ^ 2 + (M 0 0 - M 1 1 : ℝ) * ξ - (M 1 0 : ℝ) = 0 := by
    linear_combination ξ * h00_01 - h10_11
  have h01_ne : M 0 1 ≠ 0 := by
    intro h0
    have h0R : (M 0 1 : ℝ) = 0 := by exact_mod_cast h0
    rw [h0R, zero_mul, add_zero] at h00_01
    have hv_eq : (v : ℝ) = (M 0 0 : ℝ) := h00_01.symm
    have hM10 : (M 1 0 : ℝ) + ((M 1 1 : ℝ) - (M 0 0 : ℝ)) * ξ = 0 := by
      rw [hv_eq] at h10_11; linear_combination h10_11
    have h11_eq : M 1 1 = M 0 0 := by
      by_contra hne
      have hneR : (M 1 1 : ℝ) - M 0 0 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
      exact hqi.irrational ⟨-(M 1 0 : ℚ) / (M 1 1 - M 0 0), by
        push_cast; field_simp [hneR]; linarith⟩
    have h10_eq : M 1 0 = 0 := by
      have : (M 1 0 : ℝ) = ((0 : ℤ) : ℝ) := by rw [h11_eq] at hM10; simpa using hM10
      exact Int.cast_injective this
    have hdet1 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 ∨
        M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 := by
      rw [← Matrix.det_fin_two]; exact Int.isUnit_iff.mp hdet
    rw [h0, h10_eq, mul_zero, sub_zero, h11_eq] at hdet1
    have hM00_ge : 2 ≤ M 0 0 := by exact_mod_cast (by linarith : (1 : ℝ) < M 0 0)
    rcases hdet1 with hd | hd <;> nlinarith
  have hf_ξ' : (M 0 1 : ℝ) * ξ ^ 2 + ((M 0 0 - M 1 1 : ℤ) : ℝ) * ξ +
      ((-M 1 0 : ℤ) : ℝ) = 0 := by
    push_cast; linear_combination hf_ξ
  have hf_conj : (M 0 1 : ℝ) * hqi.conj ^ 2 + (M 0 0 - M 1 1 : ℝ) * hqi.conj - (M 1 0 : ℝ) = 0 := by
    have h := hqi.quad_eq_zero_conj h01_ne hf_ξ'
    push_cast at h; linear_combination h
  set vbar : ℝ := (M 0 0 : ℝ) + (M 0 1 : ℝ) * hqi.conj
  have hsum_v : (v : ℝ) + vbar = (M.trace : ℝ) := by
    have htr : (M.trace : ℝ) = (M 0 0 : ℝ) + (M 1 1 : ℝ) := by
      rw [Matrix.trace_fin_two]; push_cast; ring
    have hadd := hqi.add_conj h01_ne hf_ξ'
    have h01R : (M 0 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h01_ne
    have hmul : (M 0 1 : ℝ) * (ξ + hqi.conj) = (M 1 1 : ℝ) - (M 0 0 : ℝ) := by
      rw [hadd, Int.cast_sub]; field_simp [h01R]; ring
    dsimp [vbar]; rw [htr]; linear_combination hmul - h00_01
  have hprod_v : (v : ℝ) * vbar = (M.det : ℝ) := by
    have hd : (M.det : ℝ) = (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) := by
      rw [Matrix.det_fin_two]; push_cast; ring
    have hm := hqi.mul_conj h01_ne hf_ξ'
    have h01R : (M 0 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h01_ne
    have hmul : (M 0 1 : ℝ) * (ξ * hqi.conj) = -(M 1 0 : ℝ) := by
      rw [hm]; push_cast; field_simp [h01R]
    have hadd := hqi.add_conj h01_ne hf_ξ'
    have hmul_sum : (M 0 1 : ℝ) * (ξ + hqi.conj) = (M 1 1 : ℝ) - (M 0 0 : ℝ) := by
      rw [hadd, Int.cast_sub]; field_simp [h01R]; ring
    dsimp [vbar]; rw [hd, ← h00_01]
    linear_combination (M 0 0 : ℝ) * hmul_sum + (M 0 1 : ℝ) * hmul
  have hvbar_lt : |vbar| < 1 := by
    have hprod_abs : |(v : ℝ)| * |vbar| = 1 := by
      rw [← abs_mul, hprod_v]
      rcases Int.isUnit_iff.mp hdet with hd | hd <;> simp [M, hd]
    rw [abs_of_pos (zero_lt_one.trans hv)] at hprod_abs
    nlinarith [abs_nonneg vbar]
  have htr_pos : 0 < M.trace := by
    have : (0 : ℝ) < (M.trace : ℝ) := by linarith [hsum_v, (abs_lt.mp hvbar_lt).1]
    exact_mod_cast this
  have h01_pos : 0 < M 0 1 := by
    have hdiff : (M 0 1 : ℝ) * (ξ - hqi.conj) = (v : ℝ) - vbar := by
      dsimp [vbar]; linear_combination h00_01
    have hgap : 0 < ξ - hqi.conj := by linarith [hgal.1, hgal.2.2]
    have hrhs : 0 < (v : ℝ) - vbar := by linarith [(abs_lt.mp hvbar_lt).2]
    exact_mod_cast pos_of_mul_pos_left (hdiff ▸ hrhs) hgap.le
  have hM_red : GenContFract.IsReducedMatrix M :=
    GenContFract.isReducedMatrix_of_eigen_slopes hdet htr_pos h01_pos hgal.1 hgal.2.1 hgal.2.2
      hf_ξ hf_conj
  obtain ⟨b, hb, hMb⟩ := (GenContFract.isReducedMatrix_def M).mp hM_red
  have hb_len : 1 ≤ b.length := List.length_pos_iff.mpr hb.1
  have hMv' : (GenContFract.cfMatrixProd b).map (Int.cast : ℤ → ℝ) *ᵥ ![1, ξ] =
      (v : ℝ) • ![1, ξ] := by
    rw [← hMb]; exact hMv
  obtain ⟨hcf_b, hdig_b⟩ := cfMatrixProd_mulVec_implies_cfIter_and_digits hb hgal.1 hMv'
  have hper_b : IsPurelyPeriodicWith ξ b.length :=
    (isPurelyPeriodicWith_iff_cfIter_eq hqi.irrational hb_len).mpr hcf_b
  obtain ⟨t, ht_eq⟩ := hprim.dvd_of_isPurelyPeriodicWith hper_b
  have ht_pos : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [mul_zero] at ht_eq; omega
    · exact ht
  let p : List ℤ := (List.range N).map fun i ↦ Dynamics.cfPartQuot ξ i
  have hrep_len : (List.replicate t p).flatten.length = b.length := by
    simp [p, ht_eq, mul_comm]
  have hb_eq_rep : b = (List.replicate t p).flatten := by
    refine List.ext_getElem hrep_len.symm fun i hi1 hi2 ↦ ?_
    rw [← hdig_b i hi1]
    have hmod_lt : i % N < N := Nat.mod_lt i hper.period_pos
    have hquot : i / N < t :=
      (Nat.div_lt_iff_lt_mul hper.period_pos).mpr (by rw [mul_comm]; exact ht_eq ▸ hi1)
    have hflat :
        (List.replicate t p).flatten[i]'hi2 = p[i % N]'(by simpa [p] using hmod_lt) := by
      have hconst : ∀ (t k j : ℕ), k < t → j < N →
          (List.replicate t p).flatten[k * N + j]? = p[j]? := by
        intro t'
        induction t' with
        | zero => intro k j hk; omega
        | succ t' iht =>
          intro k j hk hj
          have hlen_p : p.length = N := by simp [p]
          rw [List.replicate_succ, List.flatten_cons]
          cases k with
          | zero =>
            rw [zero_mul, zero_add, List.getElem?_append_left (by rw [hlen_p]; exact hj)]
          | succ k' =>
            have hle : p.length ≤ (k' + 1) * N + j := by rw [hlen_p]; nlinarith
            rw [List.getElem?_append_right hle,
              show (k' + 1) * N + j - p.length = k' * N + j by
                rw [hlen_p, Nat.add_mul, one_mul, Nat.add_assoc, Nat.add_comm N j,
                  ← Nat.add_assoc, Nat.add_sub_cancel]]
            exact iht k' j (Nat.lt_of_succ_lt_succ hk) hj
      have hopt : ((List.replicate t p).flatten[i]? : Option ℤ) = p[i % N]? := by
        have heq_i : (i / N) * N + i % N = i := by
          linarith [Nat.div_add_mod i N, mul_comm (i / N) N]
        conv_lhs => rw [← heq_i]
        exact hconst t (i / N) (i % N) hquot hmod_lt
      rw [List.getElem?_eq_getElem hi2,
        List.getElem?_eq_getElem (by simpa [p] using hmod_lt)] at hopt
      exact Option.some.inj hopt
    rw [hflat]
    simp only [p, List.getElem_map, List.getElem_range]
    have hmod_eq : i = i % N + (i / N) * N := by linarith [Nat.div_add_mod i N, mul_comm (i / N) N]
    conv_lhs => rw [hmod_eq]
    exact hper.add_mul (i / N) (i % N)
  have hM_pow : M = GenContFract.cfMatrixProd p ^ t := by
    rw [hMb, hb_eq_rep, ← GenContFract.cfMatrixProd_pow]
  have hpow_vec : ∀ k : ℕ,
      ((GenContFract.cfMatrixProd p ^ k).map (Int.cast : ℤ → ℝ)) *ᵥ ![1, ξ] =
      (periodUnit ξ N ^ k) • ![1, ξ] := fun k ↦ by
    induction k with
    | zero => simp [Matrix.one_mulVec]
    | succ k ih =>
      have hcast_mul : ((GenContFract.cfMatrixProd p ^ (k + 1)).map (Int.cast : ℤ → ℝ)) =
          ((GenContFract.cfMatrixProd p ^ k).map Int.cast) *
            ((GenContFract.cfMatrixProd p).map Int.cast) := by
        rw [pow_succ]
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hcast_mul, ← Matrix.mulVec_mulVec, continuantMatrix_period_mulVec hper,
        Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have hvec_eq := hpow_vec t
  rw [← hM_pow, hMv] at hvec_eq
  have h0 := congrFun hvec_eq 0
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
  exact ⟨t, ht_pos, h0⟩

/-- Every unit `v` of `Real.multiplierSubring ξ` (when `N` is the primitive pure period of `ξ`)
has the form `u ^ t` or `-(u ^ t)` for some `t : ℤ`, where `u = Real.periodUnit ξ N`. -/
theorem exists_zpow_eq_or_neg_periodUnit_of_isPrimitivePeriod {ξ : ℝ} {N : ℕ}
    (hprim : IsPrimitivePeriod ξ N) (hqi : IsQuadraticIrrational ξ)
    (v : (multiplierSubring ξ)ˣ) :
    ∃ t : ℤ, (v : ℝ) = periodUnit ξ N ^ t ∨ (v : ℝ) = -(periodUnit ξ N ^ t) := by
  have hne : (v : ℝ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : multiplierSubring ξ ↦ (x : ℝ)) v.val_inv
    rw [Subring.coe_mul, h0, zero_mul, Subring.coe_one] at h1
    norm_num at h1
  let negU (w : (multiplierSubring ξ)ˣ) : (multiplierSubring ξ)ˣ :=
    ⟨-(w : multiplierSubring ξ), -((w⁻¹ : (multiplierSubring ξ)ˣ) : multiplierSubring ξ),
      by simp, by simp⟩
  have hnegU_coe (w : (multiplierSubring ξ)ˣ) : ((negU w : (multiplierSubring ξ)ˣ) : ℝ) =
      -((w : (multiplierSubring ξ)ˣ) : ℝ) := rfl
  rcases lt_trichotomy |(v : ℝ)| 1 with hlt | heq | hgt
  · have hvinv : (((v⁻¹ : (multiplierSubring ξ)ˣ) : multiplierSubring ξ) : ℝ) = (v : ℝ)⁻¹ := by
      have h1 := congrArg (fun x : multiplierSubring ξ ↦ (x : ℝ)) v.val_inv
      rw [Subring.coe_mul, Subring.coe_one] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hinv_gt : 1 < |(((v⁻¹ : (multiplierSubring ξ)ˣ) : multiplierSubring ξ) : ℝ)| := by
      rw [hvinv, abs_inv]
      exact (one_lt_inv₀ (abs_pos.mpr hne)).mpr hlt
    have hvinv_ne : (((v⁻¹ : (multiplierSubring ξ)ˣ) : multiplierSubring ξ) : ℝ) ≠ 0 := by
      rw [hvinv]; exact inv_ne_zero hne
    rcases lt_or_gt_of_ne hvinv_ne with hneg | hpos
    · have hgt_neg : 1 < (negU v⁻¹ : ℝ) := by
        rw [hnegU_coe]; rwa [abs_of_neg hneg] at hinv_gt
      obtain ⟨t, _, ht⟩ :=
        exists_pow_eq_periodUnit_of_isPrimitivePeriod hprim hqi (negU v⁻¹) hgt_neg
      rw [hnegU_coe, hvinv] at ht
      refine ⟨-(t : ℤ), Or.inr ?_⟩
      rw [zpow_neg, zpow_natCast, ← ht, inv_neg, neg_neg, inv_inv]
    · have hgt_pos : 1 < (((v⁻¹ : (multiplierSubring ξ)ˣ) : multiplierSubring ξ) : ℝ) := by
        rwa [abs_of_pos hpos] at hinv_gt
      obtain ⟨t, _, ht⟩ :=
        exists_pow_eq_periodUnit_of_isPrimitivePeriod hprim hqi v⁻¹ hgt_pos
      rw [hvinv] at ht
      refine ⟨-(t : ℤ), Or.inl ?_⟩
      rw [zpow_neg, zpow_natCast, ← ht, inv_inv]
  · rcases eq_or_eq_neg_of_abs_eq heq with h1 | hm1
    · exact ⟨0, Or.inl (by simpa using h1)⟩
    · exact ⟨0, Or.inr (by simpa using hm1)⟩
  · rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hgt_neg : 1 < (negU v : ℝ) := by
        rw [hnegU_coe]; rwa [abs_of_neg hneg] at hgt
      obtain ⟨t, _, ht⟩ :=
        exists_pow_eq_periodUnit_of_isPrimitivePeriod hprim hqi (negU v) hgt_neg
      rw [hnegU_coe] at ht
      exact ⟨t, Or.inr (by rw [zpow_natCast]; linarith)⟩
    · have hgt_pos : 1 < (v : ℝ) := by rwa [abs_of_pos hpos] at hgt
      obtain ⟨t, _, ht⟩ := exists_pow_eq_periodUnit_of_isPrimitivePeriod hprim hqi v hgt_pos
      exact ⟨t, Or.inl (by simpa using ht)⟩

end FundamentalUnit

/-! ### 4. Domain-Authentic Witnesses -/

section Witnesses

/-- Concrete witness on `φ = (1 + √5) / 2 = [\overline{1}]`: `periodUnit φ 1 = φ`, it is a unit
of `Real.multiplierSubring φ`, and its norm in `ℚ(φ)` is `-1`. -/
theorem goldenRatio_periodUnit_witness :
    let φ : ℝ := (1 + √5) / 2
    periodUnit φ 1 = φ ∧
      IsUnit (⟨periodUnit φ 1, periodUnit_mem_multiplierSubring
        goldenRatio_isPurelyPeriodicWith_one.1⟩ : multiplierSubring φ) ∧
      ∃ hqi : IsQuadraticIrrational φ,
        Algebra.norm ℚ ((multiplierToIntRing hqi ⟨periodUnit φ 1,
          periodUnit_mem_multiplierSubring goldenRatio_isPurelyPeriodicWith_one.1⟩ :
            𝓞 (IntermediateField.adjoin ℚ ({φ} : Set ℝ))) :
          IntermediateField.adjoin ℚ ({φ} : Set ℝ)) = -1 := by
  intro φ
  have hp := goldenRatio_isPurelyPeriodicWith_one.1
  have hu : periodUnit φ 1 = φ := by
    rw [periodUnit_def, show (1 : ℕ) - 1 = 0 by rfl, Dynamics.convDenPred_zero,
      Dynamics.convDenPred_succ, Dynamics.convDen_zero]
    norm_num
  have hqi : IsQuadraticIrrational φ := IsPurelyPeriodic.isQuadraticIrrational ⟨1, hp⟩
  refine ⟨hu, isUnit_periodUnit_multiplierSubring hp, hqi, ?_⟩
  simpa using norm_periodUnit_eq_neg_one_pow hp hqi

/-- Positive witness: `2 + √5 = [\overline{4}]` is purely periodic with period `1`. -/
theorem two_add_sqrt_five_isPurelyPeriodicWith_one :
    IsPurelyPeriodicWith (2 + √5) 1 := by
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2lt : (2 : ℝ) < √5 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : √5 < 3 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hirr : Irrational (2 + √5) := by
    rintro ⟨q, hq⟩
    exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5))
      ⟨q - 2, by push_cast; linarith⟩
  have hfl : ⌊2 + √5⌋ = 4 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith,
    by push_cast; linarith⟩
  refine (isPurelyPeriodicWith_iff_cfIter_eq hirr le_rfl).mpr ?_
  rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, Int.fract, hfl, inv_eq_iff_eq_inv]
  push_cast
  exact eq_inv_of_mul_eq_one_left (by nlinarith [hsq])

/-- Concrete witness on `ξ = 2 + √5 = [\overline{4}]`: `ξ` is purely periodic with primitive
period `1`, `periodUnit ξ 1 = 2 + √5 = ((1 + √5) / 2) ^ 3`, and `IsUnit` in `multiplierSubring ξ`.
-/
theorem two_add_sqrt_five_multiplier_witness :
    let ξ : ℝ := 2 + √5
    IsPrimitivePeriod ξ 1 ∧ periodUnit ξ 1 = 2 + √5 ∧
      2 + √5 = ((1 + √5) / 2) ^ 3 ∧
      IsUnit (⟨periodUnit ξ 1, periodUnit_mem_multiplierSubring
        two_add_sqrt_five_isPurelyPeriodicWith_one⟩ : multiplierSubring ξ) := by
  intro ξ
  have hp1 : IsPurelyPeriodicWith ξ 1 := two_add_sqrt_five_isPurelyPeriodicWith_one
  have hprim : IsPrimitivePeriod ξ 1 := ⟨hp1, fun _ hM ↦ hM.period_pos⟩
  have hu : periodUnit ξ 1 = ξ := by
    rw [periodUnit_def, show (1 : ℕ) - 1 = 0 by rfl, Dynamics.convDenPred_zero,
      Dynamics.convDenPred_succ, Dynamics.convDen_zero]
    norm_num
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpow : 2 + √5 = ((1 + √5) / 2) ^ 3 := by
    have h1 : ((1 + √5) / 2) ^ 3 = (1 + 3 * √5 + 3 * √5 ^ 2 + √5 ^ 3) / 8 := by ring
    have h3 : √5 ^ 3 = √5 ^ 2 * √5 := by ring
    rw [h1, h3, hsq]; ring
  exact ⟨hprim, hu, hpow, isUnit_periodUnit_multiplierSubring hp1⟩

end Witnesses

end Real
