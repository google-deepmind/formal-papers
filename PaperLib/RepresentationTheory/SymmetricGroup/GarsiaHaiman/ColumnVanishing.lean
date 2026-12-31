/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy

/-!
# Column vanishing for the transformed Macdonald characterization

Replacing an alphabet `X` by `(u-1)X` multiplies each power sum of degree `k`
by `u^k - 1`. Column vanishing tests the resulting class function by summing
it over permutations preserving each column. The tests use total content,
so they require only part of the dominance triangularity in conditions
(A1) and (A2) of Haglund, Haiman and Loehr.

## References

* J. Haglund, M. Haiman and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  J. Amer. Math. Soc. **18** (2005), §5, (A1) and (A2).
-/

public section

namespace PaperLib.GarsiaHaiman

open Equiv TauCeti

variable {n : ℕ}

/-- The factor on the power sum of cycle type `σ.partition` under `X ↦ (u - 1) X`. -/
noncomputable def cycleFactor (u : ℝ) (σ : Perm (Fin n)) : ℂ :=
  (σ.partition.parts.map fun k ↦ (u : ℂ) ^ k - 1).prod

theorem cycleFactor_def (u : ℝ) (σ : Perm (Fin n)) :
    cycleFactor u σ = (σ.partition.parts.map fun k ↦ (u : ℂ) ^ k - 1).prod := (rfl)

theorem ofReal_cycleFactor (u : ℝ) (σ : Perm (Fin n)) :
    ((σ.partition.parts.map fun k ↦ u ^ k - 1).prod : ℝ) = cycleFactor u σ := by
  change Complex.ofRealHom _ = _
  simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, Complex.ofRealHom_eq_coe,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, cycleFactor_def]

/-- The cycle weight preserves class functions. -/
theorem mul_cycleFactor_mem {f : Perm (Fin n) → ℂ} (hf : f ∈ ClassFunction ℂ _) (u : ℝ) :
    (fun σ ↦ f σ * cycleFactor u σ) ∈ ClassFunction ℂ _ := by
  refine ClassFunction.mem_iff.mpr fun σ τ ↦ ?_
  have h : IsConj (τ * σ * τ⁻¹) σ := (isConj_iff.mpr ⟨τ, rfl⟩).symm
  rw [ClassFunction.mem_iff.mp hf σ τ, cycleFactor_def, cycleFactor_def,
    Perm.partition_eq_of_isConj.mp h]

/-- The column test at shapes other than `μ` whose total content is at most that of `μ`. -/
def ColumnVanishing (μ : YoungDiagram) (u : ℝ) (f : Perm (Fin n) → ℂ) : Prop :=
  ∀ (ν : YoungDiagram) (e : Fin n ≃ ↥ν.cells), ν ≠ μ → ν.contentSum ≤ μ.contentSum →
    ∑ σ : Perm (Fin n), (if ∀ i, (e (σ i)).val.2 = (e i).val.2
      then f σ * cycleFactor u σ else 0) = 0

theorem columnVanishing_iff (μ : YoungDiagram) (u : ℝ) (f : Perm (Fin n) → ℂ) :
    ColumnVanishing μ u f ↔
      ∀ (ν : YoungDiagram) (e : Fin n ≃ ↥ν.cells), ν ≠ μ → ν.contentSum ≤ μ.contentSum →
        ∑ σ : Perm (Fin n), (if ∀ i, (e (σ i)).val.2 = (e i).val.2
          then f σ * cycleFactor u σ else 0) = 0 := (Iff.rfl)

/-- The sign changes each cycle factor and contributes an overall power of `-1`. -/
theorem sign_mul_prod_one_sub_pow {R : Type*} [CommRing R] (σ : Perm (Fin n)) (t : R) :
    ((Perm.sign σ : ℤ) : R) * (σ.partition.parts.map fun k ↦ 1 - t ^ k).prod =
      (-1 : R) ^ n * (σ.partition.parts.map fun k ↦ t ^ k - 1).prod := by
  simp only [Perm.sign_of_parts_partition, Fintype.card_fin, pow_add,
    Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]
  congr 1
  simpa [Multiset.map_map, Function.comp_def] using
    (Multiset.prod_map_neg (σ.partition.parts.map fun k ↦ 1 - t ^ k)).symm

open scoped Classical in
/-- Rewrite the vanishing alternating supertrace in complex cycle weights. -/
theorem sum_trace_cycle_eq_zero_of_sum_sign_eq_zero (K : Subgroup (Perm (Fin n)))
    (f : Perm (Fin n) → ℝ) (q : ℝ)
    (h : ∑ σ : K, ((Perm.sign σ.val : ℤ) : ℝ) * f σ.val *
      (σ.val.partition.parts.map fun k ↦ 1 - q ^ k).prod = 0) :
    ∑ σ : K, (f σ.val : ℂ) * cycleFactor q σ.val = 0 := by
  have hr : ∑ σ : K, f σ.val * (σ.val.partition.parts.map fun k ↦ q ^ k - 1).prod = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0)))
    rw [mul_zero, Finset.mul_sum, ← h]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_left_comm, ← sign_mul_prod_one_sub_pow, ← mul_assoc, mul_comm (f σ.val)]
  simpa only [← ofReal_cycleFactor, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_zero] using congrArg Complex.ofReal hr

end PaperLib.GarsiaHaiman
