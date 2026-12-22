module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.PeriodicTheta

import PaperLib.Analysis.Fourier.ChebyshevOptimality
import PaperLib.Analysis.Fourier.FejerStability

/-!
# Universal Optimality of Equispaced Circle Configurations for Periodic Gaussian Energy

This module develops periodic equispaced configurations on `UnitAddCircle = ℝ / ℤ`, the
normalized periodic Jacobi theta pair-interaction energy `AddCircle.periodicThetaEnergy`, and
a proof of the 1-dimensional Cohn–Kumar universal optimality theorem for periodic Gaussian
potentials:

1. **Equispaced configurations (`AddCircle.IsEquispaced`)**: permutation- and shift-invariant
   characterization of `n`-point configurations congruent on `UnitAddCircle` to the regular grid
   `j ↦ ((j : ℝ) / n : UnitAddCircle)`, together with injectivity, exact `Fin 0`/`Fin 1`/`Fin 2`
   characterizations, and exact theta-sum evaluation at arbitrary shifts via Fourier orthogonality.
2. **Periodic theta pair-interaction energy (`AddCircle.periodicThetaEnergy`)**: invariance under
   circle translations and index permutations, and exact evaluation on equispaced configurations.
3. **Cohn–Kumar universal optimality (`AddCircle.cohnKumar_periodicThetaEnergy_le`)**:
   proof (via the Jacobi triple product in `1 + cos (2 π u)` and the Chebyshev-cone theorem
   `AddCircle.sum_eval_cosTwoPi_ge_equispaced_of_nonnegOneAdd`) that equispaced configurations
   uniquely minimize `periodicThetaEnergy α` for every `0 < α` and `0 < n`, together with its
   direct energy corollaries.
4. **Base cases and sharpness**: direct proofs for `n = 1`, `n = 2`, collapsed configurations, and
   the degenerate `α = 0` case (under Lean's `tsum = 0` convention for divergent series).

## Main declarations

* `AddCircle.IsEquispaced`, `AddCircle.isEquispaced_def`, `AddCircle.isEquispaced_add_const`,
  `AddCircle.isEquispaced_const_add`, `AddCircle.isEquispaced_sub_const`,
  `AddCircle.isEquispaced_comp_equiv`, `AddCircle.isEquispaced_grid`,
  `AddCircle.IsEquispaced.injective`, `AddCircle.isEquispaced_fin_zero`,
  `AddCircle.isEquispaced_fin_one`, `AddCircle.isEquispaced_fin_two_iff`.
* `AddCircle.periodicThetaEnergy`, `AddCircle.periodicThetaEnergy_def`,
  `AddCircle.periodicThetaEnergy_add_const`, `AddCircle.periodicThetaEnergy_comp_equiv`,
  `AddCircle.periodicThetaEnergy_eq_of_isEquispaced`,
  `AddCircle.sum_periodicTheta_equispaced_eq`, `AddCircle.sum_periodicTheta_equispaced_zero`.
* `AddCircle.cohnKumar_periodicThetaEnergy_le`,
  `AddCircle.cohnKumar_periodicThetaEnergy_lt_of_not_isEquispaced`,
  `AddCircle.cohnKumar_sum_periodicTheta_le`,
  `AddCircle.cohnKumar_jacobiTheta₃_le_periodicThetaEnergy`.
* `AddCircle.periodicThetaEnergy_fin_one_eq`, `AddCircle.periodicThetaEnergy_fin_two_le`,
  `AddCircle.periodicThetaEnergy_fin_two_zero_gt`, `AddCircle.not_cohnKumar_iff_at_zero_alpha`.

## References

* Markus Faulhuber, Stefan Steinerberger, *Maximal Polarization for Periodic Configurations on
  the Real Line*, arXiv:2305.01532 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators

namespace AddCircle

/-! ### 1. Equispaced Circle Configurations and Pair Energy -/

/-- A finite configuration `x : Fin n → UnitAddCircle` is *equispaced* if up to a permutation of
indices and a global translation on `UnitAddCircle = ℝ / ℤ`, it coincides with the regular grid
`j ↦ ((j : ℝ) / n : UnitAddCircle)`. -/
def IsEquispaced {n : ℕ} (x : Fin n → UnitAddCircle) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∃ z : UnitAddCircle,
    ∀ j : Fin n, x (π j) = (((j : ℝ) / n : ℝ) : UnitAddCircle) + z

/-- Definitional unfolding of `AddCircle.IsEquispaced`. -/
theorem isEquispaced_def {n : ℕ} (x : Fin n → UnitAddCircle) :
    IsEquispaced x =
      (∃ π : Equiv.Perm (Fin n), ∃ z : UnitAddCircle,
        ∀ j : Fin n, x (π j) = (((j : ℝ) / n : ℝ) : UnitAddCircle) + z) := by rfl

/-- Translation invariance (`+ z`) of `AddCircle.IsEquispaced`. -/
@[simp]
theorem isEquispaced_add_const {n : ℕ} (x : Fin n → UnitAddCircle) (z : UnitAddCircle) :
    IsEquispaced (fun j ↦ x j + z) ↔ IsEquispaced x := by
  constructor
  · rintro ⟨π, z₀, h⟩
    refine ⟨π, z₀ - z, fun j ↦ ?_⟩
    have hj := h j
    dsimp only at hj
    calc x (π j) = (x (π j) + z) - z := (add_sub_cancel_right _ _).symm
      _ = (((j : ℝ) / n : ℝ) : UnitAddCircle) + z₀ - z := by rw [hj]
      _ = (((j : ℝ) / n : ℝ) : UnitAddCircle) + (z₀ - z) := by abel
  · rintro ⟨π, z₀, h⟩
    refine ⟨π, z₀ + z, fun j ↦ ?_⟩
    dsimp only
    rw [h j, add_assoc]

/-- Left-translation invariance (`z +`) of `AddCircle.IsEquispaced`. -/
@[simp]
theorem isEquispaced_const_add {n : ℕ} (z : UnitAddCircle) (x : Fin n → UnitAddCircle) :
    IsEquispaced (fun j ↦ z + x j) ↔ IsEquispaced x := by
  simpa only [add_comm z] using isEquispaced_add_const x z

/-- Right-subtraction invariance (`- z`) of `AddCircle.IsEquispaced`. -/
@[simp]
theorem isEquispaced_sub_const {n : ℕ} (x : Fin n → UnitAddCircle) (z : UnitAddCircle) :
    IsEquispaced (fun j ↦ x j - z) ↔ IsEquispaced x := by
  simpa only [sub_eq_add_neg] using isEquispaced_add_const x (-z)

/-- Permutation invariance of `AddCircle.IsEquispaced`. -/
@[simp]
theorem isEquispaced_comp_equiv {n : ℕ} (x : Fin n → UnitAddCircle) (σ : Equiv.Perm (Fin n)) :
    IsEquispaced (x ∘ σ) ↔ IsEquispaced x := by
  constructor
  · rintro ⟨π, z, h⟩
    exact ⟨σ * π, z, fun j ↦ h j⟩
  · rintro ⟨π, z, h⟩
    refine ⟨σ.symm * π, z, fun j ↦ ?_⟩
    simp [Function.comp_apply, h j]

/-- The canonical regular grid `j ↦ ((j : ℝ) / n : UnitAddCircle)` is equispaced. -/
theorem isEquispaced_grid (n : ℕ) :
    IsEquispaced (fun j : Fin n ↦ (((j : ℝ) / n : ℝ) : UnitAddCircle)) :=
  ⟨Equiv.refl _, 0, fun j ↦ by simp⟩

/-- Every equispaced configuration `x : Fin n → UnitAddCircle` is injective. -/
theorem IsEquispaced.injective {n : ℕ} {x : Fin n → UnitAddCircle} (hx : IsEquispaced x) :
    Function.Injective x := by
  obtain ⟨π, z, h⟩ := hx
  intro a b hab
  obtain ⟨j, rfl⟩ := π.surjective a
  obtain ⟨k, rfl⟩ := π.surjective b
  have hjk : (((j : ℝ) / n : ℝ) : UnitAddCircle) = (((k : ℝ) / n : ℝ) : UnitAddCircle) := by
    have h1 := h j
    have h2 := h k
    rw [hab] at h1
    exact add_right_cancel (h1.symm.trans h2)
  have hsub : ((((j : ℝ) - (k : ℝ)) / n : ℝ) : UnitAddCircle) = 0 := by
    rw [sub_div, coe_sub, hjk, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨m, hm⟩ := hsub
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hdiff : (j : ℤ) - (k : ℤ) = m * (n : ℤ) := by
    have hm' : ((j : ℝ) - (k : ℝ)) / n = m := by simpa using hm.symm
    have hmul : (j : ℝ) - (k : ℝ) = (m : ℝ) * n := by
      calc (j : ℝ) - (k : ℝ) = ((j : ℝ) - (k : ℝ)) / n * n := by field_simp [hn_pos.ne']
        _ = m * n := by rw [hm']
    exact_mod_cast hmul
  have hj_lt : (j : ℤ) < n := Int.ofNat_lt.mpr j.isLt
  have hk_lt : (k : ℤ) < n := Int.ofNat_lt.mpr k.isLt
  have hm0 : m = 0 := by nlinarith
  have hjk_int : (j : ℤ) = k := by
    rw [hm0, zero_mul, sub_eq_zero] at hdiff
    exact hdiff
  have hjk_nat : (j : ℕ) = (k : ℕ) := by exact_mod_cast hjk_int
  rw [Fin.ext hjk_nat]

/-- Every configuration of `0` points is vacuously equispaced. -/
theorem isEquispaced_fin_zero (x : Fin 0 → UnitAddCircle) : IsEquispaced x :=
  ⟨Equiv.refl _, 0, fun j ↦ j.elim0⟩

/-- Every `1`-point configuration on `UnitAddCircle` is equispaced. -/
theorem isEquispaced_fin_one (x : Fin 1 → UnitAddCircle) : IsEquispaced x :=
  ⟨Equiv.refl _, x 0, fun j ↦ by
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    simp⟩

/-- Exact characterization of equispaced `2`-point configurations on `UnitAddCircle`. -/
theorem isEquispaced_fin_two_iff (x : Fin 2 → UnitAddCircle) :
    IsEquispaced x ↔ x 0 - x 1 = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have hhalf_neg : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← coe_neg, ← sub_eq_zero, ← coe_sub]
    have hneg : (-(1 / 2 : ℝ) - 1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) := by norm_num
    rw [hneg]
    simp
  constructor
  · rintro ⟨π, z, h⟩
    have hπ : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h0 := h 0
    have h1 := h 1
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, coe_zero, zero_add, Fin.val_one,
      Nat.cast_one, Nat.cast_ofNat] at h0 h1
    match ha : π 0, hb : π 1 with
    | 0, 0 => exact absurd (ha.trans hb.symm) hπ
    | 0, 1 =>
      rw [ha] at h0; rw [hb] at h1
      calc x 0 - x 1 = z - (((1 / 2 : ℝ) : UnitAddCircle) + z) := by rw [h0, h1]
        _ = -((1 / 2 : ℝ) : UnitAddCircle) := by abel
        _ = ((1 / 2 : ℝ) : UnitAddCircle) := hhalf_neg
    | 1, 0 =>
      rw [ha] at h0; rw [hb] at h1
      calc x 0 - x 1 = (((1 / 2 : ℝ) : UnitAddCircle) + z) - z := by rw [h0, h1]
        _ = ((1 / 2 : ℝ) : UnitAddCircle) := by abel
    | 1, 1 => exact absurd (ha.trans hb.symm) hπ
  · intro hx
    refine ⟨Equiv.refl _, x 0, fun j ↦ ?_⟩
    fin_cases j
    · simp
    · simp only [Equiv.refl_apply, Nat.cast_one, Nat.cast_ofNat]
      change x 1 = (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) + x 0
      have hsub : x 1 = x 0 - ((1 / 2 : ℝ) : UnitAddCircle) := by
        calc x 1 = x 0 - (x 0 - x 1) := by abel
          _ = x 0 - ((1 / 2 : ℝ) : UnitAddCircle) := by rw [hx]
      rw [hsub, sub_eq_add_neg, hhalf_neg, add_comm]

/-- Normalized periodic Jacobi theta pair-interaction energy
`(1 / n) * ∑ j, ∑ k, AddCircle.periodicTheta α (x j - x k)` on `UnitAddCircle`. -/
def periodicThetaEnergy (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, periodicTheta α (x j - x k)

/-- Definitional unfolding of `AddCircle.periodicThetaEnergy`. -/
theorem periodicThetaEnergy_def (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle) :
    periodicThetaEnergy α x =
      (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, periodicTheta α (x j - x k) := by rfl

/-- Translation invariance of `AddCircle.periodicThetaEnergy`. -/
@[simp]
theorem periodicThetaEnergy_add_const (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (z : UnitAddCircle) :
    periodicThetaEnergy α (fun j ↦ x j + z) = periodicThetaEnergy α x := by
  simp [periodicThetaEnergy_def]

/-- Permutation invariance of `AddCircle.periodicThetaEnergy`. -/
@[simp]
theorem periodicThetaEnergy_comp_equiv (α : ℝ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (σ : Equiv.Perm (Fin n)) :
    periodicThetaEnergy α (x ∘ σ) = periodicThetaEnergy α x := by
  simp only [periodicThetaEnergy_def, Function.comp_apply]
  congr 1
  have hinner (a : Fin n) :
      (∑ k : Fin n, periodicTheta α (x a - x (σ k))) =
        ∑ k : Fin n, periodicTheta α (x a - x k) :=
    Equiv.sum_comp σ fun k ↦ periodicTheta α (x a - x k)
  calc
    (∑ j : Fin n, ∑ k : Fin n, periodicTheta α (x (σ j) - x (σ k)))
        = ∑ j : Fin n, ∑ k : Fin n, periodicTheta α (x (σ j) - x k) := by
          refine Finset.sum_congr rfl fun j _ ↦ hinner (σ j)
    _ = ∑ j : Fin n, ∑ k : Fin n, periodicTheta α (x j - x k) :=
          Equiv.sum_comp σ fun j ↦ ∑ k : Fin n, periodicTheta α (x j - x k)

private lemma grid_sub_grid_eq_mod {n : ℕ} (hn : 0 < n) (j k : Fin n) :
    ((((j : ℝ) / n : ℝ) : UnitAddCircle) - (((k : ℝ) / n : ℝ) : UnitAddCircle)) =
      (((((n + (j : ℕ) - (k : ℕ)) % n : ℕ) : ℝ) / n : ℝ) : UnitAddCircle) := by
  rw [← coe_sub]
  have hdiff : ((j : ℝ) / n - (k : ℝ) / n) -
      (((n + (j : ℕ) - (k : ℕ)) % n : ℕ) : ℝ) / n =
      if (k : ℕ) ≤ (j : ℕ) then (0 : ℤ) else (-1 : ℤ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    split_ifs with hkj
    · have hmod : (n + (j : ℕ) - (k : ℕ)) % n = (j : ℕ) - (k : ℕ) := by
        have h1 : n + (j : ℕ) - (k : ℕ) = ((j : ℕ) - (k : ℕ)) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.cast_sub hkj]
      simp [sub_div]
    · have hjk : (j : ℕ) < (k : ℕ) := lt_of_not_ge hkj
      have hlt : n + (j : ℕ) - (k : ℕ) < n := by omega
      have hmod : (n + (j : ℕ) - (k : ℕ)) % n = n + (j : ℕ) - (k : ℕ) :=
        Nat.mod_eq_of_lt hlt
      rw [hmod, Nat.cast_sub (by omega), Nat.cast_add]
      field_simp [hn_ne]
      ring
  have hcoe : ((((j : ℝ) / n - (k : ℝ) / n) -
      ((((n + (j : ℕ) - (k : ℕ)) % n : ℕ) : ℝ) / n : ℝ) : ℝ) : UnitAddCircle) = 0 := by
    rw [hdiff]
    split_ifs <;> simp
  exact sub_eq_zero.mp (by rwa [coe_sub] at hcoe)

private lemma equiv_grid_shift {n : ℕ} (hn : 0 < n) (k : Fin n) :
    Function.Bijective fun j : Fin n ↦ (⟨(n + (j : ℕ) - (k : ℕ)) % n,
      Nat.mod_lt _ hn⟩ : Fin n) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, rfl⟩
  have hval : (n + (a : ℕ) - (k : ℕ)) % n = (n + (b : ℕ) - (k : ℕ)) % n :=
    congrArg Fin.val hab
  have ha : (a : ℕ) < n := a.isLt
  have hb : (b : ℕ) < n := b.isLt
  have hk : (k : ℕ) < n := k.isLt
  have hsum_a : n + (a : ℕ) - (k : ℕ) < 2 * n := by omega
  have hsum_b : n + (b : ℕ) - (k : ℕ) < 2 * n := by omega
  have heq : (a : ℕ) = (b : ℕ) := by
    rcases le_or_gt (k : ℕ) (a : ℕ) with hka | hka <;>
    rcases le_or_gt (k : ℕ) (b : ℕ) with hkb | hkb
    · have ha1 : (n + (a : ℕ) - (k : ℕ)) % n = (a : ℕ) - (k : ℕ) := by
        rw [show n + (a : ℕ) - (k : ℕ) = ((a : ℕ) - (k : ℕ)) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hb1 : (n + (b : ℕ) - (k : ℕ)) % n = (b : ℕ) - (k : ℕ) := by
        rw [show n + (b : ℕ) - (k : ℕ) = ((b : ℕ) - (k : ℕ)) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have ha1 : (n + (a : ℕ) - (k : ℕ)) % n = (a : ℕ) - (k : ℕ) := by
        rw [show n + (a : ℕ) - (k : ℕ) = ((a : ℕ) - (k : ℕ)) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hb1 : (n + (b : ℕ) - (k : ℕ)) % n = n + (b : ℕ) - (k : ℕ) :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have ha1 : (n + (a : ℕ) - (k : ℕ)) % n = n + (a : ℕ) - (k : ℕ) :=
        Nat.mod_eq_of_lt (by omega)
      have hb1 : (n + (b : ℕ) - (k : ℕ)) % n = (b : ℕ) - (k : ℕ) := by
        rw [show n + (b : ℕ) - (k : ℕ) = ((b : ℕ) - (k : ℕ)) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have ha1 : (n + (a : ℕ) - (k : ℕ)) % n = n + (a : ℕ) - (k : ℕ) :=
        Nat.mod_eq_of_lt (by omega)
      have hb1 : (n + (b : ℕ) - (k : ℕ)) % n = n + (b : ℕ) - (k : ℕ) :=
        Nat.mod_eq_of_lt (by omega)
      omega
  exact Fin.ext heq

/-- **Equispaced pair-energy evaluation**: for `0 < n` and equispaced
`x : Fin n → UnitAddCircle`, `periodicThetaEnergy α x` equals
`∑ j, periodicTheta α ((j : ℝ) / n)`. -/
theorem periodicThetaEnergy_eq_of_isEquispaced (α : ℝ) {n : ℕ} (hn : 0 < n)
    {x : Fin n → UnitAddCircle} (hx : IsEquispaced x) :
    periodicThetaEnergy α x =
      ∑ j : Fin n, periodicTheta α (((j : ℝ) / n : ℝ) : UnitAddCircle) := by
  obtain ⟨π, z, hπ⟩ := hx
  have hfun : x ∘ π = fun j : Fin n ↦ (((j : ℝ) / n : ℝ) : UnitAddCircle) + z := funext hπ
  rw [← periodicThetaEnergy_comp_equiv α x π, hfun, periodicThetaEnergy_add_const,
    periodicThetaEnergy_def]
  have hrow (k : Fin n) :
      (∑ j : Fin n,
        periodicTheta α ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
          (((k : ℝ) / n : ℝ) : UnitAddCircle))) =
      ∑ j : Fin n, periodicTheta α (((j : ℝ) / n : ℝ) : UnitAddCircle) := by
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (equiv_grid_shift hn k)
    calc ∑ j : Fin n,
          periodicTheta α ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
            (((k : ℝ) / n : ℝ) : UnitAddCircle))
        = ∑ j : Fin n, periodicTheta α (((((σ j : ℕ) : ℝ) / n : ℝ) : UnitAddCircle)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [grid_sub_grid_eq_mod hn j k]
          rfl
      _ = ∑ j : Fin n, periodicTheta α (((j : ℝ) / n : ℝ) : UnitAddCircle) :=
          Equiv.sum_comp σ fun j : Fin n ↦ periodicTheta α (((j : ℝ) / n : ℝ) : UnitAddCircle)
  have hdouble :
      (∑ j : Fin n, ∑ k : Fin n,
        periodicTheta α ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
          (((k : ℝ) / n : ℝ) : UnitAddCircle))) =
      (n : ℝ) * ∑ j : Fin n, periodicTheta α (((j : ℝ) / n : ℝ) : UnitAddCircle) := by
    rw [Finset.sum_comm]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hdouble, inv_mul_cancel_left₀ hn_ne]

private lemma fourier_coe_div_mul_int (k : ℤ) (n : ℕ) (m : ℤ) (j : Fin n)
    (hk : k = (n : ℤ) * m) (hn : 0 < n) :
    fourier (T := 1) k (((j : ℝ) / n : ℝ) : UnitAddCircle) = 1 := by
  rw [hk, fourier_coe_apply, Complex.ofReal_one, div_one]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : (2 : ℂ) * Real.pi * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) *
      ((((j : ℝ) / n : ℝ) : ℝ) : ℂ) =
      ((m * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hn_ne]
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I (m * (j : ℤ))

/-- **Equispaced theta-sum reduction**: for `0 < α`, `0 < n`, and any `x : UnitAddCircle`,
`∑ j : Fin n, periodicTheta α (x - j / n) = n * periodicTheta (n² * α) (n • x)`. -/
theorem sum_periodicTheta_equispaced_eq {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x : UnitAddCircle) :
    ∑ j : Fin n, periodicTheta α (x - (((j : ℝ) / n : ℝ) : UnitAddCircle)) =
      (n : ℝ) * periodicTheta ((n : ℝ) ^ 2 * α) (n • x) := by
  induction x using QuotientAddGroup.induction_on with | H t =>
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hαn : 0 < (n : ℝ) ^ 2 * α := by positivity
  apply Complex.ofReal_injective
  push_cast
  have hlhs_pt (j : Fin n) :
      (periodicTheta α ((t : UnitAddCircle) - (((j : ℝ) / n : ℝ) : UnitAddCircle)) : ℂ) =
      ∑' k : ℤ, (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k * (t - (j : ℝ) / n)) := by
    rw [← coe_sub, periodicTheta_coe, Real.periodicTheta_eq_tsum_cexp hα]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  have hsumm (j : Fin n) : Summable fun k : ℤ ↦
      (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k * (t - (j : ℝ) / n)) := by
    refine (Real.summable_exp_neg_pi_mul_sq_int hα).of_norm_bounded fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * k * (t - (j : ℝ) / n)).re = 0 := by
      have h_eq : 2 * (Real.pi : ℂ) * Complex.I * k * (t - (j : ℝ) / n) =
          ((2 * Real.pi * k * (t - (j : ℝ) / n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h_eq]; simp
    rw [hre, Real.exp_zero, mul_one]
    have hexp : Real.exp (-Real.pi * α * (k : ℝ) ^ 2) = Real.exp (-Real.pi * (k : ℝ) ^ 2 * α) := by
      congr 1; ring
    exact hexp.le
  simp_rw [hlhs_pt]
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hsumm j)]
  have hterm (k : ℤ) :
      (∑ j : Fin n, (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k * (t - (j : ℝ) / n))) =
      if (n : ℤ) ∣ k then
        (n : ℂ) * ((Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * k * t))
      else 0 := by
    have hfact (j : Fin n) :
        Complex.exp (2 * Real.pi * Complex.I * k * (t - (j : ℝ) / n)) =
        Complex.exp (2 * Real.pi * Complex.I * k * t) *
          Complex.exp (-2 * Real.pi * Complex.I * k * (((j : ℝ) / n : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hfact, ← mul_assoc, ← Finset.mul_sum]
    split_ifs with hdvd
    · obtain ⟨m, hm⟩ := hdvd
      have hsum_one : (∑ j : Fin n,
          Complex.exp (-2 * Real.pi * Complex.I * k * (((j : ℝ) / n : ℝ) : ℂ))) = n := by
        have h1 (j : Fin n) :
            Complex.exp (-2 * Real.pi * Complex.I * k * (((j : ℝ) / n : ℝ) : ℂ)) = 1 := by
          have hfou := fourier_coe_div_mul_int (-k) n (-m) j (by linarith) hn
          rw [fourier_coe_apply, Complex.ofReal_one, div_one] at hfou
          convert hfou using 2
          push_cast; ring
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hsum_one]
      ring
    · have hk1 : 1 ≤ k.natAbs := by
        by_contra h0
        have hk0 : k = 0 := by omega
        exact hdvd ⟨0, by simp [hk0]⟩
      by_cases hk2 : k.natAbs < n
      · have h0 : ∑ j : Fin n,
            Complex.exp (-2 * Real.pi * Complex.I * k * (((j : ℝ) / n : ℝ) : ℂ)) = 0 := by
          convert expSum_equispaced_eq_zero hn 0 hk1 hk2 using 3
          push_cast; ring
        rw [h0, mul_zero]
      · let r : ℤ := k % (n : ℤ)
        have hr_nn : 0 ≤ r := Int.emod_nonneg k (by positivity)
        have hr_lt : r < n := Int.emod_lt_of_pos k (by positivity)
        have hr_ne : r ≠ 0 := by
          intro h0
          exact hdvd (Int.dvd_of_emod_eq_zero h0)
        have hr1 : 1 ≤ r.natAbs := Int.natAbs_pos.mpr hr_ne |>.nat_succ_le
        have hr2 : r.natAbs < n := by omega
        have hcongr (j : Fin n) :
            Complex.exp (-2 * Real.pi * Complex.I * k * (((j : ℝ) / n : ℝ) : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * r * (((j : ℝ) / n : ℝ) : ℂ)) := by
          have hk_eq : k = (n : ℤ) * (k / (n : ℤ)) + r := by
            linarith [Int.mul_ediv_add_emod k (n : ℤ)]
          have h1 := fourier_coe_div_mul_int (-((n : ℤ) * (k / (n : ℤ)))) n
            (-(k / (n : ℤ))) j (by ring) hn
          rw [fourier_coe_apply, Complex.ofReal_one, div_one] at h1
          have hsplit : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
              (((j : ℝ) / n : ℝ) : ℂ) =
              2 * Real.pi * Complex.I * (((-((n : ℤ) * (k / (n : ℤ))) : ℤ) : ℂ)) *
                (((j : ℝ) / n : ℝ) : ℂ) +
              (-2 * Real.pi * Complex.I * (r : ℂ) * (((j : ℝ) / n : ℝ) : ℂ)) := by
            have hkc : (k : ℂ) = (((n : ℤ) * (k / (n : ℤ)) + r : ℤ) : ℂ) := by
              exact_mod_cast hk_eq
            rw [hkc]
            push_cast
            ring
          rw [hsplit, Complex.exp_add, h1, one_mul]
        simp_rw [hcongr]
        have h0 : ∑ j : Fin n,
            Complex.exp (-2 * Real.pi * Complex.I * r * (((j : ℝ) / n : ℝ) : ℂ)) = 0 := by
          convert expSum_equispaced_eq_zero hn 0 hr1 hr2 using 3
          push_cast; ring
        rw [h0, mul_zero]
  simp_rw [hterm]
  have hrhs_eq :
      (n : ℂ) * (periodicTheta ((n : ℝ) ^ 2 * α) (n • (t : UnitAddCircle)) : ℂ) =
      ∑' m : ℤ, (n : ℂ) * ((Real.exp (-Real.pi * α * ((n * m : ℤ) : ℝ) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n * m : ℤ) : ℂ) * t)) := by
    have hsm : ((n • (t : UnitAddCircle)) : UnitAddCircle) =
        (((n : ℝ) * t : ℝ) : UnitAddCircle) := by
      rw [← coe_nsmul, nsmul_eq_mul]
    rw [hsm, periodicTheta_coe, Real.periodicTheta_eq_tsum_cexp hαn, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [Complex.ofReal_exp]
    congr 1
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hrhs_eq]
  symm
  have hinj : Function.Injective (fun m : ℤ ↦ (n : ℤ) * m) := fun m₁ m₂ hm ↦
    mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hn.ne') hm
  refine (tsum_congr fun m ↦ ?_).trans (Function.Injective.tsum_eq hinj fun k hk ↦ ?_)
  · have hdvd : (n : ℤ) ∣ (n : ℤ) * m := ⟨m, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
  · by_contra hnr
    have hndvd : ¬ (n : ℤ) ∣ k := fun ⟨m, hm⟩ ↦ hnr ⟨m, hm.symm⟩
    exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hndvd)

/-- **Equispaced theta sum at `0`**: for `0 < α` and `0 < n`,
`∑ j : Fin n, periodicTheta α ((j : ℝ) / n) = n * Real.jacobiTheta₃ (n² * α)`. -/
theorem sum_periodicTheta_equispaced_zero {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) :
    ∑ j : Fin n, periodicTheta α (((j : ℝ) / n : ℝ) : UnitAddCircle) =
      (n : ℝ) * Real.jacobiTheta₃ ((n : ℝ) ^ 2 * α) := by
  have h := sum_periodicTheta_equispaced_eq hα hn 0
  simp only [zero_sub, periodicTheta_neg, nsmul_zero, periodicTheta_zero] at h
  exact h

/-! ### 2. Cohn–Kumar Universal Optimality and Corollaries -/

private def thetaRho (α : ℝ) (k : ℕ) : ℝ :=
  2 * Real.exp (-(2 * (k : ℝ) + 1) * Real.pi * α) /
    (1 - Real.exp (-(2 * (k : ℝ) + 1) * Real.pi * α)) ^ 2

private lemma thetaRho_pos {α : ℝ} (hα : 0 < α) (k : ℕ) : 0 < thetaRho α k := by
  have hpos : 0 < (2 * (k : ℝ) + 1) * Real.pi * α := by positivity
  have hexp_lt : Real.exp (-(2 * (k : ℝ) + 1) * Real.pi * α) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  dsimp only [thetaRho]
  exact div_pos (by positivity) (sq_pos_of_pos (sub_pos.mpr hexp_lt))

private def thetaBaseFactor (α : ℝ) (k : ℕ) : ℝ :=
  (1 - Real.exp (-2 * ((k : ℝ) + 1) * Real.pi * α)) *
    (1 - Real.exp (-(2 * (k : ℝ) + 1) * Real.pi * α)) ^ 2

private def thetaPartialPoly (α : ℝ) (M : ℕ) : Polynomial ℝ :=
  ∏ k ∈ Finset.range M, (1 + Polynomial.C (thetaRho α k) * (1 + Polynomial.X))

private lemma thetaBaseFactor_mul_partialPoly {α : ℝ} (hα : 0 < α) (u : ℝ) (M : ℕ) :
    (∏ k ∈ Finset.range M, thetaBaseFactor α k) *
        (thetaPartialPoly α M).eval (Real.cos (2 * Real.pi * u)) =
      ∏ k ∈ Finset.range M,
        (1 - Real.exp (-2 * (k + 1 : ℝ) * Real.pi * α)) *
          (1 + 2 * Real.cos (2 * Real.pi * u) * Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) +
            Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α)) := by
  rw [thetaPartialPoly, Polynomial.eval_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hpos : 0 < (2 * (k : ℝ) + 1) * Real.pi * α := by positivity
  have hr_lt : Real.exp (-(2 * (k : ℝ) + 1) * Real.pi * α) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  set r : ℝ := Real.exp (-(2 * (k : ℝ) + 1) * Real.pi * α)
  set c : ℝ := Real.cos (2 * Real.pi * u)
  set q : ℝ := Real.exp (-2 * ((k : ℝ) + 1) * Real.pi * α)
  have hr_ne : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have hexp2 : Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α) = r ^ 2 := by
    dsimp only [r]
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hq_eq : Real.exp (-2 * (k + 1 : ℝ) * Real.pi * α) = q := rfl
  have hr_eq : Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) = r := rfl
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, thetaBaseFactor, thetaRho]
  rw [hexp2, hq_eq, hr_eq]
  change (1 - q) * (1 - r) ^ 2 * (1 + 2 * r / (1 - r) ^ 2 * (1 + c)) =
    (1 - q) * (1 + 2 * c * r + r ^ 2)
  field_simp [hr_ne]
  ring

private lemma tendsto_thetaPartialPoly {α : ℝ} (hα : 0 < α) (w : UnitAddCircle) :
    Filter.Tendsto
      (fun M : ℕ ↦ (thetaPartialPoly α M).eval (cosTwoPi w))
      Filter.atTop
      (nhds (periodicTheta α w / Real.periodicTheta α (1 / 2))) := by
  induction w using QuotientAddGroup.induction_on with | H u =>
  rw [periodicTheta_coe, cosTwoPi_coe]
  have hp_u := (Real.hasProd_periodicTheta hα u).tendsto_prod_nat
  have hp_half := (Real.hasProd_periodicTheta hα (1 / 2)).tendsto_prod_nat
  have hhalf_eq :
      (fun M : ℕ ↦ ∏ k ∈ Finset.range M, thetaBaseFactor α k) =
        fun M : ℕ ↦ ∏ k ∈ Finset.range M,
          (1 - Real.exp (-2 * (k + 1 : ℝ) * Real.pi * α)) *
            (1 + 2 * Real.cos (2 * Real.pi * (1 / 2)) *
              Real.exp (-(2 * k + 1 : ℝ) * Real.pi * α) +
              Real.exp (-2 * (2 * k + 1 : ℝ) * Real.pi * α)) := by
    funext M
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hcos : Real.cos (2 * Real.pi * (1 / 2 : ℝ)) = -1 := by
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    have hexp2 : Real.exp (-2 * (2 * (k : ℝ) + 1) * Real.pi * α) =
        Real.exp (-(2 * (k : ℝ) + 1) * Real.pi * α) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hcos, hexp2, thetaBaseFactor]
    ring
  rw [← hhalf_eq] at hp_half
  have hdiv := hp_u.div hp_half (Real.periodicTheta_pos hα (1 / 2)).ne'
  have hpos_base : ∀ M : ℕ, ∏ k ∈ Finset.range M, thetaBaseFactor α k ≠ 0 := by
    intro M
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    have hpos1 : 0 < 2 * ((k : ℝ) + 1) * Real.pi * α := by positivity
    have hpos2 : 0 < (2 * (k : ℝ) + 1) * Real.pi * α := by positivity
    have h1 : Real.exp (-2 * ((k : ℝ) + 1) * Real.pi * α) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : Real.exp (-(2 * (k : ℝ) + 1) * Real.pi * α) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    exact mul_ne_zero (sub_ne_zero.mpr h1.ne') (pow_ne_zero 2 (sub_ne_zero.mpr h2.ne'))
  refine hdiv.congr fun M ↦ ?_
  rw [Pi.div_apply, ← thetaBaseFactor_mul_partialPoly hα u M, mul_div_cancel_left₀ _ (hpos_base M)]

private lemma nonnegOneAdd_thetaPartialPoly {α : ℝ} (hα : 0 < α) (M : ℕ) :
    Polynomial.Chebyshev.NonnegOneAdd (thetaPartialPoly α M) := by
  refine Polynomial.Chebyshev.nonnegOneAdd_prod (Finset.range M) fun k _ ↦ ?_
  have h1 : Polynomial.Chebyshev.NonnegOneAdd (1 : Polynomial ℝ) := by
    simpa only [map_one] using Polynomial.Chebyshev.nonnegOneAdd_C (a := 1) zero_le_one
  have h2 : Polynomial.Chebyshev.NonnegOneAdd (1 + Polynomial.X) := by
    simpa only [pow_one] using Polynomial.Chebyshev.nonnegOneAdd_one_add_X_pow 1
  exact Polynomial.Chebyshev.nonnegOneAdd_add h1
    (Polynomial.Chebyshev.nonnegOneAdd_mul
      (Polynomial.Chebyshev.nonnegOneAdd_C (thetaRho_pos hα k).le) h2)

private lemma nonnegOneAdd_thetaPartialPoly_sub {α : ℝ} (hα : 0 < α) {N M : ℕ} (hNM : N ≤ M) :
    Polynomial.Chebyshev.NonnegOneAdd (thetaPartialPoly α M - thetaPartialPoly α N) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  clear hNM
  induction d with
  | zero =>
    simp only [add_zero, sub_self]
    simpa using Polynomial.Chebyshev.nonnegOneAdd_C (a := 0) le_rfl
  | succ d ih =>
    have hsplit : thetaPartialPoly α (N + (d + 1)) - thetaPartialPoly α N =
        (thetaPartialPoly α (N + d + 1) - thetaPartialPoly α (N + d)) +
          (thetaPartialPoly α (N + d) - thetaPartialPoly α N) := by
      rw [← add_assoc]; ring
    rw [hsplit]
    refine Polynomial.Chebyshev.nonnegOneAdd_add ?_ ih
    have hstep : thetaPartialPoly α (N + d + 1) - thetaPartialPoly α (N + d) =
        thetaPartialPoly α (N + d) *
          (Polynomial.C (thetaRho α (N + d)) * (1 + Polynomial.X)) := by
      rw [thetaPartialPoly, thetaPartialPoly, Finset.prod_range_succ]
      ring
    rw [hstep]
    have h2 : Polynomial.Chebyshev.NonnegOneAdd (1 + Polynomial.X) := by
      simpa only [pow_one] using Polynomial.Chebyshev.nonnegOneAdd_one_add_X_pow 1
    exact Polynomial.Chebyshev.nonnegOneAdd_mul (nonnegOneAdd_thetaPartialPoly hα (N + d))
      (Polynomial.Chebyshev.nonnegOneAdd_mul
        (Polynomial.Chebyshev.nonnegOneAdd_C (thetaRho_pos hα (N + d)).le) h2)

private def polyEnergyDiff {n : ℕ} (x : Fin n → UnitAddCircle) (Q : Polynomial ℝ) : ℝ :=
  (∑ j : Fin n, ∑ l : Fin n, Q.eval (cosTwoPi (x j - x l))) -
    ∑ j : Fin n, ∑ l : Fin n,
      Q.eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
        (((l : ℝ) / n : ℝ) : UnitAddCircle)))

private lemma polyEnergyDiff_add {n : ℕ} (x : Fin n → UnitAddCircle) (P Q : Polynomial ℝ) :
    polyEnergyDiff x (P + Q) = polyEnergyDiff x P + polyEnergyDiff x Q := by
  simp only [polyEnergyDiff, Polynomial.eval_add, Finset.sum_add_distrib]
  ring

private lemma polyEnergyDiff_C_mul {n : ℕ} (x : Fin n → UnitAddCircle) (c : ℝ)
    (P : Polynomial ℝ) :
    polyEnergyDiff x (Polynomial.C c * P) = c * polyEnergyDiff x P := by
  simp only [polyEnergyDiff, Polynomial.eval_mul, Polynomial.eval_C, ← Finset.mul_sum]
  ring

private lemma polyEnergyDiff_sum {n : ℕ} (x : Fin n → UnitAddCircle) {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyEnergyDiff x (∑ i ∈ s, f i) = ∑ i ∈ s, polyEnergyDiff x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyEnergyDiff]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, polyEnergyDiff_add, ih, Finset.sum_insert ha]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma thetaPartialPoly_energy_diff_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (N : ℕ) (x : Fin n → UnitAddCircle) :
    polyEnergyDiff x (thetaPartialPoly α N) ≤
      ((∑ j : Fin n, ∑ l : Fin n, periodicTheta α (x j - x l)) -
        (∑ j : Fin n, ∑ l : Fin n,
          periodicTheta α ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
            (((l : ℝ) / n : ℝ) : UnitAddCircle)))) / Real.periodicTheta α (1 / 2) := by
  have hmono : ∀ M ≥ N,
      polyEnergyDiff x (thetaPartialPoly α N) ≤ polyEnergyDiff x (thetaPartialPoly α M) := by
    intro M hNM
    have hpoly := AddCircle.sum_eval_cosTwoPi_ge_equispaced_of_nonnegOneAdd hn
      (nonnegOneAdd_thetaPartialPoly_sub hα hNM) x
    simp only [Polynomial.eval_sub, Finset.sum_sub_distrib] at hpoly
    dsimp only [polyEnergyDiff]
    linarith
  have hlim_y (y : Fin n → UnitAddCircle) :
      Filter.Tendsto
        (fun M : ℕ ↦ ∑ j : Fin n, ∑ l : Fin n,
          (thetaPartialPoly α M).eval (cosTwoPi (y j - y l)))
        Filter.atTop
        (nhds ((∑ j : Fin n, ∑ l : Fin n, periodicTheta α (y j - y l)) /
          Real.periodicTheta α (1 / 2))) := by
    have hsum := tendsto_finset_sum_real Finset.univ fun j _ ↦
      tendsto_finset_sum_real Finset.univ fun l _ ↦ tendsto_thetaPartialPoly hα (y j - y l)
    simpa only [Finset.sum_div] using hsum
  have hlim_diff :
      Filter.Tendsto (fun M : ℕ ↦ polyEnergyDiff x (thetaPartialPoly α M)) Filter.atTop
        (nhds (((∑ j : Fin n, ∑ l : Fin n, periodicTheta α (x j - x l)) -
          (∑ j : Fin n, ∑ l : Fin n,
            periodicTheta α ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
              (((l : ℝ) / n : ℝ) : UnitAddCircle)))) /
          Real.periodicTheta α (1 / 2))) := by
    have hsub := (hlim_y x).sub (hlim_y fun j : Fin n ↦ (((j : ℝ) / n : ℝ) : UnitAddCircle))
    simpa only [polyEnergyDiff, sub_div] using hsub
  exact ge_of_tendsto hlim_diff
    (Filter.eventually_atTop.mpr ⟨N, fun M hNM ↦ hmono M hNM⟩)

private lemma prod_one_add_C_mul_X_props (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k) (N : ℕ) :
    (∀ m, 0 ≤ (∏ k ∈ Finset.range N, (1 + Polynomial.C (ρ k) * Polynomial.X)).coeff m) ∧
    (∀ m ≤ N, 0 < (∏ k ∈ Finset.range N, (1 + Polynomial.C (ρ k) * Polynomial.X)).coeff m) ∧
    (∏ k ∈ Finset.range N, (1 + Polynomial.C (ρ k) * Polynomial.X)).natDegree ≤ N := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one, Polynomial.natDegree_one,
      le_refl, and_true]
    refine ⟨fun m ↦ by split_ifs <;> norm_num, fun m hm ↦ ?_⟩
    have hm0 : m = 0 := by omega
    simp [hm0]
  | succ N ih =>
    obtain ⟨hnn, hpos, hdeg⟩ := ih
    let A : Polynomial ℝ := ∏ k ∈ Finset.range N, (1 + Polynomial.C (ρ k) * Polynomial.X)
    have hprod : (∏ k ∈ Finset.range (N + 1), (1 + Polynomial.C (ρ k) * Polynomial.X)) =
        A * (1 + Polynomial.C (ρ N) * Polynomial.X) := Finset.prod_range_succ _ N
    have hcoeff (m : ℕ) :
        (A * (1 + Polynomial.C (ρ N) * Polynomial.X)).coeff m =
          A.coeff m + if m = 0 then 0 else ρ N * A.coeff (m - 1) := by
      rw [mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc, mul_comm A (Polynomial.C (ρ N)),
        mul_assoc, Polynomial.coeff_C_mul]
      cases m with
      | zero => simp
      | succ k => simp [Polynomial.coeff_mul_X]
    rw [hprod]
    refine ⟨fun m ↦ ?_, fun m hm ↦ ?_, ?_⟩
    · rw [hcoeff m]
      split_ifs
      · linarith [hnn m]
      · exact add_nonneg (hnn m) (mul_nonneg (hρ N).le (hnn (m - 1)))
    · rw [hcoeff m]
      cases m with
      | zero => simpa using hpos 0 (Nat.zero_le N)
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact add_pos_of_nonneg_of_pos (hnn (k + 1)) (mul_pos (hρ N) (hpos k (by omega)))
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have hdeg_lin : (1 + Polynomial.C (ρ N) * Polynomial.X).natDegree ≤ 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
        split_ifs <;> first | omega | simp
      exact add_le_add hdeg hdeg_lin

private lemma thetaPartialPoly_comp_sub_one (α : ℝ) (M : ℕ) :
    (thetaPartialPoly α M).comp (Polynomial.X - 1) =
      ∏ k ∈ Finset.range M, (1 + Polynomial.C (thetaRho α k) * Polynomial.X) := by
  induction M with
  | zero => simp [thetaPartialPoly]
  | succ M ih =>
    rw [thetaPartialPoly, Finset.prod_range_succ, Polynomial.mul_comp, ← thetaPartialPoly, ih,
      Finset.prod_range_succ]
    congr 1
    rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
    ring

private lemma eq_sum_one_add_X_pow {W : Polynomial ℝ} {M : ℕ}
    (hdeg : (W.comp (Polynomial.X - 1)).natDegree ≤ M) :
    W = ∑ m ∈ Finset.range (M + 1),
      Polynomial.C ((W.comp (Polynomial.X - 1)).coeff m) * (1 + Polynomial.X) ^ m := by
  let B : Polynomial ℝ := W.comp (Polynomial.X - 1)
  have hBas : B = ∑ m ∈ Finset.range (M + 1), Polynomial.C (B.coeff m) * Polynomial.X ^ m := by
    have h0 := B.as_sum_range' (M + 1) (Nat.lt_succ_of_le hdeg)
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at h0
    exact h0
  have hW : W = B.comp (Polynomial.X + 1) := by
    dsimp only [B]
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      add_sub_cancel_right, Polynomial.comp_X]
  have hcomp (s : Finset ℕ) :
      (∑ m ∈ s, Polynomial.C (B.coeff m) * Polynomial.X ^ m).comp (Polynomial.X + 1) =
        ∑ m ∈ s, Polynomial.C (B.coeff m) * (1 + Polynomial.X) ^ m := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm, Polynomial.add_comp, ih, Finset.sum_insert hm,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, add_comm Polynomial.X 1]
  conv_lhs => rw [hW, hBas, hcomp]

private lemma natDegree_comp_X_sub_one_le (W : Polynomial ℝ) :
    (W.comp (Polynomial.X - 1)).natDegree ≤ W.natDegree := by
  have h1 : (Polynomial.X - 1 : Polynomial ℝ).natDegree ≤ 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
    split_ifs <;> first | omega | simp
  exact (Polynomial.natDegree_comp_le).trans (by nlinarith)

private lemma exists_nonzero_grid_of_cosTwoPi_eq {n : ℕ} (hn : 0 < n) {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r < n) {w : UnitAddCircle} (hw : cosTwoPi w = Real.cos (2 * Real.pi * (r : ℝ) / n)) :
    ∃ k : Fin n, (k : ℕ) ≠ 0 ∧ w = (((k : ℝ) / n : ℝ) : UnitAddCircle) := by
  induction w using QuotientAddGroup.induction_on with | H t =>
  rw [cosTwoPi_coe] at hw
  have hcos : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (r : ℝ) / n) := hw
  obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.mp hcos
  · have ht : t = (r : ℝ) / n - (m : ℝ) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      have hm' : 2 * Real.pi * (r : ℝ) / n = 2 * Real.pi * ((m : ℝ) + t) := by linarith
      have hd : (r : ℝ) / n = (m : ℝ) + t := by
        calc (r : ℝ) / n = (2 * Real.pi * (r : ℝ) / n) / (2 * Real.pi) := by field_simp [h2pi]
          _ = (2 * Real.pi * ((m : ℝ) + t)) / (2 * Real.pi) := by rw [hm']
          _ = (m : ℝ) + t := by field_simp [h2pi]
      linarith
    have hw_eq : (t : UnitAddCircle) = (((r : ℝ) / n : ℝ) : UnitAddCircle) := by
      have hm0 : ((m : ℝ) : UnitAddCircle) = 0 := by
        rw [← zsmul_one m, QuotientAddGroup.mk_zsmul, coe_period, smul_zero]
      rw [ht, coe_sub, hm0, sub_zero]
    refine ⟨⟨r, hr2⟩, by dsimp only; omega, by simpa using hw_eq⟩
  · have ht : t = (m : ℝ) - (r : ℝ) / n := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      have hm' : 2 * Real.pi * (r : ℝ) / n = 2 * Real.pi * ((m : ℝ) - t) := by linarith
      have hd : (r : ℝ) / n = (m : ℝ) - t := by
        calc (r : ℝ) / n = (2 * Real.pi * (r : ℝ) / n) / (2 * Real.pi) := by field_simp [h2pi]
          _ = (2 * Real.pi * ((m : ℝ) - t)) / (2 * Real.pi) := by rw [hm']
          _ = (m : ℝ) - t := by field_simp [h2pi]
      linarith
    have hnr_lt : n - r < n := by omega
    have hnr_ne : n - r ≠ 0 := by omega
    have hcast : ((n - r : ℕ) : ℝ) / n = 1 - (r : ℝ) / n := by
      rw [Nat.cast_sub hr2.le]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn_ne]
    have hm1 : (((m - 1 : ℤ) : ℝ) : UnitAddCircle) = 0 := by
      rw [← zsmul_one (m - 1), QuotientAddGroup.mk_zsmul, coe_period, smul_zero]
    have hw_eq : (t : UnitAddCircle) = ((((n - r : ℕ) : ℝ) / n : ℝ) : UnitAddCircle) := by
      have ht2 : t = ((n - r : ℕ) : ℝ) / n + ((m - 1 : ℤ) : ℝ) := by
        rw [hcast, ht]; push_cast; ring
      rw [ht2, coe_add, hm1, add_zero]
    refine ⟨⟨n - r, hnr_lt⟩, hnr_ne, by simpa using hw_eq⟩

private lemma isEquispaced_of_pair_sub_nonzero_grid {n : ℕ} (hn : 0 < n)
    {x : Fin n → UnitAddCircle}
    (hdiff : ∀ j l : Fin n, j ≠ l →
      ∃ k : Fin n, (k : ℕ) ≠ 0 ∧ x j - x l = (((k : ℝ) / n : ℝ) : UnitAddCircle)) :
    IsEquispaced x := by
  have hmem : ∀ j : Fin n, ∃ k : Fin n, x j - x ⟨0, hn⟩ = (((k : ℝ) / n : ℝ) : UnitAddCircle) := by
    intro j
    by_cases hj : j = ⟨0, hn⟩
    · refine ⟨⟨0, hn⟩, ?_⟩
      simp [hj]
    · obtain ⟨k, _, hk⟩ := hdiff j ⟨0, hn⟩ hj
      exact ⟨k, hk⟩
  choose h hh using hmem
  have hinj : Function.Injective h := by
    intro a b hab
    by_contra hne
    obtain ⟨k, hk_ne, hk⟩ := hdiff a b hne
    have hsub0 : (((k : ℝ) / n : ℝ) : UnitAddCircle) = 0 := by
      calc (((k : ℝ) / n : ℝ) : UnitAddCircle) = x a - x b := hk.symm
        _ = (x a - x ⟨0, hn⟩) - (x b - x ⟨0, hn⟩) := by abel
        _ = (((h a : ℝ) / n : ℝ) : UnitAddCircle) -
              (((h b : ℝ) / n : ℝ) : UnitAddCircle) := by rw [hh a, hh b]
        _ = 0 := by rw [hab, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hsub0
    obtain ⟨m, hm⟩ := hsub0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul : ((k : ℕ) : ℝ) = (m : ℝ) * n := by
      have hm' : ((k : ℕ) : ℝ) / n = m := by simpa using hm.symm
      calc ((k : ℕ) : ℝ) = ((k : ℕ) : ℝ) / n * n := by field_simp [hn_pos.ne']
        _ = m * n := by rw [hm']
    have hint : ((k : ℕ) : ℤ) = m * (n : ℤ) := by exact_mod_cast hmul
    have hk_lt : ((k : ℕ) : ℤ) < n := Int.ofNat_lt.mpr k.isLt
    have hk_pos : (0 : ℤ) < (k : ℕ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
    have hn_int : (0 : ℤ) < n := Int.natCast_pos.mpr hn
    rcases le_or_gt m 0 with hm0 | hm1 <;> nlinarith
  let π : Equiv.Perm (Fin n) := (Equiv.ofBijective h (Finite.injective_iff_bijective.mp hinj)).symm
  refine ⟨π, x ⟨0, hn⟩, fun j ↦ ?_⟩
  have hhj : h (π j) = j :=
    (Equiv.ofBijective h (Finite.injective_iff_bijective.mp hinj)).apply_symm_apply j
  have hsub := hh (π j)
  rw [hhj] at hsub
  calc x (π j) = (x (π j) - x ⟨0, hn⟩) + x ⟨0, hn⟩ := (sub_add_cancel _ _).symm
    _ = (((j : ℝ) / n : ℝ) : UnitAddCircle) + x ⟨0, hn⟩ := by rw [hsub]

/-- **Cohn–Kumar universal optimality of equispaced configurations on `UnitAddCircle`** for the
periodic Jacobi theta / periodized Gaussian interaction kernel
(H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, J. Amer. Math.
Soc. 20 (2007), 99–148, Section 9): for every `0 < α`, `0 < n`, and `n`-point configuration
`x : Fin n → UnitAddCircle`, `periodicThetaEnergy α` is minimized by the equispaced grid with
equality if and only if `x` is equispaced. -/
theorem cohnKumar_periodicThetaEnergy_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddCircle) :
    periodicThetaEnergy α (fun j : Fin n ↦ (((j : ℝ) / n : ℝ) : UnitAddCircle)) ≤
      periodicThetaEnergy α x ∧
    (periodicThetaEnergy α x =
      periodicThetaEnergy α (fun j : Fin n ↦ (((j : ℝ) / n : ℝ) : UnitAddCircle)) ↔
        IsEquispaced x) := by
  by_cases hn1 : n = 1
  · subst hn1
    have h1 (y : Fin 1 → UnitAddCircle) : periodicThetaEnergy α y = periodicTheta α 0 := by
      simp [periodicThetaEnergy_def]
    rw [h1, h1]
    exact ⟨le_rfl, ⟨fun _ ↦ isEquispaced_fin_one x, fun _ ↦ rfl⟩⟩
  · have hhalf_pos : 0 < Real.periodicTheta α (1 / 2) := Real.periodicTheta_pos hα (1 / 2)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpoly_diff := thetaPartialPoly_energy_diff_le hα hn (2 * n) x
    have hpoly_nn : 0 ≤ polyEnergyDiff x (thetaPartialPoly α (2 * n)) := by
      have hge := AddCircle.sum_eval_cosTwoPi_ge_equispaced_of_nonnegOneAdd hn
        (nonnegOneAdd_thetaPartialPoly hα (2 * n)) x
      dsimp only [polyEnergyDiff]
      linarith
    have hraw_nn :
        (∑ j : Fin n, ∑ l : Fin n,
            periodicTheta α ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
              (((l : ℝ) / n : ℝ) : UnitAddCircle))) ≤
          ∑ j : Fin n, ∑ l : Fin n, periodicTheta α (x j - x l) := by
      have hnonneg : 0 ≤ ((∑ j : Fin n, ∑ l : Fin n, periodicTheta α (x j - x l)) -
          (∑ j : Fin n, ∑ l : Fin n,
            periodicTheta α ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
              (((l : ℝ) / n : ℝ) : UnitAddCircle)))) / Real.periodicTheta α (1 / 2) :=
        hpoly_nn.trans hpoly_diff
      have hsub_nn := (div_nonneg_iff.mp hnonneg).resolve_right
        (fun h ↦ absurd h.2 hhalf_pos.not_ge)
      linarith [hsub_nn.1]
    have hle :
        periodicThetaEnergy α (fun j : Fin n ↦ (((j : ℝ) / n : ℝ) : UnitAddCircle)) ≤
          periodicThetaEnergy α x := by
      simp only [periodicThetaEnergy_def]
      exact mul_le_mul_of_nonneg_left hraw_nn (inv_nonneg.mpr hn_pos.le)
    refine ⟨hle, ⟨fun heq ↦ ?_, fun hx ↦ ?_⟩⟩
    · have hraw_eq :
          (∑ j : Fin n, ∑ l : Fin n, periodicTheta α (x j - x l)) -
            (∑ j : Fin n, ∑ l : Fin n,
              periodicTheta α ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
                (((l : ℝ) / n : ℝ) : UnitAddCircle))) = 0 := by
        simp only [periodicThetaEnergy_def] at heq
        have heq' := mul_left_cancel₀ (inv_ne_zero hn_pos.ne') heq
        linarith
      have hpoly_zero : polyEnergyDiff x (thetaPartialPoly α (2 * n)) = 0 := by
        rw [hraw_eq, zero_div] at hpoly_diff
        exact le_antisymm hpoly_diff hpoly_nn
      let A : Polynomial ℝ := (thetaPartialPoly α (2 * n)).comp (Polynomial.X - 1)
      have hA_eq : A = ∏ k ∈ Finset.range (2 * n),
          (1 + Polynomial.C (thetaRho α k) * Polynomial.X) :=
        thetaPartialPoly_comp_sub_one α (2 * n)
      obtain ⟨hA_nn, hA_pos, hA_deg⟩ :=
        prod_one_add_C_mul_X_props (thetaRho α) (thetaRho_pos hα) (2 * n)
      rw [← hA_eq] at hA_nn hA_pos hA_deg
      have hP_exp := eq_sum_one_add_X_pow (W := thetaPartialPoly α (2 * n)) hA_deg
      have hbasis_zero : ∀ m ∈ Finset.range (2 * n + 1),
          polyEnergyDiff x ((1 + Polynomial.X) ^ m) = 0 := by
        have hsum_zero :
            ∑ m ∈ Finset.range (2 * n + 1),
              A.coeff m * polyEnergyDiff x ((1 + Polynomial.X) ^ m) = 0 := by
          calc ∑ m ∈ Finset.range (2 * n + 1),
                A.coeff m * polyEnergyDiff x ((1 + Polynomial.X) ^ m)
              = ∑ m ∈ Finset.range (2 * n + 1),
                  polyEnergyDiff x (Polynomial.C (A.coeff m) * (1 + Polynomial.X) ^ m) := by
                refine Finset.sum_congr rfl fun m _ ↦ (polyEnergyDiff_C_mul x _ _).symm
            _ = polyEnergyDiff x (∑ m ∈ Finset.range (2 * n + 1),
                  Polynomial.C (A.coeff m) * (1 + Polynomial.X) ^ m) :=
                (polyEnergyDiff_sum x _ _).symm
            _ = polyEnergyDiff x (thetaPartialPoly α (2 * n)) := by rw [← hP_exp]
            _ = 0 := hpoly_zero
        have hterm_nn : ∀ m ∈ Finset.range (2 * n + 1),
            0 ≤ A.coeff m * polyEnergyDiff x ((1 + Polynomial.X) ^ m) := by
          intro m _
          have h1 := AddCircle.sum_eval_cosTwoPi_ge_equispaced_of_nonnegOneAdd hn
            (Polynomial.Chebyshev.nonnegOneAdd_one_add_X_pow m) x
          have hd : 0 ≤ polyEnergyDiff x ((1 + Polynomial.X) ^ m) := by
            dsimp only [polyEnergyDiff]; linarith
          exact mul_nonneg (hA_nn m) hd
        have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
        intro m hm
        have hm_le : m ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact (mul_eq_zero.mp (hall m hm)).resolve_left (hA_pos m hm_le).ne'
      let W : Polynomial ℝ := ∏ r ∈ Finset.Ico 1 n,
        (Polynomial.X - Polynomial.C (Real.cos (2 * Real.pi * (r : ℝ) / n))) ^ 2
      have hW_deg : W.natDegree ≤ 2 * n := by
        dsimp only [W]
        refine (Polynomial.natDegree_prod_le (Finset.Ico 1 n) _).trans ?_
        have hterm_deg : ∀ r ∈ Finset.Ico 1 n,
            ((Polynomial.X - Polynomial.C (Real.cos (2 * Real.pi * (r : ℝ) / n))) ^ 2).natDegree ≤
              2 := by
          intro r _
          refine (Polynomial.natDegree_pow_le).trans ?_
          rw [Polynomial.natDegree_X_sub_C]
        exact (Finset.sum_le_card_nsmul _ _ 2 hterm_deg).trans (by
          rw [smul_eq_mul, Nat.card_Ico]; omega)
      have hW_diff_zero : polyEnergyDiff x W = 0 := by
        have hW_exp := eq_sum_one_add_X_pow ((natDegree_comp_X_sub_one_le W).trans hW_deg)
        calc polyEnergyDiff x W
            = polyEnergyDiff x (∑ m ∈ Finset.range (2 * n + 1),
                Polynomial.C ((W.comp (Polynomial.X - 1)).coeff m) * (1 + Polynomial.X) ^ m) := by
              conv_lhs => rw [hW_exp]
          _ = ∑ m ∈ Finset.range (2 * n + 1),
                (W.comp (Polynomial.X - 1)).coeff m *
                  polyEnergyDiff x ((1 + Polynomial.X) ^ m) := by
              rw [polyEnergyDiff_sum]
              refine Finset.sum_congr rfl fun m _ ↦ polyEnergyDiff_C_mul x _ _
          _ = 0 := Finset.sum_eq_zero fun m hm ↦ by rw [hbasis_zero m hm, mul_zero]
      have hW_grid (j l : Fin n) (hjl : j ≠ l) :
          W.eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
            (((l : ℝ) / n : ℝ) : UnitAddCircle))) = 0 := by
        rw [grid_sub_grid_eq_mod hn j l, cosTwoPi_coe, Polynomial.eval_prod]
        let d : ℕ := (n + (j : ℕ) - (l : ℕ)) % n
        have hd_lt : d < n := Nat.mod_lt _ hn
        have hd_pos : 0 < d := by
          have hne : (j : ℕ) ≠ (l : ℕ) := fun h ↦ hjl (Fin.ext h)
          dsimp only [d]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show n + (j : ℕ) - (l : ℕ) = ((j : ℕ) - (l : ℕ)) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        refine Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hd_pos, hd_lt⟩) ?_
        simp [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          d, mul_div_assoc]
      have hsplit (y : Fin n → UnitAddCircle) :
          (∑ j : Fin n, ∑ l : Fin n, W.eval (cosTwoPi (y j - y l))) =
            (n : ℝ) * W.eval 1 +
              ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j, W.eval (cosTwoPi (y j - y l)) := by
        have hrow (j : Fin n) :
            (∑ l : Fin n, W.eval (cosTwoPi (y j - y l))) =
              W.eval 1 + ∑ l ∈ Finset.univ.erase j, W.eval (cosTwoPi (y j - y l)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, cosTwoPi_zero]
        simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hgrid_off :
          ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
            W.eval (cosTwoPi ((((j : ℝ) / n : ℝ) : UnitAddCircle) -
              (((l : ℝ) / n : ℝ) : UnitAddCircle))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
        exact hW_grid j l (Finset.ne_of_mem_erase hl).symm
      have hx_off_zero :
          ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j, W.eval (cosTwoPi (x j - x l)) = 0 := by
        dsimp only [polyEnergyDiff] at hW_diff_zero
        rw [hsplit x, hsplit _, hgrid_off, add_zero] at hW_diff_zero
        linarith
      have hW_nn : ∀ t : ℝ, 0 ≤ W.eval t := fun t ↦ by
        rw [Polynomial.eval_prod]
        exact Finset.prod_nonneg fun _ _ ↦ by
          simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          exact sq_nonneg _
      have hall_j := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Finset.sum_nonneg fun l _ ↦ hW_nn _).mp hx_off_zero
      refine isEquispaced_of_pair_sub_nonzero_grid hn fun j l hjl ↦ ?_
      have hall_l := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hW_nn _).mp
        (hall_j j (Finset.mem_univ j)) l (Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩)
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hall_l
      obtain ⟨r, hr, hr0⟩ := hall_l
      rw [Finset.mem_Ico] at hr
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sq_eq_zero_iff, sub_eq_zero] at hr0
      exact exists_nonzero_grid_of_cosTwoPi_eq hn hr.1 hr.2 hr0
    · rw [periodicThetaEnergy_eq_of_isEquispaced α hn hx,
        periodicThetaEnergy_eq_of_isEquispaced α hn (isEquispaced_grid n)]

/-- Strict Cohn–Kumar energy gap: any non-equispaced configuration `x : Fin n → UnitAddCircle`
(`0 < n`, `0 < α`) has strictly greater periodic theta energy than the equispaced grid. -/
theorem cohnKumar_periodicThetaEnergy_lt_of_not_isEquispaced {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 0 < n) {x : Fin n → UnitAddCircle} (hx : ¬ IsEquispaced x) :
    periodicThetaEnergy α (fun j : Fin n ↦ (((j : ℝ) / n : ℝ) : UnitAddCircle)) <
      periodicThetaEnergy α x := by
  obtain ⟨hle, heq⟩ := cohnKumar_periodicThetaEnergy_le hα hn x
  exact lt_of_le_of_ne hle fun h ↦ hx (heq.mp h.symm)

/-- Unnormalized double-sum form of Cohn–Kumar universal optimality on `UnitAddCircle`. -/
theorem cohnKumar_sum_periodicTheta_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddCircle) :
    (n : ℝ) * ∑ j : Fin n, periodicTheta α (((j : ℝ) / n : ℝ) : UnitAddCircle) ≤
      ∑ j : Fin n, ∑ k : Fin n, periodicTheta α (x j - x k) := by
  have hle := (cohnKumar_periodicThetaEnergy_le hα hn x).1
  rw [periodicThetaEnergy_eq_of_isEquispaced α hn (isEquispaced_grid n),
    periodicThetaEnergy_def] at hle
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
  rwa [mul_inv_cancel_left₀ hn_pos.ne'] at hmul

/-- Jacobi theta lower bound on `periodicThetaEnergy α x` (`0 < α`, `0 < n`). -/
theorem cohnKumar_jacobiTheta₃_le_periodicThetaEnergy {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddCircle) :
    (n : ℝ) * Real.jacobiTheta₃ ((n : ℝ) ^ 2 * α) ≤ periodicThetaEnergy α x := by
  have hle := (cohnKumar_periodicThetaEnergy_le hα hn x).1
  rwa [periodicThetaEnergy_eq_of_isEquispaced α hn (isEquispaced_grid n),
    sum_periodicTheta_equispaced_zero hα hn] at hle

/-! ### 3. Unconditional Base Cases and Sharpness Witnesses -/

/-- Exact `n = 1` base case under standard Lean axioms: `periodicThetaEnergy α x =
periodicTheta α 0` for every `x : Fin 1 → UnitAddCircle`. -/
theorem periodicThetaEnergy_fin_one_eq (α : ℝ) (x : Fin 1 → UnitAddCircle) :
    periodicThetaEnergy α x = periodicTheta α 0 := by
  simp [periodicThetaEnergy_def]

/-- Exact `n = 2` universal optimality proved unconditionally under standard Lean axioms from
`AddCircle.periodicTheta_half_le` and `AddCircle.periodicTheta_half_lt`. -/
theorem periodicThetaEnergy_fin_two_le {α : ℝ} (hα : 0 < α) (x : Fin 2 → UnitAddCircle) :
    periodicThetaEnergy α (fun j : Fin 2 ↦ (((j : ℝ) / 2 : ℝ) : UnitAddCircle)) ≤
      periodicThetaEnergy α x ∧
    (periodicThetaEnergy α x =
      periodicThetaEnergy α (fun j : Fin 2 ↦ (((j : ℝ) / 2 : ℝ) : UnitAddCircle)) ↔
        IsEquispaced x) := by
  have hgrid :
      periodicThetaEnergy α (fun j : Fin 2 ↦ (((j : ℝ) / 2 : ℝ) : UnitAddCircle)) =
        periodicTheta α 0 + periodicTheta α ((1 / 2 : ℝ) : UnitAddCircle) := by
    have heq := periodicThetaEnergy_eq_of_isEquispaced α (by omega) (isEquispaced_grid 2)
    simp only [Nat.cast_ofNat, Fin.sum_univ_two, Fin.val_zero, Nat.cast_zero, zero_div,
      coe_zero, Fin.val_one, Nat.cast_one] at heq
    exact heq
  have hx :
      periodicThetaEnergy α x =
        periodicTheta α 0 + periodicTheta α (x 0 - x 1) := by
    rw [periodicThetaEnergy_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hsym : periodicTheta α (x 1 - x 0) = periodicTheta α (x 0 - x 1) := by
      rw [← periodicTheta_neg, neg_sub]
    simp only [sub_self, hsym]
    ring
  rw [hgrid, hx, isEquispaced_fin_two_iff]
  refine ⟨add_le_add le_rfl (periodicTheta_half_le hα _), ?_⟩
  constructor
  · intro heq
    have hval : periodicTheta α (x 0 - x 1) = periodicTheta α ((1 / 2 : ℝ) : UnitAddCircle) :=
      add_left_cancel heq
    by_contra hne
    exact (periodicTheta_half_lt hα hne).ne hval.symm
  · intro heq
    rw [heq]

/-- Strict energy gap witness at `n = 2` and `0 < α` under standard Lean axioms: the collapsed
configuration `fun _ : Fin 2 ↦ 0` has strictly greater energy than the equispaced grid. -/
theorem periodicThetaEnergy_fin_two_zero_gt {α : ℝ} (hα : 0 < α) :
    periodicThetaEnergy α (fun j : Fin 2 ↦ (((j : ℝ) / 2 : ℝ) : UnitAddCircle)) <
      periodicThetaEnergy α (fun _ : Fin 2 ↦ (0 : UnitAddCircle)) := by
  obtain ⟨hle, heq⟩ := periodicThetaEnergy_fin_two_le hα (fun _ : Fin 2 ↦ (0 : UnitAddCircle))
  refine lt_of_le_of_ne hle fun h ↦ ?_
  have heq' := heq.mp h.symm
  rw [isEquispaced_fin_two_iff, sub_self] at heq'
  have h12 : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := heq'.symm
  rw [AddCircle.coe_eq_zero_iff] at h12
  obtain ⟨m, hm⟩ := h12
  have hm' : (m : ℝ) = 1 / 2 := by simpa using hm
  have hm2 : (2 : ℤ) * m = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
  omega

/-- Sharpness of `hα : 0 < α` under standard Lean axioms: at `α = 0`, totalized series evaluation
yields `periodicTheta 0 = 0` at `0` and `1 / 2`, so the equality equivalence fails. -/
theorem not_cohnKumar_iff_at_zero_alpha :
    ¬ ∀ x : Fin 2 → UnitAddCircle,
      (periodicThetaEnergy 0 x =
        periodicThetaEnergy 0 (fun j : Fin 2 ↦ (((j : ℝ) / 2 : ℝ) : UnitAddCircle)) ↔
          IsEquispaced x) := by
  intro h
  have hzero := (h (fun _ : Fin 2 ↦ (0 : UnitAddCircle))).mp
  have ht0 : Real.periodicTheta 0 0 = 0 := by
    rw [Real.periodicTheta_def]
    have hns : ¬ Summable fun k : ℤ ↦ Real.exp (-Real.pi * 0 * (k : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (k : ℝ) * 0) := by
      intro hs
      have hlim := hs.tendsto_cofinite_zero
      simp only [mul_zero, zero_mul, Real.exp_zero, Real.cos_zero, mul_one] at hlim
      have h1 : (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp hlim
      norm_num at h1
    exact tsum_eq_zero_of_not_summable hns
  have hth : Real.periodicTheta 0 (1 / 2) = 0 := by
    rw [Real.periodicTheta_def]
    have hns : ¬ Summable fun k : ℤ ↦ Real.exp (-Real.pi * 0 * (k : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (k : ℝ) * (1 / 2)) := by
      intro hs
      have hlim := hs.norm.tendsto_cofinite_zero
      have hnorm (k : ℤ) :
          ‖Real.exp (-Real.pi * 0 * (k : ℝ) ^ 2) *
            Real.cos (2 * Real.pi * (k : ℝ) * (1 / 2))‖ = 1 := by
        rw [mul_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs,
          show 2 * Real.pi * (k : ℝ) * (1 / 2) = (k : ℝ) * Real.pi by ring,
          Real.cos_int_mul_pi]
        simp
      simp_rw [hnorm] at hlim
      have h1 : (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp hlim
      norm_num at h1
    exact tsum_eq_zero_of_not_summable hns
  have he_eq :
      periodicThetaEnergy 0 (fun _ : Fin 2 ↦ (0 : UnitAddCircle)) =
      periodicThetaEnergy 0 (fun j : Fin 2 ↦ (((j : ℝ) / 2 : ℝ) : UnitAddCircle)) := by
    simp only [periodicThetaEnergy_def, Fin.sum_univ_two, sub_self, Fin.val_zero,
      Nat.cast_zero, zero_div, coe_zero, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, zero_sub,
      periodicTheta_neg, sub_zero]
    rw [← coe_zero, periodicTheta_coe, ht0, periodicTheta_coe, hth]
  have hne := hzero he_eq
  rw [isEquispaced_fin_two_iff, sub_self] at hne
  have h12 : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := hne.symm
  rw [AddCircle.coe_eq_zero_iff] at h12
  obtain ⟨m, hm⟩ := h12
  have hm' : (m : ℝ) = 1 / 2 := by simpa using hm
  have hm2 : (2 : ℤ) * m = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
  omega

end AddCircle

end
