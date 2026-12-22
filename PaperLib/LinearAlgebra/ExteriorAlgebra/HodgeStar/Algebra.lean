module

public import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Discriminant
public import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Full-Algebra Hodge Star Automorphism and Rank-2 Lorentzian/Euclidean Witnesses

This module assembles the degree-wise exterior-power Hodge star maps into the full-algebra linear
automorphism `ExteriorAlgebra.hodgeStar` on `ExteriorAlgebra R M`, proves its discriminant-scaled
and unit-discriminant isometry laws with respect to `B.exteriorAlgebra`, and constructs explicit
Lorentzian (`Δ = -1`, `⋆² = +id`) and Euclidean (`Δ = 1`, `⋆² = -id`) witnesses on `Fin 2 → R`.

## Main declarations

- `ExteriorAlgebra.hodgeStar`, `ExteriorAlgebra.hodgeStar_def`,
  `ExteriorAlgebra.hodgeStar_coe_of_le`, `ExteriorAlgebra.hodgeStar_coe_of_lt`,
  `ExteriorAlgebra.hodgeStar_coe`,
  `ExteriorAlgebra.discr_mul_exteriorAlgebra_hodgeStar`,
  `ExteriorAlgebra.exteriorAlgebra_hodgeStar_of_discr_eq_one`
- `LinearMap.BilinForm.lorentzBilinFinTwo`, `LinearMap.BilinForm.euclidBilinFinTwo`,
  `exteriorPower.stdVolFinTwo`, `exteriorPower.discr_lorentzBilinFinTwo`,
  `exteriorPower.hodgeStar_hodgeStar_lorentzBilinFinTwo_one`,
  `exteriorPower.discr_euclidBilinFinTwo`,
  `exteriorPower.hodgeStar_hodgeStar_euclidBilinFinTwo_one`,
  `exteriorPower.lorentz_ne_euclid_double_hodgeStar_int`
-/

@[expose] public section

namespace ExteriorAlgebra

section FullHodgeStar

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Free R M]

private theorem sum_coe_proj_finrank (ω : ExteriorAlgebra R M) :
    ∑ k : Fin (Module.finrank R M + 1),
      (toExteriorPower R M k ω : ExteriorAlgebra R M) = ω := by
  let L : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
    ∑ k : Fin (Module.finrank R M + 1), (⋀[R]^(k : ℕ) M).subtype ∘ₗ toExteriorPower R M k
  rw [show ∀ z, ∑ k : Fin (Module.finrank R M + 1),
      (toExteriorPower R M k z : ExteriorAlgebra R M) = L z from fun z ↦ by simp [L]]
  induction ω using DirectSum.Decomposition.inductionOn (fun p : ℕ ↦ ⋀[R]^p M) with
  | zero => simp
  | add _ _ iha ihb => rw [map_add, iha, ihb]
  | @homogeneous p x =>
    by_cases hp : p ≤ Module.finrank R M
    · simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]
      rw [Finset.sum_eq_single ⟨p, Nat.lt_succ_of_le hp⟩]
      · simp
      · exact fun k _ hk ↦ by
          rw [toExteriorPower_coe_of_ne R M (fun h ↦ hk (Fin.ext h.symm)) x, ZeroMemClass.coe_zero]
      · exact fun hk₀ ↦ (hk₀ (Finset.mem_univ _)).elim
    · rw [exteriorPower.eq_zero_of_finrank_lt p (by omega) x, ZeroMemClass.coe_zero, map_zero]

private theorem coe_hodgeStar_congr (B : LinearMap.BilinForm R M) (hB : Function.Bijective B)
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) {k l₁ l₂ : ℕ}
    (h₁ : k + l₁ = Module.finrank R M) (h₂ : k + l₂ = Module.finrank R M) (x : ⋀[R]^k M) :
    (exteriorPower.hodgeStar B hB vol h₁ x : ExteriorAlgebra R M) =
      (exteriorPower.hodgeStar B hB vol h₂ x : ExteriorAlgebra R M) := by
  have hl : l₁ = l₂ := by omega
  subst hl; rfl

/-- **Full-algebra Hodge star automorphism** `⋆_{B, vol} : ExteriorAlgebra R M ≃ₗ[R]
ExteriorAlgebra R M`, assembling `exteriorPower.hodgeStar B hB vol` across complementary degrees
`k + l = Module.finrank R M`. -/
noncomputable def hodgeStar (B : LinearMap.BilinForm R M) (hB : Function.Bijective B)
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) :
    ExteriorAlgebra R M ≃ₗ[R] ExteriorAlgebra R M :=
  have hrev_add : ∀ k : Fin (Module.finrank R M + 1),
      (k : ℕ) + (k.rev : ℕ) = Module.finrank R M := fun k ↦ by
    have := k.isLt; simp only [Fin.val_rev]; omega
  LinearEquiv.ofLinearMap
    (∑ k : Fin (Module.finrank R M + 1), (⋀[R]^(k.rev : ℕ) M).subtype ∘ₗ
      (exteriorPower.hodgeStar B hB vol (hrev_add k)).toLinearMap ∘ₗ
      toExteriorPower R M k)
    (∑ k : Fin (Module.finrank R M + 1), (⋀[R]^(k : ℕ) M).subtype ∘ₗ
      (exteriorPower.hodgeStar B hB vol (hrev_add k)).symm.toLinearMap ∘ₗ
      toExteriorPower R M k.rev)
    (LinearMap.ext fun η ↦ by
      conv_rhs => rw [LinearMap.id_apply, ← sum_coe_proj_finrank η]
      rw [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
        (Equiv.sum_comp Fin.revPerm (fun l ↦ (toExteriorPower R M l η : ExteriorAlgebra R M)))
      rw [Finset.sum_eq_single k]
      · rw [toExteriorPower_coe, LinearEquiv.apply_symm_apply]; rfl
      · exact fun j _ hjk ↦ by
          rw [toExteriorPower_coe_of_ne R M (Fin.val_ne_of_ne hjk.symm), map_zero,
            ZeroMemClass.coe_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim)
    (LinearMap.ext fun ω ↦ by
      conv_rhs => rw [LinearMap.id_apply, ← sum_coe_proj_finrank ω]
      rw [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · rw [toExteriorPower_coe, LinearEquiv.symm_apply_apply]
      · exact fun j _ hjk ↦ by
          rw [toExteriorPower_coe_of_ne R M
              (Fin.val_ne_of_ne fun h ↦ hjk (Fin.rev_injective h.symm)),
            map_zero, ZeroMemClass.coe_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim)

/-- Degree-by-degree expansion of the full-algebra Hodge star `ExteriorAlgebra.hodgeStar`. -/
theorem hodgeStar_def (B : LinearMap.BilinForm R M) (hB : Function.Bijective B)
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) (ω : ExteriorAlgebra R M) :
    hodgeStar B hB vol ω =
      ∑ k : Fin (Module.finrank R M + 1),
        (exteriorPower.hodgeStar B hB vol (l := (k.rev : ℕ))
          (by have := k.isLt; simp only [Fin.val_rev]; omega)
          (toExteriorPower R M k ω) : ExteriorAlgebra R M) := by
  simp [hodgeStar]

/-- On homogeneous elements of degree `k ≤ Module.finrank R M`, `ExteriorAlgebra.hodgeStar` agrees
with `exteriorPower.hodgeStar B hB vol (Nat.add_sub_of_le hk)`. -/
@[simp, grind =]
theorem hodgeStar_coe_of_le (B : LinearMap.BilinForm R M) (hB : Function.Bijective B)
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) {k : ℕ} (hk : k ≤ Module.finrank R M)
    (x : ⋀[R]^k M) :
    hodgeStar B hB vol (x : ExteriorAlgebra R M) =
      (exteriorPower.hodgeStar B hB vol (Nat.add_sub_of_le hk) x : ExteriorAlgebra R M) := by
  rw [hodgeStar_def, Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
  · change (exteriorPower.hodgeStar B hB vol _ (toExteriorPower R M k x) :
      ExteriorAlgebra R M) = _
    rw [toExteriorPower_coe]
    exact coe_hodgeStar_congr B hB vol _ (Nat.add_sub_of_le hk) x
  · exact fun _ _ hj ↦ by
      rw [toExteriorPower_coe_of_ne R M (fun h ↦ hj (Fin.ext h.symm)) x, map_zero,
        ZeroMemClass.coe_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- On homogeneous elements of degree `k > Module.finrank R M`, `ExteriorAlgebra.hodgeStar`
vanishes. -/
@[simp, grind =]
theorem hodgeStar_coe_of_lt (B : LinearMap.BilinForm R M) (hB : Function.Bijective B)
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) {k : ℕ} (hk : Module.finrank R M < k)
    (x : ⋀[R]^k M) : hodgeStar B hB vol (x : ExteriorAlgebra R M) = 0 := by
  rw [exteriorPower.eq_zero_of_finrank_lt k hk x, ZeroMemClass.coe_zero, map_zero]

/-- On `(x : ⋀[R]^k M)` with `hkl : k + l = Module.finrank R M`, `ExteriorAlgebra.hodgeStar` agrees
with `exteriorPower.hodgeStar B hB vol hkl x`. -/
theorem hodgeStar_coe (B : LinearMap.BilinForm R M) (hB : Function.Bijective B)
    (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R) {k l : ℕ} (hkl : k + l = Module.finrank R M)
    (x : ⋀[R]^k M) :
    hodgeStar B hB vol (x : ExteriorAlgebra R M) =
      (exteriorPower.hodgeStar B hB vol hkl x : ExteriorAlgebra R M) := by
  have hk : k ≤ Module.finrank R M := by omega
  rw [hodgeStar_coe_of_le B hB vol hk x]
  exact coe_hodgeStar_congr B hB vol (Nat.add_sub_of_le hk) hkl x

/-- **Full-algebra discriminant scaled isometry**:
`B.discr vol * B.exteriorAlgebra (hodgeStar B hB vol ω) (hodgeStar B hB vol η) =
B.exteriorAlgebra ω η`. -/
theorem discr_mul_exteriorAlgebra_hodgeStar {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (ω η : ExteriorAlgebra R M) :
    B.discr vol * B.exteriorAlgebra (hodgeStar B hB vol ω) (hodgeStar B hB vol η) =
      B.exteriorAlgebra ω η := by
  induction ω using DirectSum.Decomposition.inductionOn (fun p : ℕ ↦ ⋀[R]^p M) with
  | zero => simp
  | add _ _ iha ihb => simp only [map_add, LinearMap.add_apply, mul_add, iha, ihb]
  | @homogeneous p x =>
    induction η using DirectSum.Decomposition.inductionOn (fun q : ℕ ↦ ⋀[R]^q M) with
    | zero => simp
    | add _ _ ihc ihd => simp only [map_add, mul_add, ihc, ihd]
    | @homogeneous q y =>
      by_cases hp : p ≤ Module.finrank R M
      · by_cases hq : q ≤ Module.finrank R M
        · rw [hodgeStar_coe_of_le B hB vol hp, hodgeStar_coe_of_le B hB vol hq]
          by_cases hpq : p = q
          · subst hpq; rw [B.exteriorAlgebra_coe_same, B.exteriorAlgebra_coe_same]
            exact exteriorPower.discr_mul_exteriorPower_hodgeStar_hodgeStar B hB vol
              (Nat.add_sub_of_le hp) x y
          · rw [B.exteriorAlgebra_coe_ne (by omega), B.exteriorAlgebra_coe_ne hpq, mul_zero]
        · simp [exteriorPower.eq_zero_of_finrank_lt q (by omega) y]
      · simp [exteriorPower.eq_zero_of_finrank_lt p (by omega) x]

/-- **Unit-discriminant full-algebra Hodge star isometry** (`B.discr vol = 1`). -/
theorem exteriorAlgebra_hodgeStar_of_discr_eq_one {B : LinearMap.BilinForm R M}
    (hB : Function.Bijective B) (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hΔ : B.discr vol = 1) (ω η : ExteriorAlgebra R M) :
    B.exteriorAlgebra (hodgeStar B hB vol ω) (hodgeStar B hB vol η) = B.exteriorAlgebra ω η := by
  simpa [hΔ] using discr_mul_exteriorAlgebra_hodgeStar hB vol ω η

end FullHodgeStar

end ExteriorAlgebra

namespace LinearMap.BilinForm

section FinTwoForms

variable (R : Type*) [CommRing R]

/-- **Rank-`2` Lorentzian bilinear form** `x 0 * y 0 - x 1 * y 1` on `Fin 2 → R`. -/
def lorentzBilinFinTwo : LinearMap.BilinForm R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x y ↦ x 0 * y 0 - x 1 * y 1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Pointwise evaluation of the rank-`2` Lorentzian bilinear form `lorentzBilinFinTwo R`. -/
@[simp, grind =]
theorem lorentzBilinFinTwo_apply (x y : Fin 2 → R) :
    lorentzBilinFinTwo R x y = x 0 * y 0 - x 1 * y 1 := rfl

/-- `lorentzBilinFinTwo R` is symmetric over every commutative ring `R`. -/
theorem isSymm_lorentzBilinFinTwo : (lorentzBilinFinTwo R).IsSymm := ⟨fun x y ↦ by simp [mul_comm]⟩

/-- `lorentzBilinFinTwo R` is bijective onto `Module.Dual R (Fin 2 → R)` over every commutative
ring `R`. -/
theorem bijective_lorentzBilinFinTwo : Function.Bijective (lorentzBilinFinTwo R) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun φ i ↦
    if i = 0 then φ (Pi.single 0 1) else -φ (Pi.single 1 1), fun x ↦ by ext i; fin_cases i <;> simp,
    fun φ ↦ LinearMap.ext fun y ↦ ?_⟩
  conv_rhs => rw [show y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [lorentzBilinFinTwo_apply, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (h10 h).elim,
    map_add, map_smul, smul_eq_mul]; ring

/-- **Rank-`2` Euclidean bilinear form** `x 0 * y 0 + x 1 * y 1` on `Fin 2 → R`. -/
def euclidBilinFinTwo : LinearMap.BilinForm R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x y ↦ x 0 * y 0 + x 1 * y 1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Pointwise evaluation of the rank-`2` Euclidean bilinear form `euclidBilinFinTwo R`. -/
@[simp, grind =]
theorem euclidBilinFinTwo_apply (x y : Fin 2 → R) :
    euclidBilinFinTwo R x y = x 0 * y 0 + x 1 * y 1 := rfl

/-- `euclidBilinFinTwo R` is symmetric over every commutative ring `R`. -/
theorem isSymm_euclidBilinFinTwo : (euclidBilinFinTwo R).IsSymm := ⟨fun x y ↦ by simp [mul_comm]⟩

/-- `euclidBilinFinTwo R` is bijective onto `Module.Dual R (Fin 2 → R)` over every commutative
ring `R`. -/
theorem bijective_euclidBilinFinTwo : Function.Bijective (euclidBilinFinTwo R) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun φ i ↦ φ (Pi.single i 1),
    fun x ↦ by ext i; fin_cases i <;> simp, fun φ ↦ LinearMap.ext fun y ↦ ?_⟩
  conv_rhs => rw [show y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp]
  simp only [euclidBilinFinTwo_apply, map_add, map_smul, smul_eq_mul]; ring

end FinTwoForms

end LinearMap.BilinForm

namespace exteriorPower

section FinTwoWitnesses

open LinearMap.BilinForm

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Standard volume isomorphism on `Fin 2 → R` sending `e₀ ∧ e₁` to `1`. -/
noncomputable def stdVolFinTwo :
    ⋀[R]^(Module.finrank R (Fin 2 → R)) (Fin 2 → R) ≃ₗ[R] R :=
  (LinearEquiv.ofEq (⋀[R]^(Module.finrank R (Fin 2 → R)) (Fin 2 → R))
    (⋀[R]^2 (Fin 2 → R)) (by simp)).trans (Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv

/-- Definitional unfolding of `exteriorPower.stdVolFinTwo`. -/
theorem stdVolFinTwo_def :
    stdVolFinTwo R = (LinearEquiv.ofEq (⋀[R]^(Module.finrank R (Fin 2 → R)) (Fin 2 → R))
      (⋀[R]^2 (Fin 2 → R)) (by simp)).trans (Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv := rfl

private theorem coe_stdVolFinTwo_symm_one :
    ((stdVolFinTwo R).symm 1 : ExteriorAlgebra R (Fin 2 → R)) =
      ExteriorAlgebra.ιMulti R 2 (Pi.basisFun R (Fin 2)) := by
  rw [stdVolFinTwo_def, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Module.Basis.exteriorPowerTopEquiv_symm_apply, one_smul]; rfl

/-- **Lorentzian volume discriminant on `Fin 2 → R`**: `Δ(B_Lor, stdVol) = -1`. -/
@[simp, grind =]
theorem discr_lorentzBilinFinTwo :
    (lorentzBilinFinTwo R).discr (stdVolFinTwo R) = -1 := by
  rw [discr_def, ← exteriorAlgebra_coe_same, coe_stdVolFinTwo_symm_one,
    exteriorAlgebra_ιMulti_ιMulti, Matrix.det_fin_two]; simp

variable {R} in
/-- When `(2 : R) ≠ 0`, `(lorentzBilinFinTwo R).discr (stdVolFinTwo R) ≠ 1`. -/
theorem discr_lorentzBilinFinTwo_ne_one (h2 : (2 : R) ≠ 0) :
    (lorentzBilinFinTwo R).discr (stdVolFinTwo R) ≠ 1 := by
  rw [discr_lorentzBilinFinTwo]; exact fun h ↦ h2 (by linear_combination -h)

/-- Concrete `ℤ` witness that `LinearMap.BilinForm.discr` need not equal `1`. -/
theorem discr_lorentzBilinFinTwo_int_ne_one :
    (lorentzBilinFinTwo ℤ).discr (stdVolFinTwo ℤ) ≠ 1 :=
  discr_lorentzBilinFinTwo_ne_one (by decide)

/-- **Lorentzian middle-degree Hodge involution on `⋀[R]^1 (Fin 2 → R)`**: `⋆_{1, 1}^2 = +id`. -/
@[grind =]
theorem hodgeStar_hodgeStar_lorentzBilinFinTwo_one
    (h11 : 1 + 1 = Module.finrank R (Fin 2 → R)) (x : ⋀[R]^1 (Fin 2 → R)) :
    hodgeStar (lorentzBilinFinTwo R) (bijective_lorentzBilinFinTwo R) (stdVolFinTwo R) h11
      (hodgeStar (lorentzBilinFinTwo R) (bijective_lorentzBilinFinTwo R) (stdVolFinTwo R) h11 x) =
      x := by
  have h := volumeDiscriminant_smul_hodgeStar_hodgeStar (bijective_lorentzBilinFinTwo R)
    (isSymm_lorentzBilinFinTwo R) (stdVolFinTwo R) h11 h11 x
  rw [volumeDiscriminant_def, ← discr_def, discr_lorentzBilinFinTwo, mul_one, pow_one,
    neg_one_smul R, neg_one_smul R] at h
  exact neg_inj.mp h

/-- **Euclidean volume discriminant on `Fin 2 → R`**: `Δ(B_Euc, stdVol) = 1`. -/
@[simp, grind =]
theorem discr_euclidBilinFinTwo :
    (euclidBilinFinTwo R).discr (stdVolFinTwo R) = 1 := by
  rw [discr_def, ← exteriorAlgebra_coe_same, coe_stdVolFinTwo_symm_one,
    exteriorAlgebra_ιMulti_ιMulti, Matrix.det_fin_two]; simp

/-- **Euclidean middle-degree Hodge complex-structure law on `⋀[R]^1 (Fin 2 → R)`**:
`⋆_{1, 1}^2 = -id`. -/
@[grind =]
theorem hodgeStar_hodgeStar_euclidBilinFinTwo_one
    (h11 : 1 + 1 = Module.finrank R (Fin 2 → R)) (x : ⋀[R]^1 (Fin 2 → R)) :
    hodgeStar (euclidBilinFinTwo R) (bijective_euclidBilinFinTwo R) (stdVolFinTwo R) h11
      (hodgeStar (euclidBilinFinTwo R) (bijective_euclidBilinFinTwo R) (stdVolFinTwo R) h11 x) =
      -x := by
  have h := hodgeStar_hodgeStar_of_volumeDiscriminant_eq_one
    (bijective_euclidBilinFinTwo R) (isSymm_euclidBilinFinTwo R) (stdVolFinTwo R)
    (by rw [volumeDiscriminant_def, ← discr_def]; exact discr_euclidBilinFinTwo R) h11 h11 x
  rwa [mul_one, pow_one, neg_one_smul R] at h

/-- Concrete `ℤ` contrast witness on `⋀[ℤ]^1 (Fin 2 → ℤ)` distinguishing Lorentzian (`⋆^2 x = x`)
from Euclidean (`⋆^2 x = -x`) double Hodge stars on `x = e₀ ≠ -x`. -/
theorem lorentz_ne_euclid_double_hodgeStar_int :
    ∃ (h11 : 1 + 1 = Module.finrank ℤ (Fin 2 → ℤ)) (x : ⋀[ℤ]^1 (Fin 2 → ℤ)),
      hodgeStar (lorentzBilinFinTwo ℤ) (bijective_lorentzBilinFinTwo ℤ) (stdVolFinTwo ℤ) h11
        (hodgeStar (lorentzBilinFinTwo ℤ) (bijective_lorentzBilinFinTwo ℤ) (stdVolFinTwo ℤ) h11
          x) = x ∧
      hodgeStar (euclidBilinFinTwo ℤ) (bijective_euclidBilinFinTwo ℤ) (stdVolFinTwo ℤ) h11
        (hodgeStar (euclidBilinFinTwo ℤ) (bijective_euclidBilinFinTwo ℤ) (stdVolFinTwo ℤ) h11
          x) = -x ∧
      x ≠ -x := by
  refine ⟨by simp, ιMulti ℤ 1 ![Pi.single 0 1],
    hodgeStar_hodgeStar_lorentzBilinFinTwo_one ℤ _ _,
    hodgeStar_hodgeStar_euclidBilinFinTwo_one ℤ _ _, fun h ↦ ?_⟩
  have h1 := congrArg (oneEquiv ℤ (Fin 2 → ℤ)) h
  rw [map_neg, oneEquiv_ιMulti] at h1
  have h0 := congrFun h1 0; simp at h0

end FinTwoWitnesses

end exteriorPower
