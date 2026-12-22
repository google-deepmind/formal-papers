module

public import Mathlib.Algebra.Group.Defs

import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Signed `±4` Pell Solutions, Parity Congruence, and Brahmagupta Group Law

This module formalizes integer solutions `(u, v) ∈ ℤ²` to the signed `±4` Pell equations
`u ^ 2 - D * v ^ 2 = 4`, `-4`, and `±4`, the parity congruence `4 ∣ u ^ 2 - D * v ^ 2 ↔
2 ∣ u - D * v` for `D ≡ 0, 1 (mod 4)`, and the `CommGroup` structures on `Pell.PellFourGroup D`
and `Pell.PosPellFourGroup D` under Brahmagupta multiplication
`((u₁ * u₂ + D * v₁ * v₂) / 2, (u₁ * v₂ + u₂ * v₁) / 2)`.

## Main declarations

* `Pell.IsPosSignedPellFourSol`, `Pell.IsNegSignedPellFourSol`, `Pell.IsSignedPellFourSol`:
  predicates for integer solutions to `u ^ 2 - D * v ^ 2 = 4`, `-4`, and `±4`, with decidability
  instances and positive/negative witnesses.
* `Pell.emod_four_sq_sub_mul_sq_eq_zero_iff`, `Pell.two_dvd_sub_mul_iff_four_dvd_sq_sub_mul_sq`,
  `Pell.IsSignedPellFourSol.two_dvd_sub_mul`, `Pell.IsSignedPellFourSol.two_mul_ediv_two_add`,
  `Pell.IsSignedPellFourSol.brahmagupta_dvd`: parity congruences and exact division identities.
* `Pell.PellFourGroup`, `Pell.PosPellFourGroup`, `Pell.instCommGroupPellFourGroup`,
  `Pell.instCommGroupPosPellFourGroup`, `Pell.posPellFourToGroup`, `Pell.negPellFourToGroup`:
  bundled Brahmagupta groups of `±4` and `+4` Pell solutions with coordinate `simp` APIs.
-/

@[expose] public section

namespace Pell

/-- `(u, v) ∈ ℤ²` is a `+4` Pell solution for `D ∈ ℤ` if `u ^ 2 - D * v ^ 2 = 4`. -/
def IsPosSignedPellFourSol (D u v : ℤ) : Prop := u ^ 2 - D * v ^ 2 = 4

/-- Decidability of `Pell.IsPosSignedPellFourSol`. -/
instance instDecidableIsPosSignedPellFourSol (D u v : ℤ) :
    Decidable (IsPosSignedPellFourSol D u v) :=
  inferInstanceAs (Decidable (u ^ 2 - D * v ^ 2 = 4))

/-- Definitional characterization of `IsPosSignedPellFourSol` as `u ^ 2 - D * v ^ 2 = 4`. -/
@[simp, grind =]
lemma isPosSignedPellFourSol_iff {D u v : ℤ} :
    IsPosSignedPellFourSol D u v ↔ u ^ 2 - D * v ^ 2 = 4 := Iff.rfl

/-- `(u, v) ∈ ℤ²` is a `-4` Pell solution for `D ∈ ℤ` if `u ^ 2 - D * v ^ 2 = -4`. -/
def IsNegSignedPellFourSol (D u v : ℤ) : Prop := u ^ 2 - D * v ^ 2 = -4

/-- Decidability of `Pell.IsNegSignedPellFourSol`. -/
instance instDecidableIsNegSignedPellFourSol (D u v : ℤ) :
    Decidable (IsNegSignedPellFourSol D u v) :=
  inferInstanceAs (Decidable (u ^ 2 - D * v ^ 2 = -4))

/-- Definitional characterization of `IsNegSignedPellFourSol` as `u ^ 2 - D * v ^ 2 = -4`. -/
@[simp, grind =]
lemma isNegSignedPellFourSol_iff {D u v : ℤ} :
    IsNegSignedPellFourSol D u v ↔ u ^ 2 - D * v ^ 2 = -4 := Iff.rfl

/-- `(u, v) ∈ ℤ²` is a signed `±4` Pell solution for `D ∈ ℤ` if `u ^ 2 - D * v ^ 2 = ±4`. -/
def IsSignedPellFourSol (D u v : ℤ) : Prop :=
  IsPosSignedPellFourSol D u v ∨ IsNegSignedPellFourSol D u v

/-- Definitional unfolding of `IsSignedPellFourSol` into the `+4` and `-4` cases. -/
lemma isSignedPellFourSol_def (D u v : ℤ) :
    IsSignedPellFourSol D u v ↔ IsPosSignedPellFourSol D u v ∨ IsNegSignedPellFourSol D u v :=
  Iff.rfl

/-- Decidability of `Pell.IsSignedPellFourSol`. -/
instance instDecidableIsSignedPellFourSol (D u v : ℤ) :
    Decidable (IsSignedPellFourSol D u v) :=
  inferInstanceAs (Decidable (IsPosSignedPellFourSol D u v ∨ IsNegSignedPellFourSol D u v))

/-- Characterization of `IsSignedPellFourSol` as `u ^ 2 - D * v ^ 2 = 4 ∨ u ^ 2 - D * v ^ 2 = -4`.
-/
@[simp, grind =]
lemma isSignedPellFourSol_iff {D u v : ℤ} :
    IsSignedPellFourSol D u v ↔ u ^ 2 - D * v ^ 2 = 4 ∨ u ^ 2 - D * v ^ 2 = -4 := Iff.rfl

/-- Every `+4` Pell solution is a signed `±4` Pell solution. -/
lemma IsPosSignedPellFourSol.isSignedPellFourSol {D u v : ℤ} (h : IsPosSignedPellFourSol D u v) :
    IsSignedPellFourSol D u v := Or.inl h

/-- Every `-4` Pell solution is a signed `±4` Pell solution. -/
lemma IsNegSignedPellFourSol.isSignedPellFourSol {D u v : ℤ} (h : IsNegSignedPellFourSol D u v) :
    IsSignedPellFourSol D u v := Or.inr h

/-- Positive witness for `IsPosSignedPellFourSol`: `(3, 1)` solves `u ^ 2 - 5 * v ^ 2 = 4`. -/
lemma exists_isPosSignedPellFourSol : ∃ D u v : ℤ, u ≠ v ∧ v ≠ 0 ∧ IsPosSignedPellFourSol D u v :=
  ⟨5, 3, 1, by decide, by decide, by decide⟩

/-- Negative witness for `IsPosSignedPellFourSol`. -/
lemma exists_not_isPosSignedPellFourSol : ∃ D u v : ℤ, ¬ IsPosSignedPellFourSol D u v :=
  ⟨5, 1, 1, by decide⟩

/-- Positive witness for `IsNegSignedPellFourSol`: `(1, 1)` solves `u ^ 2 - 5 * v ^ 2 = -4`. -/
lemma exists_isNegSignedPellFourSol : ∃ D u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ IsNegSignedPellFourSol D u v :=
  ⟨5, 1, 1, by decide, by decide, by decide⟩

/-- Negative witness for `IsNegSignedPellFourSol`. -/
lemma exists_not_isNegSignedPellFourSol : ∃ D u v : ℤ, ¬ IsNegSignedPellFourSol D u v :=
  ⟨5, 3, 1, by decide⟩

/-- Positive witness for `IsSignedPellFourSol`: `(1, 1)` solves `u ^ 2 - 5 * v ^ 2 = -4`. -/
lemma exists_isSignedPellFourSol : ∃ D u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ IsSignedPellFourSol D u v :=
  ⟨5, 1, 1, by decide, by decide, by decide⟩

/-- Negative witness for `IsSignedPellFourSol`. -/
lemma exists_not_isSignedPellFourSol : ∃ D u v : ℤ, ¬ IsSignedPellFourSol D u v :=
  ⟨5, 0, 1, by decide⟩

/-- For `D ≡ 0, 1 (mod 4)`, `(u ^ 2 - D * v ^ 2) % 4 = 0 ↔ (u - D * v) % 2 = 0`. -/
theorem emod_four_sq_sub_mul_sq_eq_zero_iff {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) (u v : ℤ) :
    (u ^ 2 - D * v ^ 2) % 4 = 0 ↔ (u - D * v) % 2 = 0 := by
  have hD2 : (D - D ^ 2) % 4 = 0 := by
    rw [Int.sub_emod, pow_two, Int.mul_emod]; rcases hD with h | h <;> simp [h]
  refine ⟨fun h4 ↦ ?_, fun h2 ↦ ?_⟩
  · have h2 : (2 : ℤ) ∣ u ^ 2 - D * v ^ 2 := by omega
    have hdiff : u - D * v = (u ^ 2 - D * v ^ 2) - u * (u - 1) + D * (v * (v - 1)) := by ring
    exact Int.emod_eq_zero_of_dvd (hdiff ▸ dvd_add (dvd_sub h2 (Int.even_mul_pred_self u).two_dvd)
      (dvd_mul_of_dvd_right (Int.even_mul_pred_self v).two_dvd D))
  · obtain ⟨k, hk⟩ : 2 ∣ u - D * v := Int.dvd_of_emod_eq_zero h2
    obtain ⟨c, hc⟩ : 4 ∣ D - D ^ 2 := Int.dvd_of_emod_eq_zero hD2
    have hid : u ^ 2 - D * v ^ 2 = 4 * (k ^ 2 + k * D * v - c * v ^ 2) := by
      rw [show u = 2 * k + D * v by linarith]; linear_combination -v ^ 2 * hc
    rw [hid]; omega

/-- Divisibility form of `emod_four_sq_sub_mul_sq_eq_zero_iff`: `2 ∣ u - D * v ↔ 4 ∣ u² - D v²`. -/
theorem two_dvd_sub_mul_iff_four_dvd_sq_sub_mul_sq {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    (u v : ℤ) : (2 : ℤ) ∣ u - D * v ↔ (4 : ℤ) ∣ u ^ 2 - D * v ^ 2 := by
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  exact (emod_four_sq_sub_mul_sq_eq_zero_iff hD u v).symm

/-- Every signed `±4` Pell solution `(u, v)` satisfies `2 ∣ u - D * v`. -/
lemma IsSignedPellFourSol.two_dvd_sub_mul {D u v : ℤ} (h : IsSignedPellFourSol D u v) :
    (2 : ℤ) ∣ u - D * v := by
  have h2 : (2 : ℤ) ∣ u ^ 2 - D * v ^ 2 := by
    rcases isSignedPellFourSol_iff.mp h with h | h <;> omega
  have hdiff : u - D * v = (u ^ 2 - D * v ^ 2) - u * (u - 1) + D * (v * (v - 1)) := by ring
  exact hdiff ▸ dvd_add (dvd_sub h2 (Int.even_mul_pred_self u).two_dvd)
    (dvd_mul_of_dvd_right (Int.even_mul_pred_self v).two_dvd D)

/-- Every signed `±4` Pell solution `(u, v)` satisfies `2 * ((u - D * v) / 2) + D * v = u`. -/
lemma IsSignedPellFourSol.two_mul_ediv_two_add {D u v : ℤ} (h : IsSignedPellFourSol D u v) :
    2 * ((u - D * v) / 2) + D * v = u := by
  linarith [Int.mul_ediv_cancel' h.two_dvd_sub_mul]

/-- The numerators of Brahmagupta composition of two signed `±4` Pell solutions are both even. -/
lemma IsSignedPellFourSol.brahmagupta_dvd {D u₁ v₁ u₂ v₂ : ℤ}
    (h₁ : IsSignedPellFourSol D u₁ v₁) (h₂ : IsSignedPellFourSol D u₂ v₂) :
    (2 : ℤ) ∣ u₁ * u₂ + D * v₁ * v₂ ∧ (2 : ℤ) ∣ u₁ * v₂ + u₂ * v₁ := by
  obtain ⟨k₁, hk₁⟩ := h₁.two_dvd_sub_mul
  obtain ⟨k₂, hk₂⟩ := h₂.two_dvd_sub_mul
  obtain ⟨c, hc⟩ := (Int.even_mul_pred_self D).two_dvd
  have e₁ : u₁ = 2 * k₁ + D * v₁ := by linarith
  have e₂ : u₂ = 2 * k₂ + D * v₂ := by linarith
  exact ⟨⟨2 * k₁ * k₂ + D * v₂ * k₁ + D * v₁ * k₂ + (c + D) * v₁ * v₂,
    by rw [e₁, e₂]; linear_combination v₁ * v₂ * hc⟩,
    ⟨k₁ * v₂ + k₂ * v₁ + D * v₁ * v₂, by rw [e₁, e₂]; ring⟩⟩

private lemma IsSignedPellFourSol.brahmagupta_norm {D u₁ v₁ u₂ v₂ : ℤ}
    (h₁ : IsSignedPellFourSol D u₁ v₁) (h₂ : IsSignedPellFourSol D u₂ v₂) :
    ((u₁ * u₂ + D * v₁ * v₂) / 2) ^ 2 - D * ((u₁ * v₂ + u₂ * v₁) / 2) ^ 2 =
      ((u₁ ^ 2 - D * v₁ ^ 2) * (u₂ ^ 2 - D * v₂ ^ 2)) / 4 := by
  obtain ⟨hU, hV⟩ := h₁.brahmagupta_dvd h₂
  have eU := Int.mul_ediv_cancel' hU
  have eV := Int.mul_ediv_cancel' hV
  have h4 : 4 * (((u₁ * u₂ + D * v₁ * v₂) / 2) ^ 2 - D * ((u₁ * v₂ + u₂ * v₁) / 2) ^ 2) =
      (u₁ ^ 2 - D * v₁ ^ 2) * (u₂ ^ 2 - D * v₂ ^ 2) := by
    calc 4 * (((u₁ * u₂ + D * v₁ * v₂) / 2) ^ 2 - D * ((u₁ * v₂ + u₂ * v₁) / 2) ^ 2)
        = (2 * ((u₁ * u₂ + D * v₁ * v₂) / 2)) ^ 2 -
            D * (2 * ((u₁ * v₂ + u₂ * v₁) / 2)) ^ 2 := by ring
      _ = (u₁ ^ 2 - D * v₁ ^ 2) * (u₂ ^ 2 - D * v₂ ^ 2) := by rw [eU, eV]; ring
  omega

/-- Bundled group carrier of integer solutions `(u, v) ∈ ℤ²` to `u ^ 2 - D * v ^ 2 = ±4`. -/
def PellFourGroup (D : ℤ) : Type := {p : ℤ × ℤ // IsSignedPellFourSol D p.1 p.2}

/-- Bundled subgroup carrier of integer solutions `(u, v) ∈ ℤ²` to `u ^ 2 - D * v ^ 2 = 4`. -/
def PosPellFourGroup (D : ℤ) : Type := {p : ℤ × ℤ // IsPosSignedPellFourSol D p.1 p.2}

/-- Extensionality for `Pell.PellFourGroup D` via integer coordinates. -/
@[ext]
lemma PellFourGroup.ext {D : ℤ} {p q : PellFourGroup D} (h₁ : p.val.1 = q.val.1)
    (h₂ : p.val.2 = q.val.2) : p = q := Subtype.ext (Prod.ext h₁ h₂)

/-- Extensionality for `Pell.PosPellFourGroup D` via integer coordinates. -/
@[ext]
lemma PosPellFourGroup.ext {D : ℤ} {p q : PosPellFourGroup D} (h₁ : p.val.1 = q.val.1)
    (h₂ : p.val.2 = q.val.2) : p = q := Subtype.ext (Prod.ext h₁ h₂)

/-- Brahmagupta multiplication on `Pell.PellFourGroup D`. -/
def PellFourGroup.mul (D : ℤ) (p q : PellFourGroup D) : PellFourGroup D :=
  ⟨((p.val.1 * q.val.1 + D * p.val.2 * q.val.2) / 2, (p.val.1 * q.val.2 +
    q.val.1 * p.val.2) / 2), by
    rw [isSignedPellFourSol_iff]
    have hn := p.property.brahmagupta_norm q.property
    rcases isSignedPellFourSol_iff.mp p.property with hp | hp <;>
      rcases isSignedPellFourSol_iff.mp q.property with hq | hq <;> rw [hn, hp, hq] <;> decide⟩

/-- Commutative group structure on `Pell.PellFourGroup D` via Brahmagupta composition. -/
instance instCommGroupPellFourGroup (D : ℤ) : CommGroup (PellFourGroup D) where
  one := ⟨(2, 0), Or.inl (by norm_num [IsPosSignedPellFourSol])⟩
  mul := PellFourGroup.mul D
  inv p := ⟨(((p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4) * p.val.1,
    -((p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4) * p.val.2), by
    rw [isSignedPellFourSol_iff]
    rcases isSignedPellFourSol_iff.mp p.property with hp | hp
    · left; rw [hp]; norm_num; exact hp
    · right; rw [hp]; norm_num; linarith⟩
  mul_assoc a b c := by
    have eUab := Int.mul_ediv_cancel' (a.property.brahmagupta_dvd b.property).1
    have eVab := Int.mul_ediv_cancel' (a.property.brahmagupta_dvd b.property).2
    have eUbc := Int.mul_ediv_cancel' (b.property.brahmagupta_dvd c.property).1
    have eVbc := Int.mul_ediv_cancel' (b.property.brahmagupta_dvd c.property).2
    have eU1 :=
      Int.mul_ediv_cancel' ((PellFourGroup.mul D a b).property.brahmagupta_dvd c.property).1
    have eV1 :=
      Int.mul_ediv_cancel' ((PellFourGroup.mul D a b).property.brahmagupta_dvd c.property).2
    have eU2 :=
      Int.mul_ediv_cancel' (a.property.brahmagupta_dvd (PellFourGroup.mul D b c).property).1
    have eV2 :=
      Int.mul_ediv_cancel' (a.property.brahmagupta_dvd (PellFourGroup.mul D b c).property).2
    dsimp only [PellFourGroup.mul] at eU1 eV1 eU2 eV2
    ext
    · change ((a.val.1 * b.val.1 + D * a.val.2 * b.val.2) / 2 * c.val.1 +
          D * ((a.val.1 * b.val.2 + b.val.1 * a.val.2) / 2) * c.val.2) / 2 =
        (a.val.1 * ((b.val.1 * c.val.1 + D * b.val.2 * c.val.2) / 2) +
          D * a.val.2 * ((b.val.1 * c.val.2 + c.val.1 * b.val.2) / 2)) / 2
      have h4 : 4 * (((a.val.1 * b.val.1 + D * a.val.2 * b.val.2) / 2 * c.val.1 +
          D * ((a.val.1 * b.val.2 + b.val.1 * a.val.2) / 2) * c.val.2) / 2) =
        4 * ((a.val.1 * ((b.val.1 * c.val.1 + D * b.val.2 * c.val.2) / 2) +
          D * a.val.2 * ((b.val.1 * c.val.2 + c.val.1 * b.val.2) / 2)) / 2) := by
        linear_combination 2 * eU1 + c.val.1 * eUab + D * c.val.2 * eVab - 2 * eU2 -
          a.val.1 * eUbc - D * a.val.2 * eVbc
      omega
    · change ((a.val.1 * b.val.1 + D * a.val.2 * b.val.2) / 2 * c.val.2 +
          c.val.1 * ((a.val.1 * b.val.2 + b.val.1 * a.val.2) / 2)) / 2 =
        (a.val.1 * ((b.val.1 * c.val.2 + c.val.1 * b.val.2) / 2) +
          (b.val.1 * c.val.1 + D * b.val.2 * c.val.2) / 2 * a.val.2) / 2
      have h4 : 4 * (((a.val.1 * b.val.1 + D * a.val.2 * b.val.2) / 2 * c.val.2 +
          c.val.1 * ((a.val.1 * b.val.2 + b.val.1 * a.val.2) / 2)) / 2) =
        4 * ((a.val.1 * ((b.val.1 * c.val.2 + c.val.1 * b.val.2) / 2) +
          (b.val.1 * c.val.1 + D * b.val.2 * c.val.2) / 2 * a.val.2) / 2) := by
        linear_combination 2 * eV1 + c.val.2 * eUab + c.val.1 * eVab - 2 * eV2 -
          a.val.1 * eVbc - a.val.2 * eUbc
      omega
  one_mul a := by
    ext <;> [change (2 * a.val.1 + D * 0 * a.val.2) / 2 = a.val.1;
      change (2 * a.val.2 + a.val.1 * 0) / 2 = a.val.2] <;> omega
  mul_one a := by
    ext <;> [change (a.val.1 * 2 + D * a.val.2 * 0) / 2 = a.val.1;
      change (a.val.1 * 0 + 2 * a.val.2) / 2 = a.val.2] <;> omega
  inv_mul_cancel a := by
    ext
    · change (((a.val.1 ^ 2 - D * a.val.2 ^ 2) / 4 * a.val.1) * a.val.1 +
          D * (-((a.val.1 ^ 2 - D * a.val.2 ^ 2) / 4) * a.val.2) * a.val.2) / 2 = 2
      rcases isSignedPellFourSol_iff.mp a.property with ha | ha
      · rw [show (a.val.1 ^ 2 - D * a.val.2 ^ 2) / 4 = 1 by rw [ha]; rfl,
          show 1 * a.val.1 * a.val.1 + D * (-1 * a.val.2) * a.val.2 =
            a.val.1 ^ 2 - D * a.val.2 ^ 2 by ring,
          ha]; rfl
      · rw [show (a.val.1 ^ 2 - D * a.val.2 ^ 2) / 4 = -1 by rw [ha]; rfl,
          show -1 * a.val.1 * a.val.1 + D * (- -1 * a.val.2) * a.val.2 =
            -(a.val.1 ^ 2 - D * a.val.2 ^ 2) by ring, ha]; rfl
    · change (((a.val.1 ^ 2 - D * a.val.2 ^ 2) / 4 * a.val.1) * a.val.2 +
          a.val.1 * (-((a.val.1 ^ 2 - D * a.val.2 ^ 2) / 4) * a.val.2)) / 2 = 0
      rw [show ((a.val.1 ^ 2 - D * a.val.2 ^ 2) / 4 * a.val.1) * a.val.2 +
        a.val.1 * (-((a.val.1 ^ 2 - D * a.val.2 ^ 2) / 4) * a.val.2) = 0 by ring]; rfl
  mul_comm a b := by
    ext
    · change (a.val.1 * b.val.1 + D * a.val.2 * b.val.2) / 2 =
      (b.val.1 * a.val.1 + D * b.val.2 * a.val.2) / 2
      congr 1; ring
    · change (a.val.1 * b.val.2 + b.val.1 * a.val.2) / 2 =
      (b.val.1 * a.val.2 + a.val.1 * b.val.2) / 2
      congr 1; ring

/-- The identity element of `Pell.PellFourGroup D` has underlying pair `(2, 0)`. -/
lemma PellFourGroup.one_def (D : ℤ) : (1 : PellFourGroup D).val = (2, 0) := rfl

/-- Underlying pair formula for Brahmagupta multiplication in `Pell.PellFourGroup D`. -/
lemma PellFourGroup.mul_def (D : ℤ) (p q : PellFourGroup D) :
    (p * q).val = ((p.val.1 * q.val.1 + D * p.val.2 * q.val.2) / 2, (p.val.1 * q.val.2 +
      q.val.1 * p.val.2) / 2) :=
  rfl

/-- Underlying pair formula for inversion in `Pell.PellFourGroup D`. -/
lemma PellFourGroup.inv_def (D : ℤ) (p : PellFourGroup D) :
    (p⁻¹).val = (((p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4) * p.val.1,
      -((p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4) * p.val.2) := rfl

/-- The first coordinate of `1 : Pell.PellFourGroup D` is `2`. -/
@[simp] lemma PellFourGroup.fst_one (D : ℤ) : (1 : PellFourGroup D).val.1 = 2 := rfl

/-- The second coordinate of `1 : Pell.PellFourGroup D` is `0`. -/
@[simp] lemma PellFourGroup.snd_one (D : ℤ) : (1 : PellFourGroup D).val.2 = 0 := rfl

/-- The first coordinate of a product in `Pell.PellFourGroup D`. -/
@[simp, grind =] lemma PellFourGroup.fst_mul (D : ℤ) (p q : PellFourGroup D) :
    (p * q).val.1 = (p.val.1 * q.val.1 + D * p.val.2 * q.val.2) / 2 := rfl

/-- The second coordinate of a product in `Pell.PellFourGroup D`. -/
@[simp, grind =] lemma PellFourGroup.snd_mul (D : ℤ) (p q : PellFourGroup D) :
    (p * q).val.2 = (p.val.1 * q.val.2 + q.val.1 * p.val.2) / 2 := rfl

/-- The first coordinate of an inverse in `Pell.PellFourGroup D`. -/
@[simp, grind =] lemma PellFourGroup.fst_inv (D : ℤ) (p : PellFourGroup D) :
    (p⁻¹).val.1 = ((p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4) * p.val.1 := rfl

/-- The second coordinate of an inverse in `Pell.PellFourGroup D`. -/
@[simp, grind =] lemma PellFourGroup.snd_inv (D : ℤ) (p : PellFourGroup D) :
    (p⁻¹).val.2 = -((p.val.1 ^ 2 - D * p.val.2 ^ 2) / 4) * p.val.2 := rfl

/-- Canonical embedding of `+4` Pell solutions into `Pell.PellFourGroup D`. -/
def posPellFourToGroup (D : ℤ) (p : PosPellFourGroup D) : PellFourGroup D :=
  ⟨p.val, p.property.isSignedPellFourSol⟩

/-- `posPellFourToGroup D` preserves the first coordinate. -/
@[simp, grind =] lemma fst_posPellFourToGroup (D : ℤ) (p : PosPellFourGroup D) :
    (posPellFourToGroup D p).val.1 = p.val.1 := rfl

/-- `posPellFourToGroup D` preserves the second coordinate. -/
@[simp, grind =] lemma snd_posPellFourToGroup (D : ℤ) (p : PosPellFourGroup D) :
    (posPellFourToGroup D p).val.2 = p.val.2 := rfl

/-- The canonical embedding `posPellFourToGroup D` is injective. -/
lemma posPellFourToGroup_injective (D : ℤ) : Function.Injective (posPellFourToGroup D) :=
  fun _ _ h ↦ PosPellFourGroup.ext (congrArg (·.val.1) h) (congrArg (·.val.2) h)

/-- Canonical embedding of `-4` Pell solutions into `Pell.PellFourGroup D`. -/
def negPellFourToGroup (D : ℤ)
    (p : {p : ℤ × ℤ // IsNegSignedPellFourSol D p.1 p.2}) : PellFourGroup D :=
  ⟨p.val, p.property.isSignedPellFourSol⟩

/-- `negPellFourToGroup D` preserves the first coordinate. -/
@[simp, grind =] lemma fst_negPellFourToGroup (D : ℤ)
    (p : {p : ℤ × ℤ // IsNegSignedPellFourSol D p.1 p.2}) :
    (negPellFourToGroup D p).val.1 = p.val.1 := rfl

/-- `negPellFourToGroup D` preserves the second coordinate. -/
@[simp, grind =] lemma snd_negPellFourToGroup (D : ℤ)
    (p : {p : ℤ × ℤ // IsNegSignedPellFourSol D p.1 p.2}) :
    (negPellFourToGroup D p).val.2 = p.val.2 := rfl

/-- Commutative group structure on `Pell.PosPellFourGroup D` restricted from `PellFourGroup D`. -/
instance instCommGroupPosPellFourGroup (D : ℤ) : CommGroup (PosPellFourGroup D) where
  one := ⟨(2, 0), by norm_num [IsPosSignedPellFourSol]⟩
  mul p q := ⟨((p.val.1 * q.val.1 + D * p.val.2 * q.val.2) / 2, (p.val.1 * q.val.2 +
    q.val.1 * p.val.2) / 2), by
    rw [isPosSignedPellFourSol_iff, p.property.isSignedPellFourSol.brahmagupta_norm
      q.property.isSignedPellFourSol, isPosSignedPellFourSol_iff.mp p.property,
      isPosSignedPellFourSol_iff.mp q.property]; decide⟩
  inv p := ⟨(p.val.1, -p.val.2), by
    rw [isPosSignedPellFourSol_iff, neg_sq]; exact isPosSignedPellFourSol_iff.mp p.property⟩
  mul_assoc a b c := posPellFourToGroup_injective D
    (mul_assoc (posPellFourToGroup D a) (posPellFourToGroup D b) (posPellFourToGroup D c))
  one_mul a := posPellFourToGroup_injective D (one_mul (posPellFourToGroup D a))
  mul_one a := posPellFourToGroup_injective D (mul_one (posPellFourToGroup D a))
  inv_mul_cancel a := by
    ext
    · change (a.val.1 * a.val.1 + D * (-a.val.2) * a.val.2) / 2 = 2
      rw [show a.val.1 * a.val.1 + D * (-a.val.2) * a.val.2 = a.val.1 ^ 2 - D * a.val.2 ^ 2 by ring,
        isPosSignedPellFourSol_iff.mp a.property]; rfl
    · change (a.val.1 * a.val.2 + a.val.1 * (-a.val.2)) / 2 = 0
      rw [show a.val.1 * a.val.2 + a.val.1 * (-a.val.2) = 0 by ring]; rfl
  mul_comm a b := posPellFourToGroup_injective D
    (mul_comm (posPellFourToGroup D a) (posPellFourToGroup D b))

/-- The identity element of `Pell.PosPellFourGroup D` has underlying pair `(2, 0)`. -/
lemma PosPellFourGroup.one_def (D : ℤ) : (1 : PosPellFourGroup D).val = (2, 0) := rfl

/-- Underlying pair formula for Brahmagupta multiplication in `Pell.PosPellFourGroup D`. -/
lemma PosPellFourGroup.mul_def (D : ℤ) (p q : PosPellFourGroup D) :
    (p * q).val = ((p.val.1 * q.val.1 + D * p.val.2 * q.val.2) / 2, (p.val.1 * q.val.2 +
      q.val.1 * p.val.2) / 2) :=
  rfl

/-- Underlying pair formula for inversion in `Pell.PosPellFourGroup D`. -/
lemma PosPellFourGroup.inv_def (D : ℤ) (p : PosPellFourGroup D) :
    (p⁻¹).val = (p.val.1, -p.val.2) := rfl

/-- The first coordinate of `1 : Pell.PosPellFourGroup D` is `2`. -/
@[simp] lemma PosPellFourGroup.fst_one (D : ℤ) : (1 : PosPellFourGroup D).val.1 = 2 := rfl

/-- The second coordinate of `1 : Pell.PosPellFourGroup D` is `0`. -/
@[simp] lemma PosPellFourGroup.snd_one (D : ℤ) : (1 : PosPellFourGroup D).val.2 = 0 := rfl

/-- The first coordinate of a product in `Pell.PosPellFourGroup D`. -/
@[simp, grind =] lemma PosPellFourGroup.fst_mul (D : ℤ) (p q : PosPellFourGroup D) :
    (p * q).val.1 = (p.val.1 * q.val.1 + D * p.val.2 * q.val.2) / 2 := rfl

/-- The second coordinate of a product in `Pell.PosPellFourGroup D`. -/
@[simp, grind =] lemma PosPellFourGroup.snd_mul (D : ℤ) (p q : PosPellFourGroup D) :
    (p * q).val.2 = (p.val.1 * q.val.2 + q.val.1 * p.val.2) / 2 := rfl

/-- The first coordinate of an inverse in `Pell.PosPellFourGroup D`. -/
@[simp, grind =] lemma PosPellFourGroup.fst_inv (D : ℤ) (p : PosPellFourGroup D) :
    (p⁻¹).val.1 = p.val.1 := rfl

/-- The second coordinate of an inverse in `Pell.PosPellFourGroup D`. -/
@[simp, grind =] lemma PosPellFourGroup.snd_inv (D : ℤ) (p : PosPellFourGroup D) :
    (p⁻¹).val.2 = -p.val.2 := rfl

end Pell
