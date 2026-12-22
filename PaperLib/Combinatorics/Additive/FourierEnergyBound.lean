module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Subset Fourier Analysis and Fractional-Density Additive Energy Bounds

This module develops normalized subset density, normalized additive energy, and normalized subset
Fourier coefficients on finite additive and abelian groups, proves Parseval's identity and the
fourth-moment Fourier identity for normalized additive energy, establishes the sharp
`ℓ¹`–`ℓ∞` to `ℓ²` box-simplex quadratic maximization inequality, and deduces the sharp
fractional-density upper bound on normalized additive energy:
`A.normAddEnergy ≤ A.subsetDensity ^ 3 - A.subsetDensity ^ 4 * (fract (1 / α) - fract (1 / α) ^ 2)`.

## Main declarations

* `Finset.subsetDensity`, `Finset.subsetDensity_def`, `Finset.subsetDensity_empty`,
  `Finset.subsetDensity_univ`, `Finset.subsetDensity_nonneg`, `Finset.subsetDensity_le_one`,
  `Finset.subsetDensity_pos_iff`, `Finset.subsetDensity_eq_zero_iff`, `Finset.subsetDensity_mono`,
  `Finset.subsetDensity_map_addEquiv`, `Finset.subsetDensity_vadd`: normalized subset density
  `#A / Fintype.card G` and its basic order and symmetry API.
* `Finset.normAddEnergy`, `Finset.normAddEnergy_def`, `Finset.normAddEnergy_eq_addEnergy_div`,
  `Finset.normAddEnergy_empty`, `Finset.normAddEnergy_univ`, `Finset.normAddEnergy_nonneg`,
  `Finset.normAddEnergy_mono`, `Finset.normAddEnergy_le_one`,
  `Finset.subsetDensity_pow_four_le_normAddEnergy_mul_subsetDensity_add`,
  `Finset.normAddEnergy_map_addEquiv`, `Finset.normAddEnergy_vadd`: normalized additive energy
  `E[A] / (Fintype.card G) ^ 3`, sumset Cauchy–Schwarz lower bound, and invariance under `AddEquiv`
  and translation.
* `Finset.subsetFourierCoeff`, `Finset.subsetFourierCoeff_def`, `Finset.subsetFourierCoeff_empty`,
  `Finset.subsetFourierCoeff_zero`, `Finset.subsetFourierCoeff_vadd`,
  `Finset.norm_subsetFourierCoeff_vadd`, `Finset.norm_subsetFourierCoeff_le_subsetDensity`,
  `Finset.norm_subsetFourierCoeff_sq_le_subsetDensity_sq`: normalized subset Fourier coefficients
  `(Fintype.card G)⁻¹ * ∑ x ∈ A, star (ψ x)` on `AddChar G ℂ`.
* `Finset.sum_norm_subsetFourierCoeff_sq`, `Finset.sum_norm_subsetFourierCoeff_pow_four`:
  Parseval's identity and the fourth-moment Fourier identity for `Finset.normAddEnergy`.
* `Finset.floor_inv_mul_pow_four_add_sq_eq`, `Finset.sum_sq_le_floor_inv_mul_pow_four_add_sq`,
  `Finset.sum_sq_le_cube_sub_fract`, `Finset.fractionalEnergyBound`,
  `Finset.fractionalEnergyBound_def`, `Finset.fractionalEnergyBound_zero`,
  `Finset.fractionalEnergyBound_one`, `Finset.fractionalEnergyBound_of_nonpos`,
  `Finset.fractionalEnergyBound_of_mem_Ioc`, `Finset.fractionalEnergyBound_le_cube`,
  `Finset.fractionalEnergyBound_eq_cube_of_inv_nat`, `Finset.fractionalEnergyBound_nonneg`,
  `Finset.fractionalEnergyBound_le_one`, `Finset.normAddEnergy_le_subsetDensity_cube_sub_fract`,
  `Finset.normAddEnergy_le_fractionalEnergyBound`, `Finset.normAddEnergy_le_subsetDensity_cube`:
  box-simplex quadratic maximization and fractional-density upper bounds on normalized additive
  energy.
* `Finset.subsetDensity_singleton`, `Finset.normAddEnergy_singleton`,
  `Finset.normAddEnergy_singleton_eq_subsetDensity_cube`,
  `Finset.normAddEnergy_singleton_eq_fractionalEnergyBound`,
  `Finset.subsetDensity_singleton_zero_zmod`, `Finset.normAddEnergy_singleton_zero_zmod`,
  `Finset.normAddEnergy_singleton_zero_zmod_eq_fractionalEnergyBound`,
  `Finset.subsetDensity_of_coe_eq_addSubgroup`, `Finset.normAddEnergy_of_coe_eq_addSubgroup`,
  `Finset.normAddEnergy_eq_fractionalEnergyBound_of_coe_eq_addSubgroup`,
  `Finset.subsetDensity_addSubgroup_toFinset`, `Finset.normAddEnergy_addSubgroup_toFinset`,
  `Finset.normAddEnergy_addSubgroup_toFinset_eq_fractionalEnergyBound`,
  `Finset.subsetDensity_pair_zero_one_zmod_three`, `Finset.normAddEnergy_pair_zero_one_zmod_three`,
  `Finset.fractionalEnergyBound_two_thirds`,
  `Finset.normAddEnergy_lt_fractionalEnergyBound_pair_zero_one_zmod_three`,
  `Finset.normAddEnergy_lt_cube_pair_zero_one_zmod_three`: tightness on singletons and additive
  subgroups, together with the non-dividing strict-gap benchmark `{0, 1} ⊆ ZMod 3`.

## References

* Yaqiao Li, *Undecidability of Polynomial Inequalities in Subset Densities and Additive
  Energies*, arXiv:2505.07378 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Pointwise Combinatorics.Additive

namespace Finset

/-! ### Subset Density -/

section SubsetDensity

variable {G : Type*} [Fintype G]

/-- Normalized density `(#A : ℝ) / (Fintype.card G : ℝ)` of a finite subset `A : Finset G` in a
finite ambient type `G`. -/
noncomputable def subsetDensity (A : Finset G) : ℝ :=
  (#A : ℝ) / (Fintype.card G : ℝ)

/-- Definitional unfolding of `Finset.subsetDensity`. -/
theorem subsetDensity_def (A : Finset G) :
    A.subsetDensity = (#A : ℝ) / (Fintype.card G : ℝ) :=
  rfl

/-- The empty finset has subset density `0`. -/
@[simp, grind =]
theorem subsetDensity_empty : (∅ : Finset G).subsetDensity = 0 := by
  simp [subsetDensity]

/-- In a nonempty finite type `G`, `Finset.univ` has subset density `1`. -/
@[simp, grind =]
theorem subsetDensity_univ [Nonempty G] : (univ : Finset G).subsetDensity = 1 := by
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [subsetDensity, card_univ, div_self hpos.ne']

/-- Subset density is always nonnegative. -/
theorem subsetDensity_nonneg (A : Finset G) : 0 ≤ A.subsetDensity := by
  rw [subsetDensity]
  positivity

/-- Subset density is at most `1`. -/
theorem subsetDensity_le_one (A : Finset G) : A.subsetDensity ≤ 1 := by
  rw [subsetDensity]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr A.card_le_univ) (Nat.cast_nonneg _)

/-- Subset density is strictly positive if and only if the finset is nonempty. -/
theorem subsetDensity_pos_iff {A : Finset G} : 0 < A.subsetDensity ↔ A.Nonempty := by
  rw [subsetDensity]
  refine ⟨fun h ↦ ?_, fun hA ↦ ?_⟩
  · by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne] at h
    simp at h
  · have : Nonempty G := ⟨hA.choose⟩
    exact div_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Subset density vanishes if and only if the finset is empty. -/
@[simp, grind =]
theorem subsetDensity_eq_zero_iff {A : Finset G} : A.subsetDensity = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ subsetDensity_empty⟩
  by_contra hne
  exact (subsetDensity_pos_iff.mpr (ne_empty_iff_nonempty.mp hne)).ne' h

/-- Subset density is monotone with respect to subset inclusion. -/
@[gcongr]
theorem subsetDensity_mono {A B : Finset G} (hAB : A ⊆ B) :
    A.subsetDensity ≤ B.subsetDensity := by
  rw [subsetDensity, subsetDensity]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hAB)) (Nat.cast_nonneg _)

end SubsetDensity

section SubsetDensitySymmetry

/-- Subset density is invariant under any additive equivalence `e : G₁ ≃+ G₂`. -/
@[grind =]
theorem subsetDensity_map_addEquiv {G₁ G₂ : Type*} [Add G₁] [Add G₂] [Fintype G₁] [Fintype G₂]
    (e : G₁ ≃+ G₂) (A : Finset G₁) :
    (A.map e.toEmbedding).subsetDensity = A.subsetDensity := by
  rw [subsetDensity, subsetDensity, card_map, Fintype.card_congr e.toEquiv]

/-- Subset density is invariant under left translation `c +ᵥ A` in a finite additive group. -/
@[simp, grind =]
theorem subsetDensity_vadd {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (c : G) (A : Finset G) :
    (c +ᵥ A).subsetDensity = A.subsetDensity := by
  have himg : c +ᵥ A = A.map ⟨(c + ·), add_right_injective c⟩ := by
    ext x; simp [mem_vadd_finset]
  rw [himg, subsetDensity, subsetDensity, card_map]

end SubsetDensitySymmetry

/-! ### Normalized Additive Energy -/

section NormAddEnergy

variable {G : Type*} [Add G] [Fintype G]

/-- Normalized additive energy `(E[A] : ℝ) / (Fintype.card G : ℝ) ^ 3` of a finite subset
`A : Finset G` in a finite additive magma `G`, defined without requiring `[DecidableEq G]`. -/
noncomputable def normAddEnergy (A : Finset G) : ℝ := by
  classical exact (E[A] : ℝ) / (Fintype.card G : ℝ) ^ 3

/-- Definitional unfolding of `Finset.normAddEnergy`. -/
theorem normAddEnergy_def (A : Finset G) :
    A.normAddEnergy = (by classical exact (E[A] : ℝ) / (Fintype.card G : ℝ) ^ 3) :=
  rfl

/-- In the presence of `[DecidableEq G]`, `A.normAddEnergy` equals
`(E[A] : ℝ) / (Fintype.card G : ℝ) ^ 3`. -/
@[simp, grind =]
theorem normAddEnergy_eq_addEnergy_div [DecidableEq G] (A : Finset G) :
    A.normAddEnergy = (E[A] : ℝ) / (Fintype.card G : ℝ) ^ 3 :=
  congrArg (fun d : DecidableEq G ↦ ((@addEnergy G d _ A A : ℕ) : ℝ) / (Fintype.card G : ℝ) ^ 3)
    (Subsingleton.elim _ _)

/-- The empty finset has normalized additive energy `0`. -/
@[simp, grind =]
theorem normAddEnergy_empty : (∅ : Finset G).normAddEnergy = 0 := by
  classical simp

/-- Normalized additive energy is always nonnegative. -/
theorem normAddEnergy_nonneg (A : Finset G) : 0 ≤ A.normAddEnergy := by
  classical
  rw [normAddEnergy_eq_addEnergy_div]
  positivity

/-- Normalized additive energy is monotone with respect to subset inclusion. -/
@[gcongr]
theorem normAddEnergy_mono {A B : Finset G} (hAB : A ⊆ B) :
    A.normAddEnergy ≤ B.normAddEnergy := by
  classical
  rw [normAddEnergy_eq_addEnergy_div, normAddEnergy_eq_addEnergy_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (addEnergy_mono hAB hAB)) (by positivity)

/-- Cauchy–Schwarz sumset lower bound in normalized form:
`A.subsetDensity ^ 4 ≤ A.normAddEnergy * (A + A).subsetDensity`. -/
theorem subsetDensity_pow_four_le_normAddEnergy_mul_subsetDensity_add [DecidableEq G]
    (A : Finset G) :
    A.subsetDensity ^ 4 ≤ A.normAddEnergy * (A + A).subsetDensity := by
  rw [subsetDensity, subsetDensity, normAddEnergy_eq_addEnergy_div, div_pow,
    div_mul_div_comm, ← pow_succ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hcs : (#A : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤ (#(A + A) : ℝ) * (E[A] : ℝ) := by
    exact_mod_cast le_card_add_mul_addEnergy A A
  linarith [show (#A : ℝ) ^ 4 = (#A : ℝ) ^ 2 * (#A : ℝ) ^ 2 by ring,
    show (E[A] : ℝ) * (#(A + A) : ℝ) = (#(A + A) : ℝ) * (E[A] : ℝ) by ring]

end NormAddEnergy

section NormAddEnergySymmetry

/-- Normalized additive energy is invariant under any additive equivalence `e : G₁ ≃+ G₂`. -/
@[grind =]
theorem normAddEnergy_map_addEquiv {G₁ G₂ : Type*} [Add G₁] [Add G₂] [Fintype G₁] [Fintype G₂]
    (e : G₁ ≃+ G₂) (A : Finset G₁) :
    (A.map e.toEmbedding).normAddEnergy = A.normAddEnergy := by
  classical
  rw [normAddEnergy_eq_addEnergy_div, normAddEnergy_eq_addEnergy_div,
    Fintype.card_congr e.toEquiv]
  congr 2
  refine card_nbij'
    (fun q ↦ ((e.symm q.1.1, e.symm q.1.2), (e.symm q.2.1, e.symm q.2.2)))
    (fun p ↦ ((e p.1.1, e p.1.2), (e p.2.1, e p.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hq
    simp only [mem_coe, mem_filter, mem_product, mem_map_equiv] at hq ⊢
    exact ⟨hq.1, by rw [← map_add, ← map_add, hq.2]⟩
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hp
    simp only [mem_coe, mem_filter, mem_product, mem_map] at hp ⊢
    refine ⟨⟨⟨⟨x₁, hp.1.1.1, rfl⟩, ⟨x₂, hp.1.1.2, rfl⟩⟩,
      ⟨⟨y₁, hp.1.2.1, rfl⟩, ⟨y₂, hp.1.2.2, rfl⟩⟩⟩, ?_⟩
    rw [← map_add, ← map_add, hp.2]
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ _
    simp
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ _
    simp

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- In a finite additive commutative group `G`, `Finset.univ` has normalized additive energy `1`. -/
@[simp, grind =]
theorem normAddEnergy_univ : (univ : Finset G).normAddEnergy = 1 := by
  classical
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [normAddEnergy_eq_addEnergy_div, addEnergy_univ_left, card_univ,
    Nat.cast_mul, Nat.cast_pow, ← pow_succ', div_self (pow_ne_zero 3 hpos.ne')]

/-- In a finite additive commutative group `G`, normalized additive energy is at most `1`. -/
theorem normAddEnergy_le_one (A : Finset G) : A.normAddEnergy ≤ 1 :=
  (normAddEnergy_mono (subset_univ A)).trans_eq normAddEnergy_univ

/-- In a finite additive commutative group `G`, normalized additive energy is invariant under left
translation `c +ᵥ A`. -/
@[grind =]
theorem normAddEnergy_vadd [DecidableEq G] (c : G) (A : Finset G) :
    (c +ᵥ A).normAddEnergy = A.normAddEnergy := by
  have key : ∀ a₁ a₂ b₁ b₂ : G,
      (c + a₁) + (c + b₁) = (c + a₂) + (c + b₂) ↔ a₁ + b₁ = a₂ + b₂ := fun a₁ a₂ b₁ b₂ ↦ by
    rw [← sub_eq_zero, ← sub_eq_zero (a := a₁ + b₁)]
    exact Eq.congr_left (by abel)
  rw [normAddEnergy_eq_addEnergy_div, normAddEnergy_eq_addEnergy_div]
  congr 2
  refine card_nbij'
    (fun q ↦ ((-c + q.1.1, -c + q.1.2), (-c + q.2.1, -c + q.2.2)))
    (fun p ↦ ((c + p.1.1, c + p.1.2), (c + p.2.1, c + p.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hq
    simp only [mem_coe, mem_filter, mem_product, mem_vadd_finset, vadd_eq_add] at hq ⊢
    rcases hq with ⟨⟨⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩, ⟨⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, rfl⟩⟩⟩, heq⟩
    simp only [neg_add_cancel_left]
    exact ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, (key a₁ a₂ b₁ b₂).mp heq⟩
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp
    simp only [mem_coe, mem_filter, mem_product, mem_vadd_finset, vadd_eq_add] at hp ⊢
    exact ⟨⟨⟨⟨a₁, hp.1.1.1, rfl⟩, ⟨a₂, hp.1.1.2, rfl⟩⟩,
      ⟨⟨b₁, hp.1.2.1, rfl⟩, ⟨b₂, hp.1.2.2, rfl⟩⟩⟩, (key a₁ a₂ b₁ b₂).mpr hp.2⟩
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ _
    simp
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ _
    simp

end NormAddEnergySymmetry

/-! ### Subset Fourier Coefficients -/

section SubsetFourierCoeff

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Normalized Fourier coefficient `(Fintype.card G : ℂ)⁻¹ * ∑ x ∈ A, star (ψ x)` of the indicator
of a subset `A : Finset G` at an additive character `ψ : AddChar G ℂ`. -/
noncomputable def subsetFourierCoeff (A : Finset G) (ψ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x ∈ A, star (ψ x)

/-- Definitional unfolding of `Finset.subsetFourierCoeff`. -/
theorem subsetFourierCoeff_def (A : Finset G) (ψ : AddChar G ℂ) :
    A.subsetFourierCoeff ψ = (Fintype.card G : ℂ)⁻¹ * ∑ x ∈ A, star (ψ x) :=
  rfl

/-- All subset Fourier coefficients of the empty finset vanish. -/
@[simp, grind =]
theorem subsetFourierCoeff_empty (ψ : AddChar G ℂ) :
    (∅ : Finset G).subsetFourierCoeff ψ = 0 := by
  simp [subsetFourierCoeff]

/-- At the trivial additive character `0 : AddChar G ℂ`, `A.subsetFourierCoeff 0` equals the
subset density `(A.subsetDensity : ℂ)`. -/
@[simp, grind =]
theorem subsetFourierCoeff_zero (A : Finset G) :
    A.subsetFourierCoeff 0 = (A.subsetDensity : ℂ) := by
  rw [subsetFourierCoeff, subsetDensity]
  simp [div_eq_inv_mul]

/-- Left translation `c +ᵥ A` multiplies `subsetFourierCoeff` by `star (ψ c)`. -/
theorem subsetFourierCoeff_vadd [DecidableEq G] (c : G) (A : Finset G) (ψ : AddChar G ℂ) :
    (c +ᵥ A).subsetFourierCoeff ψ = star (ψ c) * A.subsetFourierCoeff ψ := by
  have himg : c +ᵥ A = A.map ⟨(c + ·), add_right_injective c⟩ := by
    ext x
    simp [mem_vadd_finset]
  rw [himg, subsetFourierCoeff, subsetFourierCoeff, sum_map]
  simp only [Function.Embedding.coeFn_mk, ψ.map_add_eq_mul, star_mul, mul_comm (star (ψ c)),
    ← sum_mul]
  ring

/-- The norm of `subsetFourierCoeff` is invariant under left translation `c +ᵥ A`. -/
@[simp, grind =]
theorem norm_subsetFourierCoeff_vadd [DecidableEq G] (c : G) (A : Finset G) (ψ : AddChar G ℂ) :
    ‖(c +ᵥ A).subsetFourierCoeff ψ‖ = ‖A.subsetFourierCoeff ψ‖ := by
  rw [subsetFourierCoeff_vadd, norm_mul, norm_star, ψ.norm_apply, one_mul]

/-- Every subset Fourier coefficient is bounded in norm by the subset density. -/
theorem norm_subsetFourierCoeff_le_subsetDensity (A : Finset G) (ψ : AddChar G ℂ) :
    ‖A.subsetFourierCoeff ψ‖ ≤ A.subsetDensity := by
  rw [subsetFourierCoeff, norm_mul, norm_inv, Complex.norm_natCast, subsetDensity, div_eq_inv_mul]
  gcongr
  calc
    ‖∑ x ∈ A, star (ψ x)‖ ≤ ∑ x ∈ A, ‖star (ψ x)‖ := norm_sum_le A _
    _ = ∑ _x ∈ A, (1 : ℝ) := sum_congr rfl fun x _ ↦ by rw [norm_star, ψ.norm_apply]
    _ = (#A : ℝ) := by simp

/-- The squared norm of every subset Fourier coefficient is at most `A.subsetDensity ^ 2`. -/
theorem norm_subsetFourierCoeff_sq_le_subsetDensity_sq (A : Finset G) (ψ : AddChar G ℂ) :
    ‖A.subsetFourierCoeff ψ‖ ^ 2 ≤ A.subsetDensity ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_subsetFourierCoeff_le_subsetDensity A ψ) 2

end SubsetFourierCoeff

/-! ### Parseval's Identity and Fourth-Moment Additive Energy -/

section FourierMoments

/-- Helper expanding `(‖∑ x ∈ A, star (ψ x)‖ : ℂ) ^ 2` as `∑ p ∈ A ×ˢ A, ψ (p.1 - p.2)`. -/
private lemma norm_sum_star_sq_eq {G : Type*} [AddCommGroup G] [Finite G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    ((‖∑ x ∈ A, star (ψ x)‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ A ×ˢ A, ψ (p.1 - p.2) := by
  have hconj : star (∑ x ∈ A, star (ψ x)) = ∑ x ∈ A, ψ x := by
    rw [star_sum]
    exact sum_congr rfl fun x _ ↦ star_star (ψ x)
  have hstar : ∀ x : G, star (ψ x) = ψ (-x) := fun x ↦ by
    rw [RCLike.star_def, ← ψ.map_neg_eq_conj]
  calc
    ((‖∑ x ∈ A, star (ψ x)‖ ^ 2 : ℝ) : ℂ)
      = (Complex.normSq (∑ x ∈ A, star (ψ x)) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
    _ = star (∑ x ∈ A, star (ψ x)) * ∑ y ∈ A, star (ψ y) := by
        rw [mul_comm, ← Complex.mul_conj]; rfl
    _ = (∑ x ∈ A, ψ x) * ∑ y ∈ A, ψ (-y) := by
        rw [hconj, sum_congr rfl fun y _ ↦ hstar y]
    _ = ∑ p ∈ A ×ˢ A, ψ (p.1 - p.2) := by
        rw [sum_mul_sum, ← sum_product']
        exact sum_congr rfl fun p _ ↦ by rw [← ψ.map_add_eq_mul, sub_eq_add_neg]

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Helper expanding `((‖A.subsetFourierCoeff ψ‖ ^ 2 : ℝ) : ℂ)`. -/
private lemma ofReal_norm_subsetFourierCoeff_sq (A : Finset G) (ψ : AddChar G ℂ) :
    ((‖A.subsetFourierCoeff ψ‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card G : ℂ) ^ 2)⁻¹ * ∑ p ∈ A ×ˢ A, ψ (p.1 - p.2) := by
  rw [subsetFourierCoeff, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    norm_sum_star_sq_eq]

/-- Parseval's identity for subset Fourier coefficients on a finite abelian group:
`∑ ψ : AddChar G ℂ, ‖A.subsetFourierCoeff ψ‖ ^ 2 = A.subsetDensity`. -/
theorem sum_norm_subsetFourierCoeff_sq (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖A.subsetFourierCoeff ψ‖ ^ 2 = A.subsetDensity := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, subsetDensity, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  simp_rw [ofReal_norm_subsetFourierCoeff_sq, ← mul_sum]
  rw [sum_comm]
  have hinner : ∀ p ∈ A ×ˢ A,
      ∑ ψ : AddChar G ℂ, ψ (p.1 - p.2) = if p.1 = p.2 then (Fintype.card G : ℂ) else 0 := by
    intro p _
    rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [sum_congr rfl hinner, sum_product]
  have hdiag : ∀ x ∈ A, (∑ y ∈ A, if x = y then (Fintype.card G : ℂ) else 0) =
      (Fintype.card G : ℂ) := fun x hx ↦ by simp [hx]
  rw [sum_congr rfl hdiag, sum_const, nsmul_eq_mul]
  field_simp

/-- Fourth-moment Fourier identity for normalized additive energy on a finite abelian group:
`∑ ψ : AddChar G ℂ, ‖A.subsetFourierCoeff ψ‖ ^ 4 = A.normAddEnergy`. -/
theorem sum_norm_subsetFourierCoeff_pow_four (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖A.subsetFourierCoeff ψ‖ ^ 4 = A.normAddEnergy := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, normAddEnergy_eq_addEnergy_div, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hterm : ∀ ψ : AddChar G ℂ,
      ((‖A.subsetFourierCoeff ψ‖ ^ 4 : ℝ) : ℂ) =
        ((Fintype.card G : ℂ) ^ 4)⁻¹ *
          ∑ p ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), ψ ((p.1.1 + p.2.1) - (p.1.2 + p.2.2)) := fun ψ ↦ by
    calc
      ((‖A.subsetFourierCoeff ψ‖ ^ 4 : ℝ) : ℂ)
        = ((‖A.subsetFourierCoeff ψ‖ ^ 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
      _ = (((Fintype.card G : ℂ) ^ 2)⁻¹ * ∑ q ∈ A ×ˢ A, ψ (q.1 - q.2)) ^ 2 := by
          rw [ofReal_norm_subsetFourierCoeff_sq]
      _ = ((Fintype.card G : ℂ) ^ 4)⁻¹ * (∑ q ∈ A ×ˢ A, ψ (q.1 - q.2)) ^ 2 := by ring
      _ = ((Fintype.card G : ℂ) ^ 4)⁻¹ *
            ∑ p ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), ψ ((p.1.1 + p.2.1) - (p.1.2 + p.2.2)) := by
          congr 1
          rw [sq, sum_mul_sum, ← sum_product']
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← ψ.map_add_eq_mul]
          congr 1
          abel
  simp_rw [hterm, ← mul_sum]
  rw [sum_comm]
  have hinner : ∀ p ∈ (A ×ˢ A) ×ˢ (A ×ˢ A),
      ∑ ψ : AddChar G ℂ, ψ ((p.1.1 + p.2.1) - (p.1.2 + p.2.2)) =
        if p.1.1 + p.2.1 = p.1.2 + p.2.2 then (Fintype.card G : ℂ) else 0 := by
    intro p _
    rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [sum_congr rfl hinner, ← sum_filter, sum_const, nsmul_eq_mul]
  change ((Fintype.card G : ℂ) ^ 4)⁻¹ * ((E[A] : ℂ) * (Fintype.card G : ℂ)) = _
  field_simp

end FourierMoments

/-! ### Box-Simplex Quadratic Maximization and Fractional-Density Energy Bound -/

section BoxSimplexAndFractionalBound

/-- Algebraic equivalence between the floor-residual quadratic maximum and the fractional-part
form `α ^ 3 - α ^ 4 * (Int.fract (1 / α) - Int.fract (1 / α) ^ 2)` for every `α ≠ 0`. -/
theorem floor_inv_mul_pow_four_add_sq_eq {α : ℝ} (hα : α ≠ 0) :
    (⌊1 / α⌋ : ℝ) * α ^ 4 + (α - (⌊1 / α⌋ : ℝ) * α ^ 2) ^ 2 =
      α ^ 3 - α ^ 4 * (Int.fract (1 / α) - Int.fract (1 / α) ^ 2) := by
  have h : (⌊1 / α⌋ : ℝ) * α + Int.fract (1 / α) * α = 1 := by
    rw [← add_mul, Int.floor_add_fract, one_div_mul_cancel hα]
  linear_combination (α ^ 3 - α * (α - (⌊1 / α⌋ : ℝ) * α ^ 2 + α ^ 2 * Int.fract (1 / α))) * h

/-- Count of strictly interior coordinates `0 < v k < α ^ 2` for box-simplex induction. -/
private noncomputable def interiorCard {ι : Type*} [Fintype ι] (α : ℝ) (v : ι → ℝ) : ℕ := by
  classical exact #{k : ι | 0 < v k ∧ v k < α ^ 2}

/-- Helper step for box-simplex maximization: given two distinct strictly interior indices
`i ≠ j` with `0 < w i ≤ w j < α ^ 2`, shifting mass `δ = min (w i) (α ^ 2 - w j)` from `i` to `j`
preserves box-simplex feasibility, increases `∑ k, w k ^ 2`, and strictly decreases
`interiorCard α`. -/
private lemma exists_box_simplex_step {ι : Type*} [Fintype ι]
    {w : ι → ℝ} {α : ℝ} (hw : ∀ k, 0 ≤ w k ∧ w k ≤ α ^ 2) (hsum : ∑ k, w k = α)
    {i j : ι} (hij : i ≠ j) (hwi0 : 0 < w i) (hwj_top : w j < α ^ 2) (hwij : w i ≤ w j) :
    ∃ w' : ι → ℝ,
      (∀ k, 0 ≤ w' k ∧ w' k ≤ α ^ 2) ∧
      ∑ k, w' k = α ∧
      ∑ k, w k ^ 2 ≤ ∑ k, w' k ^ 2 ∧
      interiorCard α w' < interiorCard α w := by
  classical
  let δ : ℝ := min (w i) (α ^ 2 - w j)
  have hδ_pos : 0 < δ := lt_min hwi0 (sub_pos.mpr hwj_top)
  have hδ_le_wi : δ ≤ w i := min_le_left _ _
  have hδ_le_wj : δ ≤ α ^ 2 - w j := min_le_right _ _
  let w' : ι → ℝ := fun k ↦ if k = i then w i - δ else if k = j then w j + δ else w k
  have hwi_top : w i < α ^ 2 := hwij.trans_lt hwj_top
  have hwj0 : 0 < w j := hwi0.trans_le hwij
  refine ⟨w', ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only [w']
    split_ifs with hki hkj
    · exact ⟨sub_nonneg.mpr hδ_le_wi, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact hw k
  · have hpair : ∀ (f : (ι → ℝ) → ι → ℝ),
        (∀ k, k ≠ i → k ≠ j → f w' k = f w k) →
        ∑ k, f w' k = f w' i + f w' j + ∑ k ∈ (univ.erase i).erase j, f w k := by
      intro f hf
      rw [← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), add_assoc]
      congr 2
      exact sum_congr rfl fun k hk ↦
        hf k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
    have h1 := hpair id (fun k hki hkj ↦ by simp [w', hki, hkj])
    have h2 := hpair (fun _ ↦ w) (fun _ _ _ ↦ rfl)
    simp only [id_eq, w', ↓reduceIte, hij.symm] at h1
    linarith
  · have hpair_sq : ∀ v : ι → ℝ,
        ∑ k, v k ^ 2 = v i ^ 2 + v j ^ 2 + ∑ k ∈ (univ.erase i).erase j, v k ^ 2 := fun v ↦ by
      rw [← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), add_assoc]
    rw [hpair_sq w, hpair_sq w']
    have hrest : ∑ k ∈ (univ.erase i).erase j, w' k ^ 2 =
        ∑ k ∈ (univ.erase i).erase j, w k ^ 2 :=
      sum_congr rfl fun k hk ↦ by
        simp [w', (mem_erase.mp (mem_erase.mp hk).2).1, (mem_erase.mp hk).1]
    rw [hrest]
    simp only [w', ↓reduceIte, hij.symm]
    nlinarith
  · change #{k : ι | 0 < w' k ∧ w' k < α ^ 2} < #{k : ι | 0 < w k ∧ w k < α ^ 2}
    refine card_lt_card (ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢
      by_cases hki : k = i
      · exact hki ▸ ⟨hwi0, hwi_top⟩
      · by_cases hkj : k = j
        · exact hkj ▸ ⟨hwj0, hwj_top⟩
        · simpa [w', hki, hkj] using hk
    · rcases min_cases (w i) (α ^ 2 - w j) with ⟨hδ, _⟩ | ⟨hδ, _⟩
      · have hi_in : i ∈ ({k : ι | 0 < w k ∧ w k < α ^ 2} : Finset ι) := by
          simp [hwi0, hwi_top]
        rw [← heq] at hi_in
        simp only [mem_filter, mem_univ, true_and, w', ↓reduceIte] at hi_in
        dsimp only [δ] at hi_in
        linarith [hi_in.1]
      · have hj_in : j ∈ ({k : ι | 0 < w k ∧ w k < α ^ 2} : Finset ι) := by
          simp [hwj0, hwj_top]
        rw [← heq] at hj_in
        simp only [mem_filter, mem_univ, true_and, w', hij.symm, ↓reduceIte] at hj_in
        dsimp only [δ] at hj_in
        linarith [hj_in.2]

/-- Helper base case for box-simplex maximization when at most one weight lies strictly in
`(0, α ^ 2)`. -/
private lemma sum_sq_eq_of_card_interior_le_one {ι : Type*} [Fintype ι]
    {w : ι → ℝ} {α : ℝ} (hα : 0 < α) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ α ^ 2) (hsum : ∑ k, w k = α)
    (hcard : interiorCard α w ≤ 1) :
    ∑ k, w k ^ 2 = (⌊1 / α⌋ : ℝ) * α ^ 4 + (α - (⌊1 / α⌋ : ℝ) * α ^ 2) ^ 2 := by
  classical
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  let S_top : Finset ι := {k : ι | w k = α ^ 2}
  let S_int : Finset ι := {k : ι | 0 < w k ∧ w k < α ^ 2}
  let S_zero : Finset ι := {k : ι | w k = 0}
  have hcard_int : #S_int ≤ 1 := hcard
  have hdisj_ti : Disjoint S_top S_int := disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [S_top, S_int, mem_filter, mem_univ, true_and] at h1 h2; linarith
  have hdisj_tz : Disjoint (S_top ∪ S_int) S_zero := disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [S_top, S_int, S_zero, mem_union, mem_filter, mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> linarith
  have huniv : (univ : Finset ι) = (S_top ∪ S_int) ∪ S_zero := by
    ext k
    simp only [S_top, S_int, S_zero, mem_univ, mem_union, mem_filter, true_and, true_iff]
    rcases (hw k).1.eq_or_lt with h0 | hpos
    · exact Or.inr h0.symm
    · rcases (hw k).2.lt_or_eq with hlt | htop
      · exact Or.inl (Or.inr ⟨hpos, hlt⟩)
      · exact Or.inl (Or.inl htop)
  let u : ℝ := ∑ k ∈ S_int, w k
  have hu_prop : 0 ≤ u ∧ u < α ^ 2 ∧ ∑ k ∈ S_int, w k ^ 2 = u ^ 2 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_int with h0 | h1
    · have hs0 : S_int = ∅ := card_eq_zero.mp h0
      have hu0 : u = 0 := by simp [u, hs0]
      rw [hu0, hs0]
      exact ⟨le_rfl, hα2, by simp⟩
    · obtain ⟨i₀, hi₀⟩ := card_eq_one.mp h1
      have hmem : i₀ ∈ S_int := by simp [hi₀]
      have hwi0 : 0 < w i₀ ∧ w i₀ < α ^ 2 := by simpa [S_int] using hmem
      have hu1 : u = w i₀ := by simp [u, hi₀]
      rw [hu1, hi₀, sum_singleton]
      exact ⟨hwi0.1.le, hwi0.2, rfl⟩
  have hsum_split : α = (#S_top : ℝ) * α ^ 2 + u := by
    symm
    calc
      (#S_top : ℝ) * α ^ 2 + u
        = (∑ k ∈ S_top, w k) + (∑ k ∈ S_int, w k) + ∑ k ∈ S_zero, w k := by
            have htop_sum : ∑ k ∈ S_top, w k = (#S_top : ℝ) * α ^ 2 := by
              rw [sum_congr rfl fun k hk ↦ (mem_filter.mp hk).2, sum_const, nsmul_eq_mul]
            have hzero_sum : ∑ k ∈ S_zero, w k = 0 :=
              sum_eq_zero fun k hk ↦ (mem_filter.mp hk).2
            rw [htop_sum, hzero_sum, add_zero]
      _ = ∑ k, w k := by rw [huniv, sum_union hdisj_tz, sum_union hdisj_ti]
      _ = α := hsum
  have hsq_split : ∑ k, w k ^ 2 = (#S_top : ℝ) * α ^ 4 + u ^ 2 := by
    rw [huniv, sum_union hdisj_tz, sum_union hdisj_ti, hu_prop.2.2]
    have htop_sq : ∑ k ∈ S_top, w k ^ 2 = (#S_top : ℝ) * α ^ 4 := by
      have hc : ∀ k ∈ S_top, w k ^ 2 = α ^ 4 := fun k hk ↦ by
        rw [(mem_filter.mp hk).2]; ring
      rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
    have hzero_sq : ∑ k ∈ S_zero, w k ^ 2 = 0 :=
      sum_eq_zero fun k hk ↦ by rw [(mem_filter.mp hk).2, zero_pow two_ne_zero]
    rw [htop_sq, hzero_sq, add_zero]
  have hdiv : 1 / α = (#S_top : ℝ) + u / α ^ 2 := by
    calc
      1 / α = α / α ^ 2 := by field_simp
      _ = ((#S_top : ℝ) * α ^ 2 + u) / α ^ 2 := congrArg (· / α ^ 2) hsum_split
      _ = (#S_top : ℝ) + u / α ^ 2 := by rw [add_div, mul_div_cancel_right₀ _ hα2.ne']
  have hfloor : ⌊1 / α⌋ = (#S_top : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, hdiv]
    have hudiv0 : 0 ≤ u / α ^ 2 := div_nonneg hu_prop.1 hα2.le
    have hudiv1 : u / α ^ 2 < 1 := (div_lt_one hα2).mpr hu_prop.2.1
    exact ⟨by linarith, by linarith⟩
  have hm : (⌊1 / α⌋ : ℝ) = (#S_top : ℝ) := by rw [hfloor, Int.cast_natCast]
  have hu_eq : u = α - (#S_top : ℝ) * α ^ 2 := by linarith
  rw [hsq_split, hu_eq, hm]

/-- Sharp `ℓ¹`–`ℓ∞` to `ℓ²` box-simplex maximization inequality (floor-residual form): if
`0 < α`, `0 ≤ w i ≤ α ^ 2` for all `i`, and `∑ i, w i = α`, then
`∑ i, w i ^ 2 ≤ (⌊1 / α⌋ : ℝ) * α ^ 4 + (α - (⌊1 / α⌋ : ℝ) * α ^ 2) ^ 2`. -/
theorem sum_sq_le_floor_inv_mul_pow_four_add_sq {ι : Type*} [Fintype ι] {w : ι → ℝ} {α : ℝ}
    (hα : 0 < α) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ α ^ 2) (hsum : ∑ i, w i = α) :
    ∑ i, w i ^ 2 ≤ (⌊1 / α⌋ : ℝ) * α ^ 4 + (α - (⌊1 / α⌋ : ℝ) * α ^ 2) ^ 2 := by
  classical
  suffices ∀ (n : ℕ) (v : ι → ℝ),
      (∀ i, 0 ≤ v i ∧ v i ≤ α ^ 2) → ∑ i, v i = α →
      interiorCard α v = n →
      ∑ i, v i ^ 2 ≤ (⌊1 / α⌋ : ℝ) * α ^ 4 + (α - (⌊1 / α⌋ : ℝ) * α ^ 2) ^ 2 from
    this _ w hw hsum rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv hv_sum hn
    by_cases hle : n ≤ 1
    · exact (sum_sq_eq_of_card_interior_le_one hα hv hv_sum (hn ▸ hle)).le
    · have hgt : 1 < #{i : ι | 0 < v i ∧ v i < α ^ 2} := by
        have hgt' : 1 < interiorCard α v := by omega
        exact hgt'
      obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp hgt
      simp only [mem_filter, mem_univ, true_and] at hi hj
      rcases le_total (v i) (v j) with hvivj | hjvi
      · obtain ⟨v', hv', hv'_sum, hsq, hlt⟩ :=
          exists_box_simplex_step hv hv_sum hij hi.1 hj.2 hvivj
        exact hsq.trans (ih _ (hn ▸ hlt) v' hv' hv'_sum rfl)
      · obtain ⟨v', hv', hv'_sum, hsq, hlt⟩ :=
          exists_box_simplex_step hv hv_sum hij.symm hj.1 hi.2 hjvi
        exact hsq.trans (ih _ (hn ▸ hlt) v' hv' hv'_sum rfl)

/-- Sharp `ℓ¹`–`ℓ∞` to `ℓ²` box-simplex maximization inequality (fractional-part form): if
`0 < α`, `0 ≤ w i ≤ α ^ 2` for all `i`, and `∑ i, w i = α`, then
`∑ i, w i ^ 2 ≤ α ^ 3 - α ^ 4 * (Int.fract (1 / α) - Int.fract (1 / α) ^ 2)`. -/
theorem sum_sq_le_cube_sub_fract {ι : Type*} [Fintype ι] {w : ι → ℝ} {α : ℝ}
    (hα : 0 < α) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ α ^ 2) (hsum : ∑ i, w i = α) :
    ∑ i, w i ^ 2 ≤ α ^ 3 - α ^ 4 * (Int.fract (1 / α) - Int.fract (1 / α) ^ 2) :=
  (sum_sq_le_floor_inv_mul_pow_four_add_sq hα hw hsum).trans_eq
    (floor_inv_mul_pow_four_add_sq_eq hα.ne')

/-- Piecewise fractional-part upper bound function on normalized additive energy at density `α`:
`0` for `α ≤ 0`, `α ^ 3` for `1 < α`, and
`α ^ 3 - α ^ 4 * (Int.fract (1 / α) - Int.fract (1 / α) ^ 2)` for `α ∈ (0, 1]`. -/
noncomputable def fractionalEnergyBound (α : ℝ) : ℝ :=
  if α ≤ 0 then 0
  else if 1 < α then α ^ 3
  else α ^ 3 - α ^ 4 * (Int.fract (1 / α) - Int.fract (1 / α) ^ 2)

/-- Definitional unfolding of `Finset.fractionalEnergyBound`. -/
theorem fractionalEnergyBound_def (α : ℝ) :
    fractionalEnergyBound α =
      if α ≤ 0 then 0
      else if 1 < α then α ^ 3
      else α ^ 3 - α ^ 4 * (Int.fract (1 / α) - Int.fract (1 / α) ^ 2) :=
  rfl

/-- `Finset.fractionalEnergyBound` evaluates to `0` at `0`. -/
@[simp, grind =]
theorem fractionalEnergyBound_zero : fractionalEnergyBound 0 = 0 := by
  simp [fractionalEnergyBound]

/-- `Finset.fractionalEnergyBound` evaluates to `1` at `1`. -/
@[simp, grind =]
theorem fractionalEnergyBound_one : fractionalEnergyBound 1 = 1 := by
  simp [fractionalEnergyBound]

/-- `Finset.fractionalEnergyBound` vanishes on `(-∞, 0]`. -/
theorem fractionalEnergyBound_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    fractionalEnergyBound α = 0 := by
  simp [fractionalEnergyBound, hα]

/-- Explicit formula for `Finset.fractionalEnergyBound` on `(0, 1]`. -/
theorem fractionalEnergyBound_of_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    fractionalEnergyBound α =
      α ^ 3 - α ^ 4 * (Int.fract (1 / α) - Int.fract (1 / α) ^ 2) := by
  rcases hα with ⟨h0, h1⟩
  simp [fractionalEnergyBound, h0.not_ge, h1.not_gt]

/-- For every `α ≥ 0`, `fractionalEnergyBound α ≤ α ^ 3`. -/
theorem fractionalEnergyBound_le_cube {α : ℝ} (hα : 0 ≤ α) :
    fractionalEnergyBound α ≤ α ^ 3 := by
  rw [fractionalEnergyBound]
  split_ifs with h0 h1
  · positivity
  · exact le_rfl
  · have hf0 : 0 ≤ Int.fract (1 / α) := Int.fract_nonneg _
    have hf1 : Int.fract (1 / α) ≤ 1 := (Int.fract_lt_one _).le
    have hprod : 0 ≤ α ^ 4 * (Int.fract (1 / α) - Int.fract (1 / α) ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith

/-- Whenever `1 ≤ n`, `fractionalEnergyBound (1 / n)` coincides with `(1 / n) ^ 3`. -/
theorem fractionalEnergyBound_eq_cube_of_inv_nat {n : ℕ} (hn : 1 ≤ n) :
    fractionalEnergyBound (1 / (n : ℝ)) = (1 / (n : ℝ)) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmem : 1 / (n : ℝ) ∈ Set.Ioc 0 1 :=
    ⟨by positivity, div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) hn_pos.le⟩
  rw [fractionalEnergyBound_of_mem_Ioc hmem, one_div_one_div, Int.fract_natCast]
  ring

/-- `Finset.fractionalEnergyBound` is nonnegative everywhere on `ℝ`. -/
theorem fractionalEnergyBound_nonneg (α : ℝ) : 0 ≤ fractionalEnergyBound α := by
  by_cases h0 : α ≤ 0
  · rw [fractionalEnergyBound_of_nonpos h0]
  · push Not at h0
    by_cases h1 : 1 < α
    · simp only [fractionalEnergyBound, h0.not_ge, ↓reduceIte, h1]
      positivity
    · push Not at h1
      rw [fractionalEnergyBound_of_mem_Ioc ⟨h0, h1⟩,
        ← floor_inv_mul_pow_four_add_sq_eq h0.ne']
      have hfl : (0 : ℝ) ≤ (⌊1 / α⌋ : ℝ) := by
        exact_mod_cast Int.floor_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 / α)
      positivity

/-- On `[0, 1]`, `fractionalEnergyBound α ≤ 1`. -/
theorem fractionalEnergyBound_le_one {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    fractionalEnergyBound α ≤ 1 :=
  (fractionalEnergyBound_le_cube hα.1).trans (pow_le_one₀ hα.1 hα.2)

/-- Sharp fractional-density upper bound on normalized additive energy for any nonempty subset
`A` of a finite abelian group `G`. -/
theorem normAddEnergy_le_subsetDensity_cube_sub_fract {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : A.Nonempty) :
    A.normAddEnergy ≤
      A.subsetDensity ^ 3 -
        A.subsetDensity ^ 4 *
          (Int.fract (1 / A.subsetDensity) - Int.fract (1 / A.subsetDensity) ^ 2) := by
  have hα : 0 < A.subsetDensity := subsetDensity_pos_iff.mpr hA
  let w : AddChar G ℂ → ℝ := fun ψ ↦ ‖A.subsetFourierCoeff ψ‖ ^ 2
  have hw : ∀ ψ, 0 ≤ w ψ ∧ w ψ ≤ A.subsetDensity ^ 2 := fun ψ ↦
    ⟨sq_nonneg _, norm_subsetFourierCoeff_sq_le_subsetDensity_sq A ψ⟩
  have hsum : ∑ ψ : AddChar G ℂ, w ψ = A.subsetDensity := sum_norm_subsetFourierCoeff_sq A
  have hsq : ∑ ψ : AddChar G ℂ, w ψ ^ 2 = A.normAddEnergy := by
    rw [← sum_norm_subsetFourierCoeff_pow_four A]
    exact sum_congr rfl fun ψ _ ↦ by dsimp only [w]; ring
  rw [← hsq]
  exact sum_sq_le_cube_sub_fract hα hw hsum

/-- For every subset `A` of a finite abelian group `G`,
`A.normAddEnergy ≤ fractionalEnergyBound A.subsetDensity`. -/
theorem normAddEnergy_le_fractionalEnergyBound {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    A.normAddEnergy ≤ fractionalEnergyBound A.subsetDensity := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rw [fractionalEnergyBound_of_mem_Ioc ⟨subsetDensity_pos_iff.mpr hA, A.subsetDensity_le_one⟩]
    exact normAddEnergy_le_subsetDensity_cube_sub_fract hA

/-- Classical cubic upper bound `A.normAddEnergy ≤ A.subsetDensity ^ 3` on any finite abelian
group `G`. -/
theorem normAddEnergy_le_subsetDensity_cube {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    A.normAddEnergy ≤ A.subsetDensity ^ 3 :=
  (normAddEnergy_le_fractionalEnergyBound A).trans
    (fractionalEnergyBound_le_cube A.subsetDensity_nonneg)

end BoxSimplexAndFractionalBound

/-! ### Tightness on Singletons and Subgroups, and Strict-Gap Benchmark -/

section TightnessAndWitnesses

/-- Every singleton `{a}` in a finite type `G` has subset density `1 / Fintype.card G`. -/
@[simp, grind =]
theorem subsetDensity_singleton {G : Type*} [Fintype G] (a : G) :
    ({a} : Finset G).subsetDensity = 1 / (Fintype.card G : ℝ) := by
  simp [subsetDensity]

/-- Every singleton `{a}` in a finite additive magma `G` has normalized additive energy
`(1 / Fintype.card G) ^ 3`. -/
@[simp, grind =]
theorem normAddEnergy_singleton {G : Type*} [Add G] [Fintype G] (a : G) :
    ({a} : Finset G).normAddEnergy = (1 / (Fintype.card G : ℝ)) ^ 3 := by
  classical
  rw [normAddEnergy_eq_addEnergy_div, one_div_pow]
  congr 1
  have heq : {x ∈ (({a} : Finset G) ×ˢ {a}) ×ˢ ({a} ×ˢ {a}) | x.1.1 + x.2.1 = x.1.2 + x.2.2} =
      {((a, a), (a, a))} := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, _⟩; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; exact ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, rfl⟩
  change ((#{x ∈ (({a} : Finset G) ×ˢ {a}) ×ˢ ({a} ×ˢ {a}) | x.1.1 + x.2.1 = x.1.2 + x.2.2} : ℕ) :
    ℝ) = 1
  rw [heq, card_singleton, Nat.cast_one]

/-- Every singleton `{a}` achieves exact equality `normAddEnergy {a} = subsetDensity {a} ^ 3`. -/
theorem normAddEnergy_singleton_eq_subsetDensity_cube {G : Type*} [Add G] [Fintype G] (a : G) :
    ({a} : Finset G).normAddEnergy = ({a} : Finset G).subsetDensity ^ 3 := by
  rw [normAddEnergy_singleton, subsetDensity_singleton]

/-- Every singleton `{a}` achieves exact equality
`normAddEnergy {a} = fractionalEnergyBound (subsetDensity {a})`. -/
theorem normAddEnergy_singleton_eq_fractionalEnergyBound {G : Type*} [Add G] [Fintype G] (a : G) :
    ({a} : Finset G).normAddEnergy = fractionalEnergyBound ({a} : Finset G).subsetDensity := by
  have : Nonempty G := ⟨a⟩
  rw [normAddEnergy_singleton, subsetDensity_singleton,
    fractionalEnergyBound_eq_cube_of_inv_nat Fintype.card_pos]

/-- In `ZMod n` (`[NeZero n]`), `{0}` has subset density `1 / n`. -/
theorem subsetDensity_singleton_zero_zmod (n : ℕ) [NeZero n] :
    ({0} : Finset (ZMod n)).subsetDensity = 1 / (n : ℝ) := by
  rw [subsetDensity_singleton, ZMod.card]

/-- In `ZMod n` (`[NeZero n]`), `{0}` has normalized additive energy `(1 / n) ^ 3`. -/
theorem normAddEnergy_singleton_zero_zmod (n : ℕ) [NeZero n] :
    ({0} : Finset (ZMod n)).normAddEnergy = (1 / (n : ℝ)) ^ 3 := by
  rw [normAddEnergy_singleton, ZMod.card]

/-- In `ZMod n` (`[NeZero n]`), `{0}` achieves exact equality in the fractional energy bound. -/
theorem normAddEnergy_singleton_zero_zmod_eq_fractionalEnergyBound (n : ℕ) [NeZero n] :
    ({0} : Finset (ZMod n)).normAddEnergy =
      fractionalEnergyBound ({0} : Finset (ZMod n)).subsetDensity :=
  normAddEnergy_singleton_eq_fractionalEnergyBound 0

/-- Any finset `A` whose underlying set equals an additive subgroup `H : AddSubgroup G` has subset
density `1 / H.index`. -/
theorem subsetDensity_of_coe_eq_addSubgroup {G : Type*} [AddGroup G] [Fintype G]
    {A : Finset G} (H : AddSubgroup G) (hA : (A : Set G) = H) :
    A.subsetDensity = 1 / (H.index : ℝ) := by
  have hcardA : #A = Nat.card H := by
    rw [← Set.ncard_coe_finset A, ← Nat.card_coe_set_eq (A : Set G), hA]; rfl
  have hlag : #A * H.index = Fintype.card G := by
    rw [hcardA, H.card_mul_index, Nat.card_eq_fintype_card]
  have hA_ne : A.Nonempty := ⟨0, mem_coe.mp (hA.symm ▸ H.zero_mem)⟩
  have hA_pos : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_ne.card_pos.ne'
  have hidx_ne : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.index_ne_zero_of_finite
  rw [subsetDensity, ← hlag, Nat.cast_mul]
  field_simp

/-- Any finset `A` whose underlying set equals an additive subgroup `H : AddSubgroup G` achieves
exact equality `A.normAddEnergy = A.subsetDensity ^ 3`. -/
theorem normAddEnergy_of_coe_eq_addSubgroup {G : Type*} [AddGroup G] [Fintype G]
    {A : Finset G} (H : AddSubgroup G) (hA : (A : Set G) = H) :
    A.normAddEnergy = A.subsetDensity ^ 3 := by
  classical
  have hmem : ∀ x, x ∈ A ↔ x ∈ H := fun x ↦ by rw [← mem_coe, hA]; rfl
  have henergy : E[A] = #A ^ 3 := by
    rw [show #A ^ 3 = #((A ×ˢ A) ×ˢ A) by rw [card_product, card_product]; ring]
    refine card_nbij'
      (fun q ↦ ((q.1.1, q.1.2), q.2.1))
      (fun t ↦ ((t.1.1, t.1.2), (t.2, -t.1.2 + (t.1.1 + t.2)))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
      simp only [mem_coe, mem_filter, mem_product] at hq ⊢
      exact ⟨hq.1.1, hq.1.2.1⟩
    · rintro ⟨⟨a₁, a₂⟩, b₁⟩ ht
      simp only [mem_coe, mem_product, mem_filter] at ht ⊢
      have hb₂ : -a₂ + (a₁ + b₁) ∈ A := (hmem _).mpr
        (H.add_mem (H.neg_mem ((hmem a₂).mp ht.1.2))
          (H.add_mem ((hmem a₁).mp ht.1.1) ((hmem b₁).mp ht.2)))
      exact ⟨⟨ht.1, ⟨ht.2, hb₂⟩⟩, by simp⟩
    · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
      simp only [mem_coe, mem_filter, mem_product] at hq
      ext <;> simp [hq.2]
    · rintro ⟨⟨a₁, a₂⟩, b₁⟩ _
      simp
  rw [normAddEnergy_eq_addEnergy_div, subsetDensity, div_pow, henergy, Nat.cast_pow]

/-- Any finset `A` whose underlying set equals an additive subgroup `H : AddSubgroup G` achieves
exact equality `A.normAddEnergy = fractionalEnergyBound A.subsetDensity`. -/
theorem normAddEnergy_eq_fractionalEnergyBound_of_coe_eq_addSubgroup {G : Type*} [AddGroup G]
    [Fintype G] {A : Finset G} (H : AddSubgroup G) (hA : (A : Set G) = H) :
    A.normAddEnergy = fractionalEnergyBound A.subsetDensity := by
  have hidx : 1 ≤ H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
  rw [normAddEnergy_of_coe_eq_addSubgroup H hA, subsetDensity_of_coe_eq_addSubgroup H hA,
    fractionalEnergyBound_eq_cube_of_inv_nat hidx]

/-- For an additive subgroup `H : AddSubgroup G` with decidable membership,
`((H : Set G).toFinset).subsetDensity = 1 / H.index`. -/
@[simp, grind =]
theorem subsetDensity_addSubgroup_toFinset {G : Type*} [AddGroup G] [Fintype G]
    (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    ((H : Set G).toFinset).subsetDensity = 1 / (H.index : ℝ) :=
  subsetDensity_of_coe_eq_addSubgroup H (Set.coe_toFinset _)

/-- For an additive subgroup `H : AddSubgroup G` with decidable membership,
`((H : Set G).toFinset).normAddEnergy = (1 / H.index) ^ 3`. -/
@[simp, grind =]
theorem normAddEnergy_addSubgroup_toFinset {G : Type*} [AddGroup G] [Fintype G]
    (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    ((H : Set G).toFinset).normAddEnergy = (1 / (H.index : ℝ)) ^ 3 := by
  rw [normAddEnergy_of_coe_eq_addSubgroup H (Set.coe_toFinset _),
    subsetDensity_addSubgroup_toFinset]

/-- Every additive subgroup `H : AddSubgroup G` achieves exact equality in
`normAddEnergy_le_fractionalEnergyBound`. -/
theorem normAddEnergy_addSubgroup_toFinset_eq_fractionalEnergyBound {G : Type*} [AddGroup G]
    [Fintype G] (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    ((H : Set G).toFinset).normAddEnergy =
      fractionalEnergyBound ((H : Set G).toFinset).subsetDensity :=
  normAddEnergy_eq_fractionalEnergyBound_of_coe_eq_addSubgroup H (Set.coe_toFinset _)

/-- In `ZMod 3`, the subset `{0, 1}` has density `2 / 3`. -/
theorem subsetDensity_pair_zero_one_zmod_three :
    ({0, 1} : Finset (ZMod 3)).subsetDensity = 2 / 3 := by
  have hcard : #({0, 1} : Finset (ZMod 3)) = 2 := by decide
  rw [subsetDensity, hcard, ZMod.card]
  norm_num

/-- In `ZMod 3`, the subset `{0, 1}` has normalized additive energy `2 / 9`. -/
theorem normAddEnergy_pair_zero_one_zmod_three :
    ({0, 1} : Finset (ZMod 3)).normAddEnergy = 2 / 9 := by
  have he : E[({0, 1} : Finset (ZMod 3))] = 6 := by decide
  rw [normAddEnergy_eq_addEnergy_div, he, ZMod.card]
  norm_num

/-- At density `2 / 3`, `fractionalEnergyBound (2 / 3)` equals `20 / 81`. -/
theorem fractionalEnergyBound_two_thirds :
    fractionalEnergyBound (2 / 3) = 20 / 81 := by
  rw [fractionalEnergyBound_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
  have hinv : (1 : ℝ) / (2 / 3 : ℝ) = 1 + 1 / 2 := by norm_num
  have hfr : Int.fract ((1 : ℝ) + 1 / 2) = 1 / 2 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, 1, by norm_num⟩
  rw [hinv, hfr]
  norm_num

/-- Non-dividing strict-gap benchmark in `ZMod 3`: for `A = {0, 1}`,
`A.normAddEnergy < fractionalEnergyBound A.subsetDensity`. -/
theorem normAddEnergy_lt_fractionalEnergyBound_pair_zero_one_zmod_three :
    ({0, 1} : Finset (ZMod 3)).normAddEnergy <
      fractionalEnergyBound ({0, 1} : Finset (ZMod 3)).subsetDensity := by
  rw [normAddEnergy_pair_zero_one_zmod_three, subsetDensity_pair_zero_one_zmod_three,
    fractionalEnergyBound_two_thirds]
  norm_num

/-- Non-dividing strict-gap benchmark in `ZMod 3`: for `A = {0, 1}`,
`A.normAddEnergy = 2 / 9 < (2 / 3) ^ 3 = A.subsetDensity ^ 3`. -/
theorem normAddEnergy_lt_cube_pair_zero_one_zmod_three :
    ({0, 1} : Finset (ZMod 3)).normAddEnergy <
      ({0, 1} : Finset (ZMod 3)).subsetDensity ^ 3 := by
  rw [normAddEnergy_pair_zero_one_zmod_three, subsetDensity_pair_zero_one_zmod_three]
  norm_num

end TightnessAndWitnesses

end Finset
