module

public import PaperLib.Analysis.StarAlgebra.FordSqrt
public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import Mathlib.Algebra.DualQuaternion

import PaperLib.Algebra.DualNumber.Matrix

/-!
# Dual Unitary Similarity, Symplectic Reality, and the Dual Complex Adjoint Representation

This module develops unitary similarity over star-rings and dual star-rings, the symplectic
reality involution on complex and dual-complex block matrices, the dual complex adjoint
representation of dual-quaternion matrices, and the dual quaternionic trace.

## Main declarations

* `Matrix.IsUnitarySimilar`, `Matrix.IsSimUnitarySimilar`,
  `Matrix.quatDualFst`, `Matrix.quatDualSnd`, `Matrix.quatDualMk`
* `Matrix.mem_unitary_dualNumber_iff`, `Matrix.isSimUnitarySimilar_dualNumber_iff`,
  `Matrix.isUnitarySimilar_dualNumber_iff`, `Matrix.mem_unitary_quatDual_iff`,
  `Matrix.isSimUnitarySimilar_quatDual_iff`, `Matrix.isUnitarySimilar_quatDual_iff`
* `Matrix.symplecticConj`, `Matrix.dualSymplecticConj`, `Matrix.dualQuatToComplex`,
  `Matrix.quatTrace`, `Matrix.dualQuatTrace`

## References

* Cailing Yao, Bingzhe Hou, Xiaoqi Feng, *Unitary similarity for dual complex matrices and dual
  quaternion matrices*, arXiv:2610.30060 (2026) (source licensed under CC BY 4.0).
-/

public section

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix ComplexOrder

namespace Matrix

/-! ### 1. Unitary similarity and simultaneous unitary similarity -/

section UnitarySimilarity
variable {R n ι : Type*} [Fintype n] [DecidableEq n] [Ring R] [StarRing R]

/-- Unitary similarity of square matrices `A, B : Matrix n n R` over a star-ring `R`. -/
def IsUnitarySimilar (A B : Matrix n n R) : Prop :=
  ∃ U ∈ unitary (Matrix n n R), U * A * Uᴴ = B

/-- Defining formula for `Matrix.IsUnitarySimilar`. -/
theorem isUnitarySimilar_def (A B : Matrix n n R) :
    IsUnitarySimilar A B ↔ ∃ U ∈ unitary (Matrix n n R), U * A * Uᴴ = B := Iff.rfl

/-- Simultaneous unitary similarity of families `A, B : ι → Matrix n n R`. -/
def IsSimUnitarySimilar (A B : ι → Matrix n n R) : Prop :=
  ∃ U ∈ unitary (Matrix n n R), ∀ r, U * A r * Uᴴ = B r

/-- Defining formula for `Matrix.IsSimUnitarySimilar`. -/
theorem isSimUnitarySimilar_def (A B : ι → Matrix n n R) :
    IsSimUnitarySimilar A B ↔ ∃ U ∈ unitary (Matrix n n R), ∀ r, U * A r * Uᴴ = B r := Iff.rfl

private theorem mem_unitary_iff_conjTranspose {U : Matrix n n R} :
    U ∈ unitary (Matrix n n R) ↔ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]

private theorem conjTranspose_mem_unitary {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) :
    Uᴴ ∈ unitary (Matrix n n R) := by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU

/-- Simultaneous unitary similarity is reflexive. -/
@[refl] theorem isSimUnitarySimilar_refl (A : ι → Matrix n n R) : IsSimUnitarySimilar A A :=
  ⟨1, one_mem _, fun _ ↦ by simp⟩

/-- Simultaneous unitary similarity is symmetric. -/
@[symm] theorem isSimUnitarySimilar_symm {A B : ι → Matrix n n R} (h : IsSimUnitarySimilar A B) :
    IsSimUnitarySimilar B A := by
  rcases h with ⟨U, hU, hAB⟩; obtain ⟨hU₁, _⟩ := mem_unitary_iff_conjTranspose.mp hU
  refine ⟨Uᴴ, conjTranspose_mem_unitary hU, fun r ↦ ?_⟩
  rw [← hAB r]; simp only [conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul, Matrix.mul_one]

/-- Simultaneous unitary similarity is transitive. -/
@[trans] theorem isSimUnitarySimilar_trans {A B C : ι → Matrix n n R}
    (h₁ : IsSimUnitarySimilar A B) (h₂ : IsSimUnitarySimilar B C) : IsSimUnitarySimilar A C := by
  rcases h₁ with ⟨U, hU, hAB⟩; rcases h₂ with ⟨V, hV, hBC⟩
  exact ⟨V * U, mul_mem hV hU, fun r ↦ by
    rw [← hBC r, ← hAB r]; simp only [conjTranspose_mul, Matrix.mul_assoc]⟩

/-- `Matrix.IsSimUnitarySimilar` is an equivalence relation on `ι → Matrix n n R`. -/
theorem isSimUnitarySimilar_equivalence :
    Equivalence (IsSimUnitarySimilar (R := R) (n := n) (ι := ι)) :=
  ⟨isSimUnitarySimilar_refl, isSimUnitarySimilar_symm, isSimUnitarySimilar_trans⟩

/-- Simultaneous unitary similarity can equivalently be written with `Uᴴ * A r * U = B r`. -/
theorem isSimUnitarySimilar_iff_star_mul_mul {A B : ι → Matrix n n R} :
    IsSimUnitarySimilar A B ↔ ∃ U ∈ unitary (Matrix n n R), ∀ r, Uᴴ * A r * U = B r :=
  ⟨fun ⟨U, hU, h⟩ ↦ ⟨Uᴴ, conjTranspose_mem_unitary hU, fun r ↦ by simpa using h r⟩,
   fun ⟨U, hU, h⟩ ↦ ⟨Uᴴ, conjTranspose_mem_unitary hU, fun r ↦ by simpa using h r⟩⟩

/-- Simultaneous unitary similarity implies pairwise unitary similarity at every index `r`. -/
theorem IsSimUnitarySimilar.apply {A B : ι → Matrix n n R}
    (h : IsSimUnitarySimilar A B) (r : ι) : IsUnitarySimilar (A r) (B r) :=
  let ⟨U, hU, hAB⟩ := h; ⟨U, hU, hAB r⟩

@[simp] theorem isSimUnitarySimilar_unit_iff {A B : Unit → Matrix n n R} :
    IsSimUnitarySimilar A B ↔ IsUnitarySimilar (A ()) (B ()) :=
  ⟨fun h ↦ h.apply (), fun ⟨U, hU, h⟩ ↦ ⟨U, hU, fun _ ↦ h⟩⟩

/-- Unitary similarity is reflexive. -/
@[refl] theorem isUnitarySimilar_refl (A : Matrix n n R) : IsUnitarySimilar A A :=
  (isSimUnitarySimilar_refl (fun _ : Unit ↦ A)).apply ()

/-- Unitary similarity is symmetric. -/
@[symm] theorem isUnitarySimilar_symm {A B : Matrix n n R} (h : IsUnitarySimilar A B) :
    IsUnitarySimilar B A :=
  (isSimUnitarySimilar_symm (A := fun _ : Unit ↦ A) (B := fun _ : Unit ↦ B)
    (isSimUnitarySimilar_unit_iff.mpr h)).apply ()

/-- Unitary similarity is transitive. -/
@[trans] theorem isUnitarySimilar_trans {A B C : Matrix n n R}
    (h₁ : IsUnitarySimilar A B) (h₂ : IsUnitarySimilar B C) : IsUnitarySimilar A C :=
  (isSimUnitarySimilar_trans (A := fun _ : Unit ↦ A) (B := fun _ : Unit ↦ B) (C := fun _ : Unit ↦ C)
    (isSimUnitarySimilar_unit_iff.mpr h₁) (isSimUnitarySimilar_unit_iff.mpr h₂)).apply ()

/-- `Matrix.IsUnitarySimilar` is an equivalence relation on `Matrix n n R`. -/
theorem isUnitarySimilar_equivalence : Equivalence (IsUnitarySimilar (R := R) (n := n)) :=
  ⟨isUnitarySimilar_refl, isUnitarySimilar_symm, isUnitarySimilar_trans⟩

/-- Unitary similarity can equivalently be written with `Uᴴ * A * U = B`. -/
theorem isUnitarySimilar_iff_star_mul_mul {A B : Matrix n n R} :
    IsUnitarySimilar A B ↔ ∃ U ∈ unitary (Matrix n n R), Uᴴ * A * U = B :=
  ⟨fun ⟨U, hU, h⟩ ↦ ⟨Uᴴ, conjTranspose_mem_unitary hU, by simpa using h⟩,
   fun ⟨U, hU, h⟩ ↦ ⟨Uᴴ, conjTranspose_mem_unitary hU, by simpa using h⟩⟩

/-- Unitary similarity preserves Hermiticity. -/
theorem IsUnitarySimilar.isHermitian {A B : Matrix n n R}
    (h : IsUnitarySimilar A B) (hA : A.IsHermitian) : B.IsHermitian := by
  rcases h with ⟨U, _, rfl⟩
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hA.eq, Matrix.mul_assoc]

theorem IsUnitarySimilar.isHermitian_iff {A B : Matrix n n R} (h : IsUnitarySimilar A B) :
    A.IsHermitian ↔ B.IsHermitian := ⟨h.isHermitian, (isUnitarySimilar_symm h).isHermitian⟩

/-- Unitary similarity preserves star-normality. -/
theorem IsUnitarySimilar.isStarNormal {A B : Matrix n n R}
    (h : IsUnitarySimilar A B) [hA : IsStarNormal A] : IsStarNormal B := by
  rcases h with ⟨U, hU, rfl⟩; obtain ⟨hU₁, _⟩ := mem_unitary_iff_conjTranspose.mp hU
  refine ⟨?_⟩; change (U * A * Uᴴ)ᴴ * (U * A * Uᴴ) = (U * A * Uᴴ) * (U * A * Uᴴ)ᴴ
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul, ← Matrix.mul_assoc Aᴴ A,
    show Aᴴ * A = A * Aᴴ from hA.star_comm_self, Matrix.mul_assoc A Aᴴ,
    ← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul]

theorem IsUnitarySimilar.isStarNormal_iff {A B : Matrix n n R} (h : IsUnitarySimilar A B) :
    IsStarNormal A ↔ IsStarNormal B :=
  ⟨fun _ ↦ h.isStarNormal, fun _ ↦ (isUnitarySimilar_symm h).isStarNormal⟩

/-- Unitary similarity preserves matrix powers. -/
theorem IsUnitarySimilar.pow {A B : Matrix n n R} (h : IsUnitarySimilar A B) (k : ℕ) :
    IsUnitarySimilar (A ^ k) (B ^ k) := by
  rcases h with ⟨U, hU, rfl⟩; obtain ⟨hU₁, hU₂⟩ := mem_unitary_iff_conjTranspose.mp hU
  refine ⟨U, hU, ?_⟩
  induction k with
  | zero => simp [hU₂]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul]
end UnitarySimilarity

section UnitarySimilarityComm
variable {R n : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- Over a commutative star-ring, unitarily similar matrices have equal trace. -/
theorem IsUnitarySimilar.trace_eq {A B : Matrix n n R} (h : IsUnitarySimilar A B) :
    A.trace = B.trace := by
  rcases h with ⟨U, hU, rfl⟩; obtain ⟨hU₁, _⟩ := mem_unitary_iff_conjTranspose.mp hU
  rw [Matrix.trace_mul_cycle, hU₁, Matrix.one_mul]
end UnitarySimilarityComm

/-! ### 2. Abstract dual star-ring splitting -/

section DualSplitCore
private structure DualStarSplit (S T : Type*) [Ring S] [StarRing S] [Ring T] [StarRing T] where
  f₀ : S → T
  f₁ : S → T
  build : T → T → S
  f₀_build : ∀ a b, f₀ (build a b) = a
  f₁_build : ∀ a b, f₁ (build a b) = b
  ext : ∀ {x y : S}, f₀ x = f₀ y → f₁ x = f₁ y → x = y
  f₀_one : f₀ 1 = 1
  f₁_one : f₁ 1 = 0
  f₀_mul : ∀ x y, f₀ (x * y) = f₀ x * f₀ y
  f₁_mul : ∀ x y, f₁ (x * y) = f₀ x * f₁ y + f₁ x * f₀ y
  f₀_star : ∀ x, f₀ (star x) = star (f₀ x)
  f₁_star : ∀ x, f₁ (star x) = star (f₁ x)

private theorem DualStarSplit.mem_unitary_iff {S T : Type*} [Ring S] [StarRing S]
    [Ring T] [StarRing T] (d : DualStarSplit S T) (u : S) :
    u ∈ unitary S ↔ d.f₀ u ∈ unitary T ∧ d.f₀ u * star (d.f₁ u) ∈ skewAdjoint T := by
  rw [Unitary.mem_iff, Unitary.mem_iff, skewAdjoint.mem_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hf₁ : star (d.f₀ u) * d.f₀ u = 1 := by
      simpa [d.f₀_mul, d.f₀_star, d.f₀_one] using congrArg d.f₀ h₁
    have hf₂ : d.f₀ u * star (d.f₀ u) = 1 := by
      simpa [d.f₀_mul, d.f₀_star, d.f₀_one] using congrArg d.f₀ h₂
    have hs₂ : d.f₀ u * star (d.f₁ u) + d.f₁ u * star (d.f₀ u) = 0 := by
      simpa [d.f₁_mul, d.f₀_star, d.f₁_star, d.f₁_one] using congrArg d.f₁ h₂
    exact ⟨⟨hf₁, hf₂⟩, by rw [star_mul, star_star]; exact eq_neg_of_add_eq_zero_right hs₂⟩
  · rintro ⟨⟨hf₁, hf₂⟩, hskew⟩
    rw [star_mul, star_star] at hskew
    have hs₂ : d.f₀ u * star (d.f₁ u) + d.f₁ u * star (d.f₀ u) = 0 := by rw [hskew, add_neg_cancel]
    have hs₁ : star (d.f₀ u) * d.f₁ u + star (d.f₁ u) * d.f₀ u = 0 := by
      have hmul := congrArg (fun m ↦ star (d.f₀ u) * m * d.f₀ u) hs₂
      simp only [mul_add, add_mul, mul_zero, zero_mul, mul_assoc] at hmul
      rw [← mul_assoc (star (d.f₀ u)), hf₁, one_mul, mul_one, add_comm] at hmul
      exact hmul
    exact ⟨d.ext (by simpa [d.f₀_mul, d.f₀_star, d.f₀_one] using hf₁)
        (by simpa [d.f₁_mul, d.f₀_star, d.f₁_star, d.f₁_one] using hs₁),
      d.ext (by simpa [d.f₀_mul, d.f₀_star, d.f₀_one] using hf₂)
        (by simpa [d.f₁_mul, d.f₀_star, d.f₁_star, d.f₁_one] using hs₂)⟩

private theorem DualStarSplit.mem_unitary_iff' {S T : Type*} [Ring S] [StarRing S]
    [Ring T] [StarRing T] (d : DualStarSplit S T) (u : S) :
    u ∈ unitary S ↔ d.f₀ u ∈ unitary T ∧ d.f₁ u * star (d.f₀ u) ∈ skewAdjoint T := by
  rw [d.mem_unitary_iff, skewAdjoint.mem_iff, skewAdjoint.mem_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [star_mul, star_mul, star_star, star_star]
  exact ⟨fun h ↦ by rw [← neg_inj, neg_neg, h], fun h ↦ by rw [← neg_inj, neg_neg, h]⟩

private theorem DualStarSplit.mem_unitary_iff_exists {S T : Type*} [Ring S] [StarRing S]
    [Ring T] [StarRing T] (d : DualStarSplit S T) (u : S) :
    u ∈ unitary S ↔ ∃ u₀ ∈ unitary T, ∃ k ∈ skewAdjoint T, u = d.build u₀ (k * u₀) := by
  rw [d.mem_unitary_iff']
  constructor
  · rintro ⟨hu₀, hk⟩
    exact ⟨d.f₀ u, hu₀, d.f₁ u * star (d.f₀ u), hk, d.ext (by rw [d.f₀_build])
      (by rw [d.f₁_build, mul_assoc, (Unitary.mem_iff.mp hu₀).1, mul_one])⟩
  · rintro ⟨u₀, hu₀, k, hk, rfl⟩
    rw [d.f₀_build, d.f₁_build, mul_assoc, (Unitary.mem_iff.mp hu₀).2, mul_one]; exact ⟨hu₀, hk⟩

private theorem DualStarSplit.sim_similar_iff {S T ι : Type*} [Ring S] [StarRing S]
    [Ring T] [StarRing T] (d : DualStarSplit S T) (A B : ι → S) :
    (∃ u ∈ unitary S, ∀ r, u * A r * star u = B r) ↔
      ∃ u₀ ∈ unitary T, (∀ r, u₀ * d.f₀ (A r) * star u₀ = d.f₀ (B r)) ∧
        ∃ x ∈ skewAdjoint T,
          ∀ r, d.f₀ (B r) * x - x * d.f₀ (B r) = d.f₁ (B r) - u₀ * d.f₁ (A r) * star u₀ := by
  constructor
  · rintro ⟨u, hu, hAB⟩
    obtain ⟨u₀, hu₀, k, hk, rfl⟩ := (d.mem_unitary_iff_exists u).mp hu
    have hk_star : star k = -k := skewAdjoint.mem_iff.mp hk
    refine ⟨u₀, hu₀, fun r ↦ ?_, -k, neg_mem hk, fun r ↦ ?_⟩
    · simpa [d.f₀_mul, d.f₀_star, d.f₀_build] using congrArg d.f₀ (hAB r)
    · have hf : u₀ * d.f₀ (A r) * star u₀ = d.f₀ (B r) := by
        simpa [d.f₀_mul, d.f₀_star, d.f₀_build] using congrArg d.f₀ (hAB r)
      have hs := congrArg d.f₁ (hAB r)
      simp only [d.f₁_mul, d.f₀_mul, d.f₀_star, d.f₁_star, d.f₀_build, d.f₁_build,
        star_mul, hk_star, mul_neg] at hs
      rw [mul_neg, neg_mul, sub_neg_eq_add, ← hs, ← hf]; simp only [add_mul, mul_assoc]; abel
  · rintro ⟨u₀, hu₀, hfst, x, hx, hsnd⟩
    let k : T := -x; have hk : k ∈ skewAdjoint T := neg_mem hx
    have hk_star : star k = x := by rw [skewAdjoint.mem_iff.mp hk, neg_neg]
    refine ⟨d.build u₀ (k * u₀), (d.mem_unitary_iff_exists _).mpr ⟨u₀, hu₀, k, hk, rfl⟩,
      fun r ↦ d.ext (by simpa [d.f₀_mul, d.f₀_star, d.f₀_build] using hfst r) ?_⟩
    simp only [d.f₁_mul, d.f₀_mul, d.f₀_star, d.f₁_star, d.f₀_build, d.f₁_build, star_mul, hk_star]
    have h1 : (u₀ * d.f₀ (A r) * star u₀) * x - x * (u₀ * d.f₀ (A r) * star u₀) =
        d.f₁ (B r) - u₀ * d.f₁ (A r) * star u₀ := by rw [hfst r]; exact hsnd r
    have h2 : u₀ * d.f₀ (A r) * (star u₀ * x) +
        (u₀ * d.f₁ (A r) + k * u₀ * d.f₀ (A r)) * star u₀ = u₀ * d.f₁ (A r) * star u₀ +
          ((u₀ * d.f₀ (A r) * star u₀) * x - x * (u₀ * d.f₀ (A r) * star u₀)) := by
      simp only [k, add_mul, neg_mul, mul_assoc]; abel
    rw [h2, h1, add_sub_cancel]
end DualSplitCore

/-! ### 3. Dual unitary matrices and Sylvester similarity over `Matrix n n R[ε]` -/

section DualNumberUnitary
private theorem ext_dual_matrix {R m n : Type*} {A B : Matrix m n R[ε]}
    (hf : A.map fst = B.map fst) (hs : A.map snd = B.map snd) : A = B := by
  ext i j : 2; exacts [congr_fun₂ hf i j, congr_fun₂ hs i j]

private theorem map_fst_one_dual {R n : Type*} [Semiring R] [DecidableEq n] :
    (1 : Matrix n n R[ε]).map fst = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem map_snd_one_dual {R n : Type*} [Semiring R] [DecidableEq n] :
    (1 : Matrix n n R[ε]).map snd = 0 := by ext i j; by_cases h : i = j <;> simp [h]

private theorem map_fst_mul_dual {R l m n : Type*} [Semiring R] [Fintype m]
    (A : Matrix l m R[ε]) (B : Matrix m n R[ε]) : (A * B).map fst = A.map fst * B.map fst := by
  ext i j; simp [Matrix.mul_apply, fst_sum]

private theorem map_snd_mul_dual {R l m n : Type*} [Semiring R] [Fintype m]
    (A : Matrix l m R[ε]) (B : Matrix m n R[ε]) :
    (A * B).map snd = A.map fst * B.map snd + A.map snd * B.map fst := by
  ext i j; simp [Matrix.mul_apply, snd_sum, Finset.sum_add_distrib]

private def dualNumberMatrixSplit {R n : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] : DualStarSplit (Matrix n n R[ε]) (Matrix n n R) where
  f₀ M := M.map fst; f₁ M := M.map snd; build A B := A.map inl + B.map inr
  f₀_build A B := by ext i j; simp
  f₁_build A B := by ext i j; simp
  ext := ext_dual_matrix; f₀_one := map_fst_one_dual; f₁_one := map_snd_one_dual
  f₀_mul := map_fst_mul_dual; f₁_mul := map_snd_mul_dual
  f₀_star M := by rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]; rfl
  f₁_star M := by rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]; rfl

variable {R n ι : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- **Dual unitary characterization over `R[ε]`**. -/
theorem mem_unitary_dualNumber_iff (U : Matrix n n R[ε]) :
    U ∈ unitary (Matrix n n R[ε]) ↔ U.map fst ∈ unitary (Matrix n n R) ∧
      U.map fst * (U.map snd)ᴴ ∈ skewAdjoint (Matrix n n R) := by
  simpa [dualNumberMatrixSplit, Matrix.star_eq_conjTranspose] using
    (dualNumberMatrixSplit (R := R) (n := n)).mem_unitary_iff U

/-- Equivalent dual unitary criterion using `U.map snd * (U.map fst)ᴴ ∈ skewAdjoint`. -/
theorem mem_unitary_dualNumber_iff' (U : Matrix n n R[ε]) :
    U ∈ unitary (Matrix n n R[ε]) ↔ U.map fst ∈ unitary (Matrix n n R) ∧
      U.map snd * (U.map fst)ᴴ ∈ skewAdjoint (Matrix n n R) := by
  simpa [dualNumberMatrixSplit, Matrix.star_eq_conjTranspose] using
    (dualNumberMatrixSplit (R := R) (n := n)).mem_unitary_iff' U

/-- Multiplicative skew-Hermitian parametrization of dual unitary matrices over `R[ε]`. -/
theorem mem_unitary_dualNumber_iff_exists_skewAdjoint (U : Matrix n n R[ε]) :
    U ∈ unitary (Matrix n n R[ε]) ↔
      ∃ U₀ ∈ unitary (Matrix n n R), ∃ K ∈ skewAdjoint (Matrix n n R),
        U = (1 + K.map inr) * U₀.map inl := by
  rw [(dualNumberMatrixSplit (R := R) (n := n)).mem_unitary_iff_exists U]
  refine exists_congr fun U₀ ↦ and_congr_right fun _ ↦
    exists_congr fun K ↦ and_congr_right fun _ ↦ ?_
  change U = U₀.map inl + (K * U₀).map inr ↔ _
  rw [Matrix.add_mul, Matrix.one_mul, map_inr_mul_map_inl]

/-- **Sylvester characterization of simultaneous dual unitary similarity over `R[ε]`**. -/
theorem isSimUnitarySimilar_dualNumber_iff (A B : ι → Matrix n n R[ε]) :
    IsSimUnitarySimilar A B ↔
      ∃ U₀ ∈ unitary (Matrix n n R), (∀ r, U₀ * (A r).map fst * U₀ᴴ = (B r).map fst) ∧
        ∃ X ∈ skewAdjoint (Matrix n n R), ∀ r, (B r).map fst * X - X * (B r).map fst =
          (B r).map snd - U₀ * (A r).map snd * U₀ᴴ := by
  simpa [IsSimUnitarySimilar, dualNumberMatrixSplit, Matrix.star_eq_conjTranspose] using
    (dualNumberMatrixSplit (R := R) (n := n)).sim_similar_iff A B

/-- **Sylvester characterization of single-matrix dual unitary similarity over `R[ε]`**. -/
theorem isUnitarySimilar_dualNumber_iff (A B : Matrix n n R[ε]) :
    IsUnitarySimilar A B ↔
      ∃ U₀ ∈ unitary (Matrix n n R), U₀ * A.map fst * U₀ᴴ = B.map fst ∧
        ∃ X ∈ skewAdjoint (Matrix n n R), B.map fst * X - X * B.map fst =
          B.map snd - U₀ * A.map snd * U₀ᴴ := by
  simpa [isSimUnitarySimilar_unit_iff] using
    isSimUnitarySimilar_dualNumber_iff (fun _ : Unit ↦ A) (fun _ : Unit ↦ B)
end DualNumberUnitary

/-! ### 4. Dual-quaternion matrix components and unitary similarity -/

section QuatDualComponents
variable {R l m n : Type*} [CommRing R]

/-- Primal quaternionic matrix part of `M : Matrix m n ℍ[R[ε]]`. -/
def quatDualFst (M : Matrix m n ℍ[R[ε]]) : Matrix m n ℍ[R] :=
  M.map fun q ↦ (Quaternion.dualNumberEquiv q).fst

/-- Defining formula for `Matrix.quatDualFst`. -/
theorem quatDualFst_def (M : Matrix m n ℍ[R[ε]]) :
    quatDualFst M = M.map fun q ↦ (Quaternion.dualNumberEquiv q).fst := by rfl

/-- Dual (infinitesimal) quaternionic matrix part of `M : Matrix m n ℍ[R[ε]]`. -/
def quatDualSnd (M : Matrix m n ℍ[R[ε]]) : Matrix m n ℍ[R] :=
  M.map fun q ↦ (Quaternion.dualNumberEquiv q).snd

/-- Defining formula for `Matrix.quatDualSnd`. -/
theorem quatDualSnd_def (M : Matrix m n ℍ[R[ε]]) :
    quatDualSnd M = M.map fun q ↦ (Quaternion.dualNumberEquiv q).snd := by rfl

/-- Assemble a dual-quaternion matrix `A + ε B : Matrix m n ℍ[R[ε]]` from primal and dual parts. -/
def quatDualMk (A B : Matrix m n ℍ[R]) : Matrix m n ℍ[R[ε]] :=
  Matrix.of fun i j ↦ Quaternion.dualNumberEquiv.symm (A i j, B i j)

/-- Defining formula for `Matrix.quatDualMk`. -/
theorem quatDualMk_def (A B : Matrix m n ℍ[R]) :
    quatDualMk A B = Matrix.of fun i j ↦ Quaternion.dualNumberEquiv.symm (A i j, B i j) := by rfl

@[simp, grind =] theorem quatDualFst_apply (M : Matrix m n ℍ[R[ε]]) (i : m) (j : n) :
    quatDualFst M i j = (Quaternion.dualNumberEquiv (M i j)).fst := by rfl

@[simp, grind =] theorem quatDualSnd_apply (M : Matrix m n ℍ[R[ε]]) (i : m) (j : n) :
    quatDualSnd M i j = (Quaternion.dualNumberEquiv (M i j)).snd := by rfl

@[simp, grind =] theorem quatDualMk_apply (A B : Matrix m n ℍ[R]) (i : m) (j : n) :
    quatDualMk A B i j = Quaternion.dualNumberEquiv.symm (A i j, B i j) := by rfl

@[simp, grind =] theorem quatDualFst_quatDualMk (A B : Matrix m n ℍ[R]) :
    quatDualFst (quatDualMk A B) = A := Matrix.ext fun i j ↦
  congrArg TrivSqZeroExt.fst (Quaternion.dualNumberEquiv.apply_symm_apply (A i j, B i j))

@[simp, grind =] theorem quatDualSnd_quatDualMk (A B : Matrix m n ℍ[R]) :
    quatDualSnd (quatDualMk A B) = B := Matrix.ext fun i j ↦
  congrArg TrivSqZeroExt.snd (Quaternion.dualNumberEquiv.apply_symm_apply (A i j, B i j))

@[simp, grind =] theorem quatDualMk_quatDualFst_quatDualSnd (M : Matrix m n ℍ[R[ε]]) :
    quatDualMk (quatDualFst M) (quatDualSnd M) = M :=
  Matrix.ext fun i j ↦ Quaternion.dualNumberEquiv.symm_apply_apply (M i j)

/-- Extensionality for dual-quaternion matrices via primal and dual parts. -/
theorem ext_quatDual {A B : Matrix m n ℍ[R[ε]]}
    (hf : quatDualFst A = quatDualFst B) (hs : quatDualSnd A = quatDualSnd B) : A = B := by
  rw [← quatDualMk_quatDualFst_quatDualSnd A, ← quatDualMk_quatDualFst_quatDualSnd B, hf, hs]

@[simp, grind =] theorem quatDualMk_inj {A₁ B₁ A₂ B₂ : Matrix m n ℍ[R]} :
    quatDualMk A₁ B₁ = quatDualMk A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg quatDualFst h, by simpa using congrArg quatDualSnd h⟩,
   fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

@[simp, grind =] theorem quatDualFst_zero :
    quatDualFst (0 : Matrix m n ℍ[R[ε]]) = 0 := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem quatDualSnd_zero :
    quatDualSnd (0 : Matrix m n ℍ[R[ε]]) = 0 := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem quatDualMk_zero :
    quatDualMk (0 : Matrix m n ℍ[R]) 0 = 0 := ext_quatDual (by simp) (by simp)

@[simp, grind =] theorem quatDualFst_one [DecidableEq n] :
    quatDualFst (1 : Matrix n n ℍ[R[ε]]) = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp, grind =] theorem quatDualSnd_one [DecidableEq n] :
    quatDualSnd (1 : Matrix n n ℍ[R[ε]]) = 0 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]

@[simp, grind =] theorem quatDualMk_one_zero [DecidableEq n] :
    quatDualMk (1 : Matrix n n ℍ[R]) 0 = 1 := ext_quatDual (by simp) (by simp)

@[simp, grind =] theorem quatDualFst_add (A B : Matrix m n ℍ[R[ε]]) :
    quatDualFst (A + B) = quatDualFst A + quatDualFst B := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem quatDualSnd_add (A B : Matrix m n ℍ[R[ε]]) :
    quatDualSnd (A + B) = quatDualSnd A + quatDualSnd B := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem quatDualMk_add (A₁ B₁ A₂ B₂ : Matrix m n ℍ[R]) :
    quatDualMk A₁ B₁ + quatDualMk A₂ B₂ = quatDualMk (A₁ + A₂) (B₁ + B₂) :=
  ext_quatDual (by simp) (by simp)

@[simp, grind =] theorem quatDualFst_sub (A B : Matrix m n ℍ[R[ε]]) :
    quatDualFst (A - B) = quatDualFst A - quatDualFst B := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem quatDualSnd_sub (A B : Matrix m n ℍ[R[ε]]) :
    quatDualSnd (A - B) = quatDualSnd A - quatDualSnd B := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem quatDualMk_sub (A₁ B₁ A₂ B₂ : Matrix m n ℍ[R]) :
    quatDualMk A₁ B₁ - quatDualMk A₂ B₂ = quatDualMk (A₁ - A₂) (B₁ - B₂) :=
  ext_quatDual (by simp) (by simp)

@[simp, grind =] theorem quatDualFst_neg (A : Matrix m n ℍ[R[ε]]) :
    quatDualFst (-A) = -quatDualFst A := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem quatDualSnd_neg (A : Matrix m n ℍ[R[ε]]) :
    quatDualSnd (-A) = -quatDualSnd A := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem quatDualMk_neg (A B : Matrix m n ℍ[R]) :
    -quatDualMk A B = quatDualMk (-A) (-B) := ext_quatDual (by simp) (by simp)

@[simp, grind =] theorem quatDualFst_smul_base (r : R) (A : Matrix m n ℍ[R[ε]]) :
    quatDualFst (r • A) = r • quatDualFst A := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem quatDualSnd_smul_base (r : R) (A : Matrix m n ℍ[R[ε]]) :
    quatDualSnd (r • A) = r • quatDualSnd A := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem quatDualFst_smul_dual (c : R[ε]) (A : Matrix m n ℍ[R[ε]]) :
    quatDualFst (c • A) = c.fst • quatDualFst A := Matrix.ext fun _ _ ↦ by ext <;> simp

@[simp, grind =] theorem quatDualSnd_smul_dual (c : R[ε]) (A : Matrix m n ℍ[R[ε]]) :
    quatDualSnd (c • A) = c.fst • quatDualSnd A + c.snd • quatDualFst A :=
  Matrix.ext fun _ _ ↦ by ext <;> simp [add_comm]

@[simp, grind =] theorem quatDualFst_transpose (A : Matrix m n ℍ[R[ε]]) :
    quatDualFst Aᵀ = (quatDualFst A)ᵀ := by rfl

@[simp, grind =] theorem quatDualSnd_transpose (A : Matrix m n ℍ[R[ε]]) :
    quatDualSnd Aᵀ = (quatDualSnd A)ᵀ := by rfl

@[simp, grind =] theorem quatDualFst_map_star (A : Matrix m n ℍ[R[ε]]) :
    quatDualFst (A.map star) = (quatDualFst A).map star := Matrix.ext fun _ _ ↦ by ext <;> simp

@[simp, grind =] theorem quatDualSnd_map_star (A : Matrix m n ℍ[R[ε]]) :
    quatDualSnd (A.map star) = (quatDualSnd A).map star := Matrix.ext fun _ _ ↦ by ext <;> simp

@[simp, grind =] theorem quatDualFst_conjTranspose (A : Matrix m n ℍ[R[ε]]) :
    quatDualFst Aᴴ = (quatDualFst A)ᴴ := Matrix.ext fun _ _ ↦ by ext <;> simp [conjTranspose_apply]

@[simp, grind =] theorem quatDualSnd_conjTranspose (A : Matrix m n ℍ[R[ε]]) :
    quatDualSnd Aᴴ = (quatDualSnd A)ᴴ := Matrix.ext fun _ _ ↦ by ext <;> simp [conjTranspose_apply]

@[simp, grind =] theorem quatDualMk_conjTranspose (A B : Matrix m n ℍ[R]) :
    (quatDualMk A B)ᴴ = quatDualMk Aᴴ Bᴴ := ext_quatDual (by simp) (by simp)

@[simp, grind =] theorem quatDualFst_mul [Fintype m] (A : Matrix l m ℍ[R[ε]])
    (B : Matrix m n ℍ[R[ε]]) : quatDualFst (A * B) = quatDualFst A * quatDualFst B :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, map_sum, fst_sum]

@[simp, grind =] theorem quatDualSnd_mul [Fintype m] (A : Matrix l m ℍ[R[ε]])
    (B : Matrix m n ℍ[R[ε]]) :
    quatDualSnd (A * B) = quatDualFst A * quatDualSnd B + quatDualSnd A * quatDualFst B :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, map_sum, snd_sum, Finset.sum_add_distrib]

@[simp, grind =] theorem quatDualMk_mul [Fintype m] (A₁ B₁ : Matrix l m ℍ[R])
    (A₂ B₂ : Matrix m n ℍ[R]) :
    quatDualMk A₁ B₁ * quatDualMk A₂ B₂ = quatDualMk (A₁ * A₂) (A₁ * B₂ + B₁ * A₂) :=
  ext_quatDual (by simp) (by simp)
end QuatDualComponents

section QuatDualUnitary
private def quatDualMatrixSplit {R n : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    DualStarSplit (Matrix n n ℍ[R[ε]]) (Matrix n n ℍ[R]) where
  f₀ := quatDualFst; f₁ := quatDualSnd; build := quatDualMk
  f₀_build := quatDualFst_quatDualMk; f₁_build := quatDualSnd_quatDualMk; ext := ext_quatDual
  f₀_one := quatDualFst_one; f₁_one := quatDualSnd_one
  f₀_mul := quatDualFst_mul; f₁_mul := quatDualSnd_mul
  f₀_star M := by simp [Matrix.star_eq_conjTranspose]
  f₁_star M := by simp [Matrix.star_eq_conjTranspose]

variable {R n ι : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **Dual quaternionic unitary characterization** over `ℍ[R[ε]]`. -/
theorem mem_unitary_quatDual_iff (U : Matrix n n ℍ[R[ε]]) :
    U ∈ unitary (Matrix n n ℍ[R[ε]]) ↔ quatDualFst U ∈ unitary (Matrix n n ℍ[R]) ∧
      quatDualFst U * (quatDualSnd U)ᴴ ∈ skewAdjoint (Matrix n n ℍ[R]) := by
  simpa [quatDualMatrixSplit, Matrix.star_eq_conjTranspose] using
    (quatDualMatrixSplit (R := R) (n := n)).mem_unitary_iff U

/-- Equivalent dual quaternionic unitary criterion using `quatDualSnd U * (quatDualFst U)ᴴ`. -/
theorem mem_unitary_quatDual_iff' (U : Matrix n n ℍ[R[ε]]) :
    U ∈ unitary (Matrix n n ℍ[R[ε]]) ↔ quatDualFst U ∈ unitary (Matrix n n ℍ[R]) ∧
      quatDualSnd U * (quatDualFst U)ᴴ ∈ skewAdjoint (Matrix n n ℍ[R]) := by
  simpa [quatDualMatrixSplit, Matrix.star_eq_conjTranspose] using
    (quatDualMatrixSplit (R := R) (n := n)).mem_unitary_iff' U

/-- Skew-Hermitian parametrization of dual quaternionic unitary matrices. -/
theorem mem_unitary_quatDual_iff_exists_skewAdjoint (U : Matrix n n ℍ[R[ε]]) :
    U ∈ unitary (Matrix n n ℍ[R[ε]]) ↔
      ∃ U₀ ∈ unitary (Matrix n n ℍ[R]), ∃ K ∈ skewAdjoint (Matrix n n ℍ[R]),
        U = quatDualMk U₀ (K * U₀) :=
  (quatDualMatrixSplit (R := R) (n := n)).mem_unitary_iff_exists U

/-- **Sylvester characterization of simultaneous dual quaternionic unitary similarity**. -/
theorem isSimUnitarySimilar_quatDual_iff (A B : ι → Matrix n n ℍ[R[ε]]) :
    IsSimUnitarySimilar A B ↔
      ∃ U₀ ∈ unitary (Matrix n n ℍ[R]), (∀ r, U₀ * quatDualFst (A r) * U₀ᴴ = quatDualFst (B r)) ∧
        ∃ X ∈ skewAdjoint (Matrix n n ℍ[R]), ∀ r, quatDualFst (B r) * X - X * quatDualFst (B r) =
          quatDualSnd (B r) - U₀ * quatDualSnd (A r) * U₀ᴴ := by
  simpa [IsSimUnitarySimilar, quatDualMatrixSplit, Matrix.star_eq_conjTranspose] using
    (quatDualMatrixSplit (R := R) (n := n)).sim_similar_iff A B

/-- **Sylvester characterization of single-matrix dual quaternionic unitary similarity**. -/
theorem isUnitarySimilar_quatDual_iff (A B : Matrix n n ℍ[R[ε]]) :
    IsUnitarySimilar A B ↔
      ∃ U₀ ∈ unitary (Matrix n n ℍ[R]), U₀ * quatDualFst A * U₀ᴴ = quatDualFst B ∧
        ∃ X ∈ skewAdjoint (Matrix n n ℍ[R]), quatDualFst B * X - X * quatDualFst B =
          quatDualSnd B - U₀ * quatDualSnd A * U₀ᴴ := by
  simpa [isSimUnitarySimilar_unit_iff] using
    isSimUnitarySimilar_quatDual_iff (fun _ : Unit ↦ A) (fun _ : Unit ↦ B)
end QuatDualUnitary

/-! ### 5. Symplectic reality involutions on complex and dual-complex block matrices -/

section SymplecticConj
variable {m n p : Type*}

/-- Symplectic reality involution $\Theta(X) = J_m \overline{X} J_n^{-1}$ on complex blocks. -/
def symplecticConj (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) : Matrix (m ⊕ m) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (X.toBlocks₂₂.map star) (-(X.toBlocks₂₁.map star))
    (-(X.toBlocks₁₂.map star)) (X.toBlocks₁₁.map star)

/-- Defining block formula for `Matrix.symplecticConj`. -/
theorem symplecticConj_def (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    symplecticConj X = Matrix.fromBlocks (X.toBlocks₂₂.map star) (-(X.toBlocks₂₁.map star))
      (-(X.toBlocks₁₂.map star)) (X.toBlocks₁₁.map star) := by rfl

@[simp, grind =] theorem symplecticConj_inl_inl (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) (i : m) (j : n) :
    symplecticConj X (Sum.inl i) (Sum.inl j) = star (X (Sum.inr i) (Sum.inr j)) := by rfl

@[simp, grind =] theorem symplecticConj_inl_inr (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) (i : m) (j : n) :
    symplecticConj X (Sum.inl i) (Sum.inr j) = -star (X (Sum.inr i) (Sum.inl j)) := by rfl

@[simp, grind =] theorem symplecticConj_inr_inl (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) (i : m) (j : n) :
    symplecticConj X (Sum.inr i) (Sum.inl j) = -star (X (Sum.inl i) (Sum.inr j)) := by rfl

@[simp, grind =] theorem symplecticConj_inr_inr (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) (i : m) (j : n) :
    symplecticConj X (Sum.inr i) (Sum.inr j) = star (X (Sum.inl i) (Sum.inl j)) := by rfl

@[simp, grind =] theorem symplecticConj_zero :
    symplecticConj (0 : Matrix (m ⊕ m) (n ⊕ n) ℂ) = 0 := by
  ext r s; rcases r with _ | _ <;> rcases s with _ | _ <;> simp

@[simp, grind =] theorem symplecticConj_one [DecidableEq n] :
    symplecticConj (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) = 1 := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> by_cases h : i = j <;>
    simp [Matrix.one_apply, h]

@[simp, grind =] theorem symplecticConj_add (X Y : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    symplecticConj (X + Y) = symplecticConj X + symplecticConj Y := by
  ext r s; rcases r with _ | _ <;> rcases s with _ | _ <;> simp [add_comm]

@[simp, grind =] theorem symplecticConj_sub (X Y : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    symplecticConj (X - Y) = symplecticConj X - symplecticConj Y := by
  ext r s; rcases r with _ | _ <;> rcases s with _ | _ <;> simp [sub_eq_add_neg, add_comm]

@[simp, grind =] theorem symplecticConj_neg (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    symplecticConj (-X) = -symplecticConj X := by
  ext r s; rcases r with _ | _ <;> rcases s with _ | _ <;> simp

@[simp, grind =] theorem symplecticConj_smul_real (r : ℝ) (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    symplecticConj (r • X) = r • symplecticConj X := by
  ext a b; rcases a with _ | _ <;> rcases b with _ | _ <;> simp

@[simp, grind =] theorem symplecticConj_smul (z : ℂ) (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    symplecticConj (z • X) = star z • symplecticConj X := by
  ext a b; rcases a with _ | _ <;> rcases b with _ | _ <;> simp

@[simp, grind =] theorem symplecticConj_conjTranspose (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    symplecticConj Xᴴ = (symplecticConj X)ᴴ := by
  ext r s; rcases r with _ | _ <;> rcases s with _ | _ <;> simp [conjTranspose_apply]

@[simp, grind =] theorem symplecticConj_mul [Fintype n]
    (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) (Y : Matrix (n ⊕ n) (p ⊕ p) ℂ) :
    symplecticConj (X * Y) = symplecticConj X * symplecticConj Y := by
  ext r s; rcases r with _ | _ <;> rcases s with _ | _ <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, star_sum, add_comm, mul_comm]

@[simp, grind =] theorem symplecticConj_symplecticConj (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    symplecticConj (symplecticConj X) = X := by
  ext r s; rcases r with _ | _ <;> rcases s with _ | _ <;> simp

@[simp, grind =] theorem symplecticConj_quatToComplex (Q : Matrix m n ℍ[ℝ]) :
    symplecticConj (quatToComplex Q) = quatToComplex Q := by
  ext r s; rcases r with _ | _ <;> rcases s with _ | _ <;> simp

/-- Matrix-conjugation formula $\Theta(X) = J_m \overline{X} J_n^{-1}$. -/
theorem symplecticConj_eq_J_mul_map_star_mul_J_inv
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    symplecticConj X = Matrix.J m ℂ * X.map star * (Matrix.J n ℂ)⁻¹ := by
  rw [Matrix.J_inv]; conv_rhs => rw [← Matrix.fromBlocks_toBlocks X]
  simp [symplecticConj_def, Matrix.J, Matrix.fromBlocks_map, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_multiply]

/-- Sign-invariance: $\Theta(X) = (-J_m) \overline{X} (-J_n)^{-1}$. -/
theorem symplecticConj_eq_neg_J_mul_map_star_mul_neg_J_inv
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (X : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    symplecticConj X = (-Matrix.J m ℂ) * X.map star * (-Matrix.J n ℂ)⁻¹ := by
  have hneg_inv : (-Matrix.J n ℂ)⁻¹ = -(Matrix.J n ℂ)⁻¹ := by
    rw [Matrix.J_inv, neg_neg]
    exact Matrix.inv_eq_right_inv (by rw [Matrix.neg_mul, Matrix.J_squared, neg_neg])
  rw [hneg_inv, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    symplecticConj_eq_J_mul_map_star_mul_J_inv]

/-- Fixed-point characterization: `symplecticConj X = X ↔ X ∈ Set.range quatToComplex`. -/
theorem symplecticConj_eq_self_iff_mem_range_quatToComplex {X : Matrix (m ⊕ m) (n ⊕ n) ℂ} :
    symplecticConj X = X ↔ X ∈ Set.range (quatToComplex (m := m) (n := n)) := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, hQ⟩ ↦ hQ ▸ symplecticConj_quatToComplex Q⟩
  refine ⟨Matrix.of fun i j ↦ Quaternion.ofComplex (X (Sum.inl i) (Sum.inl j)) +
    Quaternion.ofComplex (X (Sum.inl i) (Sum.inr j)) * ⟨0, 0, 1, 0⟩, ?_⟩
  ext r s; rcases r with i | i <;> rcases s with j | j
  · simp
  · simp
  · simpa using congr_fun₂ h (Sum.inr i) (Sum.inl j)
  · simpa using congr_fun₂ h (Sum.inr i) (Sum.inr j)

/-- The trace of `symplecticConj X` is `star X.trace`. -/
@[simp, grind =] theorem trace_symplecticConj [Fintype n] (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    (symplecticConj X).trace = star X.trace := by
  rw [Matrix.trace, Matrix.trace, Fintype.sum_sum_type, Fintype.sum_sum_type, star_add,
    star_sum, star_sum, add_comm]; simp

/-- The determinant of `symplecticConj X` is `star X.det`. -/
@[simp, grind =] theorem det_symplecticConj [Fintype n] [DecidableEq n]
    (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) : (symplecticConj X).det = star X.det := by
  rw [symplecticConj_eq_J_mul_map_star_mul_J_inv, Matrix.det_mul, Matrix.det_mul,
    Matrix.J_inv, Matrix.det_neg]
  have heven : (-1 : ℂ) ^ Fintype.card (n ⊕ n) = 1 := by
    rw [Fintype.card_sum, ← two_mul, pow_mul]; norm_num
  rw [heven, one_mul, mul_right_comm, Matrix.J_det_mul_J_det, one_mul]
  exact (RingHom.map_det (starRingEnd ℂ) X).symm

/-- `Matrix.symplecticConj` preserves the complex unitary group. -/
theorem symplecticConj_mem_unitaryGroup [Fintype n] [DecidableEq n]
    {X : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hX : X ∈ Matrix.unitaryGroup (n ⊕ n) ℂ) :
    symplecticConj X ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hX ⊢
  rw [← symplecticConj_conjTranspose, ← symplecticConj_mul, hX, symplecticConj_one]

@[simp] theorem symplecticConj_mem_unitaryGroup_iff [Fintype n] [DecidableEq n]
    {X : Matrix (n ⊕ n) (n ⊕ n) ℂ} :
    symplecticConj X ∈ Matrix.unitaryGroup (n ⊕ n) ℂ ↔ X ∈ Matrix.unitaryGroup (n ⊕ n) ℂ :=
  ⟨fun h ↦ by simpa using symplecticConj_mem_unitaryGroup h, symplecticConj_mem_unitaryGroup⟩

/-- `Matrix.symplecticConj` preserves skew-Hermitian complex matrices. -/
theorem symplecticConj_mem_skewAdjoint {X : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hX : X ∈ skewAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℂ)) :
    symplecticConj X ∈ skewAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose] at hX ⊢
  rw [← symplecticConj_conjTranspose, hX, symplecticConj_neg]

@[simp] theorem symplecticConj_mem_skewAdjoint_iff {X : Matrix (n ⊕ n) (n ⊕ n) ℂ} :
    symplecticConj X ∈ skewAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℂ) ↔
      X ∈ skewAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℂ) :=
  ⟨fun h ↦ by simpa using symplecticConj_mem_skewAdjoint h, symplecticConj_mem_skewAdjoint⟩

/-- `Matrix.symplecticConj` preserves positive definiteness on finite complex block matrices. -/
theorem symplecticConj_posDef [Finite n] {X : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hX : X.PosDef) : (symplecticConj X).PosDef := by
  have := Fintype.ofFinite n; classical
  have hstar_eq_transpose : X.map star = Xᵀ := by
    ext r s; simpa [conjTranspose_apply] using congr_fun₂ hX.isHermitian.eq s r
  have hJ_conj : (Matrix.J n ℂ)ᴴ = (Matrix.J n ℂ)⁻¹ := by
    rw [Matrix.J_inv]; ext r s
    rcases r with i | i <;> rcases s with j | j <;> by_cases h : i = j <;>
      simp [Matrix.J, conjTranspose_apply, h, eq_comm]
  have hJ_vecMul : Function.Injective (Matrix.J n ℂ).vecMul := fun v w hvw ↦ by
    have h1 := congrArg (· ᵥ* Matrix.J n ℂ) hvw
    simpa [Matrix.vecMul_vecMul, Matrix.J_squared, Matrix.vecMul_neg, Matrix.vecMul_one] using h1
  rw [symplecticConj_eq_J_mul_map_star_mul_J_inv, hstar_eq_transpose, ← hJ_conj]
  exact hX.transpose.mul_mul_conjTranspose_same hJ_vecMul

@[simp] theorem symplecticConj_posDef_iff [Finite n] {X : Matrix (n ⊕ n) (n ⊕ n) ℂ} :
    (symplecticConj X).PosDef ↔ X.PosDef :=
  ⟨fun h ↦ by simpa using symplecticConj_posDef h, symplecticConj_posDef⟩

/-- `Matrix.symplecticConj` preserves the real Hilbert–Schmidt inner product. -/
theorem re_trace_conjTranspose_symplecticConj_mul [Fintype m] [Fintype n]
    (X Y : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    ((symplecticConj X)ᴴ * symplecticConj Y).trace.re = (Xᴴ * Y).trace.re := by
  rw [← symplecticConj_conjTranspose, ← symplecticConj_mul, trace_symplecticConj]; simp

/-- Dual-complex symplectic reality involution on `Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]`. -/
def dualSymplecticConj (X : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε] :=
  Matrix.fromBlocks (X.toBlocks₂₂.map star) (-(X.toBlocks₂₁.map star))
    (-(X.toBlocks₁₂.map star)) (X.toBlocks₁₁.map star)

/-- Defining block formula for `Matrix.dualSymplecticConj`. -/
theorem dualSymplecticConj_def (X : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) :
    dualSymplecticConj X = Matrix.fromBlocks (X.toBlocks₂₂.map star) (-(X.toBlocks₂₁.map star))
      (-(X.toBlocks₁₂.map star)) (X.toBlocks₁₁.map star) := by rfl

@[simp, grind =] theorem map_fst_dualSymplecticConj (X : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) :
    (dualSymplecticConj X).map fst = symplecticConj (X.map fst) := by
  ext r s; rcases r with _ | _ <;> rcases s with _ | _ <;> rfl

@[simp, grind =] theorem map_snd_dualSymplecticConj (X : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) :
    (dualSymplecticConj X).map snd = symplecticConj (X.map snd) := by
  ext r s; rcases r with _ | _ <;> rcases s with _ | _ <;> rfl

@[simp, grind =] theorem dualSymplecticConj_zero :
    dualSymplecticConj (0 : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) = 0 := by
  ext r s : 2 <;> rcases r with _ | _ <;> rcases s with _ | _ <;>
    simp [dualSymplecticConj, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

@[simp, grind =] theorem dualSymplecticConj_one [DecidableEq n] :
    dualSymplecticConj (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ[ε]) = 1 :=
  ext_dual_matrix (by simp [map_fst_one_dual]) (by simp [map_snd_one_dual])

@[simp, grind =] theorem dualSymplecticConj_add (X Y : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) :
    dualSymplecticConj (X + Y) = dualSymplecticConj X + dualSymplecticConj Y := by
  ext r s : 2 <;> rcases r with _ | _ <;> rcases s with _ | _ <;>
    simp [dualSymplecticConj, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, add_comm]

@[simp, grind =] theorem dualSymplecticConj_sub (X Y : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) :
    dualSymplecticConj (X - Y) = dualSymplecticConj X - dualSymplecticConj Y := by
  ext r s : 2 <;> rcases r with _ | _ <;> rcases s with _ | _ <;>
    simp [dualSymplecticConj, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, sub_eq_add_neg, add_comm]

@[simp, grind =] theorem dualSymplecticConj_neg (X : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) :
    dualSymplecticConj (-X) = -dualSymplecticConj X := by
  ext r s : 2 <;> rcases r with _ | _ <;> rcases s with _ | _ <;>
    simp [dualSymplecticConj, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

@[simp, grind =] theorem dualSymplecticConj_conjTranspose (X : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) :
    dualSymplecticConj Xᴴ = (dualSymplecticConj X)ᴴ := by
  ext r s : 2 <;> rcases r with _ | _ <;> rcases s with _ | _ <;>
    simp [dualSymplecticConj, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, conjTranspose_apply]

@[simp, grind =] theorem dualSymplecticConj_mul [Fintype n]
    (X : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) (Y : Matrix (n ⊕ n) (p ⊕ p) ℂ[ε]) :
    dualSymplecticConj (X * Y) = dualSymplecticConj X * dualSymplecticConj Y :=
  ext_dual_matrix (by simp [map_fst_mul_dual]) (by simp [map_snd_mul_dual])

@[simp, grind =] theorem dualSymplecticConj_dualSymplecticConj (X : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]) :
    dualSymplecticConj (dualSymplecticConj X) = X := ext_dual_matrix (by simp) (by simp)

@[simp, grind =] theorem trace_dualSymplecticConj [Fintype n] (X : Matrix (n ⊕ n) (n ⊕ n) ℂ[ε]) :
    (dualSymplecticConj X).trace = star X.trace := by ext <;> simp
end SymplecticConj

/-! ### 6. Dual complex adjoint representation and dual quaternionic trace -/

section DualQuatToComplex
variable {m n p : Type*}

/-- Dual complex adjoint representation $\chi_{\mathrm{D}}(A_0 + \varepsilon A_1) =
\chi(A_0) + \varepsilon \chi(A_1)$ on `Matrix m n ℍ[ℝ[ε]]`. -/
def dualQuatToComplex (A : Matrix m n ℍ[ℝ[ε]]) : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε] :=
  (quatToComplex (quatDualFst A)).map inl + (quatToComplex (quatDualSnd A)).map inr

/-- Defining formula for `Matrix.dualQuatToComplex`. -/
theorem dualQuatToComplex_def (A : Matrix m n ℍ[ℝ[ε]]) :
    dualQuatToComplex A =
      (quatToComplex (quatDualFst A)).map inl + (quatToComplex (quatDualSnd A)).map inr := by rfl

@[simp, grind =] theorem map_fst_dualQuatToComplex (A : Matrix m n ℍ[ℝ[ε]]) :
    (dualQuatToComplex A).map fst = quatToComplex (quatDualFst A) := by
  ext r s; simp [dualQuatToComplex]

@[simp, grind =] theorem map_snd_dualQuatToComplex (A : Matrix m n ℍ[ℝ[ε]]) :
    (dualQuatToComplex A).map snd = quatToComplex (quatDualSnd A) := by
  ext r s; simp [dualQuatToComplex]

@[simp, grind =] theorem dualQuatToComplex_quatDualMk (A B : Matrix m n ℍ[ℝ]) :
    dualQuatToComplex (quatDualMk A B) =
      (quatToComplex A).map inl + (quatToComplex B).map inr := by simp [dualQuatToComplex]

@[simp, grind =] theorem dualQuatToComplex_zero :
    dualQuatToComplex (0 : Matrix m n ℍ[ℝ[ε]]) = 0 := by ext r s : 2 <;> simp [dualQuatToComplex]

@[simp, grind =] theorem dualQuatToComplex_one [DecidableEq n] :
    dualQuatToComplex (1 : Matrix n n ℍ[ℝ[ε]]) = 1 :=
  ext_dual_matrix (by simp [map_fst_one_dual]) (by simp [map_snd_one_dual])

@[simp, grind =] theorem dualQuatToComplex_add (A B : Matrix m n ℍ[ℝ[ε]]) :
    dualQuatToComplex (A + B) = dualQuatToComplex A + dualQuatToComplex B := by
  ext r s : 2 <;> simp [dualQuatToComplex]

@[simp, grind =] theorem dualQuatToComplex_sub (A B : Matrix m n ℍ[ℝ[ε]]) :
    dualQuatToComplex (A - B) = dualQuatToComplex A - dualQuatToComplex B := by
  ext r s : 2 <;> simp [dualQuatToComplex]

@[simp, grind =] theorem dualQuatToComplex_neg (A : Matrix m n ℍ[ℝ[ε]]) :
    dualQuatToComplex (-A) = -dualQuatToComplex A := by ext r s : 2 <;> simp [dualQuatToComplex]

@[simp, grind =] theorem dualQuatToComplex_smul_real (r : ℝ) (A : Matrix m n ℍ[ℝ[ε]]) :
    dualQuatToComplex (r • A) = r • dualQuatToComplex A := by
  ext a b : 2 <;> simp [dualQuatToComplex]

@[simp, grind =] theorem dualQuatToComplex_conjTranspose (A : Matrix m n ℍ[ℝ[ε]]) :
    dualQuatToComplex Aᴴ = (dualQuatToComplex A)ᴴ := by
  ext r s : 2 <;> simp [dualQuatToComplex, conjTranspose_apply]

@[simp, grind =] theorem dualQuatToComplex_mul [Fintype n]
    (A : Matrix m n ℍ[ℝ[ε]]) (B : Matrix n p ℍ[ℝ[ε]]) :
    dualQuatToComplex (A * B) = dualQuatToComplex A * dualQuatToComplex B :=
  ext_dual_matrix (by simp [map_fst_mul_dual]) (by simp [map_snd_mul_dual])

/-- `Matrix.dualQuatToComplex` is injective. -/
theorem dualQuatToComplex_injective :
    Function.Injective (dualQuatToComplex (m := m) (n := n)) := fun _ _ h ↦
  ext_quatDual (quatToComplex_injective (by simpa using congrArg (Matrix.map · fst) h))
    (quatToComplex_injective (by simpa using congrArg (Matrix.map · snd) h))

@[simp, grind =] theorem dualQuatToComplex_inj {A B : Matrix m n ℍ[ℝ[ε]]} :
    dualQuatToComplex A = dualQuatToComplex B ↔ A = B := dualQuatToComplex_injective.eq_iff

@[simp, grind =] theorem dualQuatToComplex_eq_zero {A : Matrix m n ℍ[ℝ[ε]]} :
    dualQuatToComplex A = 0 ↔ A = 0 := by rw [← dualQuatToComplex_zero, dualQuatToComplex_inj]

@[simp, grind =] theorem dualQuatToComplex_eq_one [DecidableEq n] {A : Matrix n n ℍ[ℝ[ε]]} :
    dualQuatToComplex A = 1 ↔ A = 1 := by rw [← dualQuatToComplex_one, dualQuatToComplex_inj]

@[simp, grind =] theorem dualSymplecticConj_dualQuatToComplex (A : Matrix m n ℍ[ℝ[ε]]) :
    dualSymplecticConj (dualQuatToComplex A) = dualQuatToComplex A :=
  ext_dual_matrix (by simp) (by simp)

/-- **Dual symplectic reality range criterion**: `M ∈ Set.range Matrix.dualQuatToComplex` iff
`dualSymplecticConj M = M`. -/
theorem mem_range_dualQuatToComplex_iff {M : Matrix (m ⊕ m) (n ⊕ n) ℂ[ε]} :
    M ∈ Set.range (dualQuatToComplex (m := m) (n := n)) ↔ dualSymplecticConj M = M := by
  refine ⟨fun ⟨A, hA⟩ ↦ hA ▸ dualSymplecticConj_dualQuatToComplex A, fun h ↦ ?_⟩
  obtain ⟨A₀, hA₀⟩ := symplecticConj_eq_self_iff_mem_range_quatToComplex.mp
    (by simpa using congrArg (Matrix.map · fst) h)
  obtain ⟨A₁, hA₁⟩ := symplecticConj_eq_self_iff_mem_range_quatToComplex.mp
    (by simpa using congrArg (Matrix.map · snd) h)
  exact ⟨quatDualMk A₀ A₁, ext_dual_matrix (by rw [map_fst_dualQuatToComplex,
    quatDualFst_quatDualMk, hA₀]) (by rw [map_snd_dualQuatToComplex, quatDualSnd_quatDualMk, hA₁])⟩

/-- A square dual-quaternion matrix is a unit iff its dual complex adjoint is a unit. -/
theorem isUnit_dualQuatToComplex_iff [Fintype n] [DecidableEq n] {A : Matrix n n ℍ[ℝ[ε]]} :
    IsUnit (dualQuatToComplex A) ↔ IsUnit A := by
  constructor
  · rintro ⟨u, hu⟩
    let M : Matrix (n ⊕ n) (n ⊕ n) ℂ[ε] := u; let N : Matrix (n ⊕ n) (n ⊕ n) ℂ[ε] := ↑u⁻¹
    have hM : dualSymplecticConj M = M := by simp [M, hu]
    have hN : dualSymplecticConj N = N := by
      have h1 : M * dualSymplecticConj N = 1 := by
        rw [← hM, ← dualSymplecticConj_mul, Units.mul_inv, dualSymplecticConj_one]
      calc dualSymplecticConj N = N * (M * dualSymplecticConj N) := by
            rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = N := by rw [h1, Matrix.mul_one]
    obtain ⟨B, hB⟩ := mem_range_dualQuatToComplex_iff.mpr hN
    exact ⟨⟨A, B, dualQuatToComplex_injective (by rw [dualQuatToComplex_mul, dualQuatToComplex_one,
      ← hu, hB, Units.mul_inv]), dualQuatToComplex_injective (by rw [dualQuatToComplex_mul,
      dualQuatToComplex_one, ← hu, hB, Units.inv_mul])⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨dualQuatToComplex u.val, dualQuatToComplex u.inv,
      by rw [← dualQuatToComplex_mul, u.val_inv, dualQuatToComplex_one],
      by rw [← dualQuatToComplex_mul, u.inv_val, dualQuatToComplex_one]⟩, rfl⟩

/-- A square dual-quaternion matrix is unitary iff its dual complex adjoint is unitary. -/
@[simp] theorem mem_unitary_dualQuatToComplex_iff [Fintype n] [DecidableEq n]
    {U : Matrix n n ℍ[ℝ[ε]]} :
    dualQuatToComplex U ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) ℂ[ε]) ↔
      U ∈ unitary (Matrix n n ℍ[ℝ[ε]]) := by
  simp only [mem_unitary_iff_conjTranspose, ← dualQuatToComplex_conjTranspose,
    ← dualQuatToComplex_mul, dualQuatToComplex_eq_one]

/-- A square dual-quaternion matrix is Hermitian iff its dual complex adjoint is Hermitian. -/
@[simp, grind =] theorem isHermitian_dualQuatToComplex_iff {A : Matrix n n ℍ[ℝ[ε]]} :
    (dualQuatToComplex A).IsHermitian ↔ A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian, ← dualQuatToComplex_conjTranspose,
    dualQuatToComplex_inj]

/-- A square dual-quaternion matrix is star-normal iff its dual complex adjoint is star-normal. -/
@[simp, grind =] theorem isStarNormal_dualQuatToComplex_iff [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]} :
    IsStarNormal (dualQuatToComplex A) ↔ IsStarNormal A :=
  ⟨fun h ↦ ⟨dualQuatToComplex_injective (by
      rw [Matrix.star_eq_conjTranspose, dualQuatToComplex_mul, dualQuatToComplex_mul,
        dualQuatToComplex_conjTranspose]; exact h.star_comm_self)⟩,
   fun h ↦ ⟨by
      change (dualQuatToComplex A)ᴴ * dualQuatToComplex A =
        dualQuatToComplex A * (dualQuatToComplex A)ᴴ
      rw [← dualQuatToComplex_conjTranspose, ← dualQuatToComplex_mul, ← dualQuatToComplex_mul]
      exact congrArg dualQuatToComplex h.star_comm_self⟩⟩
end DualQuatToComplex

/-! ### 7. Quaternionic trace, dual quaternionic trace, and witnesses -/

section QuatTrace
variable {n : Type*} [Fintype n]

private theorem re_sum_quaternion {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (AddMonoidHom.mk' QuaternionAlgebra.re QuaternionAlgebra.re_add) f s

/-- Real-valued quaternionic trace $\mathrm{tr}_{\mathbb{H}}(A) = \sum_i \mathrm{Re}(A_{ii} +
\overline{A_{ii}}) = 2 \sum_i \mathrm{Re}(A_{ii})$. -/
def quatTrace (A : Matrix n n ℍ[ℝ]) : ℝ := ∑ i : n, (A i i + star (A i i)).re

/-- Defining formula for `Matrix.quatTrace`. -/
theorem quatTrace_def (A : Matrix n n ℍ[ℝ]) :
    quatTrace A = ∑ i : n, (A i i + star (A i i)).re := by rfl

/-- `Matrix.quatTrace A` equals `2 * (A.trace).re`. -/
theorem quatTrace_eq_two_mul_re_trace (A : Matrix n n ℍ[ℝ]) : quatTrace A = 2 * (A.trace).re := by
  rw [quatTrace_def, Matrix.trace, re_sum_quaternion, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [two_mul]

/-- The complex trace of `quatToComplex A` equals `(quatTrace A : ℂ)`. -/
theorem trace_quatToComplex_eq_quatTrace (A : Matrix n n ℍ[ℝ]) :
    (quatToComplex A).trace = (quatTrace A : ℂ) := by
  rw [trace_quatToComplex, quatTrace_eq_two_mul_re_trace, Matrix.trace, re_sum_quaternion]; rfl

@[simp, grind =] theorem quatTrace_zero : quatTrace (0 : Matrix n n ℍ[ℝ]) = 0 := by
  simp [quatTrace_def]

@[simp, grind =] theorem quatTrace_one [DecidableEq n] :
    quatTrace (1 : Matrix n n ℍ[ℝ]) = 2 * Fintype.card n := by
  rw [quatTrace_eq_two_mul_re_trace]; simp [Matrix.trace]

@[simp, grind =] theorem quatTrace_add (A B : Matrix n n ℍ[ℝ]) :
    quatTrace (A + B) = quatTrace A + quatTrace B := by
  simp [quatTrace_eq_two_mul_re_trace, mul_add]

@[simp, grind =] theorem quatTrace_sub (A B : Matrix n n ℍ[ℝ]) :
    quatTrace (A - B) = quatTrace A - quatTrace B := by
  simp [quatTrace_eq_two_mul_re_trace, mul_sub]

@[simp, grind =] theorem quatTrace_neg (A : Matrix n n ℍ[ℝ]) :
    quatTrace (-A) = -quatTrace A := by simp [quatTrace_eq_two_mul_re_trace]

@[simp, grind =] theorem quatTrace_smul (r : ℝ) (A : Matrix n n ℍ[ℝ]) :
    quatTrace (r • A) = r * quatTrace A := by
  rw [quatTrace_eq_two_mul_re_trace, quatTrace_eq_two_mul_re_trace, Matrix.trace_smul]
  simp [mul_left_comm]

/-- Cyclicity of the quaternionic trace: `quatTrace (A * B) = quatTrace (B * A)`. -/
theorem quatTrace_mul_comm (A B : Matrix n n ℍ[ℝ]) : quatTrace (A * B) = quatTrace (B * A) := by
  apply Complex.ofReal_injective
  rw [← trace_quatToComplex_eq_quatTrace, ← trace_quatToComplex_eq_quatTrace,
    quatToComplex_mul, quatToComplex_mul, Matrix.trace_mul_comm]

@[simp, grind =] theorem quatTrace_transpose (A : Matrix n n ℍ[ℝ]) :
    quatTrace Aᵀ = quatTrace A := by simp [quatTrace_def]

@[simp, grind =] theorem quatTrace_map_star (A : Matrix n n ℍ[ℝ]) :
    quatTrace (A.map star) = quatTrace A := by simp [quatTrace_def, add_comm]

@[simp, grind =] theorem quatTrace_conjTranspose (A : Matrix n n ℍ[ℝ]) :
    quatTrace Aᴴ = quatTrace A := by simp [quatTrace_def, conjTranspose_apply, add_comm]

/-- Dual-real trace $\mathrm{tr}_{\mathbb{H}[\varepsilon]}(A_0 + \varepsilon A_1) \in
\mathbb{R}[\varepsilon]$ of a dual-quaternion matrix. -/
def dualQuatTrace (A : Matrix n n ℍ[ℝ[ε]]) : ℝ[ε] :=
  (quatTrace (quatDualFst A), quatTrace (quatDualSnd A))

/-- Defining formula for `Matrix.dualQuatTrace`. -/
theorem dualQuatTrace_def (A : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace A = (quatTrace (quatDualFst A), quatTrace (quatDualSnd A)) := by rfl

@[simp, grind =] theorem fst_dualQuatTrace (A : Matrix n n ℍ[ℝ[ε]]) :
    (dualQuatTrace A).fst = quatTrace (quatDualFst A) := by rfl

@[simp, grind =] theorem snd_dualQuatTrace (A : Matrix n n ℍ[ℝ[ε]]) :
    (dualQuatTrace A).snd = quatTrace (quatDualSnd A) := by rfl

@[simp, grind =] theorem dualQuatTrace_zero :
    dualQuatTrace (0 : Matrix n n ℍ[ℝ[ε]]) = 0 := by ext <;> simp

@[simp, grind =] theorem dualQuatTrace_add (A B : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace (A + B) = dualQuatTrace A + dualQuatTrace B := by ext <;> simp

@[simp, grind =] theorem dualQuatTrace_sub (A B : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace (A - B) = dualQuatTrace A - dualQuatTrace B := by ext <;> simp

@[simp, grind =] theorem dualQuatTrace_neg (A : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace (-A) = -dualQuatTrace A := by ext <;> simp

/-- Cyclicity of the dual quaternionic trace: `dualQuatTrace (A * B) = dualQuatTrace (B * A)`. -/
theorem dualQuatTrace_mul_comm (A B : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace (A * B) = dualQuatTrace (B * A) := by
  ext
  · simp [quatTrace_mul_comm]
  · simp [quatTrace_mul_comm (quatDualFst A), quatTrace_mul_comm (quatDualSnd A), add_comm]

/-- `ℝ[ε]`-linearity of `Matrix.dualQuatTrace`. -/
@[simp, grind =] theorem dualQuatTrace_smul (c : ℝ[ε]) (A : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace (c • A) = c * dualQuatTrace A := by ext <;> simp [mul_comm]

/-- Similarity invariance of `Matrix.dualQuatTrace` under any left-inverse pair `Q * P = 1`. -/
theorem dualQuatTrace_mul_mul_of_mul_eq_one [DecidableEq n]
    {P Q : Matrix n n ℍ[ℝ[ε]]} (hQP : Q * P = 1) (A : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace (P * A * Q) = dualQuatTrace A := by
  rw [dualQuatTrace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

/-- Unit-conjugation invariance of `Matrix.dualQuatTrace`. -/
theorem dualQuatTrace_units_conj [DecidableEq n]
    (P : (Matrix n n ℍ[ℝ[ε]])ˣ) (A : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace (P.val * A * P⁻¹.val) = dualQuatTrace A :=
  dualQuatTrace_mul_mul_of_mul_eq_one P.inv_val A

@[simp, grind =] theorem dualQuatTrace_transpose (A : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace Aᵀ = dualQuatTrace A := by ext <;> simp

@[simp, grind =] theorem dualQuatTrace_map_star (A : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace (A.map star) = dualQuatTrace A := by ext <;> simp

@[simp, grind =] theorem dualQuatTrace_conjTranspose (A : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatTrace Aᴴ = dualQuatTrace A := by ext <;> simp

/-- The dual-complex trace of `dualQuatToComplex A` equals `dualQuatTrace A` coerced to `ℂ[ε]`. -/
theorem trace_dualQuatToComplex (A : Matrix n n ℍ[ℝ[ε]]) :
    (dualQuatToComplex A).trace =
      ((quatTrace (quatDualFst A) : ℂ), (quatTrace (quatDualSnd A) : ℂ)) := by
  ext <;> [rw [fst_trace, map_fst_dualQuatToComplex]; rw [snd_trace, map_snd_dualQuatToComplex]] <;>
    rw [trace_quatToComplex_eq_quatTrace] <;> rfl

theorem trace_dualQuatToComplex_eq_map (A : Matrix n n ℍ[ℝ[ε]]) :
    (dualQuatToComplex A).trace = TrivSqZeroExt.inl (quatTrace (quatDualFst A) : ℂ) +
      TrivSqZeroExt.inr (quatTrace (quatDualSnd A) : ℂ) := by
  rw [trace_dualQuatToComplex]; ext <;>
    simp only [fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, add_zero, zero_add] <;> rfl
end QuatTrace

section Witnesses
/-- Active `[Nontrivial]` witnesses on `Fin 2`: a dual-quaternion unitary matrix with nonzero dual
part and trace `(4, 0)`, an invertible non-unitary matrix, and an adjoint-range witness. -/
theorem exists_dualQuat_unitary_and_separation_witnesses :
    (∃ U : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]], U ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]]) ∧
      quatDualSnd U ≠ 0 ∧ dualQuatTrace U = (4, 0)) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]],
      IsUnit A ∧ A ∉ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]])) ∧
    (∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ[ε],
      M ∉ Set.range (dualQuatToComplex (m := Fin 2) (n := Fin 2))) := by
  let K : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal fun _ ↦ (⟨0, 1, 0, 0⟩ : ℍ[ℝ])
  have hK : K ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext <;> simp [K, conjTranspose_apply]
  refine ⟨⟨quatDualMk 1 K, (mem_unitary_quatDual_iff_exists_skewAdjoint _).mpr
    ⟨1, one_mem _, K, hK, by simp⟩, ?_, ?_⟩, ⟨quatDualMk 1 1, ?_, ?_⟩,
    ⟨(inl Complex.I : ℂ[ε]) • 1, ?_⟩⟩
  · intro h; rw [quatDualSnd_quatDualMk] at h
    have h00 := congrArg QuaternionAlgebra.imI (congr_fun₂ h 0 0); simp [K] at h00
  · ext
    · simp [quatTrace_one]; norm_num
    · simp [quatTrace_def, K]
  · refine ⟨⟨quatDualMk 1 1, quatDualMk 1 (-1), ?_, ?_⟩, rfl⟩ <;>
      exact ext_quatDual (by simp) (by simp)
  · rw [mem_unitary_quatDual_iff, skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    rintro ⟨_, hskew⟩; have h00 := congrArg QuaternionAlgebra.re (congr_fun₂ hskew 0 0)
    simp [conjTranspose_apply] at h00; norm_num at h00
  · rw [mem_range_dualQuatToComplex_iff]; intro h
    have h00 := congrArg (fun z : ℂ[ε] ↦ z.fst.im) (congr_fun₂ h (Sum.inl 0) (Sum.inl 0))
    simp [dualSymplecticConj, Matrix.toBlocks₂₂] at h00; norm_num at h00
end Witnesses

end Matrix
end
