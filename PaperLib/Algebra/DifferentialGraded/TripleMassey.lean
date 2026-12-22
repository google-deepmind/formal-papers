module

public import PaperLib.Algebra.DifferentialGraded.Formality
public import PaperLib.Algebra.DifferentialGraded.MasseyProduct

import Mathlib.LinearAlgebra.Projection

/-!
# Triple Massey Products: Quasi-Isomorphism Invariance, Formality, and Field Persistence

This module specializes Kraines Massey products (`TauCeti.IsDGAlgebra.masseyProduct`) to triple
Massey products `⟨z₁, z₂, z₃⟩` on internally $\mathbb{Z}$-graded differential graded algebras
(`TauCeti.IsDGAlgebra`):

1. **Explicit triple Massey systems and indeterminacy**:
   Characterization of triple Massey triviality via five-tuple defining systems `(a₁, a₂, a₃, u, v)`
   (`TauCeti.IsDGAlgebra.IsTripleMasseySystem`, `TauCeti.IsDGAlgebra.tripleMasseyCocycle`,
   `TauCeti.IsDGAlgebra.isTripleMasseyTrivial_iff_exists`) and coset invariance under adding
   elements of the indeterminacy submodule `z₁ * H^{p₂+p₃-1}(A) + H^{p₁+p₂-1}(A) * z₃`
   (`TauCeti.IsDGAlgebra.tripleMassey_add_indeterminacy`).
2. **Quasi-isomorphism invariance and formality vanishing**:
   Invariance of triple Massey triviality under arbitrary DG quasi-isomorphisms
   (`TauCeti.IsDGAlgebra.isTripleMasseyTrivial_iff_of_isQuasiIso`) and vanishing of every
   well-defined triple Massey product on formal DG algebras
   (`TauCeti.IsDGAlgebra.IsFormal.isTripleMasseyTrivial`).
3. **Persistence under arbitrary field extensions**:
   For any field extension `F / K` and any DG `K`-algebra `A`, a triple Massey product
   `⟨z₁, z₂, z₃⟩` is trivial on `A` if and only if its base change is trivial on `F ⊗[K] A`
   (`TauCeti.IsDGAlgebra.isTripleMasseyTrivial_baseChange_iff`).

## Main declarations

* `TauCeti.IsDGAlgebra.IsTripleMasseySystem`, `TauCeti.IsDGAlgebra.tripleMasseyCocycle`,
  `TauCeti.IsDGAlgebra.isTripleMasseyTrivial_iff_exists`,
  `TauCeti.IsDGAlgebra.tripleMassey_add_indeterminacy`.
* `TauCeti.IsDGAlgebra.isTripleMasseyTrivial_iff_of_isQuasiIso`,
  `TauCeti.IsDGAlgebra.IsFormal.isTripleMasseyTrivial`.
* `TauCeti.IsDGAlgebra.isTripleMasseyTrivial_baseChange_iff`.

## References

* Aleksandar Milivojevic, *On the behavior of Massey products under field extension*,
  arXiv:2304.10296 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum TensorProduct
open PaperLib.Algebra.DifferentialGraded

universe uR uA uB uK uF

namespace TauCeti.IsDGAlgebra

private def signR (R : Type*) [Ring R] (k : ℤ) : R :=
  ((k.negOnePow : ℤ) : R)

private lemma signR_sq (R : Type*) [Ring R] (k : ℤ) :
    signR R k * signR R k = 1 := by
  dsimp [signR]
  have h : k.negOnePow * k.negOnePow = 1 := by simp
  have hc := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) h
  rw [Units.val_mul, Units.val_one] at hc
  exact_mod_cast hc

private lemma signR_pred_mul (R : Type*) [Ring R] (k : ℤ) :
    signR R (k - 1) * signR R k = -1 := by
  dsimp [signR]
  have h : (k - 1).negOnePow * k.negOnePow = -1 := by
    have hk : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk, Int.negOnePow_add, Int.negOnePow_one]
    simp
  have hc := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) h
  rw [Units.val_mul, Units.val_neg, Units.val_one] at hc
  exact_mod_cast hc

private lemma signR_mul_pred (R : Type*) [CommRing R] (k : ℤ) :
    signR R k * signR R (k - 1) = -1 :=
  (mul_comm (signR R k) (signR R (k - 1))).trans (signR_pred_mul R k)

private lemma signR_triple_shift (R : Type*) [CommRing R] (p₁ p₂ : ℤ) :
    signR R (p₁ + p₂ - 1) * signR R p₁ = -signR R p₂ := by
  have h1 : (p₁ + p₂ - 1).negOnePow * p₁.negOnePow = -p₂.negOnePow := by
    have hp : p₁ + p₂ = (p₁ + p₂ - 1) + 1 := by omega
    have hadd : (p₁ + p₂).negOnePow = (p₁ + p₂ - 1).negOnePow * (-1) := by
      conv_lhs => rw [hp, Int.negOnePow_add, Int.negOnePow_one]
    have hmul : (p₁ + p₂).negOnePow * p₁.negOnePow = p₂.negOnePow := by
      rw [Int.negOnePow_add, mul_comm p₁.negOnePow p₂.negOnePow, mul_assoc]
      simp
    have hneg : (p₁ + p₂ - 1).negOnePow * (-1) * (-1) = (p₁ + p₂ - 1).negOnePow := by
      rw [mul_assoc]
      simp
    calc
      (p₁ + p₂ - 1).negOnePow * p₁.negOnePow
        = ((p₁ + p₂ - 1).negOnePow * (-1) * (-1)) * p₁.negOnePow := by rw [hneg]
      _ = -(((p₁ + p₂ - 1).negOnePow * (-1)) * p₁.negOnePow) := by
        rw [mul_neg_one, neg_mul]
      _ = -((p₁ + p₂).negOnePow * p₁.negOnePow) := by rw [← hadd]
      _ = -p₂.negOnePow := by rw [hmul]
  have hc := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) h1
  rw [Units.val_mul, Units.val_neg] at hc
  push_cast at hc
  exact hc

section Triple

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- Predicate asserting that `(a₁, a₂, a₃, u, v)` is an explicit triple Massey defining system for
cohomology classes `z₁, z₂, z₃ ∈ h.Cohomology` of degrees `p₁, p₂, p₃ ∈ ℤ`. -/
def IsTripleMasseySystem (h : IsDGAlgebra 𝒜 d) (p₁ p₂ p₃ : ℤ)
    (z₁ z₂ z₃ : h.Cohomology) (a₁ a₂ a₃ u v : A) : Prop :=
  a₁ ∈ 𝒜 p₁ ∧ a₂ ∈ 𝒜 p₂ ∧ a₃ ∈ 𝒜 p₃ ∧
  u ∈ 𝒜 (p₁ + p₂ - 1) ∧ v ∈ 𝒜 (p₂ + p₃ - 1) ∧
  (∃ ha₁ : d a₁ = 0, Ideal.Quotient.mk h.boundaries.asIdeal ⟨a₁, h.mem_cycles.mpr ha₁⟩ = z₁) ∧
  (∃ ha₂ : d a₂ = 0, Ideal.Quotient.mk h.boundaries.asIdeal ⟨a₂, h.mem_cycles.mpr ha₂⟩ = z₂) ∧
  (∃ ha₃ : d a₃ = 0, Ideal.Quotient.mk h.boundaries.asIdeal ⟨a₃, h.mem_cycles.mpr ha₃⟩ = z₃) ∧
  d u = (p₁.negOnePow : R) • (a₁ * a₂) ∧
  d v = (p₂.negOnePow : R) • (a₂ * a₃)

/-- Unfolding equivalence for `IsTripleMasseySystem`. -/
@[simp, grind =]
theorem isTripleMasseySystem_iff (h : IsDGAlgebra 𝒜 d) (p₁ p₂ p₃ : ℤ)
    (z₁ z₂ z₃ : h.Cohomology) (a₁ a₂ a₃ u v : A) :
    h.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v ↔
      a₁ ∈ 𝒜 p₁ ∧ a₂ ∈ 𝒜 p₂ ∧ a₃ ∈ 𝒜 p₃ ∧
      u ∈ 𝒜 (p₁ + p₂ - 1) ∧ v ∈ 𝒜 (p₂ + p₃ - 1) ∧
      (∃ ha₁ : d a₁ = 0, Ideal.Quotient.mk h.boundaries.asIdeal ⟨a₁, h.mem_cycles.mpr ha₁⟩ = z₁) ∧
      (∃ ha₂ : d a₂ = 0, Ideal.Quotient.mk h.boundaries.asIdeal ⟨a₂, h.mem_cycles.mpr ha₂⟩ = z₂) ∧
      (∃ ha₃ : d a₃ = 0, Ideal.Quotient.mk h.boundaries.asIdeal ⟨a₃, h.mem_cycles.mpr ha₃⟩ = z₃) ∧
      d u = (p₁.negOnePow : R) • (a₁ * a₂) ∧
      d v = (p₂.negOnePow : R) • (a₂ * a₃) :=
  Iff.rfl

/-- The triple Massey cocycle `(-1)^{p₁} a₁ v + (-1)^{p₁ + p₂ - 1} u a₃`. -/
def tripleMasseyCocycle (_h : IsDGAlgebra 𝒜 d) (p₁ p₂ : ℤ) (a₁ a₃ u v : A) : A :=
  (p₁.negOnePow : R) • (a₁ * v) + ((p₁ + p₂ - 1).negOnePow : R) • (u * a₃)

/-- Unfolding lemma for `tripleMasseyCocycle`. -/
theorem tripleMasseyCocycle_def (h : IsDGAlgebra 𝒜 d) (p₁ p₂ : ℤ) (a₁ a₃ u v : A) :
    h.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v =
      (p₁.negOnePow : R) • (a₁ * v) + ((p₁ + p₂ - 1).negOnePow : R) • (u * a₃) :=
  rfl

private def tripleToMatrix (a₁ a₂ a₃ u v : A) : Fin 3 → Fin 3 → A :=
  fun i j ↦
    match i.val, j.val with
    | 0, 0 => a₁
    | 1, 1 => a₂
    | 2, 2 => a₃
    | 0, 1 => u
    | 1, 2 => v
    | _, _ => 0

private lemma isTripleMasseySystem_to_matrix {h : IsDGAlgebra 𝒜 d} {p₁ p₂ p₃ : ℤ}
    {z₁ z₂ z₃ : h.Cohomology} {a₁ a₂ a₃ u v : A}
    (hT : h.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v) :
    h.IsMasseyDefiningSystem (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃]
      (tripleToMatrix a₁ a₂ a₃ u v) := by
  rcases hT with ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
    ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩, hdu, hdv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hnot
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact absurd (by decide) hnot
      | simpa [tripleToMatrix, masseyDegree_self] using ha₁_mem
      | simpa [tripleToMatrix, masseyDegree_three_zero_one] using hu_mem
      | simpa [tripleToMatrix, masseyDegree_self] using ha₂_mem
      | simpa [tripleToMatrix, masseyDegree_three_one_two] using hv_mem
      | simpa [tripleToMatrix, masseyDegree_self] using ha₃_mem
  · intro i
    fin_cases i
    · exact ⟨h.mem_cycles.mpr da₁, cla₁⟩
    · exact ⟨h.mem_cycles.mpr da₂, cla₂⟩
    · exact ⟨h.mem_cycles.mpr da₃, cla₃⟩
  · intro i j hij hnot
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact absurd (by decide) hnot
      | (have hIco : Finset.Ico (0 : Fin 3) 1 = {0} := by decide
         simpa [tripleToMatrix, hIco] using hdu)
      | (have hIco : Finset.Ico (1 : Fin 3) 2 = {1} := by decide
         simpa [tripleToMatrix, hIco] using hdv)

private lemma matrix_to_isTripleMasseySystem {h : IsDGAlgebra 𝒜 d} {p₁ p₂ p₃ : ℤ}
    {z₁ z₂ z₃ : h.Cohomology} {a : Fin 3 → Fin 3 → A}
    (hS : h.IsMasseyDefiningSystem (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] a) :
    h.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ (a 0 0) (a 1 1) (a 2 2) (a 0 1) (a 1 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hS.mem_grading (i := 0) (j := 0) le_rfl (by decide)
  · simpa using hS.mem_grading (i := 1) (j := 1) le_rfl (by decide)
  · simpa using hS.mem_grading (i := 2) (j := 2) le_rfl (by decide)
  · simpa using hS.mem_grading (i := 0) (j := 1) (by decide) (by decide)
  · simpa using hS.mem_grading (i := 1) (j := 2) (by decide) (by decide)
  · exact ⟨h.mem_cycles.mp (hS.diag_mem_cycles 0), hS.diag_class 0⟩
  · exact ⟨h.mem_cycles.mp (hS.diag_mem_cycles 1), hS.diag_class 1⟩
  · exact ⟨h.mem_cycles.mp (hS.diag_mem_cycles 2), hS.diag_class 2⟩
  · have hIco : Finset.Ico (0 : Fin 3) 1 = {0} := by decide
    have h0 := hS.d_val (i := 0) (j := 1) (by decide) (by decide)
    simpa [hIco] using h0
  · have hIco : Finset.Ico (1 : Fin 3) 2 = {1} := by decide
    have h1 := hS.d_val (i := 1) (j := 2) (by decide) (by decide)
    simpa [hIco] using h1

private lemma masseyCocycle_tripleToMatrix (h : IsDGAlgebra 𝒜 d) (p₁ p₂ p₃ : ℤ)
    (a₁ a₂ a₃ u v : A) :
    h.masseyCocycle (by omega : 2 ≤ 3) ![p₁, p₂, p₃] (tripleToMatrix a₁ a₂ a₃ u v) =
      h.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v := by
  have hIco : Finset.Ico (0 : Fin 3) 2 = {0, 1} := by decide
  simp [tripleMasseyCocycle, tripleToMatrix, masseyCocycle_def, hIco,
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]

/-- Triviality of the triple Massey product `⟨z₁, z₂, z₃⟩` is equivalent to the existence of an
explicit `IsTripleMasseySystem` whose cocycle lies in the range of `d`. -/
theorem isTripleMasseyTrivial_iff_exists (h : IsDGAlgebra 𝒜 d) (p₁ p₂ p₃ : ℤ)
    (z₁ z₂ z₃ : h.Cohomology) :
    h.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] ↔
      ∃ a₁ a₂ a₃ u v,
        h.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v ∧
          h.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v ∈ LinearMap.range d := by
  have hIco : Finset.Ico (0 : Fin 3) 2 = {0, 1} := by decide
  rw [isMasseyTrivial_iff]
  constructor
  · rintro ⟨a, hS, hcoc⟩
    refine ⟨a 0 0, a 1 1, a 2 2, a 0 1, a 1 2, matrix_to_isTripleMasseySystem hS, ?_⟩
    convert hcoc using 1
    simp [tripleMasseyCocycle, masseyCocycle_def, hIco,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  · rintro ⟨a₁, a₂, a₃, u, v, hT, hcoc⟩
    refine ⟨tripleToMatrix a₁ a₂ a₃ u v, isTripleMasseySystem_to_matrix hT, ?_⟩
    rwa [masseyCocycle_tripleToMatrix]

/-- **Triple Massey indeterminacy coset closure**: given a triple defining system
`(a₁, a₂, a₃, u, v)` for `(z₁, z₂, z₃)` of degrees `(p₁, p₂, p₃)` and homogeneous cohomology
classes `w₁ ∈ H^{p₂+p₃-1}(A)` and `w₃ ∈ H^{p₁+p₂-1}(A)`, the shifted class
`[tripleMasseyCocycle] + z₁ * w₁ + w₃ * z₃` lies in `⟨z₁, z₂, z₃⟩`. -/
theorem tripleMassey_add_indeterminacy (h : IsDGAlgebra 𝒜 d) {p₁ p₂ p₃ : ℤ}
    {z₁ z₂ z₃ : h.Cohomology} {a₁ a₂ a₃ u v : A}
    (hT : h.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v)
    {c₁ c₃ : A} (hc₁_mem : c₁ ∈ 𝒜 (p₂ + p₃ - 1)) (hdc₁ : d c₁ = 0)
    (hc₃_mem : c₃ ∈ 𝒜 (p₁ + p₂ - 1)) (hdc₃ : d c₃ = 0) :
    Ideal.Quotient.mk h.boundaries.asIdeal
        ⟨h.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v,
          by rw [← masseyCocycle_tripleToMatrix]
             exact (isTripleMasseySystem_to_matrix hT).cocycle_mem_cycles⟩ +
      z₁ * Ideal.Quotient.mk h.boundaries.asIdeal ⟨c₁, h.mem_cycles.mpr hdc₁⟩ +
      Ideal.Quotient.mk h.boundaries.asIdeal ⟨c₃, h.mem_cycles.mpr hdc₃⟩ * z₃ ∈
      h.masseyProduct (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] := by
  rcases hT with ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
    ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩, hdu, hdv⟩
  let u' : A := u + ((p₁ + p₂ - 1).negOnePow : R) • c₃
  let v' : A := v + (p₁.negOnePow : R) • c₁
  have hT' : h.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u' v' :=
    ⟨ha₁_mem, ha₂_mem, ha₃_mem,
     add_mem hu_mem (Submodule.smul_mem _ _ hc₃_mem),
     add_mem hv_mem (Submodule.smul_mem _ _ hc₁_mem),
     ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩,
     by simp [u', map_add, map_smul, hdc₃, hdu],
     by simp [v', map_add, map_smul, hdc₁, hdv]⟩
  have hmul1 :
      z₁ * Ideal.Quotient.mk h.boundaries.asIdeal ⟨c₁, h.mem_cycles.mpr hdc₁⟩ =
        Ideal.Quotient.mk h.boundaries.asIdeal
          ⟨a₁ * c₁, h.mem_cycles.mpr (by simp [h.leibniz ha₁_mem, da₁, hdc₁])⟩ := by
    rw [← cla₁, ← map_mul]; rfl
  have hmul3 :
      Ideal.Quotient.mk h.boundaries.asIdeal ⟨c₃, h.mem_cycles.mpr hdc₃⟩ * z₃ =
        Ideal.Quotient.mk h.boundaries.asIdeal
          ⟨c₃ * a₃, h.mem_cycles.mpr (by simp [h.leibniz hc₃_mem, hdc₃, da₃])⟩ := by
    rw [← cla₃, ← map_mul]; rfl
  refine ⟨tripleToMatrix a₁ a₂ a₃ u' v', isTripleMasseySystem_to_matrix hT', ?_⟩
  rw [hmul1, hmul3, ← map_add, ← map_add]
  congr 1
  apply Subtype.ext
  simp only [masseyCocycle_tripleToMatrix]
  dsimp [tripleMasseyCocycle, u', v']
  simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul]
  have h1 : (p₁.negOnePow : R) * (p₁.negOnePow : R) = 1 := signR_sq R p₁
  have h2 : ((p₁ + p₂ - 1).negOnePow : R) * ((p₁ + p₂ - 1).negOnePow : R) = 1 :=
    signR_sq R (p₁ + p₂ - 1)
  change (p₁.negOnePow : R) • (a₁ * v) +
      ((p₁.negOnePow : R) * (p₁.negOnePow : R)) • (a₁ * c₁) +
      (((p₁ + p₂ - 1).negOnePow : R) • (u * a₃) +
        (((p₁ + p₂ - 1).negOnePow : R) * ((p₁ + p₂ - 1).negOnePow : R)) • (c₃ * a₃)) =
    (p₁.negOnePow : R) • (a₁ * v) + ((p₁ + p₂ - 1).negOnePow : R) • (u * a₃) +
      a₁ * c₁ + c₃ * a₃
  rw [h1, h2, one_smul, one_smul]
  module

end Triple

section QuasiIsoInvariance

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

private lemma proj_range_of_eq (hB : IsDGAlgebra ℬ dB) (p : ℤ) {x : B} (hx : x ∈ ℬ p)
    (hrange : x ∈ LinearMap.range dB) :
    ∃ s : B, s ∈ ℬ (p - 1) ∧ x = dB s := by
  obtain ⟨β, hβ⟩ := hrange
  refine ⟨GradedRing.proj ℬ (p - 1) β, ?_, ?_⟩
  · rw [GradedRing.proj_apply]
    exact (DirectSum.decompose ℬ β (p - 1)).property
  · have hcomm : GradedRing.proj ℬ p (dB β) = dB (GradedRing.proj ℬ (p - 1) β) := by
      have := hB.isDGLeftModule.map_decompose (p - 1) β
      have hp : p - 1 + 1 = p := by omega
      rw [hp] at this
      simpa [GradedRing.proj_apply] using this.symm
    rw [← hcomm, hβ, GradedRing.proj_apply, DirectSum.decompose_of_mem_same ℬ hx]

private lemma negOnePow_smul_eq_signR {M : Type*} [AddCommGroup M]
    [Module R M] (k : ℤ) (x : M) : k.negOnePow • x = signR R k • x := by
  rw [Units.smul_def]
  dsimp [signR]
  rw [Int.cast_smul_eq_zsmul R]

private lemma negOnePow_cast_smul_eq_signR {M : Type*} [AddCommGroup M]
    [Module R M] (k : ℤ) (x : M) : ((k.negOnePow : ℤ) : R) • x = signR R k • x := by
  dsimp [signR]

private lemma tripleMassey_coboundary_shift_aux {hB : IsDGAlgebra ℬ dB}
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : hB.Cohomology} {a₁' a₂' a₃' u' v' : B}
    (hT' : hB.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁' a₂' a₃' u' v')
    (b₁ b₂ b₃ : B) (_hb₁_mem : b₁ ∈ ℬ p₁) (hb₂_mem : b₂ ∈ ℬ p₂) (hb₃_mem : b₃ ∈ ℬ p₃)
    (hdb₂ : dB b₂ = 0) (hdb₃ : dB b₃ = 0)
    (s₁ s₂ s₃ : B) (hs₁_mem : s₁ ∈ ℬ (p₁ - 1)) (hs₂_mem : s₂ ∈ ℬ (p₂ - 1))
    (hs₃_mem : s₃ ∈ ℬ (p₃ - 1))
    (hs₁ : b₁ - a₁' = dB s₁) (hs₂ : b₂ - a₂' = dB s₂) (hs₃ : b₃ - a₃' = dB s₃) :
    let u_B : B :=
      u' + signR R p₁ • (s₁ * b₂ + signR R p₁ • (a₁' * s₂))
    let v_B : B :=
      v' + signR R p₂ • (s₂ * b₃ + signR R p₂ • (a₂' * s₃))
    u_B ∈ ℬ (p₁ + p₂ - 1) ∧ v_B ∈ ℬ (p₂ + p₃ - 1) ∧
      dB u_B = signR R p₁ • (b₁ * b₂) ∧
      dB v_B = signR R p₂ • (b₂ * b₃) := by
  intro u_B v_B
  rcases hT' with ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
    ⟨da₁, _⟩, ⟨da₂, _⟩, ⟨da₃, _⟩, hdu, hdv⟩
  have hu_B_mem : u_B ∈ ℬ (p₁ + p₂ - 1) := by
    refine add_mem hu_mem (Submodule.smul_mem _ _ (add_mem ?_ (Submodule.smul_mem _ _ ?_)))
    · have : p₁ - 1 + p₂ = p₁ + p₂ - 1 := by omega
      rw [← this]
      exact SetLike.mul_mem_graded hs₁_mem hb₂_mem
    · have : p₁ + (p₂ - 1) = p₁ + p₂ - 1 := by omega
      rw [← this]
      exact SetLike.mul_mem_graded ha₁_mem hs₂_mem
  have hv_B_mem : v_B ∈ ℬ (p₂ + p₃ - 1) := by
    refine add_mem hv_mem (Submodule.smul_mem _ _ (add_mem ?_ (Submodule.smul_mem _ _ ?_)))
    · have : p₂ - 1 + p₃ = p₂ + p₃ - 1 := by omega
      rw [← this]
      exact SetLike.mul_mem_graded hs₂_mem hb₃_mem
    · have : p₂ + (p₃ - 1) = p₂ + p₃ - 1 := by omega
      rw [← this]
      exact SetLike.mul_mem_graded ha₂_mem hs₃_mem
  have hdu_B : dB u_B = signR R p₁ • (b₁ * b₂) := by
    have hterm1 : dB (s₁ * b₂) = (b₁ - a₁') * b₂ := by
      rw [hB.leibniz hs₁_mem, hdb₂, mul_zero, smul_zero, add_zero, ← hs₁]
    have hterm2 : dB (a₁' * s₂) = signR R p₁ • (a₁' * (b₂ - a₂')) := by
      rw [hB.leibniz ha₁_mem, da₁, zero_mul, zero_add, ← hs₂, negOnePow_smul_eq_signR (R := R)]
    dsimp [u_B]
    rw [map_add, map_smul, map_add, map_smul, hdu, negOnePow_cast_smul_eq_signR (R := R),
      hterm1, hterm2, smul_smul, signR_sq, one_smul, ← smul_add]
    congr 1
    rw [sub_mul, mul_sub]
    abel
  have hdv_B : dB v_B = signR R p₂ • (b₂ * b₃) := by
    have hterm1 : dB (s₂ * b₃) = (b₂ - a₂') * b₃ := by
      rw [hB.leibniz hs₂_mem, hdb₃, mul_zero, smul_zero, add_zero, ← hs₂]
    have hterm2 : dB (a₂' * s₃) = signR R p₂ • (a₂' * (b₃ - a₃')) := by
      rw [hB.leibniz ha₂_mem, da₂, zero_mul, zero_add, ← hs₃, negOnePow_smul_eq_signR (R := R)]
    dsimp [v_B]
    rw [map_add, map_smul, map_add, map_smul, hdv, negOnePow_cast_smul_eq_signR (R := R),
      hterm1, hterm2, smul_smul, signR_sq, one_smul, ← smul_add]
    congr 1
    rw [sub_mul, mul_sub]
    abel
  exact ⟨hu_B_mem, hv_B_mem, hdu_B, hdv_B⟩

private lemma tripleMassey_coboundary_shift {hB : IsDGAlgebra ℬ dB}
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : hB.Cohomology} {a₁' a₂' a₃' u' v' : B}
    (hT' : hB.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁' a₂' a₃' u' v')
    (b₁ b₂ b₃ : B) (hb₁_mem : b₁ ∈ ℬ p₁) (hb₂_mem : b₂ ∈ ℬ p₂) (hb₃_mem : b₃ ∈ ℬ p₃)
    (_hdb₁ : dB b₁ = 0) (hdb₂ : dB b₂ = 0) (hdb₃ : dB b₃ = 0)
    (s₁ s₂ s₃ : B) (hs₁_mem : s₁ ∈ ℬ (p₁ - 1)) (hs₂_mem : s₂ ∈ ℬ (p₂ - 1))
    (hs₃_mem : s₃ ∈ ℬ (p₃ - 1))
    (hs₁ : b₁ - a₁' = dB s₁) (hs₂ : b₂ - a₂' = dB s₂) (hs₃ : b₃ - a₃' = dB s₃)
    (hcoc : hB.tripleMasseyCocycle p₁ p₂ a₁' a₃' u' v' ∈ LinearMap.range dB) :
    let u_B : B :=
      u' + signR R p₁ • (s₁ * b₂ + signR R p₁ • (a₁' * s₂))
    let v_B : B :=
      v' + signR R p₂ • (s₂ * b₃ + signR R p₂ • (a₂' * s₃))
    u_B ∈ ℬ (p₁ + p₂ - 1) ∧ v_B ∈ ℬ (p₂ + p₃ - 1) ∧
      dB u_B = signR R p₁ • (b₁ * b₂) ∧
      dB v_B = signR R p₂ • (b₂ * b₃) ∧
      (signR R p₁ • (b₁ * v_B) + signR R (p₁ + p₂ - 1) • (u_B * b₃)) ∈ LinearMap.range dB := by
  intro u_B v_B
  obtain ⟨hu_B_mem, hv_B_mem, hdu_B, hdv_B⟩ :=
    tripleMassey_coboundary_shift_aux hT' b₁ b₂ b₃ hb₁_mem hb₂_mem hb₃_mem hdb₂ hdb₃
      s₁ s₂ s₃ hs₁_mem hs₂_mem hs₃_mem hs₁ hs₂ hs₃
  rcases hT' with ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
    ⟨da₁, _⟩, ⟨da₂, _⟩, ⟨da₃, _⟩, hdu, hdv⟩
  refine ⟨hu_B_mem, hv_B_mem, hdu_B, hdv_B, ?_⟩
  obtain ⟨w', hw'⟩ := hcoc
  have h1_id :
      dB (s₁ * v_B) =
        (b₁ - a₁') * v_B + signR R (p₁ - 1) • (signR R p₂ • (s₁ * (b₂ * b₃))) := by
    rw [hB.leibniz hs₁_mem, ← hs₁, hdv_B, negOnePow_smul_eq_signR (R := R), mul_smul_comm]
  have h2_id :
      dB (u_B * s₃) =
        signR R p₁ • ((b₁ * b₂) * s₃) +
          signR R (p₁ + p₂ - 1) • (u_B * (b₃ - a₃')) := by
    rw [hB.leibniz hu_B_mem, hdu_B, ← hs₃, negOnePow_smul_eq_signR (R := R), smul_mul_assoc]
  have h3_id :
      dB ((s₁ * b₂) * s₃) =
        (b₁ - a₁') * b₂ * s₃ +
          signR R (p₁ + p₂ - 1) • ((s₁ * b₂) * (b₃ - a₃')) := by
    have hmem12 : s₁ * b₂ ∈ ℬ (p₁ + p₂ - 1) := by
      have : p₁ - 1 + p₂ = p₁ + p₂ - 1 := by omega
      rw [← this]
      exact SetLike.mul_mem_graded hs₁_mem hb₂_mem
    rw [hB.leibniz hmem12, hB.leibniz hs₁_mem, hdb₂, mul_zero, smul_zero, add_zero, ← hs₁, ← hs₃,
      negOnePow_smul_eq_signR (R := R)]
  have h4_id :
      dB (a₁' * (s₂ * s₃)) =
        signR R p₁ •
          (a₁' * ((b₂ - a₂') * s₃ + signR R (p₂ - 1) • (s₂ * (b₃ - a₃')))) := by
    rw [hB.leibniz ha₁_mem, da₁, zero_mul, zero_add, hB.leibniz hs₂_mem, ← hs₂, ← hs₃,
      negOnePow_smul_eq_signR (R := R), negOnePow_smul_eq_signR (R := R)]
  refine ⟨w' + signR R p₁ • (s₁ * v_B) + u_B * s₃ -
      signR R p₁ • ((s₁ * b₂) * s₃) - a₁' * (s₂ * s₃), ?_⟩
  rw [map_sub, map_sub, map_add, map_add, hw', map_smul, h1_id, h2_id, map_smul, h3_id, h4_id]
  have h_s1 : signR R p₁ * signR R (p₁ - 1) = -1 := signR_mul_pred R p₁
  have h_sq1 : signR R p₁ * signR R p₁ = 1 := signR_sq R p₁
  have h_sq2 : signR R p₂ * signR R p₂ = 1 := signR_sq R p₂
  have h_s_tr : signR R (p₁ + p₂ - 1) * signR R p₁ = -signR R p₂ :=
    signR_triple_shift R p₁ p₂
  have h_s_tr' : signR R p₁ * signR R (p₁ + p₂ - 1) = -signR R p₂ := by
    rw [mul_comm]; exact h_s_tr
  have h_c1 : signR R p₁ * (signR R (p₁ - 1) * signR R p₂) = -signR R p₂ := by
    rw [← mul_assoc, h_s1, neg_one_mul]
  have h_c2 : signR R p₁ * signR R (p₂ - 1) = signR R (p₁ + p₂ - 1) := by
    have h2 : signR R (p₁ + p₂ - 1) * (signR R p₁ * signR R (p₂ - 1)) = 1 := by
      rw [← mul_assoc, h_s_tr, neg_mul, signR_mul_pred R p₂, neg_neg]
    calc
      signR R p₁ * signR R (p₂ - 1)
        = (signR R (p₁ + p₂ - 1) * signR R (p₁ + p₂ - 1)) * (signR R p₁ * signR R (p₂ - 1)) := by
          rw [signR_sq, one_mul]
      _ = signR R (p₁ + p₂ - 1) * (signR R (p₁ + p₂ - 1) * (signR R p₁ * signR R (p₂ - 1))) := by
          rw [mul_assoc]
      _ = signR R (p₁ + p₂ - 1) := by rw [h2, mul_one]
  have h_c3 : -(signR R p₁ * signR R p₂) = signR R (p₁ + p₂ - 1) := by
    calc
      -(signR R p₁ * signR R p₂)
        = signR R p₁ * (signR R p₂ * -1) := by ring
      _ = signR R p₁ * (signR R p₂ * (signR R p₂ * signR R (p₂ - 1))) := by rw [signR_mul_pred]
      _ = (signR R p₁ * (signR R p₂ * signR R p₂)) * signR R (p₂ - 1) := by ring
      _ = signR R p₁ * signR R (p₂ - 1) := by rw [h_sq2, mul_one]
      _ = signR R (p₁ + p₂ - 1) := h_c2
  have h_term (X : B) : X - (signR R p₁ * signR R p₂) • (a₁' * (s₂ * b₃)) =
      X + signR R (p₁ + p₂ - 1) • (a₁' * (s₂ * b₃)) := by
    rw [sub_eq_add_neg, ← neg_smul, h_c3]
  rw [tripleMasseyCocycle_def, negOnePow_cast_smul_eq_signR (R := R),
    negOnePow_cast_smul_eq_signR (R := R)]
  have hv_sub : v_B = v' + (signR R p₂ • (s₂ * b₃) + a₂' * s₃) := by
    dsimp [v_B]
    rw [smul_add, smul_smul, h_sq2, one_smul]
  have hu_sub : u_B = u' + (signR R p₁ • (s₁ * b₂) + a₁' * s₂) := by
    dsimp [u_B]
    rw [smul_add, smul_smul, h_sq1, one_smul]
  rw [sub_mul b₁ a₁' v_B, mul_sub u_B b₃ a₃']
  conv_lhs =>
    arg 1; arg 1; arg 1; arg 2; rw [hv_sub]
  conv_lhs =>
    arg 1; arg 1; arg 2; arg 2; rw [hu_sub]
  conv_rhs => dsimp [v_B, u_B]
  simp only [mul_add, mul_sub, add_mul, sub_mul, smul_add, smul_sub,
    mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, sub_add_eq_sub_sub,
    h_sq1, h_sq2, h_s_tr, h_s_tr', h_c1, h_c2, one_smul, neg_smul]
  rw [h_term]
  abel

private lemma gradedProj_map_of_gradedAlgHom {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) (p : ℤ) (x : A) :
    GradedRing.proj ℬ p (f x) = f (GradedRing.proj 𝒜 p x) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
  rw [map_sum, map_sum]
  trans ((GradedRing.proj ℬ p) (f ↑((DirectSum.decompose 𝒜 x) p)))
  · rw [Finset.sum_eq_single p]
    · intro q _ hqp
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne ℬ
        (GradedFunLike.map_mem f (DirectSum.decompose 𝒜 x q).property) hqp]
    · intro hp
      rw [DFinsupp.notMem_support_iff] at hp
      simp [GradedRing.proj_apply, hp]
  · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same ℬ
      (GradedFunLike.map_mem f (DirectSum.decompose 𝒜 x p).property)]
    rfl

private lemma lift_homogeneous_rep {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) (hf : DGAlgHom.IsQuasiIso f) (p : ℤ) (z : hA.Cohomology)
    (b : B) (hb_mem : b ∈ ℬ p) (hdb : dB b = 0)
    (hcl : Ideal.Quotient.mk hB.boundaries.asIdeal ⟨b, hB.mem_cycles.mpr hdb⟩ =
      f.cohomologyMap z) :
    ∃ a : A, a ∈ 𝒜 p ∧ ∃ ha : dA a = 0,
      Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a, hA.mem_cycles.mpr ha⟩ = z := by
  obtain ⟨z₀, hz₀_eq⟩ := hf.2 (f.cohomologyMap z)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z₀
  have hcyc : GradedRing.proj 𝒜 p (c : A) ∈ hA.cycles := hA.isHomogeneous_cycles p c.property
  have hdec : z = Ideal.Quotient.mk hA.boundaries.asIdeal
      ⟨GradedRing.proj 𝒜 p (c : A), hcyc⟩ := by
    apply hf.1
    rw [← hz₀_eq, DGAlgHom.cohomologyMap_mk, DGAlgHom.cohomologyMap_mk,
      ← sub_eq_zero, ← map_sub, hB.quotientMk_eq_zero_iff, hB.mem_boundaries,
      Subalgebra.coe_sub, DGAlgHom.cyclesMap_apply_coe, DGAlgHom.cyclesMap_apply_coe]
    have hsub : f (c : A) - b ∈ LinearMap.range dB := by
      have h0 : Ideal.Quotient.mk hB.boundaries.asIdeal
          (f.cyclesMap c - ⟨b, hB.mem_cycles.mpr hdb⟩) = 0 := by
        rw [map_sub, ← DGAlgHom.cohomologyMap_mk, hz₀_eq, ← hcl, sub_self]
      rwa [hB.quotientMk_eq_zero_iff, hB.mem_boundaries, Subalgebra.coe_sub,
        DGAlgHom.cyclesMap_apply_coe] at h0
    obtain ⟨β, hβ⟩ := hsub
    refine ⟨β - GradedRing.proj ℬ (p - 1) β, ?_⟩
    have hcomm : GradedRing.proj ℬ p (dB β) = dB (GradedRing.proj ℬ (p - 1) β) := by
      have := hB.isDGLeftModule.map_decompose (p - 1) β
      have hp : p - 1 + 1 = p := by omega
      rw [hp] at this
      simpa [GradedRing.proj_apply] using this.symm
    have hb_proj : GradedRing.proj ℬ p b = b := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same ℬ hb_mem]
    rw [map_sub, ← hcomm, hβ, map_sub, gradedProj_map_of_gradedAlgHom, hb_proj]
    change (f ↑c - b) - (f (GradedRing.proj 𝒜 p ↑c) - b) =
      f ↑c - f (GradedRing.proj 𝒜 p ↑c)
    abel
  refine ⟨GradedRing.proj 𝒜 p (c : A), (DirectSum.decompose 𝒜 (c : A) p).property,
    hA.mem_cycles.mp hcyc, hdec.symm⟩

private lemma lift_homogeneous_primitive {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) (hf : DGAlgHom.IsQuasiIso f) (q : ℤ) (y : A) (hy_mem : y ∈ 𝒜 (q + 1))
    (hdy : dA y = 0) (u_B : B) (hdu_B : dB u_B = f y) :
    ∃ u : A, u ∈ 𝒜 q ∧ dA u = y := by
  have hcl : Ideal.Quotient.mk hB.boundaries.asIdeal
      ⟨f y, hB.mem_cycles.mpr (by rw [f.map_d, hdy, map_zero])⟩ = 0 := by
    rw [hB.quotientMk_eq_zero_iff, hB.mem_boundaries]
    exact ⟨u_B, hdu_B⟩
  have hclA : Ideal.Quotient.mk hA.boundaries.asIdeal ⟨y, hA.mem_cycles.mpr hdy⟩ = 0 := by
    apply hf.1
    rw [map_zero, DGAlgHom.cohomologyMap_mk]
    have hcyc_eq : f.cyclesMap ⟨y, hA.mem_cycles.mpr hdy⟩ =
        ⟨f y, hB.mem_cycles.mpr (by rw [f.map_d, hdy, map_zero])⟩ :=
      Subtype.ext (DGAlgHom.cyclesMap_apply_coe f _)
    rw [hcyc_eq]
    exact hcl
  rw [hA.quotientMk_eq_zero_iff, hA.mem_boundaries] at hclA
  obtain ⟨u, hu_mem, hu_eq⟩ := proj_range_of_eq hA (q + 1) hy_mem hclA
  have hq : q + 1 - 1 = q := by omega
  rw [hq] at hu_mem
  exact ⟨u, hu_mem, hu_eq.symm⟩

private lemma lift_cocycle_diff {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) (hf : DGAlgHom.IsQuasiIso f) (q : ℤ)
    (x₀ : A) (hx₀_mem : x₀ ∈ 𝒜 q) (x_B : B) (hx_B_mem : x_B ∈ ℬ q)
    (hdx : dB (x_B - f x₀) = 0) :
    ∃ x_corr : A, x_corr ∈ 𝒜 q ∧ dA x_corr = 0 ∧
      ∃ p : B, p ∈ ℬ (q - 1) ∧ x_B - f (x₀ + x_corr) = dB p := by
  obtain ⟨z₀, hz₀_eq⟩ :=
    hf.2 (Ideal.Quotient.mk hB.boundaries.asIdeal ⟨x_B - f x₀, hB.mem_cycles.mpr hdx⟩)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z₀
  let x_corr : A := GradedRing.proj 𝒜 q (c : A)
  have hx_corr_mem : x_corr ∈ 𝒜 q := (DirectSum.decompose 𝒜 (c : A) q).property
  have hx_corr_cyc : x_corr ∈ hA.cycles := hA.isHomogeneous_cycles q c.property
  have hdx_corr : dA x_corr = 0 := hA.mem_cycles.mp hx_corr_cyc
  have hsub : x_B - f (x₀ + x_corr) ∈ LinearMap.range dB := by
    have h0 : Ideal.Quotient.mk hB.boundaries.asIdeal
        (⟨x_B - f x₀, hB.mem_cycles.mpr hdx⟩ - f.cyclesMap ⟨x_corr, hx_corr_cyc⟩) = 0 := by
      rw [map_sub, ← DGAlgHom.cohomologyMap_mk]
      have hproj_eq : Ideal.Quotient.mk hA.boundaries.asIdeal ⟨x_corr, hx_corr_cyc⟩ =
          Ideal.Quotient.mk hA.boundaries.asIdeal c := by
        apply hf.1
        rw [hz₀_eq, DGAlgHom.cohomologyMap_mk, eq_comm, ← sub_eq_zero, ← map_sub,
          hB.quotientMk_eq_zero_iff, hB.mem_boundaries]
        have hdiff1 : f (c : A) - (x_B - f x₀) ∈ LinearMap.range dB := by
          have hcl1 : Ideal.Quotient.mk hB.boundaries.asIdeal
              (f.cyclesMap c - ⟨x_B - f x₀, hB.mem_cycles.mpr hdx⟩) = 0 := by
            rw [map_sub, ← DGAlgHom.cohomologyMap_mk, hz₀_eq, sub_self]
          rwa [hB.quotientMk_eq_zero_iff, hB.mem_boundaries, Subalgebra.coe_sub,
            DGAlgHom.cyclesMap_apply_coe] at hcl1
        obtain ⟨β, hβ⟩ := proj_range_of_eq hB q
          (sub_mem (GradedFunLike.map_mem f hx_corr_mem)
            (sub_mem hx_B_mem (GradedFunLike.map_mem f hx₀_mem)))
          (by
            obtain ⟨γ, hγ⟩ := hdiff1
            refine ⟨GradedRing.proj ℬ (q - 1) γ, ?_⟩
            have hcomm : GradedRing.proj ℬ q (dB γ) = dB (GradedRing.proj ℬ (q - 1) γ) := by
              have := hB.isDGLeftModule.map_decompose (q - 1) γ
              have hq : q - 1 + 1 = q := by omega
              rw [hq] at this
              simpa [GradedRing.proj_apply] using this.symm
            rw [← hcomm, hγ, map_sub, gradedProj_map_of_gradedAlgHom]
            change f x_corr - ((DirectSum.decompose ℬ (x_B - f x₀) q) : B) =
              f x_corr - (x_B - f x₀)
            rw [DirectSum.decompose_of_mem_same ℬ
              (sub_mem hx_B_mem (GradedFunLike.map_mem f hx₀_mem))])
        refine ⟨-β, ?_⟩
        rw [map_neg, hβ.2.symm]
        simp only [Subalgebra.coe_sub, DGAlgHom.cyclesMap_apply_coe]
        abel
      rw [hproj_eq, hz₀_eq, sub_self]
    rw [hB.quotientMk_eq_zero_iff, hB.mem_boundaries] at h0
    convert h0 using 1
    simp only [Subalgebra.coe_sub, DGAlgHom.cyclesMap_apply_coe, map_add]
    abel
  obtain ⟨β, hβ_mem, hβ_eq⟩ := proj_range_of_eq hB q
    (sub_mem hx_B_mem (GradedFunLike.map_mem f (add_mem hx₀_mem hx_corr_mem))) hsub
  exact ⟨x_corr, hx_corr_mem, hdx_corr, β, hβ_mem, hβ_eq⟩

/-- **Quasi-isomorphism invariance of triple Massey triviality**: if `f : DGAlgHom hA hB` is a
quasi-isomorphism, then `⟨z₁, z₂, z₃⟩` is trivial on `A` if and only if
`⟨H(f)(z₁), H(f)(z₂), H(f)(z₃)⟩` is trivial on `B`. -/
theorem isTripleMasseyTrivial_iff_of_isQuasiIso {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) (hf : DGAlgHom.IsQuasiIso f) (p₁ p₂ p₃ : ℤ) (z₁ z₂ z₃ : hA.Cohomology) :
    hA.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] ↔
      hB.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃]
        ![f.cohomologyMap z₁, f.cohomologyMap z₂, f.cohomologyMap z₃] := by
  constructor
  · intro htriv
    have hmap := htriv.map f
    have hvec : (fun i : Fin 3 ↦ f.cohomologyMap (![z₁, z₂, z₃] i)) =
        ![f.cohomologyMap z₁, f.cohomologyMap z₂, f.cohomologyMap z₃] := by
      ext i; fin_cases i <;> rfl
    rwa [hvec] at hmap
  · rw [isTripleMasseyTrivial_iff_exists, isTripleMasseyTrivial_iff_exists]
    rintro ⟨a₁', a₂', a₃', u', v', hT', hcoc'⟩
    have hT'_copy := hT'
    rcases hT'_copy with ⟨ha₁'_mem, ha₂'_mem, ha₃'_mem, hu'_mem, hv'_mem,
      ⟨da₁', cla₁'⟩, ⟨da₂', cla₂'⟩, ⟨da₃', cla₃'⟩, hdu', hdv'⟩
    obtain ⟨a₁, ha₁_mem, ha₁, hclass₁⟩ :=
      lift_homogeneous_rep f hf p₁ z₁ a₁' ha₁'_mem da₁' cla₁'
    obtain ⟨a₂, ha₂_mem, ha₂, hclass₂⟩ :=
      lift_homogeneous_rep f hf p₂ z₂ a₂' ha₂'_mem da₂' cla₂'
    obtain ⟨a₃, ha₃_mem, ha₃, hclass₃⟩ :=
      lift_homogeneous_rep f hf p₃ z₃ a₃' ha₃'_mem da₃' cla₃'
    have get_shift (p : ℤ) (a : A) (ha_mem : a ∈ 𝒜 p) (ha : dA a = 0)
        (b : B) (hb_mem : b ∈ ℬ p) (hdb : dB b = 0)
        (heq : Ideal.Quotient.mk hB.boundaries.asIdeal
          ⟨f a, hB.mem_cycles.mpr (by rw [f.map_d, ha, map_zero])⟩ =
          Ideal.Quotient.mk hB.boundaries.asIdeal ⟨b, hB.mem_cycles.mpr hdb⟩) :
        ∃ s : B, s ∈ ℬ (p - 1) ∧ f a - b = dB s := by
      have hsub : f a - b ∈ LinearMap.range dB := by
        have h0 : Ideal.Quotient.mk hB.boundaries.asIdeal
            (⟨f a, hB.mem_cycles.mpr (by rw [f.map_d, ha, map_zero])⟩ -
              ⟨b, hB.mem_cycles.mpr hdb⟩) = 0 := by
          rw [map_sub, heq, sub_self]
        rwa [hB.quotientMk_eq_zero_iff, hB.mem_boundaries] at h0
      exact proj_range_of_eq hB p (sub_mem (GradedFunLike.map_mem f ha_mem) hb_mem) hsub
    have hcyc_eq (a : A) (ha : dA a = 0) :
        f.cyclesMap ⟨a, hA.mem_cycles.mpr ha⟩ =
          ⟨f a, hB.mem_cycles.mpr (by rw [f.map_d, ha, map_zero])⟩ :=
      Subtype.ext (DGAlgHom.cyclesMap_apply_coe f _)
    obtain ⟨s₁, hs₁_mem, hs₁⟩ := get_shift p₁ a₁ ha₁_mem ha₁ a₁' ha₁'_mem da₁'
      (by rw [← hcyc_eq a₁ ha₁, ← DGAlgHom.cohomologyMap_mk, hclass₁, cla₁'])
    obtain ⟨s₂, hs₂_mem, hs₂⟩ := get_shift p₂ a₂ ha₂_mem ha₂ a₂' ha₂'_mem da₂'
      (by rw [← hcyc_eq a₂ ha₂, ← DGAlgHom.cohomologyMap_mk, hclass₂, cla₂'])
    obtain ⟨s₃, hs₃_mem, hs₃⟩ := get_shift p₃ a₃ ha₃_mem ha₃ a₃' ha₃'_mem da₃'
      (by rw [← hcyc_eq a₃ ha₃, ← DGAlgHom.cohomologyMap_mk, hclass₃, cla₃'])
    obtain ⟨hu_B_mem, hv_B_mem, hdu_B, hdv_B, hcoc_B_exact⟩ :=
      tripleMassey_coboundary_shift hT' (f a₁) (f a₂) (f a₃)
        (GradedFunLike.map_mem f ha₁_mem) (GradedFunLike.map_mem f ha₂_mem)
        (GradedFunLike.map_mem f ha₃_mem)
        (by rw [f.map_d, ha₁, map_zero]) (by rw [f.map_d, ha₂, map_zero])
        (by rw [f.map_d, ha₃, map_zero])
        s₁ s₂ s₃ hs₁_mem hs₂_mem hs₃_mem hs₁ hs₂ hs₃ hcoc'
    let u_B : B :=
      u' + signR R p₁ • (s₁ * f a₂ + signR R p₁ • (a₁' * s₂))
    let v_B : B :=
      v' + signR R p₂ • (s₂ * f a₃ + signR R p₂ • (a₂' * s₃))
    obtain ⟨u₀, hu₀_mem, hdu₀⟩ := lift_homogeneous_primitive f hf (p₁ + p₂ - 1)
      (signR R p₁ • (a₁ * a₂))
      (by
        have hp : p₁ + p₂ - 1 + 1 = p₁ + p₂ := by omega
        rw [hp]
        exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded ha₁_mem ha₂_mem))
      (by rw [map_smul, hA.leibniz ha₁_mem, ha₁, ha₂, zero_mul, mul_zero, smul_zero,
        add_zero, smul_zero])
      u_B (by rw [hdu_B, map_smul, map_mul])
    obtain ⟨v₀, hv₀_mem, hdv₀⟩ := lift_homogeneous_primitive f hf (p₂ + p₃ - 1)
      (signR R p₂ • (a₂ * a₃))
      (by
        have hp : p₂ + p₃ - 1 + 1 = p₂ + p₃ := by omega
        rw [hp]
        exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded ha₂_mem ha₃_mem))
      (by rw [map_smul, hA.leibniz ha₂_mem, ha₂, ha₃, zero_mul, mul_zero, smul_zero,
        add_zero, smul_zero])
      v_B (by rw [hdv_B, map_smul, map_mul])
    obtain ⟨u_corr, hu_corr_mem, hdu_corr, pu, hpu_mem, hpu⟩ :=
      lift_cocycle_diff f hf (p₁ + p₂ - 1) u₀ hu₀_mem u_B hu_B_mem
        (by rw [map_sub, hdu_B, f.map_d, hdu₀, map_smul, map_mul, sub_self])
    obtain ⟨v_corr, hv_corr_mem, hdv_corr, pv, hpv_mem, hpv⟩ :=
      lift_cocycle_diff f hf (p₂ + p₃ - 1) v₀ hv₀_mem v_B hv_B_mem
        (by rw [map_sub, hdv_B, f.map_d, hdv₀, map_smul, map_mul, sub_self])
    have hT : hA.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ (u₀ + u_corr) (v₀ + v_corr) :=
      ⟨ha₁_mem, ha₂_mem, ha₃_mem,
       add_mem hu₀_mem hu_corr_mem, add_mem hv₀_mem hv_corr_mem,
       ⟨ha₁, hclass₁⟩, ⟨ha₂, hclass₂⟩, ⟨ha₃, hclass₃⟩,
       by rw [map_add, hdu₀, hdu_corr, add_zero]; rfl,
       by rw [map_add, hdv₀, hdv_corr, add_zero]; rfl⟩
    refine ⟨a₁, a₂, a₃, u₀ + u_corr, v₀ + v_corr, hT, ?_⟩
    have hclA : Ideal.Quotient.mk hA.boundaries.asIdeal
        ⟨hA.tripleMasseyCocycle p₁ p₂ a₁ a₃ (u₀ + u_corr) (v₀ + v_corr),
          by rw [← masseyCocycle_tripleToMatrix]
             exact (isTripleMasseySystem_to_matrix hT).cocycle_mem_cycles⟩ = 0 := by
      apply hf.1
      rw [map_zero, DGAlgHom.cohomologyMap_mk, hB.quotientMk_eq_zero_iff, hB.mem_boundaries]
      obtain ⟨w_B, hw_B⟩ := hcoc_B_exact
      have hfa₁ : dB (f a₁) = 0 := by rw [f.map_d, ha₁, map_zero]
      have hfa₃ : dB (f a₃) = 0 := by rw [f.map_d, ha₃, map_zero]
      refine ⟨w_B - (f a₁ * pv) - (signR R (p₁ + p₂ - 1) • (pu * f a₃)), ?_⟩
      have hd_pv : dB (f a₁ * pv) = signR R p₁ • (f a₁ * (v_B - f (v₀ + v_corr))) := by
        rw [hB.leibniz (GradedFunLike.map_mem f ha₁_mem), hfa₁, zero_mul, zero_add, hpv]
        dsimp [signR]
        rw [Int.cast_smul_eq_zsmul R]
        rfl
      have hd_pu : dB (pu * f a₃) = (u_B - f (u₀ + u_corr)) * f a₃ := by
        rw [hB.leibniz hpu_mem, hfa₃, mul_zero, smul_zero, add_zero, hpu]
      rw [map_sub, map_sub, hw_B, hd_pv, map_smul, hd_pu]
      dsimp only [u_B, v_B]
      simp only [DGAlgHom.cyclesMap_apply_coe, tripleMasseyCocycle_def, map_add, map_smul,
        map_mul, negOnePow_cast_smul_eq_signR (R := R), mul_sub, sub_mul, smul_sub]
      abel
    rw [hA.quotientMk_eq_zero_iff, hA.mem_boundaries] at hclA
    exact hclA

end QuasiIsoInvariance

section FormalityVanishing

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}

private lemma allTripleMasseyTrivial_iff_of_hasDGQuasiIsoZigZag
    {B : Type uA} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
    {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (hz : HasDGQuasiIsoZigZag hA hB) :
    (∀ p₁ p₂ p₃ z₁ z₂ z₃,
      IsMasseyDefined hA (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] →
        IsMasseyTrivial hA (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃]) ↔
    (∀ p₁ p₂ p₃ z₁ z₂ z₃,
      IsMasseyDefined hB (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] →
        IsMasseyTrivial hB (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃]) := by
  induction hz with
  | refl _ => exact Iff.rfl
  | @of_hom A₁ B₁ _ _ _ _ 𝒜₁ ℬ₁ _ _ d₁ d₂ h₁ h₂ f hf =>
    constructor
    · intro hAll p₁ p₂ p₃ z₁ z₂ z₃ hdef
      obtain ⟨w₁, hw₁⟩ := hf.2 z₁
      obtain ⟨w₂, hw₂⟩ := hf.2 z₂
      obtain ⟨w₃, hw₃⟩ := hf.2 z₃
      have hdef' : h₁.IsMasseyDefined (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![w₁, w₂, w₃] := by
        rw [isMasseyDefined_iff] at hdef ⊢
        obtain ⟨a', hS'⟩ := hdef
        have hT' := matrix_to_isTripleMasseySystem hS'
        have hT'_copy := hT'
        rcases hT'_copy with ⟨ha₁'_mem, ha₂'_mem, ha₃'_mem, hu'_mem, hv'_mem,
          ⟨da₁', cla₁'⟩, ⟨da₂', cla₂'⟩, ⟨da₃', cla₃'⟩, hdu', hdv'⟩
        obtain ⟨a₁, ha₁_mem, ha₁, hcl₁⟩ :=
          lift_homogeneous_rep f hf p₁ w₁ (a' 0 0) ha₁'_mem da₁' (cla₁'.trans hw₁.symm)
        obtain ⟨a₂, ha₂_mem, ha₂, hcl₂⟩ :=
          lift_homogeneous_rep f hf p₂ w₂ (a' 1 1) ha₂'_mem da₂' (cla₂'.trans hw₂.symm)
        obtain ⟨a₃, ha₃_mem, ha₃, hcl₃⟩ :=
          lift_homogeneous_rep f hf p₃ w₃ (a' 2 2) ha₃'_mem da₃' (cla₃'.trans hw₃.symm)
        have get_shift (p : ℤ) (a : A₁) (ha_mem : a ∈ 𝒜₁ p) (ha : d₁ a = 0)
            (b : B₁) (hb_mem : b ∈ ℬ₁ p) (hdb : d₂ b = 0)
            (heq : Ideal.Quotient.mk h₂.boundaries.asIdeal
              ⟨f a, h₂.mem_cycles.mpr (by rw [f.map_d, ha, map_zero])⟩ =
              Ideal.Quotient.mk h₂.boundaries.asIdeal ⟨b, h₂.mem_cycles.mpr hdb⟩) :
            ∃ s : B₁, s ∈ ℬ₁ (p - 1) ∧ f a - b = d₂ s := by
          have hsub : f a - b ∈ LinearMap.range d₂ := by
            have h0 : Ideal.Quotient.mk h₂.boundaries.asIdeal
                (⟨f a, h₂.mem_cycles.mpr (by rw [f.map_d, ha, map_zero])⟩ -
                  ⟨b, h₂.mem_cycles.mpr hdb⟩) = 0 := by
              rw [map_sub, heq, sub_self]
            rwa [h₂.quotientMk_eq_zero_iff, h₂.mem_boundaries] at h0
          exact proj_range_of_eq h₂ p (sub_mem (GradedFunLike.map_mem f ha_mem) hb_mem) hsub
        have hcyc_eq (a : A₁) (ha : d₁ a = 0) :
            f.cyclesMap ⟨a, h₁.mem_cycles.mpr ha⟩ =
              ⟨f a, h₂.mem_cycles.mpr (by rw [f.map_d, ha, map_zero])⟩ :=
          Subtype.ext (DGAlgHom.cyclesMap_apply_coe f _)
        obtain ⟨s₁, hs₁_mem, hs₁⟩ := get_shift p₁ a₁ ha₁_mem ha₁ (a' 0 0) ha₁'_mem da₁'
          (by rw [← hcyc_eq a₁ ha₁, ← DGAlgHom.cohomologyMap_mk, hcl₁, hw₁, cla₁'])
        obtain ⟨s₂, hs₂_mem, hs₂⟩ := get_shift p₂ a₂ ha₂_mem ha₂ (a' 1 1) ha₂'_mem da₂'
          (by rw [← hcyc_eq a₂ ha₂, ← DGAlgHom.cohomologyMap_mk, hcl₂, hw₂, cla₂'])
        obtain ⟨s₃, hs₃_mem, hs₃⟩ := get_shift p₃ a₃ ha₃_mem ha₃ (a' 2 2) ha₃'_mem da₃'
          (by rw [← hcyc_eq a₃ ha₃, ← DGAlgHom.cohomologyMap_mk, hcl₃, hw₃, cla₃'])
        obtain ⟨_, _, hdu_B, hdv_B⟩ :=
          tripleMassey_coboundary_shift_aux hT' (f a₁) (f a₂) (f a₃)
            (GradedFunLike.map_mem f ha₁_mem) (GradedFunLike.map_mem f ha₂_mem)
            (GradedFunLike.map_mem f ha₃_mem)
            (by rw [f.map_d, ha₂, map_zero]) (by rw [f.map_d, ha₃, map_zero])
            s₁ s₂ s₃ hs₁_mem hs₂_mem hs₃_mem hs₁ hs₂ hs₃
        let u_B : B₁ :=
          a' 0 1 + signR R p₁ • (s₁ * f a₂ + signR R p₁ • (a' 0 0 * s₂))
        let v_B : B₁ :=
          a' 1 2 + signR R p₂ • (s₂ * f a₃ + signR R p₂ • (a' 1 1 * s₃))
        obtain ⟨u, hu_mem, hdu⟩ := lift_homogeneous_primitive f hf (p₁ + p₂ - 1)
          (signR R p₁ • (a₁ * a₂))
          (by
            have hp : p₁ + p₂ - 1 + 1 = p₁ + p₂ := by omega
            rw [hp]
            exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded ha₁_mem ha₂_mem))
          (by
            dsimp [signR]
            rw [map_smul, h₁.leibniz ha₁_mem, ha₁, ha₂, zero_mul, mul_zero, smul_zero,
              add_zero, smul_zero])
          u_B (by rw [hdu_B, map_smul, map_mul])
        obtain ⟨v, hv_mem, hdv⟩ := lift_homogeneous_primitive f hf (p₂ + p₃ - 1)
          (signR R p₂ • (a₂ * a₃))
          (by
            have hp : p₂ + p₃ - 1 + 1 = p₂ + p₃ := by omega
            rw [hp]
            exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded ha₂_mem ha₃_mem))
          (by
            dsimp [signR]
            rw [map_smul, h₁.leibniz ha₂_mem, ha₂, ha₃, zero_mul, mul_zero, smul_zero,
              add_zero, smul_zero])
          v_B (by rw [hdv_B, map_smul, map_mul])
        have hT : h₁.IsTripleMasseySystem p₁ p₂ p₃ w₁ w₂ w₃ a₁ a₂ a₃ u v :=
          ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
           ⟨ha₁, hcl₁⟩, ⟨ha₂, hcl₂⟩, ⟨ha₃, hcl₃⟩, hdu, hdv⟩
        exact ⟨tripleToMatrix a₁ a₂ a₃ u v, isTripleMasseySystem_to_matrix hT⟩
      have htriv' := hAll p₁ p₂ p₃ w₁ w₂ w₃ hdef'
      have htrivB := (isTripleMasseyTrivial_iff_of_isQuasiIso f hf p₁ p₂ p₃ w₁ w₂ w₃).mp htriv'
      rwa [hw₁, hw₂, hw₃] at htrivB
    · intro hAll p₁ p₂ p₃ z₁ z₂ z₃ hdef
      have hdef' : h₂.IsMasseyDefined (by omega : 2 ≤ 3) ![p₁, p₂, p₃]
          ![f.cohomologyMap z₁, f.cohomologyMap z₂, f.cohomologyMap z₃] := by
        obtain ⟨c, hc⟩ := hdef
        refine ⟨f.cohomologyMap c, ?_⟩
        have hvec : (fun i : Fin 3 ↦ f.cohomologyMap (![z₁, z₂, z₃] i)) =
            ![f.cohomologyMap z₁, f.cohomologyMap z₂, f.cohomologyMap z₃] := by
          ext i; fin_cases i <;> rfl
        rw [← hvec]
        exact f.map_mem_masseyProduct hc
      exact (isTripleMasseyTrivial_iff_of_isQuasiIso f hf p₁ p₂ p₃ z₁ z₂ z₃).mpr
        (hAll _ _ _ _ _ _ hdef')
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Vanishing of triple Massey products on formal DG algebras**: on any formal DG algebra
(`TauCeti.IsDGAlgebra.IsFormal`), every well-defined triple Massey product of homogeneous classes
is trivial. -/
theorem IsFormal.isTripleMasseyTrivial {hA : IsDGAlgebra 𝒜 dA} (hform : hA.IsFormal)
    (p₁ p₂ p₃ : ℤ) (z₁ z₂ z₃ : hA.Cohomology)
    (hdef : hA.IsMasseyDefined (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃]) :
    hA.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] :=
  (allTripleMasseyTrivial_iff_of_hasDGQuasiIsoZigZag hform).mpr
    (fun _ _ _ _ _ _ hdef0 ↦ isMasseyTrivial_of_zero (hn := by omega) hdef0) p₁ p₂ p₃ z₁ z₂ z₃ hdef

end FormalityVanishing

section FieldExtensionPersistence

variable {K : Type uK} {F : Type uF} {A : Type uA}
  [Field K] [Field F] [Algebra K F] [Ring A] [Algebra K A]
  {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A}

private lemma exists_field_retraction :
    ∃ π : F →ₗ[K] K, π 1 = 1 := by
  let f1 : K →ₗ[K] F := LinearMap.toSpanSingleton K F (1 : F)
  have hinj : Function.Injective f1 := by
    intro a b hab
    have h1 : a • (1 : F) = b • (1 : F) := hab
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
    exact RingHom.injective (algebraMap K F) h1
  let e : K ≃ₗ[K] LinearMap.range f1 := LinearEquiv.ofInjective f1 hinj
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f1)
  refine ⟨e.symm.toLinearMap.comp (Submodule.projectionOnto (LinearMap.range f1) Q hQ), ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hmem : (1 : F) ∈ LinearMap.range f1 := ⟨1, by simp [f1]⟩
  have hproj : Submodule.projectionOnto (LinearMap.range f1) Q hQ (1 : F) = ⟨1, hmem⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨1, hmem⟩
  have h1 : e 1 = ⟨1, hmem⟩ := Subtype.ext (by simp [e, f1])
  rw [hproj, ← h1]
  exact e.symm_apply_apply 1

/-- **Persistence of non-trivial triple Massey products under arbitrary field extensions**:
for any field extension `F / K` and any DG `K`-algebra `hA`, the triple Massey product
`⟨z₁, z₂, z₃⟩` is trivial on `A` if and only if its base change is trivial on `F ⊗[K] A`. -/
theorem isTripleMasseyTrivial_baseChange_iff (hA : IsDGAlgebra 𝒜 d) (p₁ p₂ p₃ : ℤ)
    (z₁ z₂ z₃ : hA.Cohomology) :
    hA.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] ↔
      (hA.baseChange F).IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃]
        ![hA.baseChangeCohomologyMap F z₁,
          hA.baseChangeCohomologyMap F z₂,
          hA.baseChangeCohomologyMap F z₃] := by
  constructor
  · intro htriv
    have hmap := htriv.baseChange F
    have hvec : (fun i : Fin 3 ↦ hA.baseChangeCohomologyMap F (![z₁, z₂, z₃] i)) =
        ![hA.baseChangeCohomologyMap F z₁,
          hA.baseChangeCohomologyMap F z₂,
          hA.baseChangeCohomologyMap F z₃] := by
      ext i; fin_cases i <;> rfl
    rwa [hvec] at hmap
  · rw [isTripleMasseyTrivial_iff_exists, isTripleMasseyTrivial_iff_exists]
    rintro ⟨a₁', a₂', a₃', u', v', hT', hcoc'⟩
    have hT'_copy := hT'
    rcases hT'_copy with ⟨ha₁'_mem, ha₂'_mem, ha₃'_mem, hu'_mem, hv'_mem,
      ⟨da₁', cla₁'⟩, ⟨da₂', cla₂'⟩, ⟨da₃', cla₃'⟩, hdu', hdv'⟩
    obtain ⟨π, hπ⟩ := exists_field_retraction (K := K) (F := F)
    let proj : F ⊗[K] A →ₗ[K] A :=
      (TensorProduct.lid K A).toLinearMap.comp (LinearMap.rTensor A π)
    have hproj_tmul (c : F) (a : A) : proj (c ⊗ₜ[K] a) = π c • a := by simp [proj]
    have hproj_one (a : A) : proj ((1 : F) ⊗ₜ[K] a) = a := by rw [hproj_tmul, hπ, one_smul]
    have hproj_d (x : F ⊗[K] A) : proj (d.baseChange F x) = d (proj x) := by
      induction x with
      | tmul c a => rw [LinearMap.baseChange_tmul, hproj_tmul, hproj_tmul, map_smul]
      | add x y hx hy =>
        rw [map_add (d.baseChange F), map_add proj, map_add proj, hx, hy, map_add d]
    have hproj_mul_left (a : A) (x : F ⊗[K] A) : proj (((1 : F) ⊗ₜ[K] a) * x) = a * proj x := by
      induction x with
      | tmul c b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hproj_tmul, hproj_tmul, mul_smul_comm]
      | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
    have hproj_mul_right (x : F ⊗[K] A) (a : A) : proj (x * ((1 : F) ⊗ₜ[K] a)) = proj x * a := by
      induction x with
      | tmul c b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hproj_tmul, hproj_tmul, smul_mul_assoc]
      | add x y hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
    have hproj_sign (k : ℤ) (x : F ⊗[K] A) : proj (signR F k • x) = signR K k • proj x := by
      have hsign : signR F k = algebraMap K F (signR K k) := by dsimp [signR]; simp
      rw [hsign, IsScalarTower.algebraMap_smul F (signR K k) x, map_smul]
    have hproj_mem {q : ℤ} {x : F ⊗[K] A} (hx : x ∈ (𝒜 q).baseChange F) : proj x ∈ 𝒜 q := by
      obtain ⟨y, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx
      clear hx
      induction y with
      | tmul c a =>
        simpa [Submodule.coe_toBaseChange_tmul, hproj_tmul] using
          Submodule.smul_mem _ (π c) a.property
      | add x y hxx hyy =>
        simp only [Submodule.coe_add, map_add]
        exact add_mem hxx hyy
    obtain ⟨c₁, hc₁⟩ := Ideal.Quotient.mk_surjective z₁
    obtain ⟨c₂, hc₂⟩ := Ideal.Quotient.mk_surjective z₂
    obtain ⟨c₃, hc₃⟩ := Ideal.Quotient.mk_surjective z₃
    have get_rep_baseChange (p : ℤ) (z : hA.Cohomology) (c : hA.cycles)
        (hc : Ideal.Quotient.mk hA.boundaries.asIdeal c = z)
        (b' : F ⊗[K] A) (hb'_mem : b' ∈ (𝒜 p).baseChange F) (hdb' : d.baseChange F b' = 0)
        (hcl' : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
          ⟨b', (hA.baseChange F).mem_cycles.mpr hdb'⟩ =
          hA.baseChangeCohomologyMap F z) :
        ∃ a : A, a ∈ 𝒜 p ∧ ∃ ha : d a = 0,
          Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a, hA.mem_cycles.mpr ha⟩ = z := by
      let a : A := GradedRing.proj 𝒜 p (c : A)
      have ha_mem : a ∈ 𝒜 p := (DirectSum.decompose 𝒜 (c : A) p).property
      have ha_cyc : a ∈ hA.cycles := hA.isHomogeneous_cycles p c.property
      refine ⟨a, ha_mem, hA.mem_cycles.mp ha_cyc, ?_⟩
      rw [← hc, eq_comm, ← sub_eq_zero, ← map_sub, hA.quotientMk_eq_zero_iff, hA.mem_boundaries]
      have hsub' : (1 : F) ⊗ₜ[K] (c : A) - b' ∈ LinearMap.range (d.baseChange F) := by
        have h0 : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
            (⟨(1 : F) ⊗ₜ[K] (c : A), (hA.baseChange F).mem_cycles.mpr
              (by rw [LinearMap.baseChange_tmul, hA.mem_cycles.mp c.property,
                TensorProduct.tmul_zero])⟩ -
              ⟨b', (hA.baseChange F).mem_cycles.mpr hdb'⟩) = 0 := by
          rw [map_sub, ← baseChangeCohomologyMap_mk, hc, hcl', sub_self]
        rwa [(hA.baseChange F).quotientMk_eq_zero_iff, (hA.baseChange F).mem_boundaries] at h0
      obtain ⟨β', hβ'⟩ := hsub'
      refine ⟨proj β' - GradedRing.proj 𝒜 (p - 1) (proj β'), ?_⟩
      have hcomm : GradedRing.proj 𝒜 p (d (proj β')) = d (GradedRing.proj 𝒜 (p - 1) (proj β')) := by
        have := hA.isDGLeftModule.map_decompose (p - 1) (proj β')
        have hp : p - 1 + 1 = p := by omega
        rw [hp] at this
        simpa [GradedRing.proj_apply] using this.symm
      rw [map_sub, ← hcomm, ← hproj_d, hβ', map_sub, hproj_one, map_sub (GradedRing.proj 𝒜 p)]
      change ((c : A) - proj b') -
        ((GradedRing.proj 𝒜 p) (c : A) - ((DirectSum.decompose 𝒜 (proj b') p) : A)) =
        (c : A) - a
      rw [DirectSum.decompose_of_mem_same 𝒜 (hproj_mem hb'_mem)]
      dsimp [a]
      abel
    obtain ⟨a₁, ha₁_mem, ha₁, hclass₁⟩ :=
      get_rep_baseChange p₁ z₁ c₁ hc₁ a₁' ha₁'_mem da₁' cla₁'
    obtain ⟨a₂, ha₂_mem, ha₂, hclass₂⟩ :=
      get_rep_baseChange p₂ z₂ c₂ hc₂ a₂' ha₂'_mem da₂' cla₂'
    obtain ⟨a₃, ha₃_mem, ha₃, hclass₃⟩ :=
      get_rep_baseChange p₃ z₃ c₃ hc₃ a₃' ha₃'_mem da₃' cla₃'
    have get_shift' (p : ℤ) (a : A) (ha_mem : a ∈ 𝒜 p) (ha : d a = 0)
        (b' : F ⊗[K] A) (hb'_mem : b' ∈ (𝒜 p).baseChange F) (hdb' : d.baseChange F b' = 0)
        (heq : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
          ⟨(1 : F) ⊗ₜ[K] a, (hA.baseChange F).mem_cycles.mpr
            (by rw [LinearMap.baseChange_tmul, ha, TensorProduct.tmul_zero])⟩ =
          Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
            ⟨b', (hA.baseChange F).mem_cycles.mpr hdb'⟩) :
        ∃ s' : F ⊗[K] A,
          s' ∈ (𝒜 (p - 1)).baseChange F ∧ (1 : F) ⊗ₜ[K] a - b' = d.baseChange F s' := by
      have hsub : (1 : F) ⊗ₜ[K] a - b' ∈ LinearMap.range (d.baseChange F) := by
        have h0 : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
            (⟨(1 : F) ⊗ₜ[K] a, (hA.baseChange F).mem_cycles.mpr
              (by rw [LinearMap.baseChange_tmul, ha, TensorProduct.tmul_zero])⟩ -
              ⟨b', (hA.baseChange F).mem_cycles.mpr hdb'⟩) = 0 := by
          rw [map_sub, heq, sub_self]
        rwa [(hA.baseChange F).quotientMk_eq_zero_iff, (hA.baseChange F).mem_boundaries] at h0
      exact proj_range_of_eq (hA.baseChange F) p
        (sub_mem (Submodule.tmul_mem_baseChange_of_mem (1 : F) ha_mem) hb'_mem) hsub
    obtain ⟨s₁, hs₁_mem, hs₁⟩ := get_shift' p₁ a₁ ha₁_mem ha₁ a₁' ha₁'_mem da₁'
      (by
        have hmk1 : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
            ⟨(1 : F) ⊗ₜ[K] a₁, (hA.baseChange F).mem_cycles.mpr
              (by rw [LinearMap.baseChange_tmul, ha₁, TensorProduct.tmul_zero])⟩ =
            hA.baseChangeCohomologyMap F (Ideal.Quotient.mk hA.boundaries.asIdeal
              ⟨a₁, hA.mem_cycles.mpr ha₁⟩) := rfl
        rw [hmk1, hclass₁, cla₁'])
    obtain ⟨s₂, hs₂_mem, hs₂⟩ := get_shift' p₂ a₂ ha₂_mem ha₂ a₂' ha₂'_mem da₂'
      (by
        have hmk2 : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
            ⟨(1 : F) ⊗ₜ[K] a₂, (hA.baseChange F).mem_cycles.mpr
              (by rw [LinearMap.baseChange_tmul, ha₂, TensorProduct.tmul_zero])⟩ =
            hA.baseChangeCohomologyMap F (Ideal.Quotient.mk hA.boundaries.asIdeal
              ⟨a₂, hA.mem_cycles.mpr ha₂⟩) := rfl
        rw [hmk2, hclass₂, cla₂'])
    obtain ⟨s₃, hs₃_mem, hs₃⟩ := get_shift' p₃ a₃ ha₃_mem ha₃ a₃' ha₃'_mem da₃'
      (by
        have hmk3 : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
            ⟨(1 : F) ⊗ₜ[K] a₃, (hA.baseChange F).mem_cycles.mpr
              (by rw [LinearMap.baseChange_tmul, ha₃, TensorProduct.tmul_zero])⟩ =
            hA.baseChangeCohomologyMap F (Ideal.Quotient.mk hA.boundaries.asIdeal
              ⟨a₃, hA.mem_cycles.mpr ha₃⟩) := rfl
        rw [hmk3, hclass₃, cla₃'])
    obtain ⟨hu_B_mem, hv_B_mem, hdu_B, hdv_B, hcoc_B_exact⟩ :=
      tripleMassey_coboundary_shift hT'
        ((1 : F) ⊗ₜ[K] a₁) ((1 : F) ⊗ₜ[K] a₂) ((1 : F) ⊗ₜ[K] a₃)
        (Submodule.tmul_mem_baseChange_of_mem (1 : F) ha₁_mem)
        (Submodule.tmul_mem_baseChange_of_mem (1 : F) ha₂_mem)
        (Submodule.tmul_mem_baseChange_of_mem (1 : F) ha₃_mem)
        (by rw [LinearMap.baseChange_tmul, ha₁, TensorProduct.tmul_zero])
        (by rw [LinearMap.baseChange_tmul, ha₂, TensorProduct.tmul_zero])
        (by rw [LinearMap.baseChange_tmul, ha₃, TensorProduct.tmul_zero])
        s₁ s₂ s₃ hs₁_mem hs₂_mem hs₃_mem hs₁ hs₂ hs₃ hcoc'
    let u_B : F ⊗[K] A :=
      u' + signR F p₁ • (s₁ * ((1 : F) ⊗ₜ[K] a₂) + signR F p₁ • (a₁' * s₂))
    let v_B : F ⊗[K] A :=
      v' + signR F p₂ • (s₂ * ((1 : F) ⊗ₜ[K] a₃) + signR F p₂ • (a₂' * s₃))
    obtain ⟨Φ, hΦ⟩ := hcoc_B_exact
    refine ⟨a₁, a₂, a₃, proj u_B, proj v_B,
      ⟨ha₁_mem, ha₂_mem, ha₃_mem, hproj_mem hu_B_mem, hproj_mem hv_B_mem,
       ⟨ha₁, hclass₁⟩, ⟨ha₂, hclass₂⟩, ⟨ha₃, hclass₃⟩,
       by rw [← hproj_d, hdu_B, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hproj_sign,
         hproj_one]; rfl,
       by rw [← hproj_d, hdv_B, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hproj_sign,
         hproj_one]; rfl⟩,
      ⟨proj Φ, ?_⟩⟩
    rw [← hproj_d, hΦ, map_add]
    dsimp [tripleMasseyCocycle]
    change proj (signR F p₁ • (((1 : F) ⊗ₜ[K] a₁) * v_B)) +
      proj (signR F (p₁ + p₂ - 1) • (u_B * ((1 : F) ⊗ₜ[K] a₃))) = _
    rw [hproj_sign, hproj_sign, hproj_mul_left, hproj_mul_right]
    rfl

end FieldExtensionPersistence

end TauCeti.IsDGAlgebra
