module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.Quantum.Measurement.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Separable Quantum States, Maximally Entangled States, and the Fully Entangled Fraction

For finite-dimensional bipartite and multipartite Hilbert spaces, this module develops the convex
set of separable density matrices, entangled and absolutely separable quantum states, the
canonical maximally entangled vector and rank-one Bell projector together with its local-unitary
orbit, the variational fully entangled fraction, and the Horodecki separability bound.

All results are proved under standard Lean axioms.

## Main declarations

- `Matrix.IsSeparableDensity`,
  `Matrix.IsDensityMatrix.isSeparableDensity_kronecker`,
  `Matrix.IsSeparableDensity.isDensityMatrix`, `Matrix.convex_setOf_isSeparableDensity`.
- `Matrix.IsEntangledDensity`, `Matrix.IsAbsolutelySeparableDensity`,
  `Matrix.IsAbsolutelySeparableDensity.isSeparableDensity`,
  `Matrix.convex_setOf_isAbsolutelySeparableDensity`,
  `Matrix.isAbsolutelySeparableDensity_inv_card_smul_one`.
- `Matrix.IsMultipartiteSeparableDensity`,
  `Matrix.IsDensityMatrix.isMultipartiteSeparableDensity_piKronecker`,
  `Matrix.IsMultipartiteSeparableDensity.isDensityMatrix`,
  `Matrix.convex_setOf_isMultipartiteSeparableDensity`.
- `Matrix.maxEntangledVec`, `Matrix.maxEntangledProj`, `Matrix.localUnitaryBellVec`,
  `Matrix.localUnitaryBellProj`, `Matrix.IsMaxEntangledPureState`,
  `Matrix.fullyEntangledFraction`.
- `Matrix.le_fullyEntangledFraction`, `Matrix.fullyEntangledFraction_le_iff`,
  `Matrix.fullyEntangledFraction_eq_of_le_of_exists`,
  `Matrix.fullyEntangledFraction_conj_kronecker_unitary`,
  `Matrix.IsDensityMatrix.fullyEntangledFraction_nonneg`,
  `Matrix.IsDensityMatrix.fullyEntangledFraction_le_maxEigenvalue`,
  `Matrix.IsDensityMatrix.fullyEntangledFraction_le_one`,
  `Matrix.fullyEntangledFraction_maxEntangledProj`.
- `Matrix.fullyEntangledFraction_kronecker_le_inv_card`,
  `Matrix.IsSeparableDensity.fullyEntangledFraction_le_inv_card`,
  `Matrix.IsDensityMatrix.isEntangledDensity_of_inv_card_lt_fullyEntangledFraction`,
  `Matrix.isEntangledDensity_maxEntangledProj`.

## Formalization Notes

None.

## References

* Narayan S Iyer, Shraddha Sharma, *Quantum-Kaniadakis entropy as a measure of quantum
  correlations through implicit bounds*, arXiv:2510.07241 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Matrix

/-! ### Part 1: Separable, Entangled, and Absolutely Separable Density Matrices -/

section SeparableStates

private lemma isDensityMatrix_convex_sum {𝕜 α : Type*} [RCLike 𝕜] [Fintype α] {r : ℕ}
    {w : Fin r → ℝ} {σ : Fin r → Matrix α α 𝕜} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hσ : ∀ i, (σ i).IsDensityMatrix) :
    (∑ i, (w i : 𝕜) • σ i).IsDensityMatrix := by
  have hsmul (i : Fin r) : (w i : 𝕜) • σ i = w i • σ i := by
    ext p q
    simp [RCLike.real_smul_eq_coe_mul]
  simp_rw [hsmul]
  refine isDensityMatrix_iff.mpr ⟨posSemidef_sum _ fun i _ ↦ (hσ i).posSemidef.smul (hw0 i), ?_⟩
  rw [trace_sum]
  calc
    ∑ i, (w i • σ i).trace = ∑ i, (w i : 𝕜) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [trace_smul, (hσ i).trace, RCLike.real_smul_eq_coe_mul, mul_one]
    _ = ((∑ i, w i : ℝ) : 𝕜) := (RCLike.ofReal_sum _ _).symm
    _ = 1 := by rw [hw1, RCLike.ofReal_one]

/-- A bipartite matrix `ρ : Matrix (m × n) (m × n) ℂ` is a *separable density matrix* if it is a
finite convex combination of product density matrices `ρA i ⊗ₖ ρB i`. -/
def IsSeparableDensity {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (r : ℕ) (w : Fin r → ℝ) (ρA : Fin r → Matrix m m ℂ) (ρB : Fin r → Matrix n n ℂ),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, (ρA i).IsDensityMatrix) ∧
      (∀ i, (ρB i).IsDensityMatrix) ∧ ρ = ∑ i, (w i : ℂ) • (ρA i ⊗ₖ ρB i)

theorem isSeparableDensity_def {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ρ.IsSeparableDensity =
      ∃ (r : ℕ) (w : Fin r → ℝ) (ρA : Fin r → Matrix m m ℂ) (ρB : Fin r → Matrix n n ℂ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, (ρA i).IsDensityMatrix) ∧
          (∀ i, (ρB i).IsDensityMatrix) ∧ ρ = ∑ i, (w i : ℂ) • (ρA i ⊗ₖ ρB i) := by rfl

theorem isSeparableDensity_iff {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} :
    ρ.IsSeparableDensity ↔
      ∃ (r : ℕ) (w : Fin r → ℝ) (ρA : Fin r → Matrix m m ℂ) (ρB : Fin r → Matrix n n ℂ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, (ρA i).IsDensityMatrix) ∧
          (∀ i, (ρB i).IsDensityMatrix) ∧ ρ = ∑ i, (w i : ℂ) • (ρA i ⊗ₖ ρB i) := by rfl

/-- Every separable bipartite state is a density matrix. -/
theorem IsSeparableDensity.isDensityMatrix {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hsep : ρ.IsSeparableDensity) :
    ρ.IsDensityMatrix := by
  obtain ⟨r, w, ρA, ρB, hw0, hw1, hA, hB, rfl⟩ := isSeparableDensity_iff.mp hsep
  exact isDensityMatrix_convex_sum hw0 hw1 fun i ↦
    PaperLib.Matrix.IsDensityMatrix.kronecker (hA i) (hB i)

/-- Every product state `ρA ⊗ₖ ρB` of density matrices `ρA` and `ρB` is separable. -/
theorem IsDensityMatrix.isSeparableDensity_kronecker {m n : Type*} [Fintype m] [Fintype n]
    {ρA : Matrix m m ℂ} {ρB : Matrix n n ℂ}
    (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) :
    (ρA ⊗ₖ ρB).IsSeparableDensity :=
  isSeparableDensity_iff.mpr
    ⟨1, fun _ ↦ 1, fun _ ↦ ρA, fun _ ↦ ρB, fun _ ↦ zero_le_one, by simp, fun _ ↦ hA, fun _ ↦ hB,
      by simp⟩

/-- The set of separable bipartite density matrices on `m × n` is convex over `ℝ`. -/
theorem convex_setOf_isSeparableDensity {m n : Type*} [Fintype m] [Fintype n] :
    Convex ℝ {ρ : Matrix (m × n) (m × n) ℂ | ρ.IsSeparableDensity} := by
  intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
  obtain ⟨r₁, w₁, ρA₁, ρB₁, hw₁0, hw₁1, hA₁, hB₁, rfl⟩ := isSeparableDensity_iff.mp h₁
  obtain ⟨r₂, w₂, ρA₂, ρB₂, hw₂0, hw₂1, hA₂, hB₂, rfl⟩ := isSeparableDensity_iff.mp h₂
  let w : Fin r₁ ⊕ Fin r₂ → ℝ := Sum.elim (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
  let ρA : Fin r₁ ⊕ Fin r₂ → Matrix m m ℂ := Sum.elim ρA₁ ρA₂
  let ρB : Fin r₁ ⊕ Fin r₂ → Matrix n n ℂ := Sum.elim ρB₁ ρB₂
  refine isSeparableDensity_iff.mpr
    ⟨r₁ + r₂, w ∘ finSumFinEquiv.symm, ρA ∘ finSumFinEquiv.symm, ρB ∘ finSumFinEquiv.symm,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    cases h : finSumFinEquiv.symm k with
    | inl i => simpa [w, h] using mul_nonneg ha (hw₁0 i)
    | inr j => simpa [w, h] using mul_nonneg hb (hw₂0 j)
  · rw [show (∑ k, (w ∘ finSumFinEquiv.symm) k) = ∑ s, w s from
      Equiv.sum_comp finSumFinEquiv.symm w]
    simp [w, Fintype.sum_sum_type, ← Finset.mul_sum, hw₁1, hw₂1, hab]
  · intro k
    cases h : finSumFinEquiv.symm k with
    | inl i => simpa [ρA, h] using hA₁ i
    | inr j => simpa [ρA, h] using hA₂ j
  · intro k
    cases h : finSumFinEquiv.symm k with
    | inl i => simpa [ρB, h] using hB₁ i
    | inr j => simpa [ρB, h] using hB₂ j
  · symm
    calc
      ∑ k : Fin (r₁ + r₂),
          ((w ∘ finSumFinEquiv.symm) k : ℂ) •
            ((ρA ∘ finSumFinEquiv.symm) k ⊗ₖ (ρB ∘ finSumFinEquiv.symm) k)
          = ∑ s : Fin r₁ ⊕ Fin r₂, (w s : ℂ) • (ρA s ⊗ₖ ρB s) :=
            Equiv.sum_comp finSumFinEquiv.symm fun s ↦ (w s : ℂ) • (ρA s ⊗ₖ ρB s)
      _ = a • ∑ i, (w₁ i : ℂ) • (ρA₁ i ⊗ₖ ρB₁ i) +
            b • ∑ j, (w₂ j : ℂ) • (ρA₂ j ⊗ₖ ρB₂ j) := by
            simp only [w, ρA, ρB, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
              Complex.ofReal_mul, Finset.smul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
              ext p q <;> simp [Complex.real_smul, mul_assoc]

/-- A bipartite matrix `ρ : Matrix (m × n) (m × n) ℂ` is an *entangled density matrix* if it is a
density matrix that is not separable. -/
def IsEntangledDensity {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ ¬ ρ.IsSeparableDensity

theorem isEntangledDensity_def {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ρ.IsEntangledDensity = (ρ.IsDensityMatrix ∧ ¬ ρ.IsSeparableDensity) := by rfl

theorem isEntangledDensity_iff {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} :
    ρ.IsEntangledDensity ↔ ρ.IsDensityMatrix ∧ ¬ ρ.IsSeparableDensity := by rfl

theorem IsEntangledDensity.isDensityMatrix {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hent : ρ.IsEntangledDensity) :
    ρ.IsDensityMatrix := (isEntangledDensity_iff.mp hent).1

theorem IsEntangledDensity.not_isSeparableDensity {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hent : ρ.IsEntangledDensity) :
    ¬ ρ.IsSeparableDensity := (isEntangledDensity_iff.mp hent).2

/-- A bipartite density matrix `ρ` is *absolutely separable* (separable from spectrum) if every
global unitary conjugate `U * ρ * Uᴴ` with `U ∈ unitaryGroup (m × n) ℂ` is separable. -/
def IsAbsolutelySeparableDensity {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ρ.IsDensityMatrix ∧
    ∀ U : Matrix.unitaryGroup (m × n) ℂ, (U.val * ρ * U.valᴴ).IsSeparableDensity

theorem isAbsolutelySeparableDensity_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    ρ.IsAbsolutelySeparableDensity =
      (ρ.IsDensityMatrix ∧
        ∀ U : Matrix.unitaryGroup (m × n) ℂ, (U.val * ρ * U.valᴴ).IsSeparableDensity) := by rfl

theorem isAbsolutelySeparableDensity_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ} :
    ρ.IsAbsolutelySeparableDensity ↔
      ρ.IsDensityMatrix ∧
        ∀ U : Matrix.unitaryGroup (m × n) ℂ, (U.val * ρ * U.valᴴ).IsSeparableDensity := by rfl

theorem IsAbsolutelySeparableDensity.isDensityMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ}
    (habs : ρ.IsAbsolutelySeparableDensity) :
    ρ.IsDensityMatrix := (isAbsolutelySeparableDensity_iff.mp habs).1

/-- Every absolutely separable bipartite state is separable (evaluating at `U = 1`). -/
theorem IsAbsolutelySeparableDensity.isSeparableDensity {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ}
    (habs : ρ.IsAbsolutelySeparableDensity) :
    ρ.IsSeparableDensity := by
  simpa using (isAbsolutelySeparableDensity_iff.mp habs).2 1

/-- The set of absolutely separable density matrices on `m × n` is convex over `ℝ`. -/
theorem convex_setOf_isAbsolutelySeparableDensity {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    Convex ℝ {ρ : Matrix (m × n) (m × n) ℂ | ρ.IsAbsolutelySeparableDensity} := by
  intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
  obtain ⟨hρ₁, hU₁⟩ := isAbsolutelySeparableDensity_iff.mp h₁
  obtain ⟨hρ₂, hU₂⟩ := isAbsolutelySeparableDensity_iff.mp h₂
  refine isAbsolutelySeparableDensity_iff.mpr
    ⟨convex_setOf_isDensityMatrix hρ₁ hρ₂ ha hb hab, fun U ↦ ?_⟩
  have hlin : U.val * (a • ρ₁ + b • ρ₂) * U.valᴴ =
      a • (U.val * ρ₁ * U.valᴴ) + b • (U.val * ρ₂ * U.valᴴ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hlin]
  exact convex_setOf_isSeparableDensity (hU₁ U) (hU₂ U) ha hb hab

/-- On nonempty subsystems `m` and `n`, the maximally mixed state `(card (m × n))⁻¹ • 1` is
absolutely separable. -/
theorem isAbsolutelySeparableDensity_inv_card_smul_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty m] [Nonempty n] :
    ((Fintype.card (m × n) : ℝ)⁻¹ •
      (1 : Matrix (m × n) (m × n) ℂ)).IsAbsolutelySeparableDensity :=
  isAbsolutelySeparableDensity_iff.mpr ⟨isDensityMatrix_inv_card_smul_one, fun U ↦ by
    have hconj :
        U.val * ((Fintype.card (m × n) : ℝ)⁻¹ • (1 : Matrix (m × n) (m × n) ℂ)) * U.valᴴ =
          (Fintype.card (m × n) : ℝ)⁻¹ • (1 : Matrix (m × n) (m × n) ℂ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← star_eq_conjTranspose,
        mem_unitaryGroup_iff.mp U.property]
    have hprod :
        ((Fintype.card (m × n) : ℝ)⁻¹ • (1 : Matrix (m × n) (m × n) ℂ)) =
          ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)) ⊗ₖ
            ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) := by
      rw [smul_kronecker, kronecker_smul, smul_smul, one_kronecker_one, Fintype.card_prod,
        Nat.cast_mul, mul_inv]
    rw [hconj, hprod]
    exact isDensityMatrix_inv_card_smul_one.isSeparableDensity_kronecker
      isDensityMatrix_inv_card_smul_one⟩

/-- A multipartite matrix `ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ` is *fully separable* if it is a
finite convex combination of multi-factor Kronecker products `Matrix.piKronecker (σ k)` of
single-site density matrices. -/
def IsMultipartiteSeparableDensity {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop :=
  ∃ (r : ℕ) (w : Fin r → ℝ) (σ : Fin r → ∀ i, Matrix (α i) (α i) ℂ),
    (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k i, (σ k i).IsDensityMatrix) ∧
      ρ = ∑ k, (w k : ℂ) • Matrix.piKronecker (σ k)

theorem isMultipartiteSeparableDensity_def {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    ρ.IsMultipartiteSeparableDensity =
      ∃ (r : ℕ) (w : Fin r → ℝ) (σ : Fin r → ∀ i, Matrix (α i) (α i) ℂ),
        (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k i, (σ k i).IsDensityMatrix) ∧
          ρ = ∑ k, (w k : ℂ) • Matrix.piKronecker (σ k) := by rfl

theorem isMultipartiteSeparableDensity_iff {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    ρ.IsMultipartiteSeparableDensity ↔
      ∃ (r : ℕ) (w : Fin r → ℝ) (σ : Fin r → ∀ i, Matrix (α i) (α i) ℂ),
        (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k i, (σ k i).IsDensityMatrix) ∧
          ρ = ∑ k, (w k : ℂ) • Matrix.piKronecker (σ k) := by rfl

/-- Every multi-factor product `Matrix.piKronecker σ` of site density matrices is multipartite
separable. -/
theorem IsDensityMatrix.isMultipartiteSeparableDensity_piKronecker {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {σ : ∀ i, Matrix (α i) (α i) ℂ}
    (hσ : ∀ i, (σ i).IsDensityMatrix) :
    (Matrix.piKronecker σ).IsMultipartiteSeparableDensity :=
  isMultipartiteSeparableDensity_iff.mpr
    ⟨1, fun _ ↦ 1, fun _ ↦ σ, fun _ ↦ zero_le_one, by simp, fun _ ↦ hσ, by simp⟩

/-- Every multipartite separable state is a density matrix. -/
theorem IsMultipartiteSeparableDensity.isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hsep : ρ.IsMultipartiteSeparableDensity) :
    ρ.IsDensityMatrix := by
  obtain ⟨r, w, σ, hw0, hw1, hσ, rfl⟩ := isMultipartiteSeparableDensity_iff.mp hsep
  exact isDensityMatrix_convex_sum hw0 hw1 fun k ↦
    PaperLib.Matrix.IsDensityMatrix.piKronecker (hσ k)

/-- The set of multipartite separable density matrices is convex over `ℝ`. -/
theorem convex_setOf_isMultipartiteSeparableDensity {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] :
    Convex ℝ {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ | ρ.IsMultipartiteSeparableDensity} := by
  intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
  obtain ⟨r₁, w₁, σ₁, hw₁0, hw₁1, hσ₁, rfl⟩ := isMultipartiteSeparableDensity_iff.mp h₁
  obtain ⟨r₂, w₂, σ₂, hw₂0, hw₂1, hσ₂, rfl⟩ := isMultipartiteSeparableDensity_iff.mp h₂
  let w : Fin r₁ ⊕ Fin r₂ → ℝ := Sum.elim (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
  let σ : Fin r₁ ⊕ Fin r₂ → ∀ i, Matrix (α i) (α i) ℂ := Sum.elim σ₁ σ₂
  refine isMultipartiteSeparableDensity_iff.mpr
    ⟨r₁ + r₂, w ∘ finSumFinEquiv.symm, σ ∘ finSumFinEquiv.symm, ?_, ?_, ?_, ?_⟩
  · intro k
    cases h : finSumFinEquiv.symm k with
    | inl i => simpa [w, h] using mul_nonneg ha (hw₁0 i)
    | inr j => simpa [w, h] using mul_nonneg hb (hw₂0 j)
  · rw [show (∑ k, (w ∘ finSumFinEquiv.symm) k) = ∑ s, w s from
      Equiv.sum_comp finSumFinEquiv.symm w]
    simp [w, Fintype.sum_sum_type, ← Finset.mul_sum, hw₁1, hw₂1, hab]
  · intro k i
    cases h : finSumFinEquiv.symm k with
    | inl j => simpa [σ, h] using hσ₁ j i
    | inr j => simpa [σ, h] using hσ₂ j i
  · symm
    calc
      ∑ k : Fin (r₁ + r₂),
          ((w ∘ finSumFinEquiv.symm) k : ℂ) • Matrix.piKronecker ((σ ∘ finSumFinEquiv.symm) k)
          = ∑ s : Fin r₁ ⊕ Fin r₂, (w s : ℂ) • Matrix.piKronecker (σ s) :=
            Equiv.sum_comp finSumFinEquiv.symm fun s ↦ (w s : ℂ) • Matrix.piKronecker (σ s)
      _ = a • ∑ i, (w₁ i : ℂ) • Matrix.piKronecker (σ₁ i) +
            b • ∑ j, (w₂ j : ℂ) • Matrix.piKronecker (σ₂ j) := by
            simp only [w, σ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
              Complex.ofReal_mul, Finset.smul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
              ext p q <;> simp [Complex.real_smul, mul_assoc]

end SeparableStates

/-! ### Part 2: Maximally Entangled States, Fully Entangled Fraction, and Horodecki Bound -/

section PosSemidefTraceHelper

private lemma posSemidef_re_trace_mul_le {m : Type*} [Fintype m] {M N : Matrix m m ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) :
    RCLike.re (M * N).trace ≤ RCLike.re M.trace * RCLike.re N.trace := by
  classical
  let V : Matrix m m ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let Q : Matrix m m ℂ := Vᴴ * N * V
  have hVV : V * Vᴴ = 1 := by
    simpa [V, star_eq_conjTranspose] using
      mem_unitaryGroup_iff.mp hM.isHermitian.eigenvectorUnitary.property
  have hQ : Q.PosSemidef := by
    simpa [Q] using hN.conjTranspose_mul_mul_same V
  have hQtr : Q.trace = N.trace := by
    calc
      Q.trace = ((Vᴴ * N) * V).trace := rfl
      _ = (V * (Vᴴ * N)).trace := trace_mul_comm (Vᴴ * N) V
      _ = ((V * Vᴴ) * N).trace := by rw [Matrix.mul_assoc]
      _ = N.trace := by rw [hVV, Matrix.one_mul]
  have hMN : (M * N).trace = ∑ k : m, (hM.isHermitian.eigenvalues k : ℂ) * Q k k := by
    have hspec : M = V * diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * Vᴴ := by
      simpa [V, star_eq_conjTranspose] using hM.isHermitian.spectral_theorem
    calc
      (M * N).trace =
          ((V * diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * Vᴴ) * N).trace := by
            rw [← hspec]
      _ = (diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * Q).trace := by
          simp only [Q, Matrix.mul_assoc]
          rw [trace_mul_comm V]
          simp only [Matrix.mul_assoc]
      _ = ∑ k : m, (hM.isHermitian.eigenvalues k : ℂ) * Q k k := by
          simp [Matrix.trace, diagonal_mul]
  have hMtr : RCLike.re M.trace = ∑ k : m, hM.isHermitian.eigenvalues k := by
    have h := congrArg RCLike.re hM.isHermitian.trace_eq_sum_eigenvalues
    simpa using h
  rw [hMN, map_sum]
  calc
    ∑ k : m, RCLike.re ((hM.isHermitian.eigenvalues k : ℂ) * Q k k)
        = ∑ k : m, hM.isHermitian.eigenvalues k * RCLike.re (Q k k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact Complex.re_ofReal_mul _ _
    _ ≤ ∑ k : m, hM.isHermitian.eigenvalues k * RCLike.re N.trace := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left ?_ (hM.eigenvalues_nonneg k)
          rw [← hQtr, Matrix.trace, map_sum]
          simp only [Matrix.diag_apply]
          exact Finset.single_le_sum
            (fun j _ ↦ (RCLike.nonneg_iff.mp (hQ.diag_nonneg (i := j))).1) (Finset.mem_univ k)
    _ = (∑ k : m, hM.isHermitian.eigenvalues k) * RCLike.re N.trace := by rw [← Finset.sum_mul]
    _ = RCLike.re M.trace * RCLike.re N.trace := by rw [hMtr]

private lemma ofReal_sqrt_card_inv_mul_self {m : Type*} [Fintype m] :
    ((Real.sqrt (Fintype.card m))⁻¹ : ℂ) * ((Real.sqrt (Fintype.card m))⁻¹ : ℂ) =
      (Fintype.card m : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

end PosSemidefTraceHelper

/-- The canonical maximally entangled unit vector
`|Φ⁺_m⟩ = |m|^{-1/2} ∑_{a ∈ m} |a, a⟩` in `EuclideanSpace ℂ (m × m)`. -/
def maxEntangledVec (m : Type*) [Fintype m] [DecidableEq m] : EuclideanSpace ℂ (m × m) :=
  WithLp.toLp 2 fun ij : m × m ↦
    if ij.1 = ij.2 then ((Real.sqrt (Fintype.card m))⁻¹ : ℂ) else 0

theorem maxEntangledVec_def (m : Type*) [Fintype m] [DecidableEq m] :
    maxEntangledVec m =
      WithLp.toLp 2 fun ij : m × m ↦
        if ij.1 = ij.2 then ((Real.sqrt (Fintype.card m))⁻¹ : ℂ) else 0 := by rfl

/-- The rank-one projector `|Φ⁺_m⟩⟨Φ⁺_m|` onto the canonical maximally entangled state on
`m × m`. -/
def maxEntangledProj (m : Type*) [Fintype m] [DecidableEq m] : Matrix (m × m) (m × m) ℂ :=
  Matrix.of fun i j ↦ if i.1 = i.2 ∧ j.1 = j.2 then (Fintype.card m : ℂ)⁻¹ else 0

theorem maxEntangledProj_def (m : Type*) [Fintype m] [DecidableEq m] :
    maxEntangledProj m =
      Matrix.of fun i j ↦ if i.1 = i.2 ∧ j.1 = j.2 then (Fintype.card m : ℂ)⁻¹ else 0 := by rfl

section EntangledFraction

variable {m : Type*} [Fintype m] [DecidableEq m]

@[simp, grind =]
theorem maxEntangledVec_apply (ij : m × m) :
    (maxEntangledVec m).ofLp ij =
      if ij.1 = ij.2 then ((Real.sqrt (Fintype.card m))⁻¹ : ℂ) else 0 := by rfl

/-- On a nonempty index type `m`, `Matrix.maxEntangledVec m` has unit Euclidean norm. -/
@[simp]
theorem norm_maxEntangledVec [Nonempty m] : ‖maxEntangledVec m‖ = 1 := by
  have hcard : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖maxEntangledVec m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ ij : m × m, ‖(maxEntangledVec m).ofLp ij‖ ^ 2
          = ∑ i : m, ∑ j : m,
              ‖(if i = j then ((Real.sqrt (Fintype.card m))⁻¹ : ℂ) else 0)‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            rfl
      _ = ∑ _i : m, ((Real.sqrt (Fintype.card m))⁻¹) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp [Real.norm_eq_abs, sq_abs]
            · intro j _ hji; simp [hji.symm]
            · simp
      _ = (Fintype.card m : ℝ) * (Fintype.card m : ℝ)⁻¹ := by
            simp [inv_pow, Real.sq_sqrt hcard.le]
      _ = 1 := mul_inv_cancel₀ hcard.ne'
  nlinarith [norm_nonneg (maxEntangledVec m)]

@[simp, grind =]
theorem maxEntangledProj_apply (i j : m × m) :
    maxEntangledProj m i j = if i.1 = i.2 ∧ j.1 = j.2 then (Fintype.card m : ℂ)⁻¹ else 0 := by
  rfl

/-- The canonical maximally entangled projector is Hermitian. -/
theorem isHermitian_maxEntangledProj : (maxEntangledProj m).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, maxEntangledProj_apply, and_comm]
  split_ifs <;> simp

/-- The canonical maximally entangled projector is idempotent (`P ^ 2 = P`). -/
@[simp]
theorem maxEntangledProj_mul_self :
    maxEntangledProj m * maxEntangledProj m = maxEntangledProj m := by
  by_cases hm : Nonempty m
  · have hcard : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.mul_apply, maxEntangledProj_apply, Fintype.sum_prod_type]
    by_cases hij : i₁ = i₂ ∧ j₁ = j₂
    · rcases hij with ⟨rfl, rfl⟩
      simp only [true_and, and_true]
      calc
        ∑ a : m, ∑ b : m,
            (if a = b then (Fintype.card m : ℂ)⁻¹ else 0) *
              (if a = b then (Fintype.card m : ℂ)⁻¹ else 0)
            = ∑ _a : m, (Fintype.card m : ℂ)⁻¹ * (Fintype.card m : ℂ)⁻¹ := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hba; simp [hba.symm]
              · simp
        _ = (Fintype.card m : ℂ) * ((Fintype.card m : ℂ)⁻¹ * (Fintype.card m : ℂ)⁻¹) := by simp
        _ = (Fintype.card m : ℂ)⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hi : i₁ = i₂
      · have hj : j₁ ≠ j₂ := fun hj ↦ hij ⟨hi, hj⟩
        simp [hj]
      · simp [hi]
  · rw [not_nonempty_iff] at hm
    ext ⟨a, _⟩ _
    exact (IsEmpty.false a).elim

/-- The canonical maximally entangled projector is positive semidefinite. -/
theorem posSemidef_maxEntangledProj : (maxEntangledProj m).PosSemidef := by
  have h : maxEntangledProj m = (maxEntangledProj m)ᴴ * maxEntangledProj m := by
    rw [isHermitian_maxEntangledProj.eq, maxEntangledProj_mul_self]
  rw [h]
  exact posSemidef_conjTranspose_mul_self (maxEntangledProj m)

/-- Tracing out the left subsystem of `maxEntangledProj m` yields the maximally mixed state
`(card m)⁻¹ • 1`. -/
@[simp]
theorem partialTraceLeft_maxEntangledProj :
    (maxEntangledProj m).partialTraceLeft = (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ) := by
  ext i j
  simp only [partialTraceLeft_apply, maxEntangledProj_apply, Matrix.smul_apply, Matrix.one_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · simp
  · simp only [hij, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

/-- Tracing out the right subsystem of `maxEntangledProj m` yields the maximally mixed state
`(card m)⁻¹ • 1`. -/
@[simp]
theorem partialTraceRight_maxEntangledProj :
    (maxEntangledProj m).partialTraceRight = (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ) := by
  ext i j
  simp only [partialTraceRight_apply, maxEntangledProj_apply, Matrix.smul_apply, Matrix.one_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · simp
  · simp only [hij, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : i = k
      · subst hki; simp [Ne.symm hij]
      · simp [hki]

/-- On a nonempty index type `m`, `maxEntangledProj m` is a density matrix. -/
theorem isDensityMatrix_maxEntangledProj [Nonempty m] :
    (maxEntangledProj m).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posSemidef_maxEntangledProj, ?_⟩
  rw [← trace_partialTraceLeft, partialTraceLeft_maxEntangledProj,
    isDensityMatrix_inv_card_smul_one.trace]

private lemma trace_outer_mul_eq_inner (ψ : EuclideanSpace ℂ (m × m))
    (P ρ : Matrix (m × m) (m × m) ℂ)
    (hP : ∀ p q, P p q = ψ.ofLp p * star (ψ.ofLp q)) :
    (P * ρ).trace = ⟪ψ, ρ.toEuclideanLin ψ⟫_ℂ := by
  have htoLp : ρ.toEuclideanLin ψ = WithLp.toLp 2 (ρ *ᵥ ψ.ofLp) := Matrix.toLpLin_apply 2 2 ρ ψ
  rw [htoLp, show ψ = WithLp.toLp 2 ψ.ofLp from rfl, EuclideanSpace.inner_toLp_toLp]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hP, dotProduct, Matrix.mulVec,
    Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private lemma maxEntangledProj_eq_vec_outer (p q : m × m) :
    maxEntangledProj m p q = (maxEntangledVec m).ofLp p * star ((maxEntangledVec m).ofLp q) := by
  simp only [maxEntangledProj_apply, maxEntangledVec_apply]
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
    simp [hp, hq, ofReal_sqrt_card_inv_mul_self]

/-- Quadratic-form identity for the overlap with `maxEntangledProj m`:
`Re Tr(maxEntangledProj m * ρ) = Re ⟪maxEntangledVec m, ρ.toEuclideanLin (maxEntangledVec m)⟫_ℂ`.
-/
theorem re_trace_maxEntangledProj_mul (ρ : Matrix (m × m) (m × m) ℂ) :
    RCLike.re ((maxEntangledProj m * ρ).trace) =
      RCLike.re ⟪maxEntangledVec m, ρ.toEuclideanLin (maxEntangledVec m)⟫_ℂ :=
  congrArg RCLike.re (trace_outer_mul_eq_inner (maxEntangledVec m) (maxEntangledProj m) ρ
    maxEntangledProj_eq_vec_outer)

/-- The local-unitary maximally entangled vector `(U ⊗ I) |Φ⁺_m⟩` associated with
`U ∈ unitaryGroup m ℂ`. -/
def localUnitaryBellVec (U : Matrix.unitaryGroup m ℂ) : EuclideanSpace ℂ (m × m) :=
  WithLp.toLp 2 fun ij : m × m ↦ ((Real.sqrt (Fintype.card m))⁻¹ : ℂ) * U.val ij.1 ij.2

theorem localUnitaryBellVec_def (U : Matrix.unitaryGroup m ℂ) :
    localUnitaryBellVec U =
      WithLp.toLp 2 fun ij : m × m ↦
        ((Real.sqrt (Fintype.card m))⁻¹ : ℂ) * U.val ij.1 ij.2 := by rfl

@[simp, grind =]
theorem localUnitaryBellVec_apply (U : Matrix.unitaryGroup m ℂ) (ij : m × m) :
    (localUnitaryBellVec U).ofLp ij =
      ((Real.sqrt (Fintype.card m))⁻¹ : ℂ) * U.val ij.1 ij.2 := by rfl

/-- The local-unitary maximally entangled rank-one projector
`(U ⊗ I) |Φ⁺_m⟩⟨Φ⁺_m| (U ⊗ I)ᴴ` associated with `U ∈ unitaryGroup m ℂ`. -/
def localUnitaryBellProj (U : Matrix.unitaryGroup m ℂ) : Matrix (m × m) (m × m) ℂ :=
  (U.val ⊗ₖ (1 : Matrix m m ℂ)) * maxEntangledProj m * (U.val ⊗ₖ (1 : Matrix m m ℂ))ᴴ

theorem localUnitaryBellProj_def (U : Matrix.unitaryGroup m ℂ) :
    localUnitaryBellProj U =
      (U.val ⊗ₖ (1 : Matrix m m ℂ)) * maxEntangledProj m *
        (U.val ⊗ₖ (1 : Matrix m m ℂ))ᴴ := by rfl

/-- At `U = 1`, `localUnitaryBellProj 1` reduces to `maxEntangledProj m`. -/
@[simp]
theorem localUnitaryBellProj_one :
    localUnitaryBellProj (1 : Matrix.unitaryGroup m ℂ) = maxEntangledProj m := by
  simp [localUnitaryBellProj_def]

/-- Explicit matrix entry formula for `localUnitaryBellProj U`. -/
@[simp, grind =]
theorem localUnitaryBellProj_apply (U : Matrix.unitaryGroup m ℂ) (p q : m × m) :
    localUnitaryBellProj U p q =
      (Fintype.card m : ℂ)⁻¹ * U.val p.1 p.2 * star (U.val q.1 q.2) := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  simp only [localUnitaryBellProj_def, Matrix.mul_apply, kronecker_apply, Matrix.one_apply,
    maxEntangledProj_apply, conjTranspose_apply, star_mul, Fintype.sum_prod_type]
  have hleft (b₁ b₂ : m) :
      (∑ a₁ : m, ∑ a₂ : m,
        (U.val p₁ a₁ * if p₂ = a₂ then (1 : ℂ) else 0) *
          if a₁ = a₂ ∧ b₁ = b₂ then (Fintype.card m : ℂ)⁻¹ else 0) =
        if b₁ = b₂ then U.val p₁ p₂ * (Fintype.card m : ℂ)⁻¹ else 0 := by
    rw [Finset.sum_eq_single p₂]
    · rw [Finset.sum_eq_single p₂]
      · by_cases hb : b₁ = b₂ <;> simp [hb]
      · intro a₂ _ ha₂; simp [ha₂.symm]
      · simp
    · intro a₁ _ ha₁
      refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
      by_cases hp : p₂ = a₂
      · subst hp; simp [ha₁]
      · simp [hp]
    · simp
  simp_rw [hleft]
  rw [Finset.sum_eq_single q₂]
  · rw [Finset.sum_eq_single q₂]
    · simp [mul_comm, mul_assoc]
    · intro b₂ _ hb₂; simp [hb₂.symm]
    · simp
  · intro b₁ _ hb₁
    refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
    by_cases hq : q₂ = b₂
    · subst hq; simp [hb₁]
    · simp [hq]
  · simp

private lemma sum_norm_sq_unitary_row (U : Matrix.unitaryGroup m ℂ) (i : m) :
    ∑ j : m, ‖U.val i j‖ ^ 2 = 1 := by
  have hrow := congr_fun₂ (mem_unitaryGroup_iff.mp U.property) i i
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
    Matrix.one_apply, ↓reduceIte] at hrow
  have hre := congrArg Complex.re hrow
  simp only [Complex.re_sum, Complex.one_re] at hre
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hre
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- On a nonempty index type `m`, every local-unitary Bell vector `localUnitaryBellVec U` has unit
Euclidean norm. -/
@[simp]
theorem norm_localUnitaryBellVec [Nonempty m] (U : Matrix.unitaryGroup m ℂ) :
    ‖localUnitaryBellVec U‖ = 1 := by
  have hcard : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖localUnitaryBellVec U‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ ij : m × m, ‖(localUnitaryBellVec U).ofLp ij‖ ^ 2
          = ∑ i : m, ∑ j : m,
              ((Real.sqrt (Fintype.card m))⁻¹) ^ 2 * ‖U.val i j‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp [localUnitaryBellVec_apply, mul_pow, Real.norm_eq_abs, sq_abs]
      _ = ∑ i : m, (Fintype.card m : ℝ)⁻¹ * ∑ j : m, ‖U.val i j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hcard.le]
      _ = ∑ _i : m, (Fintype.card m : ℝ)⁻¹ := by
            simp_rw [sum_norm_sq_unitary_row U, mul_one]
      _ = 1 := by simp [hcard.ne']
  nlinarith [norm_nonneg (localUnitaryBellVec U)]

private lemma localUnitaryBellProj_eq_vec_outer (U : Matrix.unitaryGroup m ℂ) (p q : m × m) :
    localUnitaryBellProj U p q =
      (localUnitaryBellVec U).ofLp p * star ((localUnitaryBellVec U).ofLp q) := by
  have hstar : star (((Real.sqrt (Fintype.card m))⁻¹ : ℂ)) =
      ((Real.sqrt (Fintype.card m))⁻¹ : ℂ) := by simp
  simp only [localUnitaryBellProj_apply, localUnitaryBellVec_apply, star_mul, hstar]
  rw [← ofReal_sqrt_card_inv_mul_self]
  ring

/-- Quadratic-form identity for the overlap with `localUnitaryBellProj U`:
`Re Tr(localUnitaryBellProj U * ρ)` equals
`Re ⟪localUnitaryBellVec U, ρ.toEuclideanLin (localUnitaryBellVec U)⟫_ℂ`. -/
theorem re_trace_localUnitaryBellProj_mul (U : Matrix.unitaryGroup m ℂ)
    (ρ : Matrix (m × m) (m × m) ℂ) :
    RCLike.re ((localUnitaryBellProj U * ρ).trace) =
      RCLike.re ⟪localUnitaryBellVec U, ρ.toEuclideanLin (localUnitaryBellVec U)⟫_ℂ :=
  congrArg RCLike.re (trace_outer_mul_eq_inner (localUnitaryBellVec U) (localUnitaryBellProj U) ρ
    (localUnitaryBellProj_eq_vec_outer U))

private lemma transpose_mem_unitaryGroup (U : Matrix.unitaryGroup m ℂ) :
    U.valᵀ ∈ Matrix.unitaryGroup m ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have htr : U.valᵀ * (U.valᵀ)ᴴ = (U.valᴴ * U.val)ᵀ := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  rw [htr, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp U.property, transpose_one]

/-- **Bilateral local-unitary reduction**: conjugating `maxEntangledProj m` by any bilateral local
unitary `UA ⊗ₖ UB` is equivalent to unilateral conjugation by `U = UA * UBᵀ ∈ unitaryGroup m ℂ`.
-/
theorem exists_localUnitaryBellProj_kronecker_conj (UA UB : Matrix.unitaryGroup m ℂ) :
    ∃ U : Matrix.unitaryGroup m ℂ,
      U.val = UA.val * UB.valᵀ ∧
        (UA.val ⊗ₖ UB.val) * maxEntangledProj m * (UA.val ⊗ₖ UB.val)ᴴ = localUnitaryBellProj U := by
  let U : Matrix.unitaryGroup m ℂ :=
    ⟨UA.val * UB.valᵀ, Submonoid.mul_mem _ UA.property (transpose_mem_unitaryGroup UB)⟩
  refine ⟨U, rfl, ?_⟩
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [localUnitaryBellProj_apply, U, Matrix.mul_apply, kronecker_apply,
    maxEntangledProj_apply, conjTranspose_apply, transpose_apply, star_mul, star_sum,
    Fintype.sum_prod_type]
  have hleft (b₁ b₂ : m) :
      (∑ a₁ : m, ∑ a₂ : m,
        UA.val p₁ a₁ * UB.val p₂ a₂ *
          if a₁ = a₂ ∧ b₁ = b₂ then (Fintype.card m : ℂ)⁻¹ else 0) =
        if b₁ = b₂ then (Fintype.card m : ℂ)⁻¹ * ∑ a : m, UA.val p₁ a * UB.val p₂ a else 0 := by
    by_cases hb : b₁ = b₂
    · simp only [hb, and_true, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_eq_single a₁]
      · simp [mul_comm]
      · intro a₂ _ ha₂; simp [ha₂.symm]
      · simp
    · simp [hb]
  simp_rw [hleft]
  calc
    ∑ b₁ : m, ∑ b₂ : m,
        (if b₁ = b₂ then (Fintype.card m : ℂ)⁻¹ * ∑ a : m, UA.val p₁ a * UB.val p₂ a else 0) *
          (star (UB.val q₂ b₂) * star (UA.val q₁ b₁))
        = ∑ b₁ : m,
            ((Fintype.card m : ℂ)⁻¹ * ∑ a : m, UA.val p₁ a * UB.val p₂ a) *
              (star (UB.val q₂ b₁) * star (UA.val q₁ b₁)) := by
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro b₂ _ hb₂; simp [hb₂.symm]
          · simp
    _ = ((Fintype.card m : ℂ)⁻¹ * ∑ a : m, UA.val p₁ a * UB.val p₂ a) *
          ∑ b : m, star (UB.val q₂ b) * star (UA.val q₁ b) := by
          rw [← Finset.mul_sum]

/-- A matrix `P : Matrix (m × m) (m × m) ℂ` is a *maximally entangled pure state* if it lies in
the local-unitary orbit `localUnitaryBellProj U` (`U ∈ unitaryGroup m ℂ`). -/
def IsMaxEntangledPureState (P : Matrix (m × m) (m × m) ℂ) : Prop :=
  ∃ U : Matrix.unitaryGroup m ℂ, P = localUnitaryBellProj U

theorem isMaxEntangledPureState_def (P : Matrix (m × m) (m × m) ℂ) :
    IsMaxEntangledPureState P =
      ∃ U : Matrix.unitaryGroup m ℂ, P = localUnitaryBellProj U := by rfl

theorem isMaxEntangledPureState_iff {P : Matrix (m × m) (m × m) ℂ} :
    IsMaxEntangledPureState P ↔
      ∃ U : Matrix.unitaryGroup m ℂ, P = localUnitaryBellProj U := by rfl

/-- The canonical projector `maxEntangledProj m` is a maximally entangled pure state. -/
theorem isMaxEntangledPureState_maxEntangledProj :
    IsMaxEntangledPureState (maxEntangledProj m) :=
  isMaxEntangledPureState_iff.mpr ⟨1, localUnitaryBellProj_one.symm⟩

/-- The *fully entangled fraction* `F(ρ)` of a bipartite operator `ρ : Matrix (m × m) (m × m) ℂ`,
defined as the supremum over `U ∈ unitaryGroup m ℂ` of `Re Tr(localUnitaryBellProj U * ρ)`. -/
def fullyEntangledFraction (ρ : Matrix (m × m) (m × m) ℂ) : ℝ :=
  sSup ((fun U : Matrix.unitaryGroup m ℂ ↦ RCLike.re ((localUnitaryBellProj U * ρ).trace)) ''
    Set.univ)

theorem fullyEntangledFraction_def (ρ : Matrix (m × m) (m × m) ℂ) :
    ρ.fullyEntangledFraction =
      sSup ((fun U : Matrix.unitaryGroup m ℂ ↦
        RCLike.re ((localUnitaryBellProj U * ρ).trace)) '' Set.univ) := by rfl

private lemma norm_unitary_entry_le_one (U : Matrix.unitaryGroup m ℂ) (i j : m) :
    ‖U.val i j‖ ≤ 1 := by
  have hle : ‖U.val i j‖ ^ 2 ≤ 1 := by
    rw [← sum_norm_sq_unitary_row U i]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U.val i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U.val i j)]

private lemma norm_localUnitaryBellProj_entry_le_one (U : Matrix.unitaryGroup m ℂ) (p q : m × m) :
    ‖localUnitaryBellProj U p q‖ ≤ 1 := by
  have hm : Nonempty m := ⟨p.1⟩
  have hcard : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hinv : ‖((Fintype.card m : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hcard
  have hp := norm_unitary_entry_le_one U p.1 p.2
  have hq := norm_unitary_entry_le_one U q.1 q.2
  have h1 : ‖((Fintype.card m : ℂ)⁻¹)‖ * ‖U.val p.1 p.2‖ ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hp).trans hinv
  rw [localUnitaryBellProj_apply, norm_mul, norm_mul, norm_star]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hq).trans h1

private lemma bddAbove_bellOverlap_range (ρ : Matrix (m × m) (m × m) ℂ) :
    BddAbove ((fun U : Matrix.unitaryGroup m ℂ ↦
      RCLike.re ((localUnitaryBellProj U * ρ).trace)) '' Set.univ) := by
  refine ⟨∑ p : m × m, ∑ q : m × m, ‖ρ q p‖, ?_⟩
  rintro _ ⟨U, -, rfl⟩
  calc
    RCLike.re ((localUnitaryBellProj U * ρ).trace)
        ≤ ‖(localUnitaryBellProj U * ρ).trace‖ := RCLike.re_le_norm _
    _ = ‖∑ p : m × m, ∑ q : m × m, localUnitaryBellProj U p q * ρ q p‖ := by
        simp [Matrix.trace, Matrix.mul_apply]
    _ ≤ ∑ p : m × m, ‖∑ q : m × m, localUnitaryBellProj U p q * ρ q p‖ := norm_sum_le _ _
    _ ≤ ∑ p : m × m, ∑ q : m × m, ‖localUnitaryBellProj U p q * ρ q p‖ :=
        Finset.sum_le_sum fun p _ ↦ norm_sum_le _ _
    _ ≤ ∑ p : m × m, ∑ q : m × m, ‖ρ q p‖ := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_localUnitaryBellProj_entry_le_one U p q)

/-- Every local-unitary Bell overlap `Re Tr(localUnitaryBellProj U * ρ)` is bounded above by
`ρ.fullyEntangledFraction`. -/
theorem le_fullyEntangledFraction (ρ : Matrix (m × m) (m × m) ℂ)
    (U : Matrix.unitaryGroup m ℂ) :
    RCLike.re ((localUnitaryBellProj U * ρ).trace) ≤ ρ.fullyEntangledFraction := by
  rw [fullyEntangledFraction_def]
  exact le_csSup (bddAbove_bellOverlap_range ρ) ⟨U, Set.mem_univ U, rfl⟩

/-- `ρ.fullyEntangledFraction ≤ c` if and only if every local-unitary Bell overlap is at most `c`.
-/
theorem fullyEntangledFraction_le_iff {ρ : Matrix (m × m) (m × m) ℂ} {c : ℝ} :
    ρ.fullyEntangledFraction ≤ c ↔
      ∀ U : Matrix.unitaryGroup m ℂ, RCLike.re ((localUnitaryBellProj U * ρ).trace) ≤ c := by
  rw [fullyEntangledFraction_def]
  refine ⟨fun h U ↦ le_trans (le_csSup (bddAbove_bellOverlap_range ρ) ⟨U, Set.mem_univ U, rfl⟩) h,
    fun h ↦ csSup_le ⟨_, ⟨1, Set.mem_univ 1, rfl⟩⟩ ?_⟩
  rintro _ ⟨U, -, rfl⟩
  exact h U

/-- Exact attainment characterization for `Matrix.fullyEntangledFraction`. -/
theorem fullyEntangledFraction_eq_of_le_of_exists {ρ : Matrix (m × m) (m × m) ℂ} {c : ℝ}
    (hle : ∀ U : Matrix.unitaryGroup m ℂ, RCLike.re ((localUnitaryBellProj U * ρ).trace) ≤ c)
    (hex : ∃ U : Matrix.unitaryGroup m ℂ, RCLike.re ((localUnitaryBellProj U * ρ).trace) = c) :
    ρ.fullyEntangledFraction = c := by
  refine le_antisymm (fullyEntangledFraction_le_iff.mpr hle) ?_
  obtain ⟨U, hU⟩ := hex
  exact hU ▸ le_fullyEntangledFraction ρ U

private lemma fullyEntangledFraction_conj_kronecker_unitary_le
    (UA UB : Matrix.unitaryGroup m ℂ) (ρ : Matrix (m × m) (m × m) ℂ) :
    ((UA.val ⊗ₖ UB.val) * ρ * (UA.val ⊗ₖ UB.val)ᴴ).fullyEntangledFraction ≤
        ρ.fullyEntangledFraction := by
  refine fullyEntangledFraction_le_iff.mpr fun U ↦ ?_
  let UA' : Matrix.unitaryGroup m ℂ := star UA * U
  let UB' : Matrix.unitaryGroup m ℂ := star UB
  obtain ⟨U', -, hU'⟩ := exists_localUnitaryBellProj_kronecker_conj UA' UB'
  have hprod : (UA'.val ⊗ₖ UB'.val) = (UA.val ⊗ₖ UB.val)ᴴ * (U.val ⊗ₖ (1 : Matrix m m ℂ)) := by
    simp only [UA', UB', Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
  have hconj :
      (UA.val ⊗ₖ UB.val)ᴴ * localUnitaryBellProj U * (UA.val ⊗ₖ UB.val) =
          localUnitaryBellProj U' := by
    rw [← hU', hprod, localUnitaryBellProj_def, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have htr :
      (localUnitaryBellProj U * ((UA.val ⊗ₖ UB.val) * ρ * (UA.val ⊗ₖ UB.val)ᴴ)).trace =
        (localUnitaryBellProj U' * ρ).trace := by
    calc
      (localUnitaryBellProj U * ((UA.val ⊗ₖ UB.val) * ρ * (UA.val ⊗ₖ UB.val)ᴴ)).trace
          = ((localUnitaryBellProj U * ((UA.val ⊗ₖ UB.val) * ρ)) * (UA.val ⊗ₖ UB.val)ᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((UA.val ⊗ₖ UB.val)ᴴ * (localUnitaryBellProj U * ((UA.val ⊗ₖ UB.val) * ρ))).trace :=
            trace_mul_comm _ (UA.val ⊗ₖ UB.val)ᴴ
      _ = (((UA.val ⊗ₖ UB.val)ᴴ * localUnitaryBellProj U * (UA.val ⊗ₖ UB.val)) * ρ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (localUnitaryBellProj U' * ρ).trace := by rw [hconj]
  rw [htr]
  exact le_fullyEntangledFraction ρ U'

/-- Local-unitary invariance of the fully entangled fraction under `(UA ⊗ₖ UB) * ρ * (UA ⊗ₖ UB)ᴴ`.
-/
@[simp]
theorem fullyEntangledFraction_conj_kronecker_unitary (UA UB : Matrix.unitaryGroup m ℂ)
    (ρ : Matrix (m × m) (m × m) ℂ) :
    ((UA.val ⊗ₖ UB.val) * ρ * (UA.val ⊗ₖ UB.val)ᴴ).fullyEntangledFraction =
      ρ.fullyEntangledFraction := by
  refine le_antisymm (fullyEntangledFraction_conj_kronecker_unitary_le UA UB ρ) ?_
  have hinv :
      ((star UA).val ⊗ₖ (star UB).val) * ((UA.val ⊗ₖ UB.val) * ρ * (UA.val ⊗ₖ UB.val)ᴴ) *
          ((star UA).val ⊗ₖ (star UB).val)ᴴ = ρ := by
    have hL : ((star UA).val ⊗ₖ (star UB).val) * (UA.val ⊗ₖ UB.val) = 1 := by
      rw [← mul_kronecker_mul, Unitary.coe_star, Unitary.coe_star,
        mem_unitaryGroup_iff'.mp UA.property, mem_unitaryGroup_iff'.mp UB.property,
            one_kronecker_one]
    have hR : (UA.val ⊗ₖ UB.val)ᴴ * ((star UA).val ⊗ₖ (star UB).val)ᴴ = 1 := by
      rw [← conjTranspose_mul, hL, conjTranspose_one]
    calc
      ((star UA).val ⊗ₖ (star UB).val) * ((UA.val ⊗ₖ UB.val) * ρ * (UA.val ⊗ₖ UB.val)ᴴ) *
          ((star UA).val ⊗ₖ (star UB).val)ᴴ
          = (((star UA).val ⊗ₖ (star UB).val) * (UA.val ⊗ₖ UB.val)) * ρ *
              ((UA.val ⊗ₖ UB.val)ᴴ * ((star UA).val ⊗ₖ (star UB).val)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
  simpa only [hinv] using
    fullyEntangledFraction_conj_kronecker_unitary_le (star UA) (star UB)
      ((UA.val ⊗ₖ UB.val) * ρ * (UA.val ⊗ₖ UB.val)ᴴ)

/-- The fully entangled fraction of any bipartite density matrix is nonnegative. -/
theorem IsDensityMatrix.fullyEntangledFraction_nonneg {ρ : Matrix (m × m) (m × m) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    0 ≤ ρ.fullyEntangledFraction := by
  refine le_trans ?_ (le_fullyEntangledFraction ρ 1)
  rw [re_trace_localUnitaryBellProj_mul]
  let v := localUnitaryBellVec (1 : Matrix.unitaryGroup m ℂ)
  have htoLp : ρ.toEuclideanLin v = WithLp.toLp 2 (ρ *ᵥ v.ofLp) := Matrix.toLpLin_apply 2 2 ρ v
  rw [show localUnitaryBellVec (1 : Matrix.unitaryGroup m ℂ) = v from rfl, htoLp,
    show v = WithLp.toLp 2 v.ofLp from rfl, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  exact hρ.posSemidef.re_dotProduct_nonneg v.ofLp

/-- On a nonempty subsystem `m`, the fully entangled fraction of a density matrix `ρ` is bounded
above by its largest eigenvalue `hρ.isHermitian.maxEigenvalue`. -/
theorem IsDensityMatrix.fullyEntangledFraction_le_maxEigenvalue [Nonempty m]
    {ρ : Matrix (m × m) (m × m) ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.fullyEntangledFraction ≤ hρ.isHermitian.maxEigenvalue := by
  refine fullyEntangledFraction_le_iff.mpr fun U ↦ ?_
  rw [re_trace_localUnitaryBellProj_mul]
  simpa [norm_localUnitaryBellVec] using
    hρ.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq (localUnitaryBellVec U)

/-- The fully entangled fraction of any bipartite density matrix is at most `1`. -/
theorem IsDensityMatrix.fullyEntangledFraction_le_one {ρ : Matrix (m × m) (m × m) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ρ.fullyEntangledFraction ≤ 1 := by
  have hmProd : Nonempty (m × m) := hρ.nonempty
  have hm : Nonempty m := ⟨(Classical.arbitrary (m × m)).1⟩
  refine le_trans hρ.fullyEntangledFraction_le_maxEigenvalue ?_
  obtain ⟨i, hi⟩ := hρ.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  have htr : ∑ j : m × m, hρ.isHermitian.eigenvalues j = RCLike.re ρ.trace := by
    have h := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
    simpa using h.symm
  rw [← hi]
  calc
    hρ.isHermitian.eigenvalues i
        ≤ ∑ j : m × m, hρ.isHermitian.eigenvalues j :=
          Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = RCLike.re ρ.trace := htr
    _ = 1 := hρ.re_trace

/-- On a nonempty subsystem `m`, `maxEntangledProj m` attains unit fully entangled fraction. -/
@[simp]
theorem fullyEntangledFraction_maxEntangledProj [Nonempty m] :
    (maxEntangledProj m).fullyEntangledFraction = 1 := by
  refine le_antisymm isDensityMatrix_maxEntangledProj.fullyEntangledFraction_le_one ?_
  have h1 : RCLike.re ((localUnitaryBellProj (1 : Matrix.unitaryGroup m ℂ) *
      maxEntangledProj m).trace) = 1 := by
    rw [localUnitaryBellProj_one, maxEntangledProj_mul_self,
      isDensityMatrix_maxEntangledProj.re_trace]
  exact h1 ▸ le_fullyEntangledFraction (maxEntangledProj m) 1

private lemma trace_localUnitaryBellProj_mul_kronecker (U : Matrix.unitaryGroup m ℂ)
    (A B : Matrix m m ℂ) :
    (localUnitaryBellProj U * (A ⊗ₖ B)).trace =
      (Fintype.card m : ℂ)⁻¹ * (U.valᴴ * A * U.val * Bᵀ).trace := by
  have hlhs :
      (localUnitaryBellProj U * (A ⊗ₖ B)).trace =
        ∑ p₁ : m, ∑ p₂ : m, ∑ q₁ : m, ∑ q₂ : m,
          (Fintype.card m : ℂ)⁻¹ * U.val p₁ p₂ * star (U.val q₁ q₂) * (A q₁ p₁ * B q₂ p₂) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, localUnitaryBellProj_apply,
      kronecker_apply, Fintype.sum_prod_type]
  have hrhs :
      (Fintype.card m : ℂ)⁻¹ * (U.valᴴ * A * U.val * Bᵀ).trace =
        ∑ q₂ : m, ∑ p₂ : m, ∑ p₁ : m, ∑ q₁ : m,
          (Fintype.card m : ℂ)⁻¹ * (star (U.val q₁ q₂) * A q₁ p₁ * U.val p₁ p₂ * B q₂ p₂) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [hlhs, hrhs]
  calc
    ∑ p₁ : m, ∑ p₂ : m, ∑ q₁ : m, ∑ q₂ : m,
        (Fintype.card m : ℂ)⁻¹ * U.val p₁ p₂ * star (U.val q₁ q₂) * (A q₁ p₁ * B q₂ p₂)
        = ∑ p₁ : m, ∑ q₁ : m, ∑ p₂ : m, ∑ q₂ : m,
            (Fintype.card m : ℂ)⁻¹ * U.val p₁ p₂ * star (U.val q₁ q₂) * (A q₁ p₁ * B q₂ p₂) :=
          Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
    _ = ∑ q₁ : m, ∑ p₁ : m, ∑ p₂ : m, ∑ q₂ : m,
          (Fintype.card m : ℂ)⁻¹ * U.val p₁ p₂ * star (U.val q₁ q₂) * (A q₁ p₁ * B q₂ p₂) :=
          Finset.sum_comm
    _ = ∑ q₁ : m, ∑ p₂ : m, ∑ p₁ : m, ∑ q₂ : m,
          (Fintype.card m : ℂ)⁻¹ * U.val p₁ p₂ * star (U.val q₁ q₂) * (A q₁ p₁ * B q₂ p₂) :=
          Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_comm
    _ = ∑ p₂ : m, ∑ q₁ : m, ∑ p₁ : m, ∑ q₂ : m,
          (Fintype.card m : ℂ)⁻¹ * U.val p₁ p₂ * star (U.val q₁ q₂) * (A q₁ p₁ * B q₂ p₂) :=
          Finset.sum_comm
    _ = ∑ p₂ : m, ∑ q₁ : m, ∑ q₂ : m, ∑ p₁ : m,
          (Fintype.card m : ℂ)⁻¹ * U.val p₁ p₂ * star (U.val q₁ q₂) * (A q₁ p₁ * B q₂ p₂) :=
          Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_comm
    _ = ∑ p₂ : m, ∑ q₂ : m, ∑ q₁ : m, ∑ p₁ : m,
          (Fintype.card m : ℂ)⁻¹ * U.val p₁ p₂ * star (U.val q₁ q₂) * (A q₁ p₁ * B q₂ p₂) :=
          Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_comm
    _ = ∑ q₂ : m, ∑ p₂ : m, ∑ q₁ : m, ∑ p₁ : m,
          (Fintype.card m : ℂ)⁻¹ * U.val p₁ p₂ * star (U.val q₁ q₂) * (A q₁ p₁ * B q₂ p₂) :=
          Finset.sum_comm
    _ = ∑ q₂ : m, ∑ p₂ : m, ∑ p₁ : m, ∑ q₁ : m,
          (Fintype.card m : ℂ)⁻¹ * U.val p₁ p₂ * star (U.val q₁ q₂) * (A q₁ p₁ * B q₂ p₂) :=
          Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_comm
    _ = ∑ q₂ : m, ∑ p₂ : m, ∑ p₁ : m, ∑ q₁ : m,
          (Fintype.card m : ℂ)⁻¹ * (star (U.val q₁ q₂) * A q₁ p₁ * U.val p₁ p₂ * B q₂ p₂) := by
          refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦
            Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
          ring

/-- **Product-state Horodecki bound**: every product of density matrices `ρA ⊗ₖ ρB` on `m × m` has
fully entangled fraction at most `(|m|)⁻¹`. -/
theorem fullyEntangledFraction_kronecker_le_inv_card
    {ρA ρB : Matrix m m ℂ} (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) :
    (ρA ⊗ₖ ρB).fullyEntangledFraction ≤ (Fintype.card m : ℝ)⁻¹ := by
  refine fullyEntangledFraction_le_iff.mpr fun U ↦ ?_
  rw [trace_localUnitaryBellProj_mul_kronecker]
  have hre :
      RCLike.re ((Fintype.card m : ℂ)⁻¹ * (U.valᴴ * ρA * U.val * ρBᵀ).trace) =
        (Fintype.card m : ℝ)⁻¹ * RCLike.re (U.valᴴ * ρA * U.val * ρBᵀ).trace := by
    have hcast : ((Fintype.card m : ℂ)⁻¹) = (((Fintype.card m : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcast]
    exact Complex.re_ofReal_mul _ _
  rw [hre]
  have hM : (U.valᴴ * ρA * U.val).IsDensityMatrix := by
    have hW : (U.valᴴ)ᴴ * U.valᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
    simpa using hA.conj_of_conjTranspose_mul_self hW
  have hN : (ρBᵀ).IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hB.posSemidef.transpose, by rw [trace_transpose, hB.trace]⟩
  have hle : RCLike.re ((U.valᴴ * ρA * U.val * ρBᵀ).trace) ≤ 1 := by
    calc
      RCLike.re ((U.valᴴ * ρA * U.val * ρBᵀ).trace)
          ≤ RCLike.re (U.valᴴ * ρA * U.val).trace * RCLike.re (ρBᵀ).trace :=
            posSemidef_re_trace_mul_le hM.posSemidef hN.posSemidef
      _ = 1 := by rw [hM.re_trace, hN.re_trace, mul_one]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) hle

/-- **Horodecki separability bound**: every separable bipartite state `ρ` on `m × m` satisfies
`ρ.fullyEntangledFraction ≤ (|m|)⁻¹`. -/
theorem IsSeparableDensity.fullyEntangledFraction_le_inv_card
    {ρ : Matrix (m × m) (m × m) ℂ} (hsep : ρ.IsSeparableDensity) :
    ρ.fullyEntangledFraction ≤ (Fintype.card m : ℝ)⁻¹ := by
  obtain ⟨r, w, ρA, ρB, hw0, hw1, hA, hB, rfl⟩ := isSeparableDensity_iff.mp hsep
  refine fullyEntangledFraction_le_iff.mpr fun U ↦ ?_
  rw [Matrix.mul_sum, trace_sum, map_sum]
  calc
    ∑ i : Fin r, RCLike.re ((localUnitaryBellProj U * ((w i : ℂ) • (ρA i ⊗ₖ ρB i))).trace)
        = ∑ i : Fin r, w i * RCLike.re ((localUnitaryBellProj U * (ρA i ⊗ₖ ρB i)).trace) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
          exact Complex.re_ofReal_mul _ _
    _ ≤ ∑ i : Fin r, w i * (Fintype.card m : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 i)
          exact le_trans (le_fullyEntangledFraction _ U)
            (fullyEntangledFraction_kronecker_le_inv_card (hA i) (hB i))
    _ = (∑ i : Fin r, w i) * (Fintype.card m : ℝ)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (Fintype.card m : ℝ)⁻¹ := by rw [hw1, one_mul]

/-- **Horodecki entanglement criterion**: any bipartite density matrix `ρ` on `m × m` with
`(|m|)⁻¹ < ρ.fullyEntangledFraction` is entangled. -/
theorem IsDensityMatrix.isEntangledDensity_of_inv_card_lt_fullyEntangledFraction
    {ρ : Matrix (m × m) (m × m) ℂ} (hρ : ρ.IsDensityMatrix)
    (hgt : (Fintype.card m : ℝ)⁻¹ < ρ.fullyEntangledFraction) :
    ρ.IsEntangledDensity :=
  isEntangledDensity_iff.mpr
    ⟨hρ, fun hsep ↦ not_le_of_gt hgt hsep.fullyEntangledFraction_le_inv_card⟩

/-- On any nontrivial finite index type `m` (`|m| ≥ 2`), the canonical maximally entangled state
`maxEntangledProj m` is entangled. -/
theorem isEntangledDensity_maxEntangledProj [Nontrivial m] :
    (maxEntangledProj m).IsEntangledDensity := by
  have hgt : (Fintype.card m : ℝ)⁻¹ < (maxEntangledProj m).fullyEntangledFraction := by
    rw [fullyEntangledFraction_maxEntangledProj]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Fintype.one_lt_card)
  exact isDensityMatrix_maxEntangledProj.isEntangledDensity_of_inv_card_lt_fullyEntangledFraction
    hgt

end EntangledFraction

end Matrix
