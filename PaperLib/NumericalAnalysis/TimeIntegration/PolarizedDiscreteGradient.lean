module

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian

import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.AffineBalance
import Mathlib.Topology.Algebra.Order.Field

/-!
# Dahlby–Owren Multi-Step Polarizations and Polarized Discrete Gradients

Reusable foundations for multi-step polarized energies and polarized discrete gradients on
finite-dimensional Euclidean spaces:

1. **Multi-step and permutation-free polarizations**: cyclic left-shift `cyclicShiftTuple`,
   Dahlby–Owren cyclic-shift polarizations `IsMultiStepPolarization`, permutation-invariant
   polarizations `IsPermutationFreePolarization`, coincidence at $p = 2$, and reversal invariance.
2. **Polarized discrete gradients and symmetrization**: $p$-step polarized discrete gradients
   `IsPolarizedDiscreteGradient`, symmetric polarized discrete gradients
   `IsSymmetricPolarizedDiscreteGradient`, automatic argument-swap symmetry of $\overline{U}$ at
   $p = 2$, and Dahlby–Owren reversal symmetrization `symmetrizePolarizedGrad`.
3. **Functoriality and dimensional characterization**: linear pullback along arbitrary matrices
   `B : Matrix m n ℝ`, coordinatewise sum lifting from `IsScalarPolarizedDiscreteGradient`,
   automatic 1D reversal symmetry under continuity (`[Unique n]`), and a non-symmetric 2D affine
   polarized discrete gradient witness for a quadratic energy.

## Main declarations

- `NumericalAnalysis.cyclicShiftTuple`, `NumericalAnalysis.cyclicShiftTuple_def`,
  `NumericalAnalysis.cyclicShiftTuple_apply`, `NumericalAnalysis.cyclicShiftTuple_const`.
- `NumericalAnalysis.IsMultiStepPolarization`, `NumericalAnalysis.isMultiStepPolarization_def`,
  `NumericalAnalysis.isMultiStepPolarization_iff`,
  `NumericalAnalysis.IsMultiStepPolarization.const`,
  `NumericalAnalysis.IsMultiStepPolarization.cyclicShift`.
- `NumericalAnalysis.IsPermutationFreePolarization`,
  `NumericalAnalysis.isPermutationFreePolarization_def`,
  `NumericalAnalysis.isPermutationFreePolarization_iff`,
  `NumericalAnalysis.IsPermutationFreePolarization.const`,
  `NumericalAnalysis.IsPermutationFreePolarization.perm`,
  `NumericalAnalysis.IsPermutationFreePolarization.isMultiStepPolarization`,
  `NumericalAnalysis.IsPermutationFreePolarization.rev_eq`,
  `NumericalAnalysis.isMultiStepPolarization_two_iff_isPermutationFreePolarization`.
- `NumericalAnalysis.symmetrizePolarizedGrad`, `NumericalAnalysis.symmetrizePolarizedGrad_def`,
  `NumericalAnalysis.symmetrizePolarizedGrad_apply`.
- `NumericalAnalysis.IsPolarizedDiscreteGradient`,
  `NumericalAnalysis.isPolarizedDiscreteGradient_def`,
  `NumericalAnalysis.isPolarizedDiscreteGradient_iff`,
  `NumericalAnalysis.IsPolarizedDiscreteGradient.secant`,
  `NumericalAnalysis.IsPolarizedDiscreteGradient.consistent`,
  `NumericalAnalysis.IsSymmetricPolarizedDiscreteGradient`,
  `NumericalAnalysis.isSymmetricPolarizedDiscreteGradient_def`,
  `NumericalAnalysis.isSymmetricPolarizedDiscreteGradient_iff`,
  `NumericalAnalysis.IsSymmetricPolarizedDiscreteGradient.toPolarized`,
  `NumericalAnalysis.IsSymmetricPolarizedDiscreteGradient.rev`,
  `NumericalAnalysis.ubar_two_swap_of_isPolarizedDiscreteGradient`,
  `NumericalAnalysis.isSymmetricPolarizedDiscreteGradient_symmetrizePolarizedGrad`,
  `NumericalAnalysis.isSymmetricPolarizedDiscreteGradient_of_unique`.
- `NumericalAnalysis.IsMultiStepPolarization.comp_mulVec`,
  `NumericalAnalysis.IsPermutationFreePolarization.comp_mulVec`,
  `NumericalAnalysis.IsPolarizedDiscreteGradient.comp_mulVec`,
  `NumericalAnalysis.IsSymmetricPolarizedDiscreteGradient.comp_mulVec`,
  `NumericalAnalysis.IsScalarPolarizedDiscreteGradient`,
  `NumericalAnalysis.isScalarPolarizedDiscreteGradient_def`,
  `NumericalAnalysis.isScalarPolarizedDiscreteGradient_iff`,
  `NumericalAnalysis.IsScalarPolarizedDiscreteGradient.secant`,
  `NumericalAnalysis.IsScalarPolarizedDiscreteGradient.consistent`,
  `NumericalAnalysis.isMultiStepPolarization_sum`,
  `NumericalAnalysis.isPolarizedDiscreteGradient_sum`,
  `NumericalAnalysis.isSymmetricPolarizedDiscreteGradient_sum`,
  `NumericalAnalysis.exists_isPolarizedDiscreteGradient_not_symmetric_fin_two`.

## References

* Lu Li, *A new symmetric linearly implicit exponential integrator preserving polynomial
  invariants or Lyapunov functions for conservative or dissipative systems*, arXiv:2104.12118
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix Topology

namespace NumericalAnalysis

/-! ### 1. Cyclic Shifts, Multi-Step Polarizations, and Permutation-Free Polarizations -/

section CyclicShift

/-- Cyclic left-shift of a `p`-tuple $(y_0, \dots, y_{p-1}) \mapsto (y_1, \dots, y_{p-1}, y_0)$. -/
def cyclicShiftTuple {p : ℕ} {α : Type*} (ys : Fin p → α) : Fin p → α :=
  fun k ↦ if hp : p = 0 then ys k
    else ys ⟨(k.val + 1) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩

/-- Definitional formula for `cyclicShiftTuple`. -/
theorem cyclicShiftTuple_def {p : ℕ} {α : Type*} (ys : Fin p → α) :
    cyclicShiftTuple ys = fun k ↦ if hp : p = 0 then ys k
      else ys ⟨(k.val + 1) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩ := by rfl

@[simp, grind =] theorem cyclicShiftTuple_apply {p : ℕ} {α : Type*} (ys : Fin p → α)
    (k : Fin p) : cyclicShiftTuple ys k = if hp : p = 0 then ys k
      else ys ⟨(k.val + 1) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩ := by rfl

@[simp] theorem cyclicShiftTuple_const {p : ℕ} {α : Type*} (x : α) :
    cyclicShiftTuple (fun _ : Fin p ↦ x) = fun _ ↦ x := by
  ext k; simp only [cyclicShiftTuple_apply]; split_ifs <;> rfl

end CyclicShift

section MultiStepPolarization
variable {n : Type*}

/-- Dahlby–Owren multi-step polarization predicate: `Ubar` agrees with `U` on constant tuples and
is invariant under cyclic shifts of its $p$ arguments. -/
def IsMultiStepPolarization (p : ℕ) (U : (n → ℝ) → ℝ) (Ubar : (Fin p → n → ℝ) → ℝ) : Prop :=
  (∀ x : n → ℝ, Ubar (fun _ ↦ x) = U x) ∧
    (∀ ys : Fin p → n → ℝ, Ubar (cyclicShiftTuple ys) = Ubar ys)

/-- Definitional formula for `IsMultiStepPolarization`. -/
theorem isMultiStepPolarization_def (p : ℕ) (U : (n → ℝ) → ℝ) (Ubar : (Fin p → n → ℝ) → ℝ) :
    IsMultiStepPolarization p U Ubar = ((∀ x : n → ℝ, Ubar (fun _ ↦ x) = U x) ∧
      (∀ ys : Fin p → n → ℝ, Ubar (cyclicShiftTuple ys) = Ubar ys)) := by rfl

@[simp, grind =] theorem isMultiStepPolarization_iff {p : ℕ} {U : (n → ℝ) → ℝ}
    {Ubar : (Fin p → n → ℝ) → ℝ} : IsMultiStepPolarization p U Ubar ↔
      (∀ x : n → ℝ, Ubar (fun _ ↦ x) = U x) ∧
        (∀ ys : Fin p → n → ℝ, Ubar (cyclicShiftTuple ys) = Ubar ys) := Iff.rfl

/-- Diagonal consistency $\overline{U}(x, \dots, x) = U(x)$ of a multi-step polarization. -/
theorem IsMultiStepPolarization.const {p : ℕ} {U : (n → ℝ) → ℝ} {Ubar : (Fin p → n → ℝ) → ℝ}
    (h : IsMultiStepPolarization p U Ubar) (x : n → ℝ) : Ubar (fun _ ↦ x) = U x := h.1 x

/-- Cyclic-shift invariance $\overline{U}(S(y)) = \overline{U}(y)$ of a multi-step polarization. -/
theorem IsMultiStepPolarization.cyclicShift {p : ℕ} {U : (n → ℝ) → ℝ}
    {Ubar : (Fin p → n → ℝ) → ℝ} (h : IsMultiStepPolarization p U Ubar) (ys : Fin p → n → ℝ) :
    Ubar (cyclicShiftTuple ys) = Ubar ys := h.2 ys

/-- Permutation-free (symmetric) multi-step polarization predicate: `Ubar` agrees with `U` on
constant tuples and is invariant under arbitrary permutations of its $p$ arguments. -/
def IsPermutationFreePolarization (p : ℕ) (U : (n → ℝ) → ℝ) (Ubar : (Fin p → n → ℝ) → ℝ) : Prop :=
  (∀ x : n → ℝ, Ubar (fun _ ↦ x) = U x) ∧
    (∀ (σ : Equiv.Perm (Fin p)) (ys : Fin p → n → ℝ), Ubar (ys ∘ σ) = Ubar ys)

/-- Definitional formula for `IsPermutationFreePolarization`. -/
theorem isPermutationFreePolarization_def (p : ℕ) (U : (n → ℝ) → ℝ)
    (Ubar : (Fin p → n → ℝ) → ℝ) : IsPermutationFreePolarization p U Ubar =
      ((∀ x : n → ℝ, Ubar (fun _ ↦ x) = U x) ∧
        (∀ (σ : Equiv.Perm (Fin p)) (ys : Fin p → n → ℝ), Ubar (ys ∘ σ) = Ubar ys)) := by rfl

@[simp, grind =] theorem isPermutationFreePolarization_iff {p : ℕ} {U : (n → ℝ) → ℝ}
    {Ubar : (Fin p → n → ℝ) → ℝ} : IsPermutationFreePolarization p U Ubar ↔
      (∀ x : n → ℝ, Ubar (fun _ ↦ x) = U x) ∧
        (∀ (σ : Equiv.Perm (Fin p)) (ys : Fin p → n → ℝ), Ubar (ys ∘ σ) = Ubar ys) := Iff.rfl

/-- Diagonal consistency $\overline{U}(x, \dots, x) = U(x)$ of a permutation-free polarization. -/
theorem IsPermutationFreePolarization.const {p : ℕ} {U : (n → ℝ) → ℝ}
    {Ubar : (Fin p → n → ℝ) → ℝ} (h : IsPermutationFreePolarization p U Ubar) (x : n → ℝ) :
    Ubar (fun _ ↦ x) = U x := h.1 x

/-- Full permutation invariance $\overline{U}(y \circ \sigma) = \overline{U}(y)$ of a
permutation-free polarization. -/
theorem IsPermutationFreePolarization.perm {p : ℕ} {U : (n → ℝ) → ℝ}
    {Ubar : (Fin p → n → ℝ) → ℝ} (h : IsPermutationFreePolarization p U Ubar)
    (σ : Equiv.Perm (Fin p)) (ys : Fin p → n → ℝ) : Ubar (ys ∘ σ) = Ubar ys := h.2 σ ys

/-- Every permutation-free polarization is a multi-step polarization. -/
theorem IsPermutationFreePolarization.isMultiStepPolarization {p : ℕ} {U : (n → ℝ) → ℝ}
    {Ubar : (Fin p → n → ℝ) → ℝ} (h : IsPermutationFreePolarization p U Ubar) :
    IsMultiStepPolarization p U Ubar := by
  refine ⟨h.1, fun ys ↦ ?_⟩
  by_cases hp : p = 0
  · subst hp; rw [show cyclicShiftTuple ys = ys from funext fun k ↦ Fin.elim0 k]
  · have hpos : 0 < p := Nat.pos_of_ne_zero hp
    let σ : Equiv.Perm (Fin p) :=
      { toFun := fun k ↦ ⟨(k.val + 1) % p, Nat.mod_lt _ hpos⟩
        invFun := fun k ↦ ⟨(k.val + (p - 1)) % p, Nat.mod_lt _ hpos⟩
        left_inv := fun k ↦ Fin.ext <| by
          dsimp only; rw [Nat.mod_add_mod, show k.val + 1 + (p - 1) = k.val + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        right_inv := fun k ↦ Fin.ext <| by
          dsimp only; rw [Nat.mod_add_mod, show k.val + (p - 1) + 1 = k.val + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
    rw [show cyclicShiftTuple ys = ys ∘ σ from
      funext fun k ↦ by simp [cyclicShiftTuple_apply, hp, σ]]
    exact h.2 σ ys

/-- Every permutation-free polarization is invariant under index reversal `Fin.rev`. -/
theorem IsPermutationFreePolarization.rev_eq {p : ℕ} {U : (n → ℝ) → ℝ}
    {Ubar : (Fin p → n → ℝ) → ℝ} (h : IsPermutationFreePolarization p U Ubar)
    (ys : Fin p → n → ℝ) : Ubar (ys ∘ Fin.rev) = Ubar ys :=
  h.2 ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ ys

/-- For $p = 2$, multi-step polarization and permutation-free polarization coincide. -/
theorem isMultiStepPolarization_two_iff_isPermutationFreePolarization {U : (n → ℝ) → ℝ}
    {Ubar : (Fin 2 → n → ℝ) → ℝ} :
    IsMultiStepPolarization 2 U Ubar ↔ IsPermutationFreePolarization 2 U Ubar := by
  refine ⟨fun h ↦ ⟨h.1, fun σ ys ↦ ?_⟩, IsPermutationFreePolarization.isMultiStepPolarization⟩
  obtain ⟨k0, hk0⟩ : ∃ k0, σ 0 = k0 := ⟨σ 0, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k1, σ 1 = k1 := ⟨σ 1, rfl⟩
  fin_cases k0 <;> fin_cases k1
  · exact absurd (σ.injective (hk0.trans hk1.symm)) (by decide)
  · rw [show ys ∘ σ = ys from funext fun k ↦ by fin_cases k <;> simp [hk0, hk1]]
  · rw [show ys ∘ σ = cyclicShiftTuple ys from
      funext fun k ↦ by fin_cases k <;> simp [cyclicShiftTuple_apply, hk0, hk1]]
    exact h.2 ys
  · exact absurd (σ.injective (hk0.trans hk1.symm)) (by decide)

/-- Reversal symmetrization of a $(p + 1)$-point gradient map:
$\overline{\nabla}_{\mathrm{sym}} U(y_0, \dots, y_p) =
\frac{1}{2}\bigl(\overline{\nabla} U(y_0, \dots, y_p) +
\overline{\nabla} U(y_p, \dots, y_0)\bigr)$. -/
noncomputable def symmetrizePolarizedGrad {p : ℕ} (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ))
    (ys : Fin (p + 1) → n → ℝ) : n → ℝ :=
  (1 / 2 : ℝ) • (dg ys + dg (ys ∘ Fin.rev))

/-- Definitional formula for `symmetrizePolarizedGrad`. -/
theorem symmetrizePolarizedGrad_def {p : ℕ} (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ))
    (ys : Fin (p + 1) → n → ℝ) :
    symmetrizePolarizedGrad dg ys = (1 / 2 : ℝ) • (dg ys + dg (ys ∘ Fin.rev)) := by rfl

@[simp, grind =] theorem symmetrizePolarizedGrad_apply {p : ℕ}
    (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)) (ys : Fin (p + 1) → n → ℝ) :
    symmetrizePolarizedGrad dg ys = (1 / 2 : ℝ) • (dg ys + dg (ys ∘ Fin.rev)) := by rfl

end MultiStepPolarization

/-! ### 2. Polarized Discrete Gradients, Symmetrization, and 1D/2D Theorems -/

section PolarizedDiscreteGradient
variable {n : Type*} [Fintype n]

/-- Dahlby–Owren $p$-step polarized discrete gradient predicate:
$\overline{U}(y_1, \dots, y_p) - \overline{U}(y_0, \dots, y_{p-1}) =
\frac{1}{p} (y_p - y_0)^{\mathsf{T}} \overline{\nabla} U(y_0, \dots, y_p)$
and $\overline{\nabla} U(x, \dots, x) = \nabla U(x)$. -/
def IsPolarizedDiscreteGradient (p : ℕ) (gradU : (n → ℝ) → (n → ℝ))
    (Ubar : (Fin p → n → ℝ) → ℝ) (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)) : Prop :=
  (∀ ys : Fin (p + 1) → n → ℝ, Ubar (ys ∘ Fin.succ) - Ubar (ys ∘ Fin.castSucc) =
      (1 / (p : ℝ)) * dotProduct (ys (Fin.last p) - ys 0) (dg ys)) ∧
    (∀ x : n → ℝ, dg (fun _ ↦ x) = gradU x)

/-- Definitional formula for `IsPolarizedDiscreteGradient`. -/
theorem isPolarizedDiscreteGradient_def (p : ℕ) (gradU : (n → ℝ) → (n → ℝ))
    (Ubar : (Fin p → n → ℝ) → ℝ) (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)) :
    IsPolarizedDiscreteGradient p gradU Ubar dg =
      ((∀ ys : Fin (p + 1) → n → ℝ, Ubar (ys ∘ Fin.succ) - Ubar (ys ∘ Fin.castSucc) =
          (1 / (p : ℝ)) * dotProduct (ys (Fin.last p) - ys 0) (dg ys)) ∧
        (∀ x : n → ℝ, dg (fun _ ↦ x) = gradU x)) := by rfl

@[simp, grind =] theorem isPolarizedDiscreteGradient_iff {p : ℕ} {gradU : (n → ℝ) → (n → ℝ)}
    {Ubar : (Fin p → n → ℝ) → ℝ} {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} :
    IsPolarizedDiscreteGradient p gradU Ubar dg ↔
      (∀ ys : Fin (p + 1) → n → ℝ, Ubar (ys ∘ Fin.succ) - Ubar (ys ∘ Fin.castSucc) =
          (1 / (p : ℝ)) * dotProduct (ys (Fin.last p) - ys 0) (dg ys)) ∧
        (∀ x : n → ℝ, dg (fun _ ↦ x) = gradU x) := Iff.rfl

/-- Secant identity $\overline{U}(y_1, \dots, y_p) - \overline{U}(y_0, \dots, y_{p-1}) =
\frac{1}{p}(y_p - y_0)^{\mathsf{T}} \overline{\nabla} U(y_0, \dots, y_p)$ of a polarized
discrete gradient. -/
theorem IsPolarizedDiscreteGradient.secant {p : ℕ} {gradU : (n → ℝ) → (n → ℝ)}
    {Ubar : (Fin p → n → ℝ) → ℝ} {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg) (ys : Fin (p + 1) → n → ℝ) :
    Ubar (ys ∘ Fin.succ) - Ubar (ys ∘ Fin.castSucc) =
      (1 / (p : ℝ)) * dotProduct (ys (Fin.last p) - ys 0) (dg ys) := hdg.1 ys

/-- Diagonal consistency $\overline{\nabla} U(x, \dots, x) = \nabla U(x)$ of a polarized
discrete gradient. -/
theorem IsPolarizedDiscreteGradient.consistent {p : ℕ} {gradU : (n → ℝ) → (n → ℝ)}
    {Ubar : (Fin p → n → ℝ) → ℝ} {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg) (x : n → ℝ) :
    dg (fun _ ↦ x) = gradU x := hdg.2 x

/-- Symmetric (time-reversible) $p$-step polarized discrete gradient predicate:
`IsPolarizedDiscreteGradient` plus reversal invariance
$\overline{\nabla} U(y_p, \dots, y_0) = \overline{\nabla} U(y_0, \dots, y_p)$. -/
def IsSymmetricPolarizedDiscreteGradient (p : ℕ) (gradU : (n → ℝ) → (n → ℝ))
    (Ubar : (Fin p → n → ℝ) → ℝ) (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)) : Prop :=
  IsPolarizedDiscreteGradient p gradU Ubar dg ∧
    ∀ ys : Fin (p + 1) → n → ℝ, dg (ys ∘ Fin.rev) = dg ys

/-- Definitional formula for `IsSymmetricPolarizedDiscreteGradient`. -/
theorem isSymmetricPolarizedDiscreteGradient_def (p : ℕ) (gradU : (n → ℝ) → (n → ℝ))
    (Ubar : (Fin p → n → ℝ) → ℝ) (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)) :
    IsSymmetricPolarizedDiscreteGradient p gradU Ubar dg =
      (IsPolarizedDiscreteGradient p gradU Ubar dg ∧
        ∀ ys : Fin (p + 1) → n → ℝ, dg (ys ∘ Fin.rev) = dg ys) := by rfl

@[simp, grind =] theorem isSymmetricPolarizedDiscreteGradient_iff {p : ℕ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} :
    IsSymmetricPolarizedDiscreteGradient p gradU Ubar dg ↔
      IsPolarizedDiscreteGradient p gradU Ubar dg ∧
        ∀ ys : Fin (p + 1) → n → ℝ, dg (ys ∘ Fin.rev) = dg ys := Iff.rfl

/-- Underlying `IsPolarizedDiscreteGradient` witness of a symmetric polarized discrete
gradient. -/
theorem IsSymmetricPolarizedDiscreteGradient.toPolarized {p : ℕ} {gradU : (n → ℝ) → (n → ℝ)}
    {Ubar : (Fin p → n → ℝ) → ℝ} {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    (hdg : IsSymmetricPolarizedDiscreteGradient p gradU Ubar dg) :
    IsPolarizedDiscreteGradient p gradU Ubar dg := hdg.1

/-- Reversal invariance $\overline{\nabla} U(y_p, \dots, y_0) = \overline{\nabla} U(y_0, \dots,
y_p)$ of a symmetric polarized discrete gradient. -/
theorem IsSymmetricPolarizedDiscreteGradient.rev {p : ℕ} {gradU : (n → ℝ) → (n → ℝ)}
    {Ubar : (Fin p → n → ℝ) → ℝ} {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    (hdg : IsSymmetricPolarizedDiscreteGradient p gradU Ubar dg) (ys : Fin (p + 1) → n → ℝ) :
    dg (ys ∘ Fin.rev) = dg ys := hdg.2 ys

/-- Every 2-step polarized discrete gradient forces argument-swap symmetry $\overline{U}(y, x) =
\overline{U}(x, y)$ of its underlying 2-point invariant $\overline{U}$. -/
theorem ubar_two_swap_of_isPolarizedDiscreteGradient {gradU : (n → ℝ) → (n → ℝ)}
    {Ubar : (Fin 2 → n → ℝ) → ℝ} {dg : (Fin 3 → n → ℝ) → (n → ℝ)}
    (h : IsPolarizedDiscreteGradient 2 gradU Ubar dg) (x y : n → ℝ) :
    Ubar ![y, x] = Ubar ![x, y] := by
  have hstep := h.1 ![x, y, x]
  have hsucc : ![x, y, x] ∘ Fin.succ = ![y, x] := by ext k; fin_cases k <;> rfl
  have hcast : ![x, y, x] ∘ Fin.castSucc = ![x, y] := by ext k; fin_cases k <;> rfl
  have hlast : (![x, y, x] : Fin 3 → n → ℝ) (Fin.last 2) = x := rfl
  rw [hsucc, hcast, hlast] at hstep
  simp only [Matrix.cons_val_zero, sub_self, zero_dotProduct, mul_zero] at hstep
  exact sub_eq_zero.mp hstep

private lemma comp_rev_comp_succ {p : ℕ} {α : Type*} (ys : Fin (p + 1) → α) :
    (ys ∘ Fin.rev) ∘ Fin.succ = (ys ∘ Fin.castSucc) ∘ Fin.rev := by
  ext k; simp only [Function.comp_apply, Fin.rev]; congr 1; ext; simp

private lemma comp_rev_comp_castSucc {p : ℕ} {α : Type*} (ys : Fin (p + 1) → α) :
    (ys ∘ Fin.rev) ∘ Fin.castSucc = (ys ∘ Fin.succ) ∘ Fin.rev := by
  ext k; simp only [Function.comp_apply, Fin.rev]; congr 1; ext; simp; omega

private lemma polarized_rev_step_eq {p : ℕ} {gradU : (n → ℝ) → (n → ℝ)}
    {Ubar : (Fin p → n → ℝ) → ℝ} {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg)
    (hrev : ∀ us : Fin p → n → ℝ, Ubar (us ∘ Fin.rev) = Ubar us) (ys : Fin (p + 1) → n → ℝ) :
    Ubar (ys ∘ Fin.succ) - Ubar (ys ∘ Fin.castSucc) =
      (1 / (p : ℝ)) * dotProduct (ys (Fin.last p) - ys 0) (dg (ys ∘ Fin.rev)) := by
  have h1 := hdg.1 (ys ∘ Fin.rev)
  rw [comp_rev_comp_succ, comp_rev_comp_castSucc, hrev, hrev] at h1
  have hlast : (ys ∘ Fin.rev) (Fin.last p) = ys 0 := by simp [Fin.rev, Fin.last]
  have hzero : (ys ∘ Fin.rev) 0 = ys (Fin.last p) := by simp [Fin.rev, Fin.last]
  rw [hlast, hzero, ← neg_sub (ys (Fin.last p)) (ys 0), neg_dotProduct, mul_neg] at h1; linarith

/-- Reversal symmetrization of polarized discrete gradients: if `dg` is a polarized discrete
gradient for `(gradU, Ubar)` and `Ubar` is reversal-invariant, then `symmetrizePolarizedGrad dg` is
a symmetric polarized discrete gradient for `(gradU, Ubar)`. -/
theorem isSymmetricPolarizedDiscreteGradient_symmetrizePolarizedGrad {p : ℕ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg)
    (hrev : ∀ us : Fin p → n → ℝ, Ubar (us ∘ Fin.rev) = Ubar us) :
    IsSymmetricPolarizedDiscreteGradient p gradU Ubar (symmetrizePolarizedGrad dg) := by
  refine ⟨⟨fun ys ↦ ?_, fun x ↦ ?_⟩, fun ys ↦ ?_⟩
  · rw [symmetrizePolarizedGrad_apply, dotProduct_smul, dotProduct_add,
      mul_smul_comm, smul_eq_mul, mul_add, ← hdg.1 ys, ← polarized_rev_step_eq hdg hrev ys]; ring
  · have hconst : (fun _ : Fin (p + 1) ↦ x) ∘ Fin.rev = fun _ ↦ x := rfl
    rw [symmetrizePolarizedGrad_apply, hconst, hdg.2 x, ← two_smul ℝ, smul_smul]; norm_num
  · have hinv : (ys ∘ Fin.rev) ∘ Fin.rev = ys := funext fun k ↦ by simp [Fin.rev_rev]
    rw [symmetrizePolarizedGrad_apply, symmetrizePolarizedGrad_apply, hinv, add_comm]

/-- Automatic 1D reversal symmetry: on any 1-dimensional domain (`[Unique n]`), every continuous
$p$-step polarized discrete gradient ($p > 0$) with reversal-invariant `Ubar` is symmetric. -/
theorem isSymmetricPolarizedDiscreteGradient_of_unique [Unique n] {p : ℕ} (hp : 0 < p)
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    (hcont : Continuous dg) (hrev : ∀ us : Fin p → n → ℝ, Ubar (us ∘ Fin.rev) = Ubar us)
    (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg) :
    IsSymmetricPolarizedDiscreteGradient p gradU Ubar dg := by
  refine ⟨hdg, fun ys ↦ ?_⟩
  let i₀ : n := default
  have hcancel : ∀ zs : Fin (p + 1) → n → ℝ, zs (Fin.last p) i₀ ≠ zs 0 i₀ →
      dg (zs ∘ Fin.rev) = dg zs := fun zs hne ↦ by
    have hdot_eq : dotProduct (zs (Fin.last p) - zs 0) (dg (zs ∘ Fin.rev)) =
        dotProduct (zs (Fin.last p) - zs 0) (dg zs) :=
      mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr hp.ne'))
        ((polarized_rev_step_eq hdg hrev zs).symm.trans (hdg.1 zs))
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply,
      show @default n _ = i₀ from rfl] at hdot_eq
    have hval := mul_left_cancel₀ (sub_ne_zero.mpr hne) hdot_eq
    ext i; rw [Unique.eq_default i]; exact hval
  by_cases hne : ys (Fin.last p) i₀ ≠ ys 0 i₀
  · exact hcancel ys hne
  · push Not at hne
    let pert : ℕ → Fin (p + 1) → n → ℝ := fun k j ↦
      if j = Fin.last p then ys j + fun _ ↦ (1 : ℝ) / ((k : ℝ) + 1) else ys j
    have hlast_ne : (Fin.last p : Fin (p + 1)) ≠ 0 := by
      intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
    have heq_seq : ∀ k : ℕ, dg (pert k ∘ Fin.rev) = dg (pert k) := fun k ↦ by
      refine hcancel (pert k) ?_
      simp only [pert, ↓reduceIte, hlast_ne.symm, Pi.add_apply, hne]
      intro heq_i
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hpert_tendsto : Tendsto pert atTop (𝓝 ys) := by
      rw [tendsto_pi_nhds]; intro j; rw [tendsto_pi_nhds]; intro i
      by_cases hj : j = Fin.last p
      · subst hj
        have ht : Tendsto (fun k : ℕ ↦ ys (Fin.last p) i + 1 / ((k : ℝ) + 1))
            atTop (𝓝 (ys (Fin.last p) i)) := by
          simpa only [add_zero] using
            tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa only [pert, ↓reduceIte, Pi.add_apply] using ht
      · simp [pert, hj]
    have hpert_rev_tendsto : Tendsto (fun k ↦ pert k ∘ Fin.rev) atTop (𝓝 (ys ∘ Fin.rev)) := by
      rw [tendsto_pi_nhds]; intro j; exact (tendsto_pi_nhds.mp hpert_tendsto) (Fin.rev j)
    have hL : Tendsto (fun k ↦ dg (pert k)) atTop (𝓝 (dg (ys ∘ Fin.rev))) :=
      ((hcont.tendsto (ys ∘ Fin.rev)).comp hpert_rev_tendsto).congr heq_seq
    exact tendsto_nhds_unique hL ((hcont.tendsto ys).comp hpert_tendsto)

end PolarizedDiscreteGradient

/-! ### 3. Linear Pullback, Coordinatewise Sum Lifting, and 2D Separation -/

section PolarizedFunctoriality

/-- Linear pullback along `B : Matrix m n ℝ` preserves `IsMultiStepPolarization`. -/
theorem IsMultiStepPolarization.comp_mulVec {m n : Type*} [Fintype n] {p : ℕ}
    {U : (m → ℝ) → ℝ} {Ubar : (Fin p → m → ℝ) → ℝ} (h : IsMultiStepPolarization p U Ubar)
    (B : Matrix m n ℝ) :
    IsMultiStepPolarization p (fun x ↦ U (B *ᵥ x)) (fun ys ↦ Ubar (fun k ↦ B *ᵥ ys k)) := by
  refine ⟨fun x ↦ h.1 (B *ᵥ x), fun ys ↦ ?_⟩
  have hshift : (fun k : Fin p ↦ B *ᵥ cyclicShiftTuple ys k) =
      cyclicShiftTuple (fun k ↦ B *ᵥ ys k) := by
    ext k i; simp only [cyclicShiftTuple_apply]; split_ifs <;> rfl
  dsimp only; rw [hshift, h.2]

/-- Linear pullback along `B : Matrix m n ℝ` preserves `IsPermutationFreePolarization`. -/
theorem IsPermutationFreePolarization.comp_mulVec {m n : Type*} [Fintype n] {p : ℕ}
    {U : (m → ℝ) → ℝ} {Ubar : (Fin p → m → ℝ) → ℝ} (h : IsPermutationFreePolarization p U Ubar)
    (B : Matrix m n ℝ) :
    IsPermutationFreePolarization p (fun x ↦ U (B *ᵥ x))
      (fun ys ↦ Ubar (fun k ↦ B *ᵥ ys k)) :=
  ⟨fun x ↦ h.1 (B *ᵥ x), fun σ ys ↦ h.2 σ (fun k ↦ B *ᵥ ys k)⟩

/-- Linear pullback along `B : Matrix m n ℝ` preserves `IsPolarizedDiscreteGradient`. -/
theorem IsPolarizedDiscreteGradient.comp_mulVec {m n : Type*} [Fintype m] [Fintype n] {p : ℕ}
    {gradU : (m → ℝ) → (m → ℝ)} {Ubar : (Fin p → m → ℝ) → ℝ}
    {dg : (Fin (p + 1) → m → ℝ) → (m → ℝ)}
    (h : IsPolarizedDiscreteGradient p gradU Ubar dg) (B : Matrix m n ℝ) :
    IsPolarizedDiscreteGradient p (fun x ↦ Bᵀ *ᵥ gradU (B *ᵥ x))
      (fun ys ↦ Ubar (fun k ↦ B *ᵥ ys k)) (fun ys ↦ Bᵀ *ᵥ dg (fun k ↦ B *ᵥ ys k)) := by
  refine ⟨fun ys ↦ ?_, fun x ↦ by dsimp only; rw [h.2]⟩
  have hstep := h.1 (fun k ↦ B *ᵥ ys k)
  change Ubar (fun k ↦ B *ᵥ ys k.succ) - Ubar (fun k ↦ B *ᵥ ys k.castSucc) = _
  rw [show (fun k ↦ B *ᵥ ys k.succ) = (fun k ↦ B *ᵥ ys k) ∘ Fin.succ from rfl,
    show (fun k ↦ B *ᵥ ys k.castSucc) = (fun k ↦ B *ᵥ ys k) ∘ Fin.castSucc from rfl, hstep]
  congr 1; dsimp only; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_sub]

/-- Linear pullback along `B : Matrix m n ℝ` preserves `IsSymmetricPolarizedDiscreteGradient`. -/
theorem IsSymmetricPolarizedDiscreteGradient.comp_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {p : ℕ} {gradU : (m → ℝ) → (m → ℝ)} {Ubar : (Fin p → m → ℝ) → ℝ}
    {dg : (Fin (p + 1) → m → ℝ) → (m → ℝ)}
    (h : IsSymmetricPolarizedDiscreteGradient p gradU Ubar dg) (B : Matrix m n ℝ) :
    IsSymmetricPolarizedDiscreteGradient p (fun x ↦ Bᵀ *ᵥ gradU (B *ᵥ x))
      (fun ys ↦ Ubar (fun k ↦ B *ᵥ ys k)) (fun ys ↦ Bᵀ *ᵥ dg (fun k ↦ B *ᵥ ys k)) :=
  ⟨h.1.comp_mulVec B, fun ys ↦ by
    change Bᵀ *ᵥ dg ((fun k ↦ B *ᵥ ys k) ∘ Fin.rev) = _; rw [h.2]⟩

/-- Scalar $p$-step polarized discrete gradient predicate on $\mathbb{R}$. -/
def IsScalarPolarizedDiscreteGradient (p : ℕ) (U' : ℝ → ℝ) (Ubar : (Fin p → ℝ) → ℝ)
    (dg : (Fin (p + 1) → ℝ) → ℝ) : Prop :=
  (∀ ys : Fin (p + 1) → ℝ, Ubar (ys ∘ Fin.succ) - Ubar (ys ∘ Fin.castSucc) =
      (1 / (p : ℝ)) * ((ys (Fin.last p) - ys 0) * dg ys)) ∧
    (∀ x : ℝ, dg (fun _ ↦ x) = U' x)

/-- Definitional formula for `IsScalarPolarizedDiscreteGradient`. -/
theorem isScalarPolarizedDiscreteGradient_def (p : ℕ) (U' : ℝ → ℝ) (Ubar : (Fin p → ℝ) → ℝ)
    (dg : (Fin (p + 1) → ℝ) → ℝ) : IsScalarPolarizedDiscreteGradient p U' Ubar dg =
      ((∀ ys : Fin (p + 1) → ℝ, Ubar (ys ∘ Fin.succ) - Ubar (ys ∘ Fin.castSucc) =
          (1 / (p : ℝ)) * ((ys (Fin.last p) - ys 0) * dg ys)) ∧
        (∀ x : ℝ, dg (fun _ ↦ x) = U' x)) := by rfl

@[simp, grind =] theorem isScalarPolarizedDiscreteGradient_iff {p : ℕ} {U' : ℝ → ℝ}
    {Ubar : (Fin p → ℝ) → ℝ} {dg : (Fin (p + 1) → ℝ) → ℝ} :
    IsScalarPolarizedDiscreteGradient p U' Ubar dg ↔
      (∀ ys : Fin (p + 1) → ℝ, Ubar (ys ∘ Fin.succ) - Ubar (ys ∘ Fin.castSucc) =
          (1 / (p : ℝ)) * ((ys (Fin.last p) - ys 0) * dg ys)) ∧
        (∀ x : ℝ, dg (fun _ ↦ x) = U' x) := Iff.rfl

/-- Scalar secant identity $\overline{U}(y_1, \dots, y_p) - \overline{U}(y_0, \dots, y_{p-1}) =
\frac{1}{p}(y_p - y_0)\overline{\nabla} U(y_0, \dots, y_p)$. -/
theorem IsScalarPolarizedDiscreteGradient.secant {p : ℕ} {U' : ℝ → ℝ} {Ubar : (Fin p → ℝ) → ℝ}
    {dg : (Fin (p + 1) → ℝ) → ℝ} (hdg : IsScalarPolarizedDiscreteGradient p U' Ubar dg)
    (ys : Fin (p + 1) → ℝ) :
    Ubar (ys ∘ Fin.succ) - Ubar (ys ∘ Fin.castSucc) =
      (1 / (p : ℝ)) * ((ys (Fin.last p) - ys 0) * dg ys) := hdg.1 ys

/-- Scalar diagonal consistency $\overline{\nabla} U(x, \dots, x) = U'(x)$. -/
theorem IsScalarPolarizedDiscreteGradient.consistent {p : ℕ} {U' : ℝ → ℝ} {Ubar : (Fin p → ℝ) → ℝ}
    {dg : (Fin (p + 1) → ℝ) → ℝ} (hdg : IsScalarPolarizedDiscreteGradient p U' Ubar dg) (x : ℝ) :
    dg (fun _ ↦ x) = U' x := hdg.2 x

/-- Coordinatewise sum over `[Fintype m]` lifts scalar multi-step polarizations to `(m → ℝ)`. -/
theorem isMultiStepPolarization_sum {m : Type*} [Fintype m] {p : ℕ}
    {U : m → ℝ → ℝ} {Ubar : m → (Fin p → ℝ) → ℝ}
    (hconst : ∀ (i : m) (x : ℝ), Ubar i (fun _ ↦ x) = U i x)
    (hshift : ∀ (i : m) (ys : Fin p → ℝ), Ubar i (cyclicShiftTuple ys) = Ubar i ys) :
    IsMultiStepPolarization p (fun x ↦ ∑ i : m, U i (x i))
      (fun ys ↦ ∑ i : m, Ubar i (fun k ↦ ys k i)) := by
  refine ⟨fun x ↦ Finset.sum_congr rfl fun i _ ↦ hconst i (x i), fun ys ↦ ?_⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : (fun k : Fin p ↦ cyclicShiftTuple ys k i) = cyclicShiftTuple (fun k ↦ ys k i) := by
    ext k; simp only [cyclicShiftTuple_apply]; split_ifs <;> rfl
  rw [hs, hshift i]

/-- Coordinatewise sum over `[Fintype m]` lifts `IsScalarPolarizedDiscreteGradient` coordinate
families to `IsPolarizedDiscreteGradient` on `(m → ℝ)`. -/
theorem isPolarizedDiscreteGradient_sum {m : Type*} [Fintype m] {p : ℕ}
    {U' : m → ℝ → ℝ} {Ubar : m → (Fin p → ℝ) → ℝ} {dg : m → (Fin (p + 1) → ℝ) → ℝ}
    (h : ∀ i : m, IsScalarPolarizedDiscreteGradient p (U' i) (Ubar i) (dg i)) :
    IsPolarizedDiscreteGradient p (fun x i ↦ U' i (x i))
      (fun ys ↦ ∑ i : m, Ubar i (fun k ↦ ys k i)) (fun ys i ↦ dg i (fun k ↦ ys k i)) := by
  refine ⟨fun ys ↦ ?_, fun x ↦ funext fun i ↦ (h i).2 (x i)⟩
  rw [← Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (h i).1 (fun k ↦ ys k i)

/-- Coordinatewise sum over `[Fintype m]` lifts reversal-symmetric scalar polarized discrete
gradients to `IsSymmetricPolarizedDiscreteGradient` on `(m → ℝ)`. -/
theorem isSymmetricPolarizedDiscreteGradient_sum {m : Type*} [Fintype m] {p : ℕ}
    {U' : m → ℝ → ℝ} {Ubar : m → (Fin p → ℝ) → ℝ} {dg : m → (Fin (p + 1) → ℝ) → ℝ}
    (h : ∀ i : m, IsScalarPolarizedDiscreteGradient p (U' i) (Ubar i) (dg i))
    (hsym : ∀ (i : m) (ys : Fin (p + 1) → ℝ), dg i (ys ∘ Fin.rev) = dg i ys) :
    IsSymmetricPolarizedDiscreteGradient p (fun x i ↦ U' i (x i))
      (fun ys ↦ ∑ i : m, Ubar i (fun k ↦ ys k i)) (fun ys i ↦ dg i (fun k ↦ ys k i)) :=
  ⟨isPolarizedDiscreteGradient_sum h, fun ys ↦ funext fun i ↦ hsym i (fun k ↦ ys k i)⟩

end PolarizedFunctoriality

section PolarizedWitnesses

/-- High-dimensional non-symmetry separation witness on `Fin 2`: there exist a non-constant
polynomial energy `U`, its exact gradient `gradU`, a 2-step polarization `Ubar`, and a 3-point
polarized discrete gradient `dg` affine in the last argument `ys 2` that fails reversal symmetry. -/
theorem exists_isPolarizedDiscreteGradient_not_symmetric_fin_two :
    ∃ (U : (Fin 2 → ℝ) → ℝ) (gradU : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (Ubar : (Fin 2 → Fin 2 → ℝ) → ℝ) (dg : (Fin 3 → Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (∀ x : Fin 2 → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x) ∧
      U ![1, 0] ≠ U ![0, 0] ∧
      (∀ (y₀ y₁ u v : Fin 2 → ℝ) (t : ℝ),
        dg ![y₀, y₁, (1 - t) • u + t • v] =
          (1 - t) • dg ![y₀, y₁, u] + t • dg ![y₀, y₁, v]) ∧
      IsMultiStepPolarization 2 U Ubar ∧
      IsPolarizedDiscreteGradient 2 gradU Ubar dg ∧
      ¬ IsSymmetricPolarizedDiscreteGradient 2 gradU Ubar dg := by
  let U : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * dotProduct x x
  let gradU : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
  let Ubar : (Fin 2 → Fin 2 → ℝ) → ℝ := fun us ↦ (1 / 2 : ℝ) * dotProduct (us 0) (us 1)
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  let dg : (Fin 3 → Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ys ↦ ys 1 + J *ᵥ (ys 2 - ys 0)
  have hJ : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hU_deriv : ∀ x : Fin 2 → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x :=
    fun x ↦ by
      simpa only [U, gradU, id_eq, Matrix.one_mulVec] using
        Dynamics.hasFDerivAt_quadraticForm (Q := (1 : Matrix (Fin 2) (Fin 2) ℝ))
          Matrix.transpose_one x
  have hU_ne : U ![1, 0] ≠ U ![0, 0] := by simp [U, dotProduct, Fin.sum_univ_two]
  have haff : ∀ (y₀ y₁ u v : Fin 2 → ℝ) (t : ℝ),
      dg ![y₀, y₁, (1 - t) • u + t • v] =
        (1 - t) • dg ![y₀, y₁, u] + t • dg ![y₀, y₁, v] := fun y₀ y₁ u v t ↦ by
    dsimp only [dg]; simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
    ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct] <;> ring
  have hpol : IsMultiStepPolarization 2 U Ubar := by
    refine ⟨fun x ↦ rfl, fun us ↦ ?_⟩
    simp only [Ubar, cyclicShiftTuple_apply, OfNat.ofNat_ne_zero, ↓reduceDIte, Fin.isValue,
      Fin.val_zero, zero_add, Nat.one_mod, Fin.mk_one, Fin.val_one, Nat.mod_self, Fin.zero_eta,
      dotProduct_comm]
  have hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg := by
    refine ⟨fun ys ↦ ?_, fun x ↦ by simp [dg, gradU]⟩
    have hdotJ : dotProduct (ys (Fin.last 2) - ys 0) (J *ᵥ (ys 2 - ys 0)) = 0 :=
      Matrix.dotProduct_mulVec_self_eq_zero_of_skewSymm hJ (ys 2 - ys 0)
    have h2 : ys (Fin.last 2) = ys 2 := rfl
    simp only [Ubar, dg, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.castSucc_zero, Fin.castSucc_one, Nat.cast_ofNat, dotProduct_add]
    rw [hdotJ, add_zero, h2, sub_dotProduct, dotProduct_comm (ys 1) (ys 2),
      dotProduct_comm (ys 0) (ys 1)]
    ring
  have hnsym : ¬ IsSymmetricPolarizedDiscreteGradient 2 gradU Ubar dg := by
    intro hsym
    let ys : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![0, 0], ![1, 0]]
    have hrev := congrArg (fun v : Fin 2 → ℝ ↦ v 1) (hsym.2 ys)
    simp only [ys, dg, Pi.add_apply, Pi.sub_apply, Function.comp_apply, Fin.rev, J,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at hrev
    norm_num at hrev
  refine ⟨U, gradU, Ubar, dg, hU_deriv, hU_ne, haff, hpol, hdg, hnsym⟩

end PolarizedWitnesses

end NumericalAnalysis
