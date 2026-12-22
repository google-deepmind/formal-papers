module

public import PaperLib.Algebra.NonAssociative.Division
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Transposed Poisson $3$-Lie Algebras, $\frac{1}{3}$-Derivations, and Structure Constants

Coordinate-free and basis-level foundations for $3$-Lie algebras (Filippov), $\delta$- and
$\frac{1}{3}$-derivations of ternary algebras, transposed Poisson $3$-Lie algebras
(Bai--Bai--Guo--Wu), homomorphisms and equivalences of $3$-Lie and transposed Poisson $3$-Lie
algebras, structure-constant characterizations of $\frac{1}{3}$-derivations and automorphisms on
arbitrary $n$-dimensional $3$-Lie algebras, and the canonical unique nontrivial $3$-dimensional
$3$-Lie algebra `AlternatingMap.modelBracketA3` over any field.

## Main declarations

- `AlternatingMap.IsThreeLieBracket`, `AlternatingMap.isThreeLieBracket_def`,
  `AlternatingMap.isThreeLieBracket_iff`, `AlternatingMap.isThreeLieBracket_zero`
- `AlternatingMap.IsTransposedPoisson3Lie`, `AlternatingMap.isTransposedPoisson3Lie_def`,
  `AlternatingMap.isTransposedPoisson3Lie_iff`,
  `AlternatingMap.isTransposedPoisson3Lie_iff_smul_three`
- `MultilinearMap.IsTernaryDeltaDerivation`, `AlternatingMap.IsDeltaDerivation`,
  `AlternatingMap.IsOneThirdDerivation`, `AlternatingMap.isOneThirdDerivation_iff_invOf_three`,
  `AlternatingMap.isTransposedPoisson3Lie_iff_forall_isOneThirdDerivation`
- `AlternatingMap.ThreeLieHom`, `AlternatingMap.ThreeLieEquiv`, `AlternatingMap.ThreeLieAut`,
  `AlternatingMap.TransposedPoisson3LieHom`, `AlternatingMap.TransposedPoisson3LieEquiv`,
  `AlternatingMap.TransposedPoisson3LieAut`
- `AlternatingMap.structureConstants`, `AlternatingMap.isOneThirdDerivation_iff_structureConstants`,
  `AlternatingMap.isThreeLieHom_iff_structureConstants`,
  `AlternatingMap.isThreeLieAut_iff_structureConstants`
- `AlternatingMap.modelBracketA3`, `AlternatingMap.isThreeLieBracket_modelBracketA3`,
  `AlternatingMap.modelBracketA3_ne_zero`, `AlternatingMap.exists_threeLieEquiv_modelBracketA3`

## References

* Jiang Yaxi, Kang Chuangchuang, Lü Jiafeng, *Classification of Transposed Poisson 3-Lie
  algebras of dimension 3*, arXiv:2401.02593 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace MultilinearMap

section TernaryDeltaDerivation

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A linear map `φ : A →ₗ[R] A` is a *`δ`-derivation* of a ternary `R`-algebra bracket
`B : MultilinearMap R (fun _ : Fin 3 ↦ A) A` if
`φ (B ![x, y, z]) = δ • (B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z])` for all `x, y, z`. -/
def IsTernaryDeltaDerivation (B : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A) (δ : R)
    (φ : A →ₗ[R] A) : Prop :=
  ∀ x y z : A, φ (B ![x, y, z]) = δ • (B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z])

/-- Definitional unfolding of `MultilinearMap.IsTernaryDeltaDerivation`. -/
theorem isTernaryDeltaDerivation_def (B : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A)
    (δ : R) (φ : A →ₗ[R] A) :
    B.IsTernaryDeltaDerivation δ φ =
      ∀ x y z : A, φ (B ![x, y, z]) = δ • (B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z]) :=
  rfl

/-- Characterization of `MultilinearMap.IsTernaryDeltaDerivation`. -/
@[simp, grind =]
theorem isTernaryDeltaDerivation_iff {B : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A}
    {δ : R} {φ : A →ₗ[R] A} :
    B.IsTernaryDeltaDerivation δ φ ↔
      ∀ x y z : A, φ (B ![x, y, z]) = δ • (B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z]) :=
  Iff.rfl

/-- Helper: `B ![0, y, z] = 0`, `B ![x, 0, z] = 0`, `B ![x, y, 0] = 0`. -/
private lemma map_zero_slots (B : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A) (x y z : A) :
    B ![0, y, z] = 0 ∧ B ![x, 0, z] = 0 ∧ B ![x, y, 0] = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := B.map_update_zero ![0, y, z] (0 : Fin 3)
    have heq : Function.update ![0, y, z] (0 : Fin 3) 0 = ![0, y, z] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at h
  · have h := B.map_update_zero ![x, 0, z] (1 : Fin 3)
    have heq : Function.update ![x, 0, z] (1 : Fin 3) 0 = ![x, 0, z] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at h
  · have h := B.map_update_zero ![x, y, 0] (2 : Fin 3)
    have heq : Function.update ![x, y, 0] (2 : Fin 3) 0 = ![x, y, 0] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at h

/-- Helper: linearity of `B` in each of the three slots on `![...]`. -/
private lemma map_add_slots (B : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A)
    (x x' y y' z z' : A) :
    B ![x + x', y, z] = B ![x, y, z] + B ![x', y, z] ∧
      B ![x, y + y', z] = B ![x, y, z] + B ![x, y', z] ∧
      B ![x, y, z + z'] = B ![x, y, z] + B ![x, y, z'] := by
  refine ⟨?_, ?_, ?_⟩
  · have h := B.map_update_add ![0, y, z] (0 : Fin 3) x x'
    have h0 : Function.update ![0, y, z] (0 : Fin 3) (x + x') = ![x + x', y, z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![0, y, z] (0 : Fin 3) x = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![0, y, z] (0 : Fin 3) x' = ![x', y, z] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1, h2] at h
  · have h := B.map_update_add ![x, 0, z] (1 : Fin 3) y y'
    have h0 : Function.update ![x, 0, z] (1 : Fin 3) (y + y') = ![x, y + y', z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, 0, z] (1 : Fin 3) y = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, 0, z] (1 : Fin 3) y' = ![x, y', z] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1, h2] at h
  · have h := B.map_update_add ![x, y, 0] (2 : Fin 3) z z'
    have h0 : Function.update ![x, y, 0] (2 : Fin 3) (z + z') = ![x, y, z + z'] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, y, 0] (2 : Fin 3) z = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, y, 0] (2 : Fin 3) z' = ![x, y, z'] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1, h2] at h

/-- Helper: scalar homogeneity of `B` in each of the three slots on `![...]`. -/
private lemma map_smul_slots (B : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A) (c : R)
    (x y z : A) :
    B ![c • x, y, z] = c • B ![x, y, z] ∧
      B ![x, c • y, z] = c • B ![x, y, z] ∧
      B ![x, y, c • z] = c • B ![x, y, z] := by
  refine ⟨?_, ?_, ?_⟩
  · have h := B.map_update_smul ![0, y, z] (0 : Fin 3) c x
    have h0 : Function.update ![0, y, z] (0 : Fin 3) (c • x) = ![c • x, y, z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![0, y, z] (0 : Fin 3) x = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1] at h
  · have h := B.map_update_smul ![x, 0, z] (1 : Fin 3) c y
    have h0 : Function.update ![x, 0, z] (1 : Fin 3) (c • y) = ![x, c • y, z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, 0, z] (1 : Fin 3) y = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1] at h
  · have h := B.map_update_smul ![x, y, 0] (2 : Fin 3) c z
    have h0 : Function.update ![x, y, 0] (2 : Fin 3) (c • z) = ![x, y, c • z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, y, 0] (2 : Fin 3) z = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1] at h

/-- The zero linear map is a `δ`-derivation of any ternary bracket. -/
theorem isTernaryDeltaDerivation_zero (B : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A)
    (δ : R) :
    B.IsTernaryDeltaDerivation δ 0 := fun x y z ↦ by
  obtain ⟨h1, h2, h3⟩ := map_zero_slots B x y z
  simp [h1, h2, h3]

/-- The sum of two `δ`-derivations of a ternary bracket is a `δ`-derivation. -/
theorem IsTernaryDeltaDerivation.add {B : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A}
    {δ : R} {φ ψ : A →ₗ[R] A} (hφ : B.IsTernaryDeltaDerivation δ φ)
    (hψ : B.IsTernaryDeltaDerivation δ ψ) :
    B.IsTernaryDeltaDerivation δ (φ + ψ) := fun x y z ↦ by
  have h1 := (map_add_slots B (φ x) (ψ x) y y z z).1
  have h2 := (map_add_slots B x x (φ y) (ψ y) z z).2.1
  have h3 := (map_add_slots B x x y y (φ z) (ψ z)).2.2
  simp only [LinearMap.add_apply, hφ x y z, hψ x y z, h1, h2, h3, ← smul_add]
  congr 1
  abel

/-- A scalar multiple of a `δ`-derivation of a ternary bracket is a `δ`-derivation. -/
theorem IsTernaryDeltaDerivation.smul {B : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A}
    {δ : R} {φ : A →ₗ[R] A} (c : R) (hφ : B.IsTernaryDeltaDerivation δ φ) :
    B.IsTernaryDeltaDerivation δ (c • φ) := fun x y z ↦ by
  have h1 := (map_smul_slots B c (φ x) y z).1
  have h2 := (map_smul_slots B c x (φ y) z).2.1
  have h3 := (map_smul_slots B c x y (φ z)).2.2
  simp only [LinearMap.smul_apply, hφ x y z, h1, h2, h3, ← smul_add, smul_comm c δ]

end TernaryDeltaDerivation

end MultilinearMap

namespace AlternatingMap

/-! ### 1. $3$-Lie Brackets, $\frac{1}{3}$-Derivations, and Transposed Poisson $3$-Lie Algebras -/

section ThreeLieDefs

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Helper: linearity of `B : A [⋀^Fin 3]→ₗ[R] A` in each slot over finite sums. -/
private lemma map_sum_slots {ι : Type*} (B : A [⋀^Fin 3]→ₗ[R] A) (s : Finset ι) (f : ι → A)
    (x y z : A) :
    B ![∑ i ∈ s, f i, y, z] = ∑ i ∈ s, B ![f i, y, z] ∧
      B ![x, ∑ i ∈ s, f i, z] = ∑ i ∈ s, B ![x, f i, z] ∧
      B ![x, y, ∑ i ∈ s, f i] = ∑ i ∈ s, B ![x, y, f i] := by
  refine ⟨?_, ?_, ?_⟩
  · have h := B.toMultilinearMap.map_update_sum s (0 : Fin 3) f ![0, y, z]
    have h0 : Function.update ![0, y, z] (0 : Fin 3) (∑ i ∈ s, f i) = ![∑ i ∈ s, f i, y, z] := by
      ext idx; fin_cases idx <;> rfl
    have h1 : ∀ i, Function.update ![0, y, z] (0 : Fin 3) (f i) = ![f i, y, z] := fun i ↦ by
      ext idx; fin_cases idx <;> rfl
    simpa [h0, h1] using h
  · have h := B.toMultilinearMap.map_update_sum s (1 : Fin 3) f ![x, 0, z]
    have h0 : Function.update ![x, 0, z] (1 : Fin 3) (∑ i ∈ s, f i) = ![x, ∑ i ∈ s, f i, z] := by
      ext idx; fin_cases idx <;> rfl
    have h1 : ∀ i, Function.update ![x, 0, z] (1 : Fin 3) (f i) = ![x, f i, z] := fun i ↦ by
      ext idx; fin_cases idx <;> rfl
    simpa [h0, h1] using h
  · have h := B.toMultilinearMap.map_update_sum s (2 : Fin 3) f ![x, y, 0]
    have h0 : Function.update ![x, y, 0] (2 : Fin 3) (∑ i ∈ s, f i) = ![x, y, ∑ i ∈ s, f i] := by
      ext idx; fin_cases idx <;> rfl
    have h1 : ∀ i, Function.update ![x, y, 0] (2 : Fin 3) (f i) = ![x, y, f i] := fun i ↦ by
      ext idx; fin_cases idx <;> rfl
    simpa [h0, h1] using h

/-- Helper: slot addition for `B : A [⋀^Fin 3]→ₗ[R] A`. -/
private lemma map_add_slots (B : A [⋀^Fin 3]→ₗ[R] A) (x x' y y' z z' : A) :
    B ![x + x', y, z] = B ![x, y, z] + B ![x', y, z] ∧
      B ![x, y + y', z] = B ![x, y, z] + B ![x, y', z] ∧
      B ![x, y, z + z'] = B ![x, y, z] + B ![x, y, z'] := by
  refine ⟨?_, ?_, ?_⟩
  · have h := B.map_update_add ![0, y, z] (0 : Fin 3) x x'
    have h0 : Function.update ![0, y, z] (0 : Fin 3) (x + x') = ![x + x', y, z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![0, y, z] (0 : Fin 3) x = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![0, y, z] (0 : Fin 3) x' = ![x', y, z] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1, h2] at h
  · have h := B.map_update_add ![x, 0, z] (1 : Fin 3) y y'
    have h0 : Function.update ![x, 0, z] (1 : Fin 3) (y + y') = ![x, y + y', z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, 0, z] (1 : Fin 3) y = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, 0, z] (1 : Fin 3) y' = ![x, y', z] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1, h2] at h
  · have h := B.map_update_add ![x, y, 0] (2 : Fin 3) z z'
    have h0 : Function.update ![x, y, 0] (2 : Fin 3) (z + z') = ![x, y, z + z'] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, y, 0] (2 : Fin 3) z = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, y, 0] (2 : Fin 3) z' = ![x, y, z'] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1, h2] at h

/-- Helper: slot scalar multiplication for `B : A [⋀^Fin 3]→ₗ[R] A`. -/
private lemma map_smul_slots (B : A [⋀^Fin 3]→ₗ[R] A) (c : R) (x y z : A) :
    B ![c • x, y, z] = c • B ![x, y, z] ∧
      B ![x, c • y, z] = c • B ![x, y, z] ∧
      B ![x, y, c • z] = c • B ![x, y, z] := by
  refine ⟨?_, ?_, ?_⟩
  · have h := B.map_update_smul ![0, y, z] (0 : Fin 3) c x
    have h0 : Function.update ![0, y, z] (0 : Fin 3) (c • x) = ![c • x, y, z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![0, y, z] (0 : Fin 3) x = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1] at h
  · have h := B.map_update_smul ![x, 0, z] (1 : Fin 3) c y
    have h0 : Function.update ![x, 0, z] (1 : Fin 3) (c • y) = ![x, c • y, z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, 0, z] (1 : Fin 3) y = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1] at h
  · have h := B.map_update_smul ![x, y, 0] (2 : Fin 3) c z
    have h0 : Function.update ![x, y, 0] (2 : Fin 3) (c • z) = ![x, y, c • z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, y, 0] (2 : Fin 3) z = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    rwa [h0, h1] at h

/-- An alternating trilinear map `B : A [⋀^Fin 3]→ₗ[R] A` is a *$3$-Lie bracket* (Filippov) if
it satisfies the Fundamental Identity:
`B ![B ![x, y, z], u, v] = B ![B ![x, u, v], y, z] + ...` (cyclically over `x, y, z`). -/
def IsThreeLieBracket (B : A [⋀^Fin 3]→ₗ[R] A) : Prop :=
  ∀ x y z u v : A,
    B ![B ![x, y, z], u, v] =
      B ![B ![x, u, v], y, z] + B ![B ![y, u, v], z, x] + B ![B ![z, u, v], x, y]

/-- Definitional unfolding of `AlternatingMap.IsThreeLieBracket`. -/
theorem isThreeLieBracket_def (B : A [⋀^Fin 3]→ₗ[R] A) :
    B.IsThreeLieBracket =
      ∀ x y z u v : A,
        B ![B ![x, y, z], u, v] =
          B ![B ![x, u, v], y, z] + B ![B ![y, u, v], z, x] + B ![B ![z, u, v], x, y] :=
  rfl

/-- Characterization of `AlternatingMap.IsThreeLieBracket`. -/
@[simp, grind =]
theorem isThreeLieBracket_iff {B : A [⋀^Fin 3]→ₗ[R] A} :
    B.IsThreeLieBracket ↔
      ∀ x y z u v : A,
        B ![B ![x, y, z], u, v] =
          B ![B ![x, u, v], y, z] + B ![B ![y, u, v], z, x] + B ![B ![z, u, v], x, y] :=
  Iff.rfl

/-- The zero alternating trilinear map is a $3$-Lie bracket. -/
theorem isThreeLieBracket_zero : (0 : A [⋀^Fin 3]→ₗ[R] A).IsThreeLieBracket :=
  fun _ _ _ _ _ ↦ by simp

/-- Equivalent Filippov–Jacobi form of `IsThreeLieBracket` with the outer arguments on the left:
`B ![u, v, B ![x, y, z]] = B ![B ![u, v, x], y, z] + ...` (Leibniz over `x, y, z`). -/
theorem isThreeLieBracket_iff_filippov {B : A [⋀^Fin 3]→ₗ[R] A} :
    B.IsThreeLieBracket ↔
      ∀ u v x y z : A,
        B ![u, v, B ![x, y, z]] =
          B ![B ![u, v, x], y, z] + B ![x, B ![u, v, y], z] + B ![x, y, B ![u, v, z]] := by
  have hcyc : ∀ a b c : A, B ![a, b, c] = B ![b, c, a] := fun a b c ↦ by
    have h1 := B.map_swap (![a, b, c] : Fin 3 → A) (show (0 : Fin 3) ≠ 1 by decide)
    have h2 := B.map_swap (![b, a, c] : Fin 3 → A) (show (1 : Fin 3) ≠ 2 by decide)
    have heq1 : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
      ext i; fin_cases i <;> rfl
    have heq2 : ![b, a, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![b, c, a] := by
      ext i; fin_cases i <;> rfl
    rw [heq1] at h1
    rw [heq2] at h2
    rw [h2, h1, neg_neg]
  have hcyc' : ∀ a b c : A, B ![a, b, c] = B ![c, a, b] := fun a b c ↦ by
    rw [hcyc a b c, hcyc b c a]
  constructor
  · intro hB u v x y z
    calc B ![u, v, B ![x, y, z]]
        = B ![B ![x, y, z], u, v] := hcyc' u v _
      _ = B ![B ![x, u, v], y, z] + B ![B ![y, u, v], z, x] + B ![B ![z, u, v], x, y] :=
          hB x y z u v
      _ = B ![B ![u, v, x], y, z] + B ![x, B ![u, v, y], z] + B ![x, y, B ![u, v, z]] := by
          rw [hcyc x u v, hcyc y u v, hcyc z u v, hcyc' (B ![u, v, y]) z x, hcyc (B ![u, v, z]) x y]
  · intro hF x y z u v
    calc B ![B ![x, y, z], u, v]
        = B ![u, v, B ![x, y, z]] := hcyc _ u v
      _ = B ![B ![u, v, x], y, z] + B ![x, B ![u, v, y], z] + B ![x, y, B ![u, v, z]] :=
          hF u v x y z
      _ = B ![B ![x, u, v], y, z] + B ![B ![y, u, v], z, x] + B ![B ![z, u, v], x, y] := by
          rw [hcyc' u v x, hcyc' u v y, hcyc' u v z, hcyc x (B ![y, u, v]) z,
            hcyc' x y (B ![z, u, v])]

/-- A `δ`-derivation of an alternating ternary bracket `B : A [⋀^Fin 3]→ₗ[R] A`. -/
def IsDeltaDerivation (B : A [⋀^Fin 3]→ₗ[R] A) (δ : R) (φ : A →ₗ[R] A) : Prop :=
  B.toMultilinearMap.IsTernaryDeltaDerivation δ φ

/-- Definitional unfolding of `AlternatingMap.IsDeltaDerivation`. -/
theorem isDeltaDerivation_def (B : A [⋀^Fin 3]→ₗ[R] A) (δ : R) (φ : A →ₗ[R] A) :
    B.IsDeltaDerivation δ φ =
      ∀ x y z : A, φ (B ![x, y, z]) = δ • (B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z]) :=
  rfl

/-- Characterization of `AlternatingMap.IsDeltaDerivation`. -/
@[simp, grind =]
theorem isDeltaDerivation_iff {B : A [⋀^Fin 3]→ₗ[R] A} {δ : R} {φ : A →ₗ[R] A} :
    B.IsDeltaDerivation δ φ ↔
      ∀ x y z : A, φ (B ![x, y, z]) = δ • (B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z]) :=
  Iff.rfl

/-- Characteristic-free predicate for a `1/3`-derivation of an alternating ternary bracket `B`:
`(3 : ℕ) • φ (B ![x, y, z]) = B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z]`.
When `Invertible (3 : R)`, this is equivalent to `IsDeltaDerivation B (⅟3) φ`. -/
def IsOneThirdDerivation (B : A [⋀^Fin 3]→ₗ[R] A) (φ : A →ₗ[R] A) : Prop :=
  ∀ x y z : A, (3 : ℕ) • φ (B ![x, y, z]) = B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z]

/-- Definitional unfolding of `AlternatingMap.IsOneThirdDerivation`. -/
theorem isOneThirdDerivation_def (B : A [⋀^Fin 3]→ₗ[R] A) (φ : A →ₗ[R] A) :
    B.IsOneThirdDerivation φ =
      ∀ x y z : A, (3 : ℕ) • φ (B ![x, y, z]) = B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z] :=
  rfl

/-- Characterization of `AlternatingMap.IsOneThirdDerivation`. -/
@[simp, grind =]
theorem isOneThirdDerivation_iff {B : A [⋀^Fin 3]→ₗ[R] A} {φ : A →ₗ[R] A} :
    B.IsOneThirdDerivation φ ↔
      ∀ x y z : A, (3 : ℕ) • φ (B ![x, y, z]) = B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z] :=
  Iff.rfl

/-- Equivalent `R`-scalar form of `IsOneThirdDerivation` using `(3 : R) •`. -/
theorem isOneThirdDerivation_iff_smul_three {B : A [⋀^Fin 3]→ₗ[R] A} {φ : A →ₗ[R] A} :
    B.IsOneThirdDerivation φ ↔
      ∀ x y z : A,
        (3 : R) • φ (B ![x, y, z]) = B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z] := by
  simp only [isOneThirdDerivation_iff]
  exact forall₃_congr fun _ _ _ ↦ by
    rw [← Nat.cast_ofNat (n := 3) (R := R), Nat.cast_smul_eq_nsmul]

/-- When `3` is invertible in `R`, `IsOneThirdDerivation B φ` is equivalent to
`IsDeltaDerivation B (⅟3) φ`. -/
theorem isOneThirdDerivation_iff_invOf_three [Invertible (3 : R)] {B : A [⋀^Fin 3]→ₗ[R] A}
    {φ : A →ₗ[R] A} :
    B.IsOneThirdDerivation φ ↔ B.IsDeltaDerivation (⅟(3 : R)) φ := by
  rw [isOneThirdDerivation_iff_smul_three, isDeltaDerivation_iff]
  exact forall₃_congr fun _ _ _ ↦
    ⟨fun h ↦ by rw [← h, invOf_smul_smul], fun h ↦ by rw [h, smul_invOf_smul]⟩

/-- Over a field of characteristic not `3`, `IsOneThirdDerivation` matches
`φ (B ![x, y, z]) = (1 / 3 : K) • (B ![φ x, y, z] + B ![x, φ y, z] + B ![x, y, φ z])`. -/
theorem isOneThirdDerivation_iff_one_div_three {K : Type*} [Field K] [Module K A]
    (h3 : (3 : K) ≠ 0) {B : A [⋀^Fin 3]→ₗ[K] A} {φ : A →ₗ[K] A} :
    B.IsOneThirdDerivation φ ↔ B.IsDeltaDerivation ((1 : K) / 3) φ := by
  let inv3 : Invertible (3 : K) := invertibleOfNonzero h3
  rw [isOneThirdDerivation_iff_invOf_three, one_div, invOf_eq_inv]

/-- The zero linear map is a `1/3`-derivation of any alternating ternary bracket. -/
theorem isOneThirdDerivation_zero (B : A [⋀^Fin 3]→ₗ[R] A) :
    B.IsOneThirdDerivation 0 := fun x y z ↦ by
  have h := B.toMultilinearMap.isTernaryDeltaDerivation_zero 1 x y z
  simpa using h

/-- The `R`-submodule of all `1/3`-derivations of an alternating ternary bracket `B`. -/
def oneThirdDerivationSubmodule (B : A [⋀^Fin 3]→ₗ[R] A) : Submodule R (A →ₗ[R] A) where
  carrier := {φ | B.IsOneThirdDerivation φ}
  zero_mem' := isOneThirdDerivation_zero B
  add_mem' {φ ψ} hφ hψ x y z := by
    have h1 := (map_add_slots B (φ x) (ψ x) y y z z).1
    have h2 := (map_add_slots B x x (φ y) (ψ y) z z).2.1
    have h3 := (map_add_slots B x x y y (φ z) (ψ z)).2.2
    simp only [Set.mem_ofPred_eq, isOneThirdDerivation_iff] at hφ hψ ⊢
    simp only [LinearMap.add_apply, smul_add, hφ x y z, hψ x y z, h1, h2, h3]
    abel
  smul_mem' c {φ} hφ x y z := by
    have h1 := (map_smul_slots B c (φ x) y z).1
    have h2 := (map_smul_slots B c x (φ y) z).2.1
    have h3 := (map_smul_slots B c x y (φ z)).2.2
    simp only [Set.mem_ofPred_eq, isOneThirdDerivation_iff] at hφ ⊢
    simp only [LinearMap.smul_apply, h1, h2, h3, ← smul_add, ← hφ x y z, smul_comm c (3 : ℕ)]

/-- Membership characterization for `AlternatingMap.oneThirdDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_oneThirdDerivationSubmodule {B : A [⋀^Fin 3]→ₗ[R] A} {φ : A →ₗ[R] A} :
    φ ∈ B.oneThirdDerivationSubmodule ↔ B.IsOneThirdDerivation φ :=
  Iff.rfl

end ThreeLieDefs

section TransposedPoisson3Lie

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]

/-- An alternating trilinear map `B : A [⋀^Fin 3]→ₗ[R] A` on a commutative (not necessarily
associative or unital) `R`-algebra `A` satisfies the *transposed $3$-Lie Leibniz rule* if
`(3 : ℕ) • (u * B ![x, y, z]) = B ![u * x, y, z] + B ![x, u * y, z] + B ![x, y, u * z]`. -/
def IsTransposed3LieLeibniz (B : A [⋀^Fin 3]→ₗ[R] A) : Prop :=
  ∀ x y z u : A, (3 : ℕ) • (u * B ![x, y, z]) =
    B ![u * x, y, z] + B ![x, u * y, z] + B ![x, y, u * z]

/-- Definitional unfolding of `AlternatingMap.IsTransposed3LieLeibniz`. -/
theorem isTransposed3LieLeibniz_def (B : A [⋀^Fin 3]→ₗ[R] A) :
    B.IsTransposed3LieLeibniz =
      ∀ x y z u : A, (3 : ℕ) • (u * B ![x, y, z]) =
        B ![u * x, y, z] + B ![x, u * y, z] + B ![x, y, u * z] :=
  rfl

/-- Characterization of `AlternatingMap.IsTransposed3LieLeibniz`. -/
@[simp, grind =]
theorem isTransposed3LieLeibniz_iff {B : A [⋀^Fin 3]→ₗ[R] A} :
    B.IsTransposed3LieLeibniz ↔
      ∀ x y z u : A, (3 : ℕ) • (u * B ![x, y, z]) =
        B ![u * x, y, z] + B ![x, u * y, z] + B ![x, y, u * z] :=
  Iff.rfl

/-- Equivalent `R`-scalar form of `IsTransposed3LieLeibniz` using `(3 : R) •`. -/
theorem isTransposed3LieLeibniz_iff_smul_three {B : A [⋀^Fin 3]→ₗ[R] A} :
    B.IsTransposed3LieLeibniz ↔
      ∀ x y z u : A, (3 : R) • (u * B ![x, y, z]) =
        B ![u * x, y, z] + B ![x, u * y, z] + B ![x, y, u * z] := by
  simp only [isTransposed3LieLeibniz_iff]
  exact forall₄_congr fun _ _ _ _ ↦ by
    rw [← Nat.cast_ofNat (n := 3) (R := R), Nat.cast_smul_eq_nsmul]

/-- A *transposed Poisson $3$-Lie algebra* structure on a commutative (not necessarily associative
or unital) `R`-algebra `A` is a $3$-Lie bracket `B : A [⋀^Fin 3]→ₗ[R] A` satisfying the transposed
$3$-Lie Leibniz rule. -/
def IsTransposedPoisson3Lie (B : A [⋀^Fin 3]→ₗ[R] A) : Prop :=
  B.IsThreeLieBracket ∧ B.IsTransposed3LieLeibniz

/-- Definitional unfolding of `AlternatingMap.IsTransposedPoisson3Lie`. -/
theorem isTransposedPoisson3Lie_def (B : A [⋀^Fin 3]→ₗ[R] A) :
    B.IsTransposedPoisson3Lie = (B.IsThreeLieBracket ∧ B.IsTransposed3LieLeibniz) :=
  rfl

/-- Characterization of `AlternatingMap.IsTransposedPoisson3Lie`. -/
@[simp, grind =]
theorem isTransposedPoisson3Lie_iff {B : A [⋀^Fin 3]→ₗ[R] A} :
    B.IsTransposedPoisson3Lie ↔ B.IsThreeLieBracket ∧ B.IsTransposed3LieLeibniz :=
  Iff.rfl

/-- Equivalent `R`-scalar form of `IsTransposedPoisson3Lie` using `(3 : R) •`. -/
theorem isTransposedPoisson3Lie_iff_smul_three {B : A [⋀^Fin 3]→ₗ[R] A} :
    B.IsTransposedPoisson3Lie ↔
      B.IsThreeLieBracket ∧
        ∀ x y z u : A, (3 : R) • (u * B ![x, y, z]) =
          B ![u * x, y, z] + B ![x, u * y, z] + B ![x, y, u * z] := by
  rw [isTransposedPoisson3Lie_iff, isTransposed3LieLeibniz_iff_smul_three]

end TransposedPoisson3Lie

section MulLeftLinear

/-- Left multiplication by `x` as an `R`-linear endomorphism of a non-unital non-associative
`R`-algebra `A`. -/
def mulLeftLinear (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] (x : A) : A →ₗ[R] A where
  toFun y := x * y
  map_add' y z := mul_add x y z
  map_smul' r y := by simp [mul_smul_comm]

/-- Evaluation of `AlternatingMap.mulLeftLinear`. -/
@[simp, grind =]
theorem mulLeftLinear_apply (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] (x y : A) :
    mulLeftLinear R x y = x * y :=
  rfl

end MulLeftLinear

section TransposedPoisson3LieLeftMul

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]

/-- Every left multiplication `L_u(x) = u * x` is a `1/3`-derivation of `B` if and only if `B`
satisfies the transposed $3$-Lie Leibniz rule. -/
theorem isTransposed3LieLeibniz_iff_forall_isOneThirdDerivation [SMulCommClass R A A]
    {B : A [⋀^Fin 3]→ₗ[R] A} :
    B.IsTransposed3LieLeibniz ↔ ∀ u : A, B.IsOneThirdDerivation (mulLeftLinear R u) :=
  ⟨fun h u x y z ↦ h x y z u, fun h x y z u ↦ h u x y z⟩

/-- For a $3$-Lie bracket `B` on a commutative `R`-algebra `A`, every left multiplication `L_u` is
a `1/3`-derivation of `B` if and only if `(A, *, B)` is a transposed Poisson $3$-Lie algebra. -/
theorem isTransposedPoisson3Lie_iff_forall_isOneThirdDerivation [SMulCommClass R A A]
    {B : A [⋀^Fin 3]→ₗ[R] A} (hB : B.IsThreeLieBracket) :
    (∀ u : A, B.IsOneThirdDerivation (mulLeftLinear R u)) ↔ B.IsTransposedPoisson3Lie := by
  rw [isTransposedPoisson3Lie_iff, ← isTransposed3LieLeibniz_iff_forall_isOneThirdDerivation]
  exact ⟨fun h ↦ ⟨hB, h⟩, fun h ↦ h.2⟩

end TransposedPoisson3LieLeftMul

/-! ### 2. Homomorphisms, Isomorphisms, and Automorphisms -/

section Morphisms

/-- A homomorphism of $3$-Lie algebras `(A₁, B₁) → (A₂, B₂)` is an `R`-linear map preserving the
ternary bracket. -/
structure ThreeLieHom (R : Type*) {A₁ A₂ : Type*} [CommRing R] [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup A₂] [Module R A₂] (B₁ : A₁ [⋀^Fin 3]→ₗ[R] A₁)
    (B₂ : A₂ [⋀^Fin 3]→ₗ[R] A₂) extends A₁ →ₗ[R] A₂ where
  /-- Preservation of the ternary bracket. -/
  map_bracket' : ∀ x y z : A₁, toFun (B₁ ![x, y, z]) = B₂ ![toFun x, toFun y, toFun z]

/-- An isomorphism of $3$-Lie algebras `(A₁, B₁) ≃ (A₂, B₂)` is an `R`-linear equivalence
preserving the ternary bracket. -/
structure ThreeLieEquiv (R : Type*) {A₁ A₂ : Type*} [CommRing R] [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup A₂] [Module R A₂] (B₁ : A₁ [⋀^Fin 3]→ₗ[R] A₁)
    (B₂ : A₂ [⋀^Fin 3]→ₗ[R] A₂) extends A₁ ≃ₗ[R] A₂ where
  /-- Preservation of the ternary bracket. -/
  map_bracket' : ∀ x y z : A₁, toFun (B₁ ![x, y, z]) = B₂ ![toFun x, toFun y, toFun z]

/-- An automorphism of a $3$-Lie algebra `(A, B)`. -/
abbrev ThreeLieAut (R : Type*) {A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (B : A [⋀^Fin 3]→ₗ[R] A) :=
  ThreeLieEquiv R B B

/-- Identity $3$-Lie isomorphism. -/
def ThreeLieEquiv.refl (R : Type*) {A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (B : A [⋀^Fin 3]→ₗ[R] A) : ThreeLieEquiv R B B where
  toLinearEquiv := LinearEquiv.refl R A
  map_bracket' _ _ _ := rfl

section ThreeLieAPI

variable {R A₁ A₂ A₃ : Type*} [CommRing R] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
  {B₁ : A₁ [⋀^Fin 3]→ₗ[R] A₁} {B₂ : A₂ [⋀^Fin 3]→ₗ[R] A₂} {B₃ : A₃ [⋀^Fin 3]→ₗ[R] A₃}

instance instFunLikeThreeLieHom : FunLike (ThreeLieHom R B₁ B₂) A₁ A₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

instance instFunLikeThreeLieEquiv : FunLike (ThreeLieEquiv R B₁ B₂) A₁ A₂ where
  coe f := f.toLinearEquiv
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

@[ext]
theorem ThreeLieHom.ext {f g : ThreeLieHom R B₁ B₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[ext]
theorem ThreeLieEquiv.ext {f g : ThreeLieEquiv R B₁ B₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of a `ThreeLieHom` on a ternary bracket. -/
@[simp, grind =]
theorem ThreeLieHom.map_bracket (f : ThreeLieHom R B₁ B₂) (x y z : A₁) :
    f (B₁ ![x, y, z]) = B₂ ![f x, f y, f z] :=
  f.map_bracket' x y z

/-- Evaluation of a `ThreeLieEquiv` on a ternary bracket. -/
@[simp, grind =]
theorem ThreeLieEquiv.map_bracket (f : ThreeLieEquiv R B₁ B₂) (x y z : A₁) :
    f (B₁ ![x, y, z]) = B₂ ![f x, f y, f z] :=
  f.map_bracket' x y z

/-- Evaluation of the underlying `LinearEquiv` of a `ThreeLieEquiv`. -/
@[simp]
theorem ThreeLieEquiv.coe_toLinearEquiv (f : ThreeLieEquiv R B₁ B₂) (x : A₁) :
    f.toLinearEquiv x = f x :=
  rfl

/-- Evaluation of addition under a `ThreeLieEquiv`. -/
@[simp]
theorem ThreeLieEquiv.map_add (f : ThreeLieEquiv R B₁ B₂) (x y : A₁) :
    f (x + y) = f x + f y :=
  f.toLinearEquiv.map_add x y

/-- Evaluation of `ThreeLieEquiv.refl`. -/
@[simp]
theorem ThreeLieEquiv.refl_apply (x : A₁) : ThreeLieEquiv.refl R B₁ x = x := rfl

/-- Inverse of a $3$-Lie isomorphism. -/
def ThreeLieEquiv.symm (f : ThreeLieEquiv R B₁ B₂) : ThreeLieEquiv R B₂ B₁ where
  toLinearEquiv := f.toLinearEquiv.symm
  map_bracket' x y z := by
    apply f.toLinearEquiv.injective
    have hs : ∀ w, f (f.toLinearEquiv.symm w) = w := f.toLinearEquiv.apply_symm_apply
    change f (f.toLinearEquiv.symm (B₂ ![x, y, z])) =
      f (B₁ ![f.toLinearEquiv.symm x, f.toLinearEquiv.symm y, f.toLinearEquiv.symm z])
    rw [hs (B₂ ![x, y, z]), f.map_bracket, hs x, hs y, hs z]

/-- Left-inverse law for `ThreeLieEquiv.symm`. -/
@[simp]
theorem ThreeLieEquiv.symm_apply_apply (f : ThreeLieEquiv R B₁ B₂) (x : A₁) :
    f.symm (f x) = x :=
  f.toLinearEquiv.symm_apply_apply x

/-- Right-inverse law for `ThreeLieEquiv.symm`. -/
@[simp]
theorem ThreeLieEquiv.apply_symm_apply (f : ThreeLieEquiv R B₁ B₂) (y : A₂) :
    f (f.symm y) = y :=
  f.toLinearEquiv.apply_symm_apply y

/-- Composition of $3$-Lie isomorphisms. -/
def ThreeLieEquiv.trans (f : ThreeLieEquiv R B₁ B₂) (g : ThreeLieEquiv R B₂ B₃) :
    ThreeLieEquiv R B₁ B₃ where
  toLinearEquiv := f.toLinearEquiv.trans g.toLinearEquiv
  map_bracket' x y z := by
    change g (f (B₁ ![x, y, z])) = B₃ ![g (f x), g (f y), g (f z)]
    rw [f.map_bracket, g.map_bracket]

/-- Evaluation of `ThreeLieEquiv.trans`. -/
@[simp]
theorem ThreeLieEquiv.trans_apply (f : ThreeLieEquiv R B₁ B₂) (g : ThreeLieEquiv R B₂ B₃)
    (x : A₁) :
    (f.trans g) x = g (f x) :=
  rfl

/-- Forgetful map from `ThreeLieEquiv` to `ThreeLieHom`. -/
def ThreeLieEquiv.toThreeLieHom (f : ThreeLieEquiv R B₁ B₂) : ThreeLieHom R B₁ B₂ where
  toLinearMap := f.toLinearEquiv.toLinearMap
  map_bracket' := f.map_bracket'

/-- Evaluation of `ThreeLieEquiv.toThreeLieHom`. -/
@[simp]
theorem ThreeLieEquiv.toThreeLieHom_apply (f : ThreeLieEquiv R B₁ B₂) (x : A₁) :
    f.toThreeLieHom x = f x :=
  rfl

/-- Transport of `IsThreeLieBracket` across a $3$-Lie isomorphism. -/
theorem ThreeLieEquiv.isThreeLieBracket_iff (f : ThreeLieEquiv R B₁ B₂) :
    B₁.IsThreeLieBracket ↔ B₂.IsThreeLieBracket := by
  constructor
  · intro h₁ x y z u v
    have h := congrArg f (h₁ (f.symm x) (f.symm y) (f.symm z) (f.symm u) (f.symm v))
    change f (B₁ ![B₁ ![f.symm x, f.symm y, f.symm z], f.symm u, f.symm v]) =
      f (B₁ ![B₁ ![f.symm x, f.symm u, f.symm v], f.symm y, f.symm z] +
        B₁ ![B₁ ![f.symm y, f.symm u, f.symm v], f.symm z, f.symm x] +
        B₁ ![B₁ ![f.symm z, f.symm u, f.symm v], f.symm x, f.symm y]) at h
    simpa only [f.map_add, f.map_bracket, f.apply_symm_apply] using h
  · intro h₂ x y z u v
    apply f.toLinearEquiv.injective
    have h := h₂ (f x) (f y) (f z) (f u) (f v)
    change B₂ ![B₂ ![f x, f y, f z], f u, f v] =
      B₂ ![B₂ ![f x, f u, f v], f y, f z] +
        B₂ ![B₂ ![f y, f u, f v], f z, f x] +
        B₂ ![B₂ ![f z, f u, f v], f x, f y] at h
    simpa only [f.coe_toLinearEquiv, f.map_add, f.map_bracket] using h

end ThreeLieAPI

/-- A homomorphism of transposed Poisson $3$-Lie algebras `(A₁, *, B₁) → (A₂, *, B₂)` is an
`R`-linear map preserving both the commutative product and the ternary bracket. -/
structure TransposedPoisson3LieHom (R : Type*) {A₁ A₂ : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing A₁] [Module R A₁] [SMulCommClass R A₁ A₁] [IsScalarTower R A₁ A₁]
    [NonUnitalNonAssocCommRing A₂] [Module R A₂] [SMulCommClass R A₂ A₂] [IsScalarTower R A₂ A₂]
    (B₁ : A₁ [⋀^Fin 3]→ₗ[R] A₁) (B₂ : A₂ [⋀^Fin 3]→ₗ[R] A₂) extends A₁ →ₙₐ[R] A₂ where
  /-- Preservation of the ternary bracket. -/
  map_bracket' : ∀ x y z : A₁, toFun (B₁ ![x, y, z]) = B₂ ![toFun x, toFun y, toFun z]

/-- An isomorphism of transposed Poisson $3$-Lie algebras `(A₁, *, B₁) ≃ (A₂, *, B₂)` is a
non-unital `R`-algebra equivalence preserving the ternary bracket. -/
structure TransposedPoisson3LieEquiv (R : Type*) {A₁ A₂ : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing A₁] [Module R A₁] [SMulCommClass R A₁ A₁] [IsScalarTower R A₁ A₁]
    [NonUnitalNonAssocCommRing A₂] [Module R A₂] [SMulCommClass R A₂ A₂] [IsScalarTower R A₂ A₂]
    (B₁ : A₁ [⋀^Fin 3]→ₗ[R] A₁) (B₂ : A₂ [⋀^Fin 3]→ₗ[R] A₂) extends A₁ ≃ₙₐ[R] A₂ where
  /-- Preservation of the ternary bracket. -/
  map_bracket' : ∀ x y z : A₁, toFun (B₁ ![x, y, z]) = B₂ ![toFun x, toFun y, toFun z]

/-- An automorphism of a transposed Poisson $3$-Lie algebra `(A, *, B)`. -/
abbrev TransposedPoisson3LieAut (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (B : A [⋀^Fin 3]→ₗ[R] A) :=
  TransposedPoisson3LieEquiv R B B

/-- Identity isomorphism of transposed Poisson $3$-Lie algebras. -/
def TransposedPoisson3LieEquiv.refl (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (B : A [⋀^Fin 3]→ₗ[R] A) : TransposedPoisson3LieEquiv R B B where
  toNonUnitalAlgEquiv := NonUnitalAlgEquiv.refl R A
  map_bracket' _ _ _ := rfl

section TransposedPoisson3LieAPI

variable {R A₁ A₂ A₃ : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing A₁] [Module R A₁] [SMulCommClass R A₁ A₁] [IsScalarTower R A₁ A₁]
  [NonUnitalNonAssocCommRing A₂] [Module R A₂] [SMulCommClass R A₂ A₂] [IsScalarTower R A₂ A₂]
  [NonUnitalNonAssocCommRing A₃] [Module R A₃] [SMulCommClass R A₃ A₃] [IsScalarTower R A₃ A₃]
  {B₁ : A₁ [⋀^Fin 3]→ₗ[R] A₁} {B₂ : A₂ [⋀^Fin 3]→ₗ[R] A₂} {B₃ : A₃ [⋀^Fin 3]→ₗ[R] A₃}

instance instFunLikeTP3LieHom : FunLike (TransposedPoisson3LieHom R B₁ B₂) A₁ A₂ where
  coe f := f.toNonUnitalAlgHom
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

instance instFunLikeTP3LieEquiv : FunLike (TransposedPoisson3LieEquiv R B₁ B₂) A₁ A₂ where
  coe f := f.toNonUnitalAlgEquiv
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

@[ext]
theorem TransposedPoisson3LieHom.ext {f g : TransposedPoisson3LieHom R B₁ B₂}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[ext]
theorem TransposedPoisson3LieEquiv.ext {f g : TransposedPoisson3LieEquiv R B₁ B₂}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of a `TransposedPoisson3LieHom` on a product. -/
@[simp, grind =]
theorem TransposedPoisson3LieHom.map_mul (f : TransposedPoisson3LieHom R B₁ B₂) (x y : A₁) :
    f (x * y) = f x * f y :=
  f.toNonUnitalAlgHom.map_mul x y

/-- Evaluation of a `TransposedPoisson3LieHom` on a ternary bracket. -/
@[simp, grind =]
theorem TransposedPoisson3LieHom.map_bracket (f : TransposedPoisson3LieHom R B₁ B₂)
    (x y z : A₁) :
    f (B₁ ![x, y, z]) = B₂ ![f x, f y, f z] :=
  f.map_bracket' x y z

/-- Evaluation of a `TransposedPoisson3LieEquiv` on a product. -/
@[simp, grind =]
theorem TransposedPoisson3LieEquiv.map_mul (f : TransposedPoisson3LieEquiv R B₁ B₂) (x y : A₁) :
    f (x * y) = f x * f y :=
  f.toNonUnitalAlgEquiv.map_mul x y

/-- Evaluation of a `TransposedPoisson3LieEquiv` on a ternary bracket. -/
@[simp, grind =]
theorem TransposedPoisson3LieEquiv.map_bracket (f : TransposedPoisson3LieEquiv R B₁ B₂)
    (x y z : A₁) :
    f (B₁ ![x, y, z]) = B₂ ![f x, f y, f z] :=
  f.map_bracket' x y z

/-- Evaluation of a `TransposedPoisson3LieEquiv` on addition. -/
@[simp]
theorem TransposedPoisson3LieEquiv.map_add (f : TransposedPoisson3LieEquiv R B₁ B₂) (x y : A₁) :
    f (x + y) = f x + f y :=
  f.toNonUnitalAlgEquiv.map_add x y

/-- Evaluation of a `TransposedPoisson3LieEquiv` on natural-number scalar multiplication. -/
@[simp]
theorem TransposedPoisson3LieEquiv.map_nsmul (f : TransposedPoisson3LieEquiv R B₁ B₂)
    (n : ℕ) (x : A₁) :
    f (n • x) = n • f x :=
  _root_.map_nsmul f.toNonUnitalAlgEquiv.toRingEquiv n x

/-- Evaluation of a `TransposedPoisson3LieEquiv` on `R`-scalar multiplication. -/
@[simp]
theorem TransposedPoisson3LieEquiv.map_smul (f : TransposedPoisson3LieEquiv R B₁ B₂)
    (r : R) (x : A₁) :
    f (r • x) = r • f x :=
  f.toNonUnitalAlgEquiv.toLinearEquiv.map_smul r x

/-- Evaluation of `TransposedPoisson3LieEquiv.refl`. -/
@[simp]
theorem TransposedPoisson3LieEquiv.refl_apply (x : A₁) :
    TransposedPoisson3LieEquiv.refl R B₁ x = x :=
  rfl

/-- Inverse of a transposed Poisson $3$-Lie algebra isomorphism. -/
def TransposedPoisson3LieEquiv.symm (f : TransposedPoisson3LieEquiv R B₁ B₂) :
    TransposedPoisson3LieEquiv R B₂ B₁ where
  toNonUnitalAlgEquiv := f.toNonUnitalAlgEquiv.symm
  map_bracket' x y z := by
    apply f.toNonUnitalAlgEquiv.injective
    have hs : ∀ w, f (f.toNonUnitalAlgEquiv.symm w) = w := f.toNonUnitalAlgEquiv.apply_symm_apply
    change f (f.toNonUnitalAlgEquiv.symm (B₂ ![x, y, z])) =
      f (B₁ ![f.toNonUnitalAlgEquiv.symm x, f.toNonUnitalAlgEquiv.symm y,
        f.toNonUnitalAlgEquiv.symm z])
    rw [hs (B₂ ![x, y, z]), f.map_bracket, hs x, hs y, hs z]

/-- Left-inverse law for `TransposedPoisson3LieEquiv.symm`. -/
@[simp]
theorem TransposedPoisson3LieEquiv.symm_apply_apply (f : TransposedPoisson3LieEquiv R B₁ B₂)
    (x : A₁) :
    f.symm (f x) = x :=
  f.toNonUnitalAlgEquiv.symm_apply_apply x

/-- Right-inverse law for `TransposedPoisson3LieEquiv.symm`. -/
@[simp]
theorem TransposedPoisson3LieEquiv.apply_symm_apply (f : TransposedPoisson3LieEquiv R B₁ B₂)
    (y : A₂) :
    f (f.symm y) = y :=
  f.toNonUnitalAlgEquiv.apply_symm_apply y

/-- Composition of transposed Poisson $3$-Lie algebra isomorphisms. -/
def TransposedPoisson3LieEquiv.trans (f : TransposedPoisson3LieEquiv R B₁ B₂)
    (g : TransposedPoisson3LieEquiv R B₂ B₃) : TransposedPoisson3LieEquiv R B₁ B₃ where
  toNonUnitalAlgEquiv := f.toNonUnitalAlgEquiv.trans g.toNonUnitalAlgEquiv
  map_bracket' x y z := by
    change g (f (B₁ ![x, y, z])) = B₃ ![g (f x), g (f y), g (f z)]
    rw [f.map_bracket, g.map_bracket]

/-- Evaluation of `TransposedPoisson3LieEquiv.trans`. -/
@[simp]
theorem TransposedPoisson3LieEquiv.trans_apply (f : TransposedPoisson3LieEquiv R B₁ B₂)
    (g : TransposedPoisson3LieEquiv R B₂ B₃) (x : A₁) :
    (f.trans g) x = g (f x) :=
  rfl

/-- Underlying $3$-Lie isomorphism of a transposed Poisson $3$-Lie isomorphism. -/
def TransposedPoisson3LieEquiv.toThreeLieEquiv (f : TransposedPoisson3LieEquiv R B₁ B₂) :
    ThreeLieEquiv R B₁ B₂ where
  toLinearEquiv := f.toNonUnitalAlgEquiv.toLinearEquiv
  map_bracket' := f.map_bracket'

/-- Evaluation of `TransposedPoisson3LieEquiv.toThreeLieEquiv`. -/
@[simp]
theorem TransposedPoisson3LieEquiv.toThreeLieEquiv_apply
    (f : TransposedPoisson3LieEquiv R B₁ B₂) (x : A₁) :
    f.toThreeLieEquiv x = f x :=
  rfl

/-- Transport of `IsTransposedPoisson3Lie` across a transposed Poisson $3$-Lie isomorphism. -/
theorem TransposedPoisson3LieEquiv.isTransposedPoisson3Lie_iff
    (f : TransposedPoisson3LieEquiv R B₁ B₂) :
    B₁.IsTransposedPoisson3Lie ↔ B₂.IsTransposedPoisson3Lie := by
  have h3 := f.toThreeLieEquiv.isThreeLieBracket_iff
  rw [AlternatingMap.isTransposedPoisson3Lie_iff, AlternatingMap.isTransposedPoisson3Lie_iff, h3]
  refine and_congr_right fun _ ↦ ⟨fun h₁ x y z u ↦ ?_, fun h₂ x y z u ↦ ?_⟩
  · have h := congrArg f (h₁ (f.symm x) (f.symm y) (f.symm z) (f.symm u))
    change f ((3 : ℕ) • (f.symm u * B₁ ![f.symm x, f.symm y, f.symm z])) =
      f (B₁ ![f.symm u * f.symm x, f.symm y, f.symm z] +
        B₁ ![f.symm x, f.symm u * f.symm y, f.symm z] +
        B₁ ![f.symm x, f.symm y, f.symm u * f.symm z]) at h
    simpa only [f.map_nsmul, f.map_add, f.map_mul, f.map_bracket, f.apply_symm_apply] using h
  · apply f.toNonUnitalAlgEquiv.injective
    have h := h₂ (f x) (f y) (f z) (f u)
    change (3 : ℕ) • (f u * B₂ ![f x, f y, f z]) =
      B₂ ![f u * f x, f y, f z] + B₂ ![f x, f u * f y, f z] +
        B₂ ![f x, f y, f u * f z] at h
    change f.toNonUnitalAlgEquiv ((3 : ℕ) • (u * B₁ ![x, y, z])) =
      f.toNonUnitalAlgEquiv (B₁ ![u * x, y, z] + B₁ ![x, u * y, z] + B₁ ![x, y, u * z])
    calc f.toNonUnitalAlgEquiv ((3 : ℕ) • (u * B₁ ![x, y, z]))
        = (3 : ℕ) • f (u * B₁ ![x, y, z]) := f.map_nsmul 3 _
      _ = (3 : ℕ) • (f u * B₂ ![f x, f y, f z]) := by rw [f.map_mul, f.map_bracket]
      _ = B₂ ![f u * f x, f y, f z] + B₂ ![f x, f u * f y, f z] + B₂ ![f x, f y, f u * f z] := h
      _ = f.toNonUnitalAlgEquiv (B₁ ![u * x, y, z] + B₁ ![x, u * y, z] + B₁ ![x, y, u * z]) := by
          symm
          change f (B₁ ![u * x, y, z] + B₁ ![x, u * y, z] + B₁ ![x, y, u * z]) = _
          rw [f.map_add, f.map_add, f.map_bracket, f.map_bracket, f.map_bracket,
            f.map_mul, f.map_mul, f.map_mul]

end TransposedPoisson3LieAPI

end Morphisms

/-! ### 3. Structure-Constant Characterizations of $\frac{1}{3}$-Derivations and Automorphisms -/

section StructureConstants

variable {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Structure constants `C i j k s = b.repr (B ![b i, b j, b k]) s` of an alternating ternary
bracket `B` relative to a basis `b`. -/
noncomputable def structureConstants (b : Module.Basis ι R A) (B : A [⋀^Fin 3]→ₗ[R] A)
    (i j k s : ι) : R :=
  b.repr (B ![b i, b j, b k]) s

/-- Definitional unfolding of `AlternatingMap.structureConstants`. -/
theorem structureConstants_def (b : Module.Basis ι R A) (B : A [⋀^Fin 3]→ₗ[R] A) (i j k s : ι) :
    B.structureConstants b i j k s = b.repr (B ![b i, b j, b k]) s :=
  rfl

/-- Expansion of `B ![b i, b j, b k]` in the basis `b` via `structureConstants` when `ι` is
finite. -/
theorem apply_basis_eq_sum_structureConstants [Fintype ι] (b : Module.Basis ι R A)
    (B : A [⋀^Fin 3]→ₗ[R] A) (i j k : ι) :
    B ![b i, b j, b k] = ∑ s : ι, B.structureConstants b i j k s • b s := by
  have h := (b.sum_repr (B ![b i, b j, b k])).symm
  exact h.trans (Finset.sum_congr rfl fun s _ ↦ by rw [structureConstants_def])

/-- Helper: applying `B` to three `b`-expansions expands as a triple sum. -/
private lemma apply_basis_triple_sum [Fintype ι] (b : Module.Basis ι R A)
    (B : A [⋀^Fin 3]→ₗ[R] A) (u v w : A) :
    B ![u, v, w] =
      ∑ p : ι, ∑ q : ι, ∑ r : ι,
        (b.repr u p * b.repr v q * b.repr w r) • B ![b p, b q, b r] := by
  have hu := (b.sum_repr u).symm
  have hv := (b.sum_repr v).symm
  have hw := (b.sum_repr w).symm
  conv_lhs => rw [hu]
  rw [(map_sum_slots B Finset.univ (fun p ↦ b.repr u p • b p) 0 v w).1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(map_smul_slots B (b.repr u p) (b p) v w).1]
  conv_lhs => rw [hv]
  rw [(map_sum_slots B Finset.univ (fun q ↦ b.repr v q • b q) (b p) 0 w).2.1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(map_smul_slots B (b.repr v q) (b p) (b q) w).2.1]
  conv_lhs => rw [hw]
  rw [(map_sum_slots B Finset.univ (fun r ↦ b.repr w r • b r) (b p) (b q) 0).2.2,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [(map_smul_slots B (b.repr w r) (b p) (b q) (b r)).2.2, smul_smul, smul_smul, mul_assoc]

/-- Helper: applying `B ![φ x, y, z]` expands via `b`-coordinates of `x, y, z`. -/
private lemma apply_map_first_triple_sum [Fintype ι] (b : Module.Basis ι R A)
    (B : A [⋀^Fin 3]→ₗ[R] A) (φ : A →ₗ[R] A) (x y z : A) :
    B ![φ x, y, z] =
      ∑ p : ι, ∑ q : ι, ∑ r : ι,
        (b.repr x p * b.repr y q * b.repr z r) • B ![φ (b p), b q, b r] := by
  have hx : φ x = ∑ p : ι, b.repr x p • φ (b p) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul φ _ _
  have hy := (b.sum_repr y).symm
  have hz := (b.sum_repr z).symm
  conv_lhs => rw [hx]
  rw [(map_sum_slots B Finset.univ (fun p ↦ b.repr x p • φ (b p)) 0 y z).1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(map_smul_slots B (b.repr x p) (φ (b p)) y z).1]
  conv_lhs => rw [hy]
  rw [(map_sum_slots B Finset.univ (fun q ↦ b.repr y q • b q) (φ (b p)) 0 z).2.1,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(map_smul_slots B (b.repr y q) (φ (b p)) (b q) z).2.1]
  conv_lhs => rw [hz]
  rw [(map_sum_slots B Finset.univ (fun r ↦ b.repr z r • b r) (φ (b p)) (b q) 0).2.2,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [(map_smul_slots B (b.repr z r) (φ (b p)) (b q) (b r)).2.2, smul_smul, smul_smul, mul_assoc]

/-- Helper: applying `B ![x, φ y, z]` expands via `b`-coordinates of `x, y, z`. -/
private lemma apply_map_second_triple_sum [Fintype ι] (b : Module.Basis ι R A)
    (B : A [⋀^Fin 3]→ₗ[R] A) (φ : A →ₗ[R] A) (x y z : A) :
    B ![x, φ y, z] =
      ∑ p : ι, ∑ q : ι, ∑ r : ι,
        (b.repr x p * b.repr y q * b.repr z r) • B ![b p, φ (b q), b r] := by
  have hx := (b.sum_repr x).symm
  have hy : φ y = ∑ q : ι, b.repr y q • φ (b q) := by
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ map_smul φ _ _
  have hz := (b.sum_repr z).symm
  conv_lhs => rw [hx]
  rw [(map_sum_slots B Finset.univ (fun p ↦ b.repr x p • b p) 0 (φ y) z).1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(map_smul_slots B (b.repr x p) (b p) (φ y) z).1]
  conv_lhs => rw [hy]
  rw [(map_sum_slots B Finset.univ (fun q ↦ b.repr y q • φ (b q)) (b p) 0 z).2.1,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(map_smul_slots B (b.repr y q) (b p) (φ (b q)) z).2.1]
  conv_lhs => rw [hz]
  rw [(map_sum_slots B Finset.univ (fun r ↦ b.repr z r • b r) (b p) (φ (b q)) 0).2.2,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [(map_smul_slots B (b.repr z r) (b p) (φ (b q)) (b r)).2.2, smul_smul, smul_smul, mul_assoc]

/-- Helper: applying `B ![x, y, φ z]` expands via `b`-coordinates of `x, y, z`. -/
private lemma apply_map_third_triple_sum [Fintype ι] (b : Module.Basis ι R A)
    (B : A [⋀^Fin 3]→ₗ[R] A) (φ : A →ₗ[R] A) (x y z : A) :
    B ![x, y, φ z] =
      ∑ p : ι, ∑ q : ι, ∑ r : ι,
        (b.repr x p * b.repr y q * b.repr z r) • B ![b p, b q, φ (b r)] := by
  have hx := (b.sum_repr x).symm
  have hy := (b.sum_repr y).symm
  have hz : φ z = ∑ r : ι, b.repr z r • φ (b r) := by
    conv_lhs => rw [← b.sum_repr z]
    rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ map_smul φ _ _
  conv_lhs => rw [hx]
  rw [(map_sum_slots B Finset.univ (fun p ↦ b.repr x p • b p) 0 y (φ z)).1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(map_smul_slots B (b.repr x p) (b p) y (φ z)).1]
  conv_lhs => rw [hy]
  rw [(map_sum_slots B Finset.univ (fun q ↦ b.repr y q • b q) (b p) 0 (φ z)).2.1,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(map_smul_slots B (b.repr y q) (b p) (b q) (φ z)).2.1]
  conv_lhs => rw [hz]
  rw [(map_sum_slots B Finset.univ (fun r ↦ b.repr z r • φ (b r)) (b p) (b q) 0).2.2,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [(map_smul_slots B (b.repr z r) (b p) (b q) (φ (b r))).2.2, smul_smul, smul_smul, mul_assoc]

/-- Basis characterization of `IsOneThirdDerivation` in terms of structure constants:
if `B ![b i, b j, b k] = ∑ s, C i j k s • b s` and `φ (b i) = ∑ j, β i j • b j`, then `φ` is a
`1/3`-derivation of `B` if and only if for all `i, j, k, t : ι`,
`∑ s, (C s j k t * β i s + C i s k t * β j s + C i j s t * β k s - 3 * C i j k s * β s t) = 0`. -/
theorem isOneThirdDerivation_iff_structureConstants [Fintype ι] (b : Module.Basis ι R A)
    (B : A [⋀^Fin 3]→ₗ[R] A) (φ : A →ₗ[R] A) :
    B.IsOneThirdDerivation φ ↔
      ∀ i j k t : ι,
        ∑ s : ι,
          (B.structureConstants b s j k t * b.repr (φ (b i)) s +
            B.structureConstants b i s k t * b.repr (φ (b j)) s +
            B.structureConstants b i j s t * b.repr (φ (b k)) s -
            3 * B.structureConstants b i j k s * b.repr (φ (b s)) t) = 0 := by
  have hbasis_eval : ∀ i j k t : ι,
      b.repr (B ![φ (b i), b j, b k] + B ![b i, φ (b j), b k] + B ![b i, b j, φ (b k)] -
          (3 : R) • φ (B ![b i, b j, b k])) t =
        ∑ s : ι,
          (B.structureConstants b s j k t * b.repr (φ (b i)) s +
            B.structureConstants b i s k t * b.repr (φ (b j)) s +
            B.structureConstants b i j s t * b.repr (φ (b k)) s -
            3 * B.structureConstants b i j k s * b.repr (φ (b s)) t) := fun i j k t ↦ by
    have h1 : B ![φ (b i), b j, b k] =
        ∑ s : ι, b.repr (φ (b i)) s • B ![b s, b j, b k] := by
      have hs := (b.sum_repr (φ (b i))).symm
      conv_lhs => rw [hs]
      rw [(map_sum_slots B Finset.univ (fun s ↦ b.repr (φ (b i)) s • b s) 0 (b j) (b k)).1]
      exact Finset.sum_congr rfl fun s _ ↦
        (map_smul_slots B (b.repr (φ (b i)) s) (b s) (b j) (b k)).1
    have h2 : B ![b i, φ (b j), b k] =
        ∑ s : ι, b.repr (φ (b j)) s • B ![b i, b s, b k] := by
      have hs := (b.sum_repr (φ (b j))).symm
      conv_lhs => rw [hs]
      rw [(map_sum_slots B Finset.univ (fun s ↦ b.repr (φ (b j)) s • b s) (b i) 0 (b k)).2.1]
      exact Finset.sum_congr rfl fun s _ ↦
        (map_smul_slots B (b.repr (φ (b j)) s) (b i) (b s) (b k)).2.1
    have h3 : B ![b i, b j, φ (b k)] =
        ∑ s : ι, b.repr (φ (b k)) s • B ![b i, b j, b s] := by
      have hs := (b.sum_repr (φ (b k))).symm
      conv_lhs => rw [hs]
      rw [(map_sum_slots B Finset.univ (fun s ↦ b.repr (φ (b k)) s • b s) (b i) (b j) 0).2.2]
      exact Finset.sum_congr rfl fun s _ ↦
        (map_smul_slots B (b.repr (φ (b k)) s) (b i) (b j) (b s)).2.2
    have h4 : φ (B ![b i, b j, b k]) =
        ∑ s : ι, B.structureConstants b i j k s • φ (b s) := by
      rw [apply_basis_eq_sum_structureConstants b B i j k, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ map_smul φ _ _
    rw [h1, h2, h3, h4]
    simp only [map_sub, map_add, map_smul, map_sum, FunLike.coe_sub, FunLike.coe_add,
      FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sum_apply,
      smul_eq_mul, structureConstants_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [isOneThirdDerivation_iff_smul_three]
  constructor
  · intro hφ i j k t
    have h := hbasis_eval i j k t
    have h0 : B ![φ (b i), b j, b k] + B ![b i, φ (b j), b k] + B ![b i, b j, φ (b k)] -
        (3 : R) • φ (B ![b i, b j, b k]) = 0 :=
      sub_eq_zero.mpr (hφ (b i) (b j) (b k)).symm
    rw [h0] at h
    simpa using h.symm
  · intro hC x y z
    have hbasis : ∀ i j k : ι,
        (3 : R) • φ (B ![b i, b j, b k]) =
          B ![φ (b i), b j, b k] + B ![b i, φ (b j), b k] + B ![b i, b j, φ (b k)] := by
      intro i j k
      apply symm
      apply sub_eq_zero.mp
      apply b.repr.injective
      ext t
      rw [hbasis_eval i j k t, hC i j k t]
      simp
    have hlhs : (3 : R) • φ (B ![x, y, z]) =
        ∑ p : ι, ∑ q : ι, ∑ r : ι,
          (b.repr x p * b.repr y q * b.repr z r) • ((3 : R) • φ (B ![b p, b q, b r])) := by
      rw [apply_basis_triple_sum b B x y z, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, smul_comm (3 : R)]
    rw [hlhs, apply_map_first_triple_sum b, apply_map_second_triple_sum b,
      apply_map_third_triple_sum b]
    have hadd₃ : ∀ (f₁ f₂ f₃ : ι → ι → ι → A),
        (∑ p : ι, ∑ q : ι, ∑ r : ι, f₁ p q r) + (∑ p : ι, ∑ q : ι, ∑ r : ι, f₂ p q r) +
            (∑ p : ι, ∑ q : ι, ∑ r : ι, f₃ p q r) =
          ∑ p : ι, ∑ q : ι, ∑ r : ι, (f₁ p q r + f₂ p q r + f₃ p q r) := fun f₁ f₂ f₃ ↦ by
      simp_rw [← Finset.sum_add_distrib]
    rw [hadd₃]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← smul_add, ← smul_add, hbasis p q r]

/-- Basis characterization of $3$-Lie endomorphisms in terms of structure constants:
a linear map `φ : A →ₗ[R] A` preserves `B` (i.e., `φ (B ![x, y, z]) = B ![φ x, φ y, φ z]` for
all `x, y, z`) if and only if for all `i, j, k, t : ι`,
`∑ u, ∑ v, ∑ w, λ i u * λ j v * λ k w * C u v w t - ∑ s, C i j k s * λ s t = 0`,
where `λ i j = b.repr (φ (b i)) j`. -/
theorem isThreeLieHom_iff_structureConstants [Fintype ι] (b : Module.Basis ι R A)
    (B : A [⋀^Fin 3]→ₗ[R] A) (φ : A →ₗ[R] A) :
    (∀ x y z : A, φ (B ![x, y, z]) = B ![φ x, φ y, φ z]) ↔
      ∀ i j k t : ι,
        (∑ u : ι, ∑ v : ι, ∑ w : ι,
          b.repr (φ (b i)) u * b.repr (φ (b j)) v * b.repr (φ (b k)) w *
            B.structureConstants b u v w t) -
        ∑ s : ι, B.structureConstants b i j k s * b.repr (φ (b s)) t = 0 := by
  have hbasis_eval : ∀ i j k t : ι,
      b.repr (B ![φ (b i), φ (b j), φ (b k)] - φ (B ![b i, b j, b k])) t =
        (∑ u : ι, ∑ v : ι, ∑ w : ι,
          b.repr (φ (b i)) u * b.repr (φ (b j)) v * b.repr (φ (b k)) w *
            B.structureConstants b u v w t) -
        ∑ s : ι, B.structureConstants b i j k s * b.repr (φ (b s)) t := fun i j k t ↦ by
    have h1 := apply_basis_triple_sum b B (φ (b i)) (φ (b j)) (φ (b k))
    have h2 : φ (B ![b i, b j, b k]) =
        ∑ s : ι, B.structureConstants b i j k s • φ (b s) := by
      rw [apply_basis_eq_sum_structureConstants b B i j k, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ map_smul φ _ _
    rw [h1, h2]
    simp only [map_sub, map_sum, map_smul, FunLike.coe_sub, Pi.sub_apply, sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, structureConstants_def]
  constructor
  · intro hφ i j k t
    have h := hbasis_eval i j k t
    have h0 : B ![φ (b i), φ (b j), φ (b k)] - φ (B ![b i, b j, b k]) = 0 :=
      sub_eq_zero.mpr (hφ (b i) (b j) (b k)).symm
    rw [h0] at h
    simpa using h.symm
  · intro hC x y z
    have hbasis : ∀ i j k : ι, φ (B ![b i, b j, b k]) = B ![φ (b i), φ (b j), φ (b k)] := by
      intro i j k
      apply symm
      apply sub_eq_zero.mp
      apply b.repr.injective
      ext t
      rw [hbasis_eval i j k t, hC i j k t]
      simp
    have hlhs : φ (B ![x, y, z]) =
        ∑ p : ι, ∑ q : ι, ∑ r : ι,
          (b.repr x p * b.repr y q * b.repr z r) • φ (B ![b p, b q, b r]) := by
      rw [apply_basis_triple_sum b B x y z, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ map_smul φ _ _
    have hrhs : B ![φ x, φ y, φ z] =
        ∑ p : ι, ∑ q : ι, ∑ r : ι,
          (b.repr x p * b.repr y q * b.repr z r) • B ![φ (b p), φ (b q), φ (b r)] := by
      have hx : φ x = ∑ p : ι, b.repr x p • φ (b p) := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul φ _ _
      have hy : φ y = ∑ q : ι, b.repr y q • φ (b q) := by
        conv_lhs => rw [← b.sum_repr y]
        rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ map_smul φ _ _
      have hz : φ z = ∑ r : ι, b.repr z r • φ (b r) := by
        conv_lhs => rw [← b.sum_repr z]
        rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ map_smul φ _ _
      conv_lhs => rw [hx]
      rw [(map_sum_slots B Finset.univ (fun p ↦ b.repr x p • φ (b p)) 0 (φ y) (φ z)).1]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [(map_smul_slots B (b.repr x p) (φ (b p)) (φ y) (φ z)).1]
      conv_lhs => rw [hy]
      rw [(map_sum_slots B Finset.univ (fun q ↦ b.repr y q • φ (b q)) (φ (b p)) 0 (φ z)).2.1,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [(map_smul_slots B (b.repr y q) (φ (b p)) (φ (b q)) (φ z)).2.1]
      conv_lhs => rw [hz]
      rw [(map_sum_slots B Finset.univ (fun r ↦ b.repr z r • φ (b r)) (φ (b p))
        (φ (b q)) 0).2.2, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(map_smul_slots B (b.repr z r) (φ (b p)) (φ (b q)) (φ (b r))).2.2,
        smul_smul, smul_smul, mul_assoc]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ by rw [hbasis p q r]

/-- Basis characterization of $3$-Lie automorphisms: a linear map `φ : A →ₗ[R] A` underlies a
$3$-Lie automorphism `ThreeLieAut R B` if and only if `φ` is bijective and its matrix entries
`λ i j = b.repr (φ (b i)) j` satisfy the structure-constant preservation equation. -/
theorem isThreeLieAut_iff_structureConstants [Fintype ι] (b : Module.Basis ι R A)
    (B : A [⋀^Fin 3]→ₗ[R] A) (φ : A →ₗ[R] A) :
    (∃ e : ThreeLieAut R B, e.toLinearEquiv.toLinearMap = φ) ↔
      Function.Bijective φ ∧
        ∀ i j k t : ι,
          (∑ u : ι, ∑ v : ι, ∑ w : ι,
            b.repr (φ (b i)) u * b.repr (φ (b j)) v * b.repr (φ (b k)) w *
              B.structureConstants b u v w t) -
          ∑ s : ι, B.structureConstants b i j k s * b.repr (φ (b s)) t = 0 := by
  rw [← isThreeLieHom_iff_structureConstants b B φ]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toLinearEquiv.bijective, e.map_bracket⟩
  · rintro ⟨hbij, hbr⟩
    refine ⟨⟨LinearEquiv.ofBijective φ hbij, fun x y z ↦ hbr x y z⟩, ?_⟩
    ext x; rfl

end StructureConstants

/-! ### 4. The Canonical Unique Nontrivial $3$-Dimensional $3$-Lie Algebra `A₃` -/

section ModelA3

/-- Canonical nontrivial $3$-Lie bracket on `Fin 3 → R`:
`modelBracketA3 R ![u, v, w] = Matrix.det ![u, v, w] • Pi.single 0 1`,
whose unique nonzero basis bracket is `[e₀, e₁, e₂] = e₀`. -/
def modelBracketA3 (R : Type*) [CommRing R] : (Fin 3 → R) [⋀^Fin 3]→ₗ[R] (Fin 3 → R) :=
  (Matrix.detRowAlternating (R := R) (n := Fin 3)).smulRight (Pi.single (0 : Fin 3) (1 : R))

/-- Evaluation of `AlternatingMap.modelBracketA3` on a triple `v : Fin 3 → Fin 3 → R`. -/
@[simp, grind =]
theorem modelBracketA3_apply (R : Type*) [CommRing R] (v : Fin 3 → Fin 3 → R) :
    modelBracketA3 R v = Matrix.det v • Pi.single (0 : Fin 3) (1 : R) :=
  rfl

/-- Explicit coordinate formula for `modelBracketA3 R ![x, y, z]`. -/
theorem modelBracketA3_apply_fin3 (R : Type*) [CommRing R] (x y z : Fin 3 → R) (i : Fin 3) :
    modelBracketA3 R ![x, y, z] i =
      if i = 0 then
        x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
          x 2 * (y 0 * z 1 - y 1 * z 0)
      else 0 := by
  simp only [modelBracketA3_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with hi
  · rw [mul_one]
    change Matrix.det (Matrix.of ![x, y, z]) = _
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [mul_zero]

/-- On the standard basis of `Fin 3 → R`, `modelBracketA3 R ![e₀, e₁, e₂] = e₀`. -/
theorem modelBracketA3_stdBasis (R : Type*) [CommRing R] :
    modelBracketA3 R ![Pi.single (0 : Fin 3) 1, Pi.single (1 : Fin 3) 1, Pi.single (2 : Fin 3) 1] =
      Pi.single (0 : Fin 3) (1 : R) := by
  ext i
  rw [modelBracketA3_apply_fin3]
  fin_cases i <;> simp

/-- `modelBracketA3 R` is nonzero whenever `R` is nontrivial. -/
theorem modelBracketA3_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    modelBracketA3 R ≠ 0 := by
  intro h
  have h0 := congrArg (fun f ↦
    f ![Pi.single (0 : Fin 3) 1, Pi.single (1 : Fin 3) 1, Pi.single (2 : Fin 3) 1] 0) h
  simp only [modelBracketA3_stdBasis, Pi.single_eq_same, zero_apply, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- `modelBracketA3 R` satisfies the Filippov Fundamental Identity over every commutative ring. -/
theorem isThreeLieBracket_modelBracketA3 (R : Type*) [CommRing R] :
    (modelBracketA3 R).IsThreeLieBracket := by
  intro x y z u v
  ext i
  simp only [Pi.add_apply, modelBracketA3_apply_fin3]
  fin_cases i <;> simp; ring

/-- Helper: every alternating trilinear map `B` on a `3`-element basis `b` is the determinant
multiplied by `B ![b 0, b 1, b 2]`. -/
private lemma alternating_fin3_eq_det_smul {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (b : Module.Basis (Fin 3) K V) (B : V [⋀^Fin 3]→ₗ[K] V) (v : Fin 3 → V) :
    B v = Matrix.det (Matrix.of fun i j ↦ b.repr (v i) j) • B ![b 0, b 1, b 2] := by
  have h012 : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [h012, apply_basis_triple_sum b B (v 0) (v 1) (v 2)]
  have h021 : B ![b 0, b 2, b 1] = -B ![b 0, b 1, b 2] := by
    have h := B.map_swap (![b 0, b 2, b 1] : Fin 3 → V) (show (1 : Fin 3) ≠ 2 by decide)
    have heq : (![b 0, b 2, b 1] : Fin 3 → V) ∘ Equiv.swap (1 : Fin 3) 2 = ![b 0, b 1, b 2] := by
      ext i; fin_cases i <;> rfl
    rw [heq] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have h102 : B ![b 1, b 0, b 2] = -B ![b 0, b 1, b 2] := by
    have h := B.map_swap (![b 1, b 0, b 2] : Fin 3 → V) (show (0 : Fin 3) ≠ 1 by decide)
    have heq : (![b 1, b 0, b 2] : Fin 3 → V) ∘ Equiv.swap (0 : Fin 3) 1 = ![b 0, b 1, b 2] := by
      ext i; fin_cases i <;> rfl
    rw [heq] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have h120 : B ![b 1, b 2, b 0] = B ![b 0, b 1, b 2] := by
    have h := B.map_swap (![b 1, b 2, b 0] : Fin 3 → V) (show (1 : Fin 3) ≠ 2 by decide)
    have heq : (![b 1, b 2, b 0] : Fin 3 → V) ∘ Equiv.swap (1 : Fin 3) 2 = ![b 1, b 0, b 2] := by
      ext i; fin_cases i <;> rfl
    rw [heq, h102] at h
    exact neg_injective h.symm
  have h201 : B ![b 2, b 0, b 1] = B ![b 0, b 1, b 2] := by
    have h := B.map_swap (![b 2, b 0, b 1] : Fin 3 → V) (show (0 : Fin 3) ≠ 1 by decide)
    have heq : (![b 2, b 0, b 1] : Fin 3 → V) ∘ Equiv.swap (0 : Fin 3) 1 = ![b 0, b 2, b 1] := by
      ext i; fin_cases i <;> rfl
    rw [heq, h021] at h
    exact neg_injective h.symm
  have h210 : B ![b 2, b 1, b 0] = -B ![b 0, b 1, b 2] := by
    have h := B.map_swap (![b 2, b 1, b 0] : Fin 3 → V) (show (0 : Fin 3) ≠ 2 by decide)
    have heq : (![b 2, b 1, b 0] : Fin 3 → V) ∘ Equiv.swap (0 : Fin 3) 2 = ![b 0, b 1, b 2] := by
      ext i; fin_cases i <;> rfl
    rw [heq] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hrep : ∀ i j k : Fin 3, (i = j ∨ i = k ∨ j = k) → B ![b i, b j, b k] = 0 := fun i j k h ↦ by
    rcases h with rfl | rfl | rfl
    · exact B.map_eq_zero_of_eq (![b i, b i, b k] : Fin 3 → V) (i := 0) (j := 1) rfl (by decide)
    · exact B.map_eq_zero_of_eq (![b i, b j, b i] : Fin 3 → V) (i := 0) (j := 2) rfl (by decide)
    · exact B.map_eq_zero_of_eq (![b i, b j, b j] : Fin 3 → V) (i := 1) (j := 2) rfl (by decide)
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.det_fin_three, Matrix.of_apply]
  rw [hrep 0 0 0 (Or.inl rfl), hrep 0 0 1 (Or.inl rfl), hrep 0 0 2 (Or.inl rfl),
    hrep 0 1 0 (Or.inr (Or.inl rfl)), hrep 0 1 1 (Or.inr (Or.inr rfl)),
    hrep 0 2 0 (Or.inr (Or.inl rfl)), hrep 0 2 2 (Or.inr (Or.inr rfl)),
    hrep 1 0 0 (Or.inr (Or.inr rfl)), hrep 1 0 1 (Or.inr (Or.inl rfl)),
    hrep 1 1 0 (Or.inl rfl), hrep 1 1 1 (Or.inl rfl), hrep 1 1 2 (Or.inl rfl),
    hrep 1 2 1 (Or.inr (Or.inl rfl)), hrep 1 2 2 (Or.inr (Or.inr rfl)),
    hrep 2 0 0 (Or.inr (Or.inr rfl)), hrep 2 0 2 (Or.inr (Or.inl rfl)),
    hrep 2 1 1 (Or.inr (Or.inr rfl)), hrep 2 1 2 (Or.inr (Or.inl rfl)),
    hrep 2 2 0 (Or.inl rfl), hrep 2 2 1 (Or.inl rfl), hrep 2 2 2 (Or.inl rfl),
    h021, h102, h120, h201, h210]
  simp only [smul_zero, add_zero, zero_add, smul_neg, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hcoef :
      ∀ c012 c021 c102 c120 c201 c210 : K,
        c012 • B ![b 0, b 1, b 2] + -((c021 • B ![b 0, b 1, b 2])) +
            (-((c102 • B ![b 0, b 1, b 2])) + c120 • B ![b 0, b 1, b 2]) +
          (c201 • B ![b 0, b 1, b 2] + -((c210 • B ![b 0, b 1, b 2]))) =
        (c012 - c021 - c102 + c120 + c201 - c210) • B ![b 0, b 1, b 2] := by
    intro c012 c021 c102 c120 c201 c210
    simp only [sub_eq_add_neg, add_smul, neg_smul]
    abel
  rw [hcoef]

/-- Uniqueness of the nontrivial $3$-dimensional $3$-Lie algebra over any field `K`:
every nontrivial $3$-Lie bracket `B` on a $3$-dimensional `K`-vector space `V` is isomorphic
(as a $3$-Lie algebra) to `(Fin 3 → K, modelBracketA3 K)`. -/
theorem exists_threeLieEquiv_modelBracketA3 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 3) {B : V [⋀^Fin 3]→ₗ[K] V} (hB : B ≠ 0) :
    Nonempty (ThreeLieEquiv K B (modelBracketA3 K)) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin 3 → V, B v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hB (AlternatingMap.ext h)
  set w : V := B v₀
  have hw_li : LinearIndepOn K id ({w} : Set V) :=
    (linearIndepOn_singleton_iff (R := K) (v := id) (i := w)).mpr hv₀
  let s := hw_li.extend (Set.subset_univ ({w} : Set V))
  let b_s : Module.Basis s K V := Module.Basis.extend hw_li
  have hw_mem : w ∈ s := hw_li.subset_extend _ (Set.mem_singleton w)
  have hlt : Module.rank K V < Cardinal.aleph0 := Module.rank_lt_aleph0 K V
  have hfin_s : Finite s := b_s.finite_index_of_rank_lt_aleph0 hlt
  let fint_s : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = 3 := by
    rw [← Module.finrank_eq_card_basis b_s, hdim]
  let e0 : Fin 3 ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let p0 : Fin 3 := e0.symm ⟨w, hw_mem⟩
  let e_idx : Fin 3 ≃ s := (Equiv.swap (0 : Fin 3) p0).trans e0
  let b : Module.Basis (Fin 3) K V := b_s.reindex e_idx.symm
  have hb0 : b 0 = w := by
    have h0 : e_idx 0 = ⟨w, hw_mem⟩ := by
      simp [e_idx, p0, Equiv.swap_apply_left]
    calc b 0 = b_s (e_idx 0) := by simp [b]
      _ = b_s ⟨w, hw_mem⟩ := by rw [h0]
      _ = w := Module.Basis.extend_apply_self hw_li ⟨w, hw_mem⟩
  set c₀ : K := Matrix.det (Matrix.of fun i j ↦ b.repr (v₀ i) j)
  have hw_eq : b 0 = c₀ • B ![b 0, b 1, b 2] := by
    simpa [hb0] using alternating_fin3_eq_det_smul b B v₀
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hw_eq
    exact hv₀ (hb0.symm.trans hw_eq)
  have hB_e012 : B ![b 0, b 1, b 2] = c₀⁻¹ • b 0 := by
    calc B ![b 0, b 1, b 2] = (c₀⁻¹ * c₀) • B ![b 0, b 1, b 2] := by
          rw [inv_mul_cancel₀ hc₀_ne, one_smul]
      _ = c₀⁻¹ • (c₀ • B ![b 0, b 1, b 2]) := (smul_smul c₀⁻¹ c₀ _).symm
      _ = c₀⁻¹ • b 0 := by rw [← hw_eq]
  let diagEquiv : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    LinearEquiv.piCongrRight fun i ↦
      if i = 1 then LinearEquiv.smulOfNeZero K K c₀⁻¹ (inv_ne_zero hc₀_ne)
      else LinearEquiv.refl K K
  let eLin : V ≃ₗ[K] (Fin 3 → K) := b.equivFun.trans diagEquiv
  refine ⟨⟨eLin, fun x y z ↦ ?_⟩⟩
  change eLin (B ![x, y, z]) = modelBracketA3 K ![eLin x, eLin y, eLin z]
  rw [alternating_fin3_eq_det_smul b B ![x, y, z], hB_e012, smul_smul, map_smul]
  have he_b0 : eLin (b 0) = Pi.single (0 : Fin 3) 1 := by
    ext i
    simp only [eLin, LinearEquiv.trans_apply, Module.Basis.equivFun_self, diagEquiv,
      LinearEquiv.piCongrRight_apply]
    fin_cases i <;> simp
  rw [he_b0, modelBracketA3_apply]
  congr 1
  have hmat : Matrix.of (fun i j : Fin 3 ↦ ![eLin x, eLin y, eLin z] i j) =
      Matrix.of (fun i j : Fin 3 ↦ (if j = 1 then c₀⁻¹ else 1) * b.repr (![x, y, z] i) j) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eLin, diagEquiv, LinearEquiv.piCongrRight_apply]
  change Matrix.det (Matrix.of fun i j ↦ b.repr (![x, y, z] i) j) * c₀⁻¹ =
    Matrix.det (Matrix.of fun i j ↦ ![eLin x, eLin y, eLin z] i j)
  rw [hmat, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul]
  ring

end ModelA3

end AlternatingMap
