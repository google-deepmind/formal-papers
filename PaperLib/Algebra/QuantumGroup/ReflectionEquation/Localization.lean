/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.ReflectionEquation.Basic
public import PaperLib.RingTheory.OreLocalization.UniversalLocalization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Localized Reflection Equation Algebras

This module specializes universal noncommutative scalar localization
(`Ring.UniversalLocalization` and `PaperLib.Ring.UniversalLocalization`) to the universal
$n \times n$ Reflection Equation Algebra `ReflectionEquation.REAlgebra q n` at an arbitrary
subset $S \subseteq \mathcal{A}(R, n)$:

* `ReflectionEquation.LocalizedREAlgebra`, `ReflectionEquation.locMap`,
  `ReflectionEquation.locGen`, `ReflectionEquation.locGenMatrix`:
  the localized Reflection Equation Algebra $\mathcal{A}(R, n)\langle S^{-1}\rangle$, canonical
  localization map, localized matrix generators, and generating reflection matrix.
* `ReflectionEquation.isReflectionMatrix_locGenMatrix`,
  `ReflectionEquation.LocalizedREAlgebra.lift`,
  `ReflectionEquation.LocalizedREAlgebra.algHom_ext`,
  `ReflectionEquation.LocalizedREAlgebra.mem_center_locMap`:
  Reflection Equation satisfaction, universal mapping property, generator extensionality, and
  center preservation.
* `ReflectionEquation.isReflectionMatrix_antidiag2`,
  `ReflectionEquation.nontrivial_localizedREAlgebra_gen01`:
  the $2 \times 2$ anti-diagonal reflection matrix and nontriviality benchmark for
  $\mathcal{A}(R, 2)\langle a_{0, 1}^{-1}\rangle$.

## References

* Dmitry V. Talalaev, *RE-algebras, quasi-determinants and the full Toda system*,
  arXiv:2406.07434 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace ReflectionEquation

noncomputable section LocalizedREAlgebra

variable {R₀ : Type*} [CommRing R₀]

/-- Universal localization `𝒜(R, n)⟨S⁻¹⟩` of the `n × n` Reflection Equation Algebra
`REAlgebra q n` at an arbitrary subset `S : Set (REAlgebra q n)`. -/
@[expose]
def LocalizedREAlgebra (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) : Type _ :=
  _root_.Ring.UniversalLocalization (REAlgebra q n) S

instance instRingLocalizedREAlgebra (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    Ring (LocalizedREAlgebra q S) :=
  inferInstanceAs (Ring (_root_.Ring.UniversalLocalization (REAlgebra q n) S))

instance instAlgebraLocalizedREAlgebra (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    Algebra R₀ (LocalizedREAlgebra q S) :=
  inferInstanceAs (Algebra R₀ (_root_.Ring.UniversalLocalization (REAlgebra q n) S))

instance instInhabitedLocalizedREAlgebra (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    Inhabited (LocalizedREAlgebra q S) :=
  inferInstanceAs (Inhabited (_root_.Ring.UniversalLocalization (REAlgebra q n) S))

/-- Canonical localization homomorphism `REAlgebra q n →ₐ[R₀] LocalizedREAlgebra q S`. -/
def locMap (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    REAlgebra q n →ₐ[R₀] LocalizedREAlgebra q S :=
  PaperLib.Ring.UniversalLocalization.mkAlgHom R₀ S

/-- Definitional expansion of `ReflectionEquation.locMap`. -/
theorem locMap_def (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    locMap q S = PaperLib.Ring.UniversalLocalization.mkAlgHom R₀ S := by
  unfold locMap; rfl

/-- `(i, j)`-th matrix generator of `LocalizedREAlgebra q S`. -/
def locGen (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) (i j : Fin n) :
    LocalizedREAlgebra q S :=
  locMap q S (REAlgebra.gen q i j)

/-- Definitional expansion of `ReflectionEquation.locGen`. -/
theorem locGen_def (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) (i j : Fin n) :
    locGen q S i j = locMap q S (REAlgebra.gen q i j) := by
  unfold locGen; rfl

/-- Generating `n × n` matrix of `LocalizedREAlgebra q S`. -/
def locGenMatrix (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    Matrix (Fin n) (Fin n) (LocalizedREAlgebra q S) :=
  Matrix.of fun i j ↦ locGen q S i j

/-- Definitional expansion of `ReflectionEquation.locGenMatrix`. -/
theorem locGenMatrix_def (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    locGenMatrix q S = Matrix.of fun i j ↦ locGen q S i j := by
  unfold locGenMatrix; rfl

@[simp, grind =]
theorem locGenMatrix_apply (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) (i j : Fin n) :
    locGenMatrix q S i j = locGen q S i j := by
  unfold locGenMatrix; rfl

/-- The generating `n × n` matrix `locGenMatrix q S` of `LocalizedREAlgebra q S` satisfies the
quadratic Reflection Equation `R L₁ R L₁ = L₁ R L₁ R`. -/
theorem isReflectionMatrix_locGenMatrix (q : R₀ˣ) {n : ℕ} (S : Set (REAlgebra q n)) :
    (locGenMatrix q S).IsReflectionMatrix q := by
  have h : locGenMatrix q S =
      (locMap q S).toRingHom.mapMatrix (REAlgebra.genMatrix q n) := by
    ext i j
    simp [locGenMatrix_apply, locGen_def]
  rw [h]
  exact (REAlgebra.isReflectionMatrix_genMatrix q n).map (locMap q S)

namespace LocalizedREAlgebra

/-- Universal mapping property of `LocalizedREAlgebra q S`: any `n × n` reflection matrix `L` over
an `R₀`-algebra `B` whose associated evaluation homomorphism `REAlgebra.lift L hL` sends every
element of `S` to a unit in `B` induces a unique `R₀`-algebra homomorphism
`LocalizedREAlgebra q S →ₐ[R₀] B` sending `locGen q S i j ↦ L i j`. -/
noncomputable def lift {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    (S : Set (REAlgebra q n)) (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hS : ∀ s : S, IsUnit (REAlgebra.lift L hL s.val)) :
    LocalizedREAlgebra q S →ₐ[R₀] B :=
  PaperLib.Ring.UniversalLocalization.algLift S (REAlgebra.lift L hL) hS

/-- Definitional expansion of `ReflectionEquation.LocalizedREAlgebra.lift`. -/
theorem lift_apply {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    (S : Set (REAlgebra q n)) (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hS : ∀ s : S, IsUnit (REAlgebra.lift L hL s.val)) (x : LocalizedREAlgebra q S) :
    lift S L hL hS x =
      PaperLib.Ring.UniversalLocalization.algLift S (REAlgebra.lift L hL) hS x := by
  unfold lift; rfl

@[simp, grind =]
theorem lift_locMap {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    (S : Set (REAlgebra q n)) (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hS : ∀ s : S, IsUnit (REAlgebra.lift L hL s.val)) (a : REAlgebra q n) :
    lift S L hL hS (locMap q S a) = REAlgebra.lift L hL a :=
  PaperLib.Ring.UniversalLocalization.algLift_mkAlgHom S (REAlgebra.lift L hL) hS a

@[simp, grind =]
theorem lift_locGen {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    (S : Set (REAlgebra q n)) (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hS : ∀ s : S, IsUnit (REAlgebra.lift L hL s.val)) (i j : Fin n) :
    lift S L hL hS (locGen q S i j) = L i j := by
  rw [locGen_def, lift_locMap, REAlgebra.lift_gen]

/-- Extensionality for `R₀`-algebra homomorphisms out of `LocalizedREAlgebra q S`: two
homomorphisms agreeing on all matrix generators `locGen q S i j` are equal. -/
@[ext]
theorem algHom_ext {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    {S : Set (REAlgebra q n)} {f g : LocalizedREAlgebra q S →ₐ[R₀] B}
    (h : ∀ i j : Fin n, f (locGen q S i j) = g (locGen q S i j)) : f = g := by
  apply PaperLib.Ring.UniversalLocalization.algHom_ext
  intro a
  change (f.comp (locMap q S)) a = (g.comp (locMap q S)) a
  congr 1
  apply REAlgebra.algHom_ext
  exact h

/-- Central elements of `REAlgebra q n` remain central in `LocalizedREAlgebra q S`. -/
theorem mem_center_locMap {q : R₀ˣ} {n : ℕ} (S : Set (REAlgebra q n))
    {z : REAlgebra q n} (hz : z ∈ Subalgebra.center R₀ (REAlgebra q n)) :
    locMap q S z ∈ Subalgebra.center R₀ (LocalizedREAlgebra q S) :=
  PaperLib.Ring.UniversalLocalization.mem_center_mkAlgHom S hz

end LocalizedREAlgebra

/-- Nontriviality criterion for `LocalizedREAlgebra q S`: if a nontrivial commutative base ring
`R₀` admits an `n × n` reflection matrix `L` over `R₀` whose evaluation homomorphism sends every
element of `S` to a unit, then `LocalizedREAlgebra q S` is nontrivial. -/
private theorem nontrivial_localizedREAlgebra_of_witness [Nontrivial R₀] {q : R₀ˣ} {n : ℕ}
    {S : Set (REAlgebra q n)} (L : Matrix (Fin n) (Fin n) R₀)
    (hL : L.IsReflectionMatrix q) (hS : ∀ s : S, IsUnit (REAlgebra.lift L hL s.val)) :
    Nontrivial (LocalizedREAlgebra q S) :=
  (LocalizedREAlgebra.lift S L hL hS).domain_nontrivial

/-- The `2 × 2` anti-diagonal permutation matrix `[[0, 1], [1, 0]]` over `R₀` satisfies the
quadratic Reflection Equation for every unit `q : R₀ˣ`. -/
theorem isReflectionMatrix_antidiag2 (q : R₀ˣ) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : R₀) else 1).IsReflectionMatrix q := by
  let L : Matrix (Fin 2) (Fin 2) R₀ := Matrix.of fun i j ↦ if i = j then 0 else 1
  change L.IsReflectionMatrix q
  rw [Matrix.isReflectionMatrix_iff]
  intro i₁ i₂ j₁ j₂
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hsum : ∀ f : Fin 2 × Fin 2 → R₀,
      (∑ x, f x) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
    intro f
    rw [Fintype.sum_prod_type, huniv,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    ring
  simp only [Matrix.mul_apply, hsum, embedRMatrix_apply, Matrix.legOne_apply,
    drinfeldRMatrix_apply, L]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp <;> ring

/-- Non-vacuity benchmark: over any nontrivial commutative ring `R₀` and unit `q : R₀ˣ`, the
localized `2 × 2` Reflection Equation Algebra inverting the `(0, 1)` entry `REAlgebra.gen q 0 1`
is nontrivial. -/
theorem nontrivial_localizedREAlgebra_gen01 [Nontrivial R₀] (q : R₀ˣ) :
    Nontrivial (LocalizedREAlgebra q ({REAlgebra.gen q 0 1} : Set (REAlgebra q 2))) := by
  let L : Matrix (Fin 2) (Fin 2) R₀ := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine nontrivial_localizedREAlgebra_of_witness L (isReflectionMatrix_antidiag2 q) ?_
  rintro ⟨x, rfl⟩
  simp [L]

end LocalizedREAlgebra

end ReflectionEquation
