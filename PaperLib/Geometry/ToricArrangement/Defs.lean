module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

import TauCeti.Analysis.Calculus.ContDiffZPow

/-!
# Toric Arrangements in Complex Algebraic Tori: Characters, Subtori, and Complements

This module formalizes toric arrangements in the $n$-dimensional complex algebraic torus
$(\mathbb{C}^\ast)^n$, represented canonically as the commutative Lie group `(Fin n → ℂ)ˣ` of units
of the finite-dimensional commutative Banach algebra `Fin n → ℂ`. Through
`Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra`, `(Fin n → ℂ)ˣ` carries automatic global
Hausdorff manifold (`ChartedSpace (Fin n → ℂ) (Fin n → ℂ)ˣ`, `IsManifold 𝓘(𝕜, Fin n → ℂ) r`) and
Lie group (`LieGroup 𝓘(𝕜, Fin n → ℂ) r`) instances over every nontrivially normed field `𝕜` with
`[NormedAlgebra 𝕜 ℂ]` (covering both smooth real manifolds at `𝕜 = ℝ, r = ∞` and complex analytic
manifolds at `𝕜 = ℂ, r = ω`).

A toric arrangement `A : ToricArrangement m n` of `m` hypersurfaces in `(Fin n → ℂ)ˣ` consists of
an integer exponent matrix `A.matrix : Matrix (Fin m) (Fin n) ℤ` and a parameter family
`A.param : Fin m → ℂˣ`. Each row defines a Laurent character evaluation
`ToricArrangement.evalCharacter`, an individual closed subtorus `A.subtorus i`, the closed union
`A.subtorusUnion`, and the open complement submanifold `A.complement : Opens (Fin n → ℂ)ˣ`. We also
define complexified (`A.IsComplexified`) and centered (`A.IsCentered`, `ToricArrangement.centered`)
arrangements together with their basic algebraic and topological API.

## Main declarations

- `ToricArrangement`: structure packaging `matrix : Matrix (Fin m) (Fin n) ℤ` and
  `param : Fin m → ℂˣ`.
- `ToricArrangement.evalCharacter`, `ToricArrangement.evalCharacterMonoidHom`,
  `ToricArrangement.contMDiff_coe_evalCharacter`, `ToricArrangement.contMDiff_evalCharacter`,
  `ToricArrangement.continuous_evalCharacter`: Laurent monomial character evaluation on
  `(Fin n → ℂ)ˣ`, its multiplicative homomorphism laws in torus points and additive homomorphism
  laws in exponent rows, and `C^r` regularity over `𝕜`.
- `ToricArrangement.subtorus`, `ToricArrangement.isClosed_subtorus`,
  `ToricArrangement.subtorusUnion`, `ToricArrangement.isClosed_subtorusUnion`,
  `ToricArrangement.complement`, `ToricArrangement.complement_eq_top_of_isEmpty`,
  `ToricArrangement.isEmpty_complement_of_zero_row`: individual subtori, arrangement union, open
  complement submanifold, and empty/degenerate-row characterizations.
- `ToricArrangement.IsComplexified`, `ToricArrangement.IsCentered`,
  `ToricArrangement.IsCentered.isComplexified`, `ToricArrangement.centered`: complexified
  (unit-circle parameters) and centered (`param = 1`) toric arrangements.

## References

* Elia Saini, *Centering toric arrangements of maximal rank*, arXiv:2209.03044 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

/-- A **toric arrangement** of `m` Laurent character level sets (subtori) in the $n$-dimensional
complex algebraic torus `(Fin n → ℂ)ˣ`, specified by an $m \times n$ integer exponent matrix
`matrix` and a tuple `param` of `m` nonzero complex parameters in `ℂˣ`. -/
@[ext]
structure ToricArrangement (m n : ℕ) where
  /-- The $m \times n$ integer matrix of Laurent monomial exponents. -/
  matrix : Matrix (Fin m) (Fin n) ℤ
  /-- The vector of `m` nonzero complex right-hand-side parameters in `ℂˣ`. -/
  param : Fin m → ℂˣ

namespace ToricArrangement

/-- Default toric arrangement with zero exponent matrix `0` and unit parameter vector `1`. -/
instance instInhabited {m n : ℕ} : Inhabited (ToricArrangement m n) := ⟨⟨0, 1⟩⟩

/-! ### 1. Laurent Character Evaluation and `C^r` Regularity -/

section EvalCharacter

/-- Evaluate the algebraic Laurent character with integer exponent row `row : Fin n → ℤ` at a torus
point `z : (Fin n → ℂ)ˣ`, returning $\prod_{j=1}^n z_j^{\mathrm{row}_j} \in \mathbb{C}^\times$. -/
def evalCharacter {n : ℕ} (row : Fin n → ℤ) (z : (Fin n → ℂ)ˣ) : ℂˣ :=
  ∏ j : Fin n, MulEquiv.piUnits z j ^ row j

/-- Explicit product unfolding of `ToricArrangement.evalCharacter`. -/
theorem evalCharacter_def {n : ℕ} (row : Fin n → ℤ) (z : (Fin n → ℂ)ˣ) :
    evalCharacter row z = ∏ j : Fin n, MulEquiv.piUnits z j ^ row j := rfl

/-- Coercing `evalCharacter row z` from `ℂˣ` to `ℂ` yields the ambient Laurent monomial product
`∏ j : Fin n, (z : Fin n → ℂ) j ^ row j`. -/
@[simp, grind =]
theorem coe_evalCharacter {n : ℕ} (row : Fin n → ℤ) (z : (Fin n → ℂ)ˣ) :
    ((evalCharacter row z : ℂˣ) : ℂ) = ∏ j : Fin n, (z : Fin n → ℂ) j ^ row j := by
  simp [evalCharacter]

/-- Every character evaluation sends the identity element `1 : (Fin n → ℂ)ˣ` to `1 : ℂˣ`. -/
@[simp]
theorem evalCharacter_one {n : ℕ} (row : Fin n → ℤ) : evalCharacter row 1 = 1 := by
  simp [evalCharacter]

/-- Character evaluation is multiplicative in the torus point `z : (Fin n → ℂ)ˣ`. -/
@[simp]
theorem evalCharacter_mul {n : ℕ} (row : Fin n → ℤ) (z w : (Fin n → ℂ)ˣ) :
    evalCharacter row (z * w) = evalCharacter row z * evalCharacter row w := by
  simp only [evalCharacter, map_mul, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

/-- Bundled multiplicative group homomorphism `(Fin n → ℂ)ˣ →* ℂˣ` defined by an integer exponent
row `row : Fin n → ℤ`. -/
def evalCharacterMonoidHom {n : ℕ} (row : Fin n → ℤ) : (Fin n → ℂ)ˣ →* ℂˣ where
  toFun := evalCharacter row
  map_one' := evalCharacter_one row
  map_mul' := evalCharacter_mul row

/-- Explicit constructor unfolding of `ToricArrangement.evalCharacterMonoidHom`. -/
theorem evalCharacterMonoidHom_def {n : ℕ} (row : Fin n → ℤ) :
    evalCharacterMonoidHom row =
      { toFun := evalCharacter row
        map_one' := evalCharacter_one row
        map_mul' := evalCharacter_mul row } := rfl

@[simp, grind =]
theorem evalCharacterMonoidHom_apply {n : ℕ} (row : Fin n → ℤ) (z : (Fin n → ℂ)ˣ) :
    evalCharacterMonoidHom row z = evalCharacter row z := rfl

/-- Character evaluation commutes with inversion on `(Fin n → ℂ)ˣ`. -/
@[simp]
theorem evalCharacter_inv {n : ℕ} (row : Fin n → ℤ) (z : (Fin n → ℂ)ˣ) :
    evalCharacter row z⁻¹ = (evalCharacter row z)⁻¹ :=
  (evalCharacterMonoidHom row).map_inv z

/-- Character evaluation commutes with integer powers `z ^ k` on `(Fin n → ℂ)ˣ`. -/
theorem evalCharacter_zpow {n : ℕ} (row : Fin n → ℤ) (z : (Fin n → ℂ)ˣ) (k : ℤ) :
    evalCharacter row (z ^ k) = evalCharacter row z ^ k :=
  (evalCharacterMonoidHom row).map_zpow z k

/-- The zero exponent row `0 : Fin n → ℤ` evaluates identically to `1 : ℂˣ`. -/
@[simp]
theorem evalCharacter_zero {n : ℕ} (z : (Fin n → ℂ)ˣ) : evalCharacter 0 z = 1 := by
  simp [evalCharacter]

/-- Character evaluation converts row addition `row₁ + row₂` into multiplication in `ℂˣ`. -/
theorem evalCharacter_add {n : ℕ} (row₁ row₂ : Fin n → ℤ) (z : (Fin n → ℂ)ˣ) :
    evalCharacter (row₁ + row₂) z = evalCharacter row₁ z * evalCharacter row₂ z := by
  simp only [evalCharacter, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- Character evaluation converts row negation `-row` into inversion in `ℂˣ`. -/
theorem evalCharacter_neg {n : ℕ} (row : Fin n → ℤ) (z : (Fin n → ℂ)ˣ) :
    evalCharacter (-row) z = (evalCharacter row z)⁻¹ := by
  simp only [evalCharacter, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

private theorem contDiffAt_prod_zpow {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {r : WithTop ℕ∞} {n : ℕ} (row : Fin n → ℤ) {w : Fin n → ℂ} (hw : ∀ j : Fin n, w j ≠ 0) :
    ContDiffAt 𝕜 r (fun v : Fin n → ℂ ↦ ∏ j : Fin n, v j ^ row j) w := by
  have haux : ∀ s : Finset (Fin n),
      ContDiffAt 𝕜 r (fun v : Fin n → ℂ ↦ ∏ j ∈ s, v j ^ row j) w := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using contDiffAt_const (c := (1 : ℂ))
    | cons a s ha ih =>
      have hfac : ContDiffAt 𝕜 r (fun v : Fin n → ℂ ↦ v a ^ row a) w :=
        ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n ↦ ℂ) a).contDiff.contDiffAt).zpow
          (Or.inl (hw a))
      simpa only [Finset.prod_cons] using hfac.mul ih
  exact haux Finset.univ

/-- Over any nontrivially normed field `𝕜` with `[NormedAlgebra 𝕜 ℂ]` and any regularity `r : ℕ∞ω`,
the ambient complex-valued character evaluation `z ↦ (evalCharacter row z : ℂ)` is `C^r`. -/
theorem contMDiff_coe_evalCharacter {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {r : ℕ∞ω} {n : ℕ} (row : Fin n → ℤ) :
    ContMDiff 𝓘(𝕜, Fin n → ℂ) 𝓘(𝕜, ℂ) r
      (fun z : (Fin n → ℂ)ˣ ↦ ((evalCharacter row z : ℂˣ) : ℂ)) := by
  intro z
  have hval : ∀ j : Fin n, (z : Fin n → ℂ) j ≠ 0 := fun j ↦ by
    simpa using (MulEquiv.piUnits z j).ne_zero
  have hcd : ContMDiffAt 𝓘(𝕜, Fin n → ℂ) 𝓘(𝕜, ℂ) r
      (fun v : Fin n → ℂ ↦ ∏ j : Fin n, v j ^ row j) (z : Fin n → ℂ) :=
    (contDiffAt_prod_zpow (r := r) row hval).contMDiffAt
  have hcomp := hcd.comp z (Units.contMDiff_val (𝕜 := 𝕜) (n := r) z)
  simpa only [Function.comp_def, coe_evalCharacter] using hcomp

/-- Over any nontrivially normed field `𝕜` with `[NormedAlgebra 𝕜 ℂ]` and any regularity `r : ℕ∞ω`,
`evalCharacter row : (Fin n → ℂ)ˣ → ℂˣ` is a `C^r` map of manifolds. -/
theorem contMDiff_evalCharacter {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {r : ℕ∞ω} {n : ℕ} (row : Fin n → ℤ) :
    ContMDiff 𝓘(𝕜, Fin n → ℂ) 𝓘(𝕜, ℂ) r (evalCharacter row) :=
  ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val (contMDiff_coe_evalCharacter row)

/-- Character evaluation `evalCharacter row : (Fin n → ℂ)ˣ → ℂˣ` is continuous. -/
theorem continuous_evalCharacter {n : ℕ} (row : Fin n → ℤ) : Continuous (evalCharacter row) :=
  (contMDiff_evalCharacter (𝕜 := ℝ) (r := ∞) row).continuous

end EvalCharacter

/-! ### 2. Subtori, Arrangement Union, and Open Complement Submanifold -/

section SubtorusAndComplement

variable {m n : ℕ}

/-- The `i`-th **subtorus** (Laurent character level set) of a toric arrangement `A`, consisting of
all `z : (Fin n → ℂ)ˣ` satisfying `evalCharacter (A.matrix i) z = A.param i`. -/
def subtorus (A : ToricArrangement m n) (i : Fin m) : Set (Fin n → ℂ)ˣ :=
  {z : (Fin n → ℂ)ˣ | evalCharacter (A.matrix i) z = A.param i}

/-- Explicit set-builder unfolding of `ToricArrangement.subtorus`. -/
theorem subtorus_def (A : ToricArrangement m n) (i : Fin m) :
    A.subtorus i = {z : (Fin n → ℂ)ˣ | evalCharacter (A.matrix i) z = A.param i} := rfl

@[simp, grind =]
theorem mem_subtorus_iff {A : ToricArrangement m n} {i : Fin m} {z : (Fin n → ℂ)ˣ} :
    z ∈ A.subtorus i ↔ evalCharacter (A.matrix i) z = A.param i := Iff.rfl

/-- Characterization of membership in `A.subtorus i` by equality of ambient complex values in
`ℂ`. -/
theorem mem_subtorus_iff_val {A : ToricArrangement m n} {i : Fin m} {z : (Fin n → ℂ)ˣ} :
    z ∈ A.subtorus i ↔ (∏ j : Fin n, (z : Fin n → ℂ) j ^ A.matrix i j) = (A.param i : ℂ) := by
  rw [mem_subtorus_iff, ← Units.val_inj, coe_evalCharacter]

/-- Every subtorus `A.subtorus i` is a closed subset of `(Fin n → ℂ)ˣ`. -/
theorem isClosed_subtorus (A : ToricArrangement m n) (i : Fin m) : IsClosed (A.subtorus i) :=
  isClosed_eq (continuous_evalCharacter (A.matrix i)) continuous_const

/-- The **arrangement union** `⋃ i : Fin m, A.subtorus i` of all subtori in `A`. -/
def subtorusUnion (A : ToricArrangement m n) : Set (Fin n → ℂ)ˣ :=
  ⋃ i : Fin m, A.subtorus i

/-- Explicit indexed-union unfolding of `ToricArrangement.subtorusUnion`. -/
theorem subtorusUnion_def (A : ToricArrangement m n) :
    A.subtorusUnion = ⋃ i : Fin m, A.subtorus i := rfl

@[simp, grind =]
theorem mem_subtorusUnion_iff {A : ToricArrangement m n} {z : (Fin n → ℂ)ˣ} :
    z ∈ A.subtorusUnion ↔ ∃ i : Fin m, evalCharacter (A.matrix i) z = A.param i := by
  simp [subtorusUnion]

/-- Membership in `A.subtorusUnion` in terms of `A.subtorus i`. -/
theorem mem_subtorusUnion_iff_mem_subtorus {A : ToricArrangement m n} {z : (Fin n → ℂ)ˣ} :
    z ∈ A.subtorusUnion ↔ ∃ i : Fin m, z ∈ A.subtorus i := mem_iUnion

/-- The arrangement union `A.subtorusUnion` is closed in `(Fin n → ℂ)ˣ`. -/
theorem isClosed_subtorusUnion (A : ToricArrangement m n) : IsClosed A.subtorusUnion :=
  isClosed_iUnion_of_finite A.isClosed_subtorus

/-- The **complement manifold** $M(\mathcal{A}) = (\mathbb{C}^\ast)^n \setminus \bigcup_i H_i$ of a
toric arrangement `A`, bundled as an open subset `Opens (Fin n → ℂ)ˣ` (hence carrying automatic open
submanifold `ChartedSpace` and `IsManifold` instances over both `ℝ` and `ℂ`). -/
def complement (A : ToricArrangement m n) : Opens (Fin n → ℂ)ˣ :=
  ⟨A.subtorusUnionᶜ, A.isClosed_subtorusUnion.isOpen_compl⟩

/-- Explicit constructor unfolding of `ToricArrangement.complement`. -/
theorem complement_def (A : ToricArrangement m n) :
    A.complement = ⟨A.subtorusUnionᶜ, A.isClosed_subtorusUnion.isOpen_compl⟩ := rfl

@[simp]
theorem coe_complement (A : ToricArrangement m n) :
    (A.complement : Set (Fin n → ℂ)ˣ) = A.subtorusUnionᶜ := rfl

/-- Set-difference presentation `(A.complement : Set (Fin n → ℂ)ˣ) = Set.univ \ ⋃ i, A.subtorus i`
matching $M(\mathcal{A}) = (\mathbb{C}^\ast)^n \setminus \bigcup_{i=1}^m H_i$. -/
theorem coe_complement_eq_diff (A : ToricArrangement m n) :
    (A.complement : Set (Fin n → ℂ)ˣ) = Set.univ \ ⋃ i : Fin m, A.subtorus i := by
  rw [coe_complement, subtorusUnion_def, compl_eq_univ_sdiff]

@[simp, grind =]
theorem mem_complement_iff {A : ToricArrangement m n} {z : (Fin n → ℂ)ˣ} :
    z ∈ A.complement ↔ ∀ i : Fin m, evalCharacter (A.matrix i) z ≠ A.param i := by
  change z ∈ A.subtorusUnionᶜ ↔ _
  simp

/-- Membership in `A.complement` as avoidance of every subtorus `A.subtorus i`. -/
theorem mem_complement_iff_notMem_subtorus {A : ToricArrangement m n} {z : (Fin n → ℂ)ˣ} :
    z ∈ A.complement ↔ ∀ i : Fin m, z ∉ A.subtorus i := by
  simp

/-- When the index type `Fin m` is empty (`m = 0`), `A.complement` is the entire ambient torus
`⊤ : Opens (Fin n → ℂ)ˣ`. -/
theorem complement_eq_top_of_isEmpty [IsEmpty (Fin m)] (A : ToricArrangement m n) :
    A.complement = ⊤ := by
  ext z
  simp

/-- If `A` contains a zero exponent row `A.matrix i = 0` with unit parameter `A.param i = 1`, then
the `i`-th subtorus is the entire torus and `A.complement` is empty. -/
theorem isEmpty_complement_of_zero_row {A : ToricArrangement m n} (i : Fin m)
    (hrow : A.matrix i = 0) (hparam : A.param i = 1) : IsEmpty A.complement :=
  ⟨fun z ↦ by
    have hz := (mem_complement_iff.mp z.property) i
    rw [hrow, evalCharacter_zero, hparam] at hz
    exact hz rfl⟩

/-- Under a zero row `A.matrix i = 0` with parameter `A.param i = 1`, `A.complement = ⊥`. -/
theorem complement_eq_bot_of_zero_row {A : ToricArrangement m n} (i : Fin m)
    (hrow : A.matrix i = 0) (hparam : A.param i = 1) : A.complement = ⊥ := by
  have hempty := isEmpty_complement_of_zero_row i hrow hparam
  ext z
  exact ⟨fun hz ↦ hempty.false ⟨z, hz⟩, False.elim⟩

end SubtorusAndComplement

/-! ### 3. Complexified and Centered Toric Arrangements -/

section ComplexifiedAndCentered

variable {m n : ℕ}

/-- A toric arrangement `A` is **complexified** if every parameter `A.param i` lies on the complex
unit circle `Submonoid.unitSphere ℂ` (the underlying submonoid of `Circle`), i.e. has complex norm
`1`. -/
def IsComplexified (A : ToricArrangement m n) : Prop :=
  ∀ i : Fin m, (A.param i : ℂ) ∈ Submonoid.unitSphere ℂ

/-- Explicit unfolding of `ToricArrangement.IsComplexified`. -/
theorem isComplexified_def (A : ToricArrangement m n) :
    A.IsComplexified = (∀ i : Fin m, (A.param i : ℂ) ∈ Submonoid.unitSphere ℂ) := rfl

@[simp, grind =]
theorem isComplexified_iff {A : ToricArrangement m n} :
    A.IsComplexified ↔ ∀ i : Fin m, ‖(A.param i : ℂ)‖ = 1 := by
  simp [IsComplexified, Submonoid.unitSphere]

/-- Equivalence between `A.IsComplexified` and every `A.param i` lying in the range of
`Circle.toUnits : Circle →* ℂˣ`. -/
theorem isComplexified_iff_mem_range_toUnits {A : ToricArrangement m n} :
    A.IsComplexified ↔ ∀ i : Fin m, A.param i ∈ Set.range Circle.toUnits := by
  rw [isComplexified_iff]
  refine forall_congr' fun i ↦ ⟨fun hi ↦ ?_, ?_⟩
  · refine ⟨⟨(A.param i : ℂ), mem_sphere_zero_iff_norm.mpr hi⟩, ?_⟩
    ext
    rfl
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact Circle.norm_coe u

/-- A toric arrangement `A` is **centered** if `A.param i = 1` for every `i : Fin m`. -/
def IsCentered (A : ToricArrangement m n) : Prop :=
  ∀ i : Fin m, A.param i = 1

/-- Explicit unfolding of `ToricArrangement.IsCentered`. -/
theorem isCentered_def (A : ToricArrangement m n) :
    A.IsCentered = (∀ i : Fin m, A.param i = 1) := rfl

@[simp, grind =]
theorem isCentered_iff {A : ToricArrangement m n} :
    A.IsCentered ↔ ∀ i : Fin m, A.param i = 1 := Iff.rfl

/-- Every centered toric arrangement is complexified (`‖(1 : ℂ)‖ = 1`). -/
theorem IsCentered.isComplexified {A : ToricArrangement m n} (hA : A.IsCentered) :
    A.IsComplexified := by
  rw [isComplexified_iff]
  intro i
  rw [hA i, Units.val_one, norm_one]

/-- In a centered toric arrangement `A`, the identity element `1 : (Fin n → ℂ)ˣ` belongs to every
subtorus `A.subtorus i`. -/
theorem one_mem_subtorus_of_isCentered {A : ToricArrangement m n} (hA : A.IsCentered) (i : Fin m) :
    (1 : (Fin n → ℂ)ˣ) ∈ A.subtorus i := by
  rw [mem_subtorus_iff, evalCharacter_one, hA i]

/-- The canonical **centered toric arrangement** `⟨M, 1⟩` associated to an integer exponent matrix
`M : Matrix (Fin m) (Fin n) ℤ`. -/
def centered (M : Matrix (Fin m) (Fin n) ℤ) : ToricArrangement m n := ⟨M, 1⟩

/-- Explicit constructor unfolding of `ToricArrangement.centered`. -/
theorem centered_def (M : Matrix (Fin m) (Fin n) ℤ) : centered M = ⟨M, 1⟩ := rfl

@[simp]
theorem centered_matrix (M : Matrix (Fin m) (Fin n) ℤ) : (centered M).matrix = M := rfl

@[simp]
theorem centered_param (M : Matrix (Fin m) (Fin n) ℤ) : (centered M).param = 1 := rfl

/-- The canonical centered arrangement `centered M` is centered. -/
theorem isCentered_centered (M : Matrix (Fin m) (Fin n) ℤ) : (centered M).IsCentered :=
  fun _ ↦ rfl

/-- The canonical centered arrangement `centered M` is complexified. -/
theorem isComplexified_centered (M : Matrix (Fin m) (Fin n) ℤ) : (centered M).IsComplexified :=
  (isCentered_centered M).isComplexified

/-- Any centered toric arrangement `A` equals `centered A.matrix`. -/
theorem eq_centered_of_isCentered {A : ToricArrangement m n} (hA : A.IsCentered) :
    A = centered A.matrix :=
  ToricArrangement.ext rfl (funext hA)

end ComplexifiedAndCentered

end ToricArrangement

end
