module

public import PaperLib.Algebra.NonAssoc.Admissible.Akivis
public import PaperLib.Algebra.Superalgebra.SemiAlternative.Basic
public import TauCeti.LinearAlgebra.Graded.Multilinear

/-!
# Multiplicative Hom-Superalgebras, Hom-Lie Superalgebras, and Hom-Akivis Superalgebras

Foundational theory of multiplicative Hom-superalgebras, Hom-associative superalgebras, Hom-Lie
superalgebras, Hom-Lie-admissible superalgebras, and Hom-Akivis superalgebras over a commutative
ring `R`, including homogeneous trilinear maps, multilinear homogeneity bridges, and the graded
commutator–Hom-associator theorem. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Superalgebra.IsHomogeneousTrilinearMap`, `PaperLib.Superalgebra.bilinToMultilinear`,
  `PaperLib.Superalgebra.trilinToMultilinear`: parity-`γ` homogeneous trilinear maps and bridges to
  `MultilinearMap`.
- `PaperLib.HomSuperalgebra.IsNaryHomSuperalgebra`, `PaperLib.HomSuperalgebra.IsHomSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsTernaryHomSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsBinaryTernaryHomSuperalgebra`: multiplicative `n`-ary, binary,
  ternary, and binary-ternary Hom-superalgebras.
- `PaperLib.HomSuperalgebra.homAssociator`, `PaperLib.HomSuperalgebra.IsHomAssociativeSuper`:
  Hom-associator and Hom-associative superalgebras.
- `PaperLib.HomSuperalgebra.homSuperJacobianHom`, `PaperLib.HomSuperalgebra.homSuperJacobian`,
  `PaperLib.HomSuperalgebra.IsHomLieSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsHomLieSuperalgebra.toLieSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsHomLieAdmissibleSuper`: Hom-super-Jacobian, Hom-Lie superalgebras,
  and Hom-super Lie admissibility.
- `PaperLib.HomSuperalgebra.homAkivisAssocCyclic`,
  `PaperLib.HomSuperalgebra.IsHomAkivisSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsHomAkivisSuperalgebra.toAkivisRing`,
  `PaperLib.HomSuperalgebra.IsHomAkivisSuperalgebra.toAkivisAlgebra`,
  `PaperLib.HomSuperalgebra.akivisBracketMap`, `PaperLib.HomSuperalgebra.akivisAssocMap`:
  Hom-Akivis superalgebras and `AkivisAlgebra` bridges.

## Main results

- `PaperLib.Superalgebra.trilinearMap_ext_of_mem`,
  `PaperLib.Superalgebra.isHomogeneousTrilinearMap_zero_purelyEvenGrading`,
  `PaperLib.Superalgebra.isHomogeneousBilinearMap_iff_multilinear`,
  `PaperLib.Superalgebra.isHomogeneousTrilinearMap_iff_multilinear`: trilinear extensionality and
  homogeneity bridges with `MultilinearMap.IsHomogeneous`.
- `PaperLib.HomSuperalgebra.isHomSuperalgebra_iff_isNaryHomSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsHomSuperalgebra.isHomSuperalgebra_unnormSuperComm`,
  `PaperLib.HomSuperalgebra.isTernaryHomSuperalgebra_iff_isNaryHomSuperalgebra`,
  `PaperLib.HomSuperalgebra.IsHomSuperalgebra.isTernaryHomSuperalgebra_homAssociator`,
  `PaperLib.HomSuperalgebra.isHomAssociativeSuper_iff_homAssociator_eq_zero`,
  `PaperLib.HomSuperalgebra.isHomAssociativeSuper_id_iff`: arity bridges, supercommutator and
  Hom-associator closure, and untwisted associativity reduction.
- `PaperLib.HomSuperalgebra.koszulSign_smul_homSuperJacobianHom_eq`,
  `PaperLib.HomSuperalgebra.homSuperJacobian_eq_zero_iff`,
  `PaperLib.HomSuperalgebra.isHomLieSuperalgebra_of_lieSuperalgebra`,
  `PaperLib.HomSuperalgebra.isHomLieSuperalgebra_id_iff`,
  `PaperLib.HomSuperalgebra.isHomLieSuperalgebra_purelyEvenGrading_iff`,
  `PaperLib.HomSuperalgebra.isHomLieAdmissibleSuper_iff_homSuperJacobianHom`,
  `PaperLib.HomSuperalgebra.isHomLieAdmissibleSuper_id_iff_isLieAdmissibleSuper`: Hom-Lie
  superalgebra specializations and Hom-Lie-admissibility criteria.
- `PaperLib.HomSuperalgebra.homSuperJacobianHom_unnormSuperComm_eq_homAssociator`,
  `PaperLib.HomSuperalgebra.isHomAkivisSuperalgebra_purelyEvenGrading_id_iff`,
  `PaperLib.HomSuperalgebra.isHomAkivisSuperalgebra_of_akivisAlgebra` (and
  `IsHomSuperalgebra.isHomAkivisSuperalgebra_unnormSuperComm_homAssociator`): graded
  commutator–Hom-associator theorem and classical Akivis bridges.

## References

- V. G. Kac, *Lie superalgebras*, Adv. Math. **26** (1977), 8–96,
  doi:10.1016/0001-8708(77)90017-2.
- M. Scheunert, *The Theory of Lie Superalgebras*, Lecture Notes in Mathematics **716**,
  Springer-Verlag, Berlin, 1979, doi:10.1007/bfb0070929.
- H. C. Myung, *Malcev-Admissible Algebras*, Progress in Mathematics **64**, Birkhäuser Boston,
  1986, doi:10.1007/978-1-4899-6661-2.
- A. Makhlouf and S. D. Silvestrov, *Hom-algebra structures*, J. Gen. Lie Theory Appl. **2**
  (2008), no. 2, 51–64, doi:10.4303/jglta/s070206.
- F. Ammar, A. Makhlouf, and N. Saadaoui, *Cohomology of Hom-Lie superalgebras and q-deformed
  Witt superalgebra*, Czechoslovak Math. J. **63** (2013), 721–761,
  doi:10.1007/s10587-013-0049-6.
* Donatien Gaparayi, Sylvain Attan, A. Nourou Issa, *On Hom-Leibniz and Hom-Lie-Yamaguti
  Superalgebras*, arXiv:1805.04998 (2018) (source licensed under CC BY 4.0).

## Tags

Hom-superalgebra, Hom-Lie superalgebra, Hom-Akivis superalgebra, Hom-associative superalgebra
-/

public section

namespace PaperLib.Superalgebra

open _root_.Superalgebra

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_comm {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (u : ℤˣ) (r : R) (x : M) : u • (r • x) = r • (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### 1. Homogeneous trilinear maps and multilinear homogeneity bridges -/

section HomogeneousTrilinearMap
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- An `R`-trilinear map `τ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A` has parity `γ : ZMod 2` with respect
to `𝒜` if `τ (𝒜 i) (𝒜 j) (𝒜 k) ⊆ 𝒜 (i + j + k + γ)` for all `i, j, k : ZMod 2`. -/
@[expose] def IsHomogeneousTrilinearMap (𝒜 : ZMod 2 → Submodule R A) (γ : ZMod 2)
    (τ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄,
    x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k → τ x y z ∈ 𝒜 (i + j + k + γ)

/-- Explicit-binder characterization of `IsHomogeneousTrilinearMap`. -/
theorem isHomogeneousTrilinearMap_iff {𝒜 : ZMod 2 → Submodule R A} {γ : ZMod 2}
    {τ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} :
    IsHomogeneousTrilinearMap 𝒜 γ τ ↔
      ∀ (i j k : ZMod 2) (x y z : A),
        x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k → τ x y z ∈ 𝒜 (i + j + k + γ) :=
  ⟨fun h _ _ _ _ _ _ hx hy hz ↦ h hx hy hz, fun h _ _ _ _ _ _ hx hy hz ↦ h _ _ _ _ _ _ hx hy hz⟩

/-- The zero trilinear map is homogeneous of every parity `γ : ZMod 2`. -/
theorem IsHomogeneousTrilinearMap.zero (𝒜 : ZMod 2 → Submodule R A) (γ : ZMod 2) :
    IsHomogeneousTrilinearMap 𝒜 γ (0 : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :=
  fun _ _ _ _ _ _ _ _ _ ↦ by simp

/-- Every `R`-trilinear map on `purelyEvenGrading R A` is homogeneous of degree `0`. -/
theorem isHomogeneousTrilinearMap_zero_purelyEvenGrading (τ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    IsHomogeneousTrilinearMap (purelyEvenGrading R A) 0 τ := by
  intro i j k x y z hx hy hz
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl
  · exact mem_purelyEvenGrading_zero R A _
  all_goals
    try rw [(mem_purelyEvenGrading_one_iff R A).mp hx]
    try rw [(mem_purelyEvenGrading_one_iff R A).mp hy]
    try rw [(mem_purelyEvenGrading_one_iff R A).mp hz]
    simp

/-- Two `R`-trilinear maps on an `R`-superspace coincide if they agree on homogeneous triples. -/
theorem trilinearMap_ext_of_mem (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    {τ₁ τ₂ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}
    (h : ∀ (i j k : ZMod 2), ∀ x ∈ 𝒜 i, ∀ y ∈ 𝒜 j, ∀ z ∈ 𝒜 k, τ₁ x y z = τ₂ x y z) :
    τ₁ = τ₂ :=
  linearMap_ext_of_mem 𝒜 fun i x hx ↦
    bilinearMap_ext_of_mem 𝒜 fun j k y hy z hz ↦ h i j k x hx y hy z hz

section Dot
variable {𝒜 : ZMod 2 → Submodule R A} {γ : ZMod 2} {τ₁ τ₂ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}
theorem IsHomogeneousTrilinearMap.apply_mem (hτ : IsHomogeneousTrilinearMap 𝒜 γ τ₁)
    {i j k : ZMod 2} {x y z : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    τ₁ x y z ∈ 𝒜 (i + j + k + γ) := hτ hx hy hz

theorem IsHomogeneousTrilinearMap.add (h₁ : IsHomogeneousTrilinearMap 𝒜 γ τ₁)
    (h₂ : IsHomogeneousTrilinearMap 𝒜 γ τ₂) : IsHomogeneousTrilinearMap 𝒜 γ (τ₁ + τ₂) :=
  fun _ _ _ _ _ _ hx hy hz ↦ by
    simpa only [LinearMap.add_apply] using add_mem (h₁ hx hy hz) (h₂ hx hy hz)

theorem IsHomogeneousTrilinearMap.smul (hτ : IsHomogeneousTrilinearMap 𝒜 γ τ₁) (r : R) :
    IsHomogeneousTrilinearMap 𝒜 γ (r • τ₁) := fun _ _ _ _ _ _ hx hy hz ↦ by
  simpa only [LinearMap.smul_apply] using Submodule.smul_mem _ r (hτ hx hy hz)
end Dot
end HomogeneousTrilinearMap
section HomogeneousTrilinearMapNeg
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
variable {𝒜 : ZMod 2 → Submodule R A} {γ : ZMod 2} {τ₁ τ₂ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}
theorem IsHomogeneousTrilinearMap.neg (hτ : IsHomogeneousTrilinearMap 𝒜 γ τ₁) :
    IsHomogeneousTrilinearMap 𝒜 γ (-τ₁) :=
  fun _ _ _ _ _ _ hx hy hz ↦ by simpa only [LinearMap.neg_apply] using neg_mem (hτ hx hy hz)

theorem IsHomogeneousTrilinearMap.sub (h₁ : IsHomogeneousTrilinearMap 𝒜 γ τ₁)
    (h₂ : IsHomogeneousTrilinearMap 𝒜 γ τ₂) : IsHomogeneousTrilinearMap 𝒜 γ (τ₁ - τ₂) :=
  fun _ _ _ _ _ _ hx hy hz ↦ by
    simpa only [LinearMap.sub_apply] using sub_mem (h₁ hx hy hz) (h₂ hx hy hz)
end HomogeneousTrilinearMapNeg
section MultilinearBridges
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- View a curried `R`-bilinear map `φ : A →ₗ[R] A →ₗ[R] A` as a `2`-ary `MultilinearMap`. -/
@[expose] def bilinToMultilinear (φ : A →ₗ[R] A →ₗ[R] A) :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) A :=
  MultilinearMap.mk' (fun x ↦ φ (x 0) (x 1))
    (fun _ i _ _ ↦ by fin_cases i <;> simp) (fun _ i _ _ ↦ by fin_cases i <;> simp)

@[simp, grind =] theorem bilinToMultilinear_apply (φ : A →ₗ[R] A →ₗ[R] A) (x : Fin 2 → A) :
    bilinToMultilinear φ x = φ (x 0) (x 1) := rfl

/-- View a curried `R`-trilinear map `τ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A` as a `3`-ary
`MultilinearMap`. -/
@[expose] def trilinToMultilinear (τ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A :=
  MultilinearMap.mk' (fun x ↦ τ (x 0) (x 1) (x 2))
    (fun _ i _ _ ↦ by fin_cases i <;> simp) (fun _ i _ _ ↦ by fin_cases i <;> simp)

@[simp, grind =] theorem trilinToMultilinear_apply (τ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (x : Fin 3 → A) : trilinToMultilinear τ x = τ (x 0) (x 1) (x 2) := rfl

/-- Curried bilinear homogeneity coincides with `MultilinearMap.IsHomogeneous` via
`bilinToMultilinear`. -/
theorem isHomogeneousBilinearMap_iff_multilinear (𝒜 : ZMod 2 → Submodule R A) (γ : ZMod 2)
    (φ : A →ₗ[R] A →ₗ[R] A) :
    IsHomogeneousBilinearMap 𝒜 γ φ ↔
      MultilinearMap.IsHomogeneous (bilinToMultilinear φ) (fun _ ↦ 𝒜) 𝒜 γ := by
  rw [isHomogeneousBilinearMap_iff, MultilinearMap.isHomogeneous_def]
  refine ⟨fun h d x hx ↦ ?_, fun h i j x y hx hy ↦ ?_⟩
  · rw [Fin.sum_univ_two, bilinToMultilinear_apply]
    exact h (d 0) (d 1) (x 0) (x 1) (hx 0) (hx 1)
  · simpa [Fin.sum_univ_two] using h ![i, j] ![x, y] fun t ↦ by fin_cases t <;> assumption

/-- Curried trilinear homogeneity coincides with `MultilinearMap.IsHomogeneous` via
`trilinToMultilinear`. -/
theorem isHomogeneousTrilinearMap_iff_multilinear (𝒜 : ZMod 2 → Submodule R A) (γ : ZMod 2)
    (τ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    IsHomogeneousTrilinearMap 𝒜 γ τ ↔
      MultilinearMap.IsHomogeneous (trilinToMultilinear τ) (fun _ ↦ 𝒜) 𝒜 γ := by
  rw [isHomogeneousTrilinearMap_iff, MultilinearMap.isHomogeneous_def]
  refine ⟨fun h d x hx ↦ ?_, fun h i j k x y z hx hy hz ↦ ?_⟩
  · rw [Fin.sum_univ_three, trilinToMultilinear_apply]
    exact h (d 0) (d 1) (d 2) (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2)
  · simpa [Fin.sum_univ_three] using h ![i, j, k] ![x, y, z] fun t ↦ by fin_cases t <;> assumption

end MultilinearBridges
end PaperLib.Superalgebra

namespace PaperLib.HomSuperalgebra

open _root_.Superalgebra PaperLib.Superalgebra

/-! ### 2. Multiplicative n-ary, binary, ternary, and binary-ternary Hom-superalgebras -/

section HomSuperalgebraDefs
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A multiplicative `n`-ary Hom-superalgebra `(A, 𝒜, μ, α)` over `R`: `μ` is an even `n`-ary
multilinear map, `α` is an even linear map, and `α (μ x) = μ (α ∘ x)` for all `x`. -/
@[expose] def IsNaryHomSuperalgebra (𝒜 : ZMod 2 → Submodule R A) {n : ℕ}
    (μ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) (α : A →ₗ[R] A) : Prop :=
  MultilinearMap.IsHomogeneous μ (fun _ ↦ 𝒜) 𝒜 0 ∧
    LinearMap.IsHomogeneous α 𝒜 𝒜 0 ∧ ∀ x : Fin n → A, α (μ x) = μ (α ∘ x)

/-- Characterization of `IsNaryHomSuperalgebra` by its defining conjuncts. -/
theorem isNaryHomSuperalgebra_iff {𝒜 : ZMod 2 → Submodule R A} {n : ℕ}
    {μ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A} {α : A →ₗ[R] A} :
    IsNaryHomSuperalgebra 𝒜 μ α ↔
      MultilinearMap.IsHomogeneous μ (fun _ ↦ 𝒜) 𝒜 0 ∧
        LinearMap.IsHomogeneous α 𝒜 𝒜 0 ∧ ∀ x : Fin n → A, α (μ x) = μ (α ∘ x) := Iff.rfl

section NaryDot
variable {𝒜 : ZMod 2 → Submodule R A} {n : ℕ}
variable {μ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A} {α : A →ₗ[R] A}
theorem IsNaryHomSuperalgebra.isHomogeneous_mu (h : IsNaryHomSuperalgebra 𝒜 μ α) :
    MultilinearMap.IsHomogeneous μ (fun _ ↦ 𝒜) 𝒜 0 := h.1

theorem IsNaryHomSuperalgebra.isHomogeneous_alpha (h : IsNaryHomSuperalgebra 𝒜 μ α) :
    LinearMap.IsHomogeneous α 𝒜 𝒜 0 := h.2.1

theorem IsNaryHomSuperalgebra.map_mu (h : IsNaryHomSuperalgebra 𝒜 μ α) (x : Fin n → A) :
    α (μ x) = μ (α ∘ x) := h.2.2 x

theorem IsNaryHomSuperalgebra.mu_mem (h : IsNaryHomSuperalgebra 𝒜 μ α) {d : Fin n → ZMod 2}
    {x : Fin n → A} (hx : ∀ i, x i ∈ 𝒜 (d i)) : μ x ∈ 𝒜 (∑ i, d i) := by
  simpa only [add_zero] using h.1.map_mem d x hx

theorem IsNaryHomSuperalgebra.alpha_mem (h : IsNaryHomSuperalgebra 𝒜 μ α) {i : ZMod 2} {x : A}
    (hx : x ∈ 𝒜 i) : α x ∈ 𝒜 i := by simpa only [add_zero] using h.2.1.map_mem hx
end NaryDot

/-- A multiplicative binary Hom-superalgebra `(A, 𝒜, mul, α)` over `R`: `mul` is an even
bilinear multiplication, `α` is an even linear map, and `α (mul x y) = mul (α x) (α y)`. -/
@[expose] def IsHomSuperalgebra (𝒜 : ZMod 2 → Submodule R A) (mul : A →ₗ[R] A →ₗ[R] A)
    (α : A →ₗ[R] A) : Prop :=
  IsHomogeneousBilinearMap 𝒜 0 mul ∧ LinearMap.IsHomogeneous α 𝒜 𝒜 0 ∧
    ∀ x y : A, α (mul x y) = mul (α x) (α y)

/-- Characterization of `IsHomSuperalgebra` by its defining conjuncts. -/
theorem isHomSuperalgebra_iff {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsHomSuperalgebra 𝒜 mul α ↔ IsHomogeneousBilinearMap 𝒜 0 mul ∧
      LinearMap.IsHomogeneous α 𝒜 𝒜 0 ∧ ∀ x y : A, α (mul x y) = mul (α x) (α y) :=
  Iff.rfl

section BinaryDot
variable {𝒜 : ZMod 2 → Submodule R A} {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
theorem IsHomSuperalgebra.isHomogeneous_mul (h : IsHomSuperalgebra 𝒜 mul α) :
    IsHomogeneousBilinearMap 𝒜 0 mul := h.1

theorem IsHomSuperalgebra.isHomogeneous_alpha (h : IsHomSuperalgebra 𝒜 mul α) :
    LinearMap.IsHomogeneous α 𝒜 𝒜 0 := h.2.1

theorem IsHomSuperalgebra.map_mul (h : IsHomSuperalgebra 𝒜 mul α) (x y : A) :
    α (mul x y) = mul (α x) (α y) := h.2.2 x y

theorem IsHomSuperalgebra.mul_mem (h : IsHomSuperalgebra 𝒜 mul α) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : mul x y ∈ 𝒜 (i + j) := by
  simpa only [add_zero] using h.1 hx hy

theorem IsHomSuperalgebra.alpha_mem (h : IsHomSuperalgebra 𝒜 mul α) {i : ZMod 2} {x : A}
    (hx : x ∈ 𝒜 i) : α x ∈ 𝒜 i := by simpa only [add_zero] using h.2.1.map_mem hx
end BinaryDot

/-- Equivalence between `IsHomSuperalgebra` and `IsNaryHomSuperalgebra` of arity `2`. -/
theorem isHomSuperalgebra_iff_isNaryHomSuperalgebra (𝒜 : ZMod 2 → Submodule R A)
    (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsHomSuperalgebra 𝒜 mul α ↔ IsNaryHomSuperalgebra 𝒜 (bilinToMultilinear mul) α := by
  rw [isHomSuperalgebra_iff, isNaryHomSuperalgebra_iff, isHomogeneousBilinearMap_iff_multilinear]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x ↦ h (x 0) (x 1), fun h x y ↦ by simpa using h ![x, y]⟩

/-- On an internally `ZMod 2`-decomposed superspace, the unnormalized supercommutator of a
multiplicative Hom-superalgebra is again a multiplicative Hom-superalgebra with the same `α`. -/
theorem IsHomSuperalgebra.isHomSuperalgebra_unnormSuperComm (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (h : IsHomSuperalgebra 𝒜 mul α) : IsHomSuperalgebra 𝒜 (unnormSuperComm 𝒜 mul) α := by
  refine ⟨isHomogeneousBilinearMap_unnormSuperComm 𝒜 h.isHomogeneous_mul, h.isHomogeneous_alpha,
    fun x y ↦ ?_⟩
  have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j →
      α (unnormSuperComm 𝒜 mul a b) = unnormSuperComm 𝒜 mul (α a) (α b) := fun ha hb ↦ by
    rw [unnormSuperComm_apply_of_mem 𝒜 mul ha hb,
      unnormSuperComm_apply_of_mem 𝒜 mul (h.alpha_mem ha) (h.alpha_mem hb),
      map_sub, map_units_smul, h.map_mul, h.map_mul]
  rw [← proj_zero_add_proj_one 𝒜 x, ← proj_zero_add_proj_one 𝒜 y]
  simp only [map_add, LinearMap.add_apply, hhom (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _)]

/-- A multiplicative ternary Hom-superalgebra `(A, 𝒜, tern, α)` over `R`: `tern` is an even
trilinear map, `α` is an even linear map, and `α (tern x y z) = tern (α x) (α y) (α z)`. -/
@[expose] def IsTernaryHomSuperalgebra (𝒜 : ZMod 2 → Submodule R A)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) : Prop :=
  IsHomogeneousTrilinearMap 𝒜 0 tern ∧ LinearMap.IsHomogeneous α 𝒜 𝒜 0 ∧
    ∀ x y z : A, α (tern x y z) = tern (α x) (α y) (α z)

/-- Characterization of `IsTernaryHomSuperalgebra` by its defining conjuncts. -/
theorem isTernaryHomSuperalgebra_iff {𝒜 : ZMod 2 → Submodule R A}
    {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsTernaryHomSuperalgebra 𝒜 tern α ↔ IsHomogeneousTrilinearMap 𝒜 0 tern ∧
      LinearMap.IsHomogeneous α 𝒜 𝒜 0 ∧
      ∀ x y z : A, α (tern x y z) = tern (α x) (α y) (α z) := Iff.rfl

section TernaryDot
variable {𝒜 : ZMod 2 → Submodule R A} {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
theorem IsTernaryHomSuperalgebra.isHomogeneous_tern (h : IsTernaryHomSuperalgebra 𝒜 tern α) :
    IsHomogeneousTrilinearMap 𝒜 0 tern := h.1

theorem IsTernaryHomSuperalgebra.isHomogeneous_alpha (h : IsTernaryHomSuperalgebra 𝒜 tern α) :
    LinearMap.IsHomogeneous α 𝒜 𝒜 0 := h.2.1

theorem IsTernaryHomSuperalgebra.map_tern (h : IsTernaryHomSuperalgebra 𝒜 tern α) (x y z : A) :
    α (tern x y z) = tern (α x) (α y) (α z) := h.2.2 x y z

theorem IsTernaryHomSuperalgebra.tern_mem (h : IsTernaryHomSuperalgebra 𝒜 tern α)
    {i j k : ZMod 2} {x y z : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    tern x y z ∈ 𝒜 (i + j + k) := by simpa only [add_zero] using h.1 hx hy hz

theorem IsTernaryHomSuperalgebra.alpha_mem (h : IsTernaryHomSuperalgebra 𝒜 tern α)
    {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) : α x ∈ 𝒜 i := by
  simpa only [add_zero] using h.2.1.map_mem hx
end TernaryDot

/-- Equivalence between `IsTernaryHomSuperalgebra` and `IsNaryHomSuperalgebra` of arity `3`. -/
theorem isTernaryHomSuperalgebra_iff_isNaryHomSuperalgebra (𝒜 : ZMod 2 → Submodule R A)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsTernaryHomSuperalgebra 𝒜 tern α ↔ IsNaryHomSuperalgebra 𝒜 (trilinToMultilinear tern) α := by
  rw [isTernaryHomSuperalgebra_iff, isNaryHomSuperalgebra_iff,
    isHomogeneousTrilinearMap_iff_multilinear]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x ↦ h (x 0) (x 1) (x 2), fun h x y z ↦ by simpa using h ![x, y, z]⟩

/-- A multiplicative binary-ternary Hom-superalgebra `(A, 𝒜, mul, tern, α)` over `R`, pairing a
binary and a ternary Hom-superalgebra with a common twisting endomorphism `α`. -/
@[expose] def IsBinaryTernaryHomSuperalgebra (𝒜 : ZMod 2 → Submodule R A) (mul : A →ₗ[R] A →ₗ[R] A)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) : Prop :=
  IsHomSuperalgebra 𝒜 mul α ∧ IsTernaryHomSuperalgebra 𝒜 tern α

/-- Characterization of `IsBinaryTernaryHomSuperalgebra` by its defining conjuncts. -/
theorem isBinaryTernaryHomSuperalgebra_iff {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsBinaryTernaryHomSuperalgebra 𝒜 mul tern α ↔
      IsHomSuperalgebra 𝒜 mul α ∧ IsTernaryHomSuperalgebra 𝒜 tern α := Iff.rfl

section BinaryTernaryDot
variable {𝒜 : ZMod 2 → Submodule R A} {mul : A →ₗ[R] A →ₗ[R] A}
variable {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
theorem IsBinaryTernaryHomSuperalgebra.toIsHomSuperalgebra
    (h : IsBinaryTernaryHomSuperalgebra 𝒜 mul tern α) : IsHomSuperalgebra 𝒜 mul α := h.1

theorem IsBinaryTernaryHomSuperalgebra.toIsTernaryHomSuperalgebra
    (h : IsBinaryTernaryHomSuperalgebra 𝒜 mul tern α) : IsTernaryHomSuperalgebra 𝒜 tern α := h.2

theorem IsBinaryTernaryHomSuperalgebra.isHomogeneous_mul
    (h : IsBinaryTernaryHomSuperalgebra 𝒜 mul tern α) : IsHomogeneousBilinearMap 𝒜 0 mul := h.1.1

theorem IsBinaryTernaryHomSuperalgebra.isHomogeneous_tern
    (h : IsBinaryTernaryHomSuperalgebra 𝒜 mul tern α) : IsHomogeneousTrilinearMap 𝒜 0 tern := h.2.1

theorem IsBinaryTernaryHomSuperalgebra.isHomogeneous_alpha
    (h : IsBinaryTernaryHomSuperalgebra 𝒜 mul tern α) :
    LinearMap.IsHomogeneous α 𝒜 𝒜 0 := h.1.2.1

theorem IsBinaryTernaryHomSuperalgebra.map_mul
    (h : IsBinaryTernaryHomSuperalgebra 𝒜 mul tern α) (x y : A) : α (mul x y) = mul (α x) (α y) :=
  h.1.2.2 x y

theorem IsBinaryTernaryHomSuperalgebra.map_tern
    (h : IsBinaryTernaryHomSuperalgebra 𝒜 mul tern α) (x y z : A) :
    α (tern x y z) = tern (α x) (α y) (α z) := h.2.2.2 x y z
end BinaryTernaryDot

end HomSuperalgebraDefs

/-! ### 3. Hom-associator and Hom-associative superalgebras -/

section HomAssociator
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The `R`-trilinear Hom-associator `(x, y, z) ↦ mul (mul x y) (α z) - mul (α x) (mul y z)`. -/
@[expose] def homAssociator (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x := LinearMap.mk₂ R (fun y z ↦ mul (mul x y) (α z) - mul (α x) (mul y z))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel) (fun _ _ _ ↦ by simp only [map_smul, smul_sub])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, smul_sub, RingHom.id_apply]

@[simp, grind =] theorem homAssociator_apply (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (x y z : A) : homAssociator mul α x y z = mul (mul x y) (α z) - mul (α x) (mul y z) := rfl

/-- At `α = LinearMap.id`, `homAssociator` reduces to `LinearMap.mulAssociator`. -/
theorem homAssociator_id_eq_mulAssociator (mul : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    homAssociator mul LinearMap.id x y z = LinearMap.mulAssociator mul x y z := rfl

/-- The Hom-associator of an even bilinear multiplication and an even linear map is even. -/
theorem isHomogeneousTrilinearMap_homAssociator {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} (hmul : IsHomogeneousBilinearMap 𝒜 0 mul)
    (hα : LinearMap.IsHomogeneous α 𝒜 𝒜 0) :
    IsHomogeneousTrilinearMap 𝒜 0 (homAssociator mul α) := by
  intro i j k x y z hx hy hz
  rw [homAssociator_apply, add_zero]
  have hxy : mul x y ∈ 𝒜 (i + j) := by simpa only [add_zero] using hmul hx hy
  have hyz : mul y z ∈ 𝒜 (j + k) := by simpa only [add_zero] using hmul hy hz
  have hαx : α x ∈ 𝒜 i := by simpa only [add_zero] using hα.map_mem hx
  have hαz : α z ∈ 𝒜 k := by simpa only [add_zero] using hα.map_mem hz
  exact sub_mem (by simpa only [add_zero] using hmul hxy hαz)
    (by simpa only [add_zero, add_assoc] using hmul hαx hyz)

/-- In a multiplicative Hom-superalgebra, `α` commutes with `homAssociator mul α`. -/
theorem IsHomSuperalgebra.map_homAssociator {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} (h : IsHomSuperalgebra 𝒜 mul α) (x y z : A) :
    α (homAssociator mul α x y z) = homAssociator mul α (α x) (α y) (α z) := by
  simp only [homAssociator_apply, map_sub, h.map_mul]

/-- The Hom-associator of a multiplicative Hom-superalgebra forms a ternary Hom-superalgebra. -/
theorem IsHomSuperalgebra.isTernaryHomSuperalgebra_homAssociator {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} (h : IsHomSuperalgebra 𝒜 mul α) :
    IsTernaryHomSuperalgebra 𝒜 (homAssociator mul α) α :=
  ⟨isHomogeneousTrilinearMap_homAssociator h.isHomogeneous_mul h.isHomogeneous_alpha,
    h.isHomogeneous_alpha, h.map_homAssociator⟩

/-- A multiplicative Hom-superalgebra `(A, 𝒜, mul, α)` is *Hom-associative* if its Hom-associator
vanishes on all homogeneous triples. -/
@[expose] def IsHomAssociativeSuper (𝒜 : ZMod 2 → Submodule R A) (mul : A →ₗ[R] A →ₗ[R] A)
    (α : A →ₗ[R] A) : Prop :=
  IsHomSuperalgebra 𝒜 mul α ∧ ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄,
    x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k → homAssociator mul α x y z = 0

/-- Explicit-binder characterization of `IsHomAssociativeSuper`. -/
theorem isHomAssociativeSuper_iff {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsHomAssociativeSuper 𝒜 mul α ↔ IsHomSuperalgebra 𝒜 mul α ∧ ∀ (i j k : ZMod 2) (x y z : A),
      x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k → homAssociator mul α x y z = 0 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ _ _ hx hy hz ↦ h2 hx hy hz⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ _ _ hx hy hz ↦ h2 _ _ _ _ _ _ hx hy hz⟩⟩

/-- Hom-associativity is equivalent to `IsHomSuperalgebra 𝒜 mul α ∧ homAssociator mul α = 0`. -/
theorem isHomAssociativeSuper_iff_homAssociator_eq_zero (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsHomAssociativeSuper 𝒜 mul α ↔ IsHomSuperalgebra 𝒜 mul α ∧ homAssociator mul α = 0 := by
  rw [isHomAssociativeSuper_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h i j k x y z _ _ _ ↦ by rw [h]; simp⟩
  exact trilinearMap_ext_of_mem 𝒜 fun i j k x hx y hy z hz ↦ h i j k x y z hx hy hz

/-- At `α = LinearMap.id`, `IsHomAssociativeSuper` reduces to `IsAssociativeSuper`. -/
theorem isHomAssociativeSuper_id_iff (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (mul : A →ₗ[R] A →ₗ[R] A) :
    IsHomAssociativeSuper 𝒜 mul LinearMap.id ↔ IsAssociativeSuper 𝒜 mul := by
  rw [isHomAssociativeSuper_iff_homAssociator_eq_zero, isAssociativeSuper_iff_mulAssociator_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.isHomogeneous_mul, fun x y z ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa only [homAssociator_id_eq_mulAssociator, LinearMap.zero_apply] using
      LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h2 x) y) z
  · exact ⟨h1, LinearMap.isHomogeneous_id 𝒜, fun _ _ ↦ rfl⟩
  · exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ h2 x y z

end HomAssociator

/-! ### 4. Hom-super-Jacobian, Hom-Lie superalgebras, and Hom-super Lie admissibility -/

section HomLieSuperalgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Homogeneous Hom-super-Jacobian of `mul` and `α` on inputs of parities `i, j, k`. -/
@[expose] def homSuperJacobianHom (i j k : ZMod 2) (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    (x y z : A) : A :=
  mul (mul x y) (α z) + koszulSign i (j + k) • mul (mul y z) (α x) +
    koszulSign k (i + j) • mul (mul z x) (α y)

/-- Evaluation formula for `homSuperJacobianHom`. -/
theorem homSuperJacobianHom_apply (i j k : ZMod 2) (mul : A →ₗ[R] A →ₗ[R] A)
    (α : A →ₗ[R] A) (x y z : A) :
    homSuperJacobianHom i j k mul α x y z =
      mul (mul x y) (α z) + koszulSign i (j + k) • mul (mul y z) (α x) +
        koszulSign k (i + j) • mul (mul z x) (α y) := rfl

/-- Rescaling `homSuperJacobianHom i j k` by `koszulSign i k` yields the cyclic form with signs
`koszulSign i k`, `koszulSign i j`, `koszulSign j k`. -/
theorem koszulSign_smul_homSuperJacobianHom_eq (i j k : ZMod 2) (mul : A →ₗ[R] A →ₗ[R] A)
    (α : A →ₗ[R] A) (x y z : A) :
    koszulSign i k • homSuperJacobianHom i j k mul α x y z =
      koszulSign i k • mul (mul x y) (α z) + koszulSign i j • mul (mul y z) (α x) +
        koszulSign j k • mul (mul z x) (α y) := by
  rw [homSuperJacobianHom_apply, smul_add, smul_add, smul_smul, smul_smul]
  have hs1 : koszulSign i k * koszulSign i (j + k) = koszulSign i j := by
    rw [koszulSign_add_right, mul_left_comm, koszulSign_mul_self, mul_one]
  have hs2 : koszulSign i k * koszulSign k (i + j) = koszulSign j k := by
    rw [koszulSign_add_right, koszulSign_comm k i, ← mul_assoc, koszulSign_mul_self, one_mul,
      koszulSign_comm k j]
  rw [hs1, hs2]

/-- At `α = LinearMap.id`, `homSuperJacobianHom i j k` equals `koszulSign i k` times
`superJacobiatorHom i j k`. -/
theorem homSuperJacobianHom_id_eq (i j k : ZMod 2) (mul : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    homSuperJacobianHom i j k mul LinearMap.id x y z =
      koszulSign i k • superJacobiatorHom i j k mul x y z := by
  have h := congrArg (koszulSign i k • ·)
    (koszulSign_smul_homSuperJacobianHom_eq i j k mul LinearMap.id x y z)
  rwa [smul_smul, koszulSign_mul_self, one_smul, LinearMap.id_apply, LinearMap.id_apply,
    LinearMap.id_apply, ← superJacobiatorHom_apply] at h

private lemma add3_add_add3 {M : Type*} [AddCommMonoid M] (a b c d e f : M) :
    (a + b + c) + (d + e + f) = (a + d) + (b + e) + (c + f) := by ac_rfl

section ProjectedJacobian
variable (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]

/-- Projected `R`-trilinear Hom-super-Jacobian extending `homSuperJacobianHom` via `proj 𝒜`. -/
@[expose] def homSuperJacobian (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x := LinearMap.mk₂ R
    (fun y z ↦ ∑ i : ZMod 2, ∑ j : ZMod 2, ∑ k : ZMod 2,
      homSuperJacobianHom i j k mul α (proj 𝒜 i x) (proj 𝒜 j y) (proj 𝒜 k z))
    (fun _ _ _ ↦ by simp only [homSuperJacobianHom_apply, map_add, LinearMap.add_apply,
      smul_add, add3_add_add3, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [homSuperJacobianHom_apply, map_smul, LinearMap.smul_apply,
      units_smul_comm, smul_add, Finset.smul_sum])
    (fun _ _ _ ↦ by simp only [homSuperJacobianHom_apply, map_add, LinearMap.add_apply,
      smul_add, add3_add_add3, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [homSuperJacobianHom_apply, map_smul, LinearMap.smul_apply,
      units_smul_comm, smul_add, Finset.smul_sum])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, homSuperJacobianHom_apply, map_add,
      smul_add, add3_add_add3, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, homSuperJacobianHom_apply, map_smul,
      units_smul_comm, smul_add, Finset.smul_sum, RingHom.id_apply]

/-- Evaluation formula for `homSuperJacobian`. -/
theorem homSuperJacobian_apply (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) (x y z : A) :
    homSuperJacobian 𝒜 mul α x y z = ∑ i : ZMod 2, ∑ j : ZMod 2, ∑ k : ZMod 2,
      homSuperJacobianHom i j k mul α (proj 𝒜 i x) (proj 𝒜 j y) (proj 𝒜 k z) := rfl

/-- Evaluation of `homSuperJacobian 𝒜 mul α` on homogeneous inputs. -/
theorem homSuperJacobian_apply_of_mem (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A)
    {i j k : ZMod 2} {x y z : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    homSuperJacobian 𝒜 mul α x y z = homSuperJacobianHom i j k mul α x y z := by
  rw [homSuperJacobian_apply]
  rw [Finset.sum_eq_single i
      (fun i' _ hi' ↦ by simp [proj_of_mem_ne 𝒜 hx hi'.symm, homSuperJacobianHom_apply]) (by simp),
    Finset.sum_eq_single j
      (fun j' _ hj' ↦ by simp [proj_of_mem_ne 𝒜 hy hj'.symm, homSuperJacobianHom_apply]) (by simp),
    Finset.sum_eq_single k
      (fun k' _ hk' ↦ by simp [proj_of_mem_ne 𝒜 hz hk'.symm, homSuperJacobianHom_apply]) (by simp),
    proj_of_mem_same 𝒜 hx, proj_of_mem_same 𝒜 hy, proj_of_mem_same 𝒜 hz]

/-- Global vanishing of `homSuperJacobian 𝒜 mul α` is equivalent to vanishing of
`homSuperJacobianHom` on all homogeneous triples. -/
theorem homSuperJacobian_eq_zero_iff (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    homSuperJacobian 𝒜 mul α = 0 ↔
      ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄,
        x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k → homSuperJacobianHom i j k mul α x y z = 0 := by
  refine ⟨fun h i j k x y z hx hy hz ↦ ?_, fun h ↦ ?_⟩
  · rw [← homSuperJacobian_apply_of_mem 𝒜 mul α hx hy hz, h]; simp
  · exact trilinearMap_ext_of_mem 𝒜 fun i j k x hx y hy z hz ↦ by
      rw [homSuperJacobian_apply_of_mem 𝒜 mul α hx hy hz, h hx hy hz, LinearMap.zero_apply,
        LinearMap.zero_apply, LinearMap.zero_apply]

end ProjectedJacobian

/-- A multiplicative Hom-Lie superalgebra `(A, 𝒜, mul, α)` over `R`: `IsHomSuperalgebra 𝒜 mul α`,
`IsSuperSkewBilin 𝒜 mul`, and vanishing of `homSuperJacobianHom` on homogeneous triples. -/
@[expose] def IsHomLieSuperalgebra (𝒜 : ZMod 2 → Submodule R A) (mul : A →ₗ[R] A →ₗ[R] A)
    (α : A →ₗ[R] A) : Prop :=
  IsHomSuperalgebra 𝒜 mul α ∧ IsSuperSkewBilin 𝒜 mul ∧
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄,
      x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k → homSuperJacobianHom i j k mul α x y z = 0

/-- Explicit-binder characterization of `IsHomLieSuperalgebra`. -/
theorem isHomLieSuperalgebra_iff {𝒜 : ZMod 2 → Submodule R A}
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsHomLieSuperalgebra 𝒜 mul α ↔
      IsHomSuperalgebra 𝒜 mul α ∧ IsSuperSkewBilin 𝒜 mul ∧
        ∀ (i j k : ZMod 2) (x y z : A),
          x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k → homSuperJacobianHom i j k mul α x y z = 0 :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ _ _ _ _ hx hy hz ↦ h3 hx hy hz⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ _ _ _ _ hx hy hz ↦ h3 _ _ _ _ _ _ hx hy hz⟩⟩

section HomLieDot
variable {𝒜 : ZMod 2 → Submodule R A} {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
theorem IsHomLieSuperalgebra.toIsHomSuperalgebra (h : IsHomLieSuperalgebra 𝒜 mul α) :
    IsHomSuperalgebra 𝒜 mul α := h.1

theorem IsHomLieSuperalgebra.isSuperSkewBilin (h : IsHomLieSuperalgebra 𝒜 mul α) :
    IsSuperSkewBilin 𝒜 mul := h.2.1

theorem IsHomLieSuperalgebra.jacobi (h : IsHomLieSuperalgebra 𝒜 mul α)
    {i j k : ZMod 2} {x y z : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    homSuperJacobianHom i j k mul α x y z = 0 := h.2.2 hx hy hz

/-- Every untwisted Hom-Lie superalgebra (`α = LinearMap.id`) induces a `LieSuperalgebra R 𝒜`. -/
@[expose, instance_reducible]
def IsHomLieSuperalgebra.toLieSuperalgebra (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {mul : A →ₗ[R] A →ₗ[R] A}
    (h : IsHomLieSuperalgebra 𝒜 mul LinearMap.id) : LieSuperalgebra R 𝒜 where
  bracket := mul
  bracket_mem_grading {i j x y} hx hy := h.1.mul_mem hx hy
  bracket_skew {i j x y} hx hy := h.2.1 hx hy
  bracket_jacobi {i j x y} z hx hy := by
    have hhom : ∀ {k : ZMod 2} {w : A}, w ∈ 𝒜 k →
        mul x (mul y w) = mul (mul x y) w + koszulSign i j • mul y (mul x w) := fun {k w} hw ↦ by
      have hj := h.2.2 hx hy hw
      rw [homSuperJacobianHom_id_eq] at hj
      have hj' := congrArg (koszulSign i k • ·)
        (superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew
          h.1.isHomogeneous_mul h.2.1 hx hy hw)
      rw [hj, smul_smul, koszulSign_mul_self, one_smul] at hj'
      calc mul x (mul y w) = mul x (mul y w) + 0 := (add_zero _).symm
        _ = mul (mul x y) w + koszulSign i j • mul y (mul x w) := by rw [hj']; abel
    rw [← proj_zero_add_proj_one 𝒜 z]
    simp only [map_add, smul_add, hhom (proj_mem 𝒜 0 z), hhom (proj_mem 𝒜 1 z)]
    abel
end HomLieDot
end HomLieSuperalgebra

/-- Every `LieSuperalgebra R ℒ` is an untwisted Hom-Lie superalgebra at `α = LinearMap.id`. -/
theorem isHomLieSuperalgebra_of_lieSuperalgebra (R : Type*) {L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] : IsHomLieSuperalgebra ℒ (LieSuperalgebra.bracket ℒ) LinearMap.id := by
  refine ⟨⟨LieSuperalgebra.isHomogeneousBilinearMap_zero_bracket ℒ,
      LinearMap.isHomogeneous_id ℒ, fun _ _ ↦ rfl⟩,
    fun _ _ _ _ hx hy ↦ LieSuperalgebra.bracket_skew hx hy, fun i j k x y z hx hy hz ↦ ?_⟩
  rw [homSuperJacobianHom_id_eq, superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew
      (LieSuperalgebra.isHomogeneousBilinearMap_zero_bracket ℒ)
      (fun _ _ _ _ hx' hy' ↦ LieSuperalgebra.bracket_skew hx' hy') hx hy hz,
    LieSuperalgebra.bracket_jacobi z hx hy]
  simp

section HomLieBridges
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- At `α = LinearMap.id`, `IsHomLieSuperalgebra 𝒜 mul LinearMap.id` holds iff `mul` is the
bracket of a `LieSuperalgebra R 𝒜`. -/
theorem isHomLieSuperalgebra_id_iff (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (mul : A →ₗ[R] A →ₗ[R] A) :
    IsHomLieSuperalgebra 𝒜 mul LinearMap.id ↔
      ∃ inst : LieSuperalgebra R 𝒜, inst.bracket = mul := by
  refine ⟨fun h ↦ ⟨h.toLieSuperalgebra 𝒜, rfl⟩, fun ⟨inst, hbr⟩ ↦ ?_⟩
  rw [← hbr]
  exact isHomLieSuperalgebra_of_lieSuperalgebra R 𝒜

/-- On `purelyEvenGrading R A`, `IsHomLieSuperalgebra` reduces to multiplicativity of `α`,
skew-symmetry of `mul`, and the Hom-Jacobi identity. -/
theorem isHomLieSuperalgebra_purelyEvenGrading_iff (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsHomLieSuperalgebra (purelyEvenGrading R A) mul α ↔
      (∀ x y : A, α (mul x y) = mul (α x) (α y)) ∧ (∀ x y : A, mul x y = -mul y x) ∧
        ∀ x y z : A,
          mul (mul x y) (α z) + mul (mul y z) (α x) + mul (mul z x) (α y) = 0 := by
  rw [isHomLieSuperalgebra_iff, isHomSuperalgebra_iff, isSuperSkewBilin_purelyEvenGrading_iff]
  have hα : LinearMap.IsHomogeneous α (purelyEvenGrading R A) (purelyEvenGrading R A) 0 :=
    LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · exact mem_purelyEvenGrading_zero R A _
      · rw [(mem_purelyEvenGrading_one_iff R A).mp hx, map_zero]; exact zero_mem _
  refine ⟨fun ⟨⟨_, _, hmul⟩, hskew, hjac⟩ ↦ ⟨hmul, hskew, fun x y z ↦ ?_⟩,
      fun ⟨hmul, hskew, hjac⟩ ↦ ⟨⟨isHomogeneousBilinearMap_zero_purelyEvenGrading mul, hα, hmul⟩,
        hskew, fun i j k x y z hx hy hz ↦ ?_⟩⟩
  · simpa only [homSuperJacobianHom_apply, koszulSign_zero_left, koszulSign_zero_right, one_smul]
      using hjac 0 0 0 x y z (mem_purelyEvenGrading_zero R A x)
        (mem_purelyEvenGrading_zero R A y) (mem_purelyEvenGrading_zero R A z)
  · rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl
    · simpa only [homSuperJacobianHom_apply, koszulSign_zero_left, koszulSign_zero_right, one_smul]
        using hjac x y z
    all_goals
      try rw [(mem_purelyEvenGrading_one_iff R A).mp hx]
      try rw [(mem_purelyEvenGrading_one_iff R A).mp hy]
      try rw [(mem_purelyEvenGrading_one_iff R A).mp hz]
      simp [homSuperJacobianHom_apply]

/-- A multiplicative Hom-superalgebra `(A, 𝒜, mul, α)` is *Hom-Lie-admissible* if its
unnormalized supercommutator makes `(A, 𝒜, unnormSuperComm 𝒜 mul, α)` a Hom-Lie superalgebra. -/
@[expose] def IsHomLieAdmissibleSuper (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) : Prop :=
  IsHomSuperalgebra 𝒜 mul α ∧ IsHomLieSuperalgebra 𝒜 (unnormSuperComm 𝒜 mul) α

/-- Characterization of `IsHomLieAdmissibleSuper` by its defining conjuncts. -/
theorem isHomLieAdmissibleSuper_iff (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsHomLieAdmissibleSuper 𝒜 mul α ↔
      IsHomSuperalgebra 𝒜 mul α ∧ IsHomLieSuperalgebra 𝒜 (unnormSuperComm 𝒜 mul) α := Iff.rfl

/-- Characterization of `IsHomLieAdmissibleSuper` via `IsHomSuperalgebra` and the homogeneous
Hom-super-Jacobian identity for `unnormSuperComm 𝒜 mul`. -/
theorem isHomLieAdmissibleSuper_iff_homSuperJacobianHom (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (mul : A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) :
    IsHomLieAdmissibleSuper 𝒜 mul α ↔
      IsHomSuperalgebra 𝒜 mul α ∧
        ∀ (i j k : ZMod 2) (x y z : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
          homSuperJacobianHom i j k (unnormSuperComm 𝒜 mul) α x y z = 0 := by
  rw [isHomLieAdmissibleSuper_iff, isHomLieSuperalgebra_iff]
  exact ⟨fun ⟨h1, _, _, hjac⟩ ↦ ⟨h1, hjac⟩, fun ⟨h1, hjac⟩ ↦
    ⟨h1, h1.isHomSuperalgebra_unnormSuperComm 𝒜, isSuperSkewBilin_unnormSuperComm 𝒜 mul, hjac⟩⟩

/-- At `α = LinearMap.id`, `IsHomLieAdmissibleSuper` reduces to `IsLieAdmissibleSuper`. -/
theorem isHomLieAdmissibleSuper_id_iff_isLieAdmissibleSuper (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (mul : A →ₗ[R] A →ₗ[R] A) :
    IsHomLieAdmissibleSuper 𝒜 mul LinearMap.id ↔ IsLieAdmissibleSuper 𝒜 mul := by
  rw [isHomLieAdmissibleSuper_iff_homSuperJacobianHom, isLieAdmissibleSuper_iff]
  refine ⟨fun ⟨h1, hjac⟩ ↦ ⟨h1.isHomogeneous_mul, fun i j k x y z hx hy hz ↦ ?_⟩,
      fun ⟨h1, hjac⟩ ↦ ⟨⟨h1, LinearMap.isHomogeneous_id 𝒜, fun _ _ ↦ rfl⟩,
        fun i j k x y z hx hy hz ↦ ?_⟩⟩
  · have hj := congrArg (koszulSign i k • ·) (hjac i j k x y z hx hy hz)
    rwa [homSuperJacobianHom_id_eq, smul_smul, koszulSign_mul_self, one_smul, smul_zero] at hj
  · rw [homSuperJacobianHom_id_eq, hjac i j k x y z hx hy hz, smul_zero]

end HomLieBridges

/-! ### 5. Hom-Akivis superalgebras and the commutator–Hom-associator theorem -/

section HomAkivisSuperalgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Koszul-signed six-term alternation of a ternary map `tern` on homogeneous inputs. -/
@[expose] def homAkivisAssocCyclic (i j k : ZMod 2) (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (x y z : A) : A :=
  koszulSign i k • tern x y z + koszulSign j i • tern y z x + koszulSign k j • tern z x y -
    (koszulSign (j + k) i • tern y x z + koszulSign (k + i) j • tern z y x +
      koszulSign (i + j) k • tern x z y)

/-- Evaluation formula for `homAkivisAssocCyclic`. -/
theorem homAkivisAssocCyclic_apply (i j k : ZMod 2)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    homAkivisAssocCyclic i j k tern x y z =
      koszulSign i k • tern x y z + koszulSign j i • tern y z x + koszulSign k j • tern z x y -
        (koszulSign (j + k) i • tern y x z + koszulSign (k + i) j • tern z y x +
          koszulSign (i + j) k • tern x z y) := rfl

/-- A multiplicative Hom-Akivis superalgebra `(A, 𝒜, br, tern, α)` over `R`: a binary-ternary
Hom-superalgebra with super-skew-symmetric `br` satisfying the graded Teichmüller–Akivis law. -/
@[expose] def IsHomAkivisSuperalgebra (𝒜 : ZMod 2 → Submodule R A) (br : A →ₗ[R] A →ₗ[R] A)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (α : A →ₗ[R] A) : Prop :=
  IsBinaryTernaryHomSuperalgebra 𝒜 br tern α ∧ IsSuperSkewBilin 𝒜 br ∧
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
      koszulSign i k • homSuperJacobianHom i j k br α x y z =
        homAkivisAssocCyclic i j k tern x y z

/-- Explicit-binder characterization of `IsHomAkivisSuperalgebra`. -/
theorem isHomAkivisSuperalgebra_iff {𝒜 : ZMod 2 → Submodule R A}
    {br : A →ₗ[R] A →ₗ[R] A} {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} :
    IsHomAkivisSuperalgebra 𝒜 br tern α ↔
      IsBinaryTernaryHomSuperalgebra 𝒜 br tern α ∧ IsSuperSkewBilin 𝒜 br ∧
        ∀ (i j k : ZMod 2) (x y z : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
          koszulSign i k • homSuperJacobianHom i j k br α x y z =
            homAkivisAssocCyclic i j k tern x y z :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ _ _ _ _ hx hy hz ↦ h3 hx hy hz⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ _ _ _ _ hx hy hz ↦ h3 _ _ _ _ _ _ hx hy hz⟩⟩

section HomAkivisDot
variable {𝒜 : ZMod 2 → Submodule R A} {br : A →ₗ[R] A →ₗ[R] A}
variable {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
theorem IsHomAkivisSuperalgebra.toIsBinaryTernaryHomSuperalgebra
    (h : IsHomAkivisSuperalgebra 𝒜 br tern α) : IsBinaryTernaryHomSuperalgebra 𝒜 br tern α := h.1

theorem IsHomAkivisSuperalgebra.isSuperSkewBilin (h : IsHomAkivisSuperalgebra 𝒜 br tern α) :
    IsSuperSkewBilin 𝒜 br := h.2.1

theorem IsHomAkivisSuperalgebra.teichmuller (h : IsHomAkivisSuperalgebra 𝒜 br tern α)
    {i j k : ZMod 2} {x y z : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign i k • homSuperJacobianHom i j k br α x y z =
      homAkivisAssocCyclic i j k tern x y z := h.2.2 hx hy hz
end HomAkivisDot

/-- On `purelyEvenGrading R A` at `α = LinearMap.id`, `IsHomAkivisSuperalgebra` reduces to
skew-symmetry of `br` and the ordinary Teichmüller–Akivis identity against `tern`. -/
theorem isHomAkivisSuperalgebra_purelyEvenGrading_id_eq (br : A →ₗ[R] A →ₗ[R] A)
    (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    IsHomAkivisSuperalgebra (purelyEvenGrading R A) br tern LinearMap.id ↔
      (∀ x y : A, br x y = -br y x) ∧
        ∀ x y z : A, br (br x y) z + br (br y z) x + br (br z x) y =
          tern x y z + tern y z x + tern z x y - tern y x z - tern x z y - tern z y x := by
  rw [isHomAkivisSuperalgebra_iff, isBinaryTernaryHomSuperalgebra_iff,
    isHomSuperalgebra_iff, isTernaryHomSuperalgebra_iff, isSuperSkewBilin_purelyEvenGrading_iff]
  have hα : LinearMap.IsHomogeneous (LinearMap.id : A →ₗ[R] A)
      (purelyEvenGrading R A) (purelyEvenGrading R A) 0 := LinearMap.isHomogeneous_id _
  refine ⟨fun ⟨_, hskew, hta⟩ ↦ ⟨hskew, fun x y z ↦ ?_⟩, fun ⟨hskew, hta⟩ ↦
      ⟨⟨⟨isHomogeneousBilinearMap_zero_purelyEvenGrading br, hα, fun _ _ ↦ rfl⟩,
        ⟨isHomogeneousTrilinearMap_zero_purelyEvenGrading tern, hα, fun _ _ _ ↦ rfl⟩⟩,
        hskew, fun i j k x y z hx hy hz ↦ ?_⟩⟩
  · have h0 := hta 0 0 0 x y z (mem_purelyEvenGrading_zero R A x)
      (mem_purelyEvenGrading_zero R A y) (mem_purelyEvenGrading_zero R A z)
    simp only [koszulSign_zero_right, one_smul, homSuperJacobianHom_apply, LinearMap.id_apply,
      homAkivisAssocCyclic_apply, add_zero] at h0
    rw [h0]; abel
  · rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl
    · simp only [koszulSign_zero_right, one_smul, homSuperJacobianHom_apply, LinearMap.id_apply,
        homAkivisAssocCyclic_apply, add_zero]
      rw [hta x y z]; abel
    all_goals
      try rw [(mem_purelyEvenGrading_one_iff R A).mp hx]
      try rw [(mem_purelyEvenGrading_one_iff R A).mp hy]
      try rw [(mem_purelyEvenGrading_one_iff R A).mp hz]
      simp [homSuperJacobianHom_apply, homAkivisAssocCyclic_apply]

/-- When `[Invertible (2 : R)]`, a purely even untwisted Hom-Akivis superalgebra gives an
`AkivisRing A`. -/
@[expose, instance_reducible]
def IsHomAkivisSuperalgebra.toAkivisRing [Invertible (2 : R)]
    {br : A →ₗ[R] A →ₗ[R] A} {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}
    (h : IsHomAkivisSuperalgebra (purelyEvenGrading R A) br tern LinearMap.id) :
    AkivisRing A :=
  let hpe := (isHomAkivisSuperalgebra_purelyEvenGrading_id_eq br tern).mp h
  { __ := ‹AddCommGroup A›, bracket := fun x y ↦ br x y, akivisAssoc := fun x y z ↦ tern x y z
    add_lie := fun _ _ _ ↦ by simp, lie_add := fun _ _ _ ↦ by simp
    lie_self := fun x ↦ by
      have h2 : (2 : R) • br x x = 0 := by
        rw [two_smul]; conv_lhs => rhs; rw [hpe.1 x x]
        exact add_neg_cancel (br x x)
      calc br x x = (1 : R) • br x x := (one_smul R _).symm
        _ = (⅟(2 : R) * (2 : R)) • br x x := by rw [invOf_mul_self]
        _ = ⅟(2 : R) • ((2 : R) • br x x) := mul_smul _ _ _
        _ = 0 := by rw [h2, smul_zero]
    add_akivisAssoc := fun _ _ _ _ ↦ by simp, akivisAssoc_add_middle := fun _ _ _ _ ↦ by simp
    akivisAssoc_add := fun _ _ _ _ ↦ by simp, teichmuller_akivis := hpe.2 }

/-- When `[Invertible (2 : R)]`, a purely even untwisted Hom-Akivis superalgebra gives an
`AkivisAlgebra R A`. -/
@[expose, instance_reducible]
def IsHomAkivisSuperalgebra.toAkivisAlgebra [Invertible (2 : R)]
    {br : A →ₗ[R] A →ₗ[R] A} {tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}
    (h : IsHomAkivisSuperalgebra (purelyEvenGrading R A) br tern LinearMap.id) :
    @AkivisAlgebra R A _ h.toAkivisRing :=
  @AkivisAlgebra.mk R A _ h.toAkivisRing ‹Module R A›
    (fun r x y ↦ by change br (r • x) y = r • br x y; simp)
    (fun r x y ↦ by change br x (r • y) = r • br x y; simp)
    (fun r x y z ↦ by change tern (r • x) y z = r • tern x y z; simp)
    (fun r x y z ↦ by change tern x (r • y) z = r • tern x y z; simp)
    (fun r x y z ↦ by change tern x y (r • z) = r • tern x y z; simp)

/-- When `[Invertible (2 : R)]`, `IsHomAkivisSuperalgebra (purelyEvenGrading R A) br tern id` is
equivalent to `(br, tern)` realizing an `AkivisAlgebra R A` structure on `A`. -/
theorem isHomAkivisSuperalgebra_purelyEvenGrading_id_iff [Invertible (2 : R)]
    (br : A →ₗ[R] A →ₗ[R] A) (tern : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    IsHomAkivisSuperalgebra (purelyEvenGrading R A) br tern LinearMap.id ↔
      ∃ (instR : AkivisRing A) (_ : @AkivisAlgebra R A _ instR),
        instR.toAddCommGroup = ‹AddCommGroup A› ∧
          (∀ x y : A, @Bracket.bracket A A instR.toBracket x y = br x y) ∧
          (∀ x y z : A, @AkivisRing.akivisAssoc A instR x y z = tern x y z) := by
  refine ⟨fun h ↦ ⟨h.toAkivisRing, h.toAkivisAlgebra, rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    fun ⟨instR, _, hadd, hbr, htern⟩ ↦ ?_⟩
  rw [isHomAkivisSuperalgebra_purelyEvenGrading_id_eq]
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · have hskew := @AkivisRing.lie_skew A instR x y
    cases instR; dsimp only at hadd hbr; cases hadd; simpa only [hbr] using hskew.symm
  · have hta := @AkivisRing.teichmuller_akivis_eq A instR x y z
    cases instR; dsimp only at hadd hbr htern; cases hadd; simpa only [hbr, htern] using hta

private lemma superCommTerm_expand {𝒜 : ZMod 2 → Submodule R A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) (hα : LinearMap.IsHomogeneous α 𝒜 𝒜 0)
    {p q r : ZMod 2} {a b c : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (hc : c ∈ 𝒜 r) :
    koszulSign p r • unnormSuperComm 𝒜 mul (unnormSuperComm 𝒜 mul a b) (α c) =
      koszulSign p r • mul (mul a b) (α c) -
        (koszulSign p r * koszulSign p q) • mul (mul b a) (α c) -
        koszulSign q r • mul (α c) (mul a b) +
        (koszulSign p q * koszulSign q r) • mul (α c) (mul b a) := by
  have hbr : unnormSuperComm 𝒜 mul a b ∈ 𝒜 (p + q) := by
    simpa only [add_zero] using isHomogeneousBilinearMap_unnormSuperComm 𝒜 hmul ha hb
  have hαc : α c ∈ 𝒜 r := by simpa only [add_zero] using hα.map_mem hc
  rw [unnormSuperComm_apply_of_mem 𝒜 mul hbr hαc, unnormSuperComm_apply_of_mem 𝒜 mul ha hb,
    map_sub, LinearMap.sub_apply, map_units_smul, units_smul_linearMap_apply, map_sub,
    map_units_smul]
  simp only [smul_sub, smul_smul]
  have hs1 : koszulSign p r * koszulSign (p + q) r = koszulSign q r := by
    rw [koszulSign_add_left, ← mul_assoc, koszulSign_mul_self, one_mul]
  have hs2 : koszulSign p r * (koszulSign (p + q) r * koszulSign p q) =
      koszulSign p q * koszulSign q r := by rw [← mul_assoc, hs1, mul_comm]
  rw [hs1, hs2]; abel

/-- Graded commutator–Hom-associator identity: for an even bilinear product `mul` and even
linear map `α`, the Koszul-signed Hom-super-Jacobian of `unnormSuperComm 𝒜 mul` equals the
graded six-term alternation `homAkivisAssocCyclic` of `homAssociator mul α`. -/
theorem homSuperJacobianHom_unnormSuperComm_eq_homAssociator {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (hmul : IsHomogeneousBilinearMap 𝒜 0 mul) (hα : LinearMap.IsHomogeneous α 𝒜 𝒜 0)
    {i j k : ZMod 2} {x y z : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign i k • homSuperJacobianHom i j k (unnormSuperComm 𝒜 mul) α x y z =
      homAkivisAssocCyclic i j k (homAssociator mul α) x y z := by
  rw [koszulSign_smul_homSuperJacobianHom_eq, koszulSign_comm i j, koszulSign_comm j k,
    superCommTerm_expand hmul hα hx hy hz,
    superCommTerm_expand hmul hα hy hz hx,
    superCommTerm_expand hmul hα hz hx hy]
  simp only [homAkivisAssocCyclic_apply, homAssociator_apply, smul_sub, koszulSign_add_left,
    koszulSign_comm k i, koszulSign_comm j i, koszulSign_comm k j,
    mul_comm (koszulSign i k) (koszulSign i j), mul_comm (koszulSign i j) (koszulSign j k),
    mul_comm (koszulSign j k) (koszulSign i k)]
  abel

/-- Every multiplicative Hom-superalgebra `(A, 𝒜, mul, α)` on a direct-sum superspace carries a
canonical Hom-Akivis superalgebra structure with bracket `unnormSuperComm 𝒜 mul` and ternary
associator `homAssociator mul α`. -/
theorem IsHomSuperalgebra.isHomAkivisSuperalgebra_unnormSuperComm_homAssociator
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} (h : IsHomSuperalgebra 𝒜 mul α) :
    IsHomAkivisSuperalgebra 𝒜 (unnormSuperComm 𝒜 mul) (homAssociator mul α) α :=
  ⟨⟨h.isHomSuperalgebra_unnormSuperComm 𝒜, h.isTernaryHomSuperalgebra_homAssociator⟩,
    isSuperSkewBilin_unnormSuperComm 𝒜 mul, fun _ _ _ _ _ _ hx hy hz ↦
      homSuperJacobianHom_unnormSuperComm_eq_homAssociator h.isHomogeneous_mul
        h.isHomogeneous_alpha hx hy hz⟩

end HomAkivisSuperalgebra

section AkivisAlgebraBridge
variable (R A : Type*) [CommRing R] [AkivisRing A] [AkivisAlgebra R A]

/-- The binary bracket of an `AkivisAlgebra R A` bundled as an `R`-bilinear map. -/
@[expose] def akivisBracketMap : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) AkivisRing.add_lie_eq AkivisAlgebra.smul_lie_eq
    AkivisRing.lie_add_eq AkivisAlgebra.lie_smul_eq

@[simp, grind =] theorem akivisBracketMap_apply (x y : A) :
    akivisBracketMap R A x y = ⁅x, y⁆ := rfl

/-- The ternary associator of an `AkivisAlgebra R A` bundled as an `R`-trilinear map. -/
@[expose] def akivisAssocMap : A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x := LinearMap.mk₂ R (fun y z ↦ akivisAssoc x y z)
    (AkivisRing.akivisAssoc_add_middle_eq x) (AkivisAlgebra.akivisAssoc_smul_middle_eq · x)
    (AkivisRing.akivisAssoc_add_eq x) (AkivisAlgebra.akivisAssoc_smul_eq · x)
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, AkivisRing.add_akivisAssoc_eq]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, AkivisAlgebra.smul_akivisAssoc_eq,
      RingHom.id_apply]

@[simp, grind =] theorem akivisAssocMap_apply (x y z : A) :
    akivisAssocMap R A x y z = akivisAssoc x y z := rfl

/-- Every `AkivisAlgebra R A` is a purely even untwisted Hom-Akivis superalgebra. -/
theorem isHomAkivisSuperalgebra_of_akivisAlgebra :
    IsHomAkivisSuperalgebra (purelyEvenGrading R A) (akivisBracketMap R A)
      (akivisAssocMap R A) LinearMap.id := by
  rw [isHomAkivisSuperalgebra_purelyEvenGrading_id_eq]
  refine ⟨fun x y ↦ (AkivisRing.lie_skew x y).symm, fun x y z ↦ ?_⟩
  simp only [akivisBracketMap_apply, akivisAssocMap_apply]
  exact AkivisRing.teichmuller_akivis_eq x y z

end AkivisAlgebraBridge
end PaperLib.HomSuperalgebra
