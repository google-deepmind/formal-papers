module

public import PaperLib.Algebra.Superalgebra.Involution

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Super-Poisson Brackets and Odd Phase-Space Right Differentiation

This module introduces the foundational predicate `PaperLib.Superalgebra.IsSuperPoissonBracket` for
`ZMod 2`-graded super-Poisson brackets on an internally `ZMod 2`-graded `R`-algebra
(`GradedAlgebra`), develops its complete algebraic API (left and right graded Leibniz rules,
equivalent formulations of the graded Jacobi identity, unit and scalar annihilation, Hamiltonian
superderivations, and the canonical supercommutator super-Poisson bracket with a nontrivial witness
on `Matrix (Fin 2) (Fin 2) ℤ`), and establishes the right odd derivative
`PaperLib.ExteriorAlgebra.rightOddDeriv` on `ExteriorAlgebra R M` together with its Koszul sign
relation to Mathlib's `CliffordAlgebra.contractLeft` and `CliffordAlgebra.contractRight`, its right
graded Leibniz rule, square-zero and anticommutation laws, and a nontrivial witness separating
`rightOddDeriv` from `CliffordAlgebra.contractLeft`. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.Superalgebra.IsSuperPoissonBracket`: predicate for `ZMod 2`-graded super-Poisson
  brackets on an internally `ZMod 2`-graded `R`-algebra.
- `PaperLib.Superalgebra.supercommutatorBracket`: canonical `R`-bilinear supercommutator bracket on
  any internally `ZMod 2`-graded `R`-algebra.
- `PaperLib.ExteriorAlgebra.rightOddDeriv`: right odd phase-space derivative on
  `ExteriorAlgebra R M`.

## Main results

- `PaperLib.Superalgebra.isSuperPoissonBracket_iff`: characterization of super-Poisson brackets.
- `PaperLib.Superalgebra.IsSuperPoissonBracket.mem`, `.skew`, `.leibniz_right`, `.leibniz_left`,
  `.jacobi`, `.jacobi_unnormalized`, `.jacobi_right`, `.jacobi_adjoint`, `.apply_one_right`,
  `.apply_one_left`, `.apply_algebraMap_right`, `.apply_algebraMap_left`,
  `.hamiltonianSuperderivation`: structural identities and Hamiltonian superderivation property of
  any super-Poisson bracket.
- `PaperLib.Superalgebra.isSuperPoissonBracket_supercommutatorBracket`,
  `PaperLib.Superalgebra.supercommutatorBracket_checkerboard_int_nontrivial`: super-Poisson bracket
  structure on the canonical supercommutator and a nontrivial witness on `Matrix (Fin 2) (Fin 2) ℤ`
  with `checkerboardGrading ℤ`.
- `PaperLib.ExteriorAlgebra.contractRight_eq_neg_koszul_contractLeft`: Koszul sign relation
  `contractRight x φ = -(koszulSign 1 p • contractLeft φ x)` for homogeneous
  `x ∈ CliffordAlgebra.evenOdd 0 p`.
- `PaperLib.ExteriorAlgebra.rightOddDeriv_apply`, `PaperLib.ExteriorAlgebra.rightOddDeriv_ι`,
  `PaperLib.ExteriorAlgebra.rightOddDeriv_algebraMap`, `PaperLib.ExteriorAlgebra.rightOddDeriv_one`,
  `PaperLib.ExteriorAlgebra.rightOddDeriv_eq_koszul_contractLeft`,
  `PaperLib.ExteriorAlgebra.contractLeft_eq_koszul_rightOddDeriv`,
  `PaperLib.ExteriorAlgebra.rightOddDeriv_mul`,
  `PaperLib.ExteriorAlgebra.rightOddDeriv_mem_evenOdd`,
  `PaperLib.ExteriorAlgebra.rightOddDeriv_rightOddDeriv`,
  `PaperLib.ExteriorAlgebra.rightOddDeriv_comm`,
  `PaperLib.ExteriorAlgebra.rightOddDeriv_contractLeft_comm`,
  `PaperLib.ExteriorAlgebra.rightOddDeriv_ne_contractLeft_int`: algebraic calculus of the right odd
  derivative on `ExteriorAlgebra R M` and a separating witness on `ExteriorAlgebra ℤ (Fin 2 → ℤ)`.

## References

- V. G. Kac, *Lie superalgebras*, Advances in Mathematics, 1977,
  DOI: `10.1016/0001-8708(77)90017-2`.
- F. A. Berezin, *Introduction to Superanalysis*, Springer, 1987,
  DOI: `10.1007/978-94-017-1963-6`.
- C. Laurent-Gengoux, A. Pichereau, and P. Vanhaecke, *Poisson Structures*, Springer, 2012,
  DOI: `10.1007/978-3-642-31090-4`.
* Bing-Sheng Lin, Tai-Hua Heng, *Deformation quantization for systems with second-class
  constraints in deformed fermionic phase space*, arXiv:2603.23411 (2026) (source licensed under
  CC BY 4.0).

## Tags

super-Poisson bracket, superalgebra, Koszul sign, superderivation, exterior algebra, contraction
-/

public section

namespace PaperLib.Superalgebra

open _root_.Superalgebra

/-! ### Super-Poisson brackets on `ZMod 2`-graded algebras -/

section SuperPoissonBracketDefs

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An `R`-bilinear map `B : A →ₗ[R] A →ₗ[R] A` on an internally `ZMod 2`-graded `R`-algebra
`(A, 𝒜)` is a *super-Poisson bracket* if on all homogeneous elements `a ∈ 𝒜 p`, `b ∈ 𝒜 q`,
`c ∈ 𝒜 r` it satisfies:
1. parity additivity `B a b ∈ 𝒜 (p + q)`,
2. graded skew-symmetry `B a b = -(koszulSign p q • B b a)`,
3. graded right Leibniz `B a (b * c) = B a b * c + koszulSign p q • (b * B a c)`,
4. graded Jacobi `koszulSign p r • B (B a b) c + koszulSign q p • B (B b c) a +
   koszulSign r q • B (B c a) b = 0`. -/
def IsSuperPoissonBracket (𝒜 : ZMod 2 → Submodule R A) (B : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ ⦃p q : ZMod 2⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → B a b ∈ 𝒜 (p + q)) ∧
  (∀ ⦃p q : ZMod 2⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
    B a b = -(koszulSign p q • B b a)) ∧
  (∀ ⦃p q : ZMod 2⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → ∀ c : A,
    B a (b * c) = B a b * c + koszulSign p q • (b * B a c)) ∧
  (∀ ⦃p q r : ZMod 2⦄ ⦃a b c : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → c ∈ 𝒜 r →
    koszulSign p r • B (B a b) c + koszulSign q p • B (B b c) a +
      koszulSign r q • B (B c a) b = 0)

/-- Characterization of `IsSuperPoissonBracket 𝒜 B` in terms of parity additivity, graded
skew-symmetry, graded right Leibniz, and the cyclic graded Jacobi identity. -/
theorem isSuperPoissonBracket_iff {𝒜 : ZMod 2 → Submodule R A} {B : A →ₗ[R] A →ₗ[R] A} :
    IsSuperPoissonBracket 𝒜 B ↔
      (∀ (p q : ZMod 2) (a b : A), a ∈ 𝒜 p → b ∈ 𝒜 q → B a b ∈ 𝒜 (p + q)) ∧
      (∀ (p q : ZMod 2) (a b : A), a ∈ 𝒜 p → b ∈ 𝒜 q →
        B a b = -(koszulSign p q • B b a)) ∧
      (∀ (p q : ZMod 2) (a b : A), a ∈ 𝒜 p → b ∈ 𝒜 q → ∀ c : A,
        B a (b * c) = B a b * c + koszulSign p q • (b * B a c)) ∧
      (∀ (p q r : ZMod 2) (a b c : A), a ∈ 𝒜 p → b ∈ 𝒜 q → c ∈ 𝒜 r →
        koszulSign p r • B (B a b) c + koszulSign q p • B (B b c) a +
          koszulSign r q • B (B c a) b = 0) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨fun _ _ _ _ ha hb ↦ h1 ha hb, fun _ _ _ _ ha hb ↦ h2 ha hb,
      fun _ _ _ _ ha hb c ↦ h3 ha hb c, fun _ _ _ _ _ _ ha hb hc ↦ h4 ha hb hc⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨fun _ _ _ _ ha hb ↦ h1 _ _ _ _ ha hb, fun _ _ _ _ ha hb ↦ h2 _ _ _ _ ha hb,
      fun _ _ _ _ ha hb c ↦ h3 _ _ _ _ ha hb c, fun _ _ _ _ _ _ ha hb hc ↦ h4 _ _ _ _ _ _ ha hb hc⟩⟩

end SuperPoissonBracketDefs

section SuperPoissonBracketAPI

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable {𝒜 : ZMod 2 → Submodule R A} {B : A →ₗ[R] A →ₗ[R] A}

private lemma map_units_smul_right (B : A →ₗ[R] A →ₗ[R] A) (u : ℤˣ) (a b : A) :
    B a (u • b) = u • B a b := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mul_left (u : ℤˣ) (a b : A) : (u • a) * b = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_units_smul_right (u : ℤˣ) (a b : A) : a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- A super-Poisson bracket maps homogeneous elements of parities `p` and `q` into `𝒜 (p + q)`. -/
theorem IsSuperPoissonBracket.mem (hB : IsSuperPoissonBracket 𝒜 B)
    {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    B a b ∈ 𝒜 (p + q) :=
  hB.1 ha hb

/-- Graded skew-symmetry of a super-Poisson bracket on homogeneous elements. -/
theorem IsSuperPoissonBracket.skew (hB : IsSuperPoissonBracket 𝒜 B)
    {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    B a b = -(koszulSign p q • B b a) :=
  hB.2.1 ha hb

/-- Graded right Leibniz rule of a super-Poisson bracket on a homogeneous first argument `a ∈ 𝒜 p`
and homogeneous left factor `b ∈ 𝒜 q`. -/
theorem IsSuperPoissonBracket.leibniz_right (hB : IsSuperPoissonBracket 𝒜 B)
    {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (c : A) :
    B a (b * c) = B a b * c + koszulSign p q • (b * B a c) :=
  hB.2.2.1 ha hb c

/-- Graded cyclic Jacobi identity of a super-Poisson bracket on homogeneous elements. -/
theorem IsSuperPoissonBracket.jacobi (hB : IsSuperPoissonBracket 𝒜 B)
    {p q r : ZMod 2} {a b c : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (hc : c ∈ 𝒜 r) :
    koszulSign p r • B (B a b) c + koszulSign q p • B (B b c) a +
      koszulSign r q • B (B c a) b = 0 :=
  hB.2.2.2 ha hb hc

/-- For any homogeneous element `a ∈ 𝒜 p`, the Hamiltonian adjoint map `B a : A →ₗ[R] A` is a
superderivation of parity `p`. -/
theorem IsSuperPoissonBracket.hamiltonianSuperderivation (hB : IsSuperPoissonBracket 𝒜 B)
    {p : ZMod 2} {a : A} (ha : a ∈ 𝒜 p) :
    IsSuperderivation 𝒜 p (B a) := by
  rw [isSuperderivation_iff]
  refine ⟨LinearMap.isHomogeneous_def.mpr fun q b hb ↦ ?_, fun q b hb c ↦ ?_⟩
  · rw [add_comm q p]
    exact hB.mem ha hb
  · exact hB.leibniz_right ha hb c

/-- Graded left Leibniz rule of a super-Poisson bracket: for homogeneous `a ∈ 𝒜 p`, `b ∈ 𝒜 q`,
`c ∈ 𝒜 r`, `B (a * b) c = a * B b c + koszulSign q r • (B a c * b)`. -/
theorem IsSuperPoissonBracket.leibniz_left [SetLike.GradedMul 𝒜] (hB : IsSuperPoissonBracket 𝒜 B)
    {p q r : ZMod 2} {a b c : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (hc : c ∈ 𝒜 r) :
    B (a * b) c = a * B b c + koszulSign q r • (B a c * b) := by
  have hab : a * b ∈ 𝒜 (p + q) := SetLike.mul_mem_graded ha hb
  rw [hB.skew hab hc, hB.leibniz_right hc ha b, hB.skew hc ha, hB.skew hc hb]
  simp only [neg_mul, mul_neg, smul_neg, units_smul_mul_left, mul_units_smul_right, smul_add,
    smul_smul, neg_add_rev, neg_neg, koszulSign_add_left, koszulSign_comm r p,
    koszulSign_comm r q]
  have hs1 : koszulSign p r * koszulSign q r * koszulSign p r = koszulSign q r := by
    rw [mul_right_comm, koszulSign_mul_self, one_mul]
  have hs2 : koszulSign p r * koszulSign q r * (koszulSign p r * koszulSign q r) = 1 := by
    exact Int.units_mul_self _
  rw [hs1, hs2, one_smul]

/-- Unnormalized graded Jacobi identity:
`B (B a b) c + koszulSign p (q + r) • B (B b c) a + koszulSign r (p + q) • B (B c a) b = 0`. -/
theorem IsSuperPoissonBracket.jacobi_unnormalized (hB : IsSuperPoissonBracket 𝒜 B)
    {p q r : ZMod 2} {a b c : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (hc : c ∈ 𝒜 r) :
    B (B a b) c + koszulSign p (q + r) • B (B b c) a +
      koszulSign r (p + q) • B (B c a) b = 0 := by
  have h := congrArg (koszulSign p r • ·) (hB.jacobi ha hb hc)
  simp only [smul_add, smul_smul, smul_zero, koszulSign_mul_self, one_smul] at h
  have h1 : koszulSign p r * koszulSign q p = koszulSign p (q + r) := by
    rw [koszulSign_comm q p, mul_comm, ← koszulSign_add_right]
  have h2 : koszulSign p r * koszulSign r q = koszulSign r (p + q) := by
    rw [koszulSign_comm p r, ← koszulSign_add_right]
  rwa [h1, h2] at h

/-- Right-nested cyclic graded Jacobi identity:
`koszulSign p r • B a (B b c) + koszulSign q p • B b (B c a) +
koszulSign r q • B c (B a b) = 0`. -/
theorem IsSuperPoissonBracket.jacobi_right (hB : IsSuperPoissonBracket 𝒜 B)
    {p q r : ZMod 2} {a b c : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (hc : c ∈ 𝒜 r) :
    koszulSign p r • B a (B b c) + koszulSign q p • B b (B c a) +
      koszulSign r q • B c (B a b) = 0 := by
  have hterm : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄,
      x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
      koszulSign i k • B x (B y z) = -(koszulSign j i • B (B y z) x) := by
    intro i j k x y z hx hy hz
    rw [hB.skew hx (hB.mem hy hz), smul_neg, smul_smul, koszulSign_add_right,
      mul_left_comm, koszulSign_mul_self, mul_one, koszulSign_comm i j]
  rw [hterm ha hb hc, hterm hb hc ha, hterm hc ha hb]
  have h := hB.jacobi ha hb hc
  rw [← neg_add, ← neg_add, neg_eq_zero]
  simpa only [add_assoc, add_comm, add_left_comm] using h

/-- Adjoint derivation form of the graded Jacobi identity:
`B a (B b c) = B (B a b) c + koszulSign p q • B b (B a c)` for homogeneous `a ∈ 𝒜 p`, `b ∈ 𝒜 q`,
and arbitrary `c : A`. -/
theorem IsSuperPoissonBracket.jacobi_adjoint [DirectSum.Decomposition 𝒜]
    (hB : IsSuperPoissonBracket 𝒜 B)
    {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (c : A) :
    B a (B b c) = B (B a b) c + koszulSign p q • B b (B a c) := by
  have hhom : ∀ {r : ZMod 2} {z : A}, z ∈ 𝒜 r →
      B a (B b z) = B (B a b) z + koszulSign p q • B b (B a z) := by
    intro r z hz
    have h := congrArg (koszulSign p r • ·) (hB.jacobi_right ha hb hz)
    simp only [smul_add, smul_smul, smul_zero, koszulSign_mul_self, one_smul] at h
    have hca : B z a = -(koszulSign r p • B a z) := hB.skew hz ha
    have hcab : B z (B a b) = -(koszulSign r (p + q) • B (B a b) z) :=
      hB.skew hz (hB.mem ha hb)
    rw [hca, map_neg, map_units_smul_right, smul_neg, smul_smul, hcab, smul_neg, smul_smul] at h
    have hs1 : koszulSign p r * koszulSign q p * koszulSign r p = koszulSign p q := by
      rw [koszulSign_comm r p, koszulSign_comm q p, mul_right_comm, koszulSign_mul_self, one_mul]
    have hs2 : koszulSign p r * koszulSign r q * koszulSign r (p + q) = 1 := by
      rw [koszulSign_add_right, koszulSign_comm p r]
      exact Int.units_mul_self _
    rw [hs1, hs2, one_smul] at h
    have h' : B a (B b z) - (B (B a b) z + koszulSign p q • B b (B a z)) = 0 := by
      simpa only [sub_eq_add_neg, neg_add, add_assoc, add_comm, add_left_comm] using h
    exact sub_eq_zero.mp h'
  conv_lhs => rw [← proj_zero_add_proj_one 𝒜 c, map_add, map_add]
  conv_rhs => rw [← proj_zero_add_proj_one 𝒜 c, map_add, map_add, map_add, smul_add]
  rw [hhom (proj_mem 𝒜 0 c), hhom (proj_mem 𝒜 1 c)]
  abel

/-- Every super-Poisson bracket annihilates `1` in its right argument. -/
theorem IsSuperPoissonBracket.apply_one_right [DirectSum.Decomposition 𝒜] [SetLike.GradedOne 𝒜]
    (hB : IsSuperPoissonBracket 𝒜 B) (a : A) :
    B a 1 = 0 := by
  have hhom : ∀ {p : ZMod 2} {x : A}, x ∈ 𝒜 p → B x 1 = 0 :=
    fun hx ↦ (hB.hamiltonianSuperderivation hx).map_one
  rw [← proj_zero_add_proj_one 𝒜 a, map_add, LinearMap.add_apply,
    hhom (proj_mem 𝒜 0 a), hhom (proj_mem 𝒜 1 a), add_zero]

/-- Every super-Poisson bracket annihilates `1` in its left argument. -/
theorem IsSuperPoissonBracket.apply_one_left [DirectSum.Decomposition 𝒜] [SetLike.GradedOne 𝒜]
    (hB : IsSuperPoissonBracket 𝒜 B) (b : A) :
    B 1 b = 0 := by
  have hhom : ∀ {q : ZMod 2} {y : A}, y ∈ 𝒜 q → B 1 y = 0 := fun hy ↦ by
    rw [hB.skew (SetLike.one_mem_graded 𝒜) hy, koszulSign_zero_left, one_smul,
      hB.apply_one_right, neg_zero]
  rw [← proj_zero_add_proj_one 𝒜 b, map_add,
    hhom (proj_mem 𝒜 0 b), hhom (proj_mem 𝒜 1 b), add_zero]

/-- Every super-Poisson bracket annihilates scalars `algebraMap R A r` in its right argument. -/
theorem IsSuperPoissonBracket.apply_algebraMap_right [DirectSum.Decomposition 𝒜]
    [SetLike.GradedOne 𝒜] (hB : IsSuperPoissonBracket 𝒜 B)
    (a : A) (r : R) : B a (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hB.apply_one_right, smul_zero]

/-- Every super-Poisson bracket annihilates scalars `algebraMap R A r` in its left argument. -/
theorem IsSuperPoissonBracket.apply_algebraMap_left [DirectSum.Decomposition 𝒜]
    [SetLike.GradedOne 𝒜] (hB : IsSuperPoissonBracket 𝒜 B)
    (r : R) (b : A) : B (algebraMap R A r) b = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, hB.apply_one_left, smul_zero]

end SuperPoissonBracketAPI

/-! ### Canonical supercommutator super-Poisson bracket and matrix witness -/

section SupercommutatorBracket

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The canonical `R`-bilinear supercommutator bracket on an internally `ZMod 2`-graded
`R`-algebra `(A, 𝒜)`, defined on general elements by extending
`a, b ↦ supercommutator p q a b` from homogeneous components `a ∈ 𝒜 p`, `b ∈ 𝒜 q`. -/
def supercommutatorBracket (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] :
    A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun a b ↦ innerSuperderivation 𝒜 0 (proj 𝒜 0 a) b + innerSuperderivation 𝒜 1 (proj 𝒜 1 a) b)
    (fun a₁ a₂ b ↦ by
      simp only [map_add, innerSuperderivation_add, LinearMap.add_apply]
      abel)
    (fun r a b ↦ by
      simp only [map_smul, innerSuperderivation_smul, LinearMap.smul_apply, smul_add])
    (fun a b₁ b₂ ↦ by
      simp only [map_add]
      abel)
    (fun r a b ↦ by
      simp only [map_smul, smul_add])

/-- Pointwise evaluation of `supercommutatorBracket 𝒜 a b`. -/
@[grind =]
theorem supercommutatorBracket_apply (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (a b : A) :
    supercommutatorBracket 𝒜 a b =
      innerSuperderivation 𝒜 0 (proj 𝒜 0 a) b + innerSuperderivation 𝒜 1 (proj 𝒜 1 a) b := by
  rfl

/-- On a homogeneous first argument `a ∈ 𝒜 p`, `supercommutatorBracket 𝒜 a` coincides with
`innerSuperderivation 𝒜 p a`. -/
theorem supercommutatorBracket_eq_innerSuperderivation {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {a : A} (ha : a ∈ 𝒜 p) :
    supercommutatorBracket 𝒜 a = innerSuperderivation 𝒜 p a := by
  ext b
  rw [supercommutatorBracket_apply]
  rcases eq_zero_or_eq_one p with rfl | rfl
  · rw [proj_of_mem_same 𝒜 ha, proj_of_mem_ne 𝒜 ha (by decide), innerSuperderivation_zero,
      LinearMap.zero_apply, add_zero]
  · rw [proj_of_mem_ne 𝒜 ha (by decide), proj_of_mem_same 𝒜 ha, innerSuperderivation_zero,
      LinearMap.zero_apply, zero_add]

/-- On homogeneous elements `a ∈ 𝒜 p` and `b ∈ 𝒜 q`, `supercommutatorBracket 𝒜 a b` equals
`supercommutator p q a b`. -/
theorem supercommutatorBracket_of_mem {𝒜 : ZMod 2 → Submodule R A} [DirectSum.Decomposition 𝒜]
    {p q : ZMod 2} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    supercommutatorBracket 𝒜 a b = supercommutator p q a b := by
  rw [supercommutatorBracket_eq_innerSuperderivation ha,
    innerSuperderivation_apply_of_mem 𝒜 p a hb]

/-- On any internally `ZMod 2`-graded `R`-algebra `(A, 𝒜)`, the canonical supercommutator bracket
`supercommutatorBracket 𝒜` is a super-Poisson bracket. -/
theorem isSuperPoissonBracket_supercommutatorBracket (𝒜 : ZMod 2 → Submodule R A)
    [GradedAlgebra 𝒜] :
    IsSuperPoissonBracket 𝒜 (supercommutatorBracket 𝒜) := by
  rw [isSuperPoissonBracket_iff]
  refine ⟨fun p q a b ha hb ↦ ?_, fun p q a b ha hb ↦ ?_, fun p q a b ha hb c ↦ ?_,
    fun p q r a b c ha hb hc ↦ ?_⟩
  · rw [supercommutatorBracket_of_mem ha hb]
    exact supercommutator_mem ha hb
  · rw [supercommutatorBracket_of_mem ha hb, supercommutatorBracket_of_mem hb ha]
    exact supercommutator_skew p q a b
  · rw [supercommutatorBracket_eq_innerSuperderivation ha]
    exact (isSuperderivation_innerSuperderivation ha).leibniz hb c
  · have hswap : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄,
        x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
        koszulSign i k • supercommutatorBracket 𝒜 (supercommutatorBracket 𝒜 x y) z =
          -(koszulSign k j • supercommutator k (i + j) z (supercommutator i j x y)) := by
      intro i j k x y z hx hy hz
      have hxy : supercommutator i j x y ∈ 𝒜 (i + j) := supercommutator_mem hx hy
      rw [supercommutatorBracket_of_mem hx hy, supercommutatorBracket_of_mem hxy hz,
        supercommutator_skew (i + j) k, smul_neg, smul_smul, koszulSign_add_left,
        ← mul_assoc, koszulSign_mul_self, one_mul, koszulSign_comm j k]
    rw [hswap ha hb hc, hswap hb hc ha, hswap hc ha hb]
    rw [← neg_add, ← neg_add, neg_eq_zero]
    simpa only [add_assoc, add_comm, add_left_comm] using supercommutator_jacobi p q r a b c

/-- Nontrivial witness: on `Matrix (Fin 2) (Fin 2) ℤ` equipped with `checkerboardGrading ℤ`,
`supercommutatorBracket (checkerboardGrading ℤ)` is a super-Poisson bracket with a nonzero odd-odd
bracket value. -/
theorem supercommutatorBracket_checkerboard_int_nontrivial :
    IsSuperPoissonBracket (checkerboardGrading ℤ)
      (supercommutatorBracket (checkerboardGrading ℤ)) ∧
    ∃ (a b : Matrix (Fin 2) (Fin 2) ℤ),
      a ∈ checkerboardGrading ℤ 1 ∧ b ∈ checkerboardGrading ℤ 1 ∧
        supercommutatorBracket (checkerboardGrading ℤ) a b ≠ 0 := by
  refine ⟨isSuperPoissonBracket_supercommutatorBracket (checkerboardGrading ℤ), ?_⟩
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hE01 : E01 ∈ checkerboardGrading ℤ 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [E01] at hij ⊢
  have hE10 : E10 ∈ checkerboardGrading ℤ 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [E10] at hij ⊢
  refine ⟨E01, E10, hE01, hE10, fun hzero ↦ ?_⟩
  rw [supercommutatorBracket_of_mem hE01 hE10, supercommutator_one_one] at hzero
  have h00 := congr_fun (congr_fun hzero 0) 0
  simp [E01, E10, Matrix.mul_apply] at h00

end SupercommutatorBracket

end PaperLib.Superalgebra

/-! ### Odd phase-space right differentiation on `ExteriorAlgebra R M` -/

namespace PaperLib.ExteriorAlgebra

open _root_.Superalgebra

section RightOddDeriv

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma contractRight_eq_involute_contractLeft (φ : Module.Dual R M)
    (x : _root_.ExteriorAlgebra R M) :
    CliffordAlgebra.contractRight x φ =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm R M))
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.contractRight_algebraMap, CliffordAlgebra.contractLeft_algebraMap,
      map_zero]
  | add x y ihx ihy =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, ihx, ihy]
  | ι_mul x m ih =>
    rw [CliffordAlgebra.contractRight_ι_mul, CliffordAlgebra.contractLeft_ι_mul, map_sub,
      map_smul, map_mul, CliffordAlgebra.involute_ι, neg_mul, sub_neg_eq_add, add_comm, ih]

/-- On a homogeneous element `x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p` of
`ExteriorAlgebra R M`, right interior contraction relates to left interior contraction via
`contractRight x φ = -(koszulSign 1 p • contractLeft φ x)`. -/
theorem contractRight_eq_neg_koszul_contractLeft (φ : Module.Dual R M) {p : ZMod 2}
    {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p) :
    CliffordAlgebra.contractRight x φ =
      -(koszulSign 1 p •
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ x) := by
  rw [contractRight_eq_involute_contractLeft,
    CliffordAlgebra.involute_eq_uzpow_smul_of_mem_evenOdd
      (CliffordAlgebra.contractLeft_mem_evenOdd φ hx)]
  rcases eq_zero_or_eq_one p with rfl | rfl
  · simp [koszulSign_zero_right]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11, koszulSign_one_one]

/-- The odd phase-space right derivative `F ↦ F ←∂_φ` on `ExteriorAlgebra R M`, defined as
`-((CliffordAlgebra.contractRight (Q := (0 : QuadraticForm R M))).flip φ)` so that
`rightOddDeriv φ (ι R m) = -algebraMap R _ (φ m)` and
`rightOddDeriv φ x = koszulSign 1 p • contractLeft φ x` for homogeneous `x ∈ evenOdd 0 p`. -/
def rightOddDeriv (φ : Module.Dual R M) :
    _root_.ExteriorAlgebra R M →ₗ[R] _root_.ExteriorAlgebra R M :=
  -((CliffordAlgebra.contractRight (Q := (0 : QuadraticForm R M))).flip φ)

/-- Pointwise evaluation of `rightOddDeriv φ x` as `-CliffordAlgebra.contractRight x φ`. -/
@[grind =]
theorem rightOddDeriv_apply (φ : Module.Dual R M) (x : _root_.ExteriorAlgebra R M) :
    rightOddDeriv φ x = -CliffordAlgebra.contractRight x φ := by
  rfl

/-- On a linear generator `ι R m`, the odd phase-space right derivative yields
`-algebraMap R (ExteriorAlgebra R M) (φ m)`. -/
@[simp, grind =]
theorem rightOddDeriv_ι (φ : Module.Dual R M) (m : M) :
    rightOddDeriv φ (_root_.ExteriorAlgebra.ι R m) =
      -algebraMap R (_root_.ExteriorAlgebra R M) (φ m) := by
  rw [rightOddDeriv_apply]
  exact congrArg Neg.neg (CliffordAlgebra.contractRight_ι (0 : QuadraticForm R M) φ m)

/-- The odd phase-space right derivative annihilates every scalar `algebraMap R _ r`. -/
@[simp, grind =]
theorem rightOddDeriv_algebraMap (φ : Module.Dual R M) (r : R) :
    rightOddDeriv φ (algebraMap R (_root_.ExteriorAlgebra R M) r) = 0 := by
  rw [rightOddDeriv_apply, CliffordAlgebra.contractRight_algebraMap, neg_zero]

/-- The odd phase-space right derivative annihilates `1`. -/
@[simp, grind =]
theorem rightOddDeriv_one (φ : Module.Dual R M) :
    rightOddDeriv φ (1 : _root_.ExteriorAlgebra R M) = 0 := by
  rw [rightOddDeriv_apply, CliffordAlgebra.contractRight_one, neg_zero]

/-- On a homogeneous element `x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p`, the right
derivative equals `koszulSign 1 p • contractLeft φ x`. -/
theorem rightOddDeriv_eq_koszul_contractLeft (φ : Module.Dual R M) {p : ZMod 2}
    {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p) :
    rightOddDeriv φ x =
      koszulSign 1 p •
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ x := by
  rw [rightOddDeriv_apply, contractRight_eq_neg_koszul_contractLeft φ hx, neg_neg]

/-- Inverse Koszul sign relation expressing left interior contraction on a homogeneous element
`x ∈ evenOdd 0 p` in terms of `rightOddDeriv`:
`contractLeft φ x = koszulSign 1 p • rightOddDeriv φ x`. -/
theorem contractLeft_eq_koszul_rightOddDeriv (φ : Module.Dual R M) {p : ZMod 2}
    {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ x =
      koszulSign 1 p • rightOddDeriv φ x := by
  rw [rightOddDeriv_eq_koszul_contractLeft φ hx, smul_smul, koszulSign_mul_self,
    one_smul]

/-- Right graded Leibniz rule for `rightOddDeriv φ`: for any `a : ExteriorAlgebra R M` and
homogeneous right factor `b ∈ evenOdd 0 q`,
`rightOddDeriv φ (a * b) = a * rightOddDeriv φ b + koszulSign 1 q • (rightOddDeriv φ a * b)`. -/
theorem rightOddDeriv_mul (φ : Module.Dual R M) (a : _root_.ExteriorAlgebra R M) {q : ZMod 2}
    {b : _root_.ExteriorAlgebra R M}
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) q) :
    rightOddDeriv φ (a * b) =
      a * rightOddDeriv φ b + koszulSign 1 q • (rightOddDeriv φ a * b) := by
  have hhom : ∀ {p : ZMod 2} {x : _root_.ExteriorAlgebra R M},
      x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p →
      rightOddDeriv φ (x * b) =
        x * rightOddDeriv φ b + koszulSign 1 q • (rightOddDeriv φ x * b) := by
    intro p x hx
    have hxb : x * b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (p + q) :=
      SetLike.mul_mem_graded hx hb
    rw [rightOddDeriv_eq_koszul_contractLeft φ hxb,
      rightOddDeriv_eq_koszul_contractLeft φ hx,
      rightOddDeriv_eq_koszul_contractLeft φ hb,
      CliffordAlgebra.contractLeft_mul,
      CliffordAlgebra.involute_eq_uzpow_smul_of_mem_evenOdd hx,
      smul_add, koszulSign_add_right]
    rcases eq_zero_or_eq_one p with rfl | rfl <;>
      rcases eq_zero_or_eq_one q with rfl | rfl <;>
      simp [add_comm]
  rw [← proj_zero_add_proj_one (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) a,
    add_mul, map_add, add_mul, map_add, add_mul, smul_add,
    hhom (proj_mem _ 0 a), hhom (proj_mem _ 1 a)]
  abel

/-- `rightOddDeriv φ` shifts `ZMod 2`-parity by `1`, mapping `evenOdd 0 p` into
`evenOdd 0 (p + 1)`. -/
theorem rightOddDeriv_mem_evenOdd (φ : Module.Dual R M) {p : ZMod 2}
    {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p) :
    rightOddDeriv φ x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (p + 1) := by
  rw [rightOddDeriv_eq_koszul_contractLeft φ hx, koszulSign_smul_eq_ite]
  split_ifs
  · exact neg_mem (CliffordAlgebra.contractLeft_mem_evenOdd φ hx)
  · exact CliffordAlgebra.contractLeft_mem_evenOdd φ hx

/-- Square-zero law for the odd phase-space right derivative:
`rightOddDeriv φ (rightOddDeriv φ x) = 0`. -/
@[simp, grind =]
theorem rightOddDeriv_rightOddDeriv (φ : Module.Dual R M) (x : _root_.ExteriorAlgebra R M) :
    rightOddDeriv φ (rightOddDeriv φ x) = 0 := by
  rw [rightOddDeriv_apply, rightOddDeriv_apply, map_neg, LinearMap.neg_apply,
    CliffordAlgebra.contractRight_contractRight, neg_zero, neg_zero]

/-- Two odd phase-space right derivatives anticommute:
`rightOddDeriv φ (rightOddDeriv ψ x) = -rightOddDeriv ψ (rightOddDeriv φ x)`. -/
theorem rightOddDeriv_comm (φ ψ : Module.Dual R M) (x : _root_.ExteriorAlgebra R M) :
    rightOddDeriv φ (rightOddDeriv ψ x) = -rightOddDeriv ψ (rightOddDeriv φ x) := by
  rw [rightOddDeriv_apply, rightOddDeriv_apply, map_neg, LinearMap.neg_apply, neg_neg,
    rightOddDeriv_apply, rightOddDeriv_apply, map_neg, LinearMap.neg_apply, neg_neg,
    CliffordAlgebra.contractRight_comm]

/-- Left interior contraction and the odd phase-space right derivative commute:
`rightOddDeriv φ (contractLeft ψ x) = contractLeft ψ (rightOddDeriv φ x)`. -/
theorem rightOddDeriv_contractLeft_comm (φ ψ : Module.Dual R M) (x : _root_.ExteriorAlgebra R M) :
    rightOddDeriv φ (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) ψ x) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) ψ (rightOddDeriv φ x) := by
  rw [rightOddDeriv_apply, rightOddDeriv_apply, map_neg,
    CliffordAlgebra.contractRight_contractLeft]

/-- Nontrivial separating witness: on `ExteriorAlgebra ℤ (Fin 2 → ℤ)`, `rightOddDeriv` and
`CliffordAlgebra.contractLeft` differ on an odd generator (taking values `-1` and `1`
respectively) while agreeing on an even product of two generators. -/
theorem rightOddDeriv_ne_contractLeft_int :
    let φ0 : Module.Dual ℤ (Fin 2 → ℤ) := LinearMap.proj 0
    let e0 : Fin 2 → ℤ := ![1, 0]
    let e1 : Fin 2 → ℤ := ![0, 1]
    rightOddDeriv φ0 (_root_.ExteriorAlgebra.ι ℤ e0) ≠
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℤ (Fin 2 → ℤ))) φ0
        (_root_.ExteriorAlgebra.ι ℤ e0) ∧
    rightOddDeriv φ0 (_root_.ExteriorAlgebra.ι ℤ e0 * _root_.ExteriorAlgebra.ι ℤ e1) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℤ (Fin 2 → ℤ))) φ0
        (_root_.ExteriorAlgebra.ι ℤ e0 * _root_.ExteriorAlgebra.ι ℤ e1) := by
  intro φ0 e0 e1
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hφ : φ0 e0 = 1 := rfl
    rw [rightOddDeriv_ι, CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℤ (Fin 2 → ℤ)),
      hφ, map_one] at h
    have haug := congrArg (exteriorAugmentation ℤ (Fin 2 → ℤ)) h
    rw [map_neg, map_one] at haug
    norm_num at haug
  · have hmem : _root_.ExteriorAlgebra.ι ℤ e0 * _root_.ExteriorAlgebra.ι ℤ e1 ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℤ (Fin 2 → ℤ)) 0 :=
      odd_mul_odd_mem_zero (CliffordAlgebra.ι_mem_evenOdd_one _ e0)
        (CliffordAlgebra.ι_mem_evenOdd_one _ e1)
    rw [rightOddDeriv_eq_koszul_contractLeft φ0 hmem, koszulSign_zero_right, one_smul]

end RightOddDeriv

end PaperLib.ExteriorAlgebra
