module

public import PaperLib.GroupTheory.Finite.SurfaceStateSum
public import TauCeti.Algebra.Algebra.Frobenius.Basic

/-!
# Turaev--Turner Extended Frobenius Algebras and the Semisimple 2D Verlinde Formula

This module formalizes Turaev--Turner extended Frobenius algebras over a commutative ring $K$ — the
algebraic classifying structures of unoriented 2-dimensional topological quantum field theories with
an involution and cross-cap (Möbius) element — together with their Euler handle elements, oriented
and unoriented closed-surface partition functions, rescaled binary and finite products, split
semisimple extended Frobenius algebras $K^S$, Turaev's untwisted 2D Verlinde formula, and its bridge
to the untwisted Dijkgraaf--Witten partition function of closed orientable surfaces.

## Main definitions

- `PaperLib.ExtendedFrobeniusAlgebra`: Turaev--Turner extended Frobenius algebra over a commutative
  ring $K$ with `counit`, finite dual basis `(leftBasis, rightBasis)`, `involution`, and `mobius`
  element satisfying $\phi(\theta x) = \theta x$ and $\sum_i \phi(e_i) f_i = \theta^2$.
- `PaperLib.ExtendedFrobeniusAlgebra.handleElem`,
  `PaperLib.ExtendedFrobeniusAlgebra.orientedSurfacePartition`,
  `PaperLib.ExtendedFrobeniusAlgebra.unorientedSurfacePartition`: Euler handle element and oriented
  and unoriented closed-surface partition functions.
- `PaperLib.ExtendedFrobeniusAlgebra.self`, `PaperLib.ExtendedFrobeniusAlgebra.selfNeg`,
  `PaperLib.ExtendedFrobeniusAlgebra.reindex`, `PaperLib.ExtendedFrobeniusAlgebra.prod`,
  `PaperLib.ExtendedFrobeniusAlgebra.pi`: rank-$1$ ground-ring extended Frobenius algebras,
  dual-basis reindexing, and binary and finite $S$-indexed rescaled products with square-root
  weights $\mu \in K^\times$.
- `PaperLib.ExtendedFrobeniusAlgebra.semisimple`,
  `PaperLib.ExtendedFrobeniusAlgebra.verlindeHandlePow`,
  `PaperLib.ExtendedFrobeniusAlgebra.verlindePartition`,
  `PaperLib.ExtendedFrobeniusAlgebra.unorientedVerlindePartition`,
  `PaperLib.ExtendedFrobeniusAlgebra.dijkgraafWittenWeights`: split semisimple extended Frobenius
  algebra $K^S$, oriented and unoriented Verlinde sums, and Dijkgraaf--Witten weights.

## Main results

- `PaperLib.ExtendedFrobeniusAlgebra.handleElem_mul_mobius`,
  `PaperLib.ExtendedFrobeniusAlgebra.sum_involution_mul_leftBasis_mul_rightBasis`,
  `PaperLib.ExtendedFrobeniusAlgebra.unorientedSurfacePartition_succ_right`: Dyck's relation
  $w\theta = \theta^3$, twisted copairing law $\sum_i \phi(x e_i) f_i = \theta^2 x$, and reduction
  $Z_E(N_{g, k + 1}) = \varepsilon(\theta^{2g + k + 1})$.
- `PaperLib.ExtendedFrobeniusAlgebra.isFrobeniusFunctional_counit`,
  `PaperLib.ExtendedFrobeniusAlgebra.isSymmetricFrobeniusFunctional_counit`: bridges to `TauCeti`'s
  `LinearMap.IsFrobeniusFunctional` and `LinearMap.IsSymmetricFrobeniusFunctional`.
- `PaperLib.ExtendedFrobeniusAlgebra.exists_nontrivial_extendedFrobeniusAlgebra`,
  `PaperLib.ExtendedFrobeniusAlgebra.not_exists_extendedFrobeniusAlgebra_counit_zero`:
  `[Nontrivial]` witnesses and non-vanishing of the counit.
- `PaperLib.ExtendedFrobeniusAlgebra.orientedSurfacePartition_prod`,
  `PaperLib.ExtendedFrobeniusAlgebra.unorientedSurfacePartition_prod`,
  `PaperLib.ExtendedFrobeniusAlgebra.orientedSurfacePartition_pi`,
  `PaperLib.ExtendedFrobeniusAlgebra.unorientedSurfacePartition_pi`: surface partition functions of
  rescaled products.
- `PaperLib.ExtendedFrobeniusAlgebra.semisimple_eq_reindex_pi`,
  `PaperLib.ExtendedFrobeniusAlgebra.orientedSurfacePartition_semisimple`,
  `PaperLib.ExtendedFrobeniusAlgebra.unorientedSurfacePartition_semisimple`,
  `PaperLib.ExtendedFrobeniusAlgebra.unorientedVerlindePartition_eq`,
  `PaperLib.ExtendedFrobeniusAlgebra.verlindePartition_eq`,
  `PaperLib.ExtendedFrobeniusAlgebra.verlindePartition_sq_eq`,
  `PaperLib.ExtendedFrobeniusAlgebra.verlindePartition_dijkgraafWittenWeights_eq`: 2D Verlinde
  formula and bridge to `PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition`.

## References

- V. Turaev and P. Turner, *Unoriented topological quantum field theory and link homology*,
  Algebr. Geom. Topol. 6 (2006), 1069--1093, DOI: 10.2140/agt.2006.6.1069.
- J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, Cambridge University
  Press (2003), ISBN 0-521-83267-5, DOI: 10.1017/cbo9780511615443.
- V. Turaev, *Homotopy Quantum Field Theory*, EMS Tracts in Mathematics 10, European Mathematical
  Society (2010), DOI: 10.4171/086.
- R. Dijkgraaf and E. Witten, *Topological gauge theories and group cohomology*,
  Comm. Math. Phys. 129 (1990), 393--429, DOI: 10.1007/bf02096988.
* Gabriel Wong, *Edge modes, extended TQFT, and measurement based quantum computation*,
  arXiv:2312.00605 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

universe u v

/-- A **Turaev--Turner extended Frobenius algebra** over a commutative ring $K$ on a commutative
$K$-algebra $A$ with finite dual-basis index type $\iota$: a Frobenius linear form `counit` with
dual basis `(leftBasis, rightBasis)`, a $K$-algebra involution `involution` preserving `counit`, and
a Möbius (cross-cap) element `mobius` satisfying $\phi(\theta x) = \theta x$ and the Klein-bottle
identity $\sum_i \phi(e_i) f_i = \theta^2$. -/
@[ext]
structure ExtendedFrobeniusAlgebra (K A ι : Type*) [CommRing K] [CommRing A] [Algebra K A]
    [Fintype ι] where
  /-- The Frobenius counit (trace) linear functional $\varepsilon : A \to_K K$. -/
  counit : A →ₗ[K] K
  /-- Left dual-basis family $(e_i)_{i \in \iota}$ for the Frobenius pairing. -/
  leftBasis : ι → A
  /-- Right dual-basis family $(f_i)_{i \in \iota}$ for the Frobenius pairing. -/
  rightBasis : ι → A
  /-- Involutive $K$-algebra automorphism $\phi : A \to_K A$ encoding orientation reversal. -/
  involution : A →ₐ[K] A
  /-- The Möbius (cross-cap) element $\theta \in A$. -/
  mobius : A
  /-- Dual-basis completeness identity $\sum_{i \in \iota} \varepsilon(a e_i) f_i = a$. -/
  dual_basis : ∀ a : A, ∑ i : ι, counit (a * leftBasis i) • rightBasis i = a
  /-- The orientation-reversal algebra endomorphism $\phi$ is an involution. -/
  involution_involutive : ∀ x : A, involution (involution x) = x
  /-- The Frobenius counit $\varepsilon$ is invariant under the involution $\phi$. -/
  counit_involution : ∀ x : A, counit (involution x) = counit x
  /-- Orientation-reversal invariance on multiples of $\theta$: $\phi(\theta x) = \theta x$. -/
  involution_mobius_mul : ∀ x : A, involution (mobius * x) = mobius * x
  /-- Turaev--Turner Klein-bottle axiom $\sum_{i \in \iota} \phi(e_i) f_i = \theta^2$. -/
  mobius_sq : ∑ i : ι, involution (leftBasis i) * rightBasis i = mobius ^ 2

namespace ExtendedFrobeniusAlgebra

section Basic

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι]

/-- The **Euler handle element** $w = \sum_{i \in \iota} e_i f_i \in A$ of an extended Frobenius
algebra $E$. -/
def handleElem (E : ExtendedFrobeniusAlgebra K A ι) : A :=
  ∑ i : ι, E.leftBasis i * E.rightBasis i

/-- Defining formula for `ExtendedFrobeniusAlgebra.handleElem`. -/
theorem handleElem_def (E : ExtendedFrobeniusAlgebra K A ι) :
    E.handleElem = ∑ i : ι, E.leftBasis i * E.rightBasis i := by
  rfl

/-- The Möbius element $\theta$ is fixed by the involution $\phi$. -/
@[simp, grind =]
theorem involution_mobius (E : ExtendedFrobeniusAlgebra K A ι) :
    E.involution E.mobius = E.mobius := by
  simpa using E.involution_mobius_mul 1

/-- Multiplication by the Möbius element absorbs the involution: $\phi(x)\theta = x\theta$. -/
@[simp, grind =]
theorem involution_mul_mobius (E : ExtendedFrobeniusAlgebra K A ι) (x : A) :
    E.involution x * E.mobius = x * E.mobius := by
  calc
    E.involution x * E.mobius = E.involution x * E.involution E.mobius := by
      rw [E.involution_mobius]
    _ = E.involution (x * E.mobius) := (map_mul E.involution x E.mobius).symm
    _ = E.involution (E.mobius * x) := by rw [mul_comm]
    _ = E.mobius * x := E.involution_mobius_mul x
    _ = x * E.mobius := mul_comm _ _

/-- Left multiplication by the Möbius element absorbs the involution: $\theta\phi(x) = \theta x$. -/
@[simp, grind =]
theorem mobius_mul_involution (E : ExtendedFrobeniusAlgebra K A ι) (x : A) :
    E.mobius * E.involution x = E.mobius * x := by
  simpa [mul_comm] using E.involution_mul_mobius x

/-- Twisted copairing identity $\sum_{i \in \iota} \phi(x e_i) f_i = \theta^2 x$. -/
theorem sum_involution_mul_leftBasis_mul_rightBasis (E : ExtendedFrobeniusAlgebra K A ι)
    (x : A) :
    ∑ i : ι, E.involution (x * E.leftBasis i) * E.rightBasis i = E.mobius ^ 2 * x := by
  simp_rw [map_mul, mul_assoc, ← Finset.mul_sum, E.mobius_sq, sq, ← mul_assoc,
    E.involution_mul_mobius]
  ring

/-- **Dyck's relation** in an extended Frobenius algebra: $w \theta = \theta^3$. -/
theorem handleElem_mul_mobius (E : ExtendedFrobeniusAlgebra K A ι) :
    E.handleElem * E.mobius = E.mobius ^ 3 := by
  calc
    E.handleElem * E.mobius = (∑ i : ι, E.leftBasis i * E.rightBasis i) * E.mobius := by
      rw [handleElem_def]
    _ = ∑ i : ι, (E.leftBasis i * E.mobius) * E.rightBasis i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ = ∑ i : ι, (E.involution (E.leftBasis i) * E.mobius) * E.rightBasis i := by
      simp_rw [E.involution_mul_mobius]
    _ = (∑ i : ι, E.involution (E.leftBasis i) * E.rightBasis i) * E.mobius := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ = E.mobius ^ 2 * E.mobius := by rw [E.mobius_sq]
    _ = E.mobius ^ 3 := by ring

/-- Topological classification identity $w^g \theta^{k + 1} = \theta^{2g + k + 1}$ for surfaces
with at least one cross-cap. -/
theorem handleElem_pow_mul_mobius_succ (E : ExtendedFrobeniusAlgebra K A ι) (g k : ℕ) :
    E.handleElem ^ g * E.mobius ^ (k + 1) = E.mobius ^ (2 * g + (k + 1)) := by
  induction g with
  | zero => simp
  | succ g ih =>
    calc
      E.handleElem ^ (g + 1) * E.mobius ^ (k + 1) =
          E.handleElem * (E.handleElem ^ g * E.mobius ^ (k + 1)) := by
        rw [pow_succ', mul_assoc]
      _ = E.handleElem * E.mobius ^ (2 * g + (k + 1)) := by rw [ih]
      _ = (E.handleElem * E.mobius) * E.mobius ^ (2 * g + k) := by
        rw [← add_assoc, pow_succ', mul_assoc]
      _ = E.mobius ^ 3 * E.mobius ^ (2 * g + k) := by rw [E.handleElem_mul_mobius]
      _ = E.mobius ^ (2 * (g + 1) + (k + 1)) := by
        rw [← pow_add]
        congr 1
        ring

/-- The Euler handle element $w$ is fixed by the orientation-reversal involution $\phi$. -/
@[simp, grind =]
theorem involution_handleElem (E : ExtendedFrobeniusAlgebra K A ι) :
    E.involution E.handleElem = E.handleElem := by
  calc
    E.involution E.handleElem =
        ∑ j : ι, E.involution (E.leftBasis j) * E.involution (E.rightBasis j) := by
      simp [handleElem_def]
    _ = ∑ j : ι,
          (∑ i : ι, E.counit (E.involution (E.leftBasis j) * E.leftBasis i) •
            E.rightBasis i) * E.involution (E.rightBasis j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [E.dual_basis]
    _ = ∑ i : ι,
          (∑ j : ι, E.counit (E.involution (E.leftBasis j) * E.leftBasis i) •
            E.involution (E.rightBasis j)) * E.rightBasis i := by
      simp_rw [Finset.sum_mul, smul_mul_assoc, mul_comm (E.rightBasis _) (E.involution _)]
      exact Finset.sum_comm
    _ = ∑ i : ι, E.leftBasis i * E.rightBasis i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hterm : ∀ j : ι,
          E.counit (E.involution (E.leftBasis j) * E.leftBasis i) =
            E.counit (E.involution (E.leftBasis i) * E.leftBasis j) := fun j ↦ by
        rw [← E.counit_involution (E.involution (E.leftBasis i) * E.leftBasis j),
          map_mul E.involution, E.involution_involutive, mul_comm]
      simp_rw [hterm]
      have hsum :
          ∑ j : ι, E.counit (E.involution (E.leftBasis i) * E.leftBasis j) •
              E.involution (E.rightBasis j) =
            E.involution (∑ j : ι, E.counit (E.involution (E.leftBasis i) * E.leftBasis j) •
              E.rightBasis j) := by
        simp [map_sum, map_smul]
      rw [hsum, E.dual_basis, E.involution_involutive]
    _ = E.handleElem := rfl

/-- Oriented closed genus-$g$ surface partition function
$Z_E(\Sigma_g) = \varepsilon(w^g) \in K$. -/
def orientedSurfacePartition (E : ExtendedFrobeniusAlgebra K A ι) (g : ℕ) : K :=
  E.counit (E.handleElem ^ g)

/-- Evaluation formula for `ExtendedFrobeniusAlgebra.orientedSurfacePartition`. -/
@[simp, grind =]
theorem orientedSurfacePartition_apply (E : ExtendedFrobeniusAlgebra K A ι) (g : ℕ) :
    E.orientedSurfacePartition g = E.counit (E.handleElem ^ g) := by
  rfl

/-- Unoriented closed surface partition function
$Z_E(N_{g, k}) = \varepsilon(w^g \theta^k) \in K$ with $g$ handles and $k$ cross-caps. -/
def unorientedSurfacePartition (E : ExtendedFrobeniusAlgebra K A ι) (g k : ℕ) : K :=
  E.counit (E.handleElem ^ g * E.mobius ^ k)

/-- Evaluation formula for `ExtendedFrobeniusAlgebra.unorientedSurfacePartition`. -/
@[simp, grind =]
theorem unorientedSurfacePartition_apply (E : ExtendedFrobeniusAlgebra K A ι) (g k : ℕ) :
    E.unorientedSurfacePartition g k = E.counit (E.handleElem ^ g * E.mobius ^ k) := by
  rfl

/-- With zero cross-caps ($k = 0$), `unorientedSurfacePartition` reduces to
`orientedSurfacePartition`. -/
@[grind =]
theorem unorientedSurfacePartition_zero_right (E : ExtendedFrobeniusAlgebra K A ι) (g : ℕ) :
    E.unorientedSurfacePartition g 0 = E.orientedSurfacePartition g := by
  simp

/-- Reduction of the unoriented $(g, k + 1)$-surface partition function via Dyck's relation:
$Z_E(N_{g, k + 1}) = \varepsilon(\theta^{2g + k + 1})$. -/
theorem unorientedSurfacePartition_succ_right (E : ExtendedFrobeniusAlgebra K A ι) (g k : ℕ) :
    E.unorientedSurfacePartition g (k + 1) = E.counit (E.mobius ^ (2 * g + (k + 1))) := by
  rw [unorientedSurfacePartition_apply, E.handleElem_pow_mul_mobius_succ]

/-- The counit of an `ExtendedFrobeniusAlgebra` is a nondegenerate Frobenius functional in the sense
of `LinearMap.IsFrobeniusFunctional`. -/
theorem isFrobeniusFunctional_counit (E : ExtendedFrobeniusAlgebra K A ι) :
    E.counit.IsFrobeniusFunctional :=
  LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun a ha ↦ by
      rw [← E.dual_basis a]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [ha (E.leftBasis i), zero_smul],
     fun b hb ↦ by
      rw [← E.dual_basis b]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_comm, hb (E.leftBasis i), zero_smul]⟩

/-- Because $A$ is commutative, the counit of an `ExtendedFrobeniusAlgebra` is a symmetric Frobenius
functional (`LinearMap.IsSymmetricFrobeniusFunctional`). -/
theorem isSymmetricFrobeniusFunctional_counit (E : ExtendedFrobeniusAlgebra K A ι) :
    E.counit.IsSymmetricFrobeniusFunctional :=
  ⟨E.isFrobeniusFunctional_counit, fun a b ↦ congrArg E.counit (mul_comm a b)⟩

/-- No extended Frobenius algebra over a `[Nontrivial]` algebra $A$ can have zero counit. -/
theorem not_exists_extendedFrobeniusAlgebra_counit_zero [Nontrivial A] :
    ¬ ∃ E : ExtendedFrobeniusAlgebra K A ι, E.counit = 0 := by
  rintro ⟨E, hzero⟩
  have hdb := E.dual_basis 1
  rw [hzero] at hdb
  have h10 : (1 : A) = 0 := by simpa using hdb.symm
  exact one_ne_zero h10

end Basic

section SelfReindex

/-- Canonical rank-$1$ extended Frobenius algebra structure on the ground commutative ring $K$ with
identity counit, unit dual basis indexed by `Fin 1`, identity involution, and unit Möbius
element $\theta = 1$. -/
def self (K : Type*) [CommRing K] : ExtendedFrobeniusAlgebra K K (Fin 1) where
  counit := LinearMap.id
  leftBasis _ := 1
  rightBasis _ := 1
  involution := AlgHom.id K K
  mobius := 1
  dual_basis a := by simp
  involution_involutive _ := rfl
  counit_involution _ := rfl
  involution_mobius_mul _ := rfl
  mobius_sq := by simp

/-- The counit of `ExtendedFrobeniusAlgebra.self` is the identity linear map. -/
@[simp, grind =]
theorem counit_self (K : Type*) [CommRing K] : (self K).counit = LinearMap.id := by
  rfl

/-- Every left basis vector of `ExtendedFrobeniusAlgebra.self` equals $1$. -/
@[simp, grind =]
theorem leftBasis_self (K : Type*) [CommRing K] (i : Fin 1) : (self K).leftBasis i = 1 := by
  rfl

/-- Every right basis vector of `ExtendedFrobeniusAlgebra.self` equals $1$. -/
@[simp, grind =]
theorem rightBasis_self (K : Type*) [CommRing K] (i : Fin 1) : (self K).rightBasis i = 1 := by
  rfl

/-- The involution of `ExtendedFrobeniusAlgebra.self` is the identity algebra homomorphism. -/
@[simp, grind =]
theorem involution_self (K : Type*) [CommRing K] : (self K).involution = AlgHom.id K K := by
  rfl

/-- The Möbius element of `ExtendedFrobeniusAlgebra.self` equals $1$. -/
@[simp, grind =]
theorem mobius_self (K : Type*) [CommRing K] : (self K).mobius = 1 := by
  rfl

/-- The Euler handle element of `ExtendedFrobeniusAlgebra.self` equals $1$. -/
@[simp, grind =]
theorem handleElem_self (K : Type*) [CommRing K] : (self K).handleElem = 1 := by
  simp [handleElem_def]

/-- Oriented genus-$g$ surface partition function of `ExtendedFrobeniusAlgebra.self` equals $1$. -/
@[grind =]
theorem orientedSurfacePartition_self (K : Type*) [CommRing K] (g : ℕ) :
    (self K).orientedSurfacePartition g = 1 := by
  simp

/-- Unoriented $(g, k)$-surface partition function of `ExtendedFrobeniusAlgebra.self` equals $1$. -/
@[grind =]
theorem unorientedSurfacePartition_self (K : Type*) [CommRing K] (g k : ℕ) :
    (self K).unorientedSurfacePartition g k = 1 := by
  simp

/-- Rank-$1$ extended Frobenius algebra structure on the ground commutative ring $K$ with
identity counit, unit dual basis indexed by `Fin 1`, identity involution, and negative unit Möbius
element $\theta = -1$ (valid since $(-1)^2 = 1$). -/
def selfNeg (K : Type*) [CommRing K] : ExtendedFrobeniusAlgebra K K (Fin 1) where
  counit := LinearMap.id
  leftBasis _ := 1
  rightBasis _ := 1
  involution := AlgHom.id K K
  mobius := -1
  dual_basis a := by simp
  involution_involutive _ := rfl
  counit_involution _ := rfl
  involution_mobius_mul _ := rfl
  mobius_sq := by simp

/-- The counit of `ExtendedFrobeniusAlgebra.selfNeg` is the identity linear map. -/
@[simp, grind =]
theorem counit_selfNeg (K : Type*) [CommRing K] : (selfNeg K).counit = LinearMap.id := by
  rfl

/-- Every left basis vector of `ExtendedFrobeniusAlgebra.selfNeg` equals $1$. -/
@[simp, grind =]
theorem leftBasis_selfNeg (K : Type*) [CommRing K] (i : Fin 1) : (selfNeg K).leftBasis i = 1 := by
  rfl

/-- Every right basis vector of `ExtendedFrobeniusAlgebra.selfNeg` equals $1$. -/
@[simp, grind =]
theorem rightBasis_selfNeg (K : Type*) [CommRing K] (i : Fin 1) :
    (selfNeg K).rightBasis i = 1 := by
  rfl

/-- The involution of `ExtendedFrobeniusAlgebra.selfNeg` is the identity algebra homomorphism. -/
@[simp, grind =]
theorem involution_selfNeg (K : Type*) [CommRing K] :
    (selfNeg K).involution = AlgHom.id K K := by
  rfl

/-- The Möbius element of `ExtendedFrobeniusAlgebra.selfNeg` equals $-1$. -/
@[simp, grind =]
theorem mobius_selfNeg (K : Type*) [CommRing K] : (selfNeg K).mobius = -1 := by
  rfl

/-- The Euler handle element of `ExtendedFrobeniusAlgebra.selfNeg` equals $1$. -/
@[simp, grind =]
theorem handleElem_selfNeg (K : Type*) [CommRing K] : (selfNeg K).handleElem = 1 := by
  simp [handleElem_def]

/-- Oriented genus-$g$ surface partition function of `ExtendedFrobeniusAlgebra.selfNeg`
equals $1$. -/
@[grind =]
theorem orientedSurfacePartition_selfNeg (K : Type*) [CommRing K] (g : ℕ) :
    (selfNeg K).orientedSurfacePartition g = 1 := by
  simp

/-- Unoriented $(g, k)$-surface partition function of `ExtendedFrobeniusAlgebra.selfNeg` equals
$(-1)^k$. -/
@[grind =]
theorem unorientedSurfacePartition_selfNeg (K : Type*) [CommRing K] (g k : ℕ) :
    (selfNeg K).unorientedSurfacePartition g k = (-1 : K) ^ k := by
  simp

/-- Transport of the dual-basis index type of an `ExtendedFrobeniusAlgebra` along an equivalence
$e : \iota_1 \simeq \iota_2$. -/
def reindex {K A ι₁ ι₂ : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι₁] [Fintype ι₂]
    (E : ExtendedFrobeniusAlgebra K A ι₁) (e : ι₁ ≃ ι₂) : ExtendedFrobeniusAlgebra K A ι₂ where
  counit := E.counit
  leftBasis := E.leftBasis ∘ e.symm
  rightBasis := E.rightBasis ∘ e.symm
  involution := E.involution
  mobius := E.mobius
  dual_basis a :=
    (Equiv.sum_comp e.symm fun i ↦ E.counit (a * E.leftBasis i) • E.rightBasis i).trans
      (E.dual_basis a)
  involution_involutive := E.involution_involutive
  counit_involution := E.counit_involution
  involution_mobius_mul := E.involution_mobius_mul
  mobius_sq :=
    (Equiv.sum_comp e.symm fun i ↦ E.involution (E.leftBasis i) * E.rightBasis i).trans E.mobius_sq

/-- Reindexing preserves the counit of an `ExtendedFrobeniusAlgebra`. -/
@[simp, grind =]
theorem reindex_counit {K A ι₁ ι₂ : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι₁]
    [Fintype ι₂] (E : ExtendedFrobeniusAlgebra K A ι₁) (e : ι₁ ≃ ι₂) :
    (E.reindex e).counit = E.counit := by
  rfl

/-- Evaluation formula for the left basis of `ExtendedFrobeniusAlgebra.reindex`. -/
@[simp, grind =]
theorem reindex_leftBasis {K A ι₁ ι₂ : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι₁]
    [Fintype ι₂] (E : ExtendedFrobeniusAlgebra K A ι₁) (e : ι₁ ≃ ι₂) (j : ι₂) :
    (E.reindex e).leftBasis j = E.leftBasis (e.symm j) := by
  rfl

/-- Evaluation formula for the right basis of `ExtendedFrobeniusAlgebra.reindex`. -/
@[simp, grind =]
theorem reindex_rightBasis {K A ι₁ ι₂ : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι₁]
    [Fintype ι₂] (E : ExtendedFrobeniusAlgebra K A ι₁) (e : ι₁ ≃ ι₂) (j : ι₂) :
    (E.reindex e).rightBasis j = E.rightBasis (e.symm j) := by
  rfl

/-- Reindexing preserves the involution of an `ExtendedFrobeniusAlgebra`. -/
@[simp, grind =]
theorem reindex_involution {K A ι₁ ι₂ : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι₁]
    [Fintype ι₂] (E : ExtendedFrobeniusAlgebra K A ι₁) (e : ι₁ ≃ ι₂) :
    (E.reindex e).involution = E.involution := by
  rfl

/-- Reindexing preserves the Möbius element of an `ExtendedFrobeniusAlgebra`. -/
@[simp, grind =]
theorem reindex_mobius {K A ι₁ ι₂ : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι₁]
    [Fintype ι₂] (E : ExtendedFrobeniusAlgebra K A ι₁) (e : ι₁ ≃ ι₂) :
    (E.reindex e).mobius = E.mobius := by
  rfl

/-- Reindexing preserves the Euler handle element of an `ExtendedFrobeniusAlgebra`. -/
@[simp, grind =]
theorem handleElem_reindex {K A ι₁ ι₂ : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [Fintype ι₁] [Fintype ι₂] (E : ExtendedFrobeniusAlgebra K A ι₁) (e : ι₁ ≃ ι₂) :
    (E.reindex e).handleElem = E.handleElem :=
  Equiv.sum_comp e.symm fun i ↦ E.leftBasis i * E.rightBasis i

/-- Reindexing the dual basis preserves `ExtendedFrobeniusAlgebra.orientedSurfacePartition`. -/
@[grind =]
theorem orientedSurfacePartition_reindex {K A ι₁ ι₂ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Fintype ι₁] [Fintype ι₂] (E : ExtendedFrobeniusAlgebra K A ι₁) (e : ι₁ ≃ ι₂)
    (g : ℕ) :
    (E.reindex e).orientedSurfacePartition g = E.orientedSurfacePartition g := by
  simp

/-- Reindexing the dual basis preserves `ExtendedFrobeniusAlgebra.unorientedSurfacePartition`. -/
@[grind =]
theorem unorientedSurfacePartition_reindex {K A ι₁ ι₂ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Fintype ι₁] [Fintype ι₂] (E : ExtendedFrobeniusAlgebra K A ι₁) (e : ι₁ ≃ ι₂)
    (g k : ℕ) :
    (E.reindex e).unorientedSurfacePartition g k = E.unorientedSurfacePartition g k := by
  simp

end SelfReindex

section RescaledProducts

variable {K : Type*} [CommRing K]

/-- Binary rescaled product $A_1 \times A_2$ of extended Frobenius algebras $E_1$ and $E_2$ over a
commutative ring $K$ with invertible square-root weights $\mu_1, \mu_2 \in K^\times$ (giving
counit weights $\mu_1^2, \mu_2^2$), dual basis indexed by $\iota_1 \oplus \iota_2$, and
componentwise rescaled Möbius element $(\mu_1^{-1} \theta_1, \mu_2^{-1} \theta_2)$. -/
def prod {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁] [CommRing A₂] [Algebra K A₂]
    [Fintype ι₁] [Fintype ι₂] (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁)
    (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂) (mu₁ mu₂ : Kˣ) :
    ExtendedFrobeniusAlgebra K (A₁ × A₂) (ι₁ ⊕ ι₂) where
  counit :=
    { toFun := fun x ↦ (mu₁ : K) ^ 2 * E₁.counit x.1 + (mu₂ : K) ^ 2 * E₂.counit x.2
      map_add' := fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun r x ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  leftBasis := Sum.elim (fun i ↦ (E₁.leftBasis i, 0)) (fun j ↦ (0, E₂.leftBasis j))
  rightBasis := Sum.elim (fun i ↦ ((((mu₁⁻¹ : Kˣ) : K) ^ 2) • E₁.rightBasis i, 0))
    (fun j ↦ (0, (((mu₂⁻¹ : Kˣ) : K) ^ 2) • E₂.rightBasis j))
  involution := E₁.involution.prodMap E₂.involution
  mobius := ((((mu₁⁻¹ : Kˣ) : K)) • E₁.mobius, (((mu₂⁻¹ : Kˣ) : K)) • E₂.mobius)
  dual_basis a := by
    rw [Fintype.sum_sum_type]
    have hmul : ∀ (u : Kˣ) (c : K), (u : K) ^ 2 * c * ((u⁻¹ : Kˣ) : K) ^ 2 = c := fun u c ↦ by
      rw [mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    ext <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Sum.elim_inl, Sum.elim_inr,
        LinearMap.coe_mk, AddHom.coe_mk, Prod.mul_def, mul_zero, map_zero, add_zero, zero_add,
        Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero, smul_smul, hmul]
      simp only [E₁.dual_basis, E₂.dual_basis]
  involution_involutive x := Prod.ext (E₁.involution_involutive x.1) (E₂.involution_involutive x.2)
  counit_involution x :=
    congrArg₂ (· + ·)
      (congrArg ((mu₁ : K) ^ 2 * ·) (E₁.counit_involution x.1))
      (congrArg ((mu₂ : K) ^ 2 * ·) (E₂.counit_involution x.2))
  involution_mobius_mul x := by
    have hmap : ∀ y : A₁ × A₂, (E₁.involution.prodMap E₂.involution) y =
        (E₁.involution y.1, E₂.involution y.2) := fun _ ↦ rfl
    ext <;>
      simp only [Prod.mul_def, hmap, smul_mul_assoc, map_smul, E₁.involution_mobius_mul,
        E₂.involution_mobius_mul]
  mobius_sq := by
    have hmap : ∀ y : A₁ × A₂, (E₁.involution.prodMap E₂.involution) y =
        (E₁.involution y.1, E₂.involution y.2) := fun _ ↦ rfl
    rw [Fintype.sum_sum_type]
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Sum.elim_inl, Sum.elim_inr,
        Prod.mul_def, Prod.pow_fst, Prod.pow_snd, hmap, mul_zero, Finset.sum_const_zero, add_zero,
        zero_add, mul_smul_comm, ← Finset.smul_sum, E₁.mobius_sq, E₂.mobius_sq, smul_pow]

/-- Evaluation formula for the counit of `ExtendedFrobeniusAlgebra.prod`. -/
@[simp, grind =]
theorem counit_prod_apply {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁] [CommRing A₂]
    [Algebra K A₂] [Fintype ι₁] [Fintype ι₂] (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁)
    (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂) (mu₁ mu₂ : Kˣ) (x : A₁ × A₂) :
    (E₁.prod E₂ mu₁ mu₂).counit x =
      (mu₁ : K) ^ 2 * E₁.counit x.1 + (mu₂ : K) ^ 2 * E₂.counit x.2 := by
  rfl

/-- Evaluation of `leftBasis` for `ExtendedFrobeniusAlgebra.prod` on left indices. -/
@[simp, grind =]
theorem leftBasis_prod_inl {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁] [CommRing A₂]
    [Algebra K A₂] [Fintype ι₁] [Fintype ι₂] (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁)
    (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂) (mu₁ mu₂ : Kˣ) (i : ι₁) :
    (E₁.prod E₂ mu₁ mu₂).leftBasis (Sum.inl i) = (E₁.leftBasis i, 0) := by
  rfl

/-- Evaluation of `leftBasis` for `ExtendedFrobeniusAlgebra.prod` on right indices. -/
@[simp, grind =]
theorem leftBasis_prod_inr {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁] [CommRing A₂]
    [Algebra K A₂] [Fintype ι₁] [Fintype ι₂] (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁)
    (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂) (mu₁ mu₂ : Kˣ) (j : ι₂) :
    (E₁.prod E₂ mu₁ mu₂).leftBasis (Sum.inr j) = (0, E₂.leftBasis j) := by
  rfl

/-- Evaluation of `rightBasis` for `ExtendedFrobeniusAlgebra.prod` on left indices. -/
@[simp, grind =]
theorem rightBasis_prod_inl {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁] [CommRing A₂]
    [Algebra K A₂] [Fintype ι₁] [Fintype ι₂] (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁)
    (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂) (mu₁ mu₂ : Kˣ) (i : ι₁) :
    (E₁.prod E₂ mu₁ mu₂).rightBasis (Sum.inl i) =
      ((((mu₁⁻¹ : Kˣ) : K) ^ 2) • E₁.rightBasis i, 0) := by
  rfl

/-- Evaluation of `rightBasis` for `ExtendedFrobeniusAlgebra.prod` on right indices. -/
@[simp, grind =]
theorem rightBasis_prod_inr {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁] [CommRing A₂]
    [Algebra K A₂] [Fintype ι₁] [Fintype ι₂] (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁)
    (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂) (mu₁ mu₂ : Kˣ) (j : ι₂) :
    (E₁.prod E₂ mu₁ mu₂).rightBasis (Sum.inr j) =
      (0, (((mu₂⁻¹ : Kˣ) : K) ^ 2) • E₂.rightBasis j) := by
  rfl

/-- Evaluation formula for the involution of `ExtendedFrobeniusAlgebra.prod`. -/
@[simp, grind =]
theorem involution_prod_apply {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁] [CommRing A₂]
    [Algebra K A₂] [Fintype ι₁] [Fintype ι₂] (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁)
    (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂) (mu₁ mu₂ : Kˣ) (x : A₁ × A₂) :
    (E₁.prod E₂ mu₁ mu₂).involution x = (E₁.involution x.1, E₂.involution x.2) := by
  rfl

/-- Möbius element of `ExtendedFrobeniusAlgebra.prod`. -/
@[simp, grind =]
theorem mobius_prod {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁] [CommRing A₂]
    [Algebra K A₂] [Fintype ι₁] [Fintype ι₂] (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁)
    (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂) (mu₁ mu₂ : Kˣ) :
    (E₁.prod E₂ mu₁ mu₂).mobius =
      ((((mu₁⁻¹ : Kˣ) : K)) • E₁.mobius, (((mu₂⁻¹ : Kˣ) : K)) • E₂.mobius) := by
  rfl

/-- The Euler handle element of `ExtendedFrobeniusAlgebra.prod` acts componentwise as
$(\mu_1^{-2} w_1, \mu_2^{-2} w_2)$. -/
@[simp, grind =]
theorem handleElem_prod {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁] [CommRing A₂]
    [Algebra K A₂] [Fintype ι₁] [Fintype ι₂] (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁)
    (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂) (mu₁ mu₂ : Kˣ) :
    (E₁.prod E₂ mu₁ mu₂).handleElem =
      ((((mu₁⁻¹ : Kˣ) : K) ^ 2) • E₁.handleElem, (((mu₂⁻¹ : Kˣ) : K) ^ 2) • E₂.handleElem) := by
  rw [handleElem_def, handleElem_def, handleElem_def, Fintype.sum_sum_type]
  ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, leftBasis_prod_inl,
      rightBasis_prod_inl, leftBasis_prod_inr, rightBasis_prod_inr, Prod.mul_def, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, mul_smul_comm, ← Finset.smul_sum]

/-- Oriented genus-$g$ surface partition function of a binary rescaled product
`ExtendedFrobeniusAlgebra.prod`:
$Z(\Sigma_g) = \mu_1^2 (\mu_1^{-1})^{2g} Z_{E_1}(\Sigma_g) +
\mu_2^2 (\mu_2^{-1})^{2g} Z_{E_2}(\Sigma_g)$. -/
theorem orientedSurfacePartition_prod {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁]
    [CommRing A₂] [Algebra K A₂] [Fintype ι₁] [Fintype ι₂]
    (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁) (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂)
    (mu₁ mu₂ : Kˣ) (g : ℕ) :
    (E₁.prod E₂ mu₁ mu₂).orientedSurfacePartition g =
      (mu₁ : K) ^ 2 * (((mu₁⁻¹ : Kˣ) : K) ^ (2 * g)) * E₁.orientedSurfacePartition g +
        (mu₂ : K) ^ 2 * (((mu₂⁻¹ : Kˣ) : K) ^ (2 * g)) * E₂.orientedSurfacePartition g := by
  simp only [orientedSurfacePartition_apply, handleElem_prod, counit_prod_apply, Prod.pow_fst,
    Prod.pow_snd, smul_pow, ← pow_mul, map_smul, smul_eq_mul, mul_assoc]

/-- Unoriented surface partition function of a binary rescaled product
`ExtendedFrobeniusAlgebra.prod` at $(g, k)$ handles and cross-caps:
$Z(N_{g, k}) = \mu_1^2 (\mu_1^{-1})^{2g + k} Z_{E_1}(N_{g, k}) +
\mu_2^2 (\mu_2^{-1})^{2g + k} Z_{E_2}(N_{g, k})$. -/
theorem unorientedSurfacePartition_prod {A₁ A₂ ι₁ ι₂ : Type*} [CommRing A₁] [Algebra K A₁]
    [CommRing A₂] [Algebra K A₂] [Fintype ι₁] [Fintype ι₂]
    (E₁ : ExtendedFrobeniusAlgebra K A₁ ι₁) (E₂ : ExtendedFrobeniusAlgebra K A₂ ι₂)
    (mu₁ mu₂ : Kˣ) (g k : ℕ) :
    (E₁.prod E₂ mu₁ mu₂).unorientedSurfacePartition g k =
      (mu₁ : K) ^ 2 * (((mu₁⁻¹ : Kˣ) : K) ^ (2 * g + k)) * E₁.unorientedSurfacePartition g k +
        (mu₂ : K) ^ 2 * (((mu₂⁻¹ : Kˣ) : K) ^ (2 * g + k)) * E₂.unorientedSurfacePartition g k := by
  simp only [unorientedSurfacePartition_apply, handleElem_prod, mobius_prod, counit_prod_apply,
    Prod.mul_def, Prod.pow_fst, Prod.pow_snd, smul_pow, ← pow_mul, smul_mul_smul_comm, ← pow_add,
    map_smul, smul_eq_mul, mul_assoc]

/-- Finite $S$-indexed rescaled product $\prod_{s \in S} A_s$ of extended Frobenius algebras
$\{E_s\}_{s \in S}$ with invertible square-root weights $\mu : S \to K^\times$ (counit weights
$\mu_s^2$), dual basis indexed by $\Sigma_{s : S}\, \iota_s$, and componentwise rescaled Möbius
element $\theta_s = \mu_s^{-1} \cdot \theta^{(s)}$. -/
noncomputable def pi {S : Type*} [Fintype S] {A : S → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) :
    ExtendedFrobeniusAlgebra K (∀ s : S, A s) (Σ s : S, ι s) where
  counit :=
    { toFun := fun x ↦ ∑ s : S, (mu s : K) ^ 2 * (E s).counit (x s)
      map_add' := fun x y ↦ by simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring }
  leftBasis p := @Pi.single S A _ (Classical.decEq S) p.1 ((E p.1).leftBasis p.2)
  rightBasis p :=
    ((((mu p.1)⁻¹ : Kˣ) : K) ^ 2) •
      @Pi.single S A _ (Classical.decEq S) p.1 ((E p.1).rightBasis p.2)
  involution := AlgHom.pi fun s ↦ (E s).involution.comp (Pi.evalAlgHom K _ s)
  mobius s := (((mu s)⁻¹ : Kˣ) : K) • (E s).mobius
  dual_basis a := by
    classical
    ext s
    rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single s]
    · have hcollapse : ∀ i : ι s,
          (∑ r : S, (mu r : K) ^ 2 *
              (E r).counit
                ((a * @Pi.single S A _ (Classical.decEq S) s ((E s).leftBasis i)) r)) =
            (mu s : K) ^ 2 * (E s).counit (a s * (E s).leftBasis i) := fun i ↦ by
        rw [Finset.sum_eq_single s]
        · rw [Pi.mul_apply, Pi.single_eq_same]
        · intro r _ hrs
          rw [Pi.mul_apply, Pi.single_eq_of_ne hrs, mul_zero, map_zero, mul_zero]
        · simp
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans ((E s).dual_basis (a s))
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, hcollapse, Pi.single_eq_same,
        smul_smul]
      rw [mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    · intro t _ hts
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hts), smul_zero, smul_zero]
    · simp
  involution_involutive x := funext fun s ↦ (E s).involution_involutive (x s)
  counit_involution x := Finset.sum_congr rfl fun s _ ↦
    congrArg ((mu s : K) ^ 2 * ·) ((E s).counit_involution (x s))
  involution_mobius_mul x := funext fun s ↦ by
    simp only [AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.mul_apply,
      smul_mul_assoc, map_smul, (E s).involution_mobius_mul]
  mobius_sq := by
    classical
    ext s
    rw [Pi.pow_apply, Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single s]
    · simp only [AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.mul_apply,
        Pi.smul_apply, Pi.single_eq_same, mul_smul_comm, ← Finset.smul_sum, (E s).mobius_sq,
        smul_pow]
    · intro t _ hts
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Pi.mul_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hts), smul_zero, mul_zero]
    · simp

/-- Evaluation formula for the counit of `ExtendedFrobeniusAlgebra.pi`. -/
@[simp, grind =]
theorem counit_pi_apply {S : Type*} [Fintype S] {A : S → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) (x : ∀ s : S, A s) :
    (pi E mu).counit x = ∑ s : S, (mu s : K) ^ 2 * (E s).counit (x s) := by
  rfl

/-- Diagonal coordinate evaluation of `leftBasis` for `ExtendedFrobeniusAlgebra.pi`. -/
@[simp, grind =]
theorem leftBasis_pi_same {S : Type*} [Fintype S] {A : S → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) (p : Σ s : S, ι s) :
    (pi E mu).leftBasis p p.1 = (E p.1).leftBasis p.2 := by
  classical
  dsimp only [pi]
  exact Pi.single_eq_same p.1 ((E p.1).leftBasis p.2)

/-- Off-diagonal coordinate vanishing of `leftBasis` for `ExtendedFrobeniusAlgebra.pi`. -/
theorem leftBasis_pi_of_ne {S : Type*} [Fintype S] {A : S → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) (p : Σ s : S, ι s)
    {s : S} (h : s ≠ p.1) :
    (pi E mu).leftBasis p s = 0 := by
  classical
  dsimp only [pi]
  exact Pi.single_eq_of_ne h ((E p.1).leftBasis p.2)

/-- Diagonal coordinate evaluation of `rightBasis` for `ExtendedFrobeniusAlgebra.pi`. -/
@[simp, grind =]
theorem rightBasis_pi_same {S : Type*} [Fintype S] {A : S → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) (p : Σ s : S, ι s) :
    (pi E mu).rightBasis p p.1 = ((((mu p.1)⁻¹ : Kˣ) : K) ^ 2) • (E p.1).rightBasis p.2 := by
  classical
  dsimp only [pi]
  rw [Pi.smul_apply, Pi.single_eq_same]

/-- Off-diagonal coordinate vanishing of `rightBasis` for `ExtendedFrobeniusAlgebra.pi`. -/
theorem rightBasis_pi_of_ne {S : Type*} [Fintype S] {A : S → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) (p : Σ s : S, ι s)
    {s : S} (h : s ≠ p.1) :
    (pi E mu).rightBasis p s = 0 := by
  classical
  dsimp only [pi]
  rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]

/-- Coordinatewise evaluation formula for the involution of `ExtendedFrobeniusAlgebra.pi`. -/
@[simp, grind =]
theorem involution_pi_apply {S : Type*} [Fintype S] {A : S → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ)
    (x : ∀ s : S, A s) (s : S) :
    (pi E mu).involution x s = (E s).involution (x s) := by
  rfl

/-- Coordinatewise Möbius element of `ExtendedFrobeniusAlgebra.pi`. -/
@[simp, grind =]
theorem mobius_pi_apply {S : Type*} [Fintype S] {A : S → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) (s : S) :
    (pi E mu).mobius s = (((mu s)⁻¹ : Kˣ) : K) • (E s).mobius := by
  rfl

/-- The Euler handle element of `ExtendedFrobeniusAlgebra.pi` acts componentwise as
$w_s = \mu_s^{-2} \cdot w^{(s)}$. -/
theorem handleElem_pi {S : Type*} [Fintype S] {A : S → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) :
    (pi E mu).handleElem = fun s ↦ ((((mu s)⁻¹ : Kˣ) : K) ^ 2) • (E s).handleElem := by
  classical
  ext s
  rw [handleElem_def, Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single s]
  · have hterm : ∀ i : ι s,
        ((pi E mu).leftBasis ⟨s, i⟩ * (pi E mu).rightBasis ⟨s, i⟩) s =
          ((((mu s)⁻¹ : Kˣ) : K) ^ 2) • ((E s).leftBasis i * (E s).rightBasis i) := fun i ↦ by
      rw [Pi.mul_apply, leftBasis_pi_same, rightBasis_pi_same, mul_smul_comm]
    simp_rw [hterm, ← Finset.smul_sum, ← handleElem_def]
  · intro t _ hts
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Pi.mul_apply, rightBasis_pi_of_ne E mu ⟨t, i⟩ (Ne.symm hts), mul_zero]
  · simp

/-- Coordinatewise evaluation of the Euler handle element of `ExtendedFrobeniusAlgebra.pi`. -/
@[simp, grind =]
theorem handleElem_pi_apply {S : Type*} [Fintype S] {A : S → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) (s : S) :
    (pi E mu).handleElem s = ((((mu s)⁻¹ : Kˣ) : K) ^ 2) • (E s).handleElem :=
  congrFun (handleElem_pi E mu) s

/-- Oriented genus-$g$ surface partition function of a finite rescaled product
`ExtendedFrobeniusAlgebra.pi`:
$Z(\Sigma_g) = \sum_{s \in S} \mu_s^2 (\mu_s^{-1})^{2g} Z_{E_s}(\Sigma_g)$. -/
theorem orientedSurfacePartition_pi {S : Type*} [Fintype S] {A : S → Type*}
    [∀ s, CommRing (A s)] [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) (g : ℕ) :
    (pi E mu).orientedSurfacePartition g =
      ∑ s : S, (mu s : K) ^ 2 * (((mu s)⁻¹ : Kˣ) : K) ^ (2 * g) *
        (E s).orientedSurfacePartition g := by
  simp only [orientedSurfacePartition_apply, handleElem_pi, counit_pi_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Pi.pow_apply, smul_pow, ← pow_mul, map_smul, smul_eq_mul, mul_assoc]

/-- Unoriented surface partition function of a finite rescaled product
`ExtendedFrobeniusAlgebra.pi` at $(g, k)$ handles and cross-caps:
$Z(N_{g, k}) = \sum_{s \in S} \mu_s^2 (\mu_s^{-1})^{2g + k} Z_{E_s}(N_{g, k})$. -/
theorem unorientedSurfacePartition_pi {S : Type*} [Fintype S] {A : S → Type*}
    [∀ s, CommRing (A s)] [∀ s, Algebra K (A s)] {ι : S → Type*} [∀ s, Fintype (ι s)]
    (E : ∀ s : S, ExtendedFrobeniusAlgebra K (A s) (ι s)) (mu : S → Kˣ) (g k : ℕ) :
    (pi E mu).unorientedSurfacePartition g k =
      ∑ s : S, (mu s : K) ^ 2 * (((mu s)⁻¹ : Kˣ) : K) ^ (2 * g + k) *
        (E s).unorientedSurfacePartition g k := by
  simp only [unorientedSurfacePartition_apply, counit_pi_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, handleElem_pi_apply, mobius_pi_apply, smul_pow,
    smul_pow, ← pow_mul, smul_mul_smul_comm, ← pow_add, map_smul, smul_eq_mul, mul_assoc]

end RescaledProducts

/-- Positive `[Nontrivial]` witness: over any `[Nontrivial]` commutative ring $K$, the rank-$2$
split product $K \times K$ carries an `ExtendedFrobeniusAlgebra` structure with distinct
idempotent sectors and nondegenerate counit. -/
theorem exists_nontrivial_extendedFrobeniusAlgebra (K : Type u) [CommRing K] [Nontrivial K] :
    ∃ E : ExtendedFrobeniusAlgebra K (K × K) (Fin 1 ⊕ Fin 1),
      Nontrivial (K × K) ∧ E.handleElem = (1, 1) ∧ E.orientedSurfacePartition 1 = 1 + 1 := by
  refine ⟨(self K).prod (self K) 1 1, inferInstance, ?_, ?_⟩ <;> simp

-- Non-collapse witness: swap involution on `K × K` with `mobius = 0` gives
-- `handleElem ≠ mobius ^ 2`.
example (K : Type u) [CommRing K] [Nontrivial K] :
    ∃ E : ExtendedFrobeniusAlgebra K (K × K) Bool,
      E.handleElem = (1, 1) ∧ E.mobius = 0 ∧ E.handleElem ≠ E.mobius ^ 2 := by
  refine ⟨{
    counit :=
      { toFun := fun x ↦ x.1 + x.2
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun r x ↦ by simp; ring }
    leftBasis := fun b ↦ if b then (1, 0) else (0, 1)
    rightBasis := fun b ↦ if b then (1, 0) else (0, 1)
    involution :=
      { toFun := fun x ↦ (x.2, x.1)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    mobius := 0
    dual_basis := fun a ↦ by
      ext <;> simp
    involution_involutive := fun _ ↦ rfl
    counit_involution := fun x ↦ add_comm x.2 x.1
    involution_mobius_mul := fun x ↦ by simp
    mobius_sq := by
      rw [Fintype.sum_bool]
      change ((0, 1) * (1, 0) + (1, 0) * (0, 1) : K × K) = 0 ^ 2
      simp }, ?_, rfl, ?_⟩
  · ext <;> simp [handleElem_def]
  · simp [handleElem_def]

section SemisimpleVerlinde

variable {K : Type*} [CommRing K]

/-- Canonical split semisimple extended Frobenius algebra $K^S = \prod_{s \in S} K$ associated with
a finite index set $S$ of simple idempotents and invertible square-root weights
$\mu : S \to K^\times$ (giving counit weights $\mu_s^2$, handle element $\mu_s^{-2}$, and Möbius
element $\mu_s^{-1}$). -/
noncomputable def semisimple {S : Type*} [Fintype S] (mu : S → Kˣ) :
    ExtendedFrobeniusAlgebra K (S → K) S where
  counit :=
    { toFun := fun x ↦ ∑ s : S, (mu s : K) ^ 2 * x s
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring }
  leftBasis s := @Pi.single S (fun _ ↦ K) _ (Classical.decEq S) s 1
  rightBasis s :=
    @Pi.single S (fun _ ↦ K) _ (Classical.decEq S) s ((((mu s)⁻¹ : Kˣ) : K) ^ 2)
  involution := AlgHom.id K (S → K)
  mobius s := (((mu s)⁻¹ : Kˣ) : K)
  dual_basis a := by
    classical
    ext s
    rw [Finset.sum_apply, Finset.sum_eq_single s]
    · simp only [Pi.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, smul_eq_mul]
      rw [Finset.sum_eq_single s]
      · rw [Pi.mul_apply, Pi.single_eq_same, mul_one, mul_right_comm, ← mul_pow, Units.mul_inv,
          one_pow, one_mul]
      · intro r _ hrs
        rw [Pi.mul_apply, Pi.single_eq_of_ne hrs, mul_zero, mul_zero]
      · simp
    · intro t _ hts
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hts), smul_zero]
    · simp
  involution_involutive _ := rfl
  counit_involution _ := rfl
  involution_mobius_mul _ := rfl
  mobius_sq := by
    classical
    ext s
    rw [Pi.pow_apply, Finset.sum_apply, Finset.sum_eq_single s]
    · simp only [AlgHom.id_apply, Pi.mul_apply, Pi.single_eq_same, one_mul]
    · intro t _ hts
      rw [Pi.mul_apply, Pi.single_eq_of_ne (Ne.symm hts), mul_zero]
    · simp

/-- Evaluation formula for the counit of `ExtendedFrobeniusAlgebra.semisimple`. -/
@[simp, grind =]
theorem counit_semisimple_apply {S : Type*} [Fintype S] (mu : S → Kˣ) (x : S → K) :
    (semisimple mu).counit x = ∑ s : S, (mu s : K) ^ 2 * x s := by
  rfl

/-- Diagonal coordinate evaluation of `leftBasis` for `ExtendedFrobeniusAlgebra.semisimple`. -/
@[simp, grind =]
theorem leftBasis_semisimple_same {S : Type*} [Fintype S] (mu : S → Kˣ) (s : S) :
    (semisimple mu).leftBasis s s = 1 := by
  classical
  dsimp only [semisimple]
  exact Pi.single_eq_same s 1

/-- Off-diagonal coordinate vanishing of `leftBasis` for `ExtendedFrobeniusAlgebra.semisimple`. -/
theorem leftBasis_semisimple_of_ne {S : Type*} [Fintype S] (mu : S → Kˣ) (s : S) {t : S}
    (h : t ≠ s) :
    (semisimple mu).leftBasis s t = 0 := by
  classical
  dsimp only [semisimple]
  exact Pi.single_eq_of_ne h 1

/-- Diagonal coordinate evaluation of `rightBasis` for `ExtendedFrobeniusAlgebra.semisimple`. -/
@[simp, grind =]
theorem rightBasis_semisimple_same {S : Type*} [Fintype S] (mu : S → Kˣ) (s : S) :
    (semisimple mu).rightBasis s s = (((mu s)⁻¹ : Kˣ) : K) ^ 2 := by
  classical
  dsimp only [semisimple]
  exact Pi.single_eq_same (M := fun _ ↦ K) s ((((mu s)⁻¹ : Kˣ) : K) ^ 2)

/-- Off-diagonal coordinate vanishing of `rightBasis` for `ExtendedFrobeniusAlgebra.semisimple`. -/
theorem rightBasis_semisimple_of_ne {S : Type*} [Fintype S] (mu : S → Kˣ) (s : S) {t : S}
    (h : t ≠ s) :
    (semisimple mu).rightBasis s t = 0 := by
  classical
  dsimp only [semisimple]
  exact Pi.single_eq_of_ne (M := fun _ ↦ K) h ((((mu s)⁻¹ : Kˣ) : K) ^ 2)

/-- The involution of `ExtendedFrobeniusAlgebra.semisimple` is the identity algebra
homomorphism. -/
@[simp, grind =]
theorem involution_semisimple {S : Type*} [Fintype S] (mu : S → Kˣ) :
    (semisimple mu).involution = AlgHom.id K (S → K) := by
  rfl

/-- Coordinatewise Möbius element of `ExtendedFrobeniusAlgebra.semisimple`. -/
@[simp, grind =]
theorem mobius_semisimple_apply {S : Type*} [Fintype S] (mu : S → Kˣ) (s : S) :
    (semisimple mu).mobius s = (((mu s)⁻¹ : Kˣ) : K) := by
  rfl

/-- Reindexing the finite rescaled product of copies of `ExtendedFrobeniusAlgebra.self` over $K$
along `Equiv.sigmaUnique` on `Fin 1` recovers `ExtendedFrobeniusAlgebra.semisimple` at $\mu$. -/
theorem semisimple_eq_reindex_pi {S : Type*} [Fintype S] (mu : S → Kˣ) :
    semisimple mu =
      (pi (fun _ : S ↦ self K) mu).reindex (Equiv.sigmaUnique S (fun _ : S ↦ Fin 1)) := by
  ext x
  · rfl
  · rename_i t
    by_cases hts : t = x
    · subst hts
      simp only [leftBasis_semisimple_same, reindex_leftBasis, Equiv.sigmaUnique_symm_apply]
      exact (leftBasis_pi_same (fun _ : S ↦ self K) mu ⟨t, default⟩).symm
    · rw [leftBasis_semisimple_of_ne mu x hts, reindex_leftBasis, Equiv.sigmaUnique_symm_apply,
        leftBasis_pi_of_ne (fun _ : S ↦ self K) mu ⟨x, default⟩ hts]
  · rename_i t
    by_cases hts : t = x
    · subst hts
      simp only [rightBasis_semisimple_same, reindex_rightBasis, Equiv.sigmaUnique_symm_apply]
      simpa using (rightBasis_pi_same (fun _ : S ↦ self K) mu ⟨t, default⟩).symm
    · rw [rightBasis_semisimple_of_ne mu x hts, reindex_rightBasis, Equiv.sigmaUnique_symm_apply,
        rightBasis_pi_of_ne (fun _ : S ↦ self K) mu ⟨x, default⟩ hts]
  · simp
  · simp

/-- Dual-basis diagonal pairing identity in `ExtendedFrobeniusAlgebra.semisimple` at $\mu$:
the counit pairs each primitive idempotent $e_s$ and its dual element $f_s$ to $1_K$. -/
theorem counit_semisimple_leftBasis_mul_rightBasis_same {S : Type*} [Fintype S] (mu : S → Kˣ)
    (s : S) :
    (semisimple mu).counit ((semisimple mu).leftBasis s * (semisimple mu).rightBasis s) = 1 := by
  classical
  rw [counit_semisimple_apply, Finset.sum_eq_single s]
  · rw [Pi.mul_apply, leftBasis_semisimple_same, rightBasis_semisimple_same, one_mul,
      ← mul_pow, Units.mul_inv, one_pow]
  · intro t _ hts
    rw [Pi.mul_apply, leftBasis_semisimple_of_ne mu s hts, zero_mul, mul_zero]
  · simp

/-- Dual-basis off-diagonal orthogonality in `ExtendedFrobeniusAlgebra.semisimple` at $\mu$:
for distinct sector labels $s \ne t$ in $S$, the counit pairs $e_s$ and $f_t$ to $0$. -/
theorem counit_semisimple_leftBasis_mul_rightBasis_of_ne {S : Type*} [Fintype S] (mu : S → Kˣ)
    {s t : S} (hst : s ≠ t) :
    (semisimple mu).counit ((semisimple mu).leftBasis s * (semisimple mu).rightBasis t) = 0 := by
  rw [counit_semisimple_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hrs : r = s
  · subst hrs
    rw [Pi.mul_apply, rightBasis_semisimple_of_ne mu t hst, mul_zero, mul_zero]
  · rw [Pi.mul_apply, leftBasis_semisimple_of_ne mu s hrs, zero_mul, mul_zero]

/-- The Euler handle element of `ExtendedFrobeniusAlgebra.semisimple` at $\mu$ is the vector of
inverse-square weights $s \mapsto \mu_s^{-2}$. -/
theorem handleElem_semisimple {S : Type*} [Fintype S] (mu : S → Kˣ) :
    (semisimple mu).handleElem = fun s ↦ (((mu s)⁻¹ : Kˣ) : K) ^ 2 := by
  rw [semisimple_eq_reindex_pi, handleElem_reindex, handleElem_pi]
  ext s
  simp

/-- Coordinatewise evaluation of the Euler handle element of
`ExtendedFrobeniusAlgebra.semisimple`. -/
@[simp, grind =]
theorem handleElem_semisimple_apply {S : Type*} [Fintype S] (mu : S → Kˣ) (s : S) :
    (semisimple mu).handleElem s = (((mu s)⁻¹ : Kˣ) : K) ^ 2 :=
  congrFun (handleElem_semisimple mu) s

/-- The $g$-fold Verlinde handle-power vector $s \mapsto (\lambda_s^{-1})^g$ in $K^S$. -/
def verlindeHandlePow {S : Type*} (lam : S → Kˣ) (g : ℕ) : S → K :=
  fun s ↦ (((lam s)⁻¹ : Kˣ) : K) ^ g

/-- Defining formula for `ExtendedFrobeniusAlgebra.verlindeHandlePow`. -/
theorem verlindeHandlePow_def {S : Type*} (lam : S → Kˣ) (g : ℕ) :
    verlindeHandlePow lam g = fun s ↦ (((lam s)⁻¹ : Kˣ) : K) ^ g := by
  rfl

/-- Pointwise evaluation formula for `ExtendedFrobeniusAlgebra.verlindeHandlePow`. -/
@[simp, grind =]
theorem verlindeHandlePow_apply {S : Type*} (lam : S → Kˣ) (g : ℕ) (s : S) :
    verlindeHandlePow lam g s = (((lam s)⁻¹ : Kˣ) : K) ^ g := by
  rfl

/-- The $g$-th power of the handle element in `ExtendedFrobeniusAlgebra.semisimple` at $\mu$
equals `verlindeHandlePow` at $(s \mapsto \mu_s^2, g)$. -/
theorem handleElem_semisimple_pow {S : Type*} [Fintype S] (mu : S → Kˣ) (g : ℕ) :
    (semisimple mu).handleElem ^ g = verlindeHandlePow (fun s ↦ mu s ^ 2) g := by
  ext s
  simp [verlindeHandlePow_apply]

/-- The 2D Verlinde partition function $\sum_{s \in S} \lambda_s (\lambda_s^{-1})^g =
\sum_{s \in S} \lambda_s^{1 - g}$ associated with invertible sector weights
$\lambda : S \to K^\times$ at genus $g \ge 0$. -/
def verlindePartition {S : Type*} [Fintype S] (lam : S → Kˣ) (g : ℕ) : K :=
  ∑ s : S, (lam s : K) * (((lam s)⁻¹ : Kˣ) : K) ^ g

/-- Definitional sum expansion of `ExtendedFrobeniusAlgebra.verlindePartition`. -/
@[simp, grind =]
theorem verlindePartition_apply {S : Type*} [Fintype S] (lam : S → Kˣ) (g : ℕ) :
    verlindePartition lam g = ∑ s : S, (lam s : K) * (((lam s)⁻¹ : Kˣ) : K) ^ g := by
  rfl

/-- The unoriented 2D Verlinde partition function
$\sum_{s \in S} \mu_s^2 (\mu_s^{-1})^{2g + k} = \sum_{s \in S} \mu_s^{2 - 2g - k}$
associated with invertible square-root sector weights $\mu : S \to K^\times$ for $g$ handles and
$k$ cross-caps. -/
def unorientedVerlindePartition {S : Type*} [Fintype S] (mu : S → Kˣ) (g k : ℕ) : K :=
  ∑ s : S, (mu s : K) ^ 2 * (((mu s)⁻¹ : Kˣ) : K) ^ (2 * g + k)

/-- Definitional sum expansion of `ExtendedFrobeniusAlgebra.unorientedVerlindePartition`. -/
@[simp, grind =]
theorem unorientedVerlindePartition_apply {S : Type*} [Fintype S] (mu : S → Kˣ) (g k : ℕ) :
    unorientedVerlindePartition mu g k =
      ∑ s : S, (mu s : K) ^ 2 * (((mu s)⁻¹ : Kˣ) : K) ^ (2 * g + k) := by
  rfl

/-- Oriented genus-$g$ surface partition function of `ExtendedFrobeniusAlgebra.semisimple` at
$\mu$ equals `verlindePartition` at $(s \mapsto \mu_s^2, g)$. -/
theorem orientedSurfacePartition_semisimple {S : Type*} [Fintype S] (mu : S → Kˣ) (g : ℕ) :
    (semisimple mu).orientedSurfacePartition g = verlindePartition (fun s ↦ mu s ^ 2) g := by
  rw [orientedSurfacePartition_apply, handleElem_semisimple_pow]
  simp [counit_semisimple_apply, verlindeHandlePow_apply, verlindePartition_apply]

/-- Unoriented surface partition function of `ExtendedFrobeniusAlgebra.semisimple` at $\mu$ for
$(g, k)$ handles and cross-caps equals `unorientedVerlindePartition` at $(\mu, g, k)$. -/
theorem unorientedSurfacePartition_semisimple {S : Type*} [Fintype S] (mu : S → Kˣ) (g k : ℕ) :
    (semisimple mu).unorientedSurfacePartition g k = unorientedVerlindePartition mu g k := by
  rw [semisimple_eq_reindex_pi, unorientedSurfacePartition_reindex, unorientedSurfacePartition_pi,
    unorientedVerlindePartition_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [unorientedSurfacePartition_self, mul_one]

/-- At $k = 0$ cross-caps, `unorientedVerlindePartition` reduces to `verlindePartition` at squared
weights $s \mapsto \mu_s^2$. -/
@[grind =]
theorem unorientedVerlindePartition_zero_right {S : Type*} [Fintype S] (mu : S → Kˣ) (g : ℕ) :
    unorientedVerlindePartition mu g 0 = verlindePartition (fun s ↦ mu s ^ 2) g := by
  simp [unorientedVerlindePartition_apply, verlindePartition_apply, pow_mul]

/-- Unoriented Verlinde Euler-characteristic exponent form: for every $(g, k) \in \mathbb{N}^2$,
`unorientedVerlindePartition` at $(\mu, g, k)$ equals
$\sum_{s \in S} \mu_s^{2 - 2g - k} \in K$. -/
theorem unorientedVerlindePartition_eq {S : Type*} [Fintype S] (mu : S → Kˣ) (g k : ℕ) :
    unorientedVerlindePartition mu g k =
      ∑ s : S, ((mu s ^ (2 - 2 * (g : ℤ) - (k : ℤ)) : Kˣ) : K) := by
  rw [unorientedVerlindePartition_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hexp : (2 : ℤ) - 2 * (g : ℤ) - (k : ℤ) = (2 : ℤ) + -((2 * g + k : ℕ) : ℤ) := by
    push_cast
    ring
  have hz : mu s ^ (2 - 2 * (g : ℤ) - (k : ℤ)) = mu s ^ 2 * (mu s)⁻¹ ^ (2 * g + k) := by
    rw [hexp, zpow_add, zpow_ofNat, zpow_neg, zpow_natCast, inv_pow]
  rw [hz, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- Sphere ($g = 0, k = 0$) specialization of `unorientedVerlindePartition`:
$Z(S^2) = \sum_{s \in S} \mu_s^2$. -/
theorem unorientedVerlindePartition_sphere {S : Type*} [Fintype S] (mu : S → Kˣ) :
    unorientedVerlindePartition mu 0 0 = ∑ s : S, (mu s : K) ^ 2 := by
  simp

/-- Real projective plane ($g = 0, k = 1$) specialization of `unorientedVerlindePartition`:
$Z(\mathbb{R}P^2) = \sum_{s \in S} \mu_s$. -/
theorem unorientedVerlindePartition_projectivePlane {S : Type*} [Fintype S] (mu : S → Kˣ) :
    unorientedVerlindePartition mu 0 1 = ∑ s : S, (mu s : K) := by
  simp only [unorientedVerlindePartition_apply, mul_zero, zero_add, pow_one]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sq, mul_assoc, Units.mul_inv, mul_one]

/-- Torus ($g = 1, k = 0$) specialization of `unorientedVerlindePartition`:
$Z(T^2) = \lvert S \rvert \cdot 1_K$. -/
theorem unorientedVerlindePartition_torus {S : Type*} [Fintype S] (mu : S → Kˣ) :
    unorientedVerlindePartition mu 1 0 = (Fintype.card S : K) := by
  simp [← mul_pow]

/-- Klein bottle ($g = 0, k = 2$) specialization of `unorientedVerlindePartition`:
$Z(K) = \lvert S \rvert \cdot 1_K$. -/
theorem unorientedVerlindePartition_kleinBottle {S : Type*} [Fintype S] (mu : S → Kˣ) :
    unorientedVerlindePartition mu 0 2 = (Fintype.card S : K) := by
  simp [← mul_pow]

/-- Verlinde Euler-characteristic exponent form: for every genus $g \in \mathbb{N}$,
`verlindePartition` at $(\lambda, g)$ equals $\sum_{s \in S} \lambda_s^{1 - g} \in K$. -/
theorem verlindePartition_eq {S : Type*} [Fintype S] (lam : S → Kˣ) (g : ℕ) :
    verlindePartition lam g = ∑ s : S, ((lam s ^ (1 - (g : ℤ)) : Kˣ) : K) := by
  rw [verlindePartition_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hz : lam s ^ (1 - (g : ℤ)) = lam s * (lam s)⁻¹ ^ g := by
    rw [sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, zpow_natCast, inv_pow]
  rw [hz, Units.val_mul, Units.val_pow_eq_pow_val]

/-- Sphere ($g = 0$) specialization of `verlindePartition`:
$Z(S^2) = \sum_{s \in S} \lambda_s$. -/
theorem verlindePartition_sphere {S : Type*} [Fintype S] (lam : S → Kˣ) :
    verlindePartition lam 0 = ∑ s : S, (lam s : K) := by
  simp

/-- Torus ($g = 1$) specialization of `verlindePartition`:
$Z(T^2) = \lvert S \rvert \cdot 1_K$. -/
theorem verlindePartition_torus {S : Type*} [Fintype S] (lam : S → Kˣ) :
    verlindePartition lam 1 = (Fintype.card S : K) := by
  simp

/-- Specializing the Verlinde sector weights to squared normalized representation dimensions
$\lambda_r = (\lvert G \rvert^{-1} d_r)^2 \in K^\times$ yields the Mednykh--Frobenius state sum
$\sum_{r \in S} (\lvert G \rvert d_r^{-1})^{2g - 2}$. -/
theorem verlindePartition_sq_eq {S : Type*} [Fintype S] (cardG : Kˣ) (dimRep : S → Kˣ) (g : ℕ) :
    verlindePartition (fun r ↦ (cardG⁻¹ * dimRep r) ^ 2) g =
      ∑ r : S, (((cardG * (dimRep r)⁻¹) ^ (2 * (g : ℤ) - 2) : Kˣ) : K) := by
  rw [verlindePartition_eq]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg Units.val ?_
  have hinv : (cardG⁻¹ * dimRep r)⁻¹ = cardG * (dimRep r)⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_comm]
  have hexp : (2 : ℤ) * (1 - (g : ℤ)) = -(2 * (g : ℤ) - 2) := by ring
  rw [← zpow_natCast _ 2, ← zpow_mul, Nat.cast_ofNat, hexp, zpow_neg, ← inv_zpow, hinv]

end SemisimpleVerlinde

section DijkgraafWittenBridge

open scoped PaperLib.SurfaceGroup.Orientable

/-- Invertible square-root sector weights $\mu_i = \lvert G \rvert^{-1} d_i \in k^\times$ of the
irreducible $k$-representations of a finite group $G$ over an algebraically closed field $k$ of
characteristic zero. -/
noncomputable def dijkgraafWittenSqrtWeights (k : Type u) (G : Type v) [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] (i : Fin (Nat.card (ConjClasses G))) : kˣ :=
  (Units.mk0 (Nat.card G : k) (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))⁻¹ *
    Units.mk0 (TauCeti.characterDegree k i : k)
      (PaperLib.RepresentationTheory.characterDegree_cast_ne_zero k i)

/-- Invertible Frobenius sector weights $\lambda_i = (\lvert G \rvert^{-1} d_i)^2 \in k^\times$ of
the irreducible $k$-representations of a finite group $G$ over an algebraically closed field $k$ of
characteristic zero. -/
noncomputable def dijkgraafWittenWeights (k : Type u) (G : Type v) [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] (i : Fin (Nat.card (ConjClasses G))) : kˣ :=
  (dijkgraafWittenSqrtWeights k G i) ^ 2

/-- Defining formula for `ExtendedFrobeniusAlgebra.dijkgraafWittenWeights`. -/
theorem dijkgraafWittenWeights_def (k : Type u) (G : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Finite G] :
    dijkgraafWittenWeights k G = fun i ↦
      ((Units.mk0 (Nat.card G : k) (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))⁻¹ *
        Units.mk0 (TauCeti.characterDegree k i : k)
          (PaperLib.RepresentationTheory.characterDegree_cast_ne_zero k i)) ^ 2 := by
  rfl

/-- Pointwise coercion of `ExtendedFrobeniusAlgebra.dijkgraafWittenWeights` into the ground field
$k$. -/
@[simp, grind =]
theorem val_dijkgraafWittenWeights (k : Type u) (G : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Finite G] (i : Fin (Nat.card (ConjClasses G))) :
    (dijkgraafWittenWeights k G i : k) =
      ((Nat.card G : k)⁻¹ * (TauCeti.characterDegree k i : k)) ^ 2 := by
  simp [dijkgraafWittenWeights_def]

/-- **2D Verlinde--Dijkgraaf--Witten Bridge**: over an algebraically closed field $k$ of
characteristic zero, the semisimple Verlinde partition function of `dijkgraafWittenWeights k G` at
genus $g$ equals `PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition G (Orientable g 0)`
cast into $k$. -/
theorem verlindePartition_dijkgraafWittenWeights_eq (k : Type u) (G : Type v) [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (g : ℕ) :
    verlindePartition (dijkgraafWittenWeights k G) g =
      (PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition G
        (TauCeti.SurfaceGroup.Orientable g 0) : k) := by
  rw [dijkgraafWittenWeights_def, verlindePartition_sq_eq,
    PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition_orientable_cast]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
    Units.val_mk0, div_eq_mul_inv]

/-- Oriented surface partition function of the semisimple extended Frobenius algebra
`semisimple (dijkgraafWittenSqrtWeights k G)` agrees with the untwisted Dijkgraaf--Witten
partition function of `Orientable g 0`. -/
theorem orientedSurfacePartition_semisimple_dijkgraafWittenSqrtWeights (k : Type u) (G : Type v)
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (g : ℕ) :
    (semisimple (dijkgraafWittenSqrtWeights k G)).orientedSurfacePartition g =
      (PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition G
        (TauCeti.SurfaceGroup.Orientable g 0) : k) := by
  rw [orientedSurfacePartition_semisimple]
  exact verlindePartition_dijkgraafWittenWeights_eq k G g

end DijkgraafWittenBridge

end ExtendedFrobeniusAlgebra

end PaperLib
