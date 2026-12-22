module

public import PaperLib.Algebra.Lie.Witt.LaurentDeriv
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.Weights.Basic

import TauCeti.Algebra.Lie.Weights.Eigenvector

/-!
# Semidirect Product of the Laurent Polynomial Algebra and Witt Derivations

Let $A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$ be `AddMonoidAlgebra K (Fin n → ℤ)` over a commutative
ring `K`, viewed as an abelian Lie algebra via `LieRing.ofAssociativeRing`, and let
$W_n = \mathrm{Der}_K(A)$ be its derivation Lie algebra. This module constructs the semidirect
product Lie algebra $A \rtimes W_n$ (`Derivation.wittSemiDirect K n`), its Cartan subalgebra
$H = K t^0 \oplus \mathfrak{h}$ (`Derivation.wittSemiDirectCartan K n`), the compatibility class
`Derivation.IsAssociativeWittSemiDirectModule` for representations where $A$ acts associatively,
and the weight-space shift isomorphisms and lattice-graded decomposition for weight modules.

## Main declarations

* `Derivation.wittDerivLieHom`, `Derivation.wittSemiDirect`, `Derivation.wittInl`,
  `Derivation.wittInr`, `Derivation.wittMonomial`, `Derivation.wittSemiDirectDeriv`,
  `Derivation.wittSemiDirectBasisDeriv`.
* `Derivation.lie_wittInl`, `Derivation.lie_wittInr`, `Derivation.lie_wittInr_wittInl`,
  `Derivation.lie_wittSemiDirectDeriv_wittMonomial`, `Derivation.lie_wittSemiDirectDeriv`,
  `Derivation.wittMonomial_zero_mem_center`.
* `Derivation.wittSemiDirectCartan`, `Derivation.mem_wittSemiDirectCartan_iff`,
  `Derivation.instIsLieAbelian_wittSemiDirectCartan`.
* `Derivation.IsAssociativeWittSemiDirectModule`, `Derivation.lie_wittMonomial_eq_smul`,
  `Derivation.wittMonomial_zero_lie`, `Derivation.wittMonomial_lie_wittMonomial_lie`,
  `Derivation.wittInr_lie_wittInl_lie`.
* `Derivation.wittCartanWeight`, `Derivation.lie_wittMonomial_mem_weightSpace`,
  `Derivation.wittWeightSpaceEquiv`, `Derivation.finrank_weightSpace_wittCartanWeight_add`,
  `Derivation.exists_wittCartanWeight_isInternal_weightSpace`.

## References

* S. Eswara Rao, *J. Algebra* **182** (1996), 401--421.
* Y. Billig and V. Futorny, *J. Reine Angew. Math.* **720** (2016), 199--216.
* Priyanshu Chakraborty, S. Eswara Rao, *Partial classification of irreducible modules for
  loop-Witt algebras*, arXiv:2105.03722 (2021) (source licensed under CC0 1.0).
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Derivation

section SemiDirectDefs

/-- The canonical Lie algebra homomorphism embedding $\mathrm{Der}_K(A)$ into
$\mathrm{LieDer}_K(A)$ for $A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$ with the abelian Lie bracket.
-/
def wittDerivLieHom (K : Type*) (n : ℕ) [CommRing K] :
    Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ)) →ₗ⁅K⁆
      LieDerivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ)) where
  toFun D :=
    { toLinearMap := D.toLinearMap
      leibniz' := fun a b ↦ by
        simp [LieRing.of_associative_ring_bracket, D.leibniz]
        ring }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_lie' := by
    intros
    ext a
    rw [LieDerivation.commutator_apply]
    rfl

@[simp]
theorem wittDerivLieHom_apply {K : Type*} {n : ℕ} [CommRing K]
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ)))
    (a : AddMonoidAlgebra K (Fin n → ℤ)) :
    wittDerivLieHom K n D a = D a := (rfl)

/-- The semidirect product Lie algebra $A \rtimes \mathrm{Der}_K(A)$ of the Laurent polynomial
algebra $A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$ and the multivariate Witt algebra. -/
abbrev wittSemiDirect (K : Type*) (n : ℕ) [CommRing K] :=
  AddMonoidAlgebra K (Fin n → ℤ) ⋊⁅wittDerivLieHom K n⁆
    Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))

variable {K : Type*} {n : ℕ} [CommRing K]

/-- The canonical Lie inclusion of $A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$ into
`wittSemiDirect K n`. -/
noncomputable def wittInl (a : AddMonoidAlgebra K (Fin n → ℤ)) : wittSemiDirect K n :=
  LieAlgebra.SemiDirectSum.inl (wittDerivLieHom K n) a

/-- The canonical Lie inclusion of $\mathrm{Der}_K(A)$ into `wittSemiDirect K n`. -/
noncomputable def wittInr
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    wittSemiDirect K n :=
  LieAlgebra.SemiDirectSum.inr (wittDerivLieHom K n) D

/-- The Laurent monomial basis element $t^r$ inside `wittSemiDirect K n`. -/
noncomputable def wittMonomial (r : Fin n → ℤ) : wittSemiDirect K n :=
  wittInl (AddMonoidAlgebra.single r 1)

/-- The Witt derivation $D(u, r) = t^r \sum_{i=1}^n u_i t_i \frac{\partial}{\partial t_i}$ inside
`wittSemiDirect K n`. -/
noncomputable def wittSemiDirectDeriv (u : Fin n → K) (r : Fin n → ℤ) : wittSemiDirect K n :=
  wittInr (wittDeriv u r)

/-- The standard coordinate Witt derivation $D^i(r) = t^r t_i \frac{\partial}{\partial t_i}$ inside
`wittSemiDirect K n`. -/
noncomputable def wittSemiDirectBasisDeriv (i : Fin n) (r : Fin n → ℤ) : wittSemiDirect K n :=
  wittInr (wittBasisDeriv i r)

end SemiDirectDefs

section SemiDirectLemmas

variable {K : Type*} {n : ℕ} [CommRing K]

theorem wittMonomial_def (r : Fin n → ℤ) :
    wittMonomial (K := K) r = wittInl (AddMonoidAlgebra.single r 1) := (rfl)

theorem wittSemiDirectDeriv_def (u : Fin n → K) (r : Fin n → ℤ) :
    wittSemiDirectDeriv u r = wittInr (wittDeriv u r) := (rfl)

theorem wittSemiDirectBasisDeriv_def (i : Fin n) (r : Fin n → ℤ) :
    wittSemiDirectBasisDeriv (K := K) i r = wittInr (wittBasisDeriv i r) := (rfl)

@[simp] theorem wittInl_zero : wittInl (0 : AddMonoidAlgebra K (Fin n → ℤ)) = 0 :=
  _root_.map_zero (LieAlgebra.SemiDirectSum.inl (wittDerivLieHom K n))

@[simp] theorem wittInl_add (a b : AddMonoidAlgebra K (Fin n → ℤ)) :
    wittInl (a + b) = wittInl a + wittInl b :=
  _root_.map_add (LieAlgebra.SemiDirectSum.inl (wittDerivLieHom K n)) a b

@[simp] theorem wittInl_sub (a b : AddMonoidAlgebra K (Fin n → ℤ)) :
    wittInl (a - b) = wittInl a - wittInl b :=
  _root_.map_sub (LieAlgebra.SemiDirectSum.inl (wittDerivLieHom K n)) a b

@[simp] theorem wittInl_neg (a : AddMonoidAlgebra K (Fin n → ℤ)) :
    wittInl (-a) = -wittInl a :=
  _root_.map_neg (LieAlgebra.SemiDirectSum.inl (wittDerivLieHom K n)) a

@[simp] theorem wittInl_smul (c : K) (a : AddMonoidAlgebra K (Fin n → ℤ)) :
    wittInl (c • a) = c • wittInl a :=
  _root_.map_smul (LieAlgebra.SemiDirectSum.inl (wittDerivLieHom K n)) c a

@[simp] theorem wittInr_zero :
    wittInr (0 : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) =
      0 :=
  _root_.map_zero (LieAlgebra.SemiDirectSum.inr (wittDerivLieHom K n))

@[simp] theorem wittInr_add
    (D₁ D₂ : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    wittInr (D₁ + D₂) = wittInr D₁ + wittInr D₂ :=
  _root_.map_add (LieAlgebra.SemiDirectSum.inr (wittDerivLieHom K n)) D₁ D₂

@[simp] theorem wittInr_sub
    (D₁ D₂ : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    wittInr (D₁ - D₂) = wittInr D₁ - wittInr D₂ :=
  _root_.map_sub (LieAlgebra.SemiDirectSum.inr (wittDerivLieHom K n)) D₁ D₂

@[simp] theorem wittInr_neg
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    wittInr (-D) = -wittInr D :=
  _root_.map_neg (LieAlgebra.SemiDirectSum.inr (wittDerivLieHom K n)) D

@[simp] theorem wittInr_smul (c : K)
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    wittInr (c • D) = c • wittInr D :=
  _root_.map_smul (LieAlgebra.SemiDirectSum.inr (wittDerivLieHom K n)) c D

@[simp] theorem wittInl_left (a : AddMonoidAlgebra K (Fin n → ℤ)) : (wittInl a).left = a := (rfl)

@[simp] theorem wittInl_right (a : AddMonoidAlgebra K (Fin n → ℤ)) : (wittInl a).right = 0 := (rfl)

@[simp] theorem wittInr_left
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    (wittInr D).left = 0 := (rfl)

@[simp] theorem wittInr_right
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    (wittInr D).right = D := (rfl)

/-- `wittInl` is injective. -/
theorem wittInl_injective : Function.Injective (wittInl (K := K) (n := n)) :=
  LieAlgebra.SemiDirectSum.inl_injective (wittDerivLieHom K n)

/-- `wittInr` is injective. -/
theorem wittInr_injective : Function.Injective (wittInr (K := K) (n := n)) :=
  fun _ _ h ↦ congrArg LieAlgebra.SemiDirectSum.right h

theorem wittInl_add_wittInr_eq_iff (a₁ a₂ : AddMonoidAlgebra K (Fin n → ℤ))
    (D₁ D₂ : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    wittInl a₁ + wittInr D₁ = wittInl a₂ + wittInr D₂ ↔ a₁ = a₂ ∧ D₁ = D₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg LieAlgebra.SemiDirectSum.left h,
      by simpa using congrArg LieAlgebra.SemiDirectSum.right h⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp] theorem wittSemiDirectDeriv_zero_left (r : Fin n → ℤ) :
    wittSemiDirectDeriv (0 : Fin n → K) r = 0 := by
  rw [wittSemiDirectDeriv, wittDeriv_zero_left, wittInr_zero]

@[simp] theorem wittSemiDirectDeriv_add_left (u v : Fin n → K) (r : Fin n → ℤ) :
    wittSemiDirectDeriv (u + v) r = wittSemiDirectDeriv u r + wittSemiDirectDeriv v r := by
  rw [wittSemiDirectDeriv, wittDeriv_add_left, wittInr_add]; rfl

@[simp] theorem wittSemiDirectDeriv_smul_left (c : K) (u : Fin n → K) (r : Fin n → ℤ) :
    wittSemiDirectDeriv (c • u) r = c • wittSemiDirectDeriv u r := by
  rw [wittSemiDirectDeriv, wittDeriv_smul_left, wittInr_smul]; rfl

/-- Decomposition of `wittSemiDirectDeriv u r` in the coordinate basis
`wittSemiDirectBasisDeriv i r`. -/
theorem wittSemiDirectDeriv_eq_sum (u : Fin n → K) (r : Fin n → ℤ) :
    wittSemiDirectDeriv u r = ∑ i : Fin n, u i • wittSemiDirectBasisDeriv i r := by
  rw [wittSemiDirectDeriv, wittDeriv_eq_sum]
  change LieAlgebra.SemiDirectSum.inr (wittDerivLieHom K n) _ = _
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_smul]; rfl

theorem lie_wittInl (a b : AddMonoidAlgebra K (Fin n → ℤ)) :
    ⁅wittInl a, wittInl b⁆ = 0 := by
  change ⁅LieAlgebra.SemiDirectSum.inl (wittDerivLieHom K n) a,
    LieAlgebra.SemiDirectSum.inl (wittDerivLieHom K n) b⁆ = 0
  rw [← LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_comm, sub_self, _root_.map_zero]

theorem lie_wittInr
    (D₁ D₂ : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    ⁅wittInr D₁, wittInr D₂⁆ = wittInr ⁅D₁, D₂⁆ :=
  (LieHom.map_lie (LieAlgebra.SemiDirectSum.inr (wittDerivLieHom K n)) D₁ D₂).symm

theorem lie_wittInr_wittInl
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ)))
    (a : AddMonoidAlgebra K (Fin n → ℤ)) :
    ⁅wittInr D, wittInl a⁆ = wittInl (D a) := by
  ext <;> simp [wittInr, wittInl]

theorem lie_wittInl_wittInr
    (a : AddMonoidAlgebra K (Fin n → ℤ))
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ))) :
    ⁅wittInl a, wittInr D⁆ = -wittInl (D a) := by
  rw [← lie_skew, lie_wittInr_wittInl]

theorem lie_wittSemiDirectDeriv_wittMonomial (u : Fin n → K) (r s : Fin n → ℤ) :
    ⁅wittSemiDirectDeriv u r, wittMonomial (K := K) s⁆ =
      (u ⬝ᵥ fun i ↦ (s i : K)) • wittMonomial (K := K) (r + s) := by
  change ⁅wittInr (wittDeriv u r), wittInl (AddMonoidAlgebra.single s 1)⁆ =
    (u ⬝ᵥ fun i ↦ (s i : K)) • wittInl (AddMonoidAlgebra.single (r + s) 1)
  rw [lie_wittInr_wittInl, wittDeriv_apply_single, wittInl_smul]

theorem lie_wittSemiDirectBasisDeriv_wittMonomial (i : Fin n) (r s : Fin n → ℤ) :
    ⁅wittSemiDirectBasisDeriv (K := K) i r, wittMonomial (K := K) s⁆ =
      (s i : K) • wittMonomial (K := K) (r + s) := by
  change ⁅wittInr (wittBasisDeriv i r), wittInl (AddMonoidAlgebra.single s 1)⁆ =
    (s i : K) • wittInl (AddMonoidAlgebra.single (r + s) 1)
  rw [lie_wittInr_wittInl, wittBasisDeriv_apply_single, wittInl_smul]

theorem lie_wittSemiDirectDeriv (u v : Fin n → K) (r s : Fin n → ℤ) :
    ⁅wittSemiDirectDeriv u r, wittSemiDirectDeriv v s⁆ =
      wittSemiDirectDeriv
        ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u) (r + s) := by
  change ⁅wittInr (wittDeriv u r), wittInr (wittDeriv v s)⁆ =
    wittInr (wittDeriv ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u) (r + s))
  rw [lie_wittInr, lie_wittDeriv]

theorem lie_wittSemiDirectBasisDeriv (i j : Fin n) (r s : Fin n → ℤ) :
    ⁅wittSemiDirectBasisDeriv (K := K) i r, wittSemiDirectBasisDeriv (K := K) j s⁆ =
      (s i : K) • wittSemiDirectBasisDeriv (K := K) j (r + s) -
        (r j : K) • wittSemiDirectBasisDeriv (K := K) i (r + s) := by
  change ⁅wittInr (wittBasisDeriv i r), wittInr (wittBasisDeriv j s)⁆ =
    (s i : K) • wittInr (wittBasisDeriv j (r + s)) -
      (r j : K) • wittInr (wittBasisDeriv i (r + s))
  rw [lie_wittInr, lie_wittBasisDeriv, wittInr_sub, wittInr_smul, wittInr_smul]

/-- The identity monomial $t^0$ is central in `wittSemiDirect K n`. -/
theorem wittMonomial_zero_mem_center :
    wittMonomial (0 : Fin n → ℤ) ∈ LieAlgebra.center K (wittSemiDirect K n) := by
  refine (LieModule.mem_maxTrivSubmodule K (wittSemiDirect K n) (wittSemiDirect K n) _).mpr
    fun y ↦ ?_
  have hy : y = wittInl y.left + wittInr y.right := by
    ext <;> simp [wittInl, wittInr]
  have h1 : wittMonomial (0 : Fin n → ℤ) = wittInl (1 : AddMonoidAlgebra K (Fin n → ℤ)) := by
    rw [wittMonomial, ← AddMonoidAlgebra.one_def]
  rw [hy, h1, add_lie, lie_wittInl, lie_wittInr_wittInl, map_one_eq_zero, wittInl_zero, add_zero]

end SemiDirectLemmas

section Cartan

/-- The Cartan subalgebra $H = K t^0 \oplus \mathfrak{h}$ of `wittSemiDirect K n`, spanned by the
central monomial $t^0$ and the image of `wittCartan K n`. -/
noncomputable def wittSemiDirectCartan (K : Type*) (n : ℕ) [CommRing K] :
    LieSubalgebra K (wittSemiDirect K n) :=
  LieSubalgebra.lieSpan K (wittSemiDirect K n) {wittMonomial 0} ⊔
    (wittCartan K n).map (LieAlgebra.SemiDirectSum.inr (wittDerivLieHom K n))

@[simp] theorem wittMonomial_zero_mem_wittSemiDirectCartan (K : Type*) (n : ℕ) [CommRing K] :
    wittMonomial (0 : Fin n → ℤ) ∈ wittSemiDirectCartan K n :=
  (le_sup_left : _ ≤ wittSemiDirectCartan K n) (LieSubalgebra.subset_lieSpan (Set.mem_singleton _))

@[simp] theorem wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan {K : Type*} {n : ℕ} [CommRing K]
    (u : Fin n → K) : wittSemiDirectDeriv u 0 ∈ wittSemiDirectCartan K n :=
  (le_sup_right : _ ≤ wittSemiDirectCartan K n)
    ⟨wittDeriv u 0, wittDeriv_zero_mem_wittCartan u, rfl⟩

@[simp] theorem wittSemiDirectBasisDeriv_zero_mem_wittSemiDirectCartan {K : Type*} {n : ℕ}
    [CommRing K] (i : Fin n) :
    wittSemiDirectBasisDeriv (K := K) i 0 ∈ wittSemiDirectCartan K n :=
  (le_sup_right : _ ≤ wittSemiDirectCartan K n)
    ⟨wittBasisDeriv i 0, wittBasisDeriv_zero_mem_wittCartan i, rfl⟩

/-- Elements of `wittSemiDirectCartan K n` are precisely sums $c t^0 + D(u, 0)$. -/
theorem mem_wittSemiDirectCartan_iff {K : Type*} {n : ℕ} [CommRing K] {x : wittSemiDirect K n} :
    x ∈ wittSemiDirectCartan K n ↔
      ∃ (c : K) (u : Fin n → K), c • wittMonomial 0 + wittSemiDirectDeriv u 0 = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, u, hcu⟩ ↦ hcu ▸ (wittSemiDirectCartan K n).add_mem
    ((wittSemiDirectCartan K n).smul_mem c (wittMonomial_zero_mem_wittSemiDirectCartan K n))
    (wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u)⟩
  let H : LieSubalgebra K (wittSemiDirect K n) :=
    { carrier := {y | ∃ (c : K) (u : Fin n → K), c • wittMonomial 0 + wittSemiDirectDeriv u 0 = y}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := fun ⟨c₁, u₁, h₁⟩ ⟨c₂, u₂, h₂⟩ ↦
        ⟨c₁ + c₂, u₁ + u₂, by
          rw [add_smul, wittSemiDirectDeriv_add_left, ← h₁, ← h₂]; abel⟩
      smul_mem' := fun a _ ⟨c, u, h⟩ ↦
        ⟨a * c, a • u, by
          rw [mul_smul, wittSemiDirectDeriv_smul_left, ← h, smul_add]⟩
      lie_mem' := fun {y₁ y₂} ⟨c₁, u₁, h₁⟩ ⟨c₂, u₂, h₂⟩ ↦
        ⟨0, 0, by
          have hz2 : ⁅wittSemiDirectDeriv (K := K) u₂ 0, wittMonomial (K := K) 0⁆ = 0 :=
            (LieModule.mem_maxTrivSubmodule K (wittSemiDirect K n) (wittSemiDirect K n) _).mp
              wittMonomial_zero_mem_center _
          have hz1 : ⁅wittMonomial (K := K) (0 : Fin n → ℤ),
              wittSemiDirectDeriv (K := K) u₂ 0⁆ = 0 := by
            rw [← lie_skew]
            exact neg_eq_zero.mpr hz2
          have hz3 : ⁅wittSemiDirectDeriv (K := K) u₁ 0, wittMonomial (K := K) 0⁆ = 0 :=
            (LieModule.mem_maxTrivSubmodule K (wittSemiDirect K n) (wittSemiDirect K n) _).mp
              wittMonomial_zero_mem_center _
          rw [zero_smul, wittSemiDirectDeriv_zero_left, zero_add, ← h₁, ← h₂, add_lie, lie_add,
            lie_add, smul_lie, lie_smul, lie_smul, smul_lie, lie_self, hz1, hz3,
            lie_wittSemiDirectDeriv]
          simp⟩ }
  have hle : wittSemiDirectCartan K n ≤ H := by
    refine sup_le (LieSubalgebra.lieSpan_le.mpr ?_) ?_
    · rintro _ rfl
      exact ⟨1, 0, by simp⟩
    · rintro _ ⟨D, hD, rfl⟩
      obtain ⟨u, rfl⟩ := mem_wittCartan_iff.mp hD
      exact ⟨0, u, by simp [wittSemiDirectDeriv]⟩
  exact hle hx

/-- The Cartan subalgebra `wittSemiDirectCartan K n` is abelian. -/
theorem instIsLieAbelian_wittSemiDirectCartan (K : Type*) (n : ℕ) [CommRing K] :
    IsLieAbelian (wittSemiDirectCartan K n) :=
  ⟨fun x y ↦ Subtype.ext <| by
    obtain ⟨c₁, u₁, h₁⟩ := mem_wittSemiDirectCartan_iff.mp x.property
    obtain ⟨c₂, u₂, h₂⟩ := mem_wittSemiDirectCartan_iff.mp y.property
    have hz2 : ⁅wittSemiDirectDeriv (K := K) u₂ 0, wittMonomial (K := K) 0⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule K (wittSemiDirect K n) (wittSemiDirect K n) _).mp
        wittMonomial_zero_mem_center _
    have hz1 : ⁅wittMonomial (K := K) (0 : Fin n → ℤ),
        wittSemiDirectDeriv (K := K) u₂ 0⁆ = 0 := by
      rw [← lie_skew]
      exact neg_eq_zero.mpr hz2
    have hz3 : ⁅wittSemiDirectDeriv (K := K) u₁ 0, wittMonomial (K := K) 0⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule K (wittSemiDirect K n) (wittSemiDirect K n) _).mp
        wittMonomial_zero_mem_center _
    change ⁅(x : wittSemiDirect K n), (y : wittSemiDirect K n)⁆ = 0
    rw [← h₁, ← h₂, add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_smul, smul_lie, lie_self,
      hz1, hz3, lie_wittSemiDirectDeriv]
    simp⟩

end Cartan

section AssociativeModules

/-- A `wittSemiDirect K n`-module is associative-compatible if the canonical inclusion of the
Laurent polynomial algebra $A = K[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$ acts through its associative
module action: `⁅wittInl a, v⁆ = a • v`. -/
class IsAssociativeWittSemiDirectModule (K : Type*) (n : ℕ) (V : Type*)
    [CommRing K] [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
    [LieRingModule (wittSemiDirect K n) V]
    [LieModule K (wittSemiDirect K n) V] : Prop where
  wittInl_lie (a : AddMonoidAlgebra K (Fin n → ℤ)) (v : V) : ⁅wittInl a, v⁆ = a • v

section LieConsequences

variable {K : Type*} {n : ℕ} {V : Type*} [CommRing K] [AddCommGroup V]
  [LieRingModule (wittSemiDirect K n) V]

/-- Leibniz rule for the action of `wittInr D` and `wittInl a` on any `wittSemiDirect K n`-module.
-/
theorem wittInr_lie_wittInl_lie
    (D : Derivation K (AddMonoidAlgebra K (Fin n → ℤ)) (AddMonoidAlgebra K (Fin n → ℤ)))
    (a : AddMonoidAlgebra K (Fin n → ℤ)) (v : V) :
    ⁅wittInr D, ⁅wittInl a, v⁆⁆ = ⁅wittInl (D a), v⁆ + ⁅wittInl a, ⁅wittInr D, v⁆⁆ := by
  rw [leibniz_lie, lie_wittInr_wittInl]

end LieConsequences

section AssociativeConsequences

variable {K : Type*} {n : ℕ} {V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [LieRingModule (wittSemiDirect K n) V] [LieModule K (wittSemiDirect K n) V]
  [IsAssociativeWittSemiDirectModule K n V]

/-- On an associative-compatible module, `wittMonomial r` acts by scalar multiplication by
`AddMonoidAlgebra.single r 1`. -/
theorem lie_wittMonomial_eq_smul (r : Fin n → ℤ) (v : V) :
    ⁅wittMonomial (K := K) r, v⁆ = AddMonoidAlgebra.single r (1 : K) • v :=
  IsAssociativeWittSemiDirectModule.wittInl_lie (AddMonoidAlgebra.single r 1) v

/-- On an associative-compatible module, the central monomial $t^0$ acts as the identity. -/
@[simp] theorem wittMonomial_zero_lie (v : V) :
    ⁅wittMonomial (K := K) (0 : Fin n → ℤ), v⁆ = v := by
  rw [lie_wittMonomial_eq_smul, ← AddMonoidAlgebra.one_def, one_smul]

/-- Composition of monomial actions on an associative-compatible module adds exponents. -/
theorem wittMonomial_lie_wittMonomial_lie (r s : Fin n → ℤ) (v : V) :
    ⁅wittMonomial (K := K) r, ⁅wittMonomial (K := K) s, v⁆⁆ =
      ⁅wittMonomial (K := K) (r + s), v⁆ := by
  rw [lie_wittMonomial_eq_smul, lie_wittMonomial_eq_smul, lie_wittMonomial_eq_smul,
    ← mul_smul, AddMonoidAlgebra.single_mul_single, one_mul]

end AssociativeConsequences

end AssociativeModules

section Weights

/-- The Cartan weight functional on `wittSemiDirectCartan K n` associated with `α : Fin n → K`,
sending $c t^0 + D(u, 0)$ to $c + u \cdot \alpha$. -/
noncomputable def wittCartanWeight (K : Type*) (n : ℕ) [CommRing K] (α : Fin n → K) :
    Module.Dual K (wittSemiDirectCartan K n) where
  toFun x := AddMonoidAlgebra.evalOneAlgHom K n x.val.left +
    ∑ i : Fin n, (wittDerivBasis K n).repr x.val.right (i, 0) * α i
  map_add' x y := by
    change AddMonoidAlgebra.evalOneAlgHom K n (x.val.left + y.val.left) +
        ∑ i : Fin n, (wittDerivBasis K n).repr (x.val.right + y.val.right) (i, 0) * α i = _
    simp only [_root_.map_add, FunLike.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    change AddMonoidAlgebra.evalOneAlgHom K n (c • x.val.left) +
        ∑ i : Fin n, (wittDerivBasis K n).repr (c • x.val.right) (i, 0) * α i = _
    simp only [_root_.map_smul, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
      mul_assoc]
    rw [← Finset.mul_sum, mul_add]

theorem wittCartanWeight_apply_mk {K : Type*} {n : ℕ} [CommRing K] (α : Fin n → K)
    (c : K) (u : Fin n → K)
    (hx : c • wittMonomial 0 + wittSemiDirectDeriv u 0 ∈ wittSemiDirectCartan K n) :
    wittCartanWeight K n α ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hx⟩ = c + (u ⬝ᵥ α) := by
  have hleft : (c • wittMonomial (0 : Fin n → ℤ) + wittSemiDirectDeriv u 0).left =
      c • AddMonoidAlgebra.single 0 (1 : K) := by
    simp [wittMonomial, wittSemiDirectDeriv]
  have hright : (c • wittMonomial (0 : Fin n → ℤ) + wittSemiDirectDeriv u 0).right =
      wittDeriv u 0 := by
    simp [wittMonomial, wittSemiDirectDeriv]
  change AddMonoidAlgebra.evalOneAlgHom K n
      (c • wittMonomial (0 : Fin n → ℤ) + wittSemiDirectDeriv u 0).left +
    ∑ i : Fin n, (wittDerivBasis K n).repr
      (c • wittMonomial (0 : Fin n → ℤ) + wittSemiDirectDeriv u 0).right (i, 0) * α i =
    c + (u ⬝ᵥ α)
  rw [hleft, hright, _root_.map_smul, AddMonoidAlgebra.evalOneAlgHom_single, smul_eq_mul, mul_one]
  congr 1
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [wittDerivBasis_repr_apply, wittDeriv_apply_single, AddMonoidAlgebra.smul_single,
    smul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single, zero_add, add_zero, Finsupp.single_eq_same]
  simp only [dotProduct]
  rw [Fintype.sum_eq_single i fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
  simp

@[simp] theorem wittCartanWeight_apply_wittMonomial_zero {K : Type*} {n : ℕ} [CommRing K]
    (α : Fin n → K) :
    wittCartanWeight K n α
        ⟨wittMonomial 0, wittMonomial_zero_mem_wittSemiDirectCartan K n⟩ = 1 := by
  have h0 : wittMonomial (K := K) (0 : Fin n → ℤ) =
      (1 : K) • wittMonomial (K := K) 0 + wittSemiDirectDeriv 0 0 := by
    rw [one_smul, wittSemiDirectDeriv_zero_left, add_zero]
  have h : (⟨wittMonomial (0 : Fin n → ℤ), wittMonomial_zero_mem_wittSemiDirectCartan K n⟩ :
      wittSemiDirectCartan K n) =
      ⟨(1 : K) • wittMonomial 0 + wittSemiDirectDeriv 0 0,
        h0 ▸ wittMonomial_zero_mem_wittSemiDirectCartan K n⟩ :=
    Subtype.ext h0
  rw [h, wittCartanWeight_apply_mk]
  simp

@[simp] theorem wittCartanWeight_apply_wittSemiDirectDeriv_zero {K : Type*} {n : ℕ} [CommRing K]
    (α : Fin n → K) (u : Fin n → K) :
    wittCartanWeight K n α
        ⟨wittSemiDirectDeriv u 0, wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u⟩ =
      u ⬝ᵥ α := by
  have h0 : wittSemiDirectDeriv (K := K) u 0 =
      (0 : K) • wittMonomial (K := K) 0 + wittSemiDirectDeriv u 0 := by
    rw [zero_smul, zero_add]
  have h : (⟨wittSemiDirectDeriv u 0, wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u⟩ :
      wittSemiDirectCartan K n) =
      ⟨(0 : K) • wittMonomial 0 + wittSemiDirectDeriv u 0,
        h0 ▸ wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan u⟩ :=
    Subtype.ext h0
  rw [h, wittCartanWeight_apply_mk]
  simp

@[simp] theorem wittCartanWeight_apply_wittSemiDirectBasisDeriv_zero {K : Type*} {n : ℕ}
    [CommRing K] (α : Fin n → K) (i : Fin n) :
    wittCartanWeight K n α
        ⟨wittSemiDirectBasisDeriv i 0, wittSemiDirectBasisDeriv_zero_mem_wittSemiDirectCartan i⟩ =
      α i := by
  have h : (⟨wittSemiDirectBasisDeriv (K := K) i 0,
        wittSemiDirectBasisDeriv_zero_mem_wittSemiDirectCartan i⟩ :
      wittSemiDirectCartan K n) =
      ⟨wittSemiDirectDeriv (Pi.single i 1) 0,
        wittSemiDirectDeriv_zero_mem_wittSemiDirectCartan _⟩ :=
    Subtype.ext (congrArg wittInr (wittBasisDeriv_def i 0))
  rw [h, wittCartanWeight_apply_wittSemiDirectDeriv_zero, single_dotProduct, one_mul]

/-- The map `α ↦ wittCartanWeight K n α` is injective. -/
theorem wittCartanWeight_injective (K : Type*) (n : ℕ) [CommRing K] :
    Function.Injective (wittCartanWeight K n) := by
  intro α β h
  ext i
  have hi := DFunLike.congr_fun h
    ⟨wittSemiDirectBasisDeriv (K := K) i 0,
      wittSemiDirectBasisDeriv_zero_mem_wittSemiDirectCartan (K := K) i⟩
  simpa using hi

private theorem lie_wittMonomial_weight {K : Type*} {n : ℕ} [CommRing K]
    (r : Fin n → ℤ) (x : wittSemiDirectCartan K n) :
    ⁅(x : wittSemiDirect K n), wittMonomial (K := K) r⁆ =
      (wittCartanWeight K n (fun i ↦ (r i : K)) x -
        wittCartanWeight K n 0 x) • wittMonomial (K := K) r := by
  obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp x.property
  have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ x.property⟩ :=
      Subtype.ext hcu.symm
  have hz : ⁅wittMonomial (0 : Fin n → ℤ), wittMonomial (K := K) r⁆ = 0 := lie_wittInl _ _
  rw [hx, wittCartanWeight_apply_mk, wittCartanWeight_apply_mk, dotProduct_zero, add_zero,
    add_sub_cancel_left, add_lie, smul_lie, hz, smul_zero, zero_add,
    lie_wittSemiDirectDeriv_wittMonomial, zero_add]

section WeightShift

variable {K : Type*} {n : ℕ} {V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [LieRingModule (wittSemiDirect K n) V] [LieModule K (wittSemiDirect K n) V]

/-- Multiplication by $t^r$ shifts a Cartan weight vector of weight $\alpha$ to one of weight
$\alpha + r$. -/
theorem lie_wittMonomial_mem_weightSpace {α : Fin n → K} {v : V}
    (hv : v ∈ LieModule.weightSpace V (wittCartanWeight K n α)) (r : Fin n → ℤ) :
    ⁅wittMonomial (K := K) r, v⁆ ∈
      LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (r i : K))) := by
  have hshift :
      (⇑(wittCartanWeight K n (fun i ↦ (r i : K)) - wittCartanWeight K n 0) +
        ⇑(wittCartanWeight K n α)) =
      ⇑(wittCartanWeight K n (α + fun i ↦ (r i : K))) := by
    ext x
    obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp x.property
    have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ x.property⟩ :=
        Subtype.ext hcu.symm
    simp only [hx, Pi.add_apply, LinearMap.sub_apply, wittCartanWeight_apply_mk, dotProduct_zero,
      add_zero, dotProduct_add]
    ring
  rw [← hshift]
  exact TauCeti.lie_mem_weightSpace_of_mem_weightSpace
    (fun x ↦ lie_wittMonomial_weight r x) hv

variable [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
  [IsAssociativeWittSemiDirectModule K n V]

/-- Action by `wittMonomial r` induces a `K`-linear isomorphism between the weight spaces of
`wittCartanWeight K n α` and `wittCartanWeight K n (α + r)`. -/
noncomputable def wittWeightSpaceEquiv (α : Fin n → K) (r : Fin n → ℤ) :
    LieModule.weightSpace V (wittCartanWeight K n α) ≃ₗ[K]
      LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (r i : K))) where
  toFun v := ⟨⁅wittMonomial (K := K) r, (v : V)⁆, lie_wittMonomial_mem_weightSpace v.property r⟩
  map_add' _ _ := Subtype.ext (lie_add _ _ _)
  map_smul' _ _ := Subtype.ext (lie_smul _ _ _)
  invFun w := ⟨⁅wittMonomial (K := K) (-r), (w : V)⁆, by
    have hα : (α + fun i ↦ (r i : K)) + (fun i ↦ ((-r) i : K)) = α := by
      ext i; simp
    conv_lhs => rw [← hα]
    exact lie_wittMonomial_mem_weightSpace w.property (-r)⟩
  left_inv v := Subtype.ext <| by
    dsimp only
    rw [wittMonomial_lie_wittMonomial_lie, neg_add_cancel, wittMonomial_zero_lie]
  right_inv w := Subtype.ext <| by
    dsimp only
    rw [wittMonomial_lie_wittMonomial_lie, add_neg_cancel, wittMonomial_zero_lie]

@[simp] theorem wittWeightSpaceEquiv_apply (α : Fin n → K) (r : Fin n → ℤ)
    (v : LieModule.weightSpace V (wittCartanWeight K n α)) :
    (wittWeightSpaceEquiv α r v : V) = ⁅wittMonomial (K := K) r, (v : V)⁆ := (rfl)

@[simp] theorem wittWeightSpaceEquiv_symm_apply (α : Fin n → K) (r : Fin n → ℤ)
    (w : LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (r i : K)))) :
    ((wittWeightSpaceEquiv α r).symm w : V) = ⁅wittMonomial (K := K) (-r), (w : V)⁆ := (rfl)

/-- All $\mathbb{Z}^n$-shifted weight spaces have the same dimension over `K`. -/
theorem finrank_weightSpace_wittCartanWeight_add (α : Fin n → K) (r : Fin n → ℤ) :
    Module.finrank K (LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (r i : K)))) =
      Module.finrank K (LieModule.weightSpace V (wittCartanWeight K n α)) :=
  (wittWeightSpaceEquiv (V := V) α r).symm.finrank_eq

end WeightShift

section IrreducibleWeightDecomposition

private theorem lie_wittSemiDirectBasisDeriv_mem_weightSpace {K : Type*} {n : ℕ} {V : Type*}
    [CommRing K] [AddCommGroup V] [Module K V]
    [LieRingModule (wittSemiDirect K n) V] [LieModule K (wittSemiDirect K n) V]
    {α : Fin n → K} {v : V}
    (hv : v ∈ LieModule.weightSpace V (wittCartanWeight K n α))
    (i : Fin n) (r : Fin n → ℤ) :
    ⁅wittSemiDirectBasisDeriv (K := K) i r, v⁆ ∈
      LieModule.weightSpace V (wittCartanWeight K n (α + fun j ↦ (r j : K))) := by
  have had : ∀ x : wittSemiDirectCartan K n,
      ⁅(x : wittSemiDirect K n), wittSemiDirectBasisDeriv (K := K) i r⁆ =
        (wittCartanWeight K n (fun j ↦ (r j : K)) x - wittCartanWeight K n 0 x) •
          wittSemiDirectBasisDeriv (K := K) i r := fun x ↦ by
    obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp x.property
    have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ x.property⟩ :=
        Subtype.ext hcu.symm
    have hz : ⁅wittMonomial (K := K) (0 : Fin n → ℤ),
        wittSemiDirectBasisDeriv (K := K) i r⁆ = 0 := by
      rw [← lie_skew, lie_wittSemiDirectBasisDeriv_wittMonomial, Pi.zero_apply, Int.cast_zero,
        zero_smul, neg_zero]
    have hdef : wittSemiDirectBasisDeriv (K := K) i r =
        wittSemiDirectDeriv (Pi.single i 1) r :=
      congrArg wittInr (wittBasisDeriv_def i r)
    rw [hx, wittCartanWeight_apply_mk, wittCartanWeight_apply_mk, dotProduct_zero, add_zero,
      add_sub_cancel_left, add_lie, smul_lie, hz, smul_zero, zero_add, hdef,
      lie_wittSemiDirectDeriv, zero_add]
    have hdot0 : ((Pi.single i (1 : K)) ⬝ᵥ fun j ↦ ((0 : Fin n → ℤ) j : K)) = 0 := by simp
    rw [hdot0, zero_smul, sub_zero, wittSemiDirectDeriv_smul_left]
  have hshift :
      (⇑(wittCartanWeight K n (fun j ↦ (r j : K)) - wittCartanWeight K n 0) +
        ⇑(wittCartanWeight K n α)) =
      ⇑(wittCartanWeight K n (α + fun j ↦ (r j : K))) := by
    ext x
    obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp x.property
    have hx : x = ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ x.property⟩ :=
        Subtype.ext hcu.symm
    simp only [hx, Pi.add_apply, LinearMap.sub_apply, wittCartanWeight_apply_mk, dotProduct_zero,
      add_zero, dotProduct_add]
    ring
  rw [← hshift]
  exact TauCeti.lie_mem_weightSpace_of_mem_weightSpace had hv

/-- An irreducible associative-compatible weight module over `wittSemiDirect K n` in characteristic
zero decomposes into an internal direct sum of $\mathbb{Z}^n$-shifted weight spaces of equal
dimension. -/
theorem exists_wittCartanWeight_isInternal_weightSpace
    {K : Type*} {n : ℕ} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ)) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ)) V]
    [LieRingModule (wittSemiDirect K n) V] [LieModule K (wittSemiDirect K n) V]
    [IsAssociativeWittSemiDirectModule K n V]
    [LieModule.IsIrreducible K (wittSemiDirect K n) V]
    [DecidableEq (Module.Dual K (wittSemiDirectCartan K n))]
    (hdir : DirectSum.IsInternal
      (fun lam : Module.Dual K (wittSemiDirectCartan K n) ↦ LieModule.weightSpace V lam)) :
    ∃ α : Fin n → K,
      DirectSum.IsInternal
        (fun m : Fin n → ℤ ↦
          LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))) ∧
      ∀ m : Fin n → ℤ,
        Module.finrank K
            (LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))) =
          Module.finrank K (LieModule.weightSpace V (wittCartanWeight K n α)) := by
  have hnt : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (wittSemiDirect K n) V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨x₀, hx₀⟩ := hdir.2 v₀
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ hv₀ (by rw [← hx₀, h, _root_.map_zero])
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀, x₀ lam₀ ≠ 0 := by
    by_contra! h
    exact hx₀_ne (DFinsupp.ext h)
  set w₀ : V := (x₀ lam₀ : V)
  have hw₀_ne : w₀ ≠ 0 := Subtype.coe_ne_coe.mpr hlam₀
  have hw₀_mem : w₀ ∈ LieModule.weightSpace V lam₀ := (x₀ lam₀).property
  have hlam₀_one :
      lam₀ ⟨wittMonomial 0, wittMonomial_zero_mem_wittSemiDirectCartan K n⟩ = 1 := by
    have h1 : lam₀ ⟨wittMonomial 0, wittMonomial_zero_mem_wittSemiDirectCartan K n⟩ • w₀ =
        (1 : K) • w₀ := by
      have h2 := (LieModule.mem_weightSpace lam₀ w₀).mp hw₀_mem
        ⟨wittMonomial 0, wittMonomial_zero_mem_wittSemiDirectCartan K n⟩
      rw [LieSubalgebra.coe_bracket_of_module, wittMonomial_zero_lie] at h2
      rw [← h2, one_smul]
    exact smul_left_injective K hw₀_ne h1
  let α : Fin n → K := fun i ↦
    lam₀ ⟨wittSemiDirectBasisDeriv i 0, wittSemiDirectBasisDeriv_zero_mem_wittSemiDirectCartan i⟩
  have hlam₀_eq : lam₀ = wittCartanWeight K n α := by
    ext y
    obtain ⟨c, u, hcu⟩ := mem_wittSemiDirectCartan_iff.mp y.property
    have hy : y = c • ⟨wittMonomial 0, wittMonomial_zero_mem_wittSemiDirectCartan K n⟩ +
        ∑ i : Fin n, u i •
          ⟨wittSemiDirectBasisDeriv i 0,
            wittSemiDirectBasisDeriv_zero_mem_wittSemiDirectCartan i⟩ := by
      apply Subtype.ext
      push_cast
      rw [← wittSemiDirectDeriv_eq_sum]
      exact hcu.symm
    conv_lhs => rw [hy]
    rw [_root_.map_add, _root_.map_smul, _root_.map_sum, hlam₀_one, smul_eq_mul, mul_one]
    have hy2 : y = ⟨c • wittMonomial 0 + wittSemiDirectDeriv u 0, hcu ▸ y.property⟩ :=
        Subtype.ext hcu.symm
    rw [hy2, wittCartanWeight_apply_mk]
    simp only [LinearMap.map_smul, smul_eq_mul, dotProduct]
    rfl
  have hw₀_α : w₀ ∈ LieModule.weightSpace V (wittCartanWeight K n α) := hlam₀_eq ▸ hw₀_mem
  let W : (Fin n → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (wittCartanWeight K n (α + fun i ↦ (m i : K)))).toSubmodule
  have hφ_inj : Function.Injective
      (fun m : Fin n → ℤ ↦ wittCartanWeight K n (α + fun i ↦ (m i : K))) := by
    intro m₁ m₂ hm
    have h1 := wittCartanWeight_injective K n hm
    ext i
    have hi : α i + (m₁ i : K) = α i + (m₂ i : K) := congrFun h1 i
    exact Int.cast_injective (add_left_cancel hi)
  have hindep : iSupIndep W :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hdir).1.comp hφ_inj
  have hshift_eq : ∀ (m r : Fin n → ℤ),
      (α + fun i ↦ (m i : K)) + (fun i ↦ (r i : K)) =
        α + fun i ↦ ((m + r) i : K) := fun m r ↦ by
    ext i; simp [add_assoc]
  let S : Submodule K V := ⨆ m : Fin n → ℤ, W m
  have hlie_W : ∀ (x : wittSemiDirect K n) (m : Fin n → ℤ) (v : V),
      v ∈ W m → ⁅x, v⁆ ∈ S := by
    intro x m v hv
    have hx_split : x = wittInl x.left + wittInr x.right := by ext <;> simp [wittInl, wittInr]
    rw [hx_split, add_lie]
    refine S.add_mem ?_ ?_
    · induction x.left using AddMonoidAlgebra.induction_linear with
      | zero => rw [wittInl_zero, zero_lie]; exact S.zero_mem
      | add a b ha hb => rw [wittInl_add, add_lie]; exact S.add_mem ha hb
      | single r c =>
        have hsingle : AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsingle, wittInl_smul, smul_lie]
        refine S.smul_mem c (Submodule.mem_iSup_of_mem (m + r) ?_)
        dsimp only [W]
        refine SetLike.mem_coe.mpr ?_
        rw [← hshift_eq m r]
        exact lie_wittMonomial_mem_weightSpace (SetLike.mem_coe.mp hv) r
    · rw [eq_sum_smul_wittBasisDeriv_zero x.right]
      have hsum : ∀ s : Finset (Fin n),
          ⁅wittInr (∑ i ∈ s,
              (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                x.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                wittBasisDeriv (K := K) i 0), v⁆ ∈ S := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty =>
          rw [Finset.sum_empty, wittInr_zero (K := K) (n := n), zero_lie]
          exact S.zero_mem
        | cons i s _ ih =>
          rw [Finset.sum_cons, wittInr_add, add_lie]
          refine S.add_mem ?_ ih
          set f : AddMonoidAlgebra K (Fin n → ℤ) :=
            AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
              x.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)
          induction f using AddMonoidAlgebra.induction_linear with
          | zero =>
            rw [zero_smul, wittInr_zero (K := K) (n := n), zero_lie]
            exact S.zero_mem
          | add a b ha hb => rw [add_smul, wittInr_add, add_lie]; exact S.add_mem ha hb
          | single r c =>
            rw [single_smul_wittBasisDeriv, add_zero, wittInr_smul (K := K) (n := n), smul_lie]
            refine S.smul_mem c (Submodule.mem_iSup_of_mem (m + r) ?_)
            dsimp only [W]
            refine SetLike.mem_coe.mpr ?_
            rw [← hshift_eq m r]
            exact lie_wittSemiDirectBasisDeriv_mem_weightSpace (SetLike.mem_coe.mp hv) i r
      exact hsum Finset.univ
  let N : LieSubmodule K (wittSemiDirect K n) V :=
    { toSubmodule := S
      lie_mem := fun {x v} hv ↦ by
        induction hv using Submodule.iSup_induction' with
        | mem m u hu => exact hlie_W x m u hu
        | zero => simp
        | add u₁ u₂ _ _ hu₁ hu₂ => rw [lie_add]; exact S.add_mem hu₁ hu₂ }
  have hw₀_N : w₀ ∈ N := by
    refine Submodule.mem_iSup_of_mem 0 ?_
    dsimp only [W]
    refine SetLike.mem_coe.mpr ?_
    have h0 : α + (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : K)) = α := by ext; simp
    rw [h0]
    exact hw₀_α
  have hN_ne_bot : N ≠ ⊥ := fun hbot ↦ hw₀_ne (by simpa [hbot] using hw₀_N)
  have hN_top : N = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left hN_ne_bot
  have hsup_top : ⨆ m : Fin n → ℤ, W m = ⊤ := congrArg LieSubmodule.toSubmodule hN_top
  refine ⟨α, ?_, fun m ↦ finrank_weightSpace_wittCartanWeight_add α m⟩
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨hindep, hsup_top⟩

end IrreducibleWeightDecomposition

end Weights

end Derivation
