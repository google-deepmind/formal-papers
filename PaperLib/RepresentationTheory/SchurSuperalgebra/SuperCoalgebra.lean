module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Odd-Square-Free Orbits, Degree-r Supercoalgebra Modules, and Parity Gradings

This module develops the $\Sigma_r$-orbit combinatorics of odd-square-free bimultiindices over an
arbitrary index type $\alpha$ equipped with a parity predicate $\mathrm{isOdd} : \alpha \to
\mathrm{Bool}$, constructs the underlying free $R$-module of the degree-$r$ matrix supercoalgebra
$A(\alpha, r)_R$ and its convolution dual Schur superalgebra $S(\alpha, r)_R$ over a commutative
semiring $R$, defines the Kronecker counit $\epsilon : A(\alpha, r)_R \to R$ and the canonical
$R$-linear equivalence $(\mathcal{O}_{\mathrm{osf}}(\alpha, r) \to R) \simeq_R S(\alpha, r)_R$,
and establishes the $\mathbb{Z}/2\mathbb{Z}$-parity grading and internal direct-sum decomposition
$A(\alpha, r)_R = A(\alpha, r)_{R, 0} \oplus A(\alpha, r)_{R, 1}$.

## Main declarations

- `SchurSuperalgebra.BimultiindexEquiv`, `SchurSuperalgebra.bimultiindexSetoid`,
  `SchurSuperalgebra.BimultiindexOrbit`, `SchurSuperalgebra.bimultiindexOrbitMk`: diagonal
  $\Sigma_r$-equivalence relation and orbit quotient $(\mathrm{Fin}\, r \to \alpha)^2 / \Sigma_r$.
- `SchurSuperalgebra.pairIsOdd`, `SchurSuperalgebra.IsOddSquareFree`,
  `SchurSuperalgebra.IsOddSquareFreeOrbit`, `SchurSuperalgebra.OddSquareFreeOrbit`,
  `SchurSuperalgebra.oddSquareFreeOrbitMk`: coordinate-pair parity and odd-square-free
  bimultiindices and $\Sigma_r$-orbits.
- `SchurSuperalgebra.SuperCoalgebra`, `SchurSuperalgebra.SuperCoalgebra.equivFinsupp`,
  `SchurSuperalgebra.SuperCoalgebra.basis`, `SchurSuperalgebra.SuperCoalgebra.liftOrbit`: the free
  $R$-module $A(\alpha, r)_R$ on odd-square-free $\Sigma_r$-orbits over a commutative semiring $R$,
  its canonical orbit basis, `Module.Free` instance, and universal linear extension map.
- `SchurSuperalgebra.barChi`, `SchurSuperalgebra.superCoalgebraCounitOnOrbit`,
  `SchurSuperalgebra.superCoalgebraCounit`: normal-ordered basis monomials $\bar{\chi}_{i,j}$ and
  the $R$-linear Kronecker counit $\epsilon : A(\alpha, r)_R \to R$.
- `SchurSuperalgebra`, `SchurSuperalgebra.schurOfOrbitFn`, `SchurSuperalgebra.schurOrbitFnEquiv`:
  the degree-$r$ Schur superalgebra $S(\alpha, r)_R$ via `TauCeti.ConvolutionDual` and the
  $R$-linear isomorphism $(\mathcal{O}_{\mathrm{osf}}(\alpha, r) \to R) \simeq_R S(\alpha, r)_R$.
- `SchurSuperalgebra.elemParity`, `SchurSuperalgebra.bimultiindexParity`,
  `SchurSuperalgebra.orbitParity`, `SchurSuperalgebra.superCoalgebraParitySubmodule`,
  `SchurSuperalgebra.schurParitySubmodule`: $\mathbb{Z}/2\mathbb{Z}$-parity functions and
  homogeneous parity submodules of $A(\alpha, r)_R$ and $S(\alpha, r)_R$.
- `SchurSuperalgebra.isInternal_superCoalgebraParitySubmodule`,
  `SchurSuperalgebra.iSup_superCoalgebraParitySubmodule_eq_top`,
  `SchurSuperalgebra.disjoint_superCoalgebraParitySubmodule`,
  `SchurSuperalgebra.counit_eq_zero_of_mem_odd`: internal direct-sum decomposition
  $A(\alpha, r)_R = A(\alpha, r)_{R, 0} \oplus A(\alpha, r)_{R, 1}$ and odd-component vanishing of
  the counit.
- `SchurSuperalgebra.exists_bimultiindexEquiv`, `SchurSuperalgebra.exists_not_bimultiindexEquiv`,
  `SchurSuperalgebra.exists_isOddSquareFree`, `SchurSuperalgebra.exists_not_isOddSquareFree`,
  `SchurSuperalgebra.exists_isOddSquareFreeOrbit`,
  `SchurSuperalgebra.exists_not_isOddSquareFreeOrbit`: domain-authentic nontrivial witnesses.

## References

* Di Wang, *Levi-type Schur-Sergeev duality for general linear super groups*, arXiv:2206.15213
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BimultiindexOrbits

namespace SchurSuperalgebra

variable {α : Type*} {r : ℕ}

/-- Two bimultiindices $(i, j), (k, l) \in (\mathrm{Fin}\, r \to \alpha)^2$ lie in the same
$\Sigma_r$-orbit if $(k, l) = (i \circ \pi, j \circ \pi)$ for some $\pi \in \Sigma_r$. -/
def BimultiindexEquiv (i j k l : Fin r → α) : Prop :=
  ∃ π : Equiv.Perm (Fin r), i ∘ π = k ∧ j ∘ π = l

/-- Characterization of `SchurSuperalgebra.BimultiindexEquiv` via permutation existence. -/
@[simp, grind =]
lemma bimultiindexEquiv_iff {i j k l : Fin r → α} :
    BimultiindexEquiv i j k l ↔ ∃ π : Equiv.Perm (Fin r), i ∘ π = k ∧ j ∘ π = l := Iff.rfl

/-- Reflexivity of `SchurSuperalgebra.BimultiindexEquiv`. -/
lemma BimultiindexEquiv.refl (i j : Fin r → α) : BimultiindexEquiv i j i j :=
  bimultiindexEquiv_iff.mpr ⟨1, rfl, rfl⟩

/-- Symmetry of `SchurSuperalgebra.BimultiindexEquiv`. -/
lemma BimultiindexEquiv.symm {i j k l : Fin r → α} (h : BimultiindexEquiv i j k l) :
    BimultiindexEquiv k l i j := by
  rcases h with ⟨π, rfl, rfl⟩; exact ⟨π.symm, by ext x; simp, by ext x; simp⟩

/-- Transitivity of `SchurSuperalgebra.BimultiindexEquiv`. -/
lemma BimultiindexEquiv.trans {i₁ j₁ i₂ j₂ i₃ j₃ : Fin r → α}
    (h₁ : BimultiindexEquiv i₁ j₁ i₂ j₂) (h₂ : BimultiindexEquiv i₂ j₂ i₃ j₃) :
    BimultiindexEquiv i₁ j₁ i₃ j₃ := by
  rcases h₁ with ⟨π₁, rfl, rfl⟩; rcases h₂ with ⟨π₂, rfl, rfl⟩; exact ⟨π₁ * π₂, rfl, rfl⟩

variable (α r) in
/-- The diagonal $\Sigma_r$-equivalence relation on $(\mathrm{Fin}\, r \to \alpha)^2$ is an
equivalence relation. -/
theorem BimultiindexEquiv.equivalence :
    Equivalence (fun pq₁ pq₂ : (Fin r → α) × (Fin r → α) ↦
      BimultiindexEquiv pq₁.1 pq₁.2 pq₂.1 pq₂.2) :=
  ⟨fun pq ↦ BimultiindexEquiv.refl pq.1 pq.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

variable (α r) in
/-- The setoid on $(\mathrm{Fin}\, r \to \alpha) \times (\mathrm{Fin}\, r \to \alpha)$ induced by
`SchurSuperalgebra.BimultiindexEquiv`. -/
@[instance_reducible]
def bimultiindexSetoid : Setoid ((Fin r → α) × (Fin r → α)) where
  r pq₁ pq₂ := BimultiindexEquiv pq₁.1 pq₁.2 pq₂.1 pq₂.2
  iseqv := BimultiindexEquiv.equivalence α r

variable (α r) in
/-- Definitional unfolding of `SchurSuperalgebra.bimultiindexSetoid`. -/
lemma bimultiindexSetoid_def :
    bimultiindexSetoid α r = ⟨fun pq₁ pq₂ ↦ BimultiindexEquiv pq₁.1 pq₁.2 pq₂.1 pq₂.2,
      BimultiindexEquiv.equivalence α r⟩ := rfl

variable (α r) in
/-- The quotient type $(\mathrm{Fin}\, r \to \alpha)^2 / \Sigma_r$ of bimultiindex orbits. -/
abbrev BimultiindexOrbit : Type _ := Quotient (bimultiindexSetoid α r)

/-- Constructs the $\Sigma_r$-orbit $[i, j]$ of a bimultiindex $(i, j)$ in
`SchurSuperalgebra.BimultiindexOrbit`. -/
def bimultiindexOrbitMk (i j : Fin r → α) : BimultiindexOrbit α r :=
  Quotient.mk (bimultiindexSetoid α r) (i, j)

/-- Definitional unfolding of `SchurSuperalgebra.bimultiindexOrbitMk`. -/
lemma bimultiindexOrbitMk_def (i j : Fin r → α) :
    bimultiindexOrbitMk i j = Quotient.mk (bimultiindexSetoid α r) (i, j) := rfl

/-- Orbit invariance of `SchurSuperalgebra.bimultiindexOrbitMk` under diagonal permutation
reindexing. -/
@[simp, grind =]
lemma bimultiindexOrbitMk_comp_perm (i j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    bimultiindexOrbitMk (i ∘ π) (j ∘ π) = bimultiindexOrbitMk i j :=
  Quotient.sound ⟨π.symm, by ext x; simp, by ext x; simp⟩

/-- Total Boolean parity $|a| \oplus |b|$ of a coordinate pair $(a, b) \in \alpha \times \alpha$. -/
def pairIsOdd (isOdd : α → Bool) (ab : α × α) : Bool := Bool.xor (isOdd ab.1) (isOdd ab.2)

/-- Definitional unfolding of `SchurSuperalgebra.pairIsOdd`. -/
lemma pairIsOdd_def (isOdd : α → Bool) (ab : α × α) :
    pairIsOdd isOdd ab = Bool.xor (isOdd ab.1) (isOdd ab.2) := rfl

/-- Evaluation of `SchurSuperalgebra.pairIsOdd` on an explicit pair `(a, b)`. -/
@[simp, grind =]
lemma pairIsOdd_mk (isOdd : α → Bool) (a b : α) :
    pairIsOdd isOdd (a, b) = Bool.xor (isOdd a) (isOdd b) := rfl

/-- Any diagonal pair `(a, a)` has even pair parity. -/
@[grind =]
lemma pairIsOdd_self (isOdd : α → Bool) (a : α) : pairIsOdd isOdd (a, a) = false := by
  simp [pairIsOdd]

/-- Additivity of coordinate-pair Boolean parity across intermediate indices:
$|(a, b)| \oplus |(b, c)| = |(a, c)|$. -/
lemma pairIsOdd_xor (isOdd : α → Bool) (a b c : α) :
    Bool.xor (pairIsOdd isOdd (a, b)) (pairIsOdd isOdd (b, c)) = pairIsOdd isOdd (a, c) := by
  dsimp [pairIsOdd]; cases isOdd a <;> cases isOdd b <;> cases isOdd c <;> rfl

/-- A bimultiindex $(i, j)$ is odd-square-free relative to $\mathrm{isOdd} : \alpha \to
\mathrm{Bool}$ if no pair $(i(t), j(t))$ of odd pair parity occurs at two distinct positions
$a \neq b$. -/
def IsOddSquareFree (isOdd : α → Bool) (i j : Fin r → α) : Prop :=
  ∀ a b : Fin r, a ≠ b → i a = i b → j a = j b → isOdd (i a) = isOdd (j a)

/-- Defining equivalence for `SchurSuperalgebra.IsOddSquareFree`. -/
@[simp, grind =]
lemma isOddSquareFree_iff {isOdd : α → Bool} {i j : Fin r → α} :
    IsOddSquareFree isOdd i j ↔
      ∀ a b : Fin r, a ≠ b → i a = i b → j a = j b → isOdd (i a) = isOdd (j a) := Iff.rfl

/-- Negation characterization of `SchurSuperalgebra.IsOddSquareFree`: a bimultiindex fails to be
odd-square-free if and only if some strictly ordered pair of positions $a < b$ repeats an
odd-parity coordinate pair. -/
lemma not_isOddSquareFree_iff {isOdd : α → Bool} {i j : Fin r → α} :
    ¬ IsOddSquareFree isOdd i j ↔
      ∃ a b : Fin r, a < b ∧ i a = i b ∧ j a = j b ∧ pairIsOdd isOdd (i a, j a) = true := by
  rw [isOddSquareFree_iff]; push Not
  refine ⟨fun ⟨a, b, hab, hi, hj, hpar⟩ ↦ ?_,
    fun ⟨a, b, hab, hi, hj, hp⟩ ↦
      ⟨a, b, hab.ne, hi, hj, fun heq ↦ by simp [pairIsOdd, heq] at hp⟩⟩
  have hp : pairIsOdd isOdd (i a, j a) = true := by
    dsimp [pairIsOdd]; cases h1 : isOdd (i a) <;> cases h2 : isOdd (j a) <;> simp_all
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, hi, hj, hp⟩
  · exact ⟨b, a, hgt, hi.symm, hj.symm, by rwa [← hi, ← hj]⟩

/-- Every diagonal bimultiindex $(i, i)$ is odd-square-free relative to any parity map `isOdd`. -/
lemma isOddSquareFree_self (isOdd : α → Bool) (i : Fin r → α) : IsOddSquareFree isOdd i i :=
  isOddSquareFree_iff.mpr fun _ _ _ _ _ ↦ rfl

/-- Simultaneous reindexing by any permutation $\pi \in \Sigma_r$ preserves
`SchurSuperalgebra.IsOddSquareFree`. -/
lemma isOddSquareFree_comp_perm {isOdd : α → Bool} {i j : Fin r → α} (π : Equiv.Perm (Fin r)) :
    IsOddSquareFree isOdd (i ∘ π) (j ∘ π) ↔ IsOddSquareFree isOdd i j := by
  refine ⟨fun h a b hab hi hj ↦ ?_,
    fun h a b hab hi hj ↦ h (π a) (π b) (fun heq ↦ hab (π.injective heq)) hi hj⟩
  simpa using h (π.symm a) (π.symm b) (fun heq ↦ hab (π.symm.injective heq))
    (by simp [hi]) (by simp [hj])

/-- Predicate on a $\Sigma_r$-orbit in `SchurSuperalgebra.BimultiindexOrbit` asserting that its
representative bimultiindices are odd-square-free relative to $\mathrm{isOdd}$. -/
def IsOddSquareFreeOrbit (isOdd : α → Bool) (o : BimultiindexOrbit α r) : Prop :=
  Quotient.lift (fun pq : (Fin r → α) × (Fin r → α) ↦ IsOddSquareFree isOdd pq.1 pq.2)
    (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨π, hp, hq⟩ ↦ by
      dsimp only at hp hq ⊢; subst hp hq; exact propext (isOddSquareFree_comp_perm π).symm) o

/-- Definitional unfolding of `SchurSuperalgebra.IsOddSquareFreeOrbit`. -/
lemma isOddSquareFreeOrbit_def (isOdd : α → Bool) (o : BimultiindexOrbit α r) :
    IsOddSquareFreeOrbit isOdd o =
      Quotient.lift (fun pq : (Fin r → α) × (Fin r → α) ↦ IsOddSquareFree isOdd pq.1 pq.2)
        (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨π, hp, hq⟩ ↦ by
          dsimp only at hp hq ⊢; subst hp hq; exact propext (isOddSquareFree_comp_perm π).symm) o :=
  rfl

/-- Characterization of `SchurSuperalgebra.IsOddSquareFreeOrbit` on the orbit of `(i, j)`. -/
lemma isOddSquareFreeOrbit_mk {isOdd : α → Bool} (i j : Fin r → α) :
    IsOddSquareFreeOrbit isOdd (bimultiindexOrbitMk i j) ↔ IsOddSquareFree isOdd i j := Iff.rfl

/-- Characterization of `SchurSuperalgebra.IsOddSquareFreeOrbit` on an arbitrary orbit
$o \in (\mathrm{Fin}\, r \to \alpha)^2 / \Sigma_r$. -/
@[simp, grind =]
theorem isOddSquareFreeOrbit_iff {isOdd : α → Bool} {o : BimultiindexOrbit α r} :
    IsOddSquareFreeOrbit isOdd o ↔
      ∀ i j : Fin r → α, bimultiindexOrbitMk i j = o → IsOddSquareFree isOdd i j := by
  refine Quotient.inductionOn o fun ⟨i₀, j₀⟩ ↦ ⟨fun h i j hij ↦ ?_, fun h ↦ h i₀ j₀ rfl⟩
  rw [← hij] at h; exact (isOddSquareFreeOrbit_mk i j).mp h

variable (r) in
/-- The type $\mathcal{O}_{\mathrm{osf}}(\alpha, r)$ of $\Sigma_r$-orbits of odd-square-free
bimultiindices in $(\mathrm{Fin}\, r \to \alpha)^2$. -/
abbrev OddSquareFreeOrbit (isOdd : α → Bool) : Type _ :=
  {o : BimultiindexOrbit α r // IsOddSquareFreeOrbit isOdd o}

/-- Constructs the odd-square-free $\Sigma_r$-orbit $[i, j]$ when $(i, j)$ is odd-square-free. -/
def oddSquareFreeOrbitMk {isOdd : α → Bool} (i j : Fin r → α) (h : IsOddSquareFree isOdd i j) :
    OddSquareFreeOrbit r isOdd := ⟨bimultiindexOrbitMk i j, (isOddSquareFreeOrbit_mk i j).mpr h⟩

/-- Definitional unfolding of `SchurSuperalgebra.oddSquareFreeOrbitMk`. -/
lemma oddSquareFreeOrbitMk_def {isOdd : α → Bool} (i j : Fin r → α)
    (h : IsOddSquareFree isOdd i j) :
    oddSquareFreeOrbitMk i j h =
      ⟨bimultiindexOrbitMk i j, (isOddSquareFreeOrbit_mk i j).mpr h⟩ := rfl

/-- Underlying `BimultiindexOrbit` of `SchurSuperalgebra.oddSquareFreeOrbitMk`. -/
@[simp]
lemma val_oddSquareFreeOrbitMk {isOdd : α → Bool} (i j : Fin r → α)
    (h : IsOddSquareFree isOdd i j) :
    (oddSquareFreeOrbitMk i j h).val = bimultiindexOrbitMk i j := rfl

/-- Reindexing $(i, j)$ by any permutation $\pi \in \Sigma_r$ yields the same odd-square-free
orbit in `SchurSuperalgebra.OddSquareFreeOrbit`. -/
lemma oddSquareFreeOrbitMk_comp_perm {isOdd : α → Bool} (i j : Fin r → α)
    (π : Equiv.Perm (Fin r)) (h : IsOddSquareFree isOdd (i ∘ π) (j ∘ π)) :
    oddSquareFreeOrbitMk (i ∘ π) (j ∘ π) h =
      oddSquareFreeOrbitMk i j ((isOddSquareFree_comp_perm π).mp h) :=
  Subtype.ext (bimultiindexOrbitMk_comp_perm i j π)

end SchurSuperalgebra

end BimultiindexOrbits

section SuperCoalgebraSemiring

namespace SchurSuperalgebra

/-- The degree-$r$ supercoalgebra $A(\alpha, r)_R$ over a commutative semiring $R$, realized as the
free $R$-module of finitely supported formal $R$-linear combinations of odd-square-free
$\Sigma_r$-orbits. -/
@[ext]
structure SuperCoalgebra {α : Type*} (R : Type*) [CommSemiring R] (isOdd : α → Bool) (r : ℕ) where
  /-- The underlying finitely supported function on odd-square-free orbits. -/
  toFinsupp : OddSquareFreeOrbit r isOdd →₀ R

variable {α : Type*} {R : Type*} [CommSemiring R] {r : ℕ}

/-- Additive commutative monoid structure on `SchurSuperalgebra.SuperCoalgebra` induced from
`Finsupp`. -/
noncomputable instance SuperCoalgebra.instAddCommMonoid {isOdd : α → Bool} :
    AddCommMonoid (SuperCoalgebra R isOdd r) :=
  @Function.Injective.addCommMonoid _ _ ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩ ⟨⟨0⟩⟩
    ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩ _ SuperCoalgebra.toFinsupp (fun _ _ ↦ SuperCoalgebra.ext)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- $R$-module structure on `SchurSuperalgebra.SuperCoalgebra` over a commutative semiring $R$. -/
noncomputable instance SuperCoalgebra.instModule {isOdd : α → Bool} :
    Module R (SuperCoalgebra R isOdd r) :=
  @Function.Injective.module R _ _ _ _ _ _ ⟨fun c x ↦ ⟨c • x.toFinsupp⟩⟩
    ⟨⟨SuperCoalgebra.toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ SuperCoalgebra.ext)
    (fun _ _ ↦ rfl)

/-- The underlying `Finsupp` of `0 : SuperCoalgebra R isOdd r` is `0`. -/
@[simp, grind =]
lemma SuperCoalgebra.toFinsupp_zero {isOdd : α → Bool} :
    (0 : SuperCoalgebra R isOdd r).toFinsupp = 0 := rfl

/-- `SuperCoalgebra.toFinsupp` commutes with addition. -/
@[simp, grind =]
lemma SuperCoalgebra.toFinsupp_add {isOdd : α → Bool} (x y : SuperCoalgebra R isOdd r) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- `SuperCoalgebra.toFinsupp` commutes with scalar multiplication. -/
@[simp, grind =]
lemma SuperCoalgebra.toFinsupp_smul {isOdd : α → Bool} (c : R) (x : SuperCoalgebra R isOdd r) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl

/-- Wrapping `0 : OddSquareFreeOrbit r isOdd →₀ R` yields `0 : SuperCoalgebra R isOdd r`. -/
@[simp, grind =]
lemma SuperCoalgebra.mk_zero {isOdd : α → Bool} :
    (⟨0⟩ : SuperCoalgebra R isOdd r) = 0 := rfl

variable (R r) in
/-- Canonical $R$-linear equivalence between `SchurSuperalgebra.SuperCoalgebra` and finitely
supported functions on `SchurSuperalgebra.OddSquareFreeOrbit` with values in $R$. -/
noncomputable def SuperCoalgebra.equivFinsupp (isOdd : α → Bool) :
    SuperCoalgebra R isOdd r ≃ₗ[R] (OddSquareFreeOrbit r isOdd →₀ R) where
  toFun := SuperCoalgebra.toFinsupp
  invFun := SuperCoalgebra.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

variable (R r) in
/-- Definitional unfolding of `SchurSuperalgebra.SuperCoalgebra.equivFinsupp`. -/
lemma SuperCoalgebra.equivFinsupp_def (isOdd : α → Bool) :
    SuperCoalgebra.equivFinsupp R r isOdd =
      { toFun := SuperCoalgebra.toFinsupp, invFun := SuperCoalgebra.mk,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

/-- Forward evaluation of `SchurSuperalgebra.SuperCoalgebra.equivFinsupp`. -/
@[simp, grind =]
lemma SuperCoalgebra.equivFinsupp_apply {isOdd : α → Bool} (x : SuperCoalgebra R isOdd r) :
    SuperCoalgebra.equivFinsupp R r isOdd x = x.toFinsupp := rfl

/-- Inverse evaluation of `SchurSuperalgebra.SuperCoalgebra.equivFinsupp`. -/
@[simp, grind =]
lemma SuperCoalgebra.equivFinsupp_symm_apply {isOdd : α → Bool}
    (f : OddSquareFreeOrbit r isOdd →₀ R) :
    (SuperCoalgebra.equivFinsupp R r isOdd).symm f = ⟨f⟩ := rfl

variable (R r) in
/-- The canonical $R$-module basis of `SchurSuperalgebra.SuperCoalgebra` indexed by
`SchurSuperalgebra.OddSquareFreeOrbit`, transported from `Finsupp.basisSingleOne` along
`(SchurSuperalgebra.SuperCoalgebra.equivFinsupp R r isOdd).symm`. -/
noncomputable def SuperCoalgebra.basis (isOdd : α → Bool) :
    Module.Basis (OddSquareFreeOrbit r isOdd) R (SuperCoalgebra R isOdd r) :=
  Finsupp.basisSingleOne.map (SuperCoalgebra.equivFinsupp R r isOdd).symm

variable (R r) in
/-- Definitional unfolding of `SchurSuperalgebra.SuperCoalgebra.basis`. -/
lemma SuperCoalgebra.basis_def (isOdd : α → Bool) :
    SuperCoalgebra.basis R r isOdd =
      Finsupp.basisSingleOne.map (SuperCoalgebra.equivFinsupp R r isOdd).symm := rfl

/-- Evaluation of `SchurSuperalgebra.SuperCoalgebra.basis` at an orbit `o`. -/
@[simp]
lemma SuperCoalgebra.basis_apply {isOdd : α → Bool} (o : OddSquareFreeOrbit r isOdd) :
    SuperCoalgebra.basis R r isOdd o = ⟨Finsupp.single o 1⟩ := by simp [SuperCoalgebra.basis]

/-- Coordinate of `x : SuperCoalgebra R isOdd r` with respect to
`SchurSuperalgebra.SuperCoalgebra.basis`. -/
@[simp]
lemma SuperCoalgebra.basis_repr_apply {isOdd : α → Bool} (x : SuperCoalgebra R isOdd r)
    (o : OddSquareFreeOrbit r isOdd) :
    (SuperCoalgebra.basis R r isOdd).repr x o = x.toFinsupp o := by simp [SuperCoalgebra.basis]

/-- `SchurSuperalgebra.SuperCoalgebra` is a free $R$-module over any commutative semiring $R$. -/
instance SuperCoalgebra.instModuleFree {isOdd : α → Bool} :
    Module.Free R (SuperCoalgebra R isOdd r) :=
  Module.Free.of_basis (SuperCoalgebra.basis R r isOdd)

/-- Every element of `SchurSuperalgebra.SuperCoalgebra` expands as the finite sum over its support
of single-orbit elements. -/
lemma SuperCoalgebra.eq_finsupp_sum {isOdd : α → Bool} (x : SuperCoalgebra R isOdd r) :
    x = x.toFinsupp.sum (fun o c ↦ (⟨Finsupp.single o c⟩ : SuperCoalgebra R isOdd r)) := by
  calc
    x = (SuperCoalgebra.equivFinsupp R r isOdd).symm x.toFinsupp := rfl
    _ = (SuperCoalgebra.equivFinsupp R r isOdd).symm (x.toFinsupp.sum Finsupp.single) := by
      rw [Finsupp.sum_single]
    _ = x.toFinsupp.sum (fun o c ↦ (⟨Finsupp.single o c⟩ : SuperCoalgebra R isOdd r)) :=
      map_finsuppSum (SuperCoalgebra.equivFinsupp R r isOdd).symm x.toFinsupp Finsupp.single

variable (R) in
/-- Universal $R$-linear extension of a map on `SchurSuperalgebra.OddSquareFreeOrbit` to an
$R$-linear map out of `SchurSuperalgebra.SuperCoalgebra` into an $R$-module $M$. -/
noncomputable def SuperCoalgebra.liftOrbit {M : Type*} [AddCommMonoid M] [Module R M]
    (isOdd : α → Bool) (f : OddSquareFreeOrbit r isOdd → M) : SuperCoalgebra R isOdd r →ₗ[R] M :=
  Finsupp.lsum R (fun o ↦ LinearMap.toSpanSingleton R M (f o)) ∘ₗ
    (SuperCoalgebra.equivFinsupp R r isOdd).toLinearMap

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.SuperCoalgebra.liftOrbit`. -/
lemma SuperCoalgebra.liftOrbit_def {M : Type*} [AddCommMonoid M] [Module R M]
    (isOdd : α → Bool) (f : OddSquareFreeOrbit r isOdd → M) :
    SuperCoalgebra.liftOrbit R isOdd f =
      Finsupp.lsum R (fun o ↦ LinearMap.toSpanSingleton R M (f o)) ∘ₗ
        (SuperCoalgebra.equivFinsupp R r isOdd).toLinearMap := rfl

variable (R) in
/-- Evaluation of `SchurSuperalgebra.SuperCoalgebra.liftOrbit` on a single-orbit element. -/
@[simp, grind =]
lemma SuperCoalgebra.liftOrbit_single {M : Type*} [AddCommMonoid M] [Module R M]
    (isOdd : α → Bool) (f : OddSquareFreeOrbit r isOdd → M) (o : OddSquareFreeOrbit r isOdd)
    (c : R) : SuperCoalgebra.liftOrbit R isOdd f ⟨Finsupp.single o c⟩ = c • f o := by
  simp [SuperCoalgebra.liftOrbit]

variable (R) in
/-- The normal-ordered basis monomial $\bar{\chi}_{i,j} \in A(\alpha, r)_R$, equal to the basis
generator $e_{[i, j]}$ when $(i, j)$ is odd-square-free and $0$ otherwise. -/
noncomputable def barChi (isOdd : α → Bool) (i j : Fin r → α) : SuperCoalgebra R isOdd r :=
  @dite (SuperCoalgebra R isOdd r) (IsOddSquareFree isOdd i j)
    (Classical.propDecidable (IsOddSquareFree isOdd i j))
    (fun h ↦ ⟨Finsupp.single (oddSquareFreeOrbitMk i j h) 1⟩) (fun _ ↦ 0)

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.barChi`. -/
lemma barChi_def (isOdd : α → Bool) (i j : Fin r → α) :
    barChi R isOdd i j =
      @dite (SuperCoalgebra R isOdd r) (IsOddSquareFree isOdd i j)
        (Classical.propDecidable (IsOddSquareFree isOdd i j))
        (fun h ↦ ⟨Finsupp.single (oddSquareFreeOrbitMk i j h) 1⟩) (fun _ ↦ 0) := rfl

variable (R) in
/-- The normal-ordered monomial $\bar{\chi}_{i,j}$ is invariant under the diagonal action of
$\Sigma_r$: $\bar{\chi}_{i \circ \pi, j \circ \pi} = \bar{\chi}_{i,j}$. -/
@[simp, grind =]
theorem barChi_comp_perm (isOdd : α → Bool) (i j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    barChi R isOdd (i ∘ π) (j ∘ π) = barChi R isOdd i j := by
  dsimp only [barChi]; split_ifs with h1 h2 h2
  · rw [oddSquareFreeOrbitMk_comp_perm]
  · exact False.elim (h2 ((isOddSquareFree_comp_perm π).mp h1))
  · exact False.elim (h1 ((isOddSquareFree_comp_perm π).mpr h2))
  · rfl

variable (R) in
/-- When $(i, j)$ is odd-square-free, $\bar{\chi}_{i,j}$ equals the basis generator supported at
the orbit $[i, j]$. -/
lemma barChi_of_isOddSquareFree {isOdd : α → Bool} {i j : Fin r → α}
    (h : IsOddSquareFree isOdd i j) :
    barChi R isOdd i j = ⟨Finsupp.single (oddSquareFreeOrbitMk i j h) 1⟩ := by
  dsimp only [barChi]; split_ifs; rfl

variable (R) in
/-- If $(i, j)$ is not odd-square-free, then $\bar{\chi}_{i,j} = 0$. -/
theorem barChi_eq_zero_of_not_isOddSquareFree {isOdd : α → Bool} {i j : Fin r → α}
    (h : ¬ IsOddSquareFree isOdd i j) : barChi R isOdd i j = 0 := by
  dsimp only [barChi]; split_ifs; rfl

variable (R) in
/-- The counit value on a single odd-square-free $\Sigma_r$-orbit in
`SchurSuperalgebra.OddSquareFreeOrbit`, equal to $1$ on diagonal orbits $[p, p]$ and $0$
otherwise. -/
noncomputable def superCoalgebraCounitOnOrbit (isOdd : α → Bool) (x : OddSquareFreeOrbit r isOdd) :
    R :=
  Quotient.lift
    (fun pq : (Fin r → α) × (Fin r → α) ↦
      @ite R (pq.1 = pq.2) (Classical.propDecidable (pq.1 = pq.2)) 1 0)
    (fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨π, hp, hq⟩ ↦ by
      classical
      dsimp only at hp hq ⊢; subst hp hq
      have heq : (p₁ ∘ π = q₁ ∘ π) ↔ p₁ = q₁ :=
        ⟨fun h ↦ by ext y; simpa using congr_fun h (π.symm y), fun h ↦ by rw [h]⟩
      simp [heq]) x.val

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.superCoalgebraCounitOnOrbit`. -/
lemma superCoalgebraCounitOnOrbit_def (isOdd : α → Bool) (x : OddSquareFreeOrbit r isOdd) :
    superCoalgebraCounitOnOrbit R isOdd x =
      Quotient.lift
        (fun pq : (Fin r → α) × (Fin r → α) ↦
          @ite R (pq.1 = pq.2) (Classical.propDecidable (pq.1 = pq.2)) 1 0)
        (fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨π, hp, hq⟩ ↦ by
          classical
          dsimp only at hp hq ⊢; subst hp hq
          have heq : (p₁ ∘ π = q₁ ∘ π) ↔ p₁ = q₁ :=
            ⟨fun h ↦ by ext y; simpa using congr_fun h (π.symm y), fun h ↦ by rw [h]⟩
          simp [heq]) x.val := rfl

variable (R) in
/-- Evaluating `SchurSuperalgebra.superCoalgebraCounitOnOrbit` on the orbit $[p, q]$ gives the
Kronecker delta $\delta_{p, q}$. -/
lemma superCoalgebraCounitOnOrbit_mk (isOdd : α → Bool) (p q : Fin r → α) [Decidable (p = q)]
    (hpq : IsOddSquareFree isOdd p q) :
    superCoalgebraCounitOnOrbit R isOdd (oddSquareFreeOrbitMk p q hpq) =
      if p = q then 1 else 0 := by
  dsimp [superCoalgebraCounitOnOrbit, oddSquareFreeOrbitMk, bimultiindexOrbitMk]; congr

variable (R) in
/-- The $R$-linear counit $\epsilon : A(\alpha, r)_R \to R$ over any commutative semiring $R$. -/
noncomputable def superCoalgebraCounit (isOdd : α → Bool) : SuperCoalgebra R isOdd r →ₗ[R] R :=
  SuperCoalgebra.liftOrbit R isOdd (superCoalgebraCounitOnOrbit R isOdd)

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.superCoalgebraCounit`. -/
lemma superCoalgebraCounit_def (isOdd : α → Bool) :
    (superCoalgebraCounit R isOdd : SuperCoalgebra R isOdd r →ₗ[R] R) =
      SuperCoalgebra.liftOrbit R isOdd (superCoalgebraCounitOnOrbit R isOdd) := rfl

variable (R) in
/-- Evaluating `SchurSuperalgebra.superCoalgebraCounit` on a single-orbit element. -/
@[simp]
lemma superCoalgebraCounit_single (isOdd : α → Bool) (o : OddSquareFreeOrbit r isOdd) (c : R) :
    superCoalgebraCounit R isOdd ⟨Finsupp.single o c⟩ =
      c * superCoalgebraCounitOnOrbit R isOdd o := by simp [superCoalgebraCounit]

variable (R) in
/-- The counit formula on normal-ordered basis monomials $\bar{\chi}_{p,q}$:
$\epsilon(\bar{\chi}_{p,q}) = \delta_{p,q}$. -/
theorem superCoalgebraCounit_barChi (isOdd : α → Bool) (p q : Fin r → α) [Decidable (p = q)] :
    superCoalgebraCounit R isOdd (barChi R isOdd p q) = if p = q then 1 else 0 := by
  by_cases hpq_eq : p = q
  · subst hpq_eq; rw [barChi_of_isOddSquareFree R (isOddSquareFree_self isOdd p)]
    simp [superCoalgebraCounitOnOrbit_mk]
  · by_cases hpq : IsOddSquareFree isOdd p q
    · rw [barChi_of_isOddSquareFree R hpq]; simp [superCoalgebraCounitOnOrbit_mk, hpq_eq]
    · rw [barChi_eq_zero_of_not_isOddSquareFree R hpq, map_zero]; simp [hpq_eq]

variable (R) in
/-- Evaluating `SchurSuperalgebra.superCoalgebraCounit` on a diagonal monomial $\bar{\chi}_{p,p}$
gives $1$. -/
@[simp, grind =]
theorem superCoalgebraCounit_barChi_self (isOdd : α → Bool) (p : Fin r → α) :
    superCoalgebraCounit R isOdd (barChi R isOdd p p) = 1 := by
  classical simp [superCoalgebraCounit_barChi]

variable (R) in
/-- Evaluating `SchurSuperalgebra.superCoalgebraCounit` on an off-diagonal monomial
$\bar{\chi}_{p,q}$ ($p \neq q$) gives $0$. -/
@[simp]
theorem superCoalgebraCounit_barChi_of_ne {isOdd : α → Bool} {p q : Fin r → α} (hpq : p ≠ q) :
    superCoalgebraCounit R isOdd (barChi R isOdd p q) = 0 := by
  classical simp [superCoalgebraCounit_barChi, hpq]

/-- `Nontrivial` instance on `SchurSuperalgebra.SuperCoalgebra` when $R$ is nontrivial and
$\mathrm{Fin}\, r \to \alpha$ is nonempty. -/
instance SuperCoalgebra.instNontrivial {isOdd : α → Bool} [Nontrivial R] [Nonempty (Fin r → α)] :
    Nontrivial (SuperCoalgebra R isOdd r) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty (Fin r → α)›
  let o := oddSquareFreeOrbitMk i i (isOddSquareFree_self isOdd i)
  refine ⟨0, ⟨Finsupp.single o (1 : R)⟩, fun h ↦ ?_⟩
  have hf := DFunLike.congr_fun (congr_arg SuperCoalgebra.toFinsupp h) o
  simp at hf

end SchurSuperalgebra

end SuperCoalgebraSemiring

section DualSchurModule

/-- The degree-$r$ Schur superalgebra $S(\alpha, r)_R = \mathrm{Hom}_R(A(\alpha, r)_R, R)$ over a
commutative semiring $R$, realized via `TauCeti.ConvolutionDual` as the convolution dual of
`SchurSuperalgebra.SuperCoalgebra`. -/
abbrev SchurSuperalgebra {α : Type*} (R : Type*) [CommSemiring R] (isOdd : α → Bool) (r : ℕ) :
    Type _ := TauCeti.ConvolutionDual R (SchurSuperalgebra.SuperCoalgebra R isOdd r)

namespace SchurSuperalgebra

variable {α : Type*} {R : Type*} [CommSemiring R] {r : ℕ}

variable (R) in
/-- Constructs an element of the Schur superalgebra $S(\alpha, r)_R$ from an arbitrary function on
odd-square-free $\Sigma_r$-orbits by $R$-linear extension. -/
noncomputable def schurOfOrbitFn (isOdd : α → Bool) (f : OddSquareFreeOrbit r isOdd → R) :
    SchurSuperalgebra R isOdd r := WithConv.toConv (SuperCoalgebra.liftOrbit R isOdd f)

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.schurOfOrbitFn`. -/
lemma schurOfOrbitFn_def (isOdd : α → Bool) (f : OddSquareFreeOrbit r isOdd → R) :
    schurOfOrbitFn R isOdd f = WithConv.toConv (SuperCoalgebra.liftOrbit R isOdd f) := rfl

variable (R) in
/-- Evaluating `SchurSuperalgebra.schurOfOrbitFn` on a single-orbit element scales $f(o)$ by $c$. -/
@[simp, grind =]
lemma schurOfOrbitFn_single (isOdd : α → Bool) (f : OddSquareFreeOrbit r isOdd → R)
    (o : OddSquareFreeOrbit r isOdd) (c : R) :
    (schurOfOrbitFn R isOdd f).ofConv ⟨Finsupp.single o c⟩ = c * f o := by simp [schurOfOrbitFn]

variable (R) in
/-- Evaluating `SchurSuperalgebra.schurOfOrbitFn` on the basis element $e_o$ recovers $f(o)$. -/
lemma schurOfOrbitFn_basis (isOdd : α → Bool) (f : OddSquareFreeOrbit r isOdd → R)
    (o : OddSquareFreeOrbit r isOdd) :
    (schurOfOrbitFn R isOdd f).ofConv (SuperCoalgebra.basis R r isOdd o) = f o := by simp

variable (R) in
/-- Evaluating `SchurSuperalgebra.schurOfOrbitFn` on an odd-square-free monomial $\bar{\chi}_{i,j}$
recovers the value of $f$ on its orbit $[i, j]$. -/
theorem schurOfOrbitFn_barChi (isOdd : α → Bool) (f : OddSquareFreeOrbit r isOdd → R)
    {i j : Fin r → α} (h : IsOddSquareFree isOdd i j) :
    (schurOfOrbitFn R isOdd f).ofConv (barChi R isOdd i j) = f (oddSquareFreeOrbitMk i j h) := by
  rw [barChi_of_isOddSquareFree R h]; simp

variable (R) in
/-- Canonical $R$-linear equivalence between functions on odd-square-free $\Sigma_r$-orbits and the
degree-$r$ Schur superalgebra $S(\alpha, r)_R$. -/
noncomputable def schurOrbitFnEquiv (isOdd : α → Bool) :
    (OddSquareFreeOrbit r isOdd → R) ≃ₗ[R] SchurSuperalgebra R isOdd r where
  toFun := schurOfOrbitFn R isOdd
  invFun φ o := φ.ofConv (SuperCoalgebra.basis R r isOdd o)
  map_add' _ _ := WithConv.ext <| (SuperCoalgebra.basis R r isOdd).ext fun _ ↦ by simp
  map_smul' _ _ := WithConv.ext <| (SuperCoalgebra.basis R r isOdd).ext fun _ ↦ by simp
  left_inv f := funext fun o ↦ schurOfOrbitFn_basis R isOdd f o
  right_inv φ := WithConv.ext <| (SuperCoalgebra.basis R r isOdd).ext fun o ↦
    schurOfOrbitFn_basis R isOdd (fun o' ↦ φ.ofConv (SuperCoalgebra.basis R r isOdd o')) o

variable (R) in
/-- Definitional unfolding of `SchurSuperalgebra.schurOrbitFnEquiv`. -/
lemma schurOrbitFnEquiv_def (isOdd : α → Bool) :
    schurOrbitFnEquiv R (α := α) (r := r) isOdd =
      { toFun := schurOfOrbitFn R isOdd
        invFun := fun φ o ↦ φ.ofConv (SuperCoalgebra.basis R r isOdd o)
        map_add' := fun _ _ ↦ WithConv.ext <| (SuperCoalgebra.basis R r isOdd).ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ WithConv.ext <| (SuperCoalgebra.basis R r isOdd).ext fun _ ↦ by simp
        left_inv := fun f ↦ funext fun o ↦ schurOfOrbitFn_basis R isOdd f o
        right_inv := fun φ ↦ WithConv.ext <| (SuperCoalgebra.basis R r isOdd).ext fun o ↦
          schurOfOrbitFn_basis R isOdd
            (fun o' ↦ φ.ofConv (SuperCoalgebra.basis R r isOdd o')) o } := rfl

variable (R) in
/-- Applying `SchurSuperalgebra.schurOrbitFnEquiv` gives `SchurSuperalgebra.schurOfOrbitFn`. -/
@[simp, grind =]
lemma schurOrbitFnEquiv_apply (isOdd : α → Bool) (f : OddSquareFreeOrbit r isOdd → R) :
    schurOrbitFnEquiv R isOdd f = schurOfOrbitFn R isOdd f := rfl

variable (R) in
/-- Applying the inverse of `SchurSuperalgebra.schurOrbitFnEquiv` evaluates a linear functional on
the canonical orbit basis `SchurSuperalgebra.SuperCoalgebra.basis`. -/
@[simp, grind =]
lemma schurOrbitFnEquiv_symm_apply (isOdd : α → Bool) (φ : SchurSuperalgebra R isOdd r)
    (o : OddSquareFreeOrbit r isOdd) :
    (schurOrbitFnEquiv R isOdd).symm φ o = φ.ofConv (SuperCoalgebra.basis R r isOdd o) := rfl

end SchurSuperalgebra

end DualSchurModule

section SuperCoalgebraRing

namespace SchurSuperalgebra

variable {α : Type*} {R : Type*} [CommRing R] {r : ℕ}

/-- Additive commutative group structure on `SchurSuperalgebra.SuperCoalgebra`, extending its
`AddCommMonoid` instance when $R$ is a commutative ring. -/
noncomputable instance SuperCoalgebra.instAddCommGroup {isOdd : α → Bool} :
    AddCommGroup (SuperCoalgebra R isOdd r) :=
  @Function.Injective.addCommGroup _ _ _ _ _ ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
    ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩ ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩ _
    SuperCoalgebra.toFinsupp (fun _ _ ↦ SuperCoalgebra.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `SuperCoalgebra.toFinsupp` commutes with negation. -/
@[simp, grind =]
lemma SuperCoalgebra.toFinsupp_neg {isOdd : α → Bool} (x : SuperCoalgebra R isOdd r) :
    (-x).toFinsupp = -x.toFinsupp := rfl

/-- `SuperCoalgebra.toFinsupp` commutes with subtraction. -/
@[simp, grind =]
lemma SuperCoalgebra.toFinsupp_sub {isOdd : α → Bool} (x y : SuperCoalgebra R isOdd r) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

/-- `SuperCoalgebra.toFinsupp` commutes with integer scalar multiplication. -/
@[simp, grind =]
lemma SuperCoalgebra.toFinsupp_zsmul {isOdd : α → Bool} (n : ℤ) (x : SuperCoalgebra R isOdd r) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl

end SchurSuperalgebra

end SuperCoalgebraRing

section ParityFunctions

open Finset

namespace SchurSuperalgebra

variable {α : Type*} {r : ℕ}

/-- The $\mathbb{Z}/2\mathbb{Z}$-parity of an index $a \in \alpha$, equal to $1$ when
$\mathrm{isOdd}(a) = \mathrm{true}$ and $0$ otherwise. -/
def elemParity (isOdd : α → Bool) (a : α) : ZMod 2 := if isOdd a = true then 1 else 0

/-- Definitional unfolding of `SchurSuperalgebra.elemParity`. -/
lemma elemParity_def (isOdd : α → Bool) (a : α) :
    elemParity isOdd a = if isOdd a = true then 1 else 0 := rfl

/-- Evaluation of `SchurSuperalgebra.elemParity` on an odd index. -/
@[simp]
lemma elemParity_true {isOdd : α → Bool} {a : α} (h : isOdd a = true) :
    elemParity isOdd a = 1 := by simp [elemParity, h]

/-- Evaluation of `SchurSuperalgebra.elemParity` on an even index. -/
@[simp]
lemma elemParity_false {isOdd : α → Bool} {a : α} (h : isOdd a = false) :
    elemParity isOdd a = 0 := by simp [elemParity, h]

/-- Total $\mathbb{Z}/2\mathbb{Z}$-parity $\sum_{t < r} (|i(t)| + |j(t)|) \in
\mathbb{Z}/2\mathbb{Z}$ of a degree-$r$ bimultiindex $(i, j)$. -/
def bimultiindexParity (isOdd : α → Bool) (i j : Fin r → α) : ZMod 2 :=
  ∑ t : Fin r, (elemParity isOdd (i t) + elemParity isOdd (j t))

/-- Definitional unfolding of `SchurSuperalgebra.bimultiindexParity`. -/
lemma bimultiindexParity_def (isOdd : α → Bool) (i j : Fin r → α) :
    bimultiindexParity isOdd i j =
      ∑ t : Fin r, (elemParity isOdd (i t) + elemParity isOdd (j t)) := rfl

/-- Diagonal bimultiindices `(i, i)` have even total parity `0`. -/
@[simp, grind =]
lemma bimultiindexParity_self (isOdd : α → Bool) (i : Fin r → α) :
    bimultiindexParity isOdd i i = 0 :=
  sum_eq_zero fun t _ ↦ CharTwo.add_self_eq_zero (elemParity isOdd (i t))

/-- Invariance of `SchurSuperalgebra.bimultiindexParity` under diagonal permutation reindexing. -/
@[simp, grind =]
lemma bimultiindexParity_comp_perm (isOdd : α → Bool) (i j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    bimultiindexParity isOdd (i ∘ π) (j ∘ π) = bimultiindexParity isOdd i j :=
  Equiv.sum_comp π (fun t ↦ elemParity isOdd (i t) + elemParity isOdd (j t))

/-- Additivity of `SchurSuperalgebra.bimultiindexParity` across intermediate multiindices:
$p(i, k) + p(k, j) = p(i, j)$ in $\mathbb{Z}/2\mathbb{Z}$. -/
lemma bimultiindexParity_trans (isOdd : α → Bool) (i k j : Fin r → α) :
    bimultiindexParity isOdd i k + bimultiindexParity isOdd k j = bimultiindexParity isOdd i j := by
  dsimp [bimultiindexParity]; rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  calc
    (elemParity isOdd (i t) + elemParity isOdd (k t)) +
        (elemParity isOdd (k t) + elemParity isOdd (j t))
      = elemParity isOdd (i t) + (elemParity isOdd (k t) + elemParity isOdd (k t)) +
          elemParity isOdd (j t) := by abel
    _ = elemParity isOdd (i t) + elemParity isOdd (j t) := by
          rw [CharTwo.add_self_eq_zero, add_zero]

/-- Well-defined $\mathbb{Z}/2\mathbb{Z}$-parity of an odd-square-free $\Sigma_r$-orbit in
`SchurSuperalgebra.OddSquareFreeOrbit`. -/
def orbitParity (isOdd : α → Bool) (o : OddSquareFreeOrbit r isOdd) : ZMod 2 :=
  Quotient.lift
    (fun pq : (Fin r → α) × (Fin r → α) ↦ bimultiindexParity isOdd pq.1 pq.2)
    (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨π, hi, hj⟩ ↦ by
      dsimp only at hi hj ⊢; subst hi hj; exact (bimultiindexParity_comp_perm isOdd i₁ j₁ π).symm)
    o.val

/-- Definitional unfolding of `SchurSuperalgebra.orbitParity`. -/
lemma orbitParity_def (isOdd : α → Bool) (o : OddSquareFreeOrbit r isOdd) :
    orbitParity isOdd o =
      Quotient.lift
        (fun pq : (Fin r → α) × (Fin r → α) ↦ bimultiindexParity isOdd pq.1 pq.2)
        (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨π, hi, hj⟩ ↦ by
          dsimp only at hi hj ⊢; subst hi hj
          exact (bimultiindexParity_comp_perm isOdd i₁ j₁ π).symm) o.val := rfl

/-- Evaluation of `SchurSuperalgebra.orbitParity` on the orbit of `(i, j)`. -/
@[simp, grind =]
lemma orbitParity_mk {isOdd : α → Bool} (i j : Fin r → α) (hosf : IsOddSquareFree isOdd i j) :
    orbitParity isOdd (oddSquareFreeOrbitMk i j hosf) = bimultiindexParity isOdd i j := rfl

end SchurSuperalgebra

end ParityFunctions

section ParitySubmodules

open Finset DirectSum

namespace SchurSuperalgebra

variable {α : Type*} {R : Type*} [CommSemiring R] {r : ℕ}

variable (R r) in
/-- Homogeneous parity-$p$ $R$-submodule $A(\alpha, r)_{R, p} \subseteq A(\alpha, r)_R$ ($p \in
\mathbb{Z}/2\mathbb{Z}$) over a commutative semiring $R$, consisting of elements supported on
odd-square-free orbits of parity $p$. -/
def superCoalgebraParitySubmodule (isOdd : α → Bool) (p : ZMod 2) :
    Submodule R (SuperCoalgebra R isOdd r) where
  carrier := {x | ∀ o : OddSquareFreeOrbit r isOdd, orbitParity isOdd o ≠ p → x.toFinsupp o = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy o ho := by simp [hx o ho, hy o ho]
  smul_mem' _ _ hx o ho := by simp [hx o ho]

variable (R r) in
/-- Definitional unfolding of `SchurSuperalgebra.superCoalgebraParitySubmodule`. -/
lemma superCoalgebraParitySubmodule_def (isOdd : α → Bool) (p : ZMod 2) :
    superCoalgebraParitySubmodule R r isOdd p =
      { carrier := {x | ∀ o, orbitParity isOdd o ≠ p → x.toFinsupp o = 0}
        zero_mem' := fun _ _ ↦ rfl, add_mem' := fun hx hy o ho ↦ by simp [hx o ho, hy o ho],
        smul_mem' := fun _ _ hx o ho ↦ by simp [hx o ho] } := rfl

/-- Membership characterization for `SchurSuperalgebra.superCoalgebraParitySubmodule`. -/
@[simp, grind =]
lemma mem_superCoalgebraParitySubmodule_iff {isOdd : α → Bool} {p : ZMod 2}
    {x : SuperCoalgebra R isOdd r} :
    x ∈ superCoalgebraParitySubmodule R r isOdd p ↔
      ∀ o : OddSquareFreeOrbit r isOdd, orbitParity isOdd o ≠ p → x.toFinsupp o = 0 := Iff.rfl

/-- Every single-orbit element $\langle \mathrm{single}(o, c) \rangle$ belongs to the parity
submodule of `orbitParity isOdd o`. -/
lemma single_mem_superCoalgebraParitySubmodule {isOdd : α → Bool}
    (o : OddSquareFreeOrbit r isOdd) (c : R) :
    (⟨Finsupp.single o c⟩ : SuperCoalgebra R isOdd r) ∈
      superCoalgebraParitySubmodule R r isOdd (orbitParity isOdd o) :=
  fun _ ho' ↦ Finsupp.single_eq_of_ne fun h ↦ ho' (h ▸ rfl)

/-- Every normal-ordered monomial $\bar{\chi}_{i,j}$ belongs to the parity submodule of
`bimultiindexParity isOdd i j`. -/
lemma barChi_mem_superCoalgebraParitySubmodule (isOdd : α → Bool) (i j : Fin r → α) :
    barChi R isOdd i j ∈
      superCoalgebraParitySubmodule R r isOdd (bimultiindexParity isOdd i j) := by
  by_cases hosf : IsOddSquareFree isOdd i j
  · rw [barChi_of_isOddSquareFree R hosf]
    exact single_mem_superCoalgebraParitySubmodule (oddSquareFreeOrbitMk i j hosf) 1
  · rw [barChi_eq_zero_of_not_isOddSquareFree R hosf]; exact Submodule.zero_mem _

variable (R r) in
/-- Homogeneous parity-$p$ $R$-submodule $S(\alpha, r)_{R, p} \subseteq S(\alpha, r)_R$ ($p \in
\mathbb{Z}/2\mathbb{Z}$) over a commutative semiring $R$, consisting of linear functionals
vanishing on the opposite parity component $A(\alpha, r)_{R, p + 1}$. -/
def schurParitySubmodule (isOdd : α → Bool) (p : ZMod 2) :
    Submodule R (SchurSuperalgebra R isOdd r) where
  carrier := {φ | ∀ x ∈ superCoalgebraParitySubmodule R r isOdd (p + 1), φ.ofConv x = 0}
  zero_mem' _ _ := rfl
  add_mem' hφ hψ x hx := by simp [hφ x hx, hψ x hx]
  smul_mem' _ _ hφ x hx := by simp [hφ x hx]

variable (R r) in
/-- Definitional unfolding of `SchurSuperalgebra.schurParitySubmodule`. -/
lemma schurParitySubmodule_def (isOdd : α → Bool) (p : ZMod 2) :
    schurParitySubmodule R r isOdd p =
      { carrier := {φ | ∀ x ∈ superCoalgebraParitySubmodule R r isOdd (p + 1), φ.ofConv x = 0}
        zero_mem' := fun _ _ ↦ rfl, add_mem' := fun hφ hψ x hx ↦ by simp [hφ x hx, hψ x hx],
        smul_mem' := fun _ _ hφ x hx ↦ by simp [hφ x hx] } := rfl

/-- Membership characterization for `SchurSuperalgebra.schurParitySubmodule`. -/
@[simp, grind =]
lemma mem_schurParitySubmodule_iff {isOdd : α → Bool} {p : ZMod 2}
    {φ : SchurSuperalgebra R isOdd r} :
    φ ∈ schurParitySubmodule R r isOdd p ↔
      ∀ x ∈ superCoalgebraParitySubmodule R r isOdd (p + 1), φ.ofConv x = 0 := Iff.rfl

private lemma coeAddMonoidHom_superCoalgebraParitySubmodule_apply {isOdd : α → Bool}
    (f : ⨁ p : ZMod 2, superCoalgebraParitySubmodule R r isOdd p) :
    DirectSum.coeAddMonoidHom (superCoalgebraParitySubmodule R r isOdd) f =
      (f 0 : SuperCoalgebra R isOdd r) + (f 1 : SuperCoalgebra R isOdd r) := by
  have hf : f =
      DirectSum.of (fun p ↦ superCoalgebraParitySubmodule R r isOdd p) 0 (f 0) +
        DirectSum.of (fun p ↦ superCoalgebraParitySubmodule R r isOdd p) 1 (f 1) := by
    ext p : 1
    rcases (by simpa using CharTwo.natCast_cases (R := ZMod 2) p.val : p = 0 ∨ p = 1) with
      rfl | rfl
    · rw [DirectSum.add_apply, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne 1 0 _ (by decide), add_zero]
    · rw [DirectSum.add_apply, DirectSum.of_eq_of_ne 0 1 _ (by decide),
        DirectSum.of_eq_same, zero_add]
  conv_lhs => rw [hf]
  rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]

variable (R r) in
/-- The degree-$r$ supercoalgebra $A(\alpha, r)_R$ decomposes over any commutative semiring $R$ as
the internal direct sum $A(\alpha, r)_{R, 0} \oplus A(\alpha, r)_{R, 1}$ of its even and odd
parity submodules. -/
theorem isInternal_superCoalgebraParitySubmodule (isOdd : α → Bool) :
    DirectSum.IsInternal (superCoalgebraParitySubmodule R r isOdd) := by
  classical
  refine ⟨fun f g hfg ↦ ?_, fun x ↦ ?_⟩
  · rw [coeAddMonoidHom_superCoalgebraParitySubmodule_apply,
      coeAddMonoidHom_superCoalgebraParitySubmodule_apply] at hfg
    ext p : 1; apply Subtype.ext; apply SuperCoalgebra.ext; ext o
    by_cases hpo : orbitParity isOdd o = p
    · subst hpo
      have ho := DFunLike.congr_fun (congr_arg SuperCoalgebra.toFinsupp hfg) o
      simp only [SuperCoalgebra.toFinsupp_add, FunLike.coe_add, Pi.add_apply] at ho
      have hcases : orbitParity isOdd o = 0 ∨ orbitParity isOdd o = 1 := by
        simpa using CharTwo.natCast_cases (R := ZMod 2) (orbitParity isOdd o).val
      rcases hcases with h0 | h1
      · have hne1 : orbitParity isOdd o ≠ 1 := by rw [h0]; decide
        rw [h0]; simpa [(f 1).property o hne1, (g 1).property o hne1] using ho
      · have hne0 : orbitParity isOdd o ≠ 0 := by rw [h1]; decide
        rw [h1]; simpa [(f 0).property o hne0, (g 0).property o hne0] using ho
    · rw [(f p).property o hpo, (g p).property o hpo]
  · let x₀ : SuperCoalgebra R isOdd r := ⟨x.toFinsupp.filter fun o ↦ orbitParity isOdd o = 0⟩
    let x₁ : SuperCoalgebra R isOdd r := ⟨x.toFinsupp.filter fun o ↦ ¬ orbitParity isOdd o = 0⟩
    have hx₀ : x₀ ∈ superCoalgebraParitySubmodule R r isOdd 0 := fun o ho ↦ by simp [x₀, ho]
    have hx₁ : x₁ ∈ superCoalgebraParitySubmodule R r isOdd 1 := fun o ho ↦ by
      have hcases : orbitParity isOdd o = 0 ∨ orbitParity isOdd o = 1 := by
        simpa using CharTwo.natCast_cases (R := ZMod 2) (orbitParity isOdd o).val
      simp [x₁, hcases.resolve_right ho]
    refine ⟨DirectSum.of (fun p ↦ superCoalgebraParitySubmodule R r isOdd p) 0 ⟨x₀, hx₀⟩ +
      DirectSum.of (fun p ↦ superCoalgebraParitySubmodule R r isOdd p) 1 ⟨x₁, hx₁⟩, ?_⟩
    rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    exact SuperCoalgebra.ext (Finsupp.filter_add_filter_not x.toFinsupp _)

variable (R r) in
/-- The even and odd parity submodules span the entire supercoalgebra $A(\alpha, r)_R$ over any
commutative semiring $R$: $\bigsqcup_{p \in \mathbb{Z}/2\mathbb{Z}} A(\alpha, r)_{R, p} = \top$. -/
theorem iSup_superCoalgebraParitySubmodule_eq_top (isOdd : α → Bool) :
    ⨆ p : ZMod 2, superCoalgebraParitySubmodule R r isOdd p = ⊤ :=
  (isInternal_superCoalgebraParitySubmodule R r isOdd).submodule_iSup_eq_top

variable (R r) in
/-- The even and odd parity submodules $A(\alpha, r)_{R, 0}$ and $A(\alpha, r)_{R, 1}$ are disjoint
over any commutative semiring $R$. -/
theorem disjoint_superCoalgebraParitySubmodule (isOdd : α → Bool) :
    Disjoint (superCoalgebraParitySubmodule R r isOdd 0)
      (superCoalgebraParitySubmodule R r isOdd 1) :=
  (isInternal_superCoalgebraParitySubmodule R r isOdd).submodule_iSupIndep.pairwiseDisjoint
    (by decide : (0 : ZMod 2) ≠ 1)

/-- The counit vanishes identically on the odd parity component $A(\alpha, r)_{R, 1}$ over any
commutative semiring $R$. -/
theorem counit_eq_zero_of_mem_odd {isOdd : α → Bool} {x : SuperCoalgebra R isOdd r}
    (hx : x ∈ superCoalgebraParitySubmodule R r isOdd 1) :
    superCoalgebraCounit R isOdd x = 0 := by
  classical
  rw [SuperCoalgebra.eq_finsupp_sum x, Finsupp.sum, map_sum]
  refine sum_eq_zero fun o ho ↦ ?_
  have hpar : orbitParity isOdd o = 1 := by
    by_contra hne1
    exact (Finsupp.mem_support_iff.mp ho) (mem_superCoalgebraParitySubmodule_iff.mp hx o hne1)
  rw [superCoalgebraCounit_single]
  rcases o with ⟨q_orb, hq_orb⟩
  refine Quotient.inductionOn q_orb (fun ⟨p, q⟩ hpq hpar_pq ↦ ?_) hq_orb hpar
  have hpq_osf : IsOddSquareFree isOdd p q := (isOddSquareFreeOrbit_mk p q).mp hpq
  have hpq_ne : p ≠ q := by
    rintro rfl
    have h0 : orbitParity isOdd (oddSquareFreeOrbitMk p p hpq_osf) = 0 := by
      rw [orbitParity_mk, bimultiindexParity_self]
    exact zero_ne_one (h0.symm.trans hpar_pq)
  have hcounit : superCoalgebraCounitOnOrbit R isOdd ⟨⟦(p, q)⟧, hpq⟩ = 0 := by
    simpa [oddSquareFreeOrbitMk, bimultiindexOrbitMk, hpq_ne] using
      superCoalgebraCounitOnOrbit_mk R isOdd p q hpq_osf
  rw [hcounit, mul_zero]

end SchurSuperalgebra

end ParitySubmodules

section PredicateWitnesses

namespace SchurSuperalgebra

/-- Non-vacuity witness for `SchurSuperalgebra.BimultiindexEquiv` on $\mathrm{Fin}\, 2$ with
distinct non-fixed multiindices. -/
theorem exists_bimultiindexEquiv :
    ∃ (α : Type) (i j : Fin 2 → α),
      Nontrivial α ∧ i ∘ Equiv.swap 0 1 ≠ i ∧ i ≠ j ∧
        BimultiindexEquiv i j (i ∘ Equiv.swap 0 1) (j ∘ Equiv.swap 0 1) :=
  ⟨Fin 2, ![0, 1], ![1, 0], inferInstance, fun h ↦ Fin.zero_ne_one (congr_fun h 0).symm,
    fun h ↦ Fin.zero_ne_one (congr_fun h 0), ⟨Equiv.swap 0 1, rfl, rfl⟩⟩

/-- Non-tautology witness for `SchurSuperalgebra.BimultiindexEquiv` on $\mathrm{Fin}\, 2$. -/
theorem exists_not_bimultiindexEquiv :
    ∃ (α : Type) (i j k l : Fin 2 → α),
      Nontrivial α ∧ ¬ BimultiindexEquiv i j k l :=
  ⟨Fin 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, inferInstance,
    fun ⟨_, h, _⟩ ↦ Fin.zero_ne_one (congr_fun h 0)⟩

/-- Non-vacuity witness for `SchurSuperalgebra.IsOddSquareFree` on $\mathrm{Fin}\, 3$ with
distinct multiindices, a repeated even pair, and an odd pair. -/
theorem exists_isOddSquareFree :
    ∃ (α : Type) (isOdd : α → Bool) (i j : Fin 3 → α),
      Nontrivial α ∧ i ≠ j ∧ (∃ a b, a ≠ b ∧ i a = i b ∧ j a = j b) ∧
        (∃ t, pairIsOdd isOdd (i t, j t) = true) ∧ IsOddSquareFree isOdd i j :=
  ⟨Fin 3, (· == 2), ![0, 0, 2], ![1, 1, 0], inferInstance,
    fun h ↦ absurd (congr_fun h 0) (by decide), ⟨0, 1, by decide, rfl, rfl⟩, ⟨2, rfl⟩,
    fun a b hab hi hj ↦ by fin_cases a <;> fin_cases b <;> revert hab hi hj <;> decide⟩

/-- Non-tautology witness for `SchurSuperalgebra.IsOddSquareFree` on $\mathrm{Fin}\, 2$. -/
theorem exists_not_isOddSquareFree :
    ∃ (α : Type) (isOdd : α → Bool) (i j : Fin 2 → α),
      Nontrivial α ∧ ¬ IsOddSquareFree isOdd i j :=
  ⟨Fin 2, (· == 1), fun _ ↦ 0, fun _ ↦ 1, inferInstance,
    fun h ↦ Bool.false_ne_true (h 0 1 (by decide) rfl rfl)⟩

/-- Non-vacuity witness for `SchurSuperalgebra.IsOddSquareFreeOrbit` on $\mathrm{Fin}\, 3$ with
distinct multiindices, a repeated even pair, and an odd pair. -/
theorem exists_isOddSquareFreeOrbit :
    ∃ (α : Type) (isOdd : α → Bool) (i j : Fin 3 → α),
      Nontrivial α ∧ i ≠ j ∧ (∃ a b, a ≠ b ∧ i a = i b ∧ j a = j b) ∧
        (∃ t, pairIsOdd isOdd (i t, j t) = true) ∧
        IsOddSquareFreeOrbit isOdd (bimultiindexOrbitMk i j) :=
  ⟨Fin 3, (· == 2), ![0, 0, 2], ![1, 1, 0], inferInstance,
    fun h ↦ absurd (congr_fun h 0) (by decide), ⟨0, 1, by decide, rfl, rfl⟩, ⟨2, rfl⟩,
    (isOddSquareFreeOrbit_mk _ _).mpr
      fun a b hab hi hj ↦ by fin_cases a <;> fin_cases b <;> revert hab hi hj <;> decide⟩

/-- Non-tautology witness for `SchurSuperalgebra.IsOddSquareFreeOrbit` on $\mathrm{Fin}\, 2$. -/
theorem exists_not_isOddSquareFreeOrbit :
    ∃ (α : Type) (isOdd : α → Bool) (i j : Fin 2 → α),
      Nontrivial α ∧ ¬ IsOddSquareFreeOrbit isOdd (bimultiindexOrbitMk i j) :=
  ⟨Fin 2, (· == 1), fun _ ↦ 0, fun _ ↦ 1, inferInstance,
    fun ho ↦ Bool.false_ne_true (((isOddSquareFreeOrbit_mk _ _).mp ho) 0 1 (by decide) rfl rfl)⟩

end SchurSuperalgebra

end PredicateWitnesses
