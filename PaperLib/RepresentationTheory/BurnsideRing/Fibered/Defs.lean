/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BurnsideRing.Fibered.FiberedGSet
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import TauCeti.GroupTheory.DoubleCoset.Finite

/-!
# The Fibered Burnside Algebra and Double-Coset Multiplication

This module defines the $R$-linear $A$-fibered Burnside algebra $B_R^A(G)$
(`RepresentationTheory.FiberedBurnsideAlgebra`) and the $A$-fibered Burnside ring
$B^A(G) = B_{\mathbb{Z}}^A(G)$ (`RepresentationTheory.FiberedBurnsideRing`), together with
coordinate extraction, the standard monomial basis $[H, \varphi]_G$, finite supports, the Burnside
class map `RepresentationTheory.FiberedGSet.toBurnside`, and double-coset multiplication
`RepresentationTheory.FiberedBurnsideAlgebra.basisMul` on basis generators. All results in this
module are proved unconditionally under standard Lean axioms.

## Main definitions

* `RepresentationTheory.FiberedBurnsideAlgebra`, `RepresentationTheory.FiberedBurnsideRing`:
  formal $R$-linear combinations of $G$-orbits of $A$-subcharacters of $G$, equipped with `coeff`,
  `basis`, `support`, `One`, `AddCommMonoid`/`AddCommGroup`, and `Module` structures.
* `RepresentationTheory.FiberedGSet.toBurnside`: the Burnside class map $[X] \in B^A(G)$ counting
  $(G \times A)$-orbits by subcharacter orbit.
* `RepresentationTheory.FiberedBurnsideAlgebra.doubleCosetTerm`,
  `RepresentationTheory.FiberedBurnsideAlgebra.pairBasisMul`,
  `RepresentationTheory.FiberedBurnsideAlgebra.basisMul`,
  `RepresentationTheory.FiberedBurnsideAlgebra.instMul`: Mackey double-coset multiplication on
  standard basis generators and its $R$-bilinear extension to $B_R^A(G)$.

## Main results

* `RepresentationTheory.FiberedBurnsideAlgebra.sum_support_coeff_smul_basis`: finite-support
  decomposition in the standard monomial basis.
* `RepresentationTheory.FiberedGSet.coeff_toBurnside`, `toBurnside_empty`, `toBurnside_unit`,
  `toBurnside_sum`, `toBurnside_ofSubcharacter`, `toBurnside_congr`: orbit-count formula and
  additivity, normalization, and isomorphism invariance of the Burnside class map.
* `RepresentationTheory.FiberedBurnsideAlgebra.doubleCosetTerm_respects`,
  `pairBasisMul_congr`, `basisMul_mk`, `basis_mul_basis`, `basisMul_top_left`,
  `basisMul_top_right`, `one_mul_basis`, `basis_mul_one`: well-definedness, explicit double-coset
  formula, and two-sided unitality of double-coset multiplication on basis generators.

## References

* [A. W. M. Dress, *Contributions to the theory of induced representations*][dress_1973] (1973),
  Classical Algebraic K-Theory, and Connections with Arithmetic, Springer,
  doi:10.1007/bfb0073727.
* [T. tom Dieck, *Transformation Groups*][tom_dieck_1987] (1987), De Gruyter,
  doi:10.1515/9783110858372.
* [R. Boltje, V. Snaith, and P. Symonds, *Algebraicisation of explicit Brauer
  induction*][boltje_snaith_symonds_1992] (1992), Journal of Algebra,
  doi:10.1016/0021-8693(92)90204-y.
* [L. Barker, *Fibred permutation sets and the idempotents and units of monomial Burnside
  rings*][barker_2004] (2004), Journal of Algebra, doi:10.1016/j.jalgebra.2004.07.022.
* [S. Bouc, *Biset Functors for Finite Groups*][bouc_2010] (2010), Springer,
  doi:10.1007/978-3-642-11297-3.
* Benjamín García, Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and
  cyclic fiber groups*, arXiv:2406.14513 (2024) (source licensed under CC BY 4.0).

## Tags

fibered Burnside ring, monomial Burnside algebra, subcharacter, double coset, Mackey formula
-/

public section

open scoped Pointwise

universe u v w w₁ w₂

namespace RepresentationTheory

/-! ### 1. The Fibered Burnside Algebra and Standard Basis -/

/-- The $R$-module (and, for finite $G$ and commutative $A$, $R$-algebra) $B_R^A(G)$ of finitely
supported formal $R$-linear combinations of $G$-orbits of $A$-subcharacters of $G$. -/
@[ext]
structure FiberedBurnsideAlgebra (R : Type*) (G : Type u) (A : Type v)
    [Semiring R] [Group G] [Group A] where
  /-- The underlying finitely supported coefficient map $o \mapsto \mathrm{coeff}_o(a)$. -/
  toFinsupp : SubcharacterOrbit G A →₀ R

/-- The $A$-fibered Burnside ring $B^A(G) = B_{\mathbb{Z}}^A(G)$. -/
abbrev FiberedBurnsideRing (G : Type u) (A : Type v) [Group G] [Group A] :=
  FiberedBurnsideAlgebra ℤ G A

namespace FiberedBurnsideAlgebra

section ModuleAndBasis

variable {R : Type*} {G : Type u} {A : Type v} [Semiring R] [Group G] [Group A]

/-- The coefficient $\mathrm{coeff}_o(a) \in R$ of $o \in G \backslash \mathcal{M}_G^A$ in $a$.
-/
@[expose] def coeff (a : FiberedBurnsideAlgebra R G A) (o : SubcharacterOrbit G A) : R :=
  a.toFinsupp o

/-- Unfolding lemma for `FiberedBurnsideAlgebra.coeff`. -/
lemma coeff_def (a : FiberedBurnsideAlgebra R G A) (o : SubcharacterOrbit G A) :
    a.coeff o = a.toFinsupp o := rfl

/-- Two elements of `FiberedBurnsideAlgebra R G A` are equal when all coefficients coincide. -/
lemma ext_coeff {a b : FiberedBurnsideAlgebra R G A} (h : ∀ o, a.coeff o = b.coeff o) : a = b :=
  FiberedBurnsideAlgebra.ext (Finsupp.ext h)

/-- Zero element of $B_R^A(G)$. -/
instance instZero : Zero (FiberedBurnsideAlgebra R G A) := ⟨⟨0⟩⟩

/-- Addition of elements in $B_R^A(G)$. -/
noncomputable instance instAdd : Add (FiberedBurnsideAlgebra R G A) :=
  ⟨fun a b ↦ ⟨a.toFinsupp + b.toFinsupp⟩⟩

/-- Natural-number scalar multiplication on $B_R^A(G)$. -/
noncomputable instance instSMulNat : SMul ℕ (FiberedBurnsideAlgebra R G A) :=
  ⟨fun n a ↦ ⟨n • a.toFinsupp⟩⟩

/-- Additive commutative monoid structure on $B_R^A(G)$. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (FiberedBurnsideAlgebra R G A) :=
  Function.Injective.addCommMonoid toFinsupp (fun _ _ h ↦ FiberedBurnsideAlgebra.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Scalar multiplication by $R$ on $B_R^A(G)$. -/
noncomputable instance instSMul : SMul R (FiberedBurnsideAlgebra R G A) :=
  ⟨fun r a ↦ ⟨r • a.toFinsupp⟩⟩

/-- Left $R$-module structure on $B_R^A(G)$. -/
noncomputable instance instModule : Module R (FiberedBurnsideAlgebra R G A) :=
  Function.Injective.module R
    { toFun := toFinsupp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ FiberedBurnsideAlgebra.ext h) (fun _ _ ↦ rfl)

/-- Underlying finitely supported function of `0`. -/
@[simp, grind =] lemma toFinsupp_zero : (0 : FiberedBurnsideAlgebra R G A).toFinsupp = 0 := rfl

/-- Underlying finitely supported function of `a + b`. -/
@[simp, grind =] lemma toFinsupp_add (a b : FiberedBurnsideAlgebra R G A) :
    (a + b).toFinsupp = a.toFinsupp + b.toFinsupp := rfl

/-- Underlying finitely supported function of `r • a`. -/
@[simp, grind =] lemma toFinsupp_smul (r : R) (a : FiberedBurnsideAlgebra R G A) :
    (r • a).toFinsupp = r • a.toFinsupp := rfl

/-- Every coefficient of $0 \in B_R^A(G)$ is $0$. -/
@[simp, grind =] lemma coeff_zero (o : SubcharacterOrbit G A) :
    (0 : FiberedBurnsideAlgebra R G A).coeff o = 0 := rfl

/-- Coefficients in $B_R^A(G)$ are additive. -/
@[simp, grind =] lemma coeff_add (a b : FiberedBurnsideAlgebra R G A) (o : SubcharacterOrbit G A) :
    (a + b).coeff o = a.coeff o + b.coeff o := rfl

/-- Coefficients in $B_R^A(G)$ commute with scalar multiplication by $R$. -/
@[simp, grind =] lemma coeff_smul (r : R) (a : FiberedBurnsideAlgebra R G A)
    (o : SubcharacterOrbit G A) : (r • a).coeff o = r * a.coeff o := by simp [coeff]

/-- Coefficient extraction $\mathrm{coeff}_o : B_R^A(G) \to+ R$. -/
@[expose] def coeffAddMonoidHom (o : SubcharacterOrbit G A) : FiberedBurnsideAlgebra R G A →+ R
    where
  toFun a := a.coeff o
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Unfolding lemma for `FiberedBurnsideAlgebra.coeffAddMonoidHom`. -/
lemma coeffAddMonoidHom_def (o : SubcharacterOrbit G A) :
    (coeffAddMonoidHom o : FiberedBurnsideAlgebra R G A →+ R) =
      { toFun := fun a ↦ a.coeff o, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } := rfl

/-- Evaluating `coeffAddMonoidHom o` on $a$ gives `a.coeff o`. -/
@[simp, grind =] lemma coeffAddMonoidHom_apply (o : SubcharacterOrbit G A)
    (a : FiberedBurnsideAlgebra R G A) : coeffAddMonoidHom o a = a.coeff o := rfl

/-- Coefficients in $B_R^A(G)$ commute with finite sums. -/
@[simp] lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → FiberedBurnsideAlgebra R G A)
    (o : SubcharacterOrbit G A) : (∑ i ∈ s, f i).coeff o = ∑ i ∈ s, (f i).coeff o :=
  map_sum (coeffAddMonoidHom o) f s

/-- The standard monomial basis element $[H, \varphi]_G \in B_R^A(G)$. -/
@[expose] noncomputable def basis (o : SubcharacterOrbit G A) : FiberedBurnsideAlgebra R G A :=
  ⟨Finsupp.single o 1⟩

/-- Unfolding lemma for `FiberedBurnsideAlgebra.basis`. -/
lemma basis_def (o : SubcharacterOrbit G A) :
    (basis o : FiberedBurnsideAlgebra R G A) = ⟨Finsupp.single o 1⟩ := rfl

/-- Underlying finitely supported function of `FiberedBurnsideAlgebra.basis o`. -/
@[simp, grind =] lemma toFinsupp_basis (o : SubcharacterOrbit G A) :
    (basis o : FiberedBurnsideAlgebra R G A).toFinsupp = Finsupp.single o 1 := rfl

/-- The coefficient of `basis o` at `o` itself is $1$. -/
@[simp, grind =] lemma coeff_basis_self (o : SubcharacterOrbit G A) :
    (basis o : FiberedBurnsideAlgebra R G A).coeff o = 1 := by simp [basis, coeff]

/-- Evaluating `basis o` at any distinct orbit $o' \ne o$ gives $0$. -/
lemma coeff_basis_of_ne {o o' : SubcharacterOrbit G A} (h : o ≠ o') :
    (basis o : FiberedBurnsideAlgebra R G A).coeff o' = 0 := by simp [basis, coeff, h]

/-- Kronecker formula for the coefficients of `FiberedBurnsideAlgebra.basis o`. -/
lemma coeff_basis [DecidableEq (SubcharacterOrbit G A)] (o o' : SubcharacterOrbit G A) :
    (basis o : FiberedBurnsideAlgebra R G A).coeff o' = if o = o' then 1 else 0 := by
  simp [basis, coeff, Finsupp.single_apply, eq_comm]

/-- The basis map $o \mapsto [H, \varphi]_G$ is injective when $R$ is nontrivial. -/
lemma basis_injective [Nontrivial R] :
    Function.Injective (basis (R := R) (G := G) (A := A)) :=
  fun _ _ h ↦ Finsupp.single_left_injective one_ne_zero (congr_arg toFinsupp h)

/-- Every basis element $[H, \varphi]_G \in B_R^A(G)$ is non-zero when $R$ is nontrivial. -/
lemma basis_ne_zero [Nontrivial R] (o : SubcharacterOrbit G A) :
    (basis o : FiberedBurnsideAlgebra R G A) ≠ 0 :=
  fun h ↦ one_ne_zero (α := R) (by simpa using congr_arg (·.coeff o) h)

/-- Multiplicative identity $1 := [G, 1]_G$ of $B_R^A(G)$. -/
noncomputable instance instOne : One (FiberedBurnsideAlgebra R G A) where
  one := basis (SubcharacterOrbit.mk ⟨⊤, 1⟩)

/-- Unfolding lemma for the multiplicative identity $1 = [G, 1]_G$ of $B_R^A(G)$. -/
lemma one_def : (1 : FiberedBurnsideAlgebra R G A) = basis (SubcharacterOrbit.mk ⟨⊤, 1⟩) := rfl

/-- When $R$ is nontrivial, $B_R^A(G)$ is nontrivial, witnessed by $[G, 1]_G \ne 0$. -/
instance instNontrivial [Nontrivial R] : Nontrivial (FiberedBurnsideAlgebra R G A) :=
  ⟨⟨1, 0, basis_ne_zero _⟩⟩

/-- The finite set of subcharacter orbits at which $a \in B_R^A(G)$ has non-zero coefficient. -/
@[expose] def support (a : FiberedBurnsideAlgebra R G A) : Finset (SubcharacterOrbit G A) :=
  a.toFinsupp.support

/-- Unfolding lemma for `FiberedBurnsideAlgebra.support`. -/
lemma support_def (a : FiberedBurnsideAlgebra R G A) : a.support = a.toFinsupp.support := rfl

/-- An orbit $o$ lies in `a.support` iff `a.coeff o ≠ 0`. -/
@[simp, grind =] lemma mem_support_iff {a : FiberedBurnsideAlgebra R G A}
    {o : SubcharacterOrbit G A} : o ∈ a.support ↔ a.coeff o ≠ 0 := Finsupp.mem_support_iff

/-- The support of $0 \in B_R^A(G)$ is empty. -/
@[simp, grind =] lemma support_zero : (0 : FiberedBurnsideAlgebra R G A).support = ∅ :=
  Finsupp.support_zero

/-- The support of `basis o` is `{o}` when $R$ is nontrivial. -/
@[simp, grind =] lemma support_basis [Nontrivial R] (o : SubcharacterOrbit G A) :
    (basis o : FiberedBurnsideAlgebra R G A).support = {o} :=
  Finsupp.support_single o one_ne_zero

/-- Decomposition over finite support:
$a = \sum_{o \in \mathrm{supp}(a)} \mathrm{coeff}_o(a) \cdot o$. -/
theorem sum_support_coeff_smul_basis (a : FiberedBurnsideAlgebra R G A) :
    ∑ o ∈ a.support, a.coeff o • basis o = a := by
  classical
  refine ext_coeff fun o' ↦ ?_
  have hsum :
      (∑ o ∈ a.support, (a.coeff o • (basis o : FiberedBurnsideAlgebra R G A)).coeff o') =
        ∑ o ∈ a.support, if o = o' then a.coeff o else 0 :=
    Finset.sum_congr rfl fun o _ ↦ by simp [coeff_basis]
  rw [coeff_sum, hsum, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (not_not.mp (mt mem_support_iff.mpr h)).symm

end ModuleAndBasis

section RingModule

variable {R : Type*} {G : Type u} {A : Type v} [Ring R] [Group G] [Group A]

/-- Negation of elements in $B_R^A(G)$. -/
noncomputable instance instNeg : Neg (FiberedBurnsideAlgebra R G A) :=
  ⟨fun a ↦ ⟨-a.toFinsupp⟩⟩

/-- Subtraction of elements in $B_R^A(G)$. -/
noncomputable instance instSub : Sub (FiberedBurnsideAlgebra R G A) :=
  ⟨fun a b ↦ ⟨a.toFinsupp - b.toFinsupp⟩⟩

/-- Integer scalar multiplication on $B_R^A(G)$ when $R$ is a ring. -/
noncomputable instance instSMulInt : SMul ℤ (FiberedBurnsideAlgebra R G A) :=
  ⟨fun n a ↦ ⟨n • a.toFinsupp⟩⟩

/-- Additive commutative group structure on $B_R^A(G)$ when $R$ is a ring. -/
noncomputable instance instAddCommGroup : AddCommGroup (FiberedBurnsideAlgebra R G A) :=
  Function.Injective.addCommGroup toFinsupp (fun _ _ h ↦ FiberedBurnsideAlgebra.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Underlying finitely supported function of `-a`. -/
@[simp, grind =] lemma toFinsupp_neg (a : FiberedBurnsideAlgebra R G A) :
    (-a).toFinsupp = -a.toFinsupp := rfl

/-- Underlying finitely supported function of `a - b`. -/
@[simp, grind =] lemma toFinsupp_sub (a b : FiberedBurnsideAlgebra R G A) :
    (a - b).toFinsupp = a.toFinsupp - b.toFinsupp := rfl

/-- Coefficients in $B_R^A(G)$ preserve negation. -/
@[simp, grind =] lemma coeff_neg (a : FiberedBurnsideAlgebra R G A) (o : SubcharacterOrbit G A) :
    (-a).coeff o = -a.coeff o := rfl

/-- Coefficients in $B_R^A(G)$ preserve subtraction. -/
@[simp, grind =] lemma coeff_sub (a b : FiberedBurnsideAlgebra R G A) (o : SubcharacterOrbit G A) :
    (a - b).coeff o = a.coeff o - b.coeff o := rfl

end RingModule

end FiberedBurnsideAlgebra

/-! ### 2. Burnside Class of a Fibered $G$-Set -/

namespace FiberedGSet

section ToBurnside

variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- The class $[X] \in B^A(G)$ counting the $(G \times A)$-orbits of each subcharacter orbit. -/
@[expose] noncomputable def toBurnside (X : FiberedGSet.{u, v, w} G A) : FiberedBurnsideRing G A :=
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient (G × A) X.carrier)
  ∑ q : MulAction.orbitRel.Quotient (G × A) X.carrier,
    FiberedBurnsideAlgebra.basis (orbitSubcharacter q)

/-- Unfolding lemma for `FiberedGSet.toBurnside`. -/
lemma toBurnside_def (X : FiberedGSet.{u, v, w} G A) :
    X.toBurnside =
      let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (G × A) X.carrier)
      ∑ q : MulAction.orbitRel.Quotient (G × A) X.carrier,
        FiberedBurnsideAlgebra.basis (orbitSubcharacter q) := rfl

/-- The coefficient of `[X]` at `o` is the number of $(G \times A)$-orbits in $X$ of type `o`. -/
theorem coeff_toBurnside (X : FiberedGSet.{u, v, w} G A) (o : SubcharacterOrbit G A) :
    X.toBurnside.coeff o =
      (Nat.card {q : MulAction.orbitRel.Quotient (G × A) X.carrier //
        orbitSubcharacter q = o} : ℤ) := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (G × A) X.carrier)
  rw [toBurnside_def, FiberedBurnsideAlgebra.coeff_sum]
  simp only [FiberedBurnsideAlgebra.coeff_basis, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- The Burnside class of the empty $A$-fibered $G$-set is $0$. -/
@[simp, grind =]
theorem toBurnside_empty : (empty G A : FiberedGSet.{u, v, w} G A).toBurnside = 0 := by
  refine FiberedBurnsideAlgebra.ext_coeff fun o ↦ ?_
  rw [coeff_toBurnside, FiberedBurnsideAlgebra.coeff_zero, Nat.cast_eq_zero, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨q, _⟩ ↦ Quotient.inductionOn q isEmptyElim⟩

/-- The Burnside class of the unit $A$-fibered $G$-set is $1 = [G, 1]_G$. -/
@[simp, grind =]
theorem toBurnside_unit : (unit G A).toBurnside = 1 := by
  let x₁ : (unit G A).carrier := (1 : A)
  let q₀ : MulAction.orbitRel.Quotient (G × A) (unit G A).carrier := Quotient.mk _ x₁
  have huniq : Unique (MulAction.orbitRel.Quotient (G × A) (unit G A).carrier) :=
    ⟨⟨q₀⟩, fun q ↦ Quotient.inductionOn q fun (b : A) ↦
      Quotient.sound ⟨((1 : G), b), by
        change (unit G A).action.smul (1, b) (1 : A) = b
        rw [unit_smul, mul_one]⟩⟩
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (G × A) (unit G A).carrier)
  rw [toBurnside_def, Fintype.sum_unique]
  have hdef : (default : MulAction.orbitRel.Quotient (G × A) (unit G A).carrier) = q₀ :=
    Subsingleton.elim _ _
  rw [hdef, orbitSubcharacter_mk, FiberedBurnsideAlgebra.one_def]; congr 2
  refine Subcharacter.ext (eq_top_iff.mpr fun g _ ↦
    (mem_pointSubgroup_iff (X := unit G A) (x := x₁)).mpr ⟨(1 : A), by
      change (unit G A).action.smul (g, (1 : A)) x₁ = x₁
      rw [unit_smul, one_mul]⟩) fun x _ _ ↦ ?_
  have hmem : (x, (1 : A)) ∈ MulAction.stabilizer (G × A) x₁ := by
    change (unit G A).action.smul (x, (1 : A)) x₁ = x₁
    rw [unit_smul, one_mul]
  rw [← pointSubcharacter_graph x₁, Subcharacter.mem_graph_iff] at hmem
  exact hmem.2.symm

private lemma pointSubcharacter_sum_inl (X : FiberedGSet.{u, v, w₁} G A)
    (Y : FiberedGSet.{u, v, w₂} G A) (x : X.carrier) :
    pointSubcharacter (X := X.sum Y) (Sum.inl x) = pointSubcharacter x := by
  rw [← Subcharacter.graph_eq_iff, pointSubcharacter_graph (X := X.sum Y) (Sum.inl x),
    pointSubcharacter_graph x]
  ext ga
  simp only [MulAction.mem_stabilizer_iff]
  change Sum.inl (ga • x) = (Sum.inl x : X.carrier ⊕ Y.carrier) ↔ ga • x = x
  exact Sum.inl.inj_iff

private lemma pointSubcharacter_sum_inr (X : FiberedGSet.{u, v, w₁} G A)
    (Y : FiberedGSet.{u, v, w₂} G A) (y : Y.carrier) :
    pointSubcharacter (X := X.sum Y) (Sum.inr y) = pointSubcharacter y := by
  rw [← Subcharacter.graph_eq_iff, pointSubcharacter_graph (X := X.sum Y) (Sum.inr y),
    pointSubcharacter_graph y]
  ext ga
  simp only [MulAction.mem_stabilizer_iff]
  change Sum.inr (ga • y) = (Sum.inr y : X.carrier ⊕ Y.carrier) ↔ ga • y = y
  exact Sum.inr.inj_iff

/-- The Burnside class of a disjoint union $X \sqcup Y$ is `[X] + [Y]`. -/
@[simp, grind =]
theorem toBurnside_sum (X : FiberedGSet.{u, v, w₁} G A) (Y : FiberedGSet.{u, v, w₂} G A) :
    (X.sum Y).toBurnside = X.toBurnside + Y.toBurnside := by
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (G × A) X.carrier)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (G × A) Y.carrier)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (G × A) (X.sum Y).carrier)
  -- Step 1: Partition the $(G \times A)$-orbits of $X \sqcup Y$ into those of $X$ and those of $Y$.
  let e : MulAction.orbitRel.Quotient (G × A) X.carrier ⊕
      MulAction.orbitRel.Quotient (G × A) Y.carrier ≃
      MulAction.orbitRel.Quotient (G × A) (X.sum Y).carrier :=
    { toFun := Sum.elim
        (Quotient.map (Sum.inl : X.carrier → (X.sum Y).carrier)
          fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Sum.inl hg⟩)
        (Quotient.map (Sum.inr : Y.carrier → (X.sum Y).carrier)
          fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Sum.inr hg⟩)
      invFun := Quotient.lift
        (Sum.elim (fun x : X.carrier ↦ Sum.inl (Quotient.mk _ x))
          (fun y : Y.carrier ↦ Sum.inr (Quotient.mk _ y)))
        (fun a b ⟨g, hg⟩ ↦ by
          rcases a with x₁ | y₁ <;> rcases b with x₂ | y₂
          · exact congrArg Sum.inl (Quotient.sound ⟨g, Sum.inl.inj hg⟩)
          · exact False.elim (Sum.inl_ne_inr hg.symm)
          · exact False.elim (Sum.inr_ne_inl hg.symm)
          · exact congrArg Sum.inr (Quotient.sound ⟨g, Sum.inr.inj hg⟩))
      left_inv := fun s ↦ by rcases s with q | q <;> induction q using Quotient.inductionOn <;> rfl
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | h z => rcases z with x | y <;> rfl }
  -- Step 2: Check that orbit subcharacters are preserved on each summand, then split the sum.
  have he : ∀ s, orbitSubcharacter (e s) = Sum.elim orbitSubcharacter orbitSubcharacter s := by
    rintro (q | q)
    · induction q using Quotient.inductionOn with | h x =>
      exact congrArg SubcharacterOrbit.mk (pointSubcharacter_sum_inl X Y x)
    · induction q using Quotient.inductionOn with | h y =>
      exact congrArg SubcharacterOrbit.mk (pointSubcharacter_sum_inr X Y y)
  rw [toBurnside_def, toBurnside_def, toBurnside_def]
  rw [← Fintype.sum_equiv e (fun s ↦ FiberedBurnsideAlgebra.basis (orbitSubcharacter (e s)))
    (fun q ↦ FiberedBurnsideAlgebra.basis (orbitSubcharacter q)) (fun _ ↦ rfl)]
  simp only [he, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The Burnside class of `(G × A) ⧸ p.graph` is `[p]_G`. -/
@[simp, grind =]
theorem toBurnside_ofSubcharacter (p : Subcharacter G A) :
    (ofSubcharacter p).toBurnside = FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p) := by
  let x₀ : (ofSubcharacter p).carrier := ((1 : G × A) : (G × A) ⧸ p.graph)
  let q₀ : MulAction.orbitRel.Quotient (G × A) (ofSubcharacter p).carrier := Quotient.mk _ x₀
  have huniq : Unique (MulAction.orbitRel.Quotient (G × A) (ofSubcharacter p).carrier) :=
    ⟨⟨q₀⟩, fun q ↦ Quotient.inductionOn q fun x ↦ by
      induction x using QuotientGroup.induction_on with | H g =>
      exact Quotient.sound ⟨g, by
        change ((g * (1 : G × A) : G × A) : (G × A) ⧸ p.graph) = ((g : G × A) : (G × A) ⧸ p.graph)
        rw [mul_one]⟩⟩
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (G × A) (ofSubcharacter p).carrier)
  rw [toBurnside_def, Fintype.sum_unique]
  have hdef : (default : MulAction.orbitRel.Quotient (G × A) (ofSubcharacter p).carrier) = q₀ :=
    Subsingleton.elim _ _
  rw [hdef, orbitSubcharacter_mk]; congr 2; symm
  refine pointSubcharacter_unique x₀ ?_
  change p.graph = MulAction.stabilizer (G × A) ((1 : G × A) : (G × A) ⧸ p.graph)
  rw [MulAction.stabilizer_quotient]

/-- Equivariantly isomorphic $A$-fibered $G$-sets have equal Burnside classes. -/
theorem toBurnside_congr {X : FiberedGSet.{u, v, w₁} G A} {Y : FiberedGSet.{u, v, w₂} G A}
    (h : X.IsEquiv Y) : X.toBurnside = Y.toBurnside := by
  obtain ⟨e, he⟩ := h
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (G × A) X.carrier)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (G × A) Y.carrier)
  let qe : MulAction.orbitRel.Quotient (G × A) X.carrier ≃
      MulAction.orbitRel.Quotient (G × A) Y.carrier :=
    Quotient.congr e fun x₁ x₂ ↦
      ⟨fun ⟨g, hg⟩ ↦ ⟨g, by rw [← hg, he g x₂]⟩,
       fun ⟨g, hg⟩ ↦ ⟨g, by
         change g • x₂ = x₁
         have h1 : g • x₂ = e.symm (e (g • x₂)) := (e.symm_apply_apply _).symm
         rw [h1, (he g x₂ : e (g • x₂) = g • e x₂)]
         have hg' : g • e x₂ = e x₁ := hg
         rw [hg', e.symm_apply_apply]⟩⟩
  have hsub : ∀ q, orbitSubcharacter (qe q) = orbitSubcharacter q := fun q ↦
    Quotient.inductionOn q fun x ↦ by
      change SubcharacterOrbit.mk (pointSubcharacter (e x)) =
        SubcharacterOrbit.mk (pointSubcharacter x)
      congr 1; rw [← Subcharacter.graph_eq_iff, pointSubcharacter_graph, pointSubcharacter_graph]
      ext ga; simp only [MulAction.mem_stabilizer_iff, ← he ga x, e.apply_eq_iff_eq]
  rw [toBurnside_def, toBurnside_def]
  exact Fintype.sum_equiv qe _ _ fun q ↦ by rw [hsub q]

end ToBurnside

end FiberedGSet

/-! ### 3. Double-Coset Multiplication on Basis Elements -/

namespace FiberedBurnsideAlgebra

section DoubleCosetMul

variable {R : Type*} {G : Type u} {A : Type v} [Semiring R] [Group G] [CommGroup A]

private lemma conj_smul_eq_self_of_mem {H : Subgroup G} {h : G} (hh : h ∈ H) :
    MulAut.conj h • H = H := by
  ext y; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  refine ⟨fun hy ↦ ?_, fun hy ↦ by
    simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hh) hy) hh⟩
  have hy_eq : y = h * (h⁻¹ * y * h) * h⁻¹ := by group
  rw [hy_eq]; exact H.mul_mem (H.mul_mem hh (by simpa [mul_assoc] using hy)) (H.inv_mem hh)

/-- Representative independence of the double-coset subcharacter orbit summand. -/
lemma doubleCosetTerm_respects (p₁ p₂ : Subcharacter G A) (g₁ g₂ : G)
    (hrel : DoubleCoset.setoid (p₁.subgroup : Set G) p₂.subgroup g₁ g₂) :
    SubcharacterOrbit.mk
        ⟨p₁.subgroup ⊓ (MulAut.conj g₁ • p₂.subgroup),
          p₁.hom.comp (Subgroup.inclusion inf_le_left) *
            (Subcharacter.conjHom g₁ p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩ =
      SubcharacterOrbit.mk
        ⟨p₁.subgroup ⊓ (MulAut.conj g₂ • p₂.subgroup),
          p₁.hom.comp (Subgroup.inclusion inf_le_left) *
            (Subcharacter.conjHom g₂ p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩ := by
  -- Step 1: Write $g_2 = h g_1 k$ with $h \in H$, $k \in K$, and match the subgroups via $h$.
  obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hrel
  rw [SubcharacterOrbit.mk_eq_mk_iff]; refine ⟨h, ?_⟩
  have hconj_k : MulAut.conj k • p₂.subgroup = p₂.subgroup := conj_smul_eq_self_of_mem hk
  have hconj_h : MulAut.conj h • p₁.subgroup = p₁.subgroup := conj_smul_eq_self_of_mem hh
  let q₁ : Subcharacter G A :=
    ⟨p₁.subgroup ⊓ (MulAut.conj g₁ • p₂.subgroup),
      p₁.hom.comp (Subgroup.inclusion inf_le_left) *
        (Subcharacter.conjHom g₁ p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩
  let q₂ : Subcharacter G A :=
    ⟨p₁.subgroup ⊓ (MulAut.conj (h * g₁ * k) • p₂.subgroup),
      p₁.hom.comp (Subgroup.inclusion inf_le_left) *
        (Subcharacter.conjHom (h * g₁ * k) p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩
  have hsub : (h • q₁).subgroup = q₂.subgroup := by
    rw [Subcharacter.smul_subgroup]
    change MulAut.conj h • (p₁.subgroup ⊓ (MulAut.conj g₁ • p₂.subgroup)) =
      p₁.subgroup ⊓ (MulAut.conj (h * g₁ * k) • p₂.subgroup)
    rw [Subgroup.smul_inf, hconj_h, ← mul_smul,
      ← map_mul (MulAut.conj : G →* MulAut G) h g₁]
    conv_rhs =>
      rw [map_mul (MulAut.conj : G →* MulAut G) (h * g₁) k, mul_smul, hconj_k]
  -- Step 2: Compare the conjugated character values using commutativity of $A$.
  change h • q₁ = q₂
  refine Subcharacter.ext hsub fun x hx hx' ↦ ?_
  have hx1 : x ∈ p₁.subgroup := hx'.1
  have hxh : h⁻¹ * x * h ∈ p₁.subgroup := by
    have hx_conj : x ∈ MulAut.conj h • p₁.subgroup := hconj_h.symm ▸ hx1
    simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx_conj
  have h1 : p₁.hom ⟨h⁻¹ * x * h, hxh⟩ = p₁.hom ⟨x, hx1⟩ := by
    simpa [Subcharacter.conjHom_apply] using
      Subcharacter.conjHom_triv_apply hh p₁.hom x (hconj_h.symm ▸ hx1) hx1
  have hxg_conj : g₁⁻¹ * (h⁻¹ * x * h) * g₁ ∈ MulAut.conj k • p₂.subgroup := by
    have hx2 : x ∈ MulAut.conj (h * g₁ * k) • p₂.subgroup := hx'.2
    rw [map_mul, mul_smul, map_mul, mul_smul] at hx2
    have h2' := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx2
    simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp h2'
  have hxg : g₁⁻¹ * (h⁻¹ * x * h) * g₁ ∈ p₂.subgroup := hconj_k ▸ hxg_conj
  have h2 : p₂.hom ⟨g₁⁻¹ * (h⁻¹ * x * h) * g₁, hxg⟩ =
      p₂.hom ⟨(h * g₁ * k)⁻¹ * x * (h * g₁ * k), by
        simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx'.2⟩ := by
    have hmem := Subcharacter.conjHom_triv_apply hk p₂.hom (g₁⁻¹ * (h⁻¹ * x * h) * g₁) hxg_conj hxg
    refine hmem.symm.trans ?_
    simp only [Subcharacter.conjHom_apply]; exact congrArg p₂.hom (Subtype.ext (by group))
  rw [Subcharacter.smul_hom_apply]
  change p₁.hom ⟨h⁻¹ * x * h, _⟩ * p₂.hom ⟨g₁⁻¹ * (h⁻¹ * x * h) * g₁, _⟩ =
    p₁.hom ⟨x, hx1⟩ * p₂.hom ⟨(h * g₁ * k)⁻¹ * x * (h * g₁ * k), _⟩
  rw [h1, h2]

/-- The subcharacter orbit summand $\bigl[H \cap {}^g K,\, \varphi|_{H \cap {}^g K} \cdot
({}^g\psi)|_{H \cap {}^g K}\bigr]_G$ indexed by $H g K \in H \backslash G / K$. -/
@[expose] def doubleCosetTerm (p₁ p₂ : Subcharacter G A) :
    DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup → SubcharacterOrbit G A :=
  Quotient.lift
    (fun g : G ↦ SubcharacterOrbit.mk
      ⟨p₁.subgroup ⊓ (MulAut.conj g • p₂.subgroup),
        p₁.hom.comp (Subgroup.inclusion inf_le_left) *
          (Subcharacter.conjHom g p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩)
    (doubleCosetTerm_respects p₁ p₂)

/-- Unfolding lemma for `FiberedBurnsideAlgebra.doubleCosetTerm`. -/
lemma doubleCosetTerm_def (p₁ p₂ : Subcharacter G A) :
    doubleCosetTerm p₁ p₂ = Quotient.lift
      (fun g : G ↦ SubcharacterOrbit.mk
        ⟨p₁.subgroup ⊓ (MulAut.conj g • p₂.subgroup),
          p₁.hom.comp (Subgroup.inclusion inf_le_left) *
            (Subcharacter.conjHom g p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩)
      (doubleCosetTerm_respects p₁ p₂) := rfl

/-- Evaluating `doubleCosetTerm` on `DoubleCoset.mk p₁.subgroup p₂.subgroup g`. -/
@[simp, grind =]
lemma doubleCosetTerm_mk (p₁ p₂ : Subcharacter G A) (g : G) :
    doubleCosetTerm p₁ p₂ (DoubleCoset.mk p₁.subgroup p₂.subgroup g) =
      SubcharacterOrbit.mk
        ⟨p₁.subgroup ⊓ (MulAut.conj g • p₂.subgroup),
          p₁.hom.comp (Subgroup.inclusion inf_le_left) *
            (Subcharacter.conjHom g p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩ := rfl

/-- Evaluating `doubleCosetTerm` at a double coset `d` via its representative `d.out`. -/
lemma doubleCosetTerm_apply (p₁ p₂ : Subcharacter G A)
    (d : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup) :
    doubleCosetTerm p₁ p₂ d =
      SubcharacterOrbit.mk
        ⟨p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup),
          p₁.hom.comp (Subgroup.inclusion inf_le_left) *
            (Subcharacter.conjHom d.out p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩ := by
  conv_lhs => rw [← DoubleCoset.out_eq' d, doubleCosetTerm_mk]

/-- Representative-level double-coset product of two subcharacters. -/
@[expose] noncomputable def pairBasisMul [Finite G] (p₁ p₂ : Subcharacter G A) :
    FiberedBurnsideAlgebra R G A :=
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup)
  ∑ d : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup, basis (doubleCosetTerm p₁ p₂ d)

/-- Unfolding lemma for `FiberedBurnsideAlgebra.pairBasisMul`. -/
lemma pairBasisMul_def [Finite G] (p₁ p₂ : Subcharacter G A) :
    (pairBasisMul p₁ p₂ : FiberedBurnsideAlgebra R G A) =
      let _ := Fintype.ofFinite (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup)
      ∑ d : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup,
        basis (doubleCosetTerm p₁ p₂ d) := rfl

/-- Congruence of `pairBasisMul` along $G$-conjugation of subcharacter representatives. -/
lemma pairBasisMul_congr [Finite G] {p₁ p₂ q₁ q₂ : Subcharacter G A}
    (h₁ : Subcharacter.subcharacterSetoid G A p₁ q₁)
    (h₂ : Subcharacter.subcharacterSetoid G A p₂ q₂) :
    pairBasisMul (R := R) p₁ p₂ = pairBasisMul (R := R) q₁ q₂ := by
  -- Step 1: Reindex double cosets via $g \mapsto x g y^{-1}$ for conjugated representatives.
  rcases MulAction.orbitRel_apply.mp h₁ with ⟨x, rfl⟩
  rcases MulAction.orbitRel_apply.mp h₂ with ⟨y, rfl⟩
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (q₁.subgroup : Set G) q₂.subgroup)
  let _ := Fintype.ofFinite
    (DoubleCoset.Quotient ((x • q₁).subgroup : Set G) (y • q₂).subgroup)
  let e : DoubleCoset.Quotient (q₁.subgroup : Set G) q₂.subgroup ≃
      DoubleCoset.Quotient ((x • q₁).subgroup : Set G) (y • q₂).subgroup :=
    Quotient.congr ((Equiv.mulLeft x).trans (Equiv.mulRight y⁻¹)) fun a b ↦ by
      rw [DoubleCoset.rel_iff, DoubleCoset.rel_iff]
      refine ⟨fun ⟨h, hh, k, hk, hab⟩ ↦
          ⟨x * h * x⁻¹, Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr
            (by simpa [mul_assoc] using hh), y * k * y⁻¹,
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simpa [mul_assoc] using hk), ?_⟩,
        fun ⟨h, hh, k, hk, hab⟩ ↦
          ⟨x⁻¹ * h * x, by
            simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hh,
            y⁻¹ * k * y, by
              simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hk, ?_⟩⟩
      · dsimp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]; rw [hab]; group
      · dsimp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight] at hab
        simpa [mul_assoc] using congr_arg (fun z ↦ x⁻¹ * z * y) hab
  -- Step 2: Match each reindexed double-coset summand up to $x^{-1}$-conjugation.
  refine (Fintype.sum_equiv e
    (fun d ↦ (basis (doubleCosetTerm q₁ q₂ d) : FiberedBurnsideAlgebra R G A))
    (fun d ↦ basis (doubleCosetTerm (x • q₁) (y • q₂) d)) fun d ↦ ?_).symm
  induction d using Quotient.inductionOn with | h g =>
  change (basis (doubleCosetTerm q₁ q₂ (DoubleCoset.mk q₁.subgroup q₂.subgroup g)) :
      FiberedBurnsideAlgebra R G A) =
    basis (doubleCosetTerm (x • q₁) (y • q₂)
      (DoubleCoset.mk (x • q₁).subgroup (y • q₂).subgroup (x * g * y⁻¹)))
  symm; congr 1; simp only [doubleCosetTerm_mk, SubcharacterOrbit.mk_eq_mk_iff]; refine ⟨x⁻¹, ?_⟩
  have hsub : MulAut.conj x⁻¹ •
      ((x • q₁).subgroup ⊓ (MulAut.conj (x * g * y⁻¹) • (y • q₂).subgroup)) =
      q₁.subgroup ⊓ (MulAut.conj g • q₂.subgroup) := by
    rw [Subgroup.smul_inf, Subcharacter.smul_subgroup, Subcharacter.smul_subgroup,
      ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, ← mul_smul, ← map_mul,
      ← mul_smul, ← map_mul]
    have hconj : x⁻¹ * (x * g * y⁻¹) * y = g := by group
    rw [hconj]
  refine Subcharacter.ext hsub fun z hz hz' ↦ ?_
  simp only [Subcharacter.smul_hom_apply, MonoidHom.mul_apply, MonoidHom.comp_apply,
    Subgroup.coe_inclusion, Subcharacter.conjHom_apply, inv_inv]
  congr 1
  · exact congrArg q₁.hom (Subtype.ext (by simp only [Subgroup.coe_inclusion]; group))
  · exact congrArg q₂.hom (Subtype.ext (by group))

/-- Double-coset multiplication on basis generators $[H, \varphi]_G$ and $[K, \psi]_G$ of
$B_R^A(G)$. -/
@[expose] noncomputable def basisMul [Finite G] (o₁ o₂ : SubcharacterOrbit G A) :
    FiberedBurnsideAlgebra R G A :=
  Quotient.lift₂ pairBasisMul (fun _ _ _ _ h₁ h₂ ↦ pairBasisMul_congr h₁ h₂) o₁ o₂

/-- Unfolding lemma for `FiberedBurnsideAlgebra.basisMul`. -/
lemma basisMul_def [Finite G] (o₁ o₂ : SubcharacterOrbit G A) :
    (basisMul o₁ o₂ : FiberedBurnsideAlgebra R G A) =
      Quotient.lift₂ (pairBasisMul (R := R)) (fun _ _ _ _ h₁ h₂ ↦ pairBasisMul_congr h₁ h₂) o₁ o₂ :=
  rfl

/-- Explicit double-coset sum formula for `basisMul` on orbit representatives. -/
theorem basisMul_mk [Finite G] (p₁ p₂ : Subcharacter G A) :
    (basisMul (SubcharacterOrbit.mk p₁) (SubcharacterOrbit.mk p₂) :
        FiberedBurnsideAlgebra R G A) =
      let _ := Fintype.ofFinite (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup)
      ∑ d : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup,
        basis (SubcharacterOrbit.mk
          ⟨p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup),
            p₁.hom.comp (Subgroup.inclusion inf_le_left) *
              (Subcharacter.conjHom d.out p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩) := by
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup)
  change pairBasisMul (R := R) p₁ p₂ = _
  rw [pairBasisMul_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact congrArg basis (doubleCosetTerm_apply p₁ p₂ d)

/-- Multiplication on $B_R^A(G)$ extending `FiberedBurnsideAlgebra.basisMul` bilinearly. -/
noncomputable instance instMul [Finite G] : Mul (FiberedBurnsideAlgebra R G A) where
  mul a b := a.toFinsupp.sum fun o₁ r₁ ↦ b.toFinsupp.sum fun o₂ r₂ ↦ (r₁ * r₂) • basisMul o₁ o₂

/-- Unfolding lemma for multiplication in $B_R^A(G)$. -/
lemma mul_def [Finite G] (a b : FiberedBurnsideAlgebra R G A) :
    a * b = a.toFinsupp.sum fun o₁ r₁ ↦ b.toFinsupp.sum fun o₂ r₂ ↦ (r₁ * r₂) • basisMul o₁ o₂ :=
  rfl

/-- Multiplying two standard basis elements $[H, \varphi]_G$ and $[K, \psi]_G$ in $B_R^A(G)$
equals `FiberedBurnsideAlgebra.basisMul`. -/
@[simp, grind =]
theorem basis_mul_basis [Finite G] (o₁ o₂ : SubcharacterOrbit G A) :
    (basis o₁ : FiberedBurnsideAlgebra R G A) * basis o₂ = basisMul o₁ o₂ := by
  rw [mul_def, toFinsupp_basis, Finsupp.sum_single_index (by simp [Finsupp.sum]),
    toFinsupp_basis, Finsupp.sum_single_index (by simp), one_mul, one_smul]

/-- Left multiplication by $[G, 1]_G$ acts as the identity on `basisMul`. -/
@[simp, grind =]
theorem basisMul_top_left [Finite G] (o : SubcharacterOrbit G A) :
    (basisMul (SubcharacterOrbit.mk ⟨⊤, 1⟩) o : FiberedBurnsideAlgebra R G A) = basis o := by
  induction o using SubcharacterOrbit.ind with | h p =>
  let _ := Fintype.ofFinite (DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) p.subgroup)
  have hsub : Subsingleton (DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) p.subgroup) :=
    ⟨fun d₁ d₂ ↦ Quotient.inductionOn₂ d₁ d₂ fun g₁ g₂ ↦
      DoubleCoset.eq.mpr ⟨g₂ * g₁⁻¹, Subgroup.mem_top _, 1, p.subgroup.one_mem, by simp⟩⟩
  change pairBasisMul (R := R) ⟨⊤, 1⟩ p = basis (SubcharacterOrbit.mk p)
  rw [pairBasisMul_def, Fintype.sum_subsingleton _ (DoubleCoset.mk ⊤ p.subgroup 1)]
  rw [doubleCosetTerm_mk]; congr 2
  refine Subcharacter.ext (by simp) fun x hx hp ↦ by
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_inclusion,
      Subcharacter.conjHom_apply, MonoidHom.one_apply, inv_one, mul_one, one_mul]

/-- Right multiplication by $[G, 1]_G$ acts as the identity on `basisMul`. -/
@[simp, grind =]
theorem basisMul_top_right [Finite G] (o : SubcharacterOrbit G A) :
    (basisMul o (SubcharacterOrbit.mk ⟨⊤, 1⟩) : FiberedBurnsideAlgebra R G A) = basis o := by
  induction o using SubcharacterOrbit.ind with | h p =>
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (p.subgroup : Set G) (⊤ : Subgroup G))
  have hsub : Subsingleton (DoubleCoset.Quotient (p.subgroup : Set G) (⊤ : Subgroup G)) :=
    ⟨fun d₁ d₂ ↦ Quotient.inductionOn₂ d₁ d₂ fun g₁ g₂ ↦
      DoubleCoset.eq.mpr ⟨1, p.subgroup.one_mem, g₁⁻¹ * g₂, Subgroup.mem_top _, by simp⟩⟩
  change pairBasisMul (R := R) p ⟨⊤, 1⟩ = basis (SubcharacterOrbit.mk p)
  rw [pairBasisMul_def, Fintype.sum_subsingleton _ (DoubleCoset.mk p.subgroup ⊤ 1)]
  rw [doubleCosetTerm_mk]; congr 2
  refine Subcharacter.ext (by simp) fun x hx hp ↦ by
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_inclusion,
      Subcharacter.conjHom_apply, MonoidHom.one_apply, mul_one]
    exact congrArg p.hom (Subtype.ext rfl)

/-- Left multiplication by $1 = [G, 1]_G$ fixes every basis element `basis o`. -/
@[simp]
theorem one_mul_basis [Finite G] (o : SubcharacterOrbit G A) :
    (1 : FiberedBurnsideAlgebra R G A) * basis o = basis o := by
  rw [one_def, basis_mul_basis, basisMul_top_left]

/-- Right multiplication by $1 = [G, 1]_G$ fixes every basis element `basis o`. -/
@[simp]
theorem basis_mul_one [Finite G] (o : SubcharacterOrbit G A) :
    (basis o : FiberedBurnsideAlgebra R G A) * 1 = basis o := by
  rw [one_def, basis_mul_basis, basisMul_top_right]

end DoubleCosetMul

end FiberedBurnsideAlgebra

end RepresentationTheory
