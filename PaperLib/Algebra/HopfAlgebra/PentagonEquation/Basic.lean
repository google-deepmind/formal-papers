module

public import PaperLib.Algebra.YangBaxter.Pentagon
public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.LinearAlgebra.TensorProduct.Associator

import Mathlib.Data.ZMod.Basic

/-!
# Set-Theoretic and Linear Solutions of the Pentagon Equation

This module extends the canonical set-theoretic and linear pentagon framework of
`PaperLib.Algebra.YangBaxter.Pentagon` (`YangBaxter.IsPentagonSolution`,
`YangBaxter.pentagonMap`, `YangBaxter.IsPentagonTheta`, `YangBaxter.IsPentagonThetaIso`,
`YangBaxter.SolEquiv`, `YangBaxter.tensorLeg12`, `YangBaxter.tensorLeg23`,
`YangBaxter.tensorLeg13`, `YangBaxter.IsLinearPentagon`, `YangBaxter.funProdTensorEquiv`,
`YangBaxter.funTensorEquiv`, and `YangBaxter.kashaevSergeevOp`) with component-level API,
solution order, weak commutativity, non-degeneracy and associated permutation groups, subsolutions,
existential isomorphism relations, constructive solution families, the threefold finite-set
function-space tensor equivalence $\Phi_3$ with its three leg-intertwining laws, and concrete
separation witnesses:

1. **Component operations, semigroup decomposition, and solution order**: extraction of the
   first-coordinate binary operation $a \cdot_s b = s(a, b)_1$ (`pentagonMul`), second-coordinate
   map family $\theta_a(b) = s(a, b)_2$ (`pentagonTheta`), inverse assembly `ofMulTheta`, the
   characterizations `isPentagonSolution_ofMulTheta_iff` and `isPentagonSolution_iff_equations`,
   identification of `YangBaxter.IsPentagonSolution.toSemigroup` multiplication with `pentagonMul`,
   and the permutation order `solOrder` of a bijective map.
2. **Weak commutativity, non-degeneracy, and associated permutation groups**: weak commutative
   semigroups (`IsWeakCommutative`), equational commutativity characterizations
   (`isCommutative_iff_equations`, `isCommutative_iff_isWeakCommutative`), non-degeneracy
   (`IsNondegenerate`), translation permutations `thetaPerm`, and the associated permutation group
   $\mathcal{G}(X, s) \le \mathrm{Perm}(X)$ (`assocPermGroup`).
3. **Isomorphisms and invariance**: existential isomorphism relations `ArePentagonIsomorphic` and
   `AreSemigroupPentagonIsomorphic`, reflexivity and transitivity for
   `YangBaxter.IsPentagonThetaIso`, and transport of non-degeneracy, `solOrder`, underlying
   semigroups (`SolEquiv.toSemigroupMulEquiv`), and `assocPermGroup`
   (`SolEquiv.assocPermGroupMulEquiv`) along `YangBaxter.SolEquiv`.
4. **Subsolutions, involutive solutions, and left-zero semigroups**: $\theta$-closed subsemigroups
   (`IsSubsolution`) and restricted maps `IsSubsolution.restrictMap`, automatic non-degeneracy of
   involutive solutions (`isNondegenerate_of_involutive`), and left-zero semigroup
   characterizations.
5. **Constructive families**: Militaru's commuting-idempotents family `commutingIdempotents`, the
   idempotent-endomorphism families `ofIdempotentEnd` and `idemEndMap`, the constant identity
   family `idTheta`, and the elementary abelian $2$-group family `elemAbelianTwoMap` with
   `assocPermGroupElemAbelianTwoMapMulEquiv`.
6. **Threefold tensor isomorphism $\Phi_3$ and Kashaev--Sergeev leg-intertwining laws**: the
   canonical $R$-linear equivalence `funTensorThreeEquiv` from
   $((R^X \otimes_R R^X) \otimes_R R^X)$ to $R^{X \times X \times X}$ over any commutative semiring
   $R$ for finite $X$, together with the three leg-intertwining identities relating
   `YangBaxter.tensorLeg12`, `YangBaxter.tensorLeg23`, and `YangBaxter.tensorLeg13` on
   `YangBaxter.kashaevSergeevOp R s` to pullbacks along `YangBaxter.map12 s`, `YangBaxter.map23 s`,
   and `YangBaxter.map13 s`.
7. **Nontrivial separation witnesses**: finite nontrivial witnesses separating pentagon solutions,
   non-solutions, commutativity, cocommutativity, weak commutativity, non-degeneracy, and
   subsolutions.

## Main definitions

- `PaperLib.PentagonEquation.pentagonMul`, `PaperLib.PentagonEquation.pentagonTheta`,
  `PaperLib.PentagonEquation.ofMulTheta`, `PaperLib.PentagonEquation.solOrder`: coordinate
  operations, assembly, and order for maps on $X \times X$.
- `PaperLib.PentagonEquation.IsWeakCommutative`, `PaperLib.PentagonEquation.IsNondegenerate`,
  `PaperLib.PentagonEquation.thetaPerm`, `PaperLib.PentagonEquation.assocPermGroup`: weak
  commutativity, non-degeneracy, and associated permutation groups.
- `PaperLib.PentagonEquation.ArePentagonIsomorphic`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic`,
  `PaperLib.PentagonEquation.SolEquiv.toSemigroupMulEquiv`,
  `PaperLib.PentagonEquation.SolEquiv.assocPermGroupMulEquiv`: isomorphism relations and algebraic
  transport.
- `PaperLib.PentagonEquation.IsSubsolution`, `PaperLib.PentagonEquation.IsSubsolution.restrictMap`:
  subsolutions and restricted maps.
- `PaperLib.PentagonEquation.commutingIdempotents`,
  `PaperLib.PentagonEquation.ofIdempotentEnd`, `PaperLib.PentagonEquation.idemEndMap`,
  `PaperLib.PentagonEquation.idTheta`, `PaperLib.PentagonEquation.elemAbelianTwoMap`,
  `PaperLib.PentagonEquation.assocPermGroupElemAbelianTwoMapMulEquiv`: constructive families of
  pentagon solutions.
- `PaperLib.PentagonEquation.funTensorThreeEquiv`: canonical threefold $R$-linear equivalence
  $((X \to R) \otimes_R (X \to R)) \otimes_R (X \to R) \simeq_R (X \times X \times X \to R)$
  over a commutative semiring $R$.

## Main results

- `PaperLib.PentagonEquation.isPentagonSolution_ofMulTheta_iff`,
  `PaperLib.PentagonEquation.isPentagonSolution_iff_equations`,
  `PaperLib.PentagonEquation.toSemigroup_mul`, `PaperLib.PentagonEquation.iterate_solOrder`,
  `PaperLib.PentagonEquation.solOrder_pos_of_finite`,
  `PaperLib.PentagonEquation.solOrder_dvd_two_of_involutive`: component characterization, underlying
  semigroup compatibility, and order bounds.
- `PaperLib.PentagonEquation.isCommutative_iff_equations`,
  `PaperLib.PentagonEquation.isCommutative_iff_isWeakCommutative`,
  `PaperLib.PentagonEquation.isWeakCommutative_of_commSemigroup`,
  `PaperLib.PentagonEquation.isWeakCommutative_of_isLeftZeroSemigroup`: weak commutativity and
  commutativity characterizations.
- `PaperLib.PentagonEquation.ArePentagonIsomorphic.isPentagonSolution_iff`,
  `PaperLib.PentagonEquation.ArePentagonIsomorphic.isCommutative_iff`,
  `PaperLib.PentagonEquation.ArePentagonIsomorphic.isCocommutative_iff`,
  `PaperLib.PentagonEquation.ArePentagonIsomorphic.isNondegenerate_iff`,
  `PaperLib.PentagonEquation.SolEquiv.isNondegenerate_iff`,
  `PaperLib.PentagonEquation.SolEquiv.solOrder_eq`,
  `PaperLib.PentagonEquation.isPentagonThetaIso_refl`,
  `PaperLib.PentagonEquation.IsPentagonThetaIso.trans`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic.isPentagonTheta_iff`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic.isNondegenerateTheta_iff`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic.isCommutative_pentagonMap_iff`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic.isCocommutative_pentagonMap_iff`:
  isomorphism equivalence relations and structural transport.
- `PaperLib.PentagonEquation.isPentagonSolution_restrictMap_iff`,
  `PaperLib.PentagonEquation.IsSubsolution.isPentagonSolution_restrictMap`,
  `PaperLib.PentagonEquation.isSubsolution_iff_subsemigroup_and_theta`,
  `PaperLib.PentagonEquation.isNondegenerate_of_involutive`,
  `PaperLib.PentagonEquation.isCommutative_of_pentagonMul_eq_fst`,
  `PaperLib.PentagonEquation.isCommutative_of_isLeftZeroSemigroup`,
  `PaperLib.PentagonEquation.bijective_iff_isNondegenerate_of_pentagonMul_eq_fst`,
  `PaperLib.PentagonEquation.isSubsolution_of_invariant_of_pentagonMul_eq_fst`: subsolution,
  involutive, and left-zero semigroup theorems.
- `PaperLib.PentagonEquation.isPentagonSolution_commutingIdempotents`,
  `PaperLib.PentagonEquation.isPentagonSolution_commutingIdempotents_iff`,
  `PaperLib.PentagonEquation.isPentagonTheta_ofIdempotentEnd`,
  `PaperLib.PentagonEquation.isPentagonSolution_idemEndMap_iff`,
  `PaperLib.PentagonEquation.isPentagonSolution_idemEndMap`,
  `PaperLib.PentagonEquation.isPentagonTheta_idTheta`,
  `PaperLib.PentagonEquation.isCocommutative_pentagonMap_idTheta`,
  `PaperLib.PentagonEquation.isPentagonSolution_elemAbelianTwoMap_iff`,
  `PaperLib.PentagonEquation.isPentagonSolution_elemAbelianTwoMap`: constructive solution families.
- `PaperLib.PentagonEquation.funTensorThreeEquiv_tmul`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv_tmul_left`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv_tmul_right`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv_comp_tensorLeg12`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv_comp_tensorLeg23`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv_comp_tensorLeg13`: threefold tensor isomorphism
  and Kashaev--Sergeev leg-intertwining laws over commutative semirings.
- `PaperLib.PentagonEquation.exists_nontrivial_not_isPentagonSolution`,
  `PaperLib.PentagonEquation.exists_nontrivial_isPentagonSolution`,
  `PaperLib.PentagonEquation.exists_nontrivial_cocommutative_not_commutative_pentagon`,
  `PaperLib.PentagonEquation.exists_nontrivial_commutative_not_cocommutative_pentagon`,
  `PaperLib.PentagonEquation.exists_nontrivial_isNondegenerate`,
  `PaperLib.PentagonEquation.exists_nontrivial_not_isNondegenerate`,
  `PaperLib.PentagonEquation.exists_nontrivial_isWeakCommutative`,
  `PaperLib.PentagonEquation.exists_nontrivial_not_isWeakCommutative`,
  `PaperLib.PentagonEquation.exists_nontrivial_isSubsolution`,
  `PaperLib.PentagonEquation.exists_nontrivial_not_isSubsolution`: concrete nontrivial separation
  witnesses.

## References

- Saad Baaj and Georges Skandalis, *Unitaires multiplicatifs et dualité pour les produits croisés
  de C\*-algèbres*, Annales scientifiques de l'École normale supérieure, 1993,
  doi:10.24033/asens.1677.
- Alfons Van Daele and S. Van Keer, *The Yang-Baxter and pentagon equation*, Compositio
  Mathematica, 1994.
- John M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New
  Series 12, Oxford University Press, 1995, doi:10.1093/oso/9780198511946.001.0001.
- R. M. Kashaev and S. M. Sergeev, *On Pentagon, Ten-Term, and Tetrahedron Relations*,
  Communications in Mathematical Physics, 1998, doi:10.1007/s002200050391.
- G. Militaru, *Heisenberg double, pentagon equation, structure and classification of
  finite-dimensional Hopf algebras*, Journal of the London Mathematical Society, 2004,
  doi:10.1112/s0024610703004897.
- F. Catino, M. Mazzotta, and M. M. Miccoli, *Set-theoretical solutions of the pentagon equation
  on groups*, Communications in Algebra, 2019/2020, doi:10.1080/00927872.2019.1632331.
- F. Catino, M. Mazzotta, and P. Stefanelli, *Set-theoretical solutions of the Yang--Baxter and
  pentagon equations on semigroups*, Semigroup Forum 101 (2020), 259--284,
  doi:10.1007/s00233-020-10100-x.
- Ilaria Colazzo, Eric Jespers, and Łukasz Kubat, *Set-Theoretic Solutions of the Pentagon
  Equation*, Communications in Mathematical Physics, 2020, doi:10.1007/s00220-020-03862-6.
-/

namespace PaperLib.PentagonEquation

open scoped TensorProduct

public section

/-! ### Section 1: Component Operations and Semigroup Decomposition -/

section Components
variable {X : Type*}

/-- The first-coordinate binary operation $a \cdot_s b = (s(a, b))_1$ associated to a map
$s : X \times X \to X \times X$. -/
def pentagonMul (s : X × X → X × X) (a b : X) : X := (s (a, b)).1

lemma pentagonMul_def (s : X × X → X × X) (a : X) : pentagonMul s a = fun b ↦ (s (a, b)).1 :=
  by rfl

@[simp, grind =]
lemma pentagonMul_apply (s : X × X → X × X) (a b : X) :
    pentagonMul s a b = (s (a, b)).1 := by rfl

/-- The second-coordinate map family $\theta_a(b) = (s(a, b))_2$ associated to a map
$s : X \times X \to X \times X$. -/
def pentagonTheta (s : X × X → X × X) (a b : X) : X := (s (a, b)).2

lemma pentagonTheta_def (s : X × X → X × X) (a : X) :
    pentagonTheta s a = fun b ↦ (s (a, b)).2 := by rfl

@[simp, grind =]
lemma pentagonTheta_apply (s : X × X → X × X) (a b : X) :
    pentagonTheta s a b = (s (a, b)).2 := by rfl

/-- Decomposition of $s(a, b)$ into `(pentagonMul s a b, pentagonTheta s a b)`. -/
theorem pair_eq_pentagonMul_pentagonTheta (s : X × X → X × X) (a b : X) :
    s (a, b) = (pentagonMul s a b, pentagonTheta s a b) := by rfl

/-- Assemble a binary operation $m : X \to X \to X$ and a map family $\theta : X \to X \to X$
into $(a, b) \mapsto (m(a, b), \theta_a(b))$. -/
def ofMulTheta (m : X → X → X) (θ : X → X → X) : X × X → X × X := fun p ↦ (m p.1 p.2, θ p.1 p.2)

@[simp, grind =]
lemma ofMulTheta_apply (m : X → X → X) (θ : X → X → X) (a b : X) :
    ofMulTheta m θ (a, b) = (m a b, θ a b) := by rfl

@[simp, grind =]
lemma pentagonMul_ofMulTheta (m : X → X → X) (θ : X → X → X) :
    pentagonMul (ofMulTheta m θ) = m := by rfl

@[simp, grind =]
lemma pentagonTheta_ofMulTheta (m : X → X → X) (θ : X → X → X) :
    pentagonTheta (ofMulTheta m θ) = θ := by rfl

@[simp, grind =]
lemma ofMulTheta_pentagonMul_pentagonTheta (s : X × X → X × X) :
    ofMulTheta (pentagonMul s) (pentagonTheta s) = s :=
  funext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl

/-- Equational characterization of `YangBaxter.IsPentagonSolution` in terms of `pentagonMul` and
`pentagonTheta`. -/
theorem isPentagonSolution_iff_equations (s : X × X → X × X) :
    YangBaxter.IsPentagonSolution s ↔
      (∀ x y z : X, pentagonMul s (pentagonMul s x y) z = pentagonMul s x (pentagonMul s y z)) ∧
      (∀ x y z : X,
        pentagonMul s (pentagonTheta s x y) (pentagonTheta s (pentagonMul s x y) z) =
          pentagonTheta s x (pentagonMul s y z)) ∧
      (∀ x y z : X,
        pentagonTheta s (pentagonTheta s x y) (pentagonTheta s (pentagonMul s x y) z) =
          pentagonTheta s y z) :=
  YangBaxter.isPentagonSolution_iff_assoc_and_theta s

/-- Characterization of `YangBaxter.IsPentagonSolution` on `ofMulTheta m θ`. -/
theorem isPentagonSolution_ofMulTheta_iff (m : X → X → X) (θ : X → X → X) :
    YangBaxter.IsPentagonSolution (ofMulTheta m θ) ↔
      (∀ a b c : X, m (m a b) c = m a (m b c)) ∧
      (∀ a b c : X, m (θ a b) (θ (m a b) c) = θ a (m b c)) ∧
      (∀ a b c : X, θ (θ a b) (θ (m a b) c) = θ b c) :=
  YangBaxter.isPentagonSolution_iff_assoc_and_theta (ofMulTheta m θ)

/-- Multiplication in `hs.toSemigroup` agrees with `pentagonMul s`. -/
lemma toSemigroup_mul {s : X × X → X × X} (hs : YangBaxter.IsPentagonSolution s) (a b : X) :
    hs.toSemigroup.mul a b = pentagonMul s a b := by rfl

/-- The order of a bijective map $s : X \times X \to X \times X$ viewed as a permutation in
`Equiv.Perm (X × X)` (`0` when $s$ has infinite order). -/
noncomputable def solOrder {s : X × X → X × X} (hb : Function.Bijective s) : ℕ :=
  orderOf (Equiv.ofBijective s hb)

lemma solOrder_def {s : X × X → X × X} (hb : Function.Bijective s) :
    solOrder hb = orderOf (Equiv.ofBijective s hb) := by rfl

/-- Iterating a bijective map $s : X \times X \to X \times X$ by `solOrder hb` yields the identity
on $X \times X$. -/
theorem iterate_solOrder {s : X × X → X × X} (hb : Function.Bijective s) :
    s^[solOrder hb] = id := by
  funext p
  have hpow : (Equiv.ofBijective s hb ^ solOrder hb) p = p := by
    rw [solOrder_def, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  have hcoe : (⇑(Equiv.ofBijective s hb) : X × X → X × X) = s := rfl
  rw [Equiv.Perm.coe_pow, hcoe] at hpow
  exact hpow

/-- Every bijective map on the square of a finite set has strictly positive finite order. -/
theorem solOrder_pos_of_finite [Finite X] {s : X × X → X × X} (hb : Function.Bijective s) :
    0 < solOrder hb :=
  orderOf_pos_iff.mpr (isOfFinOrder_of_finite (Equiv.ofBijective s hb))

/-- The order of an involutive map $s : X \times X \to X \times X$ divides $2$. -/
theorem solOrder_dvd_two_of_involutive {s : X × X → X × X} (hinv : Function.Involutive s) :
    solOrder hinv.bijective ∣ 2 := by
  refine orderOf_dvd_iff_pow_eq_one.mpr ?_
  ext p
  · exact congr_arg Prod.fst (hinv p)
  · exact congr_arg Prod.snd (hinv p)

end Components

/-! ### Section 2: Weak Commutativity, Non-Degeneracy, and Associated Permutation Group -/

section StructureDefs
variable {X : Type*}

/-- A semigroup $S$ is *weak commutative* if $x * y * z = x * z * y$ for all $x, y, z \in S$. -/
def IsWeakCommutative (S : Type*) [Semigroup S] : Prop :=
  ∀ x y z : S, x * y * z = x * z * y

lemma isWeakCommutative_def (S : Type*) [Semigroup S] :
    IsWeakCommutative S = ∀ x y z : S, x * y * z = x * z * y := by rfl

lemma isWeakCommutative_iff (S : Type*) [Semigroup S] :
    IsWeakCommutative S ↔ ∀ x y z : S, x * y * z = x * z * y := by rfl

/-- Every commutative semigroup is weak commutative. -/
theorem isWeakCommutative_of_commSemigroup (S : Type*) [CommSemigroup S] :
    IsWeakCommutative S :=
  fun x y z ↦ by rw [mul_assoc, mul_comm y z, mul_assoc]

/-- Every left-zero semigroup is weak commutative. -/
theorem isWeakCommutative_of_isLeftZeroSemigroup (S : Type*) [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) : IsWeakCommutative S :=
  fun x y z ↦ by simp only [Semigroup.isLeftZeroSemigroup_iff.mp hL]

/-- Equational characterization of `YangBaxter.IsCommutative` for arbitrary maps
$s : X \times X \to X \times X$: $s_{12} \circ s_{13} = s_{13} \circ s_{12}$ holds iff
$(x \cdot_s y) \cdot_s z = (x \cdot_s z) \cdot_s y$ and $\theta_{x \cdot_s y} = \theta_x$ for all
$x, y, z \in X$. -/
theorem isCommutative_iff_equations (s : X × X → X × X) :
    YangBaxter.IsCommutative s ↔
      (∀ x y z : X, pentagonMul s (pentagonMul s x y) z = pentagonMul s (pentagonMul s x z) y) ∧
        (∀ x y : X, pentagonTheta s (pentagonMul s x y) = pentagonTheta s x) := by
  rw [YangBaxter.isCommutative_iff]
  constructor
  · intro h
    have hpt : ∀ x y z : X,
        YangBaxter.map12 s (YangBaxter.map13 s (x, y, z)) =
          YangBaxter.map13 s (YangBaxter.map12 s (x, y, z)) := fun x y z ↦ congr_fun h (x, y, z)
    simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, Prod.mk.injEq,
      ← pentagonMul_apply, ← pentagonTheta_apply] at hpt
    exact ⟨fun x y z ↦ (hpt x y z).1.symm, fun x y ↦ funext fun z ↦ (hpt x y z).2.2.symm⟩
  · rintro ⟨hm, ht⟩
    funext ⟨x, y, z⟩
    simp only [Function.comp_apply, YangBaxter.map12_apply, YangBaxter.map13_apply, Prod.mk.injEq,
      ← pentagonMul_apply, ← pentagonTheta_apply]
    exact ⟨(hm x y z).symm, congr_fun (ht x z) y, (congr_fun (ht x y) z).symm⟩

/-- Characterization of `YangBaxter.IsCommutative` for a pentagon solution
`hs : YangBaxter.IsPentagonSolution s`: $s$ is commutative iff its underlying semigroup
`hs.toSemigroup` is weak commutative and $\theta_{x \cdot_s y} = \theta_x$ for all $x, y \in X$. -/
theorem isCommutative_iff_isWeakCommutative {s : X × X → X × X}
    (hs : YangBaxter.IsPentagonSolution s) :
    YangBaxter.IsCommutative s ↔
      @IsWeakCommutative X hs.toSemigroup ∧
        ∀ x y : X, pentagonTheta s (pentagonMul s x y) = pentagonTheta s x :=
  isCommutative_iff_equations s

/-- A map $s : X \times X \to X \times X$ is *non-degenerate* if $\theta_x = (s(x, \cdot))_2$ is
bijective for every $x \in X$. -/
def IsNondegenerate (s : X × X → X × X) : Prop :=
  ∀ x : X, Function.Bijective (pentagonTheta s x)

lemma isNondegenerate_def (s : X × X → X × X) :
    IsNondegenerate s = ∀ x : X, Function.Bijective (pentagonTheta s x) := by rfl

lemma isNondegenerate_iff (s : X × X → X × X) :
    IsNondegenerate s ↔ ∀ x : X, Function.Bijective (pentagonTheta s x) := by rfl

/-- Bridge between `IsNondegenerate s` and `YangBaxter.IsNondegenerateTheta (pentagonTheta s)`. -/
theorem isNondegenerate_iff_isNondegenerateTheta (s : X × X → X × X) :
    IsNondegenerate s ↔ YangBaxter.IsNondegenerateTheta (pentagonTheta s) := by rfl

/-- For a non-degenerate map $s$, the permutation $\theta_x \in \mathrm{Perm}(X)$ associated to
$x \in X$. -/
noncomputable def thetaPerm {s : X × X → X × X} (hnd : IsNondegenerate s) (x : X) :
    Equiv.Perm X :=
  Equiv.ofBijective (pentagonTheta s x) ((isNondegenerate_iff s).mp hnd x)

lemma thetaPerm_def {s : X × X → X × X} (hnd : IsNondegenerate s) (x : X) :
    thetaPerm hnd x = Equiv.ofBijective (pentagonTheta s x) ((isNondegenerate_iff s).mp hnd x) := by
  rfl

@[simp, grind =]
lemma thetaPerm_coe {s : X × X → X × X} (hnd : IsNondegenerate s) (x : X) :
    ⇑(thetaPerm hnd x) = pentagonTheta s x := by rfl

lemma thetaPerm_apply {s : X × X → X × X} (hnd : IsNondegenerate s) (x y : X) :
    thetaPerm hnd x y = pentagonTheta s x y := by rfl

@[grind =]
lemma thetaPerm_symm_apply {s : X × X → X × X} (hnd : IsNondegenerate s) (x y : X) :
    pentagonTheta s x ((thetaPerm hnd x).symm y) = y :=
  (thetaPerm hnd x).apply_symm_apply y

@[grind =]
lemma thetaPerm_symm_apply_theta {s : X × X → X × X} (hnd : IsNondegenerate s) (x y : X) :
    (thetaPerm hnd x).symm (pentagonTheta s x y) = y :=
  (thetaPerm hnd x).symm_apply_apply y

/-- The associated permutation group $\mathcal{G}(X, s) \le \mathrm{Perm}(X)$ generated by the
translations $\{\theta_x \mid x \in X\}$ for a non-degenerate map $s$. -/
noncomputable def assocPermGroup {s : X × X → X × X} (hnd : IsNondegenerate s) :
    Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range (thetaPerm hnd))

lemma assocPermGroup_def {s : X × X → X × X} (hnd : IsNondegenerate s) :
    assocPermGroup hnd = Subgroup.closure (Set.range (thetaPerm hnd)) := by rfl

/-- Every generator `thetaPerm hnd x` belongs to `assocPermGroup hnd`. -/
theorem thetaPerm_mem_assocPermGroup {s : X × X → X × X} (hnd : IsNondegenerate s) (x : X) :
    thetaPerm hnd x ∈ assocPermGroup hnd :=
  Subgroup.subset_closure ⟨x, rfl⟩

end StructureDefs

/-! ### Section 3: Isomorphisms and Constructive Families -/

section Isomorphisms
variable {X Y Z : Type*}

/-- Two set-theoretic maps $(X, s)$ and $(Y, t)$ are pentagon-isomorphic if there exists a
`YangBaxter.SolEquiv` between them. -/
def ArePentagonIsomorphic (s : X × X → X × X) (t : Y × Y → Y × Y) : Prop :=
  Nonempty (YangBaxter.SolEquiv s t)

lemma arePentagonIsomorphic_def (s : X × X → X × X) (t : Y × Y → Y × Y) :
    ArePentagonIsomorphic s t = Nonempty (YangBaxter.SolEquiv s t) := by rfl

@[grind =]
lemma arePentagonIsomorphic_iff (s : X × X → X × X) (t : Y × Y → Y × Y) :
    ArePentagonIsomorphic s t ↔ Nonempty (YangBaxter.SolEquiv s t) := Iff.rfl

/-- Reflexivity of `PaperLib.PentagonEquation.ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.refl (s : X × X → X × X) : ArePentagonIsomorphic s s :=
  ⟨YangBaxter.SolEquiv.refl s⟩

/-- Symmetry of `PaperLib.PentagonEquation.ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.symm {s : X × X → X × X} {t : Y × Y → Y × Y}
    (h : ArePentagonIsomorphic s t) : ArePentagonIsomorphic t s :=
  let ⟨e⟩ := h; ⟨YangBaxter.SolEquiv.symm e⟩

/-- Transitivity of `PaperLib.PentagonEquation.ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.trans {s : X × X → X × X} {t : Y × Y → Y × Y} {u : Z × Z → Z × Z}
    (h₁ : ArePentagonIsomorphic s t) (h₂ : ArePentagonIsomorphic t u) :
    ArePentagonIsomorphic s u :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Transport of `YangBaxter.IsPentagonSolution` along `ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.isPentagonSolution_iff {s : X × X → X × X} {t : Y × Y → Y × Y}
    (h : ArePentagonIsomorphic s t) :
    YangBaxter.IsPentagonSolution s ↔ YangBaxter.IsPentagonSolution t :=
  let ⟨e⟩ := h; e.isPentagonSolution_iff

/-- Transport of `YangBaxter.IsCommutative` along `ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.isCommutative_iff {s : X × X → X × X} {t : Y × Y → Y × Y}
    (h : ArePentagonIsomorphic s t) :
    YangBaxter.IsCommutative s ↔ YangBaxter.IsCommutative t :=
  let ⟨e⟩ := h; e.isCommutative_iff

/-- Transport of `YangBaxter.IsCocommutative` along `ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.isCocommutative_iff {s : X × X → X × X} {t : Y × Y → Y × Y}
    (h : ArePentagonIsomorphic s t) :
    YangBaxter.IsCocommutative s ↔ YangBaxter.IsCocommutative t :=
  let ⟨e⟩ := h; e.isCocommutative_iff

/-- Compatibility of `pentagonMul` with a `YangBaxter.SolEquiv`. -/
theorem SolEquiv.map_pentagonMul {s : X × X → X × X} {t : Y × Y → Y × Y}
    (e : YangBaxter.SolEquiv s t) (x y : X) :
    pentagonMul t (e x) (e y) = e (pentagonMul s x y) :=
  congr_arg Prod.fst (e.map_pair x y)

/-- Compatibility of `pentagonTheta` with a `YangBaxter.SolEquiv`. -/
theorem SolEquiv.map_pentagonTheta {s : X × X → X × X} {t : Y × Y → Y × Y}
    (e : YangBaxter.SolEquiv s t) (x y : X) :
    pentagonTheta t (e x) (e y) = e (pentagonTheta s x y) :=
  congr_arg Prod.snd (e.map_pair x y)

private lemma SolEquiv.isNondegenerate_mp {s : X × X → X × X} {t : Y × Y → Y × Y}
    (e : YangBaxter.SolEquiv s t) (hnd : IsNondegenerate s) : IsNondegenerate t := fun y' ↦ by
  have hconj : pentagonTheta t y' = e ∘ pentagonTheta s (YangBaxter.SolEquiv.symm e y') ∘
      YangBaxter.SolEquiv.symm e := funext fun z' ↦ by
    simpa only [Function.comp_apply, YangBaxter.SolEquiv.apply_symm_apply] using
      SolEquiv.map_pentagonTheta e (YangBaxter.SolEquiv.symm e y') (YangBaxter.SolEquiv.symm e z')
  rw [hconj]
  exact e.bijective.comp ((hnd _).comp (YangBaxter.SolEquiv.symm e).bijective)

/-- Invariance of `IsNondegenerate` under `YangBaxter.SolEquiv`. -/
theorem SolEquiv.isNondegenerate_iff {s : X × X → X × X} {t : Y × Y → Y × Y}
    (e : YangBaxter.SolEquiv s t) : IsNondegenerate s ↔ IsNondegenerate t :=
  ⟨SolEquiv.isNondegenerate_mp e, SolEquiv.isNondegenerate_mp (YangBaxter.SolEquiv.symm e)⟩

/-- Transport of `IsNondegenerate` along `ArePentagonIsomorphic`. -/
theorem ArePentagonIsomorphic.isNondegenerate_iff {s : X × X → X × X} {t : Y × Y → Y × Y}
    (h : ArePentagonIsomorphic s t) : IsNondegenerate s ↔ IsNondegenerate t :=
  let ⟨e⟩ := h; SolEquiv.isNondegenerate_iff e

/-- Solution equivalences preserve the order of bijective maps. -/
theorem SolEquiv.solOrder_eq {s : X × X → X × X} {t : Y × Y → Y × Y}
    (e : YangBaxter.SolEquiv s t) (hb : Function.Bijective s) (hb' : Function.Bijective t) :
    solOrder hb = solOrder hb' := by
  let ep : X × X ≃ Y × Y := e.toEquiv.prodCongr e.toEquiv
  have hconj : ep.permCongrHom (Equiv.ofBijective s hb) = Equiv.ofBijective t hb' := by
    ext ⟨x', y'⟩
    · have hm : e (pentagonMul s (e.toEquiv.symm x') (e.toEquiv.symm y')) =
          pentagonMul t x' y' := by
        have h := (SolEquiv.map_pentagonMul e (e.toEquiv.symm x') (e.toEquiv.symm y')).symm
        change e (pentagonMul s (e.toEquiv.symm x') (e.toEquiv.symm y')) =
          pentagonMul t (e.toEquiv (e.toEquiv.symm x')) (e.toEquiv (e.toEquiv.symm y')) at h
        rwa [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
      simpa only [ep, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.prodCongr_apply,
        Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.coe_ofBijective,
        YangBaxter.SolEquiv.coe_toEquiv, Prod.map_fst, Prod.map_snd, ← pentagonMul_apply] using hm
    · have ht : e (pentagonTheta s (e.toEquiv.symm x') (e.toEquiv.symm y')) =
          pentagonTheta t x' y' := by
        have h := (SolEquiv.map_pentagonTheta e (e.toEquiv.symm x') (e.toEquiv.symm y')).symm
        change e (pentagonTheta s (e.toEquiv.symm x') (e.toEquiv.symm y')) =
          pentagonTheta t (e.toEquiv (e.toEquiv.symm x')) (e.toEquiv (e.toEquiv.symm y')) at h
        rwa [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
      simpa only [ep, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.prodCongr_apply,
        Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.coe_ofBijective,
        YangBaxter.SolEquiv.coe_toEquiv, Prod.map_fst, Prod.map_snd,
        ← pentagonTheta_apply] using ht
  rw [solOrder_def, solOrder_def, ← hconj, MulEquiv.orderOf_eq]

/-- Semigroup isomorphism `(X, pentagonMul s) ≃* (Y, pentagonMul t)` induced by a
`YangBaxter.SolEquiv`. -/
def SolEquiv.toSemigroupMulEquiv {s : X × X → X × X} {t : Y × Y → Y × Y}
    (hs : YangBaxter.IsPentagonSolution s) (ht : YangBaxter.IsPentagonSolution t)
    (e : YangBaxter.SolEquiv s t) :
    let _ := hs.toSemigroup
    let _ := ht.toSemigroup
    X ≃* Y :=
  let _ := hs.toSemigroup
  let _ := ht.toSemigroup
  { toEquiv := e.toEquiv
    map_mul' := fun x y ↦ (SolEquiv.map_pentagonMul e x y).symm }

lemma SolEquiv.toSemigroupMulEquiv_apply {s : X × X → X × X} {t : Y × Y → Y × Y}
    (hs : YangBaxter.IsPentagonSolution s) (ht : YangBaxter.IsPentagonSolution t)
    (e : YangBaxter.SolEquiv s t) (x : X) :
    let _ := hs.toSemigroup
    let _ := ht.toSemigroup
    SolEquiv.toSemigroupMulEquiv hs ht e x = e x := by rfl

lemma SolEquiv.toSemigroupMulEquiv_symm_apply {s : X × X → X × X} {t : Y × Y → Y × Y}
    (hs : YangBaxter.IsPentagonSolution s) (ht : YangBaxter.IsPentagonSolution t)
    (e : YangBaxter.SolEquiv s t) (y : Y) :
    let _ := hs.toSemigroup
    let _ := ht.toSemigroup
    (SolEquiv.toSemigroupMulEquiv hs ht e).symm y = YangBaxter.SolEquiv.symm e y := by rfl

/-- Conjugation isomorphism `assocPermGroup hnd ≃* assocPermGroup hnd'` induced by a
`YangBaxter.SolEquiv`. -/
noncomputable def SolEquiv.assocPermGroupMulEquiv {s : X × X → X × X} {t : Y × Y → Y × Y}
    (hnd : IsNondegenerate s) (hnd' : IsNondegenerate t) (e : YangBaxter.SolEquiv s t) :
    assocPermGroup hnd ≃* assocPermGroup hnd' := by
  have hgen : ∀ x : X, e.toEquiv.permCongrHom (thetaPerm hnd x) = thetaPerm hnd' (e x) := by
    intro x
    ext y'
    have ht : e (pentagonTheta s x (e.toEquiv.symm y')) = pentagonTheta t (e x) y' := by
      have h := (SolEquiv.map_pentagonTheta e x (e.toEquiv.symm y')).symm
      change e (pentagonTheta s x (e.toEquiv.symm y')) =
        pentagonTheta t (e x) (e.toEquiv (e.toEquiv.symm y')) at h
      rwa [e.toEquiv.apply_symm_apply] at h
    simpa only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, thetaPerm_coe,
      YangBaxter.SolEquiv.coe_toEquiv] using ht
  have hmap : (assocPermGroup hnd).map (e.toEquiv.permCongrHom : Equiv.Perm X →* Equiv.Perm Y) =
      assocPermGroup hnd' := by
    rw [assocPermGroup_def, assocPermGroup_def, MonoidHom.map_closure]
    congr 1
    ext p'
    simp only [Set.mem_image, Set.mem_range, MonoidHom.coe_ofClass]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (hgen x).symm⟩
    · rintro ⟨x', rfl⟩
      refine ⟨thetaPerm hnd (YangBaxter.SolEquiv.symm e x'),
        ⟨YangBaxter.SolEquiv.symm e x', rfl⟩, ?_⟩
      have hx := hgen (YangBaxter.SolEquiv.symm e x')
      rwa [YangBaxter.SolEquiv.apply_symm_apply] at hx
  exact (e.toEquiv.permCongrHom.subgroupMap (assocPermGroup hnd)).trans
    (MulEquiv.subgroupCongr hmap)

@[simp, grind =]
lemma SolEquiv.assocPermGroupMulEquiv_coe_apply {s : X × X → X × X} {t : Y × Y → Y × Y}
    (hnd : IsNondegenerate s) (hnd' : IsNondegenerate t) (e : YangBaxter.SolEquiv s t)
    (g : assocPermGroup hnd) :
    ((SolEquiv.assocPermGroupMulEquiv hnd hnd' e g : assocPermGroup hnd') : Equiv.Perm Y) =
      e.toEquiv.permCongr (g : Equiv.Perm X) := by rfl

end Isomorphisms

section SemigroupIsomorphisms
variable {S T U : Type*} [Mul S] [Mul T] [Mul U]

/-- Reflexivity of `YangBaxter.IsPentagonThetaIso`. -/
theorem isPentagonThetaIso_refl (θ : S → S → S) :
    YangBaxter.IsPentagonThetaIso θ θ (MulEquiv.refl S) :=
  fun _ _ ↦ rfl

/-- Transitivity of `YangBaxter.IsPentagonThetaIso`. -/
theorem IsPentagonThetaIso.trans {θ : S → S → S} {η : T → T → T} {ζ : U → U → U}
    {ψ : S ≃* T} {φ : T ≃* U} (hψ : YangBaxter.IsPentagonThetaIso θ η ψ)
    (hφ : YangBaxter.IsPentagonThetaIso η ζ φ) :
    YangBaxter.IsPentagonThetaIso θ ζ (ψ.trans φ) := fun a b ↦ by
  simp only [MulEquiv.trans_apply]
  rw [hψ a b, hφ (ψ a) (ψ b)]

/-- Two multiplicative map families $(S, \theta)$ and $(T, \eta)$ are isomorphic if there exists a
multiplicative equivalence $\psi : S \simeq_* T$ satisfying
`YangBaxter.IsPentagonThetaIso θ η ψ`. -/
def AreSemigroupPentagonIsomorphic (θ : S → S → S) (η : T → T → T) : Prop :=
  ∃ ψ : S ≃* T, YangBaxter.IsPentagonThetaIso θ η ψ

lemma areSemigroupPentagonIsomorphic_def (θ : S → S → S) (η : T → T → T) :
    AreSemigroupPentagonIsomorphic θ η = ∃ ψ : S ≃* T, YangBaxter.IsPentagonThetaIso θ η ψ := by
  rfl

@[grind =]
lemma areSemigroupPentagonIsomorphic_iff (θ : S → S → S) (η : T → T → T) :
    AreSemigroupPentagonIsomorphic θ η ↔ ∃ ψ : S ≃* T, YangBaxter.IsPentagonThetaIso θ η ψ :=
  Iff.rfl

/-- Reflexivity of `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.refl (θ : S → S → S) :
    AreSemigroupPentagonIsomorphic θ θ :=
  ⟨MulEquiv.refl S, isPentagonThetaIso_refl θ⟩

/-- Symmetry of `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.symm {θ : S → S → S} {η : T → T → T}
    (h : AreSemigroupPentagonIsomorphic θ η) :
    AreSemigroupPentagonIsomorphic η θ :=
  let ⟨ψ, hψ⟩ := h; ⟨ψ.symm, hψ.symm⟩

/-- Transitivity of `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.trans {θ : S → S → S} {η : T → T → T} {ζ : U → U → U}
    (h₁ : AreSemigroupPentagonIsomorphic θ η) (h₂ : AreSemigroupPentagonIsomorphic η ζ) :
    AreSemigroupPentagonIsomorphic θ ζ :=
  let ⟨ψ, hψ⟩ := h₁; let ⟨φ, hφ⟩ := h₂; ⟨ψ.trans φ, IsPentagonThetaIso.trans hψ hφ⟩

/-- Every semigroup pentagon isomorphism induces an isomorphism of the associated set-theoretic
maps. -/
theorem AreSemigroupPentagonIsomorphic.arePentagonIsomorphic {θ : S → S → S} {η : T → T → T}
    (h : AreSemigroupPentagonIsomorphic θ η) :
    ArePentagonIsomorphic (YangBaxter.pentagonMap θ) (YangBaxter.pentagonMap η) :=
  let ⟨_, hψ⟩ := h; ⟨hψ.toSolEquiv⟩

/-- Transport of `YangBaxter.IsPentagonTheta` along `AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.isPentagonTheta_iff {θ : S → S → S} {η : T → T → T}
    (h : AreSemigroupPentagonIsomorphic θ η) :
    YangBaxter.IsPentagonTheta θ ↔ YangBaxter.IsPentagonTheta η :=
  let ⟨_, hψ⟩ := h; hψ.isPentagonTheta_iff

/-- Transport of `YangBaxter.IsNondegenerateTheta` along `AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.isNondegenerateTheta_iff {θ : S → S → S} {η : T → T → T}
    (h : AreSemigroupPentagonIsomorphic θ η) :
    YangBaxter.IsNondegenerateTheta θ ↔ YangBaxter.IsNondegenerateTheta η :=
  let ⟨_, hψ⟩ := h; hψ.isNondegenerateTheta_iff

/-- Transport of commutativity of `YangBaxter.pentagonMap` along
`AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.isCommutative_pentagonMap_iff {θ : S → S → S}
    {η : T → T → T} (h : AreSemigroupPentagonIsomorphic θ η) :
    YangBaxter.IsCommutative (YangBaxter.pentagonMap θ) ↔
      YangBaxter.IsCommutative (YangBaxter.pentagonMap η) :=
  let ⟨_, hψ⟩ := h; hψ.isCommutative_pentagonMap_iff

/-- Transport of cocommutativity of `YangBaxter.pentagonMap` along
`AreSemigroupPentagonIsomorphic`. -/
theorem AreSemigroupPentagonIsomorphic.isCocommutative_pentagonMap_iff {θ : S → S → S}
    {η : T → T → T} (h : AreSemigroupPentagonIsomorphic θ η) :
    YangBaxter.IsCocommutative (YangBaxter.pentagonMap θ) ↔
      YangBaxter.IsCocommutative (YangBaxter.pentagonMap η) :=
  let ⟨_, hψ⟩ := h; hψ.isCocommutative_pentagonMap_iff

end SemigroupIsomorphisms

section Families
variable {X : Type*}

/-- Militaru's Cartesian-component family $(a, b) \mapsto (f(a), g(b))$ for $f, g : X \to X$. -/
def commutingIdempotents (f g : X → X) : X × X → X × X := fun p ↦ (f p.1, g p.2)

@[simp, grind =]
lemma commutingIdempotents_apply (f g : X → X) (a b : X) :
    commutingIdempotents f g (a, b) = (f a, g b) := by rfl

/-- For any self-maps $f, g : X \to X$, `commutingIdempotents f g` is commutative. -/
theorem isCommutative_commutingIdempotents (f g : X → X) :
    YangBaxter.IsCommutative (commutingIdempotents f g) := by
  rw [YangBaxter.isCommutative_iff]; exact funext fun ⟨_, _, _⟩ ↦ rfl

/-- For any self-maps $f, g : X \to X$, `commutingIdempotents f g` is cocommutative. -/
theorem isCocommutative_commutingIdempotents (f g : X → X) :
    YangBaxter.IsCocommutative (commutingIdempotents f g) := by
  rw [YangBaxter.isCocommutative_iff]; exact funext fun ⟨_, _, _⟩ ↦ rfl

/-- Militaru's commuting-idempotents theorem: if $f, g : X \to X$ are commuting idempotent maps,
then $(a, b) \mapsto (f(a), g(b))$ is a set-theoretic solution of the pentagon equation. -/
theorem isPentagonSolution_commutingIdempotents {f g : X → X}
    (hf : ∀ x : X, f (f x) = f x) (hg : ∀ x : X, g (g x) = g x)
    (hfg : ∀ x : X, f (g x) = g (f x)) :
    YangBaxter.IsPentagonSolution (commutingIdempotents f g) := by
  rw [YangBaxter.isPentagonSolution_iff_forall]
  intro a b c
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
    commutingIdempotents_apply, hf, hg, hfg]

/-- On a nonempty type $X$, `commutingIdempotents f g` is a pentagon solution if and only if
$f$ and $g$ are commuting idempotent self-maps. -/
theorem isPentagonSolution_commutingIdempotents_iff [Nonempty X] (f g : X → X) :
    YangBaxter.IsPentagonSolution (commutingIdempotents f g) ↔
      (∀ x : X, f (f x) = f x) ∧ (∀ x : X, g (g x) = g x) ∧ (∀ x : X, f (g x) = g (f x)) := by
  refine ⟨fun hs ↦ ?_, fun ⟨hf, hg, hfg⟩ ↦ isPentagonSolution_commutingIdempotents hf hg hfg⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h := (YangBaxter.isPentagonSolution_iff_forall _).mp hs
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
    commutingIdempotents_apply, Prod.mk.injEq] at h
  exact ⟨fun x ↦ (h x x₀ x₀).1, fun x ↦ (h x₀ x₀ x).2.2, fun x ↦ (h x₀ x x₀).2.1⟩

/-- Semigroup map family $\theta_a(b) = \gamma(b)$ induced by a multiplicative endomorphism
$\gamma : S \to_{\mathrm{n}*} S$. -/
def ofIdempotentEnd {S : Type*} [Mul S] (γ : S →ₙ* S) : S → S → S := fun _ b ↦ γ b

@[simp, grind =]
lemma ofIdempotentEnd_apply {S : Type*} [Mul S] (γ : S →ₙ* S) (a b : S) :
    ofIdempotentEnd γ a b = γ b := by rfl

/-- Every idempotent multiplicative endomorphism $\gamma : S \to_{\mathrm{n}*} S$ satisfies
`YangBaxter.IsPentagonTheta` via `ofIdempotentEnd γ`. -/
theorem isPentagonTheta_ofIdempotentEnd {S : Type*} [Mul S] {γ : S →ₙ* S}
    (hγ : ∀ b : S, γ (γ b) = γ b) :
    YangBaxter.IsPentagonTheta (ofIdempotentEnd γ) :=
  ⟨fun _ b c ↦ (map_mul γ b c).symm, fun _ _ c ↦ hγ c⟩

/-- The constant-identity family $\theta_a(b) = b$ on $S$. -/
def idTheta (S : Type*) : S → S → S := fun _ b ↦ b

@[simp, grind =]
lemma idTheta_apply (a b : X) : idTheta X a b = b := by rfl

/-- On any semigroup $S$, `idTheta S` ($\theta_a(b) = b$) satisfies `YangBaxter.IsPentagonTheta`. -/
theorem isPentagonTheta_idTheta {S : Type*} [Semigroup S] :
    YangBaxter.IsPentagonTheta (idTheta S) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- On any semigroup $S$, the canonical solution `YangBaxter.pentagonMap (idTheta S)`
($s(a, b) = (a b, b)$) is cocommutative. -/
theorem isCocommutative_pentagonMap_idTheta {S : Type*} [Semigroup S] :
    YangBaxter.IsCocommutative (YangBaxter.pentagonMap (idTheta S)) :=
  (YangBaxter.isCocommutative_pentagonMap_iff (idTheta S)).mpr ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end Families

/-! ### Section 4: Subsolutions, Involutive Solutions, and Left-Zero Semigroups -/

section Subsolution
variable {X : Type*}

/-- A subset $T \subseteq X$ is a *subsolution* of $(X, s)$ if $T$ is closed under both
`pentagonMul s` and `pentagonTheta s`. -/
def IsSubsolution (s : X × X → X × X) (T : Set X) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, pentagonMul s x y ∈ T ∧ pentagonTheta s x y ∈ T

lemma isSubsolution_def (s : X × X → X × X) (T : Set X) :
    IsSubsolution s T = ∀ x ∈ T, ∀ y ∈ T, pentagonMul s x y ∈ T ∧ pentagonTheta s x y ∈ T := by
  rfl

lemma isSubsolution_iff (s : X × X → X × X) (T : Set X) :
    IsSubsolution s T ↔ ∀ x ∈ T, ∀ y ∈ T, pentagonMul s x y ∈ T ∧ pentagonTheta s x y ∈ T := by
  rfl

/-- The empty subset is always a subsolution. -/
theorem isSubsolution_empty (s : X × X → X × X) : IsSubsolution s ∅ :=
  fun _ hx ↦ False.elim hx

/-- The whole set `Set.univ` is always a subsolution. -/
theorem isSubsolution_univ (s : X × X → X × X) : IsSubsolution s Set.univ :=
  fun _ _ _ _ ↦ ⟨trivial, trivial⟩

/-- The intersection of two subsolutions is a subsolution. -/
theorem IsSubsolution.inter {s : X × X → X × X} {T₁ T₂ : Set X}
    (h₁ : IsSubsolution s T₁) (h₂ : IsSubsolution s T₂) : IsSubsolution s (T₁ ∩ T₂) :=
  fun x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ ↦
    ⟨⟨(h₁ x hx₁ y hy₁).1, (h₂ x hx₂ y hy₂).1⟩, ⟨(h₁ x hx₁ y hy₁).2, (h₂ x hx₂ y hy₂).2⟩⟩

/-- The restriction $s|_{T \times T} : ↥T \times ↥T \to ↥T \times ↥T$ associated to a subsolution
`hT : IsSubsolution s T`. -/
def IsSubsolution.restrictMap {s : X × X → X × X} {T : Set X} (hT : IsSubsolution s T) :
    ↥T × ↥T → ↥T × ↥T :=
  fun p ↦ (⟨pentagonMul s p.1.val p.2.val,
      ((isSubsolution_iff s T).mp hT p.1.val p.1.property p.2.val p.2.property).1⟩,
           ⟨pentagonTheta s p.1.val p.2.val,
               ((isSubsolution_iff s T).mp hT p.1.val p.1.property p.2.val p.2.property).2⟩)

lemma IsSubsolution.restrictMap_def {s : X × X → X × X} {T : Set X} (hT : IsSubsolution s T) :
    hT.restrictMap = fun p : ↥T × ↥T ↦
      (⟨pentagonMul s p.1.val p.2.val,
          ((isSubsolution_iff s T).mp hT p.1.val p.1.property p.2.val p.2.property).1⟩,
       ⟨pentagonTheta s p.1.val p.2.val,
           ((isSubsolution_iff s T).mp hT p.1.val p.1.property p.2.val p.2.property).2⟩) :=
  by rfl

@[simp, grind =]
lemma IsSubsolution.restrictMap_apply {s : X × X → X × X} {T : Set X} (hT : IsSubsolution s T)
    (x y : ↥T) :
    hT.restrictMap (x, y) =
      (⟨pentagonMul s x.val y.val,
          ((isSubsolution_iff s T).mp hT x.val x.property y.val y.property).1⟩,
       ⟨pentagonTheta s x.val y.val,
           ((isSubsolution_iff s T).mp hT x.val x.property y.val y.property).2⟩) := by rfl

/-- The inclusion `Subtype.val : ↥T → X` of a subsolution is a `YangBaxter.IsSolHom`. -/
theorem IsSubsolution.isSolHom_val {s : X × X → X × X} {T : Set X} (hT : IsSubsolution s T) :
    YangBaxter.IsSolHom hT.restrictMap s Subtype.val := by
  intro _ _
  rfl

/-- Characterization of when the restricted map `hT.restrictMap` satisfies
`YangBaxter.IsPentagonSolution` on `↥T`: iff the pointwise pentagon identity for `s` holds on
all triples in `T`. -/
theorem isPentagonSolution_restrictMap_iff {s : X × X → X × X} {T : Set X}
    (hT : IsSubsolution s T) :
    YangBaxter.IsPentagonSolution hT.restrictMap ↔
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        YangBaxter.map23 s (YangBaxter.map13 s (YangBaxter.map12 s (x, y, z))) =
          YangBaxter.map12 s (YangBaxter.map23 s (x, y, z)) := by
  rw [YangBaxter.isPentagonSolution_iff_forall]
  constructor
  · intro h x hx y hy z hz
    have hpt := h ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    simpa only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
      IsSubsolution.restrictMap_apply, Prod.mk.injEq, Subtype.mk.injEq, ← pentagonMul_apply,
      ← pentagonTheta_apply] using hpt
  · intro h ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    have hpt := h x hx y hy z hz
    simpa only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
      IsSubsolution.restrictMap_apply, Prod.mk.injEq, Subtype.mk.injEq, ← pentagonMul_apply,
      ← pentagonTheta_apply] using hpt

/-- Restriction of a pentagon solution to any subsolution is a pentagon solution. -/
theorem IsSubsolution.isPentagonSolution_restrictMap {s : X × X → X × X} {T : Set X}
    (hT : IsSubsolution s T) (hs : YangBaxter.IsPentagonSolution s) :
    YangBaxter.IsPentagonSolution hT.restrictMap :=
  (isPentagonSolution_restrictMap_iff hT).mpr fun x _ y _ z _ ↦
    (YangBaxter.isPentagonSolution_iff_forall s).mp hs x y z

/-- Restriction of a commutative map to a subsolution is commutative. -/
theorem IsSubsolution.isCommutative {s : X × X → X × X} {T : Set X} (hT : IsSubsolution s T)
    (hc : YangBaxter.IsCommutative s) : YangBaxter.IsCommutative hT.restrictMap := by
  rw [YangBaxter.isCommutative_iff] at hc ⊢
  funext ⟨x, y, z⟩
  have hpt := congr_fun hc (x.val, y.val, z.val)
  simpa only [Function.comp_apply, YangBaxter.map12_apply, YangBaxter.map13_apply,
    IsSubsolution.restrictMap_apply, Prod.mk.injEq, Subtype.mk.injEq, ← pentagonMul_apply,
    ← pentagonTheta_apply] using hpt

/-- A subset $T \subseteq X$ is a subsolution of a pentagon solution
`hs : YangBaxter.IsPentagonSolution s` iff $T$ is a subsemigroup of `hs.toSemigroup` closed under
`pentagonTheta s x` for all $x \in T$. -/
theorem isSubsolution_iff_subsemigroup_and_theta {s : X × X → X × X}
    (hs : YangBaxter.IsPentagonSolution s) (T : Set X) :
    let _ := hs.toSemigroup
    IsSubsolution s T ↔
      (∃ U : Subsemigroup X, (U : Set X) = T) ∧ ∀ x ∈ T, ∀ y ∈ T, pentagonTheta s x y ∈ T := by
  let _ := hs.toSemigroup
  constructor
  · intro hT
    refine ⟨⟨⟨T, fun hx hy ↦ (hT _ hx _ hy).1⟩, rfl⟩, fun x hx y hy ↦ (hT x hx y hy).2⟩
  · rintro ⟨⟨U, rfl⟩, ht⟩ x hx y hy
    exact ⟨U.mul_mem hx hy, ht x hx y hy⟩

end Subsolution

section InvolutiveAndLeftZero
variable {X : Type*}

/-- Every involutive solution of the pentagon equation is non-degenerate. -/
theorem isNondegenerate_of_involutive {s : X × X → X × X} (hs : YangBaxter.IsPentagonSolution s)
    (hinv : Function.Involutive s) : IsNondegenerate s := by
  have htheta := ((isCommutative_iff_equations s).mp (hs.isCommutative_of_involutive hinv)).2
  refine fun x ↦ Function.Involutive.bijective fun y ↦ ?_
  have hsnd := congr_arg Prod.snd (hinv (x, y))
  simp only [← pentagonMul_apply, ← pentagonTheta_apply] at hsnd
  rwa [htheta x y] at hsnd

/-- Every map $s : X \times X \to X \times X$ satisfying `pentagonMul s x y = x` for all
$x, y \in X$ is commutative. -/
theorem isCommutative_of_pentagonMul_eq_fst {s : X × X → X × X}
    (hmul : ∀ x y : X, pentagonMul s x y = x) : YangBaxter.IsCommutative s :=
  (isCommutative_iff_equations s).mpr
    ⟨fun _ _ _ ↦ by simp only [hmul], fun x y ↦ by rw [hmul x y]⟩

/-- Every map (in particular, every pentagon solution) on a left-zero semigroup with
`pentagonMul s x y = x * y` is commutative. -/
theorem isCommutative_of_isLeftZeroSemigroup [Semigroup X]
    (hL : Semigroup.IsLeftZeroSemigroup X) {s : X × X → X × X}
    (hmul : ∀ x y : X, pentagonMul s x y = x * y) : YangBaxter.IsCommutative s :=
  isCommutative_of_pentagonMul_eq_fst fun x y ↦
    (hmul x y).trans (Semigroup.isLeftZeroSemigroup_iff.mp hL x y)

/-- For a map $s : X \times X \to X \times X$ with `pentagonMul s x y = x` for all $x, y \in X$,
bijectivity of `s` is equivalent to `IsNondegenerate s`. -/
theorem bijective_iff_isNondegenerate_of_pentagonMul_eq_fst {s : X × X → X × X}
    (hmul : ∀ x y : X, pentagonMul s x y = x) :
    Function.Bijective s ↔ IsNondegenerate s := by
  constructor
  · rintro ⟨hinj, hsurj⟩ x
    refine ⟨fun y₁ y₂ hy ↦ ?_, fun z ↦ ?_⟩
    · have hpair : s (x, y₁) = s (x, y₂) :=
        Prod.ext ((hmul x y₁).trans (hmul x y₂).symm) hy
      exact congr_arg Prod.snd (hinj hpair)
    · obtain ⟨⟨a, b⟩, hab⟩ := hsurj (x, z)
      have ha : a = x := (hmul a b).symm.trans (congr_arg Prod.fst hab)
      subst ha
      exact ⟨b, congr_arg Prod.snd hab⟩
  · intro hnd
    refine ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ ?_, fun ⟨x, z⟩ ↦ ?_⟩
    · have hx : x₁ = x₂ := (hmul x₁ y₁).symm.trans ((congr_arg Prod.fst h).trans (hmul x₂ y₂))
      subst hx
      exact Prod.ext rfl ((hnd x₁).1 (congr_arg Prod.snd h))
    · obtain ⟨y, hy⟩ := (hnd x).2 z
      exact ⟨(x, y), Prod.ext (hmul x y) hy⟩

/-- Every union of `assocPermGroup hnd`-orbits (i.e. `assocPermGroup hnd`-invariant subset) is a
subsolution when `pentagonMul s x y = x` for all $x, y \in X$. -/
theorem isSubsolution_of_invariant_of_pentagonMul_eq_fst {s : X × X → X × X}
    (hmul : ∀ x y : X, pentagonMul s x y = x) (hnd : IsNondegenerate s) (T : Set X)
    (hT : ∀ g ∈ assocPermGroup hnd, ∀ x ∈ T, g x ∈ T) : IsSubsolution s T :=
  fun x hx y hy ↦
    ⟨(hmul x y).symm ▸ hx,
     hT (thetaPerm hnd x) (thetaPerm_mem_assocPermGroup hnd x) y hy⟩

end InvolutiveAndLeftZero

section ExtraFamilies
variable {S : Type*}

/-- Map $(x, y) \mapsto (x * y, f(y))$ built from a semigroup $S$ and an endomorphism
$f : S \to_{\mathrm{n}*} S$. -/
def idemEndMap [Semigroup S] (f : S →ₙ* S) : S × S → S × S :=
  fun p ↦ (p.1 * p.2, f p.2)

lemma idemEndMap_def [Semigroup S] (f : S →ₙ* S) :
    idemEndMap f = fun p ↦ (p.1 * p.2, f p.2) := by rfl

@[simp, grind =]
lemma idemEndMap_apply [Semigroup S] (f : S →ₙ* S) (x y : S) :
    idemEndMap f (x, y) = (x * y, f y) := by rfl

/-- Identification of `idemEndMap f` with `YangBaxter.pentagonMap (ofIdempotentEnd f)`. -/
theorem idemEndMap_eq_pentagonMap [Semigroup S] (f : S →ₙ* S) :
    idemEndMap f = YangBaxter.pentagonMap (ofIdempotentEnd f) := by rfl

/-- Characterization of when `idemEndMap f` satisfies `YangBaxter.IsPentagonSolution`: iff $f$
is idempotent (`f ∘ f = f`). -/
theorem isPentagonSolution_idemEndMap_iff [Semigroup S] (f : S →ₙ* S) :
    YangBaxter.IsPentagonSolution (idemEndMap f) ↔ f ∘ f = f := by
  rw [isPentagonSolution_iff_equations]
  simp only [pentagonMul_apply, pentagonTheta_apply, idemEndMap_apply, map_mul, implies_true,
    true_and]
  constructor
  · intro ⟨_, h3⟩
    exact funext fun z ↦ h3 z z z
  · intro hf
    exact ⟨fun x y z ↦ mul_assoc x y z, fun _ _ z ↦ congr_fun hf z⟩

/-- For an idempotent semigroup endomorphism `f` (`f ∘ f = f`), `idemEndMap f` is a pentagon
solution. -/
theorem isPentagonSolution_idemEndMap [Semigroup S] (f : S →ₙ* S) (hf : f ∘ f = f) :
    YangBaxter.IsPentagonSolution (idemEndMap f) :=
  (isPentagonSolution_idemEndMap_iff f).mpr hf

/-- Map $(x, y) \mapsto (x, x + y)$ on an additive structure $S$. -/
def elemAbelianTwoMap [Add S] : S × S → S × S :=
  fun p ↦ (p.1, p.1 + p.2)

lemma elemAbelianTwoMap_def [Add S] :
    elemAbelianTwoMap (S := S) = fun p ↦ (p.1, p.1 + p.2) := by rfl

@[simp, grind =]
lemma elemAbelianTwoMap_apply [Add S] (x y : S) :
    elemAbelianTwoMap (x, y) = (x, x + y) := by rfl

/-- For any `[Add S]`, `elemAbelianTwoMap` is commutative. -/
theorem isCommutative_elemAbelianTwoMap [Add S] :
    YangBaxter.IsCommutative (elemAbelianTwoMap (S := S)) :=
  isCommutative_of_pentagonMul_eq_fst fun _ _ ↦ rfl

/-- For any `[AddGroup S]`, `elemAbelianTwoMap` is non-degenerate. -/
theorem isNondegenerate_elemAbelianTwoMap [AddGroup S] :
    IsNondegenerate (elemAbelianTwoMap (S := S)) :=
  fun x ↦ (Equiv.addLeft x).bijective

/-- `elemAbelianTwoMap` is involutive whenever every element satisfies $x + x = 0$. -/
theorem involutive_elemAbelianTwoMap [AddGroup S] (h2 : ∀ x : S, x + x = 0) :
    Function.Involutive (elemAbelianTwoMap (S := S)) := fun ⟨x, y⟩ ↦ by
  simp only [elemAbelianTwoMap_apply, ← add_assoc, h2 x, zero_add]

/-- `elemAbelianTwoMap` satisfies `YangBaxter.IsPentagonSolution` iff $x + x = 0$ for all
$x \in S$. -/
theorem isPentagonSolution_elemAbelianTwoMap_iff [AddGroup S] :
    YangBaxter.IsPentagonSolution (elemAbelianTwoMap (S := S)) ↔ ∀ x : S, x + x = 0 := by
  rw [isPentagonSolution_iff_equations]
  simp only [pentagonMul_apply, pentagonTheta_apply, elemAbelianTwoMap_apply, implies_true,
    true_and]
  constructor
  · intro h3 x
    simpa only [add_zero, zero_add] using h3 x 0 0
  · intro h2
    have hneg : ∀ a : S, -a = a := fun a ↦ neg_eq_of_add_eq_zero_left (h2 a)
    have hcomm : ∀ a b : S, a + b = b + a := fun a b ↦ by
      rw [← hneg (a + b), neg_add_rev, hneg a, hneg b]
    intro x y z
    rw [hcomm x y, add_assoc, ← add_assoc x x z, h2 x, zero_add]

/-- When $x + x = 0$ for all $x \in S$, `elemAbelianTwoMap` is a pentagon solution. -/
theorem isPentagonSolution_elemAbelianTwoMap [AddGroup S] (h2 : ∀ x : S, x + x = 0) :
    YangBaxter.IsPentagonSolution (elemAbelianTwoMap (S := S)) :=
  isPentagonSolution_elemAbelianTwoMap_iff.mpr h2

/-- Explicit group isomorphism `Multiplicative S ≃* assocPermGroup hnd` for
`elemAbelianTwoMap` on any `[AddGroup S]`. -/
noncomputable def assocPermGroupElemAbelianTwoMapMulEquiv [AddGroup S] :
    Multiplicative S ≃* assocPermGroup (isNondegenerate_elemAbelianTwoMap (S := S)) := by
  let hnd := isNondegenerate_elemAbelianTwoMap (S := S)
  have hadd : ∀ a b : S, thetaPerm hnd (a + b) = thetaPerm hnd a * thetaPerm hnd b := fun a b ↦
    Equiv.ext fun y ↦ add_assoc a b y
  have hform : ∀ g ∈ assocPermGroup hnd, ∀ y : S, g y = g 0 + y := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem p hp =>
      rcases hp with ⟨x, rfl⟩
      intro y
      simp only [thetaPerm_coe, pentagonTheta_apply, elemAbelianTwoMap_apply, add_zero]
    | one =>
      intro y
      simp only [Equiv.Perm.one_apply, zero_add]
    | mul f g _ _ ihf ihg =>
      intro y
      rw [Equiv.Perm.mul_apply, ihg y, ihf (g 0 + y), ← add_assoc, ← ihf (g 0),
        ← Equiv.Perm.mul_apply]
    | inv f _ ihf =>
      intro y
      have hfinv : ∀ z : S, f (f⁻¹ z) = z := fun z ↦ by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      have h0 : 0 = f 0 + f⁻¹ 0 := (hfinv 0).symm.trans (ihf (f⁻¹ 0))
      have hy : y = f 0 + f⁻¹ y := (hfinv y).symm.trans (ihf (f⁻¹ y))
      have hinv0 : f⁻¹ 0 = -(f 0) := eq_neg_of_add_eq_zero_right h0.symm
      rw [hinv0]
      exact eq_neg_add_of_add_eq hy.symm
  refine ⟨⟨fun x ↦ ⟨thetaPerm hnd (Multiplicative.toAdd x), thetaPerm_mem_assocPermGroup hnd _⟩,
    fun g ↦ Multiplicative.ofAdd (g.val 0), fun x ↦ ?_, fun g ↦ ?_⟩, fun x y ↦ ?_⟩
  · change Multiplicative.ofAdd (thetaPerm hnd (Multiplicative.toAdd x) 0) = x
    simp only [thetaPerm_coe, pentagonTheta_apply, elemAbelianTwoMap_apply, add_zero]
    rfl
  · refine Subtype.ext (Equiv.ext fun y ↦ ?_)
    change thetaPerm hnd (g.val 0) y = g.val y
    simpa only [thetaPerm_coe, pentagonTheta_apply, elemAbelianTwoMap_apply] using
      (hform g.val g.property y).symm
  · exact Subtype.ext (by simp only [toAdd_mul, hadd]; rfl)

@[simp, grind =]
lemma assocPermGroupElemAbelianTwoMapMulEquiv_coe_apply [AddGroup S] (x : Multiplicative S)
    (y : S) :
    ((assocPermGroupElemAbelianTwoMapMulEquiv x :
      assocPermGroup (isNondegenerate_elemAbelianTwoMap (S := S))) : Equiv.Perm S) y =
      Multiplicative.toAdd x + y := by rfl

@[simp, grind =]
lemma assocPermGroupElemAbelianTwoMapMulEquiv_symm_apply [AddGroup S]
    (g : assocPermGroup (isNondegenerate_elemAbelianTwoMap (S := S))) :
    assocPermGroupElemAbelianTwoMapMulEquiv.symm g = Multiplicative.ofAdd (g.val 0) := by rfl

end ExtraFamilies

/-! ### Section 5: Three-Fold Tensor Isomorphism $\Phi_3$ and Leg-Intertwining Laws -/

section ThreeFoldIntertwining

private lemma tensorThree_ext {R U V W Z : Type*} [CommSemiring R]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid Z]
    [Module R U] [Module R V] [Module R W] [Module R Z]
    {φ ψ : ((U ⊗[R] V) ⊗[R] W) →ₗ[R] Z}
    (h : ∀ u v w, φ ((u ⊗ₜ[R] v) ⊗ₜ[R] w) = ψ ((u ⊗ₜ[R] v) ⊗ₜ[R] w)) :
    φ = ψ :=
  TensorProduct.ext (TensorProduct.ext (LinearMap.ext fun u ↦
    LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ h u v w))

/-- Canonical threefold $R$-linear equivalence
$((X \to R) \otimes_R (X \to R)) \otimes_R (X \to R) \simeq_R (X \times X \times X \to R)$
for a finite type $X$ over a commutative semiring $R$, sending $(f \otimes g) \otimes h$ to
$(a, b, c) \mapsto f(a)\, g(b)\, h(c)$. -/
def funTensorThreeEquiv (R X : Type*) [CommSemiring R] [Fintype X] [DecidableEq X] :
    (((X → R) ⊗[R] (X → R)) ⊗[R] (X → R)) ≃ₗ[R] (X × X × X → R) :=
  TensorProduct.congr (YangBaxter.funTensorEquiv R X) (LinearEquiv.refl R (X → R)) ≪≫ₗ
    YangBaxter.funProdTensorEquiv R (X × X) X ≪≫ₗ
    LinearEquiv.funCongrLeft R R (Equiv.prodAssoc X X X).symm

/-- Evaluation of `funTensorThreeEquiv` on a left-factored pure tensor `t ⊗ₜ[R] h`. -/
theorem funTensorThreeEquiv_tmul_left (R : Type*) [CommSemiring R] {X : Type*} [Fintype X]
    [DecidableEq X] (t : (X → R) ⊗[R] (X → R)) (h : X → R) (a b c : X) :
    funTensorThreeEquiv R X (t ⊗ₜ[R] h) (a, b, c) =
      YangBaxter.funTensorEquiv R X t (a, b) * h c := by
  simp only [funTensorThreeEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, YangBaxter.funProdTensorEquiv_tmul, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Equiv.prodAssoc_symm_apply]

/-- Value of `funTensorThreeEquiv` on a pure tensor `(f ⊗ₜ[R] g) ⊗ₜ[R] h`. -/
@[simp, grind =]
theorem funTensorThreeEquiv_tmul (R : Type*) [CommSemiring R] {X : Type*} [Fintype X]
    [DecidableEq X] (f g h : X → R) (a b c : X) :
    funTensorThreeEquiv R X ((f ⊗ₜ[R] g) ⊗ₜ[R] h) (a, b, c) = f a * g b * h c := by
  rw [funTensorThreeEquiv_tmul_left, YangBaxter.funTensorEquiv_tmul]

/-- Evaluation of `funTensorThreeEquiv` on an associated right-factored tensor
`α⁻¹ (f ⊗ₜ[R] t)`. -/
theorem funTensorThreeEquiv_tmul_right (R : Type*) [CommSemiring R] {X : Type*} [Fintype X]
    [DecidableEq X] (f : X → R) (t : (X → R) ⊗[R] (X → R)) (a b c : X) :
    funTensorThreeEquiv R X
        ((TensorProduct.assoc R (X → R) (X → R) (X → R)).symm (f ⊗ₜ[R] t)) (a, b, c) =
      f a * YangBaxter.funTensorEquiv R X t (b, c) := by
  induction t using TensorProduct.inductionOn with
  | tmul g h =>
    simp only [TensorProduct.assoc_symm_tmul, funTensorThreeEquiv_tmul,
      YangBaxter.funTensorEquiv_tmul, mul_assoc]
  | add t₁ t₂ ht₁ ht₂ =>
    simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, mul_add, ht₁, ht₂]

/-- Intertwining of `YangBaxter.tensorLeg12` on `YangBaxter.kashaevSergeevOp R s` with the
contravariant pullback along `YangBaxter.map12 s` across `funTensorThreeEquiv R X`. -/
theorem funTensorThreeEquiv_comp_tensorLeg12 (R : Type*) [CommSemiring R] {X : Type*}
    [Fintype X] [DecidableEq X] (s : X × X → X × X) :
    (funTensorThreeEquiv R X).toLinearMap ∘ₗ
        YangBaxter.tensorLeg12 (YangBaxter.kashaevSergeevOp R s) =
      LinearMap.funLeft R R (YangBaxter.map12 s) ∘ₗ (funTensorThreeEquiv R X).toLinearMap := by
  refine tensorThree_ext fun f g h ↦ funext fun ⟨a, b, c⟩ ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    YangBaxter.tensorLeg12_tmul, funTensorThreeEquiv_tmul_left,
    YangBaxter.funTensorEquiv_kashaevSergeevOp, YangBaxter.pullbackMap_apply,
    YangBaxter.funTensorEquiv_tmul, LinearMap.funLeft_apply, YangBaxter.map12_apply]

/-- Intertwining of `YangBaxter.tensorLeg23` on `YangBaxter.kashaevSergeevOp R s` with the
contravariant pullback along `YangBaxter.map23 s` across `funTensorThreeEquiv R X`. -/
theorem funTensorThreeEquiv_comp_tensorLeg23 (R : Type*) [CommSemiring R] {X : Type*}
    [Fintype X] [DecidableEq X] (s : X × X → X × X) :
    (funTensorThreeEquiv R X).toLinearMap ∘ₗ
        YangBaxter.tensorLeg23 (YangBaxter.kashaevSergeevOp R s) =
      LinearMap.funLeft R R (YangBaxter.map23 s) ∘ₗ (funTensorThreeEquiv R X).toLinearMap := by
  refine tensorThree_ext fun f g h ↦ funext fun ⟨a, b, c⟩ ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    YangBaxter.tensorLeg23_tmul, funTensorThreeEquiv_tmul_right,
    YangBaxter.funTensorEquiv_kashaevSergeevOp, YangBaxter.pullbackMap_apply,
    YangBaxter.funTensorEquiv_tmul, LinearMap.funLeft_apply, funTensorThreeEquiv_tmul,
    YangBaxter.map23_apply, mul_assoc]

private lemma funTensorThreeEquiv_comp_tensorSwap23 (R X : Type*) [CommSemiring R] [Fintype X]
    [DecidableEq X] :
    (funTensorThreeEquiv R X).toLinearMap ∘ₗ (YangBaxter.tensorSwap23 R (X → R)).toLinearMap =
      LinearMap.funLeft R R (Prod.map id Prod.swap) ∘ₗ (funTensorThreeEquiv R X).toLinearMap := by
  refine tensorThree_ext fun f g h ↦ funext fun ⟨a, b, c⟩ ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    YangBaxter.tensorSwap23_tmul, funTensorThreeEquiv_tmul, LinearMap.funLeft_apply,
    Prod.map_apply, id_eq, Prod.swap_prod_mk, mul_right_comm]

/-- Intertwining of `YangBaxter.tensorLeg13` on `YangBaxter.kashaevSergeevOp R s` with the
contravariant pullback along `YangBaxter.map13 s` across `funTensorThreeEquiv R X`. -/
theorem funTensorThreeEquiv_comp_tensorLeg13 (R : Type*) [CommSemiring R] {X : Type*}
    [Fintype X] [DecidableEq X] (s : X × X → X × X) :
    (funTensorThreeEquiv R X).toLinearMap ∘ₗ
        YangBaxter.tensorLeg13 (YangBaxter.kashaevSergeevOp R s) =
      LinearMap.funLeft R R (YangBaxter.map13 s) ∘ₗ (funTensorThreeEquiv R X).toLinearMap := by
  let Φ := (funTensorThreeEquiv R X).toLinearMap
  let σ := (YangBaxter.tensorSwap23 R (X → R)).toLinearMap
  calc Φ ∘ₗ YangBaxter.tensorLeg13 (YangBaxter.kashaevSergeevOp R s)
      = ((Φ ∘ₗ σ) ∘ₗ YangBaxter.tensorLeg12 (YangBaxter.kashaevSergeevOp R s)) ∘ₗ σ := by
          rw [YangBaxter.tensorLeg13_def]; rfl
    _ = (LinearMap.funLeft R R (Prod.map id Prod.swap) ∘ₗ
          (Φ ∘ₗ YangBaxter.tensorLeg12 (YangBaxter.kashaevSergeevOp R s))) ∘ₗ σ := by
          rw [funTensorThreeEquiv_comp_tensorSwap23 R X]; rfl
    _ = LinearMap.funLeft R R (Prod.map id Prod.swap) ∘ₗ
          LinearMap.funLeft R R (YangBaxter.map12 s) ∘ₗ (Φ ∘ₗ σ) := by
          rw [funTensorThreeEquiv_comp_tensorLeg12 R s]; rfl
    _ = (LinearMap.funLeft R R (Prod.map id Prod.swap) ∘ₗ
          LinearMap.funLeft R R (YangBaxter.map12 s) ∘ₗ
          LinearMap.funLeft R R (Prod.map id Prod.swap)) ∘ₗ Φ := by
          rw [funTensorThreeEquiv_comp_tensorSwap23 R X]; rfl
    _ = LinearMap.funLeft R R (YangBaxter.map13 s) ∘ₗ Φ := by
          rw [← LinearMap.funLeft_comp, ← LinearMap.funLeft_comp, Function.comp_assoc,
            ← YangBaxter.map13_eq_swap_comp]

end ThreeFoldIntertwining

/-! ### Section 6: Concrete Nontrivial Separation Witnesses -/

section Witnesses

/-- Explicit nontrivial witness (`Bool`) of a map that is not a pentagon solution. -/
theorem exists_nontrivial_not_isPentagonSolution :
    ∃ (X : Type) (_ : Nontrivial X) (s : X × X → X × X), ¬ YangBaxter.IsPentagonSolution s :=
  ⟨Bool, inferInstance, Prod.swap, YangBaxter.not_isPentagonSolution_swap⟩

/-- Explicit nontrivial witness (`Fin 3`) of a non-identity pentagon solution that is both
commutative and cocommutative. -/
theorem exists_nontrivial_isPentagonSolution :
    ∃ (X : Type) (_ : Nontrivial X) (s : X × X → X × X),
      YangBaxter.IsPentagonSolution s ∧ s ≠ id ∧
        YangBaxter.IsCommutative s ∧ YangBaxter.IsCocommutative s := by
  refine ⟨Fin 3, inferInstance, commutingIdempotents id (fun _ ↦ 0),
    isPentagonSolution_commutingIdempotents (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), ?_,
    isCommutative_commutingIdempotents _ _, isCocommutative_commutingIdempotents _ _⟩
  intro hid
  have h01 := congr_arg Prod.snd (congr_fun hid (0, 1))
  simp only [commutingIdempotents_apply, id_eq] at h01
  exact Fin.zero_ne_one h01

/-- Explicit nontrivial semigroup witness (`Equiv.Perm (Fin 3)`) of a cocommutative pentagon
solution that is not commutative. -/
theorem exists_nontrivial_cocommutative_not_commutative_pentagon :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S) (θ : S → S → S),
      YangBaxter.IsPentagonTheta θ ∧ YangBaxter.IsCocommutative (YangBaxter.pentagonMap θ) ∧
        ¬ YangBaxter.IsCommutative (YangBaxter.pentagonMap θ) := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, idTheta (Equiv.Perm (Fin 3)),
    isPentagonTheta_idTheta, isCocommutative_pentagonMap_idTheta, ?_⟩
  rw [YangBaxter.isCommutative_pentagonMap_iff]
  rintro ⟨h1, _⟩
  have hc := h1 1 (Equiv.swap 0 1) (Equiv.swap 1 2)
  have h0 : ((1 * Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) 0 = 2 := by
    simp only [one_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    decide
  have h2 : ((1 * Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) 0 = 1 := by
    simp only [one_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    decide
  have heq : (2 : Fin 3) = 1 := h0.symm.trans ((Equiv.congr_fun hc 0).trans h2)
  exact absurd heq (by decide)

/-- Explicit nontrivial semigroup witness (`Multiplicative (ZMod 3)`) of a commutative pentagon
solution that is not cocommutative. -/
theorem exists_nontrivial_commutative_not_cocommutative_pentagon :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S) (θ : S → S → S),
      YangBaxter.IsPentagonTheta θ ∧ YangBaxter.IsCommutative (YangBaxter.pentagonMap θ) ∧
        ¬ YangBaxter.IsCocommutative (YangBaxter.pentagonMap θ) := by
  let S := Multiplicative (ZMod 3)
  let γ : S →ₙ* S := ⟨fun _ ↦ 1, fun _ _ ↦ (mul_one 1).symm⟩
  have hnt : Nontrivial S :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by
      have h' : (0 : ZMod 3) = 1 := Multiplicative.ofAdd.injective h
      exact absurd h' (by decide)⟩⟩
  refine ⟨S, inferInstance, hnt, ofIdempotentEnd γ,
    isPentagonTheta_ofIdempotentEnd (fun _ ↦ rfl), ?_, ?_⟩
  · rw [YangBaxter.isCommutative_pentagonMap_iff]
    exact ⟨fun a b c ↦ mul_right_comm a c b, fun _ _ ↦ rfl⟩
  · rw [YangBaxter.isCocommutative_pentagonMap_iff]
    rintro ⟨h1, _⟩
    have hc := h1 1 1 (Multiplicative.ofAdd 1)
    simp only [ofIdempotentEnd_apply, γ, MulHom.coe_mk, one_mul] at hc
    have h01 : (0 : ZMod 3) = 1 := Multiplicative.ofAdd.injective hc
    exact absurd h01 (by decide)

/-- Positive witness for `IsNondegenerate` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_isNondegenerate :
    ∃ (X : Type) (s : X × X → X × X),
      Nontrivial X ∧ YangBaxter.IsPentagonSolution s ∧ IsNondegenerate s :=
  ⟨ZMod 2, elemAbelianTwoMap, inferInstance,
    isPentagonSolution_elemAbelianTwoMap (by decide),
    isNondegenerate_elemAbelianTwoMap⟩

/-- Negative witness for `IsNondegenerate` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_not_isNondegenerate :
    ∃ (X : Type) (s : X × X → X × X),
      Nontrivial X ∧ YangBaxter.IsPentagonSolution s ∧ ¬ IsNondegenerate s := by
  refine ⟨Bool, commutingIdempotents id (fun _ ↦ false), inferInstance,
    isPentagonSolution_commutingIdempotents (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), fun hnd ↦ ?_⟩
  exact Bool.noConfusion ((hnd false).1 rfl : true = false)

/-- Positive witness for `IsWeakCommutative` on a nontrivial non-commutative semigroup
(`Semigroup.LeftZeroSemigroup Bool`). -/
theorem exists_nontrivial_isWeakCommutative :
    ∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧ IsWeakCommutative S :=
  ⟨Semigroup.LeftZeroSemigroup Bool, inferInstance, inferInstance,
    isWeakCommutative_of_isLeftZeroSemigroup _ (Semigroup.LeftZeroSemigroup.isLeftZeroSemigroup _)⟩

/-- Negative witness for `IsWeakCommutative` on a nontrivial semigroup
(`Semigroup.RightZeroSemigroup Bool`). -/
theorem exists_nontrivial_not_isWeakCommutative :
    ∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧ ¬ IsWeakCommutative S := by
  refine ⟨Semigroup.RightZeroSemigroup Bool, inferInstance, inferInstance, fun hw ↦ ?_⟩
  have h1 := hw ⟨true⟩ ⟨true⟩ ⟨false⟩
  simp only [Semigroup.RightZeroSemigroup.mul_eq] at h1
  exact Bool.noConfusion (congr_arg Semigroup.RightZeroSemigroup.val h1)

/-- Positive witness for `IsSubsolution` on a nontrivial proper nonempty subset. -/
theorem exists_nontrivial_isSubsolution :
    ∃ (X : Type) (s : X × X → X × X) (T : Set X),
      Nontrivial X ∧ T.Nonempty ∧ T ≠ Set.univ ∧ YangBaxter.IsPentagonSolution s ∧
        IsSubsolution s T := by
  let s : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
    elemAbelianTwoMap
  let T : Set (ZMod 2 × ZMod 2) := {p | p.2 = 0}
  have hs : YangBaxter.IsPentagonSolution s :=
    isPentagonSolution_elemAbelianTwoMap (by decide)
  refine ⟨ZMod 2 × ZMod 2, s, T, inferInstance, ⟨(0, 0), rfl⟩, fun h ↦ ?_, hs, ?_⟩
  · have hmem : ((0 : ZMod 2), (1 : ZMod 2)) ∈ T := h.symm ▸ Set.mem_univ _
    exact one_ne_zero hmem
  · intro x hx y hy
    refine ⟨hx, ?_⟩
    change (x + y).2 = 0
    simp only [Prod.snd_add] at hx hy ⊢
    rw [hx, hy, add_zero]

/-- Negative witness for `IsSubsolution` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_not_isSubsolution :
    ∃ (X : Type) (s : X × X → X × X) (T : Set X),
      Nontrivial X ∧ YangBaxter.IsPentagonSolution s ∧ ¬ IsSubsolution s T := by
  let s : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := elemAbelianTwoMap
  refine ⟨ZMod 2, s, ({(1 : ZMod 2)} : Set (ZMod 2)), inferInstance,
    isPentagonSolution_elemAbelianTwoMap (by decide), fun hT ↦ ?_⟩
  have h2 := (hT 1 rfl 1 rfl).2
  simp only [s, pentagonTheta_apply, elemAbelianTwoMap_apply, Set.mem_singleton_iff] at h2
  revert h2
  decide

end Witnesses

end

end PaperLib.PentagonEquation
