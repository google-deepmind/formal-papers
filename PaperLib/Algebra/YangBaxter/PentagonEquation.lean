module

public import PaperLib.Algebra.YangBaxter.Pentagon
public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.Algebra.HopfAlgebra.PentagonEquation.Basic

/-!
# Set-Theoretic Solutions of the Pentagon Equation

This module preserves the `Pentagon.*` API factored directly onto the canonical carriers
`YangBaxter.IsPentagonSolution` (`PaperLib.Algebra.YangBaxter.Pentagon`) and
`PaperLib.PentagonEquation.*` (`PaperLib.Algebra.HopfAlgebra.PentagonEquation.Basic`).

## Main declarations

- `Pentagon.IsSolution`, `Pentagon.mul`, `Pentagon.theta`, `Pentagon.isSolution_iff_equations`,
  `Pentagon.toSemigroup`, `Pentagon.solOrder`: the set-theoretic pentagon equation, component
  operations $x \cdot y = (s(x, y))_1$ and $\theta_x(y) = (s(x, y))_2$, equational
  characterization, underlying semigroup structure, and order of a bijective solution.
- `Pentagon.IsWeakCommutative`, `Pentagon.isCommutative_iff_equations`,
  `Pentagon.isCommutative_iff_isWeakCommutative`, `Pentagon.IsNondegenerate`,
  `Pentagon.thetaPerm`, `Pentagon.assocPermGroup`: weak commutative semigroups, commutativity
  characterizations, non-degeneracy, and the associated permutation group
  $\mathcal{G}(S, s) \le \mathrm{Perm}(S)$.
- `Pentagon.SolEquiv.isSolution_iff`, `Pentagon.SolEquiv.isCommutative_iff`,
  `Pentagon.SolEquiv.isNondegenerate_iff`, `Pentagon.SolEquiv.solOrder_eq`,
  `Pentagon.SolEquiv.toSemigroupMulEquiv`, `Pentagon.SolEquiv.assocPermGroupMulEquiv`: invariance
  and isomorphism transport along `YangBaxter.SolEquiv`.
- `Pentagon.IsSubsolution`, `Pentagon.IsSubsolution.restrictMap`,
  `Pentagon.isSolution_restrictMap_iff`, `Pentagon.IsSubsolution.isSolution_restrictMap`,
  `Pentagon.isSubsolution_iff_subsemigroup_and_theta`: subsolutions and their characterization as
  $\theta$-closed subsemigroups.
- `Pentagon.isCommutative_of_involutive`, `Pentagon.isNondegenerate_of_involutive`,
  `Pentagon.isCommutative_of_mul_eq_fst`, `Pentagon.isCommutative_of_isLeftZeroSemigroup`,
  `Pentagon.bijective_iff_isNondegenerate_of_mul_eq_fst`,
  `Pentagon.isSubsolution_of_invariant_of_mul_eq_fst`: involutive solutions and solutions on
  left-zero semigroups.
- `Pentagon.idemEndMap`, `Pentagon.elemAbelianTwoMap`,
  `Pentagon.assocPermGroupElemAbelianTwoMapMulEquiv`, `Pentagon.commIdemMap`: standard
  constructions from idempotent semigroup endomorphisms, elementary abelian $2$-groups, and
  commuting idempotent maps, together with concrete `[Nontrivial]` separation witnesses.

## References

* Marco Castelli, *On commutative set-theoretic solutions of the Pentagon Equation*,
  arXiv:2404.13758 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Pentagon

/-! ### Section 1: Pentagon Equation, Component Operations, and Equations Characterization -/

section Core
variable {S : Type*}

/-- A map $s : S \times S \to S \times S$ satisfies the set-theoretic pentagon equation if
$s_{23} \circ s_{13} \circ s_{12} = s_{12} \circ s_{23}$ on $S \times S \times S$. -/
@[expose]
def IsSolution (s : S × S → S × S) : Prop :=
  YangBaxter.IsPentagonSolution s

lemma isSolution_def (s : S × S → S × S) :
    IsSolution s =
      (YangBaxter.map23 s ∘ YangBaxter.map13 s ∘ YangBaxter.map12 s =
        YangBaxter.map12 s ∘ YangBaxter.map23 s) := by rfl

@[simp, grind =]
lemma isSolution_iff (s : S × S → S × S) :
    IsSolution s ↔
      YangBaxter.map23 s ∘ YangBaxter.map13 s ∘ YangBaxter.map12 s =
        YangBaxter.map12 s ∘ YangBaxter.map23 s := by rfl

/-- Pointwise characterization of `Pentagon.IsSolution` on triples in $S \times S \times S$. -/
theorem isSolution_iff_forall (s : S × S → S × S) :
    IsSolution s ↔ ∀ x y z : S,
      YangBaxter.map23 s (YangBaxter.map13 s (YangBaxter.map12 s (x, y, z))) =
        YangBaxter.map12 s (YangBaxter.map23 s (x, y, z)) :=
  YangBaxter.isPentagonSolution_iff_forall s

/-- The identity map on $S \times S$ is a set-theoretic pentagon solution. -/
theorem isSolution_id : IsSolution (id : S × S → S × S) :=
  YangBaxter.isPentagonSolution_id

/-- The first component binary operation $x \cdot y = (s(x, y))_1$ associated to a map
$s : S \times S \to S \times S$. -/
@[expose]
def mul (s : S × S → S × S) (x y : S) : S :=
  PaperLib.PentagonEquation.pentagonMul s x y

lemma mul_def (s : S × S → S × S) (x : S) : mul s x = fun y ↦ (s (x, y)).1 :=
  PaperLib.PentagonEquation.pentagonMul_def s x

@[simp, grind =]
lemma mul_apply (s : S × S → S × S) (x y : S) : mul s x y = (s (x, y)).1 :=
  PaperLib.PentagonEquation.pentagonMul_apply s x y

/-- The second component map $\theta_x(y) = (s(x, y))_2$ associated to a map
$s : S \times S \to S \times S$. -/
@[expose]
def theta (s : S × S → S × S) (x y : S) : S :=
  PaperLib.PentagonEquation.pentagonTheta s x y

lemma theta_def (s : S × S → S × S) (x : S) : theta s x = fun y ↦ (s (x, y)).2 :=
  PaperLib.PentagonEquation.pentagonTheta_def s x

@[simp, grind =]
lemma theta_apply (s : S × S → S × S) (x y : S) : theta s x y = (s (x, y)).2 :=
  PaperLib.PentagonEquation.pentagonTheta_apply s x y

/-- Decomposition of $s(x, y)$ into `(mul s x y, theta s x y)`. -/
theorem pair_eq_mul_theta (s : S × S → S × S) (x y : S) :
    s (x, y) = (mul s x y, theta s x y) :=
  PaperLib.PentagonEquation.pair_eq_pentagonMul_pentagonTheta s x y

/-- Equational characterization of `Pentagon.IsSolution` in terms of `Pentagon.mul` and
`Pentagon.theta`. -/
theorem isSolution_iff_equations (s : S × S → S × S) :
    IsSolution s ↔
      (∀ x y z : S, mul s (mul s x y) z = mul s x (mul s y z)) ∧
      (∀ x y z : S, mul s (theta s x y) (theta s (mul s x y) z) = theta s x (mul s y z)) ∧
      (∀ x y z : S, theta s (theta s x y) (theta s (mul s x y) z) = theta s y z) :=
  PaperLib.PentagonEquation.isPentagonSolution_iff_equations s

/-- The underlying semigroup `(S, mul s)` induced by a pentagon solution `hs : IsSolution s`. -/
@[expose, instance_reducible]
def toSemigroup {s : S × S → S × S} (hs : IsSolution s) : Semigroup S :=
  YangBaxter.IsPentagonSolution.toSemigroup hs

lemma toSemigroup_mul {s : S × S → S × S} (hs : IsSolution s) (x y : S) :
    let _ := toSemigroup hs
    x * y = mul s x y :=
  PaperLib.PentagonEquation.toSemigroup_mul hs x y

/-- The order of a bijective map $s : S \times S \to S \times S$ viewed as a permutation in
`Equiv.Perm (S × S)` (`0` when $s$ has infinite order). -/
@[expose]
noncomputable def solOrder {s : S × S → S × S} (hb : Function.Bijective s) : ℕ :=
  PaperLib.PentagonEquation.solOrder hb

lemma solOrder_def {s : S × S → S × S} (hb : Function.Bijective s) :
    solOrder hb = orderOf (Equiv.ofBijective s hb) :=
  PaperLib.PentagonEquation.solOrder_def hb

/-- Iterating a bijective map $s : S \times S \to S \times S$ by `Pentagon.solOrder hb` yields
the identity on $S \times S$. -/
theorem iterate_solOrder {s : S × S → S × S} (hb : Function.Bijective s) :
    s^[solOrder hb] = id :=
  PaperLib.PentagonEquation.iterate_solOrder hb

/-- Every bijective map on the square of a finite set has strictly positive finite order. -/
theorem solOrder_pos_of_finite [Finite S] {s : S × S → S × S} (hb : Function.Bijective s) :
    0 < solOrder hb :=
  PaperLib.PentagonEquation.solOrder_pos_of_finite hb

/-- The order of an involutive map $s : S \times S \to S \times S$ divides $2$. -/
theorem solOrder_dvd_two_of_involutive {s : S × S → S × S} (hinv : Function.Involutive s) :
    solOrder hinv.bijective ∣ 2 :=
  PaperLib.PentagonEquation.solOrder_dvd_two_of_involutive hinv

end Core

/-! ### Section 2: Weak Commutativity, Non-Degeneracy, and Associated Permutation Group -/

section StructureDefs
variable {S : Type*}

/-- A semigroup $S$ is *weak commutative* if $x * y * z = x * z * y$ for all $x, y, z \in S$. -/
@[expose]
def IsWeakCommutative (S : Type*) [Semigroup S] : Prop :=
  PaperLib.PentagonEquation.IsWeakCommutative S

lemma isWeakCommutative_def (S : Type*) [Semigroup S] :
    IsWeakCommutative S = ∀ x y z : S, x * y * z = x * z * y :=
  PaperLib.PentagonEquation.isWeakCommutative_def S

@[grind =]
lemma isWeakCommutative_iff (S : Type*) [Semigroup S] :
    IsWeakCommutative S ↔ ∀ x y z : S, x * y * z = x * z * y :=
  PaperLib.PentagonEquation.isWeakCommutative_iff S

/-- Every commutative semigroup is weak commutative. -/
theorem isWeakCommutative_of_commSemigroup (S : Type*) [CommSemigroup S] :
    IsWeakCommutative S :=
  PaperLib.PentagonEquation.isWeakCommutative_of_commSemigroup S

/-- Every left-zero semigroup is weak commutative. -/
theorem isWeakCommutative_of_isLeftZeroSemigroup (S : Type*) [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) : IsWeakCommutative S :=
  PaperLib.PentagonEquation.isWeakCommutative_of_isLeftZeroSemigroup S hL

/-- Equational characterization of `YangBaxter.IsCommutative` for arbitrary maps
$s : S \times S \to S \times S$: $s_{12} \circ s_{13} = s_{13} \circ s_{12}$ holds iff
$(x \cdot y) \cdot z = (x \cdot z) \cdot y$ and $\theta_{x \cdot y} = \theta_x$ for all
$x, y, z \in S$. -/
theorem isCommutative_iff_equations (s : S × S → S × S) :
    YangBaxter.IsCommutative s ↔
      (∀ x y z : S, mul s (mul s x y) z = mul s (mul s x z) y) ∧
        (∀ x y : S, theta s (mul s x y) = theta s x) :=
  PaperLib.PentagonEquation.isCommutative_iff_equations s

/-- Characterization of `YangBaxter.IsCommutative` for a pentagon solution `hs : IsSolution s`:
$s$ is commutative iff its underlying semigroup `toSemigroup hs` is weak commutative and
$\theta_{x \cdot y} = \theta_x$ for all $x, y \in S$. -/
theorem isCommutative_iff_isWeakCommutative {s : S × S → S × S} (hs : IsSolution s) :
    YangBaxter.IsCommutative s ↔
      let _ := toSemigroup hs
      IsWeakCommutative S ∧ ∀ x y : S, theta s (mul s x y) = theta s x :=
  PaperLib.PentagonEquation.isCommutative_iff_isWeakCommutative hs

/-- A map $s : S \times S \to S \times S$ is *non-degenerate* if $\theta_x = (s(x, \cdot))_2$ is
bijective for every $x \in S$. -/
@[expose]
def IsNondegenerate (s : S × S → S × S) : Prop :=
  PaperLib.PentagonEquation.IsNondegenerate s

lemma isNondegenerate_def (s : S × S → S × S) :
    IsNondegenerate s = ∀ x : S, Function.Bijective (theta s x) :=
  PaperLib.PentagonEquation.isNondegenerate_def s

@[grind =]
lemma isNondegenerate_iff (s : S × S → S × S) :
    IsNondegenerate s ↔ ∀ x : S, Function.Bijective (theta s x) :=
  PaperLib.PentagonEquation.isNondegenerate_iff s

/-- For a non-degenerate map $s$, the permutation $\theta_x \in \mathrm{Perm}(S)$ associated to
$x \in S$. -/
@[expose]
noncomputable def thetaPerm {s : S × S → S × S} (hnd : IsNondegenerate s) (x : S) :
    Equiv.Perm S :=
  PaperLib.PentagonEquation.thetaPerm hnd x

lemma thetaPerm_def {s : S × S → S × S} (hnd : IsNondegenerate s) (x : S) :
    thetaPerm hnd x = Equiv.ofBijective (theta s x) ((isNondegenerate_iff s).mp hnd x) := by
  exact PaperLib.PentagonEquation.thetaPerm_def hnd x

@[simp, grind =]
lemma thetaPerm_coe {s : S × S → S × S} (hnd : IsNondegenerate s) (x : S) :
    ⇑(thetaPerm hnd x) = theta s x :=
  PaperLib.PentagonEquation.thetaPerm_coe hnd x

lemma thetaPerm_apply {s : S × S → S × S} (hnd : IsNondegenerate s) (x y : S) :
    thetaPerm hnd x y = theta s x y :=
  PaperLib.PentagonEquation.thetaPerm_apply hnd x y

@[grind =]
lemma thetaPerm_symm_apply {s : S × S → S × S} (hnd : IsNondegenerate s) (x y : S) :
    theta s x ((thetaPerm hnd x).symm y) = y :=
  PaperLib.PentagonEquation.thetaPerm_symm_apply hnd x y

@[grind =]
lemma thetaPerm_symm_apply_theta {s : S × S → S × S} (hnd : IsNondegenerate s) (x y : S) :
    (thetaPerm hnd x).symm (theta s x y) = y :=
  PaperLib.PentagonEquation.thetaPerm_symm_apply_theta hnd x y

/-- The associated permutation group $\mathcal{G}(S, s) \le \mathrm{Perm}(S)$ generated by the
translations $\{\theta_x \mid x \in S\}$ for a non-degenerate map $s$. -/
@[expose]
noncomputable def assocPermGroup {s : S × S → S × S} (hnd : IsNondegenerate s) :
    Subgroup (Equiv.Perm S) :=
  PaperLib.PentagonEquation.assocPermGroup hnd

lemma assocPermGroup_def {s : S × S → S × S} (hnd : IsNondegenerate s) :
    assocPermGroup hnd = Subgroup.closure (Set.range (thetaPerm hnd)) :=
  PaperLib.PentagonEquation.assocPermGroup_def hnd

/-- Every generator `thetaPerm hnd x` belongs to `assocPermGroup hnd`. -/
theorem thetaPerm_mem_assocPermGroup {s : S × S → S × S} (hnd : IsNondegenerate s) (x : S) :
    thetaPerm hnd x ∈ assocPermGroup hnd :=
  PaperLib.PentagonEquation.thetaPerm_mem_assocPermGroup hnd x

end StructureDefs

/-! ### Section 3: Invariance under Solution Equivalences (`YangBaxter.SolEquiv`) -/

namespace SolEquiv
variable {S S' : Type*} {s : S × S → S × S} {s' : S' × S' → S' × S'}

/-- Compatibility of `Pentagon.mul` with a solution equivalence. -/
theorem map_mul (e : YangBaxter.SolEquiv s s') (x y : S) :
    mul s' (e x) (e y) = e (mul s x y) :=
  PaperLib.PentagonEquation.SolEquiv.map_pentagonMul e x y

/-- Compatibility of `Pentagon.theta` with a solution equivalence. -/
theorem map_theta (e : YangBaxter.SolEquiv s s') (x y : S) :
    theta s' (e x) (e y) = e (theta s x y) :=
  PaperLib.PentagonEquation.SolEquiv.map_pentagonTheta e x y

/-- Invariance of `Pentagon.IsSolution` under `YangBaxter.SolEquiv`. -/
theorem isSolution_iff (e : YangBaxter.SolEquiv s s') : IsSolution s ↔ IsSolution s' :=
  e.isPentagonSolution_iff

/-- Invariance of `YangBaxter.IsCommutative` under `YangBaxter.SolEquiv`. -/
theorem isCommutative_iff (e : YangBaxter.SolEquiv s s') :
    YangBaxter.IsCommutative s ↔ YangBaxter.IsCommutative s' :=
  e.isCommutative_iff

/-- Invariance of `Pentagon.IsNondegenerate` under `YangBaxter.SolEquiv`. -/
theorem isNondegenerate_iff (e : YangBaxter.SolEquiv s s') :
    IsNondegenerate s ↔ IsNondegenerate s' :=
  PaperLib.PentagonEquation.SolEquiv.isNondegenerate_iff e

/-- Solution equivalences preserve the order of bijective maps. -/
theorem solOrder_eq (e : YangBaxter.SolEquiv s s') (hb : Function.Bijective s)
    (hb' : Function.Bijective s') : solOrder hb = solOrder hb' :=
  PaperLib.PentagonEquation.SolEquiv.solOrder_eq e hb hb'

/-- Semigroup isomorphism `(S, mul s) ≃* (S', mul s')` induced by a `YangBaxter.SolEquiv`. -/
@[expose]
def toSemigroupMulEquiv (hs : IsSolution s) (hs' : IsSolution s')
    (e : YangBaxter.SolEquiv s s') :
    let _ := toSemigroup hs
    let _ := toSemigroup hs'
    S ≃* S' :=
  PaperLib.PentagonEquation.SolEquiv.toSemigroupMulEquiv hs hs' e

lemma toSemigroupMulEquiv_apply (hs : IsSolution s) (hs' : IsSolution s')
    (e : YangBaxter.SolEquiv s s') (x : S) :
    let _ := toSemigroup hs
    let _ := toSemigroup hs'
    toSemigroupMulEquiv hs hs' e x = e x :=
  PaperLib.PentagonEquation.SolEquiv.toSemigroupMulEquiv_apply hs hs' e x

lemma toSemigroupMulEquiv_symm_apply (hs : IsSolution s) (hs' : IsSolution s')
    (e : YangBaxter.SolEquiv s s') (x' : S') :
    let _ := toSemigroup hs
    let _ := toSemigroup hs'
    (toSemigroupMulEquiv hs hs' e).symm x' = YangBaxter.SolEquiv.symm e x' :=
  PaperLib.PentagonEquation.SolEquiv.toSemigroupMulEquiv_symm_apply hs hs' e x'

/-- Conjugation isomorphism `assocPermGroup hnd ≃* assocPermGroup hnd'` induced by a
`YangBaxter.SolEquiv`. -/
@[expose]
noncomputable def assocPermGroupMulEquiv (hnd : IsNondegenerate s) (hnd' : IsNondegenerate s')
    (e : YangBaxter.SolEquiv s s') :
    assocPermGroup hnd ≃* assocPermGroup hnd' :=
  PaperLib.PentagonEquation.SolEquiv.assocPermGroupMulEquiv hnd hnd' e

@[simp, grind =]
lemma assocPermGroupMulEquiv_coe_apply (hnd : IsNondegenerate s) (hnd' : IsNondegenerate s')
    (e : YangBaxter.SolEquiv s s') (g : assocPermGroup hnd) :
    ((assocPermGroupMulEquiv hnd hnd' e g : assocPermGroup hnd') : Equiv.Perm S') =
      e.toEquiv.permCongr (g : Equiv.Perm S) :=
  PaperLib.PentagonEquation.SolEquiv.assocPermGroupMulEquiv_coe_apply hnd hnd' e g

end SolEquiv

/-! ### Section 4: Subsolutions and Subsemigroup Characterization -/

section Subsolution
variable {S : Type*}

/-- A subset $T \subseteq S$ is a *subsolution* of $(S, s)$ if $T$ is closed under both
`Pentagon.mul s` and `Pentagon.theta s`. -/
@[expose]
def IsSubsolution (s : S × S → S × S) (T : Set S) : Prop :=
  PaperLib.PentagonEquation.IsSubsolution s T

lemma isSubsolution_def (s : S × S → S × S) (T : Set S) :
    IsSubsolution s T = ∀ x ∈ T, ∀ y ∈ T, mul s x y ∈ T ∧ theta s x y ∈ T :=
  PaperLib.PentagonEquation.isSubsolution_def s T

@[grind =]
lemma isSubsolution_iff (s : S × S → S × S) (T : Set S) :
    IsSubsolution s T ↔ ∀ x ∈ T, ∀ y ∈ T, mul s x y ∈ T ∧ theta s x y ∈ T :=
  PaperLib.PentagonEquation.isSubsolution_iff s T

/-- The empty subset is always a subsolution. -/
theorem isSubsolution_empty (s : S × S → S × S) : IsSubsolution s ∅ :=
  PaperLib.PentagonEquation.isSubsolution_empty s

/-- The whole set `Set.univ` is always a subsolution. -/
theorem isSubsolution_univ (s : S × S → S × S) : IsSubsolution s Set.univ :=
  PaperLib.PentagonEquation.isSubsolution_univ s

/-- The intersection of two subsolutions is a subsolution. -/
theorem IsSubsolution.inter {s : S × S → S × S} {T₁ T₂ : Set S}
    (h₁ : IsSubsolution s T₁) (h₂ : IsSubsolution s T₂) : IsSubsolution s (T₁ ∩ T₂) :=
  PaperLib.PentagonEquation.IsSubsolution.inter h₁ h₂

/-- The restriction $s|_{T \times T} : ↥T \times ↥T \to ↥T \times ↥T$ associated to a subsolution
`hT : IsSubsolution s T`. -/
@[expose]
def IsSubsolution.restrictMap {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T) :
    ↥T × ↥T → ↥T × ↥T :=
  PaperLib.PentagonEquation.IsSubsolution.restrictMap hT

lemma IsSubsolution.restrictMap_def {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T) :
    hT.restrictMap = fun p : ↥T × ↥T ↦
      (⟨mul s p.1.val p.2.val,
          ((isSubsolution_iff s T).mp hT p.1.val p.1.property p.2.val p.2.property).1⟩,
       ⟨theta s p.1.val p.2.val,
           ((isSubsolution_iff s T).mp hT p.1.val p.1.property p.2.val p.2.property).2⟩) :=
  PaperLib.PentagonEquation.IsSubsolution.restrictMap_def hT

@[simp, grind =]
lemma IsSubsolution.restrictMap_apply {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T)
    (x y : ↥T) :
    hT.restrictMap (x, y) =
      (⟨mul s x.val y.val, ((isSubsolution_iff s T).mp hT x.val x.property y.val y.property).1⟩,
       ⟨theta s x.val y.val,
           ((isSubsolution_iff s T).mp hT x.val x.property y.val y.property).2⟩) :=
  PaperLib.PentagonEquation.IsSubsolution.restrictMap_apply hT x y

/-- The inclusion `Subtype.val : ↥T → S` of a subsolution is a `YangBaxter.IsSolHom`. -/
theorem IsSubsolution.isSolHom_val {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T) :
    YangBaxter.IsSolHom hT.restrictMap s Subtype.val :=
  PaperLib.PentagonEquation.IsSubsolution.isSolHom_val hT

/-- Characterization of when the restricted map `hT.restrictMap` satisfies the pentagon equation
on `↥T`: iff the pointwise pentagon identity for `s` holds on all triples in `T`. -/
theorem isSolution_restrictMap_iff {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T) :
    IsSolution hT.restrictMap ↔
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        YangBaxter.map23 s (YangBaxter.map13 s (YangBaxter.map12 s (x, y, z))) =
          YangBaxter.map12 s (YangBaxter.map23 s (x, y, z)) :=
  PaperLib.PentagonEquation.isPentagonSolution_restrictMap_iff hT

/-- Restriction of a pentagon solution to any subsolution is a pentagon solution. -/
theorem IsSubsolution.isSolution_restrictMap {s : S × S → S × S} {T : Set S}
    (hT : IsSubsolution s T) (hs : IsSolution s) : IsSolution hT.restrictMap :=
  PaperLib.PentagonEquation.IsSubsolution.isPentagonSolution_restrictMap hT hs

/-- Restriction of a commutative map to a subsolution is commutative. -/
theorem IsSubsolution.isCommutative {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T)
    (hc : YangBaxter.IsCommutative s) : YangBaxter.IsCommutative hT.restrictMap :=
  PaperLib.PentagonEquation.IsSubsolution.isCommutative hT hc

/-- A subset $T \subseteq S$ is a subsolution of a pentagon solution `hs : IsSolution s` iff $T$ is
a subsemigroup of `toSemigroup hs` closed under `theta s x` for all $x \in T$. -/
theorem isSubsolution_iff_subsemigroup_and_theta {s : S × S → S × S} (hs : IsSolution s)
    (T : Set S) :
    let _ := toSemigroup hs
    IsSubsolution s T ↔
      (∃ U : Subsemigroup S, (U : Set S) = T) ∧ ∀ x ∈ T, ∀ y ∈ T, theta s x y ∈ T :=
  PaperLib.PentagonEquation.isSubsolution_iff_subsemigroup_and_theta hs T

end Subsolution

/-! ### Section 5: Involutive Solutions and Left-Zero Semigroups -/

section InvolutiveAndLeftZero
variable {S : Type*}

/-- Every involutive solution of the pentagon equation is commutative. -/
theorem isCommutative_of_involutive {s : S × S → S × S} (hs : IsSolution s)
    (hinv : Function.Involutive s) : YangBaxter.IsCommutative s :=
  YangBaxter.IsPentagonSolution.isCommutative_of_involutive hs hinv

/-- Every involutive solution of the pentagon equation is non-degenerate. -/
theorem isNondegenerate_of_involutive {s : S × S → S × S} (hs : IsSolution s)
    (hinv : Function.Involutive s) : IsNondegenerate s :=
  PaperLib.PentagonEquation.isNondegenerate_of_involutive hs hinv

/-- Every map $s : S \times S \to S \times S$ satisfying `mul s x y = x` for all $x, y \in S$ is
commutative. -/
theorem isCommutative_of_mul_eq_fst {s : S × S → S × S} (hmul : ∀ x y : S, mul s x y = x) :
    YangBaxter.IsCommutative s :=
  PaperLib.PentagonEquation.isCommutative_of_pentagonMul_eq_fst hmul

/-- Every map (in particular, every pentagon solution) on a left-zero semigroup with `mul s x y =
x * y` is commutative. -/
theorem isCommutative_of_isLeftZeroSemigroup [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) {s : S × S → S × S}
    (hmul : ∀ x y : S, mul s x y = x * y) : YangBaxter.IsCommutative s :=
  PaperLib.PentagonEquation.isCommutative_of_isLeftZeroSemigroup hL hmul

/-- For a map $s : S \times S \to S \times S$ with `mul s x y = x` for all $x, y \in S$,
bijectivity of `s` is equivalent to `Pentagon.IsNondegenerate s`. -/
theorem bijective_iff_isNondegenerate_of_mul_eq_fst {s : S × S → S × S}
    (hmul : ∀ x y : S, mul s x y = x) :
    Function.Bijective s ↔ IsNondegenerate s :=
  PaperLib.PentagonEquation.bijective_iff_isNondegenerate_of_pentagonMul_eq_fst hmul

/-- Every union of `assocPermGroup hnd`-orbits (i.e. `assocPermGroup hnd`-invariant subset) is a
subsolution when `mul s x y = x` for all $x, y \in S$. -/
theorem isSubsolution_of_invariant_of_mul_eq_fst {s : S × S → S × S}
    (hmul : ∀ x y : S, mul s x y = x) (hnd : IsNondegenerate s) (T : Set S)
    (hT : ∀ g ∈ assocPermGroup hnd, ∀ x ∈ T, g x ∈ T) : IsSubsolution s T :=
  PaperLib.PentagonEquation.isSubsolution_of_invariant_of_pentagonMul_eq_fst hmul hnd T hT

end InvolutiveAndLeftZero

/-! ### Section 6: Standard Constructions (`idemEndMap`, `elemAbelianTwoMap`, `commIdemMap`) -/

section Examples
variable {S : Type*}

/-- Map $(x, y) \mapsto (x * y, f(y))$ built from a semigroup $S$ and an endomorphism
$f : S \to_{\mathrm{n}*} S$. -/
@[expose]
def idemEndMap [Semigroup S] (f : S →ₙ* S) : S × S → S × S :=
  PaperLib.PentagonEquation.idemEndMap f

lemma idemEndMap_def [Semigroup S] (f : S →ₙ* S) :
    idemEndMap f = fun p ↦ (p.1 * p.2, f p.2) :=
  PaperLib.PentagonEquation.idemEndMap_def f

@[simp, grind =]
lemma idemEndMap_apply [Semigroup S] (f : S →ₙ* S) (x y : S) :
    idemEndMap f (x, y) = (x * y, f y) :=
  PaperLib.PentagonEquation.idemEndMap_apply f x y

/-- Characterization of when `Pentagon.idemEndMap f` satisfies the pentagon equation: iff $f$ is
idempotent (`f ∘ f = f`). -/
theorem isSolution_idemEndMap_iff [Semigroup S] (f : S →ₙ* S) :
    IsSolution (idemEndMap f) ↔ f ∘ f = f :=
  PaperLib.PentagonEquation.isPentagonSolution_idemEndMap_iff f

/-- For an idempotent semigroup endomorphism `f` (`f ∘ f = f`), `Pentagon.idemEndMap f` is a
pentagon solution. -/
theorem isSolution_idemEndMap [Semigroup S] (f : S →ₙ* S) (hf : f ∘ f = f) :
    IsSolution (idemEndMap f) :=
  PaperLib.PentagonEquation.isPentagonSolution_idemEndMap f hf

/-- Map $(x, y) \mapsto (x, x + y)$ on an additive structure $S$. -/
@[expose]
def elemAbelianTwoMap [Add S] : S × S → S × S :=
  PaperLib.PentagonEquation.elemAbelianTwoMap

lemma elemAbelianTwoMap_def [Add S] :
    elemAbelianTwoMap (S := S) = fun p ↦ (p.1, p.1 + p.2) :=
  PaperLib.PentagonEquation.elemAbelianTwoMap_def

@[simp, grind =]
lemma elemAbelianTwoMap_apply [Add S] (x y : S) :
    elemAbelianTwoMap (x, y) = (x, x + y) :=
  PaperLib.PentagonEquation.elemAbelianTwoMap_apply x y

/-- For any `[Add S]`, `Pentagon.elemAbelianTwoMap` is commutative. -/
theorem isCommutative_elemAbelianTwoMap [Add S] :
    YangBaxter.IsCommutative (elemAbelianTwoMap (S := S)) :=
  PaperLib.PentagonEquation.isCommutative_elemAbelianTwoMap

/-- For any `[AddGroup S]`, `Pentagon.elemAbelianTwoMap` is non-degenerate. -/
theorem isNondegenerate_elemAbelianTwoMap [AddGroup S] :
    IsNondegenerate (elemAbelianTwoMap (S := S)) :=
  PaperLib.PentagonEquation.isNondegenerate_elemAbelianTwoMap

/-- `Pentagon.elemAbelianTwoMap` is involutive whenever every element satisfies $x + x = 0$. -/
theorem involutive_elemAbelianTwoMap [AddGroup S] (h2 : ∀ x : S, x + x = 0) :
    Function.Involutive (elemAbelianTwoMap (S := S)) :=
  PaperLib.PentagonEquation.involutive_elemAbelianTwoMap h2

/-- `Pentagon.elemAbelianTwoMap` satisfies the pentagon equation iff $x + x = 0$ for all
$x \in S$. -/
theorem isSolution_elemAbelianTwoMap_iff [AddGroup S] :
    IsSolution (elemAbelianTwoMap (S := S)) ↔ ∀ x : S, x + x = 0 :=
  PaperLib.PentagonEquation.isPentagonSolution_elemAbelianTwoMap_iff

/-- When $x + x = 0$ for all $x \in S$, `Pentagon.elemAbelianTwoMap` is a pentagon solution. -/
theorem isSolution_elemAbelianTwoMap [AddGroup S] (h2 : ∀ x : S, x + x = 0) :
    IsSolution (elemAbelianTwoMap (S := S)) :=
  PaperLib.PentagonEquation.isPentagonSolution_elemAbelianTwoMap h2

/-- Explicit group isomorphism `Multiplicative S ≃* assocPermGroup hnd` for
`Pentagon.elemAbelianTwoMap` on any `[AddGroup S]`. -/
@[expose]
noncomputable def assocPermGroupElemAbelianTwoMapMulEquiv [AddGroup S] :
    Multiplicative S ≃* assocPermGroup (isNondegenerate_elemAbelianTwoMap (S := S)) :=
  PaperLib.PentagonEquation.assocPermGroupElemAbelianTwoMapMulEquiv

/-- Map $(x, y) \mapsto (f(x), g(y))$ built from two maps $f, g : S \to S$. -/
@[expose]
def commIdemMap (f g : S → S) : S × S → S × S :=
  PaperLib.PentagonEquation.commutingIdempotents f g

lemma commIdemMap_def (f g : S → S) :
    commIdemMap f g = fun p ↦ (f p.1, g p.2) := by
  funext ⟨_, _⟩
  exact PaperLib.PentagonEquation.commutingIdempotents_apply f g _ _

@[simp, grind =]
lemma commIdemMap_apply (f g : S → S) (x y : S) :
    commIdemMap f g (x, y) = (f x, g y) :=
  PaperLib.PentagonEquation.commutingIdempotents_apply f g x y

/-- `Pentagon.commIdemMap f g` is always commutative. -/
theorem isCommutative_commIdemMap (f g : S → S) :
    YangBaxter.IsCommutative (commIdemMap f g) :=
  PaperLib.PentagonEquation.isCommutative_commutingIdempotents f g

/-- `Pentagon.commIdemMap f g` satisfies the pentagon equation iff $f$ and $g$ are commuting
idempotent maps. -/
theorem isSolution_commIdemMap_iff (f g : S → S) :
    IsSolution (commIdemMap f g) ↔ f ∘ f = f ∧ g ∘ g = g ∧ f ∘ g = g ∘ f := by
  constructor
  · intro hs
    have h := (isSolution_iff_equations _).mp hs
    simp only [mul_apply, theta_apply, commIdemMap_apply] at h
    exact ⟨funext fun x ↦ h.1 x x x, funext fun z ↦ h.2.2 z z z, funext fun y ↦ h.2.1 y y y⟩
  · rintro ⟨hf, hg, hfg⟩
    exact PaperLib.PentagonEquation.isPentagonSolution_commutingIdempotents
      (fun x ↦ congr_fun hf x) (fun x ↦ congr_fun hg x) (fun x ↦ congr_fun hfg x)

/-- When `f` and `g` are commuting idempotent maps, `Pentagon.commIdemMap f g` is a pentagon
solution. -/
theorem isSolution_commIdemMap (f g : S → S) (hf : f ∘ f = f) (hg : g ∘ g = g)
    (hfg : f ∘ g = g ∘ f) : IsSolution (commIdemMap f g) :=
  (isSolution_commIdemMap_iff f g).mpr ⟨hf, hg, hfg⟩

end Examples

/-! ### Section 7: Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

/-- Positive witness for `Pentagon.IsSolution` on a nontrivial carrier. -/
theorem exists_nontrivial_isSolution :
    ∃ (S : Type) (s : S × S → S × S), Nontrivial S ∧ IsSolution s := by
  obtain ⟨X, hnt, s, hs, _⟩ := PaperLib.PentagonEquation.exists_nontrivial_isPentagonSolution
  exact ⟨X, s, hnt, hs⟩

/-- Negative witness for `Pentagon.IsSolution` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isSolution :
    ∃ (S : Type) (s : S × S → S × S), Nontrivial S ∧ ¬ IsSolution s := by
  obtain ⟨X, hnt, s, hns⟩ := PaperLib.PentagonEquation.exists_nontrivial_not_isPentagonSolution
  exact ⟨X, s, hnt, hns⟩

/-- Positive witness for `YangBaxter.IsCommutative` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_isCommutative :
    ∃ (S : Type) (s : S × S → S × S), Nontrivial S ∧ IsSolution s ∧ YangBaxter.IsCommutative s := by
  obtain ⟨X, hnt, s, hs, _, hc, _⟩ :=
    PaperLib.PentagonEquation.exists_nontrivial_isPentagonSolution
  exact ⟨X, s, hnt, hs, hc⟩

/-- Negative witness for `YangBaxter.IsCommutative` on a nontrivial pentagon solution
(`Semigroup.RightZeroSemigroup Bool` with `idemEndMap`). -/
theorem exists_nontrivial_not_isCommutative :
    ∃ (S : Type) (s : S × S → S × S),
      Nontrivial S ∧ IsSolution s ∧ ¬ YangBaxter.IsCommutative s := by
  refine ⟨Semigroup.RightZeroSemigroup Bool, idemEndMap (MulHom.id _), inferInstance,
    isSolution_idemEndMap _ rfl, fun hc ↦ ?_⟩
  have hm := ((isCommutative_iff_equations _).mp hc).1 ⟨true⟩ ⟨true⟩ ⟨false⟩
  simp only [mul_apply, idemEndMap_apply, Semigroup.RightZeroSemigroup.mul_eq] at hm
  exact Bool.noConfusion (congr_arg Semigroup.RightZeroSemigroup.val hm)

/-- Positive witness for `Pentagon.IsNondegenerate` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_isNondegenerate :
    ∃ (S : Type) (s : S × S → S × S), Nontrivial S ∧ IsSolution s ∧ IsNondegenerate s :=
  PaperLib.PentagonEquation.exists_nontrivial_isNondegenerate

/-- Negative witness for `Pentagon.IsNondegenerate` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_not_isNondegenerate :
    ∃ (S : Type) (s : S × S → S × S), Nontrivial S ∧ IsSolution s ∧ ¬ IsNondegenerate s :=
  PaperLib.PentagonEquation.exists_nontrivial_not_isNondegenerate

/-- Positive witness for `Pentagon.IsWeakCommutative` on a nontrivial non-commutative semigroup. -/
theorem exists_nontrivial_isWeakCommutative :
    ∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧ IsWeakCommutative S :=
  PaperLib.PentagonEquation.exists_nontrivial_isWeakCommutative

/-- Negative witness for `Pentagon.IsWeakCommutative` on a nontrivial semigroup. -/
theorem exists_nontrivial_not_isWeakCommutative :
    ∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧ ¬ IsWeakCommutative S :=
  PaperLib.PentagonEquation.exists_nontrivial_not_isWeakCommutative

/-- Positive witness for `Pentagon.IsSubsolution` on a nontrivial proper nonempty subset. -/
theorem exists_nontrivial_isSubsolution :
    ∃ (S : Type) (s : S × S → S × S) (T : Set S),
      Nontrivial S ∧ T.Nonempty ∧ T ≠ Set.univ ∧ IsSolution s ∧ IsSubsolution s T :=
  PaperLib.PentagonEquation.exists_nontrivial_isSubsolution

/-- Negative witness for `Pentagon.IsSubsolution` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_not_isSubsolution :
    ∃ (S : Type) (s : S × S → S × S) (T : Set S),
      Nontrivial S ∧ IsSolution s ∧ ¬ IsSubsolution s T :=
  PaperLib.PentagonEquation.exists_nontrivial_not_isSubsolution

end Witnesses

end Pentagon

end
