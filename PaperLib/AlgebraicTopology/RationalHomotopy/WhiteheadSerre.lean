module

public import PaperLib.AlgebraicTopology.RationalHomotopy.EllipticSpace
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.GroupTheory.LocallyFinite
public import TauCeti.Topology.Homotopy.SerreFibration.Basic

import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Basic
import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Hurewicz
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.ClassifyingSpace.Torsion
import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
import TauCeti.AlgebraicTopology.EilenbergMacLane.PathFibration
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering

/-!
# Rational Whitehead--Serre Theorems and $\mathbb{RP}^2$ Sharpness

This module packages `PaperLib` rational homotopy consequences of upstream `TauCeti` results
(`TopCat.isIso_singularHomologyMap_of_isZero_fiber`,
`IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_isEilenbergMacLaneSpaceOne`, and
`isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber`), together with results not covered
upstream:

1. **Field-homology equivalence bridges**: fiber-acyclic Serre fibrations and `(m + 2)`-connected
   cover projections with torsion `π_{m+2}` are `ContinuousMap.IsFieldHomologyEquiv`.
2. **Rational acyclicity of $K(G, 1)$ for non-abelian locally finite groups**: every $K(G, 1)$ for
   a locally finite group $G$ (not necessarily abelian) has vanishing positive-degree rational
   singular homology.
3. **Rational Whitehead--Serre characterization for elliptic spaces**: for a simply connected space
   $X$, all positive-degree rational homology vanishes iff all higher rationalized homotopy groups
   vanish, and for rationally elliptic simply connected spaces,
   $\sum b_n(X; \mathbb{Q}) = 1 \iff \sum \dim_{\mathbb{Q}}(\pi_n(X) \otimes \mathbb{Q}) = 0$.
4. **Sharpness witness on $\mathbb{RP}^2$**: $\mathbb{RP}^2$ has trivial positive-degree rational
   homology ($\sum b_n(\mathbb{RP}^2; \mathbb{Q}) = 1$) while
   $\dim_{\mathbb{Q}}(\pi_2(\mathbb{RP}^2) \otimes \mathbb{Q}) = 1$, showing that simple
   connectedness cannot be dropped from the Rational Whitehead--Serre theorem.

## Main declarations

* `TauCeti.isFieldHomologyEquiv_of_serreFibrations_acyclicFiber`:
  field-homology equivalence for Serre fibrations with path-connected acyclic fibers.
* `TauCeti.isZero_singularHomology_rat_of_isEilenbergMacLaneSpaceOne_torsion`:
  rational acyclicity of $K(G, 1)$ for arbitrary locally finite groups $G$.
* `TauCeti.nConnectedCoverProj_isFieldHomologyEquiv_rat_of_isOfFinOrder`,
  `TauCeti.simplyConnected_ratHomology_zero_iff_ratHomotopy_zero`,
  `TauCeti.simplyConnected_bettiNumber_rat_zero_iff_homotopicalBettiNumber_zero`,
  `TauCeti.simplyConnected_totalRationalBetti_eq_one_iff_totalHomotopicalBetti_eq_zero`,
  `TauCeti.simplyConnected_totalRationalBetti_eq_one_iff_forall_homotopicalBettiNumber`,
  `TauCeti.simplyConnected_two_le_totalRationalBetti_of_pos_totalHomotopicalBetti`,
  `TauCeti.simplyConnected_eval_one_poincarePoly_eq_one_iff`:
  Rational Whitehead--Serre point theorem and elliptic Betti characterizations.
* `TauCeti.isZero_singularHomology_rat_realProjectiveSpace_two`,
  `TauCeti.bettiNumber_rat_realProjectiveSpace_two`,
  `TauCeti.totalRationalBetti_realProjectiveSpace_two`,
  `TauCeti.nontrivial_ratTensor_pi_two_realProjectiveSpace_two`,
  `TauCeti.homotopicalBettiNumber_two_realProjectiveSpace_two`:
  $\mathbb{RP}^2$ sharpness witness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Topology
open scoped TensorProduct Topology.Homotopy

namespace TauCeti
open PaperLib.AlgebraicTopology.RationalHomotopy

/-! ### Part 1: Fiber-Acyclic Serre Fibration Homology Comparison -/

section FiberAcyclicSerreFibration

universe u

/-- Over a division ring `k` (in particular `ℚ`), a Serre fibration whose fibers are
path-connected and `k`-acyclic in positive degrees is a `k`-homology equivalence. -/
theorem isFieldHomologyEquiv_of_serreFibrations_acyclicFiber
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    (k : Type u) [DivisionRing k]
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (hacyc : ∀ (b : B) (q : ℕ), IsZero (((singularHomologyFunctor (ModuleCat.{u} k) (q + 1)).obj
      (ModuleCat.of k k)).obj (p.fiber b))) :
    p.hom.IsFieldHomologyEquiv k := fun n ↦
  TopCat.isIso_singularHomologyMap_of_isZero_fiber hp k n hconn fun b q hq0 _ ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
    exact hacyc b r

end FiberAcyclicSerreFibration

/-! ### Part 2: Rational Acyclicity of Torsion $K(G, 1)$ Spaces -/

section TorsionEilenbergMacLane

/-- **Rational acyclicity of $K(G, 1)$ for locally finite groups.** If $(X, x)$ is an
Eilenberg--Mac Lane space of type $K(G, 1)$ where $G$ is locally finite (in particular finite, or
any torsion abelian group), then $H_{q+1}(X; \mathbb{Q}) = 0$ for every $q \in \mathbb{N}$. No CW,
Hausdorff, or commutativity assumption on $X$ or $G$ is required. -/
theorem isZero_singularHomology_rat_of_isEilenbergMacLaneSpaceOne_torsion
    {G : Type} [Group G] [Group.IsLocallyFinite G]
    {X : Type} [TopologicalSpace X] {x : X}
    (hEM : IsEilenbergMacLaneSpaceOne G X x) (q : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of X)) := by
  obtain ⟨f, hf⟩ := hEM.exists_isWeakHomotopyEquivalence_classifyingSpace
  have hunit : ∀ a : G, IsUnit (orderOf a : ℚ) := fun a ↦
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (orderOf_pos_iff.mpr
      (Group.IsLocallyFinite.isMulTorsion a)).ne')
  have hBG : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (classifyingSpace G))) :=
    ModuleCat.isZero_iff_subsingleton.2
      (subsingleton_classifyingSpace_singularHomology_of_forall_isUnit_orderOf ℚ hunit q)
  have := hf.isIso_singularHomologyMap (ModuleCat.of ℚ ℚ) (q + 1)
  exact hBG.of_iso (@asIso _ _ _ _ _ this).symm

private lemma subsingleton_singularHomology_rat_of_isEilenbergMacLaneSpace_torsion
    {G : Type} [CommGroup G] (htors : ∀ g : G, IsOfFinOrder g)
    {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] {x : X}
    (hEM : IsEilenbergMacLaneSpace G n X x) (i : ℕ) :
    Subsingleton (((singularChains ℚ).obj (TopCat.of X)).homology (i + 1)) := by
  have : Group.IsLocallyFinite G := Group.isLocallyFinite_iff_isMulTorsion.2 htors
  refine (hEM.of_mulEquiv (MulEquiv.multiplicativeAdditive G).symm)
    |>.subsingleton_singularHomology_of_isEilenbergMacLaneSpaceOne ℚ (fun h1 q ↦ ?_) i
  exact ModuleCat.isZero_iff_subsingleton.1
    (isZero_singularHomology_rat_of_isEilenbergMacLaneSpaceOne_torsion
      (isEilenbergMacLaneSpace_one_iff.1
        ((isEilenbergMacLaneSpace_one_iff.2 h1).of_mulEquiv (MulEquiv.multiplicativeAdditive G)))
      q)

end TorsionEilenbergMacLane

/-! ### Part 3: Rational Whitehead--Serre Point Theorem and Elliptic Betti Invariants -/

section WhiteheadSerre

private lemma subsingleton_ratTensor_additive_iff_isOfFinOrder
    {G : Type*} [CommGroup G] :
    Subsingleton (ℚ ⊗[ℤ] Additive G) ↔ ∀ g : G, IsOfFinOrder g := by
  rw [← isAddTorsion_iff_subsingleton_rat_tensorProduct]
  constructor
  · intro h g
    exact isOfFinAddOrder_ofMul_iff.1 (h (Additive.ofMul g))
  · intro h a
    obtain ⟨g, rfl⟩ := Additive.ofMul.surjective a
    exact isOfFinAddOrder_ofMul_iff.2 (h g)

private lemma isZero_singularHomology_of_weakEquiv_left
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (k : Type) [Ring k] (n : ℕ)
    (hX : IsZero (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of X))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of Y)) := by
  have := hf.isIso_singularHomologyMap (ModuleCat.of k k) n
  exact hX.of_iso (@asIso _ _ _ _ _ this).symm

private def weakEquivHomotopyGroupMulEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (n : ℕ) [NeZero n] {x : X} {y : Y} (hxy : f x = y) :
    π_ n X x ≃* π_ n Y y := by
  subst hxy
  exact MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin n) f rfl) (hf.bijective n x)

private lemma isOfFinOrder_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {g : G} (h : IsOfFinOrder (e g)) : IsOfFinOrder g := by
  rw [isOfFinOrder_iff_pow_eq_one] at h ⊢
  obtain ⟨k, hk, hpow⟩ := h
  refine ⟨k, hk, e.injective ?_⟩
  rw [map_pow, map_one, hpow]

private lemma forall_isOfFinOrder_of_nat_eq {X : Type} [TopologicalSpace X] {x : X}
    {a b : ℕ} (hab : a = b) (h : ∀ g : π_ (a + 2) X x, IsOfFinOrder g) :
    ∀ g : π_ (b + 2) X x, IsOfFinOrder g := by
  subst hab
  exact h

private def linearEquiv_of_nat_eq {X : Type} [TopologicalSpace X] {x : X}
    {a b : ℕ} (hab : a = b)
    (e : (ℚ ⊗[ℤ] Additive (π_ (a + 2) X x)) ≃ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (a + 2)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X))) :
    (ℚ ⊗[ℤ] Additive (π_ (b + 2) X x)) ≃ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (b + 2)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)) := by
  subst hab
  exact e

/-- If `X` is a Hausdorff `(m + 1)`-connected space whose `(m + 2)`-th homotopy group is torsion,
then the `(m + 2)`-connected cover projection `X⟨m + 2⟩ → X` is a rational homology equivalence. -/
theorem nConnectedCoverProj_isFieldHomologyEquiv_rat_of_isOfFinOrder
    {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] (x : X) (m : ℕ)
    (hconn : ∀ k, 1 ≤ k → k ≤ m + 1 → Subsingleton (π_ k X x))
    (htors : ∀ g : π_ (m + 2) X x, IsOfFinOrder g) :
    (nConnectedCoverProj (m + 2) (TopCat.of X) x).hom.IsFieldHomologyEquiv ℚ :=
  fun i ↦ isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber ℚ
    (serreFibrations_nConnectedCoverProj (m + 2) (TopCat.of X) x)
    (isEilenbergMacLaneSpace_fiber_nConnectedCoverProj (TopCat.of X) x m
      fun k hk0 hlt ↦ hconn k (Nat.pos_of_ne_zero hk0) (by omega))
    (fun hY ↦ subsingleton_singularHomology_rat_of_isEilenbergMacLaneSpace_torsion htors hY) i

private lemma isZero_singularHomology_rat_of_connected
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {n : ℕ}
    (hX : ∀ k, 1 ≤ k → k ≤ n + 1 → Subsingleton (π_ k X x))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of X)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rcases r with _ | r
  · have h1 : Subsingleton (π_ 1 X x) := hX 1 le_rfl (by omega)
    have hfg : Subsingleton (FundamentalGroup X x) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton_congr.1 h1
    have hab : Subsingleton (Additive (Group.Abelianization (FundamentalGroup X x))) := by
      refine Additive.toMul.subsingleton_congr.mpr ⟨fun a b ↦ ?_⟩
      obtain ⟨g, hg⟩ := Group.Abelianization.exists_eq_ofMul_of (Additive.ofMul a)
      obtain ⟨h, hh⟩ := Group.Abelianization.exists_eq_ofMul_of (Additive.ofMul b)
      exact (congrArg Additive.toMul hg).trans
        ((congrArg Group.Abelianization.of (Subsingleton.elim g h)).trans
          (congrArg Additive.toMul hh).symm)
    have : Subsingleton (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup X x))) :=
      inferInstance
    exact ModuleCat.isZero_iff_subsingleton.2
      (HurewiczOne.rationalHurewiczOneEquiv X x).symm.toEquiv.subsingleton
  · have hlt : ∀ j < r + 2, Subsingleton (HomotopyGroup (Fin j) X x) := fun j hj ↦ by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
      · exact hX j (Nat.pos_of_ne_zero hj0) (by omega)
    have hsub_pi : Subsingleton (π_ (r + 2) X x) := hX (r + 2) (by omega) (by omega)
    have : Subsingleton (Additive (π_ (r + 2) X x)) :=
      Additive.toMul.subsingleton_congr.2 hsub_pi
    have : Subsingleton (ℚ ⊗[ℤ] Additive (π_ (r + 2) X x)) := inferInstance
    exact ModuleCat.isZero_iff_subsingleton.2
      (HomotopyGroup.rationalHurewiczEquiv hlt).symm.toEquiv.subsingleton

private theorem modTorsion_rationalHurewicz_climb
    : ∀ (s r : ℕ) {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] (x : X),
      (∀ k, 1 ≤ k → k ≤ r + 1 → Subsingleton (π_ k X x)) →
      (∀ m < s, ∀ g : π_ (r + m + 2) X x, IsOfFinOrder g) →
      (∀ k, 1 ≤ k → k < r + s + 2 →
        IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of X))) ∧
      Nonempty ((ℚ ⊗[ℤ] Additive (π_ (r + s + 2) X x)) ≃ₗ[ℚ]
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) (r + s + 2)).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of X)))
  | 0, r, X, _, _, _, x, hconn, _ => by
    refine ⟨fun k hk1 hlt ↦ isZero_singularHomology_rat_of_connected hconn hk1 (by omega), ?_⟩
    have hlt : ∀ j < r + 2, Subsingleton (HomotopyGroup (Fin j) X x) := fun j hj ↦ by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
      · exact hconn j (Nat.pos_of_ne_zero hj0) (by omega)
    exact ⟨HomotopyGroup.rationalHurewiczEquiv hlt⟩
  | s + 1, r, X, _, _, _, x, hconn, htors => by
    have htors0 : ∀ g : π_ (r + 2) X x, IsOfFinOrder g := by
      simpa using htors 0 (Nat.zero_lt_succ s)
    have hp_eq : (nConnectedCoverProj (r + 2) (TopCat.of X) x).hom.IsFieldHomologyEquiv ℚ :=
      nConnectedCoverProj_isFieldHomologyEquiv_rat_of_isOfFinOrder x r hconn htors0
    have hY_t2 : T2Space (nConnectedCover (r + 2) (TopCat.of X) x) := inferInstance
    have hY_pc : PathConnectedSpace (nConnectedCover (r + 2) (TopCat.of X) x) :=
      pathConnectedSpace_nConnectedCover (r + 2) (TopCat.of X) x
    have hY_conn : ∀ k, 1 ≤ k → k ≤ (r + 1) + 1 →
        Subsingleton (π_ k (nConnectedCover (r + 2) (TopCat.of X) x)
          (nConnectedCoverBasepoint (r + 2) (TopCat.of X) x)) := fun k hk1 hk2 ↦
      subsingleton_homotopyGroup_nConnectedCover (r + 2) (TopCat.of X) x
        (by omega) (by omega)
    have hY_tors : ∀ m < s, ∀ g : π_ ((r + 1) + m + 2)
        (nConnectedCover (r + 2) (TopCat.of X) x)
        (nConnectedCoverBasepoint (r + 2) (TopCat.of X) x), IsOfFinOrder g := fun m hm g ↦ by
      have hgt : r + 2 < (r + 1) + m + 2 := by omega
      let e := nConnectedCoverHomotopyGroupMulEquiv (r + 2) (TopCat.of X) x
        ((r + 1) + m + 2) hgt
      have hstep : ∀ g' : π_ ((r + 1) + m + 2) X x, IsOfFinOrder g' :=
        forall_isOfFinOrder_of_nat_eq (by omega : r + (m + 1) = (r + 1) + m)
          (htors (m + 1) (by omega))
      exact isOfFinOrder_of_mulEquiv e (hstep (e g))
    obtain ⟨hvan, ⟨eH⟩⟩ := modTorsion_rationalHurewicz_climb s (r + 1)
      (nConnectedCoverBasepoint (r + 2) (TopCat.of X) x) hY_conn hY_tors
    refine ⟨fun k hk1 hlt ↦ ?_, ?_⟩
    · have hYk := hvan k hk1 (by omega)
      exact ModuleCat.isZero_iff_subsingleton.2
        ((hp_eq.singularHomologyLinearEquiv k).symm.toEquiv.subsingleton_congr.2
          (ModuleCat.isZero_iff_subsingleton.1 hYk))
    · have hgt : r + 2 < r + (s + 1) + 2 := by omega
      let ePi := nConnectedCoverHomotopyGroupMulEquiv (r + 2) (TopCat.of X) x
        (r + (s + 1) + 2) hgt
      let eH' := linearEquiv_of_nat_eq (by omega : (r + 1) + s = r + (s + 1)) eH
      exact ⟨ePi.symm.toAdditive.ratTensorEquiv.trans
        (eH'.trans (hp_eq.singularHomologyLinearEquiv (r + (s + 1) + 2)))⟩

private theorem modTorsion_rationalHurewicz_and_vanishing_aux
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) (n : ℕ)
    (htors : ∀ m < n, ∀ g : π_ (m + 2) X x, IsOfFinOrder g) :
    (∀ k, 1 ≤ k → k < n + 2 →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X))) ∧
    Nonempty ((ℚ ⊗[ℤ] Additive (π_ (n + 2) X x)) ≃ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 2)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X))) := by
  let Y := cwApproximation (TopCat.of X) x
  let y : Y := cwApproximationBasepoint (TopCat.of X) x
  let g := cwApproximationMap (TopCat.of X) x
  have hg : g.hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of X) x
  have hbase : g.hom y = x := cwApproximationMap_cwApproximationBasepoint (TopCat.of X) x
  have hY1 : ∀ k, 1 ≤ k → k ≤ 0 + 1 → Subsingleton (π_ k Y y) := fun k hk1 hk2 ↦ by
    obtain rfl : k = 1 := by omega
    have hX1 : Subsingleton (π_ 1 X x) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton_congr.2 inferInstance
    exact (weakEquivHomotopyGroupMulEquiv hg 1 hbase).toEquiv.subsingleton_congr.2 hX1
  have hYtors : ∀ m < n, ∀ a : π_ (0 + m + 2) Y y, IsOfFinOrder a := fun m hm a ↦ by
    let e : π_ (0 + m + 2) Y y ≃* π_ (0 + m + 2) X x :=
      weakEquivHomotopyGroupMulEquiv hg (0 + m + 2) hbase
    have hstep : ∀ b : π_ (0 + m + 2) X x, IsOfFinOrder b :=
      forall_isOfFinOrder_of_nat_eq (by omega : m = 0 + m) (htors m hm)
    exact isOfFinOrder_of_mulEquiv e (hstep (e a))
  obtain ⟨hvan, ⟨eH⟩⟩ := modTorsion_rationalHurewicz_climb n 0 y hY1 hYtors
  have hg_rat : g.hom.IsFieldHomologyEquiv ℚ := hg.isFieldHomologyEquiv ℚ
  refine ⟨fun k hk1 hlt ↦
      isZero_singularHomology_of_weakEquiv_left hg ℚ k (hvan k hk1 (by omega)), ?_⟩
  let ePi : π_ (n + 2) Y y ≃* π_ (n + 2) X x :=
    weakEquivHomotopyGroupMulEquiv hg (n + 2) hbase
  let eH' := linearEquiv_of_nat_eq (by omega : 0 + n = n) eH
  exact ⟨ePi.symm.toAdditive.ratTensorEquiv.trans
    (eH'.trans (hg_rat.singularHomologyLinearEquiv (n + 2)))⟩

/-- **Rational Whitehead--Serre point theorem (rationalized homotopy form).** A simply connected
space `X` has vanishing positive-degree rational homology if and only if all of its higher
rationalized homotopy groups `ℚ ⊗[ℤ] π_{m+2}(X, x)` are trivial. -/
theorem simplyConnected_ratHomology_zero_iff_ratHomotopy_zero
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) :
    (∀ k : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) ↔
    (∀ m : ℕ, Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) := by
  constructor
  · intro hH
    by_contra h
    push Not at h
    classical
    let m₀ := Nat.find h
    have hm₀ : Nontrivial (ℚ ⊗[ℤ] Additive (π_ (m₀ + 2) X x)) := Nat.find_spec h
    have hlt : ∀ m < m₀, ∀ g : π_ (m + 2) X x, IsOfFinOrder g := fun m hm ↦
      subsingleton_ratTensor_additive_iff_isOfFinOrder.1
        (not_nontrivial_iff_subsingleton.1 (Nat.find_min h hm))
    obtain ⟨-, ⟨e⟩⟩ := modTorsion_rationalHurewicz_and_vanishing_aux x m₀ hlt
    have hsubH : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) (m₀ + 2)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :=
      ModuleCat.isZero_iff_subsingleton.1 (hH (m₀ + 1))
    exact not_subsingleton_iff_nontrivial.2 hm₀ e.toEquiv.subsingleton
  · intro hPi k
    have htors : ∀ m, ∀ g : π_ (m + 2) X x, IsOfFinOrder g := fun m ↦
      subsingleton_ratTensor_additive_iff_isOfFinOrder.1 (hPi m)
    exact (modTorsion_rationalHurewicz_and_vanishing_aux x k (fun m _ ↦ htors m)).1
      (k + 1) (Nat.succ_pos k) (Nat.lt_succ_self (k + 1))

/-- For a simply connected space `X` with degreewise finite-dimensional rational homology and
homotopy groups, all positive-degree rational Betti numbers vanish if and only if all homotopical
Betti numbers vanish. -/
theorem simplyConnected_bettiNumber_rat_zero_iff_homotopicalBettiNumber_zero
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hHfin : ∀ n : ℕ, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)))
    (hPifin : ∀ (x : X) (m : ℕ), Module.Finite ℚ (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) :
    (∀ k : ℕ, bettiNumber ℚ X (k + 1) = 0) ↔ (∀ n : ℕ, homotopicalBettiNumber X n = 0) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hH_iff : (∀ k : ℕ, bettiNumber ℚ X (k + 1) = 0) ↔
      (∀ k : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) :=
    forall_congr' fun k ↦ by
      have := hHfin (k + 1)
      rw [bettiNumber_def, Module.finrank_zero_iff, ModuleCat.isZero_iff_subsingleton]
  have hPi_iff : (∀ n : ℕ, homotopicalBettiNumber X n = 0) ↔
      (∀ m : ℕ, Subsingleton (ℚ ⊗[ℤ] Additive (π_ (m + 2) X x))) := by
    constructor
    · intro h m
      have := hPifin x m
      have hm := h (m + 2)
      rw [homotopicalBettiNumber_add_two_eq_finrank x m, Module.finrank_zero_iff] at hm
      exact hm
    · intro h n
      match n with
      | 0 => exact homotopicalBettiNumber_zero X
      | 1 => exact homotopicalBettiNumber_one_eq_zero_of_simplyConnectedSpace X
      | m + 2 =>
        have := h m
        rw [homotopicalBettiNumber_add_two_eq_finrank x m]
        exact Module.finrank_zero_of_subsingleton
  exact hH_iff.trans ((simplyConnected_ratHomology_zero_iff_ratHomotopy_zero x).trans hPi_iff.symm)

/-- **Rational Whitehead--Serre total Betti characterization.** For a simply connected rationally
elliptic space `X`, `totalRationalBetti X = 1` if and only if `totalHomotopicalBetti X = 0`. -/
theorem simplyConnected_totalRationalBetti_eq_one_iff_totalHomotopicalBetti_eq_zero
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (hX : IsRationallyElliptic X) :
    totalRationalBetti X = 1 ↔ totalHomotopicalBetti X = 0 := by
  rw [totalRationalBetti_eq_one_iff hX.hasFiniteRationalHomology,
    totalHomotopicalBetti_eq_zero_iff hX.hasFiniteRationalHomotopy]
  have h1 : (∀ n ≥ 1, bettiNumber ℚ X n = 0) ↔ (∀ k : ℕ, bettiNumber ℚ X (k + 1) = 0) :=
    ⟨fun h k ↦ h (k + 1) (Nat.succ_pos k), fun h n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact h k⟩
  exact h1.trans (simplyConnected_bettiNumber_rat_zero_iff_homotopicalBettiNumber_zero
    hX.hasFiniteRationalHomology.finite fun x m ↦ hX.hasFiniteRationalHomotopy.finite_pi x m)

/-- For a simply connected rationally elliptic space `X`, `totalRationalBetti X = 1` if and only if
every homotopical Betti number vanishes. -/
theorem simplyConnected_totalRationalBetti_eq_one_iff_forall_homotopicalBettiNumber
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (hX : IsRationallyElliptic X) :
    totalRationalBetti X = 1 ↔ ∀ n : ℕ, homotopicalBettiNumber X n = 0 :=
  (simplyConnected_totalRationalBetti_eq_one_iff_totalHomotopicalBetti_eq_zero hX).trans
    (totalHomotopicalBetti_eq_zero_iff hX.hasFiniteRationalHomotopy)

/-- A simply connected rationally elliptic space with positive total homotopical Betti number has
total rational Betti number at least `2`. -/
theorem simplyConnected_two_le_totalRationalBetti_of_pos_totalHomotopicalBetti
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (hX : IsRationallyElliptic X)
    (hpos : 0 < totalHomotopicalBetti X) :
    2 ≤ totalRationalBetti X := by
  have hge1 : 1 ≤ totalRationalBetti X := one_le_totalRationalBetti hX.hasFiniteRationalHomology
  have hne1 : totalRationalBetti X ≠ 1 := fun h1 ↦
    hpos.ne' ((simplyConnected_totalRationalBetti_eq_one_iff_totalHomotopicalBetti_eq_zero hX).1 h1)
  omega

/-- Polynomial `eval 1` form of the Rational Whitehead--Serre characterization for simply connected
rationally elliptic spaces. -/
theorem simplyConnected_eval_one_poincarePoly_eq_one_iff
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (hX : IsRationallyElliptic X) :
    (poincarePoly X).eval 1 = 1 ↔ (homotopicalPoincarePoly X).eval 1 = 0 := by
  rw [eval_one_poincarePoly hX.hasFiniteRationalHomology,
    eval_one_homotopicalPoincarePoly hX.hasFiniteRationalHomotopy]
  exact_mod_cast simplyConnected_totalRationalBetti_eq_one_iff_totalHomotopicalBetti_eq_zero hX

end WhiteheadSerre

/-! ### Part 4: Sharpness Witness on $\mathbb{RP}^2$ -/

section RealProjectiveTwoSharpness

/-- Every positive-degree rational singular homology group of $\mathbb{RP}^2$ vanishes. -/
theorem isZero_singularHomology_rat_realProjectiveSpace_two (k : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of (RealProjectiveSpace 2))) := by
  match k with
  | 0 =>
    have hsub : Subsingleton (ℚ ⧸ (ℚ ∙ (2 : ℚ))) := by
      rw [IsSimpleModule.span_singleton_eq_top ℚ (two_ne_zero : (2 : ℚ) ≠ 0)]
      infer_instance
    exact ModuleCat.isZero_iff_subsingleton.2
      (RealProjectiveSpace.singularHomologyLinearEquivOfOdd (N := 2) ℚ odd_one
        (by omega)).toEquiv.subsingleton
  | 1 =>
    exact RealProjectiveSpace.isZero_singularHomology_of_even (N := 2) ℚ
      (isRegular_iff_ne_zero.2 two_ne_zero).right even_two two_ne_zero
  | k + 2 =>
    exact RealProjectiveSpace.isZero_singularHomology_of_lt (N := 2) ℚ (by omega)

/-- The rational Betti numbers of $\mathbb{RP}^2$ are $b_0(\mathbb{RP}^2; \mathbb{Q}) = 1$ and
$b_n(\mathbb{RP}^2; \mathbb{Q}) = 0$ for all $n \ge 1$. -/
@[simp]
theorem bettiNumber_rat_realProjectiveSpace_two (n : ℕ) :
    bettiNumber ℚ (RealProjectiveSpace 2) n = if n = 0 then 1 else 0 := by
  rw [bettiNumber_def,
    RealProjectiveSpace.finrank_singularHomology_of_two_ne_zero (N := 2)
      (two_ne_zero : (2 : ℚ) ≠ 0) n]
  have hnotodd : ¬ Odd (2 : ℕ) := Nat.not_odd_iff_even.2 even_two
  simp [hnotodd]

/-- The total rational Betti number of $\mathbb{RP}^2$ is $1$. -/
@[simp]
theorem totalRationalBetti_realProjectiveSpace_two :
    totalRationalBetti (RealProjectiveSpace 2) = 1 := by
  rw [totalRationalBetti_def]
  have hsupp : Function.support (bettiNumber ℚ (RealProjectiveSpace 2)) ⊆ ({0} : Finset ℕ) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra h0
    exact hn (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp

private def ratTensorPiTwoRealProjectiveSpaceTwoEquiv
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (ℚ ⊗[ℤ] Additive (π_ 2 (RealProjectiveSpace 2) (RealProjectiveSpace.mk 2 v))) ≃ₗ[ℚ] ℚ :=
  let hcov : IsCoveringMap (RealProjectiveSpace.mk 2) := RealProjectiveSpace.isCoveringMap_mk 2
  let eCov : π_ 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v ≃*
      π_ 2 (RealProjectiveSpace 2) (RealProjectiveSpace.mk 2 v) :=
    hcov.homotopyGroupPiMulEquiv v 0
  let eSph : Additive (π_ 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v) ≃+ ℤ :=
    homotopyGroupSphereAddEquiv (n := 0) (EuclideanSpace.basisFun (Fin 3) ℝ) v
  (eCov.symm.toAdditive.trans eSph).ratTensorEquiv.trans TensorProduct.ratTensorIntEquiv

/-- At every basepoint $x \in \mathbb{RP}^2$, the rationalized second homotopy group
$\mathbb{Q} \otimes_{\mathbb{Z}} \pi_2(\mathbb{RP}^2, x)$ is nontrivial (isomorphic to
$\mathbb{Q}$). Together with `isZero_singularHomology_rat_realProjectiveSpace_two`, this shows that
simple connectedness is essential in `simplyConnected_ratHomology_zero_iff_ratHomotopy_zero`. -/
theorem nontrivial_ratTensor_pi_two_realProjectiveSpace_two (x : RealProjectiveSpace 2) :
    Nontrivial (ℚ ⊗[ℤ] Additive (π_ 2 (RealProjectiveSpace 2) x)) := by
  obtain ⟨v, rfl⟩ := RealProjectiveSpace.mk_surjective 2 x
  let eQ := ratTensorPiTwoRealProjectiveSpaceTwoEquiv v
  exact ⟨⟨eQ.symm 0, eQ.symm 1, fun h ↦ zero_ne_one (eQ.symm.injective h)⟩⟩

/-- The second homotopical Betti number of $\mathbb{RP}^2$ equals $1$. -/
@[simp]
theorem homotopicalBettiNumber_two_realProjectiveSpace_two :
    homotopicalBettiNumber (RealProjectiveSpace 2) 2 = 1 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  rw [homotopicalBettiNumber_add_two_eq_finrank (RealProjectiveSpace.mk 2 v) 0]
  exact (ratTensorPiTwoRealProjectiveSpaceTwoEquiv v).finrank_eq.trans (Module.finrank_self ℚ)

end RealProjectiveTwoSharpness

end TauCeti
