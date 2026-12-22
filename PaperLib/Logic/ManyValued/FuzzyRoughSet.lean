/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ManyValued.GeneratedImplication
public import Mathlib.Order.Closure

/-!
# Fuzzy Approximation Spaces and Radzikowska–Kerre Fuzzy Rough Operators

This module develops fuzzy binary relations on arbitrary universes and the lower and upper fuzzy
approximation operators parameterized by a triangular norm and a fuzzy implication on
`unitInterval`. All results are proved unconditionally under standard Lean axioms.

1. **Joint left-continuity of triangular norms and $N$-duality**: equivalence of joint
   left-continuity on $[0, 1]^2$, sectionwise left-continuity (`IsLeftContinuousSecond`), and
   residuation (`TNorm.IsResiduated`), together with general $N$-duality between triangular norms
   and conorms with respect to an involutive negation.
2. **Fuzzy approximation spaces**: reflexive, symmetric, and $T$-transitive fuzzy binary relations,
   $T$-quasiorders, $T$-similarity relations, and min-similarity relations.
3. **Radzikowska–Kerre lower and upper fuzzy approximations**: monotonicity, reflexivity bounds,
   lattice meet/join preservation, duality for involutive residual and $(S, N)$-implications,
   idempotence over $T$-quasiorders for left-continuous triangular norms, closure/interior operator
   packaging, and sharpness counterexamples when left-continuity or reflexivity is dropped.

## Main definitions

* `TNorm.IsLeftContinuous`: joint left-continuity of a triangular norm on $[0, 1]^2$.
* `FuzzyRoughSet.IsNegationDual`, `FuzzyRoughSet.strongNegationOrderIso`: $N$-duality between
  binary operations on $[0, 1]$ and the order-anti-isomorphism
  $[0, 1] \simeq_o [0, 1]^{\mathrm{od}}$ induced by an involutive fuzzy negation.
* `FuzzyRoughSet.IsITMLImplication`: involutive residual implication pairs $(T, R_T)$.
* `FuzzyRoughSet.IsFuzzyReflexive`, `FuzzyRoughSet.IsFuzzySymmetric`,
  `FuzzyRoughSet.IsTTransitive`, `FuzzyRoughSet.IsTQuasiorder`, `FuzzyRoughSet.IsTSimilarity`,
  `FuzzyRoughSet.IsSimilarity`: fuzzy binary relation classes on an arbitrary universe `U`.
* `FuzzyRoughSet.fuzzyLowerApprox`, `FuzzyRoughSet.fuzzyUpperApprox`,
  `FuzzyRoughSet.fuzzyUpperClosureOperator`, `FuzzyRoughSet.fuzzyLowerDualClosureOperator`:
  Radzikowska–Kerre lower and upper fuzzy approximation operators and their closure/interior
  packaging.

## Main results

* `TNorm.isLeftContinuous_iff_isLeftContinuousSecond`, `TNorm.isLeftContinuous_iff_isResiduated`,
  `TNorm.isLeftContinuous_tfae`, `TNorm.isLeftContinuous_of_continuous`: characterization of joint
  left-continuity via sectionwise left-continuity and residuation.
* `FuzzyRoughSet.isNegationDual_godel`, `FuzzyRoughSet.map_iSup_of_involutive`,
  `FuzzyRoughSet.map_iInf_of_involutive`, `FuzzyRoughSet.isITMLImplication_lukasiewicz`: negation
  duality and Łukasiewicz ITML witness.
* `FuzzyRoughSet.IsSimilarity.isTSimilarity`, `FuzzyRoughSet.fuzzyLowerApprox_inf`,
  `FuzzyRoughSet.fuzzyUpperApprox_sup`, `FuzzyRoughSet.fuzzyUpperApprox_iSup`,
  `FuzzyRoughSet.fuzzyLowerApprox_resid_iInf`,
  `FuzzyRoughSet.fuzzyLowerApprox_anImplication_iInf`: relation hierarchy and lattice/complete
  lattice preservation.
* `FuzzyRoughSet.neg_fuzzyUpperApprox_itml`, `FuzzyRoughSet.neg_fuzzyLowerApprox_itml`,
  `FuzzyRoughSet.neg_fuzzyUpperApprox_anImplication`,
  `FuzzyRoughSet.neg_fuzzyLowerApprox_anImplication`: Radzikowska–Kerre De Morgan duality.
* `FuzzyRoughSet.fuzzyUpperApprox_idem`, `FuzzyRoughSet.fuzzyLowerApprox_resid_idem`,
  `FuzzyRoughSet.fuzzyLowerApprox_anImplication_idem`,
  `FuzzyRoughSet.exists_fuzzyUpperApprox_not_idem_drastic`,
  `FuzzyRoughSet.exists_fuzzyUpperApprox_not_idem_nonreflexive`: idempotence over $T$-quasiorders
  and sharpness obstructions.

## References

* D. Dubois and H. Prade, *Rough fuzzy sets and fuzzy rough sets*, Internat. J. General Systems
  **17** (1990), no. 2–3, 191–209.
* A. M. Radzikowska and E. E. Kerre, *A comparative study of fuzzy rough sets*, Fuzzy Sets and
  Systems **126** (2002), no. 2, 137–155, `doi:10.1016/s0165-0114(01)00032-x`.
* M. De Cock, C. Cornelis, and E. E. Kerre, *Fuzzy rough sets: beyond the obvious*, Proc. IEEE
  Internat. Conf. Fuzzy Systems (FUZZ-IEEE 2004), vol. 1, 103–108.
* M. De Cock, C. Cornelis, and E. E. Kerre, *Fuzzy rough sets: the forgotten step*, IEEE Trans.
  Fuzzy Systems **15** (2007), no. 1, 121–130.
* J.-S. Mi and W.-Z. Wu, *An axiomatic characterization of a fuzzy generalization of rough sets*,
  Information Sciences **160** (2004), 235–249.
* E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Trends in Logic, Kluwer Academic
  Publishers, 2000, `doi:10.1007/978-94-015-9540-7`.
* G. Gierz et al., *A Compendium of Continuous Lattices*, Springer-Verlag, 1980,
  ISBN 3-540-10111-X.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/CBO9780511809088`, ISBN 0-521-78451-4.
* Dávid Gégény, Sándor Radeleczki, *On the lattice of fuzzy rough sets*, arXiv:2309.04280 (2023)
  (source licensed under CC BY 4.0).

## Tags

fuzzy rough sets, triangular norms, left-continuity, residual implications, closure operators
-/

public section

open scoped unitInterval

namespace TNorm

/-- A triangular norm $T$ on $[0, 1]$ is jointly left-continuous if $(u, v) \mapsto T(u, v)$ is
continuous within $(-\infty, x] \times (-\infty, y]$ at every point $(x, y) \in [0, 1]^2$. -/
def IsLeftContinuous (T : TNorm) : Prop :=
  ∀ p : I × I, ContinuousWithinAt (fun q : I × I ↦ T q.1 q.2) (Set.Iic p) p

/-- Unapplied definitional unfolding of `TNorm.IsLeftContinuous`. -/
lemma isLeftContinuous_def (T : TNorm) :
    T.IsLeftContinuous ↔
      ∀ p : I × I, ContinuousWithinAt (fun q : I × I ↦ T q.1 q.2) (Set.Iic p) p := by rfl

/-- Definitional unfolding of `TNorm.IsLeftContinuous`. -/
@[simp, grind =]
lemma isLeftContinuous_iff {T : TNorm} :
    T.IsLeftContinuous ↔
      ∀ p : I × I, ContinuousWithinAt (fun q : I × I ↦ T q.1 q.2) (Set.Iic p) p := by rfl

private lemma sSup_Iio_eq_self (y : I) : sSup (Set.Iio y) = y := by
  refine le_antisymm (sSup_le fun z hz ↦ hz.le) (le_of_forall_lt fun w hw ↦ ?_)
  obtain ⟨z, hwz, hzy⟩ := exists_between hw
  exact hwz.trans_le (le_sSup hzy)

private lemma pos_right_of_lt_apply {T : TNorm} {r x y : I} (h : r < T x y) : 0 < y := by
  by_contra hle
  have hy : y = 0 := le_antisymm (not_lt.mp hle) (unitInterval.nonneg y)
  rw [hy, T.zero_right] at h
  exact (unitInterval.nonneg r).not_gt h

private lemma exists_lt_of_lt_apply_leftContinuousSecond {T : TNorm}
    (hc : IsLeftContinuousSecond T) {r x y : I} (h : r < T x y) : ∃ y' < y, r < T x y' := by
  have hy0 : 0 < y := pos_right_of_lt_apply h
  have hsup : T x y = sSup (T x '' Set.Iio y) := by
    conv_lhs => rw [← sSup_Iio_eq_self y]
    exact hc.map_sSup T.mono_right x ⟨0, hy0⟩
  obtain ⟨_, ⟨y', hy'y, rfl⟩, hry'⟩ := lt_sSup_iff.mp (hsup ▸ h)
  exact ⟨y', hy'y, hry'⟩

/-- Joint left-continuity of a triangular norm on $[0, 1]^2$ is equivalent to sectionwise
left-continuity in its second variable (`IsLeftContinuousSecond`). -/
theorem isLeftContinuous_iff_isLeftContinuousSecond {T : TNorm} :
    T.IsLeftContinuous ↔ IsLeftContinuousSecond T := by
  refine ⟨fun h x y ↦ ?_, fun hc ⟨x, y⟩ ↦ ?_⟩
  · have hmap : ContinuousWithinAt (fun z : I ↦ (x, z)) (Set.Iic y) y :=
      (continuous_const.prodMk continuous_id).continuousWithinAt
    have hmaps : Set.MapsTo (fun z : I ↦ (x, z)) (Set.Iic y) (Set.Iic (x, y)) :=
      fun z hz ↦ ⟨le_rfl, hz⟩
    exact (h (x, y)).comp hmap hmaps
  · rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · change r < T x y at hr
      obtain ⟨y', hy'y, hry'⟩ := exists_lt_of_lt_apply_leftContinuousSecond hc hr
      obtain ⟨x', hx'x, hrx'y'⟩ :=
        exists_lt_of_lt_apply_leftContinuousSecond hc (T.comm x y' ▸ hry')
      rw [T.comm y' x'] at hrx'y'
      have hopen : Set.Ioi x' ×ˢ Set.Ioi y' ∈ nhds (x, y) :=
        (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hx'x, hy'y⟩
      filter_upwards [nhdsWithin_le_nhds hopen] with q hq
      exact hrx'y'.trans_le (T.mono hq.1.le hq.2.le)
    · exact eventually_nhdsWithin_of_forall fun q hq ↦ (T.mono hq.1 hq.2).trans_lt hr

/-- A triangular norm on $[0, 1]$ is jointly left-continuous if and only if it is residuated. -/
theorem isLeftContinuous_iff_isResiduated {T : TNorm} :
    T.IsLeftContinuous ↔ T.IsResiduated :=
  isLeftContinuous_iff_isLeftContinuousSecond.trans T.isResiduated_iff_isLeftContinuousSecond.symm

/-- For any triangular norm $T$ on $[0, 1]$, joint left-continuity on $[0, 1]^2$, sectionwise
left-continuity in the second variable, and residuation are equivalent. -/
theorem isLeftContinuous_tfae (T : TNorm) :
    [T.IsLeftContinuous, IsLeftContinuousSecond T, T.IsResiduated].TFAE := by
  tfae_have 1 ↔ 2 := isLeftContinuous_iff_isLeftContinuousSecond
  tfae_have 2 ↔ 3 := T.isResiduated_iff_isLeftContinuousSecond.symm
  tfae_finish

/-- Every jointly continuous triangular norm is jointly left-continuous. -/
theorem isLeftContinuous_of_continuous {T : TNorm}
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) : T.IsLeftContinuous :=
  isLeftContinuous_iff_isLeftContinuousSecond.mpr (isLeftContinuousSecond_of_continuous hT)

/-- The Gödel (minimum) t-norm is jointly left-continuous. -/
theorem isLeftContinuous_godel : TNorm.godel.IsLeftContinuous :=
  isLeftContinuous_of_continuous TNorm.continuous_godel

/-- The product t-norm is jointly left-continuous. -/
theorem isLeftContinuous_product : TNorm.product.IsLeftContinuous :=
  isLeftContinuous_of_continuous TNorm.continuous_product

/-- The Łukasiewicz t-norm is jointly left-continuous. -/
theorem isLeftContinuous_lukasiewicz : TNorm.lukasiewicz.IsLeftContinuous :=
  isLeftContinuous_of_continuous TNorm.continuous_lukasiewicz

/-- The nilpotent minimum t-norm is jointly left-continuous despite failing continuity. -/
theorem isLeftContinuous_nilpotentMin : TNorm.nilpotentMin.IsLeftContinuous :=
  isLeftContinuous_iff_isResiduated.mpr TNorm.isResiduated_nilpotentMin

/-- The drastic t-norm is not left-continuous. -/
theorem not_isLeftContinuous_drastic : ¬ TNorm.drastic.IsLeftContinuous :=
  mt isLeftContinuous_iff_isResiduated.mp TNorm.not_isResiduated_drastic

/-- Jointly left-continuous triangular norms distribute over arbitrary indexed suprema in the
second argument. -/
theorem IsLeftContinuous.map_iSup_right {ι : Sort*} {T : TNorm} (hT : T.IsLeftContinuous)
    (a : I) (f : ι → I) : T a (⨆ i, f i) = ⨆ i, T a (f i) :=
  (isLeftContinuous_iff_isResiduated.mp hT).map_iSup_right a f

/-- Jointly left-continuous triangular norms distribute over arbitrary indexed suprema in the
first argument. -/
theorem IsLeftContinuous.map_iSup_left {ι : Sort*} {T : TNorm} (hT : T.IsLeftContinuous)
    (f : ι → I) (b : I) : T (⨆ i, f i) b = ⨆ i, T (f i) b :=
  (isLeftContinuous_iff_isResiduated.mp hT).map_iSup_left f b

end TNorm

namespace FuzzyRoughSet

section OperationsAndDuality

variable {N : I → I} {T : TNorm}

/-- Given a unary map $N : [0, 1] \to [0, 1]$ and binary operations $A, B : [0, 1]^2 \to [0, 1]$,
$A$ and $B$ form an $N$-dual pair if $N(B(x, y)) = A(N(x), N(y))$ for all $x, y \in [0, 1]$. -/
def IsNegationDual (N : I → I) (A B : I → I → I) : Prop :=
  ∀ x y : I, N (B x y) = A (N x) (N y)

/-- Definitional unfolding of `FuzzyRoughSet.IsNegationDual`. -/
@[simp, grind =]
lemma isNegationDual_iff {A B : I → I → I} :
    IsNegationDual N A B ↔ ∀ x y : I, N (B x y) = A (N x) (N y) := by rfl

/-- When $N$ is involutive, $N$-duality $N(B(x, y)) = A(N(x), N(y))$ implies the dual De Morgan law
$N(A(x, y)) = B(N(x), N(y))$. -/
theorem IsNegationDual.map_left {A B : I → I → I} (h : IsNegationDual N A B)
    (hN : Function.Involutive N) (x y : I) : N (A x y) = B (N x) (N y) := by
  have key := h (N x) (N y)
  rw [hN x, hN y] at key
  exact hN.injective (by rw [key, hN])

/-- With respect to the standard negation $\sigma(x) = 1 - x$, `IsNegationDual` coincides with
`IsDualTSNorm`. -/
theorem isNegationDual_symm_iff {A B : I → I → I} :
    IsNegationDual unitInterval.symm A B ↔ IsDualTSNorm A B := by
  simp only [isNegationDual_iff, isDualTSNorm_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · exact unitInterval.symm_involutive.injective (by rw [h, unitInterval.symm_symm])
  · rw [h, unitInterval.symm_symm]

/-- For every antitone map $N : [0, 1] \to [0, 1]$ (in particular every fuzzy negation), the
minimum t-norm `TNorm.godel` and maximum t-conorm `SNorm.godel` form an $N$-dual pair. -/
theorem isNegationDual_godel (hN : Antitone N) :
    IsNegationDual N TNorm.godel SNorm.godel := fun x y ↦ by
  rw [SNorm.godel_apply, TNorm.godel_apply]
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, min_eq_right (hN hxy)]
  · rw [max_eq_left hyx, min_eq_left (hN hyx)]

/-- An involutive fuzzy negation induces an order-anti-isomorphism
$[0, 1] \simeq_o [0, 1]^{\mathrm{od}}$. -/
def strongNegationOrderIso (N : I → I) (hN : IsFuzzyNegation N)
    (hinv : Function.Involutive N) : I ≃o Iᵒᵈ where
  toEquiv := hinv.toPerm N
  map_rel_iff' := by
    intro a b
    change N b ≤ N a ↔ a ≤ b
    exact ⟨fun h ↦ by simpa only [hinv a, hinv b] using hN.antitone h, fun h ↦ hN.antitone h⟩

/-- Pointwise evaluation of `FuzzyRoughSet.strongNegationOrderIso`. -/
@[simp, grind =]
lemma strongNegationOrderIso_apply (N : I → I) (hN : IsFuzzyNegation N)
    (hinv : Function.Involutive N) (x : I) :
    OrderDual.ofDual (strongNegationOrderIso N hN hinv x) = N x := by rfl

/-- Every involutive fuzzy negation turns indexed suprema into indexed infima. -/
theorem map_iSup_of_involutive {ι : Sort*} (hN : IsFuzzyNegation N)
    (hinv : Function.Involutive N) (g : ι → I) : N (⨆ i, g i) = ⨅ i, N (g i) :=
  (strongNegationOrderIso N hN hinv).map_iSup g

/-- Every involutive fuzzy negation turns indexed infima into indexed suprema. -/
theorem map_iInf_of_involutive {ι : Sort*} (hN : IsFuzzyNegation N)
    (hinv : Function.Involutive N) (g : ι → I) : N (⨅ i, g i) = ⨆ i, N (g i) :=
  (strongNegationOrderIso N hN hinv).map_iInf g

/-- An ITML-implicator is the residual implication of a left-continuous triangular norm whose
induced natural negation $x \mapsto I(x, 0)$ is involutive. -/
def IsITMLImplication (T : TNorm) (J : I → I → I) : Prop :=
  T.IsLeftContinuous ∧ J = T.resid ∧ Function.Involutive (naturalNegation J)

/-- Definitional unfolding of `FuzzyRoughSet.IsITMLImplication`. -/
@[simp, grind =]
lemma isITMLImplication_iff {J : I → I → I} :
    IsITMLImplication T J ↔
      T.IsLeftContinuous ∧ J = T.resid ∧ Function.Involutive (naturalNegation J) := by rfl

/-- The Łukasiewicz t-norm and Łukasiewicz implication form a canonical ITML-implicator pair. -/
theorem isITMLImplication_lukasiewicz :
    IsITMLImplication TNorm.lukasiewicz TNorm.lukasiewicz.resid := by
  refine ⟨TNorm.isLeftContinuous_lukasiewicz, rfl, fun x ↦ ?_⟩
  have hneg : ∀ z : I, naturalNegation TNorm.lukasiewicz.resid z = unitInterval.symm z := by
    intro z
    rw [naturalNegation_apply, TNorm.resid_lukasiewicz]
    refine Subtype.ext ?_
    rw [coe_lukasiewiczImplication, unitInterval.coe_symm_eq, Set.Icc.coe_zero, add_zero,
      min_eq_right (sub_le_self 1 (unitInterval.nonneg z))]
  rw [hneg, hneg, unitInterval.symm_symm]

end OperationsAndDuality

section FuzzyRelations

variable {U : Type*}

/-- A fuzzy binary relation $\theta : U \to U \to [0, 1]$ is reflexive if $\theta(x, x) = 1$ for
all $x \in U$. -/
def IsFuzzyReflexive (θ : U → U → I) : Prop := ∀ x : U, θ x x = 1

/-- Definitional unfolding of `FuzzyRoughSet.IsFuzzyReflexive`. -/
@[simp, grind =]
lemma isFuzzyReflexive_iff {θ : U → U → I} : IsFuzzyReflexive θ ↔ ∀ x : U, θ x x = 1 := by rfl

/-- A fuzzy binary relation $\theta : U \to U \to [0, 1]$ is symmetric if
$\theta(x, y) = \theta(y, x)$ for all $x, y \in U$. -/
def IsFuzzySymmetric (θ : U → U → I) : Prop := ∀ x y : U, θ x y = θ y x

/-- Definitional unfolding of `FuzzyRoughSet.IsFuzzySymmetric`. -/
@[simp, grind =]
lemma isFuzzySymmetric_iff {θ : U → U → I} :
    IsFuzzySymmetric θ ↔ ∀ x y : U, θ x y = θ y x := by rfl

/-- Given a binary operation $T$ on $[0, 1]$, a fuzzy relation $\theta$ on $U$ is $T$-transitive if
$T(\theta(x, y), \theta(y, z)) \le \theta(x, z)$ for all $x, y, z \in U$. -/
def IsTTransitive (T : I → I → I) (θ : U → U → I) : Prop :=
  ∀ x y z : U, T (θ x y) (θ y z) ≤ θ x z

/-- Definitional unfolding of `FuzzyRoughSet.IsTTransitive`. -/
@[simp, grind =]
lemma isTTransitive_iff {T : I → I → I} {θ : U → U → I} :
    IsTTransitive T θ ↔ ∀ x y z : U, T (θ x y) (θ y z) ≤ θ x z := by rfl

/-- A fuzzy relation $\theta$ is a $T$-quasiorder if it is reflexive and $T$-transitive. -/
def IsTQuasiorder (T : I → I → I) (θ : U → U → I) : Prop :=
  IsFuzzyReflexive θ ∧ IsTTransitive T θ

/-- Definitional unfolding of `FuzzyRoughSet.IsTQuasiorder`. -/
@[simp, grind =]
lemma isTQuasiorder_iff {T : I → I → I} {θ : U → U → I} :
    IsTQuasiorder T θ ↔ IsFuzzyReflexive θ ∧ IsTTransitive T θ := by rfl

/-- A fuzzy relation $\theta$ is a $T$-similarity relation if it is reflexive, symmetric, and
$T$-transitive. -/
def IsTSimilarity (T : I → I → I) (θ : U → U → I) : Prop :=
  IsFuzzyReflexive θ ∧ IsFuzzySymmetric θ ∧ IsTTransitive T θ

/-- Definitional unfolding of `FuzzyRoughSet.IsTSimilarity`. -/
@[simp, grind =]
lemma isTSimilarity_iff {T : I → I → I} {θ : U → U → I} :
    IsTSimilarity T θ ↔ IsFuzzyReflexive θ ∧ IsFuzzySymmetric θ ∧ IsTTransitive T θ := by rfl

/-- Every $T$-similarity relation is a $T$-quasiorder. -/
lemma IsTSimilarity.isTQuasiorder {T : I → I → I} {θ : U → U → I} (hθ : IsTSimilarity T θ) :
    IsTQuasiorder T θ := ⟨hθ.1, hθ.2.2⟩

/-- A fuzzy similarity relation (min-similarity relation) is a `TNorm.godel`-similarity relation. -/
def IsSimilarity (θ : U → U → I) : Prop := IsTSimilarity TNorm.godel θ

/-- Definitional unfolding of `FuzzyRoughSet.IsSimilarity`. -/
@[simp, grind =]
lemma isSimilarity_iff {θ : U → U → I} :
    IsSimilarity θ ↔ IsTSimilarity TNorm.godel θ := by rfl

/-- Since `TNorm.godel` ($\min$) dominates every triangular norm, every fuzzy similarity relation
is a $T$-similarity relation for every `T : TNorm`. -/
theorem IsSimilarity.isTSimilarity {θ : U → U → I} (hθ : IsSimilarity θ) (T : TNorm) :
    IsTSimilarity T θ :=
  ⟨hθ.1, hθ.2.1, fun x y z ↦
    (T.le_min (θ x y) (θ y z)).trans (TNorm.godel_apply _ _ ▸ hθ.2.2 x y z)⟩

/-- Every fuzzy similarity relation is a $T$-quasiorder for every `T : TNorm`. -/
theorem IsSimilarity.isTQuasiorder {θ : U → U → I} (hθ : IsSimilarity θ) (T : TNorm) :
    IsTQuasiorder T θ := (hθ.isTSimilarity T).isTQuasiorder

end FuzzyRelations

noncomputable section Approximations

variable {U : Type*}

/-- The Radzikowska–Kerre fuzzy lower approximation
$\underline{\theta}_J(f)(x) = \bigwedge_{y \in U} J(\theta(x, y), f(y))$. -/
def fuzzyLowerApprox (J : I → I → I) (θ : U → U → I) (f : U → I) (x : U) : I :=
  ⨅ y : U, J (θ x y) (f y)

/-- Unapplied definitional unfolding of `FuzzyRoughSet.fuzzyLowerApprox`. -/
lemma fuzzyLowerApprox_def (J : I → I → I) (θ : U → U → I) (f : U → I) :
    fuzzyLowerApprox J θ f = fun x ↦ ⨅ y : U, J (θ x y) (f y) := by rfl

/-- Pointwise evaluation of `FuzzyRoughSet.fuzzyLowerApprox`. -/
@[simp, grind =]
lemma fuzzyLowerApprox_apply (J : I → I → I) (θ : U → U → I) (f : U → I) (x : U) :
    fuzzyLowerApprox J θ f x = ⨅ y : U, J (θ x y) (f y) := by rfl

/-- Set-infimum representation
$\underline{\theta}_J(f)(x) = \inf \{J(\theta(x, y), f(y)) \mid y \in U\}$. -/
lemma fuzzyLowerApprox_eq_sInf (J : I → I → I) (θ : U → U → I) (f : U → I) (x : U) :
    fuzzyLowerApprox J θ f x = sInf (Set.range fun y : U ↦ J (θ x y) (f y)) := by
  rw [fuzzyLowerApprox_apply, sInf_range]

/-- The Radzikowska–Kerre fuzzy upper approximation
$\overline{\theta}_T(f)(x) = \bigvee_{y \in U} T(\theta(x, y), f(y))$. -/
def fuzzyUpperApprox (T : I → I → I) (θ : U → U → I) (f : U → I) (x : U) : I :=
  ⨆ y : U, T (θ x y) (f y)

/-- Unapplied definitional unfolding of `FuzzyRoughSet.fuzzyUpperApprox`. -/
lemma fuzzyUpperApprox_def (T : I → I → I) (θ : U → U → I) (f : U → I) :
    fuzzyUpperApprox T θ f = fun x ↦ ⨆ y : U, T (θ x y) (f y) := by rfl

/-- Pointwise evaluation of `FuzzyRoughSet.fuzzyUpperApprox`. -/
@[simp, grind =]
lemma fuzzyUpperApprox_apply (T : I → I → I) (θ : U → U → I) (f : U → I) (x : U) :
    fuzzyUpperApprox T θ f x = ⨆ y : U, T (θ x y) (f y) := by rfl

/-- Set-supremum representation
$\overline{\theta}_T(f)(x) = \sup \{T(\theta(x, y), f(y)) \mid y \in U\}$. -/
lemma fuzzyUpperApprox_eq_sSup (T : I → I → I) (θ : U → U → I) (f : U → I) (x : U) :
    fuzzyUpperApprox T θ f x = sSup (Set.range fun y : U ↦ T (θ x y) (f y)) := by
  rw [fuzzyUpperApprox_apply, sSup_range]

/-- Pointwise lower bound $\underline{\theta}_J(f)(x) \le J(\theta(x, y), f(y))$. -/
lemma fuzzyLowerApprox_le_apply (J : I → I → I) (θ : U → U → I) (f : U → I) (x y : U) :
    fuzzyLowerApprox J θ f x ≤ J (θ x y) (f y) := by
  rw [fuzzyLowerApprox_apply]; exact iInf_le _ y

/-- Pointwise upper bound $T(\theta(x, y), f(y)) \le \overline{\theta}_T(f)(x)$. -/
lemma apply_le_fuzzyUpperApprox (T : I → I → I) (θ : U → U → I) (f : U → I) (x y : U) :
    T (θ x y) (f y) ≤ fuzzyUpperApprox T θ f x := by
  rw [fuzzyUpperApprox_apply]; exact le_iSup (fun z ↦ T (θ x z) (f z)) y

/-- When $J$ is monotone in its second variable, `fuzzyLowerApprox J θ` is order-preserving. -/
theorem fuzzyLowerApprox_mono {J : I → I → I} (hJ : ∀ a, Monotone (J a)) (θ : U → U → I) :
    Monotone (fuzzyLowerApprox J θ) :=
  fun _ _ hfg x ↦ iInf_mono fun y ↦ hJ (θ x y) (hfg y)

/-- When $T$ is monotone in its second variable, `fuzzyUpperApprox T θ` is order-preserving. -/
theorem fuzzyUpperApprox_mono {T : I → I → I} (hT : ∀ a, Monotone (T a)) (θ : U → U → I) :
    Monotone (fuzzyUpperApprox T θ) :=
  fun _ _ hfg x ↦ iSup_mono fun y ↦ hT (θ x y) (hfg y)

/-- For a reflexive fuzzy relation $\theta$ and border implicator $J$ (`HasLeftNeutrality J`),
$\underline{\theta}_J(f) \le f$. -/
theorem fuzzyLowerApprox_le_self {J : I → I → I} (hb : HasLeftNeutrality J) {θ : U → U → I}
    (hθ : IsFuzzyReflexive θ) (f : U → I) : fuzzyLowerApprox J θ f ≤ f := fun x ↦ by
  calc
    fuzzyLowerApprox J θ f x ≤ J (θ x x) (f x) := fuzzyLowerApprox_le_apply J θ f x x
    _ = f x := by rw [hθ x, hasLeftNeutrality_iff.mp hb (f x)]

/-- For a reflexive fuzzy relation $\theta$ and triangular norm $T$,
$f \le \overline{\theta}_T(f)$. -/
theorem self_le_fuzzyUpperApprox (T : TNorm) {θ : U → U → I} (hθ : IsFuzzyReflexive θ)
    (f : U → I) : f ≤ fuzzyUpperApprox T θ f := fun x ↦ by
  calc
    f x = T (θ x x) (f x) := by rw [hθ x, T.one_left]
    _ ≤ fuzzyUpperApprox T θ f x := apply_le_fuzzyUpperApprox T θ f x x

/-- For a reflexive fuzzy relation, a border implicator $J$, and a t-norm $T$,
$\underline{\theta}_J(f) \le \overline{\theta}_T(f)$. -/
theorem fuzzyLowerApprox_le_fuzzyUpperApprox (T : TNorm) {J : I → I → I}
    (hb : HasLeftNeutrality J) {θ : U → U → I} (hθ : IsFuzzyReflexive θ) (f : U → I) :
    fuzzyLowerApprox J θ f ≤ fuzzyUpperApprox T θ f :=
  (fuzzyLowerApprox_le_self hb hθ f).trans (self_le_fuzzyUpperApprox T hθ f)

/-- For any fuzzy implication $J$, the lower approximation of the top fuzzy set is $\top$. -/
theorem fuzzyLowerApprox_top_of_isFuzzyImplication {J : I → I → I} (hJ : IsFuzzyImplication J)
    (θ : U → U → I) : fuzzyLowerApprox J θ ⊤ = ⊤ := by
  funext x
  rw [Pi.top_apply, fuzzyLowerApprox_apply]
  exact top_le_iff.mp (le_iInf fun y ↦ by change 1 ≤ J (θ x y) 1; rw [hJ.one_right])

/-- For any bundled fuzzy implication `J`, the lower approximation of $\top$ is $\top$. -/
@[simp]
theorem fuzzyLowerApprox_top (J : FuzzyImplication) (θ : U → U → I) :
    fuzzyLowerApprox J θ ⊤ = ⊤ :=
  fuzzyLowerApprox_top_of_isFuzzyImplication J.isFuzzyImplication θ

/-- For any t-norm `T`, the upper approximation of the bottom fuzzy set is $\bot$. -/
@[simp]
theorem fuzzyUpperApprox_bot (T : TNorm) (θ : U → U → I) : fuzzyUpperApprox T θ ⊥ = ⊥ := by
  funext x
  rw [Pi.bot_apply, fuzzyUpperApprox_apply]
  exact le_bot_iff.mp (iSup_le fun y ↦ by change T (θ x y) 0 ≤ 0; rw [T.zero_right])

/-- For a reflexive fuzzy relation and border implicator $J$, the lower approximation of $\bot$ is
$\bot$. -/
theorem fuzzyLowerApprox_bot {J : I → I → I} (hb : HasLeftNeutrality J) {θ : U → U → I}
    (hθ : IsFuzzyReflexive θ) : fuzzyLowerApprox J θ ⊥ = ⊥ :=
  le_bot_iff.mp (fuzzyLowerApprox_le_self hb hθ ⊥)

/-- For a reflexive fuzzy relation and t-norm $T$, the upper approximation of $\top$ is $\top$. -/
theorem fuzzyUpperApprox_top (T : TNorm) {θ : U → U → I} (hθ : IsFuzzyReflexive θ) :
    fuzzyUpperApprox T θ ⊤ = ⊤ :=
  top_le_iff.mp (self_le_fuzzyUpperApprox T hθ ⊤)

/-- Binary meet preservation $\underline{\theta}_J(f_1 \sqcap f_2) =
\underline{\theta}_J(f_1) \sqcap \underline{\theta}_J(f_2)$ holds unconditionally whenever $J$ is
monotone in its second argument, by linearity of `unitInterval`. -/
theorem fuzzyLowerApprox_inf {J : I → I → I} (hJ : ∀ a, Monotone (J a)) (θ : U → U → I)
    (f₁ f₂ : U → I) :
    fuzzyLowerApprox J θ (f₁ ⊓ f₂) = fuzzyLowerApprox J θ f₁ ⊓ fuzzyLowerApprox J θ f₂ := by
  funext x
  simp only [Pi.inf_apply, fuzzyLowerApprox_apply, ← iInf_inf_eq]
  exact iInf_congr fun y ↦ (hJ (θ x y)).map_inf (f₁ y) (f₂ y)

/-- Binary join preservation $\overline{\theta}_T(f_1 \sqcup f_2) =
\overline{\theta}_T(f_1) \sqcup \overline{\theta}_T(f_2)$ holds unconditionally whenever $T$ is
monotone in its second argument, by linearity of `unitInterval`. -/
theorem fuzzyUpperApprox_sup {T : I → I → I} (hT : ∀ a, Monotone (T a)) (θ : U → U → I)
    (f₁ f₂ : U → I) :
    fuzzyUpperApprox T θ (f₁ ⊔ f₂) = fuzzyUpperApprox T θ f₁ ⊔ fuzzyUpperApprox T θ f₂ := by
  funext x
  simp only [Pi.sup_apply, fuzzyUpperApprox_apply, ← iSup_sup_eq]
  exact iSup_congr fun y ↦ (hT (θ x y)).map_sup (f₁ y) (f₂ y)

/-- For a left-continuous t-norm $T$, `fuzzyUpperApprox T θ` preserves arbitrary indexed suprema. -/
theorem fuzzyUpperApprox_iSup {ι : Sort*} {T : TNorm} (hT : T.IsLeftContinuous) (θ : U → U → I)
    (f : ι → U → I) :
    fuzzyUpperApprox T θ (⨆ i, f i) = ⨆ i, fuzzyUpperApprox T θ (f i) := by
  funext x
  simp only [fuzzyUpperApprox_apply, iSup_apply, hT.map_iSup_right]
  exact iSup_comm

/-- For the residual implication of a left-continuous t-norm $T$, `fuzzyLowerApprox T.resid θ`
preserves arbitrary indexed infima. -/
theorem fuzzyLowerApprox_resid_iInf {ι : Sort*} {T : TNorm} (hT : T.IsLeftContinuous)
    (θ : U → U → I) (f : ι → U → I) :
    fuzzyLowerApprox T.resid θ (⨅ i, f i) = ⨅ i, fuzzyLowerApprox T.resid θ (f i) := by
  have hres := TNorm.isLeftContinuous_iff_isResiduated.mp hT
  funext x
  simp only [fuzzyLowerApprox_apply, iInf_apply]
  calc
    (⨅ y, T.resid (θ x y) (⨅ i, f i y)) = ⨅ y, ⨅ i, T.resid (θ x y) (f i y) :=
      iInf_congr fun y ↦ (hres.galoisConnection (θ x y)).u_iInf
    _ = ⨅ i, ⨅ y, T.resid (θ x y) (f i y) := iInf_comm

private lemma eq_comp_of_involutive_eq {α : Type*} {N : I → I} (hinv : Function.Involutive N)
    {F G : (α → I) → (α → I)} (h : ∀ g, (fun x ↦ N (F g x)) = G (fun y ↦ N (g y)))
    (f : α → I) : (fun x ↦ N (G f x)) = F (fun y ↦ N (f y)) := by
  have key := h (fun y ↦ N (f y))
  have hfn : (fun y ↦ N (N (f y))) = f := funext fun y ↦ hinv (f y)
  rw [hfn] at key
  funext x
  exact hinv.injective (by rw [congr_fun key x, hinv])

/-- Radzikowska–Kerre duality for ITML-implicators: if $(T, J)$ is an ITML pair and
$N(x) = J(x, 0)$, then $N \circ \overline{\theta}_T(f) = \underline{\theta}_J(N \circ f)$. -/
theorem neg_fuzzyUpperApprox_itml {T : TNorm} {J : I → I → I} (h : IsITMLImplication T J)
    (θ : U → U → I) (f : U → I) :
    (fun x ↦ naturalNegation J (fuzzyUpperApprox T θ f x)) =
      fuzzyLowerApprox J θ (fun y ↦ naturalNegation J (f y)) := by
  rcases h with ⟨hT, rfl, hinv⟩
  have hres := TNorm.isLeftContinuous_iff_isResiduated.mp hT
  have hN : IsFuzzyNegation (naturalNegation T.resid) :=
    T.isFuzzyImplication_resid.isFuzzyNegation_naturalNegation
  funext x
  rw [fuzzyUpperApprox_apply, map_iSup_of_involutive hN hinv, fuzzyLowerApprox_apply]
  refine iInf_congr fun y ↦ ?_
  simp only [naturalNegation_apply, ← hres.resid_resid_eq_mul_resid]

/-- Dual ITML identity $N \circ \underline{\theta}_J(f) = \overline{\theta}_T(N \circ f)$. -/
theorem neg_fuzzyLowerApprox_itml {T : TNorm} {J : I → I → I} (h : IsITMLImplication T J)
    (θ : U → U → I) (f : U → I) :
    (fun x ↦ naturalNegation J (fuzzyLowerApprox J θ f x)) =
      fuzzyUpperApprox T θ (fun y ↦ naturalNegation J (f y)) :=
  eq_comp_of_involutive_eq h.2.2 (neg_fuzzyUpperApprox_itml h θ) f

/-- Radzikowska–Kerre duality for $(S, N)$-implications: when $N$ is an involutive fuzzy negation
and $T, S$ form an $N$-dual pair, $N \circ \overline{\theta}_T(f) =
\underline{\theta}_{I_{S, N}}(N \circ f)$. -/
theorem neg_fuzzyUpperApprox_anImplication {T : TNorm} {S : SNorm} {N : I → I}
    (hN : IsFuzzyNegation N) (hinv : Function.Involutive N) (hdual : IsNegationDual N T S)
    (θ : U → U → I) (f : U → I) :
    (fun x ↦ N (fuzzyUpperApprox T θ f x)) =
      fuzzyLowerApprox (anImplication S N) θ (fun y ↦ N (f y)) := by
  funext x
  rw [fuzzyUpperApprox_apply, map_iSup_of_involutive hN hinv, fuzzyLowerApprox_apply]
  refine iInf_congr fun y ↦ ?_
  rw [hdual.map_left hinv, anImplication_apply]

/-- Dual $(S, N)$-implication identity
$N \circ \underline{\theta}_{I_{S, N}}(f) = \overline{\theta}_T(N \circ f)$. -/
theorem neg_fuzzyLowerApprox_anImplication {T : TNorm} {S : SNorm} {N : I → I}
    (hN : IsFuzzyNegation N) (hinv : Function.Involutive N) (hdual : IsNegationDual N T S)
    (θ : U → U → I) (f : U → I) :
    (fun x ↦ N (fuzzyLowerApprox (anImplication S N) θ f x)) =
      fuzzyUpperApprox T θ (fun y ↦ N (f y)) :=
  eq_comp_of_involutive_eq hinv (neg_fuzzyUpperApprox_anImplication hN hinv hdual θ) f

/-- For an $(S, N)$-implication whose t-conorm $S$ is $N$-dual to a left-continuous t-norm $T$ via
an involutive fuzzy negation $N$, `fuzzyLowerApprox (anImplication S N) θ` preserves arbitrary
indexed infima. -/
theorem fuzzyLowerApprox_anImplication_iInf {ι : Sort*} {T : TNorm} {S : SNorm} {N : I → I}
    (hT : T.IsLeftContinuous) (hN : IsFuzzyNegation N) (hinv : Function.Involutive N)
    (hdual : IsNegationDual N T S) (θ : U → U → I) (f : ι → U → I) :
    fuzzyLowerApprox (anImplication S N) θ (⨅ i, f i) =
      ⨅ i, fuzzyLowerApprox (anImplication S N) θ (f i) := by
  funext x
  refine hinv.injective ?_
  have lhs : N (fuzzyLowerApprox (anImplication S N) θ (⨅ i, f i) x) =
      fuzzyUpperApprox T θ (fun y ↦ N ((⨅ i, f i) y)) x :=
    congr_fun (neg_fuzzyLowerApprox_anImplication hN hinv hdual θ (⨅ i, f i)) x
  rw [lhs]
  have hnf : (fun y ↦ N ((⨅ i, f i) y)) = ⨆ i, fun y ↦ N (f i y) := by
    funext y; simp [map_iInf_of_involutive hN hinv]
  rw [hnf, fuzzyUpperApprox_iSup hT]
  simp only [iSup_apply, iInf_apply, map_iInf_of_involutive hN hinv]
  refine iSup_congr fun i ↦ ?_
  exact (congr_fun (neg_fuzzyLowerApprox_anImplication hN hinv hdual θ (f i)) x).symm

/-- Upper approximation idempotence: for a left-continuous t-norm $T$ and $T$-quasiorder $\theta$,
$\overline{\theta}_T(\overline{\theta}_T(f)) = \overline{\theta}_T(f)$. -/
theorem fuzzyUpperApprox_idem {T : TNorm} (hT : T.IsLeftContinuous) {θ : U → U → I}
    (hθ : IsTQuasiorder T θ) (f : U → I) :
    fuzzyUpperApprox T θ (fuzzyUpperApprox T θ f) = fuzzyUpperApprox T θ f := by
  refine le_antisymm (fun x ↦ ?_) (self_le_fuzzyUpperApprox T hθ.1 _)
  simp only [fuzzyUpperApprox_apply, hT.map_iSup_right]
  refine iSup_le fun y ↦ iSup_le fun z ↦ ?_
  calc
    T (θ x y) (T (θ y z) (f z)) = T (T (θ x y) (θ y z)) (f z) := (T.assoc _ _ _).symm
    _ ≤ T (θ x z) (f z) := T.mono (hθ.2 x y z) le_rfl
    _ ≤ ⨆ w, T (θ x w) (f w) := le_iSup (fun w ↦ T (θ x w) (f w)) z

/-- Lower approximation idempotence for residual implications: for a left-continuous t-norm $T$
and $T$-quasiorder $\theta$,
$\underline{\theta}_{R_T}(\underline{\theta}_{R_T}(g)) = \underline{\theta}_{R_T}(g)$. -/
theorem fuzzyLowerApprox_resid_idem {T : TNorm} (hT : T.IsLeftContinuous) {θ : U → U → I}
    (hθ : IsTQuasiorder T θ) (g : U → I) :
    fuzzyLowerApprox T.resid θ (fuzzyLowerApprox T.resid θ g) = fuzzyLowerApprox T.resid θ g := by
  have hres := TNorm.isLeftContinuous_iff_isResiduated.mp hT
  refine le_antisymm (fuzzyLowerApprox_le_self T.hasLeftNeutrality_resid hθ.1 _) (fun x ↦ ?_)
  simp only [fuzzyLowerApprox_apply]
  refine le_iInf fun y ↦ ?_
  rw [(hres.galoisConnection (θ x y)).u_iInf]
  refine le_iInf fun z ↦ ?_
  rw [hres.resid_resid_eq_mul_resid]
  have hanti : T.resid (θ x z) (g z) ≤ T.resid (T (θ x y) (θ y z)) (g z) := by
    rw [hres, T.comm]
    exact (T.mono (hθ.2 x y z) le_rfl).trans (hres.mul_resid_le (θ x z) (g z))
  exact (iInf_le (fun w ↦ T.resid (θ x w) (g w)) z).trans hanti

/-- Lower approximation idempotence for $(S, N)$-implications dual to a left-continuous t-norm $T$:
for a $T$-quasiorder $\theta$,
$\underline{\theta}_{I_{S, N}}(\underline{\theta}_{I_{S, N}}(g)) =
\underline{\theta}_{I_{S, N}}(g)$. -/
theorem fuzzyLowerApprox_anImplication_idem {T : TNorm} {S : SNorm} {N : I → I}
    (hT : T.IsLeftContinuous) (hN : IsFuzzyNegation N) (hinv : Function.Involutive N)
    (hdual : IsNegationDual N T S) {θ : U → U → I} (hθ : IsTQuasiorder T θ) (g : U → I) :
    fuzzyLowerApprox (anImplication S N) θ (fuzzyLowerApprox (anImplication S N) θ g) =
      fuzzyLowerApprox (anImplication S N) θ g := by
  funext x
  refine hinv.injective ?_
  have h1 : N (fuzzyLowerApprox (anImplication S N) θ
      (fuzzyLowerApprox (anImplication S N) θ g) x) =
      fuzzyUpperApprox T θ (fun y ↦ N (fuzzyLowerApprox (anImplication S N) θ g y)) x :=
    congr_fun (neg_fuzzyLowerApprox_anImplication hN hinv hdual θ
      (fuzzyLowerApprox (anImplication S N) θ g)) x
  have h2 := neg_fuzzyLowerApprox_anImplication hN hinv hdual θ g
  rw [h1, h2, fuzzyUpperApprox_idem hT hθ, ← h2]

/-- Bundled `ClosureOperator` on $U \to [0, 1]$ induced by `fuzzyUpperApprox T θ` when $T$ is
left-continuous and $\theta$ is a $T$-quasiorder. -/
def fuzzyUpperClosureOperator {T : TNorm} (hT : T.IsLeftContinuous) {θ : U → U → I}
    (hθ : IsTQuasiorder T θ) : ClosureOperator (U → I) :=
  ClosureOperator.mk' (fuzzyUpperApprox T θ) (fuzzyUpperApprox_mono T.mono_right θ)
    (self_le_fuzzyUpperApprox T hθ.1) (fun f ↦ (fuzzyUpperApprox_idem hT hθ f).le)

/-- Pointwise evaluation of `FuzzyRoughSet.fuzzyUpperClosureOperator`. -/
@[simp, grind =]
lemma fuzzyUpperClosureOperator_apply {T : TNorm} (hT : T.IsLeftContinuous) {θ : U → U → I}
    (hθ : IsTQuasiorder T θ) (f : U → I) :
    fuzzyUpperClosureOperator hT hθ f = fuzzyUpperApprox T θ f := by rfl

/-- Bundled interior operator (as a `ClosureOperator` on $(U \to [0, 1])^{\mathrm{od}}$) induced by
`fuzzyLowerApprox J θ` whenever `J` is monotone in its second argument, deflationary, and
idempotent. -/
def fuzzyLowerDualClosureOperator {J : I → I → I} (hmono : ∀ a, Monotone (J a)) {θ : U → U → I}
    (hle : ∀ g, fuzzyLowerApprox J θ g ≤ g)
    (hidem : ∀ g, fuzzyLowerApprox J θ (fuzzyLowerApprox J θ g) = fuzzyLowerApprox J θ g) :
    ClosureOperator (U → I)ᵒᵈ :=
  ClosureOperator.mk'
    (fun g ↦ OrderDual.toDual (fuzzyLowerApprox J θ (OrderDual.ofDual g)))
    (fun _ _ h ↦ fuzzyLowerApprox_mono hmono θ h)
    (fun g ↦ hle (OrderDual.ofDual g))
    (fun g ↦ (hidem (OrderDual.ofDual g)).ge)

/-- Evaluation of `FuzzyRoughSet.fuzzyLowerDualClosureOperator` on `OrderDual.toDual g`. -/
@[simp, grind =]
lemma fuzzyLowerDualClosureOperator_apply {J : I → I → I} (hmono : ∀ a, Monotone (J a))
    {θ : U → U → I} (hle : ∀ g, fuzzyLowerApprox J θ g ≤ g)
    (hidem : ∀ g, fuzzyLowerApprox J θ (fuzzyLowerApprox J θ g) = fuzzyLowerApprox J θ g)
    (g : U → I) :
    OrderDual.ofDual (fuzzyLowerDualClosureOperator hmono hle hidem (OrderDual.toDual g)) =
      fuzzyLowerApprox J θ g := by rfl

end Approximations

noncomputable section Sharpness

private def seqApproachingOne (n : ℕ) : I :=
  ⟨1 - 1 / ((n : ℝ) + 2), by
    have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith [div_le_one_of_le₀ hden (by positivity)], by linarith⟩⟩

private lemma seqApproachingOne_lt_one (n : ℕ) : seqApproachingOne n < 1 := by
  rw [← Subtype.coe_lt_coe]
  change 1 - 1 / ((n : ℝ) + 2) < 1
  have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private lemma iSup_seqApproachingOne : (⨆ n : ℕ, seqApproachingOne n) = 1 := by
  refine le_antisymm (unitInterval.le_one _) ?_
  rw [← Subtype.coe_le_coe]
  by_contra hlt
  push Not at hlt
  set s : ℝ := ((⨆ n : ℕ, seqApproachingOne n : I) : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - s))
  have hpos : 0 < 1 - s := sub_pos.mpr hlt
  have hn2 : 1 / (1 - s) < (n : ℝ) + 2 := by linarith
  have h1 : 1 / ((n : ℝ) + 2) < 1 - s :=
    (div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ hpos).mp hn2).trans_le (by linarith))
  have hle : (seqApproachingOne n : ℝ) ≤ s :=
    Subtype.coe_le_coe.mpr (le_iSup seqApproachingOne n)
  change 1 - 1 / ((n : ℝ) + 2) ≤ s at hle
  linarith

/-- Sharpness of `TNorm.IsLeftContinuous` in `fuzzyUpperApprox_idem`: for the non-left-continuous
drastic t-norm `TNorm.drastic`, there exist a fuzzy similarity relation $\theta$ (with two-element
range $\{1/2, 1\}$) and a fuzzy set $f$ on `Bool ⊕ ℕ` such that
$\overline{\theta}(\overline{\theta}(f)) \ne \overline{\theta}(f)$. -/
theorem exists_fuzzyUpperApprox_not_idem_drastic :
    ∃ (θ : (Bool ⊕ ℕ) → (Bool ⊕ ℕ) → I) (f : (Bool ⊕ ℕ) → I),
      IsSimilarity θ ∧
        fuzzyUpperApprox TNorm.drastic θ (fuzzyUpperApprox TNorm.drastic θ f) ≠
          fuzzyUpperApprox TNorm.drastic θ f := by
  let θ : (Bool ⊕ ℕ) → (Bool ⊕ ℕ) → I := fun u v ↦
    match u, v with
    | Sum.inl false, Sum.inl false => 1
    | Sum.inl false, _ => halfUnitInterval
    | _, Sum.inl false => halfUnitInterval
    | _, _ => 1
  let f : (Bool ⊕ ℕ) → I := fun u ↦
    match u with
    | Sum.inl _ => 0
    | Sum.inr n => seqApproachingOne n
  refine ⟨θ, f, ⟨?_, ?_, ?_⟩, ?_⟩
  -- Step 1: Verify `θ` is a min-similarity relation on `Bool ⊕ ℕ`.
  · rintro (⟨_ | _⟩ | n) <;> rfl
  · rintro (⟨_ | _⟩ | m) (⟨_ | _⟩ | n) <;> rfl
  · rintro (⟨_ | _⟩ | x) (⟨_ | _⟩ | y) (⟨_ | _⟩ | z) <;>
      (rw [TNorm.godel_apply]; dsimp only [θ];
       first | exact min_le_left _ _ | exact min_le_right _ _ |
         exact min_le_of_left_le (unitInterval.le_one _))
  · -- Step 2: Evaluate `F(inl false) = 0` and `F(inl true) = 1`, then refute `F(F) = F`.
    intro heq
    have hF_false : fuzzyUpperApprox TNorm.drastic θ f (Sum.inl false) = 0 := by
      rw [fuzzyUpperApprox_apply]
      refine le_antisymm (iSup_le ?_) (unitInterval.nonneg _)
      rintro (⟨_ | _⟩ | n)
      · simp [f]
      · simp [f]
      · classical
        have hlt : max (θ (Sum.inl false) (Sum.inr n)) (f (Sum.inr n)) < 1 :=
          max_lt halfUnitInterval_lt_one (seqApproachingOne_lt_one n)
        rw [TNorm.drastic_eq_zero_of_max_ne_one hlt.ne]
    have hF_true : fuzzyUpperApprox TNorm.drastic θ f (Sum.inl true) = 1 := by
      refine le_antisymm (unitInterval.le_one _) ?_
      rw [← iSup_seqApproachingOne]
      refine iSup_le fun n ↦ ?_
      calc
        seqApproachingOne n = TNorm.drastic (θ (Sum.inl true) (Sum.inr n)) (f (Sum.inr n)) := by
          change _ = TNorm.drastic 1 (seqApproachingOne n)
          rw [TNorm.one_left]
        _ ≤ fuzzyUpperApprox TNorm.drastic θ f (Sum.inl true) :=
          apply_le_fuzzyUpperApprox TNorm.drastic θ f (Sum.inl true) (Sum.inr n)
    have hFF_false : halfUnitInterval ≤
        fuzzyUpperApprox TNorm.drastic θ (fuzzyUpperApprox TNorm.drastic θ f) (Sum.inl false) := by
      calc
        halfUnitInterval = TNorm.drastic (θ (Sum.inl false) (Sum.inl true))
            (fuzzyUpperApprox TNorm.drastic θ f (Sum.inl true)) := by
          rw [hF_true]; change _ = TNorm.drastic halfUnitInterval 1; rw [TNorm.one_right]
        _ ≤ _ := apply_le_fuzzyUpperApprox TNorm.drastic θ (fuzzyUpperApprox TNorm.drastic θ f)
            (Sum.inl false) (Sum.inl true)
    rw [heq, hF_false] at hFF_false
    exact zero_lt_halfUnitInterval.not_ge hFF_false

/-- Sharpness of reflexivity in `fuzzyUpperApprox_idem`: for the continuous product t-norm
`TNorm.product`, there exists a `TNorm.product`-transitive (and symmetric) fuzzy relation $\theta$
on `Unit` failing reflexivity such that
$\overline{\theta}(1) \ne \overline{\theta}(\overline{\theta}(1))$. -/
theorem exists_fuzzyUpperApprox_not_idem_nonreflexive :
    ∃ (θ : Unit → Unit → I) (f : Unit → I),
      IsTTransitive TNorm.product θ ∧
        fuzzyUpperApprox TNorm.product θ (fuzzyUpperApprox TNorm.product θ f) ≠
          fuzzyUpperApprox TNorm.product θ f := by
  refine ⟨fun _ _ ↦ halfUnitInterval, fun _ ↦ 1, fun _ _ _ ↦ ?_, fun heq ↦ ?_⟩
  · rw [← Subtype.coe_le_coe, TNorm.coe_product, coe_halfUnitInterval]
    norm_num
  · have h := congr_arg Subtype.val (congr_fun heq ())
    simp only [fuzzyUpperApprox_apply, ciSup_unique, TNorm.coe_product, coe_halfUnitInterval,
      Set.Icc.coe_one] at h
    norm_num at h

end Sharpness

end FuzzyRoughSet
