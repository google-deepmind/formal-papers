module

public import PaperLib.Algebra.Order.ConvexLatticeSubgroup
public import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.Topology.ContinuousMap.Lattice

/-!
# Intermediate Rings of Continuous Real-Valued Functions

This module develops the general theory of absolutely convex ideals in lattice-ordered rings and
of real intermediate rings $A \in \Sigma(X)$ lying between the bounded subring $C^*(X)$ and
$C(X, \mathbb{R})$:

1. **Absolutely convex ideals (`Ideal.IsAbsolutelyConvex`)**: solidness $|x| \le |y|,\, y \in I
   \implies x \in I$ for ideals of lattice-ordered rings, complete-lattice intersection closure,
   equivalences with `AddSubgroup.IsConvexLatticeSubgroup` and
   `LatticeOrderedAddCommGroup.IsSolid`, and nontrivial witnesses on $\mathbb{R}$ and $\mathbb{Z}$.
2. **Bounded subring and intermediate rings (`ContinuousMap.boundedSubring`,
   `ContinuousMap.IsIntermediateRing`)**: the bounded subring $C^*(X) \le C(X, \mathbb{R})$,
   its bounded-range characterization and pseudocompactness criterion $C^*(X) = C(X, \mathbb{R})$,
   the explicit ring isomorphism $C^*(X) \simeq+* (X \to^{\mathrm{b}} \mathbb{R})$, and the class
   `ContinuousMap.IsIntermediateRing` of subrings $A$ with $C^*(X) \le A$.
3. **Domínguez--Gómez--Mulero absolute convexity and lattice structure**: every intermediate ring
   $A \in \Sigma(X)$ is absolutely convex in $C(X, \mathbb{R})$, closed under $|\cdot|$, $\sqcup$,
   $\sqcap$, and $\sqrt{|\cdot|}$, and inherits canonical `DistribLattice` and
   `IsOrderedAddMonoid` structures compatible with coercion to $C(X, \mathbb{R})$.
4. **Byun--Watson absolute convexity of prime ideals**: every prime ideal, maximal ideal, and ring
   $z$-ideal of an intermediate ring $A \in \Sigma(X)$ is absolutely convex.
5. **Fixed ideals, zero divisors, and non-von Neumann regularity**: fixed ideals
   (`ContinuousMap.IsFixedIdeal`), fixed maximal ideals (`ContinuousMap.fixedMaximalIdeal`),
   bounded Urysohn bump functions on completely regular spaces, the zero-divisor characterization
   $f \in Z(A) \iff \mathrm{int}(Z(f)) \neq \emptyset$, and the theorem that no proper
   intermediate ring $A \neq C(X, \mathbb{R})$ is von Neumann regular.

## Main declarations

- `Ideal.IsAbsolutelyConvex`, `Ideal.isAbsolutelyConvex_iff_isConvexLatticeSubgroup`,
  `Ideal.isAbsolutelyConvex_iff_isSolid`: absolutely convex ideals of lattice-ordered rings.
- `ContinuousMap.boundedSubring`, `ContinuousMap.boundedSubring_eq_top_iff_isPseudocompact`,
  `ContinuousMap.boundedSubringRingEquiv`, `ContinuousMap.IsIntermediateRing`: the bounded
  subring $C^*(X)$ and intermediate rings $A \in \Sigma(X)$.
- `ContinuousMap.IsIntermediateRing.mem_of_forall_abs_le`,
  `ContinuousMap.IsIntermediateRing.sqrt_abs_mem`,
  `ContinuousMap.IsIntermediateRing.instDistribLattice`,
  `ContinuousMap.IsIntermediateRing.instIsOrderedAddMonoid`: absolute convexity and induced
  lattice-ordered ring structure on intermediate rings.
- `ContinuousMap.IsIntermediateRing.isAbsolutelyConvex_of_isPrime`,
  `ContinuousMap.IsIntermediateRing.isAbsolutelyConvex_of_isMaximal`,
  `ContinuousMap.IsIntermediateRing.isAbsolutelyConvex_of_isZIdeal`: Byun--Watson absolute
  convexity of prime, maximal, and ring $z$-ideals in $A \in \Sigma(X)$.
- `ContinuousMap.IsFixedIdeal`, `ContinuousMap.fixedMaximalIdeal`,
  `ContinuousMap.exists_mem_eq_one_cozeroSet_subset`,
  `ContinuousMap.IsIntermediateRing.mem_zeroDivisors_iff`,
  `ContinuousMap.IsIntermediateRing.mem_nonZeroZeroDivisors_iff`,
  `ContinuousMap.IsIntermediateRing.not_isVonNeumannRegular_of_ne_top`: fixed ideals, zero
  divisors, and non-von Neumann regularity of proper intermediate rings.

## References

* Sagarmoy Bag, Sudip Kumar Acharyya, Dhananjoy Mandal, *$z^\circ$-ideals in intermediate rings
  of ordered field valued continuous functions*, arXiv:1712.08312 (2017) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. Absolutely convex ideals in lattice-ordered rings -/

namespace Ideal

section LatticeRing

variable {R : Type*} [Ring R] [Lattice R]

/-- An ideal $I$ of a lattice-ordered ring $R$ is *absolutely convex* if $|x| \le |y|$ and
$y \in I$ imply $x \in I$. -/
def IsAbsolutelyConvex (I : Ideal R) : Prop :=
  ∀ ⦃x y : R⦄, |x| ≤ |y| → y ∈ I → x ∈ I

/-- Explicit definitional unfolding of `Ideal.IsAbsolutelyConvex`. -/
lemma isAbsolutelyConvex_def (I : Ideal R) :
    I.IsAbsolutelyConvex = (∀ ⦃x y : R⦄, |x| ≤ |y| → y ∈ I → x ∈ I) :=
  rfl

/-- Equivalence characterization of `Ideal.IsAbsolutelyConvex`. -/
@[grind =]
theorem isAbsolutelyConvex_iff {I : Ideal R} :
    I.IsAbsolutelyConvex ↔ ∀ ⦃x y : R⦄, |x| ≤ |y| → y ∈ I → x ∈ I :=
  Iff.rfl

namespace IsAbsolutelyConvex

/-- The top ideal `⊤` is absolutely convex. -/
theorem top : (⊤ : Ideal R).IsAbsolutelyConvex :=
  fun _ _ _ _ ↦ trivial

/-- An arbitrary infimum `sInf` of absolutely convex ideals is absolutely convex. -/
theorem sInf {S : Set (Ideal R)} (hS : ∀ I ∈ S, I.IsAbsolutelyConvex) :
    (sInf S).IsAbsolutelyConvex := fun _ _ hxy hy ↦
  Ideal.mem_sInf.mpr fun I hI ↦ hS I hI hxy (Ideal.mem_sInf.mp hy hI)

/-- An indexed infimum `iInf` of absolutely convex ideals is absolutely convex. -/
theorem iInf {ι : Sort*} {I : ι → Ideal R} (hI : ∀ i, (I i).IsAbsolutelyConvex) :
    (⨅ i, I i).IsAbsolutelyConvex :=
  sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hI i

/-- The intersection of two absolutely convex ideals is absolutely convex. -/
theorem inf {I J : Ideal R} (hI : I.IsAbsolutelyConvex) (hJ : J.IsAbsolutelyConvex) :
    (I ⊓ J).IsAbsolutelyConvex := fun _ _ hxy hy ↦
  ⟨hI hxy hy.1, hJ hxy hy.2⟩

end IsAbsolutelyConvex

/-- An ideal $I$ of a lattice-ordered ring $R$ is absolutely convex if and only if its underlying
set is solid (`LatticeOrderedAddCommGroup.IsSolid`). -/
theorem isAbsolutelyConvex_iff_isSolid {I : Ideal R} :
    I.IsAbsolutelyConvex ↔ LatticeOrderedAddCommGroup.IsSolid (I : Set R) :=
  ⟨fun h _ hx _ hyx ↦ h hyx hx, fun h _ _ hxy hy ↦ h hy hxy⟩

end LatticeRing

section OrderedLatticeRing

variable {R : Type*} [Ring R] [Lattice R] [IsOrderedAddMonoid R]

/-- An ideal $I$ of an ordered lattice ring $R$ is absolutely convex if and only if its underlying
additive subgroup is a convex $\ell$-subgroup of $R$. -/
theorem isAbsolutelyConvex_iff_isConvexLatticeSubgroup {I : Ideal R} :
    I.IsAbsolutelyConvex ↔ AddSubgroup.IsConvexLatticeSubgroup R I.toAddSubgroup := by
  rw [isAbsolutelyConvex_iff, AddSubgroup.isConvexLatticeSubgroup_iff_abs_le]
  rfl

namespace IsAbsolutelyConvex

/-- In an ordered lattice ring, the zero ideal `⊥` is absolutely convex. -/
theorem bot : (⊥ : Ideal R).IsAbsolutelyConvex := fun x y hxy hy ↦ by
  rw [Ideal.mem_bot] at hy ⊢
  rw [hy, abs_zero] at hxy
  exact le_antisymm ((le_abs_self x).trans hxy) (neg_nonpos.mp ((neg_le_abs x).trans hxy))

/-- An element belongs to an absolutely convex ideal iff its absolute value does. -/
theorem abs_mem_iff {I : Ideal R} (hI : I.IsAbsolutelyConvex) {x : R} :
    |x| ∈ I ↔ x ∈ I :=
  ⟨fun hx ↦ hI (by rw [abs_abs]) hx, fun hx ↦ hI (by rw [abs_abs]) hx⟩

/-- Every absolutely convex ideal is closed under taking absolute values. -/
theorem abs_mem {I : Ideal R} (hI : I.IsAbsolutelyConvex) {x : R} (hx : x ∈ I) : |x| ∈ I :=
  hI.abs_mem_iff.mpr hx

/-- Order convexity on the nonnegative cone: if $0 \le x \le y$ and $y \in I$, then $x \in I$. -/
theorem of_le_of_nonneg {I : Ideal R} (hI : I.IsAbsolutelyConvex) {x y : R}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  hI ((abs_of_nonneg hx).trans_le (hxy.trans (le_abs_self y))) hy

/-- Every absolutely convex ideal is closed under binary suprema. -/
theorem sup_mem {I : Ideal R} (hI : I.IsAbsolutelyConvex) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    x ⊔ y ∈ I :=
  have := isAbsolutelyConvex_iff_isConvexLatticeSubgroup.mp hI
  AddSubgroup.IsConvexLatticeSubgroup.sup_mem (H := I.toAddSubgroup) hx hy

/-- Every absolutely convex ideal is closed under binary infima. -/
theorem inf_mem {I : Ideal R} (hI : I.IsAbsolutelyConvex) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    x ⊓ y ∈ I :=
  have := isAbsolutelyConvex_iff_isConvexLatticeSubgroup.mp hI
  AddSubgroup.IsConvexLatticeSubgroup.inf_mem (H := I.toAddSubgroup) hx hy

end IsAbsolutelyConvex

end OrderedLatticeRing

/-- Positive witness on $\mathbb{R}$: the zero ideal of $\mathbb{R}$ is absolutely convex. -/
theorem isAbsolutelyConvex_bot_real : (⊥ : Ideal ℝ).IsAbsolutelyConvex :=
  IsAbsolutelyConvex.bot

/-- Negative witness on $\mathbb{Z}$: the ideal $\langle 2 \rangle \subset \mathbb{Z}$ is not
absolutely convex since $|1| \le |2|$, $2 \in \langle 2 \rangle$, and $1 \notin \langle 2 \rangle$.
-/
theorem not_isAbsolutelyConvex_span_two_int : ¬ (Ideal.span {(2 : ℤ)}).IsAbsolutelyConvex := by
  intro h
  have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
    h (x := 1) (y := 2) (by decide) (Ideal.subset_span rfl)
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
  omega

end Ideal

/-! ### 2. Bounded continuous subring $C^*(X)$ and intermediate rings $A \in \Sigma(X)$ -/

namespace ContinuousMap

section BoundedSubring

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The subring $C^*(X) \le C(X, \mathbb{R})$ of bounded real-valued continuous functions on $X$. -/
def boundedSubring : Subring C(X, ℝ) where
  carrier := {f : C(X, ℝ) | ∃ C : ℝ, ∀ x : X, |f x| ≤ C}
  one_mem' := ⟨1, fun _ ↦ by simp⟩
  mul_mem' := by
    rintro f g ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
    refine ⟨max Cf 0 * max Cg 0, fun x ↦ ?_⟩
    rw [mul_apply, abs_mul]
    exact mul_le_mul ((hCf x).trans (le_max_left _ _)) ((hCg x).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
    exact ⟨Cf + Cg, fun x ↦ (abs_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩
  neg_mem' := by
    rintro f ⟨C, hC⟩
    exact ⟨C, fun x ↦ by simpa [abs_neg] using hC x⟩

variable (X) in
/-- Definitional unfolding of `ContinuousMap.boundedSubring`. -/
lemma boundedSubring_def :
    (boundedSubring X : Set C(X, ℝ)) = {f : C(X, ℝ) | ∃ C : ℝ, ∀ x : X, |f x| ≤ C} :=
  rfl

/-- Membership characterization for `ContinuousMap.boundedSubring`. -/
@[simp, grind =]
theorem mem_boundedSubring_iff {f : C(X, ℝ)} :
    f ∈ boundedSubring X ↔ ∃ C : ℝ, ∀ x : X, |f x| ≤ C :=
  Iff.rfl

/-- A continuous map $f \in C(X, \mathbb{R})$ belongs to `boundedSubring X` if and only if its
range is bounded in $\mathbb{R}$. -/
theorem mem_boundedSubring_iff_isBounded_range {f : C(X, ℝ)} :
    f ∈ boundedSubring X ↔ Bornology.IsBounded (Set.range f) := by
  rw [mem_boundedSubring_iff, Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun x ↦ ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hC x
  · simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hC ⟨x, rfl⟩

/-- Every constant function lies in `ContinuousMap.boundedSubring X`. -/
theorem const_mem_boundedSubring (c : ℝ) : ContinuousMap.const X c ∈ boundedSubring X :=
  ⟨|c|, fun _ ↦ le_rfl⟩

/-- The bounded subring $C^*(X)$ equals all of $C(X, \mathbb{R})$ if and only if $X$ is
pseudocompact. -/
theorem boundedSubring_eq_top_iff_isPseudocompact :
    boundedSubring X = ⊤ ↔ TopologicalSpace.IsPseudocompact X := by
  rw [Subring.eq_top_iff', TopologicalSpace.isPseudocompact_iff]
  exact forall_congr' fun _ ↦ mem_boundedSubring_iff_isBounded_range

variable (X) in
/-- Canonical ring isomorphism between the subring `ContinuousMap.boundedSubring X` and the ring
`X →ᵇ ℝ` of bounded continuous real-valued functions. -/
noncomputable def boundedSubringRingEquiv : boundedSubring X ≃+* (X →ᵇ ℝ) where
  toFun f := ⟨f.val, Metric.isBounded_range_iff.mp
      (mem_boundedSubring_iff_isBounded_range.mp f.property)⟩
  invFun f := ⟨f.toContinuousMap, mem_boundedSubring_iff_isBounded_range.mpr f.isBounded_range⟩
  left_inv _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  right_inv _ := BoundedContinuousFunction.ext fun _ ↦ rfl
  map_mul' _ _ := BoundedContinuousFunction.ext fun _ ↦ rfl
  map_add' _ _ := BoundedContinuousFunction.ext fun _ ↦ rfl

variable (X) in
/-- Definitional unfolding of `ContinuousMap.boundedSubringRingEquiv`. -/
lemma boundedSubringRingEquiv_def (f : boundedSubring X) :
    boundedSubringRingEquiv X f =
      ⟨f.val, Metric.isBounded_range_iff.mp
          (mem_boundedSubring_iff_isBounded_range.mp f.property)⟩ :=
  rfl

/-- Pointwise evaluation of `ContinuousMap.boundedSubringRingEquiv`. -/
@[simp, grind =]
theorem boundedSubringRingEquiv_apply (f : boundedSubring X) (x : X) :
    boundedSubringRingEquiv X f x = f.val x :=
  rfl

/-- Coercion to $C(X, \mathbb{R})$ of the inverse of `ContinuousMap.boundedSubringRingEquiv`. -/
@[simp, grind =]
theorem boundedSubringRingEquiv_symm_apply (f : X →ᵇ ℝ) :
    ((boundedSubringRingEquiv X).symm f : C(X, ℝ)) = f.toContinuousMap :=
  rfl

end BoundedSubring

section IntermediateRingDef

variable {X : Type*} [TopologicalSpace X]

/-- A subring $A \le C(X, \mathbb{R})$ is an *intermediate ring* ($A \in \Sigma(X)$) if it contains
the bounded subring $C^*(X)$. -/
class IsIntermediateRing (A : Subring C(X, ℝ)) : Prop where
  /-- Every bounded continuous function belongs to $A$. -/
  boundedSubring_le : boundedSubring X ≤ A

/-- Equivalence characterization of `ContinuousMap.IsIntermediateRing`. -/
@[simp, grind =]
theorem isIntermediateRing_iff {A : Subring C(X, ℝ)} :
    IsIntermediateRing A ↔ boundedSubring X ≤ A :=
  ⟨fun h ↦ h.boundedSubring_le, fun h ↦ ⟨h⟩⟩

namespace IsIntermediateRing

/-- The full ring $C(X, \mathbb{R})$ (`⊤`) is an intermediate ring. -/
instance top : IsIntermediateRing (⊤ : Subring C(X, ℝ)) :=
  ⟨le_top⟩

/-- The bounded subring $C^*(X)$ is an intermediate ring. -/
instance boundedSubring : IsIntermediateRing (ContinuousMap.boundedSubring X) :=
  ⟨le_rfl⟩

variable {A : Subring C(X, ℝ)} [hA : IsIntermediateRing A]

/-- Every constant real function belongs to any intermediate ring $A \in \Sigma(X)$. -/
theorem const_mem (c : ℝ) : ContinuousMap.const X c ∈ A :=
  hA.boundedSubring_le (const_mem_boundedSubring c)

/-- Every continuous map with bounded range belongs to any intermediate ring $A \in \Sigma(X)$. -/
theorem mem_of_isBounded_range {f : C(X, ℝ)} (hf : Bornology.IsBounded (Set.range f)) :
    f ∈ A :=
  hA.boundedSubring_le (mem_boundedSubring_iff_isBounded_range.mpr hf)

/-- For every $f \in C(X, \mathbb{R})$, the bounded function $(1 + f^2)^{-1}$ belongs to every
intermediate ring $A \in \Sigma(X)$. -/
theorem inv_one_add_sq_mem (f : C(X, ℝ)) :
    (⟨fun x ↦ (1 + (f x) ^ 2)⁻¹,
      (continuous_const.add (f.continuous.pow 2)).inv₀
        fun x ↦ (by positivity : (0 : ℝ) < 1 + (f x) ^ 2).ne'⟩ : C(X, ℝ)) ∈ A := by
  refine hA.boundedSubring_le (mem_boundedSubring_iff.mpr ⟨1, fun x ↦ ?_⟩)
  have hpos : (1 : ℝ) ≤ 1 + (f x) ^ 2 := le_add_of_nonneg_right (sq_nonneg (f x))
  rw [ContinuousMap.coe_mk, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hpos))]
  exact inv_le_one_of_one_le₀ hpos

end IsIntermediateRing

end IntermediateRingDef

/-- On $\mathbb{R}$, the bounded subring $C^*(\mathbb{R})$ is a proper subring of
$C(\mathbb{R}, \mathbb{R})$. -/
theorem boundedSubring_real_ne_top : boundedSubring ℝ ≠ ⊤ := by
  rw [ne_eq, boundedSubring_eq_top_iff_isPseudocompact]
  exact Real.not_isPseudocompact

/-- Negative witness on $\mathbb{R}$: the prime subring $\bot \le C(\mathbb{R}, \mathbb{R})$ is
not an intermediate ring because it omits the constant function $1/2$. -/
theorem not_isIntermediateRing_bot_real : ¬ IsIntermediateRing (⊥ : Subring C(ℝ, ℝ)) := by
  intro h
  have hmem : ContinuousMap.const ℝ (1 / 2 : ℝ) ∈ (⊥ : Subring C(ℝ, ℝ)) :=
    h.const_mem (1 / 2)
  rw [Subring.mem_bot] at hmem
  obtain ⟨n, hn⟩ := hmem
  have h0 : (n : ℝ) = 1 / 2 := by
    have := DFunLike.congr_fun hn 0
    simpa using this
  have h2 : (2 * n : ℤ) = 1 := by
    exact_mod_cast (show (2 * n : ℝ) = 1 by linarith)
  omega

/-! ### 3. Absolute convexity and lattice-ordered ring structure on $A \in \Sigma(X)$ -/

namespace IsIntermediateRing

section LatticeStructure

variable {X : Type*} [TopologicalSpace X] {A : Subring C(X, ℝ)} [hA : IsIntermediateRing A]

/-- **Domínguez--Gómez--Mulero absolute convexity**: if $g \in A$ and $|f(x)| \le |g(x)|$ for all
$x \in X$, then $f \in A$. -/
theorem mem_of_forall_abs_le {f g : C(X, ℝ)} (hg : g ∈ A) (hfg : ∀ x : X, |f x| ≤ |g x|) :
    f ∈ A := by
  let h : C(X, ℝ) :=
    ⟨fun x ↦ f x / (1 + (g x) ^ 2),
      f.continuous.div (continuous_const.add (g.continuous.pow 2))
        fun x ↦ (by positivity : (0 : ℝ) < 1 + (g x) ^ 2).ne'⟩
  have hh_mem : h ∈ A := by
    refine hA.boundedSubring_le (mem_boundedSubring_iff.mpr ⟨1, fun x ↦ ?_⟩)
    have hpos : (0 : ℝ) < 1 + (g x) ^ 2 := by positivity
    rw [ContinuousMap.coe_mk, abs_div, abs_of_pos hpos, div_le_one hpos]
    have hsq : |g x| ≤ 1 + (g x) ^ 2 := by
      have h0 : 0 ≤ (|g x| - 1) ^ 2 := sq_nonneg _
      have habs_sq : |g x| ^ 2 = (g x) ^ 2 := sq_abs (g x)
      nlinarith
    exact (hfg x).trans hsq
  have hden_mem : (1 : C(X, ℝ)) + g ^ 2 ∈ A := A.add_mem A.one_mem (A.pow_mem hg 2)
  have heq : f = h * ((1 : C(X, ℝ)) + g ^ 2) := by
    ext x
    have hne : (1 : ℝ) + (g x) ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + (g x) ^ 2).ne'
    simp only [h, mul_apply, add_apply, one_apply,
      pow_apply, ContinuousMap.coe_mk]
    exact (div_mul_cancel₀ (f x) hne).symm
  rw [heq]
  exact A.mul_mem hh_mem hden_mem

/-- Order-theoretic form of absolute convexity: if $g \in A$ and $|f| \le |g|$ in
$C(X, \mathbb{R})$, then $f \in A$. -/
theorem mem_of_abs_le {f g : C(X, ℝ)} (hg : g ∈ A) (hfg : |f| ≤ |g|) : f ∈ A :=
  mem_of_forall_abs_le hg fun x ↦ by simpa using hfg x

/-- Every intermediate ring $A \in \Sigma(X)$ is closed under pointwise absolute value. -/
theorem abs_mem {f : C(X, ℝ)} (hf : f ∈ A) : |f| ∈ A :=
  mem_of_forall_abs_le hf fun x ↦ by simp

/-- Every intermediate ring $A \in \Sigma(X)$ is closed under pointwise binary suprema. -/
theorem sup_mem {f g : C(X, ℝ)} (hf : f ∈ A) (hg : g ∈ A) : f ⊔ g ∈ A := by
  refine mem_of_forall_abs_le (A.add_mem (abs_mem hf) (abs_mem hg)) fun x ↦ ?_
  have hnonneg : 0 ≤ |f x| + |g x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  simp only [ContinuousMap.sup_apply, add_apply, ContinuousMap.abs_apply,
    abs_of_nonneg hnonneg, abs_le]
  constructor
  · exact le_sup_of_le_left (by linarith [neg_abs_le (f x), abs_nonneg (g x)])
  · exact sup_le (by linarith [le_abs_self (f x), abs_nonneg (g x)])
      (by linarith [le_abs_self (g x), abs_nonneg (f x)])

/-- Every intermediate ring $A \in \Sigma(X)$ is closed under pointwise binary infima. -/
theorem inf_mem {f g : C(X, ℝ)} (hf : f ∈ A) (hg : g ∈ A) : f ⊓ g ∈ A := by
  have heq : f ⊓ g = -((-f) ⊔ (-g)) := by
    rw [neg_sup, neg_neg, neg_neg]
  rw [heq]
  exact A.neg_mem (sup_mem (A.neg_mem hf) (A.neg_mem hg))

/-- Every intermediate ring $A \in \Sigma(X)$ is closed under $g \mapsto \sqrt{|g|}$. -/
theorem sqrt_abs_mem {g : C(X, ℝ)} (hg : g ∈ A) :
    (⟨fun x ↦ Real.sqrt |g x|, g.continuous.abs.sqrt⟩ : C(X, ℝ)) ∈ A := by
  refine mem_of_forall_abs_le (A.add_mem A.one_mem (abs_mem hg)) fun x ↦ ?_
  have hnonneg : 0 ≤ 1 + |g x| := by positivity
  simp only [ContinuousMap.coe_mk, add_apply, one_apply,
    ContinuousMap.abs_apply, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hnonneg]
  refine (Real.sqrt_le_iff.mpr ⟨hnonneg, ?_⟩)
  nlinarith [abs_nonneg (g x)]

/-- Canonical distributive lattice structure on any intermediate ring $A \in \Sigma(X)$, inherited
pointwise from $C(X, \mathbb{R})$ without altering the subtype `PartialOrder`. -/
instance instDistribLattice : DistribLattice A where
  sup f g := ⟨f.val ⊔ g.val, sup_mem f.property g.property⟩
  inf f g := ⟨f.val ⊓ g.val, inf_mem f.property g.property⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 x := sup_le (h1 x) (h2 x)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 x := le_inf (h1 x) (h2 x)
  le_sup_inf f g h x := le_sup_inf (x := f.val x) (y := g.val x) (z := h.val x)

/-- Canonical `IsOrderedAddMonoid` structure on any intermediate ring $A \in \Sigma(X)$. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid A where
  add_le_add_left _ _ hfg c x := add_le_add_left (hfg x) (c.val x)

/-- Coercion of a binary supremum in an intermediate ring $A$ to $C(X, \mathbb{R})$. -/
@[simp, norm_cast]
theorem coe_sup (f g : A) : ((f ⊔ g : A) : C(X, ℝ)) = (f : C(X, ℝ)) ⊔ (g : C(X, ℝ)) :=
  rfl

/-- Coercion of a binary infimum in an intermediate ring $A$ to $C(X, \mathbb{R})$. -/
@[simp, norm_cast]
theorem coe_inf (f g : A) : ((f ⊓ g : A) : C(X, ℝ)) = (f : C(X, ℝ)) ⊓ (g : C(X, ℝ)) :=
  rfl

/-- Coercion of an absolute value in an intermediate ring $A$ to $C(X, \mathbb{R})$. -/
@[simp]
theorem abs_coe_eq_coe_abs (f : A) : ((|f| : A) : C(X, ℝ)) = |(f : C(X, ℝ))| :=
  rfl

end LatticeStructure

/-! ### 4. Byun--Watson theorem: prime ideals of $A \in \Sigma(X)$ are absolutely convex -/

section PrimeIdeals

variable {X : Type*} [TopologicalSpace X] {A : Subring C(X, ℝ)} [hA : IsIntermediateRing A]

/-- **Byun--Watson theorem**: every prime ideal of an intermediate ring $A \in \Sigma(X)$ is
absolutely convex. -/
theorem isAbsolutelyConvex_of_isPrime {P : Ideal A} (hP : P.IsPrime) : P.IsAbsolutelyConvex := by
  classical
  intro f g hfg hgP
  have hfg_pt : ∀ x : X, |f.val x| ≤ |g.val x| := fun x ↦ by
    simpa [abs_coe_eq_coe_abs] using hfg x
  have habs_sq : |g| * |g| = g * g := by
    ext x
    simp [abs_mul_abs_self]
  have hg_abs : |g| ∈ P := by
    have hsq : |g| * |g| ∈ P := habs_sq ▸ P.mul_mem_left g hgP
    exact (hP.mem_or_mem hsq).elim id id
  let uFun : X → ℝ := fun x ↦ if g.val x = 0 then 0 else f.val x / Real.sqrt |g.val x|
  have hu_bound : ∀ x : X, |uFun x| ≤ Real.sqrt |g.val x| := fun x ↦ by
    dsimp only [uFun]
    split_ifs with hgx
    · simp
    · have hsqrt_pos : 0 < Real.sqrt |g.val x| := Real.sqrt_pos.mpr (abs_pos.mpr hgx)
      rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos, Real.mul_self_sqrt (abs_nonneg _)]
      exact hfg_pt x
  have hu_cont : Continuous uFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hgx₀ : g.val x₀ = 0
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hsqrt_tend : Tendsto (fun x ↦ Real.sqrt |g.val x|) (𝓝 x₀) (𝓝 0) := by
        simpa [hgx₀] using (g.val.continuous.abs.sqrt.continuousAt (x := x₀)).tendsto
      filter_upwards [Metric.tendsto_nhds.mp hsqrt_tend ε hε] with x hx
      have hlt : Real.sqrt |g.val x| < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hx
      have hu₀ : uFun x₀ = 0 := by simp [uFun, hgx₀]
      rw [Real.dist_eq, hu₀, sub_zero]
      exact (hu_bound x).trans_lt hlt
    · have hsqrt_ne : Real.sqrt |g.val x₀| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hgx₀)).ne'
      have hdiv_cont : ContinuousAt (fun x ↦ f.val x / Real.sqrt |g.val x|) x₀ :=
        f.val.continuous.continuousAt.div g.val.continuous.abs.sqrt.continuousAt hsqrt_ne
      refine hdiv_cont.congr ?_
      have hopen : IsOpen {x : X | g.val x ≠ 0} := isOpen_ne.preimage g.val.continuous
      filter_upwards [hopen.mem_nhds hgx₀] with x hx
      simp [uFun, hx]
  let uC : C(X, ℝ) := ⟨uFun, hu_cont⟩
  have hu_mem : uC ∈ A := by
    refine mem_of_forall_abs_le (A.add_mem A.one_mem (abs_mem g.property)) fun x ↦ ?_
    have hnonneg : 0 ≤ 1 + |g.val x| := by positivity
    simp only [uC, ContinuousMap.coe_mk, add_apply, one_apply,
      ContinuousMap.abs_apply, abs_of_nonneg hnonneg]
    exact (hu_bound x).trans (Real.sqrt_le_iff.mpr ⟨hnonneg, by nlinarith [abs_nonneg (g.val x)]⟩)
  let u : A := ⟨uC, hu_mem⟩
  have hfac : f * f = (u * u) * |g| := by
    ext x
    simp only [Subring.coe_mul, abs_coe_eq_coe_abs, mul_apply,
      ContinuousMap.abs_apply, u, uC, ContinuousMap.coe_mk]
    dsimp only [uFun]
    split_ifs with hgx
    · have hfx : f.val x = 0 := abs_eq_zero.mp (le_antisymm
        (by simpa [hgx] using hfg_pt x) (abs_nonneg _))
      simp [hfx]
    · have habs_ne : |g.val x| ≠ 0 := abs_ne_zero.mpr hgx
      have hsq_sqrt : Real.sqrt |g.val x| * Real.sqrt |g.val x| = |g.val x| :=
        Real.mul_self_sqrt (abs_nonneg _)
      calc f.val x * f.val x
          = (f.val x * f.val x) / |g.val x| * |g.val x| := (div_mul_cancel₀ _ habs_ne).symm
        _ = (f.val x / Real.sqrt |g.val x| * (f.val x / Real.sqrt |g.val x|)) * |g.val x| := by
          rw [div_mul_div_comm, hsq_sqrt]
  have hff : f * f ∈ P := hfac ▸ P.mul_mem_left (u * u) hg_abs
  exact (hP.mem_or_mem hff).elim id id

/-- Every maximal ideal of an intermediate ring $A \in \Sigma(X)$ is absolutely convex. -/
theorem isAbsolutelyConvex_of_isMaximal {𝔪 : Ideal A} (h𝔪 : 𝔪.IsMaximal) :
    𝔪.IsAbsolutelyConvex :=
  isAbsolutelyConvex_of_isPrime h𝔪.isPrime

/-- Every ring $z$-ideal of an intermediate ring $A \in \Sigma(X)$ is absolutely convex. -/
theorem isAbsolutelyConvex_of_isZIdeal {I : Ideal A} (hI : I.IsZIdeal) : I.IsAbsolutelyConvex :=
  fun _ _ hfg hgI ↦ hI hgI fun _ h𝔪 hg𝔪 ↦ isAbsolutelyConvex_of_isMaximal h𝔪 hfg hg𝔪

/-- For any prime ideal $P$ of an intermediate ring $A \in \Sigma(X)$, $|f| \in P \iff f \in P$. -/
theorem abs_mem_iff_of_isPrime {P : Ideal A} (hP : P.IsPrime) {f : A} :
    |f| ∈ P ↔ f ∈ P :=
  (isAbsolutelyConvex_of_isPrime hP).abs_mem_iff

end PrimeIdeals

end IsIntermediateRing

/-! ### 5. Fixed ideals, bump functions, zero divisors, and non-von Neumann regularity -/

section FixedIdeals

variable {X : Type*} [TopologicalSpace X]

/-- An ideal $I$ of a subring $A \le C(X, \mathbb{R})$ is *fixed* if all functions in $I$ share a
common zero in $X$. -/
def IsFixedIdeal {A : Subring C(X, ℝ)} (I : Ideal A) : Prop :=
  (⋂ f ∈ I, f.val.zeroSet).Nonempty

/-- Definitional unfolding of `ContinuousMap.IsFixedIdeal`. -/
lemma isFixedIdeal_def {A : Subring C(X, ℝ)} (I : Ideal A) :
    IsFixedIdeal I = (⋂ f ∈ I, f.val.zeroSet).Nonempty :=
  rfl

/-- Equivalence characterization of `ContinuousMap.IsFixedIdeal`. -/
@[grind =]
theorem isFixedIdeal_iff {A : Subring C(X, ℝ)} {I : Ideal A} :
    IsFixedIdeal I ↔ (⋂ f ∈ I, f.val.zeroSet).Nonempty :=
  Iff.rfl

/-- Pointwise characterization of `ContinuousMap.IsFixedIdeal`: $I$ is fixed iff there exists
$x \in X$ with $f(x) = 0$ for all $f \in I$. -/
theorem isFixedIdeal_iff_exists_forall {A : Subring C(X, ℝ)} {I : Ideal A} :
    IsFixedIdeal I ↔ ∃ x : X, ∀ f ∈ I, f.val x = 0 := by
  simp [isFixedIdeal_iff, Set.Nonempty]

/-- The *fixed maximal ideal* $M_x^A := \{f \in A \mid f(x) = 0\}$ of a subring
$A \le C(X, \mathbb{R})$ at a point $x \in X$, defined as the kernel of evaluation at $x$. -/
def fixedMaximalIdeal (A : Subring C(X, ℝ)) (x : X) : Ideal A :=
  RingHom.ker (((ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom).comp A.subtype)

/-- Definitional unfolding of `ContinuousMap.fixedMaximalIdeal`. -/
lemma fixedMaximalIdeal_def (A : Subring C(X, ℝ)) (x : X) :
    fixedMaximalIdeal A x =
      RingHom.ker (((ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom).comp A.subtype) :=
  rfl

/-- Membership characterization for `ContinuousMap.fixedMaximalIdeal`:
$f \in M_x^A \iff f(x) = 0$. -/
@[simp, grind =]
theorem mem_fixedMaximalIdeal_iff {A : Subring C(X, ℝ)} {x : X} {f : A} :
    f ∈ fixedMaximalIdeal A x ↔ f.val x = 0 :=
  Iff.rfl

/-- In any intermediate ring $A \in \Sigma(X)$, the ideal $M_x^A$ is maximal for every $x \in X$. -/
theorem isMaximal_fixedMaximalIdeal (A : Subring C(X, ℝ)) [IsIntermediateRing A] (x : X) :
    (fixedMaximalIdeal A x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r ↦
    ⟨⟨ContinuousMap.const X r, IsIntermediateRing.const_mem r⟩, rfl⟩

/-- For every subring $A \le C(X, \mathbb{R})$ and $x \in X$, `fixedMaximalIdeal A x` is a fixed
ideal. -/
theorem isFixedIdeal_fixedMaximalIdeal (A : Subring C(X, ℝ)) (x : X) :
    IsFixedIdeal (fixedMaximalIdeal A x) :=
  isFixedIdeal_iff_exists_forall.mpr ⟨x, fun _ hf ↦ hf⟩

/-- Negative witness on $\mathbb{R}$: the improper ideal $\top$ of $C^*(\mathbb{R})$ is not
fixed. -/
theorem not_isFixedIdeal_top_real : ¬ IsFixedIdeal (⊤ : Ideal (boundedSubring ℝ)) := by
  rw [isFixedIdeal_iff_exists_forall]
  rintro ⟨x, hx⟩
  have h1 := hx 1 trivial
  exact one_ne_zero h1

end FixedIdeals

section BumpZeroDivisorsAndVNR

variable {X : Type*} [TopologicalSpace X]

/-- Bounded bump function on a completely regular space: for any open set $U \subseteq X$ and
$x \in U$, there exists $f \in C^*(X)$ with $f(x) = 1$, $0 \le f \le 1$, and
$f|_{X \setminus U} = 0$. -/
theorem exists_mem_eq_one_cozeroSet_subset [CompletelyRegularSpace X] {U : Set X}
    (hUo : IsOpen U) {x : X} (hxU : x ∈ U) :
    ∃ f ∈ boundedSubring X, f x = 1 ∧ (∀ y : X, 0 ≤ f y ∧ f y ≤ 1) ∧ ∀ y ∉ U, f y = 0 := by
  obtain ⟨g, hgc, hgx, hgU⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hUo hxU
  let f : C(X, ℝ) :=
    ⟨fun y ↦ 1 - (g y : ℝ), continuous_const.sub (continuous_subtypeVal.comp hgc)⟩
  have hf_bounds : ∀ y : X, 0 ≤ f y ∧ f y ≤ 1 := fun y ↦
    ⟨sub_nonneg.mpr (g y).property.2, sub_le_self 1 (g y).property.1⟩
  refine ⟨f, mem_boundedSubring_iff.mpr ⟨1, fun y ↦ ?_⟩, ?_, hf_bounds, fun y hyU ↦ ?_⟩
  · rw [abs_of_nonneg (hf_bounds y).1]
    exact (hf_bounds y).2
  · simp [f, hgx]
  · simp [f, hgU hyU]

namespace IsIntermediateRing

variable {A : Subring C(X, ℝ)} [hA : IsIntermediateRing A]

/-- On a completely regular space $X$, an element $f$ of an intermediate ring $A \in \Sigma(X)$ is
a zero divisor if and only if its zero set $Z(f)$ has nonempty interior. -/
theorem mem_zeroDivisors_iff [CompletelyRegularSpace X] {f : A} :
    f ∈ Ring.zeroDivisors A ↔ (interior f.val.zeroSet).Nonempty := by
  rw [Ring.mem_zeroDivisors_iff]
  constructor
  · rintro ⟨g, hg0, hfg⟩
    have hne : ∃ x : X, g.val x ≠ 0 := by
      by_contra h
      push Not at h
      exact hg0 (Subtype.ext (ContinuousMap.ext h))
    obtain ⟨x, hx⟩ := hne
    have hsub : {y : X | g.val y ≠ 0} ⊆ f.val.zeroSet := fun y hy ↦ by
      have hmul : f.val y * g.val y = 0 := congrArg (fun k : A ↦ k.val y) hfg
      exact (mul_eq_zero.mp hmul).resolve_right hy
    exact ⟨x, interior_maximal hsub (isOpen_ne.preimage g.val.continuous) hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨g, hg_bdd, hgx, _, hg_zero⟩ :=
      exists_mem_eq_one_cozeroSet_subset isOpen_interior hx
    let gA : A := ⟨g, hA.boundedSubring_le hg_bdd⟩
    refine ⟨gA, fun h0 ↦ ?_, Subtype.ext (ContinuousMap.ext fun y ↦ ?_)⟩
    · have : g x = 0 := congrArg (fun k : A ↦ k.val x) h0
      linarith
    · change f.val y * g y = 0
      by_cases hy : y ∈ interior f.val.zeroSet
      · have hfy : f.val y = 0 := interior_subset hy
        simp [hfy]
      · simp [hg_zero y hy]

/-- On a completely regular space $X$, an element $f$ of an intermediate ring $A \in \Sigma(X)$ is
a nonzero zero divisor if and only if $f \neq 0$ and $\mathrm{int}(Z(f)) \neq \emptyset$. -/
theorem mem_nonZeroZeroDivisors_iff [CompletelyRegularSpace X] {f : A} :
    f ∈ Ring.nonZeroZeroDivisors A ↔ f ≠ 0 ∧ (interior f.val.zeroSet).Nonempty := by
  rw [Ring.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors, mem_zeroDivisors_iff]

/-- **Non-von Neumann regularity of proper intermediate rings**: no proper intermediate ring
$A \subsetneq C(X, \mathbb{R})$ is von Neumann regular. -/
theorem not_isVonNeumannRegular_of_ne_top (hA_ne : A ≠ ⊤) : ¬ Ring.IsVonNeumannRegular A := by
  intro hvnr
  have hex : ∃ f : C(X, ℝ), f ∉ A := by
    by_contra h
    push Not at h
    exact hA_ne ((Subring.eq_top_iff' A).mpr h)
  obtain ⟨f, hfA⟩ := hex
  let gC : C(X, ℝ) :=
    ⟨fun x ↦ (1 + (f x) ^ 2)⁻¹,
      (continuous_const.add (f.continuous.pow 2)).inv₀
        fun x ↦ (by positivity : (0 : ℝ) < 1 + (f x) ^ 2).ne'⟩
  let g : A := ⟨gC, inv_one_add_sq_mem f⟩
  obtain ⟨h, hghg⟩ := hvnr.exists_mul_self g
  have hh_eq : ∀ x : X, h.val x = 1 + (f x) ^ 2 := fun x ↦ by
    have hpos : (0 : ℝ) < 1 + (f x) ^ 2 := by positivity
    have hgx_ne : gC x ≠ 0 := inv_ne_zero hpos.ne'
    have hx : gC x * h.val x * gC x = gC x := congrArg (fun k : A ↦ k.val x) hghg
    have hmul : gC x * h.val x = 1 :=
      mul_right_cancel₀ hgx_ne (by simpa [one_mul] using hx)
    have hval : (1 + (f x) ^ 2)⁻¹ * h.val x = 1 := hmul
    calc h.val x = (1 + (f x) ^ 2) * ((1 + (f x) ^ 2)⁻¹ * h.val x) := by
          rw [mul_inv_cancel_left₀ hpos.ne']
      _ = 1 + (f x) ^ 2 := by rw [hval, mul_one]
  have hf_mem : f ∈ A := by
    refine mem_of_forall_abs_le h.property fun x ↦ ?_
    rw [hh_eq x, abs_of_pos (by positivity : (0 : ℝ) < 1 + (f x) ^ 2)]
    have h0 : 0 ≤ (|f x| - 1) ^ 2 := sq_nonneg _
    have habs_sq : |f x| ^ 2 = (f x) ^ 2 := sq_abs (f x)
    nlinarith
  exact hfA hf_mem

/-- Every von Neumann regular intermediate ring $A \in \Sigma(X)$ coincides with
$C(X, \mathbb{R})$. -/
theorem eq_top_of_isVonNeumannRegular (hvnr : Ring.IsVonNeumannRegular A) : A = ⊤ :=
  by_contra fun hne ↦ not_isVonNeumannRegular_of_ne_top hne hvnr

end IsIntermediateRing

/-- Concrete witness on $\mathbb{R}$: the bounded subring $C^*(\mathbb{R})$ is not von Neumann
regular. -/
theorem not_isVonNeumannRegular_boundedSubring_real :
    ¬ Ring.IsVonNeumannRegular (boundedSubring ℝ) :=
  IsIntermediateRing.not_isVonNeumannRegular_of_ne_top boundedSubring_real_ne_top

end BumpZeroDivisorsAndVNR

end ContinuousMap
