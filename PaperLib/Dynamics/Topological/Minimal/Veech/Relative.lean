/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Dynamics.Minimal.StrictlyAI
public import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Algebra.Group.Shrink
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact

/-!
# Relative equicontinuity in a minimal left ideal

The common domain is a minimal left ideal of the ultrafilter semigroup. A point of
the ideal acts by a continuous right translation. We make no continuity assumption
on left translations.

For a factor relation `E`, consider the graphs of right translations by elements
fixing the distinguished point in that factor. On these graphs one can move either
end of a pair. Intersecting closures of invariant diagonal neighborhoods, restricted
to the graphs, gives `Near`. The relation `Cut` also allows the second coordinate to
move inside a fiber of the observation `F`. If the graphs cover the observed fibers
after taking limits, this is a closed equivalence relation.

## Main definitions

* `MinimalIdeal` records the algebra and right translations at a chosen idempotent.
* `Stable` and `Invariant` express diagonal stability under multiplication and scalar action.
* `IdealAction` relates these two actions.
* `FiberRelation` is a closed left-stable equivalence relation. Its `Stab` predicate and
  `graphs` set describe right translations fixing the distinguished class.
* `FiberRelation.Near` tests pairs against open neighborhoods of the diagonal.
* `FiberRelation.Covered` describes graph coverage relative to an observation.
* `FiberRelation.Cut` and `FiberRelation.refine` give the relative refinement.
* `FiberRelation.Equivariant` expresses preservation by the scalar action.

## Main results

* `FiberRelation.stab_base_mul_of_forall_cut` compares the stabilizers of two relations
  when refinement is stationary and the open tests separate the observed class.
* `FiberRelation.exists_isClosed_invariant_disjoint_cut` separates the cut from a closed set.
* `isIsometricFactor_of_invariant_separation` supplies a continuous invariant fiber metric.
* `exists_minimalIdeal_isFactorMap` gives a minimal ideal mapping onto a flow at a distal point.

## References

* R. Ellis, *The Veech structure theorem*, Trans. Amer. Math. Soc. 186 (1973), 203–218.
  See Proposition 1.3 on open point-distal extensions. DOI 10.1090/S0002-9947-1973-0350712-1.
* J. de Vries, *Elements of Topological Dynamics*, Kluwer Academic Publishers (1993),
  Chapter V, Remark 5.20(2) on invariant fiber metrics, and Chapter VI, Theorem 4.12
  on open point-distal extensions.
  DOI 10.1007/978-94-015-8171-4.
-/

public section

open Set Function TopologicalSpace MulAction
open scoped Topology Pointwise

noncomputable section

universe u v

namespace PaperLib.Veech

/-- A distinguished right identity in a semigroup with continuous right translations,
such that every element can be multiplied on the left to this identity. -/
class MinimalIdeal {M : Type u} [TopologicalSpace M] [Mul M] (base : M) : Prop where
  /-- The chosen point is a right identity. -/
  mul_base (p : M) : p * base = p
  /-- Some left translate of every element is the chosen point. -/
  exists_mul_eq_base (p : M) : ∃ t : M, t * p = base
  /-- Every right translation is continuous. -/
  continuous_mul_right (p : M) : Continuous (· * p)

attribute [fun_prop] MinimalIdeal.continuous_mul_right

/-- Stability of a set of pairs under simultaneous left multiplication. -/
def Stable {M : Type*} [Mul M] (C : Set (M × M)) : Prop :=
  ∀ t a b : M, (a, b) ∈ C → (t * a, t * b) ∈ C

/-- Test stability on the two coordinates of each pair. -/
theorem stable_iff {M : Type*} [Mul M] {C : Set (M × M)} :
    Stable C ↔ ∀ t a b : M, (a, b) ∈ C → (t * a, t * b) ∈ C := Iff.rfl

/-- Invariance of a set of pairs under the diagonal scalar action. -/
def Invariant (G : Type*) {M : Type*} [SMul G M] (C : Set (M × M)) : Prop :=
  ∀ g : G, ∀ p q : M, (p, q) ∈ C → (g • p, g • q) ∈ C

/-- Test invariance on the two coordinates of each pair. -/
theorem invariant_iff {G M : Type*} [SMul G M] {C : Set (M × M)} :
    Invariant G C ↔ ∀ g : G, ∀ p q : M, (p, q) ∈ C → (g • p, g • q) ∈ C := Iff.rfl

/-- Continuous scalar maps preserve diagonal invariance on passing to the closure. -/
theorem Invariant.closure {G M : Type*} [TopologicalSpace M] [SMul G M]
    [ContinuousConstSMul G M] {C : Set (M × M)} (hi : Invariant G C) :
    Invariant G (_root_.closure C) := by
  intro g p q h
  exact MapsTo.closure (f := fun z : M × M ↦ (g • z.fst, g • z.snd))
    (fun z hz ↦ hi g z.fst z.snd hz)
    ((continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)) h

/-- Scalars commute with right translation, and closed invariant relations are stable
under simultaneous left multiplication by any element of the ideal. -/
class IdealAction (G M : Type*) [TopologicalSpace M] [Mul M] [SMul G M] : Prop
    extends IsScalarTower G M M where
  /-- Every closed diagonally invariant set is stable under all left translations. -/
  stable_of_isClosed_invariant {C : Set (M × M)} : IsClosed C → Invariant G C → Stable C

section Algebra

variable {M : Type u} [TopologicalSpace M] [Semigroup M] {base : M} [MinimalIdeal base]

/-- Right multiplication by the chosen idempotent fixes every point. -/
@[simp] theorem mul_base (p : M) : p * base = p := MinimalIdeal.mul_base (base := base) p

/-- Left multiplication by the chosen point is idempotent. -/
theorem base_mul_base_mul (base : M) [MinimalIdeal base] (p : M) :
    base * (base * p) = base * p := by rw [← mul_assoc, mul_base (base := base)]

private theorem cancel_right (base : M) [MinimalIdeal base] {a b p : M}
    (h : a * p = b * p) : a = b := by
  obtain ⟨t, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) p
  obtain ⟨s, hs⟩ := MinimalIdeal.exists_mul_eq_base (base := base) t
  have hs' : s = base * p := by
    calc
      _ = s * (t * p) := by rw [ht, mul_base (base := base)]
      _ = _ := by rw [← mul_assoc, hs]
  have he (z : M) : z * p * t = z := by
    have heq : z * p = z * s := by rw [hs', ← mul_assoc, mul_base (base := base)]
    rw [heq, mul_assoc, hs, mul_base (base := base)]
  exact (he a).symm.trans ((congrArg (· * t) h).trans (he b))

/-- A left inverse relative to the base undoes right translation on the entire ideal. -/
theorem mul_mul_of_mul_eq_base {t p : M} (ht : t * p = base) (a : M) : a * p * t = a := by
  apply cancel_right base (p := p)
  rw [mul_assoc (a * p), ht, mul_base (base := base)]

end Algebra

/-- A closed equivalence relation stable under all left translations. -/
@[ext] structure FiberRelation (M : Type u) [TopologicalSpace M] [Mul M] extends Setoid M where
  /-- Related pairs form a closed subset of the product. -/
  isClosed : IsClosed {z : M × M | r z.fst z.snd}
  /-- Left multiplication preserves the relation. -/
  mul_left : ∀ t, ∀ ⦃a b⦄, r a b → r (t * a) (t * b)

namespace FiberRelation

section Definitions

variable {M : Type u} [TopologicalSpace M] [Mul M] (E : FiberRelation M)
  {base a b : M}

/-- Membership in the class of the distinguished point. -/
def Stab (base h : M) : Prop := E.r base h

/-- Stabilizer membership means being related to the distinguished point. -/
theorem stab_iff : E.Stab base a ↔ E.r base a := Iff.rfl

/-- Pairs on the graphs of right translations by stabilizer elements. -/
def graphs (base : M) : Set (M × M) := {z | ∃ h, E.Stab base h ∧ z.fst * h = z.snd}

/-- A graph pair has a stabilizer element translating its first coordinate to its second. -/
@[simp] theorem mem_graphs :
    (a, b) ∈ E.graphs base ↔ ∃ h, E.Stab base h ∧ a * h = b := Iff.rfl

/-- Every right translation by a stabilizer element contributes its graph. -/
theorem pair_mul_mem_graphs {p h : M} (hh : E.Stab base h) :
    (p, p * h) ∈ E.graphs base := E.mem_graphs.mpr ⟨h, hh, rfl⟩

/-- A left translation carrying the first point to the base sends the second to its class. -/
theorem stab_mul_of_rel {c : M} (hh : E.r a b) (ht : c * a = base) :
    E.Stab base (c * b) := by
  rw [stab_iff, ← ht]
  exact E.mul_left c hh

/-- Regional proximity tested by graph pairs in open diagonal neighborhoods whose
complements are stable under simultaneous left translations. -/
def Near (base a b : M) : Prop :=
  ∀ U : Set (M × M), IsOpen U → Stable Uᶜ → (∀ t, (t, t) ∈ U) →
    (a, b) ∈ closure (E.graphs base ∩ U)

/-- Characterize proximity by approximation in each admissible neighborhood. -/
theorem near_iff : E.Near base a b ↔
    ∀ U : Set (M × M), IsOpen U → Stable Uᶜ → (∀ t, (t, t) ∈ U) →
      (a, b) ∈ closure (E.graphs base ∩ U) := Iff.rfl

/-- Invariance of a factor relation under a scalar action. -/
def Equivariant (G : Type*) [SMul G M] : Prop :=
  ∀ g : G, ∀ ⦃a b⦄, E.r a b → E.r (g • a) (g • b)

/-- Equivariance amounts to preservation of related pairs by each scalar. -/
theorem equivariant_iff (G : Type*) [SMul G M] : E.Equivariant G ↔
    ∀ g : G, ∀ ⦃a b⦄, E.r a b → E.r (g • a) (g • b) := Iff.rfl

variable (F : FiberRelation M)

/-- Every related pair lifts, modulo the observation, to the closure of the graphs. -/
def Covered (base : M) : Prop :=
  ∀ ⦃a b⦄, E.r a b → ∃ r, (a, r) ∈ closure (E.graphs base) ∧ F.r r b

/-- Characterize coverage by witnesses in the observed fibers. -/
theorem covered_iff : E.Covered F base ↔
    ∀ ⦃a b⦄, E.r a b → ∃ r, (a, r) ∈ closure (E.graphs base) ∧ F.r r b := Iff.rfl

/-- Related pairs that are near modulo the observation on the second coordinate. -/
def Cut (base a b : M) : Prop := E.r a b ∧ ∃ r, E.Near base a r ∧ F.r r b

/-- A cut consists of a related pair and a near lift of its second coordinate. -/
theorem cut_def : E.Cut F base a b ↔ E.r a b ∧ ∃ r, E.Near base a r ∧ F.r r b := Iff.rfl

private theorem refl (a : M) : E.r a a := E.iseqv.refl a
private theorem symm (hab : E.r a b) : E.r b a := E.iseqv.symm hab
private theorem trans {c : M} (hab : E.r a b) (hbc : E.r b c) : E.r a c := E.iseqv.trans hab hbc

/-- The near relation is closed. -/
theorem near_closed : IsClosed {z : M × M | E.Near base z.fst z.snd} := by
  apply isClosed_of_closure_subset
  intro p hp U ho hs hd
  exact closure_minimal (s := {z : M × M | E.Near base z.fst z.snd})
    (t := closure (E.graphs base ∩ U)) (fun _ h ↦ h U ho hs hd) isClosed_closure hp
/-- Near pairs are limits of pairs on the stabilizer graphs. -/
theorem near_graphs (hab : E.Near base a b) : (a, b) ∈ closure (E.graphs base) := by
  simpa using hab univ isOpen_univ (by intro _ _ _ h; exact h.elim) (fun _ ↦ mem_univ _)

variable [CompactSpace M] in
/-- In a compact ideal the cut is closed, even without graph coverage. -/
theorem isClosed_cut : IsClosed {z : M × M | E.Cut F base z.fst z.snd} := by
  let A := {z : (M × M) × M | E.Near base z.fst.fst z.snd ∧ F.r z.snd z.fst.snd}
  have hc : IsClosed A :=
    (E.near_closed.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (F.isClosed.preimage (continuous_snd.prodMk continuous_fst.snd))
  convert E.isClosed.inter (isClosedMap_fst_of_compactSpace A hc) using 1
  ext ⟨p, q⟩
  exact and_congr_right fun _ ↦ ⟨fun ⟨r, hr⟩ ↦ ⟨((p, q), r), hr, rfl⟩, by
    rintro ⟨⟨z, r⟩, h, hz⟩
    dsimp only at hz
    exact ⟨r, hz ▸ h⟩⟩

end Definitions

variable {M : Type u} [TopologicalSpace M] [Semigroup M] {base : M} [MinimalIdeal base]
  (E : FiberRelation M) {a b c h : M}

/-- Right multiplication by a stabilizer element preserves each class. -/
theorem rel_mul_of_stab (hh : E.Stab base h) (p : M) : E.r p (p * h) := by
  simpa only [mul_base (base := base)] using E.mul_left p (E.stab_iff.mp hh)

private theorem stab_of_mul_eq_base (hh : E.Stab base h) (ht : c * h = base) :
    E.Stab base c := by
  have e := E.mul_left c (E.stab_iff.mp hh)
  rw [mul_base (base := base), ht] at e
  exact E.symm e

private theorem diag (p : M) : (p, p) ∈ E.graphs base := ⟨base, E.refl _, mul_base (base := base) p⟩

private theorem graphs_rel (hz : (a, b) ∈ E.graphs base) : E.r a b := by
  obtain ⟨h, hh, he⟩ := E.mem_graphs.mp hz
  rw [← he]
  exact rel_mul_of_stab E hh a

private theorem graphs_symm (hz : (a, b) ∈ E.graphs base) : (b, a) ∈ E.graphs base := by
  obtain ⟨h, hh, he⟩ := E.mem_graphs.mp hz
  obtain ⟨t, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) h
  exact E.mem_graphs.mpr ⟨t, stab_of_mul_eq_base E hh ht, by rw [← he, mul_mul_of_mul_eq_base ht]⟩

private theorem graphs_trans (hab : (a, b) ∈ E.graphs base) (hbc : (b, c) ∈ E.graphs base) :
    (a, c) ∈ E.graphs base := by
  obtain ⟨h, hh, e⟩ := E.mem_graphs.mp hab
  obtain ⟨k, hk, f⟩ := E.mem_graphs.mp hbc
  exact E.mem_graphs.mpr ⟨h * k, E.trans hh (rel_mul_of_stab E hk h), by
    rw [← mul_assoc, e]
    exact f⟩

/-- Every point is near itself. -/
theorem near_refl (a : M) : E.Near base a a :=
  fun _ _ _ hu ↦ subset_closure ⟨E.diag a, hu a⟩

/-- Near pairs are related in the original factor. -/
theorem near_rel (hab : E.Near base a b) : E.r a b :=
  closure_minimal (fun _ hz ↦ E.graphs_rel hz) E.isClosed (E.near_graphs hab)

/-- Proximity is symmetric. -/
theorem near_symm (hab : E.Near base a b) : E.Near base b a := by
  intro U ho hs hd
  have h := hab _ (ho.preimage continuous_swap) (fun t x y h ↦ hs t y x h) hd
  have hm : MapsTo Prod.swap (E.graphs base ∩ Prod.swap ⁻¹' U) (E.graphs base ∩ U) :=
    fun z hz ↦ ⟨E.graphs_symm hz.left, hz.right⟩
  exact hm.closure continuous_swap h

/-- Right translation by a stabilizer element preserves proximity. -/
theorem near_right (hab : E.Near base a b) (hh : E.Stab base h) : E.Near base (a * h) (b * h) := by
  intro U ho hs hd
  let f : M × M → M × M := fun z ↦ (z.fst * h, z.snd * h)
  have hc := MinimalIdeal.continuous_mul_right (base := base) h
  have hf : Continuous f := (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
  have hst : Stable (f ⁻¹' U)ᶜ := by
    intro t x y hxy
    simp only [Set.mem_compl_iff, Set.mem_preimage, f]
    rw [mul_assoc, mul_assoc]
    exact hs t _ _ hxy
  refine MapsTo.closure (f := f) ?_ hf (hab _ (ho.preimage hf) hst fun t ↦ hd _)
  exact fun z hz ↦ ⟨E.graphs_trans (E.graphs_symm (E.pair_mul_mem_graphs hh))
    (E.graphs_trans hz.left (E.pair_mul_mem_graphs hh)), hz.right⟩

section Action

variable {G : Type v} [SMul G M] [cts : ContinuousConstSMul G M] [act : IdealAction G M]

private theorem graphs_invariant (G : Type v) [SMul G M] [IdealAction G M] (base : M) :
    Invariant G (E.graphs base) := by
  intro g p q h
  obtain ⟨k, hk, rfl⟩ := E.mem_graphs.mp h
  exact E.mem_graphs.mpr ⟨k, hk, smul_mul_assoc g p k⟩

private theorem invariant_graphs_inter (G : Type v) [SMul G M] [IdealAction G M]
    {U : Set (M × M)} (base : M) [MinimalIdeal base] (hs : Stable Uᶜ) :
    Invariant G (E.graphs base ∩ U) := by
  rintro g a b ⟨hg, hu⟩
  refine ⟨E.graphs_invariant G base g a b hg, ?_⟩
  obtain ⟨k, _, rfl⟩ := E.mem_graphs.mp hg
  obtain ⟨t, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) (g • a)
  by_contra hn
  have hn' := hs (a * t) (g • a) (g • (a * k)) hn
  rw [← smul_mul_assoc, ← mul_assoc (a * t), mul_assoc a t, ht, mul_base (base := base)] at hn'
  exact hn' hu

include act cts in
private theorem stable_closure (base : M) [MinimalIdeal base] {U : Set (M × M)} (hs : Stable Uᶜ) :
    Stable (closure (E.graphs base ∩ U)) :=
  IdealAction.stable_of_isClosed_invariant isClosed_closure
    (E.invariant_graphs_inter G base hs).closure

include act cts in
/-- Left multiplication by any ideal element preserves proximity. -/
theorem near_left (hab : E.Near base a b) (p : M) : E.Near base (p * a) (p * b) :=
  fun _ ho hs hd ↦ E.stable_closure (G := G) base hs p a b (hab _ ho hs hd)

/-- Proximity is invariant under the scalar action. -/
theorem near_smul (g : G) (h : E.Near base a b) : E.Near base (g • a) (g • b) :=
  fun _ ho hs hd ↦ (E.invariant_graphs_inter G base hs).closure g _ _ (h _ ho hs hd)

private theorem step_near (hab : E.Near base a b) (hd : (a, c) ∈ E.graphs base)
    {U : Set (M × M)} (ho : IsOpen U) (hs : Stable Uᶜ) (hu : (c, a) ∈ U) :
    (c, b) ∈ closure (E.graphs base ∩ U) := by
  obtain ⟨k, hk, he⟩ := E.mem_graphs.mp hd
  subst c
  let f : M × M → M × M := fun z ↦ (z.fst * k, z.snd)
  have hf : Continuous f :=
    ((MinimalIdeal.continuous_mul_right (base := base) k).comp continuous_fst).prodMk
      continuous_snd
  have hst : Stable (f ⁻¹' U)ᶜ := by
    intro t x y hxy
    simp only [Set.mem_compl_iff, Set.mem_preimage, f]
    rw [mul_assoc]
    exact hs t _ _ hxy
  have hdiag : ∀ t, (t, t) ∈ f ⁻¹' U := by
    intro t
    by_contra ht
    obtain ⟨s, hs'⟩ := MinimalIdeal.exists_mul_eq_base (base := base) t
    have h' := hst (a * s) t t ht
    rw [mul_assoc, hs', mul_base (base := base)] at h'
    exact h' hu
  refine MapsTo.closure (f := f) ?_ hf (hab _ (ho.preimage hf) hst hdiag)
  exact fun _ hz ↦ ⟨E.graphs_trans (E.graphs_symm (E.pair_mul_mem_graphs hk)) hz.left, hz.right⟩

include act cts

private theorem near_shift (hh : E.Near base base h) (hab : E.Near base a b)
    : E.Near base a (b * h) := by
  intro U ho hs hd
  let f : M × M → M × M := fun z ↦ (z.fst, z.snd * h)
  have hf : Continuous f := continuous_fst.prodMk
      ((MinimalIdeal.continuous_mul_right (base := base) h).comp continuous_snd)
  refine closure_minimal (t := f ⁻¹' closure (E.graphs base ∩ U)) ?_
    (isClosed_closure.preimage hf) (hab U ho hs hd)
  rintro ⟨x, y⟩ ⟨hg, hu⟩
  have hn := E.near_left (G := G) hh y
  rw [mul_base (base := base)] at hn
  exact E.step_near hn (E.graphs_symm hg) ho hs hu

/-- Proximity is transitive when the middle and last points are fixed by the base. -/
theorem near_trans (hab : E.Near base a b) (hbc : E.Near base b c)
    (hb : base * b = b) (hc : base * c = c) : E.Near base a c := by
  obtain ⟨t, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) b
  have hn := E.near_left (G := G) hbc t
  rw [ht] at hn
  have he : b * t = base := by simpa only [hb] using mul_mul_of_mul_eq_base ht (base : M)
  simpa only [← mul_assoc, he, hc] using E.near_shift (G := G) hn hab

/-- A closed invariant barrier around pairs which are not near. -/
private theorem barrier (U : Set (M × M)) (ho : IsOpen U) (hs : Stable Uᶜ)
    (hd : ∀ t, (t, t) ∈ U) (hn : E.Near base (base * a) (base * b))
    (hV : (a, b) ∈ closure (E.graphs base ∩ (closure (E.graphs base ∩ U))ᶜ)) : False := by
  let V := (closure (E.graphs base ∩ U))ᶜ
  have st : Stable Vᶜ := by simpa [V] using E.stable_closure (G := G) base hs
  have hp := E.stable_closure (G := G) base st base a b hV
  obtain ⟨s, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) (base * b)
  have hn' := E.near_left (G := G) (E.near_symm hn) s
  rw [ht] at hn'
  let k := s * (base * a)
  let f : M × M → M × M := fun z ↦ (z.fst, z.snd * k)
  have hf : Continuous f := continuous_fst.prodMk
      ((MinimalIdeal.continuous_mul_right (base := base) k).comp continuous_snd)
  have hnot : (base * a, base * b) ∈ f ⁻¹' Uᶜ := by
    refine closure_minimal ?_ (ho.isClosed_compl.preimage hf) hp
    rintro ⟨x, y⟩ ⟨hxy, hv⟩ hy
    have hn'' : E.Near base (y * k) y := by
      have he := E.near_left (G := G) hn' y
      rw [mul_base (base := base)] at he
      exact E.near_symm he
    have hk : E.Stab base k := E.stab_iff.mpr (E.near_rel hn')
    exact hv (E.step_near hn'' (E.graphs_trans
      (E.graphs_symm (E.pair_mul_mem_graphs hk)) (E.graphs_symm hxy)) ho hs hy)
  have he : base * b * s = base := by
    simpa only [← mul_assoc, mul_base (base := base)] using mul_mul_of_mul_eq_base ht (base : M)
  simp only [Set.mem_preimage, f, k] at hnot
  rw [← mul_assoc (base * b), he, ← mul_assoc, mul_base (base := base)] at hnot
  exact hnot (hd _)

private theorem near_of_project (hg : (a, b) ∈ closure (E.graphs base))
    (hn : E.Near base (base * a) (base * b)) : E.Near base a b := by
  intro U ho hs hd
  by_contra h
  apply E.barrier (G := G) U ho hs hd hn
  apply mem_closure_iff.mpr
  intro O hO hm
  obtain ⟨z, ⟨hz, hv⟩, hzg⟩ :=
    mem_closure_iff.mp hg _ (hO.inter isClosed_closure.isOpen_compl) ⟨hm, h⟩
  exact ⟨z, hz, hzg, hv⟩

end Action

/-- Translate two base_mul_base_mul base points to one another while fixing their images. -/
private theorem align (F : FiberRelation M) (hab : E.r a b) (hf : F.r a b)
    (ha : base * a = a) (hb : base * b = b) :
    ∃ k, E.Stab base k ∧ F.Stab base k ∧ a * k = b := by
  obtain ⟨s, hs⟩ := MinimalIdeal.exists_mul_eq_base (base := base) a
  refine ⟨s * b, stab_mul_of_rel E hab hs, stab_mul_of_rel F hf hs, ?_⟩
  have hmul : a * s = base := by simpa only [ha] using mul_mul_of_mul_eq_base hs base
  rw [← mul_assoc, hmul, hb]

variable (F : FiberRelation M)
private theorem closure_graphs_rel (h : (a, b) ∈ closure (E.graphs base)) : E.r a b :=
  closure_minimal (fun _ hz ↦ E.graphs_rel hz) E.isClosed h

private theorem map_graphs {k : M} (hk : E.Stab base k) {p q : M}
    (h : (p, q) ∈ closure (E.graphs base)) :
    (p, q * k) ∈ closure (E.graphs base) := by
  let f : M × M → M × M := fun z ↦ (z.fst, z.snd * k)
  exact MapsTo.closure (f := f) (fun _ h' ↦ E.graphs_trans h' (E.pair_mul_mem_graphs hk))
    (continuous_fst.prodMk
      ((MinimalIdeal.continuous_mul_right (base := base) k).comp continuous_snd)) h

section Refinement

variable {G : Type v} [SMul G M] [cts : ContinuousConstSMul G M] [act : IdealAction G M]

include act cts

/-- Under coverage, the cut on related pairs can be tested on base translates using a
common stabilizer element. -/
theorem cut_iff (cov : E.Covered F base) (hab : E.r a b) :
    E.Cut F base a b ↔
      ∃ k, E.Stab base k ∧ F.Stab base k ∧ E.Near base (base * a) (base * b * k) := by
  constructor
  · rintro ⟨-, r, hn, hf⟩
    obtain ⟨k, hk, hf', he⟩ := E.align F (E.mul_left base (E.trans (E.symm hab) (E.near_rel hn)))
      (F.mul_left base (F.symm hf)) (base_mul_base_mul base b) (base_mul_base_mul base r)
    exact ⟨k, hk, hf', he.symm ▸ E.near_left (G := G) hn base⟩
  · rintro ⟨k, hk, hf, hn⟩
    obtain ⟨r, hr, hrb⟩ := cov hab
    obtain ⟨s, hs, hfs, he⟩ := E.align F
      (E.mul_left base (E.trans (E.symm (E.closure_graphs_rel hr)) hab))
      (F.mul_left base hrb) (base_mul_base_mul base r) (base_mul_base_mul base b)
    refine ⟨hab, r * s * k, E.near_of_project (G := G) ?_ ?_,
      F.trans (F.symm (rel_mul_of_stab F hf _)) (F.trans (F.symm (rel_mul_of_stab F hfs _)) hrb)⟩
    · exact E.map_graphs hk (E.map_graphs hs hr)
    · rwa [← mul_assoc, ← mul_assoc, he]

/-- Under graph coverage the cut is symmetric. -/
theorem cut_symm (cov : E.Covered F base) (hab : E.Cut F base a b) : E.Cut F base b a := by
  obtain ⟨k, hk, hf, hn⟩ := (E.cut_iff (G := G) F cov hab.left).mp hab
  obtain ⟨l, hl⟩ := MinimalIdeal.exists_mul_eq_base (base := base) k
  refine (E.cut_iff (G := G) F cov (E.symm hab.left)).mpr
    ⟨l, stab_of_mul_eq_base E hk hl, stab_of_mul_eq_base F hf hl, ?_⟩
  simpa only [mul_mul_of_mul_eq_base hl] using
    E.near_right (E.near_symm hn) (stab_of_mul_eq_base E hk hl)

/-- Under graph coverage the cut is transitive. -/
theorem cut_trans (cov : E.Covered F base) (hab : E.Cut F base a b) (hbc : E.Cut F base b c) :
    E.Cut F base a c := by
  obtain ⟨k, hk, hf, hn⟩ := (E.cut_iff (G := G) F cov hab.left).mp hab
  obtain ⟨l, hl, hf', hn'⟩ := (E.cut_iff (G := G) F cov hbc.left).mp hbc
  refine (E.cut_iff (G := G) F cov (E.trans hab.left hbc.left)).mpr
    ⟨l * k, E.trans hl (rel_mul_of_stab E hk l), F.trans hf' (rel_mul_of_stab F hf l), ?_⟩
  rw [← mul_assoc]
  apply E.near_trans (G := G) hn (E.near_right hn' hk) <;>
    simp only [← mul_assoc, mul_base (base := base)]

end Refinement

variable [CompactSpace M]

/-- Graph coverage makes the cut into a closed left-stable equivalence relation. -/
def refine (E : FiberRelation M) (G : Type v) [SMul G M] [ContinuousConstSMul G M]
    [IdealAction G M] (F : FiberRelation M) (cov : E.Covered F base) : FiberRelation M where
  r := E.Cut F base
  iseqv := ⟨fun p ↦ ⟨E.refl p, p, E.near_refl p, F.refl p⟩,
    E.cut_symm (G := G) F cov, E.cut_trans (G := G) F cov⟩
  isClosed := E.isClosed_cut F
  mul_left t _ _ h := by
    obtain ⟨he, r, hn, hf⟩ := h
    exact ⟨E.mul_left t he, t * r, E.near_left (G := G) hn t, F.mul_left t hf⟩

/-- Two points are related in the refinement exactly when they form a cut. -/
@[simp] theorem refine_r_iff (E : FiberRelation M) (G : Type v) [SMul G M] [ContinuousConstSMul G M]
    [IdealAction G M] (F : FiberRelation M) (cov : E.Covered F base) :
    (E.refine G F cov).r a b ↔ E.Cut F base a b := Iff.rfl

variable [T2Space M]

/-- A compact minimal set for the right stabilizer action. -/
private theorem exists_minimal_right (base : M) [MinimalIdeal base] :
    ∃ C : Set M, C.Nonempty ∧ IsClosed C ∧ C ⊆ {p | E.Stab base p} ∧
      (∀ c ∈ C, ∀ k, E.Stab base k → c * k ∈ C) ∧
      ∀ U : Set M, IsOpen U → (C ∩ U).Nonempty → ∀ c ∈ C, ∃ k, E.Stab base k ∧ c * k ∈ U := by
  let H := {p : M | E.Stab base p}
  let : SMul H M := ⟨fun k p ↦ p * k.val⟩
  have hH : IsClosed H := E.isClosed.preimage (continuous_const.prodMk continuous_id)
  have hneH : H.Nonempty := ⟨base, E.refl _⟩
  obtain ⟨C, hsub, hmin⟩ :=
    exists_isMinimalSet_of_isCompact (M := H) hneH
      hH.isCompact (by rintro k _ ⟨p, hp, rfl⟩; exact E.trans hp (rel_mul_of_stab E k.property p))
  obtain ⟨hne, hc, hi, hm⟩ := isMinimalSet_iff.mp hmin
  have hc' : ∀ c ∈ C, ∀ k, E.Stab base k → c * k ∈ C :=
    fun c h k hk ↦ hi ⟨k, hk⟩ ⟨c, h, rfl⟩
  refine ⟨C, hne, hc, hsub, hc', ?_⟩
  rintro U ho ⟨p, hp, hu⟩ c h
  let A := {x : M | ∃ k, E.Stab base k ∧ c * k = x}
  have he : closure A = C := by
    refine hm (closure_minimal ?_ hc)
      ⟨c, subset_closure ⟨base, E.refl _, mul_base (base := base) c⟩⟩
      isClosed_closure ?_
    · rintro _ ⟨k, hk, rfl⟩
      exact hc' c h k hk
    · rintro k _ ⟨q, hq, rfl⟩
      have hs : MapsTo (· * k.val) A A := by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨t * k.val, E.trans ht (rel_mul_of_stab E k.property t), (mul_assoc _ _ _).symm⟩
      exact hs.closure (MinimalIdeal.continuous_mul_right (base := base) _) hq
  obtain ⟨_, hv, k, hk, rfl⟩ := mem_closure_iff.mp (he.symm ▸ hp : p ∈ closure A) U ho hu
  exact ⟨k, hk, hv⟩

variable {G : Type v} [SMul G M] [cts : ContinuousConstSMul G M] [act : IdealAction G M]

include act cts in
omit [CompactSpace M] [T2Space M] in
private theorem dense_test (cov : E.Covered F base)
    (hall : ∀ a b, E.r a b → E.Cut F base a b) {U : Set (M × M)}
    (ho : IsOpen U) (hs : Stable Uᶜ) (hd : ∀ t, (t, t) ∈ U)
    (hr : ∀ p q k, (p, q) ∈ U → F.Stab base k → (p, q * k) ∈ U) :
    (E.graphs base) ⊆ closure (E.graphs base ∩ U) := by
  rintro ⟨p, q⟩ h
  obtain ⟨k, hk, hf, hn⟩ :=
    (E.cut_iff (G := G) F cov (E.graphs_rel h)).mp (hall _ _ (E.graphs_rel h))
  obtain ⟨t, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) k
  let f : M × M → M × M := fun z ↦ (z.fst, z.snd * t)
  have hm : MapsTo f (E.graphs base ∩ U) (E.graphs base ∩ U) :=
    fun z hz ↦ ⟨E.graphs_trans hz.left (E.pair_mul_mem_graphs (stab_of_mul_eq_base E hk ht)),
      hr _ _ _ hz.right (stab_of_mul_eq_base F hf ht)⟩
  have hcont := MinimalIdeal.continuous_mul_right (base := base) t
  have hcl := hm.closure (continuous_fst.prodMk (hcont.comp continuous_snd))
    (hn _ ho hs hd)
  dsimp only [f] at hcl
  rw [mul_mul_of_mul_eq_base ht] at hcl
  obtain ⟨l, _, hl⟩ := E.mem_graphs.mp h
  obtain ⟨w, hw⟩ := MinimalIdeal.exists_mul_eq_base (base := base) p
  have hh := E.stable_closure (G := G) base hs (p * w) _ _ hcl
  simp only [← mul_assoc, mul_base (base := base), ← hl, mul_assoc p w p, hw] at hh
  rwa [hl] at hh

omit [CompactSpace M] [T2Space M] in
private theorem finite_hits {H : Set M} (hH : ∀ k ∈ H, E.Stab base k)
    {U : Set (M × M)} (ho : IsOpen U) (hd : (E.graphs base) ⊆ closure (E.graphs base ∩ U))
    {s : Finset H} : ∃ p q, (p, q) ∈ E.graphs base ∧ ∀ k ∈ s, (p, q * k.val) ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨base, base, E.diag _, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨p, q, hg, hu⟩ := ih
    obtain ⟨t, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) k.val
    let O := ⋂ j ∈ s, {z : M × M | (z.fst, z.snd * t * j.val) ∈ U}
    have hc := MinimalIdeal.continuous_mul_right (base := base)
    have hO : IsOpen O := isOpen_biInter_finset fun j _ ↦ ho.preimage
      (continuous_fst.prodMk (((hc j.val).comp (hc t)).comp continuous_snd))
    have hk := hH k.val k.property
    obtain ⟨⟨a, b⟩, hm, h', hU⟩ := mem_closure_iff.mp
      (hd (E.graphs_trans hg (E.pair_mul_mem_graphs hk))) O hO
      (mem_iInter₂.mpr fun j hj ↦ by
        simp only [Set.mem_ofPred_eq]
        rw [mul_mul_of_mul_eq_base ht]
        exact hu j hj)
    refine ⟨a, b * t, E.graphs_trans h' (E.pair_mul_mem_graphs (stab_of_mul_eq_base E hk ht)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [mul_assoc, ht, mul_base (base := base)]
      exact hU
    · exact mem_iInter₂.mp hm j hj'

include act cts in
/-- Suppose the graphs cover the observed fibers, the cut contains every related pair,
and countably many open diagonal tests with stable complements are preserved by the
observed stabilizer and detect its base class. Each element stabilizing the first
factor then has a base translate stabilizing the observation. -/
theorem stab_base_mul_of_forall_cut (cov : E.Covered F base) (U : ℕ → Set (M × M))
    (ho : ∀ n, IsOpen (U n)) (hs : ∀ n, Stable (U n)ᶜ)
    (hd : ∀ n t, (t, t) ∈ U n)
    (hr : ∀ n p q k, (p, q) ∈ U n → F.Stab base k → (p, q * k) ∈ U n)
    (hsep : ∀ p, (∀ n, (base, p) ∈ U n) → F.Stab base p)
    (hall : ∀ a b, E.r a b → E.Cut F base a b) : ∀ p, E.Stab base p → F.Stab base (base * p) := by
  obtain ⟨C, hne, hc, hsub, hi, hm⟩ := E.exists_minimal_right base
  let H := {k : M | E.Stab base k}
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc.isCompact
  let V (n : ℕ) := {c : C | (base, c.val) ∈ U n}
  have hopen (n) : IsOpen (V n) := (ho n).preimage (continuous_const.prodMk continuous_subtype_val)
  have hden (n) : Dense (V n) := by
    apply dense_iff_inter_open.mpr
    rintro O hO ⟨c, hm'⟩
    obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp hO
    let A (k : H) : Set M := (· * k.val) ⁻¹' W
    have hcover : C ⊆ ⋃ k : H, A k := by
      intro x hx
      obtain ⟨k, hk, h⟩ := hm W hw ⟨c, c.property, hm'⟩ x hx
      exact mem_iUnion.mpr ⟨⟨k, hk⟩, h⟩
    obtain ⟨s, hcov⟩ := hc.isCompact.elim_finite_subcover A
      (fun k ↦ hw.preimage (MinimalIdeal.continuous_mul_right (base := base) k.val)) hcover
    obtain ⟨p, q, hg, ht⟩ := E.finite_hits (s := s) (fun _ h ↦ h) (ho n)
      (E.dense_test (G := G) F cov hall (ho n) (hs n) (hd n) (hr n))
    obtain ⟨l, hl, he⟩ := E.mem_graphs.mp hg
    obtain ⟨t, ht'⟩ := MinimalIdeal.exists_mul_eq_base (base := base) c.val
    have hct := hi _ (hi _ c.property _ (stab_of_mul_eq_base E (hsub c.property) ht')) l hl
    obtain ⟨k, hk, hmem⟩ := mem_iUnion₂.mp (hcov hct)
    refine ⟨⟨_, hi _ hct k.val k.property⟩, hmem, ?_⟩
    by_contra hn
    have hbad := hs n p base (c.val * t * l * k.val) hn
    rw [mul_base (base := base), ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_mul_of_mul_eq_base ht', he] at hbad
    exact hbad (ht k hk)
  obtain ⟨c, hcC⟩ := hne
  have he : ∀ w ∈ C, F.Stab base w := by
    intro w hw
    have hh : Dense {z : C | F.Stab base z.val} :=
      (dense_iInter_of_isOpen hopen hden).mono fun z hz ↦ hsep z.val (fun n ↦ mem_iInter.mp hz n)
    have hcl : IsClosed {z : C | F.Stab base z.val} :=
      F.isClosed.preimage (continuous_const.prodMk continuous_subtype_val)
    exact (hcl.closure_eq ▸ hh (⟨w, hw⟩ : C) : (⟨w, hw⟩ : C) ∈ {z : C | F.Stab base z.val})
  intro p hp
  have h1 := he c hcC
  have h2 := he _ (hi c hcC p hp)
  obtain ⟨t, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) c
  have h3 := F.mul_left t (F.trans (F.symm h1) h2)
  rw [← mul_assoc, ht] at h3
  exact h3

end FiberRelation

/-! ### Invariant neighborhoods of the relative diagonal -/

namespace FiberRelation

variable {M : Type u} [TopologicalSpace M] [Semigroup M]
  {G : Type v} [SMul G M] [ContinuousConstSMul G M] [IdealAction G M]
  (E F : FiberRelation M) {base p q : M} [MinimalIdeal base]

/-- Scalars preserving both relations preserve the cut even without graph coverage. -/
theorem cut_smul (he : E.Equivariant G) (hf : F.Equivariant G) (g : G)
    (h : E.Cut F base p q) : E.Cut F base (g • p) (g • q) := by
  obtain ⟨hp, r, hn, hr⟩ := h
  exact ⟨he g hp, g • r, E.near_smul g hn, hf g hr⟩

variable [CompactSpace M] in
/-- Under coverage, equivariance of both factor relations passes to the refinement. -/
theorem equivariant_refine (cov : E.Covered F base) (he : E.Equivariant G)
    (hf : F.Equivariant G) : (E.refine G F cov).Equivariant G :=
  fun g _ _ h ↦ E.cut_smul F he hf g h

private theorem avoid (G : Type v) [SMul G M] [ContinuousConstSMul G M]
    [IdealAction G M]
    {K : Set (M × M)} (hc : IsCompact K) (hg : K ⊆ closure (E.graphs base))
    (hn : ∀ z ∈ K, ¬ E.Near base z.fst z.snd) :
    ∃ B, K ⊆ B ∧ IsClosed B ∧ Invariant G B ∧ ∀ z ∈ B, ¬ E.Near base z.fst z.snd := by
  refine hc.induction_on ⟨∅, Subset.rfl, isClosed_empty, fun _ _ _ h ↦ h.elim,
    fun _ h ↦ h.elim⟩ ?_ ?_ ?_
  · rintro s t hst ⟨B, hb, hB⟩
    exact ⟨B, hst.trans hb, hB⟩
  · rintro s t ⟨A, ha, ca, ia, na⟩ ⟨B, hb, cb, ib, nb⟩
    refine ⟨A ∪ B, union_subset_union ha hb, ca.union cb, ?_, ?_⟩
    · exact fun g p q h ↦ h.imp (ia g p q) (ib g p q)
    · exact fun z h ↦ h.elim (na z) (nb z)
  · intro x hx
    have hnx := hn x hx
    unfold Near at hnx
    simp only [not_forall] at hnx
    obtain ⟨U, ho, hs, hd, hm⟩ := hnx
    let V := (closure (E.graphs base ∩ U))ᶜ
    have hV : IsOpen V := isClosed_closure.isOpen_compl
    have hst : Stable Vᶜ := by simpa [V] using E.stable_closure (G := G) base hs
    refine ⟨K ∩ V, inter_mem_nhdsWithin _ (hV.mem_nhds hm),
      closure (E.graphs base ∩ V), ?_, isClosed_closure,
        (E.invariant_graphs_inter G base hst).closure, ?_⟩
    · rintro z ⟨hz, hv⟩
      apply mem_closure_iff.mpr
      intro W hw hzw
      obtain ⟨y, ⟨hwy, hvy⟩, hy⟩ := mem_closure_iff.mp (hg hz) _ (hw.inter hV) ⟨hzw, hv⟩
      exact ⟨y, hwy, hy, hvy⟩
    · exact fun _ h hn' ↦ E.barrier (G := G) U ho hs hd (E.near_left (G := G) hn' base) h

private def separatingTriples (base : M) (B : Set (M × M)) : Set ((M × M) × M) :=
  {z | E.r z.fst.fst z.fst.snd ∧ (z.fst.fst, z.snd) ∈ closure (E.graphs base) ∧
    F.r z.snd z.fst.snd ∧ ∀ k, E.Stab base k → F.Stab base k → (z.fst.fst, z.snd * k) ∈ B}

private theorem isClosed_separatingTriples {B : Set (M × M)} (cb : IsClosed B) :
    IsClosed (E.separatingTriples F base B) := by
  unfold separatingTriples
  simp only [ofPred_and]
  refine (E.isClosed.preimage continuous_fst).inter
    ((isClosed_closure.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      ((F.isClosed.preimage (continuous_snd.prodMk continuous_fst.snd)).inter ?_))
  apply isClosed_of_closure_subset
  intro z hz k he' hf'
  let D := {w : (M × M) × M | ∀ j, E.Stab base j → F.Stab base j → (w.fst.fst, w.snd * j) ∈ B}
  let f : (M × M) × M → M × M := fun w ↦ (w.fst.fst, w.snd * k)
  have hcf : Continuous f :=
    continuous_fst.fst.prodMk
      ((MinimalIdeal.continuous_mul_right (base := base) k).comp continuous_snd)
  exact closure_minimal (s := D) (t := f ⁻¹' B) (fun _ h ↦ h _ he' hf')
    (cb.preimage hcf) hz

private theorem invariant_image_separatingTriples (he : E.Equivariant G) (hf : F.Equivariant G)
    {B : Set (M × M)} (ib : Invariant G B) (base : M) :
    Invariant G (Prod.fst '' E.separatingTriples F base B) := by
  rintro g _ _ ⟨⟨⟨p, q⟩, r⟩, ⟨h, h', h'', hB⟩, hEq⟩
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl⟩ := hEq
  refine ⟨((g • p, g • q), g • r), ⟨he g h, ?_, hf g h'', ?_⟩, rfl⟩
  · exact (E.graphs_invariant G base).closure g _ _ h'
  · intro k h₁ h₂
    simpa only [smul_mul_assoc] using ib g _ _ (hB k h₁ h₂)

variable [CompactSpace M]

/-- Under graph coverage, a closed set disjoint from the cut has its related pairs
contained in a closed invariant set still disjoint from the cut. -/
theorem exists_isClosed_invariant_disjoint_cut (cov : E.Covered F base)
    (he : E.Equivariant G) (hf : F.Equivariant G)
    {K : Set (M × M)} (hc : IsClosed K) (hk : ∀ z ∈ K, ¬ E.Cut F base z.fst z.snd) :
    ∃ L, IsClosed L ∧ Invariant G L ∧ (∀ z ∈ L, ¬ E.Cut F base z.fst z.snd) ∧
      ∀ p q, E.r p q → (p, q) ∈ K → (p, q) ∈ L := by
  let A := {z : (M × M) × M | z.fst ∈ closure (E.graphs base) ∧ F.r z.fst.snd z.snd ∧
    E.r z.fst.fst z.snd ∧ (z.fst.fst, z.snd) ∈ K}
  have ca : IsClosed A :=
    (isClosed_closure.preimage continuous_fst).inter
      ((F.isClosed.preimage (continuous_fst.snd.prodMk continuous_snd)).inter
        ((E.isClosed.inter hc).preimage (continuous_fst.fst.prodMk continuous_snd)))
  obtain ⟨B, hb, cb, ib, nb⟩ := E.avoid G (base := base) (ca.isCompact.image continuous_fst)
    (by rintro _ ⟨z, h, rfl⟩; exact h.left) (by
      rintro _ ⟨⟨⟨p, r⟩, q⟩, ⟨_, h, h', h''⟩, rfl⟩ hn
      exact hk (p, q) h'' ⟨h', r, hn, h⟩)
  refine ⟨Prod.fst '' E.separatingTriples F base B,
    isClosedMap_fst_of_compactSpace _ (E.isClosed_separatingTriples F cb),
    E.invariant_image_separatingTriples F he hf ib base, ?_, ?_⟩
  · rintro _ ⟨⟨⟨p, q⟩, r⟩, ⟨h, h', h'', hB⟩, rfl⟩ ⟨_, t, ht, ht'⟩
    obtain ⟨k, hk, hfk, hEq⟩ := E.align F
      (E.mul_left base (E.trans (E.symm (E.closure_graphs_rel h')) (E.near_rel ht)))
      (F.mul_left base (F.trans h'' (F.symm ht')))
      (base_mul_base_mul base r) (base_mul_base_mul base t)
    apply nb (p, r * k) (hB k hk hfk)
    apply E.near_of_project (G := G) (E.map_graphs hk h')
    simp only [← mul_assoc, hEq]
    exact E.near_left (G := G) ht _
  · intro p q h hK
    obtain ⟨r, hr, hr'⟩ := cov h
    refine ⟨((p, q), r), ⟨h, hr, hr', ?_⟩, rfl⟩
    intro k hk hfk
    exact hb ⟨((p, r * k), q), ⟨E.map_graphs hk hr,
      F.trans (F.symm (rel_mul_of_stab F hfk r)) hr', h, hK⟩, rfl⟩

end FiberRelation

end PaperLib.Veech

/-! ### Continuity of the supremum metric on the fiber relation -/

namespace PaperLib.Veech

open Filter

section

variable {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

omit [T2Space Z] in
private theorem small_projection {D : Set (Z × Z)} (hc : IsClosed D)
    (h : ∀ z ∈ D, ∃ V ∈ 𝓝[D] z, ∃ W : Set Z, V ⊆ Prod.fst ⁻¹' W ∧ IsClosed W ∧
      Dense Wᶜ) : ∃ W : Set Z, D ⊆ Prod.fst ⁻¹' W ∧ IsClosed W ∧ Dense Wᶜ := by
  refine hc.isCompact.induction_on ⟨∅, empty_subset _, isClosed_empty, by simp⟩ ?_ ?_ h
  · rintro s t hst ⟨W, hs, hw⟩
    exact ⟨W, hst.trans hs, hw⟩
  · rintro s t ⟨U, hu, cu, du⟩ ⟨V, hv, cv, dv⟩
    exact ⟨U ∪ V, union_subset_union hu hv, cu.union cv,
      by rw [compl_union]; exact du.inter_of_isOpen_left dv cu.isOpen_compl⟩

private theorem no_jump {G : Type v} [Group G] [MulAction G Z] [MulAction.IsMinimal G Z]
    [ContinuousConstSMul G Z] {A B : Set (Z × Z)} (ha : IsClosed A)
    (ia : Invariant G A) (ib : Invariant G B)
    (small : ∀ y : Z, ∃ V ∈ 𝓝 y,
      ∀ p q r : Z, q ∈ V → r ∈ V → (p, q) ∈ A → (p, r) ∈ B → False) :
    ∀ z ∈ A, z ∉ closure B := by
  let D := A ∩ closure B
  have hc : IsClosed D := ha.inter isClosed_closure
  have hp : ∃ W : Set Z, D ⊆ Prod.fst ⁻¹' W ∧ IsClosed W ∧ Dense Wᶜ := by
    apply small_projection hc
    rintro ⟨x, y⟩ _
    obtain ⟨V, hv, hs⟩ := small y
    obtain ⟨T, hT, cT, st⟩ := exists_mem_nhds_isClosed_subset (mem_interior_iff_mem_nhds.mpr hv |>
      isOpen_interior.mem_nhds)
    let K := D ∩ Prod.snd ⁻¹' T
    let W := Prod.fst '' K
    have ck : IsClosed K := hc.inter (cT.preimage continuous_snd)
    refine ⟨K, inter_mem_nhdsWithin D (continuous_snd.continuousAt.preimage_mem_nhds hT),
      W, fun z hz ↦ ⟨z, hz, rfl⟩, (ck.isCompact.image continuous_fst).isClosed, ?_⟩
    rw [← interior_eq_empty_iff_dense_compl]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨⟨a, b⟩, ⟨⟨ha', hb⟩, ht⟩, he⟩ := interior_subset hp
    dsimp only at he
    subst a
    have hpb : (p, b) ∈ interior W ×ˢ interior V := ⟨hp, st ht⟩
    obtain ⟨⟨p', r⟩, ⟨hp', hr⟩, hbr⟩ := mem_closure_iff.mp hb
      _ (isOpen_interior.prod isOpen_interior) hpb
    obtain ⟨⟨a, q⟩, ⟨⟨ha'', _⟩, ht'⟩, he'⟩ := interior_subset hp'
    dsimp only at he'
    subst a
    exact hs p' q r (interior_subset (st ht')) (interior_subset hr) ha'' hbr
  rintro ⟨p, q⟩ hA hB
  obtain ⟨W, hw, cw, dw⟩ := hp
  have hsub : orbit G p ⊆ W := by
    rintro _ ⟨g, rfl⟩
    apply hw (a := (g • p, g • q))
    exact ⟨ia g _ _ hA, ib.closure g _ _ hB⟩
  have : Nonempty Z := ⟨p⟩
  obtain ⟨z, hz⟩ := dw.nonempty
  exact hz (closure_minimal hsub cw (dense_orbit G p z))

end

section OrbitDist

variable {Z : Type u} [MetricSpace Z] {G : Type v} [Group G] [MulAction G Z]

private def orbitDist (G : Type v) [Group G] [MulAction G Z] (p q : Z) : ℝ :=
  ⨆ g : G, dist (g • p) (g • q)

variable [CompactSpace Z]

private theorem bddAbove_orbitDist (G : Type v) [Group G] [MulAction G Z] (p q : Z) :
    BddAbove (range fun g : G ↦ dist (g • p) (g • q)) := by
  have hd : Continuous (fun z : Z × Z ↦ dist z.fst z.snd) := continuous_dist
  obtain ⟨C, hc⟩ := isCompact_univ.bddAbove_image hd.continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact hc ⟨(g • p, g • q), mem_univ _, rfl⟩

private theorem dist_smul_le_orbitDist (g : G) (p q : Z) :
    dist (g • p) (g • q) ≤ orbitDist G p q :=
  le_ciSup (bddAbove_orbitDist G p q) g

private theorem orbitDist_smul (g : G) (p q : Z) :
    orbitDist G (g • p) (g • q) = orbitDist G p q := by
  unfold orbitDist
  refine le_antisymm (ciSup_le fun h ↦ ?_) (ciSup_le fun h ↦ ?_)
  · rw [← mul_smul, ← mul_smul]
    exact dist_smul_le_orbitDist (h * g) p q
  · have ht := dist_smul_le_orbitDist (h * g⁻¹) (g • p) (g • q)
    rw [mul_smul, mul_smul, inv_smul_smul, inv_smul_smul] at ht
    exact ht

private theorem orbitDist_triangle (G : Type v) [Group G] [MulAction G Z] (p q r : Z) :
    orbitDist G p r ≤ orbitDist G p q + orbitDist G q r := by
  unfold orbitDist
  refine ciSup_le fun g ↦ ?_
  exact (dist_triangle _ (g • q) _).trans
    (add_le_add (dist_smul_le_orbitDist g p q) (dist_smul_le_orbitDist g q r))

variable [ContinuousConstSMul G Z]

private theorem eventually_lt_orbitDist {R : Set (Z × Z)} {z : R} {s : ℝ}
    (hs : s < orbitDist G z.val.fst z.val.snd) :
    ∀ᶠ t : R in 𝓝 z, s < orbitDist G t.val.fst t.val.snd := by
  obtain ⟨g, hg⟩ := (lt_ciSup_iff (bddAbove_orbitDist G z.val.fst z.val.snd)).mp hs
  have hcont : Continuous (fun t : R ↦ dist (g • t.val.fst) (g • t.val.snd)) :=
    (continuous_subtype_val.fst.const_smul g).dist (continuous_subtype_val.snd.const_smul g)
  have hlt : ∀ᶠ t : R in 𝓝 z, s < dist (g • t.val.fst) (g • t.val.snd) :=
    (isOpen_lt continuous_const hcont).mem_nhds hg
  exact hlt.mono fun t ht ↦ ht.trans_le (dist_smul_le_orbitDist g _ _)

private theorem isClosed_orbitDist_le (G : Type v) [Group G] [MulAction G Z]
    [ContinuousConstSMul G Z] (r : ℝ) :
    IsClosed {w : Z × Z | orbitDist G w.fst w.snd ≤ r} := by
  apply isClosed_of_closure_subset
  intro w hw
  simp only [mem_ofPred_eq, orbitDist]
  refine ciSup_le fun g ↦ ?_
  have hc : Continuous (fun z : Z × Z ↦ dist (g • z.fst) (g • z.snd)) :=
    (continuous_fst.const_smul g).dist (continuous_snd.const_smul g)
  exact closure_minimal (s := {z : Z × Z | orbitDist G z.fst z.snd ≤ r})
    (fun z h ↦ (dist_smul_le_orbitDist g z.fst z.snd).trans h)
    (isClosed_le hc continuous_const) hw

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {π : Z → Y}

omit [CompactSpace Z] [ContinuousConstSMul G Z] in
private theorem exists_nhds_orbitDist_le (hπ : IsFactorMap G π)
    (control : ∀ K : Set (Z × Z), IsClosed K → (∀ z, (z, z) ∉ K) →
      ∃ L, IsClosed L ∧ Invariant G L ∧ (∀ z, (z, z) ∉ L) ∧
        ∀ p q, π p = π q → (p, q) ∈ K → (p, q) ∈ L)
    {ε : ℝ} (hε : 0 < ε) (y : Z) :
    ∃ V ∈ 𝓝 y, ∀ q w : Z, q ∈ V → w ∈ V → π q = π w → orbitDist G q w ≤ ε := by
  let K := {w : Z × Z | ε ≤ dist w.fst w.snd}
  have hn (x : Z) : (x, x) ∉ K := by
    simp only [K, mem_ofPred_eq, dist_self, not_le, hε]
  obtain ⟨L, cl, il, nl, sub⟩ := control K (isClosed_le continuous_const continuous_dist) hn
  obtain ⟨P, Q, op, oq, yp, yq, hPQ⟩ := isOpen_prod_iff.mp cl.isOpen_compl y y (nl y)
  refine ⟨P ∩ Q, (op.inter oq).mem_nhds ⟨yp, yq⟩, ?_⟩
  rintro q w ⟨hq, _⟩ ⟨_, hw⟩ hqw
  unfold orbitDist
  refine ciSup_le fun g ↦ ?_
  by_contra! hg
  have hin := sub (g • q) (g • w) (by rw [hπ.map_smul, hπ.map_smul, hqw]) hg.le
  exact hPQ ⟨hq, hw⟩ (by simpa using il g⁻¹ _ _ hin)

private theorem eventually_orbitDist_lt [T2Space Y] [MulAction.IsMinimal G Z]
    (hπ : IsFactorMap G π)
    (control : ∀ K : Set (Z × Z), IsClosed K → (∀ z, (z, z) ∉ K) →
      ∃ L, IsClosed L ∧ Invariant G L ∧ (∀ z, (z, z) ∉ L) ∧
        ∀ p q, π p = π q → (p, q) ∈ K → (p, q) ∈ L)
    {z : {z : Z × Z // π z.fst = π z.snd}} {s : ℝ}
    (hs : orbitDist G z.val.fst z.val.snd < s) :
    ∀ᶠ w : {z : Z × Z // π z.fst = π z.snd} in 𝓝 z, orbitDist G w.val.fst w.val.snd < s := by
  let R := {z : Z × Z | π z.fst = π z.snd}
  have cr : IsClosed R :=
    isClosed_eq (hπ.continuous.comp continuous_fst) (hπ.continuous.comp continuous_snd)
  have ir : Invariant G R := by
    intro g p q h
    simp only [R, mem_ofPred_eq] at h ⊢
    rw [hπ.map_smul, hπ.map_smul, h]
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  obtain ⟨t, ht, hts⟩ := exists_between hrs
  let A := R ∩ {w : Z × Z | orbitDist G w.fst w.snd ≤ r}
  let B := R ∩ {w : Z × Z | t < orbitDist G w.fst w.snd}
  have ca : IsClosed A := cr.inter (isClosed_orbitDist_le G r)
  have ia : Invariant G A := by
    rintro g p q ⟨h, hpq⟩
    exact ⟨ir g _ _ h, (orbitDist_smul g p q).le.trans hpq⟩
  have ib : Invariant G B := by
    rintro g p q ⟨h, hpq⟩
    exact ⟨ir g _ _ h, lt_of_lt_of_eq hpq (orbitDist_smul g p q).symm⟩
  have hn : z.val ∉ closure B := by
    apply no_jump ca ia ib _ z.val ⟨z.property, hr.le⟩
    intro y
    obtain ⟨V, hv, hV⟩ := exists_nhds_orbitDist_le hπ control (sub_pos.mpr ht) y
    refine ⟨V, hv, ?_⟩
    rintro p q w hq hw ⟨hpq, hle⟩ ⟨hpw, hlt⟩
    have eq : π p = π q := hpq
    have hqw := hV q w hq hw (eq.symm.trans hpw)
    have hh : orbitDist G p q ≤ r := hle
    have hl : t < orbitDist G p w := hlt
    linarith [orbitDist_triangle G p q w]
  have hm : ∀ᶠ w : R in 𝓝 z, w.val ∉ closure B :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hn)
  exact hm.mono fun w hw ↦ lt_of_le_of_lt
    (not_lt.mp fun h ↦ hw (subset_closure ⟨w.property, h⟩)) hts

end OrbitDist

/-- A factor map from a compact metrizable minimal flow with continuous translations to
a Hausdorff space is isometric if the part of each closed set off the diagonal lying in
the relative product is contained in a closed invariant set disjoint from the diagonal. -/
theorem isIsometricFactor_of_invariant_separation {Z : Type u} [TopologicalSpace Z]
    [CompactSpace Z] [MetrizableSpace Z] {G : Type v} [Group G] [MulAction G Z]
    [MulAction.IsMinimal G Z] [ContinuousConstSMul G Z]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] {π : Z → Y}
    (hπ : IsFactorMap G π)
    (control : ∀ K : Set (Z × Z), IsClosed K → (∀ z, (z, z) ∉ K) →
      ∃ L, IsClosed L ∧ Invariant G L ∧ (∀ z, (z, z) ∉ L) ∧
        ∀ p q, π p = π q → (p, q) ∈ K → (p, q) ∈ L) :
    IsIsometricFactor G π := by
  let : MetricSpace Z := metrizableSpaceMetric Z
  have low (p q : Z) : dist p q ≤ orbitDist G p q := by
    simpa only [one_smul] using dist_smul_le_orbitDist (1 : G) p q
  refine isIsometricFactor_iff.mpr ⟨hπ, fun z ↦ orbitDist G z.val.fst z.val.snd, ?_,
    fun z ↦ dist_nonneg.trans (low _ _), fun x ↦ by simp [orbitDist],
    fun z h ↦ dist_le_zero.mp ((low _ _).trans_eq h), fun z ↦ by
      dsimp only [orbitDist]
      simp_rw [dist_comm _ (_ • z.val.fst)], fun p q r _ _ ↦ orbitDist_triangle G p q r,
    fun g p q _ _ ↦ orbitDist_smul g p q⟩
  refine continuous_iff_continuousAt.mpr fun z ↦ tendsto_order.mpr ⟨?_, ?_⟩
  · exact fun _ hs ↦ eventually_lt_orbitDist (G := G) (R := {p : Z × Z | π p.fst = π p.snd})
      (z := z) hs
  · exact fun _ hs ↦ eventually_orbitDist_lt hπ control (z := z) hs

end PaperLib.Veech

/-! ### A minimal left ideal as a retract of the space of ultrafilters -/

namespace PaperLib.Veech

open Filter

private theorem isOpen_closure_ultrafilter {H : Type*} {V : Set (Ultrafilter H)}
    (ho : IsOpen V) : IsOpen (closure V) := by
  let A := (pure : H → Ultrafilter H) ⁻¹' V
  have hv : closure V = {p | A ∈ p} := by
    apply Subset.antisymm
    · apply closure_minimal _ (ultrafilter_isClosed_basic A)
      intro p hp
      exact Ultrafilter.tendsto_pure_self p (ho.mem_nhds hp)
    · intro p hp
      apply mem_closure_iff.mpr
      intro O hO hn
      have hm : (pure : H → Ultrafilter H) ⁻¹' O ∈ (p : Filter H) :=
        Ultrafilter.tendsto_pure_self p (hO.mem_nhds hn)
      obtain ⟨a, ha, ha'⟩ := Filter.nonempty_of_mem (inter_mem hm hp)
      exact ⟨pure a, ha, ha'⟩
  rw [hv]
  exact ultrafilter_isOpen_basic A

attribute [local instance] Ultrafilter.semigroup

private theorem pure_mul {H : Type*} [Group H] (g h : H) :
    (pure g : Ultrafilter H) * pure h = pure (g * h) := by
  exact Ultrafilter.coe_inj.mp (Filter.ext' fun _ ↦ Iff.rfl)

private theorem continuous_pure_mul {H : Type*} [Group H] (h : H) :
    Continuous (fun p : Ultrafilter H ↦ pure h * p) :=
  ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦
    ultrafilter_isOpen_basic {x | h * x ∈ s}

private theorem pure_one_mul {H : Type*} [Group H] (p : Ultrafilter H) :
    pure (1 : H) * p = p := by
  refine denseRange_pure.induction_on (p := fun q ↦ pure (1 : H) * q = q) p
    (isClosed_eq (continuous_pure_mul _) continuous_id) ?_
  intro a
  rw [pure_mul, one_mul]

variable {G : Type v} [Group G] {H : Type u} [Group H]

@[instance_reducible] private def ultrafilterAction (e : G ≃* H) : MulAction G (Ultrafilter H) where
  smul g p := pure (e g) * p
  one_smul p :=
    (congrArg (fun h : H ↦ (pure h : Ultrafilter H) * p) (map_one e)).trans (pure_one_mul p)
  mul_smul g h p :=
    (congrArg (fun t : H ↦ (pure t : Ultrafilter H) * p) (map_mul e g h)).trans
      ((congrArg (· * p) (pure_mul (e g) (e h)).symm).trans (mul_assoc _ _ _))

private theorem denseRange_pure_equiv (e : G ≃* H) :
    DenseRange (fun g : G ↦ (pure (e g) : Ultrafilter H)) := by
  have hsub : range (pure : H → Ultrafilter H) ⊆
      range (fun g : G ↦ (pure (e g) : Ultrafilter H)) := by
    rintro _ ⟨h, rfl⟩
    exact ⟨e.symm h, congrArg pure (e.apply_symm_apply h)⟩
  exact fun p ↦ closure_mono hsub (denseRange_pure p)

private theorem exists_minimal_left_ideal [SMul G (Ultrafilter H)] (e : G ≃* H)
    (ha : ∀ g : G, ∀ p : Ultrafilter H, g • p = pure (e g) * p) :
    ∃ S : Set (Ultrafilter H), IsMinimalSet G S ∧
      (∀ p : Ultrafilter H, ∀ q ∈ S, p * q ∈ S) ∧ ∃ u : S, u.val * u.val = u.val := by
  obtain ⟨S, hs⟩ := exists_isMinimalSet_univ G (Ultrafilter H)
  have hl (p q : Ultrafilter H) (hq : q ∈ S) : p * q ∈ S := by
    refine (denseRange_pure_equiv e).induction_on (p := fun t ↦ t * q ∈ S) p
      (hs.isClosed.preimage (Ultrafilter.continuous_mul_left q)) ?_
    intro g
    rw [← ha]
    exact hs.smul_mem g hq
  obtain ⟨u, hu, he⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left S hs.nonempty hs.isClosed.isCompact fun p _ ↦ hl p
  exact ⟨S, hs, hl, ⟨u, hu⟩, he⟩

private theorem extremallyDisconnected_of_ultrafilter_retract {A : Type*}
    {S : Set (Ultrafilter A)} (r : Ultrafilter A → S)
    (hr : Continuous r) (h : ∀ p : S, r p.val = p) : ExtremallyDisconnected S := by
  constructor
  intro V hv
  have hV : V = Subtype.val ⁻¹' r ⁻¹' V :=
    Set.ext fun p ↦ (congrArg (· ∈ V) (h p)).symm.to_iff
  have hEq : closure V = Subtype.val ⁻¹' closure (r ⁻¹' V) := by
    refine le_antisymm (closure_minimal ?_ (isClosed_closure.preimage
      continuous_subtype_val)) ?_
    · exact hV.subset.trans (preimage_mono subset_closure)
    · intro p hp
      have h' : r p.val ∈ closure V := (mapsTo_preimage r V).closure hr hp
      rwa [h] at h'
  rw [hEq]
  exact (isOpen_closure_ultrafilter (hv.preimage hr)).preimage continuous_subtype_val

private theorem minimalIdeal_of_idempotent {S : Type u} [TopologicalSpace S] [Semigroup S]
    [CompactSpace S] [T2Space S] [MulAction G S] [MulAction.IsMinimal G S]
    (hmul : ∀ g : G, ∀ p q : S, g • p * q = g • (p * q))
    (cont : ∀ q : S, Continuous (fun p ↦ p * q)) (b : S) (hb : b * b = b) :
    MinimalIdeal b := by
  refine ⟨?_, ?_, cont⟩
  · intro p
    refine closure_minimal (s := orbit G b) (t := {q | q * b = q}) ?_
      (isClosed_eq (cont b) continuous_id) (dense_orbit G b p)
    rintro _ ⟨g, rfl⟩
    exact (hmul g b b).trans (congrArg (g • ·) hb)
  · intro p
    have hcl : IsClosed (range fun t : S ↦ t * p) := (isCompact_range (cont p)).isClosed
    have hmem : b ∈ closure (orbit G (b * p)) := dense_orbit G _ _
    exact closure_minimal (by rintro _ ⟨g, rfl⟩; exact ⟨g • b, hmul g b p⟩) hcl hmem

private theorem exists_idealAction [MulAction G (Ultrafilter H)]
    [ContinuousConstSMul G (Ultrafilter H)] (e : G ≃* H)
    (ha : ∀ g : G, ∀ p : Ultrafilter H, g • p = pure (e g) * p)
    {S : Set (Ultrafilter H)} [CompactSpace S] (hs : IsMinimalSet G S)
    (hl : ∀ p : Ultrafilter H, ∀ q ∈ S, p * q ∈ S) (b : S) (hb : b.val * b.val = b.val) :
    ∃ (_ : Semigroup S) (_ : MinimalIdeal b) (_ : ExtremallyDisconnected S)
      (_ : MulAction G S) (_ : ContinuousConstSMul G S) (_ : MulAction.IsMinimal G S)
      (_ : IdealAction G S), ∀ g : G, ∀ p : S, (g • p).val = g • p.val := by
  let prod (p : Ultrafilter H) (q : S) : S := ⟨p * q.val, hl p q.val q.property⟩
  have cp (q : S) : Continuous (fun p ↦ prod p q) :=
    (Ultrafilter.continuous_mul_left q.val).subtype_mk _
  let sm : Semigroup S :=
    { mul := fun p q ↦ prod p.val q
      mul_assoc := fun p q r ↦ Subtype.ext (mul_assoc p.val q.val r.val) }
  let act : MulAction G S :=
    { smul := fun g p ↦ ⟨g • p.val, hs.smul_mem g p.property⟩
      one_smul := fun p ↦ Subtype.ext (one_smul G p.val)
      mul_smul := fun g h p ↦ Subtype.ext (mul_smul g h p.val) }
  have cs : ContinuousConstSMul G S :=
    ⟨fun g ↦ ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have hmin : MulAction.IsMinimal G S := by
    constructor
    intro p y
    apply mem_closure_iff.mpr
    intro W hw hwy
    obtain ⟨O, ho, rfl⟩ := isOpen_induced_iff.mp hw
    have hy : y.val ∈ closure (orbit G p.val) := (hs.closure_orbit_eq p.property).symm ▸ y.property
    obtain ⟨_, hh, g, rfl⟩ := mem_closure_iff.mp hy O ho hwy
    exact ⟨g • p, hh, g, rfl⟩
  have hmul (g : G) (p q : S) : g • p * q = g • (p * q) := by
    apply Subtype.ext
    exact (congrArg (· * q.val) (ha g p.val)).trans
      ((mul_assoc _ _ _).trans (ha g (p.val * q.val)).symm)
  have cont (q : S) : Continuous (fun p ↦ p * q) := (cp q).comp continuous_subtype_val
  have fr := minimalIdeal_of_idempotent hmul cont b (Subtype.ext hb)
  have ed := extremallyDisconnected_of_ultrafilter_retract (prod · b) (cp b)
    (MinimalIdeal.mul_base (base := b))
  have stable {C : Set (S × S)} (hc : IsClosed C) (hi : Invariant G C) : Stable C := by
    intro t p q hpq
    refine (denseRange_pure_equiv e).induction_on (p := fun r ↦ (prod r p, prod r q) ∈ C)
      t.val (hc.preimage ((cp p).prodMk (cp q))) ?_
    intro g
    have heq (s : S) : prod (pure (e g)) s = g • s := Subtype.ext (ha g s.val).symm
    rw [heq, heq]
    exact hi g _ _ hpq
  let : IsScalarTower G S S := ⟨hmul⟩
  exact ⟨sm, fr, ed, act, cs, hmin, ⟨@stable⟩, fun _ _ ↦ rfl⟩

private theorem exists_orbit_extension [MulAction G (Ultrafilter H)]
    [ContinuousConstSMul G (Ultrafilter H)] (e : G ≃* H)
    (ha : ∀ g : G, ∀ p : Ultrafilter H, g • p = pure (e g) * p)
    {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousConstSMul G X] {x : X} (hx : IsDistalPt G x)
    {u : Ultrafilter H} (he : u * u = u) :
    ∃ f : Ultrafilter H → X, Continuous f ∧ (∀ g : G, ∀ p, f (g • p) = g • f p) ∧ f u = x := by
  let f : Ultrafilter H → X := Ultrafilter.extend (fun h ↦ e.symm h • x)
  have cf : Continuous f := continuous_ultrafilter_extend _
  have fp (g : G) : f (pure (e g)) = g • x := by
    simp only [f, ultrafilter_extend_pure, MulEquiv.symm_apply_apply]
  have fe (g : G) (p : Ultrafilter H) : f (g • p) = g • f p := by
    refine (denseRange_pure_equiv e).induction_on (p := fun t ↦ f (g • t) = g • f t) p
      (isClosed_eq (cf.comp (continuous_const_smul g)) (cf.const_smul g)) ?_
    intro h
    rw [ha, pure_mul, ← map_mul, fp, fp, mul_smul]
  refine ⟨f, cf, fe, ?_⟩
  apply Eq.symm
  apply isDistalPt_iff.mp hx
  refine proximal_iff_exists_mem_closure_orbit_diagonal.mpr ⟨f u, ?_⟩
  have h := (denseRange_pure_equiv e).induction_on
    (p := fun p ↦ (f p, f (p * u)) ∈ closure (orbit G (x, f u))) u
    (isClosed_closure.preimage (cf.prodMk (cf.comp (Ultrafilter.continuous_mul_left u))))
    (fun g ↦ subset_closure ⟨g, Prod.ext (fp g).symm (by rw [← ha]; exact (fe g u).symm)⟩)
  rwa [he] at h

/-- For a group small in the universe of a compact Hausdorff uniform space with a minimal
action by continuous translations, each distal point is the image of a distinguished
idempotent under a factor map from a compact Hausdorff, extremally disconnected minimal
ideal in the same universe as the space. -/
theorem exists_minimalIdeal_isFactorMap [Small.{u} G]
    {X : Type u} [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] {x : X} (hx : IsDistalPt G x) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : Semigroup M) (base : M) (_ : MinimalIdeal base)
      (_ : CompactSpace M) (_ : T2Space M) (_ : ExtremallyDisconnected M)
      (_ : MulAction G M) (_ : ContinuousConstSMul G M) (_ : MulAction.IsMinimal G M)
      (_ : IdealAction G M) (f : M → X), IsFactorMap G f ∧ f base = x := by
  classical
  let H := Shrink.{u} G
  let e : G ≃* H := (Shrink.mulEquiv.{u,v} (α := G)).symm
  let := ultrafilterAction e
  have ha (g : G) (p : Ultrafilter H) : g • p = pure (e g) * p := rfl
  have ca : ContinuousConstSMul G (Ultrafilter H) := ⟨fun g ↦ continuous_pure_mul (e g)⟩
  obtain ⟨S, hs, hl, b, hb⟩ := exists_minimal_left_ideal e ha
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs.isClosed.isCompact
  obtain ⟨sm, fr, ed, act, cs, hmin, model, hact⟩ := exists_idealAction e ha hs hl b hb
  obtain ⟨f, cf, fe, fx⟩ := exists_orbit_extension e ha hx hb
  have eq (g : G) (p : S) : f (g • p).val = g • f p.val := by rw [hact, fe]
  refine ⟨S, inferInstance, sm, b, fr, inferInstance, inferInstance, ed, act, cs,
    hmin, model, fun p ↦ f p.val, isFactorMap_iff.mpr
      ⟨cf.comp continuous_subtype_val, ?_, eq⟩, fx⟩
  intro y
  have hc : IsClosed (range fun p : S ↦ f p.val) :=
    (isCompact_range (cf.comp continuous_subtype_val)).isClosed
  exact closure_minimal (s := orbit G (f b.val)) (by
    rintro _ ⟨g, rfl⟩
    exact ⟨g • b, eq g b⟩) hc (dense_orbit G _ y)

end PaperLib.Veech
