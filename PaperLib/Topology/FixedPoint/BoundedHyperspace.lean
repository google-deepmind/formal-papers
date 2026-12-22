module

public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.FixedPoint.OrbitalCompleteness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounded Hyperspaces, Subset Separations, and Multivalued Orbital Completeness

The bounded-nonempty hyperspace $BN(X)$ (`Metric.BoundedNonemptys`), set-to-set infimum and
supremum separations $D(A, B)$ (`Metric.subsetInfDist`) and $\rho(A, B)$ (`Metric.subsetSupDist`),
multivalued composition (`Function.multivaluedComp`), multivalued orbits
(`Function.IsMultivaluedOrbit`), $F$-orbital completeness (`Metric.IsMultivaluedOrbitallyComplete`)
with its bridge to single-valued $T$-orbital completeness via selectors, Ćirić's (1974) multivalued
fixed-point theorem (Theorem 3 of Ćirić, 1974), and a concrete non-singleton example on
$\mathbb{R}$.

## Main declarations

- `Metric.IsBoundedNonempty`, `Metric.BoundedNonemptys`,
  `Metric.ClosedBoundeds.toBoundedNonemptys`, `Metric.IsBoundedNonemptyValued`: nonempty bounded
  sets, the hyperspace $BN(X)$, canonical inclusion $CB(X) \hookrightarrow BN(X)$, and
  bounded-nonempty-valued multivalued maps.
- `Metric.subsetInfEDist`, `Metric.subsetInfDist`, `Metric.subsetSupEDist`, `Metric.subsetSupDist`,
  `Metric.hausdorffDist_le_subsetSupDist`, `Metric.subsetSupDist_self_eq_diam`: set-to-set infimum
  separation $D(A, B)$ and supremum separation $\rho(A, B)$ with complete bounds, singleton
  identities, and diameter comparison.
- `Function.multivaluedComp`, `Function.IsMultivaluedOrbit`,
  `Metric.IsMultivaluedOrbitallyComplete`,
  `Metric.isMultivaluedOrbitallyComplete_of_completeSpace`,
  `Metric.IsMultivaluedOrbitallyComplete.isOrbitallyComplete_of_mem`,
  `Metric.isMultivaluedOrbitallyComplete_singleton_iff`: multivalued iterates, $F$-orbits,
  $F$-orbital completeness, and selector transfer to `Metric.IsOrbitallyComplete`.
- `Metric.multivaluedCiricSupMax`, `Metric.IsMultivaluedCiricQuasiContractionWith`,
  `Metric.IsMultivaluedCiricQuasiContraction`,
  `Metric.IsBoundedNonempty.exists_dist_ge_mul_subsetSupDist`,
  `Metric.IsMultivaluedCiricQuasiContractionWith.existsUnique_fixedPt`,
  `Metric.IsMultivaluedCiricQuasiContractionWith.fixedPoint`,
  `Metric.IsMultivaluedCiricQuasiContractionWith.exists_multivaluedOrbit_tendsto_and_dist_le`:
  geometric approximation selector lemma, Ćirić's (1974) Theorem 3, and a concrete non-singleton
  example on $\mathbb{R}$.

## References

* Nguyen Van Dung, Poom Kumam, Kanokwan Sitthithakerngkiet, *A generalization of Ćirić fixed
  point theorems*, arXiv:1309.5589 (2013) (source licensed under CC BY 3.0).
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

/-! ### Bounded Nonempty Sets and the Hyperspace $BN(X)$ -/

namespace Metric

section IsBoundedNonempty

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $s \subseteq X$ of a pseudometric space is *bounded nonempty* if it is nonempty and
has finite diameter, i.e. $\emptyset \ne s$ and $\delta(s) < +\infty$. -/
def IsBoundedNonempty (s : Set X) : Prop :=
  s.Nonempty ∧ Bornology.IsBounded s

/-- Definitional unfolding of `Metric.IsBoundedNonempty`. -/
lemma isBoundedNonempty_def (s : Set X) :
    IsBoundedNonempty s = (s.Nonempty ∧ Bornology.IsBounded s) := by
  rfl

/-- Unfolding characterization of `Metric.IsBoundedNonempty`. -/
@[grind =]
lemma isBoundedNonempty_iff {s : Set X} :
    IsBoundedNonempty s ↔ s.Nonempty ∧ Bornology.IsBounded s := by
  rw [isBoundedNonempty_def]

/-- Every bounded nonempty set is nonempty. -/
lemma IsBoundedNonempty.nonempty {s : Set X} (hs : IsBoundedNonempty s) : s.Nonempty :=
  (isBoundedNonempty_iff.mp hs).1

/-- Every bounded nonempty set is bounded. -/
lemma IsBoundedNonempty.isBounded {s : Set X} (hs : IsBoundedNonempty s) :
    Bornology.IsBounded s :=
  (isBoundedNonempty_iff.mp hs).2

/-- Characterization of `Metric.IsBoundedNonempty` via nonempty finite extended diameter
$\delta(s) < \infty$. -/
theorem isBoundedNonempty_iff_nonempty_ediam_ne_top {s : Set X} :
    IsBoundedNonempty s ↔ s.Nonempty ∧ ediam s ≠ ⊤ := by
  rw [isBoundedNonempty_iff, isBounded_iff_ediam_ne_top]

/-- Every closed-bounded set is bounded nonempty. -/
theorem IsClosedBounded.isBoundedNonempty {s : Set X} (hs : IsClosedBounded s) :
    IsBoundedNonempty s :=
  isBoundedNonempty_iff.mpr ⟨hs.nonempty, hs.isBounded⟩

/-- Every singleton set in a pseudometric space is bounded nonempty. -/
@[simp]
theorem isBoundedNonempty_singleton (x : X) : IsBoundedNonempty ({x} : Set X) :=
  isBoundedNonempty_iff.mpr ⟨singleton_nonempty x, isBounded_singleton⟩

/-- A closed ball of nonnegative radius $r \ge 0$ in a pseudometric space is bounded nonempty. -/
theorem isBoundedNonempty_closedBall {x : X} {r : ℝ} (hr : 0 ≤ r) :
    IsBoundedNonempty (closedBall x r) :=
  isBoundedNonempty_iff.mpr ⟨nonempty_closedBall.mpr hr, isBounded_closedBall⟩

/-- Any nonempty subset of a bounded nonempty set is bounded nonempty. -/
lemma IsBoundedNonempty.subset {s t : Set X} (ht : IsBoundedNonempty t) (hs : s.Nonempty)
    (hst : s ⊆ t) : IsBoundedNonempty s :=
  isBoundedNonempty_iff.mpr ⟨hs, ht.isBounded.subset hst⟩

end IsBoundedNonempty

/-- The hyperspace $BN(X)$ of nonempty bounded subsets of a pseudometric space $X$. -/
@[ext]
structure BoundedNonemptys (X : Type*) [PseudoMetricSpace X] where
  /-- The underlying subset of $X$. -/
  carrier : Set X
  /-- The carrier is nonempty and bounded. -/
  isBoundedNonempty' : IsBoundedNonempty carrier

namespace BoundedNonemptys

section Basic

variable {X : Type*} [PseudoMetricSpace X]

/-- `BoundedNonemptys X` embeds into `Set X` via its underlying carrier. -/
instance instSetLike : SetLike (BoundedNonemptys X) X where
  coe := carrier
  coe_injective s t h := by cases s; cases t; congr

/-- Subset inclusion induces a partial order on `BoundedNonemptys X`. -/
instance instPartialOrder : PartialOrder (BoundedNonemptys X) := .ofSetLike (BoundedNonemptys X)

/-- Coercing a constructed `BoundedNonemptys X` recovers its underlying carrier set. -/
@[simp, norm_cast]
lemma coe_mk (s : Set X) (hs : IsBoundedNonempty s) :
    ((mk s hs : BoundedNonemptys X) : Set X) = s := by
  rfl

/-- Unfolding `s.carrier` to coercion `(s : Set X)`. -/
@[simp, grind =]
lemma carrier_eq_coe (s : BoundedNonemptys X) : s.carrier = (s : Set X) := by
  rfl

/-- Membership in the coerced carrier equals membership in `BoundedNonemptys X`. -/
lemma mem_coe {s : BoundedNonemptys X} {x : X} : x ∈ (s : Set X) ↔ x ∈ s :=
  Iff.rfl

/-- Coercion from `BoundedNonemptys X` to `Set X` is injective. -/
lemma coe_injective : Function.Injective ((↑) : BoundedNonemptys X → Set X) :=
  SetLike.coe_injective

/-- The underlying set of a member of `BoundedNonemptys X` is bounded nonempty. -/
lemma isBoundedNonempty (s : BoundedNonemptys X) : IsBoundedNonempty (s : Set X) :=
  s.isBoundedNonempty'

/-- Every member of `BoundedNonemptys X` is nonempty. -/
lemma nonempty (s : BoundedNonemptys X) : (s : Set X).Nonempty :=
  s.isBoundedNonempty'.nonempty

/-- Every member of `BoundedNonemptys X` is bounded. -/
lemma isBounded (s : BoundedNonemptys X) : Bornology.IsBounded (s : Set X) :=
  s.isBoundedNonempty'.isBounded

/-- The singleton bounded nonempty set $\{x\}$ in a pseudometric space. -/
def singleton (x : X) : BoundedNonemptys X :=
  ⟨{x}, isBoundedNonempty_singleton x⟩

/-- Definitional unfolding of `BoundedNonemptys.singleton`. -/
lemma singleton_def (x : X) :
    singleton x = ⟨{x}, isBoundedNonempty_singleton x⟩ := by
  rfl

/-- Coercing `BoundedNonemptys.singleton x` yields `{x}`. -/
@[simp, grind =]
lemma coe_singleton (x : X) : ((singleton x : BoundedNonemptys X) : Set X) = {x} := by
  rfl

/-- Membership in `BoundedNonemptys.singleton y` characterizes equality with `y`. -/
@[simp, grind =]
lemma mem_singleton {x y : X} : x ∈ singleton y ↔ x = y :=
  Iff.rfl

/-- The singleton map into `BoundedNonemptys X` is injective. -/
lemma singleton_injective : Function.Injective (singleton (X := X)) :=
  fun _ _ h ↦ Set.singleton_injective (congrArg (SetLike.coe : BoundedNonemptys X → Set X) h)

/-- Injectivity equivalence for `BoundedNonemptys.singleton`. -/
@[simp]
lemma singleton_inj {x y : X} : singleton x = singleton y ↔ x = y :=
  singleton_injective.eq_iff

/-- Singleton notation `{x}` on `BoundedNonemptys X`. -/
instance instSingleton : Singleton X (BoundedNonemptys X) where
  singleton := BoundedNonemptys.singleton

/-- Singleton syntax `{x}` on `BoundedNonemptys X` equals `BoundedNonemptys.singleton x`. -/
@[simp]
lemma singleton_eq (x : X) : ({x} : BoundedNonemptys X) = singleton x := by
  rfl

/-- When $X$ is nonempty, `BoundedNonemptys X` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (BoundedNonemptys X) :=
  ⟨singleton (Classical.arbitrary X)⟩

/-- When $X$ is nontrivial, `BoundedNonemptys X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (BoundedNonemptys X) :=
  singleton_injective.nontrivial

end Basic

end BoundedNonemptys

section ClosedBoundedsToBN

variable {X : Type*} [PseudoMetricSpace X]

/-- Canonical forgetful inclusion $CB(X) \hookrightarrow BN(X)$. -/
def ClosedBoundeds.toBoundedNonemptys (s : ClosedBoundeds X) : BoundedNonemptys X :=
  ⟨s, s.isClosedBounded.isBoundedNonempty⟩

/-- Definitional unfolding of `ClosedBoundeds.toBoundedNonemptys`. -/
lemma ClosedBoundeds.toBoundedNonemptys_def (s : ClosedBoundeds X) :
    s.toBoundedNonemptys = ⟨s, s.isClosedBounded.isBoundedNonempty⟩ := by
  rfl

/-- Coercing `ClosedBoundeds.toBoundedNonemptys s` recovers the underlying carrier of `s`. -/
@[simp]
lemma ClosedBoundeds.coe_toBoundedNonemptys (s : ClosedBoundeds X) :
    (s.toBoundedNonemptys : Set X) = s := by
  rfl

/-- Membership in `ClosedBoundeds.toBoundedNonemptys s` equals membership in `s`. -/
@[simp]
lemma ClosedBoundeds.mem_toBoundedNonemptys {s : ClosedBoundeds X} {x : X} :
    x ∈ s.toBoundedNonemptys ↔ x ∈ s :=
  Iff.rfl

/-- `ClosedBoundeds.toBoundedNonemptys` is injective. -/
lemma ClosedBoundeds.toBoundedNonemptys_injective :
    Function.Injective (ClosedBoundeds.toBoundedNonemptys (X := X)) :=
  fun _ _ h ↦ ClosedBoundeds.coe_injective
    (congrArg (SetLike.coe : BoundedNonemptys X → Set X) h)

end ClosedBoundedsToBN

section IsBoundedNonemptyValued

variable {X : Type*} [PseudoMetricSpace X]

/-- A multivalued mapping $F : X \to \mathcal{P}(X)$ on a pseudometric space is
*bounded-nonempty valued* if $F(x) \in BN(X)$ for every $x \in X$. -/
def IsBoundedNonemptyValued (F : X → Set X) : Prop :=
  ∀ x, IsBoundedNonempty (F x)

/-- Definitional unfolding of `Metric.IsBoundedNonemptyValued`. -/
lemma isBoundedNonemptyValued_def (F : X → Set X) :
    IsBoundedNonemptyValued F = ∀ x, IsBoundedNonempty (F x) := by
  rfl

/-- Unfolding characterization of `Metric.IsBoundedNonemptyValued`. -/
lemma isBoundedNonemptyValued_iff {F : X → Set X} :
    IsBoundedNonemptyValued F ↔ ∀ x, IsBoundedNonempty (F x) := by
  rw [isBoundedNonemptyValued_def]

/-- Pointwise bounded-nonemptiness of a bounded-nonempty-valued mapping. -/
lemma IsBoundedNonemptyValued.isBoundedNonempty {F : X → Set X} (hF : IsBoundedNonemptyValued F)
    (x : X) : IsBoundedNonempty (F x) :=
  (isBoundedNonemptyValued_iff.mp hF) x

/-- Every value of a bounded-nonempty-valued mapping is nonempty. -/
lemma IsBoundedNonemptyValued.nonempty {F : X → Set X} (hF : IsBoundedNonemptyValued F) (x : X) :
    (F x).Nonempty :=
  (hF.isBoundedNonempty x).nonempty

/-- Every value of a bounded-nonempty-valued mapping is bounded. -/
lemma IsBoundedNonemptyValued.isBounded {F : X → Set X} (hF : IsBoundedNonemptyValued F) (x : X) :
    Bornology.IsBounded (F x) :=
  (hF.isBoundedNonempty x).isBounded

/-- Every closed-bounded-valued mapping is bounded-nonempty valued. -/
theorem IsClosedBoundedValued.isBoundedNonemptyValued {F : X → Set X}
    (hF : IsClosedBoundedValued F) : IsBoundedNonemptyValued F :=
  isBoundedNonemptyValued_iff.mpr fun x ↦ (hF.isClosedBounded x).isBoundedNonempty

/-- Every singleton-valued mapping $x \mapsto \{f(x)\}$ is bounded-nonempty valued. -/
lemma isBoundedNonemptyValued_singleton (f : X → X) :
    IsBoundedNonemptyValued (fun x ↦ {f x}) :=
  isBoundedNonemptyValued_iff.mpr fun x ↦ isBoundedNonempty_singleton (f x)

/-- Every mapping valued in `BoundedNonemptys X` induces a bounded-nonempty-valued set mapping. -/
lemma BoundedNonemptys.isBoundedNonemptyValued_coe (F : X → BoundedNonemptys X) :
    IsBoundedNonemptyValued (fun x ↦ (F x : Set X)) :=
  isBoundedNonemptyValued_iff.mpr fun x ↦ (F x).isBoundedNonempty

end IsBoundedNonemptyValued

/-! ### Set-to-Set Infimum and Supremum Separations $D(A, B)$ and $\rho(A, B)$ -/

section SubsetDistances

section InfEDist

variable {X : Type*} [PseudoEMetricSpace X]

/-- Extended infimum separation between two subsets $A, B \subseteq X$,
$D_{\mathrm{e}}(A, B) = \inf_{a \in A, b \in B} \mathrm{edist}(a, b)$. -/
noncomputable def subsetInfEDist (s t : Set X) : ℝ≥0∞ :=
  ⨅ x ∈ s, infEDist x t

/-- Definitional unfolding of `Metric.subsetInfEDist`. -/
lemma subsetInfEDist_def (s t : Set X) : subsetInfEDist s t = ⨅ x ∈ s, infEDist x t := by
  rfl

/-- Extended infimum separation is bounded by the extended distance between any pair of members. -/
theorem subsetInfEDist_le_edist_of_mem {s t : Set X} {x y : X} (hx : x ∈ s) (hy : y ∈ t) :
    subsetInfEDist s t ≤ edist x y := by
  rw [subsetInfEDist_def]
  exact iInf₂_le_of_le x hx (infEDist_le_edist_of_mem hy)

/-- Lower-bound equivalence for `Metric.subsetInfEDist`. -/
theorem le_subsetInfEDist {s t : Set X} {r : ℝ≥0∞} :
    r ≤ subsetInfEDist s t ↔ ∀ x ∈ s, ∀ y ∈ t, r ≤ edist x y := by
  simp only [subsetInfEDist_def, le_iInf_iff, le_infEDist]

/-- Symmetry of `Metric.subsetInfEDist`. -/
theorem subsetInfEDist_comm (s t : Set X) : subsetInfEDist s t = subsetInfEDist t s := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_subsetInfEDist.mpr fun x hx y hy ↦ ?_
    rw [edist_comm]
    exact subsetInfEDist_le_edist_of_mem hy hx

/-- Extended infimum separation from a singleton equals `Metric.infEDist`. -/
@[simp]
theorem subsetInfEDist_singleton_left (x : X) (t : Set X) :
    subsetInfEDist {x} t = infEDist x t := by
  rw [subsetInfEDist_def]
  simp

/-- Extended infimum separation to a singleton equals `Metric.infEDist`. -/
@[simp]
theorem subsetInfEDist_singleton_right (s : Set X) (y : X) :
    subsetInfEDist s {y} = infEDist y s := by
  rw [subsetInfEDist_comm, subsetInfEDist_singleton_left]

end InfEDist

section InfDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Finiteness of `Metric.subsetInfEDist` for nonempty subsets of a pseudometric space. -/
theorem subsetInfEDist_ne_top {s t : Set X} (hs : s.Nonempty) (ht : t.Nonempty) :
    subsetInfEDist s t ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  exact ne_top_of_le_ne_top (edist_ne_top x y) (subsetInfEDist_le_edist_of_mem hx hy)

/-- Set-to-set infimum separation $D(A, B) = \inf\{d(a, b) : a \in A, b \in B\}$. -/
noncomputable def subsetInfDist (s t : Set X) : ℝ :=
  (subsetInfEDist s t).toReal

/-- Definitional unfolding of `Metric.subsetInfDist`. -/
lemma subsetInfDist_def (s t : Set X) : subsetInfDist s t = (subsetInfEDist s t).toReal := by
  rfl

/-- Nonnegativity of `Metric.subsetInfDist`. -/
lemma subsetInfDist_nonneg {s t : Set X} : 0 ≤ subsetInfDist s t := by
  rw [subsetInfDist_def]
  exact ENNReal.toReal_nonneg

/-- Symmetry of `Metric.subsetInfDist`. -/
theorem subsetInfDist_comm (s t : Set X) : subsetInfDist s t = subsetInfDist t s := by
  rw [subsetInfDist_def, subsetInfDist_def, subsetInfEDist_comm]

/-- $D(A, B) \le d(a, b)$ for every $a \in A$ and $b \in B$. -/
theorem subsetInfDist_le_dist_of_mem {s t : Set X} {x y : X} (hx : x ∈ s) (hy : y ∈ t) :
    subsetInfDist s t ≤ dist x y := by
  rw [subsetInfDist_def, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top x y) (subsetInfEDist_le_edist_of_mem hx hy)

/-- Lower-bound equivalence for $D(A, B)$ when $A, B$ are nonempty. -/
theorem le_subsetInfDist {s t : Set X} (hs : s.Nonempty) (ht : t.Nonempty) {r : ℝ} :
    r ≤ subsetInfDist s t ↔ ∀ x ∈ s, ∀ y ∈ t, r ≤ dist x y := by
  rcases le_or_gt 0 r with hr | hr
  · rw [subsetInfDist_def, ← ENNReal.ofReal_le_iff_le_toReal (subsetInfEDist_ne_top hs ht),
      le_subsetInfEDist]
    refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
    · exact ENNReal.ofReal_le_ofReal_iff dist_nonneg |>.mp (edist_dist x y ▸ h x hx y hy)
    · rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (h x hx y hy)
  · refine ⟨fun _ x _ y _ ↦ hr.le.trans dist_nonneg, fun _ ↦ hr.le.trans subsetInfDist_nonneg⟩

/-- Strict upper-bound characterization $D(A, B) < r$ for nonempty sets. -/
theorem subsetInfDist_lt_iff {s t : Set X} (hs : s.Nonempty) (ht : t.Nonempty) {r : ℝ} :
    subsetInfDist s t < r ↔ ∃ x ∈ s, ∃ y ∈ t, dist x y < r := by
  rw [← not_le, le_subsetInfDist hs ht]
  push Not
  rfl

/-- Real infimum formula $D(A, B) = \inf\{d(a, b) : a \in A, b \in B\}$ for nonempty sets. -/
theorem subsetInfDist_eq_csInf {s t : Set X} (hs : s.Nonempty) (ht : t.Nonempty) :
    subsetInfDist s t = sInf (Set.image2 dist s t) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (hs.image2 ht) ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact subsetInfDist_le_dist_of_mem hx hy
  · refine (le_subsetInfDist hs ht).mpr fun x hx y hy ↦ ?_
    exact csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact dist_nonneg⟩ ⟨x, hx, y, hy, rfl⟩

/-- Set-to-set infimum separation from a singleton equals `Metric.infDist`. -/
@[simp]
theorem subsetInfDist_singleton_left (x : X) (t : Set X) :
    subsetInfDist {x} t = infDist x t := by
  rw [subsetInfDist_def, subsetInfEDist_singleton_left, infDist]

/-- Set-to-set infimum separation to a singleton equals `Metric.infDist`. -/
@[simp]
theorem subsetInfDist_singleton_right (s : Set X) (y : X) :
    subsetInfDist s {y} = infDist y s := by
  rw [subsetInfDist_comm, subsetInfDist_singleton_left]

/-- Set-to-set infimum separation between two singletons equals the point distance. -/
theorem subsetInfDist_singleton_singleton (x y : X) :
    subsetInfDist {x} {y} = dist x y := by
  simp [dist_comm]

/-- Intersecting subsets have zero infimum separation. -/
theorem subsetInfDist_eq_zero_of_not_disjoint {s t : Set X} (h : ¬ Disjoint s t) :
    subsetInfDist s t = 0 := by
  obtain ⟨x, hxs, hxt⟩ := Set.not_disjoint_iff.mp h
  exact le_antisymm ((subsetInfDist_le_dist_of_mem hxs hxt).trans_eq (dist_self x))
    subsetInfDist_nonneg

/-- Antitonicity of `Metric.subsetInfDist` for nonempty subsets. -/
theorem subsetInfDist_anti {s₁ s₂ t₁ t₂ : Set X} (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂)
    (hs₁ : s₁.Nonempty) (ht₁ : t₁.Nonempty) : subsetInfDist s₂ t₂ ≤ subsetInfDist s₁ t₁ :=
  (le_subsetInfDist hs₁ ht₁).mpr fun _ hx _ hy ↦ subsetInfDist_le_dist_of_mem (hs hx) (ht hy)

end InfDist

section SupEDist

variable {X : Type*} [PseudoEMetricSpace X]

/-- Extended supremum separation between two subsets $A, B \subseteq X$,
$\rho_{\mathrm{e}}(A, B) = \sup_{a \in A, b \in B} \mathrm{edist}(a, b)$. -/
noncomputable def subsetSupEDist (s t : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ s, ⨆ y ∈ t, edist x y

/-- Definitional unfolding of `Metric.subsetSupEDist`. -/
lemma subsetSupEDist_def (s t : Set X) :
    subsetSupEDist s t = ⨆ x ∈ s, ⨆ y ∈ t, edist x y := by
  rfl

/-- Upper-bound equivalence for `Metric.subsetSupEDist`. -/
theorem subsetSupEDist_le_iff {s t : Set X} {r : ℝ≥0∞} :
    subsetSupEDist s t ≤ r ↔ ∀ x ∈ s, ∀ y ∈ t, edist x y ≤ r := by
  simp only [subsetSupEDist_def, iSup_le_iff]

/-- Extended distance between any pair of elements is bounded by `Metric.subsetSupEDist`. -/
theorem edist_le_subsetSupEDist_of_mem {s t : Set X} {x y : X} (hx : x ∈ s) (hy : y ∈ t) :
    edist x y ≤ subsetSupEDist s t := by
  rw [subsetSupEDist_def]
  exact (le_iSup₂ (f := fun y _ ↦ edist x y) y hy).trans
    (le_iSup₂ (f := fun x _ ↦ ⨆ y ∈ t, edist x y) x hx)

/-- Symmetry of `Metric.subsetSupEDist`. -/
theorem subsetSupEDist_comm (s t : Set X) : subsetSupEDist s t = subsetSupEDist t s := by
  refine le_antisymm ?_ ?_ <;>
  · refine subsetSupEDist_le_iff.mpr fun x hx y hy ↦ ?_
    rw [edist_comm]
    exact edist_le_subsetSupEDist_of_mem hy hx

end SupEDist

section SupDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Finiteness of `Metric.subsetSupEDist` whenever both subsets are bounded. -/
theorem subsetSupEDist_ne_top {s t : Set X}
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t) : subsetSupEDist s t ≠ ⊤ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨c, _⟩
  · have hle : subsetSupEDist ∅ t ≤ 0 := subsetSupEDist_le_iff.mpr fun _ hx ↦ False.elim hx
    exact ne_top_of_le_ne_top ENNReal.zero_ne_top hle
  · rcases t.eq_empty_or_nonempty with rfl | _
    · have hle : subsetSupEDist s ∅ ≤ 0 :=
        subsetSupEDist_le_iff.mpr fun _ _ _ hy ↦ False.elim hy
      exact ne_top_of_le_ne_top ENNReal.zero_ne_top hle
    · obtain ⟨rs, hrs⟩ := hs.subset_closedBall c
      obtain ⟨rt, hrt⟩ := ht.subset_closedBall c
      have hle : subsetSupEDist s t ≤ ENNReal.ofReal (max (rs + rt) 0) := by
        refine subsetSupEDist_le_iff.mpr fun x hx y hy ↦ ?_
        have hdist : dist x y ≤ max (rs + rt) 0 := by
          have htri := dist_triangle x c y
          have hxc : dist x c ≤ rs := hrs hx
          have hcy : dist c y ≤ rt := by rw [dist_comm]; exact hrt hy
          exact le_max_of_le_left (by linarith)
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hdist
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Set-to-set supremum separation $\rho(A, B) = \sup\{d(a, b) : a \in A, b \in B\}$. -/
noncomputable def subsetSupDist (s t : Set X) : ℝ :=
  (subsetSupEDist s t).toReal

/-- Definitional unfolding of `Metric.subsetSupDist`. -/
lemma subsetSupDist_def (s t : Set X) : subsetSupDist s t = (subsetSupEDist s t).toReal := by
  rfl

/-- Nonnegativity of `Metric.subsetSupDist`. -/
lemma subsetSupDist_nonneg {s t : Set X} : 0 ≤ subsetSupDist s t := by
  rw [subsetSupDist_def]
  exact ENNReal.toReal_nonneg

/-- Symmetry of `Metric.subsetSupDist`. -/
theorem subsetSupDist_comm (s t : Set X) : subsetSupDist s t = subsetSupDist t s := by
  rw [subsetSupDist_def, subsetSupDist_def, subsetSupEDist_comm]

/-- For bounded subsets $A, B \subseteq X$ and $a \in A, b \in B$, $d(a, b) \le \rho(A, B)$. -/
theorem dist_le_subsetSupDist_of_mem {s t : Set X} (hs : Bornology.IsBounded s)
    (ht : Bornology.IsBounded t) {x y : X} (hx : x ∈ s) (hy : y ∈ t) :
    dist x y ≤ subsetSupDist s t := by
  rw [subsetSupDist_def, dist_edist]
  exact ENNReal.toReal_mono (subsetSupEDist_ne_top hs ht) (edist_le_subsetSupEDist_of_mem hx hy)

/-- Upper-bound characterization of $\rho(A, B)$ for bounded subsets and $r \ge 0$. -/
theorem subsetSupDist_le_iff {s t : Set X} (hs : Bornology.IsBounded s)
    (ht : Bornology.IsBounded t) {r : ℝ} (hr : 0 ≤ r) :
    subsetSupDist s t ≤ r ↔ ∀ x ∈ s, ∀ y ∈ t, dist x y ≤ r := by
  rw [subsetSupDist_def, ← ENNReal.le_ofReal_iff_toReal_le (subsetSupEDist_ne_top hs ht) hr,
    subsetSupEDist_le_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · exact ENNReal.ofReal_le_ofReal_iff hr |>.mp (edist_dist x y ▸ h x hx y hy)
  · rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- Strict lower-bound characterization $r < \rho(A, B)$ for bounded nonempty sets. -/
theorem lt_subsetSupDist_iff {s t : Set X} (hs_ne : s.Nonempty) (ht_ne : t.Nonempty)
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t) {r : ℝ} :
    r < subsetSupDist s t ↔ ∃ x ∈ s, ∃ y ∈ t, r < dist x y := by
  constructor
  · intro hr
    rcases lt_or_ge r 0 with hr0 | hr0
    · obtain ⟨x, hx⟩ := hs_ne
      obtain ⟨y, hy⟩ := ht_ne
      exact ⟨x, hx, y, hy, hr0.trans_le dist_nonneg⟩
    · by_contra hno
      push Not at hno
      have hle : subsetSupDist s t ≤ r := (subsetSupDist_le_iff hs ht hr0).mpr hno
      linarith
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact hxy.trans_le (dist_le_subsetSupDist_of_mem hs ht hx hy)

/-- Real supremum formula $\rho(A, B) = \sup\{d(a, b) : a \in A, b \in B\}$ for bounded nonempty
sets. -/
theorem subsetSupDist_eq_csSup {s t : Set X} (hs : IsBoundedNonempty s)
    (ht : IsBoundedNonempty t) :
    subsetSupDist s t = sSup (Set.image2 dist s t) := by
  have hbdd : BddAbove (Set.image2 dist s t) := by
    refine ⟨subsetSupDist s t, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact dist_le_subsetSupDist_of_mem hs.isBounded ht.isBounded hx hy
  refine le_antisymm ?_ ?_
  · have hr : 0 ≤ sSup (Set.image2 dist s t) := by
      obtain ⟨x, hx⟩ := hs.nonempty
      obtain ⟨y, hy⟩ := ht.nonempty
      exact dist_nonneg.trans (le_csSup hbdd ⟨x, hx, y, hy, rfl⟩)
    exact (subsetSupDist_le_iff hs.isBounded ht.isBounded hr).mpr
      fun x hx y hy ↦ le_csSup hbdd ⟨x, hx, y, hy, rfl⟩
  · refine csSup_le (hs.nonempty.image2 ht.nonempty) ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact dist_le_subsetSupDist_of_mem hs.isBounded ht.isBounded hx hy

/-- Set-to-set supremum separation between two singletons equals the point distance. -/
@[simp]
theorem subsetSupDist_singleton_singleton (x y : X) : subsetSupDist {x} {y} = dist x y := by
  refine le_antisymm ?_
    (dist_le_subsetSupDist_of_mem isBounded_singleton isBounded_singleton rfl rfl)
  refine (subsetSupDist_le_iff isBounded_singleton isBounded_singleton dist_nonneg).mpr ?_
  rintro a rfl b rfl
  exact le_rfl

/-- Monotonicity of `Metric.subsetSupDist` in both arguments when the outer sets are bounded. -/
theorem subsetSupDist_mono {s₁ s₂ t₁ t₂ : Set X} (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂)
    (hs₂ : Bornology.IsBounded s₂) (ht₂ : Bornology.IsBounded t₂) :
    subsetSupDist s₁ t₁ ≤ subsetSupDist s₂ t₂ :=
  (subsetSupDist_le_iff (hs₂.subset hs) (ht₂.subset ht) subsetSupDist_nonneg).mpr
    fun _ hx _ hy ↦ dist_le_subsetSupDist_of_mem hs₂ ht₂ (hs hx) (ht hy)

/-- Comparison $D(A, B) \le \rho(A, B)$ for bounded nonempty sets. -/
theorem subsetInfDist_le_subsetSupDist {s t : Set X} (hs : IsBoundedNonempty s)
    (ht : IsBoundedNonempty t) : subsetInfDist s t ≤ subsetSupDist s t := by
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨y, hy⟩ := ht.nonempty
  exact (subsetInfDist_le_dist_of_mem hx hy).trans
    (dist_le_subsetSupDist_of_mem hs.isBounded ht.isBounded hx hy)

/-- Comparison $H(A, B) \le \rho(A, B)$ for bounded nonempty sets. -/
theorem hausdorffDist_le_subsetSupDist {s t : Set X} (hs : IsBoundedNonempty s)
    (ht : IsBoundedNonempty t) : hausdorffDist s t ≤ subsetSupDist s t := by
  refine hausdorffDist_le_of_mem_dist subsetSupDist_nonneg ?_ ?_
  · intro x hx
    obtain ⟨y, hy⟩ := ht.nonempty
    exact ⟨y, hy, dist_le_subsetSupDist_of_mem hs.isBounded ht.isBounded hx hy⟩
  · intro y hy
    obtain ⟨x, hx⟩ := hs.nonempty
    exact ⟨x, hx, by
      rw [dist_comm]
      exact dist_le_subsetSupDist_of_mem hs.isBounded ht.isBounded hx hy⟩

/-- Diagonal identity $\rho(A, A) = \delta(A)$ for every bounded set $A$. -/
theorem subsetSupDist_self_eq_diam {s : Set X} (hs : Bornology.IsBounded s) :
    subsetSupDist s s = diam s := by
  refine le_antisymm ?_ ?_
  · exact (subsetSupDist_le_iff hs hs diam_nonneg).mpr fun _ hx _ hy ↦ dist_le_diam_of_mem hs hx hy
  · exact diam_le_of_forall_dist_le subsetSupDist_nonneg fun _ hx _ hy ↦
      dist_le_subsetSupDist_of_mem hs hs hx hy

end SupDist

/-- If a bounded nonempty set $B$ satisfies $\rho(\{x\}, B) = 0$ in a metric space, then
$B = \{x\}$. -/
theorem eq_singleton_of_mem_of_subsetSupDist_singleton_zero {X : Type*} [MetricSpace X]
    {x : X} {t : Set X} (ht : IsBoundedNonempty t) (hx : x ∈ t)
    (hzero : subsetSupDist {x} t = 0) : t = {x} := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hx⟩
  have hle : dist x y ≤ 0 :=
    (dist_le_subsetSupDist_of_mem isBounded_singleton ht.isBounded rfl hy).trans_eq hzero
  exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

end SubsetDistances

end Metric

/-! ### Multivalued Composition, Orbits, and $F$-Orbital Completeness -/

namespace Function

section MultivaluedComposition

variable {X Y Z : Type*}

/-- Multivalued composition $(F \circ G)(x) = \bigcup_{y \in G(x)} F(y)$ of two correspondences
$G : X \to \mathcal{P}(Y)$ and $F : Y \to \mathcal{P}(Z)$. -/
def multivaluedComp (F : Y → Set Z) (G : X → Set Y) (x : X) : Set Z :=
  ⋃ y ∈ G x, F y

/-- Definitional unfolding of `Function.multivaluedComp`. -/
lemma multivaluedComp_def (F : Y → Set Z) (G : X → Set Y) :
    multivaluedComp F G = fun x ↦ ⋃ y ∈ G x, F y := by
  rfl

/-- Evaluation formula for `Function.multivaluedComp`. -/
lemma multivaluedComp_apply (F : Y → Set Z) (G : X → Set Y) (x : X) :
    multivaluedComp F G x = ⋃ y ∈ G x, F y := by
  rfl

/-- Membership characterization for `Function.multivaluedComp`. -/
@[simp]
lemma mem_multivaluedComp_iff {F : Y → Set Z} {G : X → Set Y} {x : X} {z : Z} :
    z ∈ multivaluedComp F G x ↔ ∃ y ∈ G x, z ∈ F y := by
  simp only [multivaluedComp_apply, Set.mem_iUnion, exists_prop]

/-- Nonemptiness of `(multivaluedComp F G) x` when `G x` is nonempty and every `F y` is
nonempty. -/
lemma nonempty_multivaluedComp {F : Y → Set Z} {G : X → Set Y} {x : X} (hG : (G x).Nonempty)
    (hF : ∀ y ∈ G x, (F y).Nonempty) : (multivaluedComp F G x).Nonempty := by
  obtain ⟨y, hy⟩ := hG
  obtain ⟨z, hz⟩ := hF y hy
  exact ⟨z, mem_multivaluedComp_iff.mpr ⟨y, hy, hz⟩⟩

end MultivaluedComposition

section MultivaluedOrbit

variable {X : Type*}

/-- An *orbit* of a multivalued mapping $F : X \to \mathcal{P}(X)$ starting at $x_0 \in X$ is a
sequence $(u_n)_{n \ge 0}$ with $u_0 = x_0$ and $u_{n+1} \in F(u_n)$ for all $n \in \mathbb{N}$. -/
def IsMultivaluedOrbit (F : X → Set X) (x₀ : X) (u : ℕ → X) : Prop :=
  u 0 = x₀ ∧ ∀ n : ℕ, u (n + 1) ∈ F (u n)

/-- Definitional unfolding of `Function.IsMultivaluedOrbit`. -/
lemma isMultivaluedOrbit_def (F : X → Set X) (x₀ : X) (u : ℕ → X) :
    IsMultivaluedOrbit F x₀ u = (u 0 = x₀ ∧ ∀ n : ℕ, u (n + 1) ∈ F (u n)) := by
  rfl

/-- Characterization of `Function.IsMultivaluedOrbit`. -/
lemma isMultivaluedOrbit_iff {F : X → Set X} {x₀ : X} {u : ℕ → X} :
    IsMultivaluedOrbit F x₀ u ↔ u 0 = x₀ ∧ ∀ n : ℕ, u (n + 1) ∈ F (u n) := by
  rw [isMultivaluedOrbit_def]

/-- Initial value identity for a multivalued orbit. -/
lemma IsMultivaluedOrbit.zero_eq {F : X → Set X} {x₀ : X} {u : ℕ → X}
    (hu : IsMultivaluedOrbit F x₀ u) : u 0 = x₀ :=
  (isMultivaluedOrbit_iff.mp hu).1

/-- Step membership property $u_{n+1} \in F(u_n)$ for a multivalued orbit. -/
lemma IsMultivaluedOrbit.succ_mem {F : X → Set X} {x₀ : X} {u : ℕ → X}
    (hu : IsMultivaluedOrbit F x₀ u) (n : ℕ) : u (n + 1) ∈ F (u n) :=
  (isMultivaluedOrbit_iff.mp hu).2 n

/-- The Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$ of any selector $T(x) \in F(x)$ is an $F$-orbit
at $x_0$. -/
theorem isMultivaluedOrbit_iterate_of_mem {F : X → Set X} {T : X → X}
    (hT : ∀ x, T x ∈ F x) (x₀ : X) :
    IsMultivaluedOrbit F x₀ (fun n ↦ T^[n] x₀) :=
  isMultivaluedOrbit_iff.mpr ⟨rfl, fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hT (T^[n] x₀)⟩

/-- Orbits of a singleton-valued map $x \mapsto \{T(x)\}$ coincide with its Picard iterate
sequences. -/
theorem isMultivaluedOrbit_singleton_iff (T : X → X) (x₀ : X) (u : ℕ → X) :
    IsMultivaluedOrbit (fun x ↦ {T x}) x₀ u ↔ u = fun n ↦ T^[n] x₀ := by
  constructor
  · intro hu
    ext n
    induction n with
    | zero => exact hu.zero_eq
    | succ k ih =>
      have hmem := hu.succ_mem k
      rw [Set.mem_singleton_iff, ih] at hmem
      rw [hmem, Function.iterate_succ_apply']
  · rintro rfl
    exact isMultivaluedOrbit_iterate_of_mem (fun x ↦ rfl) x₀

end MultivaluedOrbit

end Function

namespace Metric

section MultivaluedOrbitalCompleteness

/-- A uniform space $X$ is *$F$-orbitally complete* with respect to a multivalued mapping
$F : X \to \mathcal{P}(X)$ if every Cauchy subsequence of an $F$-orbit at some $x_0 \in X$
converges in $X$. -/
def IsMultivaluedOrbitallyComplete {X : Type*} [UniformSpace X] (F : X → Set X) : Prop :=
  ∀ x₀ : X, ∀ u : ℕ → X, Function.IsMultivaluedOrbit F x₀ u →
    ∀ φ : ℕ → ℕ, StrictMono φ → CauchySeq (u ∘ φ) → ∃ p : X, Tendsto (u ∘ φ) atTop (𝓝 p)

/-- Definitional unfolding of `Metric.IsMultivaluedOrbitallyComplete`. -/
lemma isMultivaluedOrbitallyComplete_def {X : Type*} [UniformSpace X] (F : X → Set X) :
    IsMultivaluedOrbitallyComplete F =
      ∀ x₀ : X, ∀ u : ℕ → X, Function.IsMultivaluedOrbit F x₀ u →
        ∀ φ : ℕ → ℕ, StrictMono φ → CauchySeq (u ∘ φ) →
          ∃ p : X, Tendsto (u ∘ φ) atTop (𝓝 p) := by
  rfl

/-- Characterization of `Metric.IsMultivaluedOrbitallyComplete`. -/
lemma isMultivaluedOrbitallyComplete_iff {X : Type*} [UniformSpace X] {F : X → Set X} :
    IsMultivaluedOrbitallyComplete F ↔
      ∀ x₀ : X, ∀ u : ℕ → X, Function.IsMultivaluedOrbit F x₀ u →
        ∀ φ : ℕ → ℕ, StrictMono φ → CauchySeq (u ∘ φ) →
          ∃ p : X, Tendsto (u ∘ φ) atTop (𝓝 p) := by
  rw [isMultivaluedOrbitallyComplete_def]

/-- Every complete uniform (in particular, complete metric) space is $F$-orbitally complete for
every multivalued mapping $F$. -/
theorem isMultivaluedOrbitallyComplete_of_completeSpace {X : Type*} [UniformSpace X]
    [CompleteSpace X] (F : X → Set X) : IsMultivaluedOrbitallyComplete F :=
  isMultivaluedOrbitallyComplete_iff.mpr fun _ _ _ _ _ hcauchy ↦
    cauchySeq_tendsto_of_complete hcauchy

/-- Any Cauchy subsequence of an $F$-orbit in an $F$-orbitally complete space converges in $X$. -/
theorem IsMultivaluedOrbitallyComplete.tendsto_of_subseq_cauchySeq {X : Type*} [UniformSpace X]
    {F : X → Set X} (hF : IsMultivaluedOrbitallyComplete F) {x₀ : X} {u : ℕ → X}
    (hu : Function.IsMultivaluedOrbit F x₀ u) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hcauchy : CauchySeq (u ∘ φ)) : ∃ p : X, Tendsto (u ∘ φ) atTop (𝓝 p) :=
  (isMultivaluedOrbitallyComplete_iff.mp hF) x₀ u hu φ hφ hcauchy

private lemma tendsto_of_cauchySeq_finite_range' {X : Type*} [UniformSpace X] {u : ℕ → X}
    (hu : CauchySeq u) (hfin : (Set.range u).Finite) : ∃ p : X, Tendsto u atTop (𝓝 p) := by
  classical
  have hfreq : ∃ p ∈ Set.range u, ∃ᶠ n in atTop, u n = p := by
    by_contra hnone
    push Not at hnone
    have hev : ∀ᶠ n in atTop, ∀ p ∈ Set.range u, u n ≠ p :=
      hfin.eventually_all.mpr fun p hp ↦ by simpa only [Filter.not_frequently] using hnone p hp
    obtain ⟨n, hn⟩ := hev.exists
    exact hn (u n) (Set.mem_range_self n) rfl
  obtain ⟨p, _, hp⟩ := hfreq
  refine ⟨p, tendsto_iff_eventually.mpr fun s hs ↦ ?_⟩
  obtain ⟨V, hV, hVs⟩ := UniformSpace.mem_nhds_iff.mp hs
  obtain ⟨N, hN⟩ := (_root_.cauchySeq_iff.mp hu) V hV
  obtain ⟨m, hmp, hmN⟩ := (hp.and_eventually (Ici_mem_atTop N)).exists
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ hVs ?_⟩
  exact SetRel.mem_ball.mpr (hmp ▸ hN n hn m hmN)

/-- Selector permanence: if $X$ is $F$-orbitally complete and $T : X \to X$ is a single-valued
selector satisfying $T(x) \in F(x)$ for all $x \in X$, then $X$ is $T$-orbitally complete. -/
theorem IsMultivaluedOrbitallyComplete.isOrbitallyComplete_of_mem {X : Type*} [UniformSpace X]
    {F : X → Set X} (hF : IsMultivaluedOrbitallyComplete F) {T : X → X}
    (hT : ∀ x, T x ∈ F x) : IsOrbitallyComplete T := by
  classical
  rw [isOrbitallyComplete_iff]
  intro x₀ u hu_mem hcauchy
  choose k hk using fun n ↦ Function.mem_orbit_iff.mp (hu_mem n)
  by_cases hbdd : BddAbove (Set.range k)
  · obtain ⟨K, hK⟩ := hbdd
    have hsub : Set.range u ⊆ Function.finiteOrbit T x₀ K := by
      rintro _ ⟨n, rfl⟩
      rw [← hk n]
      exact Function.iterate_mem_finiteOrbit T x₀ (hK (Set.mem_range_self n))
    exact tendsto_of_cauchySeq_finite_range' hcauchy
      ((Function.finite_finiteOrbit T x₀ K).subset hsub)
  · have hunb : ∀ M : ℕ, ∃ n : ℕ, M < k n := by
      intro M
      obtain ⟨_, ⟨n, rfl⟩, hMn⟩ := not_bddAbove_iff.mp hbdd M
      exact ⟨n, hMn⟩
    let step : ℕ → ℕ := fun r ↦ (hunb ((Finset.range (r + 1)).sup k)).choose
    have hstep_gt : ∀ r : ℕ, (Finset.range (r + 1)).sup k < k (step r) :=
      fun r ↦ (hunb ((Finset.range (r + 1)).sup k)).choose_spec
    let ψ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ step prev)
    have hψ_lt_succ : ∀ m : ℕ, ψ m < ψ (m + 1) := by
      intro m
      by_contra hle
      push Not at hle
      have hmem : step (ψ m) ∈ Finset.range (ψ m + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have hle_sup : k (step (ψ m)) ≤ (Finset.range (ψ m + 1)).sup k := Finset.le_sup hmem
      have hlt := hstep_gt (ψ m)
      omega
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ hψ_lt_succ
    have hkψ_lt_succ : ∀ m : ℕ, k (ψ m) < k (ψ (m + 1)) := by
      intro m
      have hmem : ψ m ∈ Finset.range (ψ m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self (ψ m))
      have hle_sup : k (ψ m) ≤ (Finset.range (ψ m + 1)).sup k := Finset.le_sup hmem
      exact lt_of_le_of_lt hle_sup (hstep_gt (ψ m))
    have hkψ_strict : StrictMono (k ∘ ψ) := strictMono_nat_of_lt_succ hkψ_lt_succ
    let v : ℕ → X := fun m ↦ T^[m] x₀
    have hv : Function.IsMultivaluedOrbit F x₀ v := Function.isMultivaluedOrbit_iterate_of_mem hT x₀
    have heq : v ∘ (k ∘ ψ) = u ∘ ψ := by
      ext m
      exact hk (ψ m)
    have hcauchy_sub : CauchySeq (v ∘ (k ∘ ψ)) := by
      rw [heq]
      exact hcauchy.comp_tendsto hψ_strict.tendsto_atTop
    obtain ⟨p, hp⟩ := hF.tendsto_of_subseq_cauchySeq hv hkψ_strict hcauchy_sub
    rw [heq] at hp
    exact ⟨p, tendsto_nhds_of_cauchySeq_of_subseq hcauchy hψ_strict.tendsto_atTop hp⟩

/-- Equivalence of $F$-orbital completeness for a singleton correspondence $x \mapsto \{T(x)\}$
and $T$-orbital completeness. -/
theorem isMultivaluedOrbitallyComplete_singleton_iff {X : Type*} [UniformSpace X] (T : X → X) :
    IsMultivaluedOrbitallyComplete (fun x ↦ {T x}) ↔ IsOrbitallyComplete T := by
  constructor
  · intro hF
    exact hF.isOrbitallyComplete_of_mem fun x ↦ rfl
  · intro hT
    rw [isMultivaluedOrbitallyComplete_iff]
    intro x₀ u hu φ _ hcauchy
    have hu_eq : u = fun n ↦ T^[n] x₀ :=
      (Function.isMultivaluedOrbit_singleton_iff T x₀ u).mp hu
    refine hT.tendsto_of_cauchySeq (x := x₀) (fun n ↦ ?_) hcauchy
    rw [Function.comp_apply, hu_eq]
    exact Function.iterate_mem_orbit T x₀ (φ n)

end MultivaluedOrbitalCompleteness

/-! ### Ćirić (1974) Multivalued Quasi-Contractions and Theorem 3 -/

section MultivaluedCiricMax

variable {X : Type*} [PseudoMetricSpace X]

/-- Ćirić's (1974) five-term multivalued displacement quantity
$M_F(x, y) = \max\bigl\{d(x, y), \rho(x, Fx), \rho(y, Fy), D(x, Fy), D(y, Fx)\bigr\}$. -/
noncomputable def multivaluedCiricSupMax (F : X → Set X) (x y : X) : ℝ :=
  max (dist x y)
    (max (subsetSupDist {x} (F x))
      (max (subsetSupDist {y} (F y)) (max (subsetInfDist {x} (F y)) (subsetInfDist {y} (F x)))))

/-- Definitional unfolding of `Metric.multivaluedCiricSupMax`. -/
lemma multivaluedCiricSupMax_def (F : X → Set X) :
    multivaluedCiricSupMax F = fun x y ↦
      max (dist x y)
        (max (subsetSupDist {x} (F x))
          (max (subsetSupDist {y} (F y))
            (max (subsetInfDist {x} (F y)) (subsetInfDist {y} (F x))))) := by
  rfl

/-- Evaluation formula for `Metric.multivaluedCiricSupMax`. -/
@[grind =]
lemma multivaluedCiricSupMax_apply (F : X → Set X) (x y : X) :
    multivaluedCiricSupMax F x y =
      max (dist x y)
        (max (subsetSupDist {x} (F x))
          (max (subsetSupDist {y} (F y))
            (max (subsetInfDist {x} (F y)) (subsetInfDist {y} (F x))))) := by
  rfl

/-- Nonnegativity of `Metric.multivaluedCiricSupMax`. -/
lemma multivaluedCiricSupMax_nonneg (F : X → Set X) (x y : X) :
    0 ≤ multivaluedCiricSupMax F x y := by
  rw [multivaluedCiricSupMax_apply]
  exact le_max_of_le_left dist_nonneg

/-- Lower bound $d(x, y) \le M_F(x, y)$. -/
lemma dist_le_multivaluedCiricSupMax (F : X → Set X) (x y : X) :
    dist x y ≤ multivaluedCiricSupMax F x y := by
  rw [multivaluedCiricSupMax_apply]
  exact le_max_left _ _

/-- Lower bound $\rho(x, Fx) \le M_F(x, y)$. -/
lemma subsetSupDist_self_left_le_multivaluedCiricSupMax (F : X → Set X) (x y : X) :
    subsetSupDist {x} (F x) ≤ multivaluedCiricSupMax F x y := by
  rw [multivaluedCiricSupMax_apply]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- Lower bound $\rho(y, Fy) \le M_F(x, y)$. -/
lemma subsetSupDist_self_right_le_multivaluedCiricSupMax (F : X → Set X) (x y : X) :
    subsetSupDist {y} (F y) ≤ multivaluedCiricSupMax F x y := by
  rw [multivaluedCiricSupMax_apply]
  exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Lower bound $D(x, Fy) \le M_F(x, y)$. -/
lemma subsetInfDist_cross_left_le_multivaluedCiricSupMax (F : X → Set X) (x y : X) :
    subsetInfDist {x} (F y) ≤ multivaluedCiricSupMax F x y := by
  rw [multivaluedCiricSupMax_apply]
  exact le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Lower bound $D(y, Fx) \le M_F(x, y)$. -/
lemma subsetInfDist_cross_right_le_multivaluedCiricSupMax (F : X → Set X) (x y : X) :
    subsetInfDist {y} (F x) ≤ multivaluedCiricSupMax F x y := by
  rw [multivaluedCiricSupMax_apply]
  exact le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Upper-bound equivalence for `Metric.multivaluedCiricSupMax`. -/
lemma multivaluedCiricSupMax_le_iff {F : X → Set X} {x y : X} {r : ℝ} :
    multivaluedCiricSupMax F x y ≤ r ↔
      dist x y ≤ r ∧ subsetSupDist {x} (F x) ≤ r ∧ subsetSupDist {y} (F y) ≤ r ∧
        subsetInfDist {x} (F y) ≤ r ∧ subsetInfDist {y} (F x) ≤ r := by
  simp only [multivaluedCiricSupMax_apply, max_le_iff]

/-- Symmetry of `Metric.multivaluedCiricSupMax` in $x$ and $y$. -/
lemma multivaluedCiricSupMax_comm (F : X → Set X) (x y : X) :
    multivaluedCiricSupMax F x y = multivaluedCiricSupMax F y x := by
  refine le_antisymm ?_ ?_ <;>
  · rw [multivaluedCiricSupMax_le_iff, dist_comm]
    exact ⟨dist_le_multivaluedCiricSupMax _ _ _,
      subsetSupDist_self_right_le_multivaluedCiricSupMax _ _ _,
      subsetSupDist_self_left_le_multivaluedCiricSupMax _ _ _,
      subsetInfDist_cross_right_le_multivaluedCiricSupMax _ _ _,
      subsetInfDist_cross_left_le_multivaluedCiricSupMax _ _ _⟩

end MultivaluedCiricMax

section MultivaluedCiricDef

variable {X : Type*} [PseudoMetricSpace X]

/-- A multivalued mapping $F : X \to BN(X)$ is a *multivalued Ćirić quasi-contraction with
constant $q \in [0, 1)$* if $\rho(Fx, Fy) \le q M_F(x, y)$ for all $x, y \in X$. -/
def IsMultivaluedCiricQuasiContractionWith (q : ℝ) (F : X → Set X) : Prop :=
  IsBoundedNonemptyValued F ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ x y, subsetSupDist (F x) (F y) ≤ q * multivaluedCiricSupMax F x y

/-- Definitional unfolding of `Metric.IsMultivaluedCiricQuasiContractionWith`. -/
lemma isMultivaluedCiricQuasiContractionWith_def (q : ℝ) (F : X → Set X) :
    IsMultivaluedCiricQuasiContractionWith q F =
      (IsBoundedNonemptyValued F ∧ 0 ≤ q ∧ q < 1 ∧
        ∀ x y, subsetSupDist (F x) (F y) ≤ q * multivaluedCiricSupMax F x y) := by
  rfl

/-- Characterization of `Metric.IsMultivaluedCiricQuasiContractionWith`. -/
lemma isMultivaluedCiricQuasiContractionWith_iff {q : ℝ} {F : X → Set X} :
    IsMultivaluedCiricQuasiContractionWith q F ↔
      IsBoundedNonemptyValued F ∧ 0 ≤ q ∧ q < 1 ∧
        ∀ x y, subsetSupDist (F x) (F y) ≤ q * multivaluedCiricSupMax F x y := by
  rw [isMultivaluedCiricQuasiContractionWith_def]

/-- A multivalued Ćirić quasi-contraction is bounded-nonempty valued. -/
lemma IsMultivaluedCiricQuasiContractionWith.isBoundedNonemptyValued {q : ℝ} {F : X → Set X}
    (hF : IsMultivaluedCiricQuasiContractionWith q F) : IsBoundedNonemptyValued F :=
  (isMultivaluedCiricQuasiContractionWith_iff.mp hF).1

/-- Nonnegativity of the contraction constant $q$. -/
lemma IsMultivaluedCiricQuasiContractionWith.nonneg {q : ℝ} {F : X → Set X}
    (hF : IsMultivaluedCiricQuasiContractionWith q F) : 0 ≤ q :=
  (isMultivaluedCiricQuasiContractionWith_iff.mp hF).2.1

/-- Strict sub-unit bound $q < 1$ on the contraction constant. -/
lemma IsMultivaluedCiricQuasiContractionWith.lt_one {q : ℝ} {F : X → Set X}
    (hF : IsMultivaluedCiricQuasiContractionWith q F) : q < 1 :=
  (isMultivaluedCiricQuasiContractionWith_iff.mp hF).2.2.1

/-- Pointwise multivalued quasi-contraction inequality. -/
lemma IsMultivaluedCiricQuasiContractionWith.subsetSupDist_le {q : ℝ} {F : X → Set X}
    (hF : IsMultivaluedCiricQuasiContractionWith q F) (x y : X) :
    subsetSupDist (F x) (F y) ≤ q * multivaluedCiricSupMax F x y :=
  (isMultivaluedCiricQuasiContractionWith_iff.mp hF).2.2.2 x y

/-- A multivalued mapping $F : X \to BN(X)$ is a *multivalued Ćirić quasi-contraction* if it
satisfies the contraction condition for some $q \in [0, 1)$. -/
def IsMultivaluedCiricQuasiContraction (F : X → Set X) : Prop :=
  ∃ q, IsMultivaluedCiricQuasiContractionWith q F

/-- Definitional unfolding of `Metric.IsMultivaluedCiricQuasiContraction`. -/
lemma isMultivaluedCiricQuasiContraction_def (F : X → Set X) :
    IsMultivaluedCiricQuasiContraction F =
      ∃ q, IsMultivaluedCiricQuasiContractionWith q F := by
  rfl

/-- Characterization of `Metric.IsMultivaluedCiricQuasiContraction`. -/
lemma isMultivaluedCiricQuasiContraction_iff {F : X → Set X} :
    IsMultivaluedCiricQuasiContraction F ↔
      ∃ q, IsMultivaluedCiricQuasiContractionWith q F := by
  rw [isMultivaluedCiricQuasiContraction_def]

end MultivaluedCiricDef

section SelectorLemma

/-- Geometric approximation selector for bounded nonempty sets: for any $s \in BN(X)$, point
$x \in X$, and factor $c < 1$, there exists $y \in s$ with
$c \cdot \rho(\{x\}, s) \le d(x, y)$. -/
theorem IsBoundedNonempty.exists_dist_ge_mul_subsetSupDist {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : IsBoundedNonempty s) (x : X) {c : ℝ} (hc1 : c < 1) :
    ∃ y ∈ s, c * subsetSupDist {x} s ≤ dist x y := by
  rcases le_or_gt (subsetSupDist {x} s) 0 with h0 | hpos
  · have heq : subsetSupDist {x} s = 0 := le_antisymm h0 subsetSupDist_nonneg
    obtain ⟨y, hy⟩ := hs.nonempty
    refine ⟨y, hy, ?_⟩
    rw [heq, mul_zero]
    exact dist_nonneg
  · have hlt : c * subsetSupDist {x} s < subsetSupDist {x} s := by nlinarith
    obtain ⟨u, hu, y, hy, hxy⟩ := (lt_subsetSupDist_iff (singleton_nonempty x) hs.nonempty
      isBounded_singleton hs.isBounded).mp hlt
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨y, hy, hxy.le⟩

end SelectorLemma

namespace IsMultivaluedCiricQuasiContractionWith

section MetricSpace

variable {X : Type*} [MetricSpace X] {q : ℝ} {F : X → Set X}

/-- Any fixed point $x^\ast \in F(x^\ast)$ of a multivalued Ćirić quasi-contraction satisfies
$F(x^\ast) = \{x^\ast\}$. -/
theorem eq_singleton_of_isMultivaluedFixedPt (hF : IsMultivaluedCiricQuasiContractionWith q F)
    {xStar : X} (hx : Function.IsMultivaluedFixedPt F xStar) : F xStar = {xStar} := by
  have hx_mem : xStar ∈ F xStar := Function.isMultivaluedFixedPt_iff.mp hx
  have hbn := hF.isBoundedNonemptyValued xStar
  have hρ_self : subsetSupDist {xStar} (F xStar) ≤ subsetSupDist (F xStar) (F xStar) :=
    subsetSupDist_mono (Set.singleton_subset_iff.mpr hx_mem) subset_rfl
      hbn.isBounded hbn.isBounded
  have hinf0 : subsetInfDist {xStar} (F xStar) = 0 :=
    le_antisymm ((subsetInfDist_le_dist_of_mem rfl hx_mem).trans_eq (dist_self xStar))
      subsetInfDist_nonneg
  have hmax : multivaluedCiricSupMax F xStar xStar = subsetSupDist {xStar} (F xStar) := by
    refine le_antisymm ?_ (subsetSupDist_self_left_le_multivaluedCiricSupMax F xStar xStar)
    rw [multivaluedCiricSupMax_le_iff, dist_self, hinf0]
    exact ⟨subsetSupDist_nonneg, le_rfl, le_rfl, subsetSupDist_nonneg, subsetSupDist_nonneg⟩
  have hle : subsetSupDist (F xStar) (F xStar) ≤ q * subsetSupDist (F xStar) (F xStar) := by
    calc subsetSupDist (F xStar) (F xStar)
        ≤ q * multivaluedCiricSupMax F xStar xStar := hF.subsetSupDist_le xStar xStar
      _ = q * subsetSupDist {xStar} (F xStar) := by rw [hmax]
      _ ≤ q * subsetSupDist (F xStar) (F xStar) :=
          mul_le_mul_of_nonneg_left hρ_self hF.nonneg
  have hzero_self : subsetSupDist (F xStar) (F xStar) = 0 :=
    le_antisymm (by nlinarith [hF.lt_one, subsetSupDist_nonneg (s := F xStar) (t := F xStar)])
      subsetSupDist_nonneg
  have hzero : subsetSupDist {xStar} (F xStar) = 0 :=
    le_antisymm (hρ_self.trans_eq hzero_self) subsetSupDist_nonneg
  exact eq_singleton_of_mem_of_subsetSupDist_singleton_zero hbn hx_mem hzero

/-- A multivalued Ćirić quasi-contraction admits at most one fixed point. -/
theorem eq_of_isMultivaluedFixedPt (hF : IsMultivaluedCiricQuasiContractionWith q F)
    {p₁ p₂ : X} (hp₁ : Function.IsMultivaluedFixedPt F p₁)
    (hp₂ : Function.IsMultivaluedFixedPt F p₂) : p₁ = p₂ := by
  have h1 : F p₁ = {p₁} := hF.eq_singleton_of_isMultivaluedFixedPt hp₁
  have h2 : F p₂ = {p₂} := hF.eq_singleton_of_isMultivaluedFixedPt hp₂
  have hmax : multivaluedCiricSupMax F p₁ p₂ = dist p₁ p₂ := by
    refine le_antisymm ?_ (dist_le_multivaluedCiricSupMax F p₁ p₂)
    rw [multivaluedCiricSupMax_le_iff, h1, h2, subsetSupDist_singleton_singleton,
      subsetSupDist_singleton_singleton, subsetInfDist_singleton_singleton,
      subsetInfDist_singleton_singleton, dist_self, dist_self, dist_comm p₂ p₁]
    exact ⟨le_rfl, dist_nonneg, dist_nonneg, le_rfl, le_rfl⟩
  have hle : dist p₁ p₂ ≤ q * dist p₁ p₂ := by
    calc dist p₁ p₂ = subsetSupDist (F p₁) (F p₂) := by
          rw [h1, h2, subsetSupDist_singleton_singleton]
      _ ≤ q * multivaluedCiricSupMax F p₁ p₂ := hF.subsetSupDist_le p₁ p₂
      _ = q * dist p₁ p₂ := by rw [hmax]
  exact dist_le_zero.mp (by nlinarith [hF.lt_one, dist_nonneg (x := p₁) (y := p₂)])

private noncomputable def qPowSelector (hF : IsMultivaluedCiricQuasiContractionWith q F)
    {a : ℝ} (ha₀ : 0 < a) : {T : X → X // ∀ x, T x ∈ F x ∧ q ^ a * subsetSupDist {x} (F x) ≤
      dist x (T x)} := by
  classical
  have hqa : q ^ a < 1 := Real.rpow_lt_one hF.nonneg hF.lt_one ha₀
  have hch : ∀ x : X, ∃ y ∈ F x, q ^ a * subsetSupDist {x} (F x) ≤ dist x y :=
    fun x ↦ (hF.isBoundedNonemptyValued.isBoundedNonempty x).exists_dist_ge_mul_subsetSupDist x hqa
  exact ⟨fun x ↦ (hch x).choose, fun x ↦ (hch x).choose_spec⟩

private lemma isCiricQuasiContractionWith_qPowSelector
    (hF : IsMultivaluedCiricQuasiContractionWith q F) {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    IsCiricQuasiContractionWith (q ^ (1 - a)) (hF.qPowSelector ha₀).val := by
  let sel := hF.qPowSelector ha₀
  let T : X → X := sel.val
  have hT_mem : ∀ x, T x ∈ F x := fun x ↦ (sel.property x).1
  have hT_dist : ∀ x, q ^ a * subsetSupDist {x} (F x) ≤ dist x (T x) :=
    fun x ↦ (sel.property x).2
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha₁
  have hq1a_nonneg : 0 ≤ q ^ (1 - a) := Real.rpow_nonneg hF.nonneg _
  have hq1a_lt : q ^ (1 - a) < 1 := Real.rpow_lt_one hF.nonneg hF.lt_one h1a_pos
  have hqa_le_one : q ^ a ≤ 1 := Real.rpow_le_one hF.nonneg hF.lt_one.le ha₀.le
  refine isCiricQuasiContractionWith_iff.mpr ⟨hq1a_nonneg, hq1a_lt, fun x y ↦ ?_⟩
  have hFT : dist (T x) (T y) ≤ subsetSupDist (F x) (F y) :=
    dist_le_subsetSupDist_of_mem (hF.isBoundedNonemptyValued.isBounded x)
      (hF.isBoundedNonemptyValued.isBounded y) (hT_mem x) (hT_mem y)
  have hq_eq : q = q ^ (1 - a) * q ^ a := by
    have hsum : (1 - a) + a = 1 := by ring
    calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ = q ^ ((1 - a) + a) := by congr 1; exact hsum.symm
      _ = q ^ (1 - a) * q ^ a := Real.rpow_add' hF.nonneg (by norm_num)
  have hmul_max : q ^ a * multivaluedCiricSupMax F x y ≤ ciricQuasiMax T x y := by
    have hqa_nonneg : 0 ≤ q ^ a := Real.rpow_nonneg hF.nonneg a
    rw [multivaluedCiricSupMax_apply]
    simp only [mul_max_of_nonneg _ _ hqa_nonneg, max_le_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc q ^ a * dist x y ≤ 1 * dist x y :=
            mul_le_mul_of_nonneg_right hqa_le_one dist_nonneg
        _ = dist x y := one_mul _
        _ ≤ ciricQuasiMax T x y := dist_le_ciricQuasiMax T x y
    · exact (hT_dist x).trans (dist_self_left_le_ciricQuasiMax T x y)
    · exact (hT_dist y).trans (dist_self_right_le_ciricQuasiMax T x y)
    · calc q ^ a * subsetInfDist {x} (F y) ≤ 1 * subsetInfDist {x} (F y) :=
            mul_le_mul_of_nonneg_right hqa_le_one subsetInfDist_nonneg
        _ = subsetInfDist {x} (F y) := one_mul _
        _ ≤ dist x (T y) := subsetInfDist_le_dist_of_mem rfl (hT_mem y)
        _ ≤ ciricQuasiMax T x y := dist_cross_left_le_ciricQuasiMax T x y
    · calc q ^ a * subsetInfDist {y} (F x) ≤ 1 * subsetInfDist {y} (F x) :=
            mul_le_mul_of_nonneg_right hqa_le_one subsetInfDist_nonneg
        _ = subsetInfDist {y} (F x) := one_mul _
        _ ≤ dist y (T x) := subsetInfDist_le_dist_of_mem rfl (hT_mem x)
        _ ≤ ciricQuasiMax T x y := dist_cross_right_le_ciricQuasiMax T x y
  calc dist (T x) (T y) ≤ subsetSupDist (F x) (F y) := hFT
    _ ≤ q * multivaluedCiricSupMax F x y := hF.subsetSupDist_le x y
    _ = q ^ (1 - a) * (q ^ a * multivaluedCiricSupMax F x y) := by
          conv_lhs => rw [hq_eq, mul_assoc]
    _ ≤ q ^ (1 - a) * ciricQuasiMax T x y := mul_le_mul_of_nonneg_left hmul_max hq1a_nonneg

/-- **Ćirić's Multivalued Fixed-Point Theorem (1974, Theorem 3)**: every multivalued Ćirić
quasi-contraction $F : X \to BN(X)$ on a nonempty $F$-orbitally complete metric space has a unique
fixed point $x^\ast \in X$, and moreover $F(x^\ast) = \{x^\ast\}$. -/
theorem existsUnique_fixedPt [Nonempty X] (hcomp : IsMultivaluedOrbitallyComplete F)
    (hF : IsMultivaluedCiricQuasiContractionWith q F) :
    ∃! xStar : X, Function.IsMultivaluedFixedPt F xStar ∧ F xStar = {xStar} := by
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  let sel := hF.qPowSelector ha0
  let T : X → X := sel.val
  have hT_mem : ∀ x, T x ∈ F x := fun x ↦ (sel.property x).1
  have hT_qc : IsCiricQuasiContractionWith (q ^ (1 - (1 / 2 : ℝ))) T :=
    hF.isCiricQuasiContractionWith_qPowSelector ha0 ha1
  have hcompT : IsOrbitallyComplete T := hcomp.isOrbitallyComplete_of_mem hT_mem
  obtain ⟨xStar, hxT, _⟩ := hT_qc.existsUnique_fixedPt hcompT
  have hxF : Function.IsMultivaluedFixedPt F xStar := by
    rw [Function.isMultivaluedFixedPt_iff]
    have hmem : T xStar ∈ F xStar := hT_mem xStar
    rwa [hxT.eq] at hmem
  refine ⟨xStar, ⟨hxF, hF.eq_singleton_of_isMultivaluedFixedPt hxF⟩, fun y hy ↦ ?_⟩
  exact hF.eq_of_isMultivaluedFixedPt hy.1 hxF

/-- Distinguished unique fixed point of a multivalued Ćirić quasi-contraction on a nonempty
$F$-orbitally complete metric space. -/
noncomputable def fixedPoint [Nonempty X] (hcomp : IsMultivaluedOrbitallyComplete F)
    (hF : IsMultivaluedCiricQuasiContractionWith q F) : X :=
  (hF.existsUnique_fixedPt hcomp).choose

/-- Definitional unfolding of `IsMultivaluedCiricQuasiContractionWith.fixedPoint`. -/
lemma fixedPoint_def [Nonempty X] (hcomp : IsMultivaluedOrbitallyComplete F)
    (hF : IsMultivaluedCiricQuasiContractionWith q F) :
    hF.fixedPoint hcomp = (hF.existsUnique_fixedPt hcomp).choose := by
  rfl

/-- `IsMultivaluedCiricQuasiContractionWith.fixedPoint` is a fixed point of $F$. -/
theorem isMultivaluedFixedPt_fixedPoint [Nonempty X] (hcomp : IsMultivaluedOrbitallyComplete F)
    (hF : IsMultivaluedCiricQuasiContractionWith q F) :
    Function.IsMultivaluedFixedPt F (hF.fixedPoint hcomp) := by
  rw [fixedPoint_def]
  exact (hF.existsUnique_fixedPt hcomp).choose_spec.1.1

/-- Evaluation $F(x^\ast) = \{x^\ast\}$ at the unique fixed point. -/
theorem apply_fixedPoint_eq_singleton [Nonempty X] (hcomp : IsMultivaluedOrbitallyComplete F)
    (hF : IsMultivaluedCiricQuasiContractionWith q F) :
    F (hF.fixedPoint hcomp) = {hF.fixedPoint hcomp} := by
  rw [fixedPoint_def]
  exact (hF.existsUnique_fixedPt hcomp).choose_spec.1.2

/-- Uniqueness characterization of `IsMultivaluedCiricQuasiContractionWith.fixedPoint`. -/
theorem eq_fixedPoint_of_isMultivaluedFixedPt [Nonempty X]
    (hcomp : IsMultivaluedOrbitallyComplete F) (hF : IsMultivaluedCiricQuasiContractionWith q F)
    {y : X} (hy : Function.IsMultivaluedFixedPt F y) : y = hF.fixedPoint hcomp :=
  hF.eq_of_isMultivaluedFixedPt hy (hF.isMultivaluedFixedPt_fixedPoint hcomp)

/-- Orbit convergence and a priori rate bound for Ćirić's (1974) multivalued fixed-point theorem:
for every $a \in (0, 1)$ and $x_0 \in X$, there exists an $F$-orbit $(x_n)_{n \ge 0}$ at $x_0$
converging to $x^\ast$ with $d(x_n, x^\ast) \le \frac{(q^{1-a})^n}{1 - q^{1-a}} d(x_0, x_1)$. -/
theorem exists_multivaluedOrbit_tendsto_and_dist_le [Nonempty X]
    (hcomp : IsMultivaluedOrbitallyComplete F) (hF : IsMultivaluedCiricQuasiContractionWith q F)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (x₀ : X) :
    ∃ xSeq : ℕ → X, Function.IsMultivaluedOrbit F x₀ xSeq ∧
      Tendsto xSeq atTop (𝓝 (hF.fixedPoint hcomp)) ∧
      ∀ n : ℕ, dist (xSeq n) (hF.fixedPoint hcomp) ≤
        (q ^ (1 - a)) ^ n / (1 - q ^ (1 - a)) * dist (xSeq 0) (xSeq 1) := by
  let sel := hF.qPowSelector ha₀
  let T : X → X := sel.val
  have hT_mem : ∀ x, T x ∈ F x := fun x ↦ (sel.property x).1
  have hT_qc : IsCiricQuasiContractionWith (q ^ (1 - a)) T :=
    hF.isCiricQuasiContractionWith_qPowSelector ha₀ ha₁
  have hcompT : IsOrbitallyComplete T := hcomp.isOrbitallyComplete_of_mem hT_mem
  have hxStar_fixT : Function.IsFixedPt T (hT_qc.fixedPoint hcompT) :=
    hT_qc.isFixedPt_fixedPoint hcompT
  have hxStar_fixF : Function.IsMultivaluedFixedPt F (hT_qc.fixedPoint hcompT) := by
    rw [Function.isMultivaluedFixedPt_iff]
    have hmem := hT_mem (hT_qc.fixedPoint hcompT)
    rwa [hxStar_fixT.eq] at hmem
  have hfp_eq : hT_qc.fixedPoint hcompT = hF.fixedPoint hcomp :=
    hF.eq_fixedPoint_of_isMultivaluedFixedPt hcomp hxStar_fixF
  refine ⟨fun n ↦ T^[n] x₀, Function.isMultivaluedOrbit_iterate_of_mem hT_mem x₀, ?_, fun n ↦ ?_⟩
  · simpa only [hfp_eq] using hT_qc.tendsto_iterate hcompT x₀
  · have hbound := hT_qc.dist_iterate_fixedPoint_le hcompT x₀ n
    simpa only [hfp_eq, Function.iterate_zero_apply, Function.iterate_one] using hbound

end MetricSpace

end IsMultivaluedCiricQuasiContractionWith

/-! ### Non-Vacuity and Separating Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- The open interval $(0, 1) \subseteq \mathbb{R}$ belongs to $BN(\mathbb{R})$ while failing to
be closed in $\mathbb{R}$, showing that $BN(\mathbb{R})$ strictly extends $CB(\mathbb{R})$. -/
theorem isBoundedNonempty_Ioo_zero_one :
    IsBoundedNonempty (Set.Ioo (0 : ℝ) 1) ∧ ¬ IsClosedBounded (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨isBoundedNonempty_iff.mpr ⟨⟨1 / 2, by norm_num⟩, isBounded_Ioo 0 1⟩, ?_⟩
  intro hcb
  have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← hcb.isClosed.closure_eq, closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  exact (lt_irrefl (0 : ℝ)) h0.1

/-- Non-singleton intended-domain witness: $F(x) = [0, |x|/2]$ on $\mathbb{R}$ is a multivalued
Ćirić quasi-contraction with constant $q = 1/2$, uniquely fixed at $0$ with $F(0) = \{0\}$ while
$F(2) = [0, 1]$ is nontrivial. -/
theorem isMultivaluedCiricQuasiContractionWith_Icc_abs_half :
    IsMultivaluedCiricQuasiContractionWith (1 / 2)
      (fun x : ℝ ↦ Set.Icc (0 : ℝ) (|x| / 2)) := by
  have hbn : IsBoundedNonemptyValued (fun x : ℝ ↦ Set.Icc (0 : ℝ) (|x| / 2)) := by
    intro x
    exact isBoundedNonempty_iff.mpr
      ⟨nonempty_Icc.mpr (by positivity), isBounded_Icc 0 (|x| / 2)⟩
  refine isMultivaluedCiricQuasiContractionWith_iff.mpr
    ⟨hbn, by norm_num, by norm_num, fun x y ↦ ?_⟩
  have hsup_le : subsetSupDist (Set.Icc (0 : ℝ) (|x| / 2)) (Set.Icc (0 : ℝ) (|y| / 2)) ≤
      max (|x| / 2) (|y| / 2) := by
    refine (subsetSupDist_le_iff (hbn.isBounded x) (hbn.isBounded y) (by positivity)).mpr ?_
    intro u hu v hv
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, le_max_left (|x| / 2) (|y| / 2),
      le_max_right (|x| / 2) (|y| / 2)]
  have hleft : |x| / 2 ≤ (1 / 2) * subsetSupDist {x} (Set.Icc (0 : ℝ) (|x| / 2)) := by
    have h0 : dist x 0 ≤ subsetSupDist {x} (Set.Icc (0 : ℝ) (|x| / 2)) :=
      dist_le_subsetSupDist_of_mem isBounded_singleton (hbn.isBounded x) rfl
        ⟨le_rfl, by positivity⟩
    rw [Real.dist_eq, sub_zero] at h0
    linarith
  have hright : |y| / 2 ≤ (1 / 2) * subsetSupDist {y} (Set.Icc (0 : ℝ) (|y| / 2)) := by
    have h0 : dist y 0 ≤ subsetSupDist {y} (Set.Icc (0 : ℝ) (|y| / 2)) :=
      dist_le_subsetSupDist_of_mem isBounded_singleton (hbn.isBounded y) rfl
        ⟨le_rfl, by positivity⟩
    rw [Real.dist_eq, sub_zero] at h0
    linarith
  refine hsup_le.trans (max_le ?_ ?_)
  · exact hleft.trans (mul_le_mul_of_nonneg_left
      (subsetSupDist_self_left_le_multivaluedCiricSupMax
        (fun z : ℝ ↦ Set.Icc (0 : ℝ) (|z| / 2)) x y) (by norm_num))
  · exact hright.trans (mul_le_mul_of_nonneg_left
      (subsetSupDist_self_right_le_multivaluedCiricSupMax
        (fun z : ℝ ↦ Set.Icc (0 : ℝ) (|z| / 2)) x y) (by norm_num))

end Witnesses

end Metric
