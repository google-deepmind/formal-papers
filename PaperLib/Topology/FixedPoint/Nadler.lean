module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Closed-Bounded Hyperspaces, Multivalued Contractions, and Nadler's Fixed-Point Theorem

This module develops the closed-bounded hyperspace $CB(X)$ (`Metric.ClosedBoundeds`) of a
pseudometric space equipped with the Hausdorff pseudometric (and metric when $X$ is a metric
space), its open-thickening infimum characterization of Hausdorff distance, join-semilattice and
closedness properties, isometric embeddings from `TopologicalSpace.NonemptyCompacts` and into
`TopologicalSpace.Closeds`, the classical minimax representation of the Hausdorff distance,
completeness preservation (`Metric.ClosedBoundeds.instCompleteSpace`) and two-way permanence
equivalences (total boundedness, compactness, and properness), Dubé's point-to-set Hausdorff
inequality and approximation lemmas, closed-bounded-valued and compact-valued multivalued mappings,
multivalued fixed points (`Function.IsMultivaluedFixedPt`), multivalued contractions
(`Metric.IsMultivaluedContractionWith`, `Metric.IsMultivaluedContraction`), Nadler's multivalued
fixed-point theorem on nonempty complete metric spaces, and concrete `[Nontrivial]` positive and
negative witnesses on $\mathbb{R}$.

## Main declarations

- `Metric.IsClosedBounded`, `Metric.ClosedBoundeds`, `Metric.ClosedBoundeds.instPseudoMetricSpace`,
  `Metric.ClosedBoundeds.instMetricSpace`, `Metric.ClosedBoundeds.instSemilatticeSup`,
  `Metric.ClosedBoundeds.instInhabited`, `Metric.ClosedBoundeds.instIsEmpty`,
  `Metric.ClosedBoundeds.nonempty_iff`, `Metric.ClosedBoundeds.lipschitz_sup`,
  `Metric.ClosedBoundeds.isClosed_range_singleton`,
  `Metric.ClosedBoundeds.isClosed_range_toCloseds`,
  `TopologicalSpace.NonemptyCompacts.isometry_toClosedBoundeds`,
  `TopologicalSpace.NonemptyBoundedCloseds`, `Metric.ClosedBoundeds.dist_eq_max_sSup_infDist`:
  the closed-bounded hyperspace $CB(X)$ (with backward-compatible alias
  `TopologicalSpace.NonemptyBoundedCloseds`), its Hausdorff metric/pseudometric and semilattice
  structures, closed range properties, canonical embeddings, and minimax distance formula.
- `Metric.isGLB_hausdorffDist_thickening`, `Metric.hausdorffDist_eq_sInf_thickening`,
  `Metric.ClosedBoundeds.edist_eq_iInf_thickening`, `Metric.ClosedBoundeds.isGLB_dist_thickening`,
  `Metric.ClosedBoundeds.dist_eq_sInf_thickening`, `Metric.hausdorffEDist_Icc_Ioo_zero_one`,
  `Metric.hausdorffEDist_univ_singleton_real`: open-thickening infimum characterizations of the
  Hausdorff distance and real-line necessity benchmarks.
- `Metric.ClosedBoundeds.instCompleteSpace`,
  `Metric.ClosedBoundeds.totallyBounded_subsets_of_totallyBounded`,
  `Metric.ClosedBoundeds.totallyBounded_univ_iff`,
  `Metric.ClosedBoundeds.isometryEquivNonemptyCompacts`, `Metric.ClosedBoundeds.instCompactSpace`,
  `Metric.ClosedBoundeds.compactSpace_iff`, `Metric.ClosedBoundeds.instProperSpace`,
  `Metric.ClosedBoundeds.properSpace_iff`, `Metric.ClosedBoundeds.properSpace_real`,
  `Metric.ClosedBoundeds.not_compactSpace_real`: completeness preservation, two-way metric
  permanence equivalences (total boundedness, compactness, properness), and real-line separation
  witnesses.
- `Metric.infDist_eq_sInf_image`, `Metric.IsClosedBounded.infDist_le_hausdorffDist_of_mem`,
  `Metric.ClosedBoundeds.infDist_le_dist_of_mem`,
  `Metric.IsClosedBounded.exists_dist_lt_of_hausdorffDist_lt`,
  `Metric.ClosedBoundeds.exists_dist_lt_of_dist_lt`, `Metric.IsClosedBounded.mem_iff_infDist_zero`,
  `Metric.ClosedBoundeds.mem_iff_infDist_zero`: point-to-set distance identity, Dubé's inequality,
  $\varepsilon$-approximation, and closed-set zero-distance membership.
- `Metric.IsClosedBoundedValued`, `Metric.IsCompactValued`, `Function.IsMultivaluedFixedPt`,
  `Metric.IsMultivaluedContractionWith`, `ContractingWith.isMultivaluedContractionWith_singleton`,
  `Metric.IsMultivaluedContraction`, `ContractingWith.isMultivaluedContraction_singleton`:
  multivalued regularity predicates, fixed points, contractions, and single-valued Banach bridges.
- `Metric.IsMultivaluedContractionWith.exists_fixedPt`,
  `Metric.IsMultivaluedContraction.exists_fixedPt`: Nadler's fixed-point theorem on nonempty
  complete metric spaces and `[Nontrivial]` witnesses on $\mathbb{R}$.

## References

- E. Michael, *Topologies on spaces of subsets*, Trans. Amer. Math. Soc. 71 (1951), 152–182,
  DOI `10.1090/s0002-9947-1951-0042109-4`.
- S. B. Nadler, Jr., *Multi-valued contraction mappings*, Pacific J. Math. 30 (1969), 475–488,
  DOI `10.2140/pjm.1969.30.475`.
- G. Beer, *Topologies on Closed and Closed Convex Sets*, Springer (1993),
  DOI `10.1007/978-94-015-8149-3`.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics 33, Amer. Math. Soc. (2001), DOI `10.1090/gsm/033`.
- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press
  (1990), DOI `10.1017/cbo9780511526152`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer (2003),
  DOI `10.1007/978-0-387-21593-8`.
-/

public section

open Bornology Filter Set
open scoped NNReal Topology

/-! ### Closed-Bounded Sets and Hyperspace $CB(X)$ -/

namespace Metric

section IsClosedBounded

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $s \subseteq X$ of a pseudometric space is *closed-bounded* if it is nonempty,
closed, and bounded. -/
@[expose] def IsClosedBounded (s : Set X) : Prop :=
  s.Nonempty ∧ IsClosed s ∧ Bornology.IsBounded s

/-- Definitional unfolding of `Metric.IsClosedBounded`. -/
lemma isClosedBounded_def (s : Set X) :
    IsClosedBounded s = (s.Nonempty ∧ IsClosed s ∧ Bornology.IsBounded s) := rfl

/-- Unfolding characterization of `Metric.IsClosedBounded`. -/
@[grind =]
lemma isClosedBounded_iff {s : Set X} :
    IsClosedBounded s ↔ s.Nonempty ∧ IsClosed s ∧ Bornology.IsBounded s := Iff.rfl

/-- Every closed-bounded set is nonempty. -/
lemma IsClosedBounded.nonempty {s : Set X} (hs : IsClosedBounded s) : s.Nonempty := hs.1

/-- Every closed-bounded set is closed. -/
lemma IsClosedBounded.isClosed {s : Set X} (hs : IsClosedBounded s) : IsClosed s := hs.2.1

/-- Every closed-bounded set is bounded. -/
lemma IsClosedBounded.isBounded {s : Set X} (hs : IsClosedBounded s) :
    Bornology.IsBounded s := hs.2.2

/-- Two closed-bounded sets in a pseudometric space have finite Hausdorff extended distance. -/
theorem IsClosedBounded.hausdorffEDist_ne_top {s t : Set X} (hs : IsClosedBounded s)
    (ht : IsClosedBounded t) : hausdorffEDist s t ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded hs.nonempty ht.nonempty hs.isBounded ht.isBounded

/-- Every singleton in a $T_1$ pseudometric space is closed-bounded. -/
@[simp]
theorem isClosedBounded_singleton [T1Space X] (x : X) : IsClosedBounded ({x} : Set X) :=
  ⟨singleton_nonempty x, isClosed_singleton, isBounded_singleton⟩

/-- A closed ball of nonnegative radius $r \ge 0$ in a pseudometric space is closed-bounded. -/
theorem isClosedBounded_closedBall {x : X} {r : ℝ} (hr : 0 ≤ r) :
    IsClosedBounded (closedBall x r) :=
  ⟨nonempty_closedBall.mpr hr, isClosed_closedBall, isBounded_closedBall⟩

/-- A closed ball in a pseudometric space is closed-bounded if and only if its radius is
nonnegative. -/
@[simp]
theorem isClosedBounded_closedBall_iff {x : X} {r : ℝ} :
    IsClosedBounded (closedBall x r) ↔ 0 ≤ r :=
  ⟨fun h ↦ nonempty_closedBall.mp h.nonempty, isClosedBounded_closedBall⟩

/-- Every nonempty compact subset of a Hausdorff pseudometric space is closed-bounded. -/
theorem _root_.IsCompact.isClosedBounded [T2Space X] {s : Set X} (hs : IsCompact s)
    (hne : s.Nonempty) : IsClosedBounded s := ⟨hne, hs.isClosed, hs.isBounded⟩

end IsClosedBounded

section ThickeningInfimum

variable {X : Type*} [PseudoMetricSpace X]

private lemma subset_thickening_hausdorffDist_add {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) (hfin : hausdorffEDist A B ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    0 < hausdorffDist A B + ε ∧
      A ⊆ thickening (hausdorffDist A B + ε) B ∧
      B ⊆ thickening (hausdorffDist A B + ε) A := by
  have hfin' : hausdorffEDist B A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  refine ⟨add_pos_of_nonneg_of_pos hausdorffDist_nonneg hε, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [mem_thickening_iff_infDist_lt hB]
    exact (infDist_le_hausdorffDist_of_mem ha hfin).trans_lt (lt_add_of_pos_right _ hε)
  · rw [mem_thickening_iff_infDist_lt hA]
    have hbd : infDist b A ≤ hausdorffDist A B := by
      simpa only [hausdorffDist_comm] using infDist_le_hausdorffDist_of_mem hb hfin'
    exact hbd.trans_lt (lt_add_of_pos_right _ hε)

/-- For nonempty bounded subsets `A` and `B` of a pseudometric space, `Metric.hausdorffDist A B` is
the greatest lower bound of the set of positive radii `r > 0` whose open thickenings mutually
contain `A` and `B`. -/
theorem isGLB_hausdorffDist_thickening {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) :
    IsGLB {r : ℝ | 0 < r ∧ A ⊆ thickening r B ∧ B ⊆ thickening r A} (hausdorffDist A B) := by
  have hfin : hausdorffEDist A B ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hAb hBb
  refine ⟨fun r ⟨hr, hAB, hBA⟩ ↦ ?_, fun c hc ↦ ?_⟩
  · refine hausdorffDist_le_of_infDist hr.le (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · exact ((mem_thickening_iff_infDist_lt hB).mp (hAB ha)).le
    · exact ((mem_thickening_iff_infDist_lt hA).mp (hBA hb)).le
  · exact le_of_forall_pos_le_add fun ε hε ↦
      hc (subset_thickening_hausdorffDist_add hA hB hfin hε)

/-- For nonempty bounded subsets `A` and `B` of a pseudometric space, the real-valued Hausdorff
distance equals the infimum of all positive radii `r > 0` such that `A ⊆ Metric.thickening r B`
and `B ⊆ Metric.thickening r A`. -/
theorem hausdorffDist_eq_sInf_thickening {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) :
    hausdorffDist A B =
      sInf {r : ℝ | 0 < r ∧ A ⊆ thickening r B ∧ B ⊆ thickening r A} :=
  (isGLB_hausdorffDist_thickening hA hB hAb hBb).sInf_eq.symm

end ThickeningInfimum

/-- The hyperspace $CB(X)$ of nonempty closed bounded subsets of a pseudometric space $X$. -/
@[ext]
structure ClosedBoundeds (X : Type*) [PseudoMetricSpace X] where
  /-- The underlying subset of $X$. -/
  carrier : Set X
  /-- The carrier is nonempty, closed, and bounded. -/
  isClosedBounded' : IsClosedBounded carrier

namespace ClosedBoundeds

section Basic

variable {X : Type*} [PseudoMetricSpace X]

/-- `ClosedBoundeds X` embeds into `Set X` via its underlying carrier. -/
instance instSetLike : SetLike (ClosedBoundeds X) X where
  coe := carrier
  coe_injective s t h := by cases s; cases t; congr

/-- Subset inclusion induces a partial order on `ClosedBoundeds X`. -/
instance instPartialOrder : PartialOrder (ClosedBoundeds X) :=
  .ofSetLike (ClosedBoundeds X)

/-- Coercing a constructed `ClosedBoundeds X` recovers its underlying carrier set. -/
@[simp, norm_cast]
lemma coe_mk (s : Set X) (hs : IsClosedBounded s) :
    ((mk s hs : ClosedBoundeds X) : Set X) = s := rfl

/-- Membership in a constructed `ClosedBoundeds X`. -/
@[simp, grind =]
lemma mem_mk {s : Set X} {hs : IsClosedBounded s} {x : X} : x ∈ mk s hs ↔ x ∈ s := Iff.rfl

@[simp, grind =]
lemma carrier_eq_coe (s : ClosedBoundeds X) : s.carrier = (s : Set X) := rfl

/-- Membership in the coerced carrier equals membership in `ClosedBoundeds X`. -/
lemma mem_coe {s : ClosedBoundeds X} {x : X} : x ∈ (s : Set X) ↔ x ∈ s := Iff.rfl

/-- Coercion from `ClosedBoundeds X` to `Set X` is injective. -/
lemma coe_injective : Function.Injective ((↑) : ClosedBoundeds X → Set X) := SetLike.coe_injective

/-- The underlying set of a member of `ClosedBoundeds X` is closed-bounded. -/
lemma isClosedBounded (s : ClosedBoundeds X) : IsClosedBounded (s : Set X) := s.isClosedBounded'

/-- Every member of `ClosedBoundeds X` is nonempty. -/
lemma nonempty (s : ClosedBoundeds X) : (s : Set X).Nonempty := s.isClosedBounded'.nonempty

/-- Every member of `ClosedBoundeds X` is closed. -/
lemma isClosed (s : ClosedBoundeds X) : IsClosed (s : Set X) := s.isClosedBounded'.isClosed

/-- Every member of `ClosedBoundeds X` is bounded. -/
lemma isBounded (s : ClosedBoundeds X) : Bornology.IsBounded (s : Set X) :=
  s.isClosedBounded'.isBounded

/-- Any two elements of `ClosedBoundeds X` have finite Hausdorff extended distance. -/
theorem hausdorffEDist_ne_top (s t : ClosedBoundeds X) : hausdorffEDist (s : Set X) t ≠ ⊤ :=
  s.isClosedBounded.hausdorffEDist_ne_top t.isClosedBounded

/-- The singleton closed-bounded set $\{x\}$ in a $T_1$ pseudometric space. -/
@[expose] def singleton [T1Space X] (x : X) : ClosedBoundeds X :=
  ⟨{x}, isClosedBounded_singleton x⟩

/-- Definitional unfolding of `ClosedBoundeds.singleton`. -/
lemma singleton_def [T1Space X] (x : X) :
    singleton x = ⟨{x}, isClosedBounded_singleton x⟩ := rfl

@[simp, grind =]
lemma coe_singleton [T1Space X] (x : X) : ((singleton x : ClosedBoundeds X) : Set X) = {x} := rfl

@[simp, grind =]
lemma mem_singleton [T1Space X] {x y : X} : x ∈ singleton y ↔ x = y := Iff.rfl

/-- The singleton map into `ClosedBoundeds X` is injective. -/
lemma singleton_injective [T1Space X] : Function.Injective (singleton (X := X)) :=
  fun _ _ h ↦ Set.singleton_injective (congrArg (SetLike.coe : ClosedBoundeds X → Set X) h)

@[simp]
lemma singleton_inj [T1Space X] {x y : X} : singleton x = singleton y ↔ x = y :=
  singleton_injective.eq_iff

/-- Singleton notation `{x}` on `ClosedBoundeds X` in a $T_1$ pseudometric space. -/
instance instSingleton [T1Space X] : Singleton X (ClosedBoundeds X) where
  singleton := ClosedBoundeds.singleton

@[simp]
lemma singleton_eq [T1Space X] (x : X) : ({x} : ClosedBoundeds X) = singleton x := rfl

/-- Binary union on `ClosedBoundeds X`. -/
instance instMax : Max (ClosedBoundeds X) where
  max A B :=
    ⟨(A : Set X) ∪ B,
      ⟨A.nonempty.mono subset_union_left, A.isClosed.union B.isClosed,
        A.isBounded.union B.isBounded⟩⟩

/-- Join-semilattice structure on `ClosedBoundeds X` induced by binary set union. -/
instance instSemilatticeSup : SemilatticeSup (ClosedBoundeds X) :=
  SetLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

/-- Coercion of `A ⊔ B` in `ClosedBoundeds X` equals the union `(A : Set X) ∪ B`. -/
@[simp, grind =]
theorem coe_sup (A B : ClosedBoundeds X) :
    ((A ⊔ B : ClosedBoundeds X) : Set X) = (A : Set X) ∪ (B : Set X) := rfl

/-- Membership characterization for the join `A ⊔ B` in `ClosedBoundeds X`. -/
@[simp, grind =]
theorem mem_sup {A B : ClosedBoundeds X} {x : X} : x ∈ A ⊔ B ↔ x ∈ A ∨ x ∈ B := Iff.rfl

/-- When $X$ is inhabited, `ClosedBoundeds X` is inhabited by `closedBall default 0`. -/
instance instInhabited [Inhabited X] : Inhabited (ClosedBoundeds X) :=
  ⟨⟨closedBall default 0, isClosedBounded_closedBall le_rfl⟩⟩

/-- When $X$ is nonempty, `ClosedBoundeds X` is nonempty. -/
@[expose] instance instNonempty [Nonempty X] : Nonempty (ClosedBoundeds X) :=
  ⟨⟨closedBall (Classical.arbitrary X) 0, isClosedBounded_closedBall le_rfl⟩⟩

/-- When $X$ is empty, `ClosedBoundeds X` is empty. -/
@[expose] instance instIsEmpty [IsEmpty X] : IsEmpty (ClosedBoundeds X) :=
  ⟨fun A ↦ isEmptyElim A.nonempty.some⟩

/-- A pseudometric space $X$ has nonempty closed-bounded hyperspace if and only if $X$ is
nonempty. -/
theorem nonempty_iff : Nonempty (ClosedBoundeds X) ↔ Nonempty X :=
  ⟨fun ⟨A⟩ ↦ A.nonempty.to_type, fun _ ↦ inferInstance⟩

/-- When $X$ is nontrivial and $T_1$, `ClosedBoundeds X` is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial X] [T1Space X] : Nontrivial (ClosedBoundeds X) :=
  singleton_injective.nontrivial

/-- Reinterpret a closed-bounded set as an element of `TopologicalSpace.Closeds X`. -/
@[expose] def toCloseds (s : ClosedBoundeds X) : TopologicalSpace.Closeds X := ⟨s, s.isClosed⟩

/-- Definitional unfolding of `ClosedBoundeds.toCloseds`. -/
lemma toCloseds_def (s : ClosedBoundeds X) : s.toCloseds = ⟨s, s.isClosed⟩ := rfl

@[simp]
lemma coe_toCloseds (s : ClosedBoundeds X) : (s.toCloseds : Set X) = s := rfl

@[simp]
lemma mem_toCloseds {s : ClosedBoundeds X} {x : X} : x ∈ s.toCloseds ↔ x ∈ s := Iff.rfl

/-- `ClosedBoundeds.toCloseds` is injective. -/
lemma toCloseds_injective : Function.Injective (toCloseds (X := X)) :=
  fun _ _ h ↦ coe_injective (congrArg (SetLike.coe : TopologicalSpace.Closeds X → Set X) h)

/-- Coercing `singleton x` to `TopologicalSpace.Closeds X` yields `{x}`. -/
@[simp, grind =]
lemma toCloseds_singleton [T1Space X] (x : X) : (singleton x).toCloseds = {x} := rfl

/-- The Hausdorff distance induces a pseudometric space structure on `ClosedBoundeds X`. -/
noncomputable instance instPseudoMetricSpace :
    PseudoMetricSpace (ClosedBoundeds X) where
  dist s t := hausdorffDist (s : Set X) t
  dist_self _ := hausdorffDist_self_zero
  dist_comm _ _ := hausdorffDist_comm
  dist_triangle s t _ := hausdorffDist_triangle (s.hausdorffEDist_ne_top t)
  edist s t := hausdorffEDist (s : Set X) t
  edist_dist s t := by rw [hausdorffDist, ENNReal.ofReal_toReal (s.hausdorffEDist_ne_top t)]

/-- The distance on `ClosedBoundeds X` equals the Hausdorff distance of the carriers. -/
theorem dist_eq {s t : ClosedBoundeds X} : dist s t = hausdorffDist (s : Set X) t := rfl

/-- The extended distance on `ClosedBoundeds X` equals the Hausdorff extended distance of the
carriers. -/
theorem edist_eq {s t : ClosedBoundeds X} : edist s t = hausdorffEDist (s : Set X) t := rfl

/-- The distance between singleton sets in `ClosedBoundeds X` equals the point distance in $X$. -/
@[simp]
theorem dist_singleton [T1Space X] (x y : X) :
    dist (singleton x) (singleton y) = dist x y := by
  rw [dist_eq, coe_singleton, coe_singleton, hausdorffDist_singleton]

/-- The singleton embedding into `ClosedBoundeds X` is an isometry. -/
theorem isometry_singleton [T1Space X] : Isometry (singleton (X := X)) :=
  fun _ _ ↦ hausdorffEDist_singleton

private lemma toReal_iSup₂_infEDist_eq_sSup {s t : Set X} (hs : s.Nonempty) (ht : t.Nonempty)
    (hfin : ⨆ x ∈ s, infEDist x t ≠ ⊤) :
    (⨆ x ∈ s, infEDist x t).toReal = sSup ((fun x ↦ infDist x t) '' s) := by
  set S : Set ℝ := (fun x ↦ infDist x t) '' s
  have hSne : S.Nonempty := hs.image _
  have hle_top : ∀ x ∈ s, infEDist x t ≤ ⨆ y ∈ s, infEDist y t :=
    fun x hx ↦ le_iSup₂ (f := fun y _ ↦ infEDist y t) x hx
  have hbdd : BddAbove S := by
    refine ⟨(⨆ y ∈ s, infEDist y t).toReal, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ENNReal.toReal_mono hfin (hle_top x hx)
  have hle : sSup S ≤ (⨆ x ∈ s, infEDist x t).toReal :=
    csSup_le hSne fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ ENNReal.toReal_mono hfin (hle_top x hx)
  have hS_nonneg : 0 ≤ sSup S := by
    rcases hs with ⟨x₀, hx₀⟩
    exact infDist_nonneg.trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  have hge : (⨆ x ∈ s, infEDist x t).toReal ≤ sSup S := by
    refine ENNReal.toReal_le_of_le_ofReal hS_nonneg (iSup₂_le fun x hx ↦ ?_)
    have hmem : infDist x t ≤ sSup S := le_csSup hbdd ⟨x, hx, rfl⟩
    rw [← ENNReal.ofReal_toReal (infEDist_ne_top ht)]
    exact ENNReal.ofReal_le_ofReal hmem
  exact le_antisymm hge hle

/-- Minimax representation of the Hausdorff distance on `ClosedBoundeds X`:
$H(A, B) = \max\bigl\{\sup_{x \in A} D(x, B),\; \sup_{y \in B} D(y, A)\bigr\}$. -/
theorem dist_eq_max_sSup_infDist (s t : ClosedBoundeds X) :
    dist s t =
      max (sSup ((fun x ↦ infDist x (t : Set X)) '' (s : Set X)))
          (sSup ((fun y ↦ infDist y (s : Set X)) '' (t : Set X))) := by
  have hfin := s.hausdorffEDist_ne_top t
  rw [dist_eq, hausdorffDist, hausdorffEDist_def] at *
  have hfin1 : ⨆ x ∈ (s : Set X), infEDist x t ≠ ⊤ := ne_top_of_le_ne_top hfin le_sup_left
  have hfin2 : ⨆ y ∈ (t : Set X), infEDist y s ≠ ⊤ := ne_top_of_le_ne_top hfin le_sup_right
  rw [ENNReal.toReal_max hfin1 hfin2,
    toReal_iSup₂_infEDist_eq_sSup s.nonempty t.nonempty hfin1,
    toReal_iSup₂_infEDist_eq_sSup t.nonempty s.nonempty hfin2]

/-- The extended distance on `ClosedBoundeds X` equals the infimum of `ENNReal.ofReal r` over
positive radii `r > 0` whose open thickenings mutually contain `A` and `B`. -/
theorem edist_eq_iInf_thickening (A B : ClosedBoundeds X) :
    edist A B =
      ⨅ (r : ℝ) (_ : 0 < r)
        (_ : (A : Set X) ⊆ Metric.thickening r B ∧ (B : Set X) ⊆ Metric.thickening r A),
        ENNReal.ofReal r := by
  rw [edist_eq]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun r ↦ le_iInf fun _ ↦ le_iInf fun hsub ↦ ?_
    refine hausdorffEDist_le_of_infEDist (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · exact (mem_thickening_iff_infEDist_lt.mp (hsub.1 ha)).le
    · exact (mem_thickening_iff_infEDist_lt.mp (hsub.2 hb)).le
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    have hfin : hausdorffEDist (A : Set X) B ≠ ⊤ := A.hausdorffEDist_ne_top B
    obtain ⟨hr, hAB, hBA⟩ :=
      subset_thickening_hausdorffDist_add A.nonempty B.nonempty hfin hε'
    calc
      (⨅ (r : ℝ) (_ : 0 < r)
          (_ : (A : Set X) ⊆ thickening r B ∧ (B : Set X) ⊆ thickening r A),
          ENNReal.ofReal r) ≤ ENNReal.ofReal (hausdorffDist (A : Set X) B + (ε : ℝ)) :=
        iInf_le_of_le (hausdorffDist (A : Set X) B + (ε : ℝ)) <|
          iInf_le_of_le hr <| iInf_le _ ⟨hAB, hBA⟩
      _ = ENNReal.ofReal (hausdorffDist (A : Set X) B) + ENNReal.ofReal (ε : ℝ) :=
        ENNReal.ofReal_add hausdorffDist_nonneg hε'.le
      _ = hausdorffEDist (A : Set X) B + ε := by
        rw [hausdorffDist, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_coe_nnreal]

/-- For `A, B : ClosedBoundeds X`, `dist A B` is the greatest lower bound of positive radii `r > 0`
whose open thickenings mutually contain `A` and `B`. -/
theorem isGLB_dist_thickening (A B : ClosedBoundeds X) :
    IsGLB {r : ℝ | 0 < r ∧ (A : Set X) ⊆ thickening r B ∧ (B : Set X) ⊆ thickening r A}
      (dist A B) :=
  isGLB_hausdorffDist_thickening A.nonempty B.nonempty A.isBounded B.isBounded

/-- For `A, B : ClosedBoundeds X`, `dist A B` equals the infimum of positive radii `r > 0` whose
open thickenings mutually contain `A` and `B`. -/
theorem dist_eq_sInf_thickening (A B : ClosedBoundeds X) :
    dist A B =
      sInf {r : ℝ | 0 < r ∧ (A : Set X) ⊆ thickening r B ∧ (B : Set X) ⊆ thickening r A} :=
  hausdorffDist_eq_sInf_thickening A.nonempty B.nonempty A.isBounded B.isBounded

/-- Binary union on `ClosedBoundeds X` is `1`-Lipschitz. -/
theorem lipschitz_sup :
    LipschitzWith 1 (fun p : ClosedBoundeds X × ClosedBoundeds X ↦ p.1 ⊔ p.2) :=
  .of_edist_le fun p q ↦ by
    rw [edist_eq, coe_sup, coe_sup, Prod.edist_eq, edist_eq, edist_eq]
    exact hausdorffEDist_union_le

end Basic

section MetricHyperspace

variable {X : Type*} [MetricSpace X]

/-- When $X$ is a metric space, the Hausdorff distance defines a metric space structure on
`ClosedBoundeds X`. -/
noncomputable instance instMetricSpace : MetricSpace (ClosedBoundeds X) where
  __ := instPseudoMetricSpace
  eq_of_dist_eq_zero {s t} h := ClosedBoundeds.ext <|
    (s.isClosed.hausdorffDist_zero_iff_eq t.isClosed (s.hausdorffEDist_ne_top t)).1 h

/-- In a metric space, `ClosedBoundeds.toCloseds` is an isometry into
`TopologicalSpace.Closeds X`. -/
theorem isometry_toCloseds : Isometry (toCloseds (X := X)) := fun _ _ ↦ rfl

/-- The range of `singleton : X → ClosedBoundeds X` is closed in `ClosedBoundeds X`. -/
theorem isClosed_range_singleton : IsClosed (Set.range (singleton (X := X))) := by
  have hpre :
      Set.range (singleton (X := X)) =
        toCloseds ⁻¹' Set.range ({·} : X → TopologicalSpace.Closeds X) := by
    ext A
    simp only [Set.mem_range, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, SetLike.coe_injective ?_⟩
      simpa only [coe_singleton, coe_toCloseds, TopologicalSpace.Closeds.coe_singleton] using
        congrArg SetLike.coe hx
  rw [hpre]
  exact TopologicalSpace.Closeds.isClosedEmbedding_singleton.isClosed_range.preimage
    isometry_toCloseds.continuous

/-- The image of `toCloseds` is closed in `TopologicalSpace.Closeds X` with respect to the
Hausdorff extended metric. -/
theorem isClosed_range_toCloseds : IsClosed (Set.range (toCloseds (X := X))) := by
  rw [← closure_subset_iff_isClosed]
  intro C hC
  obtain ⟨D, ⟨A, rfl⟩, hCD⟩ := (EMetric.mem_closure_iff.mp hC) 1 zero_lt_one
  rw [TopologicalSpace.Closeds.edist_eq, coe_toCloseds] at hCD
  have hfin : hausdorffEDist (A : Set X) (C : Set X) ≠ ⊤ := by
    rw [hausdorffEDist_comm]
    exact (hCD.trans_le le_top).ne
  have hne : (C : Set X).Nonempty := nonempty_of_hausdorffEDist_ne_top A.nonempty hfin
  have hsub : (C : Set X) ⊆ thickening 1 (A : Set X) := by
    intro x hx
    rw [mem_thickening_iff_exists_edist_lt, ENNReal.ofReal_one]
    exact exists_edist_lt_of_hausdorffEDist_lt hx hCD
  have hbdd : Bornology.IsBounded (C : Set X) := A.isBounded.thickening.subset hsub
  exact ⟨⟨C, hne, C.isClosed, hbdd⟩, rfl⟩

end MetricHyperspace

end ClosedBoundeds

end Metric

namespace TopologicalSpace

namespace NonemptyCompacts

/-- Reinterpret a nonempty compact subset of a Hausdorff pseudometric space as a member of
`Metric.ClosedBoundeds`. -/
@[expose] def toClosedBoundeds {X : Type*} [PseudoMetricSpace X] [T2Space X]
    (K : NonemptyCompacts X) : Metric.ClosedBoundeds X :=
  ⟨K, K.isCompact.isClosedBounded K.nonempty⟩

/-- Definitional unfolding of `NonemptyCompacts.toClosedBoundeds`. -/
lemma toClosedBoundeds_def {X : Type*} [PseudoMetricSpace X] [T2Space X]
    (K : NonemptyCompacts X) :
    K.toClosedBoundeds = ⟨K, K.isCompact.isClosedBounded K.nonempty⟩ := rfl

@[simp]
lemma coe_toClosedBoundeds {X : Type*} [PseudoMetricSpace X] [T2Space X]
    (K : NonemptyCompacts X) : (K.toClosedBoundeds : Set X) = K := rfl

@[simp]
lemma mem_toClosedBoundeds {X : Type*} [PseudoMetricSpace X] [T2Space X]
    {K : NonemptyCompacts X} {x : X} : x ∈ K.toClosedBoundeds ↔ x ∈ K := Iff.rfl

/-- `NonemptyCompacts.toClosedBoundeds` is injective. -/
lemma toClosedBoundeds_injective {X : Type*} [PseudoMetricSpace X] [T2Space X] :
    Function.Injective (toClosedBoundeds (X := X)) :=
  fun _ _ h ↦ NonemptyCompacts.ext <|
    congrArg (SetLike.coe : Metric.ClosedBoundeds X → Set X) h

/-- On a metric space, the canonical inclusion $K(X) \hookrightarrow CB(X)$ is an isometry. -/
theorem isometry_toClosedBoundeds {X : Type*} [MetricSpace X] :
    Isometry (toClosedBoundeds (X := X)) := fun _ _ ↦ rfl

end NonemptyCompacts

/-- Backward-compatible type alias for `Metric.ClosedBoundeds`. -/
abbrev NonemptyBoundedCloseds (X : Type*) [PseudoMetricSpace X] : Type _ :=
  Metric.ClosedBoundeds X

end TopologicalSpace

/-! ### Permanence Equivalences on `Metric.ClosedBoundeds` -/

namespace Metric.ClosedBoundeds

section Permanence

variable {X : Type*} [MetricSpace X]

/-- If `X` is a complete metric space, then `ClosedBoundeds X` is complete under the Hausdorff
metric. -/
@[expose] instance instCompleteSpace [CompleteSpace X] : CompleteSpace (ClosedBoundeds X) :=
  isometry_toCloseds.isUniformEmbedding.completeSpace isClosed_range_toCloseds.isComplete

/-- For any totally bounded subset `t ⊆ X`, the family of nonempty closed bounded subsets
contained in `t` is totally bounded in `ClosedBoundeds X`. -/
theorem totallyBounded_subsets_of_totallyBounded {t : Set X} (ht : TotallyBounded t) :
    TotallyBounded {A : ClosedBoundeds X | (A : Set X) ⊆ t} :=
  totallyBounded_preimage isometry_toCloseds.isUniformInducing
    (TopologicalSpace.Closeds.totallyBounded_subsets_of_totallyBounded ht)

/-- `ClosedBoundeds X` is totally bounded if and only if `X` is totally bounded. -/
theorem totallyBounded_univ_iff :
    TotallyBounded (Set.univ : Set (ClosedBoundeds X)) ↔ TotallyBounded (Set.univ : Set X) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Set.preimage_univ] using
      totallyBounded_preimage isometry_singleton.isUniformInducing h
  · simpa only [Set.subset_univ, Set.ofPred_true] using
      totallyBounded_subsets_of_totallyBounded h

/-- When `X` is compact, `ClosedBoundeds X` is isometrically equivalent to
`TopologicalSpace.NonemptyCompacts X` by preserving the underlying subset. -/
@[expose] def isometryEquivNonemptyCompacts [CompactSpace X] :
    ClosedBoundeds X ≃ᵢ TopologicalSpace.NonemptyCompacts X where
  toFun A := ⟨⟨A, A.isClosed.isCompact⟩, A.nonempty⟩
  invFun := TopologicalSpace.NonemptyCompacts.toClosedBoundeds
  left_inv A := by ext; rfl
  right_inv K := by ext; rfl
  isometry_toFun A B := by
    rw [← TopologicalSpace.NonemptyCompacts.isometry_toCloseds.edist_eq,
      TopologicalSpace.Closeds.edist_eq, edist_eq]
    rfl

@[simp, grind =]
theorem coe_isometryEquivNonemptyCompacts [CompactSpace X] (A : ClosedBoundeds X) :
    ((isometryEquivNonemptyCompacts A : TopologicalSpace.NonemptyCompacts X) : Set X) = A :=
  rfl

@[simp, grind =]
theorem isometryEquivNonemptyCompacts_symm_apply [CompactSpace X]
    (K : TopologicalSpace.NonemptyCompacts X) :
    (isometryEquivNonemptyCompacts (X := X)).symm K = K.toClosedBoundeds :=
  rfl

/-- `ClosedBoundeds X` is compact if and only if `X` is compact (Blaschke's theorem). -/
theorem compactSpace_iff : CompactSpace (ClosedBoundeds X) ↔ CompactSpace X := by
  have hcomp : CompleteSpace (ClosedBoundeds X) ↔ CompleteSpace X :=
    ⟨fun _ ↦ isometry_singleton.isUniformEmbedding.completeSpace
      isClosed_range_singleton.isComplete, fun _ ↦ inferInstance⟩
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete,
    ← completeSpace_iff_isComplete_univ,
    ← isCompact_univ_iff (X := X),
    isCompact_iff_totallyBounded_isComplete, ← completeSpace_iff_isComplete_univ,
    totallyBounded_univ_iff, hcomp]

/-- If `X` is a compact metric space, then `ClosedBoundeds X` is compact. -/
@[expose] instance instCompactSpace [CompactSpace X] : CompactSpace (ClosedBoundeds X) :=
  compactSpace_iff.mpr ‹CompactSpace X›

/-- If `X` is a proper metric space, then `ClosedBoundeds X` is a proper metric space
(Blaschke compactness of closed Hausdorff balls). -/
@[expose] instance instProperSpace [ProperSpace X] : ProperSpace (ClosedBoundeds X) := by
  refine .of_isCompact_closedBall_of_le 0 fun A r _ ↦ ?_
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, Metric.isClosed_closedBall.isComplete⟩
  let K : Set X := cthickening (r + 1) (A : Set X)
  have hK : IsCompact K :=
    isCompact_of_isClosed_isBounded isClosed_cthickening A.isBounded.cthickening
  refine (totallyBounded_subsets_of_totallyBounded hK.totallyBounded).subset ?_
  intro B hB x hx
  have hlt : hausdorffDist (B : Set X) (A : Set X) < r + 1 := by
    rw [← dist_eq]
    exact (Metric.mem_closedBall.mp hB).trans_lt (lt_add_one r)
  obtain ⟨y, hy, hxy⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hx hlt (hausdorffEDist_ne_top B A)
  exact mem_cthickening_of_dist_le x y (r + 1) (A : Set X) hy hxy.le

/-- `ClosedBoundeds X` is proper (boundedly compact) if and only if `X` is proper. -/
theorem properSpace_iff : ProperSpace (ClosedBoundeds X) ↔ ProperSpace X := by
  refine ⟨fun hP ↦ ⟨fun x r ↦ ?_⟩, fun _ ↦ inferInstance⟩
  rw [isometry_singleton.isEmbedding.isCompact_iff]
  have himg :
      singleton '' Metric.closedBall x r =
        Metric.closedBall (singleton x) r ∩ Set.range (singleton (X := X)) := by
    ext B
    simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_inter_iff, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by rwa [isometry_singleton.dist_eq], y, rfl⟩
    · rintro ⟨hB, y, rfl⟩
      exact ⟨y, by rwa [isometry_singleton.dist_eq] at hB, rfl⟩
  rw [himg]
  exact (hP.isCompact_closedBall (singleton x) r).inter_right isClosed_range_singleton

/-- The hyperspace `ClosedBoundeds ℝ` of the real line is proper by typeclass synthesis. -/
theorem properSpace_real : ProperSpace (ClosedBoundeds ℝ) := inferInstance

/-- The hyperspace `ClosedBoundeds ℝ` is not compact, separating `ProperSpace` from
`CompactSpace` on `ClosedBoundeds`. -/
theorem not_compactSpace_real : ¬ CompactSpace (ClosedBoundeds ℝ) := by
  rw [compactSpace_iff]
  exact not_compactSpace_iff.mpr inferInstance

end Permanence

end Metric.ClosedBoundeds

/-! ### Point-to-Set Distance and Dubé's Hausdorff Lemmas -/

namespace Metric

section DubeLemmas

variable {X : Type*} [PseudoMetricSpace X]

/-- Point-to-set distance identity $D(x, B) = \inf \{d(x, y) : y \in B\}$ for any nonempty set
$B \subseteq X$. -/
theorem infDist_eq_sInf_image {x : X} {s : Set X} (hs : s.Nonempty) :
    infDist x s = sInf ((dist x ·) '' s) :=
  (isGLB_infDist hs).sInf_eq.symm

/-- Dubé's inequality: for closed-bounded sets $A, B \subseteq X$ and any $a \in A$, the
point-to-set distance satisfies $D(a, B) \le H(A, B)$. -/
theorem IsClosedBounded.infDist_le_hausdorffDist_of_mem {s t : Set X} (hs : IsClosedBounded s)
    (ht : IsClosedBounded t) {x : X} (hx : x ∈ s) : infDist x t ≤ hausdorffDist s t :=
  Metric.infDist_le_hausdorffDist_of_mem hx (hs.hausdorffEDist_ne_top ht)

/-- Dubé's inequality on `ClosedBoundeds X`: for $A, B \in CB(X)$ and $a \in A$,
$D(a, B) \le d(A, B)$. -/
theorem ClosedBoundeds.infDist_le_dist_of_mem {s t : ClosedBoundeds X} {x : X} (hx : x ∈ s) :
    infDist x (t : Set X) ≤ dist s t :=
  s.isClosedBounded.infDist_le_hausdorffDist_of_mem t.isClosedBounded hx

/-- If $A, B \subseteq X$ are closed-bounded with $H(A, B) < r$, every $x \in A$ admits $y \in B$
with $d(x, y) < r$. -/
theorem IsClosedBounded.exists_dist_lt_of_hausdorffDist_lt {s t : Set X} (hs : IsClosedBounded s)
    (ht : IsClosedBounded t) {x : X} {r : ℝ} (hx : x ∈ s) (H : hausdorffDist s t < r) :
    ∃ y ∈ t, dist x y < r :=
  Metric.exists_dist_lt_of_hausdorffDist_lt hx H (hs.hausdorffEDist_ne_top ht)

/-- For $A, B \in CB(X)$ with $d(A, B) < r$, every $x \in A$ admits $y \in B$ with $d(x, y) < r$. -/
theorem ClosedBoundeds.exists_dist_lt_of_dist_lt {s t : ClosedBoundeds X} {x : X} {r : ℝ}
    (hx : x ∈ s) (H : dist s t < r) : ∃ y ∈ t, dist x y < r :=
  s.isClosedBounded.exists_dist_lt_of_hausdorffDist_lt t.isClosedBounded hx H

/-- For a closed-bounded set $s \subseteq X$, $x \in s$ if and only if $D(x, s) = 0$. -/
theorem IsClosedBounded.mem_iff_infDist_zero {s : Set X} (hs : IsClosedBounded s) {x : X} :
    x ∈ s ↔ infDist x s = 0 := hs.isClosed.mem_iff_infDist_zero hs.nonempty

/-- For $s \in CB(X)$, $x \in s$ if and only if $D(x, s) = 0$. -/
theorem ClosedBoundeds.mem_iff_infDist_zero (s : ClosedBoundeds X) {x : X} :
    x ∈ s ↔ infDist x (s : Set X) = 0 := s.isClosedBounded.mem_iff_infDist_zero

end DubeLemmas

end Metric

/-! ### Multivalued Valuedness, Contractions, and Fixed Points -/

namespace Function

variable {X : Type*}

/-- A point $x \in X$ is a *fixed point* of a multivalued mapping $T : X \to \mathcal{P}(X)$ if
$x \in T(x)$. -/
@[expose] def IsMultivaluedFixedPt (T : X → Set X) (x : X) : Prop := x ∈ T x

/-- Definitional unfolding of `Function.IsMultivaluedFixedPt`. -/
lemma isMultivaluedFixedPt_def (T : X → Set X) (x : X) :
    IsMultivaluedFixedPt T x = (x ∈ T x) := rfl

/-- Characterization of `Function.IsMultivaluedFixedPt`. -/
@[simp, grind =]
lemma isMultivaluedFixedPt_iff {T : X → Set X} {x : X} :
    IsMultivaluedFixedPt T x ↔ x ∈ T x := Iff.rfl

/-- A point $x$ is a multivalued fixed point of the singleton correspondence $y \mapsto \{f(y)\}$ if
and only if $x$ is a fixed point of $f$. -/
lemma isMultivaluedFixedPt_singleton_iff {f : X → X} {x : X} :
    IsMultivaluedFixedPt (fun y ↦ {f y}) x ↔ IsFixedPt f x := by
  simp [IsFixedPt, eq_comm]

/-- A multivalued fixed point of $y \mapsto \{f(y)\}$ satisfies $f(x) = x$. -/
lemma IsMultivaluedFixedPt.eq_of_singleton {f : X → X} {x : X}
    (h : IsMultivaluedFixedPt (fun y ↦ {f y}) x) : f x = x :=
  (isMultivaluedFixedPt_singleton_iff.mp h).eq

end Function

namespace Metric

section Valuedness

section ClosedBoundedValued

variable {X : Type*} [PseudoMetricSpace X]

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a pseudometric space is
*closed-bounded valued* if $T(x)$ is nonempty, closed, and bounded for every $x \in X$. -/
@[expose] def IsClosedBoundedValued (T : X → Set X) : Prop :=
  ∀ x, IsClosedBounded (T x)

/-- Definitional unfolding of `Metric.IsClosedBoundedValued`. -/
lemma isClosedBoundedValued_def (T : X → Set X) :
    IsClosedBoundedValued T = (∀ x, IsClosedBounded (T x)) := rfl

/-- Unfolding characterization of `Metric.IsClosedBoundedValued`. -/
@[grind =]
lemma isClosedBoundedValued_iff {T : X → Set X} :
    IsClosedBoundedValued T ↔ ∀ x, IsClosedBounded (T x) := Iff.rfl

/-- Pointwise closed-boundedness of a closed-bounded-valued mapping. -/
lemma IsClosedBoundedValued.isClosedBounded {T : X → Set X} (hT : IsClosedBoundedValued T)
    (x : X) : IsClosedBounded (T x) := hT x

/-- Every value of a closed-bounded-valued mapping is nonempty. -/
lemma IsClosedBoundedValued.nonempty {T : X → Set X} (hT : IsClosedBoundedValued T) (x : X) :
    (T x).Nonempty := (hT x).nonempty

/-- Every value of a closed-bounded-valued mapping is closed. -/
lemma IsClosedBoundedValued.isClosed {T : X → Set X} (hT : IsClosedBoundedValued T) (x : X) :
    IsClosed (T x) := (hT x).isClosed

/-- Every value of a closed-bounded-valued mapping is bounded. -/
lemma IsClosedBoundedValued.isBounded {T : X → Set X} (hT : IsClosedBoundedValued T) (x : X) :
    Bornology.IsBounded (T x) := (hT x).isBounded

/-- Any two values of a closed-bounded-valued mapping have finite Hausdorff extended distance. -/
theorem IsClosedBoundedValued.hausdorffEDist_ne_top {T : X → Set X} (hT : IsClosedBoundedValued T)
    (x y : X) : hausdorffEDist (T x) (T y) ≠ ⊤ :=
  (hT x).hausdorffEDist_ne_top (hT y)

/-- In a $T_1$ pseudometric space, every singleton-valued mapping $x \mapsto \{f(x)\}$ is
closed-bounded valued. -/
lemma isClosedBoundedValued_singleton [T1Space X] (f : X → X) :
    IsClosedBoundedValued (fun x ↦ {f x}) :=
  fun x ↦ isClosedBounded_singleton (f x)

end ClosedBoundedValued

section CompactValued

variable {X : Type*} [TopologicalSpace X]

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a topological space is *compact valued* if
$T(x)$ is nonempty and compact for every $x \in X$. -/
@[expose] def IsCompactValued (T : X → Set X) : Prop :=
  ∀ x, (T x).Nonempty ∧ IsCompact (T x)

/-- Definitional unfolding of `Metric.IsCompactValued`. -/
lemma isCompactValued_def (T : X → Set X) :
    IsCompactValued T = (∀ x, (T x).Nonempty ∧ IsCompact (T x)) := rfl

/-- Unfolding characterization of `Metric.IsCompactValued`. -/
@[grind =]
lemma isCompactValued_iff {T : X → Set X} :
    IsCompactValued T ↔ ∀ x, (T x).Nonempty ∧ IsCompact (T x) := Iff.rfl

/-- Every value of a compact-valued mapping is nonempty. -/
lemma IsCompactValued.nonempty {T : X → Set X} (hT : IsCompactValued T) (x : X) :
    (T x).Nonempty := (hT x).1

/-- Every value of a compact-valued mapping is compact. -/
lemma IsCompactValued.isCompact {T : X → Set X} (hT : IsCompactValued T) (x : X) :
    IsCompact (T x) := (hT x).2

end CompactValued

section CompactToClosedBounded

variable {X : Type*} [PseudoMetricSpace X] [T2Space X]

/-- On a Hausdorff pseudometric space (in particular, any metric space), every compact-valued
mapping is closed-bounded valued. -/
theorem IsCompactValued.isClosedBoundedValued {T : X → Set X} (hT : IsCompactValued T) :
    IsClosedBoundedValued T :=
  fun x ↦ (hT x).2.isClosedBounded (hT x).1

end CompactToClosedBounded

end Valuedness

section Contractions

variable {X : Type*} [PseudoMetricSpace X]

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a pseudometric space is a *multivalued
contraction with constant $L$* if $T$ is closed-bounded valued, $0 \le L < 1$, and
$H(Tx, Ty) \le L \cdot d(x, y)$ for all $x, y \in X$. -/
@[expose] def IsMultivaluedContractionWith (L : ℝ) (T : X → Set X) : Prop :=
  IsClosedBoundedValued T ∧ 0 ≤ L ∧ L < 1 ∧ ∀ x y : X, hausdorffDist (T x) (T y) ≤ L * dist x y

/-- Definitional unfolding of `Metric.IsMultivaluedContractionWith`. -/
lemma isMultivaluedContractionWith_def (L : ℝ) (T : X → Set X) :
    IsMultivaluedContractionWith L T =
      (IsClosedBoundedValued T ∧ 0 ≤ L ∧ L < 1 ∧
        ∀ x y : X, hausdorffDist (T x) (T y) ≤ L * dist x y) := rfl

/-- Unfolding characterization of `Metric.IsMultivaluedContractionWith`. -/
@[grind =]
lemma isMultivaluedContractionWith_iff {L : ℝ} {T : X → Set X} :
    IsMultivaluedContractionWith L T ↔
      IsClosedBoundedValued T ∧ 0 ≤ L ∧ L < 1 ∧
        ∀ x y : X, hausdorffDist (T x) (T y) ≤ L * dist x y := Iff.rfl

/-- Every multivalued contraction is closed-bounded valued. -/
lemma IsMultivaluedContractionWith.isClosedBoundedValued {L : ℝ} {T : X → Set X}
    (hT : IsMultivaluedContractionWith L T) : IsClosedBoundedValued T := hT.1

/-- The contraction constant of a multivalued contraction is nonnegative. -/
lemma IsMultivaluedContractionWith.nonneg {L : ℝ} {T : X → Set X}
    (hT : IsMultivaluedContractionWith L T) : 0 ≤ L := hT.2.1

/-- The contraction constant of a multivalued contraction is strictly less than $1$. -/
lemma IsMultivaluedContractionWith.lt_one {L : ℝ} {T : X → Set X}
    (hT : IsMultivaluedContractionWith L T) : L < 1 := hT.2.2.1

/-- Hausdorff Lipschitz contraction inequality for a multivalued contraction. -/
lemma IsMultivaluedContractionWith.hausdorffDist_le_mul {L : ℝ} {T : X → Set X}
    (hT : IsMultivaluedContractionWith L T) (x y : X) :
    hausdorffDist (T x) (T y) ≤ L * dist x y := hT.2.2.2 x y

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a pseudometric space is a *multivalued
contraction* if it is a multivalued contraction with some constant $L \in [0, 1)$. -/
@[expose] def IsMultivaluedContraction (T : X → Set X) : Prop :=
  ∃ L, IsMultivaluedContractionWith L T

/-- Definitional unfolding of `Metric.IsMultivaluedContraction`. -/
lemma isMultivaluedContraction_def (T : X → Set X) :
    IsMultivaluedContraction T = (∃ L, IsMultivaluedContractionWith L T) := rfl

/-- Unfolding characterization of `Metric.IsMultivaluedContraction`. -/
@[grind =]
lemma isMultivaluedContraction_iff {T : X → Set X} :
    IsMultivaluedContraction T ↔ ∃ L, IsMultivaluedContractionWith L T := Iff.rfl

/-- Every multivalued contraction with an explicit constant is a multivalued contraction. -/
lemma IsMultivaluedContractionWith.isMultivaluedContraction {L : ℝ} {T : X → Set X}
    (hT : IsMultivaluedContractionWith L T) : IsMultivaluedContraction T := ⟨L, hT⟩

/-- Every multivalued contraction is closed-bounded valued. -/
lemma IsMultivaluedContraction.isClosedBoundedValued {T : X → Set X}
    (hT : IsMultivaluedContraction T) : IsClosedBoundedValued T :=
  hT.choose_spec.isClosedBoundedValued

end Contractions

end Metric

namespace ContractingWith

/-- Every Banach contraction $f : X \to X$ with constant $K < 1$ on a metric space induces a
multivalued contraction $x \mapsto \{f(x)\}$ with constant $K$. -/
theorem isMultivaluedContractionWith_singleton {X : Type*} [MetricSpace X] {K : ℝ≥0} {f : X → X}
    (hf : ContractingWith K f) :
    Metric.IsMultivaluedContractionWith (K : ℝ) (fun x ↦ {f x}) := by
  refine ⟨Metric.isClosedBoundedValued_singleton f, K.coe_nonneg, NNReal.coe_lt_one.mpr hf.1, ?_⟩
  intro x y
  rw [Metric.hausdorffDist_singleton]
  exact hf.dist_le_mul x y

/-- Every Banach contraction $f : X \to X$ on a metric space induces a multivalued contraction
$x \mapsto \{f(x)\}$. -/
theorem isMultivaluedContraction_singleton {X : Type*} [MetricSpace X] {K : ℝ≥0} {f : X → X}
    (hf : ContractingWith K f) : Metric.IsMultivaluedContraction (fun x ↦ {f x}) :=
  hf.isMultivaluedContractionWith_singleton.isMultivaluedContraction

end ContractingWith

/-! ### Nadler's Fixed-Point Theorem -/

namespace Metric

section Nadler

private lemma geom_add_step_bound {a : ℕ → ℝ} {L q : ℝ} (hL₀ : 0 ≤ L) (hLq : L < q)
    (ha₀ : ∀ n, 0 ≤ a n) (hstep : ∀ n, a (n + 1) ≤ L * a n + q ^ (n + 1)) (n : ℕ) :
    a n ≤ (a 0 + q / (q - L)) * q ^ n := by
  have hqL : 0 < q - L := sub_pos.mpr hLq
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, le_add_iff_nonneg_right]
    exact div_nonneg (hL₀.trans hLq.le) hqL.le
  | succ k ih =>
    have hcoeff : L * (a 0 + q / (q - L)) + q ≤ (a 0 + q / (q - L)) * q := by
      have hid : (a 0 + q / (q - L)) * (q - L) = a 0 * (q - L) + q := by
        rw [add_mul, div_mul_cancel₀ _ hqL.ne']
      linarith [mul_nonneg (ha₀ 0) hqL.le]
    have hqn : 0 ≤ q ^ k := pow_nonneg (hL₀.trans hLq.le) k
    calc a (k + 1) ≤ L * a k + q ^ (k + 1) := hstep k
      _ ≤ L * ((a 0 + q / (q - L)) * q ^ k) + q ^ (k + 1) := by gcongr
      _ = (L * (a 0 + q / (q - L)) + q) * q ^ k := by rw [pow_succ']; ring
      _ ≤ ((a 0 + q / (q - L)) * q) * q ^ k := by gcongr
      _ = (a 0 + q / (q - L)) * q ^ (k + 1) := by rw [pow_succ']; ring

/-- **Nadler's Fixed-Point Theorem** (explicit constant form): every closed-bounded-valued
multivalued contraction $T : X \to CB(X)$ with constant $L \in [0, 1)$ on a nonempty complete
metric space admits at least one fixed point $x \in T(x)$. -/
theorem IsMultivaluedContractionWith.exists_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {L : ℝ} {T : X → Set X} (hT : IsMultivaluedContractionWith L T) :
    ∃ x : X, Function.IsMultivaluedFixedPt T x := by
  classical
  let q : ℝ := (L + 1) / 2
  have hLq : L < q := by dsimp [q]; linarith [hT.lt_one]
  have hq₀ : 0 ≤ q := hT.nonneg.trans hLq.le
  have hq_pos : 0 < q := hT.nonneg.trans_lt hLq
  have hq₁ : q < 1 := by dsimp [q]; linarith [hT.lt_one]
  let x₀ : X := Classical.arbitrary X
  obtain ⟨x₁, hx₁⟩ := hT.isClosedBoundedValued.nonempty x₀
  have hnext : ∀ (n : ℕ) (p : {p : X × X // p.2 ∈ T p.1}),
      ∃ z ∈ T p.val.2, dist p.val.2 z < L * dist p.val.1 p.val.2 + q ^ (n + 1) := by
    intro n p
    have hlt : hausdorffDist (T p.val.1) (T p.val.2) < L * dist p.val.1 p.val.2 + q ^ (n + 1) :=
      lt_of_le_of_lt (hT.hausdorffDist_le_mul p.val.1 p.val.2)
        (lt_add_of_pos_right _ (pow_pos hq_pos (n + 1)))
    exact (hT.isClosedBoundedValued.isClosedBounded p.val.1).exists_dist_lt_of_hausdorffDist_lt
      (hT.isClosedBoundedValued.isClosedBounded p.val.2) p.property hlt
  let seq : ℕ → {p : X × X // p.2 ∈ T p.1} :=
    Nat.rec ⟨(x₀, x₁), hx₁⟩ fun n p ↦ ⟨(p.val.2, (hnext n p).choose), (hnext n p).choose_spec.1⟩
  let x : ℕ → X := fun n ↦ (seq n).val.1
  have hx_mem : ∀ n, x (n + 1) ∈ T (x n) := fun n ↦ (seq n).property
  have hstep : ∀ n, dist (x (n + 1)) (x (n + 2)) ≤ L * dist (x n) (x (n + 1)) + q ^ (n + 1) :=
    fun n ↦ le_of_lt (hnext n (seq n)).choose_spec.2
  let C : ℝ := dist (x 0) (x 1) + q / (q - L)
  have hbound : ∀ n, dist (x n) (x (n + 1)) ≤ C * q ^ n :=
    geom_add_step_bound hT.nonneg hLq (fun _ ↦ dist_nonneg) hstep
  have hsum : Summable (fun n ↦ dist (x n) (x (n + 1))) :=
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hbound
      ((summable_geometric_of_lt_one hq₀ hq₁).mul_left C)
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  have hxStar_dist : Tendsto (fun n ↦ dist (x n) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hxStar
  have hxStar_dist_succ : Tendsto (fun n ↦ dist xStar (x (n + 1))) atTop (𝓝 0) := by
    simpa only [dist_comm] using (tendsto_add_atTop_iff_nat 1).mpr hxStar_dist
  have hinf_le : ∀ n, infDist xStar (T xStar) ≤ L * dist (x n) xStar + dist xStar (x (n + 1)) := by
    intro n
    have hdube : infDist (x (n + 1)) (T xStar) ≤ hausdorffDist (T (x n)) (T xStar) :=
      (hT.isClosedBoundedValued.isClosedBounded (x n)).infDist_le_hausdorffDist_of_mem
        (hT.isClosedBoundedValued.isClosedBounded xStar) (hx_mem n)
    have hcontr : hausdorffDist (T (x n)) (T xStar) ≤ L * dist (x n) xStar :=
      hT.hausdorffDist_le_mul (x n) xStar
    calc infDist xStar (T xStar)
        ≤ infDist (x (n + 1)) (T xStar) + dist xStar (x (n + 1)) := infDist_le_infDist_add_dist
      _ ≤ hausdorffDist (T (x n)) (T xStar) + dist xStar (x (n + 1)) := by gcongr
      _ ≤ L * dist (x n) xStar + dist xStar (x (n + 1)) := by gcongr
  have htend_rhs : Tendsto (fun n ↦ L * dist (x n) xStar + dist xStar (x (n + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hxStar_dist).add hxStar_dist_succ
  have hzero : infDist xStar (T xStar) = 0 :=
    le_antisymm (ge_of_tendsto htend_rhs (Eventually.of_forall hinf_le)) infDist_nonneg
  exact ⟨xStar, (hT.isClosedBoundedValued.isClosedBounded xStar).mem_iff_infDist_zero.mpr hzero⟩

/-- **Nadler's Fixed-Point Theorem**: every multivalued contraction $T : X \to CB(X)$ on a
nonempty complete metric space admits at least one fixed point $x \in T(x)$. -/
theorem IsMultivaluedContraction.exists_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → Set X} (hT : IsMultivaluedContraction T) :
    ∃ x : X, Function.IsMultivaluedFixedPt T x :=
  let ⟨_, hL⟩ := hT
  hL.exists_fixedPt

end Nadler

/-! ### Non-Vacuity and Non-Tautology Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- The closed unit interval `[0, 1]` and the open unit interval `(0, 1)` in `ℝ` are distinct sets
at zero Hausdorff extended distance, witnessing the necessity of closedness for positive
definiteness. -/
theorem hausdorffEDist_Icc_Ioo_zero_one :
    hausdorffEDist (Set.Icc (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) = 0 := by
  rw [hausdorffEDist_zero_iff_closure_eq_closure, isClosed_Icc.closure_eq,
    closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]

/-- The extended Hausdorff distance between the full real line `Set.univ` and the singleton `{0}`
is `⊤`, witnessing the necessity of boundedness for finiteness of the Hausdorff metric. -/
theorem hausdorffEDist_univ_singleton_real :
    hausdorffEDist (Set.univ : Set ℝ) ({0} : Set ℝ) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have hx : edist (r : ℝ) (0 : ℝ) ≤ hausdorffEDist (Set.univ : Set ℝ) ({0} : Set ℝ) := by
    simpa only [infEDist_singleton] using
      infEDist_le_hausdorffEDist_of_mem (t := ({0} : Set ℝ)) (mem_univ (r : ℝ))
  have hr : (r : ENNReal) = edist (r : ℝ) (0 : ℝ) := by
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg r.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  exact hr.trans_le hx

/-- Every compact interval $[a, b] \subseteq \mathbb{R}$ with $a \le b$ is closed-bounded. -/
theorem isClosedBounded_Icc_real {a b : ℝ} (hab : a ≤ b) : IsClosedBounded (Set.Icc a b) :=
  isCompact_Icc.isClosedBounded (nonempty_Icc.mpr hab)

/-- The empty set in $\mathbb{R}$ is not closed-bounded. -/
theorem not_isClosedBounded_empty_real : ¬ IsClosedBounded (∅ : Set ℝ) :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- The nonempty open interval $(0, 1) \subseteq \mathbb{R}$ is not closed-bounded. -/
theorem not_isClosedBounded_Ioo_real : ¬ IsClosedBounded (Set.Ioo (0 : ℝ) 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← h.isClosed.closure_eq, closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  exact (lt_irrefl (0 : ℝ)) h0.1

/-- The whole real line $\mathbb{R}$ is not closed-bounded (unbounded). -/
theorem not_isClosedBounded_univ_real : ¬ IsClosedBounded (Set.univ : Set ℝ) := by
  intro h
  obtain ⟨r, hr⟩ := h.isBounded.subset_closedBall (0 : ℝ)
  have hmem : max r 0 + 1 ∈ closedBall (0 : ℝ) r := hr (mem_univ _)
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
  linarith [le_max_left r 0]

/-- Non-vacuity witness for `Metric.IsClosedBounded` on $\mathbb{R}$. -/
theorem exists_isClosedBounded_real : ∃ s : Set ℝ, IsClosedBounded s :=
  ⟨Set.Icc 0 1, isClosedBounded_Icc_real zero_le_one⟩

/-- Non-tautology witness for `Metric.IsClosedBounded` on $\mathbb{R}$. -/
theorem exists_not_isClosedBounded_real : ∃ s : Set ℝ, ¬ IsClosedBounded s :=
  ⟨Set.univ, not_isClosedBounded_univ_real⟩

/-- The genuine non-singleton multivalued mapping $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is a
multivalued contraction with constant $1/2$. -/
theorem isMultivaluedContractionWith_Icc_half :
    IsMultivaluedContractionWith (1 / 2) (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) := by
  refine ⟨fun x ↦ isClosedBounded_Icc_real (by linarith), by norm_num, by norm_num, fun x y ↦ ?_⟩
  refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · intro u hu
    refine ⟨u + (y - x) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : u - (u + (y - x) / 2) = (x - y) / 2 := by ring
    rw [heq, abs_div, abs_two, div_eq_inv_mul, one_div]
  · intro v hv
    refine ⟨v + (x - y) / 2, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : v - (v + (x - y) / 2) = -((x - y) / 2) := by ring
    rw [heq, abs_neg, abs_div, abs_two, div_eq_inv_mul, one_div]

/-- The multivalued mapping $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is a multivalued contraction. -/
theorem isMultivaluedContraction_Icc_half :
    IsMultivaluedContraction (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) :=
  isMultivaluedContractionWith_Icc_half.isMultivaluedContraction

/-- The multivalued mapping $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is closed-bounded valued. -/
theorem isClosedBoundedValued_Icc_half :
    IsClosedBoundedValued (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) :=
  isMultivaluedContractionWith_Icc_half.isClosedBoundedValued

/-- The constant empty-valued map on $\mathbb{R}$ is not closed-bounded valued. -/
theorem not_isClosedBoundedValued_empty_real :
    ¬ IsClosedBoundedValued (fun _ : ℝ ↦ (∅ : Set ℝ)) :=
  fun h ↦ not_isClosedBounded_empty_real (h.isClosedBounded 0)

/-- The multivalued mapping $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is compact valued. -/
theorem isCompactValued_Icc_half :
    IsCompactValued (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) :=
  fun x ↦ ⟨nonempty_Icc.mpr (by linarith), isCompact_Icc⟩

/-- The constant full-line map $x \mapsto \mathbb{R}$ is not compact valued. -/
theorem not_isCompactValued_univ_real :
    ¬ IsCompactValued (fun _ : ℝ ↦ (Set.univ : Set ℝ)) :=
  fun h ↦ not_isClosedBounded_univ_real (h.isClosedBoundedValued.isClosedBounded 0)

/-- $0$ is a multivalued fixed point of $x \mapsto [x/2, x/2 + 1]$ on $\mathbb{R}$. -/
theorem isMultivaluedFixedPt_Icc_half_zero :
    Function.IsMultivaluedFixedPt (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) 0 := by
  norm_num [Function.isMultivaluedFixedPt_iff]

/-- $2$ is a second distinct multivalued fixed point of $x \mapsto [x/2, x/2 + 1]$, showing that
fixed points in Nadler's theorem need not be unique. -/
theorem isMultivaluedFixedPt_Icc_half_two :
    Function.IsMultivaluedFixedPt (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) 2 := by
  norm_num [Function.isMultivaluedFixedPt_iff]

/-- $3$ is not a multivalued fixed point of $x \mapsto [x/2, x/2 + 1]$. -/
theorem not_isMultivaluedFixedPt_Icc_half_three :
    ¬ Function.IsMultivaluedFixedPt (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) 3 := by
  norm_num [Function.isMultivaluedFixedPt_iff]

/-- The non-contractive multivalued mapping $x \mapsto [x, x + 1]$ on $\mathbb{R}$ is not a
multivalued contraction. -/
theorem not_isMultivaluedContraction_Icc_add :
    ¬ IsMultivaluedContraction (fun x : ℝ ↦ Set.Icc x (x + 1)) := by
  rintro ⟨L, hL⟩
  have h1 : 1 ≤ infDist (0 : ℝ) (Set.Icc (1 : ℝ) (1 + 1)) :=
    (le_infDist (nonempty_Icc.mpr (by norm_num))).mpr fun y hy ↦ by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith [hy.1])]
      exact hy.1
  have h2 : infDist (0 : ℝ) (Set.Icc (1 : ℝ) (1 + 1)) ≤
      hausdorffDist (Set.Icc (0 : ℝ) (0 + 1)) (Set.Icc (1 : ℝ) (1 + 1)) :=
    (hL.isClosedBoundedValued.isClosedBounded 0).infDist_le_hausdorffDist_of_mem
      (hL.isClosedBoundedValued.isClosedBounded 1) ⟨le_rfl, by norm_num⟩
  have h3 : hausdorffDist (Set.Icc (0 : ℝ) (0 + 1)) (Set.Icc (1 : ℝ) (1 + 1)) ≤
      L * dist (0 : ℝ) 1 := hL.hausdorffDist_le_mul 0 1
  rw [(by norm_num [Real.dist_eq] : dist (0 : ℝ) 1 = 1)] at h3
  linarith [hL.lt_one]

/-- The identity singleton correspondence $x \mapsto \{x\}$ on $\mathbb{R}$ is not a multivalued
contraction. -/
theorem not_isMultivaluedContraction_singleton_real :
    ¬ IsMultivaluedContraction (fun x : ℝ ↦ ({x} : Set ℝ)) := by
  rintro ⟨L, hL⟩
  have h := hL.hausdorffDist_le_mul 0 1
  rw [hausdorffDist_singleton, (by norm_num [Real.dist_eq] : dist (0 : ℝ) 1 = 1)] at h
  linarith [hL.lt_one]

/-- The $1$-Lipschitz translation $x \mapsto [x + 1, x + 2]$ on $\mathbb{R}$ is not a multivalued
contraction and has no fixed points, showing strictness of $L < 1$ in Nadler's theorem. -/
theorem not_isMultivaluedContraction_Icc_shift_one :
    ¬ IsMultivaluedContraction (fun x : ℝ ↦ Set.Icc (x + 1) (x + 2)) := by
  rintro ⟨L, hL⟩
  have h1 : 1 ≤ infDist (1 : ℝ) (Set.Icc (1 + 1 : ℝ) (1 + 2)) :=
    (le_infDist (nonempty_Icc.mpr (by norm_num))).mpr fun y hy ↦ by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1])]
      linarith [hy.1]
  have h2 : infDist (1 : ℝ) (Set.Icc (1 + 1 : ℝ) (1 + 2)) ≤
      hausdorffDist (Set.Icc (0 + 1 : ℝ) (0 + 2)) (Set.Icc (1 + 1 : ℝ) (1 + 2)) :=
    (hL.isClosedBoundedValued.isClosedBounded 0).infDist_le_hausdorffDist_of_mem
      (hL.isClosedBoundedValued.isClosedBounded 1) ⟨by norm_num, by norm_num⟩
  have h3 : hausdorffDist (Set.Icc (0 + 1 : ℝ) (0 + 2)) (Set.Icc (1 + 1 : ℝ) (1 + 2)) ≤
      L * dist (0 : ℝ) 1 := hL.hausdorffDist_le_mul 0 1
  rw [(by norm_num [Real.dist_eq] : dist (0 : ℝ) 1 = 1)] at h3
  linarith [hL.lt_one]

/-- The $1$-Lipschitz translation $x \mapsto [x + 1, x + 2]$ on $\mathbb{R}$ is fixed-point free. -/
theorem not_exists_isMultivaluedFixedPt_Icc_shift_one :
    ¬ ∃ x : ℝ, Function.IsMultivaluedFixedPt (fun x : ℝ ↦ Set.Icc (x + 1) (x + 2)) x := by
  rintro ⟨x, hx⟩
  rw [Function.isMultivaluedFixedPt_iff, mem_Icc] at hx
  linarith [hx.1]

end Witnesses

end Metric
