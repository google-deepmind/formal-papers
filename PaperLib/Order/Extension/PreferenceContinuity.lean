module

public import PaperLib.Order.Extension.PreferenceContour
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Defs.Sequences

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Topological and Sequential Continuity, Convexity, and Quasiconcavity of Preferences

This module develops topological and sequential continuity of binary preference relations on
topological spaces and subspaces, closed-graph and open-strict-contour `List.TFAE`
characterizations, convex preference relations and additive monotonicity on real modules and
additive monoids, equivalence of preference convexity with `QuasiconcaveOn` utility
representations, and concrete separation witnesses on `ℝ` and `Set.Ici (0 : ℝ)`.

## Main declarations

- `Order.IsContinuousPreferenceRel`, `Order.IsContinuousPreferenceRelOn`: topological continuity of
  preference relations via closed upper and lower contour sets, with `List.TFAE` equivalence to
  open strict contour sets, closedness of the weak preference graph, and openness of the strict
  preference graph (`Order.IsPreferenceRel.tfae_isContinuousPreferenceRel`).
- `Order.IsSeqContinuousPreferenceRel`, `Order.IsSeqContinuousPreferenceRelOn`: sequential
  continuity of preference relations and equivalence with topological continuity on sequential
  spaces and subspaces of first-countable spaces.
- `Order.IsConvexPreferenceRel`, `Order.IsConvexPreferenceRelOn`,
  `Order.IsAddMonotonePreferenceRelOn`: convexity of upper contour sets, strict additive
  monotonicity, and characterization via `QuasiconcaveOn`
  (`Order.RepresentsPreferenceOn.isConvexPreferenceRelOn_iff_quasiconcaveOn`).
-/

@[expose] public section

namespace Order

open Filter Set Topology

section Continuity

variable {X : Type*} [TopologicalSpace X]

/-- A binary relation $R$ on a topological space $X$ is continuous on $X$ if for every $x \in X$,
both $U_R(x)$ and $L_R(x)$ are closed in $X$. -/
def IsContinuousPreferenceRel (R : X → X → Prop) : Prop :=
  ∀ x : X, IsClosed (upperContourSet R x) ∧ IsClosed (lowerContourSet R x)

/-- Definitional equality expanding `Order.IsContinuousPreferenceRel`. -/
lemma isContinuousPreferenceRel_def (R : X → X → Prop) :
    IsContinuousPreferenceRel R =
      ∀ x : X, IsClosed (upperContourSet R x) ∧ IsClosed (lowerContourSet R x) := rfl

/-- Characterization of `Order.IsContinuousPreferenceRel` via closed upper and lower contour
sets. -/
@[simp, grind =] lemma isContinuousPreferenceRel_iff {R : X → X → Prop} :
    IsContinuousPreferenceRel R ↔
      ∀ x : X, IsClosed (upperContourSet R x) ∧ IsClosed (lowerContourSet R x) := Iff.rfl

/-- Upper contour sets are closed under `IsContinuousPreferenceRel`. -/
lemma IsContinuousPreferenceRel.isClosed_upperContourSet {R : X → X → Prop}
    (hR : IsContinuousPreferenceRel R) (x : X) : IsClosed (upperContourSet R x) := (hR x).1

/-- Lower contour sets are closed under `IsContinuousPreferenceRel`. -/
lemma IsContinuousPreferenceRel.isClosed_lowerContourSet {R : X → X → Prop}
    (hR : IsContinuousPreferenceRel R) (x : X) : IsClosed (lowerContourSet R x) := (hR x).2

/-- Topological continuity of a binary relation is invariant under `flip`. -/
@[grind =] lemma isContinuousPreferenceRel_flip_iff {R : X → X → Prop} :
    IsContinuousPreferenceRel (flip R) ↔ IsContinuousPreferenceRel R := by
  simp only [isContinuousPreferenceRel_iff, upperContourSet_flip, lowerContourSet_flip]
  exact forall_congr' fun _ ↦ and_comm

/-- Strict lower contour sets are open for a continuous preference relation. -/
lemma IsContinuousPreferenceRel.isOpen_strictLowerContourSet {R : X → X → Prop}
    (hR : IsPreferenceRel R) (hcont : IsContinuousPreferenceRel R) (x : X) :
    IsOpen (strictLowerContourSet R x) := by
  rw [hR.strictLowerContourSet_eq_compl_upperContourSet]
  exact (hcont.isClosed_upperContourSet x).isOpen_compl

/-- Strict upper contour sets are open for a continuous preference relation. -/
lemma IsContinuousPreferenceRel.isOpen_strictUpperContourSet {R : X → X → Prop}
    (hR : IsPreferenceRel R) (hcont : IsContinuousPreferenceRel R) (x : X) :
    IsOpen (strictUpperContourSet R x) := by
  rw [hR.strictUpperContourSet_eq_compl_lowerContourSet]
  exact (hcont.isClosed_lowerContourSet x).isOpen_compl

/-- For any total binary relation $R$, topological continuity holds if and only if all strict upper
and strict lower contour sets are open in $X$. -/
lemma isContinuousPreferenceRel_iff_isOpen_strictContourSet {R : X → X → Prop} [Std.Total R] :
    IsContinuousPreferenceRel R ↔
      ∀ x : X, IsOpen (strictUpperContourSet R x) ∧ IsOpen (strictLowerContourSet R x) := by
  refine forall_congr' fun x ↦ ?_
  rw [strictUpperContourSet_eq_compl_lowerContourSet R x,
    strictLowerContourSet_eq_compl_upperContourSet R x, isOpen_compl_iff, isOpen_compl_iff]
  exact and_comm

/-- Any binary relation whose graph $\{(x, y) \in X \times X \mid R(x, y)\}$ is closed in
$X \times X$ has closed upper and lower contour sets. -/
lemma isContinuousPreferenceRel_of_isClosed_graph {R : X → X → Prop}
    (hG : IsClosed {p : X × X | R p.1 p.2}) : IsContinuousPreferenceRel R :=
  fun x ↦ ⟨hG.preimage (Continuous.prodMk_left x), hG.preimage (Continuous.prodMk_right x)⟩

/-- If $R$ is a continuous preference relation on $X$, then its weak preference graph
$\{(x, y) \in X \times X \mid R(x, y)\}$ is closed in $X \times X$. -/
theorem IsPreferenceRel.isClosed_graph_of_isContinuousPreferenceRel {R : X → X → Prop}
    (hR : IsPreferenceRel R) (hcont : IsContinuousPreferenceRel R) :
    IsClosed {p : X × X | R p.1 p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x₀, y₀⟩ hp
  have hyx₀ : StrictPart R y₀ x₀ := hR.strictPart_iff_not.mpr hp
  by_cases hmid : ∃ z : X, StrictPart R z x₀ ∧ StrictPart R y₀ z
  · rcases hmid with ⟨z, hzx₀, hy₀z⟩
    refine ⟨strictLowerContourSet R z ×ˢ strictUpperContourSet R z, ?_,
      (hcont.isOpen_strictLowerContourSet hR z).prod (hcont.isOpen_strictUpperContourSet hR z),
      hzx₀, hy₀z⟩
    rintro ⟨x, y⟩ ⟨hzx, hyz⟩
    exact (strictPart_iff.mp (hR.strictPart_trans hyz hzx)).2
  · refine ⟨strictLowerContourSet R y₀ ×ˢ strictUpperContourSet R x₀, ?_,
      (hcont.isOpen_strictLowerContourSet hR y₀).prod (hcont.isOpen_strictUpperContourSet hR x₀),
      hyx₀, hyx₀⟩
    rintro ⟨x, y⟩ ⟨hy₀x, hyx₀'⟩
    have hx₀x : R x₀ x := hR.not_strictPart_iff.mp fun hxx₀ ↦ hmid ⟨x, hxx₀, hy₀x⟩
    have hyy₀ : R y y₀ := hR.not_strictPart_iff.mp fun hy₀y ↦ hmid ⟨y, hyx₀', hy₀y⟩
    exact (strictPart_iff.mp (hR.strictPart_of_strictPart_of_rel
      (hR.strictPart_of_rel_of_strictPart hyy₀ hyx₀) hx₀x)).2

/-- For a preference relation $R$ on $X$, topological continuity is equivalent to closedness of the
weak preference graph in $X \times X$. -/
theorem IsPreferenceRel.isContinuousPreferenceRel_iff_isClosed_graph {R : X → X → Prop}
    (hR : IsPreferenceRel R) :
    IsContinuousPreferenceRel R ↔ IsClosed {p : X × X | R p.1 p.2} :=
  ⟨hR.isClosed_graph_of_isContinuousPreferenceRel, isContinuousPreferenceRel_of_isClosed_graph⟩

/-- For a preference relation $R$ on $X$, topological continuity is equivalent to openness of the
strict preference graph $\{(x, y) \in X \times X \mid x \succ_R y\}$ in $X \times X$. -/
theorem IsPreferenceRel.isContinuousPreferenceRel_iff_isOpen_strictGraph {R : X → X → Prop}
    (hR : IsPreferenceRel R) :
    IsContinuousPreferenceRel R ↔ IsOpen {p : X × X | StrictPart R p.1 p.2} := by
  rw [hR.isContinuousPreferenceRel_iff_isClosed_graph, ← isOpen_compl_iff]
  have hswap₁ : Prod.swap ⁻¹' {p : X × X | StrictPart R p.1 p.2} = {p : X × X | R p.1 p.2}ᶜ := by
    ext ⟨x, y⟩; exact hR.strictPart_iff_not
  have hswap₂ : Prod.swap ⁻¹' ({p : X × X | R p.1 p.2}ᶜ) = {p : X × X | StrictPart R p.1 p.2} := by
    ext ⟨x, y⟩; exact hR.strictPart_iff_not.symm
  exact ⟨fun h ↦ hswap₂ ▸ h.preimage continuous_swap, fun h ↦ hswap₁ ▸ h.preimage continuous_swap⟩

/-- Four-way equivalence for a preference relation $R$ on a topological space $X$:
1. $R$ has closed weak upper and lower contour sets;
2. all strict upper and strict lower contour sets of $R$ are open in $X$;
3. the weak preference graph $\{(x, y) \in X \times X \mid R(x, y)\}$ is closed in $X \times X$;
4. the strict preference graph $\{(x, y) \in X \times X \mid x \succ_R y\}$ is open in
   $X \times X$. -/
theorem IsPreferenceRel.tfae_isContinuousPreferenceRel {R : X → X → Prop}
    (hR : IsPreferenceRel R) :
    List.TFAE
      [IsContinuousPreferenceRel R,
        ∀ x : X, IsOpen (strictUpperContourSet R x) ∧ IsOpen (strictLowerContourSet R x),
        IsClosed {p : X × X | R p.1 p.2},
        IsOpen {p : X × X | StrictPart R p.1 p.2}] := by
  have := hR.stdTotal
  tfae_have 1 ↔ 2 := isContinuousPreferenceRel_iff_isOpen_strictContourSet
  tfae_have 1 ↔ 3 := hR.isContinuousPreferenceRel_iff_isClosed_graph
  tfae_have 1 ↔ 4 := hR.isContinuousPreferenceRel_iff_isOpen_strictGraph
  tfae_finish

/-- A binary relation $R$ on $X$ is continuous on $S \subseteq X$ if its pullback to the subspace
$S$ has closed upper and lower contour sets in $S$. -/
def IsContinuousPreferenceRelOn (S : Set X) (R : X → X → Prop) : Prop :=
  IsContinuousPreferenceRel (InvImage R (Subtype.val : S → X))

/-- Definitional equality expanding `Order.IsContinuousPreferenceRelOn`. -/
lemma isContinuousPreferenceRelOn_def (S : Set X) (R : X → X → Prop) :
    IsContinuousPreferenceRelOn S R =
      IsContinuousPreferenceRel (InvImage R (Subtype.val : S → X)) := rfl

/-- Characterization of `Order.IsContinuousPreferenceRelOn` as topological preference continuity
of the pullback relation on the subspace $S$. -/
@[simp, grind =] lemma isContinuousPreferenceRelOn_iff {S : Set X} {R : X → X → Prop} :
    IsContinuousPreferenceRelOn S R ↔
      IsContinuousPreferenceRel (InvImage R (Subtype.val : S → X)) := Iff.rfl

/-- On `Set.univ`, subspace and global preference continuity coincide. -/
@[simp high, grind =] lemma isContinuousPreferenceRelOn_univ {R : X → X → Prop} :
    IsContinuousPreferenceRelOn univ R ↔ IsContinuousPreferenceRel R := by
  have hc : Continuous (fun y : X ↦ (⟨y, mem_univ y⟩ : (univ : Set X))) :=
    continuous_id.subtype_mk mem_univ
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h ⟨x, mem_univ x⟩
    exact ⟨hx.1.preimage hc, hx.2.preimage hc⟩
  · exact ⟨(h x.val).1.preimage continuous_subtypeVal, (h x.val).2.preimage continuous_subtypeVal⟩

/-- Every binary relation is vacuously continuous on the empty subset. -/
@[simp high] lemma isContinuousPreferenceRelOn_empty (R : X → X → Prop) :
    IsContinuousPreferenceRelOn ∅ R := fun x ↦ False.elim x.property

/-- Subspace preference continuity on $S$ is invariant under `flip`. -/
@[grind =] lemma isContinuousPreferenceRelOn_flip_iff {S : Set X} {R : X → X → Prop} :
    IsContinuousPreferenceRelOn S (flip R) ↔ IsContinuousPreferenceRelOn S R :=
  isContinuousPreferenceRel_flip_iff (R := InvImage R (Subtype.val : S → X))

/-- A binary relation $R$ on $X$ is sequentially continuous if both its upper and lower contour
sets are closed under sequential limits in $X$. -/
def IsSeqContinuousPreferenceRel (R : X → X → Prop) : Prop :=
  (∀ (y : ℕ → X) (a b : X), Tendsto y atTop (𝓝 a) → (∀ k, R (y k) b) → R a b) ∧
    (∀ (y : ℕ → X) (a b : X), Tendsto y atTop (𝓝 b) → (∀ k, R a (y k)) → R a b)

/-- Definitional equality expanding `Order.IsSeqContinuousPreferenceRel`. -/
lemma isSeqContinuousPreferenceRel_def (R : X → X → Prop) :
    IsSeqContinuousPreferenceRel R =
      ((∀ (y : ℕ → X) (a b : X), Tendsto y atTop (𝓝 a) → (∀ k, R (y k) b) → R a b) ∧
        (∀ (y : ℕ → X) (a b : X), Tendsto y atTop (𝓝 b) → (∀ k, R a (y k)) → R a b)) := rfl

/-- Characterization of `Order.IsSeqContinuousPreferenceRel` via sequential closure in each
argument. -/
@[simp, grind =] lemma isSeqContinuousPreferenceRel_iff {R : X → X → Prop} :
    IsSeqContinuousPreferenceRel R ↔
      (∀ (y : ℕ → X) (a b : X), Tendsto y atTop (𝓝 a) → (∀ k, R (y k) b) → R a b) ∧
        (∀ (y : ℕ → X) (a b : X), Tendsto y atTop (𝓝 b) → (∀ k, R a (y k)) → R a b) := Iff.rfl

/-- Sequential continuity of a binary relation is invariant under `flip`. -/
@[grind =] lemma isSeqContinuousPreferenceRel_flip_iff {R : X → X → Prop} :
    IsSeqContinuousPreferenceRel (flip R) ↔ IsSeqContinuousPreferenceRel R :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun y a b ha hy ↦ h₂ y b a ha hy, fun y a b hb hy ↦ h₁ y b a hb hy⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun y a b ha hy ↦ h₂ y b a ha hy, fun y a b hb hy ↦ h₁ y b a hb hy⟩⟩

/-- Sequential preference continuity holds if and only if all upper and lower contour sets are
sequentially closed. -/
lemma isSeqContinuousPreferenceRel_iff_isSeqClosed {R : X → X → Prop} :
    IsSeqContinuousPreferenceRel R ↔
      ∀ x : X, IsSeqClosed (upperContourSet R x) ∧ IsSeqClosed (lowerContourSet R x) :=
  ⟨fun ⟨h₁, h₂⟩ x ↦ ⟨fun y a hy hya ↦ h₁ y a x hya hy, fun y b hy hyb ↦ h₂ y x b hyb hy⟩,
    fun h ↦ ⟨fun _ _ b hya hy ↦ (h b).1 hy hya, fun _ a _ hyb hy ↦ (h a).2 hy hyb⟩⟩

/-- Topological preference continuity implies sequential preference continuity. -/
lemma IsContinuousPreferenceRel.isSeqContinuousPreferenceRel {R : X → X → Prop}
    (hR : IsContinuousPreferenceRel R) : IsSeqContinuousPreferenceRel R :=
  isSeqContinuousPreferenceRel_iff_isSeqClosed.mpr
    fun x ↦ ⟨(hR x).1.isSeqClosed, (hR x).2.isSeqClosed⟩

/-- In a `SequentialSpace`, sequential preference continuity implies topological preference
continuity. -/
lemma IsSeqContinuousPreferenceRel.isContinuousPreferenceRel [SequentialSpace X]
    {R : X → X → Prop} (hR : IsSeqContinuousPreferenceRel R) : IsContinuousPreferenceRel R := by
  intro x
  have hx := isSeqContinuousPreferenceRel_iff_isSeqClosed.mp hR x
  exact ⟨hx.1.isClosed, hx.2.isClosed⟩

/-- In a sequential topological space, topological and sequential preference continuity coincide. -/
theorem isContinuousPreferenceRel_iff_isSeqContinuousPreferenceRel [SequentialSpace X]
    {R : X → X → Prop} : IsContinuousPreferenceRel R ↔ IsSeqContinuousPreferenceRel R :=
  ⟨IsContinuousPreferenceRel.isSeqContinuousPreferenceRel,
    IsSeqContinuousPreferenceRel.isContinuousPreferenceRel⟩

/-- A binary relation $R$ on $X$ is sequentially continuous on $S \subseteq X$ if weak preference
relative to any element of $S$ is preserved along sequences in $S$ converging in $S$. -/
def IsSeqContinuousPreferenceRelOn (S : Set X) (R : X → X → Prop) : Prop :=
  (∀ (y : ℕ → X) (a b : X), (∀ k, y k ∈ S) → a ∈ S → b ∈ S →
    Tendsto y atTop (𝓝 a) → (∀ k, R (y k) b) → R a b) ∧
  (∀ (y : ℕ → X) (a b : X), a ∈ S → (∀ k, y k ∈ S) → b ∈ S →
    Tendsto y atTop (𝓝 b) → (∀ k, R a (y k)) → R a b)

/-- Definitional equality expanding `Order.IsSeqContinuousPreferenceRelOn`. -/
lemma isSeqContinuousPreferenceRelOn_def (S : Set X) (R : X → X → Prop) :
    IsSeqContinuousPreferenceRelOn S R =
      ((∀ (y : ℕ → X) (a b : X), (∀ k, y k ∈ S) → a ∈ S → b ∈ S →
        Tendsto y atTop (𝓝 a) → (∀ k, R (y k) b) → R a b) ∧
      (∀ (y : ℕ → X) (a b : X), a ∈ S → (∀ k, y k ∈ S) → b ∈ S →
        Tendsto y atTop (𝓝 b) → (∀ k, R a (y k)) → R a b)) := rfl

/-- Characterization of `Order.IsSeqContinuousPreferenceRelOn` via sequential closure in each
argument on $S$. -/
@[simp, grind =] lemma isSeqContinuousPreferenceRelOn_iff {S : Set X} {R : X → X → Prop} :
    IsSeqContinuousPreferenceRelOn S R ↔
      (∀ (y : ℕ → X) (a b : X), (∀ k, y k ∈ S) → a ∈ S → b ∈ S →
        Tendsto y atTop (𝓝 a) → (∀ k, R (y k) b) → R a b) ∧
      (∀ (y : ℕ → X) (a b : X), a ∈ S → (∀ k, y k ∈ S) → b ∈ S →
        Tendsto y atTop (𝓝 b) → (∀ k, R a (y k)) → R a b) := Iff.rfl

/-- On `Set.univ`, subset-restricted and global sequential preference continuity coincide. -/
@[simp high, grind =] lemma isSeqContinuousPreferenceRelOn_univ {R : X → X → Prop} :
    IsSeqContinuousPreferenceRelOn univ R ↔ IsSeqContinuousPreferenceRel R := by
  simp only [isSeqContinuousPreferenceRelOn_iff, isSeqContinuousPreferenceRel_iff, mem_univ,
    forall_const]

/-- Every binary relation is vacuously sequentially continuous on the empty subset. -/
@[simp high] lemma isSeqContinuousPreferenceRelOn_empty (R : X → X → Prop) :
    IsSeqContinuousPreferenceRelOn ∅ R :=
  ⟨fun _ _ _ _ ha ↦ False.elim ha, fun _ _ _ ha ↦ False.elim ha⟩

/-- Subset-restricted sequential preference continuity is invariant under `flip`. -/
@[grind =] lemma isSeqContinuousPreferenceRelOn_flip_iff {S : Set X} {R : X → X → Prop} :
    IsSeqContinuousPreferenceRelOn S (flip R) ↔ IsSeqContinuousPreferenceRelOn S R :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun y a b hyS haS hbS ha hy ↦ h₂ y b a hbS hyS haS ha hy,
      fun y a b haS hyS hbS hb hy ↦ h₁ y b a hyS hbS haS hb hy⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun y a b hyS haS hbS ha hy ↦ h₂ y b a hbS hyS haS ha hy,
      fun y a b haS hyS hbS hb hy ↦ h₁ y b a hyS hbS haS hb hy⟩⟩

/-- Sequential preference continuity on $S \subseteq X$ is equivalent to sequential preference
continuity of the pullback relation on the subspace $S$. -/
lemma isSeqContinuousPreferenceRelOn_iff_invImage_subtypeVal {S : Set X} {R : X → X → Prop} :
    IsSeqContinuousPreferenceRelOn S R ↔
      IsSeqContinuousPreferenceRel (InvImage R (Subtype.val : S → X)) := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun y a b hya hy ↦ h₁ (fun k ↦ (y k).val) a.val b.val (fun k ↦
      (y k).property)
      a.property b.property (tendsto_subtype_rng.mp hya) hy,
    fun y a b hyb hy ↦ h₂ (fun k ↦ (y k).val) a.val b.val a.property (fun k ↦
        (y k).property) b.property
      (tendsto_subtype_rng.mp hyb) hy⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun y a b hyS haS hbS hya hy ↦
      h₁ (fun k ↦ ⟨y k, hyS k⟩) ⟨a, haS⟩ ⟨b, hbS⟩ (tendsto_subtype_rng.mpr hya) hy,
    fun y a b haS hyS hbS hyb hy ↦
      h₂ (fun k ↦ ⟨y k, hyS k⟩) ⟨a, haS⟩ ⟨b, hbS⟩ (tendsto_subtype_rng.mpr hyb) hy⟩⟩

/-- Subspace preference continuity implies subset-restricted sequential preference continuity. -/
lemma IsContinuousPreferenceRelOn.isSeqContinuousPreferenceRelOn {S : Set X} {R : X → X → Prop}
    (hR : IsContinuousPreferenceRelOn S R) : IsSeqContinuousPreferenceRelOn S R :=
  isSeqContinuousPreferenceRelOn_iff_invImage_subtypeVal.mpr
    (isContinuousPreferenceRelOn_iff.mp hR).isSeqContinuousPreferenceRel

/-- On any subset $S$ of a first-countable space $X$, sequential preference continuity on $S$
implies topological preference continuity on $S$. -/
lemma IsSeqContinuousPreferenceRelOn.isContinuousPreferenceRelOn [FirstCountableTopology X]
    {S : Set X} {R : X → X → Prop} (hR : IsSeqContinuousPreferenceRelOn S R) :
    IsContinuousPreferenceRelOn S R :=
  isContinuousPreferenceRelOn_iff.mpr
    (isSeqContinuousPreferenceRelOn_iff_invImage_subtypeVal.mp hR).isContinuousPreferenceRel

/-- On any subset $S$ of a first-countable space $X$, topological and sequential preference
continuity on $S$ coincide. -/
theorem isContinuousPreferenceRelOn_iff_isSeqContinuousPreferenceRelOn [FirstCountableTopology X]
    {S : Set X} {R : X → X → Prop} :
    IsContinuousPreferenceRelOn S R ↔ IsSeqContinuousPreferenceRelOn S R :=
  ⟨IsContinuousPreferenceRelOn.isSeqContinuousPreferenceRelOn,
    IsSeqContinuousPreferenceRelOn.isContinuousPreferenceRelOn⟩

/-- Any relation represented by a continuous utility function $u : X \to \mathbb{R}$ is
topologically continuous on $X$. -/
lemma RepresentsPreference.isContinuousPreferenceRel {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsPreference R u) (hcont : Continuous u) : IsContinuousPreferenceRel R := by
  intro x
  have hU : upperContourSet R x = u ⁻¹' Ici (u x) := by
    ext y; simp only [mem_upperContourSet_iff, mem_preimage, mem_Ici, hu y x]
  have hL : lowerContourSet R x = u ⁻¹' Iic (u x) := by
    ext y; simp only [mem_lowerContourSet_iff, mem_preimage, mem_Iic, hu x y]
  rw [hU, hL]
  exact ⟨isClosed_Ici.preimage hcont, isClosed_Iic.preimage hcont⟩

/-- Any relation represented on $S \subseteq X$ by a utility function continuous on $S$ is
topologically continuous on $S$. -/
lemma RepresentsPreferenceOn.isContinuousPreferenceRelOn {S : Set X} {R : X → X → Prop}
    {u : X → ℝ} (hu : RepresentsPreferenceOn S R u) (hcont : ContinuousOn u S) :
    IsContinuousPreferenceRelOn S R :=
  isContinuousPreferenceRelOn_iff.mpr <|
    (representsPreferenceOn_iff_invImage_subtypeVal.mp hu).isContinuousPreferenceRel
      (continuousOn_iff_continuous_domRestrict.mp hcont)

end Continuity

section ConvexityAndMonotonicity

variable {E : Type*}

/-- A binary relation $R$ on a real module $E$ is convex if $U_R(x)$ is convex over $\mathbb{R}$
for every $x \in E$. -/
def IsConvexPreferenceRel [AddCommMonoid E] [Module ℝ E] (R : E → E → Prop) : Prop :=
  ∀ x : E, Convex ℝ (upperContourSet R x)

/-- Definitional equality expanding `Order.IsConvexPreferenceRel`. -/
lemma isConvexPreferenceRel_def [AddCommMonoid E] [Module ℝ E] (R : E → E → Prop) :
    IsConvexPreferenceRel R = ∀ x : E, Convex ℝ (upperContourSet R x) := rfl

/-- Characterization of `Order.IsConvexPreferenceRel` via convexity of all upper contour sets. -/
@[simp, grind =] lemma isConvexPreferenceRel_iff [AddCommMonoid E] [Module ℝ E]
    {R : E → E → Prop} : IsConvexPreferenceRel R ↔ ∀ x : E, Convex ℝ (upperContourSet R x) :=
  Iff.rfl

/-- A binary relation $R$ on a real module $E$ is convex on $S \subseteq E$ if the restricted upper
contour set $U_{R, S}(x)$ is convex over $\mathbb{R}$ for every $x \in S$. -/
def IsConvexPreferenceRelOn [AddCommMonoid E] [Module ℝ E] (S : Set E) (R : E → E → Prop) : Prop :=
  ∀ x ∈ S, Convex ℝ (upperContourSetOn S R x)

/-- Definitional equality expanding `Order.IsConvexPreferenceRelOn`. -/
lemma isConvexPreferenceRelOn_def [AddCommMonoid E] [Module ℝ E] (S : Set E) (R : E → E → Prop) :
    IsConvexPreferenceRelOn S R = ∀ x ∈ S, Convex ℝ (upperContourSetOn S R x) := rfl

/-- Characterization of `Order.IsConvexPreferenceRelOn` via convexity of restricted upper contour
sets on $S$. -/
@[simp, grind =] lemma isConvexPreferenceRelOn_iff [AddCommMonoid E] [Module ℝ E] {S : Set E}
    {R : E → E → Prop} :
    IsConvexPreferenceRelOn S R ↔ ∀ x ∈ S, Convex ℝ (upperContourSetOn S R x) := Iff.rfl

/-- On `Set.univ`, subset-restricted and global preference convexity coincide. -/
@[simp high, grind =] lemma isConvexPreferenceRelOn_univ [AddCommMonoid E] [Module ℝ E]
    {R : E → E → Prop} : IsConvexPreferenceRelOn univ R ↔ IsConvexPreferenceRel R := by
  simp only [isConvexPreferenceRelOn_iff, isConvexPreferenceRel_iff, mem_univ, forall_const,
    upperContourSetOn_univ]

/-- Every binary relation is vacuously convex on the empty subset. -/
@[simp high] lemma isConvexPreferenceRelOn_empty [AddCommMonoid E] [Module ℝ E]
    (R : E → E → Prop) : IsConvexPreferenceRelOn ∅ R := fun _ hx ↦ False.elim hx

/-- Any utility representing a convex preference relation on a convex subset $S$ is quasiconcave
on $S$. -/
lemma RepresentsPreferenceOn.quasiconcaveOn_of_isConvexPreferenceRelOn
    [AddCommMonoid E] [Module ℝ E] {S : Set E} {R : E → E → Prop} {u : E → ℝ}
    (hu : RepresentsPreferenceOn S R u) (hS : Convex ℝ S) (hconv : IsConvexPreferenceRelOn S R) :
    QuasiconcaveOn ℝ S u := by
  intro r x hx y hy a b ha hb hab
  simp only [mem_sep_iff] at hx hy ⊢
  refine ⟨hS hx.1 hy.1 ha hb hab, ?_⟩
  rcases le_total (u x) (u y) with hxy | hyx
  · have hxU : x ∈ upperContourSetOn S R x :=
      mem_upperContourSetOn_iff.mpr ⟨hx.1, (hu x hx.1 x hx.1).mpr le_rfl⟩
    have hyU : y ∈ upperContourSetOn S R x :=
      mem_upperContourSetOn_iff.mpr ⟨hy.1, (hu y hy.1 x hx.1).mpr hxy⟩
    have hcomb := mem_upperContourSetOn_iff.mp (hconv x hx.1 hxU hyU ha hb hab)
    exact hx.2.trans ((hu (a • x + b • y) hcomb.1 x hx.1).mp hcomb.2)
  · have hxU : x ∈ upperContourSetOn S R y :=
      mem_upperContourSetOn_iff.mpr ⟨hx.1, (hu x hx.1 y hy.1).mpr hyx⟩
    have hyU : y ∈ upperContourSetOn S R y :=
      mem_upperContourSetOn_iff.mpr ⟨hy.1, (hu y hy.1 y hy.1).mpr le_rfl⟩
    have hcomb := mem_upperContourSetOn_iff.mp (hconv y hy.1 hxU hyU ha hb hab)
    exact hy.2.trans ((hu (a • x + b • y) hcomb.1 y hy.1).mp hcomb.2)

/-- Any relation represented on $S$ by a `QuasiconcaveOn` utility is convex on $S$. -/
lemma RepresentsPreferenceOn.isConvexPreferenceRelOn_of_quasiconcaveOn
    [AddCommMonoid E] [Module ℝ E] {S : Set E} {R : E → E → Prop} {u : E → ℝ}
    (hu : RepresentsPreferenceOn S R u) (hq : QuasiconcaveOn ℝ S u) :
    IsConvexPreferenceRelOn S R := by
  intro x hx
  have h_eq : upperContourSetOn S R x = {y ∈ S | u x ≤ u y} := by
    ext y
    simp only [mem_upperContourSetOn_iff, mem_sep_iff]
    exact and_congr_right fun hy ↦ hu y hy x hx
  rw [h_eq]
  exact hq (u x)

/-- If $S \subseteq E$ is convex and $u : E \to \mathbb{R}$ represents $R$ on $S$, then $R$ is
convex on $S$ if and only if $u$ is quasiconcave on $S$. -/
theorem RepresentsPreferenceOn.isConvexPreferenceRelOn_iff_quasiconcaveOn
    [AddCommMonoid E] [Module ℝ E] {S : Set E} {R : E → E → Prop} {u : E → ℝ}
    (hu : RepresentsPreferenceOn S R u) (hS : Convex ℝ S) :
    IsConvexPreferenceRelOn S R ↔ QuasiconcaveOn ℝ S u :=
  ⟨hu.quasiconcaveOn_of_isConvexPreferenceRelOn hS, hu.isConvexPreferenceRelOn_of_quasiconcaveOn⟩

/-- If $u : E \to \mathbb{R}$ represents $R$ on a real module $E$, then $R$ is convex on $E$ if and
only if $u$ is quasiconcave on `Set.univ`. -/
theorem RepresentsPreference.isConvexPreferenceRel_iff_quasiconcaveOn_univ
    [AddCommMonoid E] [Module ℝ E] {R : E → E → Prop} {u : E → ℝ}
    (hu : RepresentsPreference R u) : IsConvexPreferenceRel R ↔ QuasiconcaveOn ℝ univ u := by
  rw [← isConvexPreferenceRelOn_univ,
    (representsPreferenceOn_univ.mpr hu).isConvexPreferenceRelOn_iff_quasiconcaveOn convex_univ]

/-- A binary relation $R$ on an additive monoid $E$ with zero is additively monotone on
$S \subseteq E$ if $x + y \succ_R x$ for all $x, y \in S$ with $x + y \in S$ and $y \ne 0$. -/
def IsAddMonotonePreferenceRelOn [AddZeroClass E] (S : Set E) (R : E → E → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → y ≠ 0 → StrictPart R (x + y) x

/-- Definitional equality expanding `Order.IsAddMonotonePreferenceRelOn`. -/
lemma isAddMonotonePreferenceRelOn_def [AddZeroClass E] (S : Set E) (R : E → E → Prop) :
    IsAddMonotonePreferenceRelOn S R =
      ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → y ≠ 0 → StrictPart R (x + y) x := rfl

/-- Characterization of `Order.IsAddMonotonePreferenceRelOn` via strict preference under nonzero
additions remaining in $S$. -/
@[simp, grind =] lemma isAddMonotonePreferenceRelOn_iff [AddZeroClass E] {S : Set E}
    {R : E → E → Prop} :
    IsAddMonotonePreferenceRelOn S R ↔
      ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → y ≠ 0 → StrictPart R (x + y) x := Iff.rfl

/-- Every binary relation is vacuously additively monotone on the empty subset. -/
@[simp high] lemma isAddMonotonePreferenceRelOn_empty [AddZeroClass E] (R : E → E → Prop) :
    IsAddMonotonePreferenceRelOn ∅ R := fun _ hx ↦ False.elim hx

end ConvexityAndMonotonicity

section ConcreteWitnesses

/-- Joint positive and non-tautology witness on $\mathbb{R}$ for `RepresentsPreference`,
`IsPreferenceRel`, `IsContinuousPreferenceRel`, `IsSeqContinuousPreferenceRel`,
`IsConvexPreferenceRel`, and `IsPrefLowerSet`. -/
theorem exists_preferenceRel_witness_on_real :
    ∃ R : ℝ → ℝ → Prop, RepresentsPreference R id ∧ IsPreferenceRel R ∧
      IsContinuousPreferenceRel R ∧ IsSeqContinuousPreferenceRel R ∧ IsConvexPreferenceRel R ∧
      StrictPart R 1 0 ∧ ¬ StrictPart R 0 1 ∧ ¬ AntisymmRel R 1 0 ∧
      IsPrefLowerSet R (Iic 0) ∧ ¬ IsPrefLowerSet R (Ici 0) ∧
      ¬ RepresentsPreference R (fun x ↦ -x) := by
  let R : ℝ → ℝ → Prop := fun x y ↦ y ≤ x
  have hrep : RepresentsPreference R id := representsPreference_iff.mpr fun _ _ ↦ Iff.rfl
  have hpref : IsPreferenceRel R := hrep.isPreferenceRel
  have hcont : IsContinuousPreferenceRel R := hrep.isContinuousPreferenceRel continuous_id
  have hconv : IsConvexPreferenceRel R := isConvexPreferenceRel_iff.mpr fun x ↦ by
    have heq : upperContourSet R x = Ici x := by ext y; exact mem_upperContourSet_iff
    exact heq ▸ convex_Ici x
  refine ⟨R, hrep, hpref, hcont, hcont.isSeqContinuousPreferenceRel, hconv,
    ?_, ?_, ?_, hpref.isPrefLowerSet_lowerContourSet 0, ?_, ?_⟩
  · rw [hrep.strictPart_iff]; exact zero_lt_one
  · rw [hrep.strictPart_iff]; exact not_lt.mpr zero_le_one
  · rw [hrep.antisymmRel_iff]; exact one_ne_zero
  · intro h
    have hmem : (-1 : ℝ) ∈ Ici (0 : ℝ) := isPrefLowerSet_iff.mp h 0 (-1) (by norm_num [R]) le_rfl
    norm_num at hmem
  · intro h
    have hle := (representsPreference_iff.mp h 1 0).mp zero_le_one
    norm_num at hle

/-- Joint positive and non-tautology witness on $[0, \infty) \subset \mathbb{R}$ for
`RepresentsPreferenceOn`, `IsPreferenceRelOn`, `IsContinuousPreferenceRelOn`,
`IsSeqContinuousPreferenceRelOn`, `IsConvexPreferenceRelOn`, and `IsAddMonotonePreferenceRelOn`. -/
theorem exists_preferenceRelOn_witness_on_Ici :
    ∃ R : ℝ → ℝ → Prop, RepresentsPreferenceOn (Ici (0 : ℝ)) R id ∧
      IsPreferenceRelOn (Ici (0 : ℝ)) R ∧ IsContinuousPreferenceRelOn (Ici (0 : ℝ)) R ∧
      IsSeqContinuousPreferenceRelOn (Ici (0 : ℝ)) R ∧
      IsConvexPreferenceRelOn (Ici (0 : ℝ)) R ∧ IsAddMonotonePreferenceRelOn (Ici (0 : ℝ)) R ∧
      ¬ RepresentsPreferenceOn (Ici (0 : ℝ)) R (fun x ↦ -x) := by
  let R : ℝ → ℝ → Prop := fun x y ↦ y ≤ x
  have hrep : RepresentsPreferenceOn (Ici (0 : ℝ)) R id :=
    representsPreferenceOn_iff.mpr fun _ _ _ _ ↦ Iff.rfl
  have hcont : IsContinuousPreferenceRelOn (Ici (0 : ℝ)) R :=
    hrep.isContinuousPreferenceRelOn continuousOn_id
  have hconv : IsConvexPreferenceRelOn (Ici (0 : ℝ)) R := by
    rw [hrep.isConvexPreferenceRelOn_iff_quasiconcaveOn (convex_Ici 0)]
    exact Convex.quasiconcaveOn_of_convex_ge (convex_Ici 0) fun r ↦ convex_Ici r
  have hmono : IsAddMonotonePreferenceRelOn (Ici (0 : ℝ)) R := by
    refine isAddMonotonePreferenceRelOn_iff.mpr fun x _ y hy _ hy_ne ↦ ?_
    simp only [strictPart_iff, R]
    have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy_ne)
    exact ⟨by linarith, by linarith⟩
  refine ⟨R, hrep, hrep.isPreferenceRelOn, hcont, hcont.isSeqContinuousPreferenceRelOn, hconv,
    hmono, fun h ↦ ?_⟩
  have hle := (representsPreferenceOn_iff.mp h 1 zero_le_one 0 le_rfl).mp zero_le_one
  norm_num at hle

/-- Negative witness on $\mathbb{R}$ and $[0, \infty)$ showing that strict real inequality fails
`IsPreferenceRel`, `IsPreferenceRelOn`, `IsContinuousPreferenceRel`, `IsSeqContinuousPreferenceRel`,
`IsContinuousPreferenceRelOn`, and `IsSeqContinuousPreferenceRelOn`. -/
theorem exists_not_isPreferenceRel_and_not_continuous :
    ∃ R : ℝ → ℝ → Prop, ¬ IsPreferenceRel R ∧ ¬ IsPreferenceRelOn (Ici (0 : ℝ)) R ∧
      ¬ IsContinuousPreferenceRel R ∧ ¬ IsSeqContinuousPreferenceRel R ∧
      ¬ IsContinuousPreferenceRelOn (Ici (0 : ℝ)) R ∧
      ¬ IsSeqContinuousPreferenceRelOn (Ici (0 : ℝ)) R := by
  let R : ℝ → ℝ → Prop := fun x y ↦ y < x
  have hnc_on : ¬ IsContinuousPreferenceRelOn (Ici (0 : ℝ)) R := by
    rw [isContinuousPreferenceRelOn_iff_isSeqContinuousPreferenceRelOn,
      isSeqContinuousPreferenceRelOn_iff]
    rintro ⟨h₁, _⟩
    have hpos : ∀ k : ℕ, R ((1 : ℝ) / ((k : ℝ) + 1)) 0 := fun k ↦ by dsimp [R]; positivity
    exact lt_irrefl (0 : ℝ) (h₁ _ 0 0 (fun k ↦ (hpos k).le) le_rfl le_rfl
      tendsto_one_div_add_atTop_nhds_zero_nat hpos)
  have hnc : ¬ IsContinuousPreferenceRel R := by
    intro h
    have hU : upperContourSet R 0 = Ioi (0 : ℝ) := by ext y; exact mem_upperContourSet_iff
    have hclosed : IsClosed (Ioi (0 : ℝ)) := hU ▸ h.isClosed_upperContourSet 0
    have hmem : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact le_rfl
    exact lt_irrefl (0 : ℝ) (hclosed.closure_subset hmem)
  refine ⟨R, fun h ↦ lt_irrefl (0 : ℝ) (h.refl 0),
    fun h ↦ lt_irrefl (0 : ℝ) (h.refl (le_rfl : (0 : ℝ) ∈ Ici 0)), hnc,
    fun h ↦ hnc h.isContinuousPreferenceRel, hnc_on,
    fun h ↦ hnc_on h.isContinuousPreferenceRelOn⟩

/-- Negative witness showing that a continuous preference relation on $\mathbb{R}$ can have
nontrivial indifference on distinct elements while failing `IsConvexPreferenceRel` and
`IsConvexPreferenceRelOn`. -/
theorem exists_not_isConvexPreferenceRel :
    ∃ R : ℝ → ℝ → Prop, IsPreferenceRel R ∧ IsContinuousPreferenceRel R ∧
      AntisymmRel R 1 (-1) ∧ ¬ IsConvexPreferenceRel R ∧
      ¬ IsConvexPreferenceRelOn (univ : Set ℝ) R := by
  let R : ℝ → ℝ → Prop := fun x y ↦ y ^ 2 ≤ x ^ 2
  have hrep : RepresentsPreference R (fun x ↦ x ^ 2) :=
    representsPreference_iff.mpr fun _ _ ↦ Iff.rfl
  have hnconv : ¬ IsConvexPreferenceRel R := by
    intro h
    have h1 : (1 : ℝ) ∈ upperContourSet R 1 := mem_upperContourSet_iff.mpr le_rfl
    have hm1 : (-1 : ℝ) ∈ upperContourSet R 1 := mem_upperContourSet_iff.mpr (by norm_num)
    have h0 := isConvexPreferenceRel_iff.mp h 1 h1 hm1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [mem_upperContourSet_iff] at h0
    dsimp [R] at h0
    norm_num at h0
  refine ⟨R, hrep.isPreferenceRel, hrep.isContinuousPreferenceRel (continuous_pow 2),
    ⟨by dsimp [R]; norm_num, by dsimp [R]; norm_num⟩, hnconv, ?_⟩
  rw [isConvexPreferenceRelOn_univ]
  exact hnconv

/-- Negative witness showing that a preference relation on $[0, \infty)$ can fail
`IsAddMonotonePreferenceRelOn`. -/
theorem exists_not_isAddMonotonePreferenceRelOn :
    ∃ R : ℝ → ℝ → Prop, IsPreferenceRelOn (Ici (0 : ℝ)) R ∧
      ¬ IsAddMonotonePreferenceRelOn (Ici (0 : ℝ)) R := by
  let R : ℝ → ℝ → Prop := fun x y ↦ x ≤ y
  refine ⟨R, isPreferenceRel_le.isPreferenceRelOn (Ici 0), fun h ↦ ?_⟩
  have hstrict := strictPart_iff.mp
    (isAddMonotonePreferenceRelOn_iff.mp h 0 le_rfl 1 zero_le_one (by norm_num) one_ne_zero)
  dsimp [R] at hstrict
  linarith [hstrict.1]

end ConcreteWitnesses

end Order
