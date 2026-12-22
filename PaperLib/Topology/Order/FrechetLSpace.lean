module

public import PaperLib.Topology.FixedPoint.ExpansiveBase
public import Mathlib.Order.OrderDual
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Order.OrderClosed

/-!
# Fréchet $\mathcal{L}$-Spaces and Ordered $\mathcal{L}$-Metric Spaces

This module defines Fréchet $\mathcal{L}$-spaces (`FrechetLSpace`) via convergent sequences and a
limit operator closed under constant sequences and subsequences, together with upward, downward,
and two-sided order-regularity predicates (`FrechetLSpace.IsOrderedLUpSpace`,
`FrechetLSpace.IsOrderedLDownSpace`, `FrechetLSpace.IsOrderedLSpace`), the induced Fréchet
$\mathcal{L}$-space of a metric space (`FrechetLSpace.ofMetricSpace`), and the corresponding
ordered $\mathcal{L}$-metric space typeclasses (`Metric.IsOrderedLDownMetricSpace`,
`Metric.IsOrderedLUpMetricSpace`) bridged to `IsRegularOrderedSpace` and `OrderClosedTopology`.

## References

* Talat Nazir, Sergei Silvestrov, *Common end points of multivalued mappings in ordered metric
  spaces*, arXiv:2305.09570 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

universe u

/-- A Fréchet $\mathcal{L}$-space on a type `X`, consisting of a family of convergent sequences
`convSeq` and a limit operator `lim` such that every constant sequence converges to its constant
value and every subsequence of a convergent sequence converges to the same limit. -/
@[ext]
structure FrechetLSpace (X : Type u) where
  /-- The family of convergent sequences in `X`. -/
  convSeq : Set (ℕ → X)
  /-- The limit operator on convergent sequences. -/
  lim : convSeq → X
  /-- Every constant sequence is convergent. -/
  const_mem : ∀ x : X, (fun _ : ℕ ↦ x) ∈ convSeq
  /-- The limit of a constant sequence equals its constant value. -/
  lim_const : ∀ x : X, lim ⟨fun _ ↦ x, const_mem x⟩ = x
  /-- Every subsequence of a convergent sequence is convergent. -/
  subseq_mem : ∀ (s : convSeq) {φ : ℕ → ℕ}, StrictMono φ → (s.val ∘ φ) ∈ convSeq
  /-- Every subsequence of a convergent sequence has the same limit. -/
  lim_subseq : ∀ (s : convSeq) {φ : ℕ → ℕ} (hφ : StrictMono φ),
    lim ⟨s.val ∘ φ, subseq_mem s hφ⟩ = lim s

namespace FrechetLSpace

section Basic

/-- Sequential convergence `x n → a` in a Fréchet $\mathcal{L}$-space `L`. -/
def SeqTendsto {X : Type u} (L : FrechetLSpace X) (x : ℕ → X) (a : X) : Prop :=
  ∃ hx : x ∈ L.convSeq, L.lim ⟨x, hx⟩ = a

/-- Characterization of sequential convergence in a Fréchet $\mathcal{L}$-space. -/
@[grind =]
theorem seqTendsto_iff {X : Type u} (L : FrechetLSpace X) (x : ℕ → X) (a : X) :
    L.SeqTendsto x a ↔ ∃ hx : x ∈ L.convSeq, L.lim ⟨x, hx⟩ = a :=
  Iff.rfl

/-- Definitional equality expanding `L.SeqTendsto x a`. -/
theorem seqTendsto_def {X : Type u} (L : FrechetLSpace X) (x : ℕ → X) (a : X) :
    L.SeqTendsto x a = (∃ hx : x ∈ L.convSeq, L.lim ⟨x, hx⟩ = a) :=
  propext (seqTendsto_iff L x a)

/-- Uniqueness of limits in a Fréchet $\mathcal{L}$-space. -/
theorem SeqTendsto.unique {X : Type u} {L : FrechetLSpace X} {x : ℕ → X} {a b : X}
    (ha : L.SeqTendsto x a) (hb : L.SeqTendsto x b) : a = b := by
  rcases ha with ⟨hx, rfl⟩
  rcases hb with ⟨hx', rfl⟩
  rfl

/-- Every constant sequence converges to its constant value in a Fréchet $\mathcal{L}$-space. -/
@[simp]
theorem seqTendsto_const {X : Type u} (L : FrechetLSpace X) (x : X) :
    L.SeqTendsto (fun _ : ℕ ↦ x) x :=
  ⟨L.const_mem x, L.lim_const x⟩

/-- Every subsequence of a convergent sequence converges to the same limit. -/
theorem SeqTendsto.comp_strictMono {X : Type u} {L : FrechetLSpace X} {x : ℕ → X} {a : X}
    (hx : L.SeqTendsto x a) {φ : ℕ → ℕ} (hφ : StrictMono φ) : L.SeqTendsto (x ∘ φ) a := by
  rcases hx with ⟨hx, rfl⟩
  exact ⟨L.subseq_mem ⟨x, hx⟩ hφ, L.lim_subseq ⟨x, hx⟩ hφ⟩

/-- Shifting a convergent sequence by a constant index offset preserves its limit. -/
theorem SeqTendsto.add_const {X : Type u} {L : FrechetLSpace X} {x : ℕ → X} {a : X}
    (hx : L.SeqTendsto x a) (k : ℕ) : L.SeqTendsto (fun n ↦ x (n + k)) a :=
  hx.comp_strictMono fun _ _ h ↦ Nat.add_lt_add_right h k

end Basic

section Metric

/-- The canonical Fréchet $\mathcal{L}$-space induced by a metric space. -/
@[expose]
noncomputable def ofMetricSpace (X : Type u) [MetricSpace X] : FrechetLSpace X where
  convSeq := {x : ℕ → X | ∃ a : X, Tendsto x atTop (nhds a)}
  lim s := Classical.choose s.property
  const_mem x := ⟨x, tendsto_const_nhds⟩
  lim_const x :=
    tendsto_nhds_unique
      (Classical.choose_spec (⟨x, tendsto_const_nhds⟩ :
        ∃ a : X, Tendsto (fun _ : ℕ ↦ x) atTop (nhds a)))
      tendsto_const_nhds
  subseq_mem := fun s {_} hφ ↦
    ⟨Classical.choose s.property, (Classical.choose_spec s.property).comp hφ.tendsto_atTop⟩
  lim_subseq := fun s {_} hφ ↦
    tendsto_nhds_unique
      (Classical.choose_spec (⟨Classical.choose s.property,
        (Classical.choose_spec s.property).comp hφ.tendsto_atTop⟩ :
        ∃ a : X, Tendsto (s.val ∘ _) atTop (nhds a)))
      ((Classical.choose_spec s.property).comp hφ.tendsto_atTop)

/-- Sequential convergence in `FrechetLSpace.ofMetricSpace X` coincides with metric convergence. -/
@[simp]
theorem seqTendsto_ofMetricSpace_iff {X : Type u} [MetricSpace X] (x : ℕ → X) (a : X) :
    (ofMetricSpace X).SeqTendsto x a ↔ Tendsto x atTop (nhds a) := by
  constructor
  · rintro ⟨hx, rfl⟩
    exact Classical.choose_spec hx
  · intro ha
    have hx : x ∈ (ofMetricSpace X).convSeq := ⟨a, ha⟩
    exact ⟨hx, tendsto_nhds_unique (Classical.choose_spec hx) ha⟩

end Metric

section Ordered

/-- A partially ordered Fréchet $\mathcal{L}$-space is an *ordered $\mathcal{L}$-space* if the
underlying space is nonempty and pointwise inequality of $\mathcal{L}$-convergent sequences
passes to the limit. -/
def IsOrderedLSpace {X : Type u} [PartialOrder X] (L : FrechetLSpace X) : Prop :=
  Nonempty X ∧
    ∀ {x y : ℕ → X} {a b : X}, L.SeqTendsto x a → L.SeqTendsto y b → (∀ n, x n ≤ y n) → a ≤ b

/-- Characterization of `L.IsOrderedLSpace`. -/
@[grind =]
theorem isOrderedLSpace_iff {X : Type u} [PartialOrder X] (L : FrechetLSpace X) :
    L.IsOrderedLSpace ↔
      Nonempty X ∧
        ∀ {x y : ℕ → X} {a b : X},
          L.SeqTendsto x a → L.SeqTendsto y b → (∀ n, x n ≤ y n) → a ≤ b :=
  Iff.rfl

/-- Definitional equality expanding `L.IsOrderedLSpace`. -/
theorem isOrderedLSpace_def {X : Type u} [PartialOrder X] (L : FrechetLSpace X) :
    L.IsOrderedLSpace =
      (Nonempty X ∧
        ∀ {x y : ℕ → X} {a b : X},
          L.SeqTendsto x a → L.SeqTendsto y b → (∀ n, x n ≤ y n) → a ≤ b) :=
  propext (isOrderedLSpace_iff L)

/-- An ordered $\mathcal{L}$-space has a nonempty underlying space. -/
theorem IsOrderedLSpace.nonempty {X : Type u} [PartialOrder X] {L : FrechetLSpace X}
    (h : L.IsOrderedLSpace) : Nonempty X :=
  h.1

/-- A partially ordered Fréchet $\mathcal{L}$-space is *downward order-regular* if the underlying
space is nonempty and every antitone convergent sequence is bounded below by its limit. -/
def IsOrderedLDownSpace {X : Type u} [PartialOrder X] (L : FrechetLSpace X) : Prop :=
  Nonempty X ∧ ∀ {x : ℕ → X} {a : X}, Antitone x → L.SeqTendsto x a → ∀ n, a ≤ x n

/-- Characterization of `L.IsOrderedLDownSpace`. -/
@[grind =]
theorem isOrderedLDownSpace_iff {X : Type u} [PartialOrder X] (L : FrechetLSpace X) :
    L.IsOrderedLDownSpace ↔
      Nonempty X ∧ ∀ {x : ℕ → X} {a : X}, Antitone x → L.SeqTendsto x a → ∀ n, a ≤ x n :=
  Iff.rfl

/-- Definitional equality expanding `L.IsOrderedLDownSpace`. -/
theorem isOrderedLDownSpace_def {X : Type u} [PartialOrder X] (L : FrechetLSpace X) :
    L.IsOrderedLDownSpace =
      (Nonempty X ∧ ∀ {x : ℕ → X} {a : X}, Antitone x → L.SeqTendsto x a → ∀ n, a ≤ x n) :=
  propext (isOrderedLDownSpace_iff L)

/-- A downward order-regular Fréchet $\mathcal{L}$-space has a nonempty underlying space. -/
theorem IsOrderedLDownSpace.nonempty {X : Type u} [PartialOrder X] {L : FrechetLSpace X}
    (h : L.IsOrderedLDownSpace) : Nonempty X :=
  h.1

/-- A partially ordered Fréchet $\mathcal{L}$-space is *upward order-regular* if the underlying
space is nonempty and every monotone convergent sequence is bounded above by its limit. -/
def IsOrderedLUpSpace {X : Type u} [PartialOrder X] (L : FrechetLSpace X) : Prop :=
  Nonempty X ∧ ∀ {x : ℕ → X} {a : X}, Monotone x → L.SeqTendsto x a → ∀ n, x n ≤ a

/-- Characterization of `L.IsOrderedLUpSpace`. -/
@[grind =]
theorem isOrderedLUpSpace_iff {X : Type u} [PartialOrder X] (L : FrechetLSpace X) :
    L.IsOrderedLUpSpace ↔
      Nonempty X ∧ ∀ {x : ℕ → X} {a : X}, Monotone x → L.SeqTendsto x a → ∀ n, x n ≤ a :=
  Iff.rfl

/-- Definitional equality expanding `L.IsOrderedLUpSpace`. -/
theorem isOrderedLUpSpace_def {X : Type u} [PartialOrder X] (L : FrechetLSpace X) :
    L.IsOrderedLUpSpace =
      (Nonempty X ∧ ∀ {x : ℕ → X} {a : X}, Monotone x → L.SeqTendsto x a → ∀ n, x n ≤ a) :=
  propext (isOrderedLUpSpace_iff L)

/-- An upward order-regular Fréchet $\mathcal{L}$-space has a nonempty underlying space. -/
theorem IsOrderedLUpSpace.nonempty {X : Type u} [PartialOrder X] {L : FrechetLSpace X}
    (h : L.IsOrderedLUpSpace) : Nonempty X :=
  h.1

/-- Every ordered $\mathcal{L}$-space is downward order-regular. -/
theorem IsOrderedLSpace.isOrderedLDownSpace {X : Type u} [PartialOrder X]
    {L : FrechetLSpace X} (h : L.IsOrderedLSpace) : L.IsOrderedLDownSpace :=
  ⟨h.1, fun hanti htend n ↦
    h.2 (htend.add_const n) (L.seqTendsto_const _) fun k ↦ hanti (Nat.le_add_left n k)⟩

/-- Every ordered $\mathcal{L}$-space is upward order-regular. -/
theorem IsOrderedLSpace.isOrderedLUpSpace {X : Type u} [PartialOrder X]
    {L : FrechetLSpace X} (h : L.IsOrderedLSpace) : L.IsOrderedLUpSpace :=
  ⟨h.1, fun hmono htend n ↦
    h.2 (L.seqTendsto_const _) (htend.add_const n) fun k ↦ hmono (Nat.le_add_left n k)⟩

/-- Stepwise characterization of `L.IsOrderedLDownSpace` via adjacent-term inequalities. -/
theorem isOrderedLDownSpace_iff_succ {X : Type u} [PartialOrder X] (L : FrechetLSpace X) :
    L.IsOrderedLDownSpace ↔
      Nonempty X ∧
        ∀ {x : ℕ → X} {a : X}, (∀ n, x (n + 1) ≤ x n) → L.SeqTendsto x a → ∀ n, a ≤ x n :=
  ⟨fun h ↦ ⟨h.1, fun hsucc htend n ↦ h.2 (antitone_nat_of_succ_le hsucc) htend n⟩,
    fun h ↦ ⟨h.1, fun hanti htend n ↦ h.2 (fun k ↦ hanti (Nat.le_succ k)) htend n⟩⟩

/-- Stepwise characterization of `L.IsOrderedLUpSpace` via adjacent-term inequalities. -/
theorem isOrderedLUpSpace_iff_succ {X : Type u} [PartialOrder X] (L : FrechetLSpace X) :
    L.IsOrderedLUpSpace ↔
      Nonempty X ∧
        ∀ {x : ℕ → X} {a : X}, (∀ n, x n ≤ x (n + 1)) → L.SeqTendsto x a → ∀ n, x n ≤ a :=
  ⟨fun h ↦ ⟨h.1, fun hsucc htend n ↦ h.2 (monotone_nat_of_le_succ hsucc) htend n⟩,
    fun h ↦ ⟨h.1, fun hmono htend n ↦ h.2 (fun k ↦ hmono (Nat.le_succ k)) htend n⟩⟩

/-- Any nonempty metric space with order-closed topology induces an ordered $\mathcal{L}$-space. -/
theorem isOrderedLSpace_ofMetricSpace (X : Type u) [MetricSpace X] [PartialOrder X]
    [OrderClosedTopology X] [Nonempty X] :
    (ofMetricSpace X).IsOrderedLSpace := by
  refine ⟨inferInstance, fun hx hy hxy ↦ ?_⟩
  rw [seqTendsto_ofMetricSpace_iff] at hx hy
  exact le_of_tendsto_of_tendsto hx hy (Eventually.of_forall hxy)

end Ordered

end FrechetLSpace

namespace Metric

/-- A metric partial order is *downward order-regular* if it is nonempty and every antitone
convergent sequence is bounded below by its limit. -/
class IsOrderedLDownMetricSpace (X : Type*) [MetricSpace X] [PartialOrder X] : Prop where
  /-- The underlying space is nonempty. -/
  nonempty : Nonempty X
  /-- Every term of an antitone convergent sequence is bounded below by the limit. -/
  le_of_tendsto_antitone :
    ∀ {x : ℕ → X} {a : X}, Antitone x → Tendsto x atTop (nhds a) → ∀ n, a ≤ x n

/-- A metric partial order is *upward order-regular* if it is nonempty and every monotone
convergent sequence is bounded above by its limit. -/
class IsOrderedLUpMetricSpace (X : Type*) [MetricSpace X] [PartialOrder X] : Prop where
  /-- The underlying space is nonempty. -/
  nonempty : Nonempty X
  /-- Every term of a monotone convergent sequence is bounded above by the limit. -/
  le_of_tendsto_monotone :
    ∀ {x : ℕ → X} {a : X}, Monotone x → Tendsto x atTop (nhds a) → ∀ n, x n ≤ a

/-- Explicit-type projection for the nonemptiness of a downward order-regular metric space. -/
theorem IsOrderedLDownMetricSpace.nonempty' (X : Type*) [MetricSpace X] [PartialOrder X]
    [IsOrderedLDownMetricSpace X] : Nonempty X :=
  IsOrderedLDownMetricSpace.nonempty

/-- Explicit-type projection for the nonemptiness of an upward order-regular metric space. -/
theorem IsOrderedLUpMetricSpace.nonempty' (X : Type*) [MetricSpace X] [PartialOrder X]
    [IsOrderedLUpMetricSpace X] : Nonempty X :=
  IsOrderedLUpMetricSpace.nonempty

/-- Equivalence between `IsOrderedLDownMetricSpace X` and downward order-regularity of the
induced Fréchet $\mathcal{L}$-space `FrechetLSpace.ofMetricSpace X`. -/
theorem isOrderedLDownMetricSpace_iff_ofMetricSpace (X : Type*) [MetricSpace X] [PartialOrder X] :
    IsOrderedLDownMetricSpace X ↔ (FrechetLSpace.ofMetricSpace X).IsOrderedLDownSpace := by
  simp only [FrechetLSpace.isOrderedLDownSpace_iff, FrechetLSpace.seqTendsto_ofMetricSpace_iff]
  exact ⟨fun h ↦ ⟨h.nonempty, h.le_of_tendsto_antitone⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Equivalence between `IsOrderedLUpMetricSpace X` and upward order-regularity of the induced
Fréchet $\mathcal{L}$-space `FrechetLSpace.ofMetricSpace X`. -/
theorem isOrderedLUpMetricSpace_iff_ofMetricSpace (X : Type*) [MetricSpace X] [PartialOrder X] :
    IsOrderedLUpMetricSpace X ↔ (FrechetLSpace.ofMetricSpace X).IsOrderedLUpSpace := by
  simp only [FrechetLSpace.isOrderedLUpSpace_iff, FrechetLSpace.seqTendsto_ofMetricSpace_iff]
  exact ⟨fun h ↦ ⟨h.nonempty, h.le_of_tendsto_monotone⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- On a nonempty metric partial order, `IsOrderedLUpMetricSpace X` is equivalent to
`IsRegularOrderedSpace X`. -/
theorem isOrderedLUpMetricSpace_iff_isRegularOrderedSpace (X : Type*) [MetricSpace X]
    [PartialOrder X] [Nonempty X] :
    IsOrderedLUpMetricSpace X ↔ IsRegularOrderedSpace X := by
  rw [isRegularOrderedSpace_iff]
  exact ⟨fun h ↦ h.le_of_tendsto_monotone, fun h ↦ ⟨inferInstance, h⟩⟩

/-- On a nonempty metric partial order, `IsOrderedLDownMetricSpace X` is equivalent to
`IsRegularOrderedSpace Xᵒᵈ`. -/
theorem isOrderedLDownMetricSpace_iff_isRegularOrderedSpace_orderDual (X : Type*)
    [MetricSpace X] [PartialOrder X] [Nonempty X] :
    IsOrderedLDownMetricSpace X ↔ IsRegularOrderedSpace Xᵒᵈ := by
  rw [isRegularOrderedSpace_iff]
  constructor
  · intro h x a hmono htend n
    exact h.le_of_tendsto_antitone (x := fun k ↦ OrderDual.ofDual (x k))
      (a := OrderDual.ofDual a) hmono htend n
  · intro h
    refine ⟨inferInstance, fun {x} {a} hanti htend n ↦ ?_⟩
    exact h (x := fun k ↦ OrderDual.toDual (x k)) (a := OrderDual.toDual a) hanti htend n

/-- Every nonempty metric partial order with order-closed topology is downward order-regular. -/
instance (priority := 100) IsOrderedLDownMetricSpace.of_orderClosedTopology
    (X : Type*) [MetricSpace X] [PartialOrder X] [OrderClosedTopology X] [Nonempty X] :
    IsOrderedLDownMetricSpace X where
  nonempty := inferInstance
  le_of_tendsto_antitone {_ _} hanti htend n :=
    le_of_tendsto htend (eventually_atTop.mpr ⟨n, fun _ hk ↦ hanti hk⟩)

/-- Every nonempty metric partial order with order-closed topology is upward order-regular. -/
instance (priority := 100) IsOrderedLUpMetricSpace.of_orderClosedTopology
    (X : Type*) [MetricSpace X] [PartialOrder X] [OrderClosedTopology X] [Nonempty X] :
    IsOrderedLUpMetricSpace X where
  nonempty := inferInstance
  le_of_tendsto_monotone {_ _} hmono htend n :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨n, fun _ hk ↦ hmono hk⟩)

/-- Order duality transfers upward order-regularity on `X` to downward order-regularity on
`Xᵒᵈ`. -/
scoped instance instIsOrderedLDownMetricSpaceOrderDual (X : Type*) [MetricSpace X]
    [PartialOrder X] [IsOrderedLUpMetricSpace X] :
    IsOrderedLDownMetricSpace Xᵒᵈ where
  nonempty := (IsOrderedLUpMetricSpace.nonempty' X).map OrderDual.toDual
  le_of_tendsto_antitone {x} {a} hanti htend n :=
    IsOrderedLUpMetricSpace.le_of_tendsto_monotone
      (x := fun k ↦ OrderDual.ofDual (x k)) (a := OrderDual.ofDual a) hanti htend n

/-- Order duality transfers downward order-regularity on `X` to upward order-regularity on
`Xᵒᵈ`. -/
scoped instance instIsOrderedLUpMetricSpaceOrderDual (X : Type*) [MetricSpace X]
    [PartialOrder X] [IsOrderedLDownMetricSpace X] :
    IsOrderedLUpMetricSpace Xᵒᵈ where
  nonempty := (IsOrderedLDownMetricSpace.nonempty' X).map OrderDual.toDual
  le_of_tendsto_monotone {x} {a} hmono htend n :=
    IsOrderedLDownMetricSpace.le_of_tendsto_antitone
      (x := fun k ↦ OrderDual.ofDual (x k)) (a := OrderDual.ofDual a) hmono htend n

end Metric
