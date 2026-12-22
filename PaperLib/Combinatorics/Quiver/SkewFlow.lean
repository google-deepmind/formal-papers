module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Group.ContinuousInv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order

/-!
# Skew-Symmetric Flow Rounding on Locally Finite Quivers

This module formalizes skew-symmetric flows, vertex divergences, and the integer rounding theorem
for real skew-symmetric flows with integer vertex divergences on arbitrary locally finite quivers
equipped with an involutive arrow reversal (`Quiver.HasInvolutiveReverse`), together with its
specialization to locally finite `SimpleGraph`s and concrete nontrivial positive and sharpness
witnesses.

Given a locally finite quiver `V` with involutive arrow reversal, integer vertex targets
`R : V → ℤ`, and a real skew-symmetric flow `p` with divergence `R`, there exists an integer
skew-symmetric flow `t` with the exact same vertex divergence `R` satisfying
`⌊p e⌋ ≤ t e ≤ ⌈p e⌉` (hence `t e ∈ {⌊p e⌋, ⌊p e⌋ + 1}`, `|(t e : ℝ) - p e| < 1`, and
`|(t e : ℝ)| ≤ |p e| + 1`) on every arrow `e`.

The proof proceeds in two stages:
1. On a finite quiver, strong induction on the number of non-integer arrows eliminates non-integer
   self-loop pairs directly and otherwise finds a non-backtracking vertex-simple (or parallel-edge
   `2`-cycle) closed walk of non-integer arrows along which shifting by the minimal fractional part
   preserves skew-symmetry, vertex divergences, and `[⌊p e⌋, ⌈p e⌉]` bounds while turning at least
   one pair of opposite arrows into integers.
2. On an arbitrary locally finite quiver (without any countability hypothesis), collapsing the
   complement of each finite vertex subset `S : Finset V` to a single exterior vertex produces a
   finite quiver whose rounded flow extends globally to a skew-symmetric integer flow inside
   `Π e : Quiver.Total V, Set.Icc ⌊p e.hom⌋ ⌈p e.hom⌉` matching `R` on `S`; Tychonoff compactness
   then yields a global integer skew-symmetric flow matching `R` at every vertex.

## Main declarations

* `Quiver.IsSkewFlow`, `Quiver.isSkewFlow_def`, `Quiver.isSkewFlow_iff`,
  `Quiver.IsSkewFlow.apply_eq_zero_of_reverse_eq`, `Quiver.IsSkewFlow.zero`,
  `Quiver.IsSkewFlow.neg`, `Quiver.isSkewFlow_neg_iff`, `Quiver.IsSkewFlow.add`,
  `Quiver.IsSkewFlow.sub`, `Quiver.IsSkewFlow.map`, `Quiver.IsSkewFlow.sum_divergence_eq_zero`.
* `Quiver.HasVertexDivergence`, `Quiver.hasVertexDivergence_def`,
  `Quiver.hasVertexDivergence_iff`, `Quiver.HasVertexDivergence.zero`,
  `Quiver.HasVertexDivergence.neg`, `Quiver.hasVertexDivergence_neg_iff`,
  `Quiver.HasVertexDivergence.add`, `Quiver.HasVertexDivergence.sub`,
  `Quiver.HasVertexDivergence.map`.
* `Quiver.exists_int_isSkewFlow_of_finite`: integer rounding of real skew-symmetric flows on
  finite quivers with involutive arrow reversal.
* `Quiver.exists_int_isSkewFlow_bounds`: integer rounding of real skew-symmetric flows on
  arbitrary locally finite quivers with involutive arrow reversal.
* `Quiver.exists_int_isSkewFlow_floor_or_floor_add_one`: corollary yielding
  `t e = ⌊p e⌋ ∨ t e = ⌊p e⌋ + 1`, `|(t e : ℝ) - p e| < 1`, and `|(t e : ℝ)| ≤ |p e| + 1`.
* `SimpleGraph.exists_int_skewFlow_bounds`, `SimpleGraph.exists_int_skewFlow_neighborFinset`:
  specializations to locally finite simple graphs.
* `Quiver.SymTriangleQuiver`, `Quiver.SymTriangleQuiver.exists_int_rounding_zero_div`,
  `Quiver.SymTriangleQuiver.exists_int_rounding_nonzero_div`, `Quiver.SymTwoVertexQuiver`,
  `Quiver.SymTwoVertexQuiver.not_exists_int_skewFlow_half_div`: nontrivial positive rounding
  witnesses and integrality-sharpness counterexample.

## References

* A. Dudko, S. Favorov, *A new description of uniformly spread discrete sets*, arXiv:2510.11061
  (2025) (source licensed under CC0 1.0).
-/

universe u v w w'

@[expose] public section

namespace Quiver

/-! ### 1. Skew-symmetric flows and vertex divergences -/

section SkewFlowDefs

variable {V : Type u} [Quiver.{v} V] [HasReverse V]

/-- A labelling `p` of arrows in a quiver with arrow reversal is a *skew-symmetric flow*
if `p (reverse e) = -p e` for every arrow `e`. -/
def IsSkewFlow {M : Type w} [Neg M] (p : ∀ ⦃a b : V⦄, (a ⟶ b) → M) : Prop :=
  ∀ ⦃a b : V⦄ (e : a ⟶ b), p (reverse e) = -p e

/-- Defining equation for `Quiver.IsSkewFlow`. -/
lemma isSkewFlow_def {M : Type w} [Neg M] (p : ∀ ⦃a b : V⦄, (a ⟶ b) → M) :
    IsSkewFlow p = (∀ ⦃a b : V⦄ (e : a ⟶ b), p (reverse e) = -p e) := rfl

/-- Characterization of `Quiver.IsSkewFlow`. -/
theorem isSkewFlow_iff {M : Type w} [Neg M] {p : ∀ ⦃a b : V⦄, (a ⟶ b) → M} :
    IsSkewFlow p ↔ ∀ ⦃a b : V⦄ (e : a ⟶ b), p (reverse e) = -p e := Iff.rfl

/-- A skew-symmetric flow into a torsion-free additive group vanishes on any arrow fixed by
`Quiver.reverse`. -/
theorem IsSkewFlow.apply_eq_zero_of_reverse_eq {M : Type w} [AddGroup M] [IsAddTorsionFree M]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → M} (hp : IsSkewFlow p) {a : V} {e : a ⟶ a}
    (he : reverse e = e) : p e = 0 := by
  have h : p e = -p e := by simpa [he] using hp e
  have h2 : (2 : ℤ) • p e = 0 := by
    rw [two_zsmul]
    conv_lhs => rhs; rw [h]
    exact add_neg_cancel (p e)
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (by decide : (2 : ℤ) ≠ 0)).mp h2

/-- The identically zero labelling is a skew-symmetric flow. -/
@[simp]
theorem IsSkewFlow.zero {M : Type w} [SubNegZeroMonoid M] :
    IsSkewFlow (V := V) (fun ⦃_ _⦄ _ ↦ (0 : M)) := fun _ _ _ ↦ neg_zero.symm

/-- Pointwise negation preserves skew-symmetric flows. -/
theorem IsSkewFlow.neg {M : Type w} [Neg M] {p : ∀ ⦃a b : V⦄, (a ⟶ b) → M}
    (hp : IsSkewFlow p) : IsSkewFlow (fun ⦃_ _⦄ e ↦ -p e) :=
  fun _ _ e ↦ congrArg Neg.neg (hp e)

/-- Pointwise negation reflects and preserves skew-symmetric flows in an involutive negation
structure. -/
@[simp]
theorem isSkewFlow_neg_iff {M : Type w} [InvolutiveNeg M] {p : ∀ ⦃a b : V⦄, (a ⟶ b) → M} :
    IsSkewFlow (fun ⦃_ _⦄ e ↦ -p e) ↔ IsSkewFlow p :=
  ⟨fun hp _ _ e ↦ neg_inj.mp (hp e), IsSkewFlow.neg⟩

/-- Pointwise addition preserves skew-symmetric flows. -/
theorem IsSkewFlow.add {M : Type w} [AddCommGroup M] {p q : ∀ ⦃a b : V⦄, (a ⟶ b) → M}
    (hp : IsSkewFlow p) (hq : IsSkewFlow q) : IsSkewFlow (fun ⦃_ _⦄ e ↦ p e + q e) :=
  fun _ _ e ↦ by dsimp only; rw [hp e, hq e, neg_add]

/-- Pointwise subtraction preserves skew-symmetric flows. -/
theorem IsSkewFlow.sub {M : Type w} [AddCommGroup M] {p q : ∀ ⦃a b : V⦄, (a ⟶ b) → M}
    (hp : IsSkewFlow p) (hq : IsSkewFlow q) : IsSkewFlow (fun ⦃_ _⦄ e ↦ p e - q e) :=
  fun _ _ e ↦ by dsimp only; rw [hp e, hq e, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, neg_sub]

/-- Post-composition by an additive group homomorphism preserves skew-symmetric flows. -/
theorem IsSkewFlow.map {M : Type w} {N : Type w'} [AddGroup M] [AddGroup N]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → M} (hp : IsSkewFlow p) (f : M →+ N) :
    IsSkewFlow (fun ⦃_ _⦄ e ↦ f (p e)) :=
  fun _ _ e ↦ by dsimp only; rw [hp e, map_neg]

end SkewFlowDefs

section VertexDivergenceDefs

variable {V : Type u} [Quiver.{v} V] [∀ a : V, Fintype (Star a)]

/-- A labelling `p` of arrows in a locally finite quiver has *vertex divergence* `R : V → M` if
the outgoing sum `∑ e : Quiver.Star a, p e.2` equals `R a` at every vertex `a`. -/
def HasVertexDivergence {M : Type w} [AddCommMonoid M]
    (p : ∀ ⦃a b : V⦄, (a ⟶ b) → M) (R : V → M) : Prop :=
  ∀ a : V, ∑ e : Star a, p e.2 = R a

/-- Defining equation for `Quiver.HasVertexDivergence`. -/
lemma hasVertexDivergence_def {M : Type w} [AddCommMonoid M]
    (p : ∀ ⦃a b : V⦄, (a ⟶ b) → M) (R : V → M) :
    HasVertexDivergence p R = (∀ a : V, ∑ e : Star a, p e.2 = R a) := rfl

/-- Characterization of `Quiver.HasVertexDivergence`. -/
theorem hasVertexDivergence_iff {M : Type w} [AddCommMonoid M]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → M} {R : V → M} :
    HasVertexDivergence p R ↔ ∀ a : V, ∑ e : Star a, p e.2 = R a := Iff.rfl

/-- The identically zero labelling has zero vertex divergence. -/
@[simp]
theorem HasVertexDivergence.zero {M : Type w} [AddCommMonoid M] :
    HasVertexDivergence (V := V) (fun ⦃_ _⦄ _ ↦ (0 : M)) (fun _ ↦ 0) :=
  fun _ ↦ Finset.sum_const_zero

/-- Pointwise negation negates vertex divergence. -/
theorem HasVertexDivergence.neg {M : Type w} [AddCommGroup M]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → M} {R : V → M} (hp : HasVertexDivergence p R) :
    HasVertexDivergence (fun ⦃_ _⦄ e ↦ -p e) (fun a ↦ -R a) :=
  fun a ↦ by dsimp only; rw [Finset.sum_neg_distrib, hp a]

/-- Pointwise negation reflects and preserves vertex divergences in an additive commutative
group. -/
@[simp]
theorem hasVertexDivergence_neg_iff {M : Type w} [AddCommGroup M]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → M} {R : V → M} :
    HasVertexDivergence (fun ⦃_ _⦄ e ↦ -p e) (fun a ↦ -R a) ↔ HasVertexDivergence p R :=
  ⟨fun hp a ↦ neg_inj.mp (by rw [← Finset.sum_neg_distrib]; exact hp a), HasVertexDivergence.neg⟩

/-- Pointwise addition adds vertex divergences. -/
theorem HasVertexDivergence.add {M : Type w} [AddCommMonoid M]
    {p q : ∀ ⦃a b : V⦄, (a ⟶ b) → M} {R₁ R₂ : V → M}
    (hp : HasVertexDivergence p R₁) (hq : HasVertexDivergence q R₂) :
    HasVertexDivergence (fun ⦃_ _⦄ e ↦ p e + q e) (fun a ↦ R₁ a + R₂ a) :=
  fun a ↦ by dsimp only; rw [Finset.sum_add_distrib, hp a, hq a]

/-- Pointwise subtraction subtracts vertex divergences. -/
theorem HasVertexDivergence.sub {M : Type w} [AddCommGroup M]
    {p q : ∀ ⦃a b : V⦄, (a ⟶ b) → M} {R₁ R₂ : V → M}
    (hp : HasVertexDivergence p R₁) (hq : HasVertexDivergence q R₂) :
    HasVertexDivergence (fun ⦃_ _⦄ e ↦ p e - q e) (fun a ↦ R₁ a - R₂ a) :=
  fun a ↦ by dsimp only; rw [Finset.sum_sub_distrib, hp a, hq a]

/-- Post-composition by an additive monoid homomorphism maps vertex divergences. -/
theorem HasVertexDivergence.map {M : Type w} {N : Type w'} [AddCommMonoid M] [AddCommMonoid N]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → M} {R : V → M} (hp : HasVertexDivergence p R) (f : M →+ N) :
    HasVertexDivergence (fun ⦃_ _⦄ e ↦ f (p e)) (fun a ↦ f (R a)) :=
  fun a ↦ by dsimp only; rw [← map_sum, hp a]

end VertexDivergenceDefs

end Quiver

end

namespace Quiver

/-! ### 2. Internal total-arrow utilities and finite divergence balance -/

section TotalHelpers

variable (V : Type u) [Quiver.{v} V]

private def totalEquivSigmaStar : Total V ≃ Σ a : V, Star a where
  toFun e := ⟨e.left, ⟨e.right, e.hom⟩⟩
  invFun e := ⟨e.1, e.2.1, e.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def totalReverse [HasInvolutiveReverse V] : Total V ≃ Total V where
  toFun e := ⟨e.right, e.left, reverse e.hom⟩
  invFun e := ⟨e.right, e.left, reverse e.hom⟩
  left_inv e := by cases e; simp
  right_inv e := by cases e; simp

private lemma totalReverse_apply [HasInvolutiveReverse V] (e : Total V) :
    totalReverse V e = ⟨e.right, e.left, reverse e.hom⟩ := rfl

private lemma totalReverse_totalReverse [HasInvolutiveReverse V] (e : Total V) :
    totalReverse V (totalReverse V e) = e := (totalReverse V).left_inv e

private lemma eq_of_total_mk_eq {V : Type u} [Quiver.{v} V] {a b : V} {f g : a ⟶ b}
    (h : (⟨a, b, f⟩ : Total V) = ⟨a, b, g⟩) : f = g := by
  cases h; rfl

private lemma star_eq_of_total_eq {V : Type u} [Quiver.{v} V] {a : V} {s₁ s₂ : Star a}
    (h : (⟨a, s₁.1, s₁.2⟩ : Total V) = ⟨a, s₂.1, s₂.2⟩) : s₁ = s₂ := by
  rcases s₁ with ⟨b₁, f₁⟩; rcases s₂ with ⟨b₂, f₂⟩; cases h; rfl

private lemma total_mk_eq_of_left_eq {V : Type u} [Quiver.{v} V] {e : Total V} {a : V}
    (h : e.left = a) : (⟨a, e.right, h ▸ e.hom⟩ : Total V) = e := by
  cases e; subst h; rfl

/-- On a finite quiver with involutive arrow reversal, the divergences of any skew-symmetric flow
into a torsion-free additive commutative group sum to zero. -/
public theorem IsSkewFlow.sum_divergence_eq_zero {V : Type u} [Quiver.{v} V]
    [HasInvolutiveReverse V] [Fintype V] [∀ a : V, Fintype (Star a)]
    {M : Type w} [AddCommGroup M] [IsAddTorsionFree M]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → M} {R : V → M}
    (hp : IsSkewFlow p) (hdiv : HasVertexDivergence p R) :
    ∑ a : V, R a = 0 := by
  let _ : Fintype (Total V) := Fintype.ofEquiv (Σ a : V, Star a) (totalEquivSigmaStar V).symm
  have hsum : ∑ a : V, R a = ∑ e : Total V, p e.hom := by
    calc ∑ a : V, R a = ∑ a : V, ∑ s : Star a, p s.2 :=
          Finset.sum_congr rfl fun a _ ↦ (hdiv a).symm
      _ = ∑ x : (Σ a : V, Star a), p x.2.2 :=
          (Fintype.sum_sigma fun x : (Σ a : V, Star a) ↦ p x.2.2).symm
      _ = ∑ e : Total V, p e.hom :=
          Fintype.sum_equiv (totalEquivSigmaStar V).symm _ _ fun _ ↦ rfl
  have hneg : ∑ e : Total V, p e.hom = -(∑ e : Total V, p e.hom) := by
    calc ∑ e : Total V, p e.hom
        = ∑ e : Total V, p (totalReverse V e).hom :=
          (Fintype.sum_equiv (totalReverse V) _ _ fun _ ↦ rfl).symm
      _ = ∑ e : Total V, -p e.hom := Finset.sum_congr rfl fun e _ ↦ hp e.hom
      _ = -(∑ e : Total V, p e.hom) := Finset.sum_neg_distrib (f := fun e : Total V ↦ p e.hom)
  have h2 : (2 : ℤ) • (∑ a : V, R a) = 0 := by
    rw [hsum, two_zsmul]
    conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel _
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (by decide : (2 : ℤ) ≠ 0)).mp h2

end TotalHelpers

/-! ### 3. Finite quiver rounding -/

section FiniteRounding

private lemma int_cast_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ((∑ i ∈ s, f i : ℤ) : ℝ) = ∑ i ∈ s, (f i : ℝ) :=
  map_sum (Int.castAddHom ℝ) f s

private lemma fract_neg_eq_zero_iff (x : ℝ) : Int.fract (-x) = 0 ↔ Int.fract x = 0 := by
  rw [Int.fract_eq_zero_iff, Int.fract_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩⟩

private lemma fract_eq_zero_iff_floor_eq (x : ℝ) : Int.fract x = 0 ↔ (⌊x⌋ : ℝ) = x := by
  rw [Int.fract, sub_eq_zero, eq_comm]

private lemma floor_le_and_le_ceil_bounds {x : ℝ} {k : ℤ} (hlo : ⌊x⌋ ≤ k) (hhi : k ≤ ⌈x⌉) :
    (k = ⌊x⌋ ∨ k = ⌊x⌋ + 1) ∧ |(k : ℝ) - x| < 1 ∧ |(k : ℝ)| ≤ |x| + 1 := by
  have hceil_le : ⌈x⌉ ≤ ⌊x⌋ + 1 := by
    rw [Int.ceil_le]; push_cast; exact (Int.lt_floor_add_one x).le
  have hlt1 : |(k : ℝ) - x| < 1 := by
    rw [abs_lt]
    have h1 : (⌊x⌋ : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hlo
    have h2 : (k : ℝ) ≤ (⌈x⌉ : ℝ) := Int.cast_le.mpr hhi
    have h3 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have h4 : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
    constructor <;> linarith
  have habs : |(k : ℝ)| ≤ |x| + 1 := by
    have htri : |(k : ℝ) - x + x| ≤ |(k : ℝ) - x| + |x| := abs_add_le _ _
    rw [sub_add_cancel] at htri; linarith
  exact ⟨by omega, hlt1, habs⟩

variable {V : Type u} [Quiver.{v} V] [HasInvolutiveReverse V]

omit [HasInvolutiveReverse V] in
/-- If a vertex has integer divergence and an outgoing arrow with non-integer flow, then it has
a second distinct outgoing arrow with non-integer flow. -/
private lemma exists_other_nonInt_out [∀ a : V, Fintype (Star a)]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ} {R : V → ℤ}
    (hdiv : HasVertexDivergence p (fun a ↦ (R a : ℝ)))
    (e : Total V) (he : Int.fract (p e.hom) ≠ 0) :
    ∃ e' : Total V, e'.left = e.left ∧ e' ≠ e ∧ Int.fract (p e'.hom) ≠ 0 := by
  classical
  by_contra hnone; push Not at hnone
  let s₀ : Star e.left := ⟨e.right, e.hom⟩
  have hall : ∀ s ∈ Finset.univ.erase s₀, (⌊p s.2⌋ : ℝ) = p s.2 := fun s hs ↦ by
    have hne : (⟨e.left, s.1, s.2⟩ : Total V) ≠ e := fun heq ↦
      (Finset.mem_erase.mp hs).1 (star_eq_of_total_eq (by cases e; exact heq))
    exact (fract_eq_zero_iff_floor_eq _).mp (hnone ⟨e.left, s.1, s.2⟩ rfl hne)
  have hsum : p e.hom + ∑ s ∈ Finset.univ.erase s₀, p s.2 = (R e.left : ℝ) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun s : Star e.left ↦ p s.2) (Finset.mem_univ s₀)
    rwa [hdiv e.left] at h1
  have hrest : ∑ s ∈ Finset.univ.erase s₀, p s.2 =
      ((∑ s ∈ Finset.univ.erase s₀, ⌊p s.2⌋ : ℤ) : ℝ) := by
    rw [int_cast_sum]
    exact Finset.sum_congr rfl fun s hs ↦ (hall s hs).symm
  exact he (Int.fract_eq_zero_iff.mpr ⟨R e.left - ∑ s ∈ Finset.univ.erase s₀, ⌊p s.2⌋, by
    push_cast; linarith⟩)

/-- In a finite quiver with no non-integer self-loops, every non-integer arrow yields a closed
non-backtracking cycle of non-integer arrows whose vertices are pairwise distinct and whose arrows
are disjoint from their own reverses. -/
private lemma exists_simple_nonInt_cycle [Finite V] [∀ a : V, Fintype (Star a)]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ} {R : V → ℤ}
    (hp : IsSkewFlow p) (hdiv : HasVertexDivergence p (fun a ↦ (R a : ℝ)))
    (hno_loop : ∀ e : Total V, Int.fract (p e.hom) ≠ 0 → e.left ≠ e.right)
    (e₀ : Total V) (he₀ : Int.fract (p e₀.hom) ≠ 0) :
    ∃ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Total V),
      (∀ r : Fin m, Int.fract (p (c r).hom) ≠ 0) ∧
      Function.Injective (fun r : Fin m ↦ (c r).left) ∧
      (∀ r : Fin m, (c r).right = (c ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩).left) ∧
      (∀ r s : Fin m, c r ≠ totalReverse V (c s)) := by
  classical
  have hstep : ∀ x : {e : Total V // Int.fract (p e.hom) ≠ 0},
      ∃ y : {e : Total V // Int.fract (p e.hom) ≠ 0},
        y.val.left = x.val.right ∧ y.val ≠ totalReverse V x.val := fun x ↦ by
    have hrev : Int.fract (p (totalReverse V x.val).hom) ≠ 0 := by
      rw [totalReverse_apply, hp x.val.hom]
      exact (fract_neg_eq_zero_iff _).not.mpr x.property
    obtain ⟨y, hyl, hyne, hyf⟩ := exists_other_nonInt_out hdiv (totalReverse V x.val) hrev
    exact ⟨⟨y, hyf⟩, hyl, hyne⟩
  choose next hnext_left hnext_ne using hstep
  let seqSub : ℕ → {e : Total V // Int.fract (p e.hom) ≠ 0} :=
    Nat.rec ⟨e₀, he₀⟩ fun _ cur ↦ next cur
  let seq : ℕ → Total V := fun k ↦ (seqSub k).val
  let v : ℕ → V := fun k ↦ (seq k).left
  have hseq_fract : ∀ k, Int.fract (p (seq k).hom) ≠ 0 := fun k ↦ (seqSub k).property
  have hseq_right : ∀ k, (seq k).right = v (k + 1) := fun k ↦ (hnext_left (seqSub k)).symm
  have hseq_ne_rev : ∀ k, seq (k + 1) ≠ totalReverse V (seq k) := fun k ↦ hnext_ne (seqSub k)
  have hv_ne_succ : ∀ k, v k ≠ v (k + 1) := fun k ↦ by
    rw [← hseq_right k]; exact hno_loop (seq k) (hseq_fract k)
  have hex_repeat : ∃ m : ℕ, 1 ≤ m ∧ ∃ i : ℕ, v i = v (i + m) := by
    obtain ⟨a, b, hab, hvab⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨b - a, by omega, a, by simpa [Nat.add_sub_cancel' hlt.le] using hvab⟩
    · exact ⟨a - b, by omega, b, by simpa [Nat.add_sub_cancel' hgt.le] using hvab.symm⟩
  let m : ℕ := Nat.find hex_repeat
  have hm_spec : 1 ≤ m ∧ ∃ i : ℕ, v i = v (i + m) := Nat.find_spec hex_repeat
  have hm_min : ∀ k < m, ¬ (1 ≤ k ∧ ∃ i : ℕ, v i = v (i + k)) := fun k hk ↦
    Nat.find_min hex_repeat hk
  obtain ⟨i, hvi⟩ := hm_spec.2
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt; have hm1 : m = 1 := by omega
    rw [hm1] at hvi; exact hv_ne_succ i hvi
  let c : Fin m → Total V := fun r ↦ seq (i + r.val)
  have hc_inj : Function.Injective (fun r : Fin m ↦ (c r).left) := by
    intro r s hrs; by_contra hne
    have hval : r.val ≠ s.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hm_min (s.val - r.val) (by omega) ⟨by omega, i + r.val, by
        rwa [show i + r.val + (s.val - r.val) = i + s.val by omega]⟩
    · exact hm_min (r.val - s.val) (by omega) ⟨by omega, i + s.val, by
        rw [show i + s.val + (r.val - s.val) = i + r.val by omega]; exact hrs.symm⟩
  have hc_right : ∀ r : Fin m,
      (c r).right = (c ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩).left := by
    intro r
    change (seq (i + r.val)).right = v (i + (r.val + 1) % m)
    rw [hseq_right (i + r.val)]
    by_cases hlt : r.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, Nat.add_assoc]
    · have hlast : r.val + 1 = m := by omega
      rw [hlast, Nat.mod_self, Nat.add_zero, Nat.add_assoc, hlast]; exact hvi.symm
  have hc_disj : ∀ r s : Fin m, c r ≠ totalReverse V (c s) := by
    intro r s hEq
    let rNext : Fin m := ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let sNext : Fin m := ⟨(s.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hr_val : r.val = (s.val + 1) % m := congrArg Fin.val <|
      hc_inj (a₁ := r) (a₂ := sNext) <| by
        have h1 := congrArg Total.left hEq; rw [totalReverse_apply] at h1
        exact h1.trans (hc_right s)
    have hs_val : (r.val + 1) % m = s.val := congrArg Fin.val <|
      hc_inj (a₁ := rNext) (a₂ := s) <| by
        have h2 := congrArg Total.right hEq; rw [totalReverse_apply] at h2
        exact (hc_right r).symm.trans h2
    by_cases hs1 : s.val + 1 < m
    · rw [Nat.mod_eq_of_lt hs1] at hr_val
      exact hseq_ne_rev (i + s.val) (by simpa [c, hr_val, Nat.add_assoc] using hEq)
    · have hslast : s.val + 1 = m := by omega
      rw [hslast, Nat.mod_self] at hr_val
      rw [hr_val, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)] at hs_val
      have hrev_eq : totalReverse V (c r) = c s := by rw [hEq, totalReverse_totalReverse]
      exact hseq_ne_rev i (by simpa [c, hr_val, hs_val.symm] using hrev_eq.symm)
  exact ⟨m, hm_ge2, c, fun r ↦ hseq_fract (i + r.val), hc_inj, hc_right, hc_disj⟩

/-- Case 1 of the finite reduction step: eliminating a non-integer self-loop pair. -/
private lemma exists_refined_skewFlow_of_loop [Fintype V] [∀ a : V, Fintype (Star a)]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ} {R : V → ℤ}
    (hp : IsSkewFlow p) (hdiv : HasVertexDivergence p (fun a ↦ (R a : ℝ)))
    (e : Total V) (he_fract : Int.fract (p e.hom) ≠ 0) (he_eq : e.left = e.right) :
    let _ : Fintype (Total V) := Fintype.ofEquiv (Σ a : V, Star a) (totalEquivSigmaStar V).symm
    ∃ p' : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ,
      IsSkewFlow p' ∧
      HasVertexDivergence p' (fun a ↦ (R a : ℝ)) ∧
      (∀ ⦃a b : V⦄ (f : a ⟶ b), (⌊p f⌋ : ℝ) ≤ p' f ∧ p' f ≤ (⌈p f⌉ : ℝ)) ∧
      (Finset.univ.filter fun x : Total V ↦ Int.fract (p' x.hom) ≠ 0).card <
        (Finset.univ.filter fun x : Total V ↦ Int.fract (p x.hom) ≠ 0).card := by
  classical
  let _ : Fintype (Total V) := Fintype.ofEquiv (Σ a : V, Star a) (totalEquivSigmaStar V).symm
  let eRev : Total V := totalReverse V e
  have hne_rev : e ≠ eRev := by
    intro h
    rcases e with ⟨a, b, f⟩
    dsimp at he_eq; subst he_eq
    have hrf : reverse f = f := (eq_of_total_mk_eq h).symm
    exact he_fract (by simp [hp.apply_eq_zero_of_reverse_eq hrf])
  let pTot : Total V → ℝ := fun x ↦
    if x = e then (⌊p e.hom⌋ : ℝ) else if x = eRev then -(⌊p e.hom⌋ : ℝ) else p x.hom
  let p' : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ := fun ⦃a b⦄ f ↦ pTot ⟨a, b, f⟩
  have hp'_skew : IsSkewFlow p' := by
    intro a b f
    change pTot (totalReverse V ⟨a, b, f⟩) = -pTot ⟨a, b, f⟩
    generalize (⟨a, b, f⟩ : Total V) = x
    by_cases hxe : x = e
    · subst hxe; simp [pTot, eRev, hne_rev.symm]
    · by_cases hxer : x = eRev
      · subst hxer; simp [pTot, eRev, totalReverse_totalReverse, hne_rev.symm]
      · have hr1 : totalReverse V x ≠ e := fun h ↦ hxer (by
          rw [← totalReverse_totalReverse V x, h])
        have hr2 : totalReverse V x ≠ eRev := fun h ↦ hxe ((totalReverse V).injective h)
        dsimp only [pTot]
        rw [ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hxe, ite_eq_right hxer,
          totalReverse_apply, hp x.hom]
  have hp'_div : HasVertexDivergence p' (fun a ↦ (R a : ℝ)) := by
    intro a; rw [← hdiv a]
    suffices hdiff : ∑ s : Star a, (p' s.2 - p s.2) = 0 by
      rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff; exact hdiff
    by_cases ha : a = e.left
    · subst ha; rcases e with ⟨a₀, b₀, f₀⟩
      dsimp at he_eq; subst he_eq
      let s₁ : Star a₀ := ⟨a₀, f₀⟩
      let s₂ : Star a₀ := ⟨a₀, reverse f₀⟩
      have hs_ne : s₁ ≠ s₂ := fun h ↦ hne_rev (by
        have hf : f₀ = reverse f₀ := by simpa [s₁, s₂] using h
        change (⟨a₀, a₀, f₀⟩ : Total V) = ⟨a₀, a₀, reverse f₀⟩
        rw [← hf])
      have hzero : ∀ s : Star a₀, s ∉ ({s₁, s₂} : Finset (Star a₀)) → p' s.2 - p s.2 = 0 := by
        intro s hs
        have hs1 : (⟨a₀, s.1, s.2⟩ : Total V) ≠ ⟨a₀, a₀, f₀⟩ := fun h ↦
          hs (Finset.mem_insert.mpr (Or.inl (star_eq_of_total_eq h)))
        have hs2 : (⟨a₀, s.1, s.2⟩ : Total V) ≠ eRev := fun h ↦
          hs (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (star_eq_of_total_eq h))))
        change pTot ⟨a₀, s.1, s.2⟩ - p s.2 = 0
        dsimp only [pTot]; rw [ite_eq_right hs1, ite_eq_right hs2, sub_self]
      rw [← Finset.sum_subset (Finset.subset_univ {s₁, s₂}) (fun s _ hs ↦ hzero s hs),
        Finset.sum_pair hs_ne]
      have h1 : p' s₁.2 = (⌊p f₀⌋ : ℝ) := by simp [p', pTot, s₁]
      have h2 : p' s₂.2 = -(⌊p f₀⌋ : ℝ) := by
        change pTot eRev = -(⌊p f₀⌋ : ℝ)
        dsimp only [pTot]; rw [ite_eq_right hne_rev.symm, ite_eq_left rfl]
      rw [h1, h2, show p s₂.2 = -p f₀ from hp f₀]; ring
    · refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hs1 : (⟨a, s.1, s.2⟩ : Total V) ≠ e := fun h ↦ ha (congrArg Total.left h)
      have hs2 : (⟨a, s.1, s.2⟩ : Total V) ≠ eRev := fun h ↦
        ha ((congrArg Total.left h).trans he_eq.symm)
      change pTot ⟨a, s.1, s.2⟩ - p s.2 = 0
      dsimp only [pTot]; rw [ite_eq_right hs1, ite_eq_right hs2, sub_self]
  have hp'_bounds : ∀ ⦃a b : V⦄ (f : a ⟶ b), (⌊p f⌋ : ℝ) ≤ p' f ∧ p' f ≤ (⌈p f⌉ : ℝ) := by
    intro a b f
    change (⌊p (⟨a, b, f⟩ : Total V).hom⌋ : ℝ) ≤ pTot ⟨a, b, f⟩ ∧
      pTot ⟨a, b, f⟩ ≤ (⌈p (⟨a, b, f⟩ : Total V).hom⌉ : ℝ)
    generalize (⟨a, b, f⟩ : Total V) = x
    by_cases hxe : x = e
    · subst hxe; dsimp only [pTot]; rw [ite_eq_left rfl]
      exact ⟨le_rfl, by exact_mod_cast Int.floor_le_ceil (p x.hom)⟩
    · by_cases hxer : x = eRev
      · subst hxer; dsimp only [pTot]; rw [ite_eq_right hne_rev.symm, ite_eq_left rfl]
        change (⌊p (totalReverse V e).hom⌋ : ℝ) ≤ -(⌊p e.hom⌋ : ℝ) ∧
          -(⌊p e.hom⌋ : ℝ) ≤ (⌈p (totalReverse V e).hom⌉ : ℝ)
        rw [totalReverse_apply, hp e.hom, Int.floor_neg, Int.ceil_neg, Int.cast_neg, Int.cast_neg]
        have hfc : (⌊p e.hom⌋ : ℝ) ≤ (⌈p e.hom⌉ : ℝ) := by
          exact_mod_cast Int.floor_le_ceil (p e.hom)
        exact ⟨by linarith, le_rfl⟩
      · dsimp only [pTot]; rw [ite_eq_right hxe, ite_eq_right hxer]
        exact ⟨Int.floor_le _, Int.le_ceil _⟩
  have hcard : (Finset.univ.filter fun x : Total V ↦ Int.fract (p' x.hom) ≠ 0).card <
      (Finset.univ.filter fun x : Total V ↦ Int.fract (p x.hom) ≠ 0).card := by
    refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_cases hxe : x = e
      · subst hxe; exact False.elim (hx (by change Int.fract (pTot x) = 0; simp [pTot]))
      · by_cases hxer : x = eRev
        · subst hxer
          exfalso; apply hx; change Int.fract (pTot eRev) = 0
          dsimp only [pTot]
          rw [ite_eq_right hne_rev.symm, ite_eq_left rfl, fract_neg_eq_zero_iff]
          exact Int.fract_intCast _
        · simpa [p', pTot, hxe, hxer] using hx
    · have he_mem' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_fract⟩)
      exact (Finset.mem_filter.mp he_mem').2 (by change Int.fract (pTot e) = 0; simp [pTot])
  exact ⟨p', hp'_skew, hp'_div, hp'_bounds, hcard⟩

/-- Shifting a flow by `-θ` along a vertex-simple cycle `c` and by `+θ` along its disjoint reverse
preserves all vertex divergences. -/
private lemma cycleShift_hasVertexDivergence [∀ a : V, Fintype (Star a)] [DecidableEq (Total V)]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ} {R : V → ℝ} (hdiv : HasVertexDivergence p R)
    {m : ℕ} (hm2 : 2 ≤ m) (c : Fin m → Total V)
    (hc_inj : Function.Injective (fun r : Fin m ↦ (c r).left))
    (hc_right : ∀ r : Fin m, (c r).right = (c ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩).left)
    (hc_disj : ∀ r s : Fin m, c r ≠ totalReverse V (c s)) (θ : ℝ) :
    HasVertexDivergence (fun ⦃a b⦄ (f : a ⟶ b) ↦
      if (⟨a, b, f⟩ : Total V) ∈ Finset.univ.image c then p f - θ
      else if (⟨a, b, f⟩ : Total V) ∈ Finset.univ.image (fun r : Fin m ↦ totalReverse V (c r))
      then p f + θ
      else p f) R := by
  classical
  let C : Finset (Total V) := Finset.univ.image c
  let CRev : Finset (Total V) := Finset.univ.image (fun r : Fin m ↦ totalReverse V (c r))
  have hdisj : Disjoint C CRev := Finset.disjoint_left.mpr fun x hxC hxCR ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxC
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hxCR
    exact hc_disj r s hs.symm
  let pTot : Total V → ℝ := fun x ↦
    if x ∈ C then p x.hom - θ else if x ∈ CRev then p x.hom + θ else p x.hom
  intro a; rw [← hdiv a]
  suffices hdiff : ∑ s : Star a, (pTot ⟨a, s.1, s.2⟩ - p s.2) = 0 by
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff; exact hdiff
  by_cases ha : ∃ r : Fin m, (c r).left = a
  · obtain ⟨r₀, hr₀⟩ := ha
    let rPrev : Fin m := ⟨(r₀.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hrPrev_next : (rPrev.val + 1) % m = r₀.val := by
      change ((r₀.val + m - 1) % m + 1) % m = r₀.val
      by_cases hz : r₀.val = 0
      · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
          show m - 1 + 1 = m by omega, Nat.mod_self]
      · have hmod : (r₀.val + m - 1) % m = r₀.val - 1 := by
          rw [show r₀.val + m - 1 = (r₀.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show r₀.val - 1 + 1 = r₀.val by omega, Nat.mod_eq_of_lt r₀.isLt]
    have hrPrev_right : (totalReverse V (c rPrev)).left = a := by
      change (c rPrev).right = a
      rw [hc_right rPrev,
        show (⟨(rPrev.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r₀
          from Fin.ext hrPrev_next, hr₀]
    let s₁ : Star a := ⟨(c r₀).right, hr₀ ▸ (c r₀).hom⟩
    let s₂ : Star a := ⟨(totalReverse V (c rPrev)).right,
      hrPrev_right ▸ (totalReverse V (c rPrev)).hom⟩
    have hs₁_tot : (⟨a, s₁.1, s₁.2⟩ : Total V) = c r₀ := total_mk_eq_of_left_eq hr₀
    have hs₂_tot : (⟨a, s₂.1, s₂.2⟩ : Total V) = totalReverse V (c rPrev) :=
      total_mk_eq_of_left_eq hrPrev_right
    have hs₁_mem : (⟨a, s₁.1, s₁.2⟩ : Total V) ∈ C := by
      rw [hs₁_tot]; exact Finset.mem_image.mpr ⟨r₀, Finset.mem_univ _, rfl⟩
    have hs₂_mem : (⟨a, s₂.1, s₂.2⟩ : Total V) ∈ CRev := by
      rw [hs₂_tot]; exact Finset.mem_image.mpr ⟨rPrev, Finset.mem_univ _, rfl⟩
    have hs_ne : s₁ ≠ s₂ := fun h ↦
      Finset.disjoint_left.mp hdisj hs₁_mem (by rw [h]; exact hs₂_mem)
    have hzero : ∀ s : Star a, s ∉ ({s₁, s₂} : Finset (Star a)) →
        pTot ⟨a, s.1, s.2⟩ - p s.2 = 0 := by
      intro s hs
      have hnotC : (⟨a, s.1, s.2⟩ : Total V) ∉ C := fun hmem ↦ by
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
        have hreq : r = r₀ := hc_inj ((congrArg Total.left hr).trans hr₀.symm)
        subst hreq
        exact hs (Finset.mem_insert.mpr
          (Or.inl (star_eq_of_total_eq (hr.symm.trans hs₁_tot.symm))))
      have hnotCR : (⟨a, s.1, s.2⟩ : Total V) ∉ CRev := fun hmem ↦ by
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
        have hrl : (c r).right = a := by
          have := congrArg Total.left hr; simpa [totalReverse_apply] using this
        have h1 : (r.val + 1) % m = r₀.val :=
          congrArg Fin.val (hc_inj ((hc_right r).symm.trans (hrl.trans hr₀.symm)))
        have hreq : r = rPrev := Fin.ext <| by
          have h3 : (r.val + 1) % m = (rPrev.val + 1) % m := h1.trans hrPrev_next.symm
          by_cases hr1 : r.val + 1 < m <;> by_cases hp1 : rPrev.val + 1 < m
          · rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hp1] at h3; omega
          · rw [Nat.mod_eq_of_lt hr1, show rPrev.val + 1 = m by omega, Nat.mod_self] at h3; omega
          · rw [show r.val + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hp1] at h3; omega
          · omega
        subst hreq
        exact hs (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (star_eq_of_total_eq (hr.symm.trans hs₂_tot.symm)))))
      dsimp only [pTot]; rw [ite_eq_right hnotC, ite_eq_right hnotCR, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ {s₁, s₂}) (fun s _ hs ↦ hzero s hs),
      Finset.sum_pair hs_ne]
    have hs₂_notC : (⟨a, s₂.1, s₂.2⟩ : Total V) ∉ C := Finset.disjoint_right.mp hdisj hs₂_mem
    dsimp only [pTot]; rw [ite_eq_left hs₁_mem, ite_eq_right hs₂_notC, ite_eq_left hs₂_mem]; ring
  · push Not at ha
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hnotC : (⟨a, s.1, s.2⟩ : Total V) ∉ C := fun hmem ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem; exact ha r (congrArg Total.left hr)
    have hnotCR : (⟨a, s.1, s.2⟩ : Total V) ∉ CRev := fun hmem ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
      have hrl : (c r).right = a := by
        have := congrArg Total.left hr; simpa [totalReverse_apply] using this
      exact ha ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ((hc_right r).symm.trans hrl)
    dsimp only [pTot]; rw [ite_eq_right hnotC, ite_eq_right hnotCR, sub_self]

/-- Case 2 of the finite reduction step: shifting along a non-backtracking simple cycle of
non-integer arrows by the minimum fractional part along the cycle. -/
private lemma exists_refined_skewFlow_of_cycle [Fintype V] [∀ a : V, Fintype (Star a)]
    {p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ} {R : V → ℤ}
    (hp : IsSkewFlow p) (hdiv : HasVertexDivergence p (fun a ↦ (R a : ℝ)))
    {m : ℕ} (hm2 : 2 ≤ m) (c : Fin m → Total V)
    (hc_fract : ∀ r : Fin m, Int.fract (p (c r).hom) ≠ 0)
    (hc_inj : Function.Injective (fun r : Fin m ↦ (c r).left))
    (hc_right : ∀ r : Fin m, (c r).right = (c ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩).left)
    (hc_disj : ∀ r s : Fin m, c r ≠ totalReverse V (c s)) :
    let _ : Fintype (Total V) := Fintype.ofEquiv (Σ a : V, Star a) (totalEquivSigmaStar V).symm
    ∃ p' : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ,
      IsSkewFlow p' ∧
      HasVertexDivergence p' (fun a ↦ (R a : ℝ)) ∧
      (∀ ⦃a b : V⦄ (f : a ⟶ b), (⌊p f⌋ : ℝ) ≤ p' f ∧ p' f ≤ (⌈p f⌉ : ℝ)) ∧
      (Finset.univ.filter fun x : Total V ↦ Int.fract (p' x.hom) ≠ 0).card <
        (Finset.univ.filter fun x : Total V ↦ Int.fract (p x.hom) ≠ 0).card := by
  classical
  let _ : Fintype (Total V) := Fintype.ofEquiv (Σ a : V, Star a) (totalEquivSigmaStar V).symm
  let C : Finset (Total V) := Finset.univ.image c
  let CRev : Finset (Total V) := Finset.univ.image (fun r : Fin m ↦ totalReverse V (c r))
  have hC_ne : C.Nonempty :=
    ⟨c ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    Finset.exists_min_image C (fun x : Total V ↦ Int.fract (p x.hom)) hC_ne
  let θ : ℝ := Int.fract (p x₀.hom)
  have hx₀_fract : Int.fract (p x₀.hom) ≠ 0 := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx₀_mem; exact hc_fract r
  have hθ_pos : 0 < θ := lt_of_le_of_ne (Int.fract_nonneg _) hx₀_fract.symm
  have hdisj : Disjoint C CRev := Finset.disjoint_left.mpr fun x hxC hxCR ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxC
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hxCR
    exact hc_disj r s hs.symm
  have hrev_mem_CRev : ∀ x : Total V, totalReverse V x ∈ CRev ↔ x ∈ C := fun x ↦
    ⟨fun hx ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, (totalReverse V).injective hr⟩,
     fun hx ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩
  have hrev_mem_C : ∀ x : Total V, totalReverse V x ∈ C ↔ x ∈ CRev := fun x ↦ by
    rw [← hrev_mem_CRev (totalReverse V x), totalReverse_totalReverse]
  let pTot : Total V → ℝ := fun x ↦
    if x ∈ C then p x.hom - θ else if x ∈ CRev then p x.hom + θ else p x.hom
  let p' : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ := fun ⦃a b⦄ f ↦ pTot ⟨a, b, f⟩
  have hp'_skew : IsSkewFlow p' := by
    intro a b f
    change pTot (totalReverse V ⟨a, b, f⟩) = -pTot ⟨a, b, f⟩
    generalize (⟨a, b, f⟩ : Total V) = x
    by_cases hxC : x ∈ C
    · have hrxCR : totalReverse V x ∈ CRev := (hrev_mem_CRev x).mpr hxC
      have hrxC : totalReverse V x ∉ C := Finset.disjoint_right.mp hdisj hrxCR
      dsimp only [pTot]
      rw [ite_eq_right hrxC, ite_eq_left hrxCR, ite_eq_left hxC, totalReverse_apply, hp x.hom]
      ring
    · by_cases hxCR : x ∈ CRev
      · have hrxC : totalReverse V x ∈ C := (hrev_mem_C x).mpr hxCR
        dsimp only [pTot]
        rw [ite_eq_left hrxC, ite_eq_right hxC, ite_eq_left hxCR, totalReverse_apply, hp x.hom]
        ring
      · have hrxC : totalReverse V x ∉ C := fun h ↦ hxCR ((hrev_mem_C x).mp h)
        have hrxCR : totalReverse V x ∉ CRev := fun h ↦ hxC ((hrev_mem_CRev x).mp h)
        dsimp only [pTot]
        rw [ite_eq_right hrxC, ite_eq_right hrxCR, ite_eq_right hxC, ite_eq_right hxCR,
          totalReverse_apply, hp x.hom]
  have hp'_div : HasVertexDivergence p' (fun a ↦ (R a : ℝ)) :=
    cycleShift_hasVertexDivergence hdiv hm2 c hc_inj hc_right hc_disj θ
  have hp'_bounds : ∀ ⦃a b : V⦄ (f : a ⟶ b), (⌊p f⌋ : ℝ) ≤ p' f ∧ p' f ≤ (⌈p f⌉ : ℝ) := by
    have hC_bounds : ∀ x ∈ C, (⌊p x.hom⌋ : ℝ) ≤ p x.hom - θ ∧ p x.hom - θ ≤ (⌈p x.hom⌉ : ℝ) := by
      intro x hxC
      have hle : θ ≤ Int.fract (p x.hom) := hx₀_min x hxC
      rw [Int.fract] at hle
      have hceil : p x.hom ≤ (⌈p x.hom⌉ : ℝ) := Int.le_ceil _
      constructor <;> linarith
    intro a b f
    change (⌊p (⟨a, b, f⟩ : Total V).hom⌋ : ℝ) ≤ pTot ⟨a, b, f⟩ ∧
      pTot ⟨a, b, f⟩ ≤ (⌈p (⟨a, b, f⟩ : Total V).hom⌉ : ℝ)
    generalize (⟨a, b, f⟩ : Total V) = x
    by_cases hxC : x ∈ C
    · dsimp only [pTot]; rw [ite_eq_left hxC]; exact hC_bounds x hxC
    · by_cases hxCR : x ∈ CRev
      · obtain ⟨hlo, hhi⟩ := hC_bounds (totalReverse V x) ((hrev_mem_C x).mpr hxCR)
        rw [totalReverse_apply, hp x.hom] at hlo hhi
        rw [Int.floor_neg, Int.cast_neg] at hlo
        rw [Int.ceil_neg, Int.cast_neg] at hhi
        dsimp only [pTot]; rw [ite_eq_right hxC, ite_eq_left hxCR]; constructor <;> linarith
      · dsimp only [pTot]; rw [ite_eq_right hxC, ite_eq_right hxCR]
        exact ⟨Int.floor_le _, Int.le_ceil _⟩
  have hcard : (Finset.univ.filter fun x : Total V ↦ Int.fract (p' x.hom) ≠ 0).card <
      (Finset.univ.filter fun x : Total V ↦ Int.fract (p x.hom) ≠ 0).card := by
    refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_contra hzero
      have hnotC : x ∉ C := fun hmem ↦ by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hmem; exact hc_fract r hzero
      have hnotCR : x ∉ CRev := fun hmem ↦ by
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
        have hxr : p x.hom = -p (c r).hom := by rw [← hr, totalReverse_apply, hp (c r).hom]
        rw [hxr, fract_neg_eq_zero_iff] at hzero; exact hc_fract r hzero
      apply hx; simpa [p', pTot, hnotC, hnotCR] using hzero
    · have hx₀_fmem' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_fract⟩)
      apply (Finset.mem_filter.mp hx₀_fmem').2
      change Int.fract (pTot x₀) = 0
      dsimp only [pTot, θ]
      rw [ite_eq_left hx₀_mem]
      have hfl : p x₀.hom - Int.fract (p x₀.hom) = (⌊p x₀.hom⌋ : ℝ) := by
        rw [Int.fract, sub_sub_cancel]
      rw [hfl]
      exact Int.fract_intCast _
  exact ⟨p', hp'_skew, hp'_div, hp'_bounds, hcard⟩

/-- On any finite quiver with involutive arrow reversal, every real skew-symmetric flow with
integer vertex divergences can be rounded to an integer skew-symmetric flow having the same
vertex divergences and lying in `[⌊p e⌋, ⌈p e⌉]` on every arrow `e`. -/
public theorem exists_int_isSkewFlow_of_finite [Finite V] [∀ a : V, Fintype (Star a)]
    (R : V → ℤ) (p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ)
    (hp_skew : IsSkewFlow p) (hp_div : HasVertexDivergence p (fun a ↦ (R a : ℝ))) :
    ∃ t : ∀ ⦃a b : V⦄, (a ⟶ b) → ℤ,
      IsSkewFlow t ∧
      HasVertexDivergence t R ∧
      ∀ ⦃a b : V⦄ (e : a ⟶ b), ⌊p e⌋ ≤ t e ∧ t e ≤ ⌈p e⌉ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Total V) := Fintype.ofEquiv (Σ a : V, Star a) (totalEquivSigmaStar V).symm
  suffices hmain : ∀ n : ℕ, ∀ p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ,
      IsSkewFlow p →
      HasVertexDivergence p (fun a ↦ (R a : ℝ)) →
      (Finset.univ.filter fun e : Total V ↦ Int.fract (p e.hom) ≠ 0).card ≤ n →
      ∃ t : ∀ ⦃a b : V⦄, (a ⟶ b) → ℤ,
        IsSkewFlow t ∧
        HasVertexDivergence t R ∧
        ∀ ⦃a b : V⦄ (e : a ⟶ b), ⌊p e⌋ ≤ t e ∧ t e ≤ ⌈p e⌉ from
    hmain _ p hp_skew hp_div le_rfl
  intro n
  induction n with
  | zero =>
    intro p hp_skew hp_div hcard
    have hall : ∀ ⦃a b : V⦄ (e : a ⟶ b), (⌊p e⌋ : ℝ) = p e := fun a b e ↦ by
      have h0 : (Finset.univ.filter fun x : Total V ↦ Int.fract (p x.hom) ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hnot : (⟨a, b, e⟩ : Total V) ∉
          Finset.univ.filter (fun x : Total V ↦ Int.fract (p x.hom) ≠ 0) := by simp [h0]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      exact (fract_eq_zero_iff_floor_eq _).mp hnot
    refine ⟨fun ⦃_ _⦄ e ↦ ⌊p e⌋, ?_, ?_, fun _ _ e ↦ ⟨le_rfl, Int.floor_le_ceil _⟩⟩
    · intro a b e
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_neg, hall (reverse e), hall e, hp_skew e]
    · intro a
      apply Int.cast_injective (α := ℝ)
      rw [int_cast_sum]
      simpa [hall] using hp_div a
  | succ n ih =>
    intro p hp_skew hp_div hcard
    by_cases hempty : (Finset.univ.filter fun e : Total V ↦ Int.fract (p e.hom) ≠ 0) = ∅
    · exact ih p hp_skew hp_div (by simp [hempty])
    · obtain ⟨e₀, he₀_mem⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      have he₀ : Int.fract (p e₀.hom) ≠ 0 := (Finset.mem_filter.mp he₀_mem).2
      have href : ∃ p' : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ,
          IsSkewFlow p' ∧
          HasVertexDivergence p' (fun a ↦ (R a : ℝ)) ∧
          (∀ ⦃a b : V⦄ (e : a ⟶ b), (⌊p e⌋ : ℝ) ≤ p' e ∧ p' e ≤ (⌈p e⌉ : ℝ)) ∧
          (Finset.univ.filter fun e : Total V ↦ Int.fract (p' e.hom) ≠ 0).card <
            (Finset.univ.filter fun e : Total V ↦ Int.fract (p e.hom) ≠ 0).card := by
        by_cases hloop : ∃ e : Total V, Int.fract (p e.hom) ≠ 0 ∧ e.left = e.right
        · obtain ⟨e, he_f, he_eq⟩ := hloop
          exact exists_refined_skewFlow_of_loop hp_skew hp_div e he_f he_eq
        · push Not at hloop
          obtain ⟨m, hm2, c, hc_f, hc_inj, hc_right, hc_disj⟩ :=
            exists_simple_nonInt_cycle hp_skew hp_div hloop e₀ he₀
          exact exists_refined_skewFlow_of_cycle hp_skew hp_div hm2 c hc_f hc_inj hc_right hc_disj
      obtain ⟨p', hp'_skew, hp'_div, hp'_bounds, hcard'⟩ := href
      obtain ⟨t, ht_skew, ht_div, ht_bounds⟩ :=
        ih p' hp'_skew hp'_div (Nat.le_of_lt_succ (lt_of_lt_of_le hcard' hcard))
      exact ⟨t, ht_skew, ht_div, fun _ _ e ↦
        ⟨(Int.le_floor.mpr (hp'_bounds e).1).trans (ht_bounds e).1,
         (ht_bounds e).2.trans (Int.ceil_le.mpr (hp'_bounds e).2)⟩⟩

end FiniteRounding

end Quiver

@[expose] public section

namespace Quiver

/-! ### 4. Arbitrary locally finite quivers via finite quotient and Tychonoff compactness -/

section LocallyFiniteRounding

variable {V : Type u} [Quiver.{v} V] [HasInvolutiveReverse V]

/-- Vertices of the finite quotient quiver collapsing the complement of `S : Finset V` into a
single exterior vertex `none`. -/
private structure QuotVertex (S : Finset V) where
  val : Option ↥S
deriving DecidableEq

private noncomputable instance instFintypeQuotVertex (S : Finset V) : Fintype (QuotVertex S) :=
  Fintype.ofEquiv (Option ↥S)
    { toFun := QuotVertex.mk, invFun := QuotVertex.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def quotProj (S : Finset V) [DecidableEq V] (a : V) : QuotVertex S :=
  ⟨if ha : a ∈ S then some ⟨a, ha⟩ else none⟩

private instance instQuiverQuotVertex (S : Finset V) [DecidableEq V] : Quiver (QuotVertex S) where
  Hom x y := { e : Total V //
    quotProj S e.left = x ∧ quotProj S e.right = y ∧ (e.left ∈ S ∨ e.right ∈ S) }

private instance instHasInvolutiveReverseQuotVertex (S : Finset V) [DecidableEq V] :
    HasInvolutiveReverse (QuotVertex S) where
  reverse' f := ⟨totalReverse V f.val, f.property.2.1, f.property.1, f.property.2.2.symm⟩
  inv' f := Subtype.ext (totalReverse_totalReverse V f.val)

omit [Quiver V] [HasInvolutiveReverse V] in
private lemma quotProj_eq_some_iff (S : Finset V) [DecidableEq V] (a : V) (b : ↥S) :
    quotProj S a = ⟨some b⟩ ↔ a = b.val := by
  unfold quotProj
  split_ifs with ha
  · exact ⟨fun h ↦ congrArg Subtype.val (Option.some.inj (QuotVertex.mk.inj h)),
      fun h ↦ by subst h; rfl⟩
  · exact ⟨fun h ↦ absurd (QuotVertex.mk.inj h) (by simp), fun h ↦ absurd (h ▸ b.property) ha⟩

omit [Quiver V] [HasInvolutiveReverse V] in
private lemma quotProj_eq_none_iff (S : Finset V) [DecidableEq V] (a : V) :
    quotProj S a = ⟨none⟩ ↔ a ∉ S := by
  unfold quotProj
  split_ifs with ha
  · exact ⟨fun h ↦ absurd (QuotVertex.mk.inj h) (by simp), fun h ↦ absurd ha h⟩
  · simp [ha]

private noncomputable def quotStarSomeEquiv (S : Finset V) [DecidableEq V] (a : ↥S) :
    Star (⟨some a⟩ : QuotVertex S) ≃ Star a.val where
  toFun s := ⟨s.2.val.right,
    ((quotProj_eq_some_iff S s.2.val.left a).mp s.2.property.1) ▸ s.2.val.hom⟩
  invFun s := ⟨quotProj S s.1,
    ⟨⟨a.val, s.1, s.2⟩, (quotProj_eq_some_iff S a.val a).mpr rfl, rfl, Or.inl a.property⟩⟩
  left_inv s := by
    rcases s with ⟨y, ⟨⟨u, w, f⟩, hu, hw, hor⟩⟩
    have hua : u = a.val := (quotProj_eq_some_iff S u a).mp hu
    subst hua; subst hw; rfl
  right_inv _ := rfl

private noncomputable def quotStarNoneEquiv (S : Finset V) [DecidableEq V] :
    Star (⟨none⟩ : QuotVertex S) ≃ { x : Σ a : ↥S, Star a.val // x.2.1 ∉ S } where
  toFun s :=
    have hleft : s.2.val.left ∉ S := (quotProj_eq_none_iff S s.2.val.left).mp s.2.property.1
    have hright : s.2.val.right ∈ S := s.2.property.2.2.resolve_left hleft
    ⟨⟨⟨s.2.val.right, hright⟩, ⟨s.2.val.left, reverse s.2.val.hom⟩⟩, hleft⟩
  invFun x :=
    ⟨⟨some x.val.1⟩,
      ⟨⟨x.val.2.1, x.val.1.val, reverse x.val.2.2⟩,
        (quotProj_eq_none_iff S x.val.2.1).mpr x.property,
        (quotProj_eq_some_iff S x.val.1.val x.val.1).mpr rfl,
        Or.inr x.val.1.property⟩⟩
  left_inv s := by
    rcases s with ⟨y, ⟨⟨u, w, f⟩, hu, hw, hor⟩⟩
    have hleft : u ∉ S := (quotProj_eq_none_iff S u).mp hu
    have hright : w ∈ S := hor.resolve_left hleft
    have hy : y = ⟨some ⟨w, hright⟩⟩ :=
      hw.symm.trans ((quotProj_eq_some_iff S w ⟨w, hright⟩).mpr rfl)
    subst hy
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    simp [reverse_reverse]
  right_inv x := by
    rcases x with ⟨⟨⟨a, ha⟩, ⟨b, f⟩⟩, hb⟩
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    simp [reverse_reverse]

private noncomputable instance instFintypeStarQuotVertex (S : Finset V) [DecidableEq V]
    [∀ a : V, Fintype (Star a)] (x : QuotVertex S) : Fintype (Star x) := by
  rcases x with ⟨_ | a⟩
  · exact Fintype.ofEquiv _ (quotStarNoneEquiv S).symm
  · exact Fintype.ofEquiv _ (quotStarSomeEquiv S a).symm

omit [HasInvolutiveReverse V] in
private lemma tq_eq_of_proj_eq {S : Finset V} [DecidableEq V]
    (tq : ∀ ⦃x y : QuotVertex S⦄, (x ⟶ y) → ℤ)
    {x₁ x₂ y : QuotVertex S} (hx : x₁ = x₂)
    (e₁ : x₁ ⟶ y) (e₂ : x₂ ⟶ y) (he : e₁.val = e₂.val) : tq e₁ = tq e₂ := by
  subst hx; congr 1; exact Subtype.ext he

/-- Global skew-symmetric integer rounding ignoring vertex divergences, used to extend a
finitely supported solution outside a finite vertex set `S`. -/
private lemma exists_global_skew_bounds (p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ)
    (hp_skew : IsSkewFlow p) :
    ∃ t : Total V → ℤ,
      (∀ e : Total V, t (totalReverse V e) = -t e) ∧
      (∀ e : Total V, ⌊p e.hom⌋ ≤ t e ∧ t e ≤ ⌈p e.hom⌉) := by
  classical
  let s : Setoid (Total V) :=
    { r := fun e₁ e₂ ↦ e₁ = e₂ ∨ e₁ = totalReverse V e₂
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun h ↦ h.elim (fun h ↦ Or.inl h.symm)
            (fun h ↦ Or.inr (by rw [h, totalReverse_totalReverse]))
          trans := fun h1 h2 ↦ by
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (totalReverse_totalReverse V _) } }
  let rep : Total V → Total V := fun e ↦ @Quotient.out _ s (@Quotient.mk _ s e)
  have hrep_rev : ∀ e : Total V, rep (totalReverse V e) = rep e := fun e ↦
    congrArg (@Quotient.out _ s) (@Quotient.sound _ s (totalReverse V e) e (Or.inr rfl))
  have hrep_cases : ∀ e : Total V, e = rep e ∨ e = totalReverse V (rep e) := fun e ↦ by
    rcases (@Quotient.mk_out _ s e : s.r (rep e) e) with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by dsimp only [rep]; rw [h, totalReverse_totalReverse])
  let t : Total V → ℤ := fun e ↦
    if e = totalReverse V e then 0 else if e = rep e then ⌊p e.hom⌋ else -⌊p (rep e).hom⌋
  refine ⟨t, fun e ↦ ?_, fun e ↦ ?_⟩
  · by_cases hfix : e = totalReverse V e
    · have hfix' : totalReverse V e = totalReverse V (totalReverse V e) := by
        rw [totalReverse_totalReverse, ← hfix]
      dsimp only [t]; rw [ite_eq_left hfix', ite_eq_left hfix, neg_zero]
    · have hfix' : totalReverse V e ≠ totalReverse V (totalReverse V e) := by
        rw [totalReverse_totalReverse]; exact Ne.symm hfix
      by_cases hrep : e = rep e
      · have hrep' : totalReverse V e ≠ rep (totalReverse V e) := by
          rw [hrep_rev, ← hrep]; exact Ne.symm hfix
        dsimp only [t]
        rw [ite_eq_right hfix', ite_eq_right hrep', ite_eq_right hfix, ite_eq_left hrep,
          hrep_rev, ← hrep]
      · have heq : e = totalReverse V (rep e) := (hrep_cases e).resolve_left hrep
        have hrev_eq_rep : totalReverse V e = rep e := by
          conv_lhs => rw [heq]
          exact totalReverse_totalReverse V (rep e)
        have hrep' : totalReverse V e = rep (totalReverse V e) :=
          hrev_eq_rep.trans (hrep_rev e).symm
        dsimp only [t]
        rw [ite_eq_right hfix', ite_eq_left hrep', ite_eq_right hfix, ite_eq_right hrep,
          neg_neg, hrev_eq_rep]
  · by_cases hfix : e = totalReverse V e
    · rcases e with ⟨a, b, f⟩
      have hab : a = b := congrArg Total.left hfix
      subst hab
      have hrf : reverse f = f := (eq_of_total_mk_eq hfix).symm
      have hp0 : p f = 0 := hp_skew.apply_eq_zero_of_reverse_eq hrf
      dsimp only [t]; rw [ite_eq_left hfix, hp0]; simp
    · by_cases hrep : e = rep e
      · dsimp only [t]; rw [ite_eq_right hfix, ite_eq_left hrep]
        exact ⟨le_rfl, Int.floor_le_ceil _⟩
      · have heq : e = totalReverse V (rep e) := (hrep_cases e).resolve_left hrep
        dsimp only [t]; rw [ite_eq_right hfix, ite_eq_right hrep]
        have hpe : p e.hom = -p (rep e).hom := by
          conv_lhs => rw [heq]
          exact hp_skew (rep e).hom
        rw [hpe, Int.floor_neg, Int.ceil_neg]
        exact ⟨neg_le_neg (Int.floor_le_ceil _), le_rfl⟩

/-- For any finite vertex subset `S : Finset V`, there exists a global integer skew-symmetric flow
within `[⌊p e⌋, ⌈p e⌉]` whose divergence matches `R` at every vertex of `S`. -/
private lemma exists_finset_approx_int_skewFlow [∀ a : V, Fintype (Star a)]
    (R : V → ℤ) (p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ)
    (hp_skew : IsSkewFlow p) (hp_div : HasVertexDivergence p (fun a ↦ (R a : ℝ)))
    (S : Finset V) :
    ∃ t : Total V → ℤ,
      (∀ e : Total V, t (totalReverse V e) = -t e) ∧
      (∀ e : Total V, ⌊p e.hom⌋ ≤ t e ∧ t e ≤ ⌈p e.hom⌉) ∧
      (∀ a ∈ S, ∑ s : Star a, t ⟨a, s.1, s.2⟩ = R a) := by
  classical
  let Rq : QuotVertex S → ℤ := fun x ↦
    match x.val with | some a => R a.val | none => -∑ a ∈ S, R a
  let pq : ∀ ⦃x y : QuotVertex S⦄, (x ⟶ y) → ℝ := fun ⦃_ _⦄ e ↦ p e.val.hom
  have hpq_skew : IsSkewFlow pq := fun _ _ e ↦ hp_skew e.val.hom
  have hpq_div : HasVertexDivergence pq (fun x ↦ (Rq x : ℝ)) := by
    intro x; rcases x with ⟨_ | a⟩
    · have hnone_sum : ∑ s : Star (⟨none⟩ : QuotVertex S), pq s.2 =
          -∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∉ S }, p x.val.2.2 := by
        calc ∑ s : Star (⟨none⟩ : QuotVertex S), pq s.2
            = ∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∉ S },
                pq ((quotStarNoneEquiv S).symm x).2 :=
              Fintype.sum_equiv (quotStarNoneEquiv S) _ _ fun s ↦ by rw [Equiv.symm_apply_apply]
          _ = ∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∉ S }, -p x.val.2.2 :=
              Finset.sum_congr rfl fun x _ ↦ hp_skew x.val.2.2
          _ = -∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∉ S }, p x.val.2.2 :=
              Finset.sum_neg_distrib (f := fun x : { x : Σ a : ↥S, Star a.val // x.2.1 ∉ S } ↦
                p x.val.2.2)
      have htotal_S : ∑ x : (Σ a : ↥S, Star a.val), p x.2.2 = ((∑ a ∈ S, R a : ℤ) : ℝ) := by
        rw [Fintype.sum_sigma, int_cast_sum, ← Finset.sum_coe_sort S (fun a ↦ (R a : ℝ))]
        exact Finset.sum_congr rfl fun a _ ↦ hp_div a.val
      have hsplit : ∑ x : (Σ a : ↥S, Star a.val), p x.2.2 =
          (∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S }, p x.val.2.2) +
          (∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∉ S }, p x.val.2.2) :=
        (Fintype.sum_subtype_add_sum_subtype (fun x : Σ a : ↥S, Star a.val ↦ x.2.1 ∈ S)
          (fun x ↦ p x.2.2)).symm
      let revIn : { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S } ≃
          { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S } :=
        { toFun := fun x ↦ ⟨⟨⟨x.val.2.1, x.property⟩, ⟨x.val.1.val, reverse x.val.2.2⟩⟩,
          x.val.1.property⟩
          invFun := fun x ↦ ⟨⟨⟨x.val.2.1, x.property⟩, ⟨x.val.1.val, reverse x.val.2.2⟩⟩,
            x.val.1.property⟩
          left_inv := fun x ↦ by
            rcases x with ⟨⟨⟨a, ha⟩, ⟨b, f⟩⟩, hb⟩
            exact Subtype.ext (Sigma.ext rfl (heq_of_eq (by simp [reverse_reverse])))
          right_inv := fun x ↦ by
            rcases x with ⟨⟨⟨a, ha⟩, ⟨b, f⟩⟩, hb⟩
            exact Subtype.ext (Sigma.ext rfl (heq_of_eq (by simp [reverse_reverse]))) }
      have hint_zero : ∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S }, p x.val.2.2 = 0 := by
        have hneg : ∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S }, p x.val.2.2 =
            -(∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S }, p x.val.2.2) := by
          calc ∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S }, p x.val.2.2
              = ∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S }, p (revIn x).val.2.2 :=
                (Fintype.sum_equiv revIn _ _ fun _ ↦ rfl).symm
            _ = ∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S }, -p x.val.2.2 :=
                Finset.sum_congr rfl fun x _ ↦ hp_skew x.val.2.2
            _ = -(∑ x : { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S }, p x.val.2.2) :=
                Finset.sum_neg_distrib (f := fun x : { x : Σ a : ↥S, Star a.val // x.2.1 ∈ S } ↦
                  p x.val.2.2)
        linarith
      change ∑ s : Star (⟨none⟩ : QuotVertex S), pq s.2 = ((-∑ a ∈ S, R a : ℤ) : ℝ)
      rw [hnone_sum, Int.cast_neg]; linarith
    · calc ∑ s : Star (⟨some a⟩ : QuotVertex S), pq s.2
          = ∑ s : Star a.val, pq ((quotStarSomeEquiv S a).symm s).2 :=
            Fintype.sum_equiv (quotStarSomeEquiv S a) _ _ fun s ↦ by rw [Equiv.symm_apply_apply]
        _ = ∑ s : Star a.val, p s.2 := Finset.sum_congr rfl fun _ _ ↦ rfl
        _ = (R a.val : ℝ) := hp_div a.val
  obtain ⟨tq, htq_skew, htq_div, htq_bounds⟩ :=
    exists_int_isSkewFlow_of_finite Rq pq hpq_skew hpq_div
  obtain ⟨text, htext_skew, htext_bounds⟩ := exists_global_skew_bounds p hp_skew
  let t : Total V → ℤ := fun e ↦
    if h : e.left ∈ S ∨ e.right ∈ S then
      tq (a := quotProj S e.left) (b := quotProj S e.right) ⟨e, rfl, rfl, h⟩
    else text e
  refine ⟨t, fun e ↦ ?_, fun e ↦ ?_, fun a ha ↦ ?_⟩
  · by_cases h : e.left ∈ S ∨ e.right ∈ S
    · have h' : (totalReverse V e).left ∈ S ∨ (totalReverse V e).right ∈ S := h.symm
      dsimp only [t]; rw [dite_eq_left h', dite_eq_left h]; exact htq_skew ⟨e, rfl, rfl, h⟩
    · have h' : ¬ ((totalReverse V e).left ∈ S ∨ (totalReverse V e).right ∈ S) :=
        fun hr ↦ h hr.symm
      dsimp only [t]; rw [dite_eq_right h', dite_eq_right h]; exact htext_skew e
  · by_cases h : e.left ∈ S ∨ e.right ∈ S
    · dsimp only [t]; rw [dite_eq_left h]; exact htq_bounds ⟨e, rfl, rfl, h⟩
    · dsimp only [t]; rw [dite_eq_right h]; exact htext_bounds e
  · calc ∑ s : Star a, t ⟨a, s.1, s.2⟩
        = ∑ s : Star a, tq ((quotStarSomeEquiv S ⟨a, ha⟩).symm s).2 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [t]; rw [dite_eq_left (Or.inl ha)]
          exact tq_eq_of_proj_eq tq ((quotProj_eq_some_iff S a ⟨a, ha⟩).mpr rfl) _ _ rfl
      _ = ∑ s : Star (⟨some ⟨a, ha⟩⟩ : QuotVertex S), tq s.2 :=
          (Fintype.sum_equiv (quotStarSomeEquiv S ⟨a, ha⟩) _ _ fun s ↦ by
            rw [Equiv.symm_apply_apply]).symm
      _ = R a := htq_div ⟨some ⟨a, ha⟩⟩

/-- **Skew-Symmetric Flow Rounding Theorem on Locally Finite Quivers**:
On any locally finite quiver `V` with involutive arrow reversal, every real skew-symmetric flow
`p` with integer vertex divergences `R : V → ℤ` can be rounded to an integer skew-symmetric flow
`t` with the exact same vertex divergences `R` such that `⌊p e⌋ ≤ t e ≤ ⌈p e⌉` for every arrow
`e`. -/
theorem exists_int_isSkewFlow_bounds [∀ a : V, Fintype (Star a)]
    (R : V → ℤ) (p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ)
    (hp_skew : IsSkewFlow p) (hp_div : HasVertexDivergence p (fun a ↦ (R a : ℝ))) :
    ∃ t : ∀ ⦃a b : V⦄, (a ⟶ b) → ℤ,
      IsSkewFlow t ∧
      HasVertexDivergence t R ∧
      ∀ ⦃a b : V⦄ (e : a ⟶ b), ⌊p e⌋ ≤ t e ∧ t e ≤ ⌈p e⌉ := by
  classical
  let _ : ∀ e : Total V, Finite (Set.Icc ⌊p e.hom⌋ ⌈p e.hom⌉) :=
    fun e ↦ (Set.finite_Icc ⌊p e.hom⌋ ⌈p e.hom⌉).to_subtype
  let X := ∀ e : Total V, Set.Icc ⌊p e.hom⌋ ⌈p e.hom⌉
  let C : (V ⊕ Total V) → Set X := Sum.elim
    (fun a ↦ {x : X | ∑ s : Star a, (x ⟨a, s.1, s.2⟩ : ℤ) = R a})
    (fun e ↦ {x : X | (x (totalReverse V e) : ℤ) = -(x e : ℤ)})
  have hclosed : ∀ i : V ⊕ Total V, IsClosed (C i) := by
    rintro (a | e)
    · have hcont : Continuous (fun x : X ↦ ∑ s : Star a, (x ⟨a, s.1, s.2⟩ : ℤ)) :=
        continuous_finsetSum Finset.univ fun s _ ↦
          continuous_subtypeVal.comp (continuous_apply (⟨a, s.1, s.2⟩ : Total V))
      exact isClosed_eq hcont continuous_const
    · have h1 : Continuous (fun x : X ↦ (x (totalReverse V e) : ℤ)) :=
        continuous_subtypeVal.comp (continuous_apply (totalReverse V e))
      have h2 : Continuous (fun x : X ↦ -(x e : ℤ)) :=
        (continuous_subtypeVal.comp (continuous_apply e)).neg
      exact isClosed_eq h1 h2
  have hfip : ∀ F : Finset (V ⊕ Total V), (⋂ i ∈ F, C i).Nonempty := by
    intro F
    let S : Finset V := F.biUnion (Sum.elim (fun a ↦ {a}) (fun _ ↦ ∅))
    obtain ⟨t, ht_skew, ht_bounds, ht_div⟩ :=
      exists_finset_approx_int_skewFlow R p hp_skew hp_div S
    refine ⟨fun e ↦ (⟨t e, ht_bounds e⟩ : Set.Icc ⌊p e.hom⌋ ⌈p e.hom⌉), ?_⟩
    simp only [Set.mem_iInter]
    rintro (a | e) hi
    · exact ht_div a (Finset.mem_biUnion.mpr ⟨Sum.inl a, hi, Finset.mem_singleton_self a⟩)
    · exact ht_skew e
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfip
  simp only [Set.mem_iInter] at hx
  exact ⟨fun ⦃a b⦄ e ↦ (x ⟨a, b, e⟩ : ℤ),
    fun a b e ↦ hx (Sum.inr ⟨a, b, e⟩),
    fun a ↦ hx (Sum.inl a),
    fun a b e ↦ (x ⟨a, b, e⟩).property⟩

/-- Floor-or-floor-plus-one rounding corollary on locally finite quivers: every real skew-symmetric
flow `p` with integer vertex divergences `R` admits an integer skew-symmetric flow `t` with
divergence `R` satisfying `t e = ⌊p e⌋ ∨ t e = ⌊p e⌋ + 1`, `|(t e : ℝ) - p e| < 1`, and
`|(t e : ℝ)| ≤ |p e| + 1` on every arrow `e`. -/
theorem exists_int_isSkewFlow_floor_or_floor_add_one [∀ a : V, Fintype (Star a)]
    (R : V → ℤ) (p : ∀ ⦃a b : V⦄, (a ⟶ b) → ℝ)
    (hp_skew : IsSkewFlow p) (hp_div : HasVertexDivergence p (fun a ↦ (R a : ℝ))) :
    ∃ t : ∀ ⦃a b : V⦄, (a ⟶ b) → ℤ,
      IsSkewFlow t ∧
      HasVertexDivergence t R ∧
      ∀ ⦃a b : V⦄ (e : a ⟶ b),
        (t e = ⌊p e⌋ ∨ t e = ⌊p e⌋ + 1) ∧
        |(t e : ℝ) - p e| < 1 ∧
        |(t e : ℝ)| ≤ |p e| + 1 := by
  obtain ⟨t, ht_skew, ht_div, ht_bounds⟩ :=
    exists_int_isSkewFlow_bounds R p hp_skew hp_div
  exact ⟨t, ht_skew, ht_div, fun _ _ e ↦
    floor_le_and_le_ceil_bounds (ht_bounds e).1 (ht_bounds e).2⟩

end LocallyFiniteRounding

end Quiver

/-! ### 5. Simple graph specialization -/

namespace SimpleGraph

section SkewFlowSimpleGraph

variable {V : Type u}

/-- Private vertex wrapper equipping a `SimpleGraph V` with its canonical symmetric quiver of
directed adjacencies. -/
private structure AdjQuiverVertex (G : SimpleGraph V) where
  val : V

private instance instQuiverAdjQuiverVertex (G : SimpleGraph V) : Quiver (AdjQuiverVertex G) where
  Hom a b := PLift (G.Adj a.val b.val)

private instance instHasInvolutiveReverseAdjQuiverVertex (G : SimpleGraph V) :
    Quiver.HasInvolutiveReverse (AdjQuiverVertex G) where
  reverse' e := ⟨e.down.symm⟩
  inv' _ := rfl

private def adjQuiverStarEquiv (G : SimpleGraph V) (a : AdjQuiverVertex G) :
    Quiver.Star a ≃ G.neighborSet a.val where
  toFun s := ⟨s.1.val, s.2.down⟩
  invFun v := ⟨⟨v.val⟩, ⟨v.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeStarAdjQuiverVertex (G : SimpleGraph V)
    [∀ u : V, Fintype (G.neighborSet u)] (a : AdjQuiverVertex G) : Fintype (Quiver.Star a) :=
  Fintype.ofEquiv (G.neighborSet a.val) (adjQuiverStarEquiv G a).symm

/-- **Simple-Graph Skew-Symmetric Flow Rounding**:
On any locally finite simple graph `G`, every real skew-symmetric edge function `p : V → V → ℝ`
with integer vertex sums `R : V → ℤ` can be rounded to an integer skew-symmetric function
`t : V → V → ℤ`, vanishing off edges of `G`, having the exact same vertex sums `R`, and
satisfying `⌊p u v⌋ ≤ t u v ≤ ⌈p u v⌉` (hence `|(t u v : ℝ) - p u v| < 1`) on every edge. -/
theorem exists_int_skewFlow_bounds (G : SimpleGraph V) [∀ u : V, Fintype (G.neighborSet u)]
    (R : V → ℤ) (p : V → V → ℝ)
    (hp_skew : ∀ u v : V, G.Adj u v → p v u = -p u v)
    (hp_div : ∀ u : V, ∑ v : G.neighborSet u, p u v = (R u : ℝ)) :
    ∃ t : V → V → ℤ,
      (∀ u v : V, t v u = -t u v) ∧
      (∀ u v : V, ¬ G.Adj u v → t u v = 0) ∧
      (∀ u : V, ∑ v : G.neighborSet u, t u v = R u) ∧
      (∀ u v : V, G.Adj u v →
        ⌊p u v⌋ ≤ t u v ∧ t u v ≤ ⌈p u v⌉ ∧ |(t u v : ℝ) - p u v| < 1) := by
  classical
  let pq : ∀ ⦃a b : AdjQuiverVertex G⦄, (a ⟶ b) → ℝ := fun ⦃a b⦄ _ ↦ p a.val b.val
  let Rq : AdjQuiverVertex G → ℤ := fun a ↦ R a.val
  have hpq_skew : Quiver.IsSkewFlow pq := fun a b e ↦ hp_skew a.val b.val e.down
  have hpq_div : Quiver.HasVertexDivergence pq (fun a ↦ (Rq a : ℝ)) := fun a ↦ by
    calc ∑ s : Quiver.Star a, pq s.2
        = ∑ v : G.neighborSet a.val, p a.val v :=
          Fintype.sum_equiv (adjQuiverStarEquiv G a) _ _ fun _ ↦ rfl
      _ = (R a.val : ℝ) := hp_div a.val
  obtain ⟨tq, htq_skew, htq_div, htq_bounds⟩ :=
    Quiver.exists_int_isSkewFlow_bounds Rq pq hpq_skew hpq_div
  let t : V → V → ℤ := fun u v ↦
    if h : G.Adj u v then tq (a := ⟨u⟩) (b := ⟨v⟩) ⟨h⟩ else 0
  refine ⟨t, fun u v ↦ ?_, fun u v h ↦ by simp [t, h], fun u ↦ ?_, fun u v h ↦ ?_⟩
  · by_cases h : G.Adj u v
    · dsimp only [t]; rw [dite_eq_left h.symm, dite_eq_left h]
      exact htq_skew (a := ⟨u⟩) (b := ⟨v⟩) ⟨h⟩
    · have h' : ¬ G.Adj v u := fun hv ↦ h hv.symm
      dsimp only [t]; rw [dite_eq_right h', dite_eq_right h, neg_zero]
  · calc ∑ v : G.neighborSet u, t u v
        = ∑ v : G.neighborSet u, tq ((adjQuiverStarEquiv G ⟨u⟩).symm v).2 :=
          Finset.sum_congr rfl fun v _ ↦ by
            have hv : G.Adj u v.val := (G.mem_neighborSet u v.val).mp v.property
            dsimp only [t, adjQuiverStarEquiv]; rw [dite_eq_left hv]; rfl
      _ = ∑ s : Quiver.Star (⟨u⟩ : AdjQuiverVertex G), tq s.2 :=
          (Fintype.sum_equiv (adjQuiverStarEquiv G ⟨u⟩) _ _ fun s ↦ by
            rw [Equiv.symm_apply_apply]).symm
      _ = R u := htq_div ⟨u⟩
  · have hb : ⌊p u v⌋ ≤ t u v ∧ t u v ≤ ⌈p u v⌉ := by
      simpa [t, h, pq] using htq_bounds (a := ⟨u⟩) (b := ⟨v⟩) ⟨h⟩
    have hlt1 : |(t u v : ℝ) - p u v| < 1 := by
      rw [abs_lt]
      have h1 : (⌊p u v⌋ : ℝ) ≤ (t u v : ℝ) := Int.cast_le.mpr hb.1
      have h2 : (t u v : ℝ) ≤ (⌈p u v⌉ : ℝ) := Int.cast_le.mpr hb.2
      have h3 : p u v < (⌊p u v⌋ : ℝ) + 1 := Int.lt_floor_add_one (p u v)
      have h4 : (⌈p u v⌉ : ℝ) < p u v + 1 := Int.ceil_lt_add_one (p u v)
      constructor <;> linarith
    exact ⟨hb.1, hb.2, hlt1⟩

private lemma sum_neighborFinset_eq_sum_neighborSet {M : Type w} [AddCommMonoid M]
    (G : SimpleGraph V) (u : V) [Fintype (G.neighborSet u)] (f : V → M) :
    ∑ v ∈ G.neighborFinset u, f v = ∑ v : G.neighborSet u, f v.val := by
  rw [← Finset.sum_coe_sort (G.neighborFinset u) f]
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun w ↦ by rw [mem_neighborFinset, mem_neighborSet])
    _ _ fun _ ↦ rfl

/-- Variant of `SimpleGraph.exists_int_skewFlow_bounds` stated with sums over `G.neighborFinset u`,
also recording `|(t u v : ℝ)| ≤ |p u v| + 1`. -/
theorem exists_int_skewFlow_neighborFinset (G : SimpleGraph V)
    [∀ u : V, Fintype (G.neighborSet u)]
    (R : V → ℤ) (p : V → V → ℝ)
    (hp_skew : ∀ u v : V, G.Adj u v → p v u = -p u v)
    (hp_div : ∀ u : V, ∑ v ∈ G.neighborFinset u, p u v = (R u : ℝ)) :
    ∃ t : V → V → ℤ,
      (∀ u v : V, t v u = -t u v) ∧
      (∀ u v : V, ¬ G.Adj u v → t u v = 0) ∧
      (∀ u : V, ∑ v ∈ G.neighborFinset u, t u v = R u) ∧
      (∀ u v : V, G.Adj u v →
        ⌊p u v⌋ ≤ t u v ∧ t u v ≤ ⌈p u v⌉ ∧
        |(t u v : ℝ) - p u v| < 1 ∧ |(t u v : ℝ)| ≤ |p u v| + 1) := by
  have hdiv_set : ∀ u : V, ∑ v : G.neighborSet u, p u v = (R u : ℝ) :=
    fun u ↦ (sum_neighborFinset_eq_sum_neighborSet G u (p u)).symm.trans (hp_div u)
  obtain ⟨t, ht_skew, ht_zero, ht_div, ht_bounds⟩ :=
    exists_int_skewFlow_bounds G R p hp_skew hdiv_set
  refine ⟨t, ht_skew, ht_zero,
    fun u ↦ (sum_neighborFinset_eq_sum_neighborSet G u (t u)).trans (ht_div u), fun u v h ↦ ?_⟩
  obtain ⟨hlo, hhi, hlt1⟩ := ht_bounds u v h
  have habs : |(t u v : ℝ)| ≤ |p u v| + 1 := by
    have htri : |(t u v : ℝ) - p u v + p u v| ≤ |(t u v : ℝ) - p u v| + |p u v| := abs_add_le _ _
    rw [sub_add_cancel] at htri; linarith
  exact ⟨hlo, hhi, hlt1, habs⟩

end SkewFlowSimpleGraph

end SimpleGraph

/-! ### 6. Concrete nontrivial positive and sharpness witnesses -/

namespace Quiver

section SkewFlowWitnesses

/-- Three-vertex complete symmetric quiver on `Fin 3`, with one directed arrow between every pair
of distinct vertices and involutive arrow reversal. -/
@[ext]
structure SymTriangleQuiver : Type where
  /-- Vertex index in `Fin 3`. -/
  val : Fin 3
deriving DecidableEq

/-- `SymTriangleQuiver` is finite. -/
instance instFintypeSymTriangleQuiver : Fintype SymTriangleQuiver :=
  Fintype.ofEquiv (Fin 3)
    { toFun := SymTriangleQuiver.mk, invFun := SymTriangleQuiver.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- `SymTriangleQuiver` is nontrivial. -/
instance instNontrivialSymTriangleQuiver : Nontrivial SymTriangleQuiver :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- Symmetric complete quiver structure on `SymTriangleQuiver`. -/
instance instQuiverSymTriangleQuiver : Quiver.{0} SymTriangleQuiver where
  Hom a b := PLift (a ≠ b)

/-- Involutive arrow reversal on `SymTriangleQuiver`. -/
instance instHasInvolutiveReverseSymTriangleQuiver : HasInvolutiveReverse SymTriangleQuiver where
  reverse' e := ⟨e.down.symm⟩
  inv' _ := rfl

/-- Every vertex of `SymTriangleQuiver` has finite outgoing star. -/
instance instFintypeStarSymTriangleQuiver (a : SymTriangleQuiver) : Fintype (Star a) :=
  Fintype.ofEquiv {b : SymTriangleQuiver // a ≠ b}
    { toFun := fun b ↦ ⟨b.val, ⟨b.property⟩⟩, invFun := fun s ↦ ⟨s.1, s.2.down⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

namespace SymTriangleQuiver

@[simp]
theorem reverse_mk {a b : SymTriangleQuiver} (h : a ≠ b) :
    reverse (a := a) (b := b) (PLift.up h) = PLift.up h.symm := rfl

private lemma star_sum_eq (f : ∀ ⦃a b : SymTriangleQuiver⦄, (a ⟶ b) → ℝ)
    (a b c : SymTriangleQuiver) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huniv : ∀ x : SymTriangleQuiver, x = a ∨ x = b ∨ x = c) :
    ∑ s : Star a, f s.2 = f (a := a) (b := b) ⟨hab⟩ + f (a := a) (b := c) ⟨hac⟩ := by
  classical
  let s₁ : Star a := ⟨b, ⟨hab⟩⟩
  let s₂ : Star a := ⟨c, ⟨hac⟩⟩
  have hne : s₁ ≠ s₂ := fun h ↦ hbc (congrArg Sigma.fst h)
  have hfin : (Finset.univ : Finset (Star a)) = {s₁, s₂} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases huniv s.1 with h | h | h
    · exact False.elim (s.2.down h.symm)
    · left; cases s; subst h; rfl
    · right; cases s; subst h; rfl
  rw [hfin, Finset.sum_pair hne]

/-- Positive rounding witness on `SymTriangleQuiver` with zero target divergence: the strictly
fractional cyclic skew-flow assigning `1/3` along `0 → 1 → 2 → 0` and `-1/3` in reverse admits an
exact integer skew-flow rounding in `[⌊p e⌋, ⌈p e⌉]`. -/
theorem exists_int_rounding_zero_div :
    let p : ∀ ⦃a b : SymTriangleQuiver⦄, (a ⟶ b) → ℝ := fun ⦃a b⦄ _ ↦
      if b.val = a.val + 1 then (1 / 3 : ℝ) else -(1 / 3 : ℝ)
    IsSkewFlow p ∧
    HasVertexDivergence p (fun _ ↦ ((0 : ℤ) : ℝ)) ∧
    (∀ ⦃a b : SymTriangleQuiver⦄ (e : a ⟶ b), ¬ ∃ k : ℤ, (k : ℝ) = p e) ∧
    ∃ t : ∀ ⦃a b : SymTriangleQuiver⦄, (a ⟶ b) → ℤ,
      IsSkewFlow t ∧
      HasVertexDivergence t (fun _ ↦ (0 : ℤ)) ∧
      ∀ ⦃a b : SymTriangleQuiver⦄ (e : a ⟶ b), ⌊p e⌋ ≤ t e ∧ t e ≤ ⌈p e⌉ := by
  intro p
  have hp_skew : IsSkewFlow p := by
    intro ⟨a⟩ ⟨b⟩ ⟨hne⟩
    have hne' : a ≠ b := fun h ↦ hne (congrArg SymTriangleQuiver.mk h)
    fin_cases a <;> fin_cases b <;> first | exact False.elim (hne' rfl) | simp [p]
  have huniv : ∀ x : SymTriangleQuiver, x = ⟨0⟩ ∨ x = ⟨1⟩ ∨ x = ⟨2⟩ := by
    rintro ⟨x⟩; fin_cases x <;> simp
  have hp_div : HasVertexDivergence p (fun _ ↦ ((0 : ℤ) : ℝ)) := by
    rintro ⟨a⟩; fin_cases a
    · change ∑ s : Star (⟨0⟩ : SymTriangleQuiver), p s.2 = ((0 : ℤ) : ℝ)
      rw [star_sum_eq p ⟨0⟩ ⟨1⟩ ⟨2⟩ (by decide) (by decide) (by decide) huniv]; simp [p]
    · change ∑ s : Star (⟨1⟩ : SymTriangleQuiver), p s.2 = ((0 : ℤ) : ℝ)
      rw [star_sum_eq p ⟨1⟩ ⟨2⟩ ⟨0⟩ (by decide) (by decide) (by decide) (fun x ↦ by
        rcases huniv x with h | h | h <;> tauto)]; simp [p]
    · change ∑ s : Star (⟨2⟩ : SymTriangleQuiver), p s.2 = ((0 : ℤ) : ℝ)
      rw [star_sum_eq p ⟨2⟩ ⟨0⟩ ⟨1⟩ (by decide) (by decide) (by decide) (fun x ↦ by
        rcases huniv x with h | h | h <;> tauto)]; simp [p]
  have hp_frac : ∀ ⦃a b : SymTriangleQuiver⦄ (e : a ⟶ b), ¬ ∃ k : ℤ, (k : ℝ) = p e := by
    intro ⟨a⟩ ⟨b⟩ ⟨hne⟩ ⟨k, hk⟩
    have hcase : p (a := ⟨a⟩) (b := ⟨b⟩) ⟨hne⟩ = 1 / 3 ∨
        p (a := ⟨a⟩) (b := ⟨b⟩) ⟨hne⟩ = -(1 / 3) := by dsimp [p]; split_ifs <;> simp
    have h3 : (3 * k : ℤ) = 1 ∨ (3 * k : ℤ) = -1 := by
      rcases hcase with h | h
      · exact Or.inl (Int.cast_injective (α := ℝ) (by push_cast; linarith))
      · exact Or.inr (Int.cast_injective (α := ℝ) (by push_cast; linarith))
    omega
  exact ⟨hp_skew, hp_div, hp_frac, exists_int_isSkewFlow_bounds _ p hp_skew hp_div⟩

/-- Positive rounding witness on `SymTriangleQuiver` with nonzero target divergence
`R = (1, -1, 0)`: the strictly fractional skew-flow `(0 → 1 : 2/3, 0 → 2 : 1/3, 2 → 1 : 1/3)`
admits a nontrivial integer skew-flow rounding `t` in `[⌊p e⌋, ⌈p e⌉]`. -/
theorem exists_int_rounding_nonzero_div :
    let R : SymTriangleQuiver → ℤ := fun a ↦
      if a.val = 0 then 1 else if a.val = 1 then -1 else 0
    let p : ∀ ⦃a b : SymTriangleQuiver⦄, (a ⟶ b) → ℝ := fun ⦃a b⦄ _ ↦
      if a.val = 0 ∧ b.val = 1 then (2 / 3 : ℝ)
      else if a.val = 1 ∧ b.val = 0 then -(2 / 3 : ℝ)
      else if (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) then (1 / 3 : ℝ)
      else -(1 / 3 : ℝ)
    IsSkewFlow p ∧
    HasVertexDivergence p (fun a ↦ (R a : ℝ)) ∧
    ∃ t : ∀ ⦃a b : SymTriangleQuiver⦄, (a ⟶ b) → ℤ,
      IsSkewFlow t ∧
      HasVertexDivergence t R ∧
      (∃ (a b : SymTriangleQuiver) (e : a ⟶ b), t e ≠ 0) ∧
      ∀ ⦃a b : SymTriangleQuiver⦄ (e : a ⟶ b), ⌊p e⌋ ≤ t e ∧ t e ≤ ⌈p e⌉ := by
  intro R p
  have hp_skew : IsSkewFlow p := by
    intro ⟨a⟩ ⟨b⟩ ⟨hne⟩
    have hne' : a ≠ b := fun h ↦ hne (congrArg SymTriangleQuiver.mk h)
    fin_cases a <;> fin_cases b <;> first | exact False.elim (hne' rfl) | simp [p]
  have huniv : ∀ x : SymTriangleQuiver, x = ⟨0⟩ ∨ x = ⟨1⟩ ∨ x = ⟨2⟩ := by
    rintro ⟨x⟩; fin_cases x <;> simp
  have hp_div : HasVertexDivergence p (fun a ↦ (R a : ℝ)) := by
    rintro ⟨a⟩; fin_cases a
    · change ∑ s : Star (⟨0⟩ : SymTriangleQuiver), p s.2 = (R ⟨0⟩ : ℝ)
      rw [star_sum_eq p ⟨0⟩ ⟨1⟩ ⟨2⟩ (by decide) (by decide) (by decide) huniv]
      simp [p, R]; norm_num
    · change ∑ s : Star (⟨1⟩ : SymTriangleQuiver), p s.2 = (R ⟨1⟩ : ℝ)
      rw [star_sum_eq p ⟨1⟩ ⟨2⟩ ⟨0⟩ (by decide) (by decide) (by decide) (fun x ↦ by
        rcases huniv x with h | h | h <;> tauto)]
      simp [p, R]; norm_num
    · change ∑ s : Star (⟨2⟩ : SymTriangleQuiver), p s.2 = (R ⟨2⟩ : ℝ)
      rw [star_sum_eq p ⟨2⟩ ⟨0⟩ ⟨1⟩ (by decide) (by decide) (by decide) (fun x ↦ by
        rcases huniv x with h | h | h <;> tauto)]
      simp [p, R]
  obtain ⟨t, ht_skew, ht_div, ht_bounds⟩ := exists_int_isSkewFlow_bounds R p hp_skew hp_div
  have ht_nontriv : ∃ (a b : SymTriangleQuiver) (e : a ⟶ b), t e ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := ht_div ⟨0⟩
    rw [Finset.sum_eq_zero fun s _ ↦ hall ⟨0⟩ s.1 s.2] at h0
    simp [R] at h0
  exact ⟨hp_skew, hp_div, t, ht_skew, ht_div, ht_nontriv, ht_bounds⟩

end SymTriangleQuiver

/-- Two-vertex symmetric quiver with opposite arrows `v0 ⟶ v1` and `v1 ⟶ v0`, used to witness
sharpness of the integer-divergence hypothesis. -/
inductive SymTwoVertexQuiver : Type
  /-- First vertex. -/
  | v0 : SymTwoVertexQuiver
  /-- Second vertex. -/
  | v1 : SymTwoVertexQuiver
deriving DecidableEq

/-- `SymTwoVertexQuiver` is finite. -/
instance instFintypeSymTwoVertexQuiver : Fintype SymTwoVertexQuiver :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .v1 else .v0
      invFun := fun | .v0 => false | .v1 => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- `SymTwoVertexQuiver` is nontrivial. -/
instance instNontrivialSymTwoVertexQuiver : Nontrivial SymTwoVertexQuiver :=
  ⟨⟨.v0, .v1, by decide⟩⟩

/-- Symmetric quiver structure on `SymTwoVertexQuiver`. -/
instance instQuiverSymTwoVertexQuiver : Quiver.{0} SymTwoVertexQuiver where
  Hom a b := PLift (a ≠ b)

/-- Involutive arrow reversal on `SymTwoVertexQuiver`. -/
instance instHasInvolutiveReverseSymTwoVertexQuiver : HasInvolutiveReverse SymTwoVertexQuiver where
  reverse' e := ⟨e.down.symm⟩
  inv' _ := rfl

/-- Every vertex of `SymTwoVertexQuiver` has finite outgoing star. -/
instance instFintypeStarSymTwoVertexQuiver (a : SymTwoVertexQuiver) : Fintype (Star a) :=
  Fintype.ofEquiv {b : SymTwoVertexQuiver // a ≠ b}
    { toFun := fun b ↦ ⟨b.val, ⟨b.property⟩⟩, invFun := fun s ↦ ⟨s.1, s.2.down⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

@[simp]
theorem SymTwoVertexQuiver.reverse_mk {a b : SymTwoVertexQuiver} (h : a ≠ b) :
    reverse (a := a) (b := b) (PLift.up h) = PLift.up h.symm := rfl

/-- Integrality sharpness witness: on `SymTwoVertexQuiver`, there is a real skew-symmetric flow
with vertex divergence `(1/2, -1/2)`, yet no integer-valued arrow labelling has real vertex
divergence `(1/2, -1/2)`. -/
theorem SymTwoVertexQuiver.not_exists_int_skewFlow_half_div :
    let R : SymTwoVertexQuiver → ℝ := fun | .v0 => (1 / 2 : ℝ) | .v1 => -(1 / 2 : ℝ)
    (∃ p : ∀ ⦃a b : SymTwoVertexQuiver⦄, (a ⟶ b) → ℝ,
      IsSkewFlow p ∧ HasVertexDivergence p R) ∧
    ¬ ∃ t : ∀ ⦃a b : SymTwoVertexQuiver⦄, (a ⟶ b) → ℤ,
      HasVertexDivergence (fun ⦃_ _⦄ e ↦ (t e : ℝ)) R := by
  intro R
  have hstar0 : (Finset.univ : Finset (Star SymTwoVertexQuiver.v0)) =
      {⟨SymTwoVertexQuiver.v1, ⟨by decide⟩⟩} := by
    ext ⟨b, ⟨hb⟩⟩; cases b
    · exact False.elim (hb rfl)
    · simp
  have hstar1 : (Finset.univ : Finset (Star SymTwoVertexQuiver.v1)) =
      {⟨SymTwoVertexQuiver.v0, ⟨by decide⟩⟩} := by
    ext ⟨b, ⟨hb⟩⟩; cases b
    · simp
    · exact False.elim (hb rfl)
  constructor
  · refine ⟨fun ⦃a _⦄ _ ↦ match a with | .v0 => (1 / 2 : ℝ) | .v1 => -(1 / 2 : ℝ), ?_, ?_⟩
    · intro a b ⟨hab⟩
      cases a <;> cases b <;> first | exact False.elim (hab rfl) | simp
    · intro a; cases a
      · rw [hstar0, Finset.sum_singleton]
      · rw [hstar1, Finset.sum_singleton]
  · rintro ⟨t, ht⟩
    have h0 := ht .v0
    rw [hstar0, Finset.sum_singleton] at h0
    have h2 : (2 * t (a := .v0) (b := .v1) ⟨by decide⟩ : ℤ) = 1 :=
      Int.cast_injective (α := ℝ) (by push_cast; dsimp [R] at h0; linarith)
    omega

end SkewFlowWitnesses

end Quiver
