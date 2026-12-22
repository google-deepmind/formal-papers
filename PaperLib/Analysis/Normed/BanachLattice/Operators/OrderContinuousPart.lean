module

public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Distinguished Subset Classes and the Order-Continuous Part of a Banach Lattice

This module develops the foundational sequential convergence notions on `OrderedDual`, the
distinguished subset classes on Banach spaces and Banach lattices, and the order-continuous part
$E^a$ (`BanachLattice.orderContinuousPart`):

1. **Weak-* and weak sequential convergence on `OrderedDual`**:
   - `OrderedDual.IsWeakStarNullSeq`, `OrderedDual.IsWeakStarTendsto`, `OrderedDual.IsWeakNullSeq`.
2. **Distinguished subset classes** (`def:blo-ocp-sets`):
   - `BanachLattice.IsLimitedSet`, `BanachLattice.IsDunfordPettisSet`, `BanachLattice.solidHull`,
     `BanachLattice.IsDisjointSeq`, `BanachLattice.IsLWeaklyCompactSet`,
     `BanachLattice.IsAlmostOrderBoundedSet`, `BanachLattice.IsAlmostLimitedSet`, together with
     automatic norm-boundedness, truncation characterizations, and disjointness algebra.
3. **The order-continuous part $E^a$** (`prop:blo-ocp-structure`):
   - `BanachLattice.orderContinuousPart`: norm-closed solid Banach sublattice of `E` carrying
     `HasOrderContinuousNorm (orderContinuousPart E)`, with disjoint-sequence and L-weakly-compact
     order-interval characterizations.

## Main declarations

- `OrderedDual.IsWeakStarNullSeq`, `OrderedDual.IsWeakStarTendsto`, `OrderedDual.IsWeakNullSeq`
- `BanachLattice.IsLimitedSet`, `BanachLattice.IsDunfordPettisSet`, `BanachLattice.solidHull`,
  `BanachLattice.IsDisjointSeq`, `BanachLattice.IsLWeaklyCompactSet`,
  `BanachLattice.IsAlmostOrderBoundedSet`, `BanachLattice.IsAlmostLimitedSet`
- `BanachLattice.forall_antitone_le_tendsto_iff_disjoint_tendsto_zero`,
  `BanachLattice.orderContinuousPart`,
  `BanachLattice.mem_orderContinuousPart_iff_disjoint_tendsto_zero`,
  `BanachLattice.mem_orderContinuousPart_iff_isLWeaklyCompactSet_Icc`,
  `BanachLattice.isClosed_orderContinuousPart`, `BanachLattice.orderContinuousPart_solid`,
  `BanachLattice.instHasOrderContinuousNormOrderContinuousPart`,
  `BanachLattice.orderContinuousPart_eq_top_iff`,
  `BanachLattice.IsLWeaklyCompactSet.subset_orderContinuousPart`

## References

* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### 1. Weak-* and Weak Sequential Convergence on `OrderedDual` -/

namespace OrderedDual

section WeakStarAndWeak

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A sequence `f : ℕ → OrderedDual X` is weak*-null if `f n x → 0` for every `x : X`. -/
def IsWeakStarNullSeq (f : ℕ → OrderedDual X) : Prop :=
  ∀ x : X, Tendsto (fun n ↦ ofOrderedDual (f n) x) atTop (𝓝 0)

theorem isWeakStarNullSeq_def (f : ℕ → OrderedDual X) :
    IsWeakStarNullSeq f ↔ ∀ x : X, Tendsto (fun n ↦ ofOrderedDual (f n) x) atTop (𝓝 0) :=
  Iff.rfl

@[simp, grind =]
theorem isWeakStarNullSeq_iff_tendsto_toWeakDual {f : ℕ → OrderedDual X} :
    IsWeakStarNullSeq f ↔
      Tendsto (fun n ↦ StrongDual.toWeakDual (ofOrderedDual (f n))) atTop (𝓝 0) := by
  rw [WeakDual.tendsto_iff_forall_eval_tendsto]; rfl

/-- Every weak*-null sequence in `OrderedDual X` on a complete space is uniformly norm-bounded. -/
theorem IsWeakStarNullSeq.exists_norm_le [CompleteSpace X] {f : ℕ → OrderedDual X}
    (hf : IsWeakStarNullSeq f) : ∃ M ≥ 0, ∀ n, ‖f n‖ ≤ M := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun n ↦ ofOrderedDual (f n)) fun x ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (isBounded_range_of_tendsto _ ((isWeakStarNullSeq_def f).mp hf x))
    exact ⟨C, fun n ↦ hC _ (mem_range_self n)⟩
  exact ⟨max M 0, le_max_right M 0, fun n ↦
    (norm_ofOrderedDual (f n)).symm.trans_le ((hM n).trans (le_max_left M 0))⟩

/-- A sequence `f : ℕ → OrderedDual X` converges weak* to `g : OrderedDual X`. -/
def IsWeakStarTendsto (f : ℕ → OrderedDual X) (g : OrderedDual X) : Prop :=
  ∀ x : X, Tendsto (fun n ↦ ofOrderedDual (f n) x) atTop (𝓝 (ofOrderedDual g x))

theorem isWeakStarTendsto_def (f : ℕ → OrderedDual X) (g : OrderedDual X) :
    IsWeakStarTendsto f g ↔
      ∀ x : X, Tendsto (fun n ↦ ofOrderedDual (f n) x) atTop (𝓝 (ofOrderedDual g x)) :=
  Iff.rfl

@[grind =]
theorem isWeakStarTendsto_iff_tendsto_toWeakDual {f : ℕ → OrderedDual X} {g : OrderedDual X} :
    IsWeakStarTendsto f g ↔ Tendsto (fun n ↦ StrongDual.toWeakDual (ofOrderedDual (f n))) atTop
      (𝓝 (StrongDual.toWeakDual (ofOrderedDual g))) := by
  rw [WeakDual.tendsto_iff_forall_eval_tendsto]; rfl

@[simp]
theorem isWeakStarTendsto_zero_iff {f : ℕ → OrderedDual X} :
    IsWeakStarTendsto f 0 ↔ IsWeakStarNullSeq f := by
  simp [isWeakStarTendsto_def, isWeakStarNullSeq_def, -isWeakStarNullSeq_iff_tendsto_toWeakDual]

theorem isWeakStarTendsto_iff_sub_isWeakStarNullSeq {f : ℕ → OrderedDual X} {g : OrderedDual X} :
    IsWeakStarTendsto f g ↔ IsWeakStarNullSeq (fun n ↦ f n - g) := by
  simp only [isWeakStarTendsto_def, isWeakStarNullSeq_def, map_sub, sub_apply,
    tendsto_sub_nhds_zero_iff]

/-- A sequence `f : ℕ → OrderedDual X` is weakly null in `WeakSpace ℝ (OrderedDual X)`. -/
def IsWeakNullSeq (f : ℕ → OrderedDual X) : Prop :=
  Tendsto (fun n ↦ toWeakSpace ℝ (OrderedDual X) (f n)) atTop (𝓝 0)

theorem isWeakNullSeq_def (f : ℕ → OrderedDual X) :
    IsWeakNullSeq f ↔ Tendsto (fun n ↦ toWeakSpace ℝ (OrderedDual X) (f n)) atTop (𝓝 0) :=
  Iff.rfl

@[grind =]
theorem isWeakNullSeq_iff_ofOrderedDual {f : ℕ → OrderedDual X} :
    IsWeakNullSeq f ↔
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (ofOrderedDual (f n))) atTop (𝓝 0) := by
  rw [isWeakNullSeq_def]
  have h0_ord : (0 : WeakSpace ℝ (OrderedDual X)) = toWeakSpace ℝ (OrderedDual X) 0 := rfl
  have h0_str : (0 : WeakSpace ℝ (StrongDual ℝ X)) = toWeakSpace ℝ (StrongDual ℝ X) 0 := rfl
  rw [h0_ord, h0_str, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  exact ⟨fun h Ψ ↦ by
      simpa using h (Ψ.comp (ofOrderedDual (X := X)).toContinuousLinearEquiv.toContinuousLinearMap),
    fun h Ψ ↦ by
      simpa using h (Ψ.comp (toOrderedDual (X := X)).toContinuousLinearEquiv.toContinuousLinearMap)⟩

/-- Every weakly null sequence in `OrderedDual X` is weak*-null. -/
theorem IsWeakNullSeq.isWeakStarNullSeq {f : ℕ → OrderedDual X} (hf : IsWeakNullSeq f) :
    IsWeakStarNullSeq f := fun x ↦ by
  have hf' := isWeakNullSeq_iff_ofOrderedDual.mp hf
  have h0 : (0 : WeakSpace ℝ (StrongDual ℝ X)) = toWeakSpace ℝ (StrongDual ℝ X) 0 := rfl
  rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hf'
  simpa using hf' (NormedSpace.inclusionInDoubleDual ℝ X x)

end WeakStarAndWeak

end OrderedDual

/-! ### 2. Distinguished Subset Classes on Banach Spaces and Banach Lattices -/

namespace BanachLattice

section BanachSpaceSets

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A subset `A ⊆ X` is *limited* if it is norm-bounded and every weak*-null sequence in
`StrongDual ℝ X` converges to `0` uniformly on `A`. -/
def IsLimitedSet (A : Set X) : Prop :=
  Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ X,
    (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) → ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ ε

theorem isLimitedSet_def (A : Set X) :
    IsLimitedSet A ↔ Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ X,
      (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ ε := Iff.rfl

@[grind =]
theorem isLimitedSet_iff {A : Set X} :
    IsLimitedSet A ↔ Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ X,
      (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ ε := Iff.rfl

theorem IsLimitedSet.isBounded {A : Set X} (hA : IsLimitedSet A) : Bornology.IsBounded A := hA.1

/-- A subset `A ⊆ X` is a *Dunford–Pettis set* if it is norm-bounded and every weakly null sequence
in `StrongDual ℝ X` converges to `0` uniformly on `A`. -/
def IsDunfordPettisSet (A : Set X) : Prop :=
  Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ X,
    Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (f n)) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ ε

theorem isDunfordPettisSet_def (A : Set X) :
    IsDunfordPettisSet A ↔ Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ X,
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (f n)) atTop (𝓝 0) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ ε := Iff.rfl

@[grind =]
theorem isDunfordPettisSet_iff {A : Set X} :
    IsDunfordPettisSet A ↔ Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ X,
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (f n)) atTop (𝓝 0) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ ε := Iff.rfl

theorem IsDunfordPettisSet.isBounded {A : Set X} (hA : IsDunfordPettisSet A) :
    Bornology.IsBounded A := hA.1

private lemma eventually_abs_le_iff_tendsto_sSup {A : Set X} (hne : A.Nonempty)
    (hbdd : Bornology.IsBounded A) (g : ℕ → StrongDual ℝ X) :
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |g n x| ≤ ε) ↔
      Tendsto (fun n ↦ sSup ((fun x ↦ |g n x|) '' A)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hba (n : ℕ) : BddAbove ((fun x ↦ |g n x|) '' A) := ⟨‖g n‖ * max C 0, by
    rintro _ ⟨x, hx, rfl⟩
    exact ((g n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _))⟩
  have h0 (n : ℕ) : 0 ≤ sSup ((fun x ↦ |g n x|) '' A) :=
    (abs_nonneg (g n hne.some)).trans (le_csSup (hba n) ⟨hne.some, hne.some_mem, rfl⟩)
  refine ⟨fun h ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ (h (ε / 2) (half_pos hε)).mono fun n hn ↦ ?_,
    fun h ε hε ↦ ((Metric.tendsto_nhds.mp h) ε hε).mono fun n hn x hx ↦ ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
    exact (csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hn x hx)).trans_lt
      (half_lt_self hε)
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)] at hn
    exact (le_csSup (hba n) ⟨x, hx, rfl⟩).trans hn.le

/-- Supremum characterization of `IsLimitedSet` for nonempty sets. -/
theorem isLimitedSet_iff_sSup {A : Set X} (hne : A.Nonempty) :
    IsLimitedSet A ↔ Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ X,
      (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
        Tendsto (fun n ↦ sSup ((fun x ↦ |f n x|) '' A)) atTop (𝓝 0) :=
  and_congr_right fun hbdd ↦ forall₂_congr fun f _ ↦ eventually_abs_le_iff_tendsto_sSup hne hbdd f

/-- Supremum characterization of `IsDunfordPettisSet` for nonempty sets. -/
theorem isDunfordPettisSet_iff_sSup {A : Set X} (hne : A.Nonempty) :
    IsDunfordPettisSet A ↔ Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ X,
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (f n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ sSup ((fun x ↦ |f n x|) '' A)) atTop (𝓝 0) :=
  and_congr_right fun hbdd ↦ forall₂_congr fun f _ ↦ eventually_abs_le_iff_tendsto_sSup hne hbdd f

theorem IsLimitedSet.subset {A B : Set X} (hB : IsLimitedSet B) (hAB : A ⊆ B) : IsLimitedSet A :=
  ⟨hB.1.subset hAB, fun f hf ε hε ↦ (hB.2 f hf ε hε).mono fun _ hn x hx ↦ hn x (hAB hx)⟩

theorem IsDunfordPettisSet.subset {A B : Set X} (hB : IsDunfordPettisSet B) (hAB : A ⊆ B) :
    IsDunfordPettisSet A :=
  ⟨hB.1.subset hAB, fun f hf ε hε ↦ (hB.2 f hf ε hε).mono fun _ hn x hx ↦ hn x (hAB hx)⟩

@[simp] theorem isLimitedSet_empty : IsLimitedSet (∅ : Set X) :=
  ⟨isBounded_empty, fun _ _ _ _ ↦ Eventually.of_forall fun _ _ hx ↦ hx.elim⟩

@[simp] theorem isDunfordPettisSet_empty : IsDunfordPettisSet (∅ : Set X) :=
  ⟨isBounded_empty, fun _ _ _ _ ↦ Eventually.of_forall fun _ _ hx ↦ hx.elim⟩

@[simp]
theorem isLimitedSet_singleton (x : X) : IsLimitedSet ({x} : Set X) :=
  ⟨isBounded_singleton, fun f hf ε hε ↦
    ((Metric.tendsto_nhds.mp (hf x)) ε hε).mono fun _ hn y hy ↦ by
      rw [mem_singleton_iff.mp hy]; simpa [Real.dist_eq] using hn.le⟩

/-- Every limited set is a Dunford–Pettis set. -/
theorem IsLimitedSet.isDunfordPettisSet {A : Set X} (hA : IsLimitedSet A) :
    IsDunfordPettisSet A := ⟨hA.1, fun f hf ↦ hA.2 f <|
  OrderedDual.IsWeakNullSeq.isWeakStarNullSeq (f := fun n ↦ OrderedDual.toOrderedDual (f n))
    (OrderedDual.isWeakNullSeq_iff_ofOrderedDual.mpr hf)⟩

@[simp] theorem isDunfordPettisSet_singleton (x : X) : IsDunfordPettisSet ({x} : Set X) :=
  (isLimitedSet_singleton x).isDunfordPettisSet

theorem IsLimitedSet.union {A B : Set X} (hA : IsLimitedSet A) (hB : IsLimitedSet B) :
    IsLimitedSet (A ∪ B) :=
  ⟨hA.1.union hB.1, fun f hf ε hε ↦ ((hA.2 f hf ε hε).and (hB.2 f hf ε hε)).mono
    fun _ ⟨ha, hb⟩ x hx ↦ hx.elim (ha x) (hb x)⟩

theorem IsDunfordPettisSet.union {A B : Set X} (hA : IsDunfordPettisSet A)
    (hB : IsDunfordPettisSet B) : IsDunfordPettisSet (A ∪ B) :=
  ⟨hA.1.union hB.1, fun f hf ε hε ↦ ((hA.2 f hf ε hε).and (hB.2 f hf ε hε)).mono
    fun _ ⟨ha, hb⟩ x hx ↦ hx.elim (ha x) (hb x)⟩

/-- Continuous linear images of limited sets are limited. -/
theorem IsLimitedSet.image {A : Set X} (hA : IsLimitedSet A) (T : X →L[ℝ] Y) :
    IsLimitedSet (T '' A) := by
  refine ⟨T.lipschitzWith.isBounded_image hA.1, fun g hg ε hε ↦ ?_⟩
  refine (hA.2 (fun n ↦ (g n).comp T) (fun x ↦ hg (T x)) ε hε).mono fun _ hn _ hy ↦ ?_
  rcases hy with ⟨x, hx, rfl⟩; exact hn x hx

/-- Continuous linear images of Dunford–Pettis sets are Dunford–Pettis sets. -/
theorem IsDunfordPettisSet.image {A : Set X} (hA : IsDunfordPettisSet A) (T : X →L[ℝ] Y) :
    IsDunfordPettisSet (T '' A) := by
  refine ⟨T.lipschitzWith.isBounded_image hA.1, fun g hg ε hε ↦ ?_⟩
  let P : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ T
  have hf : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (P (g n))) atTop (𝓝 0) := by
    have hm := ((WeakSpace.map P).continuous.tendsto 0).comp hg
    rwa [map_zero] at hm
  refine (hA.2 (fun n ↦ P (g n)) hf ε hε).mono fun _ hn _ hy ↦ ?_
  rcases hy with ⟨x, hx, rfl⟩; exact hn x hx

/-- Pointwise addition of limited sets is limited. -/
theorem IsLimitedSet.add {A B : Set X} (hA : IsLimitedSet A) (hB : IsLimitedSet B) :
    IsLimitedSet (A + B) := by
  refine ⟨hA.1.add hB.1, fun f hf ε hε ↦ ?_⟩
  filter_upwards [hA.2 f hf (ε / 2) (half_pos hε), hB.2 f hf (ε / 2) (half_pos hε)] with n ha hb
  rintro _ ⟨a, haA, b, hbB, rfl⟩
  exact (map_add (f n) a b ▸ abs_add_le _ _).trans (by linarith [ha a haA, hb b hbB])

/-- Translation preserves `IsLimitedSet`. -/
theorem IsLimitedSet.add_left {A : Set X} (hA : IsLimitedSet A) (x₀ : X) :
    IsLimitedSet ((x₀ + ·) '' A) := by
  simpa only [singleton_add] using (isLimitedSet_singleton x₀).add hA

end BanachSpaceSets

end BanachLattice

namespace TotallyBounded

open BanachLattice

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a complete real seminormed space, every totally bounded set is limited. -/
theorem isLimitedSet [CompleteSpace X] {A : Set X} (hA : TotallyBounded A) :
    IsLimitedSet A := by
  refine ⟨hA.isBounded, fun f hf ε hε ↦ ?_⟩
  have hf' : OrderedDual.IsWeakStarNullSeq (fun n ↦ OrderedDual.toOrderedDual (f n)) := hf
  obtain ⟨M, hM0, hM⟩ := hf'.exists_norm_le
  let δ : ℝ := ε / (2 * (M + 1))
  obtain ⟨t, htfin, ht⟩ := Metric.totallyBounded_iff.mp hA δ (div_pos hε (by positivity))
  have hev : ∀ᶠ n in atTop, ∀ y ∈ t, |f n y| ≤ ε / 2 := htfin.eventually_all.mpr fun y _ ↦
    ((Metric.tendsto_nhds.mp (hf y)) (ε / 2) (half_pos hε)).mono fun _ hn ↦ by
      simpa [Real.dist_eq] using hn.le
  filter_upwards [hev] with n hn x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have hdiff : |f n (x - y)| ≤ ε / 2 :=
    (((f n).le_opNorm (x - y)).trans (mul_le_mul (hM n) hxy.le (norm_nonneg _) hM0)).trans <| by
      dsimp [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hsplit : f n x = f n y + f n (x - y) := by rw [← map_add, add_sub_cancel]
  exact (hsplit ▸ abs_add_le _ _).trans (by linarith [hn y hyt])

end TotallyBounded

namespace IsCompact

open BanachLattice

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a complete real seminormed space, every compact set is limited. -/
theorem isLimitedSet [CompleteSpace X] {A : Set X} (hA : IsCompact A) :
    IsLimitedSet A := hA.totallyBounded.isLimitedSet

end IsCompact

namespace BanachLattice

section BanachSpaceSets

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma isBounded_of_forall_normNull_dual {A : Set X}
    (h : ∀ f : ℕ → StrongDual ℝ X, Tendsto f atTop (𝓝 0) →
      ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ 1) : Bornology.IsBounded A := by
  by_contra hnb; rw [isBounded_iff_forall_norm_le] at hnb; push Not at hnb
  choose x hxA hnorm using fun n : ℕ ↦ hnb (((n : ℝ) + 1) ^ 2)
  have hxne (n : ℕ) : ‖x n‖ ≠ 0 := fun h0 ↦ by
    have : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    linarith [hnorm n]
  choose g hg_norm hg_eval using fun n ↦ exists_dual_vector ℝ (x n) (hxne n)
  let f : ℕ → StrongDual ℝ X := fun n ↦ (((n : ℝ) + 1)⁻¹) • g n
  have hf_zero : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 (n : ℕ) : ‖f n‖ = 1 / ((n : ℝ) + 1) := by
      simp [f, norm_smul, abs_of_pos (by positivity : 0 < (n : ℝ) + 1), hg_norm n]
    simpa [h1] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h f hf_zero)
  have hle := hN N le_rfl (x N) (hxA N)
  have hval : |f N (x N)| = (((N : ℝ) + 1)⁻¹) * ‖x N‖ := by
    dsimp [f]; rw [smul_apply, smul_eq_mul, hg_eval N, RCLike.ofReal_real_eq_id, id_eq,
      abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  have hgt : (N : ℝ) + 1 < |f N (x N)| := by
    rw [hval, lt_inv_mul_iff₀ (by positivity)]; simpa [sq] using hnorm N
  linarith

/-- Uniform convergence of all weak*-null dual sequences on `A` automatically implies
`Bornology.IsBounded A`, hence `IsLimitedSet A`. -/
theorem isLimitedSet_of_forall_weakStarNull {A : Set X}
    (h : ∀ f : ℕ → StrongDual ℝ X, (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ ε) : IsLimitedSet A :=
  ⟨isBounded_of_forall_normNull_dual fun f hf ↦ h f
    (fun x ↦ ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto 0).comp hf) 1 one_pos, h⟩

/-- Characterization of `IsLimitedSet` without an upfront norm-boundedness hypothesis. -/
theorem isLimitedSet_iff_forall_weakStarNull {A : Set X} :
    IsLimitedSet A ↔ ∀ f : ℕ → StrongDual ℝ X,
      (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ ε :=
  ⟨fun h ↦ h.2, isLimitedSet_of_forall_weakStarNull⟩

/-- Uniform convergence of all weakly null dual sequences on `A` automatically implies
`Bornology.IsBounded A`, hence `IsDunfordPettisSet A`. -/
theorem isDunfordPettisSet_of_forall_weakNull {A : Set X}
    (h : ∀ f : ℕ → StrongDual ℝ X,
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (f n)) atTop (𝓝 0) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ ε) : IsDunfordPettisSet A :=
  ⟨isBounded_of_forall_normNull_dual fun f hf ↦ h f
    (((toWeakSpaceCLM ℝ (StrongDual ℝ X)).continuous.tendsto 0).comp hf) 1 one_pos, h⟩

/-- Characterization of `IsDunfordPettisSet` without an upfront norm-boundedness hypothesis. -/
theorem isDunfordPettisSet_iff_forall_weakNull {A : Set X} :
    IsDunfordPettisSet A ↔ ∀ f : ℕ → StrongDual ℝ X,
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (f n)) atTop (𝓝 0) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |f n x| ≤ ε :=
  ⟨fun h ↦ h.2, isDunfordPettisSet_of_forall_weakNull⟩

end BanachSpaceSets

/-! #### Solid Hulls and Disjoint Sequences -/

section SolidAndDisjointBasic

variable {G : Type*} [AddCommGroup G] [Lattice G]

/-- The *solid hull* `solidHull A = {y | ∃ x ∈ A, |y| ≤ |x|}` of a subset `A`. -/
def solidHull (A : Set G) : Set G := {y : G | ∃ x ∈ A, |y| ≤ |x|}

theorem solidHull_def (A : Set G) : solidHull A = {y : G | ∃ x ∈ A, |y| ≤ |x|} := rfl

@[simp, grind =]
theorem mem_solidHull_iff {A : Set G} {y : G} : y ∈ solidHull A ↔ ∃ x ∈ A, |y| ≤ |x| := Iff.rfl

theorem subset_solidHull (A : Set G) : A ⊆ solidHull A := fun x hx ↦ ⟨x, hx, le_rfl⟩

theorem solidHull_mono {A B : Set G} (hAB : A ⊆ B) : solidHull A ⊆ solidHull B :=
  fun _ ⟨x, hx, hle⟩ ↦ ⟨x, hAB hx, hle⟩

@[simp] theorem solidHull_empty : solidHull (∅ : Set G) = ∅ := by ext; simp

/-- `S` is solid (`LatticeOrderedAddCommGroup.IsSolid S`) iff `solidHull S ⊆ S`. -/
theorem isSolid_iff_solidHull_subset {S : Set G} :
    LatticeOrderedAddCommGroup.IsSolid S ↔ solidHull S ⊆ S :=
  ⟨fun h _ ⟨_, hx, hyx⟩ ↦ h hx hyx, fun h _ hx _ hyx ↦ h ⟨_, hx, hyx⟩⟩

end SolidAndDisjointBasic

end BanachLattice

namespace LatticeOrderedAddCommGroup.IsSolid

open BanachLattice

variable {G : Type*} [AddCommGroup G] [Lattice G]

theorem solidHull_eq {S : Set G}
    (hS : LatticeOrderedAddCommGroup.IsSolid S) : solidHull S = S :=
  Set.Subset.antisymm (isSolid_iff_solidHull_subset.mp hS) (subset_solidHull S)

end LatticeOrderedAddCommGroup.IsSolid

namespace BanachLattice

section SolidAndDisjointBasic

variable {G : Type*} [AddCommGroup G] [Lattice G]

@[simp]
theorem solidHull_idem (A : Set G) : solidHull (solidHull A) = solidHull A :=
  Subset.antisymm
    (fun _ ⟨_, ⟨z, hzA, hxz⟩, hyx⟩ ↦ ⟨z, hzA, hyx.trans (by simpa only [abs_abs] using hxz)⟩)
    (subset_solidHull _)

theorem isSolid_solidHull (A : Set G) : LatticeOrderedAddCommGroup.IsSolid (solidHull A) :=
  isSolid_iff_solidHull_subset.mpr (solidHull_idem A).subset

/-- A sequence `x : ℕ → G` is *disjoint* if `|x m| ⊓ |x n| = 0` for all `m ≠ n`. -/
def IsDisjointSeq (x : ℕ → G) : Prop := Pairwise fun m n ↦ |x m| ⊓ |x n| = 0

theorem isDisjointSeq_def (x : ℕ → G) :
    IsDisjointSeq x ↔ Pairwise fun m n ↦ |x m| ⊓ |x n| = 0 := Iff.rfl

@[grind =]
theorem isDisjointSeq_iff {x : ℕ → G} :
    IsDisjointSeq x ↔ ∀ ⦃m n : ℕ⦄, m ≠ n → |x m| ⊓ |x n| = 0 := Iff.rfl

theorem IsDisjointSeq.subseq {x : ℕ → G} (hx : IsDisjointSeq x) {φ : ℕ → ℕ}
    (hφ : Function.Injective φ) : IsDisjointSeq (x ∘ φ) := fun _ _ hmn ↦ hx (hφ.ne hmn)

end SolidAndDisjointBasic

section SolidAndDisjointOrdered

variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

@[simp] theorem isDisjointSeq_abs_iff {x : ℕ → G} :
    IsDisjointSeq (fun n ↦ |x n|) ↔ IsDisjointSeq x := by simp only [isDisjointSeq_iff, abs_abs]

theorem IsDisjointSeq.abs {x : ℕ → G} (hx : IsDisjointSeq x) : IsDisjointSeq (fun n ↦ |x n|) :=
  isDisjointSeq_abs_iff.mpr hx

/-- The solid hull equals the union of symmetric order intervals `[-|a|, |a|]` over `a ∈ A`. -/
theorem solidHull_eq_biUnion_Icc (A : Set G) :
    solidHull A = ⋃ a ∈ A, Set.Icc (-|a|) |a| := by
  ext y; simp only [mem_solidHull_iff, mem_iUnion₂, mem_Icc, exists_prop]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by rw [abs, sup_le_iff, neg_le]; exact and_comm

theorem IsDisjointSeq.mono_abs {x y : ℕ → G} (hx : IsDisjointSeq x) (hyx : ∀ n, |y n| ≤ |x n|) :
    IsDisjointSeq y := fun _ _ hmn ↦
  le_antisymm ((inf_le_inf (hyx _) (hyx _)).trans_eq (hx hmn))
    (le_inf (abs_nonneg _) (abs_nonneg _))

theorem inf_add_le_add_inf_of_nonneg {x a b : G} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ⊓ (a + b) ≤ x ⊓ a + x ⊓ b := by
  rw [← sub_le_iff_le_add']
  refine le_inf ((sub_le_self _ (le_inf hx ha)).trans inf_le_left) ?_
  rw [sub_inf]
  exact sup_le (sub_le_iff_le_add'.mpr ((inf_le_left : x ⊓ (a + b) ≤ x).trans
    (le_add_of_nonneg_right hb))) (sub_le_iff_le_add'.mpr inf_le_right)

theorem inf_finset_sum_le_sum_inf_of_nonneg {ι : Type*} (s : Finset ι) {x : G} (hx : 0 ≤ x)
    {f : ι → G} (hf : ∀ i ∈ s, 0 ≤ f i) :
    x ⊓ ∑ i ∈ s, f i ≤ ∑ i ∈ s, (x ⊓ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hx]
  | insert i s his ih =>
    have hi0 := hf i (Finset.mem_insert_self i s)
    have hs0 : ∀ j ∈ s, 0 ≤ f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact (inf_add_le_add_inf_of_nonneg hx hi0 (Finset.sum_nonneg hs0)).trans
      (add_le_add_right (ih hs0) _)

theorem inf_finset_sum_eq_zero_of_disj {ι : Type*} (s : Finset ι) {x : G} (hx : 0 ≤ x)
    {f : ι → G} (hf : ∀ i ∈ s, 0 ≤ f i) (hd : ∀ i ∈ s, x ⊓ f i = 0) :
    x ⊓ ∑ i ∈ s, f i = 0 :=
  le_antisymm ((inf_finset_sum_le_sum_inf_of_nonneg s hx hf).trans_eq (Finset.sum_eq_zero hd))
    (le_inf hx (Finset.sum_nonneg hf))

theorem abs_add_eq_add_abs_of_disj {x y : G} (h : |x| ⊓ |y| = 0) :
    |x + y| = |x| + |y| := by
  have hle {a b : G} (hab : |a| ⊓ |b| = 0) : |a| ≤ |a + b| := by
    have h1 : |a| = 0 ⊔ (|a| - |b|) := by rw [← sub_self |a|, ← sub_inf, hab, sub_zero]
    exact h1 ▸ sup_le (abs_nonneg _)
      (sub_le_iff_le_add.mpr (by simpa [abs_neg] using abs_add_le (a + b) (-b)))
  have hsup : |x| + |y| = |x| ⊔ |y| := by rw [← inf_add_sup |x| |y|, h, zero_add]
  exact le_antisymm (abs_add_le x y)
    (hsup ▸ sup_le (hle h) (add_comm y x ▸ hle (inf_comm |x| |y| ▸ h)))

theorem posPart_inf_negPart_eq_zero (z : G) : z⁺ ⊓ z⁻ = 0 := by
  calc z⁺ ⊓ z⁻ = z⁺ + (0 ⊓ (z⁻ - z⁺)) := by rw [add_inf, add_zero, add_sub_cancel]
    _ = z⁺ - (0 ⊔ (z⁺ - z⁻)) := by
        have hn : 0 ⊓ (z⁻ - z⁺) = -(0 ⊔ (z⁺ - z⁻)) := by rw [neg_sup, neg_zero, neg_sub]
        rw [hn, ← sub_eq_add_neg]
    _ = 0 := by rw [posPart_sub_negPart, sup_comm, ← posPart_def, sub_self]

/-- For a nonnegative disjoint sequence `d`, `∑ k ∈ s, d k = s.sup' hs d`. -/
theorem sum_eq_sup'_of_isDisjointSeq {d : ℕ → G} (hd : IsDisjointSeq d) (hd0 : ∀ n, 0 ≤ d n)
    {s : Finset ℕ} (hs : s.Nonempty) : ∑ k ∈ s, d k = s.sup' hs d := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Finset.sum_cons, Finset.sup'_cons hne, ih hne]
      have hdisj : d a ⊓ s.sup' hne d = 0 := le_antisymm
        ((inf_le_inf_left (d a) (Finset.sup'_le hne _ fun k hk ↦
          Finset.single_le_sum (fun j _ ↦ hd0 j) hk)).trans_eq <|
          inf_finset_sum_eq_zero_of_disj s (hd0 a) (fun k _ ↦ hd0 k) fun k hk ↦ by
            have hne_ak : a ≠ k := fun h ↦ has (h ▸ hk)
            simpa only [abs_of_nonneg (hd0 a), abs_of_nonneg (hd0 k)] using hd hne_ak)
        (le_inf (hd0 a) ((hd0 hne.choose).trans (Finset.le_sup' d hne.choose_spec)))
      rw [← inf_add_sup (d a) (s.sup' hne d), hdisj, zero_add]

theorem abs_smul_real {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] (c : ℝ) (x : E) : |c • x| = |c| • |x| := by
  have hpos {a : ℝ} (ha : 0 ≤ a) (z : E) : |a • z| = a • |z| := by
    rcases ha.eq_or_lt with rfl | hapos
    · simp
    · simpa only [abs, OrderIso.smulRight_apply, smul_neg] using
        ((OrderIso.smulRight (β := E) hapos).map_sup z (-z)).symm
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, hpos hc]
  · rw [abs_of_nonpos hc, show c • x = (-c) • (-x) by simp, hpos (neg_nonneg.mpr hc), abs_neg]

/-- Modulus of a finite linear combination of a disjoint sequence. -/
theorem abs_sum_smul_of_isDisjointSeq {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {d : ℕ → E} (hd : IsDisjointSeq d)
    (c : ℕ → ℝ) (s : Finset ℕ) : |∑ k ∈ s, c k • d k| = ∑ k ∈ s, |c k| • |d k| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hdisj : |c a • d a| ⊓ |∑ k ∈ s, c k • d k| = 0 := by
      rw [ih, abs_smul_real]
      refine inf_finset_sum_eq_zero_of_disj s (smul_nonneg (abs_nonneg _) (abs_nonneg _))
        (fun k _ ↦ smul_nonneg (abs_nonneg _) (abs_nonneg _)) fun k hk ↦ ?_
      let M : ℝ := max |c a| |c k| + 1
      have hM : 0 < M := by positivity
      refine le_antisymm ?_ (le_inf (smul_nonneg (abs_nonneg _) (abs_nonneg _))
        (smul_nonneg (abs_nonneg _) (abs_nonneg _)))
      calc (|c a| • |d a|) ⊓ (|c k| • |d k|) ≤ (M • |d a|) ⊓ (M • |d k|) := inf_le_inf
            (smul_le_smul_of_nonneg_right (by dsimp [M]; linarith [le_max_left |c a| |c k|])
              (abs_nonneg _))
            (smul_le_smul_of_nonneg_right (by dsimp [M]; linarith [le_max_right |c a| |c k|])
              (abs_nonneg _))
        _ = M • (|d a| ⊓ |d k|) := ((OrderIso.smulRight (β := E) hM).map_inf |d a| |d k|).symm
        _ = 0 := by
          have hne_ak : a ≠ k := fun h ↦ has (h ▸ hk)
          rw [hd hne_ak, smul_zero]
    rw [abs_add_eq_add_abs_of_disj hdisj, abs_smul_real, ih]

end SolidAndDisjointOrdered

/-! #### L-Weakly Compact, Almost Order Bounded, and Almost Limited Sets -/

section LatticeSetsBasic

variable {E : Type*} [NormedAddCommGroup E] [Lattice E]

@[simp]
theorem isBounded_solidHull_iff [HasSolidNorm E] {A : Set E} :
    Bornology.IsBounded (solidHull A) ↔ Bornology.IsBounded A := by
  refine ⟨fun h ↦ h.subset (subset_solidHull A), fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h
  exact isBounded_iff_forall_norm_le.mpr ⟨C, fun y ⟨x, hx, hyx⟩ ↦
    (HasSolidNorm.solid hyx).trans (hC x hx)⟩

/-- A subset `A ⊆ E` is *L-weakly compact* if it is norm-bounded and every disjoint sequence in
`solidHull A` converges to `0` in norm. -/
def IsLWeaklyCompactSet (A : Set E) : Prop :=
  Bornology.IsBounded A ∧ ∀ d : ℕ → E, (∀ n, d n ∈ solidHull A) → IsDisjointSeq d →
    Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0)

theorem isLWeaklyCompactSet_def (A : Set E) :
    IsLWeaklyCompactSet A ↔ Bornology.IsBounded A ∧
      ∀ d : ℕ → E, (∀ n, d n ∈ solidHull A) → IsDisjointSeq d →
        Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) := Iff.rfl

@[grind =]
theorem isLWeaklyCompactSet_iff {A : Set E} :
    IsLWeaklyCompactSet A ↔ Bornology.IsBounded A ∧
      ∀ d : ℕ → E, (∀ n, d n ∈ solidHull A) → IsDisjointSeq d →
        Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) := Iff.rfl

theorem IsLWeaklyCompactSet.isBounded {A : Set E} (hA : IsLWeaklyCompactSet A) :
    Bornology.IsBounded A := hA.1

@[simp]
theorem isLWeaklyCompactSet_solidHull_iff [HasSolidNorm E] {A : Set E} :
    IsLWeaklyCompactSet (solidHull A) ↔ IsLWeaklyCompactSet A := by
  simp only [isLWeaklyCompactSet_iff, isBounded_solidHull_iff, solidHull_idem]

theorem IsLWeaklyCompactSet.subset {A B : Set E} (hB : IsLWeaklyCompactSet B) (hAB : A ⊆ B) :
    IsLWeaklyCompactSet A :=
  ⟨hB.1.subset hAB, fun d hd hdisj ↦ hB.2 d (fun n ↦ solidHull_mono hAB (hd n)) hdisj⟩

@[simp] theorem isLWeaklyCompactSet_empty : IsLWeaklyCompactSet (∅ : Set E) :=
  ⟨isBounded_empty, fun _ hd _ ↦ by simpa using hd 0⟩

theorem IsLWeaklyCompactSet.union [IsOrderedAddMonoid E] {A B : Set E}
    (hA : IsLWeaklyCompactSet A) (hB : IsLWeaklyCompactSet B) : IsLWeaklyCompactSet (A ∪ B) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩; · simpa using hB
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩; · simpa using hA
  refine ⟨hA.1.union hB.1, fun d hd hdisj ↦ ?_⟩
  choose x hxAB hdx using hd
  let dA : ℕ → E := fun n ↦ if x n ∈ A then d n else 0
  let dB : ℕ → E := fun n ↦ if x n ∈ A then 0 else d n
  have hdA_mem (n : ℕ) : dA n ∈ solidHull A := by
    dsimp [dA]; split_ifs with h
    · exact ⟨x n, h, hdx n⟩
    · exact ⟨a₀, ha₀, by simp [abs_nonneg]⟩
  have hdB_mem (n : ℕ) : dB n ∈ solidHull B := by
    dsimp [dB]; split_ifs with h
    · exact ⟨b₀, hb₀, by simp [abs_nonneg]⟩
    · exact ⟨x n, (hxAB n).resolve_left h, hdx n⟩
  have hdA_disj : IsDisjointSeq dA := hdisj.mono_abs fun n ↦ by
    dsimp [dA]; split_ifs <;> simp [abs_nonneg]
  have hdB_disj : IsDisjointSeq dB := hdisj.mono_abs fun n ↦ by
    dsimp [dB]; split_ifs <;> simp [abs_nonneg]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by dsimp [dA, dB]; split_ifs <;> simp)
    ((add_zero (0 : ℝ)) ▸ (hA.2 dA hdA_mem hdA_disj).add (hB.2 dB hdB_mem hdB_disj))

/-- A subset `A ⊆ E` is *almost order bounded* if `∀ ε > 0, ∃ u ≥ 0, A ⊆ [-u, u] + ε B_E`. -/
def IsAlmostOrderBoundedSet (A : Set E) : Prop :=
  ∀ ε > 0, ∃ u : E, 0 ≤ u ∧ A ⊆ Set.Icc (-u) u + Metric.closedBall 0 ε

theorem isAlmostOrderBoundedSet_def (A : Set E) :
    IsAlmostOrderBoundedSet A ↔
      ∀ ε > 0, ∃ u : E, 0 ≤ u ∧ A ⊆ Set.Icc (-u) u + Metric.closedBall 0 ε := Iff.rfl

@[grind =]
theorem isAlmostOrderBoundedSet_iff {A : Set E} :
    IsAlmostOrderBoundedSet A ↔
      ∀ ε > 0, ∃ u : E, 0 ≤ u ∧ A ⊆ Set.Icc (-u) u + Metric.closedBall 0 ε := Iff.rfl

theorem IsAlmostOrderBoundedSet.subset {A B : Set E} (hB : IsAlmostOrderBoundedSet B)
    (hAB : A ⊆ B) : IsAlmostOrderBoundedSet A :=
  fun ε hε ↦ let ⟨u, hu, hBu⟩ := hB ε hε; ⟨u, hu, hAB.trans hBu⟩

@[simp] theorem isAlmostOrderBoundedSet_empty : IsAlmostOrderBoundedSet (∅ : Set E) :=
  fun _ _ ↦ ⟨0, le_rfl, empty_subset _⟩

end LatticeSetsBasic

section LatticeSetsTruncation

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Truncation identity: `y = (x ⊓ u) ⊔ (-u) ∈ [-u, u]` satisfies `|x - y| = (|x| - u)⁺`. -/
theorem abs_sub_inf_sup_neg {u : E} (hu : 0 ≤ u) (x : E) :
    (x ⊓ u) ⊔ (-u) ∈ Set.Icc (-u) u ∧ |x - ((x ⊓ u) ⊔ (-u))| = (|x| - u)⁺ := by
  refine ⟨⟨le_sup_right, sup_le inf_le_right (neg_le_self hu)⟩, ?_⟩
  have hp0 : 0 ≤ (x - u)⁺ := posPart_nonneg _
  have hn0 : 0 ≤ (-x - u)⁺ := posPart_nonneg _
  have hdisj : (x - u)⁺ ⊓ (-x - u)⁺ = 0 := by
    let w := (x - u)⁺ ⊓ (-x - u)⁺
    have hw0 : 0 ≤ w := le_inf hp0 hn0
    refine le_antisymm ?_ hw0
    have h1 : w ⊓ (x - u)⁻ = 0 := le_antisymm
      ((inf_le_inf_right _ inf_le_left).trans_eq (posPart_inf_negPart_eq_zero _))
      (le_inf hw0 (negPart_nonneg _))
    have h2 : w ⊓ (-x - u)⁻ = 0 := le_antisymm
      ((inf_le_inf_right _ inf_le_right).trans_eq (posPart_inf_negPart_eq_zero _))
      (le_inf hw0 (negPart_nonneg _))
    have h3 : w ≤ (x - u)⁻ + (-x - u)⁻ := by
      have ha : w ≤ (x - u)⁺ + (-x - u)⁺ := inf_le_left.trans (le_add_of_nonneg_right hn0)
      have hd : ((x - u)⁺ - (x - u)⁻) + ((-x - u)⁺ - (-x - u)⁻) ≤ 0 := by
        rw [posPart_sub_negPart, posPart_sub_negPart, show (x - u) + (-x - u) = -(u + u) by abel]
        exact neg_nonpos.mpr (add_nonneg hu hu)
      exact ha.trans (sub_nonpos.mp (by convert hd using 1; abel))
    exact (le_inf le_rfl h3).trans_eq <| le_antisymm
      ((inf_add_le_add_inf_of_nonneg hw0 (negPart_nonneg _) (negPart_nonneg _)).trans_eq
        (by rw [h1, h2, add_zero])) (le_inf hw0 (add_nonneg (negPart_nonneg _) (negPart_nonneg _)))
  have h1 : x - ((x ⊓ u) ⊔ (-u)) = (x - u)⁺ - (-x - u)⁺ := by
    calc x - ((x ⊓ u) ⊔ (-u))
        = (x + (-x ⊔ -u)) ⊓ (x + u) := by rw [sub_eq_add_neg, neg_sup, neg_neg, neg_inf, add_inf]
      _ = (x - u)⁺ ⊓ (x + u) := by
          rw [add_sup, add_neg_cancel, ← sub_eq_add_neg, sup_comm, posPart_def]
      _ = (x - u)⁺ + (0 ⊓ ((x + u) - (x - u)⁺)) := by rw [add_inf, add_zero, add_sub_cancel]
      _ = (x - u)⁺ - (0 ⊔ ((x - u)⁺ - (x + u))) := by
          have hn : 0 ⊓ ((x + u) - (x - u)⁺) = -(0 ⊔ ((x - u)⁺ - (x + u))) := by
            rw [neg_sup, neg_zero, neg_sub]
          rw [hn, ← sub_eq_add_neg]
      _ = (x - u)⁺ - (-x - u)⁺ := by
          congr 1; rw [sup_comm, posPart_def, posPart_def, sup_sub, zero_sub,
            show x - u - (x + u) = -(u + u) by abel, show -(x + u) = -x - u by abel,
            sup_assoc, sup_eq_right.mpr ((neg_nonpos.mpr (add_nonneg hu hu)).trans le_sup_right)]
  have hd' : |(x - u)⁺| ⊓ |-(-x - u)⁺| = 0 := by
    simpa only [abs_neg, abs_of_nonneg hp0, abs_of_nonneg hn0] using hdisj
  rw [h1, sub_eq_add_neg, abs_add_eq_add_abs_of_disj hd', abs_neg, abs_of_nonneg hp0,
    abs_of_nonneg hn0, ← inf_add_sup (x - u)⁺ (-x - u)⁺, hdisj, zero_add,
    posPart_def, posPart_def, posPart_def, abs, sup_sub]
  ac_rfl

/-- Every order interval `Set.Icc a b` is almost order bounded. -/
theorem isAlmostOrderBoundedSet_Icc (a b : E) : IsAlmostOrderBoundedSet (Set.Icc a b) := by
  intro ε hε
  refine ⟨|a| ⊔ |b|, (abs_nonneg a).trans le_sup_left,
    fun x hx ↦ ⟨x, ⟨?_, hx.2.trans ((le_abs_self b).trans le_sup_right)⟩,
      0, mem_closedBall_zero_iff.mpr (by simpa using hε.le), add_zero x⟩⟩
  exact ((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs a))).trans hx.1

variable [HasSolidNorm E]

/-- Truncation characterization of `A ⊆ Set.Icc (-u) u + Metric.closedBall 0 ε` for `0 ≤ u`. -/
theorem subset_Icc_add_closedBall_iff {A : Set E} {u : E} (hu : 0 ≤ u) (ε : ℝ) :
    A ⊆ Set.Icc (-u) u + Metric.closedBall 0 ε ↔ ∀ x ∈ A, ‖(|x| - u)⁺‖ ≤ ε := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨z, hz, w, hw, rfl⟩ := h hx
    have hzu : |z| ≤ u := sup_le hz.2 (neg_le.mp hz.1)
    have hpos : (|z + w| - u)⁺ ≤ |w| := sup_le
      ((sub_le_sub_right (abs_add_le z w) u).trans
        (by simpa [add_sub_right_comm] using add_le_add_left (sub_nonpos.mpr hzu) |w|))
      (abs_nonneg w)
    exact (norm_le_norm_of_nonneg_of_le (posPart_nonneg _) hpos).trans
      ((norm_abs_eq_norm w).trans_le (mem_closedBall_zero_iff.mp hw))
  · obtain ⟨hyIcc, habs⟩ := abs_sub_inf_sup_neg hu x
    exact ⟨(x ⊓ u) ⊔ (-u), hyIcc, x - ((x ⊓ u) ⊔ (-u)),
      mem_closedBall_zero_iff.mpr (by rw [← norm_abs_eq_norm, habs]; exact h x hx),
      add_sub_cancel _ _⟩

/-- Equivalence of `IsAlmostOrderBoundedSet` with uniform norm-smallness of `(|x| - u)⁺`. -/
theorem isAlmostOrderBoundedSet_iff_norm_sub_posPart {A : Set E} :
    IsAlmostOrderBoundedSet A ↔ ∀ ε > 0, ∃ u : E, 0 ≤ u ∧ ∀ x ∈ A, ‖(|x| - u)⁺‖ ≤ ε :=
  forall₂_congr fun ε _ ↦ exists_congr fun _ ↦
    and_congr_right fun hu ↦ subset_Icc_add_closedBall_iff hu ε

/-- Every almost order bounded subset of `E` is norm-bounded. -/
theorem IsAlmostOrderBoundedSet.isBounded {A : Set E} (hA : IsAlmostOrderBoundedSet A) :
    Bornology.IsBounded A := by
  obtain ⟨u, _, huA⟩ := hA 1 one_pos
  refine ((isBounded_iff_forall_norm_le.mpr ⟨‖u‖, fun y (hy : y ∈ Set.Icc (-u) u) ↦ ?_⟩).add
    isBounded_closedBall).subset huA
  exact HasSolidNorm.solid ((sup_le hy.2 (neg_le.mp hy.1)).trans (le_abs_self u))

theorem IsAlmostOrderBoundedSet.union {A B : Set E} (hA : IsAlmostOrderBoundedSet A)
    (hB : IsAlmostOrderBoundedSet B) : IsAlmostOrderBoundedSet (A ∪ B) := by
  rw [isAlmostOrderBoundedSet_iff_norm_sub_posPart] at hA hB ⊢
  intro ε hε; obtain ⟨u₁, hu₁, h₁⟩ := hA ε hε; obtain ⟨u₂, hu₂, h₂⟩ := hB ε hε
  refine ⟨u₁ ⊔ u₂, le_sup_of_le_left hu₁, fun x hx ↦ hx.elim (fun ha ↦ ?_) (fun hb ↦ ?_)⟩
  · exact (norm_le_norm_of_nonneg_of_le (posPart_nonneg _)
      (sup_le ((sub_le_sub_left le_sup_left |x|).trans (le_posPart _)) (posPart_nonneg _))).trans
      (h₁ x ha)
  · exact (norm_le_norm_of_nonneg_of_le (posPart_nonneg _)
      (sup_le ((sub_le_sub_left le_sup_right |x|).trans (le_posPart _)) (posPart_nonneg _))).trans
      (h₂ x hb)

end LatticeSetsTruncation

section AlmostLimitedSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- A subset `A ⊆ E` is *almost limited* if it is norm-bounded and every disjoint weak*-null
sequence in `OrderedDual E` converges to `0` uniformly on `A`. -/
def IsAlmostLimitedSet (A : Set E) : Prop :=
  Bornology.IsBounded A ∧ ∀ f : ℕ → OrderedDual E, IsDisjointSeq f →
    OrderedDual.IsWeakStarNullSeq f → ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x ∈ A, |OrderedDual.ofOrderedDual (f n) x| ≤ ε

theorem isAlmostLimitedSet_def (A : Set E) :
    IsAlmostLimitedSet A ↔ Bornology.IsBounded A ∧ ∀ f : ℕ → OrderedDual E, IsDisjointSeq f →
      OrderedDual.IsWeakStarNullSeq f → ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ x ∈ A, |OrderedDual.ofOrderedDual (f n) x| ≤ ε := Iff.rfl

@[grind =]
theorem isAlmostLimitedSet_iff {A : Set E} :
    IsAlmostLimitedSet A ↔ Bornology.IsBounded A ∧ ∀ f : ℕ → OrderedDual E, IsDisjointSeq f →
      OrderedDual.IsWeakStarNullSeq f → ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ x ∈ A, |OrderedDual.ofOrderedDual (f n) x| ≤ ε := Iff.rfl

theorem IsAlmostLimitedSet.isBounded {A : Set E} (hA : IsAlmostLimitedSet A) :
    Bornology.IsBounded A := hA.1

/-- Supremum characterization of `IsAlmostLimitedSet` for nonempty sets. -/
theorem isAlmostLimitedSet_iff_sSup {A : Set E} (hne : A.Nonempty) :
    IsAlmostLimitedSet A ↔ Bornology.IsBounded A ∧ ∀ f : ℕ → OrderedDual E, IsDisjointSeq f →
      OrderedDual.IsWeakStarNullSeq f →
        Tendsto (fun n ↦ sSup ((fun x ↦ |OrderedDual.ofOrderedDual (f n) x|) '' A))
          atTop (𝓝 0) :=
  and_congr_right fun hbdd ↦ forall₂_congr fun f _ ↦ forall_congr' fun _ ↦
    eventually_abs_le_iff_tendsto_sSup hne hbdd (fun n ↦ OrderedDual.ofOrderedDual (f n))

/-- Every limited set in `E` is almost limited. -/
theorem IsLimitedSet.isAlmostLimitedSet {A : Set E} (hA : IsLimitedSet A) :
    IsAlmostLimitedSet A := ⟨hA.1, fun f _ hf ↦ hA.2 (fun n ↦ OrderedDual.ofOrderedDual (f n)) hf⟩

theorem IsAlmostLimitedSet.subset {A B : Set E} (hB : IsAlmostLimitedSet B) (hAB : A ⊆ B) :
    IsAlmostLimitedSet A :=
  ⟨hB.1.subset hAB, fun f hd hf ε hε ↦ (hB.2 f hd hf ε hε).mono fun _ hn x hx ↦ hn x (hAB hx)⟩

@[simp] theorem isAlmostLimitedSet_empty : IsAlmostLimitedSet (∅ : Set E) :=
  isLimitedSet_empty.isAlmostLimitedSet

@[simp] theorem isAlmostLimitedSet_singleton (x : E) : IsAlmostLimitedSet ({x} : Set E) :=
  (isLimitedSet_singleton x).isAlmostLimitedSet

theorem IsAlmostLimitedSet.union {A B : Set E} (hA : IsAlmostLimitedSet A)
    (hB : IsAlmostLimitedSet B) : IsAlmostLimitedSet (A ∪ B) :=
  ⟨hA.1.union hB.1, fun f hd hf ε hε ↦ ((hA.2 f hd hf ε hε).and (hB.2 f hd hf ε hε)).mono
    fun _ ⟨ha, hb⟩ x hx ↦ hx.elim (ha x) (hb x)⟩

end AlmostLimitedSets

/-! ### 3. The Order-Continuous Part $E^a$ (`prop:blo-ocp-structure`) -/

section OrderContinuousPart

private lemma no_tuple_inf_zero_of_disjoint_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [CompleteSpace E] {u : E} (hu : 0 ≤ u)
    (hdisj : ∀ d : ℕ → E, (∀ n, d n ∈ Set.Icc 0 u) → IsDisjointSeq d →
      Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0)) :
    ∀ m (hm : 2 ≤ m), ∀ (z : ℕ → E) {η : ℝ}, 0 < η → (∀ n, z n ∈ Set.Icc 0 u) →
      (∀ n, η ≤ ‖z n‖) →
      ¬ (∀ (φ : ℕ → ℕ), StrictMonoOn φ (Set.Iio m) →
        (Finset.range m).inf' (Finset.nonempty_range_iff.mpr (by omega)) (z ∘ φ) = 0) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro z η hη hz hnorm hinf
    have hzd : IsDisjointSeq z := by
      intro i j hij
      have hpair {a b : ℕ} (hab : a < b) : z a ⊓ z b = 0 := by
        let φ : ℕ → ℕ := fun r ↦ if r = 0 then a else b
        have hφ : StrictMonoOn φ (Set.Iio 2) := fun r hr s hs hrs ↦ by
          have hr' : r < 2 := hr; have hs' : s < 2 := hs
          obtain rfl : r = 0 := by omega
          obtain rfl : s = 1 := by omega
          simpa [φ] using hab
        have h0 := hinf φ hφ
        have heq : (Finset.range 2).inf' (Finset.nonempty_range_iff.mpr (by decide)) (z ∘ φ) =
            z a ⊓ z b :=
          le_antisymm
            (le_inf
              ((Finset.inf'_le _ (Finset.mem_range.mpr (by decide : 0 < 2))).trans_eq
                (by simp [φ]))
              ((Finset.inf'_le _ (Finset.mem_range.mpr (by decide : 1 < 2))).trans_eq
                (by simp [φ])))
            (Finset.le_inf' _ _ fun r hr ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hr) with hr0 | rfl
              · obtain rfl : r = 0 := by omega
                simp [φ]
              · simp [φ])
        exact heq.symm.trans h0
      rw [abs_of_nonneg (hz i).1, abs_of_nonneg (hz j).1]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hpair hlt
      · exact (hij rfl).elim
      · rw [inf_comm]; exact hpair hgt
    exact not_le_of_gt hη (ge_of_tendsto' (hdisj z hz hzd) hnorm)
  | succ k hk ih =>
    intro z η hη hz hnorm hinf
    have hlim_inf (n : ℕ) : Tendsto (fun r ↦ ‖z r ⊓ z n‖) atTop (𝓝 0) := by
      by_contra hnot
      obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
      have hlarge : ∃ᶠ r in atTop, δ ≤ ‖z r ⊓ z n‖ ∧ n < r :=
        (hfreq.and_eventually (eventually_gt_atTop n)).mono fun r ⟨hr, hnr⟩ ↦
          ⟨not_lt.mp fun hlt ↦ hr (hball (by simpa [Real.dist_eq] using hlt)), hnr⟩
      obtain ⟨ψ, hψ, hψ_est⟩ := extraction_of_frequently_atTop hlarge
      let y : ℕ → E := fun j ↦ z (ψ j) ⊓ z n
      apply ih y hδ (fun j ↦ ⟨le_inf (hz _).1 (hz n).1, inf_le_left.trans (hz _).2⟩)
        (fun j ↦ (hψ_est j).1)
      intro φ hφ
      let Φ : ℕ → ℕ := fun j ↦ if j = 0 then n else ψ (φ (j - 1))
      have hΦ : StrictMonoOn Φ (Set.Iio (k + 1)) := fun a ha b hb hab ↦ by
        have hb' : b < k + 1 := hb
        rcases eq_or_ne a 0 with rfl | ha0
        · have hb0 : b ≠ 0 := by omega
          simp only [Φ, ↓reduceIte, hb0]
          exact (hψ_est (φ (b - 1))).2
        · have hb0 : b ≠ 0 := by omega
          simp only [Φ, ha0, hb0, ↓reduceIte]
          exact hψ (hφ (show a - 1 < k by omega) (show b - 1 < k by omega) (by omega))
      have heq : (Finset.range k).inf' (Finset.nonempty_range_iff.mpr (by omega)) (y ∘ φ) =
          (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (by omega)) (z ∘ Φ) := by
        refine le_antisymm (Finset.le_inf' _ _ fun j hj ↦ ?_) (Finset.le_inf' _ _ fun r hr ↦ ?_)
        · have hj_lt : j < k + 1 := Finset.mem_range.mp hj
          rcases eq_or_ne j 0 with rfl | hj0
          · have hle : (Finset.range k).inf' (Finset.nonempty_range_iff.mpr (by omega)) (y ∘ φ) ≤
                z (ψ (φ 0)) ⊓ z n :=
              Finset.inf'_le (s := Finset.range k) (f := y ∘ φ)
                (Finset.mem_range.mpr (by omega : 0 < k))
            exact hle.trans inf_le_right
          · have hle : (Finset.range k).inf' (Finset.nonempty_range_iff.mpr (by omega)) (y ∘ φ) ≤
                z (ψ (φ (j - 1))) ⊓ z n :=
              Finset.inf'_le (s := Finset.range k) (f := y ∘ φ)
                (Finset.mem_range.mpr (by omega : j - 1 < k))
            have hΦj : (z ∘ Φ) j = z (ψ (φ (j - 1))) := by simp [Φ, hj0]
            exact hΦj ▸ hle.trans inf_le_left
        · have hr_lt : r < k := Finset.mem_range.mp hr
          have hle1 : (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (by omega))
              (z ∘ Φ) ≤ z (ψ (φ r)) :=
            (Finset.inf'_le (s := Finset.range (k + 1)) (f := z ∘ Φ)
              (Finset.mem_range.mpr (by omega : r + 1 < k + 1))).trans_eq (by simp [Φ])
          have hle0 : (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (by omega))
              (z ∘ Φ) ≤ z n :=
            (Finset.inf'_le (s := Finset.range (k + 1)) (f := z ∘ Φ)
              (Finset.mem_range.mpr (by omega : 0 < k + 1))).trans_eq (by simp [Φ])
          exact le_inf hle1 hle0
      exact heq.trans (hinf Φ hΦ)
    have hlim_scale (n : ℕ) (c : ℝ) (hc : 0 < c) :
        Tendsto (fun r ↦ ‖z r ⊓ (c • z n)‖) atTop (𝓝 0) := by
      have hc1 : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        (by simpa using (hlim_inf n).const_mul (max c 1))
      have hle : z r ⊓ (c • z n) ≤ (max c 1) • (z r ⊓ z n) := calc
        z r ⊓ (c • z n) ≤ ((max c 1) • z r) ⊓ ((max c 1) • z n) :=
          inf_le_inf (by simpa using smul_le_smul_of_nonneg_right (le_max_right c 1) (hz r).1)
            (smul_le_smul_of_nonneg_right (le_max_left c 1) (hz n).1)
        _ = (max c 1) • (z r ⊓ z n) := ((OrderIso.smulRight (β := E) hc1).map_inf _ _).symm
      exact (norm_le_norm_of_nonneg_of_le (le_inf (hz r).1 (smul_nonneg hc.le (hz n).1))
        hle).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc1])
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (by positivity : 0 < η / 4)
      (by positivity : 0 < ‖u‖ + 1)) (by norm_num : (1 / 2 : ℝ) < 1)
    have hK_bound : (2 : ℝ)⁻¹ ^ K * ‖u‖ < η / 4 := by
      have h1 : (2 : ℝ)⁻¹ ^ K * (‖u‖ + 1) < η / 4 := by
        simpa [one_div] using (lt_div_iff₀ (by positivity : 0 < ‖u‖ + 1)).mp hK
      nlinarith [pow_pos (by positivity : (0 : ℝ) < 2⁻¹) K, norm_nonneg u]
    have hstep' (j : ℕ) (f_prev : ℕ → ℕ) : ∃ r : ℕ, ∀ a ∈ Finset.range j,
        ‖z r ⊓ ((2 : ℝ) ^ (K + a + j + 1) • z (f_prev a))‖ < η / (2 : ℝ) ^ (a + 3) := by
      have hev : ∀ᶠ r in atTop, ∀ a ∈ Finset.range j,
          ‖z r ⊓ ((2 : ℝ) ^ (K + a + j + 1) • z (f_prev a))‖ < η / (2 : ℝ) ^ (a + 3) := by
        refine (Finset.range j).finite_toSet.eventually_all.mpr fun a _ ↦ ?_
        have hlim := hlim_scale (f_prev a) ((2 : ℝ) ^ (K + a + j + 1)) (by positivity)
        exact ((Metric.tendsto_nhds.mp hlim) (η / (2 : ℝ) ^ (a + 3)) (by positivity)).mono
          fun _ hr ↦ by simpa [Real.dist_eq] using hr
      exact hev.exists
    choose nxt_r hnxt_r using hstep'
    let idxSeq : ℕ → ℕ → ℕ := Nat.rec (fun _ ↦ 0) fun j prev n ↦
      if n = j + 1 then nxt_r (j + 1) prev else prev n
    have hidx_prefix (j i : ℕ) (hij : i ≤ j) : idxSeq j i = idxSeq i i := by
      induction j, hij using Nat.le_induction with
      | base => rfl
      | succ m hmj ihm =>
        have hne : i ≠ m + 1 := by omega
        have hstep_eq : idxSeq (m + 1) i = idxSeq m i := by simp [idxSeq, hne]
        exact hstep_eq.trans ihm
    let w : ℕ → E := fun i ↦ z (idxSeq i i)
    have hw_est {a b : ℕ} (hab : a < b) :
        ‖w b ⊓ ((2 : ℝ) ^ (K + a + b + 1) • w a)‖ < η / (2 : ℝ) ^ (a + 3) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
      have hb_eq : idxSeq (j + 1) (j + 1) = nxt_r (j + 1) (idxSeq j) := by simp [idxSeq]
      have ha_eq : idxSeq j a = idxSeq a a := hidx_prefix j a (by omega)
      have h := hnxt_r (j + 1) (idxSeq j) a (Finset.mem_range.mpr hab)
      dsimp [w]
      rwa [hb_eq, ← ha_eq]
    have hw_Icc (i : ℕ) : w i ∈ Set.Icc 0 u := hz _
    let B : ℕ → E := fun i ↦ ∑ a ∈ Finset.range i, (2 : ℝ) ^ (K + a + i + 1) • w a
    have h_summable (i : ℕ) : Summable (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (K + i + (i + 1 + m) + 1) •
        w (i + 1 + m)) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ ↦
          ((2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * ‖u‖) * ((1 / 2 : ℝ) ^ m))
        ((summable_geometric_two).mul_left _) fun m ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        show K + i + (i + 1 + m) + 1 = (K + 2 * i + 2) + m by omega, pow_add, one_div]
      calc (2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * (2 : ℝ)⁻¹ ^ m * ‖w (i + 1 + m)‖
          ≤ (2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * (2 : ℝ)⁻¹ ^ m * ‖u‖ :=
            mul_le_mul_of_nonneg_left
              (norm_le_norm_of_nonneg_of_le (hw_Icc _).1 (hw_Icc _).2) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * ‖u‖ * (2 : ℝ)⁻¹ ^ m := by ring
    let T : ℕ → E := fun i ↦ ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (K + i + (i + 1 + m) + 1) • w (i + 1 + m)
    have hT_nonneg (i : ℕ) : 0 ≤ T i :=
      tsum_nonneg fun _ ↦ smul_nonneg (by positivity) (hw_Icc _).1
    have hT_norm (i : ℕ) : ‖T i‖ < η / 4 := by
      have hdom (m : ℕ) : ‖(2 : ℝ)⁻¹ ^ (K + i + (i + 1 + m) + 1) • w (i + 1 + m)‖ ≤
          ((2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * ‖u‖) * ((1 / 2 : ℝ) ^ m) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          show K + i + (i + 1 + m) + 1 = (K + 2 * i + 2) + m by omega, pow_add, one_div]
        calc (2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * (2 : ℝ)⁻¹ ^ m * ‖w (i + 1 + m)‖
            ≤ (2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * (2 : ℝ)⁻¹ ^ m * ‖u‖ :=
              mul_le_mul_of_nonneg_left
                (norm_le_norm_of_nonneg_of_le (hw_Icc _).1 (hw_Icc _).2) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * ‖u‖ * (2 : ℝ)⁻¹ ^ m := by ring
      have hle : ‖T i‖ ≤ (2 : ℝ)⁻¹ ^ (K + 2 * i + 1) * ‖u‖ := by
        have hghas : HasSum (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * ‖u‖) * ((1 / 2 : ℝ) ^ m))
            ((2 : ℝ)⁻¹ ^ (K + 2 * i + 1) * ‖u‖) := by
          have hg := hasSum_geometric_two.mul_left ((2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * ‖u‖)
          rwa [show (2 : ℝ)⁻¹ ^ (K + 2 * i + 2) * ‖u‖ * 2 = (2 : ℝ)⁻¹ ^ (K + 2 * i + 1) * ‖u‖ by
            rw [show K + 2 * i + 2 = (K + 2 * i + 1) + 1 by omega, pow_succ]; ring] at hg
        exact tsum_of_norm_bounded hghas hdom
      have hpow_le : (2 : ℝ)⁻¹ ^ (K + 2 * i + 1) * ‖u‖ ≤ (2 : ℝ)⁻¹ ^ K * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) (norm_nonneg u)
      linarith
    let d : ℕ → E := fun i ↦ (w i - B i - T i)⁺
    have hd_Icc (i : ℕ) : d i ∈ Set.Icc 0 u := ⟨posPart_nonneg _,
      sup_le ((sub_le_self _ (hT_nonneg i)).trans
        ((sub_le_self _ (Finset.sum_nonneg fun a _ ↦
          smul_nonneg (by positivity) (hw_Icc a).1)).trans (hw_Icc i).2)) hu⟩
    have hd_disj : IsDisjointSeq d := by
      suffices hlt : ∀ {i r : ℕ}, i < r → d i ⊓ d r = 0 by
        intro i r hir; rw [abs_of_nonneg (hd_Icc i).1, abs_of_nonneg (hd_Icc r).1]
        rcases lt_trichotomy i r with h | rfl | h
        · exact hlt h
        · exact (hir rfl).elim
        · rw [inf_comm]; exact hlt h
      intro i r hir
      let m := r - (i + 1)
      have hTi_ge : (2 : ℝ)⁻¹ ^ (K + i + r + 1) • w r ≤ T i := by
        have hterm := Summable.le_tsum (h_summable i) m
          (fun _ _ ↦ smul_nonneg (by positivity) (hw_Icc _).1)
        rwa [show i + 1 + m = r by omega] at hterm
      have hBr_ge : (2 : ℝ) ^ (K + i + r + 1) • w i ≤ B r :=
        Finset.single_le_sum (f := fun a ↦ (2 : ℝ) ^ (K + a + r + 1) • w a)
          (fun a _ ↦ smul_nonneg (by positivity) (hw_Icc a).1) (Finset.mem_range.mpr hir)
      let C : ℝ := (2 : ℝ) ^ (K + i + r + 1)
      have hC : 0 < C := by positivity
      have hCinv : C⁻¹ = (2 : ℝ)⁻¹ ^ (K + i + r + 1) := by dsimp [C]; rw [inv_pow]
      have hdi : d i ≤ C⁻¹ • (C • w i - w r)⁺ := by
        have h1 : w i - B i - T i ≤ w i - C⁻¹ • w r :=
          (sub_le_sub_left (hCinv ▸ hTi_ge) _).trans
            (sub_le_sub_right (sub_le_self _ (Finset.sum_nonneg fun a _ ↦
              smul_nonneg (by positivity) (hw_Icc a).1)) _)
        have h2 : w i - C⁻¹ • w r = C⁻¹ • (C • w i - w r) := by
          rw [smul_sub, inv_smul_smul₀ hC.ne']
        exact sup_le ((h1.trans_eq h2).trans (smul_le_smul_of_nonneg_left (le_posPart _)
          (inv_nonneg.mpr hC.le))) (smul_nonneg (inv_nonneg.mpr hC.le) (posPart_nonneg _))
      have hdr : d r ≤ (w r - C • w i)⁺ :=
        sup_le ((sub_le_self _ (hT_nonneg r)).trans ((sub_le_sub_left hBr_ge (w r)).trans
          (le_posPart _))) (posPart_nonneg _)
      let M := max C⁻¹ 1
      have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h_orth : (C⁻¹ • (C • w i - w r)⁺) ⊓ (w r - C • w i)⁺ = 0 := by
        have hmap := ((OrderIso.smulRight (β := E) hM).map_inf
          (C • w i - w r)⁺ (w r - C • w i)⁺).symm
        have hle2 : (w r - C • w i)⁺ ≤ M • (w r - C • w i)⁺ := by
          simpa only [one_smul] using
            smul_le_smul_of_nonneg_right (le_max_right C⁻¹ 1) (posPart_nonneg (w r - C • w i))
        refine le_antisymm ?_
          (le_inf (smul_nonneg (inv_nonneg.mpr hC.le) (posPart_nonneg _)) (posPart_nonneg _))
        calc (C⁻¹ • (C • w i - w r)⁺) ⊓ (w r - C • w i)⁺
            ≤ (M • (C • w i - w r)⁺) ⊓ (M • (w r - C • w i)⁺) :=
              inf_le_inf (smul_le_smul_of_nonneg_right (le_max_left C⁻¹ 1) (posPart_nonneg _)) hle2
          _ = M • ((C • w i - w r)⁺ ⊓ (C • w i - w r)⁻) := by
              simpa only [OrderIso.smulRight_apply,
                show w r - C • w i = -(C • w i - w r) by abel, posPart_neg] using hmap
          _ = 0 := by rw [posPart_inf_negPart_eq_zero, smul_zero]
      exact le_antisymm ((inf_le_inf hdi hdr).trans_eq h_orth) (le_inf (hd_Icc i).1 (hd_Icc r).1)
    have hd_big (i : ℕ) : η / 2 ≤ ‖d i‖ := by
      have hw_le_dTB : w i ≤ d i + T i + (w i ⊓ B i) := by
        rw [← sub_le_iff_le_add']
        refine le_inf (sub_le_self _ (add_nonneg (hd_Icc i).1 (hT_nonneg i))) ?_
        have h1 : w i - B i ≤ d i + T i := sub_le_iff_le_add.mp (le_posPart _)
        exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp h1).trans_eq (by abel))
      have hsplit : w i ≤ d i + T i +
          ∑ a ∈ Finset.range i, (w i ⊓ ((2 : ℝ) ^ (K + a + i + 1) • w a)) :=
        hw_le_dTB.trans (add_le_add_right
          (inf_finset_sum_le_sum_inf_of_nonneg (Finset.range i) (hw_Icc i).1
            (fun a _ ↦ smul_nonneg (by positivity) (hw_Icc a).1)) _)
      have hnorm_wi : ‖w i‖ ≤ ‖d i‖ + ‖T i‖ +
          ∑ a ∈ Finset.range i, ‖w i ⊓ ((2 : ℝ) ^ (K + a + i + 1) • w a)‖ :=
        ((norm_le_norm_of_nonneg_of_le (hw_Icc i).1 hsplit).trans (norm_add_le _ _)).trans
          (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
      have hsum_est : ∑ a ∈ Finset.range i, ‖w i ⊓ ((2 : ℝ) ^ (K + a + i + 1) • w a)‖ ≤ η / 4 := by
        calc ∑ a ∈ Finset.range i, ‖w i ⊓ ((2 : ℝ) ^ (K + a + i + 1) • w a)‖
            ≤ ∑ a ∈ Finset.range i, (η / 8) * ((1 / 2 : ℝ) ^ a) :=
              Finset.sum_le_sum fun a ha ↦ (hw_est (Finset.mem_range.mp ha)).le.trans_eq
                (by rw [pow_add, one_div, inv_pow]; ring)
          _ = (η / 8) * ∑ a ∈ Finset.range i, (1 / 2 : ℝ) ^ a := (Finset.mul_sum ..).symm
          _ ≤ (η / 8) * 2 := mul_le_mul_of_nonneg_left
              ((sum_geometric_two_le i).trans_eq (by norm_num)) (by positivity)
          _ = η / 4 := by ring
      linarith [hnorm (idxSeq i i), hT_norm i]
    exact not_le_of_gt (half_pos hη) (ge_of_tendsto' (hdisj d hd_Icc hd_disj) hd_big)

/-- Equivalence of antitone interval convergence and disjoint interval nullity on `[0, u]`. -/
theorem forall_antitone_le_tendsto_iff_disjoint_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [CompleteSpace E] {u : E} (hu : 0 ≤ u) :
    (∀ y : ℕ → E, Antitone y → (∀ n, 0 ≤ y n) → y 0 ≤ u → ∃ v : E, Tendsto y atTop (𝓝 v)) ↔
      (∀ d : ℕ → E, (∀ n, d n ∈ Set.Icc 0 u) → IsDisjointSeq d →
        Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0)) := by
  constructor
  · intro hant d hd hdisj
    let s : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, d k
    have hs_le (n : ℕ) : s n ≤ u := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [s, hu]
      · have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn0
        rw [show s n = (Finset.range n).sup' hne d from
          sum_eq_sup'_of_isDisjointSeq hdisj (fun k ↦ (hd k).1) hne]
        exact Finset.sup'_le hne d fun k _ ↦ (hd k).2
    let y : ℕ → E := fun n ↦ u - s n
    have hy_anti : Antitone y := antitone_nat_of_succ_le fun n ↦ by
      dsimp [y, s]; rw [Finset.sum_range_succ]
      exact sub_le_sub_left (le_add_of_nonneg_right (hd n).1) u
    obtain ⟨v, hv⟩ := hant y hy_anti (fun n ↦ sub_nonneg.mpr (hs_le n)) (by simp [y, s])
    have hs_lim : Tendsto s atTop (𝓝 (u - v)) := by
      simpa [y, sub_sub_cancel] using (tendsto_const_nhds (x := u)).sub hv
    have hd_lim : Tendsto d atTop (𝓝 0) := by
      have hdiff := (hs_lim.comp (tendsto_add_atTop_nat 1)).sub hs_lim
      simpa [s, Finset.sum_range_succ, add_sub_cancel_left] using hdiff
    exact tendsto_zero_iff_norm_tendsto_zero.mp hd_lim
  · intro hdisj y hy_anti hy0 hyu
    suffices hc : CauchySeq y from CompleteSpace.complete hc
    by_contra hnc
    rw [Metric.cauchySeq_iff] at hnc; push Not at hnc
    obtain ⟨ε, hε, hjump⟩ := hnc
    have hstep (n : ℕ) : ∃ m ≥ n, ε / 2 ≤ ‖y n - y m‖ := by
      obtain ⟨p, hpn, q, hqn, hpq⟩ := hjump n
      rw [dist_eq_norm] at hpq
      have htri : ε ≤ ‖y n - y p‖ + ‖y n - y q‖ := calc
        ε ≤ ‖y p - y q‖ := hpq
        _ = ‖(y n - y q) - (y n - y p)‖ := by abel_nf
        _ ≤ ‖y n - y q‖ + ‖y n - y p‖ := norm_sub_le _ _
        _ = ‖y n - y p‖ + ‖y n - y q‖ := add_comm _ _
      by_cases hp : ε / 2 ≤ ‖y n - y p‖
      · exact ⟨p, hpn, hp⟩
      · exact ⟨q, hqn, by linarith⟩
    choose nxt hnxt_ge hnxt_norm using hstep
    let ψ : ℕ → ℕ := Nat.rec 0 fun _ m ↦ nxt m
    have hψ_mono : Monotone ψ := monotone_nat_of_le_succ fun k ↦ hnxt_ge (ψ k)
    let w : ℕ → E := fun k ↦ y (ψ k)
    have hw_anti : Antitone w := hy_anti.comp_monotone hψ_mono
    have hw_jump (k : ℕ) : ε / 2 ≤ ‖w k - w (k + 1)‖ := hnxt_norm (ψ k)
    have hw0 (k : ℕ) : 0 ≤ w k := hy0 (ψ k)
    have hw_le_u (k : ℕ) : w k ≤ u := (hy_anti (Nat.zero_le _)).trans hyu
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * ‖u‖ / ε)
    let m : ℕ := max (M + 1) 2
    have hm2 : 2 ≤ m := le_max_right _ _
    let z : ℕ → E := fun k ↦ (w k - w (k + 1) - (1 / (m : ℝ)) • w 0)⁺
    have hz_Icc (k : ℕ) : z k ∈ Set.Icc 0 u := ⟨posPart_nonneg _,
      sup_le ((sub_le_self _ (smul_nonneg (by positivity) (hw0 0))).trans
        ((sub_le_self _ (hw0 (k + 1))).trans (hw_le_u k))) hu⟩
    have hz_norm (k : ℕ) : ε / 4 ≤ ‖z k‖ := by
      have hm_pos : (0 : ℝ) < m := by positivity
      have hsmall : ‖(1 / (m : ℝ)) • w 0‖ ≤ ε / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hm_pos), one_div,
          inv_mul_le_iff₀ hm_pos]
        have hw0_norm : ‖w 0‖ ≤ ‖u‖ := norm_le_norm_of_nonneg_of_le (hw0 0) (hw_le_u 0)
        have h1 : 4 * ‖u‖ < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
        have h2 : (M : ℝ) + 1 ≤ m := by exact_mod_cast le_max_left (M + 1) 2
        nlinarith
      have hle : w k - w (k + 1) ≤ z k + (1 / (m : ℝ)) • w 0 :=
        sub_le_iff_le_add.mp (le_posPart _)
      have hn1 : ‖w k - w (k + 1)‖ ≤ ‖z k‖ + ‖(1 / (m : ℝ)) • w 0‖ :=
        (norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr (hw_anti (Nat.le_succ k))) hle).trans
          (norm_add_le _ _)
      linarith [hw_jump k]
    refine no_tuple_inf_zero_of_disjoint_tendsto_zero hu hdisj m hm2 z (by positivity) hz_Icc
      hz_norm fun φ hφ ↦ ?_
    let a : ℕ → E := fun i ↦ w (φ i) - w (φ i + 1) - (1 / (m : ℝ)) • w 0
    let g := (Finset.range m).inf' (Finset.nonempty_range_iff.mpr (by omega)) (z ∘ φ)
    have hg_le_zi {i : ℕ} (hi : i ∈ Finset.range m) : g ≤ z (φ i) :=
      Finset.inf'_le (s := Finset.range m) (f := z ∘ φ) hi
    have hg0 : 0 ≤ g := Finset.le_inf' _ _ fun r _ ↦ (hz_Icc _).1
    have hdisj_neg {i : ℕ} (hi : i ∈ Finset.range m) : g ⊓ (a i)⁻ = 0 :=
      le_antisymm ((inf_le_inf_right _ (hg_le_zi hi)).trans_eq
        (posPart_inf_negPart_eq_zero (a i))) (le_inf hg0 (negPart_nonneg _))
    have htel : ∑ i ∈ Finset.range m, (w (φ i) - w (φ i + 1)) ≤ w 0 := by
      have hsub : ∀ k ≤ m, ∑ i ∈ Finset.range k, (w (φ i) - w (φ i + 1)) ≤
          w 0 - w (if k = 0 then 0 else φ (k - 1) + 1) := by
        intro k hkm
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have ih' := ih (Nat.le_of_succ_le hkm)
          rcases eq_or_ne k 0 with rfl | hk0
          · simp only [Finset.range_zero, Finset.sum_empty, zero_add, ↓reduceIte,
              Nat.one_ne_zero, Nat.sub_self]
            exact sub_le_sub_right (hw_anti (Nat.zero_le _)) _
          · simp only [hk0, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at ih' ⊢
            have hstep_le : w (φ k) ≤ w (φ (k - 1) + 1) :=
              hw_anti (Nat.succ_le_of_lt
                (hφ (show k - 1 < m by omega) (show k < m by omega) (by omega)))
            calc (∑ i ∈ Finset.range k, _) + (w (φ k) - w (φ k + 1))
                ≤ (w 0 - w (φ (k - 1) + 1)) + (w (φ (k - 1) + 1) - w (φ k + 1)) :=
                  add_le_add ih' (sub_le_sub_right hstep_le _)
              _ = w 0 - w (φ k + 1) := sub_add_sub_cancel _ _ _
      exact (hsub m le_rfl).trans (sub_le_self _ (hw0 _))
    have hsum_ai : ∑ i ∈ Finset.range m, a i ≤ 0 := by
      dsimp [a]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_one_div_cancel (by positivity : (m : ℝ) ≠ 0), one_smul]
      exact sub_nonpos.mpr htel
    have hg_le_neg : g ≤ ∑ i ∈ Finset.range m, (a i)⁻ := by
      have hg_le_mg : g ≤ m • g := by simpa using nsmul_le_nsmul_left hg0 (by omega : 1 ≤ m)
      have hgm : m • g ≤ ∑ i ∈ Finset.range m, (a i)⁺ := by
        have h1 := Finset.sum_le_sum (s := Finset.range m)
          fun i hi ↦ (hg_le_zi hi : g ≤ (a i)⁺)
        simpa [Finset.sum_const, Finset.card_range] using h1
      have hp_le_n : ∑ i ∈ Finset.range m, (a i)⁺ ≤ ∑ i ∈ Finset.range m, (a i)⁻ := by
        have heq : (∑ i ∈ Finset.range m, (a i)⁺) - (∑ i ∈ Finset.range m, (a i)⁻) =
            ∑ i ∈ Finset.range m, a i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ posPart_sub_negPart (a i)
        exact sub_nonpos.mp (heq.trans_le hsum_ai)
      exact hg_le_mg.trans (hgm.trans hp_le_n)
    exact le_antisymm ((le_inf le_rfl hg_le_neg).trans_eq
      (inf_finset_sum_eq_zero_of_disj (Finset.range m) hg0 (fun _ _ ↦ negPart_nonneg _)
        (fun i hi ↦ hdisj_neg hi))) hg0

section OrderContinuousSubmodule

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]

/-- The *order-continuous part* `orderContinuousPart E` ($E^a$) of a real Banach lattice `E`:
the submodule of elements `x : E` whose modulus interval `[0, |x|]` satisfies monotone order
convergence `y_n ↓ 0` in norm. -/
def orderContinuousPart : Submodule ℝ E where
  carrier := {x : E | ∀ y : ℕ → E, Antitone y → (∀ n, 0 ≤ y n) → y 0 ≤ |x| →
    ∃ v : E, Tendsto y atTop (𝓝 v)}
  zero_mem' y hy_anti hy0 hyz := ⟨0, tendsto_const_nhds.congr' <| Eventually.of_forall fun n ↦
    (le_antisymm ((hy_anti (Nat.zero_le n)).trans (by simpa using hyz)) (hy0 n)).symm⟩
  add_mem' {x z} hx hz := by
    rw [mem_ofPred_eq, forall_antitone_le_tendsto_iff_disjoint_tendsto_zero (abs_nonneg (x + z))]
    have hx' := (forall_antitone_le_tendsto_iff_disjoint_tendsto_zero (abs_nonneg x)).mp hx
    have hz' := (forall_antitone_le_tendsto_iff_disjoint_tendsto_zero (abs_nonneg z)).mp hz
    intro d hd hdisj
    let d₁ : ℕ → E := fun n ↦ d n ⊓ |x|
    let d₂ : ℕ → E := fun n ↦ d n - d₁ n
    have hd₁_Icc (n : ℕ) : d₁ n ∈ Set.Icc 0 |x| := ⟨le_inf (hd n).1 (abs_nonneg x), inf_le_right⟩
    have hd₂_Icc (n : ℕ) : d₂ n ∈ Set.Icc 0 |z| := ⟨sub_nonneg.mpr inf_le_left, by
      dsimp [d₂, d₁]; rw [sub_inf, sub_self]
      exact sup_le (abs_nonneg z) (sub_le_iff_le_add'.mpr ((hd n).2.trans (abs_add_le x z)))⟩
    have hd₁_disj : IsDisjointSeq d₁ := hdisj.mono_abs fun n ↦ by
      rw [abs_of_nonneg (hd₁_Icc n).1, abs_of_nonneg (hd n).1]; exact inf_le_left
    have hd₂_disj : IsDisjointSeq d₂ := hdisj.mono_abs fun n ↦ by
      rw [abs_of_nonneg (hd₂_Icc n).1, abs_of_nonneg (hd n).1]
      exact sub_le_self _ (hd₁_Icc n).1
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (show d n = d₁ n + d₂ n by simp [d₂]) ▸ norm_add_le (d₁ n) (d₂ n))
      (by simpa using (hx' d₁ hd₁_Icc hd₁_disj).add (hz' d₂ hd₂_Icc hd₂_disj))
  smul_mem' c x hx := by
    rw [mem_ofPred_eq, forall_antitone_le_tendsto_iff_disjoint_tendsto_zero (abs_nonneg _)]
    have hx' := (forall_antitone_le_tendsto_iff_disjoint_tendsto_zero (abs_nonneg x)).mp hx
    intro d hd hdisj
    rcases eq_or_ne c 0 with rfl | hc0
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      have h0 : d n = 0 := le_antisymm ((hd n).2.trans (by simp)) (hd n).1
      simp [h0]
    · have hcpos : 0 < |c| := abs_pos.mpr hc0
      let d' : ℕ → E := fun n ↦ |c|⁻¹ • d n
      have hd'_Icc (n : ℕ) : d' n ∈ Set.Icc 0 |x| := ⟨smul_nonneg (by positivity) (hd n).1, by
        have hle := smul_le_smul_of_nonneg_left (hd n).2 (inv_nonneg.mpr hcpos.le)
        rwa [abs_smul_real, inv_smul_smul₀ hcpos.ne'] at hle⟩
      have hd'_disj : IsDisjointSeq d' := fun m n hmn ↦ by
        dsimp [d']
        rw [abs_smul_real, abs_smul_real, abs_of_pos (inv_pos.mpr hcpos)]
        have hmap := ((OrderIso.smulRight (β := E) (inv_pos.mpr hcpos)).map_inf |d m| |d n|).symm
        simpa only [OrderIso.smulRight_apply, hdisj hmn, smul_zero] using hmap
      have hlim := hx' d' hd'_Icc hd'_disj
      have heq (n : ℕ) : ‖d n‖ = |c| * ‖d' n‖ := by
        dsimp [d']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos),
          mul_inv_cancel_left₀ hcpos.ne']
      simpa [heq] using hlim.const_mul |c|

variable {E}

@[simp, grind =]
theorem mem_orderContinuousPart_iff {x : E} :
    x ∈ orderContinuousPart E ↔
      ∀ y : ℕ → E, Antitone y → (∀ n, 0 ≤ y n) → y 0 ≤ |x| →
        ∃ v : E, Tendsto y atTop (𝓝 v) := Iff.rfl

/-- `x ∈ orderContinuousPart E` iff every disjoint sequence in `[0, |x|]` is norm-null. -/
theorem mem_orderContinuousPart_iff_disjoint_tendsto_zero {x : E} :
    x ∈ orderContinuousPart E ↔
      ∀ d : ℕ → E, (∀ n, d n ∈ Set.Icc 0 |x|) → IsDisjointSeq d →
        Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) :=
  forall_antitone_le_tendsto_iff_disjoint_tendsto_zero (abs_nonneg x)

/-- `orderContinuousPart E` is a solid subset of `E`. -/
theorem orderContinuousPart_solid {x y : E} (hx : x ∈ orderContinuousPart E) (hyx : |y| ≤ |x|) :
    y ∈ orderContinuousPart E :=
  fun z hz_anti hz0 hzy ↦ hx z hz_anti hz0 (hzy.trans hyx)

@[grind =]
theorem abs_mem_orderContinuousPart_iff {x : E} :
    |x| ∈ orderContinuousPart E ↔ x ∈ orderContinuousPart E :=
  ⟨fun h ↦ orderContinuousPart_solid h (abs_abs x).ge,
    fun h ↦ orderContinuousPart_solid h (abs_abs x).le⟩

theorem sup_mem_orderContinuousPart {x y : E} (hx : x ∈ orderContinuousPart E)
    (hy : y ∈ orderContinuousPart E) : x ⊔ y ∈ orderContinuousPart E := by
  refine orderContinuousPart_solid ((orderContinuousPart E).add_mem
    (abs_mem_orderContinuousPart_iff.mpr hx) (abs_mem_orderContinuousPart_iff.mpr hy)) ?_
  have h1 : |x ⊔ y| ≤ |x| + |y| := sup_le
    (sup_le ((le_abs_self x).trans (le_add_of_nonneg_right (abs_nonneg y)))
      ((le_abs_self y).trans (le_add_of_nonneg_left (abs_nonneg x))))
    (neg_le.mp ((neg_le_neg (le_add_of_nonneg_right (abs_nonneg y))).trans
      ((neg_le.mp (neg_le_abs x)).trans le_sup_left)))
  exact h1.trans (le_abs_self _)

theorem inf_mem_orderContinuousPart {x y : E} (hx : x ∈ orderContinuousPart E)
    (hy : y ∈ orderContinuousPart E) : x ⊓ y ∈ orderContinuousPart E := by
  have hneg : -((-x) ⊔ (-y)) = x ⊓ y := neg_sup (-x) (-y) ▸ by simp
  rw [← hneg]
  exact (orderContinuousPart E).neg_mem
    (sup_mem_orderContinuousPart ((orderContinuousPart E).neg_mem hx)
      ((orderContinuousPart E).neg_mem hy))

/-- `x ∈ orderContinuousPart E` iff `[0, |x|]` is L-weakly compact. -/
theorem mem_orderContinuousPart_iff_isLWeaklyCompactSet_Icc {x : E} :
    x ∈ orderContinuousPart E ↔ IsLWeaklyCompactSet (Set.Icc 0 |x|) := by
  rw [mem_orderContinuousPart_iff_disjoint_tendsto_zero, isLWeaklyCompactSet_iff]
  refine ⟨fun h ↦ ⟨isBounded_iff_forall_norm_le.mpr ⟨‖x‖, fun z hz ↦
    (norm_le_norm_of_nonneg_of_le hz.1 hz.2).trans_eq (norm_abs_eq_norm x)⟩, fun d hd hdisj ↦ ?_⟩,
    fun h d hd hdisj ↦ h.2 d (fun n ↦ subset_solidHull _ (hd n)) hdisj⟩
  have hd_abs_Icc (n : ℕ) : |d n| ∈ Set.Icc 0 |x| := by
    obtain ⟨w, hw, hdw⟩ := hd n
    exact ⟨abs_nonneg _, hdw.trans ((abs_of_nonneg hw.1).trans_le hw.2)⟩
  simpa only [norm_abs_eq_norm] using h (fun n ↦ |d n|) hd_abs_Icc hdisj.abs

/-- Every L-weakly compact subset of `E` is contained in `orderContinuousPart E`. -/
theorem IsLWeaklyCompactSet.subset_orderContinuousPart {A : Set E} (hA : IsLWeaklyCompactSet A) :
    A ⊆ (orderContinuousPart E : Set E) := fun x hx ↦
  mem_orderContinuousPart_iff_disjoint_tendsto_zero.mpr fun d hd hdisj ↦
    hA.2 d (fun n ↦ ⟨x, hx, (abs_of_nonneg (hd n).1).trans_le (hd n).2⟩) hdisj

/-- `orderContinuousPart E` is norm-closed in `E`. -/
theorem isClosed_orderContinuousPart : IsClosed (orderContinuousPart E : Set E) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [Metric.mem_closure_iff] at hx
  rw [SetLike.mem_coe, mem_orderContinuousPart_iff_disjoint_tendsto_zero]
  intro d hd hdisj
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hz_mem, hxz⟩ := hx (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hxz
  have hz_disj := mem_orderContinuousPart_iff_disjoint_tendsto_zero.mp hz_mem
  let d₁ : ℕ → E := fun n ↦ d n ⊓ |z|
  have hd₁_Icc (n : ℕ) : d₁ n ∈ Set.Icc 0 |z| := ⟨le_inf (hd n).1 (abs_nonneg z), inf_le_right⟩
  have hd₁_disj : IsDisjointSeq d₁ := hdisj.mono_abs fun n ↦ by
    rw [abs_of_nonneg (hd₁_Icc n).1, abs_of_nonneg (hd n).1]; exact inf_le_left
  filter_upwards [(Metric.tendsto_nhds.mp (hz_disj d₁ hd₁_Icc hd₁_disj)) (ε / 2) (half_pos hε)]
    with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn ⊢
  have hrem : d n - d₁ n ≤ |x - z| := by
    dsimp [d₁]; rw [sub_inf, sub_self]
    exact sup_le (abs_nonneg _) (sub_le_iff_le_add'.mpr ((hd n).2.trans
      (by simpa [add_comm] using (abs_add_le (x - z) z).trans_eq' (by simp))))
  have hrem_norm : ‖d n - d₁ n‖ ≤ ‖x - z‖ :=
    (norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr inf_le_left) hrem).trans_eq (norm_abs_eq_norm _)
  have hdn_norm : ‖d n‖ ≤ ‖d₁ n‖ + ‖d n - d₁ n‖ := by
    simpa only [add_sub_cancel] using norm_add_le (d₁ n) (d n - d₁ n)
  linarith

instance instIsClosedOrderContinuousPart : IsClosed (orderContinuousPart E : Set E) :=
  isClosed_orderContinuousPart

/-- Induced vector lattice structure on `orderContinuousPart E`. -/
instance instLatticeOrderContinuousPart : Lattice (orderContinuousPart E) where
  sup a b := ⟨(a : E) ⊔ (b : E), sup_mem_orderContinuousPart a.property b.property⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf a b := ⟨(a : E) ⊓ (b : E), inf_mem_orderContinuousPart a.property b.property⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2

@[simp, norm_cast]
theorem coe_sup_orderContinuousPart (a b : orderContinuousPart E) :
    ((a ⊔ b : orderContinuousPart E) : E) = (a : E) ⊔ (b : E) := rfl

@[simp, norm_cast]
theorem coe_inf_orderContinuousPart (a b : orderContinuousPart E) :
    ((a ⊓ b : orderContinuousPart E) : E) = (a : E) ⊓ (b : E) := rfl

instance instIsOrderedAddMonoidOrderContinuousPart :
    IsOrderedAddMonoid (orderContinuousPart E) where
  add_le_add_left _ _ h c := add_le_add_left (α := E) h (c : E)

instance instPosSMulMonoOrderContinuousPart : PosSMulMono ℝ (orderContinuousPart E) where
  smul_le_smul_of_nonneg_left _ hc _ _ h := smul_le_smul_of_nonneg_left (β := E) h hc

instance instHasSolidNormOrderContinuousPart : HasSolidNorm (orderContinuousPart E) where
  solid _ _ h := HasSolidNorm.solid (α := E) h

/-- The order-continuous part `orderContinuousPart E` is a Banach lattice with order-continuous
norm (`HasOrderContinuousNorm (orderContinuousPart E)`). -/
instance instHasOrderContinuousNormOrderContinuousPart :
    HasOrderContinuousNorm (orderContinuousPart E) := by
  refine hasOrderContinuousNorm_of_forall_monotone_bddAbove fun x hx_mono hx0 ⟨b, hb⟩ ↦ ?_
  let y : ℕ → E := fun n ↦ (b : E) - (x n : E)
  have hy_anti : Antitone y := fun _ _ hmn ↦ sub_le_sub_left (α := E) (hx_mono hmn) (b : E)
  have hy0 (n : ℕ) : 0 ≤ y n := sub_nonneg.mpr (hb ⟨n, rfl⟩)
  have hy_le : y 0 ≤ |(b : E)| := (sub_le_self (b : E) (hx0 0)).trans (le_abs_self _)
  obtain ⟨v, hv⟩ := b.property y hy_anti hy0 hy_le
  have hxlim : Tendsto (fun n ↦ (x n : E)) atTop (𝓝 ((b : E) - v)) := by
    simpa [y, sub_sub_cancel] using (tendsto_const_nhds (x := (b : E))).sub hv
  have hmem : (b : E) - v ∈ orderContinuousPart E :=
    isClosed_orderContinuousPart.mem_of_tendsto hxlim (Eventually.of_forall fun n ↦ (x n).property)
  exact ⟨⟨(b : E) - v, hmem⟩, tendsto_subtype_rng.mpr hxlim⟩

/-- `orderContinuousPart E = ⊤` if and only if `E` has order-continuous norm. -/
theorem orderContinuousPart_eq_top_iff :
    orderContinuousPart E = ⊤ ↔ HasOrderContinuousNorm E := by
  rw [Submodule.eq_top_iff']
  refine ⟨fun h ↦ hasOrderContinuousNorm_of_forall_monotone_bddAbove fun x hx_mono hx0 ⟨b, hb⟩ ↦ ?_,
    fun hE x y hy_anti hy0 hy_le ↦ ?_⟩
  · let y : ℕ → E := fun n ↦ b - x n
    obtain ⟨v, hv⟩ := (h b) y (fun _ _ hmn ↦ sub_le_sub_left (hx_mono hmn) b)
      (fun n ↦ sub_nonneg.mpr (hb ⟨n, rfl⟩)) ((sub_le_self b (hx0 0)).trans (le_abs_self b))
    exact ⟨b - v, by simpa [y, sub_sub_cancel] using (tendsto_const_nhds (x := b)).sub hv⟩
  · let z : ℕ → E := fun n ↦ y 0 - y n
    have hz_mono : Monotone z := fun _ _ hmn ↦ sub_le_sub_left (hy_anti hmn) (y 0)
    have hz_bdd : BddAbove (range z) := ⟨y 0, by rintro _ ⟨n, rfl⟩; exact sub_le_self _ (hy0 n)⟩
    obtain ⟨w, hw⟩ :=
      @tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm E _ _ _ hE z hz_mono hz_bdd
    exact ⟨y 0 - w, by simpa [z, sub_sub_cancel] using (tendsto_const_nhds (x := y 0)).sub hw⟩

end OrderContinuousSubmodule

end OrderContinuousPart

end BanachLattice

end
