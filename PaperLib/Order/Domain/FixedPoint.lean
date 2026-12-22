module

public import PaperLib.Order.Domain.ChainComplete
public import PaperLib.Order.Filter.Tukey.DedekindComplete

import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Countable Chain Completeness, Fixed Points, and Order Stability

This module develops monotone sequential order convergence (`Order.MonotoneTendsto`), countable
($\omega$-) chain completeness (`Order.IsOmegaChainComplete`), countable Dedekind ($\sigma$-)
completeness (`Order.IsCountablyDedekindComplete`), $\omega$-order continuity
(`Order.IsOmegaContinuous`), the Pataraia, Abian--Brown, and Kleene fixed-point theorems on partial
orders, and upward, downward, and global order stability (`Order.IsUpwardStable`,
`Order.IsDownwardStable`, `Order.IsOrderStable`) for self-maps.

## Main declarations

- `Order.MonotoneTendsto`: monotone sequential convergence $u_n \uparrow x$, with
  `Order.MonotoneTendsto.unique`, `Order.monotoneTendsto_const`, `Order.MonotoneTendsto.add`,
  `Order.monotoneTendsto_add_iff`, and `Order.monotoneTendsto_of_monotone_tendsto`.
- `Order.IsOmegaChainComplete`, `Order.omegaSup`: $\omega$-chain completeness mixin, instance from
  `Order.IsChainComplete`, `Set.Ici` / `Set.Icc` instances, and `OrderBot` chain characterization
  `Order.forall_isChain_exists_isLUB_iff_isChainComplete`.
- `Order.IsCountablyDedekindComplete`: Dedekind $\sigma$-completeness mixin, instances from
  `ConditionallyCompleteLattice` and `PaperLib.Order.IsDedekindCompletePoset`, bounded monotone
  convergence `Order.exists_monotoneTendsto_of_monotone_bddAbove`, and `ℝ` / `ℚ` witnesses.
- `Order.IsOmegaContinuous`: $\omega$-order continuity, automatic monotonicity
  `Order.IsOmegaContinuous.monotone`, `Order.isOmegaContinuous_iff_isLUB`, algebraic and
  `Set.Ici` / `Set.Icc` restriction closure, and separation from monotonicity on `[0, 1]`.
- `Order.exists_isLeast_fixedPoints_of_isDirectedComplete`,
  `Order.exists_isLeast_fixedPoints_of_isChainComplete`,
  `Order.nonempty_fixedPoints_of_isChainComplete`,
  `Order.exists_fixedPoint_of_le_of_isOmegaContinuous`,
  `Order.exists_isLeast_fixedPoints_of_isOmegaContinuous`,
  `Order.nonempty_fixedPoints_of_isOmegaContinuous`: Pataraia, Abian--Brown, and Kleene fixed-point
  theorems.
- `Order.IsUpwardStable`, `Order.IsDownwardStable`, `Order.IsOrderStable`: order stability notions,
  `Order.isOrderStable_of_tendsto_iterate`, uniqueness-to-stability criteria
  `Order.isOrderStable_of_subsingleton_fixedPoints_of_isChainComplete` and
  `Order.isOrderStable_of_subsingleton_fixedPoints_of_isOmegaContinuous`, and `ℝ` witnesses.

## References

* John Stachurski, Thomas J. Sargent, *Dynamic Programs on Partially Ordered Sets*,
  arXiv:2308.02148 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Order

/-! ### 1. Monotone Sequential Order Convergence -/

section MonotoneTendstoPreorder
variable {P : Type*} [Preorder P]

/-- Monotone sequential order convergence ($u_n \uparrow x$) in a preorder `P`. -/
def MonotoneTendsto (u : ℕ → P) (x : P) : Prop := Monotone u ∧ IsLUB (Set.range u) x

/-- Definitional unfolding of `Order.MonotoneTendsto`. -/
theorem monotoneTendsto_def (u : ℕ → P) (x : P) :
    MonotoneTendsto u x = (Monotone u ∧ IsLUB (Set.range u) x) := rfl

/-- Characterization of `Order.MonotoneTendsto`. -/
@[simp, grind =]
theorem monotoneTendsto_iff {u : ℕ → P} {x : P} :
    MonotoneTendsto u x ↔ Monotone u ∧ IsLUB (Set.range u) x := Iff.rfl

/-- Every sequence satisfying `Order.MonotoneTendsto u x` is monotone. -/
theorem MonotoneTendsto.monotone {u : ℕ → P} {x : P} (h : MonotoneTendsto u x) : Monotone u := h.1

/-- If `Order.MonotoneTendsto u x` holds, then `x` is a least upper bound of `Set.range u`. -/
theorem MonotoneTendsto.isLUB {u : ℕ → P} {x : P} (h : MonotoneTendsto u x) :
    IsLUB (Set.range u) x := h.2

/-- Every term of a sequence converging monotonically in order to `x` lies below `x`. -/
theorem MonotoneTendsto.le {u : ℕ → P} {x : P} (h : MonotoneTendsto u x) (n : ℕ) : u n ≤ x :=
  h.2.1 ⟨n, rfl⟩

/-- Any constant sequence `fun _ ↦ x` converges monotonically in order to `x`. -/
theorem monotoneTendsto_const (x : P) : MonotoneTendsto (fun _ ↦ x) x :=
  ⟨monotone_const, by rw [Set.range_const]; exact isLUB_singleton⟩

/-- Shifting a monotone sequence `u` forward by `k : ℕ` preserves `Order.MonotoneTendsto`. -/
theorem monotoneTendsto_add_iff {u : ℕ → P} (hu : Monotone u) {x : P} (k : ℕ) :
    MonotoneTendsto (fun n ↦ u (n + k)) x ↔ MonotoneTendsto u x := by
  have hu_shift : Monotone fun n ↦ u (n + k) := fun m n hmn ↦ hu (Nat.add_le_add_right hmn k)
  have hub : upperBounds (Set.range fun n ↦ u (n + k)) = upperBounds (Set.range u) := by
    ext b; simp only [mem_upperBounds, Set.forall_mem_range]
    exact ⟨fun hb m ↦ (hu (Nat.le_add_right m k)).trans (hb m), fun hb m ↦ hb (m + k)⟩
  simp only [monotoneTendsto_iff, IsLUB, IsLeast, hub]
  exact ⟨fun ⟨_, hx⟩ ↦ ⟨hu, hx⟩, fun ⟨_, hx⟩ ↦ ⟨hu_shift, hx⟩⟩

/-- Forward shift stability of `Order.MonotoneTendsto`. -/
theorem MonotoneTendsto.add {u : ℕ → P} {x : P} (h : MonotoneTendsto u x) (k : ℕ) :
    MonotoneTendsto (fun n ↦ u (n + k)) x := (monotoneTendsto_add_iff h.1 k).mpr h

/-- On an order-closed topological preorder, topological limits of monotone sequences satisfy
`Order.MonotoneTendsto`. -/
theorem monotoneTendsto_of_monotone_tendsto [TopologicalSpace P] [OrderClosedTopology P]
    {u : ℕ → P} {x : P} (hu : Monotone u) (htend : Filter.Tendsto u Filter.atTop (𝓝 x)) :
    MonotoneTendsto u x := ⟨hu, isLUB_of_tendsto_atTop hu htend⟩
end MonotoneTendstoPreorder

/-- On a partial order, the order limit in `Order.MonotoneTendsto` is unique. -/
theorem MonotoneTendsto.unique {P : Type*} [PartialOrder P] {u : ℕ → P} {x y : P}
    (hx : MonotoneTendsto u x) (hy : MonotoneTendsto u y) : x = y := hx.2.unique hy.2

/-- Negative `[Nontrivial]` witness: `id : ℕ → ℕ` has no order limit in `ℕ`. -/
theorem not_monotoneTendsto_id_nat (x : ℕ) : ¬ MonotoneTendsto id x := fun h ↦
  Nat.not_succ_le_self x (h.le (x + 1))

/-! ### 2. Countable (ω-) Chain Completeness and Subinterval Completeness -/

/-- A preorder `P` is *$\omega$-chain-complete* if every monotone `u : ℕ → P` has a least upper
bound in `P`. -/
class IsOmegaChainComplete (P : Type*) [Preorder P] : Prop where
  /-- Every monotone `ℕ`-indexed sequence has a least upper bound. -/
  exists_isLUB_monotone : ∀ ⦃u : ℕ → P⦄, Monotone u → ∃ x : P, IsLUB (Set.range u) x

section OmegaChainComplete
variable {P : Type*} [Preorder P]

/-- Unfolding characterization of `Order.IsOmegaChainComplete`. -/
@[simp, grind =]
theorem isOmegaChainComplete_iff :
    IsOmegaChainComplete P ↔ ∀ ⦃u : ℕ → P⦄, Monotone u → ∃ x : P, IsLUB (Set.range u) x :=
  ⟨fun h ↦ h.exists_isLUB_monotone, fun h ↦ ⟨h⟩⟩

/-- Choose a least upper bound of a monotone sequence in an $\omega$-chain-complete preorder. -/
noncomputable def omegaSup [IsOmegaChainComplete P] (u : ℕ → P) (hu : Monotone u) : P :=
  (IsOmegaChainComplete.exists_isLUB_monotone hu).choose

/-- Unfolding equation for `Order.omegaSup`. -/
theorem omegaSup_def [IsOmegaChainComplete P] (u : ℕ → P) (hu : Monotone u) :
    omegaSup u hu = (IsOmegaChainComplete.exists_isLUB_monotone hu).choose := rfl

/-- `Order.omegaSup u hu` is a least upper bound of `Set.range u`. -/
theorem isLUB_omegaSup [IsOmegaChainComplete P] {u : ℕ → P} (hu : Monotone u) :
    IsLUB (Set.range u) (omegaSup u hu) :=
  (IsOmegaChainComplete.exists_isLUB_monotone hu).choose_spec

/-- Every monotone sequence converges monotonically in order to `Order.omegaSup u hu`. -/
theorem monotoneTendsto_omegaSup [IsOmegaChainComplete P] {u : ℕ → P} (hu : Monotone u) :
    MonotoneTendsto u (omegaSup u hu) := ⟨hu, isLUB_omegaSup hu⟩

/-- Low-priority instance: every chain-complete preorder is $\omega$-chain-complete. -/
instance (priority := 100) instIsOmegaChainCompleteOfIsChainComplete [IsChainComplete P] :
    IsOmegaChainComplete P where
  exists_isLUB_monotone u hu :=
    IsChainComplete.exists_isLUB (Set.range_nonempty u) hu.isChain_range

/-- Countable chain completeness transfers along an order isomorphism. -/
theorem IsOmegaChainComplete.of_orderIso {Q : Type*} [Preorder Q] [IsOmegaChainComplete P]
    (e : P ≃o Q) : IsOmegaChainComplete Q where
  exists_isLUB_monotone u hu := by
    obtain ⟨x, hx⟩ := IsOmegaChainComplete.exists_isLUB_monotone (e.symm.monotone.comp hu)
    refine ⟨e x, Set.forall_mem_range.mpr fun n ↦
      e.symm.le_iff_le.mp (by simpa using hx.1 ⟨n, rfl⟩), fun b hb ↦ ?_⟩
    rw [← e.le_symm_apply]
    exact hx.2 (Set.forall_mem_range.mpr fun n ↦ e.symm.monotone (hb ⟨n, rfl⟩))

/-- Countable chain completeness is invariant under order isomorphism. -/
theorem isOmegaChainComplete_iff_of_orderIso {Q : Type*} [Preorder Q] (e : P ≃o Q) :
    IsOmegaChainComplete P ↔ IsOmegaChainComplete Q :=
  ⟨fun _ ↦ .of_orderIso e, fun _ ↦ .of_orderIso e.symm⟩

/-- Every closed upper ray `Set.Ici a` in a chain-complete preorder is chain-complete. -/
instance instIsChainCompleteIci {a : P} [IsChainComplete P] : IsChainComplete (Set.Ici a) where
  exists_isLUB C hne hchain := by
    have hne' : (Subtype.val '' C : Set P).Nonempty := hne.image Subtype.val
    obtain ⟨c₀, hc₀⟩ := hne
    have hchain' : IsChain (· ≤ ·) (Subtype.val '' C : Set P) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _; exact hchain.total hx hy
    obtain ⟨u, hu⟩ := IsChainComplete.exists_isLUB hne' hchain'
    exact ⟨⟨u, c₀.property.trans (hu.1 ⟨c₀, hc₀, rfl⟩)⟩, fun c hc ↦ hu.1 ⟨c, hc, rfl⟩,
      fun w hw ↦ hu.2 (by rintro _ ⟨c, hc, rfl⟩; exact hw hc)⟩

/-- Every closed interval `Set.Icc a b` in a chain-complete preorder is chain-complete. -/
instance instIsChainCompleteIcc {a b : P} [IsChainComplete P] : IsChainComplete (Set.Icc a b) where
  exists_isLUB C hne hchain := by
    have hne' : (Subtype.val '' C : Set P).Nonempty := hne.image Subtype.val
    obtain ⟨c₀, hc₀⟩ := hne
    have hchain' : IsChain (· ≤ ·) (Subtype.val '' C : Set P) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _; exact hchain.total hx hy
    obtain ⟨u, hu⟩ := IsChainComplete.exists_isLUB hne' hchain'
    exact ⟨⟨u, c₀.property.1.trans (hu.1 ⟨c₀, hc₀, rfl⟩), hu.2
        (by rintro _ ⟨c, _, rfl⟩; exact c.property.2)⟩,
      fun c hc ↦ hu.1 ⟨c, hc, rfl⟩, fun w hw ↦ hu.2 (by rintro _ ⟨c, hc, rfl⟩; exact hw hc)⟩

/-- Every `Set.Ici a` in an $\omega$-chain-complete preorder is $\omega$-chain-complete. -/
instance instIsOmegaChainCompleteIci {a : P} [IsOmegaChainComplete P] :
    IsOmegaChainComplete (Set.Ici a) where
  exists_isLUB_monotone u hu := by
    obtain ⟨x, hx⟩ := IsOmegaChainComplete.exists_isLUB_monotone
      (show Monotone fun n ↦ (u n : P) from fun _ _ h ↦ hu h)
    exact ⟨⟨x, (u 0).property.trans
        (hx.1 ⟨0, rfl⟩)⟩, Set.forall_mem_range.mpr fun n ↦ hx.1 ⟨n, rfl⟩,
      fun _ hw ↦ hx.2 (Set.forall_mem_range.mpr fun n ↦ hw ⟨n, rfl⟩)⟩

/-- Every `Set.Icc a b` in an $\omega$-chain-complete preorder is $\omega$-chain-complete. -/
instance instIsOmegaChainCompleteIcc {a b : P} [IsOmegaChainComplete P] :
    IsOmegaChainComplete (Set.Icc a b) where
  exists_isLUB_monotone u hu := by
    obtain ⟨x, hx⟩ := IsOmegaChainComplete.exists_isLUB_monotone
      (show Monotone fun n ↦ (u n : P) from fun _ _ h ↦ hu h)
    exact ⟨⟨x, (u 0).property.1.trans (hx.1 ⟨0, rfl⟩),
        hx.2 (Set.forall_mem_range.mpr fun n ↦ (u n).property.2)⟩,
      Set.forall_mem_range.mpr fun n ↦ hx.1 ⟨n, rfl⟩,
      fun _ hw ↦ hx.2 (Set.forall_mem_range.mpr fun n ↦ hw ⟨n, rfl⟩)⟩

/-- Under `OrderBot`, all-chain completeness is equivalent to `Order.IsChainComplete`. -/
theorem forall_isChain_exists_isLUB_iff_isChainComplete [OrderBot P] :
    (∀ C : Set P, IsChain (· ≤ ·) C → ∃ x : P, IsLUB C x) ↔ IsChainComplete P :=
  ⟨fun h ↦ ⟨fun C _ hchain ↦ h C hchain⟩, fun h C hchain ↦ C.eq_empty_or_nonempty.elim
    (fun h0 ↦ h0 ▸ ⟨⊥, isLUB_empty⟩) (fun hne ↦ h.exists_isLUB hne hchain)⟩
end OmegaChainComplete

/-- Positive `[Nontrivial]` witness: `Set ℕ` is $\omega$-chain-complete. -/
theorem isOmegaChainComplete_set_nat : IsOmegaChainComplete (Set ℕ) := inferInstance

/-- Positive `[Nontrivial]` witness: `Set.Icc (0 : ℝ) 1` is $\omega$-chain-complete. -/
theorem isOmegaChainComplete_unitInterval : IsOmegaChainComplete (Set.Icc (0 : ℝ) 1) :=
  inferInstance

/-- Negative `[Nontrivial]` witness: `ℕ` is not $\omega$-chain-complete. -/
theorem not_isOmegaChainComplete_nat : ¬ IsOmegaChainComplete ℕ := fun h ↦ by
  obtain ⟨x, hx⟩ := h.exists_isLUB_monotone (u := id) monotone_id
  exact Nat.not_succ_le_self x (hx.1 ⟨x + 1, rfl⟩)

/-! ### 3. Countable Dedekind (Dedekind σ-) Completeness -/

/-- A preorder `P` is *countably Dedekind complete* (*Dedekind $\sigma$-complete*) if every
nonempty countable subset `A : Set P` that is bounded above admits a least upper bound in `P`. -/
class IsCountablyDedekindComplete (P : Type*) [Preorder P] : Prop where
  /-- Every nonempty countable bounded-above subset has a least upper bound. -/
  exists_isLUB_countable_bddAbove :
    ∀ ⦃A : Set P⦄, A.Nonempty → A.Countable → BddAbove A → ∃ x : P, IsLUB A x

/-- Unfolding characterization of `Order.IsCountablyDedekindComplete`. -/
@[simp, grind =]
theorem isCountablyDedekindComplete_iff {P : Type*} [Preorder P] :
    IsCountablyDedekindComplete P ↔
      ∀ ⦃A : Set P⦄, A.Nonempty → A.Countable → BddAbove A → ∃ x : P, IsLUB A x :=
  ⟨fun h ↦ h.exists_isLUB_countable_bddAbove, fun h ↦ ⟨h⟩⟩

/-- Every nonempty countable bounded-above subset in a countably Dedekind complete preorder has a
least upper bound. -/
theorem IsCountablyDedekindComplete.exists_isLUB {P : Type*} [Preorder P]
    [IsCountablyDedekindComplete P] {A : Set P} (hne : A.Nonempty) (hcnt : A.Countable)
    (hbdd : BddAbove A) : ∃ x : P, IsLUB A x :=
  IsCountablyDedekindComplete.exists_isLUB_countable_bddAbove hne hcnt hbdd

/-- Low-priority instance: every conditionally complete lattice is countably Dedekind complete. -/
instance (priority := 100) instIsCountablyDedekindCompleteOfConditionallyCompleteLattice
    (P : Type*) [ConditionallyCompleteLattice P] : IsCountablyDedekindComplete P where
  exists_isLUB_countable_bddAbove A hne _ hbdd := ⟨sSup A, isLUB_csSup hne hbdd⟩

/-- Low-priority instance: every Dedekind complete poset is countably Dedekind complete. -/
instance (priority := 100) instIsCountablyDedekindCompleteOfIsDedekindCompletePoset
    (P : Type*) [PartialOrder P] [PaperLib.Order.IsDedekindCompletePoset P] :
    IsCountablyDedekindComplete P where
  exists_isLUB_countable_bddAbove _ _ _ hbdd :=
    PaperLib.Order.IsDedekindCompletePoset.exists_isLUB hbdd

/-- Bounded-above monotone sequences converge in a countably Dedekind complete preorder. -/
theorem exists_monotoneTendsto_of_monotone_bddAbove {P : Type*} [Preorder P]
    [IsCountablyDedekindComplete P] {u : ℕ → P} (hu : Monotone u)
    (hbdd : BddAbove (Set.range u)) : ∃ x : P, MonotoneTendsto u x :=
  (IsCountablyDedekindComplete.exists_isLUB (Set.range_nonempty u) (Set.countable_range u)
    hbdd).imp fun _ hx ↦ ⟨hu, hx⟩

/-- Positive `[Nontrivial]` witness: `ℝ` (which has no `⊥`) is countably Dedekind complete. -/
theorem isCountablyDedekindComplete_real : IsCountablyDedekindComplete ℝ := inferInstance

private theorem not_sq_eq_two_nat : ∀ b a : ℕ, 0 < b → a * a ≠ 2 * (b * b) := fun b ↦
  Nat.strongRecOn b fun b ih a _ heq ↦ (Nat.mod_two_eq_zero_or_one a).elim
    (fun _ ↦ by
      let k := a / 2; have hak : a = 2 * k := by omega
      rw [hak] at heq; exact ih k (by nlinarith) b (by nlinarith) (by nlinarith))
    (fun _ ↦ by
      let k := a / 2; have hak : a = 2 * k + 1 := by omega
      rw [hak] at heq; have hmod : 4 * (k * k + k) + 1 = 2 * (b * b) := by linarith
      omega)

/-- Negative `[Nontrivial]` witness: `ℚ` is not countably Dedekind complete. -/
theorem not_isCountablyDedekindComplete_rat : ¬ IsCountablyDedekindComplete ℚ := by
  intro h
  let A : Set ℚ := {q : ℚ | 0 ≤ q ∧ q ^ 2 < 2}
  have hcnt : A.Countable := (Set.countable_range fun p : ℕ × ℕ ↦ (p.1 : ℚ) / (p.2 : ℚ)).mono
    fun q hq ↦ by
      refine ⟨(q.num.toNat, q.den), ?_⟩
      have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.1)
      dsimp only; rw [hnum, Rat.num_div_den]
  have hne : A.Nonempty := ⟨0, le_rfl, by norm_num⟩
  have hbdd : BddAbove A := ⟨2, fun q hq ↦ by nlinarith [hq.1, hq.2]⟩
  obtain ⟨x, hx⟩ := h.exists_isLUB hne hcnt hbdd
  have hx0 : 0 ≤ x := hx.1 ⟨le_rfl, by norm_num⟩
  rcases lt_trichotomy (x ^ 2) 2 with hlt | heq | hgt
  · let ε : ℚ := min 1 ((2 - x ^ 2) / (2 * (2 * x + 1)))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ (2 - x ^ 2) / (2 * (2 * x + 1)) := min_le_right _ _
    have hpos : 0 < 2 * x + 1 := by linarith
    have hle := mul_le_mul_of_nonneg_right hε2 hpos.le
    have hsimp : (2 - x ^ 2) / (2 * (2 * x + 1)) * (2 * x + 1) = (2 - x ^ 2) / 2 := by
      field_simp [hpos.ne']
    linarith [hx.1 (show x + ε ∈ A from ⟨by linarith, by nlinarith⟩)]
  · let a : ℕ := x.num.toNat
    have ha_cast : (a : ℚ) = x.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx0)
    have hx_eq : x = (a : ℚ) / (x.den : ℚ) := by rw [ha_cast, Rat.num_div_den]
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    rw [hx_eq, div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at heq
    exact not_sq_eq_two_nat x.den a x.den_pos (Nat.cast_injective (R := ℚ) (by push_cast; linarith))
  · have hx_pos : 0 < x := by nlinarith
    let ε : ℚ := min x ((x ^ 2 - 2) / (4 * x))
    have hε_pos : 0 < ε := lt_min hx_pos (div_pos (by linarith) (by linarith))
    have hεx : ε ≤ x := min_le_left _ _
    have hε2 : ε ≤ (x ^ 2 - 2) / (4 * x) := min_le_right _ _
    have hle := mul_le_mul_of_nonneg_left hε2 (by linarith : 0 ≤ 2 * x)
    have hsimp : 2 * x * ((x ^ 2 - 2) / (4 * x)) = (x ^ 2 - 2) / 2 := by
      field_simp [hx_pos.ne']; ring
    linarith [hx.2 (show x - ε ∈ upperBounds A from fun q hq ↦ by nlinarith [hq.1, hq.2])]

/-! ### 4. ω-Order Continuity -/

section OmegaContinuous
variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- A map `f : P → Q` between preorders is *$\omega$-order continuous* if it preserves
`Order.MonotoneTendsto`. -/
def IsOmegaContinuous (f : P → Q) : Prop :=
  ∀ ⦃u : ℕ → P⦄ ⦃x : P⦄, MonotoneTendsto u x → MonotoneTendsto (f ∘ u) (f x)

/-- Definitional unfolding of `Order.IsOmegaContinuous`. -/
theorem isOmegaContinuous_def (f : P → Q) :
    IsOmegaContinuous f =
      (∀ ⦃u : ℕ → P⦄ ⦃x : P⦄, MonotoneTendsto u x → MonotoneTendsto (f ∘ u) (f x)) := rfl

/-- Characterization of `Order.IsOmegaContinuous`. -/
@[simp, grind =]
theorem isOmegaContinuous_iff {f : P → Q} :
    IsOmegaContinuous f ↔
      ∀ ⦃u : ℕ → P⦄ ⦃x : P⦄, MonotoneTendsto u x → MonotoneTendsto (f ∘ u) (f x) := Iff.rfl

private theorem monotone_of_forall_monotone_isLUB {f : P → Q}
    (hf : ∀ ⦃u : ℕ → P⦄ ⦃x : P⦄, Monotone u → IsLUB (Set.range u) x →
      IsLUB (Set.range (f ∘ u)) (f x)) : Monotone f := fun a b hab ↦ by
  let u : ℕ → P := fun | 0 => a | _ + 1 => b
  have hu : Monotone u := fun m n hmn ↦ by
    cases m <;> cases n
    · exact le_rfl
    · exact hab
    · exact (Nat.not_succ_le_zero _ hmn).elim
    · exact le_rfl
  exact (hf hu ⟨by rintro _ ⟨_ | _, rfl⟩; exacts [hab, le_rfl], fun _ hw ↦ hw ⟨1, rfl⟩⟩).1 ⟨0, rfl⟩

/-- Every $\omega$-order continuous map between preorders is monotone. -/
theorem IsOmegaContinuous.monotone {f : P → Q} (hf : IsOmegaContinuous f) : Monotone f :=
  monotone_of_forall_monotone_isLUB fun _ _ hu hx ↦ (hf ⟨hu, hx⟩).2

/-- Supremum characterization of `Order.IsOmegaContinuous`. -/
theorem isOmegaContinuous_iff_isLUB {f : P → Q} :
    IsOmegaContinuous f ↔
      ∀ ⦃u : ℕ → P⦄ ⦃x : P⦄, Monotone u → IsLUB (Set.range u) x →
        IsLUB (Set.range (f ∘ u)) (f x) :=
  ⟨fun hf _ _ hu hx ↦ (hf ⟨hu, hx⟩).2, fun hf _ _ ⟨hu, hx⟩ ↦
    ⟨(monotone_of_forall_monotone_isLUB hf).comp hu, hf hu hx⟩⟩

/-- The identity map on any preorder is $\omega$-order continuous. -/
theorem IsOmegaContinuous.id : IsOmegaContinuous (id : P → P) := fun _ _ h ↦ h

/-- The composition of two $\omega$-order continuous maps is $\omega$-order continuous. -/
theorem IsOmegaContinuous.comp {g : Q → R} {f : P → Q} (hg : IsOmegaContinuous g)
    (hf : IsOmegaContinuous f) : IsOmegaContinuous (g ∘ f) := fun _ _ h ↦ hg (hf h)

/-- Every constant map between preorders is $\omega$-order continuous. -/
theorem isOmegaContinuous_const (q : Q) : IsOmegaContinuous (fun _ : P ↦ q) :=
  fun _ _ _ ↦ monotoneTendsto_const q

/-- Restriction of an $\omega$-order continuous map `f : P → P` to an invariant `Set.Ici a`. -/
theorem IsOmegaContinuous.restrict_Ici {f : P → P} (hf : IsOmegaContinuous f) {a : P}
    (hm : Set.MapsTo f (Set.Ici a) (Set.Ici a)) :
    IsOmegaContinuous (hm.restrict f (Set.Ici a) (Set.Ici a)) := by
  rintro u x ⟨hu, hx⟩
  have hx' : IsLUB (Set.range fun n ↦ (u n : P)) (x : P) :=
    ⟨Set.forall_mem_range.mpr fun n ↦ hx.1 ⟨n, rfl⟩, fun w hw ↦ hx.2
      (show (⟨w, (u 0).property.trans (hw ⟨0, rfl⟩)⟩ : Set.Ici a) ∈ upperBounds (Set.range u) from
        Set.forall_mem_range.mpr fun n ↦ hw ⟨n, rfl⟩)⟩
  obtain ⟨hf_mono, hflub⟩ := hf ⟨fun _ _ hmn ↦ hu hmn, hx'⟩
  exact ⟨fun _ _ hmn ↦ hf_mono hmn, Set.forall_mem_range.mpr fun n ↦ hflub.1 ⟨n, rfl⟩,
    fun _ hw ↦ hflub.2 (Set.forall_mem_range.mpr fun n ↦ hw ⟨n, rfl⟩)⟩

/-- On an $\omega$-chain-complete preorder, restriction of an $\omega$-order continuous map
`f : P → P` to an invariant `Set.Icc a b` is $\omega$-order continuous. -/
theorem IsOmegaContinuous.restrict_Icc [IsOmegaChainComplete P] {f : P → P}
    (hf : IsOmegaContinuous f) {a b : P} (hm : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    IsOmegaContinuous (hm.restrict f (Set.Icc a b) (Set.Icc a b)) := by
  rintro u x ⟨hu, hx⟩
  have hu' : Monotone fun n ↦ (u n : P) := fun _ _ hmn ↦ hu hmn
  obtain ⟨y, hy⟩ := IsOmegaChainComplete.exists_isLUB_monotone hu'
  have hy_ub : (⟨y, (u 0).property.1.trans (hy.1 ⟨0, rfl⟩),
      hy.2 (Set.forall_mem_range.mpr fun n ↦ (u n).property.2)⟩ : Set.Icc a b) ∈
        upperBounds (Set.range u) := Set.forall_mem_range.mpr fun n ↦ hy.1 ⟨n, rfl⟩
  have hxy : (x : P) ≤ y := hx.2 hy_ub
  have hyx : y ≤ (x : P) := hy.2 (Set.forall_mem_range.mpr fun n ↦ hx.1 ⟨n, rfl⟩)
  have hx' : IsLUB (Set.range fun n ↦ (u n : P)) (x : P) :=
    ⟨fun _ hz ↦ (hy.1 hz).trans hyx, fun _ hw ↦ hxy.trans (hy.2 hw)⟩
  obtain ⟨hf_mono, hflub⟩ := hf ⟨hu', hx'⟩
  exact ⟨fun _ _ hmn ↦ hf_mono hmn, Set.forall_mem_range.mpr fun n ↦ hflub.1 ⟨n, rfl⟩,
    fun _ hw ↦ hflub.2 (Set.forall_mem_range.mpr fun n ↦ hw ⟨n, rfl⟩)⟩
end OmegaContinuous

/-- Positive `[Nontrivial]` witness: `id` on `Set.Icc (0 : ℝ) 1` is $\omega$-order continuous. -/
theorem isOmegaContinuous_id_unitInterval :
    IsOmegaContinuous (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) := IsOmegaContinuous.id

/-- Negative `[Nontrivial]` separation witness: there exists a monotone self-map on
`Set.Icc (0 : ℝ) 1` (sending `[0, 1)` to `0` and `1` to `1`) that is not $\omega$-order
continuous. -/
theorem exists_monotone_not_isOmegaContinuous_unitInterval :
    ∃ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1, Monotone f ∧ ¬ IsOmegaContinuous f := by
  classical
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦ if (x : ℝ) < 1 then z0 else z1
  refine ⟨f, fun x y hxy ↦ ?_, fun hf ↦ ?_⟩
  · dsimp only [f]; split_ifs with hx hy
    · exact le_rfl
    · exact zero_le_one
    · exfalso; linarith [x.property.2, Subtype.coe_le_coe.mpr hxy]
    · exact le_rfl
  · let u : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨1 - 1 / ((n : ℝ) + 1), by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [div_le_one_of_le₀ hn (by positivity)],
      by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]⟩
    have hu_mono : Monotone u := fun m n hmn ↦ by
      change 1 - 1 / ((m : ℝ) + 1) ≤ 1 - 1 / ((n : ℝ) + 1)
      have hmn_cast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_le (α := ℝ)).mpr hmn]
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) hmn_cast]
    have hu_lub : IsLUB (Set.range u) z1 :=
      ⟨Set.forall_mem_range.mpr fun n ↦ (u n).property.2, fun w hw ↦ by
        change (1 : ℝ) ≤ w; by_contra hlt
        have hw_sub : 0 < 1 - (w : ℝ) := by linarith [not_le.mp hlt]
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - (w : ℝ)))
        have hdiv : 1 / ((n : ℝ) + 1) < 1 - (w : ℝ) :=
          (one_div_lt hw_sub (by positivity)).mp (by linarith)
        linarith [show 1 - 1 / ((n : ℝ) + 1) ≤ (w : ℝ) from hw ⟨n, rfl⟩]⟩
    have hfu := (hf ⟨hu_mono, hu_lub⟩).2
    rw [show f z1 = z1 from ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (1 : ℝ) h).elim] at hfu
    have hub0 : z0 ∈ upperBounds (Set.range (f ∘ u)) := Set.forall_mem_range.mpr fun n ↦ by
      have hn_lt : (u n : ℝ) < 1 := by
        change 1 - 1 / ((n : ℝ) + 1) < 1
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      exact (ite_eq_left_iff.mpr fun h ↦ (h hn_lt).elim : (f ∘ u) n = z0).le
    linarith [show (1 : ℝ) ≤ 0 from hfu.2 hub0]

/-! ### 5. Pataraia, Abian–Brown, and Kleene Fixed-Point Theorems -/

section FixedPointTheorems

/-- **Pataraia's Fixed-Point Theorem**: on a directed-complete partial order `P` with a bottom
element `⊥`, every monotone self-map `f : P → P` admits a least fixed point `x`, which moreover
lies below every pre-fixed point (`f y ≤ y → x ≤ y`). -/
theorem exists_isLeast_fixedPoints_of_isDirectedComplete {P : Type*} [PartialOrder P] [OrderBot P]
    [IsDirectedComplete P] {f : P → P} (hf : Monotone f) :
    ∃ x : P, IsLeast (Function.fixedPoints f) x ∧ ∀ y : P, f y ≤ y → x ≤ y := by
  let Good (A : Set P) : Prop := ⊥ ∈ A ∧ Set.MapsTo f A A ∧ DirSupClosed A
  let S : Set P := ⋂₀ {A : Set P | Good A}
  have hS_bot : ⊥ ∈ S := Set.mem_sInter.mpr fun _ hA ↦ hA.1
  have hS_maps : Set.MapsTo f S S := fun _ hx ↦
    Set.mem_sInter.mpr fun A hA ↦ hA.2.1 (Set.mem_sInter.mp hx A hA)
  have hS_dir : DirSupClosed S := fun D hDS hne hdir u hu ↦ Set.mem_sInter.mpr fun A hA ↦
    hA.2.2 (hDS.trans (Set.sInter_subset_of_mem hA)) hne hdir hu
  have hS_le_pre : ∀ {y : P}, f y ≤ y → ∀ s ∈ S, s ≤ y := fun hfy s hs ↦
    Set.sInter_subset_of_mem (show Good (Set.Iic _) from
      ⟨bot_le, fun _ hz ↦ (hf hz).trans hfy, DirSupClosed.Iic _⟩) hs
  have hS_post : ∀ s ∈ S, s ≤ f s := fun s hs ↦
    (show s ∈ {s ∈ S | s ≤ f s} from Set.sInter_subset_of_mem (show Good {s ∈ S | s ≤ f s} from
      ⟨⟨hS_bot, bot_le⟩, fun _ hs ↦ ⟨hS_maps hs.1, hf hs.2⟩,
        fun _ hDS₀ hne hdir _ hu ↦ ⟨hS_dir (fun _ hd ↦ (hDS₀ hd).1) hne hdir hu,
          hu.2 fun _ hd ↦ (hDS₀ hd).2.trans (hf (hu.1 hd))⟩⟩) hs).2
  let M : Set (S → S) := {g : S → S | Monotone g ∧ ∀ q : S, q ≤ g q}
  let fS : S → S := fun q ↦ ⟨f q.val, hS_maps q.property⟩
  have hidM : (id : S → S) ∈ M := ⟨monotone_id, fun _ ↦ le_rfl⟩
  have hfSM : fS ∈ M := ⟨fun _ _ hab ↦ hf hab, fun q ↦ hS_post q.val q.property⟩
  have hM_comp : ∀ {g₁ g₂ : S → S}, g₁ ∈ M → g₂ ∈ M →
      g₁ ∘ g₂ ∈ M ∧ g₁ ≤ g₁ ∘ g₂ ∧ g₂ ≤ g₁ ∘ g₂ := fun hg₁ hg₂ ↦
    ⟨⟨hg₁.1.comp hg₂.1, fun q ↦ (hg₂.2 q).trans (hg₁.2 _)⟩,
      fun q ↦ hg₁.1 (hg₂.2 q), fun q ↦ hg₁.2 _⟩
  have h_eval_lub : ∀ q : S, ∃ r : S, IsLUB ((fun g : S → S ↦ g q) '' M) r := fun q ↦ by
    let EqP : Set P := (fun g : S → S ↦ (g q : P)) '' M
    have hne : EqP.Nonempty := ⟨q.val, id, hidM, rfl⟩
    have hdir : DirectedOn (· ≤ ·) EqP := by
      rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
      obtain ⟨hcomp, hle₁, hle₂⟩ := hM_comp hg₁ hg₂
      exact ⟨((g₁ ∘ g₂) q : P), ⟨g₁ ∘ g₂, hcomp, rfl⟩, hle₁ q, hle₂ q⟩
    obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB hne hdir
    exact ⟨⟨u, hS_dir (by rintro _ ⟨g, _, rfl⟩; exact (g q).property) hne hdir hu⟩,
      by rintro _ ⟨g, hg, rfl⟩; exact hu.1 ⟨g, hg, rfl⟩,
      fun _ hw ↦ hu.2 (by rintro _ ⟨g, hg, rfl⟩; exact hw ⟨g, hg, rfl⟩)⟩
  choose h hh using h_eval_lub
  have hhM : h ∈ M := ⟨fun q₁ q₂ hq ↦ (hh q₁).2 (by
      rintro _ ⟨g, hg, rfl⟩; exact (hg.1 hq).trans ((hh q₂).1 ⟨g, hg, rfl⟩)),
    fun q ↦ (hh q).1 ⟨id, hidM, rfl⟩⟩
  let q₀ : S := ⟨⊥, hS_bot⟩
  have hfix : f (h q₀).val = (h q₀).val := congrArg Subtype.val
    (le_antisymm ((hh q₀).1 ⟨fS ∘ h, (hM_comp hfSM hhM).1, rfl⟩) (hfSM.2 (h q₀)))
  exact ⟨(h q₀).val, ⟨hfix, fun _ hy ↦ hS_le_pre hy.le _ (h q₀).property⟩,
    fun _ hy ↦ hS_le_pre hy _ (h q₀).property⟩

/-- **Abian–Brown Fixed-Point Theorem**: on a chain-complete poset `P` with `⊥`, every monotone
`f : P → P` admits a least fixed point lying below every pre-fixed point. -/
theorem exists_isLeast_fixedPoints_of_isChainComplete {P : Type*} [PartialOrder P] [OrderBot P]
    [IsChainComplete P] {f : P → P} (hf : Monotone f) :
    ∃ x : P, IsLeast (Function.fixedPoints f) x ∧ ∀ y : P, f y ≤ y → x ≤ y := by
  have hdc : IsDirectedComplete P := isDirectedComplete_of_isChainComplete
  exact exists_isLeast_fixedPoints_of_isDirectedComplete hf

/-- Every monotone self-map on a chain-complete poset with `⊥` has a fixed point. -/
theorem nonempty_fixedPoints_of_isChainComplete {P : Type*} [PartialOrder P] [OrderBot P]
    [IsChainComplete P] {f : P → P} (hf : Monotone f) : (Function.fixedPoints f).Nonempty := by
  obtain ⟨x, hx, _⟩ := exists_isLeast_fixedPoints_of_isChainComplete hf; exact ⟨x, hx.1⟩

/-- **Kleene Fixed-Point Theorem from a Post-Fixed Seed**: on an $\omega$-chain-complete poset `P`,
for $\omega$-order continuous `f : P → P` and `v ≤ f v`, `fun n ↦ f^[n] v` converges monotonically
in order to a fixed point `x` below every pre-fixed point `y ≥ v`. -/
theorem exists_fixedPoint_of_le_of_isOmegaContinuous {P : Type*} [PartialOrder P]
    [IsOmegaChainComplete P] {f : P → P} (hf : IsOmegaContinuous f) {v : P} (hv : v ≤ f v) :
    ∃ x : P, MonotoneTendsto (fun n ↦ f^[n] v) x ∧ f x = x ∧
      ∀ y : P, v ≤ y → f y ≤ y → x ≤ y := by
  have hmono : Monotone f := hf.monotone
  let u : ℕ → P := fun n ↦ f^[n] v
  have hu : Monotone u := monotone_nat_of_le_succ fun n ↦
    Nat.rec hv (fun k ih ↦ by simpa only [u, Function.iterate_succ_apply'] using hmono ih) n
  let x : P := omegaSup u hu
  have hx : MonotoneTendsto u x := monotoneTendsto_omegaSup hu
  have hfu_eq : f ∘ u = fun n ↦ u (n + 1) :=
    funext fun n ↦ (Function.iterate_succ_apply' f n v).symm
  have hfx_mt : MonotoneTendsto (fun n ↦ u (n + 1)) (f x) := hfu_eq ▸ hf hx
  refine ⟨x, hx, hfx_mt.unique (hx.add 1), fun y hvy hfy ↦ hx.isLUB.2 ?_⟩
  exact Set.forall_mem_range.mpr fun n ↦ Nat.rec hvy
    (fun k ih ↦ by simpa only [u, Function.iterate_succ_apply'] using (hmono ih).trans hfy) n

/-- **Kleene Least Fixed-Point Theorem**: on an $\omega$-chain-complete poset `P` with `⊥`, every
$\omega$-order continuous `f : P → P` admits a least fixed point `x` with `f^[n] ⊥ ↑ x`, lying
below every pre-fixed point of `f`. -/
theorem exists_isLeast_fixedPoints_of_isOmegaContinuous {P : Type*} [PartialOrder P] [OrderBot P]
    [IsOmegaChainComplete P] {f : P → P} (hf : IsOmegaContinuous f) :
    ∃ x : P, MonotoneTendsto (fun n ↦ f^[n] ⊥) x ∧ IsLeast (Function.fixedPoints f) x ∧
      ∀ y : P, f y ≤ y → x ≤ y := by
  obtain ⟨x, hx_mt, hfx, hx_pre⟩ := exists_fixedPoint_of_le_of_isOmegaContinuous hf bot_le
  exact ⟨x, hx_mt, ⟨hfx, fun y hy ↦ hx_pre y bot_le hy.le⟩, fun y hy ↦ hx_pre y bot_le hy⟩

/-- Every $\omega$-order continuous self-map on an $\omega$-chain-complete poset with `⊥` has a
fixed point. -/
theorem nonempty_fixedPoints_of_isOmegaContinuous {P : Type*} [PartialOrder P] [OrderBot P]
    [IsOmegaChainComplete P] {f : P → P} (hf : IsOmegaContinuous f) :
    (Function.fixedPoints f).Nonempty := by
  obtain ⟨x, _, hx, _⟩ := exists_isLeast_fixedPoints_of_isOmegaContinuous hf; exact ⟨x, hx.1⟩
end FixedPointTheorems

/-! ### 6. Upward, Downward, and Order Stability -/

section OrderStabilityDefs
variable {P : Type*} [Preorder P]

/-- A self-map `f : P → P` is *upward stable* if it has a unique fixed point `x` and `v ≤ f v →
v ≤ x`. -/
def IsUpwardStable (f : P → P) : Prop :=
  (∃! x : P, f x = x) ∧ ∀ ⦃v x : P⦄, f x = x → v ≤ f v → v ≤ x

/-- Definitional unfolding of `Order.IsUpwardStable`. -/
theorem isUpwardStable_def (f : P → P) :
    IsUpwardStable f = ((∃! x : P, f x = x) ∧ ∀ ⦃v x : P⦄, f x = x → v ≤ f v → v ≤ x) := rfl

/-- Characterization of `Order.IsUpwardStable`. -/
@[simp, grind =]
theorem isUpwardStable_iff {f : P → P} :
    IsUpwardStable f ↔ (∃! x : P, f x = x) ∧ ∀ ⦃v x : P⦄, f x = x → v ≤ f v → v ≤ x := Iff.rfl

/-- Every upward-stable map admits a unique fixed point. -/
theorem IsUpwardStable.existsUnique_fixedPoint {f : P → P} (h : IsUpwardStable f) :
    ∃! x : P, f x = x := h.1

/-- Under upward stability, any post-fixed point lies below the fixed point. -/
theorem IsUpwardStable.le_of_le_apply {f : P → P} (h : IsUpwardStable f) {v x : P}
    (hx : f x = x) (hv : v ≤ f v) : v ≤ x := h.2 hx hv

/-- Single-witness existential characterization of `Order.IsUpwardStable`. -/
theorem isUpwardStable_iff_exists {f : P → P} :
    IsUpwardStable f ↔ ∃ x : P, (∀ y : P, f y = y ↔ y = x) ∧ ∀ v : P, v ≤ f v → v ≤ x :=
  ⟨fun ⟨⟨x, hx, huniq⟩, hup⟩ ↦ ⟨x, fun y ↦ ⟨huniq y, fun hy ↦ hy ▸ hx⟩, fun _ hv ↦ hup hx hv⟩,
    fun ⟨x, huniq, hup⟩ ↦ ⟨⟨x, (huniq x).mpr rfl, fun y hy ↦ (huniq y).mp hy⟩,
      fun _ y hy hv ↦ (huniq y).mp hy ▸ hup _ hv⟩⟩

/-- A self-map `f : P → P` is *downward stable* if it has a unique fixed point `x` and `f v ≤ v →
x ≤ v`. -/
def IsDownwardStable (f : P → P) : Prop :=
  (∃! x : P, f x = x) ∧ ∀ ⦃v x : P⦄, f x = x → f v ≤ v → x ≤ v

/-- Definitional unfolding of `Order.IsDownwardStable`. -/
theorem isDownwardStable_def (f : P → P) :
    IsDownwardStable f = ((∃! x : P, f x = x) ∧ ∀ ⦃v x : P⦄, f x = x → f v ≤ v → x ≤ v) := rfl

/-- Characterization of `Order.IsDownwardStable`. -/
@[simp, grind =]
theorem isDownwardStable_iff {f : P → P} :
    IsDownwardStable f ↔ (∃! x : P, f x = x) ∧ ∀ ⦃v x : P⦄, f x = x → f v ≤ v → x ≤ v := Iff.rfl

/-- Every downward-stable map admits a unique fixed point. -/
theorem IsDownwardStable.existsUnique_fixedPoint {f : P → P} (h : IsDownwardStable f) :
    ∃! x : P, f x = x := h.1

/-- Under downward stability, any pre-fixed point lies above the fixed point. -/
theorem IsDownwardStable.le_of_apply_le {f : P → P} (h : IsDownwardStable f) {v x : P}
    (hx : f x = x) (hv : f v ≤ v) : x ≤ v := h.2 hx hv

/-- Single-witness existential characterization of `Order.IsDownwardStable`. -/
theorem isDownwardStable_iff_exists {f : P → P} :
    IsDownwardStable f ↔ ∃ x : P, (∀ y : P, f y = y ↔ y = x) ∧ ∀ v : P, f v ≤ v → x ≤ v :=
  ⟨fun ⟨⟨x, hx, huniq⟩, hdown⟩ ↦
      ⟨x, fun y ↦ ⟨huniq y, fun hy ↦ hy ▸ hx⟩, fun _ hv ↦ hdown hx hv⟩,
    fun ⟨x, huniq, hdown⟩ ↦ ⟨⟨x, (huniq x).mpr rfl, fun y hy ↦ (huniq y).mp hy⟩,
      fun _ y hy hv ↦ (huniq y).mp hy ▸ hdown _ hv⟩⟩

/-- A self-map `f : P → P` is *order stable* if it is both upward and downward stable. -/
def IsOrderStable (f : P → P) : Prop := IsUpwardStable f ∧ IsDownwardStable f

/-- Definitional unfolding of `Order.IsOrderStable`. -/
theorem isOrderStable_def (f : P → P) : IsOrderStable f = (IsUpwardStable f ∧ IsDownwardStable f) :=
  rfl

/-- Characterization of `Order.IsOrderStable`. -/
@[simp, grind =]
theorem isOrderStable_iff {f : P → P} :
    IsOrderStable f ↔ IsUpwardStable f ∧ IsDownwardStable f := Iff.rfl

/-- Every order-stable map is upward stable. -/
theorem IsOrderStable.isUpwardStable {f : P → P} (h : IsOrderStable f) : IsUpwardStable f := h.1

/-- Every order-stable map is downward stable. -/
theorem IsOrderStable.isDownwardStable {f : P → P} (h : IsOrderStable f) : IsDownwardStable f := h.2

/-- Every order-stable map admits a unique fixed point. -/
theorem IsOrderStable.existsUnique_fixedPoint {f : P → P} (h : IsOrderStable f) :
    ∃! x : P, f x = x := h.1.1

/-- Single-witness existential characterization of `Order.IsOrderStable`. -/
theorem isOrderStable_iff_exists {f : P → P} :
    IsOrderStable f ↔
      ∃ x : P, (∀ y : P, f y = y ↔ y = x) ∧
        (∀ v : P, v ≤ f v → v ≤ x) ∧ ∀ v : P, f v ≤ v → x ≤ v := by
  refine ⟨fun ⟨hup, hdown⟩ ↦ ?_, fun ⟨x, huniq, hup', hdown'⟩ ↦
    ⟨isUpwardStable_iff_exists.mpr ⟨x, huniq, hup'⟩,
      isDownwardStable_iff_exists.mpr ⟨x, huniq, hdown'⟩⟩⟩
  obtain ⟨x, huniq, hup'⟩ := isUpwardStable_iff_exists.mp hup
  exact ⟨x, huniq, hup', fun v hv ↦ hdown.2 ((huniq x).mpr rfl) hv⟩

/-- **Topological Global Asymptotic Stability Criterion**: on a Hausdorff order-closed topological
preorder, a monotone self-map whose iterates globally converge to a fixed point is order stable. -/
theorem isOrderStable_of_tendsto_iterate [TopologicalSpace P] [T2Space P] [OrderClosedTopology P]
    {f : P → P} {x : P} (hf : Monotone f) (hx : f x = x)
    (htend : ∀ v : P, Filter.Tendsto (fun n ↦ f^[n] v) Filter.atTop (𝓝 x)) :
    IsOrderStable f := by
  refine isOrderStable_iff_exists.mpr ⟨x, fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hx⟩, ?_, ?_⟩
  · have hconst : (fun n : ℕ ↦ f^[n] y) = fun _ ↦ y :=
      funext fun n ↦ Function.IsFixedPt.iterate hy n
    exact tendsto_nhds_unique (hconst ▸ tendsto_const_nhds) (htend y)
  · exact fun v hv ↦ ge_of_tendsto' (htend v) fun n ↦ Nat.rec le_rfl
      (fun k ih ↦ by simpa only [Function.iterate_succ_apply'] using hv.trans (hf ih)) n
  · exact fun v hv ↦ le_of_tendsto' (htend v) fun n ↦ Nat.rec le_rfl
      (fun k ih ↦ by simpa only [Function.iterate_succ_apply'] using (hf ih).trans hv) n
end OrderStabilityDefs

section OrderStabilityCompleteness

/-- On a chain-complete poset with `⊥`, any monotone self-map with at most one fixed point is order
stable. -/
theorem isOrderStable_of_subsingleton_fixedPoints_of_isChainComplete {P : Type*} [PartialOrder P]
    [OrderBot P] [IsChainComplete P] {f : P → P} (hf : Monotone f)
    (huniq : (Function.fixedPoints f).Subsingleton) : IsOrderStable f := by
  obtain ⟨x, hx_least, hx_pre⟩ := exists_isLeast_fixedPoints_of_isChainComplete hf
  have hx_fix : f x = x := hx_least.1
  refine isOrderStable_iff_exists.mpr ⟨x, fun y ↦ ⟨fun hy ↦ huniq hy hx_fix, fun hy ↦ hy ▸ hx_fix⟩,
    ?_, hx_pre⟩
  intro v hv
  have hm : Set.MapsTo f (Set.Ici v) (Set.Ici v) := fun _ hw ↦ hv.trans (hf hw)
  obtain ⟨y, hy_least, _⟩ := exists_isLeast_fixedPoints_of_isChainComplete
    (P := Set.Ici v) (f := hm.restrict f (Set.Ici v) (Set.Ici v)) (fun _ _ hab ↦ hf hab)
  exact huniq (congrArg Subtype.val hy_least.1) hx_fix ▸ y.property

/-- On an $\omega$-chain-complete poset with `⊥`, any $\omega$-order continuous self-map with at
most one fixed point is order stable. -/
theorem isOrderStable_of_subsingleton_fixedPoints_of_isOmegaContinuous {P : Type*} [PartialOrder P]
    [OrderBot P] [IsOmegaChainComplete P] {f : P → P} (hf : IsOmegaContinuous f)
    (huniq : (Function.fixedPoints f).Subsingleton) : IsOrderStable f := by
  obtain ⟨x, _, hx_least, hx_pre⟩ := exists_isLeast_fixedPoints_of_isOmegaContinuous hf
  have hx_fix : f x = x := hx_least.1
  refine isOrderStable_iff_exists.mpr ⟨x, fun y ↦ ⟨fun hy ↦ huniq hy hx_fix, fun hy ↦ hy ▸ hx_fix⟩,
    ?_, hx_pre⟩
  intro v hv
  obtain ⟨y, hy_mt, hy_fix, _⟩ := exists_fixedPoint_of_le_of_isOmegaContinuous hf hv
  exact huniq hy_fix hx_fix ▸ hy_mt.le 0
end OrderStabilityCompleteness

section OrderStabilityWitnesses

/-- Positive `[Nontrivial]` witness: `x ↦ x / 2` on `ℝ` is order stable. -/
theorem isOrderStable_div_two_real : IsOrderStable (fun x : ℝ ↦ x / 2) :=
  isOrderStable_iff_exists.mpr ⟨0, fun _ ↦ ⟨fun hy ↦ by linarith, fun hy ↦ by linarith⟩,
    fun _ hv ↦ by linarith, fun _ hv ↦ by linarith⟩

/-- Negative `[Nontrivial]` witness: `id : ℝ → ℝ` is not upward stable. -/
theorem not_isUpwardStable_id_real : ¬ IsUpwardStable (id : ℝ → ℝ) := fun ⟨⟨_, _, huniq⟩, _⟩ ↦ by
  linarith [huniq 0 rfl, huniq 1 rfl]

/-- Negative `[Nontrivial]` witness: `id : ℝ → ℝ` is not downward stable. -/
theorem not_isDownwardStable_id_real : ¬ IsDownwardStable (id : ℝ → ℝ) :=
  fun ⟨⟨_, _, huniq⟩, _⟩ ↦ by linarith [huniq 0 rfl, huniq 1 rfl]

/-- Negative `[Nontrivial]` witness: `id : ℝ → ℝ` is not order stable. -/
theorem not_isOrderStable_id_real : ¬ IsOrderStable (id : ℝ → ℝ) :=
  fun h ↦ not_isUpwardStable_id_real h.1

/-- Negative `[Nontrivial]` witness: `x ↦ 2 * x` on `ℝ` has unique fixed point `0` yet is not upward
stable. -/
theorem not_isUpwardStable_two_mul_real : ¬ IsUpwardStable (fun x : ℝ ↦ 2 * x) := fun h ↦ by
  linarith [h.le_of_le_apply (x := 0) (v := 1) (by ring) (by norm_num)]

/-- Negative `[Nontrivial]` witness: `x ↦ 2 * x` on `ℝ` has unique fixed point `0` yet is not
downward stable. -/
theorem not_isDownwardStable_two_mul_real : ¬ IsDownwardStable (fun x : ℝ ↦ 2 * x) := fun h ↦ by
  linarith [h.le_of_apply_le (x := 0) (v := -1) (by ring) (by norm_num)]

/-- Negative `[Nontrivial]` witness: `x ↦ 2 * x` on `ℝ` is not order stable. -/
theorem not_isOrderStable_two_mul_real : ¬ IsOrderStable (fun x : ℝ ↦ 2 * x) :=
  fun h ↦ not_isUpwardStable_two_mul_real h.1
end OrderStabilityWitnesses

end Order
