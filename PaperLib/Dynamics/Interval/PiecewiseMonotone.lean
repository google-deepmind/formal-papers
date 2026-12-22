module

public import PaperLib.Dynamics.IntervalMap.MonotoneBranch
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Subadditive
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Piecewise Monotone Interval Maps, Lap Numbers, Misiurewicz–Szlenk Growth, and Total Variation

Theory of piecewise monotone maps on closed intervals `[a, b]`, finite lap subdivisions, extended
and natural-valued lap numbers, strict alternation lower bounds, strict-lap fiber multiplicity
bounds, Misiurewicz–Szlenk submultiplicativity under composition and iteration, Fekete convergence
of the lap growth rate, total variation identities for piecewise monotone real maps, and the
topologist's sine curve `x ↦ x * sin (1 / x)` as a continuous map with infinite lap number.

## Main declarations

- `Dynamics.IsLapSubdivision`, `Dynamics.isLapSubdivision_def`, `Dynamics.isLapSubdivision_iff`,
  `Dynamics.IsLapSubdivision.isIntervalSubdivision`,
  `Dynamics.IsLapSubdivision.isMonotoneOnSet`
- `Dynamics.IsPiecewiseMonotoneOnIcc`, `Dynamics.isPiecewiseMonotoneOnIcc_def`,
  `Dynamics.isPiecewiseMonotoneOnIcc_iff`
- `Dynamics.eLapNumber`, `Dynamics.eLapNumber_def`, `Dynamics.eLapNumber_le_of_isLapSubdivision`,
  `Dynamics.one_le_eLapNumber`
- `Dynamics.lapNumber`, `Dynamics.lapNumber_def`, `Dynamics.coe_lapNumber_eq_eLapNumber`,
  `Dynamics.lapNumber_le_of_isLapSubdivision`, `Dynamics.eLapNumber_eq_top`,
  `Dynamics.lapNumber_eq_zero_of_not_isPiecewiseMonotoneOnIcc`
- `Dynamics.eLapNumber_lt_top_iff`, `Dynamics.eLapNumber_ne_top_iff`,
  `Dynamics.IsPiecewiseMonotoneOnIcc.le`, `Dynamics.IsPiecewiseMonotoneOnIcc.one_le_lapNumber`,
  `Dynamics.IsPiecewiseMonotoneOnIcc.exists_isLapSubdivision`,
  `Dynamics.not_isPiecewiseMonotoneOnIcc_of_not_le`, `Dynamics.not_isPiecewiseMonotoneOnIcc_of_lt`,
  `Dynamics.eLapNumber_eq_top_of_lt`, `Dynamics.eLapNumber_eq_one_iff`,
  `Dynamics.lapNumber_eq_one_iff`, `Dynamics.eLapNumber_self`, `Dynamics.lapNumber_self`
- `Dynamics.eLapNumber_orderIso_comp`, `Dynamics.eLapNumber_orderIso_dual_comp`,
  `Dynamics.lapNumber_orderIso_comp`, `Dynamics.lapNumber_orderIso_dual_comp`
- `Dynamics.le_of_strictMono_alternating_isLapSubdivision`,
  `Dynamics.le_eLapNumber_of_strictMono_alternating`,
  `Dynamics.le_lapNumber_of_strictMono_alternating`
- `Dynamics.finite_fiber_inter_Icc_of_strict_laps`,
  `Dynamics.ncard_fiber_inter_Icc_le_of_strict_laps`
- `Dynamics.eLapNumber_comp_le`, `Dynamics.IsPiecewiseMonotoneOnIcc.comp`,
  `Dynamics.lapNumber_comp_le`
- `Dynamics.IsPiecewiseMonotoneOnIcc.iterate`, `Dynamics.lapNumber_iterate_add_le`,
  `Dynamics.lapNumber_iterate_le_pow`
- `Dynamics.lapGrowthRate`, `Dynamics.lapGrowthRate_def`, `Dynamics.lapGrowthRate_nonneg`,
  `Dynamics.lapGrowthRate_le_log_lapNumber`, `Dynamics.tendsto_log_lapNumber_div_atTop`
- `Dynamics.eVariationOn_eq_sum_of_isLapSubdivision`,
  `Dynamics.IsLapSubdivision.boundedVariationOn`,
  `Dynamics.IsPiecewiseMonotoneOnIcc.boundedVariationOn`,
  `Dynamics.eVariationOn_le_two_mul_lapNumber`,
  `Dynamics.toReal_eVariationOn_le_two_mul_lapNumber`
- `Dynamics.topologistSineMul`, `Dynamics.topologistSineMul_def`,
  `Dynamics.topologistSineMul_zero`, `Dynamics.topologistSineMul_of_ne_zero`,
  `Dynamics.continuous_topologistSineMul`,
  `Dynamics.not_isPiecewiseMonotoneOnIcc_topologistSineMul`,
  `Dynamics.eLapNumber_topologistSineMul_eq_top`,
  `Dynamics.exists_isLapSubdivision_real`,
  `Dynamics.exists_not_isLapSubdivision_real`,
  `Dynamics.exists_isPiecewiseMonotoneOnIcc_real`,
  `Dynamics.exists_not_isPiecewiseMonotoneOnIcc_real`

## References

* Rohit Kumar, V.V.M.S. Chandramouli, *Renormalization of Symmetric Bimodal Maps with Low
  Smoothness*, arXiv:2011.09125 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Order Set Topology
open scoped ENNReal

/-! ### Lap subdivisions, piecewise monotone maps, and lap numbers -/

section Preorder

variable {α β : Type*} [Preorder α] [Preorder β]

/-- Any map between preorders is monotone on the empty set (`Dynamics.IsMonotoneOnSet`). -/
theorem isMonotoneOnSet_empty (f : α → β) :
    IsMonotoneOnSet f ∅ :=
  isMonotoneOnSet_of_subsingleton f subsingleton_empty

/-- A finite sequence `s : Fin (N + 1) → α` is a lap subdivision of `[a, b]` for `f : α → β` if
`s` is an interval subdivision of `[a, b]` and `f` is monotone or antitone on each closed cell
`[s i.castSucc, s i.succ]`. -/
def IsLapSubdivision {N : ℕ} (f : α → β) (a b : α) (s : Fin (N + 1) → α) : Prop :=
  Order.IsIntervalSubdivision s a b ∧
    ∀ i : Fin N, IsMonotoneOnSet f (Set.Icc (s i.castSucc) (s i.succ))

/-- Definitional expansion of `Dynamics.IsLapSubdivision`. -/
theorem isLapSubdivision_def {N : ℕ} (f : α → β) (a b : α) (s : Fin (N + 1) → α) :
    IsLapSubdivision f a b s = (Order.IsIntervalSubdivision s a b ∧
      ∀ i : Fin N, IsMonotoneOnSet f (Set.Icc (s i.castSucc) (s i.succ))) := rfl

/-- Characterization of `Dynamics.IsLapSubdivision`. -/
@[simp, grind =]
theorem isLapSubdivision_iff {N : ℕ} {f : α → β} {a b : α} {s : Fin (N + 1) → α} :
    IsLapSubdivision f a b s ↔ Order.IsIntervalSubdivision s a b ∧
      ∀ i : Fin N, IsMonotoneOnSet f (Set.Icc (s i.castSucc) (s i.succ)) := Iff.rfl

/-- Underlying interval subdivision of a lap subdivision. -/
theorem IsLapSubdivision.isIntervalSubdivision {N : ℕ} {f : α → β} {a b : α}
    {s : Fin (N + 1) → α} (hs : IsLapSubdivision f a b s) :
    Order.IsIntervalSubdivision s a b := hs.1

/-- On each cell `[s i.castSucc, s i.succ]` of a lap subdivision, `f` is monotone or antitone. -/
theorem IsLapSubdivision.isMonotoneOnSet {N : ℕ} {f : α → β} {a b : α}
    {s : Fin (N + 1) → α} (hs : IsLapSubdivision f a b s) (i : Fin N) :
    IsMonotoneOnSet f (Set.Icc (s i.castSucc) (s i.succ)) := hs.2 i

private lemma isLapSubdivision_init {N : ℕ} {f : α → β} {a b : α} {s : Fin (N + 2) → α}
    (hs : IsLapSubdivision f a b s) :
    IsLapSubdivision f a (s (Fin.last N).castSucc) (fun i : Fin (N + 1) ↦ s i.castSucc) := by
  refine ⟨Order.isIntervalSubdivision_iff.mpr
    ⟨hs.isIntervalSubdivision.monotone.comp (fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h),
      hs.isIntervalSubdivision.apply_zero, rfl⟩, fun i ↦ ?_⟩
  change IsMonotoneOnSet f (Icc (s i.castSucc.castSucc) (s i.succ.castSucc))
  rw [show s i.succ.castSucc = s i.castSucc.succ from congrArg s (Fin.succ_castSucc i).symm]
  exact hs.isMonotoneOnSet i.castSucc

/-- A map `f : α → β` is piecewise monotone on `[a, b]` if `[a, b]` admits a lap subdivision for
`f` with at least `1` cell. -/
def IsPiecewiseMonotoneOnIcc (f : α → β) (a b : α) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ s : Fin (N + 1) → α, IsLapSubdivision f a b s

/-- Definitional expansion of `Dynamics.IsPiecewiseMonotoneOnIcc`. -/
theorem isPiecewiseMonotoneOnIcc_def (f : α → β) (a b : α) :
    IsPiecewiseMonotoneOnIcc f a b =
      (∃ N : ℕ, 1 ≤ N ∧ ∃ s : Fin (N + 1) → α, IsLapSubdivision f a b s) := rfl

/-- Characterization of `Dynamics.IsPiecewiseMonotoneOnIcc`. -/
@[simp, grind =]
theorem isPiecewiseMonotoneOnIcc_iff {f : α → β} {a b : α} :
    IsPiecewiseMonotoneOnIcc f a b ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∃ s : Fin (N + 1) → α, IsLapSubdivision f a b s := Iff.rfl

/-- Extended lap number `eLapNumber f a b ∈ ℕ∞`, defined as the infimum of all `n ≥ 1` for
which `[a, b]` admits an `n`-lap subdivision for `f` (taking value `⊤` when none exists). -/
noncomputable def eLapNumber (f : α → β) (a b : α) : ℕ∞ :=
  sInf {(N : ℕ∞) | ∃ n : ℕ, 1 ≤ n ∧ N = (n : ℕ∞) ∧
    ∃ s : Fin (n + 1) → α, IsLapSubdivision f a b s}

/-- Definitional expansion of `Dynamics.eLapNumber`. -/
theorem eLapNumber_def (f : α → β) (a b : α) :
    eLapNumber f a b = sInf {(N : ℕ∞) | ∃ n : ℕ, 1 ≤ n ∧ N = (n : ℕ∞) ∧
      ∃ s : Fin (n + 1) → α, IsLapSubdivision f a b s} := rfl

/-- Any lap subdivision of `[a, b]` with `1 ≤ N` laps upper-bounds `eLapNumber f a b`. -/
theorem eLapNumber_le_of_isLapSubdivision {N : ℕ} {f : α → β} {a b : α}
    {s : Fin (N + 1) → α} (hN : 1 ≤ N) (hs : IsLapSubdivision f a b s) :
    eLapNumber f a b ≤ (N : ℕ∞) :=
  sInf_le ⟨N, hN, rfl, s, hs⟩

/-- The extended lap number is always at least `1` in `ℕ∞`. -/
theorem one_le_eLapNumber (f : α → β) (a b : α) : 1 ≤ eLapNumber f a b :=
  le_sInf fun _ ⟨_, hn, hN, _⟩ ↦ hN ▸ Nat.cast_le.mpr hn

/-- Natural-valued lap number `lapNumber f a b ∈ ℕ`, equal to `(eLapNumber f a b).toNat` (taking
value `0` by convention when `f` is not piecewise monotone on `[a, b]`). -/
noncomputable def lapNumber (f : α → β) (a b : α) : ℕ :=
  (eLapNumber f a b).toNat

/-- Definitional expansion of `Dynamics.lapNumber`. -/
theorem lapNumber_def (f : α → β) (a b : α) : lapNumber f a b = (eLapNumber f a b).toNat := rfl

/-- Extended lap number `eLapNumber f a b` is strictly less than `⊤` if and only if `f` is
piecewise monotone on `[a, b]`. -/
theorem eLapNumber_lt_top_iff {f : α → β} {a b : α} :
    eLapNumber f a b < ⊤ ↔ IsPiecewiseMonotoneOnIcc f a b := by
  refine ⟨fun hlt ↦ ?_, fun ⟨n, hn, s, hs⟩ ↦
    (eLapNumber_le_of_isLapSubdivision hn hs).trans_lt (ENat.natCast_lt_top n)⟩
  obtain ⟨_, ⟨n, hn, rfl, s, hs⟩, -⟩ := sInf_lt_iff.mp hlt
  exact ⟨n, hn, s, hs⟩

/-- Extended lap number `eLapNumber f a b` is finite (`≠ ⊤`) if and only if `f` is piecewise
monotone on `[a, b]`. -/
theorem eLapNumber_ne_top_iff {f : α → β} {a b : α} :
    eLapNumber f a b ≠ ⊤ ↔ IsPiecewiseMonotoneOnIcc f a b :=
  lt_top_iff_ne_top.symm.trans eLapNumber_lt_top_iff

/-- When `f` is piecewise monotone on `[a, b]`, casting `lapNumber f a b` to `ℕ∞` recovers
`eLapNumber f a b`. -/
theorem coe_lapNumber_eq_eLapNumber {f : α → β} {a b : α} (hf : IsPiecewiseMonotoneOnIcc f a b) :
    (lapNumber f a b : ℕ∞) = eLapNumber f a b :=
  ENat.natCast_toNat (eLapNumber_ne_top_iff.mpr hf)

/-- When `f` is not piecewise monotone on `[a, b]`, `eLapNumber f a b = ⊤`. -/
theorem eLapNumber_eq_top {f : α → β} {a b : α}
    (hf : ¬ IsPiecewiseMonotoneOnIcc f a b) : eLapNumber f a b = ⊤ :=
  not_ne_iff.mp (mt eLapNumber_ne_top_iff.mp hf)

/-- When `f` is not piecewise monotone on `[a, b]`, `lapNumber f a b = 0` by convention. -/
theorem lapNumber_eq_zero_of_not_isPiecewiseMonotoneOnIcc {f : α → β} {a b : α}
    (hf : ¬ IsPiecewiseMonotoneOnIcc f a b) : lapNumber f a b = 0 := by
  rw [lapNumber_def, eLapNumber_eq_top hf, ENat.toNat_top]

/-- If `f` is piecewise monotone on `[a, b]`, then `a ≤ b`. -/
theorem IsPiecewiseMonotoneOnIcc.le {f : α → β} {a b : α} (hf : IsPiecewiseMonotoneOnIcc f a b) :
    a ≤ b :=
  let ⟨_, _, _, hs⟩ := hf; hs.isIntervalSubdivision.le

/-- If `¬ a ≤ b`, then `f` is not piecewise monotone on `[a, b]`. -/
theorem not_isPiecewiseMonotoneOnIcc_of_not_le {f : α → β} {a b : α} (hab : ¬ a ≤ b) :
    ¬ IsPiecewiseMonotoneOnIcc f a b :=
  fun hf ↦ hab hf.le

/-- If `f` is piecewise monotone on `[a, b]`, then `1 ≤ lapNumber f a b`. -/
theorem IsPiecewiseMonotoneOnIcc.one_le_lapNumber {f : α → β} {a b : α}
    (hf : IsPiecewiseMonotoneOnIcc f a b) : 1 ≤ lapNumber f a b := by
  rw [← ENat.natCast_le_natCast, ENat.natCast_one, coe_lapNumber_eq_eLapNumber hf]
  exact one_le_eLapNumber f a b

/-- Every piecewise monotone map on `[a, b]` admits a lap subdivision realizing the minimal lap
count `lapNumber f a b`. -/
theorem IsPiecewiseMonotoneOnIcc.exists_isLapSubdivision {f : α → β} {a b : α}
    (hf : IsPiecewiseMonotoneOnIcc f a b) :
    ∃ s : Fin (lapNumber f a b + 1) → α, IsLapSubdivision f a b s := by
  obtain ⟨N, hN, s₀, hs₀⟩ := hf
  have hmem : eLapNumber f a b ∈ {(M : ℕ∞) | ∃ n : ℕ, 1 ≤ n ∧ M = (n : ℕ∞) ∧
      ∃ s : Fin (n + 1) → α, IsLapSubdivision f a b s} :=
    csInf_mem ⟨(N : ℕ∞), N, hN, rfl, s₀, hs₀⟩
  rw [← coe_lapNumber_eq_eLapNumber ⟨N, hN, s₀, hs₀⟩] at hmem
  obtain ⟨n, _, hcast, s, hs⟩ := hmem
  exact (ENat.natCast_inj.mp hcast) ▸ ⟨s, hs⟩

/-- Any lap subdivision of `[a, b]` with `1 ≤ N` laps satisfies `lapNumber f a b ≤ N`. -/
theorem lapNumber_le_of_isLapSubdivision {N : ℕ} {f : α → β} {a b : α}
    {s : Fin (N + 1) → α} (hN : 1 ≤ N) (hs : IsLapSubdivision f a b s) :
    lapNumber f a b ≤ N :=
  ENat.toNat_le_of_le_natCast (eLapNumber_le_of_isLapSubdivision hN hs)

/-- `eLapNumber f a b = 1` holds if and only if `a ≤ b` and `f` is monotone or antitone on
`[a, b]`. -/
theorem eLapNumber_eq_one_iff {f : α → β} {a b : α} :
    eLapNumber f a b = 1 ↔ a ≤ b ∧ IsMonotoneOnSet f (Set.Icc a b) := by
  constructor
  · intro h1
    have hpm : IsPiecewiseMonotoneOnIcc f a b := eLapNumber_lt_top_iff.mp (h1 ▸ ENat.one_lt_top)
    have hex := hpm.exists_isLapSubdivision
    rw [show lapNumber f a b = 1 by simp [lapNumber_def, h1]] at hex
    obtain ⟨s, hs⟩ := hex
    have hmono := hs.isMonotoneOnSet 0
    rw [show s (0 : Fin 1).castSucc = a from hs.isIntervalSubdivision.apply_zero,
      show s (0 : Fin 1).succ = b from hs.isIntervalSubdivision.apply_last] at hmono
    exact ⟨hpm.le, hmono⟩
  · rintro ⟨hab, hmono⟩
    refine le_antisymm ?_ (one_le_eLapNumber f a b)
    refine eLapNumber_le_of_isLapSubdivision le_rfl
      (s := fun i : Fin 2 ↦ if i = 0 then a else b)
      ⟨Order.isIntervalSubdivision_two_iff.mpr hab, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Fin.ext (by omega)
    simpa using hmono

/-- `lapNumber f a b = 1` holds if and only if `a ≤ b` and `f` is monotone or antitone on
`[a, b]`. -/
theorem lapNumber_eq_one_iff {f : α → β} {a b : α} :
    lapNumber f a b = 1 ↔ a ≤ b ∧ IsMonotoneOnSet f (Set.Icc a b) := by
  rw [lapNumber_def, ENat.toNat_eq_iff one_ne_zero, ENat.natCast_one, eLapNumber_eq_one_iff]

end Preorder

section PartialOrder

variable {α β : Type*} [PartialOrder α] [Preorder β]

/-- In a partial order, if `b < a`, then `f` is not piecewise monotone on `[a, b]`. -/
theorem not_isPiecewiseMonotoneOnIcc_of_lt {f : α → β} {a b : α} (hab : b < a) :
    ¬ IsPiecewiseMonotoneOnIcc f a b :=
  not_isPiecewiseMonotoneOnIcc_of_not_le hab.not_ge

/-- In a partial order, if `b < a`, then `eLapNumber f a b = ⊤`. -/
theorem eLapNumber_eq_top_of_lt {f : α → β} {a b : α} (hab : b < a) :
    eLapNumber f a b = ⊤ :=
  eLapNumber_eq_top (not_isPiecewiseMonotoneOnIcc_of_lt hab)

/-- On a degenerate interval `[a, a]` in a partial order, `eLapNumber f a a = 1`. -/
@[simp]
theorem eLapNumber_self (f : α → β) (a : α) : eLapNumber f a a = 1 :=
  eLapNumber_eq_one_iff.mpr ⟨le_rfl, by simp⟩

/-- On a degenerate interval `[a, a]` in a partial order, `lapNumber f a a = 1`. -/
@[simp]
theorem lapNumber_self (f : α → β) (a : α) : lapNumber f a a = 1 :=
  lapNumber_eq_one_iff.mpr ⟨le_rfl, by simp⟩

end PartialOrder

/-! ### Order isomorphism and dual order isomorphism invariance -/

section OrderIso

variable {α β β' : Type*} [Preorder α] [Preorder β] [Preorder β']

private lemma isMonotoneOnSet_orderIso_comp_iff
    (e : β ≃o β') {f : α → β} {S : Set α} :
    IsMonotoneOnSet (e ∘ f) S ↔ IsMonotoneOnSet f S :=
  or_congr
    ⟨fun h _ hx _ hy hxy ↦ e.le_iff_le.mp (h hx hy hxy),
      fun h _ hx _ hy hxy ↦ e.monotone (h hx hy hxy)⟩
    ⟨fun h _ hx _ hy hxy ↦ e.le_iff_le.mp (h hx hy hxy),
      fun h _ hx _ hy hxy ↦ e.monotone (h hx hy hxy)⟩

private lemma isMonotoneOnSet_orderIso_dual_comp_iff
    (e : β ≃o β'ᵒᵈ) {f : α → β} {S : Set α} :
    IsMonotoneOnSet (OrderDual.ofDual ∘ e ∘ f) S ↔ IsMonotoneOnSet f S :=
  or_comm.trans <| or_congr
    ⟨fun h _ hx _ hy hxy ↦ e.le_iff_le.mp (h hx hy hxy),
      fun h _ hx _ hy hxy ↦ e.monotone (h hx hy hxy)⟩
    ⟨fun h _ hx _ hy hxy ↦ e.le_iff_le.mp (h hx hy hxy),
      fun h _ hx _ hy hxy ↦ e.monotone (h hx hy hxy)⟩

/-- Postcomposing `f` with an order isomorphism `e : β ≃o β'` preserves `eLapNumber`. -/
theorem eLapNumber_orderIso_comp (e : β ≃o β') (f : α → β) (a b : α) :
    eLapNumber (e ∘ f) a b = eLapNumber f a b := by
  simp only [eLapNumber_def, isLapSubdivision_iff, isMonotoneOnSet_orderIso_comp_iff e]

/-- Postcomposing `f` with a dual order isomorphism `e : β ≃o β'ᵒᵈ` preserves `eLapNumber`. -/
theorem eLapNumber_orderIso_dual_comp (e : β ≃o β'ᵒᵈ) (f : α → β) (a b : α) :
    eLapNumber (OrderDual.ofDual ∘ e ∘ f) a b = eLapNumber f a b := by
  simp only [eLapNumber_def, isLapSubdivision_iff, isMonotoneOnSet_orderIso_dual_comp_iff e]

/-- Postcomposing `f` with an order isomorphism `e : β ≃o β'` preserves `lapNumber`. -/
theorem lapNumber_orderIso_comp (e : β ≃o β') (f : α → β) (a b : α) :
    lapNumber (e ∘ f) a b = lapNumber f a b := by
  rw [lapNumber_def, lapNumber_def, eLapNumber_orderIso_comp]

/-- Postcomposing `f` with a dual order isomorphism `e : β ≃o β'ᵒᵈ` preserves `lapNumber`. -/
theorem lapNumber_orderIso_dual_comp (e : β ≃o β'ᵒᵈ) (f : α → β) (a b : α) :
    lapNumber (OrderDual.ofDual ∘ e ∘ f) a b = lapNumber f a b := by
  rw [lapNumber_def, lapNumber_def, eLapNumber_orderIso_dual_comp]

end OrderIso

/-! ### Strict alternation lower bounds and strict-lap fiber multiplicity -/

section AlternationHelpers

private def IsStrictAlternatingChain {α β : Type*} [Preorder β] (f : α → β) {M : ℕ}
    (x : Fin (M + 1) → α) : Prop :=
  ((∀ k : Fin M, Even k.val → f (x k.castSucc) < f (x k.succ)) ∧
    (∀ k : Fin M, Odd k.val → f (x k.succ) < f (x k.castSucc))) ∨
  ((∀ k : Fin M, Even k.val → f (x k.succ) < f (x k.castSucc)) ∧
    (∀ k : Fin M, Odd k.val → f (x k.castSucc) < f (x k.succ)))

private lemma step_alternating_pair {α β : Type*} [Preorder β] {f : α → β} {M : ℕ}
    {x : Fin (M + 1) → α} (halt : IsStrictAlternatingChain f x)
    (k : Fin M) (hk : k.val + 1 < M) :
    (f (x k.castSucc) < f (x k.succ) ∧
      f (x (⟨k.val + 1, hk⟩ : Fin M).succ) < f (x k.succ)) ∨
    (f (x k.succ) < f (x k.castSucc) ∧
      f (x k.succ) < f (x (⟨k.val + 1, hk⟩ : Fin M).succ)) := by
  let k₂ : Fin M := ⟨k.val + 1, hk⟩
  have hmid : x k₂.castSucc = x k.succ := rfl
  rcases Nat.even_or_odd k.val with he | ho
  · rcases halt with ⟨heven, hodd⟩ | ⟨heven, hodd⟩
    · exact Or.inl ⟨heven k he, hmid ▸ hodd k₂ he.add_one⟩
    · exact Or.inr ⟨heven k he, hmid ▸ hodd k₂ he.add_one⟩
  · rcases halt with ⟨heven, hodd⟩ | ⟨heven, hodd⟩
    · exact Or.inr ⟨hodd k ho, hmid ▸ heven k₂ ho.add_one⟩
    · exact Or.inl ⟨hodd k ho, hmid ▸ heven k₂ ho.add_one⟩

end AlternationHelpers

section LinearOrder

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

private lemma not_isMonotoneOnSet_of_strictAlternating_three
    {f : α → β} {S : Set α} {u v w : α}
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (huv : u < v) (hvw : v < w)
    (halt : (f u < f v ∧ f w < f v) ∨ (f v < f u ∧ f v < f w)) :
    ¬ IsMonotoneOnSet f S := by
  rintro (hmono | hanti)
  · exact halt.elim (fun ⟨_, h2⟩ ↦ h2.not_ge (hmono hv hw hvw.le))
      (fun ⟨h1, _⟩ ↦ h1.not_ge (hmono hu hv huv.le))
  · exact halt.elim (fun ⟨h1, _⟩ ↦ h1.not_ge (hanti hu hv huv.le))
      (fun ⟨_, h2⟩ ↦ h2.not_ge (hanti hv hw hvw.le))

private lemma le_of_strictMono_alternating_aux (f : α → β) :
    ∀ (N : ℕ), 1 ≤ N → ∀ {a b : α} {s : Fin (N + 1) → α},
      IsLapSubdivision f a b s →
      ∀ {M : ℕ}, 1 ≤ M → ∀ {x : Fin (M + 1) → α},
        StrictMono x → a ≤ x 0 → x (Fin.last M) ≤ b →
        IsStrictAlternatingChain f x → M ≤ N
  | 0, hN, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, a, b, s, hs, M, _, x, hx_mono, hx0, hxl, halt => by
    by_contra! hgt
    let k0 : Fin M := ⟨0, by omega⟩
    let k1 : Fin M := ⟨1, by omega⟩
    have hmem : ∀ j : Fin (M + 1), x j ∈ Icc (s (0 : Fin 1).castSucc) (s (0 : Fin 1).succ) := by
      intro j
      rw [show s (0 : Fin 1).castSucc = a from hs.isIntervalSubdivision.apply_zero,
        show s (0 : Fin 1).succ = b from hs.isIntervalSubdivision.apply_last]
      exact ⟨hx0.trans (hx_mono.monotone (Fin.zero_le j)),
        (hx_mono.monotone (Fin.le_last j)).trans hxl⟩
    exact not_isMonotoneOnSet_of_strictAlternating_three
      (hmem k0.castSucc) (hmem k0.succ) (hmem k1.succ)
      (hx_mono Fin.castSucc_lt_succ) (hx_mono (by rw [Fin.lt_def]; simp [k0, k1]))
      (step_alternating_pair halt k0 (by omega)) (hs.isMonotoneOnSet 0)
  | N + 2, _, a, b, s, hs, M, _, x, hx_mono, hx0, hxl, halt => by
    let c : α := s (Fin.last (N + 1)).castSucc
    have hs' := isLapSubdivision_init hs
    rcases le_or_gt M 1 with hM1 | hM2
    · omega
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = m + 2 := ⟨M - 2, by omega⟩
      let km2 : Fin (m + 3) := ⟨m, by omega⟩
      let km1 : Fin (m + 3) := ⟨m + 1, by omega⟩
      let km0 : Fin (m + 3) := Fin.last (m + 2)
      rcases le_or_gt (x km1) c with hle1 | hgt1
      · let x' : Fin (m + 2) → α := fun j ↦ x j.castSucc
        have hx'_mono : StrictMono x' :=
          hx_mono.comp (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)
        have hcs : ∀ k : Fin (m + 1), x' k.succ = x k.castSucc.succ :=
          fun k ↦ congrArg x (Fin.succ_castSucc k).symm
        have halt' : IsStrictAlternatingChain f x' :=
          halt.imp (fun ⟨he, ho⟩ ↦ ⟨fun k hk ↦ hcs k ▸ he k.castSucc hk,
              fun k hk ↦ hcs k ▸ ho k.castSucc hk⟩)
            (fun ⟨he, ho⟩ ↦ ⟨fun k hk ↦ hcs k ▸ he k.castSucc hk,
              fun k hk ↦ hcs k ▸ ho k.castSucc hk⟩)
        have hbound := le_of_strictMono_alternating_aux f (N + 1) (by omega)
          hs' (by omega) hx'_mono hx0 hle1 halt'
        omega
      · have hlast_lap : IsMonotoneOnSet f (Icc c b) := by
          have h := hs.isMonotoneOnSet (Fin.last (N + 1))
          rwa [Fin.succ_last, hs.isIntervalSubdivision.apply_last] at h
        have hm1_mem : x km1 ∈ Icc c b :=
          ⟨hgt1.le, (hx_mono.monotone (Fin.le_last km1)).trans hxl⟩
        have hm1_lt_m0 : x km1 < x km0 := hx_mono (by rw [Fin.lt_def]; simp [km1, km0])
        have hm0_mem : x km0 ∈ Icc c b := ⟨hgt1.le.trans hm1_lt_m0.le, hxl⟩
        have hc_mem : c ∈ Icc c b :=
          ⟨le_rfl, (hs.isIntervalSubdivision.mem_Icc (Fin.last (N + 1)).castSucc).2⟩
        have hkm2_lt_c : x km2 < c := by
          by_contra! hge
          have hm2_mem : x km2 ∈ Icc c b := ⟨hge, (hx_mono.monotone (Fin.le_last km2)).trans hxl⟩
          exact not_isMonotoneOnSet_of_strictAlternating_three hm2_mem hm1_mem hm0_mem
            (hx_mono (by rw [Fin.lt_def]; simp [km2, km1])) hm1_lt_m0
            (step_alternating_pair halt ⟨m, by omega⟩ (Nat.lt_succ_self (m + 1))) hlast_lap
        let x' : Fin (m + 2) → α := fun j ↦
          if j = Fin.last (m + 1) then c else x j.castSucc
        have hx'0 : a ≤ x' 0 := by
          simp [x', show (0 : Fin (m + 2)) ≠ Fin.last (m + 1) from Fin.ext_iff.not.mpr (by simp),
            hx0]
        have hx'_mono : StrictMono x' := by
          intro i j hij
          by_cases hjl : j = Fin.last (m + 1)
          · have hil : i ≠ Fin.last (m + 1) := hjl ▸ hij.ne
            simp only [x', hil, hjl, ↓reduceIte]
            have hi_le : i.castSucc ≤ km2 := by
              rw [Fin.le_iff_val_le_val]; simp only [Fin.val_castSucc, km2]
              have := i.isLt
              have : i.val ≠ m + 1 := fun h ↦ hil (Fin.ext h)
              omega
            exact (hx_mono.monotone hi_le).trans_lt hkm2_lt_c
          · have hil : i ≠ Fin.last (m + 1) := fun h ↦ (Fin.le_last j).not_gt (h ▸ hij)
            simp only [x', hil, hjl, ↓reduceIte]
            exact hx_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
        have hstep_lt : ∀ k : Fin (m + 1), k.val < m →
            x' k.castSucc = x k.castSucc.castSucc ∧ x' k.succ = x k.castSucc.succ := by
          intro k hk
          have h2 : k.succ ≠ Fin.last (m + 1) := fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv; omega
          refine ⟨by simp [x', Fin.castSucc_ne_last k], ?_⟩
          dsimp only [x']
          rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
          exact congrArg x (Fin.succ_castSucc k).symm
        have hstep_m : x' (Fin.last m).castSucc = x km2 ∧ x' (Fin.last m).succ = c :=
          ⟨by simp [x', Fin.castSucc_ne_last, km2]; rfl, by simp [x', Fin.succ_last]⟩
        have h_up : f (x km2) < f (x km1) → f (x km0) < f (x km1) → f (x km2) < f c :=
          fun h1 h2 ↦ hlast_lap.elim
            (fun hm ↦ (h2.not_ge (hm hm1_mem hm0_mem hm1_lt_m0.le)).elim)
            (fun ha ↦ h1.trans_le (ha hc_mem hm1_mem hgt1.le))
        have h_dn : f (x km1) < f (x km2) → f (x km1) < f (x km0) → f c < f (x km2) :=
          fun h1 h2 ↦ hlast_lap.elim
            (fun hm ↦ (hm hc_mem hm1_mem hgt1.le).trans_lt h1)
            (fun ha ↦ (h2.not_ge (ha hm1_mem hm0_mem hm1_lt_m0.le)).elim)
        have hbranch : ∀ {P : ℕ → Prop} {Q : α → α → Prop},
            (∀ k : Fin (m + 2), P k.val → Q (x k.castSucc) (x k.succ)) →
            (P m → Q (x km2) c) → ∀ k : Fin (m + 1), P k.val → Q (x' k.castSucc) (x' k.succ) :=
          fun hgen hlast k hk ↦ (lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt)).elim
            (fun hlt ↦ (hstep_lt k hlt).1.symm ▸ (hstep_lt k hlt).2.symm ▸ hgen k.castSucc hk)
            (fun heq ↦ by
              rw [show k = Fin.last m from Fin.ext heq, hstep_m.1, hstep_m.2]
              exact hlast (heq ▸ hk))
        have halt' : IsStrictAlternatingChain f x' :=
          halt.imp
            (fun ⟨he, ho⟩ ↦
              ⟨hbranch (Q := fun u v ↦ f u < f v) he
                 fun hm ↦ h_up (he ⟨m, by omega⟩ hm) (ho ⟨m + 1, by omega⟩ hm.add_one),
               hbranch (Q := fun u v ↦ f v < f u) ho
                 fun hm ↦ h_dn (ho ⟨m, by omega⟩ hm) (he ⟨m + 1, by omega⟩ hm.add_one)⟩)
            (fun ⟨he, ho⟩ ↦
              ⟨hbranch (Q := fun u v ↦ f v < f u) he
                 fun hm ↦ h_dn (he ⟨m, by omega⟩ hm) (ho ⟨m + 1, by omega⟩ hm.add_one),
               hbranch (Q := fun u v ↦ f u < f v) ho
                 fun hm ↦ h_up (ho ⟨m, by omega⟩ hm) (he ⟨m + 1, by omega⟩ hm.add_one)⟩)
        have hx'l : x' (Fin.last (m + 1)) ≤ c := by simp [x']
        have hbound := le_of_strictMono_alternating_aux f (N + 1) (by omega)
          hs' (by omega) hx'_mono hx'0 hx'l halt'
        omega

/-- Alternation lower bound for lap subdivisions: if `x : Fin (M + 1) → α` (`M ≥ 1`) is
strictly increasing in `[a, b]` and strictly alternating under `f`, then every lap subdivision of
`[a, b]` for `f` with `N ≥ 1` laps satisfies `M ≤ N`. -/
theorem le_of_strictMono_alternating_isLapSubdivision {M N : ℕ} {f : α → β} {a b : α}
    {x : Fin (M + 1) → α} {s : Fin (N + 1) → α}
    (hM : 1 ≤ M) (hx : StrictMono x) (hx0 : a ≤ x 0) (hxl : x (Fin.last M) ≤ b)
    (halt : ((∀ k : Fin M, Even k.val → f (x k.castSucc) < f (x k.succ)) ∧
        (∀ k : Fin M, Odd k.val → f (x k.succ) < f (x k.castSucc))) ∨
      ((∀ k : Fin M, Even k.val → f (x k.succ) < f (x k.castSucc)) ∧
        (∀ k : Fin M, Odd k.val → f (x k.castSucc) < f (x k.succ))))
    (hN : 1 ≤ N) (hs : IsLapSubdivision f a b s) :
    M ≤ N :=
  le_of_strictMono_alternating_aux f N hN hs hM hx hx0 hxl halt

/-- Alternation lower bound for `eLapNumber`: a strictly increasing chain `x : Fin (M + 1) → α`
(`M ≥ 1`) in `[a, b]` on which `f` strictly alternates forces `(M : ℕ∞) ≤ eLapNumber f a b`. -/
theorem le_eLapNumber_of_strictMono_alternating {M : ℕ} {f : α → β} {a b : α}
    {x : Fin (M + 1) → α}
    (hM : 1 ≤ M) (hx : StrictMono x) (hx0 : a ≤ x 0) (hxl : x (Fin.last M) ≤ b)
    (halt : ((∀ k : Fin M, Even k.val → f (x k.castSucc) < f (x k.succ)) ∧
        (∀ k : Fin M, Odd k.val → f (x k.succ) < f (x k.castSucc))) ∨
      ((∀ k : Fin M, Even k.val → f (x k.succ) < f (x k.castSucc)) ∧
        (∀ k : Fin M, Odd k.val → f (x k.castSucc) < f (x k.succ)))) :
    (M : ℕ∞) ≤ eLapNumber f a b :=
  le_sInf fun _ ⟨_, hN, hcast, _, hs⟩ ↦
    hcast ▸ Nat.cast_le.mpr (le_of_strictMono_alternating_isLapSubdivision hM hx hx0 hxl halt hN hs)

/-- Alternation lower bound for `lapNumber`: when `f` is piecewise monotone on `[a, b]`, a
strictly increasing chain `x : Fin (M + 1) → α` (`M ≥ 1`) in `[a, b]` on which `f` strictly
alternates forces `M ≤ lapNumber f a b`. -/
theorem le_lapNumber_of_strictMono_alternating {M : ℕ} {f : α → β} {a b : α}
    {x : Fin (M + 1) → α} (hf : IsPiecewiseMonotoneOnIcc f a b)
    (hM : 1 ≤ M) (hx : StrictMono x) (hx0 : a ≤ x 0) (hxl : x (Fin.last M) ≤ b)
    (halt : ((∀ k : Fin M, Even k.val → f (x k.castSucc) < f (x k.succ)) ∧
        (∀ k : Fin M, Odd k.val → f (x k.succ) < f (x k.castSucc))) ∨
      ((∀ k : Fin M, Even k.val → f (x k.succ) < f (x k.castSucc)) ∧
        (∀ k : Fin M, Odd k.val → f (x k.castSucc) < f (x k.succ)))) :
    M ≤ lapNumber f a b := by
  rw [← ENat.natCast_le_natCast, coe_lapNumber_eq_eLapNumber hf]
  exact le_eLapNumber_of_strictMono_alternating hM hx hx0 hxl halt

private lemma subsingleton_cell_fiber_of_strict_lap {f : α → β} {S : Set α}
    (hf : StrictMonoOn f S ∨ StrictAntiOn f S) (y : β) :
    (S ∩ f ⁻¹' {y}).Subsingleton :=
  fun _ hx₁ _ hx₂ ↦
    (hf.elim StrictMonoOn.injOn StrictAntiOn.injOn) hx₁.1 hx₂.1 (hx₁.2.trans hx₂.2.symm)

/-- Strict-lap fiber finiteness: if `[a, b]` is subdivided into `N ≥ 1` cells on each of which `f`
is strictly monotone or strictly antitone, then every fiber `[a, b] ∩ f ⁻¹' {y}` is finite. -/
theorem finite_fiber_inter_Icc_of_strict_laps {N : ℕ} {f : α → β} {a b : α}
    {s : Fin (N + 1) → α} (hN : 1 ≤ N) (hs : Order.IsIntervalSubdivision s a b)
    (hstrict : ∀ i : Fin N, StrictMonoOn f (Set.Icc (s i.castSucc) (s i.succ)) ∨
      StrictAntiOn f (Set.Icc (s i.castSucc) (s i.succ))) (y : β) :
    (Set.Icc a b ∩ f ⁻¹' {y}).Finite := by
  rw [← hs.iUnion_Icc_castSucc_succ hN, iUnion_inter]
  exact finite_iUnion fun i ↦ (subsingleton_cell_fiber_of_strict_lap (hstrict i) y).finite

/-- Strict-lap fiber multiplicity bound: if `[a, b]` is subdivided into `N ≥ 1` cells on each of
which `f` is strictly monotone or strictly antitone, then every fiber `[a, b] ∩ f ⁻¹' {y}` has
cardinality at most `N`. -/
theorem ncard_fiber_inter_Icc_le_of_strict_laps {N : ℕ} {f : α → β} {a b : α}
    {s : Fin (N + 1) → α} (hN : 1 ≤ N) (hs : Order.IsIntervalSubdivision s a b)
    (hstrict : ∀ i : Fin N, StrictMonoOn f (Set.Icc (s i.castSucc) (s i.succ)) ∨
      StrictAntiOn f (Set.Icc (s i.castSucc) (s i.succ))) (y : β) :
    Set.ncard (Set.Icc a b ∩ f ⁻¹' {y}) ≤ N := by
  rw [← hs.iUnion_Icc_castSucc_succ hN, iUnion_inter]
  refine (Set.ncard_iUnion_le_of_fintype _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (by simp : (∑ _i : Fin N, 1) ≤ N))
  have hsub := subsingleton_cell_fiber_of_strict_lap (hstrict i) y
  exact (Set.ncard_le_one hsub.finite).mpr fun x₁ hx₁ x₂ hx₂ ↦ hsub hx₁ hx₂

end LinearOrder

/-! ### Misiurewicz–Szlenk composition submultiplicativity and Fekete lap growth rate -/

section Submultiplicativity

private lemma exists_lapSubdivision_append {α β : Type*} [Preorder α] [Preorder β]
    {a b c : α} {M N : ℕ} {f : α → β}
    {s₁ : Fin (M + 1) → α} (hs₁ : IsLapSubdivision f a b s₁)
    {s₂ : Fin (N + 1) → α} (hs₂ : IsLapSubdivision f b c s₂) :
    ∃ r : Fin (M + N + 1) → α, IsLapSubdivision f a c r := by
  let r : Fin (M + N + 1) → α := fun k ↦
    if hk : k.val ≤ M then s₁ ⟨k.val, Nat.lt_succ_of_le hk⟩ else s₂ ⟨k.val - M, by omega⟩
  have hr_left : ∀ i : Fin (M + 1), r ⟨i.val, by omega⟩ = s₁ i :=
    fun i ↦ by simp [r, Nat.le_of_lt_succ i.isLt]
  have hr_right : ∀ j : Fin (N + 1), r ⟨M + j.val, by omega⟩ = s₂ j := fun j ↦ by
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · have hfin : (⟨M + j.val, by omega⟩ : Fin (M + N + 1)) = ⟨(Fin.last M).val, by omega⟩ :=
        Fin.ext (by simp [hj0])
      rw [hfin, hr_left (Fin.last M), show j = 0 from Fin.ext hj0]
      exact hs₁.isIntervalSubdivision.apply_last.trans hs₂.isIntervalSubdivision.apply_zero.symm
    · have hnot : ¬ (M + j.val ≤ M) := by omega
      simp only [r, hnot, ↓reduceDIte]
      exact congrArg s₂ (Fin.ext (Nat.add_sub_cancel_left M j.val))
  have hrlast : r (Fin.last (M + N)) = c := by
    rw [show (Fin.last (M + N) : Fin (M + N + 1)) = ⟨M + (Fin.last N).val, by omega⟩ from
      Fin.ext (by simp)]
    exact (hr_right (Fin.last N)).trans hs₂.isIntervalSubdivision.apply_last
  have hr_mono : Monotone r := by
    intro x y hxy
    rw [Fin.le_iff_val_le_val] at hxy
    by_cases hx : x.val ≤ M
    · by_cases hy : y.val ≤ M
      · simp only [r, hx, hy, ↓reduceDIte]
        exact hs₁.isIntervalSubdivision.monotone (Fin.le_iff_val_le_val.mpr hxy)
      · simp only [r, hx, hy, ↓reduceDIte]
        have h1 : s₁ ⟨x.val, Nat.lt_succ_of_le hx⟩ ≤ b :=
          hs₁.isIntervalSubdivision.apply_last ▸
            hs₁.isIntervalSubdivision.monotone (Fin.le_last _)
        have h2 : b ≤ s₂ ⟨y.val - M, by omega⟩ :=
          hs₂.isIntervalSubdivision.apply_zero ▸
            hs₂.isIntervalSubdivision.monotone (Fin.zero_le _)
        exact h1.trans h2
    · have hy : ¬ y.val ≤ M := by omega
      simp only [r, hx, hy, ↓reduceDIte]
      exact hs₂.isIntervalSubdivision.monotone
        (Fin.le_iff_val_le_val.mpr (Nat.sub_le_sub_right hxy M))
  refine ⟨r, ⟨Order.isIntervalSubdivision_iff.mpr
    ⟨hr_mono, (hr_left 0).trans hs₁.isIntervalSubdivision.apply_zero, hrlast⟩, fun k ↦ ?_⟩⟩
  by_cases hk : k.val < M
  · let i : Fin M := ⟨k.val, hk⟩
    rw [show r k.castSucc = s₁ i.castSucc from hr_left i.castSucc,
      show r k.succ = s₁ i.succ from hr_left i.succ]
    exact hs₁.isMonotoneOnSet i
  · let j : Fin N := ⟨k.val - M, by omega⟩
    rw [show k.castSucc = ⟨M + j.castSucc.val, by omega⟩ from Fin.ext (by simp [j]; omega),
      show k.succ = ⟨M + j.succ.val, by omega⟩ from Fin.ext (by simp [j]; omega),
      hr_right j.castSucc, hr_right j.succ]
    exact hs₂.isMonotoneOnSet j

section CompGeneral

variable {α β γ : Type*}
  [ConditionallyCompleteLinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]
  [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
  [Preorder γ]

private lemma exists_lapSubdivision_comp_of_monotoneOn
    {u v : α} {c d : β} {N : ℕ} (huv : u ≤ v) (hN : 1 ≤ N)
    {f : α → β} (hf_cont : ContinuousOn f (Icc u v)) (hf_mono : MonotoneOn f (Icc u v))
    (hmaps : MapsTo f (Icc u v) (Icc c d))
    {g : β → γ} {t : Fin (N + 1) → β} (ht : IsLapSubdivision g c d t) :
    ∃ w : Fin (N + 1) → α, IsLapSubdivision (g ∘ f) u v w := by
  let S : β → Set α := fun y ↦ {u} ∪ {x ∈ Icc u v | f x ≤ y}
  have hS_ne : ∀ y, (S y).Nonempty := fun _ ↦ ⟨u, Or.inl rfl⟩
  have hS_bdd : ∀ y, BddAbove (S y) :=
    fun _ ↦ ⟨v, by rintro x (rfl | ⟨hx, -⟩); exacts [huv, hx.2]⟩
  have hS_closed : ∀ y, IsClosed (S y) := fun y ↦ isClosed_singleton.union
    (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  let w : Fin (N + 1) → α := fun j ↦
    if j = 0 then u else if j = Fin.last N then v else sSup (S (t j))
  have hw0 : w 0 = u := by simp [w]
  have hwlast : w (Fin.last N) = v := by
    simp [w, show (Fin.last N : Fin (N + 1)) ≠ 0 from Fin.ext_iff.not.mpr (by simp; omega)]
  have hw_bounds : ∀ j : Fin (N + 1), u ≤ w j ∧ w j ≤ v := fun j ↦ by
    dsimp only [w]
    split_ifs
    · exact ⟨le_rfl, huv⟩
    · exact ⟨huv, le_rfl⟩
    · exact ⟨le_csSup (hS_bdd (t j)) (Or.inl rfl), csSup_le (hS_ne (t j)) (by
        rintro x (rfl | ⟨hx, -⟩); exacts [huv, hx.2])⟩
  have hw_mono : Monotone w := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_cases hi0 : i = 0
      · exact hi0 ▸ hw0.symm ▸ (hw_bounds j).1
      · by_cases hjl : j = Fin.last N
        · exact hjl ▸ hwlast.symm ▸ (hw_bounds i).2
        · have hil : i ≠ Fin.last N := fun h ↦
            Nat.not_lt.mpr (Nat.le_of_lt_succ j.isLt) (Fin.lt_def.mp (h ▸ hlt))
          have hj0 : j ≠ 0 := fun h ↦ (Fin.not_lt_zero i (h ▸ hlt)).elim
          simp only [w, hi0, hil, hj0, hjl, ↓reduceIte]
          refine csSup_le_csSup (hS_bdd (t j)) (hS_ne (t i)) ?_
          rintro x (rfl | ⟨hx, hfx⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hfx.trans (ht.isIntervalSubdivision.monotone hij)⟩
  refine ⟨w, ⟨Order.isIntervalSubdivision_iff.mpr ⟨hw_mono, hw0, hwlast⟩, fun j ↦ ?_⟩⟩
  rcases eq_or_lt_of_le (hw_mono (Fin.castSucc_le_succ j)) with heq | hlt
  · rw [heq, Icc_self]
    exact isMonotoneOnSet_singleton (g ∘ f) (w j.succ)
  · have hw_sub : Icc (w j.castSucc) (w j.succ) ⊆ Icc u v :=
      Icc_subset_Icc (hw_bounds j.castSucc).1 (hw_bounds j.succ).2
    have hmaps_j : MapsTo f (Icc (w j.castSucc) (w j.succ)) (Icc (t j.castSucc) (t j.succ)) := by
      refine fun x hx ↦ ⟨?_, ?_⟩
      · by_cases hj0 : j.castSucc = 0
        · exact hj0 ▸ ht.isIntervalSubdivision.apply_zero.symm ▸ (hmaps (hw_sub hx)).1
        · have hwj_eq : w j.castSucc = sSup (S (t j.castSucc)) := by
            simp [w, hj0, Fin.castSucc_ne_last j]
          have hwj_lt_v : w j.castSucc < v := hlt.trans_le (hw_bounds j.succ).2
          have hsub_cl : Ioc (w j.castSucc) v ⊆ Icc u v ∩ f ⁻¹' Ici (t j.castSucc) := by
            refine fun z hz ↦ ⟨⟨(hw_bounds j.castSucc).1.trans hz.1.le, hz.2⟩, ?_⟩
            change t j.castSucc ≤ f z
            by_contra! hfz
            exact hz.1.not_ge (hwj_eq ▸ le_csSup (hS_bdd _)
              (Or.inr ⟨⟨(hw_bounds j.castSucc).1.trans hz.1.le, hz.2⟩, hfz.le⟩))
          have hmem_cl : w j.castSucc ∈ closure (Ioc (w j.castSucc) v) := by
            rw [closure_Ioc hwj_lt_v.ne]; exact ⟨le_rfl, hwj_lt_v.le⟩
          have hfw : t j.castSucc ≤ f (w j.castSucc) :=
            (closure_minimal hsub_cl
              (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) hmem_cl).2
          exact hfw.trans (hf_mono (hw_sub ⟨le_rfl, hlt.le⟩) (hw_sub hx) hx.1)
      · by_cases hjl : j.succ = Fin.last N
        · exact hjl ▸ ht.isIntervalSubdivision.apply_last.symm ▸ (hmaps (hw_sub hx)).2
        · have hws_mem : w j.succ ∈ S (t j.succ) := by
            rw [show w j.succ = sSup (S (t j.succ)) by simp [w, Fin.succ_ne_zero j, hjl]]
            exact (hS_closed (t j.succ)).csSup_mem (hS_ne _) (hS_bdd _)
          rcases hws_mem with hu_eq | ⟨_, hfw⟩
          · exact (((hw_bounds j.castSucc).1.trans_lt hlt).ne' hu_eq).elim
          · exact (hf_mono (hw_sub hx) (hw_sub ⟨hlt.le, le_rfl⟩) hx.2).trans hfw
    have hf_mono_j : MonotoneOn f (Icc (w j.castSucc) (w j.succ)) := hf_mono.mono hw_sub
    exact (ht.isMonotoneOnSet j).imp
      (fun hg x hx y hy hxy ↦ hg (hmaps_j hx) (hmaps_j hy) (hf_mono_j hx hy hxy))
      (fun hg x hx y hy hxy ↦ hg (hmaps_j hx) (hmaps_j hy) (hf_mono_j hx hy hxy))

private lemma exists_lapSubdivision_comp_of_antitoneOn
    {u v : α} {c d : β} {N : ℕ} (huv : u ≤ v) (hN : 1 ≤ N)
    {f : α → β} (hf_cont : ContinuousOn f (Icc u v)) (hf_anti : AntitoneOn f (Icc u v))
    (hmaps : MapsTo f (Icc u v) (Icc c d))
    {g : β → γ} {t : Fin (N + 1) → β} (ht : IsLapSubdivision g c d t) :
    ∃ w : Fin (N + 1) → α, IsLapSubdivision (g ∘ f) u v w := by
  let t' : Fin (N + 1) → βᵒᵈ := fun j ↦ OrderDual.toDual (t j.rev)
  have ht' : IsLapSubdivision (g ∘ OrderDual.ofDual)
      (OrderDual.toDual d) (OrderDual.toDual c) t' := by
    refine ⟨Order.isIntervalSubdivision_iff.mpr
      ⟨fun _ _ hij ↦ ht.isIntervalSubdivision.monotone (Fin.rev_le_rev.mpr hij),
        by simp [t', ht.isIntervalSubdivision.apply_last],
        by simp [t', ht.isIntervalSubdivision.apply_zero]⟩, fun j ↦ ?_⟩
    have hIcc : Icc (t' j.castSucc) (t' j.succ) =
        OrderDual.ofDual ⁻¹' Icc (t j.rev.castSucc) (t j.rev.succ) := by
      ext y; simp only [t', mem_Icc, mem_preimage, OrderDual.toDual_le, OrderDual.le_toDual]
      rw [← Fin.rev_castSucc, ← Fin.rev_succ, and_comm]
    rw [hIcc]
    exact (ht.isMonotoneOnSet j.rev).elim
      (fun hg ↦ Or.inr fun _ hx _ hy hxy ↦ hg hy hx hxy)
      (fun hg ↦ Or.inl fun _ hx _ hy hxy ↦ hg hy hx hxy)
  exact exists_lapSubdivision_comp_of_monotoneOn huv hN (f := OrderDual.toDual ∘ f) hf_cont
    (fun _ hx _ hy hxy ↦ hf_anti hx hy hxy) (fun _ hx ↦ ⟨(hmaps hx).2, (hmaps hx).1⟩) ht'

private lemma exists_lapSubdivision_comp {M N : ℕ} {a b : α} {c d : β}
    {f : α → β} {g : β → γ} {s : Fin (M + 1) → α} {t : Fin (N + 1) → β}
    (hN : 1 ≤ N) (hf_cont : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc c d))
    (hs : IsLapSubdivision f a b s) (ht : IsLapSubdivision g c d t) :
    ∃ r : Fin (N * M + 1) → α, IsLapSubdivision (g ∘ f) a b r := by
  induction M generalizing b with
  | zero =>
    have hab : a = b :=
      hs.isIntervalSubdivision.apply_zero.symm.trans hs.isIntervalSubdivision.apply_last
    subst hab
    exact Nat.mul_zero N ▸ ⟨fun _ ↦ a,
      ⟨Order.isIntervalSubdivision_iff.mpr ⟨monotone_const, rfl, rfl⟩, fun i ↦ Fin.elim0 i⟩⟩
  | succ M ih =>
    let u : α := s (Fin.last M).castSucc
    have hs' := isLapSubdivision_init hs
    have hau : a ≤ u := hs'.isIntervalSubdivision.le
    have hub : u ≤ b :=
      hs.isIntervalSubdivision.apply_last ▸ hs.isIntervalSubdivision.apply_castSucc_le_succ _
    obtain ⟨r₁, hr₁⟩ := ih (hf_cont.mono (Icc_subset_Icc_right hub))
      (hmaps.mono_left (Icc_subset_Icc_right hub)) hs'
    have hlast_lap : IsMonotoneOnSet f (Icc u b) := by
      have h := hs.isMonotoneOnSet (Fin.last M)
      rwa [Fin.succ_last, hs.isIntervalSubdivision.apply_last] at h
    obtain ⟨r₂, hr₂⟩ : ∃ r₂ : Fin (N + 1) → α, IsLapSubdivision (g ∘ f) u b r₂ :=
      hlast_lap.elim
        (fun hm ↦ exists_lapSubdivision_comp_of_monotoneOn hub hN
          (hf_cont.mono (Icc_subset_Icc_left hau)) hm
          (hmaps.mono_left (Icc_subset_Icc_left hau)) ht)
        (fun ha ↦ exists_lapSubdivision_comp_of_antitoneOn hub hN
          (hf_cont.mono (Icc_subset_Icc_left hau)) ha
          (hmaps.mono_left (Icc_subset_Icc_left hau)) ht)
    obtain ⟨r, hr⟩ := exists_lapSubdivision_append hr₁ hr₂
    exact (Nat.mul_succ N M).symm ▸ ⟨r, hr⟩

/-- Misiurewicz–Szlenk composition submultiplicativity in `ℕ∞`: if `f : α → β` is continuous
on `[a, b]` and maps `[a, b]` into `[c, d]`, then for any `g : β → γ`,
`eLapNumber (g ∘ f) a b ≤ eLapNumber g c d * eLapNumber f a b`. -/
theorem eLapNumber_comp_le {a b : α} {c d : β} {f : α → β} (g : β → γ)
    (hf : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc c d)) :
    eLapNumber (g ∘ f) a b ≤ eLapNumber g c d * eLapNumber f a b := by
  have h1f : eLapNumber f a b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_one : (0 : ℕ∞) < 1) (one_le_eLapNumber f a b))
  have h1g : eLapNumber g c d ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_one : (0 : ℕ∞) < 1) (one_le_eLapNumber g c d))
  by_cases hg_top : eLapNumber g c d = ⊤
  · rw [hg_top, ENat.top_mul h1f]; exact le_top
  · by_cases hf_top : eLapNumber f a b = ⊤
    · rw [hf_top, ENat.mul_top h1g]; exact le_top
    · have hg_pm : IsPiecewiseMonotoneOnIcc g c d := eLapNumber_ne_top_iff.mp hg_top
      have hf_pm : IsPiecewiseMonotoneOnIcc f a b := eLapNumber_ne_top_iff.mp hf_top
      obtain ⟨s, hs⟩ := hf_pm.exists_isLapSubdivision
      obtain ⟨t, ht⟩ := hg_pm.exists_isLapSubdivision
      obtain ⟨r, hr⟩ := exists_lapSubdivision_comp hg_pm.one_le_lapNumber hf hmaps hs ht
      calc
        eLapNumber (g ∘ f) a b ≤ ((lapNumber g c d * lapNumber f a b : ℕ) : ℕ∞) :=
          eLapNumber_le_of_isLapSubdivision
            (Nat.mul_pos hg_pm.one_le_lapNumber hf_pm.one_le_lapNumber) hr
        _ = eLapNumber g c d * eLapNumber f a b := by
          rw [Nat.cast_mul, coe_lapNumber_eq_eLapNumber hg_pm, coe_lapNumber_eq_eLapNumber hf_pm]

/-- Composition closure of piecewise monotone maps: if `f` is continuous and piecewise monotone on
`[a, b]` with `f([a, b]) ⊆ [c, d]`, and `g` is piecewise monotone on `[c, d]`, then `g ∘ f` is
piecewise monotone on `[a, b]`. -/
theorem IsPiecewiseMonotoneOnIcc.comp {a b : α} {c d : β} {f : α → β} {g : β → γ}
    (hg : IsPiecewiseMonotoneOnIcc g c d) (hf_pm : IsPiecewiseMonotoneOnIcc f a b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc c d)) :
    IsPiecewiseMonotoneOnIcc (g ∘ f) a b := by
  rw [← eLapNumber_lt_top_iff]
  refine (eLapNumber_comp_le g hf_cont hmaps).trans_lt ?_
  rw [← coe_lapNumber_eq_eLapNumber hg, ← coe_lapNumber_eq_eLapNumber hf_pm, ← Nat.cast_mul]
  exact ENat.natCast_lt_top _

/-- Misiurewicz–Szlenk composition submultiplicativity for `lapNumber`: if `f` is continuous and
piecewise monotone on `[a, b]` with `f([a, b]) ⊆ [c, d]`, and `g` is piecewise monotone on
`[c, d]`, then `lapNumber (g ∘ f) a b ≤ lapNumber g c d * lapNumber f a b`. -/
theorem lapNumber_comp_le {a b : α} {c d : β} {f : α → β} {g : β → γ}
    (hg : IsPiecewiseMonotoneOnIcc g c d) (hf_pm : IsPiecewiseMonotoneOnIcc f a b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc c d)) :
    lapNumber (g ∘ f) a b ≤ lapNumber g c d * lapNumber f a b := by
  have hle := eLapNumber_comp_le g hf_cont hmaps
  rw [← coe_lapNumber_eq_eLapNumber hg, ← coe_lapNumber_eq_eLapNumber hf_pm,
    ← Nat.cast_mul] at hle
  exact ENat.toNat_le_of_le_natCast hle

end CompGeneral

section GrowthRateDef

/-- Exponential lap growth rate `h_lap(f; [a, b]) = inf_{n ≥ 1} (log ℓ(f^[n]; [a, b])) / n` of a
self-map `f : α → α` on `[a, b]`. -/
noncomputable def lapGrowthRate {α : Type*} [Preorder α] (f : α → α) (a b : α) : ℝ :=
  sInf ((fun n : ℕ ↦ Real.log (lapNumber (f^[n]) a b : ℝ) / (n : ℝ)) '' Set.Ici 1)

/-- Definitional expansion of `Dynamics.lapGrowthRate`. -/
theorem lapGrowthRate_def {α : Type*} [Preorder α] (f : α → α) (a b : α) :
    lapGrowthRate f a b =
      sInf ((fun n : ℕ ↦ Real.log (lapNumber (f^[n]) a b : ℝ) / (n : ℝ)) '' Set.Ici 1) := rfl

private lemma continuousOn_iterate_Icc {α : Type*} [Preorder α] [TopologicalSpace α]
    {f : α → α} {a b : α}
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    ∀ n : ℕ, ContinuousOn (f^[n]) (Icc a b) ∧ MapsTo (f^[n]) (Icc a b) (Icc a b)
  | 0 => ⟨continuousOn_id, mapsTo_id _⟩
  | n + 1 => by
    obtain ⟨hc, hm⟩ := continuousOn_iterate_Icc hf hmaps n
    exact Function.iterate_succ' f n ▸ ⟨hf.comp hc hm, hmaps.comp hm⟩

end GrowthRateDef

section IterateAndFekete

variable {α : Type*}
  [ConditionallyCompleteLinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]

/-- Every positive iterate `f^[n]` (`1 ≤ n`) of a continuous piecewise monotone self-map of
`[a, b]` is piecewise monotone on `[a, b]`. -/
theorem IsPiecewiseMonotoneOnIcc.iterate {f : α → α} {a b : α}
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) {n : ℕ} (hn : 1 ≤ n) :
    IsPiecewiseMonotoneOnIcc (f^[n]) a b := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => simpa using hf_pm
  | succ k ih => exact Function.iterate_succ f (k + 1) ▸ (ih (by omega)).comp hf_pm hf_cont hmaps

/-- Submultiplicativity of lap numbers along positive iterates:
`lapNumber (f^[m + n]) a b ≤ lapNumber (f^[m]) a b * lapNumber (f^[n]) a b` for `m, n ≥ 1`. -/
theorem lapNumber_iterate_add_le {f : α → α} {a b : α}
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    lapNumber (f^[m + n]) a b ≤ lapNumber (f^[m]) a b * lapNumber (f^[n]) a b := by
  obtain ⟨hcn, hmn⟩ := continuousOn_iterate_Icc hf_cont hmaps n
  exact Function.iterate_add f m n ▸
    lapNumber_comp_le (hf_pm.iterate hf_cont hmaps hm) (hf_pm.iterate hf_cont hmaps hn) hcn hmn

/-- Exponential upper bound `lapNumber (f^[n]) a b ≤ lapNumber f a b ^ n` for every `1 ≤ n`. -/
theorem lapNumber_iterate_le_pow {f : α → α} {a b : α}
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) {n : ℕ} (hn : 1 ≤ n) :
    lapNumber (f^[n]) a b ≤ lapNumber f a b ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    exact (lapNumber_iterate_add_le hf_pm hf_cont hmaps (m := k + 1) (n := 1) (by omega)
      le_rfl).trans ((Nat.mul_le_mul_right _ (ih (by omega))).trans_eq (pow_succ _ _).symm)

private lemma log_lapNumber_div_nonneg {f : α → α} {a b : α}
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) (hf_cont : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log (lapNumber (f^[n]) a b : ℝ) / (n : ℝ) :=
  div_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr (hf_pm.iterate hf_cont hmaps hn).one_le_lapNumber))
    (Nat.cast_nonneg n)

private lemma bddBelow_log_lapNumber_div {f : α → α} {a b : α}
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) (hf_cont : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    BddBelow ((fun n : ℕ ↦ Real.log (lapNumber (f^[n]) a b : ℝ) / (n : ℝ)) '' Ici 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  exact log_lapNumber_div_nonneg hf_pm hf_cont hmaps hn

private lemma subadditive_log_lapNumber_iterate {f : α → α} {a b : α}
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) (hf_cont : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    Subadditive
      (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else Real.log (lapNumber (f^[n]) a b : ℝ)) := by
  intro m n
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hn : n = 0
    · subst hn; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      simp only [hm, hn, show m + n ≠ 0 by omega, ↓reduceIte]
      have hpos : ∀ k, 1 ≤ k → (0 : ℝ) < (lapNumber (f^[k]) a b : ℝ) :=
        fun k hk ↦ Nat.cast_pos.mpr (hf_pm.iterate hf_cont hmaps hk).one_le_lapNumber
      rw [← Real.log_mul (hpos m hm1).ne' (hpos n hn1).ne']
      exact Real.log_le_log (hpos (m + n) (by omega))
        (by exact_mod_cast lapNumber_iterate_add_le hf_pm hf_cont hmaps hm1 hn1)

/-- Nonnegativity of `lapGrowthRate f a b` for a continuous piecewise monotone self-map of
`[a, b]`. -/
theorem lapGrowthRate_nonneg {f : α → α} {a b : α}
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    0 ≤ lapGrowthRate f a b := by
  rw [lapGrowthRate_def]
  refine le_csInf ((nonempty_Ici (a := (1 : ℕ))).image _) ?_
  rintro _ ⟨n, hn, rfl⟩
  exact log_lapNumber_div_nonneg hf_pm hf_cont hmaps hn

/-- Upper bound `lapGrowthRate f a b ≤ Real.log (lapNumber f a b)` for a continuous piecewise
monotone self-map of `[a, b]`. -/
theorem lapGrowthRate_le_log_lapNumber {f : α → α} {a b : α}
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    lapGrowthRate f a b ≤ Real.log (lapNumber f a b : ℝ) :=
  csInf_le (bddBelow_log_lapNumber_div hf_pm hf_cont hmaps) ⟨1, mem_Ici.mpr le_rfl, by simp⟩

/-- Fekete convergence of normalized logarithmic lap numbers: for a continuous piecewise monotone
self-map `f` of `[a, b]`, `(Real.log (lapNumber (f^[n]) a b)) / n` converges as `n → ∞` to
`lapGrowthRate f a b`. -/
theorem tendsto_log_lapNumber_div_atTop {f : α → α} {a b : α}
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (lapNumber (f^[n]) a b : ℝ) / (n : ℝ))
      Filter.atTop (nhds (lapGrowthRate f a b)) := by
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else Real.log (lapNumber (f^[n]) a b : ℝ)
  have hsub : Subadditive u := subadditive_log_lapNumber_iterate hf_pm hf_cont hmaps
  have hbdd : BddBelow (range fun n : ℕ ↦ u n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [u, hn]
    · simpa [u, hn] using
        log_lapNumber_div_nonneg hf_pm hf_cont hmaps (Nat.one_le_iff_ne_zero.mpr hn)
  have htend : Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop (𝓝 hsub.lim) := hsub.tendsto_lim hbdd
  have hlim_le : hsub.lim ≤ lapGrowthRate f a b := by
    rw [lapGrowthRate_def]
    refine le_csInf ((nonempty_Ici (a := (1 : ℕ))).image _) ?_
    rintro _ ⟨n, hn, rfl⟩
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (mem_Ici.mp hn)
    simpa [u, hn0] using hsub.lim_le_div hbdd hn0
  have hge_ev : ∀ᶠ n : ℕ in atTop, lapGrowthRate f a b ≤ u n / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [u, Nat.one_le_iff_ne_zero.mp hn, ↓reduceIte]
    exact csInf_le (bddBelow_log_lapNumber_div hf_pm hf_cont hmaps) ⟨n, mem_Ici.mpr hn, rfl⟩
  rw [← le_antisymm hlim_le (ge_of_tendsto htend hge_ev)]
  exact htend.congr' (by filter_upwards [eventually_ne_atTop 0] with n hn; simp [u, hn])

end IterateAndFekete

end Submultiplicativity

/-! ### Total variation of piecewise monotone real maps and topologist's sine curve -/

section RealVariation

private lemma eVariationOn_monotoneOrAntitoneOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsMonotoneOnSet f (Icc a b)) :
    eVariationOn f (Icc a b) = ENNReal.ofReal |f b - f a| := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rcases hf with hmono | hanti
  · have h1 := hmono.eVariationOn_eq ha hb
    rw [inter_self] at h1
    rw [h1, abs_of_nonneg (sub_nonneg.mpr (hmono ha hb hab))]
  · have h1 := (MonotoneOn.eVariationOn_eq (f := fun x ↦ -f x)
      (fun _ hx _ hy hxy ↦ neg_le_neg (hanti hx hy hxy)) ha hb)
    rw [inter_self] at h1
    have heq : eVariationOn (fun x ↦ -f x) (Icc a b) = eVariationOn f (Icc a b) := by
      dsimp only [eVariationOn]
      congr 1 with p
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_dist, edist_dist, dist_neg_neg]
    rw [← heq, h1, neg_sub_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hanti ha hb hab))]

/-- Total variation identity for lap subdivisions: if `s : Fin (N + 1) → ℝ` is a lap subdivision
of `[a, b]` for `f : ℝ → ℝ`, then `eVariationOn f (Set.Icc a b)` equals the sum of absolute
increments `|f (s i.succ) - f (s i.castSucc)|` across the `N` laps. -/
theorem eVariationOn_eq_sum_of_isLapSubdivision {N : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    {s : Fin (N + 1) → ℝ} (hs : IsLapSubdivision f a b s) :
    eVariationOn f (Set.Icc a b) =
      ∑ i : Fin N, ENNReal.ofReal |f (s i.succ) - f (s i.castSucc)| := by
  induction N generalizing b with
  | zero =>
    have hab : a = b :=
      hs.isIntervalSubdivision.apply_zero.symm.trans hs.isIntervalSubdivision.apply_last
    subst hab
    simp [Icc_self]
  | succ N ih =>
    let c : ℝ := s (Fin.last N).castSucc
    have hs' := isLapSubdivision_init hs
    have hcb : c ≤ b :=
      hs.isIntervalSubdivision.apply_last ▸ hs.isIntervalSubdivision.apply_castSucc_le_succ _
    have hadd := eVariationOn.Icc_add_Icc f (s := univ) hs'.isIntervalSubdivision.le hcb
      (mem_univ c)
    simp only [univ_inter] at hadd
    rw [← hadd, ih hs', Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
    · rw [show s i.succ.castSucc = s i.castSucc.succ from congrArg s (Fin.succ_castSucc i).symm]
    · rw [show b = s (Fin.last N).succ by rw [Fin.succ_last, hs.isIntervalSubdivision.apply_last]]
      exact eVariationOn_monotoneOrAntitoneOn_Icc
        (hs.isIntervalSubdivision.apply_castSucc_le_succ _)
        (hs.isMonotoneOnSet _)

/-- Every real map admitting a lap subdivision on `[a, b]` has bounded variation on `[a, b]`. -/
theorem IsLapSubdivision.boundedVariationOn {N : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    {s : Fin (N + 1) → ℝ} (hs : IsLapSubdivision f a b s) :
    BoundedVariationOn f (Set.Icc a b) := by
  rw [BoundedVariationOn, eVariationOn_eq_sum_of_isLapSubdivision hs]
  exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne

/-- Every piecewise monotone real map on `[a, b]` has bounded variation on `[a, b]`. -/
theorem IsPiecewiseMonotoneOnIcc.boundedVariationOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewiseMonotoneOnIcc f a b) :
    BoundedVariationOn f (Set.Icc a b) :=
  let ⟨_, _, _, hs⟩ := hf; hs.boundedVariationOn

/-- Upper bound `eVariationOn f (Icc a b) ≤ ENNReal.ofReal (2 * M * lapNumber f a b)` for a
piecewise monotone map `f : ℝ → ℝ` on `[a, b]` bounded in absolute value by `M`. -/
theorem eVariationOn_le_two_mul_lapNumber {f : ℝ → ℝ} {a b M : ℝ}
    (hf : IsPiecewiseMonotoneOnIcc f a b) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (2 * M * (lapNumber f a b : ℝ)) := by
  obtain ⟨s, hs⟩ := hf.exists_isLapSubdivision
  rw [eVariationOn_eq_sum_of_isLapSubdivision hs]
  refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (2 * M))
    fun i _ ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq ?_
  · exact (abs_sub _ _).trans ((add_le_add (hM _ (hs.isIntervalSubdivision.mem_Icc i.succ))
      (hM _ (hs.isIntervalSubdivision.mem_Icc i.castSucc))).trans_eq (two_mul M).symm)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]

/-- Real-valued total variation bound
`(eVariationOn f (Icc a b)).toReal ≤ 2 * M * lapNumber f a b` for a piecewise monotone map
`f : ℝ → ℝ` on `[a, b]` bounded in absolute value by `M`. -/
theorem toReal_eVariationOn_le_two_mul_lapNumber {f : ℝ → ℝ} {a b M : ℝ}
    (hf : IsPiecewiseMonotoneOnIcc f a b) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    (eVariationOn f (Set.Icc a b)).toReal ≤ 2 * M * (lapNumber f a b : ℝ) := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg (f a)).trans (hM a ⟨le_rfl, hf.le⟩)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eVariationOn_le_two_mul_lapNumber hf hM)
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

/-- Damped topologist's sine curve `g(x) = x * sin(1 / x)` for `x ≠ 0` and `g(0) = 0`, providing a
continuous map on `ℝ` that is not piecewise monotone on `[0, 1]`. -/
noncomputable def topologistSineMul (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.sin (1 / x)

/-- Definitional expansion of `Dynamics.topologistSineMul`. -/
theorem topologistSineMul_def (x : ℝ) :
    topologistSineMul x = if x = 0 then 0 else x * Real.sin (1 / x) := rfl

/-- Value of `Dynamics.topologistSineMul` at `0`. -/
@[simp, grind =]
theorem topologistSineMul_zero : topologistSineMul 0 = 0 := by simp [topologistSineMul]

/-- Evaluation formula `x * Real.sin (1 / x)` for `Dynamics.topologistSineMul` at `x ≠ 0`. -/
@[simp, grind =]
theorem topologistSineMul_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    topologistSineMul x = x * Real.sin (1 / x) := by simp [topologistSineMul, hx]

/-- `topologistSineMul` is continuous on all of `ℝ`. -/
theorem continuous_topologistSineMul : Continuous topologistSineMul := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, topologistSineMul_zero]
    refine squeeze_zero_norm (fun y ↦ ?_) (by simpa using continuous_norm.tendsto (0 : ℝ))
    by_cases hy : y = 0
    · simp [hy]
    · rw [topologistSineMul_of_ne_zero hy, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg y) (Real.abs_sin_le_one (1 / y))
  · exact (continuousAt_id.mul (Real.continuous_sin.continuousAt.comp
      (continuousAt_const.div continuousAt_id hx))).congr
      (Eventually.mono (eventually_ne_nhds hx) fun _ hy ↦ (topologistSineMul_of_ne_zero hy).symm)

/-- `topologistSineMul` is not piecewise monotone on `[0, 1]`. -/
theorem not_isPiecewiseMonotoneOnIcc_topologistSineMul :
    ¬ IsPiecewiseMonotoneOnIcc topologistSineMul 0 1 := by
  intro hpm
  set N := lapNumber topologistSineMul 0 1
  let M : ℕ := N + 1
  let t : Fin (M + 1) → ℝ := fun k ↦ Real.pi / 2 + ((M - k.val + 1 : ℕ) : ℝ) * Real.pi
  let x : Fin (M + 1) → ℝ := fun k ↦ 1 / t k
  have ht_gt_one : ∀ k : Fin (M + 1), 1 < t k := fun k ↦ by
    have hge1 : (1 : ℝ) ≤ ((M - k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hmul : 1 * Real.pi ≤ ((M - k.val + 1 : ℕ) : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right hge1 Real.pi_pos.le
    dsimp only [t]; linarith [Real.two_le_pi]
  have ht_pos : ∀ k : Fin (M + 1), 0 < t k := fun k ↦ zero_lt_one.trans (ht_gt_one k)
  have ht_anti : StrictAnti t := fun i j hij ↦ by
    rw [Fin.lt_def] at hij
    have hi_le : i.val ≤ M := Nat.le_of_lt_succ i.isLt
    have hj_le : j.val ≤ M := Nat.le_of_lt_succ j.isLt
    have hcast : ((M - j.val + 1 : ℕ) : ℝ) < ((M - i.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M - j.val + 1 < M - i.val + 1)
    dsimp only [t]; nlinarith [Real.pi_pos]
  have hx_pos : ∀ k : Fin (M + 1), 0 < x k := fun k ↦ one_div_pos.mpr (ht_pos k)
  have hx_lt_one : ∀ k : Fin (M + 1), x k < 1 :=
    fun k ↦ (div_lt_one (ht_pos k)).mpr (ht_gt_one k)
  have hx_mono : StrictMono x := fun _ j hij ↦ one_div_lt_one_div_of_lt (ht_pos j) (ht_anti hij)
  have hx_val : ∀ k : Fin (M + 1),
      topologistSineMul (x k) = (-1 : ℝ) ^ (M - k.val + 1) * x k := fun k ↦ by
    rw [topologistSineMul_of_ne_zero (hx_pos k).ne', one_div_one_div (t k)]
    dsimp only [t]; rw [Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, mul_comm]
  have hstep_lt : ∀ k : Fin M, Odd (M - k.val + 1) → Even (M - (k.val + 1) + 1) →
      topologistSineMul (x k.castSucc) < topologistSineMul (x k.succ) := fun k ho he ↦ by
    rw [hx_val k.castSucc, hx_val k.succ]
    simp only [Fin.val_castSucc, Fin.val_succ, ho.neg_one_pow, he.neg_one_pow, neg_one_mul, one_mul]
    linarith [hx_pos k.castSucc, hx_pos k.succ]
  have hstep_gt : ∀ k : Fin M, Even (M - k.val + 1) → Odd (M - (k.val + 1) + 1) →
      topologistSineMul (x k.succ) < topologistSineMul (x k.castSucc) := fun k he ho ↦ by
    rw [hx_val k.castSucc, hx_val k.succ]
    simp only [Fin.val_castSucc, Fin.val_succ, he.neg_one_pow, ho.neg_one_pow, neg_one_mul, one_mul]
    linarith [hx_pos k.castSucc, hx_pos k.succ]
  have halt : IsStrictAlternatingChain topologistSineMul x := by
    rcases Nat.even_or_odd M with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine Or.inl ⟨fun k ⟨b, hb⟩ ↦ ?_, fun k ⟨b, hb⟩ ↦ ?_⟩ <;> (have := k.isLt; first
        | exact hstep_lt k ⟨a - b, by omega⟩ ⟨a - b, by omega⟩
        | exact hstep_gt k ⟨a - b, by omega⟩ ⟨a - b - 1, by omega⟩)
    · refine Or.inr ⟨fun k ⟨b, hb⟩ ↦ ?_, fun k ⟨b, hb⟩ ↦ ?_⟩ <;> (have := k.isLt; first
        | exact hstep_gt k ⟨a - b + 1, by omega⟩ ⟨a - b, by omega⟩
        | exact hstep_lt k ⟨a - b, by omega⟩ ⟨a - b, by omega⟩)
  have hle : M ≤ N := le_lapNumber_of_strictMono_alternating hpm (by omega) hx_mono
    (hx_pos 0).le (hx_lt_one (Fin.last M)).le halt
  omega

/-- The extended lap number of `topologistSineMul` on `[0, 1]` is `⊤`. -/
theorem eLapNumber_topologistSineMul_eq_top :
    eLapNumber topologistSineMul 0 1 = ⊤ :=
  eLapNumber_eq_top not_isPiecewiseMonotoneOnIcc_topologistSineMul

/-! ### Non-vacuity and non-tautology witnesses on `ℝ` -/

/-- Non-vacuity witness: on `[0, 1] ⊆ ℝ`, the `1`-cell interval subdivision `(0, 1)` is a lap
subdivision for the identity map. -/
theorem exists_isLapSubdivision_real :
    ∃ (f : ℝ → ℝ) (a b : ℝ) (s : Fin 2 → ℝ),
      a < b ∧ Order.IsIntervalSubdivision s a b ∧ IsLapSubdivision f a b s := by
  let s : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hs : Order.IsIntervalSubdivision s 0 1 := Order.isIntervalSubdivision_two_iff.mpr zero_le_one
  refine ⟨id, 0, 1, s, zero_lt_one, hs, hs, fun i ↦ ?_⟩
  exact isMonotoneOnSet_id _

/-- Non-tautology witness: on `[0, 1] ⊆ ℝ`, the `1`-cell interval subdivision `(0, 1)` is not a lap
subdivision for `fun x ↦ |x - 1 / 2|`. -/
theorem exists_not_isLapSubdivision_real :
    ∃ (f : ℝ → ℝ) (a b : ℝ) (s : Fin 2 → ℝ),
      a < b ∧ Order.IsIntervalSubdivision s a b ∧ ¬ IsLapSubdivision f a b s := by
  let s : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hs : Order.IsIntervalSubdivision s 0 1 := Order.isIntervalSubdivision_two_iff.mpr zero_le_one
  refine ⟨fun x ↦ |x - 1 / 2|, 0, 1, s, zero_lt_one, hs, fun hlap ↦ ?_⟩
  have hmono : IsMonotoneOnSet (fun x : ℝ ↦ |x - 1 / 2|) (Set.Icc 0 1) := by
    simpa [s] using hlap.isMonotoneOnSet 0
  exact not_isMonotoneOnSet_of_strictAlternating_three
    (f := fun x : ℝ ↦ |x - 1 / 2|) (S := Set.Icc 0 1) (u := (0 : ℝ)) (v := 1 / 2) (w := 1)
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
    (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩) hmono

/-- Non-vacuity witness: there exists a continuous real map that is piecewise monotone on `[0, 1]`
(for instance, the identity map). -/
theorem exists_isPiecewiseMonotoneOnIcc_real :
    ∃ f : ℝ → ℝ, Continuous f ∧ IsPiecewiseMonotoneOnIcc f 0 1 :=
  ⟨id, continuous_id, eLapNumber_lt_top_iff.mp
    ((eLapNumber_eq_one_iff.mpr ⟨(zero_le_one : (0 : ℝ) ≤ 1), Or.inl monotoneOn_id⟩) ▸
      ENat.one_lt_top)⟩

/-- Non-tautology witness: there exists a continuous real map (`topologistSineMul`) that is not
piecewise monotone on `[0, 1]`. -/
theorem exists_not_isPiecewiseMonotoneOnIcc_real :
    ∃ f : ℝ → ℝ, Continuous f ∧ ¬ IsPiecewiseMonotoneOnIcc f 0 1 :=
  ⟨topologistSineMul, continuous_topologistSineMul,
    not_isPiecewiseMonotoneOnIcc_topologistSineMul⟩

end RealVariation

end Dynamics
