/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Domain.OmegaCpo
public import PaperLib.Topology.Cardinal.CompactWeight
public import PaperLib.Topology.Order.LinearContinuum
public import PaperLib.Topology.Separation.PSpace
public import TauCeti.Topology.Constructions.DoubleAlong.Basic

import Mathlib.Order.CountableDenseLinearOrder
import PaperLib.Topology.Compactness.Pseudocompact
import PaperLib.Topology.Constructions.DoubleAlong
import TauCeti.Topology.Constructions.DoubleAlong.Separation

/-!
# The Closed Long Ray and the Long Line

This module constructs and develops the **Closed Long Ray**
$\mathbb{L}_{\ge 0} = \omega_1 \times_{\mathrm{lex}} [0, 1)$
(`PaperLib.TopologicalSpace.ClosedLongRay`) and the **Long Line** $\mathbb{L}$
(`PaperLib.TopologicalSpace.LongLine`, formed as the topological double of $\mathbb{L}_{\ge 0}$
along its origin), together with their order-theoretic, separation,
compactness, cardinal-weight, and non-metrizability properties, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Closed Long Ray (`PaperLib.TopologicalSpace.ClosedLongRay`)**: lexicographic linear order with
   bottom element `⊥`, no top element, dense order, conditional least upper bounds, linear continuum
   (`Order.IsLinearContinuum`), compact closed intervals (`CompactIccSpace`), complete normality
   (`T5Space`), local compactness (`LocallyCompactSpace`), connectedness (`ConnectedSpace`),
   `ℵ₀`-longness (`Order.IsKappaLong ℵ₀`), and the `ω`-cpo property (`Order.IsOmegaCpo`).
2. **Initial-segment homeomorphism and compact weight of $\mathbb{L}_{\ge 0}$**: every closed
   initial interval `Set.Icc ⊥ x` with `⊥ < x` is order-isomorphic and homeomorphic to
   `Set.Icc (0 : ℝ) 1`, hence second-countable; consequently every compact subset of
   `ClosedLongRay` is second-countable, `compactWeight ClosedLongRay = ℵ₀`, and
   `ClosedLongRay` is pseudocompact, while failing compactness, separability, second
   countability, and metrizability.
3. **Long Line (`PaperLib.TopologicalSpace.LongLine`)**: topological double of `ClosedLongRay`
   along `{⊥}`, inheriting `T₁`–`T₄` (`T35Space`), local compactness (`LocallyCompactSpace`), and
   connectedness (`ConnectedSpace`), with a proper compact-covering and $k$-covering quotient map
   `LongLine.quotientMap : C(ClosedLongRay ⊕ ClosedLongRay, LongLine)`, fold and swap API,
   countable compact weight `compactWeight LongLine = ℵ₀`, and pseudocompactness, while failing
   compactness, separability, second countability, and metrizability.

## Main definitions

- `PaperLib.TopologicalSpace.ClosedLongRay`, `ClosedLongRay.mk`, `ClosedLongRay.fst`,
  `ClosedLongRay.snd`: the closed long ray $\omega_1 \times_{\mathrm{lex}} [0, 1)$ and its
  constructor and coordinate projections.
- `PaperLib.TopologicalSpace.LongLine`, `LongLine.inl`, `LongLine.inr`, `LongLine.origin`,
  `LongLine.fold`, `LongLine.swap`, `LongLine.quotientMap`: the long line $\mathbb{L}$, its two
  sheet inclusions, glued origin, fold retraction, sheet swap, and quotient map.

## Main results

- `ClosedLongRay.forall_bddAbove_exists_isLUB`, `ClosedLongRay.instIsLinearContinuum`,
  `ClosedLongRay.instCompactIccSpace`, `ClosedLongRay.instT5Space`,
  `ClosedLongRay.instLocallyCompactSpace`, `ClosedLongRay.instConnectedSpace`,
  `ClosedLongRay.isKappaLong_aleph0`, `ClosedLongRay.isOmegaCpo`: order completeness, linear
  continuum structure, separation, local compactness, connectedness, and $\omega$-cpo property.
- `ClosedLongRay.exists_orderIso_Icc_zero_one`, `ClosedLongRay.exists_homeomorph_Icc_zero_one`,
  `ClosedLongRay.secondCountableTopology_Icc_bot`,
  `ClosedLongRay.secondCountableTopology_of_isCompact`, `ClosedLongRay.compactWeight_eq_aleph0`,
  `ClosedLongRay.isPseudocompact`: initial-segment isomorphism to `[0, 1]`, countable compact
  weight, and pseudocompactness of `ClosedLongRay`.
- `LongLine.isProperMap_quotientMap`, `LongLine.isCompactCoveringMap_quotientMap`,
  `LongLine.isKCoveringMap_quotientMap`, `LongLine.instT4Space`, `LongLine.instT35Space`,
  `LongLine.instLocallyCompactSpace`, `LongLine.instConnectedSpace`,
  `LongLine.compactWeight_eq_aleph0`, `LongLine.isPseudocompact`: properness, separation,
  local compactness, connectedness, countable compact weight, and pseudocompactness of `LongLine`.
- `ClosedLongRay.not_compactSpace`, `ClosedLongRay.not_separableSpace`,
  `ClosedLongRay.not_secondCountableTopology`, `ClosedLongRay.not_metrizableSpace`,
  `LongLine.not_compactSpace`, `LongLine.not_separableSpace`,
  `LongLine.not_secondCountableTopology`, `LongLine.not_metrizableSpace`: non-compactness,
  non-separability, non-second-countability, and non-metrizability of both spaces.

## References

- L. A. Steen and J. A. Seebach, *Counterexamples in Topology*, 2nd ed., Springer-Verlag (1978),
  `doi:10.1007/978-1-4612-6290-9`.
- J. R. Munkres, *Topology*, 2nd ed., Prentice Hall (2000), ISBN `0-13-181629-2`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag (1989), ISBN `3-88538-006-4`.
- S. Willard, *General Topology*, Dover Publications (2004), ISBN `0-486-43479-6`.
* Rafael Dahmen, Gábor Lukács, *Long colimits of topological groups IV: Spaces with socks*,
  arXiv:2109.02092 (2021) (source licensed under CC BY 4.0).

## Tags

long line, closed long ray, linear continuum, pseudocompact, compact weight, non-metrizable
-/

public section

open Cardinal Filter Function Order Set Topology
open _root_.TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### 1. The Closed Long Ray $\mathbb{L}_{\ge 0} = \omega_1 \times_{\mathrm{lex}} [0, 1)$ -/

/-- The *Closed Long Ray* $\mathbb{L}_{\ge 0} = \omega_1 \times_{\mathrm{lex}} [0, 1)$, defined as
the lexicographic product of `Set.Iio (Cardinal.aleph.{0} 1).ord` and `Set.Ico (0 : ℝ) 1`,
equipped with its intrinsic order topology. -/
@[expose]
def ClosedLongRay : Type 1 :=
  Set.Iio (Cardinal.aleph.{0} 1).ord ×ₗ Set.Ico (0 : ℝ) 1

namespace ClosedLongRay

/-- Construct a point of `ClosedLongRay` from an ordinal coordinate below $\omega_1$ and a real
coordinate in $[0, 1)$. -/
@[expose]
def mk (α : Set.Iio (Cardinal.aleph.{0} 1).ord) (t : Set.Ico (0 : ℝ) 1) : ClosedLongRay :=
  toLex (α, t)

/-- Definitional unfolding of `ClosedLongRay.mk`. -/
theorem mk_def (α : Set.Iio (Cardinal.aleph.{0} 1).ord) (t : Set.Ico (0 : ℝ) 1) :
    mk α t = toLex (α, t) := rfl

/-- First (ordinal) coordinate projection `ClosedLongRay → Set.Iio (Cardinal.aleph.{0} 1).ord`. -/
@[expose]
def fst (p : ClosedLongRay) : Set.Iio (Cardinal.aleph.{0} 1).ord := (ofLex p).1

/-- Definitional unfolding of `ClosedLongRay.fst`. -/
theorem fst_def (p : ClosedLongRay) : p.fst = (ofLex p).1 := rfl

/-- Second (fractional real) coordinate projection `ClosedLongRay → Set.Ico (0 : ℝ) 1`. -/
@[expose]
def snd (p : ClosedLongRay) : Set.Ico (0 : ℝ) 1 := (ofLex p).2

/-- Definitional unfolding of `ClosedLongRay.snd`. -/
theorem snd_def (p : ClosedLongRay) : p.snd = (ofLex p).2 := rfl

/-- The first coordinate of `ClosedLongRay.mk α t` is `α`. -/
@[simp, grind =]
theorem fst_mk (α : Set.Iio (Cardinal.aleph.{0} 1).ord) (t : Set.Ico (0 : ℝ) 1) :
    (mk α t).fst = α := rfl

/-- The second coordinate of `ClosedLongRay.mk α t` is `t`. -/
@[simp, grind =]
theorem snd_mk (α : Set.Iio (Cardinal.aleph.{0} 1).ord) (t : Set.Ico (0 : ℝ) 1) :
    (mk α t).snd = t := rfl

/-- Reconstructing a point of `ClosedLongRay` from its coordinates recovers the point. -/
@[simp, grind =]
theorem mk_fst_snd (p : ClosedLongRay) : mk p.fst p.snd = p := rfl

/-- Coordinatewise extensionality on `ClosedLongRay`. -/
@[ext]
theorem ext {p q : ClosedLongRay} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  Prod.ext h₁ h₂

/-- Lexicographic linear order on `ClosedLongRay`. -/
noncomputable instance instLinearOrder : LinearOrder ClosedLongRay :=
  inferInstanceAs (LinearOrder (Set.Iio (Cardinal.aleph.{0} 1).ord ×ₗ Set.Ico (0 : ℝ) 1))

/-- Coordinate characterization of `≤` on `ClosedLongRay`. -/
@[grind =]
theorem le_iff {p q : ClosedLongRay} :
    p ≤ q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd ≤ q.snd :=
  Prod.Lex.le_iff

/-- Coordinate characterization of `<` on `ClosedLongRay`. -/
@[grind =]
theorem lt_iff {p q : ClosedLongRay} :
    p < q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd < q.snd :=
  Prod.Lex.lt_iff

private lemma add_one_lt_ord_aleph_one {α : Ordinal.{0}} (hα : α < (Cardinal.aleph.{0} 1).ord) :
    α + 1 < (Cardinal.aleph.{0} 1).ord :=
  (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).add_one_lt hα

/-- Bottom element `(0, 0)` of `ClosedLongRay`. -/
noncomputable instance instOrderBot : OrderBot ClosedLongRay where
  bot := mk ⟨0, Cardinal.isRegular_aleph_one.ord_pos⟩ ⟨0, le_rfl, zero_lt_one⟩
  bot_le p := by
    rw [le_iff]
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ p.fst.val) with h0 | h0
    · exact Or.inr ⟨Subtype.ext h0, p.snd.property.1⟩
    · exact Or.inl h0

/-- Definitional identity for `⊥ : ClosedLongRay`. -/
theorem bot_def :
    (⊥ : ClosedLongRay) =
      mk ⟨0, Cardinal.isRegular_aleph_one.ord_pos⟩ ⟨0, le_rfl, zero_lt_one⟩ := rfl

/-- The first coordinate of `⊥ : ClosedLongRay` has ordinal value `0`. -/
@[simp, grind =]
theorem val_fst_bot : ((⊥ : ClosedLongRay).fst : Ordinal.{0}) = 0 := rfl

/-- The second coordinate of `⊥ : ClosedLongRay` has real value `0`. -/
@[simp, grind =]
theorem val_snd_bot : ((⊥ : ClosedLongRay).snd : ℝ) = 0 := rfl

/-- Default inhabitant `⊥` of `ClosedLongRay`. -/
noncomputable instance instInhabited : Inhabited ClosedLongRay := ⟨⊥⟩

/-- `ClosedLongRay` has no maximum element, since every ordinal below $\omega_1$ has a successor
below $\omega_1$. -/
instance instNoMaxOrder : NoMaxOrder ClosedLongRay where
  exists_gt p :=
    ⟨mk ⟨p.fst.val + 1, add_one_lt_ord_aleph_one p.fst.property⟩ ⟨0, le_rfl, zero_lt_one⟩,
      lt_iff.2 (.inl (Order.lt_succ p.fst.val))⟩

/-- `ClosedLongRay` is nontrivial (`⊥ < (1, 0)`). -/
instance instNontrivial : Nontrivial ClosedLongRay :=
  let ⟨q, hq⟩ := exists_gt (⊥ : ClosedLongRay)
  ⟨⟨⊥, q, hq.ne⟩⟩

/-- `ClosedLongRay` is densely ordered. -/
instance instDenselyOrdered : DenselyOrdered ClosedLongRay where
  dense p q hpq := by
    rcases lt_iff.1 hpq with hlt | ⟨heq, hlt⟩
    · let m : ℝ := ((p.snd : ℝ) + 1) / 2
      have hpm : (p.snd : ℝ) < m := by dsimp [m]; linarith [p.snd.property.2]
      have hm1 : m < 1 := by dsimp [m]; linarith [p.snd.property.2]
      refine ⟨mk p.fst ⟨m, p.snd.property.1.trans hpm.le, hm1⟩, ?_, ?_⟩
      · exact lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.2 hpm⟩)
      · exact lt_iff.2 (.inl hlt)
    · let m : ℝ := ((p.snd : ℝ) + (q.snd : ℝ)) / 2
      have hpm : (p.snd : ℝ) < m := by dsimp [m]; linarith [show (p.snd : ℝ) < (q.snd : ℝ) from hlt]
      have hmq : m < (q.snd : ℝ) := by dsimp [m]; linarith [show (p.snd : ℝ) < (q.snd : ℝ) from hlt]
      refine ⟨mk p.fst ⟨m, p.snd.property.1.trans hpm.le, hmq.trans q.snd.property.2⟩, ?_, ?_⟩
      · exact lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.2 hpm⟩)
      · exact lt_iff.2 (.inr ⟨heq, Subtype.mk_lt_mk.2 hmq⟩)

/-- Order topology on `ClosedLongRay` induced by its lexicographic linear order. -/
noncomputable instance instTopologicalSpace : TopologicalSpace ClosedLongRay :=
  Preorder.topology ClosedLongRay

/-- `ClosedLongRay` carries the intrinsic order topology of its lexicographic linear order. -/
instance instOrderTopology : OrderTopology ClosedLongRay := ⟨rfl⟩

/-- Every nonempty bounded-above subset of `ClosedLongRay` admits a least upper bound. -/
theorem forall_bddAbove_exists_isLUB {S : Set ClosedLongRay}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ s : ClosedLongRay, IsLUB S s := by
  obtain ⟨u, hu⟩ := hbdd
  -- Step 1: Take the ordinal supremum `α₀` of first coordinates of `S`.
  let A : Set Ordinal.{0} := (fun p : ClosedLongRay ↦ (p.fst : Ordinal.{0})) '' S
  have hAne : A.Nonempty := hne.image _
  have hAbdd : BddAbove A := ⟨u.fst.val, by
    rintro _ ⟨p, hp, rfl⟩
    exact Prod.Lex.monotone_fst _ _ (hu hp)⟩
  let α₀ : Ordinal.{0} := sSup A
  have hα₀_lub : IsLUB A α₀ := isLUB_csSup hAne hAbdd
  have hα₀_lt : α₀ < (Cardinal.aleph.{0} 1).ord :=
    (csSup_le hAne fun _ ⟨p, hp, hpe⟩ ↦
      hpe ▸ Prod.Lex.monotone_fst _ _ (hu hp)).trans_lt u.fst.property
  let a₀ : Set.Iio (Cardinal.aleph.{0} 1).ord := ⟨α₀, hα₀_lt⟩
  have hα_le_ub : ∀ {q : ClosedLongRay}, q ∈ upperBounds S → α₀ ≤ q.fst.val := fun {q} hq ↦
    hα₀_lub.2 fun _ ⟨p, hp, hpe⟩ ↦ hpe ▸ Prod.Lex.monotone_fst _ _ (hq hp)
  -- Step 2: Case split on whether the supremum ordinal `α₀` is attained in `A`.
  by_cases ha₀ : α₀ ∈ A
  · let B : Set ℝ := {y : ℝ | ∃ hy : y ∈ Set.Ico (0 : ℝ) 1, mk a₀ ⟨y, hy⟩ ∈ S}
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := ha₀
    have hp₀_fst : p₀.fst = a₀ := Subtype.ext hp₀_eq
    have hBne : B.Nonempty := ⟨p₀.snd.val, p₀.snd.property, by rwa [← hp₀_fst, mk_fst_snd]⟩
    have hBbdd : BddAbove B := ⟨1, fun _ ⟨hy, _⟩ ↦ hy.2.le⟩
    let y₀ : ℝ := sSup B
    have hy₀_lub : IsLUB B y₀ := isLUB_csSup hBne hBbdd
    have hy₀_nonneg : 0 ≤ y₀ :=
      p₀.snd.property.1.trans (hy₀_lub.1 ⟨p₀.snd.property, by rwa [← hp₀_fst, mk_fst_snd]⟩)
    have hy₀_le : y₀ ≤ 1 := hy₀_lub.2 fun _ ⟨hy, _⟩ ↦ hy.2.le
    have hB_ub : ∀ {q : ClosedLongRay}, q ∈ upperBounds S → q.fst.val = α₀ →
        (q.snd : ℝ) ∈ upperBounds B := by
      intro q hq hqα y ⟨hy, hyS⟩
      rcases le_iff.1 (hq hyS) with hlt' | ⟨_, hle'⟩
      · exact absurd (Subtype.coe_lt_coe.2 hlt') hqα.symm.not_lt
      · exact hle'
    rcases hy₀_le.eq_or_lt with hy1 | hy_lt
    · -- Step 2a: `y₀ = 1` pushes the supremum to `(α₀ + 1, 0)`.
      refine ⟨mk ⟨α₀ + 1, add_one_lt_ord_aleph_one hα₀_lt⟩ ⟨0, le_rfl, zero_lt_one⟩,
        fun p hp ↦ le_iff.2 (.inl ((hα₀_lub.1 ⟨p, hp, rfl⟩).trans_lt (Order.lt_succ α₀))),
        fun q hq ↦ ?_⟩
      rcases (hα_le_ub hq).eq_or_lt with heq | hlt
      · exfalso
        have h1_le : 1 ≤ (q.snd : ℝ) :=
          le_trans (le_of_eq hy1.symm) (hy₀_lub.2 (hB_ub hq heq.symm))
        exact h1_le.not_gt q.snd.property.2
      · rcases (Order.add_one_le_of_lt hlt).lt_or_eq with hlt' | heq
        · exact le_iff.2 (.inl hlt')
        · exact le_iff.2 (.inr ⟨Subtype.ext heq, q.snd.property.1⟩)
    · -- Step 2b: `y₀ < 1` realizes the supremum at `(α₀, y₀)`.
      refine ⟨mk a₀ ⟨y₀, hy₀_nonneg, hy_lt⟩, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · rcases (hα₀_lub.1 ⟨p, hp, rfl⟩).eq_or_lt with heq | hlt
        · have hp_fst : p.fst = a₀ := Subtype.ext heq
          refine le_iff.2 (.inr ⟨hp_fst, hy₀_lub.1 ⟨p.snd.property, ?_⟩⟩)
          rwa [← hp_fst, mk_fst_snd]
        · exact le_iff.2 (.inl hlt)
      · rcases (hα_le_ub hq).eq_or_lt with heq | hlt
        · exact le_iff.2 (.inr ⟨Subtype.ext heq, hy₀_lub.2 (hB_ub hq heq.symm)⟩)
        · exact le_iff.2 (.inl hlt)
  · -- Step 3: `α₀ ∉ A` yields `(α₀, 0)` as the least upper bound.
    refine ⟨mk a₀ ⟨0, le_rfl, zero_lt_one⟩, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · have hp_lt : p.fst < a₀ :=
        lt_of_le_of_ne (hα₀_lub.1 ⟨p, hp, rfl⟩) fun h ↦ ha₀ ⟨p, hp, congrArg Subtype.val h⟩
      exact le_iff.2 (.inl hp_lt)
    · rcases (hα_le_ub hq).eq_or_lt with heq | hlt
      · exact le_iff.2 (.inr ⟨Subtype.ext heq, q.snd.property.1⟩)
      · exact le_iff.2 (.inl hlt)

/-- `ClosedLongRay` is a linear continuum (`Order.IsLinearContinuum`). -/
instance instIsLinearContinuum : Order.IsLinearContinuum ClosedLongRay where
  denselyOrdered := inferInstance
  exists_isLUB _ hne hbdd := forall_bddAbove_exists_isLUB hne hbdd

/-- Every closed interval `Set.Icc a b` in `ClosedLongRay` is compact. -/
instance instCompactIccSpace : CompactIccSpace ClosedLongRay := inferInstance

/-- `ClosedLongRay` is completely normal Hausdorff (`T5Space`). -/
instance instT5Space : T5Space ClosedLongRay := inferInstance

/-- `ClosedLongRay` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace ClosedLongRay :=
  let : WeaklyLocallyCompactSpace ClosedLongRay :=
    ⟨fun x ↦
      let ⟨y, hxy⟩ := exists_gt x
      ⟨Iic y,
        (isCompact_Icc (a := ⊥) (b := y)).of_isClosed_subset isClosed_Iic
          fun _ hz ↦ ⟨bot_le, hz⟩,
        Iic_mem_nhds hxy⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- `ClosedLongRay` is connected. -/
instance instConnectedSpace : ConnectedSpace ClosedLongRay :=
  OrderTopology.connectedSpace_iff_nonempty_and_isLinearContinuum.mpr
    ⟨inferInstance, inferInstance⟩

/-- `ClosedLongRay` is $\aleph_0$-long (`Order.IsKappaLong ℵ₀`). -/
theorem isKappaLong_aleph0 : Order.IsKappaLong (Cardinal.aleph0 : Cardinal.{0}) ClosedLongRay := by
  rw [Order.isKappaLong_aleph0_iff_isCountablyDirected]
  refine ⟨fun C hC ↦ ?_⟩
  have hcd := Order.isKappaLong_aleph0_iff_isCountablyDirected.mp
    (Order.isKappaLong_aleph0_Iio_ord_aleph_one.{0, 0})
  obtain ⟨u, hu⟩ := hcd.bddAbove (hC.image fst)
  refine ⟨mk ⟨u.val +
      1, add_one_lt_ord_aleph_one u.property⟩ ⟨0, le_rfl, zero_lt_one⟩, fun p hp ↦ ?_⟩
  exact le_iff.2 (.inl ((hu (mem_image_of_mem fst hp)).trans_lt (Order.lt_succ u.val)))

/-- `ClosedLongRay` is an $\omega$-cpo (`Order.IsOmegaCpo`). -/
theorem isOmegaCpo : Order.IsOmegaCpo ClosedLongRay := fun α _ ↦ by
  have hbdd : BddAbove (range α) :=
    (Order.isKappaLong_aleph0_iff_isCountablyDirected.mp isKappaLong_aleph0).bddAbove
      (countable_range α)
  exact forall_bddAbove_exists_isLUB (range_nonempty α) hbdd

/-! ### 2. Initial Intervals, Second Countability, Compact Weight, and Pseudocompactness -/

private lemma exists_iso_ratIoo {α : Type*} [LinearOrder α] [Countable α] [Nonempty α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] :
    Nonempty (α ≃o ↥(Ioo (0 : ℚ) 1)) := by
  have : Nonempty ↥(Ioo (0 : ℚ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  exact Order.iso_of_countable_dense α ↥(Ioo (0 : ℚ) 1)

private lemma countable_Iic_ord_aleph_one (u : Set.Iio (Cardinal.aleph.{0} 1).ord) :
    {α : Set.Iio (Cardinal.aleph.{0} 1).ord | α ≤ u}.Countable := by
  have hlt : u.val.card < Cardinal.aleph.{0} 1 := Cardinal.lt_ord.mp u.property
  have hle : u.val.card ≤ Cardinal.aleph0 := Cardinal.lt_aleph_one_iff.mp hlt
  have hsucc_le : (u.val + 1).card ≤ Cardinal.aleph0 := by
    rw [Ordinal.card_add, Ordinal.card_one]
    exact Cardinal.add_le_of_le le_rfl hle Cardinal.one_le_aleph0
  have hsub : {α : Set.Iio (Cardinal.aleph.{0} 1).ord | α ≤ u} ⊆
      Subtype.val ⁻¹' Iio (u.val + 1) :=
    fun _ hα ↦ (Subtype.coe_le_coe.2 hα).trans_lt (Order.lt_succ u.val)
  refine Countable.mono hsub ?_
  have hcard : #(Subtype.val ⁻¹' Iio (u.val + 1) : Set (Set.Iio (Cardinal.aleph.{0} 1).ord)) ≤
      #(Iio (u.val + 1)) := by
    refine Cardinal.mk_le_of_injective (f := fun α ↦ ⟨α.val.val, α.property⟩) fun a b h ↦ ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun x : Iio (u.val + 1) ↦ x.val) h))
  rw [← Cardinal.le_aleph0_iff_set_countable]
  refine hcard.trans ?_
  simpa [Ordinal.cardinalMk_Iio] using Cardinal.lift_le_aleph0.mpr hsucc_le

/-- Every non-degenerate closed initial interval `Set.Icc ⊥ x` (`⊥ < x`) of `ClosedLongRay` is
order-isomorphic to `Set.Icc (0 : ℝ) 1`. -/
theorem exists_orderIso_Icc_zero_one {x : ClosedLongRay} (hx : ⊥ < x) :
    Nonempty (↥(Icc (⊥ : ClosedLongRay) x) ≃o ↥(Icc (0 : ℝ) 1)) := by
  classical
  -- Step 1: Build a countable dense rational-coordinate subset `D ⊆ (⊥, x)`.
  let D : Set ↥(Icc (⊥ : ClosedLongRay) x) :=
    {d | ⊥ < d.val ∧ d.val < x ∧ ∃ q : ℚ, (d.val.snd : ℝ) = q}
  have hD_cnt : Countable ↥D := by
    let S₁ : Set (Set.Iio (Cardinal.aleph.{0} 1).ord) := {α | α ≤ x.fst}
    have : Countable ↥S₁ := countable_Iic_ord_aleph_one x.fst
    let embed : ↥D → ↥S₁ × ℚ := fun d ↦
      (⟨d.val.val.fst, Prod.Lex.monotone_fst _ _ d.val.property.2⟩, Classical.choose d.property.2.2)
    have hinj : Injective embed := fun d₁ d₂ h ↦ by
      have hfst : d₁.val.val.fst = d₂.val.val.fst := congrArg (fun p : ↥S₁ × ℚ ↦ p.1.val) h
      have hq : Classical.choose d₁.property.2.2 = Classical.choose d₂.property.2.2 :=
        congrArg (fun p : ↥S₁ × ℚ ↦ p.2) h
      have hsnd : (d₁.val.val.snd : ℝ) = (d₂.val.val.snd : ℝ) := by
        rw [Classical.choose_spec d₁.property.2.2, Classical.choose_spec d₂.property.2.2, hq]
      exact Subtype.ext (Subtype.ext (ext hfst (Subtype.ext hsnd)))
    exact hinj.countable
  have hD_btwn : ∀ a b : ↥(Icc (⊥ : ClosedLongRay) x), a < b →
      ∃ d : ↥D, a < d.val ∧ d.val < b := by
    intro a b hab
    have mkRatMem : ∀ (q : ℚ) (hq : (a.val.snd : ℝ) < q ∧ (q : ℝ) < 1),
        let d₀ : ClosedLongRay := mk a.val.fst ⟨q, a.val.snd.property.1.trans hq.1.le, hq.2⟩
        d₀ < b.val → ∃ d : ↥D, a < d.val ∧ d.val < b := by
      intro q hq d₀ hd₀b
      have had₀ : a.val < d₀ := lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.2 hq.1⟩)
      exact ⟨⟨⟨d₀, a.property.1.trans had₀.le, hd₀b.le.trans b.property.2⟩,
        a.property.1.trans_lt had₀, hd₀b.trans_le b.property.2, q, rfl⟩, had₀, hd₀b⟩
    rcases lt_iff.1 (show a.val < b.val from hab) with hfst | ⟨heq, hsnd⟩
    · obtain ⟨q, haq, hq1⟩ := exists_rat_btwn (show (a.val.snd : ℝ) < 1 from a.val.snd.property.2)
      exact mkRatMem q ⟨haq, hq1⟩ (lt_iff.2 (.inl hfst))
    · obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (show (a.val.snd : ℝ) < (b.val.snd : ℝ) from hsnd)
      exact mkRatMem q ⟨haq, hqb.trans b.val.snd.property.2⟩ (lt_iff.2
          (.inr ⟨heq, Subtype.mk_lt_mk.2 hqb⟩))
  -- Step 2: Apply Cantor's isomorphism to identify `D ≃o (0, 1) ∩ ℚ`.
  let botIcc : ↥(Icc (⊥ : ClosedLongRay) x) := ⟨⊥, le_rfl, hx.le⟩
  let topIcc : ↥(Icc (⊥ : ClosedLongRay) x) := ⟨x, hx.le, le_rfl⟩
  have : Countable ↥D := hD_cnt
  have : Nonempty ↥D := let ⟨d, _, _⟩ := hD_btwn botIcc topIcc hx; ⟨d⟩
  have : DenselyOrdered ↥D := ⟨fun d₁ d₂ hlt ↦
    let ⟨d, h1, h2⟩ := hD_btwn d₁.val d₂.val hlt; ⟨d, h1, h2⟩⟩
  have : NoMinOrder ↥D := ⟨fun d ↦
    let ⟨d', _, h2⟩ := hD_btwn botIcc d.val d.property.1; ⟨d', h2⟩⟩
  have : NoMaxOrder ↥D := ⟨fun d ↦
    let ⟨d', h1, _⟩ := hD_btwn d.val topIcc d.property.2.1; ⟨d', h1⟩⟩
  obtain ⟨e⟩ := exists_iso_ratIoo (α := ↥D)
  let f : ↥D → ℝ := fun d ↦ ((e d).val : ℝ)
  have hf_strict : StrictMono f := fun d₁ d₂ h ↦ by
    dsimp only [f]; exact_mod_cast (e.strictMono h : (e d₁).val < (e d₂).val)
  have hf_pos : ∀ d : ↥D, 0 < f d := fun d ↦ by dsimp only [f]; exact_mod_cast (e d).property.1
  have hf_lt_one : ∀ d : ↥D, f d < 1 := fun d ↦ by dsimp only [f]; exact_mod_cast (e d).property.2
  -- Step 3: Extend `f` to `[⊥, x] → [0, 1]` by Dedekind cuts.
  let cutSet : ↥(Icc (⊥ : ClosedLongRay) x) → Set ℝ :=
    fun s ↦ insert (0 : ℝ) (f '' {d : ↥D | d.val ≤ s})
  let φR : ↥(Icc (⊥ : ClosedLongRay) x) → ℝ := fun s ↦ sSup (cutSet s)
  have hcut_bdd : ∀ s, BddAbove (cutSet s) := fun s ↦ ⟨1, by
    rintro r (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact (hf_lt_one d).le⟩
  have hφR_mem : ∀ s, φR s ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨le_csSup (hcut_bdd s) (mem_insert 0 _),
      csSup_le (insert_nonempty 0 _) (by
        rintro r (rfl | ⟨d, -, rfl⟩)
        · exact zero_le_one
        · exact (hf_lt_one d).le)⟩
  let φ : ↥(Icc (⊥ : ClosedLongRay) x) → ↥(Icc (0 : ℝ) 1) := fun s ↦ ⟨φR s, hφR_mem s⟩
  have hφ_zero : φ botIcc = ⟨0, le_rfl, zero_le_one⟩ := by
    apply Subtype.ext
    have hcut : cutSet botIcc = {0} := by
      ext r
      simp only [cutSet, mem_insert_iff, mem_image, mem_ofPred_eq, mem_singleton_iff,
        or_iff_left_iff_imp]
      rintro ⟨d, hd, _⟩
      exact absurd hd (show botIcc < d.val from d.property.1).not_ge
    change sSup (cutSet botIcc) = 0
    rw [hcut, csSup_singleton]
  have hφ_one : φ topIcc = ⟨1, zero_le_one, le_rfl⟩ := by
    apply Subtype.ext
    refine le_antisymm (hφR_mem topIcc).2 (le_of_forall_lt fun r hr ↦ ?_)
    obtain ⟨q, hmq, hq1⟩ := exists_rat_btwn (max_lt hr (zero_lt_one : (0 : ℝ) < 1))
    have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
      ⟨by exact_mod_cast (le_max_right r 0).trans_lt hmq,
        by exact_mod_cast show (q : ℝ) < (1 : ℝ) from hq1⟩
    let d : ↥D := e.symm ⟨q, hq_mem⟩
    have hfd : f d = (q : ℝ) := by simp [f, d]
    have hd_mem : f d ∈ cutSet topIcc :=
        Or.inr ⟨d, (show d.val < topIcc from d.property.2.1).le, rfl⟩
    exact ((le_max_left r 0).trans_lt hmq).trans_le (hfd ▸ le_csSup (hcut_bdd topIcc) hd_mem)
  have hφ_strict : StrictMono φ := by
    intro a b hab
    rw [← Subtype.coe_lt_coe]
    obtain ⟨d₁, ha₁, h₁b⟩ := hD_btwn a b hab
    obtain ⟨d₂, h₁₂, h₂b⟩ := hD_btwn d₁.val b h₁b
    have hle₁ : φR a ≤ f d₁ := csSup_le (insert_nonempty 0 _) (by
      rintro r (rfl | ⟨d, hd, rfl⟩)
      · exact (hf_pos d₁).le
      · exact (hf_strict (Subtype.coe_lt_coe.mp (hd.trans_lt ha₁))).le)
    have hle₂ : f d₂ ≤ φR b := le_csSup (hcut_bdd b) (Or.inr ⟨d₂, h₂b.le, rfl⟩)
    exact (hle₁.trans_lt (hf_strict h₁₂)).trans_le hle₂
  have hφ_surj : Surjective φ := by
    intro r
    rcases eq_or_lt_of_le r.property.1 with hr0 | hr0
    · exact ⟨botIcc, hφ_zero.trans (Subtype.ext hr0)⟩
    rcases eq_or_lt_of_le r.property.2 with hr1 | hr1
    · exact ⟨topIcc, hφ_one.trans (Subtype.ext hr1.symm)⟩
    let A : Set ClosedLongRay := {y : ClosedLongRay | ∃ d : ↥D, d.val.val = y ∧ f d < (r : ℝ)}
    have hA_ne : A.Nonempty := by
      obtain ⟨q, h0q, hqr⟩ := exists_rat_btwn hr0
      have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
        ⟨by exact_mod_cast h0q, by exact_mod_cast hqr.trans hr1⟩
      let d : ↥D := e.symm ⟨q, hq_mem⟩
      exact ⟨d.val.val, d, rfl, by simpa [f, d] using hqr⟩
    have hA_bdd : BddAbove A := ⟨x, by rintro _ ⟨d, hd, _⟩; exact hd ▸ d.val.property.2⟩
    obtain ⟨t, ht_lub⟩ := forall_bddAbove_exists_isLUB hA_ne hA_bdd
    have ht_mem : t ∈ Icc (⊥ : ClosedLongRay) x :=
      ⟨bot_le, ht_lub.2 fun _ ⟨d, hd, _⟩ ↦ hd ▸ d.val.property.2⟩
    let s : ↥(Icc (⊥ : ClosedLongRay) x) := ⟨t, ht_mem⟩
    refine ⟨s, Subtype.ext (le_antisymm ?_ ?_)⟩
    · refine csSup_le (insert_nonempty 0 _) ?_
      rintro y (rfl | ⟨d, hd, rfl⟩)
      · exact r.property.1
      · by_contra hgt
        push Not at hgt
        obtain ⟨q, hrq, hqf⟩ := exists_rat_btwn hgt
        have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
          ⟨by exact_mod_cast hr0.trans hrq, by exact_mod_cast hqf.trans (hf_lt_one d)⟩
        let d₀ : ↥D := e.symm ⟨q, hq_mem⟩
        have hfd₀ : f d₀ = (q : ℝ) := by simp [f, d₀]
        have hd₀_lt : d₀ < d := hf_strict.lt_iff_lt.mp (hfd₀.symm ▸ hqf)
        have hd₀_lt_t : d₀.val.val < t := (show d₀.val.val < d.val.val from hd₀_lt).trans_le hd
        have hnot_ub : ¬ d₀.val.val ∈ upperBounds A := fun hub ↦
          hd₀_lt_t.not_ge (ht_lub.2 hub)
        simp only [upperBounds, mem_ofPred_eq, not_forall, not_le] at hnot_ub
        obtain ⟨y', ⟨d', rfl, hd'r⟩, hd₀y'⟩ := hnot_ub
        have hlt_f : f d₀ < f d' :=
          hf_strict (Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mp hd₀y'))
        linarith
    · refine le_of_forall_lt fun r' hr' ↦ ?_
      obtain ⟨q, hmq, hqr⟩ := exists_rat_btwn (max_lt hr0 hr')
      have hq_mem : q ∈ Ioo (0 : ℚ) 1 :=
        ⟨by exact_mod_cast (le_max_left 0 r').trans_lt hmq, by exact_mod_cast hqr.trans hr1⟩
      let d : ↥D := e.symm ⟨q, hq_mem⟩
      have hfd : f d = (q : ℝ) := by simp [f, d]
      have hd_le_s : d.val ≤ s := ht_lub.1 ⟨d, rfl, hfd.symm ▸ hqr⟩
      exact ((le_max_right 0 r').trans_lt hmq).trans_le
        (hfd ▸ le_csSup (hcut_bdd s) (Or.inr ⟨d, hd_le_s, rfl⟩))
  exact ⟨StrictMono.orderIsoOfSurjective φ hφ_strict hφ_surj⟩

/-- Every non-degenerate closed initial interval `Set.Icc ⊥ x` (`⊥ < x`) of `ClosedLongRay` is
homeomorphic to `Set.Icc (0 : ℝ) 1`. -/
theorem exists_homeomorph_Icc_zero_one {x : ClosedLongRay} (hx : ⊥ < x) :
    Nonempty (↥(Icc (⊥ : ClosedLongRay) x) ≃ₜ ↥(Icc (0 : ℝ) 1)) := by
  obtain ⟨e⟩ := exists_orderIso_Icc_zero_one hx
  have : OrderTopology ↥(Icc (⊥ : ClosedLongRay) x) := orderTopology_of_ordConnected
  have : OrderTopology ↥(Icc (0 : ℝ) 1) := orderTopology_of_ordConnected
  exact ⟨e.toHomeomorph⟩

/-- Every closed initial interval `Set.Icc ⊥ x` of `ClosedLongRay` is second-countable. -/
theorem secondCountableTopology_Icc_bot (x : ClosedLongRay) :
    SecondCountableTopology ↥(Icc (⊥ : ClosedLongRay) x) := by
  rcases (bot_le : ⊥ ≤ x).eq_or_lt with rfl | hx
  · have : Finite ↥(Icc (⊥ : ClosedLongRay) ⊥) := by
      rw [Icc_self]
      infer_instance
    exact Finite.toSecondCountableTopology
  · obtain ⟨e⟩ := exists_homeomorph_Icc_zero_one hx
    exact e.secondCountableTopology

/-- Every compact subset of `ClosedLongRay` is second-countable. -/
theorem secondCountableTopology_of_isCompact {K : Set ClosedLongRay} (hK : IsCompact K) :
    SecondCountableTopology ↥K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · infer_instance
  · obtain ⟨x, _, hmax⟩ := hK.exists_isGreatest hKne
    have : SecondCountableTopology ↥(Icc (⊥ : ClosedLongRay) x) :=
      secondCountableTopology_Icc_bot x
    have hsub : K ⊆ Icc (⊥ : ClosedLongRay) x := fun _ hy ↦ ⟨bot_le, hmax hy⟩
    exact (IsEmbedding.inclusion hsub).secondCountableTopology

/-- The compact weight of `ClosedLongRay` equals $\aleph_0$. -/
@[simp]
theorem compactWeight_eq_aleph0 : compactWeight ClosedLongRay = Cardinal.aleph0 :=
  le_antisymm
    (compactWeight_le_aleph0_of_forall_isCompact_secondCountable fun _ hK ↦
      secondCountableTopology_of_isCompact hK)
    (aleph0_le_compactWeight ClosedLongRay)

/-- `ClosedLongRay` is pseudocompact. -/
theorem isPseudocompact : IsPseudocompact ClosedLongRay := by
  refine isPseudocompact_iff.mpr fun f ↦ ?_
  by_contra hunb
  have hex : ∀ n : ℕ, ∃ x : ClosedLongRay, (n : ℝ) < |f x| := fun n ↦ by
    by_contra! hle
    refine hunb ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max (n : ℝ) 0)).subset ?_)
    rintro _ ⟨x, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
      (hle x).trans (le_max_left (n : ℝ) 0)
  choose x hx using hex
  have hcd := Order.isKappaLong_aleph0_iff_isCountablyDirected.mp isKappaLong_aleph0
  obtain ⟨u, hu⟩ := hcd.bddAbove (countable_range x)
  have hcomp : IsCompact (Icc (⊥ : ClosedLongRay) u) := isCompact_Icc
  obtain ⟨M, hM⟩ := (hcomp.image f.continuous).isBounded.subset_closedBall (0 : ℝ)
  let m : ℕ := ⌈max M 0⌉₊ + 1
  have habs : |f (x m)| ≤ M := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
      hM ⟨x m, ⟨bot_le, hu (mem_range_self m)⟩, rfl⟩
  have hm_le : (m : ℝ) ≤ M := (hx m).le.trans habs
  push_cast [m] at hm_le
  linarith [le_max_left M 0, Nat.le_ceil (max M 0)]

/-- `ClosedLongRay` is not compact. -/
theorem not_compactSpace : ¬ CompactSpace ClosedLongRay := by
  intro hcomp
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (univ : Set ClosedLongRay)).exists_isGreatest
    univ_nonempty
  obtain ⟨y, hy⟩ := exists_gt t
  exact hy.not_ge (ht.2 (mem_univ y))

/-- `ClosedLongRay` is not separable. -/
theorem not_separableSpace : ¬ SeparableSpace ClosedLongRay := by
  rintro ⟨⟨D, hDcnt, hDdense⟩⟩
  have hcd := Order.isKappaLong_aleph0_iff_isCountablyDirected.mp isKappaLong_aleph0
  obtain ⟨u, hu⟩ := hcd.bddAbove hDcnt
  have hcl : closure D ⊆ Iic u := isClosed_Iic.closure_subset_iff.mpr fun _ hd ↦ hu hd
  obtain ⟨y, hy⟩ := exists_gt u
  exact hy.not_ge (hcl (hDdense.closure_eq ▸ mem_univ y))

/-- `ClosedLongRay` is not second-countable. -/
theorem not_secondCountableTopology : ¬ SecondCountableTopology ClosedLongRay :=
  fun h ↦ not_separableSpace (@SecondCountableTopology.to_separableSpace _ _ h)

/-- `ClosedLongRay` is not metrizable. -/
theorem not_metrizableSpace : ¬ MetrizableSpace ClosedLongRay := fun h ↦
  not_compactSpace
    (@IsPseudocompact.compactSpace_of_metrizableSpace ClosedLongRay _ h isPseudocompact)

end ClosedLongRay

/-! ### 3. The Long Line $\mathbb{L}$ as a Topological Double of $\mathbb{L}_{\ge 0}$ -/

/-- The *Long Line* $\mathbb{L}$, constructed as the topological double of `ClosedLongRay`
glued along its origin `{⊥}`. -/
@[expose]
def LongLine : Type 1 :=
  TauCeti.DoubleAlong ({(⊥ : ClosedLongRay)} : Set ClosedLongRay)

namespace LongLine

/-- Canonical topological space structure on `LongLine`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace LongLine :=
  inferInstanceAs
    (TopologicalSpace (TauCeti.DoubleAlong ({(⊥ : ClosedLongRay)} : Set ClosedLongRay)))

/-- First (positive) closed long ray inclusion into `LongLine`. -/
@[expose]
noncomputable def inl : C(ClosedLongRay, LongLine) :=
  TauCeti.DoubleAlong.inl {(⊥ : ClosedLongRay)}

/-- Second (negative) closed long ray inclusion into `LongLine`. -/
@[expose]
noncomputable def inr : C(ClosedLongRay, LongLine) :=
  TauCeti.DoubleAlong.inr {(⊥ : ClosedLongRay)}

/-- The glued origin point `0` in `LongLine`. -/
@[expose]
noncomputable def origin : LongLine :=
  inl ⊥

/-- Canonical fold retraction `LongLine → ClosedLongRay`. -/
@[expose]
noncomputable def fold : C(LongLine, ClosedLongRay) :=
  TauCeti.DoubleAlong.fold {(⊥ : ClosedLongRay)}

/-- Canonical sheet-swapping homeomorphism of `LongLine`. -/
@[expose]
noncomputable def swap : LongLine ≃ₜ LongLine :=
  TauCeti.DoubleAlong.swap {(⊥ : ClosedLongRay)}

/-- Canonical quotient map `ClosedLongRay ⊕ ClosedLongRay → LongLine` gluing the two origins. -/
@[expose]
noncomputable def quotientMap : C(ClosedLongRay ⊕ ClosedLongRay, LongLine) :=
  TauCeti.DoubleAlong.quotientMap {(⊥ : ClosedLongRay)}

/-- Definitional unfolding of `LongLine.inl`. -/
theorem inl_def : inl = TauCeti.DoubleAlong.inl {(⊥ : ClosedLongRay)} := rfl

/-- Definitional unfolding of `LongLine.inr`. -/
theorem inr_def : inr = TauCeti.DoubleAlong.inr {(⊥ : ClosedLongRay)} := rfl

/-- Definitional unfolding of `LongLine.origin`. -/
theorem origin_def : origin = inl ⊥ := rfl

/-- Definitional unfolding of `LongLine.fold`. -/
theorem fold_def : fold = TauCeti.DoubleAlong.fold {(⊥ : ClosedLongRay)} := rfl

/-- Definitional unfolding of `LongLine.swap`. -/
theorem swap_def : swap = TauCeti.DoubleAlong.swap {(⊥ : ClosedLongRay)} := rfl

/-- Definitional unfolding of `LongLine.quotientMap`. -/
theorem quotientMap_def :
    quotientMap = TauCeti.DoubleAlong.quotientMap {(⊥ : ClosedLongRay)} := rfl

/-- Both closed long ray inclusions agree at `⊥`. -/
@[simp, grind =]
theorem inl_bot : inl ⊥ = origin := rfl

/-- Both closed long ray inclusions agree at `⊥`. -/
@[simp, grind =]
theorem inr_bot : inr ⊥ = origin :=
  (TauCeti.DoubleAlong.inl_coe_eq_inr {(⊥ : ClosedLongRay)} ⟨⊥, rfl⟩).symm

/-- Applying `LongLine.fold` to `LongLine.inl x` recovers `x`. -/
@[simp, grind =]
theorem fold_inl (x : ClosedLongRay) : fold (inl x) = x :=
  TauCeti.DoubleAlong.fold_inl _ x

/-- Applying `LongLine.fold` to `LongLine.inr x` recovers `x`. -/
@[simp, grind =]
theorem fold_inr (x : ClosedLongRay) : fold (inr x) = x :=
  TauCeti.DoubleAlong.fold_inr _ x

/-- `LongLine.fold` sends the glued origin to `⊥`. -/
@[simp, grind =]
theorem fold_origin : fold origin = ⊥ :=
  fold_inl ⊥

/-- `LongLine.fold` is surjective. -/
theorem fold_surjective : Surjective fold := fun x ↦ ⟨inl x, fold_inl x⟩

/-- `LongLine.swap` sends `LongLine.inl x` to `LongLine.inr x`. -/
@[simp, grind =]
theorem swap_inl (x : ClosedLongRay) : swap (inl x) = inr x :=
  TauCeti.DoubleAlong.swap_inl _ x

/-- `LongLine.swap` sends `LongLine.inr x` to `LongLine.inl x`. -/
@[simp, grind =]
theorem swap_inr (x : ClosedLongRay) : swap (inr x) = inl x :=
  TauCeti.DoubleAlong.swap_inr _ x

/-- `LongLine.swap` fixes the glued origin. -/
@[simp, grind =]
theorem swap_origin : swap origin = origin :=
  (swap_inl ⊥).trans inr_bot

/-- `LongLine.swap` is an involution. -/
@[simp]
theorem swap_swap (z : LongLine) : swap (swap z) = z :=
  TauCeti.DoubleAlong.swap_swap _ z

/-- `LongLine.fold` is invariant under `LongLine.swap`. -/
@[simp]
theorem fold_swap (z : LongLine) : fold (swap z) = fold z :=
  TauCeti.DoubleAlong.fold_swap _ z

/-- `LongLine.inl` is a closed topological embedding. -/
theorem isClosedEmbedding_inl : IsClosedEmbedding inl :=
  TauCeti.DoubleAlong.isClosedEmbedding_inl {(⊥ : ClosedLongRay)} isClosed_singleton

/-- `LongLine.inr` is a closed topological embedding. -/
theorem isClosedEmbedding_inr : IsClosedEmbedding inr :=
  TauCeti.DoubleAlong.isClosedEmbedding_inr {(⊥ : ClosedLongRay)} isClosed_singleton

/-- `LongLine.quotientMap` is surjective. -/
theorem quotientMap_surjective : Surjective quotientMap :=
  TauCeti.DoubleAlong.quotientMap_surjective {(⊥ : ClosedLongRay)}

/-- `LongLine.quotientMap` is a topological quotient map. -/
theorem isQuotientMap_quotientMap : IsQuotientMap quotientMap :=
  TauCeti.DoubleAlong.isQuotientMap_quotientMap {(⊥ : ClosedLongRay)}

/-- `LongLine.quotientMap` is a Bourbaki-proper map. -/
theorem isProperMap_quotientMap : IsProperMap quotientMap :=
  TauCeti.DoubleAlong.isProperMap_quotientMap {(⊥ : ClosedLongRay)} isClosed_singleton

/-- `LongLine.quotientMap` is compact-covering. -/
theorem isCompactCoveringMap_quotientMap : PaperLib.Topology.IsCompactCoveringMap quotientMap :=
  PaperLib.IsProperMap.isCompactCoveringMap_of_surjective isProperMap_quotientMap
    quotientMap_surjective

/-- `LongLine.quotientMap` is $k$-covering. -/
theorem isKCoveringMap_quotientMap : IsKCoveringMap quotientMap :=
  IsKCoveringMap.of_isCompactCoveringMap isCompactCoveringMap_quotientMap

/-- `LongLine` is `T₄` (normal Hausdorff). -/
instance instT4Space : T4Space LongLine :=
  PaperLib.DoubleAlong.t4Space isClosed_singleton

/-- `LongLine` is `T₃.₅` (Tychonoff). -/
instance instT35Space : T35Space LongLine := inferInstance

/-- `LongLine` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace LongLine :=
  PaperLib.DoubleAlong.locallyCompactSpace isClosed_singleton

/-- `LongLine` is connected. -/
instance instConnectedSpace : ConnectedSpace LongLine :=
  PaperLib.DoubleAlong.connectedSpace_iff.mpr (singleton_nonempty ⊥)

/-- `LongLine` is nonempty. -/
instance instNonempty : Nonempty LongLine := ⟨origin⟩

/-- `LongLine` is nontrivial. -/
instance instNontrivial : Nontrivial LongLine :=
  ⟨⟨inl ⊥, inl (exists_gt (⊥ : ClosedLongRay)).choose,
    fun h ↦ (exists_gt (⊥ : ClosedLongRay)).choose_spec.ne
      (isClosedEmbedding_inl.injective h)⟩⟩

private noncomputable def sumClosedLongRayHomeomorphSigmaBool :
    (ClosedLongRay ⊕ ClosedLongRay) ≃ₜ Σ _ : Bool, ClosedLongRay where
  toFun := Sum.elim (fun x ↦ ⟨false, x⟩) (fun x ↦ ⟨true, x⟩)
  invFun p := match p.1 with | false => Sum.inl p.2 | true => Sum.inr p.2
  left_inv := by rintro (x | x) <;> rfl
  right_inv := by rintro ⟨(_ | _), x⟩ <;> rfl
  continuous_toFun :=
    (continuous_sigmaMk (σ := fun _ : Bool ↦ ClosedLongRay) (i := false)).sumElim
      (continuous_sigmaMk (σ := fun _ : Bool ↦ ClosedLongRay) (i := true))
  continuous_invFun := continuous_sigma fun | false => continuous_inl | true => continuous_inr

/-- The compact weight of `LongLine` equals $\aleph_0$. -/
@[simp]
theorem compactWeight_eq_aleph0 : compactWeight LongLine = Cardinal.aleph0 := by
  refine le_antisymm ?_ (aleph0_le_compactWeight LongLine)
  have hcov : compactWeight LongLine ≤ compactWeight (ClosedLongRay ⊕ ClosedLongRay) :=
    compactWeight_le_of_isKCoveringMap' quotientMap.continuous isKCoveringMap_quotientMap
  have hsigma : compactWeight (ClosedLongRay ⊕ ClosedLongRay) =
      compactWeight (Σ _ : Bool, ClosedLongRay) :=
    sumClosedLongRayHomeomorphSigmaBool.compactWeight_eq
  rw [hsigma, compactWeight_sigma (J := Bool) (fun _ ↦ ClosedLongRay)] at hcov
  have hsup : (⨆ _ : Bool, Cardinal.lift.{0, 1} (compactWeight ClosedLongRay)) =
      Cardinal.aleph0 := by
    simp [ClosedLongRay.compactWeight_eq_aleph0]
  exact hcov.trans_eq hsup

/-- `LongLine` is pseudocompact. -/
theorem isPseudocompact : IsPseudocompact LongLine := by
  let e : (ClosedLongRay × (Unit ⊕ Unit)) ≃ₜ (ClosedLongRay ⊕ ClosedLongRay) :=
    (Homeomorph.prodSumDistrib (X := ClosedLongRay) (Y := Unit) (Z := Unit)).trans
      ((Homeomorph.prodPUnit ClosedLongRay).sumCongr (Homeomorph.prodPUnit ClosedLongRay))
  have hprod : IsPseudocompact (ClosedLongRay × (Unit ⊕ Unit)) :=
    isPseudocompact_prod_discrete_iff.mpr ⟨ClosedLongRay.isPseudocompact, inferInstance⟩
  have hsum : IsPseudocompact (ClosedLongRay ⊕ ClosedLongRay) :=
    @IsPseudocompact.of_continuous_surjective _ _ _ _ hprod _ e.continuous e.surjective
  exact @IsPseudocompact.of_continuous_surjective _ _ _ _ hsum _
    quotientMap.continuous quotientMap_surjective

/-- `LongLine` is not compact. -/
theorem not_compactSpace : ¬ CompactSpace LongLine := fun h ↦
  let _ := h
  ClosedLongRay.not_compactSpace isClosedEmbedding_inl.compactSpace

/-- `LongLine` is not separable. -/
theorem not_separableSpace : ¬ SeparableSpace LongLine := fun h ↦
  let _ := h
  ClosedLongRay.not_separableSpace (fold_surjective.denseRange.separableSpace fold.continuous)

/-- `LongLine` is not second-countable. -/
theorem not_secondCountableTopology : ¬ SecondCountableTopology LongLine :=
  fun h ↦ not_separableSpace (@SecondCountableTopology.to_separableSpace _ _ h)

/-- `LongLine` is not metrizable. -/
theorem not_metrizableSpace : ¬ MetrizableSpace LongLine := fun h ↦
  not_compactSpace (@IsPseudocompact.compactSpace_of_metrizableSpace LongLine _ h isPseudocompact)

end LongLine

end PaperLib.TopologicalSpace
