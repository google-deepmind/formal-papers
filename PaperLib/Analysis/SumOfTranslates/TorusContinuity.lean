/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SumOfTranslates.Continuity

import Mathlib.Data.EReal.BigOperators
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Continuity and Semicontinuity of Torus Sum of Translates Maxima

This module develops the topological properties of the lifted cyclic and torus simplices and the
continuity and upper semicontinuity theory for Fenton's sum of translates maxima on the additive
unit circle $\mathbb{T} = \mathbb{R} / \mathbb{Z}$ (`UnitAddCircle`):

1. **Torus cut and lift regularity**: `torusLift0` is continuous away from $0 \in \mathbb{T}$ and
   `torusCutInv c` is continuous away from $c \in \mathbb{T}$.
2. **Simplex topology**: nonemptiness, closedness, openness, and compactness of
   `liftedCyclicSimplex`, `openLiftedCyclicSimplex`, and `closedTorusSimplex`.
3. **Torus global maxima**: for $1$-periodic kernels and a $1$-periodic external $n$-field $J$,
   `torusMaxSup K J` is finite and continuous on $\mathbb{T}^n$, agrees with the maximum of
   `torusArcMax` on `closedTorusSimplex n`, and matches `liftedMaxSup`.
4. **Lifted arc maxima regularity**: upper semicontinuity and continuity of `liftedArcMax` and
   `liftedMaxInf` on all of `liftedCyclicSimplex n`.
5. **Torus arc maxima and maximin regularity**: upper semicontinuity and continuity of
   `torusArcMax` on `closedTorusSimplex n \ torusDiag n` and `closedTorusSimplex 1`, continuity of
   `torusMaxInf` on all of `closedTorusSimplex n` (including at `torusDiag n` for $n \ge 2$), and
   interiority of finite-arc-maxima tuples.

## Main declarations

* `SumOfTranslates.continuousAt_torusLift0`, `SumOfTranslates.continuousOn_torusLift0`,
  `SumOfTranslates.continuousAt_torusCutInv`, `SumOfTranslates.continuousOn_torusCutInv`.
* `SumOfTranslates.nonempty_liftedCyclicSimplex`, `SumOfTranslates.nonempty_closedTorusSimplex`,
  `SumOfTranslates.isClosed_liftedCyclicSimplex`,
  `SumOfTranslates.isCompact_liftedCyclicSimplex_slice`,
  `SumOfTranslates.isCompact_closedTorusSimplex`, `SumOfTranslates.isOpen_openLiftedCyclicSimplex`.
* `SumOfTranslates.torusMaxSup_ne_bot`, `SumOfTranslates.torusMaxSup_ne_top`,
  `SumOfTranslates.continuous_torusMaxSup`, `SumOfTranslates.torusMaxSup_eq_iSup_torusArcMax`,
  `SumOfTranslates.liftedMaxSup_eq_torusMaxSup`.
* `SumOfTranslates.upperSemicontinuousOn_liftedArcMax_of_upperSemicontinuousOn`,
  `SumOfTranslates.continuousOn_liftedArcMax_of_continuous`,
  `SumOfTranslates.continuousOn_liftedArcMax_of_singular`,
  `SumOfTranslates.continuousOn_liftedMaxInf_of_singular`.
* `SumOfTranslates.upperSemicontinuousOn_torusArcMax_of_upperSemicontinuousOn`,
  `SumOfTranslates.continuousOn_torusArcMax_of_continuous`,
  `SumOfTranslates.continuousOn_torusArcMax_of_singular`,
  `SumOfTranslates.upperSemicontinuousOn_torusArcMax_of_one`,
  `SumOfTranslates.continuousOn_torusArcMax_of_one_of_continuous`,
  `SumOfTranslates.continuousOn_torusArcMax_of_one_of_singular`,
  `SumOfTranslates.continuousOn_torusMaxInf_of_singular`,
  `SumOfTranslates.mem_openTorusSimplex_of_forall_torusArcMax_ne_bot`.

## References

* Béla Nagy, Szilárd Gy. Révész, *On the weighted trigonometric Bojanov-Chebyshev extremal
  problem*, arXiv:2309.06083 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace SumOfTranslates

/-! ### Private EReal, circle, and definitional helpers -/

private theorem upperSemicontinuous_iSup_of_compactSpace {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] {f : X × Y → EReal}
    (hf : UpperSemicontinuous f) : UpperSemicontinuous fun y ↦ ⨆ x, f (x, y) :=
  LowerSemicontinuous.iInf_of_compactSpace (β := ERealᵒᵈ) hf

private theorem continuous_iSup_of_compactSpace {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] {f : X × Y → EReal}
    (hf : Continuous f) : Continuous fun y ↦ ⨆ x, f (x, y) :=
  Continuous.iInf_of_compactSpace (β := ERealᵒᵈ) hf

private theorem add_lt_of_usc_left_bot {X : Type*} [TopologicalSpace X]
    {u v : X → EReal} (hu : UpperSemicontinuous u) (hv : UpperSemicontinuous v)
    (hu_top : ∀ x, u x ≠ ⊤) (hv_top : ∀ x, v x ≠ ⊤)
    {x₀ : X} {c : EReal} (hu_bot : u x₀ = ⊥) (hc : ⊥ < c) :
    ∀ᶠ x in 𝓝 x₀, u x + v x < c := by
  obtain ⟨B, hB⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr (hv_top x₀))
  have hv_lt := hv x₀ (B : EReal) hB.1
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact Filter.Eventually.of_forall fun x ↦
      lt_top_iff_ne_top.mpr (EReal.add_ne_top (hu_top x) (hv_top x))
  · lift c to ℝ using ⟨hc_top, bot_lt_iff_ne_bot.mp hc⟩
    have hu_lt := hu x₀ ((c - B - 1 : ℝ) : EReal)
      (by change u x₀ < _; rw [hu_bot]; exact EReal.bot_lt_coe _)
    filter_upwards [hu_lt, hv_lt] with x hux hvx
    exact (EReal.add_lt_add hux hvx).trans_le
      (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith)

private theorem upperSemicontinuous_add_of_ne_top {X : Type*} [TopologicalSpace X]
    {u v : X → EReal} (hu : UpperSemicontinuous u) (hv : UpperSemicontinuous v)
    (hu_top : ∀ x, u x ≠ ⊤) (hv_top : ∀ x, v x ≠ ⊤) :
    UpperSemicontinuous fun x ↦ u x + v x := by
  intro x₀ c hc
  by_cases hu_bot : u x₀ = ⊥
  · exact add_lt_of_usc_left_bot hu hv hu_top hv_top hu_bot (bot_le.trans_lt hc)
  · by_cases hv_bot : v x₀ = ⊥
    · simpa only [add_comm] using
        add_lt_of_usc_left_bot hv hu hv_top hu_top hv_bot (bot_le.trans_lt hc)
    · set a := (u x₀).toReal; set b := (v x₀).toReal
      have hua : u x₀ = (a : EReal) := (EReal.coe_toReal (hu_top x₀) hu_bot).symm
      have hvb : v x₀ = (b : EReal) := (EReal.coe_toReal (hv_top x₀) hv_bot).symm
      change u x₀ + v x₀ < c at hc
      rw [hua, hvb, ← EReal.coe_add] at hc
      obtain ⟨δ, hδ⟩ := EReal.exists_between_coe_real hc
      have hδ1 : a + b < δ := EReal.coe_lt_coe_iff.mp hδ.1
      set ε := (δ - (a + b)) / 2
      have hu_lt := hu x₀ ((a + ε : ℝ) : EReal)
        (by change u x₀ < _; rw [hua, EReal.coe_lt_coe_iff]; dsimp [ε]; linarith)
      have hv_lt := hv x₀ ((b + ε : ℝ) : EReal)
        (by change v x₀ < _; rw [hvb, EReal.coe_lt_coe_iff]; dsimp [ε]; linarith)
      filter_upwards [hu_lt, hv_lt] with x hux hvx
      have hadd := EReal.add_lt_add hux hvx
      rw [← EReal.coe_add] at hadd
      exact hadd.trans (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by dsimp [ε]; linarith)) hδ.2)

private theorem continuous_add_of_ne_top {X : Type*} [TopologicalSpace X]
    {u v : X → EReal} (hu : Continuous u) (hv : Continuous v)
    (hu_top : ∀ x, u x ≠ ⊤) (hv_top : ∀ x, v x ≠ ⊤) :
    Continuous fun x ↦ u x + v x := by
  rw [continuous_iff_continuousAt]; intro x
  exact (EReal.continuousAt_add (Or.inl (hu_top x)) (Or.inr (hv_top x))).comp
    (f := fun y ↦ (u y, v y)) (hu.continuousAt.prodMk hv.continuousAt)

private theorem ne_bot_of_le {a b : EReal} (ha : a ≠ ⊥) (hab : a ≤ b) : b ≠ ⊥ :=
  fun hb ↦ ha (le_bot_iff.mp (hab.trans_eq hb))

private theorem torusLift0_zero : torusLift0 0 = 0 := by
  rw [← AddCircle.coe_zero (1 : ℝ)]
  exact torusLift0_coe_of_mem (left_mem_Ico.mpr zero_lt_one)

private theorem liftedArcEnd_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : Fin n) :
    liftedArcEnd x k = if h : k.val + 1 < n then x ⟨k.val + 1, h⟩ else x 0 + 1 := rfl

private theorem continuous_liftedArcEnd {n : ℕ} [NeZero n] (k : Fin n) :
    Continuous (fun x : Fin n → ℝ ↦ liftedArcEnd x k) := by
  have heq : (fun x : Fin n → ℝ ↦ liftedArcEnd x k) =
      fun x ↦ if h : k.val + 1 < n then x ⟨k.val + 1, h⟩ else x 0 + 1 :=
    funext fun x ↦ liftedArcEnd_def x k
  rw [heq]; split_ifs
  · exact continuous_apply _
  · exact (continuous_apply 0).add continuous_const

private theorem mem_torusDiag_iff {n : ℕ} {y : Fin n → UnitAddCircle} :
    y ∈ torusDiag n ↔ ∀ i j, y i = y j := Iff.rfl

private theorem isClosed_torusDiag (n : ℕ) : IsClosed (torusDiag n) := by
  have heq : torusDiag n =
      ⋂ i : Fin n, ⋂ j : Fin n, {y : Fin n → UnitAddCircle | y i = y j} := by
    ext y; simp [mem_torusDiag_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (continuous_apply i) (continuous_apply j)

private theorem torusArc_of_mem_diag {n : ℕ} [NeZero n] {y : Fin n → UnitAddCircle}
    (hn : n ≠ 1) (hy : y ∈ torusDiag n) {k : Fin n} (hk : k.val + 1 ≠ n) :
    torusArc y k = {y k} := by
  classical
  have hdef : torusArc y k =
      if n = 1 then univ else if y ∈ torusDiag n then
        if k.val + 1 = n then univ else {y k} else torusClosedArc (y k) (y (k + 1)) := rfl
  simp only [hdef, hn, hy, hk, ↓reduceIte]

private theorem torusArc_of_mem_diag_last {n : ℕ} [NeZero n] {y : Fin n → UnitAddCircle}
    (hn : n ≠ 1) (hy : y ∈ torusDiag n) {k : Fin n} (hk : k.val + 1 = n) :
    torusArc y k = univ := by
  classical
  have hdef : torusArc y k =
      if n = 1 then univ else if y ∈ torusDiag n then
        if k.val + 1 = n then univ else {y k} else torusClosedArc (y k) (y (k + 1)) := rfl
  simp only [hdef, hn, hy, hk, ↓reduceIte]

private theorem exists_cut_notMem_range {n : ℕ} (y : Fin n → UnitAddCircle) :
    ∃ c : UnitAddCircle, ∀ j : Fin n, y j ≠ c := by
  have : Infinite UnitAddCircle :=
    (Equiv.infinite_iff (AddCircle.equivIco (1 : ℝ) 0)).mpr
      (Set.Ico_infinite (by norm_num : (0 : ℝ) < 0 + 1)).to_subtype
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image y)
  exact ⟨c, fun j heq ↦ hc (heq ▸ Finset.mem_image_of_mem y (Finset.mem_univ j))⟩

private theorem monotone_fin_of_step {n : ℕ} {f : Fin n → ℝ}
    (hstep : ∀ a : Fin n, ∀ ha : a.val + 1 < n, f a ≤ f ⟨a.val + 1, ha⟩) : Monotone f := by
  have hchain : ∀ d : ℕ, ∀ i : Fin n, (hid : i.val + d < n) → f i ≤ f ⟨i.val + d, hid⟩ := by
    intro d; induction d with
    | zero => intro i hid; have : i = ⟨i.val + 0, hid⟩ := Fin.ext rfl; rw [← this]
    | succ d ih =>
      intro i hid; have hid0 : i.val + d < n := by omega
      exact (ih i hid0).trans (hstep ⟨i.val + d, hid0⟩ hid)
  intro i j hij
  have hdiff : i.val + (j.val - i.val) < n := by have := j.isLt; have : i.val ≤ j.val := hij; omega
  have hj_eq : j = ⟨i.val + (j.val - i.val), hdiff⟩ :=
    Fin.ext (by have : i.val ≤ j.val := hij; dsimp; omega)
  rw [hj_eq]; exact hchain (j.val - i.val) i hdiff

/-! ### Continuity of `torusLift0` and `torusCutInv` -/

/-- `torusLift0` is continuous at every point of $\mathbb{T} \setminus \{0\}$. -/
theorem continuousAt_torusLift0 {t : UnitAddCircle} (ht : t ≠ 0) :
    ContinuousAt torusLift0 t := by
  have heq : torusLift0 = fun u ↦ ((AddCircle.equivIco (1 : ℝ) 0 u : Ico (0 : ℝ) (0 + 1)) : ℝ) :=
    funext torusLift0_def
  rw [heq]
  have ht' : t ≠ ((0 : ℝ) : UnitAddCircle) := by simpa [AddCircle.coe_zero] using ht
  exact continuous_subtypeVal.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 ht')

/-- `torusLift0` is continuous on $\mathbb{T} \setminus \{0\}$. -/
theorem continuousOn_torusLift0 : ContinuousOn torusLift0 {t : UnitAddCircle | t ≠ 0} :=
  fun _ ht ↦ (continuousAt_torusLift0 ht).continuousWithinAt

/-- `torusCutInv c` is continuous at every point of $\mathbb{T} \setminus \{c\}$. -/
theorem continuousAt_torusCutInv {c t : UnitAddCircle} (ht : t ≠ c) :
    ContinuousAt (torusCutInv c) t := by
  have heq : torusCutInv c = fun u ↦ torusLift0 (u - c) := funext (torusCutInv_def c)
  rw [heq]
  exact (continuousAt_torusLift0 (sub_ne_zero.mpr ht)).comp
    (f := fun u : UnitAddCircle ↦ u - c) (continuous_id.sub continuous_const).continuousAt

/-- `torusCutInv c` is continuous on $\mathbb{T} \setminus \{c\}$. -/
theorem continuousOn_torusCutInv (c : UnitAddCircle) :
    ContinuousOn (torusCutInv c) {t : UnitAddCircle | t ≠ c} :=
  fun _ ht ↦ (continuousAt_torusCutInv ht).continuousWithinAt

/-! ### Simplex topology -/

/-- The closed lifted cyclic simplex `liftedCyclicSimplex n` is nonempty for all $n$. -/
theorem nonempty_liftedCyclicSimplex (n : ℕ) : (liftedCyclicSimplex n).Nonempty :=
  ⟨fun _ ↦ 0, mem_liftedCyclicSimplex_iff.mpr ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by norm_num⟩⟩

/-- The closed torus cyclic simplex `closedTorusSimplex n` is nonempty for all $n$. -/
theorem nonempty_closedTorusSimplex (n : ℕ) : (closedTorusSimplex n).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_liftedCyclicSimplex n
  exact ⟨fun i ↦ (x i : UnitAddCircle), mem_closedTorusSimplex_iff.mpr ⟨x, hx, fun _ ↦ rfl⟩⟩

/-- The closed lifted cyclic simplex `liftedCyclicSimplex n` is closed in $\mathbb{R}^n$. -/
theorem isClosed_liftedCyclicSimplex (n : ℕ) : IsClosed (liftedCyclicSimplex n) := by
  have hmono : IsClosed {x : Fin n → ℝ | Monotone x} := by
    have heq : {x : Fin n → ℝ | Monotone x} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x : Fin n → ℝ | x i ≤ x j} := by
      ext x; simp [Monotone]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  by_cases hn : 0 < n
  · have heq : liftedCyclicSimplex n = {x : Fin n → ℝ | Monotone x} ∩
        {x : Fin n → ℝ | x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ x ⟨0, hn⟩ + 1} := by
      ext x; rw [mem_liftedCyclicSimplex_iff]; simp [hn]
    rw [heq]
    exact hmono.inter (isClosed_le (continuous_apply _) ((continuous_apply _).add continuous_const))
  · have heq : liftedCyclicSimplex n = {x : Fin n → ℝ | Monotone x} := by
      ext x; rw [mem_liftedCyclicSimplex_iff]; simp [hn]
    rw [heq]; exact hmono

/-- For $n \ge 1$, the slice of `liftedCyclicSimplex n` with $x_0 \in [0, 1]$ is compact. -/
theorem isCompact_liftedCyclicSimplex_slice (n : ℕ) [NeZero n] :
    IsCompact {x ∈ liftedCyclicSimplex n | x 0 ∈ Icc (0 : ℝ) 1} := by
  have hclosed : IsClosed {x ∈ liftedCyclicSimplex n | x 0 ∈ Icc (0 : ℝ) 1} :=
    (isClosed_liftedCyclicSimplex n).inter (isClosed_Icc.preimage (continuous_apply 0))
  have hsub : {x ∈ liftedCyclicSimplex n | x 0 ∈ Icc (0 : ℝ) 1} ⊆
      Set.pi univ (fun _ : Fin n ↦ Icc (0 : ℝ) 2) := by
    rintro x ⟨hx, hx0⟩ i _; rw [mem_liftedCyclicSimplex_iff] at hx
    have hn : 0 < n := NeZero.pos n
    have hilast := hx.1 (Fin.le_def.mpr (by have := i.isLt; dsimp; omega) :
      i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    have hwrap : x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ x 0 + 1 := by simpa using hx.2 hn
    exact ⟨hx0.1.trans (hx.1 (Fin.zero_le i)), by linarith [hx0.2]⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

/-- The closed torus cyclic simplex `closedTorusSimplex n` is compact in $\mathbb{T}^n$. -/
theorem isCompact_closedTorusSimplex (n : ℕ) : IsCompact (closedTorusSimplex n) := by
  by_cases hn : n = 0
  · subst hn; exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton
  · have : NeZero n := ⟨hn⟩
    let π : (Fin n → ℝ) → (Fin n → UnitAddCircle) := fun x i ↦ (x i : UnitAddCircle)
    have himg : closedTorusSimplex n = π '' {x ∈ liftedCyclicSimplex n | x 0 ∈ Icc (0 : ℝ) 1} := by
      ext y; simp only [mem_closedTorusSimplex_iff, mem_image, mem_sep_iff]
      constructor
      · rintro ⟨x, hx, hxy⟩; let m : ℤ := ⌊x 0⌋
        refine ⟨fun i ↦ x i - (m : ℝ), ⟨?_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
        · rw [mem_liftedCyclicSimplex_iff] at hx ⊢
          exact ⟨fun i j hij ↦ sub_le_sub_right (hx.1 hij) _, fun hn' ↦ by linarith [hx.2 hn']⟩
        · ext i; dsimp [π]
          have hm0 : (((m : ℤ) : ℝ) : UnitAddCircle) = 0 :=
            (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
          rw [hm0, sub_zero, hxy i]
      · rintro ⟨x, ⟨hx, _⟩, rfl⟩; exact ⟨x, hx, fun _ ↦ rfl⟩
    rw [himg]
    exact (isCompact_liftedCyclicSimplex_slice n).image
      (continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i))

/-- The open lifted cyclic simplex `openLiftedCyclicSimplex n` is open in $\mathbb{R}^n$. -/
theorem isOpen_openLiftedCyclicSimplex (n : ℕ) : IsOpen (openLiftedCyclicSimplex n) := by
  have hmono : IsOpen {x : Fin n → ℝ | StrictMono x} := by
    have heq : {x : Fin n → ℝ | StrictMono x} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {x : Fin n → ℝ | x i < x j} := by
      ext x; simp [StrictMono]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply i) (continuous_apply j)
  by_cases hn : 0 < n
  · have heq : openLiftedCyclicSimplex n = {x : Fin n → ℝ | StrictMono x} ∩
        {x : Fin n → ℝ | x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < x ⟨0, hn⟩ + 1} := by
      ext x; rw [mem_openLiftedCyclicSimplex_iff]; simp [hn]
    rw [heq]
    exact hmono.inter (isOpen_lt (continuous_apply _) ((continuous_apply _).add continuous_const))
  · have heq : openLiftedCyclicSimplex n = {x : Fin n → ℝ | StrictMono x} := by
      ext x; rw [mem_openLiftedCyclicSimplex_iff]; simp [hn]
    rw [heq]; exact hmono

/-! ### Torus global maxima -/

private theorem torusCut_image_Icc_eq_univ (c : UnitAddCircle) :
    torusCut c '' Icc (0 : ℝ) 1 = univ :=
  eq_univ_iff_forall.mpr fun t ↦
    ⟨torusCutInv c t, Ico_subset_Icc_self (torusCutInv_mem_Ico c t), torusCut_torusCutInv c t⟩

private theorem torusMaxSup_eq_intervalMaxSup_cut {n : ℕ} {K : Fin n → ℝ → EReal}
    {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j)) (hJ_per : Function.Periodic J 1)
    (c : UnitAddCircle) (y : Fin n → UnitAddCircle) :
    torusMaxSup K J y =
      intervalMaxSup K (fun r ↦ J (r + torusLift0 c)) (fun j ↦ torusCutInv c (y j)) := by
  rw [torusMaxSup_def, ← iSup_univ, ← torusCut_image_Icc_eq_univ c, iSup_image, intervalMaxSup_def]
  congr 1 with r; congr 1 with _
  have hc_cut : ∀ s : ℝ, torusCut c s = ((s + torusLift0 c : ℝ) : UnitAddCircle) := fun s ↦ by
    rw [torusCut_apply, QuotientAddGroup.mk_add, coe_torusLift0]
  rw [torusSumTranslates_apply, torusPureSumTranslates_apply, sumTranslates_apply,
    pureSumTranslates_apply, hc_cut r, torusFun_coe_of_periodic hJ_per]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hyj : y j = ((torusCutInv c (y j) + torusLift0 c : ℝ) : UnitAddCircle) := by
    rw [← hc_cut, torusCut_torusCutInv]
  nth_rw 1 [hyj]
  rw [← QuotientAddGroup.mk_sub,
    show (r + torusLift0 c) - (torusCutInv c (y j) + torusLift0 c) =
      r - torusCutInv c (y j) by ring]
  exact torusFun_coe_of_periodic (hK j).2 (r - torusCutInv c (y j))

private theorem isPeriodicFieldFun_shift {n : ℕ} {J : ℝ → EReal} (hJ : IsPeriodicFieldFun n J)
    (a : ℝ) : IsPeriodicFieldFun n (fun r ↦ J (r + a)) := by
  rw [isPeriodicFieldFun_def] at hJ ⊢
  refine ⟨fun r ↦ by simpa [add_right_comm] using hJ.1 (r + a),
    ⟨hJ.2.1.choose, fun r ↦ hJ.2.1.choose_spec (r + a)⟩, ?_⟩
  obtain ⟨s, hs, hcard⟩ := hJ.2.2
  let f : ℝ → ℝ := fun t ↦ torusLift0 ((t : UnitAddCircle) - (a : UnitAddCircle))
  have hinj : InjOn f s := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have h1 : ((t₁ : UnitAddCircle) - (a : UnitAddCircle)) =
        ((t₂ : UnitAddCircle) - (a : UnitAddCircle)) := by
      calc ((t₁ : UnitAddCircle) - (a : UnitAddCircle))
          = ((f t₁ : ℝ) : UnitAddCircle) := (coe_torusLift0 _).symm
        _ = ((f t₂ : ℝ) : UnitAddCircle) := by rw [heq]
        _ = ((t₂ : UnitAddCircle) - (a : UnitAddCircle)) := coe_torusLift0 _
    have h1_Ico : t₁ ∈ Ico (0 : ℝ) (0 + 1) := by simpa using (hs t₁ ht₁).1
    have h2_Ico : t₂ ∈ Ico (0 : ℝ) (0 + 1) := by simpa using (hs t₂ ht₂).1
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico h1_Ico h2_Ico).mp (sub_left_inj.mp h1)
  refine ⟨s.image f, fun u hu ↦ ?_, by rwa [Finset.card_image_of_injOn hinj]⟩
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
  refine ⟨torusLift0_mem_Ico _, ?_⟩
  have hcoe : ((f t + a : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_add, coe_torusLift0, sub_add_cancel]
  have hper := torusFun_coe_of_periodic hJ.1 (f t + a)
  rw [hcoe, torusFun_coe_of_periodic hJ.1 t] at hper
  exact hper ▸ (hs t ht).2

/-- Finiteness (lower bound) of `torusMaxSup` for $1$-periodic kernels and a $1$-periodic
external $n$-field $J$. -/
theorem torusMaxSup_ne_bot {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hJ : IsPeriodicFieldFun n J)
    (y : Fin n → UnitAddCircle) :
    torusMaxSup K J y ≠ ⊥ := by
  have hJ_per : Function.Periodic J 1 := (isPeriodicFieldFun_def n J).mp hJ |>.1
  rw [torusMaxSup_eq_intervalMaxSup_cut hK hJ_per 0 y]
  simp only [torusLift0_zero, add_zero]
  exact intervalMaxSup_ne_bot (fun j ↦ (hK j).1) hJ.isFieldFunOnIcc
    fun j ↦ Ico_subset_Icc_self (torusCutInv_mem_Ico 0 (y j))

/-- Finiteness (upper bound) of `torusMaxSup` when kernels are periodic and $J$ is globally
bounded above. -/
theorem torusMaxSup_ne_top {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal))
    (y : Fin n → UnitAddCircle) :
    torusMaxSup K J y ≠ ⊤ := by
  obtain ⟨B, hB⟩ := hJ; choose BK hBK using fun j ↦ (hK j).1.bddAbove_Icc
  rw [torusMaxSup_def]
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (B + ∑ j : Fin n, BK j)) (iSup_le fun t ↦ ?_)
  rw [torusSumTranslates_apply, torusPureSumTranslates_apply, torusFun_def]
  have hK_le : ∑ j : Fin n, torusFun (K j) (t - y j) ≤ ((∑ j : Fin n, BK j : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [torusFun_def]; have hIco := torusLift0_mem_Ico (t - y j)
    exact hBK j _ ⟨by linarith [hIco.1], hIco.2.le⟩
  exact (add_le_add (hB _) hK_le).trans (EReal.coe_add _ _).symm.le

/-- Continuity of the torus global maximum `torusMaxSup K J` on $\mathbb{T}^n$. -/
theorem continuous_torusMaxSup {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hJ : IsPeriodicFieldFun n J) :
    Continuous (torusMaxSup K J) := by
  rw [continuous_iff_continuousAt]; intro y₀
  obtain ⟨c, hc⟩ := exists_cut_notMem_range y₀
  have hJ_per : Function.Periodic J 1 := (isPeriodicFieldFun_def n J).mp hJ |>.1
  let Jc : ℝ → EReal := fun r ↦ J (r + torusLift0 c)
  let cutMap : (Fin n → UnitAddCircle) → (Fin n → ℝ) := fun y j ↦ torusCutInv c (y j)
  have hcut_cont : ContinuousAt cutMap y₀ := continuousAt_pi.mpr fun j ↦
    (continuousAt_torusCutInv (hc j)).comp (f := fun y : Fin n → UnitAddCircle ↦ y j)
      (continuous_apply j).continuousAt
  have hcut_mem : ∀ y, cutMap y ∈ Set.pi univ (fun _ ↦ Icc (0 : ℝ) 1) :=
    fun y j _ ↦ Ico_subset_Icc_self (torusCutInv_mem_Ico c (y j))
  have hint_cont := continuousOn_intervalMaxSup (fun j ↦ (hK j).1)
    (isPeriodicFieldFun_shift hJ (torusLift0 c)).isFieldFunOnIcc (cutMap y₀) (hcut_mem y₀)
  have hcomp : ContinuousAt (fun y ↦ intervalMaxSup K Jc (cutMap y)) y₀ :=
    (continuousWithinAt_univ _ _).mp
      (hint_cont.comp hcut_cont.continuousWithinAt fun y _ ↦ hcut_mem y)
  have heq : (fun y ↦ intervalMaxSup K Jc (cutMap y)) = torusMaxSup K J :=
    funext fun y ↦ (torusMaxSup_eq_intervalMaxSup_cut hK hJ_per c y).symm
  rwa [← heq]

private theorem iUnion_liftedArc_eq_Icc {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : x ∈ liftedCyclicSimplex n) :
    (⋃ k : Fin n, liftedArc x k) = Icc (x 0) (x 0 + 1) := by
  have hn : 0 < n := NeZero.pos n; rw [mem_liftedCyclicSimplex_iff] at hx
  ext t; simp only [mem_iUnion, liftedArc_def, mem_Icc]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have hend : liftedArcEnd x k ≤ x 0 + 1 := by
      rw [liftedArcEnd_def]; split_ifs with h
      · exact (hx.1 (Fin.le_def.mpr (by dsimp; omega) :
          ⟨k.val + 1, h⟩ ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)).trans (by simpa using hx.2 hn)
      · exact le_rfl
    exact ⟨(hx.1 (Fin.zero_le k)).trans hk1, hk2.trans hend⟩
  · rintro ⟨ht0, ht1⟩
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    by_cases hlast : x last ≤ t
    · refine ⟨last, hlast, ?_⟩
      rw [liftedArcEnd_def]; split_ifs with h
      · exact False.elim (by dsimp [last] at h; omega)
      · exact ht1
    · push Not at hlast
      let S : Finset (Fin n) := Finset.univ.filter (fun k ↦ x k ≤ t)
      let k₀ := S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0⟩⟩
      have hk₀ : x k₀ ≤ t := (Finset.mem_filter.mp (S.max'_mem _)).2
      have hk₀_ne : k₀ ≠ last := fun heq ↦ absurd (heq ▸ hk₀) hlast.not_ge
      have hk₀_lt : k₀.val + 1 < n := by
        have := k₀.isLt; have hne : k₀.val ≠ n - 1 := fun heq ↦ hk₀_ne (Fin.ext heq); omega
      let k₁ : Fin n := ⟨k₀.val + 1, hk₀_lt⟩
      have hk₁_not : ¬ (x k₁ ≤ t) := fun hle ↦ by
        have := Fin.le_def.mp (S.le_max' k₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
        dsimp [k₁] at this; omega
      refine ⟨k₀, hk₀, ?_⟩; rw [liftedArcEnd_def]; split_ifs; exact (lt_of_not_ge hk₁_not).le

private theorem iUnion_torusArc_eq_univ {n : ℕ} [NeZero n] {y : Fin n → UnitAddCircle}
    (hy : y ∈ closedTorusSimplex n) : (⋃ k : Fin n, torusArc y k) = univ := by
  rw [eq_univ_iff_forall]; intro t
  by_cases hn1 : n = 1
  · subst hn1; exact mem_iUnion.mpr ⟨0, by rw [torusArc_of_one]; trivial⟩
  · by_cases hdiag : y ∈ torusDiag n
    · exact mem_iUnion.mpr ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, by
        rw [torusArc_of_mem_diag_last hn1 hdiag (by have := NeZero.pos n; dsimp; omega)]; trivial⟩
    · obtain ⟨x, hx, hxy⟩ := mem_closedTorusSimplex_iff.mp hy
      have ht_img : t ∈ ((↑) : ℝ → UnitAddCircle) '' Icc (x 0) (x 0 + 1) := by
        rw [AddCircle.coe_image_Icc_eq (1 : ℝ) (x 0)]; trivial
      obtain ⟨r, hr_Icc, rfl⟩ := ht_img
      rw [← iUnion_liftedArc_eq_Icc hx, mem_iUnion] at hr_Icc
      obtain ⟨k, hr_arc⟩ := hr_Icc
      refine mem_iUnion.mpr ⟨k, ?_⟩; rw [torusArc_of_not_mem_diag hn1 hdiag k]
      have hlt : liftedArcEnd x k - x k < 1 := by
        refine lt_of_le_of_ne (liftedArcEnd_sub_le_one_of_mem hx k) fun heq ↦ hdiag ?_
        have hlast_le : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤ x 0 + 1 :=
          (mem_liftedCyclicSimplex_iff.mp hx).2 (NeZero.pos n)
        have hmono := (mem_liftedCyclicSimplex_iff.mp hx).1
        have hconst : ∀ i : Fin n, (x i : UnitAddCircle) = (x 0 : UnitAddCircle) := fun i ↦ by
          rw [liftedArcEnd_def] at heq
          by_cases hk : k.val + 1 < n
          · simp only [hk, ↓reduceDIte] at heq
            have h0k := hmono (Fin.zero_le k)
            have hk1_last := hmono (Fin.le_def.mpr (by dsimp; omega) :
              ⟨k.val + 1, hk⟩ ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
            rcases le_or_gt i.val k.val with hik | hik
            · have hi0 := hmono (Fin.zero_le i); have hik' := hmono (Fin.le_def.mpr hik)
              rw [show x i = x 0 by linarith]
            · have hk1i := hmono (Fin.le_def.mpr (by dsimp; omega) : ⟨k.val + 1, hk⟩ ≤ i)
              have hilast := hmono (Fin.le_def.mpr (by have := i.isLt; dsimp; omega) :
                i ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
              rw [show x i = x 0 + 1 by linarith, QuotientAddGroup.mk_add,
                AddCircle.coe_period (1 : ℝ), add_zero]
          · simp only [hk, ↓reduceDIte] at heq
            have hklast : k = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
              Fin.ext (by have := k.isLt; dsimp; omega)
            rw [hklast] at heq
            have hi0 := hmono (Fin.zero_le i)
            have hilast := hmono (Fin.le_def.mpr (by have := i.isLt; dsimp; omega) :
              i ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
            rw [show x i = x 0 by linarith]
        exact fun i j ↦ by rw [← hxy i, ← hxy j, hconst i, hconst j]
      have himg := image_liftedArc_eq_torusClosedArc hx k hlt
      rw [coe_liftedArcEnd, hxy k, hxy (k + 1)] at himg
      exact himg ▸ mem_image_of_mem _ hr_arc

/-- On `closedTorusSimplex n`, the global maximum `torusMaxSup` equals the supremum of the arc
maxima `torusArcMax`. -/
theorem torusMaxSup_eq_iSup_torusArcMax {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal)
    (J : ℝ → EReal) {y : Fin n → UnitAddCircle} (hy : y ∈ closedTorusSimplex n) :
    torusMaxSup K J y = ⨆ k : Fin n, torusArcMax K J y k := by
  rw [torusMaxSup_def, ← iSup_univ, ← iUnion_torusArc_eq_univ hy]
  simp only [torusArcMax_def, iSup_iUnion]

/-- For $1$-periodic kernels and $J$, `liftedMaxSup` on `liftedCyclicSimplex n` agrees with
`torusMaxSup` on its projection in $\mathbb{T}^n$. -/
theorem liftedMaxSup_eq_torusMaxSup {n : ℕ} [NeZero n] {K : Fin n → ℝ → EReal}
    {J : ℝ → EReal} (hK : ∀ j, Function.Periodic (K j) 1) (hJ : Function.Periodic J 1)
    {x : Fin n → ℝ} (hx : x ∈ liftedCyclicSimplex n) :
    liftedMaxSup K J x = torusMaxSup K J (fun j ↦ (x j : UnitAddCircle)) := by
  rw [liftedMaxSup_def]
  have h1 : (⨆ k : Fin n, liftedArcMax K J x k) =
      ⨆ t ∈ Icc (x 0) (x 0 + 1), sumTranslates K J x t := by
    rw [← iUnion_liftedArc_eq_Icc hx]; simp only [liftedArcMax_def, iSup_iUnion]
  rw [h1]
  conv_rhs => rw [torusMaxSup_def, ← iSup_univ, ← AddCircle.coe_image_Icc_eq (1 : ℝ) (x 0),
    iSup_image]
  congr 1 with r; congr 1 with _
  exact (torusSumTranslates_coe hK hJ x r).symm

/-! ### Lifted arc maxima regularity on `liftedCyclicSimplex n` -/

private noncomputable def liftedReparam {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : Fin n)
    (u : Icc (0 : ℝ) 1) : ℝ :=
  (1 - u.val) * x k + u.val * liftedArcEnd x k

private theorem continuous_liftedReparam {n : ℕ} [NeZero n] (k : Fin n) :
    Continuous (fun p : Icc (0 : ℝ) 1 × (Fin n → ℝ) ↦ liftedReparam p.2 k p.1) :=
  ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
    ((continuous_apply k).comp continuous_snd)).add
    ((continuous_subtypeVal.comp continuous_fst).mul
      ((continuous_liftedArcEnd k).comp continuous_snd))

private theorem image_liftedReparam {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : x ∈ liftedCyclicSimplex n) (k : Fin n) :
    range (liftedReparam x k) = liftedArc x k := by
  have hle : x k ≤ liftedArcEnd x k := le_liftedArcEnd_of_mem hx k
  ext t; simp only [mem_range, Subtype.exists, mem_Icc, liftedArc_def, liftedReparam]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨ht1, ht2⟩
    by_cases heq : x k = liftedArcEnd x k
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩; linarith
    · have hlt : x k < liftedArcEnd x k := lt_of_le_of_ne hle heq
      refine ⟨(t - x k) / (liftedArcEnd x k - x k),
        ⟨div_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr hlt).le,
          (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩, ?_⟩
      have hne : liftedArcEnd x k - x k ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp; ring

private theorem liftedArcMax_eq_iSup_reparam {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal)
    (J : ℝ → EReal) {x : Fin n → ℝ} (hx : x ∈ liftedCyclicSimplex n) (k : Fin n) :
    liftedArcMax K J x k = ⨆ u : Icc (0 : ℝ) 1, sumTranslates K J x (liftedReparam x k u) := by
  rw [liftedArcMax_def, ← image_liftedReparam hx k, iSup_range]

private theorem continuous_liftedReparam_pure {n : ℕ} [NeZero n] {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (k : Fin n) :
    Continuous (fun p : (Icc (0 : ℝ) 1) × (liftedCyclicSimplex n) ↦
      pureSumTranslates K p.2.val (liftedReparam p.2.val k p.1)) :=
  (continuous_pureSumTranslates_of_periodic hK).comp
    ((continuous_subtypeVal.comp continuous_snd).prodMk
      ((continuous_liftedReparam k).comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))))

/-- If $K_1, \dots, K_n$ are $1$-periodic kernels and $J$ is upper semicontinuous (with
$J < \top$), then every lifted arc maximum `liftedArcMax K J · k` is upper semicontinuous on
`liftedCyclicSimplex n`. -/
theorem upperSemicontinuousOn_liftedArcMax_of_upperSemicontinuousOn {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hJ_top : ∀ t, J t ≠ ⊤) (hJ : UpperSemicontinuous J) (k : Fin n) :
    UpperSemicontinuousOn (fun x ↦ liftedArcMax K J x k) (liftedCyclicSimplex n) := by
  rw [← upperSemicontinuous_restrict_iff]
  let S := liftedCyclicSimplex n
  let g : (Icc (0 : ℝ) 1) × S → EReal :=
    fun p ↦ J (liftedReparam p.2.val k p.1) +
        pureSumTranslates K p.2.val (liftedReparam p.2.val k p.1)
  have hrep : Continuous (fun p : (Icc (0 : ℝ) 1) × S ↦ liftedReparam p.2.val k p.1) :=
    (continuous_liftedReparam k).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hg_usc := upperSemicontinuous_add_of_ne_top (hJ.comp hrep)
    (continuous_liftedReparam_pure hK k).upperSemicontinuous
    (fun p ↦ hJ_top _) (fun p ↦ pureSumTranslates_ne_top_of_periodic hK _ _)
  have hsup := upperSemicontinuous_iSup_of_compactSpace hg_usc
  have heq_fn : (fun x : S ↦ ⨆ u : Icc (0 : ℝ) 1, g (u, x)) =
      (S.domRestrict fun x ↦ liftedArcMax K J x k) := by
    ext x; exact (liftedArcMax_eq_iSup_reparam K J x.property k).symm
  rwa [← heq_fn]

/-- If $K_1, \dots, K_n$ are $1$-periodic kernels and $J$ is extended continuous (with $J < \top$),
then every lifted arc maximum `liftedArcMax K J · k` is continuous on `liftedCyclicSimplex n`. -/
theorem continuousOn_liftedArcMax_of_continuous {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hJ_top : ∀ t, J t ≠ ⊤) (hJ : Continuous J) (k : Fin n) :
    ContinuousOn (fun x ↦ liftedArcMax K J x k) (liftedCyclicSimplex n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := liftedCyclicSimplex n
  let g : (Icc (0 : ℝ) 1) × S → EReal :=
    fun p ↦ J (liftedReparam p.2.val k p.1) +
        pureSumTranslates K p.2.val (liftedReparam p.2.val k p.1)
  have hrep : Continuous (fun p : (Icc (0 : ℝ) 1) × S ↦ liftedReparam p.2.val k p.1) :=
    (continuous_liftedReparam k).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hg_cont := continuous_add_of_ne_top (hJ.comp hrep) (continuous_liftedReparam_pure hK k)
    (fun p ↦ hJ_top _) (fun p ↦ pureSumTranslates_ne_top_of_periodic hK _ _)
  exact (continuous_iSup_of_compactSpace hg_cont).congr
    fun x ↦ (liftedArcMax_eq_iSup_reparam K J x.property k).symm

private theorem pureSum_le_of_trunc_diff {fx fx₀ : EReal} {R BJ C η : ℝ}
    (hfx_ntop : fx ≠ ⊤) (hfx₀_ntop : fx₀ ≠ ⊤)
    (hcut : ((R - BJ - 1 : ℝ) : EReal) < fx)
    (hC : C = R - BJ - 2) (hη : η ≤ 1)
    (hdiff : (max fx (C : EReal)).toReal ≤ (max fx₀ (C : EReal)).toReal + η) :
    fx ≤ fx₀ + (η : EReal) := by
  have hfx_nbot : fx ≠ ⊥ := ne_bot_of_le (EReal.coe_ne_bot _) hcut.le
  have hC_le : (C : EReal) ≤ fx :=
    le_trans (EReal.coe_le_coe_iff.mpr (by rw [hC]; linarith)) hcut.le
  rw [max_eq_left hC_le] at hdiff
  have hfx_real : R - BJ - 1 < fx.toReal := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hfx_ntop hfx_nbot]; exact hcut
  have hmax_ne_C : (C : EReal) < max fx₀ (C : EReal) := by
    have hm_nbot : max fx₀ (C : EReal) ≠ ⊥ := ne_bot_of_le (EReal.coe_ne_bot _) (le_max_right _ _)
    have hm_ntop : max fx₀ (C : EReal) ≠ ⊤ := max_ne_top hfx₀_ntop (EReal.coe_ne_top _)
    rw [← EReal.coe_toReal hm_ntop hm_nbot, EReal.coe_lt_coe_iff]; rw [hC] at hdiff ⊢; linarith
  have hC_lt0 : (C : EReal) ≤ fx₀ := by
    rcases lt_or_ge fx₀ (C : EReal) with hlt | hle0
    · exfalso; rw [max_eq_right hlt.le] at hmax_ne_C; exact lt_irrefl _ hmax_ne_C
    · exact hle0
  rw [max_eq_left hC_lt0] at hdiff
  have hfx₀_nbot : fx₀ ≠ ⊥ := ne_bot_of_le (EReal.coe_ne_bot _) hC_lt0
  rw [← EReal.coe_toReal hfx_ntop hfx_nbot, ← EReal.coe_toReal hfx₀_ntop hfx₀_nbot,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hdiff

private theorem exists_delta_trunc_pureSumTranslates_ball {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (x₀ : Fin n → ℝ) (a₀ b₀ C ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : Fin n → ℝ, dist x x₀ ≤ 1 → dist x x₀ < δ →
      ∀ t ∈ Icc a₀ b₀,
        (max (pureSumTranslates K x t) (C : EReal)).toReal ≤
          (max (pureSumTranslates K x₀ t) (C : EReal)).toReal + ε := by
  let g : (Fin n → ℝ) × ℝ → ℝ :=
    fun p ↦ (max (pureSumTranslates K p.1 p.2) (C : EReal)).toReal
  have hg_cont : Continuous g := by
    have hmax := (continuous_pureSumTranslates_of_periodic hK).sup
      (continuous_const (y := (C : EReal)))
    refine ContinuousOn.comp_continuous EReal.continuousOn_toReal hmax fun p ↦ ?_
    rintro (h | h)
    · exact ne_bot_of_le (EReal.coe_ne_bot C) (le_max_right _ _) h
    · exact max_ne_top (pureSumTranslates_ne_top_of_periodic hK _ _) (EReal.coe_ne_top C) h
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall x₀ 1).prod isCompact_Icc).uniformContinuousOn_of_continuous
      hg_cont.continuousOn) ε hε
  refine ⟨δ, hδpos, fun x hball hdist t ht ↦ ?_⟩
  have hdist_p : dist (x, t) (x₀, t) < δ := by
    simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist
  linarith [(abs_lt.mp (hδ (x, t) ⟨Metric.mem_closedBall.mpr hball, ht⟩
    (x₀, t) ⟨Metric.mem_closedBall.mpr (by simp), ht⟩ hdist_p)).2]

private theorem exists_delta_singular {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hKs : ∀ j, IsSingularKernel (K j)) (B : ℝ) :
    ∃ δ > 0, ∀ j : Fin n, ∀ s ∈ Ioo (-δ) δ, K j s ≤ (B : EReal) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, one_pos, fun j ↦ Fin.elim0 j⟩
  · have : NeZero n := ⟨hn⟩
    have hδ_ex : ∀ j : Fin n, ∃ δ > 0, ∀ s ∈ Ioo (-δ) δ, K j s ≤ (B : EReal) := fun j ↦ by
      have hcont0 : Tendsto (K j) (𝓝 0) (𝓝 ⊥) := by
        have hz : K j 0 = ⊥ := hKs j; simpa [hz] using (hK j).1.continuousAt_zero.tendsto
      obtain ⟨δ, hδpos, hδ⟩ :=
        Metric.eventually_nhds_iff.mp (EReal.tendsto_nhds_bot_iff_real.mp hcont0 B)
      exact ⟨δ, hδpos, fun s hs ↦ (hδ (by simpa [Real.dist_eq, abs_lt] using hs)).le⟩
    choose δ hδpos hδ using hδ_ex
    refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
      (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδpos j, fun j s hs ↦ ?_⟩
    have hmin := Finset.inf'_le δ (Finset.mem_univ j)
    exact hδ j s ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem sum_erase_le_sumPos {n : ℕ} (BK : Fin n → ℝ) (f : Fin n → EReal)
    (hf : ∀ j, f j ≤ (BK j : EReal)) (j₀ : Fin n) :
    ∑ j ∈ Finset.univ.erase j₀, f j ≤ ((∑ j : Fin n, max (BK j) 0 : ℝ) : EReal) := by
  have h1 : ∑ j ∈ Finset.univ.erase j₀, f j ≤
      ((∑ j ∈ Finset.univ.erase j₀, max (BK j) 0 : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    exact Finset.sum_le_sum fun j _ ↦ (hf j).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  exact h1.trans (EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset _ _) fun j _ _ ↦ le_max_right _ _))

private theorem liftedArcMax_lt_top_of_bdd {n : ℕ} [NeZero n] {K : Fin n → ℝ → EReal}
    {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal)) (x : Fin n → ℝ) (k : Fin n) :
    liftedArcMax K J x k ≠ ⊤ := by
  obtain ⟨BJ, hBJ⟩ := hJ; choose BK hBK using fun j ↦ (hK j).bddAbove
  rw [liftedArcMax_def]
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (BJ + ∑ j : Fin n, BK j)) (iSup₂_le fun t _ ↦ ?_)
  rw [sumTranslates_apply, pureSumTranslates_apply]
  have hf : ∑ j : Fin n, K j (t - x j) ≤ ((∑ j : Fin n, BK j : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]; exact Finset.sum_le_sum fun j _ ↦ hBK j _
  exact (add_le_add (hBJ t) hf).trans (EReal.coe_add _ _).symm.le

private theorem lowerSemicontinuousWithinAt_liftedArcMax_of_singular {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal))
    (k : Fin n) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ liftedCyclicSimplex n) {y : EReal}
    (hy : y < liftedArcMax K J x₀ k) :
    ∀ᶠ x : liftedCyclicSimplex n in 𝓝 ⟨x₀, hx₀⟩, y < liftedArcMax K J x.val k := by
  obtain ⟨BJ, hBJ⟩ := hJ
  rw [liftedArcMax_def] at hy; simp only [lt_iSup_iff, exists_prop] at hy
  obtain ⟨t₀, ht₀, hFt₀⟩ := hy
  have hFt₀_nbot : sumTranslates K J x₀ t₀ ≠ ⊥ :=
    fun he ↦ absurd he (ne_of_gt (bot_le.trans_lt hFt₀))
  have hK_nbot : ∀ j, K j (t₀ - x₀ j) ≠ ⊥ := fun j hbot ↦ hFt₀_nbot <| by
    have hpure_bot : pureSumTranslates K x₀ t₀ = ⊥ := by
      rw [pureSumTranslates_apply,
        ← Finset.add_sum_erase Finset.univ (fun i ↦ K i (t₀ - x₀ i)) (Finset.mem_univ j), hbot]
      exact EReal.bot_add _
    rw [sumTranslates_apply, hpure_bot, EReal.add_bot]
  have ht₀_ne : ∀ j : Fin n, t₀ ≠ x₀ j := fun j heq ↦ hK_nbot j (by rw [heq, sub_self]; exact hKs j)
  have ht₀_ne_shift : t₀ ≠ x₀ 0 + 1 := fun heq ↦ hK_nbot 0 <| by
    rw [show t₀ - x₀ 0 = 0 + 1 by linarith, (hK 0).2 0]; exact hKs 0
  rw [liftedArc_def, mem_Icc] at ht₀
  have hleft_lt : x₀ k < t₀ := lt_of_le_of_ne ht₀.1 (fun heq ↦ ht₀_ne k heq.symm)
  have hright_lt : t₀ < liftedArcEnd x₀ k := by
    refine lt_of_le_of_ne ht₀.2 ?_
    rw [liftedArcEnd_def]; split_ifs <;> [exact ht₀_ne _; exact ht₀_ne_shift]
  let S := liftedCyclicSimplex n
  have hleft : ∀ᶠ x : S in 𝓝 ⟨x₀, hx₀⟩, x.val k ≤ t₀ := by
    filter_upwards [((continuous_apply k).comp continuous_subtypeVal).continuousAt.eventually
      (Iio_mem_nhds hleft_lt)] with x hx; exact hx.le
  have hright : ∀ᶠ x : S in 𝓝 ⟨x₀, hx₀⟩, t₀ ≤ liftedArcEnd x.val k := by
    filter_upwards [((continuous_liftedArcEnd k).comp
      continuous_subtypeVal).continuousAt.eventually (Ioi_mem_nhds hright_lt)] with x hx
    exact hx.le
  have hcont_F : ContinuousAt (fun x : S ↦ sumTranslates K J x.val t₀) ⟨x₀, hx₀⟩ := by
    have hpure : Continuous fun x : S ↦ pureSumTranslates K x.val t₀ :=
      (continuous_pureSumTranslates_of_periodic hK).comp
        (continuous_subtypeVal.prodMk continuous_const)
    have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
        (J t₀, pureSumTranslates K x₀ t₀) :=
      EReal.continuousAt_add (Or.inl ((hBJ t₀).trans_lt (EReal.coe_lt_top _)).ne)
        (Or.inr (pureSumTranslates_ne_top_of_periodic hK x₀ t₀))
    exact ContinuousAt.comp (f := fun x : S ↦ pureSumTranslates K x.val t₀)
      (hadd.comp (continuousAt_const.prodMk continuousAt_id)) hpure.continuousAt
  filter_upwards [hleft, hright, hcont_F (Ioi_mem_nhds hFt₀)] with x hxl hxr hxF
  exact hxF.trans_le (le_iSup₂ (f := fun t _ ↦ sumTranslates K J x.val t) t₀ ⟨hxl, hxr⟩)

private theorem upperSemicontinuousWithinAt_liftedArcMax_of_singular {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal))
    (k : Fin n) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ liftedCyclicSimplex n) {c : EReal}
    (hc : liftedArcMax K J x₀ k < c) :
    ∀ᶠ x : liftedCyclicSimplex n in 𝓝 ⟨x₀, hx₀⟩, liftedArcMax K J x.val k < c := by
  obtain ⟨BJ, hBJ⟩ := hJ; choose BK hBK using fun j ↦ (hK j).bddAbove
  have hntop := liftedArcMax_lt_top_of_bdd hK ⟨BJ, hBJ⟩ x₀ k
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact Filter.Eventually.of_forall fun x ↦
      lt_top_iff_ne_top.mpr (liftedArcMax_lt_top_of_bdd hK ⟨BJ, hBJ⟩ x.val k)
  · lift c to ℝ using ⟨hc_top, bot_lt_iff_ne_bot.mp (bot_le.trans_lt hc)⟩
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, liftedArcMax K J x₀ k < (r : EReal) ∧ r < c := by
      rcases eq_or_ne (liftedArcMax K J x₀ k) ⊥ with hbot | hnbot
      · exact ⟨c - 1, by rw [hbot]; exact EReal.bot_lt_coe _, by linarith⟩
      · set m₀ := (liftedArcMax K J x₀ k).toReal
        have hm₀_eq : (m₀ : EReal) = liftedArcMax K J x₀ k := EReal.coe_toReal hntop hnbot
        have hm₀_lt : m₀ < c := EReal.coe_lt_coe_iff.mp (hm₀_eq ▸ hc)
        exact ⟨(m₀ + c) / 2, by rw [← hm₀_eq, EReal.coe_lt_coe_iff]; linarith, by linarith⟩
    set ε := c - r; have hε : 0 < ε := sub_pos.mpr hr2
    set η := min (ε / 2) 1
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := exists_delta_trunc_pureSumTranslates_ball hK x₀
      (x₀ k - 1) (liftedArcEnd x₀ k + 1) (r - BJ - 2) η (lt_min (half_pos hε) one_pos)
    let sumPosBK : ℝ := ∑ j : Fin n, max (BK j) 0
    obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := exists_delta_singular hK hKs (r - 1 - BJ - sumPosBK)
    set δ := min 1 (min δ₁ δ₂)
    filter_upwards [Metric.ball_mem_nhds (⟨x₀, hx₀⟩ : liftedCyclicSimplex n)
      (lt_min one_pos (lt_min hδ₁pos hδ₂pos))] with x hx_ball
    have hx_dist : dist x.val x₀ < δ := hx_ball
    have hx_le1 : dist x.val x₀ ≤ 1 := (hx_dist.trans_le (min_le_left _ _)).le
    have hx_dist1 : dist x.val x₀ < δ₁ :=
      hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx_coord : ∀ j : Fin n, |x.val j - x₀ j| < δ₂ := fun j ↦ by
      simpa [Real.dist_eq] using ((dist_le_pi_dist x.val x₀ j).trans_lt hx_dist).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
    have hle : liftedArcMax K J x.val k ≤ ((r + ε / 2 : ℝ) : EReal) := by
      rw [liftedArcMax_def]; refine iSup₂_le fun t ht ↦ ?_; rw [liftedArc_def, mem_Icc] at ht
      have ht_ab : t ∈ Icc (x₀ k - 1) (liftedArcEnd x₀ k + 1) := by
        have hxk_le : x₀ k - 1 ≤ x.val k := by
          linarith [(abs_le.mp ((dist_le_pi_dist x.val x₀ k).trans hx_le1)).1]
        have hend_le : liftedArcEnd x.val k ≤ liftedArcEnd x₀ k + 1 := by
          rw [liftedArcEnd_def, liftedArcEnd_def]; split_ifs with hk
          · linarith [(abs_le.mp ((dist_le_pi_dist x.val x₀ ⟨k.val + 1, hk⟩).trans hx_le1)).2]
          · linarith [(abs_le.mp ((dist_le_pi_dist x.val x₀ 0).trans hx_le1)).2]
        exact ⟨hxk_le.trans ht.1, ht.2.trans hend_le⟩
      by_cases ht0 : t ∈ liftedArc x₀ k
      · by_cases hcut : pureSumTranslates K x.val t ≤ ((r - BJ - 1 : ℝ) : EReal)
        · exact (add_le_add (hBJ t) hcut).trans
            (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith)
        · push Not at hcut
          have hfx_le := pureSum_le_of_trunc_diff (pureSumTranslates_ne_top_of_periodic hK x.val t)
            (pureSumTranslates_ne_top_of_periodic hK x₀ t) hcut rfl (min_le_right _ _)
            (hδ₁ x.val hx_le1 hx_dist1 t ht_ab)
          have hF0_le : sumTranslates K J x₀ t ≤ (r : EReal) :=
            (le_iSup₂ (f := fun s _ ↦ sumTranslates K J x₀ s) t ht0 |>.trans_eq
              (liftedArcMax_def K J x₀ k).symm).trans hr1.le
          calc sumTranslates K J x.val t
              = J t + pureSumTranslates K x.val t := sumTranslates_apply _ _ _ _
            _ ≤ J t + (pureSumTranslates K x₀ t + (η : EReal)) := add_le_add le_rfl hfx_le
            _ = sumTranslates K J x₀ t + (η : EReal) := by rw [sumTranslates_apply, add_assoc]
            _ ≤ (r : EReal) + (η : EReal) := add_le_add hF0_le le_rfl
            _ ≤ ((r + ε / 2 : ℝ) : EReal) := by
                rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith [min_le_left (ε / 2) 1]
      · rw [liftedArc_def, mem_Icc, not_and_or, not_le, not_le] at ht0
        have hbad_j : ∃ j : Fin n, K j (t - x.val j) ≤ ((r - 1 - BJ - sumPosBK : ℝ) : EReal) := by
          rcases ht0 with hlt_left | hgt_right
          · have := abs_lt.mp (hx_coord k); exact ⟨k, hδ₂ k _ ⟨by linarith, by linarith⟩⟩
          · rw [liftedArcEnd_def] at ht hgt_right; split_ifs at ht hgt_right with hk
            · have := abs_lt.mp (hx_coord ⟨k.val + 1, hk⟩)
              exact ⟨⟨k.val + 1, hk⟩, hδ₂ _ _ ⟨by linarith, by linarith⟩⟩
            · have := abs_lt.mp (hx_coord 0)
              have hper : K 0 (t - x.val 0) = K 0 (t - x.val 0 - 1) := by
                simpa [sub_add_cancel] using (hK 0).2 (t - x.val 0 - 1)
              exact ⟨0, by rw [hper]; exact hδ₂ 0 _ ⟨by linarith, by linarith⟩⟩
        obtain ⟨j₀, hj₀⟩ := hbad_j
        have hsum_le : pureSumTranslates K x.val t ≤ ((r - 1 - BJ : ℝ) : EReal) := by
          rw [pureSumTranslates_apply,
            ← Finset.add_sum_erase Finset.univ (fun j ↦ K j (t - x.val j)) (Finset.mem_univ j₀)]
          exact (add_le_add hj₀ (sum_erase_le_sumPos BK (fun j ↦ K j (t - x.val j))
            (fun j ↦ hBK j _) j₀)).trans (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith)
        exact (add_le_add (hBJ t) hsum_le).trans
          (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith [hε])
    exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith))

/-- When all $1$-periodic kernels $K_1, \dots, K_n$ are singular and $J$ is globally bounded
above, every lifted arc maximum `liftedArcMax K J · k` is continuous on `liftedCyclicSimplex n`. -/
theorem continuousOn_liftedArcMax_of_singular {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal))
    (k : Fin n) :
    ContinuousOn (fun x ↦ liftedArcMax K J x k) (liftedCyclicSimplex n) := by
  intro x₀ hx₀; rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx₀]
  change Tendsto (fun x : liftedCyclicSimplex n ↦ liftedArcMax K J x.val k)
    (𝓝 ⟨x₀, hx₀⟩) (𝓝 (liftedArcMax K J x₀ k))
  rw [tendsto_order]
  exact ⟨fun _ hy ↦ lowerSemicontinuousWithinAt_liftedArcMax_of_singular hK hKs hJ k hx₀ hy,
    fun _ hc ↦ upperSemicontinuousWithinAt_liftedArcMax_of_singular hK hKs hJ k hx₀ hc⟩

private theorem continuousOn_finset_inf'_ereal {ι X : Type*} [TopologicalSpace X]
    {s : Set X} (t : Finset ι) (ht : t.Nonempty) {f : ι → X → EReal}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ t.inf' ht (fun i ↦ f i x)) s := by
  classical
  induction t using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty ht)
  | @insert a u ha ih =>
    by_cases hu : u.Nonempty
    · have hcons : (fun x ↦ (insert a u).inf' ht (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (u.inf' hu (fun i ↦ f i x)) := by
        ext x; exact Finset.inf'_insert hu (f := fun i ↦ f i x)
      rw [hcons]; exact (hf a (Finset.mem_insert_self a u)).inf
        (ih hu fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have hu_empty : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      subst hu_empty; simpa using hf a (Finset.mem_singleton_self a)

/-- When all $1$-periodic kernels $K_1, \dots, K_n$ are singular and $J$ is globally bounded
above, `liftedMaxInf K J` is continuous on `liftedCyclicSimplex n`. -/
theorem continuousOn_liftedMaxInf_of_singular {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal)) :
    ContinuousOn (liftedMaxInf K J) (liftedCyclicSimplex n) := by
  have heq : liftedMaxInf K J = fun x ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin n ↦ liftedArcMax K J x k) := by
    ext x; rw [liftedMaxInf_def, Finset.inf'_eq_inf, Finset.inf_univ_eq_iInf]
  rw [heq]
  exact continuousOn_finset_inf'_ereal Finset.univ Finset.univ_nonempty
    fun k _ ↦ continuousOn_liftedArcMax_of_singular hK hKs hJ k

/-! ### Torus arc maxima and maximin regularity -/

private theorem exists_cut_index_of_mem_closedTorusSimplex {n : ℕ} [NeZero n]
    {y : Fin n → UnitAddCircle} (hy : y ∈ closedTorusSimplex n) {c : UnitAddCircle}
    (hc : ∀ j : Fin n, y j ≠ c) :
    ∃ j₀ : Fin n, ∀ k : Fin n, k ≠ j₀ → torusCutInv c (y k) ≤ torusCutInv c (y (k + 1)) := by
  obtain ⟨x, hx, hxy⟩ := mem_closedTorusSimplex_iff.mp hy
  let c₀ : ℝ := torusLift0 c; let m : ℤ := ⌊x 0 - c₀⌋
  let z : Fin n → ℝ := fun j ↦ x j - (m : ℝ) - c₀
  have hmono_x := (mem_liftedCyclicSimplex_iff.mp hx).1
  have hmono_z : Monotone z := fun i j hij ↦ sub_le_sub_right (sub_le_sub_right (hmono_x hij) _) _
  have hwrap : z ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤ z 0 + 1 := by
    have h := (mem_liftedCyclicSimplex_iff.mp hx).2 (NeZero.pos n)
    have h0 : (⟨0, NeZero.pos n⟩ : Fin n) = 0 := rfl
    rw [h0] at h; dsimp [z]; linarith
  have hz_ne_int : ∀ j : Fin n, ∀ k : ℤ, z j ≠ (k : ℝ) := fun j k heq ↦ hc j <| by
    have hmk : (((m + k : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m + k, by simp⟩
    rw [← hxy j, show x j = c₀ + ((m + k : ℤ) : ℝ) by dsimp [z] at heq; push_cast; linarith,
      QuotientAddGroup.mk_add, coe_torusLift0, hmk, add_zero]
  have hz0_eq : z 0 = Int.fract (x 0 - c₀) := by dsimp [z, m]; rw [Int.fract]; ring
  have hz0_pos : 0 < z 0 := hz0_eq ▸ lt_of_le_of_ne (Int.fract_nonneg (x 0 - c₀))
    (by simpa [hz0_eq] using (hz_ne_int 0 0).symm)
  have hz0_lt1 : z 0 < 1 := hz0_eq ▸ Int.fract_lt_one (x 0 - c₀)
  have hu_eq : ∀ j : Fin n, ∀ q : ℤ, z j ∈ Ioo (q : ℝ) ((q : ℝ) + 1) →
      torusCutInv c (y j) = z j - (q : ℝ) := fun j q hj ↦ by
    have hcut : torusCut c (z j - (q : ℝ)) = y j := by
      have hmq : (((m + q : ℤ) : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m + q, by simp⟩
      rw [torusCut_apply, ← hxy j, ← coe_torusLift0 c]
      change ((z j - (q : ℝ) : ℝ) : UnitAddCircle) + (c₀ : UnitAddCircle) = (x j : UnitAddCircle)
      rw [← QuotientAddGroup.mk_add,
        show z j - (q : ℝ) + c₀ = x j - ((m + q : ℤ) : ℝ) by dsimp [z]; push_cast; ring,
        QuotientAddGroup.mk_sub, hmq, sub_zero]
    rw [← hcut, torusCutInv_torusCut ⟨by linarith [hj.1], by linarith [hj.2]⟩]
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  by_cases hlast : z last < 1
  · refine ⟨last, fun k hk ↦ ?_⟩
    have hk_lt : k.val + 1 < n := by
      have := k.isLt; have hne : k.val ≠ n - 1 := fun heq ↦ hk (Fin.ext heq); omega
    have hk1 : k + 1 = ⟨k.val + 1, hk_lt⟩ := by ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk_lt]
    have h_in : ∀ j : Fin n, z j ∈ Ioo ((0 : ℤ) : ℝ) ((0 : ℤ) + 1) := fun j ↦ by
      have := hmono_z (Fin.zero_le j)
      have := hmono_z (Fin.le_def.mpr (by have := j.isLt; dsimp [last]; omega) : j ≤ last)
      simpa using ⟨by linarith, by linarith⟩
    rw [hk1, hu_eq k 0 (h_in k), hu_eq ⟨k.val + 1, hk_lt⟩ 0 (h_in _)]
    exact sub_le_sub_right (hmono_z (Fin.le_def.mpr (by dsimp; omega))) _
  · push Not at hlast
    have h1_lt_last : 1 < z last := lt_of_le_of_ne hlast (by simpa using (hz_ne_int last 1).symm)
    let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ 1 < z j)
    let k₁ := S.min' ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_lt_last⟩⟩
    have hk₁_mem : 1 < z k₁ := (Finset.mem_filter.mp (S.min'_mem _)).2
    have hk₁_pos : 0 < k₁.val := by
      by_contra h0
      have hk0 : k₁ = 0 := Fin.ext (by have : (0 : Fin n).val = 0 := rfl; omega)
      rw [hk0] at hk₁_mem; linarith
    let j₀ : Fin n := ⟨k₁.val - 1, by have := k₁.isLt; omega⟩
    have hj₀_lt : z j₀ < 1 := by
      have hj₀_not : j₀ ∉ S := fun hmem ↦ by
        have : k₁.val ≤ j₀.val := Fin.le_def.mp (S.min'_le j₀ hmem); dsimp [j₀] at this; omega
      rw [Finset.mem_filter] at hj₀_not; push Not at hj₀_not
      exact lt_of_le_of_ne (hj₀_not (Finset.mem_univ _)) (by simpa using hz_ne_int j₀ 1)
    have hu_low : ∀ j : Fin n, j.val < k₁.val → torusCutInv c (y j) = z j := fun j hj ↦ by
      simpa using hu_eq j 0 (by
        have := hmono_z (Fin.zero_le j)
        have := hmono_z (Fin.le_def.mpr (by dsimp [j₀]; omega) : j ≤ j₀)
        simpa using ⟨by linarith, by linarith⟩)
    have hu_high : ∀ j : Fin n, k₁.val ≤ j.val → torusCutInv c (y j) = z j - 1 := fun j hj ↦ by
      simpa using hu_eq j 1 (by
        have := hmono_z (Fin.le_def.mpr hj : k₁ ≤ j)
        have := hmono_z (Fin.le_def.mpr (by have := j.isLt; dsimp [last]; omega) : j ≤ last)
        norm_num; exact ⟨by linarith, by linarith⟩)
    refine ⟨j₀, fun k hk ↦ ?_⟩
    rcases lt_trichotomy k.val j₀.val with hlt | heq | hgt
    · have hk1_lt : k.val + 1 < n := by have := j₀.isLt; dsimp [j₀] at hlt ⊢; omega
      have hk1 : k + 1 = ⟨k.val + 1, hk1_lt⟩ := by ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk1_lt]
      rw [hk1, hu_low k (by dsimp [j₀] at hlt; omega),
        hu_low ⟨k.val + 1, hk1_lt⟩ (by dsimp [j₀] at hlt ⊢; omega)]
      exact hmono_z (Fin.le_def.mpr (by dsimp; omega))
    · exact absurd (Fin.ext heq) hk
    · have hge : k₁.val ≤ k.val := by dsimp [j₀] at hgt; omega
      by_cases hk1_lt : k.val + 1 < n
      · have hk1 : k + 1 = ⟨k.val + 1, hk1_lt⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk1_lt]
        rw [hk1, hu_high k hge, hu_high ⟨k.val + 1, hk1_lt⟩ (by dsimp; omega)]
        exact sub_le_sub_right (hmono_z (Fin.le_def.mpr (by dsimp; omega))) _
      · have hk1 : k + 1 = 0 := by
          ext; simp [Fin.val_add, show k.val + 1 = n by have := k.isLt; omega]
        rw [hk1, hu_high k hge, hu_low 0 hk₁_pos]
        have := hmono_z (Fin.le_def.mpr (by have := k.isLt; dsimp [last]; omega) : k ≤ last)
        linarith

private theorem exists_succ_ne_of_not_mem_diag {n : ℕ} [NeZero n] {y₀ : Fin n → UnitAddCircle}
    (hnd : y₀ ∉ torusDiag n) : ∃ k₀ : Fin n, y₀ k₀ ≠ y₀ (k₀ + 1) := by
  by_contra h; push Not at h; apply hnd
  have hconst : ∀ m : ℕ, ∀ hm : m < n, y₀ ⟨m, hm⟩ = y₀ 0 := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; have hm0 : m < n := by omega
      have hstep := h ⟨m, hm0⟩
      rw [show (⟨m, hm0⟩ : Fin n) + 1 = ⟨m + 1, hm⟩ from by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]] at hstep
      exact hstep.symm.trans (ih hm0)
  exact fun i j ↦ by rw [show i = ⟨i.val, i.isLt⟩ from Fin.ext rfl,
    show j = ⟨j.val, j.isLt⟩ from Fin.ext rfl, hconst i.val i.isLt, hconst j.val j.isLt]

private theorem mem_liftedCyclicSimplex_of_cut_drop {n : ℕ} [NeZero n] (c : UnitAddCircle)
    (k₀ : Fin n) {y : Fin n → UnitAddCircle} (hy_ne : ∀ j : Fin n, y j ≠ c)
    (hk₀_cut : ∀ k : Fin n, k ≠ k₀ → torusCutInv c (y k) ≤ torusCutInv c (y (k + 1))) :
    (fun j ↦ (if k₀.val < j.val then torusCutInv c (y j) else torusCutInv c (y j) - 1) +
      torusLift0 c) ∈ liftedCyclicSimplex n := by
  have hu_Ioo : ∀ j : Fin n, torusCutInv c (y j) ∈ Ioo (0 : ℝ) 1 := fun j ↦
    ⟨lt_of_le_of_ne (torusCutInv_mem_Ico c (y j)).1 fun h0 ↦ hy_ne j (by
      rw [← torusCut_torusCutInv c (y j), ← h0, torusCut_apply, AddCircle.coe_zero, zero_add]),
      (torusCutInv_mem_Ico c (y j)).2⟩
  rw [mem_liftedCyclicSimplex_iff]
  refine ⟨monotone_fin_of_step fun a ha ↦ ?_, fun hn ↦ ?_⟩
  · have ha1 : a + 1 = ⟨a.val + 1, ha⟩ := by ext; simp [Fin.val_add, Nat.mod_eq_of_lt ha]
    rcases lt_trichotomy a.val k₀.val with hlt | _ | hgt
    · have hle := hk₀_cut a (fun h ↦ absurd (congrArg Fin.val h) hlt.ne); rw [ha1] at hle
      simp only [show ¬ (k₀.val < a.val) by omega,
        show ¬ (k₀.val < (⟨a.val + 1, ha⟩ : Fin n).val) by dsimp; omega, ↓reduceIte]; linarith
    · simp only [show ¬ (k₀.val < a.val) by omega,
        show k₀.val < (⟨a.val + 1, ha⟩ : Fin n).val by dsimp; omega, ↓reduceIte]
      linarith [(hu_Ioo a).2, (hu_Ioo ⟨a.val + 1, ha⟩).1]
    · have hle := hk₀_cut a (fun h ↦ absurd (congrArg Fin.val h) hgt.ne'); rw [ha1] at hle
      simp only [hgt, show k₀.val < (⟨a.val + 1, ha⟩ : Fin n).val by dsimp; omega, ↓reduceIte]
      linarith
  · let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have h0 : (⟨0, hn⟩ : Fin n) = 0 := rfl
    rcases eq_or_lt_of_le (by have := k₀.isLt; omega : k₀.val ≤ n - 1) with _ | _
    · have h1 : ¬ (k₀.val < n - 1) := by omega
      simp only [h1, Nat.not_lt_zero, ↓reduceIte, h0]
      linarith [(hu_Ioo last).2, (hu_Ioo 0).1]
    · have hle := hk₀_cut last (fun h ↦ absurd (congrArg Fin.val h) (by dsimp [last]; omega))
      rw [show last + 1 = 0 from by
        ext; simp [Fin.val_add, last, show n - 1 + 1 = n by omega]] at hle
      have h1 : k₀.val < n - 1 := by omega
      simp only [h1, Nat.not_lt_zero, ↓reduceIte, h0]
      linarith

private theorem exists_local_lift_of_not_mem_diag {n : ℕ} [NeZero n]
    {y₀ : Fin n → UnitAddCircle} (hy₀ : y₀ ∈ closedTorusSimplex n) (hnd : y₀ ∉ torusDiag n) :
    ∃ (W : Set (Fin n → UnitAddCircle)) (lift : (Fin n → UnitAddCircle) → (Fin n → ℝ)),
      W ∈ 𝓝 y₀ ∧ ContinuousAt lift y₀ ∧
        ∀ y ∈ W ∩ closedTorusSimplex n,
          y ∉ torusDiag n ∧ lift y ∈ liftedCyclicSimplex n ∧
            ∀ j : Fin n, (lift y j : UnitAddCircle) = y j := by
  have hn2 : 1 < n := by
    by_contra hle; apply hnd; intro i j
    exact congrArg y₀ (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  obtain ⟨k₀, hk₀⟩ := exists_succ_ne_of_not_mem_diag hnd
  obtain ⟨z₀, hz₀, hzy₀⟩ := mem_closedTorusSimplex_iff.mp hy₀
  have hmono := (mem_liftedCyclicSimplex_iff.mp hz₀).1
  have hwrap : z₀ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤ z₀ 0 + 1 := by
    simpa using (mem_liftedCyclicSimplex_iff.mp hz₀).2 (NeZero.pos n)
  have hne_coe : (z₀ k₀ : UnitAddCircle) ≠ (liftedArcEnd z₀ k₀ : UnitAddCircle) := by
    rw [coe_liftedArcEnd, hzy₀ k₀, hzy₀ (k₀ + 1)]; exact hk₀
  have hlt_arc : z₀ k₀ < liftedArcEnd z₀ k₀ :=
    lt_of_le_of_ne (le_liftedArcEnd_of_mem hz₀ k₀) fun heq ↦ hne_coe (by rw [heq])
  have hlt_len : liftedArcEnd z₀ k₀ - z₀ k₀ < 1 := by
    refine lt_of_le_of_ne (liftedArcEnd_sub_le_one_of_mem hz₀ k₀) fun heq ↦ hne_coe ?_
    rw [show liftedArcEnd z₀ k₀ = z₀ k₀ + 1 by linarith, QuotientAddGroup.mk_add,
      AddCircle.coe_period (1 : ℝ), add_zero]
  let c_lift : ℝ := (z₀ k₀ + liftedArcEnd z₀ k₀) / 2
  let c : UnitAddCircle := (c_lift : UnitAddCircle)
  let z_shift : Fin n → ℝ := fun j ↦ if k₀.val < j.val then z₀ j else z₀ j + 1
  have hc_mid : z₀ k₀ < c_lift ∧ c_lift < liftedArcEnd z₀ k₀ :=
    ⟨by dsimp [c_lift]; linarith, by dsimp [c_lift]; linarith⟩
  have hz_shift_Ioo : ∀ j : Fin n, z_shift j ∈ Ioo c_lift (c_lift + 1) := fun j ↦ by
    have hend_le : liftedArcEnd z₀ k₀ ≤ z₀ 0 + 1 := by
      rw [liftedArcEnd_def]; split_ifs with h
      · exact (hmono (Fin.le_def.mpr (by dsimp; omega) :
          ⟨k₀.val + 1, h⟩ ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)).trans hwrap
      · exact le_rfl
    dsimp [z_shift]; split_ifs with hjk
    · have hk₀_lt : k₀.val + 1 < n := by have := j.isLt; omega
      have h1 : liftedArcEnd z₀ k₀ ≤ z₀ j := by
        rw [liftedArcEnd_def]; split_ifs
        exact hmono (Fin.le_def.mpr (by dsimp; omega))
      have h2 := (hmono (Fin.le_def.mpr (by have := j.isLt; dsimp; omega) :
        j ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)).trans hwrap
      have h3 := hmono (Fin.zero_le k₀)
      exact ⟨by linarith [hc_mid.2], by linarith [hc_mid.1]⟩
    · have h1 := hmono (Fin.zero_le j)
      have h2 := hmono (Fin.le_def.mpr (by omega) : j ≤ k₀)
      exact ⟨by linarith [hc_mid.2], by linarith [hc_mid.1]⟩
  have hu₀_eq : ∀ j : Fin n, torusCutInv c (y₀ j) = z_shift j - c_lift := fun j ↦ by
    have hIoo := hz_shift_Ioo j
    have hcut : torusCut c (z_shift j - c_lift) = y₀ j := by
      rw [torusCut_apply, ← hzy₀ j]
      have hz_coe : (z_shift j : UnitAddCircle) = (z₀ j : UnitAddCircle) := by
        dsimp [z_shift]; split_ifs
        · rfl
        · rw [QuotientAddGroup.mk_add, AddCircle.coe_period (1 : ℝ), add_zero]
      change ((z_shift j - c_lift : ℝ) : UnitAddCircle) + (c_lift : UnitAddCircle) =
        (z₀ j : UnitAddCircle)
      rw [QuotientAddGroup.mk_sub, sub_add_cancel, hz_coe]
    rw [← hcut, torusCutInv_torusCut ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩]
  have hy₀_ne_c : ∀ j : Fin n, y₀ j ≠ c := fun j heq ↦ by
    have h0 : torusCutInv c (y₀ j) = 0 := by
      rw [heq]; have hcut : torusCut c 0 = c := by simp [torusCut_apply]
      nth_rw 2 [← hcut]; exact torusCutInv_torusCut (left_mem_Ico.mpr zero_lt_one)
    rw [hu₀_eq j] at h0; linarith [(hz_shift_Ioo j).1]
  have h1v : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt hn2
  have hz_k1 : z_shift (k₀ + 1) = liftedArcEnd z₀ k₀ := by
    dsimp [z_shift]; rw [liftedArcEnd_def]; split_ifs with hgt hlt hlt
    · congr 1; ext; rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hlt]
    · exfalso; rw [Fin.val_add, h1v] at hgt
      have : k₀.val + 1 = n := by have := k₀.isLt; omega
      rw [this, Nat.mod_self] at hgt; omega
    · exfalso; have hk1v : (k₀ + 1).val = k₀.val + 1 := by
        rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hlt]
      omega
    · rw [show k₀ + 1 = 0 from Fin.ext (by
        rw [Fin.val_add, h1v]; simp [show k₀.val + 1 = n by have := k₀.isLt; omega])]
  have hu₀_drop : torusCutInv c (y₀ (k₀ + 1)) < torusCutInv c (y₀ k₀) := by
    rw [hu₀_eq (k₀ + 1), hu₀_eq k₀, hz_k1]
    have hz_k0 : z_shift k₀ = z₀ k₀ + 1 := by dsimp [z_shift]; simp
    rw [hz_k0]; linarith
  let W : Set (Fin n → UnitAddCircle) :=
    {y | (∀ j : Fin n, y j ≠ c) ∧ torusCutInv c (y (k₀ + 1)) < torusCutInv c (y k₀)}
  let lift : (Fin n → UnitAddCircle) → (Fin n → ℝ) := fun y j ↦
    (if k₀.val < j.val then torusCutInv c (y j) else torusCutInv c (y j) - 1) + torusLift0 c
  refine ⟨W, lift, ?_, ?_, ?_⟩
  · have hW1 : {y : Fin n → UnitAddCircle | ∀ j, y j ≠ c} ∈ 𝓝 y₀ := by
      have heq : {y : Fin n → UnitAddCircle | ∀ j, y j ≠ c} =
          ⋂ j : Fin n, (fun y : Fin n → UnitAddCircle ↦ y j) ⁻¹' {c}ᶜ := by ext y; simp
      rw [heq]
      exact IsOpen.mem_nhds (isOpen_iInter_of_finite fun j ↦
        isOpen_compl_singleton.preimage (continuous_apply j)) (by simpa using hy₀_ne_c)
    have hcont_k1 := (continuousAt_torusCutInv (hy₀_ne_c (k₀ + 1))).comp
      (f := fun y : Fin n → UnitAddCircle ↦ y (k₀ + 1)) (continuous_apply (k₀ + 1)).continuousAt
    have hcont_k0 := (continuousAt_torusCutInv (hy₀_ne_c k₀)).comp
      (f := fun y : Fin n → UnitAddCircle ↦ y k₀) (continuous_apply k₀).continuousAt
    exact Filter.inter_mem hW1 ((hcont_k1.prodMk hcont_k0).eventually
      (isOpen_lt continuous_fst continuous_snd |>.mem_nhds hu₀_drop))
  · refine continuousAt_pi.mpr fun j ↦ ?_; dsimp [lift]; split_ifs
    · exact ((continuousAt_torusCutInv (hy₀_ne_c j)).comp
        (f := fun y : Fin n → UnitAddCircle ↦ y j)
        (continuous_apply j).continuousAt).add continuousAt_const
    · exact (((continuousAt_torusCutInv (hy₀_ne_c j)).comp
        (f := fun y : Fin n → UnitAddCircle ↦ y j)
        (continuous_apply j).continuousAt).sub continuousAt_const).add continuousAt_const
  · rintro y ⟨⟨hy_ne, hy_drop⟩, hy_mem⟩
    have hnd_y : y ∉ torusDiag n := fun hd ↦ by
      have := hd (k₀ + 1) k₀; rw [this] at hy_drop; exact lt_irrefl _ hy_drop
    obtain ⟨j₀, hj₀⟩ := exists_cut_index_of_mem_closedTorusSimplex hy_mem hy_ne
    have hk₀_cut : ∀ k : Fin n, k ≠ k₀ → torusCutInv c (y k) ≤ torusCutInv c (y (k + 1)) :=
      (by by_contra hne; exact absurd (hj₀ k₀ (Ne.symm hne)) hy_drop.not_ge : j₀ = k₀) ▸ hj₀
    refine ⟨hnd_y, mem_liftedCyclicSimplex_of_cut_drop c k₀ hy_ne hk₀_cut, fun j ↦ ?_⟩
    · dsimp [lift]; split_ifs
      · change ((torusCutInv c (y j) : ℝ) : UnitAddCircle) +
          ((torusLift0 c : ℝ) : UnitAddCircle) = y j
        rw [coe_torusLift0]; exact torusCut_torusCutInv c (y j)
      · change ((torusCutInv c (y j) - 1 : ℝ) : UnitAddCircle) +
          ((torusLift0 c : ℝ) : UnitAddCircle) = y j
        rw [QuotientAddGroup.mk_sub, AddCircle.coe_period (1 : ℝ), sub_zero, coe_torusLift0]
        exact torusCut_torusCutInv c (y j)

private theorem continuousWithinAt_torusArcMax_of_local_lift {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hJ_per : Function.Periodic J 1) (k : Fin n)
    (hcont_lift : ContinuousOn (fun x ↦ liftedArcMax K J x k) (liftedCyclicSimplex n))
    {y₀ : Fin n → UnitAddCircle} (hy₀ : y₀ ∈ closedTorusSimplex n) (hnd₀ : y₀ ∉ torusDiag n) :
    ContinuousWithinAt (fun y ↦ torusArcMax K J y k) (closedTorusSimplex n \ torusDiag n) y₀ := by
  obtain ⟨W, lift, hW, hcont, hprop⟩ := exists_local_lift_of_not_mem_diag hy₀ hnd₀
  have hp₀ := hprop y₀ ⟨mem_of_mem_nhds hW, hy₀⟩
  have hcomp : ContinuousWithinAt (fun y ↦ liftedArcMax K J (lift y) k)
      (W ∩ (closedTorusSimplex n \ torusDiag n)) y₀ :=
    (hcont_lift (lift y₀) hp₀.2.1).comp (hcont.continuousWithinAt)
      (fun y hy ↦ (hprop y ⟨hy.1, hy.2.1⟩).2.1)
  have hcomp' := hcomp.mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds hW) self_mem_nhdsWithin)
  refine hcomp'.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds hW, self_mem_nhdsWithin] with y hyW hyS
    have hp := hprop y ⟨hyW, hyS.1⟩
    have heq := liftedArcMax_eq_torusArcMax (fun j ↦ (hK j).2) hJ_per hp.2.1
      (Or.inr (by rw [funext hp.2.2]; exact hp.1)) k
    rw [funext hp.2.2] at heq; exact heq.symm
  · have heq := liftedArcMax_eq_torusArcMax (fun j ↦ (hK j).2) hJ_per hp₀.2.1
      (Or.inr (by rw [funext hp₀.2.2]; exact hp₀.1)) k
    rw [funext hp₀.2.2] at heq; exact heq.symm

/-- If $K_1, \dots, K_n$ are $1$-periodic kernels and $J$ is $1$-periodic and upper
semicontinuous (with $J < \top$), then every `torusArcMax K J · k` is upper semicontinuous on
`closedTorusSimplex n \ torusDiag n`. -/
theorem upperSemicontinuousOn_torusArcMax_of_upperSemicontinuousOn {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hJ_per : Function.Periodic J 1) (hJ_top : ∀ t, J t ≠ ⊤)
    (hJ : UpperSemicontinuous J) (k : Fin n) :
    UpperSemicontinuousOn (fun y ↦ torusArcMax K J y k) (closedTorusSimplex n \ torusDiag n) := by
  intro y₀ ⟨hy₀, hnd₀⟩ c hc
  obtain ⟨W, lift, hW, hcont, hprop⟩ := exists_local_lift_of_not_mem_diag hy₀ hnd₀
  have hp₀ := hprop y₀ ⟨mem_of_mem_nhds hW, hy₀⟩
  have heq_y₀ : torusArcMax K J y₀ k = liftedArcMax K J (lift y₀) k := by
    have h := liftedArcMax_eq_torusArcMax (fun j ↦ (hK j).2) hJ_per hp₀.2.1
      (Or.inr (by rw [funext hp₀.2.2]; exact hp₀.1)) k
    rw [funext hp₀.2.2] at h; exact h.symm
  change torusArcMax K J y₀ k < c at hc; rw [heq_y₀] at hc
  have husc := upperSemicontinuousOn_liftedArcMax_of_upperSemicontinuousOn hK hJ_top hJ k
    (lift y₀) hp₀.2.1 c hc
  have hwithin : Tendsto lift (𝓝[closedTorusSimplex n \ torusDiag n] y₀)
      (𝓝[liftedCyclicSimplex n] (lift y₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousWithinAt, by
      filter_upwards [nhdsWithin_le_nhds hW, self_mem_nhdsWithin] with y hyW hyS
      exact (hprop y ⟨hyW, hyS.1⟩).2.1⟩
  filter_upwards [hwithin husc, nhdsWithin_le_nhds hW, self_mem_nhdsWithin] with y hy_lt hyW hyS
  have hp := hprop y ⟨hyW, hyS.1⟩
  have h := liftedArcMax_eq_torusArcMax (fun j ↦ (hK j).2) hJ_per hp.2.1
    (Or.inr (by rw [funext hp.2.2]; exact hp.1)) k
  rw [funext hp.2.2] at h; rwa [← h]

/-- If $K_1, \dots, K_n$ are $1$-periodic kernels and $J$ is $1$-periodic and extended continuous
(with $J < \top$), then every `torusArcMax K J · k` is continuous on
`closedTorusSimplex n \ torusDiag n`. -/
theorem continuousOn_torusArcMax_of_continuous {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hJ_per : Function.Periodic J 1) (hJ_top : ∀ t, J t ≠ ⊤)
    (hJ : Continuous J) (k : Fin n) :
    ContinuousOn (fun y ↦ torusArcMax K J y k) (closedTorusSimplex n \ torusDiag n) :=
  fun _ ⟨hy₀, hnd₀⟩ ↦ continuousWithinAt_torusArcMax_of_local_lift hK hJ_per k
    (continuousOn_liftedArcMax_of_continuous hK hJ_top hJ k) hy₀ hnd₀

/-- When all $1$-periodic kernels $K_1, \dots, K_n$ are singular and $J$ is $1$-periodic and
globally bounded above, every `torusArcMax K J · k` is continuous on
`closedTorusSimplex n \ torusDiag n`. -/
theorem continuousOn_torusArcMax_of_singular {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ_per : Function.Periodic J 1)
    (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal)) (k : Fin n) :
    ContinuousOn (fun y ↦ torusArcMax K J y k) (closedTorusSimplex n \ torusDiag n) :=
  fun _ ⟨hy₀, hnd₀⟩ ↦ continuousWithinAt_torusArcMax_of_local_lift hK hJ_per k
    (continuousOn_liftedArcMax_of_singular hK hKs hJ k) hy₀ hnd₀

private theorem exists_cut_lift_of_one {K : Fin 1 → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, Function.Periodic (K j) 1) (hJ_per : Function.Periodic J 1)
    (y₀ : Fin 1 → UnitAddCircle) (k : Fin 1) :
    ∃ lift : (Fin 1 → UnitAddCircle) → (Fin 1 → ℝ),
      ContinuousAt lift y₀ ∧ (∀ y, lift y ∈ liftedCyclicSimplex 1) ∧
        (∀ y, torusArcMax K J y k = liftedArcMax K J (lift y) k) := by
  let half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have hhalf : half ≠ 0 := fun h0 ↦ by
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp h0
    norm_num at this
  let c : UnitAddCircle := y₀ 0 + half
  have hy₀_ne : y₀ 0 ≠ c := fun h ↦ hhalf (add_eq_left.mp h.symm)
  let lift : (Fin 1 → UnitAddCircle) → (Fin 1 → ℝ) :=
    fun y _ ↦ torusCutInv c (y 0) + torusLift0 c
  have hmem : ∀ y, lift y ∈ liftedCyclicSimplex 1 := fun y ↦ by
    rw [mem_liftedCyclicSimplex_iff]
    exact ⟨fun i j _ ↦ by rw [Subsingleton.elim i j], fun _ ↦ by dsimp [lift]; linarith⟩
  refine ⟨lift, continuousAt_pi.mpr fun _ ↦ ((continuousAt_torusCutInv hy₀_ne).comp
    (f := fun y : Fin 1 → UnitAddCircle ↦ y 0) (continuous_apply 0).continuousAt).add
    continuousAt_const, hmem, fun y ↦ ?_⟩
  have hy_lift : (fun j ↦ (lift y j : UnitAddCircle)) = y := by
    ext j; rw [Subsingleton.elim j 0]
    change ((torusCutInv c (y 0) : ℝ) : UnitAddCircle) + ((torusLift0 c : ℝ) : UnitAddCircle) = y 0
    rw [coe_torusLift0]; exact torusCut_torusCutInv c (y 0)
  have h := liftedArcMax_eq_torusArcMax hK hJ_per (hmem y) (Or.inl rfl) k
  rw [hy_lift] at h; exact h.symm

/-- For $n = 1$, if $K_0$ is a $1$-periodic kernel and $J$ is $1$-periodic and upper
semicontinuous (with $J < \top$), then `torusArcMax K J · k` is upper semicontinuous on
`closedTorusSimplex 1`. -/
theorem upperSemicontinuousOn_torusArcMax_of_one {K : Fin 1 → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hJ_per : Function.Periodic J 1)
    (hJ_top : ∀ t, J t ≠ ⊤) (hJ : UpperSemicontinuous J) (k : Fin 1) :
    UpperSemicontinuousOn (fun y ↦ torusArcMax K J y k) (closedTorusSimplex 1) := by
  intro y₀ _ c hc
  obtain ⟨lift, hcont, hmem, heq⟩ := exists_cut_lift_of_one (fun j ↦ (hK j).2) hJ_per y₀ k
  change torusArcMax K J y₀ k < c at hc; rw [heq y₀] at hc
  have husc := upperSemicontinuousOn_liftedArcMax_of_upperSemicontinuousOn hK hJ_top hJ k
    (lift y₀) (hmem y₀) c hc
  have hwithin : Tendsto lift (𝓝[closedTorusSimplex 1] y₀) (𝓝[liftedCyclicSimplex 1] (lift y₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousWithinAt, Filter.Eventually.of_forall hmem⟩
  filter_upwards [hwithin husc] with y hy_lt; rwa [heq y]

/-- For $n = 1$, if $K_0$ is a $1$-periodic kernel and $J$ is $1$-periodic and extended continuous
(with $J < \top$), then `torusArcMax K J · k` is continuous on `closedTorusSimplex 1`. -/
theorem continuousOn_torusArcMax_of_one_of_continuous {K : Fin 1 → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hJ_per : Function.Periodic J 1)
    (hJ_top : ∀ t, J t ≠ ⊤) (hJ : Continuous J) (k : Fin 1) :
    ContinuousOn (fun y ↦ torusArcMax K J y k) (closedTorusSimplex 1) := by
  intro y₀ _
  obtain ⟨lift, hcont, hmem, heq⟩ := exists_cut_lift_of_one (fun j ↦ (hK j).2) hJ_per y₀ k
  exact ((continuousOn_liftedArcMax_of_continuous hK hJ_top hJ k (lift y₀) (hmem y₀)).comp
    hcont.continuousWithinAt (fun y _ ↦ hmem y)).congr (fun y _ ↦ heq y) (heq y₀)

/-- For $n = 1$, if $K_0$ is a singular $1$-periodic kernel and $J$ is $1$-periodic and globally
bounded above, then `torusArcMax K J · k` is continuous on `closedTorusSimplex 1`. -/
theorem continuousOn_torusArcMax_of_one_of_singular {K : Fin 1 → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hJ_per : Function.Periodic J 1) (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal)) (k : Fin 1) :
    ContinuousOn (fun y ↦ torusArcMax K J y k) (closedTorusSimplex 1) := by
  intro y₀ _
  obtain ⟨lift, hcont, hmem, heq⟩ := exists_cut_lift_of_one (fun j ↦ (hK j).2) hJ_per y₀ k
  exact ((continuousOn_liftedArcMax_of_singular hK hKs hJ k (lift y₀) (hmem y₀)).comp
    hcont.continuousWithinAt (fun y _ ↦ hmem y)).congr (fun y _ ↦ heq y) (heq y₀)

private theorem torusArcMax_zero_of_mem_diag {n : ℕ} [NeZero n] {K : Fin n → ℝ → EReal}
    (J : ℝ → EReal) (hn : n ≠ 1) (hKs : ∀ j, IsSingularKernel (K j))
    {y : Fin n → UnitAddCircle} (hy : y ∈ torusDiag n) :
    torusArcMax K J y 0 = ⊥ := by
  rw [torusArcMax_def, torusArc_of_mem_diag hn hy (by dsimp; omega), iSup_singleton,
    torusSumTranslates_apply, torusPureSumTranslates_apply]
  have h0_bot : torusFun (K 0) (y 0 - y 0) = ⊥ := by
    rw [sub_self, torusFun_def, torusLift0_zero]; exact hKs 0
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ torusFun (K j) (y 0 - y j)) (Finset.mem_univ 0),
    h0_bot, EReal.bot_add, EReal.add_bot]

private theorem continuousWithinAt_torusMaxInf_of_mem_diag {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal))
    (hn1 : n ≠ 1) {y₀ : Fin n → UnitAddCircle} (hy₀ : y₀ ∈ closedTorusSimplex n)
    (hnd : y₀ ∈ torusDiag n) :
    ContinuousWithinAt (torusMaxInf K J) (closedTorusSimplex n) y₀ := by
  have hy₀_bot : torusMaxInf K J y₀ = ⊥ := by
    rw [torusMaxInf_def]
    exact le_bot_iff.mp ((iInf_le _ 0).trans_eq (torusArcMax_zero_of_mem_diag J hn1 hKs hnd))
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hy₀]
  let S := closedTorusSimplex n
  change Tendsto (fun y : S ↦ torusMaxInf K J y.val) (𝓝 ⟨y₀, hy₀⟩) (𝓝 (torusMaxInf K J y₀))
  rw [hy₀_bot, tendsto_order]
  refine ⟨fun _ ha ↦ False.elim (not_lt_of_ge bot_le ha), fun b hb ↦ ?_⟩
  obtain ⟨R, _, hR2⟩ := EReal.exists_between_coe_real hb
  obtain ⟨BJ, hBJ⟩ := hJ; choose BK hBK using fun j ↦ (hK j).1.bddAbove_Icc
  let sumPosBK : ℝ := ∑ j : Fin n, max (BK j) 0
  obtain ⟨δ, hδpos, hδ⟩ := exists_delta_singular hK hKs (R - 1 - BJ - sumPosBK)
  let ε : ℝ := min (δ / 2) (1 / 4)
  let a : UnitAddCircle := y₀ 0; let c : UnitAddCircle := a + ((1 / 2 : ℝ) : UnitAddCircle)
  have hhalf_ne : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := fun h0 ↦ by
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp h0
    norm_num at this
  have hcut_a : torusCutInv c a = 1 / 2 := by
    have hcut : torusCut c (1 / 2 : ℝ) = a := by
      rw [torusCut_apply]; dsimp [c]
      rw [add_left_comm, ← QuotientAddGroup.mk_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        AddCircle.coe_period (1 : ℝ), add_zero]
    rw [← hcut, torusCutInv_torusCut (by norm_num : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1)]
  have hne_c : ∀ j : Fin n, y₀ j ≠ c := fun j heq ↦
    hhalf_ne (add_eq_left.mp ((hnd j 0 ▸ heq).symm))
  have hnear : ∀ᶠ y : S in 𝓝 ⟨y₀, hy₀⟩,
      ∀ j : Fin n, torusCutInv c (y.val j) ∈ Ioo (1 / 2 - ε) (1 / 2 + ε) := by
    rw [eventually_all]; intro j
    have hcont_j := (continuousAt_torusCutInv (hne_c j)).comp
      (f := fun y : S ↦ y.val j)
      (((continuous_apply j).comp continuous_subtypeVal).continuousAt (x := ⟨y₀, hy₀⟩))
    have hεpos : 0 < ε := lt_min (half_pos hδpos) (by norm_num)
    exact hcont_j.eventually (isOpen_Ioo.mem_nhds (by
      change torusCutInv c (y₀ j) ∈ Ioo (1 / 2 - ε) (1 / 2 + ε)
      rw [hnd j 0, hcut_a]; exact ⟨by linarith, by linarith⟩))
  filter_upwards [hnear] with y hy_near
  by_cases hyd : y.val ∈ torusDiag n
  · have hy_bot : torusMaxInf K J y.val = ⊥ := by
      rw [torusMaxInf_def]
      exact le_bot_iff.mp ((iInf_le _ 0).trans_eq (torusArcMax_zero_of_mem_diag J hn1 hKs hyd))
    rw [hy_bot]; exact (EReal.bot_lt_coe R).trans hR2
  · have hy_ne_c : ∀ j : Fin n, y.val j ≠ c := fun j heq ↦ by
      have h0 : torusCutInv c (y.val j) = 0 := by
        rw [heq]; have hcut : torusCut c 0 = c := by simp [torusCut_apply]
        nth_rw 2 [← hcut]; exact torusCutInv_torusCut (left_mem_Ico.mpr zero_lt_one)
      linarith [(hy_near j).1, min_le_right (δ / 2) (1 / 4 : ℝ)]
    obtain ⟨j₀, hj₀⟩ := exists_cut_index_of_mem_closedTorusSimplex y.property hy_ne_c
    have hn2 : 1 < n := by have := NeZero.pos n; omega
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ j₀ := by
      by_cases hj : j₀ = 0
      · exact ⟨⟨1, hn2⟩, fun heq ↦ absurd (congrArg Fin.val (heq.trans hj)) (by simp)⟩
      · exact ⟨0, Ne.symm hj⟩
    set s₀ := torusCutInv c (y.val (k + 1)) - torusCutInv c (y.val k)
    have hs₀_nonneg : 0 ≤ s₀ := sub_nonneg.mpr (hj₀ k hk)
    have hs₀_lt : s₀ < 2 * ε := by dsimp [s₀]; linarith [(hy_near k).1, (hy_near (k + 1)).2]
    have h2ε_le : 2 * ε ≤ δ := by dsimp [ε]; linarith [min_le_left (δ / 2) (1 / 4 : ℝ)]
    have h2ε_half : 2 * ε ≤ 1 / 2 := by dsimp [ε]; linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]
    have hs₀_Ico : s₀ ∈ Ico (0 : ℝ) 1 := ⟨hs₀_nonneg, by linarith⟩
    have hcut_s₀ : torusCut (y.val k) s₀ = y.val (k + 1) := by
      have hyk : ((torusCutInv c (y.val k) : ℝ) : UnitAddCircle) + c =
          (y : Fin n → UnitAddCircle) k := by
        simpa [torusCut_apply] using torusCut_torusCutInv c (y.val k)
      have hyk1 : ((torusCutInv c (y.val (k + 1)) : ℝ) : UnitAddCircle) + c =
          (y : Fin n → UnitAddCircle) (k + 1) := by
        simpa [torusCut_apply] using torusCut_torusCutInv c (y.val (k + 1))
      calc torusCut (y.val k) s₀
          = (((torusCutInv c (y.val (k + 1)) : ℝ) : UnitAddCircle) -
              ((torusCutInv c (y.val k) : ℝ) : UnitAddCircle)) +
              (y : Fin n → UnitAddCircle) k := by
            rw [torusCut_apply]; dsimp [s₀]
        _ = (((torusCutInv c (y.val (k + 1)) : ℝ) : UnitAddCircle) -
              ((torusCutInv c (y.val k) : ℝ) : UnitAddCircle)) +
              (((torusCutInv c (y.val k) : ℝ) : UnitAddCircle) + c) := by
            congr 1; exact hyk.symm
        _ = ((torusCutInv c (y.val (k + 1)) : ℝ) : UnitAddCircle) + c := by abel
        _ = y.val (k + 1) := hyk1
    have hinv_s₀ : torusCutInv (y.val k) (y.val (k + 1)) = s₀ := by
      rw [← hcut_s₀, torusCutInv_torusCut hs₀_Ico]
    have harc_le : torusArcMax K J y.val k ≤ (R : EReal) := by
      rw [torusArcMax_def, torusArc_of_not_mem_diag hn1 hyd k, torusClosedArc_def, hinv_s₀]
      refine iSup₂_le fun t ht ↦ ?_; obtain ⟨s, hs, rfl⟩ := ht
      have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
      have hlift : torusLift0 (torusCut (y.val k) s - y.val k) = s := by
        rw [torusCut_apply, add_sub_cancel_right]; exact torusLift0_coe_of_mem hs_Ico
      rw [torusSumTranslates_apply, torusPureSumTranslates_apply]
      have hk_le : torusFun (K k) (torusCut (y.val k) s - y.val k) ≤
          ((R - 1 - BJ - sumPosBK : ℝ) : EReal) := by
        rw [torusFun_def, hlift]; exact hδ k s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hrest := sum_erase_le_sumPos BK
        (fun j ↦ torusFun (K j) (torusCut (y.val k) s - y.val j))
        (fun j ↦ by
          rw [torusFun_def]; have hIco := torusLift0_mem_Ico (torusCut (y.val k) s - y.val j)
          exact hBK j _ ⟨by linarith [hIco.1], hIco.2.le⟩) k
      have hsum_le : (∑ j : Fin n, torusFun (K j) (torusCut (y.val k) s - y.val j)) ≤
          ((R - 1 - BJ : ℝ) : EReal) := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ torusFun (K j) (torusCut (y.val k) s - y.val j)) (Finset.mem_univ k)]
        exact (add_le_add hk_le hrest).trans
          (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith)
      have hJ_le : torusFun J (torusCut (y.val k) s) ≤ (BJ : EReal) := by
        rw [torusFun_def]; exact hBJ _
      exact (add_le_add hJ_le hsum_le).trans
        (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith)
    exact ((by rw [torusMaxInf_def]; exact iInf_le _ k :
      torusMaxInf K J y.val ≤ torusArcMax K J y.val k).trans harc_le).trans_lt hR2

/-- When all $1$-periodic kernels $K_1, \dots, K_n$ are singular and $J$ is $1$-periodic and
globally bounded above, `torusMaxInf K J` is continuous on all of `closedTorusSimplex n`
(including at the diagonal `torusDiag n` when $n \ge 2$). -/
theorem continuousOn_torusMaxInf_of_singular {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ_per : Function.Periodic J 1)
    (hJ : ∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal)) :
    ContinuousOn (torusMaxInf K J) (closedTorusSimplex n) := by
  intro y₀ hy₀
  by_cases hn1 : n = 1
  · subst hn1
    have heq : torusMaxInf K J = fun y ↦ torusArcMax K J y 0 := by
      ext y; rw [torusMaxInf_def, iInf_unique, Subsingleton.elim default 0]
    rw [heq]; exact continuousOn_torusArcMax_of_one_of_singular hK hKs hJ_per hJ 0 y₀ hy₀
  · by_cases hnd : y₀ ∉ torusDiag n
    · have heq : torusMaxInf K J = fun y ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun k : Fin n ↦ torusArcMax K J y k) := by
        ext y; rw [torusMaxInf_def, Finset.inf'_eq_inf, Finset.inf_univ_eq_iInf]
      have hcont_off : ContinuousWithinAt (torusMaxInf K J)
          (closedTorusSimplex n \ torusDiag n) y₀ := by
        rw [heq]
        exact continuousOn_finset_inf'_ereal Finset.univ Finset.univ_nonempty
          (fun k _ ↦ continuousOn_torusArcMax_of_singular hK hKs hJ_per hJ k) y₀ ⟨hy₀, hnd⟩
      have hopen : (torusDiag n)ᶜ ∈ 𝓝 y₀ := (isClosed_torusDiag n).isOpen_compl.mem_nhds hnd
      exact hcont_off.mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hopen))
    · push Not at hnd
      exact continuousWithinAt_torusMaxInf_of_mem_diag hK hKs hJ hn1 hy₀ hnd

/-- If $y \in \overline{L}$ and every torus arc maximum $m_k^*(y)$ is $> -\infty$ for singular
kernels $K_1, \dots, K_n$, then $y$ belongs to the open torus simplex $L$. -/
theorem mem_openTorusSimplex_of_forall_torusArcMax_ne_bot {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} (hKs : ∀ j, IsSingularKernel (K j))
    {y : Fin n → UnitAddCircle} (hy : y ∈ closedTorusSimplex n)
    (hne : ∀ k : Fin n, torusArcMax K J y k ≠ ⊥) :
    y ∈ openTorusSimplex n := by
  by_cases hn1 : n = 1
  · subst hn1; obtain ⟨x, _, hxy⟩ := mem_closedTorusSimplex_iff.mp hy
    refine mem_openTorusSimplex_iff.mpr ⟨x, ?_, hxy⟩; rw [mem_openLiftedCyclicSimplex_iff]
    exact ⟨fun i j hij ↦ absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _),
      fun _ ↦ by linarith⟩
  · have hnd : y ∉ torusDiag n := fun hd ↦ hne 0 (torusArcMax_zero_of_mem_diag J hn1 hKs hd)
    obtain ⟨x, hx, hxy⟩ := mem_closedTorusSimplex_iff.mp hy
    refine mem_openTorusSimplex_iff.mpr ⟨x, ?_, hxy⟩
    have hmono := (mem_liftedCyclicSimplex_iff.mp hx).1
    have hwrap : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤ x 0 + 1 := by
      simpa using (mem_liftedCyclicSimplex_iff.mp hx).2 (NeZero.pos n)
    have harc_bot : ∀ k : Fin n, y k = y (k + 1) → torusArcMax K J y k = ⊥ := fun k heq ↦ by
      rw [torusArcMax_def, torusArc_of_not_mem_diag hn1 hnd k, torusClosedArc_def, ← heq]
      have hcut0 : torusCutInv (y k) (y k) = 0 := by
        have hcut : torusCut (y k) 0 = y k := by simp [torusCut_apply]
        nth_rw 2 [← hcut]; exact torusCutInv_torusCut (left_mem_Ico.mpr zero_lt_one)
      rw [hcut0, Icc_self, image_singleton, show torusCut (y k) 0 = y k by simp [torusCut_apply],
        iSup_singleton, torusSumTranslates_apply, torusPureSumTranslates_apply]
      have hk_bot : torusFun (K k) (y k - y k) = ⊥ := by
        rw [sub_self, torusFun_def, torusLift0_zero]; exact hKs k
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ torusFun (K j) (y k - y j))
        (Finset.mem_univ k), hk_bot, EReal.bot_add, EReal.add_bot]
    rw [mem_openLiftedCyclicSimplex_iff]
    refine ⟨hmono.strictMono_of_injective fun i j hij ↦ ?_, fun hn ↦ ?_⟩
    · by_contra hne_ij
      wlog hij_lt : i < j
      · exact this hKs hy hne hn1 hnd x hx hxy hmono hwrap harc_bot j i hij.symm
          (Ne.symm hne_ij) (lt_of_le_of_ne (not_lt.mp hij_lt) (Ne.symm hne_ij))
      have hi_lt : i.val + 1 < n := by have := j.isLt; have : i.val < j.val := hij_lt; omega
      let i1 : Fin n := ⟨i.val + 1, hi_lt⟩
      have hi_le := hmono (Fin.le_def.mpr (by dsimp [i1]; omega) : i ≤ i1)
      have hi1_le := hmono (Fin.le_def.mpr (by
        have : i.val < j.val := hij_lt; dsimp [i1]; omega) : i1 ≤ j)
      have hi1_eq : i + 1 = i1 := by ext; simp [Fin.val_add, i1, Nat.mod_eq_of_lt hi_lt]
      exact hne i (harc_bot i (by rw [hi1_eq, ← hxy i, ← hxy i1, show x i = x i1 by linarith]))
    · refine lt_of_le_of_ne (by simpa using hwrap) fun heq ↦ ?_
      let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      have hlast1 : last + 1 = ⟨0, hn⟩ := by
        ext; simp [Fin.val_add, last, show n - 1 + 1 = n by omega]
      exact hne last (harc_bot last (by
        rw [hlast1, ← hxy last, ← hxy ⟨0, hn⟩, heq, QuotientAddGroup.mk_add,
          AddCircle.coe_period (1 : ℝ), add_zero]))

end SumOfTranslates
