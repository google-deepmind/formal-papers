/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.SuslinBaire
public import Mathlib.Order.PiLex

import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.MetricSpace.CantorScheme
import TauCeti.Topology.Baire.Mycielski
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.Instances.CantorSpace
import TauCeti.Topology.Perfect

/-!
# Galvin's Pair-Partition Theorem on Cantor Space

This module formalizes Galvin's pair-partition (homogeneity) theorem for symmetric relations on
Cantor space `ℕ → Bool` equipped with the lexicographic order `Lex (ℕ → Bool)`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Complement homeomorphism and topology of the lexicographic order**:
   the bitwise complement involution `Descriptive.cantorComplHomeomorph : (ℕ → Bool) ≃ₜ (ℕ → Bool)`
   reverses the lexicographic order (`Descriptive.toLex_cantorComplHomeomorph_lt_iff`), and the
   strict lexicographic order relation `{p : (ℕ → Bool) × (ℕ → Bool) | toLex p.1 < toLex p.2}`
   is open and measurable (`Descriptive.isOpen_toLex_lt`, `Descriptive.measurableSet_toLex_lt`).
2. **Lexicographically order-preserving Cantor selection**:
   every continuous injection `ψ : (ℕ → Bool) → (ℕ → Bool)` admits a continuous self-map
   `e : (ℕ → Bool) → (ℕ → Bool)` such that `toLex ∘ ψ ∘ e ∘ ofLex` is strictly monotone
   (`Descriptive.exists_strictMono_toLex_comp_of_continuous_injective`), constructed via a
   `CantorScheme` of word cylinders.
3. **Galvin's pair-partition theorem**:
   for every symmetric Baire-measurable relation `A ⊆ (ℕ → Bool) × (ℕ → Bool)` there exists a
   continuous lexicographically order-preserving (hence injective) map
   `φ : (ℕ → Bool) → (ℕ → Bool)` such that either all distinct pairs `(φ x, φ y)` belong to `A`
   or all distinct pairs `(φ x, φ y)` lie outside `A`
   (`Descriptive.galvin_partition_of_baireMeasurableSet`). By Marczewski's theorem and Borel
   measurability, the same holds for analytic and Borel symmetric relations
   (`Descriptive.galvin_partition_of_analyticSet`, `Descriptive.galvin_partition_of_measurableSet`).
4. **Sharpness**:
   failure of homogeneity without symmetry on `{p | toLex p.1 < toLex p.2}`
   (`Descriptive.not_galvin_partition_of_asymmetric`), and failure without Baire measurability via
   intertwining `toLex` with a well-ordering of `ℕ → Bool`
   (`Descriptive.not_galvin_partition_without_baireMeasurable`).

## Main definitions

- `Descriptive.cantorComplHomeomorph`: the bitwise complement involution homeomorphism
  `(ℕ → Bool) ≃ₜ (ℕ → Bool)`.

## Main results

- `Descriptive.cantorComplHomeomorph_def`, `Descriptive.cantorComplHomeomorph_apply`,
  `Descriptive.cantorComplHomeomorph_symm`, `Descriptive.toLex_cantorComplHomeomorph_lt_iff`:
  coordinate, involution, and lexicographic order-reversal laws for `cantorComplHomeomorph`.
- `Descriptive.isOpen_toLex_lt`, `Descriptive.measurableSet_toLex_lt`: openness and Borel
  measurability of `{p : (ℕ → Bool) × (ℕ → Bool) | toLex p.1 < toLex p.2}`.
- `Descriptive.exists_strictMono_toLex_comp_of_continuous_injective`: lexicographically monotone
  Cantor selection inside any continuous injection `(ℕ → Bool) → (ℕ → Bool)`.
- `Descriptive.galvin_partition_of_baireMeasurableSet`,
  `Descriptive.galvin_partition_of_analyticSet`, `Descriptive.galvin_partition_of_measurableSet`:
  Galvin's pair-partition theorem for Baire-measurable, analytic, and Borel symmetric relations on
  Cantor space.
- `Descriptive.not_galvin_partition_of_asymmetric`,
  `Descriptive.not_galvin_partition_without_baireMeasurable`: sharpness of the symmetry and
  Baire-measurability hypotheses.

## References

- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995, Theorem 19.7, `doi:10.1007/978-1-4612-4190-4`,
  `ISBN 0-387-94374-9`.
- S. Todorcevic, *Introduction to Ramsey Spaces*, Annals of Mathematics Studies, vol. 174,
  Princeton University Press, 2010, `doi:10.1515/9781400835409`.
* Elliot Glazer, *A Topological Tennenbaum Theorem*, arXiv:2311.13699 (2023) (source licensed
  under CC BY 4.0).

## Tags

descriptive set theory, Cantor space, Galvin's partition theorem, lexicographic order,
Baire property, analytic set, Cantor scheme
-/

public section

namespace Descriptive

open Set Function Filter Topology TopologicalSpace CantorScheme

section CantorComplementAndLexTopology

/-- The bitwise complement homeomorphism on Cantor space `ℕ → Bool`, mapping `r ↦ fun n ↦ !r n`. -/
@[expose]
def cantorComplHomeomorph : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun r n := !r n
  invFun r n := !r n
  left_inv r := by ext n; simp
  right_inv r := by ext n; simp
  continuous_toFun := continuous_pi fun n ↦
    continuous_of_discreteTopology.comp (continuous_apply n)
  continuous_invFun := continuous_pi fun n ↦
    continuous_of_discreteTopology.comp (continuous_apply n)

/-- Explicit function-valued unfolding of `cantorComplHomeomorph`. -/
theorem cantorComplHomeomorph_def :
    (cantorComplHomeomorph : (ℕ → Bool) → (ℕ → Bool)) = fun r n ↦ !r n :=
  rfl

/-- Pointwise coordinate evaluation of `cantorComplHomeomorph`. -/
@[simp, grind =]
theorem cantorComplHomeomorph_apply (r : ℕ → Bool) (n : ℕ) :
    cantorComplHomeomorph r n = !r n :=
  rfl

/-- `cantorComplHomeomorph` is its own inverse homeomorphism. -/
@[simp, grind =]
theorem cantorComplHomeomorph_symm : cantorComplHomeomorph.symm = cantorComplHomeomorph :=
  rfl

/-- `cantorComplHomeomorph` reverses the lexicographic order on Cantor space `ℕ → Bool`. -/
@[simp]
theorem toLex_cantorComplHomeomorph_lt_iff (x y : ℕ → Bool) :
    toLex (cantorComplHomeomorph x) < toLex (cantorComplHomeomorph y) ↔ toLex y < toLex x := by
  constructor
  · rintro ⟨i, hpre, hlt⟩
    have hi : (!x i) < (!y i) := hlt
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · have hj_eq : (!x j) = (!y j) := hpre j hj
      change y j = x j
      exact (Bool.not_inj hj_eq).symm
    · change y i < x i
      revert hi; cases x i <;> cases y i <;> decide
  · rintro ⟨i, hpre, hlt⟩
    have hi : y i < x i := hlt
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · have hj_eq : y j = x j := hpre j hj
      change (!x j) = (!y j)
      rw [hj_eq]
    · change (!x i) < (!y i)
      revert hi; cases x i <;> cases y i <;> decide

private lemma setOf_toLex_lt_eq_iUnion :
    {p : (ℕ → Bool) × (ℕ → Bool) | toLex p.1 < toLex p.2} =
      ⋃ w : List Bool, PiNat.wordCylinder (w ++ [false]) ×ˢ PiNat.wordCylinder (w ++ [true]) := by
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, mem_iUnion, mem_prod]
  constructor
  · rintro ⟨i, hpre, hlt⟩
    have hi : x i < y i := hlt
    obtain ⟨hx, hy⟩ : x i = false ∧ y i = true := by
      revert hi; cases x i <;> cases y i <;> decide
    let w : List Bool := List.ofFn fun k : Fin i ↦ x k
    refine ⟨w, ?_, ?_⟩
    · rw [PiNat.mem_wordCylinder_iff]
      intro j hj
      have hj' : j < i + 1 := by simpa [w] using hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt_i | rfl
      · rw [List.getElem_append_left (by simpa [w] using hlt_i)]
        simp [w]
      · simp [w, hx]
    · rw [PiNat.mem_wordCylinder_iff]
      intro j hj
      have hj' : j < i + 1 := by simpa [w] using hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt_i | rfl
      · rw [List.getElem_append_left (by simpa [w] using hlt_i)]
        have hxy_j : x j = y j := hpre j hlt_i
        simp [w, hxy_j]
      · simp [w, hy]
  · rintro ⟨w, hx, hy⟩
    rw [PiNat.mem_wordCylinder_iff] at hx hy
    refine ⟨w.length, fun j hj ↦ ?_, ?_⟩
    · have h1 := hx j (Nat.lt_succ_of_lt hj |>.trans_eq (by simp))
      have h2 := hy j (Nat.lt_succ_of_lt hj |>.trans_eq (by simp))
      rw [List.getElem_append_left hj] at h1 h2
      change x j = y j
      exact h1.trans h2.symm
    · have h1 : x w.length = false := by simpa using hx w.length (by simp)
      have h2 : y w.length = true := by simpa using hy w.length (by simp)
      change x w.length < y w.length
      rw [h1, h2]
      decide

/-- The strict lexicographic order relation on Cantor space is open in
`(ℕ → Bool) × (ℕ → Bool)`. -/
theorem isOpen_toLex_lt : IsOpen {p : (ℕ → Bool) × (ℕ → Bool) | toLex p.1 < toLex p.2} := by
  rw [setOf_toLex_lt_eq_iUnion]
  exact isOpen_iUnion fun w ↦
    (PiNat.isOpen_wordCylinder (w ++ [false])).prod (PiNat.isOpen_wordCylinder (w ++ [true]))

/-- The strict lexicographic order relation on Cantor space is Borel measurable in
`(ℕ → Bool) × (ℕ → Bool)`. -/
theorem measurableSet_toLex_lt :
    MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | toLex p.1 < toLex p.2} :=
  isOpen_toLex_lt.measurableSet

end CantorComplementAndLexTopology

section SchemeHelpers

private lemma exists_wordCylinder_subset_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U)
    {z : ℕ → Bool} (hz : z ∈ U) (m : ℕ) :
    ∃ u : List Bool, z ∈ PiNat.wordCylinder u ∧ PiNat.wordCylinder u ⊆ U ∧ m ≤ u.length := by
  obtain ⟨_, ⟨y, k, rfl⟩, hzy, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ Bool)).exists_subset_of_mem_open hz hU
  rw [← PiNat.mem_cylinder_iff_eq.mp hzy] at hsub
  let k' := max k m
  refine ⟨(PiNat.res z k').reverse, ?_, ?_, ?_⟩
  · rw [PiNat.wordCylinder_reverse_res]
    exact PiNat.self_mem_cylinder z k'
  · rw [PiNat.wordCylinder_reverse_res]
    exact (PiNat.cylinder_anti z (le_max_left k m)).trans hsub
  · simp [k']

private lemma firstDiff_lt_spec_of_toLex_lt {x y : ℕ → Bool} (hlt : toLex x < toLex y) :
    (∀ j < PiNat.firstDiff x y, x j = y j) ∧
      x (PiNat.firstDiff x y) < y (PiNat.firstDiff x y) := by
  rcases hlt with ⟨i, hpre, hi⟩
  have hne : x ≠ y := fun h ↦ by simp [h] at hi
  have hi_ne : x i ≠ y i := ne_of_lt hi
  have hn_le : PiNat.firstDiff x y ≤ i := by
    by_contra! h
    exact hi_ne (PiNat.apply_eq_of_lt_firstDiff h)
  have hi_le : i ≤ PiNat.firstDiff x y := by
    by_contra! h
    exact PiNat.apply_firstDiff_ne hne (hpre _ h)
  have heq : PiNat.firstDiff x y = i := le_antisymm hn_le hi_le
  rw [heq]
  exact ⟨hpre, hi⟩

/-- Section-local ultrametric on Cantor space `ℕ → Bool` inducing the product uniformity. -/
noncomputable local instance instGalvinCantorMetricSpace : MetricSpace (ℕ → Bool) :=
  PiNat.metricSpaceOfDiscreteUniformity fun _ ↦ rfl

private lemma vanishingDiam_wordCylinder (w : List Bool → List Bool)
    (hlen : ∀ l : List Bool, l.length ≤ (w l).length) :
    CantorScheme.VanishingDiam fun l ↦ PiNat.wordCylinder (w l) := by
  intro x
  have hpow : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ zero_le) fun n ↦ ?_
  refine Metric.ediam_le fun a ha b hb ↦ ?_
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [PiNat.dist_eq_of_ne hab]
    have hdiff_ge : n ≤ PiNat.firstDiff a b := by
      have hn : n ≤ (w (PiNat.res x n)).length := by
        simpa [PiNat.res_length] using hlen (PiNat.res x n)
      by_contra! hlt
      have hk := hlt.trans_le hn
      have ha_k := PiNat.mem_wordCylinder_iff.mp ha _ hk
      have hb_k := PiNat.mem_wordCylinder_iff.mp hb _ hk
      exact PiNat.apply_firstDiff_ne hab (ha_k.trans hb_k.symm)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiff_ge

private lemma inducedMap_wordCylinder_total (w : List Bool → List Bool)
    (hanti : CantorScheme.Antitone fun l ↦ PiNat.wordCylinder (w l))
    (hlen : ∀ l : List Bool, l.length ≤ (w l).length) :
    (inducedMap fun l ↦ PiNat.wordCylinder (w l)).1 = univ := by
  have hcl : ClosureAntitone fun l ↦ PiNat.wordCylinder (w l) :=
    hanti.closureAntitone fun l ↦ PiNat.isClosed_wordCylinder (w l)
  exact hcl.map_of_vanishingDiam (vanishingDiam_wordCylinder w hlen)
    fun l ↦ PiNat.wordCylinder_nonempty (w l)

private lemma continuous_inducedMap_wordCylinder (w : List Bool → List Bool)
    (hlen : ∀ l : List Bool, l.length ≤ (w l).length)
    (hdom : (inducedMap fun l ↦ PiNat.wordCylinder (w l)).1 = univ) :
    Continuous fun x ↦
      (inducedMap fun l ↦ PiNat.wordCylinder (w l)).2 ⟨x, hdom ▸ mem_univ x⟩ :=
  (vanishingDiam_wordCylinder w hlen).map_continuous.comp (continuous_id.subtype_mk _)

end SchemeHelpers

section StrictMonoCantorSelection

private lemma injective_inner_of_strictMono_toLex
    {ψ e : (ℕ → Bool) → (ℕ → Bool)} (h : StrictMono (toLex ∘ ψ ∘ e ∘ ofLex)) :
    Injective e :=
  fun _ _ hxy ↦ toLex.injective <| h.injective (by simp [Function.comp_apply, hxy])

private lemma exists_wordCylinder_split_toLex_lt
    {ψ : (ℕ → Bool) → (ℕ → Bool)} (hψc : Continuous ψ) (hψi : Injective ψ) (v : List Bool) :
    ∃ u₀ u₁ : List Bool,
      PiNat.wordCylinder u₀ ⊆ PiNat.wordCylinder v ∧
      PiNat.wordCylinder u₁ ⊆ PiNat.wordCylinder v ∧
      v.length + 1 ≤ u₀.length ∧ v.length + 1 ≤ u₁.length ∧
      ∀ a ∈ PiNat.wordCylinder u₀, ∀ b ∈ PiNat.wordCylinder u₁,
        toLex (ψ a) < toLex (ψ b) := by
  classical
  let x₀ : ℕ → Bool := PiNat.prependWord (v ++ [false]) (fun _ ↦ false)
  let x₁ : ℕ → Bool := PiNat.prependWord (v ++ [true]) (fun _ ↦ false)
  have hx₀_mem : x₀ ∈ PiNat.wordCylinder v :=
    (List.prefix_append v [false]).wordCylinder_subset (PiNat.prependWord_mem_wordCylinder _ _)
  have hx₁_mem : x₁ ∈ PiNat.wordCylinder v :=
    (List.prefix_append v [true]).wordCylinder_subset (PiNat.prependWord_mem_wordCylinder _ _)
  have hx_ne : x₀ ≠ x₁ := by
    intro heq
    have h0 : x₀ v.length = false := by
      simpa [x₀] using PiNat.prependWord_apply_of_lt (n := v.length) (w := v ++ [false])
        (x := fun _ ↦ false) (by simp)
    have h1 : x₁ v.length = true := by
      simpa [x₁] using PiNat.prependWord_apply_of_lt (n := v.length) (w := v ++ [true])
        (x := fun _ ↦ false) (by simp)
    rw [heq, h1] at h0
    exact Bool.noConfusion h0
  have hψ_ne : ψ x₀ ≠ ψ x₁ := hψi.ne hx_ne
  have htrich : toLex (ψ x₀) < toLex (ψ x₁) ∨ toLex (ψ x₁) < toLex (ψ x₀) :=
    lt_or_gt_of_ne (fun h ↦ hψ_ne (toLex.injective h))
  let z₀ : ℕ → Bool := if toLex (ψ x₀) < toLex (ψ x₁) then x₀ else x₁
  let z₁ : ℕ → Bool := if toLex (ψ x₀) < toLex (ψ x₁) then x₁ else x₀
  have hz₀_mem : z₀ ∈ PiNat.wordCylinder v := by
    by_cases h : toLex (ψ x₀) < toLex (ψ x₁) <;> simp [z₀, h, hx₀_mem, hx₁_mem]
  have hz₁_mem : z₁ ∈ PiNat.wordCylinder v := by
    by_cases h : toLex (ψ x₀) < toLex (ψ x₁) <;> simp [z₁, h, hx₀_mem, hx₁_mem]
  have hz_lt : toLex (ψ z₀) < toLex (ψ z₁) := by
    rcases htrich with h | h
    · simp [z₀, z₁, h]
    · have hnot : ¬ toLex (ψ x₀) < toLex (ψ x₁) := lt_asymm h
      simp [z₀, z₁, hnot, h]
  let n := PiNat.firstDiff (ψ z₀) (ψ z₁)
  obtain ⟨hpre, hlt_n⟩ := firstDiff_lt_spec_of_toLex_lt hz_lt
  let U₀ : Set (ℕ → Bool) :=
    PiNat.wordCylinder v ∩ ψ ⁻¹' PiNat.cylinder (ψ z₀) (n + 1)
  let U₁ : Set (ℕ → Bool) :=
    PiNat.wordCylinder v ∩ ψ ⁻¹' PiNat.cylinder (ψ z₁) (n + 1)
  have hU₀ : IsOpen U₀ :=
    (PiNat.isOpen_wordCylinder v).inter ((PiNat.isOpen_cylinder _ _ _).preimage hψc)
  have hU₁ : IsOpen U₁ :=
    (PiNat.isOpen_wordCylinder v).inter ((PiNat.isOpen_cylinder _ _ _).preimage hψc)
  obtain ⟨u₀, _, hu₀U, hu₀len⟩ :=
    exists_wordCylinder_subset_of_isOpen hU₀ ⟨hz₀_mem, PiNat.self_mem_cylinder _ _⟩
      (v.length + 1)
  obtain ⟨u₁, _, hu₁U, hu₁len⟩ :=
    exists_wordCylinder_subset_of_isOpen hU₁ ⟨hz₁_mem, PiNat.self_mem_cylinder _ _⟩
      (v.length + 1)
  refine ⟨u₀, u₁, hu₀U.trans inter_subset_left, hu₁U.trans inter_subset_left, hu₀len, hu₁len,
    fun a ha b hb ↦ ?_⟩
  have ha_cyl : ψ a ∈ PiNat.cylinder (ψ z₀) (n + 1) := (hu₀U ha).2
  have hb_cyl : ψ b ∈ PiNat.cylinder (ψ z₁) (n + 1) := (hu₁U hb).2
  refine ⟨n, fun j hj ↦ ?_, ?_⟩
  · change ψ a j = ψ b j
    rw [PiNat.mem_cylinder_iff.mp ha_cyl j (Nat.lt_succ_of_lt hj),
      PiNat.mem_cylinder_iff.mp hb_cyl j (Nat.lt_succ_of_lt hj)]
    exact hpre j hj
  · change ψ a n < ψ b n
    rw [PiNat.mem_cylinder_iff.mp ha_cyl n (Nat.lt_succ_self n),
      PiNat.mem_cylinder_iff.mp hb_cyl n (Nat.lt_succ_self n)]
    exact hlt_n

/-- Every continuous injection `ψ : (ℕ → Bool) → (ℕ → Bool)` admits a continuous map
`e : (ℕ → Bool) → (ℕ → Bool)` such that `toLex ∘ ψ ∘ e ∘ ofLex` is strictly monotone on the
lexicographic order `Lex (ℕ → Bool)`. -/
theorem exists_strictMono_toLex_comp_of_continuous_injective
    {ψ : (ℕ → Bool) → (ℕ → Bool)} (hψc : Continuous ψ) (hψi : Injective ψ) :
    ∃ e : (ℕ → Bool) → (ℕ → Bool), Continuous e ∧ StrictMono (toLex ∘ ψ ∘ e ∘ ofLex) := by
  classical
  -- Step 1: Choose for each word `v` two extensions `u₀ v, u₁ v` separating `ψ` in `toLex`.
  choose u₀ u₁ hu₀_sub hu₁_sub hu₀_len hu₁_len h_ord using
    exists_wordCylinder_split_toLex_lt hψc hψi
  let w : List Bool → List Bool := List.rec [] fun b _ wl ↦ if b then u₁ wl else u₀ wl
  have hw_false (l : List Bool) : w (false :: l) = u₀ (w l) := rfl
  have hw_true (l : List Bool) : w (true :: l) = u₁ (w l) := rfl
  have hlen : ∀ l : List Bool, l.length ≤ (w l).length := by
    intro l
    induction l with
    | nil => simp [w]
    | cons b l ih =>
      cases b
      · exact (Nat.succ_le_succ ih).trans (hu₀_len (w l))
      · exact (Nat.succ_le_succ ih).trans (hu₁_len (w l))
  -- Step 2: Build the Cantor scheme `W l = wordCylinder (w l)` and its continuous induced map `e`.
  let W : List Bool → Set (ℕ → Bool) := fun l ↦ PiNat.wordCylinder (w l)
  have hanti : CantorScheme.Antitone W := by
    intro l b
    cases b
    · simpa [W, hw_false] using hu₀_sub (w l)
    · simpa [W, hw_true] using hu₁_sub (w l)
  have hdom : (inducedMap W).1 = univ := inducedMap_wordCylinder_total w hanti hlen
  let e : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ (inducedMap W).2 ⟨x, hdom ▸ mem_univ x⟩
  refine ⟨e, continuous_inducedMap_wordCylinder w hlen hdom, fun x y hxy ↦ ?_⟩
  -- Step 3: At the first differing bit `m` of `x` and `y`, apply `h_ord` on `(w (res x m))`.
  let x' : ℕ → Bool := ofLex x
  let y' : ℕ → Bool := ofLex y
  change toLex (ψ (e x')) < toLex (ψ (e y'))
  have hxy' : toLex x' < toLex y' := hxy
  obtain ⟨hpre, hlt_m⟩ := firstDiff_lt_spec_of_toLex_lt hxy'
  let m := PiNat.firstDiff x' y'
  have hm_lt : x' m < y' m := hlt_m
  obtain ⟨hx_m, hy_m⟩ : x' m = false ∧ y' m = true := by
    revert hm_lt; cases x' m <;> cases y' m <;> decide
  have hres_eq : PiNat.res x' m = PiNat.res y' m :=
    PiNat.res_eq_res.mpr fun j hj ↦ hpre j hj
  have hmem_x : e x' ∈ W (false :: PiNat.res x' m) := by
    have hm := map_mem (A := W) ⟨x', hdom ▸ mem_univ x'⟩ (m + 1)
    dsimp only at hm
    rwa [PiNat.res_succ, hx_m] at hm
  have hmem_y : e y' ∈ W (true :: PiNat.res x' m) := by
    have hm := map_mem (A := W) ⟨y', hdom ▸ mem_univ y'⟩ (m + 1)
    dsimp only at hm
    rwa [PiNat.res_succ, hy_m, ← hres_eq] at hm
  exact h_ord (w (PiNat.res x' m)) _ hmem_x _ hmem_y

end StrictMonoCantorSelection

section GalvinPartition

private lemma exists_dense_open_iInter_subset_compl {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsMeagre S) :
    ∃ D : ℕ → Set X, (∀ m, IsOpen (D m)) ∧ (∀ m, Dense (D m)) ∧ ⋂ m, D m ⊆ Sᶜ := by
  obtain ⟨T, hTo, hTd, hTc, hT⟩ := mem_residual_iff.mp hS
  obtain ⟨D, hD⟩ := (hTc.insert univ).exists_eq_range (insert_nonempty _ _)
  have hDT (m : ℕ) : D m = univ ∨ D m ∈ T := by
    rw [← mem_insert_iff, hD]
    exact mem_range_self m
  refine ⟨D, fun m ↦ ?_, fun m ↦ ?_, fun x hx ↦ hT fun s hs ↦ ?_⟩
  · rcases hDT m with h | h
    exacts [h ▸ isOpen_univ, hTo _ h]
  · rcases hDT m with h | h
    exacts [h ▸ dense_univ, hTd _ h]
  · obtain ⟨m, rfl⟩ : s ∈ range D := hD ▸ mem_insert_of_mem _ hs
    exact mem_iInter.mp hx m

private lemma split_wordCylinder_in_open {O' : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hO' : IsOpen O') {u : List Bool}
    (hne : (O' ∩ (PiNat.wordCylinder u ×ˢ PiNat.wordCylinder u)).Nonempty) :
    ∃ W₀ W₁ : Set (ℕ → Bool),
      IsOpen W₀ ∧ IsOpen W₁ ∧ W₀.Nonempty ∧ W₁.Nonempty ∧
      W₀ ⊆ PiNat.wordCylinder u ∧ W₁ ⊆ PiNat.wordCylinder u ∧
      Disjoint W₀ W₁ ∧ W₀ ×ˢ W₁ ⊆ O' := by
  obtain ⟨⟨p, q⟩, hO'pq, hpu, hqu⟩ := hne
  have hopen_inter : IsOpen (O' ∩ (PiNat.wordCylinder u ×ˢ PiNat.wordCylinder u)) :=
    hO'.inter ((PiNat.isOpen_wordCylinder u).prod (PiNat.isOpen_wordCylinder u))
  obtain ⟨U₀, U₁, hU₀, hU₁, hpU₀, hqU₁, hsub⟩ :=
    isOpen_prod_iff.mp hopen_inter p q ⟨hO'pq, hpu, hqu⟩
  have hsub_O' : U₀ ×ˢ U₁ ⊆ O' := hsub.trans inter_subset_left
  have hsub_cyl : U₀ ×ˢ U₁ ⊆ PiNat.wordCylinder u ×ˢ PiNat.wordCylinder u :=
    hsub.trans inter_subset_right
  have hpq_distinct : ∃ p' q' : ℕ → Bool, p' ≠ q' ∧ p' ∈ U₀ ∧ q' ∈ U₁ := by
    by_cases hpq : p = q
    · subst hpq
      have hU_open : IsOpen (U₀ ∩ U₁) := hU₀.inter hU₁
      obtain ⟨q', hq'mem, hq'ne⟩ :=
        (𝓝[≠] p).nonempty_of_mem (sdiff_mem_nhdsWithin_compl (hU_open.mem_nhds ⟨hpU₀, hqU₁⟩) {p})
      exact ⟨p, q', Ne.symm hq'ne, hpU₀, hq'mem.2⟩
    · exact ⟨p, q, hpq, hpU₀, hqU₁⟩
  obtain ⟨p', q', hne', hp'U₀, hq'U₁⟩ := hpq_distinct
  obtain ⟨V₀, V₁, hV₀, hV₁, hp'V₀, hq'V₁, hdisj⟩ := t2_separation hne'
  refine ⟨U₀ ∩ V₀, U₁ ∩ V₁, hU₀.inter hV₀, hU₁.inter hV₁, ⟨p', hp'U₀, hp'V₀⟩,
    ⟨q', hq'U₁, hq'V₁⟩, ?_, ?_, hdisj.mono inter_subset_right inter_subset_right,
    (prod_mono inter_subset_left inter_subset_left).trans hsub_O'⟩
  · exact inter_subset_left.trans fun a ha ↦ (hsub_cyl (mk_mem_prod ha hq'U₁)).1
  · exact inter_subset_left.trans fun b hb ↦ (hsub_cyl (mk_mem_prod hp'U₀ hb)).2

private lemma galvin_step {O' : Set ((ℕ → Bool) × (ℕ → Bool))} (hO'o : IsOpen O')
    (hO'sym : ∀ x y, (x, y) ∈ O' → (y, x) ∈ O')
    (hO'ne : ∀ u : List Bool, (O' ∩ (PiNat.wordCylinder u ×ˢ PiNat.wordCylinder u)).Nonempty)
    {D : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hDo : ∀ m, IsOpen (D m)) (hDd : ∀ m, Dense (D m))
    (j : ℕ) (w : List Bool → List Bool) :
    ∃ w' : List Bool → List Bool,
      (∀ l : List Bool, l.length = j + 1 → j + 1 ≤ (w' l).length) ∧
      (∀ (l : List Bool) (b : Bool), l.length = j →
        PiNat.wordCylinder (w' (b :: l)) ⊆ PiNat.wordCylinder (w l)) ∧
      (∀ l : List Bool, l.length = j →
        Disjoint (PiNat.wordCylinder (w' (false :: l))) (PiNat.wordCylinder (w' (true :: l)))) ∧
      (∀ l : List Bool, l.length = j →
        PiNat.wordCylinder (w' (false :: l)) ×ˢ PiNat.wordCylinder (w' (true :: l)) ⊆ O' ∧
        PiNat.wordCylinder (w' (true :: l)) ×ˢ PiNat.wordCylinder (w' (false :: l)) ⊆ O') ∧
      ∀ m ≤ j, ∀ t : Fin 2 → List Bool, Injective t → (∀ i, (t i).length = j + 1) →
        univ.pi (fun i ↦ PiNat.wordCylinder (w' (t i))) ⊆
          Homeomorph.finTwoArrow ⁻¹' D m := by
  classical
  -- Step 1: Split each parent word cylinder inside `O'` into disjoint open sets `W₀ l, W₁ l`.
  choose W₀ W₁ hW₀o hW₁o hW₀ne hW₁ne hW₀sub hW₁sub hWdisj hWO' using
    fun l : List Bool ↦ split_wordCylinder_in_open hO'o (hO'ne (w l))
  let I := {l : List Bool // l.length = j + 1}
  have : Finite I := (List.finite_length_eq Bool (j + 1)).to_subtype
  let V : I → Set (ℕ → Bool) := fun l ↦
    if l.val.headI then W₁ l.val.tail else W₀ l.val.tail
  have hVo (l : I) : IsOpen (V l) := by
    by_cases h : l.val.headI <;> simp [V, h, hW₀o, hW₁o]
  have hVne (l : I) : (V l).Nonempty := by
    by_cases h : l.val.headI <;> simp [V, h, hW₀ne, hW₁ne]
  -- Step 2: Simultaneously shrink `V` so all distinct pairs of length-(j + 1) words land in `D m`.
  let e_pair : (Fin 2 → ℕ → Bool) ≃ₜ (ℕ → Bool) × (ℕ → Bool) := Homeomorph.finTwoArrow
  obtain ⟨U, hUo, hUne, hUV, hUD⟩ := TauCeti.exists_forall_univ_pi_subset hVo hVne
    (κ := fun _ : Fin (j + 1) ↦ Fin 2) (U := fun m ↦ e_pair ⁻¹' D m.val)
    (fun m ↦ (hDo m.val).preimage e_pair.continuous)
    (fun m ↦ (hDd m.val).preimage e_pair.isOpenMap)
  -- Step 3: Refine each `U l` to a word cylinder of length at least `j + 1`.
  have hcyl_of_I (l : I) : ∃ u : List Bool,
      PiNat.wordCylinder u ⊆ U l ∧ j + 1 ≤ u.length := by
    obtain ⟨z, hz⟩ := hUne l
    obtain ⟨u, _, huU, hulen⟩ := exists_wordCylinder_subset_of_isOpen (hUo l) hz (j + 1)
    exact ⟨u, huU, hulen⟩
  choose u huU hulen using hcyl_of_I
  let w' : List Bool → List Bool := fun l ↦ if h : l.length = j + 1 then u ⟨l, h⟩ else []
  have hw'_sub (l : List Bool) (hl : l.length = j + 1) :
      PiNat.wordCylinder (w' l) ⊆ U ⟨l, hl⟩ := by
    simpa [w', hl] using huU ⟨l, hl⟩
  have hw'_V (l : List Bool) (b : Bool) (hl : l.length = j) :
      PiNat.wordCylinder (w' (b :: l)) ⊆ if b then W₁ l else W₀ l := by
    have hl' : (b :: l).length = j + 1 := by simp [hl]
    exact (hw'_sub (b :: l) hl').trans (hUV ⟨b :: l, hl'⟩)
  refine ⟨w', fun l hl ↦ ?_, fun l b hl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_,
    fun m hm t ht htl ↦ ?_⟩
  · simpa [w', hl] using hulen ⟨l, hl⟩
  · cases b
    · exact (hw'_V l false hl).trans (hW₀sub l)
    · exact (hw'_V l true hl).trans (hW₁sub l)
  · exact (hWdisj l).mono (by simpa using hw'_V l false hl) (by simpa using hw'_V l true hl)
  · have hsub₀₁ :
        PiNat.wordCylinder (w' (false :: l)) ×ˢ PiNat.wordCylinder (w' (true :: l)) ⊆ O' :=
      (prod_mono (by simpa using hw'_V l false hl) (by simpa using hw'_V l true hl)).trans (hWO' l)
    refine ⟨hsub₀₁, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact hO'sym b a (hsub₀₁ ⟨hb, ha⟩)
  · have hpi := hUD ⟨m, Nat.lt_succ_of_le hm⟩ (fun i ↦ ⟨t i, htl i⟩)
      fun i i' hii' ↦ ht (congrArg Subtype.val hii')
    exact (pi_mono fun i _ ↦ hw'_sub (t i) (htl i)).trans hpi

private lemma galvin_case_dense {A : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hsym : ∀ x y, (x, y) ∈ A → (y, x) ∈ A) (hA : BaireMeasurableSet A)
    (hnmeagre : ∀ w : List Bool, ¬ IsMeagre (A ∩ (PiNat.wordCylinder w ×ˢ PiNat.wordCylinder w))) :
    ∃ φ : (ℕ → Bool) → (ℕ → Bool), Continuous φ ∧ StrictMono (toLex ∘ φ ∘ ofLex) ∧
      ∀ x y, x ≠ y → (φ x, φ y) ∈ A := by
  -- Step 1: Symmetrize an open Baire approximation `O` of `A` to `O'`, so `O' \ A` is meagre.
  obtain ⟨O, hOo, hAO⟩ := hA.residualEq_isOpen
  let O' : Set ((ℕ → Bool) × (ℕ → Bool)) := O ∩ Prod.swap ⁻¹' O
  have hO'o : IsOpen O' := hOo.inter (hOo.preimage continuous_swap)
  have hO'sym : ∀ x y, (x, y) ∈ O' → (y, x) ∈ O' := fun _ _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have hAO' : A =ᵇ O' := by
    rw [Filter.eventuallyEqSet_iff] at hAO ⊢
    have hAO_m : IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | ¬ (p ∈ A ↔ p ∈ O)} := by
      change {p | ¬ (p ∈ A ↔ p ∈ O)}ᶜ ∈ residual _
      filter_upwards [hAO] with p hp
      simpa using hp
    have hres : (Prod.swap ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | ¬ (p ∈ A ↔ p ∈ O)})ᶜ ∈
        residual _ :=
      hAO_m.preimage_of_isOpenMap continuous_swap (Homeomorph.prodComm _ _).isOpenMap
    have hswap : ∀ᶠ p : (ℕ → Bool) × (ℕ → Bool) in residual _, p ∈ A ↔ Prod.swap p ∈ O := by
      filter_upwards [hres] with ⟨x, y⟩ hxy
      simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, not_not] at hxy
      exact ⟨fun h ↦ hxy.mp (hsym x y h), fun h ↦ hsym y x (hxy.mpr h)⟩
    filter_upwards [hAO, hswap] with p hp1 hp2
    exact ⟨fun h ↦ ⟨hp1.mp h, hp2.mp h⟩, fun ⟨h1, _⟩ ↦ hp1.mpr h1⟩
  have hO'_diff_A : IsMeagre (O' \ A) := by
    change (O' \ A)ᶜ ∈ residual _
    rw [Filter.eventuallyEqSet_iff] at hAO'
    filter_upwards [hAO'] with p hp
    simp [Set.mem_sdiff, hp]
  have hA_diff_O' : IsMeagre (A \ O') := by
    change (A \ O')ᶜ ∈ residual _
    rw [Filter.eventuallyEqSet_iff] at hAO'
    filter_upwards [hAO'] with p hp
    simp [Set.mem_sdiff, hp]
  have hO'ne : ∀ u : List Bool,
      (O' ∩ (PiNat.wordCylinder u ×ˢ PiNat.wordCylinder u)).Nonempty := by
    intro u
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have hsub : A ∩ (PiNat.wordCylinder u ×ˢ PiNat.wordCylinder u) ⊆ A \ O' := by
      rintro p ⟨hpA, hpu⟩
      refine ⟨hpA, fun hpO' ↦ ?_⟩
      have hmem : p ∈ O' ∩ (PiNat.wordCylinder u ×ˢ PiNat.wordCylinder u) := ⟨hpO', hpu⟩
      rw [h_empty] at hmem
      exact hmem
    exact hnmeagre u (hA_diff_O'.mono hsub)
  -- Step 2: Cover `(O' \ A)ᶜ` by dense open sets `D m` and iterate `galvin_step`.
  obtain ⟨D, hDo, hDd, hDsub⟩ := exists_dense_open_iInter_subset_compl hO'_diff_A
  choose next hnext_len hnext_sub hnext_disj hnext_O' hnext_D using
    fun j (w : List Bool → List Bool) ↦ galvin_step hO'o hO'sym hO'ne hDo hDd j w
  let lvl : ℕ → List Bool → List Bool := fun j ↦ Nat.rec (fun _ ↦ []) next j
  let w : List Bool → List Bool := fun l ↦ lvl l.length l
  have hw_cons (b : Bool) (l : List Bool) :
      w (b :: l) = next l.length (lvl l.length) (b :: l) :=
    rfl
  have hlen : ∀ l : List Bool, l.length ≤ (w l).length := by
    intro l
    cases l with
    | nil => simp [w, lvl]
    | cons b l => exact hnext_len _ _ (b :: l) (by simp)
  -- Step 3: Form the Cantor scheme map `φ₀` and verify `(φ₀ x, φ₀ y) ∈ O' ∩ ⋂ m, D m ⊆ A`.
  let W : List Bool → Set (ℕ → Bool) := fun l ↦ PiNat.wordCylinder (w l)
  have hanti : CantorScheme.Antitone W := fun l b ↦ by
    dsimp only [W]
    rw [hw_cons]
    exact hnext_sub _ _ l b rfl
  have hdisj : CantorScheme.Disjoint W := by
    rintro l (_ | _) (_ | _) hab <;> try contradiction
    · simpa [W, hw_cons] using hnext_disj _ _ l rfl
    · simpa [W, hw_cons] using (hnext_disj _ _ l rfl).symm
  have hdom : (inducedMap W).1 = univ := inducedMap_wordCylinder_total w hanti hlen
  let φ₀ : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ (inducedMap W).2 ⟨x, hdom ▸ mem_univ x⟩
  have hφ₀c : Continuous φ₀ := continuous_inducedMap_wordCylinder w hlen hdom
  have hφ₀i : Injective φ₀ := fun x y hxy ↦ by simpa using hdisj.map_injective hxy
  have hφ₀_in : ∀ x y, x ≠ y → (φ₀ x, φ₀ y) ∈ A := by
    intro x y hne
    have hO'_xy : (φ₀ x, φ₀ y) ∈ O' := by
      let k := PiNat.firstDiff x y
      have hres : PiNat.res x k = PiNat.res y k :=
        PiNat.res_eq_res.mpr fun j hj ↦ PiNat.apply_eq_of_lt_firstDiff hj
      have hxk := map_mem (A := W) ⟨x, hdom ▸ mem_univ x⟩ (k + 1)
      have hyk := map_mem (A := W) ⟨y, hdom ▸ mem_univ y⟩ (k + 1)
      rw [PiNat.res_succ] at hxk hyk
      rw [← hres] at hyk
      have hk_ne : x k ≠ y k := PiNat.apply_firstDiff_ne hne
      have hO'_step := hnext_O' k (lvl k) (PiNat.res x k) (PiNat.res_length x k)
      cases hx : x k <;> cases hy : y k
      · exact False.elim (hk_ne (hx.trans hy.symm))
      · exact hO'_step.1 ⟨by simpa [W, hw_cons, hx] using hxk,
          by simpa [W, hw_cons, hy] using hyk⟩
      · exact hO'_step.2 ⟨by simpa [W, hw_cons, hx] using hxk,
          by simpa [W, hw_cons, hy] using hyk⟩
      · exact False.elim (hk_ne (hx.trans hy.symm))
    have hD_xy : (φ₀ x, φ₀ y) ∈ ⋂ m, D m := by
      rw [mem_iInter]
      intro m
      let j := max (PiNat.firstDiff x y) m + 1
      have hdiff_lt : PiNat.firstDiff x y < j := by omega
      have hm_lt : m ≤ j - 1 := by omega
      have hres_ne : PiNat.res x j ≠ PiNat.res y j := fun heq ↦
        PiNat.apply_firstDiff_ne hne (PiNat.res_eq_res.mp heq hdiff_lt)
      let t : Fin 2 → List Bool := ![PiNat.res x j, PiNat.res y j]
      have ht_inj : Injective t := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hres_ne
        · exact absurd hab.symm hres_ne
        · rfl
      have hsub_D := hnext_D (j - 1) (lvl (j - 1)) m hm_lt t ht_inj
        fun i ↦ by fin_cases i <;> simp [t, j, PiNat.res_length]
      have hmem_pi : ![φ₀ x, φ₀ y] ∈ univ.pi fun i ↦ W (t i) := by
        intro i _
        fin_cases i
        · simpa [t] using map_mem (A := W) ⟨x, hdom ▸ mem_univ x⟩ j
        · simpa [t] using map_mem (A := W) ⟨y, hdom ▸ mem_univ y⟩ j
      have hw_lvl : ∀ l : List Bool, l.length = j →
          next (j - 1) (lvl (j - 1)) l = w l := by
        intro l hl
        have hj_pos : 0 < j := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
        rw [hk] at hl
        simp [w, hl, hk, lvl]
      have hmem_next : ![φ₀ x, φ₀ y] ∈
          univ.pi fun i ↦ PiNat.wordCylinder (next (j - 1) (lvl (j - 1)) (t i)) := by
        intro i hi
        have hlen_ti : (t i).length = j := by fin_cases i <;> simp [t, PiNat.res_length]
        simpa [W, hw_lvl (t i) hlen_ti] using hmem_pi i hi
      simpa using hsub_D hmem_next
    have hnot_sdiff := hDsub hD_xy
    by_contra hnotA
    exact hnot_sdiff ⟨hO'_xy, hnotA⟩
  -- Step 4: Refine `φ₀` by a continuous lexicographically monotone selection `e`.
  obtain ⟨e, hec, hmono⟩ := exists_strictMono_toLex_comp_of_continuous_injective hφ₀c hφ₀i
  refine ⟨φ₀ ∘ e, hφ₀c.comp hec, hmono, fun x y hxy ↦
    hφ₀_in (e x) (e y) ((injective_inner_of_strictMono_toLex hmono).ne hxy)⟩

/-- **Galvin's pair-partition theorem for Baire-measurable colorings**: for any symmetric
Baire-measurable relation `A ⊆ (ℕ → Bool) × (ℕ → Bool)`, there exists a continuous map
`φ : (ℕ → Bool) → (ℕ → Bool)` preserving the lexicographic order (`StrictMono (toLex ∘ φ ∘ ofLex)`)
such that either `(φ x, φ y) ∈ A` for all `x ≠ y` or `(φ x, φ y) ∉ A` for all `x ≠ y`. -/
theorem galvin_partition_of_baireMeasurableSet {A : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hsym : ∀ x y, (x, y) ∈ A → (y, x) ∈ A) (hA : BaireMeasurableSet A) :
    ∃ φ : (ℕ → Bool) → (ℕ → Bool), Continuous φ ∧ StrictMono (toLex ∘ φ ∘ ofLex) ∧
      ((∀ x y, x ≠ y → (φ x, φ y) ∈ A) ∨ (∀ x y, x ≠ y → (φ x, φ y) ∉ A)) := by
  by_cases hmeagre :
      ∃ w : List Bool, IsMeagre (A ∩ (PiNat.wordCylinder w ×ˢ PiNat.wordCylinder w))
  · obtain ⟨w, hw⟩ := hmeagre
    let g := Prod.map (PiNat.prependWord w) (PiNat.prependWord w)
    have hg_emb : IsOpenEmbedding g :=
      (PiNat.isOpenEmbedding_prependWord w).prodMap (PiNat.isOpenEmbedding_prependWord w)
    let M : Set ((ℕ → Bool) × (ℕ → Bool)) := g ⁻¹' A
    have hM_eq : g ⁻¹' (A ∩ (PiNat.wordCylinder w ×ˢ PiNat.wordCylinder w)) = M := by
      ext ⟨x, y⟩
      simp [M, g, PiNat.prependWord_mem_wordCylinder]
    have hM : IsMeagre M := by
      rw [← hM_eq]
      exact hw.preimage_of_isOpenMap hg_emb.continuous hg_emb.isOpenMap
    obtain ⟨f, hfc, hfi, hfM⟩ := TauCeti.mycielski_prod (X := ℕ → Bool) hM
    let ψ : (ℕ → Bool) → (ℕ → Bool) := PiNat.prependWord w ∘ f
    have hψc : Continuous ψ := (PiNat.continuous_prependWord w).comp hfc
    have hψi : Injective ψ := (PiNat.prependWord_injective w).comp hfi
    obtain ⟨e, hec, hmono⟩ := exists_strictMono_toLex_comp_of_continuous_injective hψc hψi
    refine ⟨ψ ∘ e, hψc.comp hec, hmono, Or.inr fun x y hxy hmem ↦
      hfM (e x) (e y) ((injective_inner_of_strictMono_toLex hmono).ne hxy) hmem⟩
  · push Not at hmeagre
    obtain ⟨φ, hφc, hmono, hφA⟩ := galvin_case_dense hsym hA hmeagre
    exact ⟨φ, hφc, hmono, Or.inl hφA⟩

/-- **Galvin's pair-partition theorem for analytic colorings**: every symmetric analytic relation
on Cantor space `ℕ → Bool` admits a continuous lexicographically order-preserving homogeneous
Cantor embedding. -/
theorem galvin_partition_of_analyticSet {A : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hsym : ∀ x y, (x, y) ∈ A → (y, x) ∈ A) (hA : MeasureTheory.AnalyticSet A) :
    ∃ φ : (ℕ → Bool) → (ℕ → Bool), Continuous φ ∧ StrictMono (toLex ∘ φ ∘ ofLex) ∧
      ((∀ x y, x ≠ y → (φ x, φ y) ∈ A) ∨ (∀ x y, x ≠ y → (φ x, φ y) ∉ A)) :=
  galvin_partition_of_baireMeasurableSet hsym hA.baireMeasurableSet

/-- **Galvin's pair-partition theorem for Borel colorings**: every symmetric Borel measurable
relation on Cantor space `ℕ → Bool` admits a continuous lexicographically order-preserving
homogeneous Cantor embedding. -/
theorem galvin_partition_of_measurableSet {A : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hsym : ∀ x y, (x, y) ∈ A → (y, x) ∈ A) (hA : MeasurableSet A) :
    ∃ φ : (ℕ → Bool) → (ℕ → Bool), Continuous φ ∧ StrictMono (toLex ∘ φ ∘ ofLex) ∧
      ((∀ x y, x ≠ y → (φ x, φ y) ∈ A) ∨ (∀ x y, x ≠ y → (φ x, φ y) ∉ A)) :=
  galvin_partition_of_baireMeasurableSet hsym hA.baireMeasurableSet

end GalvinPartition

section Sharpness

/-- Sharpness of the symmetry hypothesis: the open (hence Borel and Baire-measurable) strict
lexicographic relation `{p : (ℕ → Bool) × (ℕ → Bool) | toLex p.1 < toLex p.2}` has no
lexicographically order-preserving homogeneous map `φ : (ℕ → Bool) → (ℕ → Bool)`. -/
theorem not_galvin_partition_of_asymmetric :
    ∃ A : Set ((ℕ → Bool) × (ℕ → Bool)), IsOpen A ∧ MeasurableSet A ∧ BaireMeasurableSet A ∧
      ¬ ∃ φ : (ℕ → Bool) → (ℕ → Bool), Continuous φ ∧ StrictMono (toLex ∘ φ ∘ ofLex) ∧
        ((∀ x y, x ≠ y → (φ x, φ y) ∈ A) ∨ (∀ x y, x ≠ y → (φ x, φ y) ∉ A)) := by
  let A : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | toLex p.1 < toLex p.2}
  refine ⟨A, isOpen_toLex_lt, measurableSet_toLex_lt, isOpen_toLex_lt.baireMeasurableSet, ?_⟩
  rintro ⟨φ, -, hmono, hpart⟩
  let x₀ : ℕ → Bool := fun _ ↦ false
  let x₁ : ℕ → Bool := fun _ ↦ true
  have hlt01 : toLex x₀ < toLex x₁ := ⟨0, fun _ h ↦ (Nat.not_lt_zero _ h).elim, by decide⟩
  have hne01 : x₀ ≠ x₁ := fun h ↦ by simpa [x₀, x₁] using congrFun h 0
  have hφ_lt : toLex (φ x₀) < toLex (φ x₁) := hmono hlt01
  rcases hpart with hIn | hOut
  · have h01 : toLex (φ x₀) < toLex (φ x₁) := hIn x₀ x₁ hne01
    have h10 : toLex (φ x₁) < toLex (φ x₀) := hIn x₁ x₀ hne01.symm
    exact lt_asymm h01 h10
  · exact hOut x₀ x₁ hne01 hφ_lt

/-- Sharpness of Baire measurability: intersecting the lexicographic order with a well-ordering of
`ℕ → Bool` and symmetrizing yields a symmetric relation on Cantor space that fails Baire
measurability and admits no lexicographically order-preserving homogeneous Cantor map. -/
theorem not_galvin_partition_without_baireMeasurable :
    ∃ A : Set ((ℕ → Bool) × (ℕ → Bool)), (∀ x y, (x, y) ∈ A → (y, x) ∈ A) ∧
      ¬ BaireMeasurableSet A ∧
      ¬ ∃ φ : (ℕ → Bool) → (ℕ → Bool), Continuous φ ∧ StrictMono (toLex ∘ φ ∘ ofLex) ∧
        ((∀ x y, x ≠ y → (φ x, φ y) ∈ A) ∨ (∀ x y, x ≠ y → (φ x, φ y) ∉ A)) := by
  -- Step 1: Intersect `<_lex` with `WellOrderingRel` and symmetrize.
  let A_sym : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {p | (toLex p.1 < toLex p.2 ∧ WellOrderingRel p.1 p.2) ∨
      (toLex p.2 < toLex p.1 ∧ WellOrderingRel p.2 p.1)}
  have hsym : ∀ x y, (x, y) ∈ A_sym → (y, x) ∈ A_sym := fun _ _ h ↦ h.symm
  -- Step 2: Rule out any lexicographically monotone homogeneous map via well-foundedness.
  have hno : ¬ ∃ φ : (ℕ → Bool) → (ℕ → Bool), Continuous φ ∧ StrictMono (toLex ∘ φ ∘ ofLex) ∧
      ((∀ x y, x ≠ y → (φ x, φ y) ∈ A_sym) ∨ (∀ x y, x ≠ y → (φ x, φ y) ∉ A_sym)) := by
    rintro ⟨φ, -, hmono, hpart⟩
    let s : ℕ → ℕ → Bool := fun k i ↦ decide (i < k)
    let t : ℕ → ℕ → Bool := fun k i ↦ decide (i = k)
    have hno_desc : ∀ f : ℕ → ℕ → Bool, ¬ ∀ k : ℕ, WellOrderingRel (f (k + 1)) (f k) := by
      intro f hf
      obtain ⟨_, ⟨k, rfl⟩, hmin⟩ :=
        WellOrderingRel.isWellOrder.wf.has_min (Set.range f) ⟨f 0, 0, rfl⟩
      exact hmin (f (k + 1)) ⟨k + 1, rfl⟩ (hf k)
    rcases hpart with hIn | hOut
    · refine hno_desc (fun k ↦ φ (t k)) fun k ↦ ?_
      have ht_lt : toLex (t (k + 1)) < toLex (t k) := by
        refine ⟨k, fun j hj ↦ ?_, ?_⟩
        · have hj' : j < k := hj
          change t (k + 1) j = t k j
          simp [t, hj'.ne, (hj'.trans (Nat.lt_succ_self k)).ne]
        · change t (k + 1) k < t k k
          simp [t]
      have ht_ne : t (k + 1) ≠ t k := fun h ↦ by
        have := congrFun h k
        simp [t] at this
      have hφ_lt : toLex (φ (t (k + 1))) < toLex (φ (t k)) := hmono ht_lt
      rcases hIn (t (k + 1)) (t k) ht_ne with ⟨_, hwo⟩ | ⟨hgt, _⟩
      · exact hwo
      · exact False.elim (lt_asymm hφ_lt hgt)
    · refine hno_desc (fun k ↦ φ (s k)) fun k ↦ ?_
      have hs_lt : toLex (s k) < toLex (s (k + 1)) := by
        refine ⟨k, fun j hj ↦ ?_, ?_⟩
        · have hj' : j < k := hj
          change s k j = s (k + 1) j
          simp [s, hj', hj'.trans (Nat.lt_succ_self k)]
        · change s k k < s (k + 1) k
          simp [s]
      have hs_ne : s k ≠ s (k + 1) := fun h ↦ by
        have := congrFun h k
        simp [s] at this
      have hφ_lt : toLex (φ (s k)) < toLex (φ (s (k + 1))) := hmono hs_lt
      have hφ_ne : φ (s k) ≠ φ (s (k + 1)) := fun h ↦ lt_irrefl _ (h ▸ hφ_lt)
      have hnot_wo : ¬ WellOrderingRel (φ (s k)) (φ (s (k + 1))) := fun hwo ↦
        hOut (s k) (s (k + 1)) hs_ne (Or.inl ⟨hφ_lt, hwo⟩)
      by_contra hnot_wo'
      exact hφ_ne (WellOrderingRel.isWellOrder.trichotomous _ _ hnot_wo hnot_wo')
  exact ⟨A_sym, hsym, fun hB ↦ hno (galvin_partition_of_baireMeasurableSet hsym hB), hno⟩

end Sharpness

end Descriptive

end
