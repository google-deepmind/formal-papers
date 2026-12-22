module

public import PaperLib.Combinatorics.Ramsey.RandomBlowupRamsey.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical Chromatic Number and the Fractional Komlós Theorem

This module develops the chromatic invariants and linear-programming fractional tiling engine
underlying Komlós's graph tiling theorem:

1. **Minimum colour class size `SimpleGraph.minColorClassSize` (`σ(H)`), critical chromatic number
   `SimpleGraph.criticalChromaticNumber` (`χ_cr(H)`), and Komlós degree threshold
   `SimpleGraph.komlosThreshold` (`g(x, H)`)**:
   For a finite simple graph `H` on `W` with `r = H.chromaticNumber.toNat`, `σ(H)` is the minimum
   size of a colour class over all proper `r`-colourings of `H`,
   `χ_cr(H) = (r - 1) * |W| / (|W| - σ(H))`, and
   `g(x, H) = (1 - 1 / (r - 1)) * (1 - x) + (1 - 1 / χ_cr(H)) * x`.
   We establish the basic bounds `1 ≤ σ(H)`, `σ(H) * r ≤ |W|`, `r - 1 < χ_cr(H) ≤ r`, strict
   monotonicity of `g(·, H)`, isomorphism invariance, exact evaluations on complete multipartite
   graphs and bottlegraphs, and blow-up invariance `σ(H(t)) = t * σ(H)`, `χ_cr(H(t)) = χ_cr(H)`
   for every `t ≥ 1`.
2. **Fractional Komlós theorem (`SimpleGraph.exists_fractional_clique_tiling_of_minDegree_ge`)**:
   For every finite nonempty graph `R` on `V`, `r ≥ 2`, `t ≥ 1`, and `x ∈ (0, 1]` whose minimum
   degree satisfies
   `((1 - 1 / (r - 1)) * (1 - x) + (1 - 1 / (r - 1 + 1 / t)) * x) * |V| ≤ δ(R)`,
   there exists a nonnegative weighting `w` on rooted `r`-cliques `(Q, u)` (`u ∈ Q`) of `R` such
   that every vertex `v ∈ V` receives total weighted load at most `1` (weight `1` when `v = u` and
   weight `t` when `v ∈ Q \ {u}`), and `(1 + (r - 1) * t) * ∑ w ≥ x * |V|`. The proof applies
   unconditional inequality-form strong LP duality
   (`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`) and bounds
   the primal vertex-cover optimum from below via a greedy nested-neighborhood clique construction
   and Abel summation.
3. **Nontrivial witnesses**: exact evaluations `χ_cr(K_3) = 3` and `χ_cr(K_{1,2}) = 3 / 2`, and a
   jointly satisfiable fractional clique tiling witness on `K_3`.

## Main declarations

* `SimpleGraph.minColorClassSize`, `SimpleGraph.minColorClassSize_def`,
  `SimpleGraph.minColorClassSize_le_card_filter`,
  `SimpleGraph.exists_coloring_card_filter_eq_minColorClassSize`,
  `SimpleGraph.one_le_minColorClassSize`,
  `SimpleGraph.minColorClassSize_mul_chromaticNumber_le_card`,
  `SimpleGraph.minColorClassSize_lt_card`, `SimpleGraph.minColorClassSize_congr`.
* `SimpleGraph.criticalChromaticNumber`, `SimpleGraph.criticalChromaticNumber_def`,
  `SimpleGraph.chromaticNumber_sub_one_lt_criticalChromaticNumber`,
  `SimpleGraph.criticalChromaticNumber_le_chromaticNumber`,
  `SimpleGraph.one_lt_criticalChromaticNumber`, `SimpleGraph.criticalChromaticNumber_congr`,
  `SimpleGraph.criticalChromaticNumber_eq_add_inv`.
* `SimpleGraph.komlosThreshold`, `SimpleGraph.komlosThreshold_def`,
  `SimpleGraph.komlosThreshold_zero`, `SimpleGraph.komlosThreshold_one`,
  `SimpleGraph.komlosThreshold_strictMono`, `SimpleGraph.komlosThreshold_mono`,
  `SimpleGraph.komlosThreshold_nonneg`,
  `SimpleGraph.komlosThreshold_le_one_sub_inv_criticalChromaticNumber`,
  `SimpleGraph.komlosThreshold_congr`.
* `SimpleGraph.chromaticNumber_toNat_completeMultipartite`,
  `SimpleGraph.minColorClassSize_completeMultipartite`,
  `SimpleGraph.criticalChromaticNumber_completeMultipartite`,
  `SimpleGraph.criticalChromaticNumber_completeMultipartite_bottlegraph`.
* `SimpleGraph.minColorClassSize_uniformBlowup`,
  `SimpleGraph.criticalChromaticNumber_uniformBlowup`,
  `SimpleGraph.komlosThreshold_uniformBlowup`.
* `SimpleGraph.rootedCliqueFinset`, `SimpleGraph.rootedCliqueFinset_def`,
  `SimpleGraph.mem_rootedCliqueFinset`,
  `SimpleGraph.exists_fractional_clique_tiling_of_minDegree_ge`.
* `SimpleGraph.criticalChromaticNumber_top_fin3`,
  `SimpleGraph.criticalChromaticNumber_completeBipartite_one_two`,
  `SimpleGraph.exists_fractional_clique_tiling_top_fin3`.

## Source correspondence

* J. Komlós, *Tiling Turán theorems*, Combinatorica **20** (2000), 203–218.
* P. Kühn and D. Osthus, *Embedding large subgraphs into dense graphs*, in Surveys in
  Combinatorics 2009, London Math. Soc. Lecture Note Ser. **365**, Cambridge Univ. Press (2009).

## References

* Andrea Freschi, Andrew Treglown, *Dirac-type results for tilings and coverings in ordered
  graphs*, arXiv:2112.02909 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped Matrix

namespace SimpleGraph

/-! ### Section 1: Minimum Colour Class Size, Critical Chromatic Number, and Komlós Threshold -/

section ChromaticInvariants

variable {W W₁ W₂ : Type*} [Fintype W] [Fintype W₁] [Fintype W₂]

/-- The minimum cardinality `σ(H)` of a colour class over all proper `χ(H)`-colourings of a finite
simple graph `H`. -/
noncomputable def minColorClassSize (H : SimpleGraph W) : ℕ :=
  sInf {k : ℕ | ∃ (c : H.Coloring (Fin H.chromaticNumber.toNat))
    (i : Fin H.chromaticNumber.toNat), #(Finset.univ.filter fun w ↦ c w = i) = k}

/-- Definitional unfolding of `SimpleGraph.minColorClassSize`. -/
lemma minColorClassSize_def (H : SimpleGraph W) :
    H.minColorClassSize =
      sInf {k : ℕ | ∃ (c : H.Coloring (Fin H.chromaticNumber.toNat))
        (i : Fin H.chromaticNumber.toNat), #(Finset.univ.filter fun w ↦ c w = i) = k} := by
  rfl

/-- The critical chromatic number `χ_cr(H) = (χ(H) - 1) * |V(H)| / (|V(H)| - σ(H))`. -/
noncomputable def criticalChromaticNumber (H : SimpleGraph W) : ℝ :=
  ((H.chromaticNumber.toNat : ℝ) - 1) * (Fintype.card W : ℝ) /
    ((Fintype.card W : ℝ) - (H.minColorClassSize : ℝ))

/-- Definitional unfolding of `SimpleGraph.criticalChromaticNumber`. -/
lemma criticalChromaticNumber_def (H : SimpleGraph W) :
    H.criticalChromaticNumber =
      ((H.chromaticNumber.toNat : ℝ) - 1) * (Fintype.card W : ℝ) /
        ((Fintype.card W : ℝ) - (H.minColorClassSize : ℝ)) := by
  rfl

/-- The Komlós minimum-degree threshold
`g(x, H) = (1 - 1 / (χ(H) - 1)) * (1 - x) + (1 - 1 / χ_cr(H)) * x`. -/
noncomputable def komlosThreshold (H : SimpleGraph W) (x : ℝ) : ℝ :=
  (1 - 1 / ((H.chromaticNumber.toNat : ℝ) - 1)) * (1 - x) +
    (1 - 1 / H.criticalChromaticNumber) * x

/-- Definitional unfolding of `SimpleGraph.komlosThreshold`. -/
lemma komlosThreshold_def (H : SimpleGraph W) (x : ℝ) :
    H.komlosThreshold x =
      (1 - 1 / ((H.chromaticNumber.toNat : ℝ) - 1)) * (1 - x) +
        (1 - 1 / H.criticalChromaticNumber) * x := by
  rfl

omit [Fintype W] in
private lemma chromaticNumber_coe_toNat [Finite W] (H : SimpleGraph W) :
    (H.chromaticNumber.toNat : ℕ∞) = H.chromaticNumber := by
  have := Fintype.ofFinite W
  refine ENat.natCast_toNat ?_
  exact H.chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card W, H.colorable_of_fintype⟩

omit [Fintype W] in
private lemma chromaticNumber_toNat_pos [Finite W] [Nonempty W] (H : SimpleGraph W) :
    0 < H.chromaticNumber.toNat := by
  have := Fintype.ofFinite W
  have hpos : (0 : ℕ∞) < H.chromaticNumber := H.colorable_of_fintype.chromaticNumber_pos
  rw [← chromaticNumber_coe_toNat H] at hpos
  exact_mod_cast hpos

private lemma minColorClassSize_set_nonempty [Nonempty W] (H : SimpleGraph W) :
    {k : ℕ | ∃ (c : H.Coloring (Fin H.chromaticNumber.toNat))
      (i : Fin H.chromaticNumber.toNat), #(Finset.univ.filter fun w ↦ c w = i) = k}.Nonempty := by
  obtain ⟨c⟩ := H.colorable_chromaticNumber_of_fintype
  exact ⟨#(Finset.univ.filter fun w ↦ c w = ⟨0, chromaticNumber_toNat_pos H⟩),
    c, ⟨0, chromaticNumber_toNat_pos H⟩, rfl⟩

/-- Every colour class of a proper `χ(H)`-colouring of `H` has size at least `H.minColorClassSize`.
-/
theorem minColorClassSize_le_card_filter (H : SimpleGraph W)
    (c : H.Coloring (Fin H.chromaticNumber.toNat)) (i : Fin H.chromaticNumber.toNat) :
    H.minColorClassSize ≤ #(Finset.univ.filter fun w ↦ c w = i) := by
  rw [minColorClassSize_def]
  exact Nat.sInf_le ⟨c, i, rfl⟩

/-- On a nonempty finite graph `H`, there exists a proper `χ(H)`-colouring and a colour whose
colour class attains `H.minColorClassSize`. -/
theorem exists_coloring_card_filter_eq_minColorClassSize [Nonempty W] (H : SimpleGraph W) :
    ∃ (c : H.Coloring (Fin H.chromaticNumber.toNat)) (i : Fin H.chromaticNumber.toNat),
      #(Finset.univ.filter fun w ↦ c w = i) = H.minColorClassSize :=
  Nat.sInf_mem (minColorClassSize_set_nonempty H)

/-- Every colour class in a proper `χ(H)`-colouring of a nonempty finite graph is nonempty, so
`1 ≤ H.minColorClassSize`. -/
theorem one_le_minColorClassSize [Nonempty W] (H : SimpleGraph W) :
    1 ≤ H.minColorClassSize := by
  obtain ⟨c, i, hi⟩ := exists_coloring_card_filter_eq_minColorClassSize H
  have hsurj : Surjective c := by
    refine le_chromaticNumber_iff_forall_surjective.mp ?_ c
    rw [chromaticNumber_coe_toNat]
  obtain ⟨w, hw⟩ := hsurj i
  rw [← hi]
  exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩

/-- For every finite graph `H`, `σ(H) * χ(H) ≤ |V(H)|`. -/
theorem minColorClassSize_mul_chromaticNumber_le_card (H : SimpleGraph W) :
    H.minColorClassSize * H.chromaticNumber.toNat ≤ Fintype.card W := by
  obtain ⟨c⟩ := H.colorable_chromaticNumber_of_fintype
  have hsum : ∑ i : Fin H.chromaticNumber.toNat, #(Finset.univ.filter fun w ↦ c w = i) =
      Fintype.card W := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ)
      (fun _ _ ↦ mem_univ _)).symm
  calc H.minColorClassSize * H.chromaticNumber.toNat
      = ∑ _i : Fin H.chromaticNumber.toNat, H.minColorClassSize := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    _ ≤ ∑ i : Fin H.chromaticNumber.toNat, #(Finset.univ.filter fun w ↦ c w = i) :=
        sum_le_sum fun i _ ↦ H.minColorClassSize_le_card_filter c i
    _ = Fintype.card W := hsum

omit [Fintype W] in
private lemma nonempty_of_two_le_chromaticNumber_toNat (H : SimpleGraph W)
    (hH : 2 ≤ H.chromaticNumber.toNat) : Nonempty W := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have h0 : H.chromaticNumber = 0 := chromaticNumber_eq_zero_of_isEmpty
  rw [h0, ENat.toNat_zero] at hH
  omega

/-- When `2 ≤ χ(H)`, the minimum colour class size is strictly smaller than `|V(H)|`. -/
theorem minColorClassSize_lt_card (H : SimpleGraph W) (hH : 2 ≤ H.chromaticNumber.toNat) :
    H.minColorClassSize < Fintype.card W := by
  have hne : Nonempty W := nonempty_of_two_le_chromaticNumber_toNat H hH
  have h1 : 1 ≤ H.minColorClassSize := H.one_le_minColorClassSize
  have h2 : H.minColorClassSize * 2 ≤ Fintype.card W :=
    (Nat.mul_le_mul_left _ hH).trans H.minColorClassSize_mul_chromaticNumber_le_card
  omega

/-- When `2 ≤ χ(H)`, we have `χ(H) - 1 < χ_cr(H)`. -/
theorem chromaticNumber_sub_one_lt_criticalChromaticNumber (H : SimpleGraph W)
    (hH : 2 ≤ H.chromaticNumber.toNat) :
    (H.chromaticNumber.toNat : ℝ) - 1 < H.criticalChromaticNumber := by
  have hne : Nonempty W := nonempty_of_two_le_chromaticNumber_toNat H hH
  have hσ1 : (1 : ℝ) ≤ (H.minColorClassSize : ℝ) := by exact_mod_cast H.one_le_minColorClassSize
  have hlt : (H.minColorClassSize : ℝ) < (Fintype.card W : ℝ) := by
    exact_mod_cast H.minColorClassSize_lt_card hH
  have hr : (2 : ℝ) ≤ (H.chromaticNumber.toNat : ℝ) := by exact_mod_cast hH
  rw [criticalChromaticNumber_def, lt_div_iff₀ (by linarith)]
  nlinarith

/-- When `2 ≤ χ(H)`, we have `χ_cr(H) ≤ χ(H)`. -/
theorem criticalChromaticNumber_le_chromaticNumber (H : SimpleGraph W)
    (hH : 2 ≤ H.chromaticNumber.toNat) :
    H.criticalChromaticNumber ≤ (H.chromaticNumber.toNat : ℝ) := by
  have hlt : (H.minColorClassSize : ℝ) < (Fintype.card W : ℝ) := by
    exact_mod_cast H.minColorClassSize_lt_card hH
  have hmul : (H.minColorClassSize : ℝ) * (H.chromaticNumber.toNat : ℝ) ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast H.minColorClassSize_mul_chromaticNumber_le_card
  rw [criticalChromaticNumber_def, div_le_iff₀ (by linarith)]
  nlinarith

/-- When `2 ≤ χ(H)`, `1 < χ_cr(H)`. -/
theorem one_lt_criticalChromaticNumber (H : SimpleGraph W) (hH : 2 ≤ H.chromaticNumber.toNat) :
    1 < H.criticalChromaticNumber := by
  have hr : (2 : ℝ) ≤ (H.chromaticNumber.toNat : ℝ) := by exact_mod_cast hH
  linarith [H.chromaticNumber_sub_one_lt_criticalChromaticNumber hH]

/-- Reformulation of `χ_cr(H)` in terms of the aspect ratio
`t = (|V(H)| - σ(H)) / ((χ(H) - 1) * σ(H))`: `χ_cr(H) = (χ(H) - 1) + 1 / t`. -/
theorem criticalChromaticNumber_eq_add_inv (H : SimpleGraph W) (hH : 2 ≤ H.chromaticNumber.toNat) :
    H.criticalChromaticNumber =
      ((H.chromaticNumber.toNat : ℝ) - 1) +
        1 / (((Fintype.card W : ℝ) - (H.minColorClassSize : ℝ)) /
          (((H.chromaticNumber.toNat : ℝ) - 1) * (H.minColorClassSize : ℝ))) := by
  have hne : Nonempty W := nonempty_of_two_le_chromaticNumber_toNat H hH
  have hσ : (0 : ℝ) < (H.minColorClassSize : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one H.one_le_minColorClassSize
  have hdiff : (0 : ℝ) < (Fintype.card W : ℝ) - (H.minColorClassSize : ℝ) := by
    have : (H.minColorClassSize : ℝ) < (Fintype.card W : ℝ) := by
      exact_mod_cast H.minColorClassSize_lt_card hH
    linarith
  have hr : (0 : ℝ) < (H.chromaticNumber.toNat : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (H.chromaticNumber.toNat : ℝ) := by exact_mod_cast hH
    linarith
  rw [criticalChromaticNumber_def]
  field_simp [hσ.ne', hdiff.ne', hr.ne']
  ring

@[simp]
lemma komlosThreshold_zero (H : SimpleGraph W) :
    H.komlosThreshold 0 = 1 - 1 / ((H.chromaticNumber.toNat : ℝ) - 1) := by
  rw [komlosThreshold_def]
  ring

@[simp]
lemma komlosThreshold_one (H : SimpleGraph W) :
    H.komlosThreshold 1 = 1 - 1 / H.criticalChromaticNumber := by
  rw [komlosThreshold_def]
  ring

/-- When `2 ≤ χ(H)`, the Komlós threshold `H.komlosThreshold x` is strictly increasing in `x`. -/
theorem komlosThreshold_strictMono (H : SimpleGraph W) (hH : 2 ≤ H.chromaticNumber.toNat)
    {x₁ x₂ : ℝ} (hx : x₁ < x₂) :
    H.komlosThreshold x₁ < H.komlosThreshold x₂ := by
  have hr : (0 : ℝ) < (H.chromaticNumber.toNat : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (H.chromaticNumber.toNat : ℝ) := by exact_mod_cast hH
    linarith
  have hlt : (H.chromaticNumber.toNat : ℝ) - 1 < H.criticalChromaticNumber :=
    H.chromaticNumber_sub_one_lt_criticalChromaticNumber hH
  have hinv : 1 / H.criticalChromaticNumber < 1 / ((H.chromaticNumber.toNat : ℝ) - 1) :=
    one_div_lt_one_div_of_lt hr hlt
  rw [komlosThreshold_def, komlosThreshold_def]
  nlinarith

/-- When `2 ≤ χ(H)`, the Komlós threshold `H.komlosThreshold x` is monotone in `x`. -/
theorem komlosThreshold_mono (H : SimpleGraph W) (hH : 2 ≤ H.chromaticNumber.toNat)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    H.komlosThreshold x₁ ≤ H.komlosThreshold x₂ := by
  rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (H.komlosThreshold_strictMono hH hlt).le

/-- When `2 ≤ χ(H)` and `x ∈ [0, 1]`, the Komlós threshold `H.komlosThreshold x` is nonnegative. -/
theorem komlosThreshold_nonneg (H : SimpleGraph W) (hH : 2 ≤ H.chromaticNumber.toNat)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ H.komlosThreshold x := by
  have hr : (1 : ℝ) ≤ (H.chromaticNumber.toNat : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (H.chromaticNumber.toNat : ℝ) := by exact_mod_cast hH
    linarith
  have hcr : 1 < H.criticalChromaticNumber := H.one_lt_criticalChromaticNumber hH
  have h1 : 0 ≤ 1 - 1 / ((H.chromaticNumber.toNat : ℝ) - 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hr
  have h2 : 0 ≤ 1 - 1 / H.criticalChromaticNumber := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hcr.le
  rw [komlosThreshold_def]
  have h1x : 0 ≤ 1 - x := by linarith
  positivity

/-- When `2 ≤ χ(H)` and `x ≤ 1`, `H.komlosThreshold x ≤ 1 - 1 / H.criticalChromaticNumber`. -/
theorem komlosThreshold_le_one_sub_inv_criticalChromaticNumber (H : SimpleGraph W)
    (hH : 2 ≤ H.chromaticNumber.toNat) {x : ℝ} (hx : x ≤ 1) :
    H.komlosThreshold x ≤ 1 - 1 / H.criticalChromaticNumber := by
  rw [← H.komlosThreshold_one]
  exact H.komlosThreshold_mono hH hx

/-- Graph isomorphisms preserve `SimpleGraph.minColorClassSize`. -/
theorem minColorClassSize_congr {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    H₁.minColorClassSize = H₂.minColorClassSize := by
  have hχ : H₁.chromaticNumber.toNat = H₂.chromaticNumber.toNat := by
    rw [chromaticNumber_congr e]
  rw [minColorClassSize_def, minColorClassSize_def]
  congr 1
  ext k
  constructor
  · rintro ⟨c, i, rfl⟩
    let c' : H₂.Coloring (Fin H₂.chromaticNumber.toNat) :=
      (H₂.recolorOfEquiv (finCongr hχ)) (c.comap e.symm.toHom)
    refine ⟨c', finCongr hχ i, ?_⟩
    refine card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
    · intro w hw
      rw [mem_filter] at hw ⊢
      refine ⟨mem_univ _, ?_⟩
      have hcw : finCongr hχ (c (e.symm w)) = finCongr hχ i := hw.2
      exact (finCongr hχ).injective hcw
    · intro w₁ _ w₂ _ h
      exact e.symm.injective h
    · intro w hw
      rw [mem_filter] at hw
      refine ⟨e w, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.symm_apply_apply w⟩
      change finCongr hχ (c (e.symm (e w))) = finCongr hχ i
      rw [e.symm_apply_apply, hw.2]
  · rintro ⟨c, i, rfl⟩
    let c' : H₁.Coloring (Fin H₁.chromaticNumber.toNat) :=
      (H₁.recolorOfEquiv (finCongr hχ.symm)) (c.comap e.toHom)
    refine ⟨c', finCongr hχ.symm i, ?_⟩
    refine card_bij (fun w _ ↦ e w) ?_ ?_ ?_
    · intro w hw
      rw [mem_filter] at hw ⊢
      refine ⟨mem_univ _, ?_⟩
      have hcw : finCongr hχ.symm (c (e w)) = finCongr hχ.symm i := hw.2
      exact (finCongr hχ.symm).injective hcw
    · intro w₁ _ w₂ _ h
      exact e.injective h
    · intro w hw
      rw [mem_filter] at hw
      refine ⟨e.symm w, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply w⟩
      change finCongr hχ.symm (c (e (e.symm w))) = finCongr hχ.symm i
      rw [e.apply_symm_apply, hw.2]

/-- Graph isomorphisms preserve `SimpleGraph.criticalChromaticNumber`. -/
theorem criticalChromaticNumber_congr {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    H₁.criticalChromaticNumber = H₂.criticalChromaticNumber := by
  rw [criticalChromaticNumber_def, criticalChromaticNumber_def, chromaticNumber_congr e,
    minColorClassSize_congr e, Fintype.card_congr e.toEquiv]

/-- Graph isomorphisms preserve `SimpleGraph.komlosThreshold`. -/
theorem komlosThreshold_congr {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂)
    (x : ℝ) : H₁.komlosThreshold x = H₂.komlosThreshold x := by
  rw [komlosThreshold_def, komlosThreshold_def, chromaticNumber_congr e,
    criticalChromaticNumber_congr e]

end ChromaticInvariants

/-! ### Section 2: Complete Multipartite Graphs, Bottlegraphs, and Blow-Ups -/

section MultipartiteAndBlowup

/-- The `ℕ`-valued chromatic number of a complete `k`-partite graph with nonempty parts is `k`. -/
theorem chromaticNumber_toNat_completeMultipartite {k : ℕ} (sizes : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 0 < sizes i) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).chromaticNumber.toNat = k := by
  have hχ := completeMultipartiteGraph.chromaticNumber (fun i : Fin k ↦ Fin (sizes i))
    (fun i ↦ ⟨0, hpos i⟩)
  rw [hχ, Fintype.card_fin, ENat.toNat_natCast]

/-- The minimum colour class size of a complete `k`-partite graph (`k > 0`) with nonempty part
sizes `sizes` is `min_i sizes i`. -/
theorem minColorClassSize_completeMultipartite {k : ℕ} (hk : 0 < k) (sizes : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 0 < sizes i) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).minColorClassSize =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) sizes := by
  classical
  let B := completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))
  have hχ : B.chromaticNumber.toNat = k := chromaticNumber_toNat_completeMultipartite sizes hpos
  have hneU : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  have hneW : Nonempty (Σ i : Fin k, Fin (sizes i)) :=
    ⟨⟨⟨0, hk⟩, ⟨0, hpos ⟨0, hk⟩⟩⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' hneU sizes
    let c₀ : B.Coloring (Fin B.chromaticNumber.toNat) :=
      B.recolorOfEquiv (finCongr hχ.symm) (completeMultipartiteGraph.coloring _)
    have hle := B.minColorClassSize_le_card_filter c₀ (finCongr hχ.symm i₀)
    have hcard : #(Finset.univ.filter fun w : Σ i : Fin k, Fin (sizes i) ↦
        c₀ w = finCongr hχ.symm i₀) = sizes i₀ := by
      have heq : (Finset.univ.filter fun w : Σ i : Fin k, Fin (sizes i) ↦
          c₀ w = finCongr hχ.symm i₀) =
          Finset.univ.map ⟨fun a : Fin (sizes i₀) ↦ ⟨i₀, a⟩, fun _ _ h ↦ by cases h; rfl⟩ := by
        ext ⟨i, a⟩
        simp only [mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro h
          have hi : i = i₀ := (finCongr hχ.symm).injective h
          subst hi
          exact ⟨a, rfl⟩
        · rintro ⟨a', ha'⟩
          cases ha'
          rfl
      rw [heq, card_map, card_univ, Fintype.card_fin]
    rw [hcard, ← hi₀] at hle
    exact hle
  · obtain ⟨c, col, hcol⟩ := exists_coloring_card_filter_eq_minColorClassSize B
    let rep : Fin k → (Σ i : Fin k, Fin (sizes i)) := fun i ↦ ⟨i, ⟨0, hpos i⟩⟩
    let φ : Fin k → Fin B.chromaticNumber.toNat := fun i ↦ c (rep i)
    have hφ_inj : Injective φ := by
      intro i j hij
      by_contra hne
      have hadj : B.Adj (rep i) (rep j) := by simpa [B, rep] using hne
      exact c.valid hadj hij
    have hφ_bij : Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hχ]⟩
    obtain ⟨i₀, hi₀⟩ := hφ_bij.2 col
    have hconst : ∀ (i : Fin k) (a : Fin (sizes i)), c ⟨i, a⟩ = φ i := by
      intro i a
      obtain ⟨j, hj⟩ := hφ_bij.2 (c ⟨i, a⟩)
      by_cases hij : i = j
      · subst hij; exact hj.symm
      · exfalso
        have hadj : B.Adj ⟨i, a⟩ (rep j) := by simpa [B, rep] using hij
        exact c.valid hadj hj.symm
    have hcard : #(Finset.univ.filter fun w : Σ i : Fin k, Fin (sizes i) ↦ c w = col) =
        sizes i₀ := by
      have heq : (Finset.univ.filter fun w : Σ i : Fin k, Fin (sizes i) ↦ c w = col) =
          Finset.univ.map ⟨fun a : Fin (sizes i₀) ↦ ⟨i₀, a⟩, fun _ _ h ↦ by cases h; rfl⟩ := by
        ext ⟨i, a⟩
        simp only [mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro h
          rw [hconst i a, ← hi₀] at h
          have hi : i = i₀ := hφ_inj h
          subst hi
          exact ⟨a, rfl⟩
        · rintro ⟨a', ha'⟩
          cases ha'
          rw [hconst i₀ a', hi₀]
      rw [heq, card_map, card_univ, Fintype.card_fin]
    rw [← hcol, hcard]
    exact inf'_le sizes (mem_univ i₀)

/-- Explicit formula for the critical chromatic number of a complete `k`-partite graph with `2 ≤ k`
and nonempty parts `sizes`. -/
theorem criticalChromaticNumber_completeMultipartite {k : ℕ} (hk : 2 ≤ k) (sizes : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 0 < sizes i) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber =
      ((k : ℝ) - 1) * (∑ i : Fin k, (sizes i : ℝ)) /
        ((∑ i : Fin k, (sizes i : ℝ)) -
          ((Finset.univ.inf'
            (Finset.univ_nonempty_iff.mpr
              (Fin.pos_iff_nonempty.mp (by omega))) sizes : ℕ) : ℝ)) := by
  have hk0 : 0 < k := by omega
  rw [criticalChromaticNumber_def, chromaticNumber_toNat_completeMultipartite sizes hpos,
    minColorClassSize_completeMultipartite hk0 sizes hpos, Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.cast_sum]

/-- **Bottlegraph formula**: for a complete `k`-partite graph (`2 ≤ k`) with one part `i₀` of size
`0 < sizes i₀ ≤ m` and all other `k - 1` parts of size `m > 0`, the critical chromatic number equals
`(∑ i, sizes i) / m`. -/
theorem criticalChromaticNumber_completeMultipartite_bottlegraph {k m : ℕ} (hk : 2 ≤ k)
    (i₀ : Fin k) (sizes : Fin k → ℕ) (hm : 0 < m) (hi₀_pos : 0 < sizes i₀)
    (hi₀_le : sizes i₀ ≤ m) (hrest : ∀ i : Fin k, i ≠ i₀ → sizes i = m) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber =
      (∑ i : Fin k, (sizes i : ℝ)) / (m : ℝ) := by
  have hpos : ∀ i : Fin k, 0 < sizes i := fun i ↦ by
    by_cases h : i = i₀
    · subst h; exact hi₀_pos
    · rw [hrest i h]; exact hm
  have hneU : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, mem_univ i₀⟩
  have hinf : Finset.univ.inf' hneU sizes = sizes i₀ := by
    refine le_antisymm (inf'_le sizes (mem_univ i₀)) ?_
    rw [le_inf'_iff]
    intro i _
    by_cases h : i = i₀
    · subst h; exact le_rfl
    · rw [hrest i h]; exact hi₀_le
  have hsum : (∑ i : Fin k, (sizes i : ℝ)) - (sizes i₀ : ℝ) = ((k : ℝ) - 1) * (m : ℝ) := by
    have hsplit : ∑ i : Fin k, (sizes i : ℝ) =
        (sizes i₀ : ℝ) + ∑ i ∈ Finset.univ.erase i₀, (sizes i : ℝ) :=
      (add_sum_erase _ _ (mem_univ i₀)).symm
    have herase : ∑ i ∈ Finset.univ.erase i₀, (sizes i : ℝ) = ((k : ℝ) - 1) * (m : ℝ) := by
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, (sizes i : ℝ) =
          ∑ _i ∈ Finset.univ.erase i₀, (m : ℝ) :=
        sum_congr rfl fun i hi ↦ by rw [hrest i (mem_erase.mp hi).1]
      rw [hcongr, sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    linarith
  rw [criticalChromaticNumber_completeMultipartite hk sizes hpos, hinf, hsum]
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact mul_div_mul_left _ _ hk1

section UniformBlowup

open PaperLib.SimpleGraph (uniformBlowup chromaticNumber_uniformBlowup)

/-- Blowing up a finite graph `G` by `t ≥ 1` scales `SimpleGraph.minColorClassSize` by `t`. -/
theorem minColorClassSize_uniformBlowup {W : Type*} [Fintype W] (G : SimpleGraph W) {t : ℕ}
    (ht : 1 ≤ t) :
    (uniformBlowup G t).minColorClassSize = t * G.minColorClassSize := by
  classical
  by_cases hemp : IsEmpty W
  · have : IsEmpty (W × Fin t) := inferInstance
    have hχ₁ : (uniformBlowup G t).chromaticNumber = 0 := chromaticNumber_eq_zero_of_isEmpty
    have hχ₂ : G.chromaticNumber = 0 := chromaticNumber_eq_zero_of_isEmpty
    rw [minColorClassSize_def, minColorClassSize_def, hχ₁, hχ₂]
    simp
  · rw [not_isEmpty_iff] at hemp
    have : Nonempty (W × Fin t) := ⟨(Classical.arbitrary W, ⟨0, ht⟩)⟩
    have hχ : (uniformBlowup G t).chromaticNumber.toNat = G.chromaticNumber.toNat := by
      rw [chromaticNumber_uniformBlowup G ht]
    refine le_antisymm ?_ ?_
    · obtain ⟨c, i, hi⟩ := exists_coloring_card_filter_eq_minColorClassSize G
      let c' : (uniformBlowup G t).Coloring (Fin (uniformBlowup G t).chromaticNumber.toNat) :=
        (uniformBlowup G t).recolorOfEquiv (finCongr hχ.symm)
          (c.comap (Hom.comap (Prod.fst : W × Fin t → W) G))
      have hle := (uniformBlowup G t).minColorClassSize_le_card_filter c' (finCongr hχ.symm i)
      have hset : (Finset.univ.filter fun p : W × Fin t ↦ c' p = finCongr hχ.symm i) =
          (Finset.univ.filter fun w : W ↦ c w = i) ×ˢ (Finset.univ : Finset (Fin t)) := by
        ext ⟨w, a⟩
        simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
        exact (finCongr hχ.symm).injective.eq_iff
      rw [hset, card_product, card_univ, Fintype.card_fin, hi, mul_comm] at hle
      exact hle
    · obtain ⟨c, i₀, hi₀⟩ := exists_coloring_card_filter_eq_minColorClassSize (uniformBlowup G t)
      let c₀ : (uniformBlowup G t).Coloring (Fin G.chromaticNumber.toNat) :=
        (uniformBlowup G t).recolorOfEquiv (finCongr hχ) c
      let j₀ : Fin G.chromaticNumber.toNat := finCongr hχ i₀
      -- Selector colouring of `G`: assign `j₀` to `w` iff every blown-up copy `(w, a)` gets `j₀`.
      let sel : W → Fin G.chromaticNumber.toNat := fun w ↦
        if h : ∀ a : Fin t, c₀ (w, a) = j₀ then j₀
        else c₀ (w, (not_forall.mp h).choose)
      have hsel_mem : ∀ w : W, ∃ a : Fin t, sel w = c₀ (w, a) := fun w ↦ by
        by_cases h : ∀ a : Fin t, c₀ (w, a) = j₀
        · exact ⟨⟨0, ht⟩, by simp [sel, h]⟩
        · exact ⟨(not_forall.mp h).choose, by simp [sel, h]⟩
      let c' : G.Coloring (Fin G.chromaticNumber.toNat) :=
        Coloring.mk sel fun {v w} hvw ↦ by
          obtain ⟨a, ha⟩ := hsel_mem v
          obtain ⟨b, hb⟩ := hsel_mem w
          rw [ha, hb]
          exact c₀.valid hvw
      have hsel_eq : ∀ w : W, c' w = j₀ ↔ ∀ a : Fin t, c₀ (w, a) = j₀ := fun w ↦ by
        change sel w = j₀ ↔ _
        by_cases h : ∀ a : Fin t, c₀ (w, a) = j₀
        · simp [sel, h]
        · simp only [sel, dite_eq_right h, h, iff_false]
          exact (not_forall.mp h).choose_spec
      have hsub : (Finset.univ.filter fun w : W ↦ c' w = j₀) ×ˢ (Finset.univ : Finset (Fin t)) ⊆
          Finset.univ.filter fun p : W × Fin t ↦ c p = i₀ := by
        rintro ⟨w, a⟩ hp
        rw [mem_product, mem_filter] at hp
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have hwa : c₀ (w, a) = j₀ := (hsel_eq w).mp hp.1.2 a
        exact (finCongr hχ).injective hwa
      have hcard : t * G.minColorClassSize ≤
          #(Finset.univ.filter fun p : W × Fin t ↦ c p = i₀) := by
        calc t * G.minColorClassSize
            ≤ t * #(Finset.univ.filter fun w : W ↦ c' w = j₀) :=
              Nat.mul_le_mul_left t (G.minColorClassSize_le_card_filter c' j₀)
          _ = #((Finset.univ.filter fun w : W ↦ c' w = j₀) ×ˢ (Finset.univ : Finset (Fin t))) := by
              rw [card_product, card_univ, Fintype.card_fin, mul_comm]
          _ ≤ #(Finset.univ.filter fun p : W × Fin t ↦ c p = i₀) := card_le_card hsub
      rwa [hi₀] at hcard

/-- Blowing up a finite graph by `t ≥ 1` preserves its critical chromatic number. -/
theorem criticalChromaticNumber_uniformBlowup {W : Type*} [Fintype W] (G : SimpleGraph W) {t : ℕ}
    (ht : 1 ≤ t) :
    (uniformBlowup G t).criticalChromaticNumber = G.criticalChromaticNumber := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht).ne'
  rw [criticalChromaticNumber_def, criticalChromaticNumber_def, chromaticNumber_uniformBlowup G ht,
    minColorClassSize_uniformBlowup G ht, Fintype.card_prod, Fintype.card_fin]
  push_cast
  have hnum : ((G.chromaticNumber.toNat : ℝ) - 1) * ((Fintype.card W : ℝ) * (t : ℝ)) =
      (((G.chromaticNumber.toNat : ℝ) - 1) * (Fintype.card W : ℝ)) * (t : ℝ) := by ring
  have hden : (Fintype.card W : ℝ) * (t : ℝ) - (t : ℝ) * (G.minColorClassSize : ℝ) =
      ((Fintype.card W : ℝ) - (G.minColorClassSize : ℝ)) * (t : ℝ) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ ht0]

/-- Blowing up a finite graph by `t ≥ 1` preserves its Komlós threshold. -/
theorem komlosThreshold_uniformBlowup {W : Type*} [Fintype W] (G : SimpleGraph W) {t : ℕ}
    (ht : 1 ≤ t) (x : ℝ) :
    (uniformBlowup G t).komlosThreshold x = G.komlosThreshold x := by
  rw [komlosThreshold_def, komlosThreshold_def, chromaticNumber_uniformBlowup G ht,
    criticalChromaticNumber_uniformBlowup G ht]

end UniformBlowup

end MultipartiteAndBlowup

/-! ### Section 3: Rooted Cliques and the Fractional Komlós Theorem -/

section FractionalKomlos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of rooted `r`-cliques `(Q, u)` of `R`, where `Q` is an `r`-clique of `R` and
`u ∈ Q` is the distinguished root vertex. -/
def rootedCliqueFinset (R : SimpleGraph V) [DecidableRel R.Adj] (r : ℕ) :
    Finset (Finset V × V) :=
  (R.cliqueFinset r).biUnion fun Q ↦ Q.image fun u ↦ (Q, u)

/-- Definitional unfolding of `SimpleGraph.rootedCliqueFinset`. -/
lemma rootedCliqueFinset_def (R : SimpleGraph V) [DecidableRel R.Adj] (r : ℕ) :
    R.rootedCliqueFinset r = (R.cliqueFinset r).biUnion fun Q ↦ Q.image fun u ↦ (Q, u) := by
  rfl

/-- Membership characterization for `SimpleGraph.rootedCliqueFinset`. -/
@[simp, grind =]
lemma mem_rootedCliqueFinset (R : SimpleGraph V) [DecidableRel R.Adj] (r : ℕ)
    (p : Finset V × V) :
    p ∈ R.rootedCliqueFinset r ↔ R.IsNClique r p.1 ∧ p.2 ∈ p.1 := by
  rcases p with ⟨Q, u⟩
  simp only [rootedCliqueFinset_def, mem_biUnion, mem_cliqueFinset_iff, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨Q', hQ', u', hu', rfl, rfl⟩
    exact ⟨hQ', hu'⟩
  · rintro ⟨hQ, hu⟩
    exact ⟨Q, hQ, u, hu, rfl, rfl⟩

/-- Abel summation identity for a sequence of weights `a : Fin (k + 1) → ℝ` and values
`z : Fin (k + 1) → ℝ`. -/
private lemma abel_summation_fin (k : ℕ) (a z : Fin (k + 1) → ℝ) :
    (∑ j : Fin k, (a j.castSucc - a j.succ) * z j.castSucc) + a (Fin.last k) * z (Fin.last k) =
      a 0 * z 0 + ∑ j : Fin k, a j.succ * (z j.succ - z j.castSucc) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ a i.castSucc) (fun i ↦ z i.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    simp_rw [Fin.succ_castSucc, Fin.succ_last]
    linarith

omit [Fintype V] in
/-- Decomposition of a sum over `S 0` along a nested descending chain `S 0 ⊇ S 1 ⊇ ... ⊇ S k`. -/
private lemma sum_nested_sdiff (k : ℕ) (S : Fin (k + 1) → Finset V)
    (hsub : ∀ j : Fin k, S j.succ ⊆ S j.castSucc) (f : V → ℝ) :
    ∑ v ∈ S 0, f v =
      (∑ j : Fin k, ∑ v ∈ S j.castSucc \ S j.succ, f v) + ∑ v ∈ S (Fin.last k), f v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ S i.castSucc) (fun j ↦ hsub j.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hsplit : ∑ v ∈ S (Fin.last k).castSucc, f v =
        (∑ v ∈ S (Fin.last k).castSucc \ S (Fin.last k).succ, f v) +
          ∑ v ∈ S (Fin.last k).succ, f v := by
      have h := Finset.sum_sdiff (f := f) (hsub (Fin.last k))
      linarith
    simp_rw [Fin.succ_castSucc]
    rw [Fin.succ_last] at hsplit ⊢
    linarith

/-- Greedy extraction of a `k`-clique `u : Fin k → V` together with nested common-neighborhood
sets `S : Fin (k + 1) → Finset V` minimizing `y` at each step. -/
private lemma exists_greedy_clique_chain (R : SimpleGraph V) [DecidableRel R.Adj]
    (y : V → ℝ) (k : ℕ) (hα : (0 : ℝ) < (Fintype.card V : ℝ) - (k : ℝ) *
      ((Fintype.card V : ℝ) - (R.minDegree : ℝ))) :
    ∃ (u : Fin k → V) (S : Fin (k + 1) → Finset V),
      S 0 = Finset.univ ∧
      (∀ j : Fin k, S j.succ = S j.castSucc ∩ R.neighborFinset (u j)) ∧
      (∀ j : Fin k, u j ∈ S j.castSucc) ∧
      (∀ j : Fin k, ∀ v ∈ S j.castSucc, y (u j) ≤ y v) ∧
      (∀ j : Fin (k + 1), (Fintype.card V : ℝ) -
        (j.val : ℝ) * ((Fintype.card V : ℝ) - (R.minDegree : ℝ)) ≤ (#(S j) : ℝ)) := by
  set M : ℝ := (Fintype.card V : ℝ)
  set dbar : ℝ := M - (R.minDegree : ℝ)
  have hdbar : 0 ≤ dbar := by
    by_cases hne : Nonempty V
    · have hle : R.minDegree ≤ Fintype.card V :=
        (R.minDegree_le_maxDegree.trans_lt R.maxDegree_lt_card_verts).le
      have hle' : (R.minDegree : ℝ) ≤ M := Nat.cast_le.mpr hle
      linarith
    · rw [not_nonempty_iff] at hne
      have : Fintype.card V = 0 := Fintype.card_eq_zero
      simp [dbar, M]
  induction k with
  | zero =>
    refine ⟨Fin.elim0, fun _ ↦ Finset.univ, rfl, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun j ↦ j.elim0, fun j ↦ ?_⟩
    simp [M]
  | succ k ih =>
    have hα' : 0 < M - (k : ℝ) * dbar := by
      have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith
    obtain ⟨u, S, hS0, hSstep, hu_mem, hu_min, hScard⟩ := ih hα'
    have hSk_pos : (0 : ℝ) < (#(S (Fin.last k)) : ℝ) := by
      have hcard := hScard (Fin.last k)
      simp only [Fin.val_last] at hcard
      linarith
    have hSk_ne : (S (Fin.last k)).Nonempty := card_pos.mp (Nat.cast_pos.mp hSk_pos)
    obtain ⟨u_last, hu_last_mem, hu_last_min⟩ := exists_min_image (S (Fin.last k)) y hSk_ne
    let u' : Fin (k + 1) → V := Fin.snoc u u_last
    let S' : Fin (k + 2) → Finset V :=
      Fin.snoc S (S (Fin.last k) ∩ R.neighborFinset u_last)
    refine ⟨u', S', ?_, ?_, ?_, ?_, ?_⟩
    · change S' (Fin.castSucc (0 : Fin (k + 1))) = Finset.univ
      dsimp only [S']
      rw [Fin.snoc_castSucc]
      exact hS0
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · change S' (Fin.last (k + 1)) = S' (Fin.last k).castSucc ∩ R.neighborFinset (u' (Fin.last k))
        dsimp only [S', u']
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        ext w
        simp only [mem_inter, mem_neighborFinset, Fin.snoc_last]
      · change S' i.succ.castSucc = S' i.castSucc.castSucc ∩ R.neighborFinset (u' i.castSucc)
        dsimp only [S', u']
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hSstep i]
        ext w
        simp only [mem_inter, mem_neighborFinset, Fin.snoc_castSucc]
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · dsimp only [S', u']
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact hu_last_mem
      · dsimp only [S', u']
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hu_mem i
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · intro v hv
        dsimp only [S', u'] at hv ⊢
        rw [Fin.snoc_castSucc] at hv
        rw [Fin.snoc_last]
        exact hu_last_min v hv
      · intro v hv
        dsimp only [S', u'] at hv ⊢
        rw [Fin.snoc_castSucc] at hv
        rw [Fin.snoc_castSucc]
        exact hu_min i v hv
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · dsimp only [S']
        rw [Fin.snoc_last, Fin.val_last]
        have hstep : (#(S (Fin.last k)) : ℝ) - dbar ≤
            (#(S (Fin.last k) ∩ R.neighborFinset u_last) : ℝ) := by
          have hsub : S (Fin.last k) \ R.neighborFinset u_last ⊆
              Finset.univ \ R.neighborFinset u_last :=
            sdiff_subset_sdiff (subset_univ _) Subset.rfl
          have hcard_sdiff : #(S (Fin.last k) \ R.neighborFinset u_last) ≤
              Fintype.card V - R.degree u_last := by
            calc #(S (Fin.last k) \ R.neighborFinset u_last)
                ≤ #(Finset.univ \ R.neighborFinset u_last) := card_le_card hsub
              _ = #Finset.univ - #(R.neighborFinset u_last) := card_sdiff_of_subset (subset_univ _)
              _ = Fintype.card V - R.degree u_last := by simp
          have hdeg_le : R.minDegree ≤ R.degree u_last := R.minDegree_le_degree u_last
          have hdeg_card : R.degree u_last ≤ Fintype.card V := (R.degree_lt_card_verts u_last).le
          have hpart : #(S (Fin.last k) ∩ R.neighborFinset u_last) +
              #(S (Fin.last k) \ R.neighborFinset u_last) = #(S (Fin.last k)) :=
            card_inter_add_card_sdiff _ _
          have hnat : #(S (Fin.last k)) + R.minDegree ≤
              #(S (Fin.last k) ∩ R.neighborFinset u_last) + Fintype.card V := by
            omega
          have hreal : (#(S (Fin.last k)) : ℝ) + (R.minDegree : ℝ) ≤
              (#(S (Fin.last k) ∩ R.neighborFinset u_last) : ℝ) + M := by
            have hcast : ((#(S (Fin.last k)) + R.minDegree : ℕ) : ℝ) ≤
                ((#(S (Fin.last k) ∩ R.neighborFinset u_last) + Fintype.card V : ℕ) : ℝ) :=
              Nat.cast_le.mpr hnat
            push_cast at hcast
            exact hcast
          linarith
        have hprev := hScard (Fin.last k)
        simp only [Fin.val_last] at hprev
        push_cast
        linarith
      · dsimp only [S']
        rw [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hScard i

/-- Lower bound on `∑ v, y v` for any primal feasible vertex weighting `y` of the fractional
Komlós LP. -/
private lemma sum_ge_of_primal_feasible (R : SimpleGraph V) [DecidableRel R.Adj]
    (hV : 0 < Fintype.card V) {r : ℕ} (hr : 2 ≤ r) {t x : ℝ} (ht : 1 ≤ t)
    (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hdeg : ((1 - 1 / ((r : ℝ) - 1)) * (1 - x) +
      (1 - 1 / ((r : ℝ) - 1 + 1 / t)) * x) * (Fintype.card V : ℝ) ≤ (R.minDegree : ℝ))
    {y : V → ℝ} (hy0 : ∀ v : V, 0 ≤ y v)
    (hy_clique : ∀ Q : Finset V, ∀ u ∈ Q, R.IsNClique r Q →
      1 + ((r : ℝ) - 1) * t ≤ y u + t * ∑ w ∈ Q.erase u, y w) :
    x * (Fintype.card V : ℝ) ≤ ∑ v : V, y v := by
  set k : ℕ := r - 1
  have hk1 : 1 ≤ k := by omega
  have hkr : k + 1 = r := by omega
  have hkr_real : (k : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  set M : ℝ := (Fintype.card V : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr hV
  set dbar : ℝ := M - (R.minDegree : ℝ)
  have hdbar : 0 ≤ dbar := by
    have : Nonempty V := Fintype.card_pos_iff.mp hV
    have hle : R.minDegree ≤ Fintype.card V :=
      (R.minDegree_le_maxDegree.trans_lt R.maxDegree_lt_card_verts).le
    have hle' : (R.minDegree : ℝ) ≤ M := Nat.cast_le.mpr hle
    linarith
  set α : ℝ := M - (k : ℝ) * dbar
  have htpos : 0 < t := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hden1 : (0 : ℝ) < (k : ℝ) + 1 / t := by positivity
  have hden2 : (0 : ℝ) < 1 + (k : ℝ) * t := by positivity
  -- Relate the minimum degree hypothesis to `x * M ≤ α * (1 + k * t)`.
  have hα_mul : x * M ≤ α * (1 + (k : ℝ) * t) := by
    have hdeg' : ((1 - 1 / (k : ℝ)) * (1 - x) + (1 - 1 / ((k : ℝ) + 1 / t)) * x) * M ≤
        M - dbar := by
      have : M - dbar = (R.minDegree : ℝ) := by simp [dbar]
      rw [this, hkr_real]
      exact hdeg
    have h1 : dbar ≤ (1 / (k : ℝ) * (1 - x) + 1 / ((k : ℝ) + 1 / t) * x) * M := by
      linarith
    have h2 : (k : ℝ) * dbar ≤ ((1 - x) + (k : ℝ) / ((k : ℝ) + 1 / t) * x) * M := by
      calc (k : ℝ) * dbar
          ≤ (k : ℝ) * ((1 / (k : ℝ) * (1 - x) + 1 / ((k : ℝ) + 1 / t) * x) * M) :=
            mul_le_mul_of_nonneg_left h1 hkpos.le
        _ = ((1 - x) + (k : ℝ) / ((k : ℝ) + 1 / t) * x) * M := by
            field_simp [hkpos.ne', hden1.ne']
    have h3 : (1 - ((1 - x) + (k : ℝ) / ((k : ℝ) + 1 / t) * x)) * M ≤ α := by
      dsimp only [α]
      linarith
    have hident : (1 - ((1 - x) + (k : ℝ) / ((k : ℝ) + 1 / t) * x)) * (1 + (k : ℝ) * t) = x := by
      field_simp [hden1.ne', htpos.ne']
      ring
    calc x * M
        = ((1 - ((1 - x) + (k : ℝ) / ((k : ℝ) + 1 / t) * x)) * (1 + (k : ℝ) * t)) * M := by
          rw [hident]
      _ = ((1 - ((1 - x) + (k : ℝ) / ((k : ℝ) + 1 / t) * x)) * M) * (1 + (k : ℝ) * t) := by
          ring
      _ ≤ α * (1 + (k : ℝ) * t) := mul_le_mul_of_nonneg_right h3 hden2.le
  have hα_pos : 0 < α := by
    have hxm : 0 < x * M := mul_pos hx0 hMpos
    nlinarith
  obtain ⟨u, S, hS0, hSstep, hu_mem, hu_min, hScard⟩ :=
    exists_greedy_clique_chain R y k (by simpa [M, dbar, α] using hα_pos)
  have hS_step_sub : ∀ j : Fin k, S j.succ ⊆ S j.castSucc := fun j ↦ by
    rw [hSstep j]; exact inter_subset_left
  have hS_sub : ∀ {a b : Fin (k + 1)}, a ≤ b → S b ⊆ S a := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    have hnat : ∀ (n : ℕ) (ha : a.val + n < k + 1), S ⟨a.val + n, ha⟩ ⊆ S a := by
      intro n
      induction n with
      | zero => intro _; exact Subset.rfl
      | succ n ih =>
        intro hn
        have hn' : a.val + n < k := by omega
        exact (hS_step_sub ⟨a.val + n, hn'⟩).trans (ih (by omega))
    have hEq : b = ⟨a.val + d, by omega⟩ := Fin.ext hd
    rw [hEq]
    exact hnat d (by omega)
  have hS_nbr : ∀ (i : Fin k) (j : Fin (k + 1)),
      i.val < j.val → S j ⊆ R.neighborFinset (u i) := by
    intro i j hij
    exact (hS_sub hij).trans (by rw [hSstep i]; exact inter_subset_right)
  have hu_adj : ∀ {i j : Fin k}, i ≠ j → R.Adj (u i) (u j) := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact (mem_neighborFinset R (u i) (u j)).mp (hS_nbr i j.castSucc hlt (hu_mem j))
    · exact ((mem_neighborFinset R (u j) (u i)).mp (hS_nbr j i.castSucc hgt (hu_mem i))).symm
  have hu_inj : Injective u := fun i j hij ↦ by
    by_contra hne
    exact R.ne_of_adj (hu_adj hne) hij
  set U : Finset V := Finset.univ.image u
  have hU_card : #U = k := by rw [card_image_of_injective _ hu_inj, card_univ, Fintype.card_fin]
  have hU_clique : R.IsClique (U : Set V) := by
    intro a ha b hb hab
    rw [mem_coe, mem_image] at ha hb
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨j, -, rfl⟩ := hb
    exact hu_adj fun h ↦ hab (congrArg u h)
  -- Set up the monotone sequence `z : Fin (k + 1) → ℝ`.
  set Sy : ℝ := ∑ j : Fin k, y (u j)
  let jlast : Fin k := ⟨k - 1, by omega⟩
  set ylast : ℝ := max (y (u jlast)) (1 + (k : ℝ) * t - t * Sy)
  let z : Fin (k + 1) → ℝ := Fin.snoc (fun j ↦ y (u j)) ylast
  have hz_cast : ∀ j : Fin k, z j.castSucc = y (u j) := fun j ↦ Fin.snoc_castSucc _ _ j
  have hz_last : z (Fin.last k) = ylast := Fin.snoc_last _ _
  have hz_mono : ∀ j : Fin k, z j.castSucc ≤ z j.succ := by
    intro j
    rw [hz_cast j]
    by_cases hlt : j.val + 1 < k
    · let j' : Fin k := ⟨j.val + 1, hlt⟩
      have hj' : j.succ = j'.castSucc := Fin.ext rfl
      rw [hj', hz_cast j']
      exact hu_min j (u j') (hS_step_sub j (hj' ▸ hu_mem j'))
    · have hj_eq : j = jlast := Fin.ext (by change j.val = k - 1; omega)
      have hsucc_eq : j.succ = Fin.last k :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      rw [hsucc_eq, hz_last, hj_eq]
      exact le_max_left _ _
  -- Lower bound `y v ≥ ylast` for every `v ∈ S (Fin.last k)`.
  have hSk_lb : ∀ v ∈ S (Fin.last k), ylast ≤ y v := by
    intro v hv
    refine max_le ?_ ?_
    · have hsub : S (Fin.last k) ⊆ S jlast.castSucc :=
        hS_sub (show jlast.castSucc ≤ Fin.last k by simp [Fin.le_def, jlast])
      exact hu_min jlast v (hsub hv)
    · have hv_adj : ∀ i : Fin k, R.Adj (u i) v := fun i ↦
        (mem_neighborFinset R (u i) v).mp (hS_nbr i (Fin.last k) i.isLt hv)
      have hv_notMem : v ∉ U := by
        intro hmem
        rw [mem_image] at hmem
        obtain ⟨i, -, hi⟩ := hmem
        exact R.loopless.irrefl v (hi ▸ hv_adj i)
      have hQ_clique : R.IsNClique r (insert v U) := by
        refine ⟨?_, ?_⟩
        · rw [coe_insert, isClique_insert]
          refine ⟨hU_clique, fun w hw _ ↦ ?_⟩
          rw [mem_coe, mem_image] at hw
          obtain ⟨i, -, rfl⟩ := hw
          exact (hv_adj i).symm
        · rw [card_insert_of_notMem hv_notMem, hU_card, hkr]
      have hprimal := hy_clique (insert v U) v (mem_insert_self v U) hQ_clique
      have herase : (insert v U).erase v = U := erase_insert hv_notMem
      have hsumU : ∑ w ∈ U, y w = Sy := by
        rw [sum_image fun i _ j _ h ↦ hu_inj h]
      rw [herase, hsumU, ← hkr_real] at hprimal
      linarith
  -- Apply nested partition sum and Abel summation to bound `∑ v, y v`.
  let a : Fin (k + 1) → ℝ := fun j ↦ (#(S j) : ℝ)
  let a' : Fin (k + 1) → ℝ := fun j ↦ M - (j.val : ℝ) * dbar
  have hsum_ge_abel :
      (∑ j : Fin k, (a j.castSucc - a j.succ) * z j.castSucc) +
        a (Fin.last k) * z (Fin.last k) ≤ ∑ v : V, y v := by
    have hdecomp := sum_nested_sdiff k S hS_step_sub y
    rw [hS0] at hdecomp
    rw [hdecomp]
    refine add_le_add ?_ ?_
    · refine sum_le_sum fun j _ ↦ ?_
      rw [hz_cast j]
      have hcard_diff : (a j.castSucc - a j.succ) = (#(S j.castSucc \ S j.succ) : ℝ) := by
        have hnat : #(S j.castSucc \ S j.succ) + #(S j.succ) = #(S j.castSucc) :=
          card_sdiff_add_card_eq_card (hS_step_sub j)
        have hreal : (#(S j.castSucc \ S j.succ) : ℝ) + (#(S j.succ) : ℝ) =
            (#(S j.castSucc) : ℝ) := by exact_mod_cast hnat
        dsimp only [a]
        linarith
      rw [hcard_diff]
      calc (#(S j.castSucc \ S j.succ) : ℝ) * y (u j)
          = ∑ _v ∈ S j.castSucc \ S j.succ, y (u j) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ S j.castSucc \ S j.succ, y v :=
            sum_le_sum fun v hv ↦ hu_min j v (mem_sdiff.mp hv).1
    · rw [hz_last]
      calc a (Fin.last k) * ylast
          = ∑ _v ∈ S (Fin.last k), ylast := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ S (Fin.last k), y v := sum_le_sum fun v hv ↦ hSk_lb v hv
  have habel_comp :
      dbar * Sy + α * ylast ≤
        (∑ j : Fin k, (a j.castSucc - a j.succ) * z j.castSucc) +
          a (Fin.last k) * z (Fin.last k) := by
    have ha0 : a 0 = a' 0 := by simp [a, a', hS0, M]
    have ha_le : ∀ j : Fin (k + 1), a' j ≤ a j := fun j ↦ hScard j
    have hlhs : dbar * Sy + α * ylast =
        (∑ j : Fin k, (a' j.castSucc - a' j.succ) * z j.castSucc) +
          a' (Fin.last k) * z (Fin.last k) := by
      have hdiff : ∀ j : Fin k, a' j.castSucc - a' j.succ = dbar := fun j ↦ by
        simp only [a', Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        ring
      have hlast : a' (Fin.last k) = α := by simp [a', α]
      simp_rw [hdiff, hz_cast, hlast, hz_last, ← mul_sum]
      rfl
    rw [hlhs, abel_summation_fin k a' z, abel_summation_fin k a z, ha0]
    refine add_le_add le_rfl (sum_le_sum fun j _ ↦ ?_)
    exact mul_le_mul_of_nonneg_right (ha_le j.succ) (sub_nonneg.mpr (hz_mono j))
  have hkey : dbar * Sy + α * ylast ≤ ∑ v : V, y v := habel_comp.trans hsum_ge_abel
  -- Final case split on `Sy` vs `k`.
  have hSy_nonneg : 0 ≤ Sy := sum_nonneg fun j _ ↦ hy0 (u j)
  have hM_eq : α + (k : ℝ) * dbar = M := by dsimp only [α]; ring
  have hxM_le_M : x * M ≤ M := by nlinarith
  by_cases hSy_ge : (k : ℝ) ≤ Sy
  · have hylast_ge_one : 1 ≤ ylast := by
      have hle_jlast : ∀ j : Fin k, y (u j) ≤ y (u jlast) := by
        intro j
        have hle : j.castSucc ≤ jlast.castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc, jlast]
          omega
        exact hu_min j (u jlast) (hS_sub hle (hu_mem jlast))
      have hSy_le : Sy ≤ (k : ℝ) * y (u jlast) := by
        calc Sy = ∑ j : Fin k, y (u j) := rfl
          _ ≤ ∑ _j : Fin k, y (u jlast) := sum_le_sum fun j _ ↦ hle_jlast j
          _ = (k : ℝ) * y (u jlast) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : 1 ≤ y (u jlast) := by nlinarith
      exact h1.trans (le_max_left _ _)
    have hbound : M ≤ dbar * Sy + α * ylast := by nlinarith
    linarith
  · push Not at hSy_ge
    have hylast_ge : 1 + (k : ℝ) * t - t * Sy ≤ ylast := le_max_right _ _
    have hstep1 : α * (1 + (k : ℝ) * t) + (dbar - t * α) * Sy ≤ dbar * Sy + α * ylast := by
      nlinarith
    by_cases hsign : 0 ≤ dbar - t * α
    · have hstep2 : α * (1 + (k : ℝ) * t) ≤ α * (1 + (k : ℝ) * t) + (dbar - t * α) * Sy := by
        nlinarith
      linarith
    · push Not at hsign
      have hstep2 : M ≤ α * (1 + (k : ℝ) * t) + (dbar - t * α) * Sy := by
        have hrew : α * (1 + (k : ℝ) * t) + (dbar - t * α) * (k : ℝ) = M := by
          dsimp only [α]; ring
        nlinarith
      linarith

/-- **Fractional Komlós Theorem.** Let `R` be a finite nonempty simple graph on `V`, `r ≥ 2`,
`t ≥ 1`, and `x ∈ (0, 1]` such that
`((1 - 1 / (r - 1)) * (1 - x) + (1 - 1 / (r - 1 + 1 / t)) * x) * |V| ≤ δ(R)`.
Then there exists a nonnegative weighting `w` on rooted `r`-cliques `(Q, u)` of `R` such that every
vertex `v : V` has total weighted load at most `1` (weight `1` as root `v = u` and weight `t` as
non-root `v ∈ Q \ {u}`), and `(1 + (r - 1) * t) * ∑ w ≥ x * |V|`. -/
theorem exists_fractional_clique_tiling_of_minDegree_ge
    (R : SimpleGraph V) [DecidableRel R.Adj]
    (hV : 0 < Fintype.card V) {r : ℕ} (hr : 2 ≤ r) {t x : ℝ} (ht : 1 ≤ t)
    (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hdeg : ((1 - 1 / ((r : ℝ) - 1)) * (1 - x) +
      (1 - 1 / ((r : ℝ) - 1 + 1 / t)) * x) * (Fintype.card V : ℝ) ≤ (R.minDegree : ℝ)) :
    ∃ w : Finset V × V → ℝ,
      (∀ p, 0 ≤ w p) ∧
      (∀ v : V,
        ∑ p ∈ (R.rootedCliqueFinset r).filter (·.2 = v), w p +
          t * ∑ p ∈ (R.rootedCliqueFinset r).filter (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v), w p ≤ 1) ∧
      x * (Fintype.card V : ℝ) ≤
        (1 + ((r : ℝ) - 1) * t) * ∑ p ∈ R.rootedCliqueFinset r, w p := by
  set P : Finset (Finset V × V) := R.rootedCliqueFinset r
  let A : Matrix {p // p ∈ P} V ℝ := Matrix.of fun p v ↦
    if p.val.2 = v then (1 : ℝ) else if v ∈ p.val.1 then t else 0
  let b : {p // p ∈ P} → ℝ := fun _ ↦ 1 + ((r : ℝ) - 1) * t
  let c : V → ℝ := fun _ ↦ 1
  -- Helper evaluating `(A *ᵥ y) p`.
  have hmulVec : ∀ (y : V → ℝ) (p : {p // p ∈ P}),
      (A *ᵥ y) p = y p.val.2 + t * ∑ v ∈ p.val.1.erase p.val.2, y v := by
    intro y p
    have hp : R.IsNClique r p.val.1 ∧ p.val.2 ∈ p.val.1 :=
      (R.mem_rootedCliqueFinset r p.val).mp p.property
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    have hsplit : ∑ v : V,
          (if p.val.2 = v then (1 : ℝ) else if v ∈ p.val.1 then t else 0) * y v =
        y p.val.2 + ∑ v ∈ Finset.univ.erase p.val.2,
          (if p.val.2 = v then (1 : ℝ) else if v ∈ p.val.1 then t else 0) * y v := by
      rw [← add_sum_erase _ _ (mem_univ p.val.2)]
      simp
    rw [hsplit]
    congr 1
    have hcongr : ∑ v ∈ Finset.univ.erase p.val.2,
          (if p.val.2 = v then (1 : ℝ) else if v ∈ p.val.1 then t else 0) * y v =
        ∑ v ∈ Finset.univ.erase p.val.2, if v ∈ p.val.1.erase p.val.2 then t * y v else 0 := by
      refine sum_congr rfl fun v hv ↦ ?_
      have hne : v ≠ p.val.2 := (mem_erase.mp hv).1
      by_cases hmem : v ∈ p.val.1 <;> simp [hne, hne.symm, hmem]
    rw [hcongr, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (erase_subset_erase _ (subset_univ _)), mul_sum]
  -- Primal feasibility at `y = 1`.
  have hP : ∃ y, LinearProgramming.IsIneqPrimalFeasible A b y := by
    refine ⟨fun _ ↦ 1, fun p ↦ ?_, fun _ ↦ zero_le_one⟩
    have hp : R.IsNClique r p.val.1 ∧ p.val.2 ∈ p.val.1 :=
      (R.mem_rootedCliqueFinset r p.val).mp p.property
    rw [hmulVec]
    simp only [b, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hp.2, hp.1.card_eq]
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    linarith
  -- Dual feasibility at `w = 0`.
  have hD : ∃ w, LinearProgramming.IsIneqDualFeasible A c w := by
    refine ⟨fun _ ↦ 0, fun v ↦ ?_, fun _ ↦ le_rfl⟩
    simp [c, Matrix.mulVec, dotProduct]
  -- Apply strong LP duality.
  obtain ⟨y, wSub, hyOpt, hwOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hyFeas := hyOpt.isIneqPrimalFeasible
  have hwFeas := hwOpt.isIneqDualFeasible
  let w : Finset V × V → ℝ := fun p ↦ if h : p ∈ P then wSub ⟨p, h⟩ else 0
  have hw_nonneg : ∀ p, 0 ≤ w p := fun p ↦ by
    dsimp only [w]
    split_ifs with h
    · exact hwFeas.nonneg ⟨p, h⟩
    · exact le_rfl
  have hsum_sub : ∀ (f : Finset V × V → ℝ),
      ∑ p : {p // p ∈ P}, f p.val = ∑ p ∈ P, f p := fun f ↦ sum_coe_sort P f
  have hdual_load : ∀ v : V,
      ∑ p ∈ P.filter (·.2 = v), w p +
        t * ∑ p ∈ P.filter (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v), w p ≤ 1 := by
    intro v
    have hv := hwFeas.le v
    simp only [c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply] at hv
    have hrew : ∑ p : {p // p ∈ P},
          (if p.val.2 = v then (1 : ℝ) else if v ∈ p.val.1 then t else 0) * wSub p =
        ∑ p ∈ P, (if p.2 = v then (1 : ℝ) else if v ∈ p.1 then t else 0) * w p := by
      rw [← hsum_sub]
      refine sum_congr rfl fun p _ ↦ ?_
      simp [w, p.property]
    rw [hrew] at hv
    have hsplit : ∑ p ∈ P, (if p.2 = v then (1 : ℝ) else if v ∈ p.1 then t else 0) * w p =
        ∑ p ∈ P.filter (·.2 = v), w p +
          t * ∑ p ∈ P.filter (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v), w p := by
      rw [← sum_filter_add_sum_filter_not P (·.2 = v)]
      congr 1
      · refine sum_congr rfl fun p hp ↦ ?_
        rw [ite_eq_left (mem_filter.mp hp).2, one_mul]
      · rw [mul_sum]
        have hcongr : ∑ p ∈ P.filter (fun p ↦ ¬p.2 = v),
              (if p.2 = v then (1 : ℝ) else if v ∈ p.1 then t else 0) * w p =
            ∑ p ∈ P.filter (fun p ↦ ¬p.2 = v), if v ∈ p.1 then t * w p else 0 := by
          refine sum_congr rfl fun p hp ↦ ?_
          rw [ite_eq_right (mem_filter.mp hp).2]
          split_ifs <;> ring
        rw [hcongr, ← sum_filter, filter_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext p
        simp only [mem_filter]
        tauto
    linarith
  have hobj_eq : ∑ v : V, y v = (1 + ((r : ℝ) - 1) * t) * ∑ p ∈ P, w p := by
    have hcy : c ⬝ᵥ y = ∑ v : V, y v := by simp [c, dotProduct]
    have hbw : b ⬝ᵥ wSub = (1 + ((r : ℝ) - 1) * t) * ∑ p ∈ P, w p := by
      simp only [b, dotProduct, ← mul_sum]
      congr 1
      rw [← hsum_sub]
      refine sum_congr rfl fun p _ ↦ ?_
      simp [w, p.property]
    linarith
  have hprimal_lb : x * (Fintype.card V : ℝ) ≤ ∑ v : V, y v := by
    refine sum_ge_of_primal_feasible R hV hr ht hx0 hx1 hdeg hyFeas.nonneg ?_
    intro Q u hu hQ
    have hmem : (Q, u) ∈ P := (R.mem_rootedCliqueFinset r (Q, u)).mpr ⟨hQ, hu⟩
    have hle := hyFeas.le_mulVec ⟨(Q, u), hmem⟩
    rwa [hmulVec y ⟨(Q, u), hmem⟩] at hle
  exact ⟨w, hw_nonneg, hdual_load, by linarith⟩

end FractionalKomlos

/-! ### Section 4: Nontrivial Witnesses -/

section Witnesses

/-- Witness: the critical chromatic number of the triangle `K_3` equals `3`. -/
theorem criticalChromaticNumber_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).criticalChromaticNumber = 3 := by
  have hχ : (⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat = 3 := by
    rw [chromaticNumber_top, Fintype.card_fin, ENat.toNat_natCast]
  have hσ : (⊤ : SimpleGraph (Fin 3)).minColorClassSize = 1 := by
    refine le_antisymm ?_ (⊤ : SimpleGraph (Fin 3)).one_le_minColorClassSize
    let c : (⊤ : SimpleGraph (Fin 3)).Coloring
        (Fin (⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat) :=
      (⊤ : SimpleGraph (Fin 3)).recolorOfEquiv (finCongr hχ.symm)
        (⊤ : SimpleGraph (Fin 3)).selfColoring
    have hle := (⊤ : SimpleGraph (Fin 3)).minColorClassSize_le_card_filter c (finCongr hχ.symm 0)
    have hcard : #(Finset.univ.filter fun w : Fin 3 ↦ c w = finCongr hχ.symm 0) = 1 := by
      have heq : (Finset.univ.filter fun w : Fin 3 ↦ c w = finCongr hχ.symm 0) = {0} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact (finCongr hχ.symm).injective.eq_iff
      rw [heq, card_singleton]
    rwa [hcard] at hle
  rw [criticalChromaticNumber_def, hχ, hσ, Fintype.card_fin]
  norm_num

/-- Witness: the critical chromatic number of `K_{1, 2}` equals `3 / 2`. -/
theorem criticalChromaticNumber_completeBipartite_one_two :
    (completeBipartiteGraph (Fin 1) (Fin 2)).criticalChromaticNumber = 3 / 2 := by
  let sizes : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2
  let e : completeBipartiteGraph (Fin 1) (Fin 2) ≃g
      completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (sizes i)) :=
    { toFun := fun v ↦ match v with
        | Sum.inl a => ⟨0, a⟩
        | Sum.inr b => ⟨1, b⟩
      invFun := fun p ↦ match p with
        | ⟨⟨0, _⟩, a⟩ => Sum.inl a
        | ⟨⟨1, _⟩, b⟩ => Sum.inr b
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun ⟨i, a⟩ ↦ by fin_cases i <;> rfl
      map_rel_iff' := by
        intro v w
        cases v <;> cases w <;> simp [completeBipartiteGraph] }
  rw [criticalChromaticNumber_congr e]
  have hbot := criticalChromaticNumber_completeMultipartite_bottlegraph (k := 2) (m := 2)
    le_rfl 0 sizes (by norm_num) (by simp [sizes]) (by simp [sizes])
    (fun i hi ↦ by fin_cases i <;> simp_all [sizes])
  rw [hbot, Fin.sum_univ_two]
  norm_num [sizes]

/-- Witness: joint satisfiability and fractional clique tiling output of
`SimpleGraph.exists_fractional_clique_tiling_of_minDegree_ge` on `K_3` at `r = 3, t = 1, x = 1`. -/
theorem exists_fractional_clique_tiling_top_fin3 :
    ∃ w : Finset (Fin 3) × Fin 3 → ℝ,
      (∀ p, 0 ≤ w p) ∧
      (∀ v : Fin 3,
        ∑ p ∈ ((⊤ : SimpleGraph (Fin 3)).rootedCliqueFinset 3).filter (·.2 = v), w p +
          1 * ∑ p ∈ ((⊤ : SimpleGraph (Fin 3)).rootedCliqueFinset 3).filter
            (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v), w p ≤ 1) ∧
      1 * (Fintype.card (Fin 3) : ℝ) ≤
        (1 + ((3 : ℝ) - 1) * 1) *
          ∑ p ∈ (⊤ : SimpleGraph (Fin 3)).rootedCliqueFinset 3, w p := by
  refine exists_fractional_clique_tiling_of_minDegree_ge (⊤ : SimpleGraph (Fin 3))
    (by simp) (r := 3) (by norm_num) (t := 1) (x := 1) le_rfl (by norm_num) le_rfl ?_
  simp only [minDegree_top, Fintype.card_fin]
  norm_num

end Witnesses

end SimpleGraph

