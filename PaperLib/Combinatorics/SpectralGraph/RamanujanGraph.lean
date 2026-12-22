/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Ramanujan Graphs, Spectral Expanders, and Sharpness Witnesses

This module defines the nontrivial spectral bound `SimpleGraph.nontrivialSpectralBound` and the
Ramanujan graph predicates `SimpleGraph.IsRamanujan` and `SimpleGraph.IsRamanujanGraph` for finite
simple graphs, establishes their basic API and spectrum-multiset characterizations, bridges
Ramanujan graphs to `SimpleGraph.IsSpectralExpander` in the non-bipartite regime via
Perron–Frobenius simplicity and bipartite spectral symmetry, proves a variational Rayleigh lower
bound on the second-largest adjacency eigenvalue of regular graphs, and verifies standard families
(`cycleGraph n`, complete graphs) together with sharp counterexamples.

## Main declarations

- **Nontrivial spectral bound**: `SimpleGraph.nontrivialSpectralBound`,
  `SimpleGraph.nontrivialSpectralBound_def`, `SimpleGraph.nontrivialSpectralBound_nonneg`,
  `SimpleGraph.nontrivialSpectralBound_zero`, `SimpleGraph.nontrivialSpectralBound_le_iff`,
  `SimpleGraph.abs_adjEigenvalues_le_nontrivialSpectralBound`,
  `SimpleGraph.nontrivialSpectralBound_le_iff_forall_mem_spectrumMultiset`,
  `SimpleGraph.Iso.nontrivialSpectralBound_eq`.
- **Ramanujan graph predicates and API**: `SimpleGraph.IsRamanujan`,
  `SimpleGraph.isRamanujan_def`, `SimpleGraph.isRamanujan_iff`, `SimpleGraph.IsRamanujan.one_le`,
  `SimpleGraph.IsRamanujan.connected`, `SimpleGraph.IsRamanujan.nonempty`,
  `SimpleGraph.IsRamanujan.isRegularOfDegree`,
  `SimpleGraph.IsRamanujan.nontrivialSpectralBound_le`,
  `SimpleGraph.IsRamanujan.abs_adjEigenvalues_le`, `SimpleGraph.Iso.isRamanujan_iff`,
  `SimpleGraph.isRamanujan_iff_forall_mem_spectrumMultiset`,
  `SimpleGraph.isRamanujan_iff_sq_le_of_mem_spectrumMultiset`, `SimpleGraph.IsRamanujanGraph`,
  `SimpleGraph.isRamanujanGraph_def`, `SimpleGraph.isRamanujanGraph_iff`,
  `SimpleGraph.Iso.isRamanujanGraph_iff`, `SimpleGraph.IsRegularOfDegree.isRamanujanGraph_iff`.
- **Spectral expander bridge and Rayleigh bound**:
  `SimpleGraph.IsSpectralExpander.isRamanujan`,
  `SimpleGraph.IsSpectralExpander.isRamanujan_of_le`,
  `SimpleGraph.IsRamanujan.isSpectralExpander_of_not_isBipartite`,
  `SimpleGraph.isRamanujan_iff_isSpectralExpander_of_not_isBipartite`,
  `SimpleGraph.IsRamanujan.abs_adjEigenvalues_le_of_lt_last`,
  `SimpleGraph.IsRamanujan.not_isSpectralExpander_of_isBipartite_of_ne_two`,
  `SimpleGraph.IsRegularOfDegree.le_adjEigenvalues_one_of_sum_eq_zero`.
- **Families and sharpness witnesses**: `SimpleGraph.isRamanujan_cycleGraph`,
  `SimpleGraph.isRamanujan_completeGraph`, `SimpleGraph.isRamanujan_completeGraph_fin_two`,
  `SimpleGraph.not_isSpectralExpander_completeGraph_fin_two`,
  `SimpleGraph.completeGraph_fin_two_bipartite_sharpness`, `SimpleGraph.fiveRegularBridgeGraph`,
  `SimpleGraph.fiveRegularBridgeGraph_def`, `SimpleGraph.fiveRegularBridgeGraph_adj`,
  `SimpleGraph.connected_fiveRegularBridgeGraph`,
  `SimpleGraph.isRegularOfDegree_fiveRegularBridgeGraph`,
  `SimpleGraph.thirtyThree_div_seven_le_adjEigenvalues_one_fiveRegularBridgeGraph`,
  `SimpleGraph.not_isRamanujan_fiveRegularBridgeGraph`,
  `SimpleGraph.not_isRamanujanGraph_fiveRegularBridgeGraph`,
  `SimpleGraph.not_isRamanujan_top_fin_one_zero`,
  `SimpleGraph.not_isRamanujanGraph_top_fin_one`.

## References

* Ján Mináč, Lyle Muller, Tung T. Nguyen, Nguyễn Duy Tân, *On the Paley graph of a quadratic
  character*, arXiv:2212.02005 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph

private lemma adjEigenvalues_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) :
    @adjEigenvalues V _ d₁ G r₁ = @adjEigenvalues V _ d₂ G r₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hr : r₁ = r₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd hr
  rfl

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @IsRegularOfDegree V G l₁ d ↔ @IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl
  rfl

private lemma isRegularOfDegree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) {r : ℕ} :
    G.IsRegularOfDegree r ↔ H.IsRegularOfDegree r := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · rw [← e.apply_symm_apply w, e.degree_eq]
    exact h (e.symm w)
  · rw [← e.degree_eq v]
    exact h (e v)

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected :=
  { preconnected := fun u v ↦ by simpa using (hG.preconnected (e.symm u) (e.symm v)).map e.toHom
    nonempty := ⟨e hG.nonempty.some⟩ }

private lemma adjSpectralRadius_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.adjSpectralRadius = (r : ℝ) := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  have hAv : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (r : ℝ) • (1 : V → ℝ) := by
    ext v
    simpa [Pi.one_def] using
      G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hAv

/-! ### 1. Nontrivial Spectral Bound -/

section NontrivialSpectralBound

/-- Maximum of `|G.adjEigenvalues i|` over all indices `i` satisfying
`|G.adjEigenvalues i| < (r : ℝ)`, defaulting to `0` when no such index exists. -/
noncomputable def nontrivialSpectralBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) : ℝ := by
  classical
  exact
    let S : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun i ↦ |G.adjEigenvalues i| < (r : ℝ)
    if hS : S.Nonempty then S.sup' hS fun i ↦ |G.adjEigenvalues i| else 0

/-- Definitional expansion of `SimpleGraph.nontrivialSpectralBound`. -/
theorem nontrivialSpectralBound_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    G.nontrivialSpectralBound r =
      if hS : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
          |G.adjEigenvalues i| < (r : ℝ)).Nonempty then
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
          |G.adjEigenvalues i| < (r : ℝ)).sup' hS fun i ↦ |G.adjEigenvalues i|
      else 0 := by
  classical
  rw [nontrivialSpectralBound]
  set S₁ : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun i ↦
      |@adjEigenvalues V _ (Classical.decEq V) G (Classical.decRel G.Adj) i| < (r : ℝ)
  set S₂ : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun i ↦
      |@adjEigenvalues V _ inferInstance G inferInstance i| < (r : ℝ)
  have hS_eq : S₁ = S₂ := by
    ext i
    simp [S₁, S₂, adjEigenvalues_congr (Classical.decEq V) inferInstance
      (Classical.decRel G.Adj) inferInstance]
  by_cases h₁ : S₁.Nonempty
  · have h₂ : S₂.Nonempty := hS_eq ▸ h₁
    rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)]
    refine le_antisymm
      (Finset.sup'_le _ _ fun i hi ↦ ?_) (Finset.sup'_le _ _ fun i hi ↦ ?_)
    · have hi' : i ∈ S₂ := hS_eq ▸ hi
      rw [adjEigenvalues_congr (Classical.decEq V) inferInstance (Classical.decRel G.Adj)
        inferInstance]
      exact Finset.le_sup' (fun j ↦ |G.adjEigenvalues j|) hi'
    · have hi' : i ∈ S₁ := hS_eq.symm ▸ hi
      rw [← adjEigenvalues_congr (Classical.decEq V) inferInstance (Classical.decRel G.Adj)
        inferInstance]
      exact Finset.le_sup'
        (fun j ↦ |@adjEigenvalues V _ (Classical.decEq V) G (Classical.decRel G.Adj) j|) hi'
  · have h₂ : ¬ S₂.Nonempty := fun h ↦ h₁ (hS_eq.symm ▸ h)
    rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂)]

/-- Nonnegativity of `SimpleGraph.nontrivialSpectralBound`. -/
theorem nontrivialSpectralBound_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    0 ≤ G.nontrivialSpectralBound r := by
  classical
  rw [nontrivialSpectralBound_def]
  split_ifs with hS
  · obtain ⟨i, hi⟩ := hS
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |G.adjEigenvalues j|) hi)
  · exact le_rfl

/-- At `r = 0`, no eigenvalue satisfies `|λ| < 0`, so `G.nontrivialSpectralBound 0 = 0`. -/
@[simp]
theorem nontrivialSpectralBound_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.nontrivialSpectralBound 0 = 0 := by
  classical
  rw [nontrivialSpectralBound_def]
  split_ifs with hS
  · obtain ⟨i, hi⟩ := hS
    have hlt := (Finset.mem_filter.mp hi).2
    norm_num at hlt
    exact absurd hlt (not_lt_of_ge (abs_nonneg _))
  · rfl

/-- For `0 ≤ M`, `G.nontrivialSpectralBound r ≤ M` holds if and only if every eigenvalue with
`|G.adjEigenvalues i| < (r : ℝ)` satisfies `|G.adjEigenvalues i| ≤ M`. -/
theorem nontrivialSpectralBound_le_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    G.nontrivialSpectralBound r ≤ M ↔
      ∀ i : Fin (Fintype.card V), |G.adjEigenvalues i| < (r : ℝ) → |G.adjEigenvalues i| ≤ M := by
  classical
  rw [nontrivialSpectralBound_def]
  split_ifs with hS
  · exact ⟨fun h i hi ↦
      (Finset.le_sup' (fun j ↦ |G.adjEigenvalues j|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).trans h,
      fun h ↦ Finset.sup'_le _ _ fun i hi ↦ h i (Finset.mem_filter.mp hi).2⟩
  · have hnone : ∀ i : Fin (Fintype.card V), ¬ |G.adjEigenvalues i| < (r : ℝ) := fun i hi ↦
      hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    exact ⟨fun _ i hi ↦ absurd hi (hnone i), fun _ ↦ hM⟩

/-- Every real adjacency eigenvalue with `|G.adjEigenvalues i| < (r : ℝ)` is bounded in absolute
value by `G.nontrivialSpectralBound r`. -/
theorem abs_adjEigenvalues_le_nontrivialSpectralBound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {i : Fin (Fintype.card V)}
    (hi : |G.adjEigenvalues i| < (r : ℝ)) :
    |G.adjEigenvalues i| ≤ G.nontrivialSpectralBound r := by
  classical
  rw [nontrivialSpectralBound_def]
  have hmem : i ∈ Finset.univ.filter fun j : Fin (Fintype.card V) ↦
      |G.adjEigenvalues j| < (r : ℝ) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  rw [dite_eq_left_of_eq_true (eq_true ⟨i, hmem⟩)]
  exact Finset.le_sup' (fun j ↦ |G.adjEigenvalues j|) hmem

/-- Spectrum-multiset characterization of `G.nontrivialSpectralBound r ≤ M` for `0 ≤ M`. -/
theorem nontrivialSpectralBound_le_iff_forall_mem_spectrumMultiset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    G.nontrivialSpectralBound r ≤ M ↔
      ∀ θ ∈ G.spectrumMultiset, |θ| < (r : ℝ) → |θ| ≤ M := by
  rw [nontrivialSpectralBound_le_iff G r hM, G.spectrumMultiset_eq_map_adjEigenvalues]
  refine ⟨fun h θ hθ hlt ↦ ?_, fun h i hlt ↦ h (G.adjEigenvalues i) ?_ hlt⟩
  · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hθ
    exact h i hlt
  · exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩

/-- Isomorphic finite simple graphs have equal nontrivial spectral bounds. -/
theorem Iso.nontrivialSpectralBound_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    G.nontrivialSpectralBound r = H.nontrivialSpectralBound r := by
  classical
  let c := finCongr (Fintype.card_congr e.toEquiv)
  have hfun : G.adjEigenvalues = H.adjEigenvalues ∘ c := e.adjEigenvalues_eq
  refine le_antisymm ?_ ?_
  · rw [nontrivialSpectralBound_le_iff G r (H.nontrivialSpectralBound_nonneg r)]
    intro i hi
    rw [congrFun hfun i] at hi ⊢
    exact abs_adjEigenvalues_le_nontrivialSpectralBound hi
  · rw [nontrivialSpectralBound_le_iff H r (G.nontrivialSpectralBound_nonneg r)]
    intro j hj
    have hc : G.adjEigenvalues (c.symm j) = H.adjEigenvalues j := by
      simpa [c] using congrFun hfun (c.symm j)
    rw [← hc] at hj ⊢
    exact abs_adjEigenvalues_le_nontrivialSpectralBound hj

end NontrivialSpectralBound

/-! ### 2. Ramanujan Graphs and Basic API -/

section RamanujanPredicate

/-- A finite simple graph `G` is an **`r`-regular Ramanujan graph** if `1 ≤ r`, `G` is connected
and `r`-regular, and its nontrivial spectral bound satisfies
`G.nontrivialSpectralBound r ≤ 2 * Real.sqrt ((r : ℝ) - 1)`. -/
def IsRamanujan {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : Prop := by
  classical
  exact 1 ≤ r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧
    G.nontrivialSpectralBound r ≤ 2 * Real.sqrt ((r : ℝ) - 1)

/-- Characterization of `SimpleGraph.IsRamanujan` with an explicit `LocallyFinite` instance. -/
@[grind =]
theorem isRamanujan_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [LocallyFinite G] (r : ℕ) :
    G.IsRamanujan r ↔
      1 ≤ r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧
        G.nontrivialSpectralBound r ≤ 2 * Real.sqrt ((r : ℝ) - 1) := by
  classical
  simp only [IsRamanujan, isRegularOfDegree_congr inferInstance _]

/-- Definitional equality for `SimpleGraph.IsRamanujan`. -/
theorem isRamanujan_def {V : Type*} [Fintype V] (G : SimpleGraph V) [LocallyFinite G] (r : ℕ) :
    G.IsRamanujan r =
      (1 ≤ r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧
        G.nontrivialSpectralBound r ≤ 2 * Real.sqrt ((r : ℝ) - 1)) :=
  propext (isRamanujan_iff G r)

section Accessors

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

/-- Every `r`-regular Ramanujan graph satisfies `1 ≤ r`. -/
theorem IsRamanujan.one_le (h : G.IsRamanujan r) : 1 ≤ r := by
  classical exact (isRamanujan_iff G r).mp h |>.1

/-- Every Ramanujan graph is connected. -/
theorem IsRamanujan.connected (h : G.IsRamanujan r) : G.Connected := by
  classical exact ((isRamanujan_iff G r).mp h).2.1

/-- The vertex type of a Ramanujan graph is nonempty. -/
theorem IsRamanujan.nonempty (h : G.IsRamanujan r) : Nonempty V :=
  h.connected.nonempty

/-- Every `r`-regular Ramanujan graph is `r`-regular. -/
theorem IsRamanujan.isRegularOfDegree [LocallyFinite G] (h : G.IsRamanujan r) :
    G.IsRegularOfDegree r := by
  classical
  exact (isRegularOfDegree_congr _ _ r).mpr ((isRamanujan_iff G r).mp h).2.2.1

/-- The nontrivial spectral bound of an `r`-regular Ramanujan graph is at most
`2 * Real.sqrt ((r : ℝ) - 1)`. -/
theorem IsRamanujan.nontrivialSpectralBound_le (h : G.IsRamanujan r) :
    G.nontrivialSpectralBound r ≤ 2 * Real.sqrt ((r : ℝ) - 1) := by
  classical exact ((isRamanujan_iff G r).mp h).2.2.2

/-- Every nontrivial real adjacency eigenvalue (`|G.adjEigenvalues i| < r`) of an `r`-regular
Ramanujan graph satisfies `|G.adjEigenvalues i| ≤ 2 * Real.sqrt ((r : ℝ) - 1)`. -/
theorem IsRamanujan.abs_adjEigenvalues_le [DecidableEq V] [DecidableRel G.Adj]
    (h : G.IsRamanujan r) {i : Fin (Fintype.card V)} (hi : |G.adjEigenvalues i| < (r : ℝ)) :
    |G.adjEigenvalues i| ≤ 2 * Real.sqrt ((r : ℝ) - 1) :=
  (abs_adjEigenvalues_le_nontrivialSpectralBound hi).trans h.nontrivialSpectralBound_le

end Accessors

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsRamanujan`. -/
theorem Iso.isRamanujan_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {r : ℕ} :
    G.IsRamanujan r ↔ H.IsRamanujan r := by
  classical
  rw [SimpleGraph.isRamanujan_iff, SimpleGraph.isRamanujan_iff, e.nontrivialSpectralBound_eq r]
  exact and_congr_right fun _ ↦
    and_congr ⟨connected_of_iso e, connected_of_iso e.symm⟩
      (and_congr (isRegularOfDegree_of_iso e) Iff.rfl)

/-- Spectrum-multiset characterization of `SimpleGraph.IsRamanujan`. -/
theorem isRamanujan_iff_forall_mem_spectrumMultiset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    G.IsRamanujan r ↔
      1 ≤ r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧
        ∀ θ ∈ G.spectrumMultiset, |θ| < (r : ℝ) → |θ| ≤ 2 * Real.sqrt ((r : ℝ) - 1) := by
  rw [isRamanujan_iff,
    nontrivialSpectralBound_le_iff_forall_mem_spectrumMultiset G r (by positivity)]

/-- Squared-eigenvalue characterization of `SimpleGraph.IsRamanujan` for connected `r`-regular
graphs with `1 ≤ r`. -/
theorem isRamanujan_iff_sq_le_of_mem_spectrumMultiset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree r) :
    G.IsRamanujan r ↔
      ∀ θ ∈ G.spectrumMultiset, |θ| < (r : ℝ) → θ ^ 2 ≤ 4 * ((r : ℝ) - 1) := by
  rw [isRamanujan_iff_forall_mem_spectrumMultiset]
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  refine ⟨fun ⟨_, _, _, h⟩ θ hθ hlt ↦ ?_, fun h ↦ ⟨hr, hconn, hreg, fun θ hθ hlt ↦ ?_⟩⟩
  · have hsq : |θ| ^ 2 ≤ (2 * Real.sqrt ((r : ℝ) - 1)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg θ) (h θ hθ hlt) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hr1] at hsq
    linarith
  · have hsq : |θ| ^ 2 ≤ (2 * Real.sqrt ((r : ℝ) - 1)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hr1]
      linarith [h θ hθ hlt]
    exact (sq_le_sq₀ (abs_nonneg θ) (by positivity)).mp hsq

/-- A finite simple graph `G` is a **Ramanujan graph** if it is `r`-regular Ramanujan for some
degree `r : ℕ`. -/
def IsRamanujanGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ r : ℕ, G.IsRamanujan r

/-- Definitional equality for `SimpleGraph.IsRamanujanGraph`. -/
theorem isRamanujanGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsRamanujanGraph = (∃ r : ℕ, G.IsRamanujan r) :=
  rfl

/-- Characterization of `SimpleGraph.IsRamanujanGraph`. -/
@[grind =]
theorem isRamanujanGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsRamanujanGraph ↔ ∃ r : ℕ, G.IsRamanujan r :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsRamanujanGraph`. -/
theorem Iso.isRamanujanGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsRamanujanGraph ↔ H.IsRamanujanGraph :=
  exists_congr fun _ ↦ e.isRamanujan_iff

/-- For an `r`-regular finite simple graph, `G.IsRamanujanGraph ↔ G.IsRamanujan r`. -/
theorem IsRegularOfDegree.isRamanujanGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [LocallyFinite G] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.IsRamanujanGraph ↔ G.IsRamanujan r := by
  refine ⟨fun ⟨r', hr'⟩ ↦ ?_, fun h ↦ ⟨r, h⟩⟩
  obtain ⟨v₀⟩ := hr'.connected.nonempty
  have h1 := hreg.degree_eq v₀
  have h2 := hr'.isRegularOfDegree.degree_eq v₀
  have hr_eq : r = r' := by omega
  rwa [hr_eq]

end RamanujanPredicate

/-! ### 3. Spectral Expander Bridge and Variational Rayleigh Bound -/

section ExpanderBridgeAndRayleigh

private lemma adjEigenvalues_zero_eq_of_connected_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree r) :
    G.adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩ = (r : ℝ) := by
  have : Nonempty V := hconn.nonempty
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, adjSpectralRadius_eq_of_isRegularOfDegree hreg]

private lemma adjEigenvalues_lt_of_pos_of_connected_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree r) {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    G.adjEigenvalues i < (r : ℝ) := by
  have : Nonempty V := hconn.nonempty
  have hle : G.adjEigenvalues i ≤ (r : ℝ) := by
    rw [← adjEigenvalues_zero_eq_of_connected_regular hconn hreg]
    exact G.adjEigenvalues_antitone (Fin.zero_le i)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmult : G.eigenvalueMultiplicity (r : ℝ) = 1 := by
    rw [← adjSpectralRadius_eq_of_isRegularOfDegree hreg]
    exact hconn.eigenvalueMultiplicity_adjSpectralRadius
  rw [eigenvalueMultiplicity_eq_card_filter_adjEigenvalues] at hmult
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hne : i₀ ≠ i := fun h ↦ by
    have h0 : (i₀ : ℕ) = (i : ℕ) := congrArg Fin.val h
    simp [i₀] at h0
    omega
  have hsub : ({i₀, i} : Finset (Fin (Fintype.card V))) ⊆
      Finset.univ.filter fun j ↦ G.adjEigenvalues j = (r : ℝ) := by
    intro j hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact adjEigenvalues_zero_eq_of_connected_regular hconn hreg
    · rw [Finset.mem_singleton.mp hj']
      exact heq
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, hmult] at hcard
  omega

/-- Every `(r, 2 * Real.sqrt ((r : ℝ) - 1))`-spectral expander with `1 ≤ r` is `r`-regular
Ramanujan. -/
theorem IsSpectralExpander.isRamanujan {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (h : G.IsSpectralExpander r (2 * Real.sqrt ((r : ℝ) - 1))) (hr : 1 ≤ r) :
    G.IsRamanujan r := by
  classical
  rw [isRamanujan_iff]
  refine ⟨hr, h.connected, h.isRegularOfDegree, ?_⟩
  rw [nontrivialSpectralBound_le_iff G r (by positivity)]
  intro i hi
  have : Nonempty V := h.nonempty
  have h0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (r : ℝ) := h.adjEigenvalues_zero_eq
  have hi_pos : 0 < (i : ℕ) := by
    by_contra h0i
    have hle0 : (i : ℕ) = 0 := by omega
    have hieq : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hle0
    rw [hieq, h0, abs_of_nonneg (Nat.cast_nonneg r)] at hi
    exact (lt_irrefl (r : ℝ)) hi
  exact h.abs_adjEigenvalues_le hi_pos

/-- Any `(r, μ)`-spectral expander with `1 ≤ r` and `μ ≤ 2 * Real.sqrt ((r : ℝ) - 1)` is
`r`-regular Ramanujan. -/
theorem IsSpectralExpander.isRamanujan_of_le {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {μ : ℝ} (h : G.IsSpectralExpander r μ) (hr : 1 ≤ r)
    (hμ : μ ≤ 2 * Real.sqrt ((r : ℝ) - 1)) :
    G.IsRamanujan r :=
  (h.mono hμ).isRamanujan hr

/-- Every non-bipartite `r`-regular Ramanujan graph is a `(r, 2 * Real.sqrt ((r : ℝ) - 1))`-spectral
expander. -/
theorem IsRamanujan.isSpectralExpander_of_not_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (h : G.IsRamanujan r) (hnb : ¬ G.IsBipartite) :
    G.IsSpectralExpander r (2 * Real.sqrt ((r : ℝ) - 1)) := by
  classical
  rw [isSpectralExpander_iff]
  refine ⟨by positivity, h.isRegularOfDegree, h.connected, fun i hi ↦ ?_⟩
  have : Nonempty V := h.nonempty
  have hup : G.adjEigenvalues i < (r : ℝ) :=
    adjEigenvalues_lt_of_pos_of_connected_regular h.connected h.isRegularOfDegree hi
  have hlo : -(r : ℝ) < G.adjEigenvalues i := by
    have hlt := h.connected.neg_adjSpectralRadius_lt_adjEigenvalues hnb i
    rwa [adjSpectralRadius_eq_of_isRegularOfDegree h.isRegularOfDegree] at hlt
  exact h.abs_adjEigenvalues_le (abs_lt.mpr ⟨hlo, hup⟩)

/-- For a non-bipartite finite simple graph with `1 ≤ r`, being `r`-regular Ramanujan is
equivalent to being an `(r, 2 * Real.sqrt ((r : ℝ) - 1))`-spectral expander. -/
theorem isRamanujan_iff_isSpectralExpander_of_not_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (hnb : ¬ G.IsBipartite) (hr : 1 ≤ r) :
    G.IsRamanujan r ↔ G.IsSpectralExpander r (2 * Real.sqrt ((r : ℝ) - 1)) :=
  ⟨fun h ↦ h.isSpectralExpander_of_not_isBipartite hnb, fun h ↦ h.isRamanujan hr⟩

/-- In any `r`-regular Ramanujan graph (bipartite or not), every interior eigenvalue index
`0 < i.1` and `i.1 < Fintype.card V - 1` satisfies
`|G.adjEigenvalues i| ≤ 2 * Real.sqrt ((r : ℝ) - 1)`. -/
theorem IsRamanujan.abs_adjEigenvalues_le_of_lt_last {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (h : G.IsRamanujan r)
    {i : Fin (Fintype.card V)} (hi_pos : 0 < (i : ℕ)) (hi_last : (i : ℕ) < Fintype.card V - 1) :
    |G.adjEigenvalues i| ≤ 2 * Real.sqrt ((r : ℝ) - 1) := by
  have : Nonempty V := h.nonempty
  have hup : G.adjEigenvalues i < (r : ℝ) :=
    adjEigenvalues_lt_of_pos_of_connected_regular h.connected h.isRegularOfDegree hi_pos
  have hlo : -(r : ℝ) < G.adjEigenvalues i := by
    by_cases hbip : G.IsBipartite
    · have hge : -(r : ℝ) ≤ G.adjEigenvalues i := by
        have h1 := G.neg_adjSpectralRadius_le_adjEigenvalues i
        rwa [adjSpectralRadius_eq_of_isRegularOfDegree h.isRegularOfDegree] at h1
      refine lt_of_le_of_ne hge fun heq ↦ ?_
      have hmult : G.eigenvalueMultiplicity (-(r : ℝ)) = 1 := by
        rw [hbip.eigenvalueMultiplicity_neg, ← adjSpectralRadius_eq_of_isRegularOfDegree
          h.isRegularOfDegree]
        exact h.connected.eigenvalueMultiplicity_adjSpectralRadius
      rw [eigenvalueMultiplicity_eq_card_filter_adjEigenvalues] at hmult
      let ilast : Fin (Fintype.card V) :=
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      have hne : i ≠ ilast := fun h0 ↦ by
        have hv : (i : ℕ) = (ilast : ℕ) := congrArg Fin.val h0
        simp [ilast] at hv
        omega
      have hilast : G.adjEigenvalues ilast = -(r : ℝ) := by
        have h1 := h.connected.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite.mpr hbip
        rwa [adjSpectralRadius_eq_of_isRegularOfDegree h.isRegularOfDegree] at h1
      have hsub : ({i, ilast} : Finset (Fin (Fintype.card V))) ⊆
          Finset.univ.filter fun j ↦ G.adjEigenvalues j = -(r : ℝ) := by
        intro j hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact heq.symm
        · rw [Finset.mem_singleton.mp hj']
          exact hilast
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne, hmult] at hcard
      omega
    · have hlt := h.connected.neg_adjSpectralRadius_lt_adjEigenvalues hbip i
      rwa [adjSpectralRadius_eq_of_isRegularOfDegree h.isRegularOfDegree] at hlt
  exact h.abs_adjEigenvalues_le (abs_lt.mpr ⟨hlo, hup⟩)

/-- Every bipartite `r`-regular Ramanujan graph with `r ≠ 2` fails to be an
`(r, 2 * Real.sqrt ((r : ℝ) - 1))`-spectral expander because `|-r| = r > 2 * √(r - 1)`. -/
theorem IsRamanujan.not_isSpectralExpander_of_isBipartite_of_ne_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (h : G.IsRamanujan r) (hbip : G.IsBipartite) (hne : r ≠ 2) :
    ¬ G.IsSpectralExpander r (2 * Real.sqrt ((r : ℝ) - 1)) := by
  classical
  intro hexp
  have : Nonempty V := h.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdeg_pos : 0 < G.degree v₀ := by
    rw [h.isRegularOfDegree.degree_eq v₀]
    exact h.one_le
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by rwa [G.card_neighborFinset_eq_degree])
  have hadj : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp hw₀
  have : Nontrivial V := ⟨⟨v₀, w₀, G.ne_of_adj hadj⟩⟩
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  let ilast : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hilast_pos : 0 < (ilast : ℕ) := by
    simp only [ilast]
    omega
  have hilast_eq : G.adjEigenvalues ilast = -(r : ℝ) := by
    have h1 := h.connected.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite.mpr hbip
    rwa [adjSpectralRadius_eq_of_isRegularOfDegree h.isRegularOfDegree] at h1
  have hbound := hexp.abs_adjEigenvalues_le hilast_pos
  rw [hilast_eq, abs_neg, abs_of_nonneg (Nat.cast_nonneg r)] at hbound
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast h.one_le
    linarith
  have hsq : (r : ℝ) ^ 2 ≤ (2 * Real.sqrt ((r : ℝ) - 1)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg r) hbound 2
  rw [mul_pow, Real.sq_sqrt hr1] at hsq
  have hpos_diff : ((r : ℝ) - 2) ^ 2 ≤ 0 := by linarith
  have hzero : (r : ℝ) - 2 = 0 := sq_eq_zero_iff.mp (le_antisymm hpos_diff (sq_nonneg _))
  have hr_eq : (r : ℝ) = ((2 : ℕ) : ℝ) := by
    norm_num
    linarith
  exact hne (Nat.cast_injective hr_eq)

/-- **Variational Rayleigh lower bound for the second-largest eigenvalue of regular graphs**:
if `G` is an `r`-regular graph on `V` with `2 ≤ Fintype.card V`, and `v : V → ℝ` is a nonzero
mean-zero vector satisfying `c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)`, then
`c ≤ G.adjEigenvalues ⟨1, hV⟩`. -/
theorem IsRegularOfDegree.le_adjEigenvalues_one_of_sum_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V) {v : V → ℝ}
    (hv_ne : v ≠ 0) (hv_sum : ∑ x : V, v x = 0) {c : ℝ}
    (hray : c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) :
    c ≤ G.adjEigenvalues ⟨1, hV⟩ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hv_pos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := v)).mpr hv_ne
  have hrad : G.adjSpectralRadius = (r : ℝ) := adjSpectralRadius_eq_of_isRegularOfDegree hreg
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, hV⟩
  have hlam0 : G.adjEigenvalues i₀ = (r : ℝ) := by
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, hrad]
  by_cases hlam1 : G.adjEigenvalues i₁ = (r : ℝ)
  · have htop : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ G.adjEigenvalues i₁ * (v ⬝ᵥ v) := by
      rw [hlam1, ← hrad]
      exact G.adjSpectralRadius_dotProduct_mulVec_le v
    exact le_of_mul_le_mul_right (hray.trans htop) hv_pos
  · have hlam1_lt : G.adjEigenvalues i₁ < (r : ℝ) :=
      lt_of_le_of_ne (hlam0 ▸ G.adjEigenvalues_antitone (Fin.zero_le i₁)) hlam1
    have hne_r : ∀ j : Fin (Fintype.card V), j ≠ i₀ → G.adjEigenvalues j ≠ (r : ℝ) := fun j hj0 ↦ by
      have hj1 : i₁ ≤ j := Fin.le_def.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero
        fun h0 ↦ hj0 (Fin.ext h0)))
      exact ((G.adjEigenvalues_antitone hj1).trans_lt hlam1_lt).ne
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
    let T := (G.adjMatrix ℝ).toEuclideanLin
    have hT_symm : T.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
    have hb_eig : ∀ j : Fin (Fintype.card V), T (b j) = G.adjEigenvalues j • b j := fun j ↦ by
      have heig_val : G.isHermitian_adjMatrix_real.eigenvalues (e j) = G.adjEigenvalues j := by
        simp [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def]
      apply WithLp.ofLp_injective 2
      simpa [T, Matrix.toLpLin_apply, b, OrthonormalBasis.reindex_apply, heig_val] using
        G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e j)
    let ones : V → ℝ := Function.const V 1
    let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 ones
    have hT_ones : T onesE = (r : ℝ) • onesE := by
      apply WithLp.ofLp_injective 2
      ext x
      simp [T, Matrix.toLpLin_apply, onesE, ones, hreg.degree_eq x]
    have hones_orth : ∀ j : Fin (Fintype.card V), j ≠ i₀ → inner ℝ (b j) onesE = 0 := by
      intro j hj0
      have h1 : G.adjEigenvalues j * inner ℝ (b j) onesE = (r : ℝ) * inner ℝ (b j) onesE := by
        calc G.adjEigenvalues j * inner ℝ (b j) onesE
            = inner ℝ (G.adjEigenvalues j • b j) onesE := by rw [inner_smul_left]; simp
          _ = inner ℝ (T (b j)) onesE := by rw [hb_eig j]
          _ = inner ℝ (b j) (T onesE) := hT_symm (b j) onesE
          _ = inner ℝ (b j) ((r : ℝ) • onesE) := by rw [hT_ones]
          _ = (r : ℝ) * inner ℝ (b j) onesE := by rw [inner_smul_right]
      have hmul : (G.adjEigenvalues j - (r : ℝ)) * inner ℝ (b j) onesE = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hne_r j hj0))
    have hones_repr : onesE = inner ℝ (b i₀) onesE • b i₀ := by
      conv_lhs => rw [← b.sum_repr' onesE]
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hones_orth j hj, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    have hones_inn_ne : inner ℝ (b i₀) onesE ≠ 0 := by
      intro h0
      have hzero : onesE = 0 := by rw [hones_repr, h0, zero_smul]
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have := congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v₀) hzero
      simp [onesE, ones] at this
    let vE : EuclideanSpace ℝ V := WithLp.toLp 2 v
    have hbv0 : inner ℝ (b i₀) vE = 0 := by
      have h0 : inner ℝ onesE vE = 0 := by
        simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, onesE,
          ones, Function.const_apply, mul_one, vE] using hv_sum
      have h1 : inner ℝ onesE vE = inner ℝ (b i₀) onesE * inner ℝ (b i₀) vE := by
        conv_lhs => rw [hones_repr, inner_smul_left]
        simp
      rw [h1] at h0
      exact (mul_eq_zero.mp h0).resolve_left hones_inn_ne
    have hnorm_v : v ⬝ᵥ v = ∑ j : Fin (Fintype.card V), (inner ℝ (b j) vE) ^ 2 := by
      have hn : v ⬝ᵥ v = ‖vE‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [vE, dotProduct, sq]
      rw [hn, ← b.sum_sq_norm_inner_right vE]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]
    have hrepr_Tv : ∀ j : Fin (Fintype.card V),
        b.repr (T vE) j = G.adjEigenvalues j * inner ℝ (b j) vE := fun j ↦ by
      rw [b.repr_apply_apply, ← hT_symm (b j) vE, hb_eig j, inner_smul_left]
      simp
    have hquad_v : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) =
        ∑ j : Fin (Fintype.card V), G.adjEigenvalues j * (inner ℝ (b j) vE) ^ 2 := by
      have h1 : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = inner ℝ vE (T vE) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        rfl
      rw [h1, ← b.repr.inner_map_map vE (T vE), EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      simp only [dotProduct, hrepr_Tv, b.repr_apply_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hquad_le : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ G.adjEigenvalues i₁ * (v ⬝ᵥ v) := by
      rw [hquad_v, hnorm_v, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hbv0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hj1 : i₁ ≤ j := Fin.le_def.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero
        fun h0 ↦ hj0 (Fin.ext h0)))
      exact mul_le_mul_of_nonneg_right (G.adjEigenvalues_antitone hj1) (sq_nonneg _)
    exact le_of_mul_le_mul_right (hray.trans hquad_le) hv_pos

end ExpanderBridgeAndRayleigh

/-! ### 4. Standard Families and Sharpness Witnesses -/

section FamiliesAndWitnesses

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is a `2`-regular Ramanujan graph. -/
theorem isRamanujan_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (SimpleGraph.cycleGraph n).IsRamanujan 2 := by
  rw [isRamanujan_iff]
  have hconn : (SimpleGraph.cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact connected_cycleGraph_add_one
  have hreg : (SimpleGraph.cycleGraph n).IsRegularOfDegree 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact fun _ ↦ cycleGraph_degree_three_le
  refine ⟨by omega, hconn, hreg, ?_⟩
  rw [nontrivialSpectralBound_le_iff _ 2 (by positivity)]
  intro i hi
  have h2 : 2 * Real.sqrt (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [h2]
  exact hi.le

private lemma eq_card_sub_one_or_eq_neg_one_of_mem_spectrumMultiset_top {V : Type*} [Fintype V]
    [DecidableEq V] [DecidableRel (⊤ : SimpleGraph V).Adj] {θ : ℝ}
    (hθ : θ ∈ (⊤ : SimpleGraph V).spectrumMultiset) :
    θ = (Fintype.card V : ℝ) - 1 ∨ θ = -1 := by
  obtain ⟨v, hv_ne, hv_mem⟩ :=
    ((⊤ : SimpleGraph V).mem_spectrumMultiset_iff_exists_eigenvector θ).mp hθ
  have hrow : ∀ x : V, (∑ y : V, v y) - v x = θ * v x := fun x ↦ by
    have hx := congrFun (((⊤ : SimpleGraph V).mem_eigenspace_iff θ v).mp hv_mem) x
    rw [adjMatrix_mulVec_apply] at hx
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    have hsum : (∑ y ∈ (⊤ : SimpleGraph V).neighborFinset x, v y) = (∑ y : V, v y) - v x := by
      have huniv : (⊤ : SimpleGraph V).neighborFinset x = Finset.univ.erase x := by
        ext y
        simp [mem_neighborFinset, ne_comm]
      rw [huniv, ← Finset.add_sum_erase Finset.univ v (Finset.mem_univ x)]
      ring
    linarith
  by_cases hsum : ∑ y : V, v y = 0
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne
    exact Or.inr (mul_right_cancel₀ hx (by linarith [hrow x]))
  · have htot := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hrow x
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at htot
    exact Or.inl (mul_right_cancel₀ hsum (by linarith))

/-- Every complete graph `⊤ : SimpleGraph V` with `2 ≤ Fintype.card V` is an
`(|V| - 1)`-regular Ramanujan graph. -/
theorem isRamanujan_completeGraph {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsRamanujan (Fintype.card V - 1) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 : 1 ≤ Fintype.card V - 1 := by omega
  refine (isRamanujan_iff_sq_le_of_mem_spectrumMultiset h1 connected_top
    IsRegularOfDegree.top).mpr fun θ hθ hlt ↦ ?_
  have hr : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rcases eq_card_sub_one_or_eq_neg_one_of_mem_spectrumMultiset_top hθ with htop | hneg
  · rw [htop, ← hr, abs_of_nonneg (Nat.cast_nonneg _)] at hlt
    exact absurd hlt (lt_irrefl _)
  · rw [hneg, abs_neg, abs_one] at hlt
    have h2 : (2 : ℕ) ≤ Fintype.card V - 1 := by
      have h1lt : (1 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := hlt
      exact_mod_cast (by exact_mod_cast h1lt : (1 : ℕ) < Fintype.card V - 1)
    have h2r : (2 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [hneg]
    linarith

/-- Bipartite witness: `K₂ = completeGraph (Fin 2)` is `1`-regular Ramanujan. -/
theorem isRamanujan_completeGraph_fin_two : (completeGraph (Fin 2)).IsRamanujan 1 := by
  simpa using isRamanujan_completeGraph (V := Fin 2) (by decide)

/-- Bipartite sharpness: `K₂ = completeGraph (Fin 2)` is not a
`(1, 2 * Real.sqrt ((1 : ℝ) - 1))`-spectral expander because `2 * √(1 - 1) = 0` while `|-1| = 1`. -/
theorem not_isSpectralExpander_completeGraph_fin_two :
    ¬ (completeGraph (Fin 2)).IsSpectralExpander 1 (2 * Real.sqrt ((1 : ℝ) - 1)) := fun h ↦ by
  have hpos := h.mu_pos (by decide)
  norm_num at hpos

/-- Combined bipartite sharpness witness on `Fin 2`: `K₂` is bipartite and `1`-regular Ramanujan,
yet fails `IsSpectralExpander 1 (2 * Real.sqrt ((1 : ℝ) - 1))`. -/
theorem completeGraph_fin_two_bipartite_sharpness :
    (completeGraph (Fin 2)).IsBipartite ∧
      (completeGraph (Fin 2)).IsRamanujan 1 ∧
      ¬ (completeGraph (Fin 2)).IsSpectralExpander 1 (2 * Real.sqrt ((1 : ℝ) - 1)) :=
  ⟨⟨Coloring.mk id fun h ↦ h⟩, isRamanujan_completeGraph_fin_two,
    not_isSpectralExpander_completeGraph_fin_two⟩

/-- The `14`-vertex `5`-regular connected non-Ramanujan graph on `Bool × Fin 7`, formed by taking
two copies of `K₇` minus `{0, 1}`, `{2, 3}`, `{4, 5}`, `{5, 6}` and joining them by the single
bridge edge `(false, 5) ~ (true, 5)`. -/
def fiveRegularBridgeGraph : SimpleGraph (Bool × Fin 7) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2 ∧
        s(u.2, v.2) ∉ ({s(0, 1), s(2, 3), s(4, 5), s(5, 6)} : Finset (Sym2 (Fin 7)))) ∨
      (u.1 ≠ v.1 ∧ u.2 = 5 ∧ v.2 = 5)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm, by simpa [Sym2.eq_swap] using h3⟩
    · exact Or.inr ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h2, _⟩ | ⟨h1, _, _⟩
    · exact h2 rfl
    · exact h1 rfl⟩

/-- Definitional expansion of `SimpleGraph.fiveRegularBridgeGraph`. -/
theorem fiveRegularBridgeGraph_def :
    fiveRegularBridgeGraph =
      { Adj := fun u v : Bool × Fin 7 ↦
          (u.1 = v.1 ∧ u.2 ≠ v.2 ∧
              s(u.2, v.2) ∉ ({s(0, 1), s(2, 3), s(4, 5), s(5, 6)} : Finset (Sym2 (Fin 7)))) ∨
            (u.1 ≠ v.1 ∧ u.2 = 5 ∧ v.2 = 5)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h1.symm, h2.symm, by simpa [Sym2.eq_swap] using h3⟩
          · exact Or.inr ⟨h1.symm, h3, h2⟩⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨_, h2, _⟩ | ⟨h1, _, _⟩
          · exact h2 rfl
          · exact h1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.fiveRegularBridgeGraph`. -/
@[simp, grind =]
theorem fiveRegularBridgeGraph_adj {u v : Bool × Fin 7} :
    fiveRegularBridgeGraph.Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧
          s(u.2, v.2) ∉ ({s(0, 1), s(2, 3), s(4, 5), s(5, 6)} : Finset (Sym2 (Fin 7)))) ∨
        (u.1 ≠ v.1 ∧ u.2 = 5 ∧ v.2 = 5) :=
  Iff.rfl

instance instDecidableRelFiveRegularBridgeGraphAdj :
    DecidableRel fiveRegularBridgeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u.1 = v.1 ∧ u.2 ≠ v.2 ∧
        s(u.2, v.2) ∉ ({s(0, 1), s(2, 3), s(4, 5), s(5, 6)} : Finset (Sym2 (Fin 7)))) ∨
      (u.1 ≠ v.1 ∧ u.2 = 5 ∧ v.2 = 5)))

private lemma reachable_fiveRegularBridgeGraph_base (b : Bool) (x : Fin 7) :
    fiveRegularBridgeGraph.Reachable (b, 0) (b, x) := by
  cases b <;> fin_cases x
  · exact Reachable.refl _
  · refine (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (false, 0) (false, 2))
      (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (false, 2) (false, 1))
        Walk.nil)).reachable
  · exact (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (false, 0) (false, 2))
      Walk.nil).reachable
  · exact (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (false, 0) (false, 3))
      Walk.nil).reachable
  · exact (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (false, 0) (false, 4))
      Walk.nil).reachable
  · exact (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (false, 0) (false, 5))
      Walk.nil).reachable
  · exact (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (false, 0) (false, 6))
      Walk.nil).reachable
  · exact Reachable.refl _
  · refine (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (true, 0) (true, 2))
      (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (true, 2) (true, 1))
        Walk.nil)).reachable
  · exact (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (true, 0) (true, 2))
      Walk.nil).reachable
  · exact (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (true, 0) (true, 3))
      Walk.nil).reachable
  · exact (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (true, 0) (true, 4))
      Walk.nil).reachable
  · exact (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (true, 0) (true, 5))
      Walk.nil).reachable
  · exact (Walk.cons (by decide : fiveRegularBridgeGraph.Adj (true, 0) (true, 6))
      Walk.nil).reachable

/-- The `14`-vertex bridge graph `fiveRegularBridgeGraph` is connected. -/
theorem connected_fiveRegularBridgeGraph : fiveRegularBridgeGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hbridge : fiveRegularBridgeGraph.Reachable (false, 0) (true, 0) :=
    (reachable_fiveRegularBridgeGraph_base false 5).trans
      ((Walk.cons (by decide : fiveRegularBridgeGraph.Adj (false, 5) (true, 5))
        Walk.nil).reachable.trans (reachable_fiveRegularBridgeGraph_base true 5).symm)
  have hu : fiveRegularBridgeGraph.Reachable (false, 0) u := by
    rcases u with ⟨b, x⟩
    cases b
    · exact reachable_fiveRegularBridgeGraph_base false x
    · exact hbridge.trans (reachable_fiveRegularBridgeGraph_base true x)
  have hv : fiveRegularBridgeGraph.Reachable (false, 0) v := by
    rcases v with ⟨b, x⟩
    cases b
    · exact reachable_fiveRegularBridgeGraph_base false x
    · exact hbridge.trans (reachable_fiveRegularBridgeGraph_base true x)
  exact hu.symm.trans hv

/-- The `14`-vertex bridge graph `fiveRegularBridgeGraph` is `5`-regular. -/
theorem isRegularOfDegree_fiveRegularBridgeGraph :
    fiveRegularBridgeGraph.IsRegularOfDegree 5 := by
  intro ⟨b, x⟩
  cases b <;> fin_cases x <;> decide

/-- Rayleigh lower bound for `fiveRegularBridgeGraph`: the signed component indicator
`v (b, _) = if b then 1 else -1` gives `33 / 7 ≤ λ₁(fiveRegularBridgeGraph)`. -/
theorem thirtyThree_div_seven_le_adjEigenvalues_one_fiveRegularBridgeGraph :
    (33 / 7 : ℝ) ≤ fiveRegularBridgeGraph.adjEigenvalues ⟨1, by decide⟩ := by
  let v : Bool × Fin 7 → ℝ := fun u ↦ if u.1 then 1 else -1
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 (true, 0)
    norm_num [v] at this
  have hv_sum : ∑ u : Bool × Fin 7, v u = 0 := by
    rw [Fintype.sum_prod_type]
    simp [v]
  have hv_dot : v ⬝ᵥ v = 14 := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp [v]
    norm_num
  have hsame : ∀ b : Bool, ∀ x : Fin 7,
      (∑ w ∈ fiveRegularBridgeGraph.neighborFinset (b, x), v (b, x) * v w) =
        if x = 5 then 3 else 5 := by
    intro b x
    have hrew : ∀ w : Bool × Fin 7, v (b, x) * v w = if b = w.1 then (1 : ℝ) else -1 := fun w ↦ by
      dsimp only [v]
      cases b <;> cases w.1 <;> norm_num
    simp_rw [hrew]
    have hsplit :
        (∑ w ∈ fiveRegularBridgeGraph.neighborFinset (b, x),
          if b = w.1 then (1 : ℝ) else -1) =
          (#((fiveRegularBridgeGraph.neighborFinset (b, x)).filter fun w ↦ b = w.1) : ℝ) -
            (#((fiveRegularBridgeGraph.neighborFinset (b, x)).filter fun w ↦ b ≠ w.1) : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (fiveRegularBridgeGraph.neighborFinset (b, x))
        (fun w ↦ b = w.1)]
      have h1 : (∑ w ∈ (fiveRegularBridgeGraph.neighborFinset (b, x)).filter (fun w ↦ b = w.1),
          if b = w.1 then (1 : ℝ) else -1) =
          (#((fiveRegularBridgeGraph.neighborFinset (b, x)).filter fun w ↦ b = w.1) : ℝ) := by
        calc (∑ w ∈ (fiveRegularBridgeGraph.neighborFinset (b, x)).filter (fun w ↦ b = w.1),
              if b = w.1 then (1 : ℝ) else -1)
            = ∑ _w ∈ (fiveRegularBridgeGraph.neighborFinset (b, x)).filter (fun w ↦ b = w.1),
                (1 : ℝ) :=
              Finset.sum_congr rfl fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
          _ = (#((fiveRegularBridgeGraph.neighborFinset (b, x)).filter fun w ↦ b = w.1) : ℝ) := by
              simp
      have h2 : (∑ w ∈ (fiveRegularBridgeGraph.neighborFinset (b, x)).filter (fun w ↦ ¬ b = w.1),
          if b = w.1 then (1 : ℝ) else -1) =
          -(#((fiveRegularBridgeGraph.neighborFinset (b, x)).filter fun w ↦ b ≠ w.1) : ℝ) := by
        calc (∑ w ∈ (fiveRegularBridgeGraph.neighborFinset (b, x)).filter (fun w ↦ ¬ b = w.1),
              if b = w.1 then (1 : ℝ) else -1)
            = ∑ _w ∈ (fiveRegularBridgeGraph.neighborFinset (b, x)).filter (fun w ↦ ¬ b = w.1),
                (-1 : ℝ) :=
              Finset.sum_congr rfl fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
          _ = -(#((fiveRegularBridgeGraph.neighborFinset (b, x)).filter fun w ↦ b ≠ w.1) : ℝ) := by
              simp [ne_eq]
      rw [h1, h2]
      ring
    have hint :
        (#((fiveRegularBridgeGraph.neighborFinset (b, x)).filter fun w ↦ b = w.1) : ℤ) -
          (#((fiveRegularBridgeGraph.neighborFinset (b, x)).filter fun w ↦ b ≠ w.1) : ℤ) =
            if x = 5 then 3 else 5 := by
      cases b <;> fin_cases x <;> decide
    have hreal :
        (#((fiveRegularBridgeGraph.neighborFinset (b, x)).filter fun w ↦ b = w.1) : ℝ) -
          (#((fiveRegularBridgeGraph.neighborFinset (b, x)).filter fun w ↦ b ≠ w.1) : ℝ) =
            if x = 5 then (3 : ℝ) else 5 := by
      have hcast := congrArg (Int.cast : ℤ → ℝ) hint
      push_cast at hcast
      split_ifs at hcast ⊢ <;> linarith
    rw [hsplit, hreal]
  have hv_quad : v ⬝ᵥ (fiveRegularBridgeGraph.adjMatrix ℝ *ᵥ v) = 66 := by
    simp only [dotProduct, adjMatrix_mulVec_apply, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ b : Bool,
        ∑ x : Fin 7, ∑ w ∈ fiveRegularBridgeGraph.neighborFinset (b, x), v (b, x) * v w =
          (33 : ℝ) := fun b ↦ by
      simp_rw [hsame b]
      rw [Fin.sum_univ_seven]
      norm_num
    simp [hrow]
    norm_num
  have hray : (33 / 7 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (fiveRegularBridgeGraph.adjMatrix ℝ *ᵥ v) := by
    rw [hv_dot, hv_quad]
    norm_num
  exact isRegularOfDegree_fiveRegularBridgeGraph.le_adjEigenvalues_one_of_sum_eq_zero
    (by decide) hv_ne hv_sum hray

/-- The `14`-vertex `5`-regular connected graph `fiveRegularBridgeGraph` is not `5`-regular
Ramanujan, since `33 / 7 ≤ λ₁ < 5` violates `2 * √(5 - 1) = 4`. -/
theorem not_isRamanujan_fiveRegularBridgeGraph : ¬ fiveRegularBridgeGraph.IsRamanujan 5 := by
  intro h
  have hlt : fiveRegularBridgeGraph.adjEigenvalues ⟨1, by decide⟩ < (5 : ℝ) :=
    adjEigenvalues_lt_of_pos_of_connected_regular connected_fiveRegularBridgeGraph
      isRegularOfDegree_fiveRegularBridgeGraph (by decide)
  have hge := thirtyThree_div_seven_le_adjEigenvalues_one_fiveRegularBridgeGraph
  have habs : |fiveRegularBridgeGraph.adjEigenvalues ⟨1, by decide⟩| < (5 : ℝ) :=
    abs_lt.mpr ⟨by linarith, hlt⟩
  have hle := h.abs_adjEigenvalues_le habs
  have h4 : 2 * Real.sqrt (((5 : ℕ) : ℝ) - 1) = 4 := by
    rw [show (((5 : ℕ) : ℝ) - 1) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h4, abs_of_nonneg (by linarith)] at hle
  linarith

/-- The `14`-vertex `5`-regular connected graph `fiveRegularBridgeGraph` is not a Ramanujan graph
for any degree `r`. -/
theorem not_isRamanujanGraph_fiveRegularBridgeGraph : ¬ fiveRegularBridgeGraph.IsRamanujanGraph :=
  fun h ↦ not_isRamanujan_fiveRegularBridgeGraph
    (isRegularOfDegree_fiveRegularBridgeGraph.isRamanujanGraph_iff.mp h)

/-- Sharpness at `r = 0`: the single-vertex graph `⊤ : SimpleGraph (Fin 1)` is connected and
`0`-regular with `nontrivialSpectralBound 0 = 0 ≤ 2 * √(0 - 1)`, yet fails `IsRamanujan 0`. -/
theorem not_isRamanujan_top_fin_one_zero : ¬ (⊤ : SimpleGraph (Fin 1)).IsRamanujan 0 := fun h ↦ by
  have h1 := h.one_le
  omega

/-- Sharpness at `r = 0`: the single-vertex graph `⊤ : SimpleGraph (Fin 1)` is not a Ramanujan
graph for any degree `r`. -/
theorem not_isRamanujanGraph_top_fin_one : ¬ (⊤ : SimpleGraph (Fin 1)).IsRamanujanGraph := by
  have hreg : (⊤ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 := by
    simpa using (IsRegularOfDegree.top (V := Fin 1))
  rw [hreg.isRamanujanGraph_iff]
  exact not_isRamanujan_top_fin_one_zero

end FamiliesAndWitnesses

end SimpleGraph
