module

public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference

import PaperLib.Combinatorics.HypergraphRegularity.ContainerScythe
import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleContainer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

/-!
# Degree-Free Codegree-Functional Hypergraph Container Step

This module proves the Saxton–Thomason (2015) / Morris–Saxton (2016, Theorem 4.2)
codegree-functional hypergraph container step theorem under standard Lean axioms (without any
maximum-degree
`Δ_1` assumption) for every uniformity `r ≥ 2`:

1. **Unscaled codegree functional (`unscaledCodegreeFunctional`)**:
   `δ(H, τ) = (1 / #H.edges) * ∑ j ∈ Icc 2 r, (1 / τ ^ (j - 1)) * ∑ v, d_H^{(j)}(v)`,
   together with its definitional unfolding, nonnegativity, `mapEquiv` invariance, exact scaling
   relation to `H.codegreeFunctional τ`, and maximum-codegree upper bounds for general `r` and
   `r = 4`.
2. **Degree-normalized weighted scythe algorithm**: an induction on uniformity `r ≥ 1` over
   real-weighted `r`-uniform hypergraphs using subset-dependent saturation thresholds
   `D(T) = τ * w.codegree T`, avoiding any pointwise `Δ_1` or global `Δ_j` hypothesis while
   preserving the oracle-replay property.
3. **Codegree-functional container step theorem**:
   `exists_container_family_of_unscaledCodegreeFunctional` for all `r ≥ 2` and its `4`-uniform
   specialization `exists_container_family_four_uniform`, yielding a container family `𝒞` with
   `#𝒞 ≤ exp (τ * log (1 / τ) * |V| / δ)` and `#(H.induce C).edges ≤ (1 - δ) * #H.edges` for all
   `C ∈ 𝒞`.
4. **Concrete witnesses**: exact evaluation and non-vacuity witness on `complete 2 (Fin 4)`.

## Main declarations

- `TauCeti.UniformHypergraph.unscaledCodegreeFunctional`,
  `TauCeti.UniformHypergraph.unscaledCodegreeFunctional_def`,
  `TauCeti.UniformHypergraph.unscaledCodegreeFunctional_nonneg`,
  `TauCeti.UniformHypergraph.unscaledCodegreeFunctional_mapEquiv`,
  `TauCeti.UniformHypergraph.unscaledCodegreeFunctional_eq_mul_codegreeFunctional`,
  `TauCeti.UniformHypergraph.unscaledCodegreeFunctional_le_sum_maxCodegree`,
  `TauCeti.UniformHypergraph.unscaledCodegreeFunctional_four_le`
- `TauCeti.UniformHypergraph.exists_container_family_of_unscaledCodegreeFunctional`,
  `TauCeti.UniformHypergraph.exists_container_family_four_uniform`
- `TauCeti.UniformHypergraph.unscaledCodegreeFunctional_complete_two_fin_four`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Unscaled codegree functional and (under standard Lean axioms) calculus -/

section UnscaledCodegreeFunctional

variable {r : ℕ} {U V : Type*}

/-- The **unscaled Saxton–Thomason / Morris–Saxton codegree functional**
`δ(H, τ) = (1 / #H.edges) * ∑ j ∈ Icc 2 r, (1 / τ ^ (j - 1)) * ∑ v : V, d_H^{(j)}(v)`. -/
noncomputable def unscaledCodegreeFunctional [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (τ : ℝ) : ℝ :=
  (1 / (#H.edges : ℝ)) *
    ∑ j ∈ Finset.Icc 2 r, (1 / τ ^ (j - 1)) * ∑ v : V, (H.vertexMaxCodegree j v : ℝ)

/-- Definitional equality unfolding `H.unscaledCodegreeFunctional τ`. -/
lemma unscaledCodegreeFunctional_def [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (τ : ℝ) :
    H.unscaledCodegreeFunctional τ =
      (1 / (#H.edges : ℝ)) *
        ∑ j ∈ Finset.Icc 2 r, (1 / τ ^ (j - 1)) * ∑ v : V, (H.vertexMaxCodegree j v : ℝ) := by
  rfl

/-- The unscaled codegree functional is nonnegative whenever `0 ≤ τ`. -/
lemma unscaledCodegreeFunctional_nonneg [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ H.unscaledCodegreeFunctional τ :=
  H.unscaledCodegreeFunctional_def τ ▸ mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))

/-- Pushing forward along an equivalence preserves `unscaledCodegreeFunctional`. -/
@[simp] theorem unscaledCodegreeFunctional_mapEquiv [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (φ : U ≃ V) (H : UniformHypergraph r U) (τ : ℝ) :
    (H.mapEquiv φ).unscaledCodegreeFunctional τ = H.unscaledCodegreeFunctional τ := by
  rw [unscaledCodegreeFunctional_def, unscaledCodegreeFunctional_def, card_edges_mapEquiv]
  refine congrArg _ (sum_congr rfl fun j _ ↦ congrArg ((1 / τ ^ (j - 1)) * ·) ?_)
  exact (Fintype.sum_equiv φ (fun u ↦ (H.vertexMaxCodegree j u : ℝ))
    (fun v ↦ ((H.mapEquiv φ).vertexMaxCodegree j v : ℝ))
    fun u ↦ by exact_mod_cast (vertexMaxCodegree_mapEquiv φ H j u).symm).symm

/-- Exact scaling relation between `unscaledCodegreeFunctional` and `codegreeFunctional` for any
nonempty `r`-uniform hypergraph (`1 ≤ r`):
`H.unscaledCodegreeFunctional τ = r * 2 ^ (r.choose 2 - 1) * H.codegreeFunctional τ`. -/
theorem unscaledCodegreeFunctional_eq_mul_codegreeFunctional [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 1 ≤ r) (hne : H.edges.Nonempty) (τ : ℝ) :
    H.unscaledCodegreeFunctional τ =
      (r : ℝ) * (2 : ℝ) ^ (r.choose 2 - 1) * H.codegreeFunctional τ := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_ne : (2 : ℝ) ^ (r.choose 2 - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [unscaledCodegreeFunctional_def, codegreeFunctional_def]
  have hfac : (r : ℝ) * (2 : ℝ) ^ (r.choose 2 - 1) *
      (1 / (2 : ℝ) ^ (r.choose 2 - 1)) = (r : ℝ) := by field_simp [h2_ne]
  rw [← mul_assoc, hfac, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [normalizedCodegreeSum_def, mul_avgDegree_eq hr hne]
  field_simp [hr_ne]

/-- Upper bound on the unscaled codegree functional in terms of the global maximum `j`-codegrees
`Δ_j(H) = H.maxCodegree j`. -/
theorem unscaledCodegreeFunctional_le_sum_maxCodegree [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) {τ : ℝ} (hτ : 0 ≤ τ) :
    H.unscaledCodegreeFunctional τ ≤
      (Fintype.card V : ℝ) / (#H.edges : ℝ) *
        ∑ j ∈ Finset.Icc 2 r, (H.maxCodegree j : ℝ) / τ ^ (j - 1) := by
  rw [unscaledCodegreeFunctional_def]
  have hsum :
      ∑ j ∈ Finset.Icc 2 r, (1 / τ ^ (j - 1)) * ∑ v : V, (H.vertexMaxCodegree j v : ℝ) ≤
        (Fintype.card V : ℝ) * ∑ j ∈ Finset.Icc 2 r, (H.maxCodegree j : ℝ) / τ ^ (j - 1) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    have hv : ∑ v : V, (H.vertexMaxCodegree j v : ℝ) ≤
        (Fintype.card V : ℝ) * (H.maxCodegree j : ℝ) :=
      (sum_le_sum fun v _ ↦ Nat.cast_le.mpr (H.vertexMaxCodegree_le_maxCodegree j v)).trans_eq
        (by rw [sum_const, card_univ, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

/-- Specialization of `unscaledCodegreeFunctional_le_sum_maxCodegree` to `4`-uniform hypergraphs. -/
theorem unscaledCodegreeFunctional_four_le [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) {τ : ℝ} (hτ : 0 ≤ τ) :
    H.unscaledCodegreeFunctional τ ≤
      (Fintype.card V : ℝ) / (#H.edges : ℝ) *
        ((H.maxCodegree 2 : ℝ) / τ + (H.maxCodegree 3 : ℝ) / τ ^ 2 +
          (H.maxCodegree 4 : ℝ) / τ ^ 3) := by
  have h := H.unscaledCodegreeFunctional_le_sum_maxCodegree hτ
  rw [show Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) by decide] at h
  simpa [add_assoc] using h

end UnscaledCodegreeFunctional

/-! ### Weighted uniform hypergraphs and degree-normalized scythe algorithm -/

section WeightedCodegreeScythe

namespace WeightedHypergraph

variable {r : ℕ} {V : Type*}

private noncomputable def degVertexMaxCodegree [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) (j : ℕ) (v : V) : ℝ :=
  if h : (((univ : Finset V).powersetCard j).filter (v ∈ ·)).Nonempty then
    (((univ : Finset V).powersetCard j).filter (v ∈ ·)).sup' h w.codegree
  else 0

private noncomputable def degCodegreeSum [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) (τ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 r, (1 / τ ^ (j - 1)) * ∑ v : V, w.degVertexMaxCodegree j v

private lemma degVertexMaxCodegree_nonneg [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) (j : ℕ) (v : V) : 0 ≤ w.degVertexMaxCodegree j v := by
  dsimp only [degVertexMaxCodegree]; split_ifs with h
  · rcases h with ⟨T, hT⟩; exact (w.codegree_nonneg T).trans (le_sup' w.codegree hT)
  · exact le_rfl

private lemma codegree_le_degVertexMaxCodegree [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) {j : ℕ} {v : V} {T : Finset V} (hT : #T = j) (hvT : v ∈ T) :
    w.codegree T ≤ w.degVertexMaxCodegree j v := by
  have hmem : T ∈ ((univ : Finset V).powersetCard j).filter (v ∈ ·) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ T, hT⟩, hvT⟩
  have hne : (((univ : Finset V).powersetCard j).filter (v ∈ ·)).Nonempty := ⟨T, hmem⟩
  simp only [degVertexMaxCodegree, dite_eq_left hne]
  exact le_sup' w.codegree hmem

private lemma degVertexMaxCodegree_le_of_forall [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) {j : ℕ} {v : V} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ T : Finset V, #T = j → v ∈ T → w.codegree T ≤ B) :
    w.degVertexMaxCodegree j v ≤ B := by
  dsimp only [degVertexMaxCodegree]; split_ifs with h
  · exact sup'_le h w.codegree fun T hT ↦
      hle T (mem_powersetCard.mp (mem_filter.mp hT).1).2 (mem_filter.mp hT).2
  · exact hB

private lemma sum_degVertexMaxCodegree_two_le [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph (r + 1) V) (hr : 1 ≤ r) {τ : ℝ} (hτ : 0 < τ) :
    ∑ v : V, w.degVertexMaxCodegree 2 v ≤ τ * w.degCodegreeSum τ := by
  have hsingle : (1 / τ ^ (2 - 1)) * ∑ v : V, w.degVertexMaxCodegree 2 v ≤ w.degCodegreeSum τ :=
    single_le_sum (f := fun j ↦ (1 / τ ^ (j - 1)) * ∑ v : V, w.degVertexMaxCodegree j v)
      (fun j _ ↦ mul_nonneg (by positivity)
        (sum_nonneg fun v _ ↦ w.degVertexMaxCodegree_nonneg j v))
      (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hmul := mul_le_mul_of_nonneg_left hsingle hτ.le
  rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, ← mul_assoc, mul_one_div_cancel hτ.ne', one_mul]
    at hmul
  exact hmul

private lemma degVertexMaxCodegree_ofUniform [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (j : ℕ) (v : V) :
    (ofUniform H).degVertexMaxCodegree j v = (H.vertexMaxCodegree j v : ℝ) := by
  rw [degVertexMaxCodegree, UniformHypergraph.vertexMaxCodegree_def]
  set S := ((univ : Finset V).powersetCard j).filter (v ∈ ·)
  split_ifs with h
  · apply le_antisymm
    · refine sup'_le h _ fun T hT ↦ ?_
      rw [codegree_ofUniform]; exact_mod_cast le_sup (f := H.codegree) hT
    · obtain ⟨T₀, hT₀S, hT₀eq⟩ := exists_mem_eq_sup' h H.codegree
      have hnat : S.sup H.codegree ≤ S.sup' h H.codegree :=
        Finset.sup_le fun T hT ↦ le_sup' H.codegree hT
      refine (Nat.cast_le.mpr hnat).trans ?_
      rw [hT₀eq, ← codegree_ofUniform]
      exact le_sup' (ofUniform H).codegree hT₀S
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp

private lemma degCodegreeSum_ofUniform [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hne : #H.edges ≠ 0) (τ : ℝ) :
    (ofUniform H).degCodegreeSum τ = (#H.edges : ℝ) * H.unscaledCodegreeFunctional τ := by
  have hEne : (#H.edges : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
  rw [degCodegreeSum, unscaledCodegreeFunctional_def, ← mul_assoc,
    mul_one_div_cancel hEne, one_mul]
  exact sum_congr rfl fun j _ ↦ congrArg ((1 / τ ^ (j - 1)) * ·) <|
    sum_congr rfl fun v _ ↦ degVertexMaxCodegree_ofUniform H j v

end WeightedHypergraph

private def HasReplayableStep {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) (C τ ε : ℝ) : Prop :=
  ∃ f g : Finset V → Finset V,
    ∀ I : Finset V, w.IsStrongIndep I →
      f I ⊆ I ∧ (#(f I) : ℝ) ≤ C * τ * (Fintype.card V : ℝ) ∧ I ⊆ g I ∧
      (w.induce (g I)).totalWeight ≤ ε * w.totalWeight ∧
      (∀ T : Finset V, f I ⊆ T → T ⊆ I → f T = f I ∧ g T = g I)

private structure DegScytheState (V : Type*) where
  act : Finset (Finset V)
  aWeight : Finset V → ℝ
  S : Finset V
  W : Finset V
  E2 : Finset (Finset V)

section ScytheHelpers

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private def degActWeight (w : WeightedHypergraph (r + 1) V) (act : Finset (Finset V)) : ℝ :=
  ∑ e ∈ act, w.weight e

private def degActDeg (w : WeightedHypergraph (r + 1) V) (act : Finset (Finset V)) (v : V) : ℝ :=
  ∑ e ∈ act, if v ∈ e then w.weight e else 0

private def degCodegreeFn (a : Finset V → ℝ) (T : Finset V) : ℝ :=
  ∑ e : Finset V, if T ⊆ e then a e else 0

private noncomputable def pickMaxActDeg (hVne : (univ : Finset V).Nonempty)
    (w : WeightedHypergraph (r + 1) V) (act : Finset (Finset V)) : V :=
  (Finset.exists_max_image univ (degActDeg w act) hVne).choose

private noncomputable def degAddLink (w : WeightedHypergraph (r + 1) V)
    (act : Finset (Finset V)) (v : V) (a : Finset V → ℝ) (e' : Finset V) : ℝ :=
  a e' + if v ∉ e' ∧ insert v e' ∈ act then w.weight (insert v e') else 0

private noncomputable def degScytheStep (hVne : (univ : Finset V).Nonempty)
    (w : WeightedHypergraph (r + 1) V) (D : Finset V → ℝ) (X : Finset V)
    (st : DegScytheState V) : DegScytheState V := by
  classical
  let v := pickMaxActDeg hVne w st.act
  exact if v ∈ X then
    let a' := degAddLink w st.act v st.aWeight
    let act' := st.act.filter fun e ↦
      v ∉ e ∧ ∀ T ∈ e.powerset, 1 ≤ #T → #T ≤ r → degCodegreeFn a' T < D T
    ⟨act', a', insert v st.S, st.W, st.E2 ∪ st.act.filter (v ∈ ·)⟩
  else
    ⟨st.act.filter (v ∉ ·), st.aWeight, st.S, insert v st.W, st.E2⟩

private noncomputable def degScytheLoop (hVne : (univ : Finset V).Nonempty)
    (w : WeightedHypergraph (r + 1) V) (D : Finset V → ℝ) (X : Finset V) :
    ℕ → DegScytheState V → DegScytheState V
  | 0, st => st
  | k + 1, st => by
    classical
    exact if 2 * degActWeight w st.act ≤ w.totalWeight then st
    else degScytheLoop hVne w D X k (degScytheStep hVne w D X st)

private lemma degScytheLoop_S_subset (hVne : (univ : Finset V).Nonempty)
    (w : WeightedHypergraph (r + 1) V) (D : Finset V → ℝ) (X : Finset V) :
    ∀ (k : ℕ) (st : DegScytheState V), st.S ⊆ (degScytheLoop hVne w D X k st).S
  | 0, _ => Subset.rfl
  | k + 1, st => by
    classical
    dsimp only [degScytheLoop]; split_ifs
    · exact Subset.rfl
    · have hstep : st.S ⊆ (degScytheStep hVne w D X st).S := by
        dsimp only [degScytheStep]; split_ifs; exacts [subset_insert _ _, Subset.rfl]
      exact hstep.trans (degScytheLoop_S_subset hVne w D X k _)

private lemma degScytheLoop_congr (hVne : (univ : Finset V).Nonempty)
    (w : WeightedHypergraph (r + 1) V) (D : Finset V → ℝ) {I T : Finset V} :
    ∀ (k : ℕ) (st : DegScytheState V),
      (degScytheLoop hVne w D I k st).S ⊆ T → T ⊆ I →
      degScytheLoop hVne w D T k st = degScytheLoop hVne w D I k st
  | 0, _, _, _ => rfl
  | k + 1, st, hST, hTI => by
    classical
    dsimp only [degScytheLoop] at hST ⊢; split_ifs at hST ⊢ with hhalt
    · rfl
    · set v := pickMaxActDeg hVne w st.act
      have hiff : v ∈ T ↔ v ∈ I := ⟨fun hv ↦ hTI hv, fun hvI ↦
        hST (degScytheLoop_S_subset hVne w D I k _ (by dsimp only [degScytheStep]; simp [v, hvI]))⟩
      have hstepEq : degScytheStep hVne w D T st = degScytheStep hVne w D I st := by
        dsimp only [degScytheStep]
        by_cases hvI : v ∈ I <;> simp [v, hvI, hiff]
      rw [hstepEq]; exact degScytheLoop_congr hVne w D k _ hST hTI

private lemma degActDeg_pickMaxActDeg_gt (hr : 1 ≤ r) (hVne : (univ : Finset V).Nonempty)
    {w : WeightedHypergraph (r + 1) V} (hwpos : 0 < w.totalWeight)
    {act : Finset (Finset V)} (hcard : ∀ e ∈ act, #e = r + 1)
    (hnot : ¬ 2 * degActWeight w act ≤ w.totalWeight) :
    w.totalWeight / (Fintype.card V : ℝ) < degActDeg w act (pickMaxActDeg hVne w act) := by
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hVne.choose⟩)
  have hsum_eq : ∑ v : V, degActDeg w act v = ((r + 1 : ℕ) : ℝ) * degActWeight w act := by
    simp only [degActDeg, degActWeight]; rw [sum_comm, mul_sum]
    exact sum_congr rfl fun e he ↦ by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, hcard e he, nsmul_eq_mul]
  have hsum : ∑ v : V, degActDeg w act v ≤
      (Fintype.card V : ℝ) * degActDeg w act (pickMaxActDeg hVne w act) :=
    (sum_le_sum fun u _ ↦
      (Finset.exists_max_image univ (degActDeg w act) hVne).choose_spec.2 u (mem_univ u)).trans_eq
      (by rw [sum_const, card_univ, nsmul_eq_mul]; rfl)
  rw [hsum_eq] at hsum
  have hr2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hr
  rw [div_lt_iff₀ hVpos]; nlinarith [not_le.mp hnot]

private lemma degScytheLoop_halted (hr : 1 ≤ r) (hVne : (univ : Finset V).Nonempty)
    {w : WeightedHypergraph (r + 1) V} (hwpos : 0 < w.totalWeight)
    (D : Finset V → ℝ) (X : Finset V) :
    ∀ (k : ℕ) (st : DegScytheState V), (∀ e ∈ st.act, #e = r + 1) →
      2 * degActWeight w (degScytheLoop hVne w D X k st).act ≤ w.totalWeight ∨
      #(degScytheLoop hVne w D X k st).act + k ≤ #st.act
  | 0, _, _ => Or.inr (by simp [degScytheLoop])
  | k + 1, st, hcard => by
    classical
    dsimp only [degScytheLoop]; split_ifs with hhalt
    · exact Or.inl hhalt
    · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hVne.choose⟩)
      have hdeg_pos : 0 < degActDeg w st.act (pickMaxActDeg hVne w st.act) :=
        lt_trans (by positivity) (degActDeg_pickMaxActDeg_gt hr hVne hwpos hcard hhalt)
      obtain ⟨e₀, he₀act, hv₀⟩ : ∃ e ∈ st.act, pickMaxActDeg hVne w st.act ∈ e := by
        by_contra hnone; push Not at hnone
        have hz : degActDeg w st.act (pickMaxActDeg hVne w st.act) = 0 :=
          sum_eq_zero fun e he ↦ ite_eq_right (hnone e he)
        linarith
      have hsub : (degScytheStep hVne w D X st).act ⊆ st.act := by
        dsimp only [degScytheStep]; split_ifs <;> exact filter_subset _ _
      have hnotmem : e₀ ∉ (degScytheStep hVne w D X st).act := by
        dsimp only [degScytheStep]; split_ifs <;> simp [hv₀]
      have hlt : #(degScytheStep hVne w D X st).act < #st.act :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hnotmem (hEq ▸ he₀act)⟩)
      rcases degScytheLoop_halted hr hVne hwpos D X k _ (fun e he ↦ hcard e (hsub he)) with
        h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega)

private lemma sum_degAddLink_eq (w : WeightedHypergraph (r + 1) V) (act : Finset (Finset V))
    (v : V) (a : Finset V → ℝ) :
    ∑ e' : Finset V, degAddLink w act v a e' = (∑ e' : Finset V, a e') + degActDeg w act v := by
  simp only [degAddLink, sum_add_distrib]; congr 1
  rw [← sum_filter, degActDeg, ← sum_filter]
  refine sum_bij (fun e' _ ↦ insert v e')
    (fun _ he' ↦ mem_filter.mpr ⟨(mem_filter.mp he').2.2, mem_insert_self v _⟩)
    (fun e₁ h₁ e₂ h₂ hEq ↦ by
      have := congrArg (fun s ↦ s.erase v) hEq
      rwa [erase_insert (mem_filter.mp h₁).2.1, erase_insert (mem_filter.mp h₂).2.1] at this)
    (fun e he ↦ let ⟨ha, hve⟩ := mem_filter.mp he
      ⟨e.erase v, mem_filter.mpr ⟨mem_univ _, notMem_erase v e, by rwa [insert_erase hve]⟩,
        insert_erase hve⟩)
    fun _ _ ↦ rfl

private lemma degCodegreeFn_addLink_eq (w : WeightedHypergraph (r + 1) V) (act : Finset (Finset V))
    (v : V) (a : Finset V → ℝ) (T : Finset V) :
    degCodegreeFn (degAddLink w act v a) T = degCodegreeFn a T +
      if v ∈ T then 0 else ∑ e ∈ act, if insert v T ⊆ e then w.weight e else 0 := by
  have hsplit : degCodegreeFn (degAddLink w act v a) T = degCodegreeFn a T +
      ∑ e' : Finset V, if T ⊆ e' then
        if v ∉ e' ∧ insert v e' ∈ act then w.weight (insert v e') else 0 else 0 := by
    simp only [degCodegreeFn, degAddLink, ← sum_add_distrib]
    exact sum_congr rfl fun e' _ ↦ by split_ifs <;> ring
  rw [hsplit]; congr 1
  split_ifs with hvT
  · exact sum_eq_zero fun e' _ ↦ by
      split_ifs with hTe hcond
      · exact absurd (hTe hvT) hcond.1
      · rfl
      · rfl
  · have hrew : (∑ e' : Finset V, if T ⊆ e' then
        if v ∉ e' ∧ insert v e' ∈ act then w.weight (insert v e') else 0 else 0) =
        ∑ e' ∈ univ.filter (fun e' : Finset V ↦ T ⊆ e' ∧ v ∉ e' ∧ insert v e' ∈ act),
          w.weight (insert v e') := by
      rw [sum_filter]; exact sum_congr rfl fun e' _ ↦ by
        by_cases h1 : T ⊆ e' <;> by_cases h2 : v ∉ e' ∧ insert v e' ∈ act <;> simp [h1, h2]
    rw [hrew, ← sum_filter]
    refine sum_bij (fun e' _ ↦ insert v e')
      (fun _ he' ↦ mem_filter.mpr ⟨(mem_filter.mp he').2.2.2,
        insert_subset_insert v (mem_filter.mp he').2.1⟩)
      (fun e₁ h₁ e₂ h₂ hEq ↦ by
        have := congrArg (fun s ↦ s.erase v) hEq
        rwa [erase_insert (mem_filter.mp h₁).2.2.1, erase_insert (mem_filter.mp h₂).2.2.1] at this)
      (fun e he ↦ let ⟨ha, hsub⟩ := mem_filter.mp he
        have hve : v ∈ e := hsub (mem_insert_self v T)
        ⟨e.erase v, mem_filter.mpr ⟨mem_univ _, fun x hx ↦
          mem_erase.mpr ⟨fun hxv ↦ hvT (hxv ▸ hx), hsub (mem_insert_of_mem hx)⟩,
          notMem_erase v e, by rwa [insert_erase hve]⟩, insert_erase hve⟩)
      fun _ _ ↦ rfl

private structure DegScytheInv (w : WeightedHypergraph (r + 1) V) (supp : Finset (Finset V))
    (τ : ℝ) (st : DegScytheState V) : Prop where
  act_sub : st.act ⊆ supp
  a_nonneg : ∀ e', 0 ≤ st.aWeight e'
  a_card : ∀ e', #e' ≠ r → st.aWeight e' = 0
  act_unsat : ∀ e ∈ st.act, ∀ T ⊆ e, 1 ≤ #T → #T ≤ r →
    degCodegreeFn st.aWeight T < τ * w.codegree T
  a_codeg : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ → ∀ u ∈ T,
    degCodegreeFn st.aWeight T ≤ τ * w.codegree T + w.degVertexMaxCodegree (ℓ + 1) u
  S_disj : ∀ v ∈ st.S, ∀ e ∈ st.act, v ∉ e
  S_card_le : (#st.S : ℝ) * (w.totalWeight / (Fintype.card V : ℝ)) ≤
    ∑ e' : Finset V, st.aWeight e'
  E2_disj : Disjoint st.E2 st.act
  E2_sub : st.E2 ⊆ supp
  E2_sum : ∑ e ∈ st.E2, w.weight e = ∑ e' : Finset V, st.aWeight e'
  removed : ∀ e ∈ supp, e ∉ st.act →
    (∃ u ∈ e, u ∈ st.W) ∨ e ∈ st.E2 ∨
      (∃ T ⊆ e, 1 ≤ #T ∧ #T ≤ r ∧ τ * w.codegree T ≤ degCodegreeFn st.aWeight T)

private lemma degScytheInv_init {w : WeightedHypergraph (r + 1) V} {supp : Finset (Finset V)}
    {τ : ℝ} (hτ0 : 0 < τ) (hsupp : ∀ e, e ∈ supp ↔ 0 < w.weight e) :
    DegScytheInv w supp τ ⟨supp, fun _ ↦ 0, ∅, ∅, ∅⟩ where
  act_sub := Subset.rfl
  a_nonneg _ := le_rfl
  a_card _ _ := rfl
  act_unsat e he T hTe _ _ := by
    have : 0 < w.codegree T := lt_of_lt_of_le ((hsupp e).mp he) (w.weight_le_codegree hTe)
    simp only [degCodegreeFn, ite_self, sum_const_zero]; positivity
  a_codeg _ _ _ T _ u _ := by
    simp only [degCodegreeFn, ite_self, sum_const_zero]
    exact add_nonneg (mul_nonneg hτ0.le (w.codegree_nonneg T)) (w.degVertexMaxCodegree_nonneg _ u)
  S_disj _ hv := absurd hv (notMem_empty _)
  S_card_le := by simp
  E2_disj := disjoint_empty_left _
  E2_sub := empty_subset _
  E2_sum := by simp
  removed _ he hne := absurd he hne

private lemma degScytheInv_step (hr : 1 ≤ r) (hVne : (univ : Finset V).Nonempty)
    {w : WeightedHypergraph (r + 1) V} {supp : Finset (Finset V)} {τ : ℝ}
    (hwpos : 0 < w.totalWeight) (hsupp : ∀ e, e ∈ supp ↔ 0 < w.weight e) (X : Finset V)
    {st : DegScytheState V} (hinv : DegScytheInv w supp τ st)
    (hnot : ¬ 2 * degActWeight w st.act ≤ w.totalWeight) :
    DegScytheInv w supp τ (degScytheStep hVne w (fun T ↦ τ * w.codegree T) X st) := by
  classical
  set D : Finset V → ℝ := fun T ↦ τ * w.codegree T
  set v := pickMaxActDeg hVne w st.act
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hVne.choose⟩)
  have hcard_act : ∀ e ∈ st.act, #e = r + 1 := fun e he ↦
    w.card_eq_of_weight_pos ((hsupp e).mp (hinv.act_sub he))
  have hdeg_gt : w.totalWeight / (Fintype.card V : ℝ) < degActDeg w st.act v :=
    degActDeg_pickMaxActDeg_gt hr hVne hwpos hcard_act hnot
  dsimp only [degScytheStep]; split_ifs with hvX
  · set a' := degAddLink w st.act v st.aWeight
    have ha_le : ∀ e', st.aWeight e' ≤ a' e' := fun e' ↦ by
      dsimp only [a', degAddLink]
      linarith [show 0 ≤ if v ∉ e' ∧ insert v e' ∈ st.act then w.weight (insert v e') else 0 by
        split_ifs; exacts [w.weight_nonneg _, le_rfl]]
    have hcodeg_mono : ∀ T, degCodegreeFn st.aWeight T ≤ degCodegreeFn a' T := fun T ↦
      sum_le_sum fun e' _ ↦ by split_ifs; exacts [ha_le e', le_rfl]
    have hvnotS : v ∉ st.S := fun hvS ↦ by
      have hpos : 0 < degActDeg w st.act v := lt_trans (by positivity) hdeg_gt
      by_contra _; exact absurd (sum_eq_zero fun e he ↦ ite_eq_right (hinv.S_disj v hvS e he) :
        degActDeg w st.act v = 0) hpos.ne'
    refine
      { act_sub := (filter_subset _ _).trans hinv.act_sub
        a_nonneg := fun e' ↦ (hinv.a_nonneg e').trans (ha_le e')
        a_card := fun e' hne ↦ by
          dsimp only [a', degAddLink]; rw [hinv.a_card e' hne, zero_add]
          refine ite_eq_right fun ⟨hvnot, hins⟩ ↦ hne ?_
          have := hcard_act (insert v e') hins; rw [card_insert_of_notMem hvnot] at this; omega
        act_unsat := fun _ he T hTe h1 h2 ↦ (mem_filter.mp he).2.2 T (mem_powerset.mpr hTe) h1 h2
        a_codeg := fun ℓ h1 h2 T hT u huT ↦ by
          rw [degCodegreeFn_addLink_eq]
          by_cases hsat : D T ≤ degCodegreeFn st.aWeight T
          · have hz : (if v ∈ T then (0 : ℝ) else
                ∑ e ∈ st.act, if insert v T ⊆ e then w.weight e else 0) = 0 := by
              split_ifs with hvT
              · rfl
              · exact sum_eq_zero fun e heact ↦ ite_eq_right fun hins ↦ by
                  linarith [hinv.act_unsat e heact T ((subset_insert v T).trans hins)
                    (hT ▸ h1) (hT ▸ h2)]
            rw [hz, add_zero]; exact hinv.a_codeg ℓ h1 h2 T hT u huT
          · push Not at hsat; split_ifs with hvT
            · rw [add_zero]; linarith [w.degVertexMaxCodegree_nonneg (ℓ + 1) u]
            · have hsum_le : (∑ e ∈ st.act, if insert v T ⊆ e then w.weight e else 0) ≤
                  w.codegree (insert v T) :=
                sum_le_univ_sum_of_nonneg fun e ↦ by split_ifs; exacts [w.weight_nonneg e, le_rfl]
              have hc := w.codegree_le_degVertexMaxCodegree
                (by rw [card_insert_of_notMem hvT, hT] : #(insert v T) = ℓ + 1)
                (mem_insert_of_mem huT)
              linarith
        S_disj := fun u hu e he ↦ by
          rcases mem_insert.mp hu with rfl | huS
          · exact (mem_filter.mp he).2.1
          · exact hinv.S_disj u huS e (mem_filter.mp he).1
        S_card_le := by
          rw [sum_degAddLink_eq, card_insert_of_notMem hvnotS]; push_cast; linarith [hinv.S_card_le]
        E2_disj := Finset.disjoint_left.mpr fun e heE heact ↦ by
          rcases mem_union.mp heE with h1 | h2
          · exact Finset.disjoint_left.mp hinv.E2_disj h1 (mem_filter.mp heact).1
          · exact (mem_filter.mp heact).2.1 (mem_filter.mp h2).2
        E2_sub := union_subset hinv.E2_sub ((filter_subset _ _).trans hinv.act_sub)
        E2_sum := by
          rw [sum_union (hinv.E2_disj.mono_right (filter_subset _ _)), hinv.E2_sum,
            sum_degAddLink_eq, degActDeg, sum_filter]
        removed := fun e hesupp henot ↦ by
          by_cases heact : e ∈ st.act
          · by_cases hve : v ∈ e
            · exact Or.inr (Or.inl (mem_union_right _ (mem_filter.mpr ⟨heact, hve⟩)))
            · have hfail : ¬ ∀ T ∈ e.powerset, 1 ≤ #T → #T ≤ r → degCodegreeFn a' T < D T :=
                fun hall ↦ henot (mem_filter.mpr ⟨heact, hve, hall⟩)
              push Not at hfail; rcases hfail with ⟨T, hTe, h1, h2, hge⟩
              exact Or.inr (Or.inr ⟨T, mem_powerset.mp hTe, h1, h2, hge⟩)
          · rcases hinv.removed e hesupp heact with hW | hE2 | ⟨T, hTe, h1, h2, hge⟩
            · exact Or.inl hW
            · exact Or.inr (Or.inl (mem_union_left _ hE2))
            · exact Or.inr (Or.inr ⟨T, hTe, h1, h2, hge.trans (hcodeg_mono T)⟩) }
  · refine
      { act_sub := (filter_subset _ _).trans hinv.act_sub
        a_nonneg := hinv.a_nonneg, a_card := hinv.a_card
        act_unsat := fun e he ↦ hinv.act_unsat e (mem_filter.mp he).1
        a_codeg := hinv.a_codeg
        S_disj := fun u hu e he ↦ hinv.S_disj u hu e (mem_filter.mp he).1
        S_card_le := hinv.S_card_le
        E2_disj := hinv.E2_disj.mono_right (filter_subset _ _)
        E2_sub := hinv.E2_sub, E2_sum := hinv.E2_sum
        removed := fun e hesupp henot ↦ by
          by_cases heact : e ∈ st.act
          · exact Or.inl ⟨v, by by_contra hvnot; exact henot (mem_filter.mpr ⟨heact, hvnot⟩),
              mem_insert_self v st.W⟩
          · rcases hinv.removed e hesupp heact with ⟨u, hue, huW⟩ | hE2 | hsat
            · exact Or.inl ⟨u, hue, mem_insert_of_mem huW⟩
            · exact Or.inr (Or.inl hE2)
            · exact Or.inr (Or.inr hsat) }

private lemma degScytheInv_loop (hr : 1 ≤ r) (hVne : (univ : Finset V).Nonempty)
    {w : WeightedHypergraph (r + 1) V} {supp : Finset (Finset V)} {τ : ℝ}
    (hwpos : 0 < w.totalWeight) (hsupp : ∀ e, e ∈ supp ↔ 0 < w.weight e) (X : Finset V) :
    ∀ (k : ℕ) (st : DegScytheState V), DegScytheInv w supp τ st →
      DegScytheInv w supp τ (degScytheLoop hVne w (fun T ↦ τ * w.codegree T) X k st)
  | 0, _, hinv => hinv
  | k + 1, st, hinv => by
    classical
    dsimp only [degScytheLoop]; split_ifs with hhalt
    · exact hinv
    · exact degScytheInv_loop hr hVne hwpos hsupp X k _
        (degScytheInv_step hr hVne hwpos hsupp X hinv hhalt)

private structure DegScytheIndepInv (w : WeightedHypergraph (r + 1) V) (I : Finset V)
    (st : DegScytheState V) : Prop where
  S_sub : st.S ⊆ I
  W_disj : Disjoint st.W I
  a_indep : ∀ e', 0 < st.aWeight e' → ¬ e' ⊆ I

private lemma degScytheIndepInv_loop (hVne : (univ : Finset V).Nonempty)
    {w : WeightedHypergraph (r + 1) V} (D : Finset V → ℝ) {I : Finset V} (hI : w.IsStrongIndep I) :
    ∀ (k : ℕ) (st : DegScytheState V), (∀ e', 0 ≤ st.aWeight e') →
      DegScytheIndepInv w I st → DegScytheIndepInv w I (degScytheLoop hVne w D I k st)
  | 0, _, _, hind => hind
  | k + 1, st, ha_nn, hind => by
    classical
    dsimp only [degScytheLoop]; split_ifs with hhalt
    · exact hind
    · set v := pickMaxActDeg hVne w st.act
      have hstep_nn : ∀ e', 0 ≤ (degScytheStep hVne w D I st).aWeight e' := fun e' ↦ by
        dsimp only [degScytheStep]; split_ifs
        · exact add_nonneg (ha_nn e') (by split_ifs; exacts [w.weight_nonneg _, le_rfl])
        · exact ha_nn e'
      have hstep_ind : DegScytheIndepInv w I (degScytheStep hVne w D I st) := by
        dsimp only [degScytheStep]; split_ifs with hvI
        · refine ⟨insert_subset hvI hind.S_sub, hind.W_disj, fun e' hpos he'I ↦ ?_⟩
          dsimp only [degAddLink] at hpos
          by_cases hold : 0 < st.aWeight e'
          · exact hind.a_indep e' hold he'I
          · rw [le_antisymm (not_lt.mp hold) (ha_nn e'), zero_add] at hpos
            split_ifs at hpos
            · exact hI (insert v e') hpos (insert_subset hvI he'I)
            · exact absurd hpos (lt_irrefl 0)
        · exact ⟨hind.S_sub, Finset.disjoint_insert_left.mpr ⟨hvI, hind.W_disj⟩, hind.a_indep⟩
      exact degScytheIndepInv_loop hVne D hI k _ hstep_nn hstep_ind

private lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (s : Finset ι) (g : ι → Finset α) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ i ∈ s, ∑ x ∈ g i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    linarith [sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f),
      sum_nonneg fun x (_ : x ∈ g a ∩ s.biUnion g) ↦ hf x]

private lemma degScythe_card_S_le (hr : 1 ≤ r) {w : WeightedHypergraph (r + 1) V}
    {supp : Finset (Finset V)} {δ₀ τ : ℝ} (hδ₀1 : δ₀ ≤ 1) (hτ0 : 0 < τ)
    (hwpos : 0 < w.totalWeight) (hVpos : (0 : ℝ) < (Fintype.card V : ℝ))
    (hcsum : w.degCodegreeSum τ ≤ δ₀ * w.totalWeight)
    {st : DegScytheState V} (hinv : DegScytheInv w supp τ st) :
    (#st.S : ℝ) ≤ 3 * τ * (Fintype.card V : ℝ) := by
  let aHyp : WeightedHypergraph r V := ⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩
  have hsum_deg : (r : ℝ) * aHyp.totalWeight ≤ ((r + 1 : ℕ) + δ₀) * τ * w.totalWeight := by
    rw [← aHyp.sum_codegree_singleton]
    have h1 : ∑ u : V, aHyp.codegree {u} ≤
        ∑ u : V, (τ * w.codegree {u} + w.degVertexMaxCodegree 2 u) :=
      sum_le_sum fun u _ ↦ by
        simpa [aHyp, WeightedHypergraph.codegree, degCodegreeFn] using
          hinv.a_codeg 1 le_rfl hr {u} (card_singleton u) u (mem_singleton_self u)
    rw [sum_add_distrib, ← mul_sum, w.sum_codegree_singleton] at h1
    nlinarith [w.sum_degVertexMaxCodegree_two_le hr hτ0]
  have ha_le : aHyp.totalWeight ≤ 3 * τ * w.totalWeight := by
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h3r : ((r + 1 : ℕ) : ℝ) + δ₀ ≤ 3 * (r : ℝ) := by push_cast; linarith
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (r : ℝ))
    exact hsum_deg.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3r hτ0.le)
      hwpos.le).trans_eq (by ring))
  have hS := mul_le_mul_of_nonneg_right (hinv.S_card_le.trans ha_le) hVpos.le
  rw [mul_assoc, div_mul_cancel₀ _ hVpos.ne'] at hS
  exact le_of_mul_le_mul_right (by linarith : (#st.S : ℝ) * w.totalWeight ≤
    (3 * τ * (Fintype.card V : ℝ)) * w.totalWeight) hwpos

private lemma degScythe_loss_bound {w : WeightedHypergraph (r + 1) V}
    {supp : Finset (Finset V)} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hsupp : ∀ e, e ∈ supp ↔ 0 < w.weight e)
    {st : DegScytheState V} (hinv : DegScytheInv w supp τ st)
    (hhalt : 2 * degActWeight w st.act ≤ w.totalWeight) :
    w.totalWeight / 2 ≤
      (∑ e ∈ supp.filter (fun e ↦ ∃ u ∈ e, u ∈ st.W), w.weight e) +
      ((1 + (2 : ℝ) ^ r) / τ) * (∑ e' : Finset V, st.aWeight e') := by
  classical
  let aHyp : WeightedHypergraph r V := ⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩
  have hsupp_sum : ∑ e ∈ supp, w.weight e = w.totalWeight := by
    rw [WeightedHypergraph.totalWeight, ← sum_subset (subset_univ supp)]
    exact fun e _ henot ↦ le_antisymm (not_lt.mp (mt (hsupp e).mpr henot)) (w.weight_nonneg e)
  have hremoved_wt : w.totalWeight / 2 ≤ ∑ e ∈ supp \ st.act, w.weight e := by
    linarith [show (∑ e ∈ supp \ st.act, w.weight e) + degActWeight w st.act = w.totalWeight by
      rw [degActWeight, sum_sdiff hinv.act_sub, hsupp_sum]]
  let A₁ := supp.filter fun e ↦ ∃ u ∈ e, u ∈ st.W
  let Sat : ℕ → Finset (Finset V) := fun ℓ ↦
    ((univ : Finset V).powersetCard ℓ).filter fun T ↦ τ * w.codegree T ≤ aHyp.codegree T
  let A₃ := (Icc 1 r).biUnion fun ℓ ↦ (Sat ℓ).biUnion fun T ↦ supp.filter (T ⊆ ·)
  have hcov : supp \ st.act ⊆ A₁ ∪ (st.E2 ∪ A₃) := fun e he ↦ by
    rcases mem_sdiff.mp he with ⟨hesupp, henot⟩
    rcases hinv.removed e hesupp henot with hW | hE2 | ⟨T, hTe, h1, h2, hge⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hesupp, hW⟩)
    · exact mem_union_right _ (mem_union_left _ hE2)
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨#T, mem_Icc.mpr ⟨h1, h2⟩,
        mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ T, rfl⟩, hge⟩,
          mem_filter.mpr ⟨hesupp, hTe⟩⟩⟩))
  have hA₃ : ∑ e ∈ A₃, w.weight e ≤
      ∑ ℓ ∈ Icc 1 r, ∑ T ∈ Sat ℓ, ∑ e ∈ supp.filter (T ⊆ ·), w.weight e :=
    (sum_biUnion_le_nonneg w.weight_nonneg _ _).trans <|
      sum_le_sum fun _ _ ↦ sum_biUnion_le_nonneg w.weight_nonneg _ _
  have hstep1 : ∑ e ∈ supp \ st.act, w.weight e ≤
      (∑ e ∈ A₁, w.weight e) + (∑ e ∈ st.E2, w.weight e) + ∑ e ∈ A₃, w.weight e := by
    have h1 := sum_le_sum_of_subset_of_nonneg hcov fun e _ _ ↦ w.weight_nonneg e
    have h2 := sum_union_inter (s₁ := A₁) (s₂ := st.E2 ∪ A₃) (f := w.weight)
    have h3 := sum_union_inter (s₁ := st.E2) (s₂ := A₃) (f := w.weight)
    have hnn1 : 0 ≤ ∑ e ∈ A₁ ∩ (st.E2 ∪ A₃), w.weight e :=
      sum_nonneg fun e _ ↦ w.weight_nonneg e
    have hnn2 : 0 ≤ ∑ e ∈ st.E2 ∩ A₃, w.weight e := sum_nonneg fun e _ ↦ w.weight_nonneg e
    linarith
  have hterm3_ell : ∀ ℓ ∈ Icc 1 r,
      ∑ T ∈ Sat ℓ, ∑ e ∈ supp.filter (T ⊆ ·), w.weight e ≤
        ((r.choose ℓ : ℝ) / τ) * aHyp.totalWeight := fun ℓ _ ↦ by
    have hT_le : ∀ T ∈ Sat ℓ, ∑ e ∈ supp.filter (T ⊆ ·), w.weight e ≤ aHyp.codegree T / τ := by
      intro T hT
      have hsub : ∑ e ∈ supp.filter (T ⊆ ·), w.weight e ≤ w.codegree T := by
        rw [sum_filter]
        exact sum_le_univ_sum_of_nonneg fun e ↦ by split_ifs; exacts [w.weight_nonneg e, le_rfl]
      exact hsub.trans ((le_div_iff₀ hτ0).mpr (by linarith [(mem_filter.mp hT).2]))
    calc ∑ T ∈ Sat ℓ, ∑ e ∈ supp.filter (T ⊆ ·), w.weight e
        ≤ ∑ T ∈ Sat ℓ, (aHyp.codegree T / τ) := sum_le_sum hT_le
      _ = (∑ T ∈ Sat ℓ, aHyp.codegree T) / τ := by simp only [div_eq_mul_inv, ← sum_mul]
      _ ≤ (∑ T ∈ (univ : Finset V).powersetCard ℓ, aHyp.codegree T) / τ :=
          div_le_div_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ ↦ aHyp.codegree_nonneg T)
            hτ0.le
      _ = ((r.choose ℓ : ℝ) / τ) * aHyp.totalWeight := by
          rw [aHyp.sum_codegree_powersetCard ℓ]; ring
  have hterm3 : ∑ ℓ ∈ Icc 1 r, ∑ T ∈ Sat ℓ, ∑ e ∈ supp.filter (T ⊆ ·), w.weight e ≤
      ((2 : ℝ) ^ r / τ) * aHyp.totalWeight := by
    refine (sum_le_sum hterm3_ell).trans ?_
    rw [show (∑ ℓ ∈ Icc 1 r, ((r.choose ℓ : ℝ) / τ) * aHyp.totalWeight) =
        ((∑ ℓ ∈ Icc 1 r, (r.choose ℓ : ℝ)) / τ) * aHyp.totalWeight by
      simp only [div_eq_mul_inv, ← sum_mul]]
    refine mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ hτ0.le) aHyp.totalWeight_nonneg
    have hnat : ∑ ℓ ∈ Icc 1 r, r.choose ℓ ≤ 2 ^ r :=
      (sum_le_sum_of_subset fun ℓ hℓ ↦
        mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hℓ).2)).trans_eq (Nat.sum_range_choose r)
    exact_mod_cast hnat
  have hE2_le : ∑ e ∈ st.E2, w.weight e ≤ (1 / τ) * aHyp.totalWeight := by
    rw [hinv.E2_sum]
    exact le_mul_of_one_le_left aHyp.totalWeight_nonneg ((one_le_div hτ0).mpr hτ1)
  have hrhs_eq : (1 / τ) * aHyp.totalWeight + ((2 : ℝ) ^ r / τ) * aHyp.totalWeight =
      ((1 + (2 : ℝ) ^ r) / τ) * aHyp.totalWeight := by ring
  change w.totalWeight / 2 ≤ (∑ e ∈ A₁, w.weight e) + ((1 + (2 : ℝ) ^ r) / τ) * aHyp.totalWeight
  linarith

private lemma degScythe_case1_weight {w : WeightedHypergraph (r + 1) V}
    {supp : Finset (Finset V)} (W : Finset V)
    (hcase1 : w.totalWeight / 4 ≤ ∑ e ∈ supp.filter (fun e ↦ ∃ u ∈ e, u ∈ W), w.weight e) :
    (w.induce (univ \ W)).totalWeight ≤ (1 - 1 / 4) * w.totalWeight := by
  have hdiff : w.totalWeight - (w.induce (univ \ W)).totalWeight =
      ∑ e : Finset V, if ¬ e ⊆ univ \ W then w.weight e else 0 := by
    rw [WeightedHypergraph.totalWeight, WeightedHypergraph.totalWeight, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ ↦ by dsimp only [WeightedHypergraph.induce]; split_ifs <;> ring
  have hle : ∑ e ∈ supp.filter (fun e ↦ ∃ u ∈ e, u ∈ W), w.weight e ≤
      w.totalWeight - (w.induce (univ \ W)).totalWeight := by
    rw [hdiff]
    refine (sum_le_sum fun e he ↦ ?_).trans (sum_le_univ_sum_of_nonneg fun e ↦ by
      by_cases hC : e ⊆ univ \ W <;> simp [hC, w.weight_nonneg e])
    rcases (mem_filter.mp he).2 with ⟨u, hue, huW⟩
    rw [ite_eq_left fun hsub ↦ (mem_sdiff.mp (hsub hue)).2 huW]
  linarith

private lemma degScythe_a_codegreeSum_le {w : WeightedHypergraph (r + 1) V}
    {supp : Finset (Finset V)} {τ : ℝ} (hτ0 : 0 < τ)
    {st : DegScytheState V} (hinv : DegScytheInv w supp τ st) :
    (⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩ : WeightedHypergraph r V).degCodegreeSum τ ≤
      2 * τ * w.degCodegreeSum τ := by
  let aHyp : WeightedHypergraph r V := ⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩
  have hvm : ∀ ℓ ∈ Icc 2 r, ∀ u : V,
      aHyp.degVertexMaxCodegree ℓ u ≤
        τ * w.degVertexMaxCodegree ℓ u + w.degVertexMaxCodegree (ℓ + 1) u := fun ℓ hℓ u ↦ by
    rcases mem_Icc.mp hℓ with ⟨h2, hr⟩
    refine aHyp.degVertexMaxCodegree_le_of_forall
      (add_nonneg (mul_nonneg hτ0.le (w.degVertexMaxCodegree_nonneg ℓ u))
        (w.degVertexMaxCodegree_nonneg (ℓ + 1) u)) fun T hT huT ↦ ?_
    have hc : aHyp.codegree T ≤ τ * w.codegree T + w.degVertexMaxCodegree (ℓ + 1) u :=
      hinv.a_codeg ℓ (by omega) hr T hT u huT
    nlinarith [w.codegree_le_degVertexMaxCodegree hT huT]
  have hsplit : aHyp.degCodegreeSum τ ≤
      (∑ ℓ ∈ Icc 2 r, (1 / τ ^ (ℓ - 1)) * (τ * ∑ u : V, w.degVertexMaxCodegree ℓ u)) +
      (∑ ℓ ∈ Icc 2 r, (1 / τ ^ (ℓ - 1)) * ∑ u : V, w.degVertexMaxCodegree (ℓ + 1) u) := by
    rw [WeightedHypergraph.degCodegreeSum, ← sum_add_distrib]
    refine sum_le_sum fun ℓ hℓ ↦ ?_
    have hu : ∑ u : V, aHyp.degVertexMaxCodegree ℓ u ≤
        τ * (∑ u : V, w.degVertexMaxCodegree ℓ u) +
          ∑ u : V, w.degVertexMaxCodegree (ℓ + 1) u := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_le_sum fun u _ ↦ hvm ℓ hℓ u
    linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1 / τ ^ (ℓ - 1))]
  have hnn : ∀ j ∈ Icc 2 (r + 1),
      0 ≤ τ * ((1 / τ ^ (j - 1)) * ∑ u : V, w.degVertexMaxCodegree j u) := fun j _ ↦
    mul_nonneg hτ0.le (mul_nonneg (by positivity)
      (sum_nonneg fun u _ ↦ w.degVertexMaxCodegree_nonneg j u))
  have hterm1 : ∑ ℓ ∈ Icc 2 r, (1 / τ ^ (ℓ - 1)) * (τ * ∑ u : V, w.degVertexMaxCodegree ℓ u) ≤
      τ * w.degCodegreeSum τ := by
    rw [WeightedHypergraph.degCodegreeSum, mul_sum]
    refine (sum_le_sum fun ℓ _ ↦ le_of_eq (by ring :
      (1 / τ ^ (ℓ - 1)) * (τ * ∑ u : V, w.degVertexMaxCodegree ℓ u) =
      τ * ((1 / τ ^ (ℓ - 1)) * ∑ u : V, w.degVertexMaxCodegree ℓ u))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.le_succ r))
      fun j hj _ ↦ hnn j hj
  have hterm2 :
      ∑ ℓ ∈ Icc 2 r, (1 / τ ^ (ℓ - 1)) * ∑ u : V, w.degVertexMaxCodegree (ℓ + 1) u ≤
        τ * w.degCodegreeSum τ := by
    have hbij :
        ∑ ℓ ∈ Icc 2 r, (1 / τ ^ (ℓ - 1)) * ∑ u : V, w.degVertexMaxCodegree (ℓ + 1) u =
          ∑ j ∈ Icc 3 (r + 1),
            τ * ((1 / τ ^ (j - 1)) * ∑ u : V, w.degVertexMaxCodegree j u) := by
      refine sum_bij (fun ℓ _ ↦ ℓ + 1)
        (fun ℓ hℓ ↦ by rcases mem_Icc.mp hℓ with ⟨h1, h2⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ by rcases mem_Icc.mp hj with ⟨h1, h2⟩
                       exact ⟨j - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun ℓ hℓ ↦ by
          have hℓ1 : 1 ≤ ℓ := by have := (mem_Icc.mp hℓ).1; omega
          rw [show ℓ + 1 - 1 = ℓ by omega,
            show τ ^ ℓ = τ * τ ^ (ℓ - 1) by rw [← pow_succ', Nat.sub_add_cancel hℓ1]]
          field_simp [hτ0.ne'])
    rw [hbij, WeightedHypergraph.degCodegreeSum, mul_sum]
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega)) fun j hj _ ↦ hnn j hj
  linarith

private lemma degScythe_case2_weight (hr : 1 ≤ r) {w : WeightedHypergraph (r + 1) V}
    {supp : Finset (Finset V)} {δ₀ δih M τ : ℝ} (hτ0 : 0 < τ) (hM : 0 < M) (hδih : 0 < δih)
    (hδ₀_le : δ₀ ≤ δih / (2 * M)) (hcsum : w.degCodegreeSum τ ≤ δ₀ * w.totalWeight)
    {st : DegScytheState V} (hinv : DegScytheInv w supp τ st) {C : Finset V}
    (ha_lb : τ * w.totalWeight ≤ M * ∑ e' : Finset V, st.aWeight e')
    (ha_drop :
      ((⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩ : WeightedHypergraph r V).induce C).totalWeight ≤
        (1 - δih) * ∑ e' : Finset V, st.aWeight e') :
    (w.induce C).totalWeight ≤
      (1 - δih / (2 * ((r + 1 : ℕ) : ℝ) * M)) * w.totalWeight := by
  let aHyp : WeightedHypergraph r V := ⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩
  change τ * w.totalWeight ≤ M * aHyp.totalWeight at ha_lb
  change (aHyp.induce C).totalWeight ≤ (1 - δih) * aHyp.totalWeight at ha_drop
  have h1 : δih * aHyp.totalWeight ≤ ∑ v ∈ univ \ C, aHyp.codegree {v} :=
    (by linarith : δih * aHyp.totalWeight ≤ aHyp.totalWeight - (aHyp.induce C).totalWeight)
      |>.trans (aHyp.totalWeight_sub_induce_le_sum_codegree (fun _ _ ↦ subset_univ _) C)
  have h3 : ∑ v ∈ univ \ C, aHyp.codegree {v} ≤
      τ * (((r + 1 : ℕ) : ℝ) * (w.totalWeight - (w.induce C).totalWeight)) +
        δ₀ * τ * w.totalWeight := by
    have hstep : ∑ v ∈ univ \ C, aHyp.codegree {v} ≤
        ∑ v ∈ univ \ C, (τ * w.codegree {v} + w.degVertexMaxCodegree 2 v) :=
      sum_le_sum fun v _ ↦ by
        simpa [aHyp, WeightedHypergraph.codegree, degCodegreeFn] using
          hinv.a_codeg 1 le_rfl hr {v} (card_singleton v) v (mem_singleton_self v)
    rw [sum_add_distrib, ← mul_sum] at hstep
    have hvm : ∑ v ∈ univ \ C, w.degVertexMaxCodegree 2 v ≤ δ₀ * τ * w.totalWeight := by
      have hsub := sum_le_univ_sum_of_nonneg (s := univ \ C)
        fun v ↦ w.degVertexMaxCodegree_nonneg 2 v
      nlinarith [w.sum_degVertexMaxCodegree_two_le hr hτ0]
    nlinarith [w.sum_codegree_le_mul_totalWeight_sub_induce
      (A := univ \ C) disjoint_sdiff_self_left]
  have hlb' : (δih / M) * (τ * w.totalWeight) ≤ δih * aHyp.totalWeight := by
    have h := mul_le_mul_of_nonneg_left ha_lb (by positivity : 0 ≤ δih / M)
    have hEq : (δih / M) * (M * aHyp.totalWeight) = δih * aHyp.totalWeight := by
      field_simp [hM.ne']
    linarith
  have hcancel : (δih / M - δ₀) * w.totalWeight ≤
      ((r + 1 : ℕ) : ℝ) * (w.totalWeight - (w.induce C).totalWeight) :=
    le_of_mul_le_mul_left (by linarith : τ * ((δih / M - δ₀) * w.totalWeight) ≤
      τ * (((r + 1 : ℕ) : ℝ) * (w.totalWeight - (w.induce C).totalWeight))) hτ0
  have hgap : δih / (2 * M) ≤ δih / M - δ₀ := by
    have : δih / M - δih / (2 * M) = δih / (2 * M) := by field_simp [hM.ne']; ring
    linarith
  have hhalf := (mul_le_mul_of_nonneg_right hgap w.totalWeight_nonneg).trans hcancel
  have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hdiv : (δih / (2 * ((r + 1 : ℕ) : ℝ) * M)) * w.totalWeight ≤
      w.totalWeight - (w.induce C).totalWeight := by
    have hEq : ((r + 1 : ℕ) : ℝ) * ((δih / (2 * ((r + 1 : ℕ) : ℝ) * M)) * w.totalWeight) =
        (δih / (2 * M)) * w.totalWeight := by field_simp [hrpos.ne', hM.ne']
    exact le_of_mul_le_mul_left (hEq.le.trans hhalf) hrpos
  linarith

end ScytheHelpers

private lemma exists_weighted_codegree_step_one.{u} :
    ∃ C δ₀ δ₁ : ℝ, 0 < C ∧ 0 < δ₀ ∧ 0 < δ₁ ∧ δ₁ < 1 ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (w : WeightedHypergraph 1 V) {τ : ℝ},
        0 < τ → τ ≤ 1 → w.degCodegreeSum τ ≤ δ₀ * w.totalWeight →
        HasReplayableStep w C τ (1 - δ₁) := by
  refine ⟨1, 1, 1 / 2, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    fun {V} _ _ w {τ} hτ0 _ _ ↦ ?_⟩
  classical
  refine ⟨fun _ ↦ ∅, fun _ ↦ univ.filter fun v : V ↦ w.weight {v} = 0, fun I hI ↦
    ⟨empty_subset I, by simp only [card_empty, Nat.cast_zero, one_mul]; positivity,
      fun v hv ↦ mem_filter.mpr ⟨mem_univ v, by
        by_contra hne
        exact hI {v} (lt_of_le_of_ne (w.weight_nonneg {v}) (Ne.symm hne))
          (singleton_subset_iff.mpr hv)⟩,
      ?_, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  have hzero : (w.induce (univ.filter fun v : V ↦ w.weight {v} = 0)).totalWeight = 0 :=
    sum_eq_zero fun e _ ↦ by
      dsimp only [WeightedHypergraph.induce]; split_ifs with hsub
      · by_cases he1 : #e = 1
        · rcases card_eq_one.mp he1 with ⟨v, rfl⟩
          exact (mem_filter.mp (hsub (mem_singleton_self v))).2
        · exact w.weight_eq_zero_of_card_ne e he1
      · rfl
  rw [hzero]; linarith [w.totalWeight_nonneg]

private lemma exists_weighted_codegree_step_succ.{u} {r : ℕ} (hr : 1 ≤ r)
    (ih : ∃ C δ₀ δ₁ : ℝ, 0 < C ∧ 0 < δ₀ ∧ 0 < δ₁ ∧ δ₁ < 1 ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (w : WeightedHypergraph r V) {τ : ℝ},
        0 < τ → τ ≤ 1 → w.degCodegreeSum τ ≤ δ₀ * w.totalWeight →
        HasReplayableStep w C τ (1 - δ₁)) :
    ∃ C δ₀ δ₁ : ℝ, 0 < C ∧ 0 < δ₀ ∧ 0 < δ₁ ∧ δ₁ < 1 ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (w : WeightedHypergraph (r + 1) V) {τ : ℝ},
        0 < τ → τ ≤ 1 → w.degCodegreeSum τ ≤ δ₀ * w.totalWeight →
        HasReplayableStep w C τ (1 - δ₁) := by
  obtain ⟨Cih, δ₀ih, δ₁ih, hCih, hδ₀ih, hδ₁ih, _, hIH⟩ := ih
  set M : ℝ := 4 * (1 + (2 : ℝ) ^ r)
  have hM : 0 < M := by positivity
  set C : ℝ := 3 + Cih
  set δ₀ : ℝ := min 1 (min (δ₀ih / (2 * M)) (δ₁ih / (2 * M)))
  set δ₁ : ℝ := min (1 / 4) (δ₁ih / (2 * ((r + 1 : ℕ) : ℝ) * M))
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ₁ : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  refine ⟨C, δ₀, δ₁, by positivity, hδ₀, hδ₁, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
    fun {V} _ _ w {τ} hτ0 hτ1 hcsum ↦ ?_⟩
  classical
  by_cases hw0 : w.totalWeight = 0
  · refine ⟨fun _ ↦ ∅, fun _ ↦ univ, fun I _ ↦
      ⟨empty_subset I, by simp only [card_empty, Nat.cast_zero]; positivity, subset_univ I, ?_,
        fun _ _ _ ↦ ⟨rfl, rfl⟩⟩⟩
    rw [show w.induce univ = w by ext e; simp [WeightedHypergraph.induce], hw0, mul_zero]
  · have hwpos : 0 < w.totalWeight := lt_of_le_of_ne w.totalWeight_nonneg (Ne.symm hw0)
    have hVne : (univ : Finset V).Nonempty := by
      have hex : ∃ e : Finset V, 0 < w.weight e := by
        by_contra hnone; push Not at hnone
        exact hw0 (sum_eq_zero fun e _ ↦ le_antisymm (hnone e) (w.weight_nonneg e))
      rcases hex with ⟨e, hepos⟩
      rcases card_pos.mp (by rw [w.card_eq_of_weight_pos hepos]; omega : 0 < #e) with ⟨v, _⟩
      exact ⟨v, mem_univ v⟩
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hVne.choose⟩)
    let supp : Finset (Finset V) := univ.filter fun e ↦ 0 < w.weight e
    have hsupp : ∀ e, e ∈ supp ↔ 0 < w.weight e := fun e ↦ by simp [supp]
    let D : Finset V → ℝ := fun T ↦ τ * w.codegree T
    let init : DegScytheState V := ⟨supp, fun _ ↦ 0, ∅, ∅, ∅⟩
    let endSt : Finset V → DegScytheState V := fun X ↦ degScytheLoop hVne w D X #supp init
    have hinv_end : ∀ X, DegScytheInv w supp τ (endSt X) := fun X ↦
      degScytheInv_loop hr hVne hwpos hsupp X #supp init (degScytheInv_init hτ0 hsupp)
    have hhalt_end : ∀ X, 2 * degActWeight w (endSt X).act ≤ w.totalWeight := fun X ↦ by
      rcases degScytheLoop_halted hr hVne hwpos D X #supp init
          (fun e he ↦ w.card_eq_of_weight_pos ((hsupp e).mp he)) with h1 | h2
      · exact h1
      · have hact0 : (endSt X).act = ∅ :=
          card_eq_zero.mp (by dsimp only [endSt, init] at h2 ⊢; omega)
        rw [hact0, degActWeight, sum_empty, mul_zero]; exact w.totalWeight_nonneg
    let aHypOf : Finset V → WeightedHypergraph r V := fun X ↦
      ⟨(endSt X).aWeight, (hinv_end X).a_nonneg, (hinv_end X).a_card⟩
    let subFG : WeightedHypergraph r V → (Finset V → Finset V) × (Finset V → Finset V) := fun a ↦
      if hb : a.degCodegreeSum τ ≤ δ₀ih * a.totalWeight then
        let hfg := hIH a hτ0 hτ1 hb; (hfg.choose, hfg.choose_spec.choose)
      else (fun _ ↦ ∅, fun _ ↦ univ)
    let term1 : Finset V → ℝ := fun W ↦
      ∑ e ∈ supp.filter (fun e ↦ ∃ u ∈ e, u ∈ W), w.weight e
    let run : Finset V → Finset V × Finset V := fun X ↦
      if w.totalWeight / 4 ≤ term1 (endSt X).W then ((endSt X).S, univ \ (endSt X).W)
      else ((endSt X).S ∪ (subFG (aHypOf X)).1 X, (subFG (aHypOf X)).2 X)
    refine ⟨fun X ↦ (run X).1, fun X ↦ (run X).2, fun I hI ↦ ?_⟩
    have hind : DegScytheIndepInv w I (endSt I) :=
      degScytheIndepInv_loop hVne D hI #supp init (fun _ ↦ le_rfl)
        ⟨empty_subset I, disjoint_empty_left I, fun _ h ↦ absurd h (lt_irrefl 0)⟩
    have hScard := degScythe_card_S_le hr (min_le_left _ _) hτ0 hwpos hVpos hcsum (hinv_end I)
    dsimp only [run]; split_ifs with hcase1
    · refine ⟨hind.S_sub, hScard.trans (by nlinarith [hCih, hτ0, hVpos]),
        fun v hv ↦ mem_sdiff.mpr ⟨mem_univ v, fun hvW ↦ Finset.disjoint_left.mp hind.W_disj hvW hv⟩,
        by linarith [degScythe_case1_weight (endSt I).W hcase1,
          mul_le_mul_of_nonneg_right
            (min_le_left (1 / 4 : ℝ) (δ₁ih / (2 * ((r + 1 : ℕ) : ℝ) * M))) hwpos.le],
        fun T hT1 hT2 ↦ by
          have hendEq : endSt T = endSt I := degScytheLoop_congr hVne w D #supp init hT1 hT2
          simp [hendEq, hcase1]⟩
    · push Not at hcase1
      have hloss := degScythe_loss_bound hτ0 hτ1 hsupp (hinv_end I) (hhalt_end I)
      change w.totalWeight / 2 ≤ term1 (endSt I).W +
        ((1 + (2 : ℝ) ^ r) / τ) * (aHypOf I).totalWeight at hloss
      have ha_lb : τ * w.totalWeight ≤ M * (aHypOf I).totalWeight := by
        have h2 := mul_le_mul_of_nonneg_right
          (by linarith : w.totalWeight / 4 ≤ ((1 + (2 : ℝ) ^ r) / τ) * (aHypOf I).totalWeight)
          (by positivity : (0 : ℝ) ≤ 4 * τ)
        have hEq : ((1 + (2 : ℝ) ^ r) / τ) * (aHypOf I).totalWeight * (4 * τ) =
            M * (aHypOf I).totalWeight := by dsimp only [M]; field_simp [hτ0.ne']
        linarith
      have ha_csum : (aHypOf I).degCodegreeSum τ ≤ δ₀ih * (aHypOf I).totalWeight := by
        have hδ₀_ih : δ₀ ≤ δ₀ih / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
        have h4 : 2 * M * δ₀ ≤ δ₀ih := by
          have := (le_div_iff₀ (by positivity : 0 < 2 * M)).mp hδ₀_ih
          linarith
        exact (degScythe_a_codegreeSum_le hτ0 (hinv_end I)).trans <|
          (by nlinarith [hδ₀, ha_lb] : 2 * τ * w.degCodegreeSum τ ≤
            (2 * M * δ₀) * (aHypOf I).totalWeight).trans
            (mul_le_mul_of_nonneg_right h4 (aHypOf I).totalWeight_nonneg)
      have hsub_eq : subFG (aHypOf I) =
          ((hIH (aHypOf I) hτ0 hτ1 ha_csum).choose,
            (hIH (aHypOf I) hτ0 hτ1 ha_csum).choose_spec.choose) := by
        dsimp only [subFG]; rw [dite_eq_left ha_csum]
      obtain ⟨hfa_sub, hfa_card, hIa, ha_drop, ha_rep⟩ :=
        (hIH (aHypOf I) hτ0 hτ1 ha_csum).choose_spec.choose_spec I hind.a_indep
      have hw_drop := degScythe_case2_weight hr hτ0 hM hδ₁ih
        ((min_le_right _ _).trans (min_le_right _ _)) hcsum (hinv_end I) ha_lb ha_drop
      rw [hsub_eq]
      refine ⟨union_subset hind.S_sub hfa_sub, ?_, hIa, ?_, fun T hT1 hT2 ↦ ?_⟩
      · have hcu : (#((endSt I).S ∪ (hIH (aHypOf I) hτ0 hτ1 ha_csum).choose I) : ℝ) ≤
            (#(endSt I).S : ℝ) + (#((hIH (aHypOf I) hτ0 hτ1 ha_csum).choose I) : ℝ) := by
          exact_mod_cast card_union_le _ _
        dsimp only [C]; linarith
      · nlinarith [min_le_right (1 / 4 : ℝ) (δ₁ih / (2 * ((r + 1 : ℕ) : ℝ) * M)), hwpos]
      · have hendEq : endSt T = endSt I :=
          degScytheLoop_congr hVne w D #supp init (subset_union_left.trans hT1) hT2
        have haEq : aHypOf T = aHypOf I := by ext e'; dsimp only [aHypOf]; rw [hendEq]
        obtain ⟨hfaT, hgaT⟩ := ha_rep T (subset_union_right.trans hT1) hT2
        simp only [hendEq, not_le.mpr hcase1, ↓reduceIte, haEq, hsub_eq, hfaT, hgaT, and_self]

private theorem exists_weighted_codegree_step.{u} :
    ∀ r : ℕ, 1 ≤ r →
      ∃ C δ₀ δ₁ : ℝ, 0 < C ∧ 0 < δ₀ ∧ 0 < δ₁ ∧ δ₁ < 1 ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (w : WeightedHypergraph r V) {τ : ℝ},
          0 < τ → τ ≤ 1 → w.degCodegreeSum τ ≤ δ₀ * w.totalWeight →
          HasReplayableStep w C τ (1 - δ₁)
  | 0, hr => absurd hr (by omega)
  | 1, _ => exists_weighted_codegree_step_one.{u}
  | r + 2, _ => exists_weighted_codegree_step_succ.{u} (r := r + 1) (by omega)
      (exists_weighted_codegree_step (r + 1) (by omega))

end WeightedCodegreeScythe

/-! ### Saxton–Thomason / Morris–Saxton codegree-functional container step theorem -/

section CodegreeContainerStep

private lemma sum_choose_le_exp_mul_log {C τ : ℝ} (hC : 0 < C) (hτ0 : 0 < τ) (hτhalf : τ < 1 / 2)
    (N : ℕ) :
    ((∑ j ∈ Finset.range (⌊C * τ * (N : ℝ)⌋₊ + 1), N.choose j : ℕ) : ℝ) ≤
      Real.exp ((C + 2) * τ * Real.log (1 / τ) * (N : ℝ)) := by
  set k : ℕ := ⌊C * τ * (N : ℝ)⌋₊
  have h1 := SimpleGraph.sum_choose_le_inv_pow_mul_add_pow hτ0 (by linarith) N k
  have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (1 / τ) :=
    (by linarith [Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 2)] :
      (1 : ℝ) / 2 ≤ Real.log 2).trans <|
      Real.log_le_log (by positivity) ((le_div_iff₀ hτ0).mpr (by linarith))
  have hfac1 : τ⁻¹ ^ k ≤ Real.exp (C * τ * Real.log (1 / τ) * (N : ℝ)) := by
    rw [show τ⁻¹ ^ k = Real.exp ((k : ℝ) * Real.log (1 / τ)) by
      rw [one_div, Real.exp_natCast_mul, Real.exp_log (inv_pos.mpr hτ0)], Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by linarith)).trans_eq
      (by ring)
  have hfac2 : (1 + τ) ^ N ≤ Real.exp (2 * τ * Real.log (1 / τ) * (N : ℝ)) :=
    ((pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp τ]) N).trans_eq
      (Real.exp_natCast_mul N τ).symm).trans (Real.exp_le_exp.mpr (by
        have hτN : 0 ≤ τ * (N : ℝ) := by positivity
        nlinarith))
  exact h1.trans ((mul_le_mul hfac1 hfac2 (by positivity) (by positivity)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring))

/-- **Saxton–Thomason / Morris–Saxton Codegree-Functional Container Step Theorem**:
for every uniformity `r ≥ 2`, there exists `δ₀ > 0` such that for every `0 < δ < δ₀`, every
nonempty `r`-uniform hypergraph `H` on a finite vertex type `V`, and every `0 < τ < 1 / 2`
satisfying `H.unscaledCodegreeFunctional τ ≤ δ`, there exists a family `𝒞 : Finset (Finset V)` of
containers covering all weak independent sets of `H` such that
`#𝒞 ≤ exp (τ * log (1 / τ) * |V| / δ)` and `#(H.induce C).edges ≤ (1 - δ) * #H.edges` for every
`C ∈ 𝒞`. -/
theorem exists_container_family_of_unscaledCodegreeFunctional.{u} {r : ℕ} (hr : 2 ≤ r) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
        ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (H : UniformHypergraph r V) {τ : ℝ},
          H.edges.Nonempty → 0 < τ → τ < 1 / 2 →
          H.unscaledCodegreeFunctional τ ≤ δ →
          ∃ 𝒞 : Finset (Finset V),
            (#𝒞 : ℝ) ≤ Real.exp (τ * Real.log (1 / τ) * (Fintype.card V : ℝ) / δ) ∧
            (∀ I : Finset V, H.IsWeakIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
            (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ (1 - δ) * (#H.edges : ℝ)) := by
  obtain ⟨C, δ₀w, δ₁, hC, hδ₀w, hδ₁, _, hstep⟩ := exists_weighted_codegree_step.{u} r (by omega)
  set δ₀ : ℝ := min δ₀w (min δ₁ (1 / (C + 2)))
  refine ⟨δ₀, lt_min hδ₀w (lt_min hδ₁ (by positivity)),
    fun {δ} hδ_pos hδ_lt {V} _ _ H {τ} hne hτ0 hτhalf hfunc ↦ ?_⟩
  have hδ_le_w : δ ≤ δ₀w := hδ_lt.le.trans (min_le_left _ _)
  have hδ_le_drop : δ ≤ δ₁ := hδ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_inv : δ ≤ 1 / (C + 2) := hδ_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcsum_le : (WeightedHypergraph.ofUniform H).degCodegreeSum τ ≤
      δ₀w * (WeightedHypergraph.ofUniform H).totalWeight := by
    rw [WeightedHypergraph.degCodegreeSum_ofUniform (card_pos.mpr hne).ne' τ,
      WeightedHypergraph.totalWeight_ofUniform]
    nlinarith [show (0 : ℝ) ≤ (#H.edges : ℝ) from Nat.cast_nonneg _]
  obtain ⟨f, g, hfg⟩ := hstep (WeightedHypergraph.ofUniform H) hτ0 (by linarith) hcsum_le
  let 𝒮 : Finset (Finset V) := (univ.filter fun I : Finset V ↦ H.IsWeakIndep I).image f
  refine ⟨𝒮.image g, ?_, ?_, ?_⟩
  · let k : ℕ := ⌊C * τ * (Fintype.card V : ℝ)⌋₊
    have h𝒮sub : 𝒮 ⊆ (Finset.range (k + 1)).biUnion fun j ↦ (univ : Finset V).powersetCard j :=
      fun S hS ↦ by
        rcases mem_image.mp hS with ⟨I, hI, rfl⟩
        have hk := Nat.le_floor
          (hfg I ((WeightedHypergraph.isStrongIndep_ofUniform_iff H I).mpr
            (mem_filter.mp hI).2)).2.1
        exact mem_biUnion.mpr ⟨#(f I), mem_range.mpr (Nat.lt_succ_of_le hk),
          mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
    have hcard_nat : #(𝒮.image g) ≤ ∑ j ∈ Finset.range (k + 1), (Fintype.card V).choose j :=
      card_image_le.trans <| (card_le_card h𝒮sub).trans <| card_biUnion_le.trans_eq <|
        sum_congr rfl fun j _ ↦ by rw [card_powersetCard, card_univ]
    refine ((Nat.cast_le.mpr hcard_nat).trans
      (sum_choose_le_exp_mul_log hC hτ0 hτhalf (Fintype.card V))).trans (Real.exp_le_exp.mpr ?_)
    have hC2_le : C + 2 ≤ 1 / δ :=
      (le_div_iff₀ hδ_pos).mpr <| by
        linarith [(le_div_iff₀ (by positivity : 0 < C + 2)).mp hδ_le_inv]
    have hlog_nn : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr (by linarith))
    have hterm_nn : 0 ≤ τ * Real.log (1 / τ) * (Fintype.card V : ℝ) := by positivity
    exact (by ring : (C + 2) * τ * Real.log (1 / τ) * (Fintype.card V : ℝ) =
      (C + 2) * (τ * Real.log (1 / τ) * (Fintype.card V : ℝ))).trans_le <|
      (mul_le_mul_of_nonneg_right hC2_le hterm_nn).trans_eq (by ring)
  · intro I hI
    obtain ⟨hfsub, _, hIg, _, hrep⟩ :=
      hfg I ((WeightedHypergraph.isStrongIndep_ofUniform_iff H I).mpr hI)
    exact ⟨g (f I), mem_image_of_mem g (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ I, hI⟩)),
      (hrep (f I) Subset.rfl hfsub).2 ▸ hIg⟩
  · intro A hA
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases mem_image.mp hS with ⟨I, hI, rfl⟩
    obtain ⟨hfsub, _, _, hgwt, hrep⟩ :=
      hfg I ((WeightedHypergraph.isStrongIndep_ofUniform_iff H I).mpr (mem_filter.mp hI).2)
    rw [(hrep (f I) Subset.rfl hfsub).2]
    rw [WeightedHypergraph.totalWeight_induce_ofUniform,
      WeightedHypergraph.totalWeight_ofUniform] at hgwt
    nlinarith [show (0 : ℝ) ≤ (#H.edges : ℝ) from Nat.cast_nonneg _]

/-- **4-Uniform Saxton–Thomason / Morris–Saxton Codegree-Functional Container Step Theorem**:
specialization of `exists_container_family_of_unscaledCodegreeFunctional` to `4`-uniform
hypergraphs. -/
theorem exists_container_family_four_uniform.{u} :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
        ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (H : UniformHypergraph 4 V) {τ : ℝ},
          H.edges.Nonempty → 0 < τ → τ < 1 / 2 →
          H.unscaledCodegreeFunctional τ ≤ δ →
          ∃ 𝒞 : Finset (Finset V),
            (#𝒞 : ℝ) ≤ Real.exp (τ * Real.log (1 / τ) * (Fintype.card V : ℝ) / δ) ∧
            (∀ I : Finset V, H.IsWeakIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
            (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ (1 - δ) * (#H.edges : ℝ)) :=
  exists_container_family_of_unscaledCodegreeFunctional.{u} (r := 4) (by omega)

end CodegreeContainerStep

/-! ### Concrete witnesses -/

section Witnesses

/-- Exact evaluation of `unscaledCodegreeFunctional` on `complete 2 (Fin 4)` at `τ = 1 / 2`. -/
theorem unscaledCodegreeFunctional_complete_two_fin_four :
    (complete 2 (Fin 4)).unscaledCodegreeFunctional (1 / 2) = 4 / 3 := by
  have hedges : #(complete 2 (Fin 4)).edges = 6 := by
    rw [card_edges_complete, Fintype.card_fin]; decide
  have hvmax : ∀ v : Fin 4, (complete 2 (Fin 4)).vertexMaxCodegree 2 v = 1 := fun v ↦ by
    apply le_antisymm
    · rw [vertexMaxCodegree_def]
      exact Finset.sup_le fun T hT ↦
        codegree_le_one_of_card_eq _ (mem_powersetCard.mp (mem_filter.mp hT).1).2
    · obtain ⟨u, huv⟩ : ∃ u : Fin 4, u ≠ v := by
        by_cases hv : v = 0
        · exact ⟨1, by rw [hv]; decide⟩
        · exact ⟨0, Ne.symm hv⟩
      have hpair : #({v, u} : Finset (Fin 4)) = 2 := card_pair huv.symm
      have hcodeg : (complete 2 (Fin 4)).codegree ({v, u} : Finset (Fin 4)) = 1 := by
        rw [codegree_complete le_rfl hpair, Fintype.card_fin]; decide
      rw [← hcodeg, vertexMaxCodegree_def]
      exact le_sup (f := (complete 2 (Fin 4)).codegree)
        (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hpair⟩, mem_insert_self v {u}⟩)
  rw [unscaledCodegreeFunctional_def, hedges, show Finset.Icc 2 2 = ({2} : Finset ℕ) by decide,
    sum_singleton]
  simp only [hvmax, Nat.cast_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

-- Non-vacuity witness for `unscaledCodegreeFunctional` on `complete 2 (Fin 4)` at `τ = 1 / 2`.
example :
    0 < (complete 2 (Fin 4)).unscaledCodegreeFunctional (1 / 2) ∧
      (complete 2 (Fin 4)).unscaledCodegreeFunctional (1 / 2) = 4 / 3 ∧
      (complete 2 (Fin 4)).unscaledCodegreeFunctional (1 / 2) ≤
        (Fintype.card (Fin 4) : ℝ) / (#(complete 2 (Fin 4)).edges : ℝ) *
          ∑ j ∈ Finset.Icc 2 2,
            ((complete 2 (Fin 4)).maxCodegree j : ℝ) / ((1 / 2 : ℝ) ^ (j - 1)) := by
  refine ⟨?_, unscaledCodegreeFunctional_complete_two_fin_four,
    (complete 2 (Fin 4)).unscaledCodegreeFunctional_le_sum_maxCodegree (by norm_num)⟩
  rw [unscaledCodegreeFunctional_complete_two_fin_four]; norm_num

end Witnesses

end TauCeti.UniformHypergraph
