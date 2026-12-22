module

public import PaperLib.Combinatorics.Hypergraph.WastefulColoring.ReedLocalFinish
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.Independence.InfinitePi

/-!
# Wasteful Coloring Product Space, Equalized Marginals, and Partial-Coloring Gluing

Formalizes a single semi-random (Rödl nibble / Molloy–Reed wasteful coloring) step on a `k`-uniform
hypergraph `H` with list assignment `L : Finset V → Finset ℕ`:

1. **Finite non-dependent product space and equalized probability parameters**:
   `nibblePalette`, `NibbleCoord`, `NibbleVal` (`Fin (2 + #(nibblePalette H L))`), `NibbleConfig`,
   `nibbleRetentionProb`, `nibbleColoredProb`, `nibbleForbidProb`, and the finite product
   probability measure `nibbleMeasure H L ℓ D θ` combining tentative uniform-list edge choices,
   retention equalizing coins, and vertex-color phantom coins.
2. **Deterministic conflict-free retention and surviving-list gluing**:
   `edgeRetains`, `edgeOfficiallyColored`, `vertexRetains`, `vertexForbid`,
   `uncoloredHypergraph`, `survivingList`, and `puncturedSurvivingDegree`, proving color
   uniqueness, mutual exclusion on intersecting hyperedges, the degree upper bound
   `colorDegree_uncolored_survivingList_le`, and partial-coloring gluing
   `exists_isListEdgeColoring_of_uncolored`.
3. **Exact equalized marginals**:
   `measureReal_edgeRetains` (`= p_ret`), `measureReal_edgeOfficiallyColored` (`= q_col`),
   `measureReal_vertexRetains` (`= d_{H, L}(v, γ) * p_ret`), `measureReal_not_vertexForbid`
   (`= 1 - q_forb`), and `measureReal_vertexForbid` (`= q_forb`).

## Main declarations

- `TauCeti.UniformHypergraph.nibblePalette`, `NibbleCoord`, `NibbleVal`, `NibbleConfig`,
  `nibbleValFalse`, `nibbleValTrue`, `nibbleValColor`, `nibbleDecodeColor`,
  `nibbleRetentionProb`, `nibbleColoredProb`, `nibbleForbidProb`, `nibbleCoordMeasure`,
  `nibbleMeasure`.
- `TauCeti.UniformHypergraph.tentativeChoice`, `retCoin`, `phantomCoin`, `edgeRetains`,
  `edgeOfficiallyColored`, `vertexRetains`, `vertexForbid`, `uncoloredHypergraph`,
  `survivingList`, `puncturedSurvivingDegree`, `colorDegree_uncolored_survivingList_le`,
  `exists_isListEdgeColoring_of_uncolored`.
- `TauCeti.UniformHypergraph.nibbleCoordMeasure_real_choice_some`,
  `TauCeti.UniformHypergraph.nibbleCoordMeasure_real_choice_ne`,
  `TauCeti.UniformHypergraph.nibbleCoordMeasure_real_choice_ne_two`,
  `TauCeti.UniformHypergraph.nibbleCoordMeasure_real_ret_true`,
  `TauCeti.UniformHypergraph.measureReal_edgeRetains`,
  `TauCeti.UniformHypergraph.measureReal_edgeOfficiallyColored`,
  `TauCeti.UniformHypergraph.measureReal_vertexRetains`,
  `TauCeti.UniformHypergraph.measureReal_not_vertexForbid`,
  `TauCeti.UniformHypergraph.measureReal_vertexForbid`,
  `TauCeti.UniformHypergraph.uncoloredHypergraph_empty`.

## References

* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.UniformHypergraph

/-! ### 1. Finite Product Space, Coin Biases, and `nibbleMeasure` -/

section ProductSpaceAndBiases

variable {k : ℕ} {V : Type*}

/-- Active color palette `H.edges.biUnion L` of a hypergraph list assignment. -/
def nibblePalette (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) : Finset ℕ :=
  H.edges.biUnion L

/-- Definitional unfolding of `TauCeti.UniformHypergraph.nibblePalette`. -/
lemma nibblePalette_def (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) :
    nibblePalette H L = H.edges.biUnion L :=
  rfl

/-- Membership in `nibblePalette H L`. -/
@[simp, grind =]
theorem mem_nibblePalette_iff {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {γ : ℕ} :
    γ ∈ nibblePalette H L ↔ ∃ e ∈ H.edges, γ ∈ L e := by
  rw [nibblePalette_def, mem_biUnion]

/-- Every color in `L e` (`e ∈ H.edges`) belongs to `nibblePalette H L`. -/
theorem subset_nibblePalette_of_mem {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {e : Finset V} (he : e ∈ H.edges) : L e ⊆ nibblePalette H L :=
  subset_biUnion_of_mem L he

/-- Coordinate index type for one wasteful coloring step:
- `Sum.inl e`: tentative color choice of hyperedge `e : ↥H.edges`,
- `Sum.inr (Sum.inl (e, γ))`: retention equalizing coin for `(e, γ)`,
- `Sum.inr (Sum.inr (v, γ))`: vertex-color phantom equalizing coin for `(v, γ)`. -/
abbrev NibbleCoord (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) : Type _ :=
  ↥H.edges ⊕ (↥H.edges × ↥(nibblePalette H L)) ⊕ (V × ↥(nibblePalette H L))

/-- Uniform finite value type `Fin (2 + #(nibblePalette H L))` shared across all coordinates of
`NibbleCoord H L`: index `0` encodes `false` / abstention, index `1` encodes coin `true`, and
index `2 + idx(γ)` encodes choosing color `γ : ↥(nibblePalette H L)`. -/
abbrev NibbleVal (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) : Type :=
  Fin (2 + #(nibblePalette H L))

/-- Configuration space `NibbleCoord H L → NibbleVal H L` of one wasteful coloring step. -/
abbrev NibbleConfig (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) : Type _ :=
  NibbleCoord H L → NibbleVal H L

/-- Canonical `false` / abstention value `0` in `NibbleVal H L`. -/
def nibbleValFalse {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} : NibbleVal H L :=
  ⟨0, by omega⟩

/-- Canonical coin-`true` value `1` in `NibbleVal H L`. -/
def nibbleValTrue {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} : NibbleVal H L :=
  ⟨1, by omega⟩

/-- Injection of palette colors `γ : ↥(nibblePalette H L)` into `NibbleVal H L` at `2 + idx(γ)`. -/
noncomputable def nibbleValColor {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (γ : ↥(nibblePalette H L)) : NibbleVal H L :=
  ⟨2 + ((nibblePalette H L).equivFin γ).val, by
    have hlt := ((nibblePalette H L).equivFin γ).isLt
    omega⟩

/-- Partial decoder on `NibbleVal H L` returning `some γ` on `nibbleValColor γ` and `none` on
`{0, 1}`. -/
noncomputable def nibbleDecodeColor {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (z : NibbleVal H L) : Option ℕ :=
  if hz : 2 ≤ z.val then
    some (((nibblePalette H L).equivFin.symm ⟨z.val - 2, by
      have hlt := z.isLt
      omega⟩).val)
  else none

/-- `nibbleValColor` is injective. -/
theorem nibbleValColor_injective {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} :
    Function.Injective (nibbleValColor (H := H) (L := L)) := by
  intro γ₁ γ₂ hEq
  have hval : ((nibblePalette H L).equivFin γ₁).val = ((nibblePalette H L).equivFin γ₂).val := by
    have h1 := congrArg Fin.val hEq
    dsimp only [nibbleValColor] at h1
    omega
  exact (nibblePalette H L).equivFin.injective (Fin.ext hval)

/-- `nibbleDecodeColor` on `nibbleValFalse` is `none`. -/
@[simp]
theorem nibbleDecodeColor_false {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} :
    nibbleDecodeColor (H := H) (L := L) nibbleValFalse = none := by
  simp [nibbleDecodeColor, nibbleValFalse]

/-- `nibbleDecodeColor` left-inverts `nibbleValColor`. -/
@[simp]
theorem nibbleDecodeColor_color {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (γ : ↥(nibblePalette H L)) :
    nibbleDecodeColor (nibbleValColor γ) = some γ.val := by
  have hz : 2 ≤ (nibbleValColor γ).val := by
    dsimp only [nibbleValColor]
    omega
  simp only [nibbleDecodeColor, hz, ↓reduceDIte]
  congr 1
  have hfin : (⟨(nibbleValColor γ).val - 2, by
      have hlt := (nibbleValColor γ).isLt
      omega⟩ : Fin #(nibblePalette H L)) = (nibblePalette H L).equivFin γ := by
    ext
    dsimp only [nibbleValColor]
    omega
  rw [hfin, Equiv.symm_apply_apply]

/-- `nibbleDecodeColor z = some γ` for `γ ∈ nibblePalette H L` iff `z = nibbleValColor ⟨γ, hγ⟩`. -/
theorem nibbleDecodeColor_eq_some_iff {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {z : NibbleVal H L} {γ : ℕ} (hγ : γ ∈ nibblePalette H L) :
    nibbleDecodeColor z = some γ ↔ z = nibbleValColor ⟨γ, hγ⟩ := by
  constructor
  · intro hdec
    by_cases hz : 2 ≤ z.val
    · simp only [nibbleDecodeColor, hz, ↓reduceDIte, Option.some.injEq] at hdec
      let idx : Fin #(nibblePalette H L) := ⟨z.val - 2, by
        have hlt := z.isLt
        omega⟩
      have hsymm : (nibblePalette H L).equivFin.symm idx = ⟨γ, hγ⟩ := Subtype.ext hdec
      have heq_idx : (nibblePalette H L).equivFin ⟨γ, hγ⟩ = idx := by
        rw [← hsymm, Equiv.apply_symm_apply]
      ext
      dsimp only [nibbleValColor]
      rw [heq_idx]
      dsimp only [idx]
      omega
    · simp [nibbleDecodeColor, hz] at hdec
  · rintro rfl
    exact nibbleDecodeColor_color ⟨γ, hγ⟩

/-- Equalized single-color retention probability
`p_ret = (θ / ℓ) * (1 - θ / ℓ) ^ (k * D)`. -/
noncomputable def nibbleRetentionProb (k ℓ D : ℕ) (θ : ℝ) : ℝ :=
  (θ / (ℓ : ℝ)) * (1 - θ / (ℓ : ℝ)) ^ (k * D)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.nibbleRetentionProb`. -/
lemma nibbleRetentionProb_def (k ℓ D : ℕ) (θ : ℝ) :
    nibbleRetentionProb k ℓ D θ = (θ / (ℓ : ℝ)) * (1 - θ / (ℓ : ℝ)) ^ (k * D) :=
  rfl

/-- Equalized hyperedge coloring probability `q_col = ℓ * p_ret = θ * (1 - θ / ℓ) ^ (k * D)`. -/
noncomputable def nibbleColoredProb (k ℓ D : ℕ) (θ : ℝ) : ℝ :=
  (ℓ : ℝ) * nibbleRetentionProb k ℓ D θ

/-- Definitional unfolding of `TauCeti.UniformHypergraph.nibbleColoredProb`. -/
lemma nibbleColoredProb_def (k ℓ D : ℕ) (θ : ℝ) :
    nibbleColoredProb k ℓ D θ = (ℓ : ℝ) * nibbleRetentionProb k ℓ D θ :=
  rfl

/-- When `1 ≤ ℓ`, `nibbleColoredProb k ℓ D θ = θ * (1 - θ / ℓ) ^ (k * D)`. -/
theorem nibbleColoredProb_eq {k ℓ D : ℕ} (hℓ : 1 ≤ ℓ) (θ : ℝ) :
    nibbleColoredProb k ℓ D θ = θ * (1 - θ / (ℓ : ℝ)) ^ (k * D) := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nibbleColoredProb_def, nibbleRetentionProb_def]
  field_simp [hℓ_ne]

/-- Equalized vertex-color forbidden probability `q_forb = D * p_ret = (D / ℓ) * q_col`. -/
noncomputable def nibbleForbidProb (k ℓ D : ℕ) (θ : ℝ) : ℝ :=
  (D : ℝ) * nibbleRetentionProb k ℓ D θ

/-- Definitional unfolding of `TauCeti.UniformHypergraph.nibbleForbidProb`. -/
lemma nibbleForbidProb_def (k ℓ D : ℕ) (θ : ℝ) :
    nibbleForbidProb k ℓ D θ = (D : ℝ) * nibbleRetentionProb k ℓ D θ :=
  rfl

/-- When `1 ≤ ℓ`, `nibbleForbidProb k ℓ D θ = ((D : ℝ) / ℓ) * nibbleColoredProb k ℓ D θ`. -/
theorem nibbleForbidProb_eq_div_mul {k ℓ D : ℕ} (hℓ : 1 ≤ ℓ) (θ : ℝ) :
    nibbleForbidProb k ℓ D θ = ((D : ℝ) / (ℓ : ℝ)) * nibbleColoredProb k ℓ D θ := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nibbleForbidProb_def, nibbleColoredProb_def]
  field_simp [hℓ_ne]

/-- Basic bounds `0 ≤ nibbleRetentionProb k ℓ D θ ≤ θ / ℓ` and `0 ≤ nibbleForbidProb ≤
nibbleColoredProb ≤ θ` when `1 ≤ ℓ`, `D ≤ ℓ`, and `0 ≤ θ ≤ 1`. -/
theorem nibbleProb_bounds {k ℓ D : ℕ} (hℓ : 1 ≤ ℓ) (hDℓ : D ≤ ℓ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ nibbleRetentionProb k ℓ D θ ∧
      nibbleRetentionProb k ℓ D θ ≤ θ / (ℓ : ℝ) ∧
      0 ≤ nibbleForbidProb k ℓ D θ ∧
      nibbleForbidProb k ℓ D θ ≤ nibbleColoredProb k ℓ D θ ∧
      nibbleColoredProb k ℓ D θ ≤ θ := by
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hdiv0 : 0 ≤ θ / (ℓ : ℝ) := div_nonneg hθ0 (by linarith)
  have hdiv1 : θ / (ℓ : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (hθ1.trans hℓ1)
  have hpow0 : 0 ≤ (1 - θ / (ℓ : ℝ)) ^ (k * D) := pow_nonneg (by linarith) _
  have hpow1 : (1 - θ / (ℓ : ℝ)) ^ (k * D) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hret0 : 0 ≤ nibbleRetentionProb k ℓ D θ := mul_nonneg hdiv0 hpow0
  have hret_le : nibbleRetentionProb k ℓ D θ ≤ θ / (ℓ : ℝ) := by
    rw [nibbleRetentionProb_def]
    exact mul_le_of_le_one_right hdiv0 hpow1
  have hDR : (D : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDℓ
  have hforb0 : 0 ≤ nibbleForbidProb k ℓ D θ := mul_nonneg (Nat.cast_nonneg D) hret0
  have hforb_le : nibbleForbidProb k ℓ D θ ≤ nibbleColoredProb k ℓ D θ := by
    rw [nibbleForbidProb_def, nibbleColoredProb_def]
    exact mul_le_mul_of_nonneg_right hDR hret0
  have hcol_le : nibbleColoredProb k ℓ D θ ≤ θ := by
    rw [nibbleColoredProb_eq hℓ]
    exact mul_le_of_le_one_right hθ0 hpow1
  exact ⟨hret0, hret_le, hforb0, hforb_le, hcol_le⟩

/-- Clamping map `min 1 (max 0 x)` into `[0, 1]`. -/
noncomputable def nibbleClampUnit (x : ℝ) : ℝ :=
  min 1 (max 0 x)

private lemma nibbleClampUnit_bounds (x : ℝ) :
    0 ≤ nibbleClampUnit x ∧ nibbleClampUnit x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩

private lemma nibbleClampUnit_eq_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    nibbleClampUnit x = x := by
  rw [nibbleClampUnit, max_eq_right hx0, min_eq_right hx1]

/-- Bernoulli coin PMF supported on `{nibbleValFalse, nibbleValTrue}` inside `Fin (2 + m)`. -/
noncomputable def nibbleCoinPMF (m : ℕ) (p : ℝ) : PMF (Fin (2 + m)) :=
  let q := nibbleClampUnit p
  let zT : Fin (2 + m) := ⟨1, by omega⟩
  let zF : Fin (2 + m) := ⟨0, by omega⟩
  PMF.ofFintype
    (fun z : Fin (2 + m) ↦
      if z = zT then ENNReal.ofReal q
      else if z = zF then ENNReal.ofReal (1 - q)
      else 0)
    (by
      have hq := nibbleClampUnit_bounds p
      have hTF : zT ≠ zF := by
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp only [zT, zF] at hv
        omega
      rw [← Finset.add_sum_erase _ _ (mem_univ zT),
        ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hTF.symm, mem_univ zF⟩)]
      have hrest : ∑ x ∈ (univ.erase zT).erase zF,
          (if x = zT then ENNReal.ofReal q
           else if x = zF then ENNReal.ofReal (1 - q) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rcases mem_erase.mp hx with ⟨hxF, hx'⟩
        have hxT : x ≠ zT := (mem_erase.mp hx').1
        simp [hxT, hxF]
      simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (hTF.symm h).elim, hrest, add_zero]
      dsimp only [q]
      rw [← ENNReal.ofReal_add hq.1 (by linarith [hq.2]), add_sub_cancel, ENNReal.ofReal_one])

private lemma nibbleCoinPMF_real_true (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((nibbleCoinPMF m p).toMeasure).real ({⟨1, by omega⟩} : Set (Fin (2 + m))) = p := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [nibbleCoinPMF, PMF.ofFintype_apply, ↓reduceIte, nibbleClampUnit_eq_of_mem hp0 hp1,
    ENNReal.toReal_ofReal hp0]

private lemma nibbleCoinPMF_real_ne_true (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((nibbleCoinPMF m p).toMeasure).real {z : Fin (2 + m) | z ≠ ⟨1, by omega⟩} = 1 - p := by
  have hcompl : {z : Fin (2 + m) | z ≠ ⟨1, by omega⟩} =
      ({⟨1, by omega⟩} : Set (Fin (2 + m)))ᶜ := by
    ext z
    simp
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton _),
    nibbleCoinPMF_real_true m hp0 hp1]

/-- Embedding of edge-list colors `↥(L e.1)` into `NibbleVal H L`. -/
noncomputable def nibbleListValEmb {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (e : ↥H.edges) : ↥(L e.val) ↪ NibbleVal H L where
  toFun x := nibbleValColor ⟨x.val, subset_nibblePalette_of_mem e.property x.property⟩
  inj' := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
    injection nibbleValColor_injective hEq with hv
    subst hv
    rfl

@[simp]
private lemma nibbleListValEmb_apply {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (e : ↥H.edges) (x : ↥(L e.val)) :
    nibbleListValEmb e x =
        nibbleValColor ⟨x.val, subset_nibblePalette_of_mem e.property x.property⟩ :=
  rfl

/-- Tentative edge-choice PMF on `NibbleVal H L` placing mass `1 - θ` on `nibbleValFalse` and mass
`θ / #(L e.1)` on `nibbleValColor ⟨γ, _⟩` for each `γ ∈ L e.1`. -/
noncomputable def nibbleChoicePMF (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (θ : ℝ) (e : ↥H.edges) : PMF (NibbleVal H L) :=
  let m : ℕ := #(L e.val)
  if hm : m = 0 then nibbleCoinPMF #(nibblePalette H L) 0
  else
    let q := nibbleClampUnit θ
    PMF.ofFintype
      (fun z : NibbleVal H L ↦
        if z = nibbleValFalse then ENNReal.ofReal (1 - q)
        else
          match nibbleDecodeColor z with
          | some γ => if γ ∈ L e.val then ENNReal.ofReal (q / (m : ℝ)) else 0
          | none => 0)
      (by
        have hq := nibbleClampUnit_bounds θ
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        let S : Finset (NibbleVal H L) := (univ : Finset ↥(L e.val)).map (nibbleListValEmb e)
        have hnone_notMem : (nibbleValFalse : NibbleVal H L) ∉ S := by
          intro hmem
          rcases mem_map.mp hmem with ⟨x, _, hEq⟩
          rw [nibbleListValEmb_apply] at hEq
          have hv := congrArg Fin.val hEq
          dsimp only [nibbleValColor, nibbleValFalse] at hv
          omega
        have hsplit : ∑ z : NibbleVal H L,
            (if z = nibbleValFalse then ENNReal.ofReal (1 - q)
             else match nibbleDecodeColor z with
               | some γ => if γ ∈ L e.val then ENNReal.ofReal (q / (m : ℝ)) else 0
               | none => (0 : ℝ≥0∞)) =
            ENNReal.ofReal (1 - q) + ∑ _z ∈ S, ENNReal.ofReal (q / (m : ℝ)) := by
          rw [← Finset.add_sum_erase _ _ (mem_univ (nibbleValFalse : NibbleVal H L))]
          simp only [↓reduceIte]
          congr 1
          have hsub : S ⊆ univ.erase nibbleValFalse := fun z hz ↦
            mem_erase.mpr ⟨fun hEq ↦ hnone_notMem (hEq ▸ hz), mem_univ z⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            have hneF : z ≠ nibbleValFalse := fun hEq ↦ hnone_notMem (hEq ▸ hz)
            rcases mem_map.mp hz with ⟨x, _, rfl⟩
            rw [ite_eq_right_iff.mpr fun h ↦ (hneF h).elim, nibbleListValEmb_apply]
            simp only [nibbleDecodeColor_color, x.property, ↓reduceIte]
          · intro z hz hzS
            have hneF : z ≠ nibbleValFalse := (mem_erase.mp hz).1
            simp only [ite_eq_right_iff.mpr fun h ↦ (hneF h).elim]
            cases hdec : nibbleDecodeColor z with
            | none => rfl
            | some γ =>
              by_cases hγL : γ ∈ L e.val
              · exfalso
                have hγP : γ ∈ nibblePalette H L := subset_nibblePalette_of_mem e.property hγL
                have hz_eq : z = nibbleValColor ⟨γ, hγP⟩ :=
                  (nibbleDecodeColor_eq_some_iff hγP).mp hdec
                exact hzS (mem_map.mpr ⟨⟨γ, hγL⟩, mem_univ _, hz_eq.symm⟩)
              · simp [hγL]
        rw [hsplit, Finset.sum_const]
        have hS_card : #S = m := by
          dsimp only [S, m]
          rw [card_map, card_univ, Fintype.card_coe]
        dsimp only [q]
        rw [hS_card, nsmul_eq_mul, ← ENNReal.ofReal_natCast m,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg m), mul_div_cancel₀ _ hm_pos.ne',
          ← ENNReal.ofReal_add (by linarith [hq.2]) hq.1, sub_add_cancel, ENNReal.ofReal_one])

private lemma nibbleChoicePMF_real_some {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {ℓ : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {e : ↥H.edges}
    (hLe : #(L e.val) = ℓ) {γ : ℕ} (hγ : γ ∈ L e.val) :
    ((nibbleChoicePMF H L θ e).toMeasure).real
      {z : NibbleVal H L | nibbleDecodeColor z = some γ} = θ / (ℓ : ℝ) := by
  have hℓ_ne : ℓ ≠ 0 := by omega
  have hγP : γ ∈ nibblePalette H L := subset_nibblePalette_of_mem e.property hγ
  let z₀ : NibbleVal H L := nibbleValColor ⟨γ, hγP⟩
  have hset :
      {z : NibbleVal H L | nibbleDecodeColor z = some γ} = ({z₀} : Set (NibbleVal H L)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact nibbleDecodeColor_eq_some_iff hγP
  have hneF : z₀ ≠ nibbleValFalse := by
    intro hEq
    have hv := congrArg Fin.val hEq
    dsimp only [z₀, nibbleValColor, nibbleValFalse] at hv
    omega
  rw [hset, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hval : nibbleChoicePMF H L θ e z₀ = ENNReal.ofReal (θ / (ℓ : ℝ)) := by
    simp only [nibbleChoicePMF, hLe, hℓ_ne, ↓reduceDIte, PMF.ofFintype_apply,
      ite_eq_right_iff.mpr fun h ↦ (hneF h).elim, z₀, nibbleDecodeColor_color, hγ, ↓reduceIte,
      nibbleClampUnit_eq_of_mem hθ0 hθ1]
  rw [hval, ENNReal.toReal_ofReal (div_nonneg hθ0 (Nat.cast_nonneg ℓ))]

private lemma nibbleChoicePMF_real_ne_some {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {ℓ : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {e : ↥H.edges}
    (hLe : #(L e.val) = ℓ) {γ : ℕ} (hγ : γ ∈ L e.val) :
    ((nibbleChoicePMF H L θ e).toMeasure).real
      {z : NibbleVal H L | nibbleDecodeColor z ≠ some γ} = 1 - θ / (ℓ : ℝ) := by
  have hcompl : {z : NibbleVal H L | nibbleDecodeColor z ≠ some γ} =
      {z : NibbleVal H L | nibbleDecodeColor z = some γ}ᶜ := by
    ext z
    simp
  rw [hcompl, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
    nibbleChoicePMF_real_some hℓ hθ0 hθ1 hLe hγ]

/-- Per-coordinate marginal law of `nibbleMeasure H L ℓ D θ`. -/
noncomputable def nibbleCoordMeasure [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ℓ D : ℕ) (θ : ℝ) : NibbleCoord H L → Measure (NibbleVal H L)
  | Sum.inl e => (nibbleChoicePMF H L θ e).toMeasure
  | Sum.inr (Sum.inl p) =>
      (nibbleCoinPMF #(nibblePalette H L)
        ((1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L p.1.val p.2.val)))).toMeasure
  | Sum.inr (Sum.inr p) =>
      let r : ℝ := (H.colorDegree L p.1 p.2.val : ℝ) * nibbleRetentionProb k ℓ D θ
      (nibbleCoinPMF #(nibblePalette H L) ((nibbleForbidProb k ℓ D θ - r) / (1 - r))).toMeasure

/-- Every coordinate marginal `nibbleCoordMeasure H L ℓ D θ c` is a probability measure. -/
instance instIsProbabilityMeasureNibbleCoordMeasure [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ℓ D : ℕ) (θ : ℝ) (c : NibbleCoord H L) :
    IsProbabilityMeasure (nibbleCoordMeasure H L ℓ D θ c) := by
  rcases c with e | ⟨p | p⟩
  · exact PMF.toMeasure.isProbabilityMeasure _
  · exact PMF.toMeasure.isProbabilityMeasure _
  · exact PMF.toMeasure.isProbabilityMeasure _

/-- **Single-step wasteful coloring product probability measure** on `NibbleConfig H L`. -/
noncomputable def nibbleMeasure [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ℓ D : ℕ) (θ : ℝ) : Measure (NibbleConfig H L) :=
  Measure.pi (nibbleCoordMeasure H L ℓ D θ)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.nibbleMeasure`. -/
lemma nibbleMeasure_def [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ℓ D : ℕ) (θ : ℝ) :
    nibbleMeasure H L ℓ D θ = Measure.pi (nibbleCoordMeasure H L ℓ D θ) :=
  rfl

/-- `nibbleMeasure H L ℓ D θ` is a probability measure. -/
instance instIsProbabilityMeasureNibbleMeasure [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) (ℓ D : ℕ) (θ : ℝ) :
    IsProbabilityMeasure (nibbleMeasure H L ℓ D θ) := by
  rw [nibbleMeasure_def]
  infer_instance

/-- Marginal probability at `Sum.inl e` of choosing `some γ` (`γ ∈ L e.1`). -/
theorem nibbleCoordMeasure_real_choice_some [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {e : ↥H.edges} (hLe : #(L e.val) = ℓ) {γ : ℕ} (hγ : γ ∈ L e.val) :
    (nibbleCoordMeasure H L ℓ D θ (Sum.inl e)).real
      {z : NibbleVal H L | nibbleDecodeColor z = some γ} = θ / (ℓ : ℝ) :=
  nibbleChoicePMF_real_some hℓ hθ0 hθ1 hLe hγ

/-- Marginal probability at `Sum.inl e` of avoiding `some γ` (`γ ∈ L e.1`). -/
theorem nibbleCoordMeasure_real_choice_ne [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {e : ↥H.edges} (hLe : #(L e.val) = ℓ) {γ : ℕ} (hγ : γ ∈ L e.val) :
    (nibbleCoordMeasure H L ℓ D θ (Sum.inl e)).real
      {z : NibbleVal H L | nibbleDecodeColor z ≠ some γ} = 1 - θ / (ℓ : ℝ) :=
  nibbleChoicePMF_real_ne_some hℓ hθ0 hθ1 hLe hγ

/-- Marginal probability at `Sum.inl e` of avoiding two distinct colors `δ ≠ γ` (`δ, γ ∈ L e.1`).
-/
theorem nibbleCoordMeasure_real_choice_ne_two [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {e : ↥H.edges} (hLe : #(L e.val) = ℓ) {δ γ : ℕ} (hδ : δ ∈ L e.val) (hγ : γ ∈ L e.val)
    (hne : δ ≠ γ) :
    (nibbleCoordMeasure H L ℓ D θ (Sum.inl e)).real
      {z : NibbleVal H L | nibbleDecodeColor z ≠ some δ ∧ nibbleDecodeColor z ≠ some γ} =
      1 - 2 * (θ / (ℓ : ℝ)) := by
  let S₁ : Set (NibbleVal H L) := {z | nibbleDecodeColor z = some δ}
  let S₂ : Set (NibbleVal H L) := {z | nibbleDecodeColor z = some γ}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne (Option.some.inj (hz₁.symm.trans hz₂))
  have hcompl : {z : NibbleVal H L |
      nibbleDecodeColor z ≠ some δ ∧ nibbleDecodeColor z ≠ some γ} = (S₁ ∪ S₂)ᶜ := by
    ext z
    simp [S₁, S₂]
  have hm₁ : MeasurableSet S₁ := (Set.to_countable _).measurableSet
  have hm₂ : MeasurableSet S₂ := (Set.to_countable _).measurableSet
  dsimp only [nibbleCoordMeasure]
  rw [hcompl, probReal_compl_eq_one_sub (hm₁.union hm₂), measureReal_union hdisj hm₂,
    nibbleChoicePMF_real_some hℓ hθ0 hθ1 hLe hδ,
    nibbleChoicePMF_real_some hℓ hθ0 hθ1 hLe hγ]
  ring

/-- Marginal probability at `Sum.inr (Sum.inl p)` that the retention coin equals `nibbleValTrue`.
-/
theorem nibbleCoordMeasure_real_ret_true [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (p : ↥H.edges × ↥(nibblePalette H L)) :
    (nibbleCoordMeasure H L ℓ D θ (Sum.inr (Sum.inl p))).real
      ({nibbleValTrue} : Set (NibbleVal H L)) =
      (1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L p.1.val p.2.val)) := by
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hdiv0 : 0 ≤ θ / (ℓ : ℝ) := div_nonneg hθ0 (by linarith)
  have hdiv1 : θ / (ℓ : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (hθ1.trans hℓ1)
  exact nibbleCoinPMF_real_true #(nibblePalette H L)
    (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith) (by linarith))

end ProductSpaceAndBiases

/-! ### 2. Wasteful Coloring Events, Uncolored Subhypergraph, and Gluing -/

section EventsAndGluing

variable {k : ℕ} {V : Type*}

/-- Tentative color chosen by hyperedge `e` in configuration `ω` (`none` if `e ∉ H.edges` or `e`
abstains). -/
noncomputable def tentativeChoice [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} (ω : NibbleConfig H L) (e : Finset V) : Option ℕ :=
  if he : e ∈ H.edges then nibbleDecodeColor (ω (Sum.inl ⟨e, he⟩)) else none

/-- Definitional unfolding of `TauCeti.UniformHypergraph.tentativeChoice`. -/
lemma tentativeChoice_def [DecidableEq V] {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (ω : NibbleConfig H L) (e : Finset V) :
    tentativeChoice ω e =
      if he : e ∈ H.edges then nibbleDecodeColor (ω (Sum.inl ⟨e, he⟩)) else none :=
  rfl

/-- Evaluation of `tentativeChoice ω e` when `e ∈ H.edges`. -/
@[simp, grind =]
theorem tentativeChoice_of_mem [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} (ω : NibbleConfig H L) {e : Finset V} (he : e ∈ H.edges) :
    tentativeChoice ω e = nibbleDecodeColor (ω (Sum.inl ⟨e, he⟩)) := by
  simp [tentativeChoice, he]

/-- Evaluation of `tentativeChoice ω e` when `e ∉ H.edges`. -/
@[simp]
theorem tentativeChoice_of_notMem [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} (ω : NibbleConfig H L) {e : Finset V} (he : e ∉ H.edges) :
    tentativeChoice ω e = none := by
  simp [tentativeChoice, he]

/-- Retention equalizing coin of `(e, γ)` in configuration `ω`. -/
def retCoin [DecidableEq V] {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (ω : NibbleConfig H L) (e : Finset V) (γ : ℕ) : Bool :=
  if h : e ∈ H.edges ∧ γ ∈ nibblePalette H L then
    decide (ω (Sum.inr (Sum.inl (⟨e, h.1⟩, ⟨γ, h.2⟩))) = nibbleValTrue)
  else false

/-- Definitional unfolding of `TauCeti.UniformHypergraph.retCoin`. -/
lemma retCoin_def [DecidableEq V] {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (ω : NibbleConfig H L) (e : Finset V) (γ : ℕ) :
    retCoin ω e γ =
      if h : e ∈ H.edges ∧ γ ∈ nibblePalette H L then
        decide (ω (Sum.inr (Sum.inl (⟨e, h.1⟩, ⟨γ, h.2⟩))) = nibbleValTrue)
      else false :=
  rfl

/-- Evaluation of `retCoin ω e γ` when `e ∈ H.edges` and `γ ∈ nibblePalette H L`. -/
@[simp, grind =]
theorem retCoin_of_mem [DecidableEq V] {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (ω : NibbleConfig H L) {e : Finset V} {γ : ℕ} (he : e ∈ H.edges)
    (hγ : γ ∈ nibblePalette H L) :
    retCoin ω e γ = decide (ω (Sum.inr (Sum.inl (⟨e, he⟩, ⟨γ, hγ⟩))) = nibbleValTrue) := by
  simp [retCoin, he, hγ]

/-- Vertex-color phantom equalizing coin of `(v, γ)` in configuration `ω`. -/
def phantomCoin {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (ω : NibbleConfig H L) (v : V) (γ : ℕ) : Bool :=
  if h : γ ∈ nibblePalette H L then
    decide (ω (Sum.inr (Sum.inr (v, ⟨γ, h⟩))) = nibbleValTrue)
  else false

/-- Definitional unfolding of `TauCeti.UniformHypergraph.phantomCoin`. -/
lemma phantomCoin_def {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (ω : NibbleConfig H L) (v : V) (γ : ℕ) :
    phantomCoin ω v γ =
      if h : γ ∈ nibblePalette H L then
        decide (ω (Sum.inr (Sum.inr (v, ⟨γ, h⟩))) = nibbleValTrue)
      else false :=
  rfl

/-- Evaluation of `phantomCoin ω v γ` when `γ ∈ nibblePalette H L`. -/
@[simp, grind =]
theorem phantomCoin_of_mem {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (ω : NibbleConfig H L) (v : V) {γ : ℕ} (hγ : γ ∈ nibblePalette H L) :
    phantomCoin ω v γ = decide (ω (Sum.inr (Sum.inr (v, ⟨γ, hγ⟩))) = nibbleValTrue) := by
  simp [phantomCoin, hγ]

/-- Hyperedge `e` officially retains color `γ` in configuration `ω` if `e ∈ H.edges`, `γ ∈ L e`,
`tentativeChoice ω e = some γ`, `retCoin ω e γ = true`, and no conflicting neighbor `g ∈
H.colorConflictNeighbors L e γ` has `tentativeChoice ω g = some γ`. -/
def edgeRetains [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (e : Finset V) (γ : ℕ) : Prop :=
  e ∈ H.edges ∧ γ ∈ L e ∧ tentativeChoice ω e = some γ ∧ retCoin ω e γ = true ∧
    ∀ g ∈ H.colorConflictNeighbors L e γ, tentativeChoice ω g ≠ some γ

/-- Definitional unfolding of `TauCeti.UniformHypergraph.edgeRetains`. -/
lemma edgeRetains_def [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (e : Finset V) (γ : ℕ) :
    edgeRetains H L ω e γ ↔
      e ∈ H.edges ∧ γ ∈ L e ∧ tentativeChoice ω e = some γ ∧ retCoin ω e γ = true ∧
        ∀ g ∈ H.colorConflictNeighbors L e γ, tentativeChoice ω g ≠ some γ :=
  Iff.rfl

/-- Hyperedge `e` is officially colored in configuration `ω` if it retains some color `γ ∈ L e`.
-/
def edgeOfficiallyColored [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (e : Finset V) : Prop :=
  ∃ γ ∈ L e, edgeRetains H L ω e γ

/-- Definitional unfolding of `TauCeti.UniformHypergraph.edgeOfficiallyColored`. -/
lemma edgeOfficiallyColored_def [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (e : Finset V) :
    edgeOfficiallyColored H L ω e ↔ ∃ γ ∈ L e, edgeRetains H L ω e γ :=
  Iff.rfl

/-- Vertex `v` witnesses a retained color `γ` if some `g ∈ H.colorIncEdges L v γ` retains `γ`. -/
def vertexRetains [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (v : V) (γ : ℕ) : Prop :=
  ∃ g ∈ H.colorIncEdges L v γ, edgeRetains H L ω g γ

/-- Definitional unfolding of `TauCeti.UniformHypergraph.vertexRetains`. -/
lemma vertexRetains_def [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (v : V) (γ : ℕ) :
    vertexRetains H L ω v γ ↔ ∃ g ∈ H.colorIncEdges L v γ, edgeRetains H L ω g γ :=
  Iff.rfl

/-- Color `γ` is forbidden at vertex `v` in `ω` if either `vertexRetains H L ω v γ` holds or the
phantom coin `phantomCoin ω v γ` is `true`. -/
def vertexForbid [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (v : V) (γ : ℕ) : Prop :=
  vertexRetains H L ω v γ ∨ phantomCoin ω v γ = true

/-- Definitional unfolding of `TauCeti.UniformHypergraph.vertexForbid`. -/
lemma vertexForbid_def [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (v : V) (γ : ℕ) :
    vertexForbid H L ω v γ ↔ vertexRetains H L ω v γ ∨ phantomCoin ω v γ = true :=
  Iff.rfl

/-- An edge `e` can officially retain at most one color `γ` in any configuration `ω`. -/
theorem edgeRetains_unique_color [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ω : NibbleConfig H L} {e : Finset V} {γ₁ γ₂ : ℕ}
    (h₁ : edgeRetains H L ω e γ₁) (h₂ : edgeRetains H L ω e γ₂) : γ₁ = γ₂ :=
  Option.some.inj (h₁.2.2.1.symm.trans h₂.2.2.1)

/-- Distinct intersecting hyperedges `e₁ ≠ e₂` (`¬ Disjoint e₁ e₂`) cannot both retain the same
color `γ`. -/
theorem not_edgeRetains_of_not_disjoint [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ω : NibbleConfig H L} {e₁ e₂ : Finset V} {γ : ℕ}
    (hne : e₁ ≠ e₂) (hnd : ¬ Disjoint e₁ e₂) (h₁ : edgeRetains H L ω e₁ γ) :
    ¬ edgeRetains H L ω e₂ γ := by
  intro h₂
  have he₂_nbr : e₂ ∈ H.colorConflictNeighbors L e₁ γ :=
    mem_colorConflictNeighbors_iff.mpr ⟨h₂.1, hne.symm, hnd, h₂.2.1⟩
  exact h₁.2.2.2.2 e₂ he₂_nbr h₂.2.2.1

/-- Surviving uncolored subhypergraph after one wasteful coloring step in configuration `ω`. -/
noncomputable def uncoloredHypergraph [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) : UniformHypergraph k V where
  edges := @Finset.filter (Finset V) (fun e ↦ ¬ edgeOfficiallyColored H L ω e)
    (Classical.decPred _) H.edges
  edge_card e he :=
    H.edge_card e (@Finset.mem_filter (Finset V) _ (Classical.decPred _) H.edges e |>.mp he).1

/-- Membership in `(uncoloredHypergraph H L ω).edges`. -/
@[simp, grind =]
theorem mem_uncoloredHypergraph_edges_iff [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ω : NibbleConfig H L} {e : Finset V} :
    e ∈ (uncoloredHypergraph H L ω).edges ↔ e ∈ H.edges ∧ ¬ edgeOfficiallyColored H L ω e := by
  change e ∈ @Finset.filter (Finset V) _ (Classical.decPred _) H.edges ↔ _
  rw [@Finset.mem_filter (Finset V) _ (Classical.decPred _)]

/-- `(uncoloredHypergraph H L ω).edges` is always a subset of `H.edges`. -/
theorem uncoloredHypergraph_edges_subset [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) :
    (uncoloredHypergraph H L ω).edges ⊆ H.edges := fun _ he ↦
  (mem_uncoloredHypergraph_edges_iff.mp he).1

/-- On the empty hypergraph `empty k V`, `uncoloredHypergraph` is `empty k V`. -/
@[simp]
theorem uncoloredHypergraph_empty [DecidableEq V] (L : Finset V → Finset ℕ)
    (ω : NibbleConfig (empty k V) L) :
    uncoloredHypergraph (empty k V) L ω = empty k V := by
  ext e
  simp

/-- Surviving color list `{γ ∈ L e | ∀ u ∈ e, ¬ vertexForbid H L ω u γ}` on hyperedge `e`. -/
noncomputable def survivingList [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (e : Finset V) : Finset ℕ :=
  @Finset.filter ℕ (fun γ ↦ ∀ u ∈ e, ¬ vertexForbid H L ω u γ) (Classical.decPred _) (L e)

/-- Membership in `survivingList H L ω e`. -/
@[simp, grind =]
theorem mem_survivingList_iff [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ω : NibbleConfig H L} {e : Finset V} {γ : ℕ} :
    γ ∈ survivingList H L ω e ↔ γ ∈ L e ∧ ∀ u ∈ e, ¬ vertexForbid H L ω u γ := by
  change γ ∈ @Finset.filter ℕ _ (Classical.decPred _) (L e) ↔ _
  rw [@Finset.mem_filter ℕ _ (Classical.decPred _)]

/-- Every surviving color list `survivingList H L ω e` is a subset of `L e`. -/
theorem survivingList_subset [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (e : Finset V) :
    survivingList H L ω e ⊆ L e := fun _ hγ ↦
  (mem_survivingList_iff.mp hγ).1

/-- Punctured surviving color-vertex count `Z_{v, γ}(ω) = #{f ∈ H.colorIncEdges L v γ |
¬ edgeOfficiallyColored H L ω f ∧ ∀ w ∈ f.erase v, ¬ vertexForbid H L ω w γ}`. -/
noncomputable def puncturedSurvivingDegree [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (v : V) (γ : ℕ) : ℕ :=
  @Finset.card (Finset V)
    (@Finset.filter (Finset V)
      (fun f ↦ ¬ edgeOfficiallyColored H L ω f ∧ ∀ w ∈ f.erase v, ¬ vertexForbid H L ω w γ)
      (Classical.decPred _) (H.colorIncEdges L v γ))

/-- Definitional unfolding of `TauCeti.UniformHypergraph.puncturedSurvivingDegree`. -/
lemma puncturedSurvivingDegree_def [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (v : V) (γ : ℕ) :
    puncturedSurvivingDegree H L ω v γ =
      @Finset.card (Finset V)
        (@Finset.filter (Finset V)
          (fun f ↦ ¬ edgeOfficiallyColored H L ω f ∧ ∀ w ∈ f.erase v, ¬ vertexForbid H L ω w γ)
          (Classical.decPred _) (H.colorIncEdges L v γ)) :=
  rfl

/-- Deterministic upper bound: the surviving color-vertex degree
`(uncoloredHypergraph H L ω).colorDegree (survivingList H L ω) v γ` never exceeds
`puncturedSurvivingDegree H L ω v γ`. -/
theorem colorDegree_uncolored_survivingList_le [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (v : V) (γ : ℕ) :
    (uncoloredHypergraph H L ω).colorDegree (survivingList H L ω) v γ ≤
      puncturedSurvivingDegree H L ω v γ := by
  rw [colorDegree_def, puncturedSurvivingDegree]
  refine Finset.card_le_card fun f hf ↦ ?_
  rcases mem_colorIncEdges_iff.mp hf with ⟨hf_unc, hvf, hγ_surv⟩
  rcases mem_uncoloredHypergraph_edges_iff.mp hf_unc with ⟨hfH, hn_col⟩
  rcases mem_survivingList_iff.mp hγ_surv with ⟨hγL, hall_u⟩
  rw [@Finset.mem_filter (Finset V) _ (Classical.decPred _)]
  exact ⟨mem_colorIncEdges_iff.mpr ⟨hfH, hvf, hγL⟩, hn_col,
    fun w hw ↦ hall_u w (mem_erase.mp hw).2⟩

/-- **Partial-Coloring Gluing Lemma**: any proper `(survivingList H L ω)`-list edge coloring on
`uncoloredHypergraph H L ω` combines with the retained colors on `H.edges \ (uncoloredHypergraph H
L ω).edges` to form a proper `L`-list edge coloring of `H`. -/
theorem exists_isListEdgeColoring_of_uncolored [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ω : NibbleConfig H L} {c_rem : Finset V → ℕ}
    (hc_rem : (uncoloredHypergraph H L ω).IsListEdgeColoring (survivingList H L ω) c_rem) :
    ∃ c : Finset V → ℕ, H.IsListEdgeColoring L c := by
  classical
  let c : Finset V → ℕ := fun e ↦
    if h : edgeOfficiallyColored H L ω e then h.choose else c_rem e
  refine ⟨c, ?_, ?_⟩
  · intro e he
    by_cases h : edgeOfficiallyColored H L ω e
    · simp only [c, dite_eq_left h]
      exact h.choose_spec.1
    · simp only [c, dite_eq_right h]
      have he_unc : e ∈ (uncoloredHypergraph H L ω).edges :=
        mem_uncoloredHypergraph_edges_iff.mpr ⟨he, h⟩
      exact (mem_survivingList_iff.mp (hc_rem.1 e he_unc)).1
  · intro e₁ he₁ e₂ he₂ hne hnd hEq
    by_cases h₁ : edgeOfficiallyColored H L ω e₁
    · by_cases h₂ : edgeOfficiallyColored H L ω e₂
      · simp only [c, dite_eq_left h₁, dite_eq_left h₂] at hEq
        have hret₂ : edgeRetains H L ω e₂ h₁.choose := hEq ▸ h₂.choose_spec.2
        exact not_edgeRetains_of_not_disjoint hne hnd h₁.choose_spec.2 hret₂
      · simp only [c, dite_eq_left h₁, dite_eq_right h₂] at hEq
        obtain ⟨u, hue₁, hue₂⟩ := not_disjoint_iff.mp hnd
        have he₂_unc : e₂ ∈ (uncoloredHypergraph H L ω).edges :=
          mem_uncoloredHypergraph_edges_iff.mpr ⟨he₂, h₂⟩
        have hsurv₂ := mem_survivingList_iff.mp (hc_rem.1 e₂ he₂_unc)
        have hforb_u : vertexForbid H L ω u h₁.choose :=
          Or.inl ⟨e₁, mem_colorIncEdges_iff.mpr ⟨he₁, hue₁, h₁.choose_spec.1⟩,
            h₁.choose_spec.2⟩
        exact hsurv₂.2 u hue₂ (hEq ▸ hforb_u)
    · by_cases h₂ : edgeOfficiallyColored H L ω e₂
      · simp only [c, dite_eq_right h₁, dite_eq_left h₂] at hEq
        obtain ⟨u, hue₁, hue₂⟩ := not_disjoint_iff.mp hnd
        have he₁_unc : e₁ ∈ (uncoloredHypergraph H L ω).edges :=
          mem_uncoloredHypergraph_edges_iff.mpr ⟨he₁, h₁⟩
        have hsurv₁ := mem_survivingList_iff.mp (hc_rem.1 e₁ he₁_unc)
        have hforb_u : vertexForbid H L ω u h₂.choose :=
          Or.inl ⟨e₂, mem_colorIncEdges_iff.mpr ⟨he₂, hue₂, h₂.choose_spec.1⟩,
            h₂.choose_spec.2⟩
        exact hsurv₁.2 u hue₁ (hEq.symm ▸ hforb_u)
      · simp only [c, dite_eq_right h₁, dite_eq_right h₂] at hEq
        have he₁_unc : e₁ ∈ (uncoloredHypergraph H L ω).edges :=
          mem_uncoloredHypergraph_edges_iff.mpr ⟨he₁, h₁⟩
        have he₂_unc : e₂ ∈ (uncoloredHypergraph H L ω).edges :=
          mem_uncoloredHypergraph_edges_iff.mpr ⟨he₂, h₂⟩
        exact hc_rem.2 he₁_unc he₂_unc hne hnd hEq

end EventsAndGluing

/-! ### 3. Exact Equalized Marginal Probabilities -/

section EqualizedMarginals

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Exact equalized single-color retention probability: for every `e ∈ H.edges` and `γ ∈ L e`,
`(nibbleMeasure H L ℓ D θ).real {ω | edgeRetains H L ω e γ} = nibbleRetentionProb k ℓ D θ`. -/
theorem measureReal_edgeRetains [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hL : ∀ f ∈ H.edges, #(L f) = ℓ)
    (hD : ∀ v : V, ∀ δ : ℕ, H.colorDegree L v δ ≤ D)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {e : Finset V} {γ : ℕ} (he : e ∈ H.edges) (hγ : γ ∈ L e) :
    (nibbleMeasure H L ℓ D θ).real {ω | edgeRetains H L ω e γ} =
      nibbleRetentionProb k ℓ D θ := by
  have hγP : γ ∈ nibblePalette H L := subset_nibblePalette_of_mem he hγ
  let c_self : NibbleCoord H L := Sum.inl ⟨e, he⟩
  let c_ret : NibbleCoord H L := Sum.inr (Sum.inl (⟨e, he⟩, ⟨γ, hγP⟩))
  let N_sub : Finset ↥H.edges :=
    H.edges.attach.filter fun g ↦ g.val ∈ H.colorConflictNeighbors L e γ
  let N_coords : Finset (NibbleCoord H L) :=
    N_sub.map ⟨Sum.inl, Sum.inl_injective⟩
  have hself_not_N : c_self ∉ N_coords := by
    simp [c_self, N_coords, N_sub]
  have hret_not_insert : c_ret ∉ insert c_self N_coords := by
    simp [c_ret, c_self, N_coords]
  let T : Finset (NibbleCoord H L) := insert c_ret (insert c_self N_coords)
  let s : NibbleCoord H L → Set (NibbleVal H L) := fun c ↦
    if c = c_ret then {nibbleValTrue}
    else if c = c_self then {z | nibbleDecodeColor z = some γ}
    else {z | nibbleDecodeColor z ≠ some γ}
  have hevent_eq : {ω : NibbleConfig H L | edgeRetains H L ω e γ} =
      {ω | ∀ c ∈ T, ω c ∈ s c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, edgeRetains_def, he, hγ, true_and]
    constructor
    · rintro ⟨htent, hret_c, hnbrs⟩ c hcT
      rcases mem_insert.mp hcT with rfl | hc'
      · simp only [s, ↓reduceIte, Set.mem_singleton_iff]
        simpa [c_ret, retCoin_of_mem ω he hγP] using hret_c
      · rcases mem_insert.mp hc' with rfl | hcN
        · have hne : c_self ≠ c_ret := by simp [c_self, c_ret]
          rw [show s c_self = {z | nibbleDecodeColor z = some γ} by
            dsimp only [s]
            rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]]
          simpa [c_self, tentativeChoice_of_mem ω he] using htent
        · rcases mem_map.mp hcN with ⟨⟨g, hgH⟩, hg_sub, rfl⟩
          have hgN : g ∈ H.colorConflictNeighbors L e γ := (mem_filter.mp hg_sub).2
          have hne_r : (Sum.inl ⟨g, hgH⟩ : NibbleCoord H L) ≠ c_ret := by simp [c_ret]
          have hne_s : (Sum.inl ⟨g, hgH⟩ : NibbleCoord H L) ≠ c_self := by
            intro hEq
            exact (mem_colorConflictNeighbors_iff.mp hgN).2.1
              (congrArg Subtype.val (Sum.inl.inj hEq))
          dsimp only [Function.Embedding.coeFn_mk]
          rw [show s (Sum.inl ⟨g, hgH⟩) = {z | nibbleDecodeColor z ≠ some γ} by
            dsimp only [s]
            rw [ite_eq_right_iff.mpr fun h ↦ (hne_r h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hne_s h).elim]]
          simpa [tentativeChoice_of_mem ω hgH] using hnbrs g hgN
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · have hne : c_self ≠ c_ret := by simp [c_self, c_ret]
        have hs_self := hall c_self (mem_insert_of_mem (mem_insert_self _ _))
        rw [show s c_self = {z | nibbleDecodeColor z = some γ} by
          dsimp only [s]
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]] at hs_self
        simpa [c_self, tentativeChoice_of_mem ω he] using hs_self
      · have hs_ret := hall c_ret (mem_insert_self _ _)
        rw [show s c_ret = {nibbleValTrue} by simp [s]] at hs_ret
        simpa [c_ret, retCoin_of_mem ω he hγP] using hs_ret
      · intro g hgN
        have hgH : g ∈ H.edges := (mem_colorConflictNeighbors_iff.mp hgN).1
        have hmemT : (Sum.inl ⟨g, hgH⟩ : NibbleCoord H L) ∈ T :=
          mem_insert_of_mem (mem_insert_of_mem (mem_map.mpr ⟨⟨g, hgH⟩,
            mem_filter.mpr ⟨mem_attach _ _, hgN⟩, rfl⟩))
        have hne_r : (Sum.inl ⟨g, hgH⟩ : NibbleCoord H L) ≠ c_ret := by simp [c_ret]
        have hne_s : (Sum.inl ⟨g, hgH⟩ : NibbleCoord H L) ≠ c_self := by
          intro hEq
          exact (mem_colorConflictNeighbors_iff.mp hgN).2.1
            (congrArg Subtype.val (Sum.inl.inj hEq))
        have hsg := hall (Sum.inl ⟨g, hgH⟩) hmemT
        rw [show s (Sum.inl ⟨g, hgH⟩) = {z | nibbleDecodeColor z ≠ some γ} by
          dsimp only [s]
          rw [ite_eq_right_iff.mpr fun h ↦ (hne_r h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hne_s h).elim]] at hsg
        simpa [tentativeChoice_of_mem ω hgH] using hsg
  rw [nibbleMeasure_def, hevent_eq,
    measureReal_pi_biInter_eval (nibbleCoordMeasure H L ℓ D θ) T s
      (fun _ _ ↦ (Set.to_countable _).measurableSet),
    Finset.prod_insert hret_not_insert, Finset.prod_insert hself_not_N]
  have hp_ret_c : (nibbleCoordMeasure H L ℓ D θ c_ret).real (s c_ret) =
      (1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L e γ)) := by
    rw [show s c_ret = {nibbleValTrue} by simp [s]]
    exact nibbleCoordMeasure_real_ret_true hℓ hθ0 hθ1 (⟨e, he⟩, ⟨γ, hγP⟩)
  have hp_self : (nibbleCoordMeasure H L ℓ D θ c_self).real (s c_self) = θ / (ℓ : ℝ) := by
    have hne : c_self ≠ c_ret := by simp [c_self, c_ret]
    rw [show s c_self = {z | nibbleDecodeColor z = some γ} by
      dsimp only [s]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]]
    exact nibbleCoordMeasure_real_choice_some hℓ hθ0 hθ1 (hL e he) hγ
  have hp_nbrs : ∏ c ∈ N_coords, (nibbleCoordMeasure H L ℓ D θ c).real (s c) =
      (1 - θ / (ℓ : ℝ)) ^ #(H.colorConflictNeighbors L e γ) := by
    have heq_each : ∀ c ∈ N_coords,
        (nibbleCoordMeasure H L ℓ D θ c).real (s c) = 1 - θ / (ℓ : ℝ) := by
      intro c hc
      rcases mem_map.mp hc with ⟨⟨g, hgH⟩, hg_sub, rfl⟩
      have hgN : g ∈ H.colorConflictNeighbors L e γ := (mem_filter.mp hg_sub).2
      have hne_r : (Sum.inl ⟨g, hgH⟩ : NibbleCoord H L) ≠ c_ret := by simp [c_ret]
      have hne_s : (Sum.inl ⟨g, hgH⟩ : NibbleCoord H L) ≠ c_self := by
        intro hEq
        exact (mem_colorConflictNeighbors_iff.mp hgN).2.1
          (congrArg Subtype.val (Sum.inl.inj hEq))
      dsimp only [Function.Embedding.coeFn_mk]
      rw [show s (Sum.inl ⟨g, hgH⟩) = {z | nibbleDecodeColor z ≠ some γ} by
        dsimp only [s]
        rw [ite_eq_right_iff.mpr fun h ↦ (hne_r h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hne_s h).elim]]
      exact nibbleCoordMeasure_real_choice_ne hℓ hθ0 hθ1 (hL g hgH)
        (mem_colorConflictNeighbors_iff.mp hgN).2.2.2
    rw [Finset.prod_congr rfl heq_each, Finset.prod_const]
    dsimp only [N_coords]
    rw [card_map]
    have hcard_N : #N_sub = #(H.colorConflictNeighbors L e γ) := by
      refine card_bij (fun g _ ↦ g.val) ?_ ?_ ?_
      · intro g hg
        exact (mem_filter.mp hg).2
      · intro g₁ _ g₂ _ hEq
        exact Subtype.ext hEq
      · intro g hg
        exact ⟨⟨g, (mem_colorConflictNeighbors_iff.mp hg).1⟩,
          mem_filter.mpr ⟨mem_attach _ _, hg⟩, rfl⟩
    rw [hcard_N]
  have hN_le : #(H.colorConflictNeighbors L e γ) ≤ k * D :=
    card_colorConflictNeighbors_le he fun v _ ↦ hD v γ
  rw [hp_ret_c, hp_self, hp_nbrs, nibbleRetentionProb_def]
  calc (1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L e γ)) *
        (θ / (ℓ : ℝ) * (1 - θ / (ℓ : ℝ)) ^ #(H.colorConflictNeighbors L e γ))
      = (θ / (ℓ : ℝ)) * ((1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L e γ)) *
          (1 - θ / (ℓ : ℝ)) ^ #(H.colorConflictNeighbors L e γ)) := by ring
    _ = (θ / (ℓ : ℝ)) * (1 - θ / (ℓ : ℝ)) ^ (k * D) := by
          rw [← pow_add, Nat.sub_add_cancel hN_le]

/-- Exact equalized hyperedge coloring probability: for every `e ∈ H.edges`,
`(nibbleMeasure H L ℓ D θ).real {ω | edgeOfficiallyColored H L ω e} = nibbleColoredProb k ℓ D θ`.
-/
theorem measureReal_edgeOfficiallyColored [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hL : ∀ f ∈ H.edges, #(L f) = ℓ)
    (hD : ∀ v : V, ∀ δ : ℕ, H.colorDegree L v δ ≤ D)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {e : Finset V} (he : e ∈ H.edges) :
    (nibbleMeasure H L ℓ D θ).real {ω | edgeOfficiallyColored H L ω e} =
      nibbleColoredProb k ℓ D θ := by
  have hunion : {ω : NibbleConfig H L | edgeOfficiallyColored H L ω e} =
      ⋃ γ ∈ L e, {ω | edgeRetains H L ω e γ} := by
    ext ω
    simp [edgeOfficiallyColored_def]
  have hpd : ((L e : Set ℕ)).PairwiseDisjoint
      (fun γ ↦ ({ω : NibbleConfig H L | edgeRetains H L ω e γ} : Set (NibbleConfig H L))) := by
    intro γ₁ _ γ₂ _ hne
    change Disjoint {ω : NibbleConfig H L | edgeRetains H L ω e γ₁}
      {ω : NibbleConfig H L | edgeRetains H L ω e γ₂}
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (edgeRetains_unique_color h₁ h₂)
  rw [hunion, measureReal_biUnion_finset hpd (fun _ _ ↦ (Set.to_countable _).measurableSet)]
  have heach : ∀ γ ∈ L e,
      (nibbleMeasure H L ℓ D θ).real {ω | edgeRetains H L ω e γ} =
        nibbleRetentionProb k ℓ D θ :=
    fun γ hγ ↦ measureReal_edgeRetains hℓ hL hD hθ0 hθ1 he hγ
  rw [Finset.sum_congr rfl heach, Finset.sum_const, hL e he, nsmul_eq_mul, nibbleColoredProb_def]

/-- Exact vertex-retention probability: for every `v : V` and `γ : ℕ`,
`(nibbleMeasure H L ℓ D θ).real {ω | vertexRetains H L ω v γ} =
H.colorDegree L v γ * nibbleRetentionProb k ℓ D θ`. -/
theorem measureReal_vertexRetains [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hL : ∀ f ∈ H.edges, #(L f) = ℓ)
    (hD : ∀ u : V, ∀ δ : ℕ, H.colorDegree L u δ ≤ D)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (v : V) (γ : ℕ) :
    (nibbleMeasure H L ℓ D θ).real {ω | vertexRetains H L ω v γ} =
      (H.colorDegree L v γ : ℝ) * nibbleRetentionProb k ℓ D θ := by
  have hunion : {ω : NibbleConfig H L | vertexRetains H L ω v γ} =
      ⋃ g ∈ H.colorIncEdges L v γ, {ω | edgeRetains H L ω g γ} := by
    ext ω
    simp [vertexRetains_def]
  have hpd : ((H.colorIncEdges L v γ : Set (Finset V))).PairwiseDisjoint
      (fun g ↦ ({ω : NibbleConfig H L | edgeRetains H L ω g γ} : Set (NibbleConfig H L))) := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint {ω : NibbleConfig H L | edgeRetains H L ω g₁ γ}
      {ω : NibbleConfig H L | edgeRetains H L ω g₂ γ}
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    have hv₁ : v ∈ g₁ := (mem_colorIncEdges_iff.mp (mem_coe.mp hg₁)).2.1
    have hv₂ : v ∈ g₂ := (mem_colorIncEdges_iff.mp (mem_coe.mp hg₂)).2.1
    exact not_edgeRetains_of_not_disjoint hne (not_disjoint_iff.mpr ⟨v, hv₁, hv₂⟩) h₁ h₂
  rw [hunion, measureReal_biUnion_finset hpd (fun _ _ ↦ (Set.to_countable _).measurableSet)]
  have heach : ∀ g ∈ H.colorIncEdges L v γ,
      (nibbleMeasure H L ℓ D θ).real {ω | edgeRetains H L ω g γ} =
        nibbleRetentionProb k ℓ D θ := by
    intro g hg
    rcases mem_colorIncEdges_iff.mp hg with ⟨hgH, _, hγL⟩
    exact measureReal_edgeRetains hℓ hL hD hθ0 hθ1 hgH hγL
  rw [Finset.sum_congr rfl heach, Finset.sum_const, ← colorDegree_def, nsmul_eq_mul]

/-- Indicator of non-phantom coordinates (`Sum.inl _` and `Sum.inr (Sum.inl _)`). -/
def isNonPhantomCoord {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} :
    NibbleCoord H L → Bool
  | Sum.inl _ => true
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr _) => false

/-- Marginal probability that `phantomCoin ω v γ = false` (`γ ∈ nibblePalette H L`). -/
theorem nibbleCoordMeasure_real_phantom_false {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ)
    (hD : ∀ u : V, ∀ δ : ℕ, H.colorDegree L u δ ≤ D) (hDℓ : D ≤ ℓ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (v : V) (γ : ↥(nibblePalette H L)) :
    (nibbleCoordMeasure H L ℓ D θ (Sum.inr (Sum.inr (v, γ)))).real
      {z : NibbleVal H L | z ≠ nibbleValTrue} =
      1 - (nibbleForbidProb k ℓ D θ -
        (H.colorDegree L v γ.val : ℝ) * nibbleRetentionProb k ℓ D θ) /
        (1 - (H.colorDegree L v γ.val : ℝ) * nibbleRetentionProb k ℓ D θ) := by
  have hprob_bds := nibbleProb_bounds (k := k) hℓ hDℓ hθ0 hθ1.le
  set r : ℝ := (H.colorDegree L v γ.val : ℝ) * nibbleRetentionProb k ℓ D θ
  have hr_le : r ≤ nibbleForbidProb k ℓ D θ := by
    rw [nibbleForbidProb_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD v γ.val) hprob_bds.1
  have hr_lt1 : r < 1 := by
    linarith [hr_le, hprob_bds.2.2.2.1, hprob_bds.2.2.2.2, hθ1]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hph_prob0 : 0 ≤ (nibbleForbidProb k ℓ D θ - r) / (1 - r) :=
    div_nonneg (sub_nonneg.mpr hr_le) h1r_pos.le
  have hph_prob1 : (nibbleForbidProb k ℓ D θ - r) / (1 - r) ≤ 1 := by
    rw [div_le_one h1r_pos]
    linarith [hprob_bds.2.2.2.1, hprob_bds.2.2.2.2, hθ1.le]
  exact nibbleCoinPMF_real_ne_true #(nibblePalette H L) hph_prob0 hph_prob1

/-- Exact equalized non-forbidden probability at `(v, γ)` (`γ ∈ nibblePalette H L`):
`(nibbleMeasure H L ℓ D θ).real {ω | ¬ vertexForbid H L ω v γ} = 1 - nibbleForbidProb k ℓ D θ`. -/
theorem measureReal_not_vertexForbid [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hL : ∀ f ∈ H.edges, #(L f) = ℓ)
    (hD : ∀ u : V, ∀ δ : ℕ, H.colorDegree L u δ ≤ D) (hDℓ : D ≤ ℓ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (v : V) {γ : ℕ} (hγ : γ ∈ nibblePalette H L) :
    (nibbleMeasure H L ℓ D θ).real {ω | ¬ vertexForbid H L ω v γ} =
      1 - nibbleForbidProb k ℓ D θ := by
  let P := nibbleMeasure H L ℓ D θ
  let c_ph : NibbleCoord H L := Sum.inr (Sum.inr (v, ⟨γ, hγ⟩))
  let S_ret : Finset (NibbleCoord H L) := univ.filter fun c ↦ isNonPhantomCoord c = true
  have hph_notMem : c_ph ∉ S_ret := by
    dsimp only [c_ph, S_ret]
    rw [mem_filter]
    rintro ⟨_, h⟩
    exact Bool.false_ne_true h
  have hdisj : Disjoint (S_ret : Set (NibbleCoord H L)) ({c_ph} : Set (NibbleCoord H L)) :=
    Set.disjoint_singleton_right.mpr hph_notMem
  let A_ret : Set (NibbleConfig H L) := {ω | ¬ vertexRetains H L ω v γ}
  let A_ph : Set (NibbleConfig H L) := {ω | phantomCoin ω v γ = false}
  have heq : {ω : NibbleConfig H L | ¬ vertexForbid H L ω v γ} = A_ret ∩ A_ph := by
    ext ω
    simp [vertexForbid_def, A_ret, A_ph]
  have hi : iIndepFun (fun c (ω : NibbleConfig H L) ↦ ω c) P := by
    dsimp only [P]
    rw [nibbleMeasure_def, ← Measure.infinitePi_eq_pi]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hA_ret_supp : MeasurableSet[TauCeti.Probability.blockSigma
      (fun c (ω : NibbleConfig H L) ↦ ω c) (S_ret : Set (NibbleCoord H L))] A_ret := by
    refine measurableSet_blockSigma_of_eq_on_finset fun ω₁ ω₂ hEq ↦ ?_
    have htent_eq : ∀ f : Finset V, tentativeChoice ω₁ f = tentativeChoice ω₂ f := by
      intro f
      by_cases hf : f ∈ H.edges
      · have hc : (Sum.inl ⟨f, hf⟩ : NibbleCoord H L) ∈ S_ret :=
          mem_filter.mpr ⟨mem_univ _, rfl⟩
        simp [tentativeChoice_of_mem _ hf, hEq _ hc]
      · simp [tentativeChoice_of_notMem _ hf]
    have hret_eq : ∀ (f : Finset V) (δ : ℕ), retCoin ω₁ f δ = retCoin ω₂ f δ := by
      intro f δ
      by_cases hf : f ∈ H.edges ∧ δ ∈ nibblePalette H L
      · have hc : (Sum.inr (Sum.inl (⟨f, hf.1⟩, ⟨δ, hf.2⟩)) : NibbleCoord H L) ∈ S_ret :=
          mem_filter.mpr ⟨mem_univ _, rfl⟩
        simp [retCoin_of_mem _ hf.1 hf.2, hEq _ hc]
      · rw [retCoin_def, retCoin_def, dite_eq_right_iff.mpr fun h ↦ (hf h).elim,
          dite_eq_right_iff.mpr fun h ↦ (hf h).elim]
    simp only [A_ret, Set.mem_ofPred_eq, vertexRetains_def, edgeRetains_def, htent_eq, hret_eq]
  have hA_ph_supp : MeasurableSet[TauCeti.Probability.blockSigma
      (fun c (ω : NibbleConfig H L) ↦ ω c) ({c_ph} : Set (NibbleCoord H L))] A_ph := by
    rw [← Finset.coe_singleton c_ph]
    refine measurableSet_blockSigma_of_eq_on_finset fun ω₁ ω₂ hEq ↦ ?_
    have hc := hEq c_ph (mem_singleton_self c_ph)
    simp [A_ph, phantomCoin_of_mem _ v hγ, c_ph, hc]
  have hind := (TauCeti.Probability.indep_blockSigma_of_disjoint hi
    (fun c ↦ measurable_pi_apply c) hdisj).indepSet_of_measurableSet hA_ret_supp hA_ph_supp
  rw [heq, measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]
  have hprob_bds := nibbleProb_bounds (k := k) hℓ hDℓ hθ0 hθ1.le
  set r : ℝ := (H.colorDegree L v γ : ℝ) * nibbleRetentionProb k ℓ D θ
  have hr_le : r ≤ nibbleForbidProb k ℓ D θ := by
    rw [nibbleForbidProb_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD v γ) hprob_bds.1
  have hr_lt1 : r < 1 := by
    linarith [hr_le, hprob_bds.2.2.2.1, hprob_bds.2.2.2.2, hθ1]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hP_ret : P.real A_ret = 1 - r := by
    have hcompl : A_ret = {ω : NibbleConfig H L | vertexRetains H L ω v γ}ᶜ := rfl
    rw [hcompl, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
      measureReal_vertexRetains hℓ hL hD hθ0 hθ1.le v γ]
  have hP_ph : P.real A_ph = 1 - (nibbleForbidProb k ℓ D θ - r) / (1 - r) := by
    have hA_ph_eq :
        A_ph = {ω : NibbleConfig H L | ω c_ph ∈ {z : NibbleVal H L | z ≠ nibbleValTrue}} := by
      ext ω
      simp [A_ph, phantomCoin_of_mem _ v hγ, c_ph]
    dsimp only [P]
    rw [nibbleMeasure_def, hA_ph_eq,
      measureReal_pi_eval_eq (nibbleCoordMeasure H L ℓ D θ) c_ph
        (Set.to_countable _).measurableSet]
    exact nibbleCoordMeasure_real_phantom_false hℓ hD hDℓ hθ0 hθ1 v ⟨γ, hγ⟩
  rw [hP_ret, hP_ph]
  field_simp [h1r_pos.ne']
  ring

/-- Exact equalized forbidden probability at `(v, γ)` (`γ ∈ nibblePalette H L`):
`(nibbleMeasure H L ℓ D θ).real {ω | vertexForbid H L ω v γ} = nibbleForbidProb k ℓ D θ`. -/
theorem measureReal_vertexForbid [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hL : ∀ f ∈ H.edges, #(L f) = ℓ)
    (hD : ∀ u : V, ∀ δ : ℕ, H.colorDegree L u δ ≤ D) (hDℓ : D ≤ ℓ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (v : V) {γ : ℕ} (hγ : γ ∈ nibblePalette H L) :
    (nibbleMeasure H L ℓ D θ).real {ω | vertexForbid H L ω v γ} =
      nibbleForbidProb k ℓ D θ := by
  have hcompl : {ω : NibbleConfig H L | vertexForbid H L ω v γ} =
      {ω : NibbleConfig H L | ¬ vertexForbid H L ω v γ}ᶜ := by
    ext ω
    simp
  rw [hcompl, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
    measureReal_not_vertexForbid hℓ hL hD hDℓ hθ0 hθ1 v hγ]
  ring

end EqualizedMarginals

end TauCeti.UniformHypergraph
