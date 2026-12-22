module

public import PaperLib.Combinatorics.Hypergraph.WastefulColoring.LinearCodegree
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Independence.InfinitePi

/-!
# Discrete Product Dependency Digraphs and Reed's Local-Lemma Finishing Theorem

Discrete product-measure helpers for `Measure.pi` and Reed's one-shot Lovász Local Lemma list-edge
coloring criterion for `TauCeti.UniformHypergraph`:

1. **Discrete finite product-measure calculus and support dependency digraphs**:
   `measurableSet_blockSigma_of_eq_on_finset`,
   `isEventDependencyDigraph_pi_of_finset_support`,
   `measureReal_pi_eval_eq`, and `measureReal_pi_biInter_eval` on `Measure.pi μ` over finite index
   types with countable discrete fibers.
2. **Reed's local-lemma list-edge-coloring finishing theorem (`8 * k * D ≤ ℓ`)**:
   `exists_isListEdgeColoring_of_colorDegree_le` proving that any `k`-uniform hypergraph `H` with
   list sizes `#(L e) ≥ ℓ` (`1 ≤ ℓ`), color-vertex degrees `H.colorDegree L v γ ≤ D`, and
   `8 * k * D ≤ ℓ` admits a proper `L`-list edge coloring, together with the uniform-list corollary
   `isEdgeListColorable_of_eight_mul_maxDegree_le` and a concrete `fanoHypergraph` witness.

## Main declarations

- `ProbabilityTheory.measurableSet_blockSigma_of_eq_on_finset`,
  `ProbabilityTheory.isEventDependencyDigraph_pi_of_finset_support`,
  `ProbabilityTheory.measureReal_pi_eval_eq`,
  `ProbabilityTheory.measureReal_pi_biInter_eval`.
- `TauCeti.UniformHypergraph.exists_isListEdgeColoring_of_colorDegree_le`,
  `TauCeti.UniformHypergraph.isEdgeListColorable_of_eight_mul_maxDegree_le`,
  `TauCeti.UniformHypergraph.isEdgeListColorable_fanoHypergraph_seventyTwo`.

## References

* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

section DiscreteProductDependency

/-- Any event `A : Set Ω` whose membership depends only on finitely many countable discrete
coordinates `S : Finset ι` of `Ξ` is measurable in `TauCeti.Probability.blockSigma Ξ ↑S`. -/
theorem measurableSet_blockSigma_of_eq_on_finset {Ω ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, Countable (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {Ξ : ∀ i, Ω → α i} {S : Finset ι} {A : Set Ω}
    (hEq : ∀ ⦃ω₁ ω₂ : Ω⦄, (∀ i ∈ S, Ξ i ω₁ = Ξ i ω₂) → (ω₁ ∈ A ↔ ω₂ ∈ A)) :
    MeasurableSet[TauCeti.Probability.blockSigma Ξ (S : Set ι)] A := by
  rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
  let r : Ω → ∀ i : ↥S, α i.val := fun ω ↦ S.restrict (fun i ↦ Ξ i ω)
  have hB_meas : MeasurableSet (r '' A) := (Set.to_countable (r '' A)).measurableSet
  refine ⟨r '' A, hB_meas, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨ω₀, hω₀, hr⟩
    refine (hEq fun i hi ↦ ?_).mp hω₀
    exact congrFun hr ⟨i, hi⟩
  · intro hω
    exact ⟨ω, hω, rfl⟩

/-- **Finite-support dependency digraph on `Measure.pi μ`**: if each event `A i` depends only on
coordinates in `S i : Finset Coord` and `D` places an arc between distinct events with overlapping
coordinate supports, then `D` is an event dependency digraph for `A` under `Measure.pi μ`. -/
theorem isEventDependencyDigraph_pi_of_finset_support {Coord : Type*} [Fintype Coord]
    {α : Coord → Type*} [∀ c, MeasurableSpace (α c)] [∀ c, Countable (α c)]
    [∀ c, MeasurableSingletonClass (α c)] (μ : ∀ c, Measure (α c))
    [∀ c, IsProbabilityMeasure (μ c)] {ι : Type*} (S : ι → Finset Coord)
    {A : ι → Set (∀ c, α c)}
    (hA : ∀ i, ∀ ⦃ω₁ ω₂ : ∀ c, α c⦄, (∀ c ∈ S i, ω₁ c = ω₂ c) → (ω₁ ∈ A i ↔ ω₂ ∈ A i))
    {D : Digraph ι} (hD : ∀ i j, j ≠ i → ¬ Disjoint (S i) (S j) → D.Adj i j) :
    IsEventDependencyDigraph D A (Measure.pi μ) := by
  have hi : iIndepFun (fun c (ω : ∀ d, α d) ↦ ω c) (Measure.pi μ) := by
    rw [← Measure.infinitePi_eq_pi]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi μ
  refine isEventDependencyDigraph_of_blockSigma (fun c ↦ measurable_pi_apply c) hi
    (fun i ↦ (S i : Set Coord)) (fun i ↦ measurableSet_blockSigma_of_eq_on_finset (hA i))
    fun i j hne hnd ↦ hD i j hne ?_
  rwa [Finset.disjoint_coe] at hnd

/-- Single-coordinate marginal evaluation of `(Measure.pi μ).real`. -/
theorem measureReal_pi_eval_eq {Coord : Type*} [Fintype Coord] {α : Coord → Type*}
    [∀ c, MeasurableSpace (α c)] (μ : ∀ c, Measure (α c)) [∀ c, IsProbabilityMeasure (μ c)]
    (c₀ : Coord) {s : Set (α c₀)} (hs : MeasurableSet s) :
    (Measure.pi μ).real {ω | ω c₀ ∈ s} = (μ c₀).real s := by
  have hpre : {ω : ∀ c, α c | ω c₀ ∈ s} = (fun ω ↦ ω c₀) ⁻¹' s := rfl
  rw [measureReal_def, measureReal_def, hpre, ← Measure.infinitePi_eq_pi,
    ← Measure.map_apply (measurable_pi_apply c₀) hs, Measure.infinitePi_map_eval]

/-- Finite-cylinder factorization of `(Measure.pi μ).real` over any `T : Finset Coord`. -/
theorem measureReal_pi_biInter_eval {Coord : Type*} [Fintype Coord] {α : Coord → Type*}
    [∀ c, MeasurableSpace (α c)] (μ : ∀ c, Measure (α c)) [∀ c, IsProbabilityMeasure (μ c)]
    (T : Finset Coord) (s : ∀ c, Set (α c)) (hs : ∀ c ∈ T, MeasurableSet (s c)) :
    (Measure.pi μ).real {ω | ∀ c ∈ T, ω c ∈ s c} = ∏ c ∈ T, (μ c).real (s c) := by
  have hi : iIndepFun (fun c (ω : ∀ d, α d) ↦ ω c) (Measure.pi μ) := by
    rw [← Measure.infinitePi_eq_pi]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi μ
  have hset : {ω : ∀ c, α c | ∀ c ∈ T, ω c ∈ s c} =
      ⋂ c ∈ T, (fun ω : ∀ d, α d ↦ ω c) ⁻¹' (s c) := by
    ext ω
    simp
  rw [measureReal_def, hset, hi.measure_inter_preimage_eq_mul T hs, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun c hc ↦ ?_
  rw [← measureReal_def]
  exact measureReal_pi_eval_eq μ c (hs c hc)

end DiscreteProductDependency

end ProbabilityTheory

namespace TauCeti.UniformHypergraph

section ReedLocalFinish

private lemma nonempty_iInter_compl_of_pos {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ι → Set Ω} {J : Finset ι} (hpos : 0 < P.real (⋂ i ∈ J, (A i)ᶜ)) :
    ∃ ω : Ω, ∀ i ∈ J, ω ∉ A i := by
  have hne : (⋂ i ∈ J, (A i)ᶜ).Nonempty := by
    by_contra hemp
    have hzero : P.real (⋂ i ∈ J, (A i)ᶜ) = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty]
    linarith
  obtain ⟨ω, hω⟩ := hne
  exact ⟨ω, fun i hi ↦ Set.mem_iInter₂.mp hω i hi⟩

private noncomputable def unifSublistPMF {s : Finset ℕ} {ℓ : ℕ} (hcard : #s = ℓ)
    (hℓ : 1 ≤ ℓ) : PMF ↥s :=
  PMF.ofFintype (fun _ : ↥s ↦ (1 : ℝ≥0∞) / (ℓ : ℝ≥0∞)) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard, nsmul_eq_mul, one_div]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top ℓ))

private lemma unifSublistPMF_real_eq_val {s : Finset ℕ} {ℓ : ℕ} (hcard : #s = ℓ) (hℓ : 1 ≤ ℓ)
    {γ : ℕ} (hγ : γ ∈ s) :
    ((unifSublistPMF hcard hℓ).toMeasure).real {x : ↥s | x.val = γ} = 1 / (ℓ : ℝ) := by
  have hset : {x : ↥s | x.val = γ} = ({⟨γ, hγ⟩} : Set ↥s) := by
    ext ⟨x, hx⟩
    simp
  rw [hset, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    unifSublistPMF, PMF.ofFintype_apply, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- **Reed's Local-Lemma Finishing Theorem**: if `H` is a `k`-uniform hypergraph with list
assignment `L : Finset V → Finset ℕ` satisfying `1 ≤ ℓ`, `∀ e ∈ H.edges, ℓ ≤ #(L e)`,
`∀ v γ, H.colorDegree L v γ ≤ D`, and `8 * k * D ≤ ℓ`, then `H` admits a proper `L`-list edge
coloring. -/
theorem exists_isListEdgeColoring_of_colorDegree_le {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {ℓ D : ℕ} (hℓ : 1 ≤ ℓ)
    (hL : ∀ e ∈ H.edges, ℓ ≤ #(L e)) (hD : ∀ v : V, ∀ γ : ℕ, H.colorDegree L v γ ≤ D)
    (hcrit : 8 * k * D ≤ ℓ) :
    ∃ c : Finset V → ℕ, H.IsListEdgeColoring L c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact isEdgeListColorable_of_le (isEdgeListColorable_one_of_k_le_one (by omega)) L
      fun e he ↦ hℓ.trans (hL e he)
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · intro e he
      obtain ⟨v, hve⟩ := Finset.card_pos.mp ((H.edge_card e he).symm ▸ hk_pos)
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (lt_of_lt_of_le hℓ (hL e he))
      have hpos : 1 ≤ H.colorDegree L v γ :=
        Finset.card_pos.mpr ⟨e, mem_colorIncEdges_iff.mpr ⟨he, hve, hγ⟩⟩
      have hzero := hD v γ
      omega
    · intro e₁ he₁
      obtain ⟨v, hve⟩ := Finset.card_pos.mp ((H.edge_card e₁ he₁).symm ▸ hk_pos)
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (lt_of_lt_of_le hℓ (hL e₁ he₁))
      have hpos : 1 ≤ H.colorDegree L v γ :=
        Finset.card_pos.mpr ⟨e₁, mem_colorIncEdges_iff.mpr ⟨he₁, hve, hγ⟩⟩
      have hzero := hD v γ
      omega
  have hex_trim : ∀ e : Finset V, ∃ s : Finset ℕ, e ∈ H.edges → s ⊆ L e ∧ #s = ℓ := fun e ↦
    if he : e ∈ H.edges then
      let ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (hL e he)
      ⟨s, fun _ ↦ ⟨hs, hcard⟩⟩
    else ⟨∅, fun he' ↦ (he he').elim⟩
  choose L' hL' using hex_trim
  have hD' : ∀ v : V, ∀ γ : ℕ, H.colorDegree L' v γ ≤ D := fun v γ ↦
    (colorDegree_mono_list (fun e he ↦ (hL' e he).1) v γ).trans (hD v γ)
  let m : ℕ := #H.edges
  let φ : Fin m ≃ ↥H.edges := H.edges.equivFin.symm
  let α : Fin m → Type := fun i ↦ ↥(L' (φ i).val)
  have hα_card : ∀ i : Fin m, #(L' (φ i).val) = ℓ := fun i ↦ (hL' (φ i).val (φ i).property).2
  let μ : ∀ i : Fin m, Measure (α i) := fun i ↦ (unifSublistPMF (hα_card i) hℓ).toMeasure
  let Palette : Finset ℕ := H.edges.biUnion L'
  let J : Finset (Fin m × Fin m × ℕ) :=
    ((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m)) ×ˢ Palette).filter fun q ↦
      q.1 < q.2.1 ∧ ¬ Disjoint (φ q.1).val (φ q.2.1).val ∧
        q.2.2 ∈ L' (φ q.1).val ∧ q.2.2 ∈ L' (φ q.2.1).val
  let S : Fin m × Fin m × ℕ → Finset (Fin m) := fun q ↦ {q.1, q.2.1}
  let A : Fin m × Fin m × ℕ → Set (∀ i : Fin m, α i) :=
    fun q ↦ {ω | (ω q.1).val = q.2.2 ∧ (ω q.2.1).val = q.2.2}
  let D_dep : Digraph (Fin m × Fin m × ℕ) := ⟨fun q₁ q₂ ↦ ¬ Disjoint (S q₁) (S q₂)⟩
  have hdep : IsEventDependencyDigraph D_dep A (Measure.pi μ) := by
    refine isEventDependencyDigraph_pi_of_finset_support μ S ?_ fun _ _ _ hnd ↦ hnd
    intro q ω₁ ω₂ hEq
    have h1 : ω₁ q.1 = ω₂ q.1 := hEq q.1 (mem_insert_self _ _)
    have h2 : ω₁ q.2.1 = ω₂ q.2.1 := hEq q.2.1 (mem_insert_of_mem (mem_singleton_self _))
    simp only [A, Set.mem_ofPred_eq, h1, h2]
  have hp_bound : ∀ q ∈ J, (Measure.pi μ).real (A q) ≤ 1 / ((ℓ : ℝ) ^ 2) := by
    intro q hq
    rcases mem_filter.mp hq with ⟨_, hlt, _, hγ₁, hγ₂⟩
    have hne : q.1 ≠ q.2.1 := ne_of_lt hlt
    let s_cyl : ∀ i : Fin m, Set (α i) := fun i ↦ {x : α i | x.val = q.2.2}
    have hA_eq : A q = {ω | ∀ i ∈ ({q.1, q.2.1} : Finset (Fin m)), ω i ∈ s_cyl i} := by
      ext ω
      simp [A, s_cyl]
    rw [hA_eq, measureReal_pi_biInter_eval μ _ s_cyl
      (fun i _ ↦ (Set.to_countable _).measurableSet), Finset.prod_pair hne]
    have hm1 : (μ q.1).real (s_cyl q.1) = 1 / (ℓ : ℝ) :=
      unifSublistPMF_real_eq_val (hα_card q.1) hℓ hγ₁
    have hm2 : (μ q.2.1).real (s_cyl q.2.1) = 1 / (ℓ : ℝ) :=
      unifSublistPMF_real_eq_val (hα_card q.2.1) hℓ hγ₂
    rw [hm1, hm2]
    exact le_of_eq (by ring)
  let touchAt : Fin m → Finset (Fin m × Fin m × ℕ) :=
    fun r ↦ J.filter fun q' ↦ q'.1 = r ∨ q'.2.1 = r
  have htouch_card : ∀ r : Fin m, #(touchAt r) ≤ k * ℓ * D := by
    intro r
    let partner : Fin m × Fin m × ℕ → Finset V × ℕ :=
      fun q' ↦ ((φ (if q'.1 = r then q'.2.1 else q'.1)).val, q'.2.2)
    have hinj : Set.InjOn partner (touchAt r : Set (Fin m × Fin m × ℕ)) := by
      intro q₁ hq₁ q₂ hq₂ hEq
      rcases mem_filter.mp (mem_coe.mp hq₁) with ⟨hq₁J, hr₁⟩
      rcases mem_filter.mp (mem_coe.mp hq₂) with ⟨hq₂J, hr₂⟩
      have hlt₁ : q₁.1 < q₁.2.1 := (mem_filter.mp hq₁J).2.1
      have hlt₂ : q₂.1 < q₂.2.1 := (mem_filter.mp hq₂J).2.1
      have hγ_eq : q₁.2.2 = q₂.2.2 := (Prod.mk.inj hEq).2
      have hs_eq : (if q₁.1 = r then q₁.2.1 else q₁.1) =
          (if q₂.1 = r then q₂.2.1 else q₂.1) :=
        φ.injective (Subtype.ext (Prod.mk.inj hEq).1)
      rcases hr₁ with h₁L | h₁R
      · rcases hr₂ with h₂L | h₂R
        · simp only [h₁L, h₂L, ↓reduceIte] at hs_eq
          exact Prod.ext (h₁L.trans h₂L.symm) (Prod.ext hs_eq hγ_eq)
        · have hne₂ : q₂.1 ≠ r := ne_of_lt (h₂R ▸ hlt₂)
          simp only [h₁L, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (hne₂ h).elim] at hs_eq
          have h1 : r < q₁.2.1 := h₁L ▸ hlt₁
          have h2 : q₂.1 < r := h₂R ▸ hlt₂
          exact absurd (hs_eq ▸ h1) (not_lt.mpr h2.le)
      · have hne₁ : q₁.1 ≠ r := ne_of_lt (h₁R ▸ hlt₁)
        rcases hr₂ with h₂L | h₂R
        · simp only [ite_eq_right_iff.mpr fun h ↦ (hne₁ h).elim, h₂L, ↓reduceIte] at hs_eq
          have h1 : q₁.1 < r := h₁R ▸ hlt₁
          have h2 : r < q₂.2.1 := h₂L ▸ hlt₂
          exact absurd (hs_eq ▸ h1) (not_lt.mpr h2.le)
        · have hne₂ : q₂.1 ≠ r := ne_of_lt (h₂R ▸ hlt₂)
          simp only [ite_eq_right_iff.mpr fun h ↦ (hne₁ h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hne₂ h).elim] at hs_eq
          exact Prod.ext hs_eq (Prod.ext (h₁R.trans h₂R.symm) hγ_eq)
    let target : Finset (Finset V × ℕ) :=
      (L' (φ r).val).biUnion fun γ' ↦
        (H.colorConflictNeighbors L' (φ r).val γ').map
          ⟨fun f ↦ (f, γ'), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hsub : (touchAt r).image partner ⊆ target := by
      intro p hp
      rcases mem_image.mp hp with ⟨q', hq', rfl⟩
      rcases mem_filter.mp hq' with ⟨hq'J, hr'⟩
      rcases mem_filter.mp hq'J with ⟨_, hlt', hnd', hγ₁', hγ₂'⟩
      let s : Fin m := if q'.1 = r then q'.2.1 else q'.1
      have hsr : s ≠ r := by
        rcases hr' with hL | hR
        · simp only [s, hL, ↓reduceIte]
          exact ne_of_gt (hL ▸ hlt')
        · have hne : q'.1 ≠ r := ne_of_lt (hR ▸ hlt')
          simp only [s, hne, ↓reduceIte]
          exact hne
      have hne_edge : (φ s).val ≠ (φ r).val := fun hEq ↦ hsr (φ.injective (Subtype.ext hEq))
      have hnd_sr : ¬ Disjoint (φ r).val (φ s).val := by
        rcases hr' with hL | hR
        · simp only [s, hL, ↓reduceIte]
          exact hL ▸ hnd'
        · have hne : q'.1 ≠ r := ne_of_lt (hR ▸ hlt')
          simp only [s, hne, ↓reduceIte]
          exact fun hd ↦ (hR ▸ hnd') hd.symm
      have hγ_r : q'.2.2 ∈ L' (φ r).val := by
        rcases hr' with hL | hR
        · exact hL ▸ hγ₁'
        · exact hR ▸ hγ₂'
      have hγ_s : q'.2.2 ∈ L' (φ s).val := by
        rcases hr' with hL | hR
        · simp only [s, hL, ↓reduceIte]
          exact hγ₂'
        · have hne : q'.1 ≠ r := ne_of_lt (hR ▸ hlt')
          simp only [s, hne, ↓reduceIte]
          exact hγ₁'
      refine mem_biUnion.mpr ⟨q'.2.2, hγ_r, mem_map.mpr ⟨(φ s).val, ?_, rfl⟩⟩
      exact mem_colorConflictNeighbors_iff.mpr ⟨(φ s).property, hne_edge, hnd_sr, hγ_s⟩
    calc #(touchAt r)
        = #((touchAt r).image partner) := (card_image_of_injOn hinj).symm
      _ ≤ #target := card_le_card hsub
      _ ≤ ∑ γ' ∈ L' (φ r).val,
            #((H.colorConflictNeighbors L' (φ r).val γ').map
              ⟨fun f ↦ (f, γ'), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := card_biUnion_le
      _ ≤ ∑ _γ' ∈ L' (φ r).val, (k * D) := by
            refine sum_le_sum fun γ' _ ↦ ?_
            rw [card_map]
            exact card_colorConflictNeighbors_le (φ r).property fun v _ ↦ hD' v γ'
      _ = k * ℓ * D := by
            rw [sum_const, hα_card r, smul_eq_mul]
            ring
  have hdeg_bound : ∀ q ∈ J, #(D_dep.outNeighborFinsetIn J q) ≤ 2 * k * ℓ * D := by
    intro q _
    have hsub : D_dep.outNeighborFinsetIn J q ⊆ touchAt q.1 ∪ touchAt q.2.1 := by
      intro q' hq'
      rcases Digraph.mem_outNeighborFinsetIn.mp hq' with ⟨hq'J, _, hadj⟩
      obtain ⟨r, hr₁, hr₂⟩ := not_disjoint_iff.mp hadj
      rcases mem_insert.mp hr₁ with rfl | hr₁'
      · refine mem_union_left _ (mem_filter.mpr ⟨hq'J, ?_⟩)
        rcases mem_insert.mp hr₂ with hEq | hr₂'
        · exact Or.inl hEq.symm
        · exact Or.inr (mem_singleton.mp hr₂').symm
      · rw [mem_singleton.mp hr₁'] at hr₂
        refine mem_union_right _ (mem_filter.mpr ⟨hq'J, ?_⟩)
        rcases mem_insert.mp hr₂ with hEq | hr₂'
        · exact Or.inl hEq.symm
        · exact Or.inr (mem_singleton.mp hr₂').symm
    calc #(D_dep.outNeighborFinsetIn J q)
        ≤ #(touchAt q.1 ∪ touchAt q.2.1) := card_le_card hsub
      _ ≤ #(touchAt q.1) + #(touchAt q.2.1) := card_union_le _ _
      _ ≤ k * ℓ * D + k * ℓ * D := add_le_add (htouch_card q.1) (htouch_card q.2.1)
      _ = 2 * k * ℓ * D := by ring
  have hd_one : 1 ≤ 2 * k * ℓ * D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hk_pos) hℓ) hD_pos
  have hlll_crit : 4 * (1 / ((ℓ : ℝ) ^ 2)) * ((2 * k * ℓ * D : ℕ) : ℝ) ≤ 1 := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    have hcritR : (8 * k * D : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hcrit
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [show 4 * (1 / (ℓ : ℝ) ^ 2) * (2 * (k : ℝ) * (ℓ : ℝ) * (D : ℝ)) =
      (8 * (k : ℝ) * (D : ℝ)) / (ℓ : ℝ) by
        field_simp
        ring]
    exact (div_le_one hℓ_pos).mpr hcritR
  have hpos := symmetric_lovasz_local_lemma_four_mul_pos hdep hd_one hp_bound hdeg_bound hlll_crit
  obtain ⟨ω, hω⟩ := nonempty_iInter_compl_of_pos hpos
  let c : Finset V → ℕ := fun e ↦ if he : e ∈ H.edges then (ω (φ.symm ⟨e, he⟩)).val else 0
  refine ⟨c, ?_, ?_⟩
  · intro e he
    simp only [c, dite_eq_left he]
    have hmem : (ω (φ.symm ⟨e, he⟩)).val ∈ L' e := by
      have hm := (ω (φ.symm ⟨e, he⟩)).property
      simpa only [Equiv.apply_symm_apply] using hm
    exact (hL' e he).1 hmem
  · intro e₁ he₁ e₂ he₂ hne hnd hEq
    simp only [c, dite_eq_left he₁, dite_eq_left he₂] at hEq
    let r₁ : Fin m := φ.symm ⟨e₁, he₁⟩
    let r₂ : Fin m := φ.symm ⟨e₂, he₂⟩
    have hr_ne : r₁ ≠ r₂ := fun hrEq ↦
      hne (congrArg Subtype.val ((φ.symm.injective hrEq)))
    let γ : ℕ := (ω r₁).val
    have hγ₁ : γ ∈ L' e₁ := by
      have hm := (ω r₁).property
      simpa only [r₁, Equiv.apply_symm_apply] using hm
    have hγ₂ : γ ∈ L' e₂ := by
      have hm := (ω r₂).property
      rw [← hEq] at hm
      simpa only [r₂, Equiv.apply_symm_apply] using hm
    have hγP : γ ∈ Palette := mem_biUnion.mpr ⟨e₁, he₁, hγ₁⟩
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · have hqJ : (r₁, r₂, γ) ∈ J := by
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, hγP⟩⟩,
          hlt, ?_, ?_, ?_⟩
        · simpa only [r₁, r₂, Equiv.apply_symm_apply] using hnd
        · simpa only [r₁, Equiv.apply_symm_apply] using hγ₁
        · simpa only [r₂, Equiv.apply_symm_apply] using hγ₂
      exact hω (r₁, r₂, γ) hqJ ⟨rfl, hEq.symm⟩
    · have hqJ : (r₂, r₁, γ) ∈ J := by
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, hγP⟩⟩,
          hgt, ?_, ?_, ?_⟩
        · simpa only [r₁, r₂, Equiv.apply_symm_apply] using fun hd ↦ hnd hd.symm
        · simpa only [r₂, Equiv.apply_symm_apply] using hγ₂
        · simpa only [r₁, Equiv.apply_symm_apply] using hγ₁
      exact hω (r₂, r₁, γ) hqJ ⟨hEq.symm, rfl⟩

/-- Uniform-list specialization of Reed's Local-Lemma Finishing Theorem: if `[Fintype V]
[Nonempty V]`, `1 ≤ ℓ`, and `8 * k * H.maxDegree ≤ ℓ`, then `H.IsEdgeListColorable ℓ`. -/
theorem isEdgeListColorable_of_eight_mul_maxDegree_le {k : ℕ} {V : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hcrit : 8 * k * H.maxDegree ≤ ℓ) : H.IsEdgeListColorable ℓ := by
  intro L hL
  exact exists_isListEdgeColoring_of_colorDegree_le hℓ (fun e he ↦ (hL e he).symm.le)
    (fun v γ ↦ H.colorDegree_le_maxDegree L v γ) hcrit

/-- Concrete witness on `fanoHypergraph` (`k = 3`, `Δ = 3`, `8 * 3 * 3 = 72`):
`fanoHypergraph.IsEdgeListColorable 72` via Reed's Local-Lemma Finishing Theorem. -/
theorem isEdgeListColorable_fanoHypergraph_seventyTwo :
    fanoHypergraph.IsEdgeListColorable 72 :=
  isEdgeListColorable_of_eight_mul_maxDegree_le fanoHypergraph (by decide)
    (by rw [maxDegree_fanoHypergraph])

end ReedLocalFinish

end TauCeti.UniformHypergraph
