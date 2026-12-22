module

public import PaperLib.Combinatorics.SimpleGraph.PosaRotation.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import PaperLib.Combinatorics.SimpleGraph.PosaRotation.Booster
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian.BlockMarginals
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian.GoodEventsLarge
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian.GoodEventsSmall
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Pósa Booster Sprinkling and the Hamiltonicity Threshold in `G(n, p)`

This module establishes the multi-round booster sprinkling machinery and Pósa's 1976 threshold
theorem for Hamiltonicity in the Erdős–Rényi random graph `G(V, p)`:

1. **Multi-round union (`MultiRoundUnion`)**:
   - `SimpleGraph.unitIntervalSup`: independent union probability `p + q - p * q` on
     `unitInterval`.
   - `SimpleGraph.binomialRandom_map_sup` and `SimpleGraph.binomialRandom_map_finset_sup`:
     pushforward identities identifying `G₁ ⊔ G₂` under `G(V, p) × G(V, q)` with
     `G(V, unitIntervalSup p q)`, and `Finset.univ.sup ω` under `(G(V, q)) ^ m` with
     `G(V, 1 - (1 - q) ^ m)`.

2. **Multi-round Pósa booster sprinkling (`BoosterSprinkling`)**:
   - `SimpleGraph.binomialRandom_real_sup_not_isHamiltonian_le`: if `G` is connected on
     `n ≥ 3` vertices and satisfies `#(G.externalNeighborFinset X) ≥ 2 * #X` for every
     `X : Finset V` with `#X ≤ n / 4`, then for every `p : unitInterval`,
     `(G(V, p)).real {R | ¬ (G ⊔ R).IsHamiltonian} ≤ (4 * Real.exp (-p * n / 64)) ^ n`.
   - `SimpleGraph.tendsto_binomialRandom_isHamiltonian_sup_of_expander`: along any sequence of
     connected `n / 4`-bounded `2`-expanders, sprinkling with `(p n : ℝ) * |V n| → ∞` yields
     Hamiltonicity with probability tending to `1`.

3. **Pósa's 1976 Hamiltonicity threshold (`PosaThresholdAndWitness`)**:
   - `SimpleGraph.tendsto_binomialRandom_isHamiltonian_of_log`: if eventually
     `(Real.log n + 2 * Real.log (Real.log n)) / n ≤ (p n : ℝ)`, then
     `(G(V n, p n)).real {R : SimpleGraph (V n) | R.IsHamiltonian} → 1`.
   - `SimpleGraph.exists_nontrivial_posa_sprinkling_witness`: concrete nontrivial finite
     witnesses on `Fin 2 ⊕ Fin 3` (`K_{2, 3}`, non-Hamiltonian with strictly positive residual
     probability) and `Fin 50 ⊕ Fin 50` (`K_{50, 50}`, active exponential decay).

## Main declarations

* `SimpleGraph.unitIntervalSup`, `SimpleGraph.unitIntervalSup_def`,
  `SimpleGraph.coe_unitIntervalSup`, `SimpleGraph.one_sub_unitIntervalSup`
* `SimpleGraph.binomialRandom_map_sup`, `SimpleGraph.binomialRandom_map_finset_sup`
* `SimpleGraph.binomialRandom_real_sup_not_isHamiltonian_le`,
  `SimpleGraph.tendsto_binomialRandom_isHamiltonian_sup_of_expander`
* `SimpleGraph.tendsto_binomialRandom_isHamiltonian_of_log`,
  `SimpleGraph.exists_nontrivial_posa_sprinkling_witness`

## References

* Guorui Ma, Zhifei Yan, *Sharp threshold for Hamilton cycles in randomly perturbed sparse
  graphs*, arXiv:2605.29553 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open SimpleGraph.PosaThresholdDetail
open PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Multi-Round Union and Upper-Set Stochastic Domination -/

section MultiRoundUnion

/-- Independent union probability `p + q - p * q` on `unitInterval`. -/
def unitIntervalSup (p q : unitInterval) : unitInterval :=
  ⟨(p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ),
    by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2],
    by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2]⟩

/-- Defining formula for `unitIntervalSup`. -/
lemma unitIntervalSup_def (p q : unitInterval) :
    unitIntervalSup p q =
      ⟨(p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ),
        by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2],
        by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2]⟩ :=
  rfl

/-- Real coercion of `unitIntervalSup p q`. -/
@[simp, grind =]
lemma coe_unitIntervalSup (p q : unitInterval) :
    ((unitIntervalSup p q : unitInterval) : ℝ) = (p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ) :=
  rfl

/-- Complement product identity `1 - unitIntervalSup p q = (1 - p) * (1 - q)`. -/
lemma one_sub_unitIntervalSup (p q : unitInterval) :
    1 - ((unitIntervalSup p q : unitInterval) : ℝ) = (1 - (p : ℝ)) * (1 - (q : ℝ)) := by
  simp only [coe_unitIntervalSup]
  ring

private lemma measurable_sup_pair (V : Type*) [Finite V] :
    Measurable (fun x : SimpleGraph V × SimpleGraph V ↦ x.1 ⊔ x.2) := by
  classical
  cases nonempty_fintype V
  exact measurable_of_finite _

private lemma measurable_finset_sup (V : Type*) [Finite V] (m : ℕ) :
    Measurable (fun ω : Fin m → SimpleGraph V ↦ Finset.univ.sup ω) := by
  classical
  cases nonempty_fintype V
  exact measurable_of_finite _

private lemma generateFrom_le_graph_eq (V : Type*) [Finite V] :
    MeasurableSpace.generateFrom
        {S : Set (SimpleGraph V) | ∃ H : SimpleGraph V, S = {G : SimpleGraph V | G ≤ H}} =
      (inferInstance : MeasurableSpace (SimpleGraph V)) := by
  classical
  cases nonempty_fintype V
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨H, rfl⟩
    exact (Set.toFinite _).measurableSet
  · let m := MeasurableSpace.generateFrom
      {S : Set (SimpleGraph V) | ∃ H : SimpleGraph V, S = {G : SimpleGraph V | G ≤ H}}
    have hsing : ∀ G : SimpleGraph V, @MeasurableSet (SimpleGraph V) m {G} := by
      intro G
      have hG : {G} = {G₁ : SimpleGraph V | G₁ ≤ G} ∩
          ⋂ e ∈ G.edgeFinset, ({G₁ : SimpleGraph V | G₁ ≤ (fromEdgeSet {e})ᶜ})ᶜ := by
        ext G₁
        simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
          Set.mem_compl_iff, mem_edgeFinset]
        constructor
        · rintro rfl
          refine ⟨le_rfl, fun e he hle_e ↦ ?_⟩
          rw [le_compl_iff_disjoint_left, ← disjoint_edgeSet, edgeSet_fromEdgeSet,
            Set.disjoint_left] at hle_e
          induction e using Sym2.ind with | _ u v =>
          rw [mem_edgeSet] at he
          exact hle_e ⟨rfl, by simpa using SimpleGraph.ne_of_adj G₁ he⟩ he
        · rintro ⟨hle, hge⟩
          refine le_antisymm hle ?_
          intro u v huv
          by_contra hnot
          refine hge s(u, v) huv ?_
          rw [le_compl_iff_disjoint_left, ← disjoint_edgeSet, edgeSet_fromEdgeSet,
            Set.disjoint_left]
          rintro e' ⟨rfl, _⟩ he'; exact hnot he'
      rw [hG]
      refine @MeasurableSet.inter (SimpleGraph V) m _ _
        (@MeasurableSpace.measurableSet_generateFrom _ _ _ ⟨G, rfl⟩)
        (@Finset.measurableSet_biInter (SimpleGraph V) (Sym2 V) m _ G.edgeFinset fun e _ ↦
          @MeasurableSet.compl (SimpleGraph V) _ m
            (@MeasurableSpace.measurableSet_generateFrom _ _ _ ⟨(fromEdgeSet {e})ᶜ, rfl⟩))
    intro S _
    have hS : S = ⋃ G ∈ S.toFinite.toFinset, {G} := by ext G; simp
    rw [hS]
    exact @Finset.measurableSet_biUnion (SimpleGraph V) (SimpleGraph V) m _ S.toFinite.toFinset
      fun G _ ↦ hsing G

private lemma binomialRandom_le_graph {V : Type*} [Finite V] (p : unitInterval)
    (H : SimpleGraph V) :
    G(V, p) {G : SimpleGraph V | G ≤ H} =
      (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ Hᶜ.edgeSet.ncard := by
  classical
  cases nonempty_fintype V
  have heq : {G : SimpleGraph V | G ≤ H} = {G : SimpleGraph V | Disjoint Hᶜ G} := by
    ext G
    simp only [Set.mem_ofPred_eq, ← disjoint_edgeSet]
    rw [Set.disjoint_left]
    constructor
    · intro hle e heH heG
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet, compl_adj] at heH
      exact heH.2 (hle heG)
    · intro hdisj u v huv
      by_contra hnot
      have he : s(u, v) ∈ Hᶜ.edgeSet := by
        rw [mem_edgeSet, compl_adj]; exact ⟨G.ne_of_adj huv, hnot⟩
      exact hdisj he huv
  rw [heq, binomialRandom_disjoint p (Set.toFinite _)]

/-- **Two-round union law for `G(V, p)`**: on any finite vertex type `V`, the pushforward of
`(G(V, p)).prod (G(V, q))` under graph join `(G₁, G₂) ↦ G₁ ⊔ G₂` equals
`G(V, unitIntervalSup p q)`. -/
theorem binomialRandom_map_sup {V : Type*} [Finite V] (p q : unitInterval) :
    ((G(V, p)).prod (G(V, q))).map (fun x : SimpleGraph V × SimpleGraph V ↦ x.1 ⊔ x.2) =
      G(V, unitIntervalSup p q) := by
  classical
  cases nonempty_fintype V
  let C : Set (Set (SimpleGraph V)) :=
    {S : Set (SimpleGraph V) | ∃ H : SimpleGraph V, S = {G : SimpleGraph V | G ≤ H}}
  have hpi : IsPiSystem C := by
    rintro _ ⟨H₁, rfl⟩ _ ⟨H₂, rfl⟩ _
    refine ⟨H₁ ⊓ H₂, ?_⟩
    ext G
    simp [le_inf_iff]
  have hC : ∀ S ∈ C,
      ((G(V, p)).prod (G(V, q))).map (fun x : SimpleGraph V × SimpleGraph V ↦ x.1 ⊔ x.2) S =
        G(V, unitIntervalSup p q) S := by
    rintro S ⟨H, rfl⟩
    have hmS : MeasurableSet {G : SimpleGraph V | G ≤ H} := (Set.toFinite _).measurableSet
    have hpre : (fun x : SimpleGraph V × SimpleGraph V ↦ x.1 ⊔ x.2) ⁻¹'
        {G : SimpleGraph V | G ≤ H} =
        {G₁ : SimpleGraph V | G₁ ≤ H} ×ˢ {G₂ : SimpleGraph V | G₂ ≤ H} := by
      ext ⟨G₁, G₂⟩
      simp [sup_le_iff]
    have hσ : unitInterval.toNNReal (σ (unitIntervalSup p q)) =
        unitInterval.toNNReal (σ p) * unitInterval.toNNReal (σ q) := by
      ext
      change 1 - ((unitIntervalSup p q : unitInterval) : ℝ) = (1 - (p : ℝ)) * (1 - (q : ℝ))
      exact one_sub_unitIntervalSup p q
    rw [Measure.map_apply (measurable_sup_pair V) hmS, hpre, Measure.prod_prod,
      binomialRandom_le_graph p H, binomialRandom_le_graph q H,
      binomialRandom_le_graph (unitIntervalSup p q) H, hσ, ENNReal.coe_mul, mul_pow]
  refine ext_of_generate_finite C (generateFrom_le_graph_eq V).symm hpi hC ?_
  have huniv : (Set.univ : Set (SimpleGraph V)) ∈ C := ⟨⊤, by ext G; simp⟩
  exact hC Set.univ huniv

/-- **Multi-round union law for `G(V, q)`**: on any finite vertex type `V`, the pushforward of
the `m`-fold product `Measure.pi fun _ : Fin m ↦ G(V, q)` under `ω ↦ Finset.univ.sup ω`
equals `G(V, ⟨1 - (1 - q) ^ m, ...⟩)`. -/
theorem binomialRandom_map_finset_sup {V : Type*} [Finite V] (m : ℕ) (q : unitInterval) :
    (Measure.pi fun _ : Fin m ↦ G(V, q)).map
        (fun ω : Fin m → SimpleGraph V ↦ Finset.univ.sup ω) =
      G(V, ⟨1 - (1 - (q : ℝ)) ^ m,
        sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2) (sub_le_self 1 q.property.1)),
        sub_le_self 1 (pow_nonneg (sub_nonneg.mpr q.property.2) m)⟩) := by
  classical
  cases nonempty_fintype V
  induction m with
  | zero =>
    have h1 : (⟨1 - (1 - (q : ℝ)) ^ 0,
        sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2) (sub_le_self 1 q.property.1)),
        sub_le_self 1 (pow_nonneg (sub_nonneg.mpr q.property.2) 0)⟩ : unitInterval) = 0 := by
      ext
      simp
    rw [h1, binomialRandom_zero]
    refine Measure.ext_of_singleton fun G ↦ ?_
    rw [Measure.map_apply (measurable_finset_sup V 0) (measurableSet_singleton G)]
    rcases eq_or_ne G ⊥ with rfl | hne
    · have hpre : (fun ω : Fin 0 → SimpleGraph V ↦ Finset.univ.sup ω) ⁻¹' {⊥} = Set.univ := by
        ext ω
        simp
      rw [hpre, measure_univ, Measure.dirac_apply' _ (measurableSet_singleton ⊥),
        Set.indicator_of_mem rfl]
      simp
    · have hpre : (fun ω : Fin 0 → SimpleGraph V ↦ Finset.univ.sup ω) ⁻¹' {G} = ∅ := by
        ext ω
        simp [Ne.symm hne]
      rw [hpre, measure_empty, Measure.dirac_apply' _ (measurableSet_singleton G),
        Set.indicator_of_notMem (by simpa [eq_comm] using hne)]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ SimpleGraph V) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ G(V, q)) 0
    let supM : (Fin m → SimpleGraph V) → SimpleGraph V := fun ω' ↦ Finset.univ.sup ω'
    let supPair : SimpleGraph V × SimpleGraph V → SimpleGraph V := fun x ↦ x.1 ⊔ x.2
    have hcomp : (fun ω : Fin (m + 1) → SimpleGraph V ↦ Finset.univ.sup ω) =
        supPair ∘ Prod.map id supM ∘ e := by
      ext ω u v
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
      simp only [Function.comp_apply, supPair, supM, sup_adj]
      rfl
    have hsup_eq : unitIntervalSup q
        ⟨1 - (1 - (q : ℝ)) ^ m,
          sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2) (sub_le_self 1 q.property.1)),
          sub_le_self 1 (pow_nonneg (sub_nonneg.mpr q.property.2) m)⟩ =
        ⟨1 - (1 - (q : ℝ)) ^ (m + 1),
          sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2) (sub_le_self 1 q.property.1)),
          sub_le_self 1 (pow_nonneg (sub_nonneg.mpr q.property.2) (m + 1))⟩ := by
      ext
      simp only [coe_unitIntervalSup]
      ring
    rw [hcomp, ← Measure.map_map (measurable_sup_pair V)
      ((measurable_id.prodMap (measurable_finset_sup V m)).comp e.measurable),
      ← Measure.map_map (measurable_id.prodMap (measurable_finset_sup V m)) e.measurable,
      hmp.map_eq,
      ← Measure.map_prod_map G(V, q) (Measure.pi fun _ : Fin m ↦ G(V, q))
        measurable_id (measurable_finset_sup V m),
      Measure.map_id, ih, ← hsup_eq]
    exact binomialRandom_map_sup q _

end MultiRoundUnion

/-! ### 2. Multi-Round Booster Sprinkling -/

section BoosterSprinkling

private noncomputable def hamRank {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) : ℕ :=
  by classical exact if H.IsHamiltonian then Fintype.card V else H.longestPathLength

private lemma hamRank_le_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) : hamRank H ≤ Fintype.card V := by
  classical
  by_cases hH : H.IsHamiltonian
  · simp [hamRank, hH]
  · simp only [hamRank, hH, ↓reduceIte]
    exact H.longestPathLength_lt_card.le

private lemma hamRank_mono {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G H : SimpleGraph V} (hGH : G ≤ H) : hamRank G ≤ hamRank H := by
  classical
  by_cases hH : H.IsHamiltonian
  · simp only [hamRank, hH, ↓reduceIte]
    exact hamRank_le_card G
  · have hG : ¬ G.IsHamiltonian := fun h ↦ hH (h.mono hGH)
    simp only [hamRank, hH, hG, ↓reduceIte]
    exact longestPathLength_mono hGH

private lemma hamRank_lt_of_booster {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H R : SimpleGraph V} (hnotHam : ¬ H.IsHamiltonian) {e : Sym2 V}
    (he_boost : e ∈ H.boosterFinset) (he_R : e ∈ R.edgeSet) :
    hamRank H + 1 ≤ hamRank (H ⊔ R) := by
  classical
  rw [H.mem_boosterFinset, isBooster_def] at he_boost
  have hle_e : SimpleGraph.fromEdgeSet {e} ≤ R := by
    rw [fromEdgeSet_le]
    exact Set.sdiff_subset.trans (Set.singleton_subset_iff.mpr he_R)
  have hle_sup : H ⊔ SimpleGraph.fromEdgeSet {e} ≤ H ⊔ R := sup_le_sup_left hle_e H
  have hrankH : hamRank H = H.longestPathLength := by simp [hamRank, hnotHam]
  rw [hrankH]
  by_cases hHR : (H ⊔ R).IsHamiltonian
  · simp only [hamRank, hHR, ↓reduceIte]
    exact H.longestPathLength_lt_card
  · have hnot_e : ¬ (H ⊔ SimpleGraph.fromEdgeSet {e}).IsHamiltonian :=
      fun h ↦ hHR (h.mono hle_sup)
    have hlt_len : H.longestPathLength < (H ⊔ SimpleGraph.fromEdgeSet {e}).longestPathLength :=
      he_boost.2.2.resolve_left hnot_e
    simp only [hamRank, hHR, ↓reduceIte]
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hlt_len (longestPathLength_mono hle_sup))

private def prefixGraph {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (ω : Fin m → SimpleGraph V) (t : ℕ) : SimpleGraph V :=
  G ⊔ (Finset.univ.filter fun i : Fin m ↦ i.val < t).sup ω

private lemma prefixGraph_self {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (ω : Fin m → SimpleGraph V) : prefixGraph G m ω m = G ⊔ Finset.univ.sup ω := by
  have hf : (Finset.univ.filter fun i : Fin m ↦ i.val < m) = Finset.univ := by
    ext i
    simp
  rw [prefixGraph, hf]

private lemma prefixGraph_succ {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (ω : Fin m → SimpleGraph V) (t : Fin m) :
    prefixGraph G m ω (t.val + 1) = prefixGraph G m ω t.val ⊔ ω t := by
  have hf : (Finset.univ.filter fun i : Fin m ↦ i.val < t.val + 1) =
      insert t (Finset.univ.filter fun i : Fin m ↦ i.val < t.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [prefixGraph, hf, Finset.sup_insert, sup_comm (ω t), ← sup_assoc, ← prefixGraph]

private lemma prefixGraph_mono {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (ω : Fin m → SimpleGraph V) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) :
    prefixGraph G m ω t₁ ≤ prefixGraph G m ω t₂ := by
  refine sup_le_sup_left (Finset.sup_mono ?_) G
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi h12

private lemma prefixGraph_castSucc {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (ω : Fin (m + 1) → SimpleGraph V) (j : Fin m) :
    prefixGraph G (m + 1) ω j.castSucc.val =
      prefixGraph G m (fun k : Fin m ↦ ω k.castSucc) j.val := by
  have hf : (Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < j.castSucc.val) =
      (Finset.univ.filter fun k : Fin m ↦ k.val < j.val).map Fin.castSuccEmb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.val_castSucc, Fin.castSuccEmb_apply]
    constructor
    · intro hi
      exact ⟨⟨i.val, lt_trans hi j.isLt⟩, hi, Fin.ext rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact hk
  rw [prefixGraph, hf, Finset.sup_map, prefixGraph]
  rfl

private lemma prefixGraph_last {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (ω : Fin (m + 1) → SimpleGraph V) :
    prefixGraph G (m + 1) ω m = prefixGraph G m (fun k : Fin m ↦ ω k.castSucc) m := by
  have hf : (Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < m) =
      (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castSuccEmb_apply]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.isLt
  rw [prefixGraph, hf, Finset.sup_map, prefixGraph_self]
  rfl

private lemma binomialRandom_forall_notMem_boosterFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (q : unitInterval) {M : ℕ} (hM : M ≤ #H.boosterFinset) :
    G(V, q) {R : SimpleGraph V | ∀ e ∈ H.boosterFinset, e ∉ R.edgeSet} ≤
      (unitInterval.toNNReal (σ q) : ℝ≥0∞) ^ M := by
  let H_boost : SimpleGraph V := fromEdgeSet (H.boosterFinset : Set (Sym2 V))
  have hdisj_diag : Disjoint (H.boosterFinset : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_left]
    intro e he
    exact ((H.mem_boosterFinset).mp he).1
  have hedge : H_boost.edgeSet = (H.boosterFinset : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet, hdisj_diag.sdiff_eq_left]
  have heq : {R : SimpleGraph V | ∀ e ∈ H.boosterFinset, e ∉ R.edgeSet} =
      {R : SimpleGraph V | Disjoint H_boost R} := by
    ext R
    simp only [Set.mem_ofPred_eq, ← disjoint_edgeSet, hedge, Set.disjoint_left, Finset.mem_coe]
  rw [heq, binomialRandom_disjoint q (hedge ▸ H.boosterFinset.finite_toSet), hedge,
    Set.ncard_coe_finset]
  have hle1 : (unitInterval.toNNReal (σ q) : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (by change (σ q : ℝ) ≤ 1; exact (σ q).property.2)
  exact pow_le_pow_of_le_one bot_le hle1 hM

private lemma measure_biInter_badRound_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : unitInterval) (M : ℕ)
    (hM : ∀ H : SimpleGraph V, G ≤ H → ¬ H.IsHamiltonian → M ≤ #H.boosterFinset)
    (m : ℕ) (S : Finset (Fin m)) :
    (Measure.pi fun _ : Fin m ↦ G(V, q))
        (⋂ t ∈ S, {ω : Fin m → SimpleGraph V |
          ¬ (prefixGraph G m ω t.val).IsHamiltonian ∧
            ∀ e ∈ (prefixGraph G m ω t.val).boosterFinset, e ∉ (ω t).edgeSet}) ≤
      ((unitInterval.toNNReal (σ q) : ℝ≥0∞) ^ M) ^ #S := by
  let c : ℝ≥0∞ := (unitInterval.toNNReal (σ q) : ℝ≥0∞) ^ M
  induction m with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ SimpleGraph V) (Fin.last m)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ G(V, q)) (Fin.last m)
    have he_fst : ∀ ω : Fin (m + 1) → SimpleGraph V, (e ω).1 = ω (Fin.last m) := fun _ ↦ rfl
    have he_snd : ∀ ω : Fin (m + 1) → SimpleGraph V,
        (e ω).2 = fun j : Fin m ↦ ω j.castSucc := by
      intro ω
      ext j
      simp [e, MeasurableEquiv.piFinSuccAbove_apply]
      rfl
    let S' : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.castSucc ∈ S
    let E' : Set (Fin m → SimpleGraph V) :=
      ⋂ j ∈ S', {ω' : Fin m → SimpleGraph V |
        ¬ (prefixGraph G m ω' j.val).IsHamiltonian ∧
          ∀ b ∈ (prefixGraph G m ω' j.val).boosterFinset, b ∉ (ω' j).edgeSet}
    have hnot_last : Fin.last m ∉ S'.map Fin.castSuccEmb := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
      simp only [Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at hj
      omega
    have hmem_iff : ∀ ω : Fin (m + 1) → SimpleGraph V,
        (∀ t ∈ S'.map Fin.castSuccEmb,
          ¬ (prefixGraph G (m + 1) ω t.val).IsHamiltonian ∧
            ∀ b ∈ (prefixGraph G (m + 1) ω t.val).boosterFinset, b ∉ (ω t).edgeSet) ↔
        (fun j : Fin m ↦ ω j.castSucc) ∈ E' := by
      intro ω
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, prefixGraph_castSucc, E', Set.mem_iInter, Set.mem_ofPred_eq]
    by_cases hlast : Fin.last m ∈ S
    · have hS_eq : S = insert (Fin.last m) (S'.map Fin.castSuccEmb) := by
        ext t
        rcases Fin.eq_castSucc_or_eq_last t with ⟨j, rfl⟩ | rfl
        · simp [S']
        · simp [hlast]
      have hcardS : #S = #S' + 1 := by
        rw [hS_eq, Finset.card_insert_of_notMem hnot_last, Finset.card_map]
      let Q : Set (SimpleGraph V × (Fin m → SimpleGraph V)) :=
        {p | p.2 ∈ E' ∧ ¬ (prefixGraph G m p.2 m).IsHamiltonian ∧
          ∀ b ∈ (prefixGraph G m p.2 m).boosterFinset, b ∉ p.1.edgeSet}
      have hmQ : MeasurableSet Q := (Set.toFinite Q).measurableSet
      have hpreQ : (⋂ t ∈ S, {ω : Fin (m + 1) → SimpleGraph V |
          ¬ (prefixGraph G (m + 1) ω t.val).IsHamiltonian ∧
            ∀ b ∈ (prefixGraph G (m + 1) ω t.val).boosterFinset, b ∉ (ω t).edgeSet}) =
          e ⁻¹' Q := by
        ext ω
        rw [hS_eq, Finset.set_biInter_insert]
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, hmem_iff ω,
          Set.mem_preimage, Q, he_fst, he_snd, Fin.val_last, prefixGraph_last]
        tauto
      rw [hpreQ, ← Measure.map_apply e.measurable hmQ, hmp.map_eq, Measure.prod_apply_symm hmQ]
      have hslice : ∀ ω' : Fin m → SimpleGraph V,
          G(V, q) ((fun R : SimpleGraph V ↦ (R, ω')) ⁻¹' Q) ≤
            E'.indicator (fun _ ↦ c) ω' := by
        intro ω'
        by_cases hω' : ω' ∈ E'
        · simp only [Set.indicator_of_mem hω']
          by_cases hHam : (prefixGraph G m ω' m).IsHamiltonian
          · have hemp : (fun R : SimpleGraph V ↦ (R, ω')) ⁻¹' Q = ∅ := by ext R; simp [Q, hHam]
            rw [hemp, measure_empty]; exact bot_le
          · have hsub_eq : (fun R : SimpleGraph V ↦ (R, ω')) ⁻¹' Q =
                {R : SimpleGraph V |
                  ∀ b ∈ (prefixGraph G m ω' m).boosterFinset, b ∉ R.edgeSet} := by
              ext R; simp [Q, hω', hHam]
            rw [hsub_eq]
            exact binomialRandom_forall_notMem_boosterFinset_le (prefixGraph G m ω' m) q
              (hM _ (le_sup_left) hHam)
        · have hemp : (fun R : SimpleGraph V ↦ (R, ω')) ⁻¹' Q = ∅ := by ext R; simp [Q, hω']
          rw [hemp, measure_empty]; exact bot_le
      let I_q : ℝ≥0∞ :=
        ∫⁻ ω', G(V, q) ((fun R : SimpleGraph V ↦ (R, ω')) ⁻¹' Q)
          ∂(Measure.pi fun _ : Fin m ↦ G(V, q))
      calc I_q
        _ ≤ ∫⁻ ω', E'.indicator (fun _ ↦ c) ω' ∂(Measure.pi fun _ : Fin m ↦ G(V, q)) :=
            lintegral_mono hslice
        _ = c * (Measure.pi fun _ : Fin m ↦ G(V, q)) E' := by
            rw [lintegral_indicator_const (Set.toFinite E').measurableSet]
        _ ≤ c * c ^ #S' := mul_le_mul_right (ih S') c
        _ = c ^ #S := by rw [hcardS, pow_succ']
    · have hS_eq : S = S'.map Fin.castSuccEmb := by
        ext t
        rcases Fin.eq_castSucc_or_eq_last t with ⟨j, rfl⟩ | rfl
        · simp [S']
        · simp [hlast]
      have hcardS : #S = #S' := by rw [hS_eq, Finset.card_map]
      have hpreE : (⋂ t ∈ S, {ω : Fin (m + 1) → SimpleGraph V |
          ¬ (prefixGraph G (m + 1) ω t.val).IsHamiltonian ∧
            ∀ b ∈ (prefixGraph G (m + 1) ω t.val).boosterFinset, b ∉ (ω t).edgeSet}) =
          e ⁻¹' (Set.univ ×ˢ E') := by
        ext ω
        rw [hS_eq]
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, hmem_iff ω, Set.mem_preimage,
          Set.mem_prod, Set.mem_univ, true_and, he_snd]
      have hmProd : MeasurableSet ((Set.univ : Set (SimpleGraph V)) ×ˢ E') :=
        MeasurableSet.univ.prod (Set.toFinite E').measurableSet
      rw [hpreE, ← Measure.map_apply e.measurable hmProd, hmp.map_eq, Measure.prod_prod,
        measure_univ, one_mul, hcardS]
      exact ih S'

private lemma three_le_card_sq_div_le_booster {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hexp : ∀ X : Finset V, X.card ≤ Fintype.card V / 4 →
      2 * X.card ≤ #(G.externalNeighborFinset X))
    (hGH : G ≤ H) (hnotHam : ¬ H.IsHamiltonian) :
    (((Fintype.card V / 4 + 1) ^ 2 + 1) / 2 : ℕ) ≤ #H.boosterFinset := by
  classical
  have hconnH : H.Connected := hconn.mono hGH
  have hexpH : ∀ X : Finset V, X.card ≤ Fintype.card V / 4 →
      2 * X.card ≤ #(H.externalNeighborFinset X) := fun X hX ↦
    (hexp X hX).trans (Finset.card_le_card (externalNeighborFinset_mono hGH X))
  have hboost := posa_booster_card_ge hcard hconnH hnotHam hexpH
  omega

private lemma card_sq_div_thirtyTwo_le_booster_bound (n : ℕ) :
    (n : ℝ) ^ 2 / 32 ≤ ((((n / 4 + 1) ^ 2 + 1) / 2 : ℕ) : ℝ) := by
  set M : ℕ := ((n / 4 + 1) ^ 2 + 1) / 2
  have hM : (n / 4 + 1) ^ 2 ≤ 2 * M := by omega
  have hM_r : (((n / 4 : ℕ) : ℝ) + 1) ^ 2 ≤ 2 * (M : ℝ) := by exact_mod_cast hM
  have hn_lt : n < 4 * (n / 4 + 1) := Nat.lt_mul_div_succ n (by norm_num)
  have hn_r : (n : ℝ) / 4 < ((n / 4 : ℕ) : ℝ) + 1 := by
    have hn_r' : (n : ℝ) < 4 * (((n / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast hn_lt
    linarith
  have hsq : ((n : ℝ) / 4) ^ 2 ≤ (((n / 4 : ℕ) : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hn_r.le 2
  linarith

/-- **Multi-round Pósa booster sprinkling bound**: if `G` is a connected finite graph on `n ≥ 3`
vertices satisfying `#(G.externalNeighborFinset X) ≥ 2 * #X` for every `X : Finset V` with
`#X ≤ n / 4`, then for every `p : unitInterval`,
`(G(V, p)).real {R | ¬ (G ⊔ R).IsHamiltonian} ≤ (4 * Real.exp (-p * n / 64)) ^ n`. -/
theorem binomialRandom_real_sup_not_isHamiltonian_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hexp : ∀ X : Finset V, X.card ≤ Fintype.card V / 4 →
      2 * X.card ≤ #(G.externalNeighborFinset X))
    (p : unitInterval) :
    (G(V, p)).real {R : SimpleGraph V | ¬ (G ⊔ R).IsHamiltonian} ≤
      (4 * Real.exp (- (p : ℝ) * (Fintype.card V : ℝ) / 64)) ^ Fintype.card V := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  by_cases hp1 : (p : ℝ) = 1
  · have hp_one : p = 1 := Subtype.ext hp1
    have htop : (G ⊔ (⊤ : SimpleGraph V)).IsHamiltonian := by
      rw [sup_top_eq]
      exact isHamiltonian_top (by simpa [n] using hcard : 3 ≤ Fintype.card V)
    have hm_bad : MeasurableSet {R : SimpleGraph V | ¬ (G ⊔ R).IsHamiltonian} :=
      (Set.toFinite _).measurableSet
    rw [hp_one, binomialRandom_one, measureReal_def, Measure.dirac_apply' _ hm_bad,
      Set.indicator_of_notMem (by
        change ¬ ¬ (G ⊔ (⊤ : SimpleGraph V)).IsHamiltonian
        exact not_not.mpr htop)]
    simp only [ENNReal.toReal_zero]
    positivity
  · have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.property.2 hp1
    have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
    have h2n_pos : (0 : ℝ) < (2 * n : ℕ) := by positivity
    let q : unitInterval :=
      ⟨1 - (1 - (p : ℝ)) ^ (((2 * n : ℕ) : ℝ)⁻¹),
        sub_nonneg.mpr (Real.rpow_le_one h1p_pos.le (sub_le_self 1 p.property.1) (by positivity)),
        sub_le_self 1 (Real.rpow_nonneg h1p_pos.le _)⟩
    have h1q_pos : 0 < 1 - (q : ℝ) := by
      have hq_eq : 1 - (q : ℝ) = (1 - (p : ℝ)) ^ (((2 * n : ℕ) : ℝ)⁻¹) := by
        simp only [q]
        ring
      rw [hq_eq]
      exact Real.rpow_pos_of_pos h1p_pos _
    have hp_pow : (1 - (q : ℝ)) ^ (2 * n) = 1 - (p : ℝ) := by
      have hq_eq : 1 - (q : ℝ) = (1 - (p : ℝ)) ^ (((2 * n : ℕ) : ℝ)⁻¹) := by
        simp only [q]
        ring
      rw [hq_eq, ← Real.rpow_natCast, ← Real.rpow_mul h1p_pos.le,
        inv_mul_cancel₀ h2n_pos.ne', Real.rpow_one]
    have hp_eq_sup : p = ⟨1 - (1 - (q : ℝ)) ^ (2 * n),
        sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2) (sub_le_self 1 q.property.1)),
        sub_le_self 1 (pow_nonneg (sub_nonneg.mpr q.property.2) (2 * n))⟩ := by
      ext
      simp only
      linarith
    have hq_ge : (p : ℝ) / (2 * (n : ℝ)) ≤ (q : ℝ) := by
      have hbern := one_add_mul_le_pow (by linarith [q.property.2] : -2 ≤ -(q : ℝ)) (2 * n)
      have h1q : 1 + -(q : ℝ) = 1 - (q : ℝ) := by ring
      rw [h1q, hp_pow] at hbern
      have hmul : (p : ℝ) ≤ (2 * (n : ℝ)) * (q : ℝ) := by
        push_cast at hbern
        linarith
      exact (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mpr hmul
    let μ := Measure.pi fun _ : Fin (2 * n) ↦ G(V, q)
    have hmap : μ.map (fun ω : Fin (2 * n) → SimpleGraph V ↦ Finset.univ.sup ω) = G(V, p) := by
      rw [hp_eq_sup]
      exact binomialRandom_map_finset_sup (2 * n) q
    have hm_bad : MeasurableSet {R : SimpleGraph V | ¬ (G ⊔ R).IsHamiltonian} :=
      (Set.toFinite _).measurableSet
    have hmeas_eq : (G(V, p)).real {R : SimpleGraph V | ¬ (G ⊔ R).IsHamiltonian} =
        μ.real {ω : Fin (2 * n) → SimpleGraph V |
          ¬ (G ⊔ Finset.univ.sup ω).IsHamiltonian} := by
      rw [← hmap, map_measureReal_apply (measurable_finset_sup V (2 * n)) hm_bad]
      rfl
    let B : Fin (2 * n) → Set (Fin (2 * n) → SimpleGraph V) := fun t ↦
      {ω | ¬ (prefixGraph G (2 * n) ω t.val).IsHamiltonian ∧
        ∀ e ∈ (prefixGraph G (2 * n) ω t.val).boosterFinset, e ∉ (ω t).edgeSet}
    let P_S : Finset (Finset (Fin (2 * n))) :=
      (Finset.univ : Finset (Fin (2 * n))).powersetCard n
    have hsub_union : {ω : Fin (2 * n) → SimpleGraph V |
        ¬ (G ⊔ Finset.univ.sup ω).IsHamiltonian} ⊆
        ⋃ S ∈ P_S, ⋂ t ∈ S, B t := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, ← prefixGraph_self G (2 * n) ω] at hω
      let F_bad : Finset (Fin (2 * n)) := Finset.univ.filter fun t : Fin (2 * n) ↦ ω ∈ B t
      have hstep_gain : ∀ t : Fin (2 * n), t ∉ F_bad →
          1 ≤ hamRank (prefixGraph G (2 * n) ω (t.val + 1)) -
            hamRank (prefixGraph G (2 * n) ω t.val) := by
        intro t ht
        have hnotHam_t : ¬ (prefixGraph G (2 * n) ω t.val).IsHamiltonian :=
          fun h ↦ hω (h.mono (prefixGraph_mono G (2 * n) ω (Nat.le_of_lt t.isLt)))
        rw [Finset.mem_filter] at ht
        simp only [Finset.mem_univ, true_and, Set.mem_ofPred_eq, B] at ht
        have ht' := not_and.mp ht hnotHam_t
        push Not at ht'
        obtain ⟨e, he_boost, he_edge⟩ := ht'
        rw [prefixGraph_succ]
        have hgain := hamRank_lt_of_booster hnotHam_t he_boost he_edge
        omega
      have hnot_bad_le : #(Finset.univ \ F_bad) ≤ n := by
        have hle_n : hamRank (prefixGraph G (2 * n) ω (2 * n)) ≤ n :=
          hamRank_le_card (prefixGraph G (2 * n) ω (2 * n))
        have hmono_rank : Monotone fun t : ℕ ↦ hamRank (prefixGraph G (2 * n) ω t) :=
          fun _ _ h12 ↦ hamRank_mono (prefixGraph_mono G (2 * n) ω h12)
        calc #(Finset.univ \ F_bad)
          _ = ∑ _t ∈ Finset.univ \ F_bad, 1 := by simp
          _ ≤ ∑ t ∈ Finset.univ \ F_bad,
                (hamRank (prefixGraph G (2 * n) ω (t.val + 1)) -
                  hamRank (prefixGraph G (2 * n) ω t.val)) :=
              Finset.sum_le_sum fun t ht ↦ hstep_gain t (Finset.mem_sdiff.mp ht).2
          _ ≤ ∑ t : Fin (2 * n),
                (hamRank (prefixGraph G (2 * n) ω (t.val + 1)) -
                  hamRank (prefixGraph G (2 * n) ω t.val)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ = ∑ t ∈ Finset.range (2 * n),
                (hamRank (prefixGraph G (2 * n) ω (t + 1)) -
                  hamRank (prefixGraph G (2 * n) ω t)) :=
              Fin.sum_univ_eq_sum_range
                (fun t ↦ hamRank (prefixGraph G (2 * n) ω (t + 1)) -
                  hamRank (prefixGraph G (2 * n) ω t)) (2 * n)
          _ = hamRank (prefixGraph G (2 * n) ω (2 * n)) -
                hamRank (prefixGraph G (2 * n) ω 0) :=
              Finset.sum_range_tsub hmono_rank (2 * n)
          _ ≤ n := by omega
      have hF_bad_ge : n ≤ #F_bad := by
        have hsum_card : #(Finset.univ \ F_bad) + #F_bad = #(Finset.univ : Finset (Fin (2 * n))) :=
          Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F_bad)
        rw [Finset.card_univ, Fintype.card_fin] at hsum_card
        omega
      obtain ⟨S, hSF, hScard⟩ := Finset.exists_subset_card_eq hF_bad_ge
      refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩) ?_
      exact Set.mem_iInter₂.mpr fun t ht ↦ (Finset.mem_filter.mp (hSF ht)).2
    let M : ℕ := ((n / 4 + 1) ^ 2 + 1) / 2
    have hM : ∀ H : SimpleGraph V, G ≤ H → ¬ H.IsHamiltonian → M ≤ #H.boosterFinset :=
      fun H hGH hnotHam ↦ three_le_card_sq_div_le_booster hcard hconn hexp hGH hnotHam
    have hS_bound : ∀ S ∈ P_S,
        μ.real (⋂ t ∈ S, B t) ≤ ((1 - (q : ℝ)) ^ M) ^ n := by
      intro S hS
      have hScard : #S = n := (Finset.mem_powersetCard.mp hS).2
      have hmeas_S := measure_biInter_badRound_le G q M hM (2 * n) S
      rw [hScard] at hmeas_S
      have hreal_S := ENNReal.toReal_mono (by finiteness) hmeas_S
      rw [← measureReal_def] at hreal_S
      simpa [μ, B] using hreal_S
    have hunion_bound : μ.real {ω : Fin (2 * n) → SimpleGraph V |
        ¬ (G ⊔ Finset.univ.sup ω).IsHamiltonian} ≤
        ((2 * n).choose n : ℝ) * ((1 - (q : ℝ)) ^ M) ^ n := by
      let S_bad : Set (Fin (2 * n) → SimpleGraph V) :=
        {ω : Fin (2 * n) → SimpleGraph V | ¬ (G ⊔ Finset.univ.sup ω).IsHamiltonian}
      calc μ.real S_bad
        _ ≤ μ.real (⋃ S ∈ P_S, ⋂ t ∈ S, B t) :=
            measureReal_mono hsub_union (measure_ne_top μ _)
        _ ≤ ∑ S ∈ P_S, μ.real (⋂ t ∈ S, B t) := measureReal_biUnion_finset_le P_S _
        _ ≤ ∑ _S ∈ P_S, ((1 - (q : ℝ)) ^ M) ^ n := Finset.sum_le_sum hS_bound
        _ = ((2 * n).choose n : ℝ) * ((1 - (q : ℝ)) ^ M) ^ n := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin]
    have hchoose_le : ((2 * n).choose n : ℝ) ≤ (4 : ℝ) ^ n := by
      have hle_sum : (2 * n).choose n ≤ ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (by omega : n < 2 * n + 1))
      rw [Nat.sum_range_choose] at hle_sum
      have hle_r : ((2 * n).choose n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by exact_mod_cast hle_sum
      have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm]
      linarith
    have hexp_step : (1 - (q : ℝ)) ^ M ≤ Real.exp (-(p : ℝ) * (n : ℝ) / 64) := by
      have h1q_exp : 1 - (q : ℝ) ≤ Real.exp (-(q : ℝ)) := by
        linarith [Real.add_one_le_exp (-(q : ℝ))]
      have h1q_pow : (1 - (q : ℝ)) ^ M ≤ Real.exp (-(M : ℝ) * (q : ℝ)) := by
        calc (1 - (q : ℝ)) ^ M
          _ ≤ (Real.exp (-(q : ℝ))) ^ M := pow_le_pow_left₀ h1q_pos.le h1q_exp M
          _ = Real.exp ((M : ℕ) * (-(q : ℝ))) := (exp_natCast_mul M (-(q : ℝ))).symm
          _ = Real.exp (-(M : ℝ) * (q : ℝ)) := by ring_nf
      have hM_ge := card_sq_div_thirtyTwo_le_booster_bound n
      have harg1 : -(M : ℝ) * (q : ℝ) ≤ -((n : ℝ) ^ 2 / 32) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right (neg_le_neg hM_ge) q.property.1
      have harg2 : -((n : ℝ) ^ 2 / 32) * (q : ℝ) ≤
          -((n : ℝ) ^ 2 / 32) * ((p : ℝ) / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonpos_left hq_ge (by linarith [sq_nonneg (n : ℝ)])
      have harg3 : -((n : ℝ) ^ 2 / 32) * ((p : ℝ) / (2 * (n : ℝ))) =
          -(p : ℝ) * (n : ℝ) / 64 := by
        field_simp [hn_rpos.ne']
        ring
      exact h1q_pow.trans (Real.exp_le_exp.mpr (harg1.trans (harg2.trans_eq harg3)))
    have hexp_pow : ((1 - (q : ℝ)) ^ M) ^ n ≤
        (Real.exp (-(p : ℝ) * (n : ℝ) / 64)) ^ n :=
      pow_le_pow_left₀ (pow_nonneg h1q_pos.le M) hexp_step n
    rw [hmeas_eq]
    let S_bad : Set (Fin (2 * n) → SimpleGraph V) :=
      {ω : Fin (2 * n) → SimpleGraph V | ¬ (G ⊔ Finset.univ.sup ω).IsHamiltonian}
    calc μ.real S_bad
      _ ≤ ((2 * n).choose n : ℝ) * ((1 - (q : ℝ)) ^ M) ^ n := hunion_bound
      _ ≤ (4 : ℝ) ^ n * (Real.exp (-(p : ℝ) * (n : ℝ) / 64)) ^ n :=
          mul_le_mul hchoose_le hexp_pow (pow_nonneg (pow_nonneg h1q_pos.le M) n)
            (by positivity)
      _ = (4 * Real.exp (-(p : ℝ) * (n : ℝ) / 64)) ^ n := (mul_pow _ _ n).symm

/-- **Asymptotic Pósa booster sprinkling theorem**: along any sequence of finite graphs `G n`
on `V n` that are eventually connected on `|V n| ≥ 3` vertices and eventually satisfy
`#((G n).externalNeighborFinset X) ≥ 2 * #X` for all `#X ≤ |V n| / 4`, if `(p n : ℝ) * |V n| → ∞`,
then `(G(V n, p n)).real {R | (G n ⊔ R).IsHamiltonian} → 1`. -/
theorem tendsto_binomialRandom_isHamiltonian_sup_of_expander
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n))
    (hcard : ∀ᶠ n in atTop, 3 ≤ Fintype.card (V n))
    (hconn : ∀ᶠ n in atTop, (G n).Connected)
    (hexp : ∀ᶠ n in atTop, ∀ X : Finset (V n),
      X.card ≤ Fintype.card (V n) / 4 → 2 * X.card ≤ #((G n).externalNeighborFinset X))
    (p : ℕ → unitInterval)
    (hp : Tendsto (fun n ↦ (p n : ℝ) * (Fintype.card (V n) : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian})
      atTop (nhds 1) := by
  have hcard_top : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono (fun n ↦ ?_) hp
    simpa using mul_le_of_le_one_left (Nat.cast_nonneg _) (p n).property.2
  have hpow_zero : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ Fintype.card (V n)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hcard_top
  have hnot_zero : Tendsto
      (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | ¬ (G n ⊔ R).IsHamiltonian})
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hpow_zero
    filter_upwards [hcard, hconn, hexp, hp.eventually_ge_atTop (64 * Real.log 8)] with
      n hcn hconnn hexpn hpn
    refine (binomialRandom_real_sup_not_isHamiltonian_le (G n) hcn hconnn hexpn (p n)).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ (Fintype.card (V n))
    have hexp_le : Real.exp (-(p n : ℝ) * (Fintype.card (V n) : ℝ) / 64) ≤ 1 / 8 := by
      calc Real.exp (-(p n : ℝ) * (Fintype.card (V n) : ℝ) / 64)
        _ ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 8 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    linarith
  have hcompl_eq : (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian}) =
      fun n ↦ 1 - (G(V n, p n)).real {R : SimpleGraph (V n) | ¬ (G n ⊔ R).IsHamiltonian} := by
    ext n
    have hset : {R : SimpleGraph (V n) | (G n ⊔ R).IsHamiltonian} =
        ({R : SimpleGraph (V n) | ¬ (G n ⊔ R).IsHamiltonian})ᶜ := by ext R; simp
    rw [hset, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  rw [hcompl_eq]
  simpa using tendsto_const_nhds.sub hnot_zero

end BoosterSprinkling

/-! ### 3. Pósa's 1976 Hamiltonicity Threshold and Nontrivial Witnesses -/

section PosaThresholdAndWitness

private noncomputable def clampUnit (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma coe_clampUnit_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((clampUnit x : unitInterval) : ℝ) = x := by
  simp [clampUnit, min_eq_right hx1, max_eq_right hx0]

/-- **Pósa's 1976 Hamiltonicity threshold for `G(n, p)`**: along any sequence of finite vertex
types `V n` with `Fintype.card (V n) = n`, if eventually
`(Real.log n + 2 * Real.log (Real.log n)) / n ≤ (p n : ℝ)`, then
`(G(V n, p n)).real {R : SimpleGraph (V n) | R.IsHamiltonian} → 1`. -/
theorem tendsto_binomialRandom_isHamiltonian_of_log
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n)
    (p : ℕ → unitInterval)
    (hp : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ))) / (n : ℝ) ≤ (p n : ℝ)) :
    Tendsto (fun n ↦ (G(V n, p n)).real {R : SimpleGraph (V n) | R.IsHamiltonian})
      atTop (nhds 1) := by
  classical
  let L : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  let LL : ℕ → ℝ := fun n ↦ Real.log (L n)
  let p₁ : ℕ → unitInterval := fun n ↦ clampUnit ((L n + (7 / 4 : ℝ) * LL n) / (n : ℝ))
  let p₂ : ℕ → unitInterval := fun n ↦ clampUnit (((1 / 4 : ℝ) * LL n) / (n : ℝ))
  have hL_top : Tendsto L atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL_top : Tendsto LL atTop atTop := tendsto_log_atTop.comp hL_top
  have hlog_div_id : Tendsto (fun u : ℝ ↦ Real.log u * u⁻¹) atTop (nhds 0) := by
    have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp
      tendsto_log_atTop
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
    have hu_pos : 0 < u := by linarith
    simp only [Function.comp_apply, Real.rpow_one, neg_one_mul, Real.exp_neg, Real.exp_log hu_pos]
  have hLL_div_L : Tendsto (fun n : ℕ ↦ LL n * (L n)⁻¹) atTop (nhds 0) :=
    hlog_div_id.comp hL_top
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (L n)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp hL_top |>.congr
      (fun n ↦ (Real.sqrt_eq_rpow (L n)).symm)
  have hlog_sqrt_div : Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt (L n)) * (Real.sqrt (L n))⁻¹)
      atTop (nhds 0) := hlog_div_id.comp hsqrt_top
  have hp₁_eq : ∀ᶠ n in atTop,
      ((p₁ n : unitInterval) : ℝ) = (L n + (7 / 4 : ℝ) * LL n) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 103, hL_top.eventually_ge_atTop 2000,
      (hLL_div_L.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2000)),
      ((tendsto_log_pow_mul_rpow_neg 1 zero_lt_one).eventually_le_const
        (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hL2000 hLL_ratio hL_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_pos : 0 < L n := by linarith
    have hLL_pos : 0 < LL n :=
      lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2000))
        (Real.log_le_log (by norm_num) hL2000)
    have hLL_le : LL n ≤ (1 / 2000 : ℝ) * L n := by
      rwa [← div_eq_mul_inv, div_le_iff₀ hL_pos] at hLL_ratio
    have hL_le_n : L n ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      simpa [L, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hn_pos] using hL_n
    have hx0 : 0 ≤ (L n + (7 / 4 : ℝ) * LL n) / (n : ℝ) := by positivity
    have hx1 : (L n + (7 / 4 : ℝ) * LL n) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith
    exact coe_clampUnit_of_mem hx0 hx1
  have hp₂_eq : ∀ᶠ n in atTop,
      ((p₂ n : unitInterval) : ℝ) = ((1 / 4 : ℝ) * LL n) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 103, hL_top.eventually_ge_atTop 2000,
      (hLL_div_L.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2000)),
      ((tendsto_log_pow_mul_rpow_neg 1 zero_lt_one).eventually_le_const
        (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hL2000 hLL_ratio hL_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_pos : 0 < L n := by linarith
    have hLL_pos : 0 < LL n :=
      lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2000))
        (Real.log_le_log (by norm_num) hL2000)
    have hLL_le : LL n ≤ (1 / 2000 : ℝ) * L n := by
      rwa [← div_eq_mul_inv, div_le_iff₀ hL_pos] at hLL_ratio
    have hL_le_n : L n ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      simpa [L, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hn_pos] using hL_n
    have hx0 : 0 ≤ ((1 / 4 : ℝ) * LL n) / (n : ℝ) := by positivity
    have hx1 : ((1 / 4 : ℝ) * LL n) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith
    exact coe_clampUnit_of_mem hx0 hx1
  let Good : ∀ n, Set (SimpleGraph (V n)) := fun n ↦
    {G : SimpleGraph (V n) |
      (∀ v : V n, 2 ≤ G.degree v) ∧
      (∀ u v : V n, u ≠ v → G.degree u ≤ 100 → G.degree v ≤ 100 →
        ¬ G.Adj u v ∧ ∀ w : V n, ¬ (G.Adj u w ∧ G.Adj v w)) ∧
      (∀ x ∈ Finset.Icc 1 (Nat.floor (25 * Real.sqrt (L n))),
        ∀ y ∈ Finset.range (2 * x),
        ∀ X ∈ (Finset.univ : Finset (V n)).powersetCard x,
        ∀ N ∈ ((Finset.univ : Finset (V n)).powersetCard y).filter (Disjoint X),
          G ∉ smallSetBadEvent 50 X N) ∧
      (∀ x ∈ Finset.Icc (Nat.ceil (25 * Real.sqrt (L n)))
          (Nat.floor (9 * (n : ℝ) / L n)),
        ∀ X ∈ (Finset.univ : Finset (V n)).powersetCard x,
          ¬ (#(G.externalNeighborFinset X) ≤ 2 * x)) ∧
      (∀ X ∈ (Finset.univ : Finset (V n)).powerset.filter
          (fun X ↦ 9 * (n : ℝ) / L n ≤ (#X : ℝ)),
        ∀ Y ∈ (Finset.univ : Finset (V n)).powerset.filter
          (fun Y ↦ Disjoint X Y ∧ (n : ℝ) / 4 ≤ (#Y : ℝ)),
          ∃ a ∈ X, ∃ b ∈ Y, G.Adj a b)}
  have hGood_compl_zero : Tendsto (fun n ↦ (G(V n, p₁ n)).real (Good n)ᶜ) atTop (nhds 0) := by
    let b1 : ℕ → ℝ := fun n ↦ 12 * (L n) ^ (-(3 / 4 : ℝ))
    let b2 : ℕ → ℝ := fun n ↦
      (2 * (101 * (2 : ℝ) ^ 203) ^ 2 * (L n) ^ 201 +
        4 * (101 * (2 : ℝ) ^ 203) ^ 2 * (L n) ^ 202) * (n : ℝ)⁻¹
    let b3 : ℕ → ℝ := fun n ↦ 5000 * (L n) ^ 2 * (n : ℝ) ^ (-40 : ℤ)
    let b4 : ℕ → ℝ := fun n ↦
      2 * (1 / 2 : ℝ) ^ (Nat.ceil (25 * Real.sqrt (L n))) +
        2 * (1 / 2 : ℝ) ^ (Nat.floor ((n : ℝ) / (L n) ^ 2) + 1)
    let b5 : ℕ → ℝ := fun n ↦ (4 * Real.exp (-(9 / 4 : ℝ))) ^ n
    have hb1 : Tendsto b1 atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hL_top
      simpa [b1] using tendsto_const_nhds.mul h
    have hb2 : Tendsto b2 atTop (nhds 0) := by
      have h201 : Tendsto (fun n : ℕ ↦ (L n) ^ 201 * (n : ℝ)⁻¹) atTop (nhds 0) := by
        simpa [L, Real.rpow_neg_one] using tendsto_log_pow_mul_rpow_neg 201 zero_lt_one
      have h202 : Tendsto (fun n : ℕ ↦ (L n) ^ 202 * (n : ℝ)⁻¹) atTop (nhds 0) := by
        simpa [L, Real.rpow_neg_one] using tendsto_log_pow_mul_rpow_neg 202 zero_lt_one
      have hsum : Tendsto
          (fun n : ℕ ↦ 2 * (101 * (2 : ℝ) ^ 203) ^ 2 * ((L n) ^ 201 * (n : ℝ)⁻¹) +
            4 * (101 * (2 : ℝ) ^ 203) ^ 2 * ((L n) ^ 202 * (n : ℝ)⁻¹)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul h201).add (tendsto_const_nhds.mul h202)
      refine hsum.congr fun n ↦ ?_
      dsimp [b2]
      ring
    have hb3 : Tendsto b3 atTop (nhds 0) := by
      have h40 := tendsto_log_pow_mul_rpow_neg 2 (by norm_num : (0 : ℝ) < 40)
      have hz : (fun n : ℕ ↦ (L n) ^ 2 * (n : ℝ) ^ (-40 : ℝ)) =
          fun n : ℕ ↦ (L n) ^ 2 * (n : ℝ) ^ (-40 : ℤ) := by
        funext n
        norm_cast
      rw [hz] at h40
      have h40' := (tendsto_const_nhds (x := (5000 : ℝ))).mul h40
      simpa [b3, L, mul_assoc] using h40'
    have hb4 : Tendsto b4 atTop (nhds 0) := by
      have hceil_top : Tendsto (fun n : ℕ ↦ Nat.ceil (25 * Real.sqrt (L n))) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro K
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 25) hsqrt_top) (K : ℝ)
        exact ⟨N, fun n hn ↦ Nat.cast_le.mp ((hN n hn).trans (Nat.le_ceil _))⟩
      have hxmid_top : Tendsto
          (fun n : ℕ ↦ Nat.floor ((n : ℝ) / (L n) ^ 2) + 1) atTop atTop := by
        have hdiv_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / (L n) ^ 2) atTop atTop := by
          have hinv0 := tendsto_log_pow_mul_rpow_neg 2 zero_lt_one
          have hpos_ev : ∀ᶠ n : ℕ in atTop, (L n) ^ 2 * (n : ℝ) ^ (-1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
            filter_upwards [eventually_ge_atTop 2] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hL_pos : 0 < L n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            rw [Set.mem_Ioi]
            positivity
          have hinv_top := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hinv0 hpos_ev).inv_tendsto_nhdsGT_zero
          refine hinv_top.congr' ?_
          filter_upwards [eventually_ge_atTop 2] with n _
          change ((L n) ^ 2 * (n : ℝ) ^ (-1 : ℝ))⁻¹ = (n : ℝ) / (L n) ^ 2
          rw [Real.rpow_neg_one, mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
        rw [tendsto_atTop_atTop]
        intro K
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hdiv_top (K : ℝ)
        exact ⟨N, fun n hn ↦ (Nat.le_floor (hN n hn)).trans (Nat.le_succ _)⟩
      have hp1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (Nat.ceil (25 * Real.sqrt (L n))))
          atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hceil_top
      have hp2 : Tendsto
          (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (Nat.floor ((n : ℝ) / (L n) ^ 2) + 1))
          atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hxmid_top
      simpa [b4] using (tendsto_const_nhds.mul hp1).add (tendsto_const_nhds.mul hp2)
    have hb5 : Tendsto b5 atTop (nhds 0) := by
      have hlt1 : 4 * Real.exp (-(9 / 4 : ℝ)) < 1 := by
        have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hpow : (4 : ℝ) ^ 4 < (Real.exp (9 / 4 : ℝ)) ^ 4 := by
          calc (4 : ℝ) ^ 4 = (2 : ℝ) ^ 8 := by norm_num
            _ < (2 : ℝ) ^ 9 := by norm_num
            _ < (Real.exp 1) ^ 9 := pow_lt_pow_left₀ hexp1 (by norm_num) (by decide : 9 ≠ 0)
            _ = Real.exp 9 := by
                rw [← exp_natCast_mul]
                norm_num
            _ = Real.exp ((4 : ℕ) * (9 / 4 : ℝ)) := by
                congr 1
                norm_num
            _ = (Real.exp (9 / 4 : ℝ)) ^ 4 := exp_natCast_mul 4 (9 / 4 : ℝ)
        have h4lt : (4 : ℝ) < Real.exp (9 / 4 : ℝ) :=
          lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le hpow
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
        exact h4lt
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1
    have hsum_zero : Tendsto (fun n ↦ b1 n + b2 n + b3 n + b4 n + b5 n) atTop (nhds 0) := by
      simpa using (((hb1.add hb2).add hb3).add hb4).add hb5
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
    filter_upwards [eventually_ge_atTop 103, hp₁_eq,
      hL_top.eventually_ge_atTop 11250,
      hL_top.eventually_ge_atTop ((2 * Real.exp 7 / 25) ^ 4),
      (hLL_div_L.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2000)),
      (hlog_sqrt_div.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 60)),
      ((tendsto_log_pow_mul_rpow_neg 1 zero_lt_one).eventually_le_const
        (by norm_num : (0 : ℝ) < 1 / 4)),
      ((tendsto_log_pow_mul_rpow_neg 2 zero_lt_one).eventually_le_const
        (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by norm_num : (0 : ℝ) < 3750)))] with
      n hn hp1n hL11250 hL_ge hLL_ratio hsqrt_ratio hL_n hL2_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_pos : 0 < L n := by linarith
    have hL_3000 : 3000 ≤ L n := by linarith
    have hL_1 : 1 ≤ L n := by linarith
    have hLL_pos : 0 < LL n :=
      lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 3000))
        (Real.log_le_log (by norm_num) hL_3000)
    have hLL_le : LL n ≤ (1 / 2000 : ℝ) * L n := by
      rwa [← div_eq_mul_inv, div_le_iff₀ hL_pos] at hLL_ratio
    have hL_le_n : L n ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      simpa [L, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hn_pos] using hL_n
    have hp1_mul : (n : ℝ) * ((p₁ n : unitInterval) : ℝ) = L n + (7 / 4 : ℝ) * LL n := by
      rw [hp1n]
      field_simp [hn_pos.ne']
    have hp_lo_full : L n + (7 / 4 : ℝ) * LL n ≤ (n : ℝ) * ((p₁ n : unitInterval) : ℝ) := by
      linarith
    have hp_lo : L n ≤ (n : ℝ) * ((p₁ n : unitInterval) : ℝ) := by linarith
    have hp_hi_mul : (n : ℝ) * ((p₁ n : unitInterval) : ℝ) ≤ 2 * L n := by linarith
    have hp_hi_div : ((p₁ n : unitInterval) : ℝ) ≤ 2 * L n / (n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith)
    have hp_half : ((p₁ n : unitInterval) : ℝ) ≤ 1 / 2 := by
      calc ((p₁ n : unitInterval) : ℝ) ≤ 2 * L n / (n : ℝ) := hp_hi_div
        _ ≤ 2 * ((1 / 4 : ℝ) * (n : ℝ)) / (n : ℝ) := by gcongr
        _ = 1 / 2 := by
            field_simp [hn_pos.ne']
            ring
    have hL_quad : 3750 * (L n) ^ 2 / (n : ℝ) ≤ Real.log 2 := by
      have h1 : (L n) ^ 2 * (n : ℝ)⁻¹ ≤ Real.log 2 / 3750 := by
        simpa [L, Real.rpow_neg_one] using hL2_n
      calc 3750 * (L n) ^ 2 / (n : ℝ) = 3750 * ((L n) ^ 2 * (n : ℝ)⁻¹) := by ring
        _ ≤ 3750 * (Real.log 2 / 3750) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = Real.log 2 := by ring
    have hL_log : 100 * Real.sqrt (L n) * Real.log (11250 * (L n) ^ 2) ≤ 10 * L n := by
      have hsqrt_pos : 0 < Real.sqrt (L n) := Real.sqrt_pos.mpr hL_pos
      have h11250 : 11250 * (L n) ^ 2 ≤ (L n) ^ 3 := by nlinarith
      have hlog3 : Real.log (11250 * (L n) ^ 2) ≤ 3 * LL n := by
        calc Real.log (11250 * (L n) ^ 2)
          _ ≤ Real.log ((L n) ^ 3) := Real.log_le_log (by positivity) h11250
          _ = ((3 : ℕ) : ℝ) * LL n := Real.log_pow (L n) 3
          _ = 3 * LL n := by norm_num
      have hLL_sqrt : LL n = 2 * Real.log (Real.sqrt (L n)) := by
        have hsq : (Real.sqrt (L n)) ^ 2 = L n := Real.sq_sqrt hL_pos.le
        calc LL n = Real.log ((Real.sqrt (L n)) ^ 2) := by rw [hsq]
          _ = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (L n)) := Real.log_pow (Real.sqrt (L n)) 2
          _ = 2 * Real.log (Real.sqrt (L n)) := by norm_num
      have h60 : 30 * LL n ≤ Real.sqrt (L n) := by
        rw [hLL_sqrt]
        have h1 : Real.log (Real.sqrt (L n)) ≤ (1 / 60 : ℝ) * Real.sqrt (L n) := by
          rwa [← div_eq_mul_inv, div_le_iff₀ hsqrt_pos] at hsqrt_ratio
        linarith
      calc 100 * Real.sqrt (L n) * Real.log (11250 * (L n) ^ 2)
        _ ≤ 100 * Real.sqrt (L n) * (3 * LL n) := by gcongr
        _ = 10 * Real.sqrt (L n) * (30 * LL n) := by ring
        _ ≤ 10 * Real.sqrt (L n) * Real.sqrt (L n) := by gcongr
        _ = 10 * (Real.sqrt (L n)) ^ 2 := by ring
        _ = 10 * L n := by rw [Real.sq_sqrt hL_pos.le]
    let E1 : Set (SimpleGraph (V n)) :=
      {G : SimpleGraph (V n) | ∃ v : V n, G.degree v < 2}
    let E2 : Set (SimpleGraph (V n)) :=
      {G : SimpleGraph (V n) | ∃ u v : V n, u ≠ v ∧ (G.degree u ≤ 100 ∧ G.degree v ≤ 100) ∧
        (G.Adj u v ∨ ∃ w : V n, G.Adj u w ∧ G.Adj v w)}
    let E3 : Set (SimpleGraph (V n)) :=
      ⋃ x ∈ Finset.Icc 1 (Nat.floor (25 * Real.sqrt (L n))),
        ⋃ y ∈ Finset.range (2 * x),
          ⋃ X ∈ (Finset.univ : Finset (V n)).powersetCard x,
            ⋃ N ∈ ((Finset.univ : Finset (V n)).powersetCard y).filter (Disjoint X),
              smallSetBadEvent 50 X N
    let E4 : Set (SimpleGraph (V n)) :=
      ⋃ x ∈ Finset.Icc (Nat.ceil (25 * Real.sqrt (L n)))
          (Nat.floor (9 * (n : ℝ) / L n)),
        ⋃ X ∈ (Finset.univ : Finset (V n)).powersetCard x,
          {G : SimpleGraph (V n) | #(G.externalNeighborFinset X) ≤ 2 * x}
    let E5 : Set (SimpleGraph (V n)) :=
      ⋃ X ∈ (Finset.univ : Finset (V n)).powerset.filter
          (fun X ↦ 9 * (n : ℝ) / L n ≤ (#X : ℝ)),
        ⋃ Y ∈ (Finset.univ : Finset (V n)).powerset.filter
          (fun Y ↦ Disjoint X Y ∧ (n : ℝ) / 4 ≤ (#Y : ℝ)),
          {G : SimpleGraph (V n) | ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b}
    have hcompl_sub : (Good n)ᶜ ⊆ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
      intro G hG
      by_cases h1 : ∃ v : V n, G.degree v < 2
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · by_cases h2 : ∃ u v : V n, u ≠ v ∧ (G.degree u ≤ 100 ∧ G.degree v ≤ 100) ∧
            (G.Adj u v ∨ ∃ w : V n, G.Adj u w ∧ G.Adj v w)
        · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
        · by_cases h3 : G ∈ E3
          · exact Or.inl (Or.inl (Or.inr h3))
          · by_cases h4 : G ∈ E4
            · exact Or.inl (Or.inr h4)
            · refine Or.inr ?_
              by_contra h5
              apply hG
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · push Not at h1
                exact h1
              · intro u v huv hdu hdv
                refine ⟨fun hadj ↦ h2 ⟨u, v, huv, ⟨hdu, hdv⟩, Or.inl hadj⟩,
                  fun w ⟨huw, hvw⟩ ↦ h2 ⟨u, v, huv, ⟨hdu, hdv⟩, Or.inr ⟨w, huw, hvw⟩⟩⟩
              · intro x hx y hy X hX N hN hbad
                exact h3 (Set.mem_biUnion hx (Set.mem_biUnion hy
                  (Set.mem_biUnion hX (Set.mem_biUnion hN hbad))))
              · intro x hx X hX hle
                exact h4 (Set.mem_biUnion hx (Set.mem_biUnion hX hle))
              · intro X hX Y hY
                by_contra hnot
                push Not at hnot
                exact h5 (Set.mem_biUnion hX (Set.mem_biUnion hY hnot))
    have hE1 : (G(V n, p₁ n)).real E1 ≤ b1 n := by
      have hE1_eq : E1 = {G : SimpleGraph (V n) | ∃ v : V n, (G.neighborSet v).ncard < 2} := by
        ext G
        simp [E1, SimpleGraph.ncard_neighborSet]
      have h := binomialRandom_real_minDegree_lt_two_le (V := V n) (p₁ n) (7 / 4) 2
        (by rw [hcard n]; omega) hp_half (by simpa [hcard n] using hp_hi_mul)
        (by simpa [hcard n] using hp_lo_full) (by simpa [hcard n] using hL_1)
      rw [hE1_eq]
      refine h.trans ?_
      have hpow_eq : (Real.log (Fintype.card (V n) : ℝ)) ^ (1 - (7 / 4 : ℝ)) =
          (L n) ^ (-(3 / 4 : ℝ)) := by
        rw [hcard n]
        dsimp [L]
        norm_num
      rw [hpow_eq]
      dsimp [b1]
      gcongr
      norm_num
    have hE2 : (G(V n, p₁ n)).real E2 ≤ b2 n := by
      have hE2_eq : E2 = {G : SimpleGraph (V n) |
          ∃ u v : V n, u ≠ v ∧
            ((G.neighborSet u).ncard ≤ 100 ∧ (G.neighborSet v).ncard ≤ 100) ∧
            (G.Adj u v ∨ ∃ w : V n, G.Adj u w ∧ G.Adj v w)} := by
        ext G
        simp [E2, SimpleGraph.ncard_neighborSet]
      have h := binomialRandom_real_close_lowDegree_le (V := V n) (p₁ n) 100 2
        (by rw [hcard n]; omega) hp_half (by simpa [hcard n] using hp_hi_mul)
        (by simpa [hcard n] using hp_lo) (by simpa [hcard n] using hL_1)
      rw [hE2_eq]
      refine h.trans_eq ?_
      have hbase : ((100 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 100 * (2 : ℝ) ^ (100 + 3) =
          101 * (2 : ℝ) ^ 203 := by
        rw [show ((100 + 1 : ℕ) : ℝ) = 101 by norm_num, mul_assoc, ← pow_add]
      have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hcard n, hbase, h2sq]
    have hE3 : (G(V n, p₁ n)).real E3 ≤ b3 n := by
      have h := binomialRandom_real_smallSet_nonExpander_le (V := V n) (p₁ n) 50 2 25 2 10
        (by norm_num) (by norm_num) (by simpa [hcard n] using hp_hi_div)
        (by simpa [hcard n] using hp_lo) (by simpa [hcard n] using hL_1)
        (by rw [hcard n]; norm_num; exact hL_quad)
        (by rw [hcard n]; norm_num; exact hL_log)
      have hpow_neg40 : (n : ℝ) ^ ((10 : ℝ) - ((50 : ℕ) : ℝ)) = (n : ℝ) ^ (-40 : ℤ) := by
        rw [show (10 : ℝ) - ((50 : ℕ) : ℝ) = ((-40 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      calc (G(V n, p₁ n)).real E3
        _ ≤ 2 * ((2 : ℕ) : ℝ) * (25 : ℝ) ^ 2 * Real.log (Fintype.card (V n) : ℝ) *
              (Fintype.card (V n) : ℝ) ^ ((10 : ℝ) - ((50 : ℕ) : ℝ)) := by
            simpa [E3, hcard n, L] using h
        _ = 2500 * L n * (n : ℝ) ^ (-40 : ℤ) := by
            rw [hcard n, hpow_neg40]
            dsimp [L]
            norm_num
        _ ≤ 5000 * (L n) ^ 2 * (n : ℝ) ^ (-40 : ℤ) := by
            have hL_sq : L n ≤ (L n) ^ 2 := by
              simpa [sq] using mul_le_mul_of_nonneg_left hL_1 (by linarith : 0 ≤ L n)
            have h1 : 2500 * L n ≤ 5000 * (L n) ^ 2 := by linarith
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hE4 : (G(V n, p₁ n)).real E4 ≤ b4 n := by
      have h := binomialRandom_real_mediumSet_nonExpander_le (V := V n) (p₁ n)
        (by simpa [hcard n] using hp_hi_div) (by simpa [hcard n] using hp_lo_full)
        (by simpa [hcard n] using hL_ge) (by simpa [hcard n] using hL_3000)
        (by simpa [hcard n] using hLL_le)
      simpa [E4, b4, hcard n, L] using h
    have hE5 : (G(V n, p₁ n)).real E5 ≤ b5 n := by
      have h := binomialRandom_real_largeCut_empty_le (V := V n) (p₁ n)
        (by rw [hcard n]; omega) (by simpa [hcard n] using hL_pos)
        (by simpa [hcard n] using hp_lo)
      simpa [E5, b5, hcard n, L] using h
    calc (G(V n, p₁ n)).real (Good n)ᶜ
      _ ≤ (G(V n, p₁ n)).real (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ (G(V n, p₁ n)).real (E1 ∪ E2 ∪ E3 ∪ E4) + (G(V n, p₁ n)).real E5 :=
          measureReal_union_le _ _
      _ ≤ (G(V n, p₁ n)).real (E1 ∪ E2 ∪ E3) + (G(V n, p₁ n)).real E4 +
            (G(V n, p₁ n)).real E5 := by
          gcongr
          exact measureReal_union_le _ _
      _ ≤ (G(V n, p₁ n)).real (E1 ∪ E2) + (G(V n, p₁ n)).real E3 +
            (G(V n, p₁ n)).real E4 + (G(V n, p₁ n)).real E5 := by
          gcongr
          exact measureReal_union_le _ _
      _ ≤ (G(V n, p₁ n)).real E1 + (G(V n, p₁ n)).real E2 + (G(V n, p₁ n)).real E3 +
            (G(V n, p₁ n)).real E4 + (G(V n, p₁ n)).real E5 := by
          gcongr
          exact measureReal_union_le _ _
      _ ≤ b1 n + b2 n + b3 n + b4 n + b5 n := by gcongr
  let ε : ℕ → ℝ := fun n ↦
    (4 * Real.exp (-((p₂ n : unitInterval) : ℝ) * (n : ℝ) / 64)) ^ n
  have hε_zero : Tendsto ε atTop (nhds 0) := by
    have hp2_mul_top : Tendsto (fun n : ℕ ↦ ((p₂ n : unitInterval) : ℝ) * (n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * LL n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) hLL_top
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hp₂_eq] with n hn hp2n
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [hp2n]
      field_simp [hn_pos.ne']
    have hpow_zero : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hpow_zero
    filter_upwards [hp2_mul_top.eventually_ge_atTop (64 * Real.log 8)] with n hn
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have hexp_le : Real.exp (-((p₂ n : unitInterval) : ℝ) * (n : ℝ) / 64) ≤ 1 / 8 := by
      calc Real.exp (-((p₂ n : unitInterval) : ℝ) * (n : ℝ) / 64)
        _ ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 8 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    linarith
  have hsup_not_zero : Tendsto
      (fun n ↦ (G(V n, unitIntervalSup (p₁ n) (p₂ n))).real
        {R : SimpleGraph (V n) | ¬ R.IsHamiltonian})
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa using hGood_compl_zero.add hε_zero)
    filter_upwards [eventually_ge_atTop 103, hL_top.eventually_ge_atTop 36] with n hn hL36
    let μ := (G(V n, p₁ n)).prod (G(V n, p₂ n))
    let S_bad : Set (SimpleGraph (V n) × SimpleGraph (V n)) :=
      {x | ¬ (x.1 ⊔ x.2).IsHamiltonian}
    have hmS : MeasurableSet S_bad := (Set.toFinite S_bad).measurableSet
    have hmap_eq : (G(V n, unitIntervalSup (p₁ n) (p₂ n))).real
        {R : SimpleGraph (V n) | ¬ R.IsHamiltonian} = μ.real S_bad := by
      rw [← binomialRandom_map_sup (p₁ n) (p₂ n),
        map_measureReal_apply (measurable_sup_pair (V n)) (Set.toFinite _).measurableSet]
      rfl
    have hslice : ∀ R₁ : SimpleGraph (V n),
        G(V n, p₂ n) (Prod.mk R₁ ⁻¹' S_bad) ≤
          (Good n)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) R₁ + ENNReal.ofReal (ε n) := by
      intro R₁
      by_cases hR₁ : R₁ ∈ Good n
      · obtain ⟨hdeg, hdist, hdense, hmed, hcut⟩ := hR₁
        have hce := connected_and_expander_of_good R₁ (by rw [hcard n]; omega)
          (by simpa [hcard n, L] using hL36) hdeg hdist (by simpa [hcard n, L] using hdense)
          (by simpa [hcard n, L] using hmed) (by simpa [hcard n, L] using hcut)
        have hspr := binomialRandom_real_sup_not_isHamiltonian_le R₁
          (by rw [hcard n]; omega) hce.1 hce.2 (p₂ n)
        have hspr' : (G(V n, p₂ n)).real (Prod.mk R₁ ⁻¹' S_bad) ≤ ε n := by
          simpa [S_bad, ε, hcard n] using hspr
        have henn : G(V n, p₂ n) (Prod.mk R₁ ⁻¹' S_bad) ≤ ENNReal.ofReal (ε n) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (G(V n, p₂ n)) (Prod.mk R₁ ⁻¹' S_bad))]
          exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hspr')
        exact henn.trans le_add_self
      · have hle1 : G(V n, p₂ n) (Prod.mk R₁ ⁻¹' S_bad) ≤ 1 := prob_le_one
        rw [Set.indicator_of_mem hR₁ _]
        exact hle1.trans le_self_add
    have hmeas_le : μ S_bad ≤ G(V n, p₁ n) (Good n)ᶜ + ENNReal.ofReal (ε n) := by
      rw [Measure.prod_apply hmS]
      calc ∫⁻ R₁, G(V n, p₂ n) (Prod.mk R₁ ⁻¹' S_bad) ∂G(V n, p₁ n)
        _ ≤ ∫⁻ R₁, ((Good n)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) R₁ + ENNReal.ofReal (ε n))
              ∂G(V n, p₁ n) := lintegral_mono hslice
        _ = (∫⁻ R₁, (Good n)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) R₁ ∂G(V n, p₁ n)) +
              ∫⁻ _R₁, ENNReal.ofReal (ε n) ∂G(V n, p₁ n) :=
            lintegral_add_right _ measurable_const
        _ = G(V n, p₁ n) (Good n)ᶜ + ENNReal.ofReal (ε n) := by
            rw [lintegral_indicator_const (Set.toFinite _).measurableSet, one_mul,
              lintegral_const, measure_univ, mul_one]
    rw [hmap_eq, measureReal_def]
    calc (μ S_bad).toReal
      _ ≤ (G(V n, p₁ n) (Good n)ᶜ + ENNReal.ofReal (ε n)).toReal :=
          ENNReal.toReal_mono (by finiteness) hmeas_le
      _ = (G(V n, p₁ n)).real (Good n)ᶜ + ε n := by
          rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have hsup_one : Tendsto
      (fun n ↦ (G(V n, unitIntervalSup (p₁ n) (p₂ n))).real
        {R : SimpleGraph (V n) | R.IsHamiltonian})
      atTop (nhds 1) := by
    have hcompl_eq : (fun n ↦ (G(V n, unitIntervalSup (p₁ n) (p₂ n))).real
          {R : SimpleGraph (V n) | R.IsHamiltonian}) =
        fun n ↦ 1 - (G(V n, unitIntervalSup (p₁ n) (p₂ n))).real
          {R : SimpleGraph (V n) | ¬ R.IsHamiltonian} := by
      ext n
      have hset : {R : SimpleGraph (V n) | R.IsHamiltonian} =
          ({R : SimpleGraph (V n) | ¬ R.IsHamiltonian})ᶜ := by ext R; simp
      rw [hset, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    rw [hcompl_eq]
    simpa using tendsto_const_nhds.sub hsup_not_zero
  have hle_p : ∀ᶠ n in atTop,
      (G(V n, unitIntervalSup (p₁ n) (p₂ n))).real {R : SimpleGraph (V n) | R.IsHamiltonian} ≤
        (G(V n, p n)).real {R : SimpleGraph (V n) | R.IsHamiltonian} := by
    filter_upwards [eventually_ge_atTop 1, hp₁_eq, hp₂_eq, hp] with n hn hp1n hp2n hpn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsup_le : unitIntervalSup (p₁ n) (p₂ n) ≤ p n := by
      change ((unitIntervalSup (p₁ n) (p₂ n) : unitInterval) : ℝ) ≤ (p n : ℝ)
      rw [coe_unitIntervalSup, hp1n, hp2n]
      have hprod_nn : 0 ≤ ((L n + (7 / 4 : ℝ) * LL n) / (n : ℝ)) *
          (((1 / 4 : ℝ) * LL n) / (n : ℝ)) := by
        rw [← hp1n, ← hp2n]
        exact mul_nonneg (p₁ n).property.1 (p₂ n).property.1
      have hadd : (L n + (7 / 4 : ℝ) * LL n) / (n : ℝ) + ((1 / 4 : ℝ) * LL n) / (n : ℝ) =
          (Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ))) / (n : ℝ) := by
        dsimp [L, LL]
        ring
      linarith
    exact binomialRandom_real_mono_of_isUpperSet
      (A := {R : SimpleGraph (V n) | R.IsHamiltonian})
      (fun _ _ hle hHam ↦ hHam.mono hle) hsup_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsup_one tendsto_const_nhds hle_p
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **Concrete nontrivial finite witnesses for Pósa booster sprinkling**:
1. On `Fin 2 ⊕ Fin 3` (`5` vertices), `completeBipartiteGraph (Fin 2) (Fin 3)` is connected,
   **non-Hamiltonian**, satisfies the `5 / 4 = 1` external-neighborhood `2`-expansion condition,
   and at interior edge probability `p = 1 / 2` has strictly positive residual non-Hamiltonian
   probability bounded above by `(4 * Real.exp (-p * 5 / 64)) ^ 5`.
2. On `Fin 50 ⊕ Fin 50` (`100` vertices), `completeBipartiteGraph (Fin 50) (Fin 50)` is connected,
   satisfies the `100 / 4 = 25` external-neighborhood `2`-expansion condition, and at interior
   edge probability `p = 9 / 10` satisfies
   `(4 * Real.exp (-p * 100 / 64)) ^ 100 < 1`. -/
theorem exists_nontrivial_posa_sprinkling_witness :
    ∃ (V₅ : Type) (_ : Fintype V₅) (_ : DecidableEq V₅) (_ : Nontrivial V₅)
      (G₅ : SimpleGraph V₅) (_ : DecidableRel G₅.Adj) (p₅ : unitInterval)
      (V₁₀₀ : Type) (_ : Fintype V₁₀₀) (_ : DecidableEq V₁₀₀) (_ : Nontrivial V₁₀₀)
      (G₁₀₀ : SimpleGraph V₁₀₀) (_ : DecidableRel G₁₀₀.Adj) (p₁₀₀ : unitInterval),
      ¬ G₅.IsHamiltonian ∧
      0 < (G(V₅, p₅)).real {R : SimpleGraph V₅ | ¬ (G₅ ⊔ R).IsHamiltonian} ∧
      (G(V₅, p₅)).real {R : SimpleGraph V₅ | ¬ (G₅ ⊔ R).IsHamiltonian} ≤
        (4 * Real.exp (-(p₅ : ℝ) * (Fintype.card V₅ : ℝ) / 64)) ^ Fintype.card V₅ ∧
      (G(V₁₀₀, p₁₀₀)).real {R : SimpleGraph V₁₀₀ | ¬ (G₁₀₀ ⊔ R).IsHamiltonian} ≤
        (4 * Real.exp (-(p₁₀₀ : ℝ) * (Fintype.card V₁₀₀ : ℝ) / 64)) ^ Fintype.card V₁₀₀ ∧
      (4 * Real.exp (-(p₁₀₀ : ℝ) * (Fintype.card V₁₀₀ : ℝ) / 64)) ^ Fintype.card V₁₀₀ < 1 := by
  classical
  let V₅ := Fin 2 ⊕ Fin 3
  let G₅ : SimpleGraph V₅ := completeBipartiteGraph (Fin 2) (Fin 3)
  let p₅ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hconn₅ : G₅.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inl 0, fun x ↦ ?_⟩
    have hadj0 : G₅.Adj (Sum.inl 0) (Sum.inr 0) := by simp [G₅]
    rcases x with i | j
    · exact hadj0.reachable.trans (by simp [G₅] : G₅.Adj (Sum.inr 0) (Sum.inl i)).reachable
    · exact (by simp [G₅] : G₅.Adj (Sum.inl 0) (Sum.inr j)).reachable
  have hnotHam₅ : ¬ G₅.IsHamiltonian := by
    let S : Finset V₅ := Finset.univ.image Sum.inr
    let T : Finset V₅ := Finset.univ.image Sum.inl
    refine not_isHamiltonian_of_neighbor_subset (by simp [V₅]) (S := S) (T := T)
      ⟨Sum.inr 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ ?_ (Or.inl ?_)
    · rintro x hx y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rcases y with i | j'
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · simp [G₅] at hy
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]; simp
  have hexp₅ : ∀ X : Finset V₅,
      X.card ≤ Fintype.card V₅ / 4 → 2 * X.card ≤ #(G₅.externalNeighborFinset X) := by
    intro X hX
    have hcard5 : Fintype.card V₅ = 5 := by simp [V₅]
    rw [hcard5] at hX
    rcases Nat.eq_zero_or_pos #X with hx0 | hx1
    · rw [hx0]; simp
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : #X = 1)
      rcases x with i | j
      · have hsub : (Finset.univ : Finset (Fin 3)).image Sum.inr ⊆
            G₅.externalNeighborFinset {Sum.inl i} := by
          rintro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact G₅.mem_externalNeighborFinset_iff.mpr
            ⟨by simp, Sum.inl i, Finset.mem_singleton_self _, by simp [G₅]⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
          at hle
        omega
      · have hsub : (Finset.univ : Finset (Fin 2)).image Sum.inl ⊆
            G₅.externalNeighborFinset {Sum.inr j} := by
          rintro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact G₅.mem_externalNeighborFinset_iff.mpr
            ⟨by simp, Sum.inr j, Finset.mem_singleton_self _, by simp [G₅]⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
          at hle
        omega
  have hpos₅ : 0 < (G(V₅, p₅)).real {R : SimpleGraph V₅ | ¬ (G₅ ⊔ R).IsHamiltonian} := by
    have hbot_mem : (⊥ : SimpleGraph V₅) ∈ {R : SimpleGraph V₅ | ¬ (G₅ ⊔ R).IsHamiltonian} := by
      simpa using hnotHam₅
    have hmono := measureReal_mono (Set.singleton_subset_iff.mpr hbot_mem)
      (measure_ne_top (G(V₅, p₅)) _)
    rw [binomialRandom_real_singleton] at hmono
    have hp5_pos : (0 : ℝ) < (p₅ : ℝ) := by simp [p₅]
    have h1p5_pos : (0 : ℝ) < 1 - (p₅ : ℝ) := by simp [p₅]; norm_num
    linarith [mul_pos (pow_pos hp5_pos (⊥ : SimpleGraph V₅).edgeSet.ncard)
      (pow_pos h1p5_pos ((Fintype.card V₅).choose 2 - (⊥ : SimpleGraph V₅).edgeSet.ncard))]
  have hbound₅ := binomialRandom_real_sup_not_isHamiltonian_le G₅ (by simp [V₅]) hconn₅ hexp₅ p₅
  let V₁₀₀ := Fin 50 ⊕ Fin 50
  let G₁₀₀ : SimpleGraph V₁₀₀ := completeBipartiteGraph (Fin 50) (Fin 50)
  let p₁₀₀ : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
  have hconn₁₀₀ : G₁₀₀.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, fun x ↦ ?_⟩
    rcases x with i | j
    · exact (by simp [G₁₀₀] : G₁₀₀.Adj (Sum.inl 0) (Sum.inr 0)).reachable.trans
        ((by simp [G₁₀₀] : G₁₀₀.Adj (Sum.inr 0) (Sum.inl i)).reachable)
    · exact (by simp [G₁₀₀] : G₁₀₀.Adj (Sum.inl 0) (Sum.inr j)).reachable
  have hexp₁₀₀ : ∀ X : Finset V₁₀₀,
      X.card ≤ Fintype.card V₁₀₀ / 4 → 2 * X.card ≤ #(G₁₀₀.externalNeighborFinset X) := by
    intro X hX
    have hcard100 : Fintype.card V₁₀₀ = 100 := by simp [V₁₀₀]
    rw [hcard100] at hX
    let inl100 : Fin 50 → V₁₀₀ := Sum.inl
    let inr100 : Fin 50 → V₁₀₀ := Sum.inr
    have hinl_inj : Function.Injective inl100 := Sum.inl_injective
    have hinr_inj : Function.Injective inr100 := Sum.inr_injective
    let A : Finset (Fin 50) := Finset.univ.filter fun i : Fin 50 ↦ inl100 i ∈ X
    let B : Finset (Fin 50) := Finset.univ.filter fun j : Fin 50 ↦ inr100 j ∈ X
    have hX_eq : X = A.image inl100 ∪ B.image inr100 := by
      ext x; rcases x with i | j <;> simp [A, B, inl100, inr100] <;> aesop
    have hdisj_AB : Disjoint (A.image inl100) (B.image inr100) := by
      rw [Finset.disjoint_left]
      rintro x hxA hxB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxB
      cases hj
    have hX_card : #X = #A + #B := by
      rw [hX_eq, Finset.card_union_of_disjoint hdisj_AB,
        Finset.card_image_of_injective _ hinl_inj, Finset.card_image_of_injective _ hinr_inj]
    let N_R := (Finset.univ \ B).image inr100
    let N_L := (Finset.univ \ A).image inl100
    have hdisj_N : Disjoint N_L N_R := by
      rw [Finset.disjoint_left]
      rintro x hxL hxR
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxL
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxR
      cases hj
    have hNR_sub : A.Nonempty → N_R ⊆ G₁₀₀.externalNeighborFinset X := by
      rintro ⟨i₀, hi₀⟩ y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact G₁₀₀.mem_externalNeighborFinset_iff.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hj).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩),
        inl100 i₀, (Finset.mem_filter.mp hi₀).2, by simp [G₁₀₀, inl100, inr100]⟩
    have hNL_sub : B.Nonempty → N_L ⊆ G₁₀₀.externalNeighborFinset X := by
      rintro ⟨j₀, hj₀⟩ y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact G₁₀₀.mem_externalNeighborFinset_iff.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩),
        inr100 j₀, (Finset.mem_filter.mp hj₀).2, by simp [G₁₀₀, inl100, inr100]⟩
    have hNR_card : #N_R = 50 - #B := by
      rw [Finset.card_image_of_injective _ hinr_inj,
        Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
    have hNL_card : #N_L = 50 - #A := by
      rw [Finset.card_image_of_injective _ hinl_inj,
        Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    have hA_le50 : #A ≤ 50 := (Finset.card_le_univ A).trans_eq (Fintype.card_fin 50)
    have hB_le50 : #B ≤ 50 := (Finset.card_le_univ B).trans_eq (Fintype.card_fin 50)
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · have hunion : N_L ∪ N_R ⊆ G₁₀₀.externalNeighborFinset X :=
        Finset.union_subset (hNL_sub hB) (hNR_sub hA)
      have hcard_u : #(N_L ∪ N_R) = (50 - #A) + (50 - #B) := by
        rw [Finset.card_union_of_disjoint hdisj_N, hNL_card, hNR_card]
      have hle := Finset.card_le_card hunion; omega
    · have hB0 : #B = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hB)
      have hle := Finset.card_le_card (hNR_sub hA); omega
    · have hA0 : #A = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
      have hle := Finset.card_le_card (hNL_sub hB); omega
    · have hA0 : #A = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
      have hB0 : #B = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hB); omega
  have hbound₁₀₀ := binomialRandom_real_sup_not_isHamiltonian_le
    G₁₀₀ (by simp [V₁₀₀]) hconn₁₀₀ hexp₁₀₀ p₁₀₀
  have hdecay₁₀₀ :
      (4 * Real.exp (-(p₁₀₀ : ℝ) * (Fintype.card V₁₀₀ : ℝ) / 64)) ^ Fintype.card V₁₀₀ < 1 := by
    rw [show Fintype.card V₁₀₀ = 100 by simp [V₁₀₀],
      show -(p₁₀₀ : ℝ) * ((100 : ℕ) : ℝ) / 64 = -(45 / 32 : ℝ) by simp [p₁₀₀]; norm_num]
    have hpow : (4 : ℝ) ^ 32 < (Real.exp (45 / 32 : ℝ)) ^ 32 := by
      have hexp45 : (2.7182818283 : ℝ) ^ 45 < (Real.exp 1) ^ 45 :=
        pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : 45 ≠ 0)
      have heq : (Real.exp 1) ^ 45 = (Real.exp (45 / 32 : ℝ)) ^ 32 := by
        rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1; norm_num
      linarith [show (4 : ℝ) ^ 32 < (2.7182818283 : ℝ) ^ 45 by norm_num]
    have hbase : 4 * Real.exp (-(45 / 32 : ℝ)) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact lt_of_pow_lt_pow_left₀ 32 (Real.exp_pos _).le hpow
    exact pow_lt_one₀ (by positivity) hbase (by norm_num)
  exact ⟨V₅, inferInstance, inferInstance, inferInstance, G₅, inferInstance, p₅,
    V₁₀₀, inferInstance, inferInstance, inferInstance, G₁₀₀, inferInstance, p₁₀₀,
    hnotHam₅, hpos₅, hbound₅, hbound₁₀₀, hdecay₁₀₀⟩

end PosaThresholdAndWitness
end SimpleGraph
