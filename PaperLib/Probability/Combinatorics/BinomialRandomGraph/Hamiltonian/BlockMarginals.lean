module

public import PaperLib.Combinatorics.SimpleGraph.PosaRotation.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import TauCeti.Probability.Distributions.Binomial.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Disjoint-Block Edge Independence and Degree-Exclusion Marginals in `G(V, p)`

Foundational module developing disjoint-block edge independence, exact binomial marginals for
vertex degrees outside a small excluded set and for external neighborhoods in `G(V, p)`, and
elementary asymptotic and combinatorial tail bounds.

## Main declarations

* `SimpleGraph.PosaThresholdDetail.unitInterval_one_sub_one_sub_pow_mem`:
  membership of `1 - (1 - q) ^ m` in `unitInterval`.
* `SimpleGraph.PosaThresholdDetail.measureReal_biInter_of_dependsOn`:
  product factorization of `(G(V, p)).real (⋂ i ∈ s, A i)` across pairwise disjoint edge blocks.
* `SimpleGraph.PosaThresholdDetail.binomialRandom_real_adj_eq`:
  single-edge probability `(G(V, p)).real {G | G.Adj u v} = p` for `u ≠ v`.
* `SimpleGraph.PosaThresholdDetail.hasLaw_card_neighborFinset_sdiff_binomialRandom`:
  exact `Bin(|V| - #S, p)` law for `#(G.neighborFinset v \ S)` when `v ∈ S`.
* `SimpleGraph.PosaThresholdDetail.hasLaw_card_externalNeighborFinset_binomialRandom`:
  exact `Bin(|V| - #X, 1 - (1 - p) ^ #X)` law for `#(G.externalNeighborFinset X)`.
* `SimpleGraph.PosaThresholdDetail.binomial_real_Iic_hundred_le`:
  upper bound on `Bin(m, p₁).real (Set.Iic 100)` near the connectivity threshold.

## References

* Guorui Ma, Zhifei Yan, *Sharp threshold for Hamilton cycles in randomly perturbed sparse
  graphs*, arXiv:2605.29553 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph.PosaThresholdDetail

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-- Membership of `1 - (1 - q) ^ m` in `unitInterval` for `q : unitInterval` and `m : ℕ`. -/
lemma unitInterval_one_sub_one_sub_pow_mem (q : unitInterval) (m : ℕ) :
    1 - (1 - (q : ℝ)) ^ m ∈ unitInterval := by
  have h0 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.property.2
  have h1 : 1 - (q : ℝ) ≤ 1 := sub_le_self 1 q.property.1
  exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 h1), sub_le_self 1 (pow_nonneg h0 m)⟩

private lemma measurable_mem_edgeSet (V : Type*) (e : Sym2 V) :
    Measurable (fun G : SimpleGraph V ↦ e ∈ G.edgeSet) := by
  induction e using Sym2.ind with | _ u v =>
  exact (measurable_iff_adj.mp measurable_id) u v

private lemma iIndepFun_mem_edgeSet_binomialRandom (V : Type*) [Countable V] (p : unitInterval) :
    iIndepFun (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) G(V, p) := by
  let μ₀ := Measure.infinitePi fun e : Sym2 V ↦ Ber(¬ e.IsDiag, False, p)
  let φ : (Sym2 V → Prop) → SimpleGraph V := fun q ↦ fromEdgeSet {e | q e}
  have hφ : Measurable φ := measurable_fromEdgeSet.comp measurable_setOfPred
  have hmap : μ₀.map φ = G(V, p) := by
    rw [binomialRandom_eq_map, setBernoulli_eq_map,
      Measure.map_map measurable_fromEdgeSet measurable_setOfPred]
    rfl
  have hind_q : iIndepFun (fun (e : Sym2 V) (q : Sym2 V → Prop) ↦ e ∈ (φ q).edgeSet) μ₀ := by
    have heq_fn : (fun (e : Sym2 V) (q : Sym2 V → Prop) ↦ e ∈ (φ q).edgeSet) =
        fun e ↦ (fun b : Prop ↦ b ∧ ¬ e.IsDiag) ∘ (fun q : Sym2 V → Prop ↦ q e) := by
      ext e q
      simp [φ, edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
    rw [heq_fn]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun e : Sym2 V ↦ Ber(¬ e.IsDiag, False, p))).comp
      (fun e b ↦ b ∧ ¬ e.IsDiag) (fun _ ↦ measurable_of_countable _)
  rw [← hmap, iIndepFun_iff]
  intro s f hf
  classical
  have hex : ∀ e : Sym2 V, ∃ t : Set Prop,
      MeasurableSet t ∧ (e ∈ s → (fun G : SimpleGraph V ↦ e ∈ G.edgeSet) ⁻¹' t = f e) := by
    intro e
    by_cases he : e ∈ s
    · obtain ⟨t, ht, hteq⟩ := hf e he
      exact ⟨t, ht, fun _ ↦ hteq⟩
    · exact ⟨∅, MeasurableSet.empty, fun h ↦ False.elim (he h)⟩
  choose t ht hteq using hex
  have hinter_eq : (⋂ e ∈ s, f e) =
      ⋂ e ∈ s, (fun G : SimpleGraph V ↦ e ∈ G.edgeSet) ⁻¹' t e :=
    Set.iInter₂_congr fun e he ↦ (hteq e he).symm
  have hm_inter : MeasurableSet (⋂ e ∈ s, f e) := by
    rw [hinter_eq]
    exact s.measurableSet_biInter fun e he ↦ (measurable_mem_edgeSet V e) (ht e)
  rw [Measure.map_apply hφ hm_inter, hinter_eq, Set.preimage_iInter₂]
  have hpre_eq : ∀ e : Sym2 V,
      φ ⁻¹' ((fun G : SimpleGraph V ↦ e ∈ G.edgeSet) ⁻¹' t e) =
        (fun q : Sym2 V → Prop ↦ e ∈ (φ q).edgeSet) ⁻¹' t e := fun _ ↦ rfl
  simp_rw [hpre_eq]
  have hcomap : ∀ e ∈ s,
      MeasurableSet[(inferInstance : MeasurableSpace Prop).comap
        (fun q : Sym2 V → Prop ↦ e ∈ (φ q).edgeSet)]
        ((fun q : Sym2 V → Prop ↦ e ∈ (φ q).edgeSet) ⁻¹' t e) :=
    fun e _ ↦ ⟨t e, ht e, rfl⟩
  rw [hind_q.meas_biInter hcomap]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have hm_e : MeasurableSet ((fun G : SimpleGraph V ↦ e ∈ G.edgeSet) ⁻¹' t e) :=
    (measurable_mem_edgeSet V e) (ht e)
  rw [← hteq e he, Measure.map_apply hφ hm_e, hpre_eq e]

private lemma measurableSet_blockSigma_of_dependsOn {V : Type*} [Finite V]
    (E : Set (Sym2 V)) {A : Set (SimpleGraph V)}
    (hA : ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∈ E, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → (G₁ ∈ A ↔ G₂ ∈ A)) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) E] A := by
  classical
  cases nonempty_fintype V
  let Z : Sym2 V → SimpleGraph V → Prop := fun e G ↦ e ∈ G.edgeSet
  let m := TauCeti.Probability.blockSigma Z E
  let E_fin : Finset (Sym2 V) := (Set.toFinite E).toFinset
  have hE_mem : ∀ e, e ∈ E_fin ↔ e ∈ E := fun e ↦ Set.Finite.mem_toFinset (Set.toFinite E)
  let F : SimpleGraph V → Finset (Sym2 V) := fun G ↦ E_fin.filter fun e ↦ e ∈ G.edgeSet
  let Cyl : Finset (Sym2 V) → Set (SimpleGraph V) := fun K ↦
    (⋂ e ∈ K, {G : SimpleGraph V | e ∈ G.edgeSet}) ∩
      (⋂ e ∈ E_fin \ K, {G : SimpleGraph V | e ∉ G.edgeSet})
  let goodK : Finset (Finset (Sym2 V)) := E_fin.powerset.filter fun K ↦ ∃ G ∈ A, F G = K
  have hCyl_meas : ∀ K ∈ goodK, MeasurableSet[m] (Cyl K) := by
    intro K hK
    have hK_sub : K ⊆ E_fin := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    refine @MeasurableSet.inter _ m _ _ ?_ ?_
    · refine @Finset.measurableSet_biInter _ _ m _ K fun e he ↦ ?_
      have heE : e ∈ E := (hE_mem e).mp (hK_sub he)
      have heq_set : {G : SimpleGraph V | e ∈ G.edgeSet} = Z e ⁻¹' {True} := by ext G; simp [Z]
      rw [heq_set]
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) heE
        (MeasurableSet.singleton True)
    · refine @Finset.measurableSet_biInter _ _ m _ (E_fin \ K) fun e he ↦ ?_
      have heE : e ∈ E := (hE_mem e).mp (Finset.sdiff_subset he)
      have heq_set : {G : SimpleGraph V | e ∈ G.edgeSet} = Z e ⁻¹' {True} := by ext G; simp [Z]
      have hmem : MeasurableSet[m] {G : SimpleGraph V | e ∈ G.edgeSet} := by
        rw [heq_set]
        exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) heE
          (MeasurableSet.singleton True)
      exact @MeasurableSet.compl (SimpleGraph V) _ m hmem
  have hA_eq : A = ⋃ K ∈ goodK, Cyl K := by
    ext G
    simp only [Set.mem_iUnion, exists_prop, Cyl, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · intro hG
      refine ⟨F G, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          G, hG, rfl⟩,
        fun e he ↦ (Finset.mem_filter.mp he).2,
        fun e ⟨heE, heF⟩ hadj ↦ heF (Finset.mem_filter.mpr ⟨heE, hadj⟩)⟩
    · rintro ⟨K, hK, h1, h2⟩
      obtain ⟨_, G₀, hG₀, rfl⟩ := Finset.mem_filter.mp hK
      refine (hA G G₀ fun e he ↦ ?_).mpr hG₀
      have he_fin : e ∈ E_fin := (hE_mem e).mpr he
      by_cases heG₀ : e ∈ G₀.edgeSet
      · have heK : e ∈ F G₀ := Finset.mem_filter.mpr ⟨he_fin, heG₀⟩
        exact ⟨fun _ ↦ heG₀, fun _ ↦ h1 e heK⟩
      · have heK : e ∉ F G₀ := fun h ↦ heG₀ (Finset.mem_filter.mp h).2
        exact ⟨fun hadj ↦ False.elim (h2 e ⟨he_fin, heK⟩ hadj), fun h ↦ False.elim (heG₀ h)⟩
  rw [hA_eq]
  exact @Finset.measurableSet_biUnion _ _ m _ goodK hCyl_meas

/-- Product factorization of `(G(V, p)).real (⋂ i ∈ s, A i)` when the events `A i` depend on
pairwise disjoint edge sets `E i`. -/
lemma measureReal_biInter_of_dependsOn {V ι : Type*} [Finite V]
    (p : unitInterval) (s : Finset ι) (E : ι → Set (Sym2 V))
    (hE : Pairwise fun i j ↦ Disjoint (E i) (E j)) (A : ι → Set (SimpleGraph V))
    (hA : ∀ i ∈ s, ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∈ E i, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → (G₁ ∈ A i ↔ G₂ ∈ A i)) :
    (G(V, p)).real (⋂ i ∈ s, A i) = ∏ i ∈ s, (G(V, p)).real (A i) := by
  classical
  cases nonempty_fintype V
  let Z : Sym2 V → SimpleGraph V → Prop := fun e G ↦ e ∈ G.edgeSet
  have hZ_indep : iIndepFun Z G(V, p) := iIndepFun_mem_edgeSet_binomialRandom V p
  have hZ_meas : ∀ e : Sym2 V, Measurable (Z e) := measurable_mem_edgeSet V
  suffices h : ∀ t : Finset ι,
      (∀ i ∈ t, ∀ G₁ G₂ : SimpleGraph V,
        (∀ e ∈ E i, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → (G₁ ∈ A i ↔ G₂ ∈ A i)) →
      G(V, p) (⋂ i ∈ t, A i) = ∏ i ∈ t, G(V, p) (A i) by
    rw [measureReal_def, h s hA, ENNReal.toReal_prod]
    rfl
  intro t ht
  induction t using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have haA : ∀ G₁ G₂ : SimpleGraph V,
        (∀ e ∈ E a, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → (G₁ ∈ A a ↔ G₂ ∈ A a) :=
      ht a (Finset.mem_insert_self a t)
    have htA : ∀ i ∈ t, ∀ G₁ G₂ : SimpleGraph V,
        (∀ e ∈ E i, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → (G₁ ∈ A i ↔ G₂ ∈ A i) :=
      fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (E a) (⋃ i ∈ t, E i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hE (ne_of_mem_of_not_mem hi hat).symm
    have hindep := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep hZ_meas hdisj
    have hm_a : MeasurableSet[TauCeti.Probability.blockSigma Z (E a)] (A a) :=
      measurableSet_blockSigma_of_dependsOn (E a) haA
    have hm_t : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ t, E i)] (⋂ i ∈ t, A i) := by
      refine measurableSet_blockSigma_of_dependsOn (⋃ i ∈ t, E i) fun G₁ G₂ hG ↦ ?_
      simp only [Set.mem_iInter]
      refine forall₂_congr fun i hi ↦ htA i hi G₁ G₂ fun e he ↦
        hG e (Set.mem_biUnion hi he)
    rw [Finset.set_biInter_insert, Finset.prod_insert hat,
      (hindep.indepSet_of_measurableSet hm_a hm_t).measure_inter_eq_mul, ih htA]

private lemma iIndepSet_of_dependsOn {V ι : Type*} [Finite V]
    (p : unitInterval) (E : ι → Set (Sym2 V))
    (hE : Pairwise fun i j ↦ Disjoint (E i) (E j)) (A : ι → Set (SimpleGraph V))
    (hA : ∀ i, ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∈ E i, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → (G₁ ∈ A i ↔ G₂ ∈ A i)) :
    iIndepSet A G(V, p) := by
  classical
  cases nonempty_fintype V
  refine (iIndepSet_iff_meas_biInter fun i ↦ (Set.toFinite (A i)).measurableSet).mpr fun s ↦ ?_
  have hreal : (G(V, p) (⋂ i ∈ s, A i)).toReal = (∏ i ∈ s, G(V, p) (A i)).toReal := by
    simpa [measureReal_def, ENNReal.toReal_prod] using
      measureReal_biInter_of_dependsOn p s E hE A (fun i _ ↦ hA i)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top G(V, p) _)
    (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top G(V, p) (A i))).mp hreal

/-- Single-edge occurrence probability `(G(V, p)).real {G | G.Adj u v} = p` for `u ≠ v`. -/
lemma binomialRandom_real_adj_eq {V : Type*} [Countable V] (p : unitInterval)
    {u v : V} (huv : u ≠ v) :
    (G(V, p)).real {G : SimpleGraph V | G.Adj u v} = (p : ℝ) := by
  have hdisj : ({s(u, v)} : Set (Sym2 V)) \ Sym2.diagSet = {s(u, v)} := by
    ext x
    simp +contextual [huv]
  have hle : {G : SimpleGraph V | G.Adj u v} =
      {G : SimpleGraph V | fromEdgeSet {s(u, v)} ≤ G} := by
    ext G
    simp [fromEdgeSet_le, hdisj]
  have hfin : (fromEdgeSet ({s(u, v)} : Set (Sym2 V))).edgeSet.Finite := by
    rw [edgeSet_fromEdgeSet]
    exact (Set.finite_singleton _).sdiff
  rw [hle, binomialRandom_real_le p hfin, edgeSet_fromEdgeSet, hdisj, Set.ncard_singleton, pow_one]

/-- Exact binomial law `Bin(|V| - #S, p)` for `#(G.neighborFinset v \ S)` when `v ∈ S`. -/
lemma hasLaw_card_neighborFinset_sdiff_binomialRandom {V : Type*} [Fintype V]
    [DecidableEq V] (p : unitInterval) {v : V} {S : Finset V} (hvS : v ∈ S) :
    HasLaw (fun G : SimpleGraph V ↦
        by classical exact #(G.neighborFinset v \ S))
      Bin(Fintype.card V - #S, p) G(V, p) := by
  classical
  let W := {z : V // z ∉ S}
  have hcardW : Fintype.card W = Fintype.card V - #S := by
    have hequiv : W ≃ (Finset.univ \ S : Finset V) :=
      { toFun := fun z ↦ ⟨z.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z.val, z.property⟩⟩
        invFun := fun z ↦ ⟨z.val, (Finset.mem_sdiff.mp z.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr hequiv, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  let A : W → Set (SimpleGraph V) := fun z ↦ {G : SimpleGraph V | G.Adj v z.val}
  have hE_disj : Pairwise fun z₁ z₂ : W ↦
      Disjoint ({s(v, z₁.val)} : Set (Sym2 V)) {s(v, z₂.val)} := by
    intro z₁ z₂ hne
    rw [Set.disjoint_singleton]
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne (Subtype.ext h2)
    · exact z₂.property (h1 ▸ hvS)
  have hindA : iIndepSet A G(V, p) := by
    refine iIndepSet_of_dependsOn p (fun z : W ↦ {s(v, z.val)}) hE_disj A ?_
    intro z G₁ G₂ hG
    exact hG s(v, z.val) rfl
  have hlaw_ind : ∀ z : W,
      HasLaw ((A z).indicator fun _ : SimpleGraph V ↦ (1 : ℕ)) Ber((1 : ℕ), 0, p) G(V, p) := by
    intro z
    have hvz : v ≠ z.val := fun h ↦ z.property (h ▸ hvS)
    have hlaw := hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := G(V, p))
      (s := A z) (Set.toFinite _).measurableSet.nullMeasurableSet
    rwa [show (⟨(G(V, p)).real (A z), _⟩ : unitInterval) = p from
      Subtype.ext (binomialRandom_real_adj_eq p hvz)] at hlaw
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    hindA.iIndepFun_indicator hlaw_ind
  rw [hcardW] at hsum_law
  have hfun : (fun G : SimpleGraph V ↦
      ∑ z : W, (A z).indicator (fun _ ↦ (1 : ℕ)) G) =
      fun G : SimpleGraph V ↦ #(G.neighborFinset v \ S) := by
    ext G
    have hsum_eq : (∑ z : W, (A z).indicator (fun _ ↦ (1 : ℕ)) G) =
        #(Finset.univ.filter fun z : W ↦ z.val ∈ G.neighborFinset v \ S) := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : G.Adj v z.val
      · have hzA : G ∈ A z := hz
        have hzN : z.val ∈ G.neighborFinset v \ S :=
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v z.val).mpr hz, z.property⟩
        simp [hzA, hzN]
      · have hzA : G ∉ A z := hz
        have hzN : z.val ∉ G.neighborFinset v \ S :=
          fun h ↦ hz ((G.mem_neighborFinset v z.val).mp (Finset.mem_sdiff.mp h).1)
        simp [hzA, hzN]
    rw [hsum_eq]
    refine Finset.card_bij (fun (z : W) _ ↦ z.val)
      (fun _ hz ↦ (Finset.mem_filter.mp hz).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ?_)
    exact ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  rwa [hfun] at hsum_law

/-- Exact binomial law `Bin(|V| - #X, 1 - (1 - p) ^ #X)` for `#(G.externalNeighborFinset X)`. -/
lemma hasLaw_card_externalNeighborFinset_binomialRandom {V : Type*} [Fintype V]
    (p : unitInterval) (X : Finset V) :
    HasLaw (fun G : SimpleGraph V ↦ #(G.externalNeighborFinset X))
      Bin(Fintype.card V - #X,
        ⟨1 - (1 - (p : ℝ)) ^ #X, unitInterval_one_sub_one_sub_pow_mem p #X⟩)
      G(V, p) := by
  classical
  let W := {w : V // w ∉ X}
  have hcardW : Fintype.card W = Fintype.card V - #X := by
    have hequiv : W ≃ (Finset.univ \ X : Finset V) :=
      { toFun := fun w ↦ ⟨w.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w.val, w.property⟩⟩
        invFun := fun w ↦ ⟨w.val, (Finset.mem_sdiff.mp w.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr hequiv, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
  let E : W → Set (Sym2 V) := fun w ↦ {e : Sym2 V | ∃ u ∈ X, e = s(u, w.val)}
  have hE_disj : Pairwise fun w₁ w₂ : W ↦ Disjoint (E w₁) (E w₂) := by
    intro w₁ w₂ hne
    rw [Set.disjoint_left]
    rintro e ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne (Subtype.ext h2)
    · exact w₂.property (h1 ▸ hu₁)
  let B : W → Set (SimpleGraph V) := fun w ↦ {G : SimpleGraph V | ∃ u ∈ X, G.Adj u w.val}
  have hindB : iIndepSet B G(V, p) := by
    refine iIndepSet_of_dependsOn p E hE_disj B ?_
    intro w G₁ G₂ hG
    refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
    exact hG s(u, w.val) ⟨u, hu, rfl⟩
  let qX : unitInterval :=
    ⟨1 - (1 - (p : ℝ)) ^ #X, unitInterval_one_sub_one_sub_pow_mem p #X⟩
  have hlaw_ind : ∀ w : W,
      HasLaw ((B w).indicator fun _ : SimpleGraph V ↦ (1 : ℕ)) Ber((1 : ℕ), 0, qX) G(V, p) := by
    intro w
    have hmB : MeasurableSet (B w) := (Set.toFinite _).measurableSet
    have hdisj_w : Disjoint X ({w.val} : Finset V) := Finset.disjoint_singleton_right.mpr w.property
    have hcompl_eq : (B w)ᶜ =
        {G : SimpleGraph V | ∀ u ∈ X, ∀ b ∈ ({w.val} : Finset V), ¬ G.Adj u b} := by
      ext G
      simp [B]
    have hrealB : (G(V, p)).real (B w) = (qX : ℝ) := by
      have hsub : (G(V, p)).real (B w)ᶜ = (1 - (p : ℝ)) ^ #X := by
        rw [hcompl_eq, binomialRandom_real_forall_not_adj_finset hdisj_w p,
          Finset.card_singleton, mul_one]
      have hadd := probReal_add_probReal_compl (μ := G(V, p)) hmB
      linarith
    have hlaw := hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := G(V, p))
      (s := B w) hmB.nullMeasurableSet
    rwa [show (⟨(G(V, p)).real (B w), _⟩ : unitInterval) = qX from Subtype.ext hrealB] at hlaw
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    hindB.iIndepFun_indicator hlaw_ind
  rw [hcardW] at hsum_law
  have hfun : (fun G : SimpleGraph V ↦
      ∑ w : W, (B w).indicator (fun _ ↦ (1 : ℕ)) G) =
      fun G : SimpleGraph V ↦ #(G.externalNeighborFinset X) := by
    ext G
    have hsum_eq : (∑ w : W, (B w).indicator (fun _ ↦ (1 : ℕ)) G) =
        #(Finset.univ.filter fun w : W ↦ w.val ∈ G.externalNeighborFinset X) := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : G ∈ B w
      · have hw_ext : w.val ∈ G.externalNeighborFinset X :=
          G.mem_externalNeighborFinset_iff.mpr ⟨w.property, hw⟩
        simp [hw, hw_ext]
      · have hw_ext : w.val ∉ G.externalNeighborFinset X :=
          fun h ↦ hw (G.mem_externalNeighborFinset_iff.mp h).2
        simp [hw, hw_ext]
    rw [hsum_eq]
    refine Finset.card_bij (fun (w : W) _ ↦ w.val)
      (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ?_)
    exact ⟨⟨y, (G.mem_externalNeighborFinset_iff.mp hy).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  rwa [hfun] at hsum_law

/-- Asymptotic decay `(log n) ^ k * n ^ (-b) → 0` for `b > 0`. -/
lemma tendsto_log_pow_mul_rpow_neg (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-b)) atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) b hb).comp hlog
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  simp only [Function.comp_apply, Real.rpow_natCast]
  congr 1
  rw [Real.rpow_def_of_pos hn_pos]
  ring_nf

private lemma pow_le_factorial_mul_exp_pow (x : ℕ) :
    (x : ℝ) ^ x ≤ (x.factorial : ℝ) * (Real.exp 1) ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, one_mul]
      exact Real.one_le_exp zero_le_one
    · have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
      have h1x : ((x + 1 : ℕ) : ℝ) / (x : ℝ) ≤ Real.exp (1 / (x : ℝ)) := by
        have h := Real.add_one_le_exp (1 / (x : ℝ))
        have heq : 1 / (x : ℝ) + 1 = ((x + 1 : ℕ) : ℝ) / (x : ℝ) := by
          push_cast
          field_simp [hx_pos.ne']
          ring
        linarith
      have hpow : (((x + 1 : ℕ) : ℝ) / (x : ℝ)) ^ x ≤ Real.exp 1 := by
        calc (((x + 1 : ℕ) : ℝ) / (x : ℝ)) ^ x
          _ ≤ (Real.exp (1 / (x : ℝ))) ^ x := pow_le_pow_left₀ (by positivity) h1x x
          _ = Real.exp ((x : ℕ) * (1 / (x : ℝ))) := (Real.exp_natCast_mul x (1 / (x : ℝ))).symm
          _ = Real.exp 1 := by
              congr 1
              field_simp [hx_pos.ne']
      have hstep : ((x + 1 : ℕ) : ℝ) ^ x ≤ Real.exp 1 * (x : ℝ) ^ x := by
        rw [div_pow, div_le_iff₀ (pow_pos hx_pos x)] at hpow
        linarith
      calc ((x + 1 : ℕ) : ℝ) ^ (x + 1)
        _ = ((x + 1 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) ^ x := pow_succ' _ x
        _ ≤ ((x + 1 : ℕ) : ℝ) * (Real.exp 1 * (x : ℝ) ^ x) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ ((x + 1 : ℕ) : ℝ) * (Real.exp 1 * ((x.factorial : ℝ) * (Real.exp 1) ^ x)) := by
            gcongr
        _ = ((Nat.factorial (x + 1) : ℕ) : ℝ) * (Real.exp 1) ^ (x + 1) := by
            rw [Nat.factorial_succ]
            push_cast
            ring

/-- Stirling-type upper bound `n.choose x ≤ (e * n / x) ^ x` for `1 ≤ x`. -/
lemma choose_cast_le_exp_mul_div_pow (n x : ℕ) (hx : 1 ≤ x) :
    (n.choose x : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (x : ℝ)) ^ x := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hxfac_pos : (0 : ℝ) < (x.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos x)
  have h1 : (n.choose x : ℝ) ≤ (n : ℝ) ^ x / (x.factorial : ℝ) := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    have hle1 : ((n.descFactorial x / x.factorial : ℕ) : ℝ) ≤
        (n.descFactorial x : ℝ) / (x.factorial : ℝ) := by
      rw [le_div_iff₀ hxfac_pos]
      exact_mod_cast Nat.div_mul_le_self (n.descFactorial x) x.factorial
    have hle2 : (n.descFactorial x : ℝ) ≤ (n : ℝ) ^ x := by
      exact_mod_cast Nat.descFactorial_le_pow n x
    exact hle1.trans (div_le_div_of_nonneg_right hle2 hxfac_pos.le)
  have h2 : (x : ℝ) ^ x / (Real.exp 1) ^ x ≤ (x.factorial : ℝ) := by
    rw [div_le_iff₀ (pow_pos (Real.exp_pos 1) x)]
    exact pow_le_factorial_mul_exp_pow x
  have h3 : (n : ℝ) ^ x / (x.factorial : ℝ) ≤
      (n : ℝ) ^ x / ((x : ℝ) ^ x / (Real.exp 1) ^ x) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h2
  have h4 : (n : ℝ) ^ x / ((x : ℝ) ^ x / (Real.exp 1) ^ x) =
      (Real.exp 1 * (n : ℝ) / (x : ℝ)) ^ x := by
    rw [div_pow, mul_pow]
    field_simp [hx_pos.ne', (Real.exp_pos 1).ne']
  exact h1.trans (h3.trans_eq h4)

private lemma bonferroni_one_sub_pow_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (x : ℕ) :
    (1 - u) ^ x ≤ 1 - (x : ℝ) * u + ((x : ℝ) * u) ^ 2 / 2 := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 : (1 - u) ^ (x + 1) = (1 - u) ^ x * (1 - u) := pow_succ (1 - u) x
    have h2 : (1 - u) ^ x * (1 - u) ≤
        (1 - (x : ℝ) * u + ((x : ℝ) * u) ^ 2 / 2) * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu1)
    have h3 : (1 - (x : ℝ) * u + ((x : ℝ) * u) ^ 2 / 2) * (1 - u) ≤
        1 - ((x + 1 : ℕ) : ℝ) * u + (((x + 1 : ℕ) : ℝ) * u) ^ 2 / 2 := by
      push_cast
      nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg ((x : ℝ) * u)) hu0]
    linarith

/-- Second-order Bonferroni lower bound `x * u * (1 - x * u / 2) ≤ 1 - (1 - u) ^ x`. -/
lemma one_sub_pow_ge_bonferroni (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (x : ℕ) :
    (x : ℝ) * u * (1 - (x : ℝ) * u / 2) ≤ 1 - (1 - u) ^ x := by
  have h := bonferroni_one_sub_pow_le u hu0 hu1 x
  linarith

/-- Geometric series bound `∑ x ∈ Finset.Icc a b, (1 / 2) ^ x ≤ 2 * (1 / 2) ^ a`. -/
lemma sum_Icc_half_pow_le (a b : ℕ) :
    ∑ x ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ x ≤ 2 * (1 / 2 : ℝ) ^ a := by
  classical
  have hsub : ∀ x ∈ Finset.Icc a b,
      (1 / 2 : ℝ) ^ x = (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (x - a) := by
    intro x hx
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hx).1]
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinj : Set.InjOn (fun x : ℕ ↦ x - a) (Finset.Icc a b : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 : a ≤ x₁ := (Finset.mem_Icc.mp (Finset.mem_coe.mp hx₁)).1
    have h2 : a ≤ x₂ := (Finset.mem_Icc.mp (Finset.mem_coe.mp hx₂)).1
    dsimp only at heq
    omega
  have himg_sub : (Finset.Icc a b).image (· - a) ⊆ Finset.range (b + 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxb : x ≤ b := (Finset.mem_Icc.mp hx).2
    exact Finset.mem_range.mpr (by omega)
  calc ∑ x ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ (x - a)
    _ = ∑ y ∈ (Finset.Icc a b).image (· - a), (1 / 2 : ℝ) ^ y :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ Finset.range (b + 1), (1 / 2 : ℝ) ^ y :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun (_ : ℕ) _ _ ↦ by positivity)
    _ = ((1 / 2 : ℝ) ^ (b + 1) - 1) / ((1 / 2 : ℝ) - 1) :=
        geom_sum_eq (by norm_num) (b + 1)
    _ ≤ 2 := by
        have hpow_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b + 1) := by positivity
        have hdiv : ((1 / 2 : ℝ) ^ (b + 1) - 1) / ((1 / 2 : ℝ) - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ (b + 1) := by ring
        linarith

/-- Exponential decay bound `(1 - p) ^ m ≤ exp (-p * n) * 2 ^ (n - m)` for `p ≤ 1 / 2`. -/
lemma one_sub_inv_pow_le_of_le_half {p : ℝ} (hp1 : p ≤ 1 / 2) {n m : ℕ} (hmn : m ≤ n) :
    (1 - p) ^ m ≤ Real.exp (-p * (n : ℝ)) * (2 : ℝ) ^ (n - m) := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hinv_le : (1 - p)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h1p_pos (by norm_num)]
    linarith
  have hsplit : (1 - p) ^ m = (1 - p) ^ n * ((1 - p)⁻¹) ^ (n - m) := by
    have hadd : m + (n - m) = n := Nat.add_sub_cancel' hmn
    nth_rw 1 [← hadd]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ h1p_pos.ne', one_pow, mul_one]
  have hexp_n : (1 - p) ^ n ≤ Real.exp (-p * (n : ℝ)) := by
    calc (1 - p) ^ n
      _ ≤ (Real.exp (-p)) ^ n :=
          pow_le_pow_left₀ h1p_pos.le (by linarith [Real.add_one_le_exp (-p)]) n
      _ = Real.exp ((n : ℕ) * (-p)) := (Real.exp_natCast_mul n (-p)).symm
      _ = Real.exp (-p * (n : ℝ)) := by ring_nf
  have hinv_pow : ((1 - p)⁻¹) ^ (n - m) ≤ (2 : ℝ) ^ (n - m) :=
    pow_le_pow_left₀ (by positivity) hinv_le (n - m)
  rw [hsplit]
  exact mul_le_mul hexp_n hinv_pow (by positivity) (by positivity)

/-- Lower-tail bound for `Bin(m, p₁)` below `100` when `m ≥ n - 3` and `n * p₁ ≥ log n`. -/
lemma binomial_real_Iic_hundred_le (n m : ℕ) (p₁ : unitInterval)
    (hmn : m ≤ n) (hnm : n - 3 ≤ m) (hp_half : (p₁ : ℝ) ≤ 1 / 2)
    (hp_hi : (n : ℝ) * (p₁ : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hp_lo : Real.log (n : ℝ) ≤ (n : ℝ) * (p₁ : ℝ))
    (hL1 : 1 ≤ Real.log (n : ℝ)) :
    Bin(m, p₁).real (Set.Iic 100) ≤
      (101 * (2 : ℝ) ^ 203) * (Real.log (n : ℝ)) ^ 100 * (n : ℝ)⁻¹ := by
  set L : ℝ := Real.log (n : ℝ)
  have hp0 : 0 ≤ (p₁ : ℝ) := p₁.property.1
  have h1p0 : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr p₁.property.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hL0 : 0 < L := by linarith
    by_contra! h
    have hle0 : n ≤ 0 := by exact_mod_cast h
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hle0
    simp [L, hn0] at hL0
  rw [binomial_real_Iic_eq_sum]
  have hterm : ∀ k ∈ Finset.range 101,
      (m.choose k : ℝ) * (p₁ : ℝ) ^ k * (1 - (p₁ : ℝ)) ^ (m - k) ≤
        (2 : ℝ) ^ 203 * L ^ 100 * (n : ℝ)⁻¹ := by
    intro k hk
    have hk_le : k ≤ 100 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (m.choose k : ℝ) ≤ (n : ℝ) ^ k := by
      have h1 : m.choose k ≤ m ^ k := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow m k)
      have h2 : (m : ℝ) ^ k ≤ (n : ℝ) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hmn) k
      exact (by exact_mod_cast h1 : (m.choose k : ℝ) ≤ (m : ℝ) ^ k).trans h2
    have hkp : (m.choose k : ℝ) * (p₁ : ℝ) ^ k ≤ (2 * L) ^ 100 := by
      calc (m.choose k : ℝ) * (p₁ : ℝ) ^ k
        _ ≤ (n : ℝ) ^ k * (p₁ : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hch (pow_nonneg hp0 k)
        _ = ((n : ℝ) * (p₁ : ℝ)) ^ k := (mul_pow _ _ k).symm
        _ ≤ (2 * L) ^ k := pow_le_pow_left₀ (mul_nonneg hn_pos.le hp0) hp_hi k
        _ ≤ (2 * L) ^ 100 := pow_le_pow_right₀ (by linarith) hk_le
    have h2L : (2 * L) ^ 100 ≤ (2 : ℝ) ^ 100 * L ^ 100 := by rw [mul_pow]
    have hmk_le : m - k ≤ n := Nat.le_trans (Nat.sub_le m k) hmn
    have hnmk_le : n - (m - k) ≤ 103 := by omega
    have hpow : (1 - (p₁ : ℝ)) ^ (m - k) ≤ (2 : ℝ) ^ 103 * (n : ℝ)⁻¹ := by
      have h1 := one_sub_inv_pow_le_of_le_half hp_half hmk_le
      have h2 : (2 : ℝ) ^ (n - (m - k)) ≤ (2 : ℝ) ^ 103 :=
        pow_le_pow_right₀ (by norm_num) hnmk_le
      have hexp : Real.exp (-(p₁ : ℝ) * (n : ℝ)) ≤ (n : ℝ)⁻¹ := by
        calc Real.exp (-(p₁ : ℝ) * (n : ℝ))
          _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
          _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hn_pos]
      calc (1 - (p₁ : ℝ)) ^ (m - k)
        _ ≤ Real.exp (-(p₁ : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (n - (m - k)) := h1
        _ ≤ (n : ℝ)⁻¹ * (2 : ℝ) ^ 103 :=
            mul_le_mul hexp h2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ 103 * (n : ℝ)⁻¹ := by ring
    calc (m.choose k : ℝ) * (p₁ : ℝ) ^ k * (1 - (p₁ : ℝ)) ^ (m - k)
      _ ≤ ((2 : ℝ) ^ 100 * L ^ 100) * ((2 : ℝ) ^ 103 * (n : ℝ)⁻¹) :=
          mul_le_mul (hkp.trans h2L) hpow (pow_nonneg h1p0 _) (by positivity)
      _ = (2 : ℝ) ^ 203 * L ^ 100 * (n : ℝ)⁻¹ := by ring
  calc ∑ k ∈ Finset.range 101, (m.choose k : ℝ) * (p₁ : ℝ) ^ k * (1 - (p₁ : ℝ)) ^ (m - k)
    _ ≤ ∑ _k ∈ Finset.range 101, ((2 : ℝ) ^ 203 * L ^ 100 * (n : ℝ)⁻¹) :=
        Finset.sum_le_sum hterm
    _ = (101 * (2 : ℝ) ^ 203) * L ^ 100 * (n : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end SimpleGraph.PosaThresholdDetail
