module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.GraphEntropy.Defs
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Körner Graph Entropy and OR-Product Additivity

Independent vertex subsets `SimpleGraph.IndepFinset`, covering channels
`InformationTheory.IsCoveringChannel`, Körner graph entropy `InformationTheory.kornerEntropy`,
compactness attainment of optimal covering channels, comparison with chromatic entropy and complete
multipartite equality, probability-preserving isomorphism invariance, and exact OR-product and
OR-power additivity $H_\kappa(G \vee H, p \times q) = H_\kappa(G, p) + H_\kappa(H, q)$.

## Main declarations

- `SimpleGraph.IndepFinset`, `SimpleGraph.IndepFinset.ext`,
  `SimpleGraph.instFintypeIndepFinset`, `SimpleGraph.IndepFinset.empty`,
  `SimpleGraph.IndepFinset.singleton`, `SimpleGraph.IndepFinset.imageFst`,
  `SimpleGraph.IndepFinset.imageSnd`, `SimpleGraph.IndepFinset.prod`.
- `InformationTheory.IsCoveringChannel`, `InformationTheory.isCoveringChannel_def`,
  `InformationTheory.isCoveringChannel_iff`, `InformationTheory.IsCoveringChannel.mem_of_ne_zero`,
  `InformationTheory.IsCoveringChannel.mem_support`.
- `InformationTheory.kornerEntropy`, `InformationTheory.kornerEntropy_def`,
  `InformationTheory.exists_coveringChannel_eq_kornerEntropy`, `InformationTheory.kornerEntropy_le`,
  `InformationTheory.kornerEntropy_nonneg`,
  `InformationTheory.kornerEntropy_le_chromaticEntropy`,
  `InformationTheory.kornerEntropy_le_pmfEntropyBase`,
  `InformationTheory.kornerEntropy_le_logb_card`.
- `InformationTheory.kornerEntropy_bot`, `InformationTheory.kornerEntropy_top`,
  `InformationTheory.kornerEntropy_pure`, `InformationTheory.kornerEntropy_comap_top`,
  `InformationTheory.kornerEntropy_eq_chromaticEntropy_of_isCompleteMultipartite`,
  `InformationTheory.kornerEntropy_eq_of_isProbIso`, `InformationTheory.kornerEntropy_map_iso`.
- `InformationTheory.kornerEntropy_orProd_le`, `InformationTheory.le_kornerEntropy_orProd`,
  `InformationTheory.kornerEntropy_orProd`, `InformationTheory.kornerEntropy_piOrProd`,
  `InformationTheory.kornerEntropy_orPow`.

## References

* Nicolas Charpenay, Maël le Treust, Aline Roumy, *Optimal Zero-Error Coding for Computing under
  Pairwise Shared Side Information*, arXiv:2211.03649 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace SimpleGraph

section IndepFinset

variable {V W : Type*}

/-- Finite independent vertex subset of a simple graph `G : SimpleGraph V`. -/
@[ext]
structure IndepFinset (G : SimpleGraph V) where
  /-- Underlying `Finset` of vertices. -/
  val : Finset V
  /-- Independence property in `G`. -/
  isIndep : G.IsIndepSet (val : Set V)

instance instDecidableEqIndepFinset (G : SimpleGraph V) [DecidableEq V] :
    DecidableEq (IndepFinset G) := fun s t ↦ by
  cases s; cases t
  simp only [IndepFinset.mk.injEq]
  exact inferInstanceAs (Decidable (_ = _))

instance instFintypeIndepFinset [Fintype V] (G : SimpleGraph V) : Fintype (IndepFinset G) := by
  classical
  exact Fintype.ofEquiv {s : Finset V // G.IsIndepSet (s : Set V)}
    { toFun := fun s ↦ ⟨s.val, s.property⟩
      invFun := fun s ↦ ⟨s.val, s.isIndep⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The empty independent vertex subset. -/
def IndepFinset.empty (G : SimpleGraph V) : IndepFinset G where
  val := ∅
  isIndep := by simp

/-- The singleton independent vertex subset `{v}` for `v : V`. -/
def IndepFinset.singleton (G : SimpleGraph V) (v : V) : IndepFinset G where
  val := {v}
  isIndep := by simp

@[simp] lemma IndepFinset.mem_singleton {G : SimpleGraph V} (u v : V) :
    u ∈ (IndepFinset.singleton G v).val ↔ u = v := Finset.mem_singleton

/-- Left coordinate projection of an independent finset in `G.orProd H`. -/
def IndepFinset.imageFst [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph W}
    (s : IndepFinset (G.orProd H)) : IndepFinset G where
  val := s.val.image Prod.fst
  isIndep := by
    have h := (isIndepSet_orProd_iff.mp s.isIndep).1
    simpa [Finset.coe_image] using h

/-- Right coordinate projection of an independent finset in `G.orProd H`. -/
def IndepFinset.imageSnd [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (s : IndepFinset (G.orProd H)) : IndepFinset H where
  val := s.val.image Prod.snd
  isIndep := by
    have h := (isIndepSet_orProd_iff.mp s.isIndep).2
    simpa [Finset.coe_image] using h

/-- Cartesian product of independent finsets in `G` and `H`, forming an independent finset in
`G.orProd H`. -/
def IndepFinset.prod {G : SimpleGraph V} {H : SimpleGraph W} (s : IndepFinset G)
    (t : IndepFinset H) : IndepFinset (G.orProd H) where
  val := s.val ×ˢ t.val
  isIndep := isIndepSet_prod_orProd s.isIndep t.isIndep

@[simp] lemma IndepFinset.mem_imageFst [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph W}
    {s : IndepFinset (G.orProd H)} {v : V} :
    v ∈ (IndepFinset.imageFst s).val ↔ ∃ w : W, (v, w) ∈ s.val := by
  simp [IndepFinset.imageFst]

@[simp] lemma IndepFinset.mem_imageSnd [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {s : IndepFinset (G.orProd H)} {w : W} :
    w ∈ (IndepFinset.imageSnd s).val ↔ ∃ v : V, (v, w) ∈ s.val := by
  simp [IndepFinset.imageSnd]

@[simp] lemma IndepFinset.mem_prod {G : SimpleGraph V} {H : SimpleGraph W}
    {s : IndepFinset G} {t : IndepFinset H} {z : V × W} :
    z ∈ (IndepFinset.prod s t).val ↔ z.1 ∈ s.val ∧ z.2 ∈ t.val := Finset.mem_product

/-- Mapping an `IndepFinset G` forward along a graph isomorphism `e : G ≃g H`. -/
def IndepFinset.mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : IndepFinset G) : IndepFinset H where
  val := s.val.map e.toEquiv.toEmbedding
  isIndep := by
    intro x hx y hy hne hadj
    simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    exact s.isIndep hu hv (fun h ↦ hne (congrArg e h)) (e.map_rel_iff.mp hadj)

@[simp] lemma IndepFinset.mem_mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : IndepFinset G) (w : W) :
    w ∈ (s.mapIso e).val ↔ e.symm w ∈ s.val := by
  dsimp [IndepFinset.mapIso]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (e.symm_apply_apply v).symm ▸ hv,
    fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩⟩

end IndepFinset

end SimpleGraph

namespace InformationTheory

/-! ### 1. Covering Channels, Körner Entropy, Attainment, and Chromatic Bound -/

section KornerDefs

variable {V : Type*}

/-- A discrete channel `K : DiscreteChannel V (SimpleGraph.IndepFinset G)` is a **covering
channel** for `G` if `K v s ≠ 0` implies `v ∈ s.val`. -/
def IsCoveringChannel (G : SimpleGraph V) (K : DiscreteChannel V (SimpleGraph.IndepFinset G)) :
    Prop :=
  ∀ (v : V) (s : SimpleGraph.IndepFinset G), K v s ≠ 0 → v ∈ s.val

/-- Definitional unfolding of `IsCoveringChannel`. -/
lemma isCoveringChannel_def (G : SimpleGraph V)
    (K : DiscreteChannel V (SimpleGraph.IndepFinset G)) :
    IsCoveringChannel G K =
      ∀ (v : V) (s : SimpleGraph.IndepFinset G), K v s ≠ 0 → v ∈ s.val := rfl

/-- Unfolding equivalence for `IsCoveringChannel`. -/
@[simp, grind =] lemma isCoveringChannel_iff {G : SimpleGraph V}
    {K : DiscreteChannel V (SimpleGraph.IndepFinset G)} :
    IsCoveringChannel G K ↔
      ∀ (v : V) (s : SimpleGraph.IndepFinset G), K v s ≠ 0 → v ∈ s.val := Iff.rfl

lemma IsCoveringChannel.mem_of_ne_zero {G : SimpleGraph V}
    {K : DiscreteChannel V (SimpleGraph.IndepFinset G)} (hK : IsCoveringChannel G K)
    {v : V} {s : SimpleGraph.IndepFinset G} (h : K v s ≠ 0) : v ∈ s.val :=
  hK v s h

lemma IsCoveringChannel.mem_support {G : SimpleGraph V}
    {K : DiscreteChannel V (SimpleGraph.IndepFinset G)} (hK : IsCoveringChannel G K)
    {v : V} {s : SimpleGraph.IndepFinset G} (h : s ∈ (K v).support) : v ∈ s.val :=
  hK v s ((K v).mem_support_iff s |>.mp h)

/-- Deterministic singleton covering channel sending `v` to `{v}` with probability `1`. -/
def singletonCoveringChannel (G : SimpleGraph V) :
    DiscreteChannel V (SimpleGraph.IndepFinset G) :=
  fun v ↦ PMF.pure (SimpleGraph.IndepFinset.singleton G v)

lemma isCoveringChannel_singletonCoveringChannel (G : SimpleGraph V) :
    IsCoveringChannel G (singletonCoveringChannel G) := by
  intro v s hs
  have hmem : s ∈ (PMF.pure (SimpleGraph.IndepFinset.singleton G v)).support := hs
  rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
  subst hmem
  simp

/-- **Körner graph entropy** $H_\kappa(G, p)$ (in bits) of a finite probabilistic graph `(G, p)`:
the infimum of `channelMutualInfo p K` over all covering channels `K` of `G`. -/
def kornerEntropy [Fintype V] (G : SimpleGraph V) (p : PMF V) : ℝ :=
  sInf ((fun K : DiscreteChannel V (SimpleGraph.IndepFinset G) ↦ channelMutualInfo p K) ''
    {K | IsCoveringChannel G K})

/-- Definitional unfolding of `kornerEntropy`. -/
lemma kornerEntropy_def [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    kornerEntropy G p =
      sInf ((fun K : DiscreteChannel V (SimpleGraph.IndepFinset G) ↦ channelMutualInfo p K) ''
        {K | IsCoveringChannel G K}) := rfl

private lemma exists_coveringChannel_forall_le [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    ∃ K₀ : DiscreteChannel V (SimpleGraph.IndepFinset G),
      IsCoveringChannel G K₀ ∧
        ∀ K : DiscreteChannel V (SimpleGraph.IndepFinset G),
          IsCoveringChannel G K → channelMutualInfo p K₀ ≤ channelMutualInfo p K := by
  classical
  let W := SimpleGraph.IndepFinset G
  let Δ : Set (V → W → ℝ) :=
    {k | (∀ v s, 0 ≤ k v s) ∧ (∀ v, ∑ s : W, k v s = 1) ∧ (∀ v s, v ∉ s.val → k v s = 0)}
  have hΔ_eq : Δ = (⋂ (v : V) (s : W), {k : V → W → ℝ | 0 ≤ k v s}) ∩
      (⋂ v : V, {k : V → W → ℝ | ∑ s : W, k v s = 1}) ∩
      (⋂ (v : V) (s : W), {k : V → W → ℝ | v ∉ s.val → k v s = 0}) := by
    ext k; simp [Δ, and_assoc]
  have hev : ∀ (v : V) (s : W), Continuous (fun k : V → W → ℝ ↦ k v s) := fun _ _ ↦ by
    fun_prop
  have hsum : ∀ (v : V), Continuous (fun k : V → W → ℝ ↦ ∑ s : W, k v s) := fun _ ↦ by
    fun_prop
  have hΔ_closed : IsClosed Δ := by
    rw [hΔ_eq]
    refine ((isClosed_iInter fun v ↦ isClosed_iInter fun s ↦
      isClosed_le continuous_const (hev v s)).inter
      (isClosed_iInter fun v ↦ isClosed_eq (hsum v) continuous_const)).inter
      (isClosed_iInter fun v ↦ isClosed_iInter fun s ↦ ?_)
    by_cases hv : v ∈ s.val
    · simp [hv]
    · simp only [hv, not_false_eq_true, true_imp_iff]
      exact isClosed_eq (hev v s) continuous_const
  have hΔ_sub : Δ ⊆ Set.Icc (0 : V → W → ℝ) 1 := fun k ⟨hk0, hk1, _⟩ ↦
    ⟨fun v s ↦ hk0 v s, fun v s ↦
      (Finset.single_le_sum (fun s' _ ↦ hk0 v s') (Finset.mem_univ s)).trans_eq (hk1 v)⟩
  have hΔ_comp : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub
  let u₀ : V → W → ℝ := fun v s ↦ (singletonCoveringChannel G v s).toReal
  have hu₀_mem : u₀ ∈ Δ :=
    ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun v ↦ (singletonCoveringChannel G v).sum_toReal_eq_one,
      fun v s hvs ↦ by
        have h0 : singletonCoveringChannel G v s = 0 := by
          by_contra hne
          exact hvs (isCoveringChannel_singletonCoveringChannel G v s hne)
        simp [u₀, h0]⟩
  let Φ : (V → W → ℝ) → ℝ := fun k ↦
    ((∑ s : W, Real.negMulLog (∑ v : V, (p v).toReal * k v s)) -
      ∑ v : V, (p v).toReal * ∑ s : W, Real.negMulLog (k v s)) / Real.log 2
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  have hΦ_eq : ∀ K : DiscreteChannel V W,
      Φ (fun v s ↦ (K v s).toReal) = channelMutualInfo p K := fun K ↦ by
    dsimp [Φ]
    rw [channelMutualInfo_def]
    simp_rw [pmfShannonEntropyReal_def, toReal_channelOutputPMF_apply]
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := hΔ_comp.exists_isMinOn ⟨u₀, hu₀_mem⟩ hΦ_cont.continuousOn
  rcases hk₀_mem with ⟨hk₀_nn, hk₀_sum, hk₀_cov⟩
  let K₀ : DiscreteChannel V W := fun v ↦
    PMF.ofFintype (fun s ↦ ENNReal.ofReal (k₀ v s)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hk₀_nn v s, hk₀_sum v, ENNReal.ofReal_one])
  have hK₀_toReal : (fun v s ↦ (K₀ v s).toReal) = k₀ := by
    funext v s; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hk₀_nn v s)]
  have hK₀_cov : IsCoveringChannel G K₀ := fun v s hs ↦ by
    by_contra hnot
    apply hs
    change ENNReal.ofReal (k₀ v s) = 0
    rw [hk₀_cov v s hnot, ENNReal.ofReal_zero]
  refine ⟨K₀, hK₀_cov, fun K hK ↦ ?_⟩
  rw [← hΦ_eq K₀, ← hΦ_eq K, hK₀_toReal]
  exact hk₀_min ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun v ↦ (K v).sum_toReal_eq_one,
    fun v s hnot ↦ by
      have h0 : K v s = 0 := by by_contra hne; exact hnot (hK v s hne)
      simp [h0]⟩

/-- An optimal covering channel attaining `kornerEntropy G p` always exists. -/
theorem exists_coveringChannel_eq_kornerEntropy [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    ∃ K : DiscreteChannel V (SimpleGraph.IndepFinset G),
      IsCoveringChannel G K ∧ channelMutualInfo p K = kornerEntropy G p := by
  obtain ⟨K₀, hK₀_cov, hK₀_min⟩ := exists_coveringChannel_forall_le G p
  have hleast : IsLeast
      ((fun K : DiscreteChannel V (SimpleGraph.IndepFinset G) ↦ channelMutualInfo p K) ''
        {K | IsCoveringChannel G K})
      (channelMutualInfo p K₀) :=
    ⟨⟨K₀, hK₀_cov, rfl⟩, by rintro _ ⟨K, hK, rfl⟩; exact hK₀_min K hK⟩
  exact ⟨K₀, hK₀_cov, hleast.csInf_eq.symm⟩

/-- Every covering channel `K` of `G` satisfies `kornerEntropy G p ≤ channelMutualInfo p K`. -/
theorem kornerEntropy_le [Fintype V] {G : SimpleGraph V} (p : PMF V)
    {K : DiscreteChannel V (SimpleGraph.IndepFinset G)} (hK : IsCoveringChannel G K) :
    kornerEntropy G p ≤ channelMutualInfo p K := by
  rw [kornerEntropy_def]
  refine csInf_le ⟨0, ?_⟩ ⟨K, hK, rfl⟩
  rintro _ ⟨K', _, rfl⟩
  exact channelMutualInfo_nonneg p K'

/-- Körner graph entropy is always nonnegative. -/
theorem kornerEntropy_nonneg [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    0 ≤ kornerEntropy G p := by
  obtain ⟨K, _, hK⟩ := exists_coveringChannel_eq_kornerEntropy G p
  rw [← hK]
  exact channelMutualInfo_nonneg p K

/-- Single-letter chromatic upper bound: `kornerEntropy G p ≤ chromaticEntropy G p`. -/
theorem kornerEntropy_le_chromaticEntropy [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    kornerEntropy G p ≤ chromaticEntropy G p := by
  classical
  obtain ⟨c, hc⟩ := exists_coloring_eq_chromaticEntropy G p
  let classOf : V → SimpleGraph.IndepFinset G := fun k ↦
    { val := Finset.univ.filter fun u ↦ c u = k
      isIndep := by
        intro u hu v hv _ hadj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact c.valid hadj (hu.trans hv.symm) }
  let K : DiscreteChannel V (SimpleGraph.IndepFinset G) := fun v ↦ PMF.pure (classOf (c v))
  have hK : IsCoveringChannel G K := fun v s hs ↦ by
    have hmem : s ∈ (PMF.pure (classOf (c v))).support := hs
    rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    simp [classOf]
  have hcond0 : ∑ v : V, (p v).toReal * pmfShannonEntropyReal (K v) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by simp [K]
  have hout : channelOutputPMF p K = (p.map c).map classOf := by
    rw [channelOutputPMF_def, PMF.map_comp]
    ext s
    rw [PMF.bind_apply, PMF.map_apply]
    exact tsum_congr fun v ↦ by by_cases h : s = classOf (c v) <;> simp [K, h]
  have hinj : Set.InjOn classOf (p.map c).support := by
    intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨v₁, _, rfl⟩ := (PMF.mem_support_map_iff c p k₁).mp hk₁
    have hmem : v₁ ∈ (classOf (c v₁)).val := by simp [classOf]
    rw [heq] at hmem
    simpa [classOf] using hmem
  have hmi : channelMutualInfo p K = pmfEntropyBase 2 (p.map c) := by
    rw [channelMutualInfo_def, hcond0, sub_zero, hout, ← pmfEntropyBase_two_eq]
    exact (pmfEntropyBase_map_eq_iff (by norm_num) (p.map c) classOf).mpr hinj
  rw [← hc, ← hmi]
  exact kornerEntropy_le p hK

/-- Körner graph entropy never exceeds `pmfEntropyBase 2 p`. -/
theorem kornerEntropy_le_pmfEntropyBase [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    kornerEntropy G p ≤ pmfEntropyBase 2 p :=
  (kornerEntropy_le_chromaticEntropy G p).trans (chromaticEntropy_le_pmfEntropyBase G p)

/-- Körner graph entropy never exceeds `Real.logb 2 (Fintype.card V)`. -/
theorem kornerEntropy_le_logb_card [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    kornerEntropy G p ≤ Real.logb 2 (Fintype.card V) :=
  (kornerEntropy_le_pmfEntropyBase G p).trans (pmfEntropyBase_le_logb_card p)

end KornerDefs

/-! ### 2. Special Graphs, Complete Multipartite Graphs, and Isomorphism Invariance -/

section SpecialAndIso

variable {V W α : Type*}

/-- Körner entropy of an edgeless graph `⊥` vanishes. -/
@[simp] theorem kornerEntropy_bot [Fintype V] (p : PMF V) :
    kornerEntropy (⊥ : SimpleGraph V) p = 0 :=
  le_antisymm ((kornerEntropy_le_chromaticEntropy ⊥ p).trans_eq (chromaticEntropy_bot p))
    (kornerEntropy_nonneg ⊥ p)

/-- Körner entropy of any graph under a point mass `PMF.pure v` vanishes. -/
@[simp] theorem kornerEntropy_pure [Fintype V] (G : SimpleGraph V) (v : V) :
    kornerEntropy G (PMF.pure v) = 0 :=
  le_antisymm ((kornerEntropy_le_chromaticEntropy G (PMF.pure v)).trans_eq
    (chromaticEntropy_pure G v)) (kornerEntropy_nonneg G (PMF.pure v))

/-- Körner entropy of a complete multipartite pullback `SimpleGraph.comap φ ⊤` equals
`pmfEntropyBase 2 (p.map φ)`. -/
@[simp] theorem kornerEntropy_comap_top [Fintype V] [Fintype α] (φ : V → α) (p : PMF V) :
    kornerEntropy (SimpleGraph.comap φ ⊤) p = pmfEntropyBase 2 (p.map φ) := by
  classical
  refine le_antisymm ?_ ?_
  · exact (kornerEntropy_le_chromaticEntropy _ p).trans_eq (chromaticEntropy_comap_top φ p)
  · obtain ⟨K, hK, hKeq⟩ := exists_coveringChannel_eq_kornerEntropy (SimpleGraph.comap φ ⊤) p
    rw [← hKeq]
    obtain ⟨v₀, _⟩ := p.support_nonempty
    let ψ : SimpleGraph.IndepFinset (SimpleGraph.comap φ ⊤) → α := fun s ↦
      if h : s.val.Nonempty then φ h.choose else φ v₀
    have hpost : ∀ v : V, (K v).map ψ = PMF.pure (φ v) := fun v ↦ by
      ext a
      rw [PMF.map_apply, PMF.pure_apply]
      by_cases ha : a = φ v
      · subst ha
        have hsum : (∑' s : SimpleGraph.IndepFinset (SimpleGraph.comap φ ⊤),
            if φ v = ψ s then K v s else 0) = ∑' s, K v s := by
          refine tsum_congr fun s ↦ ?_
          by_cases hs : K v s = 0
          · simp [hs]
          · have hv_mem : v ∈ s.val := hK v s hs
            have hne : s.val.Nonempty := ⟨v, hv_mem⟩
            have hψ : ψ s = φ hne.choose := dite_eq_left hne
            have heq : φ v = φ hne.choose := by
              by_contra hneq
              exact s.isIndep hv_mem hne.choose_spec
                (fun h ↦ hneq (congrArg φ h)) (by simpa using hneq)
            simp [hψ, heq]
        rw [hsum, (K v).tsum_coe]; simp
      · have h0 : (∑' s : SimpleGraph.IndepFinset (SimpleGraph.comap φ ⊤),
            if a = ψ s then K v s else 0) = 0 :=
          tsum_eq_zero_iff.mpr fun s ↦ by
            by_cases hs : K v s = 0
            · simp [hs]
            · have hv_mem : v ∈ s.val := hK v s hs
              have hne : s.val.Nonempty := ⟨v, hv_mem⟩
              have hψ : ψ s = φ hne.choose := dite_eq_left hne
              have heq : φ v = φ hne.choose := by
                by_contra hneq
                exact s.isIndep hv_mem hne.choose_spec
                  (fun h ↦ hneq (congrArg φ h)) (by simpa using hneq)
              have hne_a : a ≠ ψ s := by rw [hψ, ← heq]; exact ha
              simp [hne_a]
        rw [h0]; simp [ha]
    have hle := channelMutualInfo_map_le p K ψ
    have hdet : channelMutualInfo p (fun v ↦ (K v).map ψ) = pmfEntropyBase 2 (p.map φ) := by
      simp_rw [hpost]
      have hcond0 : ∑ v : V, (p v).toReal * pmfShannonEntropyReal (PMF.pure (φ v)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      have hout : channelOutputPMF p (fun v ↦ PMF.pure (φ v)) = p.map φ := by
        rw [channelOutputPMF_def]
        exact PMF.bind_pure_comp φ p
      rw [channelMutualInfo_def, hout, hcond0, sub_zero, pmfEntropyBase_two_eq]
    rwa [hdet] at hle

/-- Körner entropy of a complete graph `⊤` equals `pmfEntropyBase 2 p`. -/
@[simp] theorem kornerEntropy_top [Fintype V] (p : PMF V) :
    kornerEntropy (⊤ : SimpleGraph V) p = pmfEntropyBase 2 p := by
  have htop : (⊤ : SimpleGraph V) = SimpleGraph.comap id ⊤ := by ext; simp
  rw [htop, kornerEntropy_comap_top, PMF.map_id]

/-- For every complete multipartite graph, Körner entropy equals chromatic entropy:
$H_\kappa(G, p) = H_\chi(G, p)$. -/
theorem kornerEntropy_eq_chromaticEntropy_of_isCompleteMultipartite [Fintype V]
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) (p : PMF V) :
    kornerEntropy G p = chromaticEntropy G p := by
  classical
  let _ : Fintype (Quotient hG.setoid) := inferInstance
  have heq : G = SimpleGraph.comap (Quotient.mk hG.setoid) ⊤ := by
    ext u v
    simp only [SimpleGraph.comap_adj, SimpleGraph.top_adj, ne_eq, Quotient.eq]
    exact (not_not (a := G.Adj u v)).symm
  rw [heq, kornerEntropy_comap_top, chromaticEntropy_comap_top]

/-- Probabilistic graph isomorphisms preserve `kornerEntropy`. -/
theorem kornerEntropy_eq_of_isProbIso [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {p₁ : PMF V}
    {G₂ : SimpleGraph W} {p₂ : PMF W} (h : G₁.IsProbIso p₁ G₂ p₂) :
    kornerEntropy G₁ p₁ = kornerEntropy G₂ p₂ := by
  classical
  obtain ⟨e, he⟩ := (SimpleGraph.isProbIso_iff G₁ p₁ G₂ p₂).mp h
  let mapK₁ : DiscreteChannel V (SimpleGraph.IndepFinset G₁) →
      DiscreteChannel W (SimpleGraph.IndepFinset G₂) :=
    fun K w ↦ (K (e.symm w)).map (SimpleGraph.IndepFinset.mapIso e)
  have hmap_mi : ∀ K, channelMutualInfo p₂ (mapK₁ K) = channelMutualInfo p₁ K := fun K ↦ by
    have hinj : Function.Injective (SimpleGraph.IndepFinset.mapIso e) := by
      intro s₁ s₂ h12
      ext v
      have hv := SimpleGraph.IndepFinset.mem_mapIso e s₁ (e v)
      have hv2 := SimpleGraph.IndepFinset.mem_mapIso e s₂ (e v)
      rw [h12] at hv
      simpa using hv.symm.trans hv2
    have hpre : channelMutualInfo p₂ (mapK₁ K) =
        channelMutualInfo (p₂.map e.symm)
          (fun v ↦ (K v).map (SimpleGraph.IndepFinset.mapIso e)) := by
      rw [← channelMutualInfo_comp_left p₂ _ e.symm]
      rfl
    have hp₂ : p₂.map e.symm = p₁ := by
      rw [← he, PMF.map_comp]
      have hid : e.symm ∘ e = id := funext fun v ↦ e.symm_apply_apply v
      rw [hid, PMF.map_id]
    rw [hpre, hp₂]
    have hout : channelOutputPMF p₁ (fun v ↦ (K v).map (SimpleGraph.IndepFinset.mapIso e)) =
        (channelOutputPMF p₁ K).map (SimpleGraph.IndepFinset.mapIso e) := by
      rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
    rw [channelMutualInfo_def, channelMutualInfo_def, hout,
      pmfShannonEntropyReal_map_of_injective _ hinj]
    congr 2
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [pmfShannonEntropyReal_map_of_injective _ hinj]
  refine le_antisymm ?_ ?_
  · obtain ⟨K₂, hK₂, hK₂_eq⟩ := exists_coveringChannel_eq_kornerEntropy G₂ p₂
    let K₁ : DiscreteChannel V (SimpleGraph.IndepFinset G₁) :=
      fun v ↦ (K₂ (e v)).map (SimpleGraph.IndepFinset.mapIso e.symm)
    have hK₁ : IsCoveringChannel G₁ K₁ := fun v s hs ↦ by
      have hmem : s ∈ ((K₂ (e v)).map (SimpleGraph.IndepFinset.mapIso e.symm)).support := hs
      rw [PMF.mem_support_map_iff] at hmem
      obtain ⟨t, ht, hts⟩ := hmem
      have hev : e v ∈ t.val := hK₂ (e v) t ht
      rw [← hts, SimpleGraph.IndepFinset.mem_mapIso]
      simpa using hev
    have hmapK : mapK₁ K₁ = K₂ := by
      funext w
      dsimp [mapK₁, K₁]
      rw [PMF.map_comp]
      have hcomp : SimpleGraph.IndepFinset.mapIso e ∘ SimpleGraph.IndepFinset.mapIso e.symm =
          id := by
        funext t
        ext y
        simp
      rw [hcomp, PMF.map_id]; simp
    calc kornerEntropy G₁ p₁
        ≤ channelMutualInfo p₁ K₁ := kornerEntropy_le p₁ hK₁
      _ = channelMutualInfo p₂ (mapK₁ K₁) := (hmap_mi K₁).symm
      _ = channelMutualInfo p₂ K₂ := by rw [hmapK]
      _ = kornerEntropy G₂ p₂ := hK₂_eq
  · obtain ⟨K₁, hK₁, hK₁_eq⟩ := exists_coveringChannel_eq_kornerEntropy G₁ p₁
    have hK₂ : IsCoveringChannel G₂ (mapK₁ K₁) := fun w s hs ↦ by
      have hmem : s ∈ ((K₁ (e.symm w)).map (SimpleGraph.IndepFinset.mapIso e)).support := hs
      rw [PMF.mem_support_map_iff] at hmem
      obtain ⟨t, ht, hts⟩ := hmem
      have hv : e.symm w ∈ t.val := hK₁ (e.symm w) t ht
      rw [← hts, SimpleGraph.IndepFinset.mem_mapIso]
      exact hv
    calc kornerEntropy G₂ p₂
        ≤ channelMutualInfo p₂ (mapK₁ K₁) := kornerEntropy_le p₂ hK₂
      _ = channelMutualInfo p₁ K₁ := hmap_mi K₁
      _ = kornerEntropy G₁ p₁ := hK₁_eq

/-- Pushing `p` forward along a graph isomorphism preserves `kornerEntropy`. -/
theorem kornerEntropy_map_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : PMF V) : kornerEntropy H (p.map e) = kornerEntropy G p :=
  (kornerEntropy_eq_of_isProbIso (SimpleGraph.Iso.isProbIso_map e p)).symm

end SpecialAndIso

/-! ### 3. Additivity of Körner Entropy under OR Products and OR Powers -/

section OrProductAdditivity

variable {V W : Type*}

private lemma map_prod_channelJointPMF_fst [Finite V] [Finite W] {α β : Type*}
    [Finite α] [Finite β] [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (p : PMF V) (q : PMF W)
    (K : DiscreteChannel (V × W) (α × β)) :
    (channelJointPMF (p.prod q) K).toMeasure.map (fun ω ↦ (ω.1.1, ω.2.1)) =
      (channelJointPMF p (fun v ↦ q.bind fun w ↦ (K (v, w)).map Prod.fst)).toMeasure := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hmap : (channelJointPMF (p.prod q) K).toMeasure.map (fun ω ↦ (ω.1.1, ω.2.1)) =
      ((channelJointPMF (p.prod q) K).map fun ω ↦ (ω.1.1, ω.2.1)).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
  rw [hmap]
  congr 1
  ext ⟨v, a⟩
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v]
  · trans p v * ∑ w' : W, q w' * ∑ b' : β, K (v, w') (a, b')
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, channelJointPMF_apply, PMF.prod_apply, mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ ↦ ?_
        simp [Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [channelJointPMF_apply]
      congr 1
      have hbind : (q.bind fun w ↦ (K (v, w)).map Prod.fst) a =
          ∑ w' : W, q w' * ((K (v, w')).map Prod.fst) a :=
        (PMF.bind_apply _ _ _).trans (tsum_fintype _)
      rw [hbind]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      congr 1
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ ↦ ?_
        simp [Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ a) h
  · intro v' _ hv'
    refine Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun a' _ ↦
      Finset.sum_eq_zero fun b' _ ↦ ?_
    simp [Ne.symm hv']
  · intro h; exact absurd (Finset.mem_univ v) h

private lemma map_prod_channelJointPMF_snd [Finite V] [Finite W] {α β : Type*}
    [Finite α] [Finite β] [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (p : PMF V) (q : PMF W)
    (K : DiscreteChannel (V × W) (α × β)) :
    (channelJointPMF (p.prod q) K).toMeasure.map (fun ω ↦ (ω.1.2, ω.2.2)) =
      (channelJointPMF q (fun w ↦ p.bind fun v ↦ (K (v, w)).map Prod.snd)).toMeasure := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hmap : (channelJointPMF (p.prod q) K).toMeasure.map (fun ω ↦ (ω.1.2, ω.2.2)) =
      ((channelJointPMF (p.prod q) K).map fun ω ↦ (ω.1.2, ω.2.2)).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
  rw [hmap]
  congr 1
  ext ⟨w, b⟩
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single w]
  · trans q w * ∑ v' : V, p v' * ∑ a' : α, K (v', w) (a', b)
    · have hrhs : q w * ∑ v' : V, p v' * ∑ a' : α, K (v', w) (a', b) =
          ∑ v' : V, ∑ a' : α, q w * p v' * K (v', w) (a', b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v' _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a' _ ↦ by ring
      rw [hrhs]
      refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, channelJointPMF_apply, PMF.prod_apply]
        ring
      · intro b' _ hb'
        simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [channelJointPMF_apply]
      congr 1
      have hbind : (p.bind fun v ↦ (K (v, w)).map Prod.snd) b =
          ∑ v' : V, p v' * ((K (v', w)).map Prod.snd) b :=
        (PMF.bind_apply _ _ _).trans (tsum_fintype _)
      rw [hbind]
      refine Finset.sum_congr rfl fun v' _ ↦ ?_
      congr 1
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun a' _ ↦ ?_
        simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ b) h
  · intro w' _ hw'
    refine Finset.sum_eq_zero fun v' _ ↦ Finset.sum_eq_zero fun a' _ ↦
      Finset.sum_eq_zero fun b' _ ↦ ?_
    simp [Ne.symm hw']
  · intro h; exact absurd (Finset.mem_univ w) h

/-- Binary OR-product upper bound:
$H_\kappa(G \vee H, p \times q) \le H_\kappa(G, p) + H_\kappa(H, q)$. -/
theorem kornerEntropy_orProd_le [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : PMF V) (q : PMF W) :
    kornerEntropy (G.orProd H) (p.prod q) ≤ kornerEntropy G p + kornerEntropy H q := by
  classical
  obtain ⟨K₁, hK₁, hK₁_eq⟩ := exists_coveringChannel_eq_kornerEntropy G p
  obtain ⟨K₂, hK₂, hK₂_eq⟩ := exists_coveringChannel_eq_kornerEntropy H q
  let prodSet : SimpleGraph.IndepFinset G × SimpleGraph.IndepFinset H →
      SimpleGraph.IndepFinset (G.orProd H) := fun st ↦ SimpleGraph.IndepFinset.prod st.1 st.2
  let K : DiscreteChannel (V × W) (SimpleGraph.IndepFinset (G.orProd H)) :=
    fun vw ↦ ((K₁ vw.1).prod (K₂ vw.2)).map prodSet
  have hK : IsCoveringChannel (G.orProd H) K := fun ⟨v, w⟩ st hst ↦ by
    have hmem : st ∈ (((K₁ v).prod (K₂ w)).map prodSet).support := hst
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨s, t⟩, hst_mem, rfl⟩ := hmem
    rw [PMF.mem_support_iff, PMF.prod_apply, mul_ne_zero_iff] at hst_mem
    exact SimpleGraph.IndepFinset.mem_prod.mpr ⟨hK₁ v s hst_mem.1, hK₂ w t hst_mem.2⟩
  have hmi_le : channelMutualInfo (p.prod q) K ≤
      channelMutualInfo p K₁ + channelMutualInfo q K₂ := by
    let K₀ : DiscreteChannel (V × W) (SimpleGraph.IndepFinset G × SimpleGraph.IndepFinset H) :=
      fun vw ↦ (K₁ vw.1).prod (K₂ vw.2)
    have hpost : K = fun vw ↦ (K₀ vw).map prodSet := rfl
    have hdpi : channelMutualInfo (p.prod q) K ≤ channelMutualInfo (p.prod q) K₀ :=
      hpost ▸ channelMutualInfo_map_le (p.prod q) K₀ prodSet
    have hout : channelOutputPMF (p.prod q) K₀ =
        (channelOutputPMF p K₁).prod (channelOutputPMF q K₂) := by
      ext ⟨s, t⟩
      rw [channelOutputPMF_apply_fintype, PMF.prod_apply, channelOutputPMF_apply_fintype,
        channelOutputPMF_apply_fintype, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [K₀, PMF.prod_apply]
      ring
    have hcond : (∑ vw : V × W, ((p.prod q) vw).toReal * pmfShannonEntropyReal (K₀ vw)) =
        (∑ v : V, (p v).toReal * pmfShannonEntropyReal (K₁ v)) +
          (∑ w : W, (q w).toReal * pmfShannonEntropyReal (K₂ w)) := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ v w, pmfShannonEntropyReal (K₀ (v, w)) =
          pmfShannonEntropyReal (K₁ v) + pmfShannonEntropyReal (K₂ w) := fun v w ↦ by
        have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
        have hbase := pmfEntropyBase_prod 2 (K₁ v) (K₂ w)
        simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
          ← add_div, div_left_inj₀ hlog2] at hbase
        exact hbase
      simp_rw [PMF.prod_apply, ENNReal.toReal_mul, hrow, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        have h1 : (∑ w : W, (p v).toReal * (q w).toReal * pmfShannonEntropyReal (K₁ v)) =
            (p v).toReal * pmfShannonEntropyReal (K₁ v) * ∑ w : W, (q w).toReal := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ by ring
        rw [h1, q.sum_toReal_eq_one, mul_one]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have h2 : (∑ v : V, (p v).toReal * (q w).toReal * pmfShannonEntropyReal (K₂ w)) =
            (∑ v : V, (p v).toReal) * ((q w).toReal * pmfShannonEntropyReal (K₂ w)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
        rw [h2, p.sum_toReal_eq_one, one_mul]
    have hout_ent : pmfShannonEntropyReal (channelOutputPMF (p.prod q) K₀) =
        pmfShannonEntropyReal (channelOutputPMF p K₁) +
          pmfShannonEntropyReal (channelOutputPMF q K₂) := by
      rw [hout]
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hbase := pmfEntropyBase_prod 2 (channelOutputPMF p K₁) (channelOutputPMF q K₂)
      simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        ← add_div, div_left_inj₀ hlog2] at hbase
      exact hbase
    have hmi_eq : channelMutualInfo (p.prod q) K₀ =
        channelMutualInfo p K₁ + channelMutualInfo q K₂ := by
      rw [channelMutualInfo_def, channelMutualInfo_def, channelMutualInfo_def, hout_ent, hcond,
        ← add_div]
      congr 1; ring
    exact hdpi.trans_eq hmi_eq
  rw [← hK₁_eq, ← hK₂_eq]
  exact (kornerEntropy_le (p.prod q) hK).trans hmi_le

/-- Binary OR-product lower bound:
$H_\kappa(G, p) + H_\kappa(H, q) \le H_\kappa(G \vee H, p \times q)$. -/
theorem le_kornerEntropy_orProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : PMF V) (q : PMF W) :
    kornerEntropy G p + kornerEntropy H q ≤ kornerEntropy (G.orProd H) (p.prod q) := by
  classical
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSpace W := ⊤
  let _ : MeasurableSpace (SimpleGraph.IndepFinset G) := ⊤
  let _ : MeasurableSpace (SimpleGraph.IndepFinset H) := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass W := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass (SimpleGraph.IndepFinset G) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass (SimpleGraph.IndepFinset H) := ⟨fun _ ↦ trivial⟩
  obtain ⟨K, hK, hK_eq⟩ := exists_coveringChannel_eq_kornerEntropy (G.orProd H) (p.prod q)
  rw [← hK_eq]
  let π : SimpleGraph.IndepFinset (G.orProd H) →
      SimpleGraph.IndepFinset G × SimpleGraph.IndepFinset H :=
    fun s ↦ (SimpleGraph.IndepFinset.imageFst s, SimpleGraph.IndepFinset.imageSnd s)
  let K' : DiscreteChannel (V × W) (SimpleGraph.IndepFinset G × SimpleGraph.IndepFinset H) :=
    fun vw ↦ (K vw).map π
  have hdpi : channelMutualInfo (p.prod q) K' ≤ channelMutualInfo (p.prod q) K :=
    channelMutualInfo_map_le (p.prod q) K π
  let K₁ : DiscreteChannel V (SimpleGraph.IndepFinset G) :=
    fun v ↦ q.bind fun w ↦ (K (v, w)).map SimpleGraph.IndepFinset.imageFst
  let K₂ : DiscreteChannel W (SimpleGraph.IndepFinset H) :=
    fun w ↦ p.bind fun v ↦ (K (v, w)).map SimpleGraph.IndepFinset.imageSnd
  have hK₁ : IsCoveringChannel G K₁ := fun v s₁ hs₁ ↦ by
    have hmem : s₁ ∈ (q.bind fun w ↦ (K (v, w)).map SimpleGraph.IndepFinset.imageFst).support := hs₁
    rw [PMF.mem_support_bind_iff] at hmem
    obtain ⟨w, _, hw⟩ := hmem
    rw [PMF.mem_support_map_iff] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    exact SimpleGraph.IndepFinset.mem_imageFst.mpr ⟨w, hK (v, w) s hs⟩
  have hK₂ : IsCoveringChannel H K₂ := fun w s₂ hs₂ ↦ by
    have hmem : s₂ ∈ (p.bind fun v ↦ (K (v, w)).map SimpleGraph.IndepFinset.imageSnd).support := hs₂
    rw [PMF.mem_support_bind_iff] at hmem
    obtain ⟨v, _, hw⟩ := hmem
    rw [PMF.mem_support_map_iff] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    exact SimpleGraph.IndepFinset.mem_imageSnd.mpr ⟨v, hK (v, w) s hs⟩
  let Ω := (V × W) × (SimpleGraph.IndepFinset G × SimpleGraph.IndepFinset H)
  let P : Measure Ω := (channelJointPMF (p.prod q) K').toMeasure
  let X : Ω → V := fun ω ↦ ω.1.1
  let Y : Ω → W := fun ω ↦ ω.1.2
  let S₁ : Ω → SimpleGraph.IndepFinset G := fun ω ↦ ω.2.1
  let S₂ : Ω → SimpleGraph.IndepFinset H := fun ω ↦ ω.2.2
  have hX : Measurable X := Measurable.of_discrete
  have hY : Measurable Y := Measurable.of_discrete
  have hS₁ : Measurable S₁ := Measurable.of_discrete
  have hS₂ : Measurable S₂ := Measurable.of_discrete
  have hXY : shannonEntropyRVReal (fun ω ↦ (X ω, Y ω)) P =
      shannonEntropyRVReal X P + shannonEntropyRVReal Y P := by
    have hmap_fst : P.map (fun ω ↦ (X ω, Y ω)) = (p.prod q).toMeasure := by
      have hid : (fun ω : (V × W) × (SimpleGraph.IndepFinset G × SimpleGraph.IndepFinset H) ↦
          (X ω, Y ω)) = Prod.fst := rfl
      rw [hid, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
    have hp_fst : (p.prod q).map Prod.fst = p := by
      ext v
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single v]
      · have hq1 : ∑ w : W, q w = 1 := (tsum_fintype q).symm.trans q.tsum_coe
        simp [PMF.prod_apply, ← Finset.mul_sum, hq1]
      · intro v' _ hv'
        exact Finset.sum_eq_zero fun w' _ ↦ by simp [Ne.symm hv']
      · intro h; exact absurd (Finset.mem_univ v) h
    have hq_snd : (p.prod q).map Prod.snd = q := by
      ext w
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_eq_single w]
      · have hp1 : ∑ v : V, p v = 1 := (tsum_fintype p).symm.trans p.tsum_coe
        simp [PMF.prod_apply, ← Finset.sum_mul, hp1]
      · intro w' _ hw'
        exact Finset.sum_eq_zero fun v' _ ↦ by simp [Ne.symm hw']
      · intro h; exact absurd (Finset.mem_univ w) h
    have hmap_X : P.map X = p.toMeasure := by
      have hcomp : X = Prod.fst ∘ fun ω ↦ (X ω, Y ω) := rfl
      rw [hcomp, ← Measure.map_map measurable_fst (hX.prodMk hY), hmap_fst,
        PMF.toMeasure_map _ _ measurable_fst, hp_fst]
    have hmap_Y : P.map Y = q.toMeasure := by
      have hcomp : Y = Prod.snd ∘ fun ω ↦ (X ω, Y ω) := rfl
      rw [hcomp, ← Measure.map_map measurable_snd (hX.prodMk hY), hmap_fst,
        PMF.toMeasure_map _ _ measurable_snd, hq_snd]
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      hmap_fst, hmap_X, hmap_Y, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
      shannonEntropyReal_toMeasure]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hbase := pmfEntropyBase_prod 2 p q
    simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      ← add_div, div_left_inj₀ hlog2] at hbase
    exact hbase
  have hcond_le : condEntropyRVReal (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (S₁ ω, S₂ ω)) P ≤
      condEntropyRVReal X S₁ P + condEntropyRVReal Y S₂ P := by
    rw [condEntropyRVReal_prod_left hX.aemeasurable hY.aemeasurable
      (hS₁.prodMk hS₂).aemeasurable]
    have h1 : condEntropyRVReal Y (fun ω ↦ (S₁ ω, S₂ ω)) P ≤ condEntropyRVReal Y S₂ P :=
      condEntropyRVReal_le_comp_right hY.aemeasurable (hS₁.prodMk hS₂).aemeasurable
        measurable_snd
    have h2 : condEntropyRVReal X (fun ω ↦ (Y ω, (S₁ ω, S₂ ω))) P ≤
        condEntropyRVReal X S₁ P := by
      have hcomp : S₁ = (fun z : W × (SimpleGraph.IndepFinset G × SimpleGraph.IndepFinset H) ↦
          z.2.1) ∘ fun ω ↦ (Y ω, (S₁ ω, S₂ ω)) := rfl
      rw [hcomp]
      exact condEntropyRVReal_le_comp_right hX.aemeasurable
        (hY.prodMk (hS₁.prodMk hS₂)).aemeasurable (measurable_fst.comp measurable_snd)
    linarith
  have hK₁_eq : (fun v ↦ q.bind fun w ↦ (K' (v, w)).map Prod.fst) = K₁ := by
    funext v; congr 1; funext w
    rw [show K' (v, w) = (K (v, w)).map π from rfl, PMF.map_comp]; rfl
  have hK₂_eq : (fun w ↦ p.bind fun v ↦ (K' (v, w)).map Prod.snd) = K₂ := by
    funext w; congr 1; funext v
    rw [show K' (v, w) = (K (v, w)).map π from rfl, PMF.map_comp]; rfl
  have hmi1 : (mutualInfoRV X S₁ P).toReal / Real.log 2 = channelMutualInfo p K₁ := by
    rw [mutualInfoRV_def, map_prod_channelJointPMF_fst p q K', toReal_mutualInfo_channelJointPMF,
      hK₁_eq]
  have hmi2 : (mutualInfoRV Y S₂ P).toReal / Real.log 2 = channelMutualInfo q K₂ := by
    rw [mutualInfoRV_def, map_prod_channelJointPMF_snd p q K', toReal_mutualInfo_channelJointPMF,
      hK₂_eq]
  have hmi12 : (mutualInfoRV (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (S₁ ω, S₂ ω)) P).toReal / Real.log 2 =
      channelMutualInfo (p.prod q) K' := by
    rw [mutualInfoRV_def, show P.map (fun ω ↦ ((X ω, Y ω), (S₁ ω, S₂ ω))) = P from Measure.map_id,
      toReal_mutualInfo_channelJointPMF]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hsub1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX.aemeasurable hS₁.aemeasurable
    (P := P)
  have hsub2 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY.aemeasurable hS₂.aemeasurable
    (P := P)
  have hsub12 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX.prodMk hY).aemeasurable
    (hS₁.prodMk hS₂).aemeasurable (P := P)
  have hmi_ineq : channelMutualInfo p K₁ + channelMutualInfo q K₂ ≤
      channelMutualInfo (p.prod q) K' := by
    rw [← hmi1, ← hmi2, ← hmi12, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hlog2.le
  exact (add_le_add (kornerEntropy_le p hK₁) (kornerEntropy_le q hK₂)).trans
    (hmi_ineq.trans hdpi)

/-- **Binary OR-product additivity of Körner graph entropy**:
$H_\kappa(G \vee H, p \times q) = H_\kappa(G, p) + H_\kappa(H, q)$. -/
theorem kornerEntropy_orProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : PMF V) (q : PMF W) :
    kornerEntropy (G.orProd H) (p.prod q) = kornerEntropy G p + kornerEntropy H q :=
  le_antisymm (kornerEntropy_orProd_le G H p q) (le_kornerEntropy_orProd G H p q)

private lemma kornerEntropy_piOrProd_fin (m : ℕ) :
    ∀ {W : Fin m → Type*} [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i))
      (p : ∀ i, PMF (W i)),
      kornerEntropy (SimpleGraph.piOrProd G) (PMF.pi p) =
        ∑ i : Fin m, kornerEntropy (G i) (p i) := by
  induction m with
  | zero =>
    intro W _ G p
    have hcard : Fintype.card (∀ i : Fin 0, W i) = 1 := by simp
    have h0 : kornerEntropy (SimpleGraph.piOrProd G) (PMF.pi p) = 0 :=
      le_antisymm
        (by
          simpa [hcard] using
            kornerEntropy_le_logb_card (SimpleGraph.piOrProd G) (PMF.pi p))
        (kornerEntropy_nonneg _ _)
    simp [h0]
  | succ m ih =>
    intro W _ G p
    let e : SimpleGraph.piOrProd G ≃g
        (G 0).orProd (SimpleGraph.piOrProd fun j : Fin m ↦ G j.succ) :=
      { toFun := fun f ↦ (f 0, Fin.tail f)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun f ↦ Fin.cons_self_tail f
        right_inv := fun q ↦ by ext <;> simp
        map_rel_iff' := by
          intro u v
          simp only [Equiv.coe_fn_mk, SimpleGraph.orProd_adj, SimpleGraph.piOrProd_adj]
          constructor
          · rintro (h0 | ⟨j, hj⟩)
            · exact ⟨0, h0⟩
            · exact ⟨j.succ, hj⟩
          · rintro ⟨k, hk⟩
            exact Fin.cases (fun h ↦ Or.inl h) (fun j h ↦ Or.inr ⟨j, h⟩) k hk }
    have hmap : (PMF.pi p).map e = (p 0).prod (PMF.pi fun j : Fin m ↦ p j.succ) := by
      classical
      ext ⟨w₀, w_tail⟩
      rw [PMF.map_apply, PMF.prod_apply, tsum_eq_single (Fin.cons w₀ w_tail)]
      · have hfix : (w₀, w_tail) = e (Fin.cons w₀ w_tail) := by ext <;> simp [e]
        simp only [hfix, ↓reduceIte, PMF.pi_apply, Fin.prod_univ_succ]
        rfl
      · intro f hf
        split_ifs with h
        · exfalso; apply hf
          have h0 : w₀ = f 0 := congrArg Prod.fst h
          have htail : w_tail = Fin.tail f := congrArg Prod.snd h
          subst h0; subst htail
          exact (Fin.cons_self_tail f).symm
        · rfl
    have heq : kornerEntropy (SimpleGraph.piOrProd G) (PMF.pi p) =
        kornerEntropy ((G 0).orProd (SimpleGraph.piOrProd fun j : Fin m ↦ G j.succ))
          ((p 0).prod (PMF.pi fun j : Fin m ↦ p j.succ)) := by
      rw [← hmap, kornerEntropy_map_iso e]
    rw [heq, kornerEntropy_orProd, ih, Fin.sum_univ_succ]

/-- **Indexed OR-product additivity of Körner graph entropy**:
$H_\kappa(\bigvee_i G_i, \prod_i p_i) = \sum_i H_\kappa(G_i, p_i)$. -/
theorem kornerEntropy_piOrProd {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) (p : ∀ i, PMF (W i)) :
    kornerEntropy (SimpleGraph.piOrProd G) (PMF.pi p) = ∑ i : ι, kornerEntropy (G i) (p i) := by
  classical
  let eIdx : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : SimpleGraph.piOrProd (fun j ↦ G (eIdx j)) ≃g SimpleGraph.piOrProd G :=
    SimpleGraph.Iso.piOrProdCongr eIdx fun _ ↦ SimpleGraph.Iso.refl
  have hmap : (PMF.pi fun j ↦ p (eIdx j)).map e = PMF.pi p := by
    ext x
    rw [PMF.map_apply, tsum_eq_single (fun j ↦ x (eIdx j))]
    · have hfix : x = e (fun j ↦ x (eIdx j)) := by
        funext i
        obtain ⟨j, rfl⟩ := eIdx.surjective i
        dsimp [e]
        rw [SimpleGraph.Iso.piOrProdCongr_apply_apply]
        rfl
      split_ifs with hc
      · rw [PMF.pi_apply]
        exact eIdx.prod_comp fun i ↦ p i (x i)
      · exact absurd hfix hc
    · intro g hg
      split_ifs with h
      · exfalso; apply hg
        funext j
        have h1 := congrFun h (eIdx j)
        dsimp [e] at h1
        rw [SimpleGraph.Iso.piOrProdCongr_apply_apply] at h1
        exact h1.symm
      · rfl
  have heq : kornerEntropy (SimpleGraph.piOrProd G) (PMF.pi p) =
      kornerEntropy (SimpleGraph.piOrProd fun j ↦ G (eIdx j)) (PMF.pi fun j ↦ p (eIdx j)) := by
    rw [← hmap, kornerEntropy_map_iso e]
  rw [heq, kornerEntropy_piOrProd_fin]
  exact eIdx.sum_comp fun i ↦ kornerEntropy (G i) (p i)

/-- **OR-power homogeneity of Körner graph entropy**:
$H_\kappa(G^{\vee n}, p^{\otimes n}) = n \cdot H_\kappa(G, p)$. -/
@[simp] theorem kornerEntropy_orPow [Fintype V] (G : SimpleGraph V) (p : PMF V) (n : ℕ) :
    kornerEntropy (G.orPow n) (PMF.pi fun _ : Fin n ↦ p) = (n : ℝ) * kornerEntropy G p := by
  rw [SimpleGraph.orPow_def, kornerEntropy_piOrProd, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

end OrProductAdditivity

end InformationTheory

end

