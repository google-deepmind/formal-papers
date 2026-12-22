module

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous

/-!
# Degree Moments, Monotone Coupling, and Extremal-Degree Concentration in `G(V, p)`

This module develops finite-vertex measurability and integrability, monotone stochastic-order
coupling, exact marginal degree laws and finite-`n` polynomial degree moments, graph-complement
extremal-degree duality, and multiplicative Chernoff extremal-degree concentration for the
binomial Erdős–Rényi random graph `G(V, p)`.

## Main declarations

- Finite expectation & discrete sum: `SimpleGraph.measurable_of_fintype_simpleGraph`,
  `SimpleGraph.integrable_binomialRandom_of_finite`, `SimpleGraph.integral_binomialRandom_eq_sum`.
- Monotone coupling: `SimpleGraph.integral_mono_of_monotone_binomialRandom`,
  `SimpleGraph.integral_anti_of_antitone_binomialRandom`,
  `SimpleGraph.binomialRandom_real_mono_of_isUpperSet`.
- Exact degree law & finite-`n` moments: `SimpleGraph.hasLaw_degree_binomialRandom`,
  `SimpleGraph.integral_card_edgeFinset_binomialRandom`,
  `SimpleGraph.integral_averageDegree_binomialRandom`, `SimpleGraph.integral_degree_binomialRandom`,
  `SimpleGraph.integral_degree_sq_binomialRandom`,
  `SimpleGraph.integral_degree_cube_binomialRandom`,
  `SimpleGraph.integral_sum_degree_sq_binomialRandom`,
  `SimpleGraph.integral_sum_degree_cube_binomialRandom`,
  `SimpleGraph.integral_adj_degree_mul_binomialRandom`,
  `SimpleGraph.integral_sum_edge_degree_mul_binomialRandom`.
- Complement symmetry & midpoint identity: `SimpleGraph.maxDegree_compl_eq`,
  `SimpleGraph.minDegree_compl_eq`, `SimpleGraph.integral_maxDegree_binomialRandom_symm`,
  `SimpleGraph.integral_minDegree_binomialRandom_symm`,
  `SimpleGraph.integral_maxDegree_add_minDegree_binomialRandom_symm`,
  `SimpleGraph.integral_maxDegree_add_minDegree_binomialRandom_half`.
- Isolated vertices, Chernoff tails, super-logarithmic limits & witness:
  `SimpleGraph.binomialRandom_real_minDegree_eq_zero_ge_one_sub_pow`,
  `SimpleGraph.binomialRandom_real_maxDegree_ge_le_exp`,
  `SimpleGraph.binomialRandom_real_minDegree_le_le_exp`,
  `SimpleGraph.binomialRandom_real_minDegree_eq_zero_le_exp`,
  `SimpleGraph.tendsto_pow_mul_binomialRandom_real_extremal_bad_zero`,
  `SimpleGraph.tendsto_pow_mul_binomialRandom_real_minDegree_eq_zero`,
  `SimpleGraph.tendsto_binomialRandom_real_one_le_minDegree`,
  `SimpleGraph.tendsto_integral_maxDegree_div_averageDegree_binomialRandom`,
  `SimpleGraph.tendsto_integral_minDegree_div_averageDegree_binomialRandom`,
  `SimpleGraph.tendsto_integral_maxDegree_add_minDegree_div_two_mul_averageDegree`,
  `SimpleGraph.exists_nontrivial_binomialRandom_degree_extremum_witness`.

## References

* Lukas Dijkstra, Andrei Gagarin, Vadim Zverovich, *Weighted domination models and randomized
  heuristics*, arXiv:2203.00799 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Filter MeasureTheory Measure ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Finite-vertex measurability, integrability, and discrete expectation -/

section FiniteExpectation

/-- Every function from `SimpleGraph V` on a finite vertex type `V` to any measurable space is
measurable, because `SimpleGraph V` is finite with measurable singletons. -/
@[fun_prop]
theorem measurable_of_fintype_simpleGraph {V α : Type*} [Finite V] [MeasurableSpace α]
    (f : SimpleGraph V → α) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

/-- Every function from `SimpleGraph V` on a finite vertex type `V` to a normed additive
commutative group is Bochner-integrable under `G(V, p)`. -/
theorem integrable_binomialRandom_of_finite {V E : Type*} [Finite V] [NormedAddCommGroup E]
    (f : SimpleGraph V → E) (p : unitInterval) : Integrable f G(V, p) :=
  Integrable.of_finite

/-- Discrete expectation formula for `G(V, p)` on a finite vertex type `V`: the Bochner integral
equals the finite sum of singleton real probabilities multiplied by observable values. -/
theorem integral_binomialRandom_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (f : SimpleGraph V → ℝ) :
    ∫ G, f G ∂G(V, p) = ∑ G : SimpleGraph V, (G(V, p)).real {G} * f G := by
  rw [integral_fintype (f := f) Integrable.of_finite]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _

end FiniteExpectation

/-! ### 2. Monotone observable expectation coupling -/

section MonotoneCoupling

private def powersetExp {α : Type*} [DecidableEq α]
    (U : Finset α) (p : unitInterval) (g : Finset α → ℝ) : ℝ :=
  ∑ s ∈ U.powerset, (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (U \ s).card * g s

private lemma powersetExp_insert {α : Type*} [DecidableEq α]
    {a : α} {U : Finset α} (ha : a ∉ U) (p : unitInterval) (g : Finset α → ℝ) :
    powersetExp (insert a U) p g =
      (1 - (p : ℝ)) * powersetExp U p g + (p : ℝ) * powersetExp U p (fun s ↦ g (insert a s)) := by
  unfold powersetExp
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image, Finset.mul_sum, Finset.mul_sum]
    · congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have has : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
        rw [Finset.insert_sdiff_of_notMem U has,
          Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_sdiff.mp h).1), pow_succ]; ring
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have has : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
        have hsd : insert a U \ insert a s = U \ s := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hxa : x = a <;> simp [hxa, ha]
        rw [Finset.card_insert_of_notMem has, hsd, pow_succ]; ring
    · intro s hs t ht heq
      have has : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
      have hat : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
      simpa [Finset.erase_insert has, Finset.erase_insert hat] using
        congrArg (fun u : Finset α ↦ u.erase a) heq
  · rw [Finset.disjoint_left]
    intro s hs himg
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp himg
    exact ha (Finset.mem_powerset.mp hs (Finset.mem_insert_self a t))

private lemma powersetExp_mono {α : Type*} [DecidableEq α] (U : Finset α)
    {p q : unitInterval} (hpq : p ≤ q) :
    ∀ {g : Finset α → ℝ}, Monotone g → powersetExp U p g ≤ powersetExp U q g := by
  induction U using Finset.induction with
  | empty => intro g _; simp [powersetExp]
  | @insert a U ha ih =>
    intro g hg
    rw [powersetExp_insert ha p g, powersetExp_insert ha q g]
    have hlo := ih hg
    have hhi := ih (fun _ _ hst ↦ hg (Finset.insert_subset_insert a hst))
    have hgap : powersetExp U q g ≤ powersetExp U q (fun s ↦ g (insert a s)) :=
      Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hg (Finset.subset_insert a s))
          (mul_nonneg (pow_nonneg q.property.1 _) (pow_nonneg (sub_nonneg.mpr q.property.2) _))
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left hhi p.property.1)
    have hpq' : (p : ℝ) ≤ (q : ℝ) := hpq
    nlinarith

private noncomputable def graphEquivNonDiagPowerset (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (nonDiagSym2Finset V).powerset where
  toFun G :=
    let _ := Classical.decPred (· ∈ G.edgeSet)
    ⟨G.edgeFinset, Finset.mem_powerset.mpr fun e he ↦
      mem_nonDiagSym2Finset_iff.mpr (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))⟩
  invFun E := fromEdgeSet (E.val : Set (Sym2 V))
  left_inv G := by classical simp
  right_inv E := Subtype.ext <| by
    classical
    ext e; simp only [mem_edgeFinset]
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, by
      simpa using mem_nonDiagSym2Finset_iff.mp (Finset.mem_powerset.mp E.property he)⟩⟩

private lemma integral_binomialRandom_eq_powersetExp {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (f : SimpleGraph V → ℝ) :
    ∫ G, f G ∂G(V, p) =
      powersetExp (nonDiagSym2Finset V) p (fun s ↦ f (fromEdgeSet (s : Set (Sym2 V)))) := by
  classical
  rw [integral_binomialRandom_eq_sum, powersetExp]
  let g : Finset (Sym2 V) → ℝ := fun s ↦
    (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (nonDiagSym2Finset V \ s).card *
      f (fromEdgeSet (s : Set (Sym2 V)))
  refine (Fintype.sum_equiv (graphEquivNonDiagPowerset V) _ (fun E ↦ g E.val) fun G ↦ ?_).trans
    (Finset.sum_coe_sort (nonDiagSym2Finset V).powerset g)
  have hsub : (graphEquivNonDiagPowerset V G).val ⊆ nonDiagSym2Finset V :=
    Finset.mem_powerset.mp (graphEquivNonDiagPowerset V G).property
  have hcard : (graphEquivNonDiagPowerset V G).val.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1
    ext e; simp [graphEquivNonDiagPowerset]
  have hleft : fromEdgeSet ((graphEquivNonDiagPowerset V G).val : Set (Sym2 V)) = G :=
    (graphEquivNonDiagPowerset V).left_inv G
  dsimp only [g]
  rw [hleft, binomialRandom_real_singleton,
    Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_nonDiagSym2Finset, hcard]

/-- **Monotone observable coupling for `G(V, p)`**: on any finite vertex type `V`, if
`f : SimpleGraph V → ℝ` is monotone in the spanning-subgraph order and `p ≤ q` in `[0, 1]`, then
`∫ G, f G ∂G(V, p) ≤ ∫ G, f G ∂G(V, q)`. -/
theorem integral_mono_of_monotone_binomialRandom {V : Type*} [Finite V]
    {f : SimpleGraph V → ℝ} (hf : Monotone f) {p q : unitInterval} (hpq : p ≤ q) :
    ∫ G, f G ∂G(V, p) ≤ ∫ G, f G ∂G(V, q) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [integral_binomialRandom_eq_powersetExp, integral_binomialRandom_eq_powersetExp]
  exact powersetExp_mono (nonDiagSym2Finset V) hpq
    fun _ _ hst ↦ hf (fromEdgeSet_mono (Finset.coe_subset.mpr hst))

/-- **Antitone observable coupling for `G(V, p)`**: on any finite vertex type `V`, if
`f : SimpleGraph V → ℝ` is antitone in the spanning-subgraph order and `p ≤ q` in `[0, 1]`, then
`∫ G, f G ∂G(V, q) ≤ ∫ G, f G ∂G(V, p)`. -/
theorem integral_anti_of_antitone_binomialRandom {V : Type*} [Finite V]
    {f : SimpleGraph V → ℝ} (hf : Antitone f) {p q : unitInterval} (hpq : p ≤ q) :
    ∫ G, f G ∂G(V, q) ≤ ∫ G, f G ∂G(V, p) := by
  simpa [integral_neg] using integral_mono_of_monotone_binomialRandom (V := V) (f := fun G ↦ -f G)
    (fun _ _ hle ↦ neg_le_neg (hf hle)) hpq

/-- **Monotonicity of increasing graph properties**: on any finite vertex type `V`, if `A` is an
upper set in `SimpleGraph V` and `p ≤ q` in `[0, 1]`, then `(G(V, p)).real A ≤ (G(V, q)).real A`. -/
theorem binomialRandom_real_mono_of_isUpperSet {V : Type*} [Finite V]
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) {p q : unitInterval} (hpq : p ≤ q) :
    (G(V, p)).real A ≤ (G(V, q)).real A := by
  have hm : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [← integral_indicator_one hm, ← integral_indicator_one hm]
  refine integral_mono_of_monotone_binomialRandom (fun G₁ G₂ hle ↦ ?_) hpq
  by_cases h₁ : G₁ ∈ A
  · simp [Set.indicator_of_mem h₁, Set.indicator_of_mem (hA hle h₁)]
  · by_cases h₂ : G₂ ∈ A <;> simp [h₁, h₂]

end MonotoneCoupling

/-! ### 3. Exact marginal laws and finite-`n` polynomial degree moments -/

section ExactDegreeMoments

private def starGraph {V : Type*} [DecidableEq V] (v : V) (s : Finset V) : SimpleGraph V :=
  fromEdgeSet ((s.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))

private lemma edgeSet_starGraph {V : Type*} [DecidableEq V] (v : V) {s : Finset V} (hv : v ∉ s) :
    (starGraph v s).edgeSet = ((s.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V)) := by
  have hdisj : Disjoint ((s.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))
      Sym2.diagSet := Set.disjoint_left.mpr fun e he hdiag ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact hv ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hw)
  rw [starGraph, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]

private lemma star_edge_ncard {V : Type*} [DecidableEq V] (v : V) {s : Finset V} (hv : v ∉ s) :
    (starGraph v s).edgeSet.ncard = s.card := by
  rw [edgeSet_starGraph v hv, Set.ncard_coe_finset]
  exact Finset.card_image_of_injOn fun _ _ _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- **Exact binomial degree marginal**: for any vertex `v` of a finite type `V` and edge probability
`p : unitInterval`, the random vertex degree `G ↦ G.degree v` under `G(V, p)` has exact law
`Bin(Fintype.card V - 1, p)`. -/
theorem hasLaw_degree_binomialRandom {V : Type*} [Fintype V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj] (v : V) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ G.degree v) Bin(Fintype.card V - 1, p) G(V, p) := by
  classical
  refine ⟨(measurable_of_fintype_simpleGraph _).aemeasurable,
    Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply (measurable_of_fintype_simpleGraph _) (measurableSet_singleton k),
    binomial_real_singleton]
  let U : Finset V := Finset.univ.erase v
  have hU : U.card = Fintype.card V - 1 := by simp [U]
  have hpre : (fun G : SimpleGraph V ↦ G.degree v) ⁻¹' {k} =
      ⋃ s ∈ U.powersetCard k, {G : SimpleGraph V | G.neighborFinset v = s} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_powersetCard,
      Set.mem_ofPred_eq]
    refine ⟨fun hk ↦ ⟨G.neighborFinset v, ⟨fun w hw ↦ Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ _⟩,
        by simpa [card_neighborFinset_eq_degree]⟩, rfl⟩,
      fun ⟨s, ⟨_, hsc⟩, hns⟩ ↦ by rw [← card_neighborFinset_eq_degree, hns, hsc]⟩
  have hdisj : Set.PairwiseDisjoint (↑(U.powersetCard k) : Set (Finset V))
      (fun s ↦ {G : SimpleGraph V | G.neighborFinset v = s}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpre, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ s ∈ U.powersetCard k,
      (G(V, p)).real {G : SimpleGraph V | G.neighborFinset v = s} =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card V - 1 - k) := by
    intro s hs
    obtain ⟨hsU, hscard⟩ := Finset.mem_powersetCard.mp hs
    have hvs : v ∉ s := fun hv ↦ (Finset.mem_erase.mp (hsU hv)).1 rfl
    have hvUs : v ∉ U \ s := fun hv ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).1 rfl
    have heq : {G : SimpleGraph V | G.neighborFinset v = s} =
        {G : SimpleGraph V |
          starGraph v s ≤ G ∧ Disjoint (starGraph v (U \ s)).edgeSet G.edgeSet} := by
      ext G
      simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_neighborFinset, ← edgeSet_subset_edgeSet,
        edgeSet_starGraph v hvs, edgeSet_starGraph v hvUs, Set.subset_def, Set.disjoint_left,
        Finset.mem_coe, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        mem_edgeSet]
      exact ⟨fun hG ↦ ⟨fun w hw ↦ (hG w).mpr hw, fun w hw hadj ↦ (Finset.mem_sdiff.mp hw).2
          ((hG w).mp hadj)⟩,
        fun ⟨hsub, hd⟩ w ↦ ⟨fun hadj ↦ by_contra fun hws ↦ hd w (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ w⟩, hws⟩) hadj,
          fun hws ↦ hsub w hws⟩⟩
    have hdisjH : Disjoint (starGraph v s).edgeSet (starGraph v (U \ s)).edgeSet := by
      rw [edgeSet_starGraph v hvs, edgeSet_starGraph v hvUs, Set.disjoint_left]
      rintro e he₁ he₂
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨w₂, hw₂, hs⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Finset.mem_sdiff.mp hw₂).2 hw₁
      · exact hvs hw₁
    rw [heq, binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _) hdisjH,
      star_edge_ncard v hvs, star_edge_ncard v hvUs, hscard,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsU, hU, hscard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hU]
  ring

private def binomSum (m : ℕ) (p : unitInterval) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) * f k

private lemma binomSum_const_one (m : ℕ) (p : unitInterval) : binomSum m p (fun _ ↦ 1) = 1 := by
  have h := add_pow (p : ℝ) (1 - (p : ℝ)) m
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans h.symm

private lemma binomSum_mul_cast (m : ℕ) (p : unitInterval) (f : ℕ → ℝ) :
    binomSum (m + 1) p (fun k ↦ (k : ℝ) * f k) =
      ((m + 1 : ℕ) : ℝ) * (p : ℝ) * binomSum m p (fun k ↦ f (k + 1)) := by
  unfold binomSum
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
  rw [show m + 1 - (k + 1) = m - k by omega, pow_succ]
  calc _ = ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        ((p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (m - k) * f (k + 1)) := by ring
    _ = _ := by rw [hc]; ring

private lemma binomSum_id (m : ℕ) (p : unitInterval) :
    binomSum m p (fun k ↦ (k : ℝ)) = (m : ℝ) * (p : ℝ) := by
  cases m with
  | zero => simp [binomSum]
  | succ m =>
    have h := binomSum_mul_cast m p (fun _ ↦ 1)
    simp only [mul_one, binomSum_const_one] at h; exact h

private lemma binomSum_desc2 (m : ℕ) (p : unitInterval) :
    binomSum m p (fun k ↦ (k : ℝ) * ((k : ℝ) - 1)) =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
  cases m with
  | zero => simp [binomSum]
  | succ m =>
    rw [binomSum_mul_cast m p (fun k : ℕ ↦ (k : ℝ) - 1),
      show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) - 1) = (fun k : ℕ ↦ (k : ℝ)) from
        funext fun k ↦ by push_cast; ring,
      binomSum_id, Nat.add_sub_cancel]; ring

private lemma binomSum_desc3 (m : ℕ) (p : unitInterval) :
    binomSum m p (fun k ↦ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * (p : ℝ) ^ 3 := by
  cases m with
  | zero => simp [binomSum]
  | succ m =>
    have hf : (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) =
        fun k : ℕ ↦ (k : ℝ) * (((k : ℝ) - 1) * ((k : ℝ) - 2)) := funext fun _ ↦ mul_assoc _ _ _
    rw [hf, binomSum_mul_cast m p (fun k : ℕ ↦ ((k : ℝ) - 1) * ((k : ℝ) - 2)),
      show (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2)) =
        (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1)) from funext fun k ↦ by push_cast; ring,
      binomSum_desc2]
    cases m with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, show m + 1 + 1 - 2 = m by omega]; ring

private lemma binomSum_sq (m : ℕ) (p : unitInterval) :
    binomSum m p (fun k ↦ (k : ℝ) ^ 2) =
      (m : ℝ) * (p : ℝ) + (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
  rw [← binomSum_id m p, ← binomSum_desc2 m p, binomSum, binomSum, binomSum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma binomSum_cube (m : ℕ) (p : unitInterval) :
    binomSum m p (fun k ↦ (k : ℝ) ^ 3) =
      (m : ℝ) * (p : ℝ) + 3 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 +
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * (p : ℝ) ^ 3 := by
  have h1 : 3 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 =
      3 * binomSum m p (fun k ↦ (k : ℝ) * ((k : ℝ) - 1)) := by rw [binomSum_desc2]; ring
  rw [← binomSum_id m p, h1, ← binomSum_desc3 m p, binomSum, binomSum, binomSum, binomSum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_degree_comp_binomialRandom {V : Type*} [Fintype V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj] (v : V) (p : unitInterval) (f : ℕ → ℝ) :
    ∫ G, f (G.degree v) ∂G(V, p) = binomSum (Fintype.card V - 1) p f := by
  have hlaw := hasLaw_degree_binomialRandom v p
  have hmap : ∫ G, f (G.degree v) ∂G(V, p) = ∫ k : ℕ, f k ∂Bin(Fintype.card V - 1, p) := by
    rw [← hlaw.map_eq, integral_map (measurable_of_fintype_simpleGraph _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  rw [hmap, integral_binomial, binomSum, ← Nat.range_succ_eq_Iic]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _

/-- **Expected edge count of `G(V, p)`**: `E[|E(G)|] = C(|V|, 2) * p`. -/
theorem integral_card_edgeFinset_binomialRandom {V : Type*} [Fintype V]
    [∀ G : SimpleGraph V, Fintype G.edgeSet] (p : unitInterval) :
    ∫ G, (G.edgeFinset.card : ℝ) ∂G(V, p) = ((Fintype.card V).choose 2 : ℝ) * (p : ℝ) := by
  classical
  have hcongr : (fun G : SimpleGraph V ↦ (G.edgeFinset.card : ℝ)) =
      fun G ↦ (G.edgeSet.ncard : ℝ) := funext fun G ↦ by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hcongr, ← inhomogeneousRandomMeasure_const_eq_binomialRandom V p,
    integral_ncard_edgeSet_inhomogeneousRandomMeasure]
  simp [card_nonDiagSym2Finset]

section DegreeMoments

variable {V : Type*} [Fintype V] [∀ G : SimpleGraph V, DecidableRel G.Adj]

/-- **Expected vertex degree under `G(V, p)`**: `E[G.degree v] = (|V| - 1) * p`. -/
theorem integral_degree_binomialRandom (v : V) (p : unitInterval) :
    ∫ G, (G.degree v : ℝ) ∂G(V, p) = ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) := by
  rw [integral_degree_comp_binomialRandom v p (fun k ↦ (k : ℝ)), binomSum_id]

/-- **Expected average degree of `G(V, p)`**: on any nonempty finite vertex type `V`,
`E[G.averageDegree] = (|V| - 1) * p`. -/
theorem integral_averageDegree_binomialRandom [Nonempty V] (p : unitInterval) :
    ∫ G, G.averageDegree ∂G(V, p) = ((Fintype.card V : ℝ) - 1) * (p : ℝ) := by
  simp_rw [averageDegree_eq_sum_degrees_div, integral_div,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, integral_degree_binomialRandom]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    Nat.cast_sub (Fintype.card_pos_iff.mpr ‹Nonempty V›), Nat.cast_one]

/-- **Second moment of a vertex degree under `G(V, p)`**:
`E[d_v ^ 2] = (|V| - 1) * p + (|V| - 1) * (|V| - 2) * p ^ 2`, written with natural-number
subtraction casts so that the formula holds unconditionally for all finite `V`. -/
theorem integral_degree_sq_binomialRandom (v : V) (p : unitInterval) :
    ∫ G, (G.degree v : ℝ) ^ 2 ∂G(V, p) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) +
        ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
  simpa [Nat.sub_sub] using
    (integral_degree_comp_binomialRandom v p (fun k ↦ (k : ℝ) ^ 2)).trans (binomSum_sq _ p)

/-- **Third moment of a vertex degree under `G(V, p)`**:
`E[d_v ^ 3] = (|V| - 1) * p + 3 * (|V| - 1) * (|V| - 2) * p ^ 2 +
  (|V| - 1) * (|V| - 2) * (|V| - 3) * p ^ 3`, holding unconditionally for all finite `V`. -/
theorem integral_degree_cube_binomialRandom (v : V) (p : unitInterval) :
    ∫ G, (G.degree v : ℝ) ^ 3 ∂G(V, p) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) +
        3 * ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 +
        ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) *
          ((Fintype.card V - 3 : ℕ) : ℝ) * (p : ℝ) ^ 3 := by
  simpa [Nat.sub_sub] using
    (integral_degree_comp_binomialRandom v p (fun k ↦ (k : ℝ) ^ 3)).trans (binomSum_cube _ p)

/-- **Expected sum of squared vertex degrees under `G(V, p)`**, holding unconditionally for all
finite `V` (including `|V| = 0, 1, 2`). -/
theorem integral_sum_degree_sq_binomialRandom (p : unitInterval) :
    ∫ G, (∑ u : V, (G.degree u : ℝ) ^ 2) ∂G(V, p) =
      (Fintype.card V : ℝ) *
        (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) +
          ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_degree_sq_binomialRandom]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Expected sum of cubed vertex degrees under `G(V, p)`**, holding unconditionally for all
finite `V` (including `|V| = 0, 1, 2, 3`). -/
theorem integral_sum_degree_cube_binomialRandom (p : unitInterval) :
    ∫ G, (∑ u : V, (G.degree u : ℝ) ^ 3) ∂G(V, p) =
      (Fintype.card V : ℝ) *
        (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) +
          3 * ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 +
          ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) *
            ((Fintype.card V - 3 : ℕ) : ℝ) * (p : ℝ) ^ 3) := by
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_degree_cube_binomialRandom]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end DegreeMoments

private noncomputable def edgeInd {V : Type*} (e : Sym2 V) (G : SimpleGraph V) : ℝ :=
  ({G' : SimpleGraph V | e ∈ G'.edgeSet}).indicator (1 : SimpleGraph V → ℝ) G

private lemma integral_edgeInd_prod_binomialRandom {V : Type*} [Finite V]
    (p : unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∫ G, (∏ e ∈ S, edgeInd e G) ∂G(V, p) = (p : ℝ) ^ S.card := by
  classical
  let H : SimpleGraph V := fromEdgeSet (S : Set (Sym2 V))
  have hdisj : Disjoint (S : Set (Sym2 V)) Sym2.diagSet :=
    Set.disjoint_left.mpr fun e he ↦ hS e (Finset.mem_coe.mp he)
  have hpt : (fun G : SimpleGraph V ↦ ∏ e ∈ S, edgeInd e G) =
      ({G : SimpleGraph V | H ≤ G}).indicator (1 : SimpleGraph V → ℝ) := funext fun G ↦ by
    by_cases hHG : H ≤ G
    · rw [Set.indicator_of_mem hHG, Pi.one_apply]
      refine Finset.prod_eq_one fun e he ↦ ?_
      have heH : e ∈ H.edgeSet := by
        rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]; exact Finset.mem_coe.mpr he
      simp [edgeInd, edgeSet_subset_edgeSet.mpr hHG heH]
    · rw [Set.indicator_of_notMem hHG]
      obtain ⟨e, heS, heG⟩ := Set.not_subset.mp fun hsub ↦ hHG <| by
        rw [← edgeSet_subset_edgeSet, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]; exact hsub
      exact Finset.prod_eq_zero (Finset.mem_coe.mp heS) (by simp [edgeInd, heG])
  rw [hpt, integral_indicator_one (Set.toFinite _).measurableSet,
    binomialRandom_real_le p (Set.toFinite _), edgeSet_fromEdgeSet, hdisj.sdiff_eq_left,
    Set.ncard_coe_finset]

private lemma degree_eq_one_add_sum_edgeInd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.degree u : ℝ) = 1 + ∑ w ∈ (Finset.univ.erase u).erase v, edgeInd s(u, w) G := by
  have hsub : G.neighborFinset u =
      insert v (((Finset.univ.erase u).erase v).filter (G.Adj u)) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    by_cases hwv : w = v
    · subst hwv; simp [huv]
    · exact ⟨fun huw ↦ Or.inr ⟨⟨hwv, (G.ne_of_adj huw).symm⟩, huw⟩,
        fun h ↦ h.elim (fun h ↦ h ▸ huv) fun h ↦ h.2⟩
  rw [← card_neighborFinset_eq_degree, hsub, Finset.card_insert_of_notMem (by simp),
    Nat.cast_add, Nat.cast_one, add_comm, Finset.card_filter, Nat.cast_sum]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun w _ ↦ by
    by_cases h : G.Adj u w <;> simp [edgeInd, h])

/-- **Edge-conditioned degree product expectation under `G(V, p)`**: for distinct vertices `u ≠ v`
of a finite type `V`, `E[1_{u ~ v} * d_u * d_v] = p * (1 + (|V| - 2) * p) ^ 2`. -/
theorem integral_adj_degree_mul_binomialRandom {V : Type*} [Fintype V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (p : unitInterval) :
    ∫ G, (if G.Adj u v then (G.degree u : ℝ) * (G.degree v : ℝ) else 0) ∂G(V, p) =
      (p : ℝ) * (1 + ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2 := by
  classical
  let R : Finset V := (Finset.univ.erase u).erase v
  have hR_card : R.card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.sub_sub]
  have hR_ne : ∀ {w}, w ∈ R → w ≠ v ∧ w ≠ u := fun hw ↦
    ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1⟩
  have hR_comm : (Finset.univ.erase v).erase u = R := by
    ext w; simp only [R, Finset.mem_erase]; tauto
  have hpt : ∀ G : SimpleGraph V,
      (if G.Adj u v then (G.degree u : ℝ) * (G.degree v : ℝ) else 0) =
        edgeInd s(u, v) G + (∑ w ∈ R, edgeInd s(u, v) G * edgeInd s(u, w) G) +
        (∑ z ∈ R, edgeInd s(u, v) G * edgeInd s(v, z) G) +
        (∑ w ∈ R, ∑ z ∈ R, edgeInd s(u, v) G * edgeInd s(u, w) G * edgeInd s(v, z) G) := fun G ↦ by
    by_cases hadj : G.Adj u v
    · have h1 : edgeInd s(u, v) G = 1 := by simp [edgeInd, hadj]
      rw [ite_eq_left hadj, degree_eq_one_add_sum_edgeInd G hadj,
        degree_eq_one_add_sum_edgeInd G hadj.symm, hR_comm]
      change (1 + ∑ w ∈ R, edgeInd s(u, w) G) * (1 + ∑ z ∈ R, edgeInd s(v, z) G) = _
      simp only [h1, one_mul]
      rw [mul_add, add_mul, add_mul, one_mul, mul_one, Finset.sum_mul_sum]; ring
    · simp [hadj, show edgeInd s(u, v) G = 0 by simp [edgeInd, hadj]]
  have hpair : ∀ {a b : Sym2 V}, ¬a.IsDiag → ¬b.IsDiag → a ≠ b →
      ∫ G, edgeInd a G * edgeInd b G ∂G(V, p) = (p : ℝ) ^ 2 := fun {a b} ha hb hne ↦ by
    simpa [Finset.prod_pair hne, Finset.card_pair hne] using
      integral_edgeInd_prod_binomialRandom p (S := {a, b}) (by simp [ha, hb])
  have hne_uw : ∀ {w}, w ∈ R → s(u, v) ≠ s(u, w) := fun hw h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact (hR_ne hw).1 h'.symm
    · exact (hR_ne hw).2 h'.symm
  have hne_vz : ∀ {z}, z ∈ R → s(u, v) ≠ s(v, z) := fun hz h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact huv h'
    · exact (hR_ne hz).2 h'.symm
  simp_rw [hpt]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have h1 : ∫ G, edgeInd s(u, v) G ∂G(V, p) = (p : ℝ) := by
    simpa using integral_edgeInd_prod_binomialRandom p (S := {s(u, v)}) (by simp [huv])
  have h2 : ∀ w ∈ R, ∫ G, edgeInd s(u, v) G * edgeInd s(u, w) G ∂G(V, p) = (p : ℝ) ^ 2 :=
    fun _ hw ↦ hpair (by simp [huv]) (by simp [(hR_ne hw).2.symm]) (hne_uw hw)
  have h3 : ∀ z ∈ R, ∫ G, edgeInd s(u, v) G * edgeInd s(v, z) G ∂G(V, p) = (p : ℝ) ^ 2 :=
    fun _ hz ↦ hpair (by simp [huv]) (by simp [(hR_ne hz).1.symm]) (hne_vz hz)
  have h4 : ∀ w ∈ R, ∀ z ∈ R,
      ∫ G, edgeInd s(u, v) G * edgeInd s(u, w) G * edgeInd s(v, z) G ∂G(V, p) = (p : ℝ) ^ 3 :=
    fun w hw z hz ↦ by
      have hne3 : s(u, w) ≠ s(v, z) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huv h'
        · exact (hR_ne hz).2 h'.symm
      have hm : s(u, v) ∉ ({s(u, w), s(v, z)} : Finset (Sym2 V)) := by
        simp [hne_uw hw, hne_vz hz]
      have h := integral_edgeInd_prod_binomialRandom p (S := {s(u, v), s(u, w), s(v, z)})
        (by simp [huv, (hR_ne hw).2.symm, (hR_ne hz).1.symm])
      rw [Finset.card_insert_of_notMem hm, Finset.card_pair hne3] at h
      simpa [Finset.prod_insert hm, Finset.prod_pair hne3, mul_assoc] using h
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3]
  have hinner : ∀ w ∈ R, (∫ G, ∑ z ∈ R,
      edgeInd s(u, v) G * edgeInd s(u, w) G * edgeInd s(v, z) G ∂G(V, p)) =
      (R.card : ℝ) * (p : ℝ) ^ 3 := fun w hw ↦ by
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, Finset.sum_congr rfl (h4 w hw)]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_const, nsmul_eq_mul, hR_card]; ring

/-- **Expected sum of endpoint degree products over all edges under `G(V, p)`** (second Zagreb
degree-product moment): `E[∑_{e ∈ E(G)} d_u * d_v] = C(|V|, 2) * p * (1 + (|V| - 2) * p) ^ 2`,
holding unconditionally for all finite `V`. -/
theorem integral_sum_edge_degree_mul_binomialRandom {V : Type*} [Fintype V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj] [∀ G : SimpleGraph V, Fintype G.edgeSet]
    (p : unitInterval) :
    ∫ G, (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ),
          fun _ _ ↦ mul_comm _ _⟩ e) ∂G(V, p) =
      ((Fintype.card V).choose 2 : ℝ) * (p : ℝ) *
        (1 + ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2 := by
  classical
  let w (G : SimpleGraph V) : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ), fun _ _ ↦ mul_comm _ _⟩
  have hpt : ∀ G : SimpleGraph V,
      (∑ e ∈ G.edgeFinset, w G e) =
        ∑ e ∈ nonDiagSym2Finset V, if e ∈ G.edgeSet then w G e else 0 := fun G ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e; simp only [Finset.mem_filter, mem_nonDiagSym2Finset_iff, mem_edgeFinset]
    exact ⟨fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩, fun h ↦ h.2⟩
  change ∫ G, (∑ e ∈ G.edgeFinset, w G e) ∂G(V, p) = _
  simp_rw [hpt]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ e ∈ nonDiagSym2Finset V,
      ∫ G, (if e ∈ G.edgeSet then w G e else 0) ∂G(V, p) =
        (p : ℝ) * (1 + ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2 := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa [mem_nonDiagSym2Finset_iff] using he
    simpa [w, mem_edgeSet] using integral_adj_degree_mul_binomialRandom huv p
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_nonDiagSym2Finset, nsmul_eq_mul]; ring

end ExactDegreeMoments

/-! ### 4. Graph-complement symmetry and `p = 1/2` midpoint identity -/

section ComplementSymmetry

variable {V : Type*} [Fintype V]

/-- On any finite vertex type `V`, the maximum degree of `Gᶜ` equals `|V| - 1 - G.minDegree`. -/
theorem maxDegree_compl_eq (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    (Gᶜ).maxDegree = Fintype.card V - 1 - G.minDegree := by
  by_cases hne : Nonempty V
  · refine le_antisymm
      (maxDegree_le_of_forall_degree_le _ _ fun v ↦ by
        rw [G.degree_compl]; exact Nat.sub_le_sub_left (G.minDegree_le_degree v) _) ?_
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv, ← G.degree_compl]; exact (Gᶜ).degree_le_maxDegree v
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [maxDegree_of_subsingleton, Fintype.card_eq_zero]

/-- On any finite vertex type `V`, the minimum degree of `Gᶜ` equals `|V| - 1 - G.maxDegree`. -/
theorem minDegree_compl_eq (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    (Gᶜ).minDegree = Fintype.card V - 1 - G.maxDegree := by
  by_cases hne : Nonempty V
  · refine le_antisymm ?_
      (le_minDegree_of_forall_le_degree _ _ fun v ↦ by
        rw [G.degree_compl]; exact Nat.sub_le_sub_left (G.degree_le_maxDegree v) _)
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv, ← G.degree_compl]; exact (Gᶜ).minDegree_le_degree v
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [minDegree_of_subsingleton, Fintype.card_eq_zero]

variable [Nonempty V] [∀ G : SimpleGraph V, DecidableRel G.Adj]

/-- **Graph-complement duality for expected maximum degree**: on a nonempty finite vertex type `V`,
`E_{σ p}[Δ] = (|V| - 1) - E_p[δ]`. -/
theorem integral_maxDegree_binomialRandom_symm (p : unitInterval) :
    ∫ G, (G.maxDegree : ℝ) ∂G(V, σ p) =
      ((Fintype.card V : ℝ) - 1) - ∫ G, (G.minDegree : ℝ) ∂G(V, p) := by
  rw [← map_compl_binomialRandom V p,
    integral_map measurable_compl.aemeasurable
      (measurable_of_fintype_simpleGraph _).aestronglyMeasurable]
  have hpt : ∀ G : SimpleGraph V,
      ((Gᶜ).maxDegree : ℝ) = ((Fintype.card V : ℝ) - 1) - (G.minDegree : ℝ) := fun G ↦ by
    rw [maxDegree_compl_eq, Nat.cast_sub (Nat.le_sub_one_of_lt G.minDegree_lt_card),
      Nat.cast_sub (Fintype.card_pos_iff.mpr ‹Nonempty V›), Nat.cast_one]
  simp_rw [hpt]
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const]; simp

/-- **Graph-complement duality for expected minimum degree**: on a nonempty finite vertex type `V`,
`E_{σ p}[δ] = (|V| - 1) - E_p[Δ]`. -/
theorem integral_minDegree_binomialRandom_symm (p : unitInterval) :
    ∫ G, (G.minDegree : ℝ) ∂G(V, σ p) =
      ((Fintype.card V : ℝ) - 1) - ∫ G, (G.maxDegree : ℝ) ∂G(V, p) := by
  have h := integral_maxDegree_binomialRandom_symm (V := V) (σ p)
  rw [unitInterval.symm_symm] at h; linarith

/-- **Graph-complement duality for `E[Δ + δ]`**: on a nonempty finite vertex type `V`,
`E_{σ p}[Δ + δ] = 2 * (|V| - 1) - E_p[Δ + δ]`. -/
theorem integral_maxDegree_add_minDegree_binomialRandom_symm (p : unitInterval) :
    ∫ G, ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ∂G(V, σ p) =
      2 * ((Fintype.card V : ℝ) - 1) -
        ∫ G, ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ∂G(V, p) := by
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_maxDegree_binomialRandom_symm, integral_minDegree_binomialRandom_symm]; ring

/-- **Midpoint identity at `p = 1/2`**: on a nonempty finite vertex type `V`,
`E_{1/2}[Δ + δ] = |V| - 1`. -/
theorem integral_maxDegree_add_minDegree_binomialRandom_half :
    ∫ G, ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ∂G(V, ⟨1 / 2, by norm_num, by norm_num⟩) =
      (Fintype.card V : ℝ) - 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h := integral_maxDegree_add_minDegree_binomialRandom_symm (V := V) half
  rw [show σ half = half from Subtype.ext (by norm_num [half])] at h; linarith

end ComplementSymmetry

/-! ### 5. Isolated-vertex bounds and multiplicative Chernoff extremal-degree concentration -/

section ExtremalConcentration

private lemma measureReal_le_card_mul_of_subset_iUnion {V : Type*} [Fintype V] (p : unitInterval)
    {A : Set (SimpleGraph V)} {B : V → Set (SimpleGraph V)} {c : ℝ}
    (hsub : A ⊆ ⋃ v ∈ (Finset.univ : Finset V), B v)
    (hb : ∀ v : V, (G(V, p)).real (B v) ≤ c) :
    (G(V, p)).real A ≤ (Fintype.card V : ℝ) * c := by
  calc (G(V, p)).real A
      ≤ (G(V, p)).real (⋃ v ∈ (Finset.univ : Finset V), B v) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v : V, (G(V, p)).real (B v) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v : V, c := Finset.sum_le_sum fun v _ ↦ hb v
    _ = (Fintype.card V : ℝ) * c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Isolated-vertex lower bound**: for any finite vertex type `V`,
`(1 - p) ^ (|V| - 1) ≤ (G(V, p)).real {G | G.minDegree = 0}`. -/
theorem binomialRandom_real_minDegree_eq_zero_ge_one_sub_pow {V : Type*} [Fintype V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj] (p : unitInterval) :
    (1 - (p : ℝ)) ^ (Fintype.card V - 1) ≤
      (G(V, p)).real {G : SimpleGraph V | G.minDegree = 0} := by
  by_cases hne : Nonempty V
  · obtain ⟨v⟩ := hne
    have hsub : {G : SimpleGraph V | G.degree v = 0} ⊆ {G : SimpleGraph V | G.minDegree = 0} :=
      fun G hG ↦ Nat.eq_zero_of_le_zero ((G.minDegree_le_degree v).trans_eq hG)
    have hv : (G(V, p)).real {G : SimpleGraph V | G.degree v = 0} =
        (1 - (p : ℝ)) ^ (Fintype.card V - 1) := by
      rw [(hasLaw_degree_binomialRandom v p).measureReal_eq
        (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0)]
      change Bin(Fintype.card V - 1, p).real {0} = _
      exact binomial_real_zero (Fintype.card V - 1) p
    exact hv ▸ measureReal_mono hsub (measure_ne_top _ _)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have huniv : {G : SimpleGraph V | G.minDegree = 0} = Set.univ := by
      ext G; simp [minDegree_of_subsingleton]
    rw [huniv, Fintype.card_eq_zero]; simp

section FiniteChernoff

variable {V : Type*} [Fintype V] [Nonempty V] [∀ G : SimpleGraph V, DecidableRel G.Adj]

/-- **Upper-tail multiplicative Chernoff bound for maximum degree**: on a nonempty finite vertex
type `V` with `μ = (|V| - 1) * p` and `0 ≤ δ`,
`P((1 + δ) * μ ≤ Δ(G)) ≤ |V| * exp (-μ * δ ^ 2 / (2 + 2 * δ / 3))`. -/
theorem binomialRandom_real_maxDegree_ge_le_exp (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    (G(V, p)).real
        {G : SimpleGraph V |
          (1 + δ) * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) ≤ (G.maxDegree : ℝ)} ≤
      (Fintype.card V : ℝ) *
        Real.exp (-(((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) :=
  measureReal_le_card_mul_of_subset_iUnion p
    (B := fun v ↦ {G : SimpleGraph V |
      (1 + δ) * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) ≤ (G.degree v : ℝ)})
    (fun G hG ↦ let ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      Set.mem_biUnion (Finset.mem_univ v) (by simpa [hv] using hG))
    (fun v ↦ by
      simpa [mul_comm] using measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial
        (hasLaw_degree_binomialRandom v p) hδ)

/-- **Lower-tail multiplicative Chernoff bound for minimum degree**: on a nonempty finite vertex
type `V` with `μ = (|V| - 1) * p` and `0 ≤ δ`,
`P(δ(G) ≤ (1 - δ) * μ) ≤ |V| * exp (-μ * δ ^ 2 / 2)`. -/
theorem binomialRandom_real_minDegree_le_le_exp (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    (G(V, p)).real
        {G : SimpleGraph V |
          (G.minDegree : ℝ) ≤ (1 - δ) * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ))} ≤
      (Fintype.card V : ℝ) *
        Real.exp (-(((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) * δ ^ 2 / 2) :=
  measureReal_le_card_mul_of_subset_iUnion p
    (B := fun v ↦ {G : SimpleGraph V |
      (G.degree v : ℝ) ≤ (1 - δ) * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ))})
    (fun G hG ↦ let ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      Set.mem_biUnion (Finset.mem_univ v) (by simpa [hv] using hG))
    (fun v ↦ by
      simpa [mul_comm] using measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
        (hasLaw_degree_binomialRandom v p) hδ)

/-- **Sharp exponential upper bound on isolated vertices**: on a nonempty finite vertex type `V`,
`P(δ(G) = 0) ≤ |V| * exp (-((|V| - 1) * p))`. -/
theorem binomialRandom_real_minDegree_eq_zero_le_exp (p : unitInterval) :
    (G(V, p)).real {G : SimpleGraph V | G.minDegree = 0} ≤
      (Fintype.card V : ℝ) * Real.exp (-(((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ))) :=
  measureReal_le_card_mul_of_subset_iUnion p
    (B := fun v ↦ {G : SimpleGraph V | G.degree v = 0})
    (fun G hG ↦ let ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      Set.mem_biUnion (Finset.mem_univ v) (by simpa [hv] using hG))
    (fun v ↦ by
      rw [(hasLaw_degree_binomialRandom v p).measureReal_eq
        (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0)]
      change Bin(Fintype.card V - 1, p).real {0} ≤ _
      rw [binomial_real_zero]
      calc (1 - (p : ℝ)) ^ (Fintype.card V - 1)
          ≤ Real.exp (-(p : ℝ)) ^ (Fintype.card V - 1) :=
            pow_le_pow_left₀ (sub_nonneg.mpr p.property.2)
              (by linarith [Real.add_one_le_exp (-(p : ℝ))]) _
        _ = _ := by rw [← exp_natCast_mul]; congr 1; ring)

end FiniteChernoff

section SuperLogarithmic

private lemma minDegree_le_averageDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (G.minDegree : ℝ) ≤ G.averageDegree := by
  rw [averageDegree_eq_sum_degrees_div, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc (G.minDegree : ℝ) * (Fintype.card V : ℝ) = ∑ _v : V, (G.minDegree : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.minDegree_le_degree v)

private lemma averageDegree_le_maxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.averageDegree ≤ (G.maxDegree : ℝ) := by
  rw [averageDegree_eq_sum_degrees_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc _ ≤ ∑ _v : V, (G.maxDegree : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree v)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

variable {p : ℕ → unitInterval}

private lemma tendsto_pow_mul_exp_neg_mul_zero
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop)
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-c * (((n - 1 : ℕ) : ℝ) * (p n : ℝ))))
      atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [(tendsto_atTop.mp hp) (2 * ((k + 1 : ℕ) : ℝ) / c),
    eventually_ge_atTop (2 : ℕ)] with n hnp hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1 : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
  have hmul : 2 * ((k + 1 : ℕ) : ℝ) / c * Real.log (n : ℝ) ≤ (n : ℝ) * (p n : ℝ) :=
    (le_div_iff₀ hlog_pos).mp hnp
  have hexp_le : ((k + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ c * (((n - 1 : ℕ) : ℝ) * (p n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1 (p n).property.1) hc.le
    have h2 : c * (2 * ((k + 1 : ℕ) : ℝ) / c * Real.log (n : ℝ)) / 2 =
        ((k + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by field_simp [hc.ne']
    nlinarith
  have hden : (n : ℝ) ^ (k + 1) ≤ Real.exp (c * (((n - 1 : ℕ) : ℝ) * (p n : ℝ))) := by
    calc (n : ℝ) ^ (k + 1) = (Real.exp (Real.log (n : ℝ))) ^ (k + 1) := by rw [Real.exp_log hn_pos]
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := (exp_natCast_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hexp_le
  have hexp_inv : Real.exp (-c * (((n - 1 : ℕ) : ℝ) * (p n : ℝ))) ≤ ((n : ℝ) ^ (k + 1))⁻¹ := by
    rw [show -c * (((n - 1 : ℕ) : ℝ) * (p n : ℝ)) = -(c * (((n - 1 : ℕ) : ℝ) * (p n : ℝ))) by
      ring, Real.exp_neg]
    exact inv_anti₀ (pow_pos hn_pos _) hden
  calc (n : ℝ) ^ k * Real.exp (-c * (((n - 1 : ℕ) : ℝ) * (p n : ℝ)))
      ≤ (n : ℝ) ^ k * ((n : ℝ) ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = 1 / (n : ℝ) := by
        rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hn_pos k).ne', one_mul,
          one_div]

private lemma eventually_one_le_expected_degree
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ((n : ℝ) - 1) * (p n : ℝ) := by
  have hlog_ev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) 1
  filter_upwards [(tendsto_atTop.mp hp) 2, hlog_ev, eventually_ge_atTop (2 : ℕ)] with n hnp hlog hn2
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnp' := (le_div_iff₀ (by linarith : 0 < Real.log (n : ℝ))).mp hnp
  have hn1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
  linarith [mul_le_mul_of_nonneg_right hn1 (p n).property.1]

variable [∀ (n : ℕ) (G : SimpleGraph (Fin n)), DecidableRel G.Adj]

/-- **Super-polynomial decay of extremal-degree failure probability**: in the super-logarithmic
regime `n * p n / log n → ∞`, for any `ε > 0` and any `k : ℕ`,
`n ^ k * P(δ(G) < (1 - ε) * μ_n ∨ (1 + ε) * μ_n < Δ(G)) → 0`, where `μ_n = (n - 1) * p n`. -/
theorem tendsto_pow_mul_binomialRandom_real_extremal_bad_zero
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k *
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) |
            (G.minDegree : ℝ) < (1 - ε) * (((n : ℝ) - 1) * (p n : ℝ)) ∨
            (1 + ε) * (((n : ℝ) - 1) * (p n : ℝ)) < (G.maxDegree : ℝ)})
      atTop (nhds 0) := by
  have ht1 := tendsto_pow_mul_exp_neg_mul_zero hp (by positivity : 0 < ε ^ 2 / 2) (k + 1)
  have ht2 := tendsto_pow_mul_exp_neg_mul_zero hp
    (by positivity : 0 < ε ^ 2 / (2 + 2 * ε / 3)) (k + 1)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (by positivity) measureReal_nonneg)
    ?_ (by simpa only [add_zero] using ht1.add ht2)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
  have hμ : ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) * (p n : ℝ) = ((n : ℝ) - 1) * (p n : ℝ) := by
    simp [Nat.cast_sub hn1]
  set μ : ℝ := ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) * (p n : ℝ)
  have hunion :
      {G : SimpleGraph (Fin n) | (G.minDegree : ℝ) < (1 - ε) * (((n : ℝ) - 1) * (p n : ℝ)) ∨
        (1 + ε) * (((n : ℝ) - 1) * (p n : ℝ)) < (G.maxDegree : ℝ)} ⊆
      {G : SimpleGraph (Fin n) | (G.minDegree : ℝ) ≤ (1 - ε) * μ} ∪
      {G : SimpleGraph (Fin n) | (1 + ε) * μ ≤ (G.maxDegree : ℝ)} := fun G hG ↦
    hG.elim (fun h ↦ Or.inl (hμ ▸ h.le)) (fun h ↦ Or.inr (hμ ▸ h.le))
  have hprob :
      (G(Fin n, p n)).real _ ≤
        (n : ℝ) * Real.exp (-(ε ^ 2 / 2) * (((n - 1 : ℕ) : ℝ) * (p n : ℝ))) +
        (n : ℝ) * Real.exp (-(ε ^ 2 / (2 + 2 * ε / 3)) * (((n - 1 : ℕ) : ℝ) * (p n : ℝ))) :=
    calc _ ≤ (G(Fin n, p n)).real {G | (G.minDegree : ℝ) ≤ (1 - ε) * μ} +
            (G(Fin n, p n)).real {G | (1 + ε) * μ ≤ (G.maxDegree : ℝ)} :=
          (measureReal_mono hunion (measure_ne_top _ _)).trans (measureReal_union_le _ _)
      _ ≤ (Fintype.card (Fin n) : ℝ) * Real.exp (-μ * ε ^ 2 / 2) +
            (Fintype.card (Fin n) : ℝ) * Real.exp (-μ * ε ^ 2 / (2 + 2 * ε / 3)) :=
          add_le_add (binomialRandom_real_minDegree_le_le_exp (p n) hε.le)
            (binomialRandom_real_maxDegree_ge_le_exp (p n) hε.le)
      _ = _ := by
          simp only [Fintype.card_fin, μ]
          have e1 : -(((n - 1 : ℕ) : ℝ) * (p n : ℝ)) * ε ^ 2 / 2 =
              -(ε ^ 2 / 2) * (((n - 1 : ℕ) : ℝ) * (p n : ℝ)) := by ring
          have e2 : -(((n - 1 : ℕ) : ℝ) * (p n : ℝ)) * ε ^ 2 / (2 + 2 * ε / 3) =
              -(ε ^ 2 / (2 + 2 * ε / 3)) * (((n - 1 : ℕ) : ℝ) * (p n : ℝ)) := by ring
          rw [e1, e2]
  calc (n : ℝ) ^ k * _ ≤ (n : ℝ) ^ k * _ := mul_le_mul_of_nonneg_left hprob (by positivity)
    _ = (n : ℝ) ^ (k + 1) * Real.exp (-(ε ^ 2 / 2) * (((n - 1 : ℕ) : ℝ) * (p n : ℝ))) +
        (n : ℝ) ^ (k + 1) *
          Real.exp (-(ε ^ 2 / (2 + 2 * ε / 3)) * (((n - 1 : ℕ) : ℝ) * (p n : ℝ))) := by
      rw [mul_add, pow_succ]; ring

/-- **Super-polynomial decay of the isolated-vertex event**: in the super-logarithmic regime
`n * p n / log n → ∞`, for every `k : ℕ`, `n ^ k * P(δ(G) = 0) → 0`. -/
theorem tendsto_pow_mul_binomialRandom_real_minDegree_eq_zero
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k *
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.minDegree = 0})
      atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (by positivity) measureReal_nonneg)
    ?_ (tendsto_pow_mul_exp_neg_mul_zero hp zero_lt_one (k + 1))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
  have h := binomialRandom_real_minDegree_eq_zero_le_exp (V := Fin n) (p n)
  simp only [Fintype.card_fin] at h
  calc (n : ℝ) ^ k * _ ≤ (n : ℝ) ^ k * ((n : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) * (p n : ℝ)))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [pow_succ, neg_one_mul]; ring

/-- **Asymptotic almost sure minimum degree at least `1`**: in the super-logarithmic regime
`n * p n / log n → ∞`, `P(1 ≤ δ(G)) → 1`. -/
theorem tendsto_binomialRandom_real_one_le_minDegree
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | 1 ≤ G.minDegree})
      atTop (nhds 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.minDegree = 0})
      atTop (nhds 0) := by
    simpa using tendsto_pow_mul_binomialRandom_real_minDegree_eq_zero hp 0
  have hcompl : ∀ n : ℕ, (G(Fin n, p n)).real {G | 1 ≤ G.minDegree} =
      1 - (G(Fin n, p n)).real {G | G.minDegree = 0} := fun n ↦ by
    have heq : {G : SimpleGraph (Fin n) | 1 ≤ G.minDegree} =
        ({G : SimpleGraph (Fin n) | G.minDegree = 0})ᶜ := by ext G; simp [Nat.one_le_iff_ne_zero]
    rw [heq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  simp_rw [hcompl]; simpa using tendsto_const_nhds.sub h0

/-- **Maximum-to-average degree expectation ratio**: in the super-logarithmic regime
`n * p n / log n → ∞`, `E[Δ(G)] / E[d̄(G)] → 1`. -/
theorem tendsto_integral_maxDegree_div_averageDegree_binomialRandom
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        (∫ G, (G.maxDegree : ℝ) ∂G(Fin n, p n)) / (∫ G, G.averageDegree ∂G(Fin n, p n)))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbad_lt := (tendsto_order.mp (tendsto_pow_mul_binomialRandom_real_extremal_bad_zero hp
    (by linarith : 0 < ε / 2) 1)).2 (ε / 2) (by linarith)
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [hbad_lt, eventually_one_le_expected_degree hp,
    eventually_ge_atTop (1 : ℕ)] with n hbn hμ1 hn1
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
  set μ : ℝ := ((n : ℝ) - 1) * (p n : ℝ)
  have havg : ∫ G, G.averageDegree ∂G(Fin n, p n) = μ := by
    simpa [μ] using integral_averageDegree_binomialRandom (V := Fin n) (p n)
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  let B : Set (SimpleGraph (Fin n)) :=
    {G | (G.minDegree : ℝ) < (1 - ε / 2) * μ ∨ (1 + ε / 2) * μ < (G.maxDegree : ℝ)}
  have hlo : μ ≤ ∫ G, (G.maxDegree : ℝ) ∂G(Fin n, p n) :=
    havg ▸ integral_mono Integrable.of_finite Integrable.of_finite
      (fun G ↦ averageDegree_le_maxDegree G)
  have hpt : ∀ G : SimpleGraph (Fin n),
      (G.maxDegree : ℝ) ≤ (1 + ε / 2) * μ + (n : ℝ) * B.indicator 1 G := fun G ↦ by
    by_cases hG : G ∈ B
    · rw [Set.indicator_of_mem hG, Pi.one_apply, mul_one]
      have hmax_le : G.maxDegree ≤ n :=
        maxDegree_le_of_forall_degree_le _ _ fun v ↦
          (G.degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n)
      have hlt : (G.maxDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmax_le
      linarith [(by positivity : 0 ≤ (1 + ε / 2) * μ)]
    · rw [Set.indicator_of_notMem hG, mul_zero, add_zero]
      exact not_lt.mp fun hgt ↦ hG (Or.inr hgt)
  have hhi : ∫ G, (G.maxDegree : ℝ) ∂G(Fin n, p n) ≤
      (1 + ε / 2) * μ + (n : ℝ) * (G(Fin n, p n)).real B := by
    calc _ ≤ ∫ G, ((1 + ε / 2) * μ + (n : ℝ) * B.indicator 1 G) ∂G(Fin n, p n) :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = _ := by
          rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
            integral_const_mul, integral_indicator_one (Set.toFinite B).measurableSet]; simp
  have hbn' : (n : ℝ) * (G(Fin n, p n)).real B < ε / 2 := by simpa [B, μ] using hbn
  have hratio_lo : 1 ≤ (∫ G, (G.maxDegree : ℝ) ∂G(Fin n, p n)) / μ := (one_le_div hμ_pos).mpr hlo
  have hratio_hi : (∫ G, (G.maxDegree : ℝ) ∂G(Fin n, p n)) / μ < 1 + ε :=
    (div_lt_iff₀ hμ_pos).mpr (by nlinarith)
  rw [havg, Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Minimum-to-average degree expectation ratio**: in the super-logarithmic regime
`n * p n / log n → ∞`, `E[δ(G)] / E[d̄(G)] → 1`. -/
theorem tendsto_integral_minDegree_div_averageDegree_binomialRandom
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        (∫ G, (G.minDegree : ℝ) ∂G(Fin n, p n)) / (∫ G, G.averageDegree ∂G(Fin n, p n)))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hη_le : η ≤ ε / 2 := min_le_left _ _
  have hbad_lt : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | (G.minDegree : ℝ) < (1 - η) * (((n : ℝ) - 1) * (p n : ℝ)) ∨
          (1 + η) * (((n : ℝ) - 1) * (p n : ℝ)) < (G.maxDegree : ℝ)} < ε / 2 := by
    simpa using (tendsto_order.mp
      (tendsto_pow_mul_binomialRandom_real_extremal_bad_zero hp hη_pos 0)).2 (ε / 2) (by linarith)
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [hbad_lt, eventually_one_le_expected_degree hp,
    eventually_ge_atTop (1 : ℕ)] with n hbn hμ1 hn1
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
  set μ : ℝ := ((n : ℝ) - 1) * (p n : ℝ)
  have havg : ∫ G, G.averageDegree ∂G(Fin n, p n) = μ := by
    simpa [μ] using integral_averageDegree_binomialRandom (V := Fin n) (p n)
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  let B : Set (SimpleGraph (Fin n)) :=
    {G | (G.minDegree : ℝ) < (1 - η) * μ ∨ (1 + η) * μ < (G.maxDegree : ℝ)}
  have hhi : ∫ G, (G.minDegree : ℝ) ∂G(Fin n, p n) ≤ μ :=
    havg ▸ integral_mono Integrable.of_finite Integrable.of_finite
      (fun G ↦ minDegree_le_averageDegree G)
  have hpt : ∀ G : SimpleGraph (Fin n),
      (1 - η) * μ * (1 - B.indicator 1 G) ≤ (G.minDegree : ℝ) := fun G ↦ by
    by_cases hG : G ∈ B
    · rw [Set.indicator_of_mem hG, Pi.one_apply, sub_self, mul_zero]; exact Nat.cast_nonneg _
    · rw [Set.indicator_of_notMem hG, sub_zero, mul_one]
      exact not_lt.mp fun hlt ↦ hG (Or.inl hlt)
  have hlo : (1 - η) * μ * (1 - (G(Fin n, p n)).real B) ≤
      ∫ G, (G.minDegree : ℝ) ∂G(Fin n, p n) := by
    calc _ = ∫ G, (1 - η) * μ * (1 - B.indicator 1 G) ∂G(Fin n, p n) := by
          rw [integral_const_mul, integral_sub (integrable_const _) Integrable.of_finite,
            integral_const, integral_indicator_one (Set.toFinite B).measurableSet]; simp
      _ ≤ _ := integral_mono Integrable.of_finite Integrable.of_finite hpt
  have hratio_hi : (∫ G, (G.minDegree : ℝ) ∂G(Fin n, p n)) / μ ≤ 1 := (div_le_one hμ_pos).mpr hhi
  have hratio_lo : (1 - η) * (1 - (G(Fin n, p n)).real B) ≤
      (∫ G, (G.minDegree : ℝ) ∂G(Fin n, p n)) / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
  have hprob_nn : 0 ≤ (G(Fin n, p n)).real B := measureReal_nonneg
  have hbn' : (G(Fin n, p n)).real B < ε / 2 := hbn
  rw [havg, Real.dist_eq, abs_lt]; constructor <;> nlinarith

/-- **Average extremal-degree expectation ratio**: in the super-logarithmic regime
`n * p n / log n → ∞`, `(E[Δ(G)] + E[δ(G)]) / (2 * E[d̄(G)]) → 1`. -/
theorem tendsto_integral_maxDegree_add_minDegree_div_two_mul_averageDegree
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        ((∫ G, (G.maxDegree : ℝ) ∂G(Fin n, p n)) +
          (∫ G, (G.minDegree : ℝ) ∂G(Fin n, p n))) /
        (2 * ∫ G, G.averageDegree ∂G(Fin n, p n)))
      atTop (nhds 1) := by
  have havg := ((tendsto_integral_maxDegree_div_averageDegree_binomialRandom hp).add
    (tendsto_integral_minDegree_div_averageDegree_binomialRandom hp)).div_const 2
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at havg
  exact havg.congr fun n ↦ by ring

end SuperLogarithmic

end ExtremalConcentration

/-! ### 6. Concrete `[Nontrivial]` witness on `Fin 3` at `p = 1/2` -/

section Witness

/-- Concrete `[Nontrivial]` witness on any `3`-vertex finite type `V` (in particular `Fin 3`) at
`p = 1 / 2`: verifies exact edge count, average degree, first three vertex-degree moments, second
Zagreb edge-degree product moment, exact midpoint extremal-degree sum, and isolated-vertex lower
bound. -/
theorem exists_nontrivial_binomialRandom_degree_extremum_witness {V : Type*} [Fintype V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj] [∀ G : SimpleGraph V, Fintype G.edgeSet]
    (hV : Fintype.card V = 3) (v₀ : V) :
    Nontrivial V ∧ ∃ p : unitInterval,
      (p : ℝ) = 1 / 2 ∧
      ∫ G, (G.edgeFinset.card : ℝ) ∂G(V, p) = 3 / 2 ∧
      ∫ G, G.averageDegree ∂G(V, p) = 1 ∧
      ∫ G, (G.degree v₀ : ℝ) ∂G(V, p) = 1 ∧
      ∫ G, (G.degree v₀ : ℝ) ^ 2 ∂G(V, p) = 3 / 2 ∧
      ∫ G, (G.degree v₀ : ℝ) ^ 3 ∂G(V, p) = 5 / 2 ∧
      ∫ G, (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ),
            fun _ _ ↦ mul_comm _ _⟩ e) ∂G(V, p) = 27 / 8 ∧
      ∫ G, ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ∂G(V, p) = 2 ∧
      (1 / 4 : ℝ) ≤ (G(V, p)).real {G : SimpleGraph V | G.minDegree = 0} := by
  have : Nonempty V := ⟨v₀⟩
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨hnt, half, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_card_edgeFinset_binomialRandom, hV]; norm_num [half]
  · rw [integral_averageDegree_binomialRandom, hV]; norm_num [half]
  · rw [integral_degree_binomialRandom, hV]; norm_num [half]
  · rw [integral_degree_sq_binomialRandom, hV]; norm_num [half]
  · rw [integral_degree_cube_binomialRandom, hV]; norm_num [half]
  · rw [integral_sum_edge_degree_mul_binomialRandom, hV]; norm_num [half]
  · have h := integral_maxDegree_add_minDegree_binomialRandom_half (V := V)
    rw [hV] at h; norm_num at h; exact h
  · have h := binomialRandom_real_minDegree_eq_zero_ge_one_sub_pow (V := V) half
    rw [hV] at h; norm_num [half] at h; exact h

end Witness

end SimpleGraph
