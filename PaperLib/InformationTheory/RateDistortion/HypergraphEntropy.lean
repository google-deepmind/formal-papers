module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.InformationTheory.RateDistortion.Duality

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Hypergraph Entropy and Active-Core / Pullback Factorization

Körner-type hypergraph entropy $H(\mathcal{H}, p)$ for set-based hypergraphs `Hypergraph X`,
zero-distortion rate-distortion equivalence $R_2(p, d_{\mathcal{I}(\mathcal{H})}, 0) =
H(\mathcal{H}, p)$ and Sperner maximal-set cofinality reduction, monotonicity in hyperedges,
extremal evaluations on `⊥` and `Hypergraph.completePairHypergraph X`, mutual-information
conditioning identities on `condFinsetPMF`, and exact factorization of hypergraph entropy across
active vertex cores (`Hypergraph.restrictHypergraph`), pullback hypergraphs
(`Hypergraph.pullbackHypergraph`), and support restriction (`PMF.restrictSupport`).

## Main declarations

- `Hypergraph.completePairHypergraph`, `Hypergraph.restrictHypergraph`,
  `Hypergraph.pullbackHypergraph`.
- `InformationTheory.indepFinsets`, `InformationTheory.IsHypergraphFaithful`,
  `InformationTheory.hypergraphEntropy`, `InformationTheory.membershipDist`,
  `InformationTheory.maxIndepFinsets`.
- `InformationTheory.expectedDistortion_membershipDist_le_zero_iff`,
  `InformationTheory.erateDistortion_membershipDist_zero_eq_hypergraphEntropy`,
  `InformationTheory.hypergraphEntropy_lt_top_iff`, `InformationTheory.hypergraphEntropy_attained`,
  `InformationTheory.erateDistortion_membershipDist_zero_eq_of_cofinal`,
  `InformationTheory.hypergraphEntropy_eq_erateDistortion_maxIndepFinsets`.
- `InformationTheory.hypergraphEntropy_mono`, `InformationTheory.hypergraphEntropy_bot`,
  `InformationTheory.hypergraphEntropy_completePairHypergraph`,
  `InformationTheory.hypergraphEntropy_le_pmfEntropyBase_two`,
  `InformationTheory.hypergraphEntropy_le_logb_card`.
- `InformationTheory.condFinsetPMF`, `InformationTheory.channelMutualInfo_extend_core_eq`,
  `InformationTheory.condFinsetPMF_mul_channelMutualInfo_le_id`,
  `InformationTheory.hypergraphEntropy_eq_zero_of_activeCore_mass_zero`,
  `InformationTheory.hypergraphEntropy_eq_mul_condFinsetPMF`,
  `InformationTheory.hypergraphEntropy_pullbackHypergraph`,
  `InformationTheory.hypergraphEntropy_restrictSupport`.

## References

* Jianfeng Xu, *Closure-Preserving Rate-Distortion for Reversible Logging*, arXiv:2606.16592
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Hypergraph
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Auxiliary set-hypergraph constructors -/

namespace Hypergraph

/-- Complete `2`-uniform graph on `X`, whose hyperedges are all `2`-element subsets `{x, y}`. -/
def completePairHypergraph (X : Type*) : Hypergraph X where
  vertexSet := Set.univ
  edgeSet := {e : Set X | ∃ x y : X, x ≠ y ∧ e = {x, y}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Vertex set of `completePairHypergraph X`. -/
@[simp] lemma completePairHypergraph_vertexSet (X : Type*) :
    V(completePairHypergraph X) = Set.univ := rfl

/-- Edge set of `completePairHypergraph X`. -/
lemma completePairHypergraph_edgeSet (X : Type*) :
    E(completePairHypergraph X) = {e : Set X | ∃ x y : X, x ≠ y ∧ e = {x, y}} := rfl

/-- Edge membership characterization for `completePairHypergraph X`. -/
@[simp, grind =] theorem mem_completePairHypergraph_edgeSet_iff {X : Type*} {e : Set X} :
    e ∈ E(completePairHypergraph X) ↔ ∃ x y : X, x ≠ y ∧ e = {x, y} := Iff.rfl

/-- Induced hypergraph restriction onto a subtype `↥C` (`C : Set X`) with hyperedges
`{e : Set ↥C | Subtype.val '' e ∈ E(H)}`. -/
def restrictHypergraph {X : Type*} (H : Hypergraph X) (C : Set X) : Hypergraph ↥C where
  vertexSet := Set.univ
  edgeSet := {e : Set ↥C | (Subtype.val '' e) ∈ E(H)}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Vertex set of `restrictHypergraph H C`. -/
@[simp] lemma restrictHypergraph_vertexSet {X : Type*} (H : Hypergraph X) (C : Set X) :
    V(restrictHypergraph H C) = Set.univ := rfl

/-- Edge set of `restrictHypergraph H C`. -/
lemma restrictHypergraph_edgeSet {X : Type*} (H : Hypergraph X) (C : Set X) :
    E(restrictHypergraph H C) = {e : Set ↥C | (Subtype.val '' e) ∈ E(H)} := rfl

/-- Edge membership characterization for `restrictHypergraph H C`. -/
@[simp, grind =] theorem mem_restrictHypergraph_edgeSet_iff {X : Type*} {H : Hypergraph X}
    {C : Set X} {e : Set ↥C} : e ∈ E(restrictHypergraph H C) ↔ (Subtype.val '' e) ∈ E(H) := Iff.rfl

/-- Pullback hypergraph `pullbackHypergraph π H₀` on `X` along `π : X → Z`, with edge set
`{e : Set X | π '' e ∈ E(H₀)}`. -/
def pullbackHypergraph {X Z : Type*} (π : X → Z) (H₀ : Hypergraph Z) : Hypergraph X where
  vertexSet := Set.univ
  edgeSet := {e : Set X | π '' e ∈ E(H₀)}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Vertex set of `pullbackHypergraph π H₀`. -/
@[simp] lemma pullbackHypergraph_vertexSet {X Z : Type*} (π : X → Z) (H₀ : Hypergraph Z) :
    V(pullbackHypergraph π H₀) = Set.univ := rfl

/-- Edge set of `pullbackHypergraph π H₀`. -/
lemma pullbackHypergraph_edgeSet {X Z : Type*} (π : X → Z) (H₀ : Hypergraph Z) :
    E(pullbackHypergraph π H₀) = {e : Set X | π '' e ∈ E(H₀)} := rfl

/-- Edge membership characterization for `pullbackHypergraph π H₀`. -/
@[simp, grind =] theorem mem_pullbackHypergraph_edgeSet_iff {X Z : Type*} {π : X → Z}
    {H₀ : Hypergraph Z} {e : Set X} :
    e ∈ E(pullbackHypergraph π H₀) ↔ π '' e ∈ E(H₀) := Iff.rfl

end Hypergraph

namespace InformationTheory

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma exists_preimage_map_ne_zero {α β : Type*} {p : PMF α} {f : α → β} {b : β}
    (hb : p.map f b ≠ 0) : ∃ a : α, p a ≠ 0 ∧ f a = b := by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff f p b).mp (((p.map f).mem_support_iff b).mpr hb)
  exact ⟨a, (p.mem_support_iff a).mp ha, rfl⟩

private lemma finset_sum_pmf_le_one {X : Type*} (p : PMF X) (C : Finset X) :
    ∑ x ∈ C, p x ≤ 1 :=
  (CompleteLattice.summable.sum_le_tsum C fun _ _ ↦ zero_le).trans_eq p.tsum_coe

private lemma finset_sum_pmf_ne_top {X : Type*} (p : PMF X) (C : Finset X) :
    ∑ x ∈ C, p x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (finset_sum_pmf_le_one p C)

private lemma expectedDistortion_const_pure {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (y₀ : Y) (d : X → Y → ℝ) :
    expectedDistortion p (fun _ ↦ PMF.pure y₀) d = ∑ x : X, (p x).toReal * d x y₀ := by
  classical
  rw [expectedDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y₀ (fun y _ hy ↦ by simp [PMF.pure_apply, hy]) (by simp)]
  simp [PMF.pure_apply]

/-! ### Independent sets, faithful channels, hypergraph entropy, and membership distortion -/

section HypergraphEntropyDefs

variable {X : Type*}

/-- Finite family of nonempty $\mathcal{H}$-independent subsets of a finite vertex type `X`. -/
def indepFinsets [Fintype X] (H : Hypergraph X) : Finset (Finset X) := by
  classical exact Finset.univ.filter fun S : Finset X ↦ S.Nonempty ∧ ∀ e ∈ E(H), ¬ e ⊆ (S : Set X)

/-- Definitional unfolding of `indepFinsets`. -/
lemma indepFinsets_def [Fintype X] (H : Hypergraph X)
    [DecidablePred fun S : Finset X ↦ S.Nonempty ∧ ∀ e ∈ E(H), ¬ e ⊆ (S : Set X)] :
    indepFinsets H =
      Finset.univ.filter fun S : Finset X ↦ S.Nonempty ∧ ∀ e ∈ E(H), ¬ e ⊆ (S : Set X) := by
  classical ext S; simp [indepFinsets]

/-- Membership characterization of `indepFinsets H`. -/
@[simp, grind =] theorem mem_indepFinsets_iff [Fintype X] {H : Hypergraph X} {S : Finset X} :
    S ∈ indepFinsets H ↔ S.Nonempty ∧ ∀ e ∈ E(H), ¬ e ⊆ (S : Set X) := by
  classical simp [indepFinsets]

/-- A discrete channel `W : DiscreteChannel X ↥(indepFinsets H)` is `(H, p)`-faithful if every
symbol `x ∈ supp(p)` is contained in every independent set receiving positive conditional mass. -/
def IsHypergraphFaithful [Fintype X] (H : Hypergraph X) (p : PMF X)
    (W : DiscreteChannel X ↥(indepFinsets H)) : Prop :=
  ∀ x S, p x ≠ 0 → W x S ≠ 0 → x ∈ S.val

/-- Definitional unfolding of `IsHypergraphFaithful`. -/
lemma isHypergraphFaithful_def [Fintype X] (H : Hypergraph X) (p : PMF X)
    (W : DiscreteChannel X ↥(indepFinsets H)) :
    IsHypergraphFaithful H p W ↔ ∀ x S, p x ≠ 0 → W x S ≠ 0 → x ∈ S.val := Iff.rfl

/-- Characterization of `IsHypergraphFaithful H p W`. -/
@[simp, grind =] theorem isHypergraphFaithful_iff [Fintype X] (H : Hypergraph X) (p : PMF X)
    (W : DiscreteChannel X ↥(indepFinsets H)) :
    IsHypergraphFaithful H p W ↔ ∀ x S, p x ≠ 0 → W x S ≠ 0 → x ∈ S.val := Iff.rfl

/-- Körner-type **hypergraph entropy** $H(\mathcal{H}, p) \in [0, \infty]$ of a hypergraph `H`
with respect to a probability mass function `p` on finite `X`. -/
def hypergraphEntropy [Fintype X] (H : Hypergraph X) (p : PMF X) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ W : DiscreteChannel X ↥(indepFinsets H), IsHypergraphFaithful H p W ∧
    r = ENNReal.ofReal (channelMutualInfo p W)}

/-- Definitional unfolding of `hypergraphEntropy`. -/
lemma hypergraphEntropy_def [Fintype X] (H : Hypergraph X) (p : PMF X) :
    hypergraphEntropy H p =
      sInf {r : ℝ≥0∞ | ∃ W : DiscreteChannel X ↥(indepFinsets H), IsHypergraphFaithful H p W ∧
        r = ENNReal.ofReal (channelMutualInfo p W)} := rfl

/-- Any `(H, p)`-faithful channel upper-bounds `hypergraphEntropy H p`. -/
theorem hypergraphEntropy_le_of_faithful [Fintype X] {H : Hypergraph X} {p : PMF X}
    {W : DiscreteChannel X ↥(indepFinsets H)} (hW : IsHypergraphFaithful H p W) :
    hypergraphEntropy H p ≤ ENNReal.ofReal (channelMutualInfo p W) :=
  sInf_le ⟨W, hW, rfl⟩

/-- Lower-bound criterion for `hypergraphEntropy H p`. -/
theorem le_hypergraphEntropy [Fintype X] {H : Hypergraph X} {p : PMF X} {r : ℝ≥0∞}
    (hr : ∀ W : DiscreteChannel X ↥(indepFinsets H), IsHypergraphFaithful H p W →
      r ≤ ENNReal.ofReal (channelMutualInfo p W)) :
    r ≤ hypergraphEntropy H p :=
  le_sInf fun _ ⟨W, hW, h⟩ ↦ h ▸ hr W hW

/-- Indicator membership distortion $d_{\mathcal{F}}(x, S) = \mathbf{1}_{x \notin S}$. -/
def membershipDist (F : Finset (Finset X)) (x : X) (S : ↥F) : ℝ := by
  classical exact if x ∈ S.val then 0 else 1

/-- Definitional unfolding of `membershipDist`. -/
lemma membershipDist_def (F : Finset (Finset X)) (x : X) (S : ↥F) [Decidable (x ∈ S.val)] :
    membershipDist F x S = if x ∈ S.val then 0 else 1 := by
  classical simp only [membershipDist]; split_ifs <;> simp_all

/-- Membership distortion is nonnegative everywhere. -/
theorem membershipDist_nonneg (F : Finset (Finset X)) (x : X) (S : ↥F) :
    0 ≤ membershipDist F x S := by classical simp only [membershipDist]; split_ifs <;> norm_num

/-- Membership distortion is at most `1` everywhere. -/
theorem membershipDist_le_one (F : Finset (Finset X)) (x : X) (S : ↥F) :
    membershipDist F x S ≤ 1 := by classical simp only [membershipDist]; split_ifs <;> norm_num

/-- `membershipDist F x S = 0` when `x ∈ S.1`. -/
@[simp] theorem membershipDist_of_mem {F : Finset (Finset X)} {x : X} {S : ↥F} (hx : x ∈ S.val) :
    membershipDist F x S = 0 := by classical simp [membershipDist, hx]

/-- `membershipDist F x S = 1` when `x ∉ S.1`. -/
@[simp] theorem membershipDist_of_notMem {F : Finset (Finset X)} {x : X} {S : ↥F} (hx : x ∉ S.val) :
    membershipDist F x S = 1 := by classical simp [membershipDist, hx]

/-- Inclusion-maximal $\mathcal{H}$-independent subsets of `X`. -/
def maxIndepFinsets [Fintype X] (H : Hypergraph X) : Finset (Finset X) := by
  classical exact (indepFinsets H).filter fun S ↦ ∀ T ∈ indepFinsets H, S ⊆ T → T = S

/-- Definitional unfolding of `maxIndepFinsets`. -/
lemma maxIndepFinsets_def [Fintype X] (H : Hypergraph X)
    [DecidablePred fun S : Finset X ↦ ∀ T ∈ indepFinsets H, S ⊆ T → T = S] :
    maxIndepFinsets H = (indepFinsets H).filter fun S ↦ ∀ T ∈ indepFinsets H, S ⊆ T → T = S := by
  classical ext S; simp [maxIndepFinsets]

/-- Membership characterization of `maxIndepFinsets H`. -/
@[simp, grind =] theorem mem_maxIndepFinsets_iff [Fintype X] {H : Hypergraph X} {S : Finset X} :
    S ∈ maxIndepFinsets H ↔ S ∈ indepFinsets H ∧ ∀ T ∈ indepFinsets H, S ⊆ T → T = S := by
  classical simp [maxIndepFinsets]

/-- Every $\mathcal{H}$-independent set `S` is contained in an inclusion-maximal one. -/
theorem subset_maxIndepFinsets_of_mem_indepFinsets [Fintype X] {H : Hypergraph X}
    {S : Finset X} (hS : S ∈ indepFinsets H) :
    ∃ T ∈ maxIndepFinsets H, S ⊆ T := by
  classical
  obtain ⟨T, hTC, hT_max⟩ := Finset.exists_max_image ((indepFinsets H).filter (S ⊆ ·)) Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨hS, Subset.rfl⟩⟩
  obtain ⟨hT_indep, hST⟩ := Finset.mem_filter.mp hTC
  exact ⟨T, mem_maxIndepFinsets_iff.mpr ⟨hT_indep, fun U hU hTU ↦ (Finset.eq_of_subset_of_card_le
    hTU (hT_max U (Finset.mem_filter.mpr ⟨hU, hST.trans hTU⟩))).symm⟩, hST⟩

end HypergraphEntropyDefs

/-! ### Zero-distortion rate-distortion equivalence and cofinality reduction -/

section ZeroDistortionAndCofinality

variable {X : Type*} [Fintype X]

private lemma expectedDistortion_membershipDist_le_zero_iff_gen {F : Finset (Finset X)}
    {p : PMF X} {W : DiscreteChannel X ↥F} :
    expectedDistortion p W (membershipDist F) ≤ 0 ↔
      ∀ x S, p x ≠ 0 → W x S ≠ 0 → x ∈ S.val := by
  have hnn (x : X) (S : ↥F) : 0 ≤ (p x).toReal * (W x S).toReal * membershipDist F x S :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (membershipDist_nonneg F x S)
  rw [show expectedDistortion p W (membershipDist F) ≤ 0 ↔
        expectedDistortion p W (membershipDist F) = 0 from
      ⟨fun h ↦ le_antisymm h (expectedDistortion_nonneg p W (membershipDist_nonneg F)), le_of_eq⟩,
    expectedDistortion_def,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Finset.sum_nonneg fun S _ ↦ hnn x S]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun S _ ↦ hnn _ S]
  refine ⟨fun h x S hpx hwxS ↦ by_contra fun hxS ↦ ?_, fun h x _ S _ ↦ ?_⟩
  · have hd0 : membershipDist F x S = 0 := (mul_eq_zero.mp (h x (Finset.mem_univ x) S
      (Finset.mem_univ S))).resolve_left (mul_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x))
      (ENNReal.toReal_pos hwxS ((W x).apply_ne_top S))).ne'
    rw [membershipDist_of_notMem hxS] at hd0; norm_num at hd0
  · by_cases hpx : p x = 0; · simp [hpx]
    by_cases hwxS : W x S = 0; · simp [hwxS]
    simp [membershipDist_of_mem (h x S hpx hwxS)]

/-- Zero expected `membershipDist` characterizes `(H, p)`-faithful channels. -/
theorem expectedDistortion_membershipDist_le_zero_iff (H : Hypergraph X) (p : PMF X)
    (W : DiscreteChannel X ↥(indepFinsets H)) :
    expectedDistortion p W (membershipDist (indepFinsets H)) ≤ 0 ↔ IsHypergraphFaithful H p W :=
  expectedDistortion_membershipDist_le_zero_iff_gen

/-- **Zero-distortion hypergraph entropy law**:
`erateDistortion p (membershipDist (indepFinsets H)) 0 = hypergraphEntropy H p`. -/
theorem erateDistortion_membershipDist_zero_eq_hypergraphEntropy (H : Hypergraph X) (p : PMF X) :
    erateDistortion p (membershipDist (indepFinsets H)) 0 = hypergraphEntropy H p := by
  rw [erateDistortion_def, hypergraphEntropy_def]
  simp_rw [mem_rdFeasibleChannels_iff, expectedDistortion_membershipDist_le_zero_iff]

/-- Finiteness characterization of `hypergraphEntropy H p`: `hypergraphEntropy H p < ⊤` if and
only if `∅ ∉ E(H)` and no `x ∈ supp(p)` forms a singleton loop `{x} ∈ E(H)`. -/
theorem hypergraphEntropy_lt_top_iff (H : Hypergraph X) (p : PMF X) :
    hypergraphEntropy H p < ⊤ ↔ ∅ ∉ E(H) ∧ ∀ x, p x ≠ 0 → ({x} : Set X) ∉ E(H) := by
  constructor
  · intro hlt
    have hne : {r : ℝ≥0∞ | ∃ W : DiscreteChannel X ↥(indepFinsets H),
        IsHypergraphFaithful H p W ∧ r = ENNReal.ofReal (channelMutualInfo p W)}.Nonempty :=
      by_contra fun hemp ↦ (lt_irrefl ⊤) <| by
        rwa [hypergraphEntropy_def, Set.not_nonempty_iff_eq_empty.mp hemp, sInf_empty] at hlt
    obtain ⟨_, W, hW, rfl⟩ := hne
    refine ⟨fun hemp ↦ ?_, fun x hpx hsing ↦ ?_⟩
    · obtain ⟨x₀, _⟩ := p.support_nonempty; obtain ⟨S, _⟩ := (W x₀).support_nonempty
      exact (mem_indepFinsets_iff.mp S.property).2 ∅ hemp (Set.empty_subset _)
    · obtain ⟨S, hS⟩ := (W x).support_nonempty
      exact (mem_indepFinsets_iff.mp S.property).2 {x} hsing
        (Set.singleton_subset_iff.mpr (hW x S hpx (((W x).mem_support_iff S).mp hS)))
  · rintro ⟨hemp, hsing⟩; classical
    obtain ⟨x₀, hx₀⟩ := p.support_nonempty
    have hsing_indep (x : X) (hx : p x ≠ 0) : ({x} : Finset X) ∈ indepFinsets H :=
      mem_indepFinsets_iff.mpr ⟨Finset.singleton_nonempty x, fun e he hes ↦ by
        rw [Finset.coe_singleton, Set.subset_singleton_iff_eq] at hes
        rcases hes with rfl | rfl; exacts [hemp he, hsing x hx he]⟩
    let W : DiscreteChannel X ↥(indepFinsets H) := fun x ↦
      if hx : p x ≠ 0 then PMF.pure ⟨{x}, hsing_indep x hx⟩
      else PMF.pure ⟨{x₀}, hsing_indep x₀ ((p.mem_support_iff x₀).mp hx₀)⟩
    refine (hypergraphEntropy_le_of_faithful (W := W) fun x S hpx hwxS ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top
    dsimp only [W] at hwxS; split_ifs at hwxS; rw [PMF.pure_apply] at hwxS
    rw [show S = ⟨{x}, hsing_indep x hpx⟩ from by_contra fun hne ↦ hwxS (by simp [hne])]
    exact Finset.mem_singleton_self x

/-- **Compact attainment of hypergraph entropy**: whenever `∅ ∉ E(H)` and no `x ∈ supp(p)` has a
singleton edge `{x} ∈ E(H)`, there exists an `(H, p)`-faithful channel attaining
`hypergraphEntropy H p`. -/
theorem hypergraphEntropy_attained (H : Hypergraph X) (p : PMF X)
    (hemp : ∅ ∉ E(H)) (hsing : ∀ x, p x ≠ 0 → ({x} : Set X) ∉ E(H)) :
    ∃ W : DiscreteChannel X ↥(indepFinsets H), IsHypergraphFaithful H p W ∧
      ENNReal.ofReal (channelMutualInfo p W) = hypergraphEntropy H p := by
  have hlt := (hypergraphEntropy_lt_top_iff H p).mpr ⟨hemp, hsing⟩
  rw [← erateDistortion_membershipDist_zero_eq_hypergraphEntropy] at hlt ⊢
  have hfeas : (rdFeasibleChannels p (membershipDist (indepFinsets H)) 0).Nonempty :=
    by_contra fun hemp' ↦ (lt_irrefl (⊤ : ENNReal))
      (((erateDistortion_eq_top_iff p _ 0).mpr fun W ↦ not_le.mp fun hle ↦ hemp' ⟨W, hle⟩) ▸ hlt)
  obtain ⟨W, hWd, hWr⟩ := erateDistortion_attained hfeas
  exact ⟨W, (expectedDistortion_membershipDist_le_zero_iff H p W).mp hWd, hWr⟩

/-- **Cofinality reduction for zero-distortion membership distortion**: if `F₁ ⊆ F₂` and every
`S ∈ F₂` is contained in some `T ∈ F₁`, then
`erateDistortion p (membershipDist F₁) 0 = erateDistortion p (membershipDist F₂) 0`. -/
theorem erateDistortion_membershipDist_zero_eq_of_cofinal (p : PMF X) {F₁ F₂ : Finset (Finset X)}
    (hsub : F₁ ⊆ F₂) (hcof : ∀ S ∈ F₂, ∃ T ∈ F₁, S ⊆ T) :
    erateDistortion p (membershipDist F₁) 0 = erateDistortion p (membershipDist F₂) 0 := by
  refine le_antisymm (le_erateDistortion fun W₂ hW₂ ↦ ?_) (le_erateDistortion fun W₁ hW₁ ↦ ?_)
  · rw [mem_rdFeasibleChannels_iff, expectedDistortion_membershipDist_le_zero_iff_gen] at hW₂
    let g : ↥F₂ → ↥F₁ :=
        fun S ↦ ⟨(hcof S.val S.property).choose, (hcof S.val S.property).choose_spec.1⟩
    exact (erateDistortion_le_of_mem_rdFeasibleChannels (W := fun x ↦ (W₂ x).map g) <| by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_membershipDist_le_zero_iff_gen]
      intro x T hpx hT; obtain ⟨S, hS_ne, rfl⟩ := exists_preimage_map_ne_zero hT
      exact (hcof S.val S.property).choose_spec.2 (hW₂ x S hpx hS_ne)).trans
      (ENNReal.ofReal_le_ofReal (channelMutualInfo_map_le p W₂ g))
  · rw [mem_rdFeasibleChannels_iff, expectedDistortion_membershipDist_le_zero_iff_gen] at hW₁
    let ι : ↥F₁ → ↥F₂ := fun S ↦ ⟨S.val, hsub S.property⟩
    exact (erateDistortion_le_of_mem_rdFeasibleChannels (W := fun x ↦ (W₁ x).map ι) <| by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_membershipDist_le_zero_iff_gen]
      intro x T hpx hT; obtain ⟨S, hS_ne, hST⟩ := exists_preimage_map_ne_zero hT
      exact congrArg Subtype.val hST ▸ hW₁ x S hpx hS_ne).trans
      (ENNReal.ofReal_le_ofReal (channelMutualInfo_map_le p W₁ ι))

/-- Sperner maximal-set reduction: `hypergraphEntropy H p` equals the zero-distortion
rate-distortion rate on `maxIndepFinsets H`. -/
theorem hypergraphEntropy_eq_erateDistortion_maxIndepFinsets (H : Hypergraph X) (p : PMF X) :
    hypergraphEntropy H p = erateDistortion p (membershipDist (maxIndepFinsets H)) 0 := by
  classical
  rw [← erateDistortion_membershipDist_zero_eq_hypergraphEntropy H p]
  exact (erateDistortion_membershipDist_zero_eq_of_cofinal p
    (Finset.filter_subset _ _) fun _ hS ↦ subset_maxIndepFinsets_of_mem_indepFinsets hS).symm

end ZeroDistortionAndCofinality

/-! ### Monotonicity, boundary hypergraphs, and Shannon upper bounds -/

section MonotonicityAndBounds

variable {X : Type*} [Fintype X]

/-- **Monotonicity of hypergraph entropy**: adding hyperedges can only shrink independent sets
and hence increases hypergraph entropy. -/
theorem hypergraphEntropy_mono {H₁ H₂ : Hypergraph X} (hsub : E(H₁) ⊆ E(H₂)) (p : PMF X) :
    hypergraphEntropy H₁ p ≤ hypergraphEntropy H₂ p := by
  refine le_hypergraphEntropy fun W₂ hW₂ ↦ ?_
  let ι : ↥(indepFinsets H₂) → ↥(indepFinsets H₁) := fun S ↦
    ⟨S.val, mem_indepFinsets_iff.mpr ⟨(mem_indepFinsets_iff.mp S.property).1,
      fun e he ↦ (mem_indepFinsets_iff.mp S.property).2 e (hsub he)⟩⟩
  refine (hypergraphEntropy_le_of_faithful (W := fun x ↦ (W₂ x).map ι) fun x T hpx hT ↦ ?_).trans
    (ENNReal.ofReal_le_ofReal (channelMutualInfo_map_le p W₂ ι))
  obtain ⟨S, hS_ne, hST⟩ := exists_preimage_map_ne_zero hT
  exact congrArg Subtype.val hST ▸ hW₂ x S hpx hS_ne

/-- The empty hypergraph `⊥` has zero hypergraph entropy. -/
@[simp] theorem hypergraphEntropy_bot (p : PMF X) :
    hypergraphEntropy (⊥ : Hypergraph X) p = 0 := by
  classical
  obtain ⟨x₀, _⟩ := p.support_nonempty
  let S₀ : ↥(indepFinsets (⊥ : Hypergraph X)) :=
    ⟨Finset.univ, mem_indepFinsets_iff.mpr ⟨⟨x₀, Finset.mem_univ x₀⟩, fun e he ↦ by simp at he⟩⟩
  rw [← erateDistortion_membershipDist_zero_eq_hypergraphEntropy]
  refine erateDistortion_eq_zero_of_const_le ⟨S₀, ?_⟩
  rw [expectedDistortion_const_pure]; exact le_of_eq (Finset.sum_eq_zero fun x _ ↦ by simp [S₀])

/-- Independent sets of `Hypergraph.completePairHypergraph X` are precisely singletons `{x}`. -/
theorem mem_indepFinsets_completePairHypergraph_iff {S : Finset X} :
    S ∈ indepFinsets (Hypergraph.completePairHypergraph X) ↔ ∃ x : X, S = {x} := by
  rw [mem_indepFinsets_iff]
  refine ⟨fun ⟨⟨x, hx⟩, hno⟩ ↦ ⟨x, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ by simp_all⟩⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ ⟨Finset.singleton_nonempty x, fun e ⟨a, b, hab, he⟩ hes ↦ by
      rw [he, Finset.coe_singleton] at hes
      exact hab ((hes (Set.mem_insert a _)).trans (hes (Set.mem_insert_of_mem a rfl)).symm)⟩⟩
  rw [Finset.mem_singleton]; by_contra hne
  refine hno {x, y} ⟨x, y, Ne.symm hne, rfl⟩ fun z hz ↦ ?_
  rcases Set.mem_insert_iff.mp hz with rfl | hz'
  · exact Finset.mem_coe.mpr hx
  · exact Finset.mem_coe.mpr (Set.mem_singleton_iff.mp hz' ▸ hy)

/-- **Hypergraph entropy of the complete `2`-uniform graph** equals the Shannon entropy
`ENNReal.ofReal (pmfEntropyBase 2 p)`. -/
theorem hypergraphEntropy_completePairHypergraph (p : PMF X) :
    hypergraphEntropy (Hypergraph.completePairHypergraph X) p =
      ENNReal.ofReal (pmfEntropyBase 2 p) := by
  let ι : X → ↥(indepFinsets (Hypergraph.completePairHypergraph X)) :=
    fun x ↦ ⟨{x}, mem_indepFinsets_completePairHypergraph_iff.mpr ⟨x, rfl⟩⟩
  have hι_inj : Function.Injective ι :=
    fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h)
  have hmi_pure : channelMutualInfo p (fun x ↦ PMF.pure (ι x)) = pmfEntropyBase 2 p := by
    have hout : channelOutputPMF p (fun x ↦ PMF.pure (ι x)) = p.map ι := rfl
    rw [channelMutualInfo_def, hout, pmfShannonEntropyReal_map_of_injective p hι_inj]
    simp [pmfEntropyBase_def, ← pmfShannonEntropyReal_def]
  refine le_antisymm ?_ (le_hypergraphEntropy fun W hW ↦ ENNReal.ofReal_le_ofReal ?_)
  · refine (hypergraphEntropy_le_of_faithful fun x S _ hwxS ↦ ?_).trans_eq (by rw [hmi_pure])
    rw [PMF.pure_apply] at hwxS
    rw [show S = ι x from by_contra fun hne ↦ hwxS (by simp [hne])]
    exact Finset.mem_singleton_self x
  · have hrow (x : X) (hpx : p x ≠ 0) : W x = PMF.pure (ι x) := by
      have hother (T) (hne : T ≠ ι x) : W x T = 0 := by_contra fun hWT ↦
        let ⟨y, hy⟩ := mem_indepFinsets_completePairHypergraph_iff.mp T.property
        hne (Subtype.ext (by simp [ι, hy, show x = y by simpa [hy] using hW x T hpx hWT]))
      have hsum : ∑ T : ↥(indepFinsets (Hypergraph.completePairHypergraph X)), W x T = 1 :=
        (tsum_fintype _).symm.trans (W x).tsum_coe
      rw [Finset.sum_eq_single (ι x) (fun T _ hne ↦ hother T hne) (by simp)] at hsum
      ext S; by_cases hS : S = ι x <;> simp [PMF.pure_apply, hS, hother S, hsum]
    have hout : channelOutputPMF p W = p.map ι := by
      ext S; rw [channelOutputPMF_apply_fintype, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hpx : p x = 0; · simp [hpx]
      rw [hrow x hpx, PMF.pure_apply]; by_cases hS : S = ι x <;> simp [hS]
    have hcond : ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases hpx : p x = 0; · simp [hpx]
        rw [hrow x hpx, pmfShannonEntropyReal_pure, mul_zero]
    rw [channelMutualInfo_def, hout, hcond, sub_zero,
      pmfShannonEntropyReal_map_of_injective p hι_inj]
    simp [pmfEntropyBase_def, ← pmfShannonEntropyReal_def]

/-- Whenever `∅ ∉ E(H)` and no `x ∈ supp(p)` is a singleton edge,
`hypergraphEntropy H p ≤ ENNReal.ofReal (pmfEntropyBase 2 p)`. -/
theorem hypergraphEntropy_le_pmfEntropyBase_two (H : Hypergraph X) (p : PMF X)
    (hemp : ∅ ∉ E(H)) (hsing : ∀ x, p x ≠ 0 → ({x} : Set X) ∉ E(H)) :
    hypergraphEntropy H p ≤ ENNReal.ofReal (pmfEntropyBase 2 p) :=
  let ⟨W, _, hW_eq⟩ := hypergraphEntropy_attained H p hemp hsing
  hW_eq.symm.trans_le (ENNReal.ofReal_le_ofReal (channelMutualInfo_le_pmfEntropyBase_two p W))

/-- Whenever `∅ ∉ E(H)` and no `x ∈ supp(p)` is a singleton edge,
`hypergraphEntropy H p ≤ ENNReal.ofReal (Real.logb 2 (Fintype.card X))`. -/
theorem hypergraphEntropy_le_logb_card (H : Hypergraph X) (p : PMF X)
    (hemp : ∅ ∉ E(H)) (hsing : ∀ x, p x ≠ 0 → ({x} : Set X) ∉ E(H)) :
    hypergraphEntropy H p ≤ ENNReal.ofReal (Real.logb 2 (Fintype.card X)) :=
  let ⟨W, _, hW_eq⟩ := hypergraphEntropy_attained H p hemp hsing
  hW_eq.symm.trans_le (ENNReal.ofReal_le_ofReal (channelMutualInfo_le_logb_card_left p W))

end MonotonicityAndBounds

/-! ### Conditional PMF, mutual-information scaling, and hypergraph core factorization -/

section CoreFactorization

/-- Conditional probability mass function $p_C(a) = p(a) / \sum_{x \in C} p(x)$ restricted to a
subset `C : Finset X` with nonzero mass. -/
def condFinsetPMF {X : Type*} (p : PMF X) (C : Finset X) (hC : ∑ x ∈ C, p x ≠ 0) :
    PMF ↥C :=
  PMF.ofFintype (fun a : ↥C ↦ p a.val / ∑ x ∈ C, p x) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_coe_sort C (fun x ↦ p x), ← div_eq_mul_inv,
      ENNReal.div_self hC (finset_sum_pmf_ne_top p C)])

/-- Definitional unfolding of `condFinsetPMF`. -/
lemma condFinsetPMF_def {X : Type*} (p : PMF X) (C : Finset X) (hC : ∑ x ∈ C, p x ≠ 0) :
    condFinsetPMF p C hC = PMF.ofFintype (fun a : ↥C ↦ p a.val / ∑ x ∈ C, p x) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_coe_sort C (fun x ↦ p x), ← div_eq_mul_inv,
        ENNReal.div_self hC (finset_sum_pmf_ne_top p C)]) := rfl

/-- Pointwise evaluation of `condFinsetPMF p C hC`. -/
@[simp, grind =] theorem condFinsetPMF_apply {X : Type*} (p : PMF X) (C : Finset X)
    (hC : ∑ x ∈ C, p x ≠ 0) (a : ↥C) : condFinsetPMF p C hC a = p a.val / ∑ x ∈ C, p x := by
  simp [condFinsetPMF]

/-- Real-valued evaluation of `condFinsetPMF p C hC`. -/
theorem toReal_condFinsetPMF_apply {X : Type*} (p : PMF X) (C : Finset X)
    (hC : ∑ x ∈ C, p x ≠ 0) (a : ↥C) :
    (condFinsetPMF p C hC a).toReal = (p a.val).toReal / ∑ x ∈ C, (p x).toReal := by
  rw [condFinsetPMF_apply, ENNReal.toReal_div, ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x]

private lemma sum_toReal_condFinset_pos {X : Type*} (p : PMF X) (C : Finset X)
    (hC : ∑ x ∈ C, p x ≠ 0) : 0 < ∑ x ∈ C, (p x).toReal := by
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x]
  exact ENNReal.toReal_pos hC (finset_sum_pmf_ne_top p C)

private lemma condFinsetPMF_apply_ne_zero_iff {X : Type*} (p : PMF X) (C : Finset X)
    (hC : ∑ x ∈ C, p x ≠ 0) (a : ↥C) : condFinsetPMF p C hC a ≠ 0 ↔ p a.val ≠ 0 := by
  rw [condFinsetPMF_apply]
  exact ⟨fun h hp0 ↦ h (by simp [hp0]),
    fun h ↦ ENNReal.div_ne_zero.mpr ⟨h, finset_sum_pmf_ne_top p C⟩⟩

private lemma single_mul_le_output {X Z : Type*} (p : PMF X) (W : DiscreteChannel X Z)
    (x : X) (z : Z) : p x * W x z ≤ channelOutputPMF p W z := by
  rw [channelOutputPMF_def, PMF.bind_apply]; exact le_tsum (fun x' ↦ p x' * W x' z) x

private lemma single_toReal_mul_le_output {X Z : Type*} (p : PMF X)
    (W : DiscreteChannel X Z) (x : X) (z : Z) :
    (p x).toReal * (W x z).toReal ≤ (channelOutputPMF p W z).toReal := by
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono ((channelOutputPMF p W).apply_ne_top z) (single_mul_le_output p W x z)

/-- Extending a channel `W_C : DiscreteChannel ↥C Y` off `C` by its output marginal
`channelOutputPMF (condFinsetPMF p C hC) W_C` (pushed forward along an injection `ι : Y → Z`)
scales channel mutual information by the event mass `∑ x ∈ C, (p x).toReal`. -/
theorem channelMutualInfo_extend_core_eq {X Y Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype Z] (p : PMF X) (C : Finset X) (hC : ∑ x ∈ C, p x ≠ 0)
    (W_C : DiscreteChannel ↥C Y) (ι : Y → Z) (hι : Function.Injective ι) :
    channelMutualInfo p (fun x ↦ if hx : x ∈ C then (W_C ⟨x, hx⟩).map ι
        else (channelOutputPMF (condFinsetPMF p C hC) W_C).map ι) =
      (∑ x ∈ C, (p x).toReal) * channelMutualInfo (condFinsetPMF p C hC) W_C := by
  let pC := condFinsetPMF p C hC; let qC := channelOutputPMF pC W_C
  let W : DiscreteChannel X Z := fun x ↦ if hx : x ∈ C then (W_C ⟨x, hx⟩).map ι else qC.map ι
  have hmass_ne_top := finset_sum_pmf_ne_top p C
  have hout : channelOutputPMF p W = qC.map ι := by
    ext z; rw [channelOutputPMF_apply_fintype, ← Finset.sum_sdiff (Finset.subset_univ C)]
    have hC_term : ∑ x ∈ C, p x * W x z = (∑ x ∈ C, p x) * qC.map ι z := by
      have h1 : qC.map ι z = ∑ a ∈ C.attach, pC a * (W_C a).map ι z := by
        dsimp [qC]; rw [channelOutputPMF_def, PMF.map_bind, PMF.bind_apply, tsum_fintype]
        simp only [← Finset.univ_eq_attach]
      rw [h1, Finset.mul_sum, ← Finset.sum_coe_sort C (fun x ↦ p x * W x z)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hWa : W a.val = (W_C a).map ι := by have := a.property; dsimp [W]; split_ifs; rfl
      rw [hWa, condFinsetPMF_apply, ← mul_assoc,
        ENNReal.mul_div_cancel' (fun h ↦ False.elim (hC h)) (fun h ↦ False.elim (hmass_ne_top h))]
    have hOut_term : ∑ x ∈ Finset.univ \ C, p x * W x z =
        (∑ x ∈ Finset.univ \ C, p x) * qC.map ι z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxC : x ∉ C := (Finset.mem_sdiff.mp hx).2
      rw [show W x = qC.map ι by dsimp [W]; split_ifs; rfl]
    rw [hOut_term, hC_term, ← add_mul, Finset.sum_sdiff (Finset.subset_univ C),
      (tsum_fintype _).symm.trans p.tsum_coe, one_mul]
  have hcond : (∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x)) =
      (∑ x ∈ C, (p x).toReal) * (∑ a : ↥C, (pC a).toReal * pmfShannonEntropyReal (W_C a)) +
        (1 - ∑ x ∈ C, (p x).toReal) * pmfShannonEntropyReal qC := by
    rw [← Finset.sum_sdiff (Finset.subset_univ C), add_comm]
    have hC_ent : ∑ x ∈ C, (p x).toReal * pmfShannonEntropyReal (W x) =
        (∑ x ∈ C, (p x).toReal) * (∑ a : ↥C, (pC a).toReal * pmfShannonEntropyReal (W_C a)) := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort C (fun x ↦ (p x).toReal * _)]
      refine Finset.sum_congr (by ext; simp) fun a _ ↦ ?_
      have ha : W a.val = (W_C a).map ι := by have := a.property; dsimp [W]; split_ifs; rfl
      rw [ha, pmfShannonEntropyReal_map_of_injective (W_C a) hι, toReal_condFinsetPMF_apply,
        ← mul_assoc, mul_div_cancel₀ _ (sum_toReal_condFinset_pos p C hC).ne']
    have hOut_ent : ∑ x ∈ Finset.univ \ C, (p x).toReal * pmfShannonEntropyReal (W x) =
        (1 - ∑ x ∈ C, (p x).toReal) * pmfShannonEntropyReal qC := by
      have htot := p.sum_toReal_eq_one; rw [← Finset.sum_sdiff (Finset.subset_univ C)] at htot
      rw [show 1 - ∑ x ∈ C, (p x).toReal = ∑ x ∈ Finset.univ \ C, (p x).toReal by linarith,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxC : x ∉ C := (Finset.mem_sdiff.mp hx).2
      rw [show W x = qC.map ι by dsimp [W]; split_ifs; rfl,
        pmfShannonEntropyReal_map_of_injective qC hι]
    rw [hC_ent, hOut_ent]
  rw [channelMutualInfo_def, hout, pmfShannonEntropyReal_map_of_injective qC hι, hcond,
    channelMutualInfo_def]; ring

/-- Event-conditioning lower bound for mutual information: for any event `C : Finset X` with
nonzero probability and any discrete channel `W`,
`(∑ x ∈ C, (p x).toReal) * channelMutualInfo (condFinsetPMF p C hC) (fun a ↦ W a.1) ≤
  channelMutualInfo p W`. -/
theorem condFinsetPMF_mul_channelMutualInfo_le_id {X Z : Type*} [Fintype X] [Fintype Z]
    (p : PMF X) (C : Finset X) (hC : ∑ x ∈ C, p x ≠ 0) (W : DiscreteChannel X Z) :
    (∑ x ∈ C, (p x).toReal) * channelMutualInfo (condFinsetPMF p C hC) (fun a ↦ W a.val) ≤
      channelMutualInfo p W := by
  let pC := condFinsetPMF p C hC; let W_C : DiscreteChannel ↥C Z := fun a ↦ W a.val
  let q := channelOutputPMF p W; let qC := channelOutputPMF pC W_C
  have hpC_pos := sum_toReal_condFinset_pos p C hC
  have hmi_p : Real.log 2 * channelMutualInfo p W =
      ∑ x : X, (p x).toReal * discreteKLDiv (fun z ↦ (W x z).toReal) (fun z ↦ (q z).toReal) := by
    dsimp [q]; rw [channelMutualInfo_eq_sum_discreteKLDiv]
    simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_div_cancel₀ _ log_two_pos.ne']
  have hmi_pC : Real.log 2 * channelMutualInfo pC W_C =
      ∑ a ∈ C.attach, (pC a).toReal *
        discreteKLDiv (fun z ↦ (W_C a z).toReal) (fun z ↦ (qC z).toReal) := by
    dsimp [qC, W_C]; rw [channelMutualInfo_eq_sum_discreteKLDiv]
    simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_div_cancel₀ _ log_two_pos.ne',
      ← Finset.univ_eq_attach]
  have hC_kl : ∑ x ∈ C, (p x).toReal *
        discreteKLDiv (fun z ↦ (W x z).toReal) (fun z ↦ (q z).toReal) ≤
      Real.log 2 * channelMutualInfo p W := by
    rw [hmi_p]; refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun x _ _ ↦ ?_
    by_cases hpx : p x = 0; · simp [hpx]
    refine mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg) (W x).sum_toReal_eq_one q.sum_toReal_eq_one fun z hqz ↦ ?_)
    have hqz0 := ((ENNReal.toReal_eq_zero_iff (q z)).mp hqz).resolve_right (q.apply_ne_top z)
    rw [(mul_eq_zero.mp (le_antisymm ((single_mul_le_output p W x z).trans_eq hqz0)
      zero_le)).resolve_left hpx, ENNReal.toReal_zero]
  have hsplit : ∑ x ∈ C, (p x).toReal *
        discreteKLDiv (fun z ↦ (W x z).toReal) (fun z ↦ (q z).toReal) =
      (∑ x ∈ C, (p x).toReal) * (Real.log 2 * channelMutualInfo pC W_C +
        discreteKLDiv (fun z ↦ (qC z).toReal) (fun z ↦ (q z).toReal)) := by
    rw [← Finset.sum_coe_sort C (fun x ↦ (p x).toReal * _)]
    have h1 : ∑ a : ↥C, (p a.val).toReal *
          discreteKLDiv (fun z ↦ (W a.val z).toReal) (fun z ↦ (q z).toReal) =
        (∑ x ∈ C, (p x).toReal) * ∑ a ∈ C.attach, (pC a).toReal *
          discreteKLDiv (fun z ↦ (W_C a z).toReal) (fun z ↦ (q z).toReal) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr (by ext; simp) fun a _ ↦ ?_
      rw [toReal_condFinsetPMF_apply, ← mul_assoc, mul_div_cancel₀ _ hpC_pos.ne']
    rw [h1]; congr 1; rw [hmi_pC]; simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    have hterm (a : ↥C) (z : Z) :
        (pC a).toReal * ((W_C a z).toReal * Real.log ((W_C a z).toReal / (q z).toReal)) =
          (pC a).toReal * ((W_C a z).toReal * Real.log ((W_C a z).toReal / (qC z).toReal)) +
            (pC a).toReal * (W_C a z).toReal * Real.log ((qC z).toReal / (q z).toReal) := by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := pC a)) with hpa0 | hpa_pos
      · simp [← hpa0]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W_C a z)) with hw0 | hw_pos
      · simp [← hw0]
      have hqCz_pos : 0 < (qC z).toReal :=
        (mul_pos hpa_pos hw_pos).trans_le (single_toReal_mul_le_output pC W_C a z)
      have hpa1_pos : 0 < (p a.val).toReal := ENNReal.toReal_pos
        ((condFinsetPMF_apply_ne_zero_iff p C hC a).mp fun h0 ↦ by
          rw [h0, ENNReal.toReal_zero] at hpa_pos; exact lt_irrefl 0 hpa_pos) (p.apply_ne_top a.val)
      have hqz_pos : 0 < (q z).toReal :=
        (mul_pos hpa1_pos hw_pos).trans_le (single_toReal_mul_le_output p W a.val z)
      rw [Real.log_div hw_pos.ne' hqz_pos.ne', Real.log_div hw_pos.ne' hqCz_pos.ne',
        Real.log_div hqCz_pos.ne' hqz_pos.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul, toReal_channelOutputPMF_apply]; congr 1
  have hkl_nn : 0 ≤ discreteKLDiv (fun z ↦ (qC z).toReal) (fun z ↦ (q z).toReal) := by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      qC.sum_toReal_eq_one q.sum_toReal_eq_one fun z hqz ↦ ?_
    have hqz0 := ((ENNReal.toReal_eq_zero_iff (q z)).mp hqz).resolve_right (q.apply_ne_top z)
    have hqCz0 : qC z = 0 := by
      rw [channelOutputPMF_apply_fintype]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [condFinsetPMF_apply]
      rcases mul_eq_zero.mp (le_antisymm ((single_mul_le_output p W a.val z).trans_eq hqz0)
        zero_le) with hpa0 | hw0
      · simp [hpa0]
      · simp [W_C, hw0]
    simp [hqCz0]
  refine le_of_mul_le_mul_left ?_ log_two_pos
  calc Real.log 2 * ((∑ x ∈ C, (p x).toReal) * channelMutualInfo pC W_C)
      = (∑ x ∈ C, (p x).toReal) * (Real.log 2 * channelMutualInfo pC W_C) := by ring
    _ ≤ (∑ x ∈ C, (p x).toReal) * (Real.log 2 * channelMutualInfo pC W_C +
          discreteKLDiv (fun z ↦ (qC z).toReal) (fun z ↦ (q z).toReal)) := by nlinarith
    _ ≤ Real.log 2 * channelMutualInfo p W := hsplit ▸ hC_kl

private lemma condFinsetPMF_mul_channelMutualInfo_le {X Y Z : Type*} [Fintype X] [Fintype Y]
    [Fintype Z] (p : PMF X) (C : Finset X) (hC : ∑ x ∈ C, p x ≠ 0)
    (W : DiscreteChannel X Y) (g : Y → Z) :
    (∑ x ∈ C, (p x).toReal) * channelMutualInfo (condFinsetPMF p C hC) (fun a ↦ (W a.val).map g) ≤
      channelMutualInfo p W :=
  (condFinsetPMF_mul_channelMutualInfo_le_id p C hC (fun x ↦ (W x).map g)).trans
    (channelMutualInfo_map_le p W g)

/-- **Active-core factorization (zero core-mass case)**: if every hyperedge of `H` lies in `C`,
`∅ ∉ E(H)`, and `∑ x ∈ C, p x = 0`, then `hypergraphEntropy H p = 0`. -/
theorem hypergraphEntropy_eq_zero_of_activeCore_mass_zero {X : Type*} [Fintype X]
    (H : Hypergraph X) (p : PMF X) (C : Finset X) (hsub : ∀ e ∈ E(H), e ⊆ (C : Set X))
    (hemp : ∅ ∉ E(H)) (hC0 : ∑ x ∈ C, p x = 0) :
    hypergraphEntropy H p = 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hx₀C : x₀ ∉ C := fun hx ↦
    ((p.mem_support_iff x₀).mp hx₀) ((Finset.sum_eq_zero_iff.mp hC0) x₀ hx)
  let compC : Finset X := Finset.univ \ C
  have hcomp_indep : compC ∈ indepFinsets H :=
    mem_indepFinsets_iff.mpr ⟨⟨x₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₀, hx₀C⟩⟩,
      fun e he hes ↦ hemp (Set.eq_empty_iff_forall_notMem.mpr (fun z hz ↦
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp (hes hz))).2 (hsub e he hz)) ▸ he)⟩
  rw [← erateDistortion_membershipDist_zero_eq_hypergraphEntropy]
  refine erateDistortion_eq_zero_of_const_le ⟨⟨compC, hcomp_indep⟩, ?_⟩
  rw [expectedDistortion_const_pure]; refine le_of_eq (Finset.sum_eq_zero fun x _ ↦ ?_)
  by_cases hxC : x ∈ C
  · simp [(Finset.sum_eq_zero_iff.mp hC0) x hxC]
  · simp [compC, hxC]

/-- **Active-core factorization (positive core-mass case)**: if every hyperedge of `H` lies in `C`
and `hC : ∑ x ∈ C, p x ≠ 0`, then
`hypergraphEntropy H p =
  ENNReal.ofReal (∑ x ∈ C, (p x).toReal) *
    hypergraphEntropy (Hypergraph.restrictHypergraph H C) (condFinsetPMF p C hC)`. -/
theorem hypergraphEntropy_eq_mul_condFinsetPMF {X : Type*} [Fintype X] (H : Hypergraph X)
    (p : PMF X) (C : Finset X) (hsub : ∀ e ∈ E(H), e ⊆ (C : Set X)) (hC : ∑ x ∈ C, p x ≠ 0) :
    hypergraphEntropy H p =
      ENNReal.ofReal (∑ x ∈ C, (p x).toReal) *
        hypergraphEntropy (Hypergraph.restrictHypergraph H C) (condFinsetPMF p C hC) := by
  classical
  let pC := condFinsetPMF p C hC; let HC := Hypergraph.restrictHypergraph H (C : Set X)
  have hpC_mass_pos := sum_toReal_condFinset_pos p C hC
  have hfeas_iff :
      (∅ ∉ E(H) ∧ ∀ x, p x ≠ 0 → ({x} : Set X) ∉ E(H)) ↔
        (∅ ∉ E(HC) ∧ ∀ a : ↥C, pC a ≠ 0 → ({a} : Set ↥C) ∉ E(HC)) := by
    refine ⟨fun ⟨hemp, hsing⟩ ↦ ⟨fun h ↦ hemp ?_, fun a hpa h ↦
      hsing a.val ((condFinsetPMF_apply_ne_zero_iff p C hC a).mp hpa) ?_⟩,
      fun ⟨hempC, hsingC⟩ ↦ ⟨fun hemp ↦ hempC ?_, fun x hpx hsing ↦ ?_⟩⟩
    · have h' := Hypergraph.mem_restrictHypergraph_edgeSet_iff.mp h
      rwa [Set.image_empty] at h'
    · have h' := Hypergraph.mem_restrictHypergraph_edgeSet_iff.mp h
      rwa [Set.image_singleton] at h'
    · exact Hypergraph.mem_restrictHypergraph_edgeSet_iff.mpr (by simpa using hemp)
    · have hxC : x ∈ C := hsub {x} hsing (Set.mem_singleton x)
      exact hsingC ⟨x, hxC⟩ ((condFinsetPMF_apply_ne_zero_iff p C hC ⟨x, hxC⟩).mpr hpx)
        (Hypergraph.mem_restrictHypergraph_edgeSet_iff.mpr (by simpa using hsing))
  by_cases hfeas : ∅ ∉ E(H) ∧ ∀ x, p x ≠ 0 → ({x} : Set X) ∉ E(H)
  · have hfeasC := hfeas_iff.mp hfeas
    obtain ⟨W_C, hWC_faith, hWC_eq⟩ := hypergraphEntropy_attained HC pC hfeasC.1 hfeasC.2
    obtain ⟨W, hW_faith, hW_eq⟩ := hypergraphEntropy_attained H p hfeas.1 hfeas.2
    have hupper : hypergraphEntropy H p ≤
        ENNReal.ofReal (∑ x ∈ C, (p x).toReal) * hypergraphEntropy HC pC := by
      let extSet : ↥(indepFinsets HC) → ↥(indepFinsets H) := fun S ↦
        ⟨S.val.map (Function.Embedding.subtype (· ∈ C)) ∪ (Finset.univ \ C),
          mem_indepFinsets_iff.mpr ⟨by
            obtain ⟨a, ha⟩ := (mem_indepFinsets_iff.mp S.property).1
            exact ⟨a.val, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩)⟩,
            fun e he hes ↦ by
              have himg : Subtype.val '' (Subtype.val ⁻¹' e : Set ↥C) = e := by
                ext z; exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hz ↦ ⟨⟨z, hsub e he hz⟩, hz, rfl⟩⟩
              refine (mem_indepFinsets_iff.mp S.property).2 _
                (Hypergraph.mem_restrictHypergraph_edgeSet_iff.mpr (himg ▸ he)) fun a ha ↦ ?_
              rcases Finset.mem_union.mp (Finset.mem_coe.mp (hes ha)) with ha_map | ha_diff
              · obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp ha_map
                exact Subtype.ext hba ▸ Finset.mem_coe.mpr hb
              · exact False.elim ((Finset.mem_sdiff.mp ha_diff).2 a.property)⟩⟩
      have hext_inj : Function.Injective extSet := fun S₁ S₂ h ↦ Subtype.ext <|
        Finset.ext fun a ↦ by
        have hm := congrArg (fun T : ↥(indepFinsets H) ↦ a.val ∈ T.val) h
        simp only [extSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
          Finset.mem_sdiff, Finset.mem_univ, true_and] at hm
        exact ⟨fun ha ↦ (hm.mp (Or.inl ⟨a, ha, rfl⟩)).elim
            (fun ⟨b, hb, hba⟩ ↦ Subtype.ext hba ▸ hb) (fun h ↦ False.elim (h a.property)),
          fun ha ↦ (hm.mpr (Or.inl ⟨a, ha, rfl⟩)).elim
            (fun ⟨b, hb, hba⟩ ↦ Subtype.ext hba ▸ hb) (fun h ↦ False.elim (h a.property))⟩
      rw [← hWC_eq, ← ENNReal.ofReal_mul hpC_mass_pos.le,
        ← channelMutualInfo_extend_core_eq p C hC W_C extSet hext_inj]
      refine hypergraphEntropy_le_of_faithful fun x T hpx hWT ↦ ?_
      split_ifs at hWT with hxC
      · obtain ⟨S, hS_ne, rfl⟩ := exists_preimage_map_ne_zero hWT
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x, hxC⟩,
          hWC_faith ⟨x, hxC⟩ S ((condFinsetPMF_apply_ne_zero_iff p C hC ⟨x, hxC⟩).mpr hpx) hS_ne,
          rfl⟩)
      · obtain ⟨S, _, rfl⟩ := exists_preimage_map_ne_zero hWT
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩)
    have hlower : ENNReal.ofReal (∑ x ∈ C, (p x).toReal) * hypergraphEntropy HC pC ≤
        hypergraphEntropy H p := by
      obtain ⟨T₀, hT₀⟩ : (indepFinsets HC).Nonempty := by
        obtain ⟨a₀, _⟩ := pC.support_nonempty; obtain ⟨T, _⟩ := (W_C a₀).support_nonempty
        exact ⟨T.val, T.property⟩
      let g : ↥(indepFinsets H) → ↥(indepFinsets HC) := fun T ↦
        if hne : (T.val.subtype (· ∈ C)).Nonempty then
          ⟨T.val.subtype (· ∈ C), mem_indepFinsets_iff.mpr ⟨hne, fun e' he' hsub' ↦
            (mem_indepFinsets_iff.mp T.property).2 (Subtype.val '' e')
              (Hypergraph.mem_restrictHypergraph_edgeSet_iff.mp he') fun z ⟨a, ha, haz⟩ ↦
                haz ▸ Finset.mem_coe.mpr (Finset.mem_subtype.mp (hsub' ha))⟩⟩
        else ⟨T₀, hT₀⟩
      have hW_res_faith : IsHypergraphFaithful HC pC (fun a ↦ (W a.val).map g) :=
          fun a S hpa hWS ↦ by
        obtain ⟨T, hT_ne, rfl⟩ := exists_preimage_map_ne_zero hWS
        have haT := hW_faith a.val T ((condFinsetPMF_apply_ne_zero_iff p C hC a).mp hpa) hT_ne
        have hne : (T.val.subtype (· ∈ C)).Nonempty := ⟨a, Finset.mem_subtype.mpr haT⟩
        dsimp only [g]; split_ifs; exact Finset.mem_subtype.mpr haT
      calc ENNReal.ofReal (∑ x ∈ C, (p x).toReal) * hypergraphEntropy HC pC
          ≤ ENNReal.ofReal (∑ x ∈ C, (p x).toReal) *
              ENNReal.ofReal (channelMutualInfo pC (fun a ↦ (W a.val).map g)) :=
            mul_le_mul_of_nonneg_left (hypergraphEntropy_le_of_faithful hW_res_faith) zero_le
        _ = ENNReal.ofReal ((∑ x ∈ C, (p x).toReal) *
              channelMutualInfo pC (fun a ↦ (W a.val).map g)) :=
            (ENNReal.ofReal_mul hpC_mass_pos.le).symm
        _ ≤ ENNReal.ofReal (channelMutualInfo p W) :=
            ENNReal.ofReal_le_ofReal (condFinsetPMF_mul_channelMutualInfo_le p C hC W g)
        _ = hypergraphEntropy H p := hW_eq
    exact le_antisymm hupper hlower
  · have htop : hypergraphEntropy H p = ⊤ := by_contra fun hne ↦
      hfeas ((hypergraphEntropy_lt_top_iff H p).mp (lt_top_iff_ne_top.mpr hne))
    have htopC : hypergraphEntropy HC pC = ⊤ := by_contra fun hne ↦
      hfeas (hfeas_iff.mpr ((hypergraphEntropy_lt_top_iff HC pC).mp (lt_top_iff_ne_top.mpr hne)))
    rw [htop, htopC, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpC_mass_pos).ne']

private lemma mem_indepFinsets_pullbackHypergraph_iff {X Z : Type*} [Fintype X] [Fintype Z]
    [DecidableEq Z] {π : X → Z} {H₀ : Hypergraph Z} {S : Finset X} :
    S ∈ indepFinsets (Hypergraph.pullbackHypergraph π H₀) ↔
      S.Nonempty ∧ S.image π ∈ indepFinsets H₀ := by
  classical
  rw [mem_indepFinsets_iff, mem_indepFinsets_iff]
  refine ⟨fun ⟨hS, hno⟩ ↦ ⟨hS, hS.image π, fun e₀ he₀ hes ↦ ?_⟩, fun ⟨hS, _, hno⟩ ↦
    ⟨hS, fun e he hes ↦ hno (π '' e) he (by rw [Finset.coe_image]; exact Set.image_mono hes)⟩⟩
  obtain ⟨x₀, _⟩ := hS
  have hpre (z : Z) (hz : z ∈ e₀) : ∃ x ∈ S, π x = z := by
    have := hes hz; rwa [Finset.coe_image, Set.mem_image] at this
  let s : Z → X := fun z ↦ if hz : z ∈ e₀ then (hpre z hz).choose else x₀
  have hs (z : Z) (hz : z ∈ e₀) : s z = (hpre z hz).choose := by dsimp [s]; split_ifs; rfl
  have himg : π '' (s '' e₀) = e₀ := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hs w hw, (hpre w hw).choose_spec.2]; exact hw
    · intro hz
      exact ⟨s z, Set.mem_image_of_mem s hz, by rw [hs z hz, (hpre z hz).choose_spec.2]⟩
  refine hno (s '' e₀) (by rw [Hypergraph.mem_pullbackHypergraph_edgeSet_iff, himg]; exact he₀)
    fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ by rw [hs z hz]; exact Finset.mem_coe.mpr (hpre z hz).choose_spec.1

/-- **Pullback / quotient-core factorization**:
`hypergraphEntropy (Hypergraph.pullbackHypergraph π H₀) p = hypergraphEntropy H₀ (p.map π)`. -/
theorem hypergraphEntropy_pullbackHypergraph {X Z : Type*} [Fintype X] [Fintype Z]
    (π : X → Z) (H₀ : Hypergraph Z) (p : PMF X) :
    hypergraphEntropy (Hypergraph.pullbackHypergraph π H₀) p = hypergraphEntropy H₀ (p.map π) := by
  classical
  have hfeas_iff :
      (∅ ∉ E(Hypergraph.pullbackHypergraph π H₀) ∧
          ∀ x, p x ≠ 0 → ({x} : Set X) ∉ E(Hypergraph.pullbackHypergraph π H₀)) ↔
        (∅ ∉ E(H₀) ∧ ∀ z, p.map π z ≠ 0 → ({z} : Set Z) ∉ E(H₀)) := by
    simp only [Hypergraph.mem_pullbackHypergraph_edgeSet_iff, Set.image_empty, Set.image_singleton]
    refine and_congr_right fun _ ↦ ⟨fun h z hz hsz ↦ ?_, fun h x hx ↦ h (π x) ?_⟩
    · obtain ⟨x, hpx, rfl⟩ := exists_preimage_map_ne_zero hz; exact h x hpx hsz
    · rw [← (p.map π).mem_support_iff (π x), PMF.mem_support_map_iff]
      exact ⟨x, (p.mem_support_iff x).mp hx, rfl⟩
  by_cases hfeas : ∅ ∉ E(H₀) ∧ ∀ z, p.map π z ≠ 0 → ({z} : Set Z) ∉ E(H₀)
  · have hfeasX := hfeas_iff.mpr hfeas
    obtain ⟨W₀, hW₀_faith, hW₀_eq⟩ := hypergraphEntropy_attained H₀ (p.map π) hfeas.1 hfeas.2
    obtain ⟨W, hW_faith, hW_eq⟩ :=
      hypergraphEntropy_attained (Hypergraph.pullbackHypergraph π H₀) p hfeasX.1 hfeasX.2
    have hupper : hypergraphEntropy (Hypergraph.pullbackHypergraph π H₀) p ≤
        hypergraphEntropy H₀ (p.map π) := by
      obtain ⟨x₀, hx₀⟩ := p.support_nonempty
      have hS₀ : ({x₀} : Finset X) ∈ indepFinsets (Hypergraph.pullbackHypergraph π H₀) :=
        mem_indepFinsets_iff.mpr ⟨Finset.singleton_nonempty x₀, fun e he hes ↦ by
          rw [Finset.coe_singleton, Set.subset_singleton_iff_eq] at hes
          rcases hes with rfl | rfl
          exacts [hfeasX.1 he, hfeasX.2 x₀ ((p.mem_support_iff x₀).mp hx₀) he]⟩
      let h : ↥(indepFinsets H₀) → ↥(indepFinsets (Hypergraph.pullbackHypergraph π H₀)) := fun T ↦
        if hne : (Finset.univ.filter fun x ↦ π x ∈ T.val).Nonempty then
          ⟨Finset.univ.filter fun x ↦ π x ∈ T.val, mem_indepFinsets_pullbackHypergraph_iff.mpr
            ⟨hne, mem_indepFinsets_iff.mpr ⟨hne.image π, fun e₀ he₀ hes ↦
              (mem_indepFinsets_iff.mp T.property).2 e₀ he₀ fun z hz ↦ by
                have hz' := hes hz; rw [Finset.mem_coe, Finset.mem_image] at hz'
                obtain ⟨x, hx, rfl⟩ := hz'; exact (Finset.mem_filter.mp hx).2⟩⟩⟩
        else ⟨{x₀}, hS₀⟩
      have hW_pull_faith : IsHypergraphFaithful (Hypergraph.pullbackHypergraph π H₀) p
          (fun x ↦ (W₀ (π x)).map h) := fun x S hpx hWS ↦ by
        obtain ⟨T, hT_ne, rfl⟩ := exists_preimage_map_ne_zero hWS
        have hπxT := hW₀_faith (π x) T (by
          rw [← (p.map π).mem_support_iff (π x), PMF.mem_support_map_iff]
          exact ⟨x, (p.mem_support_iff x).mp hpx, rfl⟩) hT_ne
        have hne : (Finset.univ.filter fun x' ↦ π x' ∈ T.val).Nonempty :=
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hπxT⟩⟩
        dsimp only [h]; split_ifs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hπxT⟩
      exact (hypergraphEntropy_le_of_faithful hW_pull_faith).trans
        ((ENNReal.ofReal_le_ofReal ((channelMutualInfo_map_le p (W₀ ∘ π) h).trans_eq
          (channelMutualInfo_comp_left p W₀ π))).trans_eq hW₀_eq)
    have hlower : hypergraphEntropy H₀ (p.map π) ≤
        hypergraphEntropy (Hypergraph.pullbackHypergraph π H₀) p := by
      obtain ⟨z₀, hz₀⟩ := (p.map π).support_nonempty
      have hT₀ : ({z₀} : Finset Z) ∈ indepFinsets H₀ :=
        mem_indepFinsets_iff.mpr ⟨Finset.singleton_nonempty z₀, fun e he hes ↦ by
          rw [Finset.coe_singleton, Set.subset_singleton_iff_eq] at hes
          rcases hes with rfl | rfl
          exacts [hfeas.1 he, hfeas.2 z₀ (((p.map π).mem_support_iff z₀).mp hz₀) he]⟩
      let g : ↥(indepFinsets (Hypergraph.pullbackHypergraph π H₀)) → ↥(indepFinsets H₀) := fun S ↦
        ⟨S.val.image π, (mem_indepFinsets_pullbackHypergraph_iff.mp S.property).2⟩
      let W_mid : DiscreteChannel X ↥(indepFinsets H₀) := fun x ↦ (W x).map g
      let W₀' : DiscreteChannel Z ↥(indepFinsets H₀) := fun z ↦
        if hz : p.map π z ≠ 0 then (p.fiberCond π z hz).bind W_mid else PMF.pure ⟨{z₀}, hT₀⟩
      have hW₀'_faith : IsHypergraphFaithful H₀ (p.map π) W₀' := fun z T hz hWT ↦ by
        dsimp only [W₀'] at hWT; split_ifs at hWT; rw [PMF.bind_apply] at hWT
        obtain ⟨x, hx_prod⟩ : ∃ x, p.fiberCond π z hz x * W_mid x T ≠ 0 :=
          by_contra fun h ↦ hWT (tsum_eq_zero_iff.mpr (by push Not at h; exact h))
        have hx_supp :=
          (p.fiberCond π z hz).mem_support_iff x |>.mpr (left_ne_zero_of_mul hx_prod)
        rw [PMF.support_fiberCond] at hx_supp
        obtain ⟨S, hS_ne, rfl⟩ := exists_preimage_map_ne_zero (right_ne_zero_of_mul hx_prod)
        exact Finset.mem_image.mpr
          ⟨x, hW_faith x S ((p.mem_support_iff x).mp hx_supp.2) hS_ne, hx_supp.1⟩
      have hjoint : channelJointPMF (p.map π) W₀' =
          (channelJointPMF p W_mid).map (Prod.map π id) := by
        ext ⟨z, T⟩; rw [channelJointPMF_apply]
        by_cases hz : p.map π z = 0
        · rw [hz, zero_mul]; symm; rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun ⟨x, T'⟩ _ ↦ ?_
          split_ifs with heq
          · simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at heq
            have hpx0 : p x = 0 := by_contra fun hpx ↦
              ((p.map π).mem_support_iff z).mp
                ((PMF.mem_support_map_iff π p z).mpr ⟨x, (p.mem_support_iff x).mp hpx, heq.1.symm⟩)
                hz
            simp [channelJointPMF_apply, hpx0]
          · rfl
        · dsimp only [W₀']; split_ifs with hne
          · rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
            conv_rhs =>
              rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
              simp only [Prod.map_apply, id_eq]
            have hmul : ∑ x : X, p.map π z * (p.fiberCond π z hz x * W_mid x T) =
                ∑ x : X, (π ⁻¹' {z}).indicator p x * W_mid x T :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [PMF.fiberCond_apply,
                  show p.map π z * ((π ⁻¹' {z}).indicator p x * (p.map π z)⁻¹ * W_mid x T) =
                    (p.map π z * (p.map π z)⁻¹) * ((π ⁻¹' {z}).indicator p x * W_mid x T) by ring,
                  ENNReal.mul_inv_cancel hz ((p.map π).apply_ne_top z), one_mul]
            rw [hmul]; symm
            trans (∑ x : X, if z = π x then p x * W_mid x T else 0)
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases hzx : z = π x
              · subst hzx
                rw [Finset.sum_eq_single T (fun T' _ hne ↦ by simp [hne.symm]) (by simp)]
                simp [channelJointPMF_apply]
              · simp [hzx]
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases hzx : z = π x <;> simp [Set.mem_preimage, hzx, eq_comm]
          · exact False.elim (hne hz)
      let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤
      let _ : MeasurableSpace ↥(indepFinsets H₀) := ⊤
      have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
      have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
      have _ : MeasurableSingletonClass ↥(indepFinsets H₀) := ⟨fun _ ↦ trivial⟩
      have hdpi := mutualInfo_map_prodMap_le (channelJointPMF p W_mid).toMeasure
        (Measurable.of_discrete (f := π)) measurable_id
      rw [← (show (channelJointPMF (p.map π) W₀').toMeasure =
        (channelJointPMF p W_mid).toMeasure.map (Prod.map π id) by
        rw [hjoint]; exact (PMF.toMeasure_map _ _ Measurable.of_discrete).symm)] at hdpi
      have hmi1 : channelMutualInfo (p.map π) W₀' ≤ channelMutualInfo p W_mid := by
        rw [← toReal_mutualInfo_channelJointPMF (p.map π) W₀',
          ← toReal_mutualInfo_channelJointPMF p W_mid]
        exact div_le_div_of_nonneg_right
          (ENNReal.toReal_mono (mutualInfo_ne_top_of_fintype _) hdpi) log_two_pos.le
      exact (hypergraphEntropy_le_of_faithful hW₀'_faith).trans
        ((ENNReal.ofReal_le_ofReal (hmi1.trans (channelMutualInfo_map_le p W g))).trans_eq hW_eq)
    exact le_antisymm hupper hlower
  · have htop₀ : hypergraphEntropy H₀ (p.map π) = ⊤ := by_contra fun hne ↦
      hfeas ((hypergraphEntropy_lt_top_iff H₀ (p.map π)).mp (lt_top_iff_ne_top.mpr hne))
    have htopX : hypergraphEntropy (Hypergraph.pullbackHypergraph π H₀) p = ⊤ := by_contra fun hne ↦
      hfeas (hfeas_iff.mp ((hypergraphEntropy_lt_top_iff _ p).mp (lt_top_iff_ne_top.mpr hne)))
    rw [htop₀, htopX]

/-- **Support-core invariance**:
`hypergraphEntropy H p =
  hypergraphEntropy (Hypergraph.restrictHypergraph H p.support) p.restrictSupport`. -/
theorem hypergraphEntropy_restrictSupport {X : Type*} [Fintype X] (H : Hypergraph X)
    (p : PMF X) [Fintype p.support] :
    hypergraphEntropy H p =
      hypergraphEntropy (Hypergraph.restrictHypergraph H p.support) p.restrictSupport := by
  classical
  let C : Finset X := p.support.toFinset
  let H' : Hypergraph X := ⟨Set.univ, {e ∈ E(H) | e ⊆ (C : Set X)}, fun _ _ ↦ Set.subset_univ _⟩
  have hC_ne : ∑ x ∈ C, p x ≠ 0 := fun h0 ↦
    let ⟨x₀, hx₀⟩ := p.support_nonempty
    ((p.mem_support_iff x₀).mp hx₀) ((Finset.sum_eq_zero_iff.mp h0) x₀ (Set.mem_toFinset.mpr hx₀))
  have hsum1 : ∑ x ∈ C, p x = 1 :=
    (Finset.sum_subset (Finset.subset_univ C) fun x _ hxC ↦
      by_contra fun hpx ↦ hxC (Set.mem_toFinset.mpr ((p.mem_support_iff x).mpr hpx))).trans
      ((tsum_fintype _).symm.trans p.tsum_coe)
  have hC_mass : ∑ x ∈ C, (p x).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, hsum1, ENNReal.toReal_one]
  have hH_eq_H' : hypergraphEntropy H p = hypergraphEntropy H' p := by
    refine le_antisymm ?_ (hypergraphEntropy_mono (fun _ he ↦ by dsimp [H'] at he; exact he.1) p)
    by_cases hemp_indep : (indepFinsets H).Nonempty
    · obtain ⟨T₀, hT₀⟩ := hemp_indep; refine le_hypergraphEntropy fun W' hW' ↦ ?_
      let g : ↥(indepFinsets H') → ↥(indepFinsets H) := fun S ↦
        if hne : (S.val ∩ C).Nonempty then
          ⟨S.val ∩ C, mem_indepFinsets_iff.mpr ⟨hne, fun e he hes ↦
            (mem_indepFinsets_iff.mp S.property).2 e
              ⟨he, hes.trans (by simp [Finset.coe_inter])⟩
              (hes.trans (by simp [Finset.coe_inter]))⟩⟩
        else ⟨T₀, hT₀⟩
      have hW_faith : IsHypergraphFaithful H p (fun x ↦ (W' x).map g) := fun x T hpx hWT ↦ by
        obtain ⟨S, hS_ne, rfl⟩ := exists_preimage_map_ne_zero hWT
        have hxS := hW' x S hpx hS_ne
        have hxC : x ∈ C := Set.mem_toFinset.mpr ((p.mem_support_iff x).mpr hpx)
        have hne : (S.val ∩ C).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxS, hxC⟩⟩
        dsimp only [g]; split_ifs; exact Finset.mem_inter.mpr ⟨hxS, hxC⟩
      exact (hypergraphEntropy_le_of_faithful hW_faith).trans
        (ENNReal.ofReal_le_ofReal (channelMutualInfo_map_le p W' g))
    · have hnonempty_of (h1 : ∅ ∉ E(H)) (h2 : ∀ x, p x ≠ 0 → ({x} : Set X) ∉ E(H)) : False := by
        obtain ⟨W, _, _⟩ := hypergraphEntropy_attained H p h1 h2
        obtain ⟨x₀, _⟩ := p.support_nonempty; obtain ⟨S, _⟩ := (W x₀).support_nonempty
        exact hemp_indep ⟨S.val, S.property⟩
      have htopH : hypergraphEntropy H p = ⊤ := by_contra fun hne ↦
        let ⟨h1, h2⟩ := (hypergraphEntropy_lt_top_iff H p).mp (lt_top_iff_ne_top.mpr hne)
        hnonempty_of h1 h2
      have htopH' : hypergraphEntropy H' p = ⊤ := by_contra fun hne ↦
        let ⟨hemp, hsing⟩ := (hypergraphEntropy_lt_top_iff H' p).mp (lt_top_iff_ne_top.mpr hne)
        hnonempty_of (fun h ↦ hemp ⟨h, Set.empty_subset _⟩) fun x hpx hsingH ↦
          hsing x hpx ⟨hsingH, Set.singleton_subset_iff.mpr
            (by simpa [C] using (p.mem_support_iff x).mpr hpx)⟩
      rw [htopH, htopH']
  rw [hH_eq_H', hypergraphEntropy_eq_mul_condFinsetPMF H' p C (fun _ he ↦ he.2) hC_ne, hC_mass,
    ENNReal.ofReal_one, one_mul]
  let e : ↥C → p.support := fun a ↦ ⟨a.val, Set.mem_toFinset.mp a.property⟩
  have hH_pull : Hypergraph.restrictHypergraph H' (C : Set X) =
      Hypergraph.pullbackHypergraph e (Hypergraph.restrictHypergraph H p.support) := by
    ext x
    · simp
    · simp only [Hypergraph.mem_restrictHypergraph_edgeSet_iff,
        Hypergraph.mem_pullbackHypergraph_edgeSet_iff, Set.image_image, H', Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ⟨a, _, hz⟩ ↦ hz ▸ a.property⟩⟩
  have hp_map : (condFinsetPMF p C hC_ne).map e = p.restrictSupport := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ⟨b.val, Set.mem_toFinset.mpr b.property⟩]
    · simp [e, condFinsetPMF_apply, hsum1]
    · intro a _ hne; split_ifs with heq
      · exact False.elim (hne (Subtype.ext (congrArg Subtype.val heq).symm))
      · rfl
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  rw [hH_pull, hypergraphEntropy_pullbackHypergraph, hp_map]

end CoreFactorization
end InformationTheory
end
