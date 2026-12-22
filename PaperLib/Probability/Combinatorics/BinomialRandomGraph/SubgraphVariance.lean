module

public import PaperLib.Combinatorics.SimpleGraph.Density
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Combinatorics.SetBernoulli.RiordanWarnke
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.Moments.Variance

import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Ramsey
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Balanced Subgraphs, Copy-Count Variance, and Janson Lower Tails in `G(V, p)`

Balanced-graph threshold calculus (`SimpleGraph.IsDensityBalanced`), `subgraphPsi`/`subgraphPhi`,
JLR Lemma 3.5 copy-count variance bounds, Janson lower tails in `G(V, p)`, and `[Nontrivial]`
`Fin 3` and `Fin 6` witnesses.

## Main declarations

- `IsDensityBalanced`, `isDensityBalanced_iff_maximalDensity_eq`, `Iso.isDensityBalanced_iff`,
  `isDensityBalanced_top`, `subgraphPsi`, `subgraphPhi`, `subgraphPhi_le_subgraph`,
  `min_rpow_le_subgraphPhi_of_isDensityBalanced`, `integral_copyCount_binomialRandom`,
  `subgraphPsi_le_mul_integral_copyCount`, `copySubgraphs`, `subgraphEdgeFinset`,
  `subgraphVarianceConst`, `variance_copyCount_binomialRandom_le`,
  `variance_copyCount_binomialRandom_le_integral_sq`, `jansonDeltaBar_copySubgraphs_le`,
  `binomialRandom_real_copyCount_le_janson`, `isDensityBalanced_completeGraph_fin_three`,
  `subgraphPhi_completeGraph_fin_three`, `exists_nontrivial_subgraphVariance_fin_three_witness`.

## References

* Mindaugas Bloznelis, Joona Karjalainen, Lasse Leskelä, *Normal and stable approximation to
  subgraph counts in superpositions of Bernoulli random graphs*, arXiv:2107.02683 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### Private Helpers -/

private lemma ncard_edgeSet_subgraph_coe {W : Type*} {F : SimpleGraph W} (H : F.Subgraph) :
    H.coe.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Subgraph.image_coe_edgeSet_coe H,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private lemma iso_ncard_edgeSet_eq {W₁ W₂ : Type*}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (e : F₁ ≃g F₂) :
    F₁.edgeSet.ncard = F₂.edgeSet.ncard := by
  rw [← (by
    ext s; induction s using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, mem_edgeSet]
    refine ⟨fun ⟨t, ht, hmap⟩ ↦ ?_, fun h ↦ ⟨s(e.symm a, e.symm b),
      e.symm.map_rel_iff.mpr h, by simp⟩⟩
    induction t using Sym2.ind with | _ u v =>
    rcases (by simpa using hmap : (e u = a ∧ e v = b) ∨ (e u = b ∧ e v = a)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact e.map_rel_iff.mpr ht; exact (e.map_rel_iff.mpr ht).symm] :
    Sym2.map e '' F₁.edgeSet = F₂.edgeSet), Set.ncard_image_of_injective _ (Sym2.map.injective
      e.injective)]

private lemma two_le_ncard_verts_of_edgeSet_nonempty {W : Type*} [Finite W] {F : SimpleGraph W}
    {H : F.Subgraph} (hH : H.edgeSet.Nonempty) : 2 ≤ H.verts.ncard := by
  obtain ⟨e, he⟩ := hH; induction e using Sym2.ind with | _ u v =>
  have hadj : H.Adj u v := (Subgraph.mem_edgeSet (G' := H)).mp he
  exact (Set.ncard_pair hadj.ne).symm.trans_le (Set.ncard_le_ncard (Set.insert_subset_iff.mpr
    ⟨hadj.fst_mem, Set.singleton_subset_iff.mpr hadj.snd_mem⟩) (Set.toFinite _))

private lemma two_le_natCard_of_edgeSet_nonempty {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) : 2 ≤ Nat.card W := by
  simpa [Subgraph.verts_top, Set.ncard_univ] using two_le_ncard_verts_of_edgeSet_nonempty
    (H := (⊤ : F.Subgraph)) (by rwa [Subgraph.edgeSet_top])

private lemma ncard_verts_subgraph_le {W : Type*} [Finite W] {F : SimpleGraph W}
    (H : F.Subgraph) : H.verts.ncard ≤ Nat.card W := by
  rw [← Set.ncard_univ W]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

private lemma ncard_edgeSet_subgraph_le {W : Type*} [Finite W] {F : SimpleGraph W}
    (H : F.Subgraph) : H.edgeSet.ncard ≤ F.edgeSet.ncard :=
  Set.ncard_le_ncard (Subgraph.edgeSet_subset H) (Set.toFinite _)

private lemma ncard_edgeSet_top_eq {W : Type*} [Fintype W] :
    (⊤ : SimpleGraph W).edgeSet.ncard = (Fintype.card W).choose 2 := by
  classical rw [edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Sym2.card_diagSet_compl]

private lemma two_mul_choose_two_real (n : ℕ) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    have hc : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = ((k + 1) * k : ℕ) := by exact_mod_cast (by
      rw [Nat.choose_two_right]; simpa using Nat.mul_div_cancel'
        (Nat.even_mul_pred_self (k + 1)).two_dvd : 2 * (k + 1).choose 2 = (k + 1) * k)
    push_cast at hc ⊢; linarith

private lemma one_sub_pow_le_nat_mul_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k : ℕ, 1 - p ^ k ≤ (k : ℝ) * (1 - p)
  | 0 => by simp
  | k + 1 => (show 1 - p ^ (k + 1) = (1 - p ^ k) + p ^ k * (1 - p) by rw [pow_succ]; ring).trans_le
      ((add_le_add (one_sub_pow_le_nat_mul_one_sub hp0 hp1 k) (mul_le_mul_of_nonneg_right
        (pow_le_one₀ hp0 hp1) (sub_nonneg.mpr hp1))).trans_eq (by push_cast; ring))

/-! ### 1. Balanced Finite Simple Graphs -/

section BalancedGraphs

variable {W W₁ W₂ : Type*}

/-- A finite simple graph `F` is *density-balanced* if every nonempty-edge subgraph
`H : F.Subgraph` has edge-to-vertex density `|E(H)| / |V(H)|` at most `|E(F)| / |V(F)|`. -/
def IsDensityBalanced (F : SimpleGraph W) : Prop :=
  ∀ H : F.Subgraph, H.edgeSet.Nonempty →
    (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ≤ (F.edgeSet.ncard : ℝ) / (Nat.card W : ℝ)

/-- Definitional unfolding of `SimpleGraph.IsDensityBalanced`. -/
theorem isDensityBalanced_def (F : SimpleGraph W) :
    F.IsDensityBalanced = (∀ H : F.Subgraph, H.edgeSet.Nonempty →
      (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ≤ (F.edgeSet.ncard : ℝ) / (Nat.card W : ℝ)) := rfl

/-- Equivalence characterization of `SimpleGraph.IsDensityBalanced`. -/
@[simp]
theorem isDensityBalanced_iff (F : SimpleGraph W) :
    F.IsDensityBalanced ↔ ∀ H : F.Subgraph, H.edgeSet.Nonempty →
      (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ≤ (F.edgeSet.ncard : ℝ) / (Nat.card W : ℝ) :=
  Iff.rfl

/-- Any edgeless finite simple graph is vacuously density-balanced. -/
theorem isDensityBalanced_of_edgeSet_empty {F : SimpleGraph W} (hF : F.edgeSet = ∅) :
    F.IsDensityBalanced := fun H ⟨_, he⟩ ↦ False.elim (by simpa [hF] using H.edgeSet_subset he)

/-- A finite simple graph `F` with an edge is density-balanced iff
`F.maximalDensity = |E(F)| / |V(F)|`. -/
theorem isDensityBalanced_iff_maximalDensity_eq [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) :
    F.IsDensityBalanced ↔ F.maximalDensity = (F.edgeSet.ncard : ℝ) / (Nat.card W : ℝ) := by
  have hW2 := two_le_natCard_of_edgeSet_nonempty hF
  have htop_v : (⊤ : F.Subgraph).verts.Nonempty := by
    obtain ⟨w⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card W)).1; exact ⟨w, trivial⟩
  have htop_r : ((⊤ : F.Subgraph).coe.edgeSet.ncard : ℝ) / ((⊤ : F.Subgraph).verts.ncard : ℝ) =
      (F.edgeSet.ncard : ℝ) / (Nat.card W : ℝ) := by
    rw [ncard_edgeSet_subgraph_coe, Subgraph.edgeSet_top, Subgraph.verts_top, Set.ncard_univ]
  refine ⟨fun hbal ↦ le_antisymm ?_ (htop_r ▸ (maximalDensity_le_iff_forall_subgraph
    F.maximalDensity_nonneg).mp le_rfl ⊤ htop_v), fun heq H hHe ↦ ?_⟩
  · rw [maximalDensity_le_iff_forall_subgraph (by positivity)]; intro H _
    by_cases hHe : H.edgeSet.Nonempty
    · rw [ncard_edgeSet_subgraph_coe]; exact hbal H hHe
    · rw [ncard_edgeSet_subgraph_coe, Set.not_nonempty_iff_eq_empty.mp hHe,
        Set.ncard_empty, Nat.cast_zero, zero_div]; positivity
  · obtain ⟨e, he⟩ := hHe; induction e using Sym2.ind with | _ u v =>
    have hle := (maximalDensity_le_iff_forall_subgraph F.maximalDensity_nonneg).mp le_rfl H
      ⟨u, ((Subgraph.mem_edgeSet (G' := H)).mp he).fst_mem⟩
    rwa [ncard_edgeSet_subgraph_coe, heq] at hle

/-- If `F` is density-balanced, then
`F.maximalDensity = (F.edgeSet.ncard : ℝ) / (Nat.card W : ℝ)`. -/
theorem IsDensityBalanced.maximalDensity_eq [Finite W] {F : SimpleGraph W}
    (hbal : F.IsDensityBalanced) :
    F.maximalDensity = (F.edgeSet.ncard : ℝ) / (Nat.card W : ℝ) := by
  by_cases hF : F.edgeSet.Nonempty
  · exact (isDensityBalanced_iff_maximalDensity_eq hF).mp hbal
  · rw [Set.not_nonempty_iff_eq_empty, edgeSet_eq_empty] at hF; subst hF; simp

/-- Graph isomorphisms preserve `SimpleGraph.IsDensityBalanced`. -/
theorem Iso.isDensityBalanced_iff [Finite W₁] [Finite W₂] {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (e : F₁ ≃g F₂) : F₁.IsDensityBalanced ↔ F₂.IsDensityBalanced := by
  by_cases h1 : F₁.edgeSet.Nonempty
  · have h2 : F₂.edgeSet.Nonempty := by
      obtain ⟨s, hs⟩ := h1; induction s using Sym2.ind with | _ u v =>
      exact ⟨s(e u, e v), (mem_edgeSet _).mpr (e.map_rel_iff.mpr ((mem_edgeSet _).mp hs))⟩
    rw [isDensityBalanced_iff_maximalDensity_eq h1, isDensityBalanced_iff_maximalDensity_eq h2,
      e.maximalDensity_eq, iso_ncard_edgeSet_eq e, Nat.card_congr e.toEquiv]
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    have h2 : F₂.edgeSet = ∅ := by
      rw [← Set.ncard_eq_zero (Set.toFinite _), ← iso_ncard_edgeSet_eq e, h1, Set.ncard_empty]
    exact ⟨fun _ ↦ isDensityBalanced_of_edgeSet_empty h2,
      fun _ ↦ isDensityBalanced_of_edgeSet_empty h1⟩

/-- Every finite complete graph `⊤` is density-balanced. -/
theorem isDensityBalanced_top {W : Type*} [Finite W] : (⊤ : SimpleGraph W).IsDensityBalanced := by
  by_cases hne : (⊤ : SimpleGraph W).edgeSet.Nonempty
  · let _ : Fintype W := Fintype.ofFinite W
    have hW2 := by simpa [Nat.card_eq_fintype_card] using two_le_natCard_of_edgeSet_nonempty hne
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    rw [isDensityBalanced_iff_maximalDensity_eq hne, maximalDensity_top, Nat.card_eq_fintype_card,
      ncard_edgeSet_top_eq]
    have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
    have hch := two_mul_choose_two_real (Fintype.card W)
    rw [div_eq_div_iff (by norm_num) hWpos.ne']; linarith
  · exact isDensityBalanced_of_edgeSet_empty (Set.not_nonempty_iff_eq_empty.mp hne)

end BalancedGraphs

/-! ### 2. Subgraph Threshold Parameters `subgraphPsi` and `subgraphPhi` -/

section SubgraphThresholds

variable {W W₁ W₂ : Type*}

/-- The expected-copy scaling parameter $\Psi_F(n, p) = n^{|V(F)|} p^{|E(F)|}$. -/
noncomputable def subgraphPsi (F : SimpleGraph W) (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) ^ Nat.card W * p ^ F.edgeSet.ncard

/-- Definitional unfolding of `SimpleGraph.subgraphPsi`. -/
theorem subgraphPsi_def (F : SimpleGraph W) (n : ℕ) (p : ℝ) :
    subgraphPsi F n p = (n : ℝ) ^ Nat.card W * p ^ F.edgeSet.ncard := rfl

/-- Nonnegativity of `SimpleGraph.subgraphPsi` when `0 ≤ p`. -/
theorem subgraphPsi_nonneg (F : SimpleGraph W) (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ subgraphPsi F n p := mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg hp _)

/-- Strict positivity of `SimpleGraph.subgraphPsi` when `0 < n` and `0 < p`. -/
theorem subgraphPsi_pos (F : SimpleGraph W) {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : 0 < p) : 0 < subgraphPsi F n p := mul_pos (pow_pos (Nat.cast_pos.mpr hn) _) (pow_pos hp _)

/-- Graph isomorphisms preserve `SimpleGraph.subgraphPsi`. -/
theorem Iso.subgraphPsi_eq {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    (e : F₁ ≃g F₂) (n : ℕ) (p : ℝ) : subgraphPsi F₁ n p = subgraphPsi F₂ n p := by
  rw [subgraphPsi_def, subgraphPsi_def, Nat.card_congr e.toEquiv, iso_ncard_edgeSet_eq e]

/-- The JLR threshold parameter
$\Phi_F(n, p) = \min \{ n^{|V(H)|} p^{|E(H)|} : H \le F,\ E(H) \ne \emptyset \}$
(`0` when $E(F) = \emptyset$). -/
noncomputable def subgraphPhi [Finite W] (F : SimpleGraph W) (n : ℕ) (p : ℝ) : ℝ := by
  classical
  exact if h : F.edgeSet.Nonempty then
    (Set.toFinite {H : F.Subgraph | H.edgeSet.Nonempty}).toFinset.inf'
      (⟨⊤, (Set.Finite.mem_toFinset _).mpr (by simpa [Subgraph.edgeSet_top] using h)⟩ :
        Finset.Nonempty _) (fun H ↦ (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard)
  else 0

/-- Definitional unfolding of `SimpleGraph.subgraphPhi`. -/
theorem subgraphPhi_def [Finite W] (F : SimpleGraph W) (n : ℕ) (p : ℝ) :
    subgraphPhi F n p = by
      classical
      exact if h : F.edgeSet.Nonempty then
        (Set.toFinite {H : F.Subgraph | H.edgeSet.Nonempty}).toFinset.inf'
          (⟨⊤, (Set.Finite.mem_toFinset _).mpr (by simpa [Subgraph.edgeSet_top] using h)⟩ :
            Finset.Nonempty _) (fun H ↦ (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard)
      else 0 := by classical rfl

/-- When `F` has no edges, `subgraphPhi F n p = 0`. -/
@[simp]
theorem subgraphPhi_eq_zero_of_edgeSet_empty [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet = ∅) (n : ℕ) (p : ℝ) : subgraphPhi F n p = 0 := by
  classical rw [subgraphPhi_def]; exact dite_eq_right (by simp [hF])

/-- When `p = 0`, `subgraphPhi F n 0 = 0`. -/
@[simp]
theorem subgraphPhi_zero_right [Finite W] (F : SimpleGraph W) (n : ℕ) : subgraphPhi F n 0 = 0 := by
  classical
  by_cases hF : F.edgeSet.Nonempty
  · rw [subgraphPhi_def, dite_eq_left hF]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun _ _ ↦ by positivity)
    refine (Finset.inf'_le _ ((Set.Finite.mem_toFinset _).mpr
      (by change (⊤ : F.Subgraph).edgeSet.Nonempty; rwa [Subgraph.edgeSet_top]))).trans_eq ?_
    rw [Subgraph.edgeSet_top, zero_pow ((Set.ncard_pos (Set.toFinite F.edgeSet)).mpr hF).ne',
      mul_zero]
  · exact subgraphPhi_eq_zero_of_edgeSet_empty (Set.not_nonempty_iff_eq_empty.mp hF) n 0

/-- Nonnegativity of `SimpleGraph.subgraphPhi` when `0 ≤ p`. -/
theorem subgraphPhi_nonneg [Finite W] (F : SimpleGraph W) (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ subgraphPhi F n p := by
  classical
  rw [subgraphPhi_def]; split_ifs
  · exact Finset.le_inf' _ _ fun _ _ ↦ by positivity
  · exact le_rfl

/-- Every nonempty-edge subgraph `H` of `F` satisfies `subgraphPhi F n p ≤ n^|V(H)| p^|E(H)|`. -/
theorem subgraphPhi_le_subgraph [Finite W] {F : SimpleGraph W} {H : F.Subgraph}
    (hH : H.edgeSet.Nonempty) (n : ℕ) (p : ℝ) :
    subgraphPhi F n p ≤ (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard := by
  classical
  have hF : F.edgeSet.Nonempty := by obtain ⟨e, he⟩ := hH; exact ⟨e, H.edgeSet_subset he⟩
  rw [subgraphPhi_def, dite_eq_left hF]
  have hmem : H ∈ (Set.toFinite {K : F.Subgraph | K.edgeSet.Nonempty}).toFinset :=
    (Set.Finite.mem_toFinset _).mpr hH
  exact Finset.inf'_le (fun K : F.Subgraph ↦ (n : ℝ) ^ K.verts.ncard * p ^ K.edgeSet.ncard) hmem

/-- When `F.edgeSet.Nonempty`, `subgraphPhi F n p` is attained by some nonempty-edge subgraph. -/
theorem exists_subgraph_eq_subgraphPhi [Finite W] {F : SimpleGraph W} (hF : F.edgeSet.Nonempty)
    (n : ℕ) (p : ℝ) :
    ∃ H : F.Subgraph, H.edgeSet.Nonempty ∧
      subgraphPhi F n p = (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard := by
  classical
  rw [subgraphPhi_def, dite_eq_left hF]
  have hmem : (⊤ : F.Subgraph) ∈ (Set.toFinite {H : F.Subgraph | H.edgeSet.Nonempty}).toFinset :=
    (Set.Finite.mem_toFinset _).mpr
      (by change (⊤ : F.Subgraph).edgeSet.Nonempty; rwa [Subgraph.edgeSet_top])
  obtain ⟨H, hH, hHeq⟩ := Finset.exists_mem_eq_inf' ⟨⊤, hmem⟩
    (fun K : F.Subgraph ↦ (n : ℝ) ^ K.verts.ncard * p ^ K.edgeSet.ncard)
  exact ⟨H, (Set.Finite.mem_toFinset _).mp hH, hHeq⟩

/-- Strict positivity of `SimpleGraph.subgraphPhi` when `F.edgeSet.Nonempty`, `0 < n`, `0 < p`. -/
theorem subgraphPhi_pos [Finite W] {F : SimpleGraph W} (hF : F.edgeSet.Nonempty) {n : ℕ}
    (hn : 0 < n) {p : ℝ} (hp : 0 < p) : 0 < subgraphPhi F n p := by
  obtain ⟨H, _, hHeq⟩ := exists_subgraph_eq_subgraphPhi hF n p
  rw [hHeq]; exact mul_pos (pow_pos (Nat.cast_pos.mpr hn) _) (pow_pos hp _)

/-- Lower-bound characterization of `SimpleGraph.subgraphPhi` when `F.edgeSet.Nonempty`. -/
theorem le_subgraphPhi_iff [Finite W] {F : SimpleGraph W} (hF : F.edgeSet.Nonempty) (n : ℕ)
    (p r : ℝ) :
    r ≤ subgraphPhi F n p ↔
      ∀ H : F.Subgraph, H.edgeSet.Nonempty → r ≤ (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard := by
  refine ⟨fun h H hH ↦ h.trans (subgraphPhi_le_subgraph hH n p), fun h ↦ ?_⟩
  obtain ⟨H, hH, hHeq⟩ := exists_subgraph_eq_subgraphPhi hF n p; rw [hHeq]; exact h H hH

/-- When `F.edgeSet.Nonempty`, `subgraphPhi F n p ≤ subgraphPsi F n p`. -/
theorem subgraphPhi_le_psi [Finite W] {F : SimpleGraph W} (hF : F.edgeSet.Nonempty) (n : ℕ)
    (p : ℝ) : subgraphPhi F n p ≤ subgraphPsi F n p := by
  simpa [subgraphPsi_def, Subgraph.verts_top, Set.ncard_univ, Subgraph.edgeSet_top] using
    subgraphPhi_le_subgraph (H := (⊤ : F.Subgraph)) (by simpa [Subgraph.edgeSet_top] using hF) n p

private noncomputable def mapSubgraphIso {W₁ W₂ : Type*} {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (e : F₁ ≃g F₂) (H : F₁.Subgraph) : F₂.Subgraph :=
  ⟨e '' H.verts, fun x y ↦ H.Adj (e.symm x) (e.symm y),
    fun h ↦ by simpa using e.map_rel_iff.mpr (H.adj_sub h),
    fun h ↦ ⟨e.symm _, H.edge_vert h, by simp⟩, ⟨fun _ _ h ↦ H.adj_symm h⟩⟩

private lemma mapSubgraphIso_edgeSet {W₁ W₂ : Type*} {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    (e : F₁ ≃g F₂) (H : F₁.Subgraph) : (mapSubgraphIso e H).edgeSet = Sym2.map e '' H.edgeSet := by
  ext s; induction s using Sym2.ind with | _ a b =>
  simp only [Subgraph.mem_edgeSet, mapSubgraphIso, Set.mem_image]
  refine ⟨fun h ↦ ⟨s(e.symm a, e.symm b), h, by simp⟩, fun ⟨t, ht, hmap⟩ ↦ ?_⟩
  induction t using Sym2.ind with | _ u v =>
  rcases (by simpa using hmap : (e u = a ∧ e v = b) ∨ (e u = b ∧ e v = a)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [simpa using ht; simpa using H.adj_symm ht]

private lemma iso_subgraphPhi_le [Finite W₁] [Finite W₂] {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (e : F₁ ≃g F₂) (h2 : F₂.edgeSet.Nonempty) (n : ℕ) (p : ℝ) :
    subgraphPhi F₁ n p ≤ subgraphPhi F₂ n p := by
  rw [le_subgraphPhi_iff h2]; intro K hK; let H := mapSubgraphIso e.symm K
  rw [← Set.ncard_image_of_injective K.verts e.symm.injective,
    ← Set.ncard_image_of_injective K.edgeSet (Sym2.map.injective e.symm.injective),
    ← mapSubgraphIso_edgeSet e.symm K]
  exact subgraphPhi_le_subgraph (H := H) (by rw [mapSubgraphIso_edgeSet]; exact hK.image _) n p

/-- Graph isomorphisms preserve `SimpleGraph.subgraphPhi`. -/
theorem Iso.subgraphPhi_eq [Finite W₁] [Finite W₂] {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    (e : F₁ ≃g F₂) (n : ℕ) (p : ℝ) : subgraphPhi F₁ n p = subgraphPhi F₂ n p := by
  by_cases h1 : F₁.edgeSet.Nonempty
  · have h2 : F₂.edgeSet.Nonempty := by
      obtain ⟨s, hs⟩ := h1; induction s using Sym2.ind with | _ u v =>
      exact ⟨s(e u, e v), (mem_edgeSet _).mpr (e.map_rel_iff.mpr ((mem_edgeSet _).mp hs))⟩
    exact le_antisymm (iso_subgraphPhi_le e h2 n p) (iso_subgraphPhi_le e.symm h1 n p)
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    have h2 : F₂.edgeSet = ∅ := by
      rw [← Set.ncard_eq_zero (Set.toFinite _), ← iso_ncard_edgeSet_eq e, h1, Set.ncard_empty]
    rw [subgraphPhi_eq_zero_of_edgeSet_empty h1, subgraphPhi_eq_zero_of_edgeSet_empty h2]

/-- **Balanced lower bound on $\Phi_F(n, p)$**: whenever `F` is balanced with `F.edgeSet.Nonempty`
and `0 ≤ p ≤ 1`, $\min(\Psi_F(n, p)^{2 / |V(F)|}, \Psi_F(n, p)) \le \Phi_F(n, p)$. -/
theorem min_rpow_le_subgraphPhi_of_isDensityBalanced [Finite W] {F : SimpleGraph W}
    (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty) (n : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min ((subgraphPsi F n p) ^ ((2 : ℝ) / (Nat.card W : ℝ))) (subgraphPsi F n p) ≤
      subgraphPhi F n p := by
  have hW2 := two_le_natCard_of_edgeSet_nonempty hF
  have hW_ne : (Nat.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heF_pos : 0 < F.edgeSet.ncard := (Set.ncard_pos (Set.toFinite F.edgeSet)).mpr hF
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [show subgraphPsi F n 0 = 0 by simp [subgraphPsi_def, heF_pos.ne'],
      Real.zero_rpow (div_ne_zero two_ne_zero hW_ne), min_self]; exact subgraphPhi_nonneg F n le_rfl
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [show subgraphPsi F 0 p = 0 by simp [subgraphPsi_def, (show Nat.card W ≠ 0 by omega)],
        Real.zero_rpow (div_ne_zero two_ne_zero hW_ne), min_self]; exact subgraphPhi_nonneg F 0 hp0
    · rw [le_subgraphPhi_iff hF]; intro H hH
      set Ψ := subgraphPsi F n p; set θ : ℝ := (H.verts.ncard : ℝ) / (Nat.card W : ℝ)
      have hvH2 := two_le_ncard_verts_of_edgeSet_nonempty hH
      have hvH_le := ncard_verts_subgraph_le H
      have hW_pos : (0 : ℝ) < (Nat.card W : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card W)
      have hvH_pos : (0 : ℝ) < (H.verts.ncard : ℝ) := by
        exact_mod_cast (by omega : 0 < H.verts.ncard)
      have hmin_le : min (Ψ ^ ((2 : ℝ) / (Nat.card W : ℝ))) Ψ ≤ Ψ ^ θ := by
        by_cases hΨ1 : Ψ ≤ 1
        · exact ((min_le_right _ _).trans_eq (Real.rpow_one Ψ).symm).trans
            (Real.rpow_le_rpow_of_exponent_ge (subgraphPsi_pos F hn_pos hp_pos) hΨ1
              ((div_le_one hW_pos).mpr (by exact_mod_cast hvH_le)))
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le (not_le.mp hΨ1).le
            (div_le_div_of_nonneg_right (by exact_mod_cast hvH2) hW_pos.le))
      have hΨθ_eq : Ψ ^ θ = (n : ℝ) ^ H.verts.ncard * p ^ ((F.edgeSet.ncard : ℝ) * θ) := by
        dsimp only [Ψ, subgraphPsi]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n : ℝ),
          ← Real.rpow_natCast p, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_mul hp0,
          show (Nat.card W : ℝ) * θ = (H.verts.ncard : ℝ) by dsimp [θ]; field_simp [hW_ne],
          Real.rpow_natCast]
      have hexp_le : (H.edgeSet.ncard : ℝ) ≤ (F.edgeSet.ncard : ℝ) * θ := by
        have hdiv := hbal H hH; rw [div_le_div_iff₀ hvH_pos hW_pos] at hdiv
        exact (show (H.edgeSet.ncard : ℝ) = ((H.edgeSet.ncard : ℝ) * (Nat.card W : ℝ)) /
          (Nat.card W : ℝ) by field_simp [hW_ne]).trans_le ((div_le_div_of_nonneg_right hdiv
            hW_pos.le).trans_eq (by dsimp [θ]; ring))
      exact hmin_le.trans (hΨθ_eq ▸ mul_le_mul_of_nonneg_left (by
        rw [← Real.rpow_natCast p H.edgeSet.ncard]
        exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp1 hexp_le)
        (pow_nonneg (Nat.cast_nonneg n) _))

end SubgraphThresholds

/-! ### 3. Copy-Count Expectation, JLR Lemma 3.5 Variance Bound, and Janson Lower Tail -/

section SubgraphVarianceAndJanson

private lemma pow_le_pow_mul_descFactorial (n v : ℕ) :
    ∀ k : ℕ, k ≤ v → v ≤ n → n ^ k ≤ v ^ k * n.descFactorial k
  | 0, _, _ => by simp
  | k + 1, hk, hvn => by
    have ih := pow_le_pow_mul_descFactorial n v k (by omega) hvn
    have hfac : n ≤ v * (n - k) := by zify [(by omega : k ≤ n)]; nlinarith
    exact (Nat.mul_le_mul hfac ih).trans_eq' (by rw [pow_succ']) |>.trans_eq
      (by rw [Nat.descFactorial_succ, pow_succ']; ring)

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} :
    ∀ k : ℕ, (∀ i < k, 0 ≤ a i) → (∀ i < k, a i ≤ 1) →
      1 - ∑ i ∈ Finset.range k, a i ≤ ∏ i ∈ Finset.range k, (1 - a i)
  | 0, _, _ => by simp
  | k + 1, ha0, ha1 => by
    have ih := one_sub_sum_le_prod_one_sub k (fun i hi ↦ ha0 i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ ha1 i (Nat.lt_succ_of_lt hi))
    have hS0 : 0 ≤ ∑ i ∈ Finset.range k, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have hk0 := ha0 k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    exact (show 1 - ((∑ i ∈ Finset.range k, a i) + a k) ≤
      (1 - ∑ i ∈ Finset.range k, a i) * (1 - a k) by nlinarith).trans
        (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (ha1 k (Nat.lt_succ_self k))))

private lemma cast_descFactorial_eq_prod (m : ℕ) :
    ∀ k : ℕ, k ≤ m → (m.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ))
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul,
      Nat.cast_sub (by omega : k ≤ m), cast_descFactorial_eq_prod m k (by omega), mul_comm]

private lemma one_sub_descFactorial_div_le {n v : ℕ} (hv : 2 * v ≤ n) :
    1 - (((n - v).descFactorial v : ℝ) / (n.descFactorial v : ℝ)) ≤
      (v : ℝ) ^ 2 / ((n : ℝ) - (v : ℝ)) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv_pos
  · simp
  · have hvn : v ≤ n := by omega
    have hnv_r : (0 : ℝ) < (n : ℝ) - (v : ℝ) := sub_pos.mpr (by exact_mod_cast (by omega : v < n))
    let a : ℕ → ℝ := fun i ↦ (v : ℝ) / ((n : ℝ) - (i : ℝ))
    have hdiv_eq : ((n - v).descFactorial v : ℝ) / (n.descFactorial v : ℝ) =
        ∏ i ∈ Finset.range v, (1 - a i) := by
      rw [cast_descFactorial_eq_prod (n - v) v (by omega), Nat.cast_sub hvn,
        cast_descFactorial_eq_prod n v hvn, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiv := Finset.mem_range.mp hi
      have hni : (0 : ℝ) < (n : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast (by omega : i < n))
      dsimp only [a]; field_simp [hni.ne']; ring
    have hsum_le : ∑ i ∈ Finset.range v, a i ≤ (v : ℝ) ^ 2 / ((n : ℝ) - (v : ℝ)) := by
      have hs : ∑ i ∈ Finset.range v, a i ≤ ∑ _i ∈ Finset.range v, (v : ℝ) / ((n : ℝ) - (v : ℝ)) :=
        Finset.sum_le_sum fun i hi ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg v) hnv_r
          (by linarith [(by exact_mod_cast (Finset.mem_range.mp hi).le : (i : ℝ) ≤ (v : ℝ))])
      refine hs.trans_eq ?_; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hprod_le := one_sub_sum_le_prod_one_sub (a := a) v
      (fun i hi ↦ div_nonneg (Nat.cast_nonneg v)
        (sub_nonneg.mpr (by exact_mod_cast (by omega : i ≤ n))))
      (fun i hi ↦ (div_le_one (sub_pos.mpr (by exact_mod_cast (by omega : i < n)))).mpr
        (by linarith [(by exact_mod_cast (by omega : v + i ≤ n) : (v : ℝ) + (i : ℝ) ≤ (n : ℝ))]))
    rw [← hdiv_eq] at hprod_le; linarith

/-- Every finite simple graph `F` has at least one automorphism (`0 < Nat.card (F ≃g F)`). -/
theorem card_aut_pos {W : Type*} [Finite W] (F : SimpleGraph W) : 0 < Nat.card (F ≃g F) :=
  natCard_iso_self_pos F

/-- On a finite vertex type `W`, `(⊤ : SimpleGraph W).copyCount F * Nat.card (F ≃g F) = |W|!`. -/
theorem copyCount_top_mul_card_aut {W : Type*} [Fintype W] (F : SimpleGraph W) :
    (⊤ : SimpleGraph W).copyCount F * Nat.card (F ≃g F) = (Nat.card W).factorial := by
  rw [copyCount_mul_card_aut_eq_card_copy, show Nat.card (Copy F (⊤ : SimpleGraph W)) =
      Nat.card {φ : F →g (⊤ : SimpleGraph W) // Function.Injective φ} from Nat.card_congr
      ⟨fun c ↦ ⟨c.toHom, c.injective'⟩, fun φ ↦ ⟨φ.val, φ.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    card_injective_hom_top, Nat.descFactorial_self]

/-- **Exact expected unlabeled copy count** in `G(V, p)`:
$\mathbb{E}_{V, p}[X_F] = \frac{(|V|)_{|V(F)|}}{|\mathrm{Aut}(F)|}\,p^{|E(F)|}$. -/
theorem integral_copyCount_binomialRandom {V W : Type*} [Fintype V] [Finite W]
    (p : unitInterval) (F : SimpleGraph W) :
    ∫ G, (G.copyCount F : ℝ) ∂G(V, p) =
      ((Fintype.card V).descFactorial (Nat.card W) : ℝ) / (Nat.card (F ≃g F) : ℝ) *
        (p : ℝ) ^ F.edgeSet.ncard := by
  cases nonempty_fintype W
  have haut_pos : (0 : ℝ) < (Nat.card (F ≃g F) : ℝ) := Nat.cast_pos.mpr (natCard_iso_self_pos F)
  have hhm : (∫ G, (G.copyCount F : ℝ) ∂G(V, p)) * (Nat.card (F ≃g F) : ℝ) =
      ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ F.edgeSet.ncard := by
    rw [← integral_mul_const, show (fun G : SimpleGraph V ↦ (G.copyCount F : ℝ) *
        (Nat.card (F ≃g F) : ℝ)) = fun G ↦ (G.labelledCopyCount F : ℝ) from
      funext fun G ↦ by exact_mod_cast G.copyCount_mul_card_aut F,
      integral_labelledCopyCount_binomialRandom]
  rw [Nat.card_eq_fintype_card, div_mul_eq_mul_div, eq_div_iff haut_pos.ne', hhm]

/-- Strict positivity of `∫ G, G.copyCount F ∂G(V, p)` when `0 < p` and `|W| ≤ |V|`. -/
theorem integral_copyCount_binomialRandom_pos {V W : Type*} [Fintype V] [Finite W]
    {p : unitInterval} (hp : 0 < (p : ℝ)) (F : SimpleGraph W)
    (hWV : Nat.card W ≤ Fintype.card V) : 0 < ∫ G, (G.copyCount F : ℝ) ∂G(V, p) := by
  rw [integral_copyCount_binomialRandom]
  exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hWV))
    (Nat.cast_pos.mpr (natCard_iso_self_pos F))) (pow_pos hp _)

/-- **Comparison between $\Psi_F(|V|, p)$ and $\mathbb{E}_{V, p}[X_F]$**: whenever
`|V(F)| ≤ |V|`, $\Psi_F(|V|, p) \le |V(F)|^{|V(F)|} |\mathrm{Aut}(F)|\,\mathbb{E}[X_F]$. -/
theorem subgraphPsi_le_mul_integral_copyCount {V W : Type*} [Fintype V] [Finite W]
    (p : unitInterval) (F : SimpleGraph W) (hWV : Nat.card W ≤ Fintype.card V) :
    subgraphPsi F (Fintype.card V) (p : ℝ) ≤
      ((Nat.card W : ℝ) ^ Nat.card W * (Nat.card (F ≃g F) : ℝ)) *
        ∫ G, (G.copyCount F : ℝ) ∂G(V, p) := by
  rw [subgraphPsi_def, integral_copyCount_binomialRandom]
  have haut_ne : (Nat.card (F ≃g F) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (natCard_iso_self_pos F)).ne'
  have hreal : ((Fintype.card V : ℝ) ^ Nat.card W) ≤
      (Nat.card W : ℝ) ^ Nat.card W * ((Fintype.card V).descFactorial (Nat.card W) : ℝ) := by
    exact_mod_cast pow_le_pow_mul_descFactorial _ _ _ le_rfl hWV
  exact (mul_le_mul_of_nonneg_right hreal (pow_nonneg p.property.1 _)).trans_eq
      (by field_simp [haut_ne])

/-- The finset of all subgraphs `F'` of `⊤ : SimpleGraph V` isomorphic to `F`. -/
noncomputable def copySubgraphs (V : Type*) [Fintype V] {W : Type*} (F : SimpleGraph W) :
    Finset ((⊤ : SimpleGraph V).Subgraph) := by
  classical exact Finset.univ.filter fun F' : (⊤ : SimpleGraph V).Subgraph ↦ Nonempty (F ≃g F'.coe)

/-- Definitional unfolding of `SimpleGraph.copySubgraphs`. -/
theorem copySubgraphs_def (V : Type*) [Fintype V] {W : Type*} (F : SimpleGraph W) :
    copySubgraphs V F = by classical exact Finset.univ.filter fun
      F' : (⊤ : SimpleGraph V).Subgraph ↦ Nonempty (F ≃g F'.coe) := by classical rfl

/-- Membership characterization for `SimpleGraph.copySubgraphs`. -/
@[simp]
theorem mem_copySubgraphs {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} : F' ∈ copySubgraphs V F ↔ Nonempty (F ≃g F'.coe) := by
  classical simp [copySubgraphs_def]

/-- The edge finset of a subgraph `F'` of `⊤ : SimpleGraph V`. -/
noncomputable def subgraphEdgeFinset {V : Type*} [Finite V]
    (F' : (⊤ : SimpleGraph V).Subgraph) : Finset (Sym2 V) := F'.edgeSet.toFinite.toFinset

/-- Definitional unfolding of `SimpleGraph.subgraphEdgeFinset`. -/
theorem subgraphEdgeFinset_def {V : Type*} [Finite V] (F' : (⊤ : SimpleGraph V).Subgraph) :
    subgraphEdgeFinset F' = F'.edgeSet.toFinite.toFinset := rfl

/-- Coercion of `subgraphEdgeFinset F'` to `Set (Sym2 V)` is `F'.edgeSet`. -/
@[simp]
theorem coe_subgraphEdgeFinset {V : Type*} [Finite V] (F' : (⊤ : SimpleGraph V).Subgraph) :
    (subgraphEdgeFinset F' : Set (Sym2 V)) = F'.edgeSet := Set.Finite.coe_toFinset _

/-- Membership characterization for `SimpleGraph.subgraphEdgeFinset`. -/
@[simp]
theorem mem_subgraphEdgeFinset {V : Type*} [Finite V] {F' : (⊤ : SimpleGraph V).Subgraph}
    {e : Sym2 V} : e ∈ subgraphEdgeFinset F' ↔ e ∈ F'.edgeSet := Set.Finite.mem_toFinset _

private lemma subgraphEdgeFinset_subset_compl_diagSet {V : Type*} [Finite V]
    (F' : (⊤ : SimpleGraph V).Subgraph) :
    (subgraphEdgeFinset F' : Set (Sym2 V)) ⊆ (Sym2.diagSetᶜ : Set (Sym2 V)) := by
  rw [coe_subgraphEdgeFinset, ← edgeSet_top]; exact Subgraph.edgeSet_subset F'

private lemma card_subgraphEdgeFinset_of_mem {V W : Type*} [Fintype V]
    {F : SimpleGraph W} {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) :
    #(subgraphEdgeFinset F') = F.edgeSet.ncard := by
  obtain ⟨e⟩ := mem_copySubgraphs.mp hF'
  rw [← Set.ncard_coe_finset, coe_subgraphEdgeFinset, ← ncard_edgeSet_subgraph_coe F',
    iso_ncard_edgeSet_eq e]

private def toTopSubgraph {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph) :
    (⊤ : SimpleGraph V).Subgraph :=
  ⟨G'.verts, G'.Adj, fun h ↦ (G'.adj_sub h).ne, G'.edge_vert, G'.symm⟩

private lemma toTopSubgraph_injective {V : Type*} {G : SimpleGraph V} :
    Function.Injective (toTopSubgraph (G := G)) := fun _ _ h ↦
  Subgraph.ext (congrArg (fun K : (⊤ : SimpleGraph V).Subgraph ↦ K.verts) h)
    (congrArg (fun K : (⊤ : SimpleGraph V).Subgraph ↦ K.Adj) h)

/-- Expressing `G.copyCount F` as `jansonCount` over `copySubgraphs V F` and
`subgraphEdgeFinset` evaluated at `G.edgeSet`. -/
theorem copyCount_eq_jansonCount {V W : Type*} [Fintype V] (F : SimpleGraph W)
    (G : SimpleGraph V) :
    (G.copyCount F : ℝ) = jansonCount (copySubgraphs V F) subgraphEdgeFinset G.edgeSet := by
  classical
  have hcount : G.copyCount F = #((copySubgraphs V F).filter fun F' ↦
      (subgraphEdgeFinset F' : Set (Sym2 V)) ⊆ G.edgeSet) := by
    rw [copyCount, Fintype.card_subtype]
    refine Finset.card_bij (fun G' _ ↦ toTopSubgraph G') (fun G' hG' ↦ Finset.mem_filter.mpr
      ⟨mem_copySubgraphs.mpr (Finset.mem_filter.mp hG').2, by
        rw [coe_subgraphEdgeFinset]; exact fun _ he ↦ G'.edgeSet_subset he⟩)
      (fun _ _ _ _ h ↦ toTopSubgraph_injective h) (fun F' hF' ↦ ?_)
    have hsub : F'.edgeSet ⊆ G.edgeSet := by
      simpa [coe_subgraphEdgeFinset] using (Finset.mem_filter.mp hF').2
    refine ⟨⟨F'.verts, F'.Adj, fun h ↦ (mem_edgeSet _).mp (hsub ((Subgraph.mem_edgeSet
      (G' := F')).mpr h)), F'.edge_vert, F'.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_copySubgraphs.mp (Finset.mem_filter.mp hF').1⟩, Subgraph.ext rfl rfl⟩
  rw [hcount, jansonCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun F' _ ↦ ?_
  by_cases hsub : (subgraphEdgeFinset F' : Set (Sym2 V)) ⊆ G.edgeSet
  · rw [ite_eq_left hsub, subsetIndicator_def, ite_eq_left hsub, Nat.cast_one]
  · rw [ite_eq_right hsub, subsetIndicator_def, ite_eq_right hsub, Nat.cast_zero]

private lemma card_copySubgraphs_eq {V W : Type*} [Fintype V] (F : SimpleGraph W) :
    #(copySubgraphs V F) = (⊤ : SimpleGraph V).copyCount F := by
  exact_mod_cast (by
    rw [copyCount_eq_jansonCount, jansonCount_def, Finset.sum_congr rfl fun F' _ ↦ by
      rw [subsetIndicator_def, ite_eq_left
        (by rw [coe_subgraphEdgeFinset]; exact F'.edgeSet_subset)],
      Finset.sum_const, nsmul_eq_mul, mul_one] :
    ((⊤ : SimpleGraph V).copyCount F : ℝ) = #(copySubgraphs V F)).symm

private lemma card_copySubgraphs_mul_aut {V W : Type*} [Fintype V] [Finite W]
    (F : SimpleGraph W) :
    #(copySubgraphs V F) * Nat.card (F ≃g F) = (Fintype.card V).descFactorial (Nat.card W) := by
  cases nonempty_fintype W
  rw [card_copySubgraphs_eq, copyCount_mul_card_aut_eq_card_copy, show Nat.card (Copy F (⊤ :
      SimpleGraph V)) = Nat.card {ψ : F →g (⊤ : SimpleGraph V) // Function.Injective ψ} from
      Nat.card_congr ⟨fun c ↦ ⟨c.toHom, c.injective'⟩, fun ψ ↦ ⟨ψ.val, ψ.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
    card_injective_hom_top, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

private lemma fromEdgeSet_copyCount_eq_jansonCount {V W : Type*} [Fintype V] (F : SimpleGraph W)
    (S : Set (Sym2 V)) :
    ((fromEdgeSet S).copyCount F : ℝ) = jansonCount (copySubgraphs V F) subgraphEdgeFinset S := by
  rw [copyCount_eq_jansonCount, jansonCount_def, jansonCount_def]
  refine Finset.sum_congr rfl fun F' _ ↦ ?_
  have hiff : (subgraphEdgeFinset F' : Set (Sym2 V)) ⊆ (fromEdgeSet S).edgeSet ↔
      (subgraphEdgeFinset F' : Set (Sym2 V)) ⊆ S := by
    rw [edgeSet_fromEdgeSet]; exact ⟨fun h ↦ h.trans Set.sdiff_subset,
      fun h e he ↦ ⟨h he, subgraphEdgeFinset_subset_compl_diagSet F' he⟩⟩
  rw [subsetIndicator_def, subsetIndicator_def]; split_ifs with h1 h2 <;> simp_all

/-- Under `G(V, p)`, the expected copy count equals `jansonMean` on `copySubgraphs V F` under
`setBer(Sym2.diagSetᶜ, p)`. -/
theorem integral_copyCount_eq_jansonMean {V W : Type*} [Fintype V] (p : unitInterval)
    (F : SimpleGraph W) :
    ∫ G, (G.copyCount F : ℝ) ∂G(V, p) =
      jansonMean (Sym2.diagSetᶜ : Set (Sym2 V)) p (copySubgraphs V F) subgraphEdgeFinset := by
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_def,
    integral_map measurable_fromEdgeSet.aemeasurable Integrable.of_finite.aestronglyMeasurable]
  simp_rw [fromEdgeSet_copyCount_eq_jansonCount]; exact integral_jansonCount_setBernoulli _ p _ _

/-- Constant `C(F)` in the Janson–Łuczak–Ruciński Lemma 3.5 variance upper bound. -/
noncomputable def subgraphVarianceConst {W : Type*} [Finite W] (F : SimpleGraph W) : ℝ :=
  (F.edgeSet.ncard : ℝ) * ∑ H ∈ (Set.toFinite {H : F.Subgraph | H.edgeSet.Nonempty}).toFinset,
    (Nat.card W : ℝ) ^ H.verts.ncard

/-- Definitional unfolding of `SimpleGraph.subgraphVarianceConst`. -/
theorem subgraphVarianceConst_def {W : Type*} [Finite W] (F : SimpleGraph W) :
    subgraphVarianceConst F = (F.edgeSet.ncard : ℝ) *
      ∑ H ∈ (Set.toFinite {H : F.Subgraph | H.edgeSet.Nonempty}).toFinset,
        (Nat.card W : ℝ) ^ H.verts.ncard := rfl

/-- Nonnegativity of `SimpleGraph.subgraphVarianceConst`. -/
theorem subgraphVarianceConst_nonneg {W : Type*} [Finite W] (F : SimpleGraph W) :
    0 ≤ subgraphVarianceConst F :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _)

/-- Strict positivity of `SimpleGraph.subgraphVarianceConst` whenever `F.edgeSet.Nonempty`. -/
theorem subgraphVarianceConst_pos {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) : 0 < subgraphVarianceConst F := by
  rw [subgraphVarianceConst_def]
  have he : (0 : ℝ) < (F.edgeSet.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite F.edgeSet)).mpr hF)
  have hW := two_le_natCard_of_edgeSet_nonempty hF
  exact mul_pos he (lt_of_lt_of_le (pow_pos (by exact_mod_cast (by omega : 0 < Nat.card W)) _)
    (Finset.single_le_sum (f := fun H : F.Subgraph ↦ (Nat.card W : ℝ) ^ H.verts.ncard)
      (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _) ((Set.Finite.mem_toFinset _).mpr
        (by change (⊤ : F.Subgraph).edgeSet.Nonempty; rwa [Subgraph.edgeSet_top]))))

private noncomputable def copyIsoOfMem {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) : F ≃g F'.coe :=
  Classical.choice (mem_copySubgraphs.mp hF')

private noncomputable def copyEmbeddingOfMem {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) : W ↪ V :=
  ⟨fun w ↦ (copyIsoOfMem hF' w).val, fun _ _ h ↦ (copyIsoOfMem hF').injective (Subtype.ext h)⟩

private lemma copyEmbeddingOfMem_apply {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) (w : W) :
    copyEmbeddingOfMem hF' w = (copyIsoOfMem hF' w).val := rfl

private lemma range_copyEmbeddingOfMem {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) :
    Set.range (copyEmbeddingOfMem hF') = F'.verts := by
  ext v; refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ (copyIsoOfMem hF' w).property,
    fun hv ↦ ⟨(copyIsoOfMem hF').symm ⟨v, hv⟩, by rw [copyEmbeddingOfMem_apply]; simp⟩⟩

private lemma copyEmbeddingOfMem_adj_iff {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F' : (⊤ : SimpleGraph V).Subgraph} (hF' : F' ∈ copySubgraphs V F) (u v : W) :
    F.Adj u v ↔ F'.Adj (copyEmbeddingOfMem hF' u) (copyEmbeddingOfMem hF' v) :=
  (copyIsoOfMem hF').map_rel_iff.symm

private lemma copyEmbeddingOfMem_adj_imp {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F'₁ F'₂ : (⊤ : SimpleGraph V).Subgraph} (h₁ : F'₁ ∈ copySubgraphs V F)
    (h₂ : F'₂ ∈ copySubgraphs V F) (heq : copyEmbeddingOfMem h₁ = copyEmbeddingOfMem h₂)
    {a b : V} (hab : F'₁.Adj a b) : F'₂.Adj a b := by
  let u := (copyIsoOfMem h₁).symm ⟨a, F'₁.edge_vert hab⟩
  let v := (copyIsoOfMem h₁).symm ⟨b, F'₁.edge_vert (F'₁.adj_symm hab)⟩
  have hu : copyEmbeddingOfMem h₁ u = a := by rw [copyEmbeddingOfMem_apply]; simp [u]
  have hv : copyEmbeddingOfMem h₁ v = b := by rw [copyEmbeddingOfMem_apply]; simp [v]
  simpa [← heq, hu, hv] using (copyEmbeddingOfMem_adj_iff h₂ u v).mp
    ((copyEmbeddingOfMem_adj_iff h₁ u v).mpr (by rwa [hu, hv]))

private lemma copyEmbeddingOfMem_injective {V W : Type*} [Fintype V] {F : SimpleGraph W} :
    ∀ {F'₁ F'₂ : (⊤ : SimpleGraph V).Subgraph} (h₁ : F'₁ ∈ copySubgraphs V F)
      (h₂ : F'₂ ∈ copySubgraphs V F),
      copyEmbeddingOfMem h₁ = copyEmbeddingOfMem h₂ → F'₁ = F'₂ := fun h₁ h₂ heq ↦
  Subgraph.ext (by rw [← range_copyEmbeddingOfMem h₁, ← range_copyEmbeddingOfMem h₂, heq])
    (funext fun _ ↦ funext fun _ ↦ propext ⟨copyEmbeddingOfMem_adj_imp h₁ h₂ heq,
      copyEmbeddingOfMem_adj_imp h₂ h₁ heq.symm⟩)

private noncomputable def intersectionSubgraph {V W : Type*} [Fintype V] {F : SimpleGraph W}
    (F'₁ F'₂ : (⊤ : SimpleGraph V).Subgraph) (h₁ : F'₁ ∈ copySubgraphs V F)
    (_h₂ : F'₂ ∈ copySubgraphs V F) : F.Subgraph :=
  ⟨{w : W | copyEmbeddingOfMem h₁ w ∈ F'₂.verts},
    fun u v ↦ F.Adj u v ∧ F'₂.Adj (copyEmbeddingOfMem h₁ u) (copyEmbeddingOfMem h₁ v),
    fun h ↦ h.1, fun h ↦ F'₂.edge_vert h.2, ⟨fun _ _ h ↦ ⟨h.1.symm, F'₂.adj_symm h.2⟩⟩⟩

private lemma intersectionSubgraph_verts_eq {V W : Type*} [Fintype V] {F : SimpleGraph W}
    {F'₁ F'₂ : (⊤ : SimpleGraph V).Subgraph} (h₁ : F'₁ ∈ copySubgraphs V F)
    (h₂ : F'₂ ∈ copySubgraphs V F) :
    (intersectionSubgraph F'₁ F'₂ h₁ h₂).verts =
      {w : W | copyEmbeddingOfMem h₁ w ∈ Set.range (copyEmbeddingOfMem h₂)} := by
  rw [range_copyEmbeddingOfMem h₂]; rfl

private lemma intersectionSubgraph_edgeSet_ncard {V W : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph W} {F'₁ F'₂ : (⊤ : SimpleGraph V).Subgraph} (h₁ : F'₁ ∈ copySubgraphs V F)
    (h₂ : F'₂ ∈ copySubgraphs V F) :
    (intersectionSubgraph F'₁ F'₂ h₁ h₂).edgeSet.ncard =
      #(subgraphEdgeFinset F'₁ ∩ subgraphEdgeFinset F'₂) := by
  rw [← Set.ncard_coe_finset, Finset.coe_inter, coe_subgraphEdgeFinset, coe_subgraphEdgeFinset]
  set φ := copyEmbeddingOfMem h₁
  rw [← (by
    ext s; induction s using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, Set.mem_inter_iff, Subgraph.mem_edgeSet]; constructor
    · rintro ⟨t, ht, hmap⟩; induction t using Sym2.ind with | _ u v =>
      rcases (by simpa using hmap : (φ u = a ∧ φ v = b) ∨ (φ u = b ∧ φ v = a)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(copyEmbeddingOfMem_adj_iff h₁ u v).mp ht.1, ht.2⟩
      · exact ⟨(copyEmbeddingOfMem_adj_iff h₁ v u).mp ht.1.symm, F'₂.adj_symm ht.2⟩
    · rintro ⟨h1ab, h2ab⟩
      let u := (copyIsoOfMem h₁).symm ⟨a, F'₁.edge_vert h1ab⟩
      let v := (copyIsoOfMem h₁).symm ⟨b, F'₁.edge_vert (F'₁.adj_symm h1ab)⟩
      have hu : φ u = a := by dsimp [φ]; rw [copyEmbeddingOfMem_apply]; simp [u]
      have hv : φ v = b := by dsimp [φ]; rw [copyEmbeddingOfMem_apply]; simp [v]
      refine ⟨s(u, v), ⟨(copyEmbeddingOfMem_adj_iff h₁ u v).mpr (by rwa [hu, hv]), ?_⟩,
        by simp [hu, hv]⟩
      rw [hu, hv]; exact h2ab :
    Sym2.map φ '' (intersectionSubgraph F'₁ F'₂ h₁ h₂).edgeSet = F'₁.edgeSet ∩ F'₂.edgeSet),
    Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]

private lemma eq_of_comp_equivFinOfCardEq {V W : Type*} [Fintype W] [DecidableEq W] {S : Finset W}
    {f₁ f₂ : S → W} (hf : f₁ = f₂)
    (h₁ : Fintype.card {y : W // y ∉ Finset.univ.image f₁} = Fintype.card W - #S)
    (h₂ : Fintype.card {y : W // y ∉ Finset.univ.image f₂} = Fintype.card W - #S)
    {ψ₁ ψ₂ : W → V}
    (hg : (fun i : Fin (Fintype.card W - #S) ↦ ψ₁ ((Fintype.equivFinOfCardEq h₁).symm i).val) =
      (fun i : Fin (Fintype.card W - #S) ↦ ψ₂ ((Fintype.equivFinOfCardEq h₂).symm i).val))
    {y : W} (hy : y ∉ Finset.univ.image f₁) : ψ₁ y = ψ₂ y := by
  subst hf; have hval := congr_fun hg (Fintype.equivFinOfCardEq h₁ ⟨y, hy⟩)
  change ψ₁ ((Fintype.equivFinOfCardEq h₁).symm (Fintype.equivFinOfCardEq h₁ ⟨y, hy⟩)).val =
    ψ₂ ((Fintype.equivFinOfCardEq h₁).symm (Fintype.equivFinOfCardEq h₁ ⟨y, hy⟩)).val at hval
  rwa [Equiv.symm_apply_apply] at hval

private lemma card_overlap_fiber_general_le {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (S : Finset W) :
    #((Finset.univ : Finset ((W ↪ V) × (W ↪ V))).filter
        fun q ↦ (Finset.univ.filter fun x : W ↦ q.1 x ∈ Finset.univ.image q.2) = S) ≤
      (Fintype.card W) ^ #S * (Fintype.card V) ^ (2 * Fintype.card W - #S) := by
  classical
  let F := (Finset.univ : Finset ((W ↪ V) × (W ↪ V))).filter
    fun q ↦ (Finset.univ.filter fun x : W ↦ q.1 x ∈ Finset.univ.image q.2) = S
  have hmatch : ∀ q : {q // q ∈ F}, ∀ x : S, q.val.1 x.val ∈ Set.range q.val.2 := fun q x ↦ by
    have hx : x.val ∈ Finset.univ.filter (fun w : W ↦ q.val.1 w ∈ Finset.univ.image q.val.2) := by
      rw [(Finset.mem_filter.mp q.property).2]; exact x.property
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2; exact ⟨y, hy⟩
  let fOf : {q // q ∈ F} → (S → W) := fun q x ↦ Classical.choose (hmatch q x)
  have hfOf_spec : ∀ (q : {q // q ∈ F}) (x : S), q.val.2 (fOf q x) = q.val.1 x.val :=
    fun q x ↦ Classical.choose_spec (hmatch q x)
  have hfOf_inj : ∀ (q : {q // q ∈ F}), Function.Injective (fOf q) := fun q x₁ x₂ h ↦
    Subtype.ext (q.val.1.injective (by rw [← hfOf_spec q x₁, ← hfOf_spec q x₂, h]))
  have hcard_compl : ∀ q, Fintype.card {y : W // y ∉ Finset.univ.image (fOf q)} =
      Fintype.card W - #S := fun q ↦ by
    have himg : #(Finset.univ.image (fOf q)) = #S := by
      rw [Finset.card_image_of_injective _ (hfOf_inj q), Finset.card_univ, Fintype.card_coe]
    rw [Fintype.card_subtype, ← himg, show (Finset.univ : Finset W).filter
        (fun y ↦ y ∉ Finset.univ.image (fOf q)) = Finset.univ \ Finset.univ.image (fOf q) by
      ext y; simp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  let Φ : {q // q ∈ F} → (W → V) × (S → W) × (Fin (Fintype.card W - #S) → V) := fun q ↦
    (q.val.1, fOf q, fun i ↦ q.val.2 ((Fintype.equivFinOfCardEq (hcard_compl q)).symm i).val)
  have hΦ_inj : Function.Injective Φ := fun q₁ q₂ hΦ ↦ by
    have h1 : (q₁.val.1 : W → V) = (q₂.val.1 : W → V) := congrArg Prod.fst hΦ
    have h2 : fOf q₁ = fOf q₂ := congrArg (fun t ↦ t.2.1) hΦ
    have h3 := congrArg (fun t ↦ t.2.2) hΦ
    apply Subtype.ext; apply Prod.ext (DFunLike.ext' h1); apply DFunLike.ext; intro y
    by_cases hy : y ∈ Finset.univ.image (fOf q₁)
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hfOf_spec q₁ x, h2, hfOf_spec q₂ x]; exact congr_fun h1 x.val
    · exact eq_of_comp_equivFinOfCardEq h2 _ _ h3 hy
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have hS_le : #S ≤ Fintype.card W := S.card_le_univ
  exact hcard.trans_eq (by
    rw [← (by omega : Fintype.card W + (Fintype.card W - #S) = 2 * Fintype.card W - #S),
      pow_add]; ring)

private lemma variance_copyCount_eq_sum {V W : Type*} [Fintype V] [Finite W]
    (p : unitInterval) {F : SimpleGraph W} (hF : F.edgeSet.Nonempty) :
    Var[fun G : SimpleGraph V ↦ (G.copyCount F : ℝ); G(V, p)] = by
      classical
      exact ∑ F'₁ ∈ copySubgraphs V F, ∑ F'₂ ∈ copySubgraphs V F,
        if ¬ Disjoint (subgraphEdgeFinset F'₁) (subgraphEdgeFinset F'₂) then
          (p : ℝ) ^ #(subgraphEdgeFinset F'₁ ∪ subgraphEdgeFinset F'₂) -
            (p : ℝ) ^ (2 * F.edgeSet.ncard) else 0 := by
  classical
  let s := copySubgraphs V F; let B := subgraphEdgeFinset (V := V)
  let A : (⊤ : SimpleGraph V).Subgraph → Set (SimpleGraph V) :=
    fun F' ↦ {G : SimpleGraph V | (B F' : Set (Sym2 V)) ⊆ G.edgeSet}
  have hfun : (fun G : SimpleGraph V ↦ (G.copyCount F : ℝ)) =
      fun G ↦ ∑ F' ∈ s, (A F').indicator (1 : SimpleGraph V → ℝ) G := by
    ext G; rw [copyCount_eq_jansonCount, jansonCount_def]
    exact Finset.sum_congr rfl fun F' _ ↦ congrFun (subsetIndicator_eq_indicator (B F')) G.edgeSet
  have hA_eq : ∀ F' : (⊤ : SimpleGraph V).Subgraph, A F' = {G | F'.spanningCoe ≤ G} := fun F' ↦
    Set.ext fun G ↦ by simp [A, B, ← edgeSet_subset_edgeSet]
  have hP1 : ∀ F' ∈ s, (G(V, p)).real (A F') = (p : ℝ) ^ F.edgeSet.ncard := fun F' hF' ↦ by
    rw [hA_eq, binomialRandom_real_le p (Set.toFinite _), Subgraph.edgeSet_spanningCoe,
      ← coe_subgraphEdgeFinset F', Set.ncard_coe_finset, card_subgraphEdgeFinset_of_mem hF']
  have hP2 : ∀ F'₁ ∈ s, ∀ F'₂ ∈ s, (G(V, p)).real (A F'₁ ∩ A F'₂) = (p : ℝ) ^ #(B F'₁ ∪ B F'₂) :=
    fun F'₁ _ F'₂ _ ↦ by
      rw [show A F'₁ ∩ A F'₂ = {G | F'₁.spanningCoe ⊔ F'₂.spanningCoe ≤ G} by
          ext G; simp [hA_eq, sup_le_iff], binomialRandom_real_le p (Set.toFinite _), edgeSet_sup,
        Subgraph.edgeSet_spanningCoe, Subgraph.edgeSet_spanningCoe, ← coe_subgraphEdgeFinset F'₁,
        ← coe_subgraphEdgeFinset F'₂, ← Finset.coe_union, Set.ncard_coe_finset]
  rw [hfun, ProbabilityTheory.variance_sum_indicator_one_eq s
    (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  let term (F'₁ F'₂ : (⊤ : SimpleGraph V).Subgraph) : ℝ :=
    if ¬ Disjoint (B F'₁) (B F'₂) then
      (p : ℝ) ^ #(B F'₁ ∪ B F'₂) - (p : ℝ) ^ (2 * F.edgeSet.ncard) else 0
  have hdiag : ∑ F' ∈ s, (G(V, p)).real (A F') * (1 - (G(V, p)).real (A F')) =
      ∑ F' ∈ s, term F' F' := Finset.sum_congr rfl fun F' hF' ↦ by
    have hnd : ¬ Disjoint (B F') (B F') := by
      rw [Finset.disjoint_self_iff_empty, ← ne_eq, Finset.ne_empty_iff_nonempty,
        ← Finset.card_pos, card_subgraphEdgeFinset_of_mem hF']
      exact (Set.ncard_pos (Set.toFinite F.edgeSet)).mpr hF
    simp only [term]; rw [ite_eq_left hnd, hP1 F' hF', Finset.union_self,
      card_subgraphEdgeFinset_of_mem hF', two_mul, pow_add]; ring
  have hoff : (∑ F'₁ ∈ s, ∑ F'₂ ∈ s with F'₂ ≠ F'₁,
        ((G(V, p)).real (A F'₁ ∩ A F'₂) - (G(V, p)).real (A F'₁) * (G(V, p)).real (A F'₂))) =
      ∑ F'₁ ∈ s, ∑ F'₂ ∈ s with F'₂ ≠ F'₁, term F'₁ F'₂ := Finset.sum_congr rfl fun F'₁ hF'₁ ↦ by
    rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun F'₂ hF'₂ ↦ ?_
    split_ifs with hne
    · rw [hP2 F'₁ hF'₁ F'₂ hF'₂, hP1 F'₁ hF'₁, hP1 F'₂ hF'₂, ← pow_add]; simp only [term]
      by_cases hnd : Disjoint (B F'₁) (B F'₂)
      · rw [ite_eq_right (not_not.mpr hnd), Finset.card_union_of_disjoint hnd,
          card_subgraphEdgeFinset_of_mem hF'₁, card_subgraphEdgeFinset_of_mem hF'₂, sub_self]
      · rw [ite_eq_left hnd, ← two_mul]
    · rfl
  rw [hdiag, hoff, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun F'₁ hF'₁ ↦ ?_
  rw [show (∑ F'₂ ∈ s with F'₂ ≠ F'₁, term F'₁ F'₂) = ∑ F'₂ ∈ s.erase F'₁, term F'₁ F'₂ by
    rw [Finset.sum_filter, ← Finset.add_sum_erase s _ hF'₁, ite_eq_right (not_not.mpr rfl),
      zero_add]
    exact Finset.sum_congr rfl fun F'₂ hF'₂ ↦ ite_eq_left (Finset.mem_erase.mp hF'₂).1]
  exact Finset.add_sum_erase s (term F'₁) hF'₁

/-- **Janson–Łuczak–Ruciński Lemma 3.5 (copy-count variance upper bound)**. -/
theorem variance_copyCount_binomialRandom_le {V W : Type*} [Fintype V] [Finite W]
    {F : SimpleGraph W} (hF : F.edgeSet.Nonempty) (p : unitInterval) :
    Var[fun G : SimpleGraph V ↦ (G.copyCount F : ℝ); G(V, p)] ≤
      subgraphVarianceConst F * (subgraphPsi F (Fintype.card V) (p : ℝ)) ^ 2 * (1 - (p : ℝ)) /
        subgraphPhi F (Fintype.card V) (p : ℝ) := by
  classical
  cases nonempty_fintype W
  rcases eq_or_lt_of_le p.property.1 with hp0 | hp_pos
  · rw [show p = 0 from Subtype.ext hp0.symm, binomialRandom_zero, variance_dirac,
      show ((0 : unitInterval) : ℝ) = 0 from rfl, subgraphPhi_zero_right, div_zero]
  · rcases eq_or_lt_of_le p.property.2 with hp1 | _
    · rw [show p = 1 from Subtype.ext hp1, binomialRandom_one, variance_dirac]; simp
    · rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hV_pos
      · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
        rw [binomialRandom_of_subsingleton, variance_dirac]
        exact div_nonneg (mul_nonneg (mul_nonneg (subgraphVarianceConst_nonneg F) (sq_nonneg _))
          (sub_nonneg.mpr p.property.2)) (subgraphPhi_nonneg F _ p.property.1)
      · have hPhi_pos := subgraphPhi_pos hF hV_pos hp_pos
        have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV_pos
        let s := copySubgraphs V F; let B := subgraphEdgeFinset (V := V)
        let ℋ : Finset F.Subgraph := (Set.toFinite {H : F.Subgraph | H.edgeSet.Nonempty}).toFinset
        let P :=
          (s ×ˢ s).filter fun q : (⊤ : SimpleGraph V).Subgraph × _ ↦ ¬ Disjoint (B q.1) (B q.2)
        let HOf : (⊤ : SimpleGraph V).Subgraph × (⊤ : SimpleGraph V).Subgraph → F.Subgraph :=
          fun q ↦ if h : q.1 ∈ s ∧ q.2 ∈ s then intersectionSubgraph q.1 q.2 h.1 h.2 else ⊥
        have hP_maps : ∀ q ∈ P, HOf q ∈ ℋ := fun q hq ↦ by
          have hm := Finset.mem_filter.mp hq; have hq12 := Finset.mem_product.mp hm.1
          dsimp only [HOf]; rw [dite_eq_left hq12, Set.Finite.mem_toFinset]
          obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hm.2
          exact (Set.ncard_pos (Set.toFinite _)).mp (by
            rw [intersectionSubgraph_edgeSet_ncard hq12.1 hq12.2]
            exact Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he1, he2⟩⟩)
        rw [variance_copyCount_eq_sum p hF, show (∑ F'₁ ∈ s, ∑ F'₂ ∈ s,
            if ¬ Disjoint (B F'₁) (B F'₂) then (p : ℝ) ^ #(B F'₁ ∪ B F'₂) -
              (p : ℝ) ^ (2 * F.edgeSet.ncard) else 0) =
            ∑ q ∈ P, ((p : ℝ) ^ #(B q.1 ∪ B q.2) - (p : ℝ) ^ (2 * F.edgeSet.ncard)) by
            rw [← Finset.sum_product', Finset.sum_filter],
          ← Finset.sum_fiberwise_of_maps_to hP_maps]
        have hterm_le : ∀ H ∈ ℋ, ∑ q ∈ P with HOf q = H,
              ((p : ℝ) ^ #(B q.1 ∪ B q.2) - (p : ℝ) ^ (2 * F.edgeSet.ncard)) ≤
            (F.edgeSet.ncard : ℝ) * (Nat.card W : ℝ) ^ H.verts.ncard *
              ((subgraphPsi F (Fintype.card V) (p : ℝ)) ^ 2 /
                subgraphPhi F (Fintype.card V) (p : ℝ)) * (1 - (p : ℝ)) := fun H hH ↦ by
          have hHne : H.edgeSet.Nonempty := (Set.Finite.mem_toFinset _).mp hH
          have hHOf_eq : ∀ q ∈ P.filter fun q ↦ HOf q = H,
              ∃ h12 : q.1 ∈ s ∧ q.2 ∈ s, intersectionSubgraph q.1 q.2 h12.1 h12.2 = H := fun q hq ↦
            have hm := Finset.mem_filter.mp hq
            have h12 := Finset.mem_product.mp (Finset.mem_filter.mp hm.1).1
            ⟨h12, by have h := hm.2; dsimp only [HOf] at h; rwa [dite_eq_left h12] at h⟩
          have hfiber_card : #(P.filter fun q ↦ HOf q = H) ≤ (Fintype.card W) ^ H.verts.ncard *
              (Fintype.card V) ^ (2 * Fintype.card W - H.verts.ncard) := by
            let S : Finset W := H.verts.toFinite.toFinset
            rw [← show #S = H.verts.ncard by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]]
            let T := (Finset.univ : Finset ((W ↪ V) × (W ↪ V))).filter
              fun p' ↦ (Finset.univ.filter fun x : W ↦ p'.1 x ∈ Finset.univ.image p'.2) = S
            let g : {q // q ∈ P.filter fun q ↦ HOf q = H} → {p' // p' ∈ T} := fun q ↦
              let hq12 := (hHOf_eq q.val q.property).choose
              ⟨(copyEmbeddingOfMem hq12.1, copyEmbeddingOfMem hq12.2), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by
                  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                    S, Set.Finite.mem_toFinset]
                  have hx : (∃ a, copyEmbeddingOfMem hq12.2 a = copyEmbeddingOfMem hq12.1 x) ↔
                      x ∈ (intersectionSubgraph q.val.1 q.val.2 hq12.1 hq12.2).verts := by
                    change copyEmbeddingOfMem hq12.1 x ∈ Set.range (copyEmbeddingOfMem hq12.2) ↔ _
                    rw [intersectionSubgraph_verts_eq hq12.1 hq12.2, Set.mem_ofPred_eq]; rfl
                  rwa [(hHOf_eq q.val q.property).choose_spec] at hx⟩⟩
            have hg_inj : Function.Injective g := fun q₁ q₂ hg ↦ Subtype.ext (Prod.ext
              (copyEmbeddingOfMem_injective (hHOf_eq q₁.val q₁.property).choose.1
                (hHOf_eq q₂.val q₂.property).choose.1 (congrArg (Prod.fst ∘ Subtype.val) hg))
              (copyEmbeddingOfMem_injective (hHOf_eq q₁.val q₁.property).choose.2
                (hHOf_eq q₂.val q₂.property).choose.2 (congrArg (Prod.snd ∘ Subtype.val) hg)))
            exact (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg_inj :
              #(P.filter fun q ↦ HOf q = H) ≤ #T).trans (card_overlap_fiber_general_le S)
          have heach_le : ∀ q ∈ P.filter (fun q ↦ HOf q = H), (p : ℝ) ^ #(B q.1 ∪ B q.2) -
              (p : ℝ) ^ (2 * F.edgeSet.ncard) ≤ (F.edgeSet.ncard : ℝ) * (1 - (p : ℝ)) *
                (p : ℝ) ^ (2 * F.edgeSet.ncard - H.edgeSet.ncard) := fun q hq ↦ by
            obtain ⟨hq12, hHOf⟩ := hHOf_eq q hq
            have hinter : #(B q.1 ∩ B q.2) = H.edgeSet.ncard := by
              rw [← hHOf, intersectionSubgraph_edgeSet_ncard hq12.1 hq12.2]
            have hunion : #(B q.1 ∪ B q.2) = 2 * F.edgeSet.ncard - H.edgeSet.ncard := by
              have hsum := Finset.card_union_add_card_inter (B q.1) (B q.2)
              rw [card_subgraphEdgeFinset_of_mem hq12.1, card_subgraphEdgeFinset_of_mem hq12.2,
                hinter] at hsum; omega
            rw [show (p : ℝ) ^ #(B q.1 ∪ B q.2) - (p : ℝ) ^ (2 * F.edgeSet.ncard) = (p : ℝ) ^
                (2 * F.edgeSet.ncard - H.edgeSet.ncard) * (1 - (p : ℝ) ^ H.edgeSet.ncard) by
              rw [hunion, mul_sub, mul_one, ← pow_add,
                Nat.sub_add_cancel (by have := ncard_edgeSet_subgraph_le H; omega)]]
            exact (mul_le_mul_of_nonneg_left
                ((one_sub_pow_le_nat_mul_one_sub p.property.1 p.property.2
              H.edgeSet.ncard).trans (mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (ncard_edgeSet_subgraph_le H)) (sub_nonneg.mpr p.property.2)))
              (pow_nonneg p.property.1 _)).trans_eq (by ring)
          have hdiv_le : (Fintype.card V : ℝ) ^ (2 * Fintype.card W - H.verts.ncard) *
                (p : ℝ) ^ (2 * F.edgeSet.ncard - H.edgeSet.ncard) ≤
              (subgraphPsi F (Fintype.card V) (p : ℝ)) ^ 2 /
                subgraphPhi F (Fintype.card V) (p : ℝ) := by
            have hv_le2 : H.verts.ncard ≤ 2 * Fintype.card W := by
              have := ncard_verts_subgraph_le H; rw [Nat.card_eq_fintype_card] at this; omega
            rw [show (Fintype.card V : ℝ) ^ (2 * Fintype.card W - H.verts.ncard) *
                (p : ℝ) ^ (2 * F.edgeSet.ncard - H.edgeSet.ncard) =
                (subgraphPsi F (Fintype.card V) (p : ℝ)) ^ 2 /
                  ((Fintype.card V : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) by
              have he_le2 := ncard_edgeSet_subgraph_le H
              rw [pow_sub₀ _ hn_pos.ne' hv_le2, pow_sub₀ _ hp_pos.ne' (by omega), subgraphPsi_def,
                Nat.card_eq_fintype_card, show (Fintype.card V : ℝ) ^ (2 * Fintype.card W) =
                  ((Fintype.card V : ℝ) ^ Fintype.card W) ^ 2 by rw [two_mul, pow_add, sq],
                show (p : ℝ) ^ (2 * F.edgeSet.ncard) =
                  ((p : ℝ) ^ F.edgeSet.ncard) ^ 2 by rw [two_mul, pow_add, sq]]
              field_simp [hn_pos.ne', hp_pos.ne']]
            exact div_le_div_of_nonneg_left (sq_nonneg _) hPhi_pos
              (subgraphPhi_le_subgraph hHne (Fintype.card V) (p : ℝ))
          refine (Finset.sum_le_sum heach_le).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
          have hcr : (#(P.filter fun q ↦ HOf q = H) : ℝ) ≤ (Nat.card W : ℝ) ^ H.verts.ncard *
              (Fintype.card V : ℝ) ^ (2 * Fintype.card W - H.verts.ncard) := by
            rw [Nat.card_eq_fintype_card]; exact_mod_cast hfiber_card
          exact (mul_le_mul_of_nonneg_right hcr (by positivity)).trans (le_of_eq_of_le (by ring)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
              (sub_nonneg.mpr p.property.2)))
        refine (Finset.sum_le_sum hterm_le).trans_eq ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, subgraphVarianceConst_def]; ring

/-- Existential form of the Janson–Łuczak–Ruciński Lemma 3.5 variance upper bound. -/
theorem exists_variance_copyCount_binomialRandom_le {W : Type*} [Finite W]
    {F : SimpleGraph W} (hF : F.edgeSet.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type*) [Fintype V] (p : unitInterval),
      Var[fun G : SimpleGraph V ↦ (G.copyCount F : ℝ); G(V, p)] ≤
        C * (subgraphPsi F (Fintype.card V) (p : ℝ)) ^ 2 * (1 - (p : ℝ)) /
          subgraphPhi F (Fintype.card V) (p : ℝ) :=
  ⟨subgraphVarianceConst F, subgraphVarianceConst_pos hF,
    fun _ _ p ↦ variance_copyCount_binomialRandom_le hF p⟩

/-- Constant `C'(F)` for the $\mathbb{E}[X_F]^2 / \Phi_F$ form of the copy-count variance bound. -/
noncomputable def subgraphVarianceIntegralConst {W : Type*} [Finite W] (F : SimpleGraph W) : ℝ :=
  subgraphVarianceConst F * ((Nat.card W : ℝ) ^ Nat.card W * (Nat.card (F ≃g F) : ℝ)) ^ 2

/-- Definitional unfolding of `SimpleGraph.subgraphVarianceIntegralConst`. -/
theorem subgraphVarianceIntegralConst_def {W : Type*} [Finite W] (F : SimpleGraph W) :
    subgraphVarianceIntegralConst F = subgraphVarianceConst F *
      ((Nat.card W : ℝ) ^ Nat.card W * (Nat.card (F ≃g F) : ℝ)) ^ 2 := rfl

/-- Strict positivity of `SimpleGraph.subgraphVarianceIntegralConst` when `F.edgeSet.Nonempty`. -/
theorem subgraphVarianceIntegralConst_pos {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) : 0 < subgraphVarianceIntegralConst F := by
  rw [subgraphVarianceIntegralConst]
  have hW := two_le_natCard_of_edgeSet_nonempty hF; have haut := natCard_iso_self_pos F
  positivity [subgraphVarianceConst_pos hF]

/-- **Copy-count variance upper bound in $\mathbb{E}[X_F]^2$ form with $(1 - p)$ factor**. -/
theorem variance_copyCount_binomialRandom_le_one_sub_mul_integral_sq {V W : Type*}
    [Fintype V] [Finite W] {F : SimpleGraph W} (hF : F.edgeSet.Nonempty)
    (hWV : Nat.card W ≤ Fintype.card V) (p : unitInterval) :
    Var[fun G : SimpleGraph V ↦ (G.copyCount F : ℝ); G(V, p)] ≤
      subgraphVarianceIntegralConst F * (∫ G, (G.copyCount F : ℝ) ∂G(V, p)) ^ 2 *
        (1 - (p : ℝ)) / subgraphPhi F (Fintype.card V) (p : ℝ) := by
  have hpsi_sq : (subgraphPsi F (Fintype.card V) (p : ℝ)) ^ 2 ≤
      ((Nat.card W : ℝ) ^ Nat.card W * (Nat.card (F ≃g F) : ℝ)) ^ 2 *
        (∫ G, (G.copyCount F : ℝ) ∂G(V, p)) ^ 2 :=
    (pow_le_pow_left₀ (subgraphPsi_nonneg F _ p.property.1)
      (subgraphPsi_le_mul_integral_copyCount p F hWV) 2).trans_eq (by ring)
  refine (variance_copyCount_binomialRandom_le (V := V) hF p).trans ?_
  simpa [mul_div_assoc] using div_le_div_of_nonneg_right (show subgraphVarianceConst F *
      (subgraphPsi F (Fintype.card V) (p : ℝ)) ^ 2 * (1 - (p : ℝ)) ≤
      subgraphVarianceIntegralConst F * (∫ G, (G.copyCount F : ℝ) ∂G(V, p)) ^ 2 * (1 - (p : ℝ)) by
    rw [subgraphVarianceIntegralConst]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpsi_sq
      (subgraphVarianceConst_nonneg F)) (sub_nonneg.mpr p.property.2)).trans_eq (by ring))
    (subgraphPhi_nonneg F _ p.property.1)

/-- **Copy-count variance upper bound in $\mathbb{E}[X_F]^2$ form**. -/
theorem variance_copyCount_binomialRandom_le_integral_sq {V W : Type*}
    [Fintype V] [Finite W] {F : SimpleGraph W} (hF : F.edgeSet.Nonempty)
    (hWV : Nat.card W ≤ Fintype.card V) (p : unitInterval) :
    Var[fun G : SimpleGraph V ↦ (G.copyCount F : ℝ); G(V, p)] ≤
      subgraphVarianceIntegralConst F * (∫ G, (G.copyCount F : ℝ) ∂G(V, p)) ^ 2 /
        subgraphPhi F (Fintype.card V) (p : ℝ) := by
  refine (variance_copyCount_binomialRandom_le_one_sub_mul_integral_sq hF hWV p).trans ?_
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (sub_le_self 1 p.property.1)
    (mul_nonneg (subgraphVarianceIntegralConst_pos hF).le (sq_nonneg _))).trans_eq (mul_one _))
    (subgraphPhi_nonneg F _ p.property.1)

private lemma copySubgraphs_disjoint_verts_card {V W : Type*} [Fintype V] [Finite W]
    {F : SimpleGraph W} {F'₁ : (⊤ : SimpleGraph V).Subgraph} (h₁ : F'₁ ∈ copySubgraphs V F) :
    Nat.card {F'₂ : (⊤ : SimpleGraph V).Subgraph //
        F'₂ ∈ copySubgraphs V F ∧ Disjoint F'₁.verts F'₂.verts} * Nat.card (F ≃g F) =
      (Fintype.card V - Nat.card W).descFactorial (Nat.card W) := by
  classical
  cases nonempty_fintype W
  let U := {x : V // x ∉ F'₁.verts}
  let sDisj := (copySubgraphs V F).filter fun F'₂ : (⊤ : SimpleGraph V).Subgraph ↦
    Disjoint F'₁.verts F'₂.verts
  have hcard_s : Nat.card {F'₂ : (⊤ : SimpleGraph V).Subgraph //
      F'₂ ∈ copySubgraphs V F ∧ Disjoint F'₁.verts F'₂.verts} = #sDisj := by
    rw [← Fintype.card_coe sDisj, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun x ↦ ⟨x.val, Finset.mem_filter.mpr x.property⟩,
      fun x ↦ ⟨x.val, Finset.mem_filter.mp x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let toU (F'₂ : (⊤ : SimpleGraph V).Subgraph) : (⊤ : SimpleGraph U).Subgraph :=
    ⟨{x : U | x.val ∈ F'₂.verts}, fun x y ↦ F'₂.Adj x.val y.val,
      fun h heq ↦ F'₂.adj_sub h (congrArg Subtype.val heq),
      fun h ↦ F'₂.edge_vert h, ⟨fun _ _ h ↦ F'₂.adj_symm h⟩⟩
  have hbij : #sDisj = #(copySubgraphs U F) := by
    refine Finset.card_bij (fun F'₂ _ ↦ toU F'₂) (fun F'₂ hF'₂ ↦ ?_) (fun F'₂a ha F'₂b hb heq ↦ ?_)
      (fun K hK ↦ ?_)
    · have hm := Finset.mem_filter.mp hF'₂; obtain ⟨e⟩ := mem_copySubgraphs.mp hm.1
      exact mem_copySubgraphs.mpr ⟨e.trans ⟨⟨fun v ↦ ⟨⟨v.val, fun h ↦ Set.disjoint_left.mp hm.2 h
        v.property⟩, v.property⟩, fun v ↦ ⟨v.val.val, v.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
            Iff.rfl⟩⟩
    · have hda := (Finset.mem_filter.mp ha).2; have hdb := (Finset.mem_filter.mp hb).2
      refine Subgraph.ext (Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
        (funext fun x ↦ funext fun y ↦ propext ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩)
      · exact (congrArg (fun K : (⊤ : SimpleGraph U).Subgraph ↦
          (⟨x, fun h ↦ Set.disjoint_left.mp hda h hx⟩ : U) ∈ K.verts) heq).mp hx
      · exact (congrArg (fun K : (⊤ : SimpleGraph U).Subgraph ↦
          (⟨x, fun h ↦ Set.disjoint_left.mp hdb h hx⟩ : U) ∈ K.verts) heq.symm).mp hx
      · exact (congrArg (fun K : (⊤ : SimpleGraph U).Subgraph ↦ K.Adj
          ⟨x, fun h ↦ Set.disjoint_left.mp hda h (F'₂a.edge_vert hxy)⟩
          ⟨y, fun h ↦ Set.disjoint_left.mp hda h (F'₂a.edge_vert (F'₂a.adj_symm hxy))⟩) heq).mp hxy
      · exact (congrArg (fun K : (⊤ : SimpleGraph U).Subgraph ↦ K.Adj
          ⟨x, fun h ↦ Set.disjoint_left.mp hdb h (F'₂b.edge_vert hxy)⟩
          ⟨y, fun h ↦ Set.disjoint_left.mp hdb h (F'₂b.edge_vert (F'₂b.adj_symm hxy))⟩)
            heq.symm).mp hxy
    · obtain ⟨e⟩ := mem_copySubgraphs.mp hK
      let F'₂ : (⊤ : SimpleGraph V).Subgraph := ⟨Subtype.val '' K.verts,
        fun a b ↦ ∃ ha : a ∉ F'₁.verts, ∃ hb : b ∉ F'₁.verts, K.Adj ⟨a, ha⟩ ⟨b, hb⟩,
        fun ⟨_, _, hab⟩ h ↦ K.adj_sub hab (Subtype.ext (by subst h; rfl)),
        fun ⟨ha, _, hab⟩ ↦ ⟨⟨_, ha⟩, K.edge_vert hab, rfl⟩,
        ⟨fun _ _ ⟨ha, hb, hab⟩ ↦ ⟨hb, ha, K.adj_symm hab⟩⟩⟩
      have hdisj : Disjoint F'₁.verts F'₂.verts :=
        Set.disjoint_left.mpr fun _ h1 ⟨u, _, hu⟩ ↦ u.property (hu ▸ h1)
      let inv : F'₂.verts → K.verts := fun x ↦
        let hx1 : x.val ∉ F'₁.verts := fun h ↦ Set.disjoint_left.mp hdisj h x.property
        ⟨(⟨x.val, hx1⟩ : U), by
          obtain ⟨u, hu, heq⟩ := x.property
          exact (show u = (⟨x.val, hx1⟩ : U) from Subtype.ext heq) ▸ hu⟩
      let e' : K.coe ≃g F'₂.coe :=
        ⟨⟨fun x ↦ ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩, inv,
          fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩,
          fun {a b} ↦ show (∃ ha : a.val.val ∉ F'₁.verts,
            ∃ hb : b.val.val ∉ F'₁.verts, K.Adj ⟨a.val.val, ha⟩ ⟨b.val.val, hb⟩) ↔
                K.Adj a.val b.val from
            ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.val.property, b.val.property, h⟩⟩⟩
      refine ⟨F'₂, Finset.mem_filter.mpr ⟨mem_copySubgraphs.mpr ⟨e.trans e'⟩, hdisj⟩, ?_⟩
      ext x y
      · simp only [toU, F'₂, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
        exact ⟨fun ⟨a, ha, haK, hax⟩ ↦ (Subtype.ext hax : (⟨a, ha⟩ : U) = x) ▸ haK,
          fun hx ↦ ⟨x.val, x.property, hx, rfl⟩⟩
      · exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨x.property, y.property, h⟩⟩
  rw [hcard_s, hbij, card_copySubgraphs_mul_aut (V := U) F]; obtain ⟨e₁⟩ := mem_copySubgraphs.mp h₁
  rw [show Fintype.card U = Fintype.card V - Fintype.card W by
      rw [Fintype.card_subtype, show (Finset.univ : Finset V).filter (fun x ↦ x ∉ F'₁.verts) =
          Finset.univ \ F'₁.verts.toFinite.toFinset by ext x; simp, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_univ, show F'₁.verts.toFinite.toFinset.card = Fintype.card W
          by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq,
            Nat.card_congr e₁.toEquiv.symm, Nat.card_eq_fintype_card]], Nat.card_eq_fintype_card]

/-- **Upper bound on Janson's $\overline{\Delta}$ for subgraph copy counts**. -/
theorem jansonDeltaBar_copySubgraphs_le {V W : Type*} [Fintype V] [Finite W]
    (p : unitInterval) (F : SimpleGraph W) (hWV : Nat.card W ≤ Fintype.card V) :
    jansonDeltaBar (Sym2.diagSetᶜ : Set (Sym2 V)) p (copySubgraphs V F) subgraphEdgeFinset ≤
      Var[fun G : SimpleGraph V ↦ (G.copyCount F : ℝ); G(V, p)] +
        (∫ G, (G.copyCount F : ℝ) ∂G(V, p)) ^ 2 *
          (1 - (((Fintype.card V - Nat.card W).descFactorial (Nat.card W) : ℝ) /
            ((Fintype.card V).descFactorial (Nat.card W) : ℝ))) := by
  classical
  cases nonempty_fintype W
  let s := copySubgraphs V F; let B := subgraphEdgeFinset (V := V)
  have hBsub : ∀ F' ∈ s, (B F' : Set (Sym2 V)) ⊆ (Sym2.diagSetᶜ : Set (Sym2 V)) :=
    fun F' _ ↦ subgraphEdgeFinset_subset_compl_diagSet F'
  by_cases hF : F.edgeSet.Nonempty
  · rw [jansonDeltaBar_eq_sum_pow p hBsub, variance_copyCount_eq_sum p hF, show (∑ F'₁ ∈ s,
        ∑ F'₂ ∈ s, if ¬ Disjoint (B F'₁) (B F'₂) then (p : ℝ) ^ #(B F'₁ ∪ B F'₂) else 0) =
        (∑ F'₁ ∈ s, ∑ F'₂ ∈ s, if ¬ Disjoint (B F'₁) (B F'₂) then
          (p : ℝ) ^ #(B F'₁ ∪ B F'₂) - (p : ℝ) ^ (2 * F.edgeSet.ncard) else 0) +
        ∑ F'₁ ∈ s, ∑ F'₂ ∈ s, if ¬ Disjoint (B F'₁) (B F'₂) then
          (p : ℝ) ^ (2 * F.edgeSet.ncard) else 0 by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
    refine add_le_add le_rfl ?_
    have haut_pos : (0 : ℝ) < (Nat.card (F ≃g F) : ℝ) := Nat.cast_pos.mpr (natCard_iso_self_pos F)
    have hdesc_pos : (0 : ℝ) < ((Fintype.card V).descFactorial (Nat.card W) : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hWV)
    have hrow_le : ∀ F'₁ ∈ s, (∑ F'₂ ∈ s, if ¬ Disjoint (B F'₁) (B F'₂) then
          (p : ℝ) ^ (2 * F.edgeSet.ncard) else 0) ≤ (#s : ℝ) * (1 - (((Fintype.card V -
            Nat.card W).descFactorial (Nat.card W) : ℝ) / ((Fintype.card V).descFactorial
              (Nat.card W) : ℝ))) * (p : ℝ) ^ (2 * F.edgeSet.ncard) := fun F'₁ hF'₁ ↦ by
      have hfilt_sub : s.filter (fun F'₂ ↦ ¬ Disjoint (B F'₁) (B F'₂)) ⊆
          s \ s.filter (fun F'₂ ↦ Disjoint F'₁.verts F'₂.verts) := fun F'₂ hF'₂ ↦ by
        have hm := Finset.mem_filter.mp hF'₂
        refine Finset.mem_sdiff.mpr ⟨hm.1, fun hdj ↦ hm.2 (Finset.disjoint_left.mpr fun e h1 h2 ↦
          by induction e using Sym2.ind with | _ a b =>
             rw [mem_subgraphEdgeFinset, Subgraph.mem_edgeSet] at h1 h2
             exact Set.disjoint_left.mp (Finset.mem_filter.mp hdj).2
               (F'₁.edge_vert h1) (F'₂.edge_vert h2))⟩
      have hcard_row_r : (#(s.filter fun F'₂ ↦ ¬ Disjoint (B F'₁) (B F'₂)) : ℝ) ≤
          (#s : ℝ) - (#(s.filter fun F'₂ ↦ Disjoint F'₁.verts F'₂.verts) : ℝ) := by
        rw [← Nat.cast_sub (Finset.card_le_card (Finset.filter_subset _ _))]
        exact_mod_cast (Finset.card_le_card hfilt_sub).trans_eq
          (Finset.card_sdiff_of_subset (Finset.filter_subset _ _))
      have hdisj_r : (#(s.filter fun F'₂ ↦ Disjoint F'₁.verts F'₂.verts) : ℝ) =
          ((Fintype.card V - Nat.card W).descFactorial (Nat.card W) : ℝ) /
            (Nat.card (F ≃g F) : ℝ) := by
        rw [eq_div_iff haut_pos.ne']; exact_mod_cast (by
          rw [show #(s.filter fun (F'₂ : (⊤ : SimpleGraph V).Subgraph) ↦
                Disjoint F'₁.verts F'₂.verts) = Nat.card {F'₂ : (⊤ : SimpleGraph V).Subgraph //
                F'₂ ∈ copySubgraphs V F ∧ Disjoint F'₁.verts F'₂.verts} by
            rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
            exact Nat.card_congr ⟨fun x ↦ ⟨x.val, Finset.mem_filter.mp x.property⟩,
              fun x ↦ ⟨x.val, Finset.mem_filter.mpr x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩]
          exact copySubgraphs_disjoint_verts_card hF'₁)
      have hs_r : (#s : ℝ) = ((Fintype.card V).descFactorial (Nat.card W) : ℝ) /
          (Nat.card (F ≃g F) : ℝ) := by
        rw [eq_div_iff haut_pos.ne']; exact_mod_cast card_copySubgraphs_mul_aut (V := V) F
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (hcard_row_r.trans_eq ?_) (pow_nonneg p.property.1 _)
      rw [hdisj_r, hs_r]; field_simp [haut_pos.ne', hdesc_pos.ne']
    have hE_eq : ∫ G, (G.copyCount F : ℝ) ∂G(V, p) = (#s : ℝ) * (p : ℝ) ^ F.edgeSet.ncard := by
      rw [integral_copyCount_eq_jansonMean, jansonMean_eq_sum_pow p hBsub,
        Finset.sum_congr rfl fun F' hF' ↦ by rw [card_subgraphEdgeFinset_of_mem hF'],
        Finset.sum_const, nsmul_eq_mul]
    refine (Finset.sum_le_sum hrow_le).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hE_eq, two_mul, pow_add]; ring
  · have he0 : F.edgeSet.ncard = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hF, Set.ncard_empty]
    rw [show jansonDeltaBar (Sym2.diagSetᶜ : Set (Sym2 V)) p s B = 0 by
      rw [jansonDeltaBar_eq_sum_pow p hBsub]
      refine Finset.sum_eq_zero fun F'₁ h₁ ↦ Finset.sum_eq_zero fun F'₂ _ ↦ ?_
      have hB1 : B F'₁ = ∅ := Finset.card_eq_zero.mp ((card_subgraphEdgeFinset_of_mem h₁).trans he0)
      rw [hB1, ite_eq_right (by simp)]]
    exact add_nonneg (variance_nonneg _ _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
      ((div_le_one (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hWV))).mpr
        (by exact_mod_cast (Nat.descFactorial_le (Nat.card W)
          (Nat.sub_le (Fintype.card V) (Nat.card W)))))))

/-- **Simplified Janson $\overline{\Delta}$ upper bound**: when `2 * Nat.card W ≤ Fintype.card V`,
$\overline{\Delta} \le \mathrm{Var}_{V, p}(X_F) + (\mathbb{E}[X_F])^2 |V(F)|^2 / (|V| - |V(F)|)$. -/
theorem jansonDeltaBar_copySubgraphs_le_sq_div {V W : Type*} [Fintype V] [Finite W]
    (p : unitInterval) (F : SimpleGraph W) (hWV : 2 * Nat.card W ≤ Fintype.card V) :
    jansonDeltaBar (Sym2.diagSetᶜ : Set (Sym2 V)) p (copySubgraphs V F) subgraphEdgeFinset ≤
      Var[fun G : SimpleGraph V ↦ (G.copyCount F : ℝ); G(V, p)] +
        (∫ G, (G.copyCount F : ℝ) ∂G(V, p)) ^ 2 *
          (Nat.card W : ℝ) ^ 2 / ((Fintype.card V : ℝ) - (Nat.card W : ℝ)) := by
  refine (jansonDeltaBar_copySubgraphs_le p F (by omega)).trans ?_; rw [mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (one_sub_descFactorial_div_le hWV)
    (sq_nonneg _))

/-- **Janson–Riordan–Warnke lower-tail inequality for subgraph copy counts** in terms of
`jansonDeltaBar`. -/
theorem binomialRandom_real_copyCount_le_janson_deltabar {V W : Type*} [Fintype V]
    (p : unitInterval) (F : SimpleGraph W)
    (hΔ : 0 < jansonDeltaBar (Sym2.diagSetᶜ : Set (Sym2 V)) p (copySubgraphs V F)
      subgraphEdgeFinset) {γ : ℝ} (hγ : 0 ≤ γ) :
    (G(V, p)).real {G : SimpleGraph V |
        (G.copyCount F : ℝ) ≤ (1 - γ) * ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)} ≤
      Real.exp (-(γ * ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)) ^ 2 /
        (2 * jansonDeltaBar (Sym2.diagSetᶜ : Set (Sym2 V)) p (copySubgraphs V F)
          subgraphEdgeFinset)) := by
  let s := copySubgraphs V F; let B := subgraphEdgeFinset (V := V)
  let E := ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)
  have hE : E = jansonMean (Sym2.diagSetᶜ : Set (Sym2 V)) p s B :=
    integral_copyCount_eq_jansonMean p F
  have hpre : fromEdgeSet ⁻¹' {G : SimpleGraph V | (G.copyCount F : ℝ) ≤ (1 - γ) * E} =
      {S : Set (Sym2 V) |
        jansonCount s B S ≤ (1 - γ) * jansonMean (Sym2.diagSetᶜ : Set (Sym2 V)) p s B} := by
    ext S; simp [fromEdgeSet_copyCount_eq_jansonCount, hE]; dsimp [s, B]; rfl
  change (G(V, p)).real {G : SimpleGraph V | (G.copyCount F : ℝ) ≤ (1 - γ) * E} ≤
    Real.exp (-(γ * E) ^ 2 / (2 * jansonDeltaBar (Sym2.diagSetᶜ : Set (Sym2 V)) p s B))
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_def, measureReal_def,
    Measure.map_apply measurable_fromEdgeSet (Set.toFinite _).measurableSet, hpre,
    ← measureReal_def, hE]
  exact janson_lower_tail_one_sub_mul_le (Sym2.diagSetᶜ : Set (Sym2 V)) p s B hΔ hγ

/-- **Janson lower-tail inequality for subgraph copy counts in `G(V, p)`**. -/
theorem binomialRandom_real_copyCount_le_janson {V W : Type*} [Fintype V] [Finite W]
    (p : unitInterval) (F : SimpleGraph W) (hWV : 2 * Nat.card W ≤ Fintype.card V)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (G(V, p)).real {G : SimpleGraph V |
        (G.copyCount F : ℝ) ≤ (1 - γ) * ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)} ≤
      Real.exp (-(γ * ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)) ^ 2 /
        (2 * (Var[fun G : SimpleGraph V ↦ (G.copyCount F : ℝ); G(V, p)] +
          (∫ G', (G'.copyCount F : ℝ) ∂G(V, p)) ^ 2 *
            (Nat.card W : ℝ) ^ 2 / ((Fintype.card V : ℝ) - (Nat.card W : ℝ))))) := by
  classical
  cases nonempty_fintype W
  by_cases hF : F.edgeSet.Nonempty
  · rcases eq_or_lt_of_le p.property.1 with hp0 | hp_pos
    · rw [show p = 0 from Subtype.ext hp0.symm, show ∫ G', (G'.copyCount F : ℝ) ∂G(V, 0) = 0 by
        rw [integral_copyCount_binomialRandom]
        simp [((Set.ncard_pos (Set.toFinite F.edgeSet)).mpr hF).ne']]
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero]; exact measureReal_le_one
    · have hΔ_pos : 0 < jansonDeltaBar (Sym2.diagSetᶜ : Set (Sym2 V)) p (copySubgraphs V F)
          subgraphEdgeFinset := by
        refine (show 0 < jansonMean (Sym2.diagSetᶜ : Set (Sym2 V)) p (copySubgraphs V F)
            subgraphEdgeFinset by rw [← integral_copyCount_eq_jansonMean]; exact
              integral_copyCount_binomialRandom_pos hp_pos F (by omega)).trans_le
          (jansonMean_le_jansonDeltaBar _ p fun F' hF' ↦ by
            rw [← Finset.card_pos, card_subgraphEdgeFinset_of_mem hF']
            exact (Set.ncard_pos (Set.toFinite F.edgeSet)).mpr hF)
      refine (binomialRandom_real_copyCount_le_janson_deltabar p F hΔ_pos hγ).trans ?_
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (jansonDeltaBar_copySubgraphs_le_sq_div p F hWV) (by norm_num))
  · have hFe := Set.not_nonempty_iff_eq_empty.mp hF
    have he0 : F.edgeSet.ncard = 0 := by rw [hFe, Set.ncard_empty]
    have hconst : ∀ G : SimpleGraph V, (G.copyCount F : ℝ) = #(copySubgraphs V F) := fun G ↦ by
      rw [copyCount_eq_jansonCount, jansonCount_def, Finset.sum_congr rfl fun F' hF' ↦ by
        rw [Finset.card_eq_zero.mp ((card_subgraphEdgeFinset_of_mem hF').trans he0),
          subsetIndicator_def, Finset.coe_empty, ite_eq_left (Set.empty_subset _)],
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hE_eq : ∫ G', (G'.copyCount F : ℝ) ∂G(V, p) = #(copySubgraphs V F) := by
      simp_rw [hconst, integral_const, probReal_univ, one_smul]
    by_cases hγ0 : γ = 0
    · subst hγ0; simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_div, Real.exp_zero]; exact measureReal_le_one
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
      obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
        (by simpa [Nat.card_eq_fintype_card] using (by omega : Nat.card W ≤ Fintype.card V) :
          Fintype.card W ≤ Fintype.card V)
      have hs_pos : (0 : ℝ) < #(copySubgraphs V F) := by exact_mod_cast (by
        rw [card_copySubgraphs_eq, copyCount_pos]; exact ⟨⟨⟨emb, fun huv ↦ by
          simp [edgeSet_eq_empty.mp hFe] at huv⟩, emb.injective⟩⟩ : 0 < #(copySubgraphs V F))
      rw [show {G : SimpleGraph V | (G.copyCount F : ℝ) ≤ (1 - γ) * ∫ G', (G'.copyCount F : ℝ)
          ∂G(V, p)} = ∅ by ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, hconst G, hE_eq]; nlinarith, measureReal_empty]
      exact (Real.exp_pos _).le

/-- **Scale-invariant $\Phi_F$ form of the Janson lower-tail inequality** for subgraph copy
counts. -/
theorem binomialRandom_real_copyCount_le_janson_subgraphPhi {V W : Type*} [Fintype V] [Finite W]
    (p : unitInterval) (hp : 0 < (p : ℝ)) {F : SimpleGraph W} (hF : F.edgeSet.Nonempty)
    (hWV : 2 * Nat.card W ≤ Fintype.card V) {γ : ℝ} (hγ : 0 ≤ γ) :
    (G(V, p)).real {G : SimpleGraph V |
        (G.copyCount F : ℝ) ≤ (1 - γ) * ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)} ≤
      Real.exp (-γ ^ 2 / (2 * (subgraphVarianceIntegralConst F /
        subgraphPhi F (Fintype.card V) (p : ℝ) +
          (Nat.card W : ℝ) ^ 2 / ((Fintype.card V : ℝ) - (Nat.card W : ℝ))))) := by
  have hW2 := two_le_natCard_of_edgeSet_nonempty hF
  have hE_pos := integral_copyCount_binomialRandom_pos (V := V) hp F (by omega)
  set E := ∫ G', (G'.copyCount F : ℝ) ∂G(V, p)
  set D : ℝ := subgraphVarianceIntegralConst F / subgraphPhi F (Fintype.card V) (p : ℝ) +
    (Nat.card W : ℝ) ^ 2 / ((Fintype.card V : ℝ) - (Nat.card W : ℝ))
  have hnv_pos : (0 : ℝ) < (Fintype.card V : ℝ) - (Nat.card W : ℝ) :=
    sub_pos.mpr (by exact_mod_cast (by omega : Nat.card W < Fintype.card V))
  have hPhi_pos := subgraphPhi_pos hF (by omega : 0 < Fintype.card V) hp
  have hC_pos : 0 < D := by dsimp [D]; positivity [subgraphVarianceIntegralConst_pos hF]
  have hden_le : Var[fun G : SimpleGraph V ↦ (G.copyCount F : ℝ); G(V, p)] +
      E ^ 2 * (Nat.card W : ℝ) ^ 2 / ((Fintype.card V : ℝ) - (Nat.card W : ℝ)) ≤ E ^ 2 * D :=
    (add_le_add (variance_copyCount_binomialRandom_le_integral_sq (V := V) hF (by omega) p)
      le_rfl).trans_eq (by dsimp [D]; ring)
  have hden_pos : 0 < Var[fun G : SimpleGraph V ↦ (G.copyCount F : ℝ); G(V, p)] +
      E ^ 2 * (Nat.card W : ℝ) ^ 2 / ((Fintype.card V : ℝ) - (Nat.card W : ℝ)) := by
    have := variance_nonneg (fun G : SimpleGraph V ↦ (G.copyCount F : ℝ)) G(V, p); positivity
  refine (binomialRandom_real_copyCount_le_janson p F hWV hγ).trans ?_
  rw [Real.exp_le_exp, show -γ ^ 2 / (2 * D) = -(γ * E) ^ 2 / (2 * (E ^ 2 * D)) by
      field_simp [hE_pos.ne', hC_pos.ne'], neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

end SubgraphVarianceAndJanson

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 3` -/

section FinThreeWitnesses

private lemma edgeSet_ncard_completeGraph_fin_three :
    (completeGraph (Fin 3)).edgeSet.ncard = 3 := by
  change (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3; rw [ncard_edgeSet_top_eq]; decide

/-- The triangle $K_3 = \mathrm{completeGraph}\;(\mathrm{Fin}\;3)$ is density-balanced. -/
theorem isDensityBalanced_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsDensityBalanced := isDensityBalanced_top

/-- Exact formula $\Phi_{K_3}(n, p) = \min(n^2 p,\, n^3 p^3)$ for $p \in [0, 1]$. -/
theorem subgraphPhi_completeGraph_fin_three (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    subgraphPhi (completeGraph (Fin 3)) n p = min ((n : ℝ) ^ 2 * p) ((n : ℝ) ^ 3 * p ^ 3) := by
  have hK3_ne : (completeGraph (Fin 3)).edgeSet.Nonempty :=
    ⟨s(0, 1), (mem_edgeSet _).mpr (by decide)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine le_antisymm ?_ (by simpa using subgraphPhi_nonneg (completeGraph (Fin 3)) 0 hp0)
    simpa [Subgraph.verts_top, Set.ncard_univ] using subgraphPhi_le_subgraph
      (H := (⊤ : (completeGraph (Fin 3)).Subgraph))
      (by simpa [Subgraph.edgeSet_top] using hK3_ne) 0 p
  · refine le_antisymm (le_min ?_ ?_) ((le_subgraphPhi_iff hK3_ne n p _).mpr fun H hH ↦ ?_)
    · let H₁ := (completeGraph (Fin 3)).subgraphOfAdj (by decide : (completeGraph (Fin 3)).Adj 0 1)
      have hv : H₁.verts.ncard = 2 := by
        rw [show H₁.verts = {0, 1} from rfl, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
      have he : H₁.edgeSet.ncard = 1 := by
        rw [show H₁.edgeSet = {s(0, 1)} by ext e; induction e using Sym2.ind with | _ a b =>
          simp [H₁], Set.ncard_singleton]
      simpa [hv, he] using subgraphPhi_le_subgraph (H := H₁) ⟨s(0, 1), by simp [H₁]⟩ n p
    · have hle := subgraphPhi_le_subgraph (H := (⊤ : (completeGraph (Fin 3)).Subgraph))
        (by simpa [Subgraph.edgeSet_top] using hK3_ne) n p
      rw [Subgraph.verts_top, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
        Subgraph.edgeSet_top] at hle
      change subgraphPhi (completeGraph (Fin 3)) n p ≤
        (n : ℝ) ^ 3 * p ^ (completeGraph (Fin 3)).edgeSet.ncard at hle
      rwa [edgeSet_ncard_completeGraph_fin_three] at hle
    · have hv2 := two_le_ncard_verts_of_edgeSet_nonempty hH
      have hv3 : H.verts.ncard ≤ 3 := by simpa using ncard_verts_subgraph_le H
      have he1 : 1 ≤ H.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hH
      have he3 := (ncard_edgeSet_subgraph_le H).trans_eq edgeSet_ncard_completeGraph_fin_three
      rcases (by omega : H.verts.ncard = 2 ∨ H.verts.ncard = 3) with hv | hv
      · obtain ⟨a, b, _, hverts⟩ := Set.ncard_eq_two.mp hv
        have hsub : H.edgeSet ⊆ {s(a, b)} := fun e he ↦ by
          induction e using Sym2.ind with | _ u v =>
          have hadj : H.Adj u v := (Subgraph.mem_edgeSet (G' := H)).mp he
          have hu : u = a ∨ u = b := by simpa [hverts] using hadj.fst_mem
          have hv' : v = a ∨ v = b := by simpa [hverts] using hadj.snd_mem
          rcases hu with rfl | rfl <;> rcases hv' with rfl | rfl <;>
            first | exact absurd rfl hadj.ne | simp [Sym2.eq_swap]
        have he_le1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
        rw [hv, show H.edgeSet.ncard = 1 by omega, pow_one]; exact min_le_left _ _
      · rw [hv]; exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hp0 hp1 he3) (pow_nonneg (Nat.cast_nonneg n) _))

private lemma copySubgraphs_completeGraph_fin_three :
    copySubgraphs (Fin 3) (completeGraph (Fin 3)) = {⊤} := by
  classical
  ext F'; simp only [mem_copySubgraphs, Finset.mem_singleton]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨(Subgraph.topIso (G := (⊤ : SimpleGraph (Fin 3)))).symm⟩⟩
  have hv : F'.verts = Set.univ := by
    rw [← Set.Finite.coe_toFinset F'.verts.toFinite,
      Finset.eq_univ_of_card F'.verts.toFinite.toFinset (by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq,
          Nat.card_congr e.toEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_fin]),
      Finset.coe_univ]
  have he : F'.edgeSet = (⊤ : SimpleGraph (Fin 3)).edgeSet := Set.eq_of_subset_of_ncard_le
    F'.edgeSet_subset (by rw [edgeSet_ncard_completeGraph_fin_three, ← ncard_edgeSet_subgraph_coe,
      ← iso_ncard_edgeSet_eq e]; exact edgeSet_ncard_completeGraph_fin_three.ge) (Set.toFinite _)
  exact Subgraph.ext hv (funext fun _ ↦ funext fun _ ↦ propext ⟨fun h ↦ F'.adj_sub h,
    fun h ↦ (Subgraph.mem_edgeSet (G' := F')).mp (he ▸ (mem_edgeSet _).mpr h)⟩)

private lemma copyCount_completeGraph_fin_three_eq_indicator (G : SimpleGraph (Fin 3)) :
    (G.copyCount (completeGraph (Fin 3)) : ℝ) =
      ({(⊤ : SimpleGraph (Fin 3))} : Set (SimpleGraph (Fin 3))).indicator
        (1 : SimpleGraph (Fin 3) → ℝ) G := by
  by_cases hG : G = ⊤
  · subst hG; simp [← card_copySubgraphs_eq, copySubgraphs_completeGraph_fin_three]
  · have hcc0 : G.copyCount (completeGraph (Fin 3)) = 0 := by
      by_contra hpos
      obtain ⟨G', ⟨iso⟩⟩ := isContained_iff_exists_iso_subgraph.mp
        (copyCount_pos.mp (Nat.pos_of_ne_zero hpos))
      have heG' : G'.edgeSet.ncard = 3 := (ncard_edgeSet_subgraph_coe G').symm.trans
        ((iso_ncard_edgeSet_eq iso).symm.trans edgeSet_ncard_completeGraph_fin_three)
      exact hG (edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le (edgeSet_mono le_top)
        (edgeSet_ncard_completeGraph_fin_three.trans_le (heG'.symm.trans_le
          (Set.ncard_le_ncard G'.edgeSet_subset (Set.toFinite _)))) (Set.toFinite _)))
    simp [hcc0, hG]

/-- Concrete `[Nontrivial]` witness on `Fin 3` and `Fin 6` for balancedness, $\Psi_{K_3}$,
$\Phi_{K_3}$, exact variance, `jansonDeltaBar`, and Janson lower-tail decay at $p = 1/2$. -/
theorem exists_nontrivial_subgraphVariance_fin_three_witness :
    Nontrivial (SimpleGraph (Fin 3)) ∧ (completeGraph (Fin 3)).IsDensityBalanced ∧
    subgraphPsi (completeGraph (Fin 3)) 3 (1 / 2) = 27 / 8 ∧
    subgraphPhi (completeGraph (Fin 3)) 3 (1 / 2) = 27 / 8 ∧
    subgraphPhi (completeGraph (Fin 3)) 6 (1 / 2) = 18 ∧
    ∃ p : unitInterval, (p : ℝ) = 1 / 2 ∧
      ∫ G, (G.copyCount (completeGraph (Fin 3)) : ℝ) ∂G(Fin 3, p) = 1 / 8 ∧
      Var[fun G : SimpleGraph (Fin 3) ↦ (G.copyCount (completeGraph (Fin 3)) : ℝ);
        G(Fin 3, p)] = 7 / 64 ∧
      jansonDeltaBar (Sym2.diagSetᶜ : Set (Sym2 (Fin 3))) p
        (copySubgraphs (Fin 3) (completeGraph (Fin 3))) subgraphEdgeFinset = 1 / 8 ∧
      (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) |
        (G.copyCount (completeGraph (Fin 3)) : ℝ) ≤ 0} = 7 / 8 ∧
      (G(Fin 6, p)).real {G : SimpleGraph (Fin 6) |
        (G.copyCount (completeGraph (Fin 3)) : ℝ) ≤ 0} < 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have heK3 := edgeSet_ncard_completeGraph_fin_three
  have hP : (G(Fin 3, half)).real {(⊤ : SimpleGraph (Fin 3))} = 1 / 8 := by
    rw [binomialRandom_real_singleton, heK3, Fintype.card_fin, show (3 : ℕ).choose 2 = 3 by decide,
      Nat.sub_self, pow_zero, mul_one]; norm_num [half]
  set ind := ({(⊤ : SimpleGraph (Fin 3))} : Set (SimpleGraph (Fin 3))).indicator
    (1 : SimpleGraph (Fin 3) → ℝ)
  have hfun : (fun G : SimpleGraph (Fin 3) ↦ (G.copyCount (completeGraph (Fin 3)) : ℝ)) = ind :=
    funext copyCount_completeGraph_fin_three_eq_indicator
  refine ⟨⟨⟨⊥, ⊤, fun h ↦ ((show (⊥ : SimpleGraph (Fin 3)).Adj 0 1 ↔
      (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by rw [h]).mpr (by decide)).elim⟩⟩,
    isDensityBalanced_completeGraph_fin_three, ?_, ?_, ?_, half, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [subgraphPsi_def, heK3, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  · rw [subgraphPhi_completeGraph_fin_three 3 (by norm_num) (by norm_num)]; norm_num
  · rw [subgraphPhi_completeGraph_fin_three 6 (by norm_num) (by norm_num)]; norm_num
  · rw [hfun, integral_indicator_one (Set.finite_singleton _).measurableSet, hP]
  · rw [hfun, variance_eq_sub MemLp.of_discrete, show ind ^ 2 = ind by
        ext G; rw [Pi.pow_apply]; by_cases h : G = ⊤ <;> simp [ind, h],
      integral_indicator_one (Set.finite_singleton _).measurableSet, hP]; norm_num
  · have htop_mem : (⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph) ∈
        copySubgraphs (Fin 3) (completeGraph (Fin 3)) :=
      by rw [copySubgraphs_completeGraph_fin_three]; simp
    rw [jansonDeltaBar_eq_sum_pow half (fun F' _ ↦ subgraphEdgeFinset_subset_compl_diagSet F'),
      copySubgraphs_completeGraph_fin_three, Finset.sum_singleton, Finset.sum_singleton,
      ite_eq_left (show ¬ Disjoint (subgraphEdgeFinset (⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph))
        (subgraphEdgeFinset (⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph)) by
        rw [Finset.disjoint_self_iff_empty, ← ne_eq, Finset.ne_empty_iff_nonempty,
          ← Finset.card_pos, card_subgraphEdgeFinset_of_mem htop_mem, heK3]; decide),
      Finset.union_self, card_subgraphEdgeFinset_of_mem htop_mem, heK3]; norm_num [half]
  · rw [show {G : SimpleGraph (Fin 3) | (G.copyCount (completeGraph (Fin 3)) : ℝ) ≤ 0} =
        ({(⊤ : SimpleGraph (Fin 3))} : Set (SimpleGraph (Fin 3)))ᶜ by
        ext G; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [copyCount_completeGraph_fin_three_eq_indicator]; by_cases hG : G = ⊤ <;> simp [hG],
      probReal_compl_eq_one_sub (Set.finite_singleton _).measurableSet, hP]; norm_num
  · have hWV : 2 * Nat.card (Fin 3) ≤ Fintype.card (Fin 6) := by simp
    have hE_pos := integral_copyCount_binomialRandom_pos (V := Fin 6) (p := half)
      (by norm_num [half]) (completeGraph (Fin 3)) (by omega)
    have hden_pos : 0 < 2 * (Var[fun G : SimpleGraph (Fin 6) ↦
          (G.copyCount (completeGraph (Fin 3)) : ℝ); G(Fin 6, half)] +
        (∫ G', (G'.copyCount (completeGraph (Fin 3)) : ℝ) ∂G(Fin 6, half)) ^ 2 *
          (Nat.card (Fin 3) : ℝ) ^ 2 / ((Fintype.card (Fin 6) : ℝ) - (Nat.card (Fin 3) : ℝ))) := by
      have hv := variance_nonneg (fun G : SimpleGraph (Fin 6) ↦
        (G.copyCount (completeGraph (Fin 3)) : ℝ)) G(Fin 6, half)
      have hdv : (Nat.card (Fin 3) : ℝ) ^ 2 /
          ((Fintype.card (Fin 6) : ℝ) - (Nat.card (Fin 3) : ℝ)) = 3 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]; norm_num
      rw [mul_div_assoc, hdv]; have := sq_pos_of_pos hE_pos; linarith
    have hlt := binomialRandom_real_copyCount_le_janson (V := Fin 6) half (completeGraph (Fin 3))
      hWV zero_le_one
    simp only [sub_self, zero_mul] at hlt; refine hlt.trans_lt ?_
    rw [Real.exp_lt_one_iff, neg_div, neg_lt_zero, one_mul]
    exact div_pos (sq_pos_of_pos hE_pos) hden_pos

end FinThreeWitnesses
end SimpleGraph
