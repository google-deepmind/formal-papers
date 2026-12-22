module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import PaperLib.Probability.Distributions.PoissonInverseMoments

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Edge Independence, Poisson–Binomial Inverse Moments, and Walk-Sequence Bounds

This module develops three reusable tools on top of `SimpleGraph.inhomogeneousRandomMeasure` and
`ProbabilityTheory.poissonMeasure`:

1. **Product factorization over disjoint edge sets**: the canonical equivalence
   `SimpleGraph.equivNonDiagBool` between `SimpleGraph V` and Boolean assignments on
   `SimpleGraph.nonDiagSym2Finset V`, product expectations of coordinate-wise edge functionals,
   the exact probability generating function of `(G.edgeSet ∩ S).ncard`, and expectation
   factorization for observables supported on disjoint (or pairwise disjoint) non-diagonal edge
   sets.
2. **Poisson–binomial inverse moment inequalities**: upper and lower bounds for shifted inverse
   moments of `X_S(G) = (G.edgeSet ∩ S).ncard` under `inhomogeneousRandomMeasure V p` with mean
   `μ = ∑ e ∈ S, (p e : ℝ)`:
   - `E[(X_S + 1)⁻¹] ≤ (1 - exp (-μ)) / μ` and `(μ + 1)⁻¹ ≤ E[(X_S + 1)⁻¹]`,
   - `E[(X_S + 2)⁻¹] ≤ (μ - 1 + exp (-μ)) / μ ^ 2`,
   - `E[(√(X_S + 1))⁻¹] ≤ √((1 - exp (-μ)) / μ)`,
   - exact Poisson comparison `E[(X_S + 1)⁻ᵏ] ≤ E[(Po(μ) + 1)⁻ᵏ]` and its square-root
     consequence for every `k ≥ 1`.
3. **Finite walk-sequence combinatorics**: vertex and edge finsets `SimpleGraph.walkVertexFinset`
   and `SimpleGraph.walkEdgeFinset` of a finite sequence `v : Fin (r + 1) → α`, the tree-span
   bound `|V(v)| ≤ |E(v)| + 1`, and the closed-tree double-traversal bound `2 * |E(v)| ≤ r`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SimpleGraph.equivNonDiagBool`, `SimpleGraph.equivNonDiagBool_apply`,
  `SimpleGraph.equivNonDiagBool_eq_true_iff`,
  `SimpleGraph.mem_edgeSet_equivNonDiagBool_symm_iff`,
  `SimpleGraph.integral_prod_edgeFun_inhomogeneousRandomMeasure`,
  `SimpleGraph.integral_pow_ncard_edgeSet_inter_inhomogeneousRandomMeasure`,
  `SimpleGraph.integral_mul_of_disjoint_edgeSupport`,
  `SimpleGraph.integral_finset_prod_of_pairwise_disjoint_edgeSupport`.
- `SimpleGraph.integral_inv_add_one_ncard_le`,
  `SimpleGraph.integral_inv_add_two_ncard_le`,
  `SimpleGraph.integral_inv_add_two_ncard_le_inv_sub`,
  `SimpleGraph.integral_inv_sqrt_add_one_ncard_le`,
  `SimpleGraph.inv_add_one_le_integral_inv_add_one_ncard`,
  `SimpleGraph.integral_inv_add_one_pow_ncard_le_poisson`,
  `SimpleGraph.integral_inv_sqrt_add_one_pow_ncard_le_poisson`.
- `SimpleGraph.walkVertexFinset`, `SimpleGraph.walkVertexFinset_def`,
  `SimpleGraph.mem_walkVertexFinset_iff`,
  `SimpleGraph.walkEdgeFinset`, `SimpleGraph.walkEdgeFinset_def`,
  `SimpleGraph.mem_walkEdgeFinset_iff`,
  `SimpleGraph.card_walkVertexFinset_le_card_walkEdgeFinset_add_one`,
  `SimpleGraph.two_mul_card_walkEdgeFinset_le_of_closed_tree`.

## Formalization notes

None.

## References

* Jonathan Rubin, Sahil Loomba, Nick S. Jones, *Limits of message passing for node
  classification: How class-bottlenecks restrict signal-to-noise ratio*, arXiv:2508.17822 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal Finset Nat NNReal

/-! ### 1. Product factorization over disjoint edge sets -/

section EdgeIndependence

/-- Canonical equivalence between simple graphs on a finite vertex type `V` and Boolean edge
indicators on `nonDiagSym2Finset V`. -/
noncomputable def equivNonDiagBool (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (nonDiagSym2Finset V → Bool) where
  toFun G e := @decide (e.val ∈ G.edgeSet) (Classical.propDecidable _)
  invFun b := fromEdgeSet {e : Sym2 V | ∃ h : e ∈ nonDiagSym2Finset V, b ⟨e, h⟩ = true}
  left_inv G := by
    classical
    ext u v
    simp only [fromEdgeSet_adj, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hb⟩, _⟩
      exact (SimpleGraph.mem_edgeSet (G := G)).mp (of_decide_eq_true hb)
    · intro huv
      have hne : u ≠ v := G.ne_of_adj huv
      have hnd : s(u, v) ∈ nonDiagSym2Finset V :=
        mem_nonDiagSym2Finset_iff.mpr (by simpa using hne)
      exact ⟨⟨hnd, decide_eq_true ((SimpleGraph.mem_edgeSet (G := G)).mpr huv)⟩, hne⟩
  right_inv b := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have hne : u ≠ v := by simpa [mem_nonDiagSym2Finset_iff] using he
    cases hb : b ⟨s(u, v), he⟩
    · simp only [decide_eq_false_iff_not, mem_edgeSet, fromEdgeSet_adj, Set.mem_ofPred_eq, not_and]
      rintro ⟨_, htrue⟩ _
      rw [hb] at htrue
      exact Bool.false_ne_true htrue
    · simp only [decide_eq_true_eq, mem_edgeSet, fromEdgeSet_adj, Set.mem_ofPred_eq]
      exact ⟨⟨he, hb⟩, hne⟩

/-- Forward evaluation of `SimpleGraph.equivNonDiagBool` with an arbitrary decidability instance. -/
@[simp]
theorem equivNonDiagBool_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : nonDiagSym2Finset V) [Decidable (e.val ∈ G.edgeSet)] :
    equivNonDiagBool V G e = decide (e.val ∈ G.edgeSet) := by
  change @decide (e.val ∈ G.edgeSet) (Classical.propDecidable _) = decide (e.val ∈ G.edgeSet)
  by_cases h : e.val ∈ G.edgeSet <;> simp [h]

/-- Membership characterization of `SimpleGraph.equivNonDiagBool`. -/
@[simp]
theorem equivNonDiagBool_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : nonDiagSym2Finset V) :
    equivNonDiagBool V G e = true ↔ e.val ∈ G.edgeSet := by
  classical
  simp [equivNonDiagBool_apply]

/-- Edge-set membership characterization for the inverse of `SimpleGraph.equivNonDiagBool`. -/
@[simp]
theorem mem_edgeSet_equivNonDiagBool_symm_iff {V : Type*} [Fintype V] [DecidableEq V]
    (b : nonDiagSym2Finset V → Bool) {e : Sym2 V} (he : e ∈ nonDiagSym2Finset V) :
    e ∈ ((equivNonDiagBool V).symm b).edgeSet ↔ b ⟨e, he⟩ = true := by
  rw [← equivNonDiagBool_eq_true_iff ((equivNonDiagBool V).symm b) ⟨e, he⟩,
    Equiv.apply_symm_apply]

/-- Expectation of a product of coordinate-wise edge functionals under
`inhomogeneousRandomMeasure V p`. -/
theorem integral_prod_edgeFun_inhomogeneousRandomMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (w : Sym2 V → Bool → ℝ) :
    ∫ G, (∏ e ∈ nonDiagSym2Finset V,
        w e (@decide (e ∈ G.edgeSet) (Classical.propDecidable _)))
        ∂(inhomogeneousRandomMeasure V p) =
      ∏ e ∈ nonDiagSym2Finset V, ((p e : ℝ) * w e true + (1 - (p e : ℝ)) * w e false) := by
  classical
  rw [integral_inhomogeneousRandomMeasure]
  let f : nonDiagSym2Finset V → Bool → ℝ := fun e b ↦
    if b then (p e.val : ℝ) * w e.val true else (1 - (p e.val : ℝ)) * w e.val false
  have hterm : ∀ G : SimpleGraph V,
      inhomogeneousWeight p G *
          (∏ e ∈ nonDiagSym2Finset V, w e (@decide (e ∈ G.edgeSet) (Classical.propDecidable _))) =
        ∏ e : nonDiagSym2Finset V, f e (equivNonDiagBool V G e) := by
    intro G
    rw [inhomogeneousWeight_def, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [equivNonDiagBool_apply]
    by_cases h : e.val ∈ G.edgeSet <;> simp [f, h]
  rw [Finset.sum_congr rfl fun G _ ↦ hterm G]
  rw [Fintype.sum_equiv (equivNonDiagBool V) _ (fun b ↦ ∏ e : nonDiagSym2Finset V, f e (b e))
    (fun _ ↦ rfl), ← Fintype.prod_sum]
  simp_rw [Fintype.sum_bool]
  simpa [f] using Finset.prod_coe_sort (nonDiagSym2Finset V)
    (fun e ↦ (p e : ℝ) * w e true + (1 - (p e : ℝ)) * w e false)

/-- Exact probability generating function of the edge count `(G.edgeSet ∩ S).ncard` inside a
finset `S` of non-diagonal pairs under `inhomogeneousRandomMeasure V p`. -/
theorem integral_pow_ncard_edgeSet_inter_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) (t : ℝ) :
    ∫ G, t ^ (G.edgeSet ∩ (S : Set (Sym2 V))).ncard ∂(inhomogeneousRandomMeasure V p) =
      ∏ e ∈ S, (1 - (p e : ℝ) * (1 - t)) := by
  classical
  let w : Sym2 V → Bool → ℝ := fun e b ↦ if e ∈ S then (if b then t else 1) else 1
  have hSsub : S ⊆ nonDiagSym2Finset V := fun e he ↦ mem_nonDiagSym2Finset_iff.mpr (hS e he)
  have hpoint : ∀ G : SimpleGraph V,
      t ^ (G.edgeSet ∩ (S : Set (Sym2 V))).ncard =
        ∏ e ∈ nonDiagSym2Finset V,
          w e (@decide (e ∈ G.edgeSet) (Classical.propDecidable _)) := by
    intro G
    have hinter : G.edgeSet ∩ (S : Set (Sym2 V)) =
        ((S.filter (· ∈ G.edgeSet) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e; simp [and_comm]
    rw [hinter, Set.ncard_coe_finset, ← Finset.prod_subset hSsub]
    · have hprodS :
          ∏ e ∈ S, w e (@decide (e ∈ G.edgeSet) (Classical.propDecidable _)) =
            ∏ e ∈ S, if e ∈ G.edgeSet then t else 1 :=
        Finset.prod_congr rfl fun e he ↦ by by_cases h : e ∈ G.edgeSet <;> simp [w, he, h]
      rw [hprodS, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    · intro e _ heS
      simp [w, heS]
  simp_rw [hpoint]
  rw [integral_prod_edgeFun_inhomogeneousRandomMeasure, ← Finset.prod_subset hSsub]
  · refine Finset.prod_congr rfl fun e he ↦ ?_
    simp only [w, he, ↓reduceIte, Bool.false_eq_true]
    ring
  · intro e _ heS
    simp only [w, heS, ↓reduceIte]
    ring

private def splitBoolEquiv {α : Type*} [DecidableEq α] (N A : Finset α) (hsub : A ⊆ N) :
    (N → Bool) ≃ (A → Bool) × ((N \ A : Finset α) → Bool) where
  toFun b := (fun e ↦ b ⟨e.val, hsub e.property⟩, fun e ↦ b ⟨e.val,
      (Finset.mem_sdiff.mp e.property).1⟩)
  invFun p e := if h : e.val ∈ A then p.1 ⟨e.val, h⟩ else p.2 ⟨e.val, Finset.mem_sdiff.mpr
      ⟨e.property, h⟩⟩
  left_inv b := by
    funext ⟨e, he⟩
    by_cases h : e ∈ A <;> simp [h]
  right_inv p := by
    ext ⟨e, he⟩
    · simp [he]
    · simp [(Finset.mem_sdiff.mp he).2]

/-- Expectation of a product of two graph observables supported on disjoint non-diagonal edge sets
factors under `inhomogeneousRandomMeasure V p`. -/
theorem integral_mul_of_disjoint_edgeSupport {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {A B : Finset (Sym2 V)}
    (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag) (hdisj : Disjoint A B)
    {f g : SimpleGraph V → ℝ}
    (hf : ∀ G₁ G₂, (∀ e ∈ A, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → f G₁ = f G₂)
    (hg : ∀ G₁ G₂, (∀ e ∈ B, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → g G₁ = g G₂) :
    ∫ G, f G * g G ∂(inhomogeneousRandomMeasure V p) =
      (∫ G, f G ∂(inhomogeneousRandomMeasure V p)) *
        (∫ G, g G ∂(inhomogeneousRandomMeasure V p)) := by
  classical
  let N := nonDiagSym2Finset V
  have hAsub : A ⊆ N := fun e he ↦ mem_nonDiagSym2Finset_iff.mpr (hA e he)
  have hBsub : B ⊆ N \ A := fun e he ↦
    Finset.mem_sdiff.mpr
      ⟨mem_nonDiagSym2Finset_iff.mpr (hB e he), Finset.disjoint_right.mp hdisj he⟩
  let Φ : SimpleGraph V ≃ (A → Bool) × ((N \ A : Finset (Sym2 V)) → Bool) :=
    (equivNonDiagBool V).trans (splitBoolEquiv N A hAsub)
  let gA : A → Bool → ℝ := fun e b ↦ if b then (p e.val : ℝ) else 1 - (p e.val : ℝ)
  let gR : (N \ A : Finset (Sym2 V)) → Bool → ℝ :=
    fun e b ↦ if b then (p e.val : ℝ) else 1 - (p e.val : ℝ)
  let wA : (A → Bool) → ℝ := fun b₁ ↦ ∏ e : A, gA e (b₁ e)
  let wR : ((N \ A : Finset (Sym2 V)) → Bool) → ℝ :=
    fun b₂ ↦ ∏ e : (N \ A : Finset (Sym2 V)), gR e (b₂ e)
  have hsumA : ∑ b₁ : A → Bool, wA b₁ = 1 := by
    change ∑ b₁ : A → Bool, ∏ e : A, gA e (b₁ e) = 1
    rw [← Fintype.prod_sum]
    simp [gA]
  have hsumR : ∑ b₂ : (N \ A : Finset (Sym2 V)) → Bool, wR b₂ = 1 := by
    change ∑ b₂ : (N \ A : Finset (Sym2 V)) → Bool, ∏ e : (N \ A : Finset (Sym2 V)), gR e (b₂ e) = 1
    rw [← Fintype.prod_sum]
    simp [gR]
  have hmemA : ∀ b₁ b₂ (e : Sym2 V) (he : e ∈ A),
      e ∈ (Φ.symm (b₁, b₂)).edgeSet ↔ b₁ ⟨e, he⟩ = true := by
    intro b₁ b₂ e he
    change e ∈ ((equivNonDiagBool V).symm ((splitBoolEquiv N A hAsub).symm (b₁, b₂))).edgeSet ↔ _
    rw [mem_edgeSet_equivNonDiagBool_symm_iff _ (hAsub he)]
    simp [splitBoolEquiv, he]
  have hmemR : ∀ b₁ b₂ (e : Sym2 V) (he : e ∈ N \ A),
      e ∈ (Φ.symm (b₁, b₂)).edgeSet ↔ b₂ ⟨e, he⟩ = true := by
    intro b₁ b₂ e he
    have hmemN : e ∈ N := (Finset.mem_sdiff.mp he).1
    have hnotA : e ∉ A := (Finset.mem_sdiff.mp he).2
    change e ∈ ((equivNonDiagBool V).symm ((splitBoolEquiv N A hAsub).symm (b₁, b₂))).edgeSet ↔ _
    rw [mem_edgeSet_equivNonDiagBool_symm_iff _ hmemN]
    simp [splitBoolEquiv, hnotA]
  have hw_factor : ∀ b₁ b₂, inhomogeneousWeight p (Φ.symm (b₁, b₂)) = wA b₁ * wR b₂ := by
    intro b₁ b₂
    rw [inhomogeneousWeight_def]
    have hunion : A ∪ (N \ A) = N := Finset.union_sdiff_of_subset hAsub
    conv_lhs => rw [show nonDiagSym2Finset V = A ∪ (N \ A) from hunion.symm]
    rw [Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    · rw [← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have he : e.val ∈ (Φ.symm (b₁, b₂)).edgeSet ↔ b₁ e = true := hmemA b₁ b₂ e.val e.property
      by_cases hb : b₁ e = true <;> simp [gA, he, hb]
    · rw [← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have he : e.val ∈ (Φ.symm (b₁, b₂)).edgeSet ↔ b₂ e = true := hmemR b₁ b₂ e.val e.property
      by_cases hb : b₂ e = true <;> simp [gR, he, hb]
  let f' : (A → Bool) → ℝ := fun b₁ ↦ f (Φ.symm (b₁, fun _ ↦ false))
  let g' : ((N \ A : Finset (Sym2 V)) → Bool) → ℝ := fun b₂ ↦ g (Φ.symm (fun _ ↦ false, b₂))
  have hf_eq : ∀ b₁ b₂, f (Φ.symm (b₁, b₂)) = f' b₁ := fun b₁ b₂ ↦
    hf _ _ fun e heA ↦ by rw [hmemA b₁ b₂ e heA, hmemA b₁ _ e heA]
  have hg_eq : ∀ b₁ b₂, g (Φ.symm (b₁, b₂)) = g' b₂ := fun b₁ b₂ ↦
    hg _ _ fun e heB ↦ by rw [hmemR b₁ b₂ e (hBsub heB), hmemR _ b₂ e (hBsub heB)]
  have hint_prod : ∀ (h₁ : (A → Bool) → ℝ) (h₂ : ((N \ A : Finset (Sym2 V)) → Bool) → ℝ),
      ∫ G, h₁ (Φ G).1 * h₂ (Φ G).2 ∂(inhomogeneousRandomMeasure V p) =
        (∑ b₁, wA b₁ * h₁ b₁) * (∑ b₂, wR b₂ * h₂ b₂) := by
    intro h₁ h₂
    rw [integral_inhomogeneousRandomMeasure,
      Fintype.sum_equiv Φ _ (fun q ↦ inhomogeneousWeight p (Φ.symm q) * (h₁ q.1 * h₂ q.2))
        (fun G ↦ by simp),
      Fintype.sum_prod_type]
    simp_rw [hw_factor, show ∀ b₁ b₂, wA b₁ * wR b₂ * (h₁ b₁ * h₂ b₂) =
        (wA b₁ * h₁ b₁) * (wR b₂ * h₂ b₂) from fun _ _ ↦ by ring,
      ← Finset.mul_sum, ← Finset.sum_mul]
  have hfg : ∫ G, f G * g G ∂(inhomogeneousRandomMeasure V p) =
      (∑ b₁, wA b₁ * f' b₁) * (∑ b₂, wR b₂ * g' b₂) := by
    have hcongr : ∀ G : SimpleGraph V, f G * g G = f' (Φ G).1 * g' (Φ G).2 := by
      intro G
      conv_lhs => rw [← Φ.symm_apply_apply G]
      exact congrArg₂ (· * ·) (hf_eq (Φ G).1 (Φ G).2) (hg_eq (Φ G).1 (Φ G).2)
    simp_rw [hcongr]
    exact hint_prod f' g'
  have hf_int : ∫ G, f G ∂(inhomogeneousRandomMeasure V p) = ∑ b₁, wA b₁ * f' b₁ := by
    have hcongr : ∀ G : SimpleGraph V, f G = f' (Φ G).1 * (fun _ ↦ (1 : ℝ)) (Φ G).2 := by
      intro G
      rw [mul_one]
      conv_lhs => rw [← Φ.symm_apply_apply G]
      exact hf_eq (Φ G).1 (Φ G).2
    simp_rw [hcongr]
    rw [hint_prod f' (fun _ ↦ 1)]
    simp [hsumR]
  have hg_int : ∫ G, g G ∂(inhomogeneousRandomMeasure V p) = ∑ b₂, wR b₂ * g' b₂ := by
    have hcongr : ∀ G : SimpleGraph V, g G = (fun _ ↦ (1 : ℝ)) (Φ G).1 * g' (Φ G).2 := by
      intro G
      rw [one_mul]
      conv_lhs => rw [← Φ.symm_apply_apply G]
      exact hg_eq (Φ G).1 (Φ G).2
    simp_rw [hcongr]
    rw [hint_prod (fun _ ↦ 1) g']
    simp [hsumA]
  rw [hfg, hf_int, hg_int]

/-- Expectation of a finite product of graph observables supported on pairwise disjoint non-diagonal
edge sets factors under `inhomogeneousRandomMeasure V p`. -/
theorem integral_finset_prod_of_pairwise_disjoint_edgeSupport {V ι : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (s : Finset ι) (T : ι → Finset (Sym2 V))
    (f : ι → SimpleGraph V → ℝ)
    (hT : ∀ i ∈ s, ∀ e ∈ T i, ¬ e.IsDiag)
    (hdisj : Set.Pairwise (s : Set ι) (fun i j ↦ Disjoint (T i) (T j)))
    (hf : ∀ i ∈ s, ∀ G₁ G₂, (∀ e ∈ T i, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → f i G₁ = f i G₂) :
    ∫ G, (∏ i ∈ s, f i G) ∂(inhomogeneousRandomMeasure V p) =
      ∏ i ∈ s, ∫ G, f i G ∂(inhomogeneousRandomMeasure V p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [integral_const, probReal_univ]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hTa : ∀ e ∈ T a, ¬ e.IsDiag := hT a (Finset.mem_insert_self a s)
    have hTs : ∀ i ∈ s, ∀ e ∈ T i, ¬ e.IsDiag := fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
    have hB : ∀ e ∈ s.biUnion T, ¬ e.IsDiag := fun e he ↦ by
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      exact hTs i hi e hei
    have hdisjAB : Disjoint (T a) (s.biUnion T) :=
      Finset.disjoint_left.mpr fun e heA heB ↦ by
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp heB
        exact Finset.disjoint_left.mp
          (hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi)))
          heA hei
    have hfa : ∀ G₁ G₂, (∀ e ∈ T a, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → f a G₁ = f a G₂ :=
      hf a (Finset.mem_insert_self a s)
    have hfs : ∀ G₁ G₂, (∀ e ∈ s.biUnion T, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
        (∏ i ∈ s, f i G₁) = ∏ i ∈ s, f i G₂ := fun G₁ G₂ hEq ↦
      Finset.prod_congr rfl fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi) G₁ G₂ fun e he ↦
          hEq e (Finset.mem_biUnion.mpr ⟨i, hi, he⟩)
    rw [integral_mul_of_disjoint_edgeSupport p hTa hB hdisjAB hfa hfs,
      ih hTs (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

end EdgeIndependence

/-! ### 2. Poisson–binomial inverse moment inequalities -/

section PoissonBinomialInverseMoments

private lemma sq_integral_le_integral_sq_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (f : SimpleGraph V → ℝ) :
    (∫ G, f G ∂(inhomogeneousRandomMeasure V p)) ^ 2 ≤
      ∫ G, f G ^ 2 ∂(inhomogeneousRandomMeasure V p) := by
  let μ := inhomogeneousRandomMeasure V p
  let c := ∫ G, f G ∂μ
  have hnonneg : 0 ≤ ∫ G, (f G - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun G ↦ (f G - c) ^ 2) = fun G ↦ (f G ^ 2 - (2 * c) * f G) + c ^ 2 := by
    funext G; ring
  rw [hexp, integral_add Integrable.of_finite (integrable_const _),
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ (∫ G, f G ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hnonneg
  nlinarith

private lemma prod_one_sub_mul_le_exp {V : Type*} (p : Sym2 V → unitInterval)
    (S : Finset (Sym2 V)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∏ e ∈ S, (1 - (p e : ℝ) * u) ≤ Real.exp (-(∑ e ∈ S, (p e : ℝ)) * u) := by
  have hle : ∏ e ∈ S, (1 - (p e : ℝ) * u) ≤ ∏ e ∈ S, Real.exp (-(p e : ℝ) * u) := by
    refine Finset.prod_le_prod₀ (fun e _ ↦ ?_) (fun e _ ↦ ?_)
    · nlinarith [(p e).property.1, (p e).property.2]
    · linarith [Real.add_one_le_exp (-(p e : ℝ) * u)]
  refine hle.trans_eq ?_
  rw [← Real.exp_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]

/-- Upper bound `E[(X_S + 1)⁻¹] ≤ (1 - exp (-μ)) / μ` for `X_S(G) = (G.edgeSet ∩ S).ncard`
under `inhomogeneousRandomMeasure V p` when `μ = ∑ e ∈ S, (p e : ℝ) > 0`. -/
theorem integral_inv_add_one_ncard_le {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hμ : 0 < ∑ e ∈ S, (p e : ℝ)) :
    ∫ G, (((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
        ∂(inhomogeneousRandomMeasure V p) ≤
      (1 - Real.exp (-(∑ e ∈ S, (p e : ℝ)))) / (∑ e ∈ S, (p e : ℝ)) := by
  classical
  set μ : ℝ := ∑ e ∈ S, (p e : ℝ)
  have hpoint : ∀ m : ℕ, ((m : ℝ) + 1)⁻¹ = ∫ t in (0 : ℝ)..1, t ^ m := fun m ↦ by
    rw [integral_pow]
    simp [one_div]
  rw [integral_inhomogeneousRandomMeasure]
  simp_rw [hpoint, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun G _ ↦
    ((by fun_prop : Continuous fun t : ℝ ↦
      inhomogeneousWeight p G * t ^ (G.edgeSet ∩ (S : Set (Sym2 V))).ncard).intervalIntegrable
      0 1)]
  have hrew : ∀ t : ℝ,
      ∑ G : SimpleGraph V, inhomogeneousWeight p G * t ^ (G.edgeSet ∩ (S : Set (Sym2 V))).ncard =
        ∏ e ∈ S, (1 - (p e : ℝ) * (1 - t)) := fun t ↦ by
    rw [← integral_inhomogeneousRandomMeasure,
      integral_pow_ncard_edgeSet_inter_inhomogeneousRandomMeasure p hS t]
  simp_rw [hrew]
  have hmono :
      ∫ t in (0 : ℝ)..1, (∏ e ∈ S, (1 - (p e : ℝ) * (1 - t))) ≤
        ∫ t in (0 : ℝ)..1, Real.exp (-μ * (1 - t)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ ↦
        ∏ e ∈ S, (1 - (p e : ℝ) * (1 - t))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-μ * (1 - t))).intervalIntegrable 0 1)
      fun t ht ↦ ?_
    exact prod_one_sub_mul_le_exp p S (sub_nonneg.mpr ht.2) (by linarith [ht.1])
  refine hmono.trans_eq ?_
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.exp (-μ * (1 - x)) / μ) (Real.exp (-μ * (1 - t))) t := by
    intro t _
    have hinner : HasDerivAt (fun x : ℝ ↦ -μ * (1 - x)) μ t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      simpa using h1.const_mul (-μ)
    have h2 := (hinner.exp).div_const μ
    simpa [mul_div_cancel_right₀ _ hμ.ne'] using h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-μ * (1 - t))).intervalIntegrable 0 1)]
  simp [sub_div]

/-- Upper bound `E[(X_S + 2)⁻¹] ≤ (μ - 1 + exp (-μ)) / μ ^ 2` for `X_S(G) = (G.edgeSet ∩ S).ncard`
under `inhomogeneousRandomMeasure V p` when `μ = ∑ e ∈ S, (p e : ℝ) > 0`. -/
theorem integral_inv_add_two_ncard_le {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hμ : 0 < ∑ e ∈ S, (p e : ℝ)) :
    ∫ G, (((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 2)⁻¹
        ∂(inhomogeneousRandomMeasure V p) ≤
      ((∑ e ∈ S, (p e : ℝ)) - 1 + Real.exp (-(∑ e ∈ S, (p e : ℝ)))) /
        (∑ e ∈ S, (p e : ℝ)) ^ 2 := by
  classical
  set μ : ℝ := ∑ e ∈ S, (p e : ℝ)
  have hpoint : ∀ m : ℕ, ((m : ℝ) + 2)⁻¹ = ∫ t in (0 : ℝ)..1, t * t ^ m := fun m ↦ by
    have hpow : (fun t : ℝ ↦ t * t ^ m) = fun t ↦ t ^ (m + 1) := by
      funext t; rw [pow_succ']
    rw [hpow, integral_pow]
    push_cast
    rw [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, one_div]
    ring_nf
  rw [integral_inhomogeneousRandomMeasure]
  simp_rw [hpoint, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun G _ ↦
    ((by fun_prop : Continuous fun t : ℝ ↦
      inhomogeneousWeight p G * (t * t ^ (G.edgeSet ∩ (S : Set (Sym2 V))).ncard)).intervalIntegrable
      0 1)]
  have hrew : ∀ t : ℝ,
      ∑ G : SimpleGraph V,
          inhomogeneousWeight p G * (t * t ^ (G.edgeSet ∩ (S : Set (Sym2 V))).ncard) =
        t * ∏ e ∈ S, (1 - (p e : ℝ) * (1 - t)) := fun t ↦ by
    have hmul : ∀ G : SimpleGraph V,
        inhomogeneousWeight p G * (t * t ^ (G.edgeSet ∩ (S : Set (Sym2 V))).ncard) =
          t * (inhomogeneousWeight p G * t ^ (G.edgeSet ∩ (S : Set (Sym2 V))).ncard) :=
      fun _ ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum, ← integral_inhomogeneousRandomMeasure,
      integral_pow_ncard_edgeSet_inter_inhomogeneousRandomMeasure p hS t]
  simp_rw [hrew]
  have hmono :
      ∫ t in (0 : ℝ)..1, t * (∏ e ∈ S, (1 - (p e : ℝ) * (1 - t))) ≤
        ∫ t in (0 : ℝ)..1, t * Real.exp (-μ * (1 - t)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ ↦
        t * ∏ e ∈ S, (1 - (p e : ℝ) * (1 - t))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (-μ * (1 - t))).intervalIntegrable 0 1)
      fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (prod_one_sub_mul_le_exp p S (sub_nonneg.mpr ht.2) (by linarith [ht.1])) ht.1
  refine hmono.trans_eq ?_
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (μ * x - 1) * Real.exp (-μ * (1 - x)) / μ ^ 2)
        (t * Real.exp (-μ * (1 - t))) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ ↦ μ * x - 1) μ t := by
      simpa using ((hasDerivAt_id' t).const_mul μ).sub_const (1 : ℝ)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-μ * (1 - x)))
        (Real.exp (-μ * (1 - t)) * μ) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      simpa using (h1.const_mul (-μ)).exp
    have hprod := (hlin.mul hexp).div_const (μ ^ 2)
    convert hprod using 1
    field_simp [hμ.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (-μ * (1 - t))).intervalIntegrable 0 1)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero, zero_sub]
  field_simp [hμ.ne']
  ring

/-- Companion form `E[(X_S + 2)⁻¹] ≤ μ⁻¹ - (1 - exp (-μ)) / μ ^ 2` of
`SimpleGraph.integral_inv_add_two_ncard_le`. -/
theorem integral_inv_add_two_ncard_le_inv_sub {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hμ : 0 < ∑ e ∈ S, (p e : ℝ)) :
    ∫ G, (((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 2)⁻¹
        ∂(inhomogeneousRandomMeasure V p) ≤
      (∑ e ∈ S, (p e : ℝ))⁻¹ -
        (1 - Real.exp (-(∑ e ∈ S, (p e : ℝ)))) / (∑ e ∈ S, (p e : ℝ)) ^ 2 := by
  refine (integral_inv_add_two_ncard_le p hS hμ).trans_eq ?_
  field_simp [hμ.ne']
  ring

/-- Upper bound `E[(√(X_S + 1))⁻¹] ≤ √((1 - exp (-μ)) / μ)` via Cauchy–Schwarz and
`SimpleGraph.integral_inv_add_one_ncard_le`. -/
theorem integral_inv_sqrt_add_one_ncard_le {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hμ : 0 < ∑ e ∈ S, (p e : ℝ)) :
    ∫ G, (Real.sqrt (((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1))⁻¹
        ∂(inhomogeneousRandomMeasure V p) ≤
      Real.sqrt ((1 - Real.exp (-(∑ e ∈ S, (p e : ℝ)))) / (∑ e ∈ S, (p e : ℝ))) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := sq_integral_le_integral_sq_inhomogeneousRandomMeasure p
    (fun G ↦ (Real.sqrt (((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1))⁻¹)
  refine hcs.trans ?_
  have hsq : (fun G : SimpleGraph V ↦
      ((Real.sqrt (((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1))⁻¹) ^ 2) =
      fun G ↦ (((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹ := by
    funext G
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [hsq]
  exact integral_inv_add_one_ncard_le p hS hμ

/-- Lower bound `(μ + 1)⁻¹ ≤ E[(X_S + 1)⁻¹]` for every non-diagonal finset `S` (without requiring
`0 < μ`), proved by Cauchy–Schwarz. -/
theorem inv_add_one_le_integral_inv_add_one_ncard {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ((∑ e ∈ S, (p e : ℝ)) + 1)⁻¹ ≤
      ∫ G, (((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
        ∂(inhomogeneousRandomMeasure V p) := by
  classical
  have hμ0 : 0 ≤ ∑ e ∈ S, (p e : ℝ) := Finset.sum_nonneg fun e _ ↦ (p e).property.1
  have hμ1 : 0 < (∑ e ∈ S, (p e : ℝ)) + 1 := by linarith
  let X : SimpleGraph V → ℝ := fun G ↦ ((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1
  have hXpos : ∀ G, 0 < X G := fun G ↦ by dsimp [X]; positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (SimpleGraph V)))
    (f := fun G ↦ Real.sqrt (inhomogeneousWeight p G * X G))
    (g := fun G ↦ Real.sqrt (inhomogeneousWeight p G * (X G)⁻¹))
  have hlhs : ∑ G : SimpleGraph V,
      Real.sqrt (inhomogeneousWeight p G * X G) *
        Real.sqrt (inhomogeneousWeight p G * (X G)⁻¹) = 1 := by
    calc
      ∑ G : SimpleGraph V,
          Real.sqrt (inhomogeneousWeight p G * X G) *
            Real.sqrt (inhomogeneousWeight p G * (X G)⁻¹)
          = ∑ G : SimpleGraph V, inhomogeneousWeight p G := by
              refine Finset.sum_congr rfl fun G _ ↦ ?_
              have hw : 0 ≤ inhomogeneousWeight p G := inhomogeneousWeight_nonneg p G
              rw [← Real.sqrt_mul (mul_nonneg hw (hXpos G).le),
                show inhomogeneousWeight p G * X G * (inhomogeneousWeight p G * (X G)⁻¹) =
                  inhomogeneousWeight p G * inhomogeneousWeight p G by
                    field_simp [(hXpos G).ne'],
                Real.sqrt_mul_self hw]
      _ = 1 := sum_inhomogeneousWeight_eq_one p
  have hsum1 : ∑ G : SimpleGraph V, (Real.sqrt (inhomogeneousWeight p G * X G)) ^ 2 =
      (∑ e ∈ S, (p e : ℝ)) + 1 := by
    calc
      ∑ G : SimpleGraph V, (Real.sqrt (inhomogeneousWeight p G * X G)) ^ 2
          = ∑ G : SimpleGraph V, inhomogeneousWeight p G * X G :=
              Finset.sum_congr rfl fun G _ ↦
                Real.sq_sqrt (mul_nonneg (inhomogeneousWeight_nonneg p G) (hXpos G).le)
      _ = ∫ G, X G ∂(inhomogeneousRandomMeasure V p) :=
              (integral_inhomogeneousRandomMeasure p X).symm
      _ = (∑ e ∈ S, (p e : ℝ)) + 1 := by
              rw [integral_add Integrable.of_finite (integrable_const _), integral_const,
                probReal_univ, smul_eq_mul, one_mul,
                integral_ncard_edgeSet_inter_inhomogeneousRandomMeasure p hS]
  have hsum2 : ∑ G : SimpleGraph V, (Real.sqrt (inhomogeneousWeight p G * (X G)⁻¹)) ^ 2 =
      ∫ G, (X G)⁻¹ ∂(inhomogeneousRandomMeasure V p) := by
    rw [integral_inhomogeneousRandomMeasure]
    exact Finset.sum_congr rfl fun G _ ↦
      Real.sq_sqrt (mul_nonneg (inhomogeneousWeight_nonneg p G) (inv_nonneg.mpr (hXpos G).le))
  rw [hlhs, one_pow, hsum1, hsum2] at hcs
  exact (inv_le_iff_one_le_mul₀' hμ1).mpr hcs

private lemma lintegral_ofReal_pow_mul_exp_neg_mul_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ m * Real.exp (-(a * s))) =
      ENNReal.ofReal ((m ! : ℝ) / a ^ (m + 1)) := by
  have hint := TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m ha
  have hnonneg : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ s ^ m * Real.exp (-(a * s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hs).le m) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi m ha]

/-- Exact Poisson comparison for shifted inverse power moments (`k ≥ 1`): the `k`-th inverse moment
of `(G.edgeSet ∩ S).ncard + 1` under `inhomogeneousRandomMeasure V p` is bounded above by the
corresponding inverse moment of `Poisson(μ)` where `μ = ∑ e ∈ S, (p e : ℝ)`. -/
theorem integral_inv_add_one_pow_ncard_le_poisson {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ G, ((((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1) ^ k)⁻¹
        ∂(inhomogeneousRandomMeasure V p) ≤
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹
        ∂(ProbabilityTheory.poissonMeasure (∑ e ∈ S, (p e : ℝ)).toNNReal) := by
  classical
  set m : ℕ := k - 1
  have hmk : m + 1 = k := Nat.sub_add_cancel hk
  set μ : ℝ := ∑ e ∈ S, (p e : ℝ)
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun e _ ↦ (p e).property.1
  have hcoe : (μ.toNNReal : ℝ) = μ := Real.coe_toNNReal μ hμ0
  let X : SimpleGraph V → ℕ := fun G ↦ (G.edgeSet ∩ (S : Set (Sym2 V))).ncard
  let pmf : ℕ → ℝ := fun n ↦ Real.exp (-μ) * μ ^ n / (n ! : ℝ)
  have hpmf_nonneg : ∀ n : ℕ, 0 ≤ pmf n := fun n ↦ by dsimp [pmf]; positivity
  let lhsVal : ℝ := ∫ G, (((X G : ℝ) + 1) ^ k)⁻¹ ∂(inhomogeneousRandomMeasure V p)
  let rhsVal : ℝ := ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂(poissonMeasure μ.toNNReal)
  have hrhs_nonneg : 0 ≤ rhsVal := integral_nonneg fun _ ↦ by positivity
  have hfac_pos : (0 : ℝ) < (m ! : ℝ) := by positivity
  have hlhs_lint :
      ENNReal.ofReal ((m ! : ℝ) * lhsVal) =
        ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ m * Real.exp (-s) *
            ∏ e ∈ S, (1 - (p e : ℝ) * (1 - Real.exp (-s)))) := by
    have hlhs_sum :
        (m ! : ℝ) * lhsVal =
          ∑ G : SimpleGraph V,
            inhomogeneousWeight p G * ((m ! : ℝ) / ((X G : ℝ) + 1) ^ (m + 1)) := by
      dsimp [lhsVal]
      rw [integral_inhomogeneousRandomMeasure, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [hmk, div_eq_mul_inv]
      ring
    rw [hlhs_sum, ENNReal.ofReal_sum_of_nonneg fun G _ ↦
      mul_nonneg (inhomogeneousWeight_nonneg p G) (by positivity)]
    have hterm : ∀ G : SimpleGraph V,
        ENNReal.ofReal (inhomogeneousWeight p G * ((m ! : ℝ) / ((X G : ℝ) + 1) ^ (m + 1))) =
          ∫⁻ s in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (inhomogeneousWeight p G *
              (s ^ m * Real.exp (-(((X G : ℝ) + 1) * s)))) := by
      intro G
      have hpos : (0 : ℝ) < (X G : ℝ) + 1 := by positivity
      rw [ENNReal.ofReal_mul (inhomogeneousWeight_nonneg p G),
        ← lintegral_ofReal_pow_mul_exp_neg_mul_Ioi m hpos, ← lintegral_const_mul]
      · refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
        rw [← ENNReal.ofReal_mul (inhomogeneousWeight_nonneg p G)]
      · exact ENNReal.measurable_ofReal.comp (by fun_prop)
    simp_rw [hterm]
    rw [← lintegral_finsetSum
      (f := fun G s ↦ ENNReal.ofReal (inhomogeneousWeight p G *
        (s ^ m * Real.exp (-(((X G : ℝ) + 1) * s)))))
      Finset.univ fun G _ ↦ ENNReal.measurable_ofReal.comp (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := Set.mem_Ioi.mp hs
    rw [← ENNReal.ofReal_sum_of_nonneg fun G _ ↦
      mul_nonneg (inhomogeneousWeight_nonneg p G)
        (mul_nonneg (pow_nonneg hs0.le m) (Real.exp_pos _).le)]
    congr 1
    have hfactor : ∀ G : SimpleGraph V,
        inhomogeneousWeight p G * (s ^ m * Real.exp (-(((X G : ℝ) + 1) * s))) =
          (s ^ m * Real.exp (-s)) * (inhomogeneousWeight p G * (Real.exp (-s)) ^ (X G)) := by
      intro G
      rw [← Real.exp_natCast_mul]
      have hexp : Real.exp (-(((X G : ℝ) + 1) * s)) =
          Real.exp (-s) * Real.exp ((X G : ℝ) * -s) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    simp_rw [hfactor, ← Finset.mul_sum, ← integral_inhomogeneousRandomMeasure]
    congr 1
    simpa [X] using
      integral_pow_ncard_edgeSet_inter_inhomogeneousRandomMeasure p hS (Real.exp (-s))
  have hrhs_lint :
      ENNReal.ofReal ((m ! : ℝ) * rhsVal) =
        ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ m * Real.exp (-s) * Real.exp (-μ * (1 - Real.exp (-s)))) := by
    have hsum_int : HasSum (fun n : ℕ ↦ pmf n * (((n : ℝ) + 1) ^ k)⁻¹) rhsVal := by
      have h0 := hasSum_integral_poissonMeasure (r := μ.toNNReal)
        (f := fun n : ℕ ↦ (((n : ℝ) + 1) ^ k)⁻¹)
        (integrable_inv_add_one_pow_poissonMeasure μ.toNNReal k)
      simpa [pmf, rhsVal, hcoe, smul_eq_mul] using h0
    have hsum_scaled :
        HasSum (fun n : ℕ ↦ pmf n * ((m ! : ℝ) / ((n : ℝ) + 1) ^ (m + 1)))
          ((m ! : ℝ) * rhsVal) := by
      refine (hsum_int.mul_left (m ! : ℝ)).congr_fun fun n ↦ ?_
      rw [hmk, div_eq_mul_inv]
      ring
    rw [← hsum_scaled.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hpmf_nonneg n) (by positivity))
        hsum_scaled.summable]
    have hterm : ∀ n : ℕ,
        ENNReal.ofReal (pmf n * ((m ! : ℝ) / ((n : ℝ) + 1) ^ (m + 1))) =
          ∫⁻ s in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (pmf n * (s ^ m * Real.exp (-(((n : ℝ) + 1) * s)))) := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [ENNReal.ofReal_mul (hpmf_nonneg n),
        ← lintegral_ofReal_pow_mul_exp_neg_mul_Ioi m hpos, ← lintegral_const_mul]
      · refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
        rw [← ENNReal.ofReal_mul (hpmf_nonneg n)]
      · exact ENNReal.measurable_ofReal.comp (by fun_prop)
    simp_rw [hterm]
    rw [← lintegral_tsum
      (f := fun (n : ℕ) (s : ℝ) ↦
        ENNReal.ofReal (pmf n * (s ^ m * Real.exp (-(((n : ℝ) + 1) * s)))))
      fun n ↦ (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := Set.mem_Ioi.mp hs
    have hexp_series :
        HasSum (fun n : ℕ ↦ pmf n * (s ^ m * Real.exp (-(((n : ℝ) + 1) * s))))
          (s ^ m * Real.exp (-s) * Real.exp (-μ * (1 - Real.exp (-s)))) := by
      have h0 := (NormedSpace.expSeries_div_hasSum_exp (μ * Real.exp (-s))).mul_left
        (s ^ m * Real.exp (-s) * Real.exp (-μ))
      rw [← Real.exp_eq_exp_ℝ] at h0
      have hval :
          (s ^ m * Real.exp (-s) * Real.exp (-μ)) * Real.exp (μ * Real.exp (-s)) =
            s ^ m * Real.exp (-s) * Real.exp (-μ * (1 - Real.exp (-s))) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hval] at h0
      refine h0.congr_fun fun n ↦ ?_
      have hexp : Real.exp (-(((n : ℝ) + 1) * s)) =
          Real.exp (-s) * (Real.exp (-s)) ^ n := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        ring
      simp only [pmf, hexp, mul_pow]
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (hpmf_nonneg n) (mul_nonneg (pow_nonneg hs0.le m) (Real.exp_pos _).le))
        hexp_series.summable,
      hexp_series.tsum_eq]
  have hle_enn : ENNReal.ofReal ((m ! : ℝ) * lhsVal) ≤ ENNReal.ofReal ((m ! : ℝ) * rhsVal) := by
    rw [hlhs_lint, hrhs_lint]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := Set.mem_Ioi.mp hs
    have hu0 : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hu1 : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (prod_one_sub_mul_le_exp p S hu0 hu1)
        (mul_nonneg (pow_nonneg hs0.le m) (Real.exp_pos _).le))
  have hle_mul : (m ! : ℝ) * lhsVal ≤ (m ! : ℝ) * rhsVal :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hfac_pos.le hrhs_nonneg)).mp hle_enn
  exact le_of_mul_le_mul_left hle_mul hfac_pos

/-- Exact Poisson comparison for square-root shifted inverse power moments (`k ≥ 1`), combining
Cauchy–Schwarz with `SimpleGraph.integral_inv_add_one_pow_ncard_le_poisson`. -/
theorem integral_inv_sqrt_add_one_pow_ncard_le_poisson {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ G, (Real.sqrt ((((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1) ^ k))⁻¹
        ∂(inhomogeneousRandomMeasure V p) ≤
      Real.sqrt (∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹
        ∂(ProbabilityTheory.poissonMeasure (∑ e ∈ S, (p e : ℝ)).toNNReal)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := sq_integral_le_integral_sq_inhomogeneousRandomMeasure p
    (fun G ↦ (Real.sqrt ((((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1) ^ k))⁻¹)
  refine hcs.trans ?_
  have hsq : (fun G : SimpleGraph V ↦
      ((Real.sqrt ((((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1) ^ k))⁻¹) ^ 2) =
      fun G ↦ ((((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) + 1) ^ k)⁻¹ := by
    funext G
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [hsq]
  exact integral_inv_add_one_pow_ncard_le_poisson p hS hk

end PoissonBinomialInverseMoments

/-! ### 3. Elementary finite walk-sequence combinatorics -/

section WalkSequences

/-- The finset of vertices visited by a finite vertex sequence `v : Fin (r + 1) → α`. -/
def walkVertexFinset {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α) : Finset α :=
  Finset.univ.image v

/-- Definitional unfolding of `SimpleGraph.walkVertexFinset`. -/
theorem walkVertexFinset_def {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α) :
    walkVertexFinset v = Finset.univ.image v := by
  unfold walkVertexFinset
  rfl

/-- Membership characterization for `SimpleGraph.walkVertexFinset`. -/
@[simp]
theorem mem_walkVertexFinset_iff {α : Type*} [DecidableEq α] {r : ℕ}
    (v : Fin (r + 1) → α) {x : α} :
    x ∈ walkVertexFinset v ↔ ∃ i : Fin (r + 1), v i = x := by
  simp [walkVertexFinset_def]

/-- The finset of unordered consecutive-step pairs traversed by `v : Fin (r + 1) → α`. -/
def walkEdgeFinset {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α) : Finset (Sym2 α) :=
  Finset.univ.image (fun l : Fin r ↦ s(v l.castSucc, v l.succ))

/-- Definitional unfolding of `SimpleGraph.walkEdgeFinset`. -/
theorem walkEdgeFinset_def {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α) :
    walkEdgeFinset v = Finset.univ.image (fun l : Fin r ↦ s(v l.castSucc, v l.succ)) := by
  unfold walkEdgeFinset
  rfl

/-- Membership characterization for `SimpleGraph.walkEdgeFinset`. -/
@[simp]
theorem mem_walkEdgeFinset_iff {α : Type*} [DecidableEq α] {r : ℕ}
    (v : Fin (r + 1) → α) {e : Sym2 α} :
    e ∈ walkEdgeFinset v ↔ ∃ l : Fin r, s(v l.castSucc, v l.succ) = e := by
  simp [walkEdgeFinset_def]

/-- Every finite walk sequence visits at most one more distinct vertex than distinct unordered
consecutive edges. -/
theorem card_walkVertexFinset_le_card_walkEdgeFinset_add_one
    {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α) :
    (walkVertexFinset v).card ≤ (walkEdgeFinset v).card + 1 := by
  induction r with
  | zero =>
    have hv : walkVertexFinset v = {v 0} := by
      ext x
      simp [Fin.eq_zero, eq_comm]
    have he : walkEdgeFinset v = ∅ := by
      ext e
      simp
    rw [hv, he]
    simp
  | succ r ih =>
    let v' : Fin (r + 1) → α := fun i ↦ v i.castSucc
    have hV : walkVertexFinset v = insert (v (Fin.last (r + 1))) (walkVertexFinset v') := by
      ext x
      simp only [mem_walkVertexFinset_iff, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Fin.last (r + 1), rfl⟩
        · exact ⟨j.castSucc, rfl⟩
    have hE : walkEdgeFinset v =
        insert s(v (Fin.last r).castSucc, v (Fin.last (r + 1))) (walkEdgeFinset v') := by
      ext e
      simp only [mem_walkEdgeFinset_iff, Finset.mem_insert]
      constructor
      · rintro ⟨l, rfl⟩
        refine Fin.lastCases (Or.inl ?_) (fun j ↦ Or.inr ⟨j, rfl⟩) l
        simp [Fin.succ_last]
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Fin.last r, by simp [Fin.succ_last]⟩
        · exact ⟨j.castSucc, rfl⟩
    have hih := ih v'
    by_cases hmem : v (Fin.last (r + 1)) ∈ walkVertexFinset v'
    · rw [hV, Finset.insert_eq_of_mem hmem]
      exact hih.trans
        (Nat.add_le_add_right (Finset.card_le_card (by rw [hE]; exact Finset.subset_insert _ _)) 1)
    · have hnotE : s(v (Fin.last r).castSucc, v (Fin.last (r + 1))) ∉ walkEdgeFinset v' := by
        intro hmemE
        obtain ⟨l, hl⟩ := (mem_walkEdgeFinset_iff v').mp hmemE
        have hmem_pair : v (Fin.last (r + 1)) ∈ s(v' l.castSucc, v' l.succ) := by
          rw [hl]
          exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hmem_pair with h1 | h2
        · exact hmem ((mem_walkVertexFinset_iff v').mpr ⟨l.castSucc, h1.symm⟩)
        · exact hmem ((mem_walkVertexFinset_iff v').mpr ⟨l.succ, h2.symm⟩)
      rw [hV, hE, Finset.card_insert_of_notMem hmem, Finset.card_insert_of_notMem hnotE]
      omega

/-- A closed walk sequence whose distinct vertices and edges satisfy the tree identity
`|E(v)| + 1 = |V(v)|` traverses every distinct edge at least twice, so `2 * |E(v)| ≤ r`. -/
theorem two_mul_card_walkEdgeFinset_le_of_closed_tree
    {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α)
    (hclosed : v 0 = v (Fin.last r))
    (htree : (walkEdgeFinset v).card + 1 = (walkVertexFinset v).card) :
    2 * (walkEdgeFinset v).card ≤ r := by
  cases r with
  | zero =>
    have he : walkEdgeFinset v = ∅ := by ext e; simp
    rw [he]
    simp
  | succ m =>
    let edgeOf : Fin (m + 1) → Sym2 α := fun l ↦ s(v l.castSucc, v l.succ)
    have hcard_sum :
        ∑ e ∈ walkEdgeFinset v, (Finset.univ.filter (fun l : Fin (m + 1) ↦ edgeOf l = e)).card =
          m + 1 := by
      have hmaps : ∀ l ∈ (Finset.univ : Finset (Fin (m + 1))), edgeOf l ∈ walkEdgeFinset v :=
        fun l _ ↦ (mem_walkEdgeFinset_iff v).mpr ⟨l, rfl⟩
      simpa using (Finset.card_eq_sum_card_fiberwise hmaps).symm
    have hge2 : ∀ e ∈ walkEdgeFinset v,
        2 ≤ (Finset.univ.filter (fun l : Fin (m + 1) ↦ edgeOf l = e)).card := by
      intro e he
      obtain ⟨l₀, hl₀⟩ := (mem_walkEdgeFinset_iff v).mp he
      by_contra hlt
      have huniq : ∀ l : Fin (m + 1), edgeOf l = e → l = l₀ := by
        intro l hl
        by_contra hne
        have hsub : ({l, l₀} : Finset (Fin (m + 1))) ⊆
            Finset.univ.filter (fun j : Fin (m + 1) ↦ edgeOf j = e) := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
          · rw [Finset.mem_singleton.mp hj']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩
        have h2 : 2 ≤ (Finset.univ.filter (fun j : Fin (m + 1) ↦ edgeOf j = e)).card := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hne] at this
        exact hlt h2
      let w : Fin (m + 1) → α := fun j ↦
        v ⟨(l₀.val + 1 + j.val) % (m + 1), Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.succ_pos m))⟩
      have hVsub : walkVertexFinset v ⊆ walkVertexFinset w := by
        intro x hx
        obtain ⟨i, rfl⟩ := (mem_walkVertexFinset_iff v).mp hx
        refine (mem_walkVertexFinset_iff w).mpr ?_
        have hcover : ∀ k : Fin (m + 1),
            ∃ j : Fin (m + 1), w j = v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
          intro k
          let j : Fin (m + 1) := ⟨(k.val + (m + 1) - (l₀.val + 1) % (m + 1)) % (m + 1),
            Nat.mod_lt _ (Nat.succ_pos m)⟩
          refine ⟨j, ?_⟩
          dsimp [w, j]
          congr 1
          ext
          dsimp
          have hlt1 : (l₀.val + 1) % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
          have hmod :
              (l₀.val + 1 + (k.val + (m + 1) - (l₀.val + 1) % (m + 1)) % (m + 1)) % (m + 1) =
                k.val := by
            have heq :
                (l₀.val + 1) % (m + 1) + (k.val + (m + 1) - (l₀.val + 1) % (m + 1)) =
                  k.val + (m + 1) := by omega
            calc
              (l₀.val + 1 + (k.val + (m + 1) - (l₀.val + 1) % (m + 1)) % (m + 1)) % (m + 1) =
                  (l₀.val + 1 + (k.val + (m + 1) - (l₀.val + 1) % (m + 1))) % (m + 1) :=
                Nat.add_mod_mod _ _ _
              _ = ((l₀.val + 1) % (m + 1) +
                    (k.val + (m + 1) - (l₀.val + 1) % (m + 1))) % (m + 1) :=
                (Nat.mod_add_mod _ _ _).symm
              _ = k.val := by
                rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          exact hmod
        refine Fin.lastCases ?_ (fun k ↦ hcover k) i
        rw [← hclosed]
        exact hcover 0
      have hEsub : walkEdgeFinset w ⊆ (walkEdgeFinset v).erase e := by
        intro e' he'
        obtain ⟨j, rfl⟩ := (mem_walkEdgeFinset_iff w).mp he'
        let a : ℕ := (l₀.val + 1 + j.val) % (m + 1)
        have ha : a < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
        let l : Fin (m + 1) := ⟨a, ha⟩
        have hne_l : l ≠ l₀ := by
          intro hEq
          have hval : (l₀.val + 1 + j.val) % (m + 1) = l₀.val := congrArg Fin.val hEq
          have h1 : 1 + j.val < m + 1 := by omega
          have hmod : (l₀.val + (1 + j.val)) % (m + 1) = l₀.val := by
            simpa [Nat.add_assoc] using hval
          have hl0 : l₀.val < m + 1 := l₀.isLt
          by_cases hsum : l₀.val + (1 + j.val) < m + 1
          · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
          · have hsub : l₀.val + (1 + j.val) - (m + 1) < m + 1 := by omega
            have hmod2 : (l₀.val + (1 + j.val)) % (m + 1) =
                l₀.val + (1 + j.val) - (m + 1) := by
              rw [← Nat.mod_eq_of_lt hsub]
              have : l₀.val + (1 + j.val) =
                  (l₀.val + (1 + j.val) - (m + 1)) + (m + 1) := by omega
              conv_lhs => rw [this]
              exact Nat.add_mod_right _ _
            rw [hmod2] at hmod; omega
        have hedge : s(w j.castSucc, w j.succ) = edgeOf l := by
          have hw1 : w j.castSucc = v l.castSucc := by
            dsimp [w, l]
          have hw2 : w j.succ = v l.succ := by
            by_cases ham : a < m
            · have hb : (l₀.val + 1 + (j.val + 1)) % (m + 1) = a + 1 := by
                have hstep : l₀.val + 1 + (j.val + 1) = (l₀.val + 1 + j.val) + 1 := by omega
                rw [hstep, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
                exact Nat.mod_eq_of_lt (by omega)
              dsimp [w]
              congr 1
              ext
              simpa [l] using hb
            · have ham_eq : a = m := by omega
              have hb : (l₀.val + 1 + (j.val + 1)) % (m + 1) = 0 := by
                have hstep : l₀.val + 1 + (j.val + 1) = (l₀.val + 1 + j.val) + 1 := by omega
                rw [hstep, Nat.add_mod]
                change (a + 1 % (m + 1)) % (m + 1) = 0
                rw [ham_eq]
                rcases m with _ | m'
                · exact absurd j.isLt (Nat.not_lt_zero _)
                · rw [Nat.mod_eq_of_lt (by omega : 1 < m' + 1 + 1)]
                  exact Nat.mod_self _
              have hidx0 : (⟨(l₀.val + 1 + (j.val + 1)) % (m + 1),
                  Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.succ_pos m))⟩ : Fin (m + 2)) = 0 := by
                ext; exact hb
              have hlsucc : l.succ = Fin.last (m + 1) := by
                ext; simp [l, ham_eq]
              dsimp [w]
              rw [hidx0, hlsucc, hclosed]
          change s(w j.castSucc, w j.succ) = s(v l.castSucc, v l.succ)
          rw [hw1, hw2]
        rw [hedge]
        exact Finset.mem_erase.mpr ⟨fun hEq ↦ hne_l (huniq l hEq),
          (mem_walkEdgeFinset_iff v).mpr ⟨l, rfl⟩⟩
      have hcardV := Finset.card_le_card hVsub
      have hcardE := Finset.card_le_card hEsub
      have hwalk := card_walkVertexFinset_le_card_walkEdgeFinset_add_one w
      rw [Finset.card_erase_of_mem he] at hcardE
      have hposE : 1 ≤ (walkEdgeFinset v).card := Finset.one_le_card.mpr ⟨e, he⟩
      omega
    calc
      2 * (walkEdgeFinset v).card = ∑ _e ∈ walkEdgeFinset v, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ walkEdgeFinset v,
          (Finset.univ.filter (fun l : Fin (m + 1) ↦ edgeOf l = e)).card :=
        Finset.sum_le_sum hge2
      _ = m + 1 := hcard_sum

end WalkSequences

end SimpleGraph
