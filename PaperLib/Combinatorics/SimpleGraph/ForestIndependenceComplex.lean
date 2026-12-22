module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.RIndependenceComplex
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Independence Polynomials and Collapsibility of Forest Independence Complexes

This module establishes simplicial collapse invariance under right joins, deletion-contraction
identities and Euler-characteristic formulas for graph independence polynomials, and a
characterization of contractibility and collapsibility for independence complexes of finite
acyclic graphs (forests).

Specifically, for a finite acyclic simple graph $G$, evaluating the independence polynomial
$I(G; x)$ at $x = -1$ always yields a value in $\{-1, 0, 1\}$, and the geometric realization of
the independence complex $\mathrm{Ind}_1(G)$ is contractible if and only if $I(G; -1) = 0$
(in which case $\mathrm{Ind}_1(G)$ is in fact simplicially collapsible).

## Main declarations

- **Simplicial joins and collapses**:
  `PreAbstractSimplicialComplex.collapsesTo_join_right`,
  `PreAbstractSimplicialComplex.collapsible_join_right`.
- **Independence polynomial identities**:
  `SimpleGraph.independencePolynomial_induce_union_of_disjoint`,
  `SimpleGraph.independencePolynomial_eq_delete_add_X_mul_delete_closedNeighbor`,
  `SimpleGraph.eval_neg_one_independencePolynomial_eq_sub`,
  `SimpleGraph.eval_neg_one_independencePolynomial_eq_zero_of_isolated`,
  `SimpleGraph.independencePolynomial_pathGraph_zero`,
  `SimpleGraph.independencePolynomial_pathGraph_one`,
  `SimpleGraph.independencePolynomial_pathGraph_add_two`,
  `SimpleGraph.eval_neg_one_independencePolynomial_pathGraph`.
- **Euler characteristic and contractibility**:
  `SimpleGraph.eval_neg_one_independencePolynomial_eq_one_sub_eulerChar`,
  `SimpleGraph.eval_neg_one_independencePolynomial_eq_zero_of_contractibleSpace`.
- **Forest independence complexes**:
  `SimpleGraph.IsAcyclic.eval_neg_one_independencePolynomial_mem`,
  `SimpleGraph.IsAcyclic.collapsible_rIndepComplex_one_of_eval_neg_one_eq_zero`,
  `SimpleGraph.IsAcyclic.contractibleSpace_realization_rIndepAbstractComplex_iff`.
- **Concrete witnesses**:
  `SimpleGraph.contractibleSpace_realization_rIndepAbstractComplex_pathGraph_four`,
  `SimpleGraph.not_contractibleSpace_realization_rIndepAbstractComplex_pathGraph_two`,
  `SimpleGraph.eval_neg_one_independencePolynomial_pathGraph_five`.

## References

* My Hanh Pham, Thanh Vu, *Contractible independence complexes of trees*, arXiv:2604.10269
  (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace PreAbstractSimplicialComplex

section JoinCollapse

private lemma disjSum_toLeft_toRight_eq {α : Type u} {β : Type v} (ω : Finset (α ⊕ β)) :
    ω.toLeft.disjSum ω.toRight = ω := by
  ext (a | b) <;> simp

private lemma disjSum_ssubset_disjSum_right {α : Type u} {β : Type v} {a : Finset α}
    {σ τ : Finset β} (h : σ ⊂ τ) : a.disjSum σ ⊂ a.disjSum τ := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun heq => ?_⟩
  · rcases x with a' | b'
    · simpa [Finset.mem_disjSum] using hx
    · exact Finset.inr_mem_disjSum.mpr (h.subset (Finset.inr_mem_disjSum.mp hx))
  · have hr := congrArg Finset.toRight heq
    rw [Finset.toRight_disjSum, Finset.toRight_disjSum] at hr
    exact h.ne hr

private def joinStepComplex {α : Type u} {β : Type v}
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    {σ τ : Finset β} (hfree : IsFreePair L σ τ) (s : Finset (Finset α))
    (hs_down : ∀ b ∈ s, ∀ a : Finset α, a ∈ K → a ⊆ b → a ∈ s) :
    PreAbstractSimplicialComplex (α ⊕ β) where
  faces := {ω | ω ∈ join K L ∧ (ω.toRight = σ ∨ ω.toRight = τ → ω.toLeft = ∅ ∨ ω.toLeft ∈ s)}
  isRelLowerSet_faces := by
    rintro ω ⟨hωJ, hωs⟩
    have hωJ' := mem_join_iff.mp hωJ
    refine ⟨hωJ'.1, fun {ρ} hρω hρne => ?_⟩
    have hρJ : ρ ∈ join K L := ((join K L).isRelLowerSet_faces hωJ).2 hρω hρne
    have hρJ' := mem_join_iff.mp hρJ
    refine ⟨hρJ, fun hρr => ?_⟩
    have hσ_sub : σ ⊆ ω.toRight := by
      have hρ_sub : ρ.toRight ⊆ ω.toRight := Finset.toRight_subset_toRight hρω
      rcases hρr with hEq | hEq
      · exact hEq ▸ hρ_sub
      · exact hfree.lower_ssubset_upper.subset.trans (hEq ▸ hρ_sub)
    have hσ_ne : σ.Nonempty := (L.isRelLowerSet_faces hfree.lower_mem).1
    have hωr_mem : ω.toRight ∈ L := hωJ'.2.2.resolve_left fun h0 =>
      hσ_ne.ne_empty (Finset.subset_empty.mp (h0 ▸ hσ_sub))
    have hωr := hfree.eq_lower_or_eq_upper hωr_mem hσ_sub
    rcases hωs hωr with hωl0 | hωls
    · exact Or.inl (Finset.subset_empty.mp ((Finset.toLeft_subset_toLeft hρω).trans (by rw [hωl0])))
    · by_cases hρl0 : ρ.toLeft = ∅
      · exact Or.inl hρl0
      · exact Or.inr (hs_down ω.toLeft hωls ρ.toLeft (hρJ'.2.1.resolve_left hρl0)
          (Finset.toLeft_subset_toLeft hρω))

private lemma joinStepComplex_collapsesTo_empty {α : Type u} {β : Type v}
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    {σ τ : Finset β} (hfree : IsFreePair L σ τ) :
    ∀ n : ℕ, ∀ (s : Finset (Finset α)), (∀ a ∈ s, a ∈ K) →
      ∀ (hs_down : ∀ b ∈ s, ∀ a : Finset α, a ∈ K → a ⊆ b → a ∈ s),
      s.card = n →
      CollapsesTo (joinStepComplex K L hfree s hs_down)
        (joinStepComplex K L hfree ∅ (fun _ h => by simp at h)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro s _ hs_down hcard
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs0
    exact CollapsesTo.refl _
  | succ n ih =>
    intro s hs_sub hs_down hcard
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image s Finset.card hs_ne
    have haK : a ∈ K := hs_sub a ha_mem
    have hane : a.Nonempty := (K.isRelLowerSet_faces haK).1
    let s' : Finset (Finset α) := s.erase a
    have hs'_sub : ∀ b ∈ s', b ∈ K := fun b hb => hs_sub b (Finset.mem_of_mem_erase hb)
    have hs'_down : ∀ b ∈ s', ∀ c : Finset α, c ∈ K → c ⊆ b → c ∈ s' := by
      intro b hb c hcK hcb
      have hbs : b ∈ s := Finset.mem_of_mem_erase hb
      refine Finset.mem_erase.mpr ⟨?_, hs_down b hbs c hcK hcb⟩
      rintro rfl
      exact (Finset.mem_erase.mp hb).1 (Finset.eq_of_subset_of_card_le hcb (ha_max b hbs)).symm
    have hfree_step : IsFreePair (joinStepComplex K L hfree s hs_down)
        (a.disjSum σ) (a.disjSum τ) := by
      refine ⟨⟨disjSum_mem_join haK hfree.lower_mem, fun _ => by simp [ha_mem]⟩,
        ⟨disjSum_mem_join haK hfree.upper_mem, fun _ => by simp [ha_mem]⟩,
        disjSum_ssubset_disjSum_right hfree.lower_ssubset_upper, fun ω hω hsub => ?_⟩
      have hωJ := mem_join_iff.mp hω.1
      have hal : a ⊆ ω.toLeft := by
        simpa [Finset.toLeft_disjSum] using Finset.toLeft_subset_toLeft hsub
      have hσr : σ ⊆ ω.toRight := by
        simpa [Finset.toRight_disjSum] using Finset.toRight_subset_toRight hsub
      have hσ_ne : σ.Nonempty := (L.isRelLowerSet_faces hfree.lower_mem).1
      have hωr_mem : ω.toRight ∈ L := hωJ.2.2.resolve_left fun h0 =>
        hσ_ne.ne_empty (Finset.subset_empty.mp (h0 ▸ hσr))
      have hωr := hfree.eq_lower_or_eq_upper hωr_mem hσr
      have hωl_mem : ω.toLeft ∈ s := (hω.2 hωr).resolve_left fun h0 =>
        hane.ne_empty (Finset.subset_empty.mp (h0 ▸ hal))
      have hωl_eq : ω.toLeft = a :=
        (Finset.eq_of_subset_of_card_le hal (ha_max ω.toLeft hωl_mem)).symm
      rcases hωr with hEq | hEq
      · exact Or.inl (by rw [← disjSum_toLeft_toRight_eq ω, hωl_eq, hEq])
      · exact Or.inr (by rw [← disjSum_toLeft_toRight_eq ω, hωl_eq, hEq])
    have hdel : joinStepComplex K L hfree s' hs'_down =
        deletion (joinStepComplex K L hfree s hs_down) (a.disjSum σ) := by
      refine SetLike.ext fun ω => ?_
      rw [mem_deletion, mem_deletion_of_isFreePair _ hfree_step]
      change (ω ∈ join K L ∧ (ω.toRight = σ ∨ ω.toRight = τ → ω.toLeft = ∅ ∨ ω.toLeft ∈ s')) ↔
        (ω ∈ join K L ∧ (ω.toRight = σ ∨ ω.toRight = τ → ω.toLeft = ∅ ∨ ω.toLeft ∈ s)) ∧
          ω ≠ a.disjSum σ ∧ ω ≠ a.disjSum τ
      constructor
      · rintro ⟨hωJ, hωs'⟩
        refine ⟨⟨hωJ, fun hr => (hωs' hr).imp_right Finset.mem_of_mem_erase⟩, ?_, ?_⟩
        · rintro rfl
          have h1 := hωs' (Or.inl Finset.toRight_disjSum)
          rw [Finset.toLeft_disjSum] at h1
          exact h1.elim hane.ne_empty (fun hm => (Finset.mem_erase.mp hm).1 rfl)
        · rintro rfl
          have h1 := hωs' (Or.inr Finset.toRight_disjSum)
          rw [Finset.toLeft_disjSum] at h1
          exact h1.elim hane.ne_empty (fun hm => (Finset.mem_erase.mp hm).1 rfl)
      · rintro ⟨⟨hωJ, hωs⟩, hneσ, hneτ⟩
        refine ⟨hωJ, fun hr => (hωs hr).imp_right fun hmem => Finset.mem_erase.mpr ⟨?_, hmem⟩⟩
        intro hla
        rcases hr with hrσ | hrτ
        · exact hneσ (by rw [← disjSum_toLeft_toRight_eq ω, hla, hrσ])
        · exact hneτ (by rw [← disjSum_toLeft_toRight_eq ω, hla, hrτ])
    have helem := ElementaryCollapsesTo.of_isFreePair hfree_step hdel
    have hcard' : s'.card = n := by
      have := Finset.card_erase_of_mem ha_mem
      dsimp only [s']
      omega
    exact CollapsesTo.head helem (ih s' hs'_sub hs'_down hcard')

private lemma elementaryCollapsesTo_join_right {α : Type u} {β : Type v}
    {K : PreAbstractSimplicialComplex α} {L L' : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : ElementaryCollapsesTo L L') :
    CollapsesTo (join K L) (join K L') := by
  classical
  obtain ⟨σ, τ, hfree, _, hL'⟩ := hL.exists_pair
  have hσ_ne : σ.Nonempty := (L.isRelLowerSet_faces hfree.lower_mem).1
  have hτ_ne : τ.Nonempty := (L.isRelLowerSet_faces hfree.upper_mem).1
  let s₀ : Finset (Finset α) := hK.toFinset
  have hs₀_sub : ∀ a ∈ s₀, a ∈ K := fun a ha => hK.mem_toFinset.mp ha
  have hs₀_down : ∀ b ∈ s₀, ∀ a : Finset α, a ∈ K → a ⊆ b → a ∈ s₀ :=
    fun _ _ a haK _ => hK.mem_toFinset.mpr haK
  have hstart : join K L = joinStepComplex K L hfree s₀ hs₀_down := by
    refine SetLike.ext fun ω => ?_
    change ω ∈ join K L ↔
      ω ∈ join K L ∧ (ω.toRight = σ ∨ ω.toRight = τ → ω.toLeft = ∅ ∨ ω.toLeft ∈ s₀)
    exact ⟨fun hω => ⟨hω, fun _ => (mem_join_iff.mp hω).2.1.imp_right (hK.mem_toFinset.mpr ·)⟩,
      And.left⟩
  have hmid := joinStepComplex_collapsesTo_empty K L hfree s₀.card s₀ hs₀_sub hs₀_down rfl
  let J0 := joinStepComplex K L hfree ∅ (fun _ h => by simp at h)
  have hfree0 : IsFreePair J0 ((∅ : Finset α).disjSum σ) ((∅ : Finset α).disjSum τ) := by
    refine ⟨?_, ?_, disjSum_ssubset_disjSum_right hfree.lower_ssubset_upper, fun ω hω hsub => ?_⟩
    · refine ⟨disjSum_mem_join_iff.mpr ⟨Or.inr hσ_ne, Or.inl rfl, Or.inr hfree.lower_mem⟩,
        fun _ => Or.inl Finset.toLeft_disjSum⟩
    · refine ⟨disjSum_mem_join_iff.mpr ⟨Or.inr hτ_ne, Or.inl rfl, Or.inr hfree.upper_mem⟩,
        fun _ => Or.inl Finset.toLeft_disjSum⟩
    · have hωJ := mem_join_iff.mp hω.1
      have hσr : σ ⊆ ω.toRight := by
        have := Finset.toRight_subset_toRight hsub
        rwa [Finset.toRight_disjSum] at this
      have hωr_mem : ω.toRight ∈ L := hωJ.2.2.resolve_left fun h0 =>
        hσ_ne.ne_empty (Finset.subset_empty.mp (h0 ▸ hσr))
      have hωr := hfree.eq_lower_or_eq_upper hωr_mem hσr
      have hωl0 : ω.toLeft = ∅ := (hω.2 hωr).resolve_right (by simp)
      rcases hωr with hEq | hEq
      · exact Or.inl (by rw [← disjSum_toLeft_toRight_eq ω, hωl0, hEq])
      · exact Or.inr (by rw [← disjSum_toLeft_toRight_eq ω, hωl0, hEq])
  have hend : join K L' = deletion J0 ((∅ : Finset α).disjSum σ) := by
    refine SetLike.ext fun ω => ?_
    rw [mem_deletion, mem_deletion_of_isFreePair _ hfree0, mem_join_iff]
    change (ω.Nonempty ∧ (ω.toLeft = ∅ ∨ ω.toLeft ∈ K) ∧ (ω.toRight = ∅ ∨ ω.toRight ∈ L')) ↔
      (ω ∈ join K L ∧
        (ω.toRight = σ ∨ ω.toRight = τ → ω.toLeft = ∅ ∨ ω.toLeft ∈ (∅ : Finset _))) ∧
        ω ≠ (∅ : Finset α).disjSum σ ∧ ω ≠ (∅ : Finset α).disjSum τ
    simp only [Finset.notMem_empty, or_false, hL', mem_join_iff]
    constructor
    · rintro ⟨hne, hl, hr⟩
      refine ⟨⟨⟨hne, hl, hr.imp_right And.left⟩, fun hrt => ?_⟩, ?_, ?_⟩
      · rcases hr with h0 | ⟨_, hne1, hne2⟩
        · exact False.elim (hrt.elim (fun h => hσ_ne.ne_empty (h.symm.trans h0))
            (fun h => hτ_ne.ne_empty (h.symm.trans h0)))
        · exact False.elim (hrt.elim hne1 hne2)
      · rintro rfl
        rw [Finset.toRight_disjSum] at hr
        exact hr.elim hσ_ne.ne_empty (fun h => h.2.1 rfl)
      · rintro rfl
        rw [Finset.toRight_disjSum] at hr
        exact hr.elim hτ_ne.ne_empty (fun h => h.2.2 rfl)
    · rintro ⟨⟨⟨hne, hl, hr⟩, himp⟩, hneσ, hneτ⟩
      refine ⟨hne, hl, hr.imp_right fun hmem => ⟨hmem, fun hrσ => ?_, fun hrτ => ?_⟩⟩
      · exact hneσ (by rw [← disjSum_toLeft_toRight_eq ω, himp (Or.inl hrσ), hrσ])
      · exact hneτ (by rw [← disjSum_toLeft_toRight_eq ω, himp (Or.inr hrτ), hrτ])
  rw [hstart]
  exact hmid.tail (ElementaryCollapsesTo.of_isFreePair hfree0 hend)

/-- Simplicial collapse is preserved under taking the join with a finite pre-abstract simplicial
complex on the left. -/
theorem collapsesTo_join_right {α : Type u} {β : Type v}
    {K : PreAbstractSimplicialComplex α} {L L' : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : CollapsesTo L L') :
    CollapsesTo (join K L) (join K L') :=
  hL.trans_induction_on
    (fun _ => CollapsesTo.refl _)
    (fun h => elementaryCollapsesTo_join_right hK h)
    (fun _ _ ih1 ih2 => ih1.trans ih2)

/-- Joining a finite pre-abstract simplicial complex on the left with a collapsible complex yields
a collapsible complex. -/
theorem collapsible_join_right {α : Type u} {β : Type v}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : Collapsible L) :
    Collapsible (join K L) := by
  classical
  obtain ⟨p, hp⟩ := collapsible_iff.mp hL
  have hcol : CollapsesTo (join K L) (join K (point p)) := collapsesTo_join_right hK hp
  have hcone : IsCone (join K (point p)) (Sum.inr p) := by
    refine ⟨?_, fun σ hσ => ?_⟩
    · rw [mem_join_iff]
      refine ⟨Finset.singleton_nonempty _, Or.inl (by ext a; simp), Or.inr ?_⟩
      rw [mem_point]; ext b; simp
    · rw [mem_join_iff] at hσ ⊢
      refine ⟨Finset.insert_nonempty _ _, ?_, Or.inr ?_⟩
      · have htl : (insert (Sum.inr p) σ).toLeft = σ.toLeft := by ext a; simp
        rw [htl]; exact hσ.2.1
      · rw [mem_point]
        ext b
        simp only [Finset.mem_toRight, Finset.mem_insert, Sum.inr.injEq, Finset.mem_singleton]
        refine ⟨?_, fun h => Or.inl h⟩
        rintro (rfl | hb)
        · rfl
        · have hb' : b ∈ σ.toRight := Finset.mem_toRight.mpr hb
          rcases hσ.2.2 with h0 | hpσ
          · simp [h0] at hb'
          · rw [mem_point] at hpσ
            rw [hpσ] at hb'
            exact Finset.mem_singleton.mp hb'
  have hfin : (join K (point p)).faces.Finite := by
    let S : Set (Finset (α ⊕ β)) :=
      ((fun s : Finset α => s.disjSum (∅ : Finset β)) '' K.faces) ∪
      ((fun s : Finset α => s.disjSum ({p} : Finset β)) '' K.faces) ∪
      {((∅ : Finset α).disjSum ({p} : Finset β))}
    have hSfin : S.Finite := ((hK.image _).union (hK.image _)).union (Set.finite_singleton _)
    refine hSfin.subset fun σ hσ => ?_
    change σ ∈ join K (point p) at hσ
    rw [mem_join_iff] at hσ
    rcases hσ.2.1 with hl0 | hlK <;> rcases hσ.2.2 with hr0 | hrp
    · exact False.elim (hσ.1.ne_empty (by rw [← disjSum_toLeft_toRight_eq σ, hl0, hr0]; simp))
    · rw [mem_point] at hrp
      exact Or.inr (by rw [Set.mem_singleton_iff, ← disjSum_toLeft_toRight_eq σ, hl0, hrp])
    · exact Or.inl (Or.inl ⟨σ.toLeft, hlK, by dsimp only; rw [← hr0, disjSum_toLeft_toRight_eq]⟩)
    · rw [mem_point] at hrp
      exact Or.inl (Or.inr ⟨σ.toLeft, hlK, by dsimp only; rw [← hrp, disjSum_toLeft_toRight_eq]⟩)
  exact (hcone.collapsible hfin).of_collapsesTo hcol

end JoinCollapse

end PreAbstractSimplicialComplex

namespace SimpleGraph

open PaperLib.SimpleGraph

section IndependencePolynomial

variable {V : Type u}

private noncomputable def isoSumInduceOfDisjoint (G : SimpleGraph V)
    {A B : Set V} (hdisj : Disjoint A B) (hunion : A ∪ B = Set.univ)
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G ≃g (G.induce A) ⊕g (G.induce B) := by
  classical
  have hmemB : ∀ v : V, v ∉ A → v ∈ B := fun v hvA =>
    (show v ∈ A ∪ B by rw [hunion]; trivial).resolve_left hvA
  refine
    { toFun := fun v => if hv : v ∈ A then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hmemB v hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v => by by_cases hv : v ∈ A <;> simp [hv]
      right_inv := by
        rintro (⟨a, ha⟩ | ⟨b, hb⟩)
        · simp [ha]
        · have hbA : b ∉ A := fun hA => Set.disjoint_left.mp hdisj hA hb
          simp [hbA]
      map_rel_iff' := fun {x y} => ?_ }
  simp only [Equiv.coe_fn_mk]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp only [hx, hy, ↓reduceDIte, sum_adj_inl]; rfl
  · simp only [hx, hy, ↓reduceDIte]
    exact ⟨fun h => False.elim (not_adj_sum_inl_inr _ _ h),
      fun h => False.elim (hnoedge x hx y (hmemB y hy) h)⟩
  · simp only [hx, hy, ↓reduceDIte]
    exact ⟨fun h => False.elim (not_adj_sum_inl_inr _ _ h.symm),
      fun h => False.elim (hnoedge y hy x (hmemB x hx) h.symm)⟩
  · simp only [hx, hy, ↓reduceDIte, sum_adj_inr]; rfl

/-- If `V` splits into two disjoint subsets `A` and `B` with no edges between them, then the
independence polynomial of `G` factors as the product of the independence polynomials of
`G[A]` and `G[B]`. -/
theorem independencePolynomial_induce_union_of_disjoint [Fintype V] (G : SimpleGraph V)
    {A B : Set V} [Fintype A] [Fintype B] (hdisj : Disjoint A B) (hunion : A ∪ B = Set.univ)
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.independencePolynomial =
      (G.induce A).independencePolynomial * (G.induce B).independencePolynomial :=
  (isoSumInduceOfDisjoint G hdisj hunion hnoedge).independencePolynomial_eq.trans
    (independencePolynomial_sum _ _)

/-- Deletion-contraction identity (Gutman--Harary): the independence polynomial of `G` satisfies
`I(G; x) = I(G - v; x) + x * I(G - N[v]; x)` for every vertex `v`. -/
theorem independencePolynomial_eq_delete_add_X_mul_delete_closedNeighbor [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype ({v}ᶜ : Set V)]
    [Fintype ↑(G.setClosedNeighborhood {v})ᶜ] :
    G.independencePolynomial =
      (G.induce ({v}ᶜ : Set V)).independencePolynomial +
        Polynomial.X * (G.induce (G.setClosedNeighborhood {v})ᶜ).independencePolynomial := by
  classical
  rw [independencePolynomial_def, independencePolynomial_def, independencePolynomial_def,
    Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not G.indepFinsets (fun I => v ∉ I)]
  congr 1
  · refine (Finset.sum_bij (fun J _ => J.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_).symm
    · intro J hJ
      rw [Finset.mem_filter, mem_indepFinsets]
      have hJind := (mem_indepFinsets _ J).mp hJ
      refine ⟨fun x hx y hy hxy hadj => ?_, ?_⟩
      · simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
          Finset.mem_coe] at hx hy
        rcases hx with ⟨x', hx', rfl⟩
        rcases hy with ⟨y', hy', rfl⟩
        exact hJind hx' hy' (fun h => hxy (congrArg Subtype.val h)) hadj
      · simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
        rintro ⟨u, hu⟩ _ hEq
        exact hu (Set.mem_singleton_iff.mpr hEq)
    · intro _ _ _ _ hEq; exact Finset.map_injective _ hEq
    · intro I hI
      rw [Finset.mem_filter, mem_indepFinsets] at hI
      let J : Finset ({v}ᶜ : Set V) := I.preimage Subtype.val Subtype.val_injective.injOn
      refine ⟨J, ?_, ?_⟩
      · rw [mem_indepFinsets]
        intro x hx y hy hxy hadj
        exact hI.1 (by simpa [J] using hx) (by simpa [J] using hy)
          (fun h => hxy (Subtype.ext h)) hadj
      · ext u
        simp only [J, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coe_subtype,
          Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨fun h => hI.2 (h ▸ hu), hu⟩⟩
    · intro J _; rw [Finset.card_map]
  · have hv_notMem : ∀ J : Finset ↑(G.setClosedNeighborhood {v})ᶜ,
        v ∉ J.map (Function.Embedding.subtype _) := by
      intro J hv
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists] at hv
      rcases hv with ⟨u, hu, _, hEq⟩
      exact hu (mem_setClosedNeighborhood_singleton_iff.mpr (Or.inl hEq))
    refine (Finset.sum_bij
      (fun J _ => insert v (J.map (Function.Embedding.subtype _))) ?_ ?_ ?_ ?_).symm
    · intro J hJ
      rw [Finset.mem_filter, mem_indepFinsets, not_not]
      have hJind := (mem_indepFinsets _ J).mp hJ
      refine ⟨fun x hx y hy hxy hadj => ?_, Finset.mem_insert_self v _⟩
      simp only [Finset.coe_insert, Finset.coe_map, Function.Embedding.coe_subtype,
        Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
      · exact hxy rfl
      · exact y'.property (mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr hadj))
      · exact x'.property (mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr hadj.symm))
      · exact hJind hx' hy' (fun h => hxy (congrArg Subtype.val h)) hadj
    · intro J₁ _ J₂ _ hEq
      have hmap : J₁.map (Function.Embedding.subtype _) =
          J₂.map (Function.Embedding.subtype _) := by
        have := congrArg (fun S => S.erase v) hEq
        simpa [Finset.erase_insert (hv_notMem J₁), Finset.erase_insert (hv_notMem J₂)] using this
      exact Finset.map_injective _ hmap
    · intro I hI
      rw [Finset.mem_filter, mem_indepFinsets, not_not] at hI
      let J : Finset ↑(G.setClosedNeighborhood {v})ᶜ :=
        (I.erase v).preimage Subtype.val Subtype.val_injective.injOn
      refine ⟨J, ?_, ?_⟩
      · rw [mem_indepFinsets]
        intro x hx y hy hxy hadj
        have hxI : x.val ∈ (I : Set V) := (by simpa [J] using hx : x.val ∈ I ∧ x.val ≠ v).1
        have hyI : y.val ∈ (I : Set V) := (by simpa [J] using hy : y.val ∈ I ∧ y.val ≠ v).1
        exact hI.1 hxI hyI (fun h => hxy (Subtype.ext h)) hadj
      · ext u
        simp only [J, Finset.mem_insert, Finset.mem_map, Finset.mem_preimage,
          Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_erase, Set.mem_compl_iff,
          mem_setClosedNeighborhood_singleton_iff, not_or]
        constructor
        · rintro (rfl | ⟨w, _, ⟨_, hwI⟩, rfl⟩)
          · exact hI.2
          · exact hwI
        · intro huI
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr ⟨u, ⟨huv, fun hadj => hI.1 hI.2 huI (Ne.symm huv) hadj⟩, ⟨huv, huI⟩, rfl⟩
    · intro J _
      rw [Finset.card_insert_of_notMem (hv_notMem J), Finset.card_map, pow_succ']

/-- Evaluating the Gutman--Harary deletion-contraction identity at `-1` gives
`I(G; -1) = I(G - v; -1) - I(G - N[v]; -1)`. -/
theorem eval_neg_one_independencePolynomial_eq_sub [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype ({v}ᶜ : Set V)] [Fintype ↑(G.setClosedNeighborhood {v})ᶜ] :
    G.independencePolynomial.eval (-1) =
      (G.induce ({v}ᶜ : Set V)).independencePolynomial.eval (-1) -
        (G.induce (G.setClosedNeighborhood {v})ᶜ).independencePolynomial.eval (-1) := by
  rw [independencePolynomial_eq_delete_add_X_mul_delete_closedNeighbor G v,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  ring

/-- If `G` has an isolated vertex, then `I(G; -1) = 0`. -/
theorem eval_neg_one_independencePolynomial_eq_zero_of_isolated [Fintype V] (G : SimpleGraph V)
    {v : V} (hv : ∀ w, ¬ G.Adj v w) :
    G.independencePolynomial.eval (-1) = 0 := by
  classical
  have hN : G.setClosedNeighborhood {v} = {v} := by
    ext w; simp [hv w]
  have hiso : G.induce ({v}ᶜ : Set V) ≃g G.induce (G.setClosedNeighborhood {v})ᶜ :=
    { toFun := fun ⟨u, hu⟩ => ⟨u, by rw [hN]; exact hu⟩
      invFun := fun ⟨u, hu⟩ => ⟨u, by rwa [hN] at hu⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [eval_neg_one_independencePolynomial_eq_sub G v, hiso.independencePolynomial_eq, sub_self]

/-- The independence polynomial of the empty path graph `P_0` is `1`. -/
private theorem independencePolynomial_pathGraph_zero :
    (pathGraph 0).independencePolynomial = 1 :=
  independencePolynomial_isEmpty _

/-- The independence polynomial of the one-vertex path graph `P_1` is `1 + X`. -/
private theorem independencePolynomial_pathGraph_one :
    (pathGraph 1).independencePolynomial = 1 + Polynomial.X := by
  classical
  have : IsEmpty ↑({(0 : Fin 1)}ᶜ : Set (Fin 1)) :=
    ⟨fun ⟨i, hi⟩ => hi (Fin.eq_zero i)⟩
  have : IsEmpty ↑((pathGraph 1).setClosedNeighborhood {(0 : Fin 1)})ᶜ :=
    ⟨fun ⟨i, hi⟩ => hi (mem_setClosedNeighborhood_singleton_iff.mpr (Or.inl (Fin.eq_zero i)))⟩
  rw [independencePolynomial_eq_delete_add_X_mul_delete_closedNeighbor (pathGraph 1) 0,
    independencePolynomial_isEmpty, independencePolynomial_isEmpty, mul_one]

/-- Recurrence `I(P_{n+2}; x) = I(P_{n+1}; x) + x * I(P_n; x)` for path graphs. -/
theorem independencePolynomial_pathGraph_add_two (n : ℕ) :
    (pathGraph (n + 2)).independencePolynomial =
      (pathGraph (n + 1)).independencePolynomial +
        Polynomial.X * (pathGraph n).independencePolynomial := by
  classical
  let v : Fin (n + 2) := Fin.last (n + 1)
  have hiso1 : (pathGraph (n + 2)).induce ({v}ᶜ : Set (Fin (n + 2))) ≃g pathGraph (n + 1) :=
    { toFun := fun x => ⟨x.val.val, by
        have hne : x.val.val ≠ n + 1 := fun h => x.property (Fin.ext h)
        omega⟩
      invFun := fun i => ⟨⟨i.val, by omega⟩, fun h => by
        have := congrArg Fin.val h; simp [v] at this; omega⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl
      map_rel_iff' := by intro a b; simp [pathGraph_adj] }
  have hiso2 :
      (pathGraph (n + 2)).induce ((pathGraph (n + 2)).setClosedNeighborhood {v})ᶜ ≃g
        pathGraph n :=
    { toFun := fun x => ⟨x.val.val, by
        have hnot := x.property
        simp only [Set.mem_compl_iff, mem_setClosedNeighborhood_singleton_iff, not_or,
          pathGraph_adj, v, Fin.val_last] at hnot
        have hne1 : x.val.val ≠ n + 1 := fun h => hnot.1 (Fin.ext h)
        have hne2 : x.val.val ≠ n := fun h => hnot.2.2 (by omega)
        omega⟩
      invFun := fun i => ⟨⟨i.val, by omega⟩, by
        simp only [Set.mem_compl_iff, mem_setClosedNeighborhood_singleton_iff, not_or,
          pathGraph_adj, v, Fin.val_last]
        refine ⟨fun h => ?_, by omega, by omega⟩
        have := congrArg Fin.val h; simp at this; omega⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl
      map_rel_iff' := by intro a b; simp [pathGraph_adj] }
  rw [independencePolynomial_eq_delete_add_X_mul_delete_closedNeighbor (pathGraph (n + 2)) v,
    hiso1.independencePolynomial_eq, hiso2.independencePolynomial_eq]

/-- Periodic closed form for `I(P_n; -1)` with period `6`. -/
theorem eval_neg_one_independencePolynomial_pathGraph (n : ℕ) :
    (pathGraph n).independencePolynomial.eval (-1) =
      if n % 6 = 0 ∨ n % 6 = 5 then 1
      else if n % 6 = 1 ∨ n % 6 = 4 then 0
      else -1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp [independencePolynomial_pathGraph_one]
    | k + 2 =>
      rw [independencePolynomial_pathGraph_add_two k, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, ih (k + 1) (by omega), ih k (by omega)]
      have hlt : k % 6 < 6 := Nat.mod_lt k (by omega)
      rw [Nat.add_mod k 1 6, Nat.add_mod k 2 6]
      generalize k % 6 = r at hlt
      interval_cases r <;> norm_num

end IndependencePolynomial

section EulerCharacteristic

variable {V : Type u}

/-- The value `I(G; -1)` equals `1 - χ(|Ind_1(G)|)`, where `χ` is the Euler characteristic of
the geometric realization of the independence complex `Ind_1(G)`. -/
theorem eval_neg_one_independencePolynomial_eq_one_sub_eulerChar [Fintype V] (G : SimpleGraph V) :
    G.independencePolynomial.eval (-1) =
      1 - TauCeti.eulerChar
        (AbstractSimplicialComplex.Realization (G.rIndepAbstractComplex (le_refl 1))) := by
  classical
  let K := G.rIndepAbstractComplex (le_refl 1)
  have : Fintype {σ : Finset V // σ ∈ K} := Fintype.ofFinite _
  rw [AbstractSimplicialComplex.eulerChar_realization, finsum_eq_sum_of_fintype,
    independencePolynomial_def, Polynomial.eval_finsetSum,
    ← Finset.add_sum_erase G.indepFinsets _ G.empty_mem_indepFinsets]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Finset.card_empty,
    pow_zero]
  suffices hsum :
      (∑ σ : {σ : Finset V // σ ∈ K}, (-1 : ℤ) ^ (σ.val.card + 1)) =
        -(∑ I ∈ G.indepFinsets.erase ∅, (-1 : ℤ) ^ I.card) by
    rw [hsum, sub_neg_eq_add]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun (σ : {σ : Finset V // σ ∈ K}) _ => σ.val) ?_ ?_ ?_ ?_
  · intro σ _
    have hmem : σ.val ∈ G.rIndepComplex 1 := σ.property
    rw [rIndepComplex_one_eq_indepComplex] at hmem
    exact Finset.mem_erase.mpr ⟨hmem.1.ne_empty, (G.mem_indepFinsets _).mpr hmem.2⟩
  · intro _ _ _ _ hEq; exact Subtype.ext hEq
  · intro I hI
    rcases Finset.mem_erase.mp hI with ⟨hne, hIind⟩
    have hmem : I ∈ K :=
      rIndepComplex_one_eq_indepComplex.mpr
        ⟨Finset.ne_empty_iff_nonempty.mp hne, (G.mem_indepFinsets _).mp hIind⟩
    exact ⟨⟨I, hmem⟩, Finset.mem_univ _, rfl⟩
  · intro σ _; rw [pow_succ, mul_neg_one]

/-- If the geometric realization of the independence complex `Ind_1(G)` is contractible, then
`I(G; -1) = 0`. -/
theorem eval_neg_one_independencePolynomial_eq_zero_of_contractibleSpace [Fintype V]
    (G : SimpleGraph V)
    [ContractibleSpace
      (AbstractSimplicialComplex.Realization (G.rIndepAbstractComplex (le_refl 1)))] :
    G.independencePolynomial.eval (-1) = 0 := by
  rw [eval_neg_one_independencePolynomial_eq_one_sub_eulerChar,
    TauCeti.eulerChar_of_contractibleSpace, sub_self]

end EulerCharacteristic

section ForestIndependenceComplex

private lemma card_compl_setClosedNeighborhood_lt {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : V) [Fintype ↑(G.setClosedNeighborhood {w})ᶜ] :
    Fintype.card ↑(G.setClosedNeighborhood {w})ᶜ < Fintype.card V :=
  Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := w) fun ⟨z, hz⟩ =>
    z.property (by rw [hz]; exact mem_setClosedNeighborhood_singleton_iff.mpr (Or.inl rfl))

private lemma exists_leaf_of_isAcyclic {V : Type u} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ y w : V, G.Adj y w ∧ ∀ u : V, G.Adj y u → u = w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c := G.connectedComponentMk v₀
  obtain ⟨v₁, hv₀₁⟩ := hnoiso v₀
  have hv₀c : v₀ ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
  have hv₁c : v₁ ∈ c.supp := c.mem_supp_of_adj_mem_supp hv₀c hv₀₁
  have : Nontrivial c.supp := ⟨⟨⟨v₀, hv₀c⟩, ⟨v₁, hv₁c⟩, fun h => hv₀₁.ne (congrArg Subtype.val h)⟩⟩
  have htree : c.toSimpleGraph.IsTree := hG.isTree_connectedComponent c
  obtain ⟨y, hdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
  rw [SimpleGraph.degree, Finset.card_eq_one] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  have hyw_c : c.toSimpleGraph.Adj y w :=
    (mem_neighborFinset _ _ _).mp (by rw [hw]; simp)
  refine ⟨y.val, w.val, hyw_c, fun u hyu => ?_⟩
  have hmem : (⟨u, c.mem_supp_of_adj_mem_supp y.property hyu⟩ : c.supp) ∈
      c.toSimpleGraph.neighborFinset y :=
    (mem_neighborFinset _ _ _).mpr hyu
  rw [hw, Finset.mem_singleton] at hmem
  exact congrArg Subtype.val hmem

private lemma eval_neg_one_mem_of_card_le {n : ℕ} :
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V ≤ n → G.IsAcyclic →
        G.independencePolynomial.eval (-1) ∈ ({-1, 0, 1} : Set ℤ) := by
  induction n with
  | zero =>
    intro V _ G hcard _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard)
    simp [independencePolynomial_isEmpty]
  | succ n ih =>
    classical
    intro V _ G hcard hG
    by_cases hemp : IsEmpty V
    · simp [independencePolynomial_isEmpty]
    · have : Nonempty V := not_isEmpty_iff.mp hemp
      by_cases hiso : ∃ v : V, ∀ w : V, ¬ G.Adj v w
      · obtain ⟨v, hv⟩ := hiso
        simp [eval_neg_one_independencePolynomial_eq_zero_of_isolated G hv]
      · push Not at hiso
        obtain ⟨y, w, hyw, huniq⟩ := exists_leaf_of_isAcyclic hG hiso
        have hy_iso : ∀ u : ({w}ᶜ : Set V), ¬ (G.induce ({w}ᶜ : Set V)).Adj ⟨y, hyw.ne⟩ u :=
          fun u hadj => u.property (huniq u.val hadj)
        have hdel0 := eval_neg_one_independencePolynomial_eq_zero_of_isolated _ hy_iso
        have hsub := eval_neg_one_independencePolynomial_eq_sub G w
        rw [hdel0, zero_sub] at hsub
        have hcard_lt := card_compl_setClosedNeighborhood_lt G w
        have hrec := ih (G := G.induce (G.setClosedNeighborhood {w})ᶜ) (by omega) (hG.induce _)
        rw [hsub]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrec ⊢
        rcases hrec with h | h | h <;> simp [h]

/-- For every finite acyclic graph (forest) `G`, evaluating the independence polynomial at `-1`
yields `-1`, `0`, or `1`. -/
theorem IsAcyclic.eval_neg_one_independencePolynomial_mem {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.independencePolynomial.eval (-1) ∈ ({-1, 0, 1} : Set ℤ) :=
  eval_neg_one_mem_of_card_le le_rfl hG

private lemma mem_map_subtype_rIndepComplex_one {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    (U : Set V) (σ : Finset V) :
    σ ∈ ((G.induce U).rIndepComplex 1).map Subtype.val ↔
      σ.Nonempty ∧ G.IsIndepSet (σ : Set V) ∧ (σ : Set V) ⊆ U := by
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [rIndepComplex_one_eq_indepComplex] at hτ
    refine ⟨hτ.1.image _, fun x hx y hy hxy hadj => ?_, ?_⟩
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      exact hτ.2 hx' hy' (fun h => hxy (congrArg Subtype.val h)) hadj
    · rw [Finset.coe_image]
      exact Set.image_subset_iff.mpr fun x _ => x.property
  · rintro ⟨hne, hind, hsub⟩
    let τ : Finset U := σ.preimage Subtype.val Subtype.val_injective.injOn
    have himg : τ.image Subtype.val = σ := by
      ext v
      simp only [τ, Finset.mem_image, Finset.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨hsub hv, hv⟩⟩
    refine ⟨τ, rIndepComplex_one_eq_indepComplex.mpr
      ⟨Finset.image_nonempty.mp (himg.symm ▸ hne), fun x hx y hy hxy hadj => ?_⟩, himg⟩
    exact hind (by simpa [τ] using hx) (by simpa [τ] using hy)
      (fun h => hxy (Subtype.ext h)) hadj

private lemma collapsesTo_delete_neighbors_of_leaf {V : Type u} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) {y w : V} (huniq : ∀ u : V, G.Adj y u → u = w) :
    ∀ F : Finset V, (∀ x ∈ F, G.Adj w x ∧ x ≠ y) →
      PreAbstractSimplicialComplex.CollapsesTo (G.rIndepComplex 1)
        (((G.induce ((F : Set V)ᶜ)).rIndepComplex 1).map Subtype.val) := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    have heq : (((G.induce (((∅ : Finset V) : Set V)ᶜ)).rIndepComplex 1).map Subtype.val) =
        G.rIndepComplex 1 := by
      refine SetLike.ext fun σ => ?_
      rw [mem_map_subtype_rIndepComplex_one, rIndepComplex_one_eq_indepComplex]
      simp
    rw [heq]
  | @insert x F hxF ih =>
    intro hF
    have hx := hF x (Finset.mem_insert_self x F)
    have hF' : ∀ z ∈ F, G.Adj w z ∧ z ≠ y := fun z hz => hF z (Finset.mem_insert_of_mem hz)
    let K := ((G.induce ((F : Set V)ᶜ)).rIndepComplex 1).map Subtype.val
    have hdom : ∀ σ ∈ K, x ∈ σ → insert y σ ∈ K := by
      intro σ hσ hxσ
      rw [mem_map_subtype_rIndepComplex_one] at hσ ⊢
      rcases hσ with ⟨_, hind, hsub⟩
      refine ⟨Finset.insert_nonempty y σ, fun a ha b hb hab hadj => ?_, fun z hz => ?_⟩
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hab rfl
        · have hbw : b = w := huniq b hadj
          subst hbw
          exact hind hb hxσ hx.1.ne hx.1
        · have haw : a = w := huniq a hadj.symm
          subst haw
          exact hind ha hxσ hx.1.ne hx.1
        · exact hind ha hb hab hadj
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
        rcases hz with rfl | hz
        · exact fun hzF => (hF' z hzF).2 rfl
        · exact hsub hz
    have hstep := PreAbstractSimplicialComplex.collapsesTo_deletion_vertex_of_dominated
      hx.2.symm (Set.toFinite _) hdom
    have hdel : PreAbstractSimplicialComplex.deletion K {x} =
        ((G.induce (((insert x F : Finset V) : Set V)ᶜ)).rIndepComplex 1).map Subtype.val := by
      refine SetLike.ext fun σ => ?_
      rw [PreAbstractSimplicialComplex.mem_deletion, mem_map_subtype_rIndepComplex_one,
        mem_map_subtype_rIndepComplex_one]
      simp only [Finset.singleton_subset_iff, Finset.coe_insert,
        Set.subset_compl_iff_disjoint_right, Set.disjoint_insert_right, Finset.mem_coe]
      tauto
    rw [← hdel]
    exact (ih hF').trans hstep

private noncomputable def induceLeafSplitIso {V : Type u} (G : SimpleGraph V) {y w : V}
    (hyw : G.Adj y w) (huniq : ∀ u : V, G.Adj y u → u = w) :
    G.induce (({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ) ≃g
      pathGraph 2 ⊕g G.induce (G.setClosedNeighborhood {w})ᶜ := by
  classical
  have hy_mem : y ∈ ({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ := Or.inl (Or.inl rfl)
  have hw_mem : w ∈ ({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ := Or.inl (Or.inr rfl)
  have hyN : y ∈ G.setClosedNeighborhood {w} :=
    mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr hyw.symm)
  have hwN : w ∈ G.setClosedNeighborhood {w} :=
    mem_setClosedNeighborhood_singleton_iff.mpr (Or.inl rfl)
  have hcompl : ∀ z : ↑(({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ),
      z.val ≠ y → z.val ≠ w → z.val ∈ (G.setClosedNeighborhood {w})ᶜ := fun z hzy hzw =>
    z.property.resolve_left fun h => h.elim hzy hzw
  refine
    { toFun := fun x =>
        if hxy : x.val = y then Sum.inl 0
        else if hxw : x.val = w then Sum.inl 1
        else Sum.inr ⟨x.val, hcompl x hxy hxw⟩
      invFun := fun
        | Sum.inl i => if i = 0 then ⟨y, hy_mem⟩ else ⟨w, hw_mem⟩
        | Sum.inr z => ⟨z.val, Or.inr z.property⟩
      left_inv := fun x => ?_
      right_inv := ?_
      map_rel_iff' := fun {a b} => ?_ }
  · by_cases hxy : x.val = y
    · simp [hxy, Subtype.ext_iff]
    · by_cases hxw : x.val = w
      · simp [hxw, hyw.ne', Subtype.ext_iff]
      · simp [hxy, hxw]
  · rintro (i | z)
    · fin_cases i
      · simp
      · simp [hyw.ne']
    · have hzy : z.val ≠ y := fun h => z.property (by rw [h]; exact hyN)
      have hzw : z.val ≠ w := fun h => z.property (by rw [h]; exact hwN)
      simp [hzy, hzw]
  · simp only [Equiv.coe_fn_mk]
    by_cases hay : a.val = y
    · by_cases hby : b.val = y
      · simp [hay, hby]
      · by_cases hbw : b.val = w
        · simp [hay, hbw, hyw.ne', pathGraph_adj, hyw]
        · simp only [hay, hby, hbw, ↓reduceDIte]
          exact ⟨fun h => False.elim (not_adj_sum_inl_inr _ _ h), fun hadj => by
            change G.Adj a.val b.val at hadj
            rw [hay] at hadj
            exact False.elim (hbw (huniq b.val hadj))⟩
    · by_cases haw : a.val = w
      · by_cases hby : b.val = y
        · simp [haw, hby, hyw.ne', pathGraph_adj, hyw.symm]
        · by_cases hbw : b.val = w
          · simp [haw, hbw, hyw.ne']
          · simp only [haw, hyw.ne', hby, hbw, ↓reduceDIte]
            exact ⟨fun h => False.elim (not_adj_sum_inl_inr _ _ h), fun hadj => by
              change G.Adj a.val b.val at hadj
              rw [haw] at hadj
              exact False.elim
                (hcompl b hby hbw (mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr hadj)))⟩
      · by_cases hby : b.val = y
        · simp only [hay, haw, hby, ↓reduceDIte]
          exact ⟨fun h => False.elim (not_adj_sum_inl_inr _ _ h.symm), fun hadj => by
            change G.Adj a.val b.val at hadj
            rw [hby] at hadj
            exact False.elim (haw (huniq a.val hadj.symm))⟩
        · by_cases hbw : b.val = w
          · simp only [hay, haw, hbw, hyw.ne', ↓reduceDIte]
            exact ⟨fun h => False.elim (not_adj_sum_inl_inr _ _ h.symm), fun hadj => by
              change G.Adj a.val b.val at hadj
              rw [hbw] at hadj
              exact False.elim (hcompl a hay haw
                (mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr hadj.symm)))⟩
          · simp [hay, haw, hby, hbw]

private lemma collapsible_rIndepComplex_one_of_card_le {n : ℕ} :
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V ≤ n → G.IsAcyclic → G.independencePolynomial.eval (-1) = 0 →
        PreAbstractSimplicialComplex.Collapsible (G.rIndepComplex 1) := by
  induction n with
  | zero =>
    intro V _ G hcard _ h0
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard)
    simp [independencePolynomial_isEmpty] at h0
  | succ n ih =>
    classical
    intro V _ G hcard hG h0
    by_cases hemp : IsEmpty V
    · simp [independencePolynomial_isEmpty] at h0
    · have : Nonempty V := not_isEmpty_iff.mp hemp
      by_cases hiso : ∃ v : V, ∀ w : V, ¬ G.Adj v w
      · obtain ⟨v, hv⟩ := hiso
        have hcone : PreAbstractSimplicialComplex.IsCone (G.rIndepComplex 1) v := by
          refine ⟨rIndepComplex_one_eq_indepComplex.mpr
            ⟨Finset.singleton_nonempty v, by simp [IsIndepSet]⟩, fun σ hσ => ?_⟩
          rw [rIndepComplex_one_eq_indepComplex] at hσ ⊢
          refine ⟨Finset.insert_nonempty v σ, fun a ha b hb hab hadj => ?_⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact hab rfl
          · exact hv b hadj
          · exact hv a hadj.symm
          · exact hσ.2 ha hb hab hadj
        exact hcone.collapsible (Set.toFinite _)
      · push Not at hiso
        obtain ⟨y, w, hyw, huniq⟩ := exists_leaf_of_isAcyclic hG hiso
        have hy_iso : ∀ u : ({w}ᶜ : Set V), ¬ (G.induce ({w}ᶜ : Set V)).Adj ⟨y, hyw.ne⟩ u :=
          fun u hadj => u.property (huniq u.val hadj)
        have hdel0 := eval_neg_one_independencePolynomial_eq_zero_of_isolated _ hy_iso
        have hsub := eval_neg_one_independencePolynomial_eq_sub G w
        rw [h0, hdel0, zero_sub] at hsub
        have hH0 :
            (G.induce (G.setClosedNeighborhood {w})ᶜ).independencePolynomial.eval (-1) = 0 := by
          omega
        have hcard_lt := card_compl_setClosedNeighborhood_lt G w
        have hHcol := ih (G := G.induce (G.setClosedNeighborhood {w})ᶜ)
          (by omega) (hG.induce _) hH0
        let F : Finset V := Finset.univ.filter fun x => G.Adj w x ∧ x ≠ y
        have hcol1 := collapsesTo_delete_neighbors_of_leaf G huniq F
          (fun x hx => (Finset.mem_filter.mp hx).2)
        have hFcompl : ((F : Set V)ᶜ) = ({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ := by
          ext v
          simp only [F, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            mem_setClosedNeighborhood_singleton_iff, not_and, not_or]
          constructor
          · intro hv
            by_cases hvy : v = y
            · exact Or.inl (Or.inl hvy)
            · by_cases hvw : v = w
              · exact Or.inl (Or.inr hvw)
              · exact Or.inr ⟨hvw, fun hadj => hv hadj hvy⟩
          · rintro ((rfl | rfl) | ⟨_, hnad⟩) hadj hne
            · exact hne rfl
            · exact G.loopless.irrefl v hadj
            · exact hnad hadj
        have hjoin_col : PreAbstractSimplicialComplex.Collapsible
            ((G.induce (({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ)).rIndepComplex 1) := by
          let e := induceLeafSplitIso G hyw huniq
          rw [← PreAbstractSimplicialComplex.Collapsible.map_equiv_iff e.toEquiv]
          change PreAbstractSimplicialComplex.Collapsible
            (((G.induce (({y, w} : Set V) ∪ (G.setClosedNeighborhood {w})ᶜ)).rIndepComplex 1).map e)
          rw [rIndepComplex_map_of_iso 1 e, rIndepComplex_sum]
          exact PreAbstractSimplicialComplex.collapsible_join_right (Set.toFinite _) hHcol
        rw [← hFcompl] at hjoin_col
        exact (hjoin_col.map Subtype.val Subtype.val_injective).of_collapsesTo hcol1

/-- If `G` is a finite acyclic graph (forest) with `I(G; -1) = 0`, then its independence complex
`G.rIndepComplex 1` is simplicially collapsible. -/
theorem IsAcyclic.collapsible_rIndepComplex_one_of_eval_neg_one_eq_zero {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (h0 : G.independencePolynomial.eval (-1) = 0) :
    PreAbstractSimplicialComplex.Collapsible (G.rIndepComplex 1) :=
  collapsible_rIndepComplex_one_of_card_le le_rfl hG h0

/-- For a finite acyclic graph (forest) `G`, the geometric realization of its independence complex
`Ind_1(G)` is contractible if and only if `I(G; -1) = 0`. -/
theorem IsAcyclic.contractibleSpace_realization_rIndepAbstractComplex_iff {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) :
    ContractibleSpace
      (AbstractSimplicialComplex.Realization (G.rIndepAbstractComplex (le_refl 1))) ↔
      G.independencePolynomial.eval (-1) = 0 :=
  ⟨fun _ => G.eval_neg_one_independencePolynomial_eq_zero_of_contractibleSpace,
    fun h0 =>
      (hG.collapsible_rIndepComplex_one_of_eval_neg_one_eq_zero h0).contractibleSpace_realization⟩

end ForestIndependenceComplex

section Witnesses

/-- Concrete contractible forest witness: the independence complex of `P_4` has contractible
geometric realization (since `I(P_4; -1) = 0`). -/
theorem contractibleSpace_realization_rIndepAbstractComplex_pathGraph_four :
    ContractibleSpace
      (AbstractSimplicialComplex.Realization
        ((pathGraph 4).rIndepAbstractComplex (le_refl 1))) :=
  (isAcyclic_pathGraph 4).contractibleSpace_realization_rIndepAbstractComplex_iff.mpr
    (by simp [eval_neg_one_independencePolynomial_pathGraph])

/-- Concrete non-contractible forest witness: the independence complex of `P_2` does not have
contractible geometric realization (since `I(P_2; -1) = -1 ≠ 0`). -/
theorem not_contractibleSpace_realization_rIndepAbstractComplex_pathGraph_two :
    ¬ ContractibleSpace
      (AbstractSimplicialComplex.Realization
        ((pathGraph 2).rIndepAbstractComplex (le_refl 1))) := by
  intro h
  have h0 := (isAcyclic_pathGraph 2).contractibleSpace_realization_rIndepAbstractComplex_iff.mp h
  simp [eval_neg_one_independencePolynomial_pathGraph] at h0

/-- Concrete witness for the value `+1`: `I(P_5; -1) = 1`. -/
theorem eval_neg_one_independencePolynomial_pathGraph_five :
    (pathGraph 5).independencePolynomial.eval (-1) = 1 := by
  simp [eval_neg_one_independencePolynomial_pathGraph]

end Witnesses

end SimpleGraph
