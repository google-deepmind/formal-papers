module

public import PaperLib.Optimization.AdaptiveSubmodular.Policy

/-!
# Canonical IIA Argmax and Weighted Hereditary Adaptive Greedy Policies

This module develops canonical Independence-of-Irrelevant-Alternatives (IIA) score maximization and
weighted hereditary adaptive greedy decision-tree policies over finite ground sets:

* **Canonical IIA tie-breaking (`argmaxScore`)**: score maximization on nonempty finite subsets
  `F : Finset E` breaking ties via `WellOrderingRel` on `E` alone, guaranteeing subset IIA
  consistency `argmaxScore_eq_of_subset` without `[DecidableEq E]`.
* **Weighted hereditary adaptive greedy (`hereditaryGreedyDet`, `hereditaryGreedySampled`)**:
  density-greedy adaptive decision trees maximizing `condMarginal f p x ψ / w x` over feasible
  positive-marginal candidates `greedyCandidates`, together with subset, hereditary feasibility, and
  `policyRange` bounds.

## Main declarations

* `AdaptiveSubmodular.argmaxScore`, `AdaptiveSubmodular.argmaxScore_mem`,
  `AdaptiveSubmodular.score_le_argmaxScore`, `AdaptiveSubmodular.argmaxScore_eq_of_subset`,
  `AdaptiveSubmodular.argmaxScore_congr`.
* `AdaptiveSubmodular.greedyCandidates`, `AdaptiveSubmodular.hereditaryGreedyTree`,
  `AdaptiveSubmodular.hereditaryGreedyDet`, `AdaptiveSubmodular.hereditaryGreedySampled`,
  `AdaptiveSubmodular.selectedSet_hereditaryGreedyDet_subset`,
  `AdaptiveSubmodular.selectedSet_hereditaryGreedyDet_mem`,
  `AdaptiveSubmodular.isFeasiblePolicy_hereditaryGreedySampled`,
  `AdaptiveSubmodular.policyRange_hereditaryGreedyDet_subset`.

## References

* Shaojie Tang, *Beyond Pointwise Submodularity: Non-Monotone Adaptive Submodular Maximization
  subject to Knapsack and $k$-System Constraints*, arXiv:2104.04853 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace AdaptiveSubmodular

/-! ### Canonical IIA tie-breaking maximizer (`argmaxScore`) -/

section ArgmaxScore
variable {E : Type*}

private def scoreStrictLT (score : E → ℝ) (x y : E) : Prop :=
  score x < score y ∨ (score x = score y ∧ WellOrderingRel y x)

private lemma scoreStrictLT_irrefl (score : E → ℝ) (x : E) : ¬ scoreStrictLT score x x := by
  rintro (hlt | ⟨_, hwo⟩)
  · exact lt_irrefl _ hlt
  · exact irrefl_of WellOrderingRel x hwo

private lemma scoreStrictLT_trans {score : E → ℝ} {x y z : E}
    (hxy : scoreStrictLT score x y) (hyz : scoreStrictLT score y z) : scoreStrictLT score x z := by
  rcases hxy with hlt1 | ⟨heq1, hwo1⟩
  · rcases hyz with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (hlt1.trans hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
  · rcases hyz with hlt2 | ⟨heq2, hwo2⟩
    · exact Or.inl (heq1.symm ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, _root_.trans hwo2 hwo1⟩

private lemma scoreStrictLT_trichotomous (score : E → ℝ) (x y : E) :
    scoreStrictLT score x y ∨ x = y ∨ scoreStrictLT score y x := by
  rcases lt_trichotomy (score x) (score y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases trichotomous_of WellOrderingRel y x with hyx | hxy_eq | hxy
    · exact Or.inl (Or.inr ⟨heq, hyx⟩)
    · exact Or.inr (Or.inl hxy_eq.symm)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hxy⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Existence of a unique global-well-order tie-broken score maximizer on any nonempty `Finset`. -/
theorem exists_score_max_aux (score : E → ℝ) (F : Finset E) (hF : F.Nonempty) :
    ∃ m ∈ F, ∀ x ∈ F,
      x = m ∨ score x < score m ∨ (score x = score m ∧ WellOrderingRel m x) := by
  classical
  change ∃ m ∈ F, ∀ x ∈ F, x = m ∨ scoreStrictLT score x m
  induction F using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hF)
  | @insert a s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih hs
      rcases scoreStrictLT_trichotomous score a m with ham | rfl | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inr ham
        · exact hmax x hxs
      · exact ⟨a, Finset.mem_insert_self a s, fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Or.inl rfl
          · exact hmax x hxs⟩
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · rcases hmax x hxs with rfl | hxm
          · exact Or.inr hma
          · exact Or.inr (scoreStrictLT_trans hxm hma)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ Or.inl (Finset.mem_singleton.mp hx)⟩

private lemma score_max_unique {score : E → ℝ} {F : Finset E} {m₁ m₂ : E}
    (hm₁F : m₁ ∈ F) (hm₂F : m₂ ∈ F)
    (hm₁ : ∀ x ∈ F, x = m₁ ∨ score x < score m₁ ∨ (score x = score m₁ ∧ WellOrderingRel m₁ x))
    (hm₂ : ∀ x ∈ F, x = m₂ ∨ score x < score m₂ ∨ (score x = score m₂ ∧ WellOrderingRel m₂ x)) :
    m₁ = m₂ := by
  rcases hm₁ m₂ hm₂F with rfl | h1
  · rfl
  · rcases hm₂ m₁ hm₁F with rfl | h2
    · rfl
    · exact False.elim (scoreStrictLT_irrefl score m₂ (scoreStrictLT_trans h1 h2))

/-- Canonical score maximizer on a nonempty finite set `F : Finset E`, breaking ties via a fixed
global well-order on `E` independent of `F` so Subset IIA holds without `[DecidableEq E]`. -/
noncomputable def argmaxScore (score : E → ℝ) (F : Finset E) (hF : F.Nonempty) : E :=
  Classical.choose (show ∃ m ∈ F, ∀ x ∈ F,
      x = m ∨ score x < score m ∨ (score x = score m ∧ WellOrderingRel m x) from
    exists_score_max_aux score F hF)

private lemma argmaxScore_spec (score : E → ℝ) (F : Finset E) (hF : F.Nonempty) :
    argmaxScore score F hF ∈ F ∧ ∀ x ∈ F,
      x = argmaxScore score F hF ∨ score x < score (argmaxScore score F hF) ∨
        (score x = score (argmaxScore score F hF) ∧ WellOrderingRel (argmaxScore score F hF) x) :=
  Classical.choose_spec (show ∃ m ∈ F, ∀ x ∈ F,
      x = m ∨ score x < score m ∨ (score x = score m ∧ WellOrderingRel m x) from
    exists_score_max_aux score F hF)

/-- `argmaxScore score F hF` belongs to `F`. -/
theorem argmaxScore_mem (score : E → ℝ) (F : Finset E) (hF : F.Nonempty) :
    argmaxScore score F hF ∈ F := (argmaxScore_spec score F hF).1

/-- Every element of `F` has score at most that of `argmaxScore score F hF`. -/
theorem score_le_argmaxScore (score : E → ℝ) (F : Finset E) (hF : F.Nonempty) {e : E}
    (he : e ∈ F) : score e ≤ score (argmaxScore score F hF) := by
  rcases (argmaxScore_spec score F hF).2 e he with h_eq | hlt | ⟨heq, _⟩
  · rw [h_eq]
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- **Subset Independence of Irrelevant Alternatives (IIA)**: if `A ⊆ B` and
`argmaxScore score B hB ∈ A`, then `argmaxScore score A hA = argmaxScore score B hB`. -/
theorem argmaxScore_eq_of_subset (score : E → ℝ) {A B : Finset E} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAB : A ⊆ B) (hmem : argmaxScore score B hB ∈ A) :
    argmaxScore score A hA = argmaxScore score B hB :=
  score_max_unique (argmaxScore_spec score A hA).1 hmem (argmaxScore_spec score A hA).2
    (fun x hxA ↦ (argmaxScore_spec score B hB).2 x (hAB hxA))

/-- Congruence of `argmaxScore` under pointwise score equality on `F`. -/
theorem argmaxScore_congr {s₁ s₂ : E → ℝ} {F : Finset E} (hF : F.Nonempty)
    (h : ∀ e ∈ F, s₁ e = s₂ e) : argmaxScore s₁ F hF = argmaxScore s₂ F hF := by
  have h1 := argmaxScore_spec s₁ F hF; have h2 := argmaxScore_spec s₂ F hF
  refine score_max_unique h1.1 h2.1 (fun x hxF ↦ ?_) h2.2
  rcases h1.2 x hxF with rfl | hlt | ⟨heq, hwo⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (h x hxF ▸ h _ h1.1 ▸ hlt))
  · exact Or.inr (Or.inr ⟨(h x hxF).symm.trans (heq.trans (h _ h1.1)), hwo⟩)

end ArgmaxScore

/-! ### Weighted hereditary adaptive greedy policy -/

section HereditaryGreedy
variable {E O : Type*} [Fintype E] [Fintype O]

/-- Feasible positive-marginal candidate pool inside `U` at partial realization `ψ`: items `e ∈ U`
with `insert e ψ.dom ∈ ℱ` and `0 < condMarginal f p e ψ`. -/
noncomputable def greedyCandidates (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (U : Finset E) (ψ : PartialRealization E O) : Finset E := by
  classical
  exact U.filter (fun e ↦ insert e ψ.dom ∈ ℱ ∧ 0 < condMarginal f p e ψ)

/-- Membership characterization for `greedyCandidates` when `[DecidableEq E]` is available. -/
@[simp, grind =]
theorem mem_greedyCandidates_iff [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    {ℱ : Set (Finset E)} {U : Finset E} {ψ : PartialRealization E O} {e : E} :
    e ∈ greedyCandidates f p ℱ U ψ ↔
      e ∈ U ∧ insert e ψ.dom ∈ ℱ ∧ 0 < condMarginal f p e ψ := by
  unfold greedyCandidates
  convert Finset.mem_filter

/-- Every element of `greedyCandidates f p ℱ U ψ` belongs to `U`. -/
theorem greedyCandidates_subset (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (U : Finset E) (ψ : PartialRealization E O) :
    greedyCandidates f p ℱ U ψ ⊆ U := by
  classical
  exact fun _ he ↦ (mem_greedyCandidates_iff.mp he).1

/-- Filtering `U ∩ S` for greedy candidates coincides with intersecting `greedyCandidates` on `U`
with `S`. -/
theorem greedyCandidates_inter [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (U S : Finset E) (ψ : PartialRealization E O) :
    greedyCandidates f p ℱ (U ∩ S) ψ = greedyCandidates f p ℱ U ψ ∩ S := by
  ext e; simp only [mem_greedyCandidates_iff, Finset.mem_inter]; tauto

/-- Fuel-bounded auxiliary tree constructor for `hereditaryGreedyTree`. -/
noncomputable def hereditaryGreedyTreeAux (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) :
    ℕ → Finset E → PartialRealization E O → DetTree E O
  | 0, _, _ => .done
  | n + 1, U, ψ =>
      if hF : (greedyCandidates f p ℱ U ψ).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
        .pick e (fun o ↦
          hereditaryGreedyTreeAux f p ℱ w n (by classical exact U.erase e) (ψ.extend e o))
      else .done

/-- Adaptive decision tree of the weighted hereditary greedy algorithm starting from candidate pool
`U` and partial realization `ψ`, selecting at each node the candidate maximizing density
`condMarginal f p x ψ / w x`. -/
noncomputable def hereditaryGreedyTree (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (U : Finset E) (ψ : PartialRealization E O) :
    DetTree E O :=
  hereditaryGreedyTreeAux f p ℱ w U.card U ψ

/-- Unfolding `hereditaryGreedyTree` when no feasible positive-marginal candidate remains. -/
theorem hereditaryGreedyTree_of_not_nonempty (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (U : Finset E) (ψ : PartialRealization E O)
    (hF : ¬ (greedyCandidates f p ℱ U ψ).Nonempty) :
    hereditaryGreedyTree f p ℱ w U ψ = .done := by
  unfold hereditaryGreedyTree
  cases U.card with
  | zero => rfl
  | succ n => simp only [hereditaryGreedyTreeAux, hF, ↓reduceDIte]

/-- Unfolding `hereditaryGreedyTree` when `greedyCandidates f p ℱ U ψ` is nonempty. -/
theorem hereditaryGreedyTree_of_nonempty [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (U : Finset E)
    (ψ : PartialRealization E O) (hF : (greedyCandidates f p ℱ U ψ).Nonempty) :
    hereditaryGreedyTree f p ℱ w U ψ =
      let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
      .pick e (fun o ↦ hereditaryGreedyTree f p ℱ w (U.erase e) (ψ.extend e o)) := by
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have heU : e ∈ U := greedyCandidates_subset f p ℱ U ψ (argmaxScore_mem _ _ hF)
  have hcard : U.card = (U.erase e).card + 1 := (Finset.card_erase_add_one heU).symm
  unfold hereditaryGreedyTree; conv_lhs => rw [hcard]
  simp only [hereditaryGreedyTreeAux, hF, ↓reduceDIte]
  congr 1; funext o; congr 1; ext x; simp

/-- Pool-size induction principle for weighted hereditary greedy executions. -/
theorem greedyPool_induction [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)
    (P : Finset E → PartialRealization E O → Prop)
    (hempty : ∀ U ψ, ¬ (greedyCandidates f p ℱ U ψ).Nonempty → P U ψ)
    (hstep : ∀ U ψ (hF : (greedyCandidates f p ℱ U ψ).Nonempty),
      let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
      e ∈ U → insert e ψ.dom ∈ ℱ → 0 < condMarginal f p e ψ →
      (∀ ψ', P (U.erase e) ψ') → P U ψ)
    (U : Finset E) (ψ : PartialRealization E O) : P U ψ := by
  induction hcard : U.card generalizing U ψ with
  | zero =>
    have hU : U = ∅ := Finset.card_eq_zero.mp hcard; subst hU
    exact hempty ∅ ψ fun ⟨x, hx⟩ ↦ Finset.notMem_empty x (greedyCandidates_subset f p ℱ ∅ ψ hx)
  | succ n ih =>
    by_cases hF : (greedyCandidates f p ℱ U ψ).Nonempty
    · let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
      obtain ⟨heU, hm, hp⟩ := mem_greedyCandidates_iff.mp (argmaxScore_mem _ _ hF : e ∈ _)
      exact hstep U ψ hF heU hm hp fun ψ' ↦
        ih (U.erase e) ψ' (by rw [Finset.card_erase_of_mem heU, hcard]; rfl)
    · exact hempty U ψ hF

/-- Whenever `Disjoint U ψ.dom`, `hereditaryGreedyTree f p ℱ w U ψ` satisfies `IsReduced ψ`. -/
theorem isReduced_hereditaryGreedyTree (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (U : Finset E) (ψ : PartialRealization E O)
    (hdisj : Disjoint U ψ.dom) : (hereditaryGreedyTree f p ℱ w U ψ).IsReduced ψ := by
  classical
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ Disjoint U ψ.dom → (hereditaryGreedyTree f p ℱ w U ψ).IsReduced ψ)
    (fun U ψ hF _ ↦ by rw [hereditaryGreedyTree_of_not_nonempty f p ℱ w U ψ hF]; exact trivial)
    (fun U ψ hF heU _ _ ih hdisj ↦ ?_) U ψ hdisj
  rw [hereditaryGreedyTree_of_nonempty f p ℱ w U ψ hF]
  refine ⟨Finset.disjoint_left.mp hdisj heU, fun o ↦ ih (ψ.extend _ o) ?_⟩
  rw [PartialRealization.dom_extend, Finset.disjoint_insert_right]
  exact ⟨Finset.notMem_erase _ U, hdisj.mono_left (Finset.erase_subset _ U)⟩

private lemma selectedSet_hereditaryGreedyTree_subset (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (U : Finset E)
    (ψ : PartialRealization E O) (φ : E → O) :
    (hereditaryGreedyTree f p ℱ w U ψ).selectedSet φ ⊆ U := by
  classical
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ (hereditaryGreedyTree f p ℱ w U ψ).selectedSet φ ⊆ U)
    (fun U ψ hF ↦ by
      rw [hereditaryGreedyTree_of_not_nonempty f p ℱ w U ψ hF, DetTree.selectedSet_done]
      exact Finset.empty_subset U)
    (fun U ψ hF heU _ _ ih ↦ ?_) U ψ
  rw [hereditaryGreedyTree_of_nonempty f p ℱ w U ψ hF, DetTree.selectedSet_pick]
  exact Finset.insert_subset heU ((ih _).trans (Finset.erase_subset _ U))

private lemma dom_union_selectedSet_hereditaryGreedyTree_mem [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)
    (U : Finset E) {ψ : PartialRealization E O} (hψ : ψ.dom ∈ ℱ) (φ : E → O) :
    ψ.dom ∪ (hereditaryGreedyTree f p ℱ w U ψ).selectedSet φ ∈ ℱ := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ ψ.dom ∈ ℱ → ψ.dom ∪ (hereditaryGreedyTree f p ℱ w U ψ).selectedSet φ ∈ ℱ)
    (fun U ψ hF hψ ↦ by
      rw [hereditaryGreedyTree_of_not_nonempty f p ℱ w U ψ hF, DetTree.selectedSet_done,
        Finset.union_empty]; exact hψ)
    (fun U ψ hF _ hm _ ih _ ↦ ?_) U ψ hψ
  rw [hereditaryGreedyTree_of_nonempty f p ℱ w U ψ hF, DetTree.selectedSet_pick]
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have step := ih (ψ.extend e (φ e)) (by rwa [PartialRealization.dom_extend])
  rwa [PartialRealization.dom_extend, Finset.insert_union, ← Finset.union_insert] at step

/-- Deterministic reduced adaptive greedy policy restricted to candidate subset `S : Finset E` with
density weights `w : E → ℝ`. -/
noncomputable def hereditaryGreedyDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) : DetPolicy E O :=
  ⟨hereditaryGreedyTree f p ℱ w S ⊥, isReduced_hereditaryGreedyTree f p ℱ w S ⊥ (by simp)⟩

/-- Bernoulli-subsampled randomized hereditary adaptive greedy policy with parameter `σ`. -/
noncomputable def hereditaryGreedySampled (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (σ : ℝ) : AdaptivePolicy E O :=
  AdaptivePolicy.bernoulliSample σ (hereditaryGreedyDet f p ℱ w)

/-- Definitional formula for `hereditaryGreedySampled` in terms of `AdaptivePolicy.bernoulliSample`
and `hereditaryGreedyDet`. -/
theorem hereditaryGreedySampled_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (σ : ℝ) :
    hereditaryGreedySampled f p ℱ w σ =
      AdaptivePolicy.bernoulliSample σ (hereditaryGreedyDet f p ℱ w) := rfl

/-- The pathwise selected set of `hereditaryGreedyDet f p ℱ w S` equals that of its underlying
decision tree `hereditaryGreedyTree f p ℱ w S ⊥`. -/
@[simp]
theorem selectedSet_hereditaryGreedyDet_eq (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    (hereditaryGreedyDet f p ℱ w S).selectedSet φ =
      (hereditaryGreedyTree f p ℱ w S ⊥).selectedSet φ := rfl

/-- The terminal partial realization of `hereditaryGreedyDet f p ℱ w S` along `φ` restricts `φ` to
its pathwise selected set. -/
@[simp]
theorem finalObs_hereditaryGreedyDet_eq (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    (hereditaryGreedyDet f p ℱ w S).finalObs φ =
      PartialRealization.ofRestrict ((hereditaryGreedyDet f p ℱ w S).selectedSet φ) φ := rfl

/-- Every realization path of `hereditaryGreedyDet f p ℱ w S` selects a subset of `S`. -/
theorem selectedSet_hereditaryGreedyDet_subset (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    (hereditaryGreedyDet f p ℱ w S).selectedSet φ ⊆ S :=
  selectedSet_hereditaryGreedyTree_subset f p ℱ w S ⊥ φ

/-- Whenever `∅ ∈ ℱ`, every realization path of `hereditaryGreedyDet f p ℱ w S` belongs to `ℱ`. -/
theorem selectedSet_hereditaryGreedyDet_mem (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {ℱ : Set (Finset E)} (h0 : ∅ ∈ ℱ) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    (hereditaryGreedyDet f p ℱ w S).selectedSet φ ∈ ℱ := by
  classical
  have h := dom_union_selectedSet_hereditaryGreedyTree_mem f p ℱ w S (ψ := ⊥) (by simpa using h0) φ
  rwa [PartialRealization.dom_bot, Finset.empty_union] at h

/-- Whenever `∅ ∈ ℱ`, `hereditaryGreedySampled f p ℱ w σ` is a feasible adaptive policy in `ℱ`. -/
theorem isFeasiblePolicy_hereditaryGreedySampled (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {ℱ : Set (Finset E)} (h0 : ∅ ∈ ℱ) (w : E → ℝ) (σ : ℝ) :
    (hereditaryGreedySampled f p ℱ w σ).IsFeasiblePolicy ℱ p :=
  AdaptivePolicy.isFeasiblePolicy_bernoulliSample σ fun S φ _ ↦
    selectedSet_hereditaryGreedyDet_mem f p h0 w S φ

/-- The active `policyRange` of `ofDet (hereditaryGreedyDet f p ℱ w S)` is contained in `S`. -/
theorem policyRange_hereditaryGreedyDet_subset (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) :
    (AdaptivePolicy.ofDet (hereditaryGreedyDet f p ℱ w S)).policyRange p ⊆ S :=
  AdaptivePolicy.policyRange_ofDet_subset fun φ _ ↦
    selectedSet_hereditaryGreedyDet_subset f p ℱ w S φ

end HereditaryGreedy

end AdaptiveSubmodular
