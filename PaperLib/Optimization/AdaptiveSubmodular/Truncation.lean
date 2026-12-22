module

public import PaperLib.Optimization.AdaptiveSubmodular.Policy

/-!
# Policy Truncation and Adaptive-Monotonicity Concatenation Laws

This module develops level-`t` truncation for deterministic decision trees (`DetTree`), reduced
deterministic policies (`DetPolicy`), and randomized adaptive policies (`AdaptivePolicy`),
together with concatenation commutativity and adaptive-monotonicity comparison laws (Golovin and
Krause 2011, *Adaptive Submodularity: Theory and Applications in Active Learning and Stochastic
Optimization*, JAIR 42, 427–486) under standard Lean axioms:

* **Deterministic tree and policy truncation (`DetTree.truncate`, `DetPolicy.truncate`)**:
  depth-`t` truncation preserving `DetTree.IsReduced`, subset inclusion and horizon monotonicity,
  cardinality bound `≤ t`, and sub-realization monotonicity of `DetPolicy.finalObs`.
* **Randomized truncation and concatenation symmetry (`AdaptivePolicy.truncate`,
  `AdaptivePolicy.expectedUtility_concat_comm`)**: pushforward truncation, Dirac compatibility,
  expected utility expansion, cardinality and hereditary feasibility, and symmetry
  `(π₁.concat π₂).expectedUtility f p = (π₂.concat π₁).expectedUtility f p`.
* **Adaptive monotonicity laws**: `IsAdaptiveMonotone.expectedUtility_le_concat_left`,
  `IsAdaptiveMonotone.expectedUtility_le_concat_right`,
  `IsAdaptiveMonotone.expectedUtility_truncate_mono`, and
  `IsAdaptiveMonotone.expectedUtility_truncate_le`, plus a `Fin 2` strict-increase benchmark
  `exists_expectedUtility_truncate_strict_lt`.

## Main declarations

* `AdaptiveSubmodular.DetTree.truncate`, `AdaptiveSubmodular.DetTree.IsReduced.truncate`,
  `AdaptiveSubmodular.DetTree.IsReduced.truncate_eq_self`,
  `AdaptiveSubmodular.DetTree.selectedSet_truncate_subset`,
  `AdaptiveSubmodular.DetTree.selectedSet_truncate_mono`,
  `AdaptiveSubmodular.DetTree.card_selectedSet_truncate_le`.
* `AdaptiveSubmodular.DetPolicy.truncate`, `AdaptiveSubmodular.DetPolicy.truncate_def`,
  `AdaptiveSubmodular.DetPolicy.truncate_eq_self`,
  `AdaptiveSubmodular.DetPolicy.selectedSet_truncate_subset`,
  `AdaptiveSubmodular.DetPolicy.selectedSet_truncate_mono`,
  `AdaptiveSubmodular.DetPolicy.card_selectedSet_truncate_le`,
  `AdaptiveSubmodular.DetPolicy.le_finalObs_of_le`,
  `AdaptiveSubmodular.DetPolicy.finalObs_truncate_le`.
* `AdaptiveSubmodular.AdaptivePolicy.truncate`, `AdaptiveSubmodular.AdaptivePolicy.truncate_def`,
  `AdaptiveSubmodular.AdaptivePolicy.truncate_eq_self`,
  `AdaptiveSubmodular.AdaptivePolicy.expectedUtility_truncate`,
  `AdaptiveSubmodular.AdaptivePolicy.isFeasiblePolicy_truncate_cardLe`,
  `AdaptiveSubmodular.AdaptivePolicy.isFeasiblePolicy_truncate_of_hereditary`,
  `AdaptiveSubmodular.AdaptivePolicy.expectedUtility_concat_comm`.
* `AdaptiveSubmodular.IsAdaptiveMonotone.expectedUtility_le_concat_left`,
  `AdaptiveSubmodular.IsAdaptiveMonotone.expectedUtility_le_concat_right`,
  `AdaptiveSubmodular.IsAdaptiveMonotone.expectedUtility_truncate_mono`,
  `AdaptiveSubmodular.IsAdaptiveMonotone.expectedUtility_truncate_le`,
  `AdaptiveSubmodular.exists_expectedUtility_truncate_strict_lt`.

## References

* Shaojie Tang, *Robust Adaptive Submodular Maximization*, arXiv:2107.11333 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators NNReal ENNReal

namespace AdaptiveSubmodular

/-! ### Deterministic tree truncation -/

namespace DetTree

section Truncate
variable {E O : Type*}

/-- Truncate a deterministic decision tree to depth at most `t`, stopping immediately (`done`)
once `t` steps have been taken. -/
def truncate : ℕ → DetTree E O → DetTree E O
  | 0, _ => .done
  | _ + 1, .done => .done
  | t + 1, .pick e next => .pick e (fun o ↦ truncate t (next o))

/-- Truncating any decision tree to depth `0` yields `done`. -/
@[simp] theorem truncate_zero (tr : DetTree E O) : tr.truncate 0 = .done := by rfl

/-- Truncating the terminal tree `done` at any depth yields `done`. -/
@[simp] theorem truncate_done (t : ℕ) : (done : DetTree E O).truncate t = .done := by
  cases t <;> rfl

/-- Truncating `pick e next` to depth `t + 1` picks `e` and truncates each continuation `next o`
to depth `t`. -/
@[simp] theorem truncate_succ_pick (t : ℕ) (e : E) (next : O → DetTree E O) :
    (pick e next).truncate (t + 1) = pick e (fun o ↦ (next o).truncate t) := by rfl

/-- Truncation preserves non-redundancy `IsReduced ψ`. -/
theorem IsReduced.truncate {ψ : PartialRealization E O} {tr : DetTree E O}
    (htr : tr.IsReduced ψ) (t : ℕ) : (tr.truncate t).IsReduced ψ := by
  induction t generalizing ψ tr with
  | zero => exact isReduced_done ψ
  | succ t ih =>
    cases tr with
    | done => exact isReduced_done ψ
    | pick e next =>
      rcases htr with ⟨he, hnext⟩
      exact ⟨he, fun o ↦ ih (hnext o)⟩

/-- Along any realization `φ`, the truncated tree `tr.truncate t` selects a subset of
`tr.selectedSet φ`. -/
theorem selectedSet_truncate_subset (tr : DetTree E O) (t : ℕ) (φ : E → O) :
    (tr.truncate t).selectedSet φ ⊆ tr.selectedSet φ := by
  classical
  induction t generalizing tr with
  | zero => simp
  | succ t ih =>
    cases tr with
    | done => simp
    | pick e next =>
      simp only [truncate_succ_pick, selectedSet_pick]
      exact Finset.insert_subset_insert e (ih (next (φ e)))

/-- Along any realization `φ`, `s ↦ (tr.truncate s).selectedSet φ` is monotone in the horizon. -/
theorem selectedSet_truncate_mono (tr : DetTree E O) {s t : ℕ} (hst : s ≤ t) (φ : E → O) :
    (tr.truncate s).selectedSet φ ⊆ (tr.truncate t).selectedSet φ := by
  classical
  induction s generalizing tr t with
  | zero => simp
  | succ s ih =>
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hst' : s ≤ t' := Nat.le_of_succ_le_succ hst
    cases tr with
    | done => simp
    | pick e next =>
      simp only [truncate_succ_pick, selectedSet_pick]
      exact Finset.insert_subset_insert e (ih (next (φ e)) hst')

/-- The truncated tree `tr.truncate t` selects at most `t` items along every realization `φ`. -/
theorem card_selectedSet_truncate_le (tr : DetTree E O) (t : ℕ) (φ : E → O) :
    ((tr.truncate t).selectedSet φ).card ≤ t := by
  classical
  induction t generalizing tr with
  | zero => simp
  | succ t ih =>
    cases tr with
    | done => simp
    | pick e next =>
      simp only [truncate_succ_pick, selectedSet_pick]
      exact (Finset.card_insert_le e _).trans (Nat.succ_le_succ (ih (next (φ e))))

end Truncate

end DetTree

/-! ### Reduced deterministic policy truncation -/

namespace DetPolicy

section Truncate
variable {E O : Type*}

/-- Truncate a reduced deterministic policy `d` to depth at most `t`. -/
def truncate (t : ℕ) (d : DetPolicy E O) : DetPolicy E O :=
  ⟨d.tree.truncate t, d.reduced.truncate t⟩

/-- Definitional formula for `DetPolicy.truncate`. -/
theorem truncate_def (t : ℕ) (d : DetPolicy E O) :
    d.truncate t = ⟨d.tree.truncate t, d.reduced.truncate t⟩ := by rfl

/-- Underlying decision tree of `d.truncate t`. -/
@[simp] theorem tree_truncate (t : ℕ) (d : DetPolicy E O) :
    (d.truncate t).tree = d.tree.truncate t := by rfl

/-- Truncating any deterministic policy to depth `0` yields `DetPolicy.done`. -/
@[simp] theorem truncate_zero (d : DetPolicy E O) : d.truncate 0 = .done := by
  ext : 1
  rw [tree_truncate, DetTree.truncate_zero]
  rfl

/-- Truncating `DetPolicy.done` at any depth yields `DetPolicy.done`. -/
@[simp] theorem truncate_done (t : ℕ) : (done : DetPolicy E O).truncate t = .done := by
  ext : 1
  rw [tree_truncate]
  change DetTree.done.truncate t = .done
  exact DetTree.truncate_done t

/-- Along every realization `φ`, `(d.truncate t).selectedSet φ ⊆ d.selectedSet φ`. -/
theorem selectedSet_truncate_subset (d : DetPolicy E O) (t : ℕ) (φ : E → O) :
    (d.truncate t).selectedSet φ ⊆ d.selectedSet φ :=
  DetTree.selectedSet_truncate_subset d.tree t φ

/-- Along every realization `φ`, `s ↦ (d.truncate s).selectedSet φ` is monotone in `s`. -/
theorem selectedSet_truncate_mono (d : DetPolicy E O) {s t : ℕ} (hst : s ≤ t) (φ : E → O) :
    (d.truncate s).selectedSet φ ⊆ (d.truncate t).selectedSet φ :=
  DetTree.selectedSet_truncate_mono d.tree hst φ

/-- Along every realization `φ`, `d.truncate t` selects at most `t` items. -/
theorem card_selectedSet_truncate_le (d : DetPolicy E O) (t : ℕ) (φ : E → O) :
    ((d.truncate t).selectedSet φ).card ≤ t :=
  DetTree.card_selectedSet_truncate_le d.tree t φ

/-- Along every realization `φ`, the final observed partial realization of `d.truncate s` is a
sub-realization of that of `d.truncate t` whenever `s ≤ t`. -/
theorem le_finalObs_of_le (d : DetPolicy E O) {s t : ℕ} (hst : s ≤ t) (φ : E → O) :
    (d.truncate s).finalObs φ ≤ (d.truncate t).finalObs φ :=
  PartialRealization.ofRestrict_mono φ (selectedSet_truncate_mono d hst φ)

/-- Along every realization `φ`, `(d.truncate t).finalObs φ ≤ d.finalObs φ`. -/
theorem finalObs_truncate_le (d : DetPolicy E O) (t : ℕ) (φ : E → O) :
    (d.truncate t).finalObs φ ≤ d.finalObs φ :=
  PartialRealization.ofRestrict_mono φ (selectedSet_truncate_subset d t φ)

end Truncate

end DetPolicy

/-! ### Randomized policy truncation and concatenation symmetry -/

namespace AdaptivePolicy

section TruncateAndConcat
variable {E O : Type*}

/-- Truncate a randomized adaptive policy `π` to horizon `t` by pushing `π.law` forward along
`DetPolicy.truncate t`. -/
noncomputable def truncate (t : ℕ) (π : AdaptivePolicy E O) : AdaptivePolicy E O :=
  ⟨π.law.map (DetPolicy.truncate t)⟩

/-- Definitional formula for `AdaptivePolicy.truncate`. -/
theorem truncate_def (t : ℕ) (π : AdaptivePolicy E O) :
    π.truncate t = ⟨π.law.map (DetPolicy.truncate t)⟩ := by rfl

/-- Probability law of `π.truncate t`. -/
@[simp] theorem law_truncate (t : ℕ) (π : AdaptivePolicy E O) :
    (π.truncate t).law = π.law.map (DetPolicy.truncate t) := by rfl

/-- Truncating a Dirac deterministic policy `ofDet d` equals `ofDet (d.truncate t)`. -/
@[simp] theorem ofDet_truncate (t : ℕ) (d : DetPolicy E O) :
    (ofDet d).truncate t = ofDet (d.truncate t) := by
  ext : 1
  simp [law_truncate, law_ofDet, PMF.pure_map]

/-- Truncating any randomized adaptive policy to horizon `0` yields `AdaptivePolicy.done`. -/
@[simp] theorem truncate_zero (π : AdaptivePolicy E O) : π.truncate 0 = .done := by
  ext : 1
  rw [law_truncate]
  change π.law.map (DetPolicy.truncate 0) = PMF.pure DetPolicy.done
  have hfn : DetPolicy.truncate (E := E) (O := O) 0 =
      Function.const (DetPolicy E O) DetPolicy.done :=
    funext DetPolicy.truncate_zero
  rw [hfn, PMF.map_const]

/-- Expected utility of a truncated randomized policy `π.truncate t` expands as the
`π.law`-weighted average of `(ofDet (d.truncate t)).expectedUtility f p`. -/
theorem expectedUtility_truncate [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (t : ℕ) (π : AdaptivePolicy E O) :
    (π.truncate t).expectedUtility f p =
      ∑ d : DetPolicy E O, (π.law d).toReal * (ofDet (d.truncate t)).expectedUtility f p := by
  classical
  rw [expectedUtility_eq_sum_ofDet]
  have hmap : ∀ d' : DetPolicy E O, ((π.truncate t).law d').toReal =
      ∑ d : DetPolicy E O, if d' = d.truncate t then (π.law d).toReal else 0 := fun d' ↦ by
    rw [law_truncate, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun d _ ↦ by split_ifs <;> simp [π.law.apply_ne_top d])]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Truncating any adaptive policy `π` to horizon `t ≤ k` yields a policy feasible for the
cardinality constraint `{S : Finset E | S.card ≤ k}`. -/
theorem isFeasiblePolicy_truncate_cardLe {t k : ℕ} (htk : t ≤ k) (p : PMF (E → O))
    (π : AdaptivePolicy E O) :
    (π.truncate t).IsFeasiblePolicy {S : Finset E | S.card ≤ k} p := by
  intro d hd φ _
  rw [law_truncate, PMF.mem_support_map_iff] at hd
  rcases hd with ⟨d', _, rfl⟩
  exact (DetPolicy.card_selectedSet_truncate_le d' t φ).trans htk

/-- Truncation preserves feasibility under any hereditary constraint family `ℱ`. -/
theorem isFeasiblePolicy_truncate_of_hereditary {ℱ : Set (Finset E)}
    (hℱ : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ) {p : PMF (E → O)} {π : AdaptivePolicy E O}
    (hπ : π.IsFeasiblePolicy ℱ p) (t : ℕ) : (π.truncate t).IsFeasiblePolicy ℱ p := by
  intro d hd φ hφ
  rw [law_truncate, PMF.mem_support_map_iff] at hd
  rcases hd with ⟨d', hd', rfl⟩
  exact hℱ (DetPolicy.selectedSet_truncate_subset d' t φ) (hπ d' hd' φ hφ)

/-- Concatenation of independent randomized adaptive policies is commutative in expected
utility. -/
theorem expectedUtility_concat_comm [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (π₁ π₂ : AdaptivePolicy E O) :
    (π₁.concat π₂).expectedUtility f p = (π₂.concat π₁).expectedUtility f p := by
  classical
  rw [expectedUtility_concat, expectedUtility_concat, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ ?_
  have heq : (ofDet (d₁.concat d₂)).expectedUtility f p =
      (ofDet (d₂.concat d₁)).expectedUtility f p := by
    simp only [expectedUtility_ofDet, DetPolicy.selectedSet_concat, Finset.union_comm]
  rw [heq]
  ring

end TruncateAndConcat

end AdaptivePolicy

/-! ### Adaptive monotonicity of concatenation and truncation -/

section Monotonicity
variable {E O : Type*}

private lemma sum_extend_partition [Fintype E] [Fintype O] [DecidableEq E]
    {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) (g : O → (E → O) → ℝ) :
    (∑ φ : E → O, if ψ.ConsistentWith φ then g (φ e) φ else 0) =
      ∑ o : O, ∑ φ : E → O, if (ψ.extend e o).ConsistentWith φ then g o φ else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  by_cases hψ : ψ.ConsistentWith φ
  · simp only [PartialRealization.extend_consistentWith_iff he, hψ, true_and, ↓reduceIte,
      Finset.sum_ite_eq, Finset.mem_univ]
  · simp only [PartialRealization.extend_consistentWith_iff he, hψ, false_and, ↓reduceIte,
      Finset.sum_const_zero]

private lemma sum_consistentWith_tree_gain_nonneg [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p) :
    ∀ (tr : DetTree E O) (ψ : PartialRealization E O),
      0 ≤ ∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * (f (ψ.dom ∪ tr.selectedSet φ) φ - f ψ.dom φ) else 0
  | .done, ψ => by simp
  | .pick e next, ψ => by
      by_cases he : e ∈ ψ.dom
      · let o₀ : O := ψ.val ⟨e, he⟩
        have heq : (∑ φ : E → O, if ψ.ConsistentWith φ then
            (p φ).toReal * (f (ψ.dom ∪ (DetTree.pick e next).selectedSet φ) φ - f ψ.dom φ)
            else 0) = ∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * (f (ψ.dom ∪ (next o₀).selectedSet φ) φ - f ψ.dom φ) else 0 :=
          Finset.sum_congr rfl fun φ _ ↦ by
            by_cases hc : ψ.ConsistentWith φ
            · have hunion : ψ.dom ∪ (DetTree.pick e next).selectedSet φ =
                  ψ.dom ∪ (next o₀).selectedSet φ := by
                rw [DetTree.selectedSet_pick, (hc ⟨e, he⟩).symm, Finset.union_insert,
                  Finset.insert_eq_of_mem (Finset.mem_union_left _ he)]
              simp only [hc, ↓reduceIte, hunion]
            · simp only [hc, ↓reduceIte]
        rw [heq]
        exact sum_consistentWith_tree_gain_nonneg hmono (next o₀) ψ
      · have hsplit : (∑ φ : E → O, if ψ.ConsistentWith φ then
            (p φ).toReal * (f (ψ.dom ∪ (DetTree.pick e next).selectedSet φ) φ - f ψ.dom φ)
            else 0) =
            (∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0) +
            ∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * (f ((ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ) φ -
                f (ψ.extend e (φ e)).dom φ) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          by_cases hc : ψ.ConsistentWith φ
          · have hdom : ψ.dom ∪ (DetTree.pick e next).selectedSet φ =
                (ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ := by
              rw [DetTree.selectedSet_pick, PartialRealization.dom_extend, Finset.union_insert,
                Finset.insert_union]
            simp only [hc, ↓reduceIte, hdom, PartialRealization.dom_extend]
            ring
          · simp only [hc, ↓reduceIte, add_zero]
        have hhead : 0 ≤ ∑ φ : E → O, if ψ.ConsistentWith φ then
            (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0 := by
          rw [← probConsistent_mul_condMarginal]
          rcases (probConsistent_nonneg p ψ).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul]
          · exact mul_nonneg hpos.le (hmono.condMarginal_nonneg hpos e)
        have htail : 0 ≤ ∑ φ : E → O, if ψ.ConsistentWith φ then
            (p φ).toReal * (f ((ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ) φ -
              f (ψ.extend e (φ e)).dom φ) else 0 := by
          rw [sum_extend_partition he (fun o φ ↦
            (p φ).toReal * (f ((ψ.extend e o).dom ∪ (next o).selectedSet φ) φ -
              f (ψ.extend e o).dom φ))]
          exact Finset.sum_nonneg fun o _ ↦
            sum_consistentWith_tree_gain_nonneg hmono (next o) (ψ.extend e o)
        rw [hsplit]
        exact add_nonneg hhead htail

private lemma det_expectedUtility_le_concat_left [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p)
    (d₁ d₂ : DetPolicy E O) :
    (AdaptivePolicy.ofDet d₁).expectedUtility f p ≤
      (AdaptivePolicy.ofDet (d₁.concat d₂)).expectedUtility f p := by
  classical
  rw [← sub_nonneg, AdaptivePolicy.expectedUtility_ofDet, AdaptivePolicy.expectedUtility_ofDet,
    ← Finset.sum_sub_distrib]
  simp only [DetPolicy.selectedSet_concat, ← mul_sub]
  rw [← Finset.sum_fiberwise_of_maps_to (g := d₁.finalObs)
    (t := Finset.univ.image d₁.finalObs) (fun φ hφ ↦ Finset.mem_image_of_mem _ hφ)]
  refine Finset.sum_nonneg fun ψ hψ ↦ ?_
  rcases Finset.mem_image.mp hψ with ⟨φ₁, _, rfl⟩
  have hfib : Finset.univ.filter (fun φ ↦ d₁.finalObs φ = d₁.finalObs φ₁) =
      Finset.univ.filter (fun φ ↦ (d₁.finalObs φ₁).ConsistentWith φ) := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq_comm, d₁.finalObs_eq_iff_consistentWith]
  have heq : (∑ φ ∈ Finset.univ.filter (fun φ ↦ d₁.finalObs φ = d₁.finalObs φ₁),
      (p φ).toReal * (f (d₁.selectedSet φ ∪ d₂.selectedSet φ) φ - f (d₁.selectedSet φ) φ)) =
      ∑ φ : E → O, if (d₁.finalObs φ₁).ConsistentWith φ then
        (p φ).toReal * (f ((d₁.finalObs φ₁).dom ∪ d₂.tree.selectedSet φ) φ -
          f (d₁.finalObs φ₁).dom φ) else 0 := by
    rw [← Finset.sum_filter, ← hfib]
    refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    have hdom : d₁.selectedSet φ = (d₁.finalObs φ₁).dom := by
      rw [← d₁.dom_finalObs φ, (Finset.mem_filter.mp hφ).2]
    rw [hdom, DetPolicy.selectedSet_def]
  rw [heq]
  exact sum_consistentWith_tree_gain_nonneg hmono d₂.tree (d₁.finalObs φ₁)

/-- **Left-Concatenation Adaptive Monotonicity**: for any adaptive monotone objective `(f, p)` and
randomized policies `π₁, π₂`, concatenating `π₂` after `π₁` never decreases expected utility. -/
theorem IsAdaptiveMonotone.expectedUtility_le_concat_left [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p)
    (π₁ π₂ : AdaptivePolicy E O) :
    π₁.expectedUtility f p ≤ (π₁.concat π₂).expectedUtility f p := by
  rw [AdaptivePolicy.expectedUtility_eq_sum_ofDet, AdaptivePolicy.expectedUtility_concat]
  have hbase : (∑ d₁ : DetPolicy E O,
      (π₁.law d₁).toReal * (AdaptivePolicy.ofDet d₁).expectedUtility f p) =
      ∑ d₁ : DetPolicy E O, ∑ d₂ : DetPolicy E O,
        (π₁.law d₁).toReal * (π₂.law d₂).toReal *
          (AdaptivePolicy.ofDet d₁).expectedUtility f p := by
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [← mul_one ((π₁.law d₁).toReal * (AdaptivePolicy.ofDet d₁).expectedUtility f p),
      ← PMF.sum_toReal_eq_one π₂.law, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d₂ _ ↦ by ring
  rw [hbase]
  refine Finset.sum_le_sum fun d₁ _ ↦ Finset.sum_le_sum fun d₂ _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (det_expectedUtility_le_concat_left hmono d₁ d₂)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- **Right-Concatenation Adaptive Monotonicity**: for any adaptive monotone objective `(f, p)`
and randomized policies `π₁, π₂`, prepending `π₁` before `π₂` never decreases expected utility. -/
theorem IsAdaptiveMonotone.expectedUtility_le_concat_right [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p)
    (π₁ π₂ : AdaptivePolicy E O) :
    π₂.expectedUtility f p ≤ (π₁.concat π₂).expectedUtility f p :=
  (hmono.expectedUtility_le_concat_left π₂ π₁).trans_eq
    (AdaptivePolicy.expectedUtility_concat_comm f p π₂ π₁)

private lemma sum_consistentWith_truncate_mono_nonneg [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p) :
    ∀ (s t : ℕ) (_hst : s ≤ t) (tr : DetTree E O) (ψ : PartialRealization E O)
      (_htr : tr.IsReduced ψ),
      0 ≤ ∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * (f (ψ.dom ∪ (tr.truncate t).selectedSet φ) φ -
          f (ψ.dom ∪ (tr.truncate s).selectedSet φ) φ) else 0
  | 0, t, _, tr, ψ, _ => by
      simpa only [DetTree.truncate_zero, DetTree.selectedSet_done, Finset.union_empty] using
        sum_consistentWith_tree_gain_nonneg hmono (tr.truncate t) ψ
  | s + 1, t, hst, tr, ψ, htr => by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      have hst' : s ≤ t' := Nat.le_of_succ_le_succ hst
      cases tr with
      | done => simp
      | pick e next =>
        rcases htr with ⟨he, hnext⟩
        have hpart : (∑ φ : E → O, if ψ.ConsistentWith φ then
            (p φ).toReal *
              (f (ψ.dom ∪ ((DetTree.pick e next).truncate (t' + 1)).selectedSet φ) φ -
               f (ψ.dom ∪ ((DetTree.pick e next).truncate (s + 1)).selectedSet φ) φ) else 0) =
            ∑ o : O, ∑ φ : E → O, if (ψ.extend e o).ConsistentWith φ then
              (p φ).toReal * (f ((ψ.extend e o).dom ∪ ((next o).truncate t').selectedSet φ) φ -
                f ((ψ.extend e o).dom ∪ ((next o).truncate s).selectedSet φ) φ) else 0 := by
          rw [← sum_extend_partition he (fun o φ ↦
            (p φ).toReal * (f ((ψ.extend e o).dom ∪ ((next o).truncate t').selectedSet φ) φ -
              f ((ψ.extend e o).dom ∪ ((next o).truncate s).selectedSet φ) φ))]
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          by_cases hc : ψ.ConsistentWith φ
          · have hdomS : ψ.dom ∪ ((DetTree.pick e next).truncate (s + 1)).selectedSet φ =
                (ψ.extend e (φ e)).dom ∪ ((next (φ e)).truncate s).selectedSet φ := by
              rw [DetTree.truncate_succ_pick, DetTree.selectedSet_pick,
                PartialRealization.dom_extend, Finset.union_insert, Finset.insert_union]
            have hdomT : ψ.dom ∪ ((DetTree.pick e next).truncate (t' + 1)).selectedSet φ =
                (ψ.extend e (φ e)).dom ∪ ((next (φ e)).truncate t').selectedSet φ := by
              rw [DetTree.truncate_succ_pick, DetTree.selectedSet_pick,
                PartialRealization.dom_extend, Finset.union_insert, Finset.insert_union]
            simp only [hc, ↓reduceIte, hdomS, hdomT]
          · simp only [hc, ↓reduceIte]
        rw [hpart]
        exact Finset.sum_nonneg fun o _ ↦
          sum_consistentWith_truncate_mono_nonneg hmono s t' hst' (next o) (ψ.extend e o)
            (hnext o)

private lemma tree_truncate_eq_self [Fintype E] [DecidableEq E] :
    ∀ (n : ℕ) {ψ : PartialRealization E O} {tr : DetTree E O} {t : ℕ},
      tr.IsReduced ψ → (Finset.univ \ ψ.dom).card ≤ n → n ≤ t → tr.truncate t = tr
  | 0, ψ, tr, t, htr, hcard, _ => by
      have hempty : Finset.univ \ ψ.dom = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      cases tr with
      | done => exact DetTree.truncate_done t
      | pick e next =>
        exact False.elim (Finset.notMem_empty e
          (hempty ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, htr.1⟩))
  | n + 1, ψ, tr, t, htr, hcard, hnt => by
      cases tr with
      | done => exact DetTree.truncate_done t
      | pick e next =>
        rcases htr with ⟨he, hnext⟩
        have hmem : e ∈ Finset.univ \ ψ.dom := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
        have hpos : 1 ≤ (Finset.univ \ ψ.dom).card := Finset.card_pos.mpr ⟨e, hmem⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        rw [DetTree.truncate_succ_pick]
        congr 1
        funext o
        have hsdiff : Finset.univ \ (ψ.extend e o).dom = (Finset.univ \ ψ.dom).erase e := by
          ext x
          simp only [PartialRealization.dom_extend, Finset.mem_sdiff, Finset.mem_univ,
            true_and, Finset.mem_insert, not_or, Finset.mem_erase, ne_eq]
        have hcard' : (Finset.univ \ (ψ.extend e o).dom).card ≤ n := by
          rw [hsdiff, Finset.card_erase_of_mem hmem]
          omega
        exact tree_truncate_eq_self n (hnext o) hcard' (by omega)

/-- Truncating a reduced decision tree starting from `ψ` at depth at least
`(Finset.univ \ ψ.dom).card` leaves it unchanged. -/
theorem DetTree.IsReduced.truncate_eq_self [Fintype E] [DecidableEq E]
    {ψ : PartialRealization E O} {tr : DetTree E O} {t : ℕ}
    (htr : tr.IsReduced ψ) (ht : (Finset.univ \ ψ.dom).card ≤ t) :
    tr.truncate t = tr :=
  tree_truncate_eq_self (Finset.univ \ ψ.dom).card htr le_rfl ht

/-- Truncating a reduced deterministic policy at depth at least `Fintype.card E` leaves it
unchanged. -/
theorem DetPolicy.truncate_eq_self [Fintype E] {t : ℕ} (ht : Fintype.card E ≤ t)
    (d : DetPolicy E O) : d.truncate t = d := by
  classical
  ext : 1
  rw [DetPolicy.tree_truncate]
  exact tree_truncate_eq_self (Fintype.card E) d.reduced (by simp) ht

/-- Truncating a randomized adaptive policy at horizon at least `Fintype.card E` leaves it
unchanged. -/
theorem AdaptivePolicy.truncate_eq_self [Fintype E] {t : ℕ} (ht : Fintype.card E ≤ t)
    (π : AdaptivePolicy E O) : π.truncate t = π := by
  ext : 1
  rw [AdaptivePolicy.law_truncate]
  have hfn : DetPolicy.truncate (E := E) (O := O) t = id :=
    funext fun d ↦ DetPolicy.truncate_eq_self ht d
  rw [hfn]
  ext d
  simp

/-- **Horizon Monotonicity of Truncation**: for an adaptive monotone objective `(f, p)` and any
randomized policy `π`, `t ↦ (π.truncate t).expectedUtility f p` is monotone in the horizon `t`. -/
theorem IsAdaptiveMonotone.expectedUtility_truncate_mono [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p)
    (π : AdaptivePolicy E O) {s t : ℕ} (hst : s ≤ t) :
    (π.truncate s).expectedUtility f p ≤ (π.truncate t).expectedUtility f p := by
  classical
  rw [AdaptivePolicy.expectedUtility_truncate, AdaptivePolicy.expectedUtility_truncate]
  refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [← sub_nonneg, AdaptivePolicy.expectedUtility_ofDet, AdaptivePolicy.expectedUtility_ofDet,
    ← Finset.sum_sub_distrib]
  have hbot := sum_consistentWith_truncate_mono_nonneg hmono s t hst d.tree ⊥ d.reduced
  simpa only [PartialRealization.bot_consistentWith, ↓reduceIte, PartialRealization.dom_bot,
    Finset.empty_union, DetPolicy.selectedSet_def, DetPolicy.tree_truncate, ← mul_sub] using hbot

/-- **Truncation Upper Bound**: for an adaptive monotone objective `(f, p)` and any randomized
policy `π`, truncating `π` at any depth `t` achieves expected utility at most that of `π`. -/
theorem IsAdaptiveMonotone.expectedUtility_truncate_le [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p)
    (π : AdaptivePolicy E O) (t : ℕ) :
    (π.truncate t).expectedUtility f p ≤ π.expectedUtility f p := by
  rcases le_total t (Fintype.card E) with ht | ht
  · calc (π.truncate t).expectedUtility f p
        ≤ (π.truncate (Fintype.card E)).expectedUtility f p :=
          hmono.expectedUtility_truncate_mono π ht
      _ = π.expectedUtility f p := by rw [AdaptivePolicy.truncate_eq_self le_rfl π]
  · rw [AdaptivePolicy.truncate_eq_self ht π]

end Monotonicity

/-! ### Non-degenerate `Fin 2` strict-increase truncation benchmark -/

section Benchmark

private def benchPairToFun (q : Bool × Bool) : Fin 2 → Bool :=
  fun i ↦ if i = 0 then q.1 else q.2

private def benchPairEquiv : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun := benchPairToFun
  invFun φ := (φ 0, φ 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private lemma sum_finTwo_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ φ : Fin 2 → Bool, g φ =
      g (benchPairToFun (false, false)) + g (benchPairToFun (false, true)) +
      g (benchPairToFun (true, false)) + g (benchPairToFun (true, true)) := by
  rw [← benchPairEquiv.sum_comp]
  simp only [benchPairEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

private noncomputable def benchPMF : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun _ ↦ ((4⁻¹ : ℝ≥0) : ℝ≥0∞)) (by
    rw [sum_finTwo_bool]
    norm_cast
    norm_num)

private def benchFn (S : Finset (Fin 2)) (φ : Fin 2 → Bool) : ℝ :=
  ∑ e ∈ S, if φ e then 2 else 1

private lemma benchFn_monotone (φ : Fin 2 → Bool) : Monotone (fun S ↦ benchFn S φ) :=
  fun _ _ hAB ↦ Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ by split_ifs <;> norm_num

private def benchFlip (e : Fin 2) (φ : Fin 2 → Bool) : Fin 2 → Bool :=
  fun i ↦ if i = e then !φ e else φ i

private def benchFlipEquiv (e : Fin 2) : (Fin 2 → Bool) ≃ (Fin 2 → Bool) where
  toFun := benchFlip e
  invFun := benchFlip e
  left_inv φ := funext fun i ↦ by by_cases h : i = e <;> simp [benchFlip, h]
  right_inv φ := funext fun i ↦ by by_cases h : i = e <;> simp [benchFlip, h]

private lemma condMarginal_benchFn {e : Fin 2} {ψ : PartialRealization (Fin 2) Bool}
    (he : e ∉ ψ.dom) (hpos : 0 < probConsistent benchPMF ψ) :
    condMarginal benchFn benchPMF e ψ = 3 / 2 := by
  have hdiff : ∀ φ : Fin 2 → Bool,
      benchFn (insert e ψ.dom) φ - benchFn ψ.dom φ = if φ e then 2 else 1 := fun φ ↦ by
    simp only [benchFn, Finset.sum_insert he, add_sub_cancel_right]
  let g : (Fin 2 → Bool) → ℝ := fun φ ↦
    if ψ.ConsistentWith φ then (benchPMF φ).toReal * (if φ e then 2 else 1) else 0
  have hflip_cons : ∀ φ, ψ.ConsistentWith (benchFlip e φ) ↔ ψ.ConsistentWith φ := fun φ ↦
    forall_congr' fun x ↦ by
      have hx : x.val ≠ e := fun h ↦ he (h ▸ x.property)
      simp [benchFlip, hx]
  have hg_sum : ∑ φ, g (benchFlip e φ) = ∑ φ, g φ := (benchFlipEquiv e).sum_comp g
  have hdouble : (∑ φ, g φ) + ∑ φ, g φ = 3 * probConsistent benchPMF ψ := by
    conv_lhs => rhs; rw [← hg_sum]
    rw [← Finset.sum_add_distrib, probConsistent_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    simp only [g, hflip_cons, show benchPMF (benchFlip e φ) = benchPMF φ from rfl]
    by_cases hc : ψ.ConsistentWith φ
    · have h3 : (if φ e then (2 : ℝ) else 1) + (if benchFlip e φ e then 2 else 1) = 3 := by
        simp only [benchFlip, ↓reduceIte]; cases φ e <;> norm_num
      simp only [hc, ↓reduceIte]
      rw [← mul_add, h3, mul_comm]
    · simp only [hc, ↓reduceIte, add_zero, mul_zero]
  rw [condMarginal_def]
  simp_rw [hdiff]
  change (∑ φ, g φ) / probConsistent benchPMF ψ = 3 / 2
  rw [show ∑ φ, g φ = (3 / 2) * probConsistent benchPMF ψ by linarith,
    mul_div_cancel_right₀ _ hpos.ne']

private def benchDet : DetPolicy (Fin 2) Bool :=
  ⟨.pick 0 (fun b ↦ if b then .pick 1 (fun _ ↦ .done) else .done),
    ⟨Finset.notMem_empty 0, fun b ↦ by
      cases b
      · exact DetTree.isReduced_done _
      · exact ⟨by decide, fun _ ↦ DetTree.isReduced_done _⟩⟩⟩

/-- **Non-Degenerate Strict Truncation Benchmark**: on `Fin 2` with `Bool` observations and the
uniform prior `p φ = 1 / 4`, there exist a normalized nonnegative adaptive-monotone and
adaptive-submodular objective `f` and an adaptive branching policy `π` whose truncated expected
utilities strictly increase across horizons `0 < 1 < 2` (`0 < 3 / 2 < 9 / 4`). -/
theorem exists_expectedUtility_truncate_strict_lt :
    ∃ (f : Finset (Fin 2) → (Fin 2 → Bool) → ℝ) (p : PMF (Fin 2 → Bool))
      (π : AdaptivePolicy (Fin 2) Bool),
      (∀ φ, (p φ).toReal = 1 / 4) ∧
      (∀ S φ, 0 ≤ f S φ) ∧ (∀ φ, f ∅ φ = 0) ∧
      IsAdaptiveMonotone f p ∧ IsAdaptiveSubmodular f p ∧
      (π.truncate 0).expectedUtility f p = 0 ∧
      (π.truncate 1).expectedUtility f p = 3 / 2 ∧
      (π.truncate 2).expectedUtility f p = 9 / 4 ∧
      (π.truncate 0).expectedUtility f p < (π.truncate 1).expectedUtility f p ∧
      (π.truncate 1).expectedUtility f p < (π.truncate 2).expectedUtility f p := by
  let π : AdaptivePolicy (Fin 2) Bool := AdaptivePolicy.ofDet benchDet
  have h0 : (π.truncate 0).expectedUtility benchFn benchPMF = 0 := by
    rw [AdaptivePolicy.truncate_zero, AdaptivePolicy.expectedUtility_done, emptyExpected_def,
      sum_finTwo_bool]
    simp [benchFn]
  have h1 : (π.truncate 1).expectedUtility benchFn benchPMF = 3 / 2 := by
    rw [show π = AdaptivePolicy.ofDet benchDet from rfl, AdaptivePolicy.ofDet_truncate,
      AdaptivePolicy.expectedUtility_ofDet, sum_finTwo_bool]
    have hsel : ∀ φ : Fin 2 → Bool, (benchDet.truncate 1).selectedSet φ = {0} := fun φ ↦ by
      rw [DetPolicy.selectedSet_def, DetPolicy.tree_truncate]
      change (DetTree.pick 0 (fun b ↦ if b then .pick 1 (fun _ ↦ .done) else .done) |>.truncate 1
        ).selectedSet φ = {0}
      simp only [DetTree.truncate_succ_pick, DetTree.truncate_zero, DetTree.selectedSet_pick,
        DetTree.selectedSet_done, Finset.insert_empty]
    simp_rw [hsel]
    simp only [benchPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_inv,
      NNReal.coe_ofNat, benchFn, Finset.sum_singleton, benchPairToFun]
    norm_num
  have h2 : (π.truncate 2).expectedUtility benchFn benchPMF = 9 / 4 := by
    rw [show π = AdaptivePolicy.ofDet benchDet from rfl, AdaptivePolicy.ofDet_truncate,
      AdaptivePolicy.expectedUtility_ofDet, sum_finTwo_bool]
    have hsel : ∀ φ : Fin 2 → Bool, (benchDet.truncate 2).selectedSet φ =
        if φ 0 then {0, 1} else {0} := fun φ ↦ by
      rw [DetPolicy.selectedSet_def, DetPolicy.tree_truncate]
      change (DetTree.pick 0 (fun b ↦ if b then .pick 1 (fun _ ↦ .done) else .done) |>.truncate 2
        ).selectedSet φ = _
      simp only [DetTree.truncate_succ_pick, DetTree.selectedSet_pick]
      cases φ 0 <;> simp
    simp_rw [hsel]
    have hsum01 : ∀ φ : Fin 2 → Bool,
        benchFn {0, 1} φ = (if φ 0 then 2 else 1) + (if φ 1 then 2 else 1) := fun φ ↦ by
      simp [benchFn, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    have hsum0 : ∀ φ : Fin 2 → Bool, benchFn {0} φ = if φ 0 then 2 else 1 := fun φ ↦ by
      simp [benchFn]
    simp only [benchPairToFun, ↓reduceIte, Bool.false_eq_true, hsum0, hsum01, benchPMF,
      PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat]
    norm_num
  refine ⟨benchFn, benchPMF, π, ?_, ?_, ?_,
    isAdaptiveMonotone_of_forall_monotone _ benchFn_monotone,
    ?_, h0, h1, h2, by linarith, by linarith⟩
  · intro φ
    simp only [benchPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_inv,
      NNReal.coe_ofNat]
    norm_num
  · intro S φ
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  · intro φ
    simp [benchFn]
  · intro ψ ψ' hle hψ' e he
    have hψ : 0 < probConsistent benchPMF ψ :=
      lt_of_lt_of_le hψ' (probConsistent_anti benchPMF hle)
    rw [condMarginal_benchFn he hψ',
      condMarginal_benchFn (fun h ↦ he (PartialRealization.dom_mono hle h)) hψ]

end Benchmark

end AdaptiveSubmodular
