module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import PaperLib.Probability.Independence.DependencyGraph

import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Shearer's Measure, Critical Function, Minimality Lemma, and Finite Threshold

Foundations of Shearer's measure on $V \to \mathrm{Bool}$ for a simple graph $G$ on $V$
(Shearer 1985; Scott–Sokal 2005; Mathieu–Temmel 2011): the critical Shearer function $\Xi_W(p)$,
signed Shearer weights $w_{G, p}(\sigma)$ and finite measure `shearerFinMeasure`, the general-index
`IsShearerMeasure` predicate and finite uniqueness, Shearer's minimality lemma, the finite critical
threshold `shearerFinThreshold` with its Scott–Sokal characterization, and concrete witnesses on
`SimpleGraph.pathGraph 2`.

## Main declarations

- `ProbabilityTheory.shearerFunction`, `shearerFunction_insert_of_notMem`,
  `continuous_shearerFunction`, `shearerFunction_map_embedding`, `shearerFunction_induce`.
- `ProbabilityTheory.shearerWeight`, `shearerWeight_eq_pow_mul_shearerFunction`,
  `sum_shearerWeight_allFalse_eq`, `sum_shearerWeight_eq_one`, `sum_shearerWeight_allTrue_on_eq`,
  `shearerWeight_nonneg_iff`, `shearerFinMeasure`.
- `ProbabilityTheory.IsShearerMeasure`, `IsShearerMeasure.measureReal_allFalse_of_isIndepSet`,
  `IsShearerMeasure.measureReal_allTrue_eq_shearerFunction`,
  `IsShearerMeasure.measureReal_restrict_singleton`, `IsShearerMeasure.eq_shearerFinMeasure`.
- `ProbabilityTheory.shearer_minimality_allTrue_and_cond`, `shearer_minimality_allTrue`,
  `shearer_minimality_cond_allTrue`.
- `ProbabilityTheory.shearerFinThreshold`, `isShearerMeasure_shearerFinMeasure`,
  `shearerFunction_mono_of_shearerFinThreshold_le`,
  `shearerFunction_univ_shearerFinThreshold_eq_zero`, `shearerFinThreshold_eq_sSup_univ`,
  `existsUnique_isShearerMeasure_fintype_iff`, `shearerFinThreshold_mono_embedding`.
- `ProbabilityTheory.shearerFunction_pathGraph_two_univ`, `shearerFinThreshold_pathGraph_two`,
  `isShearerMeasure_shearerFinMeasure_pathGraph_two_half`,
  `not_exists_isShearerMeasure_pathGraph_two_quarter`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

section Helpers

private lemma sum_powerset_neg_one_pow_card_real {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) = if s = ∅ then 1 else 0 := by
  simpa [Int.cast_sum, apply_ite Int.cast] using
    congrArg (Int.cast (R := ℝ)) (Finset.sum_powerset_neg_one_pow_card (x := s))

private lemma measurableSet_eval {V : Type*} (v : V) (b : Bool) :
    MeasurableSet {σ : V → Bool | σ v = b} :=
  (measurableSet_singleton b).preimage (measurable_pi_apply v)

private lemma measurableSet_allVal {V : Type*} (W : Finset V) (b : Bool) :
    MeasurableSet {σ : V → Bool | ∀ v ∈ W, σ v = b} := by
  rw [show {σ : V → Bool | ∀ v ∈ W, σ v = b} =
    ⋂ v ∈ W, (fun σ : V → Bool ↦ σ v) ⁻¹' ({b} : Set Bool) by ext σ; simp]
  exact Finset.measurableSet_biInter W fun v _ ↦ measurableSet_eval v b

private lemma measurableSet_allFalse_allTrue {V : Type*} (B A : Finset V) :
    MeasurableSet {σ : V → Bool | (∀ v ∈ B, σ v = false) ∧ (∀ v ∈ A, σ v = true)} :=
  (measurableSet_allVal B false).inter (measurableSet_allVal A true)

private lemma measurableSet_pair_false {V : Type*} (u v : V) :
    MeasurableSet {σ : V → Bool | σ u = false ∧ σ v = false} :=
  (measurableSet_eval u false).inter (measurableSet_eval v false)

private lemma sum_union_disjoint_bij {V : Type*} [DecidableEq V] {B : Finset V}
    {P Q : Finset (Finset V)} (hdisj : ∀ U ∈ P, Disjoint B U)
    (hmap : ∀ U ∈ P, B ∪ U ∈ Q) (hsub : ∀ T ∈ Q, B ⊆ T ∧ T \ B ∈ P)
    (f : Finset V → ℝ) : ∑ U ∈ P, f (B ∪ U) = ∑ T ∈ Q, f T :=
  Finset.sum_nbij (B ∪ ·) hmap (fun U₁ hU₁ U₂ hU₂ heq ↦ by
    simpa [Finset.union_sdiff_cancel_left (hdisj U₁ hU₁),
      Finset.union_sdiff_cancel_left (hdisj U₂ hU₂)] using congrArg (· \ B) heq)
    (fun T hT ↦ ⟨T \ B, (hsub T hT).2, Finset.union_sdiff_of_subset (hsub T hT).1⟩) (fun _ _ ↦ rfl)

private lemma inclusion_exclusion_finset {V : Type*} [DecidableEq V]
    (Φ : Finset V → Finset V → ℝ)
    (hstep : ∀ B A v, v ∉ A → Φ B (insert v A) = Φ B A - Φ (insert v B) A) (B A : Finset V) :
    Φ B A = ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card * Φ (B ∪ U) ∅ := by
  induction A using Finset.induction_on generalizing B with
  | empty => simp
  | @insert v A hv ih =>
    rw [hstep B A v hv, ih B, ih (insert v B), Finset.powerset_insert, Finset.sum_union,
      Finset.sum_image]
    · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hvU : v ∉ U := fun h ↦ hv (Finset.mem_powerset.mp hU h)
      rw [Finset.card_insert_of_notMem hvU, pow_succ', Finset.insert_union, Finset.union_insert]
      ring
    · intro U₁ hU₁ U₂ hU₂ heq
      simpa [Finset.erase_insert (fun h ↦ hv (Finset.mem_powerset.mp hU₁ h)),
        Finset.erase_insert (fun h ↦ hv (Finset.mem_powerset.mp hU₂ h))] using
        congrArg (·.erase v) heq
    · refine Finset.disjoint_left.mpr fun S hSA hSimg ↦ ?_
      rcases Finset.mem_image.mp hSimg with ⟨U, _, rfl⟩
      exact hv (Finset.mem_powerset.mp hSA (Finset.mem_insert_self v U))

private lemma split_allFalse_allTrue {V : Type*} [DecidableEq V] (B A : Finset V) (v : V)
    (σ : V → Bool) :
    ((∀ w ∈ B, σ w = false) ∧ (∀ w ∈ A, σ w = true)) ↔
      ((∀ w ∈ B, σ w = false) ∧ (∀ w ∈ insert v A, σ w = true)) ∨
        ((∀ w ∈ insert v B, σ w = false) ∧ (∀ w ∈ A, σ w = true)) := by
  simp only [Finset.mem_insert]
  refine ⟨fun ⟨hB, hA⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hB, hA⟩ ↦ ⟨hB, fun w hw ↦ hA w (Or.inr hw)⟩)
    (fun ⟨hB, hA⟩ ↦ ⟨fun w hw ↦ hB w (Or.inr hw), hA⟩)⟩
  cases hσv : σ v
  · exact Or.inr ⟨fun w hw ↦ hw.elim (fun h ↦ h ▸ hσv) (hB w), hA⟩
  · exact Or.inl ⟨hB, fun w hw ↦ hw.elim (fun h ↦ h ▸ hσv) (hA w)⟩

private lemma measureReal_allFalse_allTrue_eq_sum {V : Type*} [DecidableEq V]
    {μ : Measure (V → Bool)} [IsProbabilityMeasure μ] (B A : Finset V) :
    μ.real {σ | (∀ v ∈ B, σ v = false) ∧ (∀ v ∈ A, σ v = true)} =
      ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card * μ.real {σ | ∀ v ∈ B ∪ U, σ v = false} := by
  simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using
    inclusion_exclusion_finset
      (fun B A ↦ μ.real {σ | (∀ v ∈ B, σ v = false) ∧ (∀ v ∈ A, σ v = true)})
      (fun B A v _ ↦ by
        have hadd := congrArg μ.real
          (show {σ : V → Bool | (∀ w ∈ B, σ w = false) ∧ (∀ w ∈ A, σ w = true)} =
              {σ | (∀ w ∈ B, σ w = false) ∧ (∀ w ∈ insert v A, σ w = true)} ∪
                {σ | (∀ w ∈ insert v B, σ w = false) ∧ (∀ w ∈ A, σ w = true)} from
            Set.ext fun σ ↦ split_allFalse_allTrue B A v σ)
        rw [measureReal_union (Set.disjoint_left.mpr fun σ h1 h2 ↦ by
            have ht := h1.2 v (Finset.mem_insert_self v A)
            have hf := h2.1 v (Finset.mem_insert_self v B); simp [ht] at hf)
          (measurableSet_allFalse_allTrue (insert v B) A)] at hadd
        linarith) B A

private lemma finset_sum_allFalse_allTrue_eq {V : Type*} [Fintype V] [DecidableEq V]
    (w : (V → Bool) → ℝ) (B A : Finset V) :
    (∑ σ ∈ Finset.univ.filter (fun σ : V → Bool ↦
        (∀ v ∈ B, σ v = false) ∧ (∀ v ∈ A, σ v = true)), w σ) =
      ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card *
        ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool ↦ ∀ v ∈ B ∪ U, σ v = false), w σ := by
  simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using
    inclusion_exclusion_finset
      (fun B A ↦ ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool ↦
        (∀ v ∈ B, σ v = false) ∧ (∀ v ∈ A, σ v = true)), w σ)
      (fun B A v _ ↦ by
        have hpart : Finset.univ.filter (fun σ : V → Bool ↦
              (∀ u ∈ B, σ u = false) ∧ (∀ u ∈ A, σ u = true)) =
            Finset.univ.filter (fun σ : V → Bool ↦
              (∀ u ∈ B, σ u = false) ∧ (∀ u ∈ insert v A, σ u = true)) ∪
            Finset.univ.filter (fun σ : V → Bool ↦
              (∀ u ∈ insert v B, σ u = false) ∧ (∀ u ∈ A, σ u = true)) :=
          Finset.ext fun σ ↦ by
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact split_allFalse_allTrue B A v σ
        have hadd := congrArg (fun S ↦ ∑ σ ∈ S, w σ) hpart
        rw [Finset.sum_union (Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
          have ht := (Finset.mem_filter.mp h1).2.2 v (Finset.mem_insert_self v A)
          have hf := (Finset.mem_filter.mp h2).2.1 v (Finset.mem_insert_self v B)
          simp [ht] at hf)] at hadd
        linarith) B A

private lemma measure_preimage_finset_eq_sum {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {μ : Measure Ω} {k : Ω → γ}
    (hk : Measurable k) (u : Finset γ) :
    μ (k ⁻¹' (u : Set γ)) = ∑ x ∈ u, μ (k ⁻¹' {x}) := by
  rw [show k ⁻¹' (u : Set γ) = ⋃ x ∈ u, k ⁻¹' {x} by ext ω; simp]
  exact measure_biUnion_finset (fun x₁ _ x₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦
    hne ((Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂)))
    (fun x _ ↦ hk (measurableSet_singleton x))

private lemma indepFun_of_finite_singleton {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Finite α] [Finite β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : Measure Ω} {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x y, μ (f ⁻¹' {x} ∩ g ⁻¹' {y}) = μ (f ⁻¹' {x}) * μ (g ⁻¹' {y})) :
    IndepFun f g μ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  have hfs : μ (f ⁻¹' s) = ∑ x ∈ s.toFinset, μ (f ⁻¹' {x}) := by
    rw [← measure_preimage_finset_eq_sum hf s.toFinset, Set.coe_toFinset]
  have hgt : μ (g ⁻¹' t) = ∑ y ∈ t.toFinset, μ (g ⁻¹' {y}) := by
    rw [← measure_preimage_finset_eq_sum hg t.toFinset, Set.coe_toFinset]
  rw [show f ⁻¹' s ∩ g ⁻¹' t =
      (fun ω ↦ (f ω, g ω)) ⁻¹' ((s.toFinset ×ˢ t.toFinset : Finset _) : Set _) by ext ω; simp,
    measure_preimage_finset_eq_sum (hf.prodMk hg), hfs, hgt, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show (fun ω ↦ (f ω, g ω)) ⁻¹' {(x, y)} = f ⁻¹' {x} ∩ g ⁻¹' {y} by
      ext ω; simp [Prod.ext_iff]]
    exact h x y

private lemma isStrongDependencyGraph_map {V Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {G : SimpleGraph V} {ν : Measure Ω} {φ : Ω → Ω'} (hφ : Measurable φ)
    {X : V → Ω' → Bool} (hX : ∀ v, Measurable (X v))
    (h : IsStrongDependencyGraph G (fun v ↦ X v ∘ φ) ν) :
    IsStrongDependencyGraph G X (ν.map φ) := by
  refine isStrongDependencyGraph_iff.mpr ⟨hX, fun A B hAB hadj ↦ ?_⟩
  have hfA : Measurable (fun ω' (a : A) ↦ X a.val ω') := Measurable.of_eval fun a ↦ hX a.val
  have hfB : Measurable (fun ω' (b : B) ↦ X b.val ω') := Measurable.of_eval fun b ↦ hX b.val
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  rw [Measure.map_apply hφ ((hfA hs).inter (hfB ht)), Measure.map_apply hφ (hfA hs),
    Measure.map_apply hφ (hfB ht), Set.preimage_inter]
  exact (h.indepFun_finset hAB hadj).measure_inter_preimage_eq_mul s t hs ht

end Helpers

/-! ### Critical Shearer function -/

section ShearerFunction

variable {V W' : Type*}

/-- The critical Shearer function on a finite vertex subset $W \subseteq V$ of $G$:
$\Xi_W(p) = \sum_{T \subseteq W,\, T \text{ indep.}} (-(1 - p))^{|T|}$. -/
noncomputable def shearerFunction (G : SimpleGraph V) (W : Finset V) (p : ℝ) : ℝ := by
  classical
  exact ∑ T ∈ W.powerset.filter (fun T : Finset V ↦ G.IsIndepSet (T : Set V)),
    (-(1 - p)) ^ T.card

/-- Definitional expansion of `ProbabilityTheory.shearerFunction`. -/
theorem shearerFunction_def (G : SimpleGraph V) (W : Finset V) (p : ℝ)
    [DecidablePred fun T : Finset V ↦ G.IsIndepSet (T : Set V)] :
    shearerFunction G W p =
      ∑ T ∈ W.powerset.filter (fun T : Finset V ↦ G.IsIndepSet (T : Set V)),
        (-(1 - p)) ^ T.card := by
  unfold shearerFunction; congr 1; ext T; simp

@[simp, grind =]
theorem shearerFunction_empty (G : SimpleGraph V) (p : ℝ) : shearerFunction G ∅ p = 1 := by
  classical
  rw [shearerFunction_def, show (∅ : Finset V).powerset.filter
    (fun T : Finset V ↦ G.IsIndepSet (T : Set V)) = {∅} by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
      Finset.mem_singleton]
    exact ⟨And.left, fun h ↦ ⟨h, by subst h; simp [SimpleGraph.isIndepSet_iff]⟩⟩]
  simp

@[simp, grind =]
theorem shearerFunction_singleton (G : SimpleGraph V) (v : V) (p : ℝ) :
    shearerFunction G {v} p = p := by
  classical
  rw [shearerFunction_def, show ({v} : Finset V).powerset.filter
    (fun T : Finset V ↦ G.IsIndepSet (T : Set V)) = {∅, {v}} by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨And.left, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> simp [SimpleGraph.isIndepSet_iff]⟩⟩,
    Finset.sum_pair (Finset.singleton_nonempty v).ne_empty.symm]
  simp

@[simp, grind =]
theorem shearerFunction_one (G : SimpleGraph V) (W : Finset V) : shearerFunction G W 1 = 1 := by
  classical
  rw [shearerFunction_def, Finset.sum_eq_single ∅]
  · simp
  · intro T _ hT; simp [zero_pow (Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hT))]
  · exact fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset W,
      by simp [SimpleGraph.isIndepSet_iff]⟩) h

/-- Fundamental vertex-insertion recurrence for `shearerFunction`:
$\Xi_{W \uplus \{v\}}(p) = \Xi_W(p) - (1 - p)\,\Xi_{W \setminus N_G(v)}(p)$. -/
theorem shearerFunction_insert_of_notMem [DecidableEq V] (G : SimpleGraph V) {W : Finset V}
    {v : V} (hv : v ∉ W) (p : ℝ) [DecidablePred fun w : V ↦ ¬ G.Adj v w] :
    shearerFunction G (insert v W) p =
      shearerFunction G W p -
        (1 - p) * shearerFunction G (W.filter (fun w ↦ ¬ G.Adj v w)) p := by
  classical
  rw [shearerFunction_def, shearerFunction_def, shearerFunction_def]
  let S₀ := W.powerset.filter (fun T : Finset V ↦ G.IsIndepSet (T : Set V))
  let S₁ := (W.filter (fun w ↦ ¬ G.Adj v w)).powerset.filter
    (fun T : Finset V ↦ G.IsIndepSet (T : Set V))
  have hv_notMem : ∀ U ∈ S₁, v ∉ U := fun U hU h ↦
    hv (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 h)).1
  have hpart : (insert v W).powerset.filter (fun T : Finset V ↦ G.IsIndepSet (T : Set V)) =
      S₀ ∪ S₁.image (insert v) := by
    ext T; simp only [S₀, S₁, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset]
    refine ⟨fun ⟨hTW, hTind⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hvT : v ∈ T
      · exact Or.inr ⟨T.erase v, ⟨fun w hw ↦ by
            rw [Finset.mem_erase] at hw
            exact Finset.mem_filter.mpr
              ⟨(Finset.mem_insert.mp (hTW hw.2)).resolve_left hw.1, hTind hvT hw.2 hw.1.symm⟩,
          hTind.mono (Finset.coe_subset.mpr (Finset.erase_subset v T))⟩, Finset.insert_erase hvT⟩
      · exact Or.inl ⟨fun w hw ↦ (Finset.mem_insert.mp (hTW hw)).resolve_left
          (fun h ↦ hvT (h ▸ hw)), hTind⟩
    · rcases h with ⟨hTW, hTind⟩ | ⟨U, ⟨hUW, hUind⟩, rfl⟩
      · exact ⟨hTW.trans (Finset.subset_insert v W), hTind⟩
      · refine ⟨Finset.insert_subset_insert v (hUW.trans (Finset.filter_subset _ _)),
          fun x hx y hy hxy ↦ ?_⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp (hUW hy)).2
        · exact fun hadj ↦ (Finset.mem_filter.mp (hUW hx)).2 hadj.symm
        · exact hUind hx hy hxy
  rw [hpart, Finset.sum_union (Finset.disjoint_left.mpr fun T hT₀ hT₁ ↦ by
      rcases Finset.mem_image.mp hT₁ with ⟨U, _, rfl⟩
      exact hv (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₀).1 (Finset.mem_insert_self v U))),
    Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq ↦ by
      simpa [Finset.erase_insert (hv_notMem U₁ hU₁), Finset.erase_insert (hv_notMem U₂ hU₂)] using
        congrArg (·.erase v) heq),
    show (∑ U ∈ S₁, (-(1 - p)) ^ (insert v U).card) =
      -(1 - p) * ∑ U ∈ S₁, (-(1 - p)) ^ U.card from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun U hU ↦ by
        rw [Finset.card_insert_of_notMem (hv_notMem U hU), pow_succ']]
  ring

/-- `shearerFunction G W` is continuous as a function of $p \in \mathbb{R}$. -/
theorem continuous_shearerFunction (G : SimpleGraph V) (W : Finset V) :
    Continuous (shearerFunction G W) := by
  classical
  rw [show shearerFunction G W = fun p ↦ ∑ T ∈ W.powerset.filter
    (fun T : Finset V ↦ G.IsIndepSet (T : Set V)), (-(1 - p)) ^ T.card from
    funext fun p ↦ shearerFunction_def G W p]
  fun_prop

/-- `shearerFunction` is invariant under induced graph embeddings $e : G \hookrightarrow_g H$. -/
theorem shearerFunction_map_embedding {G : SimpleGraph V} {H : SimpleGraph W'} (e : G ↪g H)
    (W : Finset V) (p : ℝ) :
    shearerFunction H (W.map e.toEmbedding) p = shearerFunction G W p := by
  classical
  rw [shearerFunction_def, shearerFunction_def]
  have hmap : (W.map e.toEmbedding).powerset.filter (fun T : Finset W' ↦ H.IsIndepSet (T : Set W'))
      = (W.powerset.filter (fun T : Finset V ↦ G.IsIndepSet (T : Set V))).image
          (Finset.map e.toEmbedding) := by
    ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    refine ⟨fun ⟨hUW, hUind⟩ ↦ ⟨W.filter (fun v ↦ e v ∈ U), ⟨Finset.filter_subset _ _,
      fun x hx y hy hxy hadj ↦ hUind (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
        (fun h ↦ hxy (e.injective h)) (e.map_rel_iff.mpr hadj)⟩, Finset.ext fun w ↦ by
      simp only [Finset.mem_map, Finset.mem_filter]
      exact ⟨fun ⟨v, ⟨_, hvU⟩, h⟩ ↦ h ▸ hvU, fun hwU ↦ by
        rcases Finset.mem_map.mp (hUW hwU) with ⟨v, hvW, rfl⟩; exact ⟨v, ⟨hvW, hwU⟩, rfl⟩⟩⟩,
      fun ⟨T, ⟨hTW, hTind⟩, h⟩ ↦ h ▸ ⟨Finset.map_subset_map.mpr hTW, fun x hx y hy hxy hadj ↦ by
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
        exact hTind ha hb (fun h ↦ hxy (congrArg e h)) (e.map_rel_iff.mp hadj)⟩⟩
  rw [hmap, Finset.sum_image (fun _ _ _ _ h ↦ Finset.map_injective e.toEmbedding h)]
  exact Finset.sum_congr rfl fun T _ ↦ by simp

/-- Evaluating `shearerFunction` on `G.induce S` agrees with `shearerFunction G` on the image. -/
theorem shearerFunction_induce (G : SimpleGraph V) (S : Set V) (W : Finset S) (p : ℝ) :
    shearerFunction (G.induce S) W p =
      shearerFunction G (W.map ⟨Subtype.val, Subtype.val_injective⟩) p :=
  (shearerFunction_map_embedding
    (⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩ : G.induce S ↪g G) W p).symm

/-- On the edgeless graph $\bot$, `shearerFunction ⊥ W p = p ^ W.card`. -/
@[simp]
theorem shearerFunction_bot (W : Finset V) (p : ℝ) :
    shearerFunction (⊥ : SimpleGraph V) W p = p ^ W.card := by
  classical
  rw [shearerFunction_def, show W.powerset.filter
    (fun T : Finset V ↦ (⊥ : SimpleGraph V).IsIndepSet (T : Set V)) = W.powerset by
    ext T; simp [SimpleGraph.isIndepSet_iff, Set.Pairwise],
    Finset.sum_powerset_apply_card (fun k ↦ (-(1 - p)) ^ k),
    show p = -(1 - p) + 1 by ring, add_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [nsmul_eq_mul, mul_comm]

/-- When $p \le 1$ and $\Xi_U(p) \ge 0$ for all $U \subseteq W$, `shearerFunction G · p` is
antitone on subsets of $W$. -/
theorem shearerFunction_anti_subset (G : SimpleGraph V) {W S T : Finset V} {p : ℝ} (hp : p ≤ 1)
    (hnonneg : ∀ U ⊆ W, 0 ≤ shearerFunction G U p) (hST : S ⊆ T) (hTW : T ⊆ W) :
    shearerFunction G T p ≤ shearerFunction G S p := by
  classical
  have hstep : ∀ D : Finset V, Disjoint S D → S ∪ D ⊆ W →
      shearerFunction G (S ∪ D) p ≤ shearerFunction G S p := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert v D hv ih =>
      intro hdisj hsub
      have hvSD : v ∉ S ∪ D := by
        simp only [Finset.mem_union, not_or]
        exact ⟨fun hvS ↦ Finset.disjoint_left.mp hdisj hvS (Finset.mem_insert_self v D), hv⟩
      have hSD_sub : S ∪ D ⊆ W :=
        (Finset.union_subset_union_right (Finset.subset_insert v D)).trans hsub
      have hrec := shearerFunction_insert_of_notMem G hvSD p
      rw [← Finset.union_insert] at hrec
      have hterm : 0 ≤ (1 - p) * shearerFunction G ((S ∪ D).filter (fun w ↦ ¬ G.Adj v w)) p :=
        mul_nonneg (sub_nonneg.mpr hp) (hnonneg _ ((Finset.filter_subset _ _).trans hSD_sub))
      exact (by linarith : shearerFunction G (S ∪ insert v D) p ≤ shearerFunction G (S ∪ D) p).trans
        (ih (hdisj.mono_right (Finset.subset_insert v D)) hSD_sub)
  simpa [Finset.union_sdiff_of_subset hST] using
    hstep (T \ S) Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hST])

end ShearerFunction

/-! ### Signed Shearer weights and finite Shearer measure -/

section ShearerWeight

variable {V : Type*} [Fintype V]

/-- The signed Shearer weight $w_{G, p}(\sigma)$ on a finite graph $G$, with
$B(\sigma) = \{v \in V : \sigma(v) = \mathrm{false}\}$. -/
noncomputable def shearerWeight (G : SimpleGraph V) (p : ℝ) (σ : V → Bool) : ℝ := by
  classical
  exact ∑ T ∈ Finset.univ.powerset.filter (fun T : Finset V ↦
      Finset.univ.filter (fun v ↦ σ v = false) ⊆ T ∧ G.IsIndepSet (T : Set V)),
    (-1 : ℝ) ^ (T.card - (Finset.univ.filter (fun v ↦ σ v = false)).card) * (1 - p) ^ T.card

/-- Definitional expansion of `ProbabilityTheory.shearerWeight`. -/
theorem shearerWeight_def (G : SimpleGraph V) (p : ℝ) (σ : V → Bool)
    [DecidablePred fun T : Finset V ↦
      Finset.univ.filter (fun v ↦ σ v = false) ⊆ T ∧ G.IsIndepSet (T : Set V)] :
    shearerWeight G p σ =
      ∑ T ∈ Finset.univ.powerset.filter (fun T : Finset V ↦
          Finset.univ.filter (fun v ↦ σ v = false) ⊆ T ∧ G.IsIndepSet (T : Set V)),
        (-1 : ℝ) ^ (T.card - (Finset.univ.filter (fun v ↦ σ v = false)).card) *
          (1 - p) ^ T.card := by
  unfold shearerWeight; congr 1; ext T; simp

/-- If the `false`-set of $\sigma$ is not independent in $G$, then `shearerWeight G p σ = 0`. -/
theorem shearerWeight_eq_zero_of_not_isIndepSet (G : SimpleGraph V) (p : ℝ) {σ : V → Bool}
    (hσ : ¬ G.IsIndepSet {v : V | σ v = false}) : shearerWeight G p σ = 0 := by
  classical
  rw [shearerWeight_def, Finset.sum_eq_zero]
  intro T hT; exfalso; apply hσ
  rw [show ({v : V | σ v = false} : Set V) =
    ((Finset.univ.filter (fun v ↦ σ v = false) : Finset V) : Set V) by ext v; simp]
  exact (Finset.mem_filter.mp hT).2.2.mono (Finset.coe_subset.mpr (Finset.mem_filter.mp hT).2.1)

/-- When $B(\sigma) = \{v : \sigma(v) = \mathrm{false}\}$ is independent in $G$,
$w_{G, p}(\sigma) = (1 - p)^{|B(\sigma)|}\,\Xi_{V \setminus N_G[B(\sigma)]}(p)$. -/
theorem shearerWeight_eq_pow_mul_shearerFunction (G : SimpleGraph V) (p : ℝ) {σ : V → Bool}
    (hσ : G.IsIndepSet {v : V | σ v = false})
    [DecidablePred fun v : V ↦ σ v = true ∧ ∀ b, σ b = false → ¬ G.Adj b v] :
    shearerWeight G p σ =
      (1 - p) ^ (Finset.univ.filter (fun v ↦ σ v = false)).card *
        shearerFunction G
          (Finset.univ.filter (fun v ↦ σ v = true ∧ ∀ b, σ b = false → ¬ G.Adj b v)) p := by
  classical
  let B : Finset V := Finset.univ.filter (fun v ↦ σ v = false)
  let W : Finset V := Finset.univ.filter (fun v ↦ σ v = true ∧ ∀ b, σ b = false → ¬ G.Adj b v)
  rw [shearerWeight_def, Finset.powerset_univ, shearerFunction_def, Finset.mul_sum]
  have hdisj : ∀ U ∈ W.powerset.filter (fun U : Finset V ↦ G.IsIndepSet (U : Set V)),
      Disjoint B U := fun U hU ↦ Finset.disjoint_left.mpr fun v hvB hvU ↦ by
    have h1 := (Finset.mem_filter.mp hvB).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 hvU)).2.1
    simp [h1] at h2
  symm
  rw [show (∑ U ∈ W.powerset.filter (fun U : Finset V ↦ G.IsIndepSet (U : Set V)),
      (1 - p) ^ B.card * (-(1 - p)) ^ U.card) =
      ∑ U ∈ W.powerset.filter (fun U : Finset V ↦ G.IsIndepSet (U : Set V)),
        (-1 : ℝ) ^ ((B ∪ U).card - B.card) * (1 - p) ^ (B ∪ U).card from
    Finset.sum_congr rfl fun U hU ↦ by
      rw [Finset.card_union_of_disjoint (hdisj U hU), Nat.add_sub_cancel_left, pow_add,
        neg_eq_neg_one_mul (1 - p), mul_pow]; ring]
  refine sum_union_disjoint_bij hdisj (fun U hU ↦ ?_) (fun T hT ↦ ?_)
    (fun T ↦ (-1 : ℝ) ^ (T.card - B.card) * (1 - p) ^ T.card)
  · rcases Finset.mem_filter.mp hU with ⟨hUW, hUind⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
      fun x hx y hy hxy ↦ ?_⟩
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hσ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
    · exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hUW hy)).2.2 x (Finset.mem_filter.mp hx).2
    · exact fun hadj ↦ (Finset.mem_filter.mp (Finset.mem_powerset.mp hUW hx)).2.2 y
        (Finset.mem_filter.mp hy).2 hadj.symm
    · exact hUind hx hy hxy
  · rcases Finset.mem_filter.mp hT with ⟨_, hBT, hTind⟩
    refine ⟨hBT, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun u hu ↦ ?_,
      hTind.mono (Finset.coe_subset.mpr Finset.sdiff_subset)⟩⟩
    rw [Finset.mem_sdiff] at hu
    have huB : σ u = true := by
      have : ¬ σ u = false := by simpa [B] using hu.2
      cases h : σ u <;> simp_all
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, huB, fun b hb ↦
      hTind (hBT (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)) hu.1
        (fun h ↦ by subst h; simp [hb] at huB)⟩

@[simp]
theorem shearerWeight_allTrue (G : SimpleGraph V) (p : ℝ) :
    shearerWeight G p (fun _ ↦ true) = shearerFunction G Finset.univ p := by
  classical
  have hB : Finset.univ.filter (fun v : V ↦ (fun _ : V ↦ true) v = false) = ∅ := by ext v; simp
  rw [shearerWeight_def, shearerFunction_def]
  simp only [hB, Finset.empty_subset, true_and, Finset.card_empty, Nat.sub_zero]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [neg_eq_neg_one_mul (1 - p), mul_pow]

private lemma sum_powerset_true_eq_shearerWeight [DecidableEq V] (G : SimpleGraph V) (p : ℝ)
    (τ : V → Bool) [DecidablePred fun T : Finset V ↦ G.IsIndepSet (T : Set V)] :
    (∑ U ∈ (Finset.univ.filter (fun v : V ↦ τ v = true)).powerset, (-1 : ℝ) ^ U.card *
      (if G.IsIndepSet ((Finset.univ.filter (fun v ↦ τ v = false) ∪ U : Finset V) : Set V)
        then (1 - p) ^ (Finset.univ.filter (fun v ↦ τ v = false) ∪ U).card else 0)) =
      shearerWeight G p τ := by
  classical
  let B : Finset V := Finset.univ.filter (fun v ↦ τ v = false)
  let A : Finset V := Finset.univ.filter (fun v ↦ τ v = true)
  have hdisj : Disjoint B A := Finset.disjoint_left.mpr fun v hvB hvA ↦ by
    have h1 := (Finset.mem_filter.mp hvB).2; have h2 := (Finset.mem_filter.mp hvA).2
    simp [h1] at h2
  rw [shearerWeight_def, Finset.powerset_univ,
    show (∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card *
        (if G.IsIndepSet ((B ∪ U : Finset V) : Set V) then (1 - p) ^ (B ∪ U).card else 0)) =
        ∑ U ∈ A.powerset.filter (fun U : Finset V ↦ G.IsIndepSet ((B ∪ U : Finset V) : Set V)),
          (-1 : ℝ) ^ ((B ∪ U).card - B.card) * (1 - p) ^ (B ∪ U).card from by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun U hU ↦ by
        rw [Finset.card_union_of_disjoint (hdisj.mono_right (Finset.mem_powerset.mp hU)),
          Nat.add_sub_cancel_left]
        by_cases h : G.IsIndepSet ((B ∪ U : Finset V) : Set V) <;>
          simp only [h, ↓reduceIte, mul_zero]]
  refine sum_union_disjoint_bij (fun U hU ↦ hdisj.mono_right
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1))
    (fun U hU ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.subset_union_left, (Finset.mem_filter.mp hU).2⟩)
    (fun T hT ↦ by
      rcases Finset.mem_filter.mp hT with ⟨_, hBT, hTind⟩
      refine ⟨hBT, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun v hv ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, by rwa [Finset.union_sdiff_of_subset hBT]⟩⟩
      have hnot : ¬ τ v = false := by simpa [B] using (Finset.mem_sdiff.mp hv).2
      cases hτ : τ v <;> simp_all)
    (fun T ↦ (-1 : ℝ) ^ (T.card - B.card) * (1 - p) ^ T.card)

/-- Summing `shearerWeight G p` over all configurations that are `false` on $B$ recovers
$(1 - p)^{|B|}$ when $B$ is independent in $G$, and $0$ otherwise. -/
theorem sum_shearerWeight_allFalse_eq [DecidableEq V] (G : SimpleGraph V) (p : ℝ) (B : Finset V)
    [Decidable (G.IsIndepSet (B : Set V))] :
    (∑ σ ∈ Finset.univ.filter (fun σ : V → Bool ↦ ∀ v ∈ B, σ v = false), shearerWeight G p σ) =
      if G.IsIndepSet (B : Set V) then (1 - p) ^ B.card else 0 := by
  classical
  let e : (V → Bool) ≃ Finset V :=
    { toFun := fun σ ↦ Finset.univ.filter (fun v ↦ σ v = false)
      invFun := fun S v ↦ decide (v ∉ S)
      left_inv := fun σ ↦ by ext v; cases h : σ v <;> simp [h]
      right_inv := fun S ↦ by ext v; simp }
  have h1 : (∑ σ ∈ Finset.univ.filter (fun σ : V → Bool ↦ ∀ v ∈ B, σ v = false),
        shearerWeight G p σ) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ B ⊆ S),
        ∑ T ∈ Finset.univ.filter (fun T : Finset V ↦ S ⊆ T ∧ G.IsIndepSet (T : Set V)),
          (-1 : ℝ) ^ (T.card - S.card) * (1 - p) ^ T.card :=
    Finset.sum_nbij e.toFun
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hσ).2 v hv⟩⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun S hS ↦ ⟨e.symm S, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun v hv ↦ by simp [e, (Finset.mem_filter.mp hS).2 hv]⟩), e.apply_symm_apply S⟩)
      (fun σ _ ↦ by rw [shearerWeight_def, Finset.powerset_univ])
  have hinner : ∀ T : Finset V, B ⊆ T →
      (∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ B ⊆ S ∧ S ⊆ T),
        (-1 : ℝ) ^ (T.card - S.card)) = if T = B then 1 else 0 := fun T hBT ↦ by
    have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ B ⊆ S ∧ S ⊆ T),
          (-1 : ℝ) ^ (T.card - S.card)) = ∑ U ∈ (T \ B).powerset, (-1 : ℝ) ^ U.card :=
      Finset.sum_nbij (T \ ·) (fun S hS ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.mem_filter.mp hS).2.1))
        (fun S₁ hS₁ S₂ hS₂ heq ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
          simpa [Finset.sdiff_sdiff_eq_self hS₁.2.2, Finset.sdiff_sdiff_eq_self hS₂.2.2] using
            congrArg (T \ ·) heq)
        (fun U hU ↦ by
          rw [Finset.mem_coe, Finset.mem_powerset] at hU
          exact ⟨T \ U, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun b hb ↦ Finset.mem_sdiff.mpr ⟨hBT hb, fun hbU ↦ (Finset.mem_sdiff.mp (hU hbU)).2 hb⟩,
            Finset.sdiff_subset⟩), Finset.sdiff_sdiff_eq_self (hU.trans Finset.sdiff_subset)⟩)
        (fun S hS ↦ by rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS).2.2])
    rw [hbij, sum_powerset_neg_one_pow_card_real]
    have hsdiff : T \ B = ∅ ↔ T = B := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h ↦ Finset.Subset.antisymm h hBT, fun h ↦ h ▸ Finset.Subset.rfl⟩
    by_cases h : T = B <;> simp [hsdiff, h]
  rw [h1, Finset.sum_filter]; simp_rw [Finset.sum_filter]
  rw [show (∑ S : Finset V, if B ⊆ S then ∑ T : Finset V,
        if S ⊆ T ∧ G.IsIndepSet (T : Set V) then (-1 : ℝ) ^ (T.card - S.card) * (1 - p) ^ T.card
        else 0 else 0) = ∑ S : Finset V, ∑ T : Finset V,
        if B ⊆ S ∧ S ⊆ T ∧ G.IsIndepSet (T : Set V)
          then (-1 : ℝ) ^ (T.card - S.card) * (1 - p) ^ T.card else 0 from
    Finset.sum_congr rfl fun S _ ↦ by
      by_cases h : B ⊆ S <;> simp [h], Finset.sum_comm]
  rw [show (∑ T : Finset V, ∑ S : Finset V, if B ⊆ S ∧ S ⊆ T ∧ G.IsIndepSet (T : Set V)
        then (-1 : ℝ) ^ (T.card - S.card) * (1 - p) ^ T.card else 0) =
      ∑ T : Finset V, if T = B ∧ G.IsIndepSet (T : Set V) then (1 - p) ^ B.card else 0 from
    Finset.sum_congr rfl fun T _ ↦ by
      by_cases hT : B ⊆ T ∧ G.IsIndepSet (T : Set V)
      · rw [show (∑ S : Finset V, if B ⊆ S ∧ S ⊆ T ∧ G.IsIndepSet (T : Set V)
              then (-1 : ℝ) ^ (T.card - S.card) * (1 - p) ^ T.card else 0) =
            (1 - p) ^ T.card * ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ B ⊆ S ∧ S ⊆ T),
              (-1 : ℝ) ^ (T.card - S.card) from by
          rw [Finset.mul_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun S _ ↦ by
            by_cases hS : B ⊆ S ∧ S ⊆ T <;> simp [hS, hT.2, mul_comm], hinner T hT.1]
        by_cases hTB : T = B
        · subst hTB; simp [hT.2]
        · simp [hTB]
      · have hnot : ¬ (T = B ∧ G.IsIndepSet (T : Set V)) :=
          fun ⟨hTB, hI⟩ ↦ hT ⟨hTB ▸ Finset.Subset.rfl, hI⟩
        simp only [hnot, ↓reduceIte]
        exact Finset.sum_eq_zero fun S _ ↦ by
          have hn : ¬ (B ⊆ S ∧ S ⊆ T ∧ G.IsIndepSet (T : Set V)) :=
            fun h ↦ hT ⟨h.1.trans h.2.1, h.2.2⟩
          simp [hn],
    Finset.sum_eq_single B (fun _ _ hTB ↦ by simp [hTB]) (fun h ↦ absurd (Finset.mem_univ B) h)]
  by_cases hB : G.IsIndepSet (B : Set V) <;> simp [hB]

/-- The signed Shearer weights sum to $1$ over all configurations $\sigma : V \to \mathrm{Bool}$. -/
theorem sum_shearerWeight_eq_one [DecidableEq V] (G : SimpleGraph V) (p : ℝ) :
    (∑ σ : V → Bool, shearerWeight G p σ) = 1 := by
  classical
  have hemp : G.IsIndepSet ((∅ : Finset V) : Set V) := by simp [SimpleGraph.isIndepSet_iff]
  simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
    hemp, ↓reduceIte, Finset.card_empty, pow_zero] using sum_shearerWeight_allFalse_eq G p ∅

/-- Summing `shearerWeight G p` over all configurations that are `true` on $W$ recovers
`shearerFunction G W p`. -/
theorem sum_shearerWeight_allTrue_on_eq [DecidableEq V] (G : SimpleGraph V) (p : ℝ)
    (W : Finset V) :
    (∑ σ ∈ Finset.univ.filter (fun σ : V → Bool ↦ ∀ v ∈ W, σ v = true), shearerWeight G p σ) =
      shearerFunction G W p := by
  classical
  have h := finset_sum_allFalse_allTrue_eq (shearerWeight G p) ∅ W
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    Finset.empty_union] at h
  rw [h, shearerFunction_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [sum_shearerWeight_allFalse_eq G p U]
  by_cases hU : G.IsIndepSet (U : Set V)
  · simp only [hU, ↓reduceIte]; rw [neg_eq_neg_one_mul (1 - p), mul_pow]
  · simp [hU]

/-- For $p \in [0, 1]$, all signed Shearer weights on $G$ are nonnegative iff
`shearerFunction G W p ≥ 0` for every subset $W \subseteq V$. -/
theorem shearerWeight_nonneg_iff (G : SimpleGraph V) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∀ σ : V → Bool, 0 ≤ shearerWeight G p σ) ↔ ∀ W : Finset V, 0 ≤ shearerFunction G W p := by
  classical
  refine ⟨fun hσ W ↦ (by
    rw [← sum_shearerWeight_allTrue_on_eq G p W]; exact Finset.sum_nonneg fun σ _ ↦ hσ σ),
    fun hW σ ↦ ?_⟩
  by_cases hσ : G.IsIndepSet {v : V | σ v = false}
  · rw [shearerWeight_eq_pow_mul_shearerFunction G p hσ]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hp.2) _) (hW _)
  · rw [shearerWeight_eq_zero_of_not_isIndepSet G p hσ]

/-- The finite-graph Shearer measure built from the nonnegative parts of `shearerWeight G p`. -/
noncomputable def shearerFinMeasure (G : SimpleGraph V) (p : ℝ) : Measure (V → Bool) :=
  Measure.sum fun σ : V → Bool ↦ ENNReal.ofReal (shearerWeight G p σ) • Measure.dirac σ

/-- Definitional expansion of `ProbabilityTheory.shearerFinMeasure`. -/
theorem shearerFinMeasure_def (G : SimpleGraph V) (p : ℝ) :
    shearerFinMeasure G p =
      Measure.sum fun σ : V → Bool ↦ ENNReal.ofReal (shearerWeight G p σ) • Measure.dirac σ :=
  rfl

@[simp]
theorem shearerFinMeasure_singleton (G : SimpleGraph V) (p : ℝ) (σ : V → Bool) :
    shearerFinMeasure G p {σ} = ENNReal.ofReal (shearerWeight G p σ) := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [shearerFinMeasure_def, Measure.sum_apply _ (measurableSet_singleton σ), tsum_fintype,
    Finset.sum_eq_single σ]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton σ)]
  · intro τ _ hτ
    simp [Measure.dirac_apply' _ (measurableSet_singleton σ), Set.indicator_of_notMem, hτ]
  · exact fun h ↦ absurd (Finset.mem_univ σ) h

/-- Event mass formula for `shearerFinMeasure G p` when all weights are nonnegative. -/
theorem shearerFinMeasure_real_apply [DecidableEq V] (G : SimpleGraph V) (p : ℝ)
    (hw : ∀ σ : V → Bool, 0 ≤ shearerWeight G p σ) (A : Set (V → Bool))
    [DecidablePred fun σ : V → Bool ↦ σ ∈ A] :
    (shearerFinMeasure G p).real A =
      ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool ↦ σ ∈ A), shearerWeight G p σ := by
  conv_lhs => rw [show A = ⋃ σ ∈ Finset.univ.filter (fun σ : V → Bool ↦ σ ∈ A),
    ({σ} : Set (V → Bool)) by ext σ; simp]
  rw [measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun σ _ ↦ measurableSet_singleton σ)
    (fun σ _ ↦ by rw [shearerFinMeasure_singleton]; exact ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [measureReal_def, shearerFinMeasure_singleton, ENNReal.toReal_ofReal (hw σ)]

/-- When all Shearer weights are nonnegative, `shearerFinMeasure G p` is a probability measure. -/
theorem isProbabilityMeasure_shearerFinMeasure (G : SimpleGraph V) (p : ℝ)
    (hw : ∀ σ : V → Bool, 0 ≤ shearerWeight G p σ) :
    IsProbabilityMeasure (shearerFinMeasure G p) := by
  classical
  refine ⟨?_⟩
  rw [shearerFinMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hw σ), sum_shearerWeight_eq_one,
    ENNReal.ofReal_one]

end ShearerWeight

/-! ### `IsShearerMeasure` predicate and finite-marginal uniqueness -/

section IsShearerMeasure

variable {V : Type*}

/-- A measure $\mu$ on $V \to \mathrm{Bool}$ is a *Shearer measure* for $(G, p)$ if $p \in [0, 1]$,
$\mu$ is a probability measure with strong dependency graph $G$, every vertex is `true` with
probability $p$, and adjacent vertices are a.s. not simultaneously `false`. -/
def IsShearerMeasure (G : SimpleGraph V) (p : ℝ) (μ : Measure (V → Bool)) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧ IsProbabilityMeasure μ ∧
    IsStrongDependencyGraph G (fun v σ ↦ σ v) μ ∧
    (∀ v, μ.real {σ | σ v = true} = p) ∧
    (∀ u v, G.Adj u v → μ {σ | σ u = false ∧ σ v = false} = 0)

/-- Definitional unfolding of `ProbabilityTheory.IsShearerMeasure`. -/
theorem isShearerMeasure_def (G : SimpleGraph V) (p : ℝ) (μ : Measure (V → Bool)) :
    IsShearerMeasure G p μ =
      (p ∈ Set.Icc (0 : ℝ) 1 ∧ IsProbabilityMeasure μ ∧
        IsStrongDependencyGraph G (fun v σ ↦ σ v) μ ∧
        (∀ v, μ.real {σ | σ v = true} = p) ∧
        (∀ u v, G.Adj u v → μ {σ | σ u = false ∧ σ v = false} = 0)) := rfl

@[simp, grind =]
theorem isShearerMeasure_iff {G : SimpleGraph V} {p : ℝ} {μ : Measure (V → Bool)} :
    IsShearerMeasure G p μ ↔
      p ∈ Set.Icc (0 : ℝ) 1 ∧ IsProbabilityMeasure μ ∧
        IsStrongDependencyGraph G (fun v σ ↦ σ v) μ ∧
        (∀ v, μ.real {σ | σ v = true} = p) ∧
        (∀ u v, G.Adj u v → μ {σ | σ u = false ∧ σ v = false} = 0) := Iff.rfl

theorem IsShearerMeasure.mem_Icc {G : SimpleGraph V} {p : ℝ} {μ : Measure (V → Bool)}
    (h : IsShearerMeasure G p μ) : p ∈ Set.Icc (0 : ℝ) 1 := h.1

theorem IsShearerMeasure.isProbabilityMeasure {G : SimpleGraph V} {p : ℝ} {μ : Measure (V → Bool)}
    (h : IsShearerMeasure G p μ) : IsProbabilityMeasure μ := h.2.1

theorem IsShearerMeasure.isStrongDependencyGraph {G : SimpleGraph V} {p : ℝ}
    {μ : Measure (V → Bool)} (h : IsShearerMeasure G p μ) :
    IsStrongDependencyGraph G (fun v σ ↦ σ v) μ := h.2.2.1

theorem IsShearerMeasure.measureReal_eval_true {G : SimpleGraph V} {p : ℝ}
    {μ : Measure (V → Bool)} (h : IsShearerMeasure G p μ) (v : V) :
    μ.real {σ | σ v = true} = p := h.2.2.2.1 v

theorem IsShearerMeasure.measureReal_eval_false {G : SimpleGraph V} {p : ℝ}
    {μ : Measure (V → Bool)} (h : IsShearerMeasure G p μ) (v : V) :
    μ.real {σ | σ v = false} = 1 - p := by
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  rw [show {σ : V → Bool | σ v = false} = {σ : V → Bool | σ v = true}ᶜ by ext σ; simp,
    probReal_compl_eq_one_sub (measurableSet_eval v true), h.measureReal_eval_true v]

theorem IsShearerMeasure.measure_adj_false {G : SimpleGraph V} {p : ℝ} {μ : Measure (V → Bool)}
    (h : IsShearerMeasure G p μ) {u v : V} (hadj : G.Adj u v) :
    μ {σ | σ u = false ∧ σ v = false} = 0 := h.2.2.2.2 u v hadj

/-- Under any Shearer measure, an independent finite set $B$ is all-`false` with probability
$(1 - p)^{|B|}$. -/
theorem IsShearerMeasure.measureReal_allFalse_of_isIndepSet {G : SimpleGraph V} {p : ℝ}
    {μ : Measure (V → Bool)} (h : IsShearerMeasure G p μ) {B : Finset V}
    (hB : G.IsIndepSet (B : Set V)) :
    μ.real {σ | ∀ v ∈ B, σ v = false} = (1 - p) ^ B.card := by
  classical
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  rw [measureReal_def, show {σ : V → Bool | ∀ v ∈ B, σ v = false} =
      ⋂ x ∈ (Finset.univ : Finset (B : Set V)),
        (fun σ : V → Bool ↦ σ x.val) ⁻¹' ({false} : Set Bool) by ext σ; simp,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (h.isStrongDependencyGraph.iIndepFun_indepSet hB)) Finset.univ
      (sets := fun _ ↦ {false}) (fun _ _ ↦ measurableSet_singleton false),
    ENNReal.toReal_prod, Finset.prod_congr rfl (fun x _ ↦ h.measureReal_eval_false x.val),
    Finset.prod_const, Finset.card_univ]
  simp

/-- Under any Shearer measure, a non-independent finite set $B$ is all-`false` with probability
$0$. -/
theorem IsShearerMeasure.measureReal_allFalse_of_not_isIndepSet {G : SimpleGraph V} {p : ℝ}
    {μ : Measure (V → Bool)} (h : IsShearerMeasure G p μ) {B : Finset V}
    (hB : ¬ G.IsIndepSet (B : Set V)) :
    μ.real {σ | ∀ v ∈ B, σ v = false} = 0 := by
  simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe, not_forall, not_not] at hB
  rcases hB with ⟨u, hu, v, hv, _, hadj⟩
  rw [measureReal_def, measure_mono_null (show {σ : V → Bool | ∀ w ∈ B, σ w = false} ⊆
      {σ | σ u = false ∧ σ v = false} from fun σ hσ ↦ ⟨hσ u hu, hσ v hv⟩)
      (h.measure_adj_false hadj), ENNReal.toReal_zero]

/-- Under any Shearer measure, the probability that all vertices in a finite set $W$ are `true`
equals `shearerFunction G W p`. -/
theorem IsShearerMeasure.measureReal_allTrue_eq_shearerFunction {G : SimpleGraph V} {p : ℝ}
    {μ : Measure (V → Bool)} (h : IsShearerMeasure G p μ) (W : Finset V) :
    μ.real {σ | ∀ v ∈ W, σ v = true} = shearerFunction G W p := by
  classical
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hm := measureReal_allFalse_allTrue_eq_sum (μ := μ) ∅ W
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    Finset.empty_union] at hm
  rw [hm, shearerFunction_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  by_cases hB : G.IsIndepSet (B : Set V)
  · simp only [hB, ↓reduceIte, h.measureReal_allFalse_of_isIndepSet hB]
    rw [neg_eq_neg_one_mul (1 - p), mul_pow]
  · simp [hB, h.measureReal_allFalse_of_not_isIndepSet hB]

private lemma IsShearerMeasure.measureReal_singleton_eq_shearerWeight [Fintype V]
    {G : SimpleGraph V} {p : ℝ} {μ : Measure (V → Bool)} (h : IsShearerMeasure G p μ)
    (τ : V → Bool) : μ.real {τ} = shearerWeight G p τ := by
  classical
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let B : Finset V := Finset.univ.filter (fun v ↦ τ v = false)
  let A : Finset V := Finset.univ.filter (fun v ↦ τ v = true)
  rw [show ({τ} : Set (V → Bool)) = {σ | (∀ v ∈ B, σ v = false) ∧ (∀ v ∈ A, σ v = true)} by
      ext σ; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff, B, A,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hσ ↦ ⟨fun v hv ↦ (hσ v).trans hv, fun v hv ↦ (hσ v).trans hv⟩, fun ⟨hB, hA⟩ v ↦ by
        cases hτ : τ v <;> [exact hB v hτ; exact hA v hτ]⟩,
    measureReal_allFalse_allTrue_eq_sum B A, ← sum_powerset_true_eq_shearerWeight G p τ]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  change (-1 : ℝ) ^ U.card * μ.real {σ | ∀ v ∈ B ∪ U, σ v = false} = (-1 : ℝ) ^ U.card *
    (if G.IsIndepSet ((B ∪ U : Finset V) : Set V) then (1 - p) ^ (B ∪ U).card else 0)
  by_cases hI : G.IsIndepSet ((B ∪ U : Finset V) : Set V)
  · rw [h.measureReal_allFalse_of_isIndepSet hI]; simp only [hI, ↓reduceIte]
  · rw [h.measureReal_allFalse_of_not_isIndepSet hI]; simp only [hI, ↓reduceIte, mul_zero]

/-- Uniqueness on finite graphs: any Shearer measure for $(G, p)$ coincides with
`shearerFinMeasure G p`. -/
theorem IsShearerMeasure.eq_shearerFinMeasure [Fintype V] {G : SimpleGraph V} {p : ℝ}
    {μ : Measure (V → Bool)} (h : IsShearerMeasure G p μ) :
    μ = shearerFinMeasure G p := by
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  refine Measure.ext_of_singleton fun τ ↦ ?_
  rw [shearerFinMeasure_singleton, ← h.measureReal_singleton_eq_shearerWeight τ, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ {τ})]

/-- Under any Shearer measure on an arbitrary vertex set $V$, the finite-dimensional cylinder
marginal on a finite subset $W \subseteq V$ equals the finite Shearer weight of `G.induce W`. -/
theorem IsShearerMeasure.measureReal_restrict_singleton {G : SimpleGraph V} {p : ℝ}
    {μ : Measure (V → Bool)} (h : IsShearerMeasure G p μ) (W : Finset V) (τ : W → Bool) :
    μ.real {σ | ∀ v : W, σ v.val = τ v} = shearerWeight (G.induce (W : Set V)) p τ := by
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let res : (V → Bool) → (W → Bool) := fun σ w ↦ σ w.val
  have hres : Measurable res := Measurable.of_eval fun w ↦ measurable_pi_apply w.val
  have hmap : IsShearerMeasure (G.induce (W : Set V)) p (μ.map res) :=
    ⟨h.mem_Icc,
      ⟨by rw [Measure.map_apply hres MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
      isStrongDependencyGraph_map hres (fun w ↦ measurable_pi_apply w)
        (h.isStrongDependencyGraph.comap Subtype.val_injective),
      fun w ↦ by
        rw [measureReal_def, Measure.map_apply hres (measurableSet_eval w true), ← measureReal_def]
        exact h.measureReal_eval_true w.val,
      fun u v hadj ↦ by
        rw [Measure.map_apply hres (measurableSet_pair_false u v)]; exact h.measure_adj_false hadj⟩
  rw [← hmap.measureReal_singleton_eq_shearerWeight τ, measureReal_def, measureReal_def,
    Measure.map_apply hres (measurableSet_singleton τ)]
  congr 2; ext σ; simp [res, funext_iff]

private lemma isShearerMeasure_shearerFinMeasure_of_nonneg [Fintype V] (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ σ : V → Bool, 0 ≤ shearerWeight G p σ) :
    IsShearerMeasure G p (shearerFinMeasure G p) := by
  classical
  let μ := shearerFinMeasure G p
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_shearerFinMeasure G p hw
  have hreal_allFalse : ∀ B : Finset V, μ.real {σ | ∀ v ∈ B, σ v = false} =
      if G.IsIndepSet (B : Set V) then (1 - p) ^ B.card else 0 := fun B ↦ by
    rw [shearerFinMeasure_real_apply G p hw]; exact sum_shearerWeight_allFalse_eq G p B
  have hpre_eq : ∀ {C : Finset V} (τ : C → Bool),
      (fun σ : V → Bool ↦ fun c : C ↦ σ c.val) ⁻¹' {τ} =
        {σ | (∀ v ∈ C.filter (fun v ↦ ∃ hv : v ∈ C, τ ⟨v, hv⟩ = false), σ v = false) ∧
             (∀ v ∈ C.filter (fun v ↦ ∃ hv : v ∈ C, τ ⟨v, hv⟩ = true), σ v = true)} := fun τ ↦ by
    ext σ; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq,
      Finset.mem_filter]
    exact ⟨fun hσ ↦ ⟨fun v ⟨hv, _, hτ⟩ ↦ (hσ ⟨v, hv⟩).trans hτ,
      fun v ⟨hv, _, hτ⟩ ↦ (hσ ⟨v, hv⟩).trans hτ⟩, fun ⟨h0, h1⟩ ⟨v, hv⟩ ↦ by
        cases hτ : τ ⟨v, hv⟩ <;> [exact h0 v ⟨hv, hv, hτ⟩; exact h1 v ⟨hv, hv, hτ⟩]⟩
  refine ⟨hp, hprob, isStrongDependencyGraph_iff.mpr ⟨fun v ↦ measurable_pi_apply v,
    fun A B hAB hadj ↦ ?_⟩, fun v ↦ ?_, fun u v hadj ↦ ?_⟩
  · let fA : (V → Bool) → (A → Bool) := fun σ a ↦ σ a.val
    let fB : (V → Bool) → (B → Bool) := fun σ b ↦ σ b.val
    refine indepFun_of_finite_singleton
      (Measurable.of_eval fun a : A ↦ measurable_pi_apply a.val)
      (Measurable.of_eval fun b : B ↦ measurable_pi_apply b.val) fun τA τB ↦ ?_
    suffices hreal_eq : μ.real (fA ⁻¹' {τA} ∩ fB ⁻¹' {τB}) =
        μ.real (fA ⁻¹' {τA}) * μ.real (fB ⁻¹' {τB}) by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_toReal (measure_ne_top μ (fA ⁻¹' {τA})),
        ← ENNReal.ofReal_toReal (measure_ne_top μ (fB ⁻¹' {τB})),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact congrArg ENNReal.ofReal hreal_eq
    let A₀ := A.filter (fun v ↦ ∃ hv : v ∈ A, τA ⟨v, hv⟩ = false)
    let A₁ := A.filter (fun v ↦ ∃ hv : v ∈ A, τA ⟨v, hv⟩ = true)
    let B₀ := B.filter (fun v ↦ ∃ hv : v ∈ B, τB ⟨v, hv⟩ = false)
    let B₁ := B.filter (fun v ↦ ∃ hv : v ∈ B, τB ⟨v, hv⟩ = true)
    have hfA_eq := hpre_eq τA; have hfB_eq := hpre_eq τB
    have hinter_eq : fA ⁻¹' {τA} ∩ fB ⁻¹' {τB} =
        {σ | (∀ v ∈ A₀ ∪ B₀, σ v = false) ∧ (∀ v ∈ A₁ ∪ B₁, σ v = true)} := by
      rw [hfA_eq, hfB_eq]; ext σ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
      exact ⟨fun ⟨⟨hA0, hA1⟩, ⟨hB0, hB1⟩⟩ ↦ ⟨fun v hv ↦ hv.elim (hA0 v) (hB0 v),
        fun v hv ↦ hv.elim (hA1 v) (hB1 v)⟩, fun ⟨h0, h1⟩ ↦
        ⟨⟨fun v hv ↦ h0 v (Or.inl hv), fun v hv ↦ h1 v (Or.inl hv)⟩,
         ⟨fun v hv ↦ h0 v (Or.inr hv), fun v hv ↦ h1 v (Or.inr hv)⟩⟩⟩
    rw [hinter_eq, hfA_eq, hfB_eq, measureReal_allFalse_allTrue_eq_sum (A₀ ∪ B₀) (A₁ ∪ B₁),
      measureReal_allFalse_allTrue_eq_sum A₀ A₁, measureReal_allFalse_allTrue_eq_sum B₀ B₁,
      Finset.sum_mul]
    have hdisj1 : Disjoint A₁ B₁ := hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hfactor : ∀ UA ⊆ A₁, ∀ UB ⊆ B₁,
        μ.real {σ | ∀ v ∈ (A₀ ∪ B₀) ∪ (UA ∪ UB), σ v = false} =
          μ.real {σ | ∀ v ∈ A₀ ∪ UA, σ v = false} * μ.real {σ | ∀ v ∈ B₀ ∪ UB, σ v = false} := by
      intro UA hUA UB hUB
      have hSA : A₀ ∪ UA ⊆ A :=
        Finset.union_subset (Finset.filter_subset _ _) (hUA.trans (Finset.filter_subset _ _))
      have hSB : B₀ ∪ UB ⊆ B :=
        Finset.union_subset (Finset.filter_subset _ _) (hUB.trans (Finset.filter_subset _ _))
      have hind_iff : G.IsIndepSet (((A₀ ∪ UA) ∪ (B₀ ∪ UB) : Finset V) : Set V) ↔
          G.IsIndepSet ((A₀ ∪ UA : Finset V) : Set V) ∧
            G.IsIndepSet ((B₀ ∪ UB : Finset V) : Set V) :=
        ⟨fun hU ↦ ⟨hU.mono (Finset.coe_subset.mpr Finset.subset_union_left),
            hU.mono (Finset.coe_subset.mpr Finset.subset_union_right)⟩,
          fun ⟨hIA, hIB⟩ x hx y hy hxy ↦ by
            rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx <;>
              rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hy | hy
            · exact hIA (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
            · exact hadj x (hSA hx) y (hSB hy)
            · exact fun h ↦ hadj y (hSA hy) x (hSB hx) h.symm
            · exact hIB (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy⟩
      rw [show (A₀ ∪ B₀) ∪ (UA ∪ UB) = (A₀ ∪ UA) ∪ (B₀ ∪ UB) by ext v; simp; tauto,
        hreal_allFalse, hreal_allFalse, hreal_allFalse,
        Finset.card_union_of_disjoint (hAB.mono hSA hSB), pow_add]
      by_cases hIA : G.IsIndepSet ((A₀ ∪ UA : Finset V) : Set V) <;>
        by_cases hIB : G.IsIndepSet ((B₀ ∪ UB : Finset V) : Set V) <;>
        simp only [hind_iff, hIA, hIB, and_self, and_false, false_and, ↓reduceIte, mul_zero,
          zero_mul]
    have hbij : (∑ U ∈ (A₁ ∪ B₁).powerset,
          (-1 : ℝ) ^ U.card * μ.real {σ | ∀ v ∈ (A₀ ∪ B₀) ∪ U, σ v = false}) =
        ∑ pU ∈ A₁.powerset ×ˢ B₁.powerset, (-1 : ℝ) ^ (pU.1 ∪ pU.2).card *
          μ.real {σ | ∀ v ∈ (A₀ ∪ B₀) ∪ (pU.1 ∪ pU.2), σ v = false} := by
      symm
      refine Finset.sum_nbij (fun pU ↦ pU.1 ∪ pU.2) (fun pU hpU ↦ by
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpU
        exact Finset.mem_powerset.mpr (Finset.union_subset_union hpU.1 hpU.2))
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset,
            Finset.mem_powerset] at hp₁ hp₂
          have hi : ∀ {X Y : Finset V}, X ⊆ A₁ → Y ⊆ B₁ →
              (X ∪ Y) ∩ A₁ = X ∧ (X ∪ Y) ∩ B₁ = Y := fun hX hY ↦
            ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hX,
                Finset.disjoint_iff_inter_eq_empty.mp (hdisj1.mono_right hY).symm,
                Finset.union_empty],
             by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hY,
                Finset.disjoint_iff_inter_eq_empty.mp (hdisj1.mono_left hX), Finset.empty_union]⟩
          have h1 := hi hp₁.1 hp₁.2; have h2 := hi hp₂.1 hp₂.2
          exact Prod.ext (by rw [← h1.1, ← h2.1, heq]) (by rw [← h1.2, ← h2.2, heq]))
        (fun U hU ↦ by
          rw [Finset.mem_coe, Finset.mem_powerset] at hU
          exact ⟨(U ∩ A₁, U ∩ B₁), by simp, Finset.ext fun v ↦ by
            simp only [Finset.mem_union, Finset.mem_inter]
            exact ⟨fun hv ↦ hv.elim And.left And.left, fun hv ↦
              (Finset.mem_union.mp (hU hv)).elim (fun h ↦ Or.inl ⟨hv, h⟩)
                (fun h ↦ Or.inr ⟨hv, h⟩)⟩⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun UA hUA ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun UB hUB ↦ ?_
      rw [Finset.mem_powerset] at hUA hUB
      rw [Finset.card_union_of_disjoint (hdisj1.mono hUA hUB), pow_add, hfactor UA hUA UB hUB]; ring
  · rw [show {σ : V → Bool | σ v = true} = {σ | ∀ w ∈ ({v} : Finset V), σ w = true} by ext σ; simp,
      shearerFinMeasure_real_apply G p hw]
    change (∑ σ ∈ Finset.univ.filter (fun σ : V → Bool ↦ ∀ w ∈ ({v} : Finset V), σ w = true),
      shearerWeight G p σ) = p
    rw [sum_shearerWeight_allTrue_on_eq, shearerFunction_singleton]
  · have hnot : ¬ G.IsIndepSet (({u, v} : Finset V) : Set V) := fun hind ↦
      hind (by simp) (by simp) hadj.ne hadj
    have hzero : μ.real {σ : V → Bool | σ u = false ∧ σ v = false} = 0 := by
      rw [show {σ : V → Bool | σ u = false ∧ σ v = false} =
        {σ | ∀ w ∈ ({u, v} : Finset V), σ w = false} by ext σ; simp,
        hreal_allFalse {u, v}]; simp only [hnot, ↓reduceIte]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top μ _)

end IsShearerMeasure

/-! ### Shearer's Minimality Lemma -/

section ShearerMinimality

variable {V : Type*}

private lemma measureReal_insert_allTrue_ge {G : SimpleGraph V} {μ : Measure (V → Bool)}
    [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G (fun v σ ↦ σ v) μ)
    {p : ℝ} {U : Finset V} {v : V} [DecidableEq V] [DecidablePred fun w : V ↦ ¬ G.Adj v w]
    (hv : v ∉ U) (hmarg : p ≤ μ.real {σ | σ v = true}) :
    μ.real {σ | ∀ w ∈ U, σ w = true} -
        (1 - p) * μ.real {σ | ∀ w ∈ U.filter (fun w ↦ ¬ G.Adj v w), σ w = true} ≤
      μ.real {σ | ∀ w ∈ insert v U, σ w = true} := by
  let U₀ := U.filter (fun w ↦ ¬ G.Adj v w)
  have hU₀_sub : U₀ ⊆ U := Finset.filter_subset _ _
  have hm_f : MeasurableSet {σ : V → Bool | σ v = false ∧ ∀ w ∈ U, σ w = true} :=
    (measurableSet_eval v false).inter (measurableSet_allVal U true)
  have hadd : μ.real {σ | ∀ w ∈ U, σ w = true} =
      μ.real {σ | ∀ w ∈ insert v U, σ w = true} +
        μ.real {σ | σ v = false ∧ ∀ w ∈ U, σ w = true} := by
    rw [show {σ : V → Bool | ∀ w ∈ U, σ w = true} =
        {σ | ∀ w ∈ insert v U, σ w = true} ∪ {σ | σ v = false ∧ ∀ w ∈ U, σ w = true} by
        ext σ; simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_insert]
        refine ⟨fun hσ ↦ ?_, fun hσ ↦ hσ.elim (fun h w hw ↦ h w (Or.inr hw)) And.right⟩
        cases hvσ : σ v <;> [exact Or.inr ⟨rfl, hσ⟩;
          exact Or.inl fun w hw ↦ hw.elim (fun h ↦ h ▸ hvσ) (hσ w)],
      measureReal_union (Set.disjoint_left.mpr fun σ h1 h2 ↦ by
        have ht := h1 v (Finset.mem_insert_self v U); simp [ht] at h2) hm_f]
  have hle_sub : μ.real {σ | σ v = false ∧ ∀ w ∈ U, σ w = true} ≤
      μ.real {σ | σ v = false ∧ ∀ w ∈ U₀, σ w = true} :=
    measureReal_mono fun σ ⟨h1, h2⟩ ↦ ⟨h1, fun w hw ↦ h2 w (hU₀_sub hw)⟩
  have hind : IndepFun (fun σ : V → Bool ↦ σ v) (fun σ (u : U₀) ↦ σ u.val) μ :=
    (hdep.indepFun_finset (Finset.disjoint_singleton_left.mpr fun h ↦ hv (hU₀_sub h))
      fun a ha b hb ↦ (Finset.mem_singleton.mp ha) ▸ (Finset.mem_filter.mp hb).2).comp
      (measurable_pi_apply (⟨v, Finset.mem_singleton_self v⟩ : ({v} : Finset V))) measurable_id
  have hfac : μ.real {σ | σ v = false ∧ ∀ w ∈ U₀, σ w = true} =
      μ.real {σ | σ v = false} * μ.real {σ | ∀ w ∈ U₀, σ w = true} := by
    rw [measureReal_def, show {σ : V → Bool | σ v = false ∧ ∀ w ∈ U₀, σ w = true} =
        (fun σ : V → Bool ↦ σ v) ⁻¹' {false} ∩
          (fun σ (u : U₀) ↦ σ u.val) ⁻¹' (Set.univ.pi fun _ : U₀ ↦ ({true} : Set Bool)) by
        ext σ; simp,
      hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton false)
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton true),
      show (fun σ (u : U₀) ↦ σ u.val) ⁻¹' (Set.univ.pi fun _ : U₀ ↦ ({true} : Set Bool)) =
        {σ : V → Bool | ∀ w ∈ U₀, σ w = true} by ext σ; simp,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]; rfl
  have hfalse_le : μ.real {σ | σ v = false} ≤ 1 - p := by
    rw [show {σ : V → Bool | σ v = false} = {σ : V → Bool | σ v = true}ᶜ by ext σ; simp,
      probReal_compl_eq_one_sub (measurableSet_eval v true)]; linarith
  have hmul := mul_le_mul_of_nonneg_right hfalse_le
    (measureReal_nonneg (μ := μ) (s := {σ | ∀ w ∈ U₀, σ w = true}))
  linarith

/-- **Shearer's Minimality Lemma** (joint all-`true` and conditional all-`true` form): for any
vertex type $V$, simple graph $G$, probability measure $\mu$ on $V \to \mathrm{Bool}$ with strong
dependency graph $G$, $p \in [0, 1]$, and finite $W \subseteq V$ whose coordinate marginals are at
least $p$ and all of whose subsets satisfy $\Xi_S(p) \ge 0$,
$\Xi_W(p) \le \mu(\forall v \in W,\, \sigma_v = \mathrm{true})$ and for every $S \subseteq W$ with
$\Xi_S(p) > 0$, $\mu(\forall v \in S,\, \sigma_v = \mathrm{true}) > 0$ and
$\Xi_W(p) / \Xi_S(p) \le \mu(\forall v \in W,\, \sigma_v = \mathrm{true}) /
\mu(\forall v \in S,\, \sigma_v = \mathrm{true})$. -/
theorem shearer_minimality_allTrue_and_cond {G : SimpleGraph V} {μ : Measure (V → Bool)}
    [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G (fun v σ ↦ σ v) μ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {W : Finset V}
    (hmarg : ∀ v ∈ W, p ≤ μ.real {σ | σ v = true})
    (hnonneg : ∀ S ⊆ W, 0 ≤ shearerFunction G S p) :
    shearerFunction G W p ≤ μ.real {σ | ∀ v ∈ W, σ v = true} ∧
      ∀ S ⊆ W, 0 < shearerFunction G S p →
        0 < μ.real {σ | ∀ v ∈ S, σ v = true} ∧
          shearerFunction G W p / shearerFunction G S p ≤
            μ.real {σ | ∀ v ∈ W, σ v = true} / μ.real {σ | ∀ v ∈ S, σ v = true} := by
  classical
  let P (S : Finset V) : ℝ := μ.real {σ | ∀ v ∈ S, σ v = true}
  let Ξ (S : Finset V) : ℝ := shearerFunction G S p
  have hmain : ∀ n : ℕ, ∀ (W : Finset V), W.card ≤ n →
      (∀ v ∈ W, p ≤ μ.real {σ | σ v = true}) → (∀ S ⊆ W, 0 ≤ Ξ S) →
      ∀ S ⊆ W, 0 < Ξ S → 0 < P S ∧ Ξ W / Ξ S ≤ P W / P S := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W hWcard hmargW hnonnegW
      have hone_step : ∀ {U : Finset V} {v : V}, v ∉ U → insert v U = W → 0 < Ξ U →
          0 < P U ∧ Ξ W / Ξ U ≤ P W / P U := by
        intro U v hvU hWU hUpos
        have hUsub : U ⊆ W := hWU ▸ Finset.subset_insert v U
        have hUcard : U.card < n := by
          have : U.card + 1 = W.card := by rw [← hWU, Finset.card_insert_of_notMem hvU]
          omega
        have hU_ih := ih U.card hUcard U le_rfl (fun w hw ↦ hmargW w (hUsub hw))
          (fun A hA ↦ hnonnegW A (hA.trans hUsub))
        have hPUpos : 0 < P U := lt_of_lt_of_le hUpos
          (by simpa [P, Ξ, shearerFunction_empty] using (hU_ih ∅ (Finset.empty_subset U)
            (by simp [Ξ])).2)
        refine ⟨hPUpos, ?_⟩
        let U₀ := U.filter (fun w ↦ ¬ G.Adj v w)
        have hU₀sub : U₀ ⊆ U := Finset.filter_subset _ _
        have hU₀pos : 0 < Ξ U₀ :=
          lt_of_lt_of_le hUpos (shearerFunction_anti_subset G hp.2 hnonnegW hU₀sub hUsub)
        have hratio_inv : P U₀ / P U ≤ Ξ U₀ / Ξ U := by
          simpa [inv_div] using inv_anti₀ (div_pos hUpos hU₀pos) (hU_ih U₀ hU₀sub hU₀pos).2
        have hge : P U - (1 - p) * P U₀ ≤ P W := hWU ▸
          measureReal_insert_allTrue_ge hdep hvU (hmargW v (hWU ▸ Finset.mem_insert_self v U))
        have hdiv : 1 - (1 - p) * (P U₀ / P U) ≤ P W / P U := by
          rw [le_div_iff₀ hPUpos]
          have hcancel : (1 - (1 - p) * (P U₀ / P U)) * P U = P U - (1 - p) * P U₀ := by
            field_simp [hPUpos.ne']
          linarith
        have hmid := mul_le_mul_of_nonneg_left hratio_inv (sub_nonneg.mpr hp.2)
        have hrec : Ξ W / Ξ U = 1 - (1 - p) * (Ξ U₀ / Ξ U) := by
          have h1 : Ξ W = Ξ U - (1 - p) * Ξ U₀ :=
            hWU ▸ shearerFunction_insert_of_notMem G hvU p
          rw [h1]; field_simp [hUpos.ne']
        linarith
      have hstrict : ∀ S ⊆ W, S ≠ W → 0 < Ξ S → 0 < P S ∧ Ξ W / Ξ S ≤ P W / P S := by
        intro S hSW hne hSpos
        obtain ⟨v, hv⟩ := Finset.sdiff_nonempty.mpr fun hWS ↦ hne (Finset.Subset.antisymm hSW hWS)
        rw [Finset.mem_sdiff] at hv
        let U := W.erase v
        have hvU : v ∉ U := Finset.notMem_erase v W
        have hWU : insert v U = W := Finset.insert_erase hv.1
        have hUcard : U.card < n := by
          have : U.card + 1 = W.card := by rw [← hWU, Finset.card_insert_of_notMem hvU]
          omega
        have hU_ih := ih U.card hUcard U le_rfl (fun w hw ↦ hmargW w (Finset.erase_subset v W hw))
          (fun A hA ↦ hnonnegW A (hA.trans (Finset.erase_subset v W))) S
          (fun w hw ↦ Finset.mem_erase.mpr ⟨fun h ↦ hv.2 (h ▸ hw), hSW hw⟩) hSpos
        refine ⟨hU_ih.1, ?_⟩
        by_cases hUzero : Ξ U = 0
        · have hWzero : Ξ W = 0 := le_antisymm
            (hUzero ▸ shearerFunction_anti_subset G hp.2 hnonnegW (Finset.erase_subset v W)
              Finset.Subset.rfl) (hnonnegW W Finset.Subset.rfl)
          rw [hWzero, zero_div]; exact div_nonneg measureReal_nonneg hU_ih.1.le
        · have hUpos : 0 < Ξ U :=
            lt_of_le_of_ne (hnonnegW U (Finset.erase_subset v W)) (Ne.symm hUzero)
          have ⟨hPUpos, hstep⟩ := hone_step hvU hWU hUpos
          have hmul := mul_le_mul hstep hU_ih.2 (div_nonneg hUpos.le hSpos.le)
            (div_nonneg measureReal_nonneg hPUpos.le)
          have hL : (Ξ W / Ξ U) * (Ξ U / Ξ S) = Ξ W / Ξ S := by field_simp [hUpos.ne', hSpos.ne']
          have hR : (P W / P U) * (P U / P S) = P W / P S := by
            field_simp [hPUpos.ne', hU_ih.1.ne']
          linarith
      intro S hSW hSpos
      by_cases hEq : S = W
      · subst hEq
        by_cases h0 : S = ∅
        · subst h0; simp [P, Ξ]
        · have hWle : Ξ S ≤ P S := by
            simpa [P, Ξ, shearerFunction_empty] using
              (hstrict ∅ (Finset.empty_subset S) (Ne.symm h0) (by simp [Ξ])).2
          have hPSpos : 0 < P S := lt_of_lt_of_le hSpos hWle
          exact ⟨hPSpos, by rw [div_self hSpos.ne', div_self hPSpos.ne']⟩
      · exact hstrict S hSW hEq hSpos
  have hcond := hmain W.card W le_rfl hmarg hnonneg
  exact ⟨by simpa [P, Ξ, shearerFunction_empty] using
    (hcond ∅ (Finset.empty_subset W) (by simp [Ξ])).2, hcond⟩

/-- All-`true` specialization of Shearer's minimality lemma. -/
theorem shearer_minimality_allTrue {G : SimpleGraph V} {μ : Measure (V → Bool)}
    [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G (fun v σ ↦ σ v) μ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {W : Finset V}
    (hmarg : ∀ v ∈ W, p ≤ μ.real {σ | σ v = true})
    (hnonneg : ∀ S ⊆ W, 0 ≤ shearerFunction G S p) :
    shearerFunction G W p ≤ μ.real {σ | ∀ v ∈ W, σ v = true} :=
  (shearer_minimality_allTrue_and_cond hdep hp hmarg hnonneg).1

/-- Conditional all-`true` specialization of Shearer's minimality lemma. -/
theorem shearer_minimality_cond_allTrue {G : SimpleGraph V} {μ : Measure (V → Bool)}
    [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G (fun v σ ↦ σ v) μ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {W S : Finset V}
    (hmarg : ∀ v ∈ W, p ≤ μ.real {σ | σ v = true})
    (hnonneg : ∀ U ⊆ W, 0 ≤ shearerFunction G U p) (hSW : S ⊆ W)
    (hSpos : 0 < shearerFunction G S p) :
    0 < μ.real {σ | ∀ v ∈ S, σ v = true} ∧
      shearerFunction G W p / shearerFunction G S p ≤
        μ.real {σ | ∀ v ∈ W, σ v = true} / μ.real {σ | ∀ v ∈ S, σ v = true} :=
  (shearer_minimality_allTrue_and_cond hdep hp hmarg hnonneg).2 S hSW hSpos

end ShearerMinimality

/-! ### Finite-graph Shearer critical threshold and Scott–Sokal characterization -/

section ShearerFinThreshold

variable {V W' : Type*}

/-- The critical Shearer threshold $p_{\mathrm{Sh}}(G)$ of a finite simple graph $G$:
$p_{\mathrm{Sh}}(G) = \sup \{p \in [0, 1] : \exists W \subseteq V,\ \Xi_W(p) \le 0\}$. -/
noncomputable def shearerFinThreshold (G : SimpleGraph V) : ℝ :=
  sSup {p ∈ Set.Icc (0 : ℝ) 1 | ∃ W : Finset V, shearerFunction G W p ≤ 0}

/-- Definitional unfolding of `ProbabilityTheory.shearerFinThreshold`. -/
theorem shearerFinThreshold_def (G : SimpleGraph V) :
    shearerFinThreshold G =
      sSup {p ∈ Set.Icc (0 : ℝ) 1 | ∃ W : Finset V, shearerFunction G W p ≤ 0} := rfl

private lemma shearerFinThreshold_set_bddAbove (G : SimpleGraph V) :
    BddAbove {p ∈ Set.Icc (0 : ℝ) 1 | ∃ W : Finset V, shearerFunction G W p ≤ 0} :=
  ⟨1, fun _ hp ↦ hp.1.2⟩

/-- `shearerFinThreshold G` is always nonnegative. -/
theorem shearerFinThreshold_nonneg (G : SimpleGraph V) : 0 ≤ shearerFinThreshold G := by
  let S := {p ∈ Set.Icc (0 : ℝ) 1 | ∃ W : Finset V, shearerFunction G W p ≤ 0}
  change 0 ≤ sSup S
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp⟩ := hne; exact hp.1.1.trans (le_csSup (shearerFinThreshold_set_bddAbove G) hp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- The finite-graph Shearer threshold always lies in $[0, 1)$. -/
theorem shearerFinThreshold_mem_Ico [Finite V] (G : SimpleGraph V) :
    0 ≤ shearerFinThreshold G ∧ shearerFinThreshold G < 1 := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let S := {p ∈ Set.Icc (0 : ℝ) 1 | ∃ W : Finset V, shearerFunction G W p ≤ 0}
  refine ⟨shearerFinThreshold_nonneg G, ?_⟩
  have hcont : ∀ W : Finset V, ∃ δ > 0, ∀ p : ℝ, |p - 1| < δ → 0 < shearerFunction G W p := by
    intro W
    obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.mp
      ((continuous_shearerFunction G W).continuousAt (x := 1))) (1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩
    have hdist := hball (by simpa [Real.dist_eq] using hp)
    rw [shearerFunction_one, Real.dist_eq, abs_lt] at hdist; linarith
  choose δ hδpos hδprop using hcont
  let δmin : ℝ := (Finset.univ : Finset (Finset V)).inf' Finset.univ_nonempty δ
  have hδmin_pos : 0 < δmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun W _ ↦ hδpos W
  have hupper : ∀ p ∈ S, p ≤ max 0 (1 - δmin / 2) := fun p ⟨hpIcc, W, hWle⟩ ↦ by
    by_contra hgt; push Not at hgt
    have h1 : 1 - δmin / 2 < p := lt_of_le_of_lt (le_max_right _ _) hgt
    have hδle : δmin ≤ δ W := Finset.inf'_le δ (Finset.mem_univ W)
    linarith [hδprop W p (abs_lt.mpr ⟨by linarith, by linarith [hpIcc.2]⟩)]
  exact lt_of_le_of_lt (Real.sSup_le hupper (le_max_left _ _)) (max_lt zero_lt_one (by linarith))

/-- Strictly above `shearerFinThreshold G` (and at most $1$), `shearerFunction G W p > 0`. -/
theorem shearerFunction_pos_of_shearerFinThreshold_lt (G : SimpleGraph V) {p : ℝ}
    (hlt : shearerFinThreshold G < p) (hp1 : p ≤ 1) (W : Finset V) :
    0 < shearerFunction G W p := by
  by_contra hle; push Not at hle
  exact not_le_of_gt hlt (le_csSup (shearerFinThreshold_set_bddAbove G)
    ⟨⟨(shearerFinThreshold_nonneg G).trans hlt.le, hp1⟩, W, hle⟩)

/-- On $[p_{\mathrm{Sh}}(G), 1]$, `shearerFunction G W p ≥ 0` for every subset $W \subseteq V$. -/
theorem shearerFunction_nonneg_of_shearerFinThreshold_le (G : SimpleGraph V) {p : ℝ}
    (hle : shearerFinThreshold G ≤ p) (hp1 : p ≤ 1) (W : Finset V) :
    0 ≤ shearerFunction G W p := by
  rcases eq_or_lt_of_le hp1 with rfl | hplt1
  · simp
  · have hlim : Filter.Tendsto (fun n : ℕ ↦ p + (1 - p) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds p) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat (1 - p)).comp
        (Filter.tendsto_add_atTop_nat 1)).const_add p
    refine ge_of_tendsto (((continuous_shearerFunction G W).tendsto p).comp hlim)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact (shearerFunction_pos_of_shearerFinThreshold_lt G
      (by linarith [div_pos (sub_pos.mpr hplt1) hpos])
      (by linarith [div_le_self (sub_nonneg.mpr hp1) hge1]) W).le

/-- On a finite graph, `shearerFinMeasure G p` is a Shearer measure whenever
$p \in [p_{\mathrm{Sh}}(G), 1]$. -/
theorem isShearerMeasure_shearerFinMeasure [Fintype V] (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerFinThreshold G) 1) :
    IsShearerMeasure G p (shearerFinMeasure G p) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨(shearerFinThreshold_nonneg G).trans hp.1, hp.2⟩
  exact isShearerMeasure_shearerFinMeasure_of_nonneg G hpIcc
    ((shearerWeight_nonneg_iff G hpIcc).mpr fun W ↦
      shearerFunction_nonneg_of_shearerFinThreshold_le G hp.1 hp.2 W)

/-- Monotonicity of `shearerFunction G W` on $[p_{\mathrm{Sh}}(G), 1]$. -/
theorem shearerFunction_mono_of_shearerFinThreshold_le [Finite V] (G : SimpleGraph V)
    (W : Finset V) {p₁ p₂ : ℝ} (h1 : shearerFinThreshold G ≤ p₁) (h12 : p₁ ≤ p₂)
    (h2 : p₂ ≤ 1) : shearerFunction G W p₁ ≤ shearerFunction G W p₂ := by
  have : Fintype V := Fintype.ofFinite V
  have hμ := isShearerMeasure_shearerFinMeasure G ⟨h1.trans h12, h2⟩
  have _ : IsProbabilityMeasure (shearerFinMeasure G p₂) := hμ.isProbabilityMeasure
  have hle := shearer_minimality_allTrue (W := W) hμ.isStrongDependencyGraph
    ⟨(shearerFinThreshold_nonneg G).trans h1, h12.trans h2⟩
    (fun v _ ↦ by rw [hμ.measureReal_eval_true v]; exact h12)
    (fun S _ ↦ shearerFunction_nonneg_of_shearerFinThreshold_le G h1 (h12.trans h2) S)
  rwa [hμ.measureReal_allTrue_eq_shearerFunction W] at hle

/-- For any nonempty finite graph $G$, `shearerFunction G Finset.univ (shearerFinThreshold G) = 0`.
-/
theorem shearerFunction_univ_shearerFinThreshold_eq_zero [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : shearerFunction G Finset.univ (shearerFinThreshold G) = 0 := by
  classical
  let S := {p ∈ Set.Icc (0 : ℝ) 1 | ∃ W : Finset V, shearerFunction G W p ≤ 0}
  have hS_closed : IsClosed S := by
    rw [show S = Set.Icc (0 : ℝ) 1 ∩ ⋃ W : Finset V, {p : ℝ | shearerFunction G W p ≤ 0} by
      ext p; simp [S]]
    exact isClosed_Icc.inter (isClosed_iUnion_of_finite fun W ↦
      isClosed_le (continuous_shearerFunction G W) continuous_const)
  have hS_ne : S.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨0, ⟨⟨le_rfl, zero_le_one⟩, {v}, by simp⟩⟩
  rcases hS_closed.csSup_mem hS_ne (shearerFinThreshold_set_bddAbove G) with ⟨hpIcc, W₀, hW₀le⟩
  have hnonneg : ∀ U ⊆ (Finset.univ : Finset V),
      0 ≤ shearerFunction G U (shearerFinThreshold G) := fun U _ ↦
    shearerFunction_nonneg_of_shearerFinThreshold_le G le_rfl hpIcc.2 U
  exact le_antisymm ((shearerFunction_anti_subset G hpIcc.2 hnonneg (Finset.subset_univ W₀)
    Finset.Subset.rfl).trans hW₀le) (hnonneg Finset.univ Finset.Subset.rfl)

/-- `shearerFinThreshold G` equals the largest root in $[0, 1]$ of `shearerFunction G Finset.univ`.
-/
theorem shearerFinThreshold_eq_sSup_univ [Fintype V] (G : SimpleGraph V) :
    shearerFinThreshold G =
      sSup {p ∈ Set.Icc (0 : ℝ) 1 | shearerFunction G Finset.univ p ≤ 0} := by
  by_cases hne : Nonempty V
  · have hpc_mem : shearerFinThreshold G ∈
        {p ∈ Set.Icc (0 : ℝ) 1 | shearerFunction G Finset.univ p ≤ 0} :=
      ⟨⟨(shearerFinThreshold_mem_Ico G).1, (shearerFinThreshold_mem_Ico G).2.le⟩,
        (shearerFunction_univ_shearerFinThreshold_eq_zero G).le⟩
    exact le_antisymm (le_csSup ⟨1, fun _ hp ↦ hp.1.2⟩ hpc_mem)
      (csSup_le_csSup (shearerFinThreshold_set_bddAbove G) ⟨shearerFinThreshold G, hpc_mem⟩
        fun _ hp ↦ ⟨hp.1, Finset.univ, hp.2⟩)
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    rw [shearerFinThreshold_def,
      show {p ∈ Set.Icc (0 : ℝ) 1 | ∃ W : Finset V, shearerFunction G W p ≤ 0} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, W, hW⟩ ↦ by
          rw [Finset.eq_empty_of_isEmpty W, shearerFunction_empty] at hW; linarith,
      show {p ∈ Set.Icc (0 : ℝ) 1 | shearerFunction G Finset.univ p ≤ 0} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hW⟩ ↦ by
          rw [Finset.eq_empty_of_isEmpty Finset.univ, shearerFunction_empty] at hW; linarith]

private lemma shearerFunction_pos_of_isShearerMeasure_lt {G : SimpleGraph V} {p q : ℝ}
    {μ : Measure (V → Bool)} (hμ : IsShearerMeasure G p μ) (hpq : p < q) (hq1 : q ≤ 1)
    (W : Finset V) : 0 < shearerFunction G W q := by
  classical
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h1p : 0 < 1 - p := by linarith
  let r : ℝ := (q - p) / (1 - p)
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hpq) h1p
  let rI : unitInterval := ⟨r, hr_pos.le, (div_le_one h1p).mpr (by linarith)⟩
  let β : Measure (V → Bool) := bernoulliHomMeasure V rI
  let ν : Measure ((V → Bool) × (V → Bool)) := μ.prod β
  let φ : (V → Bool) × (V → Bool) → (V → Bool) := fun z v ↦ z.1 v || z.2 v
  have hφ : Measurable φ := Measurable.of_eval fun v ↦ by
    change Measurable ((fun b : Bool × Bool ↦ b.1 || b.2) ∘
      fun z : (V → Bool) × (V → Bool) ↦ (z.1 v, z.2 v))
    exact (measurable_of_countable _).comp
      (((measurable_pi_apply v).comp measurable_fst).prodMk
        ((measurable_pi_apply v).comp measurable_snd))
  let μq : Measure (V → Bool) := ν.map φ
  have hμq_prob : IsProbabilityMeasure μq :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμq_dep : IsStrongDependencyGraph G (fun v σ ↦ σ v) μq := by
    refine isStrongDependencyGraph_map hφ (fun v ↦ measurable_pi_apply v)
      (isStrongDependencyGraph_iff.mpr ⟨fun v ↦ (measurable_pi_apply v).comp hφ,
        fun A B hAB hadj ↦ ?_⟩)
    let fA : (V → Bool) → (A → Bool) := fun σ a ↦ σ a.val
    let fB : (V → Bool) → (B → Bool) := fun σ b ↦ σ b.val
    have hfA : Measurable fA := Measurable.of_eval fun a ↦ measurable_pi_apply a.val
    have hfB : Measurable fB := Measurable.of_eval fun b ↦ measurable_pi_apply b.val
    have hInd_g : IndepFun (fun z : (V → Bool) × (V → Bool) ↦ (fA z.1, fA z.2))
        (fun z : (V → Bool) × (V → Bool) ↦ (fB z.1, fB z.2)) ν := by
      refine indepFun_of_finite_singleton
        ((hfA.comp measurable_fst).prodMk (hfA.comp measurable_snd))
        ((hfB.comp measurable_fst).prodMk (hfB.comp measurable_snd)) fun x y ↦ ?_
      have hμ_ind := hμ.isStrongDependencyGraph.indepFun_finset hAB hadj
      have hβ_ind : IndepFun fA fB β :=
        (iIndepFun_eval_bernoulliProdMeasure (fun _ : V ↦ rI)).indepFun_finset A B hAB
          (fun _ ↦ measurable_pi_apply _)
      rw [show (fun z : (V → Bool) × (V → Bool) ↦ (fA z.1, fA z.2)) ⁻¹' {x} =
          (fA ⁻¹' {x.1}) ×ˢ (fA ⁻¹' {x.2}) by ext ⟨σ, η⟩; simp [fA, Prod.ext_iff],
        show (fun z : (V → Bool) × (V → Bool) ↦ (fB z.1, fB z.2)) ⁻¹' {y} =
          (fB ⁻¹' {y.1}) ×ˢ (fB ⁻¹' {y.2}) by ext ⟨σ, η⟩; simp [fB, Prod.ext_iff],
        Set.prod_inter_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        hμ_ind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x.1)
          (measurableSet_singleton y.1),
        hβ_ind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x.2)
          (measurableSet_singleton y.2)]
      ring
    exact hInd_g.comp
      (measurable_of_countable fun p : (A → Bool) × (A → Bool) ↦ fun a ↦ p.1 a || p.2 a)
      (measurable_of_countable fun p : (B → Bool) × (B → Bool) ↦ fun b ↦ p.1 b || p.2 b)
  have hμq_marg : ∀ v : V, μq.real {σ | σ v = true} = q := fun v ↦ by
    rw [show {σ : V → Bool | σ v = true} = {σ : V → Bool | σ v = false}ᶜ by ext σ; simp,
      probReal_compl_eq_one_sub (measurableSet_eval v false)]
    have hfalse : μq.real {σ | σ v = false} = (1 - p) * (1 - r) := by
      dsimp only [μq]
      rw [measureReal_def, Measure.map_apply hφ (measurableSet_eval v false),
        show φ ⁻¹' {σ : V → Bool | σ v = false} =
          {σ : V → Bool | σ v = false} ×ˢ {η : V → Bool | η v = false} by ext ⟨σ, η⟩; simp [φ],
        Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        hμ.measureReal_eval_false v]
      exact congrArg ((1 - p) * ·) (bernoulliProdMeasure_real_eval_false (fun _ : V ↦ rI) v)
    have h1r : (1 - p) * (1 - r) = 1 - q := by dsimp [r]; field_simp [h1p.ne']; ring
    linarith
  have hμq_adj : ∀ u v, G.Adj u v → μq {σ | σ u = false ∧ σ v = false} = 0 := fun u v hadj ↦ by
    dsimp only [μq]; rw [Measure.map_apply hφ (measurableSet_pair_false u v)]
    exact measure_mono_null
      (show φ ⁻¹' {σ : V → Bool | σ u = false ∧ σ v = false} ⊆
          {σ : V → Bool | σ u = false ∧ σ v = false} ×ˢ Set.univ from fun ⟨σ, η⟩ ⟨hu, hv⟩ ↦ by
        simp only [φ, Bool.or_eq_false_iff] at hu hv; exact ⟨⟨hu.1, hv.1⟩, trivial⟩)
      (by rw [Measure.prod_prod, hμ.measure_adj_false hadj, zero_mul])
  have hμq : IsShearerMeasure G q μq :=
    ⟨⟨hμ.mem_Icc.1.trans hpq.le, hq1⟩, hμq_prob, hμq_dep, hμq_marg, hμq_adj⟩
  rw [← hμq.measureReal_allTrue_eq_shearerFunction W]
  have hle : ν.real (Set.univ ×ˢ {η : V → Bool | ∀ v ∈ W, η v = true}) ≤
      μq.real {σ | ∀ v ∈ W, σ v = true} := by
    dsimp only [μq]
    rw [measureReal_def, measureReal_def, Measure.map_apply hφ (measurableSet_allVal W true),
      ← measureReal_def, ← measureReal_def]
    exact measureReal_mono fun ⟨σ, η⟩ ⟨_, hη⟩ v hv ↦ Bool.or_eq_true_iff.mpr (Or.inr (hη v hv))
  have hν_val : ν.real (Set.univ ×ˢ {η : V → Bool | ∀ v ∈ W, η v = true}) = r ^ W.card := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, probReal_univ,
      one_mul]
    change ((bernoulliProdMeasure (fun _ : V ↦ rI)) {η | ∀ v ∈ W, η v = true}).toReal = _
    rw [show {η : V → Bool | ∀ v ∈ W, η v = true} =
        ⋂ v ∈ W, (fun η : V → Bool ↦ η v) ⁻¹' ({true} : Set Bool) by ext η; simp,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (iIndepFun_eval_bernoulliProdMeasure (fun _ : V ↦ rI))) W (sets := fun _ ↦ {true})
        (fun _ _ ↦ measurableSet_singleton true), ENNReal.toReal_prod,
      Finset.prod_congr rfl (fun v _ ↦ by
        change (bernoulliProdMeasure (fun _ : V ↦ rI)).real {η | η v = true} = r
        exact bernoulliProdMeasure_real_eval_true (fun _ : V ↦ rI) v),
      Finset.prod_const]
  exact lt_of_lt_of_le (pow_pos hr_pos W.card) (hν_val ▸ hle)

/-- **Scott–Sokal characterization of finite Shearer measures**: on a finite simple graph $G$,
there exists a unique Shearer measure for $(G, p)$ iff $p \in [p_{\mathrm{Sh}}(G), 1]$. -/
theorem existsUnique_isShearerMeasure_fintype_iff [Finite V] (G : SimpleGraph V) (p : ℝ) :
    (∃! μ : Measure (V → Bool), IsShearerMeasure G p μ) ↔
      p ∈ Set.Icc (shearerFinThreshold G) 1 := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun ⟨μ, hμ, _⟩ ↦ ⟨?_, hμ.mem_Icc.2⟩,
    fun hp ↦ ⟨shearerFinMeasure G p, isShearerMeasure_shearerFinMeasure G hp,
      fun _ hμ ↦ hμ.eq_shearerFinMeasure⟩⟩
  rw [shearerFinThreshold_def]
  refine Real.sSup_le (fun q ⟨hqIcc, W, hWle⟩ ↦ ?_) hμ.mem_Icc.1
  by_contra hpq; push Not at hpq
  linarith [shearerFunction_pos_of_isShearerMeasure_lt hμ hpq hqIcc.2 W]

/-- Monotonicity of `shearerFinThreshold` under induced embeddings $e : H \hookrightarrow_g G$
between simple graphs. -/
theorem shearerFinThreshold_mono_embedding {H : SimpleGraph V}
    {G : SimpleGraph W'} (e : H ↪g G) : shearerFinThreshold H ≤ shearerFinThreshold G := by
  rw [shearerFinThreshold_def]
  refine Real.sSup_le (fun p ⟨hpIcc, A, hAle⟩ ↦ ?_) (shearerFinThreshold_nonneg G)
  exact le_csSup (shearerFinThreshold_set_bddAbove G)
    ⟨hpIcc, A.map e.toEmbedding, by rwa [shearerFunction_map_embedding]⟩

/-- The critical Shearer threshold of the edgeless graph $\bot$ is $0$. -/
@[simp]
theorem shearerFinThreshold_bot : shearerFinThreshold (⊥ : SimpleGraph V) = 0 := by
  refine le_antisymm ?_ (shearerFinThreshold_nonneg (⊥ : SimpleGraph V))
  rw [shearerFinThreshold_def]
  refine Real.sSup_le (fun p ⟨_, W, hWle⟩ ↦ ?_) le_rfl
  rw [shearerFunction_bot] at hWle
  by_contra hp; push Not at hp; linarith [pow_pos hp W.card]

end ShearerFinThreshold

/-! ### Concrete nontrivial witnesses on `SimpleGraph.pathGraph 2` -/

section PathGraphTwoWitness

/-- On `SimpleGraph.pathGraph 2` (a single edge on `Fin 2`), `shearerFunction` equals $2p - 1$. -/
theorem shearerFunction_pathGraph_two_univ (p : ℝ) :
    shearerFunction (SimpleGraph.pathGraph 2) Finset.univ p = 2 * p - 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = insert (0 : Fin 2) {(1 : Fin 2)} := by decide
  have hnotmem : (0 : Fin 2) ∉ ({(1 : Fin 2)} : Finset (Fin 2)) := by decide
  have hfilt : ({(1 : Fin 2)} : Finset (Fin 2)).filter
      (fun w ↦ ¬ (SimpleGraph.pathGraph 2).Adj 0 w) = ∅ := by decide
  rw [huniv, shearerFunction_insert_of_notMem (SimpleGraph.pathGraph 2) hnotmem p, hfilt,
    shearerFunction_singleton, shearerFunction_empty]; ring

/-- The finite Shearer critical threshold of `SimpleGraph.pathGraph 2` equals $1/2$. -/
theorem shearerFinThreshold_pathGraph_two :
    shearerFinThreshold (SimpleGraph.pathGraph 2) = 1 / 2 := by
  rw [shearerFinThreshold_eq_sSup_univ]
  have hset : {p ∈ Set.Icc (0 : ℝ) 1 |
      shearerFunction (SimpleGraph.pathGraph 2) Finset.univ p ≤ 0} = Set.Icc (0 : ℝ) (1 / 2) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_Icc, shearerFunction_pathGraph_two_univ]
    exact ⟨fun ⟨⟨h0, _⟩, h2⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0, by linarith⟩, by linarith⟩⟩
  rw [hset, csSup_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Positive nontrivial witness on `SimpleGraph.pathGraph 2` at $p = 1/2$. -/
theorem isShearerMeasure_shearerFinMeasure_pathGraph_two_half :
    IsShearerMeasure (SimpleGraph.pathGraph 2) (1 / 2)
      (shearerFinMeasure (SimpleGraph.pathGraph 2) (1 / 2)) :=
  isShearerMeasure_shearerFinMeasure (SimpleGraph.pathGraph 2)
    ⟨by rw [shearerFinThreshold_pathGraph_two], by norm_num⟩

/-- Negative nontrivial witness on `SimpleGraph.pathGraph 2` at $p = 1/4 < 1/2$. -/
theorem not_exists_isShearerMeasure_pathGraph_two_quarter :
    ¬ ∃ μ : Measure (Fin 2 → Bool), IsShearerMeasure (SimpleGraph.pathGraph 2) (1 / 4) μ := by
  rintro ⟨μ, hμ⟩
  have hmem := (existsUnique_isShearerMeasure_fintype_iff (SimpleGraph.pathGraph 2) (1 / 4)).mp
    ⟨μ, hμ, fun _ h' ↦ h'.eq_shearerFinMeasure.trans hμ.eq_shearerFinMeasure.symm⟩
  rw [shearerFinThreshold_pathGraph_two] at hmem
  norm_num at hmem

end PathGraphTwoWitness

end ProbabilityTheory
