module

public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Functionality
public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# Graphs of Small Functionality: Threshold Graphs, Forests, Cographs, and Anti-Twins

Small-functionality characterizations and classes with functionality at most `1`:
- Vertex and graph functionality `0`, bridged directly to `SimpleGraph.IsThresholdGraph`;
- Functionality `≤ 1` for finite forests and their complements, and for finite cographs (`sd = 0`);
- Anti-twins `PaperLib.SimpleGraph.AreAntiTwins` and non-distinguishing sets
  `PaperLib.SimpleGraph.nonDistinguishingSet`,
  yielding `vertexFunctionality G x ≤ (nonDistinguishingSet G x y).ncard + 1`;
- Pendant–twin constructible graphs `PaperLib.SimpleGraph.IsPendantTwinConstructible`, all having
  functionality at most `1`;
- Exact evaluations and separations on `cycleGraph 4`, `cycleGraph 5`, and `pathGraph 4`.

## Main declarations

- **Zero functionality & threshold bridge**: `PaperLib.SimpleGraph.vertexFunctionality_eq_zero_iff`,
  `PaperLib.SimpleGraph.functionality_eq_zero_iff`,
  `PaperLib.SimpleGraph.functionality_eq_zero_iff_isThresholdGraph`,
  `PaperLib.SimpleGraph.functionality_bot`, `PaperLib.SimpleGraph.functionality_top`,
  `PaperLib.SimpleGraph.symmDiffParam_bot`, `PaperLib.SimpleGraph.symmDiffParam_top`.
- **Forests & cographs**: `PaperLib.SimpleGraph.IsAcyclic.functionality_le_one`,
  `PaperLib.SimpleGraph.IsAcyclic.functionality_le_one_compl`,
  `PaperLib.SimpleGraph.IsCograph.symmDiffParam_eq_zero`,
  `PaperLib.SimpleGraph.IsCograph.functionality_le_one`.
- **Anti-twins & non-distinguishing sets**: `PaperLib.SimpleGraph.AreAntiTwins`,
  `PaperLib.SimpleGraph.nonDistinguishingSet`,
  `PaperLib.SimpleGraph.nonDistinguishingSet_eq_empty_iff_areAntiTwins`,
  `PaperLib.SimpleGraph.vertexFunctionality_le_ncard_nonDistinguishingSet_add_one`,
  `PaperLib.SimpleGraph.AreAntiTwins.vertexFunctionality_le_one`.
- **Pendant–twin constructible graphs**: `PaperLib.SimpleGraph.IsPendantTwinConstructible`,
  `PaperLib.SimpleGraph.IsPendantTwinConstructible.functionality_le_one`.
- **Concrete evaluations**: `PaperLib.SimpleGraph.symmDiffParam_cycleGraph_four`,
  `PaperLib.SimpleGraph.functionality_cycleGraph_four`,
  `PaperLib.SimpleGraph.functionality_cycleGraph_five`,
  `PaperLib.SimpleGraph.symmDiffParam_cycleGraph_five`,
  `PaperLib.SimpleGraph.functionality_pathGraph_four`,
  `PaperLib.SimpleGraph.symmDiffParam_pathGraph_four`.

## References

- R. Diestel, *Graph Theory*, Springer, 2025, DOI:10.1007/978-3-662-70107-2.
- B. Alecu, A. Atminas, and V. Lozin, *Graph functionality*, J. Combin. Theory Ser. B (2020),
  DOI:10.1016/j.jctb.2020.11.002.
- D. G. Corneil, H. Lerchs, and L. Stewart Burlingham, *Complement reducible graphs*, Discrete
  Appl. Math. (1981), DOI:10.1016/0166-218x(81)90013-5.
- N. V. R. Mahadev and U. N. Peled, *Threshold Graphs and Related Topics*, Elsevier, 1995,
  DOI:10.1016/s0167-5060(06)x8001-9.
* Clément Dallard, Vadim Lozin, Martin Milanič, Kenny Štorgel, Viktor Zamaraev, *Functionality
  of box intersection graphs*, arXiv:2301.09493 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ThresholdAndZero

variable {V : Type*}

/-- On a finite vertex type, `vertexFunctionality G y = 0` iff `y` is isolated
(`G.neighborSet y = ∅`) or universal (`G.neighborSet y = {y}ᶜ`). -/
theorem vertexFunctionality_eq_zero_iff [Finite V] {G : SimpleGraph V} {y : V} :
    vertexFunctionality G y = 0 ↔ G.neighborSet y = ∅ ∨ G.neighborSet y = {y}ᶜ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ Nat.eq_zero_of_le_zero ?_⟩
  · obtain ⟨k, hk0, x, hx⟩ : ∃ k, k = 0 ∧ ∃ x : Fin k → V, IsVertexFunctionOf G y x :=
      ⟨vertexFunctionality G y, h0, exists_isVertexFunctionOf_vertexFunctionality G y⟩
    subst hk0
    obtain ⟨_, hund⟩ := isVertexFunctionOf_iff_forall_undistinguished.mp hx
    by_cases hex : ∃ z : V, G.Adj y z
    · obtain ⟨z₀, hz₀⟩ := hex
      refine Or.inr (Set.ext fun z ↦ ⟨fun hz ↦ hz.ne', fun hz ↦ ?_⟩)
      exact (hund z₀ z hz₀.ne' (fun i ↦ i.elim0) hz (fun i ↦ i.elim0) (fun i ↦ i.elim0)).mp hz₀
    · push Not at hex
      exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr hex)
  · rcases h with hemp | huniv
    · have hle := (isVertexFunctionOfSet_neighborSet G y).vertexFunctionality_le
      rwa [hemp, Set.ncard_empty] at hle
    · have hcompl : (G.closedNeighborSet y)ᶜ = ∅ := by
        ext z
        simp only [Set.mem_compl_iff, mem_closedNeighborSet, Set.mem_empty_iff_false,
          iff_false, not_not]
        by_cases hzy : z = y
        · exact Or.inl hzy
        · have hz : z ∈ ({y}ᶜ : Set V) := hzy
          rw [← huniv, mem_neighborSet] at hz
          exact Or.inr hz
      have hle := (isVertexFunctionOfSet_compl_closedNeighborSet G y).vertexFunctionality_le
      rwa [hcompl, Set.ncard_empty] at hle

/-- On a finite vertex type, `functionality G = 0` iff every nonempty induced subgraph contains an
isolated or universal vertex. -/
theorem functionality_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    functionality G = 0 ↔ ∀ (s : Set V), s.Nonempty →
      ∃ y : s, (G.induce s).neighborSet y = ∅ ∨ (G.induce s).neighborSet y = {y}ᶜ := by
  rw [← Nat.le_zero, functionality_le_iff]
  refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ exists_congr fun y ↦ ?_
  rw [Nat.le_zero, vertexFunctionality_eq_zero_iff]

private lemma exists_isolated_or_universal_of_weightedThresholdGraph [Finite V]
    (w : V → ℝ) (t : ℝ) [Nonempty V] :
    ∃ y : V, (weightedThresholdGraph w t).neighborSet y = ∅ ∨
      (weightedThresholdGraph w t).neighborSet y = {y}ᶜ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨x, _, hx_min⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  obtain ⟨y, _, hy_max⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  by_cases hsum : t < w x + w y
  · refine ⟨y, Or.inr (Set.ext fun z ↦ ⟨fun (hz : (weightedThresholdGraph w t).Adj y z) ↦ hz.ne',
        fun hz ↦ ?_⟩)⟩
    have hxz : w x ≤ w z := hx_min z (Finset.mem_univ z)
    have hne : y ≠ z := fun heq ↦ hz heq.symm
    exact ⟨hne, lt_of_lt_of_le hsum (by linarith)⟩
  · refine ⟨x, Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_)⟩
    have hzy : w z ≤ w y := hy_max z (Finset.mem_univ z)
    exact hsum (lt_of_lt_of_le hz.2 (by linarith))

private lemma exists_weightedThreshold_of_forall_induce_isolated_or_universal :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W), Fintype.card W = n →
      (∀ (s : Set W), s.Nonempty →
        ∃ y : s, (H.induce s).neighborSet y = ∅ ∨ (H.induce s).neighborSet y = {y}ᶜ) →
      ∃ (w : W → ℝ) (t : ℝ), H = weightedThresholdGraph w t
  | 0, W, _, H, hcard, _ => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨fun _ ↦ 0, 0, Subsingleton.elim _ _⟩
  | n + 1, W, _, H, hcard, hprop => by
    classical
    have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀_sub, hv₀⟩ := hprop Set.univ Set.univ_nonempty
    let v₀ : W := v₀_sub.val
    have hv₀' : H.neighborSet v₀ = ∅ ∨ H.neighborSet v₀ = {v₀}ᶜ := by
      rcases hv₀ with hemp | huniv
      · left
        ext z
        simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        intro hadj
        have hadj' : (⟨z, Set.mem_univ z⟩ : Set.univ) ∈
            (H.induce (Set.univ : Set W)).neighborSet v₀_sub := hadj
        rw [hemp] at hadj'
        exact hadj'
      · right
        ext z
        simp only [mem_neighborSet, Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun hadj ↦ hadj.ne', fun hne ↦ ?_⟩
        have hne' : (⟨z, Set.mem_univ z⟩ : Set.univ) ≠ v₀_sub :=
          fun heq ↦ hne (congrArg Subtype.val heq)
        have hmem : (⟨z, Set.mem_univ z⟩ : Set.univ) ∈
            (H.induce (Set.univ : Set W)).neighborSet v₀_sub := by
          rw [huniv]
          exact hne'
        exact hmem
    let S : Set W := {w : W | w ≠ v₀}
    have hcardS : Fintype.card S = n := by
      have hpart := Fintype.card_subtype_compl (fun w : W ↦ w ≠ v₀)
      have hsingle : Fintype.card {w : W | ¬ w ≠ v₀} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨v₀, by simp⟩, fun ⟨w, hw⟩ ↦ Subtype.ext (not_ne_iff.mp hw)⟩
      have _hle := Fintype.card_subtype_le (fun w : W ↦ w ≠ v₀)
      change Fintype.card {w : W | ¬ w ≠ v₀} = Fintype.card W - Fintype.card S at hpart
      omega
    have hpropS : ∀ (t : Set S), t.Nonempty →
        ∃ y : t, ((H.induce S).induce t).neighborSet y = ∅ ∨
          ((H.induce S).induce t).neighborSet y = {y}ᶜ := by
      intro t ht
      obtain ⟨y, hy⟩ := hprop (Subtype.val '' t) (ht.image Subtype.val)
      let e : (H.induce S).induce t ≃g H.induce (Subtype.val '' t) :=
        { toEquiv := Equiv.Set.image Subtype.val t Subtype.val_injective
          map_rel_iff' := Iff.rfl }
      refine ⟨e.symm y, ?_⟩
      rcases hy with hemp | huniv
      · left
        ext z
        simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        intro hadj
        have hadj' : e z ∈ (H.induce (Subtype.val '' t)).neighborSet y := by
          rw [mem_neighborSet, ← e.apply_symm_apply y, e.map_adj_iff]
          exact hadj
        rw [hemp] at hadj'
        exact hadj'
      · right
        ext z
        simp only [mem_neighborSet, Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun hadj ↦ hadj.ne', fun hne ↦ ?_⟩
        have hne' : e z ≠ y := fun heq ↦ hne (e.injective (heq.trans (e.apply_symm_apply y).symm))
        have hadj' : e z ∈ (H.induce (Subtype.val '' t)).neighborSet y := by
          rw [huniv]
          exact hne'
        rw [mem_neighborSet, ← e.apply_symm_apply y, e.map_adj_iff] at hadj'
        exact hadj'
    obtain ⟨w', t, hw'⟩ := exists_weightedThreshold_of_forall_induce_isolated_or_universal
      n (H.induce S) hcardS hpropS
    let M : ℝ := ∑ u : S, |w' u|
    have hM_ge : ∀ u : S, |w' u| ≤ M := fun u ↦
      Finset.single_le_sum (fun x _ ↦ abs_nonneg (w' x)) (Finset.mem_univ u)
    let w : W → ℝ := fun u ↦ if hu : u = v₀ then
      (if H.neighborSet v₀ = ∅ then t - M - 1 else t + M + 1) else w' ⟨u, hu⟩
    refine ⟨w, t, ?_⟩
    ext u v
    rw [weightedThresholdGraph_adj]
    by_cases hu : u = v₀ <;> by_cases hv : v = v₀
    · subst hu; subst hv; exact iff_of_false (H.loopless.irrefl v₀) (fun h ↦ h.1 rfl)
    · subst hu
      have hvw : w v = w' ⟨v, hv⟩ := by simp [w, hv]
      have hle_v : -M ≤ w' ⟨v, hv⟩ ∧ w' ⟨v, hv⟩ ≤ M := abs_le.mp (hM_ge ⟨v, hv⟩)
      rcases hv₀' with hemp | huniv
      · have hnadj : ¬ H.Adj v₀ v := fun h ↦ Set.notMem_empty v (hemp ▸ h)
        have hwu : w v₀ = t - M - 1 := by simp [w, hemp]
        refine iff_of_false hnadj (fun ⟨_, _hlt⟩ ↦ ?_)
        linarith [hle_v.2]
      · have hadj : H.Adj v₀ v := by
          have hmem : v ∈ H.neighborSet v₀ := by rw [huniv]; exact fun h ↦ hv h
          exact hmem
        have hnotEmpty : H.neighborSet v₀ ≠ ∅ := fun h ↦ Set.notMem_empty v (h ▸ hadj)
        have hwu : w v₀ = t + M + 1 := by simp [w, hnotEmpty]
        refine iff_of_true hadj ⟨fun h ↦ hv h.symm, ?_⟩
        linarith [hle_v.1]
    · subst hv
      have huw : w u = w' ⟨u, hu⟩ := by simp [w, hu]
      have hle_u : -M ≤ w' ⟨u, hu⟩ ∧ w' ⟨u, hu⟩ ≤ M := abs_le.mp (hM_ge ⟨u, hu⟩)
      rcases hv₀' with hemp | huniv
      · have hnadj : ¬ H.Adj u v₀ := fun h ↦ Set.notMem_empty u (hemp ▸ h.symm)
        have hwv : w v₀ = t - M - 1 := by simp [w, hemp]
        refine iff_of_false hnadj (fun ⟨_, _hlt⟩ ↦ ?_)
        linarith [hle_u.2]
      · have hadj : H.Adj u v₀ := by
          have hmem : u ∈ H.neighborSet v₀ := by rw [huniv]; exact fun h ↦ hu h
          exact hmem.symm
        have hnotEmpty : H.neighborSet v₀ ≠ ∅ := fun h ↦ Set.notMem_empty u (h ▸ hadj.symm)
        have hwv : w v₀ = t + M + 1 := by simp [w, hnotEmpty]
        refine iff_of_true hadj ⟨hu, ?_⟩
        linarith [hle_u.1]
    · have heqS : H.Adj u v ↔ (H.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := Iff.rfl
      rw [heqS, hw', weightedThresholdGraph_adj]
      simp [w, hu, hv, Subtype.ext_iff]

/-- On a finite vertex type, `functionality G = 0` if and only if `G` is a threshold graph
(`G.IsThresholdGraph`). -/
theorem functionality_eq_zero_iff_isThresholdGraph [Finite V] {G : SimpleGraph V} :
    functionality G = 0 ↔ G.IsThresholdGraph := by
  classical
  rw [functionality_eq_zero_iff, isThresholdGraph_iff]
  refine ⟨fun h ↦ ?_, fun ⟨w, t, hw⟩ s hs ↦ ?_⟩
  · let _ : Fintype V := Fintype.ofFinite V
    exact exists_weightedThreshold_of_forall_induce_isolated_or_universal
      (Fintype.card V) G rfl h
  · have : Nonempty s := hs.to_subtype
    have hind : (G.induce s) = weightedThresholdGraph (w ∘ Subtype.val) t := by
      ext a b
      simp [hw, weightedThresholdGraph_adj, Subtype.ext_iff]
    rw [hind]
    exact exists_isolated_or_universal_of_weightedThresholdGraph (w ∘ Subtype.val) t

/-- The edgeless graph `⊥` has functionality `0`. -/
@[simp] theorem functionality_bot : functionality (⊥ : SimpleGraph V) = 0 := by
  rw [functionality_def]
  have heq : ({0} ∪ {m : ℕ | ∃ (s : Set V) (_ : s.Finite) (_ : s.Nonempty),
      ∀ y : s, m ≤ vertexFunctionality ((⊥ : SimpleGraph V).induce s) y}) = {0} := by
    ext m
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_iff_left_iff_imp]
    rintro ⟨s, hsf, ⟨v, hv⟩, hm⟩
    have : Finite s := hsf.to_subtype
    have h0 : vertexFunctionality ((⊥ : SimpleGraph V).induce s) ⟨v, hv⟩ = 0 :=
      vertexFunctionality_eq_zero_iff.mpr (Or.inl (by ext w; simp))
    exact Nat.eq_zero_of_le_zero (h0 ▸ hm ⟨v, hv⟩)
  rw [heq, csSup_singleton]

/-- The complete graph `⊤` has functionality `0`. -/
@[simp] theorem functionality_top : functionality (⊤ : SimpleGraph V) = 0 := by
  rw [← compl_bot, functionality_compl, functionality_bot]

/-- The edgeless graph `⊥` has symmetric difference parameter `0`. -/
@[simp] theorem symmDiffParam_bot : symmDiffParam (⊥ : SimpleGraph V) = 0 := by
  rw [symmDiffParam_def]
  have heq : ({0} ∪ {m : ℕ | ∃ (s : Set V) (_ : s.Finite) (_ : Nontrivial s),
      ∀ x y : s, x ≠ y → m ≤ vertexSymmDiff ((⊥ : SimpleGraph V).induce s) x y}) = {0} := by
    ext m
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_iff_left_iff_imp]
    rintro ⟨s, _, ⟨x, y, hxy⟩, hm⟩
    have hempty : distinguishingSet ((⊥ : SimpleGraph V).induce s) x y = ∅ := by ext z; simp
    have h0 : vertexSymmDiff ((⊥ : SimpleGraph V).induce s) x y = 0 := by
      rw [vertexSymmDiff_def, hempty, Set.ncard_empty]
    exact Nat.eq_zero_of_le_zero ((hm x y hxy).trans h0.le)
  rw [heq, csSup_singleton]

/-- The complete graph `⊤` has symmetric difference parameter `0`. -/
@[simp] theorem symmDiffParam_top : symmDiffParam (⊤ : SimpleGraph V) = 0 := by
  rw [← compl_bot, symmDiffParam_compl, symmDiffParam_bot]

end ThresholdAndZero

section ForestsAndCographs

variable {V : Type*}

/-- Every finite acyclic graph (forest) has functionality at most `1`. -/
theorem IsAcyclic.functionality_le_one [Finite V] {G : SimpleGraph V} (h : G.IsAcyclic) :
    functionality G ≤ 1 :=
  (functionality_le_degeneracy G).trans h.degeneracy_le_one

/-- The complement of every finite acyclic graph (forest) has functionality at most `1`. -/
theorem IsAcyclic.functionality_le_one_compl [Finite V] {G : SimpleGraph V} (h : G.IsAcyclic) :
    functionality Gᶜ ≤ 1 := by
  rw [functionality_compl]
  exact IsAcyclic.functionality_le_one h

private lemma exists_ne_areWeakTwins_sum {U₁ U₂ : Type*}
    {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (ih₁ : Nontrivial U₁ → ∃ x y : U₁, x ≠ y ∧ AreWeakTwins G₁ x y)
    (ih₂ : Nontrivial U₂ → ∃ x y : U₂, x ≠ y ∧ AreWeakTwins G₂ x y)
    (hnt : Nontrivial (U₁ ⊕ U₂)) :
    ∃ x y : U₁ ⊕ U₂, x ≠ y ∧ AreWeakTwins (G₁ ⊕g G₂) x y := by
  by_cases h₁ : Nontrivial U₁
  · obtain ⟨x, y, hxy, htw⟩ := ih₁ h₁
    refine ⟨.inl x, .inl y, Sum.inl_injective.ne hxy, areWeakTwins_iff_forall_ne.mpr ?_⟩
    rintro (z | z) hzx hzy
    · simpa using areWeakTwins_iff_forall_ne.mp htw z (Sum.inl_injective.ne_iff.mp hzx)
        (Sum.inl_injective.ne_iff.mp hzy)
    · simp
  · by_cases h₂ : Nontrivial U₂
    · obtain ⟨x, y, hxy, htw⟩ := ih₂ h₂
      refine ⟨.inr x, .inr y, Sum.inr_injective.ne hxy, areWeakTwins_iff_forall_ne.mpr ?_⟩
      rintro (z | z) hzx hzy
      · simp
      · simpa using areWeakTwins_iff_forall_ne.mp htw z (Sum.inr_injective.ne_iff.mp hzx)
          (Sum.inr_injective.ne_iff.mp hzy)
    · have hs₁ : Subsingleton U₁ := not_nontrivial_iff_subsingleton.mp h₁
      have hs₂ : Subsingleton U₂ := not_nontrivial_iff_subsingleton.mp h₂
      obtain ⟨a, b, hab⟩ := hnt
      rcases a with u₁ | u₂ <;> rcases b with v₁ | v₂
      · exact absurd (congrArg Sum.inl (Subsingleton.elim u₁ v₁)) hab
      · refine ⟨.inl u₁, .inr v₂, Sum.inl_ne_inr, areWeakTwins_iff_forall_ne.mpr ?_⟩
        rintro (z | z) hzx hzy
        exacts [absurd (congrArg Sum.inl (Subsingleton.elim z u₁)) hzx,
          absurd (congrArg Sum.inr (Subsingleton.elim z v₂)) hzy]
      · refine ⟨.inl v₁, .inr u₂, Sum.inl_ne_inr, areWeakTwins_iff_forall_ne.mpr ?_⟩
        rintro (z | z) hzx hzy
        exacts [absurd (congrArg Sum.inl (Subsingleton.elim z v₁)) hzx,
          absurd (congrArg Sum.inr (Subsingleton.elim z u₂)) hzy]
      · exact absurd (congrArg Sum.inr (Subsingleton.elim u₂ v₂)) hab

private lemma IsCotree.exists_ne_areWeakTwins {U : Type*} {G : SimpleGraph U} (h : G.IsCotree) :
    Nontrivial U → ∃ x y : U, x ≠ y ∧ AreWeakTwins G x y := by
  induction h with
  | of_subsingleton _ => intro hnt; exact absurd hnt (not_nontrivial _)
  | sum _ _ ihG ihH => exact exists_ne_areWeakTwins_sum ihG ihH
  | @join U₁ U₂ G₁ G₂ _ _ ihG ihH =>
    intro hnt
    obtain ⟨x, y, hxy, htw⟩ := exists_ne_areWeakTwins_sum
      (fun h₁ ↦ let ⟨x, y, hxy, htw⟩ := ihG h₁; ⟨x, y, hxy, areWeakTwins_compl_iff.mpr htw⟩)
      (fun h₂ ↦ let ⟨x, y, hxy, htw⟩ := ihH h₂; ⟨x, y, hxy, areWeakTwins_compl_iff.mpr htw⟩) hnt
    rw [← compl_join_eq_sum_compl, areWeakTwins_compl_iff] at htw
    exact ⟨x, y, hxy, htw⟩
  | of_iso e _ ih =>
    intro hnt
    obtain ⟨x, y, hxy, htw⟩ := ih e.toEquiv.nontrivial
    exact ⟨e x, e y, e.injective.ne hxy, (Iso.areWeakTwins_iff e).mpr htw⟩

/-- Every finite cograph (`P₄`-free graph) has symmetric difference parameter `0`. -/
theorem IsCograph.symmDiffParam_eq_zero [Finite V] {G : SimpleGraph V} (h : G.IsCograph) :
    symmDiffParam G = 0 := by
  refine Nat.eq_zero_of_le_zero (symmDiffParam_le_iff.mpr fun s hnt ↦ ?_)
  obtain ⟨x, y, hxy, htw⟩ := IsCotree.exists_ne_areWeakTwins (h.induce s).isCotree hnt
  exact ⟨x, y, hxy, (vertexSymmDiff_eq_zero_iff_areWeakTwins.mpr htw).le⟩

/-- Every finite cograph (`P₄`-free graph) has functionality at most `1`. -/
theorem IsCograph.functionality_le_one [Finite V] {G : SimpleGraph V} (h : G.IsCograph) :
    functionality G ≤ 1 := by
  calc functionality G
      ≤ symmDiffParam G + 1 := functionality_le_symmDiffParam_add_one G
    _ = 1 := by rw [IsCograph.symmDiffParam_eq_zero h, zero_add]

end ForestsAndCographs

section AntiTwinsAndPendantTwin

/-- Two vertices `x` and `y` in `G` are **anti-twins** if their neighborhoods outside `{x, y}`
complement each other: every `z ∉ {x, y}` is adjacent to `x` iff it is not adjacent to `y`. -/
@[expose] def AreAntiTwins {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ z : V, z ≠ x → z ≠ y → (G.Adj x z ↔ ¬ G.Adj y z)

lemma areAntiTwins_def {V : Type*} (G : SimpleGraph V) (x y : V) :
    AreAntiTwins G x y ↔ ∀ z : V, z ≠ x → z ≠ y → (G.Adj x z ↔ ¬ G.Adj y z) := Iff.rfl

@[grind =] lemma areAntiTwins_iff {V : Type*} {G : SimpleGraph V} {x y : V} :
    AreAntiTwins G x y ↔ ∀ z : V, z ≠ x → z ≠ y → (G.Adj x z ↔ ¬ G.Adj y z) := Iff.rfl

/-- `PaperLib.SimpleGraph.AreAntiTwins` is symmetric. -/
theorem AreAntiTwins.symm {V : Type*} {G : SimpleGraph V} {x y : V} (h : AreAntiTwins G x y) :
    AreAntiTwins G y x := fun z hzy hzx ↦ iff_not_comm.mp (h z hzx hzy)

/-- The **non-distinguishing set** of `(x, y)` in `G`: all vertices `z ∉ {x, y}` adjacent either
to both `x` and `y` or to neither. -/
@[expose] def nonDistinguishingSet {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  {z : V | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ G.Adj y z)}

lemma nonDistinguishingSet_def {V : Type*} (G : SimpleGraph V) (x y : V) :
    nonDistinguishingSet G x y = {z : V | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ G.Adj y z)} := rfl

@[simp, grind =] lemma mem_nonDistinguishingSet {V : Type*} {G : SimpleGraph V} {x y z : V} :
    z ∈ nonDistinguishingSet G x y ↔ z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ G.Adj y z) := Iff.rfl

/-- `PaperLib.SimpleGraph.nonDistinguishingSet` is symmetric in `x` and `y`. -/
theorem nonDistinguishingSet_comm {V : Type*} (G : SimpleGraph V) (x y : V) :
    nonDistinguishingSet G x y = nonDistinguishingSet G y x :=
  Set.ext fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩

/-- `nonDistinguishingSet G x y = ∅` if and only if `x` and `y` are anti-twins in `G`. -/
theorem nonDistinguishingSet_eq_empty_iff_areAntiTwins {V : Type*} {G : SimpleGraph V} {x y : V} :
    nonDistinguishingSet G x y = ∅ ↔ AreAntiTwins G x y := by
  rw [Set.eq_empty_iff_forall_notMem, areAntiTwins_iff]
  refine forall_congr' fun z ↦ ?_
  simp only [mem_nonDistinguishingSet]
  tauto

/-- Every vertex `x ≠ y` in a finite graph is a function of `{y} ∪ nonDistinguishingSet G x y`, so
`vertexFunctionality G x ≤ (nonDistinguishingSet G x y).ncard + 1`. -/
theorem vertexFunctionality_le_ncard_nonDistinguishingSet_add_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    vertexFunctionality G x ≤ (nonDistinguishingSet G x y).ncard + 1 := by
  have hfun : IsVertexFunctionOfSet G x (insert y (nonDistinguishingSet G x y)) := by
    refine ⟨fun hx ↦ hx.elim hxy fun hxn ↦ hxn.1 rfl, fun z₁ z₂ hz₁x hz₁s hz₂x hz₂s hs ↦ ?_⟩
    have hmem : ∀ z, z ≠ x → z ∉ insert y (nonDistinguishingSet G x y) →
        (G.Adj x z ↔ ¬ G.Adj y z) := fun z hzx hzs ↦ by
      have hzy : z ≠ y := fun h ↦ hzs (h ▸ Set.mem_insert _ _)
      have hzn : z ∉ nonDistinguishingSet G x y := fun h ↦ hzs (Set.mem_insert_of_mem y h)
      rw [mem_nonDistinguishingSet] at hzn
      tauto
    have hy : G.Adj y z₁ ↔ G.Adj y z₂ := by rw [adj_comm, hs y (Set.mem_insert y _), adj_comm]
    rw [hmem z₁ hz₁x hz₁s, hmem z₂ hz₂x hz₂s, hy]
  calc vertexFunctionality G x
      ≤ (insert y (nonDistinguishingSet G x y)).ncard := hfun.vertexFunctionality_le
    _ = (nonDistinguishingSet G x y).ncard + 1 :=
        Set.ncard_insert_of_notMem fun h ↦ h.2.1 rfl

/-- Distinct anti-twins in a finite graph have vertex functionality at most `1`. -/
theorem AreAntiTwins.vertexFunctionality_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) (h : AreAntiTwins G x y) : vertexFunctionality G x ≤ 1 := by
  have hle := vertexFunctionality_le_ncard_nonDistinguishingSet_add_one (G := G) hxy
  rwa [nonDistinguishingSet_eq_empty_iff_areAntiTwins.mpr h, Set.ncard_empty, zero_add] at hle

/-- Class of finite simple graphs generated from subsingleton graphs (and closed under graph
isomorphism) by successively adding a vertex `v` of degree at most `1` (isolated or pendant) or a
twin `v` of an existing vertex `u ≠ v`. -/
inductive IsPendantTwinConstructible.{u} : ∀ {V : Type u}, SimpleGraph V → Prop
  | of_subsingleton {V : Type u} [Subsingleton V] (G : SimpleGraph V) :
      IsPendantTwinConstructible G
  | of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsPendantTwinConstructible G → IsPendantTwinConstructible H
  | add_pendant {V : Type u} [Finite V] {G : SimpleGraph V} (v : V)
      (hsub : (G.neighborSet v).Subsingleton) :
      IsPendantTwinConstructible (G.induce {w : V | w ≠ v}) → IsPendantTwinConstructible G
  | add_twin {V : Type u} [Finite V] {G : SimpleGraph V} (u v : V) (huv : u ≠ v)
      (htw : AreWeakTwins G u v) :
      IsPendantTwinConstructible (G.induce {w : V | w ≠ v}) → IsPendantTwinConstructible G

private lemma functionality_le_one_induce_of_step {V : Type*} [Finite V] {G : SimpleGraph V}
    (v : V) (hH : functionality (G.induce {w : V | w ≠ v}) ≤ 1)
    (hstep : ∀ s : Set V, s.Nonempty → v ∈ s → Nontrivial s →
      ∃ y : s, vertexFunctionality (G.induce s) y ≤ 1) :
    functionality G ≤ 1 := by
  refine functionality_le_iff.mpr fun s hs ↦ ?_
  by_cases hvs : v ∈ s
  · by_cases hnt : Nontrivial s
    · exact hstep s hs hvs hnt
    · obtain ⟨y, hy⟩ := hs
      have : Subsingleton s := not_nontrivial_iff_subsingleton.mp hnt
      have h0 : vertexFunctionality (G.induce s) ⟨y, hy⟩ = 0 :=
        vertexFunctionality_eq_zero_iff.mpr (Or.inl (by ext w; simp [Subsingleton.elim w ⟨y, hy⟩]))
      exact ⟨⟨y, hy⟩, h0.le.trans zero_le_one⟩
  · let f : G.induce s ↪g G.induce {w : V | w ≠ v} :=
      { toFun := fun x ↦ ⟨x.val, fun heq ↦ hvs (heq ▸ x.property)⟩
        inj' := fun x₁ x₂ h ↦ Subtype.ext (congrArg (fun z : {w : V | w ≠ v} ↦ z.val) h)
        map_rel_iff' := Iff.rfl }
    have hfun : functionality (G.induce s) ≤ 1 := (Embedding.functionality_le f).trans hH
    let _ : Nonempty s := hs.to_subtype
    obtain ⟨y, hy⟩ := (functionality_le_iff.mp hfun) Set.univ Set.univ_nonempty
    let eUniv : (G.induce s).induce (Set.univ : Set s) ≃g G.induce s :=
      { toEquiv := Equiv.Set.univ s, map_rel_iff' := Iff.rfl }
    exact ⟨eUniv y, (Iso.vertexFunctionality_eq eUniv y).symm ▸ hy⟩

/-- Every graph constructed from subsingletons by repeatedly adding vertices of degree at most `1`
or twin vertices has functionality at most `1`. -/
theorem IsPendantTwinConstructible.functionality_le_one.{u} {V : Type u}
    {G : SimpleGraph V} (h : IsPendantTwinConstructible G) : functionality G ≤ 1 := by
  induction h with
  | of_subsingleton G => simp [functionality_of_subsingleton]
  | of_iso e _ ih => rw [← Iso.functionality_eq e]; exact ih
  | @add_pendant V _ G v hsub _hH ih =>
    refine functionality_le_one_induce_of_step v ih fun s _ hvs _ ↦ ?_
    refine ⟨⟨v, hvs⟩, ?_⟩
    have hsub_s : ((G.induce s).neighborSet ⟨v, hvs⟩).Subsingleton := by
      intro a ha b hb
      exact Subtype.ext (hsub ha hb)
    exact (isVertexFunctionOfSet_neighborSet (G.induce s)
      ⟨v, hvs⟩).vertexFunctionality_le.trans (Set.ncard_le_one_iff_subsingleton.mpr hsub_s)
  | @add_twin V _ G u v huv htw hH ih =>
    refine functionality_le_one_induce_of_step v ih fun s _ hvs _ ↦ ?_
    classical
    by_cases hus : u ∈ s
    · refine ⟨⟨v, hvs⟩, AreWeakTwins.vertexFunctionality_le_one
        (show (⟨v, hvs⟩ : s) ≠ ⟨u, hus⟩ from fun h ↦ huv (congrArg Subtype.val h).symm) ?_⟩
      rw [areWeakTwins_iff_forall_ne]
      intro z hzv hzu
      exact areWeakTwins_iff_forall_ne.mp htw.symm z.val
        (fun h ↦ hzv (Subtype.ext h)) (fun h ↦ hzu (Subtype.ext h))
    · let S' : Set {w : V | w ≠ v} := Subtype.val ⁻¹' ((s \ {v}) ∪ {u})
      have hS'_ne : S'.Nonempty := ⟨⟨u, huv⟩, Or.inr rfl⟩
      obtain ⟨y', hy'⟩ := (functionality_le_iff.mp (ih.trans le_rfl)) S' hS'_ne
      let φFun : s → S' := fun z ↦
        if hz : z.val = v then ⟨⟨u, huv⟩, Or.inr rfl⟩
        else ⟨⟨z.val, hz⟩, Or.inl ⟨z.property, hz⟩⟩
      let ψFun : S' → s := fun z ↦
        if hz : z.val.val = u then ⟨v, hvs⟩
        else ⟨z.val.val, by
          rcases z.property with ⟨hzs, _⟩ | hzu
          · exact hzs
          · exact absurd hzu hz⟩
      let φ : G.induce s ≃g (G.induce {w : V | w ≠ v}).induce S' :=
        { toFun := φFun
          invFun := ψFun
          left_inv := fun ⟨z, hz⟩ ↦ by
            dsimp only [φFun, ψFun]
            by_cases hzv : z = v
            · simp [hzv]
            · have hzu : z ≠ u := fun h ↦ hus (h ▸ hz)
              simp [hzv, hzu]
          right_inv := fun ⟨⟨z, hzv⟩, hz⟩ ↦ by
            dsimp only [φFun, ψFun]
            by_cases hzu : z = u
            · subst hzu; simp
            · have hzv' : z ≠ v := hzv
              simp [hzu, hzv']
          map_rel_iff' := by
            intro ⟨a, ha⟩ ⟨b, hb⟩
            dsimp only [φFun]
            by_cases hav : a = v <;> by_cases hbv : b = v
            · simp [hav, hbv]
            · have hbu : b ≠ u := fun h ↦ hus (h ▸ hb)
              have htw_ab := areWeakTwins_iff_forall_ne.mp htw b hbu hbv
              subst hav
              simpa [hbv, adj_comm] using htw_ab
            · have hau : a ≠ u := fun h ↦ hus (h ▸ ha)
              have htw_ab := areWeakTwins_iff_forall_ne.mp htw a hau hav
              subst hbv
              simpa [hav, adj_comm] using htw_ab
            · simp [hav, hbv] }
      have hy'_eq : vertexFunctionality ((G.induce {w : V | w ≠ v}).induce S') (φ (φ.symm y')) =
          vertexFunctionality ((G.induce {w : V | w ≠ v}).induce S') y' :=
        congrArg _ (φ.apply_symm_apply y')
      exact ⟨φ.symm y',
        (Iso.vertexFunctionality_eq φ (φ.symm y')).symm.trans_le (hy'_eq.trans_le hy')⟩

end AntiTwinsAndPendantTwin

section ConcreteWitnesses

/-- Concrete witness on `Fin 4`: `cycleGraph 4` has symmetric difference parameter `0`. -/
theorem symmDiffParam_cycleGraph_four : symmDiffParam (cycleGraph 4) = 0 :=
  IsCograph.symmDiffParam_eq_zero isCograph_cycleGraph_four

/-- Concrete witness on `Fin 4`: `cycleGraph 4` has functionality `1`. -/
theorem functionality_cycleGraph_four : functionality (cycleGraph 4) = 1 := by
  refine le_antisymm (IsCograph.functionality_le_one isCograph_cycleGraph_four) ?_
  obtain ⟨y, hy⟩ := exists_vertexFunctionality_le_functionality (cycleGraph 4)
  have hne0 : vertexFunctionality (cycleGraph 4) y ≠ 0 := fun h0 ↦ by
    rcases vertexFunctionality_eq_zero_iff.mp h0 with hemp | huniv
    · have hadj : y + 1 ∈ (cycleGraph 4).neighborSet y := by fin_cases y <;> decide
      exact Set.notMem_empty (y + 1) (hemp ▸ hadj)
    · have hnadj : y + 2 ∉ (cycleGraph 4).neighborSet y := by fin_cases y <;> decide
      have hne : y + 2 ∈ ({y}ᶜ : Set (Fin 4)) := by fin_cases y <;> decide
      exact hnadj (huniv ▸ hne)
  omega

private lemma not_cycleGraph_five_undistinguished (y u : Fin 5) (huy : u ≠ y) :
    ¬ ∀ z₁ z₂ : Fin 5, z₁ ≠ y → z₁ ≠ u → z₂ ≠ y → z₂ ≠ u →
      ((cycleGraph 5).Adj z₁ u ↔ (cycleGraph 5).Adj z₂ u) →
      ((cycleGraph 5).Adj y z₁ ↔ (cycleGraph 5).Adj y z₂) := by
  intro hall
  have h := hall (if u = y + 1 ∨ u = y + 3 then y + 4 else y + 1)
    (if u = y + 1 ∨ u = y + 2 then y + 3 else y + 2)
  clear hall
  fin_cases y <;> fin_cases u <;> revert huy h <;> decide

/-- Concrete witness on `Fin 5`: `cycleGraph 5` has functionality `2`. -/
theorem functionality_cycleGraph_five : functionality (cycleGraph 5) = 2 := by
  apply le_antisymm
  · have hreg : (cycleGraph 5).IsRegularOfDegree 2 :=
      fun v ↦ cycleGraph_degree_three_le (n := 2) (v := v)
    exact (functionality_le_degeneracy (cycleGraph 5)).trans
      (((cycleGraph 5).degeneracy_le_maxDegree).trans hreg.maxDegree_eq.le)
  · obtain ⟨y, hy⟩ := exists_vertexFunctionality_le_functionality (cycleGraph 5)
    by_contra hlt
    have hle1 : vertexFunctionality (cycleGraph 5) y ≤ 1 := by omega
    obtain ⟨x, hx⟩ := exists_isVertexFunctionOf_of_vertexFunctionality_le hle1
    obtain ⟨hx_ne, hund⟩ := isVertexFunctionOf_iff_forall_undistinguished.mp hx
    exact not_cycleGraph_five_undistinguished y (x 0) (hx_ne 0) fun z₁ z₂ hz₁y hz₁u hz₂y hz₂u h ↦
      hund z₁ z₂ hz₁y (Fin.forall_fin_one.mpr hz₁u) hz₂y (Fin.forall_fin_one.mpr hz₂u)
        (Fin.forall_fin_one.mpr h)

/-- Concrete witness on `Fin 5`: `cycleGraph 5` has symmetric difference parameter `2`. -/
theorem symmDiffParam_cycleGraph_five : symmDiffParam (cycleGraph 5) = 2 := by
  apply le_antisymm
  · refine symmDiffParam_le_iff.mpr fun s ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩ ↦ ?_
    classical
    by_cases hcard : Nat.card s ≤ 4
    · have hsub : distinguishingSet ((cycleGraph 5).induce s) ⟨u, hu⟩ ⟨v, hv⟩ ⊆
          ({⟨u, hu⟩, ⟨v, hv⟩}ᶜ : Set s) := fun z hz hmem ↦ by
        rcases hmem with rfl | rfl
        · exact hz.1 rfl
        · exact hz.2.1 rfl
      have hnc : (distinguishingSet ((cycleGraph 5).induce s) ⟨u, hu⟩ ⟨v, hv⟩).ncard ≤ 2 := by
        let _ : Fintype s := Fintype.ofFinite s
        have hfin := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hcomp : ({⟨u, hu⟩, ⟨v, hv⟩}ᶜ : Set s).ncard = Fintype.card s - 2 := by
          rw [Set.compl_eq_univ_sdiff, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ,
            Nat.card_eq_fintype_card, Set.ncard_pair huv]
        rw [Nat.card_eq_fintype_card] at hcard
        omega
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, hnc⟩
    · have hs5 : s = Set.univ := by
        let _ : Fintype s := Fintype.ofFinite s
        have _h5 : Fintype.card s = 5 := by
          have hle5 : Fintype.card s ≤ 5 := by
            simpa using Fintype.card_subtype_le (α := Fin 5) (· ∈ s)
          rw [Nat.card_eq_fintype_card] at hcard
          omega
        ext z
        simp only [Set.mem_univ, iff_true]
        by_contra hnz
        have hsub : s ⊆ ({z}ᶜ : Set (Fin 5)) := fun w hw heq ↦ hnz (heq ▸ hw)
        have hle4 : Nat.card s ≤ 4 := by
          have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
          have hc : ({z}ᶜ : Set (Fin 5)).ncard = 4 := by
            rw [Set.compl_eq_univ_sdiff, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ,
              Nat.card_fin, Set.ncard_singleton]
          rw [hc, Set.ncard_def] at hnc
          exact hnc
        omega
      subst hs5
      refine ⟨⟨0, Set.mem_univ _⟩, ⟨1, Set.mem_univ _⟩, by simp [Subtype.ext_iff], ?_⟩
      have hcard_univ :
          distinguishingSet ((cycleGraph 5).induce Set.univ)
              ⟨0, Set.mem_univ _⟩ ⟨1, Set.mem_univ _⟩ =
            {⟨2, Set.mem_univ _⟩, ⟨4, Set.mem_univ _⟩} := by
        ext ⟨w, hw⟩
        simp only [mem_distinguishingSet, induce_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
          Subtype.mk.injEq, ne_eq]
        clear hw
        fin_cases w <;> decide
      have h24 : (⟨2, Set.mem_univ _⟩ : (Set.univ : Set (Fin 5))) ≠ ⟨4, Set.mem_univ _⟩ := by
        simp [Subtype.ext_iff]
      rw [vertexSymmDiff_def, hcard_univ, Set.ncard_pair h24]
  · refine le_symmDiffParam_of_forall_ne fun x y hxy ↦ ?_
    have hcard : 2 ≤ (Finset.univ.filter fun z : Fin 5 ↦
        z ≠ x ∧ z ≠ y ∧ ((cycleGraph 5).Adj x z ↔ ¬ (cycleGraph 5).Adj y z)).card := by
      fin_cases x <;> fin_cases y <;> revert hxy <;> decide
    have hset : distinguishingSet (cycleGraph 5) x y =
        (Finset.univ.filter fun z : Fin 5 ↦
          z ≠ x ∧ z ≠ y ∧ ((cycleGraph 5).Adj x z ↔ ¬ (cycleGraph 5).Adj y z) : Set (Fin 5)) := by
      ext z; simp [mem_distinguishingSet]
    rw [vertexSymmDiff_def, hset, Set.ncard_coe_finset]
    exact hcard

/-- Concrete separation on `Fin 4`: `pathGraph 4` has symmetric difference parameter `1`. -/
theorem symmDiffParam_pathGraph_four : symmDiffParam (pathGraph 4) = 1 := by
  apply le_antisymm
  · refine symmDiffParam_le_iff.mpr fun s ⟨a, b, hab⟩ ↦ ?_
    classical
    by_cases hcard : Nat.card s ≤ 3
    · have hsub : distinguishingSet ((pathGraph 4).induce s) a b ⊆ ({a, b}ᶜ : Set s) := by
        intro z hz hmem
        rcases hmem with rfl | rfl <;> simp_all [mem_distinguishingSet]
      have hnc : (distinguishingSet ((pathGraph 4).induce s) a b).ncard ≤ 1 := by
        let _ : Fintype s := Fintype.ofFinite s
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hcomp : ({a, b}ᶜ : Set s).ncard = Fintype.card s - 2 := by
          rw [Set.compl_eq_univ_sdiff, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ,
            Nat.card_eq_fintype_card, Set.ncard_pair hab]
        rw [Nat.card_eq_fintype_card] at hcard
        omega
      exact ⟨a, b, hab, hnc⟩
    · have hs4 : s = Set.univ := by
        let _ : Fintype s := Fintype.ofFinite s
        have _h4 : Fintype.card s = 4 := by
          have hle4 : Fintype.card s ≤ 4 := by
            simpa using Fintype.card_subtype_le (α := Fin 4) (· ∈ s)
          rw [Nat.card_eq_fintype_card] at hcard
          omega
        ext z
        simp only [Set.mem_univ, iff_true]
        by_contra hnz
        have hsub : s ⊆ ({z}ᶜ : Set (Fin 4)) := fun w hw heq ↦ hnz (heq ▸ hw)
        have hle3 : Nat.card s ≤ 3 := by
          have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
          have hc : ({z}ᶜ : Set (Fin 4)).ncard = 3 := by
            rw [Set.compl_eq_univ_sdiff, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ,
              Nat.card_fin, Set.ncard_singleton]
          rw [hc, Set.ncard_def] at hnc
          exact hnc
        omega
      subst hs4
      refine ⟨⟨0, Set.mem_univ _⟩, ⟨1, Set.mem_univ _⟩, by simp [Subtype.ext_iff], ?_⟩
      have hset : distinguishingSet ((pathGraph 4).induce Set.univ)
          ⟨0, Set.mem_univ _⟩ ⟨1, Set.mem_univ _⟩ = {⟨2, Set.mem_univ _⟩} := by
        ext ⟨w, hw⟩
        simp only [mem_distinguishingSet, induce_adj, Set.mem_singleton_iff, Subtype.mk.injEq,
          ne_eq]
        clear hw
        fin_cases w <;> decide
      rw [vertexSymmDiff_def, hset, Set.ncard_singleton]
  · refine le_symmDiffParam_of_forall_ne fun x y hxy ↦ ?_
    have hcard : 1 ≤ (Finset.univ.filter fun z : Fin 4 ↦
        z ≠ x ∧ z ≠ y ∧ ((pathGraph 4).Adj x z ↔ ¬ (pathGraph 4).Adj y z)).card := by
      fin_cases x <;> fin_cases y <;> revert hxy <;> decide
    have hset : distinguishingSet (pathGraph 4) x y =
        (Finset.univ.filter fun z : Fin 4 ↦
          z ≠ x ∧ z ≠ y ∧ ((pathGraph 4).Adj x z ↔ ¬ (pathGraph 4).Adj y z) : Set (Fin 4)) := by
      ext z; simp [mem_distinguishingSet]
    rw [vertexSymmDiff_def, hset, Set.ncard_coe_finset]
    exact hcard

/-- Concrete separation on `Fin 4`: `pathGraph 4` has functionality `1`. -/
theorem functionality_pathGraph_four : functionality (pathGraph 4) = 1 := by
  refine le_antisymm ?_ ?_
  · have hle : functionality (pathGraph 4) ≤ 1 := by
      refine functionality_le_iff.mpr fun s hs ↦ ?_
      classical
      let S : Finset (Fin 4) := s.toFinite.toFinset
      have hSne : S.Nonempty := (Set.Finite.toFinset_nonempty s.toFinite).mpr hs
      let m : Fin 4 := S.min' hSne
      have hm_s : m ∈ s := (Set.Finite.mem_toFinset _).mp (Finset.min'_mem S hSne)
      have hsub : Set.Subsingleton (((pathGraph 4).induce s).neighborSet ⟨m, hm_s⟩) := by
        intro ⟨w₁, hw₁s⟩ hadj₁ ⟨w₂, hw₂s⟩ hadj₂
        have hw₁_ge : (m : ℕ) ≤ (w₁ : ℕ) :=
          Finset.min'_le S w₁ ((Set.Finite.mem_toFinset _).mpr hw₁s)
        have hw₂_ge : (m : ℕ) ≤ (w₂ : ℕ) :=
          Finset.min'_le S w₂ ((Set.Finite.mem_toFinset _).mpr hw₂s)
        change (pathGraph 4).Adj m w₁ at hadj₁
        change (pathGraph 4).Adj m w₂ at hadj₂
        have h₁ : (m : ℕ) + 1 = (w₁ : ℕ) ∨ (w₁ : ℕ) + 1 = (m : ℕ) := pathGraph_adj.mp hadj₁
        have h₂ : (m : ℕ) + 1 = (w₂ : ℕ) ∨ (w₂ : ℕ) + 1 = (m : ℕ) := pathGraph_adj.mp hadj₂
        exact Subtype.ext (Fin.ext (by dsimp only; omega))
      exact ⟨⟨m, hm_s⟩, (isVertexFunctionOfSet_neighborSet ((pathGraph 4).induce s)
        ⟨m, hm_s⟩).vertexFunctionality_le.trans (Set.ncard_le_one_iff_subsingleton.mpr hsub)⟩
    exact hle
  · obtain ⟨y, hy⟩ := exists_vertexFunctionality_le_functionality (pathGraph 4)
    have hne0 : vertexFunctionality (pathGraph 4) y ≠ 0 := fun h0 ↦ by
      rcases vertexFunctionality_eq_zero_iff.mp h0 with hemp | huniv
      · have hex : ∃ z : Fin 4, z ∈ (pathGraph 4).neighborSet y := by
          fin_cases y
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨1, by decide⟩
          · exact ⟨2, by decide⟩
        rcases hex with ⟨z, hz⟩
        exact Set.notMem_empty z (hemp ▸ hz)
      · have hex : ∃ z : Fin 4, z ≠ y ∧ z ∉ (pathGraph 4).neighborSet y := by
          fin_cases y
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨3, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
        rcases hex with ⟨z, hzy, hzn⟩
        have hmem : z ∈ ({y}ᶜ : Set (Fin 4)) := hzy
        exact hzn (huniv ▸ hmem)
    omega

end ConcreteWitnesses

end PaperLib.SimpleGraph
