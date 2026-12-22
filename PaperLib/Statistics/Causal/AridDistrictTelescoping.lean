module

public import PaperLib.Statistics.Causal.NestedMarkov

import PaperLib.Statistics.Causal.AridClosureReachability

/-!
# Arid-Projection Laminarity and Multiset District Telescoping

Laminarity of `G.closure` across induced districts of `G.aridProjection`, additive splitting of
`G.inducedDistricts` across isolated bidirected-connected blocks, and the multiset district
telescoping identity linking `G.inducedDistricts M` to `G.inducedDistricts (M \ R)` in finite
ADMGs (`ProbabilityTheory.MixedGraph.IsADMG`) on `V : Type*`, under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.laminar_closure_of_mem_inducedDistricts_arid`
- `PaperLib.ProbabilityTheory.MixedGraph.inducedDistricts_sdiff_eq_add_sum_of_isolated_bidirected`
- `PaperLib.ProbabilityTheory.MixedGraph.inducedDistricts_eq_add_of_isolated_bidirected`
- `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.multiset_inducedDistricts_telescoping`
- `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.multiset_inducedDistricts_univ_aridProjection`
- `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.multiset_inducedDistricts_sink_aridProjection`

## References

* T. S. Richardson, R. J. Evans, J. M. Robins, and I. Shpitser, "Nested Markov Properties for
  Acyclic Directed Mixed Graphs", *The Annals of Statistics*, vol. 51, no. 1, pp. 334–361, 2023,
  doi:10.1214/22-AOS2253.
* I. Shpitser, R. J. Evans, and T. S. Richardson, "Acyclic Linear SEMs Obey the Nested Markov
  Property", *Proceedings of the 34th Conference on Uncertainty in Artificial Intelligence*
  (UAI 2018), AUAI Press, pp. 735–745, 2018.
* Robin J. Evans, *Dependency in DAG models with Hidden Variables*, arXiv:2106.07523 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set
open _root_.ProbabilityTheory _root_.ProbabilityTheory.MixedGraph
open PaperLib.ProbabilityTheory.MixedGraph
open scoped BigOperators

namespace PaperLib.ProbabilityTheory.MixedGraph

section MultisetHelpers

private lemma finset_val_union_of_disjoint {α : Type*} [DecidableEq α] (s t : Finset α)
    (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← Finset.disjUnion_eq_union s t h, Finset.disjUnion_val]

private lemma finset_val_biUnion_of_pairwiseDisjoint {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → Finset β) (h : (s : Set α).PairwiseDisjoint g) :
    (s.biUnion g).val = ∑ a ∈ s, (g a).val := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hdisj : Disjoint (g a) (s.biUnion g) := Finset.disjoint_left.mpr fun x hxa hxs ↦ by
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxs
      exact Finset.disjoint_left.mp (h (Finset.mem_coe.mpr (Finset.mem_cons_self a s))
        (Finset.mem_coe.mpr (Finset.mem_cons_of_mem hb)) (fun e ↦ ha (e ▸ hb))) hxa hxb
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert ha,
      finset_val_union_of_disjoint _ _ hdisj, ih (h.subset (by simp))]

private lemma sum_singleton_val {α : Type*} (s : Finset α) :
    ∑ a ∈ s, ({a} : Finset α).val = s.val := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.cons_val, Finset.singleton_val, ih, Multiset.singleton_add]

private lemma multiset_telescoping_alg {α : Type*} (A B S₁ S₂ T R₁ R₂ : Multiset α)
    (hB : B = A + T) (hIH : S₂ + R₂ = T + R₁) : (A + S₁) + (S₂ + R₂) = B + (S₁ + R₁) := by
  rw [hB, hIH]; simp only [add_left_comm, add_comm]

end MultisetHelpers

variable {V : Type*}

section PrivateHelpers

private lemma induce_bidir_adj {G : MixedGraph V} {S : Set V} {x y : S} :
    (G.induce S).bidir.Adj x y ↔ G.bidir.Adj x.val y.val := by rw [bidir_induce]; rfl

private lemma isBidirectedConnected_induce_mem {G : MixedGraph V} {S : Set V}
    (hS : G.IsBidirectedConnected S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (G.induce S).bidir.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [isBidirectedConnected_iff, ← bidir_induce] at hS; exact hS.2 hu hv

private lemma induce_bidir_reachable_mono {G : MixedGraph V} {C₁ C₂ : Set V} (h : C₁ ⊆ C₂)
    {x y : C₁} (hr : (G.induce C₁).bidir.Reachable x y) :
    (G.induce C₂).bidir.Reachable ⟨x.val, h x.property⟩ ⟨y.val, h y.property⟩ :=
  SimpleGraph.Reachable.map (⟨Set.inclusion h, fun hadj ↦ by
    have h' := induce_bidir_adj.mp hadj; exact induce_bidir_adj.mpr h'⟩ :
      (G.induce C₁).bidir →g (G.induce C₂).bidir) hr

private lemma vertexClosure_subset_closure {G : MixedGraph V} {x : V} {S : Set V} (hx : x ∈ S) :
    G.vertexClosure x ⊆ G.closure S :=
  G.vertexClosure_def x ▸ G.closure_mono (Set.singleton_subset_iff.mpr hx)

private lemma isBidirectedConnected_closure_pair_of_mem_or_bidir {G : MixedGraph V} {a b x y : V}
    (hx : x ∈ G.vertexClosure a) (hy : y ∈ G.vertexClosure b) (hxy : x = y ∨ G.bidir.Adj x y) :
    G.IsBidirectedConnected (G.closure {a, b}) := by
  have hx' := induce_bidir_reachable_mono (vertexClosure_subset_closure (Set.mem_insert a {b}))
    (isBidirectedConnected_induce_mem (G.isBidirectedConnected_vertexClosure a)
      (G.self_mem_vertexClosure a) hx)
  have hy' := induce_bidir_reachable_mono
    (vertexClosure_subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b)))
    (isBidirectedConnected_induce_mem (G.isBidirectedConnected_vertexClosure b) hy
      (G.self_mem_vertexClosure b))
  rcases hxy with rfl | hbi
  · exact isBidirectedConnected_closure_pair_iff.mpr (hx'.trans hy')
  · exact isBidirectedConnected_closure_pair_iff.mpr
      ((hx'.trans (induce_bidir_adj.mpr hbi).reachable).trans hy')

private lemma not_aridProjection_bidir_of_mem_inducedDistricts_ne [Fintype V] {G : MixedGraph V}
    {R E₁ E₂ : Set V} (hE₁ : E₁ ∈ G.aridProjection.inducedDistricts R)
    (hE₂ : E₂ ∈ G.aridProjection.inducedDistricts R) (hne : E₁ ≠ E₂)
    {e₁ e₂ : V} (he₁ : e₁ ∈ E₁) (he₂ : e₂ ∈ E₂) : ¬ G.aridProjection.bidir.Adj e₁ e₂ := by
  intro hadj; obtain ⟨v₁, _, rfl⟩ := mem_inducedDistricts_iff.mp hE₁
  obtain ⟨v₂, _, rfl⟩ := mem_inducedDistricts_iff.mp hE₂
  have hadj' : (G.aridProjection.fixSet Rᶜ).bidir.Adj e₁ e₂ :=
    (G.aridProjection.bidir_fixSet_adj Rᶜ e₁ e₂).mpr ⟨notMem_compl_iff.mpr
      ((subset_of_mem_inducedDistricts hE₁).2 he₁),
      notMem_compl_iff.mpr ((subset_of_mem_inducedDistricts hE₂).2 he₂), hadj⟩
  exact hne (((G.aridProjection.fixSet Rᶜ).district_eq_of_mem (mem_district_iff.mpr
    ((mem_district_iff.mp he₁).trans hadj'.reachable))).symm.trans
    ((G.aridProjection.fixSet Rᶜ).district_eq_of_mem he₂))

private lemma subset_closure_of_mem_vertexClosure_induce {G : MixedGraph V} {A B : Set V}
    (hA : G.aridProjection.IsBidirectedConnected A) (hdisj : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.aridProjection.bidir.Adj a b)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : a ∈ G.vertexClosure b) : A ⊆ G.closure B := by
  intro x hx
  have hwalk : ∀ {u v : A}, (G.aridProjection.induce A).bidir.Walk u v →
      u.val ∈ G.vertexClosure b → v.val ∈ G.vertexClosure b := by
    intro u v q hu; induction q with | nil => exact hu | @cons u w _ hadj _ ih =>
      apply ih; have hadj' : G.aridProjection.bidir.Adj u.val w.val := induce_bidir_adj.mp hadj
      have hbw : b ∉ G.vertexClosure w.val := fun hbw ↦ by
        rw [vertexClosure_def] at hbw
        have hsub : G.vertexClosure b ⊆ G.vertexClosure w.val := by
          rw [vertexClosure_def, vertexClosure_def]
          exact (G.closure_mono (Set.singleton_subset_iff.mpr hbw)).trans (G.closure_idem _).subset
        exact ((aridProjection_bidir_adj G u.val w.val).mp hadj').2.2.1
          (parentSet_vertexClosure_of_mem_ne (hsub hu) hadj'.ne)
      have hvc_sub : G.vertexClosure b ⊆ G.closure {w.val, b} :=
        vertexClosure_subset_closure (Set.mem_insert_of_mem w.val (Set.mem_singleton b))
      have hwb_sub : ({w.val, u.val} : Set V) ⊆ G.closure {w.val, b} :=
        Set.pair_subset_iff.mpr ⟨G.subset_closure _ (Set.mem_insert w.val {b}), hvc_sub hu⟩
      have hconn : G.IsBidirectedConnected (G.closure {w.val, b}) :=
        isBidirectedConnected_closure_pair_iff.mpr ((induce_bidir_reachable_mono
          ((G.closure_mono hwb_sub).trans (G.closure_idem _).subset)
          (isBidirectedConnected_closure_pair_iff.mp
            ((aridProjection_bidir_adj G w.val u.val).mp hadj'.symm).2.1)).trans
          (induce_bidir_reachable_mono hvc_sub (isBidirectedConnected_induce_mem
            (G.isBidirectedConnected_vertexClosure b) hu (G.self_mem_vertexClosure b))))
      exact (mem_parentSet_and_vertexClosure_of_not_arid_bidir
        (fun (h : w.val = b) ↦ Set.disjoint_left.mp hdisj w.property (h ▸ hb))
        hconn (hno w.val w.property b hb) hbw).2
  exact vertexClosure_subset_closure hb (hwalk (isBidirectedConnected_induce_mem hA ha hx).some hab)

private lemma disjoint_closure_of_subset_closure [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {E₁ E₂ : Set V} (hI₁ : G.aridProjection.IsIntrinsicSet E₁)
    (hI₂ : G.aridProjection.IsIntrinsicSet E₂) (hdisj : Disjoint E₁ E₂)
    (hno : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, ¬ G.aridProjection.bidir.Adj e₁ e₂)
    (hsub : E₁ ⊆ G.closure E₂) : Disjoint E₂ (G.closure E₁) := by
  rw [Set.disjoint_left]; intro e₂ he₂ he₂cl
  have hcl₁ := IsADMG.closure_eq_biUnion_vertexClosure_of_arid hG hI₁
  have hcl₂ := IsADMG.closure_eq_biUnion_vertexClosure_of_arid hG hI₂
  obtain ⟨e₁', he₁', he₂_vc⟩ := Set.mem_iUnion₂.mp (hcl₁ ▸ he₂cl)
  have hsub₂ := subset_closure_of_mem_vertexClosure_induce hI₂.isBidirectedConnected hdisj.symm
    (fun a ha b hb h ↦ hno b hb a ha h.symm) he₂ he₁' he₂_vc
  let Dt : Digraph V := ⟨TransGen G.dir.Adj⟩
  have hflat : ∀ {a b : V}, TransGen Dt.Adj a b → TransGen G.dir.Adj a b := fun h ↦ by
    induction h with | single hs => exact hs | tail _ hs ih => exact ih.trans hs
  have hDt : Dt.IsAcyclic := Digraph.isAcyclic_iff.mpr fun v hvv ↦
    hG.isAcyclic_dir.not_transGen_self v (hflat hvv)
  have _ : Nonempty (E₁ ∪ E₂ : Set V) :=
    Set.nonempty_coe_sort.mpr (hI₁.nonempty.mono Set.subset_union_left)
  obtain ⟨m, hm_max⟩ := (hDt.induce (E₁ ∪ E₂)).exists_isSink
  rcases m.property with hm₁ | hm₂
  · obtain ⟨u, hu, hmu⟩ := Set.mem_iUnion₂.mp (hcl₂ ▸ hsub hm₁)
    exact hm_max.not_adj ⟨u, .inr hu⟩ (Digraph.induce_adj.mpr
      (G.transGen_of_mem_parentSet_vertexClosure (parentSet_vertexClosure_of_mem_ne hmu
        (fun (h : m.val = u) ↦ Set.disjoint_left.mp hdisj hm₁ (h ▸ hu)))))
  · obtain ⟨u, hu, hmu⟩ := Set.mem_iUnion₂.mp (hcl₁ ▸ hsub₂ hm₂)
    exact hm_max.not_adj ⟨u, .inl hu⟩ (Digraph.induce_adj.mpr
      (G.transGen_of_mem_parentSet_vertexClosure (parentSet_vertexClosure_of_mem_ne hmu
        (fun (h : m.val = u) ↦ Set.disjoint_left.mp hdisj hu (h ▸ hm₂)))))

end PrivateHelpers

/-- In a finite ADMG `G`, closures of distinct induced districts of a `G.aridProjection`-reachable
set `R` are laminar: if `G.closure E₁` and `G.closure E₂` meet or share a `G.bidir` edge, then one
is contained in the closure minus core of the other. -/
theorem IsADMG.laminar_closure_of_mem_inducedDistricts_arid
    [Fintype V] {G : MixedGraph V} (hG : G.IsADMG) {R : Set V}
    (hR : G.aridProjection.IsReachableSet R) {E₁ E₂ : Set V}
    (hE₁ : E₁ ∈ G.aridProjection.inducedDistricts R)
    (hE₂ : E₂ ∈ G.aridProjection.inducedDistricts R) (hne : E₁ ≠ E₂)
    (hcross : (G.closure E₁ ∩ G.closure E₂).Nonempty ∨
      ∃ x ∈ G.closure E₁, ∃ y ∈ G.closure E₂, G.bidir.Adj x y) :
    G.closure E₁ ⊆ G.closure E₂ \ E₂ ∨ G.closure E₂ ⊆ G.closure E₁ \ E₁ := by
  have hI₁ := hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts hR hE₁
  have hI₂ := hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts hR hE₂
  have hdisj := G.aridProjection.disjoint_of_mem_inducedDistricts hE₁ hE₂ hne
  have hno : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, ¬ G.aridProjection.bidir.Adj e₁ e₂ :=
    fun _ he₁ _ he₂ ↦ not_aridProjection_bidir_of_mem_inducedDistricts_ne hE₁ hE₂ hne he₁ he₂
  have hcl₁ := IsADMG.closure_eq_biUnion_vertexClosure_of_arid hG hI₁
  have hcl₂ := IsADMG.closure_eq_biUnion_vertexClosure_of_arid hG hI₂
  obtain ⟨e₁, he₁, e₂, he₂, hconn⟩ :
      ∃ e₁ ∈ E₁, ∃ e₂ ∈ E₂, G.IsBidirectedConnected (G.closure {e₁, e₂}) := by
    rcases hcross with ⟨z, hz₁, hz₂⟩ | ⟨x, hx₁, y, hy₂, hbi⟩
    · obtain ⟨e₁, he₁, hze₁⟩ := Set.mem_iUnion₂.mp (hcl₁ ▸ hz₁)
      obtain ⟨e₂, he₂, hze₂⟩ := Set.mem_iUnion₂.mp (hcl₂ ▸ hz₂)
      exact ⟨e₁, he₁, e₂, he₂,
        isBidirectedConnected_closure_pair_of_mem_or_bidir hze₁ hze₂ (.inl rfl)⟩
    · obtain ⟨e₁, he₁, hxe₁⟩ := Set.mem_iUnion₂.mp (hcl₁ ▸ hx₁)
      obtain ⟨e₂, he₂, hye₂⟩ := Set.mem_iUnion₂.mp (hcl₂ ▸ hy₂)
      exact ⟨e₁, he₁, e₂, he₂,
        isBidirectedConnected_closure_pair_of_mem_or_bidir hxe₁ hye₂ (.inr hbi)⟩
  have hene : e₁ ≠ e₂ := fun h ↦ Set.disjoint_left.mp hdisj he₁ (h ▸ he₂)
  have hvc_or : e₁ ∈ G.vertexClosure e₂ ∨ e₂ ∈ G.vertexClosure e₁ := by
    by_cases hpa : e₁ ∈ G.parentSet (G.vertexClosure e₂)
    · exact .inl (mem_vertexClosure_of_isBidirectedConnected_closure_pair hconn hpa)
    · have hpa' : e₂ ∈ G.parentSet (G.vertexClosure e₁) := by
        by_contra h; exact hno e₁ he₁ e₂ he₂ ((aridProjection_bidir_adj G e₁ e₂).mpr ⟨hene, hconn,
          hpa, h⟩)
      exact .inr (mem_vertexClosure_of_isBidirectedConnected_closure_pair
        (Set.pair_comm e₁ e₂ ▸ hconn) hpa')
  rcases hvc_or with he₁₂ | he₂₁
  · left; have hsub :=
    subset_closure_of_mem_vertexClosure_induce hI₁.isBidirectedConnected hdisj hno
      he₁ he₂ he₁₂
    exact Set.subset_sdiff.mpr ⟨(G.closure_mono hsub).trans (G.closure_idem E₂).subset,
      (disjoint_closure_of_subset_closure hG hI₁ hI₂ hdisj hno hsub).symm⟩
  · right; have hsub := subset_closure_of_mem_vertexClosure_induce hI₂.isBidirectedConnected
      hdisj.symm (fun a ha b hb h ↦ hno b hb a ha h.symm) he₂ he₁ he₂₁
    exact Set.subset_sdiff.mpr ⟨(G.closure_mono hsub).trans (G.closure_idem E₁).subset,
      (disjoint_closure_of_subset_closure hG hI₂ hI₁ hdisj.symm
        (fun a ha b hb h ↦ hno b hb a ha h.symm) hsub).symm⟩

private lemma district_fixSet_compl_eq_of_closed {G : MixedGraph V} {A B : Set V}
    (hAB : A ⊆ B) (hclosed : ∀ ⦃x y : V⦄, x ∈ A → y ∈ B → G.bidir.Adj x y → y ∈ A)
    {v : V} (hv : v ∈ A) : (G.fixSet Bᶜ).district v = (G.fixSet Aᶜ).district v := by
  refine Subset.antisymm (fun u hu ↦ mem_district_iff.mpr ?_)
    ((G.fixSet Aᶜ).district_mono_graph (fun _ _ hadj ↦ by
      have h := (G.bidir_fixSet_adj Aᶜ _ _).mp hadj
      exact (G.bidir_fixSet_adj Bᶜ _ _).mpr
        ⟨fun hc ↦ h.1 (fun d ↦ hc (hAB d)), fun hc ↦ h.2.1 (fun d ↦ hc (hAB d)), h.2.2⟩) v)
  suffices ∀ {a b : V}, (G.fixSet Bᶜ).bidir.Walk a b → a ∈ A →
      (G.fixSet Aᶜ).bidir.Reachable a b from this (mem_district_iff.mp hu).some hv
  intro a b q ha; induction q with | nil => exact .refl _ | @cons x y _ hadj _ ih =>
    have h := (G.bidir_fixSet_adj Bᶜ x y).mp hadj
    have hy : y ∈ A := hclosed ha (notMem_compl_iff.mp h.2.1) h.2.2
    exact ((G.bidir_fixSet_adj Aᶜ x y).mpr
      ⟨notMem_compl_iff.mpr ha, notMem_compl_iff.mpr hy, h.2.2⟩).reachable.trans (ih hy)

/-- Replacing each bidirected-isolated block `C ∈ ℱ` inside `U` by a subset `f C ⊆ C` decomposes
the induced districts of `(U \ ⋃ C ∈ ℱ, C) ∪ ⋃ C ∈ ℱ, f C` into those of `U \ ⋃ C ∈ ℱ, C`
plus the sum of those of `f C`. -/
theorem inducedDistricts_sdiff_eq_add_sum_of_isolated_bidirected
    [Fintype V] (G : MixedGraph V) {U : Set V} (ℱ : Finset (Set V)) (f : Set V → Set V)
    (hsub : ∀ C ∈ ℱ, C ⊆ U)
    (hdisj : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ → Disjoint C₁ C₂)
    (hiso : ∀ C ∈ ℱ, ∀ x ∈ C, ∀ y ∈ U \ C, ¬ G.bidir.Adj x y) (hf : ∀ C ∈ ℱ, f C ⊆ C) :
    (G.inducedDistricts ((U \ ⋃ C ∈ ℱ, C) ∪ ⋃ C ∈ ℱ, f C)).val =
      (G.inducedDistricts (U \ ⋃ C ∈ ℱ, C)).val + ∑ C ∈ ℱ, (G.inducedDistricts (f C)).val := by
  classical
  let U₀ := U \ ⋃ C ∈ ℱ, C; let U' := U₀ ∪ ⋃ C ∈ ℱ, f C
  let T₁ := G.inducedDistricts U₀; let T₂ := ℱ.biUnion fun C ↦ G.inducedDistricts (f C)
  have hd0 : ∀ {v : V}, v ∈ U₀ → (G.fixSet U'ᶜ).district v = (G.fixSet U₀ᶜ).district v :=
    fun hv ↦ district_fixSet_compl_eq_of_closed (A := U₀) Set.subset_union_left
      (fun _ _ hx hy hbi ↦ hy.elim id fun hyf ↦ let ⟨C, hC, hyfC⟩ := Set.mem_iUnion₂.mp hyf
        absurd hbi.symm (hiso C hC _ (hf C hC hyfC) _
          ⟨hx.1, fun hxC ↦ hx.2 (Set.mem_iUnion₂.mpr ⟨C, hC, hxC⟩)⟩)) hv
  have hdf : ∀ {C : Set V} (_hC : C ∈ ℱ) {v : V}, v ∈ f C →
      (G.fixSet U'ᶜ).district v = (G.fixSet (f C)ᶜ).district v := fun {C} hC {v} hv ↦ by
    refine district_fixSet_compl_eq_of_closed (A := f C)
      (Set.subset_union_of_subset_right (Set.subset_biUnion_of_mem hC) _)
        (fun x y hx hy hbi ↦ ?_) hv
    have hU'U : U' ⊆ U := Set.union_subset Set.sdiff_subset
      (Set.iUnion₂_subset fun C' hC' ↦ (hf C' hC').trans (hsub C' hC'))
    have hyC : y ∈ C := by_contra fun hynC ↦ hiso C hC x (hf C hC hx) y ⟨hU'U hy, hynC⟩ hbi
    rcases hy with hy₀ | hyf'
    · exact False.elim (hy₀.2 (Set.mem_iUnion₂.mpr ⟨C, hC, hyC⟩))
    · obtain ⟨C', hC', hyfC'⟩ := Set.mem_iUnion₂.mp hyf'
      by_cases hEq : C' = C
      · exact hEq ▸ hyfC'
      · exact False.elim (Set.disjoint_left.mp (hdisj C' hC' C hC hEq) (hf C' hC' hyfC') hyC)
  have hEq : G.inducedDistricts U' = T₁ ∪ T₂ := by
    ext D; simp only [T₁, T₂, Finset.mem_union, Finset.mem_biUnion, mem_inducedDistricts_iff]
    refine ⟨fun ⟨v, hvU', hD⟩ ↦ hvU'.elim (fun hv₀ ↦ .inl ⟨v, hv₀, hD ▸ (hd0 hv₀).symm⟩)
        fun hvf ↦ let ⟨C, hC, hvfC⟩ := Set.mem_iUnion₂.mp hvf
          .inr ⟨C, hC, v, hvfC, hD ▸ (hdf hC hvfC).symm⟩,
      fun h ↦ h.elim (fun ⟨v, hv₀, hD⟩ ↦ ⟨v, .inl hv₀, hD ▸ hd0 hv₀⟩)
        fun ⟨C, hC, v, hvfC, hD⟩ ↦ ⟨v, .inr (Set.mem_iUnion₂.mpr ⟨C, hC, hvfC⟩), hD ▸ hdf hC hvfC⟩⟩
  have hTdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun D hD₁ hD₂ ↦ by
    obtain ⟨⟨x, hxD⟩, hDU₀⟩ := subset_of_mem_inducedDistricts hD₁
    obtain ⟨C, hC, hDC⟩ := Finset.mem_biUnion.mp hD₂
    exact (hDU₀ hxD).2 (Set.mem_iUnion₂.mpr ⟨C, hC,
      hf C hC ((subset_of_mem_inducedDistricts hDC).2 hxD)⟩)
  have hPair : (ℱ : Set (Set V)).PairwiseDisjoint (fun C ↦ G.inducedDistricts (f C)) :=
    fun C₁ hC₁ C₂ hC₂ hne ↦ Finset.disjoint_left.mpr fun D hD₁ hD₂ ↦ by
      obtain ⟨⟨x, hxD⟩, hDC₁⟩ := subset_of_mem_inducedDistricts hD₁
      exact Set.disjoint_left.mp (hdisj C₁ hC₁ C₂ hC₂ hne)
        (hf C₁ hC₁ (hDC₁ hxD)) (hf C₂ hC₂ ((subset_of_mem_inducedDistricts hD₂).2 hxD))
  rw [hEq, finset_val_union_of_disjoint T₁ T₂ hTdisj,
    finset_val_biUnion_of_pairwiseDisjoint ℱ _ hPair]

/-- Adding a disjoint family `ℱ` of bidirected-isolated bidirected-connected blocks inside `U`
partitions the multiset of induced districts of `U` into those of `U \ ⋃ C ∈ ℱ, C` plus `ℱ`. -/
theorem inducedDistricts_eq_add_of_isolated_bidirected
    [Fintype V] (G : MixedGraph V) {U : Set V} (ℱ : Finset (Set V))
    (hsub : ∀ C ∈ ℱ, C ⊆ U ∧ G.IsBidirectedConnected C)
    (hdisj : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ → Disjoint C₁ C₂)
    (hiso : ∀ C ∈ ℱ, ∀ x ∈ C, ∀ y ∈ U \ C, ¬ G.bidir.Adj x y) :
    (G.inducedDistricts U).val = (G.inducedDistricts (U \ ⋃ C ∈ ℱ, C)).val + ℱ.val := by
  have h := inducedDistricts_sdiff_eq_add_sum_of_isolated_bidirected G ℱ id
    (fun C hC ↦ (hsub C hC).1) hdisj hiso (fun _ _ ↦ Subset.rfl)
  have hU : (U \ ⋃ C ∈ ℱ, C) ∪ ⋃ C ∈ ℱ, C = U :=
    Set.sdiff_union_of_subset (Set.iUnion₂_subset fun C hC ↦ (hsub C hC).1)
  have hsum : ∑ C ∈ ℱ, (G.inducedDistricts C).val = ℱ.val := by
    calc ∑ C ∈ ℱ, (G.inducedDistricts C).val
        = ∑ C ∈ ℱ, ({C} : Finset (Set V)).val := Finset.sum_congr rfl fun C hC ↦ by
            rw [G.inducedDistricts_eq_singleton_of_isBidirectedConnected (hsub C hC).2]
      _ = ℱ.val := sum_singleton_val ℱ
  simpa [id, hU, hsum] using h

section TelescopingHelpers

private noncomputable def closureSub (G : MixedGraph V) (I : Finset (Set V)) (U : Set V) :
    Finset (Set V) := by classical exact I.filter (fun E ↦ G.closure E ⊆ U)

private lemma mem_closureSub {G : MixedGraph V} {I : Finset (Set V)} {U E : Set V} :
    E ∈ closureSub G I U ↔ E ∈ I ∧ G.closure E ⊆ U := by classical simp [closureSub]

private noncomputable def maxClosure (G : MixedGraph V) (I_U : Finset (Set V)) :
    Finset (Set V) := by
  classical exact I_U.filter (fun E ↦ ∀ E' ∈ I_U, G.closure E ⊆ G.closure E' → E = E')

private lemma mem_maxClosure {G : MixedGraph V} {I_U : Finset (Set V)} {E : Set V} :
    E ∈ maxClosure G I_U ↔ E ∈ I_U ∧ ∀ E' ∈ I_U, G.closure E ⊆ G.closure E' → E = E' := by
  classical simp [maxClosure]

private lemma eq_of_closure_eq_of_mem_inducedDistricts [Fintype V] {G : MixedGraph V}
    (hG : G.IsADMG) {R E₁ E₂ : Set V} (hR : G.aridProjection.IsReachableSet R)
    (hE₁ : E₁ ∈ G.aridProjection.inducedDistricts R)
    (hE₂ : E₂ ∈ G.aridProjection.inducedDistricts R) (hcleq : G.closure E₁ = G.closure E₂) :
    E₁ = E₂ := by
  by_contra hne; obtain ⟨x, hx⟩ := (subset_of_mem_inducedDistricts hE₁).1
  rcases IsADMG.laminar_closure_of_mem_inducedDistricts_arid hG hR hE₁ hE₂ hne
      (.inl ⟨x, G.subset_closure E₁ hx, hcleq ▸ G.subset_closure E₁ hx⟩) with h | h
  · obtain ⟨y, hy⟩ := (subset_of_mem_inducedDistricts hE₂).1
    exact (h (hcleq ▸ G.subset_closure E₂ hy)).2 hy
  · exact (h (hcleq.symm ▸ G.subset_closure E₁ hx)).2 hx

private lemma disjoint_closure_of_mem_max_ne [Fintype V] {G : MixedGraph V} (hG : G.IsADMG)
    {R U : Set V} (hR : G.aridProjection.IsReachableSet R) {E₁ E₂ : Set V}
    (hE₁ : E₁ ∈ maxClosure G (closureSub G (G.aridProjection.inducedDistricts R) U))
    (hE₂ : E₂ ∈ maxClosure G (closureSub G (G.aridProjection.inducedDistricts R) U))
    (hne : E₁ ≠ E₂) : Disjoint (G.closure E₁) (G.closure E₂) ∧
      ∀ x ∈ G.closure E₁, ∀ y ∈ G.closure E₂, ¬ G.bidir.Adj x y := by
  rw [mem_maxClosure] at hE₁ hE₂
  have hno : ¬ ((G.closure E₁ ∩ G.closure E₂).Nonempty ∨
      ∃ x ∈ G.closure E₁, ∃ y ∈ G.closure E₂, G.bidir.Adj x y) := fun hcross ↦ by
    rcases IsADMG.laminar_closure_of_mem_inducedDistricts_arid hG hR
        (mem_closureSub.mp hE₁.1).1 (mem_closureSub.mp hE₂.1).1 hne hcross with h | h
    · exact hne (hE₁.2 E₂ hE₂.1 (h.trans Set.sdiff_subset))
    · exact hne.symm (hE₂.2 E₁ hE₁.1 (h.trans Set.sdiff_subset))
  exact ⟨Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hno (.inl ⟨x, hx₁, hx₂⟩),
    fun x hx y hy hbi ↦ hno (.inr ⟨x, hx, y, hy, hbi⟩)⟩

private lemma exists_maxClosure_cover [Fintype V] {G : MixedGraph V} (hG : G.IsADMG)
    {R U : Set V} (hR : G.aridProjection.IsReachableSet R) {E' : Set V}
    (hE' : E' ∈ closureSub G (G.aridProjection.inducedDistricts R) U) :
    ∃ E ∈ maxClosure G (closureSub G (G.aridProjection.inducedDistricts R) U),
      G.closure E' ⊆ G.closure E := by
  classical
  let I_U := closureSub G (G.aridProjection.inducedDistricts R) U
  obtain ⟨E, hES, hEmax⟩ := Finset.exists_max_image (I_U.filter (G.closure E' ⊆ G.closure ·))
    (fun E ↦ (Finset.univ.filter (· ∈ G.closure E)).card) ⟨E', Finset.mem_filter.mpr ⟨hE',
      Subset.rfl⟩⟩
  obtain ⟨hEI, hE'E⟩ := Finset.mem_filter.mp hES
  refine ⟨E, mem_maxClosure.mpr ⟨hEI, fun E'' hE'' hEE'' ↦ ?_⟩, hE'E⟩
  have hEqFilt := Finset.eq_of_subset_of_card_le (fun z hz ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ z, hEE'' (Finset.mem_filter.mp hz).2⟩)
    (hEmax E'' (Finset.mem_filter.mpr ⟨hE'', hE'E.trans hEE''⟩))
  exact eq_of_closure_eq_of_mem_inducedDistricts hG hR (mem_closureSub.mp hEI).1
    (mem_closureSub.mp hE'').1 (by ext z; simpa using Finset.ext_iff.mp hEqFilt z)

private lemma telescoping_step_aux [Fintype V] {G : MixedGraph V} (hG : G.IsADMG)
    {R M U : Set V} (hR : G.aridProjection.IsReachableSet R) (hUM : U ⊆ M)
    (hU_closed : ∀ E ∈ G.aridProjection.inducedDistricts R, (E ∩ U).Nonempty → G.closure E ⊆ U)
    (hiso : ∀ E ∈ G.aridProjection.inducedDistricts R, ∀ x ∈ G.closure E,
      ∀ y ∈ M \ R, y ∉ G.closure E → ¬ G.bidir.Adj x y)
    (hIH_E : ∀ E ∈ maxClosure G (closureSub G (G.aridProjection.inducedDistricts R) U),
      (G.inducedDistricts (G.closure E \ E)).val +
        ∑ E' ∈ closureSub G (G.aridProjection.inducedDistricts R) (G.closure E \ E),
          (G.inducedDistricts (G.closure E' \ E')).val =
      (G.inducedDistricts ((G.closure E \ E) \
          ⋃ E' ∈ closureSub G (G.aridProjection.inducedDistricts R) (G.closure E \ E), E')).val +
        ∑ E' ∈ closureSub G (G.aridProjection.inducedDistricts R) (G.closure E \ E),
          (G.inducedDistricts (G.closure E')).val) :
    (G.inducedDistricts U).val + ∑ E ∈ closureSub G (G.aridProjection.inducedDistricts R) U,
        (G.inducedDistricts (G.closure E \ E)).val =
      (G.inducedDistricts (U \ ⋃ E ∈ closureSub G (G.aridProjection.inducedDistricts R) U, E)).val +
        ∑ E ∈ closureSub G (G.aridProjection.inducedDistricts R) U,
          (G.inducedDistricts (G.closure E)).val := by
  classical
  let I := G.aridProjection.inducedDistricts R; let I_U := closureSub G I U
  let Max := maxClosure G I_U; let subI : Set V → Finset (Set V) :=
    fun E ↦ closureSub G I (G.closure E \ E)
  let ℱ := Max.image G.closure; let f : Set V → Set V := fun C ↦ C \ ⋃ E' ∈ I_U, E'
  have hℱ_sub : ∀ C ∈ ℱ, C ⊆ U ∧ G.IsBidirectedConnected C := by
    rintro _ hC; obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
    have hEI := mem_closureSub.mp (mem_maxClosure.mp hE).1
    exact ⟨hEI.2, IsBidirectedConnected.closure_of_aridProjection
      (hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts hR hEI.1).isBidirectedConnected⟩
  have hℱ_disj : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    rintro _ hC₁ _ hC₂ hne; obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨E₂, hE₂, rfl⟩ := Finset.mem_image.mp hC₂
    exact (disjoint_closure_of_mem_max_ne hG hR hE₁ hE₂ (fun h ↦ hne (congrArg G.closure h))).1
  have hℱ_iso : ∀ C ∈ ℱ, ∀ x ∈ C, ∀ y ∈ U \ C, ¬ G.bidir.Adj x y := by
    rintro _ hC x hx y ⟨hyU, hynC⟩; obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
    by_cases hyR : y ∈ R
    · have hyR' : y ∈ ⋃ E' ∈ I, E' := by rwa [G.aridProjection.biUnion_inducedDistricts R]
      obtain ⟨E', hE'I, hyE'⟩ := Set.mem_iUnion₂.mp hyR'
      obtain ⟨Eₘ, hEₘ, hcl'⟩ := exists_maxClosure_cover hG hR (mem_closureSub.mpr
        ⟨hE'I, hU_closed E' hE'I ⟨y, hyE', hyU⟩⟩)
      exact (disjoint_closure_of_mem_max_ne hG hR hE hEₘ (fun h ↦ hynC (h ▸ hcl'
        (G.subset_closure E' hyE')))).2 x hx y (hcl' (G.subset_closure E' hyE'))
    · exact hiso E (mem_closureSub.mp (mem_maxClosure.mp hE).1).1 x hx y ⟨hUM hyU, hyR⟩ hynC
  have hU_eq : (U \ ⋃ C ∈ ℱ, C) ∪ ⋃ C ∈ ℱ, f C = U \ ⋃ E' ∈ I_U, E' := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists,
      not_and, f]
    constructor
    · rintro (⟨hxU, hno⟩ | ⟨C, hC, hxC, hno⟩)
      · refine ⟨hxU, fun E' hE' hxE' ↦ ?_⟩
        obtain ⟨E, hE, hcl⟩ := exists_maxClosure_cover hG hR hE'
        exact hno _ (Finset.mem_image_of_mem G.closure hE) (hcl (G.subset_closure E' hxE'))
      · exact ⟨(hℱ_sub C hC).1 hxC, hno⟩
    · rintro ⟨hxU, hno⟩; by_cases hxℱ : ∃ C ∈ ℱ, x ∈ C
      · obtain ⟨C, hC, hxC⟩ := hxℱ; exact .inr ⟨C, hC, hxC, hno⟩
      · push Not at hxℱ; exact .inl ⟨hxU, hxℱ⟩
  have hInj : Set.InjOn G.closure (Max : Set (Set V)) := fun E₁ hE₁ E₂ hE₂ hcl ↦
    eq_of_closure_eq_of_mem_inducedDistricts hG hR (mem_closureSub.mp (mem_maxClosure.mp hE₁).1).1
      (mem_closureSub.mp (mem_maxClosure.mp hE₂).1).1 hcl
  have hStep1 : (G.inducedDistricts U).val = (G.inducedDistricts (U \ ⋃ C ∈ ℱ, C)).val +
      ∑ E ∈ Max, (G.inducedDistricts (G.closure E)).val := by
    have h1 := inducedDistricts_eq_add_of_isolated_bidirected G ℱ hℱ_sub hℱ_disj hℱ_iso
    have hℱ_sum : ℱ.val = ∑ E ∈ Max, (G.inducedDistricts (G.closure E)).val := by
      rw [← sum_singleton_val ℱ, Finset.sum_image (fun E₁ h₁ E₂ h₂ h ↦ hInj h₁ h₂ h)]
      exact Finset.sum_congr rfl fun E hE ↦ by
        rw [G.inducedDistricts_eq_singleton_of_isBidirectedConnected
          (hℱ_sub (G.closure E) (Finset.mem_image_of_mem G.closure hE)).2]
    simpa [hℱ_sum] using h1
  have hStep2 : (G.inducedDistricts (U \ ⋃ E' ∈ I_U, E')).val =
    (G.inducedDistricts (U \ ⋃ C ∈ ℱ, C)).val
      + ∑ E ∈ Max, (G.inducedDistricts (f (G.closure E))).val := by
    have h2 := inducedDistricts_sdiff_eq_add_sum_of_isolated_bidirected G ℱ f
      (fun C hC ↦ (hℱ_sub C hC).1) hℱ_disj hℱ_iso (fun _ _ ↦ Set.sdiff_subset)
    rw [hU_eq] at h2; rw [h2, Finset.sum_image (fun E₁ h₁ E₂ h₂ h ↦ hInj h₁ h₂ h)]
  have hSum_split : ∀ g : Set V → Multiset (Set V),
      ∑ E' ∈ I_U, g E' = (∑ E ∈ Max, g E) + ∑ E ∈ Max, ∑ E' ∈ subI E, g E' := by
    intro g; let bucket : Set V → Finset (Set V) := fun E ↦ insert E (subI E)
    have hsub_IU : ∀ E ∈ Max, ∀ E' ∈ subI E, E' ∈ I_U := fun E hE E' hE' ↦ mem_closureSub.mpr
      ⟨(mem_closureSub.mp hE').1, (mem_closureSub.mp hE').2.trans (Set.sdiff_subset.trans
        (mem_closureSub.mp (mem_maxClosure.mp hE).1).2)⟩
    have hPart : I_U = Max.biUnion bucket := by
      ext E'; simp only [Finset.mem_biUnion, bucket, Finset.mem_insert]
      refine ⟨fun hE' ↦ ?_, fun ⟨E, hE,
        h⟩ ↦ h.elim (· ▸ (mem_maxClosure.mp hE).1) (hsub_IU E hE E')⟩
      obtain ⟨E, hE, hcl⟩ := exists_maxClosure_cover hG hR hE'; refine ⟨E, hE, ?_⟩
      by_cases hEq : E' = E
      · exact .inl hEq
      · right; rw [mem_closureSub]; refine ⟨(mem_closureSub.mp hE').1, ?_⟩
        obtain ⟨x, hx⟩ := (subset_of_mem_inducedDistricts (mem_closureSub.mp hE').1).1
        rcases IsADMG.laminar_closure_of_mem_inducedDistricts_arid hG hR
            (mem_closureSub.mp hE').1 (mem_closureSub.mp (mem_maxClosure.mp hE).1).1 hEq
            (.inl ⟨x, G.subset_closure E' hx, hcl (G.subset_closure E' hx)⟩) with h | h
        exacts [h, False.elim ((h (hcl (G.subset_closure E' hx))).2 hx)]
    have hDisj : (Max : Set (Set V)).PairwiseDisjoint bucket := fun E₁ hE₁ E₂ hE₂ hne ↦
      Finset.disjoint_left.mpr fun E' hE'₁ hE'₂ ↦ by
        have hcl : ∀ E ∈ Max, E' ∈ bucket E → E' ∈ I_U ∧ G.closure E' ⊆ G.closure E :=
          fun E hE h ↦ (Finset.mem_insert.mp h).elim (fun e ↦ e.symm ▸ ⟨(mem_maxClosure.mp hE).1,
            Subset.rfl⟩) fun hs ↦ ⟨hsub_IU E hE E' hs,
              (mem_closureSub.mp hs).2.trans Set.sdiff_subset⟩
        obtain ⟨hI_E', hcl₁⟩ := hcl E₁ hE₁ hE'₁; obtain ⟨_, hcl₂⟩ := hcl E₂ hE₂ hE'₂
        obtain ⟨x, hx⟩ := (subset_of_mem_inducedDistricts (mem_closureSub.mp hI_E').1).1
        exact Set.disjoint_left.mp (disjoint_closure_of_mem_max_ne hG hR hE₁ hE₂ hne).1
          (hcl₁ (G.subset_closure E' hx)) (hcl₂ (G.subset_closure E' hx))
    have hNotMem : ∀ E ∈ Max, E ∉ subI E := fun E hE hEE ↦ by
      obtain ⟨x, hx⟩ :=
        (subset_of_mem_inducedDistricts (mem_closureSub.mp (mem_maxClosure.mp hE).1).1).1
      exact ((mem_closureSub.mp hEE).2 (G.subset_closure E hx)).2 hx
    rw [hPart, Finset.sum_biUnion hDisj, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun E hE ↦ Finset.sum_insert (hNotMem E hE)
  have hSum_IH : (∑ E ∈ Max, (G.inducedDistricts (G.closure E \ E)).val) +
        ∑ E ∈ Max, ∑ E' ∈ subI E, (G.inducedDistricts (G.closure E' \ E')).val =
      (∑ E ∈ Max, (G.inducedDistricts (f (G.closure E))).val) +
        ∑ E ∈ Max, ∑ E' ∈ subI E, (G.inducedDistricts (G.closure E')).val := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have hsdiff : f (G.closure E) = (G.closure E \ E) \ ⋃ E' ∈ subI E, E' := by
      ext x; simp only [f, Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      refine ⟨fun ⟨hxC, hno⟩ ↦ ⟨⟨hxC, hno E (mem_maxClosure.mp hE).1⟩, fun E' hE' ↦
          hno E' (mem_closureSub.mpr ⟨(mem_closureSub.mp hE').1, (mem_closureSub.mp hE').2.trans
            (Set.sdiff_subset.trans (mem_closureSub.mp (mem_maxClosure.mp hE).1).2)⟩)⟩,
        fun ⟨⟨hxC, hxnE⟩, hno⟩ ↦ ⟨hxC, fun E' hE' hxE' ↦ ?_⟩⟩
      have hne : E' ≠ E := fun h ↦ hxnE (h ▸ hxE')
      rcases IsADMG.laminar_closure_of_mem_inducedDistricts_arid hG hR (mem_closureSub.mp hE').1
          (mem_closureSub.mp (mem_maxClosure.mp hE).1).1 hne (.inl ⟨x, G.subset_closure E' hxE',
            hxC⟩)
        with h | h
      · exact hno E' (mem_closureSub.mpr ⟨(mem_closureSub.mp hE').1, h⟩) hxE'
      · exact hne ((mem_maxClosure.mp hE).2 E' hE' (h.trans Set.sdiff_subset)).symm
    simpa only [hsdiff] using hIH_E E hE
  rw [hStep1, hStep2, hSum_split (fun E' ↦ (G.inducedDistricts (G.closure E' \ E')).val),
    hSum_split (fun E' ↦ (G.inducedDistricts (G.closure E')).val)]
  exact multiset_telescoping_alg _ _ _ _ _ _ _ rfl hSum_IH

end TelescopingHelpers

/-- Multiset district telescoping in a finite ADMG `G`: for a `G.aridProjection`-reachable set
`R` and an ambient set `M` containing `G.closure E` for all `E` in
`G.aridProjection.inducedDistricts R` such that `G.closure E` has no `G.bidir` edge to
`(M \ R) \ G.closure E`, the multiset of induced districts of `M` plus the lower telescoping terms
`G.closure E \ E` equals that of `M \ R` plus the upper closure terms `G.closure E`. -/
theorem IsADMG.multiset_inducedDistricts_telescoping
    [Fintype V] {G : MixedGraph V} (hG : G.IsADMG)
    {R M : Set V} (hR : G.aridProjection.IsReachableSet R)
    (hsub : ∀ E ∈ G.aridProjection.inducedDistricts R, G.closure E ⊆ M)
    (hiso : ∀ E ∈ G.aridProjection.inducedDistricts R, ∀ x ∈ G.closure E,
      ∀ y ∈ M \ R, y ∉ G.closure E → ¬ G.bidir.Adj x y) :
    (G.inducedDistricts M).val +
      ∑ E ∈ G.aridProjection.inducedDistricts R, (G.inducedDistricts (G.closure E \ E)).val =
    (G.inducedDistricts (M \ R)).val +
      ∑ E ∈ G.aridProjection.inducedDistricts R, (G.inducedDistricts (G.closure E)).val := by
  let I := G.aridProjection.inducedDistricts R
  have hI_claim : ∀ (n : ℕ) (U : Set V), U ⊆ M →
      (∀ E ∈ I, (E ∩ U).Nonempty → G.closure E ⊆ U) → (closureSub G I U).card ≤ n →
      (G.inducedDistricts U).val + ∑ E ∈ closureSub G I U,
          (G.inducedDistricts (G.closure E \ E)).val =
      (G.inducedDistricts (U \ ⋃ E ∈ closureSub G I U, E)).val +
        ∑ E ∈ closureSub G I U, (G.inducedDistricts (G.closure E)).val := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro U hUM hU_closed hcard
      refine telescoping_step_aux hG hR hUM hU_closed hiso fun E hE ↦ ?_
      have hEI := mem_closureSub.mp (mem_maxClosure.mp hE).1
      have hcl_sub : G.closure E \ E ⊆ U := Set.sdiff_subset.trans hEI.2
      have hcl_closed : ∀ E' ∈ I, (E' ∩ (G.closure E \ E)).Nonempty →
          G.closure E' ⊆ G.closure E \ E := by
        intro E' hE' ⟨x, hxE', hxCE, hxnE⟩
        have hne : E' ≠ E := fun h ↦ hxnE (h ▸ hxE')
        have hE'U : E' ∈ closureSub G I U :=
          mem_closureSub.mpr ⟨hE', hU_closed E' hE' ⟨x, hxE', hcl_sub ⟨hxCE, hxnE⟩⟩⟩
        rcases IsADMG.laminar_closure_of_mem_inducedDistricts_arid hG hR hE' hEI.1 hne
            (.inl ⟨x, G.subset_closure E' hxE', hxCE⟩) with h | h
        · exact h
        · exact False.elim (hne ((mem_maxClosure.mp hE).2 E' hE'U
            (h.trans Set.sdiff_subset)).symm)
      have hlt : (closureSub G I (G.closure E \ E)).card < n := by
        have hss : closureSub G I (G.closure E \ E) ⊂ closureSub G I U :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun E' hE' ↦ mem_closureSub.mpr
            ⟨(mem_closureSub.mp hE').1, (mem_closureSub.mp hE').2.trans hcl_sub⟩, fun hEq ↦ by
            obtain ⟨x, hx⟩ := (subset_of_mem_inducedDistricts hEI.1).1
            have hEE : E ∈ closureSub G I (G.closure E \ E) := hEq ▸ (mem_maxClosure.mp hE).1
            exact ((mem_closureSub.mp hEE).2 (G.subset_closure E hx)).2 hx⟩
        exact lt_of_lt_of_le (Finset.card_lt_card hss) hcard
      exact ih _ hlt (G.closure E \ E) (hcl_sub.trans hUM) hcl_closed le_rfl
  have hM_filt : closureSub G I M = I := Finset.ext fun E ↦
    ⟨fun h ↦ (mem_closureSub.mp h).1, fun h ↦ mem_closureSub.mpr ⟨h, hsub E h⟩⟩
  have hMain := hI_claim (closureSub G I M).card M Subset.rfl (fun E hE _ ↦ hsub E hE) le_rfl
  have hbiU : (⋃ E ∈ I, E) = R := G.aridProjection.biUnion_inducedDistricts R
  rw [hM_filt, hbiU] at hMain; exact hMain

/-- Specialization of `IsADMG.multiset_inducedDistricts_telescoping` to an induced district `W` of
`Set.univ` in `G`. -/
theorem IsADMG.multiset_inducedDistricts_univ_aridProjection
    [Fintype V] {G : MixedGraph V} (hG : G.IsADMG)
    {W : Set V} (hW : W ∈ G.inducedDistricts Set.univ) :
    (G.inducedDistricts W).val +
      ∑ E ∈ G.aridProjection.inducedDistricts W, (G.inducedDistricts (G.closure E \ E)).val =
    ∑ E ∈ G.aridProjection.inducedDistricts W, (G.inducedDistricts (G.closure E)).val := by
  have hW_reach : G.IsReachableSet W :=
    hG.isReachableSet_of_mem_inducedDistricts G.isReachableSet_univ hW
  have hW_arid := IsReachableSet.aridProjection hW_reach
  simpa using IsADMG.multiset_inducedDistricts_telescoping hG (R := W) (M := W) hW_arid
    (fun E hE ↦ G.closure_subset_of_isReachableSet hW_reach (subset_of_mem_inducedDistricts hE).2
      (IsBidirectedConnected.closure_of_aridProjection
        (hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts
          hW_arid hE).isBidirectedConnected))
    (fun _ _ _ _ _ hy _ ↦ False.elim (hy.2 hy.1))

/-- Specialization of `IsADMG.multiset_inducedDistricts_telescoping` to removing a
`G.aridProjection` sink `r` from a `G.aridProjection`-intrinsic set `D`. -/
theorem IsADMG.multiset_inducedDistricts_sink_aridProjection
    [Fintype V] {G : MixedGraph V} (hG : G.IsADMG)
    {D : Set V} (hD : G.aridProjection.IsIntrinsicSet D)
    {r : V} (hr : r ∈ D) (hsink : ∀ d' ∈ D, ¬ G.aridProjection.dir.Adj r d') :
    (G.inducedDistricts (G.closure D \ {r})).val +
      ∑ E ∈ G.aridProjection.inducedDistricts (D \ {r}),
        (G.inducedDistricts (G.closure E \ E)).val =
    (G.inducedDistricts (G.closure D \ D)).val +
      ∑ E ∈ G.aridProjection.inducedDistricts (D \ {r}),
        (G.inducedDistricts (G.closure E)).val := by
  have hR : G.aridProjection.IsReachableSet (D \ {r}) :=
    hD.isReachableSet.sdiff_singleton (isFixableIn_of_forall_not_adj hr hsink)
  have hsub : ∀ E ∈ G.aridProjection.inducedDistricts (D \ {r}), G.closure E ⊆ G.closure D \ {r} :=
    fun E hE x hx ↦ by
      have hIE := hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts hR hE
      rw [IsADMG.closure_eq_biUnion_vertexClosure_of_arid hG hIE,
        Set.mem_iUnion₂] at hx
      obtain ⟨e, he, hxe⟩ := hx; have heD : e ∈ D \ {r} := (subset_of_mem_inducedDistricts hE).2 he
      exact ⟨vertexClosure_subset_closure heD.1 hxe, fun hxr ↦ hsink e heD.1
        ((aridProjection_dir_adj G r e).mpr
          (parentSet_vertexClosure_of_mem_ne (hxr ▸ hxe) (Ne.symm heD.2)))⟩
  have hiso : ∀ E ∈ G.aridProjection.inducedDistricts (D \ {r}), ∀ x ∈ G.closure E,
      ∀ y ∈ (G.closure D \ {r}) \ (D \ {r}), y ∉ G.closure E → ¬ G.bidir.Adj x y :=
    fun E hE x hx y ⟨⟨hyD, hyr⟩, hyDr⟩ hynE hbi ↦ by
      have hIE := hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts hR hE
      rw [IsADMG.closure_eq_biUnion_vertexClosure_of_arid hG hIE,
        Set.mem_iUnion₂] at hx
      obtain ⟨e, he, hxe⟩ := hx; have heD : e ∈ D \ {r} := (subset_of_mem_inducedDistricts hE).2 he
      exact hynE (vertexClosure_subset_closure he
        (IsADMG.mem_vertexClosure_of_mem_closure_sdiff_of_bidir hG hD heD.1 hxe
          ⟨hyD, fun h ↦ hyDr ⟨h, hyr⟩⟩ hbi))
  have hdiff : (G.closure D \ {r}) \ (D \ {r}) = G.closure D \ D := by
    ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not]
    exact ⟨fun ⟨⟨hzC, hzr⟩, hno⟩ ↦ ⟨hzC, fun hzD ↦ hzr (hno hzD)⟩,
      fun ⟨hzC, hznD⟩ ↦ ⟨⟨hzC, fun h ↦ hznD (h ▸ hr)⟩, fun hzD ↦ False.elim (hznD hzD)⟩⟩
  simpa [hdiff] using IsADMG.multiset_inducedDistricts_telescoping hG hR hsub hiso

end PaperLib.ProbabilityTheory.MixedGraph
