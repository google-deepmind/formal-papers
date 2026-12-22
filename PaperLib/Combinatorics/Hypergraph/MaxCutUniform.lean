module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import PaperLib.Combinatorics.Hypergraph.MaxCut
public import PaperLib.Combinatorics.Hypergraph.Uniform

import Mathlib.Tactic.FinCases

/-!
# Uniform Hypergraph Max-$k$-Cut Bridge, CFKS Conjectures, and Cut Witnesses

This module bridges `TauCeti.UniformHypergraph r V` to `MultiHypergraph.maxKCut`, `surplus`, and
`adjMatrix`, develops linearity characterizations, isolated-vertex and relabelling invariance,
states the canonical Conlon–Fox–Kwan–Sudakov (2019) $m^{2/3}$ and linear $m^{3/4}$ cut-surplus
conjectures with finite and universe-polymorphic equivalences, and verifies exact `maxKCut`,
`surplus`, `adjMatrix.cutSurplus`, and `IsLinear` values on `Fin 3` and `Fin 4`.

## Main declarations

- `TauCeti.UniformHypergraph.toMultiHypergraph`,
  `TauCeti.UniformHypergraph.isLinear_iff_toHypergraph_isLinear`,
  `TauCeti.UniformHypergraph.isLinear_iff_maxPairCodegree_le_one`,
  `TauCeti.UniformHypergraph.kCutCard`, `TauCeti.UniformHypergraph.maxKCut`,
  `TauCeti.UniformHypergraph.surplus`, `TauCeti.UniformHypergraph.surplus_nonneg`,
  `TauCeti.UniformHypergraph.restrictVerts`, `TauCeti.UniformHypergraph.restrictVerts_invariants`
- `TauCeti.UniformHypergraph.CFKSCutSurplusConjecture`,
  `TauCeti.UniformHypergraph.LinearCutSurplusConjecture`,
  `TauCeti.UniformHypergraph.cfksCutSurplusConjecture_iff_fin`,
  `TauCeti.UniformHypergraph.cfksCutSurplusConjecture_iff_forall_type`,
  `TauCeti.UniformHypergraph.linearCutSurplusConjecture_iff_fin`,
  `TauCeti.UniformHypergraph.linearCutSurplusConjecture_iff_forall_type`
- `MultiHypergraph.completeGraphThree`, `MultiHypergraph.completeTripleFin3`,
  `MultiHypergraph.completeTripleFin4`, `MultiHypergraph.exists_maxCut_witnesses`

## References

* Eero Räty, István Tomon, *Large cuts in hypergraphs via energy*, arXiv:2410.01682 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace TauCeti.UniformHypergraph

section BridgeAndConjectures

variable {r : ℕ} {V : Type*}

/-- View a finite uniform hypergraph `H : UniformHypergraph r V` as an edge-indexed finite
multi-hypergraph with vertex set `⋃₀ H.edges` (automatically deleting isolated vertices). -/
noncomputable def toMultiHypergraph (H : UniformHypergraph r V) :
    MultiHypergraph V (Finset V) where
  verts := @Finset.biUnion (Finset V) V (Classical.decEq V) H.edges id
  edges := H.edges
  inc e := @ite _ (e ∈ H.edges) (Classical.dec _) e ∅
  inc_subset_verts e he := by
    classical
    rw [Subsingleton.elim (Classical.dec _) inferInstance,
      Subsingleton.elim (Classical.decEq _) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ absurd he h]
    exact Finset.subset_biUnion_of_mem id he
  inc_eq_empty_of_notMem e he := by
    classical
    rw [Subsingleton.elim (Classical.dec _) inferInstance,
      ite_eq_right_iff.mpr fun h ↦ absurd h he]

lemma toMultiHypergraph_def (H : UniformHypergraph r V) :
    H.toMultiHypergraph.verts =
        @Finset.biUnion (Finset V) V (Classical.decEq V) H.edges id ∧
      H.toMultiHypergraph.edges = H.edges :=
  ⟨rfl, rfl⟩

@[simp, grind =] lemma toMultiHypergraph_verts (H : UniformHypergraph r V) :
    H.toMultiHypergraph.verts =
      @Finset.biUnion (Finset V) V (Classical.decEq V) H.edges id :=
  rfl

@[simp, grind =] lemma toMultiHypergraph_edges (H : UniformHypergraph r V) :
    H.toMultiHypergraph.edges = H.edges :=
  rfl

lemma toMultiHypergraph_inc_of_mem {H : UniformHypergraph r V} {e : Finset V} (he : e ∈ H.edges) :
    H.toMultiHypergraph.inc e = e := by
  classical
  change @ite _ (e ∈ H.edges) (Classical.dec _) e ∅ = e
  rw [Subsingleton.elim (Classical.dec _) inferInstance, ite_eq_left_iff.mpr fun h ↦ absurd he h]

theorem isUniform_toMultiHypergraph (H : UniformHypergraph r V) :
    H.toMultiHypergraph.IsUniform r := fun e he ↦ by
  rw [toMultiHypergraph_inc_of_mem he]; exact H.edge_card e he

theorem degree_toMultiHypergraph [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    H.toMultiHypergraph.degree v = H.degree v := by
  rw [MultiHypergraph.degree_def, UniformHypergraph.degree_def]
  congr 1; ext e
  rw [MultiHypergraph.mem_incEdges_iff, UniformHypergraph.mem_incEdges_iff]
  exact ⟨fun ⟨he, hv⟩ ↦ ⟨he, by rwa [toMultiHypergraph_inc_of_mem he] at hv⟩,
    fun ⟨he, hv⟩ ↦ ⟨he, by rwa [toMultiHypergraph_inc_of_mem he]⟩⟩

theorem pairCodegree_toMultiHypergraph [DecidableEq V] (H : UniformHypergraph r V) (u v : V) :
    H.toMultiHypergraph.pairCodegree u v = if u = v then 0 else H.codegree {u, v} := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv,
      H.toMultiHypergraph.pairCodegree_of_ne huv, UniformHypergraph.codegree_def]
    congr 1; ext e
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter]
    exact and_congr_right fun he ↦ by
      rw [toMultiHypergraph_inc_of_mem he, Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem card_verts_toMultiHypergraph_le (H : UniformHypergraph r V) :
    #H.toMultiHypergraph.verts ≤ r * #H.edges := by
  classical
  rw [toMultiHypergraph_verts, Subsingleton.elim (Classical.decEq V) inferInstance]
  calc #(H.edges.biUnion id) ≤ ∑ e ∈ H.edges, #e := Finset.card_biUnion_le
    _ = r * #H.edges := by
        rw [Finset.sum_congr rfl fun e he ↦ H.edge_card e he, Finset.sum_const, smul_eq_mul,
          mul_comm]

/-- Linearity of `H : UniformHypergraph r V` agrees with `Hypergraph.IsLinear` on
`H.toHypergraph`. -/
theorem isLinear_iff_toHypergraph_isLinear {H : UniformHypergraph r V} :
    H.IsLinear ↔ H.toHypergraph.IsLinear :=
  isLinear_toHypergraph_iff.symm

/-- Linearity of `H : UniformHypergraph r V` is equivalent to
`H.toMultiHypergraph.maxPairCodegree ≤ 1`. -/
theorem isLinear_iff_maxPairCodegree_le_one {H : UniformHypergraph r V} :
    H.IsLinear ↔ H.toMultiHypergraph.maxPairCodegree ≤ 1 := by
  classical
  rw [isLinear_iff_card_inter_le_one, MultiHypergraph.maxPairCodegree_le_iff]
  constructor
  · intro h u _ v _
    by_cases huv : u = v
    · subst huv; simp
    · rw [H.toMultiHypergraph.pairCodegree_of_ne huv, Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at he₁ he₂
      by_contra hne
      have hu₁ : u ∈ e₁ := by rw [← toMultiHypergraph_inc_of_mem he₁.1]; exact he₁.2.1
      have hv₁ : v ∈ e₁ := by rw [← toMultiHypergraph_inc_of_mem he₁.1]; exact he₁.2.2
      have hu₂ : u ∈ e₂ := by rw [← toMultiHypergraph_inc_of_mem he₂.1]; exact he₂.2.1
      have hv₂ : v ∈ e₂ := by rw [← toMultiHypergraph_inc_of_mem he₂.1]; exact he₂.2.2
      have hsub : {u, v} ⊆ e₁ ∩ e₂ := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨hu₁, hu₂⟩,
         Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv₁, hv₂⟩)⟩
      have h2 := (Finset.card_pair huv).symm ▸ Finset.card_le_card hsub
      have := h he₁.1 he₂.1 hne; omega
  · intro h e₁ he₁ e₂ he₂ hne
    by_contra hgt; push Not at hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_inter] at hu hv
    have huV : u ∈ H.toMultiHypergraph.verts :=
      H.toMultiHypergraph.inc_subset_verts he₁
        (by rw [toMultiHypergraph_inc_of_mem he₁]; exact hu.1)
    have hvV : v ∈ H.toMultiHypergraph.verts :=
      H.toMultiHypergraph.inc_subset_verts he₁
        (by rw [toMultiHypergraph_inc_of_mem he₁]; exact hv.1)
    have hle := h u huV v hvV
    rw [H.toMultiHypergraph.pairCodegree_of_ne huv] at hle
    have he₁m : e₁ ∈ @Finset.filter (Finset V) (fun e ↦ u ∈ H.toMultiHypergraph.inc e ∧
        v ∈ H.toMultiHypergraph.inc e) (Classical.decPred _) H.toMultiHypergraph.edges := by
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨he₁, by rw [toMultiHypergraph_inc_of_mem he₁]; exact hu.1,
        by rw [toMultiHypergraph_inc_of_mem he₁]; exact hv.1⟩
    have he₂m : e₂ ∈ @Finset.filter (Finset V) (fun e ↦ u ∈ H.toMultiHypergraph.inc e ∧
        v ∈ H.toMultiHypergraph.inc e) (Classical.decPred _) H.toMultiHypergraph.edges := by
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨he₂, by rw [toMultiHypergraph_inc_of_mem he₂]; exact hu.2,
        by rw [toMultiHypergraph_inc_of_mem he₂]; exact hv.2⟩
    have h2 : 2 ≤ #(@Finset.filter (Finset V) (fun e ↦ u ∈ H.toMultiHypergraph.inc e ∧
        v ∈ H.toMultiHypergraph.inc e) (Classical.decPred _) H.toMultiHypergraph.edges) := by
      rw [← Finset.card_pair hne]
      exact Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨he₁m, Finset.singleton_subset_iff.mpr he₂m⟩)
    omega

/-- `k`-cut edge count of `H : UniformHypergraph r V` under `c : V → Fin k`. -/
noncomputable def kCutCard (H : UniformHypergraph r V) (k : ℕ) (c : V → Fin k) : ℕ :=
  H.toMultiHypergraph.kCutCard k c

lemma kCutCard_def (H : UniformHypergraph r V) (k : ℕ) (c : V → Fin k) :
    H.kCutCard k c = H.toMultiHypergraph.kCutCard k c := rfl

/-- Max-`k`-Cut value of `H : UniformHypergraph r V`. -/
noncomputable def maxKCut (H : UniformHypergraph r V) (k : ℕ) : ℕ :=
  H.toMultiHypergraph.maxKCut k

lemma maxKCut_def (H : UniformHypergraph r V) (k : ℕ) :
    H.maxKCut k = H.toMultiHypergraph.maxKCut k := rfl

/-- `k`-cut surplus of `H : UniformHypergraph r V`. -/
noncomputable def surplus (H : UniformHypergraph r V) (k : ℕ) : ℝ :=
  H.toMultiHypergraph.surplus r k

lemma surplus_def (H : UniformHypergraph r V) (k : ℕ) :
    H.surplus k = H.toMultiHypergraph.surplus r k := rfl

/-- **Erdős–Kleitman nonnegativity** for `UniformHypergraph r V` (`0 < k`). -/
theorem surplus_nonneg (H : UniformHypergraph r V) {k : ℕ} (hk : 0 < k) : 0 ≤ H.surplus k :=
  MultiHypergraph.surplus_nonneg H.isUniform_toMultiHypergraph hk

private lemma push_invariance {U W : Type*} [DecidableEq W]
    (H₁ : UniformHypergraph r U) (H₂ : UniformHypergraph r W) (f : U → W)
    (hinj : Set.InjOn f H₁.toMultiHypergraph.verts)
    (hedges : H₂.edges = H₁.edges.image (Finset.image f)) :
    #H₂.edges = #H₁.edges ∧ (∀ {k : ℕ}, 0 < k → H₂.maxKCut k = H₁.maxKCut k) ∧
      (∀ {k : ℕ}, 0 < k → H₂.surplus k = H₁.surplus k) ∧ (H₂.IsLinear ↔ H₁.IsLinear) := by
  classical
  have hsubV : ∀ e ∈ H₁.edges, (e : Set U) ⊆ (H₁.toMultiHypergraph.verts : Set U) :=
    fun e he u hu ↦ by
      rw [Finset.mem_coe, toMultiHypergraph_verts,
        Subsingleton.elim (Classical.decEq U) inferInstance]
      exact Finset.mem_biUnion.mpr ⟨e, he, hu⟩
  have he_inj : Set.InjOn (fun e : Finset U ↦ e.image f) (H₁.edges : Set (Finset U)) :=
    fun e₁ he₁ e₂ he₂ hEq ↦ Finset.coe_injective (Set.InjOn.image_eq_image_iff hinj
      (hsubV e₁ he₁) (hsubV e₂ he₂) |>.mp
        (by simpa only [Finset.coe_image] using congrArg (fun g : Finset W ↦ (g : Set W)) hEq))
  have hcard : #H₂.edges = #H₁.edges := by rw [hedges, Finset.card_image_of_injOn he_inj]
  have hmax : ∀ {k : ℕ}, 0 < k → H₂.maxKCut k = H₁.maxKCut k := fun {k} hk ↦ by
    have hcut_comp : ∀ (c : W → Fin k), H₁.kCutCard k (c ∘ f) = H₂.kCutCard k c := fun c ↦ by
      rw [kCutCard_def, kCutCard_def, MultiHypergraph.kCutCard_def, MultiHypergraph.kCutCard_def]
      refine Finset.card_bij (fun e _ ↦ e.image f) ?_ (fun e₁ h₁ e₂ h₂ hEq ↦
        he_inj (H₁.toMultiHypergraph.kCutEdges_subset_edges k (c ∘ f) h₁)
          (H₁.toMultiHypergraph.kCutEdges_subset_edges k (c ∘ f) h₂) hEq) ?_
      · intro e he; rw [MultiHypergraph.mem_kCutEdges_iff] at he ⊢
        have he2 : e.image f ∈ H₂.edges := hedges ▸ Finset.mem_image_of_mem _ he.1
        refine ⟨he2, fun i ↦ ?_⟩
        obtain ⟨u, hu, hcu⟩ := he.2 i
        rw [toMultiHypergraph_inc_of_mem he.1] at hu
        exact ⟨f u, by rw [toMultiHypergraph_inc_of_mem he2]; exact Finset.mem_image_of_mem f hu,
          hcu⟩
      · intro e₂ he₂; rw [MultiHypergraph.mem_kCutEdges_iff] at he₂
        have he2' : e₂ ∈ H₁.edges.image (Finset.image f) := hedges ▸ he₂.1
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he2'
        refine ⟨e₁, MultiHypergraph.mem_kCutEdges_iff.mpr ⟨he₁, fun i ↦ ?_⟩, rfl⟩
        obtain ⟨w, hw, hcw⟩ := he₂.2 i
        rw [toMultiHypergraph_inc_of_mem he₂.1, Finset.mem_image] at hw
        rcases hw with ⟨u, hu, rfl⟩
        exact ⟨u, by rw [toMultiHypergraph_inc_of_mem he₁]; exact hu, hcw⟩
    refine le_antisymm ?_ ?_
    · rw [maxKCut_def, MultiHypergraph.maxKCut_le_iff _ hk]
      intro c; rw [← kCutCard_def, ← hcut_comp c, kCutCard_def]
      exact H₁.toMultiHypergraph.kCutCard_le_maxKCut k (c ∘ f)
    · rw [maxKCut_def, MultiHypergraph.maxKCut_le_iff _ hk]
      intro c₁
      let c₂ : W → Fin k := fun w ↦
        if hw : ∃ u ∈ H₁.toMultiHypergraph.verts, f u = w then c₁ hw.choose else ⟨0, hk⟩
      have hc2_eq : ∀ u ∈ H₁.toMultiHypergraph.verts, c₂ (f u) = c₁ u := fun u hu ↦ by
        have hw : ∃ u' ∈ H₁.toMultiHypergraph.verts, f u' = f u := ⟨u, hu, rfl⟩
        simp only [c₂, hw, ↓reduceDIte]
        exact congrArg c₁ (hinj hw.choose_spec.1 hu hw.choose_spec.2)
      have hcongr : H₁.kCutCard k (c₂ ∘ f) = H₁.kCutCard k c₁ :=
        H₁.toMultiHypergraph.kCutCard_congr_on_verts fun u hu ↦ hc2_eq u hu
      rw [← kCutCard_def, ← hcongr, hcut_comp c₂, kCutCard_def]
      exact H₂.toMultiHypergraph.kCutCard_le_maxKCut k c₂
  have hsurp : ∀ {k : ℕ}, 0 < k → H₂.surplus k = H₁.surplus k := fun {k} hk ↦ by
    rw [surplus_def, surplus_def, MultiHypergraph.surplus_def, MultiHypergraph.surplus_def,
      ← maxKCut_def, ← maxKCut_def, hmax hk, toMultiHypergraph_edges, toMultiHypergraph_edges,
      hcard]
  have hinter_eq : ∀ {e₁ e₂ : Finset U}, e₁ ∈ H₁.edges → e₂ ∈ H₁.edges →
      (e₁ ∩ e₂).image f = (e₁.image f) ∩ (e₂.image f) := fun he₁ he₂ ↦ by
    ext w; simp only [Finset.mem_image, Finset.mem_inter]
    refine ⟨fun ⟨u, ⟨hu1, hu2⟩, hw⟩ ↦ ⟨⟨u, hu1, hw⟩, ⟨u, hu2, hw⟩⟩, ?_⟩
    rintro ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
    have hu_eq := hinj (hsubV _ he₁ hu₁) (hsubV _ he₂ hu₂) (h1.trans h2.symm)
    exact ⟨u₁, ⟨hu₁, hu_eq ▸ hu₂⟩, h1⟩
  have hlin : H₂.IsLinear ↔ H₁.IsLinear := by
    rw [isLinear_iff_card_inter_le_one, isLinear_iff_card_inter_le_one]; constructor
    · intro h e₁ he₁ e₂ he₂ hne
      have hi1 : e₁.image f ∈ H₂.edges := hedges ▸ Finset.mem_image_of_mem _ he₁
      have hi2 : e₂.image f ∈ H₂.edges := hedges ▸ Finset.mem_image_of_mem _ he₂
      have himg_ne : e₁.image f ≠ e₂.image f := fun hEq ↦ hne (he_inj he₁ he₂ hEq)
      have hinj_inter : Set.InjOn f (e₁ ∩ e₂ : Finset U) := hinj.mono (Finset.coe_subset.mpr
        (Finset.inter_subset_left.trans fun u hu ↦ hsubV e₁ he₁ hu))
      rw [← Finset.card_image_of_injOn hinj_inter, hinter_eq he₁ he₂]
      exact h hi1 hi2 himg_ne
    · intro h f₁ hf₁ f₂ hf₂ hne
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp (hedges ▸ hf₁)
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp (hedges ▸ hf₂)
      have hene : e₁ ≠ e₂ := fun hEq ↦ hne (congrArg (Finset.image f) hEq)
      have hinj_inter : Set.InjOn f (e₁ ∩ e₂ : Finset U) := hinj.mono (Finset.coe_subset.mpr
        (Finset.inter_subset_left.trans fun u hu ↦ hsubV e₁ he₁ hu))
      rw [← hinter_eq he₁ he₂, Finset.card_image_of_injOn hinj_inter]
      exact h he₁ he₂ hene
  exact ⟨hcard, hmax, hsurp, hlin⟩

/-- Restrict a uniform hypergraph `H : UniformHypergraph r V` to its non-isolated vertex subtype
`H.toMultiHypergraph.verts`. -/
noncomputable def restrictVerts (H : UniformHypergraph r V) :
    UniformHypergraph r H.toMultiHypergraph.verts where
  edges := @Finset.image (Finset V) (Finset H.toMultiHypergraph.verts) (Classical.decEq _)
    (fun e ↦ @Finset.filter H.toMultiHypergraph.verts (fun x ↦ x.val ∈ e)
      (Classical.decPred _) Finset.univ)
    H.edges
  edge_card e he := by
    classical
    rw [Subsingleton.elim (Classical.decEq _) inferInstance, Finset.mem_image] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    have hsub : e₀ ⊆ H.toMultiHypergraph.verts := fun v hv ↦ by
      rw [toMultiHypergraph_verts, Subsingleton.elim (Classical.decEq V) inferInstance,
        Finset.mem_biUnion]
      exact ⟨e₀, he₀, hv⟩
    have hbij : #(@Finset.filter H.toMultiHypergraph.verts (fun x ↦ x.val ∈ e₀)
        (Classical.decPred _) Finset.univ) = #e₀ :=
      Finset.card_bij (fun x _ ↦ x.val)
        (fun _ hx ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx |>.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun v hv ↦ ⟨⟨v, hsub hv⟩,
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    exact hbij.trans (H.edge_card e₀ he₀)

theorem restrictVerts_invariants (H : UniformHypergraph r V) :
    #H.restrictVerts.edges = #H.edges ∧
      (∀ {k : ℕ}, 0 < k → H.restrictVerts.maxKCut k = H.maxKCut k) ∧
      (∀ {k : ℕ}, 0 < k → H.restrictVerts.surplus k = H.surplus k) ∧
      (H.restrictVerts.IsLinear ↔ H.IsLinear) := by
  classical
  have hinges : H.edges = H.restrictVerts.edges.image (Finset.image Subtype.val) := by
    ext e
    rw [Finset.mem_image]
    constructor
    · intro he
      let e' : Finset H.toMultiHypergraph.verts := Finset.univ.filter fun x ↦ x.val ∈ e
      have he'_mem : e' ∈ H.restrictVerts.edges := by
        change e' ∈ @Finset.image (Finset V) (Finset H.toMultiHypergraph.verts)
          (Classical.decEq _) _ H.edges
        rw [Subsingleton.elim (Classical.decEq _) inferInstance, Finset.mem_image]
        refine ⟨e, he, ?_⟩
        ext x
        simp only [e', Finset.mem_filter, Finset.mem_univ, true_and,
          @Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨e', he'_mem, ?_⟩
      ext v
      simp only [Finset.mem_image, e', Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      refine ⟨fun ⟨_, _, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨v, ?_, hv, rfl⟩⟩
      rw [toMultiHypergraph_verts, Subsingleton.elim (Classical.decEq V) inferInstance,
        Finset.mem_biUnion]
      exact ⟨e, he, hv⟩
    · rintro ⟨e', he', rfl⟩
      change e' ∈ @Finset.image (Finset V) (Finset H.toMultiHypergraph.verts)
        (Classical.decEq _) _ H.edges at he'
      rw [Subsingleton.elim (Classical.decEq _) inferInstance, Finset.mem_image] at he'
      rcases he' with ⟨e₀, he₀, rfl⟩
      have heq : (@Finset.filter H.toMultiHypergraph.verts (fun x ↦ x.val ∈ e₀)
          (Classical.decPred _) Finset.univ).image Subtype.val = e₀ := by
        ext v; simp only [Finset.mem_image, @Finset.mem_filter _ _ (Classical.decPred _),
          Finset.mem_univ, true_and, Subtype.exists]
        refine ⟨fun ⟨_, _, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨v, ?_, hv, rfl⟩⟩
        rw [toMultiHypergraph_verts, Subsingleton.elim (Classical.decEq V) inferInstance,
          Finset.mem_biUnion]
        exact ⟨e₀, he₀, hv⟩
      rwa [heq]
  have h := push_invariance H.restrictVerts H Subtype.val
    (fun _ _ _ _ hEq ↦ Subtype.ext hEq) hinges
  exact ⟨h.1.symm, fun hk ↦ (h.2.1 hk).symm, fun hk ↦ (h.2.2.1 hk).symm, h.2.2.2.symm⟩

/-- **Conlon–Fox–Kwan–Sudakov (2019) Hypergraph Max-`k`-Cut Surplus Conjecture**:
for every `r ≥ 3` and `2 ≤ k ≤ r` with `(r, k) ≠ (3, 2)`, there exists `C > 0` such that every
`r`-uniform hypergraph `H` satisfies `C * (#H.edges : ℝ) ^ ((2 : ℝ) / 3) ≤ H.surplus k`. -/
def CFKSCutSurplusConjecture : Prop :=
  ∀ r ≥ 3, ∀ k, 2 ≤ k → k ≤ r → ¬(r = 3 ∧ k = 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} (H : UniformHypergraph r V),
      C * (#H.edges : ℝ) ^ ((2 : ℝ) / 3) ≤ H.surplus k

lemma cfksCutSurplusConjecture_def :
    CFKSCutSurplusConjecture ↔
      ∀ r ≥ 3, ∀ k, 2 ≤ k → k ≤ r → ¬(r = 3 ∧ k = 2) →
        ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} (H : UniformHypergraph r V),
          C * (#H.edges : ℝ) ^ ((2 : ℝ) / 3) ≤ H.surplus k := Iff.rfl

/-- **Linear Hypergraph Max-`k`-Cut Surplus Conjecture**: for every `r ≥ 3` and `2 ≤ k ≤ r` with
`(r, k) ≠ (3, 2)`, there exists `C > 0` such that every linear `r`-uniform hypergraph `H` satisfies
`C * (#H.edges : ℝ) ^ ((3 : ℝ) / 4) ≤ H.surplus k`. -/
def LinearCutSurplusConjecture : Prop :=
  ∀ r ≥ 3, ∀ k, 2 ≤ k → k ≤ r → ¬(r = 3 ∧ k = 2) →
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} (H : UniformHypergraph r V),
      H.IsLinear → C * (#H.edges : ℝ) ^ ((3 : ℝ) / 4) ≤ H.surplus k

lemma linearCutSurplusConjecture_def :
    LinearCutSurplusConjecture ↔
      ∀ r ≥ 3, ∀ k, 2 ≤ k → k ≤ r → ¬(r = 3 ∧ k = 2) →
        ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} (H : UniformHypergraph r V),
          H.IsLinear → C * (#H.edges : ℝ) ^ ((3 : ℝ) / 4) ≤ H.surplus k := Iff.rfl

private lemma exists_fin_relabeling {r k : ℕ} (hk : 0 < k) {V : Type*}
    (H : UniformHypergraph r V) :
    ∃ (n : ℕ) (H' : UniformHypergraph r (Fin n)),
      #H'.edges = #H.edges ∧ H'.surplus k = H.surplus k ∧ (H'.IsLinear ↔ H.IsLinear) := by
  classical
  let e : H.toMultiHypergraph.verts ≃ Fin #H.toMultiHypergraph.verts :=
    H.toMultiHypergraph.verts.equivFin
  let H₀ := H.restrictVerts
  let H' := H₀.mapEquiv e
  have h0 := H.restrictVerts_invariants
  have he_edges : H'.edges = H₀.edges.image (Finset.image e) := by
    ext f; rw [mem_mapEquiv_edges_iff, Finset.mem_image]
    constructor
    · intro hf
      refine ⟨f.map e.symm.toEmbedding, hf, ?_⟩
      ext y; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hay⟩ ↦
          (show b = y by rw [← hay, ← hab, e.apply_symm_apply]) ▸ hb,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    · rintro ⟨g, hg, rfl⟩
      convert hg using 1
      ext x; simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hax⟩ ↦
          (show b = x by rw [← hax, ← hab, e.symm_apply_apply]) ▸ hb,
        fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  have hpush := push_invariance H₀ H' e (e.injective.injOn) he_edges
  exact ⟨#H.toMultiHypergraph.verts, H', hpush.1.trans h0.1,
    (hpush.2.2.1 hk).trans (h0.2.2.1 hk), hpush.2.2.2.trans h0.2.2.2⟩

private lemma mapEquiv_ulift_edges.{u} {r n : ℕ} (H : UniformHypergraph r (Fin n)) :
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    (H.mapEquiv e).edges = H.edges.image (Finset.image e) := by
  classical
  intro e
  ext f; rw [mem_mapEquiv_edges_iff, Finset.mem_image]
  constructor
  · intro hf
    refine ⟨f.map e.symm.toEmbedding, hf, ?_⟩
    ext y; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hay⟩ ↦
        (show b = y by rw [← hay, ← hab, e.apply_symm_apply]) ▸ hb,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  · rintro ⟨g, hg, rfl⟩
    convert hg using 1
    ext x; simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hax⟩ ↦
        (show b = x by rw [← hax, ← hab, e.symm_apply_apply]) ▸ hb,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

/-- Equivalence of `CFKSCutSurplusConjecture` with quantification over `Fin n`. -/
theorem cfksCutSurplusConjecture_iff_fin :
    CFKSCutSurplusConjecture ↔
      ∀ r ≥ 3, ∀ k, 2 ≤ k → k ≤ r → ¬(r = 3 ∧ k = 2) →
        ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
          C * (#H.edges : ℝ) ^ ((2 : ℝ) / 3) ≤ H.surplus k := by
  refine ⟨fun h r hr k hk hkr hne ↦ let ⟨C, hC, hb⟩ := h r hr k hk hkr hne
    ⟨C, hC, fun n H ↦ hb H⟩, fun h r hr k hk hkr hne ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := h r hr k hk hkr hne
  refine ⟨C, hC, fun {V} H ↦ ?_⟩
  obtain ⟨n, H', he, hs, _⟩ := exists_fin_relabeling (by omega : 0 < k) H
  rw [← he, ← hs]; exact hb n H'

/-- Universe-polymorphic equivalence of `CFKSCutSurplusConjecture`. -/
theorem cfksCutSurplusConjecture_iff_forall_type.{u} :
    CFKSCutSurplusConjecture ↔
      ∀ r ≥ 3, ∀ k, 2 ≤ k → k ≤ r → ¬(r = 3 ∧ k = 2) →
        ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} (H : UniformHypergraph r V),
          C * (#H.edges : ℝ) ^ ((2 : ℝ) / 3) ≤ H.surplus k := by
  rw [cfksCutSurplusConjecture_iff_fin]
  refine ⟨fun h r hr k hk hkr hne ↦ ?_, fun h r hr k hk hkr hne ↦ ?_⟩
  · obtain ⟨C, hC, hb⟩ := h r hr k hk hkr hne
    refine ⟨C, hC, fun {V} H ↦ ?_⟩
    obtain ⟨n, H', he, hs, _⟩ := exists_fin_relabeling (by omega : 0 < k) H
    rw [← he, ← hs]; exact hb n H'
  · obtain ⟨C, hC, hb⟩ := h r hr k hk hkr hne
    refine ⟨C, hC, fun n H ↦ ?_⟩
    classical
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let H' : UniformHypergraph r (ULift.{u} (Fin n)) := H.mapEquiv e
    have hp := push_invariance H H' e (e.injective.injOn) (mapEquiv_ulift_edges H)
    rw [← hp.1, ← hp.2.2.1 (by omega : 0 < k)]; exact hb H'

/-- Equivalence of `LinearCutSurplusConjecture` with quantification over `Fin n`. -/
theorem linearCutSurplusConjecture_iff_fin :
    LinearCutSurplusConjecture ↔
      ∀ r ≥ 3, ∀ k, 2 ≤ k → k ≤ r → ¬(r = 3 ∧ k = 2) →
        ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
          H.IsLinear → C * (#H.edges : ℝ) ^ ((3 : ℝ) / 4) ≤ H.surplus k := by
  refine ⟨fun h r hr k hk hkr hne ↦ let ⟨C, hC, hb⟩ := h r hr k hk hkr hne
    ⟨C, hC, fun n H hlin ↦ hb H hlin⟩, fun h r hr k hk hkr hne ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := h r hr k hk hkr hne
  refine ⟨C, hC, fun {V} H hlin ↦ ?_⟩
  obtain ⟨n, H', he, hs, hl⟩ := exists_fin_relabeling (by omega : 0 < k) H
  rw [← he, ← hs]; exact hb n H' (hl.mpr hlin)

/-- Universe-polymorphic equivalence of `LinearCutSurplusConjecture`. -/
theorem linearCutSurplusConjecture_iff_forall_type.{u} :
    LinearCutSurplusConjecture ↔
      ∀ r ≥ 3, ∀ k, 2 ≤ k → k ≤ r → ¬(r = 3 ∧ k = 2) →
        ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} (H : UniformHypergraph r V),
          H.IsLinear → C * (#H.edges : ℝ) ^ ((3 : ℝ) / 4) ≤ H.surplus k := by
  rw [linearCutSurplusConjecture_iff_fin]
  refine ⟨fun h r hr k hk hkr hne ↦ ?_, fun h r hr k hk hkr hne ↦ ?_⟩
  · obtain ⟨C, hC, hb⟩ := h r hr k hk hkr hne
    refine ⟨C, hC, fun {V} H hlin ↦ ?_⟩
    obtain ⟨n, H', he, hs, hl⟩ := exists_fin_relabeling (by omega : 0 < k) H
    rw [← he, ← hs]; exact hb n H' (hl.mpr hlin)
  · obtain ⟨C, hC, hb⟩ := h r hr k hk hkr hne
    refine ⟨C, hC, fun n H hlin ↦ ?_⟩
    classical
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let H' : UniformHypergraph r (ULift.{u} (Fin n)) := H.mapEquiv e
    have hp := push_invariance H H' e (e.injective.injOn) (mapEquiv_ulift_edges H)
    rw [← hp.1, ← hp.2.2.1 (by omega : 0 < k)]; exact hb H' (hp.2.2.2.mpr hlin)

end BridgeAndConjectures

end TauCeti.UniformHypergraph

/-! ### Concrete `[Nontrivial]` Witnesses on `Fin 3` and `Fin 4` -/

namespace MultiHypergraph

section Witnesses

/-- The complete graph `K_3` as a `2`-uniform multi-hypergraph on `Fin 3`. -/
noncomputable def completeGraphThree : MultiHypergraph (Fin 3) (Finset (Fin 3)) :=
  (TauCeti.UniformHypergraph.complete 2 (Fin 3)).toMultiHypergraph

/-- The complete `3`-uniform hypergraph `K_3^{(3)}` on `Fin 3` (single spanning triple). -/
noncomputable def completeTripleFin3 : MultiHypergraph (Fin 3) (Finset (Fin 3)) :=
  (TauCeti.UniformHypergraph.complete 3 (Fin 3)).toMultiHypergraph

/-- The complete `3`-uniform hypergraph `K_4^{(3)}` on `Fin 4` (four triples). -/
noncomputable def completeTripleFin4 : MultiHypergraph (Fin 4) (Finset (Fin 4)) :=
  (TauCeti.UniformHypergraph.complete 3 (Fin 4)).toMultiHypergraph

private lemma card_complete_toMultiHypergraph_edges {r n : ℕ} :
    #(TauCeti.UniformHypergraph.complete r (Fin n)).toMultiHypergraph.edges = n.choose r := by
  rw [TauCeti.UniformHypergraph.toMultiHypergraph_edges,
    TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]

/-- Concrete witnesses on `Fin 3` and `Fin 4` verifying exact `maxKCut`, `surplus`,
`adjMatrix.cutSurplus`, `IsLinear` separation, and isolated-vertex deletion invariance. -/
theorem exists_maxCut_witnesses :
    completeGraphThree.maxKCut 2 = 2 ∧
      completeGraphThree.surplus 2 2 = 1 / 2 ∧
      completeGraphThree.adjMatrix.cutSurplus = 1 ∧
      (TauCeti.UniformHypergraph.complete 2 (Fin 3)).IsLinear ∧
      completeTripleFin3.maxKCut 2 = 1 ∧
      completeTripleFin3.surplus 3 2 = 1 / 4 ∧
      completeTripleFin3.maxKCut 3 = 1 ∧
      completeTripleFin3.surplus 3 3 = 7 / 9 ∧
      #(completeTripleFin3.underlying 2).edges = 3 ∧
      (completeTripleFin3.underlying 2).maxKCut 2 = 2 ∧
      (completeTripleFin3.underlying 2).surplus 2 2 = 1 / 2 ∧
      completeTripleFin4.maxKCut 2 = 4 ∧
      completeTripleFin4.surplus 3 2 = 1 ∧
      completeTripleFin4.maxKCut 3 = 2 ∧
      completeTripleFin4.surplus 3 3 = 10 / 9 ∧
      ¬ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).IsLinear ∧
      #TauCeti.UniformHypergraph.singleEdgeFin3.toMultiHypergraph.verts = 2 ∧
      TauCeti.UniformHypergraph.singleEdgeFin3.surplus 2 = 1 / 2 := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> decide
  have hne1 : ∀ x : Fin 2, x ≠ x + 1 := by decide
  have hK3_max : completeGraphThree.maxKCut 2 = 2 := by
    refine le_antisymm ((completeGraphThree.maxKCut_le_iff (by decide)).mpr fun c ↦ ?_) ?_
    · have h01 : c 0 = c 1 ∨ c 0 = c 2 ∨ c 1 = c 2 := by
        rcases hfin2 (c 0) with h0 | h0 <;> rcases hfin2 (c 1) with h1 | h1 <;>
          rcases hfin2 (c 2) with h2 | h2 <;> simp [h0, h1, h2]
      have hex : ∃ e ∈ completeGraphThree.edges, e ∉ completeGraphThree.kCutEdges 2 c := by
        rcases h01 with h | h | h
        · refine ⟨{0, 1}, by simp [completeGraphThree], fun hm ↦ ?_⟩
          obtain ⟨v, hv, hcv⟩ := (mem_kCutEdges_iff.mp hm).2 (c 0 + 1)
          dsimp only [completeGraphThree] at hv
          rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem (by simp),
            Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact hne1 _ hcv
          · rw [← h] at hcv; exact hne1 _ hcv
        · refine ⟨{0, 2}, by simp [completeGraphThree], fun hm ↦ ?_⟩
          obtain ⟨v, hv, hcv⟩ := (mem_kCutEdges_iff.mp hm).2 (c 0 + 1)
          dsimp only [completeGraphThree] at hv
          rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem (by simp),
            Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact hne1 _ hcv
          · rw [← h] at hcv; exact hne1 _ hcv
        · refine ⟨{1, 2}, by simp [completeGraphThree], fun hm ↦ ?_⟩
          obtain ⟨v, hv, hcv⟩ := (mem_kCutEdges_iff.mp hm).2 (c 1 + 1)
          dsimp only [completeGraphThree] at hv
          rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem (by simp),
            Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact hne1 _ hcv
          · rw [← h] at hcv; exact hne1 _ hcv
      rcases hex with ⟨e, he, hnot⟩
      have hsub : completeGraphThree.kCutEdges 2 c ⊆ completeGraphThree.edges.erase e :=
        Finset.subset_iff.mpr fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hEq ↦ hnot (hEq ▸ hx),
            completeGraphThree.kCutEdges_subset_edges 2 c hx⟩
      have hcard : #completeGraphThree.edges = 3 := by
        simpa [completeGraphThree] using card_complete_toMultiHypergraph_edges (r := 2) (n := 3)
      calc completeGraphThree.kCutCard 2 c ≤ #(completeGraphThree.edges.erase e) :=
            Finset.card_le_card hsub
        _ = 2 := by rw [Finset.card_erase_of_mem he, hcard]
    · let c : Fin 3 → Fin 2 := ![0, 0, 1]
      have hc : completeGraphThree.kCutCard 2 c ≥ 2 := by
        have h02 : ({0, 2} : Finset (Fin 3)) ∈ completeGraphThree.kCutEdges 2 c := by
          refine mem_kCutEdges_iff.mpr ⟨by simp [completeGraphThree], fun i ↦ ?_⟩
          dsimp only [completeGraphThree]
          rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem (by simp)]
          fin_cases i
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
        have h12 : ({1, 2} : Finset (Fin 3)) ∈ completeGraphThree.kCutEdges 2 c := by
          refine mem_kCutEdges_iff.mpr ⟨by simp [completeGraphThree], fun i ↦ ?_⟩
          dsimp only [completeGraphThree]
          rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem (by simp)]
          fin_cases i
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
        have hpair : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide
        calc 2 = #({({0, 2} : Finset (Fin 3)), {1, 2}} : Finset _) := (Finset.card_pair hpair).symm
          _ ≤ completeGraphThree.kCutCard 2 c := Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨h02, Finset.singleton_subset_iff.mpr h12⟩)
      exact hc.trans (completeGraphThree.kCutCard_le_maxKCut 2 c)
  have hK3_surp : completeGraphThree.surplus 2 2 = 1 / 2 := by
    rw [surplus_def, hK3_max, show #completeGraphThree.edges = 3 from by
      simpa [completeGraphThree] using card_complete_toMultiHypergraph_edges (r := 2) (n := 3)]
    simp [Nat.stirlingSecond]; norm_num
  have hK3_adj : completeGraphThree.adjMatrix.cutSurplus = 1 := by
    have hU : completeGraphThree.IsUniform 2 :=
      TauCeti.UniformHypergraph.isUniform_toMultiHypergraph _
    rw [cutSurplus_adjMatrix hU, hK3_surp]; norm_num
  have hK3_lin : (TauCeti.UniformHypergraph.complete 2 (Fin 3)).IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one]
    intro e₁ he₁ e₂ he₂ hne
    rw [TauCeti.UniformHypergraph.mem_edges_complete] at he₁ he₂
    revert e₁ he₁ e₂ he₂ hne; decide
  have hK33_max2 : completeTripleFin3.maxKCut 2 = 1 := by
    refine le_antisymm ?_ ?_
    · exact (completeTripleFin3.maxKCut_le_card_edges 2).trans_eq (by
        simpa [completeTripleFin3] using card_complete_toMultiHypergraph_edges (r := 3) (n := 3))
    · let c : Fin 3 → Fin 2 := ![0, 0, 1]
      have hmem : ({0, 1, 2} : Finset (Fin 3)) ∈ completeTripleFin3.kCutEdges 2 c := by
        refine mem_kCutEdges_iff.mpr ⟨by simp [completeTripleFin3], fun i ↦ ?_⟩
        dsimp only [completeTripleFin3]
        rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem (by simp)]
        fin_cases i
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
      exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hmem⟩)).trans
        (completeTripleFin3.kCutCard_le_maxKCut 2 c)
  have hK33_surp2 : completeTripleFin3.surplus 3 2 = 1 / 4 := by
    rw [surplus_def, hK33_max2, show #completeTripleFin3.edges = 1 from by
      simpa [completeTripleFin3] using card_complete_toMultiHypergraph_edges (r := 3) (n := 3)]
    simp [Nat.stirlingSecond]; norm_num
  have hK33_max3 : completeTripleFin3.maxKCut 3 = 1 := by
    refine le_antisymm ((completeTripleFin3.maxKCut_le_card_edges 3).trans_eq (by
      simpa [completeTripleFin3] using card_complete_toMultiHypergraph_edges (r := 3) (n := 3))) ?_
    let c : Fin 3 → Fin 3 := id
    have hmem : ({0, 1, 2} : Finset (Fin 3)) ∈ completeTripleFin3.kCutEdges 3 c := by
      refine mem_kCutEdges_iff.mpr ⟨by simp [completeTripleFin3], fun i ↦ ?_⟩
      dsimp only [completeTripleFin3]
      rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem (by simp)]
      exact ⟨i, Finset.mem_univ i, rfl⟩
    exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hmem⟩)).trans
      (completeTripleFin3.kCutCard_le_maxKCut 3 c)
  have hK33_surp3 : completeTripleFin3.surplus 3 3 = 7 / 9 := by
    rw [surplus_def, hK33_max3, show #completeTripleFin3.edges = 1 from by
      simpa [completeTripleFin3] using card_complete_toMultiHypergraph_edges (r := 3) (n := 3)]
    simp [Nat.stirlingSecond]; norm_num
  have hU_edges : #(completeTripleFin3.underlying 2).edges = 3 := by
    dsimp only [completeTripleFin3]
    rw [card_edges_underlying_of_isUniform
      (TauCeti.UniformHypergraph.isUniform_toMultiHypergraph _) 2,
      show #(TauCeti.UniformHypergraph.complete 3 (Fin 3)).toMultiHypergraph.edges = 1 from
        card_complete_toMultiHypergraph_edges (r := 3) (n := 3)]
    decide
  have hU_max2 : (completeTripleFin3.underlying 2).maxKCut 2 = 2 := by
    refine le_antisymm (((completeTripleFin3.underlying 2).maxKCut_le_iff (by decide)).mpr
      fun c ↦ ?_) ?_
    · have h01 : c 0 = c 1 ∨ c 0 = c 2 ∨ c 1 = c 2 := by
        rcases hfin2 (c 0) with h0 | h0 <;> rcases hfin2 (c 1) with h1 | h1 <;>
          rcases hfin2 (c 2) with h2 | h2 <;> simp [h0, h1, h2]
      have he0 : ({0, 1, 2} : Finset (Fin 3)) ∈ completeTripleFin3.edges := by
        simp [completeTripleFin3]
      have hinc0 : completeTripleFin3.inc ({0, 1, 2} : Finset (Fin 3)) = {0, 1, 2} := by
        dsimp only [completeTripleFin3]
        exact TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem he0
      have hex : ∃ p ∈ (completeTripleFin3.underlying 2).edges,
          p ∉ (completeTripleFin3.underlying 2).kCutEdges 2 c := by
        rcases h01 with h | h | h
        · refine ⟨({0, 1, 2}, {0, 1}), mem_underlying_edges_iff.mpr
            ⟨he0, by rw [hinc0]; decide, by decide⟩, fun hm ↦ ?_⟩
          obtain ⟨v, hv, hcv⟩ := (mem_kCutEdges_iff.mp hm).2 (c 0 + 1)
          rw [underlying_inc_of_mem (kCutEdges_subset_edges _ _ _ hm),
            Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact hne1 _ hcv
          · rw [← h] at hcv; exact hne1 _ hcv
        · refine ⟨({0, 1, 2}, {0, 2}), mem_underlying_edges_iff.mpr
            ⟨he0, by rw [hinc0]; decide, by decide⟩, fun hm ↦ ?_⟩
          obtain ⟨v, hv, hcv⟩ := (mem_kCutEdges_iff.mp hm).2 (c 0 + 1)
          rw [underlying_inc_of_mem (kCutEdges_subset_edges _ _ _ hm),
            Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact hne1 _ hcv
          · rw [← h] at hcv; exact hne1 _ hcv
        · refine ⟨({0, 1, 2}, {1, 2}), mem_underlying_edges_iff.mpr
            ⟨he0, by rw [hinc0]; decide, by decide⟩, fun hm ↦ ?_⟩
          obtain ⟨v, hv, hcv⟩ := (mem_kCutEdges_iff.mp hm).2 (c 1 + 1)
          rw [underlying_inc_of_mem (kCutEdges_subset_edges _ _ _ hm),
            Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact hne1 _ hcv
          · rw [← h] at hcv; exact hne1 _ hcv
      rcases hex with ⟨p, hp, hnot⟩
      calc (completeTripleFin3.underlying 2).kCutCard 2 c
          ≤ #((completeTripleFin3.underlying 2).edges.erase p) := Finset.card_le_card
            (Finset.subset_iff.mpr fun x hx ↦ Finset.mem_erase.mpr
              ⟨fun hEq ↦ hnot (hEq ▸ hx),
                (completeTripleFin3.underlying 2).kCutEdges_subset_edges 2 c hx⟩)
        _ = 2 := by rw [Finset.card_erase_of_mem hp, hU_edges]
    · let c : Fin 3 → Fin 2 := ![0, 0, 1]
      have he0 : ({0, 1, 2} : Finset (Fin 3)) ∈ completeTripleFin3.edges := by
        simp [completeTripleFin3]
      have hinc0 : completeTripleFin3.inc ({0, 1, 2} : Finset (Fin 3)) = {0, 1, 2} := by
        dsimp only [completeTripleFin3]
        exact TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem he0
      have hm1 : (({0, 1, 2} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3))) ∈
          (completeTripleFin3.underlying 2).kCutEdges 2 c := by
        have hp : (({0, 1, 2} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3))) ∈
            (completeTripleFin3.underlying 2).edges := mem_underlying_edges_iff.mpr
          ⟨he0, by rw [hinc0]; decide, by decide⟩
        refine mem_kCutEdges_iff.mpr ⟨hp, fun i ↦ ?_⟩
        fin_cases i
        · exact ⟨0, by rw [underlying_inc_of_mem hp]; decide, by decide⟩
        · exact ⟨2, by rw [underlying_inc_of_mem hp]; decide, by decide⟩
      have hm2 : (({0, 1, 2} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))) ∈
          (completeTripleFin3.underlying 2).kCutEdges 2 c := by
        have hp : (({0, 1, 2} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))) ∈
            (completeTripleFin3.underlying 2).edges := mem_underlying_edges_iff.mpr
          ⟨he0, by rw [hinc0]; decide, by decide⟩
        refine mem_kCutEdges_iff.mpr ⟨hp, fun i ↦ ?_⟩
        fin_cases i
        · exact ⟨1, by rw [underlying_inc_of_mem hp]; decide, by decide⟩
        · exact ⟨2, by rw [underlying_inc_of_mem hp]; decide, by decide⟩
      have hne : (({0, 1, 2} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3))) ≠
          (({0, 1, 2} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))) := by decide
      have hle : 2 ≤ (completeTripleFin3.underlying 2).kCutCard 2 c := by
        calc 2 = #({(({0, 1, 2} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3))),
              ({0, 1, 2}, {1, 2})} : Finset _) := (Finset.card_pair hne).symm
          _ ≤ (completeTripleFin3.underlying 2).kCutCard 2 c := Finset.card_le_card
              (Finset.insert_subset_iff.mpr ⟨hm1, Finset.singleton_subset_iff.mpr hm2⟩)
      exact hle.trans ((completeTripleFin3.underlying 2).kCutCard_le_maxKCut 2 c)
  have hU_surp2 : (completeTripleFin3.underlying 2).surplus 2 2 = 1 / 2 := by
    rw [surplus_def, hU_max2, hU_edges]; simp [Nat.stirlingSecond]; norm_num
  have hK43_edges : #completeTripleFin4.edges = 4 := by
    simpa [completeTripleFin4] using card_complete_toMultiHypergraph_edges (r := 3) (n := 4)
  have hK43_max2 : completeTripleFin4.maxKCut 2 = 4 := by
    refine le_antisymm ((completeTripleFin4.maxKCut_le_card_edges 2).trans_eq hK43_edges) ?_
    let c : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    have hall : completeTripleFin4.kCutEdges 2 c = completeTripleFin4.edges := by
      ext e; simp only [mem_kCutEdges_iff, and_iff_left_iff_imp]
      intro he; have he' : e ∈ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).edges := he
      rw [TauCeti.UniformHypergraph.mem_edges_complete] at he'
      intro i; dsimp only [completeTripleFin4]
      rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem he]
      change ∃ v ∈ e, ![0, 0, 1, 1] v = i
      clear he; revert e he' i; decide
    have hc : completeTripleFin4.kCutCard 2 c = 4 := by rw [kCutCard_def, hall, hK43_edges]
    exact hc.symm.le.trans (completeTripleFin4.kCutCard_le_maxKCut 2 c)
  have hK43_surp2 : completeTripleFin4.surplus 3 2 = 1 := by
    rw [surplus_def, hK43_max2, hK43_edges]; simp [Nat.stirlingSecond]; norm_num
  have hK43_max3 : completeTripleFin4.maxKCut 3 = 2 := by
    refine le_antisymm ((completeTripleFin4.maxKCut_le_iff (by decide)).mpr fun c ↦ ?_) ?_
    · by_contra hgt; push Not at hgt
      have hnot_inj : ¬ Function.Injective c := fun hinj ↦ by
        have := Fintype.card_le_of_injective c hinj; simp at this
      rw [Function.not_injective_iff] at hnot_inj
      rcases hnot_inj with ⟨u, v, huv_c, huv_ne⟩
      have hex2 : ∃ e₁ e₂ : Finset (Fin 4), e₁ ≠ e₂ ∧ e₁ ∈ completeTripleFin4.edges ∧
          e₂ ∈ completeTripleFin4.edges ∧ {u, v} ⊆ e₁ ∧ {u, v} ⊆ e₂ := by
        simp only [completeTripleFin4, TauCeti.UniformHypergraph.toMultiHypergraph_edges,
          TauCeti.UniformHypergraph.mem_edges_complete]
        clear huv_c hgt; revert u v huv_ne; decide
      rcases hex2 with ⟨e₁, e₂, hene, he₁, he₂, hsub₁, hsub₂⟩
      have hnot_mem : ∀ e ∈ completeTripleFin4.edges, {u, v} ⊆ e →
          e ∉ completeTripleFin4.kCutEdges 3 c := fun e he hsub hm ↦ by
        have hinj_e : Function.Injective (fun x : e ↦ c x.val) := by
          have hsurj : Function.Surjective (fun x : e ↦ c x.val) := fun i ↦ by
            obtain ⟨w, hw, hcw⟩ := (mem_kCutEdges_iff.mp hm).2 i
            dsimp only [completeTripleFin4] at hw
            rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem he] at hw
            exact ⟨⟨w, hw⟩, hcw⟩
          exact (Fintype.bijective_iff_surjective_and_card (fun x : e ↦ c x.val)).mpr
            ⟨hsurj, by
              rw [Fintype.card_coe, Fintype.card_fin]
              exact (TauCeti.UniformHypergraph.complete 3 (Fin 4)).edge_card e he⟩ |>.1
        have := hinj_e (a₁ := ⟨u, hsub (Finset.mem_insert_self _ _)⟩)
          (a₂ := ⟨v, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩) huv_c
        exact huv_ne (congrArg Subtype.val this)
      have hsub_sdiff : completeTripleFin4.kCutEdges 3 c ⊆ completeTripleFin4.edges \ {e₁, e₂} :=
        Finset.subset_iff.mpr fun e he ↦ Finset.mem_sdiff.mpr
          ⟨completeTripleFin4.kCutEdges_subset_edges 3 c he, fun hm ↦ by
            rw [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with he_eq | he_eq
            · exact hnot_mem e₁ he₁ hsub₁ (he_eq ▸ he)
            · exact hnot_mem e₂ he₂ hsub₂ (he_eq ▸ he)⟩
      have hcard_sub : #(completeTripleFin4.edges \ {e₁, e₂}) = 2 := by
        have hsub2 : ({e₁, e₂} : Finset (Finset (Fin 4))) ⊆ completeTripleFin4.edges :=
          Finset.insert_subset_iff.mpr ⟨he₁, Finset.singleton_subset_iff.mpr he₂⟩
        rw [Finset.card_sdiff_of_subset hsub2, hK43_edges, Finset.card_pair hene]
      have hle2 := (Finset.card_le_card hsub_sdiff).trans_eq hcard_sub
      rw [← kCutCard_def] at hle2; omega
    · let c : Fin 4 → Fin 3 := ![0, 1, 2, 0]
      have hm1 : ({0, 1, 2} : Finset (Fin 4)) ∈ completeTripleFin4.kCutEdges 3 c := by
        refine mem_kCutEdges_iff.mpr ⟨by simp [completeTripleFin4], fun i ↦ ?_⟩
        dsimp only [completeTripleFin4]
        rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem (by simp)]
        fin_cases i <;> [exact ⟨0, by decide, by decide⟩;
          exact ⟨1, by decide, by decide⟩; exact ⟨2, by decide, by decide⟩]
      have hm2 : ({1, 2, 3} : Finset (Fin 4)) ∈ completeTripleFin4.kCutEdges 3 c := by
        refine mem_kCutEdges_iff.mpr ⟨by simp [completeTripleFin4], fun i ↦ ?_⟩
        dsimp only [completeTripleFin4]
        rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem (by simp)]
        fin_cases i <;> [exact ⟨3, by decide, by decide⟩;
          exact ⟨1, by decide, by decide⟩; exact ⟨2, by decide, by decide⟩]
      have hne : ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
      have hc : 2 ≤ completeTripleFin4.kCutCard 3 c := by
        calc 2 = #({({0, 1, 2} : Finset (Fin 4)), {1, 2, 3}} : Finset _) :=
              (Finset.card_pair hne).symm
          _ ≤ completeTripleFin4.kCutCard 3 c := Finset.card_le_card
              (Finset.insert_subset_iff.mpr ⟨hm1, Finset.singleton_subset_iff.mpr hm2⟩)
      exact hc.trans (completeTripleFin4.kCutCard_le_maxKCut 3 c)
  have hK43_surp3 : completeTripleFin4.surplus 3 3 = 10 / 9 := by
    rw [surplus_def, hK43_max3, hK43_edges]; simp [Nat.stirlingSecond]; norm_num
  have hK43_not_lin : ¬ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one]
    intro h
    have hle := h (e₁ := {0, 1, 2}) (by simp) (e₂ := {0, 1, 3}) (by simp) (by decide)
    revert hle; decide
  have hS_verts : #TauCeti.UniformHypergraph.singleEdgeFin3.toMultiHypergraph.verts = 2 := by
    rw [TauCeti.UniformHypergraph.toMultiHypergraph_verts,
      Subsingleton.elim (Classical.decEq (Fin 3)) inferInstance,
      TauCeti.UniformHypergraph.edges_singleEdgeFin3, Finset.singleton_biUnion, id_eq]
    decide
  have hS_surp : TauCeti.UniformHypergraph.singleEdgeFin3.surplus 2 = 1 / 2 := by
    let hs := TauCeti.UniformHypergraph.singleEdgeFin3.toMultiHypergraph
    have hmax : TauCeti.UniformHypergraph.singleEdgeFin3.maxKCut 2 = 1 := by
      refine le_antisymm ((hs.maxKCut_le_card_edges 2).trans_eq (by
        simp [hs, TauCeti.UniformHypergraph.edges_singleEdgeFin3])) ?_
      let c : Fin 3 → Fin 2 := ![0, 1, 0]
      have hm : ({0, 1} : Finset (Fin 3)) ∈ hs.kCutEdges 2 c := by
        refine mem_kCutEdges_iff.mpr ⟨by simp [hs, TauCeti.UniformHypergraph.edges_singleEdgeFin3],
          fun i ↦ ?_⟩
        dsimp only [hs]
        rw [TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem
          (by simp [TauCeti.UniformHypergraph.edges_singleEdgeFin3])]
        fin_cases i <;> [exact ⟨0, by decide, by decide⟩; exact ⟨1, by decide, by decide⟩]
      rw [TauCeti.UniformHypergraph.maxKCut_def]
      exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hm⟩)).trans (hs.kCutCard_le_maxKCut 2 c)
    rw [TauCeti.UniformHypergraph.surplus_def, surplus_def, ← TauCeti.UniformHypergraph.maxKCut_def,
      hmax]
    simp [TauCeti.UniformHypergraph.edges_singleEdgeFin3, Nat.stirlingSecond]; norm_num
  exact ⟨hK3_max, hK3_surp, hK3_adj, hK3_lin, hK33_max2, hK33_surp2, hK33_max3, hK33_surp3,
    hU_edges, hU_max2, hU_surp2, hK43_max2, hK43_surp2, hK43_max3, hK43_surp3, hK43_not_lin,
    hS_verts, hS_surp⟩

end Witnesses

end MultiHypergraph
