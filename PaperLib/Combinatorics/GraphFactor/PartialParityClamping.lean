module

public import PaperLib.Combinatorics.GraphFactor.PartialParityFactor

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Clamping Reduction for Partial Parity $(g, f)$-Factor Bounds

This module proves that whenever a finite simple graph $G$ satisfies the Kano–Matsuda deficit
condition $\delta_G(A, B) \ge 0$ for all disjoint vertex subsets $A, B \subseteq V$ (with
$g(v) \le f(v)$ everywhere and $g(v) \equiv f(v) \pmod{2}$ on $W$), the integer degree bounds
$(g, f)$ can be clamped to nonnegative natural bounds $(g', f')$ satisfying
$0 \le g'(v) \le f'(v) \le d_G(v)$ and $g'(v) \equiv f'(v) \pmod{2}$ on $W$ such that
$\delta_G^{(g', f')}(A, B) \ge 0$ continues to hold for all disjoint $A, B \subseteq V$ and every
partial parity $(g', f')$-factor of $G$ is already a partial parity $(g, f)$-factor of $G$.

## Main declarations

- `SimpleGraph.partialParityStepLower`: single-vertex lower-bound increment
  $g(u) \mapsto g(u) + 2$ (if $u \in W$) or $g(u) + 1$ (if $u \notin W$).
- `SimpleGraph.partialParityDelta_stepLower_nonneg`: preserving $\delta_G(A, B) \ge 0$ across a
  single negative-lower-bound increment at $u$ with $g(u) < 0$.
- `SimpleGraph.exists_nonneg_lower_of_forall_partialParityDelta_nonneg`: inductive lower clamping
  producing $0 \le g_1(v) \le f(v)$ while preserving all deficits and reflecting factors.
- `SimpleGraph.exists_clamped_of_forall_partialParityDelta_nonneg`: combined lower-and-upper
  clamping via complement duality producing $g', f' : V \to \mathbb{N}$ with
  $g'(v) \le f'(v) \le d_G(v)$, preserved deficits, and factor reflection.
- `SimpleGraph.hasPartialParityFactor_clamped_top_fin_two`,
  `SimpleGraph.not_hasPartialParityFactor_clamped_bot_fin_two`: `[Nontrivial]` witnesses on
  `Fin 2`.

## References

* Yuping Gao, Songling Shan, Gexin Yu, *A sufficient condition for a hypergraph to have a
  Berge-$k$-factor*, arXiv:2304.14172 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

section StepLower

variable {V : Type*}

/-- Single-vertex lower-bound increment at `u`: increases `g u` by `2` if `u ∈ W` (preserving
parity on `W`) and by `1` if `u ∉ W`, leaving `g` unchanged elsewhere. -/
noncomputable def partialParityStepLower (W : Set V) (g : V → ℤ) (u : V) : V → ℤ := by
  classical
  exact fun v ↦ if v = u then g u + (if u ∈ W then 2 else 1) else g v

theorem partialParityStepLower_self (W : Set V) (g : V → ℤ) (u : V) [Decidable (u ∈ W)] :
    partialParityStepLower W g u u = g u + (if u ∈ W then 2 else 1) := by
  unfold partialParityStepLower
  simp only [↓reduceIte]
  split_ifs <;> rfl

theorem partialParityStepLower_of_ne (W : Set V) (g : V → ℤ) {u v : V} (hne : v ≠ u) :
    partialParityStepLower W g u v = g v := by
  unfold partialParityStepLower
  simp [hne]

theorem le_partialParityStepLower (W : Set V) (g : V → ℤ) (u v : V) :
    g v ≤ partialParityStepLower W g u v := by
  classical
  by_cases hv : v = u
  · subst hv; rw [partialParityStepLower_self]; split_ifs <;> omega
  · rw [partialParityStepLower_of_ne W g hv]

theorem partialParityStepLower_modEq_two {W : Set V} {g f : V → ℤ}
    (hmod : ∀ v ∈ W, g v ≡ f v [ZMOD 2]) (u : V) :
    ∀ v ∈ W, partialParityStepLower W g u v ≡ f v [ZMOD 2] := by
  classical
  intro v hv
  by_cases hvu : v = u
  · subst hvu
    rw [partialParityStepLower_self]
    simp only [hv, ↓reduceIte]
    have h2 : (2 : ℤ) ≡ 0 [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    have hadd := (hmod v hv).add h2
    rwa [add_zero] at hadd
  · rw [partialParityStepLower_of_ne W g hvu]
    exact hmod v hv

theorem IsPartialParityFactor.of_partialParityStepLower {F G : SimpleGraph V} {W : Set V}
    {g f : V → ℤ} {u : V}
    (hF : F.IsPartialParityFactor W (partialParityStepLower W g u) f G) :
    F.IsPartialParityFactor W g f G := by
  classical
  refine ⟨hF.le, fun v ↦ ?_⟩
  refine ⟨(le_partialParityStepLower W g u v).trans (hF.le_ncard_neighborSet v),
    hF.ncard_neighborSet_le v, fun hvW ↦ ?_⟩
  have hmod_step := hF.ncard_neighborSet_modEq_two hvW
  have hgf_step := hF.bounds_modEq_two hvW
  by_cases hvu : v = u
  · subst hvu
    rw [partialParityStepLower_self] at hmod_step hgf_step
    simp only [hvW, ↓reduceIte] at hmod_step hgf_step
    have hgf : g v ≡ f v [ZMOD 2] := by
      rw [Int.ModEq] at hgf_step ⊢; omega
    exact ⟨(hmod_step.trans hgf_step).trans hgf.symm, hgf⟩
  · rw [partialParityStepLower_of_ne W g hvu] at hmod_step hgf_step
    exact ⟨hmod_step, hgf_step⟩

end StepLower

section Clamping

variable {V : Type*} [Finite V]

omit [Finite V] in
private theorem deleteVerts_top_coe_adj' {G : SimpleGraph V} {S : Set V}
    {a b : ((⊤ : G.Subgraph).deleteVerts S).verts} :
    ((⊤ : G.Subgraph).deleteVerts S).coe.Adj a b ↔ G.Adj a.val b.val := by
  change ((⊤ : G.Subgraph).deleteVerts S).Adj a.val b.val ↔ G.Adj a.val b.val
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj,
    fun hadj ↦ ⟨Set.mem_univ _, a.property.2, Set.mem_univ _, b.property.2, hadj⟩⟩

omit [Finite V] in
private theorem reachable_deleteVerts_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    {x y : ((⊤ : G.Subgraph).deleteVerts T).verts}
    (hr : ((⊤ : G.Subgraph).deleteVerts T).coe.Reachable x y) :
    ((⊤ : G.Subgraph).deleteVerts S).coe.Reachable
      ⟨x.val, ⟨Set.mem_univ _, fun hx ↦ x.property.2 (hST hx)⟩⟩
      ⟨y.val, ⟨Set.mem_univ _, fun hy ↦ y.property.2 (hST hy)⟩⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | @cons a m b hab _ ih =>
    have hadjS : ((⊤ : G.Subgraph).deleteVerts S).coe.Adj
        ⟨a.val, ⟨Set.mem_univ _, fun ha ↦ a.property.2 (hST ha)⟩⟩
        ⟨m.val, ⟨Set.mem_univ _, fun hm ↦ m.property.2 (hST hm)⟩⟩ :=
      (deleteVerts_top_coe_adj' (S := S)).mpr ((deleteVerts_top_coe_adj' (S := T)).mp hab)
    exact hadjS.reachable.trans ih

omit [Finite V] in
private theorem crossEdgeCount_biUnion_left' {ι : Type*} (G : SimpleGraph V)
    [DecidableEq V] (t : Finset ι) (s : ι → Finset V) (T : Finset V)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (s i) (s j)) :
    G.crossEdgeCount (t.biUnion s) T = ∑ i ∈ t, G.crossEdgeCount (s i) T := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, crossEdgeCount_empty_left, Finset.sum_empty]
  | @insert i r hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hd : Disjoint (s i) (r.biUnion s) := by
      refine Finset.disjoint_left.mpr fun x hxi hxr ↦ ?_
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxr
      exact Finset.disjoint_left.mp
        (hdisj i (Finset.mem_insert_self i r) j (Finset.mem_insert_of_mem hj)
          (fun h ↦ hi (h ▸ hj))) hxi hxj
    rw [crossEdgeCount_union_left G hd,
      ih (fun a ha b hb hab ↦
        hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)]

omit [Finite V] in
/-- Lifting a connected component of $G - T$ whose vertices neither equal `u` nor meet `u` by an
edge to a connected component of $G - S$ when $T = S \cup \{u\}$. -/
private noncomputable def liftIsolatedVertexComp (G : SimpleGraph V) {S T : Set V}
    (hST : S ⊆ T)
    (C : ((⊤ : G.Subgraph).deleteVerts T).coe.ConnectedComponent) :
    ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent :=
  let v := C.nonempty_supp.choose
  ((⊤ : G.Subgraph).deleteVerts S).coe.connectedComponentMk
    ⟨v.val, ⟨Set.mem_univ _, fun hS ↦ v.property.2 (hST hS)⟩⟩

omit [Finite V] in
private theorem mem_supp_liftIsolatedVertexComp_iff {G : SimpleGraph V} {S T : Set V}
    {u : V} (hT_eq : T = S ∪ {u})
    (C : ((⊤ : G.Subgraph).deleteVerts T).coe.ConnectedComponent)
    (hno_adj : ∀ w ∈ C.supp, ¬ G.Adj w.val u)
    (z : ((⊤ : G.Subgraph).deleteVerts S).verts) :
    z ∈ (liftIsolatedVertexComp G (by rw [hT_eq]; exact Set.subset_union_left) C).supp ↔
      ∃ hz : z.val ∈ ((⊤ : G.Subgraph).deleteVerts T).verts, ⟨z.val, hz⟩ ∈ C.supp := by
  have hST : S ⊆ T := by rw [hT_eq]; exact Set.subset_union_left
  let v := C.nonempty_supp.choose
  have hvC : v ∈ C.supp := C.nonempty_supp.choose_spec
  let v' : ((⊤ : G.Subgraph).deleteVerts S).verts :=
    ⟨v.val, ⟨Set.mem_univ _, fun hS ↦ v.property.2 (hST hS)⟩⟩
  change z ∈ (((⊤ : G.Subgraph).deleteVerts S).coe.connectedComponentMk v').supp ↔ _
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  constructor
  · intro hr
    obtain ⟨p⟩ := hr
    have hwalk : ∀ {a b : ((⊤ : G.Subgraph).deleteVerts S).verts},
        ((⊤ : G.Subgraph).deleteVerts S).coe.Walk a b →
        (∃ hb : b.val ∈ ((⊤ : G.Subgraph).deleteVerts T).verts, ⟨b.val, hb⟩ ∈ C.supp) →
        ∃ ha : a.val ∈ ((⊤ : G.Subgraph).deleteVerts T).verts, ⟨a.val, ha⟩ ∈ C.supp := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons a m b ham _ ih =>
        intro hb
        obtain ⟨hm_mem, hmC⟩ := ih hb
        have hadj : G.Adj a.val m.val := deleteVerts_top_coe_adj'.mp ham
        have ha_ne_u : a.val ≠ u := fun heq ↦ hno_adj ⟨m.val, hm_mem⟩ hmC (heq ▸ hadj.symm)
        have ha_mem : a.val ∈ ((⊤ : G.Subgraph).deleteVerts T).verts :=
          ⟨Set.mem_univ _, fun hT ↦ by
            rw [hT_eq] at hT
            rcases hT with hS | rfl
            · exact a.property.2 hS
            · exact ha_ne_u rfl⟩
        refine ⟨ha_mem, ?_⟩
        rw [ConnectedComponent.mem_supp_iff] at hmC ⊢
        have hadjT : ((⊤ : G.Subgraph).deleteVerts T).coe.Adj ⟨a.val, ha_mem⟩ ⟨m.val, hm_mem⟩ :=
          deleteVerts_top_coe_adj'.mpr hadj
        exact (ConnectedComponent.sound hadjT.reachable).trans hmC
    exact hwalk p ⟨v.property, hvC⟩
  · rintro ⟨hz, hzC⟩
    have hrT : ((⊤ : G.Subgraph).deleteVerts T).coe.Reachable ⟨z.val, hz⟩ v := by
      rw [ConnectedComponent.mem_supp_iff] at hzC hvC
      exact ConnectedComponent.eq.mp (hzC.trans hvC.symm)
    exact reachable_deleteVerts_mono hST hrT

/-- Bound on odd-component changes when `u ∈ B` is erased from `B`: both the general bound and the
strengthened `+ 1` bound when `u ∈ W`, `g u = -1`, and `N_G(u) ∩ B.erase u = ∅`. -/
private theorem partialParityOddComponentsCard_stepLower_eraseB [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {W : Set V} {g f : V → ℤ}
    (hmod : ∀ v ∈ W, g v ≡ f v [ZMOD 2]) {u : V} {A B : Finset V} (huA : u ∉ A) (huB : u ∈ B) :
    (G.partialParityOddComponentsCard W (partialParityStepLower W g u) f
        (A : Set V) (B : Set V) ≤
      G.partialParityOddComponentsCard W g f
        (A : Set V) ((B.erase u : Finset V) : Set V) +
      (G.neighborFinset u \ (A ∪ B.erase u)).card) ∧
    (u ∈ W → g u = -1 → (G.neighborFinset u ∩ B.erase u).card = 0 →
      G.partialParityOddComponentsCard W (partialParityStepLower W g u) f
        (A : Set V) (B : Set V) + 1 ≤
      G.partialParityOddComponentsCard W g f
        (A : Set V) ((B.erase u : Finset V) : Set V) +
      (G.neighborFinset u \ (A ∪ B.erase u)).card) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Set V := (A : Set V) ∪ ((B.erase u : Finset V) : Set V)
  let T : Set V := (A : Set V) ∪ (B : Set V)
  have hT_eq : T = S ∪ {u} := by
    ext x
    simp only [T, S, Set.mem_union, Finset.mem_coe, Finset.mem_erase, Set.mem_singleton_iff]
    constructor
    · rintro (hA | hB)
      · exact Or.inl (Or.inl hA)
      · by_cases hxu : x = u
        · exact Or.inr hxu
        · exact Or.inl (Or.inr ⟨hxu, hB⟩)
    · rintro ((hA | ⟨_, hB⟩) | rfl)
      · exact Or.inl hA
      · exact Or.inr hB
      · exact Or.inr huB
  have hST : S ⊆ T := by rw [hT_eq]; exact Set.subset_union_left
  let GT := ((⊤ : G.Subgraph).deleteVerts T).coe
  let GS := ((⊤ : G.Subgraph).deleteVerts S).coe
  let oddSet : Finset GT.ConnectedComponent :=
    Finset.univ.filter fun C ↦
      G.IsPartialParityOddComponent W (partialParityStepLower W g u) f (A : Set V) (B : Set V) C
  let hitSet : Finset GT.ConnectedComponent :=
    oddSet.filter fun C ↦ ∃ w ∈ C.supp, G.Adj w.val u
  let missSet : Finset GT.ConnectedComponent :=
    oddSet.filter fun C ↦ ¬ ∃ w ∈ C.supp, G.Adj w.val u
  have hsplit : oddSet.card = hitSet.card + missSet.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hcard_lhs : G.partialParityOddComponentsCard W (partialParityStepLower W g u) f
      (A : Set V) (B : Set V) = oddSet.card := by
    rw [partialParityOddComponentsCard_def, Set.ncard_eq_toFinset_card']
    congr 1; ext C; simp [oddSet]
  let oddSet' : Finset GS.ConnectedComponent :=
    Finset.univ.filter fun C' ↦
      G.IsPartialParityOddComponent W g f (A : Set V) ((B.erase u : Finset V) : Set V) C'
  have hcard_rhs : G.partialParityOddComponentsCard W g f
      (A : Set V) ((B.erase u : Finset V) : Set V) = oddSet'.card := by
    rw [partialParityOddComponentsCard_def, Set.ncard_eq_toFinset_card']
    congr 1; ext C'; simp [oddSet']
  let Nu := G.neighborFinset u \ (A ∪ B.erase u)
  have hw_verts : ∀ w ∈ Nu, w ∈ ((⊤ : G.Subgraph).deleteVerts T).verts := by
    intro w hw
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_union] at hw
    refine ⟨Set.mem_univ _, fun hAB ↦ ?_⟩
    rcases hAB with hA | hB
    · exact hw.2 (Or.inl hA)
    · by_cases hwu : w = u
      · exact G.loopless.irrefl u (hwu ▸ hw.1)
      · exact hw.2 (Or.inr (Finset.mem_erase.mpr ⟨hwu, hB⟩))
  let compOfNu : {w // w ∈ Nu} → GT.ConnectedComponent :=
    fun w ↦ GT.connectedComponentMk ⟨w.val, hw_verts w.val w.property⟩
  have hhit_sub : hitSet ⊆ Finset.univ.image compOfNu := by
    intro C hC
    obtain ⟨_, w, hwC, hadj⟩ := Finset.mem_filter.mp hC
    have hwNu : w.val ∈ Nu := by
      rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_union]
      refine ⟨hadj.symm, fun h ↦ w.property.2 ?_⟩
      rcases h with hA | hB'
      · exact Or.inl hA
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hB'))
    rw [Finset.mem_image]
    refine ⟨⟨w.val, hwNu⟩, Finset.mem_univ _, ?_⟩
    exact (ConnectedComponent.mem_supp_iff C w).mp hwC
  have hhit_le : hitSet.card ≤ Nu.card := by
    calc hitSet.card ≤ (Finset.univ.image compOfNu).card := Finset.card_le_card hhit_sub
      _ ≤ (Finset.univ : Finset {w // w ∈ Nu}).card := Finset.card_image_le
      _ = Nu.card := by rw [Finset.card_univ, Fintype.card_coe]
  -- Show liftIsolatedVertexComp maps missSet injectively into oddSet'
  have hmiss_maps : ∀ C ∈ missSet, liftIsolatedVertexComp G hST C ∈ oddSet' := by
    intro C hC
    obtain ⟨hC_odd, hno⟩ := Finset.mem_filter.mp hC
    push Not at hno
    have hC_odd' := (Finset.mem_filter.mp hC_odd).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro z hz hzW
      obtain ⟨hz_mem, hzC⟩ := (mem_supp_liftIsolatedVertexComp_iff hT_eq C hno z).mp hz
      have hzu : z.val ≠ u := fun heq ↦ hz_mem.2 (Or.inr (heq ▸ huB))
      have hgf' := hC_odd'.1 ⟨z.val, hz_mem⟩ hzC hzW
      rwa [partialParityStepLower_of_ne W g hzu] at hgf'
    · have hsupp_eq :
          (Set.toFinite (liftIsolatedVertexComp G hST C).supp).toFinset.image Subtype.val =
          (Set.toFinite C.supp).toFinset.image Subtype.val := by
        ext x
        simp only [Finset.mem_image, Set.Finite.mem_toFinset]
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨hz_mem, hzC⟩ := (mem_supp_liftIsolatedVertexComp_iff hT_eq C hno z).mp hz
          exact ⟨⟨z.val, hz_mem⟩, hzC, rfl⟩
        · rintro ⟨w, hwC, rfl⟩
          have hwS : w.val ∈ ((⊤ : G.Subgraph).deleteVerts S).verts :=
            ⟨Set.mem_univ _, fun hS ↦ w.property.2 (hST hS)⟩
          exact ⟨⟨w.val, hwS⟩,
            (mem_supp_liftIsolatedVertexComp_iff hT_eq C hno ⟨w.val, hwS⟩).mpr ⟨w.property, hwC⟩,
                rfl⟩
      have hsum_f :
          ∑ z ∈ (Set.toFinite (liftIsolatedVertexComp G hST C).supp).toFinset, f z.val =
          ∑ w ∈ (Set.toFinite C.supp).toFinset, f w.val := by
        rw [← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ Subtype.ext h),
          ← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ Subtype.ext h), hsupp_eq]
      have hcross_eq : G.crossEdgeCount
          ((Set.toFinite (liftIsolatedVertexComp G hST C).supp).toFinset.image Subtype.val)
          (Set.toFinite ((B.erase u : Finset V) : Set V)).toFinset =
          G.crossEdgeCount ((Set.toFinite C.supp).toFinset.image Subtype.val)
            (Set.toFinite (B : Set V)).toFinset := by
        rw [hsupp_eq]
        have hBe : (Set.toFinite ((B.erase u : Finset V) : Set V)).toFinset = B.erase u := by
          ext x; simp [Finset.mem_erase, and_comm]
        have hB : (Set.toFinite (B : Set V)).toFinset = B := by ext x; simp
        rw [hBe, hB, crossEdgeCount_eq_sum_neighborFinset, crossEdgeCount_eq_sum_neighborFinset]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        obtain ⟨w, hwC, rfl⟩ := Finset.mem_image.mp hx
        have hwC' : w ∈ C.supp := (Set.Finite.mem_toFinset _).mp hwC
        congr 1; ext y
        simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun ⟨hadj, _, hyB⟩ ↦ ⟨hadj, hyB⟩,
          fun ⟨hadj, hyB⟩ ↦ ⟨hadj, fun hyu ↦ hno w hwC' (hyu ▸ hadj), hyB⟩⟩
      have hwt_eq : G.partialParityCompWeight f (A : Set V)
          ((B.erase u : Finset V) : Set V) (liftIsolatedVertexComp G hST C) =
          G.partialParityCompWeight f (A : Set V) (B : Set V) C := by
        rw [partialParityCompWeight_eq, partialParityCompWeight_eq]
        exact congrArg₂ (· + ·) hsum_f (congrArg Nat.cast hcross_eq)
      rw [hwt_eq]
      exact hC_odd'.2
  have hmiss_inj : Set.InjOn (liftIsolatedVertexComp G hST) (missSet : Set _) := by
    intro C₁ hC₁ C₂ hC₂ heq
    have hno₁ := (Finset.mem_filter.mp hC₁).2
    have hno₂ := (Finset.mem_filter.mp hC₂).2
    push Not at hno₁ hno₂
    let v₁ := C₁.nonempty_supp.choose
    have hv₁ : v₁ ∈ C₁.supp := C₁.nonempty_supp.choose_spec
    have hv₁S : v₁.val ∈ ((⊤ : G.Subgraph).deleteVerts S).verts :=
      ⟨Set.mem_univ _, fun hS ↦ v₁.property.2 (hST hS)⟩
    have hin₁ : ⟨v₁.val, hv₁S⟩ ∈ (liftIsolatedVertexComp G hST C₁).supp :=
      (mem_supp_liftIsolatedVertexComp_iff hT_eq C₁ hno₁ ⟨v₁.val, hv₁S⟩).mpr ⟨v₁.property, hv₁⟩
    rw [heq] at hin₁
    obtain ⟨_, hv₁C₂⟩ := (mem_supp_liftIsolatedVertexComp_iff hT_eq C₂ hno₂ ⟨v₁.val, hv₁S⟩).mp hin₁
    exact ConnectedComponent.eq_of_common_vertex hv₁ hv₁C₂
  have hmiss_le : missSet.card ≤ oddSet'.card := by
    have hsub_img : missSet.image (liftIsolatedVertexComp G hST) ⊆ oddSet' := by
      intro X hX
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hX
      exact hmiss_maps C hC
    calc missSet.card = (missSet.image (liftIsolatedVertexComp G hST)).card :=
        (Finset.card_image_of_injOn hmiss_inj).symm
      _ ≤ oddSet'.card := Finset.card_le_card hsub_img
  refine ⟨by dsimp only [Nu] at hhit_le; omega, fun huW hgu hNB_zero ↦ ?_⟩
  by_cases hinj_all : Function.Injective compOfNu ∧ hitSet = Finset.univ.image compOfNu
  · rcases hinj_all with ⟨hinj_nu, hhit_eq⟩
    have hu_verts' : u ∈ ((⊤ : G.Subgraph).deleteVerts S).verts := by
      refine ⟨Set.mem_univ _, fun h ↦ ?_⟩
      rcases h with hA | hB'
      · exact huA hA
      · exact (Finset.notMem_erase u B) hB'
    let u' : ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨u, hu_verts'⟩
    let Cu : GS.ConnectedComponent := GS.connectedComponentMk u'
    have hCu_decomp : ∀ z ∈ Cu.supp, z.val = u ∨
        ∃ (w : {w // w ∈ Nu}) (hz : z.val ∈ ((⊤ : G.Subgraph).deleteVerts T).verts),
          ⟨z.val, hz⟩ ∈ (compOfNu w).supp := by
      intro z hz
      have hr : GS.Reachable u' z :=
        ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff Cu z).mp hz).symm
      obtain ⟨p⟩ := hr
      have hwalk_u : ∀ {a b : ((⊤ : G.Subgraph).deleteVerts S).verts},
          GS.Walk a b →
          (a.val = u ∨ ∃ (w : {w // w ∈ Nu}) (ha : a.val ∈ ((⊤ : G.Subgraph).deleteVerts T).verts),
            ⟨a.val, ha⟩ ∈ (compOfNu w).supp) →
          (b.val = u ∨ ∃ (w : {w // w ∈ Nu}) (hb : b.val ∈ ((⊤ : G.Subgraph).deleteVerts T).verts),
            ⟨b.val, hb⟩ ∈ (compOfNu w).supp) := by
        intro a b w_walk
        induction w_walk with
        | nil => exact id
        | @cons a m b ham _ ih =>
          intro ha_ih
          apply ih
          by_cases hm_u : m.val = u
          · exact Or.inl hm_u
          · have hadj : G.Adj a.val m.val := deleteVerts_top_coe_adj'.mp ham
            have hm_verts : m.val ∈ ((⊤ : G.Subgraph).deleteVerts T).verts := by
              refine ⟨Set.mem_univ _, fun hAB ↦ m.property.2 ?_⟩
              rcases hAB with hA | hB
              · exact Or.inl hA
              · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hm_u, hB⟩))
            rcases ha_ih with hau | ⟨w, ha_verts, ha_supp⟩
            · have hmNu : m.val ∈ Nu := by
                rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_union]
                refine ⟨hau ▸ hadj, fun h ↦ m.property.2 ?_⟩
                rcases h with hA | hB'
                · exact Or.inl hA
                · exact Or.inr (Finset.mem_coe.mpr hB')
              exact Or.inr ⟨⟨m.val, hmNu⟩, hm_verts, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
            · refine Or.inr ⟨w, hm_verts, ?_⟩
              rw [ConnectedComponent.mem_supp_iff] at ha_supp ⊢
              have hadjT : GT.Adj ⟨a.val, ha_verts⟩ ⟨m.val, hm_verts⟩ :=
                deleteVerts_top_coe_adj'.mpr hadj
              exact (ConnectedComponent.sound hadjT.reachable).symm.trans ha_supp
      exact hwalk_u p (Or.inl rfl)
    have hcomp_in_Cu : ∀ (w : {w // w ∈ Nu})
        (z : ((⊤ : G.Subgraph).deleteVerts T).verts),
        z ∈ (compOfNu w).supp →
        (⟨z.val, ⟨Set.mem_univ _, fun h ↦ z.property.2 (hST h)⟩⟩ :
          ((⊤ : G.Subgraph).deleteVerts S).verts) ∈ Cu.supp := by
      intro w z hz
      have hr_wz : GT.Reachable ⟨w.val, hw_verts w.val w.property⟩ z :=
        ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ z).mp hz).symm
      have hr'_wz := reachable_deleteVerts_mono hST hr_wz
      have hadj_uw : G.Adj u w.val :=
        (G.mem_neighborFinset u w.val).mp (Finset.mem_sdiff.mp w.property).1
      have hadj'_uw : GS.Adj u' ⟨w.val, ⟨Set.mem_univ _, fun h ↦ (hw_verts w.val w.property).2
          (hST h)⟩⟩ :=
        deleteVerts_top_coe_adj'.mpr hadj_uw
      rw [ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.sound (hadj'_uw.reachable.trans hr'_wz).symm
    have hCu_odd : Cu ∈ oddSet' := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro z hz hzW
        obtain hzu | ⟨w, hz_mem, hz_supp⟩ := hCu_decomp z hz
        · rw [hzu] at hzW; exact False.elim (hzW huW)
        · have hCw_hit : compOfNu w ∈ hitSet := by
            rw [hhit_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hCw_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hCw_hit).1).2
          have hzu : z.val ≠ u := fun heq ↦ hz_mem.2 (Or.inr (heq ▸ huB))
          have hgf' := hCw_odd.1 ⟨z.val, hz_mem⟩ hz_supp hzW
          rwa [partialParityStepLower_of_ne W g hzu] at hgf'
      · let S_Cu := (Set.toFinite Cu.supp).toFinset.image Subtype.val
        let S_w (w : {w // w ∈ Nu}) : Finset V :=
          (Set.toFinite (compOfNu w).supp).toFinset.image Subtype.val
        have hS_part : S_Cu = insert u (Finset.univ.biUnion S_w) := by
          ext x
          simp only [S_Cu, S_w, Finset.mem_image, Set.Finite.mem_toFinset,
            Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨z, hz, rfl⟩
            obtain hzu | ⟨w, hz_mem, hz_supp⟩ := hCu_decomp z hz
            · exact Or.inl hzu
            · exact Or.inr ⟨w, ⟨z.val, hz_mem⟩, hz_supp, rfl⟩
          · rintro (rfl | ⟨w, z, hz_supp, rfl⟩)
            · exact ⟨u', (ConnectedComponent.mem_supp_iff Cu u').mpr rfl, rfl⟩
            · exact ⟨⟨z.val, ⟨Set.mem_univ _, fun h ↦ z.property.2 (hST h)⟩⟩,
                hcomp_in_Cu w z hz_supp, rfl⟩
        have hu_not_bi : u ∉ Finset.univ.biUnion S_w := by
          simp only [S_w, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Set.Finite.mem_toFinset]
          rintro ⟨_, z, _, hzu⟩
          exact z.property.2 (Or.inr (hzu ▸ huB))
        have hSw_disj : ∀ w₁ ∈ (Finset.univ : Finset {w // w ∈ Nu}),
            ∀ w₂ ∈ (Finset.univ : Finset {w // w ∈ Nu}),
            w₁ ≠ w₂ → Disjoint (S_w w₁) (S_w w₂) := by
          intro w₁ _ w₂ _ hne
          refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hne (hinj_nu ?_)
          simp only [S_w, Finset.mem_image, Set.Finite.mem_toFinset] at hx1 hx2
          obtain ⟨z₁, hz₁, rfl⟩ := hx1
          obtain ⟨z₂, hz₂, heq⟩ := hx2
          exact ConnectedComponent.eq_of_common_vertex hz₁
            (by convert hz₂ using 1; exact Subtype.ext heq.symm)
        have hwt_Cu : G.partialParityCompWeight f (A : Set V)
            ((B.erase u : Finset V) : Set V) Cu =
            f u + (G.crossEdgeCount {u} (B.erase u) : ℤ) +
            ∑ w : {w // w ∈ Nu},
              (∑ x ∈ S_w w, f x + (G.crossEdgeCount (S_w w) (B.erase u) : ℤ)) := by
          rw [partialParityCompWeight_eq]
          have h1 : ∑ z ∈ (Set.toFinite Cu.supp).toFinset, f z.val = ∑ x ∈ S_Cu, f x :=
            (Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)).symm
          have hBe : (Set.toFinite ((B.erase u : Finset V) : Set V)).toFinset = B.erase u := by
            ext x; simp [Finset.mem_erase, and_comm]
          have hCu_cross :
              G.crossEdgeCount ((Set.toFinite Cu.supp).toFinset.image Subtype.val) (B.erase u) =
              G.crossEdgeCount S_Cu (B.erase u) := rfl
          rw [h1, hBe, hCu_cross, hS_part, Finset.sum_insert hu_not_bi,
            Finset.sum_biUnion hSw_disj]
          have hdisj_u : Disjoint ({u} : Finset V) (Finset.univ.biUnion S_w) :=
            Finset.disjoint_singleton_left.mpr hu_not_bi
          have hins : insert u (Finset.univ.biUnion S_w) =
              ({u} : Finset V) ∪ Finset.univ.biUnion S_w := by ext x; simp
          rw [hins, crossEdgeCount_union_left G hdisj_u,
            crossEdgeCount_biUnion_left' G Finset.univ S_w (B.erase u) hSw_disj]
          push_cast
          rw [Finset.sum_add_distrib]
          ring
        have hcross_u_zero : G.crossEdgeCount {u} (B.erase u) = 0 := by
          rw [crossEdgeCount_eq_sum_neighborFinset, Finset.sum_singleton]
          exact hNB_zero
        have hterm_even : ∀ w : {w // w ∈ Nu},
            ∑ x ∈ S_w w, f x + (G.crossEdgeCount (S_w w) (B.erase u) : ℤ) ≡ 0 [ZMOD 2] := by
          intro w
          have hCw_hit : compOfNu w ∈ hitSet := by
            rw [hhit_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hCw_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hCw_hit).1).2
          have hdisj_uBe : Disjoint ({u} : Finset V) (B.erase u) :=
            Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u B)
          have hcross_B : G.crossEdgeCount (S_w w) B =
              1 + G.crossEdgeCount (S_w w) (B.erase u) := by
            have hins : B = ({u} : Finset V) ∪ B.erase u := by
              ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
              constructor
              · intro hx
                by_cases hxu : x = u
                · exact Or.inl hxu
                · exact Or.inr ⟨hxu, hx⟩
              · rintro (rfl | ⟨_, hx⟩)
                · exact huB
                · exact hx
            conv_lhs => rw [hins]
            rw [crossEdgeCount_union_right G hdisj_uBe]
            congr 1
            rw [crossEdgeCount_comm, crossEdgeCount_eq_sum_neighborFinset, Finset.sum_singleton]
            have hset_eq : G.neighborFinset u ∩ S_w w = {w.val} := by
              ext x
              simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
              constructor
              · rintro ⟨hadj, hxSw⟩
                simp only [S_w, Finset.mem_image, Set.Finite.mem_toFinset] at hxSw
                obtain ⟨z, hz, rfl⟩ := hxSw
                have hzNu : z.val ∈ Nu := by
                  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_union]
                  refine ⟨hadj, fun h ↦ z.property.2 ?_⟩
                  rcases h with hA | hB'
                  · exact Or.inl hA
                  · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hB'))
                have hcomp_eq : compOfNu ⟨z.val, hzNu⟩ = compOfNu w :=
                  (ConnectedComponent.mem_supp_iff _ z).mp hz
                exact congrArg Subtype.val (hinj_nu hcomp_eq)
              · rintro rfl
                refine ⟨(G.mem_neighborFinset u w.val).mp (Finset.mem_sdiff.mp w.property).1, ?_⟩
                simp only [S_w, Finset.mem_image, Set.Finite.mem_toFinset]
                exact ⟨⟨w.val, hw_verts w.val w.property⟩,
                  (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
            rw [hset_eq, Finset.card_singleton]
          have hwt_w := hCw_odd.2
          rw [partialParityCompWeight_eq] at hwt_w
          have h1 : ∑ z ∈ (Set.toFinite (compOfNu w).supp).toFinset, f z.val = ∑ x ∈ S_w w, f x :=
            (Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)).symm
          have hB_fin : (Set.toFinite (B : Set V)).toFinset = B := by ext x; simp
          have hSw_cross :
              G.crossEdgeCount ((Set.toFinite (compOfNu w).supp).toFinset.image Subtype.val) B =
              G.crossEdgeCount (S_w w) B := rfl
          rw [h1, hB_fin, hSw_cross, hcross_B] at hwt_w
          rw [Int.ModEq] at hwt_w ⊢
          omega
        rw [hwt_Cu, hcross_u_zero, Nat.cast_zero, add_zero]
        have hsum_zero : ∑ w : {w // w ∈ Nu},
            (∑ x ∈ S_w w, f x + (G.crossEdgeCount (S_w w) (B.erase u) : ℤ)) ≡ 0 [ZMOD 2] := by
          induction (Finset.univ : Finset {w // w ∈ Nu}) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha]
            have h := (hterm_even a).add ih
            rwa [zero_add] at h
        have hfu_odd : f u ≡ 1 [ZMOD 2] := by
          have hm := (hmod u huW).symm
          rw [hgu] at hm
          rw [Int.ModEq] at hm ⊢
          omega
        have htot := hfu_odd.add hsum_zero
        rwa [add_zero] at htot
    have hCu_not_img : Cu ∉ missSet.image (liftIsolatedVertexComp G hST) := by
      rw [Finset.mem_image]
      rintro ⟨C, hC, heq⟩
      have hno := (Finset.mem_filter.mp hC).2
      push Not at hno
      have hu_in : u' ∈ (liftIsolatedVertexComp G hST C).supp := by
        rw [heq]; exact (ConnectedComponent.mem_supp_iff Cu u').mpr rfl
      obtain ⟨hu_verts, _⟩ := (mem_supp_liftIsolatedVertexComp_iff hT_eq C hno u').mp hu_in
      exact hu_verts.2 (Or.inr huB)
    have hsub_ins : insert Cu (missSet.image (liftIsolatedVertexComp G hST)) ⊆ oddSet' := by
      intro X hX
      rcases Finset.mem_insert.mp hX with rfl | himg
      · exact hCu_odd
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp himg
        exact hmiss_maps C hC
    have hcard_ins := Finset.card_le_card hsub_ins
    rw [Finset.card_insert_of_notMem hCu_not_img,
      Finset.card_image_of_injOn hmiss_inj] at hcard_ins
    dsimp only [Nu] at hhit_le
    omega
  · -- Either compOfNu is not injective OR hitSet ⊂ image(compOfNu): hitSet.card < Nu.card!
    have hhit_lt : hitSet.card < Nu.card := by
      by_cases hinj : Function.Injective compOfNu
      · have hssub : hitSet ⊂ Finset.univ.image compOfNu :=
          ssubset_of_subset_of_ne hhit_sub fun heq ↦ hinj_all ⟨hinj, heq⟩
        have hlt := Finset.card_lt_card hssub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hlt
        exact hlt
      · obtain ⟨a, b, hab_eq, hab_ne⟩ : ∃ a b : {w // w ∈ Nu}, compOfNu a = compOfNu b ∧ a ≠ b := by
          simpa [Function.Injective] using hinj
        have hsub_erase : Finset.univ.image compOfNu ⊆
            (Finset.univ.erase a).image compOfNu := by
          intro C hC
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
          by_cases hxa : x = a
          · subst hxa
            rw [hab_eq]
            exact Finset.mem_image_of_mem _
              (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩)
          · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩)
        have ha_mem : a ∈ (Finset.univ : Finset {w // w ∈ Nu}) := Finset.mem_univ a
        have hcard_er : (Finset.univ.erase a).card + 1 = Nu.card := by
          rw [Finset.card_erase_add_one ha_mem, Finset.card_univ, Fintype.card_coe]
        have hle_er : hitSet.card ≤ (Finset.univ.erase a).card :=
          (Finset.card_le_card (hhit_sub.trans hsub_erase)).trans Finset.card_image_le
        omega
    dsimp only [Nu] at hhit_lt
    omega

/-- Single-vertex lower clamping step: if `g u < 0`, `g v ≤ f v` everywhere, `g v ≡ f v [ZMOD 2]`
on `W`, and `δ_G(A, B) ≥ 0` for all disjoint `A, B`, then `g' = partialParityStepLower W g u`
satisfies `g' v ≤ f v` everywhere and `δ_G^{(g', f)}(A, B) ≥ 0` for all disjoint `A, B`. -/
theorem partialParityDelta_stepLower_nonneg (G : SimpleGraph V) [G.LocallyFinite] {W : Set V}
    {g f : V → ℤ} (hgf : ∀ v, g v ≤ f v) (hmod : ∀ v ∈ W, g v ≡ f v [ZMOD 2])
    (hdelta : ∀ A B : Finset V, Disjoint A B → 0 ≤ G.partialParityDelta W g f A B)
    {u : V} (hu : g u < 0) :
    (∀ v, partialParityStepLower W g u v ≤ f v) ∧
      ∀ A B : Finset V, Disjoint A B →
        0 ≤ G.partialParityDelta W (partialParityStepLower W g u) f A B := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hfu_nonneg : 0 ≤ f u := by
    have h0 := hdelta {u} ∅ (Finset.disjoint_empty_right {u})
    rw [partialParityDelta_eq] at h0
    simp only [Finset.sum_singleton, Finset.sum_empty, sub_zero, add_zero] at h0
    omega
  have hgf' : ∀ v, partialParityStepLower W g u v ≤ f v := by
    intro v
    by_cases hvu : v = u
    · subst hvu
      rw [partialParityStepLower_self]
      split_ifs with huW
      · have hmod_u := hmod v huW
        have hle := hgf v
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod_u
        omega
      · have hle := hgf v; omega
    · rw [partialParityStepLower_of_ne W g hvu]
      exact hgf v
  refine ⟨hgf', fun A B hdisj ↦ ?_⟩
  by_cases huA : u ∈ A
  · -- Case 1: u ∈ A
    have hu_notB : u ∉ B := Finset.disjoint_left.mp hdisj huA
    have hsumB : ∑ v ∈ B, partialParityStepLower W g u v = ∑ v ∈ B, g v :=
      Finset.sum_congr rfl fun v hv ↦
        partialParityStepLower_of_ne W g (fun hvu ↦ hu_notB (hvu ▸ hv))
    have hodd : G.partialParityOddComponentsCard W (partialParityStepLower W g u) f
        (A : Set V) (B : Set V) =
        G.partialParityOddComponentsCard W g f (A : Set V) (B : Set V) := by
      rw [partialParityOddComponentsCard_def, partialParityOddComponentsCard_def]
      congr 1; ext C
      simp only [mem_partialParityOddComponents_iff, isPartialParityOddComponent_iff]
      refine and_congr_left fun _ ↦ forall₂_congr fun z _ ↦ forall_congr' fun _ ↦ ?_
      have hzu : z.val ≠ u := fun heq ↦ z.property.2 (Or.inl (heq ▸ huA))
      rw [partialParityStepLower_of_ne W g hzu]
    have heq : G.partialParityDelta W (partialParityStepLower W g u) f A B =
        G.partialParityDelta W g f A B := by
      rw [partialParityDelta_def, partialParityDelta_def, hsumB, hodd]
    rw [heq]
    exact hdelta A B hdisj
  · by_cases huB : u ∈ B
    · -- Case 2: u ∈ B
      have hdisj' : Disjoint A (B.erase u) := hdisj.mono_right (Finset.erase_subset u B)
      have hbase := hdelta A (B.erase u) hdisj'
      rw [partialParityDelta_eq] at hbase ⊢
      have hsum_g : ∑ v ∈ B, partialParityStepLower W g u v =
          ∑ v ∈ B.erase u, g v + partialParityStepLower W g u u := by
        rw [← Finset.sum_erase_add _ _ huB]
        congr 1
        exact Finset.sum_congr rfl fun v hv ↦
          partialParityStepLower_of_ne W g (Finset.ne_of_mem_erase hv)
      have hsum_deg : ∑ v ∈ B, ((G.neighborFinset v \ A).card : ℤ) =
          ∑ v ∈ B.erase u, ((G.neighborFinset v \ A).card : ℤ) +
          ((G.neighborFinset u ∩ B.erase u).card : ℤ) +
          ((G.neighborFinset u \ (A ∪ B.erase u)).card : ℤ) := by
        rw [← Finset.sum_erase_add _ _ huB]
        have hpart : G.neighborFinset u \ A =
            (G.neighborFinset u ∩ B.erase u) ∪ (G.neighborFinset u \ (A ∪ B.erase u)) := by
          ext w
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro ⟨hwN, hwA⟩
            by_cases hwB : w ∈ B.erase u
            · exact Or.inl ⟨hwN, hwB⟩
            · exact Or.inr ⟨hwN, fun h ↦ h.elim hwA hwB⟩
          · rintro (⟨hwN, hwB⟩ | ⟨hwN, hwAB⟩)
            · exact ⟨hwN, fun hwA ↦ Finset.disjoint_left.mp hdisj' hwA hwB⟩
            · exact ⟨hwN, fun hwA ↦ hwAB (Or.inl hwA)⟩
        have hdisj_part : Disjoint (G.neighborFinset u ∩ B.erase u)
            (G.neighborFinset u \ (A ∪ B.erase u)) := by
          refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hw1 hw2
          exact hw2.2 (Or.inr hw1.2)
        have hcard_u : (G.neighborFinset u \ A).card =
            (G.neighborFinset u ∩ B.erase u).card +
              (G.neighborFinset u \ (A ∪ B.erase u)).card := by
          rw [hpart, Finset.card_union_of_disjoint hdisj_part]
        push_cast [hcard_u]
        ring
      obtain ⟨hodd_gen, hodd_strict⟩ :=
        partialParityOddComponentsCard_stepLower_eraseB G hmod huA huB
      have hstep_u_le : partialParityStepLower W g u u ≤ 1 := by
        rw [partialParityStepLower_self]; split_ifs <;> omega
      rw [hsum_g, hsum_deg]
      by_cases hle0 : partialParityStepLower W g u u ≤ 0
      · omega
      · have huW : u ∈ W := by
          by_contra hnW
          rw [partialParityStepLower_self] at hle0
          simp only [hnW, ↓reduceIte] at hle0
          omega
        have hgu_eq : g u = -1 := by
          rw [partialParityStepLower_self] at hle0 hstep_u_le
          simp only [huW, ↓reduceIte] at hle0 hstep_u_le
          omega
        by_cases hNB_pos : 1 ≤ (G.neighborFinset u ∩ B.erase u).card
        · omega
        · have hNB_zero : (G.neighborFinset u ∩ B.erase u).card = 0 := by omega
          have hstrict := hodd_strict huW hgu_eq hNB_zero
          omega
    · -- Case 3: u ∉ A and u ∉ B
      have hsumB : ∑ v ∈ B, partialParityStepLower W g u v = ∑ v ∈ B, g v :=
        Finset.sum_congr rfl fun v hv ↦
          partialParityStepLower_of_ne W g (fun hvu ↦ huB (hvu ▸ hv))
      by_cases huW : u ∈ W
      · have hodd : G.partialParityOddComponentsCard W (partialParityStepLower W g u) f
            (A : Set V) (B : Set V) =
            G.partialParityOddComponentsCard W g f (A : Set V) (B : Set V) := by
          rw [partialParityOddComponentsCard_def, partialParityOddComponentsCard_def]
          congr 1; ext C
          simp only [mem_partialParityOddComponents_iff, isPartialParityOddComponent_iff]
          refine and_congr_left fun _ ↦ forall₂_congr fun z _ ↦ forall_congr' fun hzW ↦ ?_
          have hzu : z.val ≠ u := fun heq ↦ hzW (heq ▸ huW)
          rw [partialParityStepLower_of_ne W g hzu]
        have heq : G.partialParityDelta W (partialParityStepLower W g u) f A B =
            G.partialParityDelta W g f A B := by
          rw [partialParityDelta_def, partialParityDelta_def, hsumB, hodd]
        rw [heq]
        exact hdelta A B hdisj
      · let S : Set V := (A : Set V) ∪ (B : Set V)
        let T : Set V := ((insert u A : Finset V) : Set V) ∪ (B : Set V)
        have hT_eq : T = S ∪ {u} := by
          ext x
          simp only [T, S, Set.mem_union, Finset.mem_coe, Finset.mem_insert,
            Set.mem_singleton_iff]
          tauto
        have hST : S ⊆ T := by rw [hT_eq]; exact Set.subset_union_left
        let GS := ((⊤ : G.Subgraph).deleteVerts S).coe
        let GT := ((⊤ : G.Subgraph).deleteVerts T).coe
        have hu_verts : u ∈ ((⊤ : G.Subgraph).deleteVerts S).verts :=
          ⟨Set.mem_univ _, fun h ↦ h.elim huA huB⟩
        let u_ab : ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨u, hu_verts⟩
        let Cu : GS.ConnectedComponent := GS.connectedComponentMk u_ab
        have hCu_not_g : ¬ G.IsPartialParityOddComponent W g f (A : Set V) (B : Set V) Cu := by
          intro hodd_g
          have hgfu := hodd_g.1 u_ab ((ConnectedComponent.mem_supp_iff Cu u_ab).mpr rfl) huW
          dsimp only [u_ab] at hgfu
          omega
        by_cases hCu_g' :
            G.IsPartialParityOddComponent W (partialParityStepLower W g u) f
              (A : Set V) (B : Set V) Cu
        · -- Cu IS g'-odd! Compare with δ^{(g,f)}(insert u A, B) ≥ 0!
          have hg'u_eq_fu : partialParityStepLower W g u u = f u :=
            hCu_g'.1 u_ab ((ConnectedComponent.mem_supp_iff Cu u_ab).mpr rfl) huW
          have hfu_zero : f u = 0 := by
            rw [partialParityStepLower_self] at hg'u_eq_fu
            simp only [huW, ↓reduceIte] at hg'u_eq_fu
            omega
          have hdisj_ins : Disjoint (insert u A) B :=
            Finset.disjoint_insert_left.mpr ⟨huB, hdisj⟩
          have hbase_ins := hdelta (insert u A) B hdisj_ins
          rw [partialParityDelta_eq] at hbase_ins
          rw [Finset.sum_insert huA, hfu_zero, zero_add] at hbase_ins
          rw [partialParityDelta_eq, hsumB]
          have hodd_step :
              G.partialParityOddComponentsCard W (partialParityStepLower W g u) f
                (A : Set V) (B : Set V) =
              G.partialParityOddComponentsCard W g f (A : Set V) (B : Set V) + 1 := by
            rw [partialParityOddComponentsCard_def, partialParityOddComponentsCard_def]
            have hset : G.partialParityOddComponents W (partialParityStepLower W g u) f
                (A : Set V) (B : Set V) =
                insert Cu (G.partialParityOddComponents W g f (A : Set V) (B : Set V)) := by
              ext C
              simp only [mem_partialParityOddComponents_iff, Set.mem_insert_iff]
              by_cases hCCu : C = Cu
              · subst hCCu; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hCu_g'⟩
              · simp only [hCCu, false_or, isPartialParityOddComponent_iff]
                refine and_congr_left fun _ ↦ forall₂_congr fun z hz ↦ forall_congr' fun _ ↦ ?_
                have hzu : z.val ≠ u := fun heq ↦ hCCu <|
                  ConnectedComponent.eq_of_common_vertex hz
                    (by
                      convert (ConnectedComponent.mem_supp_iff Cu u_ab).mpr rfl
                      exact Subtype.ext heq)
                rw [partialParityStepLower_of_ne W g hzu]
            rw [hset, Set.ncard_insert_of_notMem hCu_not_g (Set.toFinite _)]
          have hdeg_ins : ∑ v ∈ B, ((G.neighborFinset v \ insert u A).card : ℤ) +
              ((G.neighborFinset u ∩ B).card : ℤ) =
              ∑ v ∈ B, ((G.neighborFinset v \ A).card : ℤ) := by
            rw [← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_sum]
            congr 1
            have hcard_uB : (G.neighborFinset u ∩ B).card =
                ∑ v ∈ B, if u ∈ G.neighborFinset v \ A then 1 else 0 := by
              rw [Finset.sum_boole]
              congr 1; ext v
              simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff,
                mem_neighborFinset, adj_comm]
              exact ⟨fun ⟨hadj, hvB⟩ ↦ ⟨hvB, hadj, huA⟩, fun ⟨hvB, hadj, _⟩ ↦ ⟨hadj, hvB⟩⟩
            rw [hcard_uB, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hsdiff : G.neighborFinset v \ insert u A = (G.neighborFinset v \ A).erase u := by
              ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_left_comm]
            rw [hsdiff]
            split_ifs with huv
            · exact Finset.card_erase_add_one huv
            · rw [Finset.erase_eq_of_notMem huv, add_zero]
          -- Every g-odd component C of GS (C ≠ Cu) lifts from a g-odd component of GT.
          let oddG : Finset GS.ConnectedComponent :=
            Finset.univ.filter fun C ↦
              G.IsPartialParityOddComponent W g f (A : Set V) (B : Set V) C
          let oddIns : Finset GT.ConnectedComponent :=
            Finset.univ.filter fun C' ↦ G.IsPartialParityOddComponent W g f
              ((insert u A : Finset V) : Set V) (B : Set V) C'
          have hcard_oddG : G.partialParityOddComponentsCard W g f (A : Set V) (B : Set V) =
              oddG.card := by
            rw [partialParityOddComponentsCard_def, Set.ncard_eq_toFinset_card']
            congr 1; ext C; simp [oddG]
          have hcard_oddIns : G.partialParityOddComponentsCard W g f
              ((insert u A : Finset V) : Set V) (B : Set V) = oddIns.card := by
            rw [partialParityOddComponentsCard_def, Set.ncard_eq_toFinset_card']
            congr 1; ext C'; simp [oddIns]
          -- Each C ∈ oddG has C ≠ Cu, so any v ∈ C.supp yields D in GT with
          -- liftIsolatedVertexComp G hST D = C.
          have hC_no_u : ∀ C : GS.ConnectedComponent, C ≠ Cu →
              (∀ z ∈ C.supp, z.val ≠ u) ∧ (∀ z ∈ C.supp, ¬ G.Adj z.val u) := by
            intro C hne
            refine ⟨fun z hz hzu ↦ hne ?_, fun z hz hadj ↦ hne ?_⟩
            · exact ConnectedComponent.eq_of_common_vertex hz
                (by
                  convert (ConnectedComponent.mem_supp_iff Cu u_ab).mpr rfl
                  exact Subtype.ext hzu)
            · have hadj' : GS.Adj z u_ab := deleteVerts_top_coe_adj'.mpr hadj
              rw [ConnectedComponent.mem_supp_iff] at hz
              exact hz.symm.trans (ConnectedComponent.sound hadj'.reachable)
          let oddInsOut : Finset GT.ConnectedComponent :=
            oddIns.filter fun D ↦
              ∀ z ∈ D.supp, (⟨z.val, ⟨Set.mem_univ _, fun hS ↦ z.property.2 (hST hS)⟩⟩ :
                ((⊤ : G.Subgraph).deleteVerts S).verts) ∉ Cu.supp
          let oddInsIn : Finset GT.ConnectedComponent :=
            oddIns.filter fun D ↦
              ¬ ∀ z ∈ D.supp, (⟨z.val, ⟨Set.mem_univ _, fun hS ↦ z.property.2 (hST hS)⟩⟩ :
                ((⊤ : G.Subgraph).deleteVerts S).verts) ∉ Cu.supp
          have hIns_split : oddIns.card = oddInsOut.card + oddInsIn.card :=
            (Finset.card_filter_add_card_filter_not _).symm
          have hoddG_le_out : oddG.card ≤ oddInsOut.card := by
            have hsurj_onto : oddG ⊆ oddInsOut.image (liftIsolatedVertexComp G hST) := by
              intro C hC
              have hC_odd := (Finset.mem_filter.mp hC).2
              have hne : C ≠ Cu := fun heq ↦ hCu_not_g (heq ▸ hC_odd)
              let v := C.nonempty_supp.choose
              have hv : v ∈ C.supp := C.nonempty_supp.choose_spec
              have hvT : v.val ∈ ((⊤ : G.Subgraph).deleteVerts T).verts :=
                ⟨Set.mem_univ _, fun hT ↦ by
                  rw [hT_eq] at hT
                  rcases hT with hS | hvu
                  · exact v.property.2 hS
                  · exact (hC_no_u C hne).1 v hv hvu⟩
              let D : GT.ConnectedComponent := GT.connectedComponentMk ⟨v.val, hvT⟩
              -- Every z ∈ D.supp lifts into C.supp!
              have hD_in_C : ∀ z ∈ D.supp,
                  (⟨z.val, ⟨Set.mem_univ _, fun hS ↦ z.property.2 (hST hS)⟩⟩ :
                    ((⊤ : G.Subgraph).deleteVerts S).verts) ∈ C.supp := by
                intro z hz
                have hrT : GT.Reachable ⟨v.val, hvT⟩ z :=
                  ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff D z).mp hz).symm
                have hrS := reachable_deleteVerts_mono hST hrT
                rw [ConnectedComponent.mem_supp_iff] at hv ⊢
                exact (ConnectedComponent.sound hrS).symm.trans hv
              have hD_no_u : ∀ z ∈ D.supp, ¬ G.Adj z.val u := fun z hz ↦
                (hC_no_u C hne).2 _ (hD_in_C z hz)
              -- Hence liftIsolatedVertexComp G hST D = C!
              have hliftD : liftIsolatedVertexComp G hST D = C := by
                let w := D.nonempty_supp.choose
                have hw : w ∈ D.supp := D.nonempty_supp.choose_spec
                exact (ConnectedComponent.mem_supp_iff C _).mp (hD_in_C w hw)
              -- And D.supp has the exact same vertex image as C.supp!
              have hsupp_eq : (Set.toFinite D.supp).toFinset.image Subtype.val =
                  (Set.toFinite C.supp).toFinset.image Subtype.val := by
                ext x
                simp only [Finset.mem_image, Set.Finite.mem_toFinset]
                constructor
                · rintro ⟨z, hz, rfl⟩
                  exact ⟨_, hD_in_C z hz, rfl⟩
                · rintro ⟨z, hz, rfl⟩
                  have hz' : z ∈ (liftIsolatedVertexComp G hST D).supp := hliftD ▸ hz
                  obtain ⟨hzT, hzD⟩ :=
                    (mem_supp_liftIsolatedVertexComp_iff hT_eq D hD_no_u z).mp hz'
                  exact ⟨⟨z.val, hzT⟩, hzD, rfl⟩
              have hD_oddIns : D ∈ oddIns := by
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_, ?_⟩
                · intro z hz hzW
                  exact hC_odd.1 _ (hD_in_C z hz) hzW
                · have hwt_DC : G.partialParityCompWeight f
                      ((insert u A : Finset V) : Set V) (B : Set V) D =
                      G.partialParityCompWeight f (A : Set V) (B : Set V) C := by
                    rw [partialParityCompWeight_eq, partialParityCompWeight_eq]
                    have h1 : ∑ z ∈ (Set.toFinite D.supp).toFinset, f z.val =
                        ∑ z ∈ (Set.toFinite C.supp).toFinset, f z.val := by
                      rw [← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ Subtype.ext h),
                        ← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ Subtype.ext h), hsupp_eq]
                    rw [h1, hsupp_eq]
                  rw [hwt_DC]
                  exact hC_odd.2
              have hD_out : D ∈ oddInsOut := by
                rw [Finset.mem_filter]
                refine ⟨hD_oddIns, fun z hz hzCu ↦ hne ?_⟩
                exact ConnectedComponent.eq_of_common_vertex (hD_in_C z hz) hzCu
              exact Finset.mem_image.mpr ⟨D, hD_out, hliftD⟩
            exact (Finset.card_le_card hsurj_onto).trans Finset.card_image_le
          by_cases huB_pos : 1 ≤ (G.neighborFinset u ∩ B).card
          · -- Subcase 3a: (G.neighborFinset u ∩ B).card ≥ 1!
            omega
          · -- Subcase 3b: (G.neighborFinset u ∩ B).card = 0!
            -- Show 1 ≤ oddInsIn.card!
            have huB_zero : (G.neighborFinset u ∩ B).card = 0 := by omega
            -- Consider all components D of GT whose lifted vertices lie in Cu.supp!
            let inCuComps : Finset GT.ConnectedComponent :=
              Finset.univ.filter fun D ↦
                ∃ z ∈ D.supp, (⟨z.val, ⟨Set.mem_univ _, fun hS ↦ z.property.2 (hST hS)⟩⟩ :
                  ((⊤ : G.Subgraph).deleteVerts S).verts) ∈ Cu.supp
            -- Note: if D ∈ inCuComps, then EVERY z ∈ D.supp lifts into Cu.supp!
            have hinCu_all : ∀ D ∈ inCuComps, ∀ z ∈ D.supp,
                (⟨z.val, ⟨Set.mem_univ _, fun hS ↦ z.property.2 (hST hS)⟩⟩ :
                  ((⊤ : G.Subgraph).deleteVerts S).verts) ∈ Cu.supp := by
              intro D hD z hz
              obtain ⟨ _, ⟨z₀, hz₀, hz₀Cu⟩⟩ := Finset.mem_filter.mp hD
              have hrT : GT.Reachable z₀ z :=
                ConnectedComponent.eq.mp
                  (((ConnectedComponent.mem_supp_iff D z₀).mp hz₀).trans
                    ((ConnectedComponent.mem_supp_iff D z).mp hz).symm)
              have hrS := reachable_deleteVerts_mono hST hrT
              rw [ConnectedComponent.mem_supp_iff] at hz₀Cu ⊢
              exact (ConnectedComponent.sound hrS).symm.trans hz₀Cu
            -- Partition V(Cu) = insert u (biUnion_{D ∈ inCuComps} V(D))!
            let S_Cu := (Set.toFinite Cu.supp).toFinset.image Subtype.val
            let S_D (D : GT.ConnectedComponent) : Finset V :=
              (Set.toFinite D.supp).toFinset.image Subtype.val
            have hCu_part : S_Cu = insert u (inCuComps.biUnion S_D) := by
              ext x
              simp only [S_Cu, S_D, Finset.mem_image, Set.Finite.mem_toFinset,
                Finset.mem_insert, Finset.mem_biUnion]
              constructor
              · rintro ⟨z, hz, rfl⟩
                by_cases hzu : z.val = u
                · exact Or.inl hzu
                · have hzT : z.val ∈ ((⊤ : G.Subgraph).deleteVerts T).verts :=
                    ⟨Set.mem_univ _, fun hT ↦ by
                      rw [hT_eq] at hT
                      rcases hT with hS | hvu
                      · exact z.property.2 hS
                      · exact hzu hvu⟩
                  let D := GT.connectedComponentMk ⟨z.val, hzT⟩
                  have hzD : ⟨z.val, hzT⟩ ∈ D.supp :=
                    (ConnectedComponent.mem_supp_iff D _).mpr rfl
                  have hDin : D ∈ inCuComps := by
                    rw [Finset.mem_filter]
                    exact ⟨Finset.mem_univ _, ⟨z.val, hzT⟩, hzD, hz⟩
                  exact Or.inr ⟨D, hDin, ⟨z.val, hzT⟩, hzD, rfl⟩
              · rintro (rfl | ⟨D, hDin, z, hzD, rfl⟩)
                · exact ⟨u_ab, (ConnectedComponent.mem_supp_iff Cu u_ab).mpr rfl, rfl⟩
                · exact ⟨_, hinCu_all D hDin z hzD, rfl⟩
            have hu_not_bi : u ∉ inCuComps.biUnion S_D := by
              simp only [S_D, Finset.mem_biUnion, Finset.mem_image, Set.Finite.mem_toFinset]
              rintro ⟨_, _, z, _, hzu⟩
              have huT : u ∈ T := hT_eq ▸ Or.inr rfl
              exact z.property.2 (hzu ▸ huT)
            have hSD_disj : ∀ D₁ ∈ inCuComps, ∀ D₂ ∈ inCuComps, D₁ ≠ D₂ →
                Disjoint (S_D D₁) (S_D D₂) := by
              intro D₁ _ D₂ _ hne
              refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hne ?_
              simp only [S_D, Finset.mem_image, Set.Finite.mem_toFinset] at hx1 hx2
              obtain ⟨z₁, hz₁, rfl⟩ := hx1
              obtain ⟨z₂, hz₂, heq⟩ := hx2
              exact ConnectedComponent.eq_of_common_vertex hz₁
                (by convert hz₂ using 1; exact Subtype.ext heq.symm)
            have hsum_wt : ∑ D ∈ inCuComps,
                G.partialParityCompWeight f ((insert u A : Finset V) : Set V) (B : Set V) D =
                G.partialParityCompWeight f (A : Set V) (B : Set V) Cu := by
              have hB_fin : (Set.toFinite (B : Set V)).toFinset = B := by ext x; simp
              rw [partialParityCompWeight_eq]
              have hCu_sum : ∑ z ∈ (Set.toFinite Cu.supp).toFinset, f z.val = ∑ x ∈ S_Cu, f x :=
                (Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)).symm
              have hCu_cross :
                  G.crossEdgeCount ((Set.toFinite Cu.supp).toFinset.image Subtype.val) B =
                  G.crossEdgeCount S_Cu B := rfl
              rw [hB_fin, hCu_sum, hCu_cross, hCu_part, Finset.sum_insert hu_not_bi,
                hfu_zero, zero_add, Finset.sum_biUnion hSD_disj]
              have hdisj_u : Disjoint ({u} : Finset V) (inCuComps.biUnion S_D) :=
                Finset.disjoint_singleton_left.mpr hu_not_bi
              have hins : insert u (inCuComps.biUnion S_D) =
                  ({u} : Finset V) ∪ inCuComps.biUnion S_D := by ext x; simp
              have huB_cross : G.crossEdgeCount {u} B = 0 := by
                rw [crossEdgeCount_eq_sum_neighborFinset, Finset.sum_singleton]
                exact huB_zero
              rw [hins, crossEdgeCount_union_left G hdisj_u, huB_cross, zero_add,
                crossEdgeCount_biUnion_left' G inCuComps S_D B hSD_disj]
              push_cast
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun D _ ↦ ?_
              rw [partialParityCompWeight_eq, hB_fin]
              have hD_sum : ∑ z ∈ (Set.toFinite D.supp).toFinset, f z.val = ∑ x ∈ S_D D, f x :=
                (Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)).symm
              exact congrArg (· + (G.crossEdgeCount (S_D D) B : ℤ)) hD_sum
            have hex_odd_D : ∃ D ∈ inCuComps,
                G.partialParityCompWeight f ((insert u A : Finset V) : Set V) (B : Set V) D ≡
                  1 [ZMOD 2] := by
              by_contra hall_even
              push Not at hall_even
              have hzero_each : ∀ D ∈ inCuComps,
                  G.partialParityCompWeight f ((insert u A : Finset V) : Set V) (B : Set V) D ≡
                  0 [ZMOD 2] := by
                intro D hD
                have hnot1 := hall_even D hD
                rw [Int.ModEq] at hnot1 ⊢
                omega
              have hsum_even : ∀ s : Finset GT.ConnectedComponent,
                  (∀ D ∈ s,
                    G.partialParityCompWeight f ((insert u A : Finset V) : Set V) (B : Set V) D ≡
                    0 [ZMOD 2]) →
                  ∑ D ∈ s,
                    G.partialParityCompWeight f ((insert u A : Finset V) : Set V) (B : Set V) D ≡
                    0 [ZMOD 2] := by
                intro s
                induction s using Finset.induction_on with
                | empty => intro _; simp
                | @insert a s ha ih =>
                  intro hs
                  rw [Finset.sum_insert ha]
                  have h := (hs a (Finset.mem_insert_self a s)).add
                    (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
                  rwa [zero_add] at h
              have htot_even := hsum_even inCuComps hzero_each
              rw [hsum_wt] at htot_even
              have h1 := htot_even.symm.trans hCu_g'.2
              norm_num [Int.ModEq] at h1
            obtain ⟨D, hDin, hDwt⟩ := hex_odd_D
            have hD_in_oddInsIn : D ∈ oddInsIn := by
              rw [Finset.mem_filter]
              refine ⟨?_, ?_⟩
              · rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_, hDwt⟩
                intro z hz hzW
                have hzCu := hinCu_all D hDin z hz
                have hu_in_ins : u ∈ ((insert u A : Finset V) : Set V) ∪ (B : Set V) :=
                  Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self u A))
                have hzu : z.val ≠ u := fun heq ↦ by
                  have hz_not := z.property.2
                  rw [heq] at hz_not
                  exact hz_not hu_in_ins
                have hgf' := hCu_g'.1 _ hzCu hzW
                rwa [partialParityStepLower_of_ne W g hzu] at hgf'
              · push Not
                exact (Finset.mem_filter.mp hDin).2
            have hpos_in : 1 ≤ oddInsIn.card := Finset.card_pos.mpr ⟨D, hD_in_oddInsIn⟩
            omega
        · -- Cu is NOT g'-odd either!
          have hodd : G.partialParityOddComponentsCard W (partialParityStepLower W g u) f
              (A : Set V) (B : Set V) =
              G.partialParityOddComponentsCard W g f (A : Set V) (B : Set V) := by
            rw [partialParityOddComponentsCard_def, partialParityOddComponentsCard_def]
            congr 1; ext C
            simp only [mem_partialParityOddComponents_iff]
            by_cases hCCu : C = Cu
            · subst hCCu; exact ⟨fun h ↦ False.elim (hCu_g' h), fun h ↦ False.elim (hCu_not_g h)⟩
            · simp only [isPartialParityOddComponent_iff]
              refine and_congr_left fun _ ↦ forall₂_congr fun z hz ↦ forall_congr' fun _ ↦ ?_
              have hzu : z.val ≠ u := fun heq ↦ hCCu <|
                ConnectedComponent.eq_of_common_vertex hz
                  (by
                    convert (ConnectedComponent.mem_supp_iff Cu u_ab).mpr rfl
                    exact Subtype.ext heq)
              rw [partialParityStepLower_of_ne W g hzu]
          have heq : G.partialParityDelta W (partialParityStepLower W g u) f A B =
              G.partialParityDelta W g f A B := by
            rw [partialParityDelta_def, partialParityDelta_def, hsumB, hodd]
          rw [heq]
          exact hdelta A B hdisj

/-- Inductive lower clamping: raises any negative values of `g` to obtain `0 ≤ g₁ v ≤ f v`
while preserving parity on `W`, nonnegativity of `δ_G(A, B)` on all disjoint `(A, B)`, and
reflecting partial parity factors back to `(g, f)`. -/
theorem exists_nonneg_lower_of_forall_partialParityDelta_nonneg (G : SimpleGraph V)
    [G.LocallyFinite] {W : Set V} {g f : V → ℤ} (hgf : ∀ v, g v ≤ f v)
    (hmod : ∀ v ∈ W, g v ≡ f v [ZMOD 2])
    (hdelta : ∀ A B : Finset V, Disjoint A B → 0 ≤ G.partialParityDelta W g f A B) :
    ∃ g₁ : V → ℤ, (∀ v, 0 ≤ g₁ v) ∧ (∀ v, g₁ v ≤ f v) ∧
      (∀ v ∈ W, g₁ v ≡ f v [ZMOD 2]) ∧
      (∀ A B : Finset V, Disjoint A B → 0 ≤ G.partialParityDelta W g₁ f A B) ∧
      (G.HasPartialParityFactor W g₁ f → G.HasPartialParityFactor W g f) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let negDeficit (h : V → ℤ) : ℕ := ∑ v : V, (-min (h v) 0).toNat
  suffices ∀ (N : ℕ) (h : V → ℤ), negDeficit h = N →
      (∀ v, h v ≤ f v) → (∀ v ∈ W, h v ≡ f v [ZMOD 2]) →
      (∀ A B : Finset V, Disjoint A B → 0 ≤ G.partialParityDelta W h f A B) →
      ∃ g₁ : V → ℤ, (∀ v, 0 ≤ g₁ v) ∧ (∀ v, g₁ v ≤ f v) ∧
        (∀ v ∈ W, g₁ v ≡ f v [ZMOD 2]) ∧
        (∀ A B : Finset V, Disjoint A B → 0 ≤ G.partialParityDelta W g₁ f A B) ∧
        (G.HasPartialParityFactor W g₁ f → G.HasPartialParityFactor W h f) from
    this (negDeficit g) g rfl hgf hmod hdelta
  intro N
  refine Nat.strongRecOn N fun N ih h hN hhf hmod_h hdelta_h ↦ ?_
  by_cases hex : ∃ u : V, h u < 0
  · obtain ⟨u, hu⟩ := hex
    let h' := partialParityStepLower W h u
    obtain ⟨hh'f, hdelta_h'⟩ := partialParityDelta_stepLower_nonneg G hhf hmod_h hdelta_h hu
    have hmod_h' := partialParityStepLower_modEq_two hmod_h u
    have hlt : negDeficit h' < N := by
      rw [← hN]
      dsimp only [negDeficit]
      refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨u, Finset.mem_univ u, ?_⟩
      · by_cases hvu : v = u
        · subst hvu
          dsimp only [h']
          rw [partialParityStepLower_self]
          split_ifs <;> omega
        · dsimp only [h']
          rw [partialParityStepLower_of_ne W h hvu]
      · dsimp only [h']
        rw [partialParityStepLower_self]
        split_ifs <;> omega
    obtain ⟨g₁, hg₁0, hg₁f, hg₁mod, hg₁delta, hg₁fac⟩ :=
      ih (negDeficit h') hlt h' rfl hh'f hmod_h' hdelta_h'
    refine ⟨g₁, hg₁0, hg₁f, hg₁mod, hg₁delta, fun hfac ↦ ?_⟩
    obtain ⟨F, hF⟩ := hg₁fac hfac
    exact ⟨F, hF.of_partialParityStepLower⟩
  · push Not at hex
    exact ⟨h, hex, hhf, hmod_h, hdelta_h, id⟩

/-- Combined lower-and-upper clamping reduction: given integer bounds `(g, f)` with `g ≤ f`,
`g ≡ f [ZMOD 2]` on `W`, and `δ_G(A, B) ≥ 0` on all disjoint `(A, B)`, produces natural bounds
`g', f' : V → ℕ` with `g' v ≤ f' v ≤ G.degree v`, `(g' v : ℤ) ≡ (f' v : ℤ) [ZMOD 2]` on `W`,
`δ_G^{(g', f')}(A, B) ≥ 0` on all disjoint `(A, B)`, and factor reflection to `(g, f)`. -/
theorem exists_clamped_of_forall_partialParityDelta_nonneg (G : SimpleGraph V)
    [G.LocallyFinite] {W : Set V} {g f : V → ℤ} (hgf : ∀ v, g v ≤ f v)
    (hmod : ∀ v ∈ W, g v ≡ f v [ZMOD 2])
    (hdelta : ∀ A B : Finset V, Disjoint A B → 0 ≤ G.partialParityDelta W g f A B) :
    ∃ g' f' : V → ℕ, (∀ v, g' v ≤ f' v) ∧ (∀ v, f' v ≤ G.degree v) ∧
      (∀ v ∈ W, (g' v : ℤ) ≡ (f' v : ℤ) [ZMOD 2]) ∧
      (∀ A B : Finset V, Disjoint A B →
        0 ≤ G.partialParityDelta W (fun v ↦ (g' v : ℤ)) (fun v ↦ (f' v : ℤ)) A B) ∧
      (G.HasPartialParityFactor W (fun v ↦ (g' v : ℤ)) (fun v ↦ (f' v : ℤ)) →
        G.HasPartialParityFactor W g f) := by
  -- Step 1: Lower-clamp g to g₁ ≥ 0
  obtain ⟨g₁, hg₁0, hg₁f, hg₁mod, hg₁delta, hg₁fac⟩ :=
    exists_nonneg_lower_of_forall_partialParityDelta_nonneg G hgf hmod hdelta
  -- Step 2: Dualize (g₁, f) ↦ (d_G - f, d_G - g₁)
  let g₁_dual : V → ℤ := fun v ↦ (G.degree v : ℤ) - f v
  let f₁_dual : V → ℤ := fun v ↦ (G.degree v : ℤ) - g₁ v
  have hdual_le : ∀ v, g₁_dual v ≤ f₁_dual v := fun v ↦ by
    dsimp only [g₁_dual, f₁_dual]; have := hg₁f v; omega
  have hdual_mod : ∀ v ∈ W, g₁_dual v ≡ f₁_dual v [ZMOD 2] := by
    intro v hv
    dsimp only [g₁_dual, f₁_dual]
    exact (Int.ModEq.refl (G.degree v : ℤ)).sub (hg₁mod v hv).symm
  have hdual_delta : ∀ A B : Finset V, Disjoint A B →
      0 ≤ G.partialParityDelta W g₁_dual f₁_dual A B := by
    intro A B hAB
    rw [partialParityDelta_dual G hg₁mod hAB]
    exact hg₁delta B A hAB.symm
  -- Step 3: Lower-clamp g₁_dual to g₂_dual ≥ 0
  obtain ⟨g₂_dual, hg₂0, hg₂le, hg₂mod, hg₂delta, hg₂fac⟩ :=
    exists_nonneg_lower_of_forall_partialParityDelta_nonneg G hdual_le hdual_mod hdual_delta
  -- Step 4: Dualize back: g'(v) = g₁(v).toNat, f'(v) = (d_G(v) - g₂_dual(v)).toNat
  let g' : V → ℕ := fun v ↦ g₁ v |>.toNat
  let f' : V → ℕ := fun v ↦ ((G.degree v : ℤ) - g₂_dual v).toNat
  have hg'_cast : (fun v ↦ (g' v : ℤ)) = g₁ := by
    ext v; dsimp only [g']; have := hg₁0 v; omega
  have hf'_cast : (fun v ↦ (f' v : ℤ)) = fun v ↦ (G.degree v : ℤ) - g₂_dual v := by
    ext v
    dsimp only [f']
    have h1 := hg₂le v
    dsimp only [f₁_dual] at h1
    have h2 := hg₁0 v
    omega
  refine ⟨g', f', fun v ↦ ?_, fun v ↦ ?_, fun v hv ↦ ?_, fun A B hAB ↦ ?_, fun hfac ↦ ?_⟩
  · have h1 := hg₂le v
    dsimp only [f₁_dual] at h1
    have h2 := hg₁0 v
    dsimp only [g', f']
    omega
  · have h0 := hg₂0 v
    dsimp only [f']
    omega
  · have hm := hg₂mod v hv
    dsimp only [f₁_dual] at hm
    have hc1 : (g' v : ℤ) = g₁ v := congrFun hg'_cast v
    have hc2 : (f' v : ℤ) = (G.degree v : ℤ) - g₂_dual v := congrFun hf'_cast v
    rw [hc1, hc2]
    rw [Int.ModEq] at hm ⊢
    omega
  · rw [hg'_cast, hf'_cast]
    -- Here g₁ v = d_G(v) - f₁_dual(v) and d_G(v) - g₂_dual(v) dualizes (g₂_dual, f₁_dual).
    have hg₁_eq : g₁ = fun v ↦ (G.degree v : ℤ) - f₁_dual v := by
      ext v; dsimp only [f₁_dual]; ring
    rw [hg₁_eq, partialParityDelta_dual G hg₂mod hAB]
    exact hg₂delta B A hAB.symm
  · rw [hg'_cast, hf'_cast] at hfac
    apply hg₁fac
    rw [← hasPartialParityFactor_sdiff_iff]
    apply hg₂fac
    rw [← hasPartialParityFactor_sdiff_iff]
    convert hfac using 1
    ext v; dsimp only [f₁_dual]; ring

end Clamping

section Witnesses

/-- Positive witness: clamping wide bounds `(-1, 3)` on `K₂` with `W = {0}` produces natural
bounds admitting a partial parity factor. -/
theorem hasPartialParityFactor_clamped_top_fin_two :
    ∃ g' f' : Fin 2 → ℕ, (∀ v, g' v ≤ f' v) ∧
      (∀ v, f' v ≤ (⊤ : SimpleGraph (Fin 2)).degree v) ∧
      (⊤ : SimpleGraph (Fin 2)).HasPartialParityFactor ({0} : Set (Fin 2))
        (fun v ↦ (g' v : ℤ)) (fun v ↦ (f' v : ℤ)) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ le_rfl, fun v ↦ ?_, hasPartialParityFactor_top_fin_two⟩
  fin_cases v <;> decide

/-- Negative witness: on the edgeless graph on `Fin 2`, natural bounds `(1, 1)` exceed the vertex
degree `0` and admit no partial parity factor. -/
theorem not_hasPartialParityFactor_clamped_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).HasPartialParityFactor ({0} : Set (Fin 2))
      (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ)) :=
  not_hasPartialParityFactor_bot_fin_two

end Witnesses

end SimpleGraph
