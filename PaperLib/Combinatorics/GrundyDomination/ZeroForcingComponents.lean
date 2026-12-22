module

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing

/-!
# Connected-Component Decomposition and Minimal Zero Forcing Sets

Reusable foundations for decomposing the graph zero forcing process across
adjacency-closed vertex subsets, disjoint unions, and connected components, together with the
Amos--Caro--Davila--Pepper uncolored-neighbor theorem for inclusion-minimal and minimum zero
forcing sets.

## Main declarations

- **Adjacency-closed subsets & connected components**:
  `SimpleGraph.zeroForces_induce_iff_of_closed`,
  `SimpleGraph.zeroForcingStep_inter_of_closed`,
  `SimpleGraph.zeroForcingClosure_inter_of_closed`,
  `SimpleGraph.zeroForcingStep_inter_connectedComponent_supp`,
  `SimpleGraph.zeroForcingClosure_inter_connectedComponent_supp`,
  `SimpleGraph.isZeroForcingSet_iff_forall_connectedComponent`.
- **Disjoint-union and connected-component additivity**:
  `SimpleGraph.zeroForcingStep_sum_preimage_inl`,
  `SimpleGraph.zeroForcingStep_sum_preimage_inr`,
  `SimpleGraph.isZeroForcingSet_sum_iff`,
  `SimpleGraph.zeroForcingNumber_sum`,
  `SimpleGraph.zeroForcingNumber_eq_sum_connectedComponent`,
  `SimpleGraph.zeroForcingNumber_eq_finsum_connectedComponent`,
  `SimpleGraph.zeroForcingNumber_induce_biUnion_connectedComponent`.
- **Inclusion-minimal zero forcing sets & uncolored-neighbor theorem**:
  `SimpleGraph.IsMinimalZeroForcingSet`,
  `SimpleGraph.isMinimalZeroForcingSet_def`,
  `SimpleGraph.isMinimalZeroForcingSet_iff`,
  `SimpleGraph.isMinimalZeroForcingSet_iff_sdiff_singleton`,
  `SimpleGraph.IsMinimalZeroForcingSet.of_ncard_eq_zeroForcingNumber`,
  `SimpleGraph.Iso.isMinimalZeroForcingSet_image_iff`,
  `SimpleGraph.exists_adj_notMem_of_isMinimalZeroForcingSet`,
  `SimpleGraph.exists_adj_notMem_of_ncard_eq_zeroForcingNumber`,
  `SimpleGraph.exists_adj_notMem_of_minDegree_pos`.
- **Concrete `[Nontrivial]` witnesses & sharpness**:
  `SimpleGraph.zeroForcingNumber_pathGraph_two_sum_pathGraph_two`,
  `SimpleGraph.isMinimalZeroForcingSet_pathGraph_three`,
  `SimpleGraph.not_isMinimalZeroForcingSet_pathGraph_three`,
  `SimpleGraph.witness_adj_notMem_pathGraph_three`,
  `SimpleGraph.sharpness_not_mem_pathGraph_two`,
  `SimpleGraph.sharpness_isolated_bot_fin_two`.

## References

* Aida Abiad, Pax Mallee, *Propagation processes on (hyper)graphs: where zero forcing and
  burning meet*, arXiv:2602.13149 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Adjacency-Closed Subsets and Connected-Component Decomposition -/

section ClosedDecomp

variable {V : Type*}

/-- On an adjacency-closed subset `S` of `G` (a union of connected components), vertex `u`
zero-forces `v` from `Subtype.val ⁻¹' B` in `G.induce S` if and only if `u.1` zero-forces `v.1`
from `B` in `G`. -/
theorem zeroForces_induce_iff_of_closed {G : SimpleGraph V} {S : Set V}
    (hS : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) (B : Set V) (u v : S) :
    (G.induce S).ZeroForces (Subtype.val ⁻¹' B) u v ↔ G.ZeroForces B u.val v.val := by
  simp only [zeroForces_iff, Set.mem_preimage, induce_adj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h w haw hwB
    exact congrArg Subtype.val (h ⟨w, hS u.val u.property w haw⟩ haw hwB)
  · intro h w haw hwB
    exact Subtype.ext (h w.val haw hwB)

/-- One synchronous forcing round in `G` restricts cleanly to any adjacency-closed subset `S`. -/
theorem zeroForcingStep_inter_of_closed {G : SimpleGraph V} {S : Set V}
    (hS : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) (B : Set V) :
    G.zeroForcingStep B ∩ S =
      Subtype.val '' ((G.induce S).zeroForcingStep (Subtype.val ⁻¹' B)) := by
  ext v
  simp only [Set.mem_inter_iff, mem_zeroForcingStep, Set.mem_image, Subtype.exists,
    Set.mem_preimage, exists_and_right, exists_eq_right]
  refine ⟨fun ⟨hv, hvS⟩ ↦ ⟨hvS, ?_⟩, fun ⟨hvS, hv⟩ ↦ ⟨?_, hvS⟩⟩
  · rcases hv with hvB | ⟨u, hzf⟩
    · exact Or.inl hvB
    · have huS : u ∈ S := hS v hvS u hzf.2.2.1.symm
      exact Or.inr ⟨u, huS, (zeroForces_induce_iff_of_closed hS B ⟨u, huS⟩ ⟨v, hvS⟩).mpr hzf⟩
  · rcases hv with hvB | ⟨u, huS, hzf⟩
    · exact Or.inl hvB
    · exact Or.inr ⟨u, (zeroForces_induce_iff_of_closed hS B ⟨u, huS⟩ ⟨v, hvS⟩).mp hzf⟩

private lemma zeroForcingStep_iterate_inter_of_closed {G : SimpleGraph V} {S : Set V}
    (hS : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) (B : Set V) (n : ℕ) :
    (G.zeroForcingStep)^[n] B ∩ S =
      Subtype.val '' (((G.induce S).zeroForcingStep)^[n] (Subtype.val ⁻¹' B)) := by
  induction n with
  | zero =>
    ext v
    simp only [Function.iterate_zero, id_eq, Set.mem_inter_iff, Set.mem_image, Subtype.exists,
      Set.mem_preimage, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hvB, hvS⟩ ↦ ⟨hvS, hvB⟩, fun ⟨hvS, hvB⟩ ↦ ⟨hvB, hvS⟩⟩
  | succ n ih =>
    have hpre : Subtype.val ⁻¹' ((G.zeroForcingStep)^[n] B) =
        ((G.induce S).zeroForcingStep)^[n] (Subtype.val ⁻¹' B) := by
      ext x
      have hmem : x.val ∈ (G.zeroForcingStep)^[n] B ∩ S ↔
          x.val ∈ Subtype.val '' (((G.induce S).zeroForcingStep)^[n] (Subtype.val ⁻¹' B)) :=
        Set.ext_iff.mp ih x.val
      simpa [Set.mem_inter_iff, x.property, Subtype.val_injective.mem_set_image] using hmem
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      zeroForcingStep_inter_of_closed hS ((G.zeroForcingStep)^[n] B), hpre]

/-- The zero forcing closure in `G` restricts cleanly to any adjacency-closed subset `S`. -/
theorem zeroForcingClosure_inter_of_closed {G : SimpleGraph V} {S : Set V}
    (hS : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) (B : Set V) :
    G.zeroForcingClosure B ∩ S =
      Subtype.val '' ((G.induce S).zeroForcingClosure (Subtype.val ⁻¹' B)) := by
  rw [zeroForcingClosure_def, zeroForcingClosure_def, Set.iUnion_inter, Set.image_iUnion]
  exact Set.iUnion_congr fun n ↦ zeroForcingStep_iterate_inter_of_closed hS B n

/-- One synchronous forcing round in `G` restricts cleanly to each connected component `c`. -/
theorem zeroForcingStep_inter_connectedComponent_supp (G : SimpleGraph V)
    (c : G.ConnectedComponent) (B : Set V) :
    G.zeroForcingStep B ∩ c.supp =
      Subtype.val '' ((G.induce c.supp).zeroForcingStep (Subtype.val ⁻¹' B)) :=
  zeroForcingStep_inter_of_closed (fun _ hu _ hadj ↦ c.mem_supp_of_adj_mem_supp hu hadj) B

/-- The zero forcing closure in `G` restricts cleanly to each connected component `c`. -/
theorem zeroForcingClosure_inter_connectedComponent_supp (G : SimpleGraph V)
    (c : G.ConnectedComponent) (B : Set V) :
    G.zeroForcingClosure B ∩ c.supp =
      Subtype.val '' ((G.induce c.supp).zeroForcingClosure (Subtype.val ⁻¹' B)) :=
  zeroForcingClosure_inter_of_closed (fun _ hu _ hadj ↦ c.mem_supp_of_adj_mem_supp hu hadj) B

/-- A vertex set `B` is a zero forcing set of `G` if and only if its restriction to every connected
component `c` is a zero forcing set of `G.induce c.supp`. -/
theorem isZeroForcingSet_iff_forall_connectedComponent (G : SimpleGraph V) (B : Set V) :
    G.IsZeroForcingSet B ↔
      ∀ c : G.ConnectedComponent, (G.induce c.supp).IsZeroForcingSet (Subtype.val ⁻¹' B) := by
  simp only [isZeroForcingSet_iff]
  refine ⟨fun h c ↦ ?_, fun h ↦ ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hx : x.val ∈ G.zeroForcingClosure B ∩ c.supp := ⟨h ▸ Set.mem_univ x.val, x.property⟩
    rw [G.zeroForcingClosure_inter_connectedComponent_supp c B] at hx
    exact Subtype.val_injective.mem_set_image.mp hx
  · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    let c : G.ConnectedComponent := G.connectedComponentMk v
    have hv : v ∈ c.supp := rfl
    have hmem : v ∈ Subtype.val '' ((G.induce c.supp).zeroForcingClosure (Subtype.val ⁻¹' B)) :=
      ⟨⟨v, hv⟩, (h c) ▸ Set.mem_univ _, rfl⟩
    rw [← G.zeroForcingClosure_inter_connectedComponent_supp c B] at hmem
    exact hmem.1

end ClosedDecomp

/-! ### 2. Disjoint-Union and Connected-Component Additivity -/

section Additivity

variable {V W : Type*}

/-- One synchronous forcing round in `G ⊕g H` pulls back along `Sum.inl` to one round in `G`. -/
theorem zeroForcingStep_sum_preimage_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (B : Set (V ⊕ W)) :
    Sum.inl ⁻¹' ((G ⊕g H).zeroForcingStep B) = G.zeroForcingStep (Sum.inl ⁻¹' B) := by
  ext v
  simp only [Set.mem_preimage, mem_zeroForcingStep, zeroForces_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨u, huB, hvB, hadj, huniq⟩
    rcases u with u | u
    · refine ⟨u, huB, hvB, sum_adj_inl.mp hadj, fun w haw hwB ↦ ?_⟩
      exact Sum.inl.inj (huniq (.inl w) (sum_adj_inl.mpr haw) hwB)
    · exact absurd hadj (by simp)
  · rintro ⟨u, huB, hvB, hadj, huniq⟩
    refine ⟨.inl u, huB, hvB, sum_adj_inl.mpr hadj, fun w haw hwB ↦ ?_⟩
    rcases w with w | w
    · exact congrArg Sum.inl (huniq w (sum_adj_inl.mp haw) hwB)
    · exact absurd haw (by simp)

/-- One synchronous forcing round in `G ⊕g H` pulls back along `Sum.inr` to one round in `H`. -/
theorem zeroForcingStep_sum_preimage_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (B : Set (V ⊕ W)) :
    Sum.inr ⁻¹' ((G ⊕g H).zeroForcingStep B) = H.zeroForcingStep (Sum.inr ⁻¹' B) := by
  ext w
  simp only [Set.mem_preimage, mem_zeroForcingStep, zeroForces_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨u, huB, hwB, hadj, huniq⟩
    rcases u with u | u
    · exact absurd hadj (by simp)
    · refine ⟨u, huB, hwB, sum_adj_inr.mp hadj, fun z haz hzB ↦ ?_⟩
      exact Sum.inr.inj (huniq (.inr z) (sum_adj_inr.mpr haz) hzB)
  · rintro ⟨u, huB, hwB, hadj, huniq⟩
    refine ⟨.inr u, huB, hwB, sum_adj_inr.mpr hadj, fun z haz hzB ↦ ?_⟩
    rcases z with z | z
    · exact absurd haz (by simp)
    · exact congrArg Sum.inr (huniq z (sum_adj_inr.mp haz) hzB)

private lemma zeroForcingStep_iterate_sum_preimage_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (B : Set (V ⊕ W)) (n : ℕ) :
    Sum.inl ⁻¹' (((G ⊕g H).zeroForcingStep)^[n] B) =
      (G.zeroForcingStep)^[n] (Sum.inl ⁻¹' B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      zeroForcingStep_sum_preimage_inl, ih]

private lemma zeroForcingStep_iterate_sum_preimage_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (B : Set (V ⊕ W)) (n : ℕ) :
    Sum.inr ⁻¹' (((G ⊕g H).zeroForcingStep)^[n] B) =
      (H.zeroForcingStep)^[n] (Sum.inr ⁻¹' B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      zeroForcingStep_sum_preimage_inr, ih]

/-- A subset `B` of `V ⊕ W` is a zero forcing set of `G ⊕g H` if and only if its left and right
preimages are zero forcing sets of `G` and `H`. -/
theorem isZeroForcingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (B : Set (V ⊕ W)) :
    (G ⊕g H).IsZeroForcingSet B ↔
      G.IsZeroForcingSet (Sum.inl ⁻¹' B) ∧ H.IsZeroForcingSet (Sum.inr ⁻¹' B) := by
  have hcl_inl : Sum.inl ⁻¹' ((G ⊕g H).zeroForcingClosure B) =
      G.zeroForcingClosure (Sum.inl ⁻¹' B) := by
    rw [zeroForcingClosure_def, zeroForcingClosure_def, Set.preimage_iUnion]
    exact Set.iUnion_congr (zeroForcingStep_iterate_sum_preimage_inl G H B)
  have hcl_inr : Sum.inr ⁻¹' ((G ⊕g H).zeroForcingClosure B) =
      H.zeroForcingClosure (Sum.inr ⁻¹' B) := by
    rw [zeroForcingClosure_def, zeroForcingClosure_def, Set.preimage_iUnion]
    exact Set.iUnion_congr (zeroForcingStep_iterate_sum_preimage_inr G H B)
  simp only [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun w ↦ ?_⟩, fun ⟨hG, hH⟩ x ↦ ?_⟩
  · rw [← hcl_inl]; exact h (.inl v)
  · rw [← hcl_inr]; exact h (.inr w)
  · rcases x with v | w
    · exact Set.mem_preimage.mp (hcl_inl.symm ▸ hG v)
    · exact Set.mem_preimage.mp (hcl_inr.symm ▸ hH w)

/-- **Disjoint-union additivity of the zero forcing number**: for all finite graphs `G` and `H`,
$Z(G \oplus H) = Z(G) + Z(H)$. -/
theorem zeroForcingNumber_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).zeroForcingNumber = G.zeroForcingNumber + H.zeroForcingNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B₁, hB₁, hcard₁⟩ := G.exists_isZeroForcingSet_ncard_eq
    obtain ⟨B₂, hB₂, hcard₂⟩ := H.exists_isZeroForcingSet_ncard_eq
    let B : Set (V ⊕ W) := Sum.inl '' B₁ ∪ Sum.inr '' B₂
    have hpre₁ : Sum.inl ⁻¹' B = B₁ := by
      ext v
      simp [B]
    have hpre₂ : Sum.inr ⁻¹' B = B₂ := by
      ext w
      simp [B]
    have hB : (G ⊕g H).IsZeroForcingSet B :=
      (isZeroForcingSet_sum_iff G H B).mpr ⟨hpre₁.symm ▸ hB₁, hpre₂.symm ▸ hB₂⟩
    have hdisj : Disjoint (Sum.inl '' B₁ : Set (V ⊕ W)) (Sum.inr '' B₂) := by
      rw [Set.disjoint_left]
      rintro _ ⟨v, _, rfl⟩ ⟨w, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hcard : B.ncard = B₁.ncard + B₂.ncard := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective B₁ Sum.inl_injective,
        Set.ncard_image_of_injective B₂ Sum.inr_injective]
    simpa [hcard, hcard₁, hcard₂] using (G ⊕g H).zeroForcingNumber_le_of_isZeroForcingSet hB
  · obtain ⟨B, hB, hcard⟩ := (G ⊕g H).exists_isZeroForcingSet_ncard_eq
    obtain ⟨hB₁, hB₂⟩ := (isZeroForcingSet_sum_iff G H B).mp hB
    have hsplit : B = Sum.inl '' (Sum.inl ⁻¹' B) ∪ Sum.inr '' (Sum.inr ⁻¹' B) := by
      ext x
      rcases x with v | w <;> simp
    have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' B) : Set (V ⊕ W))
        (Sum.inr '' (Sum.inr ⁻¹' B)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨v, _, rfl⟩ ⟨w, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hBcard : B.ncard = (Sum.inl ⁻¹' B).ncard + (Sum.inr ⁻¹' B).ncard := by
      conv_lhs => rw [hsplit]
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
    have hle₁ := G.zeroForcingNumber_le_of_isZeroForcingSet hB₁
    have hle₂ := H.zeroForcingNumber_le_of_isZeroForcingSet hB₂
    omega

private lemma ncard_eq_sum_preimage_connectedComponent [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (B : Set V) :
    B.ncard = ∑ c : G.ConnectedComponent, (Subtype.val ⁻¹' B : Set c.supp).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let e : B ≃ Σ c : G.ConnectedComponent, (Subtype.val ⁻¹' B : Set c.supp) :=
    { toFun := fun v ↦ ⟨G.connectedComponentMk v.val, ⟨⟨v.val, rfl⟩, v.property⟩⟩
      invFun := fun p ↦ ⟨p.2.val.val, p.2.property⟩
      left_inv := fun v ↦ Subtype.ext rfl
      right_inv := fun ⟨c, ⟨⟨v, hv⟩, hvB⟩⟩ ↦ by
        have hc : G.connectedComponentMk v = c := hv
        subst hc
        rfl }
  have h1 : B.ncard = Nat.card (Σ c : G.ConnectedComponent, (Subtype.val ⁻¹' B : Set c.supp)) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e]
  rw [h1, Nat.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Nat.card_coe_set_eq]

/-- **Connected-component additivity of the zero forcing number (Hogben--Lin--Shader 2022)**:
for every finite graph `G` with `[Fintype G.ConnectedComponent]`,
$Z(G) = \sum_{c} Z(G[c])$. -/
theorem zeroForcingNumber_eq_sum_connectedComponent [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    G.zeroForcingNumber = ∑ c : G.ConnectedComponent, (G.induce c.supp).zeroForcingNumber := by
  refine le_antisymm ?_ ?_
  · choose Bc hBc hcardc using fun c : G.ConnectedComponent ↦
      (G.induce c.supp).exists_isZeroForcingSet_ncard_eq
    let B : Set V := ⋃ c : G.ConnectedComponent, Subtype.val '' Bc c
    have hpre : ∀ c : G.ConnectedComponent, Subtype.val ⁻¹' B = Bc c := by
      intro c
      ext x
      simp only [Set.mem_preimage, B, Set.mem_iUnion, Set.mem_image, Subtype.exists]
      refine ⟨?_, fun hx ↦ ⟨c, x.val, x.property, hx, rfl⟩⟩
      rintro ⟨c', v, hv, hvBc, hxv⟩
      have hcc' : c' = c :=
        ConnectedComponent.eq_of_common_vertex (hxv ▸ hv) x.property
      subst hcc'
      have hxveq : (⟨v, hv⟩ : c'.supp) = x := Subtype.ext hxv
      exact hxveq ▸ hvBc
    have hB : G.IsZeroForcingSet B :=
      (G.isZeroForcingSet_iff_forall_connectedComponent B).mpr fun c ↦ hpre c ▸ hBc c
    have hBcard : B.ncard = ∑ c : G.ConnectedComponent, (G.induce c.supp).zeroForcingNumber := by
      rw [ncard_eq_sum_preimage_connectedComponent G B]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [hpre c, hcardc c]
    exact hBcard ▸ G.zeroForcingNumber_le_of_isZeroForcingSet hB
  · obtain ⟨B, hB, hcard⟩ := G.exists_isZeroForcingSet_ncard_eq
    have hBc := (G.isZeroForcingSet_iff_forall_connectedComponent B).mp hB
    rw [← hcard, ncard_eq_sum_preimage_connectedComponent G B]
    exact Finset.sum_le_sum fun c _ ↦
      (G.induce c.supp).zeroForcingNumber_le_of_isZeroForcingSet (hBc c)

/-- **Connected-component additivity of the zero forcing number (finsum form)**: for every finite
graph `G`, $Z(G) = \sum^{\mathrm{f}}_{c} Z(G[c])$. -/
theorem zeroForcingNumber_eq_finsum_connectedComponent [Finite V] (G : SimpleGraph V) :
    G.zeroForcingNumber = ∑ᶠ c : G.ConnectedComponent, (G.induce c.supp).zeroForcingNumber := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  rw [finsum_eq_sum_of_fintype, zeroForcingNumber_eq_sum_connectedComponent]

/-- For any set `C` of connected components of a finite graph `G`, the zero forcing number of the
subgraph induced on `⋃ c ∈ C, c.supp` equals the sum of the zero forcing numbers of the components
in `C`. -/
theorem zeroForcingNumber_induce_biUnion_connectedComponent [Finite V] (G : SimpleGraph V)
    (C : Finset G.ConnectedComponent) :
    (G.induce (⋃ c ∈ C, c.supp)).zeroForcingNumber =
      ∑ c ∈ C, (G.induce c.supp).zeroForcingNumber := by
  classical
  let S : Set V := ⋃ c ∈ C, c.supp
  have hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S := by
    intro u hu v huv
    obtain ⟨c, hcC, huc⟩ := Set.mem_iUnion₂.mp hu
    exact Set.mem_iUnion₂.mpr ⟨c, hcC, c.mem_supp_of_adj_mem_supp huc huv⟩
  have hlift : ∀ {a b : V} (ha : a ∈ S) (hb : b ∈ S) (p : G.Walk a b),
      (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb p
    induction p with
    | nil => exact Walk.nil
    | @cons x y z hxy p ih =>
      have hy : y ∈ S := hclosed x ha y hxy
      exact Walk.cons (v := ⟨y, hy⟩) (induce_adj.mpr hxy) (ih hy hb)
  let e : (C : Set G.ConnectedComponent) ≃ (G.induce S).ConnectedComponent :=
    { toFun := fun c ↦
        (G.induce S).connectedComponentMk
          ⟨c.val.out, Set.mem_iUnion₂.mpr ⟨c.val, c.property, c.val.out_eq⟩⟩
      invFun := fun d ↦
        ⟨G.connectedComponentMk d.out.val, by
          obtain ⟨c, hcC, hmem⟩ := Set.mem_iUnion₂.mp d.out.property
          have hc : G.connectedComponentMk d.out.val = c := hmem
          exact hc ▸ hcC⟩
      left_inv := fun ⟨c, hcC⟩ ↦ by
        apply Subtype.ext
        change G.connectedComponentMk _ = c
        have hreach : (G.induce S).Reachable
            ((G.induce S).connectedComponentMk
              ⟨c.out, Set.mem_iUnion₂.mpr ⟨c, hcC, c.out_eq⟩⟩).out
            ⟨c.out, Set.mem_iUnion₂.mpr ⟨c, hcC, c.out_eq⟩⟩ :=
          ConnectedComponent.exact (Quot.out_eq _)
        have hreachG : G.Reachable
            ((G.induce S).connectedComponentMk
              ⟨c.out, Set.mem_iUnion₂.mpr ⟨c, hcC, c.out_eq⟩⟩).out.val
            c.out :=
          hreach.map (Embedding.induce S).toHom
        exact (ConnectedComponent.sound hreachG).trans c.out_eq
      right_inv := fun d ↦ by
        let c : G.ConnectedComponent := G.connectedComponentMk d.out.val
        have hcC : c ∈ C := by
          obtain ⟨c', hc', hmem⟩ := Set.mem_iUnion₂.mp d.out.property
          have hcc' : c = c' := hmem
          exact hcc' ▸ hc'
        have hreachG : G.Reachable c.out d.out.val :=
          ConnectedComponent.exact c.out_eq
        have hreachS : (G.induce S).Reachable
            ⟨c.out, Set.mem_iUnion₂.mpr ⟨c, hcC, c.out_eq⟩⟩ d.out := by
          obtain ⟨w⟩ := hreachG
          exact ⟨hlift _ d.out.property w⟩
        exact (ConnectedComponent.sound hreachS).trans (Quot.out_eq d) }
  have hiso : ∀ c : (C : Set G.ConnectedComponent),
      (G.induce c.val.supp) ≃g ((G.induce S).induce (e c).supp) := fun c ↦
    { toFun := fun x ↦
        ⟨⟨x.val, Set.mem_iUnion₂.mpr ⟨c.val, c.property, x.property⟩⟩, by
          change (G.induce S).connectedComponentMk _ = e c
          apply ConnectedComponent.sound
          have hreachG : G.Reachable x.val c.val.out :=
            c.val.reachable_of_mem_supp x.property c.val.out_eq
          obtain ⟨w⟩ := hreachG
          exact ⟨hlift _ _ w⟩⟩
      invFun := fun y ↦
        ⟨y.val.val, by
          have hreachS : (G.induce S).Reachable y.val
              ⟨c.val.out, Set.mem_iUnion₂.mpr ⟨c.val, c.property, c.val.out_eq⟩⟩ :=
            ConnectedComponent.exact y.property
          have hreachG : G.Reachable y.val.val c.val.out :=
            hreachS.map (Embedding.induce S).toHom
          exact (ConnectedComponent.sound hreachG).trans c.val.out_eq⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun y ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  let _ := Fintype.ofFinite (G.induce S).ConnectedComponent
  rw [zeroForcingNumber_eq_sum_connectedComponent (G.induce S),
    ← Equiv.sum_comp e, ← Finset.sum_coe_sort C]
  exact Finset.sum_congr rfl fun c _ ↦ (hiso c).zeroForcingNumber_eq.symm

end Additivity

/-! ### 3. Inclusion-Minimal Zero Forcing Sets and Uncolored-Neighbor Theorem -/

section MinimalZFS

variable {V W : Type*}

/-- A vertex subset `B` of `G` is an **inclusion-minimal zero forcing set** if `B` is a zero
forcing set and no strict subset `C ⊂ B` is a zero forcing set. -/
def IsMinimalZeroForcingSet (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsZeroForcingSet B ∧ ∀ C, C ⊂ B → ¬ G.IsZeroForcingSet C

lemma isMinimalZeroForcingSet_def (G : SimpleGraph V) (B : Set V) :
    G.IsMinimalZeroForcingSet B =
      (G.IsZeroForcingSet B ∧ ∀ C, C ⊂ B → ¬ G.IsZeroForcingSet C) := rfl

@[simp, grind =]
lemma isMinimalZeroForcingSet_iff (G : SimpleGraph V) (B : Set V) :
    G.IsMinimalZeroForcingSet B ↔
      G.IsZeroForcingSet B ∧ ∀ C, C ⊂ B → ¬ G.IsZeroForcingSet C := Iff.rfl

/-- A set `B` is an inclusion-minimal zero forcing set if and only if `B` is a zero forcing set
and deleting any vertex `v ∈ B` destroys the zero forcing property. -/
theorem isMinimalZeroForcingSet_iff_sdiff_singleton (G : SimpleGraph V) (B : Set V) :
    G.IsMinimalZeroForcingSet B ↔
      G.IsZeroForcingSet B ∧ ∀ v ∈ B, ¬ G.IsZeroForcingSet (B \ {v}) := by
  refine ⟨fun ⟨hB, hmin⟩ ↦ ⟨hB, fun v hv ↦ hmin (B \ {v}) (Set.sdiff_singleton_ssubset.mpr hv)⟩,
    fun ⟨hB, hdel⟩ ↦ ⟨hB, fun C hCB hC ↦ ?_⟩⟩
  obtain ⟨v, hvB, hvC⟩ := Set.exists_of_ssubset hCB
  have hsub : C ⊆ B \ {v} := fun x hx ↦ ⟨hCB.subset hx, fun hxv ↦ hvC (hxv ▸ hx)⟩
  exact hdel v hvB (hC.mono hsub)

/-- Every minimum zero forcing set in a finite graph is inclusion-minimal. -/
theorem IsMinimalZeroForcingSet.of_ncard_eq_zeroForcingNumber [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : G.IsZeroForcingSet B) (hcard : B.ncard = G.zeroForcingNumber) :
    G.IsMinimalZeroForcingSet B := by
  refine ⟨hB, fun C hCB hC ↦ ?_⟩
  have hlt : C.ncard < B.ncard := Set.ncard_lt_ncard hCB (Set.toFinite B)
  have hle : G.zeroForcingNumber ≤ C.ncard := G.zeroForcingNumber_le_of_isZeroForcingSet hC
  omega

/-- Graph isomorphisms preserve and reflect inclusion-minimal zero forcing sets under direct
image. -/
lemma Iso.isMinimalZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) :
    H.IsMinimalZeroForcingSet (e '' B) ↔ G.IsMinimalZeroForcingSet B := by
  simp only [isMinimalZeroForcingSet_iff_sdiff_singleton, e.isZeroForcingSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hnot := h (e v) (Set.mem_image_of_mem e hv)
    rwa [← Set.image_singleton, ← Set.image_sdiff e.injective,
      e.isZeroForcingSet_image_iff] at hnot
  · obtain ⟨v, hv, rfl⟩ := hw
    rw [← Set.image_singleton, ← Set.image_sdiff e.injective, e.isZeroForcingSet_image_iff]
    exact h v hv

private lemma isZeroForcingSet_of_subset_zeroForcingStep {G : SimpleGraph V} {B' B : Set V}
    (hB : G.IsZeroForcingSet B) (hsub : B ⊆ G.zeroForcingStep B') : G.IsZeroForcingSet B' := by
  have hiter : ∀ n, (G.zeroForcingStep)^[n] B ⊆ (G.zeroForcingStep)^[n + 1] B' := by
    intro n
    induction n with
    | zero => exact hsub
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact zeroForcingStep_mono ih
  refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
  obtain ⟨n, hn⟩ := (G.mem_zeroForcingClosure B w).mp (hB ▸ Set.mem_univ w)
  exact (G.mem_zeroForcingClosure B' w).mpr ⟨n + 1, hiter n hn⟩

/-- **Uncolored-neighbor theorem for inclusion-minimal zero forcing sets
(Amos--Caro--Davila--Pepper 2015)**: in any graph `G`, every non-isolated vertex `v` belonging to
an inclusion-minimal zero forcing set `B` has at least one neighbor outside `B`. -/
theorem exists_adj_notMem_of_isMinimalZeroForcingSet {G : SimpleGraph V} {B : Set V} {v : V}
    (hB : G.IsMinimalZeroForcingSet B) (hv : v ∈ B) (hdeg : ∃ w, G.Adj v w) :
    ∃ w, w ∉ B ∧ G.Adj v w := by
  by_contra hnone
  push Not at hnone
  obtain ⟨a, hva⟩ := hdeg
  have haB : a ∈ B := by
    by_contra ha
    exact hnone a ha hva
  have hav : a ≠ v := (G.ne_of_adj hva).symm
  let B' : Set V := B \ {a}
  have hvB' : v ∈ B' := ⟨hv, fun h ↦ hav (Set.mem_singleton_iff.mp h).symm⟩
  have hzf : G.ZeroForces B' v a := by
    refine ⟨hvB', fun h ↦ h.2 (Set.mem_singleton a), hva, fun w hvw hwB' ↦ ?_⟩
    have hwB : w ∈ B := by
      by_contra hw
      exact hnone w hw hvw
    by_contra hwa
    exact hwB' ⟨hwB, hwa⟩
  have hsub : B ⊆ G.zeroForcingStep B' := by
    intro x hx
    rcases eq_or_ne x a with rfl | hxa
    · exact (G.mem_zeroForcingStep B' x).mpr (Or.inr ⟨v, hzf⟩)
    · exact G.subset_zeroForcingStep B' ⟨hx, hxa⟩
  exact hB.2 B' (Set.sdiff_singleton_ssubset.mpr haB)
    (isZeroForcingSet_of_subset_zeroForcingStep hB.1 hsub)

/-- **Uncolored-neighbor theorem for minimum zero forcing sets**: in any finite graph `G`, every
non-isolated vertex `v` belonging to a minimum zero forcing set `B` has at least one neighbor
outside `B`. -/
theorem exists_adj_notMem_of_ncard_eq_zeroForcingNumber [Finite V] {G : SimpleGraph V}
    {B : Set V} {v : V} (hB : G.IsZeroForcingSet B) (hcard : B.ncard = G.zeroForcingNumber)
    (hv : v ∈ B) (hdeg : ∃ w, G.Adj v w) : ∃ w, w ∉ B ∧ G.Adj v w :=
  exists_adj_notMem_of_isMinimalZeroForcingSet
    (IsMinimalZeroForcingSet.of_ncard_eq_zeroForcingNumber hB hcard) hv hdeg

/-- **Minimum-degree specialization (Amos--Caro--Davila--Pepper 2015)**: in any finite graph `G`
with minimum degree `1 ≤ G.minDegree`, every vertex in a minimum zero forcing set `B` has at least
one neighbor outside `B`. -/
theorem exists_adj_notMem_of_minDegree_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} {v : V} (hδ : 1 ≤ G.minDegree) (hB : G.IsZeroForcingSet B)
    (hcard : B.ncard = G.zeroForcingNumber) (hv : v ∈ B) : ∃ w, w ∉ B ∧ G.Adj v w :=
  exists_adj_notMem_of_ncard_eq_zeroForcingNumber hB hcard hv
    ((G.degree_pos_iff_exists_adj v).mp (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (hδ.trans (G.minDegree_le_degree v))))

end MinimalZFS

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

/-- Disjoint-union additivity witness on the nontrivial disconnected graph
`pathGraph 2 ⊕g pathGraph 2`: $Z(P_2 \oplus P_2) = 2$. -/
theorem zeroForcingNumber_pathGraph_two_sum_pathGraph_two :
    (pathGraph 2 ⊕g pathGraph 2).zeroForcingNumber = 2 := by
  rw [zeroForcingNumber_sum, zeroForcingNumber_pathGraph_two]

private lemma isZeroForcingSet_pathGraph_three_singleton_zero :
    (pathGraph 3).IsZeroForcingSet ({0} : Set (Fin 3)) := by
  have hf0 : (pathGraph 3).ZeroForces ({0} : Set (Fin 3)) 0 1 := by
    refine ⟨by simp, by simp, by simp [pathGraph_adj], fun w hw hw0 ↦ ?_⟩
    fin_cases w <;> simp_all [pathGraph_adj]
  have h1 : (1 : Fin 3) ∈ (pathGraph 3).zeroForcingStep ({0} : Set (Fin 3)) :=
    ((pathGraph 3).mem_zeroForcingStep _ _).mpr (Or.inr ⟨0, hf0⟩)
  have h2 : (2 : Fin 3) ∈ ((pathGraph 3).zeroForcingStep)^[2] ({0} : Set (Fin 3)) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    by_cases h2mem : (2 : Fin 3) ∈ (pathGraph 3).zeroForcingStep ({0} : Set (Fin 3))
    · exact (pathGraph 3).subset_zeroForcingStep _ h2mem
    · refine ((pathGraph 3).mem_zeroForcingStep _ _).mpr
        (Or.inr ⟨1, h1, h2mem, by simp [pathGraph_adj], fun w hw hwS ↦ ?_⟩)
      fin_cases w
      · exact (hwS ((pathGraph 3).subset_zeroForcingStep _ (Set.mem_singleton 0))).elim
      · exact (hwS h1).elim
      · rfl
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  fin_cases v
  · exact (pathGraph 3).subset_zeroForcingClosure _ (Set.mem_singleton 0)
  · exact (pathGraph 3).zeroForcingStep_subset_zeroForcingClosure _ h1
  · exact ((pathGraph 3).mem_zeroForcingClosure _ _).mpr ⟨2, h2⟩

/-- Positive witness for `SimpleGraph.IsMinimalZeroForcingSet` on the nontrivial graph
`pathGraph 3`: `{0}` is a minimum (hence inclusion-minimal) zero forcing set. -/
theorem isMinimalZeroForcingSet_pathGraph_three :
    (pathGraph 3).IsMinimalZeroForcingSet ({0} : Set (Fin 3)) :=
  IsMinimalZeroForcingSet.of_ncard_eq_zeroForcingNumber
    isZeroForcingSet_pathGraph_three_singleton_zero
    (by rw [Set.ncard_singleton, zeroForcingNumber_pathGraph (by omega)])

/-- Negative witness for `SimpleGraph.IsMinimalZeroForcingSet` on the nontrivial graph
`pathGraph 3`: `{0, 1}` is a zero forcing set, but not inclusion-minimal. -/
theorem not_isMinimalZeroForcingSet_pathGraph_three :
    ¬ (pathGraph 3).IsMinimalZeroForcingSet ({0, 1} : Set (Fin 3)) := fun h ↦
  h.2 ({0} : Set (Fin 3))
    ⟨Set.singleton_subset_iff.mpr (by simp),
      fun hsub ↦ by
        have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hsub (by simp)
        simp at h1⟩
    isZeroForcingSet_pathGraph_three_singleton_zero

/-- Positive witness for the uncolored-neighbor theorem on `pathGraph 3`: `{0}` is an
inclusion-minimal zero forcing set and vertex `0 ∈ {0}` has uncolored neighbor `1 ∉ {0}`. -/
theorem witness_adj_notMem_pathGraph_three :
    (pathGraph 3).IsMinimalZeroForcingSet ({0} : Set (Fin 3)) ∧
      (1 : Fin 3) ∉ ({0} : Set (Fin 3)) ∧ (pathGraph 3).Adj 0 1 :=
  ⟨isMinimalZeroForcingSet_pathGraph_three, by simp, by simp [pathGraph_adj]⟩

/-- Sharpness witness for the hypothesis `v ∈ B` in `exists_adj_notMem_of_minDegree_pos`:
in `pathGraph 2` ($K_2$, with minimum degree `1`), `{0}` is a minimum zero forcing set, yet
vertex `1 ∉ {0}` has no neighbor outside `{0}`. -/
theorem sharpness_not_mem_pathGraph_two :
    1 ≤ (pathGraph 2).minDegree ∧
      (pathGraph 2).IsZeroForcingSet ({0} : Set (Fin 2)) ∧
      ({0} : Set (Fin 2)).ncard = (pathGraph 2).zeroForcingNumber ∧
      (1 : Fin 2) ∉ ({0} : Set (Fin 2)) ∧
      ¬ ∃ w : Fin 2, w ∉ ({0} : Set (Fin 2)) ∧ (pathGraph 2).Adj 1 w := by
  refine ⟨?_, isZeroForcingSet_pathGraph_two,
    by rw [Set.ncard_singleton, zeroForcingNumber_pathGraph_two], by simp, ?_⟩
  · obtain ⟨v, hv⟩ := (pathGraph 2).exists_minimal_degree_vertex
    rw [hv]
    exact ((pathGraph 2).degree_pos_iff_exists_adj v).mpr (by
      fin_cases v
      · exact ⟨1, by simp [pathGraph_adj]⟩
      · exact ⟨0, by simp [pathGraph_adj]⟩)
  · rintro ⟨w, hw0, hadj⟩
    fin_cases w <;> simp_all

/-- Sharpness witness for the non-isolated hypothesis `∃ w, G.Adj v w` (and `1 ≤ G.minDegree`):
in the edgeless graph `⊥ : SimpleGraph (Fin 2)`, `Set.univ` is a minimum zero forcing set and
`0 ∈ Set.univ`, yet `0` has no neighbor at all. -/
theorem sharpness_isolated_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsZeroForcingSet Set.univ ∧
      (Set.univ : Set (Fin 2)).ncard = (⊥ : SimpleGraph (Fin 2)).zeroForcingNumber ∧
      (0 : Fin 2) ∈ (Set.univ : Set (Fin 2)) ∧
      ¬ ∃ w : Fin 2, w ∉ (Set.univ : Set (Fin 2)) ∧ (⊥ : SimpleGraph (Fin 2)).Adj 0 w :=
  ⟨(⊥ : SimpleGraph (Fin 2)).isZeroForcingSet_univ,
    by rw [Set.ncard_univ, zeroForcingNumber_bot], Set.mem_univ 0,
    fun ⟨_, hw, _⟩ ↦ hw (Set.mem_univ _)⟩

end Witnesses

end SimpleGraph
