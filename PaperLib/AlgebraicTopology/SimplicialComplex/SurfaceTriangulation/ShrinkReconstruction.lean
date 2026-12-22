module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.CornerSplit
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Shrinkability

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Edge-Shrink Reconstruction, Corner-Split Invariance, and Cable Propagation

Reconstruction and invariance theorems connecting edge shrinking and corner splitting on closed
surface triangulations:

- **Shrink-split inverse reconstruction (`sp ∘ sh ≃ id`)**: shrinking a combinatorial cable
  `{a, b}` of a closed surface triangulation `K` produces a triangulation `K'` such that `K` is
  simplicially equivalent to a corner split of `K'` at the contracted vertex `⟨a, hab⟩`.
- **Corner-split symmetry, arc-choice invariance, and equivalence transport**: swapping the two
  split vertices `some v ↔ none` corresponds to complementing the link arc `E₁`; any two link arcs
  between `u` and `w` in a link cycle yield simplicially equivalent corner splits; and simplicial
  equivalences transport `IsLinkArc` and `cornerSplit`.
- **Disjoint-cables propagation (`HasDisjointCables`)**: if shrinking a combinatorial cable `{a, b}`
  of a closed surface triangulation `K` yields a complex with vertex-disjoint combinatorial cables,
  then `K` itself has vertex-disjoint combinatorial cables; consequently, corner splitting preserves
  `HasDisjointCables`.

## Main declarations

- `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.exists_cornerSplit_equiv_of_edgeShrink`.
- `AbstractSimplicialComplex.cornerSplit_simplicialEquiv_swap`,
  `AbstractSimplicialComplex.cornerSplit_simplicialEquiv_of_isLinkArc`,
  `AbstractSimplicialComplex.cornerSplit_congr_simplicialEquiv`.
- `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.hasDisjointCables_of_edgeShrink`,
  `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.hasDisjointCables_cornerSplit`.
-/

public section

namespace AbstractSimplicialComplex

/-! ### 1. Private helpers -/

section Helpers

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι}

private lemma triple_swap12 [DecidableEq ι] (a b c : ι) :
    ({b, a, c} : Finset ι) = {a, b, c} := by ext x; simp [or_left_comm]

private lemma triple_swap23 [DecidableEq ι] (a b c : ι) :
    ({a, c, b} : Finset ι) = {a, b, c} := by ext x; simp [or_comm]

private lemma triple_rot231 [DecidableEq ι] (a b c : ι) :
    ({b, c, a} : Finset ι) = {a, b, c} := by ext x; simp; tauto

private lemma triple_rot312 [DecidableEq ι] (a b c : ι) :
    ({c, a, b} : Finset ι) = {a, b, c} := by ext x; simp; tauto

private lemma adj_of_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b)
    (hm : ({a, b, c} : Finset ι) ∈ K) : K.oneSkeleton.Adj a b :=
  oneSkeleton_adj.mpr ⟨hab, (K.isRelLowerSet_faces hm).2
    (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty a {b})⟩

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma natCard_ne_add_one [Finite ι] (b : ι) :
    Nat.card {y : ι // y ≠ b} + 1 = Nat.card ι := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_option, Fintype.card_congr (Equiv.optionSubtypeNe b)]

/-- Subcomplex of `L` obtained by deleting a vertex `v`. -/
private def delVertex (L : PreAbstractSimplicialComplex ι) (v : ι) :
    PreAbstractSimplicialComplex ι where
  faces := {σ ∈ L.faces | v ∉ σ}
  isRelLowerSet_faces := fun _ ⟨hσ, hv⟩ ↦
    ⟨(L.isRelLowerSet_faces hσ).1,
      fun {_} hsub hne ↦ ⟨(L.isRelLowerSet_faces hσ).2 hsub hne, fun h ↦ hv (hsub h)⟩⟩

/-- Deleting a vertex `v` from a link cycle `L` yields a link path whose degree-`1` endpoints are
the two neighbors of `v` in `L`. -/
private lemma linkCycle_delVertex {L : PreAbstractSimplicialComplex ι} (hL : L.IsLinkCycle)
    {v c d : ι} (hcd : c ≠ d) (hvc : L.oneSkeleton.Adj v c) (hvd : L.oneSkeleton.Adj v d) :
    (delVertex L v).IsLinkPath ∧ (delVertex L v).vertices = L.vertices \ {v} ∧
      {x ∈ (delVertex L v).vertices | ({y | (delVertex L v).oneSkeleton.Adj x y}).ncard = 1} =
        {c, d} := by
  classical
  obtain ⟨hfin, hpureL, -, hreachL, hdegL⟩ := PreAbstractSimplicialComplex.isLinkCycle_iff.mp hL
  have hvV : v ∈ L.vertices := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hvc.symm
  have hnbv : {w : ι | L.oneSkeleton.Adj v w} = {c, d} :=
    (Set.eq_of_subset_of_ncard_le
      (fun w (hw : w ∈ ({c, d} : Set ι)) ↦
        hw.elim (· ▸ hvc) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hvd))
      (by rw [Set.ncard_pair hcd, hdegL v hvV])
      (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfin v)).symm
  let L' := delVertex L v
  have hadjL' : ∀ x y : ι, L'.oneSkeleton.Adj x y ↔ x ≠ v ∧ y ≠ v ∧ L.oneSkeleton.Adj x y :=
    fun x y ↦ by
      rw [PreAbstractSimplicialComplex.oneSkeleton_adj,
        PreAbstractSimplicialComplex.oneSkeleton_adj]
      change (x ≠ y ∧ ({x, y} ∈ L ∧ v ∉ ({x, y} : Finset ι))) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto
  have hVL' : L'.vertices = L.vertices \ {v} := by
    ext x; simp only [PreAbstractSimplicialComplex.mem_vertices, Set.mem_sdiff,
      Set.mem_singleton_iff]; change ({x} ∈ L ∧ v ∉ ({x} : Finset ι)) ↔ _; simp; tauto
  have hnbL' : ∀ x : ι, x ≠ v →
      {y : ι | L'.oneSkeleton.Adj x y} = {y : ι | L.oneSkeleton.Adj x y} \ {v} := fun x hxv ↦ by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, hadjL']
    exact ⟨fun ⟨_, hyv, h⟩ ↦ ⟨h, hyv⟩, fun ⟨h, hyv⟩ ↦ ⟨hxv, hyv, h⟩⟩
  have hdegL' : ∀ x ∈ L'.vertices,
      ({y : ι | L'.oneSkeleton.Adj x y}).ncard = if x = c ∨ x = d then 1 else 2 := fun x hx ↦ by
    obtain ⟨hxL, hxv⟩ := hVL' ▸ hx; rw [hnbL' x hxv]
    by_cases hxv_adj : L.oneSkeleton.Adj x v
    · have hcdx : x = c ∨ x = d := by
        simpa using (show x ∈ ({c, d} : Set ι) from hnbv ▸ hxv_adj.symm)
      have hcard := Set.ncard_insert_of_notMem (a := v)
        (s := {y : ι | L.oneSkeleton.Adj x y} \ {v}) (by simp)
        (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfin x).sdiff
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hxv_adj, hdegL x hxL] at hcard
      simp only [hcdx, ↓reduceIte]; omega
    · have hncd : ¬ (x = c ∨ x = d) := fun h ↦ hxv_adj (h.elim (· ▸ hvc.symm) (· ▸ hvd.symm))
      simp only [hncd, ↓reduceIte]; rw [Set.sdiff_singleton_eq_self hxv_adj, hdegL x hxL]
  have hpureL' : L'.IsPure 1 := PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ ⟨hρL, hvρ⟩ ↦ by
    obtain ⟨e, heL, hρe, hce⟩ := hpureL.exists_coface hρL
    by_cases hve : v ∈ e
    · obtain ⟨x, hxρ⟩ := (L.isRelLowerSet_faces hρL).1
      have hxv : x ≠ v := fun h ↦ hvρ (h ▸ hxρ)
      have hsub : ρ = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxρ, fun y hyρ ↦ by
        by_contra hyx
        have h3 := card_triple hxv.symm (fun h ↦ hvρ (h ▸ hyρ)) (Ne.symm hyx)
        have := Finset.card_le_card (s := {v, x, y}) (t := e)
          (by simp [Finset.insert_subset_iff, hve, hρe hxρ, hρe hyρ])
        omega⟩
      have hxV : x ∈ L'.vertices :=
        hVL' ▸ ⟨PreAbstractSimplicialComplex.mem_vertices_of_mem hρL hxρ, hxv⟩
      obtain ⟨y, hxy⟩ := Set.nonempty_of_ncard_ne_zero
        (by rw [hdegL' x hxV]; split_ifs <;> omega : ({y | L'.oneSkeleton.Adj x y}).ncard ≠ 0)
      have hxy' : L'.oneSkeleton.Adj x y := hxy
      exact ⟨{x, y}, (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hxy').2,
        by simp [hsub], Finset.card_pair hxy'.ne⟩
    · exact ⟨e, ⟨heL, hve⟩, hρe, hce⟩
  have hfinL' : L'.IsFinite := by
    rw [PreAbstractSimplicialComplex.isFinite_def, hVL']; exact hfin.sdiff
  have hcV' : c ∈ L'.vertices :=
    hVL' ▸ ⟨PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hvc, hvc.ne.symm⟩
  have hdV' : d ∈ L'.vertices :=
    hVL' ▸ ⟨PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hvd, hvd.ne.symm⟩
  have hreachL' : ∀ x ∈ L'.vertices, ∀ y ∈ L'.vertices, L'.oneSkeleton.Reachable x y := by
    have hto_cd : ∀ x ∈ L'.vertices,
        L'.oneSkeleton.Reachable x c ∨ L'.oneSkeleton.Reachable x d := fun x hx ↦ by
      obtain ⟨hxL, hxv⟩ := hVL' ▸ hx; obtain ⟨p⟩ := hreachL x hxL v hvV
      have hwalk : ∀ {a u : ι} (q : L.oneSkeleton.Walk a u), u = v → a ≠ v →
          L'.oneSkeleton.Reachable a c ∨ L'.oneSkeleton.Reachable a d := by
        intro a u q; induction q with
        | nil => intro hu h; exact (h hu).elim
        | @cons a b u hab q' ih =>
          intro hu hav; by_cases hbv : b = v
          · have hcd_a : a = c ∨ a = d := by
              simpa using (show a ∈ ({c, d} : Set ι) from hnbv ▸ (hbv ▸ hab).symm)
            rcases hcd_a with rfl | rfl
            · exact Or.inl (.refl a)
            · exact Or.inr (.refl a)
          · have hab' : L'.oneSkeleton.Adj a b := (hadjL' a b).mpr ⟨hav, hbv, hab⟩
            exact (ih hu hbv).imp hab'.reachable.trans hab'.reachable.trans
      exact hwalk p rfl hxv
    have hcd_reach : L'.oneSkeleton.Reachable c d := by
      by_contra hnr
      let S : Set ι := {z ∈ L'.vertices | L'.oneSkeleton.Reachable c z}
      have _ : Finite S := hfinL'.subset fun _ h ↦ h.1; let _ := Fintype.ofFinite S
      let G : SimpleGraph S :=
        { Adj := fun x y ↦ L'.oneSkeleton.Adj x.val y.val
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun x h ↦ L'.oneSkeleton.loopless.irrefl x.val h⟩ }
      have hdegG : ∀ z : S, G.degree z = if z.val = c then 1 else 2 := fun z ↦ by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
        have himg : {y : ι | L'.oneSkeleton.Adj z.val y} =
            Subtype.val '' (G.neighborFinset z : Set S) := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun h ↦ ⟨⟨y, PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h,
              z.property.2.trans h.reachable⟩, h, rfl⟩, fun ⟨w, hw, hwy⟩ ↦ hwy ▸ hw⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← himg, hdegL' z.val
            z.property.1]
        have hzd : z.val ≠ d := fun h ↦ hnr (h ▸ z.property.2)
        simp [hzd]
      let cS : S := ⟨c, hcV', .refl c⟩
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset S) (fun z ↦ G.degree z)
        (Finset.mem_univ cS)
      have hrest : ∀ z ∈ (Finset.univ : Finset S).erase cS, G.degree z = 2 := fun z hz ↦ by
        rw [hdegG z, ite_eq_right fun h ↦ Finset.ne_of_mem_erase hz (Subtype.ext h)]
      rw [hdegG cS, ite_eq_left rfl, Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul]
        at hsplit
      have hsum_eq : (∑ z : S, G.degree z) = 2 * G.edgeFinset.card := by
        convert G.sum_degrees_eq_twice_card_edges
      omega
    intro x hx y hy
    rcases hto_cd x hx with hxc | hxd <;> rcases hto_cd y hy with hyc | hyd
    · exact hxc.trans hyc.symm
    · exact (hxc.trans hcd_reach).trans hyd.symm
    · exact (hxd.trans hcd_reach.symm).trans hyc.symm
    · exact hxd.trans hyd.symm
  have hendL' : {x ∈ L'.vertices | ({y : ι | L'.oneSkeleton.Adj x y}).ncard = 1} = {c, d} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hd1⟩ ↦ by rw [hdegL' x hx] at hd1; by_contra hncd; simp [hncd] at hd1,
      fun h ↦ h.elim (fun h1 ↦ h1 ▸ ⟨hcV', by rw [hdegL' c hcV']; simp⟩)
        (fun h2 ↦ h2 ▸ ⟨hdV', by rw [hdegL' d hdV']; simp⟩)⟩
  exact ⟨PreAbstractSimplicialComplex.isLinkPath_iff.mpr
    ⟨hfinL', hpureL', PreAbstractSimplicialComplex.vertices_nonempty_iff.mp ⟨c, hcV'⟩, hreachL',
      fun x hx ↦ by rw [hdegL' x hx]; split_ifs <;> simp,
      by rw [hendL', Set.ncard_pair hcd]⟩, hVL', hendL'⟩

/-- Transport of a `PreAbstractSimplicialComplex` along a vertex equivalence `e : ι ≃ κ`. -/
private def mapComplex (L : PreAbstractSimplicialComplex ι) (e : ι ≃ κ) :
    PreAbstractSimplicialComplex κ where
  faces := {τ : Finset κ | τ.map e.symm.toEmbedding ∈ L}
  isRelLowerSet_faces := fun _ hτ ↦
    ⟨Finset.map_nonempty.mp (L.isRelLowerSet_faces hτ).1,
      fun {_} hsub hne ↦ (L.isRelLowerSet_faces hτ).2 (Finset.map_subset_map.mpr hsub)
        (Finset.map_nonempty.mpr hne)⟩

private def mapComplexEquiv (L : PreAbstractSimplicialComplex ι) (e : ι ≃ κ) :
    L.SimplicialEquiv (mapComplex L e) where
  toEquiv := e
  map_mem_iff' σ := by
    change (σ.map e.toEmbedding).map e.symm.toEmbedding ∈ L ↔ σ ∈ L
    rw [Finset.map_map]; convert Iff.rfl; ext x; simp

/-- Swapping `none` and `some v` on `Option ι`. -/
private def swapNoneSome [DecidableEq ι] (v : ι) : Option ι ≃ Option ι where
  toFun x := if x = none then some v else if x = some v then none else x
  invFun x := if x = none then some v else if x = some v then none else x
  left_inv x := by
    cases x with | none => simp | some a => by_cases hav : a = v <;> simp [hav]
  right_inv x := by
    cases x with | none => simp | some a => by_cases hav : a = v <;> simp [hav]

/-- Two `PreAbstractSimplicialComplex`s with the same $1$-skeleton edges have the same
$1$-simplices. -/
private lemma edges_eq_of_adj_iff {L₁ L₂ : PreAbstractSimplicialComplex ι}
    (hadj : ∀ x y : ι, L₁.oneSkeleton.Adj x y ↔ L₂.oneSkeleton.Adj x y) :
    {e ∈ L₁.faces | e.card = 2} = {e ∈ L₂.faces | e.card = 2} := by
  classical
  ext e; simp only [Set.mem_ofPred_eq]; constructor <;>
  · rintro ⟨he, hc⟩; obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have h1 := PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, he⟩
    first
    | exact ⟨(PreAbstractSimplicialComplex.oneSkeleton_adj.mp ((hadj a b).mp h1)).2,
        Finset.card_pair hab⟩
    | exact ⟨(PreAbstractSimplicialComplex.oneSkeleton_adj.mp ((hadj a b).mpr h1)).2,
        Finset.card_pair hab⟩

/-- In a link cycle `L`, a link-path subcomplex `A` with endpoints `{u, w}` has all its $1$-skeleton
edges contained in any other such link-path `B` sharing the edge `{u, x₀}`. -/
private lemma linkPath_adj_subset_of_initial_edge {L A B : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle) {u w x₀ : ι} (hPA : A.IsLinkPath) (hPB : B.IsLinkPath)
    (hendA : {x ∈ A.vertices | ({y | A.oneSkeleton.Adj x y}).ncard = 1} = {u, w})
    (hendB : {x ∈ B.vertices | ({y | B.oneSkeleton.Adj x y}).ncard = 1} = {u, w})
    (hsubA : {e ∈ A.faces | e.card = 2} ⊆ {e ∈ L.faces | e.card = 2})
    (hsubB : {e ∈ B.faces | e.card = 2} ⊆ {e ∈ L.faces | e.card = 2})
    (hAx₀ : A.oneSkeleton.Adj u x₀) (hBx₀ : B.oneSkeleton.Adj u x₀)
    {a b : ι} (hab : A.oneSkeleton.Adj a b) : B.oneSkeleton.Adj a b := by
  classical
  have hadj_L : ∀ {C : PreAbstractSimplicialComplex ι},
      {e ∈ C.faces | e.card = 2} ⊆ {e ∈ L.faces | e.card = 2} →
      ∀ s t, C.oneSkeleton.Adj s t → L.oneSkeleton.Adj s t := fun hsub s t hst ↦ by
    obtain ⟨hne, hm⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp hst
    exact PreAbstractSimplicialComplex.oneSkeleton_adj.mpr
      ⟨hne, (hsub ⟨hm, Finset.card_pair hne⟩).1⟩
  obtain ⟨hfinL, -, -, -, hdegL⟩ := PreAbstractSimplicialComplex.isLinkCycle_iff.mp hL
  obtain ⟨hfinA, -, -, hreachA, -, hA2⟩ := PreAbstractSimplicialComplex.isLinkPath_iff.mp hPA
  obtain ⟨-, hpureB, -, -, hdegB, -⟩ := PreAbstractSimplicialComplex.isLinkPath_iff.mp hPB
  have huA : u ∈ A.vertices := (hendA.symm ▸ Set.mem_insert u {w}).1
  have hu1 : ({z | A.oneSkeleton.Adj u z}).ncard = 1 := (hendA.symm ▸ Set.mem_insert u {w}).2
  have hnb_u_A : {z | A.oneSkeleton.Adj u z} = {x₀} :=
    (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hAx₀)
      (by rw [Set.ncard_singleton, hu1])
      (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfinA u)).symm
  have hnb_B_eq_L : ∀ y ∈ B.vertices, y ≠ u → y ≠ w →
      {z | B.oneSkeleton.Adj y z} = {z | L.oneSkeleton.Adj y z} := fun y hy hyu hyw ↦ by
    have hd2 : ({z | B.oneSkeleton.Adj y z}).ncard = 2 := (hdegB y hy).resolve_left fun h1 ↦
      (show y ∈ ({u, w} : Set ι) from hendB ▸ ⟨hy, h1⟩).elim hyu
        (fun h ↦ hyw (Set.mem_singleton_iff.mp h))
    obtain ⟨z, hyz⟩ := (mem_vertices_iff_exists_adj hpureB y).mp hy
    exact Set.eq_of_subset_of_ncard_le (fun z hz ↦ hadj_L hsubB y z hz)
      (by rw [hd2, hdegL y (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
        (hadj_L hsubB y z hyz).symm)])
      (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfinL y)
  have hwalk_B : ∀ {y v : ι} (q : A.oneSkeleton.Walk y v), q.IsPath →
      y ∈ B.vertices → (∀ z ∈ q.support, z ≠ v → z ≠ w) →
      (∀ z ∈ q.support, z ≠ y → z ≠ u) →
      ∀ s t : ι, s(s, t) ∈ q.edges → B.oneSkeleton.Adj s t := by
    intro y v q; induction q with
    | nil => intro _ _ _ _ _ _ h; simp at h
    | @cons y z v hyz r ih =>
      intro hq hyB hnow hnou
      have hyzB : B.oneSkeleton.Adj y z := by
        by_cases hyu : y = u
        · subst y
          exact (Set.mem_singleton_iff.mp (show z ∈ ({x₀} : Set ι) from hnb_u_A ▸ hyz)) ▸ hBx₀
        · have hyw : y ≠ w := hnow y (by simp) fun hyv ↦ by
            have hnd := hq.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (hyv ▸ SimpleGraph.Walk.end_mem_support r)
          exact show z ∈ {t | B.oneSkeleton.Adj y t} from
            (hnb_B_eq_L y hyB hyu hyw).symm ▸ hadj_L hsubA y z hyz
      have hr_nou : ∀ t ∈ r.support, t ≠ z → t ≠ u := fun t ht _ ↦
        hnou t (by simp [ht]) fun hty ↦ by
          have hnd := hq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 (hty ▸ ht)
      intro s t hst; rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hst
      rcases hst with heq | hr_mem
      · exact (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hyzB)
          (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hyzB.symm)
      · exact ih hq.of_cons (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hyzB)
          (fun t ht htv ↦ hnow t (by simp [ht]) htv) hr_nou s t hr_mem
  have hno_w_int : ∀ {v : ι} (p : A.oneSkeleton.Walk u v), p.IsPath →
      ∀ z ∈ p.support, z ≠ v → z ≠ w := fun {v} p hp z hz hzv hzw ↦ by
    subst z
    have hdeg1 : ({t | A.oneSkeleton.Adj w t}).ncard = 1 :=
      (hendA.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton w)).2
    have hwu : w ≠ u := fun hwu ↦ by
      rw [hendA, hwu, Set.pair_eq_singleton, Set.ncard_singleton] at hA2; omega
    have haux : ∀ {s t : ι} (q : A.oneSkeleton.Walk s t), q.IsPath → w ∈ q.support →
        w ≠ s → w ≠ t → ∃ x y, x ≠ y ∧ A.oneSkeleton.Adj w x ∧ A.oneSkeleton.Adj w y := by
      intro s t q; induction q with
      | nil => intro _ hm hws _; exact (hws (List.mem_singleton.mp hm)).elim
      | @cons s c t hsc r ih =>
        intro hq hm hws hwt
        have hwr : w ∈ r.support := (List.mem_cons.mp hm).resolve_left hws
        by_cases hwc : w = c
        · subst c; cases r with
          | nil => exact (hwt rfl).elim
          | @cons _ d _ hwd r' =>
            refine ⟨s, d, fun h ↦ ?_, hsc.symm, hwd⟩
            subst h; have hnd := hq.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons,
              SimpleGraph.Walk.support_cons] at hnd
            exact hnd.1 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r'))
        · exact ih hq.of_cons hwr hwc hwt
    obtain ⟨x, y, hxy, hwx, hwy⟩ := haux p hp hz hwu hzv
    have h2le : 2 ≤ ({t | A.oneSkeleton.Adj w t}).ncard := by
      rw [← Set.ncard_pair hxy]
      exact Set.ncard_le_ncard (fun t (ht : t ∈ ({x, y} : Set ι)) ↦ ht.elim (· ▸ hwx)
        (fun h ↦ Set.mem_singleton_iff.mp h ▸ hwy))
        (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfinA w)
    omega
  have hconcat_path : ∀ {s t : ι} (q : A.oneSkeleton.Walk u s), q.IsPath →
      ∀ (hst : A.oneSkeleton.Adj s t), t ∉ q.support → (q.concat hst).IsPath := fun q hq _ ht ↦ by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
    exact ⟨hq.support_nodup, List.nodup_singleton _,
      fun x hx y hy hxy ↦ ht (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩
  have huB : u ∈ B.vertices := (hendB.symm ▸ Set.mem_insert u {w}).1
  obtain ⟨p₀⟩ := hreachA u huA a
    (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hab.symm)
  obtain ⟨p, hp⟩ := p₀.toPath
  by_cases hbp : b ∈ p.support
  · have ha_not : a ∉ (p.takeUntil b hbp).support := fun ha_in ↦ by
      have hnodup := hp.support_nodup
      rw [← SimpleGraph.Walk.take_spec p hbp, SimpleGraph.Walk.support_append] at hnodup
      generalize p.dropUntil b hbp = d at hnodup
      cases d with
      | nil => exact hab.ne rfl
      | @cons _ c _ _ r =>
        rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
        exact (List.nodup_append.mp hnodup).2.2 a ha_in a (SimpleGraph.Walk.end_mem_support r) rfl
    have hc := hconcat_path (p.takeUntil b hbp) (hp.takeUntil hbp) hab.symm ha_not
    exact (hwalk_B _ hc huB (hno_w_int _ hc) (fun _ _ h ↦ h) b a
      (by rw [SimpleGraph.Walk.edges_concat]; simp)).symm
  · have hc := hconcat_path p hp hab hbp
    exact hwalk_B _ hc huB (hno_w_int _ hc) (fun _ _ h ↦ h) a b
      (by rw [SimpleGraph.Walk.edges_concat]; simp)

/-- Uniqueness of the two complementary link arcs between `u` and `w` in a link cycle `L`: any two
link arcs between `u` and `w` either coincide or are complementary. -/
private lemma isLinkArc_eq_or_compl {L : PreAbstractSimplicialComplex ι} {u w : ι}
    {E₁ E₁' : Set (Finset ι)} (h₁ : IsLinkArc L u w E₁) (h₂ : IsLinkArc L u w E₁') :
    E₁' = E₁ ∨ E₁' = {e ∈ L.faces | e.card = 2} \ E₁ := by
  classical
  obtain ⟨hcyc, _, L₁, L₂, hP₁, hP₂, hend₁, hend₂, _, hE₁, hunion, hdisj⟩ := isLinkArc_iff.mp h₁
  obtain ⟨_, _, L₁', _, hP₁', _, hend₁', _, _, hE₁', hunion', _⟩ := isLinkArc_iff.mp h₂
  have hE₂ : {e ∈ L₂.faces | e.card = 2} = {e ∈ L.faces | e.card = 2} \ E₁ := by
    rw [hunion, hE₁]; exact hdisj.symm.sdiff_eq_left.symm.trans (by rw [Set.union_sdiff_left])
  have hdeg1' : ({y | L₁'.oneSkeleton.Adj u y}).ncard = 1 :=
    (hend₁'.symm ▸ Set.mem_insert u {w}).2
  obtain ⟨x₀, hx₀'⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    ({y | L₁'.oneSkeleton.Adj u y}).ncard ≠ 0)
  have hx₀ : L₁'.oneSkeleton.Adj u x₀ := hx₀'
  have hx₀_L : ({u, x₀} : Finset ι) ∈ {e ∈ L.faces | e.card = 2} :=
    hunion' ▸ Or.inl ⟨(PreAbstractSimplicialComplex.oneSkeleton_adj.mp hx₀).2,
      Finset.card_pair hx₀.ne⟩
  have hEq : ∀ {P : PreAbstractSimplicialComplex ι} (hP : P.IsLinkPath),
      {x ∈ P.vertices | ({y | P.oneSkeleton.Adj x y}).ncard = 1} = {u, w} →
      {e ∈ P.faces | e.card = 2} ⊆ {e ∈ L.faces | e.card = 2} →
      ({u, x₀} : Finset ι) ∈ {e ∈ P.faces | e.card = 2} →
      {e ∈ L₁'.faces | e.card = 2} = {e ∈ P.faces | e.card = 2} := fun hP hendP hsubP hxP ↦
    have hx' := PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hx₀.ne, hxP.1⟩
    edges_eq_of_adj_iff fun a b ↦
      ⟨linkPath_adj_subset_of_initial_edge hcyc hP₁' hP hend₁' hendP
          (hunion' ▸ Set.subset_union_left) hsubP hx₀ hx',
       linkPath_adj_subset_of_initial_edge hcyc hP hP₁' hendP hend₁'
          hsubP (hunion' ▸ Set.subset_union_left) hx' hx₀⟩
  rcases hunion ▸ hx₀_L with hx₁ | hx₂
  · left; rw [hE₁', hE₁]; exact hEq hP₁ hend₁ (hunion ▸ Set.subset_union_left) hx₁
  · right; rw [hE₁', ← hE₂]; exact hEq hP₂ hend₂ (hunion ▸ Set.subset_union_right) hx₂

/-- Subcomplex of `{y : ι // y ≠ b}` induced by restricting a subcomplex `P` on `ι` whose vertices
avoid `b`. -/
private def restrictNe (P : PreAbstractSimplicialComplex ι) (b : ι) :
    PreAbstractSimplicialComplex {y : ι // y ≠ b} where
  faces := {σ | σ.map (Function.Embedding.subtype _) ∈ P}
  isRelLowerSet_faces := fun _ hσ ↦
    ⟨Finset.map_nonempty.mp (P.isRelLowerSet_faces hσ).1,
      fun {_} hsub hne ↦ (P.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hsub)
        (Finset.map_nonempty.mpr hne)⟩

/-- If `P` is a link path on `ι` with `b ∉ P.vertices` and endpoints `{c, d}`, then `restrictNe P b`
is a link path on `{y : ι // y ≠ b}` with endpoints `{⟨c, hcb⟩, ⟨d, hdb⟩}`. -/
private lemma restrictNe_isLinkPath {P : PreAbstractSimplicialComplex ι} {b c d : ι}
    (hP : P.IsLinkPath) (hbP : b ∉ P.vertices) (hcb : c ≠ b) (hdb : d ≠ b)
    (hend : {x ∈ P.vertices | ({y | P.oneSkeleton.Adj x y}).ncard = 1} = {c, d}) :
    (restrictNe P b).IsLinkPath ∧
      (restrictNe P b).vertices = {x : {y : ι // y ≠ b} | x.val ∈ P.vertices} ∧
      {x ∈ (restrictNe P b).vertices |
          ({y | (restrictNe P b).oneSkeleton.Adj x y}).ncard = 1} =
        {⟨c, hcb⟩, ⟨d, hdb⟩} := by
  classical
  let Q := restrictNe P b
  obtain ⟨hfinP, hpureP, -, hreachP, hdegP, hP2⟩ :=
    PreAbstractSimplicialComplex.isLinkPath_iff.mp hP
  have hQ_adj : ∀ x y : {z : ι // z ≠ b}, Q.oneSkeleton.Adj x y ↔ P.oneSkeleton.Adj x.val y.val :=
    fun x y ↦ by
      rw [PreAbstractSimplicialComplex.oneSkeleton_adj,
        PreAbstractSimplicialComplex.oneSkeleton_adj]
      change (x ≠ y ∧ ({x, y} : Finset _).map (Function.Embedding.subtype _) ∈ P) ↔ _
      simp [Subtype.ext_iff]
  have hQ_pure : Q.IsPure 1 := PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ hρ ↦ by
    obtain ⟨f, hf, hsub, hfc⟩ := hpureP.exists_coface hρ
    have hfb : ∀ x ∈ f, x ≠ b := fun x hxf hxb ↦
      hbP (hxb ▸ PreAbstractSimplicialComplex.mem_vertices_of_mem hf hxf)
    let f' : Finset {y : ι // y ≠ b} := f.attach.map
      ⟨fun x ↦ ⟨x.val, hfb x.val x.property⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hf'map : f'.map (Function.Embedding.subtype _) = f := by
      ext x; simp only [f', Finset.mem_map, Finset.mem_attach, Function.Embedding.subtype_apply,
        true_and, Subtype.exists]
      exact ⟨fun ⟨y, _, ⟨a, ha, h1⟩, h2⟩ ↦ by
          have hay : a = y := congrArg Subtype.val h1; exact h2 ▸ hay ▸ ha,
        fun hx ↦ ⟨x, hfb x hx, ⟨x, hx, rfl⟩, rfl⟩⟩
    refine ⟨f', show f'.map (Function.Embedding.subtype _) ∈ P from hf'map ▸ hf, fun x hx ↦ ?_,
      by rw [← Finset.card_map (Function.Embedding.subtype _), hf'map, hfc]⟩
    simp only [f', Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨x.val, hsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩), Subtype.ext rfl⟩
  have hQ_V_mem : ∀ x : {y : ι // y ≠ b}, x ∈ Q.vertices ↔ x.val ∈ P.vertices := fun x ↦ by
    simp only [PreAbstractSimplicialComplex.mem_vertices]
    change ({x} : Finset _).map (Function.Embedding.subtype _) ∈ P ↔ {x.val} ∈ P; simp
  have hdegQ : ∀ x : {y : ι // y ≠ b},
      ({y | Q.oneSkeleton.Adj x y}).ncard = ({z | P.oneSkeleton.Adj x.val z}).ncard := fun x ↦ by
    have himg : Subtype.val '' {y | Q.oneSkeleton.Adj x y} = {z | P.oneSkeleton.Adj x.val z} := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, hQ_adj]
      exact ⟨fun ⟨y, h, hyz⟩ ↦ hyz ▸ h, fun h ↦ ⟨⟨z, fun hzb ↦
        hbP (hzb ▸ PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h)⟩, h, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hend_mem : ∀ x : ι,
      x ∈ P.vertices ∧ ({y | P.oneSkeleton.Adj x y}).ncard = 1 ↔ x = c ∨ x = d := fun x ↦ by
    simpa [Set.mem_ofPred_eq] using Set.ext_iff.mp hend x
  have hendQ : {x ∈ Q.vertices | ({y | Q.oneSkeleton.Adj x y}).ncard = 1} =
      {⟨c, hcb⟩, ⟨d, hdb⟩} := by
    ext x; simp only [Set.mem_ofPred_eq, hQ_V_mem, hdegQ, hend_mem, Set.mem_insert_iff,
      Set.mem_singleton_iff, Subtype.ext_iff]
  have hcd' : (⟨c, hcb⟩ : {y : ι // y ≠ b}) ≠ ⟨d, hdb⟩ := fun h ↦ by
    have hcd : c = d := congrArg Subtype.val h
    rw [hend, hcd, Set.pair_eq_singleton, Set.ncard_singleton] at hP2; omega
  refine ⟨PreAbstractSimplicialComplex.isLinkPath_iff.mpr ⟨by
    rw [PreAbstractSimplicialComplex.isFinite_def]
    exact (hfinP.subset (show Subtype.val '' Q.vertices ⊆ P.vertices from
      fun _ ⟨x, hx, h⟩ ↦ h ▸ (hQ_V_mem x).mp hx)).of_finite_image Subtype.val_injective.injOn,
    hQ_pure, PreAbstractSimplicialComplex.vertices_nonempty_iff.mp
      ⟨⟨c, hcb⟩, (hQ_V_mem ⟨c, hcb⟩).mpr ((hend_mem c).mpr (Or.inl rfl)).1⟩,
    fun x hx y hy ↦ by
      have hr := hreachP x.val ((hQ_V_mem x).mp hx) y.val ((hQ_V_mem y).mp hy)
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      exact hr.rec (motive := fun z _ ↦ ∀ hzb : z ≠ b, Q.oneSkeleton.Reachable x ⟨z, hzb⟩)
        (fun _ ↦ .refl x) (fun {s t} _ hs ih htb ↦ by
          have hsb : s ≠ b := fun h ↦
            hbP (h ▸ PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hs.symm)
          exact (ih hsb).trans ((hQ_adj ⟨s, hsb⟩ ⟨t, htb⟩).mpr hs).reachable) y.property,
    fun x hx ↦ hdegQ x ▸ hdegP x.val ((hQ_V_mem x).mp hx),
    by rw [hendQ, Set.ncard_pair hcd']⟩, Set.ext hQ_V_mem, hendQ⟩

end Helpers

/-! ### 2. Shrink-split reconstruction (`sp ∘ sh ≃ id`) -/

section ShrinkReconstruction

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- Shrinking a combinatorial cable `{a, b}` of a closed surface triangulation `K` is inverted by a
corner split at the contracted vertex `⟨a, hab⟩`: there exist distinct neighbors `u, w` of
`⟨a, hab⟩` in `K' := K.edgeShrink a b hab` and a link arc `E₁` between `u` and `w` in
`K'.vertexLink ⟨a, hab⟩` such that `K` is simplicially equivalent to
`K'.cornerSplit u ⟨a, hab⟩ w E₁`. -/
theorem IsClosedSurfaceTriangulation.exists_cornerSplit_equiv_of_edgeShrink
    (hK : K.IsClosedSurfaceTriangulation) {a b : ι} (hab : a ≠ b)
    (hc : K.IsCombinatorialCable a b) :
    let K' := K.edgeShrink a b hab
    let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
    ∃ (u w : {y : ι // y ≠ b}) (E₁ : Set (Finset {y : ι // y ≠ b})),
      IsLinkArc (K'.vertexLink q₀) u w E₁ ∧
      Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
        (K'.cornerSplit u q₀ w E₁).toPreAbstractSimplicialComplex) := by
  classical
  let K' := K.edgeShrink a b hab; let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  obtain ⟨hadj, hnrod⟩ := isCombinatorialCable_iff.mp hc
  have hK' : K'.IsClosedSurfaceTriangulation := hK.edgeShrink_of_isCombinatorialCable hab hc
  have hnc := hK.isSurfaceTriangulation.isNonCollidingShrink_of_isCombinatorialCable hc
  have hfac : ∀ z : ι, K.oneSkeleton.Adj a z → K.oneSkeleton.Adj b z →
      ({a, b, z} : Finset ι) ∈ K := fun z haz hbz ↦ by
    by_contra hnm
    exact hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inl (inNonfacialTriangle_iff.mpr
      ⟨z, isNonfacialTriangle_iff_not_mem.mpr ⟨hab, hbz.ne, haz.ne, hadj, hbz, haz, hnm⟩⟩)⟩)
  rcases hK.isSurfaceTriangulation.exists_facial_neighbors hadj with ⟨hbe, _⟩ |
    ⟨_, c, d, hcd, hca, hcb, hda, hdb, hmc, hmd, huniq⟩
  · exact (hK.not_isBoundaryEdge a b hbe).elim
  let u : {y : ι // y ≠ b} := ⟨c, hcb⟩; let w : {y : ι // y ≠ b} := ⟨d, hdb⟩
  obtain ⟨hPa, hVa, henda⟩ := linkCycle_delVertex (isInteriorVertex_iff.mp (hK.isInteriorVertex a))
    hcd (oneSkeleton_vertexLink_adj_iff.mpr ⟨hcb.symm, hab, hca.symm, hmc⟩)
    (oneSkeleton_vertexLink_adj_iff.mpr ⟨hdb.symm, hab, hda.symm, hmd⟩)
  obtain ⟨hPb, hVb, hendb⟩ := linkCycle_delVertex (isInteriorVertex_iff.mp (hK.isInteriorVertex b))
    hcd (oneSkeleton_vertexLink_adj_iff.mpr
      ⟨hca.symm, hab.symm, hcb.symm, triple_swap12 a b c ▸ hmc⟩)
    (oneSkeleton_vertexLink_adj_iff.mpr ⟨hda.symm, hab.symm, hdb.symm, triple_swap12 a b d ▸ hmd⟩)
  let L₁ := restrictNe (delVertex (K.vertexLink b) a) b
  let L₂ := restrictNe (delVertex (K.vertexLink a) b) b
  obtain ⟨hL₁_path, hL₁_V, hL₁_end⟩ := restrictNe_isLinkPath hPb
    (fun h ↦ K.oneSkeleton.loopless.irrefl b (mem_vertices_vertexLink_iff.mp (hVb ▸ h).1))
    hcb hdb hendb
  obtain ⟨hL₂_path, hL₂_V, hL₂_end⟩ :=
    restrictNe_isLinkPath hPa (fun h ↦ (hVa ▸ h).2 rfl) hcb hdb henda
  let E₁ : Set (Finset {y : ι // y ≠ b}) := {e ∈ L₁.faces | e.card = 2}
  have hL_pair : ∀ (v₀ v₁ : ι) {x y : {s : ι // s ≠ b}},
      (({x, y} : Finset _) ∈ restrictNe (delVertex (K.vertexLink v₀) v₁) b ↔
        x.val ≠ v₀ ∧ y.val ≠ v₀ ∧ x.val ≠ v₁ ∧ y.val ≠ v₁ ∧
            ({v₀, x.val, y.val} : Finset ι) ∈ K) := by
    intro v₀ v₁ x y
    change ({x, y} : Finset _).map (Function.Embedding.subtype _) ∈ K.vertexLink v₀ ∧
      v₁ ∉ ({x, y} : Finset _).map (Function.Embedding.subtype _) ↔ _
    simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.subtype_apply,
      Finset.mem_insert, Finset.mem_singleton, not_or, mem_vertexLink_iff, Finset.insert_nonempty,
      true_and]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, hm⟩, h3, h4⟩ ↦ ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, hm⟩,
      fun ⟨h1, h2, h3, h4, hm⟩ ↦ ⟨⟨⟨Ne.symm h1, Ne.symm h2⟩, hm⟩, Ne.symm h3, Ne.symm h4⟩⟩
  have hL₁_pair : ∀ {x y : {s : ι // s ≠ b}},
      ({x, y} : Finset _) ∈ L₁ ↔ x.val ≠ a ∧ y.val ≠ a ∧ ({b, x.val, y.val} : Finset ι) ∈ K :=
          fun {x y} ↦
    by simpa [L₁, x.property, y.property] using hL_pair b a (x := x) (y := y)
  have hL₂_pair : ∀ {x y : {s : ι // s ≠ b}},
      ({x, y} : Finset _) ∈ L₂ ↔ x.val ≠ a ∧ y.val ≠ a ∧ ({a, x.val, y.val} : Finset ι) ∈ K :=
          fun {x y} ↦
    by simpa [L₂, x.property, y.property] using hL_pair a b (x := x) (y := y)
  have hmk_lk : ∀ {x y : {s : ι // s ≠ b}}, x ≠ y → x.val ≠ a → y.val ≠ a →
      (({a, x.val, y.val} : Finset ι) ∈ K ∨ ({b, x.val, y.val} : Finset ι) ∈ K) →
      ({x, y} : Finset _) ∈ K'.vertexLink q₀ := fun {x y} hxy hxa hya htri ↦ by
    have hxq : x ≠ q₀ := fun h ↦ hxa (congrArg Subtype.val h)
    have hyq : y ≠ q₀ := fun h ↦ hya (congrArg Subtype.val h)
    exact (PreAbstractSimplicialComplex.oneSkeleton_adj.mp (oneSkeleton_vertexLink_adj_iff.mpr
      ⟨hxy, hxq.symm, hyq.symm, (edgeShrink_triple_left_iff hxq hyq).mpr htri⟩)).2
  have hpart : {e ∈ (K'.vertexLink q₀).faces | e.card = 2} =
      {e ∈ L₁.faces | e.card = 2} ∪ {e ∈ L₂.faces | e.card = 2} := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_union]; constructor
    · rintro ⟨he, hc2⟩; obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      obtain ⟨_, hxq, hyq, hm⟩ := oneSkeleton_vertexLink_adj_iff.mp
        (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hxy, he⟩)
      have hxa : x.val ≠ a := fun h ↦ hxq (Subtype.ext h.symm)
      have hya : y.val ≠ a := fun h ↦ hyq (Subtype.ext h.symm)
      exact ((edgeShrink_triple_left_iff hxq.symm hyq.symm).mp hm).elim
        (fun hma ↦ Or.inr ⟨hL₂_pair.mpr ⟨hxa, hya, hma⟩, Finset.card_pair hxy⟩)
        (fun hmb ↦ Or.inl ⟨hL₁_pair.mpr ⟨hxa, hya, hmb⟩, Finset.card_pair hxy⟩)
    · rintro (⟨he, hc2⟩ | ⟨he, hc2⟩)
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
        obtain ⟨hxa, hya, hmb⟩ := hL₁_pair.mp he
        exact ⟨hmk_lk hxy hxa hya (Or.inr hmb), Finset.card_pair hxy⟩
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
        obtain ⟨hxa, hya, hma⟩ := hL₂_pair.mp he
        exact ⟨hmk_lk hxy hxa hya (Or.inl hma), Finset.card_pair hxy⟩
  have hLinkArc : IsLinkArc (K'.vertexLink q₀) u w E₁ := by
    refine isLinkArc_iff.mpr ⟨isInteriorVertex_iff.mp (hK'.isInteriorVertex q₀),
      fun h ↦ hcd (congrArg Subtype.val h), L₁, L₂, hL₁_path, hL₂_path, hL₁_end, hL₂_end, ?_, rfl,
      hpart, ?_⟩
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
        u, w, L₁, L₂, hL₁_V, hL₂_V, Set.mem_ofPred_eq, hVb, hVa, Set.mem_sdiff,
        mem_vertices_vertexLink_iff]
      refine ⟨fun ⟨⟨hbx, hxa⟩, ⟨hax, hxb⟩⟩ ↦ huniq x.val hxa hxb (hfac x.val hax hbx), ?_⟩
      rintro (hxc | hxd)
      · rw [hxc]
        exact ⟨⟨adj_of_triple hcb.symm (triple_rot231 a b c ▸ hmc), hca⟩,
          ⟨adj_of_triple hca.symm (triple_swap23 a b c ▸ hmc), hcb⟩⟩
      · rw [hxd]
        exact ⟨⟨adj_of_triple hdb.symm (triple_rot231 a b d ▸ hmd), hda⟩,
          ⟨adj_of_triple hda.symm (triple_swap23 a b d ▸ hmd), hdb⟩⟩
    · refine Set.disjoint_left.mpr fun e h1 h2 ↦ ?_
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h1.2
      obtain ⟨hxa, hya, hmb⟩ := hL₁_pair.mp h1.1
      exact isNonCollidingShrink_iff_finset.mp hnc x.val y.val (fun h ↦ hxy (Subtype.ext h))
        hxa hya x.property y.property (hL₂_pair.mp h2.1).2.2 hmb
  let eV : ι ≃ Option {y : ι // y ≠ b} := (Equiv.optionSubtypeNe b).symm
  have heV_b : eV b = none := by simp [eV]
  have heV_ne : ∀ {x : ι} (hx : x ≠ b), eV x = some ⟨x, hx⟩ := fun {x} hx ↦
    (Equiv.symm_apply_eq (Equiv.optionSubtypeNe b)).mpr rfl
  have hsub_opt : ∀ {t : ι} {S : Finset {s : ι // s ≠ b}},
      eV t ∈ Option.some '' (S : Set _) → ∃ p ∈ S, t = p.val := by
    rintro t S ⟨p, hp, hpe⟩
    by_cases htb : t = b
    · rw [htb, heV_b] at hpe; simp at hpe
    · rw [heV_ne htb] at hpe
      exact ⟨p, hp, (congrArg Subtype.val (Option.some_injective _ hpe)).symm⟩
  have hsub_ins : ∀ {σ : Finset ι} {v₀ : ι} {z₀ : Option {s : ι // s ≠ b}}
      {x y : {s : ι // s ≠ b}}, eV v₀ = z₀ → σ.Nonempty → ({v₀, x.val, y.val} : Finset ι) ∈ K →
      ((σ.map eV.toEmbedding : Finset _) : Set _) ⊆
        insert z₀ (Option.some '' (({x, y} : Finset _) : Set _)) → σ ∈ K := by
    intro σ v₀ z₀ x y hv0 hσne hK3 hsub
    refine (K.isRelLowerSet_faces hK3).2 (fun t ht ↦ ?_) hσne
    have hmem : eV t ∈ insert z₀ (Option.some '' (({x, y} : Finset _) : Set _)) :=
      hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨t, ht, rfl⟩))
    rcases hmem with h0 | h1
    · simp [eV.injective (h0.trans hv0.symm)]
    · obtain ⟨p, hp, rfl⟩ := hsub_opt h1
      rcases (by simpa using hp : p = x ∨ p = y) with rfl | rfl <;> simp
  have hsub_ab : ∀ {σ : Finset ι} {z : {s : ι // s ≠ b}}, σ.Nonempty →
      ({a, b, z.val} : Finset ι) ∈ K →
      ((σ.map eV.toEmbedding : Finset _) : Set _) ⊆ ({none, some q₀, some z} : Set _) →
      σ ∈ K := fun {σ z} hσne hmz hsub ↦
    hsub_ins (x := q₀) (y := z) heV_b hσne (triple_swap12 a b z.val ▸ hmz) fun s hs ↦
      (hsub hs).elim Or.inl fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨q₀, by simp, h1.symm⟩)
        (fun h2 ↦ Or.inr ⟨z, by simp, h2.symm⟩)
  refine ⟨u, w, E₁, hLinkArc, ⟨{
    toEquiv := eV
    map_mem_iff' := fun σ ↦ by
      change σ.map eV.toEmbedding ∈ K'.cornerSplit u q₀ w E₁ ↔ σ ∈ K
      rw [mem_cornerSplit_iff, Finset.map_nonempty, Finset.card_map]
      constructor
      · rintro ⟨hσne, hcases⟩
        rcases hcases with hc1 | hsu | hsw | ⟨τ, hτK', hτc, hq0τ, hsub⟩ |
          ⟨e, he1, _, hec, hsub⟩ | ⟨e, he1, helk, hec, hsub⟩
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1; exact K.singleton_mem x
        · exact hsub_ab hσne hmc hsu
        · exact hsub_ab hσne hmd hsw
        · obtain ⟨x, y, z, _, _, _, rfl⟩ := Finset.card_eq_three.mp hτc
          have hxq : x ≠ q₀ := fun h ↦ hq0τ (h ▸ by simp)
          have hyq : y ≠ q₀ := fun h ↦ hq0τ (h ▸ by simp)
          have hzq : z ≠ q₀ := fun h ↦ hq0τ (h ▸ by simp)
          refine (K.isRelLowerSet_faces ((edgeShrink_triple_ne_iff hxq hyq hzq).mp hτK')).2
            (fun t ht ↦ ?_) hσne
          obtain ⟨p, hpτ, rfl⟩ :=
            hsub_opt (hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨t, ht, rfl⟩)))
          rcases (by simpa using hpτ : p = x ∨ p = y ∨ p = z) with rfl | rfl | rfl <;> simp
        · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hec
          exact hsub_ins heV_b hσne (hL₁_pair.mp he1.1).2.2 hsub
        · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hec
          have he2 : ({x, y} : Finset _) ∈ {e ∈ L₂.faces | e.card = 2} :=
            (show ({x, y} : Finset _) ∈ {e ∈ L₁.faces | e.card = 2} ∪
              {e ∈ L₂.faces | e.card = 2} from hpart ▸ ⟨helk, Finset.card_pair hxy⟩).resolve_left
              he1
          exact hsub_ins (heV_ne hab) hσne (hL₂_pair.mp he2.1).2.2 hsub
      · intro hσK; refine ⟨(K.isRelLowerSet_faces hσK).1, ?_⟩
        obtain ⟨T, hTK, hσT, hTc⟩ := hK.isSurfaceTriangulation.isPure_two.exists_coface hσK
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hTc
        have hmap_ab : ∀ {t : {s : ι // s ≠ b}}, (∀ r ∈ σ, r ∈ ({a, b, t.val} : Finset ι)) →
            ((σ.map eV.toEmbedding : Finset _) : Set _) ⊆ ({none, some q₀, some t} : Set _) := by
          intro t hsub s hs; obtain ⟨p, hpσ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hs)
          rcases (by simpa using hsub p hpσ : p = a ∨ p = b ∨ p = t.val) with rfl | rfl | rfl <;>
            simp [heV_b, heV_ne hab, heV_ne t.property, q₀]
        have hmap_v : ∀ {v₀ : ι} {p' q' : {s : ι // s ≠ b}} {z₀ : Option {s : ι // s ≠ b}},
            eV v₀ = z₀ → (∀ r ∈ σ, r ∈ ({v₀, p'.val, q'.val} : Finset ι)) →
            ((σ.map eV.toEmbedding : Finset _) : Set _) ⊆
              insert z₀ (Option.some '' (({p', q'} : Finset _) : Set _)) := by
          intro v₀ p' q' z₀ hv0 hsub s hs
          obtain ⟨r, hrσ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hs)
          rcases (by simpa using hsub r hrσ : r = v₀ ∨ r = p'.val ∨ r = q'.val) with rfl | rfl | rfl
          · exact Or.inl hv0
          · exact Or.inr ⟨p', by simp, (heV_ne p'.property).symm⟩
          · exact Or.inr ⟨q', by simp, (heV_ne q'.property).symm⟩
        have herase2 : ∀ {v₀ v₁ : ι}, v₀ ∈ ({x, y, z} : Finset ι) → v₁ ∉ ({x, y, z} : Finset ι) →
            ∃ p q : ι, p ≠ q ∧ p ≠ v₀ ∧ q ≠ v₀ ∧ p ≠ v₁ ∧ q ≠ v₁ ∧
              ({x, y, z} : Finset ι) = {v₀, p, q} := fun {v₀ v₁} hv0 hv1 ↦ by
          obtain ⟨p, q, hpq, hfeq⟩ := Finset.card_eq_two.mp
            (by rw [Finset.card_erase_of_mem hv0, card_triple hxy hxz hyz])
          exact ⟨p, q, hpq, Finset.ne_of_mem_erase (hfeq ▸ Finset.mem_insert_self p {q}),
            Finset.ne_of_mem_erase (hfeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)),
            fun h ↦ hv1 (h ▸ Finset.mem_of_mem_erase (hfeq ▸ Finset.mem_insert_self p {q})),
            fun h ↦ hv1 (h ▸ Finset.mem_of_mem_erase
              (hfeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))),
            by rw [← Finset.insert_erase hv0, hfeq]⟩
        by_cases haT : a ∈ ({x, y, z} : Finset ι)
        · by_cases hbT : b ∈ ({x, y, z} : Finset ι)
          · obtain ⟨t, htT, htab⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (by rw [Finset.card_pair hab, card_triple hxy hxz hyz]; omega :
                ({a, b} : Finset ι).card < ({x, y, z} : Finset ι).card)
            have hta : t ≠ a := fun h ↦ htab (by simp [h])
            have htb : t ≠ b := fun h ↦ htab (by simp [h])
            have hTeq : ({x, y, z} : Finset ι) = {a, b, t} := (Finset.eq_of_subset_of_card_le
              (by simp [Finset.insert_subset_iff, haT, hbT, htT])
              (by rw [card_triple hxy hxz hyz, card_triple hab hta.symm htb.symm])).symm
            rcases huniq t hta htb (hTeq ▸ hTK) with htc | htd
            · exact Or.inr (Or.inl (hmap_ab (t := u) fun r hr ↦ by
                have := hσT hr; rwa [hTeq, htc] at this))
            · exact Or.inr (Or.inr (Or.inl (hmap_ab (t := w) fun r hr ↦ by
                have := hσT hr; rwa [hTeq, htd] at this)))
          · obtain ⟨p, q, hpq, hpa, hqa, hpb, hqb, hTeq⟩ := herase2 haT hbT
            let p' : {s : ι // s ≠ b} := ⟨p, hpb⟩; let q' : {s : ι // s ≠ b} := ⟨q, hqb⟩
            have hpq' : p' ≠ q' := fun h ↦ hpq (congrArg Subtype.val h)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨{p', q'},
              fun h1 ↦ isNonCollidingShrink_iff_finset.mp hnc p q hpq hpa hqa hpb hqb
                (hTeq ▸ hTK) (hL₁_pair.mp h1.1).2.2,
              hmk_lk hpq' hpa hqa (Or.inl (hTeq ▸ hTK)), Finset.card_pair hpq',
              hmap_v (heV_ne hab) fun r hr ↦ hTeq ▸ hσT hr⟩))))
        · by_cases hbT : b ∈ ({x, y, z} : Finset ι)
          · obtain ⟨p, q, hpq, hpb, hqb, hpa, hqa, hTeq⟩ := herase2 hbT haT
            let p' : {s : ι // s ≠ b} := ⟨p, hpb⟩; let q' : {s : ι // s ≠ b} := ⟨q, hqb⟩
            have hpq' : p' ≠ q' := fun h ↦ hpq (congrArg Subtype.val h)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨{p', q'},
              ⟨hL₁_pair.mpr ⟨hpa, hqa, hTeq ▸ hTK⟩, Finset.card_pair hpq'⟩,
              hmk_lk hpq' hpa hqa (Or.inr (hTeq ▸ hTK)), Finset.card_pair hpq',
              hmap_v heV_b fun r hr ↦ hTeq ▸ hσT hr⟩))))
          · have hxb : x ≠ b := fun h ↦ hbT (by simp [h])
            have hyb : y ≠ b := fun h ↦ hbT (by simp [h])
            have hzb : z ≠ b := fun h ↦ hbT (by simp [h])
            let x' : {s : ι // s ≠ b} := ⟨x, hxb⟩; let y' : {s : ι // s ≠ b} := ⟨y, hyb⟩
            let z' : {s : ι // s ≠ b} := ⟨z, hzb⟩
            have hxq : x' ≠ q₀ := fun h ↦ haT (by simp [show x = a from congrArg Subtype.val h])
            have hyq : y' ≠ q₀ := fun h ↦ haT (by simp [show y = a from congrArg Subtype.val h])
            have hzq : z' ≠ q₀ := fun h ↦ haT (by simp [show z = a from congrArg Subtype.val h])
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨{x', y', z'},
              (edgeShrink_triple_ne_iff hxq hyq hzq).mpr hTK,
              card_triple (fun h ↦ hxy (congrArg Subtype.val h))
                (fun h ↦ hxz (congrArg Subtype.val h)) (fun h ↦ hyz (congrArg Subtype.val h)),
              by simp [hxq.symm, hyq.symm, hzq.symm], fun s hs ↦ ?_⟩)))
            obtain ⟨r, hrσ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hs)
            rcases (by simpa using hσT hrσ : r = x ∨ r = y ∨ r = z) with rfl | rfl | rfl <;>
              exact ⟨⟨_, ‹_›⟩, by simp [x', y', z'], (heV_ne ‹_›).symm⟩
  }⟩⟩

end ShrinkReconstruction

/-! ### 3. Corner-split symmetry, arc-choice invariance, and equivalence transport -/

section CornerSplitInvariance

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- Swapping the two split vertices `none ↔ some v` induces a simplicial equivalence between
`K.cornerSplit u v w E₁` and the corner split with the complementary link-edge set. -/
theorem cornerSplit_simplicialEquiv_swap {u v w : ι} (E₁ : Set (Finset ι)) :
    Nonempty ((K.cornerSplit u v w E₁).toPreAbstractSimplicialComplex.SimplicialEquiv
      (K.cornerSplit u v w
        ({e ∈ (K.vertexLink v).faces | e.card = 2} \ E₁)).toPreAbstractSimplicialComplex) := by
  classical
  let s := swapNoneSome v
  have hs_none : s none = some v := by simp [s, swapNoneSome]
  have hs_v : s (some v) = none := by simp [s, swapNoneSome]
  have hs_ne : ∀ {x : ι}, x ≠ v → s (some x) = some x := fun {x} hxv ↦ by
    simp [s, swapNoneSome, hxv]
  have hs_invol : ∀ a : Option ι, s (s a) = a := s.left_inv
  have hs_img_sub : ∀ {σ : Finset (Option ι)} {A : Set (Option ι)},
      ((σ.map s.toEmbedding : Finset (Option ι)) : Set (Option ι)) ⊆ A ↔
        (σ : Set (Option ι)) ⊆ s '' A := fun {σ A} ↦ by
    rw [Finset.coe_map]; constructor
    · intro h a ha; exact ⟨s a, h ⟨a, ha, rfl⟩, hs_invol a⟩
    · rintro h _ ⟨a, ha, rfl⟩; obtain ⟨b, hb, hba⟩ := h ha
      exact (show s a = b by rw [← hba, hs_invol]) ▸ hb
  have himg_pair : ∀ x : ι, s '' ({none, some v, some x} : Set (Option ι)) =
      {none, some v, some x} := fun x ↦ by
    simp only [Set.image_insert_eq, Set.image_singleton, hs_none, hs_v]
    by_cases hxv : x = v
    · subst x; ext y; simp [hs_v]; tauto
    · ext y; simp [hs_ne hxv]; tauto
  have himg_notv : ∀ {T : Finset ι}, v ∉ T →
      s '' (Option.some '' (T : Set ι)) = Option.some '' (T : Set ι) := fun {T} hvT ↦ by
    ext y; simp only [Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨_, ⟨x, hxT, rfl⟩, hy⟩ ↦ ⟨x, hxT, by rw [← hy, hs_ne (fun h ↦ hvT (h ▸ hxT))]⟩,
      fun ⟨x, hxT, hy⟩ ↦ ⟨some x, ⟨x, hxT, rfl⟩, by rw [hs_ne (fun h ↦ hvT (h ▸ hxT)), hy]⟩⟩
  refine ⟨{
    toEquiv := s
    map_mem_iff' := fun σ ↦ by
      change σ.map s.toEmbedding ∈
          K.cornerSplit u v w ({e ∈ (K.vertexLink v).faces | e.card = 2} \ E₁) ↔
        σ ∈ K.cornerSplit u v w E₁
      rw [mem_cornerSplit_iff, mem_cornerSplit_iff, Finset.map_nonempty, Finset.card_map]
      refine and_congr_right fun _ ↦ ?_
      simp only [hs_img_sub, himg_pair]
      refine or_congr_right (or_congr_right (or_congr_right (or_congr ?_ ?_)))
      · exact exists_congr fun τ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          and_congr_right fun hvτ ↦ by rw [himg_notv hvτ]
      · refine or_comm.trans (or_congr ?_ ?_) <;>
        · refine exists_congr fun e ↦ ?_
          by_cases helk : e ∈ K.vertexLink v
          · by_cases hec : e.card = 2
            · simp only [helk, hec, true_and, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not,
                Set.image_insert_eq, hs_none, hs_v, himg_notv (mem_vertexLink_iff.mp helk).2.1]
              exact and_congr_left fun _ ↦ by tauto
            · simp [hec]
          · simp [helk]
  }⟩

/-- Arc-choice invariance of corner splitting: any two link arcs between `u` and `w` in the link
cycle `K.vertexLink v` produce simplicially equivalent corner splits. -/
theorem cornerSplit_simplicialEquiv_of_isLinkArc {u v w : ι} {E₁ E₁' : Set (Finset ι)}
    (h₁ : IsLinkArc (K.vertexLink v) u w E₁) (h₂ : IsLinkArc (K.vertexLink v) u w E₁') :
    Nonempty ((K.cornerSplit u v w E₁).toPreAbstractSimplicialComplex.SimplicialEquiv
      (K.cornerSplit u v w E₁').toPreAbstractSimplicialComplex) := by
  rcases isLinkArc_eq_or_compl h₁ h₂ with rfl | rfl
  · exact ⟨PreAbstractSimplicialComplex.SimplicialEquiv.refl _⟩
  · exact cornerSplit_simplicialEquiv_swap E₁

/-- Transport of `IsLinkArc` and `cornerSplit` along a simplicial equivalence `e : K ≃ L`. -/
theorem cornerSplit_congr_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    {u v w : ι} {E₁ : Set (Finset ι)} (harc : IsLinkArc (K.vertexLink v) u w E₁) :
    let E₁' : Set (Finset κ) := (Finset.map e.toEquiv.toEmbedding) '' E₁
    IsLinkArc (L.vertexLink (e v)) (e u) (e w) E₁' ∧
      Nonempty ((K.cornerSplit u v w E₁).toPreAbstractSimplicialComplex.SimplicialEquiv
        (L.cornerSplit (e u) (e v) (e w) E₁').toPreAbstractSimplicialComplex) := by
  classical
  let E₁' : Set (Finset κ) := (Finset.map e.toEquiv.toEmbedding) '' E₁
  obtain ⟨hcyc, huw, L₁, L₂, hP₁, hP₂, hend₁, hend₂, hinter, hE₁, hunion, hdisj⟩ :=
    isLinkArc_iff.mp harc
  let L₁' := mapComplex L₁ e.toEquiv; let L₂' := mapComplex L₂ e.toEquiv
  have he_symm_apply : ∀ x : ι, e.toEquiv.symm (e x) = x := e.toEquiv.symm_apply_apply
  let eF : Finset ι ≃ Finset κ :=
    { toFun := Finset.map e.toEquiv.toEmbedding
      invFun := Finset.map e.toEquiv.symm.toEmbedding
      left_inv := fun g ↦ by ext x; simp [he_symm_apply]
      right_inv := fun f ↦ by ext y; simp }
  have hmap_edges : ∀ (P : PreAbstractSimplicialComplex ι),
      {f ∈ (mapComplex P e.toEquiv).faces | f.card = 2} = eF '' {f ∈ P.faces | f.card = 2} :=
    fun P ↦ by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨hf, hc⟩ ↦ ⟨eF.symm f, ⟨hf, by simpa [eF] using hc⟩, eF.apply_symm_apply f⟩,
        fun ⟨g, ⟨hg, hc⟩, hgf⟩ ↦ hgf ▸ ⟨show eF.symm (eF g) ∈ P from (eF.symm_apply_apply g).symm ▸
          hg, by simpa [eF] using hc⟩⟩
  have hmap_V : ∀ (P : PreAbstractSimplicialComplex ι),
      (mapComplex P e.toEquiv).vertices = e.toEquiv '' P.vertices := fun P ↦ by
    let eqP := mapComplexEquiv P e.toEquiv
    ext y; simp only [Set.mem_image]
    exact ⟨fun hy ↦ ⟨e.toEquiv.symm y, (eqP.mem_vertices_iff _).mp
        (by change e.toEquiv (e.toEquiv.symm y) ∈ _; simpa using hy), e.toEquiv.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (eqP.mem_vertices_iff x).mpr hx⟩
  have hmap_end : ∀ (P : PreAbstractSimplicialComplex ι),
      {x ∈ (mapComplex P e.toEquiv).vertices |
          ({y | (mapComplex P e.toEquiv).oneSkeleton.Adj x y}).ncard = 1} =
        e.toEquiv '' {x ∈ P.vertices | ({y | P.oneSkeleton.Adj x y}).ncard = 1} := fun P ↦ by
    let eqP := mapComplexEquiv P e.toEquiv
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, hmap_V P]
    exact ⟨fun ⟨⟨x, hx, hxy⟩, hd⟩ ↦ ⟨x, ⟨hx,
        by rwa [← eqP.ncard_oneSkeleton_neighbors_eq x, show eqP x = y from hxy]⟩, hxy⟩,
      fun ⟨x, ⟨hx, hd⟩, hxy⟩ ↦ ⟨⟨x, hx, hxy⟩,
        by rw [← show eqP x = y from hxy, eqP.ncard_oneSkeleton_neighbors_eq x]; exact hd⟩⟩
  have hvl_mem : ∀ f : Finset ι, eF f ∈ L.vertexLink (e v) ↔ f ∈ K.vertexLink v := fun f ↦ by
    rw [mem_vertexLink_iff, mem_vertexLink_iff]
    have hne : (eF f).Nonempty ↔ f.Nonempty := Finset.map_nonempty
    have hnot : e v ∉ eF f ↔ v ∉ f := by simp [eF, he_symm_apply]
    have hins : insert (e v) (eF f) = eF (insert v f) := by ext y; simp [eF]
    rw [hne, hnot, hins]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ e.map_mem_iff (insert v f)
  have hL_edges : {f ∈ (L.vertexLink (e v)).faces | f.card = 2} =
      eF '' {f ∈ (K.vertexLink v).faces | f.card = 2} := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨hf, hc⟩ ↦ ⟨eF.symm f, ⟨(hvl_mem _).mp ((eF.apply_symm_apply f).symm ▸ hf),
        by simpa [eF] using hc⟩, eF.apply_symm_apply f⟩,
      fun ⟨g, ⟨hg, hc⟩, hgf⟩ ↦ hgf ▸ ⟨(hvl_mem g).mpr hg, by simpa [eF] using hc⟩⟩
  have harc' : IsLinkArc (L.vertexLink (e v)) (e u) (e w) E₁' := by
    refine isLinkArc_iff.mpr ⟨(vertexLinkEquiv e v).isLinkCycle_iff.mpr hcyc,
      fun h ↦ huw (e.toEquiv.injective h), L₁', L₂',
      (mapComplexEquiv L₁ e.toEquiv).isLinkPath_iff.mpr hP₁,
      (mapComplexEquiv L₂ e.toEquiv).isLinkPath_iff.mpr hP₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmap_end L₁, hend₁, Set.image_pair]; rfl
    · rw [hmap_end L₂, hend₂, Set.image_pair]; rfl
    · rw [hmap_V L₁, hmap_V L₂, ← Set.image_inter e.toEquiv.injective, hinter, Set.image_pair]; rfl
    · rw [hmap_edges L₁, ← hE₁]; rfl
    · rw [hL_edges, hunion, Set.image_union, hmap_edges L₁, hmap_edges L₂]
    · rw [hmap_edges L₁, hmap_edges L₂]
      exact Set.disjoint_image_of_injective eF.injective hdisj
  let eOpt : Option ι ≃ Option κ := Equiv.optionCongr e.toEquiv
  have hsub_iff : ∀ {σ : Finset (Option ι)} {A : Set (Option ι)},
      ((σ.map eOpt.toEmbedding : Finset (Option κ)) : Set (Option κ)) ⊆ eOpt '' A ↔
        (σ : Set (Option ι)) ⊆ A := fun {σ A} ↦ by
    rw [Finset.coe_map]; exact Set.image_subset_image_iff eOpt.injective
  have himg_triple : ∀ x : ι,
      ({none, some (e v), some (e x)} : Set (Option κ)) = eOpt '' {none, some v, some x} :=
    fun x ↦ by simp [Set.image_insert_eq, eOpt]
  have himg_some : ∀ S : Finset ι,
      Option.some '' ((eF S : Finset κ) : Set κ) = eOpt '' (Option.some '' (S : Set ι)) :=
    fun S ↦ by
      change Option.some '' ((S.map e.toEquiv.toEmbedding : Finset κ) : Set κ) = _
      rw [Finset.coe_map, Set.image_image, Set.image_image]; rfl
  have hE1_iff : ∀ f : Finset ι, eF f ∈ E₁' ↔ f ∈ E₁ := fun f ↦
    ⟨fun ⟨g, hg, heq⟩ ↦ (eF.injective heq) ▸ hg, fun hf ↦ ⟨f, hf, rfl⟩⟩
  have hsub_ins : ∀ {σ : Finset (Option ι)} {z : Option ι} {f : Finset ι},
      ((σ.map eOpt.toEmbedding : Finset _) : Set _) ⊆
          insert (eOpt z) (Option.some '' ((eF f : Finset κ) : Set κ)) ↔
        (σ : Set (Option ι)) ⊆ insert z (Option.some '' (f : Set ι)) := fun {σ z f} ↦ by
    rw [himg_some, ← Set.image_insert_eq, hsub_iff]
  refine ⟨harc', ⟨{
    toEquiv := eOpt
    map_mem_iff' := fun σ ↦ by
      change σ.map eOpt.toEmbedding ∈ L.cornerSplit (e u) (e v) (e w) E₁' ↔
        σ ∈ K.cornerSplit u v w E₁
      rw [mem_cornerSplit_iff, mem_cornerSplit_iff, Finset.map_nonempty, Finset.card_map]
      refine and_congr_right fun _ ↦ ?_
      rw [himg_triple u, himg_triple w, hsub_iff, hsub_iff]
      refine or_congr_right (or_congr_right (or_congr_right (or_congr ?_ (or_congr ?_ ?_))))
      · refine eF.exists_congr_right.symm.trans (exists_congr fun τ ↦ ?_)
        have hnotv : e v ∉ eF τ ↔ v ∉ τ := by simp [eF, he_symm_apply]
        have hmem : eF τ ∈ L.faces ↔ τ ∈ K.faces := e.map_mem_iff τ
        simp only [hmem, show (eF τ).card = τ.card from Finset.card_map _, hnotv, himg_some τ,
          hsub_iff]
      · refine eF.exists_congr_right.symm.trans (exists_congr fun f ↦ ?_)
        simp only [hE1_iff f, hvl_mem f, show (eF f).card = f.card from Finset.card_map _]
        exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          hsub_ins (z := none)
      · refine eF.exists_congr_right.symm.trans (exists_congr fun f ↦ ?_)
        simp only [hE1_iff f, hvl_mem f, show (eF f).card = f.card from Finset.card_map _]
        exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          hsub_ins (z := some v)
  }⟩⟩

end CornerSplitInvariance

/-! ### 4. Disjoint-cables propagation (`HasDisjointCables`) -/

section DisjointCablesPropagation

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- In a closed surface triangulation `K`, if every common neighbor of `a` and `b` forms a triangle
and `{a, b}` is a combinatorial cable with unique facial neighbors `c, d`, then any edge
`{x, y}` of `K' := edgeShrink a b hab` avoiding `⟨a, hab⟩` and `{c, d}` lifts to a combinatorial
cable `{x.1, y.1}` of `K`. -/
private lemma isCombinatorialCable_lift_of_edgeShrink [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) {a b c d : ι}
    (hab : a ≠ b) (hc : K.IsCombinatorialCable a b)
    (hcard5 : 5 ≤ Nat.card ι) (hcard5' : 5 ≤ Nat.card {y : ι // y ≠ b})
    (hfac : ∀ z : ι, K.oneSkeleton.Adj a z → K.oneSkeleton.Adj b z → ({a, b, z} : Finset ι) ∈ K)
    (huniq : ∀ z : ι, z ≠ a → z ≠ b → ({a, b, z} : Finset ι) ∈ K → z = c ∨ z = d)
    {x y : {s : ι // s ≠ b}} (hxy : (K.edgeShrink a b hab).IsCombinatorialCable x y)
    (hxq : x ≠ ⟨a, hab⟩) (hyq : y ≠ ⟨a, hab⟩)
    (hnotcd : ¬ ((x.val = c ∧ y.val = d) ∨ (x.val = d ∧ y.val = c))) :
    K.IsCombinatorialCable x.val y.val := by
  let K' := K.edgeShrink a b hab; let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  have hadj_xy := (edgeShrink_adj_ne_iff hxq hyq).mp (isCombinatorialCable_iff.mp hxy).1
  refine isCombinatorialCable_iff.mpr ⟨hadj_xy, fun hrod ↦ ?_⟩
  obtain ⟨z, hnf⟩ := inNonfacialTriangle_iff.mp
    ((hK.isCombinatorialRod_iff_inNonfacialTriangle hcard5).mp hrod)
  obtain ⟨hxy1, hyz, hxz, _, hyzA, hxzA, hnm⟩ := isNonfacialTriangle_iff_not_mem.mp hnf
  have hxy_nnf : ¬ K'.InNonfacialTriangle x y := fun h ↦
    (isCombinatorialCable_iff.mp hxy).2 ((hK.edgeShrink_of_isCombinatorialCable hab hc
      |>.isCombinatorialRod_iff_inNonfacialTriangle hcard5').mpr h)
  have hxa : x.val ≠ a := fun h ↦ hxq (Subtype.ext h)
  have hya : y.val ≠ a := fun h ↦ hyq (Subtype.ext h)
  have hnotcd_of : ∀ {x1 y1 : ι}, x1 ≠ y1 → (x1 = c ∨ x1 = d) → (y1 = c ∨ y1 = d) →
      (x1 = c ∧ y1 = d) ∨ (x1 = d ∧ y1 = c) := by
    rintro _ _ hne (rfl | rfl) (rfl | rfl) <;> first | exact (hne rfl).elim | simp
  have hcontra_ab : ({a, b, x.val} : Finset ι) ∈ K → ({a, b, y.val} : Finset ι) ∈ K → False :=
    fun hxab hyab ↦ hnotcd (hnotcd_of hxy1 (huniq x.val hxa x.property hxab)
        (huniq y.val hya y.property hyab))
  have hq0_fac : (K.oneSkeleton.Adj a x.val ∨ K.oneSkeleton.Adj b x.val) →
      (K.oneSkeleton.Adj a y.val ∨ K.oneSkeleton.Adj b y.val) → ({x, y, q₀} : Finset _) ∈ K' := by
    intro hax' hay'; by_contra hnm'
    exact hxy_nnf (inNonfacialTriangle_iff.mpr ⟨q₀, isNonfacialTriangle_iff_not_mem.mpr
      ⟨(isCombinatorialCable_iff.mp hxy).1.ne, hyq, hxq, (isCombinatorialCable_iff.mp hxy).1,
        ((edgeShrink_adj_left_iff hyq).mpr hay').symm,
        ((edgeShrink_adj_left_iff hxq).mpr hax').symm, hnm'⟩⟩)
  by_cases hza : z = a
  · subst z
    rcases (edgeShrink_triple_left_iff hxq hyq).mp
        (triple_rot312 x y q₀ ▸ hq0_fac (Or.inl hxzA.symm) (Or.inl hyzA.symm)) with ha' | hb'
    · exact hnm (triple_rot231 a x.val y.val ▸ ha')
    · exact hcontra_ab (hfac x.val hxzA.symm (adj_of_triple x.property.symm hb'))
        (hfac y.val hyzA.symm (adj_of_triple y.property.symm (triple_swap23 b x.val y.val ▸ hb')))
  · by_cases hzb : z = b
    · subst z
      rcases (edgeShrink_triple_left_iff hxq hyq).mp
          (triple_rot312 x y q₀ ▸ hq0_fac (Or.inr hxzA.symm) (Or.inr hyzA.symm)) with ha' | hb'
      · exact hcontra_ab (hfac x.val (adj_of_triple hxa.symm ha') hxzA.symm)
          (hfac y.val (adj_of_triple hya.symm (triple_swap23 a x.val y.val ▸ ha')) hyzA.symm)
      · exact hnm (triple_rot231 b x.val y.val ▸ hb')
    · let z' : {s : ι // s ≠ b} := ⟨z, hzb⟩
      have hzq : z' ≠ q₀ := fun h ↦ hza (congrArg Subtype.val h)
      exact hxy_nnf (inNonfacialTriangle_iff.mpr ⟨z', isNonfacialTriangle_iff_not_mem.mpr
        ⟨(isCombinatorialCable_iff.mp hxy).1.ne, fun h ↦ hyz (congrArg Subtype.val h),
          fun h ↦ hxz (congrArg Subtype.val h), (isCombinatorialCable_iff.mp hxy).1,
          (edgeShrink_adj_ne_iff hyq hzq).mpr hyzA, (edgeShrink_adj_ne_iff hxq hzq).mpr hxzA,
          fun hm' ↦ hnm ((edgeShrink_triple_ne_iff hxq hyq hzq).mp hm')⟩⟩)

/-- A closed surface triangulation vertex `p` whose link contains the triangle `{o, c, d}` as its
$1$-skeleton has degree `3` and link vertex set `{o, c, d}`. -/
private lemma link_vertices_eq_triple_of_adj [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {p o c d : ι} (hpo : p ≠ o) (hpc : p ≠ c)
    (hpd : p ≠ d) (hoc : o ≠ c) (hod : o ≠ d) (hcd : c ≠ d)
    (hpoc : ({p, o, c} : Finset ι) ∈ K) (hpod : ({p, o, d} : Finset ι) ∈ K)
    (hpcd : ({p, c, d} : Finset ι) ∈ K) :
    (K.vertexLink p).vertices = {o, c, d} ∧ ({t : ι | K.oneSkeleton.Adj p t}).ncard = 3 := by
  obtain ⟨hfinLp, -, -, hreachLp, hdegLp⟩ := PreAbstractSimplicialComplex.isLinkCycle_iff.mp
    (isInteriorVertex_iff.mp (hK.isInteriorVertex p))
  have hoc_Lp := oneSkeleton_vertexLink_adj_iff.mpr ⟨hoc, hpo, hpc, hpoc⟩
  have hod_Lp := oneSkeleton_vertexLink_adj_iff.mpr ⟨hod, hpo, hpd, hpod⟩
  have hcd_Lp := oneSkeleton_vertexLink_adj_iff.mpr ⟨hcd, hpc, hpd, hpcd⟩
  have hnb : ∀ {v₀ v₁ v₂ : ι}, v₁ ≠ v₂ → (K.vertexLink p).oneSkeleton.Adj v₀ v₁ →
      (K.vertexLink p).oneSkeleton.Adj v₀ v₂ →
      {t | (K.vertexLink p).oneSkeleton.Adj v₀ t} = {v₁, v₂} := fun {_ v₁ v₂} h12 h01 h02 ↦
    (Set.eq_of_subset_of_ncard_le
      (fun t (ht : t ∈ ({v₁, v₂} : Set ι)) ↦
        ht.elim (· ▸ h01) (fun h ↦ Set.mem_singleton_iff.mp h ▸ h02))
      (by rw [Set.ncard_pair h12, hdegLp _
        (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h01.symm)])
      (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfinLp _)).symm
  have hnb_o := hnb hcd hoc_Lp hod_Lp; have hnb_c := hnb hod hoc_Lp.symm hcd_Lp
  have hnb_d := hnb hoc hod_Lp.symm hcd_Lp.symm
  have hLp_verts : (K.vertexLink p).vertices = {o, c, d} := by
    ext t; constructor
    · intro ht
      have hr := hreachLp o
        (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hoc_Lp.symm) t ht
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      exact hr.rec (Or.inl rfl) fun {r s} _ hrs ihr ↦ by
        rcases ihr with rfl | rfl | rfl
        · exact (show s ∈ ({c, d} : Set ι) from hnb_o ▸ hrs).elim
            (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
        · exact (show s ∈ ({o, d} : Set ι) from hnb_c ▸ hrs).elim
            Or.inl (fun h ↦ Or.inr (Or.inr h))
        · exact (show s ∈ ({o, c} : Set ι) from hnb_d ▸ hrs).elim
            Or.inl (fun h ↦ Or.inr (Or.inl (Set.mem_singleton_iff.mp h)))
    · rintro (rfl | rfl | rfl)
      · exact PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hoc_Lp.symm
      · exact PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hoc_Lp
      · exact PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hod_Lp
  refine ⟨hLp_verts, ?_⟩
  have hset : {t : ι | K.oneSkeleton.Adj p t} = ({o, c, d} : Finset ι) := by
    rw [← show (K.vertexLink p).vertices = {t : ι | K.oneSkeleton.Adj p t} from
      Set.ext fun _ ↦ mem_vertices_vertexLink_iff, hLp_verts]; ext t; simp
  rw [hset, Set.ncard_coe_finset, card_triple hoc hod hcd]

/-- If shrinking a combinatorial cable `{a, b}` of a closed surface triangulation `K` produces a
complex with vertex-disjoint combinatorial cables, then `K` itself has vertex-disjoint
combinatorial cables. -/
theorem IsClosedSurfaceTriangulation.hasDisjointCables_of_edgeShrink
    (hK : K.IsClosedSurfaceTriangulation) {a b : ι} (hab : a ≠ b)
    (hc : K.IsCombinatorialCable a b)
    (hdisj : (K.edgeShrink a b hab).HasDisjointCables) : K.HasDisjointCables := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  let K' := K.edgeShrink a b hab; let q₀ : {y : ι // y ≠ b} := ⟨a, hab⟩
  have hK' : K'.IsClosedSurfaceTriangulation := hK.edgeShrink_of_isCombinatorialCable hab hc
  have hcard5 : 5 ≤ Nat.card ι := by
    have := hK'.four_le_natCard; have := natCard_ne_add_one b; omega
  obtain ⟨hadj, hnrod⟩ := isCombinatorialCable_iff.mp hc
  have hfac : ∀ z : ι, K.oneSkeleton.Adj a z → K.oneSkeleton.Adj b z →
      ({a, b, z} : Finset ι) ∈ K := fun z haz hbz ↦ by
    by_contra hnm
    exact hnrod (isCombinatorialRod_iff.mpr ⟨hadj, Or.inl (inNonfacialTriangle_iff.mpr
      ⟨z, isNonfacialTriangle_iff_not_mem.mpr ⟨hab, hbz.ne, haz.ne, hadj, hbz, haz, hnm⟩⟩)⟩)
  rcases hK.isSurfaceTriangulation.exists_facial_neighbors hadj with ⟨hbe, _⟩ |
    ⟨_, c, d, hcd, hca, hcb, hda, hdb, hmc, hmd, huniq⟩
  · exact (hK.not_isBoundaryEdge a b hbe).elim
  have hcard5' : 5 ≤ Nat.card {y : ι // y ≠ b} := by
    by_contra hlt
    have h4 : Nat.card {y : ι // y ≠ b} = 4 := by have := hK'.four_le_natCard; omega
    obtain ⟨u₁, v₁, _, _, hc₁, _⟩ := hasDisjointCables_iff.mp hdisj
    exact (isCombinatorialCable_iff.mp hc₁).2 (isCombinatorialRod_iff.mpr
      ⟨(isCombinatorialCable_iff.mp hc₁).1, Or.inr (Or.inr (Or.inr ⟨hK', h4.le⟩))⟩)
  have hdeg3_case : ∀ {p o : ι} (hpo : p ≠ o)
      (hpo_eq : (p = b ∧ o = a) ∨ (p = a ∧ o = b)), ({p, c, d} : Finset ι) ∈ K →
      ∀ {z : {s : ι // s ≠ b}}, K'.IsCombinatorialCable q₀ z →
        z.val ≠ c → z.val ≠ d → K.HasDisjointCables := by
    intro p o hpo hpo_eq hpcd z hq0z hzc hzd
    have hzq : z ≠ q₀ := (isCombinatorialCable_iff.mp hq0z).1.ne.symm
    have hza : z.val ≠ a := fun h ↦ hzq (Subtype.ext h)
    have hpc : p ≠ c := hpo_eq.elim (fun h ↦ h.1 ▸ hcb.symm) (fun h ↦ h.1 ▸ hca.symm)
    have hpd : p ≠ d := hpo_eq.elim (fun h ↦ h.1 ▸ hdb.symm) (fun h ↦ h.1 ▸ hda.symm)
    have hoc : o ≠ c := hpo_eq.elim (fun h ↦ h.2 ▸ hca.symm) (fun h ↦ h.2 ▸ hcb.symm)
    have hod : o ≠ d := hpo_eq.elim (fun h ↦ h.2 ▸ hda.symm) (fun h ↦ h.2 ▸ hdb.symm)
    have hzp : z.val ≠ p := hpo_eq.elim (fun h ↦ h.1 ▸ z.property) (fun h ↦ h.1 ▸ hza)
    have hzo : z.val ≠ o := hpo_eq.elim (fun h ↦ h.2 ▸ hza) (fun h ↦ h.2 ▸ z.property)
    obtain ⟨hLp_verts, hdeg_p⟩ := link_vertices_eq_triple_of_adj hK hpo hpc hpd hoc hod hcd
      (hpo_eq.elim (fun h ↦ h.1 ▸ h.2 ▸ (triple_swap12 a b c ▸ hmc)) (fun h ↦ h.1 ▸ h.2 ▸ hmc))
      (hpo_eq.elim (fun h ↦ h.1 ▸ h.2 ▸ (triple_swap12 a b d ▸ hmd)) (fun h ↦ h.1 ▸ h.2 ▸ hmd))
      hpcd
    have hnpz : ¬ K.oneSkeleton.Adj p z.val := fun hpz ↦ by
      rcases (show z.val ∈ ({o, c, d} : Set ι) from hLp_verts ▸ mem_vertices_vertexLink_iff.mpr hpz)
        with h | h | h <;> first | exact hzo h | exact hzc h | exact hzd h
    have hoz : K.oneSkeleton.Adj o z.val :=
      ((edgeShrink_adj_left_iff hzq).mp (isCombinatorialCable_iff.mp hq0z).1).elim
        (fun haz ↦ hpo_eq.elim (fun h ↦ h.2 ▸ haz) (fun h ↦ (hnpz (h.1 ▸ haz)).elim))
        (fun hbz ↦ hpo_eq.elim (fun h ↦ (hnpz (h.1 ▸ hbz)).elim) (fun h ↦ h.2 ▸ hbz))
    have hc_oz : K.IsCombinatorialCable o z.val := by
      refine isCombinatorialCable_iff.mpr ⟨hoz, fun hrod ↦ ?_⟩
      obtain ⟨t, hnf⟩ := inNonfacialTriangle_iff.mp
        ((hK.isCombinatorialRod_iff_inNonfacialTriangle hcard5).mp hrod)
      obtain ⟨_, hzt, hot, _, hztA, hotA, hnm⟩ := isNonfacialTriangle_iff_not_mem.mp hnf
      have htp : t ≠ p := fun h ↦ hnpz (h ▸ hztA.symm)
      have htb : t ≠ b := hpo_eq.elim (fun h ↦ h.1 ▸ htp) (fun h ↦ h.2 ▸ hot.symm)
      have hta : t ≠ a := hpo_eq.elim (fun h ↦ h.2 ▸ hot.symm) (fun h ↦ h.1 ▸ htp)
      let t' : {s : ι // s ≠ b} := ⟨t, htb⟩
      have htq : t' ≠ q₀ := fun h ↦ hta (congrArg Subtype.val h)
      have hfac' : ({q₀, z, t'} : Finset _) ∈ K' := by
        by_contra hnm'
        exact (isCombinatorialCable_iff.mp hq0z).2
          ((hK'.isCombinatorialRod_iff_inNonfacialTriangle hcard5').mpr
            (inNonfacialTriangle_iff.mpr ⟨t', isNonfacialTriangle_iff_not_mem.mpr
              ⟨hzq.symm, fun h ↦ hzt (congrArg Subtype.val h), htq.symm,
                (isCombinatorialCable_iff.mp hq0z).1, (edgeShrink_adj_ne_iff hzq htq).mpr hztA,
                (edgeShrink_adj_left_iff htq).mpr
                  (hpo_eq.elim (fun h ↦ Or.inl (h.2 ▸ hotA)) (fun h ↦ Or.inr (h.2 ▸ hotA))),
                hnm'⟩⟩))
      rcases (edgeShrink_triple_left_iff hzq htq).mp hfac' with ha' | hb' <;>
        rcases hpo_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact hnm ‹_› | exact hnpz (adj_of_triple hzp.symm ‹_›)
    exact hasDisjointCables_iff.mpr ⟨p, c, o, z.val,
      hK.isCombinatorialCable_of_degree_three hcard5 hdeg_p (adj_of_triple hpc hpcd),
      hc_oz, hpo, hzp.symm, hoc.symm, hzc.symm⟩
  have hmain : ∀ {x y r s : {t : ι // t ≠ b}},
      K'.IsCombinatorialCable x y → K'.IsCombinatorialCable r s →
      x ≠ q₀ → y ≠ q₀ → x ≠ r → x ≠ s → y ≠ r → y ≠ s → K.HasDisjointCables := by
    intro x y r s hxy hrs hxq hyq hxr hxs hyr hys
    by_cases hcd_xy : (x.val = c ∧ y.val = d) ∨ (x.val = d ∧ y.val = c)
    · have hne_cd : ∀ {t : {s : ι // s ≠ b}}, x ≠ t → y ≠ t → t.val ≠ c ∧ t.val ≠ d :=
        fun hxt hyt ↦ ⟨fun h ↦ hcd_xy.elim (fun h1 ↦ hxt (Subtype.ext (h1.1.trans h.symm)))
            (fun h1 ↦ hyt (Subtype.ext (h1.2.trans h.symm))),
          fun h ↦ hcd_xy.elim (fun h1 ↦ hyt (Subtype.ext (h1.2.trans h.symm)))
            (fun h1 ↦ hxt (Subtype.ext (h1.1.trans h.symm)))⟩
      obtain ⟨hrc, hrd⟩ := hne_cd hxr hyr; obtain ⟨hsc, hsd⟩ := hne_cd hxs hys
      have hfac_cd : ({a, c, d} : Finset ι) ∈ K ∨ ({b, c, d} : Finset ι) ∈ K := by
        have hax : K.oneSkeleton.Adj a x.val := hcd_xy.elim
          (fun h ↦ h.1 ▸ adj_of_triple hca.symm (triple_swap23 a b c ▸ hmc))
          (fun h ↦ h.1 ▸ adj_of_triple hda.symm (triple_swap23 a b d ▸ hmd))
        have hay : K.oneSkeleton.Adj a y.val := hcd_xy.elim
          (fun h ↦ h.2 ▸ adj_of_triple hda.symm (triple_swap23 a b d ▸ hmd))
          (fun h ↦ h.2 ▸ adj_of_triple hca.symm (triple_swap23 a b c ▸ hmc))
        have hfac' : ({x, y, q₀} : Finset _) ∈ K' := by
          by_contra hnm'
          exact (isCombinatorialCable_iff.mp hxy).2
            ((hK'.isCombinatorialRod_iff_inNonfacialTriangle hcard5').mpr
              (inNonfacialTriangle_iff.mpr ⟨q₀, isNonfacialTriangle_iff_not_mem.mpr
                ⟨(isCombinatorialCable_iff.mp hxy).1.ne, hyq, hxq,
                  (isCombinatorialCable_iff.mp hxy).1,
                  ((edgeShrink_adj_left_iff hyq).mpr (Or.inl hay)).symm,
                  ((edgeShrink_adj_left_iff hxq).mpr (Or.inl hax)).symm, hnm'⟩⟩))
        have hswap : ∀ {v₀ : ι}, ({v₀, x.val, y.val} : Finset ι) ∈ K →
            ({v₀, c, d} : Finset ι) ∈ K :=
          fun hv ↦ hcd_xy.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hv)
            (fun ⟨hx, hy⟩ ↦ triple_swap23 _ d c ▸ (hx ▸ hy ▸ hv))
        exact ((edgeShrink_triple_left_iff hxq hyq).mp (triple_rot312 x y q₀ ▸ hfac')).imp
          hswap hswap
      have hdeg3 : ∀ {z : {t : ι // t ≠ b}}, K'.IsCombinatorialCable q₀ z → z.val ≠ c → z.val ≠ d →
          K.HasDisjointCables := fun hq0z hzc hzd ↦ hfac_cd.elim
        (fun hacd ↦ hdeg3_case hab (Or.inr ⟨rfl, rfl⟩) hacd hq0z hzc hzd)
        (fun hbcd ↦ hdeg3_case hab.symm (Or.inl ⟨rfl, rfl⟩) hbcd hq0z hzc hzd)
      by_cases hrq : r = q₀
      · subst r; exact hdeg3 hrs hsc hsd
      · by_cases hsq : s = q₀
        · subst s; exact hdeg3 (isCombinatorialCable_comm.mp hrs) hrc hrd
        · exact hasDisjointCables_iff.mpr ⟨a, b, r.val, s.val, hc,
            isCombinatorialCable_lift_of_edgeShrink hK hab hc hcard5 hcard5' hfac huniq hrs hrq hsq
              (fun h ↦ h.elim (fun h1 ↦ hrc h1.1) (fun h1 ↦ hrd h1.1)),
            fun h ↦ hrq (Subtype.ext h.symm), fun h ↦ hsq (Subtype.ext h.symm),
            r.property.symm, s.property.symm⟩
    · exact hasDisjointCables_iff.mpr ⟨a, b, x.val, y.val, hc,
        isCombinatorialCable_lift_of_edgeShrink hK hab hc hcard5 hcard5' hfac huniq
          hxy hxq hyq hcd_xy,
        fun h ↦ hxq (Subtype.ext h.symm), fun h ↦ hyq
            (Subtype.ext h.symm), x.property.symm, y.property.symm⟩
  obtain ⟨x₁, y₁, x₂, y₂, hc₁, hc₂, h12, h13, h22, h23⟩ := hasDisjointCables_iff.mp hdisj
  by_cases hx1 : x₁ = q₀
  · exact hmain hc₂ hc₁ (hx1 ▸ h12.symm) (hx1 ▸ h13.symm) h12.symm h22.symm h13.symm h23.symm
  · by_cases hy1 : y₁ = q₀
    · exact hmain hc₂ hc₁ (hy1 ▸ h22.symm) (hy1 ▸ h23.symm) h12.symm h22.symm h13.symm h23.symm
    · exact hmain hc₁ hc₂ hx1 hy1 h12 h13 h22 h23

/-- Corner splitting preserves `HasDisjointCables` on closed surface triangulations. -/
theorem IsClosedSurfaceTriangulation.hasDisjointCables_cornerSplit
    (hK : K.IsClosedSurfaceTriangulation) (hdisj : K.HasDisjointCables)
    {u v w : ι} {E₁ : Set (Finset ι)} (harc : IsLinkArc (K.vertexLink v) u w E₁) :
    (K.cornerSplit u v w E₁).HasDisjointCables := by
  have hK' := hK.isClosedSurfaceTriangulation_cornerSplit harc
  have hcab : (K.cornerSplit u v w E₁).IsCombinatorialCable (some v) none :=
    isCombinatorialCable_comm.mp (hK.isCombinatorialCable_cornerSplit harc)
  have heq := edgeShrinkCornerSplitEquiv hK.isSurfaceTriangulation.isPure_two harc.isCorner E₁
  exact hK'.hasDisjointCables_of_edgeShrink (Option.some_ne_none v) hcab
    ((hasDisjointCables_iff_of_simplicialEquiv heq).mp hdisj)

end DisjointCablesPropagation

end AbstractSimplicialComplex
