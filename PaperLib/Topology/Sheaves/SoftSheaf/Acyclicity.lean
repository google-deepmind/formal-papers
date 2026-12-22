module

public import PaperLib.Topology.Sheaves.SoftSheaf.Basic

import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Topology.ShrinkingLemma
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.Topology.Sheaves.Godement.Basic
import TauCeti.Topology.Sheaves.Godement.Total

/-!
# Global-Section Exactness and Cohomological Acyclicity of Soft Sheaves

This module establishes global-section exactness, quotient permanence, and positive-degree sheaf
cohomology vanishing for soft abelian sheaves on paracompact Hausdorff spaces, together with a
negative non-softness witness on `ℝ`.

On a paracompact Hausdorff space `X`, short exact sequences `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of abelian
sheaves with `F₁` soft remain short exact on global sections
(`TopCat.Sheaf.IsSoft.surjective_app_top_of_shortExact`,
`TopCat.Sheaf.IsSoft.shortExact_map_sections_top`), proved via Zorn's lemma on partial germ lifts
over locally finite closed shrinkings. Pullback exactness along closed embeddings then shows that
quotients of soft sheaves by soft subsheaves are soft
(`TopCat.Sheaf.IsSoft.of_shortExact_of_isSoft₁₂`), and dimension-shifting along the flasque
Godement sheaf `godement AddCommGrpCat X` proves `Hⁿ⁺¹(X, F) = 0` for all soft sheaves
(`TauCeti.Topology.subsingleton_H_succ_of_isSoft`). Finally, the locally constant sheaf `ℤ_ℝ` on `ℝ`
provides a `[Nontrivial]` witness of non-softness
(`TopCat.not_isNhdsSoft_locallyConstant_real_int`, `TopCat.not_isSoft_locallyConstant_real_int`).

## Main declarations

- `TopCat.Sheaf.IsSoft.surjective_app_top_of_shortExact`,
  `TopCat.Sheaf.IsSoft.epi_app_top_of_shortExact`,
  `TopCat.Sheaf.IsSoft.shortExact_map_sections_top`,
  `TopCat.Sheaf.IsSoft.of_shortExact_of_isSoft₁₂`: global-section exactness and quotient softness
  for short exact sequences on paracompact Hausdorff spaces.
- `TauCeti.Topology.subsingleton_H_succ_of_isSoft`: vanishing of positive-degree sheaf cohomology
  `Hⁿ⁺¹(X, F) = 0` for soft abelian sheaves on paracompact Hausdorff spaces.
- `TopCat.not_isNhdsSoft_locallyConstant_real_int`, `TopCat.not_isSoft_locallyConstant_real_int`:
  negative `[Nontrivial]` witnesses showing that the locally constant sheaf `ℤ_ℝ` on `ℝ` is neither
  neighborhood-soft nor soft.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

universe u

/-! ### Global-section exactness and quotient permanence of soft sheaves -/

namespace TopCat.Sheaf

section Exactness

private theorem hom_naturality_apply {X : TopCat.{u}} {F G : X.Sheaf AddCommGrpCat.{u}}
    (φ : F ⟶ G) {U V : Opens X} (i : V ⟶ U) (s : F.presheaf.obj (op U)) :
    φ.hom.app (op V) (F.presheaf.map i.op s) =
      G.presheaf.map i.op (φ.hom.app (op U) s) :=
  ConcreteCategory.congr_hom (φ.hom.naturality i.op) s

private theorem presheaf_map_comp_apply {X : TopCat.{u}} (F : X.Presheaf AddCommGrpCat.{u})
    {U V W : Opens X} (i : W ⟶ V) (j : V ⟶ U) (s : F.obj (op U)) :
    F.map i.op (F.map j.op s) = F.map (i ≫ j).op s := by
  rw [op_comp, F.map_comp, ConcreteCategory.comp_apply]

private theorem presheaf_map_le_comp_apply {X : TopCat.{u}} (F : X.Presheaf AddCommGrpCat.{u})
    {U V W : Opens X} (h₁ : W ≤ V) (h₂ : V ≤ U) (s : F.obj (op U)) :
    F.map (homOfLE h₁).op (F.map (homOfLE h₂).op s) = F.map (homOfLE (h₁.trans h₂)).op s :=
  presheaf_map_comp_apply F (homOfLE h₁) (homOfLE h₂) s

private structure PartialGermLift {X : TopCat.{u}} {α : Type u} (v : α → Set X)
    (T : ShortComplex (X.Sheaf AddCommGrpCat.{u})) (s : T.X₃.presheaf.obj (op ⊤)) where
  carrier : Set α
  germs : ∀ (x : X), x ∈ (⋃ a ∈ carrier, closure (v a)) → T.X₂.presheaf.stalk x
  locally_lifts : ∀ (x : X), x ∈ (⋃ a ∈ carrier, closure (v a)) →
    ∃ (O : Opens X) (_ : x ∈ O) (t : T.X₂.presheaf.obj (op O)),
      T.g.hom.app (op O) t = T.X₃.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op s ∧
      ∀ (y : X) (hyC : y ∈ ⋃ a ∈ carrier, closure (v a)) (hyO : y ∈ O),
        germs y hyC = T.X₂.presheaf.germ O y hyO t

namespace PartialGermLift

variable {X : TopCat.{u}} {α : Type u} {v : α → Set X}
  {T : ShortComplex (X.Sheaf AddCommGrpCat.{u})} {s : T.X₃.presheaf.obj (op ⊤)}

private instance instPartialOrder : PartialOrder (PartialGermLift v T s) where
  le p q := ∃ hsub : p.carrier ⊆ q.carrier,
    ∀ (x : X) (hx : x ∈ ⋃ a ∈ p.carrier, closure (v a)),
      p.germs x hx = q.germs x (Set.biUnion_mono hsub (fun _ _ ↦ Set.Subset.rfl) hx)
  le_refl _ := ⟨Set.Subset.rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun x hx ↦ (hpq.2 x hx).trans (hqr.2 x _)⟩
  le_antisymm p q hpq hqp := by
    cases p with | mk cp _ _ =>
    cases q with | mk cq _ _ =>
    have hc : cp = cq := Set.Subset.antisymm hpq.1 hqp.1
    subst hc
    congr 1
    funext x hx
    exact hpq.2 x hx

end PartialGermLift

private lemma exists_chain_finset_ub {P : Type*} [Preorder P] {c : Set P}
    (hc : IsChain (· ≤ ·) c) (hcne : c.Nonempty) {ι : Type*} (S : Finset ι)
    (f : ∀ a ∈ S, P) (hf : ∀ a (ha : a ∈ S), f a ha ∈ c) :
    ∃ p₀ ∈ c, ∀ a (ha : a ∈ S), f a ha ≤ p₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨hcne.some, hcne.some_mem, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | insert b S _ ih =>
    obtain ⟨p₁, hp₁c, hp₁⟩ := ih (fun a ha ↦ f a (Finset.mem_insert_of_mem ha))
      (fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))
    have hfb : f b (Finset.mem_insert_self b S) ∈ c := hf b (Finset.mem_insert_self b S)
    rcases hc.total hp₁c hfb with hle | hle
    · refine ⟨f b (Finset.mem_insert_self b S), hfb, fun a ha ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haS
      · exact le_rfl
      · exact (hp₁ a haS).trans hle
    · refine ⟨p₁, hp₁c, fun a ha ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haS
      · exact hle
      · exact hp₁ a haS

/-- On a paracompact Hausdorff space `X`, if `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is a short exact sequence of
abelian sheaves with `F₁` soft, then the global-section map `F₂(⊤) ⟶ F₃(⊤)` is surjective. -/
theorem IsSoft.surjective_app_top_of_shortExact
    {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    {T : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hT : T.ShortExact) [T.X₁.IsSoft] :
    Function.Surjective (T.g.hom.app (op ⊤)) := by
  have hX₁_nhds : T.X₁.IsNhdsSoft := IsSoft.isNhdsSoft T.X₁
  intro s
  have hepi := hT.epi_g
  have hls : CategoryTheory.Sheaf.IsLocallySurjective T.g :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ T.g).mpr hepi
  have hpt : ∀ x : X, ∃ (W : Opens X), x ∈ W ∧ ∃ t : T.X₂.presheaf.obj (op W),
      T.g.hom.app (op W) t = T.X₃.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s := by
    intro x
    obtain ⟨W, _, ⟨t, ht⟩, hxW⟩ :=
      CategoryTheory.Presheaf.imageSieve_mem (Opens.grothendieckTopology X) T.g.hom s x True.intro
    exact ⟨W, hxW, t, ht⟩
  choose W₀ hxW₀ t₀ ht₀ using hpt
  obtain ⟨u, hu_open, hu_cov, hu_lf, huW⟩ :=
    precise_refinement (fun x : X ↦ (W₀ x : Set X)) (fun x ↦ (W₀ x).isOpen)
      (Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨x, hxW₀ x⟩)
  let U : X → Opens X := fun a ↦ ⟨u a, hu_open a⟩
  have hUW : ∀ a : X, U a ≤ W₀ a := huW
  let u_lift : ∀ a : X, T.X₂.presheaf.obj (op (U a)) :=
    fun a ↦ T.X₂.presheaf.map (homOfLE (hUW a)).op (t₀ a)
  have hu_lift : ∀ a : X,
      T.g.hom.app (op (U a)) (u_lift a) =
        T.X₃.presheaf.map (homOfLE (le_top : U a ≤ ⊤)).op s := by
    intro a
    dsimp only [u_lift]
    rw [hom_naturality_apply T.g (homOfLE (hUW a)) (t₀ a), ht₀ a,
      presheaf_map_le_comp_apply]
  obtain ⟨v, hv_cov, hv_open, hv_cl⟩ :=
    exists_iUnion_eq_closure_subset hu_open (fun x ↦ hu_lf.point_finite x) hu_cov
  have hv_sub_u : ∀ a : X, v a ⊆ u a := fun a ↦ subset_closure.trans (hv_cl a)
  have hv_cl_lf : LocallyFinite (fun a : X ↦ closure (v a)) :=
    (hu_lf.subset hv_sub_u).closure
  have hclosed_biUnion : ∀ I : Set X, IsClosed (⋃ a ∈ I, closure (v a)) := by
    intro I
    rw [Set.biUnion_eq_iUnion]
    exact (hv_cl_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun _ ↦ isClosed_closure
  have hchain : ∀ c : Set (PartialGermLift v T s),
      IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    by_cases hcne : c.Nonempty
    · let C : Set X := ⋃ p ∈ c, p.carrier
      have hmem_p : ∀ (x : X), x ∈ (⋃ a ∈ C, closure (v a)) →
          ∃ p, p ∈ c ∧ x ∈ ⋃ a ∈ p.carrier, closure (v a) := by
        intro x hx
        obtain ⟨a, haC, hxa⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨p, hpc, hap⟩ := Set.mem_iUnion₂.mp haC
        exact ⟨p, hpc, Set.mem_iUnion₂.mpr ⟨a, hap, hxa⟩⟩
      let g_ub : ∀ (x : X), x ∈ (⋃ a ∈ C, closure (v a)) → T.X₂.presheaf.stalk x :=
        fun x hx ↦ (hmem_p x hx).choose.germs x (hmem_p x hx).choose_spec.2
      have hg_ub_eq : ∀ (p : PartialGermLift v T s) (_ : p ∈ c)
          (x : X) (hxp : x ∈ ⋃ a ∈ p.carrier, closure (v a))
          (hxC : x ∈ ⋃ a ∈ C, closure (v a)),
          g_ub x hxC = p.germs x hxp := by
        intro p hpc x hxp hxC
        let q := (hmem_p x hxC).choose
        have hqc : q ∈ c := (hmem_p x hxC).choose_spec.1
        have hxq : x ∈ ⋃ a ∈ q.carrier, closure (v a) := (hmem_p x hxC).choose_spec.2
        rcases hc.total hpc hqc with ⟨_, hpq⟩ | ⟨_, hqp⟩
        · exact (hpq x hxp).symm
        · exact hqp x hxq
      refine ⟨{
        carrier := C
        germs := g_ub
        locally_lifts := fun x hxC ↦ by
          obtain ⟨N₀, hN₀_nhds, hfin⟩ := hv_cl_lf x
          obtain ⟨N₁, hN₁N₀, hN₁_open, hxN₁⟩ := mem_nhds_iff.mp hN₀_nhds
          classical
          let S_hit : Finset X := hfin.toFinset.filter fun a ↦ a ∈ C
          have hchoose : ∀ a, a ∈ S_hit → ∃ p, p ∈ c ∧ a ∈ p.carrier := by
            intro a ha
            obtain ⟨p, hpc, hap⟩ := Set.mem_iUnion₂.mp (Finset.mem_filter.mp ha).2
            exact ⟨p, hpc, hap⟩
          choose p_of hp_of_c ha_p_of using hchoose
          obtain ⟨p₀, hp₀c, hp₀_le⟩ := exists_chain_finset_ub hc hcne S_hit p_of hp_of_c
          have hN₁_eq : ∀ y ∈ N₁, y ∈ (⋃ a ∈ C, closure (v a)) →
              y ∈ ⋃ a ∈ p₀.carrier, closure (v a) := by
            intro y hyN₁ hyC
            obtain ⟨a, haC, hya⟩ := Set.mem_iUnion₂.mp hyC
            have ha_fin : a ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨y, hya, hN₁N₀ hyN₁⟩
            have haS : a ∈ S_hit := Finset.mem_filter.mpr ⟨ha_fin, haC⟩
            exact Set.mem_iUnion₂.mpr ⟨a, (hp₀_le a haS).1 (ha_p_of a haS), hya⟩
          obtain ⟨O₀, hxO₀, t_loc, ht_loc_g, ht_loc_germ⟩ :=
            p₀.locally_lifts x (hN₁_eq x hxN₁ hxC)
          let O' : Opens X := ⟨(O₀ : Set X) ∩ N₁, O₀.isOpen.inter hN₁_open⟩
          have hO'O₀ : O' ≤ O₀ := Set.inter_subset_left
          refine ⟨O', ⟨hxO₀, hxN₁⟩, T.X₂.presheaf.map (homOfLE hO'O₀).op t_loc, ?_, ?_⟩
          · rw [hom_naturality_apply T.g (homOfLE hO'O₀) t_loc, ht_loc_g,
              presheaf_map_le_comp_apply]
          · intro y hyC hyO'
            rw [T.X₂.presheaf.germ_res_apply (homOfLE hO'O₀) y hyO' t_loc,
              ← ht_loc_germ y (hN₁_eq y hyO'.2 hyC) hyO'.1]
            exact hg_ub_eq p₀ hp₀c y (hN₁_eq y hyO'.2 hyC) hyC
      }, fun p hpc ↦ by
        have hsub : p.carrier ⊆ C := fun a ha ↦ Set.mem_iUnion₂.mpr ⟨p, hpc, ha⟩
        exact ⟨hsub, fun x hxp ↦
          (hg_ub_eq p hpc x hxp (Set.biUnion_mono hsub (fun _ _ ↦ Set.Subset.rfl) hxp)).symm⟩⟩
    · refine ⟨{
        carrier := ∅
        germs := fun _ hx ↦ False.elim (by simp at hx)
        locally_lifts := fun _ hx ↦ False.elim (by simp at hx)
      }, fun p hp ↦ False.elim (hcne ⟨p, hp⟩)⟩
  obtain ⟨m, hm⟩ := zorn_le hchain
  have hmcov : m.carrier = Set.univ := by
    by_contra hne
    have hex : ∃ b : X, b ∉ m.carrier := by
      by_contra hall; push Not at hall; exact hne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨b, hb⟩ := hex
    let C_m : Closeds X := ⟨⋃ a ∈ m.carrier, closure (v a), hclosed_biUnion m.carrier⟩
    let F_b : Closeds X := ⟨closure (v b), isClosed_closure⟩
    obtain ⟨W_raw, hCW_raw, v_raw, hv_raw_germ⟩ :=
      exists_open_extension_of_locally_represented T.X₂ C_m m.germs
        (fun x hxC ↦ by
          obtain ⟨O, hxO, t, _, ht⟩ := m.locally_lifts x hxC
          exact ⟨O, hxO, t, ht⟩)
    let diff_W := T.g.hom.app (op W_raw) v_raw -
      T.X₃.presheaf.map (homOfLE (le_top : W_raw ≤ ⊤)).op s
    let W : Opens X :=
      ⟨(W_raw : Set X) \ T.X₃.presheaf.sectionSupport diff_W,
        T.X₃.presheaf.isOpen_diff_sectionSupport diff_W⟩
    have hWW_raw : W ≤ W_raw := Set.sdiff_subset
    have hCW : (C_m : Set X) ⊆ (W : Set X) := by
      intro x hxC
      have hxW_raw : x ∈ W_raw := hCW_raw hxC
      refine ⟨hxW_raw, fun hxsupp ↦ ?_⟩
      apply (T.X₃.presheaf.mem_sectionSupport_iff_of_mem hxW_raw).mp hxsupp
      dsimp only [diff_W]
      rw [map_sub, ← TopCat.Presheaf.stalkFunctor_map_germ_apply W_raw x hxW_raw T.g.hom v_raw,
        hv_raw_germ x hxC]
      obtain ⟨O, hxO, t, ht_g, ht_germ⟩ := m.locally_lifts x hxC
      rw [ht_germ x hxC hxO, TopCat.Presheaf.stalkFunctor_map_germ_apply O x hxO T.g.hom t, ht_g,
        T.X₃.presheaf.germ_res_apply, T.X₃.presheaf.germ_res_apply, sub_self]
    let v_W : T.X₂.presheaf.obj (op W) := T.X₂.presheaf.map (homOfLE hWW_raw).op v_raw
    have hv_W_lift : T.g.hom.app (op W) v_W =
        T.X₃.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s := by
      rw [← sub_eq_zero]
      have hsub_eq : T.g.hom.app (op W) v_W -
          T.X₃.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
          T.X₃.presheaf.map (homOfLE hWW_raw).op diff_W := by
        dsimp only [v_W, diff_W]
        rw [map_sub, hom_naturality_apply T.g (homOfLE hWW_raw) v_raw,
          presheaf_map_le_comp_apply]
      rw [hsub_eq, ← TopCat.Presheaf.sectionSupport_eq_empty_iff T.X₃,
        T.X₃.presheaf.sectionSupport_map (homOfLE hWW_raw) diff_W]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hxW hxs ↦ hxW.2 hxs
    let WUb : Opens X := W ⊓ U b
    have hCF_sub : ((C_m ⊓ F_b : Closeds X) : Set X) ⊆ (WUb : Set X) :=
      fun x hx ↦ ⟨hCW hx.1, hv_cl b hx.2⟩
    let diff_b : T.X₂.presheaf.obj (op WUb) :=
      T.X₂.presheaf.map (homOfLE inf_le_left).op v_W -
        T.X₂.presheaf.map (homOfLE inf_le_right).op (u_lift b)
    have hdiff_b_ker : T.g.hom.app (op WUb) diff_b = 0 := by
      dsimp only [diff_b]
      rw [map_sub,
        hom_naturality_apply T.g (homOfLE (inf_le_left : WUb ≤ W)) v_W,
        hom_naturality_apply T.g (homOfLE (inf_le_right : WUb ≤ U b)) (u_lift b),
        hv_W_lift, hu_lift b,
        presheaf_map_le_comp_apply, presheaf_map_le_comp_apply, sub_self]
    obtain ⟨w₁, hw₁⟩ :=
      TopCat.Sheaf.sections_exact_of_left_exact hT.exact hT.mono_f diff_b hdiff_b_ker
    obtain ⟨N, hCF_N, hN_WUb, w_glob, hw_glob⟩ :=
      hX₁_nhds.exists_nhds_eq (C_m ⊓ F_b) WUb hCF_sub w₁
    let w_glob' : T.X₁.presheaf.obj (op ⊤) := w_glob
    let u'_b : T.X₂.presheaf.obj (op (U b)) :=
      u_lift b + T.f.hom.app (op (U b)) (T.X₁.presheaf.map (homOfLE (le_top : U b ≤ ⊤)).op w_glob')
    have hu'_b_lift : T.g.hom.app (op (U b)) u'_b =
        T.X₃.presheaf.map (homOfLE (le_top : U b ≤ ⊤)).op s := by
      dsimp only [u'_b]
      rw [map_add, hu_lift b]
      have hzero : T.f.hom.app (op (U b)) ≫ T.g.hom.app (op (U b)) = 0 := by
        rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, T.zero]
        rfl
      change _ + (T.f.hom.app (op (U b)) ≫ T.g.hom.app (op (U b))) _ = _
      rw [hzero, AddCommGrpCat.zero_apply, add_zero]
    have hagree_N : T.X₂.presheaf.map (homOfLE (hN_WUb.trans inf_le_left)).op v_W =
        T.X₂.presheaf.map (homOfLE (hN_WUb.trans inf_le_right)).op u'_b := by
      have hw_res : T.X₁.presheaf.map (homOfLE (hN_WUb.trans inf_le_right)).op
          (T.X₁.presheaf.map (homOfLE (le_top : U b ≤ ⊤)).op w_glob') =
          T.X₁.presheaf.map (homOfLE hN_WUb).op w₁ := by
        rw [presheaf_map_le_comp_apply]
        exact hw_glob
      have hu'_eq : T.X₂.presheaf.map (homOfLE (hN_WUb.trans inf_le_right)).op u'_b =
          T.X₂.presheaf.map (homOfLE (hN_WUb.trans inf_le_right)).op (u_lift b) +
            T.f.hom.app (op N)
              (T.X₁.presheaf.map (homOfLE (hN_WUb.trans inf_le_right)).op
                (T.X₁.presheaf.map (homOfLE (le_top : U b ≤ ⊤)).op w_glob')) := by
        dsimp only [u'_b]
        rw [map_add, hom_naturality_apply T.f (homOfLE (hN_WUb.trans inf_le_right))]
      rw [hu'_eq, hw_res, hom_naturality_apply T.f (homOfLE hN_WUb) w₁, hw₁]
      have hdiff_res : T.X₂.presheaf.map (homOfLE hN_WUb).op diff_b =
          T.X₂.presheaf.map (homOfLE (hN_WUb.trans inf_le_left)).op v_W -
            T.X₂.presheaf.map (homOfLE (hN_WUb.trans inf_le_right)).op (u_lift b) := by
        have hdb : diff_b = T.X₂.presheaf.map (homOfLE inf_le_left).op v_W -
            T.X₂.presheaf.map (homOfLE inf_le_right).op (u_lift b) := rfl
        rw [hdb, map_sub]
        exact congrArg₂ (· - ·)
          (presheaf_map_le_comp_apply T.X₂.presheaf hN_WUb inf_le_left v_W)
          (presheaf_map_le_comp_apply T.X₂.presheaf hN_WUb inf_le_right (u_lift b))
      rw [hdiff_res, add_sub_cancel]
    have hcl₁ : IsClosed ((C_m : Set X) \ (N : Set X)) := C_m.isClosed.sdiff N.isOpen
    have hcl₂ : IsClosed ((F_b : Set X) \ (N : Set X)) := F_b.isClosed.sdiff N.isOpen
    have hdisj : Disjoint ((C_m : Set X) \ (N : Set X)) ((F_b : Set X) \ (N : Set X)) := by
      rw [Set.disjoint_left]
      rintro x ⟨hxC, hxN⟩ ⟨hxF, _⟩
      exact hxN (hCF_N ⟨hxC, hxF⟩)
    obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hsub₁, hsub₂, hdisjO⟩ :=
      normal_separation hcl₁ hcl₂ hdisj
    let W₁ : Opens X := W ⊓ (⟨O₁, hO₁_open⟩ ⊔ N)
    let W₂ : Opens X := U b ⊓ (⟨O₂, hO₂_open⟩ ⊔ N)
    have hCW₁ : (C_m : Set X) ⊆ (W₁ : Set X) := fun x hxC ↦
      ⟨hCW hxC, by by_cases hxN : x ∈ (N : Set X); exacts [Or.inr hxN, Or.inl (hsub₁ ⟨hxC, hxN⟩)]⟩
    have hFW₂ : (F_b : Set X) ⊆ (W₂ : Set X) := fun x hxF ↦
      ⟨hv_cl b hxF, by
        by_cases hxN : x ∈ (N : Set X); exacts [Or.inr hxN, Or.inl (hsub₂ ⟨hxF, hxN⟩)]⟩
    have hW₁W₂_N : W₁ ⊓ W₂ ≤ N := by
      rintro x ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
      rcases hx1 with hxO1 | hxN
      · rcases hx2 with hxO2 | hxN
        · exact False.elim (Set.disjoint_left.mp hdisjO hxO1 hxO2)
        · exact hxN
      · exact hxN
    let pair_cov : Bool → Opens X := fun c ↦ cond c W₁ W₂
    let pair_sf : ∀ c : Bool, T.X₂.presheaf.obj (op (pair_cov c)) := fun c ↦
      match c with
      | true => T.X₂.presheaf.map (homOfLE inf_le_left).op v_W
      | false => T.X₂.presheaf.map (homOfLE inf_le_left).op u'_b
    have hpair_compat : T.X₂.presheaf.IsCompatible pair_cov pair_sf := by
      rintro (_ | _) (_ | _)
      · rfl
      · refine TopCat.Presheaf.section_ext T.X₂ (W₂ ⊓ W₁) _ _ fun x hx ↦ ?_
        dsimp only [pair_cov, pair_sf, Bool.cond_false, Bool.cond_true]
        have hxN : x ∈ N := hW₁W₂_N ⟨hx.2, hx.1⟩
        simp only [T.X₂.presheaf.germ_res_apply]
        have hg_eq := congrArg (T.X₂.presheaf.germ N x hxN) hagree_N.symm
        simpa only [T.X₂.presheaf.germ_res_apply] using hg_eq
      · refine TopCat.Presheaf.section_ext T.X₂ (W₁ ⊓ W₂) _ _ fun x hx ↦ ?_
        dsimp only [pair_cov, pair_sf, Bool.cond_false, Bool.cond_true]
        have hxN : x ∈ N := hW₁W₂_N hx
        simp only [T.X₂.presheaf.germ_res_apply]
        have hg_eq := congrArg (T.X₂.presheaf.germ N x hxN) hagree_N
        simpa only [T.X₂.presheaf.germ_res_apply] using hg_eq
      · rfl
    obtain ⟨v_ext, hv_ext, _⟩ := T.X₂.existsUnique_gluing pair_cov pair_sf hpair_compat
    have hv_ext_lift : T.g.hom.app (op (iSup pair_cov)) v_ext =
        T.X₃.presheaf.map (homOfLE (le_top : iSup pair_cov ≤ ⊤)).op s := by
      refine TopCat.Presheaf.section_ext T.X₃ (iSup pair_cov) _ _ fun x hx ↦ ?_
      obtain ⟨c, hxc⟩ := Opens.mem_iSup.mp hx
      rw [← T.X₃.presheaf.germ_res_apply (Opens.leISup pair_cov c) x hxc,
        ← hom_naturality_apply T.g (Opens.leISup pair_cov c) v_ext, hv_ext c,
        T.X₃.presheaf.germ_res_apply (homOfLE le_top) x hx s]
      cases c
      · dsimp only [pair_cov, pair_sf, Bool.cond_false]
        rw [hom_naturality_apply T.g (homOfLE (inf_le_left : W₂ ≤ U b)) u'_b, hu'_b_lift,
          T.X₃.presheaf.germ_res_apply, T.X₃.presheaf.germ_res_apply]
      · dsimp only [pair_cov, pair_sf, Bool.cond_true]
        rw [hom_naturality_apply T.g (homOfLE (inf_le_left : W₁ ≤ W)) v_W, hv_W_lift,
          T.X₃.presheaf.germ_res_apply, T.X₃.presheaf.germ_res_apply]
    have hcov_ext : (⋃ a ∈ insert b m.carrier, closure (v a)) ⊆ (iSup pair_cov : Opens X) := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
      rcases Set.mem_insert_iff.mp ha with rfl | ham
      · exact Opens.mem_iSup.mpr ⟨false, hFW₂ hxa⟩
      · exact Opens.mem_iSup.mpr ⟨true, hCW₁ (Set.mem_iUnion₂.mpr ⟨a, ham, hxa⟩)⟩
    let m' : PartialGermLift v T s := {
      carrier := insert b m.carrier
      germs := fun x hx ↦ T.X₂.presheaf.germ (iSup pair_cov) x (hcov_ext hx) v_ext
      locally_lifts := fun x hx ↦
        ⟨iSup pair_cov, hcov_ext hx, v_ext, hv_ext_lift, fun _ _ _ ↦ rfl⟩
    }
    have hle_mm' : m ≤ m' := by
      refine ⟨Set.subset_insert b m.carrier, fun x hxC ↦ ?_⟩
      dsimp only [m']
      have hxW₁ : x ∈ W₁ := hCW₁ hxC
      rw [← T.X₂.presheaf.germ_res_apply (Opens.leISup pair_cov true) x hxW₁ v_ext,
        hv_ext true]
      dsimp only [pair_sf, v_W]
      rw [T.X₂.presheaf.germ_res_apply, T.X₂.presheaf.germ_res_apply,
        hv_raw_germ x hxC]
    have heq_mm' : m' ≤ m := hm hle_mm'
    exact hb (heq_mm'.1 (Set.mem_insert b m.carrier))
  have huniv : (⋃ a ∈ m.carrier, closure (v a)) = Set.univ := by
    rw [hmcov]
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp (hv_cov.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨a, Set.mem_univ a, subset_closure hxa⟩
  obtain ⟨U_top, hU_top, t_glob, ht_glob_germ⟩ :=
    exists_open_extension_of_locally_represented T.X₂ ⊤
      (fun x _ ↦ m.germs x (huniv.symm ▸ Set.mem_univ x))
      (fun x _ ↦ by
        obtain ⟨O, hxO, t, _, ht⟩ := m.locally_lifts x (huniv.symm ▸ Set.mem_univ x)
        exact ⟨O, hxO, t, fun y _ hyO ↦ ht y (huniv.symm ▸ Set.mem_univ y) hyO⟩)
  have hU_eq_top : U_top = ⊤ := top_unique fun x _ ↦ hU_top (Set.mem_univ x)
  subst hU_eq_top
  refine ⟨t_glob, TopCat.Presheaf.section_ext T.X₃ ⊤ _ _ fun x _ ↦ ?_⟩
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x True.intro T.g.hom t_glob,
    ht_glob_germ x True.intro]
  obtain ⟨O, hxO, t, ht_g, ht_germ⟩ := m.locally_lifts x (huniv.symm ▸ Set.mem_univ x)
  rw [ht_germ x (huniv.symm ▸ Set.mem_univ x) hxO,
    TopCat.Presheaf.stalkFunctor_map_germ_apply O x hxO T.g.hom t, ht_g,
    T.X₃.presheaf.germ_res_apply]

/-- Epimorphism form of `TopCat.Sheaf.IsSoft.surjective_app_top_of_shortExact`. -/
theorem IsSoft.epi_app_top_of_shortExact
    {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    {T : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hT : T.ShortExact) [T.X₁.IsSoft] :
    Epi (T.g.hom.app (op ⊤)) :=
  (AddCommGrpCat.epi_iff_surjective _).mpr (IsSoft.surjective_app_top_of_shortExact hT)

/-- On a paracompact Hausdorff space `X`, evaluating global sections at `op ⊤` preserves short
exact sequences `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` whose kernel `F₁` is soft. -/
theorem IsSoft.shortExact_map_sections_top
    {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    {T : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hT : T.ShortExact) [T.X₁.IsSoft] :
    (T.map (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤))).ShortExact := by
  let Γ₀ := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤)
  have := hT.mono_f
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact hT.exact.map_of_mono_of_preservesKernel Γ₀ inferInstance inferInstance
  · exact Functor.map_mono Γ₀ T.f
  · exact IsSoft.epi_app_top_of_shortExact hT

/-- On a paracompact Hausdorff space `X`, if `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is a short exact sequence of
abelian sheaves in which both `F₁` and `F₂` are soft, then `F₃` is soft. -/
theorem IsSoft.of_shortExact_of_isSoft₁₂
    {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    {T : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hT : T.ShortExact)
    [T.X₁.IsSoft] [T.X₂.IsSoft] : T.X₃.IsSoft := by
  rw [isSoft_iff_surjective_pullbackGlobalSectionsAddHom]
  intro S τ
  have : ParacompactSpace (TopCat.of S) := S.isClosedEmbedding_closedInclusion.paracompactSpace
  have : T2Space (TopCat.of S) := inferInstanceAs (T2Space S)
  let Y : TopCat.{u} := TopCat.of S
  let fS : Y ⟶ X := S.closedInclusion
  let PB : X.Sheaf AddCommGrpCat.{u} ⥤ Y.Sheaf AddCommGrpCat.{u} :=
    TopCat.Sheaf.pullback AddCommGrpCat.{u} fS
  have : PreservesColimitsOfSize.{u, u} PB :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} fS).leftAdjoint_preservesColimits
  have : ((Opens.map fS).IsContinuous
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreserving_opens_map fS)
      (coverPreserving_opens_map fS)
  have : RepresentablyFlat (Opens.map fS) := by
    constructor
    intro U
    refine @IsCofiltered.mk _ _ ?_ ?_
    · constructor
      · intro V W
        exact ⟨⟨⟨PUnit.unit⟩, V.right ⊓ W.right, homOfLE (le_inf V.hom.le W.hom.le)⟩,
          StructuredArrow.homMk (homOfLE inf_le_left),
          StructuredArrow.homMk (homOfLE inf_le_right), True.intro⟩
      · intro A B g₁ g₂
        refine ⟨A, 𝟙 A, ?_⟩
        ext
        exact Subsingleton.elim _ _
    · exact ⟨StructuredArrow.mk (show U ⟶ (Opens.map fS).obj ⊤ from homOfLE le_top)⟩
  have : PreservesFiniteLimits ((Opens.map fS).op.lan : _ ⥤ _ ⥤ AddCommGrpCat.{u}) :=
    lan_preservesFiniteLimits_of_flat (E := AddCommGrpCat.{u}) (Opens.map fS)
  have : PreservesFiniteLimits PB :=
    Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map fS) AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  have : PB.Additive := Functor.additive_of_preserves_binary_products PB
  have : PB.PreservesHomology := Functor.preservesHomologyOfExact PB
  have hTS : (T.map PB).ShortExact := hT.map_of_exact PB
  have : (T.map PB).X₁.IsSoft := isSoft_pullback_closedInclusion T.X₁ S
  obtain ⟨σ₂, hσ₂⟩ := IsSoft.surjective_app_top_of_shortExact hTS τ
  obtain ⟨s₂, hs₂⟩ :=
    (isSoft_iff_surjective_pullbackGlobalSectionsAddHom T.X₂).mp inferInstance S σ₂
  refine ⟨T.g.hom.app (op ⊤) s₂, ?_⟩
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} S.closedInclusion
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.hom.app (op (⊤ : Opens X))) (adj.unit.naturality T.g)) s₂
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
    at hnat
  exact hnat.trans ((congrArg (ConcreteCategory.hom ((PB.map T.g).hom.app (op ⊤))) hs₂).trans hσ₂)

end Exactness

end TopCat.Sheaf

/-! ### Cohomological acyclicity of soft sheaves on paracompact Hausdorff spaces -/

namespace TauCeti.Topology

section Acyclicity

variable {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]

private lemma subsingleton_H'_top_succ_of_isSoft_aux (n : ℕ) :
    ∀ (F : X.Sheaf AddCommGrpCat.{u}), F.IsSoft →
      Subsingleton (_root_.CategoryTheory.Sheaf.H'.{u} F (n + 1) (⊤ : Opens X)) := by
  induction n with
  | zero =>
    intro F hF
    let ι := (toGodement AddCommGrpCat.{u} X).app F
    have hS : (ShortComplex.cokernelSequence ι).ShortExact :=
      TauCeti.cokernelSequence_shortExact ι
    have : (ShortComplex.cokernelSequence ι).X₁.IsSoft := hF
    have hFl : ((godement AddCommGrpCat.{u} X).obj F).IsFlasque :=
      isFlasque_godement_obj AddCommGrpCat.{u} X F
    have hG1 : Subsingleton
        (_root_.CategoryTheory.Sheaf.H'.{u} (ShortComplex.cokernelSequence ι).X₂ 1 (⊤ : Opens X)) :=
      @subsingleton_H'_succ_of_isFlasque X ((godement AddCommGrpCat.{u} X).obj F) hFl 0 ⊤
    exact _root_.CategoryTheory.Sheaf.H'.subsingleton_X₁_one hS (⊤ : Opens X)
      (TopCat.Sheaf.IsSoft.surjective_app_top_of_shortExact hS) hG1
  | succ m ih =>
    intro F hF
    let ι := (toGodement AddCommGrpCat.{u} X).app F
    have hS : (ShortComplex.cokernelSequence ι).ShortExact :=
      TauCeti.cokernelSequence_shortExact ι
    have : (ShortComplex.cokernelSequence ι).X₁.IsSoft := hF
    have hFl : ((godement AddCommGrpCat.{u} X).obj F).IsFlasque :=
      isFlasque_godement_obj AddCommGrpCat.{u} X F
    have : (ShortComplex.cokernelSequence ι).X₂.IsSoft :=
      @TopCat.Sheaf.IsFlasque.isSoft X _ _ ((godement AddCommGrpCat.{u} X).obj F) hFl
    have hQ : (ShortComplex.cokernelSequence ι).X₃.IsSoft :=
      TopCat.Sheaf.IsSoft.of_shortExact_of_isSoft₁₂ hS
    have hG2 : Subsingleton
        (_root_.CategoryTheory.Sheaf.H'.{u}
          (ShortComplex.cokernelSequence ι).X₂ (m + 2) (⊤ : Opens X)) :=
      @subsingleton_H'_succ_of_isFlasque X ((godement AddCommGrpCat.{u} X).obj F) hFl (m + 1) ⊤
    exact _root_.CategoryTheory.Sheaf.H'.subsingleton_X₁ hS (⊤ : Opens X) (m + 1)
      (ih _ hQ) hG2

/-- **Acyclicity of soft sheaves**: on a paracompact Hausdorff space `X`, every soft sheaf of
abelian groups has vanishing positive-degree sheaf cohomology `Hⁿ⁺¹(X, F) = 0` for all `n : ℕ`. -/
instance subsingleton_H_succ_of_isSoft
    (F : X.Sheaf AddCommGrpCat.{u}) [F.IsSoft] (n : ℕ) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F (n + 1)) := by
  have := subsingleton_H'_top_succ_of_isSoft_aux n F inferInstance
  let F' : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := F
  exact Function.Injective.subsingleton
    (f := ConcreteCategory.hom (F'.cohomologyPresheafObjIsoH (n + 1) isTerminalTop).inv)
    ((ConcreteCategory.bijective_of_isIso _).injective)

end Acyclicity

end TauCeti.Topology

namespace TopCat

/-- Negative `[Nontrivial]` witness: on `ℝ`, the locally constant sheaf `ℤ_ℝ` is neither
neighborhood-soft nor soft. -/
theorem not_isNhdsSoft_locallyConstant_real_int :
    ¬ (locallyConstantAddCommGrpSheaf (TopCat.of ℝ) ℤ).IsNhdsSoft := by
  intro hnhds
  let S : Closeds (TopCat.of ℝ) :=
    ⟨({0, 1} : Set ℝ), (isClosed_singleton (x := (0 : ℝ))).union isClosed_singleton⟩
  let U : Opens (TopCat.of ℝ) :=
    ⟨Set.Iio ((2 : ℝ)⁻¹) ∪ Set.Ioi ((2 : ℝ)⁻¹), isOpen_Iio.union isOpen_Ioi⟩
  have hSU : (S : Set ℝ) ⊆ (U : Set ℝ) := by
    rintro x (rfl | rfl)
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  have hlc : IsLocallyConstant (fun y : U ↦ if (y.val : ℝ) < (2 : ℝ)⁻¹ then (0 : ℤ) else 1) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y ↦ ?_
    rcases y.property with hy | hy
    · have hy' : (y.val : ℝ) < (2 : ℝ)⁻¹ := hy
      have hopen : IsOpen {z : U | (z.val : ℝ) < (2 : ℝ)⁻¹} :=
        isOpen_Iio.preimage continuous_subtypeVal
      filter_upwards [hopen.mem_nhds hy'] with z hz
      simp [hy', show (z.val : ℝ) < (2 : ℝ)⁻¹ from hz]
    · have hopen : IsOpen {z : U | (2 : ℝ)⁻¹ < (z.val : ℝ)} :=
        isOpen_Ioi.preimage continuous_subtypeVal
      filter_upwards [hopen.mem_nhds hy] with z hz
      have hny : ¬ (y.val : ℝ) < (2 : ℝ)⁻¹ := not_lt.mpr (le_of_lt hy)
      have hnz : ¬ (z.val : ℝ) < (2 : ℝ)⁻¹ := not_lt.mpr (le_of_lt hz)
      simp [hny, hnz]
  let s_lc : LocallyConstant U ℤ :=
    ⟨fun y : U ↦ if (y.val : ℝ) < (2 : ℝ)⁻¹ then (0 : ℤ) else 1, hlc⟩
  let s : (locallyConstantAddCommGrpSheaf (TopCat.of ℝ) ℤ).presheaf.obj (op U) := s_lc
  obtain ⟨V, hSV, hVU, t, ht⟩ := hnhds.exists_nhds_eq S U hSU s
  let t' : LocallyConstant (⊤ : Opens (TopCat.of ℝ)) ℤ := t
  have ht_const : ∀ x y : (⊤ : Opens (TopCat.of ℝ)), t' x = t' y := by
    have : PreconnectedSpace ↥(⊤ : Opens (TopCat.of ℝ)) :=
      Subtype.preconnectedSpace (isPreconnected_univ : _root_.IsPreconnected (Set.univ : Set ℝ))
    exact LocallyConstant.apply_eq_of_preconnectedSpace t'
  have h0V : (0 : ℝ) ∈ V := hSV (Or.inl rfl)
  have h1V : (1 : ℝ) ∈ V := hSV (Or.inr rfl)
  have ht' : t'.comap ⟨Set.inclusion (le_top : V ≤ ⊤), continuous_inclusion _⟩ =
      s_lc.comap ⟨Set.inclusion hVU, continuous_inclusion hVU⟩ := ht
  have heq0 := DFunLike.congr_fun ht' ⟨0, h0V⟩
  have heq1 := DFunLike.congr_fun ht' ⟨1, h1V⟩
  change t' ⟨0, True.intro⟩ = if (0 : ℝ) < (2 : ℝ)⁻¹ then (0 : ℤ) else 1 at heq0
  change t' ⟨1, True.intro⟩ = if (1 : ℝ) < (2 : ℝ)⁻¹ then (0 : ℤ) else 1 at heq1
  have h01 := (heq0.symm.trans (ht_const ⟨0, True.intro⟩ ⟨1, True.intro⟩)).trans heq1
  norm_num at h01

/-- Negative `[Nontrivial]` witness: on `ℝ`, the locally constant sheaf `ℤ_ℝ` is not soft. -/
theorem not_isSoft_locallyConstant_real_int :
    ¬ (locallyConstantAddCommGrpSheaf (TopCat.of ℝ) ℤ).IsSoft :=
  fun h ↦ not_isNhdsSoft_locallyConstant_real_int (@TopCat.Sheaf.IsSoft.isNhdsSoft _ _ h)

end TopCat
