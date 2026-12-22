module

public import PaperLib.Combinatorics.LabeledTree.ForestHook
public import PaperLib.Combinatorics.LabeledTree.RootedForestPrufer
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Bijective Equidistribution of Forest Mahonian Statistics

This module constructs an explicit root-preserving graph-isomorphism bijection on finite linearly
ordered rooted forests sending `(maj, comaj)` to `(inv, coinv)`, and lifts it to
`SimpleGraph.DecoratedRootedForest V X Y` while preserving vertex hook lengths, edge labels, and
root labels. All results are proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.maj_cyclicShift_succ`: cyclic rotation by `finRotate (m + 1)` on a tree over
  `Fin (m + 1)` rooted at `r` (`r.1 < m`) increments `IsRootedForest.maj` by `1`.
* `SimpleGraph.rootedForestMajInvPerm`, `SimpleGraph.rootedForestMajInvEquiv`,
  `SimpleGraph.rootedForestMajInvIso`, `SimpleGraph.rootedForestMajInvIso_mem_roots_iff`,
  `SimpleGraph.hookLength_rootedForestMajInvEquiv`, `SimpleGraph.depth_rootedForestMajInvEquiv`,
  `SimpleGraph.inv_rootedForestMajInvEquiv`, `SimpleGraph.coinv_rootedForestMajInvEquiv`,
  `SimpleGraph.maj_rootedForestMajInvEquiv_symm`,
  `SimpleGraph.comaj_rootedForestMajInvEquiv_symm`.
* `SimpleGraph.DecoratedRootedForest.toRootedForest`,
  `SimpleGraph.decoratedRootedForestMajInvEquiv`, `SimpleGraph.decoratedRootedForestMajInvIso`,
  `SimpleGraph.hookLength_decoratedRootedForestMajInvEquiv`,
  `SimpleGraph.inv_decoratedRootedForestMajInvEquiv`,
  `SimpleGraph.coinv_decoratedRootedForestMajInvEquiv`,
  `SimpleGraph.edgeLabel_decoratedRootedForestMajInvEquiv`,
  `SimpleGraph.rootLabel_decoratedRootedForestMajInvEquiv`.

## References

* John Irving, Amarpreet Rattan, *$k$-Factorizations of the full cycle and generalized Mahonian
  statistics on $k$-forests*, arXiv:2110.13906 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Transport Along Equivalences and the Cyclic Label Shift Lemma -/

section CyclicShift

private abbrev RF (V : Type*) := {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}

private def comapIso {V₁ V₂ : Type*} (e : V₂ ≃ V₁) (G : SimpleGraph V₁) : G.comap e ≃g G :=
  ⟨e, Iff.rfl⟩

private def transportIso {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (G : SimpleGraph V₁) :
    G ≃g G.comap e.symm :=
  (comapIso e.symm G).symm

private lemma isTree_comap_equiv {V₁ V₂ : Type*} (e : V₂ ≃ V₁) {G : SimpleGraph V₁}
    (hG : G.IsTree) : (G.comap e).IsTree :=
  (comapIso e G).isTree_iff.mpr hG

private def transportRF {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (F : RF V₁) : RF V₂ :=
  ⟨(F.val.1.comap e.symm, e.symm ⁻¹' F.val.2), F.property.map_iso (transportIso e F.val.1) <| by
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ by subst hxy; change e.symm (e y) ∈ F.val.2; rwa [e.symm_apply_apply],
      fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩⟩

private lemma transportRF_refl {V : Type*} (F : RF V) : transportRF (Equiv.refl V) F = F :=
  Subtype.ext (Prod.ext (by ext u v; rfl) rfl)

private lemma transportRF_trans {V₁ V₂ V₃ : Type*} (e₁ : V₁ ≃ V₂) (e₂ : V₂ ≃ V₃) (F : RF V₁) :
    transportRF e₂ (transportRF e₁ F) = transportRF (e₁.trans e₂) F :=
  Subtype.ext (Prod.ext (by ext u v; rfl) rfl)

private lemma transportRF_congr {V₁ V₂ : Type*} {e₁ e₂ : V₁ ≃ V₂} (h : e₁ = e₂) (F : RF V₁) :
    transportRF e₁ F = transportRF e₂ F := by subst h; rfl

private lemma isChild_and_isAncestor_iso {V₁ V₂ : Type*} {F₁ : SimpleGraph V₁}
    {F₂ : SimpleGraph V₂} {roots₁ : Set V₁} {roots₂ : Set V₂}
    (hF₁ : F₁.IsRootedForest roots₁) (hF₂ : F₂.IsRootedForest roots₂) (φ : F₁ ≃g F₂)
    (hroots : ∀ v, φ v ∈ roots₂ ↔ v ∈ roots₁) :
    (∀ u v, hF₂.IsChild (φ u) (φ v) ↔ hF₁.IsChild u v) ∧
      (∀ u v, hF₂.IsAncestor (φ u) (φ v) ↔ hF₁.IsAncestor u v) := by
  have hrootOf : ∀ v, hF₂.rootOf (φ v) = φ (hF₁.rootOf v) := fun v ↦
    ((hF₂.existsUnique_root (F₂.connectedComponentMk (φ v))).choose_spec.2 (φ (hF₁.rootOf v))
      ⟨(hroots _).mpr (hF₁.rootOf_mem_roots v),
        ConnectedComponent.sound ((hF₁.reachable_rootOf v).symm.map φ.toHom)⟩).symm
  have hpar : ∀ v, hF₂.forestParent (φ v) = φ (hF₁.forestParent v) := fun v ↦ by
    by_cases hv : v ∈ roots₁
    · rw [hF₂.forestParent_of_mem_roots ((hroots v).mpr hv), hF₁.forestParent_of_mem_roots hv]
    · have hv₂ : φ v ∉ roots₂ := mt (hroots v).mp hv
      refine (hF₂.forestParent_eq_iff (φ v) (φ (hF₁.forestParent v))).mpr
        (Or.inr ⟨fun h ↦ hv₂ (h ▸ hF₂.rootOf_mem_roots _),
          φ.map_rel_iff.mpr (hF₁.adj_forestParent_of_notMem_roots hv), ?_⟩)
      rw [hrootOf v, φ.dist_eq, φ.dist_eq]; have := hF₁.dist_forestParent_add_one hv; omega
  have hiter : ∀ k v, (hF₂.forestParent)^[k] (φ v) = φ ((hF₁.forestParent)^[k] v) := fun k v ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hpar]
  exact ⟨fun u v ↦ by simp only [IsRootedForest.isChild_iff, hroots, hpar, φ.injective.eq_iff],
    fun u v ↦ by simp only [IsRootedForest.isAncestor_iff, hiter, φ.injective.eq_iff]⟩

private lemma finRotate_val_of_lt {m : ℕ} {x : Fin (m + 1)} (hx : x.val < m) :
    (finRotate (m + 1) x).val = x.val + 1 := by
  rw [show x = ⟨x.val, Nat.lt_succ_of_lt hx⟩ from rfl, finRotate_of_lt hx]

private lemma finRotate_pow_zero {d : ℕ} :
    ∀ {k : ℕ} (hk : k < d + 1), (finRotate (d + 1) ^ k) 0 = ⟨k, hk⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_pow_zero (Nat.lt_of_succ_lt hk)]
    exact Fin.ext (finRotate_val_of_lt (Nat.lt_of_succ_lt_succ hk))

/-- Transporting a tree `T` on `Fin (m + 1)` rooted at `r` (`r.1 < m`) along `finRotate (m + 1)`
increases `IsRootedForest.maj` by `1`. -/
theorem maj_cyclicShift_succ {m : ℕ} {T T' : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) (hT' : T'.IsTree) (φ : T ≃g T')
    (hφ : ∀ v, φ v = finRotate (m + 1) v) {r : Fin (m + 1)} (hr : r.val < m) :
    (hT'.isRootedForest_singleton (finRotate (m + 1) r)).maj =
      (hT.isRootedForest_singleton r).maj + 1 := by
  let rot := finRotate (m + 1)
  let hF := hT.isRootedForest_singleton r; let hF' := hT'.isRootedForest_singleton (rot r)
  have hroots : ∀ v, φ v ∈ ({rot r} : Set (Fin (m + 1))) ↔ v ∈ ({r} : Set (Fin (m + 1))) :=
    fun v ↦ by rw [Set.mem_singleton_iff, Set.mem_singleton_iff, hφ v]; exact rot.injective.eq_iff
  have hchild := (isChild_and_isAncestor_iso hF hF' φ hroots).1
  have hhl : ∀ v, hF'.hookLength (rot v) = hF.hookLength v := fun v ↦ by
    rw [← hφ v]; exact hF.hookLength_iso hF' φ hroots v
  have hchildren_rot : ∀ u, hF'.children (rot u) = (hF.children u).map rot.toEmbedding := by
    intro u; ext w
    simp only [IsRootedForest.mem_children, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun hw ↦ ⟨rot.symm w, (hchild u _).mp ?_, rot.apply_symm_apply w⟩, ?_⟩
    · rw [hφ u, hφ (rot.symm w)]; simpa [rot] using hw
    · rintro ⟨v, hv, rfl⟩; rw [← hφ u, ← hφ v]; exact (hchild u v).mpr hv
  have hL_rot : ∀ u, hF'.leftHookLength (rot u) =
      ∑ v ∈ (hF.children u).filter (fun v ↦ rot v < rot u), hF.hookLength v := fun u ↦ by
    rw [hF'.leftHookLength_def, hchildren_rot u, Finset.filter_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun v _ ↦ hhl v
  let z : Fin (m + 1) := Fin.last m
  have hz_not : z ∉ ({r} : Set (Fin (m + 1))) := fun h ↦ by
    rw [Set.mem_singleton_iff] at h; subst h; exact Nat.lt_irrefl m hr
  let pz := hF.forestParent z
  have hz_ch_prop : hF.IsChild pz z := (hF.isChild_iff pz z).mpr ⟨hz_not, rfl⟩
  have hz_child : z ∈ hF.children pz := (hF.mem_children pz z).mpr hz_ch_prop
  have hpz_ne_z : pz ≠ z := hz_ch_prop.ne
  have hrot_z : rot z = 0 := finRotate_last
  have hrot_lt : ∀ {a b : Fin (m + 1)}, a ≠ z → b ≠ z → (rot a < rot b ↔ a < b) := by
    intro a b ha hb
    have ha' : a.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun h ↦ ha (Fin.ext h))
    have hb' : b.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (fun h ↦ hb (Fin.ext h))
    simp only [Fin.lt_def, finRotate_val_of_lt ha', finRotate_val_of_lt hb', rot]; omega
  have hLz' : hF'.leftHookLength (rot z) = 0 := by
    rw [hL_rot z]; convert Finset.sum_empty; ext v; simp [hrot_z]
  have hLz : hF.leftHookLength z = hF.hookLength z - 1 := by
    rw [hF.leftHookLength_def, hF.hookLength_eq_one_add_sum_children z]
    have hf : (hF.children z).filter (· < z) = hF.children z := Finset.filter_eq_self.mpr
      fun v hv ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ v.isLt)
        (fun h ↦ ((hF.mem_children z v).mp hv).ne.symm (Fin.ext h))
    rw [hf]; omega
  have hLpz' : hF'.leftHookLength (rot pz) = hF.hookLength z + hF.leftHookLength pz := by
    rw [hL_rot pz, hF.leftHookLength_def]
    have hpz_lt : pz.val < m :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ pz.isLt) (fun h ↦ hpz_ne_z (Fin.ext h))
    have hpos : 0 < rot pz := by rw [Fin.lt_def, finRotate_val_of_lt hpz_lt]; exact Nat.succ_pos _
    have hnot : ¬ z < pz := by rw [Fin.lt_def]; change ¬ m < pz.val; omega
    have hset : (hF.children pz).filter (fun v ↦ rot v < rot pz) =
        insert z ((hF.children pz).filter (· < pz)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hvz : v = z
      · subst hvz; simp [hz_child, hrot_z, hpos, hnot]
      · simp [hvz, hrot_lt hvz hpz_ne_z]
    rw [hset, Finset.sum_insert (by simp [hnot])]
  have hL_other : ∀ u, u ≠ z → u ≠ pz → hF'.leftHookLength (rot u) = hF.leftHookLength u := by
    intro u huz hupz; rw [hL_rot u, hF.leftHookLength_def]; congr 1; ext v
    simp only [Finset.mem_filter]; refine and_congr_right fun hv ↦ hrot_lt (fun h ↦ ?_) huz
    subst h; exact hupz (((hF.isChild_iff u z).mp ((hF.mem_children u z).mp hv)).2).symm
  rw [IsRootedForest.maj_def, ← Equiv.sum_comp rot, IsRootedForest.maj_def]
  have hzu : z ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ z
  have hpzu : pz ∈ (Finset.univ : Finset (Fin (m + 1))).erase z :=
    Finset.mem_erase.mpr ⟨hpz_ne_z, Finset.mem_univ pz⟩
  rw [← Finset.add_sum_erase _ _ hzu, ← Finset.add_sum_erase _ _ hpzu,
    ← Finset.add_sum_erase (a := z) Finset.univ hF.leftHookLength hzu,
    ← Finset.add_sum_erase _ _ hpzu]
  have hrest : ∑ u ∈ (Finset.univ.erase z).erase pz, hF'.leftHookLength (rot u) =
      ∑ u ∈ (Finset.univ.erase z).erase pz, hF.leftHookLength u :=
    Finset.sum_congr rfl fun u hu ↦
      hL_other u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Finset.mem_erase.mp hu).1
  rw [hrest, hLz', hLpz', hLz]; have := hF.one_le_hookLength z; omega

private lemma maj_singleton_congr {V : Type*} [Fintype V] [LinearOrder V]
    {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂) {r₁ r₂ : V} (hr : r₁ = r₂)
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) :
    (h₁.isRootedForest_singleton r₁).maj = (h₂.isRootedForest_singleton r₂).maj := by
  subst hG hr; rfl

private lemma maj_eq_add_comap_finRotate_pow {d : ℕ} {T : SimpleGraph (Fin (d + 1))}
    (hT : T.IsTree) (r : Fin (d + 1)) :
    (hT.isRootedForest_singleton r).maj = r.val +
      ((isTree_comap_equiv (finRotate (d + 1) ^ r.val) hT).isRootedForest_singleton 0).maj := by
  let rot := finRotate (d + 1)
  let T₀ := T.comap (rot ^ r.val); have hT₀ : T₀.IsTree := isTree_comap_equiv (rot ^ r.val) hT
  have hstep : ∀ (k : ℕ) (hk : k < d + 1),
      ((isTree_comap_equiv (rot ^ k).symm hT₀).isRootedForest_singleton ⟨k, hk⟩).maj =
        k + (hT₀.isRootedForest_singleton 0).maj := by
    intro k; induction k with
    | zero =>
      intro hk; rw [zero_add]
      exact maj_singleton_congr (by ext a b; rfl) rfl
        (isTree_comap_equiv (rot ^ 0).symm hT₀) hT₀
    | succ k ih =>
      intro hk
      have hk' : k < d + 1 := Nat.lt_of_succ_lt hk
      have hk_d : k < d := Nat.lt_of_succ_lt_succ hk
      let Gk := T₀.comap (rot ^ k).symm; have hGk := isTree_comap_equiv (rot ^ k).symm hT₀
      let Gk1 := T₀.comap (rot ^ (k + 1)).symm
      have hGk1 := isTree_comap_equiv (rot ^ (k + 1)).symm hT₀
      let φ : Gk ≃g Gk1 := ⟨rot, by
        intro a b
        change T₀.Adj ((rot ^ (k + 1)).symm (rot a)) ((rot ^ (k + 1)).symm (rot b)) ↔
          T₀.Adj ((rot ^ k).symm a) ((rot ^ k).symm b)
        have hcomp : ∀ x, (rot ^ (k + 1)).symm (rot x) = (rot ^ k).symm x := fun x ↦ by
          rw [pow_succ', Equiv.Perm.mul_def, Equiv.symm_trans_apply]; simp
        rw [hcomp a, hcomp b]⟩
      have hm := maj_cyclicShift_succ hGk hGk1 φ (fun _ ↦ rfl) (r := ⟨k, hk'⟩) hk_d
      have hrot_k : finRotate (d + 1) ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := Fin.ext (finRotate_val_of_lt hk_d)
      rw [maj_singleton_congr rfl hrot_k.symm hGk1 hGk1, hm, ih hk']; omega
  have hT_eq : T₀.comap (rot ^ r.val).symm = T := by
    ext a b
    change T.Adj ((rot ^ r.val) ((rot ^ r.val).symm a)) ((rot ^ r.val) ((rot ^ r.val).symm b)) ↔
        T.Adj a b
    simp
  rw [← maj_singleton_congr hT_eq rfl (isTree_comap_equiv (rot ^ r.val).symm hT₀) hT]
  exact hstep r.val r.isLt

end CyclicShift

/-! ### 2. Option-Tree Compatibility and Root Removal on `Fin (d + 1)` -/

section RootRemoval

private lemma optionTree_child_and_ancestor {V : Type*} (F : RF V) :
    let hFT := (isTree_optionTreeOfForest F.property).isRootedForest_singleton (none : Option V)
    (∀ u v : V, hFT.IsChild (some u) (some v) ↔ F.property.IsChild u v) ∧
      (∀ u : V, ¬ hFT.IsChild (some u) none) ∧
      (∀ u v : V, hFT.IsAncestor (some u) (some v) ↔ F.property.IsAncestor u v) ∧
      (∀ u : V, ¬ hFT.IsAncestor (some u) none) := by
  classical
  let T := optionTreeOfForest F.val.1 F.val.2
  let hT := isTree_optionTreeOfForest F.property
  let hFT := hT.isRootedForest_singleton (none : Option V)
  let p : Option V → Option V := fun
    | none => none
    | some v => if v ∈ F.val.2 then none else some (F.property.forestParent v)
  have hp_none : p none = none := rfl
  have hp_step : ∀ (v : V) (j : ℕ), j ≤ F.val.1.dist v (F.property.rootOf v) →
      p^[j] (some v) = some ((F.property.forestParent)^[j] v) := by
    intro v j hj; induction j with
    | zero => rfl
    | succ j ihj =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ihj (Nat.le_of_succ_le hj)]
      have hj_dist := F.property.dist_iterate_forestParent v (Nat.le_of_succ_le hj)
      have hj_anc : F.property.IsAncestor ((F.property.forestParent)^[j] v) v :=
        (F.property.isAncestor_iff _ _).mpr ⟨j, rfl⟩
      have hj_not : (F.property.forestParent)^[j] v ∉ F.val.2 := fun hr ↦ by
        have h0 : F.val.1.dist ((F.property.forestParent)^[j] v) (F.property.rootOf v) = 0 := by
          rw [← hj_anc.rootOf_eq, F.property.rootOf_eq_of_mem_roots hr, dist_self]
        rw [h0, zero_add] at hj_dist
        omega
      simp [p, hj_not]
  have hp_iter : ∀ x : Option V, ∃ k, p^[k] x = none := by
    rintro (_ | v)
    · exact ⟨0, rfl⟩
    · refine ⟨F.val.1.dist v (F.property.rootOf v) + 1, ?_⟩
      rw [Function.iterate_succ_apply', hp_step v _ le_rfl,
        F.property.iterate_forestParent_eq_rootOf v le_rfl]
      simp [p, F.property.rootOf_mem_roots v]
  have hgraph_eq : graphOfParentMap p = T := by
    ext (_ | x) (_ | y)
    · simp [T, p]
    · simp [T, p]
    · simp [T, p]
    · simp only [graphOfParentMap_adj, T, optionTreeOfForest_adj_some, ne_eq,
        Option.some.injEq, p]
      refine ⟨?_, fun hadj ↦ ⟨hadj.ne, ?_⟩⟩
      · rintro ⟨_, hx | hy⟩
        · split_ifs at hx with hxr
          cases hx; exact F.property.adj_forestParent_of_notMem_roots hxr
        · split_ifs at hy with hyr
          cases hy; exact (F.property.adj_forestParent_of_notMem_roots hyr).symm
      · have hroot := F.property.rootOf_eq_of_adj hadj
        have hstep : F.val.1.dist x (F.property.rootOf x) =
            F.val.1.dist y (F.property.rootOf x) + 1 ∨
            F.val.1.dist y (F.property.rootOf x) = F.val.1.dist x (F.property.rootOf x) + 1 := by
          simpa only [dist_comm] using
            F.property.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
              (F.property.rootOf x) hadj (F.property.reachable_rootOf x).symm
        rcases hstep with hx_gt | hy_gt
        · have hxr : x ∉ F.val.2 := fun hr ↦ by
            rw [F.property.rootOf_eq_of_mem_roots hr, dist_self] at hx_gt; omega
          have hpx := (F.property.forestParent_eq_iff x y).mpr
            (Or.inr ⟨fun h ↦ hxr (h ▸ F.property.rootOf_mem_roots x), hadj, by omega⟩)
          exact Or.inl (by simp [hxr, hpx])
        · have hyr : y ∉ F.val.2 := fun hr ↦ by
            rw [hroot, F.property.rootOf_eq_of_mem_roots hr, dist_self] at hy_gt; omega
          have hpy := (F.property.forestParent_eq_iff y x).mpr
            (Or.inr ⟨fun h ↦ hyr
                (h ▸ F.property.rootOf_mem_roots y), hadj.symm, by rw [← hroot]; omega⟩)
          exact Or.inr (by simp [hyr, hpy])
  have hpar_eq : hFT.forestParent = p := by
    have hfp : hFT.forestParent = hT.rootParent none := funext fun x ↦ by
      have hrx : hFT.rootOf x = none := Set.mem_singleton_iff.mp (hFT.rootOf_mem_roots x)
      exact (hFT.forestParent_eq_iff x _).mpr
        (hrx.symm ▸ (hT.rootParent_eq_iff none x _).mp rfl)
    rw [hfp]
    have happ := congrArg (rootedTreeEquivParentMap (none : Option V))
      (Subtype.ext hgraph_eq :
        (rootedTreeEquivParentMap (none : Option V)).symm ⟨p, hp_none, hp_iter⟩ = ⟨T, hT⟩)
    rw [Equiv.apply_symm_apply] at happ
    exact (congrArg Subtype.val happ).symm
  have hanc_none : ∀ k, p^[k] none = none := Function.iterate_fixed hp_none
  refine ⟨fun u v ↦ ?_, fun u h ↦ ((hFT.isChild_iff _ _).mp h).1 (Set.mem_singleton none),
    fun u v ↦ ?_, fun u h ↦ ?_⟩
  · simp only [IsRootedForest.isChild_iff, Set.mem_singleton_iff, Option.some_ne_none,
      not_false_eq_true, true_and, hpar_eq, p]
    split_ifs with hv
    · simp [hv]
    · simp [hv]
  · simp only [IsRootedForest.isAncestor_iff, hpar_eq]
    refine ⟨?_, fun hanc ↦ ?_⟩
    · rintro ⟨k, hk⟩; induction k generalizing v with
      | zero => exact ⟨0, Option.some.inj hk⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply] at hk; dsimp only [p] at hk
        split_ifs at hk with hv
        · rw [hanc_none k] at hk; cases hk
        · obtain ⟨m, hm⟩ := ih _ hk; exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
    · obtain ⟨hd_le, hit⟩ := ((F.property.isAncestor_iff u v).mpr hanc).iterate_dist_sub
      exact ⟨_, by rw [hp_step v _ (Nat.sub_le _ _), hit]⟩
  · obtain ⟨k, hk⟩ := (hFT.isAncestor_iff _ _).mp h
    rw [hpar_eq, hanc_none k] at hk; cases hk

private def optionFinEquiv {d : ℕ} (p : Fin (d + 1)) : Option (Fin d) ≃ Fin (d + 1) where
  toFun | none => p | some i => p.succAbove i
  invFun x := if h : x = p then none else some ((finSuccAboveEquiv p).symm ⟨x, h⟩)
  left_inv
    | none => by simp
    | some i => by
      simp only [p.succAbove_ne i, ↓reduceDIte]
      exact congrArg some ((finSuccAboveEquiv p).symm_apply_apply i)
  right_inv x := by
    by_cases h : x = p
    · subst h; simp
    · simp only [h, ↓reduceDIte]
      exact congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨x, h⟩)

@[simp] private lemma optionFinEquiv_none {d : ℕ} (p : Fin (d + 1)) :
    optionFinEquiv p none = p := rfl

@[simp] private lemma optionFinEquiv_some {d : ℕ} (p : Fin (d + 1)) (i : Fin d) :
    optionFinEquiv p (some i) = p.succAbove i := rfl

@[simp] private lemma optionFinEquiv_symm_self {d : ℕ} (p : Fin (d + 1)) :
    (optionFinEquiv p).symm p = none := by simp [optionFinEquiv]

@[simp] private lemma optionFinEquiv_symm_succAbove {d : ℕ} (p : Fin (d + 1)) (i : Fin d) :
    (optionFinEquiv p).symm (p.succAbove i) = some i :=
  (optionFinEquiv p).symm_apply_apply (some i)

@[simp] private lemma optionFinEquiv_symm_succ {d : ℕ} (i : Fin d) :
    (optionFinEquiv (0 : Fin (d + 1))).symm i.succ = some i := by
  rw [← Fin.succAbove_zero_apply]; exact optionFinEquiv_symm_succAbove 0 i

private lemma sum_option {M α : Type*} [AddCommMonoid M] [Fintype α] (f : Option α → M) :
    ∑ x : Option α, f x = f none + ∑ a : α, f (some a) := by
  classical
  have huniv : (Finset.univ : Finset (Option α)) =
      insert none (Finset.univ.map ⟨some, Option.some_injective α⟩) := by ext (_ | a) <;> simp
  rw [huniv, Finset.sum_insert (by simp), Finset.sum_map]; rfl

private noncomputable def childForest {d : ℕ} {T : SimpleGraph (Fin (d + 1))} (hT : T.IsTree)
    (p : Fin (d + 1)) : RF (Fin d) :=
  rootedForestEquivTreeOption.symm
    ⟨T.comap (optionFinEquiv p), isTree_comap_equiv (optionFinEquiv p) hT⟩

private lemma optionTreeOfForest_childForest {d : ℕ} {T : SimpleGraph (Fin (d + 1))}
    (hT : T.IsTree) (p : Fin (d + 1)) :
    optionTreeOfForest (childForest hT p).val.1 (childForest hT p).val.2 =
      T.comap (optionFinEquiv p) :=
  congrArg Subtype.val (rootedForestEquivTreeOption.apply_symm_apply
    ⟨T.comap (optionFinEquiv p), isTree_comap_equiv (optionFinEquiv p) hT⟩)

private lemma maj_zero_eq_childForest_maj {d : ℕ} {T : SimpleGraph (Fin (d + 1))}
    (hT : T.IsTree) :
    (hT.isRootedForest_singleton 0).maj = (childForest hT 0).property.maj := by
  let Fc := childForest hT 0
  let hT0 := hT.isRootedForest_singleton (0 : Fin (d + 1))
  let hFT := (isTree_optionTreeOfForest Fc.property).isRootedForest_singleton (none : Option
      (Fin d))
  let φ : optionTreeOfForest Fc.val.1 Fc.val.2 ≃g T :=
    ⟨optionFinEquiv 0, by intro a b; rw [optionTreeOfForest_childForest hT 0]; rfl⟩
  have hroots : ∀ x, φ x ∈ ({0} : Set (Fin (d + 1))) ↔ x ∈ ({none} : Set _) := fun x ↦ by
    change optionFinEquiv 0 x = optionFinEquiv 0 none ↔ x = none
    exact (optionFinEquiv 0).injective.eq_iff
  have hiso := isChild_and_isAncestor_iso hFT hT0 φ hroots
  have hca := optionTree_child_and_ancestor Fc
  have hL0 : hT0.leftHookLength 0 = 0 := by
    rw [hT0.leftHookLength_def]; convert Finset.sum_empty; ext v; simp
  let emb0 : Fin d ↪ Fin (d + 1) := ⟨(0 : Fin (d + 1)).succAbove, Fin.succAbove_right_injective⟩
  have hch_eq : ∀ i : Fin d, hT0.children ((0 : Fin (d + 1)).succAbove i) =
      (Fc.property.children i).map emb0 := by
    intro i; ext w
    simp only [IsRootedForest.mem_children, Finset.mem_map, emb0, Function.Embedding.coeFn_mk]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · cases hx : (optionFinEquiv 0).symm w with
      | none =>
        have hw0 : w = 0 := by simpa using congrArg (optionFinEquiv 0) hx
        subst hw0; exact (hca.2.1 i ((hiso.1 (some i) none).mp hw)).elim
      | some j =>
        have hwj : (0 : Fin (d + 1)).succAbove j = w := by
          simpa using (congrArg (optionFinEquiv 0) hx).symm
        subst hwj; exact ⟨j, (hca.1 i j).mp ((hiso.1 (some i) (some j)).mp hw), rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact (hiso.1 (some i) (some j)).mpr ((hca.1 i j).mpr hj)
  have hL_some : ∀ i : Fin d, hT0.leftHookLength ((0 : Fin (d + 1)).succAbove i) =
      Fc.property.leftHookLength i := fun i ↦ by
    rw [hT0.leftHookLength_def, Fc.property.leftHookLength_def, hch_eq i,
      Finset.filter_map, Finset.sum_map]
    refine Finset.sum_congr ?_ fun j _ ↦ ?_
    · ext j
      simp only [Finset.mem_filter, Function.comp_apply, emb0, Function.Embedding.coeFn_mk]
      exact and_congr_right fun _ ↦ Fin.succAbove_lt_succAbove_iff
    · exact (hFT.hookLength_iso hT0 φ hroots (some j)).trans
        (Fc.property.hookLength_optionTree_some j)
  rw [IsRootedForest.maj_def, ← Equiv.sum_comp (optionFinEquiv 0), sum_option,
    optionFinEquiv_none, hL0, zero_add, IsRootedForest.maj_def]
  exact Finset.sum_congr rfl fun i _ ↦ hL_some i

private lemma inv_eq_add_childForest_inv {d : ℕ} {T : SimpleGraph (Fin (d + 1))}
    (hT : T.IsTree) (p : Fin (d + 1)) :
    (hT.isRootedForest_singleton p).inv = p.val + (childForest hT p).property.inv := by
  let Fc := childForest hT p
  let hTp := hT.isRootedForest_singleton p
  let hFT := (isTree_optionTreeOfForest Fc.property).isRootedForest_singleton (none : Option
      (Fin d))
  let φ : optionTreeOfForest Fc.val.1 Fc.val.2 ≃g T :=
    ⟨optionFinEquiv p, by intro a b; rw [optionTreeOfForest_childForest hT p]; rfl⟩
  have hroots : ∀ x, φ x ∈ ({p} : Set (Fin (d + 1))) ↔ x ∈ ({none} : Set _) := fun x ↦ by
    change optionFinEquiv p x = optionFinEquiv p none ↔ x = none
    exact (optionFinEquiv p).injective.eq_iff
  have hiso := isChild_and_isAncestor_iso hFT hTp φ hroots
  have hca := optionTree_child_and_ancestor Fc
  have hinv_p : hTp.vertexInv p = p.val := by
    rw [hTp.vertexInv_def]
    have hhk : hTp.hook p = Finset.univ := by
      ext v; simp only [IsRootedForest.mem_hook, Finset.mem_univ, iff_true]
      exact (hTp.isAncestor_of_mem_roots_iff (Set.mem_singleton p) v).mpr
        (Set.mem_singleton_iff.mp (hTp.rootOf_mem_roots v))
    rw [hhk, ← Fintype.card_fin p.val, ← Finset.card_univ]
    exact (Finset.card_bij (fun (i : Fin p.val) _ ↦ (⟨i.val, Nat.lt_trans i.isLt p.isLt⟩ : Fin
        (d + 1)))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun v hv ↦ ⟨⟨v.val, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)).symm
  let embp : Fin d ↪ Fin (d + 1) := ⟨p.succAbove, Fin.succAbove_right_injective⟩
  have hhk_eq : ∀ i : Fin d, hTp.hook (p.succAbove i) = (Fc.property.hook i).map embp := by
    intro i; ext w
    simp only [IsRootedForest.mem_hook, Finset.mem_map, embp, Function.Embedding.coeFn_mk]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · cases hx : (optionFinEquiv p).symm w with
      | none =>
        have hwp : w = p := by simpa using congrArg (optionFinEquiv p) hx
        subst hwp; exact (hca.2.2.2 i ((hiso.2 (some i) none).mp hw)).elim
      | some j =>
        have hwj : p.succAbove j = w := by simpa using (congrArg (optionFinEquiv p) hx).symm
        subst hwj; exact ⟨j, (hca.2.2.1 i j).mp ((hiso.2 (some i) (some j)).mp hw), rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact (hiso.2 (some i) (some j)).mpr ((hca.2.2.1 i j).mpr hj)
  have hinv_some : ∀ i : Fin d, hTp.vertexInv (p.succAbove i) = Fc.property.vertexInv i :=
      fun i ↦ by
    rw [hTp.vertexInv_def, Fc.property.vertexInv_def, hhk_eq i, Finset.filter_map, Finset.card_map]
    congr 1; ext j
    simp only [Finset.mem_filter, Function.comp_apply, embp, Function.Embedding.coeFn_mk]
    exact and_congr_right fun _ ↦ Fin.succAbove_lt_succAbove_iff
  rw [IsRootedForest.inv_def, ← Equiv.sum_comp (optionFinEquiv p), sum_option,
    optionFinEquiv_none, hinv_p, IsRootedForest.inv_def]
  exact congrArg (p.val + ·) (Finset.sum_congr rfl fun i _ ↦ hinv_some i)

end RootRemoval

/-! ### 3. Clopen Forest Restrictions and Component Splicing -/

section ClopenRestriction

private lemma walk_mem_of_clopen {α : Type*} {G : SimpleGraph α} {U : Finset α}
    (hU : ∀ ⦃u v⦄, G.Adj u v → (u ∈ U ↔ v ∈ U)) :
    ∀ {a b : α} (w : G.Walk a b), a ∈ U → ∀ z ∈ w.support, z ∈ U
  | _, _, .nil, ha, z, hz => by
    simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | _, _, .cons hxy rest, ha, z, hz => by
    rcases List.mem_cons.mp (Walk.support_cons hxy rest ▸ hz) with rfl | hz'
    · exact ha
    · exact walk_mem_of_clopen hU rest ((hU hxy).mp ha) z hz'

private def liftWalkClopen {α : Type*} [LinearOrder α] {G : SimpleGraph α} {U : Finset α}
    (hU : ∀ ⦃u v⦄, G.Adj u v → (u ∈ U ↔ v ∈ U)) {k : ℕ} (eU : Fin k ≃o U) :
    ∀ {a b : α} (_ : G.Walk a b) (ha : a ∈ U) (hb : b ∈ U),
      (G.comap (Subtype.val ∘ eU)).Walk (eU.symm ⟨a, ha⟩) (eU.symm ⟨b, hb⟩)
  | _, _, .nil, _, _ => Walk.nil
  | _, _, .cons (v := y) hxy rest, ha, hb =>
    have hy : y ∈ U := (hU hxy).mp ha
    have hadj : (G.comap (Subtype.val ∘ eU)).Adj (eU.symm ⟨_, ha⟩) (eU.symm ⟨y, hy⟩) := by
      change G.Adj (eU (eU.symm ⟨_, ha⟩)).val (eU (eU.symm ⟨y, hy⟩)).val; simpa using hxy
    Walk.cons hadj (liftWalkClopen hU eU rest hy hb)

private lemma length_liftWalkClopen {α : Type*} [LinearOrder α] {G : SimpleGraph α} {U : Finset α}
    (hU : ∀ ⦃u v⦄, G.Adj u v → (u ∈ U ↔ v ∈ U)) {k : ℕ} (eU : Fin k ≃o U) :
    ∀ {a b : α} (w : G.Walk a b) (ha : a ∈ U) (hb : b ∈ U),
      (liftWalkClopen hU eU w ha hb).length = w.length
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ rest, _, hb => by simp [liftWalkClopen, length_liftWalkClopen hU eU rest _ hb]

private lemma reachable_and_dist_clopen {α : Type*} [LinearOrder α] {G : SimpleGraph α}
    {U : Finset α} (hU : ∀ ⦃u v⦄, G.Adj u v → (u ∈ U ↔ v ∈ U)) {k : ℕ} (eU : Fin k ≃o U)
    (x y : Fin k) :
    ((G.comap (Subtype.val ∘ eU)).Reachable x y ↔ G.Reachable (eU x).val (eU y).val) ∧
      (G.comap (Subtype.val ∘ eU)).dist x y = G.dist (eU x).val (eU y).val := by
  let emb : G.comap (Subtype.val ∘ eU) →g G := ⟨Subtype.val ∘ eU, fun h ↦ h⟩
  have hreach : (G.comap (Subtype.val ∘ eU)).Reachable x y ↔ G.Reachable (eU x).val (eU y).val :=
    ⟨fun h ↦ h.map emb, fun ⟨w⟩ ↦ ((liftWalkClopen hU eU w (eU x).property (eU y).property).copy
      (eU.symm_apply_apply x) (eU.symm_apply_apply y)).reachable⟩
  refine ⟨hreach, ?_⟩
  by_cases hr : G.Reachable (eU x).val (eU y).val
  · apply le_antisymm
    · obtain ⟨w, _, hw⟩ := hr.exists_path_of_dist
      have hd := (G.comap (Subtype.val ∘ eU)).dist_le
        ((liftWalkClopen hU eU w (eU x).property (eU y).property).copy
          (eU.symm_apply_apply x) (eU.symm_apply_apply y))
      rwa [Walk.length_copy, length_liftWalkClopen hU eU w, hw] at hd
    · obtain ⟨w, _, hw⟩ := (hreach.mpr hr).exists_path_of_dist
      have hd := G.dist_le (w.map emb); rwa [Walk.length_map, hw] at hd
  · rw [dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr (mt hreach.mp hr)),
      dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr)]

private noncomputable def restrictClopen {α : Type*} [LinearOrder α] (F : RF α) {U : Finset α}
    (hU : ∀ ⦃u v⦄, F.val.1.Adj u v → (u ∈ U ↔ v ∈ U)) {k : ℕ} (eU : Fin k ≃o U) : RF (Fin k) :=
  ⟨(F.val.1.comap (Subtype.val ∘ eU), (Subtype.val ∘ eU) ⁻¹' F.val.2), by
    have hinj : Function.Injective (Subtype.val ∘ eU) := Subtype.val_injective.comp eU.injective
    refine ⟨F.property.isAcyclic.of_comap ⟨Subtype.val ∘ eU, hinj⟩, fun c ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    obtain ⟨w⟩ := F.property.reachable_rootOf (eU x).val
    have hrU : F.property.rootOf (eU x).val ∈ U :=
        walk_mem_of_clopen hU w (eU x).property _ w.end_mem_support
    let rx : Fin k := eU.symm ⟨F.property.rootOf (eU x).val, hrU⟩
    have hrx_val : (eU rx).val = F.property.rootOf (eU x).val :=
        congrArg Subtype.val (eU.apply_symm_apply _)
    have hrx_reach : (F.val.1.comap (Subtype.val ∘ eU)).Reachable rx x := by
      rw [(reachable_and_dist_clopen hU eU rx x).1, hrx_val]
      exact (F.property.reachable_rootOf (eU x).val).symm
    refine ⟨rx, ⟨?_, ConnectedComponent.sound hrx_reach⟩,
      fun y ⟨hy_mem, hy_cc⟩ ↦ hinj ?_⟩
    · change (eU rx).val ∈ F.val.2; rw [hrx_val]; exact F.property.rootOf_mem_roots _
    · have hy_reach := (reachable_and_dist_clopen hU eU y x).1.mp (ConnectedComponent.exact hy_cc)
      exact ((F.property.existsUnique_root (F.val.1.connectedComponentMk
          (eU x).val)).choose_spec.2 (eU y).val
        ⟨hy_mem, ConnectedComponent.sound hy_reach⟩).trans hrx_val.symm⟩

private lemma restrictClopen_stats {α : Type*} [Fintype α] [LinearOrder α] (F : RF α)
    {U : Finset α} (hU : ∀ ⦃u v⦄, F.val.1.Adj u v → (u ∈ U ↔ v ∈ U)) {k : ℕ} (eU : Fin k ≃o U) :
    (∑ u ∈ U, F.property.leftHookLength u = (restrictClopen F hU eU).property.maj) ∧
      (∑ u ∈ U, F.property.vertexInv u = (restrictClopen F hU eU).property.inv) := by
  let FU := restrictClopen F hU eU
  have hinj : Function.Injective (Subtype.val ∘ eU) := Subtype.val_injective.comp eU.injective
  let emb : Fin k ↪ α := ⟨Subtype.val ∘ eU, hinj⟩
  have hrootOf : ∀ x : Fin k, (eU (FU.property.rootOf x)).val = F.property.rootOf (eU x).val :=
      fun x ↦
    (F.property.existsUnique_root (F.val.1.connectedComponentMk (eU x).val)).choose_spec.2
      (eU (FU.property.rootOf x)).val ⟨FU.property.rootOf_mem_roots x, ConnectedComponent.sound
        ((reachable_and_dist_clopen hU eU _ x).1.mp (FU.property.reachable_rootOf x).symm)⟩
  have hpar : ∀ x : Fin k, (eU (FU.property.forestParent x)).val =
      F.property.forestParent (eU x).val := fun x ↦ by
    by_cases hx : x ∈ FU.val.2
    · have hxF : (eU x).val ∈ F.val.2 := hx
      rw [FU.property.forestParent_of_mem_roots hx, F.property.forestParent_of_mem_roots hxF]
    · have hxF : (eU x).val ∉ F.val.2 := hx
      symm
      refine (F.property.forestParent_eq_iff (eU x).val (eU (FU.property.forestParent x)).val).mpr
        (Or.inr ⟨fun h ↦ hxF (h ▸ F.property.rootOf_mem_roots _),
          FU.property.adj_forestParent_of_notMem_roots hx, ?_⟩)
      rw [← hrootOf x, ← (reachable_and_dist_clopen hU eU _ _).2,
        ← (reachable_and_dist_clopen hU eU _ _).2]
      have hd : (F.val.1.comap (Subtype.val ∘ eU)).dist (FU.property.forestParent x)
          (FU.property.rootOf x) + 1 =
          (F.val.1.comap (Subtype.val ∘ eU)).dist x (FU.property.rootOf x) :=
        FU.property.dist_forestParent_add_one hx
      omega
  have hiter : ∀ m x, (eU ((FU.property.forestParent)^[m] x)).val =
      (F.property.forestParent)^[m] (eU x).val := by
    intro m x; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hpar, ih]
  have hchild_iff : ∀ x y, F.property.IsChild (eU x).val (eU y).val ↔ FU.property.IsChild x y :=
      fun x y ↦ by
    simp only [IsRootedForest.isChild_iff]; refine and_congr Iff.rfl ?_
    rw [← hpar y]; exact ⟨fun h ↦ hinj h, congrArg (Subtype.val ∘ eU)⟩
  have hanc_iff : ∀ x y, F.property.IsAncestor (eU x).val (eU y).val ↔
      FU.property.IsAncestor x y := fun x y ↦ by
    simp only [IsRootedForest.isAncestor_iff]; refine exists_congr fun m ↦ ?_
    rw [← hiter m y]; exact ⟨fun h ↦ hinj h, congrArg (Subtype.val ∘ eU)⟩
  have hch_eq : ∀ x, F.property.children (eU x).val = (FU.property.children x).map emb := fun x ↦ by
    ext v; simp only [IsRootedForest.mem_children, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk, Function.comp_apply]
    refine ⟨fun hv ↦ ?_, fun ⟨y, hy, hvy⟩ ↦ hvy ▸ (hchild_iff x y).mpr hy⟩
    have hvU : v ∈ U := (hU hv.adj).mp (eU x).property
    exact ⟨eU.symm ⟨v, hvU⟩, (hchild_iff x _).mp (by simpa using hv),
      congrArg Subtype.val (eU.apply_symm_apply ⟨v, hvU⟩)⟩
  have hhk_eq : ∀ x, F.property.hook (eU x).val = (FU.property.hook x).map emb := fun x ↦ by
    ext v; simp only [IsRootedForest.mem_hook, Finset.mem_map, emb, Function.Embedding.coeFn_mk,
      Function.comp_apply]
    refine ⟨fun hv ↦ ?_, fun ⟨y, hy, hvy⟩ ↦ hvy ▸ (hanc_iff x y).mpr hy⟩
    obtain ⟨w⟩ := (F.property.reachable_rootOf (eU x).val).trans
      (hv.rootOf_eq ▸ (F.property.reachable_rootOf v).symm)
    have hvU : v ∈ U := walk_mem_of_clopen hU w (eU x).property v w.end_mem_support
    exact ⟨eU.symm ⟨v, hvU⟩, (hanc_iff x _).mp (by simpa using hv),
      congrArg Subtype.val (eU.apply_symm_apply ⟨v, hvU⟩)⟩
  have hL : ∀ x, F.property.leftHookLength (eU x).val = FU.property.leftHookLength x := fun x ↦ by
    rw [IsRootedForest.leftHookLength_def, IsRootedForest.leftHookLength_def, hch_eq x,
      Finset.filter_map, Finset.sum_map]
    refine Finset.sum_congr ?_ fun y _ ↦ ?_
    · ext y; simp only [Finset.mem_filter, Function.comp_apply, emb, Function.Embedding.coeFn_mk]
      exact and_congr_right fun _ ↦ eU.lt_iff_lt
    · rw [IsRootedForest.hookLength_def, IsRootedForest.hookLength_def]
      change (F.property.hook (eU y).val).card = (FU.property.hook y).card
      rw [hhk_eq y, Finset.card_map]
  have hinv : ∀ x, F.property.vertexInv (eU x).val = FU.property.vertexInv x := fun x ↦ by
    rw [IsRootedForest.vertexInv_def, IsRootedForest.vertexInv_def, hhk_eq x, Finset.filter_map,
      Finset.card_map]
    congr 1; ext y; simp only [Finset.mem_filter, Function.comp_apply, emb,
      Function.Embedding.coeFn_mk]
    exact and_congr_right fun _ ↦ eU.lt_iff_lt
  have hsum_U : ∀ g : α → ℕ, ∑ u ∈ U, g u = ∑ x : Fin k, g (eU x).val := fun g ↦ by
    rw [← Finset.sum_coe_sort U]; exact (Equiv.sum_comp eU.toEquiv (fun s : U ↦ g s.val)).symm
  exact ⟨by rw [hsum_U, IsRootedForest.maj_def]; exact Finset.sum_congr rfl fun x _ ↦ hL x,
    by rw [hsum_U, IsRootedForest.inv_def]; exact Finset.sum_congr rfl fun x _ ↦ hinv x⟩

private lemma isTree_and_singleton_restrictClopen {m d : ℕ} (F : RF (Fin (m + 1)))
    {S : Finset (Fin (m + 1))} (hS : ∀ x, x ∈ S ↔ F.val.1.Reachable 0 x)
    (eS : Fin (d + 1) ≃o S) :
    have hcl : ∀ ⦃u v⦄, F.val.1.Adj u v → (u ∈ S ↔ v ∈ S) := fun _ _ hadj ↦ by
      rw [hS, hS]; exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
    (restrictClopen F hcl eS).val.1.IsTree ∧
      (restrictClopen F hcl eS).val.2 = {(restrictClopen F hcl eS).property.rootOf 0} := by
  have hcl : ∀ ⦃u v⦄, F.val.1.Adj u v → (u ∈ S ↔ v ∈ S) := fun _ _ hadj ↦ by
    rw [hS, hS]; exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
  let FS := restrictClopen F hcl eS
  have hconn : FS.val.1.Connected := Connected.mk fun x y ↦
    (reachable_and_dist_clopen hcl eS x y).1.mpr
      (((hS (eS x).val).mp (eS x).property).symm.trans ((hS (eS y).val).mp (eS y).property))
  refine ⟨⟨hconn, FS.property.isAcyclic⟩, ?_⟩
  ext x; simp only [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ FS.property.rootOf_mem_roots 0⟩
  have hcc : FS.val.1.connectedComponentMk x = FS.val.1.connectedComponentMk 0 :=
    ConnectedComponent.sound (hconn x 0)
  exact (FS.property.existsUnique_root (FS.val.1.connectedComponentMk 0)).unique ⟨hx, hcc⟩
    ⟨FS.property.rootOf_mem_roots 0, FS.property.connectedComponentMk_rootOf 0⟩

private def complSubtypeEquiv {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    ↥(Sᶜ : Finset α) ≃ {a : α // a ∉ S} :=
  ⟨fun x ↦ ⟨x.val, Finset.mem_compl.mp x.property⟩, fun x ↦ ⟨x.val, Finset.mem_compl.mpr
      x.property⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private def splicePerm {α : Type*} [Fintype α] [LinearOrder α] {S : Finset α} {k₁ k₂ : ℕ}
    (eS : Fin k₁ ≃o S) (eSc : Fin k₂ ≃o (Sᶜ : Finset α))
    (π₁ : Equiv.Perm (Fin k₁)) (π₂ : Equiv.Perm (Fin k₂)) : Equiv.Perm α :=
  Equiv.Perm.subtypeCongr (eS.toEquiv.symm.trans (π₁.trans eS.toEquiv))
    ((eSc.toEquiv.trans (complSubtypeEquiv S)).symm.trans
      (π₂.trans (eSc.toEquiv.trans (complSubtypeEquiv S))))

private lemma splicePerm_symm {α : Type*} [Fintype α] [LinearOrder α] {S : Finset α} {k₁ k₂ : ℕ}
    (eS : Fin k₁ ≃o S) (eSc : Fin k₂ ≃o (Sᶜ : Finset α))
    (π₁ : Equiv.Perm (Fin k₁)) (π₂ : Equiv.Perm (Fin k₂)) :
    (splicePerm eS eSc π₁ π₂).symm = splicePerm eS eSc π₁.symm π₂.symm := by
  dsimp only [splicePerm]; rw [Equiv.Perm.subtypeCongr.symm]; rfl

private lemma splicePerm_apply_eS {α : Type*} [Fintype α] [LinearOrder α] {S : Finset α}
    {k₁ k₂ : ℕ} (eS : Fin k₁ ≃o S) (eSc : Fin k₂ ≃o (Sᶜ : Finset α))
    (π₁ : Equiv.Perm (Fin k₁)) (π₂ : Equiv.Perm (Fin k₂)) (i : Fin k₁) :
    splicePerm eS eSc π₁ π₂ (eS i).val = (eS (π₁ i)).val := by
  simp [splicePerm, (eS i).property]

private lemma splicePerm_apply_eSc {α : Type*} [Fintype α] [LinearOrder α] {S : Finset α}
    {k₁ k₂ : ℕ} (eS : Fin k₁ ≃o S) (eSc : Fin k₂ ≃o (Sᶜ : Finset α))
    (π₁ : Equiv.Perm (Fin k₁)) (π₂ : Equiv.Perm (Fin k₂)) (j : Fin k₂) :
    splicePerm eS eSc π₁ π₂ (eSc j).val = (eSc (π₂ j)).val := by
  have hnot : (eSc j).val ∉ S := Finset.mem_compl.mp (eSc j).property
  simp [splicePerm, hnot, complSubtypeEquiv]

private lemma splicePerm_mem_iff {α : Type*} [Fintype α] [LinearOrder α] {S : Finset α}
    {k₁ k₂ : ℕ} (eS : Fin k₁ ≃o S) (eSc : Fin k₂ ≃o (Sᶜ : Finset α))
    (π₁ : Equiv.Perm (Fin k₁)) (π₂ : Equiv.Perm (Fin k₂)) (x : α) :
    splicePerm eS eSc π₁ π₂ x ∈ S ↔ x ∈ S := by
  by_cases hx : x ∈ S
  · simp [splicePerm, hx]
  · simp only [splicePerm, Equiv.Perm.subtypeCongr.apply, hx, ↓reduceDIte, iff_false]
    exact Finset.mem_compl.mp (eSc _).property

end ClopenRestriction

/-! ### 4. Recursive Bijection on `Fin n`, General Vertex Types, and Decorated Forests -/

section Bijection

private noncomputable def fwdTreePerm {d : ℕ} (rec : RF (Fin d) → Equiv.Perm (Fin d))
    {T : SimpleGraph (Fin (d + 1))} (hT : T.IsTree) (r : Fin (d + 1)) :
    Equiv.Perm (Fin (d + 1)) :=
  let rot := finRotate (d + 1)
  ((rot ^ r.val).symm).trans (((optionFinEquiv 0).symm).trans
    ((Equiv.optionCongr (rec (childForest (isTree_comap_equiv (rot ^ r.val) hT) 0))).trans
      (optionFinEquiv r)))

private noncomputable def bwdTreePerm {d : ℕ} (rec : RF (Fin d) → Equiv.Perm (Fin d))
    {T' : SimpleGraph (Fin (d + 1))} (hT' : T'.IsTree) (r : Fin (d + 1)) :
    Equiv.Perm (Fin (d + 1)) :=
  ((optionFinEquiv r).symm).trans ((Equiv.optionCongr (rec (childForest hT' r))).trans
    ((optionFinEquiv 0).trans (finRotate (d + 1) ^ r.val)))

private lemma fwdTreePerm_root {d : ℕ} (rec : RF (Fin d) → Equiv.Perm (Fin d))
    {T : SimpleGraph (Fin (d + 1))} (hT : T.IsTree) (r : Fin (d + 1)) :
    fwdTreePerm rec hT r r = r := by
  have h0 : (finRotate (d + 1) ^ r.val).symm r = 0 :=
    (finRotate (d + 1) ^ r.val).injective (by simp [finRotate_pow_zero r.isLt])
  simp [fwdTreePerm, h0]

private lemma bwdTreePerm_root {d : ℕ} (rec : RF (Fin d) → Equiv.Perm (Fin d))
    {T' : SimpleGraph (Fin (d + 1))} (hT' : T'.IsTree) (r : Fin (d + 1)) :
    bwdTreePerm rec hT' r r = r := by
  simp [bwdTreePerm, finRotate_pow_zero r.isLt]

private lemma childForest_after_fwdTreePerm {d : ℕ} (rec : RF (Fin d) → Equiv.Perm (Fin d))
    {T : SimpleGraph (Fin (d + 1))} (hT : T.IsTree) (r : Fin (d + 1)) :
    let π := fwdTreePerm rec hT r
    let hT₀ := isTree_comap_equiv (finRotate (d + 1) ^ r.val) hT
    childForest (isTree_comap_equiv π.symm hT) r =
      transportRF (rec (childForest hT₀ 0)) (childForest hT₀ 0) := by
  intro π hT₀; let rot := finRotate (d + 1); let πc := rec (childForest hT₀ 0)
  have hsymm_r : π.symm r = (rot ^ r.val) 0 := by
    change (rot ^ r.val) (optionFinEquiv 0 ((Equiv.optionCongr πc).symm
      ((optionFinEquiv r).symm r))) = (rot ^ r.val) 0
    rw [optionFinEquiv_symm_self, ← Equiv.optionCongr_symm]; rfl
  have hsymm_s : ∀ a : Fin d,
      π.symm (r.succAbove a) = (rot ^ r.val) ((0 : Fin (d + 1)).succAbove (πc.symm a)) := fun a ↦ by
    change (rot ^ r.val) (optionFinEquiv 0 ((Equiv.optionCongr πc).symm
      ((optionFinEquiv r).symm (r.succAbove a)))) = _
    rw [optionFinEquiv_symm_succAbove, ← Equiv.optionCongr_symm]; rfl
  apply Subtype.ext; apply Prod.ext
  · ext a b
    change T.Adj (π.symm (r.succAbove a)) (π.symm (r.succAbove b)) ↔
      T.Adj ((rot ^ r.val) ((0 : Fin (d + 1)).succAbove (πc.symm a)))
        ((rot ^ r.val) ((0 : Fin (d + 1)).succAbove (πc.symm b)))
    rw [hsymm_s a, hsymm_s b]
  · ext a
    change T.Adj (π.symm r) (π.symm (r.succAbove a)) ↔
      T.Adj ((rot ^ r.val) 0) ((rot ^ r.val) ((0 : Fin (d + 1)).succAbove (πc.symm a)))
    rw [hsymm_r, hsymm_s a]

private lemma childForest_after_bwdTreePerm {d : ℕ} (rec : RF (Fin d) → Equiv.Perm (Fin d))
    {T' : SimpleGraph (Fin (d + 1))} (hT' : T'.IsTree) (r : Fin (d + 1)) :
    let τ := bwdTreePerm rec hT' r
    let hT := isTree_comap_equiv τ.symm hT'
    childForest (isTree_comap_equiv (finRotate (d + 1) ^ r.val) hT) 0 =
      transportRF (rec (childForest hT' r)) (childForest hT' r) := by
  intro τ hT; let rot := finRotate (d + 1); let τc := rec (childForest hT' r)
  have hsymm_0 : τ.symm ((rot ^ r.val) 0) = r := by
    change optionFinEquiv r ((Equiv.optionCongr τc).symm
      ((optionFinEquiv 0).symm ((rot ^ r.val).symm ((rot ^ r.val) 0)))) = r
    rw [Equiv.symm_apply_apply, optionFinEquiv_symm_self, ← Equiv.optionCongr_symm]; rfl
  have hsymm_s : ∀ a : Fin d,
      τ.symm ((rot ^ r.val) ((0 : Fin (d + 1)).succAbove a)) = r.succAbove (τc.symm a) := fun a ↦ by
    change optionFinEquiv r ((Equiv.optionCongr τc).symm
      ((optionFinEquiv 0).symm
        ((rot ^ r.val).symm ((rot ^ r.val) ((0 : Fin (d + 1)).succAbove a))))) =
      r.succAbove (τc.symm a)
    rw [Equiv.symm_apply_apply, optionFinEquiv_symm_succAbove, ← Equiv.optionCongr_symm]; rfl
  apply Subtype.ext; apply Prod.ext
  · ext a b
    change T'.Adj (τ.symm ((rot ^ r.val) ((0 : Fin (d + 1)).succAbove a)))
        (τ.symm ((rot ^ r.val) ((0 : Fin (d + 1)).succAbove b))) ↔
      T'.Adj (r.succAbove (τc.symm a)) (r.succAbove (τc.symm b))
    rw [hsymm_s a, hsymm_s b]
  · ext a
    change T'.Adj (τ.symm ((rot ^ r.val) 0))
        (τ.symm ((rot ^ r.val) ((0 : Fin (d + 1)).succAbove a))) ↔
      T'.Adj r (r.succAbove (τc.symm a))
    rw [hsymm_0, hsymm_s a]

private noncomputable def stepPerm (isFwd : Bool) {m : ℕ}
    (rec : ∀ k < m + 1, RF (Fin k) → Equiv.Perm (Fin k))
    (F : RF (Fin (m + 1))) (S : Finset (Fin (m + 1)))
    (hS : ∀ x, x ∈ S ↔ F.val.1.Reachable 0 x) : Equiv.Perm (Fin (m + 1)) :=
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, (hS 0).mpr (Reachable.refl 0)⟩
  have hle : S.card ≤ m + 1 := by simpa using Finset.card_le_univ S
  let d := S.card - 1
  have hd : S.card = d + 1 := (Nat.sub_add_cancel hpos).symm
  have hd_lt : d < m + 1 := by omega
  have hSc_lt : Sᶜ.card < m + 1 := by
    have := Finset.card_add_card_compl S; simp only [Fintype.card_fin] at this; omega
  let eS : Fin (d + 1) ≃o S := S.orderIsoOfFin hd
  let eSc : Fin Sᶜ.card ≃o (Sᶜ : Finset (Fin (m + 1))) := Sᶜ.orderIsoOfFin rfl
  have hclS : ∀ ⦃u v⦄, F.val.1.Adj u v → (u ∈ S ↔ v ∈ S) := fun _ _ hadj ↦ by
    rw [hS, hS]; exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
  have hclSc : ∀ ⦃u v⦄, F.val.1.Adj u v → (u ∈ Sᶜ ↔ v ∈ Sᶜ) := fun _ _ hadj ↦ by
    simp only [Finset.mem_compl, hclS hadj]
  let hTS := (isTree_and_singleton_restrictClopen F hS eS).1
  let rS := (restrictClopen F hclS eS).property.rootOf 0
  let σ₁ := if isFwd then fwdTreePerm (rec d hd_lt) hTS rS else bwdTreePerm (rec d hd_lt) hTS rS
  splicePerm eS eSc σ₁ (rec Sᶜ.card hSc_lt (restrictClopen F hclSc eSc))

private lemma stepPerm_congr_set (b : Bool) {m : ℕ}
    (rec : ∀ k < m + 1, RF (Fin k) → Equiv.Perm (Fin k))
    (F : RF (Fin (m + 1))) {S₁ S₂ : Finset (Fin (m + 1))} (h : S₁ = S₂)
    (h₁ : ∀ x, x ∈ S₁ ↔ F.val.1.Reachable 0 x) (h₂ : ∀ x, x ∈ S₂ ↔ F.val.1.Reachable 0 x) :
    stepPerm b rec F S₁ h₁ = stepPerm b rec F S₂ h₂ := by subst h; rfl

private noncomputable def finFwdPerm : ∀ (n : ℕ), RF (Fin n) → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl (Fin 0)
  | m + 1, F => by
    classical
    exact stepPerm true (fun k _ ↦ finFwdPerm k) F
      (Finset.univ.filter (F.val.1.Reachable 0)) (by simp)
termination_by n _ => n

private noncomputable def finBwdPerm : ∀ (n : ℕ), RF (Fin n) → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl (Fin 0)
  | m + 1, F => by
    classical
    exact stepPerm false (fun k _ ↦ finBwdPerm k) F
      (Finset.univ.filter (F.val.1.Reachable 0)) (by simp)
termination_by n _ => n

private lemma splice_transport_props {m d : ℕ} (F : RF (Fin (m + 1)))
    {S : Finset (Fin (m + 1))} (hS : ∀ x, x ∈ S ↔ F.val.1.Reachable 0 x)
    (eS : Fin (d + 1) ≃o S) (eSc : Fin Sᶜ.card ≃o (Sᶜ : Finset (Fin (m + 1))))
    (π₁ : Equiv.Perm (Fin (d + 1))) (π₂ : Equiv.Perm (Fin Sᶜ.card)) :
    let π := splicePerm eS eSc π₁ π₂
    let F' := transportRF π F
    have hclS : ∀ ⦃u v⦄, F.val.1.Adj u v → (u ∈ S ↔ v ∈ S) := fun _ _ hadj ↦ by
      rw [hS, hS]; exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
    have hclSc : ∀ ⦃u v⦄, F.val.1.Adj u v → (u ∈ Sᶜ ↔ v ∈ Sᶜ) := fun _ _ hadj ↦ by
      simp only [Finset.mem_compl, hclS hadj]
    (∀ x, x ∈ S ↔ F'.val.1.Reachable 0 x) ∧
      (∀ (hclS' : ∀ ⦃u v⦄, F'.val.1.Adj u v → (u ∈ S ↔ v ∈ S)),
        restrictClopen F' hclS' eS = transportRF π₁ (restrictClopen F hclS eS)) ∧
      (∀ (hclSc' : ∀ ⦃u v⦄, F'.val.1.Adj u v → (u ∈ Sᶜ ↔ v ∈ Sᶜ)),
        restrictClopen F' hclSc' eSc = transportRF π₂ (restrictClopen F hclSc eSc)) := by
  intro π F' hclS hclSc
  have hsymm : π.symm = splicePerm eS eSc π₁.symm π₂.symm := splicePerm_symm eS eSc π₁ π₂
  have hmem_symm : ∀ x, π.symm x ∈ S ↔ x ∈ S := fun x ↦ by
    rw [hsymm]; exact splicePerm_mem_iff eS eSc π₁.symm π₂.symm x
  have hreach0 : F.val.1.Reachable 0 (π.symm 0) :=
    (hS _).mp ((hmem_symm 0).mpr ((hS 0).mpr (Reachable.refl 0)))
  have hS' : ∀ x, x ∈ S ↔ F'.val.1.Reachable 0 x := fun x ↦ by
    have hiso_r : F'.val.1.Reachable 0 x ↔ F.val.1.Reachable (π.symm 0) (π.symm x) :=
      ⟨fun h ↦ h.map (comapIso π.symm F.val.1).toHom,
        fun h ↦ by
          have hm := h.map (comapIso π.symm F.val.1).symm.toHom
          change F'.val.1.Reachable (π (π.symm 0)) (π (π.symm x)) at hm; simpa using hm⟩
    rw [hiso_r, ← hmem_symm x, hS (π.symm x)]
    exact ⟨fun h ↦ hreach0.symm.trans h, fun h ↦ hreach0.trans h⟩
  refine ⟨hS', fun _ ↦ Subtype.ext (Prod.ext ?_ ?_), fun _ ↦ Subtype.ext (Prod.ext ?_ ?_)⟩
  · ext a b; change F.val.1.Adj (π.symm (eS a).val) (π.symm (eS b).val) ↔ _
    rw [hsymm, splicePerm_apply_eS, splicePerm_apply_eS]; rfl
  · ext a; change π.symm (eS a).val ∈ F.val.2 ↔ _; rw [hsymm, splicePerm_apply_eS]; rfl
  · ext a b; change F.val.1.Adj (π.symm (eSc a).val) (π.symm (eSc b).val) ↔ _
    rw [hsymm, splicePerm_apply_eSc, splicePerm_apply_eSc]; rfl
  · ext a; change π.symm (eSc a).val ∈ F.val.2 ↔ _; rw [hsymm, splicePerm_apply_eSc]; rfl

private lemma childForest_congr {d : ℕ} {T₁ T₂ : SimpleGraph (Fin (d + 1))}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (h : T₁ = T₂) (p : Fin (d + 1)) :
    childForest hT₁ p = childForest hT₂ p := by
  subst h; rfl

private lemma stepPerm_roundtrip (isFwd : Bool) {m : ℕ}
    (recA recB : ∀ k < m + 1, RF (Fin k) → Equiv.Perm (Fin k))
    (ih_inv : ∀ k (hk : k < m + 1) (G : RF (Fin k)),
      recB k hk (transportRF (recA k hk G) G) = (recA k hk G).symm)
    (F : RF (Fin (m + 1))) (S : Finset (Fin (m + 1)))
    (hS : ∀ x, x ∈ S ↔ F.val.1.Reachable 0 x) :
    let π := stepPerm isFwd recA F S hS
    ∃ hS' : ∀ x, x ∈ S ↔ (transportRF π F).val.1.Reachable 0 x,
      stepPerm (!isFwd) recB (transportRF π F) S hS' = π.symm ∧
        (isFwd = true →
          (∀ k (hk : k < m + 1) (G : RF (Fin k)), (transportRF (recA k hk G) G).property.inv =
              G.property.maj) →
          (transportRF π F).property.inv = F.property.maj) := by
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, (hS 0).mpr (Reachable.refl 0)⟩
  have hle : S.card ≤ m + 1 := by simpa using Finset.card_le_univ S
  let d := S.card - 1
  have hd : S.card = d + 1 := (Nat.sub_add_cancel hpos).symm
  have hd_lt : d < m + 1 := by omega
  have hSc_lt : Sᶜ.card < m + 1 := by
    have := Finset.card_add_card_compl S; simp only [Fintype.card_fin] at this; omega
  let eS : Fin (d + 1) ≃o S := S.orderIsoOfFin hd
  let eSc : Fin Sᶜ.card ≃o (Sᶜ : Finset (Fin (m + 1))) := Sᶜ.orderIsoOfFin rfl
  have hclS : ∀ ⦃u v⦄, F.val.1.Adj u v → (u ∈ S ↔ v ∈ S) := fun _ _ hadj ↦ by
    rw [hS, hS]; exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
  have hclSc : ∀ ⦃u v⦄, F.val.1.Adj u v → (u ∈ Sᶜ ↔ v ∈ Sᶜ) := fun _ _ hadj ↦ by
    simp only [Finset.mem_compl, hclS hadj]
  let FS := restrictClopen F hclS eS; let FSc := restrictClopen F hclSc eSc
  obtain ⟨hTS, hrS_eq⟩ := isTree_and_singleton_restrictClopen F hS eS
  let rS := FS.property.rootOf 0
  let σ₁ := if isFwd then fwdTreePerm (recA d hd_lt) hTS rS else bwdTreePerm (recA d hd_lt) hTS rS
  let σ₂ := recA Sᶜ.card hSc_lt FSc
  let π := splicePerm eS eSc σ₁ σ₂
  let F' := transportRF π F
  obtain ⟨hS', hresS, hresSc⟩ := splice_transport_props F hS eS eSc σ₁ σ₂
  refine ⟨hS', ?_, fun htrue ih_stat ↦ ?_⟩
  · change stepPerm (!isFwd) recB F' S hS' = π.symm
    rw [splicePerm_symm]; dsimp only [stepPerm]
    have hclS' : ∀ ⦃u v⦄, F'.val.1.Adj u v → (u ∈ S ↔ v ∈ S) := fun _ _ hadj ↦ by
      rw [hS', hS']; exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
    have hclSc' : ∀ ⦃u v⦄, F'.val.1.Adj u v → (u ∈ Sᶜ ↔ v ∈ Sᶜ) := fun _ _ hadj ↦ by
      simp only [Finset.mem_compl, hclS' hadj]
    obtain ⟨hTS', hrS'_eq⟩ := isTree_and_singleton_restrictClopen F' hS' eS
    have hσ₁_r : σ₁.symm rS = rS := σ₁.injective <| by
      cases isFwd <;> simp [σ₁, fwdTreePerm_root, bwdTreePerm_root]
    have hroots_eq : (restrictClopen F' hclS' eS).val.2 = {rS} := by
      rw [hresS hclS']; change σ₁.symm ⁻¹' FS.val.2 = {rS}; rw [hrS_eq]; ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ σ₁.symm.injective (h.trans hσ₁_r.symm), fun h ↦ h ▸ hσ₁_r⟩
    have hr_same : (restrictClopen F' hclS' eS).property.rootOf 0 = rS :=
      Set.singleton_eq_singleton_iff.mp (hrS'_eq.symm.trans hroots_eq)
    have hgraph_eq : (restrictClopen F' hclS' eS).val.1 = FS.val.1.comap σ₁.symm :=
      congrArg (Prod.fst ∘ Subtype.val) (hresS hclS')
    congr 1
    · rw [hr_same]
      cases isFwd
      · dsimp only [Bool.not_false, ↓reduceIte, σ₁, fwdTreePerm, bwdTreePerm]
        have hcf : childForest (isTree_comap_equiv (finRotate (d + 1) ^ rS.val) hTS') 0 =
            childForest (isTree_comap_equiv (finRotate (d + 1) ^ rS.val)
              (isTree_comap_equiv (bwdTreePerm (recA d hd_lt) hTS rS).symm hTS)) 0 :=
          childForest_congr _ _ (by rw [hgraph_eq]; rfl) 0
        rw [hcf, childForest_after_bwdTreePerm (recA d hd_lt) hTS rS, ih_inv d hd_lt]
        simp [d, Equiv.optionCongr_symm, Equiv.trans_assoc]
      · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, σ₁, fwdTreePerm, bwdTreePerm]
        have hcf : childForest hTS' rS =
            childForest (isTree_comap_equiv (fwdTreePerm (recA d hd_lt) hTS rS).symm hTS) rS :=
          childForest_congr _ _ hgraph_eq rS
        rw [hcf, childForest_after_fwdTreePerm (recA d hd_lt) hTS rS, ih_inv d hd_lt]
        simp [d, Equiv.optionCongr_symm, Equiv.trans_assoc]
    · rw [hresSc hclSc', ih_inv Sᶜ.card hSc_lt FSc]
  · subst htrue
    change F'.property.inv = F.property.maj
    have hclS' : ∀ ⦃u v⦄, F'.val.1.Adj u v → (u ∈ S ↔ v ∈ S) := fun _ _ hadj ↦ by
      rw [hS', hS']; exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
    have hclSc' : ∀ ⦃u v⦄, F'.val.1.Adj u v → (u ∈ Sᶜ ↔ v ∈ Sᶜ) := fun _ _ hadj ↦ by
      simp only [Finset.mem_compl, hclS' hadj]
    have huniv : (Finset.univ : Finset (Fin (m + 1))) = S ∪ Sᶜ := (Finset.union_compl S).symm
    have hmaj_split : F.property.maj = FS.property.maj + FSc.property.maj := by
      rw [IsRootedForest.maj_def, huniv, Finset.sum_union disjoint_compl_right,
        (restrictClopen_stats F hclS eS).1, (restrictClopen_stats F hclSc eSc).1]
    have hinv_split : F'.property.inv =
        (restrictClopen F' hclS' eS).property.inv +
            (restrictClopen F' hclSc' eSc).property.inv := by
      rw [IsRootedForest.inv_def, huniv, Finset.sum_union disjoint_compl_right,
        (restrictClopen_stats F' hclS' eS).2, (restrictClopen_stats F' hclSc' eSc).2]
    rw [hmaj_split, hinv_split, hresS hclS', hresSc hclSc', ih_stat Sᶜ.card hSc_lt FSc]
    congr 1
    have hσ₁_r : σ₁.symm rS = rS := σ₁.injective (by simp [σ₁, fwdTreePerm_root])
    have hFS'_roots : (transportRF σ₁ FS).val.2 = {rS} := by
      change σ₁.symm ⁻¹' FS.val.2 = {rS}; rw [hrS_eq]; ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ σ₁.symm.injective (h.trans hσ₁_r.symm), fun h ↦ h ▸ hσ₁_r⟩
    let hTS' := isTree_comap_equiv σ₁.symm hTS
    have hFS'_eq : transportRF σ₁ FS = ⟨(FS.val.1.comap σ₁.symm, {rS}),
        hTS'.isRootedForest_singleton rS⟩ := Subtype.ext (Prod.ext rfl hFS'_roots)
    have hFS_eq : FS = ⟨(FS.val.1, {rS}), hTS.isRootedForest_singleton rS⟩ :=
      Subtype.ext (Prod.ext rfl hrS_eq)
    have hinv_t : (transportRF σ₁ FS).property.inv = (hTS'.isRootedForest_singleton rS).inv := by
      rw [hFS'_eq]
    have hmaj_t : FS.property.maj = (hTS.isRootedForest_singleton rS).maj := by rw [hFS_eq]
    dsimp only [σ₁, ↓reduceIte] at hinv_t hTS' ⊢
    rw [hinv_t, hmaj_t, inv_eq_add_childForest_inv hTS' rS,
      childForest_after_fwdTreePerm (recA d hd_lt) hTS rS, ih_stat d hd_lt _,
      ← maj_zero_eq_childForest_maj _, ← maj_eq_add_comap_finRotate_pow hTS rS]

private lemma finFwdPerm_spec (n : ℕ) :
    (∀ F : RF (Fin n), (transportRF (finFwdPerm n F) F).property.inv = F.property.maj) ∧
      (∀ F : RF (Fin n), finBwdPerm n (transportRF (finFwdPerm n F) F) =
        (finFwdPerm n F).symm) ∧
      (∀ F' : RF (Fin n), finFwdPerm n (transportRF (finBwdPerm n F') F') =
        (finBwdPerm n F').symm) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨fun F ↦ ?_, fun _ ↦ by simp [finFwdPerm, finBwdPerm],
        fun _ ↦ by simp [finFwdPerm, finBwdPerm]⟩
      rw [IsRootedForest.inv_def, IsRootedForest.maj_def]; simp
    | succ m =>
      classical
      refine ⟨fun F ↦ ?_, fun F ↦ ?_, fun F' ↦ ?_⟩
      · let S := Finset.univ.filter (F.val.1.Reachable 0)
        have hS : ∀ x, x ∈ S ↔ F.val.1.Reachable 0 x := by simp [S]
        have hp : finFwdPerm (m + 1) F = stepPerm true (fun k _ ↦ finFwdPerm k) F S hS := by
          rw [finFwdPerm]
        rw [hp]
        exact (stepPerm_roundtrip true (fun k _ ↦ finFwdPerm k) (fun k _ ↦ finBwdPerm k)
          (fun k hk ↦ (ih k hk).2.1) F S hS).choose_spec.2 rfl (fun k hk ↦ (ih k hk).1)
      · let S := Finset.univ.filter (F.val.1.Reachable 0)
        have hS : ∀ x, x ∈ S ↔ F.val.1.Reachable 0 x := by simp [S]
        have hp : finFwdPerm (m + 1) F = stepPerm true (fun k _ ↦ finFwdPerm k) F S hS := by
          rw [finFwdPerm]
        rw [hp]
        obtain ⟨hS', hrt, _⟩ := stepPerm_roundtrip true (fun k _ ↦ finFwdPerm k)
          (fun k _ ↦ finBwdPerm k) (fun k hk ↦ (ih k hk).2.1) F S hS
        rw [finBwdPerm]
        exact (stepPerm_congr_set false _ _ (by ext x; simp [hS' x]) _ hS').trans hrt
      · let S := Finset.univ.filter (F'.val.1.Reachable 0)
        have hS : ∀ x, x ∈ S ↔ F'.val.1.Reachable 0 x := by simp [S]
        have hp : finBwdPerm (m + 1) F' = stepPerm false (fun k _ ↦ finBwdPerm k) F' S hS := by
          rw [finBwdPerm]
        rw [hp]
        obtain ⟨hS', hrt, _⟩ := stepPerm_roundtrip false (fun k _ ↦ finBwdPerm k)
          (fun k _ ↦ finFwdPerm k) (fun k hk ↦ (ih k hk).2.2) F' S hS
        rw [finFwdPerm]
        exact (stepPerm_congr_set true _ _ (by ext x; simp [hS' x]) _ hS').trans hrt

/-- Canonical vertex permutation sending a rooted forest `F` on `V` to its Mahonian-bijective
image, exchanging `(maj, comaj)` with `(inv, coinv)`. -/
noncomputable def rootedForestMajInvPerm {V : Type*} [Fintype V] [LinearOrder V]
    (F : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) : Equiv.Perm V :=
  let oV := (Fintype.orderIsoFinOfCardEq V rfl).symm.toEquiv
  oV.trans ((finFwdPerm (Fintype.card V) (transportRF oV F)).trans oV.symm)

private noncomputable def rootedForestInvMajPerm {V : Type*} [Fintype V] [LinearOrder V]
    (F : RF V) : Equiv.Perm V :=
  let oV := (Fintype.orderIsoFinOfCardEq V rfl).symm.toEquiv
  oV.trans ((finBwdPerm (Fintype.card V) (transportRF oV F)).trans oV.symm)

private lemma rootedForestInvMajPerm_after_fwd {V : Type*} [Fintype V] [LinearOrder V]
    (F : RF V) :
    rootedForestInvMajPerm (transportRF (rootedForestMajInvPerm F) F) =
      (rootedForestMajInvPerm F).symm := by
  let oV := (Fintype.orderIsoFinOfCardEq V rfl).symm.toEquiv
  have htr : transportRF oV (transportRF (rootedForestMajInvPerm F) F) =
      transportRF (finFwdPerm (Fintype.card V) (transportRF oV F)) (transportRF oV F) := by
    rw [transportRF_trans, transportRF_trans]
    exact transportRF_congr (by ext x; simp [rootedForestMajInvPerm, oV]) F
  change oV.trans ((finBwdPerm (Fintype.card V)
    (transportRF oV (transportRF (rootedForestMajInvPerm F) F))).trans oV.symm) =
    (rootedForestMajInvPerm F).symm
  rw [htr, (finFwdPerm_spec (Fintype.card V)).2.1 (transportRF oV F)]
  ext x; simp [rootedForestMajInvPerm, oV]

private lemma rootedForestMajInvPerm_after_bwd {V : Type*} [Fintype V] [LinearOrder V]
    (F' : RF V) :
    rootedForestMajInvPerm (transportRF (rootedForestInvMajPerm F') F') =
      (rootedForestInvMajPerm F').symm := by
  let oV := (Fintype.orderIsoFinOfCardEq V rfl).symm.toEquiv
  have htr : transportRF oV (transportRF (rootedForestInvMajPerm F') F') =
      transportRF (finBwdPerm (Fintype.card V) (transportRF oV F')) (transportRF oV F') := by
    rw [transportRF_trans, transportRF_trans]
    exact transportRF_congr (by ext x; simp [rootedForestInvMajPerm, oV]) F'
  change oV.trans ((finFwdPerm (Fintype.card V)
    (transportRF oV (transportRF (rootedForestInvMajPerm F') F'))).trans oV.symm) =
    (rootedForestInvMajPerm F').symm
  rw [htr, (finFwdPerm_spec (Fintype.card V)).2.2 (transportRF oV F')]
  ext x; simp [rootedForestInvMajPerm, oV]

/-- Explicit bijection on rooted forests over a finite linearly ordered vertex type `V` sending
`(maj, comaj)` to `(inv, coinv)`. -/
noncomputable def rootedForestMajInvEquiv (V : Type*) [Fintype V] [LinearOrder V] :
    {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2} ≃
      {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2} where
  toFun F := transportRF (rootedForestMajInvPerm F) F
  invFun F' := transportRF (rootedForestInvMajPerm F') F'
  left_inv F := by
    dsimp only; rw [rootedForestInvMajPerm_after_fwd F, transportRF_trans]
    exact (transportRF_congr (Equiv.self_trans_symm _) F).trans (transportRF_refl F)
  right_inv F' := by
    dsimp only; rw [rootedForestMajInvPerm_after_bwd F', transportRF_trans]
    exact (transportRF_congr (Equiv.self_trans_symm _) F').trans (transportRF_refl F')

/-- Explicit graph isomorphism `F.1.1 ≃g (rootedForestMajInvEquiv V F).1.1` induced by
`rootedForestMajInvPerm F`. -/
noncomputable def rootedForestMajInvIso {V : Type*} [Fintype V] [LinearOrder V]
    (F : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) :
    F.val.1 ≃g (rootedForestMajInvEquiv V F).val.1 :=
  transportIso (rootedForestMajInvPerm F) F.val.1

/-- The underlying permutation of `rootedForestMajInvIso F` is `rootedForestMajInvPerm F`. -/
@[simp]
theorem rootedForestMajInvIso_toEquiv {V : Type*} [Fintype V] [LinearOrder V]
    (F : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) :
    (rootedForestMajInvIso F).toEquiv = rootedForestMajInvPerm F := by
  rfl

/-- `rootedForestMajInvIso F` preserves root membership. -/
@[simp, grind =]
theorem rootedForestMajInvIso_mem_roots_iff {V : Type*} [Fintype V] [LinearOrder V]
    (F : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) (v : V) :
    rootedForestMajInvIso F v ∈ (rootedForestMajInvEquiv V F).val.2 ↔ v ∈ F.val.2 := by
  change (rootedForestMajInvPerm F).symm (rootedForestMajInvPerm F v) ∈ F.val.2 ↔ v ∈ F.val.2
  simp

/-- `rootedForestMajInvIso F` preserves vertex hook lengths. -/
theorem hookLength_rootedForestMajInvEquiv {V : Type*} [Fintype V] [LinearOrder V]
    (F : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) (v : V) :
    (rootedForestMajInvEquiv V F).property.hookLength (rootedForestMajInvIso F v) =
      F.property.hookLength v :=
  F.property.hookLength_iso (rootedForestMajInvEquiv V F).property (rootedForestMajInvIso F)
    (rootedForestMajInvIso_mem_roots_iff F) v

/-- `rootedForestMajInvEquiv V` preserves total forest depth. -/
@[simp, grind =]
theorem depth_rootedForestMajInvEquiv {V : Type*} [Fintype V] [LinearOrder V]
    (F : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) :
    (rootedForestMajInvEquiv V F).property.depth = F.property.depth :=
  F.property.depth_iso (rootedForestMajInvEquiv V F).property (rootedForestMajInvIso F)
    (rootedForestMajInvIso_mem_roots_iff F)

/-- `rootedForestMajInvEquiv V` maps `IsRootedForest.maj` to `IsRootedForest.inv`. -/
@[simp, grind =]
theorem inv_rootedForestMajInvEquiv {V : Type*} [Fintype V] [LinearOrder V]
    (F : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) :
    (rootedForestMajInvEquiv V F).property.inv = F.property.maj := by
  let oIso := (Fintype.orderIsoFinOfCardEq V rfl).symm
  let F₀ := transportRF oIso.toEquiv F
  let F₀' := transportRF (finFwdPerm (Fintype.card V) F₀) F₀
  have hF_maj : F₀.property.maj = F.property.maj :=
    (F.property.mahonian_orderIso F₀.property (transportIso oIso.toEquiv F.val.1)
      (fun v ↦ by change oIso.symm (oIso v) ∈ F.val.2 ↔ v ∈ F.val.2; simp)
      (fun _ _ ↦ oIso.lt_iff_lt)).1
  have heq : rootedForestMajInvEquiv V F = transportRF oIso.symm.toEquiv F₀' := by
    change transportRF (rootedForestMajInvPerm F) F = _
    rw [transportRF_trans, transportRF_trans]; rfl
  have hF'_inv : (transportRF oIso.symm.toEquiv F₀').property.inv = F₀'.property.inv :=
    (F₀'.property.mahonian_orderIso (transportRF oIso.symm.toEquiv F₀').property
      (transportIso oIso.symm.toEquiv F₀'.val.1)
      (fun v ↦ by change oIso (oIso.symm v) ∈ F₀'.val.2 ↔ v ∈ F₀'.val.2; simp)
      (fun _ _ ↦ oIso.symm.lt_iff_lt)).2.2.1
  rw [heq, hF'_inv, (finFwdPerm_spec (Fintype.card V)).1 F₀, hF_maj]

/-- `rootedForestMajInvEquiv V` maps `IsRootedForest.comaj` to `IsRootedForest.coinv`. -/
@[simp, grind =]
theorem coinv_rootedForestMajInvEquiv {V : Type*} [Fintype V] [LinearOrder V]
    (F : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) :
    (rootedForestMajInvEquiv V F).property.coinv = F.property.comaj := by
  have h1 := (rootedForestMajInvEquiv V F).property.inv_add_coinv_eq_depth
  have h2 := F.property.maj_add_comaj_eq_depth
  have h3 := inv_rootedForestMajInvEquiv F
  have h4 := depth_rootedForestMajInvEquiv F
  omega

/-- `(rootedForestMajInvEquiv V).symm` maps `IsRootedForest.inv` to `IsRootedForest.maj`. -/
@[simp, grind =]
theorem maj_rootedForestMajInvEquiv_symm {V : Type*} [Fintype V] [LinearOrder V]
    (F : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) :
    ((rootedForestMajInvEquiv V).symm F).property.maj = F.property.inv := by
  simpa using (inv_rootedForestMajInvEquiv ((rootedForestMajInvEquiv V).symm F)).symm

/-- `(rootedForestMajInvEquiv V).symm` maps `IsRootedForest.coinv` to `IsRootedForest.comaj`. -/
@[simp, grind =]
theorem comaj_rootedForestMajInvEquiv_symm {V : Type*} [Fintype V] [LinearOrder V]
    (F : {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}) :
    ((rootedForestMajInvEquiv V).symm F).property.comaj = F.property.coinv := by
  simpa using (coinv_rootedForestMajInvEquiv ((rootedForestMajInvEquiv V).symm F)).symm

/-! ### 5. Lifting to Edge- and Root-Decorated Rooted Forests -/

/-- Underlying rooted forest `(D.graph, D.roots)` of a `DecoratedRootedForest`. -/
def DecoratedRootedForest.toRootedForest {V X Y : Type*} (D : DecoratedRootedForest V X Y) :
    {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2} :=
  ⟨(D.graph, D.roots), D.isRootedForest⟩

/-- Definitional unfolding of `DecoratedRootedForest.toRootedForest`. -/
theorem DecoratedRootedForest.toRootedForest_def {V X Y : Type*}
    (D : DecoratedRootedForest V X Y) :
    D.toRootedForest = ⟨(D.graph, D.roots), D.isRootedForest⟩ := by
  rfl

private def transportDecorated {V X Y : Type*} (π : Equiv.Perm V)
    (D : DecoratedRootedForest V X Y) : DecoratedRootedForest V X Y :=
  let base := transportRF π D.toRootedForest
  { graph := base.val.1, roots := base.val.2, isRootedForest := base.property
    edgeLabel := fun ⟨e, he⟩ ↦ D.edgeLabel ⟨e.map π.symm, by
      induction e using Sym2.inductionOn with
      | _ u v => exact D.graph.mem_edgeSet.mpr (base.val.1.mem_edgeSet.mp he)⟩
    rootLabel := fun ⟨r, hr⟩ ↦ D.rootLabel ⟨π.symm r, hr⟩ }

private lemma decoratedRootedForest_ext {V X Y : Type*} {D₁ D₂ : DecoratedRootedForest V X Y}
    (hg : D₁.graph = D₂.graph) (hr : D₁.roots = D₂.roots)
    (he : ∀ (e : Sym2 V) (h₁ : e ∈ D₁.graph.edgeSet) (h₂ : e ∈ D₂.graph.edgeSet),
      D₁.edgeLabel ⟨e, h₁⟩ = D₂.edgeLabel ⟨e, h₂⟩)
    (hroot : ∀ (r : V) (h₁ : r ∈ D₁.roots) (h₂ : r ∈ D₂.roots),
      D₁.rootLabel ⟨r, h₁⟩ = D₂.rootLabel ⟨r, h₂⟩) : D₁ = D₂ := by
  cases D₁; cases D₂; dsimp only at hg hr he hroot; subst hg hr; congr 1
  · funext ⟨e, h⟩; exact he e h h
  · funext ⟨r, h⟩; exact hroot r h h

private lemma transportDecorated_refl {V X Y : Type*} (D : DecoratedRootedForest V X Y) :
    transportDecorated (Equiv.refl V) D = D :=
  decoratedRootedForest_ext (by ext u v; rfl) rfl
    (fun e _ _ ↦ congrArg D.edgeLabel (Subtype.ext (by simp)))
    (fun _ _ _ ↦ rfl)

private lemma transportDecorated_trans {V X Y : Type*} (π₁ π₂ : Equiv.Perm V)
    (D : DecoratedRootedForest V X Y) :
    transportDecorated π₂ (transportDecorated π₁ D) = transportDecorated (π₁.trans π₂) D :=
  decoratedRootedForest_ext (by ext u v; rfl) rfl
    (fun e _ _ ↦ congrArg D.edgeLabel (Subtype.ext (Sym2.map_map e)))
    (fun _ _ _ ↦ rfl)

private lemma transportDecorated_congr {V X Y : Type*} {π₁ π₂ : Equiv.Perm V} (h : π₁ = π₂)
    (D : DecoratedRootedForest V X Y) :
    transportDecorated π₁ D = transportDecorated π₂ D := by subst h; rfl

/-- Explicit Mahonian bijection on `DecoratedRootedForest V X Y`, lifting
`rootedForestMajInvEquiv V` while transporting edge labels in `X` and root labels in `Y`. -/
noncomputable def decoratedRootedForestMajInvEquiv (V X Y : Type*) [Fintype V] [LinearOrder V] :
    DecoratedRootedForest V X Y ≃ DecoratedRootedForest V X Y where
  toFun D := transportDecorated (rootedForestMajInvPerm D.toRootedForest) D
  invFun D' := transportDecorated (rootedForestInvMajPerm D'.toRootedForest) D'
  left_inv D := by
    dsimp only
    have hbase : (transportDecorated (rootedForestMajInvPerm D.toRootedForest) D).toRootedForest =
        transportRF (rootedForestMajInvPerm D.toRootedForest) D.toRootedForest := rfl
    rw [hbase, rootedForestInvMajPerm_after_fwd D.toRootedForest, transportDecorated_trans]
    exact (transportDecorated_congr (Equiv.self_trans_symm _) D).trans (transportDecorated_refl D)
  right_inv D' := by
    dsimp only
    have hbase :
        (transportDecorated (rootedForestInvMajPerm D'.toRootedForest) D').toRootedForest =
          transportRF (rootedForestInvMajPerm D'.toRootedForest) D'.toRootedForest := rfl
    rw [hbase, rootedForestMajInvPerm_after_bwd D'.toRootedForest, transportDecorated_trans]
    exact (transportDecorated_congr (Equiv.self_trans_symm _) D').trans
      (transportDecorated_refl D')

/-- `decoratedRootedForestMajInvEquiv` commutes with `DecoratedRootedForest.toRootedForest`. -/
@[simp, grind =]
theorem toRootedForest_decoratedRootedForestMajInvEquiv {V X Y : Type*}
    [Fintype V] [LinearOrder V] (D : DecoratedRootedForest V X Y) :
    (decoratedRootedForestMajInvEquiv V X Y D).toRootedForest =
      rootedForestMajInvEquiv V D.toRootedForest := by
  rfl

/-- Graph isomorphism `D.graph ≃g (decoratedRootedForestMajInvEquiv V X Y D).graph` underlying
`decoratedRootedForestMajInvEquiv`. -/
noncomputable def decoratedRootedForestMajInvIso {V X Y : Type*} [Fintype V] [LinearOrder V]
    (D : DecoratedRootedForest V X Y) :
    D.graph ≃g (decoratedRootedForestMajInvEquiv V X Y D).graph :=
  rootedForestMajInvIso D.toRootedForest

/-- `decoratedRootedForestMajInvIso D` preserves root membership. -/
@[simp, grind =]
theorem decoratedRootedForestMajInvIso_mem_roots_iff {V X Y : Type*} [Fintype V] [LinearOrder V]
    (D : DecoratedRootedForest V X Y) (v : V) :
    decoratedRootedForestMajInvIso D v ∈ (decoratedRootedForestMajInvEquiv V X Y D).roots ↔
      v ∈ D.roots :=
  rootedForestMajInvIso_mem_roots_iff D.toRootedForest v

/-- `decoratedRootedForestMajInvEquiv` preserves vertex hook lengths along
`decoratedRootedForestMajInvIso`. -/
theorem hookLength_decoratedRootedForestMajInvEquiv {V X Y : Type*} [Fintype V] [LinearOrder V]
    (D : DecoratedRootedForest V X Y) (v : V) :
    (decoratedRootedForestMajInvEquiv V X Y D).isRootedForest.hookLength
      (decoratedRootedForestMajInvIso D v) = D.isRootedForest.hookLength v :=
  hookLength_rootedForestMajInvEquiv D.toRootedForest v

/-- `decoratedRootedForestMajInvEquiv` maps `maj` to `inv`. -/
@[simp, grind =]
theorem inv_decoratedRootedForestMajInvEquiv {V X Y : Type*} [Fintype V] [LinearOrder V]
    (D : DecoratedRootedForest V X Y) :
    (decoratedRootedForestMajInvEquiv V X Y D).isRootedForest.inv = D.isRootedForest.maj :=
  inv_rootedForestMajInvEquiv D.toRootedForest

/-- `decoratedRootedForestMajInvEquiv` maps `comaj` to `coinv`. -/
@[simp, grind =]
theorem coinv_decoratedRootedForestMajInvEquiv {V X Y : Type*} [Fintype V] [LinearOrder V]
    (D : DecoratedRootedForest V X Y) :
    (decoratedRootedForestMajInvEquiv V X Y D).isRootedForest.coinv = D.isRootedForest.comaj :=
  coinv_rootedForestMajInvEquiv D.toRootedForest

/-- `decoratedRootedForestMajInvEquiv` preserves every edge decoration along
`decoratedRootedForestMajInvIso`. -/
@[simp, grind =]
theorem edgeLabel_decoratedRootedForestMajInvEquiv {V X Y : Type*} [Fintype V] [LinearOrder V]
    (D : DecoratedRootedForest V X Y) (e : D.graph.edgeSet) :
    (decoratedRootedForestMajInvEquiv V X Y D).edgeLabel
      ⟨e.val.map (decoratedRootedForestMajInvIso D), by
        rcases e with ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | _ u v =>
          exact (decoratedRootedForestMajInvEquiv V X Y D).graph.mem_edgeSet.mpr
            ((decoratedRootedForestMajInvIso D).map_rel_iff.mpr (D.graph.mem_edgeSet.mp he))⟩ =
      D.edgeLabel e := by
  rcases e with ⟨e, he⟩
  change D.edgeLabel ⟨Sym2.map (rootedForestMajInvPerm D.toRootedForest).symm
    (Sym2.map (rootedForestMajInvPerm D.toRootedForest) e), _⟩ = D.edgeLabel ⟨e, he⟩
  refine congrArg D.edgeLabel (Subtype.ext ?_)
  dsimp only
  rw [Sym2.map_map]
  have hid : (⇑(rootedForestMajInvPerm D.toRootedForest).symm ∘
      ⇑(rootedForestMajInvPerm D.toRootedForest)) = id :=
    funext fun x ↦ (rootedForestMajInvPerm D.toRootedForest).symm_apply_apply x
  rw [hid]
  exact congrFun Sym2.map_id' e

/-- `decoratedRootedForestMajInvEquiv` preserves every root decoration along
`decoratedRootedForestMajInvIso`. -/
@[simp, grind =]
theorem rootLabel_decoratedRootedForestMajInvEquiv {V X Y : Type*} [Fintype V] [LinearOrder V]
    (D : DecoratedRootedForest V X Y) (r : D.roots) :
    (decoratedRootedForestMajInvEquiv V X Y D).rootLabel
      ⟨decoratedRootedForestMajInvIso D r.val,
        (decoratedRootedForestMajInvIso_mem_roots_iff D r.val).mpr r.property⟩ =
      D.rootLabel r :=
  congrArg D.rootLabel (Subtype.ext
    ((rootedForestMajInvPerm D.toRootedForest).symm_apply_apply r.val))

end Bijection

end SimpleGraph
