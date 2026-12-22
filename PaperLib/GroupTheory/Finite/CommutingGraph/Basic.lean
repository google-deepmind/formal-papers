module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Commuting Graphs, AC-Groups, Disjoint Clique Unions, and Metacyclic Z-Groups

This module develops the foundational theory of the commuting graph
`PaperLib.Group.commutingGraph G` on non-central elements `{g : G // g ∉ Subgroup.center G}` of a
group `G`, together with AC-groups (abelian centralizers of non-central elements), recognition of
disjoint unions of complete graphs, metacyclicity of finite Z-groups and groups of square-free
order, and concrete non-abelian witnesses (`Equiv.Perm (Fin 3)`, `DihedralGroup 4`, and
`Equiv.Perm (Fin 4)`), all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Group.commutingGraph`: the commuting simple graph on non-central elements
  `{g : G // g ∉ Subgroup.center G}`.
- `PaperLib.MulEquiv.commutingGraphIso`: functorial graph isomorphism induced by a group
  isomorphism `e : G ≃* H`.
- `PaperLib.Group.IsACGroup`: typeclass asserting that every non-central element of `G` has a
  commutative centralizer.

## Main results

- **Commuting graph & hub criteria**: `PaperLib.Group.commutingGraph_def`,
  `PaperLib.Group.commutingGraph_adj`, `PaperLib.Group.commutingGraph_adj_iff_val_ne`,
  `PaperLib.Group.nonempty_nonCentral_iff`, `PaperLib.Group.nontrivial_nonCentral_iff`,
  `PaperLib.Group.isEmpty_nonCentral_iff`, `PaperLib.Group.natCard_nonCentral`,
  `PaperLib.Group.commutingGraph_ne_top_of_not_isMulCommutative`,
  `PaperLib.Group.commutingGraph_edist_le_two_iff`,
  `PaperLib.Group.commutingGraph_edist_le_two_iff_inf_centralizer_ne_center`,
  `PaperLib.Group.commutingGraph_eccent_le_two_of_forall`,
  `PaperLib.Group.commutingGraph_ediam_le_four_of_exists_eccent_le_two`,
  `PaperLib.Group.commutingGraph_diam_le_four_of_exists_eccent_le_two`,
  `PaperLib.Group.commutingGraph_connected_of_exists_eccent_le_two`.
- **AC-groups**: `PaperLib.Group.isACGroup_iff`,
  `PaperLib.Group.IsACGroup.of_isMulCommutative`, `PaperLib.MulEquiv.isACGroup_iff`,
  `PaperLib.Group.isACGroup_iff_adj_transitive`,
  `PaperLib.Group.isACGroup_iff_reachable_iff_commute`,
  `PaperLib.Group.isACGroup_iff_forall_connectedComponent_toSimpleGraph_eq_top`,
  `PaperLib.Group.IsACGroup.not_connected_commutingGraph`,
  `PaperLib.Group.IsACGroup.connectedComponent_supp_eq`,
  `PaperLib.Group.IsACGroup.natCard_connectedComponent_supp`.
- **Disjoint cliques & Z-group metacyclicity**:
  `PaperLib.SimpleGraph.nonempty_iso_sum_boxProd_of_forall_toSimpleGraph_eq_top`,
  `PaperLib.SimpleGraph.sum_boxProd_top_connectedComponent_toSimpleGraph_eq_top`,
  `PaperLib.SimpleGraph.natCard_connectedComponent_sum_boxProd_top`,
  `PaperLib.Group.isMetacyclic_of_isZGroup`, `PaperLib.Group.isMetacyclic_of_squarefree`.
- **Witnesses ($S_3$, $D_8$, $S_4$)**:
  `PaperLib.Group.not_isMulCommutative_perm_fin_three`,
  `PaperLib.Group.isACGroup_perm_fin_three`,
  `PaperLib.Group.not_connected_commutingGraph_perm_fin_three`,
  `PaperLib.Group.nonempty_iso_commutingGraph_perm_fin_three`,
  `PaperLib.Group.natCard_connectedComponent_commutingGraph_perm_fin_three`,
  `PaperLib.Group.not_isMulCommutative_dihedralGroup_four`,
  `PaperLib.Group.isACGroup_dihedralGroup_four`,
  `PaperLib.Group.not_connected_commutingGraph_dihedralGroup_four`,
  `PaperLib.Group.nonempty_iso_commutingGraph_dihedralGroup_four`,
  `PaperLib.Group.natCard_connectedComponent_commutingGraph_dihedralGroup_four`,
  `PaperLib.Group.not_isMulCommutative_perm_fin_four`,
  `PaperLib.Group.not_isACGroup_perm_fin_four`.

## References

* A. Abdollahi, S. Akbari, and H. R. Maimani, *Non-commuting graph of a group*, J. Algebra
  (2006), `doi:10.1016/j.jalgebra.2006.02.015`.
* A. Iranmanesh and A. Jafarzadeh, *On the commuting graph associated with the symmetric and
  alternating groups*, J. Algebra Appl. (2008), `doi:10.1142/s0219498808002710`.
* G. L. Morgan and C. W. Parker, *The diameter of the commuting graph of a finite group with
  trivial centre*, J. Algebra (2013), `doi:10.1016/j.jalgebra.2013.06.031`.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, 2008, `doi:10.1090/gsm/092`.
* D. Gorenstein, *Finite Groups*, Harper & Row, 1968; 2nd ed., AMS Chelsea Publishing, 2007,
  ISBN 978-0-8218-4342-0.
* Timo Velten, *The commuting graphs of certain cyclic-by-abelian groups*, arXiv:2405.18103
  (2024) (source licensed under CC BY 4.0).

## Tags

commuting graph, AC-group, centralizer, Z-group, metacyclic group, disjoint cliques
-/

public section

namespace PaperLib

namespace Group

/-! ### Commuting Graph and Non-Central Vertices -/

section CommutingGraph

variable {G : Type*} [Group G]

variable (G) in
/-- The commuting graph of a group `G` on its non-central elements
`{g : G // g ∉ Subgroup.center G}`: two distinct non-central elements are adjacent if and only if
they commute in `G`. -/
@[expose] def commutingGraph : SimpleGraph {g : G // g ∉ Subgroup.center G} where
  Adj u v := Commute u.val v.val ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

variable (G) in
/-- Definitional expansion of `PaperLib.Group.commutingGraph`. -/
lemma commutingGraph_def :
    commutingGraph G =
      { Adj := fun u v ↦ Commute u.val v.val ∧ u ≠ v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2 rfl⟩ } := rfl

@[simp, grind =]
theorem commutingGraph_adj {u v : {g : G // g ∉ Subgroup.center G}} :
    (commutingGraph G).Adj u v ↔ Commute u.val v.val ∧ u ≠ v :=
  Iff.rfl

/-- Adjacency in `PaperLib.Group.commutingGraph G` expressed directly in terms of inequality of
underlying group elements. -/
theorem commutingGraph_adj_iff_val_ne {u v : {g : G // g ∉ Subgroup.center G}} :
    (commutingGraph G).Adj u v ↔ Commute u.val v.val ∧ u.val ≠ v.val := by
  simp [commutingGraph_adj, Subtype.ext_iff]

private lemma exists_not_commute_of_not_mem_center {g : G} (hg : g ∉ Subgroup.center G) :
    ∃ h : G, ¬ Commute g h := by
  rw [Subgroup.mem_center_iff] at hg; push Not at hg
  obtain ⟨h, hh⟩ := hg
  exact ⟨h, fun hc ↦ hh hc.symm⟩

private lemma not_mem_center_of_not_commute_right {g h : G} (hgh : ¬ Commute g h) :
    h ∉ Subgroup.center G := fun hh ↦ hgh (Subgroup.mem_center_iff.mp hh g)

variable (G) in
/-- A group `G` has a non-central element if and only if `G` is not commutative. -/
theorem nonempty_nonCentral_iff :
    Nonempty {g : G // g ∉ Subgroup.center G} ↔ ¬ IsMulCommutative G := by
  refine ⟨fun ⟨⟨g, hg⟩⟩ hcomm ↦ hg (Subgroup.mem_center_iff.mpr fun x ↦ hcomm.is_comm.comm x g),
    fun hnc ↦ ?_⟩
  by_contra h
  rw [not_nonempty_iff] at h
  refine hnc ⟨⟨fun a b ↦ (Subgroup.mem_center_iff.mp ?_ b).symm⟩⟩
  by_contra hna; exact h.false ⟨a, hna⟩

variable (G) in
/-- A group `G` has at least two distinct non-central elements if and only if `G` is not
commutative. -/
theorem nontrivial_nonCentral_iff :
    Nontrivial {g : G // g ∉ Subgroup.center G} ↔ ¬ IsMulCommutative G := by
  refine ⟨fun _ ↦ (nonempty_nonCentral_iff G).mp inferInstance, fun hnc ↦ ?_⟩
  obtain ⟨⟨g, hg⟩⟩ := (nonempty_nonCentral_iff G).mpr hnc
  obtain ⟨h, hgh⟩ := exists_not_commute_of_not_mem_center hg
  refine ⟨⟨⟨g, hg⟩, ⟨h, not_mem_center_of_not_commute_right hgh⟩, fun heq ↦ ?_⟩⟩
  have hEq : g = h := congrArg Subtype.val heq
  exact hgh (hEq ▸ Commute.refl g)

variable (G) in
/-- A group `G` has no non-central elements if and only if `G` is commutative. -/
theorem isEmpty_nonCentral_iff :
    IsEmpty {g : G // g ∉ Subgroup.center G} ↔ IsMulCommutative G := by
  rw [← not_nonempty_iff, nonempty_nonCentral_iff, not_not]

variable (G) in
/-- For any finite group `G`, the number of non-central elements equals
`Nat.card G - Nat.card (Subgroup.center G)`. -/
theorem natCard_nonCentral [Finite G] :
    Nat.card {g : G // g ∉ Subgroup.center G} = Nat.card G - Nat.card (Subgroup.center G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_compl (fun g : G ↦ g ∈ Subgroup.center G)

variable (G) in
/-- For any non-abelian group `G`, the commuting graph `PaperLib.Group.commutingGraph G` is not
complete. -/
theorem commutingGraph_ne_top_of_not_isMulCommutative (hG : ¬ IsMulCommutative G) :
    commutingGraph G ≠ ⊤ := by
  intro htop
  obtain ⟨⟨g, hg⟩⟩ := (nonempty_nonCentral_iff G).mpr hG
  obtain ⟨h, hgh⟩ := exists_not_commute_of_not_mem_center hg
  have hh : h ∉ Subgroup.center G := not_mem_center_of_not_commute_right hgh
  have hne : (⟨g, hg⟩ : {x : G // x ∉ Subgroup.center G}) ≠ ⟨h, hh⟩ := fun heq ↦ by
    have hEq : g = h := congrArg Subtype.val heq
    exact hgh (hEq ▸ Commute.refl g)
  have hadj : (commutingGraph G).Adj ⟨g, hg⟩ ⟨h, hh⟩ := htop.symm ▸ hne
  exact hgh hadj.1

end CommutingGraph

/-! ### Distance-at-Most-Two and Hub Diameter Criteria -/

section DistanceAndHub

variable {G : Type*} [Group G]

/-- Two non-central elements `u` and `v` lie at extended distance at most `2` in
`PaperLib.Group.commutingGraph G` if and only if some non-central element `w` commutes with both. -/
theorem commutingGraph_edist_le_two_iff {u v : {g : G // g ∉ Subgroup.center G}} :
    (commutingGraph G).edist u v ≤ 2 ↔
      ∃ w : G, w ∉ Subgroup.center G ∧ Commute u.val w ∧ Commute w v.val := by
  refine ⟨fun hle ↦ ?_, fun ⟨w, hw, huw, hwv⟩ ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with h2 | hlt
    · obtain ⟨-, -, w, hw⟩ := SimpleGraph.edist_eq_two_iff.mp h2
      rw [SimpleGraph.mem_commonNeighbors] at hw
      exact ⟨w.val, w.property, hw.1.1, hw.2.1.symm⟩
    · have hle1 : (commutingGraph G).edist u v ≤ 1 := Order.le_of_lt_add_one hlt
      rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
      · exact ⟨u.val, u.property, Commute.refl u.val, hadj.1⟩
      · exact ⟨u.val, u.property, Commute.refl u.val, Commute.refl u.val⟩
  · by_cases huv : u = v
    · simp [huv]
    · let w' : {g : G // g ∉ Subgroup.center G} := ⟨w, hw⟩
      by_cases huw' : u = w'
      · have hcomm : Commute u.val v.val := (congrArg Subtype.val huw' : u.val = w) ▸ hwv
        have hadj : (commutingGraph G).Adj u v := ⟨hcomm, huv⟩
        exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).trans_le (by norm_num)
      · by_cases hvw' : w' = v
        · have hcomm : Commute u.val v.val := (congrArg Subtype.val hvw' : w = v.val) ▸ huw
          have hadj : (commutingGraph G).Adj u v := ⟨hcomm, huv⟩
          exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).trans_le (by norm_num)
        · let hwalk : (commutingGraph G).Walk u v :=
            SimpleGraph.Walk.cons ⟨huw, huw'⟩ (SimpleGraph.Walk.cons ⟨hwv, hvw'⟩ .nil)
          exact hwalk.edist_le

/-- Two non-central elements `u` and `v` lie at extended distance at most `2` in
`PaperLib.Group.commutingGraph G` if and only if the intersection of their centralizers strictly
contains `Subgroup.center G`. -/
theorem commutingGraph_edist_le_two_iff_inf_centralizer_ne_center
    {u v : {g : G // g ∉ Subgroup.center G}} :
    (commutingGraph G).edist u v ≤ 2 ↔
      Subgroup.centralizer {u.val} ⊓ Subgroup.centralizer {v.val} ≠ Subgroup.center G := by
  have hle : Subgroup.center G ≤ Subgroup.centralizer {u.val} ⊓ Subgroup.centralizer {v.val} :=
    fun w hw ↦ ⟨Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_center_iff.mp hw u.val).symm,
      Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hw v.val).symm⟩
  rw [commutingGraph_edist_le_two_iff]
  refine ⟨fun ⟨w, hw, huw, hwv⟩ heq ↦ hw (heq ▸
    ⟨Subgroup.mem_centralizer_singleton_iff.mpr huw.symm,
      Subgroup.mem_centralizer_singleton_iff.mpr hwv⟩), fun hne ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_not⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hle hne.symm)
  exact ⟨w, hw_not, (Subgroup.mem_centralizer_singleton_iff.mp hw_mem.1).symm,
    Subgroup.mem_centralizer_singleton_iff.mp hw_mem.2⟩

/-- If every non-central element `v` shares a non-central commuting witness with `u`, then the
eccentricity of `u` in `PaperLib.Group.commutingGraph G` is at most `2`. -/
theorem commutingGraph_eccent_le_two_of_forall {u : {g : G // g ∉ Subgroup.center G}}
    (h : ∀ v : {g : G // g ∉ Subgroup.center G},
      ∃ w : G, w ∉ Subgroup.center G ∧ Commute u.val w ∧ Commute w v.val) :
    (commutingGraph G).eccent u ≤ 2 :=
  (SimpleGraph.eccent_le_iff u 2).mpr fun v ↦ commutingGraph_edist_le_two_iff.mpr (h v)

/-- **Hub criterion for extended diameter at most `4`**: if `PaperLib.Group.commutingGraph G`
contains a vertex of eccentricity at most `2`, then `(PaperLib.Group.commutingGraph G).ediam ≤ 4`.
-/
theorem commutingGraph_ediam_le_four_of_exists_eccent_le_two
    (h : ∃ u : {g : G // g ∉ Subgroup.center G}, (commutingGraph G).eccent u ≤ 2) :
    (commutingGraph G).ediam ≤ 4 := by
  obtain ⟨u, hu⟩ := h
  exact (SimpleGraph.ediam_le_two_mul_eccent u).trans ((mul_le_mul_right hu 2).trans (by norm_num))

/-- **Hub criterion for diameter at most `4`**: if `PaperLib.Group.commutingGraph G` contains a
vertex of eccentricity at most `2`, then `(PaperLib.Group.commutingGraph G).diam ≤ 4`. -/
theorem commutingGraph_diam_le_four_of_exists_eccent_le_two
    (h : ∃ u : {g : G // g ∉ Subgroup.center G}, (commutingGraph G).eccent u ≤ 2) :
    (commutingGraph G).diam ≤ 4 := by
  have hediam := commutingGraph_ediam_le_four_of_exists_eccent_le_two h
  have hne : (commutingGraph G).ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) hediam
  exact Nat.cast_le.mp ((SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne).trans_le hediam)

/-- **Hub criterion for connectivity**: if `PaperLib.Group.commutingGraph G` contains a vertex of
eccentricity at most `2`, then `PaperLib.Group.commutingGraph G` is connected. -/
theorem commutingGraph_connected_of_exists_eccent_le_two
    (h : ∃ u : {g : G // g ∉ Subgroup.center G}, (commutingGraph G).eccent u ≤ 2) :
    (commutingGraph G).Connected := by
  obtain ⟨u, hu⟩ := h
  have : Nonempty {g : G // g ∉ Subgroup.center G} := ⟨u⟩
  exact SimpleGraph.connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by simp) (commutingGraph_ediam_le_four_of_exists_eccent_le_two ⟨u, hu⟩))

end DistanceAndHub

end Group

/-! ### Functorial Graph Isomorphisms from Group Isomorphisms -/

namespace MulEquiv

section CommutingGraphIso

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`PaperLib.Group.commutingGraph G` and `PaperLib.Group.commutingGraph H`. -/
@[expose] def commutingGraphIso (e : G ≃* H) :
    Group.commutingGraph G ≃g Group.commutingGraph H where
  toFun u := ⟨e u.val, fun h ↦ u.property (by
    rw [Subgroup.mem_center_iff] at h ⊢
    intro g
    exact e.injective (by simpa [map_mul] using h (e g)))⟩
  invFun v := ⟨e.symm v.val, fun h ↦ v.property (by
    rw [Subgroup.mem_center_iff] at h ⊢
    intro y
    simpa [map_mul] using congrArg e (h (e.symm y)))⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)
  map_rel_iff' := by
    intro u v
    change (e u.val * e v.val = e v.val * e u.val ∧
        (⟨e u.val, _⟩ : {h : H // h ∉ Subgroup.center H}) ≠
        ⟨e v.val, _⟩) ↔ u.val * v.val = v.val * u.val ∧ u ≠ v
    simp only [ne_eq, Subtype.ext_iff, ← map_mul, e.injective.eq_iff]

@[simp, grind =]
theorem commutingGraphIso_apply_coe (e : G ≃* H) (u : {g : G // g ∉ Subgroup.center G}) :
    (commutingGraphIso e u : H) = e u.val := rfl

@[simp, grind =]
theorem commutingGraphIso_symm_apply_coe (e : G ≃* H) (v : {h : H // h ∉ Subgroup.center H}) :
    ((commutingGraphIso e).symm v : G) = e.symm v.val := rfl

@[simp]
theorem commutingGraphIso_refl :
    commutingGraphIso (_root_.MulEquiv.refl G) = SimpleGraph.Iso.refl := by ext; rfl

@[simp]
theorem commutingGraphIso_symm (e : G ≃* H) :
    commutingGraphIso e.symm = (commutingGraphIso e).symm := by ext; rfl

@[simp]
theorem commutingGraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    commutingGraphIso (e₁.trans e₂) =
      (commutingGraphIso e₁).trans (commutingGraphIso e₂) := by
  ext; rfl

end CommutingGraphIso

end MulEquiv

/-! ### AC-Groups and Connected Components of the Commuting Graph -/

namespace Group

section ACGroup

variable {G H : Type*} [Group G] [Group H]

variable (G) in
/-- An *AC-group* (group with abelian centralizers) is a group `G` in which the centralizer of
every non-central element is commutative. -/
class IsACGroup : Prop where
  /-- Every non-central element has a commutative centralizer. -/
  centralizer_isMulCommutative :
    ∀ g : G, g ∉ Subgroup.center G → IsMulCommutative (Subgroup.centralizer {g})

variable (G) in
/-- Expanded characterization of `PaperLib.Group.IsACGroup`. -/
theorem isACGroup_iff :
    IsACGroup G ↔
      ∀ g : G, g ∉ Subgroup.center G → IsMulCommutative (Subgroup.centralizer {g}) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Every commutative group is vacuously an AC-group. -/
instance (priority := 100) IsACGroup.of_isMulCommutative [IsMulCommutative G] : IsACGroup G :=
  ⟨fun g hg ↦ (hg (Subgroup.mem_center_iff.mpr fun x ↦ ‹IsMulCommutative G›.is_comm.comm x g)).elim⟩

private lemma isACGroup_of_mulEquiv (e : G ≃* H) [IsACGroup G] : IsACGroup H := by
  refine ⟨fun h hh ↦ ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩⟩
  have hpre : e.symm h ∉ Subgroup.center G := fun hc ↦ hh (Subgroup.mem_center_iff.mpr fun y ↦ by
    simpa [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hc (e.symm y)))
  have hcomm := IsACGroup.centralizer_isMulCommutative (G := G) (e.symm h) hpre
  have ha : e.symm a.val ∈ Subgroup.centralizer {e.symm h} :=
    Subgroup.mem_centralizer_singleton_iff.mpr
      ((Subgroup.mem_centralizer_singleton_iff.mp a.property).map e.symm)
  have hb : e.symm b.val ∈ Subgroup.centralizer {e.symm h} :=
    Subgroup.mem_centralizer_singleton_iff.mpr
      ((Subgroup.mem_centralizer_singleton_iff.mp b.property).map e.symm)
  have hab := congrArg Subtype.val (hcomm.is_comm.comm ⟨e.symm a.val, ha⟩ ⟨e.symm b.val, hb⟩)
  simpa [map_mul] using congrArg e hab

end ACGroup

end Group

namespace MulEquiv

/-- The AC-group property is invariant under group isomorphism. -/
theorem isACGroup_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsACGroup G ↔ Group.IsACGroup H :=
  ⟨fun _ ↦ Group.isACGroup_of_mulEquiv e, fun _ ↦ Group.isACGroup_of_mulEquiv e.symm⟩

end MulEquiv

namespace Group

section ACGroup

variable {G : Type*} [Group G]

variable (G) in
/-- A group `G` is an AC-group if and only if adjacency in `PaperLib.Group.commutingGraph G` is
transitive on distinct vertices. -/
theorem isACGroup_iff_adj_transitive :
    IsACGroup G ↔
      ∀ u v w : {g : G // g ∉ Subgroup.center G},
        (commutingGraph G).Adj u v → (commutingGraph G).Adj v w → u ≠ w →
          (commutingGraph G).Adj u w := by
  refine ⟨fun hAC u v w huv hvw huw ↦ ⟨?_, huw⟩, fun htrans ↦ ⟨fun g hg ↦ ⟨⟨fun a b ↦ ?_⟩⟩⟩⟩
  · have hcomm := hAC.centralizer_isMulCommutative v.val v.property
    exact congrArg Subtype.val (hcomm.is_comm.comm
      ⟨u.val, Subgroup.mem_centralizer_singleton_iff.mpr huv.1⟩
      ⟨w.val, Subgroup.mem_centralizer_singleton_iff.mpr hvw.1.symm⟩)
  · apply Subtype.ext; change a.val * b.val = b.val * a.val
    by_cases ha : a.val ∈ Subgroup.center G
    · exact (Subgroup.mem_center_iff.mp ha b.val).symm
    · by_cases hb : b.val ∈ Subgroup.center G
      · exact Subgroup.mem_center_iff.mp hb a.val
      · by_cases hab : a.val = b.val
        · rw [hab]
        · by_cases hag : a.val = g
          · rw [hag]; exact (Subgroup.mem_centralizer_singleton_iff.mp b.property).symm
          · by_cases hbg : b.val = g
            · rw [hbg]; exact Subgroup.mem_centralizer_singleton_iff.mp a.property
            · exact (htrans ⟨a.val, ha⟩ ⟨g, hg⟩ ⟨b.val, hb⟩
                ⟨Subgroup.mem_centralizer_singleton_iff.mp a.property,
                  fun h ↦ hag (congrArg Subtype.val h)⟩
                ⟨(Subgroup.mem_centralizer_singleton_iff.mp b.property).symm,
                  fun h ↦ hbg (congrArg Subtype.val h).symm⟩
                (fun h ↦ hab (congrArg (Subtype.val : {x : G // x ∉ Subgroup.center G} → G) h))).1

variable (G) in
/-- A group `G` is an AC-group if and only if reachability in `PaperLib.Group.commutingGraph G`
coincides with commutation in `G`. -/
theorem isACGroup_iff_reachable_iff_commute :
    IsACGroup G ↔
      ∀ u v : {g : G // g ∉ Subgroup.center G},
        (commutingGraph G).Reachable u v ↔ Commute u.val v.val := by
  refine ⟨fun hAC u v ↦ ⟨fun hreach ↦ ?_, fun hcomm ↦ ?_⟩, fun hreach_iff ↦ ?_⟩
  · rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact Commute.refl u.val
    | @tail b c _ hbc ih =>
      have hcomm := hAC.centralizer_isMulCommutative b.val b.property
      exact congrArg Subtype.val (hcomm.is_comm.comm
        ⟨u.val, Subgroup.mem_centralizer_singleton_iff.mpr ih⟩
        ⟨c.val, Subgroup.mem_centralizer_singleton_iff.mpr hbc.1.symm⟩)
  · by_cases huv : u = v
    · exact huv ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨hcomm, huv⟩
  · rw [isACGroup_iff_adj_transitive]
    exact fun u v w huv hvw huw ↦ ⟨(hreach_iff u w).mp (huv.reachable.trans hvw.reachable), huw⟩

variable (G) in
/-- A group `G` is an AC-group if and only if every connected component of
`PaperLib.Group.commutingGraph G` induces a complete graph (`c.toSimpleGraph = ⊤`). -/
theorem isACGroup_iff_forall_connectedComponent_toSimpleGraph_eq_top :
    IsACGroup G ↔
      ∀ c : (commutingGraph G).ConnectedComponent, c.toSimpleGraph = ⊤ := by
  rw [isACGroup_iff_reachable_iff_commute]
  refine ⟨fun h c ↦ ?_, fun h u v ↦ ⟨fun hr ↦ ?_, fun hc ↦ ?_⟩⟩
  · ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [SimpleGraph.ConnectedComponent.toSimpleGraph_adj, SimpleGraph.top_adj,
      commutingGraph_adj, ne_eq, Subtype.mk.injEq, and_iff_right_iff_imp]
    exact fun _ ↦ (h x y).mp (c.reachable_of_mem_supp hx hy)
  · by_cases huv : u = v
    · exact huv ▸ Commute.refl u.val
    · let c := (commutingGraph G).connectedComponentMk u
      have hv : v ∈ c := SimpleGraph.ConnectedComponent.sound hr.symm
      have hadj : c.toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hv⟩ :=
        (h c).symm ▸ fun heq ↦ huv (congrArg Subtype.val heq)
      exact ((SimpleGraph.ConnectedComponent.toSimpleGraph_adj c rfl hv).mp hadj).1
  · by_cases huv : u = v
    · exact huv ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨hc, huv⟩

/-- The commuting graph of any non-abelian AC-group is disconnected. -/
theorem IsACGroup.not_connected_commutingGraph (hG : ¬ IsMulCommutative G) [IsACGroup G] :
    ¬ (commutingGraph G).Connected := by
  intro hconn
  obtain ⟨⟨g, hg⟩⟩ := (nonempty_nonCentral_iff G).mpr hG
  obtain ⟨h, hgh⟩ := exists_not_commute_of_not_mem_center hg
  have hh : h ∉ Subgroup.center G := not_mem_center_of_not_commute_right hgh
  exact hgh (((isACGroup_iff_reachable_iff_commute G).mp ‹IsACGroup G› ⟨g, hg⟩ ⟨h, hh⟩).mp
    (hconn ⟨g, hg⟩ ⟨h, hh⟩))

/-- In an AC-group `G`, the support of the connected component of a non-central element `u` in
`PaperLib.Group.commutingGraph G` consists precisely of the non-central elements of
`Subgroup.centralizer {u.1}`. -/
theorem IsACGroup.connectedComponent_supp_eq [IsACGroup G]
    (u : {g : G // g ∉ Subgroup.center G}) :
    ((commutingGraph G).connectedComponentMk u).supp =
      {v | v.val ∈ Subgroup.centralizer {u.val}} := by
  ext v
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    Set.mem_ofPred_eq, Subgroup.mem_centralizer_singleton_iff]
  rw [(isACGroup_iff_reachable_iff_commute G).mp ‹IsACGroup G› v u, commute_iff_eq]

/-- In a finite AC-group `G`, the size of the connected component of `u` in
`PaperLib.Group.commutingGraph G` equals
`Nat.card (Subgroup.centralizer {u.1}) - Nat.card (Subgroup.center G)`. -/
theorem IsACGroup.natCard_connectedComponent_supp [Finite G] [IsACGroup G]
    (u : {g : G // g ∉ Subgroup.center G}) :
    Nat.card ((commutingGraph G).connectedComponentMk u).supp =
      Nat.card (Subgroup.centralizer {u.val}) - Nat.card (Subgroup.center G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [IsACGroup.connectedComponent_supp_eq u]
  have hcenter_le : Subgroup.center G ≤ Subgroup.centralizer {u.val} := fun z hz ↦
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hz u.val).symm
  have hcard1 :
      Nat.card ({v : {g : G // g ∉ Subgroup.center G} | v.val ∈ Subgroup.centralizer {u.val}} :
          Set _) =
        Nat.card {x : Subgroup.centralizer {u.val} // x.val ∉ Subgroup.center G} :=
    Nat.card_congr
      { toFun := fun v ↦ ⟨⟨v.val.val, v.property⟩, v.val.property⟩, invFun :=
          fun x ↦ ⟨⟨x.val.val, x.property⟩, x.val.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard_center :
      Nat.card {x : Subgroup.centralizer {u.val} // x.val ∈ Subgroup.center G} =
        Nat.card (Subgroup.center G) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun :=
          fun z ↦ ⟨⟨z.val, hcenter_le z.property⟩, z.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hcard1, ← hcard_center]
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_compl
      (fun x : Subgroup.centralizer {u.val} ↦ x.val ∈ Subgroup.center G)

end ACGroup

end Group

/-! ### Disjoint-Union-of-Complete-Graphs Recognition -/

namespace SimpleGraph

section DisjointCliques

open _root_.SimpleGraph

/-- **Disjoint-union-of-complete-graphs recognition**: if `Γ` is a finite simple graph whose
connected components are all complete, with a distinguished component `c₀` of size `a` and `r`
other components each of size `b`, then `Γ` is isomorphic to
`(⊤ : SimpleGraph (Fin a)) ⊕g ((⊥ : SimpleGraph (Fin r)) □ (⊤ : SimpleGraph (Fin b)))`. -/
theorem nonempty_iso_sum_boxProd_of_forall_toSimpleGraph_eq_top
    {V : Type*} [Finite V] (Γ : SimpleGraph V)
    (hcomp : ∀ c : Γ.ConnectedComponent, c.toSimpleGraph = ⊤)
    (c₀ : Γ.ConnectedComponent) {a r b : ℕ}
    (ha : Nat.card c₀.supp = a)
    (hr : Nat.card {c : Γ.ConnectedComponent // c ≠ c₀} = r)
    (hb : ∀ c : Γ.ConnectedComponent, c ≠ c₀ → Nat.card c.supp = b) :
    Nonempty
      (Γ ≃g (⊤ : SimpleGraph (Fin a)) ⊕g
        ((⊥ : SimpleGraph (Fin r)) □ (⊤ : SimpleGraph (Fin b)))) := by
  classical
  have : Finite Γ.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have e₀ : c₀.supp ≃ Fin a :=
    Finite.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using ha)
  have eIdx : {c : Γ.ConnectedComponent // c ≠ c₀} ≃ Fin r :=
    Finite.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using hr)
  have eComp : ∀ c : {c : Γ.ConnectedComponent // c ≠ c₀}, c.val.supp ≃ Fin b := fun c ↦
    Finite.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using hb c.val c.property)
  let σEquiv : (Σ c : Γ.ConnectedComponent, c.supp) ≃ Fin a ⊕ (Fin r × Fin b) :=
    { toFun := fun ⟨c, v⟩ ↦
        if hc : c = c₀ then Sum.inl (e₀ ⟨v.val, hc ▸ v.property⟩)
        else Sum.inr (eIdx ⟨c, hc⟩, eComp ⟨c, hc⟩ v)
      invFun := fun
        | Sum.inl i => ⟨c₀, e₀.symm i⟩
        | Sum.inr (j, k) => ⟨(eIdx.symm j).val, (eComp (eIdx.symm j)).symm k⟩
      left_inv := fun ⟨c, v⟩ ↦ by
        by_cases hc : c = c₀
        · subst hc; simp
        · simp only [hc, ↓reduceDIte]
          have he : eIdx.symm (eIdx ⟨c, hc⟩) = ⟨c, hc⟩ := eIdx.symm_apply_apply ⟨c, hc⟩
          rw [he]; simp
      right_inv := by
        rintro (i | ⟨j, k⟩)
        · simp
        · simp [(eIdx.symm j).property] }
  let vertEquiv : V ≃ Fin a ⊕ (Fin r × Fin b) :=
    Γ.verticesEquivSigmaConnectedComponent.trans σEquiv
  refine ⟨⟨vertEquiv, fun {u v} ↦ ?_⟩⟩
  set cu := Γ.connectedComponentMk u
  set cv := Γ.connectedComponentMk v
  have hmap_u : vertEquiv u =
      if hcu : cu = c₀ then Sum.inl (e₀ ⟨u, hcu ▸ rfl⟩)
      else Sum.inr (eIdx ⟨cu, hcu⟩, eComp ⟨cu, hcu⟩ ⟨u, rfl⟩) := rfl
  have hmap_v : vertEquiv v =
      if hcv : cv = c₀ then Sum.inl (e₀ ⟨v, hcv ▸ rfl⟩)
      else Sum.inr (eIdx ⟨cv, hcv⟩, eComp ⟨cv, hcv⟩ ⟨v, rfl⟩) := rfl
  have hadj_iff : Γ.Adj u v ↔ cu = cv ∧ u ≠ v := by
    refine ⟨fun hadj ↦ ⟨ConnectedComponent.connectedComponentMk_eq_of_adj hadj, hadj.ne⟩,
      fun ⟨heq, huv⟩ ↦ ?_⟩
    have hv_mem : v ∈ cu := heq.symm
    have hadj_top : cu.toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hv_mem⟩ :=
      (hcomp cu).symm ▸ fun h ↦ huv (congrArg Subtype.val h)
    exact (ConnectedComponent.toSimpleGraph_adj cu rfl hv_mem).mp hadj_top
  rw [hmap_u, hmap_v, hadj_iff]
  by_cases hcu : cu = c₀ <;> by_cases hcv : cv = c₀
  · simp only [hcu, hcv, ↓reduceDIte, sum_adj_inl, top_adj, ne_eq, true_and]
    exact ⟨fun hne heq ↦ hne (congrArg e₀ (Subtype.ext heq)),
      fun hne heq ↦ hne (congrArg Subtype.val (e₀.injective heq))⟩
  · simp [hcu, hcv, Ne.symm hcv]
  · simp [hcu, hcv]
  · simp only [hcu, hcv, ↓reduceDIte, sum_adj_inr, boxProd_adj, bot_adj, false_and, false_or,
      top_adj, ne_eq]
    refine ⟨fun ⟨hne, hidx⟩ ↦ ⟨congrArg Subtype.val (eIdx.injective hidx),
      fun huv ↦ hne (by subst huv; rfl)⟩, fun ⟨hcc, huv⟩ ↦ ⟨fun heq ↦ ?_,
        congrArg eIdx (Subtype.ext hcc)⟩⟩
    have hsub_eq : (⟨cu, hcu⟩ : {c : Γ.ConnectedComponent // c ≠ c₀}) = ⟨cv, hcv⟩ :=
      Subtype.ext hcc
    have hv_cu : v ∈ cu.supp := hcc.symm
    have hright : ∀ (c₁ c₂ : {c : Γ.ConnectedComponent // c ≠ c₀}) (_ : c₁ = c₂)
        (hv₁ : v ∈ c₁.val.supp) (hv₂ : v ∈ c₂.val.supp),
        eComp c₁ ⟨v, hv₁⟩ = eComp c₂ ⟨v, hv₂⟩ := by rintro c₁ _ rfl _ _; rfl
    exact huv (congrArg Subtype.val ((eComp ⟨cu, hcu⟩).injective
      (heq.trans (hright ⟨cv, hcv⟩ ⟨cu, hcu⟩ hsub_eq.symm rfl hv_cu))))

private lemma sum_boxProd_top_reachable_iff {a r b : ℕ}
    {x y : Fin a ⊕ (Fin r × Fin b)} :
    ((⊤ : SimpleGraph (Fin a)) ⊕g
      ((⊥ : SimpleGraph (Fin r)) □ (⊤ : SimpleGraph (Fin b)))).Reachable x y ↔
      (∃ i j : Fin a, x = Sum.inl i ∧ y = Sum.inl j) ∨
        (∃ (t : Fin r) (i j : Fin b), x = Sum.inr (t, i) ∧ y = Sum.inr (t, j)) := by
  refine ⟨fun hreach ↦ ?_, ?_⟩
  · rw [reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl =>
      rcases x with i | ⟨t, i⟩
      · exact Or.inl ⟨i, i, rfl, rfl⟩
      · exact Or.inr ⟨t, i, i, rfl, rfl⟩
    | @tail u v _ huv ih =>
      rcases ih with ⟨i, j, hx, rfl⟩ | ⟨t, i, j, hx, rfl⟩
      · rcases v with k | ⟨s, k⟩
        · exact Or.inl ⟨i, k, hx, rfl⟩
        · simp at huv
      · rcases v with k | ⟨s, k⟩
        · simp at huv
        · simp only [sum_adj_inr, boxProd_adj, bot_adj, false_and, false_or, top_adj] at huv
          exact Or.inr ⟨t, i, k, hx, by rw [huv.2]⟩
  · rintro (⟨i, j, rfl, rfl⟩ | ⟨t, i, j, rfl, rfl⟩) <;>
    · by_cases hij : i = j
      · exact hij ▸ Reachable.rfl
      · exact Adj.reachable (by simp [hij])

/-- Every connected component of the model graph
`(⊤ : SimpleGraph (Fin a)) ⊕g ((⊥ : SimpleGraph (Fin r)) □ (⊤ : SimpleGraph (Fin b)))` induces a
complete graph. -/
theorem sum_boxProd_top_connectedComponent_toSimpleGraph_eq_top (a r b : ℕ)
    (c : ((⊤ : SimpleGraph (Fin a)) ⊕g
      ((⊥ : SimpleGraph (Fin r)) □ (⊤ : SimpleGraph (Fin b)))).ConnectedComponent) :
    c.toSimpleGraph = ⊤ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [ConnectedComponent.toSimpleGraph_adj, top_adj, ne_eq, Subtype.mk.injEq]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  rcases sum_boxProd_top_reachable_iff.mp (c.reachable_of_mem_supp hx hy) with
    ⟨i, j, rfl, rfl⟩ | ⟨t, i, j, rfl, rfl⟩
  · simp [show i ≠ j from fun h ↦ hne (congrArg Sum.inl h)]
  · simp [show i ≠ j from fun h ↦ hne (by simp [h])]

/-- When `0 < a` and `0 < b`, the model graph
`(⊤ : SimpleGraph (Fin a)) ⊕g ((⊥ : SimpleGraph (Fin r)) □ (⊤ : SimpleGraph (Fin b)))` has
exactly `r + 1` connected components. -/
theorem natCard_connectedComponent_sum_boxProd_top {a r b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.card ((⊤ : SimpleGraph (Fin a)) ⊕g
      ((⊥ : SimpleGraph (Fin r)) □ (⊤ : SimpleGraph (Fin b)))).ConnectedComponent = r + 1 := by
  let Γ := (⊤ : SimpleGraph (Fin a)) ⊕g ((⊥ : SimpleGraph (Fin r)) □ (⊤ : SimpleGraph (Fin b)))
  let e : Γ.ConnectedComponent ≃ Unit ⊕ Fin r :=
    { toFun := fun c ↦ c.lift (fun | Sum.inl _ => Sum.inl () | Sum.inr (t, _) => Sum.inr t)
        (fun x y h _ ↦ by
          rcases sum_boxProd_top_reachable_iff.mp h.reachable with
            ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> rfl)
      invFun := fun
        | Sum.inl () => Γ.connectedComponentMk (Sum.inl ⟨0, ha⟩)
        | Sum.inr t => Γ.connectedComponentMk (Sum.inr (t, ⟨0, hb⟩))
      left_inv := fun c ↦ c.ind fun x ↦ by
        rcases x with i | ⟨t, j⟩
        · exact ConnectedComponent.sound (sum_boxProd_top_reachable_iff.mpr
            (Or.inl ⟨⟨0, ha⟩, i, rfl, rfl⟩))
        · exact ConnectedComponent.sound (sum_boxProd_top_reachable_iff.mpr
            (Or.inr ⟨t, ⟨0, hb⟩, j, rfl, rfl⟩))
      right_inv := by rintro (⟨⟩ | t) <;> rfl }
  rw [Nat.card_congr e]; simp [Nat.add_comm]

end DisjointCliques

end SimpleGraph

/-! ### Metacyclicity of Finite Z-Groups and Square-Free Order Groups -/

namespace Group

section ZGroupMetacyclic

variable {G : Type*} [Group G]

/-- Every finite Z-group (a finite group whose Sylow subgroups are all cyclic) is metacyclic. -/
theorem isMetacyclic_of_isZGroup [Finite G] [IsZGroup G] : _root_.Group.IsMetacyclic G := by
  have : IsCyclic (commutator G) := IsZGroup.isCyclic_commutator G
  have : IsCyclic (G ⧸ commutator G) := IsZGroup.isCyclic_abelianization
  exact _root_.Group.IsMetacyclic.of_normal_isCyclic_quotient (commutator G)

/-- Every group of square-free finite order is metacyclic. -/
theorem isMetacyclic_of_squarefree (hG : Squarefree (Nat.card G)) :
    _root_.Group.IsMetacyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero hG.ne_zero
  have : IsZGroup G := IsZGroup.of_squarefree hG
  exact isMetacyclic_of_isZGroup

end ZGroupMetacyclic

/-! ### Intended-Domain Witnesses -/

section Witnesses

private lemma natCard_connectedComponent_ne_of_uniform {V : Type*} [Finite V]
    (Γ : SimpleGraph V) (c₀ : Γ.ConnectedComponent) {a b r : ℕ} (hb_pos : 0 < b)
    (ha : Nat.card c₀.supp = a)
    (hb : ∀ c : Γ.ConnectedComponent, c ≠ c₀ → Nat.card c.supp = b)
    (htot : Nat.card V = a + r * b) :
    Nat.card {c : Γ.ConnectedComponent // c ≠ c₀} = r := by
  classical
  have : Finite Γ.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype Γ.ConnectedComponent := Fintype.ofFinite _
  have hsum := _root_.SimpleGraph.sum_connectedComponent_ncard_supp Γ
  rw [htot] at hsum
  have hsplit : c₀.supp.ncard + ∑ c ∈ Finset.univ.erase c₀, c.supp.ncard = a + r * b :=
    (Finset.add_sum_erase Finset.univ (fun c : Γ.ConnectedComponent ↦ c.supp.ncard)
      (Finset.mem_univ c₀)).trans hsum
  have hc0 : c₀.supp.ncard = a := by rw [← Nat.card_coe_set_eq]; exact ha
  have hrest : ∑ c ∈ Finset.univ.erase c₀, c.supp.ncard = (Finset.univ.erase c₀).card * b := by
    calc
      ∑ c ∈ Finset.univ.erase c₀, c.supp.ncard
          = ∑ _c ∈ Finset.univ.erase c₀, b := Finset.sum_congr rfl fun c hc ↦ by
            rw [← Nat.card_coe_set_eq]
            exact hb c (Finset.ne_of_mem_erase hc)
      _ = (Finset.univ.erase c₀).card * b := by simp
  have hmul : (Finset.univ.erase c₀).card * b = r * b := by omega
  have hcard_erase : (Finset.univ.erase c₀).card = r := Nat.eq_of_mul_eq_mul_right hb_pos hmul
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun c ↦ c ≠ c₀) = Finset.univ.erase c₀ := by
    ext c; simp [Finset.mem_erase]
  rw [hfilt, hcard_erase]

private lemma natCard_centralizer_sub_center_of_decidable {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [IsACGroup G] (p : G → Prop) [DecidablePred p]
    (hp : ∀ x : G, x ∈ Subgroup.center G ↔ p x) (u : {g : G // g ∉ Subgroup.center G}) :
    Nat.card ((commutingGraph G).connectedComponentMk u).supp =
      (Finset.univ.filter (fun x : G ↦ ¬ p x ∧ x * u.val = u.val * x)).card := by
  rw [IsACGroup.connectedComponent_supp_eq u]
  let e : ({v : {g : G // g ∉ Subgroup.center G} | v.val ∈ Subgroup.centralizer {u.val}} : Set _) ≃
      {x : G // ¬ p x ∧ x * u.val = u.val * x} :=
    { toFun := fun v ↦ ⟨v.val.val, fun h ↦ v.val.property ((hp v.val.val).mpr h),
        Subgroup.mem_centralizer_singleton_iff.mp v.property⟩
      invFun := fun x ↦ ⟨⟨x.val, fun h ↦ x.property.1 ((hp x.val).mp h)⟩,
        Subgroup.mem_centralizer_singleton_iff.mpr x.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! #### Witness 1: Symmetric group `Equiv.Perm (Fin 3)` ($S_3$) -/

private lemma mem_center_perm_fin_three_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ Subgroup.center (Equiv.Perm (Fin 3)) ↔ σ = 1 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun hσ ↦ ?_, fun h x ↦ by simp [h]⟩
  have h1 : Equiv.swap (0 : Fin 3) 1 * σ = σ * Equiv.swap 0 1 := hσ _
  have h2 : Equiv.swap (1 : Fin 3) 2 * σ = σ * Equiv.swap 1 2 := hσ _
  revert σ
  decide

/-- The symmetric group `Equiv.Perm (Fin 3)` ($S_3$) is non-abelian. -/
theorem not_isMulCommutative_perm_fin_three : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := fun h ↦
  absurd (h.is_comm.comm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)) (by decide)

/-- The symmetric group `Equiv.Perm (Fin 3)` ($S_3$) is an AC-group. -/
theorem isACGroup_perm_fin_three : IsACGroup (Equiv.Perm (Fin 3)) := by
  refine ⟨fun g hg ↦ ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩⟩
  have hdec : ∀ x y z : Equiv.Perm (Fin 3), x ≠ 1 → y * x = x * y → z * x = x * z → y * z = z * y :=
    by decide
  exact hdec g a.val b.val (fun h ↦ hg (h ▸ one_mem _))
    (Subgroup.mem_centralizer_singleton_iff.mp a.property)
        (Subgroup.mem_centralizer_singleton_iff.mp b.property)

/-- The commuting graph of `Equiv.Perm (Fin 3)` ($S_3$) is disconnected. -/
theorem not_connected_commutingGraph_perm_fin_three :
    ¬ (commutingGraph (Equiv.Perm (Fin 3))).Connected := by
  have : IsACGroup (Equiv.Perm (Fin 3)) := isACGroup_perm_fin_three
  exact IsACGroup.not_connected_commutingGraph not_isMulCommutative_perm_fin_three

/-- The commuting graph of `Equiv.Perm (Fin 3)` ($S_3$) is isomorphic to $K_2 \oplus 3 K_1$:
one component of size `2` (the two $3$-cycles) and `3` isolated vertices (the three
transpositions). -/
theorem nonempty_iso_commutingGraph_perm_fin_three :
    Nonempty (commutingGraph (Equiv.Perm (Fin 3)) ≃g
      (⊤ : SimpleGraph (Fin 2)) ⊕g ((⊥ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 1)))) := by
  have hAC : IsACGroup (Equiv.Perm (Fin 3)) := isACGroup_perm_fin_three
  have hcomp :=
    (isACGroup_iff_forall_connectedComponent_toSimpleGraph_eq_top (Equiv.Perm (Fin 3))).mp hAC
  let σ₃ : Equiv.Perm (Fin 3) := c[(0 : Fin 3), 1, 2]
  have hσ₃ : σ₃ ∉ Subgroup.center (Equiv.Perm (Fin 3)) := by
    rw [mem_center_perm_fin_three_iff]; decide
  let u₀ : {g : Equiv.Perm (Fin 3) // g ∉ Subgroup.center (Equiv.Perm (Fin 3))} := ⟨σ₃, hσ₃⟩
  let c₀ := (commutingGraph (Equiv.Perm (Fin 3))).connectedComponentMk u₀
  have ha : Nat.card c₀.supp = 2 := by
    rw [natCard_centralizer_sub_center_of_decidable (· = 1) mem_center_perm_fin_three_iff u₀]
    change (Finset.univ.filter (fun x : Equiv.Perm (Fin 3) ↦ ¬ x = 1 ∧ x * σ₃ = σ₃ * x)).card = 2
    decide
  have hcomp_ne_one : ∀ c : (commutingGraph (Equiv.Perm (Fin 3))).ConnectedComponent,
      c ≠ c₀ → Nat.card c.supp = 1 := by
    intro c hne
    obtain ⟨u, rfl⟩ := c.exists_rep
    have hnc : u.val * σ₃ ≠ σ₃ * u.val := fun hc ↦
      hne (_root_.SimpleGraph.ConnectedComponent.sound
        (((isACGroup_iff_reachable_iff_commute _).mp hAC u u₀).mpr hc))
    change Nat.card ((commutingGraph (Equiv.Perm (Fin 3))).connectedComponentMk u).supp = 1
    rw [natCard_centralizer_sub_center_of_decidable (· = 1) mem_center_perm_fin_three_iff u]
    have hdec : ∀ y : Equiv.Perm (Fin 3), y ≠ 1 → y * σ₃ ≠ σ₃ * y →
        (Finset.univ.filter (fun x : Equiv.Perm (Fin 3) ↦ ¬ x = 1 ∧ x * y = y * x)).card = 1 := by
      decide
    exact hdec u.val (fun h ↦ u.property (h ▸ one_mem _)) hnc
  have htot : Nat.card {g : Equiv.Perm (Fin 3) // g ∉ Subgroup.center (Equiv.Perm (Fin 3))} =
      2 + 3 * 1 := by
    rw [natCard_nonCentral]
    have hcenter : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
      ext σ; exact mem_center_perm_fin_three_iff σ
    have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have hcardBot : Nat.card (⊥ : Subgroup (Equiv.Perm (Fin 3))) = 1 := by simp
    rw [hcenter, hcardS3, hcardBot]
  have hr := natCard_connectedComponent_ne_of_uniform (commutingGraph (Equiv.Perm (Fin 3)))
    c₀ Nat.one_pos ha hcomp_ne_one htot
  exact SimpleGraph.nonempty_iso_sum_boxProd_of_forall_toSimpleGraph_eq_top
    (commutingGraph (Equiv.Perm (Fin 3))) hcomp c₀ ha hr hcomp_ne_one

/-- The commuting graph of `Equiv.Perm (Fin 3)` ($S_3$) has exactly `4` connected components. -/
theorem natCard_connectedComponent_commutingGraph_perm_fin_three :
    Nat.card (commutingGraph (Equiv.Perm (Fin 3))).ConnectedComponent = 4 := by
  obtain ⟨φ⟩ := nonempty_iso_commutingGraph_perm_fin_three
  rw [Nat.card_congr φ.connectedComponentEquiv]
  exact SimpleGraph.natCard_connectedComponent_sum_boxProd_top (by decide) (by decide)

/-! #### Witness 2: Dihedral group `DihedralGroup 4` ($D_8$) -/

private lemma mem_center_dihedralGroup_four_iff (x : DihedralGroup 4) :
    x ∈ Subgroup.center (DihedralGroup 4) ↔
      x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    have h1 : DihedralGroup.r 1 * x = x * DihedralGroup.r 1 := hx _
    have h2 : DihedralGroup.sr 0 * x = x * DihedralGroup.sr 0 := hx _
    revert x
    decide
  · rintro (rfl | rfl) y <;> revert y <;> decide

/-- The dihedral group `DihedralGroup 4` ($D_8$) is non-abelian. -/
theorem not_isMulCommutative_dihedralGroup_four : ¬ IsMulCommutative (DihedralGroup 4) := fun h ↦
  absurd (h.is_comm.comm (DihedralGroup.r (1 : ZMod 4)) (DihedralGroup.sr 0)) (by decide)

/-- The dihedral group `DihedralGroup 4` ($D_8$) is an AC-group. -/
theorem isACGroup_dihedralGroup_four : IsACGroup (DihedralGroup 4) := by
  refine ⟨fun g hg ↦ ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩⟩
  have hdec : ∀ x y z : DihedralGroup 4,
      ¬ (x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2) →
        y * x = x * y → z * x = x * z → y * z = z * y := by
    decide
  exact hdec g a.val b.val (by rwa [← mem_center_dihedralGroup_four_iff])
    (Subgroup.mem_centralizer_singleton_iff.mp a.property)
        (Subgroup.mem_centralizer_singleton_iff.mp b.property)

/-- The commuting graph of `DihedralGroup 4` ($D_8$) is disconnected. -/
theorem not_connected_commutingGraph_dihedralGroup_four :
    ¬ (commutingGraph (DihedralGroup 4)).Connected := by
  have : IsACGroup (DihedralGroup 4) := isACGroup_dihedralGroup_four
  exact IsACGroup.not_connected_commutingGraph not_isMulCommutative_dihedralGroup_four

/-- The commuting graph of `DihedralGroup 4` ($D_8$) is isomorphic to $K_2 \oplus 2 K_2$:
three disjoint edges (corresponding to the two rotations of order `4` and the two non-central
conjugacy pairs of reflections). -/
theorem nonempty_iso_commutingGraph_dihedralGroup_four :
    Nonempty (commutingGraph (DihedralGroup 4) ≃g
      (⊤ : SimpleGraph (Fin 2)) ⊕g ((⊥ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2)))) := by
  have hAC : IsACGroup (DihedralGroup 4) := isACGroup_dihedralGroup_four
  have hcomp :=
    (isACGroup_iff_forall_connectedComponent_toSimpleGraph_eq_top (DihedralGroup 4)).mp hAC
  have hr1 : DihedralGroup.r (1 : ZMod 4) ∉ Subgroup.center (DihedralGroup 4) := by
    rw [mem_center_dihedralGroup_four_iff]; decide
  let u₀ : {g : DihedralGroup 4 // g ∉ Subgroup.center (DihedralGroup 4)} :=
    ⟨DihedralGroup.r 1, hr1⟩
  let c₀ := (commutingGraph (DihedralGroup 4)).connectedComponentMk u₀
  have hsupp_card : ∀ u : {g : DihedralGroup 4 // g ∉ Subgroup.center (DihedralGroup 4)},
      Nat.card ((commutingGraph (DihedralGroup 4)).connectedComponentMk u).supp = 2 := by
    intro u
    rw [natCard_centralizer_sub_center_of_decidable
      (fun x : DihedralGroup 4 ↦ x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2)
      mem_center_dihedralGroup_four_iff u]
    have hdec : ∀ y : DihedralGroup 4, ¬ (y = DihedralGroup.r 0 ∨ y = DihedralGroup.r 2) →
        (Finset.univ.filter (fun x : DihedralGroup 4 ↦
          ¬ (x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2) ∧ x * y = y * x)).card = 2 := by
      decide
    exact hdec u.val (by have h := u.property; rwa [mem_center_dihedralGroup_four_iff] at h)
  have ha : Nat.card c₀.supp = 2 := hsupp_card u₀
  have hb : ∀ c : (commutingGraph (DihedralGroup 4)).ConnectedComponent,
      c ≠ c₀ → Nat.card c.supp = 2 := by
    intro c _; obtain ⟨u, rfl⟩ := c.exists_rep; exact hsupp_card u
  have htot : Nat.card {g : DihedralGroup 4 // g ∉ Subgroup.center (DihedralGroup 4)} =
      2 + 2 * 2 := by
    rw [natCard_nonCentral]
    have hcard_center : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
      let e : Subgroup.center (DihedralGroup 4) ≃
          {x : DihedralGroup 4 // x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2} :=
        { toFun := fun x ↦ ⟨x.val, (mem_center_dihedralGroup_four_iff x.val).mp x.property⟩
          invFun := fun x ↦ ⟨x.val, (mem_center_dihedralGroup_four_iff x.val).mpr x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide
    have hcardD8 : Nat.card (DihedralGroup 4) = 8 := by
      rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    omega
  have hr := natCard_connectedComponent_ne_of_uniform (commutingGraph (DihedralGroup 4))
    c₀ (by decide) ha hb htot
  exact SimpleGraph.nonempty_iso_sum_boxProd_of_forall_toSimpleGraph_eq_top
    (commutingGraph (DihedralGroup 4)) hcomp c₀ ha hr hb

/-- The commuting graph of `DihedralGroup 4` ($D_8$) has exactly `3` connected components. -/
theorem natCard_connectedComponent_commutingGraph_dihedralGroup_four :
    Nat.card (commutingGraph (DihedralGroup 4)).ConnectedComponent = 3 := by
  obtain ⟨φ⟩ := nonempty_iso_commutingGraph_dihedralGroup_four
  rw [Nat.card_congr φ.connectedComponentEquiv]
  exact SimpleGraph.natCard_connectedComponent_sum_boxProd_top (by decide) (by decide)

/-! #### Witness 3: Symmetric group `Equiv.Perm (Fin 4)` ($S_4$) -/

/-- The symmetric group `Equiv.Perm (Fin 4)` ($S_4$) is non-abelian. -/
theorem not_isMulCommutative_perm_fin_four : ¬ IsMulCommutative (Equiv.Perm (Fin 4)) := fun h ↦
  absurd (h.is_comm.comm (Equiv.swap (0 : Fin 4) 1) (Equiv.swap 1 2)) (by decide)

/-- The symmetric group `Equiv.Perm (Fin 4)` ($S_4$) is not an AC-group: the non-central double
transposition `(0 1)(2 3)` commutes with both `(0 1)` and `(0 2)(1 3)`, which do not commute with
each other. -/
theorem not_isACGroup_perm_fin_four : ¬ IsACGroup (Equiv.Perm (Fin 4)) := by
  intro hAC
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hg : g ∉ Subgroup.center (Equiv.Perm (Fin 4)) := fun hc ↦
    absurd ((Subgroup.mem_center_iff.mp hc) (Equiv.swap (0 : Fin 4) 2)) (by decide)
  have ha : a ∈ Subgroup.centralizer {g} :=
    Subgroup.mem_centralizer_singleton_iff.mpr (show a * g = g * a by decide)
  have hb : b ∈ Subgroup.centralizer {g} :=
    Subgroup.mem_centralizer_singleton_iff.mpr (show b * g = g * b by decide)
  have hcomm := hAC.centralizer_isMulCommutative g hg
  have hab : a * b = b * a := congrArg Subtype.val (hcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  exact absurd hab (by decide)

end Witnesses

end Group

end PaperLib
