module

public import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.WalkProjection

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Walk Joints, Off-Walk Supercomponents, and Supercomponent Separation

This module develops the parametric joint and supercomponent amalgamation theory under standard
Lean axioms for a shortest `S`–`T` walk `R` in a connected simple graph `G`, given a family `D` of
connected components of `G - {x | G.walkDist R x ≤ c}`:

1. **Off-walk component separation and touch lower bounds**:
   `PaperLib.SimpleGraph.offWalkComp_dist_ge` shows `s - 2 * c + 2 ≤ G.dist u₁ u₂` between
   vertices in off-walk components `C₁` and `C₂` whose walk-projection intervals satisfy
   `s ≤ a(C₂) - b(C₁)`, and `PaperLib.SimpleGraph.card_ge_of_le_walkJointTouch_card` proves
   `s - 2 * c + 1 ≤ X.card` whenever a connected set `X` touches at least `k + 1` components of
   a `(k, s)`-separated family.
2. **Parametric walk joints and supercomponents**: `PaperLib.SimpleGraph.walkJointTouch`,
   `PaperLib.SimpleGraph.IsWalkJoint` (with touch/cardinality thresholds `(m₁, b₁, m₂, b₂)`),
   `PaperLib.SimpleGraph.walkJointSet`, `PaperLib.SimpleGraph.offWalkCompUnion`,
   `PaperLib.SimpleGraph.superCompUnion_walkDist_ge`,
   `PaperLib.SimpleGraph.offWalkComp_subset_superComp`,
   `PaperLib.SimpleGraph.not_adj_of_ne_superComp`, and
   `PaperLib.SimpleGraph.exists_offWalkCompUnion_mem_superComp`.
3. **Supercomponent distance and bridge-walk separation**:
   `PaperLib.SimpleGraph.superComp_dist_ge` establishes parametric walk-length lower bounds across
   distinct supercomponents, and `PaperLib.SimpleGraph.superComp_to_walk_dist_ge` proves
   `d ≤ G.dist f₁ z` from any supercomponent `F₁` to any `G`-walk of length `≤ c + 1` joining a
   distinct supercomponent `F₂` to `R`.

## Main declarations

* `PaperLib.SimpleGraph.offWalkComp_dist_ge`,
  `PaperLib.SimpleGraph.card_ge_of_le_walkJointTouch_card`.
* `PaperLib.SimpleGraph.walkJointTouch`, `PaperLib.SimpleGraph.mem_walkJointTouch_iff`,
  `PaperLib.SimpleGraph.walkJointTouch_mono`.
* `PaperLib.SimpleGraph.IsWalkJoint`, `PaperLib.SimpleGraph.isWalkJoint_iff`,
  `PaperLib.SimpleGraph.IsWalkJoint.card_le`, `PaperLib.SimpleGraph.IsWalkJoint.touch_card_ge`,
  `PaperLib.SimpleGraph.IsWalkJoint.dist_walkDist_ge`.
* `PaperLib.SimpleGraph.walkJointSet`, `PaperLib.SimpleGraph.mem_walkJointSet_iff`,
  `PaperLib.SimpleGraph.offWalkCompUnion`, `PaperLib.SimpleGraph.mem_offWalkCompUnion_iff`.
* `PaperLib.SimpleGraph.superCompUnion_walkDist_ge`,
  `PaperLib.SimpleGraph.offWalkComp_subset_superComp`,
  `PaperLib.SimpleGraph.not_adj_of_ne_superComp`, `PaperLib.SimpleGraph.superComp_dist_ge`,
  `PaperLib.SimpleGraph.superComp_to_walk_dist_ge`,
  `PaperLib.SimpleGraph.exists_offWalkCompUnion_mem_superComp`.

## References

* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017 (`doi:10.1007/978-3-662-53622-3`).
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007 (`doi:10.1007/978-1-84628-970-5`).
* K. Menger, "Zur allgemeinen Kurventheorie", *Fund. Math.* **10** (1927), 96–115
  (`doi:10.4064/fm-10-1-96-115`).
* R. Aharoni and E. Berger, "Menger's theorem for infinite graphs", *Invent. Math.* **176**
  (2009), 1–62 (`doi:10.1007/s00222-008-0157-3`).
* T. Nguyen, A. Scott, and P. Seymour, "A counterexample to the coarse Menger conjecture",
  *J. Combin. Theory Ser. B* **173** (2025), 59–82 (`doi:10.1016/j.jctb.2025.01.004`).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section Supercomponent

variable {V : Type*} {G : SimpleGraph V} {S T : Set V}

private lemma induce_reachable_of_subset {U Y : Set V} (hsub : U ⊆ Y)
    {a b : V} (haU : a ∈ U) (hbU : b ∈ U)
    (hreach : (G.induce U).Reachable ⟨a, haU⟩ ⟨b, hbU⟩) :
    (G.induce Y).Reachable ⟨a, hsub haU⟩ ⟨b, hsub hbU⟩ := by
  obtain ⟨p⟩ := hreach
  have hpY : ∀ z ∈ (p.map (Embedding.induce U).toHom).support, z ∈ Y := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, _, rfl⟩ := hz
    exact hsub w.property
  exact Walk.reachable ((p.map (Embedding.induce U).toHom).induce Y hpY)

private lemma walk_isPath_getVert_inj {u v : V} (p : G.Walk u v) (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) : i = j := by
  rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
  exact hp.support_nodup.getElem_inj_iff.mp heq

private lemma walk_induce_getVert_reachable {u v : V} (p : G.Walk u v) {Y : Set V}
    {lo i j hi : ℕ} (hli : lo ≤ i) (hij : i ≤ j) (hjhi : j ≤ hi)
    (hpY : ∀ r, lo ≤ r → r ≤ hi → p.getVert r ∈ Y) :
    (G.induce Y).Reachable ⟨p.getVert i, hpY i hli (hij.trans hjhi)⟩
      ⟨p.getVert j, hpY j (hli.trans hij) hjhi⟩ := by
  let sub := (p.drop i).take (j - i)
  have hsub_sup : ∀ z ∈ sub.support, z ∈ Y := fun z hz ↦ by
    obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hlen : sub.length ≤ j - i := by
      simp only [sub, Walk.take_length, Walk.drop_length]; exact Nat.min_le_left _ _
    have hr' : r ≤ j - i := hr.trans hlen
    simp only [sub, Walk.take_getVert, Walk.drop_getVert]
    exact hpY _ (by omega) (by omega)
  have hs1 : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  exact Walk.reachable ((sub.induce Y hsub_sup).copy rfl (Subtype.ext hs1))

private lemma exists_surface_dist_le_of_walk_exit {a b u v : V} (R : G.Walk u v)
    (hconn : G.Connected) {c : ℕ} (p : G.Walk a b) (ha : G.walkDist R a ≤ c)
    (hb : c < G.walkDist R b) :
    ∃ s : V, G.walkDist R s = c ∧ G.dist a s + 1 ≤ p.length := by
  obtain ⟨s, x, q₁, hadj, q₂, hde, hs, hx, _⟩ :=
    exists_first_crossing (fun z ↦ G.walkDist R z ≤ c) p ha (Nat.not_le_of_lt hb)
  have hlen : q₁.length + 1 ≤ p.length := by
    rw [hde, Walk.length_append, Walk.length_cons]
    omega
  exact ⟨s, (offWalkSurface_adj R hconn hs hx hadj).1,
    le_trans (Nat.add_le_add_right (G.dist_le q₁) 1) hlen⟩

/-- For two off-walk components `C₁` and `C₂` of `G - {x | G.walkDist R x ≤ c}` whose projection
intervals satisfy `(s : ℤ) ≤ a(C₂) - b(C₁)` with `0 < s`, any vertices `u₁ ∈ V(C₁)` and
`u₂ ∈ V(C₂)` lie at distance at least `s - 2 * c + 2`. -/
theorem offWalkComp_dist_ge {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c s : ℕ} (hs : 0 < s) (hST : Disjoint S T)
    {C₁ C₂ : (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    (hsep : (s : ℤ) ≤
      G.walkIntervalMin R S c (Subtype.val '' C₂.supp) -
        G.walkIntervalMax R T c (Subtype.val '' C₁.supp))
    {u₁ u₂ : V} (hu₁ : u₁ ∈ Subtype.val '' C₁.supp)
    (hu₂ : u₂ ∈ Subtype.val '' C₂.supp) :
    s - 2 * c + 2 ≤ G.dist u₁ u₂ := by
  classical
  let Wset : Set V := {x : V | G.walkDist R x ≤ c}
  have hC₁_ne_C₂ : C₁ ≠ C₂ := fun heq ↦ by
    subst heq
    have hbnd :=
      walkIntervalMin_le_walkIntervalMax R c hST (C₁.nonempty_supp.image Subtype.val)
    omega
  obtain ⟨p, hp⟩ := (hconn u₁ u₂).exists_walk_length_eq_dist
  have hp_hit : ∃ m ∈ p.support, m ∈ Wset := by
    by_contra hno; push Not at hno
    obtain ⟨⟨u₁', hu₁'⟩, hu₁_supp, rfl⟩ := hu₁
    obtain ⟨⟨u₂', hu₂'⟩, hu₂_supp, rfl⟩ := hu₂
    have hm1 : (G.induce Wsetᶜ).connectedComponentMk ⟨u₁', hu₁'⟩ = C₁ :=
      (ConnectedComponent.mem_supp_iff _ _).mp hu₁_supp
    have hm2 : (G.induce Wsetᶜ).connectedComponentMk ⟨u₂', hu₂'⟩ = C₂ :=
      (ConnectedComponent.mem_supp_iff _ _).mp hu₂_supp
    exact hC₁_ne_C₂ (hm1.symm.trans
      ((ConnectedComponent.sound (Walk.reachable (p.induce Wsetᶜ hno))).trans hm2))
  obtain ⟨m, hm_sup, hmW⟩ := hp_hit
  let p₁ := p.takeUntil m hm_sup
  let p₂ := p.dropUntil m hm_sup
  have hplen : p₁.length + p₂.length = p.length := by
    have hspec := p.take_spec hm_sup
    conv_rhs => rw [← hspec, Walk.length_append]
  have hu₁nW : u₁ ∉ Wset := by obtain ⟨⟨x, hx⟩, _, rfl⟩ := hu₁; exact hx
  have hu₂nW : u₂ ∉ Wset := by obtain ⟨⟨x, hx⟩, _, rfl⟩ := hu₂; exact hx
  obtain ⟨x₁, w₁, q₁, hadj₁, q₁', hde₁, hx₁, hw₁, hq₁⟩ :=
    exists_first_crossing (fun z ↦ z ∉ Wset) p₁ hu₁nW (not_not.mpr hmW)
  obtain ⟨x₂, w₂, r₁, hadj₂, r₁', hde₂, hx₂, hw₂, hr₁⟩ :=
    exists_first_crossing (fun z ↦ z ∉ Wset) p₂.reverse hu₂nW (not_not.mpr hmW)
  have hw₁W : G.walkDist R w₁ ≤ c := not_not.mp hw₁
  have hw₂W : G.walkDist R w₂ ≤ c := not_not.mp hw₂
  obtain ⟨hdw₁, hdx₁⟩ := offWalkSurface_adj R hconn hw₁W hx₁ hadj₁.symm
  obtain ⟨hdw₂, hdx₂⟩ := offWalkSurface_adj R hconn hw₂W hx₂ hadj₂.symm
  have hx₁_C₁ : x₁ ∈ Subtype.val '' C₁.supp := by
    obtain ⟨⟨u₁', hu₁'⟩, hu₁_supp, rfl⟩ := hu₁
    have heq : (G.induce Wsetᶜ).connectedComponentMk ⟨x₁, hx₁⟩ =
        (G.induce Wsetᶜ).connectedComponentMk ⟨u₁', hu₁'⟩ :=
      ConnectedComponent.sound (Walk.reachable (q₁.induce Wsetᶜ hq₁)).symm
    have hm1 : (G.induce Wsetᶜ).connectedComponentMk ⟨u₁', hu₁'⟩ = C₁ :=
      (ConnectedComponent.mem_supp_iff _ _).mp hu₁_supp
    exact ⟨⟨x₁, hx₁⟩, (ConnectedComponent.mem_supp_iff _ _).mpr (heq.trans hm1), rfl⟩
  have hx₂_C₂ : x₂ ∈ Subtype.val '' C₂.supp := by
    obtain ⟨⟨u₂', hu₂'⟩, hu₂_supp, rfl⟩ := hu₂
    have heq : (G.induce Wsetᶜ).connectedComponentMk ⟨x₂, hx₂⟩ =
        (G.induce Wsetᶜ).connectedComponentMk ⟨u₂', hu₂'⟩ :=
      ConnectedComponent.sound (Walk.reachable (r₁.induce Wsetᶜ hr₁)).symm
    have hm2 : (G.induce Wsetᶜ).connectedComponentMk ⟨u₂', hu₂'⟩ = C₂ :=
      (ConnectedComponent.mem_supp_iff _ _).mp hu₂_supp
    exact ⟨⟨x₂, hx₂⟩, (ConnectedComponent.mem_supp_iff _ _).mpr (heq.trans hm2), rfl⟩
  have hk₁_le_bx₁ : G.walkMaxIdx R w₁ ≤ G.walkMaxIdx R x₁ := by
    apply le_walkMaxIdx_of_eq R (walkMaxIdx_le R w₁)
    have htri : G.dist x₁ (R.getVert (G.walkMaxIdx R w₁)) ≤
        G.dist x₁ w₁ + G.dist w₁ (R.getVert (G.walkMaxIdx R w₁)) := hconn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hadj₁, dist_walkMaxIdx, hdw₁] at htri
    have hge := walkDist_le_dist R x₁ (walkMaxIdx_le R w₁)
    omega
  have hk₂_ge_ax₂ : G.walkMinIdx R x₂ ≤ G.walkMinIdx R w₂ := by
    apply walkMinIdx_le_of_eq R (walkMinIdx_le R w₂)
    have htri : G.dist x₂ (R.getVert (G.walkMinIdx R w₂)) ≤
        G.dist x₂ w₂ + G.dist w₂ (R.getVert (G.walkMinIdx R w₂)) := hconn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hadj₂, dist_walkMinIdx, hdw₂] at htri
    have hge := walkDist_le_dist R x₂ (walkMinIdx_le R w₂)
    omega
  have hx₁T : ¬ (x₁ ∈ T ∧ c + 4 ≤ G.walkDist R x₁) := fun ⟨_, hd⟩ ↦ by omega
  have hx₂S : ¬ (x₂ ∈ S ∧ c + 4 ≤ G.walkDist R x₂) := fun ⟨_, hd⟩ ↦ by omega
  have hb_k1 : (G.walkMaxIdx R w₁ : ℤ) + 1 ≤
      G.walkIntervalMax R T c (Subtype.val '' C₁.supp) := by
    have hle := le_walkIntervalMax_of_mem R c hST hx₁_C₁
    have hcoord := walkRightCoord_eq_succ_of_not R c hx₁T
    omega
  have ha_k2 : G.walkIntervalMin R S c (Subtype.val '' C₂.supp) ≤
      (G.walkMinIdx R w₂ : ℤ) + 1 := by
    have hle := walkIntervalMin_le_of_mem R c hST hx₂_C₂
    have hcoord := walkLeftCoord_eq_succ_of_not R c hx₂S
    omega
  have hp1_len : q₁'.length + 1 ≤ p₁.length := by
    rw [hde₁, Walk.length_append, Walk.length_cons]
    omega
  have hp2_len : r₁'.length + 1 ≤ p₂.length := by
    have hr : p₂.reverse.length = p₂.length := Walk.length_reverse p₂
    rw [← hr, hde₂, Walk.length_append, Walk.length_cons]
    omega
  have hw12 : G.dist w₁ w₂ ≤ q₁'.length + r₁'.length := by
    simpa [Walk.length_append, Walk.length_reverse] using G.dist_le (q₁'.append r₁'.reverse)
  have hk_dist : G.dist (R.getVert (G.walkMaxIdx R w₁)) (R.getVert (G.walkMinIdx R w₂)) =
      Int.natAbs ((G.walkMinIdx R w₂ : ℤ) - G.walkMaxIdx R w₁) :=
    walk_dist_getVert R hRdist hu hv (walkMaxIdx_le R w₁) (walkMinIdx_le R w₂)
  have htri1 : G.dist (R.getVert (G.walkMaxIdx R w₁)) (R.getVert (G.walkMinIdx R w₂)) ≤
      G.dist (R.getVert (G.walkMaxIdx R w₁)) w₁ +
        (G.dist w₁ w₂ + G.dist w₂ (R.getVert (G.walkMinIdx R w₂))) := calc
    G.dist (R.getVert (G.walkMaxIdx R w₁)) (R.getVert (G.walkMinIdx R w₂))
        ≤ G.dist (R.getVert (G.walkMaxIdx R w₁)) w₁ +
            G.dist w₁ (R.getVert (G.walkMinIdx R w₂)) := hconn.dist_triangle
    _ ≤ G.dist (R.getVert (G.walkMaxIdx R w₁)) w₁ +
          (G.dist w₁ w₂ + G.dist w₂ (R.getVert (G.walkMinIdx R w₂))) :=
        Nat.add_le_add_left hconn.dist_triangle _
  have hw1_k1 : G.dist (R.getVert (G.walkMaxIdx R w₁)) w₁ = c := by
    rw [SimpleGraph.dist_comm, dist_walkMaxIdx, hdw₁]
  have hw2_k2 : G.dist w₂ (R.getVert (G.walkMinIdx R w₂)) = c := by
    rw [dist_walkMinIdx, hdw₂]
  omega

/-- Indices `i : Fin t` whose off-walk component `D i` has a vertex adjacent to some vertex of
the finite vertex set `X`. -/
@[expose] noncomputable def walkJointTouch (G : SimpleGraph V) {u v : V} (R : G.Walk u v)
    (c t : ℕ) (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (X : Finset V) : Finset (Fin t) :=
  @Finset.filter (Fin t) (fun i ↦ ∃ x ∈ X, ∃ y ∈ Subtype.val '' (D i).supp, G.Adj x y)
    (Classical.decPred _) Finset.univ

lemma mem_walkJointTouch_iff {u v : V} (R : G.Walk u v) (c t : ℕ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    {X : Finset V} {i : Fin t} :
    i ∈ walkJointTouch G R c t D X ↔
      ∃ x ∈ X, ∃ y ∈ Subtype.val '' (D i).supp, G.Adj x y := by
  simp [walkJointTouch]

@[gcongr] lemma walkJointTouch_mono {u v : V} (R : G.Walk u v) (c t : ℕ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    {X₁ X₂ : Finset V} (hsub : X₁ ⊆ X₂) :
    walkJointTouch G R c t D X₁ ⊆ walkJointTouch G R c t D X₂ := by
  intro i hi
  obtain ⟨x, hx, y, hy, hadj⟩ := (mem_walkJointTouch_iff R c t D).mp hi
  exact (mem_walkJointTouch_iff R c t D).mpr ⟨x, hsub hx, y, hy, hadj⟩

/-- If `D` is a `(k, s)`-separated family of off-walk components with `0 < s` and a finite
connected set `X` touches at least `k + 1` members of `D`, then `s - 2 * c + 1 ≤ X.card`. -/
theorem card_ge_of_le_walkJointTouch_card {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c s k t : ℕ} (hs : 0 < s) (hST : Disjoint S T)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (hD_sep : ∀ i j : Fin t, (i : ℕ) + k ≤ (j : ℕ) →
      (s : ℤ) ≤
        G.walkIntervalMin R S c (Subtype.val '' (D j).supp) -
          G.walkIntervalMax R T c (Subtype.val '' (D i).supp))
    {X : Finset V} (hXconn : (G.induce (X : Set V)).Connected)
    (hcard : k + 1 ≤ (walkJointTouch G R c t D X).card) :
    s - 2 * c + 1 ≤ X.card := by
  classical
  have hne : (walkJointTouch G R c t D X).Nonempty := Finset.card_pos.mp (by omega)
  let i := (walkJointTouch G R c t D X).min' hne
  let j := (walkJointTouch G R c t D X).max' hne
  have hij : (i : ℕ) + k ≤ (j : ℕ) := by
    have hsub :
        (walkJointTouch G R c t D X).image Fin.val ⊆ Finset.Icc (i : ℕ) (j : ℕ) := by
      intro n hn
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨(walkJointTouch G R c t D X).min'_le k' hk',
        (walkJointTouch G R c t D X).le_max' k' hk'⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hle
    have hile : i ≤ j :=
      (walkJointTouch G R c t D X).min'_le j ((walkJointTouch G R c t D X).max'_mem hne)
    omega
  obtain ⟨x₁, hx₁, y₁, hy₁, hadj₁⟩ :=
    (mem_walkJointTouch_iff R c t D).mp ((walkJointTouch G R c t D X).min'_mem hne)
  obtain ⟨x₂, hx₂, y₂, hy₂, hadj₂⟩ :=
    (mem_walkJointTouch_iff R c t D).mp ((walkJointTouch G R c t D X).max'_mem hne)
  obtain ⟨p⟩ := hXconn ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  let q := p.toPath
  have hq_len : q.val.length + 1 ≤ X.card := by
    have hnodup : (q.val.support.map Subtype.val).Nodup :=
      q.property.support_nodup.map Subtype.val_injective
    have hsub : (q.val.support.map Subtype.val).toFinset ⊆ X := by
      intro z hz
      rw [List.mem_toFinset, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact w.property
    have hcard_le := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, Walk.length_support] at hcard_le
    exact hcard_le
  have hdist12 : G.dist x₁ x₂ ≤ q.val.length := by
    have hle := G.dist_le (q.val.map (Embedding.induce (X : Set V)).toHom)
    rwa [Walk.length_map] at hle
  have htri : G.dist y₁ y₂ ≤ G.dist y₁ x₁ + (G.dist x₁ x₂ + G.dist x₂ y₂) := calc
    G.dist y₁ y₂ ≤ G.dist y₁ x₁ + G.dist x₁ y₂ := hconn.dist_triangle
    _ ≤ G.dist y₁ x₁ + (G.dist x₁ x₂ + G.dist x₂ y₂) := Nat.add_le_add_left hconn.dist_triangle _
  have hd1 : G.dist y₁ x₁ = 1 := dist_eq_one_iff_adj.mpr hadj₁.symm
  have hd2 : G.dist x₂ y₂ = 1 := dist_eq_one_iff_adj.mpr hadj₂
  have hcomp := offWalkComp_dist_ge R hconn hRdist hu hv hs hST (hD_sep i j hij) hy₁ hy₂
  omega

/-- A `(m₁, b₁, m₂, b₂)`-**walk joint** relative to `(R, c, D)`: a connected finite vertex subset
`X` where every member in `{x | G.walkDist R x ≤ c}` lies within `(X.card - 1) / 2` of the
`c`-surface and `X` touches either `≥ m₁` off-walk components with `X.card ≤ b₁`, or `≥ m₂`
components with `X.card ≤ b₂`. -/
@[expose] def IsWalkJoint (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (c t : ℕ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (m₁ b₁ m₂ b₂ : ℕ) (X : Finset V) : Prop :=
  (G.induce (X : Set V)).Connected ∧
    (∀ x ∈ X, G.walkDist R x ≤ c → ∃ s : V, G.walkDist R s = c ∧ G.dist x s ≤ (X.card - 1) / 2) ∧
    ((m₁ ≤ (walkJointTouch G R c t D X).card ∧ X.card ≤ b₁) ∨
      (m₂ ≤ (walkJointTouch G R c t D X).card ∧ X.card ≤ b₂))

lemma isWalkJoint_iff (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (c t : ℕ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (m₁ b₁ m₂ b₂ : ℕ) (X : Finset V) :
    IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X ↔
      (G.induce (X : Set V)).Connected ∧
        (∀ x ∈ X, G.walkDist R x ≤ c →
          ∃ s : V, G.walkDist R s = c ∧ G.dist x s ≤ (X.card - 1) / 2) ∧
        ((m₁ ≤ (walkJointTouch G R c t D X).card ∧ X.card ≤ b₁) ∨
          (m₂ ≤ (walkJointTouch G R c t D X).card ∧ X.card ≤ b₂)) := Iff.rfl

lemma IsWalkJoint.card_le {u v : V} {R : G.Walk u v} {c t : ℕ}
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {m₁ b₁ m₂ b₂ : ℕ} {X : Finset V}
    (hX : IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X) : X.card ≤ max b₁ b₂ := by
  rcases hX.2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

lemma IsWalkJoint.touch_card_ge {u v : V} {R : G.Walk u v} {c t : ℕ}
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {m₁ b₁ m₂ b₂ : ℕ} {X : Finset V}
    (hX : IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X) :
    min m₁ m₂ ≤ (walkJointTouch G R c t D X).card := by
  rcases hX.2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Every vertex `x` of a walk joint `X` satisfies `c - (X.card - 1) / 2 ≤ G.walkDist R x`. -/
lemma IsWalkJoint.dist_walkDist_ge {u v : V} {R : G.Walk u v} (hconn : G.Connected) {c t : ℕ}
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {m₁ b₁ m₂ b₂ : ℕ} {X : Finset V}
    (hX : IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X) {x : V} (hx : x ∈ X) :
    c - (X.card - 1) / 2 ≤ G.walkDist R x := by
  by_cases hdx : G.walkDist R x ≤ c
  · obtain ⟨s, hs, hxs⟩ := hX.2.1 x hx hdx
    obtain ⟨i, hi, hxi⟩ := exists_idx_dist_eq_walkDist R x
    have hds := walkDist_le_dist R s hi
    have htri : G.dist s (R.getVert i) ≤ G.dist s x + G.dist x (R.getVert i) := hconn.dist_triangle
    have hsym : G.dist s x = G.dist x s := SimpleGraph.dist_comm
    rw [hsym] at htri
    omega
  · omega

/-- Union `Z` of all `(m₁, b₁, m₂, b₂)`-walk joints relative to `(R, c, D)`. -/
@[expose] def walkJointSet (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (c t : ℕ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (m₁ b₁ m₂ b₂ : ℕ) : Set V :=
  {z : V | ∃ X : Finset V, IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X ∧ z ∈ X}

lemma mem_walkJointSet_iff {u v : V} (R : G.Walk u v) (c t : ℕ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (m₁ b₁ m₂ b₂ : ℕ) {z : V} :
    z ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ ↔
      ∃ X : Finset V, IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X ∧ z ∈ X := Iff.rfl

/-- Union `Δ` of vertex sets of the components `D i`. -/
@[expose] def offWalkCompUnion (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (c t : ℕ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent) : Set V :=
  ⋃ i : Fin t, Subtype.val '' (D i).supp

lemma mem_offWalkCompUnion_iff {u v : V} (R : G.Walk u v) (c t : ℕ)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent) {z : V} :
    z ∈ offWalkCompUnion G R c t D ↔ ∃ i : Fin t, z ∈ Subtype.val '' (D i).supp :=
  Set.mem_iUnion

/-- Every vertex in `Z ∪ Δ` has distance at least `c - (max b₁ b₂ - 1) / 2` from `R`. -/
lemma superCompUnion_walkDist_ge {u v : V} (R : G.Walk u v) (hconn : G.Connected) {c t : ℕ}
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {m₁ b₁ m₂ b₂ : ℕ}
    {x : V} (hx : x ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪ offWalkCompUnion G R c t D) :
    c - (max b₁ b₂ - 1) / 2 ≤ G.walkDist R x := by
  rcases hx with hxZ | hxΔ
  · obtain ⟨X, hX, hxX⟩ := (mem_walkJointSet_iff R c t D m₁ b₁ m₂ b₂).mp hxZ
    have h4b := hX.dist_walkDist_ge hconn hxX
    have hcard := hX.card_le
    have hdiv : (X.card - 1) / 2 ≤ (max b₁ b₂ - 1) / 2 :=
      Nat.div_le_div_right (Nat.sub_le_sub_right hcard 1)
    omega
  · obtain ⟨i, ⟨y, hy⟩, _, hyx⟩ := (mem_offWalkCompUnion_iff R c t D).mp hxΔ
    dsimp only at hyx; rw [← hyx]
    have hnot : ¬ G.walkDist R y ≤ c := hy
    omega

private lemma subset_superComp_of_connected {u v : V} (R : G.Walk u v) {c t : ℕ}
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {m₁ b₁ m₂ b₂ : ℕ}
    {U : Set V} (hsubU : U ⊆ walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪ offWalkCompUnion G R c t D)
    (hUconn : (G.induce U).Connected)
    {F : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    {x₀ : V} (hx₀ : x₀ ∈ U) (hx₀F : x₀ ∈ Subtype.val '' F.supp) :
    U ⊆ Subtype.val '' F.supp := by
  intro y hy
  obtain ⟨⟨x₀', hx₀U⟩, hx₀_supp, hxeq⟩ := hx₀F
  dsimp only at hxeq
  have hx₀' : x₀' ∈ U := hxeq ▸ hx₀
  have hreach := induce_reachable_of_subset hsubU hx₀' hy (hUconn ⟨x₀', hx₀'⟩ ⟨y, hy⟩)
  have hmk1 : (G.induce _).connectedComponentMk ⟨x₀', hx₀U⟩ = F :=
    (ConnectedComponent.mem_supp_iff _ _).mp hx₀_supp
  have hmk2 : (G.induce _).connectedComponentMk ⟨y, hsubU hy⟩ =
      (G.induce _).connectedComponentMk ⟨x₀', hx₀U⟩ := ConnectedComponent.sound hreach.symm
  exact ⟨⟨y, hsubU hy⟩, (ConnectedComponent.mem_supp_iff _ _).mpr (hmk2.trans hmk1), rfl⟩

private lemma joint_subset_superComp {u v : V} (R : G.Walk u v) {c t : ℕ}
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {m₁ b₁ m₂ b₂ : ℕ} {X : Finset V} (hX : IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X)
    {F : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    {x₀ : V} (hx₀ : x₀ ∈ X) (hx₀F : x₀ ∈ Subtype.val '' F.supp) :
    (X : Set V) ⊆ Subtype.val '' F.supp :=
  subset_superComp_of_connected R
    (fun _ hz ↦ Or.inl ((mem_walkJointSet_iff R c t D m₁ b₁ m₂ b₂).mpr ⟨X, hX, hz⟩))
    hX.1 hx₀ hx₀F

/-- Any component `D i` touching a supercomponent `F` lies entirely inside `V(F)`. -/
lemma offWalkComp_subset_superComp {u v : V} (R : G.Walk u v) {c t : ℕ}
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {m₁ b₁ m₂ b₂ : ℕ} {i : Fin t}
    {F : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    {x₀ : V} (hx₀ : x₀ ∈ Subtype.val '' (D i).supp) (hx₀F : x₀ ∈ Subtype.val '' F.supp) :
    Subtype.val '' (D i).supp ⊆ Subtype.val '' F.supp := by
  classical
  intro y hy
  obtain ⟨⟨x₀', hx₀W⟩, hx₀_supp, hxeq⟩ := hx₀
  obtain ⟨⟨y', hyW⟩, hy_supp, rfl⟩ := hy
  dsimp only at hxeq; subst hxeq
  obtain ⟨⟨x₀'', hx₀U⟩, hx₀F_supp, hxeq'⟩ := hx₀F
  dsimp only at hxeq'
  subst x₀''
  have hreachD : (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).Reachable ⟨x₀', hx₀W⟩ ⟨y', hyW⟩ :=
    ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff _ _).mp hx₀_supp).trans
      ((ConnectedComponent.mem_supp_iff _ _).mp hy_supp).symm)
  obtain ⟨p⟩ := hreachD
  have hpU : ∀ z ∈ (p.map (Embedding.induce {x : V | G.walkDist R x ≤ c}ᶜ).toHom).support,
      z ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪ offWalkCompUnion G R c t D := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hw_supp : w ∈ (D i).supp := by
      have heq : (G.induce _).connectedComponentMk w = (G.induce _).connectedComponentMk
          ⟨x₀', hx₀W⟩ := ConnectedComponent.sound (Walk.reachable (p.takeUntil w hw)).symm
      exact (ConnectedComponent.mem_supp_iff _ _).mpr
        (heq.trans ((ConnectedComponent.mem_supp_iff _ _).mp hx₀_supp))
    exact Or.inr ((mem_offWalkCompUnion_iff R c t D).mpr ⟨i, w, hw_supp, rfl⟩)
  have hyU : y' ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪ offWalkCompUnion G R c t D :=
    Or.inr ((mem_offWalkCompUnion_iff R c t D).mpr ⟨i, ⟨y', hyW⟩, hy_supp, rfl⟩)
  have hreach : (G.induce _).Reachable ⟨x₀', hx₀U⟩ ⟨y', hyU⟩ :=
    Walk.reachable ((p.map (Embedding.induce _).toHom).induce _ hpU)
  have hmk1 : (G.induce _).connectedComponentMk ⟨x₀', hx₀U⟩ = F :=
    (ConnectedComponent.mem_supp_iff _ _).mp hx₀F_supp
  have hmk2 : (G.induce _).connectedComponentMk ⟨y', hyU⟩ =
      (G.induce _).connectedComponentMk ⟨x₀', hx₀U⟩ := ConnectedComponent.sound hreach.symm
  exact ⟨⟨y', hyU⟩, (ConnectedComponent.mem_supp_iff _ _).mpr (hmk2.trans hmk1), rfl⟩

/-- Vertices in distinct supercomponents are distinct and nonadjacent in `G`. -/
lemma not_adj_of_ne_superComp {u v : V} (R : G.Walk u v) {c t : ℕ}
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {m₁ b₁ m₂ b₂ : ℕ}
    {F₁ F₂ : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    (hne : F₁ ≠ F₂) {f₁ f₂ : V} (hf₁ : f₁ ∈ Subtype.val '' F₁.supp)
    (hf₂ : f₂ ∈ Subtype.val '' F₂.supp) : f₁ ≠ f₂ ∧ ¬ G.Adj f₁ f₂ := by
  obtain ⟨⟨f₁', hU₁⟩, hS₁, rfl⟩ := hf₁
  obtain ⟨⟨f₂', hU₂⟩, hS₂, rfl⟩ := hf₂
  have hm1 := (ConnectedComponent.mem_supp_iff _ _).mp hS₁
  have hm2 := (ConnectedComponent.mem_supp_iff _ _).mp hS₂
  refine ⟨fun heq ↦ hne ?_, fun hadj ↦ hne ?_⟩
  · subst heq; exact hm1.symm.trans hm2
  · rw [← hm1, ← hm2]
    exact ConnectedComponent.sound
      (Adj.reachable (show (G.induce _).Adj ⟨f₁', hU₁⟩ ⟨f₂', hU₂⟩ from hadj))

private lemma walk_superComp_length_ge_two {u v : V} (R : G.Walk u v) {c t : ℕ}
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {m₁ b₁ m₂ b₂ : ℕ}
    {F₁ F₂ : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    (hne : F₁ ≠ F₂) {f₁ f₂ : V} (hf₁ : f₁ ∈ Subtype.val '' F₁.supp)
    (hf₂ : f₂ ∈ Subtype.val '' F₂.supp) (Q : G.Walk f₁ f₂) : 2 ≤ Q.length := by
  obtain ⟨hneq, hnadj⟩ := not_adj_of_ne_superComp R hne hf₁ hf₂
  cases Q with
  | nil => exact absurd rfl hneq
  | cons hadj Q' =>
    cases Q' with
    | nil => exact absurd hadj hnadj
    | cons _ _ => simp only [Walk.length_cons]; omega

private lemma joint_union_walk_surface_dist [DecidableEq V] {u v : V} (R : G.Walk u v)
    (hconn : G.Connected) {c t : ℕ}
    {D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {m₁ b₁ m₂ b₂ : ℕ} {X₁ : Finset V} (hX₁ : IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X₁)
    {a f₂ : V} (Q' : G.Walk a f₂) (haX : a ∈ X₁) (hf₂_gt : c < G.walkDist R f₂)
    (hQ'_ge2 : 2 ≤ Q'.length)
    (hY_card : (X₁ ∪ (Finset.Icc 1 (Q'.length - 1)).image Q'.getVert).card =
      X₁.card + (Q'.length - 1)) :
    ∀ z ∈ X₁ ∪ (Finset.Icc 1 (Q'.length - 1)).image Q'.getVert, G.walkDist R z ≤ c →
      ∃ s : V, G.walkDist R s = c ∧
        G.dist z s ≤ ((X₁ ∪ (Finset.Icc 1 (Q'.length - 1)).image Q'.getVert).card - 1) / 2 := by
  let m := Q'.length - 1
  let Y := X₁ ∪ (Finset.Icc 1 m).image Q'.getVert
  intro z hzY hdz
  rcases Finset.mem_union.mp hzY with hzX | hzQ
  · obtain ⟨s, hs, hdist⟩ := hX₁.2.1 z hzX hdz
    have hle : X₁.card ≤ Y.card := Finset.card_le_card Finset.subset_union_left
    exact ⟨s, hs, hdist.trans (Nat.div_le_div_right (Nat.sub_le_sub_right hle 1))⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hzQ
    rw [Finset.mem_Icc] at hp
    have hp_lt : p ≤ Q'.length := by omega
    have hfwd : ∃ s : V, G.walkDist R s = c ∧ G.dist (Q'.getVert p) s ≤ m - p := by
      obtain ⟨s, hs, hlen⟩ := exists_surface_dist_le_of_walk_exit R hconn (Q'.drop p)
        (by simpa [Walk.drop_getVert] using hdz) hf₂_gt
      have hdlen : (Q'.drop p).length = Q'.length - p := Walk.drop_length Q' p
      exact ⟨s, hs, by omega⟩
    have hbwd : ∃ s : V, G.walkDist R s = c ∧
        G.dist (Q'.getVert p) s ≤ p + (X₁.card - 1) / 2 := by
      have hv₀_X : Q'.getVert 0 ∈ X₁ := by simpa [Q'.getVert_zero] using haX
      by_cases hv₀ : G.walkDist R (Q'.getVert 0) ≤ c
      · obtain ⟨s, hs, hdist⟩ := hX₁.2.1 (Q'.getVert 0) hv₀_X hv₀
        have htri : G.dist (Q'.getVert p) s ≤ G.dist (Q'.getVert p) (Q'.getVert 0) +
            G.dist (Q'.getVert 0) s := hconn.dist_triangle
        have hrev := G.dist_le ((Q'.take p).reverse.copy rfl Q'.getVert_zero.symm)
        have htakelen : (Q'.take p).length = p := by
          rw [Walk.take_length]; exact Nat.min_eq_left hp_lt
        rw [Walk.length_copy, Walk.length_reverse, htakelen] at hrev
        exact ⟨s, hs, by omega⟩
      · have hlt : c < G.walkDist R (Q'.getVert 0) := Nat.lt_of_not_ge hv₀
        obtain ⟨s, hs, hlen⟩ := exists_surface_dist_le_of_walk_exit R hconn
          ((Q'.take p).reverse.copy rfl Q'.getVert_zero.symm) hdz hlt
        have htakelen : (Q'.take p).length = p := by
          rw [Walk.take_length]; exact Nat.min_eq_left hp_lt
        rw [Walk.length_copy, Walk.length_reverse, htakelen] at hlen
        exact ⟨s, hs, by omega⟩
    obtain ⟨s₁, hs₁, hd₁⟩ := hfwd
    obtain ⟨s₂, hs₂, hd₂⟩ := hbwd
    have hXpos : 1 ≤ X₁.card := Finset.card_pos.mpr ⟨a, haX⟩
    by_cases h12 : m - p ≤ p + (X₁.card - 1) / 2
    · exact ⟨s₁, hs₁, by omega⟩
    · exact ⟨s₂, hs₂, by omega⟩

private lemma superComp_dist_ge_joint_nonjoint {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c s k t m₁ b₁ m₂ b₂ : ℕ}
    (hs : 0 < s) (hm₂ : m₂ ≤ min m₁ m₂ + 1) (hk_m₂ : k ≤ m₂)
    (hST : Disjoint S T)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (hD_sep : ∀ i j : Fin t, (i : ℕ) + k ≤ (j : ℕ) →
      (s : ℤ) ≤
        G.walkIntervalMin R S c (Subtype.val '' (D j).supp) -
          G.walkIntervalMax R T c (Subtype.val '' (D i).supp))
    {F₁ F₂ : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    (hne : F₁ ≠ F₂) {f₁ f₂ : V} (hf₁ : f₁ ∈ Subtype.val '' F₁.supp)
    (hf₂ : f₂ ∈ Subtype.val '' F₂.supp) (Q : G.Walk f₁ f₂)
    {X₁ : Finset V} (hX₁ : IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X₁) (hf₁X : f₁ ∈ X₁)
    (hf₂nZ : f₂ ∉ walkJointSet G R c t D m₁ b₁ m₂ b₂) :
    min (b₂ - b₁ + 2) ((s - 2 * c + 1) - max b₁ b₂ + 1) ≤ Q.length ∧
      (m₂ ≤ (walkJointTouch G R c t D X₁).card →
        (s - 2 * c + 1) - max b₁ b₂ + 1 ≤ Q.length) := by
  classical
  let Qp := Q.bypass
  have hQp_isPath : Qp.IsPath := Q.bypass_isPath
  have hQp_len : Qp.length ≤ Q.length := Q.length_bypass_le_length
  have hf₂_Δ : f₂ ∈ offWalkCompUnion G R c t D := by
    obtain ⟨⟨f₂', hf₂U⟩, _, hfeq⟩ := hf₂
    dsimp only at hfeq; rw [← hfeq]
    exact hf₂U.resolve_left (by rwa [hfeq])
  obtain ⟨j', hf₂_Dj'⟩ := (mem_offWalkCompUnion_iff R c t D).mp hf₂_Δ
  have hX₁_F1 : (X₁ : Set V) ⊆ Subtype.val '' F₁.supp := joint_subset_superComp R hX₁ hf₁X hf₁
  have hDj'_F2 : Subtype.val '' (D j').supp ⊆ Subtype.val '' F₂.supp :=
    offWalkComp_subset_superComp R hf₂_Dj' hf₂
  have hf₂_not_X1 : f₂ ∉ X₁ := fun hf₂X ↦
    (not_adj_of_ne_superComp R hne (hX₁_F1 hf₂X) hf₂).1 rfl
  let idxSet := (Finset.range (Qp.length + 1)).filter fun k ↦ Qp.getVert k ∈ X₁
  have h0_mem : 0 ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by
    simpa [Qp.getVert_zero] using hf₁X⟩
  let k₀ := idxSet.max' ⟨0, h0_mem⟩
  have hk₀_le : k₀ ≤ Qp.length := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp
    (idxSet.max'_mem ⟨0, h0_mem⟩)).1)
  have hk₀_X1 : Qp.getVert k₀ ∈ X₁ := (Finset.mem_filter.mp (idxSet.max'_mem ⟨0, h0_mem⟩)).2
  have hk₀_lt : k₀ < Qp.length := Nat.lt_of_le_of_ne hk₀_le fun heq ↦
    hf₂_not_X1 (by simpa [heq, Qp.getVert_length] using hk₀_X1)
  let Q' : G.Walk (Qp.getVert k₀) f₂ := Qp.drop k₀
  have hQ'_len : Q'.length = Qp.length - k₀ := Walk.drop_length Qp k₀
  have hQ'_ge2 : 2 ≤ Q'.length := walk_superComp_length_ge_two R hne (hX₁_F1 hk₀_X1) hf₂ Q'
  let m := Q'.length - 1
  have hm_pos : 1 ≤ m := by omega
  let Qstar : Finset V := (Finset.Icc 1 m).image Q'.getVert
  have hQstar_disj : Disjoint X₁ Qstar := Finset.disjoint_left.mpr fun z hzX hzQ ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hzQ
    rw [Finset.mem_Icc] at hp
    have hgt : k₀ < k₀ + p := by omega
    have hmem : k₀ + p ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      simpa [Q', Walk.drop_getVert] using hzX⟩
    exact hgt.not_ge (idxSet.le_max' (k₀ + p) hmem)
  have hQstar_card : Qstar.card = m := by
    rw [Finset.card_image_of_injOn fun a ha b hb heq ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      simp only [Q', Walk.drop_getVert] at heq
      have hsub := walk_isPath_getVert_inj Qp hQp_isPath (by omega) (by omega) heq
      omega]
    simp [Nat.card_Icc]
  let Y : Finset V := X₁ ∪ Qstar
  have hY_card : Y.card = X₁.card + m := by
    rw [Finset.card_union_of_disjoint hQstar_disj, hQstar_card]
  have hY_conn : (G.induce (Y : Set V)).Connected := by
    have hQ'Y : ∀ r, 0 ≤ r → r ≤ m → Q'.getVert r ∈ (Y : Set V) := fun r _ hr ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _
          (by simpa [Q', Walk.drop_getVert] using hk₀_X1))
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr0, hr⟩, rfl⟩))
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨Q'.getVert 0, hQ'Y 0 le_rfl (Nat.zero_le m)⟩, fun ⟨a, ha⟩ ↦ ?_⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with haX | haQ
    · exact (induce_reachable_of_subset
        (fun _ hz ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ hz))
        haX (by simpa [Q', Walk.drop_getVert] using hk₀_X1)
        (hX₁.1 ⟨a, haX⟩ ⟨Q'.getVert 0, by simpa [Q', Walk.drop_getVert] using hk₀_X1⟩)).symm
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp haQ
      rw [Finset.mem_Icc] at hr
      exact walk_induce_getVert_reachable Q' le_rfl (Nat.zero_le r) hr.2 hQ'Y
  have hf₂_gt : c < G.walkDist R f₂ := by
    obtain ⟨⟨f₂', hf₂W⟩, _, hfeq⟩ := hf₂_Dj'
    dsimp only at hfeq
    have hnot : ¬ G.walkDist R f₂ ≤ c := hfeq ▸ hf₂W
    omega
  have hY_surf := joint_union_walk_surface_dist R hconn hX₁ Q' hk₀_X1 hf₂_gt hQ'_ge2 hY_card
  have hadj_m : G.Adj (Q'.getVert m) f₂ := by
    have hadj := Q'.adj_getVert_succ (by omega : m < Q'.length)
    have hm1 : m + 1 = Q'.length := by omega
    rwa [hm1, Q'.getVert_length] at hadj
  have hj_touch : j' ∈ walkJointTouch G R c t D Y := (mem_walkJointTouch_iff R c t D).mpr
    ⟨Q'.getVert m, Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩, rfl⟩), f₂, hf₂_Dj', hadj_m⟩
  have hj_nX1 : j' ∉ walkJointTouch G R c t D X₁ := fun hjX ↦ by
    obtain ⟨x, hxX, y, hyDj', hadj⟩ := (mem_walkJointTouch_iff R c t D).mp hjX
    exact (not_adj_of_ne_superComp R hne (hX₁_F1 hxX) (hDj'_F2 hyDj')).2 hadj
  have hΔY_card : (walkJointTouch G R c t D X₁).card + 1 ≤ (walkJointTouch G R c t D Y).card := by
    have hss : insert j' (walkJointTouch G R c t D X₁) ⊆ walkJointTouch G R c t D Y :=
      Finset.insert_subset hj_touch (walkJointTouch_mono R c t D Finset.subset_union_left)
    rw [← Finset.card_insert_of_notMem hj_nX1]
    exact Finset.card_le_card hss
  have hY_not_joint : ¬ IsWalkJoint G R c t D m₁ b₁ m₂ b₂ Y := fun hYJ ↦ by
    have hQ'm_Y : Q'.getVert m ∈ Y := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩, rfl⟩)
    have hY_F1 : (Y : Set V) ⊆ Subtype.val '' F₁.supp :=
      joint_subset_superComp R hYJ (Finset.mem_union_left _ hf₁X) hf₁
    exact (not_adj_of_ne_superComp R hne (hY_F1 hQ'm_Y) hf₂).2 hadj_m
  have hΔY_m₂ : m₂ ≤ (walkJointTouch G R c t D Y).card := by
    have hmin := hX₁.touch_card_ge
    omega
  have hY_gt_b₂ : b₂ + 1 ≤ Y.card := by
    by_contra hlt; push Not at hlt
    exact hY_not_joint ⟨hY_conn, hY_surf, Or.inr ⟨hΔY_m₂, by omega⟩⟩
  have h_case_m₂ : m₂ ≤ (walkJointTouch G R c t D X₁).card →
      (s - 2 * c + 1) - max b₁ b₂ + 1 ≤ Q.length := fun hm₂X ↦ by
    have hbig := card_ge_of_le_walkJointTouch_card R hconn hRdist hu hv hs hST D hD_sep hY_conn
      (by omega : k + 1 ≤ (walkJointTouch G R c t D Y).card)
    have hX_le := hX₁.card_le
    omega
  refine ⟨?_, h_case_m₂⟩
  rcases hX₁.2.2 with ⟨_, hX_b₁⟩ | ⟨hm₂X, _⟩
  · have hlen : b₂ - b₁ + 2 ≤ Q.length := by omega
    exact le_trans (min_le_left _ _) hlen
  · exact le_trans (min_le_right _ _) (h_case_m₂ hm₂X)

private lemma superComp_dist_ge_both_joints {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c s k t m₁ b₁ m₂ b₂ : ℕ}
    (hs : 0 < s) (hk_both : k + 1 ≤ 2 * min m₁ m₂)
    (hST : Disjoint S T)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (hD_sep : ∀ i j : Fin t, (i : ℕ) + k ≤ (j : ℕ) →
      (s : ℤ) ≤
        G.walkIntervalMin R S c (Subtype.val '' (D j).supp) -
          G.walkIntervalMax R T c (Subtype.val '' (D i).supp))
    {F₁ F₂ : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    (hne : F₁ ≠ F₂) {f₁ f₂ : V} (hf₁ : f₁ ∈ Subtype.val '' F₁.supp)
    (hf₂ : f₂ ∈ Subtype.val '' F₂.supp) (Q : G.Walk f₁ f₂)
    (hf₁Z : f₁ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂)
    (hf₂Z : f₂ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂) :
    (s - 2 * c + 1) - 2 * max b₁ b₂ + 1 ≤ Q.length := by
  classical
  rcases hf₁Z with ⟨X₁, hX₁, hf₁X⟩
  rcases hf₂Z with ⟨X₂, hX₂, hf₂X⟩
  let Qp := Q.bypass
  have hQp_len : Qp.length ≤ Q.length := Q.length_bypass_le_length
  have hQp_ge2 : 2 ≤ Qp.length := walk_superComp_length_ge_two R hne hf₁ hf₂ Qp
  let m := Qp.length - 1
  let Qstar : Finset V := (Finset.Icc 1 m).image Qp.getVert
  let Y : Finset V := X₁ ∪ X₂ ∪ Qstar
  have hX₁_F1 : (X₁ : Set V) ⊆ Subtype.val '' F₁.supp := joint_subset_superComp R hX₁ hf₁X hf₁
  have hX₂_F2 : (X₂ : Set V) ⊆ Subtype.val '' F₂.supp := joint_subset_superComp R hX₂ hf₂X hf₂
  have hΔ_disj : Disjoint (walkJointTouch G R c t D X₁) (walkJointTouch G R c t D X₂) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      obtain ⟨x₁, hx₁, y₁, hy₁, hadj₁⟩ := (mem_walkJointTouch_iff R c t D).mp hi1
      obtain ⟨x₂, hx₂, y₂, hy₂, hadj₂⟩ := (mem_walkJointTouch_iff R c t D).mp hi2
      have hy₁F1 : y₁ ∈ Subtype.val '' F₁.supp := by
        obtain ⟨⟨x₁', hx₁U⟩, hx₁S, rfl⟩ := hX₁_F1 hx₁
        have hy₁U : y₁ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪ offWalkCompUnion G R c t D :=
          Or.inr ((mem_offWalkCompUnion_iff R c t D).mpr ⟨i, hy₁⟩)
        exact ⟨⟨y₁, hy₁U⟩, ConnectedComponent.mem_supp_of_adj_mem_supp F₁ hx₁S hadj₁, rfl⟩
      have hsub1 := offWalkComp_subset_superComp R hy₁ hy₁F1
      have hy₂F2 : y₂ ∈ Subtype.val '' F₂.supp := by
        obtain ⟨⟨x₂', hx₂U⟩, hx₂S, rfl⟩ := hX₂_F2 hx₂
        have hy₂U : y₂ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪ offWalkCompUnion G R c t D :=
          Or.inr ((mem_offWalkCompUnion_iff R c t D).mpr ⟨i, hy₂⟩)
        exact ⟨⟨y₂, hy₂U⟩, ConnectedComponent.mem_supp_of_adj_mem_supp F₂ hx₂S hadj₂, rfl⟩
      exact (not_adj_of_ne_superComp R hne (hsub1 hy₂) hy₂F2).1 rfl
  have hΔY_card : k + 1 ≤ (walkJointTouch G R c t D Y).card := by
    have h1 := hX₁.touch_card_ge
    have h2 := hX₂.touch_card_ge
    have hsub1 : walkJointTouch G R c t D X₁ ⊆ walkJointTouch G R c t D Y :=
      walkJointTouch_mono R c t D (Finset.subset_union_left.trans Finset.subset_union_left)
    have hsub2 : walkJointTouch G R c t D X₂ ⊆ walkJointTouch G R c t D Y :=
      walkJointTouch_mono R c t D (Finset.subset_union_right.trans Finset.subset_union_left)
    have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hΔ_disj] at hle
    omega
  have hY_conn : (G.induce (Y : Set V)).Connected := by
    have hQpY : ∀ r, 1 ≤ r → r ≤ m → Qp.getVert r ∈ (Y : Set V) := fun r hr1 hrm ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrm⟩, rfl⟩))
    have h1Y : Qp.getVert 1 ∈ (Y : Set V) := hQpY 1 le_rfl (by omega)
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨Qp.getVert 1, h1Y⟩, fun ⟨a, ha⟩ ↦ ?_⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with ha12 | haQ
    · rcases Finset.mem_union.mp ha12 with ha1 | ha2
      · have h1 := (induce_reachable_of_subset (Y := (Y : Set V))
          (fun _ hz ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hz)))
          ha1 hf₁X (hX₁.1 ⟨a, ha1⟩ ⟨f₁, hf₁X⟩)).symm
        have hadj : (G.induce (Y : Set V)).Adj
            ⟨f₁, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hf₁X))⟩
            ⟨Qp.getVert 1, h1Y⟩ := by
          simpa [Qp.getVert_zero] using Qp.adj_getVert_succ (by omega : 0 < Qp.length)
        exact hadj.symm.reachable.trans h1
      · have h2 := (induce_reachable_of_subset (Y := (Y : Set V))
          (fun _ hz ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
          ha2 hf₂X (hX₂.1 ⟨a, ha2⟩ ⟨f₂, hf₂X⟩)).symm
        have hadj : (G.induce (Y : Set V)).Adj ⟨Qp.getVert m, hQpY m (by omega) le_rfl⟩
            ⟨f₂, Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_union_right _ hf₂X))⟩ := by
          have hqadj := Qp.adj_getVert_succ (by omega : m < Qp.length)
          have hm1 : m + 1 = Qp.length := by omega
          rwa [hm1, Qp.getVert_length] at hqadj
        exact (walk_induce_getVert_reachable Qp le_rfl (by omega) le_rfl hQpY).trans
          (hadj.reachable.trans h2)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp haQ
      rw [Finset.mem_Icc] at hr
      exact walk_induce_getVert_reachable Qp le_rfl hr.1 hr.2 hQpY
  have hbig :=
    card_ge_of_le_walkJointTouch_card R hconn hRdist hu hv hs hST D hD_sep hY_conn hΔY_card
  have hX₁_le := hX₁.card_le
  have hX₂_le := hX₂.card_le
  have hQstar : Qstar.card ≤ m := (Finset.card_image_le).trans (by simp [Nat.card_Icc])
  have hY_le : Y.card ≤ X₁.card + X₂.card + Qstar.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  omega

private lemma superComp_dist_ge_neither_joint {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    {c t m₁ b₁ m₂ b₂ : ℕ} (hm₁ : m₁ ≤ 2)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    {F₁ F₂ : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    (hne : F₁ ≠ F₂) {f₁ f₂ : V} (hf₁ : f₁ ∈ Subtype.val '' F₁.supp)
    (hf₂ : f₂ ∈ Subtype.val '' F₂.supp) (Q : G.Walk f₁ f₂)
    (hf₁Z : f₁ ∉ walkJointSet G R c t D m₁ b₁ m₂ b₂)
    (hf₂Z : f₂ ∉ walkJointSet G R c t D m₁ b₁ m₂ b₂) :
    b₁ + 2 ≤ Q.length := by
  classical
  let Qp := Q.bypass
  have hQp_isPath : Qp.IsPath := Q.bypass_isPath
  have hQp_len : Qp.length ≤ Q.length := Q.length_bypass_le_length
  have hQp_ge2 : 2 ≤ Qp.length := walk_superComp_length_ge_two R hne hf₁ hf₂ Qp
  have hf₁_Δ : f₁ ∈ offWalkCompUnion G R c t D := by
    obtain ⟨⟨f₁', hf₁U⟩, _, hfeq⟩ := hf₁
    dsimp only at hfeq; rw [← hfeq]
    exact hf₁U.resolve_left (by rwa [hfeq])
  have hf₂_Δ : f₂ ∈ offWalkCompUnion G R c t D := by
    obtain ⟨⟨f₂', hf₂U⟩, _, hfeq⟩ := hf₂
    dsimp only at hfeq; rw [← hfeq]
    exact hf₂U.resolve_left (by rwa [hfeq])
  obtain ⟨i₁, hi₁⟩ := (mem_offWalkCompUnion_iff R c t D).mp hf₁_Δ
  obtain ⟨i₂, hi₂⟩ := (mem_offWalkCompUnion_iff R c t D).mp hf₂_Δ
  have hi_ne : i₁ ≠ i₂ := fun heq ↦ by
    subst heq
    exact (not_adj_of_ne_superComp R hne (offWalkComp_subset_superComp R hi₁ hf₁ hi₂) hf₂).1 rfl
  let m := Qp.length - 1
  have hm_pos : 1 ≤ m := by omega
  let Qstar : Finset V := (Finset.Icc 1 m).image Qp.getVert
  have hQstar_card : Qstar.card = m := by
    rw [Finset.card_image_of_injOn fun a ha b hb heq ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      exact walk_isPath_getVert_inj Qp hQp_isPath (by omega) (by omega) heq]
    simp [Nat.card_Icc]
  have hQstar_conn : (G.induce (Qstar : Set V)).Connected := by
    have hQpY : ∀ r, 1 ≤ r → r ≤ m → Qp.getVert r ∈ (Qstar : Set V) := fun r hr1 hrm ↦
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrm⟩, rfl⟩)
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨Qp.getVert 1, hQpY 1 le_rfl hm_pos⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    rw [Finset.mem_Icc] at hr
    exact walk_induce_getVert_reachable Qp le_rfl hr.1 hr.2 hQpY
  have hQstar_surf : ∀ z ∈ Qstar, G.walkDist R z ≤ c →
      ∃ s : V, G.walkDist R s = c ∧ G.dist z s ≤ (Qstar.card - 1) / 2 := by
    intro z hzQ hdz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hzQ
    rw [Finset.mem_Icc] at hp
    have hf₁_gt : c < G.walkDist R f₁ := by
      obtain ⟨⟨f₁', hf₁W⟩, _, hfeq⟩ := hi₁
      dsimp only at hfeq
      have hnot : ¬ G.walkDist R f₁ ≤ c := hfeq ▸ hf₁W
      omega
    have hf₂_gt : c < G.walkDist R f₂ := by
      obtain ⟨⟨f₂', hf₂W⟩, _, hfeq⟩ := hi₂
      dsimp only at hfeq
      have hnot : ¬ G.walkDist R f₂ ≤ c := hfeq ▸ hf₂W
      omega
    have hfwd : ∃ s : V, G.walkDist R s = c ∧ G.dist (Qp.getVert p) s ≤ m - p := by
      obtain ⟨s, hs, hlen⟩ := exists_surface_dist_le_of_walk_exit R hconn (Qp.drop p)
        (by simpa [Walk.drop_getVert] using hdz) hf₂_gt
      have hdlen : (Qp.drop p).length = Qp.length - p := Walk.drop_length Qp p
      exact ⟨s, hs, by omega⟩
    have hbwd : ∃ s : V, G.walkDist R s = c ∧ G.dist (Qp.getVert p) s ≤ p - 1 := by
      obtain ⟨s, hs, hlen⟩ := exists_surface_dist_le_of_walk_exit R hconn
        (Qp.take p).reverse hdz hf₁_gt
      have htakelen : (Qp.take p).length = p := by
        rw [Walk.take_length]; exact Nat.min_eq_left (by omega)
      rw [Walk.length_reverse, htakelen] at hlen
      exact ⟨s, hs, by omega⟩
    obtain ⟨s₁, hs₁, hd₁⟩ := hfwd
    obtain ⟨s₂, hs₂, hd₂⟩ := hbwd
    by_cases h12' : m - p ≤ p - 1
    · exact ⟨s₁, hs₁, by omega⟩
    · exact ⟨s₂, hs₂, by omega⟩
  have hadj_q1 : G.Adj (Qp.getVert 1) f₁ := by
    have h0 := Qp.adj_getVert_succ (by omega : 0 < Qp.length)
    rw [Qp.getVert_zero] at h0; exact h0.symm
  have hadj_qm : G.Adj (Qp.getVert m) f₂ := by
    have h0 := Qp.adj_getVert_succ (by omega : m < Qp.length)
    have hm1 : m + 1 = Qp.length := by omega
    rwa [hm1, Qp.getVert_length] at h0
  have hi1_touch : i₁ ∈ walkJointTouch G R c t D Qstar := (mem_walkJointTouch_iff R c t D).mpr
    ⟨Qp.getVert 1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm_pos⟩, rfl⟩,
      f₁, hi₁, hadj_q1⟩
  have hi2_touch : i₂ ∈ walkJointTouch G R c t D Qstar := (mem_walkJointTouch_iff R c t D).mpr
    ⟨Qp.getVert m, Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩, rfl⟩,
      f₂, hi₂, hadj_qm⟩
  have hΔ2 : 2 ≤ (walkJointTouch G R c t D Qstar).card := by
    have hsub : ({i₁, i₂} : Finset (Fin t)) ⊆ walkJointTouch G R c t D Qstar := fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · exact hi1_touch
      · rw [Finset.mem_singleton] at hk2; subst hk2; exact hi2_touch
    exact Finset.card_pair hi_ne ▸ Finset.card_le_card hsub
  have hQstar_not_joint : ¬ IsWalkJoint G R c t D m₁ b₁ m₂ b₂ Qstar := fun hJ ↦ by
    have h1mem : Qp.getVert 1 ∈ Qstar :=
      Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm_pos⟩, rfl⟩
    obtain ⟨⟨f₁', hU₁⟩, hS₁, hfeq⟩ := hf₁
    dsimp only at hfeq
    have h1U : Qp.getVert 1 ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪ offWalkCompUnion G R c t D :=
      Or.inl ((mem_walkJointSet_iff R c t D m₁ b₁ m₂ b₂).mpr ⟨Qstar, hJ, h1mem⟩)
    have hsub1 := joint_subset_superComp R hJ h1mem
      ⟨⟨Qp.getVert 1, h1U⟩, ConnectedComponent.mem_supp_of_adj_mem_supp F₁ hS₁
        (hfeq ▸ hadj_q1.symm), rfl⟩
    have hqm_mem : Qp.getVert m ∈ Qstar :=
      Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩, rfl⟩
    exact (not_adj_of_ne_superComp R hne (hsub1 hqm_mem) hf₂).2 hadj_qm
  have hm_ge : b₁ + 1 ≤ m := by
    by_contra hlt; push Not at hlt
    exact hQstar_not_joint ⟨hQstar_conn, hQstar_surf, Or.inl ⟨by omega, by omega⟩⟩
  omega

/-- Parametric walk-length lower bounds for any walk `Q` joining vertices `f₁ ∈ V(F₁)` and
`f₂ ∈ V(F₂)` of distinct supercomponents, with strengthened bounds when one or both endpoints belong
to walk joints. -/
theorem superComp_dist_ge {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c s k t m₁ b₁ m₂ b₂ : ℕ}
    (hs : 0 < s) (hm₁ : m₁ ≤ 2) (hm₂ : m₂ ≤ min m₁ m₂ + 1)
    (hk_m₂ : k ≤ m₂) (hk_both : k + 1 ≤ 2 * min m₁ m₂)
    (hST : Disjoint S T)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (hD_sep : ∀ i j : Fin t, (i : ℕ) + k ≤ (j : ℕ) →
      (s : ℤ) ≤
        G.walkIntervalMin R S c (Subtype.val '' (D j).supp) -
          G.walkIntervalMax R T c (Subtype.val '' (D i).supp))
    {F₁ F₂ : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    (hne : F₁ ≠ F₂) {f₁ f₂ : V} (hf₁ : f₁ ∈ Subtype.val '' F₁.supp)
    (hf₂ : f₂ ∈ Subtype.val '' F₂.supp) (Q : G.Walk f₁ f₂) :
    min (b₁ + 2) (min (b₂ - b₁ + 2) ((s - 2 * c + 1) - 2 * max b₁ b₂ + 1)) ≤ Q.length ∧
      (f₁ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ →
        f₂ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ →
        (s - 2 * c + 1) - 2 * max b₁ b₂ + 1 ≤ Q.length) ∧
      (∀ X₁, IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X₁ → f₁ ∈ X₁ →
        f₂ ∉ walkJointSet G R c t D m₁ b₁ m₂ b₂ →
        min (b₂ - b₁ + 2) ((s - 2 * c + 1) - max b₁ b₂ + 1) ≤ Q.length ∧
          (m₂ ≤ (walkJointTouch G R c t D X₁).card →
            (s - 2 * c + 1) - max b₁ b₂ + 1 ≤ Q.length)) := by
  have h12 : f₁ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ →
      f₂ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ →
      (s - 2 * c + 1) - 2 * max b₁ b₂ + 1 ≤ Q.length :=
    fun hf₁Z hf₂Z ↦
      superComp_dist_ge_both_joints R hconn hRdist hu hv hs hk_both hST D hD_sep
        hne hf₁ hf₂ Q hf₁Z hf₂Z
  have h2 : ∀ X₁, IsWalkJoint G R c t D m₁ b₁ m₂ b₂ X₁ → f₁ ∈ X₁ →
      f₂ ∉ walkJointSet G R c t D m₁ b₁ m₂ b₂ →
      min (b₂ - b₁ + 2) ((s - 2 * c + 1) - max b₁ b₂ + 1) ≤ Q.length ∧
        (m₂ ≤ (walkJointTouch G R c t D X₁).card →
          (s - 2 * c + 1) - max b₁ b₂ + 1 ≤ Q.length) :=
    fun X₁ hX₁ hf₁X hf₂nZ ↦
      superComp_dist_ge_joint_nonjoint R hconn hRdist hu hv hs hm₂ hk_m₂ hST D hD_sep
        hne hf₁ hf₂ Q hX₁ hf₁X hf₂nZ
  refine ⟨?_, h12, h2⟩
  by_cases hf₁Z : f₁ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂
  · obtain ⟨X₁, hX₁, hf₁X⟩ := hf₁Z
    by_cases hf₂Z : f₂ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂
    · have hboth := h12 ⟨X₁, hX₁, hf₁X⟩ hf₂Z
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hboth)
    · have hjn := (h2 X₁ hX₁ hf₁X hf₂Z).1
      omega
  · by_cases hf₂Z : f₂ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂
    · obtain ⟨X₂, hX₂, hf₂X⟩ := hf₂Z
      have hsym := (superComp_dist_ge_joint_nonjoint R hconn hRdist hu hv hs hm₂ hk_m₂ hST D
        hD_sep hne.symm hf₂ hf₁ Q.reverse hX₂ hf₂X hf₁Z).1
      rw [Walk.length_reverse] at hsym
      omega
    · have hneither :=
        superComp_dist_ge_neither_joint R hconn hm₁ D hne hf₁ hf₂ Q hf₁Z hf₂Z
      exact le_trans (min_le_left _ _) hneither

/-- If `F₁ ≠ F₂` are distinct supercomponents and `A` is a walk of length `≤ c + 1` from
`f₂ ∈ V(F₂)` to `r ∈ V(R)`, then `d ≤ G.dist f₁ z` for every vertex `z ∈ A.support` under the
parametric separation thresholds. -/
theorem superComp_to_walk_dist_ge {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c s k t m₁ b₁ m₂ b₂ d : ℕ}
    (hs : 0 < s) (hm₁ : m₁ ≤ 2) (hm₂ : m₂ ≤ min m₁ m₂ + 1)
    (hk_m₂ : k ≤ m₂) (hk_both : k + 1 ≤ 2 * min m₁ m₂)
    (hc_ge : (max b₁ b₂ - 1) / 2 ≤ c)
    (hd_b₁ : 2 * d ≤ b₁ + 3)
    (hd_joint : (b₁ - 1) / 2 + 2 * d ≤ b₂ - b₁ + 2)
    (hd_both : 2 * max b₁ b₂ + (max b₁ b₂ - 1) / 2 + 2 * d ≤ s - 2 * c + 2)
    (hST : Disjoint S T)
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    (hD_sep : ∀ i j : Fin t, (i : ℕ) + k ≤ (j : ℕ) →
      (s : ℤ) ≤
        G.walkIntervalMin R S c (Subtype.val '' (D j).supp) -
          G.walkIntervalMax R T c (Subtype.val '' (D i).supp))
    {F₁ F₂ : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent}
    (hne : F₁ ≠ F₂) {f₁ f₂ r : V} (hf₁ : f₁ ∈ Subtype.val '' F₁.supp)
    (hf₂ : f₂ ∈ Subtype.val '' F₂.supp) (hr : r ∈ R.support)
    (A : G.Walk f₂ r) (hA : A.length ≤ c + 1) {z : V} (hz : z ∈ A.support) :
    d ≤ G.dist f₁ z := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact Nat.zero_le _
  by_contra hlt; push Not at hlt
  let A₁ := A.takeUntil z hz
  let A₂ := A.dropUntil z hz
  have hAlen : A₁.length + A₂.length = A.length := by
    have hspec := A.take_spec hz
    conv_rhs => rw [← hspec, Walk.length_append]
  obtain ⟨qz, hqz⟩ := (hconn f₁ z).exists_walk_length_eq_dist
  let Q := qz.append A₁.reverse
  have hQ_len : Q.length = G.dist f₁ z + A₁.length := by
    simp [Q, hqz, Walk.length_append, Walk.length_reverse]
  have hdist := superComp_dist_ge R hconn hRdist hu hv hs hm₁ hm₂ hk_m₂ hk_both hST D hD_sep
    hne hf₁ hf₂ Q
  have hdR_le : G.walkDist R f₁ ≤ G.dist f₁ z + A₂.length := by
    have h1 := walkDist_le_dist_of_mem_support R f₁ hr
    have htri : G.dist f₁ r ≤ G.dist f₁ z + G.dist z r := hconn.dist_triangle
    have h2 : G.dist z r ≤ A₂.length := G.dist_le A₂
    omega
  by_cases hf₁Z : f₁ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂
  · obtain ⟨X₁, hX₁, hf₁X⟩ := hf₁Z
    have h4b := hX₁.dist_walkDist_ge hconn hf₁X
    have hX₁_max := hX₁.card_le
    have hdiv_max : (X₁.card - 1) / 2 ≤ (max b₁ b₂ - 1) / 2 :=
      Nat.div_le_div_right (Nat.sub_le_sub_right hX₁_max 1)
    by_cases hf₂Z : f₂ ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂
    · have hboth := hdist.2.1 ⟨X₁, hX₁, hf₁X⟩ hf₂Z
      omega
    · have hpair := hdist.2.2 X₁ hX₁ hf₁X hf₂Z
      by_cases h_m₂ : m₂ ≤ (walkJointTouch G R c t D X₁).card
      · have hlen := hpair.2 h_m₂
        omega
      · have hX₁_b₁ : X₁.card ≤ b₁ := by
          rcases hX₁.2.2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact False.elim (h_m₂ h)
        have hdiv_b₁ : (X₁.card - 1) / 2 ≤ (b₁ - 1) / 2 :=
          Nat.div_le_div_right (Nat.sub_le_sub_right hX₁_b₁ 1)
        have hdiv_b₁_max : (b₁ - 1) / 2 ≤ (max b₁ b₂ - 1) / 2 :=
          Nat.div_le_div_right (Nat.sub_le_sub_right (le_max_left b₁ b₂) 1)
        have hmin := hpair.1
        have hlt1 : b₂ - b₁ + 2 ≤ Q.length ∨
            (s - 2 * c + 1) - max b₁ b₂ + 1 ≤ Q.length := by
          rcases le_total (b₂ - b₁ + 2) ((s - 2 * c + 1) - max b₁ b₂ + 1) with h | h
          · exact Or.inl (by rwa [min_eq_left h] at hmin)
          · exact Or.inr (by rwa [min_eq_right h] at hmin)
        rcases hlt1 with hle1 | hle2
        · have hsub_le : (b₁ - 1) / 2 ≤ c := hdiv_b₁_max.trans hc_ge
          omega
        · omega
  · obtain ⟨⟨f₁', hf₁U⟩, _, hfeq⟩ := hf₁
    dsimp only at hfeq
    have hf₁_Δ : f₁ ∈ offWalkCompUnion G R c t D :=
      hfeq ▸ (hf₁U.resolve_left (by rwa [hfeq]))
    obtain ⟨i, ⟨y, hy⟩, _, hyf⟩ := (mem_offWalkCompUnion_iff R c t D).mp hf₁_Δ
    dsimp only at hyf
    have hnot : ¬ G.walkDist R f₁ ≤ c := hyf ▸ hy
    omega

/-- Every supercomponent `F` meets `offWalkCompUnion G R c t D` when `0 < m₁` and `0 < m₂`. -/
lemma exists_offWalkCompUnion_mem_superComp {u v : V} (R : G.Walk u v) {c t : ℕ}
    (D : Fin t → (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent)
    {m₁ b₁ m₂ b₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (F : (G.induce (walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪
      offWalkCompUnion G R c t D)).ConnectedComponent) :
    (Subtype.val '' F.supp ∩ offWalkCompUnion G R c t D).Nonempty := by
  obtain ⟨⟨f, hfU⟩, hf_supp⟩ := F.nonempty_supp
  rcases hfU with hfZ | hfΔ
  · obtain ⟨X, hX, hfX⟩ := (mem_walkJointSet_iff R c t D m₁ b₁ m₂ b₂).mp hfZ
    have htouch_ne : (walkJointTouch G R c t D X).Nonempty := by
      apply Finset.card_pos.mp
      have hmin := hX.touch_card_ge
      omega
    obtain ⟨i, hi⟩ := htouch_ne
    obtain ⟨x, hxX, y, hyDi, hadj⟩ := (mem_walkJointTouch_iff R c t D).mp hi
    have hXF := joint_subset_superComp R hX hfX ⟨⟨f, Or.inl hfZ⟩, hf_supp, rfl⟩
    obtain ⟨⟨x', hx'U⟩, hx'_supp, hxeq⟩ := hXF hxX
    dsimp only at hxeq
    have hyΔ : y ∈ offWalkCompUnion G R c t D :=
      (mem_offWalkCompUnion_iff R c t D).mpr ⟨i, hyDi⟩
    have hyU : y ∈ walkJointSet G R c t D m₁ b₁ m₂ b₂ ∪ offWalkCompUnion G R c t D := Or.inr hyΔ
    have hadjU : (G.induce _).Adj ⟨x', hx'U⟩ ⟨y, hyU⟩ := hxeq ▸ hadj
    exact ⟨y, ⟨⟨y, hyU⟩, ConnectedComponent.mem_supp_of_adj_mem_supp F hx'_supp hadjU, rfl⟩, hyΔ⟩
  · exact ⟨f, ⟨⟨f, Or.inr hfΔ⟩, hf_supp, rfl⟩, hfΔ⟩

end Supercomponent

end PaperLib.SimpleGraph
