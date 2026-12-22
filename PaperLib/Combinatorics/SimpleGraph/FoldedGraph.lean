module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import Mathlib.Data.ZMod.Defs

import Mathlib.Tactic.FinCases

/-!
# Folded Graphs, Two-Fold Coverings, Folded Johnson Graphs, and Folded Hypercubes

This module develops antipodal quotients (folded graphs), two-fold graph coverings with unique
walk lifting and closed-walk parity, and their canonical realizations on Johnson graphs and
hypercubes, reusing `SimpleGraph.johnsonGraph`, `SimpleGraph.hypercubeGraph`,
`SimpleGraph.IsAntipodal`, and `PaperLib.Combinatorics.SimpleGraph.JohnsonMetric`:

1. **General folded graph of an antipodal graph**: `antipodalSetoid`, quotient graph `foldedGraph`,
   canonical quotient homomorphism `foldedGraphProj`, local injectivity on neighborhoods for
   `3 ≤ G.diam`, and connectedness `foldedGraph_connected`.
2. **Two-fold graph coverings**: `IsTwoFoldCover κ τ`, automatic deck automorphism `deckIso`,
   unique walk lifting `liftWalk`, the closed-walk parity homomorphisms `closedWalkParity` (into
   `ZMod 2`) and `closedWalkParityMul` (into `Multiplicative (ZMod 2)`), the lifting criterion for
   closed walks shorter than the antipode distance, and the general quotient isomorphism
   `IsTwoFoldCover.foldedGraphIso`.
3. **Folded Johnson graph**: `johnsonAntipode`, `isAntipodal_johnsonGraph_two_mul`,
   `foldedJohnsonGraph k`, short/long edge predicates `IsShortJohnsonEdge` and `IsLongJohnsonEdge`,
   the canonical two-fold cover `johnsonCoverMap`, local bijection and long-edge characterization
   for `3 ≤ k`, canonical isomorphism `foldedGraphJohnsonIso`, and concrete witnesses on `k = 3`
   ($K_{10}$) and `k = 4`.
4. **Folded hypercube**: `cubeAntipode`, `diam_hypercubeGraph`, `isAntipodal_hypercubeGraph`,
   `foldedCubeGraph n`, short/long edge predicates `IsShortCubeEdge` and `IsLongCubeEdge`, the
   canonical two-fold cover `cubeCoverMap`, local bijection and long-edge characterization for
   `3 ≤ n`, canonical isomorphism `foldedGraphHypercubeIso`, and concrete witnesses on `n = 4`
   ($K_{4, 4}$).

## Main declarations

- **General folded graph**: `SimpleGraph.antipodalSetoid`, `SimpleGraph.foldedGraph`,
  `SimpleGraph.foldedGraphProj`, `SimpleGraph.foldedGraphProj_inj_on_neighbors`,
  `SimpleGraph.foldedGraph_connected`.
- **Two-fold coverings**: `SimpleGraph.IsTwoFoldCover`, `SimpleGraph.IsTwoFoldCover.deckIso`,
  `SimpleGraph.IsTwoFoldCover.liftWalk`, `SimpleGraph.IsTwoFoldCover.existsUnique_liftWalk`,
  `SimpleGraph.IsTwoFoldCover.closedWalkParity`, `SimpleGraph.IsTwoFoldCover.closedWalkParityMul`,
  `SimpleGraph.IsTwoFoldCover.closedWalkParity_append`,
  `SimpleGraph.IsTwoFoldCover.exists_closed_liftWalk_of_lt_edist`,
  `SimpleGraph.IsTwoFoldCover.exists_closed_liftWalk_of_lt_dist`,
  `SimpleGraph.IsTwoFoldCover.foldedGraphIso`.
- **Folded Johnson graph**: `SimpleGraph.johnsonAntipode`, `SimpleGraph.johnsonAntipode_involutive`,
  `SimpleGraph.johnsonAntipode_ne`, `SimpleGraph.dist_johnsonAntipode`,
  `SimpleGraph.isAntipodal_johnsonGraph_two_mul`, `SimpleGraph.foldedJohnsonGraph`,
  `SimpleGraph.IsShortJohnsonEdge`, `SimpleGraph.IsLongJohnsonEdge`,
  `SimpleGraph.not_isShortJohnsonEdge_and_isLongJohnsonEdge`, `SimpleGraph.johnsonCoverMap`,
  `SimpleGraph.johnsonCoverMap_surjective`, `SimpleGraph.johnsonCoverMap_eq_iff`,
  `SimpleGraph.johnsonCoverMap_local_bijection`, `SimpleGraph.isTwoFoldCover_johnsonCoverMap`,
  `SimpleGraph.johnsonCoverMap_longEdge_iff`, `SimpleGraph.connected_foldedJohnsonGraph`,
  `SimpleGraph.foldedGraphJohnsonIso`, `SimpleGraph.foldedJohnsonGraphThreeIsoTop`.
- **Folded hypercube**: `SimpleGraph.cubeAntipode`, `SimpleGraph.dist_cubeAntipode`,
  `SimpleGraph.diam_hypercubeGraph`, `SimpleGraph.isAntipodal_hypercubeGraph`,
  `SimpleGraph.foldedCubeGraph`, `SimpleGraph.IsShortCubeEdge`, `SimpleGraph.IsLongCubeEdge`,
  `SimpleGraph.isLongCubeEdge_iff_eq_not`, `SimpleGraph.not_isShortCubeEdge_and_isLongCubeEdge`,
  `SimpleGraph.cubeCoverMap`, `SimpleGraph.cubeCoverMap_surjective`,
  `SimpleGraph.cubeCoverMap_eq_iff`, `SimpleGraph.cubeCoverMap_local_bijection`,
  `SimpleGraph.isTwoFoldCover_cubeCoverMap`, `SimpleGraph.cubeCoverMap_longEdge_iff`,
  `SimpleGraph.connected_foldedCubeGraph`, `SimpleGraph.foldedGraphHypercubeIso`,
  `SimpleGraph.foldedCubeGraphFourIsoCompleteBipartite`.

## References

* Shamil Asgarli, Sara Krehbiel, Simon MacLean, *Bell coloring graphs: realizability and
  reconstruction*, arXiv:2512.10177 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. General Folded Graph of an Antipodal Graph -/

section FoldedGraph

variable {V : Type*}

/-- The antipodal equivalence relation packaged as a `Setoid V` for an antipodal graph `G`. -/
def antipodalSetoid (G : SimpleGraph V) (hG : G.IsAntipodal) : Setoid V where
  r := G.antipodalRel
  iseqv := hG.equivalence

/-- Definitional unfolding of `SimpleGraph.antipodalSetoid`. -/
theorem antipodalSetoid_def (G : SimpleGraph V) (hG : G.IsAntipodal) :
    G.antipodalSetoid hG = ⟨G.antipodalRel, hG.equivalence⟩ := rfl

@[simp] theorem antipodalSetoid_r (G : SimpleGraph V) (hG : G.IsAntipodal) (u v : V) :
    (G.antipodalSetoid hG).r u v ↔ G.antipodalRel u v := Iff.rfl

/-- The **folded graph** of an antipodal graph `G`, whose vertices are antipodal equivalence
classes and where distinct classes are adjacent iff they contain adjacent representatives in `G`. -/
def foldedGraph (G : SimpleGraph V) (hG : G.IsAntipodal) :
    SimpleGraph (Quotient (G.antipodalSetoid hG)) where
  Adj a b := a ≠ b ∧ ∃ u v, ⟦u⟧ = a ∧ ⟦v⟧ = b ∧ G.Adj u v
  symm.symm _ _ h := by
    obtain ⟨hne, u, v, hu, hv, hadj⟩ := h
    exact ⟨hne.symm, v, u, hv, hu, hadj.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.foldedGraph` adjacency. -/
theorem foldedGraph_def (G : SimpleGraph V) (hG : G.IsAntipodal) :
    (G.foldedGraph hG).Adj =
      fun a b ↦ a ≠ b ∧ ∃ u v, ⟦u⟧ = a ∧ ⟦v⟧ = b ∧ G.Adj u v := rfl

@[simp] theorem foldedGraph_adj (G : SimpleGraph V) (hG : G.IsAntipodal)
    (a b : Quotient (G.antipodalSetoid hG)) :
    (G.foldedGraph hG).Adj a b ↔ a ≠ b ∧ ∃ u v, ⟦u⟧ = a ∧ ⟦v⟧ = b ∧ G.Adj u v := Iff.rfl

/-- Canonical quotient graph homomorphism `G →g G.foldedGraph hG` sending each vertex to its
antipodal equivalence class. -/
def foldedGraphProj (G : SimpleGraph V) (hG : G.IsAntipodal) : G →g G.foldedGraph hG where
  toFun u := ⟦u⟧
  map_rel' {u v} hadj := by
    refine ⟨?_, u, v, rfl, rfl, hadj⟩
    intro heq
    have hant : G.antipodalRel u v := Quotient.exact heq
    rw [hG.connected.antipodalRel_iff] at hant
    rcases hant with rfl | hd
    · exact hadj.ne rfl
    · have h1 : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
      have h2 := hG.two_le_diam
      omega

/-- Definitional unfolding of `SimpleGraph.foldedGraphProj`. -/
theorem foldedGraphProj_def (G : SimpleGraph V) (hG : G.IsAntipodal) :
    (G.foldedGraphProj hG : V → Quotient (G.antipodalSetoid hG)) = Quotient.mk _ := rfl

@[simp] theorem foldedGraphProj_apply (G : SimpleGraph V) (hG : G.IsAntipodal) (u : V) :
    G.foldedGraphProj hG u = ⟦u⟧ := rfl

/-- The quotient projection `foldedGraphProj G hG` is surjective. -/
theorem foldedGraphProj_surjective (G : SimpleGraph V) (hG : G.IsAntipodal) :
    Surjective (G.foldedGraphProj hG) :=
  Quotient.exists_rep

/-- When `3 ≤ G.diam`, `foldedGraphProj` is injective on the open neighborhood of every vertex:
no two distinct antipodal vertices share a common neighbor. -/
theorem foldedGraphProj_inj_on_neighbors {G : SimpleGraph V} (hG : G.IsAntipodal)
    (hd : 3 ≤ G.diam) {u v₁ v₂ : V} (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂)
    (heq : G.foldedGraphProj hG v₁ = G.foldedGraphProj hG v₂) : v₁ = v₂ := by
  have hant : G.antipodalRel v₁ v₂ := Quotient.exact heq
  rw [hG.connected.antipodalRel_iff] at hant
  rcases hant with rfl | hdist
  · rfl
  · have htri := hG.connected.dist_triangle (u := v₁) (v := u) (w := v₂)
    have hd1 : G.dist v₁ u = 1 := dist_eq_one_iff_adj.mpr h₁.symm
    have hd2 : G.dist u v₂ = 1 := dist_eq_one_iff_adj.mpr h₂
    omega

/-- The folded graph of an antipodal graph is connected. -/
theorem foldedGraph_connected (G : SimpleGraph V) (hG : G.IsAntipodal) :
    (G.foldedGraph hG).Connected := by
  refine @Connected.mk _ _ (fun a b ↦ ?_) ?_
  · obtain ⟨u, rfl⟩ := Quotient.exists_rep a
    obtain ⟨v, rfl⟩ := Quotient.exists_rep b
    obtain ⟨p⟩ := hG.connected u v
    exact ⟨p.map (G.foldedGraphProj hG)⟩
  · let ⟨u⟩ := hG.connected.nonempty
    exact ⟨⟦u⟧⟩

end FoldedGraph

/-! ### 2. Two-Fold Graph Coverings, Unique Walk Lifting, and Closed-Walk Parity -/

section TwoFoldCover

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph homomorphism `κ : G →g H` together with a fixed-point-free involution `τ : V → V` is a
**two-fold covering map** if `κ` is surjective, its fibers are precisely `{u, τ u}`, and `κ`
induces a bijection from the neighborhood of each vertex `u` in `G` onto the neighborhood of `κ u`
in `H`. -/
def IsTwoFoldCover (κ : G →g H) (τ : V → V) : Prop :=
  Function.Involutive τ ∧
    (∀ u : V, τ u ≠ u) ∧
    Surjective κ ∧
    (∀ u v : V, κ u = κ v ↔ v = u ∨ v = τ u) ∧
    (∀ u : V, ∀ w : W, H.Adj (κ u) w → ∃! v : V, G.Adj u v ∧ κ v = w)

/-- Definitional unfolding of `SimpleGraph.IsTwoFoldCover`. -/
theorem isTwoFoldCover_def (κ : G →g H) (τ : V → V) :
    IsTwoFoldCover κ τ ↔
      Function.Involutive τ ∧ (∀ u : V, τ u ≠ u) ∧ Surjective κ ∧
        (∀ u v : V, κ u = κ v ↔ v = u ∨ v = τ u) ∧
        (∀ u : V, ∀ w : W, H.Adj (κ u) w → ∃! v : V, G.Adj u v ∧ κ v = w) := Iff.rfl

/-- The deck transformation `τ` of a two-fold covering is an involution. -/
theorem IsTwoFoldCover.involutive {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) :
    Function.Involutive τ := h.1

/-- The deck transformation `τ` of a two-fold covering has no fixed points. -/
theorem IsTwoFoldCover.deck_ne {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) (u : V) :
    τ u ≠ u := h.2.1 u

/-- The covering map `κ` of a two-fold covering is surjective on vertices. -/
theorem IsTwoFoldCover.surjective {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) :
    Surjective κ := h.2.2.1

/-- Two vertices share the same image under `κ` iff they are equal or deck-conjugate. -/
theorem IsTwoFoldCover.fiber_iff {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) (u v : V) :
    κ u = κ v ↔ v = u ∨ v = τ u := h.2.2.2.1 u v

/-- Local bijection on neighborhoods: each edge from `κ u` in `H` lifts uniquely from `u` in `G`. -/
theorem IsTwoFoldCover.local_bijection {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ)
    (u : V) (w : W) (hadj : H.Adj (κ u) w) : ∃! v : V, G.Adj u v ∧ κ v = w :=
  h.2.2.2.2 u w hadj

/-- The two-fold covering map `κ` is invariant under the deck involution `τ`. -/
theorem IsTwoFoldCover.map_deck {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) (u : V) :
    κ (τ u) = κ u :=
  ((h.fiber_iff u (τ u)).mpr (Or.inr rfl)).symm

/-- The deck involution `τ` of any two-fold covering is automatically a graph automorphism of
`G`. -/
def IsTwoFoldCover.deckIso {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) : G ≃g G where
  toEquiv := h.involutive.toPerm τ
  map_rel_iff' {x y} := by
    have hdir : ∀ a b : V, G.Adj a b → G.Adj (τ a) (τ b) := by
      intro a b hab
      have hadjH : H.Adj (κ (τ a)) (κ b) := by rw [h.map_deck]; exact κ.map_rel hab
      obtain ⟨z, ⟨hz_adj, hz_eq⟩, -⟩ := h.local_bijection (τ a) (κ b) hadjH
      rcases (h.fiber_iff b z).mp hz_eq.symm with hz | hz
      · exact (h.deck_ne a ((h.local_bijection b (κ a) (κ.map_rel hab.symm)).unique
          ⟨hz ▸ hz_adj.symm, h.map_deck a⟩ ⟨hab.symm, rfl⟩)).elim
      · exact hz ▸ hz_adj
    exact ⟨fun hxy ↦ by simpa [h.involutive x, h.involutive y] using hdir (τ x) (τ y) hxy,
      hdir x y⟩

@[simp] theorem IsTwoFoldCover.deckIso_apply {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ)
    (u : V) : h.deckIso u = τ u := rfl

/-- Unique walk lifting along a two-fold covering: given a walk `p : H.Walk a b` and a starting
lift `u` with `κ u = a`, returns the lifted endpoint `v` and lifted walk `G.Walk u v`. -/
noncomputable def IsTwoFoldCover.liftWalk {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) :
    ∀ (u : V) {a b : W}, κ u = a → H.Walk a b → Σ v : V, G.Walk u v
  | u, _, _, _, .nil => ⟨u, .nil⟩
  | u, _, _, hu, .cons hadj p =>
    let hex := h.local_bijection u _ (hu ▸ hadj)
    let rest := h.liftWalk hex.choose hex.choose_spec.1.2 p
    ⟨rest.1, .cons hex.choose_spec.1.1 rest.2⟩

/-- The lifted endpoint of `IsTwoFoldCover.liftWalk` projects to the target endpoint of `p`. -/
theorem IsTwoFoldCover.liftWalk_end_apply {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) :
    ∀ (u : V) {a b : W} (hu : κ u = a) (p : H.Walk a b), κ (h.liftWalk u hu p).1 = b
  | _, _, _, hu, .nil => hu
  | u, _, _, hu, .cons hadj p =>
    h.liftWalk_end_apply (h.local_bijection u _ (hu ▸ hadj)).choose
      (h.local_bijection u _ (hu ▸ hadj)).choose_spec.1.2 p

/-- Walk lifting preserves walk length. -/
@[simp] theorem IsTwoFoldCover.liftWalk_length {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) :
    ∀ (u : V) {a b : W} (hu : κ u = a) (p : H.Walk a b), (h.liftWalk u hu p).2.length = p.length
  | _, _, _, _, .nil => rfl
  | u, _, _, hu, .cons hadj p => by
    let hex := h.local_bijection u _ (hu ▸ hadj)
    simp [IsTwoFoldCover.liftWalk, h.liftWalk_length hex.choose hex.choose_spec.1.2 p]

/-- Projecting the lifted walk back along `κ` recovers the original walk `p`. -/
theorem IsTwoFoldCover.liftWalk_map {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) :
    ∀ (u : V) {a b : W} (hu : κ u = a) (p : H.Walk a b),
      ((h.liftWalk u hu p).2.map κ).copy hu (h.liftWalk_end_apply u hu p) = p
  | _, _, _, hu, .nil => by subst hu; rfl
  | u, _, _, hu, .cons hadj p => by
    subst hu
    let hex := h.local_bijection u _ hadj
    have ih := h.liftWalk_map hex.choose hex.choose_spec.1.2 p
    simp only [IsTwoFoldCover.liftWalk, Walk.map_cons]
    have hcopy : ∀ {x y z : W} (hxy : H.Adj x y) {w : W} (hw : w = y)
        (q : H.Walk w z) {z' : W} (hz : z = z'),
        (Walk.cons (hw ▸ hxy) q).copy rfl hz = Walk.cons hxy (q.copy hw hz) := by
      intro _ _ _ _ _ hw _ _ hz; subst hw; subst hz; rfl
    exact (hcopy hadj hex.choose_spec.1.2 _ _).trans (congrArg (Walk.cons hadj) ih)

/-- **Uniqueness of walk lifting**: any walk `q : G.Walk u v` whose projection under `κ` equals `p`
coincides with `h.liftWalk u hu p`. -/
theorem IsTwoFoldCover.liftWalk_unique {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ) :
    ∀ {u v : V} (q : G.Walk u v) {a b : W} (hu : κ u = a) (hv : κ v = b) (p : H.Walk a b),
      (q.map κ).copy hu hv = p → (⟨v, q⟩ : Σ w : V, G.Walk u w) = h.liftWalk u hu p
  | u, _, .nil, _, _, hu, hv, p, hp => by
    subst hu; subst hv; cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  | u, v, .cons (v := v₁) hadj q, _, _, hu, hv, p, hp => by
    subst hu
    cases p with
    | nil => simp at hp
    | @cons _ c b hbc p' =>
      have hproj_c : κ v₁ = c := by
        cases hv; simp only [Walk.map_cons, Walk.copy_rfl_rfl, Walk.cons.injEq] at hp; exact hp.1
      have hv1 : v₁ = (h.local_bijection u c hbc).choose :=
        (h.local_bijection u c hbc).unique ⟨hadj, hproj_c⟩ (h.local_bijection u c hbc).choose_spec.1
      have hp' : (q.map κ).copy hproj_c hv = p' := by
        cases hv; cases hproj_c
        simp only [Walk.map_cons, Walk.copy_rfl_rfl, Walk.cons.injEq] at hp
        exact eq_of_heq hp.2
      have ih := h.liftWalk_unique q hproj_c hv p' hp'
      have hcons : ∀ {v₀ : V} (hadj₀ : G.Adj u v₀) (w₁ w₂ : V) (r₁ : G.Walk v₀ w₁)
          (r₂ : G.Walk v₀ w₂), (⟨w₁, r₁⟩ : Σ w, G.Walk v₀ w) = ⟨w₂, r₂⟩ →
          (⟨w₁, Walk.cons hadj₀ r₁⟩ : Σ w, G.Walk u w) = ⟨w₂, Walk.cons hadj₀ r₂⟩ := by
        intro v₀ hadj₀ w₁ w₂ r₁ r₂ heq; cases heq; rfl
      subst hv1
      exact hcons hadj v _ q _ ih

/-- **Unique walk lifting theorem**: for every walk `p : H.Walk a b` and lift `u` of `a`, there is
a unique pair `⟨v, q⟩ : Σ v, G.Walk u v` projecting to `p`. -/
theorem IsTwoFoldCover.existsUnique_liftWalk {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ)
    (u : V) {a b : W} (hu : κ u = a) (p : H.Walk a b) :
    ∃! vq : Σ v : V, G.Walk u v, ∃ hv : κ vq.1 = b, (vq.2.map κ).copy hu hv = p :=
  ⟨h.liftWalk u hu p, ⟨h.liftWalk_end_apply u hu p, h.liftWalk_map u hu p⟩,
    fun ⟨_, q⟩ ⟨hv, hq⟩ ↦ h.liftWalk_unique q hu hv p hq⟩

/-- Applying the deck automorphism `h.deckIso` to the lift from `u` yields the lift from `τ u`. -/
theorem IsTwoFoldCover.liftWalk_deck {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ)
    (u : V) {a b : W} (hu : κ u = a) (p : H.Walk a b) :
    h.liftWalk (τ u) ((h.map_deck u).trans hu) p =
      ⟨τ (h.liftWalk u hu p).1, (h.liftWalk u hu p).2.map h.deckIso.toHom⟩ := by
  symm
  refine h.liftWalk_unique ((h.liftWalk u hu p).2.map h.deckIso.toHom)
    ((h.map_deck u).trans hu) ((h.map_deck _).trans (h.liftWalk_end_apply u hu p)) p ?_
  have hcomp : κ.comp h.deckIso.toHom = κ := by ext x; exact h.map_deck x
  have haux : ∀ (k : G →g H) (hk : k = κ) {x y : V} (q : G.Walk x y)
      {c d : W} (hc₁ : k x = c) (hd₁ : k y = d) (hc₂ : κ x = c) (hd₂ : κ y = d),
      (q.map k).copy hc₁ hd₁ = (q.map κ).copy hc₂ hd₂ := by
    rintro k rfl _ _ _ _ _ _ _ _ _; rfl
  rw [show (((h.liftWalk u hu p).2.map h.deckIso.toHom).map κ).copy ((h.map_deck u).trans hu)
      ((h.map_deck _).trans (h.liftWalk_end_apply u hu p)) =
      ((h.liftWalk u hu p).2.map (κ.comp h.deckIso.toHom)).copy ((h.map_deck u).trans hu)
        ((h.map_deck _).trans (h.liftWalk_end_apply u hu p)) from by
    congr 1; exact Walk.map_map _ _ _]
  exact (haux (κ.comp h.deckIso.toHom) hcomp _ _ _ hu (h.liftWalk_end_apply u hu p)).trans
    (h.liftWalk_map u hu p)

/-- Lifting a concatenation of walks equals concatenating their consecutive lifts. -/
theorem IsTwoFoldCover.liftWalk_append {κ : G →g H} {τ : V → V} (h : IsTwoFoldCover κ τ)
    (u : V) {a b c : W} (hu : κ u = a) (p : H.Walk a b) (q : H.Walk b c) :
    h.liftWalk u hu (p.append q) =
      let L₁ := h.liftWalk u hu p
      let L₂ := h.liftWalk L₁.1 (h.liftWalk_end_apply u hu p) q
      ⟨L₂.1, L₁.2.append L₂.2⟩ := by
  symm; dsimp only
  set L₁ := h.liftWalk u hu p
  set L₂ := h.liftWalk L₁.1 (h.liftWalk_end_apply u hu p) q
  refine h.liftWalk_unique (L₁.2.append L₂.2) hu
    (h.liftWalk_end_apply L₁.1 (h.liftWalk_end_apply u hu p) q) (p.append q) ?_
  rw [Walk.map_append]
  have haux : ∀ {x y z : W} (r₁ : H.Walk x y) (r₂ : H.Walk y z)
      (hx : x = a) (hy : y = b) (hz : z = c),
      (r₁.append r₂).copy hx hz = (r₁.copy hx hy).append (r₂.copy hy hz) := by
    intro _ _ _ _ _ hx hy hz; subst hx; subst hy; subst hz; rfl
  rw [haux _ _ hu (h.liftWalk_end_apply u hu p)
    (h.liftWalk_end_apply L₁.1 (h.liftWalk_end_apply u hu p) q),
    h.liftWalk_map u hu p, h.liftWalk_map L₁.1 (h.liftWalk_end_apply u hu p) q]

/-- The **closed-walk parity** of a closed walk `p : H.Walk (κ u) (κ u)` in `ZMod 2`: `0` if `p`
lifts to a closed walk based at `u`, and `1` if its lift ends at the deck mate `τ u`. -/
noncomputable def IsTwoFoldCover.closedWalkParity {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) (u : V) (p : H.Walk (κ u) (κ u)) : ZMod 2 := by
  classical exact if (h.liftWalk u rfl p).1 = u then 0 else 1

/-- Definitional unfolding of `IsTwoFoldCover.closedWalkParity`. -/
theorem IsTwoFoldCover.closedWalkParity_def {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) (u : V) (p : H.Walk (κ u) (κ u))
    [Decidable ((h.liftWalk u rfl p).1 = u)] :
    h.closedWalkParity u p = if (h.liftWalk u rfl p).1 = u then 0 else 1 := by
  unfold closedWalkParity; congr!

/-- `closedWalkParity u p = 0` iff the lifted walk from `u` closes back at `u`. -/
theorem IsTwoFoldCover.closedWalkParity_eq_zero_iff {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) (u : V) (p : H.Walk (κ u) (κ u)) :
    h.closedWalkParity u p = 0 ↔ (h.liftWalk u rfl p).1 = u := by
  classical rw [closedWalkParity_def]; split_ifs with heq <;> simp [heq]

/-- `closedWalkParity u p = 1` iff the lifted walk from `u` ends at the deck mate `τ u`. -/
theorem IsTwoFoldCover.closedWalkParity_eq_one_iff {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) (u : V) (p : H.Walk (κ u) (κ u)) :
    h.closedWalkParity u p = 1 ↔ (h.liftWalk u rfl p).1 = τ u := by
  classical
  have hfib : (h.liftWalk u rfl p).1 = u ∨ (h.liftWalk u rfl p).1 = τ u :=
    (h.fiber_iff u (h.liftWalk u rfl p).1).mp (h.liftWalk_end_apply u rfl p).symm
  rw [closedWalkParity_def]
  split_ifs with heq
  · exact ⟨fun h01 ↦ ((by decide : (0 : ZMod 2) ≠ 1) h01).elim,
      fun hτ ↦ (h.deck_ne u (hτ.symm.trans heq)).elim⟩
  · exact ⟨fun _ ↦ hfib.resolve_left heq, fun _ ↦ rfl⟩

/-- The trivial closed walk has parity `0`. -/
@[simp] theorem IsTwoFoldCover.closedWalkParity_nil {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) (u : V) : h.closedWalkParity u .nil = 0 :=
  (h.closedWalkParity_eq_zero_iff u .nil).mpr rfl

/-- **Closed-walk parity homomorphism (`ZMod 2`)**: parity is additive under walk concatenation. -/
theorem IsTwoFoldCover.closedWalkParity_append {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) (u : V) (p q : H.Walk (κ u) (κ u)) :
    h.closedWalkParity u (p.append q) = h.closedWalkParity u p + h.closedWalkParity u q := by
  classical
  have happ := congrArg Sigma.fst (h.liftWalk_append u rfl p q)
  dsimp only at happ
  have hfib_p : (h.liftWalk u rfl p).1 = u ∨ (h.liftWalk u rfl p).1 = τ u :=
    (h.fiber_iff u _).mp (h.liftWalk_end_apply u rfl p).symm
  have hfib_q : (h.liftWalk u rfl q).1 = u ∨ (h.liftWalk u rfl q).1 = τ u :=
    (h.fiber_iff u _).mp (h.liftWalk_end_apply u rfl q).symm
  rcases hfib_p with hp | hp
  · have hend : (h.liftWalk u rfl (p.append q)).1 = (h.liftWalk u rfl q).1 := by
      rw [happ]; generalize h.liftWalk_end_apply u rfl p = he; revert he; rw [hp]; intro; rfl
    rw [(h.closedWalkParity_eq_zero_iff u p).mpr hp, zero_add]
    simp only [closedWalkParity_def, hend]
  · have hdeck := congrArg Sigma.fst (h.liftWalk_deck u rfl q)
    dsimp only at hdeck
    have hend : (h.liftWalk u rfl (p.append q)).1 = τ (h.liftWalk u rfl q).1 := by
      rw [happ, ← hdeck]
      generalize h.liftWalk_end_apply u rfl p = he; revert he; rw [hp]; intro; rfl
    rw [(h.closedWalkParity_eq_one_iff u p).mpr hp]
    rcases hfib_q with hq | hq
    · rw [(h.closedWalkParity_eq_zero_iff u q).mpr hq, add_zero,
        (h.closedWalkParity_eq_one_iff u (p.append q)).mpr (by rw [hend, hq])]
    · rw [(h.closedWalkParity_eq_one_iff u q).mpr hq,
        (h.closedWalkParity_eq_zero_iff u (p.append q)).mpr (by rw [hend, hq, h.involutive u])]
      decide

/-- Reversing a closed walk preserves its parity in `ZMod 2`. -/
@[simp] theorem IsTwoFoldCover.closedWalkParity_reverse {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) (u : V) (p : H.Walk (κ u) (κ u)) :
    h.closedWalkParity u p.reverse = h.closedWalkParity u p := by
  have hfib : (h.liftWalk u rfl p).1 = u ∨ (h.liftWalk u rfl p).1 = τ u :=
    (h.fiber_iff u _).mp (h.liftWalk_end_apply u rfl p).symm
  set L := h.liftWalk u rfl p
  have hmap_rev : (L.2.reverse.map κ).copy (h.liftWalk_end_apply u rfl p) rfl = p.reverse := by
    have hm := h.liftWalk_map u rfl p
    conv_rhs => rw [← hm]
    rw [← Walk.reverse_map]
    have haux : ∀ {x y : W} (r : H.Walk x y) (hx : x = κ u) (hy : y = κ u),
        r.reverse.copy hy hx = (r.copy hx hy).reverse := by
      intro _ _ _ hx hy; subst hx; subst hy; rfl
    exact haux (L.2.map κ) rfl (h.liftWalk_end_apply u rfl p)
  have h1 := congrArg Sigma.fst
    (h.liftWalk_unique L.2.reverse (h.liftWalk_end_apply u rfl p) rfl p.reverse hmap_rev)
  dsimp only at h1
  rcases hfib with hp | hp
  · have hend : (h.liftWalk u rfl p.reverse).1 = u := by
      generalize h.liftWalk_end_apply u rfl p = he at h1
      revert h1 he; rw [hp]; exact fun _ h1 ↦ h1.symm
    rw [(h.closedWalkParity_eq_zero_iff u p).mpr hp,
      (h.closedWalkParity_eq_zero_iff u p.reverse).mpr hend]
  · have hdeck := congrArg Sigma.fst (h.liftWalk_deck u rfl p.reverse)
    dsimp only at hdeck
    have h2 : (h.liftWalk (τ u) (h.map_deck u) p.reverse).1 = u := by
      generalize h.liftWalk_end_apply u rfl p = he at h1
      revert h1 he; rw [hp]; exact fun _ h1 ↦ h1.symm
    have hend : (h.liftWalk u rfl p.reverse).1 = τ u := by
      have h3 : τ (h.liftWalk u rfl p.reverse).1 = u := by rw [← hdeck, h2]
      calc (h.liftWalk u rfl p.reverse).1 = τ (τ (h.liftWalk u rfl p.reverse).1) :=
              (h.involutive _).symm
        _ = τ u := congrArg τ h3
    rw [(h.closedWalkParity_eq_one_iff u p).mpr hp,
      (h.closedWalkParity_eq_one_iff u p.reverse).mpr hend]

/-- Multiplicative form of the closed-walk parity homomorphism into `Multiplicative (ZMod 2)`. -/
noncomputable def IsTwoFoldCover.closedWalkParityMul {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) (u : V) (p : H.Walk (κ u) (κ u)) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (h.closedWalkParity u p)

@[simp] theorem IsTwoFoldCover.closedWalkParityMul_nil {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) (u : V) : h.closedWalkParityMul u .nil = 1 := by
  simp [closedWalkParityMul]

/-- Multiplicativity of `IsTwoFoldCover.closedWalkParityMul` under walk concatenation. -/
theorem IsTwoFoldCover.closedWalkParityMul_append {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) (u : V) (p q : H.Walk (κ u) (κ u)) :
    h.closedWalkParityMul u (p.append q) =
      h.closedWalkParityMul u p * h.closedWalkParityMul u q := by
  simp [closedWalkParityMul, h.closedWalkParity_append]

/-- **Lifting criterion for short closed walks (extended distance)**: any closed walk in `H`
based at `κ u` of length strictly less than `G.edist u (τ u)` has parity `0`. -/
theorem IsTwoFoldCover.closedWalkParity_eq_zero_of_lt_edist {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) {u : V} {p : H.Walk (κ u) (κ u)}
    (hlen : (p.length : ENat) < G.edist u (τ u)) :
    h.closedWalkParity u p = 0 := by
  rw [h.closedWalkParity_eq_zero_iff]
  by_contra hne
  have hfib : (h.liftWalk u rfl p).1 = u ∨ (h.liftWalk u rfl p).1 = τ u :=
    (h.fiber_iff u _).mp (h.liftWalk_end_apply u rfl p).symm
  have hτ : (h.liftWalk u rfl p).1 = τ u := hfib.resolve_left hne
  have hed : G.edist u (h.liftWalk u rfl p).1 ≤ ((h.liftWalk u rfl p).2.length : ENat) :=
    edist_le (h.liftWalk u rfl p).2
  rw [h.liftWalk_length] at hed
  rw [hτ] at hed
  exact not_lt_of_ge hed hlen

/-- Every closed walk in `H` based at `κ u` shorter than `G.edist u (τ u)` lifts to a closed walk
in `G` based at `u`. -/
theorem IsTwoFoldCover.exists_closed_liftWalk_of_lt_edist {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) {u : V} {p : H.Walk (κ u) (κ u)}
    (hlen : (p.length : ENat) < G.edist u (τ u)) :
    ∃ q : G.Walk u u, q.map κ = p := by
  have hend : (h.liftWalk u rfl p).1 = u :=
    (h.closedWalkParity_eq_zero_iff u p).mp (h.closedWalkParity_eq_zero_of_lt_edist hlen)
  set L := h.liftWalk u rfl p
  refine ⟨L.2.copy rfl hend, ?_⟩
  have haux : ∀ {v : V} (q : G.Walk u v) (hv : v = u) (hκ : κ v = κ u),
      (q.copy rfl hv).map κ = (q.map κ).copy rfl hκ := by
    intro _ _ hv _; subst hv; rfl
  rw [haux L.2 hend (h.liftWalk_end_apply u rfl p)]
  exact h.liftWalk_map u rfl p

/-- Every closed walk in `H` based at `κ u` shorter than `G.dist u (τ u)` (when `u` and `τ u` are
in the same component of `G`) lifts to a closed walk in `G` based at `u`. -/
theorem IsTwoFoldCover.exists_closed_liftWalk_of_lt_dist {κ : G →g H} {τ : V → V}
    (h : IsTwoFoldCover κ τ) {u : V} {p : H.Walk (κ u) (κ u)}
    (hreach : G.Reachable u (τ u)) (hlen : p.length < G.dist u (τ u)) :
    ∃ q : G.Walk u u, q.map κ = p :=
  h.exists_closed_liftWalk_of_lt_edist (by rw [← hreach.coe_dist_eq_edist]; exact_mod_cast hlen)

/-- Canonical graph isomorphism `G.foldedGraph hG ≃g H` induced by any two-fold covering
`κ : G →g H` with right inverse `sec : W → V` whose fibers coincide with `G.antipodalRel`. -/
def IsTwoFoldCover.foldedGraphIso (hG : G.IsAntipodal) {κ : G →g H} {τ : V → V}
    (hcov : IsTwoFoldCover κ τ) (hrel : ∀ u v, G.antipodalRel u v ↔ v = u ∨ v = τ u)
    (sec : W → V) (hsec : ∀ w, κ (sec w) = w) :
    G.foldedGraph hG ≃g H where
  toFun := Quotient.lift κ fun u v huv ↦ (hcov.fiber_iff u v).mpr ((hrel u v).mp huv)
  invFun w := ⟦sec w⟧
  left_inv a := by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep a
    exact Quotient.sound ((hrel _ u).mpr ((hcov.fiber_iff _ u).mp (hsec (κ u))))
  right_inv w := hsec w
  map_rel_iff' {a b} := by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep a
    obtain ⟨v, rfl⟩ := Quotient.exists_rep b
    change H.Adj (κ u) (κ v) ↔ (G.foldedGraph hG).Adj ⟦u⟧ ⟦v⟧
    constructor
    · intro hadj
      obtain ⟨v', ⟨huv', hkv'⟩, -⟩ := hcov.local_bijection u (κ v) hadj
      have hv_eq : (⟦v'⟧ : Quotient (G.antipodalSetoid hG)) = ⟦v⟧ :=
        Quotient.sound ((hrel v' v).mpr ((hcov.fiber_iff v' v).mp hkv'))
      refine ⟨fun hq ↦ hadj.ne ((hcov.fiber_iff u v).mpr ((hrel u v).mp (Quotient.exact hq))),
        u, v', rfl, hv_eq, huv'⟩
    · rintro ⟨-, u', v', hu', hv', hadj⟩
      have hu_eq : κ u' = κ u := (hcov.fiber_iff u' u).mpr ((hrel u' u).mp (Quotient.exact hu'))
      have hv_eq : κ v' = κ v := (hcov.fiber_iff v' v).mpr ((hrel v' v).mp (Quotient.exact hv'))
      rw [← hu_eq, ← hv_eq]
      exact κ.map_rel hadj

@[simp] theorem IsTwoFoldCover.foldedGraphIso_apply_mk (hG : G.IsAntipodal) {κ : G →g H}
    {τ : V → V} (hcov : IsTwoFoldCover κ τ)
    (hrel : ∀ u v, G.antipodalRel u v ↔ v = u ∨ v = τ u) (sec : W → V) (hsec : ∀ w, κ (sec w) = w)
    (u : V) :
    hcov.foldedGraphIso hG hrel sec hsec ⟦u⟧ = κ u := rfl

end TwoFoldCover

/-! ### 3. Folded Johnson Graph -/

section FoldedJohnson

/-- The antipodal complement map on `k`-subsets of `Fin (2 * k)`. -/
def johnsonAntipode {k : ℕ} (s : {s : Finset (Fin (2 * k)) // s.card = k}) :
    {s : Finset (Fin (2 * k)) // s.card = k} :=
  ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]; omega⟩

/-- Definitional unfolding of `SimpleGraph.johnsonAntipode`. -/
theorem johnsonAntipode_def {k : ℕ} (s : {s : Finset (Fin (2 * k)) // s.card = k}) :
    johnsonAntipode s =
        ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]; omega⟩ := rfl

@[simp, grind =] theorem johnsonAntipode_val {k : ℕ}
    (s : {s : Finset (Fin (2 * k)) // s.card = k}) :
    (johnsonAntipode s).val = s.valᶜ := rfl

/-- `SimpleGraph.johnsonAntipode` is an involution. -/
theorem johnsonAntipode_involutive (k : ℕ) : Function.Involutive (johnsonAntipode (k := k)) :=
  fun s ↦ Subtype.ext (compl_compl s.val)

@[simp] theorem johnsonAntipode_johnsonAntipode {k : ℕ}
    (s : {s : Finset (Fin (2 * k)) // s.card = k}) :
    johnsonAntipode (johnsonAntipode s) = s :=
  johnsonAntipode_involutive k s

/-- For `1 ≤ k`, no `k`-subset of `Fin (2 * k)` equals its antipodal complement. -/
theorem johnsonAntipode_ne {k : ℕ} (hk : 1 ≤ k) (s : {s : Finset (Fin (2 * k)) // s.card = k}) :
    johnsonAntipode s ≠ s := by
  intro heq
  have hval : s.valᶜ = s.val := congrArg Subtype.val heq
  have hempty : s.val = ∅ := by rw [← Finset.inter_self s.val]; nth_rw 2 [← hval]; simp
  have := s.property; rw [hempty, Finset.card_empty] at this; omega

/-- Every `k`-subset of `Fin (2 * k)` lies at distance `k` from its antipode in
`johnsonGraph (Fin (2 * k)) k`. -/
theorem dist_johnsonAntipode {k : ℕ} (s : {s : Finset (Fin (2 * k)) // s.card = k}) :
    (johnsonGraph (Fin (2 * k)) k).dist s (johnsonAntipode s) = k := by
  rw [dist_johnsonGraph, johnsonAntipode_val,
    Finset.disjoint_iff_inter_eq_empty.mp disjoint_compl_right, Finset.card_empty, Nat.sub_zero]

/-- `johnsonAntipode` preserves adjacency in `johnsonGraph (Fin (2 * k)) k`. -/
theorem johnsonGraph_adj_antipode_iff {k : ℕ}
    (s t : {s : Finset (Fin (2 * k)) // s.card = k}) :
    (johnsonGraph (Fin (2 * k)) k).Adj (johnsonAntipode s) (johnsonAntipode t) ↔
      (johnsonGraph (Fin (2 * k)) k).Adj s t := by
  have hcard : ((johnsonAntipode s).val ∩ (johnsonAntipode t).val).card = (s.val ∩ t.val).card := by
    rw [johnsonAntipode_val, johnsonAntipode_val, ← Finset.compl_union, Finset.card_compl,
      Fintype.card_fin]
    have hu := Finset.card_union_add_card_inter s.val t.val
    rw [s.property, t.property] at hu; omega
  rw [johnsonGraph_adj, johnsonGraph_adj, hcard]

/-- For `2 ≤ k`, the Johnson graph `johnsonGraph (Fin (2 * k)) k` is antipodal. -/
theorem isAntipodal_johnsonGraph_two_mul {k : ℕ} (hk : 2 ≤ k) :
    (johnsonGraph (Fin (2 * k)) k).IsAntipodal :=
  isAntipodal_johnsonGraph_of_card_eq_two_mul (Fintype.card_fin (2 * k)) hk

/-- The **folded Johnson graph** $\bar{J}(2k, k)$ realized on `(k - 1)`-subsets of
`Fin (2 * k - 1)`, obtained by merging distance `1` (short edges) and distance `k - 1` (disjoint /
long edges) in `J(2k - 1, k - 1)`. -/
def foldedJohnsonGraph (k : ℕ) : SimpleGraph {s : Finset (Fin (2 * k - 1)) // s.card = k - 1} where
  Adj s t := s ≠ t ∧ ((s.val ∩ t.val).card + 1 = k - 1 ∨ Disjoint s.val t.val)
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp (fun h' ↦ by rwa [Finset.inter_comm]) fun h' ↦ h'.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.foldedJohnsonGraph` adjacency. -/
theorem foldedJohnsonGraph_def (k : ℕ) :
    (foldedJohnsonGraph k).Adj =
      fun s t ↦ s ≠ t ∧ ((s.val ∩ t.val).card + 1 = k - 1 ∨ Disjoint s.val t.val) := rfl

@[simp, grind =] theorem foldedJohnsonGraph_adj (k : ℕ)
    (s t : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) :
    (foldedJohnsonGraph k).Adj s t ↔
      s ≠ t ∧ ((s.val ∩ t.val).card + 1 = k - 1 ∨ Disjoint s.val t.val) := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.foldedJohnsonGraph`. -/
instance instDecidableRelFoldedJohnsonGraphAdj (k : ℕ) :
    DecidableRel (foldedJohnsonGraph k).Adj :=
  fun s t ↦ inferInstanceAs (Decidable (s ≠ t ∧
      ((s.val ∩ t.val).card + 1 = k - 1 ∨ Disjoint s.val t.val)))

/-- A **short edge** in `foldedJohnsonGraph k`: two `(k - 1)`-subsets sharing `k - 2` elements. -/
def IsShortJohnsonEdge (k : ℕ)
    (s t : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) : Prop :=
  (s.val ∩ t.val).card + 1 = k - 1

/-- Definitional unfolding of `SimpleGraph.IsShortJohnsonEdge`. -/
theorem isShortJohnsonEdge_def (k : ℕ)
    (s t : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) :
    IsShortJohnsonEdge k s t ↔ (s.val ∩ t.val).card + 1 = k - 1 := Iff.rfl

@[simp, grind =] theorem isShortJohnsonEdge_iff (k : ℕ)
    (s t : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) :
    IsShortJohnsonEdge k s t ↔ (s.val ∩ t.val).card + 1 = k - 1 := Iff.rfl

/-- A **long edge** in `foldedJohnsonGraph k`: two distinct disjoint `(k - 1)`-subsets. -/
def IsLongJohnsonEdge (k : ℕ)
    (s t : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) : Prop :=
  s ≠ t ∧ Disjoint s.val t.val

/-- Definitional unfolding of `SimpleGraph.IsLongJohnsonEdge`. -/
theorem isLongJohnsonEdge_def (k : ℕ)
    (s t : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) :
    IsLongJohnsonEdge k s t ↔ s ≠ t ∧ Disjoint s.val t.val := Iff.rfl

@[simp, grind =] theorem isLongJohnsonEdge_iff (k : ℕ)
    (s t : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) :
    IsLongJohnsonEdge k s t ↔ s ≠ t ∧ Disjoint s.val t.val := Iff.rfl

/-- Adjacency in `foldedJohnsonGraph k` decomposes as short edges or long edges. -/
theorem foldedJohnsonGraph_adj_iff_short_or_long (k : ℕ)
    (s t : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) :
    (foldedJohnsonGraph k).Adj s t ↔ IsShortJohnsonEdge k s t ∨ IsLongJohnsonEdge k s t := by
  refine ⟨fun ⟨hne, h⟩ ↦ h.imp id (fun hd ↦ ⟨hne, hd⟩), fun h ↦ ?_⟩
  rcases h with hs | hl
  · refine ⟨fun heq ↦ ?_, Or.inl hs⟩
    subst heq; rw [isShortJohnsonEdge_iff, Finset.inter_self, s.property] at hs; omega
  · exact ⟨hl.1, Or.inr hl.2⟩

/-- For `3 ≤ k`, short edges and long edges in `foldedJohnsonGraph k` are disjoint. -/
theorem not_isShortJohnsonEdge_and_isLongJohnsonEdge {k : ℕ} (hk : 3 ≤ k)
    (s t : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) :
    ¬ (IsShortJohnsonEdge k s t ∧ IsLongJohnsonEdge k s t) := by
  rintro ⟨hs, _, hdisj⟩
  rw [isShortJohnsonEdge_iff, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hs
  omega

private lemma johnsonEmb_ne_last {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k - 1)) :
    Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k) i ≠
      Fin.cast (by omega) (Fin.last (2 * k - 1)) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.castLEEmb_apply, Fin.val_castLE, Fin.val_cast, Fin.val_last] at hv
  omega

private lemma map_johnsonFilter {k : ℕ} (hk : 1 ≤ k) (s : Finset (Fin (2 * k))) :
    (Finset.univ.filter fun i : Fin (2 * k - 1) ↦
        Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k) i ∈ s).map (Fin.castLEEmb (by omega)) =
      s.erase (Fin.cast (by omega) (Fin.last (2 * k - 1))) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨johnsonEmb_ne_last hk i, hi⟩
  · rintro ⟨hne, hxs⟩
    have hlt : x.val < 2 * k - 1 := by
      have hne' : x.val ≠ 2 * k - 1 := fun hv ↦ hne (Fin.ext (by simpa using hv))
      omega
    exact ⟨⟨x.val, hlt⟩, by simpa [Fin.castLEEmb] using hxs, Fin.ext rfl⟩

private lemma card_johnsonFilter {k : ℕ} (hk : 1 ≤ k) (s : Finset (Fin (2 * k))) :
    (Finset.univ.filter fun i : Fin (2 * k - 1) ↦
        Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k) i ∈ s).card =
      if Fin.cast (by omega) (Fin.last (2 * k - 1)) ∈ s then s.card - 1 else s.card := by
  rw [← Finset.card_map (Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k)), map_johnsonFilter hk s]
  split_ifs with h
  · exact Finset.card_erase_of_mem h
  · rw [Finset.erase_eq_of_notMem h]

private lemma johnsonFilter_compl {k : ℕ} (hk : 1 ≤ k) (s : Finset (Fin (2 * k))) :
    (Finset.univ.filter fun i : Fin (2 * k - 1) ↦
        Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k) i ∈ sᶜ) =
      (Finset.univ.filter fun i : Fin (2 * k - 1) ↦
        Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k) i ∈ s)ᶜ := by ext i; simp

private lemma johnsonFilter_inter {k : ℕ} (hk : 1 ≤ k) (s t : Finset (Fin (2 * k))) :
    (Finset.univ.filter fun i : Fin (2 * k - 1) ↦
        Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k) i ∈ s ∩ t) =
      (Finset.univ.filter fun i : Fin (2 * k - 1) ↦
          Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k) i ∈ s) ∩
        (Finset.univ.filter fun i : Fin (2 * k - 1) ↦
          Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k) i ∈ t) := by ext i; simp

private lemma johnsonFilter_insert_last {k : ℕ} (hk : 1 ≤ k) (w : Finset (Fin (2 * k - 1))) :
    (Finset.univ.filter fun i : Fin (2 * k - 1) ↦
        Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k) i ∈
          insert (Fin.cast (by omega) (Fin.last (2 * k - 1)))
            (w.map (Fin.castLEEmb (by omega)))) = w := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    johnsonEmb_ne_last hk i, false_or, Finset.mem_map, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right]

/-- Canonical $2$-to-$1$ covering graph homomorphism
`johnsonGraph (Fin (2 * k)) k →g foldedJohnsonGraph k` sending `s` to `s \ {2k - 1}` when
`2k - 1 ∈ s` and to `[2k - 1] \ s` otherwise. -/
def johnsonCoverMap (k : ℕ) (hk : 2 ≤ k) :
    johnsonGraph (Fin (2 * k)) k →g foldedJohnsonGraph k where
  toFun s :=
    if h : Fin.cast (by omega) (Fin.last (2 * k - 1)) ∈ s.val then
      ⟨Finset.univ.filter fun i : Fin (2 * k - 1) ↦ Fin.castLEEmb (by omega) i ∈ s.val,
        by rw [card_johnsonFilter (by omega)]; simp only [h, ↓reduceIte, s.property]⟩
    else
      ⟨(Finset.univ.filter fun i : Fin (2 * k - 1) ↦ Fin.castLEEmb (by omega) i ∈ s.val)ᶜ,
        by
          rw [Finset.card_compl, Fintype.card_fin, card_johnsonFilter (by omega)]
          simp only [h, ↓reduceIte, s.property]; omega⟩
  map_rel' {s t} hadj := by
    let F : Finset (Fin (2 * k)) → Finset (Fin (2 * k - 1)) :=
      fun a ↦ Finset.univ.filter fun i : Fin (2 * k - 1) ↦ Fin.castLEEmb (by omega) i ∈ a
    let m : Fin (2 * k) := Fin.cast (by omega) (Fin.last (2 * k - 1))
    let g : {u : Finset (Fin (2 * k)) // u.card = k} → Finset (Fin (2 * k - 1)) :=
      fun u ↦ if m ∈ u.val then F u.val else (F u.val)ᶜ
    have hval : ∀ (u : {u : Finset (Fin (2 * k)) // u.card = k})
        (h₁ : m ∈ u.val → (F u.val).card = k - 1) (h₂ : m ∉ u.val → (F u.val)ᶜ.card = k - 1),
        (if h : m ∈ u.val then (⟨F u.val, h₁ h⟩ : {w : Finset (Fin (2 * k - 1)) // w.card = k - 1})
          else ⟨(F u.val)ᶜ, h₂ h⟩).val = g u := fun u _ _ ↦ by
      dsimp [g]; split_ifs <;> rfl
    have hg_ant : ∀ u, g (johnsonAntipode u) = g u := fun u ↦ by
      dsimp [g, m]
      by_cases hu : Fin.cast (by omega) (Fin.last (2 * k - 1)) ∈ u.val <;> simp [hu, F]
    have hcard1 (u : {u : Finset (Fin (2 * k)) // u.card = k}) (h : m ∈ u.val) :
        (F u.val).card = k - 1 := by
      dsimp only [m] at h; rw [card_johnsonFilter (by omega)]; simp only [h, ↓reduceIte, u.property]
    have hcard2 (u : {u : Finset (Fin (2 * k)) // u.card = k}) (h : m ∉ u.val) :
        (F u.val)ᶜ.card = k - 1 := by
      dsimp only [m] at h
      rw [Finset.card_compl, Fintype.card_fin, card_johnsonFilter (by omega)]
      simp only [h, ↓reduceIte, u.property]; omega
    have hsame : ∀ a b : Finset (Fin (2 * k)), m ∈ a → m ∈ b → F a = F b → b = a := by
      intro a b ha hb hreq
      have hmap := congrArg (Finset.map (Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k))) hreq
      rw [map_johnsonFilter (by omega), map_johnsonFilter (by omega)] at hmap
      rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, hmap]
    have hne : g s ≠ g t := by
      intro heq
      have hfib : t = s ∨ t = johnsonAntipode s := by
        dsimp [g] at heq
        by_cases hs : m ∈ s.val <;> by_cases ht : m ∈ t.val
        · simp only [hs, ht, ↓reduceIte] at heq
          exact Or.inl (Subtype.ext (hsame s.val t.val hs ht heq))
        · simp only [hs, ht, ↓reduceIte] at heq
          rw [← johnsonFilter_compl (by omega)] at heq
          have h' := hsame s.val (johnsonAntipode t).val hs (by simp [ht]) heq
          exact Or.inr (by
            rw [← johnsonAntipode_johnsonAntipode t]
            exact congrArg johnsonAntipode (Subtype.ext h'))
        · simp only [hs, ht, ↓reduceIte] at heq
          rw [← johnsonFilter_compl (by omega)] at heq
          exact Or.inr (Subtype.ext (hsame (johnsonAntipode s).val t.val (by simp [hs]) ht heq))
        · simp only [hs, ht, ↓reduceIte] at heq
          have hmap := congrArg (Finset.map (Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k)))
            (compl_injective heq)
          rw [map_johnsonFilter (by omega), map_johnsonFilter (by omega),
            Finset.erase_eq_of_notMem hs, Finset.erase_eq_of_notMem ht] at hmap
          exact Or.inl (Subtype.ext hmap.symm)
      rcases hfib with rfl | rfl
      · exact hadj.ne rfl
      · rw [johnsonGraph_adj, johnsonAntipode_val,
          Finset.disjoint_iff_inter_eq_empty.mp disjoint_compl_right, Finset.card_empty] at hadj
        omega
    have haux : ∀ a b : {u : Finset (Fin (2 * k)) // u.card = k},
        (johnsonGraph (Fin (2 * k)) k).Adj a b → m ∈ a.val →
        (g a ∩ g b).card + 1 = k - 1 ∨ Disjoint (g a) (g b) := by
      intro a b hab ha
      have hab' : (a.val ∩ b.val).card + 1 = k := (johnsonGraph_adj _ _ _).mp hab
      by_cases hb : m ∈ b.val
      · left; simp only [g, ha, hb, ↓reduceIte, F]; dsimp only [m] at ha hb
        rw [← johnsonFilter_inter (by omega), card_johnsonFilter (by omega)]
        simp only [Finset.mem_inter, ha, hb, and_self, ↓reduceIte]; omega
      · right; simp only [g, ha, hb, ↓reduceIte]; rw [disjoint_compl_right_iff]
        have hnot : Fin.cast (by omega) (Fin.last (2 * k - 1)) ∉ a.val ∩ b.val := by
          dsimp only [m] at hb; simp [hb]
        dsimp only [m] at ha
        have hcard_inter : (F a.val ∩ F b.val).card = (F a.val).card := by
          rw [← johnsonFilter_inter (by omega), card_johnsonFilter (by omega),
            card_johnsonFilter (by omega)]
          simp only [hnot, ha, ↓reduceIte, a.property]; omega
        have heq : F a.val ∩ F b.val = F a.val :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_inter.ge
        exact heq ▸ Finset.inter_subset_right
    rw [foldedJohnsonGraph_adj]
    refine ⟨fun heq ↦ hne ?_, ?_⟩
    · rw [← hval s (hcard1 s) (hcard2 s), ← hval t (hcard1 t) (hcard2 t)]
      exact congrArg Subtype.val heq
    · rw [hval s (hcard1 s) (hcard2 s), hval t (hcard1 t) (hcard2 t)]
      by_cases hs : m ∈ s.val
      · exact haux s t hadj hs
      · rw [← hg_ant s, ← hg_ant t]
        exact haux (johnsonAntipode s) (johnsonAntipode t)
          ((johnsonGraph_adj_antipode_iff s t).mpr hadj) (by simp [hs])

/-- Explicit evaluation of `johnsonCoverMap` on underlying finite sets. -/
theorem johnsonCoverMap_apply_val (k : ℕ) (hk : 2 ≤ k)
    (s : {s : Finset (Fin (2 * k)) // s.card = k}) :
    (johnsonCoverMap k hk s).val =
      if Fin.cast (by omega) (Fin.last (2 * k - 1)) ∈ s.val then
        Finset.univ.filter fun i : Fin (2 * k - 1) ↦ Fin.castLEEmb (by omega) i ∈ s.val
      else
        (Finset.univ.filter fun i : Fin (2 * k - 1) ↦ Fin.castLEEmb (by omega) i ∈ s.val)ᶜ := by
  change (if h : _ then _ else _ : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}).val = _
  split_ifs <;> rfl

/-- `johnsonCoverMap` identifies every vertex with its antipode. -/
@[simp] theorem johnsonCoverMap_johnsonAntipode (k : ℕ) (hk : 2 ≤ k)
    (s : {s : Finset (Fin (2 * k)) // s.card = k}) :
    johnsonCoverMap k hk (johnsonAntipode s) = johnsonCoverMap k hk s := by
  apply Subtype.ext; rw [johnsonCoverMap_apply_val, johnsonCoverMap_apply_val]
  by_cases h : Fin.cast (by omega) (Fin.last (2 * k - 1)) ∈ s.val <;> simp [h]

/-- Two vertices of `johnsonGraph (Fin (2 * k)) k` have the same image under `johnsonCoverMap`
iff they are equal or antipodal. -/
theorem johnsonCoverMap_eq_iff (k : ℕ) (hk : 2 ≤ k)
    (s t : {s : Finset (Fin (2 * k)) // s.card = k}) :
    johnsonCoverMap k hk s = johnsonCoverMap k hk t ↔ t = s ∨ t = johnsonAntipode s := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have hval := congrArg Subtype.val heq
    rw [johnsonCoverMap_apply_val, johnsonCoverMap_apply_val] at hval
    let m : Fin (2 * k) := Fin.cast (by omega) (Fin.last (2 * k - 1))
    let F : Finset (Fin (2 * k)) → Finset (Fin (2 * k - 1)) :=
      fun a ↦ Finset.univ.filter fun i : Fin (2 * k - 1) ↦ Fin.castLEEmb (by omega) i ∈ a
    have hsame : ∀ a b : Finset (Fin (2 * k)), m ∈ a → m ∈ b → F a = F b → b = a := by
      intro a b ha hb hreq
      have hmap := congrArg (Finset.map (Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k))) hreq
      rw [map_johnsonFilter (by omega), map_johnsonFilter (by omega)] at hmap
      rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, hmap]
    change (if m ∈ s.val then F s.val else (F s.val)ᶜ) =
        (if m ∈ t.val then F t.val else (F t.val)ᶜ) at hval
    by_cases hs : m ∈ s.val <;> by_cases ht : m ∈ t.val
    · simp only [hs, ht, ↓reduceIte] at hval
      exact Or.inl (Subtype.ext (hsame s.val t.val hs ht hval))
    · simp only [hs, ht, ↓reduceIte] at hval
      rw [← johnsonFilter_compl (by omega)] at hval
      have h' := hsame s.val (johnsonAntipode t).val hs (by simp [ht]) hval
      exact Or.inr (by
        rw [← johnsonAntipode_johnsonAntipode t]
        exact congrArg johnsonAntipode (Subtype.ext h'))
    · simp only [hs, ht, ↓reduceIte] at hval
      rw [← johnsonFilter_compl (by omega)] at hval
      exact Or.inr (Subtype.ext (hsame (johnsonAntipode s).val t.val (by simp [hs]) ht hval))
    · simp only [hs, ht, ↓reduceIte] at hval
      have hmap := congrArg (Finset.map (Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k)))
        (compl_injective hval)
      rw [map_johnsonFilter (by omega), map_johnsonFilter (by omega),
        Finset.erase_eq_of_notMem hs, Finset.erase_eq_of_notMem ht] at hmap
      exact Or.inl (Subtype.ext hmap.symm)
  · rcases h with rfl | rfl <;> [rfl; exact (johnsonCoverMap_johnsonAntipode k hk s).symm]

/-- Canonical right inverse section of `johnsonCoverMap k hk` inserting the last element. -/
def johnsonCoverSection (k : ℕ) (hk : 2 ≤ k)
    (w : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) :
    {s : Finset (Fin (2 * k)) // s.card = k} :=
  ⟨insert (Fin.cast (by omega) (Fin.last (2 * k - 1))) (w.val.map (Fin.castLEEmb (by omega))), by
    have hnot : Fin.cast (by omega) (Fin.last (2 * k - 1)) ∉
        w.val.map (Fin.castLEEmb (by omega : 2 * k - 1 ≤ 2 * k)) := by
      rw [Finset.mem_map]; rintro ⟨i, -, hi⟩
      exact johnsonEmb_ne_last (k := k) (by omega) i hi
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, w.property]; omega⟩

@[simp] theorem johnsonCoverMap_section (k : ℕ) (hk : 2 ≤ k)
    (w : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1}) :
    johnsonCoverMap k hk (johnsonCoverSection k hk w) = w := by
  apply Subtype.ext
  rw [johnsonCoverMap_apply_val]
  have hmem : Fin.cast (by omega) (Fin.last (2 * k - 1)) ∈ (johnsonCoverSection k hk w).val :=
    Finset.mem_insert_self _ _
  split_ifs with h'
  · exact johnsonFilter_insert_last (k := k) (by omega) w.val
  · exact absurd hmem h'

/-- `johnsonCoverMap` is surjective onto `foldedJohnsonGraph k`. -/
theorem johnsonCoverMap_surjective (k : ℕ) (hk : 2 ≤ k) : Surjective (johnsonCoverMap k hk) :=
  fun w ↦ ⟨johnsonCoverSection k hk w, johnsonCoverMap_section k hk w⟩

/-- For `3 ≤ k`, `johnsonCoverMap` is a local bijection on neighborhoods: every edge
`(κ u, w)` in `foldedJohnsonGraph k` lifts uniquely to an edge `(u, v)` in `J(2k, k)`. -/
theorem johnsonCoverMap_local_bijection (k : ℕ) (hk : 3 ≤ k)
    (u : {s : Finset (Fin (2 * k)) // s.card = k})
    (w : {s : Finset (Fin (2 * k - 1)) // s.card = k - 1})
    (hadj : (foldedJohnsonGraph k).Adj (johnsonCoverMap k (by omega) u) w) :
    ∃! v, (johnsonGraph (Fin (2 * k)) k).Adj u v ∧ johnsonCoverMap k (by omega) v = w := by
  let m : Fin (2 * k) := Fin.cast (by omega) (Fin.last (2 * k - 1))
  let emb : Fin (2 * k - 1) ↪ Fin (2 * k) := Fin.castLEEmb (by omega)
  have hex : ∀ a : {s : Finset (Fin (2 * k)) // s.card = k}, m ∈ a.val →
      (foldedJohnsonGraph k).Adj (johnsonCoverMap k (by omega) a) w →
      ∃ v, (johnsonGraph (Fin (2 * k)) k).Adj a v ∧ johnsonCoverMap k (by omega) v = w := by
    intro a ha ha_adj
    rw [foldedJohnsonGraph_adj_iff_short_or_long] at ha_adj
    have hka : (johnsonCoverMap k (by omega) a).val =
        Finset.univ.filter fun i : Fin (2 * k - 1) ↦ emb i ∈ a.val := by
      rw [johnsonCoverMap_apply_val]; simp [m, emb, ha]
    rcases ha_adj with hshort | hlong
    · refine ⟨johnsonCoverSection k (by omega) w, ?_, johnsonCoverMap_section k (by omega) w⟩
      rw [johnsonGraph_adj]
      have hinter : a.val ∩ (johnsonCoverSection k (by omega) w).val =
          insert m (((Finset.univ.filter fun i : Fin (2 * k - 1) ↦
            emb i ∈ a.val) ∩ w.val).map emb) := by
        ext x
        simp only [johnsonCoverSection, m, emb, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hxa, h⟩ ↦ h.imp id (fun ⟨i, hiw, hix⟩ ↦ ⟨i, ⟨hix ▸ hxa, hiw⟩, hix⟩),
          fun h ↦ h.elim (fun h' ↦ ⟨h' ▸ ha, Or.inl h'⟩)
            (fun ⟨i, ⟨hxa, hiw⟩, hix⟩ ↦ ⟨hix ▸ hxa, Or.inr ⟨i, hiw, hix⟩⟩)⟩
      have hnot : m ∉
          ((Finset.univ.filter fun i : Fin (2 * k - 1) ↦ emb i ∈ a.val) ∩ w.val).map emb := by
        rw [Finset.mem_map]; rintro ⟨i, -, hi⟩
        exact johnsonEmb_ne_last (k := k) (by omega) i hi
      rw [hinter, Finset.card_insert_of_notMem hnot, Finset.card_map]
      rw [isShortJohnsonEdge_iff, hka] at hshort
      omega
    · refine ⟨johnsonAntipode (johnsonCoverSection k (by omega) w), ?_, by
        rw [johnsonCoverMap_johnsonAntipode, johnsonCoverMap_section]⟩
      rw [johnsonGraph_adj]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * k - 1) ↦ emb i ∈ a.val) w.val := by
        rw [← hka]; exact hlong.2
      have hsub : a.val.erase m ⊆ (johnsonAntipode (johnsonCoverSection k (by omega) w)).val := by
        intro x hx
        rw [← map_johnsonFilter (by omega) a.val, Finset.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        simp only [johnsonAntipode_val, Finset.mem_compl, johnsonCoverSection, Finset.mem_insert,
          johnsonEmb_ne_last (by omega : 1 ≤ k), false_or, Finset.mem_map,
          EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
        exact Finset.disjoint_left.mp hdisj hi
      have hnot : m ∉ (johnsonAntipode (johnsonCoverSection k (by omega) w)).val := by
        simp [johnsonCoverSection, m]
      have hinter : a.val ∩ (johnsonAntipode (johnsonCoverSection k (by omega) w)).val =
          a.val.erase m := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨hxa, hxc⟩ ↦ ⟨fun heq ↦ hnot (heq ▸ hxc), hxa⟩,
          fun ⟨hne, hxa⟩ ↦ ⟨hxa, hsub (Finset.mem_erase.mpr ⟨hne, hxa⟩)⟩⟩
      rw [hinter, Finset.card_erase_add_one ha, a.property]
  obtain ⟨v, hv_adj, hv_eq⟩ : ∃ v, (johnsonGraph (Fin (2 * k)) k).Adj u v ∧
      johnsonCoverMap k (by omega) v = w := by
    by_cases hu : m ∈ u.val
    · exact hex u hu hadj
    · obtain ⟨v', hv'_adj, hv'_eq⟩ := hex (johnsonAntipode u) (by simp [hu])
        (by rwa [johnsonCoverMap_johnsonAntipode])
      refine ⟨johnsonAntipode v', ?_, by rwa [johnsonCoverMap_johnsonAntipode]⟩
      rw [← johnsonGraph_adj_antipode_iff, johnsonAntipode_johnsonAntipode]; exact hv'_adj
  refine ⟨v, ⟨hv_adj, hv_eq⟩, fun v' ⟨hv'_adj, hv'_eq⟩ ↦ ?_⟩
  rcases (johnsonCoverMap_eq_iff k (by omega) v v').mp (hv_eq.trans hv'_eq.symm) with rfl | rfl
  · rfl
  · exfalso
    have hconn : (johnsonGraph (Fin (2 * k)) k).Connected :=
      connected_johnsonGraph (by rw [Fintype.card_fin]; omega)
    have htri := hconn.dist_triangle (u := v) (v := u) (w := johnsonAntipode v)
    rw [dist_johnsonAntipode, dist_eq_one_iff_adj.mpr hv_adj.symm,
      dist_eq_one_iff_adj.mpr hv'_adj] at htri
    omega

/-- For `3 ≤ k`, `johnsonCoverMap k` with deck involution `johnsonAntipode` is a two-fold
covering map `johnsonGraph (Fin (2 * k)) k →g foldedJohnsonGraph k`. -/
theorem isTwoFoldCover_johnsonCoverMap (k : ℕ) (hk : 3 ≤ k) :
    IsTwoFoldCover (johnsonCoverMap k (by omega)) johnsonAntipode :=
  ⟨johnsonAntipode_involutive k, johnsonAntipode_ne (by omega),
    johnsonCoverMap_surjective k (by omega), johnsonCoverMap_eq_iff k (by omega),
    johnsonCoverMap_local_bijection k hk⟩

/-- For `3 ≤ k`, an edge `(u, v)` in `johnsonGraph (Fin (2 * k)) k` projects under
`johnsonCoverMap` to a long edge iff `u` and `v` disagree on membership of the last element
`Fin.cast (by omega) (Fin.last (2 * k - 1))`. -/
theorem johnsonCoverMap_longEdge_iff (k : ℕ) (hk : 3 ≤ k)
    {u v : {s : Finset (Fin (2 * k)) // s.card = k}}
    (hadj : (johnsonGraph (Fin (2 * k)) k).Adj u v) :
    IsLongJohnsonEdge k (johnsonCoverMap k (by omega) u) (johnsonCoverMap k (by omega) v) ↔
      (Fin.cast (by omega) (Fin.last (2 * k - 1)) ∈ u.val ↔
        Fin.cast (by omega) (Fin.last (2 * k - 1)) ∉ v.val) := by
  let m : Fin (2 * k) := Fin.cast (by omega) (Fin.last (2 * k - 1))
  let F : Finset (Fin (2 * k)) → Finset (Fin (2 * k - 1)) :=
    fun a ↦ Finset.univ.filter fun i : Fin (2 * k - 1) ↦ Fin.castLEEmb (by omega) i ∈ a
  have hside : ∀ a b : {s : Finset (Fin (2 * k)) // s.card = k},
      (johnsonGraph (Fin (2 * k)) k).Adj a b → m ∈ a.val →
      (IsLongJohnsonEdge k (johnsonCoverMap k (by omega) a) (johnsonCoverMap k (by omega) b) ↔
        m ∉ b.val) := by
    intro a b hab ha
    have hne' : johnsonCoverMap k (by omega) a ≠ johnsonCoverMap k (by omega) b :=
      ((johnsonCoverMap k (by omega)).map_rel hab).ne
    have hab' : (a.val ∩ b.val).card + 1 = k := (johnsonGraph_adj _ _ _).mp hab
    by_cases hb : m ∈ b.val
    · simp only [hb, not_true_eq_false, iff_false]
      intro hlong
      have hshort : IsShortJohnsonEdge k
          (johnsonCoverMap k (by omega) a) (johnsonCoverMap k (by omega) b) := by
        rw [isShortJohnsonEdge_iff, johnsonCoverMap_apply_val, johnsonCoverMap_apply_val]
        simp only [m] at ha hb
        simp only [ha, hb, ↓reduceIte]
        rw [← johnsonFilter_inter (by omega), card_johnsonFilter (by omega)]
        simp only [Finset.mem_inter, ha, hb, and_self, ↓reduceIte]; omega
      exact not_isShortJohnsonEdge_and_isLongJohnsonEdge hk _ _ ⟨hshort, hlong⟩
    · simp only [hb, not_false_eq_true, iff_true]
      refine ⟨hne', ?_⟩
      rw [johnsonCoverMap_apply_val, johnsonCoverMap_apply_val]
      simp only [m] at ha hb
      simp only [ha, hb, ↓reduceIte]
      change Disjoint (F a.val) (F b.val)ᶜ
      rw [disjoint_compl_right_iff]
      have hnot : m ∉ a.val ∩ b.val := by simp [m, hb]
      have hcard_inter : (F a.val ∩ F b.val).card = (F a.val).card := by
        rw [← johnsonFilter_inter (by omega), card_johnsonFilter (by omega),
          card_johnsonFilter (by omega)]
        simp only [m] at hnot ha
        simp only [hnot, ha, ↓reduceIte, a.property]; omega
      have heq : F a.val ∩ F b.val = F a.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact heq ▸ Finset.inter_subset_right
  change IsLongJohnsonEdge k _ _ ↔ (m ∈ u.val ↔ m ∉ v.val)
  by_cases hu : m ∈ u.val
  · simp only [hu, true_iff]; exact hside u v hadj hu
  · rw [← johnsonCoverMap_johnsonAntipode k (by omega) u,
      ← johnsonCoverMap_johnsonAntipode k (by omega) v,
      hside (johnsonAntipode u) (johnsonAntipode v)
        ((johnsonGraph_adj_antipode_iff u v).mpr hadj) (by simp [hu])]
    simp [hu]

/-- For `2 ≤ k`, `foldedJohnsonGraph k` is connected. -/
theorem connected_foldedJohnsonGraph (k : ℕ) (hk : 2 ≤ k) : (foldedJohnsonGraph k).Connected := by
  have hconn : (johnsonGraph (Fin (2 * k)) k).Connected :=
    connected_johnsonGraph (by rw [Fintype.card_fin]; omega)
  refine @Connected.mk _ _ (fun a b ↦ ?_) ?_
  · obtain ⟨u, rfl⟩ := johnsonCoverMap_surjective k hk a
    obtain ⟨v, rfl⟩ := johnsonCoverMap_surjective k hk b
    obtain ⟨p⟩ := hconn u v
    exact ⟨p.map (johnsonCoverMap k hk)⟩
  · let ⟨u⟩ := hconn.nonempty
    exact ⟨johnsonCoverMap k hk u⟩

/-- Characterization of the antipodal relation on `johnsonGraph (Fin (2 * k)) k` via
`johnsonAntipode`. -/
theorem johnsonAntipodalRel_iff {k : ℕ}
    (s t : {s : Finset (Fin (2 * k)) // s.card = k}) :
    (johnsonGraph (Fin (2 * k)) k).antipodalRel s t ↔ t = s ∨ t = johnsonAntipode s := by
  rw [antipodalRel_johnsonGraph_of_card_eq_two_mul (Fintype.card_fin (2 * k)) s t]
  simp only [Subtype.ext_iff, johnsonAntipode_val, eq_comm]

/-- Canonical graph isomorphism identifying the antipodal quotient of `johnsonGraph (Fin (2 * k)) k`
with `foldedJohnsonGraph k` for all `3 ≤ k`. -/
def foldedGraphJohnsonIso (k : ℕ) (hk : 3 ≤ k) :
    foldedGraph (johnsonGraph (Fin (2 * k)) k) (isAntipodal_johnsonGraph_two_mul (by omega)) ≃g
      foldedJohnsonGraph k :=
  (isTwoFoldCover_johnsonCoverMap k hk).foldedGraphIso (isAntipodal_johnsonGraph_two_mul (by omega))
    johnsonAntipodalRel_iff (johnsonCoverSection k (by omega))
    (johnsonCoverMap_section k (by omega))

@[simp] theorem foldedGraphJohnsonIso_apply_mk (k : ℕ) (hk : 3 ≤ k)
    (s : {s : Finset (Fin (2 * k)) // s.card = k}) :
    foldedGraphJohnsonIso k hk ⟦s⟧ = johnsonCoverMap k (by omega) s := rfl

/-- At `k = 3`, `foldedJohnsonGraph 3` is isomorphic to the complete graph $K_{10}$ on `2`-subsets
of `Fin 5`. -/
def foldedJohnsonGraphThreeIsoTop :
    foldedJohnsonGraph 3 ≃g (⊤ : SimpleGraph {s : Finset (Fin 5) // s.card = 2}) where
  toEquiv := Equiv.refl _
  map_rel_iff' {s t} := by
    rw [Equiv.refl_apply, Equiv.refl_apply, top_adj, foldedJohnsonGraph_adj]
    refine ⟨fun hne ↦ ⟨hne, ?_⟩, fun h ↦ h.1⟩
    have hlt : (s.val ∩ t.val).card < 2 := by
      have hss : s.val ∩ t.val ⊂ s.val := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun heq ↦ hne <| Subtype.ext <|
          Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
              (by rw [s.property, t.property])⟩
      simpa [s.property] using Finset.card_lt_card hss
    by_cases h0 : (s.val ∩ t.val).card = 0
    · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0))
    · exact Or.inl (by omega)

/-- Non-completeness witness for `foldedJohnsonGraph 4`: the distinct `3`-subsets `{0, 1, 2}` and
`{0, 3, 4}` of `Fin 7` share `1` element and are neither short- nor long-adjacent. -/
theorem not_adj_foldedJohnsonGraph_four_witness :
    ∃ s t : {s : Finset (Fin 7) // s.card = 3}, s ≠ t ∧ ¬ (foldedJohnsonGraph 4).Adj s t := by
  refine ⟨⟨{0, 1, 2}, by decide⟩, ⟨{0, 3, 4}, by decide⟩, by decide, ?_⟩
  rw [foldedJohnsonGraph_adj]; decide

end FoldedJohnson

/-! ### 4. Folded Hypercube -/

section FoldedCube

/-- The antipodal bit-complement involution on `Fin n → Bool`. -/
def cubeAntipode {n : ℕ} (u : Fin n → Bool) : Fin n → Bool := fun i ↦ !u i

/-- Definitional unfolding of `SimpleGraph.cubeAntipode`. -/
theorem cubeAntipode_def {n : ℕ} (u : Fin n → Bool) : cubeAntipode u = fun i ↦ !u i := rfl

@[simp, grind =] theorem cubeAntipode_apply {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    cubeAntipode u i = !u i := rfl

/-- `SimpleGraph.cubeAntipode` is an involution. -/
theorem cubeAntipode_involutive (n : ℕ) : Function.Involutive (cubeAntipode (n := n)) :=
  fun u ↦ funext fun i ↦ Bool.not_not (u i)

@[simp] theorem cubeAntipode_cubeAntipode {n : ℕ} (u : Fin n → Bool) :
    cubeAntipode (cubeAntipode u) = u := cubeAntipode_involutive n u

/-- For `1 ≤ n`, no bitstring in `Fin n → Bool` equals its antipode. -/
theorem cubeAntipode_ne {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Bool) : cubeAntipode u ≠ u :=
  fun heq ↦ Bool.not_ne_self (u ⟨0, hn⟩) (congrFun heq ⟨0, hn⟩)

/-- Every vertex of `hypercubeGraph n` lies at distance `n` from its antipode. -/
theorem dist_cubeAntipode {n : ℕ} (u : Fin n → Bool) :
    (hypercubeGraph n).dist u (cubeAntipode u) = n := by
  rw [dist_hypercubeGraph]
  have hsum := hammingDist_add_hammingDist_not u u
  rw [hammingDist_self, zero_add, Fintype.card_fin, hammingDist_comm] at hsum
  exact hsum

/-- In `hypercubeGraph n`, `v` lies at distance `n` from `u` iff `v = cubeAntipode u`. -/
theorem dist_hypercubeGraph_eq_self_iff_eq_cubeAntipode {n : ℕ} (u v : Fin n → Bool) :
    (hypercubeGraph n).dist u v = n ↔ v = cubeAntipode u := by
  rw [dist_hypercubeGraph]
  have hsum := hammingDist_add_hammingDist_not u v
  rw [Fintype.card_fin] at hsum
  constructor
  · intro h
    have h0 : hammingDist (cubeAntipode u) v = 0 := by
      change hammingDist (fun i ↦ !u i) v = 0; omega
    exact (hammingDist_eq_zero.mp h0).symm
  · rintro rfl
    have h0 : hammingDist (fun i ↦ !u i) (cubeAntipode u) = 0 := hammingDist_self _
    omega

/-- The diameter of the $n$-dimensional hypercube graph `hypercubeGraph n` is `n`. -/
@[simp] theorem diam_hypercubeGraph (n : ℕ) : (hypercubeGraph n).diam = n := by
  refine le_antisymm ?_ ?_
  · have hed : (hypercubeGraph n).ediam ≤ (n : ENat) := by
      rw [ediam_le_iff]
      intro u v
      rw [edist_hypercubeGraph]
      exact_mod_cast (hammingDist_le_card_fintype (x := u) (y := v)).trans_eq (Fintype.card_fin n)
    have hne : (hypercubeGraph n).ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hed
    rw [← ENat.natCast_toNat hne] at hed
    exact_mod_cast hed
  · have hle := (connected_hypercubeGraph n).dist_le_diam_of_finite
      (fun _ ↦ false) (cubeAntipode (fun _ ↦ false))
    rwa [dist_cubeAntipode] at hle

/-- For `2 ≤ n`, the hypercube graph `hypercubeGraph n` is antipodal. -/
theorem isAntipodal_hypercubeGraph {n : ℕ} (hn : 2 ≤ n) : (hypercubeGraph n).IsAntipodal := by
  refine isAntipodal_of_existsUnique_dist_eq_diam (connected_hypercubeGraph n)
    (by rw [diam_hypercubeGraph]; exact hn) fun u ↦ ?_
  refine ⟨cubeAntipode u, ?_, fun v hv ↦ ?_⟩
  · dsimp only; rw [diam_hypercubeGraph, dist_cubeAntipode]
  · rw [diam_hypercubeGraph, dist_hypercubeGraph_eq_self_iff_eq_cubeAntipode] at hv
    exact hv

/-- The **folded hypercube** $\bar{Q}_n$ realized on `Fin (n - 1) → Bool`, obtained by merging
distance `1` (short edges) and distance `n - 1` (antipodal / long edges) in $Q_{n - 1}$. -/
def foldedCubeGraph (n : ℕ) : SimpleGraph (Fin (n - 1) → Bool) where
  Adj x y := hammingDist x y = 1 ∨ (x ≠ y ∧ hammingDist x y = n - 1)
  symm.symm _ _ h := h.imp (fun h1 ↦ by rwa [hammingDist_comm])
    fun ⟨hne, hd⟩ ↦ ⟨hne.symm, by rwa [hammingDist_comm]⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h1 | ⟨hne, _⟩
    · simp at h1
    · exact hne rfl⟩

/-- Definitional unfolding of `SimpleGraph.foldedCubeGraph` adjacency. -/
theorem foldedCubeGraph_def (n : ℕ) :
    (foldedCubeGraph n).Adj =
      fun x y ↦ hammingDist x y = 1 ∨ (x ≠ y ∧ hammingDist x y = n - 1) := rfl

@[simp, grind =] theorem foldedCubeGraph_adj (n : ℕ) (x y : Fin (n - 1) → Bool) :
    (foldedCubeGraph n).Adj x y ↔ hammingDist x y = 1 ∨ (x ≠ y ∧ hammingDist x y = n - 1) := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.foldedCubeGraph`. -/
instance instDecidableRelFoldedCubeGraphAdj (n : ℕ) : DecidableRel (foldedCubeGraph n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (hammingDist x y = 1 ∨ (x ≠ y ∧ hammingDist x y = n - 1)))

/-- A **short edge** in `foldedCubeGraph n`: Hamming distance `1` in $Q_{n - 1}$. -/
def IsShortCubeEdge (n : ℕ) (x y : Fin (n - 1) → Bool) : Prop := hammingDist x y = 1

/-- Definitional unfolding of `SimpleGraph.IsShortCubeEdge`. -/
theorem isShortCubeEdge_def (n : ℕ) (x y : Fin (n - 1) → Bool) :
    IsShortCubeEdge n x y ↔ hammingDist x y = 1 := Iff.rfl

@[simp, grind =] theorem isShortCubeEdge_iff (n : ℕ) (x y : Fin (n - 1) → Bool) :
    IsShortCubeEdge n x y ↔ hammingDist x y = 1 := Iff.rfl

/-- A **long edge** in `foldedCubeGraph n`: distinct vertices at Hamming distance `n - 1`. -/
def IsLongCubeEdge (n : ℕ) (x y : Fin (n - 1) → Bool) : Prop := x ≠ y ∧ hammingDist x y = n - 1

/-- Definitional unfolding of `SimpleGraph.IsLongCubeEdge`. -/
theorem isLongCubeEdge_def (n : ℕ) (x y : Fin (n - 1) → Bool) :
    IsLongCubeEdge n x y ↔ x ≠ y ∧ hammingDist x y = n - 1 := Iff.rfl

@[simp, grind =] theorem isLongCubeEdge_iff (n : ℕ) (x y : Fin (n - 1) → Bool) :
    IsLongCubeEdge n x y ↔ x ≠ y ∧ hammingDist x y = n - 1 := Iff.rfl

/-- Adjacency in `foldedCubeGraph n` decomposes as short edges or long edges. -/
theorem foldedCubeGraph_adj_iff_short_or_long (n : ℕ) (x y : Fin (n - 1) → Bool) :
    (foldedCubeGraph n).Adj x y ↔ IsShortCubeEdge n x y ∨ IsLongCubeEdge n x y := Iff.rfl

/-- For `2 ≤ n`, a pair `(x, y)` is a long edge of `foldedCubeGraph n` iff `y = cubeAntipode x`. -/
theorem isLongCubeEdge_iff_eq_not {n : ℕ} (hn : 2 ≤ n) (x y : Fin (n - 1) → Bool) :
    IsLongCubeEdge n x y ↔ y = cubeAntipode x := by
  rw [isLongCubeEdge_iff, ← dist_hypercubeGraph,
    dist_hypercubeGraph_eq_self_iff_eq_cubeAntipode]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact (cubeAntipode_ne (by omega) x).symm, h⟩⟩

/-- For `3 ≤ n`, short edges and long edges in `foldedCubeGraph n` are disjoint. -/
theorem not_isShortCubeEdge_and_isLongCubeEdge {n : ℕ} (hn : 3 ≤ n) (x y : Fin (n - 1) → Bool) :
    ¬ (IsShortCubeEdge n x y ∧ IsLongCubeEdge n x y) := by
  rintro ⟨hs, _, hl⟩; rw [isShortCubeEdge_iff] at hs; omega

/-- Canonical $2$-to-$1$ covering graph homomorphism `hypercubeGraph n →g foldedCubeGraph n`
sending `u` to `fun i ↦ xor (u 0) (u (i + 1))`. -/
def cubeCoverMap (n : ℕ) (hn : 2 ≤ n) : hypercubeGraph n →g foldedCubeGraph n where
  toFun u i := xor (u ⟨0, by omega⟩) (u ⟨i.val + 1, by omega⟩)
  map_rel' {u v} hadj := by
    rw [hypercubeGraph_adj] at hadj
    obtain ⟨j, hne, heq⟩ := hadj
    have hjlt := j.isLt
    by_cases hj : j.val = 0
    · right
      have h0 : u ⟨0, by omega⟩ ≠ v ⟨0, by omega⟩ := (Fin.ext hj : j = ⟨0, by omega⟩) ▸ hne
      have hrest : ∀ i : Fin (n - 1), u ⟨i.val + 1, by omega⟩ = v ⟨i.val + 1, by omega⟩ :=
        fun i ↦ heq ⟨i.val + 1, by omega⟩ (fun h ↦ by
          have hval : i.val + 1 = j.val := congrArg Fin.val h; omega)
      refine (isLongCubeEdge_iff_eq_not hn _ _).mpr (funext fun i ↦ ?_)
      rw [cubeAntipode_apply, ← hrest i]
      cases hu0 : u ⟨0, by omega⟩ <;> cases hv0 : v ⟨0, by omega⟩ <;>
        cases hui : u ⟨i.val + 1, by omega⟩ <;> simp_all
    · left
      have h0 : u ⟨0, by omega⟩ = v ⟨0, by omega⟩ :=
        heq ⟨0, by omega⟩ (fun h ↦ hj (congrArg Fin.val h).symm)
      rw [← hypercubeGraph_adj_iff_hammingDist_eq_one, hypercubeGraph_adj]
      refine ⟨⟨j.val - 1, by omega⟩, ?_, fun i hi ↦ ?_⟩
      · have hji : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rw [h0, hji]
        cases hv0 : v ⟨0, by omega⟩ <;> cases huj : u j <;> cases hvj : v j <;> simp_all
      · have hne_j : (⟨i.val + 1, by omega⟩ : Fin n) ≠ j := by
          intro h; apply hi; apply Fin.ext; dsimp
          have hval : i.val + 1 = j.val := congrArg Fin.val h; omega
        rw [h0, heq _ hne_j]

/-- Definitional unfolding of `SimpleGraph.cubeCoverMap`. -/
theorem cubeCoverMap_def (n : ℕ) (hn : 2 ≤ n) (u : Fin n → Bool) (i : Fin (n - 1)) :
    cubeCoverMap n hn u i = xor (u ⟨0, by omega⟩) (u ⟨i.val + 1, by omega⟩) := rfl

@[simp, grind =] theorem cubeCoverMap_apply (n : ℕ) (hn : 2 ≤ n) (u : Fin n → Bool)
    (i : Fin (n - 1)) :
    cubeCoverMap n hn u i = xor (u ⟨0, by omega⟩) (u ⟨i.val + 1, by omega⟩) := rfl

/-- `cubeCoverMap` identifies every vertex with its antipode. -/
@[simp] theorem cubeCoverMap_cubeAntipode (n : ℕ) (hn : 2 ≤ n) (u : Fin n → Bool) :
    cubeCoverMap n hn (cubeAntipode u) = cubeCoverMap n hn u := by
  funext i
  simp only [cubeCoverMap_apply, cubeAntipode_apply]
  cases u ⟨0, by omega⟩ <;> cases u ⟨i.val + 1, by omega⟩ <;> rfl

/-- Canonical right inverse section of `cubeCoverMap n hn` prepending `false` at coordinate `0`. -/
def cubeCoverSection (n : ℕ) (w : Fin (n - 1) → Bool) : Fin n → Bool :=
  fun j ↦ if h : j.val = 0 then false else w ⟨j.val - 1, by omega⟩

@[simp] theorem cubeCoverMap_section (n : ℕ) (hn : 2 ≤ n) (w : Fin (n - 1) → Bool) :
    cubeCoverMap n hn (cubeCoverSection n w) = w := by
  funext i; simp [cubeCoverMap_apply, cubeCoverSection]

/-- `cubeCoverMap` is surjective onto `foldedCubeGraph n`. -/
theorem cubeCoverMap_surjective (n : ℕ) (hn : 2 ≤ n) : Surjective (cubeCoverMap n hn) :=
  fun w ↦ ⟨cubeCoverSection n w, cubeCoverMap_section n hn w⟩

/-- Two vertices of `hypercubeGraph n` have the same image under `cubeCoverMap` iff they are equal
or antipodal. -/
theorem cubeCoverMap_eq_iff (n : ℕ) (hn : 2 ≤ n) (u v : Fin n → Bool) :
    cubeCoverMap n hn u = cubeCoverMap n hn v ↔ v = u ∨ v = cubeAntipode u := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_cases h0 : u ⟨0, by omega⟩ = v ⟨0, by omega⟩
    · left
      funext j
      by_cases hj : j.val = 0
      · exact (Fin.ext hj : j = ⟨0, by omega⟩) ▸ h0.symm
      · have hi := congrFun heq ⟨j.val - 1, by omega⟩
        have hji : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simp only [cubeCoverMap_apply, h0, hji] at hi
        cases hv0 : v ⟨0, by omega⟩ <;> cases huj : u j <;> cases hvj : v j <;> simp_all
    · right
      funext j
      rw [cubeAntipode_apply]
      by_cases hj : j.val = 0
      · rw [(Fin.ext hj : j = ⟨0, by omega⟩)]
        cases hu0 : u ⟨0, by omega⟩ <;> cases hv0 : v ⟨0, by omega⟩ <;> simp_all
      · have hi := congrFun heq ⟨j.val - 1, by omega⟩
        have hji : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simp only [cubeCoverMap_apply, hji] at hi
        cases hu0 : u ⟨0, by omega⟩ <;> cases hv0 : v ⟨0, by omega⟩ <;>
          cases huj : u j <;> cases hvj : v j <;> simp_all
  · rcases h with rfl | rfl
    · rfl
    · exact (cubeCoverMap_cubeAntipode n hn u).symm

/-- For `3 ≤ n`, `cubeCoverMap` is a local bijection on neighborhoods: every edge `(κ u, w)` in
`foldedCubeGraph n` lifts uniquely to an edge `(u, v)` in `hypercubeGraph n`. -/
theorem cubeCoverMap_local_bijection (n : ℕ) (hn : 3 ≤ n) (u : Fin n → Bool)
    (w : Fin (n - 1) → Bool) (hadj : (foldedCubeGraph n).Adj (cubeCoverMap n (by omega) u) w) :
    ∃! v, (hypercubeGraph n).Adj u v ∧ cubeCoverMap n (by omega) v = w := by
  obtain ⟨v, hv_adj, hv_eq⟩ : ∃ v, (hypercubeGraph n).Adj u v ∧
      cubeCoverMap n (by omega) v = w := by
    rw [foldedCubeGraph_adj_iff_short_or_long] at hadj
    rcases hadj with hshort | hlong
    · rw [isShortCubeEdge_iff, ← hypercubeGraph_adj_iff_hammingDist_eq_one,
        hypercubeGraph_adj_iff_exists_update_not] at hshort
      obtain ⟨i, rfl⟩ := hshort
      let j : Fin n := ⟨i.val + 1, by omega⟩
      refine ⟨Function.update u j (!u j),
        adj_hypercubeGraph_update u j (Bool.not_ne_self _), funext fun k ↦ ?_⟩
      simp only [cubeCoverMap_apply]
      have h0ne : (⟨0, by omega⟩ : Fin n) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
      rw [Function.update_of_ne h0ne]
      by_cases hki : k = i
      · subst hki; simp only [Function.update_self, j]
        cases u ⟨0, by omega⟩ <;> cases u ⟨k.val + 1, by omega⟩ <;> rfl
      · have hkj : (⟨k.val + 1, by omega⟩ : Fin n) ≠ j := by
          intro h; apply hki; apply Fin.ext; have := congrArg Fin.val h; dsimp [j] at this; omega
        simp [Function.update_of_ne hkj, Function.update_of_ne hki]
    · rw [isLongCubeEdge_iff_eq_not (by omega)] at hlong
      subst hlong
      refine ⟨Function.update u ⟨0, by omega⟩ (!u ⟨0, by omega⟩),
        adj_hypercubeGraph_update u ⟨0, by omega⟩ (Bool.not_ne_self _), funext fun k ↦ ?_⟩
      have hk0 : (⟨k.val + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [cubeCoverMap_apply, Function.update_self, Function.update_of_ne hk0,
        cubeAntipode_apply]
      cases u ⟨0, by omega⟩ <;> cases u ⟨k.val + 1, by omega⟩ <;> rfl
  refine ⟨v, ⟨hv_adj, hv_eq⟩, fun v' ⟨hv'_adj, hv'_eq⟩ ↦ ?_⟩
  rcases (cubeCoverMap_eq_iff n (by omega) v v').mp (hv_eq.trans hv'_eq.symm) with rfl | rfl
  · rfl
  · exfalso
    have htri := (connected_hypercubeGraph n).dist_triangle (u := v) (v := u) (w := cubeAntipode v)
    rw [dist_cubeAntipode, dist_eq_one_iff_adj.mpr hv_adj.symm,
      dist_eq_one_iff_adj.mpr hv'_adj] at htri
    omega

/-- For `3 ≤ n`, `cubeCoverMap n` with deck involution `cubeAntipode` is a two-fold covering map
`hypercubeGraph n →g foldedCubeGraph n`. -/
theorem isTwoFoldCover_cubeCoverMap (n : ℕ) (hn : 3 ≤ n) :
    IsTwoFoldCover (cubeCoverMap n (by omega)) cubeAntipode :=
  ⟨cubeAntipode_involutive n, cubeAntipode_ne (by omega),
    cubeCoverMap_surjective n (by omega), cubeCoverMap_eq_iff n (by omega),
    cubeCoverMap_local_bijection n hn⟩

/-- For `3 ≤ n`, an edge `(u, v)` in `hypercubeGraph n` projects under `cubeCoverMap` to a long
edge iff `u` and `v` differ at coordinate `0`. -/
theorem cubeCoverMap_longEdge_iff (n : ℕ) (hn : 3 ≤ n) {u v : Fin n → Bool}
    (hadj : (hypercubeGraph n).Adj u v) :
    IsLongCubeEdge n (cubeCoverMap n (by omega) u) (cubeCoverMap n (by omega) v) ↔
      u ⟨0, by omega⟩ ≠ v ⟨0, by omega⟩ := by
  rw [hypercubeGraph_adj] at hadj
  obtain ⟨j, hne, heq⟩ := hadj
  have hjlt := j.isLt
  by_cases hj : j.val = 0
  · have h0 : u ⟨0, by omega⟩ ≠ v ⟨0, by omega⟩ := (Fin.ext hj : j = ⟨0, by omega⟩) ▸ hne
    simp only [h0, ne_eq, not_false_eq_true, iff_true]
    rw [isLongCubeEdge_iff_eq_not (by omega)]
    funext i
    have hrest : u ⟨i.val + 1, by omega⟩ = v ⟨i.val + 1, by omega⟩ :=
      heq ⟨i.val + 1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    simp only [cubeCoverMap_apply, cubeAntipode_apply, ← hrest]
    cases hu0 : u ⟨0, by omega⟩ <;> cases hv0 : v ⟨0, by omega⟩ <;>
      cases hui : u ⟨i.val + 1, by omega⟩ <;> simp_all
  · have h0 : u ⟨0, by omega⟩ = v ⟨0, by omega⟩ :=
      heq ⟨0, by omega⟩ (fun h ↦ hj (congrArg Fin.val h).symm)
    simp only [h0, ne_eq, not_true_eq_false, iff_false]
    intro hlong
    have hshort : IsShortCubeEdge n
        (cubeCoverMap n (by omega) u) (cubeCoverMap n (by omega) v) := by
      rw [isShortCubeEdge_iff, ← hypercubeGraph_adj_iff_hammingDist_eq_one, hypercubeGraph_adj]
      refine ⟨⟨j.val - 1, by omega⟩, ?_, fun i hi ↦ ?_⟩
      · have hji : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simp only [cubeCoverMap_apply, h0, hji]
        cases hv0 : v ⟨0, by omega⟩ <;> cases huj : u j <;> cases hvj : v j <;> simp_all
      · have hne_j : (⟨i.val + 1, by omega⟩ : Fin n) ≠ j := by
          intro h; apply hi; apply Fin.ext; dsimp
          have hval : i.val + 1 = j.val := congrArg Fin.val h; omega
        simp [cubeCoverMap_apply, h0, heq _ hne_j]
    exact not_isShortCubeEdge_and_isLongCubeEdge hn _ _ ⟨hshort, hlong⟩

/-- For `2 ≤ n`, `foldedCubeGraph n` is connected. -/
theorem connected_foldedCubeGraph (n : ℕ) (hn : 2 ≤ n) : (foldedCubeGraph n).Connected := by
  refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨fun _ ↦ false⟩
  obtain ⟨u, rfl⟩ := cubeCoverMap_surjective n hn a
  obtain ⟨v, rfl⟩ := cubeCoverMap_surjective n hn b
  obtain ⟨p⟩ := connected_hypercubeGraph n u v
  exact ⟨p.map (cubeCoverMap n hn)⟩

/-- Characterization of the antipodal relation on `hypercubeGraph n` via `cubeAntipode`. -/
theorem cubeAntipodalRel_iff {n : ℕ} (u v : Fin n → Bool) :
    (hypercubeGraph n).antipodalRel u v ↔ v = u ∨ v = cubeAntipode u := by
  rw [(connected_hypercubeGraph n).antipodalRel_iff, diam_hypercubeGraph,
    dist_hypercubeGraph_eq_self_iff_eq_cubeAntipode, eq_comm]

/-- Canonical graph isomorphism identifying the antipodal quotient of `hypercubeGraph n` with
`foldedCubeGraph n` for all `3 ≤ n`. -/
def foldedGraphHypercubeIso (n : ℕ) (hn : 3 ≤ n) :
    foldedGraph (hypercubeGraph n) (isAntipodal_hypercubeGraph (by omega)) ≃g
      foldedCubeGraph n :=
  (isTwoFoldCover_cubeCoverMap n hn).foldedGraphIso (isAntipodal_hypercubeGraph (by omega))
    cubeAntipodalRel_iff (cubeCoverSection n) (cubeCoverMap_section n (by omega))

@[simp] theorem foldedGraphHypercubeIso_apply_mk (n : ℕ) (hn : 3 ≤ n) (u : Fin n → Bool) :
    foldedGraphHypercubeIso n hn ⟦u⟧ = cubeCoverMap n (by omega) u := rfl

/-- At `n = 4`, the folded $4$-cube `foldedCubeGraph 4` is isomorphic to the complete bipartite
graph $K_{4, 4}$ (partitioned by Hamming weight parity on `Fin 3 → Bool`). -/
def foldedCubeGraphFourIsoCompleteBipartite :
    foldedCubeGraph 4 ≃g completeBipartiteGraph (Fin 4) (Fin 4) where
  toFun x :=
    let idx : Fin 4 := ⟨(if x 0 then 2 else 0) + (if x 1 then 1 else 0), by split_ifs <;> omega⟩
    if xor (xor (x 0) (x 1)) (x 2) then Sum.inr idx else Sum.inl idx
  invFun
    | Sum.inl p => ![decide (2 ≤ p.val), decide (p.val % 2 = 1),
        xor (decide (2 ≤ p.val)) (decide (p.val % 2 = 1))]
    | Sum.inr p => ![decide (2 ≤ p.val), decide (p.val % 2 = 1),
        !(xor (decide (2 ≤ p.val)) (decide (p.val % 2 = 1)))]
  left_inv x := by
    funext i
    fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp [hx0, hx1, hx2]
  right_inv y := by rcases y with p | p <;> fin_cases p <;> rfl
  map_rel_iff' {x y} := by
    have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
    have hy : y = ![y 0, y 1, y 2] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx, hy, completeBipartiteGraph_adj, foldedCubeGraph_adj]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide

/-- Non-adjacency witness in `foldedCubeGraph 4`: `![false, false, false]` and
`![true, true, false]` are distinct vertices at Hamming distance `2` and are not adjacent. -/
theorem not_adj_foldedCubeGraph_four_witness :
    ∃ x y : Fin 3 → Bool, x ≠ y ∧ ¬ (foldedCubeGraph 4).Adj x y := by
  refine ⟨![false, false, false], ![true, true, false], by decide, ?_⟩
  rw [foldedCubeGraph_adj]; decide

end FoldedCube

end SimpleGraph
