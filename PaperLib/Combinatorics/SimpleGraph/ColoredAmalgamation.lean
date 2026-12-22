module

public import PaperLib.Combinatorics.SimpleGraph.ColoredGraph

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Core Amalgamation of Colored Graphs and Automorphism Restriction

Two-factor and arbitrary indexed-family amalgamations of vertex- and edge-colored simple graphs
along a shared core vertex set `K`, establishing automorphism restriction and gluing theorems for
anchored colored graphs under standard Lean axioms, together with an explicit sharpness witness
demonstrating the necessity of anchor-color separation.

## Main declarations
- `SimpleGraph.ColoredGraph.CoreCompatible`,
  `SimpleGraph.ColoredGraph.coreCompatible_of_indep`,
  `SimpleGraph.ColoredGraph.inlEmbed`, `SimpleGraph.ColoredGraph.inrEmbed`,
  `SimpleGraph.ColoredGraph.amalgamate`, `SimpleGraph.ColoredGraph.inlGraphHom`,
  `SimpleGraph.ColoredGraph.CoreCompatible.inrGraphHom`.
- `SimpleGraph.ColoredGraph.amalgamate_aut_restrict`,
  `SimpleGraph.ColoredGraph.amalgamate_aut_of_agree`.
- `SimpleGraph.ColoredGraph.SigmaFiberAdj`, `SimpleGraph.ColoredGraph.fiberEmbed`,
  `SimpleGraph.ColoredGraph.familyAmalgamate`, `SimpleGraph.ColoredGraph.fiberGraphHom`,
  `SimpleGraph.ColoredGraph.familyAmalgamate_aut_permutes_blocks`.
- `SimpleGraph.ColoredGraph.exists_amalgamate_aut_swap_without_anchor_sep`.

## References

* Christopher Hojny, Cédric Roy, *A Framework for Handling and Exploiting Symmetry in Benders
  Decomposition*, arXiv:2511.22251 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

namespace ColoredGraph

/-! ### Shared private infrastructure for core-isolated sum graphs and walk invariance -/

section SumCoreHelpers

variable {K W V₁ V₂ U₀ α β : Type*}

private lemma sum_inl_ne_inr {H : ColoredGraph (K ⊕ W) α β}
    (hDisj : ∀ (k : K) (w : W), H.vertexColor (.inl k) ≠ H.vertexColor (.inr w))
    (θ : ColoredAut H) (k : K) (w : W) : θ (.inl k) ≠ .inr w := fun h ↦
  hDisj k w ((θ.vertexColor_apply (.inl k)).symm.trans (congrArg H.vertexColor h))

private def sumCoreFun {H : ColoredGraph (K ⊕ W) α β}
    (hDisj : ∀ (k : K) (w : W), H.vertexColor (.inl k) ≠ H.vertexColor (.inr w))
    (θ : ColoredAut H) (k : K) : K :=
  match h : θ (.inl k) with | .inl k' => k' | .inr w => (sum_inl_ne_inr hDisj θ k w h).elim

private lemma sumCoreFun_spec {H : ColoredGraph (K ⊕ W) α β}
    (hDisj : ∀ (k : K) (w : W), H.vertexColor (.inl k) ≠ H.vertexColor (.inr w))
    (θ : ColoredAut H) (k : K) : θ (.inl k) = .inl (sumCoreFun hDisj θ k) := by
  unfold sumCoreFun; split
  · rename_i k' h; exact h
  · rename_i w h; exact (sum_inl_ne_inr hDisj θ k w h).elim

private def sumCorePerm {H : ColoredGraph (K ⊕ W) α β}
    (hDisj : ∀ (k : K) (w : W), H.vertexColor (.inl k) ≠ H.vertexColor (.inr w))
    (θ : ColoredAut H) : Equiv.Perm K where
  toFun := sumCoreFun hDisj θ
  invFun := sumCoreFun hDisj θ.symm
  left_inv k := Sum.inl.inj <| by
    rw [← sumCoreFun_spec hDisj θ.symm, ← sumCoreFun_spec hDisj θ, ColoredIso.symm_apply_apply]
  right_inv k := Sum.inl.inj <| by
    rw [← sumCoreFun_spec hDisj θ, ← sumCoreFun_spec hDisj θ.symm, ColoredIso.apply_symm_apply]

private lemma symm_inl_of_map_inl {H : ColoredGraph (K ⊕ W) α β}
    (θ : ColoredAut H) (π : Equiv.Perm K) (hθ : ∀ k : K, θ (.inl k) = .inl (π k)) (k : K) :
    θ.symm (.inl k) = .inl (π.symm k) := by
  have h := congrArg θ.symm (hθ (π.symm k))
  rw [ColoredIso.symm_apply_apply, Equiv.apply_symm_apply] at h
  exact h.symm

private lemma sum_inr_ne_inl_of_map_inl {H : ColoredGraph (K ⊕ W) α β}
    (θ : ColoredAut H) (π : Equiv.Perm K) (hθ : ∀ k : K, θ (.inl k) = .inl (π k))
    (w : W) (k : K) : θ (.inr w) ≠ .inl k := fun h ↦ by
  have hsymm := congrArg θ.symm h
  rw [ColoredIso.symm_apply_apply, symm_inl_of_map_inl θ π hθ k] at hsymm
  exact Sum.inr_ne_inl hsymm

private def sumRightFun {H : ColoredGraph (K ⊕ W) α β}
    (θ : ColoredAut H) (π : Equiv.Perm K) (hθ : ∀ k : K, θ (.inl k) = .inl (π k)) (w : W) : W :=
  match h : θ (.inr w) with
  | .inr w' => w'
  | .inl k => (sum_inr_ne_inl_of_map_inl θ π hθ w k h).elim

private lemma sumRightFun_spec {H : ColoredGraph (K ⊕ W) α β}
    (θ : ColoredAut H) (π : Equiv.Perm K) (hθ : ∀ k : K, θ (.inl k) = .inl (π k)) (w : W) :
    θ (.inr w) = .inr (sumRightFun θ π hθ w) := by
  unfold sumRightFun; split
  · rename_i w' h; exact h
  · rename_i k h; exact (sum_inr_ne_inl_of_map_inl θ π hθ w k h).elim

private def sumRightPerm {H : ColoredGraph (K ⊕ W) α β}
    (θ : ColoredAut H) (π : Equiv.Perm K) (hθ : ∀ k : K, θ (.inl k) = .inl (π k)) :
    Equiv.Perm W where
  toFun := sumRightFun θ π hθ
  invFun := sumRightFun θ.symm π.symm (symm_inl_of_map_inl θ π hθ)
  left_inv w := Sum.inr.inj <| by
    rw [← sumRightFun_spec θ.symm π.symm (symm_inl_of_map_inl θ π hθ),
      ← sumRightFun_spec θ π hθ, ColoredIso.symm_apply_apply]
  right_inv w := Sum.inr.inj <| by
    rw [← sumRightFun_spec θ π hθ,
      ← sumRightFun_spec θ.symm π.symm (symm_inl_of_map_inl θ π hθ), ColoredIso.apply_symm_apply]

private lemma walk_inr_stays_in {H : ColoredGraph (K ⊕ W) α β} {S : Set W}
    (hstep : ∀ ⦃w₁ w₂ : W⦄, w₁ ∈ S → H.graph.Adj (.inr w₁) (.inr w₂) → w₂ ∈ S)
    {x y : K ⊕ W} (q : H.graph.Walk x y) (hq : ∀ z ∈ q.support, ∀ k : K, z ≠ .inl k)
    (hx : ∃ w₀ ∈ S, x = .inr w₀) : ∃ w₁ ∈ S, y = .inr w₁ := by
  induction q with
  | nil => exact hx
  | @cons u v y hadj q' ih =>
    obtain ⟨w₀, hw₀, rfl⟩ := hx
    rcases v with k | w'
    · exact (hq (.inl k) (List.mem_cons_of_mem _ q'.start_mem_support) k rfl).elim
    · exact ih (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) ⟨w', hstep hw₀ hadj, rfl⟩

private lemma anchored_hom_maps_into {G₀ : ColoredGraph (K ⊕ U₀) α β}
    {H : ColoredGraph (K ⊕ W) α β} {a₀ : U₀}
    (hAnc : G₀.IsAnchoredAt (Set.range Sum.inl) (.inr a₀))
    (emb : U₀ → W) (f : G₀.graph →g H.graph) (hf : ∀ u, f (.inr u) = .inr (emb u))
    {S : Set W} (hstep : ∀ ⦃w₁ w₂ : W⦄, w₁ ∈ S → H.graph.Adj (.inr w₁) (.inr w₂) → w₂ ∈ S)
    (θ : ColoredAut H) (η : W → W) (hη : ∀ w, θ (.inr w) = .inr (η w))
    (ha₀ : η (emb a₀) ∈ S) (u : U₀) : η (emb u) ∈ S := by
  obtain ⟨p, hp⟩ := hAnc.exists_walk_avoiding_core (v := .inr u) (by simp)
  let q := (p.map f).map θ.toGraphIso.toHom
  have hq : ∀ z ∈ q.support, ∀ k : K, z ≠ .inl k := by
    intro z hz k hzk
    simp only [q, Walk.support_map, List.mem_map] at hz
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hz
    rcases x with kx | vx
    · exact hp (.inl kx) hx ⟨kx, rfl⟩
    · change θ (f (.inr vx)) = .inl k at hzk
      rw [hf vx, hη (emb vx)] at hzk
      exact Sum.inr_ne_inl hzk
  have hstart : θ (f (.inr a₀)) = .inr (η (emb a₀)) := by rw [hf a₀, hη (emb a₀)]
  obtain ⟨w₁, hw₁, heq⟩ := walk_inr_stays_in hstep q hq ⟨η (emb a₀), ha₀, hstart⟩
  change θ (f (.inr u)) = .inr w₁ at heq
  rw [hf u, hη (emb u)] at heq
  exact (Sum.inr.inj heq).symm ▸ hw₁

private def restrictIsoOfIntertwine {G₁ : ColoredGraph V₁ α β} {G₂ : ColoredGraph V₂ α β}
    {H : ColoredGraph W α β} (φ : ColoredAut H) (f₁ : V₁ → W) (f₂ : V₂ → W) (e : V₁ ≃ V₂)
    (hadj₁ : ∀ x y, H.graph.Adj (f₁ x) (f₁ y) ↔ G₁.graph.Adj x y)
    (hadj₂ : ∀ x y, H.graph.Adj (f₂ x) (f₂ y) ↔ G₂.graph.Adj x y)
    (hv₁ : ∀ x, H.vertexColor (f₁ x) = G₁.vertexColor x)
    (hv₂ : ∀ x, H.vertexColor (f₂ x) = G₂.vertexColor x)
    (he₁ : ∀ {x y} (h : H.graph.Adj (f₁ x) (f₁ y)), H.edgeColor h = G₁.edgeColor ((hadj₁ x y).mp h))
    (he₂ : ∀ {x y} (h : H.graph.Adj (f₂ x) (f₂ y)), H.edgeColor h = G₂.edgeColor ((hadj₂ x y).mp h))
    (hint : ∀ x, f₂ (e x) = φ (f₁ x)) : ColoredIso G₁ G₂ where
  toEquiv := e
  map_adj_iff {x y} := by rw [← hadj₂, hint, hint, φ.adj_apply_iff, hadj₁]
  map_vertexColor x := by rw [← hv₂, hint, φ.vertexColor_apply, hv₁]
  map_edgeColor {x y} h := by
    have hadj : H.graph.Adj (f₂ (e x)) (f₂ (e y)) := by
      rw [hint, hint, φ.adj_apply_iff, hadj₁]; exact h
    have hadj' : H.graph.Adj (φ (f₁ x)) (φ (f₁ y)) := φ.adj_apply_iff.mpr ((hadj₁ x y).mpr h)
    exact (he₂ hadj).symm.trans ((H.edgeColor_congr (hint x) (hint y) hadj hadj').trans
      (by rw [ColoredIso.edgeColor_apply, he₁]))

end SumCoreHelpers

/-! ### Amalgamation along a shared core `K` -/

section Amalgamate

variable {K U₁ U₂ α β : Type*}

/-- Compatibility of two colored graphs `G₁ : ColoredGraph (K ⊕ U₁) α β` and
`G₂ : ColoredGraph (K ⊕ U₂) α β` along their shared core `K`: vertex colors, adjacencies,
and edge colors agree on `.inl k`. -/
def CoreCompatible (G₁ : ColoredGraph (K ⊕ U₁) α β) (G₂ : ColoredGraph (K ⊕ U₂) α β) : Prop :=
  (∀ k : K, G₁.vertexColor (.inl k) = G₂.vertexColor (.inl k)) ∧
    (∀ k₁ k₂ : K, G₁.graph.Adj (.inl k₁) (.inl k₂) ↔ G₂.graph.Adj (.inl k₁) (.inl k₂)) ∧
    (∀ (k₁ k₂ : K) (h₁ : G₁.graph.Adj (.inl k₁) (.inl k₂))
      (h₂ : G₂.graph.Adj (.inl k₁) (.inl k₂)), G₁.edgeColor h₁ = G₂.edgeColor h₂)

theorem coreCompatible_def (G₁ : ColoredGraph (K ⊕ U₁) α β) (G₂ : ColoredGraph (K ⊕ U₂) α β) :
    G₁.CoreCompatible G₂ =
      ((∀ k : K, G₁.vertexColor (.inl k) = G₂.vertexColor (.inl k)) ∧
        (∀ k₁ k₂ : K, G₁.graph.Adj (.inl k₁) (.inl k₂) ↔ G₂.graph.Adj (.inl k₁) (.inl k₂)) ∧
        (∀ (k₁ k₂ : K) (h₁ : G₁.graph.Adj (.inl k₁) (.inl k₂))
          (h₂ : G₂.graph.Adj (.inl k₁) (.inl k₂)), G₁.edgeColor h₁ = G₂.edgeColor h₂)) := rfl

@[simp, grind =] theorem coreCompatible_iff {G₁ : ColoredGraph (K ⊕ U₁) α β}
    {G₂ : ColoredGraph (K ⊕ U₂) α β} :
    G₁.CoreCompatible G₂ ↔
      (∀ k : K, G₁.vertexColor (.inl k) = G₂.vertexColor (.inl k)) ∧
        (∀ k₁ k₂ : K, G₁.graph.Adj (.inl k₁) (.inl k₂) ↔ G₂.graph.Adj (.inl k₁) (.inl k₂)) ∧
        (∀ (k₁ k₂ : K) (h₁ : G₁.graph.Adj (.inl k₁) (.inl k₂))
          (h₂ : G₂.graph.Adj (.inl k₁) (.inl k₂)), G₁.edgeColor h₁ = G₂.edgeColor h₂) := Iff.rfl

/-- Two colored graphs whose shared core `K` has no internal edges and carries identical vertex
colors are automatically core-compatible. -/
theorem coreCompatible_of_indep {G₁ : ColoredGraph (K ⊕ U₁) α β} {G₂ : ColoredGraph (K ⊕ U₂) α β}
    (hv : ∀ k : K, G₁.vertexColor (.inl k) = G₂.vertexColor (.inl k))
    (h₁ : ∀ k₁ k₂ : K, ¬ G₁.graph.Adj (.inl k₁) (.inl k₂))
    (h₂ : ∀ k₁ k₂ : K, ¬ G₂.graph.Adj (.inl k₁) (.inl k₂)) : G₁.CoreCompatible G₂ :=
  ⟨hv, fun k₁ k₂ ↦ ⟨fun h ↦ (h₁ k₁ k₂ h).elim, fun h ↦ (h₂ k₁ k₂ h).elim⟩,
    fun k₁ k₂ ha _ ↦ (h₁ k₁ k₂ ha).elim⟩

/-- Embedding of the left factor `K ⊕ U₁` into the amalgamated vertex type `K ⊕ (U₁ ⊕ U₂)`. -/
def inlEmbed : K ⊕ U₁ → K ⊕ (U₁ ⊕ U₂)
  | .inl k => .inl k
  | .inr u₁ => .inr (.inl u₁)

theorem inlEmbed_def (x : K ⊕ U₁) : (inlEmbed x : K ⊕ (U₁ ⊕ U₂)) =
    match x with | .inl k => .inl k | .inr u₁ => .inr (.inl u₁) := rfl

@[simp, grind =] theorem inlEmbed_inl (k : K) :
    (inlEmbed (.inl k) : K ⊕ (U₁ ⊕ U₂)) = .inl k := rfl

@[simp, grind =] theorem inlEmbed_inr (u₁ : U₁) :
    (inlEmbed (.inr u₁) : K ⊕ (U₁ ⊕ U₂)) = .inr (.inl u₁) := rfl

/-- Embedding of the right factor `K ⊕ U₂` into the amalgamated vertex type `K ⊕ (U₁ ⊕ U₂)`. -/
def inrEmbed : K ⊕ U₂ → K ⊕ (U₁ ⊕ U₂)
  | .inl k => .inl k
  | .inr u₂ => .inr (.inr u₂)

theorem inrEmbed_def (y : K ⊕ U₂) : (inrEmbed y : K ⊕ (U₁ ⊕ U₂)) =
    match y with | .inl k => .inl k | .inr u₂ => .inr (.inr u₂) := rfl

@[simp, grind =] theorem inrEmbed_inl (k : K) :
    (inrEmbed (.inl k) : K ⊕ (U₁ ⊕ U₂)) = .inl k := rfl

@[simp, grind =] theorem inrEmbed_inr (u₂ : U₂) :
    (inrEmbed (.inr u₂) : K ⊕ (U₁ ⊕ U₂)) = .inr (.inr u₂) := rfl

/-- Amalgamation of `G₁` and `G₂` along the shared core `K`, identifying `.inl k` across both
factors and placing zero edges between `U₁` and `U₂`. -/
def amalgamate (G₁ : ColoredGraph (K ⊕ U₁) α β) (G₂ : ColoredGraph (K ⊕ U₂) α β) :
    ColoredGraph (K ⊕ (U₁ ⊕ U₂)) α β where
  graph :=
    { Adj := fun x y ↦
        match x, y with
        | .inl k₁, .inl k₂ => G₁.graph.Adj (.inl k₁) (.inl k₂)
        | .inl k, .inr (.inl u₁) => G₁.graph.Adj (.inl k) (.inr u₁)
        | .inr (.inl u₁), .inl k => G₁.graph.Adj (.inr u₁) (.inl k)
        | .inr (.inl u₁), .inr (.inl u₁') => G₁.graph.Adj (.inr u₁) (.inr u₁')
        | .inl k, .inr (.inr u₂) => G₂.graph.Adj (.inl k) (.inr u₂)
        | .inr (.inr u₂), .inl k => G₂.graph.Adj (.inr u₂) (.inl k)
        | .inr (.inr u₂), .inr (.inr u₂') => G₂.graph.Adj (.inr u₂) (.inr u₂')
        | .inr (.inl _), .inr (.inr _) => False
        | .inr (.inr _), .inr (.inl _) => False
      symm.symm x y h := by
        rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> first | exact h.symm | exact h
      loopless.irrefl x h := by
        rcases x with k | (u₁ | u₂)
        · exact G₁.graph.loopless.irrefl (.inl k) h
        · exact G₁.graph.loopless.irrefl (.inr u₁) h
        · exact G₂.graph.loopless.irrefl (.inr u₂) h }
  vertexColor
    | .inl k => G₁.vertexColor (.inl k)
    | .inr (.inl u₁) => G₁.vertexColor (.inr u₁)
    | .inr (.inr u₂) => G₂.vertexColor (.inr u₂)
  edgeColor := fun ⦃x y⦄ ↦
    match x, y with
    | .inl _, .inl _ => fun h ↦ G₁.edgeColor h
    | .inl _, .inr (.inl _) => fun h ↦ G₁.edgeColor h
    | .inr (.inl _), .inl _ => fun h ↦ G₁.edgeColor h
    | .inr (.inl _), .inr (.inl _) => fun h ↦ G₁.edgeColor h
    | .inl _, .inr (.inr _) => fun h ↦ G₂.edgeColor h
    | .inr (.inr _), .inl _ => fun h ↦ G₂.edgeColor h
    | .inr (.inr _), .inr (.inr _) => fun h ↦ G₂.edgeColor h
    | .inr (.inl _), .inr (.inr _) => False.elim
    | .inr (.inr _), .inr (.inl _) => False.elim
  edgeColor_symm := fun ⦃x y⦄ h ↦ by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
      first | exact G₁.edgeColor_symm h | exact G₂.edgeColor_symm h | exact h.elim

section AmalgamateSimp

variable {G₁ : ColoredGraph (K ⊕ U₁) α β} {G₂ : ColoredGraph (K ⊕ U₂) α β}

@[simp, grind =] theorem amalgamate_adj_inl_inl (k₁ k₂ : K) :
    (G₁.amalgamate G₂).graph.Adj (.inl k₁) (.inl k₂) ↔ G₁.graph.Adj (.inl k₁) (.inl k₂) := Iff.rfl

@[simp, grind =] theorem amalgamate_adj_inl_inr_inl (k : K) (u₁ : U₁) :
    (G₁.amalgamate G₂).graph.Adj (.inl k) (.inr (.inl u₁)) ↔ G₁.graph.Adj (.inl k) (.inr u₁) :=
  Iff.rfl

@[simp, grind =] theorem amalgamate_adj_inr_inl_inl (u₁ : U₁) (k : K) :
    (G₁.amalgamate G₂).graph.Adj (.inr (.inl u₁)) (.inl k) ↔ G₁.graph.Adj (.inr u₁) (.inl k) :=
  Iff.rfl

@[simp, grind =] theorem amalgamate_adj_inr_inl_inr_inl (u₁ v₁ : U₁) :
    (G₁.amalgamate G₂).graph.Adj (.inr (.inl u₁)) (.inr (.inl v₁)) ↔
      G₁.graph.Adj (.inr u₁) (.inr v₁) := Iff.rfl

@[simp, grind =] theorem amalgamate_adj_inl_inr_inr (k : K) (u₂ : U₂) :
    (G₁.amalgamate G₂).graph.Adj (.inl k) (.inr (.inr u₂)) ↔ G₂.graph.Adj (.inl k) (.inr u₂) :=
  Iff.rfl

@[simp, grind =] theorem amalgamate_adj_inr_inr_inl (u₂ : U₂) (k : K) :
    (G₁.amalgamate G₂).graph.Adj (.inr (.inr u₂)) (.inl k) ↔ G₂.graph.Adj (.inr u₂) (.inl k) :=
  Iff.rfl

@[simp, grind =] theorem amalgamate_adj_inr_inr_inr_inr (u₂ v₂ : U₂) :
    (G₁.amalgamate G₂).graph.Adj (.inr (.inr u₂)) (.inr (.inr v₂)) ↔
      G₂.graph.Adj (.inr u₂) (.inr v₂) := Iff.rfl

@[simp] theorem amalgamate_not_adj_inr_inl_inr_inr (u₁ : U₁) (u₂ : U₂) :
    ¬ (G₁.amalgamate G₂).graph.Adj (.inr (.inl u₁)) (.inr (.inr u₂)) := id

@[simp] theorem amalgamate_not_adj_inr_inr_inr_inl (u₂ : U₂) (u₁ : U₁) :
    ¬ (G₁.amalgamate G₂).graph.Adj (.inr (.inr u₂)) (.inr (.inl u₁)) := id

@[simp, grind =] theorem amalgamate_vertexColor_inl (k : K) :
    (G₁.amalgamate G₂).vertexColor (.inl k) = G₁.vertexColor (.inl k) := rfl

@[simp, grind =] theorem amalgamate_vertexColor_inr_inl (u₁ : U₁) :
    (G₁.amalgamate G₂).vertexColor (.inr (.inl u₁)) = G₁.vertexColor (.inr u₁) := rfl

@[simp, grind =] theorem amalgamate_vertexColor_inr_inr (u₂ : U₂) :
    (G₁.amalgamate G₂).vertexColor (.inr (.inr u₂)) = G₂.vertexColor (.inr u₂) := rfl

@[simp, grind =] theorem amalgamate_adj_inlEmbed {x y : K ⊕ U₁} :
    (G₁.amalgamate G₂).graph.Adj (inlEmbed x) (inlEmbed y) ↔ G₁.graph.Adj x y := by
  cases x <;> cases y <;> rfl

@[simp, grind =] theorem amalgamate_vertexColor_inlEmbed (x : K ⊕ U₁) :
    (G₁.amalgamate G₂).vertexColor (inlEmbed x) = G₁.vertexColor x := by cases x <;> rfl

@[simp, grind =] theorem amalgamate_edgeColor_inlEmbed {x y : K ⊕ U₁}
    (h : (G₁.amalgamate G₂).graph.Adj (inlEmbed x) (inlEmbed y)) :
    (G₁.amalgamate G₂).edgeColor h = G₁.edgeColor (amalgamate_adj_inlEmbed.mp h) := by
  cases x <;> cases y <;> rfl

/-- Under `CoreCompatible`, `inrEmbed` preserves and reflects adjacency in `G₁.amalgamate G₂`. -/
@[grind =] theorem amalgamate_adj_inrEmbed (hCompat : G₁.CoreCompatible G₂) {x y : K ⊕ U₂} :
    (G₁.amalgamate G₂).graph.Adj (inrEmbed x) (inrEmbed y) ↔ G₂.graph.Adj x y := by
  rcases x with k₁ | _ <;> rcases y with k₂ | _
  · exact hCompat.2.1 k₁ k₂
  all_goals rfl

/-- Under `CoreCompatible`, `inrEmbed` preserves vertex colors in `G₁.amalgamate G₂`. -/
@[grind =] theorem amalgamate_vertexColor_inrEmbed (hCompat : G₁.CoreCompatible G₂)
    (x : K ⊕ U₂) : (G₁.amalgamate G₂).vertexColor (inrEmbed x) = G₂.vertexColor x := by
  rcases x with k | _; exacts [hCompat.1 k, rfl]

/-- Under `CoreCompatible`, `inrEmbed` preserves edge colors in `G₁.amalgamate G₂`. -/
@[grind =] theorem amalgamate_edgeColor_inrEmbed (hCompat : G₁.CoreCompatible G₂)
    {x y : K ⊕ U₂} (h : (G₁.amalgamate G₂).graph.Adj (inrEmbed x) (inrEmbed y)) :
    (G₁.amalgamate G₂).edgeColor h = G₂.edgeColor ((amalgamate_adj_inrEmbed hCompat).mp h) := by
  rcases x with k₁ | _ <;> rcases y with k₂ | _
  · exact hCompat.2.2 k₁ k₂ h _
  all_goals rfl

/-- Graph homomorphism embedding `G₁.graph` into `(G₁.amalgamate G₂).graph` via `inlEmbed`. -/
def inlGraphHom (G₁ : ColoredGraph (K ⊕ U₁) α β) (G₂ : ColoredGraph (K ⊕ U₂) α β) :
    G₁.graph →g (G₁.amalgamate G₂).graph where
  toFun := inlEmbed
  map_rel' h := amalgamate_adj_inlEmbed.mpr h

/-- Graph homomorphism embedding `G₂.graph` into `(G₁.amalgamate G₂).graph` via `inrEmbed`
under `CoreCompatible`. -/
def CoreCompatible.inrGraphHom (hCompat : G₁.CoreCompatible G₂) :
    G₂.graph →g (G₁.amalgamate G₂).graph where
  toFun := inrEmbed
  map_rel' h := (amalgamate_adj_inrEmbed hCompat).mpr h

end AmalgamateSimp

section AmalgamateAut

variable {G₁ : ColoredGraph (K ⊕ U₁) α β} {G₂ : ColoredGraph (K ⊕ U₂) α β}

private def extractSumLeftFun {A B : Type*} {ρ : A ⊕ B → A ⊕ B}
    (hl : ∀ a b, ρ (.inl a) ≠ .inr b) (a : A) : A :=
  match h : ρ (.inl a) with | .inl a' => a' | .inr b => (hl a b h).elim

private lemma extractSumLeftFun_spec {A B : Type*} {ρ : A ⊕ B → A ⊕ B}
    (hl : ∀ a b, ρ (.inl a) ≠ .inr b) (a : A) : ρ (.inl a) = .inl (extractSumLeftFun hl a) := by
  unfold extractSumLeftFun; split
  · rename_i a' h; exact h
  · rename_i b h; exact (hl a b h).elim

private def extractSumLeftPerm {A B : Type*} {ρ : Equiv.Perm (A ⊕ B)}
    (hl : ∀ a b, ρ (.inl a) ≠ .inr b) (hl' : ∀ a b, ρ.symm (.inl a) ≠ .inr b) : Equiv.Perm A where
  toFun := extractSumLeftFun hl
  invFun := extractSumLeftFun hl'
  left_inv a := Sum.inl.inj <| by
    rw [← extractSumLeftFun_spec hl', ← extractSumLeftFun_spec hl, Equiv.symm_apply_apply]
  right_inv a := Sum.inl.inj <| by
    rw [← extractSumLeftFun_spec hl, ← extractSumLeftFun_spec hl', Equiv.apply_symm_apply]

/-- Every automorphism of the amalgamation `G₁.amalgamate G₂` of two core-compatible anchored
colored graphs with core-color isolation and anchor-color separation restricts to automorphisms
`φ₁ : ColoredAut G₁` and `φ₂ : ColoredAut G₂` inducing the same permutation `π` of `K`. -/
theorem amalgamate_aut_restrict {a₁ : U₁} {a₂ : U₂}
    (hCompat : G₁.CoreCompatible G₂)
    (hAnc₁ : G₁.IsAnchoredAt (Set.range Sum.inl) (.inr a₁))
    (hAnc₂ : G₂.IsAnchoredAt (Set.range Sum.inl) (.inr a₂))
    (hCol₁ : ∀ (k : K) (u₁ : U₁), G₁.vertexColor (.inl k) ≠ G₁.vertexColor (.inr u₁))
    (hCol₂ : ∀ (k : K) (u₂ : U₂), G₂.vertexColor (.inl k) ≠ G₂.vertexColor (.inr u₂))
    (hSep₁ : ∀ u₂ : U₂, G₁.vertexColor (.inr a₁) ≠ G₂.vertexColor (.inr u₂))
    (hSep₂ : ∀ u₁ : U₁, G₂.vertexColor (.inr a₂) ≠ G₁.vertexColor (.inr u₁))
    (φ : ColoredAut (G₁.amalgamate G₂)) :
    ∃ (π : Equiv.Perm K) (φ₁ : ColoredAut G₁) (φ₂ : ColoredAut G₂),
      (∀ k : K, φ (.inl k) = .inl (π k)) ∧
      (∀ k : K, φ₁ (.inl k) = .inl (π k)) ∧
      (∀ k : K, φ₂ (.inl k) = .inl (π k)) ∧
      (∀ u₁ : U₁, ∃ u₁' : U₁,
        φ (.inr (.inl u₁)) = .inr (.inl u₁') ∧ φ₁ (.inr u₁) = .inr u₁') ∧
      (∀ u₂ : U₂, ∃ u₂' : U₂,
        φ (.inr (.inr u₂)) = .inr (.inr u₂') ∧ φ₂ (.inr u₂) = .inr u₂') := by
  have hDisj (k : K) (w : U₁ ⊕ U₂) :
      (G₁.amalgamate G₂).vertexColor (.inl k) ≠ (G₁.amalgamate G₂).vertexColor (.inr w) := by
    rcases w with u₁ | u₂; exacts [hCol₁ k u₁, fun h ↦ hCol₂ k u₂ ((hCompat.1 k).symm.trans h)]
  let π := sumCorePerm hDisj φ
  have hπ : ∀ k, φ (.inl k) = .inl (π k) := sumCoreFun_spec hDisj φ
  let ρ := sumRightPerm φ π hπ
  have hρ (w : U₁ ⊕ U₂) : φ (.inr w) = .inr (ρ w) := sumRightFun_spec φ π hπ w
  have hρ' (w : U₁ ⊕ U₂) : φ.symm (.inr w) = .inr (ρ.symm w) :=
    sumRightFun_spec φ.symm π.symm (symm_inl_of_map_inl φ π hπ) w
  have hL (θ : ColoredAut (G₁.amalgamate G₂)) (η : U₁ ⊕ U₂ → U₁ ⊕ U₂)
      (hη : ∀ w, θ (.inr w) = .inr (η w)) (u₁ : U₁) (u₂ : U₂) : η (.inl u₁) ≠ .inr u₂ := by
    have ha : η (.inl a₁) ∈ Set.range (@Sum.inl U₁ U₂) := by
      rcases h : η (.inl a₁) with x₁ | x₂
      · exact ⟨x₁, rfl⟩
      · have hv := θ.vertexColor_apply (.inr (.inl a₁))
        rw [hη (.inl a₁), h] at hv
        exact (hSep₁ x₂ hv.symm).elim
    obtain ⟨v₁, hv₁⟩ := anchored_hom_maps_into hAnc₁ Sum.inl (inlGraphHom G₁ G₂) (fun _ ↦ rfl)
      (by rintro _ (_ | x₂) ⟨x₁, rfl⟩ hadj; exacts [⟨_, rfl⟩, hadj.elim]) θ η hη ha u₁
    exact fun h ↦ Sum.inl_ne_inr (hv₁.trans h)
  have hR (θ : ColoredAut (G₁.amalgamate G₂)) (η : U₁ ⊕ U₂ → U₁ ⊕ U₂)
      (hη : ∀ w, θ (.inr w) = .inr (η w)) (u₂ : U₂) (u₁ : U₁) : η (.inr u₂) ≠ .inl u₁ := by
    have ha : η (.inr a₂) ∈ Set.range (@Sum.inr U₁ U₂) := by
      rcases h : η (.inr a₂) with x₁ | x₂
      · have hv := θ.vertexColor_apply (.inr (.inr a₂))
        rw [hη (.inr a₂), h] at hv
        exact (hSep₂ x₁ hv.symm).elim
      · exact ⟨x₂, rfl⟩
    obtain ⟨v₂, hv₂⟩ := anchored_hom_maps_into hAnc₂ Sum.inr hCompat.inrGraphHom (fun _ ↦ rfl)
      (by rintro _ (x₁ | _) ⟨x₂, rfl⟩ hadj; exacts [hadj.elim, ⟨_, rfl⟩]) θ η hη ha u₂
    exact fun h ↦ Sum.inl_ne_inr (h.symm.trans hv₂.symm)
  let c := Equiv.sumComm U₁ U₂
  let ρSwap : Equiv.Perm (U₂ ⊕ U₁) := c.symm.trans (ρ.trans c)
  have hSwap (u₂ : U₂) (u₁ : U₁) : ρSwap (.inl u₂) ≠ .inr u₁ := by
    simp only [ρSwap, c, Equiv.trans_apply, Equiv.sumComm_symm, Equiv.sumComm_apply]
    rcases h : ρ (.inr u₂) with x₁ | x₂
    · exact (hR φ ρ hρ u₂ x₁ h).elim
    · simp [h]
  have hSwap' (u₂ : U₂) (u₁ : U₁) : ρSwap.symm (.inl u₂) ≠ .inr u₁ := by
    simp only [ρSwap, c, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumComm_apply]
    rcases h : ρ.symm (.inr u₂) with x₁ | x₂
    · exact (hR φ.symm ρ.symm hρ' u₂ x₁ h).elim
    · simp [h]
  let e₁ := extractSumLeftPerm (hL φ ρ hρ) (hL φ.symm ρ.symm hρ')
  let e₂ := extractSumLeftPerm hSwap hSwap'
  have hu₁ (u₁ : U₁) : φ (.inr (.inl u₁)) = .inr (.inl (e₁ u₁)) :=
    (hρ (.inl u₁)).trans (congrArg Sum.inr (extractSumLeftFun_spec (hL φ ρ hρ) u₁))
  have hu₂ (u₂ : U₂) : φ (.inr (.inr u₂)) = .inr (.inr (e₂ u₂)) := by
    have hs := congrArg c.symm (extractSumLeftFun_spec hSwap u₂)
    simp only [ρSwap, c, Equiv.trans_apply, Equiv.sumComm_symm, Equiv.sumComm_apply,
      Sum.swap_swap, Sum.swap_inl] at hs
    exact (hρ (.inr u₂)).trans (congrArg Sum.inr hs)
  let φ₁ : ColoredAut G₁ := restrictIsoOfIntertwine φ inlEmbed inlEmbed (π.sumCongr e₁)
    (fun _ _ ↦ amalgamate_adj_inlEmbed) (fun _ _ ↦ amalgamate_adj_inlEmbed)
    amalgamate_vertexColor_inlEmbed amalgamate_vertexColor_inlEmbed
    amalgamate_edgeColor_inlEmbed amalgamate_edgeColor_inlEmbed
    (by rintro (k | u₁); exacts [(hπ k).symm, (hu₁ u₁).symm])
  let φ₂ : ColoredAut G₂ := restrictIsoOfIntertwine φ inrEmbed inrEmbed (π.sumCongr e₂)
    (fun _ _ ↦ amalgamate_adj_inrEmbed hCompat) (fun _ _ ↦ amalgamate_adj_inrEmbed hCompat)
    (amalgamate_vertexColor_inrEmbed hCompat) (amalgamate_vertexColor_inrEmbed hCompat)
    (amalgamate_edgeColor_inrEmbed hCompat) (amalgamate_edgeColor_inrEmbed hCompat)
    (by rintro (k | u₂); exacts [(hπ k).symm, (hu₂ u₂).symm])
  exact ⟨π, φ₁, φ₂, hπ, fun _ ↦ rfl, fun _ ↦ rfl,
    fun u₁ ↦ ⟨e₁ u₁, hu₁ u₁, rfl⟩, fun u₂ ↦ ⟨e₂ u₂, hu₂ u₂, rfl⟩⟩

/-- Converse gluing theorem: any pair of factor automorphisms `φ₁ : ColoredAut G₁` and
`φ₂ : ColoredAut G₂` agreeing via `π` on the shared core `K` extends to an automorphism
`φ : ColoredAut (G₁.amalgamate G₂)` inducing `π` on `K`. -/
theorem amalgamate_aut_of_agree (hCompat : G₁.CoreCompatible G₂)
    (φ₁ : ColoredAut G₁) (φ₂ : ColoredAut G₂) (π : Equiv.Perm K)
    (hφ₁ : ∀ k : K, φ₁ (.inl k) = .inl (π k))
    (hφ₂ : ∀ k : K, φ₂ (.inl k) = .inl (π k)) :
    ∃ φ : ColoredAut (G₁.amalgamate G₂), ∀ k : K, φ (.inl k) = .inl (π k) := by
  let e := π.sumCongr ((sumRightPerm φ₁ π hφ₁).sumCongr (sumRightPerm φ₂ π hφ₂))
  have hinl : ∀ x : K ⊕ U₁, e (inlEmbed x) = inlEmbed (φ₁ x) := by
    rintro (k | u₁)
    · simp [e, hφ₁ k]
    · change .inr (.inl (sumRightFun φ₁ π hφ₁ u₁)) = inlEmbed (φ₁ (.inr u₁))
      rw [sumRightFun_spec φ₁ π hφ₁ u₁, inlEmbed_inr]
  have hinr : ∀ y : K ⊕ U₂, e (inrEmbed y) = inrEmbed (φ₂ y) := by
    rintro (k | u₂)
    · simp [e, hφ₂ k]
    · change .inr (.inr (sumRightFun φ₂ π hφ₂ u₂)) = inrEmbed (φ₂ (.inr u₂))
      rw [sumRightFun_spec φ₂ π hφ₂ u₂, inrEmbed_inr]
  refine ⟨{
    toEquiv := e
    map_adj_iff := fun {x y} ↦ by
      rcases x with k₁ | (u₁ | u₂) <;> rcases y with k₂ | (v₁ | v₂)
      · simpa only [← inlEmbed_inl, hinl, amalgamate_adj_inlEmbed] using φ₁.adj_apply_iff
      · simpa only [← inlEmbed_inl, ← inlEmbed_inr, hinl, amalgamate_adj_inlEmbed] using
          φ₁.adj_apply_iff
      · simpa only [← inrEmbed_inl, ← inrEmbed_inr, hinr, amalgamate_adj_inrEmbed hCompat] using
          φ₂.adj_apply_iff
      · simpa only [← inlEmbed_inr, ← inlEmbed_inl, hinl, amalgamate_adj_inlEmbed] using
          φ₁.adj_apply_iff
      · simpa only [← inlEmbed_inr, hinl, amalgamate_adj_inlEmbed] using φ₁.adj_apply_iff
      · simp [e]
      · simpa only [← inrEmbed_inr, ← inrEmbed_inl, hinr, amalgamate_adj_inrEmbed hCompat] using
          φ₂.adj_apply_iff
      · simp [e]
      · simpa only [← inrEmbed_inr, hinr, amalgamate_adj_inrEmbed hCompat] using φ₂.adj_apply_iff
    map_vertexColor := fun x ↦ by
      rcases x with k | (u₁ | u₂)
      · simpa only [← inlEmbed_inl, hinl, amalgamate_vertexColor_inlEmbed] using
          φ₁.vertexColor_apply (.inl k)
      · simpa only [← inlEmbed_inr, hinl, amalgamate_vertexColor_inlEmbed] using
          φ₁.vertexColor_apply (.inr u₁)
      · simpa only [← inrEmbed_inr, hinr, amalgamate_vertexColor_inrEmbed hCompat] using
          φ₂.vertexColor_apply (.inr u₂)
    map_edgeColor := fun {x y} h ↦ by
      have hinl_e {a b : K ⊕ U₁} (hab : G₁.graph.Adj a b)
          (h' : (G₁.amalgamate G₂).graph.Adj (e (inlEmbed a)) (e (inlEmbed b))) :
          (G₁.amalgamate G₂).edgeColor h' = G₁.edgeColor hab := by
        have h'' : (G₁.amalgamate G₂).graph.Adj (inlEmbed (φ₁ a)) (inlEmbed (φ₁ b)) :=
          amalgamate_adj_inlEmbed.mpr (φ₁.adj_apply_iff.mpr hab)
        exact ((G₁.amalgamate G₂).edgeColor_congr (hinl a) (hinl b) h' h'').trans
          ((amalgamate_edgeColor_inlEmbed h'').trans (φ₁.map_edgeColor hab))
      have hinr_e {a b : K ⊕ U₂} (hab : G₂.graph.Adj a b)
          (h' : (G₁.amalgamate G₂).graph.Adj (e (inrEmbed a)) (e (inrEmbed b))) :
          (G₁.amalgamate G₂).edgeColor h' = G₂.edgeColor hab := by
        have h'' := (amalgamate_adj_inrEmbed hCompat).mpr (φ₂.adj_apply_iff.mpr hab)
        exact ((G₁.amalgamate G₂).edgeColor_congr (hinr a) (hinr b) h' h'').trans
          ((amalgamate_edgeColor_inrEmbed hCompat h'').trans (φ₂.map_edgeColor hab))
      rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
        first | exact hinl_e h _ | exact hinr_e h _ | exact False.elim h }, fun _ ↦ rfl⟩

end AmalgamateAut

end Amalgamate

/-! ### Indexed family amalgamation and block-permuting automorphisms -/

section FamilyAmalgamate

variable {ι K α β : Type*} {U : ι → Type*}

/-- Fiberwise non-core adjacency predicate on `Sigma U` for an indexed family of colored graphs
`G : ∀ i : ι, ColoredGraph (K ⊕ U i) α β`. -/
structure SigmaFiberAdj (G : ∀ i : ι, ColoredGraph (K ⊕ U i) α β) (x y : Sigma U) : Prop where
  /-- Both endpoints belong to the same fiber `i`. -/
  fst_eq : x.1 = y.1
  /-- Within that common fiber, the two non-core vertices are adjacent. -/
  adj : (G y.1).graph.Adj (.inr (fst_eq ▸ x.2)) (.inr y.2)

/-- Embedding of the `i`-th fiber `K ⊕ U i` into the family amalgamation `K ⊕ Sigma U`. -/
def fiberEmbed (i : ι) : K ⊕ U i → K ⊕ Sigma U
  | .inl k => .inl k
  | .inr u => .inr ⟨i, u⟩

theorem fiberEmbed_def (i : ι) (x : K ⊕ U i) : (fiberEmbed i x : K ⊕ Sigma U) =
    match x with | .inl k => .inl k | .inr u => .inr ⟨i, u⟩ := rfl

@[simp, grind =] theorem fiberEmbed_inl (i : ι) (k : K) :
    (fiberEmbed i (.inl k) : K ⊕ Sigma U) = .inl k := rfl

@[simp, grind =] theorem fiberEmbed_inr (i : ι) (u : U i) :
    (fiberEmbed i (.inr u) : K ⊕ Sigma U) = .inr ⟨i, u⟩ := rfl

/-- Amalgamation of an indexed family `G : ∀ i : ι, ColoredGraph (K ⊕ U i) α β` along an
independent core `K` with vertex-coloring `vCol : K → α`. -/
def familyAmalgamate (vCol : K → α) (G : ∀ i : ι, ColoredGraph (K ⊕ U i) α β) :
    ColoredGraph (K ⊕ Sigma U) α β where
  graph :=
    { Adj := fun x y ↦
        match x, y with
        | .inl _, .inl _ => False
        | .inl k, .inr x => (G x.1).graph.Adj (.inl k) (.inr x.2)
        | .inr x, .inl k => (G x.1).graph.Adj (.inr x.2) (.inl k)
        | .inr x, .inr y => SigmaFiberAdj G x y
      symm.symm x y h := by
        rcases x with _ | ⟨i, u⟩ <;> rcases y with _ | ⟨j, v⟩
        · exact h.elim
        · exact h.symm
        · exact h.symm
        · rcases h with ⟨heq, hadj⟩; dsimp only at heq hadj; subst heq; exact ⟨rfl, hadj.symm⟩
      loopless.irrefl x h := by
        rcases x with _ | ⟨i, u⟩
        · exact h
        · obtain ⟨heq, hadj⟩ := h
          dsimp only at heq hadj
          cases Subsingleton.elim heq rfl
          exact (G i).graph.loopless.irrefl (.inr u) hadj }
  vertexColor
    | .inl k => vCol k
    | .inr x => (G x.1).vertexColor (.inr x.2)
  edgeColor := fun ⦃x y⦄ ↦
    match x, y with
    | .inl _, .inl _ => False.elim
    | .inl _, .inr y => fun h ↦ (G y.1).edgeColor h
    | .inr x, .inl _ => fun h ↦ (G x.1).edgeColor h
    | .inr _, .inr y => fun h ↦ (G y.1).edgeColor h.adj
  edgeColor_symm := fun ⦃x y⦄ h ↦ by
    rcases x with _ | ⟨i, u⟩ <;> rcases y with _ | ⟨j, v⟩
    · exact h.elim
    · exact (G j).edgeColor_symm h
    · exact (G i).edgeColor_symm h
    · rcases h with ⟨heq, hadj⟩; dsimp only at heq hadj; subst heq; exact (G i).edgeColor_symm hadj

section FamilySimp

variable {vCol : K → α} {G : ∀ i : ι, ColoredGraph (K ⊕ U i) α β}

@[simp] theorem familyAmalgamate_not_adj_inl_inl (k₁ k₂ : K) :
    ¬ (familyAmalgamate vCol G).graph.Adj (.inl k₁) (.inl k₂) := id

@[simp, grind =] theorem familyAmalgamate_adj_inl_inr (k : K) (x : Sigma U) :
    (familyAmalgamate vCol G).graph.Adj (.inl k) (.inr x) ↔
      (G x.1).graph.Adj (.inl k) (.inr x.2) := Iff.rfl

@[simp, grind =] theorem familyAmalgamate_adj_inr_inl (x : Sigma U) (k : K) :
    (familyAmalgamate vCol G).graph.Adj (.inr x) (.inl k) ↔
      (G x.1).graph.Adj (.inr x.2) (.inl k) := Iff.rfl

@[simp, grind =] theorem familyAmalgamate_vertexColor_inl (k : K) :
    (familyAmalgamate vCol G).vertexColor (.inl k) = vCol k := rfl

@[simp, grind =] theorem familyAmalgamate_vertexColor_inr (x : Sigma U) :
    (familyAmalgamate vCol G).vertexColor (.inr x) = (G x.1).vertexColor (.inr x.2) := rfl

@[simp, grind =] theorem familyAmalgamate_adj_fiberEmbed {i : ι}
    (hIndep : ∀ k₁ k₂ : K, ¬ (G i).graph.Adj (.inl k₁) (.inl k₂)) {x y : K ⊕ U i} :
    (familyAmalgamate vCol G).graph.Adj (fiberEmbed i x) (fiberEmbed i y) ↔
      (G i).graph.Adj x y := by
  rcases x with k₁ | u <;> rcases y with k₂ | v
  · exact ⟨False.elim, fun h ↦ (hIndep k₁ k₂ h).elim⟩
  · rfl
  · rfl
  · refine ⟨fun ⟨heq, hadj⟩ ↦ ?_, fun hadj ↦ ⟨rfl, hadj⟩⟩
    cases Subsingleton.elim heq rfl; exact hadj

@[simp, grind =] theorem familyAmalgamate_vertexColor_fiberEmbed {i : ι}
    (hvCol : ∀ k : K, (G i).vertexColor (.inl k) = vCol k) (x : K ⊕ U i) :
    (familyAmalgamate vCol G).vertexColor (fiberEmbed i x) = (G i).vertexColor x := by
  rcases x with k | _; exacts [(hvCol k).symm, rfl]

@[simp, grind =] theorem familyAmalgamate_edgeColor_fiberEmbed {i : ι}
    (hIndep : ∀ k₁ k₂ : K, ¬ (G i).graph.Adj (.inl k₁) (.inl k₂)) {x y : K ⊕ U i}
    (h : (familyAmalgamate vCol G).graph.Adj (fiberEmbed i x) (fiberEmbed i y)) :
    (familyAmalgamate vCol G).edgeColor h =
      (G i).edgeColor ((familyAmalgamate_adj_fiberEmbed hIndep).mp h) := by
  rcases x with k₁ | u <;> rcases y with k₂ | v
  · exact False.elim h
  · rfl
  · rfl
  · refine (G i).edgeColor_congr ?_ rfl h.adj _
    cases Subsingleton.elim h.fst_eq rfl; rfl

/-- Graph homomorphism embedding `(G i).graph` into `(familyAmalgamate vCol G).graph` when `K`
is independent in `G i`. -/
def fiberGraphHom {i : ι} (vCol : K → α) (G : ∀ i : ι, ColoredGraph (K ⊕ U i) α β)
    (hIndep : ∀ k₁ k₂ : K, ¬ (G i).graph.Adj (.inl k₁) (.inl k₂)) :
    (G i).graph →g (familyAmalgamate vCol G).graph where
  toFun := fiberEmbed i
  map_rel' h := (familyAmalgamate_adj_fiberEmbed hIndep).mpr h

end FamilySimp

section FamilyAut

variable {vCol : K → α} {G : ∀ i : ι, ColoredGraph (K ⊕ U i) α β}

private lemma sigma_cast_eq {i j : ι} {w : U i} {u : U j}
    (h_mk : (⟨i, w⟩ : Sigma U) = ⟨j, u⟩) (hij : i = j) : hij ▸ w = u := by
  cases h_mk; cases hij; rfl

private lemma sigma_eq_of_fst_eq {x : Sigma U} {j : ι} (hj : x.1 = j) :
    x = ⟨j, Eq.mp (congrArg U hj) x.2⟩ := by
  rcases x with ⟨i, w⟩; dsimp only at hj ⊢; subst hj; rfl

/-- Every automorphism of the family amalgamation `familyAmalgamate vCol G` of anchored colored
graphs over an independent core `K` (with core colors disjoint from non-core colors and anchors
distinguished by `anchorPred`) induces a permutation `π : Equiv.Perm K`, a block permutation
`σ : Equiv.Perm ι`, and fiberwise color-preserving isomorphisms
`ψ : ∀ i : ι, ColoredIso (G i) (G (σ i))` all inducing `π` on `K`. -/
theorem familyAmalgamate_aut_permutes_blocks {a : ∀ i : ι, U i} {anchorPred : α → Prop}
    (hIndep : ∀ (i : ι) (k₁ k₂ : K), ¬ (G i).graph.Adj (.inl k₁) (.inl k₂))
    (hvCol : ∀ (i : ι) (k : K), (G i).vertexColor (.inl k) = vCol k)
    (hAnc : ∀ i : ι, (G i).IsAnchoredAt (Set.range Sum.inl) (.inr (a i)))
    (hCoreDisj : ∀ (i : ι) (k : K) (u : U i), vCol k ≠ (G i).vertexColor (.inr u))
    (hAncPred : ∀ (i : ι) (u : U i), anchorPred ((G i).vertexColor (.inr u)) ↔ u = a i)
    (φ : ColoredAut (familyAmalgamate vCol G)) :
    ∃ (π : Equiv.Perm K) (σ : Equiv.Perm ι) (ψ : ∀ i : ι, ColoredIso (G i) (G (σ i))),
      (∀ k : K, φ (.inl k) = .inl (π k)) ∧
      (∀ (i : ι) (k : K), ψ i (.inl k) = .inl (π k)) := by
  have hDisj (k : K) (x : Sigma U) :
      (familyAmalgamate vCol G).vertexColor (.inl k) ≠
        (familyAmalgamate vCol G).vertexColor (.inr x) := hCoreDisj x.1 k x.2
  let π := sumCorePerm hDisj φ
  have hπ : ∀ k, φ (.inl k) = .inl (π k) := sumCoreFun_spec hDisj φ
  let ρ := sumRightPerm φ π hπ
  have hρ (x : Sigma U) : φ (.inr x) = .inr (ρ x) := sumRightFun_spec φ π hπ x
  have hρ' (x : Sigma U) : φ.symm (.inr x) = .inr (ρ.symm x) :=
    sumRightFun_spec φ.symm π.symm (symm_inl_of_map_inl φ π hπ) x
  have hanc_eq (θ : ColoredAut (familyAmalgamate vCol G)) (η : Sigma U → Sigma U)
      (hη : ∀ x, θ (.inr x) = .inr (η x)) (i : ι) :
      η ⟨i, a i⟩ = ⟨(η ⟨i, a i⟩).1, a (η ⟨i, a i⟩).1⟩ := by
    rcases hy : η ⟨i, a i⟩ with ⟨j, v⟩
    have hv := θ.vertexColor_apply (.inr ⟨i, a i⟩)
    rw [hη ⟨i, a i⟩, hy, familyAmalgamate_vertexColor_inr, familyAmalgamate_vertexColor_inr] at hv
    exact congrArg (Sigma.mk j) ((hAncPred j v).mp (hv ▸ (hAncPred i (a i)).mpr rfl))
  have hfib_fst (θ : ColoredAut (familyAmalgamate vCol G)) (η : Sigma U → Sigma U)
      (hη : ∀ x, θ (.inr x) = .inr (η x)) (i : ι) (u : U i) :
      (η ⟨i, u⟩).1 = (η ⟨i, a i⟩).1 :=
    anchored_hom_maps_into (S := {y : Sigma U | y.1 = (η ⟨i, a i⟩).1})
      (hAnc i) (Sigma.mk i) (fiberGraphHom vCol G (hIndep i)) (fun _ ↦ rfl)
      (fun _ _ hw₁ hadj ↦ hadj.fst_eq.symm.trans hw₁) θ η hη rfl u
  let σ : Equiv.Perm ι :=
    { toFun i := (ρ ⟨i, a i⟩).1
      invFun i := (ρ.symm ⟨i, a i⟩).1
      left_inv i := by
        have h := congrArg Sigma.fst (Equiv.symm_apply_apply ρ ⟨i, a i⟩)
        rwa [hanc_eq φ ρ hρ i] at h
      right_inv i := by
        have h := congrArg Sigma.fst (Equiv.apply_symm_apply ρ ⟨i, a i⟩)
        rwa [hanc_eq φ.symm ρ.symm hρ' i] at h }
  have hbwd_fst (i : ι) (v : U (σ i)) : (ρ.symm ⟨σ i, v⟩).1 = i :=
    (hfib_fst φ.symm ρ.symm hρ' (σ i) v).trans (σ.symm_apply_apply i)
  let fwd (i : ι) (u : U i) : U (σ i) := Eq.mp (congrArg U (hfib_fst φ ρ hρ i u)) (ρ ⟨i, u⟩).2
  let bwd (i : ι) (v : U (σ i)) : U i := Eq.mp (congrArg U (hbwd_fst i v)) (ρ.symm ⟨σ i, v⟩).2
  have hfwd (i : ι) (u : U i) : ρ ⟨i, u⟩ = ⟨σ i, fwd i u⟩ :=
    sigma_eq_of_fst_eq (hfib_fst φ ρ hρ i u)
  have hbwd (i : ι) (v : U (σ i)) : ρ.symm ⟨σ i, v⟩ = ⟨i, bwd i v⟩ :=
    sigma_eq_of_fst_eq (hbwd_fst i v)
  let e (i : ι) : U i ≃ U (σ i) :=
    { toFun := fwd i
      invFun := bwd i
      left_inv u := sigma_cast_eq
        ((hbwd i (fwd i u)).symm.trans (by rw [← hfwd i u, Equiv.symm_apply_apply])) rfl
      right_inv v := sigma_cast_eq
        ((hfwd i (bwd i v)).symm.trans (by rw [← hbwd i v, Equiv.apply_symm_apply])) rfl }
  let ψ (i : ι) : ColoredIso (G i) (G (σ i)) :=
    restrictIsoOfIntertwine φ (fiberEmbed i) (fiberEmbed (σ i)) (Equiv.sumCongr π (e i))
      (fun _ _ ↦ familyAmalgamate_adj_fiberEmbed (hIndep i))
      (fun _ _ ↦ familyAmalgamate_adj_fiberEmbed (hIndep (σ i)))
      (familyAmalgamate_vertexColor_fiberEmbed (hvCol i))
      (familyAmalgamate_vertexColor_fiberEmbed (hvCol (σ i)))
      (familyAmalgamate_edgeColor_fiberEmbed (hIndep i))
      (familyAmalgamate_edgeColor_fiberEmbed (hIndep (σ i)))
      (by
        rintro (k | u)
        · exact (hπ k).symm
        · exact ((hρ ⟨i, u⟩).trans (congrArg Sum.inr (hfwd i u))).symm)
  exact ⟨π, σ, ψ, hπ, fun _ _ ↦ rfl⟩

end FamilyAut

end FamilyAmalgamate

/-! ### Sharpness of anchor-color separation -/

section Sharpness

private def asymmetricStar (flip : Bool) : ColoredGraph (Fin 2 ⊕ Unit) Bool Bool where
  graph :=
    { Adj := fun x y ↦
        match x, y with
        | .inl _, .inr () => True
        | .inr (), .inl _ => True
        | _, _ => False
      symm.symm x y h := by rcases x with _ | ⟨⟩ <;> rcases y with _ | ⟨⟩ <;> exact h
      loopless.irrefl x h := by rcases x with _ | ⟨⟩ <;> exact h }
  vertexColor
    | .inl _ => false
    | .inr () => true
  edgeColor := fun ⦃x y⦄ ↦
    match x, y with
    | .inl k, .inr () => fun _ ↦ xor flip (k == 1)
    | .inr (), .inl k => fun _ ↦ xor flip (k == 1)
    | .inl _, .inl _ => False.elim
    | .inr (), .inr () => False.elim
  edgeColor_symm := fun ⦃x y⦄ _ ↦ by rcases x with _ | ⟨⟩ <;> rcases y with _ | ⟨⟩ <;> rfl

private lemma asymmetricStar_isAnchoredAt (flip : Bool) :
    (asymmetricStar flip).IsAnchoredAt (Set.range Sum.inl) (.inr ()) := by
  refine ⟨by simp, fun v ↦ ?_⟩
  rcases v with k | ⟨⟩
  · have hadj : (asymmetricStar flip).graph.Adj (.inr ()) (.inl k) := trivial
    exact ⟨Walk.cons hadj .nil, by simp⟩
  · exact ⟨.nil, by simp⟩

private lemma asymmetricStar_aut_trivial (flip : Bool) (ψ : ColoredAut (asymmetricStar flip)) :
    ψ (.inl 0) = .inl 0 ∧ ψ (.inl 1) = .inl 1 := by
  have hunit : ψ (.inr ()) = .inr () := by
    rcases h : ψ (.inr ()) with k | ⟨⟩
    · have hv := ψ.vertexColor_apply (.inr ()); rw [h] at hv; exact (Bool.false_ne_true hv).elim
    · rfl
  have hcore (k : Fin 2) : ψ (.inl k) = .inl k := by
    rcases hk : ψ (.inl k) with k' | ⟨⟩
    · have hadj : (asymmetricStar flip).graph.Adj (.inr ()) (.inl k) := trivial
      have hadj' : (asymmetricStar flip).graph.Adj (.inr ()) (.inl k') := trivial
      have hbeq : xor flip (k' == 1) = xor flip (k == 1) :=
        ((asymmetricStar flip).edgeColor_congr hunit hk (ψ.map_adj_iff.mpr hadj) hadj').symm.trans
          (ψ.map_edgeColor hadj)
      rcases k with ⟨_ | _ | n, hn⟩ <;> rcases k' with ⟨_ | _ | m, hm⟩ <;> cases flip
      all_goals first | rfl | omega | cases hbeq
    · have hv := ψ.vertexColor_apply (.inl k)
      rw [hk] at hv; exact (Bool.false_ne_true hv.symm).elim
  exact ⟨hcore 0, hcore 1⟩

private def fin2SwapPerm : Equiv.Perm (Fin 2) where
  toFun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  invFun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  left_inv := by rintro ⟨_ | _ | n, hn⟩ <;> first | rfl | omega
  right_inv := by rintro ⟨_ | _ | n, hn⟩ <;> first | rfl | omega

/-- Sharpness of anchor-color separation in `ColoredGraph.amalgamate_aut_restrict`: there exist
3-vertex colored graphs `G₁, G₂ : ColoredGraph (Fin 2 ⊕ Unit) Bool Bool` that are core-compatible,
anchored at `.inr ()`, core-color isolated, and individually automorphism-rigid on `.inl 0` and
`.inl 1`, yet `G₁.amalgamate G₂` admits an automorphism swapping `.inl 0` and `.inl 1` by
simultaneously swapping the identically colored anchors. -/
theorem exists_amalgamate_aut_swap_without_anchor_sep :
    ∃ (G₁ G₂ : ColoredGraph (Fin 2 ⊕ Unit) Bool Bool),
      G₁.CoreCompatible G₂ ∧
      G₁.IsAnchoredAt (Set.range Sum.inl) (.inr ()) ∧
      G₂.IsAnchoredAt (Set.range Sum.inl) (.inr ()) ∧
      (∀ (k : Fin 2) (u₁ : Unit), G₁.vertexColor (.inl k) ≠ G₁.vertexColor (.inr u₁)) ∧
      (∀ (k : Fin 2) (u₂ : Unit), G₂.vertexColor (.inl k) ≠ G₂.vertexColor (.inr u₂)) ∧
      (∀ φ₁ : ColoredAut G₁, φ₁ (.inl 0) = .inl 0 ∧ φ₁ (.inl 1) = .inl 1) ∧
      (∀ φ₂ : ColoredAut G₂, φ₂ (.inl 0) = .inl 0 ∧ φ₂ (.inl 1) = .inl 1) ∧
      ∃ φ : ColoredAut (G₁.amalgamate G₂), φ (.inl 0) = .inl 1 := by
  refine ⟨asymmetricStar false, asymmetricStar true,
    coreCompatible_of_indep (fun _ ↦ rfl) (fun _ _ h ↦ h) (fun _ _ h ↦ h),
    asymmetricStar_isAnchoredAt false, asymmetricStar_isAnchoredAt true,
    fun _ _ ↦ Bool.false_ne_true, fun _ _ ↦ Bool.false_ne_true,
    asymmetricStar_aut_trivial false, asymmetricStar_aut_trivial true, ?_⟩
  refine ⟨{
    toEquiv := fin2SwapPerm.sumCongr (Equiv.sumComm Unit Unit)
    map_adj_iff := fun {x y} ↦ by
      rcases x with _ | (⟨⟩ | ⟨⟩) <;> rcases y with _ | (⟨⟩ | ⟨⟩) <;> rfl
    map_vertexColor := fun x ↦ by rcases x with _ | (⟨⟩ | ⟨⟩) <;> rfl
    map_edgeColor := fun {x y} h ↦ by
      rcases x with k₁ | (⟨⟩ | ⟨⟩) <;> rcases y with k₂ | (⟨⟩ | ⟨⟩)
      · exact False.elim h
      · rcases k₁ with ⟨_ | _ | _, _⟩ <;> first | rfl | omega
      · rcases k₁ with ⟨_ | _ | _, _⟩ <;> first | rfl | omega
      · rcases k₂ with ⟨_ | _ | _, _⟩ <;> first | rfl | omega
      · exact False.elim h
      · exact False.elim h
      · rcases k₂ with ⟨_ | _ | _, _⟩ <;> first | rfl | omega
      · exact False.elim h
      · exact False.elim h }, rfl⟩

end Sharpness

end ColoredGraph

end SimpleGraph
