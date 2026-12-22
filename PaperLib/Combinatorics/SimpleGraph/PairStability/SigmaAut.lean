/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PairStability.ProductCvn

/-!
# Sigma-Automorphisms, Product Instability, and Vertex-Transitive Rigidity

This module defines `H`-automorphisms (`SimpleGraph.IsSigmaAut`, following
`[QXZZ2021, Definition 1.7]`), constructs the induced automorphism `sigmaAutToTensorProd` of
`G.tensorProd H`, proves under standard Lean axioms that any non-diagonal `H`-automorphism witnesses
instability of `(G, H)` (and any nontrivial two-fold automorphism witnesses instability of `G`),
bridges `H`-automorphisms on `K_2` and along edges of connected `H` to double-cover pair
automorphisms, and proves the standard Lean axioms non-bipartite rigidity theorem: when `H` is
connected and
non-bipartite and `G` is twin-free, every `H`-automorphism of `G` is diagonal. The module
concludes with a sharp `C_4` witness and the concrete `5`-regular `Fin 12` circulant witness
`SimpleGraph.fin12Circulant` certifying joint non-vacuity.

## Main declarations

* `SimpleGraph.IsSigmaAut`, `SimpleGraph.isSigmaAut_def`, `SimpleGraph.isSigmaAut_iff`,
  `SimpleGraph.isSigmaAut_iff_forall_adj`, `SimpleGraph.IsSigmaAut.pairAut`,
  `SimpleGraph.IsSigmaAut.of_const`, `SimpleGraph.IsSigmaAut.of_isBipartite`,
  `SimpleGraph.IsSigmaAut.comp_hom`, `SimpleGraph.Iso.isSigmaAut_iff`:
  `H`-automorphisms of `G` and functorial/bipartite constructors.
* `SimpleGraph.sigmaAutToTensorProd`, `SimpleGraph.sigmaAutToTensorProd_apply`,
  `SimpleGraph.sigmaAutToTensorProd_symm_apply`, `SimpleGraph.IsSigmaAut.not_isPairStable`,
  `SimpleGraph.not_isPairStable_of_exists_nonDiagonal_isSigmaAut`: lifting non-diagonal
  `H`-automorphisms to non-canonical automorphisms of `G.tensorProd H` (`[QXZZ2021, Lemma 2.6(a)]`).
* `SimpleGraph.not_isStable_of_exists_pairAut`,
  `SimpleGraph.isSigmaAut_completeGraph_fin_two_iff`,
  `SimpleGraph.exists_nonDiagonal_isSigmaAut_completeGraph_fin_two_iff`,
  `SimpleGraph.exists_pairAut_of_connected_nonDiagonal_isSigmaAut`:
  `K_2` and edge-restriction bridges to double-cover pair automorphisms.
* `SimpleGraph.IsSigmaAut.eq_of_adj_adj_of_isTwinFree`,
  `SimpleGraph.IsSigmaAut.eq_of_even_walk_of_isTwinFree`,
  `SimpleGraph.not_exists_nonDiagonal_isSigmaAut_of_not_isBipartite`:
  standard Lean axioms rigidity forcing every `H`-automorphism of a twin-free graph `G` to be
  diagonal when
  `H` is connected and non-bipartite.
* Witnesses: `SimpleGraph.exists_nonDiagonal_isSigmaAut_cycleGraph_four_completeGraph_fin_three`,
  `SimpleGraph.fin12Circulant`, `SimpleGraph.fin12Circulant_adj_iff`,
  `SimpleGraph.fin12Circulant_isGraphNontriviallyUnstable`,
  `SimpleGraph.exists_nonDiagonal_isSigmaAut_fin12Circulant_cycleGraph_six`.

## References

* Yan-Li Qin, Binzhou Xia, Sanming Zhou, *Stability of graph pairs involving vertex-transitive
  graphs*, arXiv:2210.06777 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Sigma-Automorphisms and Constructors -/

section SigmaAutDefs

variable {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {H : SimpleGraph W} {H' : SimpleGraph W'}

/-- A family `α : W → Equiv.Perm V` is an *`H`-automorphism* (`Σ`-automorphism) of `G` if
for every edge `H.Adj w₁ w₂` and all `u, v : V`, `G.Adj (α w₁ u) (α w₂ v) ↔ G.Adj u v`. -/
def IsSigmaAut (G : SimpleGraph V) (H : SimpleGraph W) (α : W → Equiv.Perm V) : Prop :=
  ∀ ⦃w₁ w₂ : W⦄, H.Adj w₁ w₂ → G.IsDoubleCoverPairAut (α w₁) (α w₂)

/-- Definitional unfolding of `SimpleGraph.IsSigmaAut`. -/
lemma isSigmaAut_def (G : SimpleGraph V) (H : SimpleGraph W) (α : W → Equiv.Perm V) :
    G.IsSigmaAut H α =
      ∀ ⦃w₁ w₂ : W⦄, H.Adj w₁ w₂ → G.IsDoubleCoverPairAut (α w₁) (α w₂) := rfl

/-- Characterization of `SimpleGraph.IsSigmaAut` in terms of `IsDoubleCoverPairAut`. -/
@[grind =]
theorem isSigmaAut_iff {α : W → Equiv.Perm V} :
    G.IsSigmaAut H α ↔
      ∀ ⦃w₁ w₂ : W⦄, H.Adj w₁ w₂ → G.IsDoubleCoverPairAut (α w₁) (α w₂) := Iff.rfl

/-- Vertex-adjacency characterization of `SimpleGraph.IsSigmaAut`. -/
theorem isSigmaAut_iff_forall_adj {α : W → Equiv.Perm V} :
    G.IsSigmaAut H α ↔
      ∀ ⦃w₁ w₂ : W⦄, H.Adj w₁ w₂ → ∀ u v : V, G.Adj (α w₁ u) (α w₂ v) ↔ G.Adj u v := by
  simp only [isSigmaAut_iff, isDoubleCoverPairAut_iff]

/-- Extracting the double-cover pair automorphism along an edge `H.Adj w₁ w₂`. -/
theorem IsSigmaAut.pairAut {α : W → Equiv.Perm V} (h : G.IsSigmaAut H α)
    {w₁ w₂ : W} (hadj : H.Adj w₁ w₂) : G.IsDoubleCoverPairAut (α w₁) (α w₂) :=
  h hadj

/-- Every automorphism of `G` defines a constant (diagonal) `H`-automorphism. -/
theorem IsSigmaAut.of_const (φ : G ≃g G) : G.IsSigmaAut H (fun _ ↦ φ.toEquiv) :=
  fun _ _ _ ↦ isDoubleCoverPairAut_of_iso φ

/-- Given a `Bool`-coloring `c` of a bipartite graph `H` and a double-cover pair automorphism
`(g₁, g₂)` of `G`, assigning `g₁` on `c ⁻¹' {true}` and `g₂` on `c ⁻¹' {false}` yields an
`H`-automorphism of `G`. -/
theorem IsSigmaAut.of_isBipartite (c : H.Coloring Bool) {g₁ g₂ : Equiv.Perm V}
    (hp : G.IsDoubleCoverPairAut g₁ g₂) :
    G.IsSigmaAut H (fun w ↦ if c w then g₁ else g₂) := by
  intro w₁ w₂ hadj
  have hne : c w₁ ≠ c w₂ := c.valid hadj
  cases h1 : c w₁ <;> cases h2 : c w₂ <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  · exact absurd (h1.trans h2.symm) hne
  · exact hp.symm
  · exact hp
  · exact absurd (h1.trans h2.symm) hne

/-- Pullback of an `H`-automorphism along a graph homomorphism `f : H' →g H`. -/
theorem IsSigmaAut.comp_hom {α : W → Equiv.Perm V} (h : G.IsSigmaAut H α) (f : H' →g H) :
    G.IsSigmaAut H' (α ∘ f) :=
  fun _ _ hadj ↦ h (f.map_adj hadj)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsSigmaAut`. -/
theorem Iso.isSigmaAut_iff (eG : G ≃g G') (eH : H ≃g H') (α : W' → Equiv.Perm V') :
    G'.IsSigmaAut H' α ↔
      G.IsSigmaAut H (fun w ↦ (eG.toEquiv.trans (α (eH w))).trans eG.symm.toEquiv) := by
  simp only [isSigmaAut_iff_forall_adj]
  constructor
  · intro h w₁ w₂ hadj u v
    have h1 := h (eH.map_rel_iff.mpr hadj) (eG u) (eG v)
    change G.Adj (eG.symm (α (eH w₁) (eG u))) (eG.symm (α (eH w₂) (eG v))) ↔ G.Adj u v
    rw [eG.symm.map_rel_iff]
    exact h1.trans eG.map_rel_iff
  · intro h w₁' w₂' hadj u' v'
    have h1 := h (eH.symm.map_rel_iff.mpr hadj) (eG.symm u') (eG.symm v')
    simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, eH.apply_symm_apply,
      eG.apply_symm_apply] at h1
    simpa [eG.symm.map_rel_iff] using h1

end SigmaAutDefs

/-! ### 2. Lifting Sigma-Automorphisms and Pair Automorphisms to Product Instability -/

section ProductLifting

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every `H`-automorphism `α` of `G` induces an automorphism `(v, w) ↦ (α w v, w)` of the
direct product `G.tensorProd H`. -/
def sigmaAutToTensorProd {α : W → Equiv.Perm V} (h : G.IsSigmaAut H α) :
    G.tensorProd H ≃g G.tensorProd H where
  toEquiv :=
    { toFun := fun (v, w) ↦ (α w v, w)
      invFun := fun (v, w) ↦ ((α w)⁻¹ v, w)
      left_inv := fun (v, w) ↦ by simp
      right_inv := fun (v, w) ↦ by simp }
  map_rel_iff' := by
    rintro ⟨u, w₁⟩ ⟨v, w₂⟩
    simp only [tensorProd_adj, Equiv.coe_fn_mk]
    exact and_congr_left fun hadj ↦ h hadj u v

@[simp, grind =]
theorem sigmaAutToTensorProd_apply {α : W → Equiv.Perm V} (h : G.IsSigmaAut H α) (x : V × W) :
    sigmaAutToTensorProd h x = (α x.2 x.1, x.2) := rfl

@[simp, grind =]
theorem sigmaAutToTensorProd_symm_apply {α : W → Equiv.Perm V} (h : G.IsSigmaAut H α) (x : V × W) :
    (sigmaAutToTensorProd h).symm x = ((α x.2)⁻¹ x.1, x.2) := rfl

/-- Any non-diagonal `H`-automorphism of `G` induces a non-canonical automorphism of
`G.tensorProd H`, proving that `(G, H)` is unstable. -/
theorem IsSigmaAut.not_isPairStable {α : W → Equiv.Perm V} (h : G.IsSigmaAut H α)
    (hne : ∃ w₁ w₂ : W, α w₁ ≠ α w₂) : ¬ G.IsPairStable H := by
  intro hstab
  obtain ⟨w₁, w₂, hneq⟩ := hne
  obtain ⟨φ, ψ, hσ⟩ := isPairStable_iff.mp hstab (sigmaAutToTensorProd h)
  apply hneq
  ext v
  have h1 := congrArg Prod.fst (DFunLike.congr_fun hσ (v, w₁))
  have h2 := congrArg Prod.fst (DFunLike.congr_fun hσ (v, w₂))
  change α w₁ v = φ v at h1
  change α w₂ v = φ v at h2
  exact h1.trans h2.symm

/-- Existence of a non-diagonal `H`-automorphism of `G` implies `(G, H)` is unstable. -/
theorem not_isPairStable_of_exists_nonDiagonal_isSigmaAut
    (h : ∃ α : W → Equiv.Perm V, G.IsSigmaAut H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂) :
    ¬ G.IsPairStable H :=
  let ⟨_, hα, hne⟩ := h
  hα.not_isPairStable hne

/-- Any graph `G` admitting a nontrivial double-cover pair automorphism `(g₁, g₂)` with `g₁ ≠ g₂`
is unstable. -/
theorem not_isStable_of_exists_pairAut {g₁ g₂ : Equiv.Perm V}
    (hne : g₁ ≠ g₂) (hpair : G.IsDoubleCoverPairAut g₁ g₂) : ¬ G.IsStable := by
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (Subsingleton.elim _ _)
  intro hstab
  exact hne ((mem_canonicalDoubleCoverAut_doubleCoverPairAut_iff hpair).mp
    ((isStable_iff.mp hstab) _))

/-- A `K_2`-automorphism `α : Fin 2 → Equiv.Perm V` of `G` is equivalently a double-cover pair
automorphism `(α 0, α 1)`. -/
theorem isSigmaAut_completeGraph_fin_two_iff (G : SimpleGraph V) (α : Fin 2 → Equiv.Perm V) :
    G.IsSigmaAut (completeGraph (Fin 2)) α ↔ G.IsDoubleCoverPairAut (α 0) (α 1) := by
  refine ⟨fun h ↦ h Fin.zero_ne_one, fun hp w₁ w₂ hne ↦ ?_⟩
  fin_cases w₁ <;> fin_cases w₂
  · exact absurd rfl hne
  · exact hp
  · exact hp.symm
  · exact absurd rfl hne

/-- Existence of a non-diagonal `K_2`-automorphism of `G` is equivalent to existence of a
nontrivial double-cover pair automorphism of `G`. -/
theorem exists_nonDiagonal_isSigmaAut_completeGraph_fin_two_iff (G : SimpleGraph V) :
    (∃ α : Fin 2 → Equiv.Perm V, G.IsSigmaAut (completeGraph (Fin 2)) α ∧
      ∃ w₁ w₂ : Fin 2, α w₁ ≠ α w₂) ↔
      ∃ g₁ g₂ : Equiv.Perm V, g₁ ≠ g₂ ∧ G.IsDoubleCoverPairAut g₁ g₂ := by
  constructor
  · rintro ⟨α, hα, w₁, w₂, hne⟩
    have hne01 : α 0 ≠ α 1 := fun heq ↦ by
      fin_cases w₁ <;> fin_cases w₂ <;> simp_all
    exact ⟨α 0, α 1, hne01, (isSigmaAut_completeGraph_fin_two_iff G α).mp hα⟩
  · rintro ⟨g₁, g₂, hne, hp⟩
    refine ⟨fun i ↦ if i = 0 then g₁ else g₂, ?_, 0, 1, by simpa using hne⟩
    rw [isSigmaAut_completeGraph_fin_two_iff]
    simpa using hp

/-- If `H` is connected and `α` is a non-diagonal `H`-automorphism of `G`, then there exist
adjacent vertices `x, y : W` with `α x ≠ α y`, yielding a nontrivial double-cover pair
automorphism of `G`. -/
theorem exists_pairAut_of_connected_nonDiagonal_isSigmaAut (hH : H.Connected)
    {α : W → Equiv.Perm V} (h : G.IsSigmaAut H α) (hne : ∃ w₁ w₂ : W, α w₁ ≠ α w₂) :
    ∃ g₁ g₂ : Equiv.Perm V, g₁ ≠ g₂ ∧ G.IsDoubleCoverPairAut g₁ g₂ := by
  obtain ⟨w₁, w₂, hwne⟩ := hne
  obtain ⟨p⟩ := hH.preconnected w₁ w₂
  have hstep : ∀ {a b : W}, H.Walk a b → α a ≠ α b →
      ∃ x y : W, H.Adj x y ∧ α x ≠ α y := by
    intro a b q
    induction q with
    | nil => intro h0; exact absurd rfl h0
    | @cons x y z hxy _ ih =>
      intro hxz
      by_cases heq : α x = α y
      · exact ih (fun hyz ↦ hxz (heq.trans hyz))
      · exact ⟨x, y, hxy, heq⟩
  obtain ⟨x, y, hxy, hne_xy⟩ := hstep p hwne
  exact ⟨α x, α y, hne_xy, h hxy⟩

end ProductLifting

/-! ### 3. Vertex-Transitive Non-Bipartite Rigidity (under standard Lean axioms) -/

section VertexTransitiveRigidity

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Along any 2-step walk `x ~ y ~ z` in `H`, an `H`-automorphism `α` of a twin-free graph `G`
satisfies `α x = α z`. -/
theorem IsSigmaAut.eq_of_adj_adj_of_isTwinFree {α : W → Equiv.Perm V}
    (h : G.IsSigmaAut H α) (htf : G.IsTwinFree) {x y z : W}
    (hxy : H.Adj x y) (hyz : H.Adj y z) : α x = α z := by
  have h1 : G.IsDoubleCoverPairAut (α x) (α y) := h hxy
  have h2 : G.IsDoubleCoverPairAut (α z) (α y) := (h hyz).symm
  have hcomp : G.IsDoubleCoverPairAut ((α x) * (α z)⁻¹) 1 := by
    simpa only [mul_inv_cancel] using h1.mul h2.inv
  exact mul_inv_eq_one.mp ((hcomp.eq_one_iff_of_isTwinFree htf).mpr rfl)

/-- Along any walk of even length in `H`, an `H`-automorphism `α` of a twin-free graph `G`
assigns equal permutations at the endpoints. -/
theorem IsSigmaAut.eq_of_even_walk_of_isTwinFree {α : W → Equiv.Perm V}
    (h : G.IsSigmaAut H α) (htf : G.IsTwinFree) :
    ∀ {a b : W} (q : H.Walk a b), Even q.length → α a = α b := by
  intro a b q hlen
  rcases hlen with ⟨k, hk⟩
  induction k generalizing a b with
  | zero =>
    have h0 : q.length = 0 := by omega
    cases q with
    | nil => rfl
    | cons _ _ => simp at h0
  | succ k ih =>
    cases q with
    | nil => simp at hk
    | @cons _ x _ h1 q1 =>
      cases q1 with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hk; omega
      | @cons _ y _ h2 q2 =>
        have hq2 : q2.length = k + k := by
          simp only [Walk.length_cons] at hk
          omega
        exact (h.eq_of_adj_adj_of_isTwinFree htf h1 h2).trans (ih q2 hq2)

private lemma IsSigmaAut.exists_iso_of_odd_closed_walk_of_isTwinFree {α : W → Equiv.Perm V}
    (h : G.IsSigmaAut H α) (htf : G.IsTwinFree) {u : W} (c : H.Walk u u) (hodd : Odd c.length) :
    ∃ ψ : G ≃g G, ψ.toEquiv = α u := by
  cases c with
  | nil => simp at hodd
  | @cons _ v _ huv q =>
    have hev : Even q.length := by
      obtain ⟨k, hk⟩ := hodd
      rw [Walk.length_cons] at hk
      exact ⟨k, by omega⟩
    have hvu : α v = α u := h.eq_of_even_walk_of_isTwinFree htf q hev
    have hpair : G.IsDoubleCoverPairAut (α u) (α u) := by
      have h0 := h huv
      rwa [hvu] at h0
    exact (G.isDoubleCoverPairAut_self_iff_exists_iso (α u)).mp hpair

/-- **Non-bipartite rigidity (under standard Lean axioms)**: if `G` is twin-free and `H` is
  connected and
non-bipartite, then every `H`-automorphism of `G` is diagonal. -/
theorem not_exists_nonDiagonal_isSigmaAut_of_not_isBipartite
    (hHc : H.Connected) (hHnb : ¬ H.IsBipartite) (hGtf : G.IsTwinFree) :
    ¬ ∃ α : W → Equiv.Perm V, G.IsSigmaAut H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂ := by
  rintro ⟨α, hα, w₁, w₂, hne⟩
  have hdiag : ∀ w : W, ∃ ψ : G ≃g G, ψ.toEquiv = α w := fun w ↦ by
    obtain ⟨c, hodd⟩ := hHc.exists_odd_closed_walk hHnb w
    exact hα.exists_iso_of_odd_closed_walk_of_isTwinFree hGtf c hodd
  obtain ⟨p⟩ := hHc.preconnected w₁ w₂
  have hex : ∀ {a b : W}, H.Walk a b → α a ≠ α b →
      ∃ x y : W, H.Adj x y ∧ α x ≠ α y := by
    intro a b q
    induction q with
    | nil => intro h0; exact absurd rfl h0
    | @cons x y z hxy _ ih =>
      intro hxz
      by_cases heq : α x = α y
      · exact ih (fun hyz ↦ hxz (heq.trans hyz))
      · exact ⟨x, y, hxy, heq⟩
  obtain ⟨x, y, hxy, hxne⟩ := hex p hne
  exact (hα hxy).not_isTwinFree_of_exists_iso hxne (Or.inl (hdiag x)) hGtf

end VertexTransitiveRigidity

/-! ### 4. Sharpness and Joint Intended-Domain Witnesses -/

section Witnesses

/-- Sharpness witness for `not_exists_nonDiagonal_isSigmaAut_of_not_isBipartite`:
without `G.IsTwinFree`, the twin-bearing graph `C_4` admits a non-diagonal `K_3`-automorphism even
though `K_3` is connected, vertex-transitive, and non-bipartite. -/
theorem exists_nonDiagonal_isSigmaAut_cycleGraph_four_completeGraph_fin_three :
    ¬ (cycleGraph 4).IsTwinFree ∧
      (completeGraph (Fin 3)).Connected ∧
      (completeGraph (Fin 3)).IsVertexTransitive ∧
      ¬ (completeGraph (Fin 3)).IsBipartite ∧
      ∃ α : Fin 3 → Equiv.Perm (Fin 4),
        (cycleGraph 4).IsSigmaAut (completeGraph (Fin 3)) α ∧
          ∃ w₁ w₂ : Fin 3, α w₁ ≠ α w₂ := by
  refine ⟨fun htf ↦ (isTwinFree_cycleGraph_iff (by decide)).mp htf rfl,
    connected_top, isVertexTransitive_top,
    not_isBipartite_completeGraph (by decide), ?_⟩
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  have hp : (cycleGraph 4).IsDoubleCoverPairAut g 1 := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  refine ⟨fun i ↦ if i = 0 then g else 1, ?_, 0, 1, by
    intro h
    have h0 := DFunLike.congr_fun h (0 : Fin 4)
    simp [g] at h0⟩
  intro w₁ w₂ hne
  rcases eq_or_ne w₁ 0 with rfl | h1 <;> rcases eq_or_ne w₂ 0 with rfl | h2
  · exact absurd rfl hne
  · simpa [h2] using hp
  · simpa [h1] using hp.symm
  · simpa [h1, h2] using isDoubleCoverPairAut_refl _

/-- Explicit symmetric jump predicate `{1, 2, 6, 10, 11} ⊆ Fin 12` for a `5`-regular connected
non-bipartite twin-free nontrivially unstable circulant graph on `12` vertices. -/
def fin12Circulant : SimpleGraph (Fin 12) :=
  circulantGraph (({1, 2, 6, 10, 11} : Finset (Fin 12)) : Set (Fin 12))

/-- Adjacency characterization for `SimpleGraph.fin12Circulant`. -/
theorem fin12Circulant_adj_iff (u v : Fin 12) :
    fin12Circulant.Adj u v ↔
      u - v ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12)) ∨
        v - u ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12)) := by
  simp only [fin12Circulant, circulantGraph_adj, Finset.mem_coe, and_iff_right_iff_imp]
  rintro h rfl
  simp at h

/-- Decidable adjacency instance for `SimpleGraph.fin12Circulant`. -/
instance : DecidableRel fin12Circulant.Adj :=
  fun u v ↦ decidable_of_iff _ (fin12Circulant_adj_iff u v).symm

/-- The `Fin 12` circulant `fin12Circulant` is vertex-transitive. -/
theorem fin12Circulant_isVertexTransitive : fin12Circulant.IsVertexTransitive :=
  circulantGraph_isVertexTransitive _

/-- The `Fin 12` circulant `fin12Circulant` is `5`-regular. -/
theorem fin12Circulant_isRegularOfDegree : fin12Circulant.IsRegularOfDegree 5 := by
  intro v
  rw [← fin12Circulant.card_neighborFinset_eq_degree]
  have hcheck : ∀ x : Fin 12,
      (Finset.univ.filter (fun y : Fin 12 ↦
        (x - y ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12))) ∨
          (y - x ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12))))).card = 5 := by decide
  have heq : fin12Circulant.neighborFinset v = Finset.univ.filter (fun y : Fin 12 ↦
      (v - y ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12))) ∨
        (y - v ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12)))) := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fin12Circulant_adj_iff v y
  rw [heq, hcheck v]

/-- The `Fin 12` circulant `fin12Circulant` is connected. -/
theorem fin12Circulant_connected : fin12Circulant.Connected := by
  refine connected_iff _ |>.mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
  have hstep : ∀ x : Fin 12, fin12Circulant.Reachable x (x + 1) := fun x ↦
    Adj.reachable ((fin12Circulant_adj_iff x (x + 1)).mpr (Or.inr (by simp)))
  have hzero : ∀ k (hk : k < 12), fin12Circulant.Reachable 0 ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact .refl 0
    | succ k ih =>
      intro hk
      have heq : (⟨k, by omega⟩ : Fin 12) + 1 = ⟨k + 1, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      exact heq ▸ (ih (by omega)).trans (hstep ⟨k, by omega⟩)
  exact (hzero u.val u.isLt).symm.trans (hzero v.val v.isLt)

/-- The `Fin 12` circulant `fin12Circulant` is twin-free (`R`-thin). -/
theorem fin12Circulant_isTwinFree : fin12Circulant.IsTwinFree := by
  rw [isTwinFree_iff]
  intro u v huv
  have hcheck : ∀ a b : Fin 12,
      (∀ w : Fin 12,
        ((a - w ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12)) ∨
            w - a ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12))) ↔
          (b - w ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12)) ∨
            w - b ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12))))) → a = b := by decide
  refine hcheck u v fun w ↦ ?_
  have hw := Set.ext_iff.mp huv w
  simp only [mem_neighborSet, fin12Circulant_adj_iff] at hw
  exact hw

/-- The `Fin 12` circulant `fin12Circulant` contains the triangle `0 ~ 1 ~ 2 ~ 0`, hence is
non-bipartite. -/
theorem fin12Circulant_not_isBipartite : ¬ fin12Circulant.IsBipartite := by
  rintro ⟨c⟩
  have h01 : fin12Circulant.Adj 0 1 := (fin12Circulant_adj_iff 0 1).mpr (Or.inr (by decide))
  have h12 : fin12Circulant.Adj 1 2 := (fin12Circulant_adj_iff 1 2).mpr (Or.inr (by decide))
  have h02 : fin12Circulant.Adj 0 2 := (fin12Circulant_adj_iff 0 2).mpr (Or.inr (by decide))
  have ha := (c 0).isLt
  have hb := (c 1).isLt
  have hc := (c 2).isLt
  have hne01 : (c 0).val ≠ (c 1).val := fun h ↦ c.valid h01 (Fin.ext h)
  have hne12 : (c 1).val ≠ (c 2).val := fun h ↦ c.valid h12 (Fin.ext h)
  have hne02 : (c 0).val ≠ (c 2).val := fun h ↦ c.valid h02 (Fin.ext h)
  omega

/-- `fin12Circulant` has a nontrivial automorphism group (translation `+ 1`). -/
theorem fin12Circulant_nontrivial_aut : Nontrivial (fin12Circulant ≃g fin12Circulant) := by
  let φ : fin12Circulant ≃g fin12Circulant :=
    { toEquiv := Equiv.addRight (1 : Fin 12)
      map_rel_iff' := fun {u v} ↦ by
        change fin12Circulant.Adj (u + 1) (v + 1) ↔ fin12Circulant.Adj u v
        exact circulantGraph_adj_translate }
  refine ⟨1, φ, fun h ↦ ?_⟩
  have h0 := DFunLike.congr_fun h (0 : Fin 12)
  exact absurd h0 (by decide)

/-- Explicit nontrivial double-cover pair automorphism `(g₁, g₂)` of `fin12Circulant` given by
shifting even vertices by `+ 4` in `g₁` and odd vertices by `+ 4` in `g₂`. -/
def fin12PairPermLeft : Equiv.Perm (Fin 12) where
  toFun i := if i.val % 2 = 0 then i + 4 else i
  invFun i := if i.val % 2 = 0 then i + 8 else i
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Companion permutation `g₂` for the nontrivial double-cover pair automorphism of
`fin12Circulant`. -/
def fin12PairPermRight : Equiv.Perm (Fin 12) where
  toFun i := if i.val % 2 = 0 then i else i + 4
  invFun i := if i.val % 2 = 0 then i else i + 8
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Evaluation of `fin12PairPermLeft` at `0`. -/
@[simp, grind =]
theorem fin12PairPermLeft_zero : fin12PairPermLeft 0 = 4 := rfl

/-- Evaluation of `fin12PairPermRight` at `0`. -/
@[simp, grind =]
theorem fin12PairPermRight_zero : fin12PairPermRight 0 = 0 := rfl

/-- `(fin12PairPermLeft, fin12PairPermRight)` is a nontrivial double-cover pair automorphism of
`fin12Circulant`. -/
theorem fin12Circulant_isDoubleCoverPairAut :
    fin12Circulant.IsDoubleCoverPairAut fin12PairPermLeft fin12PairPermRight ∧
      fin12PairPermLeft ≠ fin12PairPermRight := by
  refine ⟨fun u v ↦ ?_, fun heq ↦ by
    have h0 := DFunLike.congr_fun heq (0 : Fin 12)
    simp at h0⟩
  rw [fin12Circulant_adj_iff, fin12Circulant_adj_iff]
  have hcheck : ∀ a b : Fin 12,
      let f : Fin 12 → Fin 12 := fun i ↦ if i.val % 2 = 0 then i + 4 else i
      let g : Fin 12 → Fin 12 := fun i ↦ if i.val % 2 = 0 then i else i + 4
      ((f a - g b ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12)) ∨
          g b - f a ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12))) ↔
        (a - b ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12)) ∨
          b - a ∈ ({1, 2, 6, 10, 11} : Finset (Fin 12)))) := by decide
  exact hcheck u v

/-- `fin12Circulant` is a concrete finite, connected, `5`-regular, vertex-transitive, twin-free,
non-bipartite, nontrivially unstable graph. -/
theorem fin12Circulant_isGraphNontriviallyUnstable :
    fin12Circulant.IsGraphNontriviallyUnstable := by
  rw [isGraphNontriviallyUnstable_iff]
  obtain ⟨hp, hne⟩ := fin12Circulant_isDoubleCoverPairAut
  exact ⟨not_isStable_of_exists_pairAut hne hp,
    fin12Circulant_connected, fin12Circulant_isTwinFree, fin12Circulant_not_isBipartite⟩

/-- Witness (under standard Lean axioms) that `(fin12Circulant, cycleGraph 6)` admits a non-diagonal
  `C_6`-automorphism
and is therefore nontrivially unstable of coprime regular valencies `(5, 2)`. -/
theorem exists_nonDiagonal_isSigmaAut_fin12Circulant_cycleGraph_six :
    ∃ α : Fin 6 → Equiv.Perm (Fin 12),
      fin12Circulant.IsSigmaAut (cycleGraph 6) α ∧ ∃ w₁ w₂ : Fin 6, α w₁ ≠ α w₂ := by
  obtain ⟨hp, hne⟩ := fin12Circulant_isDoubleCoverPairAut
  obtain ⟨c⟩ := isBipartite_cycleGraph_even 3
  let c' : (cycleGraph 6).Coloring Bool := (cycleGraph 6).recolorOfEquiv finTwoEquiv c
  refine ⟨fun w ↦ if c' w then fin12PairPermLeft else fin12PairPermRight,
    IsSigmaAut.of_isBipartite c' hp, 0, 1, ?_⟩
  have h01 : (cycleGraph 6).Adj 0 1 := by decide
  have hvalid : c' 0 ≠ c' 1 := c'.valid h01
  cases h0 : c' 0 <;> cases h1 : c' 1
  · exact absurd (h0.trans h1.symm) hvalid
  · simpa [h0, h1] using hne.symm
  · simpa [h0, h1] using hne
  · exact absurd (h0.trans h1.symm) hvalid

end Witnesses

end SimpleGraph
