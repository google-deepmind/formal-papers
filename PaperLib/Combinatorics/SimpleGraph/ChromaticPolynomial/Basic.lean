module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.FarrellCodegree
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Spanning-Subgraph Component Count and Chromatic-Polynomial Bridge API

This module defines the spanning-subgraph component count `SimpleGraph.spanningComponentCount` on
finite vertex types (without decidability typeclasses in its signature), proves its edge-insertion
component-drop calculus, and bridges the canonical `PaperLib.Combinatorics.chromaticPolynomial`
(from
`PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial` and
`PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.{WhitneyRank,FarrellCodegree}`) to
`SimpleGraph.spanningComponentCount`, arbitrary-ring `Polynomial.aeval` evaluation, and
concrete `Fin 3` separation witnesses.

## Main declarations

- **Spanning-subgraph component count**: `SimpleGraph.spanningComponentCount`,
  `SimpleGraph.spanningComponentCount_def`, `SimpleGraph.spanningComponentCount_eq_card`,
  `SimpleGraph.spanningComponentCount_empty`, `SimpleGraph.spanningComponentCount_anti`,
  `SimpleGraph.spanningComponentCount_insert_of_reachable`,
  `SimpleGraph.spanningComponentCount_insert_of_not_reachable`,
  `SimpleGraph.spanningComponentCount_insert`,
  `SimpleGraph.card_le_spanningComponentCount_add_card`.
- **Chromatic-polynomial bridges and evaluation**:
  `SimpleGraph.chromaticPolynomial_eq_sum_powerset`,
  `SimpleGraph.aeval_natCast_chromaticPolynomial`.
- **Small-graph evaluation and separation witnesses**:
  `SimpleGraph.chromaticPolynomial_bot_fin_three`,
  `SimpleGraph.chromaticPolynomial_pathGraph_three_ne_top`,
  `SimpleGraph.chromaticPolynomial_bot_fin_three_ne_pathGraph_three`.

## References

* Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei Yan, *The sharp threshold for rainbow stackings of
  random edge‐colourings*, arXiv:2606.31376 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Spanning-Subgraph Component Count -/

section ReachableHelpers

variable {V : Type*}

private lemma reachable_fromEdgeSet_insert_iff [DecidableEq V] (F : Finset (Sym2 V))
    (u v x y : V) :
    (SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x y ↔
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x y ∨
        ((SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x u ∧
          (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable v y) ∨
        ((SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x v ∧
          (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u y) := by
  let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  let H' := SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))
  have hle : H ≤ H' := fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  refine ⟨fun hr ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨p⟩ := hr
    induction p with
    | nil => exact Or.inl .rfl
    | @cons a b c hadj _ ih =>
      rw [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_insert] at hadj
      rcases hadj with ⟨heq | hbF, hab_ne⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with hvy | ⟨_, hvy⟩ | ⟨_, huy⟩
          · exact Or.inr (Or.inl ⟨.rfl, hvy⟩)
          · exact Or.inr (Or.inl ⟨.rfl, hvy⟩)
          · exact Or.inl huy
        · rcases ih with huy | ⟨_, hvy⟩ | ⟨_, huy⟩
          · exact Or.inr (Or.inr ⟨.rfl, huy⟩)
          · exact Or.inl hvy
          · exact Or.inr (Or.inr ⟨.rfl, huy⟩)
      · have hab : H.Reachable a b := ((fromEdgeSet_adj _).mpr ⟨hbF, hab_ne⟩).reachable
        rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
        · exact Or.inl (hab.trans hbc)
        · exact Or.inr (Or.inl ⟨hab.trans hbu, hvc⟩)
        · exact Or.inr (Or.inr ⟨hab.trans hbv, huc⟩)
  · by_cases huv : u = v
    · subst huv
      rcases h with hxy | ⟨hxu, huy⟩ | ⟨hxu, huy⟩ <;>
        first | exact hxy.mono hle | exact (hxu.trans huy).mono hle
    · have huv' : H'.Reachable u v :=
        ((fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), huv⟩).reachable
      rcases h with hxy | ⟨hxu, hvy⟩ | ⟨hxv, huy⟩
      · exact hxy.mono hle
      · exact (hxu.mono hle).trans (huv'.trans (hvy.mono hle))
      · exact (hxv.mono hle).trans (huv'.symm.trans (huy.mono hle))

end ReachableHelpers

section SpanningComponentCount

variable {V : Type*} [Fintype V]

/-- The number of connected components $c(V, F)$ of the spanning subgraph on vertex type `V`
determined by a finite set `F : Finset (Sym2 V)` of unordered vertex pairs (ignoring any diagonal
elements via `SimpleGraph.fromEdgeSet`). Requires no `[DecidableEq V]` assumption. -/
noncomputable def spanningComponentCount (F : Finset (Sym2 V)) : ℕ := by
  classical
  exact Fintype.card (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent

/-- Unconditional identification of `SimpleGraph.spanningComponentCount` with `Nat.card` of the
connected-component quotient of `SimpleGraph.fromEdgeSet (F : Set (Sym2 V))`. -/
theorem spanningComponentCount_def (F : Finset (Sym2 V)) :
    spanningComponentCount F =
      Nat.card (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent := by
  classical
  exact Fintype.card_eq_nat_card

/-- Identification of `SimpleGraph.spanningComponentCount` with `Fintype.card` for any `Fintype`
instance on the connected components of `SimpleGraph.fromEdgeSet (F : Set (Sym2 V))`. -/
theorem spanningComponentCount_eq_card (F : Finset (Sym2 V))
    [Fintype (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent] :
    spanningComponentCount F =
      Fintype.card (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent := by
  rw [spanningComponentCount_def, Fintype.card_eq_nat_card]

@[simp, grind =]
theorem spanningComponentCount_empty :
    spanningComponentCount (∅ : Finset (Sym2 V)) = Fintype.card V := by
  classical
  rw [spanningComponentCount_eq_card]
  let G₀ := SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))
  have hbot : G₀ = ⊥ := by simp [G₀]
  refine Fintype.card_congr
    { toFun := ConnectedComponent.lift id fun u v p _ ↦ reachable_bot.mp (hbot ▸ p.reachable)
      invFun := G₀.connectedComponentMk
      left_inv := fun C ↦ C.ind fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Adding edges can only merge connected components, so `spanningComponentCount` is antitone with
respect to edge-subset inclusion. -/
theorem spanningComponentCount_anti {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) :
    spanningComponentCount F₂ ≤ spanningComponentCount F₁ := by
  rw [spanningComponentCount_def, spanningComponentCount_def]
  exact ConnectedComponent.card_le_card_of_le (fromEdgeSet_mono (Finset.coe_subset.mpr h))

/-- Inserting an edge whose endpoints are already reachable in `fromEdgeSet F` preserves the
spanning component count. -/
theorem spanningComponentCount_insert_of_reachable [DecidableEq V] (F : Finset (Sym2 V))
    {u v : V} (h : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v) :
    spanningComponentCount (insert s(u, v) F) = spanningComponentCount F := by
  rw [spanningComponentCount_eq_card, spanningComponentCount_eq_card]
  let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  let H' := SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))
  have hle : H ≤ H' := fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  refine (Fintype.card_of_bijective (f := ConnectedComponent.map (Hom.ofLE hle))
    ⟨ConnectedComponent.ind₂ fun x y hxy ↦ ?_, ConnectedComponent.surjective_map_ofLE hle⟩).symm
  simp only [ConnectedComponent.map_mk, Hom.ofLE_apply, ConnectedComponent.eq] at hxy ⊢
  rcases (reachable_fromEdgeSet_insert_iff F u v x y).mp hxy with h' | ⟨hxu, hvy⟩ | ⟨hxv, huy⟩
  · exact h'
  · exact hxu.trans (h.trans hvy)
  · exact hxv.trans (h.symm.trans huy)

/-- Inserting an edge whose endpoints lie in distinct connected components of `fromEdgeSet F`
decreases the spanning component count by `1`. -/
theorem spanningComponentCount_insert_of_not_reachable [DecidableEq V] (F : Finset (Sym2 V))
    {u v : V} (h : ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v) :
    spanningComponentCount (insert s(u, v) F) + 1 = spanningComponentCount F := by
  classical
  rw [spanningComponentCount_eq_card, spanningComponentCount_eq_card]
  let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  let H' := SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))
  have huv : u ≠ v := fun heq ↦ h (heq ▸ .rfl)
  have hle : H ≤ H' := fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  let cu : H.ConnectedComponent := H.connectedComponentMk u
  let cv : H.ConnectedComponent := H.connectedComponentMk v
  have hc_ne : cu ≠ cv := mt ConnectedComponent.exact h
  let φ : H.ConnectedComponent → H'.ConnectedComponent := ConnectedComponent.map (Hom.ofLE hle)
  have hφ_uv : φ cu = φ cv := by
    simp only [cu, cv, φ, ConnectedComponent.map_mk, Hom.ofLE_apply, ConnectedComponent.eq]
    exact ((fromEdgeSet_adj _).mpr
      ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), huv⟩).reachable
  have hbij : Function.Bijective (fun c : {c : H.ConnectedComponent // c ≠ cv} ↦ φ c.val) := by
    refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hφ ↦ Subtype.ext ?_, fun d ↦ d.ind fun x ↦ ?_⟩
    · revert hc₁ hc₂ hφ
      refine ConnectedComponent.ind₂ (fun x y hc₁ hc₂ hφ ↦ ?_) c₁ c₂
      simp only [φ, ConnectedComponent.map_mk, Hom.ofLE_apply, ConnectedComponent.eq] at hφ
      rcases (reachable_fromEdgeSet_insert_iff F u v x y).mp hφ with hxy | ⟨_, hvy⟩ | ⟨hxv, _⟩
      · exact ConnectedComponent.sound hxy
      · exact absurd (ConnectedComponent.sound hvy.symm) hc₂
      · exact absurd (ConnectedComponent.sound hxv) hc₁
    · by_cases hxv : H.connectedComponentMk x = cv
      · exact ⟨⟨cu, hc_ne⟩, by dsimp only; rw [hφ_uv, ← hxv]; rfl⟩
      · exact ⟨⟨H.connectedComponentMk x, hxv⟩, rfl⟩
  have hcard := Fintype.card_of_bijective hbij
  have hsub : Fintype.card {c : H.ConnectedComponent // c ≠ cv} + 1 =
      Fintype.card H.ConnectedComponent := by
    have herase := Finset.card_erase_add_one (Finset.mem_univ cv)
    rw [Finset.card_univ] at herase
    rw [← herase, Fintype.card_subtype]; congr 2; ext c; simp
  dsimp only [H, H'] at hcard hsub
  omega

/-- Single-edge component-drop formula for `SimpleGraph.spanningComponentCount`: inserting `s(u, v)`
preserves the component count if `u` and `v` are already reachable in `fromEdgeSet F`, and drops it
by `1` otherwise. -/
theorem spanningComponentCount_insert [DecidableEq V] (F : Finset (Sym2 V)) (u v : V) :
    spanningComponentCount (insert s(u, v) F) =
      if (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v then spanningComponentCount F
      else spanningComponentCount F - 1 := by
  split_ifs with h
  · exact spanningComponentCount_insert_of_reachable F h
  · have hadd := spanningComponentCount_insert_of_not_reachable F h; omega

/-- Every spanning subgraph `(V, F)` satisfies $|V| \le c(V, F) + |F|$. -/
theorem card_le_spanningComponentCount_add_card (F : Finset (Sym2 V)) :
    Fintype.card V ≤ spanningComponentCount F + F.card := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert e F he ih =>
    induction e using Sym2.ind with | _ u v =>
    rw [Finset.card_insert_of_notMem he]
    by_cases hreach : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v
    · rw [spanningComponentCount_insert_of_reachable F hreach]; omega
    · have hdrop := spanningComponentCount_insert_of_not_reachable F hreach; omega

end SpanningComponentCount

/-! ### 2. Chromatic-Polynomial Bridges and Evaluation -/

section ChromaticPolynomialBridges

variable {V : Type*} [Fintype V]

/-- Whitney's spanning-subgraph expansion of `PaperLib.Combinatorics.chromaticPolynomial` expressed
directly
in terms of `SimpleGraph.spanningComponentCount`. -/
theorem chromaticPolynomial_eq_sum_powerset (G : SimpleGraph V) [Fintype G.edgeSet] :
    (PaperLib.Combinatorics.chromaticPolynomial G) = ∑ F ∈ G.edgeFinset.powerset,
      (-1 : Polynomial ℤ) ^ F.card * Polynomial.X ^ spanningComponentCount F := by
  rw [chromaticPolynomial_eq_sum_powerset_edgeFinset]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [spanningComponentCount_def]

/-- Over any commutative ring `R`, evaluating `(PaperLib.Combinatorics.chromaticPolynomial G)` at
`(q : R)` yields the cast
of the proper `(Fin q)`-coloring count of `G`. -/
theorem aeval_natCast_chromaticPolynomial {R : Type*} [CommRing R] (G : SimpleGraph V) (q : ℕ) :
    Polynomial.aeval (q : R) (PaperLib.Combinatorics.chromaticPolynomial G) = (Fintype.card
      (G.Coloring (Fin q)) : R) := by
  have hq : (q : R) = algebraMap ℤ R (q : ℤ) := by simp
  rw [hq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    eval_chromaticPolynomial_natCast]
  simp

end ChromaticPolynomialBridges

/-! ### 3. Three-Vertex Evaluation and Separation Witnesses on `Fin 3` -/

section Witnesses

/-- Chromatic polynomial of the edgeless graph $\overline{K}_3$ on `Fin 3`. -/
theorem chromaticPolynomial_bot_fin_three :
    PaperLib.Combinatorics.chromaticPolynomial (⊥ : SimpleGraph (Fin 3)) = Polynomial.X ^ 3 := by
  rw [PaperLib.Combinatorics.chromaticPolynomial_bot, Fintype.card_fin]

/-- Non-tautology separation on the `[Nontrivial]` vertex type `Fin 3`: $P_{P_3}(X) =
X(X - 1)^2 \ne X(X - 1)(X - 2) = P_{K_3}(X)$, witnessed at $q = 2$ where $P_3$ is $2$-colorable
while $K_3$ is not. -/
theorem chromaticPolynomial_pathGraph_three_ne_top :
    PaperLib.Combinatorics.chromaticPolynomial (pathGraph 3) ≠
      PaperLib.Combinatorics.chromaticPolynomial (⊤ : SimpleGraph (Fin 3)) := by
  intro heq; have h2 := congrArg (Polynomial.eval (2 : ℤ)) heq
  rw [chromaticPolynomial_pathGraph_three, chromaticPolynomial_top_fin_three] at h2; norm_num at h2

/-- Separation between the edgeless graph and the path graph on the `[Nontrivial]` vertex type
`Fin 3`: $P_{\overline{K}_3}(X) = X^3 \ne X(X - 1)^2 = P_{P_3}(X)$. -/
theorem chromaticPolynomial_bot_fin_three_ne_pathGraph_three :
    PaperLib.Combinatorics.chromaticPolynomial (⊥ : SimpleGraph (Fin 3)) ≠
      PaperLib.Combinatorics.chromaticPolynomial (pathGraph 3) := by
  intro heq; have h1 := congrArg (Polynomial.eval (1 : ℤ)) heq
  rw [chromaticPolynomial_bot_fin_three, chromaticPolynomial_pathGraph_three] at h1; norm_num at h1

end Witnesses

end SimpleGraph
