module

public import PaperLib.Combinatorics.SimpleGraph.Tangle.EndsDirections
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import Mathlib.Combinatorics.Graph.Simple

import PaperLib.GroupTheory.GeometricGroupTheory.BabaiContraction

/-!
# Schreier Graphs, Combinatorial End Counts, and Ends of Group Pairs

This module develops combinatorial end counts of simple graphs and multigraphs, their exact
identification with inverse-limit and Halin--Diestel ends on locally finite preconnected graphs,
stabilization of finite end spaces, star-of-rays end counts, right-action and right-coset Schreier
graphs (both as edge-labelled `Graph` multigraphs and as `SimpleGraph`s), Scott's generating-set
invariance theorem for ends of group pairs `(Γ, H)`, and concrete witnesses (`K₂`, `ℤ`, `ℤ × ℤ`):

1. **Combinatorial end count**: `SimpleGraph.endCount`, `Graph.endCount`, isomorphism invariance,
   finiteness vanishing, and multigraph invariance under loops and parallel edges.
2. **Inverse-limit and ray ends**: universe-polymorphic surjectivity of evaluation on infinite
   complement components (`SimpleGraph.eval_end_surjective_infinite_componentCompl`), exact
   cardinality identity `SimpleGraph.endCount_eq_enatCard_end` and
   `SimpleGraph.endCount_eq_enatCard_graphEnd`, finite-end stabilization
   `SimpleGraph.exists_finset_end_bijective_infinite_componentCompl`, one-ended characterization
   `SimpleGraph.endCount_eq_one_iff_isOneEnded`, and the ray-decomposition formula
   `SimpleGraph.endCount_eq_of_ray_decomposition`.
3. **Schreier graphs**: edge-labelled multigraph `Graph.rightSchreier` and simple graph
   `SimpleGraph.rightSchreier` for a right group action `MulAction Γᵐᵒᵖ X`, canonical
   `toSimpleGraph` isomorphism, trivial-action invariance
   `SimpleGraph.rightSchreier_union_of_trivial`, local finiteness and connectedness, right-coset
   action on `Quotient (QuotientGroup.rightRel H)`, `Graph.cosetSchreier`,
   `SimpleGraph.cosetSchreier`, and isomorphism `SimpleGraph.cosetSchreierBotIsoRightCayley` onto
   `SimpleGraph.rightCayley`.
4. **Bounded-distance invariance and Scott's theorem**: `SimpleGraph.endEquivOfBoundedDist`,
   `SimpleGraph.endCount_eq_of_boundedDist`, `SimpleGraph.endCount_rightSchreier_eq_of_closure_eq`,
   `SimpleGraph.endCount_cosetSchreier_eq`, and `Group.pairEndCount` with
   `Group.pairEndCount_eq_endCount_cosetSchreier`.
5. **Concrete witnesses**: `SimpleGraph.endCount_completeGraph_fin2`,
   `SimpleGraph.endCount_hasse_int`, `SimpleGraph.endCount_rightCayley_int_singleton`,
   `Group.pairEndCount_int_bot`, `SimpleGraph.endCount_rightCayley_intProd`,
   `SimpleGraph.isOneEnded_rightCayley_intProd`, and `Group.pairEndCount_intProd_bot`.

## Main declarations

* `SimpleGraph.endCount`, `SimpleGraph.endCount_def`, `SimpleGraph.Iso.endCount_eq`,
  `SimpleGraph.endCount_eq_zero_of_finite`, `Graph.endCount`, `Graph.endCount_def`,
  `Graph.endCount_eq_of_toSimpleGraph_eq`.
* `SimpleGraph.endEval`, `SimpleGraph.eval_end_surjective_infinite_componentCompl`,
  `SimpleGraph.endCount_eq_enatCard_end`, `SimpleGraph.endCount_eq_enatCard_graphEnd`,
  `SimpleGraph.finite_end_iff_endCount_lt_top`, `SimpleGraph.one_le_endCount_of_infinite`,
  `SimpleGraph.endCount_eq_one_iff_isOneEnded`,
  `SimpleGraph.exists_finset_end_bijective_infinite_componentCompl`,
  `SimpleGraph.endCount_eq_of_ray_decomposition`.
* `Graph.rightSchreier`, `SimpleGraph.rightSchreier`, `Graph.rightSchreierToSimpleGraphIso`,
  `SimpleGraph.rightSchreier_union_inv`, `SimpleGraph.rightSchreier_union_of_trivial`,
  `SimpleGraph.locallyFiniteRightSchreier`, `SimpleGraph.connected_rightSchreier`,
  `QuotientGroup.instMulActionOpRightRel`, `QuotientGroup.instIsPretransitiveOpRightRel`,
  `Graph.cosetSchreier`, `SimpleGraph.cosetSchreier`,
  `SimpleGraph.cosetSchreierBotIsoRightCayley`.
* `SimpleGraph.endEquivOfBoundedDist`, `SimpleGraph.endCount_eq_of_boundedDist`,
  `SimpleGraph.endCount_rightSchreier_eq_of_closure_eq`, `SimpleGraph.endCount_cosetSchreier_eq`,
  `Group.pairEndCount`, `Group.pairEndCount_eq_endCount_cosetSchreier`.
* `SimpleGraph.endCount_completeGraph_fin2`, `SimpleGraph.endCount_hasse_int`,
  `SimpleGraph.endCount_rightCayley_int_singleton`, `Group.pairEndCount_int_bot`,
  `SimpleGraph.endCount_rightCayley_intProd`, `SimpleGraph.isOneEnded_rightCayley_intProd`,
  `Group.pairEndCount_intProd_bot`.
-/

public section

open scoped Pointwise

/-! ### 1. Combinatorial End Count of Simple Graphs and Multigraphs -/

namespace SimpleGraph

section EndCountBasic

variable {V W : Type*}

/-- The combinatorial end count $e(G) \in \mathbb{N}_\infty$ of a simple graph $G$, defined as the
supremum over all finite vertex subsets $K$ of the number of infinite connected components of
$G - K$. -/
@[expose] noncomputable def endCount (G : SimpleGraph V) : ℕ∞ :=
  ⨆ K : Finset V, ENat.card {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite}

/-- Definitional expansion of `SimpleGraph.endCount`. -/
lemma endCount_def (G : SimpleGraph V) :
    G.endCount =
      ⨆ K : Finset V, ENat.card {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite} := rfl

/-- Upper-bound characterization of `SimpleGraph.endCount`. -/
theorem endCount_le_iff {G : SimpleGraph V} {b : ℕ∞} :
    G.endCount ≤ b ↔
      ∀ K : Finset V,
        ENat.card {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite} ≤ b := by
  rw [endCount_def, iSup_le_iff]

/-- The number of infinite components outside any finite set $K$ bounds `SimpleGraph.endCount`
from below. -/
theorem card_infinite_componentCompl_le_endCount (G : SimpleGraph V) (K : Finset V) :
    ENat.card {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite} ≤ G.endCount :=
  le_iSup (fun K : Finset V ↦
    ENat.card {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite}) K

private def isoComponentComplEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (K : Set V) : G.ComponentCompl K ≃ H.ComponentCompl (e '' K) :=
  let eInd : G.induce Kᶜ ≃g H.induce (e '' K)ᶜ :=
    { toEquiv :=
        { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, fun ⟨_, hu, heq⟩ ↦ hv (e.injective heq ▸ hu)⟩
          invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩⟩
          left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
          right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
      map_rel_iff' := fun {_ _} ↦ e.map_rel_iff }
  eInd.connectedComponentEquiv

private lemma isoComponentComplEquiv_supp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (K : Set V) (C : G.ComponentCompl K) :
    ((isoComponentComplEquiv e K C : H.ComponentCompl (e '' K)) : Set W) = e '' (C : Set V) := by
  refine C.ind fun v hv ↦ ?_
  ext w
  constructor
  · rintro ⟨hw, hmk⟩
    refine ⟨e.symm w, ⟨fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩, ?_⟩,
      e.apply_symm_apply w⟩
    have hleft : isoComponentComplEquiv e K
        (G.componentComplMk (fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩)) =
        H.componentComplMk hw := by
      change ConnectedComponent.map _ (connectedComponentMk _ _) = connectedComponentMk _ _
      simp only [ConnectedComponent.map_mk]
      congr 1
      exact Subtype.ext (e.apply_symm_apply w)
    exact (isoComponentComplEquiv e K).injective (hleft.trans hmk)
  · rintro ⟨u, ⟨hu, hmk⟩, rfl⟩
    refine ⟨fun ⟨_, hx, heq⟩ ↦ hu (e.injective heq ▸ hx), ?_⟩
    exact congrArg (isoComponentComplEquiv e K) hmk

private lemma endCount_le_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.endCount ≤ H.endCount := by
  classical
  rw [endCount_def, endCount_def]
  refine iSup_le fun K ↦ ?_
  refine le_trans ?_ (le_iSup (fun L : Finset W ↦
    ENat.card {C : H.ComponentCompl (L : Set W) // (C : Set W).Infinite})
      (K.map e.toEquiv.toEmbedding))
  have hcoe : ((K.map e.toEquiv.toEmbedding : Finset W) : Set W) = e '' (K : Set V) := by
    ext w; simp [Finset.coe_map]
  refine le_of_eq (ENat.card_congr ?_)
  have heq : {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite} ≃
      {C : H.ComponentCompl (e '' (K : Set V)) // (C : Set W).Infinite} :=
    Equiv.subtypeEquiv (isoComponentComplEquiv e (K : Set V)) fun C ↦ by
      rw [isoComponentComplEquiv_supp e (K : Set V) C, Set.infinite_image_iff e.injective.injOn]
  exact heq.trans (Equiv.cast (by rw [hcoe]))

/-- Graph isomorphisms preserve `SimpleGraph.endCount`. -/
theorem Iso.endCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.endCount = H.endCount :=
  le_antisymm (endCount_le_of_iso e) (endCount_le_of_iso e.symm)

/-- Every simple graph on a finite vertex type has combinatorial end count `0`. -/
theorem endCount_eq_zero_of_finite [Finite V] (G : SimpleGraph V) : G.endCount = 0 := by
  rw [endCount_def]
  refine le_antisymm (iSup_le fun K ↦ ?_) bot_le
  have hempty : IsEmpty {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite} :=
    ⟨fun ⟨C, hinf⟩ ↦ hinf (Set.toFinite (C : Set V))⟩
  rw [(ENat.card_eq_zero_iff_empty _).mpr hempty]

end EndCountBasic

end SimpleGraph

namespace Graph

section MultigraphEndCount

variable {α β β' : Type*}

/-- The combinatorial end count of an undirected multigraph $M : \mathrm{Graph}\ \alpha\ \beta$,
defined as the combinatorial end count of its underlying simple graph `M.toSimpleGraph`. -/
@[expose] noncomputable def endCount (M : Graph α β) : ℕ∞ :=
  M.toSimpleGraph.endCount

/-- Definitional expansion of `Graph.endCount`. -/
lemma endCount_def (M : Graph α β) : M.endCount = M.toSimpleGraph.endCount := rfl

/-- Adding or removing loops and changing parallel edge multiplicities without altering the
underlying simple graph preserves `Graph.endCount`. -/
theorem endCount_eq_of_toSimpleGraph_eq {M₁ : Graph α β} {M₂ : Graph α β'}
    (hV : V(M₁) = V(M₂))
    (hadj : ∀ u v : α, u ∈ V(M₁) → v ∈ V(M₁) → u ≠ v → (M₁.Adj u v ↔ M₂.Adj u v)) :
    M₁.endCount = M₂.endCount := by
  let f : V(M₁) ≃ V(M₂) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hV ▸ hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, hV.symm ▸ hx⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e : M₁.toSimpleGraph ≃g M₂.toSimpleGraph :=
    { toEquiv := f
      map_rel_iff' := fun {u v} ↦ by
        change (f u ≠ f v ∧ M₂.Adj u.val v.val) ↔ (u ≠ v ∧ M₁.Adj u.val v.val)
        by_cases huv : u = v
        · subst huv; simp
        · simp [f.injective.ne_iff, huv, hadj u.val v.val u.property v.property
            (Subtype.coe_ne_coe.mpr huv)] }
  exact e.endCount_eq

/-- For any simple graph $G$, `Graph.ofSimpleGraph G` has the same combinatorial end count as
$G$. -/
@[simp] theorem endCount_ofSimpleGraph (G : SimpleGraph α) :
    (Graph.ofSimpleGraph G).endCount = G.endCount :=
  (Graph.toSimpleGraphOfSimpleGraphIso G).endCount_eq

end MultigraphEndCount

end Graph

/-! ### 2. Inverse-Limit Ends, Stabilization, and Ray Decompositions -/

namespace SimpleGraph

section EndsCardinality

universe u

variable {V : Type u}

/-- Evaluation map sending an inverse-limit end `e : G.end` to its infinite connected component
outside a finite vertex set $K$. -/
@[expose] def endEval (G : SimpleGraph V) (K : Finset V) (e : G.end) :
    {C : G.ComponentCompl (K : Set V) // (C : Set V).Infinite} :=
  ⟨«end».component e K, «end».component_infinite e K⟩

/-- Definitional expansion of `SimpleGraph.endEval`. -/
lemma endEval_def (G : SimpleGraph V) (K : Finset V) (e : G.end) :
    G.endEval K e = ⟨«end».component e K, «end».component_infinite e K⟩ := rfl

@[simp, grind =] lemma endEval_coe (G : SimpleGraph V) (K : Finset V) (e : G.end) :
    ((G.endEval K e : G.ComponentCompl (K : Set V))) = «end».component e K := rfl

/-- On a locally finite preconnected simple graph $G$ (at arbitrary universe `Type u`), every
infinite component of $G - K$ is attained by at least one inverse-limit end `e : G.end`. -/
theorem eval_end_surjective_infinite_componentCompl (G : SimpleGraph V) [LocallyFinite G]
    [Fact G.Preconnected] (K : Finset V) :
    Function.Surjective (G.endEval K) := by
  rintro ⟨C, hC⟩
  let F := G.componentComplFunctor
  have hfin : ∀ j : (Finset V)ᵒᵖ, Finite (F.obj j) := fun j ↦ G.componentCompl_finite j.unop
  have hML : F.IsMittagLeffler := CategoryTheory.Functor.isMittagLeffler_of_exists_finite_range F
    fun j ↦ ⟨j, CategoryTheory.CategoryStruct.id j, Set.toFinite _⟩
  have hInfV : Infinite V := Set.infinite_univ_iff.mp (hC.mono (Set.subset_univ _))
  have hneF : ∀ j : (Finset V)ᵒᵖ, Nonempty (F.obj j) :=
    fun j ↦ G.componentCompl_nonempty_of_infinite j.unop
  have hneEv : ∀ j : (Finset V)ᵒᵖ, Nonempty (F.toEventualRanges.obj j) :=
    fun j ↦ F.toEventualRanges_nonempty hML j
  have hsur : ∀ ⦃i j : (Finset V)ᵒᵖ⦄ (f : i ⟶ j),
      Function.Surjective (F.toEventualRanges.map f) :=
    fun _ _ f ↦ F.surjective_toEventualRanges hML f
  have hC_ev : C ∈ F.eventualRange (Opposite.op K) :=
    (G.infinite_iff_in_eventualRange C).mp hC
  obtain ⟨s, hs⟩ :=
    F.toEventualRanges.eval_section_surjective_of_surjective hsur (Opposite.op K) ⟨C, hC_ev⟩
  refine ⟨F.toEventualRangesSectionsEquiv s, Subtype.ext ?_⟩
  change (s.val (Opposite.op K)).val = C
  exact congrArg Subtype.val hs

/-- Any finite family of inverse-limit ends is separated by a single finite vertex set $K_0$. -/
private lemma exists_finset_injOn_endEval (G : SimpleGraph V) (ι : Finset G.end) (K : Finset V) :
    ∃ K₀ : Finset V, K ⊆ K₀ ∧ Set.InjOn (G.endEval K₀) (ι : Set G.end) := by
  classical
  have hsep : ∀ p : G.end × G.end, p.1 ≠ p.2 →
      ∃ L : Finset V, «end».component p.1 L ≠ «end».component p.2 L := by
    rintro ⟨e₁, e₂⟩ hne
    by_contra hall
    push Not at hall
    exact hne («end».ext hall)
  let sep : G.end × G.end → Finset V := fun p ↦ if h : p.1 ≠ p.2 then (hsep p h).choose else ∅
  let K₀ : Finset V := K ∪ (ι ×ˢ ι).biUnion sep
  refine ⟨K₀, Finset.subset_union_left, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  by_contra hne
  have hsub : (hsep (e₁, e₂) hne).choose ⊆ K₀ := by
    have h1 : sep (e₁, e₂) ⊆ (ι ×ˢ ι).biUnion sep :=
      Finset.subset_biUnion_of_mem sep (Finset.mem_product.mpr ⟨he₁, he₂⟩)
    have h2 : sep (e₁, e₂) = (hsep (e₁, e₂) hne).choose := by simp [sep, hne]
    exact (h2 ▸ h1).trans Finset.subset_union_right
  have hcomp : «end».component e₁ K₀ = «end».component e₂ K₀ := congrArg Subtype.val heq
  have hhom := congrArg (ComponentCompl.hom (Finset.coe_subset.mpr hsub)) hcomp
  rw [«end».hom_component e₁ hsub, «end».hom_component e₂ hsub] at hhom
  exact (hsep (e₁, e₂) hne).choose_spec hhom

/-- On a locally finite preconnected simple graph $G$, the combinatorial end count `G.endCount`
equals `ENat.card G.end`. -/
theorem endCount_eq_enatCard_end (G : SimpleGraph V) [LocallyFinite G] [Fact G.Preconnected] :
    G.endCount = ENat.card G.end := by
  classical
  apply le_antisymm
  · rw [endCount_le_iff]
    intro K
    have hsur := eval_end_surjective_infinite_componentCompl G K
    exact ENat.card_le_card_of_injective
      (Function.surjective_iff_hasRightInverse.mp hsur |>.choose_spec.injective)
  · by_cases hfin : Finite G.end
    · let : Fintype G.end := Fintype.ofFinite G.end
      obtain ⟨K₀, -, hinjOn⟩ := exists_finset_injOn_endEval G Finset.univ ∅
      have hinj : Function.Injective (G.endEval K₀) :=
        fun e₁ e₂ h ↦ hinjOn (Finset.mem_univ e₁) (Finset.mem_univ e₂) h
      exact (ENat.card_le_card_of_injective hinj).trans
        (card_infinite_componentCompl_le_endCount G K₀)
    · have hinf : Infinite G.end := not_finite_iff_infinite.mp hfin
      rw [ENat.card_eq_top_of_infinite, top_le_iff, eq_top_iff]
      refine le_of_forall_lt fun c hc ↦ ?_
      lift c to ℕ using hc.ne_top
      have hnc : (c : ℕ∞) < (c + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self c
      refine lt_of_lt_of_le hnc ?_
      obtain ⟨ι, hι⟩ := Infinite.exists_subset_card_eq G.end (c + 1)
      obtain ⟨K₀, -, hinjOn⟩ := exists_finset_injOn_endEval G ι ∅
      have hinj : Function.Injective (fun x : ι ↦ G.endEval K₀ x.val) :=
        fun x y h ↦ Subtype.ext (hinjOn x.property y.property h)
      calc ((c + 1 : ℕ) : ℕ∞) = (Fintype.card ι : ℕ∞) := by rw [Fintype.card_coe, hι]
        _ = ENat.card ι := (ENat.card_eq_coe_fintype_card).symm
        _ ≤ ENat.card {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} :=
          ENat.card_le_card_of_injective hinj
        _ ≤ G.endCount := card_infinite_componentCompl_le_endCount G K₀

/-- On a locally finite preconnected simple graph $G$, `G.endCount` equals the cardinality of
Halin--Diestel combinatorial graph ends `ENat.card G.GraphEnd`. -/
theorem endCount_eq_enatCard_graphEnd (G : SimpleGraph V) [LocallyFinite G]
    [Fact G.Preconnected] : G.endCount = ENat.card G.GraphEnd := by
  rw [endCount_eq_enatCard_end, ENat.card_congr G.graphEndEquivEnd.symm]

/-- On a locally finite preconnected simple graph $G$, finiteness of `G.end` is equivalent to
`G.endCount < ⊤`. -/
theorem finite_end_iff_endCount_lt_top (G : SimpleGraph V) [LocallyFinite G]
    [Fact G.Preconnected] : Finite G.end ↔ G.endCount < ⊤ := by
  rw [endCount_eq_enatCard_end, ENat.card_lt_top]

/-- Every infinite preconnected simple graph has `1 ≤ G.endCount`. -/
theorem one_le_endCount_of_infinite (G : SimpleGraph V) [Fact G.Preconnected] [Infinite V] :
    1 ≤ G.endCount := by
  obtain ⟨C⟩ := G.componentCompl_nonempty_of_infinite ∅
  have hCinf : (C : Set V).Infinite := by
    have huniv : (C : Set V) = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      obtain ⟨w, hw⟩ := C.nonempty
      obtain ⟨p⟩ := (Fact.out : G.Preconnected) w v
      exact ComponentCompl.mem_of_walk_avoiding hw p (fun _ _ ↦ by simp)
    rw [huniv]
    exact Set.infinite_univ
  have hne : Nonempty {D : G.ComponentCompl ((∅ : Finset V) : Set V) // (D : Set V).Infinite} :=
    ⟨⟨C, hCinf⟩⟩
  exact ((ENat.one_le_card_iff_nonempty _).mpr hne).trans
    (card_infinite_componentCompl_le_endCount G ∅)

/-- A locally finite preconnected simple graph has `G.endCount = 1` iff it is one-ended
(`SimpleGraph.IsOneEnded G`). -/
theorem endCount_eq_one_iff_isOneEnded (G : SimpleGraph V) [LocallyFinite G]
    [Fact G.Preconnected] : G.endCount = 1 ↔ G.IsOneEnded := by
  rw [endCount_eq_enatCard_graphEnd, ENat.card_eq_one_iff_unique, isOneEnded_iff]

/-- **Finite-end stabilization theorem**: if a locally finite preconnected simple graph $G$ has
finitely many ends (`Finite G.end`), then every finite vertex subset $K$ enlarges to a finite
subset $K_0 \supseteq K$ such that `G.endEval K₀` is a bijection between `G.end` and the infinite
components of $G - K_0$. In particular, every component of $G - K_0$ is either finite or equal to
`«end».component e K₀` for a unique end `e : G.end`. -/
theorem exists_finset_end_bijective_infinite_componentCompl (G : SimpleGraph V) [LocallyFinite G]
    [Fact G.Preconnected] [Finite G.end] (K : Finset V) :
    ∃ K₀ : Finset V, K ⊆ K₀ ∧ Function.Bijective (G.endEval K₀) ∧
      ∀ C : G.ComponentCompl (K₀ : Set V),
        (C : Set V).Finite ∨ ∃! e : G.end, «end».component e K₀ = C := by
  classical
  let : Fintype G.end := Fintype.ofFinite G.end
  obtain ⟨K₀, hKK₀, hinjOn⟩ := exists_finset_injOn_endEval G Finset.univ K
  have hbij : Function.Bijective (G.endEval K₀) :=
    ⟨fun e₁ e₂ h ↦ hinjOn (Finset.mem_univ e₁) (Finset.mem_univ e₂) h,
      eval_end_surjective_infinite_componentCompl G K₀⟩
  refine ⟨K₀, hKK₀, hbij, fun C ↦ ?_⟩
  by_cases hC : (C : Set V).Finite
  · exact Or.inl hC
  · right
    obtain ⟨e, he⟩ := hbij.2 ⟨C, hC⟩
    refine ⟨e, congrArg Subtype.val he, fun e' he' ↦ ?_⟩
    exact hbij.1 (Subtype.ext (he'.trans (congrArg Subtype.val he).symm))

/-- **Star-of-rays end count theorem**: if $G$ is locally finite and preconnected, $K_0 \subseteq V$
is finite, and $\{r_i\}_{i \in I}$ is a family of rays indexed by a finite type $I$ whose ranges
are pairwise disjoint, partition $V \setminus K_0$, and have no edges between distinct rays, then
`G.endCount = Fintype.card I`. -/
theorem endCount_eq_of_ray_decomposition (G : SimpleGraph V) [LocallyFinite G]
    [Fact G.Preconnected] {I : Type*} [Fintype I] (K₀ : Finset V) (r : I → G.Ray)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (r i).val) (Set.range (r j).val))
    (hpart : (K₀ : Set V)ᶜ = ⋃ i : I, Set.range (r i).val)
    (hnoedge : ∀ i j : I, i ≠ j →
        ∀ u ∈ Set.range (r i).val, ∀ v ∈ Set.range (r j).val, ¬ G.Adj u v) :
    G.endCount = Fintype.card I := by
  classical
  have hr_notK₀ : ∀ (i : I) (n : ℕ), (r i).val n ∉ (K₀ : Set V) := fun i n hmem ↦
    (hpart ▸ Set.mem_iUnion.mpr ⟨i, n, rfl⟩ : (r i).val n ∈ (K₀ : Set V)ᶜ) hmem
  have hrange_eq_comp : ∀ i : I,
      (((r i).endComponent K₀.finite_toSet : G.ComponentCompl (K₀ : Set V)) : Set V) =
        Set.range (r i).val := by
    intro i
    have hback : ∀ d m : ℕ, (r i).val (m + d) ∈ (r i).endComponent K₀.finite_toSet →
        (r i).val m ∈ (r i).endComponent K₀.finite_toSet := by
      intro d
      induction d with
      | zero => intro m hm; simpa using hm
      | succ d ih =>
        intro m hm
        have h1 : (r i).val (m + 1) ∈ (r i).endComponent K₀.finite_toSet :=
          ih (m + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hm)
        exact ComponentCompl.mem_of_adj ((r i).val (m + 1)) ((r i).val m) h1 (hr_notK₀ i m)
          ((r i).adj m).symm
    have hall_mem : ∀ n : ℕ, (r i).val n ∈ (r i).endComponent K₀.finite_toSet := by
      obtain ⟨N, hN⟩ := (r i).eventually_mem_endComponent K₀.finite_toSet
      have h0 : (r i).val 0 ∈ (r i).endComponent K₀.finite_toSet :=
        hback N 0 (by simpa using hN N le_rfl)
      intro n
      induction n with
      | zero => exact h0
      | succ k ih =>
        exact ComponentCompl.mem_of_adj ((r i).val k) ((r i).val (k + 1)) ih (hr_notK₀ i (k + 1))
          ((r i).adj k)
    ext v
    constructor
    · intro hv
      have hv_compl : v ∈ (K₀ : Set V)ᶜ := ((r i).endComponent K₀.finite_toSet).notMem_of_mem hv
      rw [hpart, Set.mem_iUnion] at hv_compl
      obtain ⟨j, hj⟩ := hv_compl
      by_cases hij : j = i
      · exact hij ▸ hj
      · exfalso
        obtain ⟨p, hp⟩ := ((r i).endComponent K₀.finite_toSet).exists_walk_mem (hall_mem 0) hv
        obtain ⟨e, he_darts, he_fst, he_snd⟩ :=
            p.exists_boundary_dart (Set.range (r i).val) ⟨0, rfl⟩
          (fun hvi ↦ Set.disjoint_left.mp (hdisj hij) hj hvi)
        have he_snd_compl : e.snd ∈ (K₀ : Set V)ᶜ :=
          ((r i).endComponent K₀.finite_toSet).notMem_of_mem
            (hp e.snd (p.dart_snd_mem_support_of_mem_darts he_darts))
        rw [hpart, Set.mem_iUnion] at he_snd_compl
        obtain ⟨k, hk⟩ := he_snd_compl
        exact hnoedge i k (fun h ↦ he_snd (h ▸ hk)) e.fst he_fst e.snd hk e.adj
    · rintro ⟨n, rfl⟩
      exact hall_mem n
  have hbij : Function.Bijective (fun i : I ↦ (r i).toEnd) := by
    constructor
    · intro i j hij
      have hcomp := congrArg (fun ω : G.GraphEnd ↦ (ω.endComponent K₀.finite_toSet : Set V)) hij
      simp only [GraphEnd.endComponent_toEnd, hrange_eq_comp] at hcomp
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) ⟨0, rfl⟩ (hcomp ▸ ⟨0, rfl⟩)
    · intro ω
      obtain ⟨v, hv⟩ := (ω.endComponent K₀.finite_toSet).nonempty
      have hv_compl : v ∈ (K₀ : Set V)ᶜ := (ω.endComponent K₀.finite_toSet).notMem_of_mem hv
      rw [hpart, Set.mem_iUnion] at hv_compl
      obtain ⟨i, hi⟩ := hv_compl
      refine ⟨i, GraphEnd.toEnd_injective («end».ext fun X ↦ ?_)⟩
      have hω_K₀ : ω.endComponent K₀.finite_toSet = (r i).endComponent K₀.finite_toSet :=
        ComponentCompl.pairwise_disjoint.eq
          (Set.not_disjoint_iff.mpr ⟨v, hv, (hrange_eq_comp i).symm ▸ hi⟩)
      let M : Finset V := K₀ ∪ X
      have hω_M_sub : («end».component ω.toEnd M : Set V) ⊆ Set.range (r i).val := by
        rw [← hrange_eq_comp i, ← hω_K₀, ← GraphEnd.toEnd_component]
        exact «end».component_subset_of_subset ω.toEnd Finset.subset_union_left
      obtain ⟨N, hN⟩ := (r i).eventually_mem_endComponent M.finite_toSet
      have htail_cofin :
          (Set.range (r i).val \ («end».component (r i).toEnd.toEnd M : Set V)).Finite := by
        refine ((Finset.range N).finite_toSet.image (r i).val).subset ?_
        rintro _ ⟨⟨n, rfl⟩, hnot⟩
        refine ⟨n, ?_, rfl⟩
        by_contra hge
        simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hge
        exact hnot (hN n hge)
      have hω_inf : («end».component ω.toEnd M : Set V).Infinite :=
        «end».component_infinite ω.toEnd M
      have hnot_sub : ¬ («end».component ω.toEnd M : Set V) ⊆
          Set.range (r i).val \ («end».component (r i).toEnd.toEnd M : Set V) :=
        fun hsub ↦ hω_inf (htail_cofin.subset hsub)
      obtain ⟨x, hxω, hx_not⟩ := Set.not_subset.mp hnot_sub
      have hxr : x ∈ «end».component (r i).toEnd.toEnd M := by
        by_contra hnot
        exact hx_not ⟨hω_M_sub hxω, hnot⟩
      have hM_eq : «end».component (r i).toEnd.toEnd M = «end».component ω.toEnd M :=
        ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨x, hxr, hxω⟩)
      rw [← «end».hom_component (r i).toEnd.toEnd (X := X) (Y := M) Finset.subset_union_right,
        ← «end».hom_component ω.toEnd (X := X) (Y := M) Finset.subset_union_right, hM_eq]
  rw [endCount_eq_enatCard_graphEnd, ← ENat.card_congr (Equiv.ofBijective _ hbij),
    ENat.card_eq_coe_fintype_card]

end EndsCardinality

end SimpleGraph

/-! ### 3. Right-Action and Right-Coset Schreier Graphs -/

namespace Graph

section RightSchreierMultigraph

variable (Γ : Type*) [Group Γ] {X : Type*} [MulAction Γᵐᵒᵖ X]

/-- The edge-labelled Schreier multigraph of a right group action (`MulAction Γᵐᵒᵖ X`) with
respect to a subset $S \subseteq \Gamma$: vertices are $X$, edges are $X \times S$, and edge
$(x, s)$ links $x$ and $x \cdot s$ (allowing loops and parallel edges). -/
@[expose] def rightSchreier (S : Set Γ) : Graph X (X × S) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    (x = e.1 ∧ y = MulOpposite.op (e.2 : Γ) • e.1) ∨
      (x = MulOpposite.op (e.2 : Γ) • e.1 ∧ y = e.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨e.1, MulOpposite.op (e.2 : Γ) • e.1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Vertex set of `Graph.rightSchreier Γ S` is `Set.univ`. -/
@[simp] lemma vertexSet_rightSchreier (S : Set Γ) :
    V(rightSchreier Γ (X := X) S) = Set.univ := rfl

/-- Incidence characterization in `Graph.rightSchreier Γ S`. -/
@[simp, grind =] lemma rightSchreier_isLink {S : Set Γ} {e : X × S} {x y : X} :
    (rightSchreier Γ S).IsLink e x y ↔
      (x = e.1 ∧ y = MulOpposite.op (e.2 : Γ) • e.1) ∨
        (x = MulOpposite.op (e.2 : Γ) • e.1 ∧ y = e.1) := Iff.rfl

/-- Adjacency characterization in `Graph.rightSchreier Γ S`. -/
lemma rightSchreier_adj_iff {S : Set Γ} {x y : X} :
    (rightSchreier Γ S).Adj x y ↔
      ∃ s ∈ S, y = MulOpposite.op s • x ∨ x = MulOpposite.op s • y := by
  constructor
  · rintro ⟨⟨z, ⟨s, hs⟩⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨s, hs, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr rfl⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact ⟨⟨x, ⟨s, hs⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨y, ⟨s, hs⟩⟩, Or.inr ⟨rfl, rfl⟩⟩

end RightSchreierMultigraph

end Graph

namespace SimpleGraph

section RightSchreierSimple

variable (Γ : Type*) [Group Γ] {X : Type*} [MulAction Γᵐᵒᵖ X]

/-- The simple Schreier graph $\mathrm{Sch}(X, \Gamma, S)$ of a right group action
(`MulAction Γᵐᵒᵖ X`) with respect to $S \subseteq \Gamma$: vertices $x, y \in X$ are adjacent iff
$x \neq y$ and there exists $s \in S$ such that $y = x \cdot s$ or $x = y \cdot s$. -/
@[expose] def rightSchreier (S : Set Γ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ s ∈ S, y = MulOpposite.op s • x ∨ x = MulOpposite.op s • y
  symm := ⟨fun _ _ ⟨hne, s, hs, h⟩ ↦ ⟨hne.symm, s, hs, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `SimpleGraph.rightSchreier Γ S`. -/
@[simp, grind =] lemma rightSchreier_adj {S : Set Γ} {x y : X} :
    (rightSchreier Γ S).Adj x y ↔
      x ≠ y ∧ ∃ s ∈ S, y = MulOpposite.op s • x ∨ x = MulOpposite.op s • y := Iff.rfl

/-- Pointwise inversion leaves `SimpleGraph.rightSchreier` unchanged. -/
@[simp] theorem rightSchreier_inv (S : Set Γ) :
    rightSchreier Γ (X := X) S⁻¹ = rightSchreier Γ S := by
  ext x y
  simp only [rightSchreier_adj, Set.mem_inv]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨s, hs, h | h⟩
    · refine ⟨s⁻¹, hs, Or.inr ?_⟩
      rw [h, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
    · refine ⟨s⁻¹, hs, Or.inl ?_⟩
      rw [h, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
  · rintro ⟨s, hs, h | h⟩
    · refine ⟨s⁻¹, by simpa using hs, Or.inr ?_⟩
      rw [h, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
    · refine ⟨s⁻¹, by simpa using hs, Or.inl ?_⟩
      rw [h, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]

/-- Symmetrizing $S$ to $S \cup S^{-1}$ leaves `SimpleGraph.rightSchreier` unchanged. -/
@[simp] theorem rightSchreier_union_inv (S : Set Γ) :
    rightSchreier Γ (X := X) (S ∪ S⁻¹) = rightSchreier Γ S := by
  ext x y
  simp only [rightSchreier_adj, Set.mem_union, Set.mem_inv]
  refine and_congr_right' ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, Or.inl hs, h⟩⟩
  rintro ⟨s, hs | hs, h⟩
  · exact ⟨s, hs, h⟩
  · rcases h with h | h
    · refine ⟨s⁻¹, hs, Or.inr ?_⟩
      rw [h, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
    · refine ⟨s⁻¹, hs, Or.inl ?_⟩
      rw [h, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]

/-- Adding elements $T \subseteq \Gamma$ that act trivially on every vertex of $X$ leaves
`SimpleGraph.rightSchreier` unchanged. -/
theorem rightSchreier_union_of_trivial {S T : Set Γ}
    (hT : ∀ t ∈ T, ∀ x : X, MulOpposite.op t • x = x) :
    rightSchreier Γ (X := X) (S ∪ T) = rightSchreier Γ S := by
  ext x y
  simp only [rightSchreier_adj, Set.mem_union]
  refine and_congr_right fun hne ↦ ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, Or.inl hs, h⟩⟩
  rintro ⟨s, hs | hs, h | h⟩
  · exact ⟨s, hs, Or.inl h⟩
  · exact ⟨s, hs, Or.inr h⟩
  · rw [hT s hs x] at h; exact absurd h.symm hne
  · rw [hT s hs y] at h; exact absurd h hne

/-- When $S \subseteq \Gamma$ is finite, every neighbor set in `SimpleGraph.rightSchreier Γ S` is
finite. -/
theorem finite_neighborSet_rightSchreier {S : Set Γ} (hFin : S.Finite) (x : X) :
    ((rightSchreier Γ S).neighborSet x).Finite := by
  refine ((hFin.image fun s ↦ MulOpposite.op s • x).union
      (hFin.image fun s ↦ MulOpposite.op s⁻¹ • x)).subset fun y hy ↦ ?_
  rcases (rightSchreier_adj Γ).mp hy with ⟨_, s, hs, h | h⟩
  · exact Or.inl ⟨s, hs, h.symm⟩
  · refine Or.inr ⟨s, hs, ?_⟩
    dsimp only
    rw [h, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]

/-- When $S \subseteq \Gamma$ is finite, `SimpleGraph.rightSchreier Γ S` is locally finite. -/
@[expose, instance_reducible]
noncomputable def locallyFiniteRightSchreier {S : Set Γ} (hFin : S.Finite) :
    (rightSchreier Γ (X := X) S).LocallyFinite :=
  fun x ↦ (finite_neighborSet_rightSchreier Γ hFin x).fintype

private lemma reachable_rightSchreier_of_mem_closure {S : Set Γ} {g : Γ}
    (hg : g ∈ Subgroup.closure S) :
    ∀ x : X, (rightSchreier Γ S).Reachable x (MulOpposite.op g • x) := by
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∀ x : X, (rightSchreier Γ S).Reachable x (MulOpposite.op g • x))
    ?_ ?_ ?_ ?_ hg
  · intro s hs x
    by_cases h : x = MulOpposite.op s • x
    · rw [← h]
    · exact Adj.reachable ((rightSchreier_adj Γ).mpr ⟨h, s, hs, Or.inl rfl⟩)
  · intro x
    simp
  · intro a b _ _ iha ihb x
    have hmul : MulOpposite.op (a * b) • x = MulOpposite.op b • (MulOpposite.op a • x) := by
      rw [← mul_smul, ← MulOpposite.op_mul]
    rw [hmul]
    exact (iha x).trans (ihb (MulOpposite.op a • x))
  · intro a _ iha x
    have hinv : MulOpposite.op a • (MulOpposite.op a⁻¹ • x) = x := by
      rw [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul]
    exact (hinv ▸ iha (MulOpposite.op a⁻¹ • x)).symm

/-- If $\langle S \rangle = \Gamma$ and the right action on $X$ is pretransitive, then
`SimpleGraph.rightSchreier Γ S` is preconnected. -/
theorem preconnected_rightSchreier {S : Set Γ} (hGen : Subgroup.closure S = ⊤)
    [MulAction.IsPretransitive Γᵐᵒᵖ X] :
    (rightSchreier Γ (X := X) S).Preconnected := by
  intro x y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γᵐᵒᵖ x y
  have hg : g.unop ∈ Subgroup.closure S := by rw [hGen]; trivial
  simpa using reachable_rightSchreier_of_mem_closure Γ hg x

/-- If $\langle S \rangle = \Gamma$, the right action on $X$ is pretransitive, and $X$ is nonempty,
then `SimpleGraph.rightSchreier Γ S` is connected. -/
theorem connected_rightSchreier {S : Set Γ} (hGen : Subgroup.closure S = ⊤)
    [MulAction.IsPretransitive Γᵐᵒᵖ X] [Nonempty X] :
    (rightSchreier Γ (X := X) S).Connected :=
  ⟨preconnected_rightSchreier Γ hGen⟩

end RightSchreierSimple

end SimpleGraph

namespace Graph

/-- Canonical graph isomorphism between the underlying simple graph of `Graph.rightSchreier Γ S`
and `SimpleGraph.rightSchreier Γ S`. -/
@[expose] def rightSchreierToSimpleGraphIso (Γ : Type*) [Group Γ] {X : Type*} [MulAction Γᵐᵒᵖ X]
    (S : Set Γ) : (Graph.rightSchreier Γ (X := X) S).toSimpleGraph ≃g
      SimpleGraph.rightSchreier Γ (X := X) S where
  toEquiv := Equiv.Set.univ X
  map_rel_iff' {u v} := by
    change (SimpleGraph.rightSchreier Γ S).Adj u.val v.val ↔
      u ≠ v ∧ (Graph.rightSchreier Γ S).Adj u.val v.val
    rw [SimpleGraph.rightSchreier_adj, Graph.rightSchreier_adj_iff, Subtype.coe_ne_coe]

@[grind =] lemma rightSchreierToSimpleGraphIso_apply (Γ : Type*) [Group Γ] {X : Type*}
    [MulAction Γᵐᵒᵖ X] (S : Set Γ) (x : V(Graph.rightSchreier Γ (X := X) S)) :
    rightSchreierToSimpleGraphIso Γ S x = x.val := rfl

/-- The multigraph Schreier graph and simple Schreier graph have identical combinatorial end
counts. -/
@[simp] theorem endCount_rightSchreier (Γ : Type*) [Group Γ] {X : Type*} [MulAction Γᵐᵒᵖ X]
    (S : Set Γ) :
    (Graph.rightSchreier Γ (X := X) S).endCount =
      (SimpleGraph.rightSchreier Γ (X := X) S).endCount :=
  (rightSchreierToSimpleGraphIso Γ S).endCount_eq

end Graph

namespace QuotientGroup

section RightCosetAction

variable {Γ : Type*} [Group Γ] (H : Subgroup Γ)

/-- The canonical right action of $\Gamma$ (via `Γᵐᵒᵖ`) on the right-coset space
`Quotient (QuotientGroup.rightRel H)` given by $(H g) \cdot \gamma = H (g \gamma)$. -/
instance instMulActionOpRightRel :
    MulAction Γᵐᵒᵖ (Quotient (QuotientGroup.rightRel H)) where
  smul g := Quotient.map' (fun x ↦ x * g.unop) fun x y hxy ↦ by
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    simpa [mul_assoc] using hxy
  one_smul q := Quotient.inductionOn q fun x ↦ by
    change Quotient.mk (QuotientGroup.rightRel H) (x * 1) = Quotient.mk _ x
    rw [mul_one]
  mul_smul g₁ g₂ q := Quotient.inductionOn q fun x ↦ by
    change Quotient.mk (QuotientGroup.rightRel H) (x * (g₁ * g₂).unop) =
      Quotient.mk _ ((x * g₂.unop) * g₁.unop)
    rw [MulOpposite.unop_mul, mul_assoc]

/-- Action formula $(H g) \cdot s = H (g s)$ on `Quotient (QuotientGroup.rightRel H)`. -/
@[simp] lemma op_smul_mk_rightRel (g s : Γ) :
    MulOpposite.op s • Quotient.mk (QuotientGroup.rightRel H) g =
      Quotient.mk (QuotientGroup.rightRel H) (g * s) := rfl

/-- The right action of $\Gamma$ on right cosets $H \backslash \Gamma$ is transitive. -/
instance instIsPretransitiveOpRightRel :
    MulAction.IsPretransitive Γᵐᵒᵖ (Quotient (QuotientGroup.rightRel H)) where
  exists_smul_eq q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ ↦
    ⟨MulOpposite.op (g₁⁻¹ * g₂), by
      change Quotient.mk (QuotientGroup.rightRel H) (g₁ * (g₁⁻¹ * g₂)) = Quotient.mk _ g₂
      rw [mul_inv_cancel_left]⟩

/-- The right-coset space `Quotient (QuotientGroup.rightRel H)` is nonempty. -/
instance instNonemptyRightRel : Nonempty (Quotient (QuotientGroup.rightRel H)) :=
  ⟨Quotient.mk (QuotientGroup.rightRel H) 1⟩

end RightCosetAction

end QuotientGroup

namespace Graph

/-- The edge-labelled right-coset Schreier multigraph $\mathrm{Sch}_{\mathrm{mul}}(\Gamma, H, S)$
on $H \backslash \Gamma$. -/
@[expose] def cosetSchreier {Γ : Type*} [Group Γ] (H : Subgroup Γ) (S : Set Γ) :
    Graph (Quotient (QuotientGroup.rightRel H))
      (Quotient (QuotientGroup.rightRel H) × S) :=
  Graph.rightSchreier Γ S

/-- Definitional expansion of `Graph.cosetSchreier`. -/
lemma cosetSchreier_def {Γ : Type*} [Group Γ] (H : Subgroup Γ) (S : Set Γ) :
    Graph.cosetSchreier H S = Graph.rightSchreier Γ (X := Quotient (QuotientGroup.rightRel H)) S :=
  rfl

end Graph

namespace SimpleGraph

section CosetSchreier

variable {Γ : Type*} [Group Γ]

/-- The simple right-coset Schreier graph $\mathrm{Sch}(\Gamma, H, S)$ on
`Quotient (QuotientGroup.rightRel H)` where $[g]$ and $[g s]$ are adjacent for $s \in S$. -/
@[expose] def cosetSchreier (H : Subgroup Γ) (S : Set Γ) :
    SimpleGraph (Quotient (QuotientGroup.rightRel H)) :=
  SimpleGraph.rightSchreier Γ S

/-- Definitional expansion of `SimpleGraph.cosetSchreier`. -/
lemma cosetSchreier_def (H : Subgroup Γ) (S : Set Γ) :
    cosetSchreier H S = SimpleGraph.rightSchreier Γ (X := Quotient (QuotientGroup.rightRel H)) S :=
  rfl

/-- Adjacency characterization in `SimpleGraph.cosetSchreier H S`. -/
@[simp, grind =] lemma cosetSchreier_adj (H : Subgroup Γ) (S : Set Γ)
    {q₁ q₂ : Quotient (QuotientGroup.rightRel H)} :
    (cosetSchreier H S).Adj q₁ q₂ ↔
      q₁ ≠ q₂ ∧ ∃ s ∈ S, q₂ = MulOpposite.op s • q₁ ∨ q₁ = MulOpposite.op s • q₂ := Iff.rfl

/-- When $S \subseteq \Gamma$ is finite, `SimpleGraph.cosetSchreier H S` is locally finite. -/
@[expose, instance_reducible]
noncomputable def locallyFiniteCosetSchreier (H : Subgroup Γ) {S : Set Γ} (hFin : S.Finite) :
    (cosetSchreier H S).LocallyFinite :=
  locallyFiniteRightSchreier Γ hFin

/-- When $\langle S \rangle = \Gamma$, `SimpleGraph.cosetSchreier H S` is connected. -/
theorem connected_cosetSchreier (H : Subgroup Γ) {S : Set Γ} (hGen : Subgroup.closure S = ⊤) :
    (cosetSchreier H S).Connected :=
  connected_rightSchreier Γ hGen

/-- The multigraph and simple right-coset Schreier graphs have identical end counts. -/
@[simp] theorem endCount_graph_cosetSchreier (H : Subgroup Γ) (S : Set Γ) :
    (Graph.cosetSchreier H S).endCount = (cosetSchreier H S).endCount :=
  Graph.endCount_rightSchreier Γ S

/-- For the trivial subgroup $H = \bot$, inversion $[g] \mapsto g^{-1}$ defines a graph
isomorphism `SimpleGraph.cosetSchreier ⊥ S ≃g SimpleGraph.rightCayley S`. -/
@[expose] def cosetSchreierBotIsoRightCayley (S : Set Γ) :
    cosetSchreier (⊥ : Subgroup Γ) S ≃g rightCayley S where
  toEquiv :=
    { toFun := Quotient.lift (fun g : Γ ↦ g⁻¹) fun a b hab ↦ by
        change QuotientGroup.rightRel (⊥ : Subgroup Γ) a b at hab
        rw [QuotientGroup.rightRel_apply, Subgroup.mem_bot, mul_inv_eq_one] at hab
        rw [hab]
      invFun := fun g ↦ Quotient.mk (QuotientGroup.rightRel ⊥) g⁻¹
      left_inv := fun q ↦ Quotient.inductionOn q fun g ↦ by
        change Quotient.mk (QuotientGroup.rightRel ⊥) g⁻¹⁻¹ = Quotient.mk _ g
        rw [inv_inv]
      right_inv := fun g ↦ by
        change g⁻¹⁻¹ = g
        rw [inv_inv] }
  map_rel_iff' {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ ↦ by
    have hq_eq : ∀ a b : Γ,
        (Quotient.mk (QuotientGroup.rightRel (⊥ : Subgroup Γ)) a =
          Quotient.mk (QuotientGroup.rightRel (⊥ : Subgroup Γ)) b) ↔ a = b := fun a b ↦ by
      rw [Quotient.eq, QuotientGroup.rightRel_apply, Subgroup.mem_bot, mul_inv_eq_one, eq_comm]
    change (rightCayley S).Adj g₁⁻¹ g₂⁻¹ ↔
      (cosetSchreier (⊥ : Subgroup Γ) S).Adj (Quotient.mk _ g₁) (Quotient.mk _ g₂)
    rw [rightCayley_adj, cosetSchreier_adj]
    simp only [QuotientGroup.op_smul_mk_rightRel, ne_eq, hq_eq, inv_inj]
    refine and_congr_right' ⟨?_, ?_⟩
    · rintro ⟨s, hs, h | h⟩
      · refine ⟨s, hs, Or.inr ?_⟩
        have h' : g₁ * s⁻¹ = g₂ := by simpa [mul_inv_rev] using (congrArg (·⁻¹) h).symm
        exact eq_mul_of_mul_inv_eq h'
      · refine ⟨s, hs, Or.inl ?_⟩
        have h' : g₂ * s⁻¹ = g₁ := by simpa [mul_inv_rev] using (congrArg (·⁻¹) h).symm
        exact eq_mul_of_mul_inv_eq h'
    · rintro ⟨s, hs, h | h⟩
      · refine ⟨s, hs, Or.inr ?_⟩
        rw [h, mul_inv_rev, mul_inv_cancel_left]
      · refine ⟨s, hs, Or.inl ?_⟩
        rw [h, mul_inv_rev, mul_inv_cancel_left]

@[simp] lemma cosetSchreierBotIsoRightCayley_mk (S : Set Γ) (g : Γ) :
    cosetSchreierBotIsoRightCayley S (Quotient.mk (QuotientGroup.rightRel ⊥) g) = g⁻¹ := rfl

@[simp, grind =] lemma cosetSchreierBotIsoRightCayley_symm_apply (S : Set Γ) (g : Γ) :
    (cosetSchreierBotIsoRightCayley S).symm g =
      Quotient.mk (QuotientGroup.rightRel ⊥) g⁻¹ := rfl

end CosetSchreier

end SimpleGraph

/-! ### 4. Bounded-Distance End Invariance and Scott's Theorem for Group Pairs -/

namespace SimpleGraph

section BoundedDistEndEquiv

universe u

variable {V : Type u}

/-- Closed $r$-neighborhood of a set $K$ in a simple graph $G$. -/
private def closedNbhdSet (G : SimpleGraph V) (K : Set V) (r : ℕ) : Set V :=
  {v : V | ∃ u ∈ K, ∃ p : G.Walk u v, p.length ≤ r}

private lemma subset_closedNbhdSet (G : SimpleGraph V) (K : Set V) (r : ℕ) :
    K ⊆ closedNbhdSet G K r :=
  fun u hu ↦ ⟨u, hu, Walk.nil, Nat.zero_le r⟩

private lemma closedNbhdSet_mono_set (G : SimpleGraph V) {K₁ K₂ : Set V} (h : K₁ ⊆ K₂) (r : ℕ) :
    closedNbhdSet G K₁ r ⊆ closedNbhdSet G K₂ r :=
  fun _ ⟨u, hu, p, hp⟩ ↦ ⟨u, h hu, p, hp⟩

private lemma finite_closedNbhdSet (G : SimpleGraph V) [LocallyFinite G] {K : Set V}
    (hK : K.Finite) : ∀ r : ℕ, (closedNbhdSet G K r).Finite
  | 0 => hK.subset fun _ ⟨_, hu, p, hp⟩ ↦
      (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)) ▸ hu
  | r + 1 => by
    have ih := finite_closedNbhdSet G hK r
    refine (ih.union (ih.biUnion fun v _ ↦ (G.neighborSet v).toFinite)).subset ?_
    rintro v ⟨u, hu, p, hp⟩
    have hprev : ∀ {a b : V} (q : G.Walk a b), a ∈ K → q.length ≤ r + 1 →
        b ∈ closedNbhdSet G K r ∪ ⋃ w ∈ closedNbhdSet G K r, G.neighborSet w := by
      intro a b q ha hlen
      cases hrev : q.reverse with
      | nil =>
        exact Or.inl (subset_closedNbhdSet G K r ha)
      | @cons _ w _ hadj q' =>
        have hlen' : q'.length + 1 = q.length := by
          have := congrArg Walk.length hrev
          rw [Walk.length_reverse, Walk.length_cons] at this
          exact this.symm
        refine Or.inr (Set.mem_biUnion ⟨a, ha, q'.reverse, ?_⟩ hadj.symm)
        rw [Walk.length_reverse]
        omega
    exact hprev p hu hp

private noncomputable def closedNbhdFinset (G : SimpleGraph V) [LocallyFinite G]
    (K : Finset V) (r : ℕ) : Finset V :=
  (finite_closedNbhdSet G K.finite_toSet r).toFinset

private lemma mem_closedNbhdFinset_iff (G : SimpleGraph V) [LocallyFinite G]
    (K : Finset V) (r : ℕ) {v : V} :
    v ∈ closedNbhdFinset G K r ↔ ∃ u ∈ K, ∃ p : G.Walk u v, p.length ≤ r := by
  simp [closedNbhdFinset, closedNbhdSet]

private lemma subset_closedNbhdFinset (G : SimpleGraph V) [LocallyFinite G]
    (K : Finset V) (r : ℕ) : K ⊆ closedNbhdFinset G K r :=
  fun u hu ↦ (mem_closedNbhdFinset_iff G K r).mpr ⟨u, hu, Walk.nil, Nat.zero_le r⟩

private lemma closedNbhdFinset_mono_set (G : SimpleGraph V) [LocallyFinite G]
    {K₁ K₂ : Finset V} (h : K₁ ⊆ K₂) (r : ℕ) :
    closedNbhdFinset G K₁ r ⊆ closedNbhdFinset G K₂ r :=
  fun _ hv ↦ by
    obtain ⟨u, hu, p, hp⟩ := (mem_closedNbhdFinset_iff G K₁ r).mp hv
    exact (mem_closedNbhdFinset_iff G K₂ r).mpr ⟨u, h hu, p, hp⟩

private lemma walk_avoids_of_notMem_closedNbhdFinset (G : SimpleGraph V) [LocallyFinite G]
    {K : Finset V} {r : ℕ} {u v : V} (p : G.Walk u v) (hlen : p.length ≤ r)
    (hu : u ∉ closedNbhdFinset G K r) : ∀ w ∈ p.support, w ∉ (K : Set V) := by
  classical
  intro w hw hwK
  have hprefix : ∃ q : G.Walk u w, q.length ≤ p.length :=
    ⟨p.takeUntil w hw, p.length_takeUntil_le_length hw⟩
  obtain ⟨q, hq⟩ := hprefix
  exact hu ((mem_closedNbhdFinset_iff G K r).mpr
    ⟨w, Finset.mem_coe.mp hwK, q.reverse, by rw [Walk.length_reverse]; omega⟩)

private lemma exists_component_of_boundedDist {G₁ G₂ : SimpleGraph V} [LocallyFinite G₂]
    (C₂ : ℕ) (h₁₂ : ∀ u v : V, G₁.Adj u v → ∃ p : G₂.Walk u v, p.length ≤ C₂)
    (e : G₁.end) (K : Finset V) :
    ∃ D : G₂.ComponentCompl (K : Set V),
      («end».component e (closedNbhdFinset G₂ K C₂) : Set V) ⊆ (D : Set V) := by
  let L := closedNbhdFinset G₂ K C₂
  obtain ⟨x, hx⟩ := («end».component e L).nonempty
  have hxK : x ∉ (K : Set V) := fun h ↦
    («end».component e L).notMem_of_mem hx
      (Finset.mem_coe.mpr (subset_closedNbhdFinset G₂ K C₂ (Finset.mem_coe.mp h)))
  refine ⟨G₂.componentComplMk hxK, fun y hy ↦ ?_⟩
  obtain ⟨q, hq⟩ := («end».component e L).exists_walk_mem hx hy
  have hwalk : ∀ {a b : V} (q : G₁.Walk a b), (∀ z ∈ q.support, z ∈ «end».component e L) →
      a ∈ G₂.componentComplMk hxK → b ∈ G₂.componentComplMk hxK := by
    intro a b q
    induction q with
    | nil => intro _ ha; exact ha
    | @cons a c b hadj q' ih =>
      intro hsup ha
      have haL : a ∉ L := fun h ↦
        («end».component e L).notMem_of_mem (hsup a (by simp)) (Finset.mem_coe.mpr h)
      obtain ⟨p, hp⟩ := h₁₂ a c hadj
      have hc : c ∈ G₂.componentComplMk hxK :=
        ComponentCompl.mem_of_walk_avoiding ha p
          (walk_avoids_of_notMem_closedNbhdFinset G₂ p hp haL)
      exact ih (fun z hz ↦ hsup z (by simp [hz])) hc
  exact hwalk q hq (G₂.componentComplMk_mem hxK)

private noncomputable def endMapOfBoundedDist {G₁ G₂ : SimpleGraph V} [LocallyFinite G₂]
    (C₂ : ℕ) (h₁₂ : ∀ u v : V, G₁.Adj u v → ∃ p : G₂.Walk u v, p.length ≤ C₂)
    (e : G₁.end) : G₂.end :=
  ⟨fun K ↦ (exists_component_of_boundedDist C₂ h₁₂ e K.unop).choose, by
    intro K₂ K₁ f
    have hK : K₁.unop ⊆ K₂.unop := CategoryTheory.le_of_op_hom f
    have hL : closedNbhdFinset G₂ K₁.unop C₂ ⊆ closedNbhdFinset G₂ K₂.unop C₂ :=
      closedNbhdFinset_mono_set G₂ hK C₂
    obtain ⟨x, hx₂⟩ := («end».component e (closedNbhdFinset G₂ K₂.unop C₂)).nonempty
    have hx₁ : x ∈ «end».component e (closedNbhdFinset G₂ K₁.unop C₂) :=
      «end».component_subset_of_subset e hL hx₂
    exact (ComponentCompl.hom_eq_iff_not_disjoint _ (Finset.coe_subset.mpr hK) _).mpr
      (Set.not_disjoint_iff.mpr
        ⟨x, (exists_component_of_boundedDist C₂ h₁₂ e K₂.unop).choose_spec hx₂,
          (exists_component_of_boundedDist C₂ h₁₂ e K₁.unop).choose_spec hx₁⟩)⟩

private lemma component_subset_endMapOfBoundedDist {G₁ G₂ : SimpleGraph V} [LocallyFinite G₂]
    (C₂ : ℕ) (h₁₂ : ∀ u v : V, G₁.Adj u v → ∃ p : G₂.Walk u v, p.length ≤ C₂)
    (e : G₁.end) (K : Finset V) :
    («end».component e (closedNbhdFinset G₂ K C₂) : Set V) ⊆
      («end».component (endMapOfBoundedDist C₂ h₁₂ e) K : Set V) :=
  (exists_component_of_boundedDist C₂ h₁₂ e K).choose_spec

/-- **Bounded-distance end equivalence**: if $G_1$ and $G_2$ are locally finite simple graphs on
$V$ such that every edge of $G_1$ connects in $G_2$ within length $\le C_2$ and every edge of
$G_2$ connects in $G_1$ within length $\le C_1$, then `G₁.end ≃ G₂.end`. -/
noncomputable def endEquivOfBoundedDist {G₁ G₂ : SimpleGraph V} [LocallyFinite G₁]
    [LocallyFinite G₂] (C₁ C₂ : ℕ)
    (h₁₂ : ∀ u v : V, G₁.Adj u v → ∃ p : G₂.Walk u v, p.length ≤ C₂)
    (h₂₁ : ∀ u v : V, G₂.Adj u v → ∃ p : G₁.Walk u v, p.length ≤ C₁) :
    G₁.end ≃ G₂.end where
  toFun := endMapOfBoundedDist C₂ h₁₂
  invFun := endMapOfBoundedDist C₁ h₂₁
  left_inv e := «end».ext fun K ↦ by
    let K₁ := closedNbhdFinset G₁ K C₁
    let K₂ := closedNbhdFinset G₂ K₁ C₂
    have hKK₂ : K ⊆ K₂ :=
      (subset_closedNbhdFinset G₁ K C₁).trans (subset_closedNbhdFinset G₂ K₁ C₂)
    obtain ⟨x, hx⟩ := («end».component e K₂).nonempty
    have hx_lhs :
        x ∈ «end».component (endMapOfBoundedDist C₁ h₂₁ (endMapOfBoundedDist C₂ h₁₂ e)) K :=
      component_subset_endMapOfBoundedDist C₁ h₂₁ _ K
        (component_subset_endMapOfBoundedDist C₂ h₁₂ e K₁ hx)
    have hx_rhs : x ∈ «end».component e K := «end».component_subset_of_subset e hKK₂ hx
    exact ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨x, hx_lhs, hx_rhs⟩)
  right_inv e := «end».ext fun K ↦ by
    let K₂ := closedNbhdFinset G₂ K C₂
    let K₁ := closedNbhdFinset G₁ K₂ C₁
    have hKK₁ : K ⊆ K₁ :=
      (subset_closedNbhdFinset G₂ K C₂).trans (subset_closedNbhdFinset G₁ K₂ C₁)
    obtain ⟨x, hx⟩ := («end».component e K₁).nonempty
    have hx_lhs :
        x ∈ «end».component (endMapOfBoundedDist C₂ h₁₂ (endMapOfBoundedDist C₁ h₂₁ e)) K :=
      component_subset_endMapOfBoundedDist C₂ h₁₂ _ K
        (component_subset_endMapOfBoundedDist C₁ h₂₁ e K₂ hx)
    have hx_rhs : x ∈ «end».component e K := «end».component_subset_of_subset e hKK₁ hx
    exact ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨x, hx_lhs, hx_rhs⟩)

/-- Locally finite preconnected graphs with mutually bounded edge distances have identical
combinatorial end counts. -/
theorem endCount_eq_of_boundedDist {G₁ G₂ : SimpleGraph V} [LocallyFinite G₁] [LocallyFinite G₂]
    [Fact G₁.Preconnected] [Fact G₂.Preconnected] (C₁ C₂ : ℕ)
    (h₁₂ : ∀ u v : V, G₁.Adj u v → ∃ p : G₂.Walk u v, p.length ≤ C₂)
    (h₂₁ : ∀ u v : V, G₂.Adj u v → ∃ p : G₁.Walk u v, p.length ≤ C₁) :
    G₁.endCount = G₂.endCount := by
  rw [endCount_eq_enatCard_end, endCount_eq_enatCard_end]
  exact ENat.card_congr (endEquivOfBoundedDist C₁ C₂ h₁₂ h₂₁)

end BoundedDistEndEquiv

section ScottTheorem

universe u v

variable {Γ : Type u} [Group Γ] {X : Type v} [MulAction Γᵐᵒᵖ X]

private lemma exists_walk_length_bound_of_mem_closure {S : Set Γ} {g : Γ}
    (hg : g ∈ Subgroup.closure S) :
    ∃ k : ℕ, ∀ x : X, ∃ p : (rightSchreier Γ S).Walk x (MulOpposite.op g • x), p.length ≤ k := by
  refine Subgroup.closure_induction
    (p := fun g _ ↦
      ∃ k : ℕ, ∀ x : X, ∃ p : (rightSchreier Γ S).Walk x (MulOpposite.op g • x), p.length ≤ k)
    ?_ ?_ ?_ ?_ hg
  · intro s hs
    refine ⟨1, fun x ↦ ?_⟩
    by_cases h : x = MulOpposite.op s • x
    · exact ⟨Walk.nil.copy rfl h, by simp⟩
    · exact ⟨Walk.cons ((rightSchreier_adj Γ).mpr ⟨h, s, hs, Or.inl rfl⟩) Walk.nil, by simp⟩
  · exact ⟨0, fun x ↦ ⟨Walk.nil.copy rfl (by simp), by simp⟩⟩
  · rintro a b _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, fun x ↦ ?_⟩
    obtain ⟨p₁, hp₁⟩ := hk₁ x
    obtain ⟨p₂, hp₂⟩ := hk₂ (MulOpposite.op a • x)
    have hmul : MulOpposite.op b • (MulOpposite.op a • x) = MulOpposite.op (a * b) • x := by
      rw [← mul_smul, ← MulOpposite.op_mul]
    exact ⟨(p₁.append p₂).copy rfl hmul, by rw [Walk.length_copy, Walk.length_append]; omega⟩
  · rintro a _ ⟨k, hk⟩
    refine ⟨k, fun x ↦ ?_⟩
    obtain ⟨p, hp⟩ := hk (MulOpposite.op a⁻¹ • x)
    have hinv : MulOpposite.op a • (MulOpposite.op a⁻¹ • x) = x := by
      rw [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul]
    exact ⟨(p.copy rfl hinv).reverse, by simpa using hp⟩

private lemma exists_edge_walk_bound_of_subset_closure {S₁ S₂ : Set Γ} (hFin₁ : S₁.Finite)
    (hsub : S₁ ⊆ Subgroup.closure S₂) :
    ∃ C : ℕ, ∀ x y : X, (rightSchreier Γ S₁).Adj x y →
      ∃ p : (rightSchreier Γ S₂).Walk x y, p.length ≤ C := by
  classical
  let bound : Γ → ℕ := fun s ↦
    if hs : s ∈ Subgroup.closure S₂ then
      (exists_walk_length_bound_of_mem_closure (X := X) hs).choose
    else 0
  refine ⟨hFin₁.toFinset.sup bound, fun x y hadj ↦ ?_⟩
  rcases (rightSchreier_adj Γ).mp hadj with ⟨_, s, hs₁, h | h⟩
  · have hs₂ : s ∈ Subgroup.closure S₂ := hsub hs₁
    obtain ⟨p, hp⟩ := (exists_walk_length_bound_of_mem_closure (X := X) hs₂).choose_spec x
    have hle : bound s ≤ hFin₁.toFinset.sup bound :=
      Finset.le_sup (f := bound) (hFin₁.mem_toFinset.mpr hs₁)
    have hbeq : bound s = (exists_walk_length_bound_of_mem_closure (X := X) hs₂).choose := by
      simp [bound, hs₂]
    exact ⟨p.copy rfl h.symm, by rw [Walk.length_copy]; omega⟩
  · have hs₂ : s ∈ Subgroup.closure S₂ := hsub hs₁
    obtain ⟨p, hp⟩ := (exists_walk_length_bound_of_mem_closure (X := X) hs₂).choose_spec y
    have hle : bound s ≤ hFin₁.toFinset.sup bound :=
      Finset.le_sup (f := bound) (hFin₁.mem_toFinset.mpr hs₁)
    have hbeq : bound s = (exists_walk_length_bound_of_mem_closure (X := X) hs₂).choose := by
      simp [bound, hs₂]
    exact ⟨(p.copy rfl h.symm).reverse, by rw [Walk.length_reverse, Walk.length_copy]; omega⟩

/-- Two finite subsets $S_1, S_2 \subseteq \Gamma$ generating the same subgroup induce canonically
bijective inverse-limit end spaces on any right $\Gamma$-set $X$. -/
noncomputable def endEquivRightSchreierOfClosureEq {S₁ S₂ : Set Γ}
    (hFin₁ : S₁.Finite) (hFin₂ : S₂.Finite) (hEq : Subgroup.closure S₁ = Subgroup.closure S₂) :
    (rightSchreier Γ (X := X) S₁).end ≃ (rightSchreier Γ (X := X) S₂).end :=
  let : (rightSchreier Γ (X := X) S₁).LocallyFinite := locallyFiniteRightSchreier Γ hFin₁
  let : (rightSchreier Γ (X := X) S₂).LocallyFinite := locallyFiniteRightSchreier Γ hFin₂
  have h₁₂ := exists_edge_walk_bound_of_subset_closure (X := X) hFin₁
    (hEq ▸ Subgroup.subset_closure)
  have h₂₁ := exists_edge_walk_bound_of_subset_closure (X := X) hFin₂
    (hEq.symm ▸ Subgroup.subset_closure)
  endEquivOfBoundedDist h₂₁.choose h₁₂.choose h₁₂.choose_spec h₂₁.choose_spec

/-- Finite generating sets $S_1, S_2$ with $\langle S_1 \rangle = \langle S_2 \rangle = \Gamma$
induce equal combinatorial end counts on any pretransitive right $\Gamma$-set $X$. -/
theorem endCount_rightSchreier_eq_of_closure_eq {S₁ S₂ : Set Γ}
    (hFin₁ : S₁.Finite) (hFin₂ : S₂.Finite)
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤)
    [MulAction.IsPretransitive Γᵐᵒᵖ X] :
    (rightSchreier Γ (X := X) S₁).endCount = (rightSchreier Γ (X := X) S₂).endCount := by
  let : (rightSchreier Γ (X := X) S₁).LocallyFinite := locallyFiniteRightSchreier Γ hFin₁
  let : (rightSchreier Γ (X := X) S₂).LocallyFinite := locallyFiniteRightSchreier Γ hFin₂
  have : Fact (rightSchreier Γ (X := X) S₁).Preconnected :=
    ⟨preconnected_rightSchreier Γ hGen₁⟩
  have : Fact (rightSchreier Γ (X := X) S₂).Preconnected :=
    ⟨preconnected_rightSchreier Γ hGen₂⟩
  rw [endCount_eq_enatCard_end, endCount_eq_enatCard_end]
  exact ENat.card_congr (endEquivRightSchreierOfClosureEq hFin₁ hFin₂ (hGen₁.trans hGen₂.symm))

/-- **Scott's invariance theorem for pairs**: for any subgroup $H \le \Gamma$ and any two finite
generating sets $S_1, S_2$ of $\Gamma$, the right-coset Schreier graphs
$\mathrm{Sch}(\Gamma, H, S_1)$ and $\mathrm{Sch}(\Gamma, H, S_2)$ have the same combinatorial end
count. -/
theorem endCount_cosetSchreier_eq (H : Subgroup Γ) {S₁ S₂ : Set Γ}
    (hFin₁ : S₁.Finite) (hFin₂ : S₂.Finite)
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤) :
    (cosetSchreier H S₁).endCount = (cosetSchreier H S₂).endCount :=
  endCount_rightSchreier_eq_of_closure_eq hFin₁ hFin₂ hGen₁ hGen₂

end ScottTheorem

end SimpleGraph

namespace Group

/-- The number of ends $e(\Gamma, H) \in \mathbb{N}_\infty$ of a group pair $(\Gamma, H)$: equal
to `SimpleGraph.endCount (SimpleGraph.cosetSchreier H S)` for any finite generating set $S$ of
$\Gamma$ (and `0` if $\Gamma$ is not finitely generated). -/
@[expose] noncomputable def pairEndCount (Γ : Type*) [Group Γ] (H : Subgroup Γ) : ℕ∞ :=
  ⨆ S : {S : Set Γ // S.Finite ∧ Subgroup.closure S = ⊤},
    (SimpleGraph.cosetSchreier H S.val).endCount

/-- Definitional expansion of `Group.pairEndCount`. -/
lemma pairEndCount_def (Γ : Type*) [Group Γ] (H : Subgroup Γ) :
    pairEndCount Γ H =
      ⨆ S : {S : Set Γ // S.Finite ∧ Subgroup.closure S = ⊤},
        (SimpleGraph.cosetSchreier H S.val).endCount := rfl

/-- For any finite generating set $S$ of $\Gamma$, `Group.pairEndCount Γ H` equals the
combinatorial end count of `SimpleGraph.cosetSchreier H S`. -/
theorem pairEndCount_eq_endCount_cosetSchreier {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    {S : Set Γ} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) :
    pairEndCount Γ H = (SimpleGraph.cosetSchreier H S).endCount := by
  rw [pairEndCount_def]
  apply le_antisymm
  · refine iSup_le fun T ↦ le_of_eq
      (SimpleGraph.endCount_cosetSchreier_eq H T.property.1 hFin T.property.2 hGen)
  · exact le_iSup (fun T : {S : Set Γ // S.Finite ∧ Subgroup.closure S = ⊤} ↦
      (SimpleGraph.cosetSchreier H T.val).endCount) ⟨S, hFin, hGen⟩

/-- When $\Gamma$ is not finitely generated, `Group.pairEndCount Γ H = 0`. -/
theorem pairEndCount_eq_zero_of_not_fg {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    (hnot : ¬ Group.FG Γ) : pairEndCount Γ H = 0 := by
  rw [pairEndCount_def]
  refine le_antisymm (iSup_le fun T ↦ ?_) bot_le
  exact (hnot (Group.fg_iff.mpr ⟨T.val, T.property.2, T.property.1⟩)).elim

end Group

/-! ### 5. Concrete Witnesses: `K₂`, `ℤ`, and `ℤ × ℤ` -/

namespace SimpleGraph

section ConcreteWitnesses

/-- Finite nontrivial witness: the complete graph $K_2$ has combinatorial end count `0`. -/
theorem endCount_completeGraph_fin2 : (completeGraph (Fin 2)).endCount = 0 :=
  endCount_eq_zero_of_finite (completeGraph (Fin 2))

/-- The bi-infinite integer path `SimpleGraph.hasse ℤ` has combinatorial end count `2`. -/
theorem endCount_hasse_int : (hasse ℤ).endCount = 2 := by
  have hloc : (hasse ℤ).LocallyFinite := fun v ↦
    (((Set.finite_singleton (v + 1)).insert (v - 1)).subset fun w hw ↦ by
      rcases adj_hasse_int_iff.mp hw with h | h <;> simp <;> omega).fintype
  have hconn : (hasse ℤ).Connected :=
    (rightCayleyIntSymmetricGenSetIsoHasse.connected_iff).mp
      (connected_rightCayley Group.isSymmetricGeneratingSet_intSymmetricGenSet)
  have : Fact (hasse ℤ).Preconnected := ⟨hconn.preconnected⟩
  let r : Fin 2 → (hasse ℤ).Ray :=
    ![⟨fun n ↦ (n : ℤ) + 1, fun m n (h : (m : ℤ) + 1 = (n : ℤ) + 1) ↦ by omega,
        fun n ↦ adj_hasse_int_iff.mpr (Or.inl (by push_cast; omega))⟩,
      ⟨fun n ↦ -((n : ℤ) + 1), fun m n (h : -((m : ℤ) + 1) = -((n : ℤ) + 1)) ↦ by omega,
        fun n ↦ adj_hasse_int_iff.mpr (Or.inr (by push_cast; omega))⟩]
  have hdisj : Pairwise fun i j : Fin 2 ↦ Disjoint (Set.range (r i).val) (Set.range (r j).val) := by
    intro i j hij
    rw [Set.disjoint_left]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rintro z ⟨n, rfl⟩ ⟨m, hm⟩; dsimp [r] at hm; omega
    · rintro z ⟨n, rfl⟩ ⟨m, hm⟩; dsimp [r] at hm; omega
    · exact absurd rfl hij
  have hpart : (({(0 : ℤ)} : Finset ℤ) : Set ℤ)ᶜ = ⋃ i : Fin 2, Set.range (r i).val := by
    ext z
    simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_range]
    constructor
    · intro hz
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · exact ⟨1, (-z - 1).toNat, by dsimp [r]; omega⟩
      · exact ⟨0, (z - 1).toNat, by dsimp [r]; omega⟩
    · rintro ⟨i, n, rfl⟩
      fin_cases i <;> dsimp [r] <;> omega
  have hnoedge : ∀ i j : Fin 2, i ≠ j → ∀ u ∈ Set.range (r i).val, ∀ v ∈ Set.range (r j).val,
      ¬ (hasse ℤ).Adj u v := by
    intro i j hij u hu v hv hadj
    rw [adj_hasse_int_iff] at hadj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · rcases hu with ⟨n, rfl⟩; rcases hv with ⟨m, rfl⟩; dsimp [r] at hadj; omega
    · rcases hu with ⟨n, rfl⟩; rcases hv with ⟨m, rfl⟩; dsimp [r] at hadj; omega
    · exact hij rfl
  simpa using endCount_eq_of_ray_decomposition (hasse ℤ) {0} r hdisj hpart hnoedge

/-- The standard Cayley graph of `Multiplicative ℤ` generated by `{Multiplicative.ofAdd 1}` has
combinatorial end count `2`. -/
theorem endCount_rightCayley_int_singleton :
    (rightCayley ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))).endCount = 2 := by
  have hset : ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) ∪
      ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))⁻¹ = Group.intSymmetricGenSet := by
    ext g
    rw [Set.mem_union, Set.mem_singleton_iff, Set.mem_inv, Set.mem_singleton_iff,
      Group.mem_intSymmetricGenSet, inv_eq_iff_eq_inv, ← ofAdd_neg]
  rw [← rightCayley_union_inv, hset, rightCayleyIntSymmetricGenSetIsoHasse.endCount_eq]
  exact endCount_hasse_int

/-- Stepping along an infinite bi-directional line avoiding `K` preserves component membership. -/
private lemma mem_componentCompl_of_int_line {V : Type*} {G : SimpleGraph V} {K : Set V}
    {C : G.ComponentCompl K} (f : ℤ → V) (hf_notK : ∀ k : ℤ, f k ∉ K)
    (hf_adj : ∀ k : ℤ, G.Adj (f k) (f (k + 1))) {k₁ k₂ : ℤ} (h1 : f k₁ ∈ C) : f k₂ ∈ C := by
  have hfwd : ∀ d : ℕ, ∀ k : ℤ, f k ∈ C → f (k + d) ∈ C := fun d ↦ by
    induction d with
    | zero => intro k hk; simpa using hk
    | succ d ih =>
      intro k hk
      have heq : k + ((d + 1 : ℕ) : ℤ) = (k + d) + 1 := by push_cast; omega
      exact heq ▸ ComponentCompl.mem_of_adj _ _ (ih k hk) (hf_notK _) (hf_adj (k + d))
  have hbwd : ∀ d : ℕ, ∀ k : ℤ, f k ∈ C → f (k - d) ∈ C := fun d ↦ by
    induction d with
    | zero => intro k hk; simpa using hk
    | succ d ih =>
      intro k hk
      have heq : k - ((d + 1 : ℕ) : ℤ) + 1 = k - d := by push_cast; omega
      exact ComponentCompl.mem_of_adj _ _ (ih k hk) (hf_notK _) (heq ▸ (hf_adj _).symm)
  rcases le_total k₁ k₂ with hle | hge
  · exact (show k₁ + ((k₂ - k₁).toNat : ℤ) = k₂ by omega) ▸ hfwd (k₂ - k₁).toNat k₁ h1
  · exact (show k₁ - ((k₁ - k₂).toNat : ℤ) = k₂ by omega) ▸ hbwd (k₁ - k₂).toNat k₁ h1

private lemma closure_intProd_stdGen :
    Subgroup.closure ({Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)),
      Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))} : Set (Multiplicative (ℤ × ℤ))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let a : ℤ := (Multiplicative.toAdd g).1
  let b : ℤ := (Multiplicative.toAdd g).2
  have hmul : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ a *
      Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ b = g := by
    apply Multiplicative.toAdd.injective
    simp [a, b]
  rw [← hmul]
  exact Subgroup.mul_mem _
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) a)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) b)

/-- The standard Cayley graph of `Multiplicative (ℤ × ℤ)` generated by
`{Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)}` is infinite, locally finite,
connected, and has combinatorial end count `1`. -/
theorem endCount_rightCayley_intProd :
    (rightCayley ({Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)),
      Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))} : Set (Multiplicative (ℤ × ℤ)))).endCount = 1 := by
  classical
  let S : Set (Multiplicative (ℤ × ℤ)) :=
    {Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)), Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))}
  let G := rightCayley S
  have hFinS : S.Finite := (Set.finite_singleton _).insert _
  let : G.LocallyFinite := locallyFiniteRightCayley hFinS
  have : Fact G.Preconnected :=
    ⟨(connected_rightCayley_of_closure_eq_top closure_intProd_stdGen).preconnected⟩
  have hge : 1 ≤ G.endCount := one_le_endCount_of_infinite G
  have hadj_x : ∀ x y : ℤ,
      G.Adj (Multiplicative.ofAdd (x, y)) (Multiplicative.ofAdd (x + 1, y)) := fun x y ↦ by
    rw [rightCayley_adj]
    refine ⟨fun h ↦ by have := congrArg (fun z ↦ (Multiplicative.toAdd z).1) h; simp at this,
      Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)), by simp [S], Or.inl ?_⟩
    apply Multiplicative.toAdd.injective; simp [add_comm]
  have hadj_y : ∀ x y : ℤ,
      G.Adj (Multiplicative.ofAdd (x, y)) (Multiplicative.ofAdd (x, y + 1)) := fun x y ↦ by
    rw [rightCayley_adj]
    refine ⟨fun h ↦ by have := congrArg (fun z ↦ (Multiplicative.toAdd z).2) h; simp at this,
      Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)), by simp [S], Or.inl ?_⟩
    apply Multiplicative.toAdd.injective; simp [add_comm]
  have hle : G.endCount ≤ 1 := by
    rw [endCount_le_iff]
    intro K
    let M : ℕ :=
      (K.sup fun p ↦ max (Multiplicative.toAdd p).1.natAbs (Multiplicative.toAdd p).2.natAbs) + 1
    have hnotK : ∀ x y : ℤ, M ≤ x.natAbs ∨ M ≤ y.natAbs →
        Multiplicative.ofAdd (x, y) ∉ (K : Set (Multiplicative (ℤ × ℤ))) := fun x y hxy hmem ↦ by
      have hsup := Finset.le_sup (f := fun p : Multiplicative (ℤ × ℤ) ↦
        max (Multiplicative.toAdd p).1.natAbs (Multiplicative.toAdd p).2.natAbs)
        (Finset.mem_coe.mp hmem)
      simp only [toAdd_ofAdd] at hsup
      omega
    have hanchor : Multiplicative.ofAdd ((M : ℤ), (M : ℤ)) ∉ (K : Set (Multiplicative (ℤ × ℤ))) :=
      hnotK M M (Or.inl (by simp))
    let C₀ : G.ComponentCompl (K : Set (Multiplicative (ℤ × ℤ))) := G.componentComplMk hanchor
    have hcofin :
        ((K : Set (Multiplicative (ℤ × ℤ)))ᶜ \ (C₀ : Set (Multiplicative (ℤ × ℤ)))).Finite := by
      let B : Finset (Multiplicative (ℤ × ℤ)) :=
        (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).image Multiplicative.ofAdd
      refine B.finite_toSet.subset fun p hp ↦ ?_
      let x : ℤ := (Multiplicative.toAdd p).1
      let y : ℤ := (Multiplicative.toAdd p).2
      have hp_eq : Multiplicative.ofAdd (x, y) = p := by
        apply Multiplicative.toAdd.injective; simp [x, y]
      have hlt : x.natAbs < M ∧ y.natAbs < M := by
        by_contra hge'
        have hM : M ≤ x.natAbs ∨ M ≤ y.natAbs := by omega
        apply hp.2
        rw [← hp_eq]
        have h0 : Multiplicative.ofAdd ((M : ℤ), (M : ℤ)) ∈ C₀ := G.componentComplMk_mem hanchor
        rcases hM with hxM | hyM
        · have hxM' : Multiplicative.ofAdd (x, (M : ℤ)) ∈ C₀ :=
            mem_componentCompl_of_int_line (fun t ↦ Multiplicative.ofAdd (t, (M : ℤ)))
              (fun t ↦ hnotK t M (Or.inr (by simp))) (fun t ↦ hadj_x t M) h0
          exact mem_componentCompl_of_int_line (fun t ↦ Multiplicative.ofAdd (x, t))
            (fun t ↦ hnotK x t (Or.inl hxM)) (fun t ↦ hadj_y x t) hxM'
        · have hMy : Multiplicative.ofAdd ((M : ℤ), y) ∈ C₀ :=
            mem_componentCompl_of_int_line (fun t ↦ Multiplicative.ofAdd ((M : ℤ), t))
              (fun t ↦ hnotK M t (Or.inl (by simp))) (fun t ↦ hadj_y M t) h0
          exact mem_componentCompl_of_int_line (fun t ↦ Multiplicative.ofAdd (t, y))
            (fun t ↦ hnotK t y (Or.inr hyM)) (fun t ↦ hadj_x t y) hMy
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), ?_, hp_eq⟩)
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩
    have : Subsingleton {C : G.ComponentCompl (K : Set (Multiplicative (ℤ × ℤ))) //
        (C : Set (Multiplicative (ℤ × ℤ))).Infinite} :=
      ⟨fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ Subtype.ext
        ((ComponentCompl.eq_of_cofinite_supp hcofin hC₁).trans
          (ComponentCompl.eq_of_cofinite_supp hcofin hC₂).symm)⟩
    exact ENat.card_le_one
  exact le_antisymm hle hge

/-- The standard Cayley graph of `Multiplicative (ℤ × ℤ)` is one-ended. -/
theorem isOneEnded_rightCayley_intProd :
    (rightCayley ({Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)),
      Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))} : Set (Multiplicative (ℤ × ℤ)))).IsOneEnded := by
  let S : Set (Multiplicative (ℤ × ℤ)) :=
    {Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)), Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))}
  let : (rightCayley S).LocallyFinite :=
    locallyFiniteRightCayley ((Set.finite_singleton _).insert _)
  have : Fact (rightCayley S).Preconnected :=
    ⟨(connected_rightCayley_of_closure_eq_top closure_intProd_stdGen).preconnected⟩
  exact (endCount_eq_one_iff_isOneEnded (rightCayley S)).mp endCount_rightCayley_intProd

end ConcreteWitnesses

end SimpleGraph

namespace Group

/-- The group pair $(\mathbb{Z}, \{0\})$ (in multiplicative form) has `pairEndCount = 2`. -/
theorem pairEndCount_int_bot : pairEndCount (Multiplicative ℤ) ⊥ = 2 := by
  let S : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  have hFin : S.Finite := Set.finite_singleton _
  have hGen : Subgroup.closure S = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hpow : Multiplicative.ofAdd (1 : ℤ) ^ (Multiplicative.toAdd g) = g := by
      apply Multiplicative.toAdd.injective; simp
    rw [← hpow]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) _
  rw [pairEndCount_eq_endCount_cosetSchreier ⊥ hFin hGen,
    (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq]
  exact SimpleGraph.endCount_rightCayley_int_singleton

/-- The group pair $(\mathbb{Z}^2, \{(0, 0)\})$ (in multiplicative form) has `pairEndCount = 1`. -/
theorem pairEndCount_intProd_bot : pairEndCount (Multiplicative (ℤ × ℤ)) ⊥ = 1 := by
  let S : Set (Multiplicative (ℤ × ℤ)) :=
    {Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)), Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))}
  rw [pairEndCount_eq_endCount_cosetSchreier ⊥ ((Set.finite_singleton _).insert _)
    SimpleGraph.closure_intProd_stdGen,
    (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq]
  exact SimpleGraph.endCount_rightCayley_intProd

end Group
