module

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Strong Graph Bundles, Cycle Shifts, and Single-Twist Normal Forms

Reusable theory of strong graph bundles $G \boxtimes^\sigma H$, cyclic $\ell$-shift
automorphisms of cycle graphs $C_n$, single-twist cycle bundles $C_m \boxtimes^\alpha H$,
monodromy normal forms over cycles, and degree-8 regularity of twisted torus bundles
$C_m \boxtimes^\alpha C_n$.

## Main declarations

- **General strong graph bundles**:
  `SimpleGraph.strongBundle`, `SimpleGraph.strongBundle_def`, `SimpleGraph.strongBundle_adj`,
  `SimpleGraph.strongBundle_adj_iff_three_cases`, `SimpleGraph.instDecidableRelStrongBundleAdj`,
  `SimpleGraph.strongBundle_congr`, `SimpleGraph.strongBundle_const_refl`,
  `SimpleGraph.strongBundleFiberEmbedding`, `SimpleGraph.gaugeTwist_symm`,
  `SimpleGraph.strongBundleGaugeIso`, `SimpleGraph.strongBundleFintypeNeighborSet`,
  `SimpleGraph.neighborFinset_strongBundle`, `SimpleGraph.degree_strongBundle`,
  `SimpleGraph.IsRegularOfDegree.strongBundle`.
- **Cyclic $\ell$-shifts on $C_n$**:
  `SimpleGraph.cycleShiftFun`, `SimpleGraph.cycleShiftIso`,
  `SimpleGraph.cycleShiftIso_apply_val`, `SimpleGraph.cycleShiftIso_zero`,
  `SimpleGraph.cycleShiftIso_add`, `SimpleGraph.cycleShiftIso_symm`,
  `SimpleGraph.cycleShiftIso_mod`.
- **Single-twist cycle bundles, monodromy normal form, and regularity**:
  `SimpleGraph.cycleTwist`, `SimpleGraph.cycleTwist_symm`, `SimpleGraph.cycleStrongBundle`,
  `SimpleGraph.cycleStrongBundle_def`, `SimpleGraph.cycleStrongBundle_adj`,
  `SimpleGraph.instDecidableRelCycleStrongBundleAdj`, `SimpleGraph.cycleStrongBundle_refl`,
  `SimpleGraph.pathGraph_strongProd_le_cycleStrongBundle`,
  `SimpleGraph.cycleStrongBundle_adj_iff_path_or_seam`, `SimpleGraph.cycleStrongBundleRevIso`,
  `SimpleGraph.cycleStrongBundleConjIso`, `SimpleGraph.cyclePathTransport`,
  `SimpleGraph.cycleMonodromy`, `SimpleGraph.cycleMonodromy_cycleTwist`,
  `SimpleGraph.cycleStrongBundleNormalIso`,
  `SimpleGraph.isRegularOfDegree_eight_cycleStrongBundle`,
  `SimpleGraph.maxDegree_cycleStrongBundle_cycleGraph_eq_eight`,
  `SimpleGraph.minDegree_cycleStrongBundle_cycleGraph_eq_eight`.
- **Concrete witnesses**:
  `SimpleGraph.cycleShiftIso_eleven_three_ne_refl`,
  `SimpleGraph.cycleStrongBundle_four_shift_one_adj_and_not_adj`,
  `SimpleGraph.cycleStrongBundle_four_shift_one_ne_strongProd`,
  `SimpleGraph.cycleStrongBundle_four_shift_two_adj_and_not_adj`,
  `SimpleGraph.isRegularOfDegree_eight_cycleStrongBundle_three_eleven`.

## References

* Irena Hrastnik Ladinek, *Optimal $L(2,1)$-labeling of certain strong graph bundles cycles over
  cycles*, arXiv:2411.18992 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. General Strong Graph Bundles -/

section StrongBundle

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **strong graph bundle** $G \boxtimes^\sigma H$ of fiber `H` over base `G` twisted by an
edge-symmetric family of fiber automorphisms `σ : V → V → (H ≃g H)` satisfying
`σ v u = (σ u v).symm` whenever `G.Adj u v`. -/
def strongBundle (G : SimpleGraph V) (H : SimpleGraph W) (σ : V → V → (H ≃g H))
    (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm) : SimpleGraph (V × W) where
  Adj x y :=
    (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨
    (G.Adj x.1 y.1 ∧ (y.2 = σ x.1 y.1 x.2 ∨ H.Adj (σ x.1 y.1 x.2) y.2))
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, Or.inl (by rw [hσ h1, h2]; simp)⟩
    · rw [hσ h1]
      exact Or.inr ⟨h1.symm, Or.inr ((σ x.1 y.1).map_rel_iff.mp (by simpa using h2)).symm⟩⟩
  loopless := ⟨fun x h ↦
    h.elim (fun ⟨_, h2⟩ ↦ H.loopless.irrefl x.2 h2) (fun ⟨h1, _⟩ ↦ G.loopless.irrefl x.1 h1)⟩

lemma strongBundle_def (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    (x y : V × W) :
    (G.strongBundle H σ hσ).Adj x y =
      ((x.1 = y.1 ∧ H.Adj x.2 y.2) ∨
       (G.Adj x.1 y.1 ∧ (y.2 = σ x.1 y.1 x.2 ∨ H.Adj (σ x.1 y.1 x.2) y.2))) := rfl

@[simp, grind =]
lemma strongBundle_adj {σ : V → V → (H ≃g H)}
    {hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm} {x y : V × W} :
    (G.strongBundle H σ hσ).Adj x y ↔
      (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨
      (G.Adj x.1 y.1 ∧ (y.2 = σ x.1 y.1 x.2 ∨ H.Adj (σ x.1 y.1 x.2) y.2)) := Iff.rfl

lemma strongBundle_adj_same_fst {σ : V → V → (H ≃g H)}
    {hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm} {u : V} {w₁ w₂ : W} :
    (G.strongBundle H σ hσ).Adj (u, w₁) (u, w₂) ↔ H.Adj w₁ w₂ := by simp

lemma strongBundle_adj_of_adj {σ : V → V → (H ≃g H)}
    {hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm} {u v : V}
    (huv : G.Adj u v) {w₁ w₂ : W} :
    (G.strongBundle H σ hσ).Adj (u, w₁) (v, w₂) ↔
      w₂ = σ u v w₁ ∨ H.Adj (σ u v w₁) w₂ := by simp [huv, huv.ne]

/-- Three-case adjacency characterization of the strong graph bundle `G.strongBundle H σ hσ` into
twisted diagonal edges, vertical fiber edges, and twisted horizontal edges. -/
theorem strongBundle_adj_iff_three_cases {σ : V → V → (H ≃g H)}
    {hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm} {x y : V × W} :
    (G.strongBundle H σ hσ).Adj x y ↔
      (G.Adj x.1 y.1 ∧ ∃ h₂, H.Adj x.2 h₂ ∧ y.2 = σ x.1 y.1 h₂) ∨
      (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨
      (G.Adj x.1 y.1 ∧ y.2 = σ x.1 y.1 x.2) := by
  rw [strongBundle_adj]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, (σ x.1 y.1).symm y.2, (σ x.1 y.1).map_rel_iff.mp (by simpa using h2),
        by simp⟩
  · rintro (⟨h1, h₂, hh₂, hy⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [hy]; exact Or.inr ⟨h1, Or.inr ((σ x.1 y.1).map_rel_iff.mpr hh₂)⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, Or.inl h2⟩

/-- Closed-neighborhood membership in `G.strongBundle H σ hσ`. -/
theorem mem_closedNeighborSet_strongBundle {σ : V → V → (H ≃g H)}
    {hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm} {p q : V × W} :
    q ∈ (G.strongBundle H σ hσ).closedNeighborSet p ↔
      (q.1 = p.1 ∧ q.2 ∈ H.closedNeighborSet p.2) ∨
      (G.Adj p.1 q.1 ∧ q.2 ∈ H.closedNeighborSet (σ p.1 q.1 p.2)) := by
  rcases p with ⟨u, v⟩; rcases q with ⟨u', v'⟩
  simp only [mem_closedNeighborSet, strongBundle_adj, Prod.mk.injEq]; tauto

/-- Adjacency in `G.strongBundle H σ hσ` is decidable when equality and factor adjacencies are
decidable. -/
instance instDecidableRelStrongBundleAdj (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G.strongBundle H σ hσ).Adj := fun x y ↦
  inferInstanceAs <| Decidable
    ((x.1 = y.1 ∧ H.Adj x.2 y.2) ∨
     (G.Adj x.1 y.1 ∧ (y.2 = σ x.1 y.1 x.2 ∨ H.Adj (σ x.1 y.1 x.2) y.2)))

/-- Strong graph bundles depend only on the values of `σ` along adjacent pairs of `G`. -/
theorem strongBundle_congr {σ₁ σ₂ : V → V → (H ≃g H)}
    {hσ₁ : ∀ ⦃u v : V⦄, G.Adj u v → σ₁ v u = (σ₁ u v).symm}
    {hσ₂ : ∀ ⦃u v : V⦄, G.Adj u v → σ₂ v u = (σ₂ u v).symm}
    (h : ∀ ⦃u v : V⦄, G.Adj u v → σ₁ u v = σ₂ u v) :
    G.strongBundle H σ₁ hσ₁ = G.strongBundle H σ₂ hσ₂ := by
  ext x y; simp only [strongBundle_adj]
  exact or_congr_right ⟨fun ⟨hadj, h2⟩ ↦ ⟨hadj, h hadj ▸ h2⟩,
    fun ⟨hadj, h2⟩ ↦ ⟨hadj, (h hadj).symm ▸ h2⟩⟩

/-- A strong graph bundle with trivial (`Iso.refl`) transitions equals `G ⊠ H`. -/
@[simp]
theorem strongBundle_const_refl (G : SimpleGraph V) (H : SimpleGraph W)
    (hσ : ∀ ⦃u v : V⦄, G.Adj u v → (Iso.refl : H ≃g H) = Iso.refl.symm := fun ⦃_ _⦄ _ ↦ rfl) :
    G.strongBundle H (fun _ _ ↦ Iso.refl) hσ = G ⊠ H := by
  ext x y; rw [strongBundle_adj, strongProd_adj_iff_three_cases]; simp only [RelIso.refl_apply]
  tauto

/-- Canonical graph embedding of the fiber `H` over a base vertex `u : V` into
`G.strongBundle H σ hσ`. -/
@[simps]
def strongBundleFiberEmbedding (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    (u : V) : H ↪g G.strongBundle H σ hσ where
  toFun w := (u, w)
  inj' _ _ h := congrArg Prod.snd h
  map_rel_iff' := strongBundle_adj_same_fst

/-- Edge-symmetry of the gauge-transformed transition family
`fun u v ↦ (φ v).symm.comp ((σ u v).comp (φ u))`. -/
theorem gaugeTwist_symm {σ : V → V → (H ≃g H)}
    (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    (φ : V → (H ≃g H)) ⦃u v : V⦄ (huv : G.Adj u v) :
    (φ u).symm.comp ((σ v u).comp (φ v)) =
      ((φ v).symm.comp ((σ u v).comp (φ u))).symm := by
  ext w; simp [hσ huv]

/-- **Fiber-wise gauge-transformation isomorphism** between strong graph bundles: given vertex
automorphisms `φ : V → (H ≃g H)`, sending `(u, w) ↦ (u, (φ u).symm w)` is an isomorphism from
`G.strongBundle H σ hσ` onto the bundle with gauge-transformed transitions
`σ' u v = (φ v).symm.comp ((σ u v).comp (φ u))`. -/
def strongBundleGaugeIso (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    (φ : V → (H ≃g H)) :
    G.strongBundle H σ hσ ≃g
      G.strongBundle H (fun u v ↦ (φ v).symm.comp ((σ u v).comp (φ u)))
        (gaugeTwist_symm hσ φ) where
  toFun p := (p.1, (φ p.1).symm p.2)
  invFun p := (p.1, φ p.1 p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_rel_iff' {x y} := by
    rcases x with ⟨u, w₁⟩; rcases y with ⟨v, w₂⟩
    simp only [Equiv.coe_fn_mk, strongBundle_adj, Iso.coe_comp, Function.comp_apply,
      RelIso.apply_symm_apply]
    refine or_congr ⟨fun ⟨huv, hadj⟩ ↦ ⟨huv, by subst huv; exact (φ u).symm.map_rel_iff.mp hadj⟩,
      fun ⟨huv, hadj⟩ ↦ ⟨huv, by subst huv; exact (φ u).symm.map_rel_iff.mpr hadj⟩⟩
      (and_congr_right fun _ ↦ or_congr (φ v).symm.injective.eq_iff (φ v).symm.map_rel_iff)

lemma strongBundleGaugeIso_def (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    (φ : V → (H ≃g H)) (p : V × W) :
    strongBundleGaugeIso G H σ hσ φ p = (p.1, (φ p.1).symm p.2) := rfl

@[simp, grind =] lemma strongBundleGaugeIso_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    (φ : V → (H ≃g H)) (p : V × W) :
    strongBundleGaugeIso G H σ hσ φ p = (p.1, (φ p.1).symm p.2) := rfl

@[simp, grind =] lemma strongBundleGaugeIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    (φ : V → (H ≃g H)) (p : V × W) :
    (strongBundleGaugeIso G H σ hσ φ).symm p = (p.1, φ p.1 p.2) := rfl

/-- Twisted diagonal neighbor embedding `(u', h₂) ↦ (u', σ u u' h₂)`. -/
def strongBundleDiagEmb (σ : V → V → (H ≃g H)) (u : V) : (V × W) ↪ V × W where
  toFun q := (q.1, σ u q.1 q.2)
  inj' q₁ q₂ h := by
    dsimp only at h; rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
    have h1 : a₁ = a₂ := congrArg Prod.fst h; subst h1
    exact Prod.ext rfl ((σ u a₁).injective (congrArg Prod.snd h))

@[simp] lemma strongBundleDiagEmb_apply (σ : V → V → (H ≃g H)) (u : V) (q : V × W) :
    strongBundleDiagEmb σ u q = (q.1, σ u q.1 q.2) := rfl

/-- Twisted horizontal neighbor embedding `u' ↦ (u', σ u u' v)`. -/
def strongBundleHorizEmb (σ : V → V → (H ≃g H)) (u : V) (v : W) : V ↪ V × W where
  toFun u' := (u', σ u u' v)
  inj' _ _ h := congrArg Prod.fst h

@[simp] lemma strongBundleHorizEmb_apply (σ : V → V → (H ≃g H)) (u u' : V) (v : W) :
    strongBundleHorizEmb σ u v u' = (u', σ u u' v) := rfl

/-- Vertical fiber neighbor embedding `v' ↦ (u, v')`. -/
def strongBundleVertEmb (u : V) : W ↪ V × W where
  toFun v' := (u, v')
  inj' _ _ h := congrArg Prod.snd h

@[simp] lemma strongBundleVertEmb_apply (u : V) (v' : W) :
    strongBundleVertEmb u v' = (u, v') := rfl

lemma strongBundle_disj_diag_horiz (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (u : V) (v : W)
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet v)] :
    Disjoint ((G.neighborFinset u ×ˢ H.neighborFinset v).map (strongBundleDiagEmb σ u))
      ((G.neighborFinset u).map (strongBundleHorizEmb σ u v)) := by
  rw [Finset.disjoint_left]; intro p hp₁ hp₂
  simp only [Finset.mem_map, Finset.mem_product, mem_neighborFinset, strongBundleDiagEmb_apply,
    strongBundleHorizEmb_apply] at hp₁ hp₂
  obtain ⟨⟨u₁, h₂⟩, ⟨_, hh₂⟩, hp₁⟩ := hp₁; obtain ⟨u₂, _, hp₂⟩ := hp₂
  have hu : u₁ = u₂ := congrArg Prod.fst (hp₁.trans hp₂.symm); subst hu
  exact H.loopless.irrefl v
    (((σ u u₁).injective (congrArg Prod.snd (hp₁.trans hp₂.symm))) ▸ hh₂)

lemma strongBundle_disj_vert (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (u : V) (v : W)
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet v)] :
    Disjoint
      (((G.neighborFinset u ×ˢ H.neighborFinset v).map (strongBundleDiagEmb σ u)).disjUnion
        ((G.neighborFinset u).map (strongBundleHorizEmb σ u v))
        (strongBundle_disj_diag_horiz G H σ u v))
      ((H.neighborFinset v).map (strongBundleVertEmb u)) := by
  rw [Finset.disjoint_left]; intro p hp₁ hp₂
  simp only [Finset.mem_disjUnion, Finset.mem_map, Finset.mem_product, mem_neighborFinset,
    strongBundleDiagEmb_apply, strongBundleHorizEmb_apply, strongBundleVertEmb_apply] at hp₁ hp₂
  obtain ⟨v', _, rfl⟩ := hp₂
  rcases hp₁ with ⟨⟨u', _⟩, ⟨hu', _⟩, h⟩ | ⟨u', hu', h⟩ <;>
    exact hu'.ne (congrArg Prod.fst h).symm

/-- Canonical `Fintype` instance on a neighbor set in `G.strongBundle H σ hσ` when `G` is locally
finite at `x.1` and `H` is locally finite at `x.2`. -/
instance strongBundleFintypeNeighborSet (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    (x : V × W) [Fintype (G.neighborSet x.1)] [Fintype (H.neighborSet x.2)] :
    Fintype ((G.strongBundle H σ hσ).neighborSet x) :=
  Fintype.ofEquiv
    ((((G.neighborFinset x.1 ×ˢ H.neighborFinset x.2).map (strongBundleDiagEmb σ x.1)).disjUnion
      ((G.neighborFinset x.1).map (strongBundleHorizEmb σ x.1 x.2))
      (strongBundle_disj_diag_horiz G H σ x.1 x.2)).disjUnion
      ((H.neighborFinset x.2).map (strongBundleVertEmb x.1))
      (strongBundle_disj_vert G H σ x.1 x.2))
    ((Equiv.refl _).subtypeEquiv fun y ↦ by
      rcases x with ⟨u, v⟩; rcases y with ⟨u', v'⟩
      simp only [Finset.mem_disjUnion, Finset.mem_map, Finset.mem_product, mem_neighborFinset,
        strongBundleDiagEmb_apply, strongBundleHorizEmb_apply, strongBundleVertEmb_apply,
        Prod.mk.injEq, Equiv.refl_apply, mem_neighborSet, strongBundle_adj_iff_three_cases,
        Prod.exists]
      refine ⟨?_, ?_⟩
      · rintro ((⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩) | ⟨b, hb, rfl, rfl⟩)
        · exact Or.inl ⟨ha, b, hb, rfl⟩
        · exact Or.inr (Or.inr ⟨ha, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, hb⟩)
      · rintro (⟨ha, b, hb, rfl⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩)
        · exact Or.inl (Or.inl ⟨u', b, ⟨ha, hb⟩, rfl, rfl⟩)
        · exact Or.inr ⟨v', hb, rfl, rfl⟩
        · exact Or.inl (Or.inr ⟨u', ha, rfl, rfl⟩))

/-- Explicit disjoint-union decomposition of the neighbor finset of `(u, v)` in
`G.strongBundle H σ hσ`. -/
theorem neighborFinset_strongBundle (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    (u : V) (v : W) [Fintype (G.neighborSet u)] [Fintype (H.neighborSet v)]
    [Fintype ((G.strongBundle H σ hσ).neighborSet (u, v))] :
    (G.strongBundle H σ hσ).neighborFinset (u, v) =
      (((G.neighborFinset u ×ˢ H.neighborFinset v).map (strongBundleDiagEmb σ u)).disjUnion
        ((G.neighborFinset u).map (strongBundleHorizEmb σ u v))
        (strongBundle_disj_diag_horiz G H σ u v)).disjUnion
        ((H.neighborFinset v).map (strongBundleVertEmb u))
        (strongBundle_disj_vert G H σ u v) := by
  ext ⟨u', v'⟩
  simp only [mem_neighborFinset, strongBundle_adj_iff_three_cases, Finset.mem_disjUnion,
    Finset.mem_map, Finset.mem_product, strongBundleDiagEmb_apply, strongBundleHorizEmb_apply,
    strongBundleVertEmb_apply, Prod.mk.injEq, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro (⟨ha, b, hb, rfl⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩)
    · exact Or.inl (Or.inl ⟨u', b, ⟨ha, hb⟩, rfl, rfl⟩)
    · exact Or.inr ⟨v', hb, rfl, rfl⟩
    · exact Or.inl (Or.inr ⟨u', ha, rfl, rfl⟩)
  · rintro ((⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩) | ⟨b, hb, rfl, rfl⟩)
    · exact Or.inl ⟨ha, b, hb, rfl⟩
    · exact Or.inr (Or.inr ⟨ha, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, hb⟩)

/-- Degree formula at `(u, v)` in a strong graph bundle `G.strongBundle H σ hσ`:
$\deg_{G \boxtimes^\sigma H}(u, v) = \deg_G(u)\deg_H(v) + \deg_G(u) + \deg_H(v)$. -/
theorem degree_strongBundle (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V → V → (H ≃g H)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm)
    (u : V) (v : W) [Fintype (G.neighborSet u)] [Fintype (H.neighborSet v)]
    [Fintype ((G.strongBundle H σ hσ).neighborSet (u, v))] :
    (G.strongBundle H σ hσ).degree (u, v) =
      G.degree u * H.degree v + G.degree u + H.degree v := by
  rw [degree, neighborFinset_strongBundle, Finset.card_disjUnion, Finset.card_disjUnion,
    Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_product]
  rfl

/-- If `G` is `d₁`-regular and `H` is `d₂`-regular, then `G.strongBundle H σ hσ` is
`(d₁ * d₂ + d₁ + d₂)`-regular. -/
theorem IsRegularOfDegree.strongBundle {σ : V → V → (H ≃g H)}
    {hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ v u = (σ u v).symm}
    [LocallyFinite G] [LocallyFinite H] [LocallyFinite (G.strongBundle H σ hσ)]
    {d₁ d₂ : ℕ} (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (G.strongBundle H σ hσ).IsRegularOfDegree (d₁ * d₂ + d₁ + d₂) := by
  rintro ⟨u, v⟩; rw [degree_strongBundle, hG u, hH v]

end StrongBundle

/-! ### 2. Cyclic $\ell$-Shifts on Cycle Graphs -/

section CycleShift

/-- Modular cyclic $\ell$-shift on `Fin n`, sending `i` to `((i : ℤ) + ℓ).natMod n`. -/
def cycleShiftFun (n : ℕ) (ℓ : ℤ) (i : Fin n) : Fin n :=
  ⟨((i : ℤ) + ℓ).natMod n, Int.natMod_lt i.pos.ne'⟩

lemma cycleShiftFun_def (n : ℕ) (ℓ : ℤ) (i : Fin n) :
    cycleShiftFun n ℓ i = ⟨((i : ℤ) + ℓ).natMod n, Int.natMod_lt i.pos.ne'⟩ := rfl

@[simp, grind =]
lemma cycleShiftFun_val (n : ℕ) (ℓ : ℤ) (i : Fin n) :
    (cycleShiftFun n ℓ i).val = ((i : ℤ) + ℓ).natMod n := rfl

lemma coe_cycleShiftFun (n : ℕ) (ℓ : ℤ) (i : Fin n) :
    ((cycleShiftFun n ℓ i : ℕ) : ℤ) = ((i : ℤ) + ℓ) % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_pos.mpr i.pos).ne')

@[simp, grind =]
lemma cycleShiftFun_zero (n : ℕ) (i : Fin n) : cycleShiftFun n 0 i = i := by
  apply Fin.ext; rw [← Int.ofNat_inj, coe_cycleShiftFun, add_zero]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg i.val) (Nat.cast_lt.mpr i.isLt)

lemma cycleShiftFun_add (n : ℕ) (ℓ₁ ℓ₂ : ℤ) (i : Fin n) :
    cycleShiftFun n ℓ₁ (cycleShiftFun n ℓ₂ i) = cycleShiftFun n (ℓ₁ + ℓ₂) i := by
  apply Fin.ext
  rw [← Int.ofNat_inj, coe_cycleShiftFun, coe_cycleShiftFun, coe_cycleShiftFun,
    Int.emod_add_emod, add_assoc, add_comm ℓ₂ ℓ₁]

lemma cycleShiftFun_mod (n : ℕ) (ℓ : ℤ) (i : Fin n) :
    cycleShiftFun n (ℓ % (n : ℤ)) i = cycleShiftFun n ℓ i := by
  apply Fin.ext; rw [← Int.ofNat_inj, coe_cycleShiftFun, coe_cycleShiftFun, Int.add_emod_emod]

private lemma cycleShiftFun_one_eq_add_one {m : ℕ} (x : Fin (m + 2)) :
    cycleShiftFun (m + 2) 1 x = x + 1 := by
  apply Fin.ext; rw [← Int.ofNat_inj, coe_cycleShiftFun, Fin.val_add, Fin.val_one' (m + 2)]
  push_cast; rfl

private lemma cycleShiftFun_map_add_one {m : ℕ} (ℓ : ℤ) (x : Fin (m + 2)) :
    cycleShiftFun (m + 2) ℓ (x + 1) = cycleShiftFun (m + 2) ℓ x + 1 := by
  rw [← cycleShiftFun_one_eq_add_one, cycleShiftFun_add, add_comm ℓ 1, ← cycleShiftFun_add,
    cycleShiftFun_one_eq_add_one]

/-- The cyclic $\ell$-shift automorphism of `cycleGraph n` for any `n : ℕ` and `ℓ : ℤ`. -/
def cycleShiftIso (n : ℕ) (ℓ : ℤ) : cycleGraph n ≃g cycleGraph n where
  toFun := cycleShiftFun n ℓ
  invFun := cycleShiftFun n (-ℓ)
  left_inv i := by rw [cycleShiftFun_add, neg_add_cancel, cycleShiftFun_zero]
  right_inv i := by rw [cycleShiftFun_add, add_neg_cancel, cycleShiftFun_zero]
  map_rel_iff' {a b} := by
    match n with
    | 0 => exact a.elim0
    | 1 => simp [cycleGraph_one_adj]
    | m + 2 =>
      let e : Fin (m + 2) ≃ Fin (m + 2) :=
        { toFun := cycleShiftFun (m + 2) ℓ
          invFun := cycleShiftFun (m + 2) (-ℓ)
          left_inv := fun i ↦ by rw [cycleShiftFun_add, neg_add_cancel, cycleShiftFun_zero]
          right_inv := fun i ↦ by rw [cycleShiftFun_add, add_neg_cancel, cycleShiftFun_zero] }
      simp only [Equiv.coe_fn_mk, cycleGraph_adj, sub_eq_iff_eq_add', ← cycleShiftFun_map_add_one]
      exact or_congr e.injective.eq_iff e.injective.eq_iff

lemma cycleShiftIso_def (n : ℕ) (ℓ : ℤ) (i : Fin n) :
    cycleShiftIso n ℓ i = cycleShiftFun n ℓ i := rfl

/-- Value-coordinate evaluation of `cycleShiftIso n ℓ` at `i : Fin n`. -/
@[simp, grind =] theorem cycleShiftIso_apply_val (n : ℕ) (ℓ : ℤ) (i : Fin n) :
    (cycleShiftIso n ℓ i).val = ((i : ℤ) + ℓ).natMod n := rfl

/-- The `0`-shift on `cycleGraph n` is the identity isomorphism `Iso.refl`. -/
@[simp, grind =]
theorem cycleShiftIso_zero (n : ℕ) : cycleShiftIso n 0 = Iso.refl := by
  ext i; exact congrArg Fin.val (cycleShiftFun_zero n i)

/-- Cyclic shifts compose additively: shifting by `ℓ₂` then `ℓ₁` equals shifting by `ℓ₁ + ℓ₂`. -/
theorem cycleShiftIso_add (n : ℕ) (ℓ₁ ℓ₂ : ℤ) :
    cycleShiftIso n (ℓ₁ + ℓ₂) = (cycleShiftIso n ℓ₁).comp (cycleShiftIso n ℓ₂) := by
  ext i; exact congrArg Fin.val (cycleShiftFun_add n ℓ₁ ℓ₂ i).symm

/-- The inverse of the cyclic `ℓ`-shift on `cycleGraph n` is the `(-ℓ)`-shift. -/
@[simp, grind =]
theorem cycleShiftIso_symm (n : ℕ) (ℓ : ℤ) :
    (cycleShiftIso n ℓ).symm = cycleShiftIso n (-ℓ) := by ext i; rfl

/-- Cyclic shifts on `cycleGraph n` depend on `ℓ` only modulo `(n : ℤ)`. -/
@[simp, grind =]
theorem cycleShiftIso_mod (n : ℕ) (ℓ : ℤ) :
    cycleShiftIso n (ℓ % (n : ℤ)) = cycleShiftIso n ℓ := by
  ext i; exact congrArg Fin.val (cycleShiftFun_mod n ℓ i)

end CycleShift

/-! ### 3. Single-Twist Cycle Bundles, Monodromy Normal Form, and Degree-8 Regularity -/

section CycleStrongBundle

variable {W : Type*} {H : SimpleGraph W}

/-- Single-seam edge transition family on `Fin m` (`3 ≤ m`) returning `α` on the forward closing
edge `(m - 1, 0)`, `α.symm` on the reverse closing edge `(0, m - 1)`, and `Iso.refl` on all other
pairs. -/
def cycleTwist (m : ℕ) (hm : 3 ≤ m) (α : H ≃g H) (u v : Fin m) : H ≃g H :=
  if u = ⟨m - 1, by omega⟩ ∧ v = ⟨0, by omega⟩ then α
  else if u = ⟨0, by omega⟩ ∧ v = ⟨m - 1, by omega⟩ then α.symm
  else Iso.refl

lemma cycleTwist_def (m : ℕ) (hm : 3 ≤ m) (α : H ≃g H) (u v : Fin m) :
    cycleTwist m hm α u v =
      if u = ⟨m - 1, by omega⟩ ∧ v = ⟨0, by omega⟩ then α
      else if u = ⟨0, by omega⟩ ∧ v = ⟨m - 1, by omega⟩ then α.symm
      else Iso.refl := rfl

/-- Value-coordinate characterization of `cycleTwist`. -/
theorem cycleTwist_eq_ite_val (m : ℕ) (hm : 3 ≤ m) (α : H ≃g H) (u v : Fin m) :
    cycleTwist m hm α u v =
      if u.val + 1 = m ∧ v.val = 0 then α
      else if u.val = 0 ∧ v.val + 1 = m then α.symm
      else Iso.refl := by
  have h1 : (u = ⟨m - 1, by omega⟩ ∧ v = ⟨0, by omega⟩) ↔ (u.val + 1 = m ∧ v.val = 0) := by
    simp only [Fin.ext_iff]; omega
  have h2 : (u = ⟨0, by omega⟩ ∧ v = ⟨m - 1, by omega⟩) ↔ (u.val = 0 ∧ v.val + 1 = m) := by
    simp only [Fin.ext_iff]; omega
  simp only [cycleTwist_def, h1, h2]

@[simp, grind =] theorem cycleTwist_last_zero (m : ℕ) (hm : 3 ≤ m) (α : H ≃g H) :
    cycleTwist m hm α ⟨m - 1, by omega⟩ ⟨0, by omega⟩ = α := by simp [cycleTwist_def]

@[simp, grind =] theorem cycleTwist_zero_last (m : ℕ) (hm : 3 ≤ m) (α : H ≃g H) :
    cycleTwist m hm α ⟨0, by omega⟩ ⟨m - 1, by omega⟩ = α.symm := by
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by simp only [ne_eq, Fin.ext_iff]; omega
  simp [cycleTwist_def, hne]

lemma cycleTwist_of_val_add_one_eq {m : ℕ} (hm : 3 ≤ m) (α : H ≃g H) {u v : Fin m}
    (hu : u.val + 1 = m) (hv : v.val = 0) : cycleTwist m hm α u v = α := by
  rw [cycleTwist_eq_ite_val, ite_eq_left ⟨hu, hv⟩]

lemma cycleTwist_of_val_eq_zero {m : ℕ} (hm : 3 ≤ m) (α : H ≃g H) {u v : Fin m}
    (hu : u.val = 0) (hv : v.val + 1 = m) : cycleTwist m hm α u v = α.symm := by
  have hnot : ¬ (u.val + 1 = m ∧ v.val = 0) := by omega
  rw [cycleTwist_eq_ite_val, ite_eq_right hnot, ite_eq_left ⟨hu, hv⟩]

/-- Along every edge of the spanning path `pathGraph m` (`3 ≤ m`), `cycleTwist` is `Iso.refl`. -/
theorem cycleTwist_eq_refl_of_pathGraph_adj {m : ℕ} (hm : 3 ≤ m) (α : H ≃g H) {u v : Fin m}
    (huv : (pathGraph m).Adj u v) : cycleTwist m hm α u v = Iso.refl := by
  rw [pathGraph_adj] at huv
  have h1 : ¬ (u.val + 1 = m ∧ v.val = 0) := by omega
  have h2 : ¬ (u.val = 0 ∧ v.val + 1 = m) := by omega
  rw [cycleTwist_eq_ite_val, ite_eq_right h1, ite_eq_right h2]

@[simp] theorem cycleTwist_refl (m : ℕ) (hm : 3 ≤ m) (u v : Fin m) :
    cycleTwist m hm (Iso.refl : H ≃g H) u v = Iso.refl := by rw [cycleTwist_def]; split_ifs <;> rfl

/-- Reversing the endpoint order inverts `cycleTwist` for all `u, v : Fin m` when `3 ≤ m`. -/
theorem cycleTwist_symm (m : ℕ) (hm : 3 ≤ m) (α : H ≃g H) (u v : Fin m) :
    cycleTwist m hm α v u = (cycleTwist m hm α u v).symm := by
  rw [cycleTwist_eq_ite_val, cycleTwist_eq_ite_val]
  by_cases h1 : u.val + 1 = m ∧ v.val = 0
  · have hn1 : ¬ (v.val + 1 = m ∧ u.val = 0) := by omega
    rw [ite_eq_left h1, ite_eq_right hn1, ite_eq_left ⟨h1.2, h1.1⟩]
  · by_cases h2 : u.val = 0 ∧ v.val + 1 = m
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨h2.2, h2.1⟩]; ext w; rfl
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 ⟨h.2, h.1⟩),
        ite_eq_right (fun h ↦ h1 ⟨h.2, h.1⟩)]; rfl

/-- Single-twist strong graph bundle $C_m \boxtimes^\alpha H$ over `cycleGraph m` (`3 ≤ m`),
with trivial transitions along `pathGraph m` and twist `α` across the seam `(m - 1, 0)`. -/
def cycleStrongBundle (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W) (α : H ≃g H) :
    SimpleGraph (Fin m × W) :=
  (cycleGraph m).strongBundle H (cycleTwist m hm α) (fun u v _ ↦ cycleTwist_symm m hm α u v)

lemma cycleStrongBundle_def (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W) (α : H ≃g H) :
    cycleStrongBundle m hm H α =
      (cycleGraph m).strongBundle H (cycleTwist m hm α)
        (fun u v _ ↦ cycleTwist_symm m hm α u v) := rfl

@[simp, grind =]
lemma cycleStrongBundle_adj {m : ℕ} {hm : 3 ≤ m} {α : H ≃g H} {x y : Fin m × W} :
    (cycleStrongBundle m hm H α).Adj x y ↔
      (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨
      ((cycleGraph m).Adj x.1 y.1 ∧
        (y.2 = cycleTwist m hm α x.1 y.1 x.2 ∨
          H.Adj (cycleTwist m hm α x.1 y.1 x.2) y.2)) := Iff.rfl

/-- Decidability of adjacency in `cycleStrongBundle m hm H α`. -/
instance instDecidableRelCycleStrongBundleAdj (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W)
    (α : H ≃g H) [DecidableEq W] [DecidableRel H.Adj] :
    DecidableRel (cycleStrongBundle m hm H α).Adj :=
  inferInstanceAs <| DecidableRel ((cycleGraph m).strongBundle H _ _).Adj

/-- With the identity twist `Iso.refl`, `cycleStrongBundle m hm H Iso.refl` equals
`cycleGraph m ⊠ H`. -/
@[simp]
theorem cycleStrongBundle_refl (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W) :
    cycleStrongBundle m hm H Iso.refl = cycleGraph m ⊠ H := by
  rw [cycleStrongBundle_def,
    strongBundle_congr (σ₂ := fun _ _ ↦ Iso.refl) (hσ₂ := fun ⦃_ _⦄ _ ↦ rfl)
      (fun u v _ ↦ cycleTwist_refl m hm u v),
    strongBundle_const_refl]

private lemma cycleGraph_adj_iff_pathGraph_or_seam {m : ℕ} (hm : 3 ≤ m) {u v : Fin m} :
    (cycleGraph m).Adj u v ↔
      (pathGraph m).Adj u v ∨ (u.val + 1 = m ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val + 1 = m) := by
  rw [cycleGraph_adj', pathGraph_adj]
  have hsub : ∀ a b : Fin m, (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = m) := by
    intro a b
    by_cases hle : b ≤ a
    · rw [Fin.sub_val_of_le hle]; have : b.val ≤ a.val := hle; omega
    · have hlt : a < b := not_le.mp hle
      rw [Fin.coe_sub_iff_lt.mpr hlt]; have : a.val < b.val := hlt; omega
  rw [hsub u v, hsub v u]; tauto

/-- The untwisted path strong product `pathGraph m ⊠ H` is a spanning subgraph of every single-twist
cycle bundle `cycleStrongBundle m hm H α` (`3 ≤ m`). -/
theorem pathGraph_strongProd_le_cycleStrongBundle (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W)
    (α : H ≃g H) : pathGraph m ⊠ H ≤ cycleStrongBundle m hm H α := by
  intro x y hxy
  rw [strongProd_adj_iff_three_cases] at hxy; rw [cycleStrongBundle_adj]
  rcases hxy with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · refine Or.inr ⟨pathGraph_le_cycleGraph h1, Or.inl ?_⟩
    rw [cycleTwist_eq_refl_of_pathGraph_adj hm α h1]; exact h2.symm
  · refine Or.inr ⟨pathGraph_le_cycleGraph h1, Or.inr ?_⟩
    rw [cycleTwist_eq_refl_of_pathGraph_adj hm α h1]; exact h2

/-- Exact decomposition of edges in `cycleStrongBundle m hm H α` into edges of `pathGraph m ⊠ H`
and `α`-twisted seam edges between fibers `m - 1` and `0`. -/
theorem cycleStrongBundle_adj_iff_path_or_seam {m : ℕ} (hm : 3 ≤ m) {α : H ≃g H}
    {x y : Fin m × W} :
    (cycleStrongBundle m hm H α).Adj x y ↔
      (pathGraph m ⊠ H).Adj x y ∨
      (x.1.val + 1 = m ∧ y.1.val = 0 ∧ (y.2 = α x.2 ∨ H.Adj (α x.2) y.2)) ∨
      (x.1.val = 0 ∧ y.1.val + 1 = m ∧ (y.2 = α.symm x.2 ∨ H.Adj (α.symm x.2) y.2)) := by
  rw [cycleStrongBundle_adj, cycleGraph_adj_iff_pathGraph_or_seam hm,
    strongProd_adj_iff_three_cases]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨hpath | ⟨hu, hv⟩ | ⟨hu, hv⟩, h2⟩)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · rw [cycleTwist_eq_refl_of_pathGraph_adj hm α hpath, RelIso.refl_apply] at h2
      exact h2.elim (fun h ↦ Or.inl (Or.inr (Or.inl ⟨h.symm, hpath⟩)))
        (fun h ↦ Or.inl (Or.inr (Or.inr ⟨hpath, h⟩)))
    · rw [cycleTwist_of_val_add_one_eq hm α hu hv] at h2; exact Or.inr (Or.inl ⟨hu, hv, h2⟩)
    · rw [cycleTwist_of_val_eq_zero hm α hu hv] at h2; exact Or.inr (Or.inr ⟨hu, hv, h2⟩)
  · rintro ((⟨h1, h2⟩ | ⟨h2, hpath⟩ | ⟨hpath, h2⟩) | ⟨hu, hv, h2⟩ | ⟨hu, hv, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨Or.inl hpath, Or.inl ?_⟩
      rw [cycleTwist_eq_refl_of_pathGraph_adj hm α hpath]; exact h2.symm
    · refine Or.inr ⟨Or.inl hpath, Or.inr ?_⟩
      rw [cycleTwist_eq_refl_of_pathGraph_adj hm α hpath]; exact h2
    · exact Or.inr ⟨Or.inr (Or.inl ⟨hu, hv⟩), (cycleTwist_of_val_add_one_eq hm α hu hv).symm ▸ h2⟩
    · exact Or.inr ⟨Or.inr (Or.inr ⟨hu, hv⟩), (cycleTwist_of_val_eq_zero hm α hu hv).symm ▸ h2⟩

private lemma cycleGraph_adj_rev {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    (cycleGraph m).Adj u.rev v.rev ↔ (cycleGraph m).Adj u v := by
  rw [cycleGraph_adj_iff_pathGraph_or_seam hm, cycleGraph_adj_iff_pathGraph_or_seam hm,
    pathGraph_adj, pathGraph_adj, Fin.val_rev, Fin.val_rev]
  have := u.isLt; have := v.isLt; omega

private lemma cycleTwist_rev {m : ℕ} (hm : 3 ≤ m) (α : H ≃g H) (u v : Fin m) :
    cycleTwist m hm α.symm u.rev v.rev = cycleTwist m hm α u v := by
  rw [cycleTwist_eq_ite_val, cycleTwist_eq_ite_val, Fin.val_rev, Fin.val_rev]
  have := u.isLt; have := v.isLt
  have h1 : (m - (u.val + 1) + 1 = m ∧ m - (v.val + 1) = 0) ↔ (u.val = 0 ∧ v.val + 1 = m) := by
    omega
  have h2 : (m - (u.val + 1) = 0 ∧ m - (v.val + 1) + 1 = m) ↔ (u.val + 1 = m ∧ v.val = 0) := by
    omega
  by_cases ha : u.val + 1 = m ∧ v.val = 0
  · have hna : ¬ (u.val = 0 ∧ v.val + 1 = m) := by omega
    rw [ite_eq_right (mt h1.mp hna), ite_eq_left (h2.mpr ha), ite_eq_left ha]; ext w; rfl
  · by_cases hb : u.val = 0 ∧ v.val + 1 = m
    · rw [ite_eq_left (h1.mpr hb), ite_eq_right ha, ite_eq_left hb]
    · rw [ite_eq_right (mt h1.mp hb), ite_eq_right (mt h2.mp ha), ite_eq_right ha, ite_eq_right hb]

/-- Reversing the base cycle (`u ↦ u.rev`) yields a canonical involutive isomorphism
`cycleStrongBundle m hm H α ≃g cycleStrongBundle m hm H α.symm`. -/
def cycleStrongBundleRevIso (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W) (α : H ≃g H) :
    cycleStrongBundle m hm H α ≃g cycleStrongBundle m hm H α.symm where
  toEquiv := Equiv.prodCongr Fin.revPerm (Equiv.refl W)
  map_rel_iff' {x y} := by
    rcases x with ⟨u, w₁⟩; rcases y with ⟨v, w₂⟩
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Fin.revPerm_apply, Equiv.refl_apply,
      cycleStrongBundle_adj, Fin.rev_inj, cycleGraph_adj_rev hm, cycleTwist_rev hm α]

@[simp, grind =] lemma cycleStrongBundleRevIso_apply (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W)
    (α : H ≃g H) (p : Fin m × W) :
    cycleStrongBundleRevIso m hm H α p = (p.1.rev, p.2) := rfl

@[simp, grind =] lemma cycleStrongBundleRevIso_symm_apply (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W)
    (α : H ≃g H) (p : Fin m × W) :
    (cycleStrongBundleRevIso m hm H α).symm p = (p.1.rev, p.2) := rfl

/-- Conjugating every fiber by `β : H ≃g H` yields an isomorphism
`cycleStrongBundle m hm H α ≃g cycleStrongBundle m hm H (β.symm.comp (α.comp β))`. -/
def cycleStrongBundleConjIso (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W) (α β : H ≃g H) :
    cycleStrongBundle m hm H α ≃g
      cycleStrongBundle m hm H (β.symm.comp (α.comp β)) where
  toEquiv := (strongBundleGaugeIso (cycleGraph m) H (cycleTwist m hm α)
    (fun u v _ ↦ cycleTwist_symm m hm α u v) (fun _ ↦ β)).toEquiv
  map_rel_iff' {x y} := by
    have hcongr :
        (cycleGraph m).strongBundle H
            (fun u v ↦ β.symm.comp ((cycleTwist m hm α u v).comp β))
            (gaugeTwist_symm (fun u v _ ↦ cycleTwist_symm m hm α u v) (fun _ ↦ β)) =
          cycleStrongBundle m hm H (β.symm.comp (α.comp β)) := by
      rw [cycleStrongBundle_def]; refine strongBundle_congr fun u v _ ↦ ?_
      rw [cycleTwist_def, cycleTwist_def]; split_ifs with h1 h2
      · rfl
      · ext w; simp
      · ext w; simp
    exact hcongr ▸ (strongBundleGaugeIso (cycleGraph m) H (cycleTwist m hm α)
      (fun u v _ ↦ cycleTwist_symm m hm α u v) (fun _ ↦ β)).map_rel_iff

@[simp, grind =] lemma cycleStrongBundleConjIso_apply (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W)
    (α β : H ≃g H) (p : Fin m × W) :
    cycleStrongBundleConjIso m hm H α β p = (p.1, β.symm p.2) := rfl

@[simp, grind =] lemma cycleStrongBundleConjIso_symm_apply (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W)
    (α β : H ≃g H) (p : Fin m × W) :
    (cycleStrongBundleConjIso m hm H α β).symm p = (p.1, β p.2) := rfl

/-- Cumulative fiber transport $\sigma_{k-1, k} \circ \dots \circ \sigma_{0, 1}$ from fiber `0` to
fiber `k` along the spanning path $0 \to 1 \to \dots \to k$ of `cycleGraph m`. -/
def cyclePathTransport {m : ℕ} (σ : Fin m → Fin m → (H ≃g H)) :
    (k : ℕ) → k < m → (H ≃g H)
  | 0, _ => Iso.refl
  | k + 1, hk =>
      (σ ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).comp
        (cyclePathTransport σ k (Nat.lt_of_succ_lt hk))

@[simp, grind =] lemma cyclePathTransport_zero {m : ℕ} (σ : Fin m → Fin m → (H ≃g H))
    (h₀ : 0 < m) : cyclePathTransport σ 0 h₀ = Iso.refl := rfl

@[simp, grind =] lemma cyclePathTransport_succ {m : ℕ} (σ : Fin m → Fin m → (H ≃g H))
    (k : ℕ) (hk : k + 1 < m) :
    cyclePathTransport σ (k + 1) hk =
      (σ ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).comp
        (cyclePathTransport σ k (Nat.lt_of_succ_lt hk)) := rfl

/-- The **cycle monodromy** automorphism
$\sigma_{m-1, 0} \circ \sigma_{m-2, m-1} \circ \dots \circ \sigma_{0, 1}$ around the oriented cycle
$0 \to 1 \to \dots \to m - 1 \to 0$ of `cycleGraph m` (`3 ≤ m`). -/
def cycleMonodromy (m : ℕ) (hm : 3 ≤ m) (σ : Fin m → Fin m → (H ≃g H)) : H ≃g H :=
  (σ ⟨m - 1, by omega⟩ ⟨0, by omega⟩).comp (cyclePathTransport σ (m - 1) (by omega))

lemma cycleMonodromy_def (m : ℕ) (hm : 3 ≤ m) (σ : Fin m → Fin m → (H ≃g H)) :
    cycleMonodromy m hm σ =
      (σ ⟨m - 1, by omega⟩ ⟨0, by omega⟩).comp (cyclePathTransport σ (m - 1) (by omega)) := rfl

private lemma cyclePathTransport_cycleTwist {m : ℕ} (hm : 3 ≤ m) (α : H ≃g H) :
    ∀ (k : ℕ) (hk : k < m), cyclePathTransport (cycleTwist m hm α) k hk = Iso.refl
  | 0, _ => rfl
  | k + 1, hk => by
    rw [cyclePathTransport_succ, cyclePathTransport_cycleTwist hm α k (Nat.lt_of_succ_lt hk),
      cycleTwist_eq_refl_of_pathGraph_adj hm α (pathGraph_adj.mpr (Or.inl rfl))]; rfl

/-- The monodromy of a single-twist transition family `cycleTwist m hm α` recovers `α`. -/
@[simp]
theorem cycleMonodromy_cycleTwist (m : ℕ) (hm : 3 ≤ m) (α : H ≃g H) :
    cycleMonodromy m hm (cycleTwist m hm α) = α := by
  rw [cycleMonodromy_def, cyclePathTransport_cycleTwist hm α (m - 1) (by omega),
    cycleTwist_last_zero, Iso.comp_refl]

/-- The monodromy of the constant identity transition family is `Iso.refl`. -/
@[simp]
theorem cycleMonodromy_const_refl (m : ℕ) (hm : 3 ≤ m) :
    cycleMonodromy m hm (fun _ _ ↦ (Iso.refl : H ≃g H)) = Iso.refl := by
  have h : (fun _ _ : Fin m ↦ (Iso.refl : H ≃g H)) = cycleTwist m hm Iso.refl := by ext; simp
  rw [h, cycleMonodromy_cycleTwist]

private lemma gaugeTwist_cyclePathTransport_eq_cycleTwist {m : ℕ} (hm : 3 ≤ m)
    (σ : Fin m → Fin m → (H ≃g H))
    (hσ : ∀ ⦃u v : Fin m⦄, (cycleGraph m).Adj u v → σ v u = (σ u v).symm)
    ⦃u v : Fin m⦄ (huv : (cycleGraph m).Adj u v) :
    (cyclePathTransport σ v.val v.isLt).symm.comp
        ((σ u v).comp (cyclePathTransport σ u.val u.isLt)) =
      cycleTwist m hm (cycleMonodromy m hm σ) u v := by
  let φ : Fin m → (H ≃g H) := fun x ↦ cyclePathTransport σ x.val x.isLt
  change (φ v).symm.comp ((σ u v).comp (φ u)) = cycleTwist m hm (cycleMonodromy m hm σ) u v
  have hstep : ∀ {a b : Fin m}, a.val + 1 = b.val →
      (φ b).symm.comp ((σ a b).comp (φ a)) = Iso.refl := by
    intro a b hab
    have hφb : φ b = (σ a b).comp (φ a) := by
      rcases a with ⟨k, hk⟩; rcases b with ⟨l, hl⟩; dsimp only at hab; subst hab
      exact cyclePathTransport_succ σ k hl
    ext w; simp [hφb]
  have hseam : ∀ {a b : Fin m}, a.val + 1 = m → b.val = 0 →
      (φ b).symm.comp ((σ a b).comp (φ a)) = cycleMonodromy m hm σ := by
    intro a b ha hb
    have ha' : a = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hb' : b = ⟨0, by omega⟩ := Fin.ext hb
    rw [ha', hb']; ext w; simp [φ, cycleMonodromy_def]
  rcases (cycleGraph_adj_iff_pathGraph_or_seam hm).mp huv with hpath | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [cycleTwist_eq_refl_of_pathGraph_adj hm _ hpath]
    exact (pathGraph_adj.mp hpath).elim hstep fun hba ↦ by
      rw [gaugeTwist_symm hσ φ huv.symm, hstep hba]; rfl
  · rw [cycleTwist_of_val_add_one_eq hm _ hu hv]; exact hseam hu hv
  · rw [cycleTwist_of_val_eq_zero hm _ hu hv, gaugeTwist_symm hσ φ huv.symm, hseam hv hu]

/-- **Single-twist normal form theorem for strong graph bundles over cycles**: for every `3 ≤ m` and
every strong bundle `(cycleGraph m).strongBundle H σ hσ`, trivializing fibers along the spanning
path $0 \to 1 \to \dots \to m - 1$ gives an explicit isomorphism onto the single-twist bundle
`cycleStrongBundle m hm H (cycleMonodromy m hm σ)`. -/
def cycleStrongBundleNormalIso (m : ℕ) (hm : 3 ≤ m) (H : SimpleGraph W)
    (σ : Fin m → Fin m → (H ≃g H))
    (hσ : ∀ ⦃u v : Fin m⦄, (cycleGraph m).Adj u v → σ v u = (σ u v).symm) :
    (cycleGraph m).strongBundle H σ hσ ≃g
      cycleStrongBundle m hm H (cycleMonodromy m hm σ) where
  toEquiv := (strongBundleGaugeIso (cycleGraph m) H σ hσ
    (fun u ↦ cyclePathTransport σ u.val u.isLt)).toEquiv
  map_rel_iff' {x y} := by
    have hcongr :
        (cycleGraph m).strongBundle H
            (fun u v ↦ (cyclePathTransport σ v.val v.isLt).symm.comp
              ((σ u v).comp (cyclePathTransport σ u.val u.isLt)))
            (gaugeTwist_symm hσ (fun u ↦ cyclePathTransport σ u.val u.isLt)) =
          cycleStrongBundle m hm H (cycleMonodromy m hm σ) := by
      rw [cycleStrongBundle_def]
      exact strongBundle_congr (gaugeTwist_cyclePathTransport_eq_cycleTwist hm σ hσ)
    exact hcongr ▸ (strongBundleGaugeIso (cycleGraph m) H σ hσ
      (fun u ↦ cyclePathTransport σ u.val u.isLt)).map_rel_iff

@[simp, grind =] lemma cycleStrongBundleNormalIso_apply (m : ℕ) (hm : 3 ≤ m)
    (H : SimpleGraph W) (σ : Fin m → Fin m → (H ≃g H))
    (hσ : ∀ ⦃u v : Fin m⦄, (cycleGraph m).Adj u v → σ v u = (σ u v).symm) (p : Fin m × W) :
    cycleStrongBundleNormalIso m hm H σ hσ p =
      (p.1, (cyclePathTransport σ p.1.val p.1.isLt).symm p.2) := rfl

@[simp, grind =] lemma cycleStrongBundleNormalIso_symm_apply (m : ℕ)
    (hm : 3 ≤ m) (H : SimpleGraph W) (σ : Fin m → Fin m → (H ≃g H))
    (hσ : ∀ ⦃u v : Fin m⦄, (cycleGraph m).Adj u v → σ v u = (σ u v).symm) (p : Fin m × W) :
    (cycleStrongBundleNormalIso m hm H σ hσ).symm p =
      (p.1, cyclePathTransport σ p.1.val p.1.isLt p.2) := rfl

private lemma isRegularOfDegree_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

/-- Vertex degree in `cycleStrongBundle m hm H α` (`3 ≤ m`): $\deg(u, v) = 3 \deg_H(v) + 2$. -/
theorem degree_cycleStrongBundle {m : ℕ} (hm : 3 ≤ m) (H : SimpleGraph W) (α : H ≃g H)
    (u : Fin m) (v : W) [Fintype (H.neighborSet v)]
    [inst : Fintype ((cycleStrongBundle m hm H α).neighborSet (u, v))] :
    (cycleStrongBundle m hm H α).degree (u, v) = 3 * H.degree v + 2 := by
  have hdeg : (cycleGraph m).degree u = 2 := isRegularOfDegree_two_cycleGraph hm u
  have h := @degree_strongBundle _ _ (cycleGraph m) H (cycleTwist m hm α)
    (fun a b _ ↦ cycleTwist_symm m hm α a b) u v _ _ inst
  change (cycleStrongBundle m hm H α).degree (u, v) = _ at h
  rw [hdeg] at h; omega

/-- If `H` is `d`-regular and `3 ≤ m`, then `cycleStrongBundle m hm H α` is
`(3 * d + 2)`-regular. -/
theorem IsRegularOfDegree.cycleStrongBundle {m : ℕ} (hm : 3 ≤ m) {α : H ≃g H}
    [LocallyFinite H] [LocallyFinite (SimpleGraph.cycleStrongBundle m hm H α)]
    {d : ℕ} (hH : H.IsRegularOfDegree d) :
    (SimpleGraph.cycleStrongBundle m hm H α).IsRegularOfDegree (3 * d + 2) := by
  rintro ⟨u, v⟩; rw [degree_cycleStrongBundle hm H α u v, hH v]

/-- **8-regularity of single-twist strong bundles of two cycles**: for all `3 ≤ m`, `3 ≤ n`, and
`α : cycleGraph n ≃g cycleGraph n`, `cycleStrongBundle m hm (cycleGraph n) α` is `8`-regular. -/
theorem isRegularOfDegree_eight_cycleStrongBundle {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (α : cycleGraph n ≃g cycleGraph n) :
    (cycleStrongBundle m hm (cycleGraph n) α).IsRegularOfDegree 8 :=
  (isRegularOfDegree_two_cycleGraph hn).cycleStrongBundle hm

/-- Every single-twist strong bundle `cycleStrongBundle m hm (cycleGraph n) α` with `3 ≤ m` and
`3 ≤ n` has maximum degree `8`. -/
theorem maxDegree_cycleStrongBundle_cycleGraph_eq_eight {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (α : cycleGraph n ≃g cycleGraph n) :
    (cycleStrongBundle m hm (cycleGraph n) α).maxDegree = 8 := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact (isRegularOfDegree_eight_cycleStrongBundle hm hn α).maxDegree_eq

/-- Every single-twist strong bundle `cycleStrongBundle m hm (cycleGraph n) α` with `3 ≤ m` and
`3 ≤ n` has minimum degree `8`. -/
theorem minDegree_cycleStrongBundle_cycleGraph_eq_eight {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (α : cycleGraph n ≃g cycleGraph n) :
    (cycleStrongBundle m hm (cycleGraph n) α).minDegree = 8 := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact (isRegularOfDegree_eight_cycleStrongBundle hm hn α).minDegree_eq

end CycleStrongBundle

/-! ### 4. Concrete Nontriviality and Seam-Twist Witnesses -/

section Witnesses

/-- Nontriviality witness: the cyclic `3`-shift on `cycleGraph 11` is not the identity
automorphism. -/
theorem cycleShiftIso_eleven_three_ne_refl : cycleShiftIso 11 3 ≠ Iso.refl := by
  intro h
  have h0 := congrArg Fin.val (DFunLike.congr_fun h (0 : Fin 11))
  simp only [cycleShiftIso_apply_val, Fin.val_zero, CharP.cast_eq_zero, zero_add,
    RelIso.refl_apply] at h0
  exact absurd h0 (by decide)

/-- Seam-twist witness on $C_4 \boxtimes^{\sigma_1} C_4$: across the twisted seam `3 → 0`, vertex
`(3, 0)` is adjacent to `(0, 1)` and `(0, 2)` and is **not** adjacent to `(0, 3)`. -/
theorem cycleStrongBundle_four_shift_one_adj_and_not_adj :
    (cycleStrongBundle 4 (by omega) (cycleGraph 4) (cycleShiftIso 4 1)).Adj (3, 0) (0, 1) ∧
    (cycleStrongBundle 4 (by omega) (cycleGraph 4) (cycleShiftIso 4 1)).Adj (3, 0) (0, 2) ∧
    ¬ (cycleStrongBundle 4 (by omega) (cycleGraph 4) (cycleShiftIso 4 1)).Adj (3, 0) (0, 3) := by
  decide

/-- Non-triviality of the twisted bundle graph: $C_4 \boxtimes^{\sigma_1} C_4$ is distinct as a
labeled graph on `Fin 4 × Fin 4` from the untwisted strong product `cycleGraph 4 ⊠ cycleGraph 4`. -/
theorem cycleStrongBundle_four_shift_one_ne_strongProd :
    cycleStrongBundle 4 (by omega) (cycleGraph 4) (cycleShiftIso 4 1) ≠
      cycleGraph 4 ⊠ cycleGraph 4 := by
  intro h
  have hadj : (cycleGraph 4 ⊠ cycleGraph 4).Adj (3, 0) (0, 3) := by decide
  rw [← h] at hadj
  exact cycleStrongBundle_four_shift_one_adj_and_not_adj.2.2 hadj

/-- Seam-twist witness on $C_4 \boxtimes^{\sigma_2} C_4$: across the twisted seam `3 → 0`, vertex
`(3, 0)` is adjacent to `(0, 1)` and is **not** adjacent to `(0, 0)`. -/
theorem cycleStrongBundle_four_shift_two_adj_and_not_adj :
    (cycleStrongBundle 4 (by omega) (cycleGraph 4) (cycleShiftIso 4 2)).Adj (3, 0) (0, 1) ∧
    ¬ (cycleStrongBundle 4 (by omega) (cycleGraph 4) (cycleShiftIso 4 2)).Adj (3, 0) (0, 0) := by
  decide

/-- Concrete 8-regularity witness on `m = 3, n = 11`: for every automorphism
`α : cycleGraph 11 ≃g cycleGraph 11` (in particular `cycleShiftIso 11 3`),
`cycleStrongBundle 3 (by omega) (cycleGraph 11) α` is regular of degree `8`. -/
theorem isRegularOfDegree_eight_cycleStrongBundle_three_eleven
    (α : cycleGraph 11 ≃g cycleGraph 11) :
    (cycleStrongBundle 3 (by omega) (cycleGraph 11) α).IsRegularOfDegree 8 :=
  isRegularOfDegree_eight_cycleStrongBundle (by omega) (by omega) α

end Witnesses

end SimpleGraph
