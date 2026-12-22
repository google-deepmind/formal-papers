module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.SimpleGraph.ImproperColoring
public import PaperLib.Combinatorics.StructuralDecomposition.FourColor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Models

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenListColor
import PaperLib.Combinatorics.StructuralDecomposition.GrotzschColoring
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarity
import PaperLib.Topology.Path.Arc
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Planarity Characterizations, Euler Edge Bounds, Grötzsch Coloring, and Planar List Coloring

Develops straight-line planarity (`SimpleGraph.IsStraightLinePlanar`), disjoint $k \cdot K_4$
graphs (`SimpleGraph.disjointCliqueFour`), Euler planar edge bounds
(`SimpleGraph.SatisfiesEulerPlanarBound`), and proper list coloring (`SimpleGraph.IsListColoring`,
`SimpleGraph.IsListColorable`, `SimpleGraph.IsChoosable`, `SimpleGraph.listChromaticNumber`) on
canonical `SimpleGraph` carriers; proves `IsWagnerPlanar ↔ IsKuratowskiPlanar` and Euler's planar
edge bound (`SimpleGraph.IsTopologicallyPlanar.satisfiesEulerPlanarBound`) unconditionally under
standard Lean axioms; establishes base cases under standard Lean axioms and sharpness
counterexamples (including the $11$-vertex
Grötzsch graph `SimpleGraph.grotzschGraph`); declares three canonical planar-graph `megatheorem`s
(Kuratowski--Fáry, Grötzsch's three-color theorem, and Thomassen's five-choosability theorem); and
derives their `@[megatheorem_corollary]` consequences.

## Main declarations

* Straight-line planarity & sharpness: `IsStraightLinePlanar`, `disjointCliqueFour`,
  `isStraightLinePlanar_disjointCliqueFour`, `indepNum_disjointCliqueFour`,
  `ceil_div_four_eq_indepNum_disjointCliqueFour`.
* standard Lean axioms Kuratowski--Wagner equivalence: `IsKuratowskiPlanar.isWagnerPlanar`,
  `isWagnerPlanar_iff_isKuratowskiPlanar`.
* Euler edge bounds & list coloring: `SatisfiesEulerPlanarBound`,
  `IsTopologicallyPlanar.satisfiesEulerPlanarBound`, `exists_degree_le_five`,
  `exists_degree_le_three_of_cliqueFree`, `IsListColoring`, `IsListColorable`, `IsChoosable`,
  `listChromaticNumber`, `isChoosable_iff_isImproperChoosable_zero`,
  `isChoosable_succ_of_degree_le`, `isChoosable_six_of_forall_induce_satisfiesEulerPlanarBound`,
  `isChoosable_four_of_forall_induce_satisfiesEulerPlanarBound_of_cliqueFree_three`,
  `le_mul_indepNum_of_colorable`, `cliqueFree_three_iff_cliqueNum_le_two`, `grotzschGraph`,
  `cliqueFree_three_grotzschGraph`, `not_colorable_three_grotzschGraph`.
* standard Lean axioms Thomassen five-choosability: `IsWagnerPlanar.isChoosable_five`,
  `IsTopologicallyPlanar.isChoosable_five`, `IsWagnerPlanar.listChromaticNumber_le_five`,
  `IsTopologicallyPlanar.listChromaticNumber_le_five`, `IsWagnerPlanar.colorable_five`,
  `IsTopologicallyPlanar.colorable_five`.
* Canonical `megatheorem`s: `IsKuratowskiPlanar.isStraightLinePlanar`,
  `IsWagnerPlanar.colorable_three_of_cliqueFree`, `IsWagnerPlanar.isChoosable_five`.
* `@[megatheorem_corollary]` consequences: `tfae_isTopologicallyPlanar`, Four-Color transfer &
  $\lceil |V|/4 \rceil \le \alpha(G)$, Grötzsch compactness & $\lceil |V|/3 \rceil \le \alpha(G)$,
  and Thomassen choice bounds.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Straight-Line Planarity and Disjoint Cliques $k \cdot K_4$ -/

section StraightLinePlanar

variable {V W : Type*}

/-- A simple graph `G` is *straight-line planar* (Fáry-planar) if there exists a vertex placement
`ν : V → ℂ` such that placing each edge along `_root_.Path.segment (ν u) (ν v)` yields a
topological planar drawing `G.IsPlanarDrawing`. -/
def IsStraightLinePlanar (G : SimpleGraph V) : Prop :=
  ∃ ν : V → ℂ, G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))

/-- Definitional expansion of `SimpleGraph.IsStraightLinePlanar`. -/
theorem isStraightLinePlanar_def (G : SimpleGraph V) :
    G.IsStraightLinePlanar =
      ∃ ν : V → ℂ, G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := rfl

@[simp, grind =]
theorem isStraightLinePlanar_iff {G : SimpleGraph V} :
    G.IsStraightLinePlanar ↔
      ∃ ν : V → ℂ, G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := Iff.rfl

/-- Every straight-line planar simple graph is topologically planar. -/
theorem IsStraightLinePlanar.isTopologicallyPlanar {G : SimpleGraph V}
    (hG : G.IsStraightLinePlanar) : G.IsTopologicallyPlanar :=
  let ⟨_, hD⟩ := hG; hD.isTopologicallyPlanar

/-- Spanning-subgraph monotonicity of straight-line planarity. -/
theorem IsStraightLinePlanar.mono {H G : SimpleGraph V} (hle : H ≤ G)
    (hG : G.IsStraightLinePlanar) : H.IsStraightLinePlanar :=
  let ⟨ν, hD⟩ := hG; ⟨ν, hD.mono hle⟩

private lemma Copy.isStraightLinePlanar {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    (hG : G.IsStraightLinePlanar) : H.IsStraightLinePlanar :=
  let ⟨ν, hD⟩ := hG; ⟨ν ∘ f, hD.comap_copy f⟩

/-- Every induced subgraph `G.induce s` of a straight-line planar simple graph `G` is straight-line
planar. -/
theorem IsStraightLinePlanar.induce {G : SimpleGraph V} (hG : G.IsStraightLinePlanar)
    (s : Set V) : (G.induce s).IsStraightLinePlanar :=
  (Copy.induce G s).isStraightLinePlanar hG

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsStraightLinePlanar`. -/
theorem Iso.isStraightLinePlanar_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    H.IsStraightLinePlanar ↔ G.IsStraightLinePlanar :=
  ⟨e.symm.toCopy.isStraightLinePlanar, e.toCopy.isStraightLinePlanar⟩

/-- The complete graph $K_4$ (`completeGraph (Fin 4)`) is straight-line planar. -/
theorem isStraightLinePlanar_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsStraightLinePlanar :=
  ⟨k4PlanarVertex, isPlanarDrawing_completeGraph_fin4⟩

/-- Every simple graph on a finite vertex type of cardinality at most `4` is straight-line
planar. -/
theorem isStraightLinePlanar_of_card_le_four [Finite V] (G : SimpleGraph V)
    (hcard : Nat.card V ≤ 4) : G.IsStraightLinePlanar := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let f : Copy G (completeGraph (Fin 4)) :=
    { toHom :=
        { toFun := fun v ↦ Fin.castLE hcard (e v)
          map_rel' := fun h ↦ (Fin.castLE_injective hcard).ne (e.injective.ne h.ne) }
      injective' := (Fin.castLE_injective hcard).comp e.injective }
  exact f.isStraightLinePlanar isStraightLinePlanar_completeGraph_fin4

/-- The complete graph $K_5$ (`completeGraph (Fin 5)`) is not straight-line planar. -/
theorem not_isStraightLinePlanar_completeGraph_fin5 :
    ¬ (completeGraph (Fin 5)).IsStraightLinePlanar :=
  fun h ↦ not_isTopologicallyPlanar_completeGraph_fin5 h.isTopologicallyPlanar

/-- The complete bipartite graph $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) is not
straight-line planar. -/
theorem not_isStraightLinePlanar_completeBipartiteGraph_fin3 :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsStraightLinePlanar :=
  fun h ↦ not_isTopologicallyPlanar_completeBipartiteGraph_fin3 h.isTopologicallyPlanar

/-- Nontrivial positive witness for `SimpleGraph.IsStraightLinePlanar`. -/
theorem exists_nontrivial_isStraightLinePlanar :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, G.IsStraightLinePlanar :=
  ⟨Fin 4, inferInstance, completeGraph (Fin 4), isStraightLinePlanar_completeGraph_fin4⟩

/-- Nontrivial negative witness for `SimpleGraph.IsStraightLinePlanar`. -/
theorem exists_nontrivial_not_isStraightLinePlanar :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, ¬ G.IsStraightLinePlanar :=
  ⟨Fin 5, inferInstance, completeGraph (Fin 5), not_isStraightLinePlanar_completeGraph_fin5⟩

/-- Disjoint union of `k` copies of $K_4$ on `Fin k × Fin 4`, where `(i, a)` and `(j, b)` are
adjacent if and only if `i = j` and `a ≠ b`. -/
def disjointCliqueFour (k : ℕ) : SimpleGraph (Fin k × Fin 4) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional expansion of `SimpleGraph.disjointCliqueFour`. -/
theorem disjointCliqueFour_def (k : ℕ) :
    disjointCliqueFour k =
      SimpleGraph.mk (fun p q : Fin k × Fin 4 ↦ p.1 = q.1 ∧ p.2 ≠ q.2)
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.2 rfl⟩ := rfl

@[simp, grind =]
theorem disjointCliqueFour_adj {k : ℕ} {p q : Fin k × Fin 4} :
    (disjointCliqueFour k).Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl

private lemma k4PlanarVertex_re_bounds (a : Fin 4) :
    0 ≤ (k4PlanarVertex a).re ∧ (k4PlanarVertex a).re ≤ 3 := by
  fin_cases a <;> simp

private lemma fin_eq_of_re_in_strip {k : ℕ} {i j : Fin k} {r : ℝ}
    (hi0 : 4 * (i.val : ℝ) ≤ r) (hi1 : r ≤ 4 * (i.val : ℝ) + 3)
    (hj0 : 4 * (j.val : ℝ) ≤ r) (hj1 : r ≤ 4 * (j.val : ℝ) + 3) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
    linarith
  · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
    linarith

private lemma segment_re_bounds {k : ℕ} (i : Fin k) (a b : Fin 4) (t : unitInterval) :
    4 * (i.val : ℝ) ≤
        (_root_.Path.segment ((4 * (i.val : ℝ) : ℂ) + k4PlanarVertex a)
          ((4 * (i.val : ℝ) : ℂ) + k4PlanarVertex b) t).re ∧
      (_root_.Path.segment ((4 * (i.val : ℝ) : ℂ) + k4PlanarVertex a)
        ((4 * (i.val : ℝ) : ℂ) + k4PlanarVertex b) t).re ≤ 4 * (i.val : ℝ) + 3 := by
  have ha := k4PlanarVertex_re_bounds a
  have hb := k4PlanarVertex_re_bounds b
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat]
  constructor <;> nlinarith

private lemma segment_add_left_eq (c x y : ℂ) (t : unitInterval) :
    _root_.Path.segment (c + x) (c + y) t = c + _root_.Path.segment x y t := by
  simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- The disjoint union of `k` copies of $K_4$ is straight-line planar for every `k : ℕ`, by
shifting `SimpleGraph.k4PlanarVertex` horizontally by `4 * i` in `ℂ`. -/
theorem isStraightLinePlanar_disjointCliqueFour (k : ℕ) :
    (disjointCliqueFour k).IsStraightLinePlanar := by
  let ν : Fin k × Fin 4 → ℂ := fun p ↦ (4 * (p.1.val : ℝ) : ℂ) + k4PlanarVertex p.2
  have hD4 := isPlanarDrawing_completeGraph_fin4
  have hν_re : ∀ (i : Fin k) (a : Fin 4),
      4 * (i.val : ℝ) ≤ (ν (i, a)).re ∧ (ν (i, a)).re ≤ 4 * (i.val : ℝ) + 3 := fun i a ↦ by
    have ha := k4PlanarVertex_re_bounds a
    simp only [ν, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.re_ofNat]
    constructor <;> linarith
  have hinj : Function.Injective ν := by
    rintro ⟨i, a⟩ ⟨j, b⟩ heq
    obtain rfl : i = j := fin_eq_of_re_in_strip (hν_re i a).1 (hν_re i a).2
      (heq ▸ (hν_re j b).1) (heq ▸ (hν_re j b).2)
    exact Prod.ext rfl (hD4.injective_vertex (add_left_cancel heq))
  refine ⟨ν, isPlanarDrawing_iff.mpr ⟨hinj,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne), ?_, ?_, ?_⟩⟩
  · intro _ _ _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨rfl, hab⟩ ⟨m, c⟩ ⟨t, ht, htw⟩
    obtain rfl : i = m := fin_eq_of_re_in_strip
      (segment_re_bounds i a b t).1 (segment_re_bounds i a b t).2
      (htw ▸ (hν_re m c).1) (htw ▸ (hν_re m c).2)
    rw [segment_add_left_eq] at htw
    exact hD4.vertex_notMem_image_Ioo hab c ⟨t, ht, add_left_cancel htw⟩
  · rintro ⟨i₁, a₁⟩ ⟨j₁, b₁⟩ ⟨i₂, a₂⟩ ⟨j₂, b₂⟩ ⟨rfl, hab₁⟩ ⟨rfl, hab₂⟩ hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    obtain rfl : i₁ = i₂ := fin_eq_of_re_in_strip
      (segment_re_bounds i₁ a₁ b₁ s).1 (segment_re_bounds i₁ a₁ b₁ s).2
      (hst ▸ (segment_re_bounds i₂ a₂ b₂ t).1) (hst ▸ (segment_re_bounds i₂ a₂ b₂ t).2)
    have hne4 : s(a₁, b₁) ≠ s(a₂, b₂) := fun heq ↦ hne (by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap)
    rw [segment_add_left_eq, segment_add_left_eq] at hst
    exact Set.disjoint_left.mp (hD4.disjoint_image_Ioo hab₁ hab₂ hne4)
      ⟨s, hs, rfl⟩ ⟨t, ht, add_left_cancel hst⟩

/-- The disjoint union of `k` copies of $K_4$ is topologically planar for every `k : ℕ`. -/
theorem isTopologicallyPlanar_disjointCliqueFour (k : ℕ) :
    (disjointCliqueFour k).IsTopologicallyPlanar :=
  (isStraightLinePlanar_disjointCliqueFour k).isTopologicallyPlanar

/-- The independence number of `disjointCliqueFour k` ($k \cdot K_4$) equals `k`. -/
theorem indepNum_disjointCliqueFour (k : ℕ) : (disjointCliqueFour k).indepNum = k := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (disjointCliqueFour k).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have hinj : Set.InjOn Prod.fst (s : Set (Fin k × Fin 4)) := fun p hp q hq hfst ↦ by
      by_contra hpq
      exact hs.isIndepSet hp hq hpq ⟨hfst, fun hsnd ↦ hpq (Prod.ext hfst hsnd)⟩
    exact (Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) hinj).trans (by simp)
  · let s₀ : Finset (Fin k × Fin 4) :=
      Finset.univ.map ⟨fun i ↦ (i, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hind : (disjointCliqueFour k).IsIndepSet (s₀ : Set (Fin k × Fin 4)) := by
      intro p hp q hq _ hadj
      simp only [s₀, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
        true_and] at hp hq
      rcases hp with ⟨_, rfl⟩; rcases hq with ⟨_, rfl⟩; exact hadj.2 rfl
    simpa [s₀] using hind.card_le_indepNum

/-- Sharpness of the planar independence bound: `⌈|V(k · K_4)| / 4⌉₊ = α(k · K_4)`. -/
theorem ceil_div_four_eq_indepNum_disjointCliqueFour (k : ℕ) :
    ⌈(Nat.card (Fin k × Fin 4) : ℝ) / 4⌉₊ = (disjointCliqueFour k).indepNum := by
  rw [indepNum_disjointCliqueFour]
  have hcard : (Nat.card (Fin k × Fin 4) : ℝ) / 4 = (k : ℝ) := by simp
  rw [hcard, Nat.ceil_natCast]

end StraightLinePlanar

/-! ### 2. standard Lean axioms Equivalence of Kuratowski and Wagner Planarity -/

section KuratowskiWagnerEquiv

variable {V : Type*}

private lemma exists_path_hit_first {U : Type*} {H : SimpleGraph U} {S : Set U}
    {a b : U} (w : H.Walk a b) (hb : b ∈ S) :
    ∃ (y : U) (q : H.Walk a y), y ∈ S ∧ q.IsPath ∧ ∀ z ∈ q.support, z ∈ S → z = y := by
  classical
  induction w with
  | nil => exact ⟨_, .nil, hb, .nil, fun z hz _ ↦ by simpa using hz⟩
  | @cons u v c h w' ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, .nil, hu, .nil, fun z hz _ ↦ by simpa using hz⟩
    · obtain ⟨y, q, hy, _, hfirst⟩ := ih hb
      let r := (Walk.cons h q).toPath
      refine ⟨y, r.val, hy, r.property, fun z hz hzS ↦ ?_⟩
      rcases List.mem_cons.mp (Walk.support_toPath_subset_support (Walk.cons h q) hz) with
        rfl | hzq
      · exact (hu hzS).elim
      · exact hfirst z hzq hzS

private lemma connected_induce_support {U : Type*} {H : SimpleGraph U} {a b : U}
    (w : H.Walk a b) : (H.induce {v : U | v ∈ w.support}).Connected := by
  classical
  have ha : a ∈ {v : U | v ∈ w.support} := w.start_mem_support
  let : Nonempty {v : U | v ∈ w.support} := ⟨⟨a, ha⟩⟩
  refine Connected.mk fun x y ↦ ?_
  have hreach : ∀ z : {v : U | v ∈ w.support},
      (H.induce {v : U | v ∈ w.support}).Reachable ⟨a, ha⟩ z := fun ⟨z, hz⟩ ↦
    ⟨(w.takeUntil z hz).induce _ fun _ hmem ↦ w.support_takeUntil_subset_support hz hmem⟩
  exact (hreach x).symm.trans (hreach y)

private lemma connected_induce_union_of_mem {U : Type*} {H : SimpleGraph U} {A B : Set U}
    (hA : (H.induce A).Connected) (hB : (H.induce B).Connected)
    {v₀ : U} (hvA : v₀ ∈ A) (hvB : v₀ ∈ B) : (H.induce (A ∪ B)).Connected := by
  let : Nonempty (A ∪ B : Set U) := ⟨⟨v₀, Or.inl hvA⟩⟩
  let fA : H.induce A →g H.induce (A ∪ B) := ⟨fun t ↦ ⟨t.val, Or.inl t.property⟩, fun h ↦ h⟩
  let fB : H.induce B →g H.induce (A ∪ B) := ⟨fun t ↦ ⟨t.val, Or.inr t.property⟩, fun h ↦ h⟩
  refine Connected.mk fun x y ↦ ?_
  have hreach : ∀ z : (A ∪ B : Set U), (H.induce (A ∪ B)).Reachable ⟨v₀, Or.inl hvA⟩ z := by
    rintro ⟨z, hzA | hzB⟩
    · obtain ⟨p⟩ := hA ⟨v₀, hvA⟩ ⟨z, hzA⟩; exact ⟨p.map fA⟩
    · obtain ⟨p⟩ := hB ⟨v₀, hvB⟩ ⟨z, hzB⟩; exact ⟨p.map fB⟩
  exact (hreach x).symm.trans (hreach y)

private lemma connected_induce_image_val {G : SimpleGraph V} {B : Set V} {X : Set (B : Set V)}
    (hX : ((G.induce B).induce X).Connected) : (G.induce (Subtype.val '' X)).Connected := by
  let f : (G.induce B).induce X →g G.induce (Subtype.val '' X) :=
    ⟨fun t ↦ ⟨t.val.val, ⟨t.val, t.property, rfl⟩⟩, fun h ↦ h⟩
  obtain ⟨x₀⟩ := hX.nonempty
  let : Nonempty (Subtype.val '' X : Set V) := ⟨f x₀⟩
  refine Connected.mk fun ⟨u, a, ha, hua⟩ ⟨v, b, hb, hvb⟩ ↦ ?_
  obtain ⟨p⟩ := hX ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨(p.map f).copy (Subtype.ext hua) (Subtype.ext hvb)⟩

private lemma eq_of_mem_takeUntil_of_mem_dropUntil {U : Type*} [DecidableEq U] {H : SimpleGraph U}
    {a b x : U} {p : H.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) {z : U}
    (h1 : z ∈ (p.takeUntil x hx).support) (h2 : z ∈ (p.dropUntil x hx).support) : z = x := by
  by_contra hzx
  have hnd := hp.support_nodup
  rw [← Walk.take_spec p hx, Walk.support_append, List.nodup_append] at hnd
  have htail : z ∈ (p.dropUntil x hx).support.tail := by
    cases hq : p.dropUntil x hx with
    | nil => rw [hq, Walk.support_nil, List.mem_singleton] at h2; exact (hzx h2).elim
    | cons _ _ =>
      rw [hq, Walk.support_cons, List.mem_cons] at h2; simpa [hq] using h2.resolve_left hzx
  exact hnd.2.2 z h1 z htail rfl

private lemma split_spider_at_leg {U : Type*} {H : SimpleGraph U}
    {x y v₀ v₁ v₂ v₃ : U} {r₀ : H.Walk x v₀} {r₁ : H.Walk x v₁} {r₂ : H.Walk x v₂}
    {q : H.Walk v₃ y} (hr₀ : r₀.IsPath) (hy : y ∈ r₀.support) (hyx : y ≠ x)
    (h01 : ∀ z, z ∈ r₀.support → z ∈ r₁.support → z = x)
    (h02 : ∀ z, z ∈ r₀.support → z ∈ r₂.support → z = x)
    (hq : ∀ z ∈ q.support, (z ∈ r₀.support ∨ z ∈ r₁.support ∨ z ∈ r₂.support) → z = y) :
    ∃ X Y : Set U, (H.induce X).Connected ∧ (H.induce Y).Connected ∧ Disjoint X Y ∧
      v₀ ∈ X ∧ v₃ ∈ X ∧ v₁ ∈ Y ∧ v₂ ∈ Y ∧ ∃ a ∈ X, ∃ b ∈ Y, H.Adj a b := by
  classical
  let t := r₀.takeUntil y hy
  let d := r₀.dropUntil y hy
  have hrev_path : t.reverse.IsPath := (hr₀.takeUntil hy).reverse
  cases hrev : t.reverse with
  | nil => exact (hyx rfl).elim
  | @cons _ w _ hyw t' =>
    rw [hrev, Walk.cons_isPath_iff] at hrev_path
    have ht'_sub : ∀ z, z ∈ t'.support → z ∈ t.support ∧ z ≠ y := fun z hz ↦ by
      have hmem : z ∈ t.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ hz
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      exact ⟨hmem, fun hzy ↦ hrev_path.2 (hzy ▸ hz)⟩
    let X : Set U := {z | z ∈ d.support} ∪ {z | z ∈ q.support}
    let Y : Set U := ({z | z ∈ t'.support} ∪ {z | z ∈ r₁.support}) ∪ {z | z ∈ r₂.support}
    refine ⟨X, Y,
      connected_induce_union_of_mem (connected_induce_support d) (connected_induce_support q)
        d.start_mem_support q.end_mem_support,
      connected_induce_union_of_mem
        (connected_induce_union_of_mem (connected_induce_support t') (connected_induce_support r₁)
          t'.end_mem_support r₁.start_mem_support)
        (connected_induce_support r₂) (Or.inl t'.end_mem_support) r₂.start_mem_support,
      ?_, Or.inl d.end_mem_support, Or.inr q.start_mem_support,
      Or.inl (Or.inr r₁.end_mem_support), Or.inr r₂.end_mem_support,
      y, Or.inl d.start_mem_support, w, Or.inl (Or.inl t'.start_mem_support), hyw⟩
    refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
    rcases hzX with hzd | hzq
    · change z ∈ (r₀.dropUntil y hy).support at hzd
      have hzr₀ : z ∈ r₀.support := r₀.support_dropUntil_subset_support hy hzd
      rcases hzY with (hzt' | hzr₁) | hzr₂
      · exact (ht'_sub z hzt').2
          (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy (ht'_sub z hzt').1 hzd)
      · exact hyx (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy t.start_mem_support
          (h01 z hzr₀ hzr₁ ▸ hzd)).symm
      · exact hyx (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy t.start_mem_support
          (h02 z hzr₀ hzr₂ ▸ hzd)).symm
    · have hy_eq : z = y := by
        rcases hzY with (hzt' | hzr₁) | hzr₂
        · exact hq z hzq (Or.inl (r₀.support_takeUntil_subset_support hy (ht'_sub z hzt').1))
        · exact hq z hzq (Or.inr (Or.inl hzr₁))
        · exact hq z hzq (Or.inr (Or.inr hzr₂))
      subst hy_eq
      rcases hzY with (hzt' | hzr₁) | hzr₂
      · exact (ht'_sub z hzt').2 rfl
      · exact hyx (h01 z hy hzr₁)
      · exact hyx (h02 z hy hzr₂)

private lemma connected_four_terminals {U : Type*} {H : SimpleGraph U}
    (hH : H.Connected) (u : Fin 4 → U) :
    (∃ (c : U) (p : ∀ k : Fin 4, H.Walk c (u k)),
      (∀ k, (p k).IsPath) ∧
        ∀ k l, k ≠ l → ∀ z, z ∈ (p k).support → z ∈ (p l).support → z = c) ∨
      (∃ (e : Fin 4 ≃ Fin 4) (X Y : Set U),
        (H.induce X).Connected ∧ (H.induce Y).Connected ∧ Disjoint X Y ∧
          u (e 0) ∈ X ∧ u (e 1) ∈ X ∧ u (e 2) ∈ Y ∧ u (e 3) ∈ Y ∧
          ∃ a ∈ X, ∃ b ∈ Y, H.Adj a b) := by
  classical
  let p01 := (hH (u 0) (u 1)).some.toPath
  obtain ⟨x, q2, hx, hq2, hq2_first⟩ :=
    exists_path_hit_first (S := {z | z ∈ p01.val.support})
      (hH (u 2) (u 0)).some p01.val.start_mem_support
  let r0 : H.Walk x (u 0) := (p01.val.takeUntil x hx).reverse
  let r1 : H.Walk x (u 1) := p01.val.dropUntil x hx
  let r2 : H.Walk x (u 2) := q2.reverse
  have hr0 : r0.IsPath := (p01.property.takeUntil hx).reverse
  have hr1 : r1.IsPath := p01.property.dropUntil hx
  have hr2 : r2.IsPath := hq2.reverse
  have h01 : ∀ z, z ∈ r0.support → z ∈ r1.support → z = x := fun z h0 h1 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h0
    exact eq_of_mem_takeUntil_of_mem_dropUntil p01.property hx h0 h1
  have h02 : ∀ z, z ∈ r0.support → z ∈ r2.support → z = x := fun z h0 h2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h0 h2
    exact hq2_first z h2 (p01.val.support_takeUntil_subset_support hx h0)
  have h12 : ∀ z, z ∈ r1.support → z ∈ r2.support → z = x := fun z h1 h2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h2
    exact hq2_first z h2 (p01.val.support_dropUntil_subset_support hx h1)
  obtain ⟨y, q3, hy, hq3, hq3_first⟩ :=
    exists_path_hit_first (S := {z | z ∈ r0.support ∨ z ∈ r1.support ∨ z ∈ r2.support})
      (hH (u 3) x).some (Or.inl r0.start_mem_support)
  by_cases hyx : y = x
  · subst hyx; left
    have hr3 : q3.reverse.IsPath := hq3.reverse
    let p : ∀ k : Fin 4, H.Walk y (u k)
      | 0 => r0 | 1 => r1 | 2 => r2 | 3 => q3.reverse
    have h3 : ∀ z, z ∈ q3.reverse.support →
        (z ∈ r0.support ∨ z ∈ r1.support ∨ z ∈ r2.support) → z = y := fun z hz hS ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz; exact hq3_first z hz hS
    refine ⟨y, p, fun k ↦ by fin_cases k <;> assumption, fun k l hkl z hzk hzl ↦ ?_⟩
    fin_cases k <;> fin_cases l
    all_goals first
      | exact (hkl rfl).elim | exact h01 z hzk hzl | exact h01 z hzl hzk
      | exact h02 z hzk hzl | exact h02 z hzl hzk | exact h12 z hzk hzl | exact h12 z hzl hzk
      | exact h3 z hzl (Or.inl hzk) | exact h3 z hzl (Or.inr (Or.inl hzk))
      | exact h3 z hzl (Or.inr (Or.inr hzk)) | exact h3 z hzk (Or.inl hzl)
      | exact h3 z hzk (Or.inr (Or.inl hzl)) | exact h3 z hzk (Or.inr (Or.inr hzl))
  · right
    rcases hy with hy0 | hy1 | hy2
    · obtain ⟨X, Y, hX, hY, hXY, h0, h3, h1, h2, hE⟩ :=
        split_spider_at_leg hr0 hy0 hyx h01 h02 hq3_first
      refine ⟨Equiv.swap (1 : Fin 4) 3, X, Y, hX, hY, hXY, ?_, ?_, ?_, ?_, hE⟩ <;>
        simpa [Equiv.swap_apply_def]
    · obtain ⟨X, Y, hX, hY, hXY, h1, h3, h0, h2, hE⟩ :=
        split_spider_at_leg hr1 hy1 hyx (fun z ha hb ↦ h01 z hb ha) h12
          (fun z hz h ↦ hq3_first z hz (by tauto))
      refine ⟨(Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 3), X, Y, hX, hY, hXY,
        ?_, ?_, ?_, ?_, hE⟩ <;> simpa [Equiv.swap_apply_def]
    · obtain ⟨X, Y, hX, hY, hXY, h2, h3, h0, h1, hE⟩ :=
        split_spider_at_leg hr2 hy2 hyx (fun z ha hb ↦ h02 z hb ha)
          (fun z ha hb ↦ h12 z hb ha) (fun z hz h ↦ hq3_first z hz (by tauto))
      refine ⟨(Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3), X, Y, hX, hY, hXY,
        ?_, ?_, ?_, ?_, hE⟩ <;> simpa [Equiv.swap_apply_def]

private lemma not_isMinor_completeBipartiteGraph_fin3_of_isKuratowskiPlanar
    {G : SimpleGraph V} (hG : G.IsKuratowskiPlanar) :
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  have hdeg : ∀ w : Fin 3 ⊕ Fin 3,
      ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet w).ncard ≤ 3 := by
    rintro (i | j)
    · refine (Set.ncard_le_ncard (t := Set.range Sum.inr) fun x hx ↦ ?_).trans
        (by rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin])
      rcases x with _ | j; · simp [mem_neighborSet] at hx
      · exact ⟨j, rfl⟩
    · refine (Set.ncard_le_ncard (t := Set.range Sum.inl) fun x hx ↦ ?_).trans
        (by rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin])
      rcases x with i | _; · exact ⟨i, rfl⟩
      · simp [mem_neighborSet] at hx
  rw [isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three
    (fun _ ↦ Set.toFinite _) hdeg]
  exact hG.not_isTopologicalMinor_completeBipartiteGraph_fin3

/-- Under standard Lean axioms, equivalence direction: every Kuratowski-planar simple graph
(excluding $K_5$ and
$K_{3,3}$ as topological minors) is Wagner-planar (excluding $K_5$ and $K_{3,3}$ as graph minors),
on an arbitrary vertex type `V`. -/
theorem IsKuratowskiPlanar.isWagnerPlanar {G : SimpleGraph V} (hG : G.IsKuratowskiPlanar) :
    G.IsWagnerPlanar := by
  classical
  have hnot33 := not_isMinor_completeBipartiteGraph_fin3_of_isKuratowskiPlanar hG
  refine ⟨fun h5 ↦ ?_, hnot33⟩
  obtain ⟨B, hBne, hBconn, hBdisj, hBadj⟩ := (isMinor_iff _ _).mp h5
  have hedge : ∀ (i j : Fin 5), i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y := fun _ _ hij ↦ hBadj hij
  let att : ∀ (i j : Fin 5), i ≠ j → B i := fun i j hij ↦
    if _ : i < j then ⟨(hedge i j hij).choose, (hedge i j hij).choose_spec.1⟩
    else ⟨(hedge j i hij.symm).choose_spec.2.choose,
      (hedge j i hij.symm).choose_spec.2.choose_spec.1⟩
  have hatt_adj : ∀ (i j : Fin 5) (hij : i ≠ j), G.Adj (att i j hij).val
      (att j i hij.symm).val := by
    intro i j hij; dsimp [att]; split_ifs with h1 h2 h2
    · exact (lt_asymm h1 h2).elim
    · exact (hedge i j hij).choose_spec.2.choose_spec.2
    · exact (hedge j i hij.symm).choose_spec.2.choose_spec.2.symm
    · exact (hij (le_antisymm (not_lt.mp h2) (not_lt.mp h1))).elim
  have hcase : ∀ i : Fin 5,
      ∃ (c : B i) (p : ∀ (j : Fin 5) (hij : i ≠ j), (G.induce (B i)).Walk c (att i j hij)),
        (∀ j hij, (p j hij).IsPath) ∧
          ∀ j₁ j₂ (h₁ : i ≠ j₁) (h₂ : i ≠ j₂), j₁ ≠ j₂ →
            ∀ z, z ∈ (p j₁ h₁).support → z ∈ (p j₂ h₂).support → z = c := by
    intro i
    let emb : Fin 4 ↪ Fin 5 := Fin.succAboveEmb i
    have hemb_ne : ∀ k : Fin 4, i ≠ emb k := fun k ↦ (Fin.succAbove_ne i k).symm
    rcases connected_four_terminals (hBconn i) (fun k ↦ att i (emb k) (hemb_ne k)) with
      ⟨c, p, hp_path, hp_disj⟩ | ⟨e, X, Y, hX, hY, hXY, hx0, hx1, hy2, hy3, a, haX, b, hbY, hab⟩
    · have hcongr : ∀ {j₁ j₂ : Fin 5} (h₁ : i ≠ j₁) (h₂ : i ≠ j₂), j₁ = j₂ →
          att i j₁ h₁ = att i j₂ h₂ := by rintro j _ _ _ rfl; rfl
      refine ⟨c, fun j hij ↦ (p (Fin.exists_succAbove_eq hij.symm).choose).copy rfl
          (hcongr (hemb_ne _) hij (Fin.exists_succAbove_eq hij.symm).choose_spec),
        fun j hij ↦ by
          rw [Walk.isPath_def, Walk.support_copy]; exact (hp_path _).support_nodup,
        fun j₁ j₂ h₁ h₂ hne z hz₁ hz₂ ↦ ?_⟩
      set k₁ := (Fin.exists_succAbove_eq h₁.symm).choose
      set k₂ := (Fin.exists_succAbove_eq h₂.symm).choose
      have hk₁ : emb k₁ = j₁ := (Fin.exists_succAbove_eq h₁.symm).choose_spec
      have hk₂ : emb k₂ = j₂ := (Fin.exists_succAbove_eq h₂.symm).choose_spec
      rw [Walk.support_copy] at hz₁ hz₂
      exact hp_disj k₁ k₂ (fun h ↦ hne (hk₁.symm.trans (h ▸ hk₂))) z hz₁ hz₂
    · exfalso; apply hnot33
      let X' : Set V := Subtype.val '' X
      let Y' : Set V := Subtype.val '' Y
      have hX'_sub : X' ⊆ B i := fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.property
      have hY'_sub : Y' ⊆ B i := fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.property
      have hXY' : Disjoint X' Y' := Set.disjoint_image_of_injective Subtype.val_injective hXY
      have hne_all : ∀ k l : Fin 4, k ≠ l → emb (e k) ≠ emb (e l) :=
        fun _ _ hkl ↦ emb.injective.ne (e.injective.ne hkl)
      let M : Fin 3 ⊕ Fin 3 → Set V
        | Sum.inl 0 => X' | Sum.inl 1 => B (emb (e 2)) | Sum.inl 2 => B (emb (e 3))
        | Sum.inr 0 => Y' | Sum.inr 1 => B (emb (e 0)) | Sum.inr 2 => B (emb (e 1))
      refine (isMinor_iff _ _).mpr ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · rintro (r | r) <;> fin_cases r <;> first
          | exact hBne _ | exact ⟨a.val, ⟨a, haX, rfl⟩⟩ | exact ⟨b.val, ⟨b, hbY, rfl⟩⟩
      · rintro (r | r) <;> fin_cases r <;> first
          | exact hBconn _ | exact connected_induce_image_val hX
          | exact connected_induce_image_val hY
      · intro u v huv
        have hdisj_X : ∀ k : Fin 4, Disjoint X' (B (emb (e k))) :=
          fun k ↦ (hBdisj (hemb_ne (e k))).mono_left hX'_sub
        have hdisj_Y : ∀ k : Fin 4, Disjoint Y' (B (emb (e k))) :=
          fun k ↦ (hBdisj (hemb_ne (e k))).mono_left hY'_sub
        rcases u with r | r <;> rcases v with s | s <;> fin_cases r <;> fin_cases s
        all_goals first
          | exact (huv rfl).elim | exact hXY' | exact hXY'.symm
          | exact hdisj_X _ | exact (hdisj_X _).symm | exact hdisj_Y _ | exact (hdisj_Y _).symm
          | exact hBdisj (hne_all _ _ (by decide))
      · have hpair : ∀ (r s : Fin 3), ∃ x ∈ M (Sum.inl r), ∃ y ∈ M (Sum.inr s), G.Adj x y := by
          let hk := fun k : Fin 4 ↦ hemb_ne (e k)
          intro r s; fin_cases r <;> fin_cases s
          · exact ⟨a.val, ⟨a, haX, rfl⟩, b.val, ⟨b, hbY, rfl⟩, hab⟩
          · exact ⟨_, ⟨_, hx0, rfl⟩, _, (att _ i (hk 0).symm).property, hatt_adj i _ (hk 0)⟩
          · exact ⟨_, ⟨_, hx1, rfl⟩, _, (att _ i (hk 1).symm).property, hatt_adj i _ (hk 1)⟩
          · exact ⟨_, (att _ i (hk 2).symm).property, _, ⟨_, hy2, rfl⟩, hatt_adj _ i (hk 2).symm⟩
          · exact hBadj (hne_all 2 0 (by decide))
          · exact hBadj (hne_all 2 1 (by decide))
          · exact ⟨_, (att _ i (hk 3).symm).property, _, ⟨_, hy3, rfl⟩, hatt_adj _ i (hk 3).symm⟩
          · exact hBadj (hne_all 3 0 (by decide))
          · exact hBadj (hne_all 3 1 (by decide))
        rintro (r | r) (s | s) huv
        · simp at huv
        · exact hpair r s
        · obtain ⟨x, hx, y, hy, hxy⟩ := hpair s r; exact ⟨y, hy, x, hx, hxy.symm⟩
        · simp at huv
  apply hG.not_isTopologicalMinor_completeGraph_fin5
  let c : ∀ i : Fin 5, B i := fun i ↦ (hcase i).choose
  let p : ∀ (i j : Fin 5) (hij : i ≠ j), (G.induce (B i)).Walk (c i) (att i j hij) :=
    fun i ↦ (hcase i).choose_spec.choose
  have hp_path : ∀ i j hij, (p i j hij).IsPath := fun i ↦ (hcase i).choose_spec.choose_spec.1
  have hp_disj : ∀ i j₁ j₂ h₁ h₂, j₁ ≠ j₂ →
      ∀ z, z ∈ (p i j₁ h₁).support → z ∈ (p i j₂ h₂).support → z = c i :=
    fun i ↦ (hcase i).choose_spec.choose_spec.2
  let f : Fin 5 → V := fun i ↦ (c i).val
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    change (c i).val = (c j).val at hij
    by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c i).property (hij ▸ (c j).property)
  let lift : ∀ i : Fin 5, G.induce (B i) →g G := fun _ ↦ ⟨Subtype.val, fun h ↦ h⟩
  let P : ∀ ⦃i j : Fin 5⦄, (completeGraph (Fin 5)).Adj i j → G.Walk (f i) (f j) := fun i j hij ↦
    ((p i j hij).map (lift i)).append
      (.cons (hatt_adj i j hij) ((p j i hij.symm).map (lift j)).reverse)
  have hP_mem : ∀ {i j : Fin 5} (hij : i ≠ j) {z : V}, z ∈ (P hij).support →
      (∃ hz : z ∈ B i, ⟨z, hz⟩ ∈ (p i j hij).support) ∨
        (∃ hz : z ∈ B j, ⟨z, hz⟩ ∈ (p j i hij.symm).support) := by
    intro i j hij z hz
    dsimp only [P] at hz
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append,
      Walk.support_reverse, List.mem_reverse, Walk.support_map, Walk.support_map,
      List.mem_map, List.mem_map] at hz
    rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨t.property, ht⟩
    · exact Or.inr ⟨t.property, ht⟩
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf_inj P ?_ ?_ ?_⟩
  · intro i j hij
    have hnd1 := ((hp_path i j hij).map (f := lift i) Subtype.val_injective).support_nodup
    have hnd2 :=
      (((hp_path j i hij.symm).map (f := lift j) Subtype.val_injective).reverse).support_nodup
    dsimp only [P]
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hnd1, hnd2, fun a ha b hb hab ↦ ?_⟩
    subst hab
    rw [Walk.support_map, List.mem_map] at ha
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_map, List.mem_map] at hb
    rcases ha with ⟨ta, _, rfl⟩; rcases hb with ⟨tb, _, htb⟩
    change tb.val = ta.val at htb
    exact Set.disjoint_left.mp (hBdisj hij) ta.property (htb ▸ tb.property)
  · intro i j hij w hw
    rcases hP_mem hij hw with ⟨hz, _⟩ | ⟨hz, _⟩
    · left; by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c w).property hz
    · right; by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c w).property hz
  · intro i₁ j₁ i₂ j₂ h₁ h₂ hne z hz₁ hz₂
    have hdisj_aux : ∀ {a b c' d : Fin 5} (hab : a ≠ b) (hcd : c' ≠ d),
        s(a, b) ≠ s(c', d) → (∃ hza : z ∈ B a, ⟨z, hza⟩ ∈ (p a b hab).support) →
        (∃ hzc : z ∈ B c', ⟨z, hzc⟩ ∈ (p c' d hcd).support) → z = f a ∧ z = f c' := by
      intro a b c' d hab hcd hne' ⟨hza, hpa⟩ ⟨hzc, hpc⟩
      obtain rfl : a = c' := by
        by_contra hne_ac; exact Set.disjoint_left.mp (hBdisj hne_ac) hza hzc
      have heq := hp_disj a b d hab hcd (fun h ↦ hne' (by rw [h])) ⟨z, hza⟩ hpa hpc
      exact ⟨congrArg Subtype.val heq, congrArg Subtype.val heq⟩
    rcases hP_mem h₁ hz₁ with h1a | h1b <;> rcases hP_mem h₂ hz₂ with h2a | h2b
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁ h₂ hne h1a h2a; exact ⟨Or.inl e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁ h₂.symm (by rwa [Sym2.eq_swap (a := j₂)]) h1a h2b
      exact ⟨Or.inl e1, Or.inr e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁.symm h₂ (by rwa [Sym2.eq_swap (a := j₁)]) h1b h2a
      exact ⟨Or.inr e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁.symm h₂.symm
        (by rwa [Sym2.eq_swap (a := j₁), Sym2.eq_swap (a := j₂)]) h1b h2b
      exact ⟨Or.inr e1, Or.inr e2⟩

/-- Under standard Lean axioms, equivalence between Wagner minor-planarity and Kuratowski
topological-minor planarity
on arbitrary vertex types `V`. -/
theorem isWagnerPlanar_iff_isKuratowskiPlanar (G : SimpleGraph V) :
    G.IsWagnerPlanar ↔ G.IsKuratowskiPlanar :=
  ⟨IsWagnerPlanar.isKuratowskiPlanar, IsKuratowskiPlanar.isWagnerPlanar⟩

end KuratowskiWagnerEquiv

/-! ### 3. Euler Planar Edge Bounds -/

section EulerPlanarBound

variable {V W : Type*}

/-- Subtraction-free Euler planar edge-density predicate on a simple graph `G`:
whenever `3 ≤ Nat.card V`, one has `|E(G)| + 6 ≤ 3 * |V|`, and if `G` is also triangle-free
(`G.CliqueFree 3`), then `|E(G)| + 4 ≤ 2 * |V|`. -/
def SatisfiesEulerPlanarBound (G : SimpleGraph V) : Prop :=
  (3 ≤ Nat.card V → G.edgeSet.ncard + 6 ≤ 3 * Nat.card V) ∧
    (3 ≤ Nat.card V → G.CliqueFree 3 → G.edgeSet.ncard + 4 ≤ 2 * Nat.card V)

/-- Definitional expansion of `SimpleGraph.SatisfiesEulerPlanarBound`. -/
theorem satisfiesEulerPlanarBound_def (G : SimpleGraph V) :
    G.SatisfiesEulerPlanarBound =
      ((3 ≤ Nat.card V → G.edgeSet.ncard + 6 ≤ 3 * Nat.card V) ∧
        (3 ≤ Nat.card V → G.CliqueFree 3 → G.edgeSet.ncard + 4 ≤ 2 * Nat.card V)) := rfl

@[simp, grind =]
theorem satisfiesEulerPlanarBound_iff {G : SimpleGraph V} :
    G.SatisfiesEulerPlanarBound ↔
      (3 ≤ Nat.card V → G.edgeSet.ncard + 6 ≤ 3 * Nat.card V) ∧
        (3 ≤ Nat.card V → G.CliqueFree 3 → G.edgeSet.ncard + 4 ≤ 2 * Nat.card V) := Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.SatisfiesEulerPlanarBound`. -/
theorem Iso.satisfiesEulerPlanarBound_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.SatisfiesEulerPlanarBound ↔ H.SatisfiesEulerPlanarBound := by
  have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  have hedge : G.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e.mapEdgeSet
  have hcf : G.CliqueFree 3 ↔ H.CliqueFree 3 :=
    ⟨fun h ↦ h.comap ⟨e.symm.toCopy⟩, fun h ↦ h.comap ⟨e.toCopy⟩⟩
  rw [satisfiesEulerPlanarBound_def, satisfiesEulerPlanarBound_def, hcard, hedge, hcf]

private lemma exists_degree_le_of_edge_bound [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d c : ℕ} (hd : 2 ≤ d) (hc : 0 < c)
    (he : 3 ≤ Nat.card V → 2 * G.edgeSet.ncard + c ≤ (d + 1) * Nat.card V) :
    ∃ v : V, G.degree v ≤ d := by
  by_cases hV : 3 ≤ Fintype.card V
  · by_contra! hgt
    have hsum : ∑ _v : V, (d + 1) ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hgt v
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      G.sum_degrees_eq_twice_card_edges] at hsum
    have h := he (by rwa [Nat.card_eq_fintype_card])
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h
    omega
  · obtain ⟨v⟩ := ‹Nonempty V›; have := G.degree_lt_card_verts v; exact ⟨v, by omega⟩

/-- Every nonempty finite simple graph satisfying `SatisfiesEulerPlanarBound` has a vertex of
degree at most `5`. -/
theorem SatisfiesEulerPlanarBound.exists_degree_le_five [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.SatisfiesEulerPlanarBound) :
    ∃ v : V, G.degree v ≤ 5 :=
  exists_degree_le_of_edge_bound (d := 5) (c := 12) (by decide) (by decide) fun hV ↦ by
    have := hG.1 hV; omega

/-- Every nonempty finite triangle-free simple graph satisfying `SatisfiesEulerPlanarBound` has a
vertex of degree at most `3`. -/
theorem SatisfiesEulerPlanarBound.exists_degree_le_three_of_cliqueFree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.SatisfiesEulerPlanarBound)
    (hcf : G.CliqueFree 3) : ∃ v : V, G.degree v ≤ 3 :=
  exists_degree_le_of_edge_bound (d := 3) (c := 8) (by decide) (by decide) fun hV ↦ by
    have := hG.2 hV hcf; omega

/-- The complete graph $K_4$ on `Fin 4` satisfies `SatisfiesEulerPlanarBound`. -/
theorem satisfiesEulerPlanarBound_completeGraph_fin4 :
    (completeGraph (Fin 4)).SatisfiesEulerPlanarBound := by
  refine ⟨fun _ ↦ ?_, fun _ hcf ↦ (hcf {0, 1, 2} ⟨by decide, by decide⟩).elim⟩
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_fin]; decide

/-- Every finite acyclic simple graph (forest) satisfies `SatisfiesEulerPlanarBound`. -/
theorem IsAcyclic.satisfiesEulerPlanarBound [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.SatisfiesEulerPlanarBound := by
  have h1 : 3 ≤ Nat.card V → G.edgeSet.ncard + 1 ≤ Nat.card V := fun hV ↦ by
    have : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
    exact hG.ncard_edgeSet_add_one_le_card
  exact ⟨fun hV ↦ by have := h1 hV; omega, fun hV _ ↦ by have := h1 hV; omega⟩

/-- Sharpness witness for Euler's bound: $K_5$ on `Fin 5` fails `SatisfiesEulerPlanarBound`. -/
theorem not_satisfiesEulerPlanarBound_completeGraph_fin5 :
    ¬ (completeGraph (Fin 5)).SatisfiesEulerPlanarBound := by
  intro h
  have h1 := h.1 (by simp)
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_fin] at h1
  have hedge : (completeGraph (Fin 5)).edgeFinset.card = 10 := by decide
  omega

/-- Sharpness witness for the triangle-free Euler bound: $K_{3,3}$ on `Fin 3 ⊕ Fin 3` is
triangle-free with $9$ edges and $9 + 4 > 2 \cdot 6$, failing `SatisfiesEulerPlanarBound`. -/
theorem not_satisfiesEulerPlanarBound_completeBipartiteGraph_fin3 :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).SatisfiesEulerPlanarBound := by
  intro h
  have hcf : (completeBipartiteGraph (Fin 3) (Fin 3)).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    have h1 := hs.isClique (by simp) (by simp) hab
    have h2 := hs.isClique (by simp) (by simp) hac
    have h3 := hs.isClique (by simp) (by simp) hbc
    rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;> simp at h1 h2 h3
  have hedge : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard = 9 := by
    let φ : Fin 3 × Fin 3 → Sym2 (Fin 3 ⊕ Fin 3) := fun p ↦ s(Sum.inl p.1, Sum.inr p.2)
    have hφ_inj : Function.Injective φ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact (Sum.inl_ne_inr h1).elim
    have hrange : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet = Set.range φ := by
      ext e; induction e using Sym2.ind with | _ u v =>
      rcases u with i | i <;> rcases v with j | j
      · simp [φ]
      · exact ⟨fun _ ↦ ⟨(i, j), rfl⟩, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨fun _ ↦ ⟨(j, i), Sym2.eq_swap⟩, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
      · simp [φ]
    rw [hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card]; decide
  have hcard : Nat.card (Fin 3 ⊕ Fin 3) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have h2 := h.2 (by omega) hcf
  omega

/-- Nontrivial positive witness for `SimpleGraph.SatisfiesEulerPlanarBound`. -/
theorem exists_nontrivial_satisfiesEulerPlanarBound :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, G.SatisfiesEulerPlanarBound :=
  ⟨Fin 4, inferInstance, completeGraph (Fin 4), satisfiesEulerPlanarBound_completeGraph_fin4⟩

/-- Nontrivial negative witness for `SimpleGraph.SatisfiesEulerPlanarBound`. -/
theorem exists_nontrivial_not_satisfiesEulerPlanarBound :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, ¬ G.SatisfiesEulerPlanarBound :=
  ⟨Fin 5, inferInstance, completeGraph (Fin 5), not_satisfiesEulerPlanarBound_completeGraph_fin5⟩

end EulerPlanarBound

/-! ### 4. Proper List Coloring, Choosability, and Degeneracy Induction -/

section ListColoring

variable {V W : Type*}

/-- A map `c : V → ℕ` is a *proper `L`-list coloring* of `G` if `c v ∈ L v` for all `v : V` and
adjacent vertices receive distinct colors. -/
def IsListColoring (G : SimpleGraph V) (L : V → Finset ℕ) (c : V → ℕ) : Prop :=
  (∀ v : V, c v ∈ L v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

/-- Definitional expansion of `SimpleGraph.IsListColoring`. -/
theorem isListColoring_def (G : SimpleGraph V) (L : V → Finset ℕ) (c : V → ℕ) :
    G.IsListColoring L c = ((∀ v : V, c v ∈ L v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) := rfl

@[simp, grind =]
theorem isListColoring_iff {G : SimpleGraph V} {L : V → Finset ℕ} {c : V → ℕ} :
    G.IsListColoring L c ↔ (∀ v : V, c v ∈ L v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := Iff.rfl

/-- A simple graph `G` is *`L`-list-colorable* if it admits a proper `L`-list coloring. -/
def IsListColorable (G : SimpleGraph V) (L : V → Finset ℕ) : Prop :=
  ∃ c : V → ℕ, G.IsListColoring L c

/-- Definitional expansion of `SimpleGraph.IsListColorable`. -/
theorem isListColorable_def (G : SimpleGraph V) (L : V → Finset ℕ) :
    G.IsListColorable L = ∃ c : V → ℕ, G.IsListColoring L c := rfl

@[simp, grind =]
theorem isListColorable_iff {G : SimpleGraph V} {L : V → Finset ℕ} :
    G.IsListColorable L ↔ ∃ c : V → ℕ, G.IsListColoring L c := Iff.rfl

/-- A simple graph `G` is *`k`-choosable* (`k`-list-colorable) if `G` admits a proper `L`-list
coloring for every list assignment `L : V → Finset ℕ` with `k ≤ (L v).card` for all `v`. -/
def IsChoosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v : V, k ≤ (L v).card) → G.IsListColorable L

/-- Definitional expansion of `SimpleGraph.IsChoosable`. -/
theorem isChoosable_def (G : SimpleGraph V) (k : ℕ) :
    G.IsChoosable k = ∀ L : V → Finset ℕ, (∀ v : V, k ≤ (L v).card) → G.IsListColorable L := rfl

@[simp, grind =]
theorem isChoosable_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsChoosable k ↔ ∀ L : V → Finset ℕ, (∀ v : V, k ≤ (L v).card) → G.IsListColorable L :=
  Iff.rfl

/-- The *list chromatic number* (choice number) $\mathrm{ch}(G) \in \mathbb{N}$ of a simple graph
`G`, defined as the least `k : ℕ` for which `G` is `k`-choosable. -/
noncomputable def listChromaticNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.IsChoosable k}

/-- Definitional expansion of `SimpleGraph.listChromaticNumber`. -/
theorem listChromaticNumber_def (G : SimpleGraph V) :
    G.listChromaticNumber = sInf {k : ℕ | G.IsChoosable k} := rfl

/-- Proper `k`-choosability coincides with `0`-defective `k`-improper choosability
(`SimpleGraph.IsImproperChoosable 0 k`). -/
theorem isChoosable_iff_isImproperChoosable_zero (G : SimpleGraph V) (k : ℕ) :
    G.IsChoosable k ↔ G.IsImproperChoosable 0 k := by
  constructor
  · intro h L hL
    obtain ⟨c, hcL, hcadj⟩ := h L fun v ↦ (hL v).ge
    exact ⟨c, hcL, isImproperColoring_zero_iff.mpr hcadj⟩
  · intro h L hL
    have hex : ∀ v : V, ∃ S ⊆ L v, S.card = k := fun v ↦ Finset.exists_subset_card_eq (hL v)
    obtain ⟨c, hcL, hcadj⟩ := h (fun v ↦ (hex v).choose) fun v ↦ (hex v).choose_spec.2
    exact ⟨c, fun v ↦ (hex v).choose_spec.1 (hcL v), isImproperColoring_zero_iff.mp hcadj⟩

/-- Monotonicity of choosability: if `k ≤ m` and `G` is `k`-choosable, then `G` is
`m`-choosable. -/
theorem IsChoosable.mono {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m) (hG : G.IsChoosable k) :
    G.IsChoosable m :=
  fun L hL ↦ hG L fun v ↦ hkm.trans (hL v)

/-- Every `k`-choosable simple graph is `k`-colorable. -/
theorem IsChoosable.colorable {G : SimpleGraph V} {k : ℕ} (hG : G.IsChoosable k) :
    G.Colorable k := by
  obtain ⟨c, hcL, hcadj⟩ := hG (fun _ ↦ Finset.range k) fun _ ↦ by simp
  exact ⟨Coloring.mk (fun v ↦ ⟨c v, Finset.mem_range.mp (hcL v)⟩) fun huv h ↦
    hcadj huv (congrArg Fin.val h)⟩

private lemma isChoosable_fin_card : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsChoosable n
  | 0, _ => fun _ _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1, G => fun L hL ↦ by
    obtain ⟨c₀, hc₀L, hc₀adj⟩ :=
      isChoosable_fin_card n (G.comap Fin.castSucc) (fun i ↦ L i.castSucc)
        fun i ↦ Nat.le_of_succ_le (hL i.castSucc)
    have hlt : (Finset.univ.image c₀).card < (L (Fin.last n)).card :=
      lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) (hL (Fin.last n))
    have hne : (L (Fin.last n) \ Finset.univ.image c₀).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact not_le_of_gt hlt (Finset.card_le_card hempty)
    obtain ⟨y, hy⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_image] at hy
    refine ⟨Fin.snoc c₀ y, Fin.lastCases (by simpa using hy.1) (fun i ↦ by simpa using hc₀L i),
      fun u v huv ↦ ?_⟩
    rcases Fin.eq_castSucc_or_eq_last u with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last v with ⟨j, rfl⟩ | rfl
    · simpa using hc₀adj huv
    · simpa using fun h ↦ hy.2 ⟨i, Finset.mem_univ i, h⟩
    · simpa using fun h ↦ hy.2 ⟨j, Finset.mem_univ j, h.symm⟩
    · exact (G.loopless.irrefl (Fin.last n) huv).elim

/-- Every finite simple graph `G` on `V` is `(Nat.card V)`-choosable. -/
theorem isChoosable_nat_card [Finite V] (G : SimpleGraph V) : G.IsChoosable (Nat.card V) := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  let e := Fintype.equivFin V
  intro L hL
  obtain ⟨c, hcL, hcadj⟩ :=
    isChoosable_fin_card (Fintype.card V) (G.comap e.symm) (fun i ↦ L (e.symm i))
      fun i ↦ hL (e.symm i)
  exact ⟨fun v ↦ c (e v), fun v ↦ by simpa using hcL (e v),
    fun _ _ huv ↦ hcadj (by simpa using huv)⟩

/-- Every finite simple graph `G` is choosable with `G.listChromaticNumber` colors. -/
theorem isChoosable_listChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.IsChoosable G.listChromaticNumber :=
  Nat.sInf_mem (s := {k : ℕ | G.IsChoosable k}) ⟨Nat.card V, G.isChoosable_nat_card⟩

/-- On a finite simple graph `G`, `G.listChromaticNumber ≤ k` iff `G` is `k`-choosable. -/
theorem listChromaticNumber_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.listChromaticNumber ≤ k ↔ G.IsChoosable k :=
  ⟨fun h ↦ G.isChoosable_listChromaticNumber.mono h, fun h ↦ Nat.sInf_le h⟩

/-- On any finite simple graph `G`, `G.chromaticNumber.toNat ≤ G.listChromaticNumber`. -/
theorem toNat_chromaticNumber_le_listChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ G.listChromaticNumber :=
  ENat.toNat_le_of_le_natCast G.isChoosable_listChromaticNumber.colorable.chromaticNumber_le

private lemma Iso.isChoosable_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (h : G.IsChoosable k) : H.IsChoosable k := fun L hL ↦ by
  obtain ⟨c, hmem, hadj⟩ := h (fun v ↦ L (e v)) fun v ↦ hL (e v)
  exact ⟨fun w ↦ c (e.symm w), fun w ↦ by simpa [e.apply_symm_apply] using hmem (e.symm w),
    fun _ _ hw ↦ hadj (e.symm.map_adj_iff.mpr hw)⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsChoosable`. -/
theorem Iso.isChoosable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.IsChoosable k ↔ H.IsChoosable k :=
  ⟨e.isChoosable_imp, e.symm.isChoosable_imp⟩

/-- Greedy list-coloring extension step: if `v₀` has degree at most `d` in `G` and `G - v₀` is
`(d + 1)`-choosable, then `G` is `(d + 1)`-choosable. -/
theorem isChoosable_succ_of_degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {v₀ : V} (hv₀ : G.degree v₀ ≤ d)
    (hcompl : (G.induce ({v₀}ᶜ : Set V)).IsChoosable (d + 1)) : G.IsChoosable (d + 1) := by
  intro L hL; classical
  obtain ⟨c', hc'_mem, hc'_adj⟩ := hcompl (fun x : ({v₀}ᶜ : Set V) ↦ L x.val) fun x ↦ hL x.val
  let used : Finset ℕ := (G.neighborFinset v₀).attach.image
    fun u ↦ c' ⟨u.val, (G.ne_of_adj ((G.mem_neighborFinset v₀ u.val).mp u.property)).symm⟩
  have hused : used.card ≤ d := (Finset.card_image_le.trans (by simp)).trans hv₀
  obtain ⟨c₀, hc₀⟩ : (L v₀ \ used).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have := hL v₀; omega
  rw [Finset.mem_sdiff] at hc₀
  refine ⟨fun v ↦ if hv : v = v₀ then c₀ else c' ⟨v, hv⟩, fun v ↦ ?_, fun {a b} hab ↦ ?_⟩
  · by_cases hv : v = v₀
    · subst hv; simp [hc₀.1]
    · simp only [hv, ↓reduceDIte]; exact hc'_mem ⟨v, hv⟩
  · by_cases ha : a = v₀
    · subst ha; have hb : b ≠ a := hab.ne.symm
      simp only [↓reduceDIte, hb]
      exact fun heq ↦ hc₀.2 (Finset.mem_image.mpr
        ⟨⟨b, (G.mem_neighborFinset a b).mpr hab⟩, Finset.mem_attach _ _, heq.symm⟩)
    · by_cases hb : b = v₀
      · subst hb; simp only [ha, ↓reduceDIte]
        exact fun heq ↦ hc₀.2 (Finset.mem_image.mpr
          ⟨⟨a, (G.mem_neighborFinset b a).mpr hab.symm⟩, Finset.mem_attach _ _, heq⟩)
      · simp only [ha, hb, ↓reduceDIte]; exact hc'_adj hab

private noncomputable def induceInduceIso (G : SimpleGraph V) (U : Set V) (S : Set U) :
    (G.induce U).induce S ≃g G.induce (Subtype.val '' S) :=
  { Equiv.Set.image Subtype.val S Subtype.val_injective with map_rel_iff' := Iff.rfl }

private lemma isChoosable_succ_of_hereditary.{u} {P : ∀ {W : Type u}, SimpleGraph W → Prop} {d : ℕ}
    (hhered : ∀ {W : Type u} {H : SimpleGraph W} (S : Set W), P H → P (H.induce S))
    (hdeg : ∀ {W : Type u} [Fintype W] [Nonempty W] {H : SimpleGraph W} [DecidableRel H.Adj],
      P H → ∃ v : W, H.degree v ≤ d)
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : P G) : G.IsChoosable (d + 1) := by
  suffices h_ind : ∀ n : ℕ, ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W = n → P H → H.IsChoosable (d + 1) from h_ind (Nat.card V) rfl hG
  intro n; induction n with
  | zero =>
    intro W _ H hn _ L _
    cases nonempty_fintype W
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hn
    exact ⟨isEmptyElim, fun v ↦ isEmptyElim v, fun {u _} _ ↦ isEmptyElim u⟩
  | succ m ih =>
    intro W _ H hn hPH
    have : Nonempty W := (Nat.card_pos_iff.mp (hn ▸ Nat.succ_pos m)).1
    cases nonempty_fintype W; classical
    obtain ⟨v₀, hv₀⟩ := hdeg hPH
    have hcardS : Nat.card ({v₀}ᶜ : Set W) = m := by
      have hadd := Set.ncard_add_ncard_compl ({v₀} : Set W)
      rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at hadd; omega
    exact isChoosable_succ_of_degree_le hv₀ (ih hcardS (hhered _ hPH))

/-- Every finite simple graph whose induced subgraphs all satisfy `SatisfiesEulerPlanarBound` is
`6`-choosable via greedy degree-`5` degeneracy induction. -/
theorem isChoosable_six_of_forall_induce_satisfiesEulerPlanarBound [Finite V] {G : SimpleGraph V}
    (hG : ∀ S : Set V, (G.induce S).SatisfiesEulerPlanarBound) : G.IsChoosable 6 :=
  isChoosable_succ_of_hereditary
    (P := fun H ↦ ∀ S, (H.induce S).SatisfiesEulerPlanarBound)
    (fun S hP T ↦ (Iso.satisfiesEulerPlanarBound_iff (induceInduceIso _ S T)).mpr (hP _))
    (fun {W _ _ H _} hP ↦
      ((Iso.satisfiesEulerPlanarBound_iff
        (⟨_root_.Equiv.Set.univ W, Iff.rfl⟩ : H.induce Set.univ ≃g H)).mp
        (hP Set.univ)).exists_degree_le_five)
    hG

/-- Every finite triangle-free simple graph whose induced subgraphs all satisfy
`SatisfiesEulerPlanarBound` is `4`-choosable via greedy degree-`3` degeneracy induction. -/
theorem isChoosable_four_of_forall_induce_satisfiesEulerPlanarBound_of_cliqueFree_three [Finite V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    (hG : ∀ S : Set V, (G.induce S).SatisfiesEulerPlanarBound) : G.IsChoosable 4 :=
  isChoosable_succ_of_hereditary
    (P := fun H ↦ H.CliqueFree 3 ∧ ∀ S, (H.induce S).SatisfiesEulerPlanarBound)
    (fun S ⟨hcfH, hP⟩ ↦ ⟨hcfH.comap ⟨Copy.induce _ S⟩,
      fun T ↦ (Iso.satisfiesEulerPlanarBound_iff (induceInduceIso _ S T)).mpr (hP _)⟩)
    (fun {W _ _ H _} ⟨hcfH, hP⟩ ↦
      ((Iso.satisfiesEulerPlanarBound_iff
        (⟨_root_.Equiv.Set.univ W, Iff.rfl⟩ : H.induce Set.univ ≃g H)).mp
        (hP Set.univ)).exists_degree_le_three_of_cliqueFree hcfH)
    ⟨hcf, hG⟩

/-- Color-class pigeonhole bound: every `k`-colorable finite simple graph `G` on `V` satisfies
`Nat.card V ≤ k * G.indepNum`. -/
theorem le_mul_indepNum_of_colorable [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) : Nat.card V ≤ k * G.indepNum := by
  classical
  cases nonempty_fintype V; obtain ⟨c⟩ := hc; rw [Nat.card_eq_fintype_card]
  calc Fintype.card V = ∑ i : Fin k, (Finset.univ.filter fun v ↦ c v = i).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise
          (f := c) (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _)
    _ ≤ ∑ _i : Fin k, G.indepNum := Finset.sum_le_sum fun i _ ↦ IsIndepSet.card_le_indepNum
        fun u hu v hv _ hadj ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          exact c.valid hadj (hu.trans hv.symm)
    _ = k * G.indepNum := by simp

/-- On a finite vertex type, `G.CliqueFree 3` holds if and only if `G.cliqueNum ≤ 2`. -/
theorem cliqueFree_three_iff_cliqueNum_le_two [Finite V] (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ G.cliqueNum ≤ 2 := by
  constructor
  · intro hcf; by_contra hlt
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (n := 3) (by rw [hs.card_eq]; omega)
    exact hcf t ⟨hs.isClique.subset hts, htcard⟩
  · intro hle s hs
    have h3 : 3 ≤ G.cliqueNum := hs.card_eq ▸ hs.isClique.card_le_cliqueNum
    omega

/-- Nontrivial positive witness for `SimpleGraph.IsListColoring`. -/
theorem exists_nontrivial_isListColoring :
    ∃ V : Type, Nontrivial V ∧ ∃ (G : SimpleGraph V) (L : V → Finset ℕ) (c : V → ℕ),
      G.IsListColoring L c :=
  ⟨Fin 3, inferInstance, completeGraph (Fin 3), fun _ ↦ Finset.range 3, fun i ↦ i.val,
    ⟨fun i ↦ Finset.mem_range.mpr i.isLt, fun _ _ huv h ↦ huv (Fin.ext h)⟩⟩

/-- Nontrivial negative witness for `SimpleGraph.IsListColoring`. -/
theorem exists_nontrivial_not_isListColoring :
    ∃ V : Type, Nontrivial V ∧ ∃ (G : SimpleGraph V) (L : V → Finset ℕ) (c : V → ℕ),
      ¬ G.IsListColoring L c :=
  ⟨Fin 2, inferInstance, completeGraph (Fin 2), fun _ ↦ {0}, fun _ ↦ 0,
    fun ⟨_, hadj⟩ ↦ hadj Fin.zero_ne_one rfl⟩

/-- Nontrivial positive witness for `SimpleGraph.IsListColorable`. -/
theorem exists_nontrivial_isListColorable :
    ∃ V : Type, Nontrivial V ∧ ∃ (G : SimpleGraph V) (L : V → Finset ℕ), G.IsListColorable L :=
  ⟨Fin 3, inferInstance, completeGraph (Fin 3), fun _ ↦ Finset.range 3,
    isChoosable_fin_card 3 (completeGraph (Fin 3)) (fun _ ↦ Finset.range 3) fun _ ↦ by simp⟩

/-- Nontrivial negative witness for `SimpleGraph.IsListColorable`. -/
theorem exists_nontrivial_not_isListColorable :
    ∃ V : Type, Nontrivial V ∧ ∃ (G : SimpleGraph V) (L : V → Finset ℕ), ¬ G.IsListColorable L :=
  ⟨Fin 2, inferInstance, completeGraph (Fin 2), fun _ ↦ ∅,
    fun ⟨_, hc, _⟩ ↦ Finset.notMem_empty _ (hc 0)⟩

/-- Nontrivial positive witness for `SimpleGraph.IsChoosable`. -/
theorem exists_nontrivial_isChoosable :
    ∃ V : Type, Nontrivial V ∧ ∃ (G : SimpleGraph V) (k : ℕ), G.IsChoosable k :=
  ⟨Fin 3, inferInstance, completeGraph (Fin 3), 3, isChoosable_fin_card 3 _⟩

/-- Nontrivial negative witness for `SimpleGraph.IsChoosable`. -/
theorem exists_nontrivial_not_isChoosable :
    ∃ V : Type, Nontrivial V ∧ ∃ (G : SimpleGraph V) (k : ℕ), ¬ G.IsChoosable k := by
  refine ⟨Fin 3, inferInstance, completeGraph (Fin 3), 2, fun h ↦ ?_⟩
  obtain ⟨c⟩ := h.colorable
  have hcard := Fintype.card_le_of_injective c fun _ _ hij ↦ by_contra fun hne ↦ c.valid hne hij
  simp at hcard

end ListColoring

/-! ### 5. Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

variable {V : Type*}

/-- Every `2`-colorable (bipartite) simple graph is `3`-colorable. -/
theorem Colorable.colorable_three_of_two {G : SimpleGraph V} (hG : G.Colorable 2) :
    G.Colorable 3 := hG.mono (by decide)

/-- standard Lean axioms Grötzsch base case: the $5$-cycle `cycleGraph 5` is triangle-free. -/
theorem cliqueFree_three_cycleGraph_five : (cycleGraph 5).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have h1 := hs.isClique (by simp) (by simp) hab
  have h2 := hs.isClique (by simp) (by simp) hac
  have h3 := hs.isClique (by simp) (by simp) hbc
  revert a b c h1 h2 h3; decide

/-- standard Lean axioms Grötzsch base case: the $5$-cycle `cycleGraph 5` is `3`-colorable. -/
theorem colorable_three_cycleGraph_five : (cycleGraph 5).Colorable 3 := by
  let c : Fin 5 → Fin 3 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2
  refine ⟨Coloring.mk c fun {u v} huv ↦ ?_⟩; revert u v huv; decide

/-- The $11$-vertex Grötzsch graph (Mycielskian of $C_5$) on `Fin 11`: vertices `0..4` form a
$5$-cycle, shadow vertices `5..9` mirror the neighborhoods of `0..4` on the $5$-cycle, and apex
vertex `10` is adjacent to all shadow vertices `5..9`. -/
def grotzschGraph : SimpleGraph (Fin 11) where
  Adj u v :=
    (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
      (u.val < 5 ∧ 5 ≤ v.val ∧ v.val < 10 ∧
        ((u.val + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val)) ∨
      (5 ≤ u.val ∧ u.val < 10 ∧ v.val < 5 ∧
        ((v.val + 1) % 5 = u.val - 5 ∨ (u.val - 5 + 1) % 5 = v.val)) ∨
      (u.val = 10 ∧ 5 ≤ v.val ∧ v.val < 10) ∨ (5 ≤ u.val ∧ u.val < 10 ∧ v.val = 10)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional expansion of `SimpleGraph.grotzschGraph`. -/
theorem grotzschGraph_def :
    grotzschGraph = SimpleGraph.mk
      (fun u v : Fin 11 ↦
        (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
          (u.val < 5 ∧ 5 ≤ v.val ∧ v.val < 10 ∧
            ((u.val + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val)) ∨
          (5 ≤ u.val ∧ u.val < 10 ∧ v.val < 5 ∧
            ((v.val + 1) % 5 = u.val - 5 ∨ (u.val - 5 + 1) % 5 = v.val)) ∨
          (u.val = 10 ∧ 5 ≤ v.val ∧ v.val < 10) ∨ (5 ≤ u.val ∧ u.val < 10 ∧ v.val = 10))
      ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h <;> tauto⟩
      ⟨fun _ h ↦ by omega⟩ := rfl

@[simp, grind =]
theorem grotzschGraph_adj {u v : Fin 11} :
    grotzschGraph.Adj u v ↔
      (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
        (u.val < 5 ∧ 5 ≤ v.val ∧ v.val < 10 ∧
          ((u.val + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val)) ∨
        (5 ≤ u.val ∧ u.val < 10 ∧ v.val < 5 ∧
          ((v.val + 1) % 5 = u.val - 5 ∨ (u.val - 5 + 1) % 5 = v.val)) ∨
        (u.val = 10 ∧ 5 ≤ v.val ∧ v.val < 10) ∨ (5 ≤ u.val ∧ u.val < 10 ∧ v.val = 10) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.grotzschGraph`. -/
instance instDecidableRelGrotzschGraphAdj : DecidableRel grotzschGraph.Adj := fun u v ↦ by
  rw [grotzschGraph_adj]; infer_instance

/-- The $11$-vertex Grötzsch graph is triangle-free (`grotzschGraph.CliqueFree 3`). -/
theorem cliqueFree_three_grotzschGraph : grotzschGraph.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have h1 := grotzschGraph_adj.mp (hs.isClique (by simp) (by simp) hab)
  have h2 := grotzschGraph_adj.mp (hs.isClique (by simp) (by simp) hac)
  have h3 := grotzschGraph_adj.mp (hs.isClique (by simp) (by simp) hbc)
  have := a.isLt; have := b.isLt; have := c.isLt; omega

/-- Sharpness witness for Grötzsch's theorem: the triangle-free $11$-vertex Grötzsch graph is not
`3`-colorable, proving that planarity cannot be omitted from Grötzsch's theorem. -/
theorem not_colorable_three_grotzschGraph : ¬ grotzschGraph.Colorable 3 := by
  rintro ⟨c⟩
  have hshadow : ∀ i : Fin 5, c ⟨i.val + 5, by omega⟩ ≠ c 10 := fun i ↦
    c.valid (grotzschGraph_adj.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp, by simp; omega, rfl⟩)))))
  let c' : Fin 5 → Fin 3 := fun i ↦
    if c ⟨i.val, by omega⟩ = c 10 then c ⟨i.val + 5, by omega⟩ else c ⟨i.val, by omega⟩
  have hc'_ne : ∀ i : Fin 5, c' i ≠ c 10 := fun i ↦ by
    dsimp [c']; split_ifs with h; · exact hshadow i
    · exact h
  have hc'_adj : ∀ i j : Fin 5, (i.val + 1) % 5 = j.val → c' i ≠ c' j := by
    intro i j hij
    have hij_g : grotzschGraph.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ :=
      grotzschGraph_adj.mpr (Or.inl ⟨i.isLt, j.isLt, Or.inl hij⟩)
    have hish_j : grotzschGraph.Adj ⟨i.val + 5, by omega⟩ ⟨j.val, by omega⟩ :=
      grotzschGraph_adj.mpr (Or.inr (Or.inr (Or.inl
        ⟨by simp, by simp; omega, j.isLt, Or.inr (by simpa using hij)⟩)))
    have hi_jsh : grotzschGraph.Adj ⟨i.val, by omega⟩ ⟨j.val + 5, by omega⟩ :=
      grotzschGraph_adj.mpr (Or.inr (Or.inl
        ⟨i.isLt, by simp, by simp; omega, Or.inl (by simpa using hij)⟩))
    dsimp [c']; split_ifs with hi hj hj
    · exact (c.valid hij_g (hi.trans hj.symm)).elim
    · exact c.valid hish_j
    · exact c.valid hi_jsh
    · exact c.valid hij_g
  have hneq : ∀ a b : Fin 3, a ≠ c 10 → b ≠ c 10 → a ≠ b →
      ∀ x : Fin 3, x ≠ c 10 → x = a ∨ x = b := fun a b ha hb hab x hx ↦ by
    have := (c 10).isLt; have := a.isLt; have := b.isLt; have := x.isLt
    have := Fin.val_ne_of_ne ha; have := Fin.val_ne_of_ne hb
    have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hx
    exact (by omega : x.val = a.val ∨ x.val = b.val).imp Fin.ext Fin.ext
  have h01 := hc'_adj 0 1 (by decide)
  have h20 : c' 2 = c' 0 := (hneq _ _ (hc'_ne 0) (hc'_ne 1) h01 (c' 2) (hc'_ne 2)).resolve_right
    (hc'_adj 1 2 (by decide)).symm
  have h31 : c' 3 = c' 1 := (hneq _ _ (hc'_ne 0) (hc'_ne 1) h01 (c' 3) (hc'_ne 3)).resolve_left
    (h20 ▸ (hc'_adj 2 3 (by decide)).symm)
  have h40' : c' 4 = c' 0 := (hneq _ _ (hc'_ne 0) (hc'_ne 1) h01 (c' 4) (hc'_ne 4)).resolve_right
    (h31 ▸ (hc'_adj 3 4 (by decide)).symm)
  exact hc'_adj 4 0 (by decide) h40'

/-- standard Lean axioms Thomassen base case: $K_4$ on `Fin 4` is `4`-choosable. -/
theorem isChoosable_four_completeGraph_fin4 : (completeGraph (Fin 4)).IsChoosable 4 := by
  simpa using isChoosable_nat_card (completeGraph (Fin 4))

/-- standard Lean axioms Thomassen base case: $K_4$ on `Fin 4` is `5`-choosable. -/
theorem isChoosable_five_completeGraph_fin4 : (completeGraph (Fin 4)).IsChoosable 5 :=
  isChoosable_four_completeGraph_fin4.mono (by decide)

/-- standard Lean axioms Thomassen base case: every finite acyclic simple graph (forest) is
`2`-choosable. -/
theorem IsAcyclic.isChoosable_two [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.IsChoosable 2 :=
  isChoosable_succ_of_hereditary (P := fun H ↦ H.IsAcyclic)
    (fun S hH _ _ hp ↦ hH _ (hp.map (f := (Embedding.induce S).toHom) Subtype.val_injective))
    (fun hH ↦ hH.exists_degree_le_one) hG

/-- standard Lean axioms Thomassen base case: every finite acyclic simple graph (forest) is
`5`-choosable. -/
theorem IsAcyclic.isChoosable_five [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.IsChoosable 5 := hG.isChoosable_two.mono (by decide)

/-- Sharpness witness for Thomassen's theorem: $K_6$ on `Fin 6` is not `5`-choosable. -/
theorem not_isChoosable_five_completeGraph_fin6 : ¬ (completeGraph (Fin 6)).IsChoosable 5 := by
  intro h; have hle := h.colorable.chromaticNumber_le
  rw [chromaticNumber_top, Fintype.card_fin] at hle; norm_cast at hle

/-- Tightness witness: the planar complete graph $K_4$ on `Fin 4` is not `3`-choosable. -/
theorem not_isChoosable_three_completeGraph_fin4 : ¬ (completeGraph (Fin 4)).IsChoosable 3 :=
  fun h ↦ PaperLib.FourColor.not_colorable_three_completeGraph_fin4 h.colorable

end BaseCasesAndSharpness

/-! ### 6. Canonical Megatheorems and `@[megatheorem_corollary]` Consequences -/

section PlanarColoringMegatheorems

variable {V : Type*}

private lemma div_le_of_le_mul_nat {a b k : ℕ} (hk : 0 < k) (h : a ≤ k * b) :
    (a : ℝ) / (k : ℝ) ≤ (b : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
  have hcast : (a : ℝ) ≤ (k : ℝ) * (b : ℝ) := by exact_mod_cast h
  linarith

/-- **Kuratowski--Wagner--Fáry Planarity Theorem** (Kuratowski 1930; Wagner 1937; Fáry 1948):
every finite Kuratowski-planar simple graph admits a straight-line planar drawing in `ℂ`. -/
theorem IsKuratowskiPlanar.isStraightLinePlanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsKuratowskiPlanar) : G.IsStraightLinePlanar :=
  exists_straightLine_planarDrawing_of_isKuratowskiPlanar (fun _ hH ↦ hH.isWagnerPlanar) hG

/-- **Euler's Planar Edge Bound**: every finite topologically planar simple graph satisfies
`SimpleGraph.SatisfiesEulerPlanarBound`. -/
theorem IsTopologicallyPlanar.satisfiesEulerPlanarBound [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.SatisfiesEulerPlanarBound :=
  -- Proved via Euler's formula; preserves sibling hygiene scope (id:5FHdo4PT)
  hG.euler_edge_bounds

/-- **Grötzsch's Three-Color Theorem** (Grötzsch 1959): every finite triangle-free Wagner-planar
simple graph is `3`-colorable. -/
theorem IsWagnerPlanar.colorable_three_of_cliqueFree [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) : G.Colorable 3 :=
  hG.colorable_three_of_cliqueFree_proof hcf

/-- **Thomassen's Five-Choosability Theorem** (Thomassen 1994): every finite Wagner-planar simple
graph is `5`-choosable. -/
theorem IsWagnerPlanar.isChoosable_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) : G.IsChoosable 5 :=
  fun L hL ↦ exists_listColoring_five_of_isWagnerPlanar hG L hL

/-! #### Planarity Characterization Corollaries -/

private lemma isKuratowskiPlanar_of_euler {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    G.IsKuratowskiPlanar :=
  ⟨fun h5 ↦ not_satisfiesEulerPlanarBound_completeGraph_fin5
      (h5.isTopologicallyPlanar hG).satisfiesEulerPlanarBound,
    fun h33 ↦ not_satisfiesEulerPlanarBound_completeBipartiteGraph_fin3
      (h33.isTopologicallyPlanar hG).satisfiesEulerPlanarBound⟩

/-- Four-way equivalence of topological, straight-line, Kuratowski, and Wagner planarity. -/
theorem tfae_isTopologicallyPlanar [Finite V] (G : SimpleGraph V) :
    List.TFAE [G.IsTopologicallyPlanar, G.IsStraightLinePlanar,
      G.IsKuratowskiPlanar, G.IsWagnerPlanar] := by
  tfae_have 1 → 3 := isKuratowskiPlanar_of_euler
  tfae_have 3 → 2 := IsKuratowskiPlanar.isStraightLinePlanar
  tfae_have 2 → 1 := IsStraightLinePlanar.isTopologicallyPlanar
  tfae_have 3 ↔ 4 := (isWagnerPlanar_iff_isKuratowskiPlanar G).symm
  tfae_finish

/-- For finite simple graphs, topological planarity is equivalent to straight-line planarity. -/
theorem isTopologicallyPlanar_iff_isStraightLinePlanar [Finite V]
    (G : SimpleGraph V) : G.IsTopologicallyPlanar ↔ G.IsStraightLinePlanar :=
  (tfae_isTopologicallyPlanar G).out 1 2

/-- For finite simple graphs, topological planarity is equivalent to Kuratowski planarity. -/
theorem isTopologicallyPlanar_iff_isKuratowskiPlanar [Finite V]
    (G : SimpleGraph V) : G.IsTopologicallyPlanar ↔ G.IsKuratowskiPlanar :=
  (tfae_isTopologicallyPlanar G).out 1 3

/-- For finite simple graphs, topological planarity is equivalent to Wagner planarity. -/
theorem isTopologicallyPlanar_iff_isWagnerPlanar [Finite V]
    (G : SimpleGraph V) : G.IsTopologicallyPlanar ↔ G.IsWagnerPlanar :=
  (tfae_isTopologicallyPlanar G).out 1 4

/-! #### Euler Edge-Bound and Elementary Degeneracy Corollaries -/

/-- Every finite topologically planar graph with $|V| \ge 3$ satisfies $|E| + 6 \le 3|V|$. -/
theorem IsTopologicallyPlanar.ncard_edgeSet_add_six_le [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Nat.card V := hG.satisfiesEulerPlanarBound.1 hV

/-- Every finite triangle-free topologically planar graph ($|V| \ge 3$) has $|E| + 4 \le 2|V|$. -/
theorem IsTopologicallyPlanar.ncard_edgeSet_add_four_le_of_cliqueFree
    [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hV : 3 ≤ Nat.card V)
    (hcf : G.CliqueFree 3) : G.edgeSet.ncard + 4 ≤ 2 * Nat.card V :=
  hG.satisfiesEulerPlanarBound.2 hV hcf

/-- Clique-number formulation ($\omega(G) \le 2$) of the triangle-free Euler planar edge bound. -/
theorem IsTopologicallyPlanar.ncard_edgeSet_add_four_le_of_cliqueNum_le_two
    [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hV : 3 ≤ Nat.card V)
    (hω : G.cliqueNum ≤ 2) : G.edgeSet.ncard + 4 ≤ 2 * Nat.card V :=
  hG.ncard_edgeSet_add_four_le_of_cliqueFree hV ((cliqueFree_three_iff_cliqueNum_le_two G).mpr hω)

/-- Every finite Wagner-planar simple graph satisfies `SimpleGraph.SatisfiesEulerPlanarBound`. -/
theorem IsWagnerPlanar.satisfiesEulerPlanarBound [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) : G.SatisfiesEulerPlanarBound :=
  hG.isKuratowskiPlanar.isStraightLinePlanar.isTopologicallyPlanar.satisfiesEulerPlanarBound

/-- Every finite topologically planar simple graph is `6`-choosable (via Euler degeneracy). -/
theorem IsTopologicallyPlanar.isChoosable_six [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) : G.IsChoosable 6 :=
  isChoosable_six_of_forall_induce_satisfiesEulerPlanarBound fun S ↦
    (hG.induce S).satisfiesEulerPlanarBound

/-- Every finite topologically planar simple graph is `6`-colorable (via Euler degeneracy). -/
theorem IsTopologicallyPlanar.colorable_six [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) : G.Colorable 6 :=
  hG.isChoosable_six.colorable

/-- Every finite triangle-free topologically planar simple graph is `4`-choosable. -/
theorem IsTopologicallyPlanar.isChoosable_four_of_cliqueFree [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) : G.IsChoosable 4 :=
  isChoosable_four_of_forall_induce_satisfiesEulerPlanarBound_of_cliqueFree_three hcf fun S ↦
    (hG.induce S).satisfiesEulerPlanarBound

/-! #### Four-Color Theorem Transfer and Planar Independence Bounds -/

/-- Every topologically planar simple graph on an arbitrary vertex type `V` is `4`-colorable. -/
@[megatheorem_corollary] theorem IsTopologicallyPlanar.colorable_four {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.Colorable 4 :=
  PaperLib.FourColor.IsWagnerPlanar.colorable_four_general
    (isKuratowskiPlanar_of_euler hG).isWagnerPlanar

/-- Every Kuratowski-planar simple graph on an arbitrary vertex type `V` is `4`-colorable. -/
@[megatheorem_corollary] theorem IsKuratowskiPlanar.colorable_four {G : SimpleGraph V}
    (hG : G.IsKuratowskiPlanar) : G.Colorable 4 :=
  PaperLib.FourColor.IsWagnerPlanar.colorable_four_general hG.isWagnerPlanar

/-- Every straight-line planar simple graph on an arbitrary vertex type `V` is `4`-colorable. -/
@[megatheorem_corollary] theorem IsStraightLinePlanar.colorable_four {G : SimpleGraph V}
    (hG : G.IsStraightLinePlanar) : G.Colorable 4 := hG.isTopologicallyPlanar.colorable_four

/-- Every topologically planar simple graph has chromatic number at most `4` in `ℕ∞`. -/
@[megatheorem_corollary] theorem IsTopologicallyPlanar.chromaticNumber_le_four {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.chromaticNumber ≤ 4 := hG.colorable_four.chromaticNumber_le

/-- Every topologically planar simple graph has `G.chromaticNumber.toNat ≤ 4`. -/
@[megatheorem_corollary] theorem IsTopologicallyPlanar.toNat_chromaticNumber_le_four
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) : G.chromaticNumber.toNat ≤ 4 :=
  ENat.toNat_le_of_le_natCast hG.chromaticNumber_le_four

/-- Every Wagner-planar simple graph has `G.chromaticNumber.toNat ≤ 4`. -/
@[megatheorem_corollary] theorem IsWagnerPlanar.toNat_chromaticNumber_le_four {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) : G.chromaticNumber.toNat ≤ 4 :=
  ENat.toNat_le_of_le_natCast (PaperLib.FourColor.IsWagnerPlanar.chromaticNumber_le_four hG)

/-- Every finite Wagner-planar simple graph `G` satisfies `Nat.card V ≤ 4 * G.indepNum`. -/
@[megatheorem_corollary] theorem IsWagnerPlanar.natCard_le_four_mul_indepNum [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) : Nat.card V ≤ 4 * G.indepNum :=
  le_mul_indepNum_of_colorable (PaperLib.FourColor.IsWagnerPlanar.colorable_four hG)

/-- Fractional independence lower bound: `|V| / 4 ≤ α(G)` for finite Wagner-planar `G`. -/
@[megatheorem_corollary] theorem IsWagnerPlanar.div_four_le_indepNum [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) : (Nat.card V : ℝ) / 4 ≤ (G.indepNum : ℝ) := by
  simpa using div_le_of_le_mul_nat (k := 4) (by decide) hG.natCard_le_four_mul_indepNum

/-- Ceiling independence lower bound: `⌈|V| / 4⌉₊ ≤ α(G)` for finite Wagner-planar `G`. -/
@[megatheorem_corollary] theorem IsWagnerPlanar.ceil_div_four_le_indepNum [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) : ⌈(Nat.card V : ℝ) / 4⌉₊ ≤ G.indepNum :=
  Nat.ceil_le.mpr hG.div_four_le_indepNum

/-- Every finite topologically planar simple graph `G` satisfies `Nat.card V ≤ 4 * G.indepNum`. -/
@[megatheorem_corollary] theorem IsTopologicallyPlanar.natCard_le_four_mul_indepNum [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) : Nat.card V ≤ 4 * G.indepNum :=
  (isKuratowskiPlanar_of_euler hG).isWagnerPlanar.natCard_le_four_mul_indepNum

/-- Fractional independence lower bound for finite topologically planar simple graphs. -/
@[megatheorem_corollary] theorem IsTopologicallyPlanar.div_four_le_indepNum [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) : (Nat.card V : ℝ) / 4 ≤ (G.indepNum : ℝ) :=
  (isKuratowskiPlanar_of_euler hG).isWagnerPlanar.div_four_le_indepNum

/-- Ceiling independence lower bound for finite topologically planar simple graphs. -/
@[megatheorem_corollary] theorem IsTopologicallyPlanar.ceil_div_four_le_indepNum [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) : ⌈(Nat.card V : ℝ) / 4⌉₊ ≤ G.indepNum :=
  (isKuratowskiPlanar_of_euler hG).isWagnerPlanar.ceil_div_four_le_indepNum

/-! #### Grötzsch Three-Coloring Corollaries -/

/-- Every triangle-free Wagner-planar simple graph on an arbitrary vertex type `V` is `3`-colorable
(Grötzsch's theorem + De Bruijn--Erdős compactness). -/
theorem IsWagnerPlanar.colorable_three_general_of_cliqueFree
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) : G.Colorable 3 :=
  PaperLib.FourColor.colorable_of_forall_finite_induce fun S ↦
    (hG.of_isMinor (isMinor_induce G (S : Set V))).colorable_three_of_cliqueFree
      (hcf.comap ⟨Copy.induce G (S : Set V)⟩)

/-- Every triangle-free topologically planar graph on an arbitrary vertex type is `3`-colorable. -/
theorem IsTopologicallyPlanar.colorable_three_of_cliqueFree
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) : G.Colorable 3 :=
  hG.isKuratowskiPlanar.isWagnerPlanar.colorable_three_general_of_cliqueFree hcf

/-- Clique-number formulation ($\omega(G) \le 2$) of Grötzsch's three-color theorem. -/
theorem IsTopologicallyPlanar.colorable_three_of_cliqueNum_le_two
    [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hω : G.cliqueNum ≤ 2) :
    G.Colorable 3 :=
  hG.colorable_three_of_cliqueFree ((cliqueFree_three_iff_cliqueNum_le_two G).mpr hω)

/-- Every triangle-free Wagner-planar simple graph has chromatic number at most `3` in `ℕ∞`. -/
theorem IsWagnerPlanar.chromaticNumber_le_three_of_cliqueFree
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) : G.chromaticNumber ≤ 3 :=
  (hG.colorable_three_general_of_cliqueFree hcf).chromaticNumber_le

/-- Every triangle-free topologically planar simple graph has chromatic number at most `3`. -/
theorem IsTopologicallyPlanar.chromaticNumber_le_three_of_cliqueFree
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) :
    G.chromaticNumber ≤ 3 := (hG.colorable_three_of_cliqueFree hcf).chromaticNumber_le

/-- Every finite triangle-free Wagner-planar graph satisfies `Nat.card V ≤ 3 * G.indepNum`. -/
theorem IsWagnerPlanar.natCard_le_three_mul_indepNum_of_cliqueFree
    [Finite V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) :
    Nat.card V ≤ 3 * G.indepNum :=
  le_mul_indepNum_of_colorable (hG.colorable_three_of_cliqueFree hcf)

/-- Fractional independence lower bound for finite triangle-free Wagner-planar simple graphs. -/
theorem IsWagnerPlanar.div_three_le_indepNum_of_cliqueFree [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) :
    (Nat.card V : ℝ) / 3 ≤ (G.indepNum : ℝ) := by
  simpa using div_le_of_le_mul_nat (k := 3) (by decide)
    (hG.natCard_le_three_mul_indepNum_of_cliqueFree hcf)

/-- Ceiling independence lower bound for finite triangle-free Wagner-planar simple graphs. -/
theorem IsWagnerPlanar.ceil_div_three_le_indepNum_of_cliqueFree [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) :
    ⌈(Nat.card V : ℝ) / 3⌉₊ ≤ G.indepNum :=
  Nat.ceil_le.mpr (hG.div_three_le_indepNum_of_cliqueFree hcf)

/-- Ceiling independence lower bound for finite triangle-free topologically planar graphs. -/
theorem IsTopologicallyPlanar.ceil_div_three_le_indepNum_of_cliqueFree
    [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) :
    ⌈(Nat.card V : ℝ) / 3⌉₊ ≤ G.indepNum :=
  hG.isKuratowskiPlanar.isWagnerPlanar.ceil_div_three_le_indepNum_of_cliqueFree hcf

/-- Clique-number formulation ($\omega(G) \le 2$) of the triangle-free planar independence bound. -/
theorem IsTopologicallyPlanar.ceil_div_three_le_indepNum_of_cliqueNum_le_two [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hω : G.cliqueNum ≤ 2) :
    ⌈(Nat.card V : ℝ) / 3⌉₊ ≤ G.indepNum :=
  hG.ceil_div_three_le_indepNum_of_cliqueFree ((cliqueFree_three_iff_cliqueNum_le_two G).mpr hω)

/-! #### Thomassen Five-Choosability Corollaries -/

/-- Every finite topologically planar simple graph is `5`-choosable. -/
theorem IsTopologicallyPlanar.isChoosable_five [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) : G.IsChoosable 5 :=
  hG.isKuratowskiPlanar.isWagnerPlanar.isChoosable_five

/-- Every finite Wagner-planar simple graph has list chromatic number at most `5`. -/
theorem IsWagnerPlanar.listChromaticNumber_le_five [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) : G.listChromaticNumber ≤ 5 :=
  Nat.sInf_le hG.isChoosable_five

/-- Every finite topologically planar simple graph has list chromatic number at most `5`. -/
theorem IsTopologicallyPlanar.listChromaticNumber_le_five [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) : G.listChromaticNumber ≤ 5 :=
  Nat.sInf_le hG.isChoosable_five

/-- Every finite Wagner-planar simple graph is `5`-colorable (via Thomassen's theorem). -/
theorem IsWagnerPlanar.colorable_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) : G.Colorable 5 := hG.isChoosable_five.colorable

/-- Every finite topologically planar simple graph is `5`-colorable (via Thomassen's theorem). -/
theorem IsTopologicallyPlanar.colorable_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.Colorable 5 := hG.isChoosable_five.colorable

end PlanarColoringMegatheorems

end SimpleGraph
