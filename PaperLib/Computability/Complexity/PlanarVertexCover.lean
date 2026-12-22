module

public import PaperLib.Computability.Complexity.VertexCover
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PlanarCubicReduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Planar Cubic Vertex Cover: Mohar's Reduction, Sharpness, and $\mathrm{NP}$-Completeness

Formalizes `2`-vertex-connected Wagner-planar cubic simple graphs
(`SimpleGraph.IsTwoConnectedPlanarCubic`, `SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic`),
defines the restricted Vertex Cover decision language
`Computability.twoConnectedPlanarCubicVertexCoverLanguage`, proves its membership in
`Computability.InNP` and non-vacuity on $K_4$ together with hypothesis-sharpness results
(polynomial-time solvability of `1`-regular Vertex Cover via exact vertex cover number
$\lfloor |V|/2 \rfloor$, non-planarity separation on $K_{3,3}$, and `2`-connectivity separation on
$K_4 \oplus_g K_4$), proves Mohar's (2001, Corollary 3.3) polynomial-time many-one reduction from
3-SAT via the 2D planar cubic tile-grid construction, and derives the resulting unconditional
$\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and $\mathrm{P} = \mathrm{NP}$ collapse
theorems from standard Lean axioms.

## Main declarations

- **Predicates**: `SimpleGraph.IsCubic`, `SimpleGraph.Iso.isCubic_iff`,
  `SimpleGraph.IsTwoConnectedPlanarCubic`, `SimpleGraph.Iso.isTwoConnectedPlanarCubic_iff`,
  `SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic`, `SimpleGraph.FinGraph.IsOneRegular`.
- **$K_4$ witnesses & sharpness**:
  `Computability.twoConnectedPlanarCubicVertexCoverLanguage`,
  `Computability.twoConnectedPlanarCubicVertexCoverLanguage_inNP`,
  `SimpleGraph.isTwoConnectedPlanarCubic_completeGraph_fin4`,
  `Computability.k4YesRestrictedWitness`, `Computability.k4NoRestrictedWitness`,
  `Computability.exists_mem_and_not_mem_twoConnectedPlanarCubicVertexCoverLanguage`,
  `SimpleGraph.IsRegularOfDegree.vertexCoverNum_eq_half_card`,
  `Computability.oneRegularVertexCoverLanguage`, `Computability.inP_oneRegularVertexCoverLanguage`,
  `SimpleGraph.isMinor_of_sum_of_connected`, `SimpleGraph.isWagnerPlanar_sum_iff`,
  `SimpleGraph.isCubic_sum_iff`, `SimpleGraph.isCubic_completeBipartiteGraph_fin3`,
  `SimpleGraph.twoConnected_cubic_not_planar_completeBipartiteGraph_fin3`,
  `SimpleGraph.planar_cubic_not_twoConnected_sum_completeGraph_fin4`.
- **Mohar (2001) reduction & unconditional $\mathrm{NP}$-completeness**:
  `Computability.polyTimeManyOneReducible_threeSAT_twoConnectedPlanarCubicVertexCover`,
  `Computability.twoConnectedPlanarCubicVertexCoverLanguage_isNPHard`,
  `Computability.twoConnectedPlanarCubicVertexCoverLanguage_isNPComplete`,
  `Computability.inP_twoConnectedPlanarCubicVertexCoverLanguage_iff_eq`.

## References

* Atílio Gomes Luiz, Francisco Anderson Silva Vieira, *Independent [k]-Roman Domination on
  Graphs*, arXiv:2406.11688 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Section 1: 2-Connected Planar Cubic and 1-Regular Simple Graph Predicates -/

section Predicates

/-- A simple graph `G` on `V` is *cubic* if `G` is locally finite of uniform degree `3`. -/
def IsCubic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (_ : G.LocallyFinite), G.IsRegularOfDegree 3

lemma isCubic_def {V : Type*} (G : SimpleGraph V) :
    G.IsCubic = (∃ (_ : G.LocallyFinite), G.IsRegularOfDegree 3) := rfl

@[simp, grind =]
theorem isCubic_iff {V : Type*} {G : SimpleGraph V} [inst : G.LocallyFinite] :
    G.IsCubic ↔ G.IsRegularOfDegree 3 := by
  refine ⟨fun ⟨l, h⟩ ↦ ?_, fun h ↦ ⟨inst, h⟩⟩
  have hl : l = inst := funext fun _ ↦ Subsingleton.elim _ _
  exact hl ▸ h

/-- Instance-free `encard` characterization of `SimpleGraph.IsCubic`. -/
theorem isCubic_iff_encard {V : Type*} {G : SimpleGraph V} :
    G.IsCubic ↔ ∀ v : V, (G.neighborSet v).encard = 3 := by
  refine ⟨fun ⟨l, hreg⟩ v ↦ ?_, fun henc ↦ ?_⟩
  · have henc := @encard_neighborSet V G v (l v); rwa [hreg v] at henc
  · classical
    let l : G.LocallyFinite := fun v ↦ (Set.encard_ne_top_iff.mp (by simp [henc v])).fintype
    refine ⟨l, fun v ↦ ?_⟩
    have henc' := @encard_neighborSet V G v (l v); rw [henc v] at henc'; exact_mod_cast henc'.symm

/-- Graph isomorphism invariance of `SimpleGraph.IsCubic`. -/
theorem Iso.isCubic_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCubic ↔ H.IsCubic := by
  rw [isCubic_iff_encard, isCubic_iff_encard]
  have hnbhd : ∀ v : V, e '' G.neighborSet v = H.neighborSet (e v) := fun v ↦ by
    ext w; simp only [Set.mem_image, mem_neighborSet]
    exact ⟨fun ⟨u, huv, h⟩ ↦ h ▸ e.map_rel_iff.mpr huv,
      fun hw ↦ ⟨e.symm w, e.map_rel_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩
  have henc : ∀ v : V, (H.neighborSet (e v)).encard = (G.neighborSet v).encard := fun v ↦ by
    rw [← hnbhd v, e.injective.encard_image]
  exact ⟨fun hG w ↦ by obtain ⟨v, rfl⟩ := e.surjective w; rw [henc v, hG v],
    fun hH v ↦ by rw [← henc v, hH (e v)]⟩

/-- A simple graph `G` on `V` is *2-connected planar cubic* if `G` is `2`-vertex-connected,
Wagner-planar (excluding $K_5$ and $K_{3,3}$ as connected branch-set minors), and cubic. -/
def IsTwoConnectedPlanarCubic {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsVertexConnected 2 ∧ G.IsWagnerPlanar ∧ G.IsCubic

/-- Definitional unfolding of `SimpleGraph.IsTwoConnectedPlanarCubic`. -/
lemma isTwoConnectedPlanarCubic_def {V : Type*} (G : SimpleGraph V) :
    G.IsTwoConnectedPlanarCubic = (G.IsVertexConnected 2 ∧ G.IsWagnerPlanar ∧ G.IsCubic) := rfl

/-- Characterization of `SimpleGraph.IsTwoConnectedPlanarCubic` on locally finite graphs. -/
@[simp, grind =]
theorem isTwoConnectedPlanarCubic_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] :
    G.IsTwoConnectedPlanarCubic ↔
      G.IsVertexConnected 2 ∧ G.IsWagnerPlanar ∧ G.IsRegularOfDegree 3 := by
  rw [isTwoConnectedPlanarCubic_def, isCubic_iff]

/-- Instance-free `encard` characterization of `SimpleGraph.IsTwoConnectedPlanarCubic`. -/
theorem isTwoConnectedPlanarCubic_iff_encard {V : Type*} {G : SimpleGraph V} :
    G.IsTwoConnectedPlanarCubic ↔
      G.IsVertexConnected 2 ∧ G.IsWagnerPlanar ∧ ∀ v : V, (G.neighborSet v).encard = 3 := by
  rw [isTwoConnectedPlanarCubic_def, isCubic_iff_encard]

theorem IsTwoConnectedPlanarCubic.isVertexConnected {V : Type*} {G : SimpleGraph V}
    (h : G.IsTwoConnectedPlanarCubic) : G.IsVertexConnected 2 := h.1

theorem IsTwoConnectedPlanarCubic.isWagnerPlanar {V : Type*} {G : SimpleGraph V}
    (h : G.IsTwoConnectedPlanarCubic) : G.IsWagnerPlanar := h.2.1

theorem IsTwoConnectedPlanarCubic.isCubic {V : Type*} {G : SimpleGraph V}
    (h : G.IsTwoConnectedPlanarCubic) : G.IsCubic := h.2.2

theorem IsTwoConnectedPlanarCubic.isRegularOfDegree {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (h : G.IsTwoConnectedPlanarCubic) : G.IsRegularOfDegree 3 :=
  isCubic_iff.mp h.2.2

theorem IsTwoConnectedPlanarCubic.encard_neighborSet_eq {V : Type*} {G : SimpleGraph V}
    (h : G.IsTwoConnectedPlanarCubic) (v : V) : (G.neighborSet v).encard = 3 :=
  isCubic_iff_encard.mp h.2.2 v

/-- Graph isomorphism invariance of `SimpleGraph.IsTwoConnectedPlanarCubic`. -/
theorem Iso.isTwoConnectedPlanarCubic_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsTwoConnectedPlanarCubic ↔ H.IsTwoConnectedPlanarCubic :=
  and_congr e.isVertexConnected_iff.symm (and_congr e.isWagnerPlanar_iff e.isCubic_iff)

/-- Predicate on `SimpleGraph.FinGraph` selecting `2`-connected Wagner-planar cubic graphs. -/
def FinGraph.IsTwoConnectedPlanarCubic (I : SimpleGraph.FinGraph) : Prop :=
  I.2.IsTwoConnectedPlanarCubic

lemma FinGraph.isTwoConnectedPlanarCubic_def (I : SimpleGraph.FinGraph) :
    FinGraph.IsTwoConnectedPlanarCubic I = I.2.IsTwoConnectedPlanarCubic := rfl

@[simp, grind =]
lemma FinGraph.isTwoConnectedPlanarCubic_iff {I : SimpleGraph.FinGraph} :
    FinGraph.IsTwoConnectedPlanarCubic I ↔ I.2.IsTwoConnectedPlanarCubic := Iff.rfl

/-- Predicate on `SimpleGraph.FinGraph` selecting `1`-regular finite simple graphs. -/
def FinGraph.IsOneRegular (I : SimpleGraph.FinGraph) : Prop :=
  ∃ (_ : I.2.LocallyFinite), I.2.IsRegularOfDegree 1

lemma FinGraph.isOneRegular_def (I : SimpleGraph.FinGraph) :
    FinGraph.IsOneRegular I = (∃ (_ : I.2.LocallyFinite), I.2.IsRegularOfDegree 1) := rfl

@[simp, grind =]
theorem FinGraph.isOneRegular_iff (I : SimpleGraph.FinGraph) [inst : I.2.LocallyFinite] :
    FinGraph.IsOneRegular I ↔ I.2.IsRegularOfDegree 1 := by
  refine ⟨fun ⟨l, h⟩ ↦ ?_, fun h ↦ ⟨inst, h⟩⟩
  have hl : l = inst := funext fun _ ↦ Subsingleton.elim _ _
  exact hl ▸ h

/-- `encard` characterization of `SimpleGraph.FinGraph.IsOneRegular`. -/
theorem FinGraph.isOneRegular_iff_encard {I : SimpleGraph.FinGraph} :
    FinGraph.IsOneRegular I ↔ ∀ v : Fin I.1, (I.2.neighborSet v).encard = 1 := by
  let _ := Classical.decRel I.2.Adj
  rw [FinGraph.isOneRegular_iff]
  exact forall_congr' fun v ↦ by rw [← Nat.cast_inj (R := ℕ∞), ← encard_neighborSet, Nat.cast_one]

end Predicates

/-! ### Section 2: $K_4$ Witness, 1-Regular Vertex Cover Number, and Hypothesis Separation -/

section StandardAxiomFoundations

/-- The complete graph $K_4$ on `Fin 4` is `2`-vertex-connected, Wagner-planar, and `3`-regular. -/
theorem isTwoConnectedPlanarCubic_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsTwoConnectedPlanarCubic := by
  rw [isTwoConnectedPlanarCubic_iff]
  refine ⟨?_, isWagnerPlanar_of_card_le_four (completeGraph (Fin 4)) (by simp), ?_⟩
  · change (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2
    rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide
  · simpa using (IsRegularOfDegree.top : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree (4 - 1))

private lemma vertexCoverNum_eq_half_fin {n : ℕ} {G : SimpleGraph (Fin n)} [G.LocallyFinite]
    (hG : G.IsRegularOfDegree 1) : G.vertexCoverNum = ((n / 2 : ℕ) : ℕ∞) := by
  classical
  have hex : ∀ v : Fin n, ∃! w : Fin n, G.Adj v w := fun v ↦
    degree_eq_one_iff_existsUnique_adj.mp (hG v)
  let mate : Fin n → Fin n := fun v ↦ (hex v).exists.choose
  have hmate_adj : ∀ v : Fin n, G.Adj v (mate v) := fun v ↦ (hex v).exists.choose_spec
  have hmate_eq : ∀ {v w : Fin n}, G.Adj v w → w = mate v := fun hvw ↦
    (hex _).unique hvw (hmate_adj _)
  have hmate_ne : ∀ v : Fin n, mate v ≠ v := fun v ↦ (hmate_adj v).ne.symm
  have hmate_inv : ∀ v : Fin n, mate (mate v) = v := fun v ↦ (hmate_eq (hmate_adj v).symm).symm
  have hmate_inj : Function.Injective mate := Function.LeftInverse.injective hmate_inv
  let L : Finset (Fin n) := Finset.univ.filter fun v ↦ v < mate v
  let R : Finset (Fin n) := Finset.univ.filter fun v ↦ mate v < v
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun v hvL hvR ↦ by
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hvL hvR
    exact lt_asymm hvL hvR
  have hunion : L ∪ R = Finset.univ := by
    ext v
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hmate_ne v).symm
  have himg : L.image mate = R := by
    ext w; simp only [L, R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ by rwa [hmate_inv],
      fun hw ↦ ⟨mate w, by rwa [hmate_inv], hmate_inv w⟩⟩
  have hcardL : L.card = n / 2 := by
    have hsum : L.card + R.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hR : R.card = L.card := by rw [← himg, Finset.card_image_of_injective L hmate_inj]
    omega
  have hLcov : G.IsVertexCover (L : Set (Fin n)) := fun u v huv ↦ by
    rcases lt_or_gt_of_ne huv.ne with hlt | hgt
    · exact Or.inl (by simp [L, (hmate_eq huv) ▸ hlt])
    · exact Or.inr (by simp [L, (hmate_eq huv.symm) ▸ hgt])
  refine le_antisymm (hLcov.vertexCoverNum_le.trans (by simp [hcardL])) (le_iInf₂ fun s hs ↦ ?_)
  let C : Finset (Fin n) := s.toFinset
  let pick : Fin n → Fin n := fun v ↦ if v ∈ C then v else mate v
  have hmaps : Set.MapsTo pick (L : Set (Fin n)) (C : Set (Fin n)) := fun v _ ↦ by
    simp only [Finset.mem_coe, C, Set.mem_toFinset, pick]
    by_cases hvc : v ∈ s <;> simp [hvc, (hs (hmate_adj v)).resolve_left]
  have hinj : Set.InjOn pick (L : Set (Fin n)) := fun u hu v hv hp ↦ by
    simp only [Finset.mem_coe, L, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    dsimp only [pick] at hp
    by_cases huc : u ∈ C <;> by_cases hvc : v ∈ C <;> simp only [huc, hvc, ↓reduceIte] at hp
    · exact hp
    · exact (lt_asymm (by rwa [hp, hmate_inv] at hu) hv).elim
    · exact (lt_asymm (by rwa [← hp, hmate_inv] at hv) hu).elim
    · exact hmate_inj hp
  rw [← hcardL, ← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn pick hmaps hinj)

/-- Every finite `1`-regular simple graph `G` on `V` has vertex cover number
`(Fintype.card V / 2 : ℕ)`. -/
theorem IsRegularOfDegree.vertexCoverNum_eq_half_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsRegularOfDegree 1) :
    G.vertexCoverNum = ((Fintype.card V / 2 : ℕ) : ℕ∞) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro u v; simp [G'] }
  have hreg' : G'.IsRegularOfDegree 1 := fun i ↦ by
    rw [← card_neighborSet_eq_degree]
    let hbij : G'.neighborSet i ≃ G.neighborSet (e.symm i) :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨e v, by simpa [G'] using hv⟩
        left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j)
        right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v) }
    rw [Fintype.card_congr hbij, card_neighborSet_eq_degree, hG (e.symm i)]
  rw [vertexCoverNum_congr iso, vertexCoverNum_eq_half_fin hreg']

/-- Every `1`-regular encoded finite simple graph `I = ⟨n, G⟩` satisfies
`G.vertexCoverNum = (n / 2 : ℕ)`. -/
theorem FinGraph.IsOneRegular.vertexCoverNum_eq {I : SimpleGraph.FinGraph}
    (hI : FinGraph.IsOneRegular I) : I.2.vertexCoverNum = ((I.1 / 2 : ℕ) : ℕ∞) := by
  let _ := Classical.decRel I.2.Adj; rw [FinGraph.isOneRegular_iff] at hI
  simpa using hI.vertexCoverNum_eq_half_card

private lemma isMinor_of_forall_mem_range {U V Z : Type*} {H : SimpleGraph U}
    {G₁ : SimpleGraph V} {G : SimpleGraph Z} {f : V → Z} (hf : Function.Injective f)
    (hadj : ∀ ⦃x y : V⦄, G.Adj (f x) (f y) ↔ G₁.Adj x y) {B : U → Set Z}
    (hB : IsMinorModel H G B) (hrng : ∀ u : U, ∀ z ∈ B u, ∃ v : V, f v = z) : IsMinor H G₁ := by
  let B₁ : U → Set V := fun u ↦ f ⁻¹' B u
  refine ⟨B₁, fun u ↦ ?_, fun u ↦ ?_, fun _ _ hne ↦ (hB.disjoint hne).preimage f,
    fun {u₁ u₂} huv ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hB.nonempty u; obtain ⟨v, rfl⟩ := hrng u z hz; exact ⟨v, hz⟩
  · let toImg : B₁ u → B u := fun ⟨v, hv⟩ ↦ ⟨f v, hv⟩
    have hbij : Function.Bijective toImg :=
      ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
        fun ⟨z, hz⟩ ↦
          let ⟨v, hv⟩ := hrng u z hz; ⟨⟨v, by simpa [B₁, hv] using hz⟩, Subtype.ext hv⟩⟩
    let iso : G₁.induce (B₁ u) ≃g G.induce (B u) :=
      { toEquiv := Equiv.ofBijective toImg hbij
        map_rel_iff' := fun {a b} ↦ by simpa [toImg] using @hadj a.val b.val }
    exact iso.connected_iff.mpr (hB.connected u)
  · obtain ⟨z₁, hz₁, z₂, hz₂, hadjG⟩ := hB.exists_adj huv
    obtain ⟨x, rfl⟩ := hrng u₁ z₁ hz₁; obtain ⟨y, rfl⟩ := hrng u₂ z₂ hz₂
    exact ⟨x, hz₁, y, hz₂, (hadj (x := x) (y := y)).mp hadjG⟩

/-- A connected minor `H` of a disjoint graph sum `G₁ ⊕g G₂` is a minor of `G₁` or `G₂`. -/
theorem isMinor_of_sum_of_connected {U V W : Type*} {H : SimpleGraph U} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (hconn : H.Connected) (hmin : IsMinor H (G₁ ⊕g G₂)) :
    IsMinor H G₁ ∨ IsMinor H G₂ := by
  obtain ⟨B, hB⟩ := hmin
  let u₀ : U := hconn.nonempty.some
  have huniv : (H.induce (Set.univ : Set U)).Connected := by
    rw [connected_iff]
    refine ⟨fun ⟨x, _⟩ ⟨y, _⟩ ↦ ?_, ⟨⟨u₀, Set.mem_univ u₀⟩⟩⟩
    obtain ⟨p⟩ := hconn.preconnected x y; exact ⟨p.induce Set.univ fun _ _ ↦ Set.mem_univ _⟩
  let S : Set (V ⊕ W) := ⋃ u ∈ (Set.univ : Set U), B u
  have hS : ((G₁ ⊕g G₂).induce S).Connected := hB.connected_biUnion huniv
  obtain ⟨z₀, hz₀⟩ := hB.nonempty u₀
  have hreach : ∀ u : U, ∀ z ∈ B u, (G₁ ⊕g G₂).Reachable z₀ z := fun u z hz ↦
    (hS.preconnected ⟨z₀, Set.mem_biUnion (Set.mem_univ u₀) hz₀⟩
      ⟨z, Set.mem_biUnion (Set.mem_univ u) hz⟩).map (Embedding.induce S).toHom
  rcases z₀ with v₀ | w₀
  · refine Or.inl (isMinor_of_forall_mem_range Sum.inl_injective (fun _ _ ↦ sum_adj_inl) hB ?_)
    intro u z hz; rcases z with v | w
    · exact ⟨v, rfl⟩
    · exact (not_reachable_sum_inl_inr v₀ w (hreach u (.inr w) hz)).elim
  · refine Or.inr (isMinor_of_forall_mem_range Sum.inr_injective (fun _ _ ↦ sum_adj_inr) hB ?_)
    intro u z hz; rcases z with v | w
    · exact (not_reachable_sum_inl_inr v w₀ (hreach u (.inl v) hz).symm).elim
    · exact ⟨w, rfl⟩

/-- The complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3` is `2`-vertex-connected. -/
theorem isVertexConnected_two_completeBipartiteGraph_fin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; decide, fun s hs ↦ ?_⟩
  have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hs)
  have hexL : ∃ a₀ : Fin 3, Sum.inl a₀ ∉ s := by
    by_cases h0 : (Sum.inl 0 : Fin 3 ⊕ Fin 3) ∈ s
    · exact ⟨1, fun h1 ↦ by cases hsub h1 h0⟩
    · exact ⟨0, h0⟩
  have hexR : ∃ b₀ : Fin 3, Sum.inr b₀ ∉ s := by
    by_cases h0 : (Sum.inr 0 : Fin 3 ⊕ Fin 3) ∈ s
    · exact ⟨1, fun h1 ↦ by cases hsub h1 h0⟩
    · exact ⟨0, h0⟩
  obtain ⟨a₀, ha₀⟩ := hexL; obtain ⟨b₀, hb₀⟩ := hexR
  let x₀ : ↑(sᶜ : Set (Fin 3 ⊕ Fin 3)) := ⟨Sum.inl a₀, ha₀⟩
  let y₀ : ↑(sᶜ : Set (Fin 3 ⊕ Fin 3)) := ⟨Sum.inr b₀, hb₀⟩
  have hxy : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce sᶜ).Adj x₀ y₀ := by simp [x₀, y₀]
  have hreach₀ : ∀ z : ↑(sᶜ : Set (Fin 3 ⊕ Fin 3)),
      ((completeBipartiteGraph (Fin 3) (Fin 3)).induce sᶜ).Reachable x₀ z := by
    rintro ⟨a | b, hz⟩
    · exact hxy.reachable.trans (Adj.reachable (by simp [y₀]))
    · exact Adj.reachable (by simp [x₀])
  exact fun u v ↦ (hreach₀ u).symm.trans (hreach₀ v)

/-- The complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3` is cubic (`IsCubic`). -/
theorem isCubic_completeBipartiteGraph_fin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsCubic := by
  rw [isCubic_iff_encard]
  rintro (a | b)
  · have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inl a) =
        Sum.inr '' (Set.univ : Set (Fin 3)) := by ext (x | y) <;> simp
    rw [hset, Sum.inr_injective.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl
  · have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inr b) =
        Sum.inl '' (Set.univ : Set (Fin 3)) := by ext (x | y) <;> simp
    rw [hset, Sum.inl_injective.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl

/-- Disjoint sum characterization of `SimpleGraph.IsCubic`. -/
theorem isCubic_sum_iff {V W : Type*} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (G₁ ⊕g G₂).IsCubic ↔ G₁.IsCubic ∧ G₂.IsCubic := by
  simp only [isCubic_iff_encard]
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun w ↦ ?_⟩, fun ⟨h₁, h₂⟩ x ↦ ?_⟩
  · simpa [neighborSet_sum_inl, Sum.inl_injective.encard_image] using h (.inl v)
  · simpa [neighborSet_sum_inr, Sum.inr_injective.encard_image] using h (.inr w)
  · rcases x with v | w
    · simp [neighborSet_sum_inl, Sum.inl_injective.encard_image, h₁ v]
    · simp [neighborSet_sum_inr, Sum.inr_injective.encard_image, h₂ w]

/-- Disjoint sum characterization of Wagner planarity: `G₁ ⊕g G₂` is Wagner-planar if and only if
both `G₁` and `G₂` are Wagner-planar. -/
theorem isWagnerPlanar_sum_iff {V W : Type*} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (G₁ ⊕g G₂).IsWagnerPlanar ↔ G₁.IsWagnerPlanar ∧ G₂.IsWagnerPlanar := by
  have hinl : IsMinor G₁ (G₁ ⊕g G₂) :=
    IsMinor.of_injective_of_adj Sum.inl_injective fun _ _ h ↦ sum_adj_inl.mpr h
  have hinr : IsMinor G₂ (G₁ ⊕g G₂) :=
    IsMinor.of_injective_of_adj Sum.inr_injective fun _ _ h ↦ sum_adj_inr.mpr h
  refine ⟨fun h ↦ ⟨h.of_isMinor hinl, h.of_isMinor hinr⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hK5_conn : (completeGraph (Fin 5)).Connected := by
    have hvc : (⊤ : SimpleGraph (Fin 5)).IsVertexConnected 1 := by
      rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide
    exact hvc.connected (by decide)
  have hK33_conn : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected :=
    isVertexConnected_two_completeBipartiteGraph_fin3.connected (by decide)
  exact ⟨fun h5 ↦ (isMinor_of_sum_of_connected hK5_conn h5).elim h₁.1 h₂.1,
    fun h33 ↦ (isMinor_of_sum_of_connected hK33_conn h33).elim h₁.2 h₂.2⟩

/-- **Planarity Separation Witness ($K_{3,3}$)**: `completeBipartiteGraph (Fin 3) (Fin 3)` is
`2`-vertex-connected and cubic, yet not Wagner-planar. -/
theorem twoConnected_cubic_not_planar_completeBipartiteGraph_fin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsVertexConnected 2 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsCubic ∧
      ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsWagnerPlanar :=
  ⟨isVertexConnected_two_completeBipartiteGraph_fin3,
    isCubic_completeBipartiteGraph_fin3,
    fun h ↦ h.not_isMinor_completeBipartiteGraph_fin3 (IsMinor.refl _)⟩

/-- **2-Connectivity Separation Witness ($K_4 \oplus_g K_4$)**: the disjoint union of two copies
of $K_4$ is Wagner-planar and `3`-regular, yet not `2`-vertex-connected. -/
theorem planar_cubic_not_twoConnected_sum_completeGraph_fin4 :
    ((completeGraph (Fin 4)) ⊕g (completeGraph (Fin 4))).IsWagnerPlanar ∧
      ((completeGraph (Fin 4)) ⊕g (completeGraph (Fin 4))).IsRegularOfDegree 3 ∧
      ¬ ((completeGraph (Fin 4)) ⊕g (completeGraph (Fin 4))).IsVertexConnected 2 := by
  have hk4 := isTwoConnectedPlanarCubic_completeGraph_fin4
  refine ⟨(isWagnerPlanar_sum_iff _ _).mpr ⟨hk4.isWagnerPlanar, hk4.isWagnerPlanar⟩,
    isCubic_iff.mp ((isCubic_sum_iff _ _).mpr ⟨hk4.isCubic, hk4.isCubic⟩),
    fun h ↦ not_connected_sum (h.connected (by decide))⟩

end StandardAxiomFoundations

end SimpleGraph

namespace Computability

/-! ### Section 3: Restricted Languages, $\mathrm{NP}$ Membership, Witnesses, and `P` Base Case -/

/-- The Vertex Cover decision language restricted to `2`-connected Wagner-planar cubic graphs. -/
abbrev twoConnectedPlanarCubicVertexCoverLanguage :
    Set (RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic) :=
  restrictGraphLanguage SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic vertexCoverLanguage

/-- `twoConnectedPlanarCubicVertexCoverLanguage` belongs to `InNP` under
`encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic`. -/
theorem twoConnectedPlanarCubicVertexCoverLanguage_inNP :
    InNP (encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic)
      twoConnectedPlanarCubicVertexCoverLanguage :=
  vertexCoverLanguage_inNP.restrictGraphLanguage

/-- Concrete positive witness `(K_4, 3)` in
`RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic`. -/
def k4YesRestrictedWitness :
    RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic :=
  ⟨(⟨4, SimpleGraph.completeGraph (Fin 4)⟩, 3),
    SimpleGraph.isTwoConnectedPlanarCubic_completeGraph_fin4⟩

lemma k4YesRestrictedWitness_def :
    k4YesRestrictedWitness =
      ⟨(⟨4, SimpleGraph.completeGraph (Fin 4)⟩, 3),
        SimpleGraph.isTwoConnectedPlanarCubic_completeGraph_fin4⟩ := rfl

/-- Concrete negative witness `(K_4, 2)` in
`RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic`. -/
def k4NoRestrictedWitness :
    RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic :=
  ⟨(⟨4, SimpleGraph.completeGraph (Fin 4)⟩, 2),
    SimpleGraph.isTwoConnectedPlanarCubic_completeGraph_fin4⟩

lemma k4NoRestrictedWitness_def :
    k4NoRestrictedWitness =
      ⟨(⟨4, SimpleGraph.completeGraph (Fin 4)⟩, 2),
        SimpleGraph.isTwoConnectedPlanarCubic_completeGraph_fin4⟩ := rfl

/-- `k4YesRestrictedWitness` belongs to `twoConnectedPlanarCubicVertexCoverLanguage`. -/
theorem k4YesRestrictedWitness_mem :
    k4YesRestrictedWitness ∈ twoConnectedPlanarCubicVertexCoverLanguage := by
  rw [mem_restrictGraphLanguage_iff, mem_vertexCoverLanguage_iff_vertexCoverNum_le,
    k4YesRestrictedWitness_def]
  change (SimpleGraph.completeGraph (Fin 4)).vertexCoverNum ≤ 3
  rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  decide

/-- `k4NoRestrictedWitness` does not belong to `twoConnectedPlanarCubicVertexCoverLanguage`
because `vertexCoverNum (completeGraph (Fin 4)) = 3 > 2`. -/
theorem k4NoRestrictedWitness_not_mem :
    k4NoRestrictedWitness ∉ twoConnectedPlanarCubicVertexCoverLanguage := by
  rw [mem_restrictGraphLanguage_iff, mem_vertexCoverLanguage_iff_vertexCoverNum_le,
    k4NoRestrictedWitness_def]
  change ¬ (SimpleGraph.completeGraph (Fin 4)).vertexCoverNum ≤ 2
  rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  decide

/-- Non-vacuity: `twoConnectedPlanarCubicVertexCoverLanguage` contains both yes- and no-instances
inside the intended `2`-connected planar cubic domain. -/
theorem exists_mem_and_not_mem_twoConnectedPlanarCubicVertexCoverLanguage :
    ∃ x₁ x₂ : RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic,
      x₁ ∈ twoConnectedPlanarCubicVertexCoverLanguage ∧
        x₂ ∉ twoConnectedPlanarCubicVertexCoverLanguage :=
  ⟨k4YesRestrictedWitness, k4NoRestrictedWitness,
    k4YesRestrictedWitness_mem, k4NoRestrictedWitness_not_mem⟩

/-- The Vertex Cover decision language restricted to `1`-regular finite simple graphs. -/
abbrev oneRegularVertexCoverLanguage :
    Set (RestrictedGraphParam SimpleGraph.FinGraph.IsOneRegular) :=
  restrictGraphLanguage SimpleGraph.FinGraph.IsOneRegular vertexCoverLanguage

/-- **Degree Sharpness (`1`-Regular Base Case in $\mathrm{P}$)**: Vertex Cover restricted to
`1`-regular finite simple graphs belongs unconditionally to `InP` (decided by `n / 2 ≤ ℓ`). -/
theorem inP_oneRegularVertexCoverLanguage :
    InP (encodeRestrictedGraphParam SimpleGraph.FinGraph.IsOneRegular)
      oneRegularVertexCoverLanguage := by
  let enc := encodeRestrictedGraphParam SimpleGraph.FinGraph.IsOneRegular
  have hn := computableInPolyTime_numVertices_restrictedGraphParam SimpleGraph.FinGraph.IsOneRegular
  have hhalf : ComputableInPolyTime enc unaryUnit (fun x ↦ x.val.1.1 / 2) :=
    (hn.prodMk (computableInPolyTime_const enc unaryUnit 2)).comp computableInPolyTime_div_unary
  have htgt := computableInPolyTime_target_restrictedGraphParam SimpleGraph.FinGraph.IsOneRegular
  refine inP_iff.mpr ⟨fun x ↦ decide (x.val.1.1 / 2 ≤ x.val.2), fun x ↦ ?_,
    (hhalf.prodMk htgt).comp computableInPolyTime_le_unary⟩
  rw [mem_restrictGraphLanguage_iff, mem_vertexCoverLanguage_iff_vertexCoverNum_le,
    x.property.vertexCoverNum_eq, Nat.cast_le, decide_eq_true_eq]

/-! ### Section 4: Mohar's Reduction and Unconditional $\mathrm{NP}$-Completeness -/

/-- **Mohar's Planar Cubic Vertex Cover Reduction** (B. Mohar, *Face covers and the genus problem
for apex graphs*, J. Combin. Theory Ser. B 82(1) (2001), 102–117, Corollary 3.3, building on
Garey–Johnson–Stockmeyer 1976 and Garey–Johnson 1977): canonical `threeSATLanguage` reduces in
polynomial time (`PolyTimeManyOneReducible`) to `twoConnectedPlanarCubicVertexCoverLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_twoConnectedPlanarCubicVertexCover :
    PolyTimeManyOneReducible encodeThreeSAT
      (encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic)
      threeSATLanguage twoConnectedPlanarCubicVertexCoverLanguage := by
  let f : ThreeSATInstance →
      RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic := fun Φ ↦
    ⟨pvcGridInstance Φ, by
      let _ := Classical.decRel (pvcGridInstance Φ).1.2.Adj
      rw [SimpleGraph.FinGraph.isTwoConnectedPlanarCubic_iff,
        SimpleGraph.isTwoConnectedPlanarCubic_iff]
      exact ⟨isVertexConnected_two_pvcGridInstance Φ, isWagnerPlanar_pvcGridInstance Φ,
        isRegularOfDegree_three_pvcGridInstance Φ⟩⟩
  have hf_poly : ComputableInPolyTime encodeThreeSAT
      (encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic) f := by
    rcases computableInPolyTime_iff.mp computableInPolyTime_pvcGridInstance with ⟨M⟩
    exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun Φ ↦ M.outputsFun Φ }⟩
  exact polyTimeManyOneReducible_iff.mpr
    ⟨f, hf_poly, fun Φ ↦ (pvcGridInstance_mem_vertexCoverLanguage_iff Φ).symm⟩

/-- **Mohar (2001, Corollary 3.3)**: `twoConnectedPlanarCubicVertexCoverLanguage` is
$\mathrm{NP}$-hard. -/
theorem twoConnectedPlanarCubicVertexCoverLanguage_isNPHard :
    IsNPHard (encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic)
      twoConnectedPlanarCubicVertexCoverLanguage :=
  IsNPHard.of_threeSAT_reducible
    polyTimeManyOneReducible_threeSAT_twoConnectedPlanarCubicVertexCover

/-- **Mohar (2001, Corollary 3.3)**: `twoConnectedPlanarCubicVertexCoverLanguage` is
$\mathrm{NP}$-complete. -/
theorem twoConnectedPlanarCubicVertexCoverLanguage_isNPComplete :
    IsNPComplete (encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic)
      twoConnectedPlanarCubicVertexCoverLanguage :=
  IsNPComplete.of_threeSAT_reducible twoConnectedPlanarCubicVertexCoverLanguage_inNP
    polyTimeManyOneReducible_threeSAT_twoConnectedPlanarCubicVertexCover

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion**: `twoConnectedPlanarCubicVertexCoverLanguage`
belongs to `InP` iff `InP` and `InNP` coincide on all decision languages over
`RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic`. -/
theorem inP_twoConnectedPlanarCubicVertexCoverLanguage_iff_eq :
    InP (encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic)
      twoConnectedPlanarCubicVertexCoverLanguage ↔
      {S : Set (RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic) |
        InP (encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic) S} =
      {S : Set (RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic) |
        InNP (encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic) S} :=
  twoConnectedPlanarCubicVertexCoverLanguage_isNPComplete.inP_iff_eq

end Computability
