module

public import PaperLib.Combinatorics.GraphCurvature.OllivierRicci
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Single
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Lin–Lu–Yau Curvature and Jost–Münch Weighted Augmented Forman Duality

Lin–Lu–Yau Ricci curvature on locally finite simple graphs and the Jost–Münch (2021) duality
identifying it with the supremum of weighted augmented Forman curvatures over nonnegative cycle
weights through an edge (already attained on cycles of length at most `5`).

## Main declarations

- `SimpleGraph.rwDriftLaplacian`, `SimpleGraph.rwDriftLaplacian_def`, `SimpleGraph.linLuYauRicci`,
  `SimpleGraph.linLuYauRicci_def`, `SimpleGraph.ollivierRicci_le_linLuYauRicci`,
  `SimpleGraph.linLuYauRicci_top`, `SimpleGraph.linLuYauRicci_of_isAcyclic`.
- `SimpleGraph.EdgeCycle`, `SimpleGraph.EdgeCycle.cycleLength`, `SimpleGraph.EdgeCycle.toWalk`,
  `SimpleGraph.EdgeCycle.isCycle_toWalk`, `SimpleGraph.EdgeCycle.firstNeighbor`,
  `SimpleGraph.EdgeCycle.lastNeighbor`, `SimpleGraph.EdgeCycle.midDarts`,
  `SimpleGraph.dartSymmEquiv`.
- `SimpleGraph.cycleWeightAtU`, `SimpleGraph.cycleWeightAtV`, `SimpleGraph.midDartWeight`,
  `SimpleGraph.weightedAugmentedForman`, `SimpleGraph.weightedAugmentedForman_def`,
  `SimpleGraph.weightedAugmentedForman_zero`,
  `SimpleGraph.weightedAugmentedForman_le_linLuYauRicci`,
  `SimpleGraph.weightedAugmentedForman_of_isAcyclic`,
  `SimpleGraph.exists_weightedAugmentedForman_eq_linLuYauRicci`,
  `SimpleGraph.linLuYauRicci_eq_sSup_weightedAugmentedForman`,
  `SimpleGraph.linLuYauRicci_eq_sSup_weightedAugmentedForman_length_le_five`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 5. Lin–Lu–Yau Curvature and Jost–Münch Weighted Augmented Forman Duality -/

section LinLuYauAndForman

variable {V : Type*} (G : SimpleGraph V)

/-- The random-walk drift Laplacian `(P - I) f(v) = (deg v)⁻¹ ∑_{w ∈ N(v)} (f w - f v)`
(negative-definite Markov generator convention `P - I`, opposite in sign to `I - P`). -/
noncomputable def rwDriftLaplacian [G.LocallyFinite] (f : V → ℝ) (v : V) : ℝ :=
  (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, (f w - f v)

/-- Definitional equation for `SimpleGraph.rwDriftLaplacian`. -/
theorem rwDriftLaplacian_def [G.LocallyFinite] (f : V → ℝ) (v : V) :
    G.rwDriftLaplacian f v = (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, (f w - f v) := rfl

private lemma rwDriftLaplacian_eq_avg_sub [G.LocallyFinite] (f : V → ℝ) {v : V}
    (hv : 0 < G.degree v) :
    G.rwDriftLaplacian f v = (G.degree v : ℝ)⁻¹ * (∑ w ∈ G.neighborFinset v, f w) - f v := by
  rw [rwDriftLaplacian_def, Finset.sum_sub_distrib, Finset.sum_const,
    G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hv.ne'), one_mul]

/-- The **Lin–Lu–Yau curvature** of `(u, v)` in a locally finite simple graph:
`κ_LLY(u, v) = inf { Δf(v) - Δf(u) | f is 1-Lipschitz and f u - f v = 1 }`. -/
noncomputable def linLuYauRicci [G.LocallyFinite] (u v : V) : ℝ :=
  sInf { r : ℝ | ∃ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
    f u - f v = 1 ∧ r = G.rwDriftLaplacian f v - G.rwDriftLaplacian f u }

/-- Definitional equation for `SimpleGraph.linLuYauRicci`. -/
theorem linLuYauRicci_def [G.LocallyFinite] (u v : V) :
    G.linLuYauRicci u v =
      sInf { r : ℝ | ∃ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
        f u - f v = 1 ∧ r = G.rwDriftLaplacian f v - G.rwDriftLaplacian f u } := rfl

private lemma linLuYauSet_nonempty [G.LocallyFinite] {u v : V} (huv : G.Adj u v) :
    { r : ℝ | ∃ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
      f u - f v = 1 ∧ r = G.rwDriftLaplacian f v - G.rwDriftLaplacian f u }.Nonempty := by
  classical
  let f : V → ℝ := fun z ↦ if z = u then 1 else 0
  exact ⟨_, f, fun _ _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num, by simp [f, huv.ne.symm], rfl⟩

private lemma linLuYauSet_bddBelow [G.LocallyFinite] {u v : V} (huv : G.Adj u v) :
    BddBelow { r : ℝ | ∃ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
      f u - f v = 1 ∧ r = G.rwDriftLaplacian f v - G.rwDriftLaplacian f u } := by
  refine ⟨G.ollivierRicci u v, ?_⟩
  rintro r ⟨f, hlip, hf1, rfl⟩
  rw [G.ollivierRicci_of_adj huv, G.rwDriftLaplacian_eq_avg_sub f (G.degree_pos_of_adj huv.symm),
    G.rwDriftLaplacian_eq_avg_sub f (G.degree_pos_of_adj huv)]
  linarith [G.avg_sub_avg_le_wassersteinEDist_toReal huv hlip]

/-- On every edge `G.Adj u v`, Ollivier–Ricci curvature is bounded above by Lin–Lu–Yau
curvature. -/
theorem ollivierRicci_le_linLuYauRicci [G.LocallyFinite] {u v : V} (huv : G.Adj u v) :
    G.ollivierRicci u v ≤ G.linLuYauRicci u v :=
  le_csInf (G.linLuYauSet_nonempty huv) fun _ ⟨f, hlip, hf1, hr⟩ ↦ by
    rw [hr, G.ollivierRicci_of_adj huv,
      G.rwDriftLaplacian_eq_avg_sub f (G.degree_pos_of_adj huv.symm),
      G.rwDriftLaplacian_eq_avg_sub f (G.degree_pos_of_adj huv)]
    linarith [G.avg_sub_avg_le_wassersteinEDist_toReal huv hlip]

/-- **Exact Lin–Lu–Yau curvature on complete graphs.** On `⊤ : SimpleGraph V` with
`2 ≤ Fintype.card V`, every `u ≠ v` has `κ_LLY(u, v) = |V| / (|V| - 1)`. -/
theorem linLuYauRicci_top [Fintype V] [(⊤ : SimpleGraph V).LocallyFinite]
    {u v : V} (hcard : 2 ≤ Fintype.card V) (hne : u ≠ v) :
    (⊤ : SimpleGraph V).linLuYauRicci u v =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  classical
  have huv : (⊤ : SimpleGraph V).Adj u v := hne
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  have heq : ∀ f : V → ℝ, f u - f v = 1 →
      (⊤ : SimpleGraph V).rwDriftLaplacian f v - (⊤ : SimpleGraph V).rwDriftLaplacian f u =
        (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := fun f hf1 ↦ by
    rw [(⊤ : SimpleGraph V).rwDriftLaplacian_eq_avg_sub f
        ((⊤ : SimpleGraph V).degree_pos_of_adj huv.symm),
      (⊤ : SimpleGraph V).rwDriftLaplacian_eq_avg_sub f
        ((⊤ : SimpleGraph V).degree_pos_of_adj huv),
      SimpleGraph.top_degree_real (by omega) u, SimpleGraph.top_degree_real (by omega) v,
      SimpleGraph.top_neighborFinset_eq_erase u, SimpleGraph.top_neighborFinset_eq_erase v]
    have hsum : ∑ y ∈ Finset.univ.erase v, f y - ∑ x ∈ Finset.univ.erase u, f x = f u - f v := by
      linarith [Finset.add_sum_erase Finset.univ f (Finset.mem_univ u),
        Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)]
    have hmul : ((Fintype.card V : ℝ) - 1)⁻¹ * ∑ y ∈ Finset.univ.erase v, f y -
        ((Fintype.card V : ℝ) - 1)⁻¹ * ∑ x ∈ Finset.univ.erase u, f x =
        ((Fintype.card V : ℝ) - 1)⁻¹ * 1 := by rw [← mul_sub, hsum, hf1]
    have hrew : ((Fintype.card V : ℝ) - 1)⁻¹ * ∑ y ∈ Finset.univ.erase v, f y - f v -
        (((Fintype.card V : ℝ) - 1)⁻¹ * ∑ x ∈ Finset.univ.erase u, f x - f u) =
        ((Fintype.card V : ℝ) - 1)⁻¹ * 1 + 1 := by linarith
    rw [hrew]; field_simp [hn1.ne']; ring
  obtain ⟨_, f, hlip, hf1, rfl⟩ := (⊤ : SimpleGraph V).linLuYauSet_nonempty huv
  refine IsLeast.csInf_eq ⟨⟨f, hlip, hf1, (heq f hf1).symm⟩, ?_⟩
  rintro _ ⟨g, _, hg1, rfl⟩; rw [heq g hg1]

/-! #### Simple cycles through an edge and weighted augmented Forman curvature -/

/-- A simple cycle in `G` traversing the directed edge `u → v`, canonically represented by its
complementary simple path `p : G.Walk v u` of length at least `2`. -/
abbrev EdgeCycle (u v : V) : Type _ :=
  { p : G.Walk v u // p.IsPath ∧ 2 ≤ p.length }

/-- The combinatorial length (`≥ 3`) of an `EdgeCycle`. -/
def EdgeCycle.cycleLength {u v : V} (c : G.EdgeCycle u v) : ℕ := c.val.length + 1

/-- The closed walk `u → v ⇝ u` associated to an `EdgeCycle` across an edge `G.Adj u v`. -/
def EdgeCycle.toWalk {u v : V} (huv : G.Adj u v) (c : G.EdgeCycle u v) : G.Walk u u :=
  Walk.cons huv c.val

/-- Every `EdgeCycle` yields a genuine `SimpleGraph.Walk.IsCycle` in `G`. -/
theorem EdgeCycle.isCycle_toWalk {u v : V} (huv : G.Adj u v) (c : G.EdgeCycle u v) :
    (EdgeCycle.toWalk G huv c).IsCycle := by
  rw [EdgeCycle.toWalk, Walk.isCycle_def]
  refine ⟨?_, by simp, by simpa using c.property.1.support_nodup⟩
  rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
  refine ⟨fun hmem ↦ ?_, c.property.1.isTrail.edges_nodup⟩
  rw [Walk.edges_eq_map_darts, List.mem_map] at hmem
  obtain ⟨_, hd, hde⟩ := hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
  have hi' : i < c.val.length := by simpa [Walk.length_darts] using hi
  have hfst : c.val.darts[i].fst = c.val.getVert i := by
    rw [Walk.fst_darts_getElem hi, List.getElem_dropLast, Walk.support_getElem_eq_getVert]
  have hsnd : c.val.darts[i].snd = c.val.getVert (i + 1) := by
    rw [Walk.snd_darts_getElem hi, List.getElem_tail, Walk.support_getElem_eq_getVert]
  have hinj := c.property.1.getVert_injOn
  have hpair : (c.val.getVert i = u ∧ c.val.getVert (i + 1) = v) ∨
      (c.val.getVert i = v ∧ c.val.getVert (i + 1) = u) := by
    simpa [Dart.edge, hfst, hsnd, Sym2.eq_iff] using hde
  rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hi_eq : i = c.val.length :=
      hinj (by simp [Nat.le_of_lt hi']) (by simp) (by simpa using h1)
    omega
  · have hi0 : i = 0 := hinj (by simp [Nat.le_of_lt hi']) (by simp) (by simpa using h1)
    have hi1 : i + 1 = c.val.length := hinj (by simp [hi']) (by simp) (by simpa using h2)
    omega

/-- The neighbor of `v` immediately following `v` along `c`. -/
def EdgeCycle.firstNeighbor {u v : V} (c : G.EdgeCycle u v) : V := c.val.getVert 1

/-- The neighbor of `u` immediately preceding `u` along `c`. -/
def EdgeCycle.lastNeighbor {u v : V} (c : G.EdgeCycle u v) : V := c.val.getVert (c.val.length - 1)

/-- The oriented interior darts of `c` disjoint from the edges incident to `u` and `v`. -/
def EdgeCycle.midDarts {u v : V} (c : G.EdgeCycle u v) : List G.Dart := c.val.darts.tail.dropLast

private lemma EdgeCycle.adj_firstNeighbor {u v : V} (c : G.EdgeCycle u v) :
    G.Adj v (EdgeCycle.firstNeighbor G c) := by
  simpa [EdgeCycle.firstNeighbor] using c.val.adj_getVert_succ (by omega : 0 < c.val.length)

private lemma EdgeCycle.firstNeighbor_ne_u {u v : V} (c : G.EdgeCycle u v) :
    EdgeCycle.firstNeighbor G c ≠ u := fun h ↦ by
  have hlen := c.property.2
  have := c.property.1.getVert_injOn (show 1 ∈ {i | i ≤ c.val.length} by simp; omega)
    (show c.val.length ∈ {i | i ≤ c.val.length} by simp)
    (by simpa [EdgeCycle.firstNeighbor] using h)
  omega

private lemma EdgeCycle.adj_lastNeighbor {u v : V} (c : G.EdgeCycle u v) :
    G.Adj u (EdgeCycle.lastNeighbor G c) := by
  have h := c.val.adj_getVert_succ (by omega : c.val.length - 1 < c.val.length)
  rw [show c.val.length - 1 + 1 = c.val.length by omega, Walk.getVert_length] at h
  exact h.symm

private lemma EdgeCycle.lastNeighbor_ne_v {u v : V} (c : G.EdgeCycle u v) :
    EdgeCycle.lastNeighbor G c ≠ v := fun h ↦ by
  have hlen := c.property.2
  have := c.property.1.getVert_injOn (show c.val.length - 1 ∈ {i | i ≤ c.val.length} by simp)
    (show 0 ∈ {i | i ≤ c.val.length} by simp) (by simpa [EdgeCycle.lastNeighbor] using h)
  omega

private lemma EdgeCycle.length_midDarts {u v : V} (c : G.EdgeCycle u v) :
    (EdgeCycle.midDarts G c).length = EdgeCycle.cycleLength G c - 3 := by
  simp only [EdgeCycle.midDarts, EdgeCycle.cycleLength, List.length_dropLast, List.length_tail,
    Walk.length_darts]; omega

private lemma sum_map_darts_sub {a b : V} (p : G.Walk a b) (f : V → ℝ) :
    (p.darts.map fun d ↦ f d.snd - f d.fst).sum = f b - f a := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

private lemma EdgeCycle.telescope {u v : V} (c : G.EdgeCycle u v) (f : V → ℝ) :
    (f (EdgeCycle.firstNeighbor G c) - f v) +
      ((EdgeCycle.midDarts G c).map fun d ↦ f d.snd - f d.fst).sum +
      (f u - f (EdgeCycle.lastNeighbor G c)) = f u - f v := by
  have hlen : 2 ≤ c.val.darts.length := by simpa [Walk.length_darts] using c.property.2
  have hne : c.val.darts ≠ [] := fun h ↦ by rw [h] at hlen; simp at hlen
  have htail_ne : c.val.darts.tail ≠ [] := fun h ↦ by
    have : c.val.darts.tail.length = 0 := by simp [h]
    rw [List.length_tail] at this; omega
  have hdecomp : c.val.darts =
      c.val.darts.head hne :: (EdgeCycle.midDarts G c ++ [c.val.darts.tail.getLast htail_ne]) := by
    conv_lhs => rw [← List.cons_head_tail hne]
    exact congrArg _ (List.dropLast_append_getLast htail_ne).symm
  have hlast_eq :
      c.val.darts.tail.getLast htail_ne = c.val.darts[c.val.darts.length - 1]'(by omega) := by
    rw [List.getLast_eq_getElem, List.getElem_tail]; congr 1; simp only [List.length_tail]; omega
  have hhf : (c.val.darts.head hne).fst = v := by
    rw [List.head_eq_getElem_zero, Walk.fst_darts_getElem (by omega), List.getElem_dropLast]; simp
  have hhs : (c.val.darts.head hne).snd = EdgeCycle.firstNeighbor G c := by
    rw [List.head_eq_getElem_zero, Walk.snd_darts_getElem (by omega), List.getElem_tail,
      Walk.support_getElem_eq_getVert]; rfl
  have hlf : (c.val.darts.tail.getLast htail_ne).fst = EdgeCycle.lastNeighbor G c := by
    rw [hlast_eq, Walk.fst_darts_getElem (by omega), List.getElem_dropLast,
      Walk.support_getElem_eq_getVert]; simp [EdgeCycle.lastNeighbor, Walk.length_darts]
  have hls : (c.val.darts.tail.getLast htail_ne).snd = u := by
    rw [hlast_eq, Walk.snd_darts_getElem (by omega), List.getElem_tail,
      Walk.support_getElem_eq_getVert,
      show c.val.darts.length - 1 + 1 = c.val.length by rw [Walk.length_darts]; omega,
      Walk.getVert_length]
  have hsum := G.sum_map_darts_sub c.val f
  conv_lhs at hsum => rw [hdecomp]
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
    List.sum_nil, add_zero, hhf, hhs, hlf, hls] at hsum
  linarith

/-- The involutive dart-reversal equivalence `d ↦ d.symm`. -/
def dartSymmEquiv : G.Dart ≃ G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

/-- Evaluation of `dartSymmEquiv` is dart reversal. -/
@[simp]
theorem dartSymmEquiv_apply (d : G.Dart) : G.dartSymmEquiv d = d.symm := rfl

/-- `dartSymmEquiv` is self-inverse. -/
@[simp]
theorem dartSymmEquiv_symm : G.dartSymmEquiv.symm = G.dartSymmEquiv := rfl

/-- Total cycle weight incident to each neighbor of `u` along cycles through `u → v`. -/
noncomputable def cycleWeightAtU {u v : V} (w : G.EdgeCycle u v →₀ ℝ) : V →₀ ℝ :=
  w.sum fun c a ↦ Finsupp.single (EdgeCycle.lastNeighbor G c) a

/-- Zero cycle weights induce zero weights at `u`. -/
@[simp]
theorem cycleWeightAtU_zero {u v : V} : G.cycleWeightAtU (u := u) (v := v) 0 = 0 := by
  simp [cycleWeightAtU]

/-- Total cycle weight incident to each neighbor of `v` along cycles through `u → v`. -/
noncomputable def cycleWeightAtV {u v : V} (w : G.EdgeCycle u v →₀ ℝ) : V →₀ ℝ :=
  w.sum fun c a ↦ Finsupp.single (EdgeCycle.firstNeighbor G c) a

/-- Zero cycle weights induce zero weights at `v`. -/
@[simp]
theorem cycleWeightAtV_zero {u v : V} : G.cycleWeightAtV (u := u) (v := v) 0 = 0 := by
  simp [cycleWeightAtV]

/-- Total oriented cycle weight on each interior dart disjoint from `{u, v}`. -/
noncomputable def midDartWeight {u v : V} (w : G.EdgeCycle u v →₀ ℝ) : G.Dart →₀ ℝ :=
  w.sum fun c a ↦ ((EdgeCycle.midDarts G c).map fun d ↦ Finsupp.single d a).sum

/-- Zero cycle weights induce zero interior dart weights. -/
@[simp]
theorem midDartWeight_zero {u v : V} : G.midDartWeight (u := u) (v := v) 0 = 0 := by
  simp [midDartWeight]

/-- **Weighted augmented Forman curvature** (Jost–Münch 2021) of an edge `(u, v)` with finitely
supported cycle weights `w : G.EdgeCycle u v →₀ ℝ` (with vertex weights `(deg x)⁻¹` and unit edge
weights):
`F_w(u, v) = (deg u)⁻¹ + (deg v)⁻¹ + ∑_c w(c) - ∑_{x ∈ N'(u)} |a_u(x) - (deg u)⁻¹|
             - ∑_{y ∈ N'(v)} |a_v(y) - (deg v)⁻¹| - (1/2) ∑_d |Γ(d) - Γ(d.symm)|`. -/
noncomputable def weightedAugmentedForman [G.LocallyFinite]
    (u v : V) (w : G.EdgeCycle u v →₀ ℝ) : ℝ :=
  ((G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹ + w.sum fun _ a ↦ a)
    - ∑ x ∈ G.neighborFinset u,
        Set.indicator ({v}ᶜ : Set V) (fun x ↦ |G.cycleWeightAtU w x - (G.degree u : ℝ)⁻¹|) x
    - ∑ y ∈ G.neighborFinset v,
        Set.indicator ({u}ᶜ : Set V) (fun y ↦ |G.cycleWeightAtV w y - (G.degree v : ℝ)⁻¹|) y
    - (2 : ℝ)⁻¹ * (G.midDartWeight w -
        (G.midDartWeight w).equivMapDomain G.dartSymmEquiv).sum fun _ r ↦ |r|

/-- Definitional equation for `SimpleGraph.weightedAugmentedForman`. -/
theorem weightedAugmentedForman_def [G.LocallyFinite] (u v : V) (w : G.EdgeCycle u v →₀ ℝ) :
    G.weightedAugmentedForman u v w =
      ((G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹ + w.sum fun _ a ↦ a)
        - ∑ x ∈ G.neighborFinset u,
            Set.indicator ({v}ᶜ : Set V) (fun x ↦ |G.cycleWeightAtU w x - (G.degree u : ℝ)⁻¹|) x
        - ∑ y ∈ G.neighborFinset v,
            Set.indicator ({u}ᶜ : Set V) (fun y ↦ |G.cycleWeightAtV w y - (G.degree v : ℝ)⁻¹|) y
        - (2 : ℝ)⁻¹ * (G.midDartWeight w -
            (G.midDartWeight w).equivMapDomain G.dartSymmEquiv).sum fun _ r ↦ |r| := rfl

private lemma sum_indicator_compl_singleton [DecidableEq V] (s : Finset V) (a : V) (g : V → ℝ) :
    ∑ x ∈ s, Set.indicator ({a}ᶜ : Set V) g x = ∑ x ∈ s.erase a, g x := by
  by_cases ha : a ∈ s
  · rw [← Finset.add_sum_erase _ _ ha]
    simp only [Set.indicator_of_notMem (by simp : a ∉ ({a}ᶜ : Set V)), zero_add]
    exact Finset.sum_congr rfl fun _ hx ↦
      Set.indicator_of_mem (by simpa using Finset.ne_of_mem_erase hx) _
  · rw [Finset.erase_eq_of_notMem ha]
    exact Finset.sum_congr rfl fun x hx ↦
      Set.indicator_of_mem (by simp [show x ≠ a from fun h ↦ ha (h ▸ hx)]) _

/-- With zero cycle weights, `weightedAugmentedForman` reduces to normalized 1D Forman curvature
`2 / deg u + 2 / deg v - 2`. -/
theorem weightedAugmentedForman_zero [G.LocallyFinite] {u v : V} (huv : G.Adj u v) :
    G.weightedAugmentedForman u v 0 = 2 * (G.degree u : ℝ)⁻¹ + 2 * (G.degree v : ℝ)⁻¹ - 2 := by
  classical
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  have huR : (0 : ℝ) < G.degree u := Nat.cast_pos.2 hu
  have hvR : (0 : ℝ) < G.degree v := Nat.cast_pos.2 hv
  rw [weightedAugmentedForman_def, sum_indicator_compl_singleton, sum_indicator_compl_singleton]
  simp only [cycleWeightAtU, cycleWeightAtV, midDartWeight, Finsupp.sum_zero_index,
    FunLike.coe_zero, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg (inv_nonneg.2 huR.le),
    abs_of_nonneg (inv_nonneg.2 hvR.le), Finsupp.equivMapDomain_zero, sub_self, mul_zero,
    sub_zero, add_zero, Finset.sum_const,
    Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2 huv),
    Finset.card_erase_of_mem ((G.mem_neighborFinset v u).2 huv.symm),
    G.card_neighborFinset_eq_degree, nsmul_eq_mul, Nat.cast_sub hu, Nat.cast_sub hv, Nat.cast_one]
  field_simp [huR.ne', hvR.ne']; ring

private lemma sum_finsupp_single_mul {ι : Type*} (s : Finset V) (w : ι →₀ ℝ)
    (endpt : ι → V) (hmem : ∀ c, endpt c ∈ s) (g : V → ℝ) :
    ∑ x ∈ s, (w.sum fun c a ↦ Finsupp.single (endpt c) a) x * g x =
      w.sum fun c a ↦ a * g (endpt c) := by
  classical
  simp only [Finsupp.sum, sum_apply, Finsupp.single_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single (endpt c)]
  · simp
  · intro _ _ hx; simp [hx]
  · intro h; exact absurd (hmem c) h

private lemma neg_sum_abs_le_sum_mul (s : Finset V) (a b : V → ℝ) (hb : ∀ x ∈ s, |b x| ≤ 1) :
    -∑ x ∈ s, |a x| ≤ ∑ x ∈ s, a x * b x := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have h1 := neg_abs_le (a x * b x); rw [abs_mul] at h1
  nlinarith [hb x hx, abs_nonneg (a x)]

/-- **Jost–Münch weak duality.** For every edge `G.Adj u v` and every cycle weight
`w : G.EdgeCycle u v →₀ ℝ`, `weightedAugmentedForman G u v w ≤ linLuYauRicci G u v`. -/
theorem weightedAugmentedForman_le_linLuYauRicci [G.LocallyFinite] {u v : V} (huv : G.Adj u v)
    (w : G.EdgeCycle u v →₀ ℝ) :
    G.weightedAugmentedForman u v w ≤ G.linLuYauRicci u v := by
  classical
  refine le_csInf (G.linLuYauSet_nonempty huv) ?_
  rintro _ ⟨f, hlip, hf1, rfl⟩
  have hlap : G.rwDriftLaplacian f v - G.rwDriftLaplacian f u =
      ((G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹)
        + ∑ y ∈ (G.neighborFinset v).erase u, (G.degree v : ℝ)⁻¹ * (f y - f v)
        - ∑ x ∈ (G.neighborFinset u).erase v, (G.degree u : ℝ)⁻¹ * (f x - f u) := by
    rw [rwDriftLaplacian_def, rwDriftLaplacian_def,
      ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset v u).2 huv.symm),
      ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset u v).2 huv),
      hf1, show f v - f u = -1 by linarith, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]; ring
  have htel : w.sum (fun _ a ↦ a) =
      (∑ y ∈ (G.neighborFinset v).erase u, G.cycleWeightAtV w y * (f y - f v))
        - (∑ x ∈ (G.neighborFinset u).erase v, G.cycleWeightAtU w x * (f x - f u))
        + (G.midDartWeight w).sum fun d a ↦ a * (f d.snd - f d.fst) := by
    have hV := sum_finsupp_single_mul ((G.neighborFinset v).erase u) w (EdgeCycle.firstNeighbor G)
      (fun c ↦ Finset.mem_erase.2 ⟨EdgeCycle.firstNeighbor_ne_u G c,
        (G.mem_neighborFinset v _).2 (EdgeCycle.adj_firstNeighbor G c)⟩) (fun y ↦ f y - f v)
    have hU := sum_finsupp_single_mul ((G.neighborFinset u).erase v) w (EdgeCycle.lastNeighbor G)
      (fun c ↦ Finset.mem_erase.2 ⟨EdgeCycle.lastNeighbor_ne_v G c,
        (G.mem_neighborFinset u _).2 (EdgeCycle.adj_lastNeighbor G c)⟩) (fun x ↦ f x - f u)
    have hM : ((G.midDartWeight w).sum fun d a ↦ a * (f d.snd - f d.fst)) =
        w.sum fun c a ↦ a * ((EdgeCycle.midDarts G c).map fun d ↦ f d.snd - f d.fst).sum := by
      have hlin : ∀ μ : G.Dart →₀ ℝ, (μ.sum fun d a ↦ a * (f d.snd - f d.fst)) =
          Finsupp.linearCombination ℝ (fun d : G.Dart ↦ f d.snd - f d.fst) μ := fun _ ↦ by
        simp [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
      rw [hlin, midDartWeight, Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_list_sum, List.map_map, ← List.sum_map_mul_left]
      congr 1; ext d; simp [Function.comp_def, smul_eq_mul]
    rw [cycleWeightAtV, cycleWeightAtU, hV, hU, hM, Finsupp.sum, Finsupp.sum, Finsupp.sum,
      Finsupp.sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc := EdgeCycle.telescope G c f; rw [hf1] at hc
    calc w c = w c * ((f (EdgeCycle.firstNeighbor G c) - f v) +
          ((EdgeCycle.midDarts G c).map fun d ↦ f d.snd - f d.fst).sum +
          (f u - f (EdgeCycle.lastNeighbor G c))) := by rw [hc, mul_one]
      _ = _ := by ring
  have hmid_bound : ((G.midDartWeight w).sum fun d a ↦ a * (f d.snd - f d.fst)) ≤
      (2 : ℝ)⁻¹ * (G.midDartWeight w -
        (G.midDartWeight w).equivMapDomain G.dartSymmEquiv).sum fun _ r ↦ |r| := by
    let μ := G.midDartWeight w; let ν := μ.equivMapDomain G.dartSymmEquiv
    have hsym : (ν.sum fun d a ↦ a * (f d.snd - f d.fst)) =
        -(μ.sum fun d a ↦ a * (f d.snd - f d.fst)) := by
      change ((μ.equivMapDomain G.dartSymmEquiv).sum fun d a ↦ a * (f d.snd - f d.fst)) = _
      rw [Finsupp.sum_equivMapDomain]
      simp only [dartSymmEquiv, Equiv.coe_fn_mk, Finsupp.sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ by
        rw [show d.symm.fst = d.snd from rfl, show d.symm.snd = d.fst from rfl]; ring
    have hdiff := Finsupp.sum_sub_index (f := μ) (g := ν)
      (h := fun d a ↦ a * (f d.snd - f d.fst)) (fun _ _ _ ↦ sub_mul _ _ _)
    have habs : ((μ - ν).sum fun d a ↦ a * (f d.snd - f d.fst)) ≤ (μ - ν).sum fun _ r ↦ |r| :=
      Finset.sum_le_sum fun d _ ↦ (le_abs_self _).trans <| by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hlip d.snd d.fst d.adj.symm)
          (abs_nonneg _)).trans_eq (mul_one _)
    linarith
  have hU_bound := neg_sum_abs_le_sum_mul ((G.neighborFinset u).erase v)
    (fun x ↦ G.cycleWeightAtU w x - (G.degree u : ℝ)⁻¹) (fun x ↦ f x - f u)
    fun x hx ↦ hlip x u ((G.mem_neighborFinset u x).1 (Finset.mem_of_mem_erase hx)).symm
  have hV_bound := neg_sum_abs_le_sum_mul ((G.neighborFinset v).erase u)
    (fun y ↦ (G.degree v : ℝ)⁻¹ - G.cycleWeightAtV w y) (fun y ↦ f y - f v)
    fun y hy ↦ hlip y v ((G.mem_neighborFinset v y).1 (Finset.mem_of_mem_erase hy)).symm
  simp only [abs_sub_comm (G.degree v : ℝ)⁻¹] at hV_bound
  simp only [sub_mul, Finset.sum_sub_distrib] at hU_bound hV_bound
  rw [weightedAugmentedForman_def, sum_indicator_compl_singleton, sum_indicator_compl_singleton,
    hlap]
  linarith

/-- On an acyclic graph, `linLuYauRicci` equals `2 / deg u + 2 / deg v - 2`. -/
theorem linLuYauRicci_of_isAcyclic [G.LocallyFinite] (hacyc : G.IsAcyclic) {u v : V}
    (huv : G.Adj u v) :
    G.linLuYauRicci u v = 2 * (G.degree u : ℝ)⁻¹ + 2 * (G.degree v : ℝ)⁻¹ - 2 := by
  have hge : 2 * (G.degree u : ℝ)⁻¹ + 2 * (G.degree v : ℝ)⁻¹ - 2 ≤ G.linLuYauRicci u v := by
    rw [← G.weightedAugmentedForman_zero huv]
    exact G.weightedAugmentedForman_le_linLuYauRicci huv 0
  obtain ⟨f, hlip, hf1, hval⟩ := exists_bridge_potential_of_isAcyclic hacyc huv
  refine le_antisymm (csInf_le (G.linLuYauSet_bddBelow huv) ⟨f, hlip, hf1, ?_⟩) hge
  rw [G.rwDriftLaplacian_eq_avg_sub f (G.degree_pos_of_adj huv.symm),
    G.rwDriftLaplacian_eq_avg_sub f (G.degree_pos_of_adj huv)]; linarith

/-- On an acyclic graph, every cycle weight `w` gives exact equality with `linLuYauRicci`. -/
theorem weightedAugmentedForman_of_isAcyclic [G.LocallyFinite] (hacyc : G.IsAcyclic) {u v : V}
    (huv : G.Adj u v) (w : G.EdgeCycle u v →₀ ℝ) :
    G.weightedAugmentedForman u v w = G.linLuYauRicci u v := by
  have hw0 : w = 0 := by ext c; exact False.elim (hacyc _ (EdgeCycle.isCycle_toWalk G huv c))
  rw [hw0, G.weightedAugmentedForman_zero huv, G.linLuYauRicci_of_isAcyclic hacyc huv]

/-! #### Strong Jost–Münch duality (attainment on cycles of length ≤ 5) -/

private def mkTriangle {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    G.EdgeCycle u v :=
  ⟨Walk.cons hvw (Walk.cons hwu Walk.nil), by
    rw [Walk.isPath_def]; simp [hvw.ne, huv.ne.symm, hwu.ne], by simp⟩

private def mkQuad {u v y x : V} (huv : G.Adj u v) (hvy : G.Adj v y) (hyx : G.Adj y x)
    (hxu : G.Adj x u) (hyu : y ≠ u) (hxv : x ≠ v) : G.EdgeCycle u v :=
  ⟨Walk.cons hvy (Walk.cons hyx (Walk.cons hxu Walk.nil)), by
    rw [Walk.isPath_def]; simp [hvy.ne, hxv.symm, huv.ne.symm, hyx.ne, hyu, hxu.ne], by simp⟩

private def mkPentagon {u v y z x : V} (huv : G.Adj u v) (hvy : G.Adj v y) (hyz : G.Adj y z)
    (hzx : G.Adj z x) (hxu : G.Adj x u) (hyu : y ≠ u) (hxv : x ≠ v) (hyx : y ≠ x)
    (hzu : z ≠ u) (hzv : z ≠ v) : G.EdgeCycle u v :=
  ⟨Walk.cons hvy (Walk.cons hyz (Walk.cons hzx (Walk.cons hxu Walk.nil))), by
    rw [Walk.isPath_def]
    simp [hvy.ne, hzv.symm, hxv.symm, huv.ne.symm, hyz.ne, hyx, hyu, hzx.ne, hzu, hxu.ne],
    by simp⟩

private noncomputable def lazyBallWt [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj]
    (u a : V) : ℝ :=
  if a = u then (2 : ℝ) / 3 else if G.Adj u a then (3 * (G.degree u : ℝ))⁻¹ else 0

private lemma lazyBallWt_nonneg [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj] (u a : V) :
    0 ≤ G.lazyBallWt u a := by unfold lazyBallWt; split_ifs <;> positivity

private lemma lazyBallWt_sum [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj]
    {u : V} {S : Finset V} (huS : u ∈ S) (hNuS : ∀ x ∈ G.neighborFinset u, x ∈ S) (g : V → ℝ) :
    ∑ a : S, G.lazyBallWt u a.val * g a.val =
      (2 : ℝ) / 3 * g u + (3 * (G.degree u : ℝ))⁻¹ * ∑ x ∈ G.neighborFinset u, g x := by
  let uSub : S := ⟨u, huS⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uSub)]
  have h1 : G.lazyBallWt u uSub.val * g uSub.val = (2 : ℝ) / 3 * g u := by simp [lazyBallWt, uSub]
  have hsub : ((Finset.univ.erase uSub).filter (fun a : S ↦ G.Adj u a.val)).image Subtype.val =
      G.neighborFinset u := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, G.mem_neighborFinset]
    exact ⟨fun ⟨_, ⟨_, hadj⟩, hax⟩ ↦ hax ▸ hadj, fun hadj ↦
      ⟨⟨x, hNuS x ((G.mem_neighborFinset u x).2 hadj)⟩,
        ⟨fun h ↦ hadj.ne (congrArg Subtype.val h).symm, hadj⟩, rfl⟩⟩
  have h2 : (∑ a ∈ Finset.univ.erase uSub, G.lazyBallWt u a.val * g a.val) =
      (3 * (G.degree u : ℝ))⁻¹ * ∑ x ∈ G.neighborFinset u, g x := by
    rw [← Finset.sum_filter_of_ne (p := fun a : S ↦ G.Adj u a.val) (fun a ha hne ↦ by
      by_contra hna
      exact hne (by simp [lazyBallWt, show a.val ≠ u from fun h ↦ Finset.ne_of_mem_erase ha
        (Subtype.ext h), hna])),
      Finset.mul_sum, ← hsub, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hm := Finset.mem_filter.1 ha
    simp [lazyBallWt, show a.val ≠ u from fun h ↦ Finset.ne_of_mem_erase hm.1 (Subtype.ext h), hm.2]
  rw [h1, h2]

private lemma lazyBallWt_sum_one [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj]
    {u : V} (hu : 0 < G.degree u) {S : Finset V} (huS : u ∈ S)
    (hNuS : ∀ x ∈ G.neighborFinset u, x ∈ S) : ∑ a : S, G.lazyBallWt u a.val = 1 := by
  have h := G.lazyBallWt_sum huS hNuS (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul] at h
  have huR : (0 : ℝ) < G.degree u := Nat.cast_pos.2 hu
  rw [h]; field_simp [huR.ne']; ring

private lemma exists_lazy_plan_bound_linLuYau [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    let S : Finset V := insert u (insert v (G.neighborFinset u ∪ G.neighborFinset v))
    ∃ M : S × S → ℝ, (∀ ab, 0 ≤ M ab) ∧
      (∀ a, ∑ b, M (a, b) = 3 * G.lazyBallWt u a.val) ∧
      (∀ b, ∑ a, M (a, b) = 3 * G.lazyBallWt v b.val) ∧ (∑ ab, M ab = 3) ∧
      G.linLuYauRicci u v ≤ 3 - ∑ ab : S × S, (G.dist ab.1.val ab.2.val : ℝ) * M ab := by
  intro S
  have hu := G.degree_pos_of_adj huv; have hv := G.degree_pos_of_adj huv.symm
  have huS : u ∈ S := Finset.mem_insert_self u _
  have hvS : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
  have hNuS : ∀ x ∈ G.neighborFinset u, x ∈ S := fun x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have hNvS : ∀ y ∈ G.neighborFinset v, y ∈ S := fun y hy ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy))
  let uSub : S := ⟨u, huS⟩; let vSub : S := ⟨v, hvS⟩
  have hp_sum := G.lazyBallWt_sum_one hu huS hNuS
  have hq_sum := G.lazyBallWt_sum_one hv hvS hNvS
  let p : PMF S := PMF.ofFintype (fun a ↦ ENNReal.ofReal (G.lazyBallWt u a.val)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ G.lazyBallWt_nonneg u a.val), hp_sum,
      ENNReal.ofReal_one])
  let q : PMF S := PMF.ofFintype (fun b ↦ ENNReal.ofReal (G.lazyBallWt v b.val)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ G.lazyBallWt_nonneg v b.val), hq_sum,
      ENNReal.ofReal_one])
  have hp_toR : ∀ a, (p a).toReal = G.lazyBallWt u a.val := fun a ↦
    ENNReal.toReal_ofReal (G.lazyBallWt_nonneg u a.val)
  have hq_toR : ∀ b, (q b).toReal = G.lazyBallWt v b.val := fun b ↦
    ENNReal.toReal_ofReal (G.lazyBallWt_nonneg v b.val)
  let c : S × S → ℝ := fun pair ↦ (G.dist pair.1.val pair.2.val : ℝ)
  obtain ⟨A, φ, ψ, _, hfeas, heq⟩ := TauCeti.exists_cost_eq_finiteDualValue c p q
  have hAuv_ne : A uSub vSub ≠ 0 := by
    intro h0
    have hrow := A.sum_toRealFun_row uSub
    rw [hp_toR, ← Finset.add_sum_erase _ _ (Finset.mem_univ vSub)] at hrow
    have hbound : ∑ b ∈ Finset.univ.erase vSub, A.toRealFun (uSub, b) ≤
        ∑ b ∈ Finset.univ.erase vSub, G.lazyBallWt v b.val := Finset.sum_le_sum fun b _ ↦ by
      rw [← hq_toR b]
      exact TauCeti.le_toReal_snd_of_mem_realPlans A.toRealFun_mem_realPlans (uSub, b)
    have hq_er : ∑ b ∈ Finset.univ.erase vSub, G.lazyBallWt v b.val = (1 : ℝ) / 3 := by
      have := Finset.add_sum_erase Finset.univ
        (fun b : S ↦ G.lazyBallWt v b.val) (Finset.mem_univ vSub)
      have : G.lazyBallWt v vSub.val = (2 : ℝ) / 3 := by simp [lazyBallWt, vSub]
      linarith
    have hpu : G.lazyBallWt u uSub.val = (2 : ℝ) / 3 := by simp [lazyBallWt, uSub]
    have h0r : A.toRealFun (uSub, vSub) = 0 := by simp [TauCeti.TransportMatrix.toRealFun_apply, h0]
    linarith
  have hS_ne : S.Nonempty := ⟨u, huS⟩
  let f : V → ℝ := G.graphInfPotential hS_ne u ψ
  have hlip := G.lipschitz_graphInfPotential hS_ne u ψ
  have hreachS : ∀ a : S, G.Reachable u a.val := fun a ↦ by
    rcases Finset.mem_insert.1 a.property with h1 | h1
    · rw [h1]
    · rcases Finset.mem_insert.1 h1 with h2 | h2
      · rw [h2]; exact huv.reachable
      · rcases Finset.mem_union.1 h2 with h3 | h3
        · exact ((G.mem_neighborFinset u a.val).1 h3).reachable
        · exact huv.reachable.trans ((G.mem_neighborFinset v a.val).1 h3).reachable
  have hφf : ∀ a : S, φ a ≤ f a.val := fun a ↦ by
    dsimp only [f]; rw [G.graphInfPotential_of_reachable hS_ne u ψ (hreachS a)]
    exact Finset.le_inf' _ _ fun b _ ↦ by linarith [hfeas a b]
  have hψf : ∀ b : S, ψ b ≤ -f b.val := fun b ↦ by
    dsimp only [f]; rw [G.graphInfPotential_of_reachable hS_ne u ψ (hreachS b)]
    have hle := Finset.inf'_le (fun z : S ↦ (G.dist b.val z.val : ℝ) - ψ z) (Finset.mem_univ b)
    simp only [SimpleGraph.dist_self, Nat.cast_zero, zero_sub] at hle; linarith
  have hfeas_f : ∀ a b : S, f a.val + (-f b.val) ≤ c (a, b) := fun a b ↦ by
    obtain ⟨w, hw⟩ := ((hreachS a).symm.trans (hreachS b)).exists_walk_length_eq_dist
    have hsub := G.abs_sub_le_walk_length_of_adj_bound hlip w
    rw [hw] at hsub; linarith [(abs_le.1 hsub).2]
  have hf_opt : A.cost c = TauCeti.finiteDualValue p q (fun a ↦ f a.val) (fun b ↦ -f b.val) :=
    le_antisymm (heq ▸ TauCeti.finiteDualValue_mono hφf hψf) (A.finiteDualValue_le_cost hfeas_f)
  have hf1 : f u - f v = 1 := by
    have hcs := (A.cost_eq_finiteDualValue_iff hfeas_f).1 hf_opt uSub vSub hAuv_ne
    have hduv : c (uSub, vSub) = 1 := by
      simp [c, uSub, vSub, SimpleGraph.dist_eq_one_iff_adj.2 huv]
    linarith
  refine ⟨fun ab ↦ 3 * A.toRealFun ab,
    fun ab ↦ mul_nonneg (by norm_num) (A.toRealFun_nonneg ab),
    fun a ↦ by simp only [← Finset.mul_sum, A.sum_toRealFun_row a, hp_toR],
    fun b ↦ by simp only [← Finset.mul_sum, A.sum_toRealFun_col b, hq_toR],
    by simp only [← Finset.mul_sum, A.sum_toRealFun, mul_one], ?_⟩
  rw [show ∑ ab : S × S, (G.dist ab.1.val ab.2.val : ℝ) * (3 * A.toRealFun ab) = 3 * A.cost c by
    rw [A.cost_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c]; ring]
  refine csInf_le (G.linLuYauSet_bddBelow huv) ⟨f, hlip, hf1, ?_⟩
  rw [hf_opt, TauCeti.finiteDualValue_def]
  simp only [hp_toR, hq_toR, mul_neg, Finset.sum_neg_distrib, G.lazyBallWt_sum huS hNuS f,
    G.lazyBallWt_sum hvS hNvS f, G.rwDriftLaplacian_eq_avg_sub f hv,
    G.rwDriftLaplacian_eq_avg_sub f hu, mul_inv]
  linarith

private noncomputable def pairBaseCoeff [DecidableEq V] [DecidableRel G.Adj] (u v a b : V) : ℝ :=
  (if a = v then 1 else 0) + (if b = u then 1 else 0)
    - (if G.Adj u a ∧ a ≠ v then 1 else 0) - (if G.Adj v b ∧ b ≠ u then 1 else 0)

private def PairCycleDecomp [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj]
    (u v a b : V) (m : ℝ) : Prop :=
  ∃ (w1 : G.EdgeCycle u v →₀ ℝ) (αu βu αv βv : V → ℝ),
    (∀ cy, 0 ≤ w1 cy) ∧ (∀ cy ∈ w1.support, EdgeCycle.cycleLength G cy ≤ 5) ∧
    (∀ x, 0 ≤ αu x ∧ αu x ≤ if x = a then m else 0) ∧ (∀ x, 0 ≤ βu x) ∧
    (∀ y, 0 ≤ αv y ∧ αv y ≤ if y = b then m else 0) ∧ (∀ y, 0 ≤ βv y) ∧
    (∀ x, G.cycleWeightAtU w1 x = αu x + βu x) ∧ (∀ y, G.cycleWeightAtV w1 y = αv y + βv y) ∧
    ((1 - (G.dist a b : ℝ)) - G.pairBaseCoeff u v a b) * m ≤
      (w1.sum fun cy r ↦ (4 - (EdgeCycle.cycleLength G cy : ℝ)) * r)
        + ∑ x ∈ (G.neighborFinset u).erase v, (αu x - βu x)
        + ∑ y ∈ (G.neighborFinset v).erase u, (αv y - βv y)

private lemma pairwise_cycle_decomposition [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) {a b : V} (ha : a = u ∨ G.Adj u a) (hb : b = v ∨ G.Adj v b)
    {m : ℝ} (hm : 0 ≤ m) : G.PairCycleDecomp u v a b m := by
  have hzero : (1 - (G.dist a b : ℝ)) - G.pairBaseCoeff u v a b ≤ 0 →
      G.PairCycleDecomp u v a b m := fun hle ↦
    ⟨0, 0, 0, 0, 0, fun _ ↦ le_rfl, by simp, fun _ ↦ ⟨le_rfl, by split_ifs <;> simp [hm]⟩,
      fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, by split_ifs <;> simp [hm]⟩, fun _ ↦ le_rfl,
      fun _ ↦ by simp [cycleWeightAtU], fun _ ↦ by simp [cycleWeightAtV], by simp; nlinarith⟩
  have hsingle : ∀ (cy : G.EdgeCycle u v) (_ : EdgeCycle.cycleLength G cy ≤ 5) (uA vA : Bool),
      (uA = true → EdgeCycle.lastNeighbor G cy = a) →
      (vA = true → EdgeCycle.firstNeighbor G cy = b) →
      ((1 - (G.dist a b : ℝ)) - G.pairBaseCoeff u v a b ≤ (4 - (EdgeCycle.cycleLength G cy : ℝ)) +
        (if uA then 1 else -1) + (if vA then 1 else -1)) → G.PairCycleDecomp u v a b m := by
    intro cy hlen uA vA huA hvA hcoeff
    let w1 := Finsupp.single cy m
    let αu : V → ℝ := fun x ↦ if uA ∧ x = EdgeCycle.lastNeighbor G cy then m else 0
    let βu : V → ℝ := fun x ↦ if !uA ∧ x = EdgeCycle.lastNeighbor G cy then m else 0
    let αv : V → ℝ := fun y ↦ if vA ∧ y = EdgeCycle.firstNeighbor G cy then m else 0
    let βv : V → ℝ := fun y ↦ if !vA ∧ y = EdgeCycle.firstNeighbor G cy then m else 0
    have hUmem : EdgeCycle.lastNeighbor G cy ∈ (G.neighborFinset u).erase v :=
      Finset.mem_erase.2 ⟨EdgeCycle.lastNeighbor_ne_v G cy,
        (G.mem_neighborFinset u _).2 (EdgeCycle.adj_lastNeighbor G cy)⟩
    have hVmem : EdgeCycle.firstNeighbor G cy ∈ (G.neighborFinset v).erase u :=
      Finset.mem_erase.2 ⟨EdgeCycle.firstNeighbor_ne_u G cy,
        (G.mem_neighborFinset v _).2 (EdgeCycle.adj_firstNeighbor G cy)⟩
    refine ⟨w1, αu, βu, αv, βv,
      fun cy' ↦ by dsimp only [w1]; rw [Finsupp.single_apply]; split_ifs <;> linarith,
      fun cy' hcy' ↦ by
        have : cy = cy' := by
          by_contra hne; exact Finsupp.mem_support_iff.1 hcy' (by simp [w1, hne])
        exact this ▸ hlen,
      fun x ↦ ⟨by dsimp only [αu]; split_ifs <;> linarith, by
        dsimp only [αu]; split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1.2.trans (huA h1.1)) h2
        · exact hm
        · exact le_rfl⟩,
      fun _ ↦ by dsimp only [βu]; split_ifs <;> linarith,
      fun y ↦ ⟨by dsimp only [αv]; split_ifs <;> linarith, by
        dsimp only [αv]; split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1.2.trans (hvA h1.1)) h2
        · exact hm
        · exact le_rfl⟩,
      fun _ ↦ by dsimp only [βv]; split_ifs <;> linarith,
      fun x ↦ by
        simp only [cycleWeightAtU, w1, αu, βu]
        rw [Finsupp.sum_single_index (by simp), Finsupp.single_apply]
        cases uA <;> by_cases hx : x = EdgeCycle.lastNeighbor G cy <;> simp [hx],
      fun y ↦ by
        simp only [cycleWeightAtV, w1, αv, βv]
        rw [Finsupp.sum_single_index (by simp), Finsupp.single_apply]
        cases vA <;> by_cases hy : y = EdgeCycle.firstNeighbor G cy <;> simp [hy], ?_⟩
    have hs1 : (w1.sum fun cy' r ↦ (4 - (EdgeCycle.cycleLength G cy' : ℝ)) * r) =
        (4 - (EdgeCycle.cycleLength G cy : ℝ)) * m := by simp [w1, Finsupp.sum_single_index]
    have hs2 : ∑ x ∈ (G.neighborFinset u).erase v, (αu x - βu x) =
        (if uA then (1 : ℝ) else -1) * m := by
      rw [Finset.sum_eq_single (EdgeCycle.lastNeighbor G cy) (fun _ _ hx ↦ by simp [αu, βu, hx])
        (fun h ↦ absurd hUmem h)]; cases uA <;> simp [αu, βu]
    have hs3 : ∑ y ∈ (G.neighborFinset v).erase u, (αv y - βv y) =
        (if vA then (1 : ℝ) else -1) * m := by
      rw [Finset.sum_eq_single (EdgeCycle.firstNeighbor G cy) (fun _ _ hy ↦ by simp [αv, βv, hy])
        (fun h ↦ absurd hVmem h)]; cases vA <;> simp [αv, βv]
    rw [hs1, hs2, hs3]; nlinarith
  have ha_cls : a = u ∨ a = v ∨ (G.Adj u a ∧ a ≠ v) := by
    rcases ha with rfl | h; · exact Or.inl rfl
    by_cases h2 : a = v; · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h, h2⟩)
  have hb_cls : b = v ∨ b = u ∨ (G.Adj v b ∧ b ≠ u) := by
    rcases hb with rfl | h; · exact Or.inl rfl
    by_cases h2 : b = u; · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h, h2⟩)
  rcases ha_cls with hau | hav | ⟨hau, hav⟩ <;> rcases hb_cls with hbv | hbu | ⟨hbv, hbu⟩
  · subst a; subst b
    exact hzero (by
      simp [pairBaseCoeff, huv.ne, huv.ne.symm, SimpleGraph.dist_eq_one_iff_adj.2 huv])
  · subst a; subst b; exact hzero (by simp [pairBaseCoeff, huv.ne])
  · subst a
    by_cases hub : G.Adj u b
    · refine hsingle (G.mkTriangle huv hbv hub.symm) (by simp [EdgeCycle.cycleLength, mkTriangle])
        false true (by simp) (fun _ ↦ rfl) ?_
      simp [pairBaseCoeff, EdgeCycle.cycleLength, mkTriangle, hbv, hbu, huv.ne,
        SimpleGraph.dist_eq_one_iff_adj.2 hub]; norm_num
    · have : (2 : ℝ) ≤ G.dist u b := by
        exact_mod_cast (huv.reachable.trans hbv.reachable).one_lt_dist_of_ne_of_not_adj hbu.symm hub
      exact hzero (by simp [pairBaseCoeff, hbv, hbu, huv.ne]; linarith)
  · subst a; subst b; exact hzero (by simp [pairBaseCoeff, huv.ne.symm])
  · subst a; subst b
    exact hzero (by simp [pairBaseCoeff, SimpleGraph.dist_eq_one_iff_adj.2 huv.symm])
  · subst a
    exact hzero (by simp [pairBaseCoeff, hbv, hbu, SimpleGraph.dist_eq_one_iff_adj.2 hbv])
  · subst b
    by_cases hav' : G.Adj a v
    · refine hsingle (G.mkTriangle huv hav'.symm hau.symm)
        (by simp [EdgeCycle.cycleLength, mkTriangle]) true false (fun _ ↦ rfl) (by simp) ?_
      simp [pairBaseCoeff, EdgeCycle.cycleLength, mkTriangle, hau, hav, huv.ne.symm,
        SimpleGraph.dist_eq_one_iff_adj.2 hav']; norm_num
    · have : (2 : ℝ) ≤ G.dist a v := by
        exact_mod_cast
          (hau.symm.reachable.trans huv.reachable).one_lt_dist_of_ne_of_not_adj hav hav'
      exact hzero (by simp [pairBaseCoeff, hau, hav, huv.ne.symm]; linarith)
  · subst b
    exact hzero (by simp [pairBaseCoeff, hau, hav, SimpleGraph.dist_eq_one_iff_adj.2 hau.symm])
  · have hd_le3 := G.dist_le_three_of_adj_of_adj huv hau hbv
    interval_cases hd : G.dist a b
    · obtain rfl : a = b := ((G.reachable_of_adj_of_adj huv hau hbv).dist_eq_zero_iff).1 hd
      refine hsingle (G.mkTriangle huv hbv hau.symm) (by simp [EdgeCycle.cycleLength, mkTriangle])
        true true (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
      simp [pairBaseCoeff, EdgeCycle.cycleLength, mkTriangle, hau, hav, hbv, hbu]; norm_num
    · have hab := SimpleGraph.dist_eq_one_iff_adj.1 hd
      refine hsingle (G.mkQuad huv hbv hab.symm hau.symm hbu hav)
        (by simp [EdgeCycle.cycleLength, mkQuad]) true true (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
      simp [pairBaseCoeff, EdgeCycle.cycleLength, mkQuad, hau, hav, hbv, hbu]
    · have hed2 : G.edist a b = 2 := by
        rw [← (G.reachable_of_adj_of_adj huv hau hbv).coe_dist_eq_edist, hd]; norm_cast
      obtain ⟨hab_ne, _, z, haz, hbz⟩ := SimpleGraph.edist_eq_two_iff.1 hed2
      have haz' : G.Adj a z := haz; have hbz' : G.Adj b z := hbz
      by_cases hzu : z = u
      · subst hzu
        refine hsingle (G.mkTriangle huv hbv hbz') (by simp [EdgeCycle.cycleLength, mkTriangle])
          false true (by simp) (fun _ ↦ rfl) ?_
        simp [pairBaseCoeff, EdgeCycle.cycleLength, mkTriangle, hau, hav, hbv, hbu]; norm_num
      · by_cases hzv : z = v
        · subst hzv
          refine hsingle (G.mkTriangle huv haz'.symm hau.symm)
            (by simp [EdgeCycle.cycleLength, mkTriangle]) true false (fun _ ↦ rfl) (by simp) ?_
          simp [pairBaseCoeff, EdgeCycle.cycleLength, mkTriangle, hau, hav, hbv, hbu]; norm_num
        · refine hsingle (G.mkPentagon huv hbv hbz' haz'.symm hau.symm hbu hav hab_ne.symm
              hzu hzv) (by simp [EdgeCycle.cycleLength, mkPentagon])
            true true (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
          simp [pairBaseCoeff, EdgeCycle.cycleLength, mkPentagon, hau, hav, hbv, hbu]; norm_num
    · exact hzero (by simp [pairBaseCoeff, hau, hav, hbv, hbu]; norm_num)

private lemma midDart_term_le_length_sub_three {u v : V} (w : G.EdgeCycle u v →₀ ℝ)
    (hw_nn : ∀ cy, 0 ≤ w cy) :
    (2 : ℝ)⁻¹ * (G.midDartWeight w -
      (G.midDartWeight w).equivMapDomain G.dartSymmEquiv).sum (fun _ r ↦ |r|) ≤
      w.sum fun cy r ↦ ((EdgeCycle.cycleLength G cy : ℝ) - 3) * r := by
  classical
  let μ := G.midDartWeight w; let ν := μ.equivMapDomain G.dartSymmEquiv
  have hμ_nn : ∀ d, 0 ≤ μ d := fun d ↦ by
    rw [show μ d = w.sum fun cy a ↦ (((EdgeCycle.midDarts G cy).map
        fun d' ↦ Finsupp.single d' a).sum) d by simp [μ, midDartWeight, Finsupp.sum_apply]]
    refine Finset.sum_nonneg fun cy _ ↦ ?_
    have hlist : ∀ l : List G.Dart, 0 ≤ ((l.map fun d' ↦ Finsupp.single d' (w cy)).sum) d := by
      intro l; induction l with
      | nil => simp
      | cons d' _ ih =>
        simp only [List.map_cons, List.sum_cons, add_apply, Finsupp.single_apply]
        have : 0 ≤ if d = d' then w cy else 0 := by split_ifs <;> linarith [hw_nn cy]
        linarith
    exact hlist (EdgeCycle.midDarts G cy)
  have hν_nn : ∀ d, 0 ≤ ν d := fun d ↦ by
    change 0 ≤ (μ.equivMapDomain G.dartSymmEquiv) d
    rw [Finsupp.equivMapDomain_apply]; exact hμ_nn _
  have htri : (μ - ν).sum (fun _ r ↦ |r|) ≤ μ.sum (fun _ r ↦ r) + ν.sum (fun _ r ↦ r) := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_sub _ (fun _ _ ↦ by simp),
      Finsupp.sum_of_support_subset _
        (Finset.subset_union_left (s₂ := ν.support)) _ (fun _ _ ↦ rfl),
      Finsupp.sum_of_support_subset _
        (Finset.subset_union_right (s₁ := μ.support)) _ (fun _ _ ↦ rfl),
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ ↦ (abs_sub _ _).trans <| by
      rw [abs_of_nonneg (hμ_nn d), abs_of_nonneg (hν_nn d)]
  have hν_sum : ν.sum (fun _ r ↦ r) = μ.sum (fun _ r ↦ r) := Finsupp.sum_equivMapDomain _ _ _
  have hμ_sum : μ.sum (fun _ r ↦ r) =
      w.sum fun cy r ↦ ((EdgeCycle.cycleLength G cy : ℝ) - 3) * r := by
    have hlin : ∀ ρ : G.Dart →₀ ℝ, ρ.sum (fun _ r ↦ r) =
        Finsupp.linearCombination ℝ (fun _ : G.Dart ↦ (1 : ℝ)) ρ := fun _ ↦ by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    rw [hlin, show μ = G.midDartWeight w from rfl, midDartWeight, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun cy _ ↦ ?_
    rw [map_list_sum, List.map_map]
    have hconst : ((EdgeCycle.midDarts G cy).map
        (Finsupp.linearCombination ℝ (fun _ : G.Dart ↦ (1 : ℝ)) ∘
          fun d ↦ Finsupp.single d (w cy))).sum =
        ((EdgeCycle.midDarts G cy).length : ℝ) * w cy := by
      induction EdgeCycle.midDarts G cy with
      | nil => simp
      | cons _ _ ih => simp [ih, add_mul, add_comm]
    rw [hconst, EdgeCycle.length_midDarts G cy,
      Nat.cast_sub (by have := cy.property.2; simp [EdgeCycle.cycleLength]; omega)]
    push_cast; ring
  linarith

private lemma finsupp_sum_finset_sum {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ ℝ) (h : α → ℝ → M)
    (h0 : ∀ a, h a 0 = 0) (hadd : ∀ a r₁ r₂, h a (r₁ + r₂) = h a r₁ + h a r₂) :
    (∑ i ∈ s, f i).sum h = ∑ i ∈ s, (f i).sum h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    exact Finsupp.sum_add_index' h0 hadd

private lemma sum_abs_cycleWeight_erase [G.LocallyFinite] [DecidableEq V] {u v : V}
    (huv : G.Adj u v)
    (cw : V → ℝ) (α β : V → ℝ) (hsum : ∀ x, cw x = α x + β x)
    (hα : ∀ x ∈ (G.neighborFinset u).erase v, α x ≤ (G.degree u : ℝ)⁻¹)
    (hβ : ∀ x ∈ (G.neighborFinset u).erase v, 0 ≤ β x) :
    ∑ x ∈ (G.neighborFinset u).erase v, |cw x - (G.degree u : ℝ)⁻¹| ≤
      (1 - (G.degree u : ℝ)⁻¹) - ∑ x ∈ (G.neighborFinset u).erase v, (α x - β x) := by
  have hu := G.degree_pos_of_adj huv
  have huR : (0 : ℝ) < G.degree u := Nat.cast_pos.2 hu
  have hcard : ∑ _x ∈ (G.neighborFinset u).erase v, (G.degree u : ℝ)⁻¹ =
      1 - (G.degree u : ℝ)⁻¹ := by
    rw [Finset.sum_const, Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2 huv),
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, Nat.cast_sub hu, Nat.cast_one]
    field_simp [huR.ne']
  rw [← hcard, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [hsum x, show α x + β x - (G.degree u : ℝ)⁻¹ = (α x - (G.degree u : ℝ)⁻¹) + β x by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_of_nonpos (by linarith [hα x hx]), abs_of_nonneg (hβ x hx)]; ring_nf; rfl)

private lemma sum_three_lazy_at_adj [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) {S : Finset V} (hvS : v ∈ S) :
    ∑ a : S, (if a.val = v then 3 * G.lazyBallWt u a.val else 0) = (G.degree u : ℝ)⁻¹ := by
  have huR : (0 : ℝ) < G.degree u := Nat.cast_pos.2 (G.degree_pos_of_adj huv)
  let vSub : S := ⟨v, hvS⟩
  rw [Finset.sum_eq_single vSub (fun _ _ ha ↦ ite_eq_right fun h ↦ ha (Subtype.ext h))
    (fun h ↦ absurd (Finset.mem_univ vSub) h)]
  dsimp only [lazyBallWt, vSub]
  rw [ite_eq_left rfl, ite_eq_right huv.ne.symm, ite_eq_left huv]; field_simp [huR.ne']

private lemma sum_three_lazy_erase [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) {S : Finset V} (hNuS : ∀ x ∈ G.neighborFinset u, x ∈ S) :
    ∑ a : S, (if G.Adj u a.val ∧ a.val ≠ v then 3 * G.lazyBallWt u a.val else 0) =
      1 - (G.degree u : ℝ)⁻¹ := by
  have hu := G.degree_pos_of_adj huv; have huR : (0 : ℝ) < G.degree u := Nat.cast_pos.2 hu
  have hfilt : (Finset.univ.filter fun a : S ↦ G.Adj u a.val ∧ a.val ≠ v).image Subtype.val =
      (G.neighborFinset u).erase v := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, G.mem_neighborFinset]
    exact ⟨fun ⟨_, ⟨h1, h2⟩, hax⟩ ↦ ⟨hax ▸ h2, hax ▸ h1⟩, fun ⟨h2, h1⟩ ↦
      ⟨⟨x, hNuS x ((G.mem_neighborFinset u x).2 h1)⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.sum_filter]
  have hterm : ∀ a ∈ Finset.univ.filter (fun a : S ↦ G.Adj u a.val ∧ a.val ≠ v),
      3 * G.lazyBallWt u a.val = (G.degree u : ℝ)⁻¹ := fun a ha ↦ by
    have hm := (Finset.mem_filter.1 ha).2
    dsimp only [lazyBallWt]; rw [ite_eq_right hm.1.ne.symm, ite_eq_left hm.1]; field_simp [huR.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← Finset.card_image_of_injective _ Subtype.val_injective, hfilt,
    Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2 huv),
    G.card_neighborFinset_eq_degree, Nat.cast_sub hu, Nat.cast_one]
  field_simp [huR.ne']

/-- **Jost–Münch strong duality and length-5 attainment.** For every edge `G.Adj u v` of a locally
finite simple graph, there exists a nonnegative finitely supported cycle weight `w` supported on
cycles of length at most `5` attaining `weightedAugmentedForman G u v w = linLuYauRicci G u v`. -/
theorem exists_weightedAugmentedForman_eq_linLuYauRicci [G.LocallyFinite] {u v : V}
    (huv : G.Adj u v) :
    ∃ w : G.EdgeCycle u v →₀ ℝ, (∀ c, 0 ≤ w c) ∧ (∀ c ∈ w.support, EdgeCycle.cycleLength G c ≤ 5) ∧
      G.weightedAugmentedForman u v w = G.linLuYauRicci u v := by
  classical
  have huR : (0 : ℝ) < G.degree u := Nat.cast_pos.2 (G.degree_pos_of_adj huv)
  have hvR : (0 : ℝ) < G.degree v := Nat.cast_pos.2 (G.degree_pos_of_adj huv.symm)
  let S : Finset V := insert u (insert v (G.neighborFinset u ∪ G.neighborFinset v))
  have huS : u ∈ S := Finset.mem_insert_self u _
  have hvS : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
  have hNuS : ∀ x ∈ G.neighborFinset u, x ∈ S := fun x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have hNvS : ∀ y ∈ G.neighborFinset v, y ∈ S := fun y hy ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy))
  obtain ⟨M, hM_nn, hM_row, hM_col, hM_tot, hLLY_le⟩ := G.exists_lazy_plan_bound_linLuYau huv
  have hpair : ∀ ab : S × S, G.PairCycleDecomp u v ab.1.val ab.2.val (M ab) := fun ⟨a, b⟩ ↦ by
    by_cases hsup : (a.val = u ∨ G.Adj u a.val) ∧ (b.val = v ∨ G.Adj v b.val)
    · exact G.pairwise_cycle_decomposition huv hsup.1 hsup.2 (hM_nn (a, b))
    · have hM0 : M (a, b) = 0 := by
        by_cases ha : a.val = u ∨ G.Adj u a.val
        · have hb : ¬ (b.val = v ∨ G.Adj v b.val) := fun hb ↦ hsup ⟨ha, hb⟩
          have hle : M (a, b) ≤ ∑ a' : S, M (a', b) :=
            Finset.single_le_sum (f := fun a' ↦ M (a', b)) (fun a' _ ↦ hM_nn (a', b))
              (Finset.mem_univ a)
          push Not at hb
          rw [hM_col b, show G.lazyBallWt v b.val = 0 by
            dsimp only [lazyBallWt]; rw [ite_eq_right hb.1, ite_eq_right hb.2], mul_zero] at hle
          exact le_antisymm hle (hM_nn (a, b))
        · have hle : M (a, b) ≤ ∑ b' : S, M (a, b') :=
            Finset.single_le_sum (f := fun b' ↦ M (a, b')) (fun b' _ ↦ hM_nn (a, b'))
              (Finset.mem_univ b)
          push Not at ha
          rw [hM_row a, show G.lazyBallWt u a.val = 0 by
            dsimp only [lazyBallWt]; rw [ite_eq_right ha.1, ite_eq_right ha.2], mul_zero] at hle
          exact le_antisymm hle (hM_nn (a, b))
      exact ⟨0, 0, 0, 0, 0, fun _ ↦ le_rfl, by simp, fun _ ↦ ⟨le_rfl, by simp [hM0]⟩,
        fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, by simp [hM0]⟩, fun _ ↦ le_rfl,
        fun _ ↦ by simp [cycleWeightAtU], fun _ ↦ by simp [cycleWeightAtV], by simp [hM0]⟩
  choose wP αuP βuP αvP βvP hwP_nn hwP_len hαuP hβuP hαvP hβvP hWU_P hWV_P hIneq_P using hpair
  let w : G.EdgeCycle u v →₀ ℝ := ∑ ab : S × S, wP ab
  let αu : V → ℝ := fun x ↦ ∑ ab : S × S, αuP ab x
  let βu : V → ℝ := fun x ↦ ∑ ab : S × S, βuP ab x
  let αv : V → ℝ := fun y ↦ ∑ ab : S × S, αvP ab y
  let βv : V → ℝ := fun y ↦ ∑ ab : S × S, βvP ab y
  have hw_nn : ∀ cy, 0 ≤ w cy := fun cy ↦ by
    simpa [w, sum_apply] using Finset.sum_nonneg fun ab _ ↦ hwP_nn ab cy
  have hw_len : ∀ cy ∈ w.support, EdgeCycle.cycleLength G cy ≤ 5 := fun cy hcy ↦ by
    have hne : w cy ≠ 0 := Finsupp.mem_support_iff.1 hcy
    rw [sum_apply] at hne
    obtain ⟨ab, _, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hwP_len ab cy (Finsupp.mem_support_iff.2 hab)
  refine ⟨w, hw_nn, hw_len, le_antisymm (G.weightedAugmentedForman_le_linLuYauRicci huv w) ?_⟩
  refine hLLY_le.trans ?_
  have hWU : ∀ x, G.cycleWeightAtU w x = αu x + βu x := fun x ↦ by
    rw [cycleWeightAtU, finsupp_sum_finset_sum _ _ _ (fun _ ↦ by simp)
      (fun _ _ _ ↦ by simp [Finsupp.single_add]), sum_apply]
    simp only [cycleWeightAtU] at hWU_P; simp only [hWU_P, Finset.sum_add_distrib, αu, βu]
  have hWV : ∀ y, G.cycleWeightAtV w y = αv y + βv y := fun y ↦ by
    rw [cycleWeightAtV, finsupp_sum_finset_sum _ _ _ (fun _ ↦ by simp)
      (fun _ _ _ ↦ by simp [Finsupp.single_add]), sum_apply]
    simp only [cycleWeightAtV] at hWV_P; simp only [hWV_P, Finset.sum_add_distrib, αv, βv]
  have hαu_le : ∀ x ∈ (G.neighborFinset u).erase v, αu x ≤ (G.degree u : ℝ)⁻¹ := fun x hx ↦ by
    have hux := (G.mem_neighborFinset u x).1 (Finset.mem_of_mem_erase hx)
    let xSub : S := ⟨x, hNuS x (Finset.mem_of_mem_erase hx)⟩
    calc αu x = ∑ a : S, ∑ b : S, αuP (a, b) x := Fintype.sum_prod_type _
      _ ≤ ∑ a : S, ∑ b : S, (if x = a.val then M (a, b) else 0) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ (hαuP (a, b) x).2
      _ = ∑ b : S, M (xSub, b) := by
          rw [Finset.sum_eq_single xSub (fun _ _ ha ↦ by simp [show x ≠ _ from fun h ↦
            ha (Subtype.ext h.symm)]) (fun h ↦ absurd (Finset.mem_univ xSub) h)]; simp [xSub]
      _ = (G.degree u : ℝ)⁻¹ := by
          rw [hM_row xSub]; dsimp only [lazyBallWt, xSub]
          rw [ite_eq_right hux.ne.symm, ite_eq_left hux]; field_simp [huR.ne']
  have hαv_le : ∀ y ∈ (G.neighborFinset v).erase u, αv y ≤ (G.degree v : ℝ)⁻¹ := fun y hy ↦ by
    have hvy := (G.mem_neighborFinset v y).1 (Finset.mem_of_mem_erase hy)
    let ySub : S := ⟨y, hNvS y (Finset.mem_of_mem_erase hy)⟩
    calc αv y = ∑ b : S, ∑ a : S, αvP (a, b) y := Fintype.sum_prod_type_right _
      _ ≤ ∑ b : S, ∑ a : S, (if y = b.val then M (a, b) else 0) :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ (hαvP (a, b) y).2
      _ = ∑ a : S, M (a, ySub) := by
          rw [Finset.sum_eq_single ySub (fun _ _ hb ↦ by simp [show y ≠ _ from fun h ↦
            hb (Subtype.ext h.symm)]) (fun h ↦ absurd (Finset.mem_univ ySub) h)]; simp [ySub]
      _ = (G.degree v : ℝ)⁻¹ := by
          rw [hM_col ySub]; dsimp only [lazyBallWt, ySub]
          rw [ite_eq_right hvy.ne.symm, ite_eq_left hvy]; field_simp [hvR.ne']
  have hU_abs := G.sum_abs_cycleWeight_erase huv (G.cycleWeightAtU w) αu βu hWU hαu_le
    fun x _ ↦ Finset.sum_nonneg fun ab _ ↦ hβuP ab x
  have hV_abs := G.sum_abs_cycleWeight_erase huv.symm (G.cycleWeightAtV w) αv βv hWV hαv_le
    fun y _ ↦ Finset.sum_nonneg fun ab _ ↦ hβvP ab y
  have hsum_c0 : ∑ ab : S × S, G.pairBaseCoeff u v ab.1.val ab.2.val * M ab =
      2 * (G.degree u : ℝ)⁻¹ + 2 * (G.degree v : ℝ)⁻¹ - 2 := by
    have hrow : ∀ P : V → Prop, [DecidablePred P] →
        (∑ ab : S × S, (if P ab.1.val then (1 : ℝ) else 0) * M ab) =
          ∑ a : S, (if P a.val then 3 * G.lazyBallWt u a.val else 0) := fun P _ ↦ by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hP : P a.val
      · simp only [hP, ite_true, one_mul]; exact hM_row a
      · simp [hP]
    have hcol : ∀ Q : V → Prop, [DecidablePred Q] →
        (∑ ab : S × S, (if Q ab.2.val then (1 : ℝ) else 0) * M ab) =
          ∑ b : S, (if Q b.val then 3 * G.lazyBallWt v b.val else 0) := fun Q _ ↦ by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hQ : Q b.val
      · simp only [hQ, ite_true, one_mul]; exact hM_col b
      · simp [hQ]
    simp only [pairBaseCoeff, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hrow (· = v), hcol (· = u), hrow (fun x ↦ G.Adj u x ∧ x ≠ v),
      hcol (fun y ↦ G.Adj v y ∧ y ≠ u), G.sum_three_lazy_at_adj huv hvS,
      G.sum_three_lazy_at_adj huv.symm huS, G.sum_three_lazy_erase huv hNuS,
      G.sum_three_lazy_erase huv.symm hNvS]; ring
  have hsum_w4 : ∑ ab : S × S, (wP ab).sum (fun cy r ↦ (4 - (EdgeCycle.cycleLength G cy : ℝ)) * r) =
      w.sum (fun _ r ↦ r) - w.sum (fun cy r ↦ ((EdgeCycle.cycleLength G cy : ℝ) - 3) * r) := by
    rw [← finsupp_sum_finset_sum Finset.univ wP _ (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)]
    simp only [Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_ineq := Finset.sum_le_sum fun ab (_ : ab ∈ Finset.univ) ↦ hIneq_P ab
  have hLHS :
      ∑ ab : S × S,
        ((1 - (G.dist ab.1.val ab.2.val : ℝ)) - G.pairBaseCoeff u v ab.1.val ab.2.val) * M ab =
      3 - (∑ ab : S × S, (G.dist ab.1.val ab.2.val : ℝ) * M ab) -
        (2 * (G.degree u : ℝ)⁻¹ + 2 * (G.degree v : ℝ)⁻¹ - 2) := by
    have :
        ∑ ab : S × S,
          ((1 - (G.dist ab.1.val ab.2.val : ℝ)) - G.pairBaseCoeff u v ab.1.val ab.2.val) * M ab =
        (∑ ab : S × S, M ab) - (∑ ab : S × S, (G.dist ab.1.val ab.2.val : ℝ) * M ab) -
          (∑ ab : S × S, G.pairBaseCoeff u v ab.1.val ab.2.val * M ab) := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
    linarith
  have hRHS : ∑ ab : S × S, ((wP ab).sum (fun cy r ↦ (4 - (EdgeCycle.cycleLength G cy : ℝ)) * r)
        + ∑ x ∈ (G.neighborFinset u).erase v, (αuP ab x - βuP ab x)
        + ∑ y ∈ (G.neighborFinset v).erase u, (αvP ab y - βvP ab y)) =
      (w.sum (fun _ r ↦ r) - w.sum (fun cy r ↦ ((EdgeCycle.cycleLength G cy : ℝ) - 3) * r))
        + ∑ x ∈ (G.neighborFinset u).erase v, (αu x - βu x)
        + ∑ y ∈ (G.neighborFinset v).erase u, (αv y - βv y) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_w4,
      Finset.sum_comm (f := fun ab x ↦ αuP ab x - βuP ab x),
      Finset.sum_comm (f := fun ab y ↦ αvP ab y - βvP ab y)]
    simp only [Finset.sum_sub_distrib, αu, βu, αv, βv]
  rw [hLHS, hRHS] at hsum_ineq
  rw [weightedAugmentedForman_def, sum_indicator_compl_singleton, sum_indicator_compl_singleton]
  linarith [G.midDart_term_le_length_sub_three w hw_nn]

/-- **Jost–Münch duality theorem.** On every edge `G.Adj u v` of a locally finite simple graph,
Lin–Lu–Yau curvature equals the supremum of weighted augmented Forman curvatures over all
nonnegative finitely supported cycle weights. -/
theorem linLuYauRicci_eq_sSup_weightedAugmentedForman [G.LocallyFinite] {u v : V}
    (huv : G.Adj u v) :
    G.linLuYauRicci u v =
      sSup { r : ℝ | ∃ w : G.EdgeCycle u v →₀ ℝ, (∀ c, 0 ≤ w c) ∧
        r = G.weightedAugmentedForman u v w } := by
  obtain ⟨w, hwnn, _, hw⟩ := G.exists_weightedAugmentedForman_eq_linLuYauRicci huv
  symm
  refine IsGreatest.csSup_eq ⟨⟨w, hwnn, hw.symm⟩, ?_⟩
  rintro _ ⟨w', _, rfl⟩
  exact G.weightedAugmentedForman_le_linLuYauRicci huv w'

/-- **Jost–Münch locality theorem.** Restricting weighted augmented Forman curvature to cycles of
length at most `5` already attains `linLuYauRicci`. -/
theorem linLuYauRicci_eq_sSup_weightedAugmentedForman_length_le_five [G.LocallyFinite] {u v : V}
    (huv : G.Adj u v) :
    G.linLuYauRicci u v =
      sSup { r : ℝ | ∃ w : G.EdgeCycle u v →₀ ℝ, (∀ c, 0 ≤ w c) ∧
        (∀ c ∈ w.support, EdgeCycle.cycleLength G c ≤ 5) ∧
          r = G.weightedAugmentedForman u v w } := by
  obtain ⟨w, hwnn, hwlen, hw⟩ := G.exists_weightedAugmentedForman_eq_linLuYauRicci huv
  symm
  refine IsGreatest.csSup_eq ⟨⟨w, hwnn, hwlen, hw.symm⟩, ?_⟩
  rintro _ ⟨w', _, _, rfl⟩
  exact G.weightedAugmentedForman_le_linLuYauRicci huv w'

end LinLuYauAndForman

end SimpleGraph
