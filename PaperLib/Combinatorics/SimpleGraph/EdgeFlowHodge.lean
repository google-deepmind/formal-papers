module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Helmholtz–Hodge Decomposition for Finite Simple Graphs

This module develops the finite-dimensional real Helmholtz–Hodge decomposition (HHD) of
antisymmetric edge flows on a finite simple graph $G = (V, E)$, decomposing every edge flow
$F$ orthogonally into a gradient (perfectly transitive / curl-free) component $F_t$ and a
divergence-free (perfectly cyclic) component $F_c$.

## Main declarations

- `SimpleGraph.edgeFlowSpace`, `SimpleGraph.mem_edgeFlowSpace_iff`:
  submodule of antisymmetric real-valued dart functions (`F d.symm = -F d`) in
  `EuclideanSpace ℝ G.Dart`.
- `SimpleGraph.edgeFlowCoboundary`, `SimpleGraph.edgeFlowDivergence`:
  discrete gradient (coboundary) map `(V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ G.Dart` and vertex
  divergence map.
- `SimpleGraph.edgeFlowTransitiveSubspace`, `SimpleGraph.edgeFlowCyclicSubspace`,
  `SimpleGraph.edgeFlowTransitive`, `SimpleGraph.edgeFlowCyclic`:
  orthogonal decomposition into transitive (gradient) and cyclic (divergence-free) subspaces,
  with `SimpleGraph.edgeFlowTransitive_add_edgeFlowCyclic` and
  `SimpleGraph.norm_sq_eq_edgeFlowTransitive_add_edgeFlowCyclic`.
- `SimpleGraph.completeAvgRating`, `SimpleGraph.edgeFlowTransitive_top_eq_coboundary`:
  explicit closed-form HHD on the complete graph `⊤ : SimpleGraph V`.
- `SimpleGraph.edgeFlowToDigraph`, `SimpleGraph.edgeFlowToStrictDigraph`,
  `SimpleGraph.isAcyclic_edgeFlowToStrictDigraph_finThree_of_norm_sq_le`,
  `SimpleGraph.isAcyclic_edgeFlowToDigraph_finThree_of_ne_zero`:
  triangular network transitivity criterion (`‖F_c‖^2 ≤ (1/3) ‖F‖^2`) and tie counterexample.

## References

* Christopher Cebra, Alexander Strang, *The Almost Sure Evolution of Hierarchy Among Similar
  Competitors*, arXiv:2402.06005 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open scoped BigOperators InnerProductSpace

section EdgeFlowSpaces

variable {V : Type*} (G : SimpleGraph V)

/-- The submodule of antisymmetric edge flows on a simple graph `G`, consisting of
real-valued functions `F : EuclideanSpace ℝ G.Dart` satisfying `F d.symm = -F d` for every
dart `d : G.Dart`. -/
def edgeFlowSpace : Submodule ℝ (EuclideanSpace ℝ G.Dart) where
  carrier := {F | ∀ d : G.Dart, F d.symm = -F d}
  add_mem' := fun {F H} hF hH d ↦ by
    change F d.symm + H d.symm = -(F d + H d)
    rw [hF d, hH d]
    ring
  zero_mem' := fun d ↦ by simp
  smul_mem' := fun c {F} hF d ↦ by
    change c * F d.symm = -(c * F d)
    rw [hF d]
    ring

lemma edgeFlowSpace_def :
    G.edgeFlowSpace =
      { carrier := {F | ∀ d : G.Dart, F d.symm = -F d}
        add_mem' := fun {F H} hF hH d ↦ by
          change F d.symm + H d.symm = -(F d + H d)
          rw [hF d, hH d]
          ring
        zero_mem' := fun d ↦ by simp
        smul_mem' := fun c {F} hF d ↦ by
          change c * F d.symm = -(c * F d)
          rw [hF d]
          ring } := by
  unfold edgeFlowSpace
  rfl

@[simp]
theorem mem_edgeFlowSpace_iff {F : EuclideanSpace ℝ G.Dart} :
    F ∈ G.edgeFlowSpace ↔ ∀ d : G.Dart, F d.symm = -F d := by
  rw [edgeFlowSpace_def]
  rfl

/-- The discrete gradient (coboundary) linear map sending a vertex potential `r : V → ℝ` to
the edge flow `d ↦ r d.snd - r d.fst` in `EuclideanSpace ℝ G.Dart`. -/
def edgeFlowCoboundary : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ G.Dart where
  toFun r := WithLp.toLp 2 fun d : G.Dart ↦ r d.snd - r d.fst
  map_add' r₁ r₂ := by
    ext d
    simp only [PiLp.add_apply, Pi.add_apply]
    ring
  map_smul' c r := by
    ext d
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply]
    ring

lemma edgeFlowCoboundary_def (r : V → ℝ) :
    G.edgeFlowCoboundary r = WithLp.toLp 2 fun d : G.Dart ↦ r d.snd - r d.fst := by
  unfold edgeFlowCoboundary
  rfl

@[simp]
theorem edgeFlowCoboundary_apply (r : V → ℝ) (d : G.Dart) :
    G.edgeFlowCoboundary r d = r d.snd - r d.fst := by
  rw [edgeFlowCoboundary_def]

theorem edgeFlowCoboundary_mem_edgeFlowSpace (r : V → ℝ) :
    G.edgeFlowCoboundary r ∈ G.edgeFlowSpace := by
  rw [mem_edgeFlowSpace_iff]
  intro d
  simp [edgeFlowCoboundary_apply]

/-- The vertex divergence linear map sending a dart function `F` to the sum of outgoing dart
values `v ↦ ∑ d : G.Dart, if d.fst = v then F d else 0`. -/
noncomputable def edgeFlowDivergence [Fintype V] [DecidableRel G.Adj] :
    EuclideanSpace ℝ G.Dart →ₗ[ℝ] (V → ℝ) where
  toFun F v := by classical exact ∑ d : G.Dart, if d.fst = v then F d else 0
  map_add' F H := by
    classical
    ext v
    simp only [Pi.add_apply, PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> ring
  map_smul' c F := by
    classical
    ext v
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> ring

lemma edgeFlowDivergence_def [Fintype V] [DecidableRel G.Adj] (F : EuclideanSpace ℝ G.Dart) :
    G.edgeFlowDivergence F = by
      classical exact fun v ↦ ∑ d : G.Dart, if d.fst = v then F d else 0 := by
  unfold edgeFlowDivergence
  rfl

@[simp]
theorem edgeFlowDivergence_apply [Fintype V] [DecidableRel G.Adj]
    (F : EuclideanSpace ℝ G.Dart) (v : V) :
    G.edgeFlowDivergence F v = by
      classical exact ∑ d : G.Dart, if d.fst = v then F d else 0 := by
  rw [edgeFlowDivergence_def]

private theorem sum_dart_symm [Fintype V] [DecidableRel G.Adj] (f : G.Dart → ℝ) :
    ∑ d : G.Dart, f d.symm = ∑ d : G.Dart, f d :=
  Fintype.sum_equiv (Function.Involutive.toPerm Dart.symm Dart.symm_involutive) _ _ fun _ ↦ rfl

private theorem sum_edgeFlowSpace_eq_zero [Fintype V] [DecidableRel G.Adj]
    {F : EuclideanSpace ℝ G.Dart} (hF : F ∈ G.edgeFlowSpace) : ∑ d : G.Dart, F d = 0 := by
  rw [mem_edgeFlowSpace_iff] at hF
  have h1 : ∑ d : G.Dart, F d.symm = ∑ d : G.Dart, F d := sum_dart_symm G fun d ↦ F d
  have h2 : ∑ d : G.Dart, F d.symm = -∑ d : G.Dart, F d := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ hF d
  linarith

private theorem sum_vertex_edgeFlowDivergence_mul [Fintype V] [DecidableRel G.Adj]
    (r : V → ℝ) (F : EuclideanSpace ℝ G.Dart) :
    ∑ v : V, r v * G.edgeFlowDivergence F v = ∑ d : G.Dart, r d.fst * F d := by
  classical
  simp only [edgeFlowDivergence_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_eq_single d.fst]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem inner_edgeFlowCoboundary_eq [Fintype V] [DecidableRel G.Adj]
    {r : V → ℝ} {F : EuclideanSpace ℝ G.Dart} (hF : F ∈ G.edgeFlowSpace) :
    ⟪G.edgeFlowCoboundary r, F⟫_ℝ = -2 * ∑ v : V, r v * G.edgeFlowDivergence F v := by
  rw [mem_edgeFlowSpace_iff] at hF
  rw [PiLp.inner_apply]
  have hterm : ∀ d : G.Dart, ⟪G.edgeFlowCoboundary r d, F d⟫_ℝ =
      r d.snd * F d - r d.fst * F d := by
    intro d
    rw [edgeFlowCoboundary_apply]
    change F d * (r d.snd - r d.fst) = r d.snd * F d - r d.fst * F d
    ring
  rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_sub_distrib]
  have hsnd : ∑ d : G.Dart, r d.snd * F d = -∑ d : G.Dart, r d.fst * F d := by
    have hsym : ∑ d : G.Dart, r d.snd * F d = ∑ d : G.Dart, r d.symm.snd * F d.symm :=
      (sum_dart_symm G fun d ↦ r d.snd * F d).symm
    rw [hsym]
    have hcongr : ∑ d : G.Dart, r d.symm.snd * F d.symm = ∑ d : G.Dart, -(r d.fst * F d) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      change r d.fst * F d.symm = -(r d.fst * F d)
      rw [hF d]
      ring
    rw [hcongr, Finset.sum_neg_distrib]
  rw [hsnd, sum_vertex_edgeFlowDivergence_mul G r F]
  ring

/-- The perfectly transitive (gradient / potential) subspace of `EuclideanSpace ℝ G.Dart`,
spanned by coboundaries `G.edgeFlowCoboundary r`. -/
def edgeFlowTransitiveSubspace : Submodule ℝ (EuclideanSpace ℝ G.Dart) :=
  LinearMap.range G.edgeFlowCoboundary

lemma edgeFlowTransitiveSubspace_def :
    G.edgeFlowTransitiveSubspace = LinearMap.range G.edgeFlowCoboundary := by
  unfold edgeFlowTransitiveSubspace
  rfl

@[simp]
theorem mem_edgeFlowTransitiveSubspace_iff {F : EuclideanSpace ℝ G.Dart} :
    F ∈ G.edgeFlowTransitiveSubspace ↔ ∃ r : V → ℝ, G.edgeFlowCoboundary r = F := by
  rw [edgeFlowTransitiveSubspace_def]
  exact LinearMap.mem_range

theorem edgeFlowTransitiveSubspace_le_edgeFlowSpace :
    G.edgeFlowTransitiveSubspace ≤ G.edgeFlowSpace := by
  intro F hF
  rw [mem_edgeFlowTransitiveSubspace_iff] at hF
  rcases hF with ⟨r, rfl⟩
  exact G.edgeFlowCoboundary_mem_edgeFlowSpace r

/-- The perfectly cyclic (divergence-free) subspace of `G.edgeFlowSpace`, defined as the
intersection of `(G.edgeFlowTransitiveSubspace)ᗮ` with `G.edgeFlowSpace`. -/
noncomputable def edgeFlowCyclicSubspace [Fintype V] [DecidableRel G.Adj] :
    Submodule ℝ (EuclideanSpace ℝ G.Dart) :=
  G.edgeFlowTransitiveSubspaceᗮ ⊓ G.edgeFlowSpace

lemma edgeFlowCyclicSubspace_def [Fintype V] [DecidableRel G.Adj] :
    G.edgeFlowCyclicSubspace = G.edgeFlowTransitiveSubspaceᗮ ⊓ G.edgeFlowSpace := by
  unfold edgeFlowCyclicSubspace
  rfl

theorem mem_edgeFlowCyclicSubspace_iff [Fintype V] [DecidableRel G.Adj]
    {F : EuclideanSpace ℝ G.Dart} :
    F ∈ G.edgeFlowCyclicSubspace ↔ F ∈ G.edgeFlowSpace ∧ G.edgeFlowDivergence F = 0 := by
  classical
  rw [edgeFlowCyclicSubspace_def, Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨horth, hF⟩
    refine ⟨hF, ?_⟩
    ext v
    have hmem : G.edgeFlowCoboundary (Pi.single v (1 : ℝ)) ∈ G.edgeFlowTransitiveSubspace :=
      (mem_edgeFlowTransitiveSubspace_iff G).mpr ⟨Pi.single v (1 : ℝ), rfl⟩
    have hi := horth (G.edgeFlowCoboundary (Pi.single v (1 : ℝ))) hmem
    rw [inner_edgeFlowCoboundary_eq G hF] at hi
    have hsum : ∑ u : V, (Pi.single v (1 : ℝ) : V → ℝ) u * G.edgeFlowDivergence F u =
        G.edgeFlowDivergence F v := by
      simp [Pi.single_apply]
    rw [hsum] at hi
    change G.edgeFlowDivergence F v = 0
    linarith
  · rintro ⟨hF, hdiv⟩
    refine ⟨?_, hF⟩
    intro u hu
    rw [mem_edgeFlowTransitiveSubspace_iff] at hu
    rcases hu with ⟨r, rfl⟩
    rw [inner_edgeFlowCoboundary_eq G hF, hdiv]
    simp

theorem edgeFlowTransitiveSubspace_ortho_cyclic [Fintype V] [DecidableRel G.Adj] :
    G.edgeFlowTransitiveSubspace ⟂ G.edgeFlowCyclicSubspace := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro F hFt H hHc
  rw [edgeFlowCyclicSubspace_def, Submodule.mem_inf, Submodule.mem_orthogonal] at hHc
  exact hHc.1 F hFt

/-- Orthogonal projection onto the transitive (gradient) subspace `G.edgeFlowTransitiveSubspace`. -/
noncomputable def edgeFlowTransitive [Fintype V] [DecidableRel G.Adj]
    (F : EuclideanSpace ℝ G.Dart) : EuclideanSpace ℝ G.Dart :=
  G.edgeFlowTransitiveSubspace.starProjection F

lemma edgeFlowTransitive_def [Fintype V] [DecidableRel G.Adj]
    (F : EuclideanSpace ℝ G.Dart) :
    G.edgeFlowTransitive F = G.edgeFlowTransitiveSubspace.starProjection F := by
  unfold edgeFlowTransitive
  rfl

/-- Orthogonal projection onto the cyclic (divergence-free) subspace `G.edgeFlowCyclicSubspace`. -/
noncomputable def edgeFlowCyclic [Fintype V] [DecidableRel G.Adj]
    (F : EuclideanSpace ℝ G.Dart) : EuclideanSpace ℝ G.Dart :=
  G.edgeFlowCyclicSubspace.starProjection F

lemma edgeFlowCyclic_def [Fintype V] [DecidableRel G.Adj]
    (F : EuclideanSpace ℝ G.Dart) :
    G.edgeFlowCyclic F = G.edgeFlowCyclicSubspace.starProjection F := by
  unfold edgeFlowCyclic
  rfl

theorem edgeFlowTransitive_mem [Fintype V] [DecidableRel G.Adj]
    (F : EuclideanSpace ℝ G.Dart) :
    G.edgeFlowTransitive F ∈ G.edgeFlowTransitiveSubspace := by
  rw [edgeFlowTransitive_def]
  exact Submodule.starProjection_apply_mem _ _

theorem edgeFlowTransitive_mem_edgeFlowSpace [Fintype V] [DecidableRel G.Adj]
    (F : EuclideanSpace ℝ G.Dart) :
    G.edgeFlowTransitive F ∈ G.edgeFlowSpace :=
  G.edgeFlowTransitiveSubspace_le_edgeFlowSpace (G.edgeFlowTransitive_mem F)

@[simp]
theorem edgeFlowCyclic_mem [Fintype V] [DecidableRel G.Adj]
    (F : EuclideanSpace ℝ G.Dart) :
    G.edgeFlowCyclic F ∈ G.edgeFlowCyclicSubspace := by
  rw [edgeFlowCyclic_def]
  exact Submodule.starProjection_apply_mem _ _

theorem edgeFlowCyclic_mem_edgeFlowSpace [Fintype V] [DecidableRel G.Adj]
    (F : EuclideanSpace ℝ G.Dart) :
    G.edgeFlowCyclic F ∈ G.edgeFlowSpace := by
  have h := G.edgeFlowCyclic_mem F
  rw [edgeFlowCyclicSubspace_def, Submodule.mem_inf] at h
  exact h.2

theorem edgeFlowCyclic_eq_sub_edgeFlowTransitive [Fintype V] [DecidableRel G.Adj]
    {F : EuclideanSpace ℝ G.Dart} (hF : F ∈ G.edgeFlowSpace) :
    G.edgeFlowCyclic F = F - G.edgeFlowTransitive F := by
  rw [edgeFlowCyclic_def]
  have hmem : F - G.edgeFlowTransitive F ∈ G.edgeFlowCyclicSubspace := by
    rw [edgeFlowCyclicSubspace_def, Submodule.mem_inf]
    refine ⟨?_, G.edgeFlowSpace.sub_mem hF (G.edgeFlowTransitive_mem_edgeFlowSpace F)⟩
    rw [edgeFlowTransitive_def]
    exact Submodule.sub_starProjection_mem_orthogonal F
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  have hsub : F - (F - G.edgeFlowTransitive F) = G.edgeFlowTransitive F := by abel
  rw [hsub]
  rw [edgeFlowCyclicSubspace_def, Submodule.mem_inf, Submodule.mem_orthogonal] at hw
  exact hw.1 _ (G.edgeFlowTransitive_mem F)

/-- Helmholtz–Hodge decomposition: every edge flow `F ∈ G.edgeFlowSpace` is the sum of its
transitive and cyclic orthogonal projections. -/
theorem edgeFlowTransitive_add_edgeFlowCyclic [Fintype V] [DecidableRel G.Adj]
    {F : EuclideanSpace ℝ G.Dart} (hF : F ∈ G.edgeFlowSpace) :
    G.edgeFlowTransitive F + G.edgeFlowCyclic F = F := by
  rw [G.edgeFlowCyclic_eq_sub_edgeFlowTransitive hF]
  abel

/-- Orthogonality of the transitive and cyclic components in the Helmholtz–Hodge decomposition. -/
theorem inner_edgeFlowTransitive_edgeFlowCyclic [Fintype V] [DecidableRel G.Adj]
    (F : EuclideanSpace ℝ G.Dart) :
    ⟪G.edgeFlowTransitive F, G.edgeFlowCyclic F⟫_ℝ = 0 := by
  have h := G.edgeFlowCyclic_mem F
  rw [edgeFlowCyclicSubspace_def, Submodule.mem_inf, Submodule.mem_orthogonal] at h
  exact h.1 (G.edgeFlowTransitive F) (G.edgeFlowTransitive_mem F)

/-- Pythagorean identity `‖F‖^2 = ‖F_t‖^2 + ‖F_c‖^2` for any edge flow `F ∈ G.edgeFlowSpace`. -/
theorem norm_sq_eq_edgeFlowTransitive_add_edgeFlowCyclic [Fintype V] [DecidableRel G.Adj]
    {F : EuclideanSpace ℝ G.Dart} (hF : F ∈ G.edgeFlowSpace) :
    ‖F‖ ^ 2 = ‖G.edgeFlowTransitive F‖ ^ 2 + ‖G.edgeFlowCyclic F‖ ^ 2 := by
  have hsum := G.edgeFlowTransitive_add_edgeFlowCyclic hF
  have horth := G.inner_edgeFlowTransitive_edgeFlowCyclic F
  calc
    ‖F‖ ^ 2 = ‖G.edgeFlowTransitive F + G.edgeFlowCyclic F‖ ^ 2 := by rw [hsum]
    _ = ⟪G.edgeFlowTransitive F + G.edgeFlowCyclic F,
          G.edgeFlowTransitive F + G.edgeFlowCyclic F⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪G.edgeFlowTransitive F, G.edgeFlowTransitive F⟫_ℝ +
          2 * ⟪G.edgeFlowTransitive F, G.edgeFlowCyclic F⟫_ℝ +
          ⟪G.edgeFlowCyclic F, G.edgeFlowCyclic F⟫_ℝ := by
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (G.edgeFlowCyclic F)]
        ring
    _ = ‖G.edgeFlowTransitive F‖ ^ 2 + ‖G.edgeFlowCyclic F‖ ^ 2 := by
        rw [horth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring

theorem edgeFlowTransitive_eq_of_mem_subspace [Fintype V] [DecidableRel G.Adj]
    {F Ft Fc : EuclideanSpace ℝ G.Dart} (hFt : Ft ∈ G.edgeFlowTransitiveSubspace)
    (hFc : Fc ∈ G.edgeFlowCyclicSubspace) (hsum : F = Ft + Fc) :
    G.edgeFlowTransitive F = Ft := by
  rw [edgeFlowTransitive_def]
  rw [edgeFlowCyclicSubspace_def, Submodule.mem_inf] at hFc
  exact Submodule.eq_starProjection_of_mem_orthogonal' hFt hFc.1 hsum

theorem edgeFlowCyclic_eq_of_mem_subspace [Fintype V] [DecidableRel G.Adj]
    {F Ft Fc : EuclideanSpace ℝ G.Dart} (hFt : Ft ∈ G.edgeFlowTransitiveSubspace)
    (hFc : Fc ∈ G.edgeFlowCyclicSubspace) (hsum : F = Ft + Fc) :
    G.edgeFlowCyclic F = Fc := by
  have hFc_space : Fc ∈ G.edgeFlowSpace := by
    rw [edgeFlowCyclicSubspace_def, Submodule.mem_inf] at hFc
    exact hFc.2
  have hF : F ∈ G.edgeFlowSpace := by
    rw [hsum]
    exact G.edgeFlowSpace.add_mem (G.edgeFlowTransitiveSubspace_le_edgeFlowSpace hFt) hFc_space
  rw [G.edgeFlowCyclic_eq_sub_edgeFlowTransitive hF,
    G.edgeFlowTransitive_eq_of_mem_subspace hFt hFc hsum, hsum]
  abel

theorem norm_sq_edgeFlowTransitive_le [Fintype V] [DecidableRel G.Adj]
    {F : EuclideanSpace ℝ G.Dart} (hF : F ∈ G.edgeFlowSpace) :
    ‖G.edgeFlowTransitive F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  rw [G.norm_sq_eq_edgeFlowTransitive_add_edgeFlowCyclic hF]
  linarith [sq_nonneg ‖G.edgeFlowCyclic F‖]

theorem norm_sq_edgeFlowCyclic_le [Fintype V] [DecidableRel G.Adj]
    {F : EuclideanSpace ℝ G.Dart} (hF : F ∈ G.edgeFlowSpace) :
    ‖G.edgeFlowCyclic F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  rw [G.norm_sq_eq_edgeFlowTransitive_add_edgeFlowCyclic hF]
  linarith [sq_nonneg ‖G.edgeFlowTransitive F‖]

end EdgeFlowSpaces

section CompleteGraphHHD

variable {V : Type*} [Fintype V]

/-- Average out-flow rating potential on the complete graph `⊤ : SimpleGraph V`:
`r(v) = - (|V|)⁻¹ * ∑ d with d.fst = v, F d` (matching `edgeFlowCoboundary r d = r d.snd - r d.fst`
so that `r d.snd - r d.fst` approximates `F d`). -/
noncomputable def completeAvgRating [DecidableRel (⊤ : SimpleGraph V).Adj]
    (F : EuclideanSpace ℝ (⊤ : SimpleGraph V).Dart) (v : V) : ℝ :=
  -(Fintype.card V : ℝ)⁻¹ * (⊤ : SimpleGraph V).edgeFlowDivergence F v

lemma completeAvgRating_def [DecidableRel (⊤ : SimpleGraph V).Adj]
    (F : EuclideanSpace ℝ (⊤ : SimpleGraph V).Dart) (v : V) :
    completeAvgRating F v =
      -(Fintype.card V : ℝ)⁻¹ * (⊤ : SimpleGraph V).edgeFlowDivergence F v := by
  unfold completeAvgRating
  rfl

theorem sum_completeAvgRating_eq_zero [DecidableRel (⊤ : SimpleGraph V).Adj]
    {F : EuclideanSpace ℝ (⊤ : SimpleGraph V).Dart}
    (hF : F ∈ (⊤ : SimpleGraph V).edgeFlowSpace) :
    ∑ v : V, completeAvgRating F v = 0 := by
  classical
  simp only [completeAvgRating_def, ← Finset.mul_sum]
  have hsum : ∑ v : V, (⊤ : SimpleGraph V).edgeFlowDivergence F v = 0 := by
    simp only [edgeFlowDivergence_apply]
    rw [Finset.sum_comm]
    have hzero : ∀ d : (⊤ : SimpleGraph V).Dart,
        (∑ v : V, if d.fst = v then F d else 0) = F d := by
      intro d
      rw [Finset.sum_eq_single d.fst]
      · simp
      · intro v _ hv
        simp [Ne.symm hv]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [hzero]
    exact sum_edgeFlowSpace_eq_zero (⊤ : SimpleGraph V) hF
  rw [hsum, mul_zero]

private theorem sum_dart_complete_coboundary [DecidableRel (⊤ : SimpleGraph V).Adj]
    {F : EuclideanSpace ℝ (⊤ : SimpleGraph V).Dart}
    (hF : F ∈ (⊤ : SimpleGraph V).edgeFlowSpace) (v : V) :
    (⊤ : SimpleGraph V).edgeFlowDivergence
      ((⊤ : SimpleGraph V).edgeFlowCoboundary (completeAvgRating F)) v =
      (⊤ : SimpleGraph V).edgeFlowDivergence F v := by
  classical
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    exact this.elim v
  have hVpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
  rw [edgeFlowDivergence_apply]
  have hfilt : (∑ d : (⊤ : SimpleGraph V).Dart,
      if d.fst = v then (⊤ : SimpleGraph V).edgeFlowCoboundary (completeAvgRating F) d else 0) =
      ∑ d : (⊤ : SimpleGraph V).Dart with d.fst = v,
        (⊤ : SimpleGraph V).edgeFlowCoboundary (completeAvgRating F) d := by
    rw [Finset.sum_filter]
  rw [hfilt]
  have hpair : ∑ d : (⊤ : SimpleGraph V).Dart with d.fst = v,
      (⊤ : SimpleGraph V).edgeFlowCoboundary (completeAvgRating F) d =
      ∑ w ∈ Finset.univ.erase v, (completeAvgRating F w - completeAvgRating F v) := by
    refine Finset.sum_bij (fun d _ ↦ d.snd) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      exact d.fst_ne_snd (hd.2.trans heq.symm)
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_filter] at hd₁ hd₂
      ext
      · exact hd₁.2.trans hd₂.2.symm
      · exact heq
    · intro w hw
      rw [Finset.mem_erase] at hw
      refine ⟨⟨(v, w), hw.1.symm⟩, ?_, rfl⟩
      simp
    · intro d hd
      rw [Finset.mem_filter] at hd
      simp [edgeFlowCoboundary_apply, hd.2]
  rw [hpair, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, nsmul_eq_mul]
  have hsum0 : ∑ w ∈ Finset.univ.erase v, completeAvgRating F w = -completeAvgRating F v := by
    have hadd := Finset.add_sum_erase Finset.univ (completeAvgRating F) (Finset.mem_univ v)
    rw [sum_completeAvgRating_eq_zero hF] at hadd
    linarith
  rw [hsum0, Nat.cast_pred (Nat.pos_of_ne_zero hV)]
  simp only [completeAvgRating_def]
  field_simp [hVpos]
  ring

/-- On the complete graph `⊤ : SimpleGraph V`, the transitive HHD component of `F` equals the
coboundary of `completeAvgRating F`. -/
theorem edgeFlowTransitive_top_eq_coboundary [DecidableRel (⊤ : SimpleGraph V).Adj]
    {F : EuclideanSpace ℝ (⊤ : SimpleGraph V).Dart}
    (hF : F ∈ (⊤ : SimpleGraph V).edgeFlowSpace) :
    (⊤ : SimpleGraph V).edgeFlowTransitive F =
      (⊤ : SimpleGraph V).edgeFlowCoboundary (completeAvgRating F) := by
  have hFt : (⊤ : SimpleGraph V).edgeFlowCoboundary (completeAvgRating F) ∈
      (⊤ : SimpleGraph V).edgeFlowTransitiveSubspace :=
    ((⊤ : SimpleGraph V).mem_edgeFlowTransitiveSubspace_iff).mpr ⟨completeAvgRating F, rfl⟩
  have hFc : F - (⊤ : SimpleGraph V).edgeFlowCoboundary (completeAvgRating F) ∈
      (⊤ : SimpleGraph V).edgeFlowCyclicSubspace := by
    rw [mem_edgeFlowCyclicSubspace_iff]
    refine ⟨(⊤ : SimpleGraph V).edgeFlowSpace.sub_mem hF
      ((⊤ : SimpleGraph V).edgeFlowCoboundary_mem_edgeFlowSpace _), ?_⟩
    ext v
    simp only [map_sub, Pi.sub_apply, Pi.zero_apply, sum_dart_complete_coboundary hF v, sub_self]
  exact edgeFlowTransitive_eq_of_mem_subspace (⊤ : SimpleGraph V) hFt hFc (by abel)

/-- Explicit formula for the cyclic HHD component of `F` on the complete graph `⊤`. -/
theorem edgeFlowCyclic_top_eq_sub_coboundary [DecidableRel (⊤ : SimpleGraph V).Adj]
    {F : EuclideanSpace ℝ (⊤ : SimpleGraph V).Dart}
    (hF : F ∈ (⊤ : SimpleGraph V).edgeFlowSpace) :
    (⊤ : SimpleGraph V).edgeFlowCyclic F =
      F - (⊤ : SimpleGraph V).edgeFlowCoboundary (completeAvgRating F) := by
  rw [edgeFlowCyclic_eq_sub_edgeFlowTransitive (⊤ : SimpleGraph V) hF,
    edgeFlowTransitive_top_eq_coboundary hF]

end CompleteGraphHHD

section TriangleTransitivity

/-- Directed competitive graph `G_→` associated with a dart edge flow `F` using the non-strict
orientation `0 ≤ F ⟨(j, i), h⟩` (corresponding to `f(x_j, x_i) ≥ 0`). -/
def edgeFlowToDigraph {V : Type*} (G : SimpleGraph V) (F : EuclideanSpace ℝ G.Dart) :
    Digraph V where
  Adj i j := ∃ h : G.Adj j i, 0 ≤ F ⟨(j, i), h⟩

/-- Directed competitive graph associated with `F` using strict positive advantage
`0 < F ⟨(j, i), h⟩`. -/
def edgeFlowToStrictDigraph {V : Type*} (G : SimpleGraph V) (F : EuclideanSpace ℝ G.Dart) :
    Digraph V where
  Adj i j := ∃ h : G.Adj j i, 0 < F ⟨(j, i), h⟩

lemma edgeFlowToDigraph_def {V : Type*} (G : SimpleGraph V) (F : EuclideanSpace ℝ G.Dart) :
    edgeFlowToDigraph G F = ⟨fun i j ↦ ∃ h : G.Adj j i, 0 ≤ F ⟨(j, i), h⟩⟩ := by
  unfold edgeFlowToDigraph
  rfl

lemma edgeFlowToStrictDigraph_def {V : Type*} (G : SimpleGraph V) (F : EuclideanSpace ℝ G.Dart) :
    edgeFlowToStrictDigraph G F = ⟨fun i j ↦ ∃ h : G.Adj j i, 0 < F ⟨(j, i), h⟩⟩ := by
  unfold edgeFlowToStrictDigraph
  rfl

@[simp]
theorem edgeFlowToDigraph_adj {V : Type*} (G : SimpleGraph V) (F : EuclideanSpace ℝ G.Dart)
    (i j : V) :
    (edgeFlowToDigraph G F).Adj i j ↔ ∃ h : G.Adj j i, 0 ≤ F ⟨(j, i), h⟩ := by
  rw [edgeFlowToDigraph_def]

@[simp]
theorem edgeFlowToStrictDigraph_adj {V : Type*} (G : SimpleGraph V) (F : EuclideanSpace ℝ G.Dart)
    (i j : V) :
    (edgeFlowToStrictDigraph G F).Adj i j ↔ ∃ h : G.Adj j i, 0 < F ⟨(j, i), h⟩ := by
  rw [edgeFlowToStrictDigraph_def]

private lemma finThree_eq_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

private def finThreeDart01 : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩

private def finThreeDart12 : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(1, 2), by decide⟩

private def finThreeDart20 : (⊤ : SimpleGraph (Fin 3)).Dart := ⟨(2, 0), by decide⟩

private lemma finThree_dart_cases (d : (⊤ : SimpleGraph (Fin 3)).Dart) :
    d = finThreeDart01 ∨ d = finThreeDart01.symm ∨
      d = finThreeDart12 ∨ d = finThreeDart12.symm ∨
      d = finThreeDart20 ∨ d = finThreeDart20.symm := by
  rcases d with ⟨⟨i, j⟩, hij⟩
  rcases finThree_eq_cases i with rfl | rfl | rfl <;>
    rcases finThree_eq_cases j with rfl | rfl | rfl <;>
    dsimp only at hij <;>
    first
    | exact absurd rfl hij.ne
    | simp_all [finThreeDart01, finThreeDart12, finThreeDart20, Dart.ext_iff]

private theorem sum_finThree_darts (f : (⊤ : SimpleGraph (Fin 3)).Dart → ℝ) :
    ∑ d : (⊤ : SimpleGraph (Fin 3)).Dart, f d =
      f finThreeDart01 + f finThreeDart01.symm +
        (f finThreeDart12 + f finThreeDart12.symm) +
        (f finThreeDart20 + f finThreeDart20.symm) := by
  have hcards : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 3)).Dart) =
      {finThreeDart01, finThreeDart01.symm, finThreeDart12, finThreeDart12.symm,
        finThreeDart20, finThreeDart20.symm} := by
    ext d
    simp [finThree_dart_cases d]
  rw [hcards]
  rw [Finset.sum_insert (by simp [finThreeDart01, finThreeDart12, finThreeDart20, Dart.ext_iff]),
    Finset.sum_insert (by simp [finThreeDart01, finThreeDart12, finThreeDart20, Dart.ext_iff]),
    Finset.sum_insert (by simp [finThreeDart12, finThreeDart20, Dart.ext_iff]),
    Finset.sum_insert (by simp [finThreeDart12, finThreeDart20, Dart.ext_iff]),
    Finset.sum_insert (by simp [finThreeDart20, Dart.ext_iff]),
    Finset.sum_singleton]
  ring

private theorem norm_sq_finThree_edgeFlow {F : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart}
    (hF : F ∈ (⊤ : SimpleGraph (Fin 3)).edgeFlowSpace) :
    ‖F‖ ^ 2 = 2 * (F finThreeDart01 ^ 2 + F finThreeDart12 ^ 2 + F finThreeDart20 ^ 2) := by
  rw [mem_edgeFlowSpace_iff] at hF
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sum_finThree_darts fun d ↦ F d ^ 2, hF finThreeDart01, hF finThreeDart12,
    hF finThreeDart20]
  ring

private theorem completeAvgRating_finThree {F : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart}
    (hF : F ∈ (⊤ : SimpleGraph (Fin 3)).edgeFlowSpace) :
    completeAvgRating F 0 = -(F finThreeDart01 - F finThreeDart20) / 3 ∧
    completeAvgRating F 1 = -(F finThreeDart12 - F finThreeDart01) / 3 ∧
    completeAvgRating F 2 = -(F finThreeDart20 - F finThreeDart12) / 3 := by
  rw [mem_edgeFlowSpace_iff] at hF
  have hd_sum : ∀ v : Fin 3,
      (⊤ : SimpleGraph (Fin 3)).edgeFlowDivergence F v =
        (if finThreeDart01.fst = v then F finThreeDart01 else 0) +
        (if finThreeDart01.symm.fst = v then F finThreeDart01.symm else 0) +
        ((if finThreeDart12.fst = v then F finThreeDart12 else 0) +
        (if finThreeDart12.symm.fst = v then F finThreeDart12.symm else 0)) +
        ((if finThreeDart20.fst = v then F finThreeDart20 else 0) +
        (if finThreeDart20.symm.fst = v then F finThreeDart20.symm else 0)) := by
    intro v
    rw [edgeFlowDivergence_apply]
    have hcongr : (∑ d : (⊤ : SimpleGraph (Fin 3)).Dart,
        @ite ℝ (d.fst = v) (Classical.propDecidable (d.fst = v)) (F d) 0) =
        ∑ d : (⊤ : SimpleGraph (Fin 3)).Dart, if d.fst = v then F d else 0 := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hdv : d.fst = v <;> simp [hdv]
    rw [hcongr]
    exact sum_finThree_darts fun d ↦ if d.fst = v then F d else 0
  have hf01 : finThreeDart01.fst = 0 := rfl
  have hs01 : finThreeDart01.snd = 1 := rfl
  have hf12 : finThreeDart12.fst = 1 := rfl
  have hs12 : finThreeDart12.snd = 2 := rfl
  have hf20 : finThreeDart20.fst = 2 := rfl
  have hs20 : finThreeDart20.snd = 0 := rfl
  have hd0 : (⊤ : SimpleGraph (Fin 3)).edgeFlowDivergence F 0 =
      F finThreeDart01 + F finThreeDart20.symm := by
    rw [hd_sum 0]
    simp [hf01, hs01, hf12, hs12, hf20, hs20]
  have hd1 : (⊤ : SimpleGraph (Fin 3)).edgeFlowDivergence F 1 =
      F finThreeDart01.symm + F finThreeDart12 := by
    rw [hd_sum 1]
    simp [hf01, hs01, hf12, hs12, hf20, hs20]
  have hd2 : (⊤ : SimpleGraph (Fin 3)).edgeFlowDivergence F 2 =
      F finThreeDart12.symm + F finThreeDart20 := by
    rw [hd_sum 2]
    simp [hf01, hs01, hf12, hs12, hf20, hs20]
  simp only [completeAvgRating_def, Fintype.card_fin]
  rw [hd0, hd1, hd2, hF finThreeDart20, hF finThreeDart01, hF finThreeDart12]
  refine ⟨by ring, by ring, by ring⟩

theorem norm_sq_edgeFlowCyclic_finThree_eq {F : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart}
    (hF : F ∈ (⊤ : SimpleGraph (Fin 3)).edgeFlowSpace) :
    ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic F‖ ^ 2 =
      2 / 3 * (F ⟨(0, 1), by decide⟩ + F ⟨(1, 2), by decide⟩ + F ⟨(2, 0), by decide⟩) ^ 2 := by
  have hcyc := edgeFlowCyclic_top_eq_sub_coboundary hF
  have hcmem := (⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic_mem_edgeFlowSpace F
  rw [norm_sq_finThree_edgeFlow hcmem, hcyc]
  obtain ⟨hr0, hr1, hr2⟩ := completeAvgRating_finThree hF
  simp only [PiLp.sub_apply, edgeFlowCoboundary_apply]
  change 2 * ((F finThreeDart01 - (completeAvgRating F 1 - completeAvgRating F 0)) ^ 2 +
    (F finThreeDart12 - (completeAvgRating F 2 - completeAvgRating F 1)) ^ 2 +
    (F finThreeDart20 - (completeAvgRating F 0 - completeAvgRating F 2)) ^ 2) =
    2 / 3 * (F finThreeDart01 + F finThreeDart12 + F finThreeDart20) ^ 2
  rw [hr0, hr1, hr2]
  ring

theorem norm_sq_edgeFlowCyclic_finThree_le_third_iff
    {F : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart}
    (hF : F ∈ (⊤ : SimpleGraph (Fin 3)).edgeFlowSpace) :
    ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic F‖ ^ 2 ≤ 1 / 3 * ‖F‖ ^ 2 ↔
      F ⟨(0, 1), by decide⟩ * F ⟨(1, 2), by decide⟩ +
        F ⟨(1, 2), by decide⟩ * F ⟨(2, 0), by decide⟩ +
        F ⟨(2, 0), by decide⟩ * F ⟨(0, 1), by decide⟩ ≤ 0 := by
  rw [norm_sq_edgeFlowCyclic_finThree_eq hF, norm_sq_finThree_edgeFlow hF]
  change 2 / 3 * (F finThreeDart01 + F finThreeDart12 + F finThreeDart20) ^ 2 ≤
      1 / 3 * (2 * (F finThreeDart01 ^ 2 + F finThreeDart12 ^ 2 + F finThreeDart20 ^ 2)) ↔
    F finThreeDart01 * F finThreeDart12 + F finThreeDart12 * F finThreeDart20 +
      F finThreeDart20 * F finThreeDart01 ≤ 0
  constructor <;> intro h <;> linarith

private theorem finThree_strict_not_all_same_sign {a b c : ℝ}
    (h : a * b + b * c + c * a ≤ 0) :
    ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0) := by
  constructor
  · rintro ⟨ha, hb, hc⟩
    nlinarith
  · rintro ⟨ha, hb, hc⟩
    nlinarith

private theorem finThree_no_three_cycle_of_strict {D : Digraph (Fin 3)}
    (hirr : ∀ v : Fin 3, ¬ D.Adj v v)
    (hanti : ∀ u v : Fin 3, D.Adj u v → ¬ D.Adj v u)
    (h012 : ¬ (D.Adj 0 1 ∧ D.Adj 1 2 ∧ D.Adj 2 0))
    (h021 : ¬ (D.Adj 0 2 ∧ D.Adj 2 1 ∧ D.Adj 1 0)) :
    D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have hno3 : ∀ a b c : Fin 3, D.Adj a b → D.Adj b c → ¬ D.Adj c a := by
    intro a b c hab hbc hca
    rcases finThree_eq_cases a with rfl | rfl | rfl <;>
      rcases finThree_eq_cases b with rfl | rfl | rfl <;>
      rcases finThree_eq_cases c with rfl | rfl | rfl <;>
      first
      | exact hirr _ hab | exact hirr _ hbc | exact hirr _ hca
      | exact h012 ⟨hab, hbc, hca⟩ | exact h012 ⟨hbc, hca, hab⟩ | exact h012 ⟨hca, hab, hbc⟩
      | exact h021 ⟨hab, hbc, hca⟩ | exact h021 ⟨hbc, hca, hab⟩ | exact h021 ⟨hca, hab, hbc⟩
  have hstep : ∀ u w : Fin 3, Relation.TransGen D.Adj u w →
      D.Adj u w ∨ ∃ m : Fin 3, D.Adj u m ∧ D.Adj m w := by
    intro u w h
    induction h with
    | single huv => exact Or.inl huv
    | @tail b c _ hbc ih =>
      rcases ih with hub | ⟨m, hum, hmb⟩
      · exact Or.inr ⟨b, hub, hbc⟩
      · have hum_ne : u ≠ m := fun h ↦ hirr u (h ▸ hum)
        have hmb_ne : m ≠ b := fun h ↦ hirr m (h ▸ hmb)
        have hbc_ne : b ≠ c := fun h ↦ hirr b (h ▸ hbc)
        by_cases hub : u = b
        · exact absurd (hub ▸ hmb) (hanti u m hum)
        · by_cases hmc : m = c
          · exact absurd (hmc ▸ hbc) (hanti m b hmb)
          · have huc : u = c := Fin.ext (by
              have h1 := Fin.val_ne_of_ne hum_ne
              have h2 := Fin.val_ne_of_ne hmb_ne
              have h3 := Fin.val_ne_of_ne hbc_ne
              have h4 := Fin.val_ne_of_ne hub
              have h5 := Fin.val_ne_of_ne hmc
              omega)
            exact absurd (huc ▸ hbc) (hno3 u m b hum hmb)
  intro v htv
  rcases hstep v v htv with hvv | ⟨m, hvm, hmv⟩
  · exact hirr v hvv
  · exact hanti v m hvm hmv

/-- If `F` is a triangular edge flow on `⊤ : SimpleGraph (Fin 3)` satisfying
`‖F_c‖^2 ≤ (1/3) ‖F‖^2`, then the strict advantage digraph `edgeFlowToStrictDigraph ⊤ F` is
acyclic. -/
theorem isAcyclic_edgeFlowToStrictDigraph_finThree_of_norm_sq_le
    {F : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart}
    (hF : F ∈ (⊤ : SimpleGraph (Fin 3)).edgeFlowSpace)
    (hle : ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic F‖ ^ 2 ≤ 1 / 3 * ‖F‖ ^ 2) :
    (edgeFlowToStrictDigraph (⊤ : SimpleGraph (Fin 3)) F).IsAcyclic := by
  have hprod := (norm_sq_edgeFlowCyclic_finThree_le_third_iff hF).mp hle
  rw [mem_edgeFlowSpace_iff] at hF
  obtain ⟨hpos, hneg⟩ := finThree_strict_not_all_same_sign hprod
  refine finThree_no_three_cycle_of_strict ?_ ?_ ?_ ?_
  · intro v hv
    rw [edgeFlowToStrictDigraph_adj] at hv
    exact hv.1 rfl
  · intro u v h1 h2
    rw [edgeFlowToStrictDigraph_adj] at h1 h2
    rcases h1 with ⟨hvu, hpos1⟩
    rcases h2 with ⟨huv, hpos2⟩
    have hsym := hF ⟨(v, u), hvu⟩
    have heq : (⟨(v, u), hvu⟩ : (⊤ : SimpleGraph (Fin 3)).Dart).symm = ⟨(u, v), huv⟩ := rfl
    rw [heq] at hsym
    linarith
  · simp only [edgeFlowToStrictDigraph_adj]
    rintro ⟨⟨_, h10⟩, ⟨_, h21⟩, ⟨_, h02⟩⟩
    have ha : F finThreeDart01 < 0 := by
      have hsym := hF finThreeDart01
      have heq : finThreeDart01.symm = ⟨(1, 0), by decide⟩ := rfl
      rw [heq] at hsym
      linarith
    have hb : F finThreeDart12 < 0 := by
      have hsym := hF finThreeDart12
      have heq : finThreeDart12.symm = ⟨(2, 1), by decide⟩ := rfl
      rw [heq] at hsym
      linarith
    have hc : F finThreeDart20 < 0 := by
      have hsym := hF finThreeDart20
      have heq : finThreeDart20.symm = ⟨(0, 2), by decide⟩ := rfl
      rw [heq] at hsym
      linarith
    exact hneg ⟨ha, hb, hc⟩
  · simp only [edgeFlowToStrictDigraph_adj]
    rintro ⟨⟨_, h20⟩, ⟨_, h12⟩, ⟨_, h01⟩⟩
    exact hpos ⟨h01, h12, h20⟩

/-- If `F` has no zero darts (`∀ d, F d ≠ 0`) on `⊤ : SimpleGraph (Fin 3)` and satisfies
`‖F_c‖^2 ≤ (1/3) ‖F‖^2`, then even the non-strict advantage digraph `edgeFlowToDigraph ⊤ F` is
acyclic. -/
theorem isAcyclic_edgeFlowToDigraph_finThree_of_ne_zero
    {F : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart}
    (hF : F ∈ (⊤ : SimpleGraph (Fin 3)).edgeFlowSpace)
    (hne : ∀ d : (⊤ : SimpleGraph (Fin 3)).Dart, F d ≠ 0)
    (hle : ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic F‖ ^ 2 ≤ 1 / 3 * ‖F‖ ^ 2) :
    (edgeFlowToDigraph (⊤ : SimpleGraph (Fin 3)) F).IsAcyclic := by
  have hle_dig : edgeFlowToDigraph (⊤ : SimpleGraph (Fin 3)) F ≤
      edgeFlowToStrictDigraph (⊤ : SimpleGraph (Fin 3)) F := by
    intro i j hij
    rw [edgeFlowToDigraph_adj] at hij
    rw [edgeFlowToStrictDigraph_adj]
    rcases hij with ⟨hji, hnonneg⟩
    exact ⟨hji, lt_of_le_of_ne hnonneg (Ne.symm (hne ⟨(j, i), hji⟩))⟩
  exact (isAcyclic_edgeFlowToStrictDigraph_finThree_of_norm_sq_le hF hle).anti hle_dig

/-- Counterexample showing that if ties (`F d = 0`) are allowed under the non-strict orientation
`0 ≤ F(j, i)`, `‖F_c‖^2 ≤ (1/3) ‖F‖^2` does not prevent cycles (`F = 0` gives 2-cycles and
3-cycles). -/
theorem exists_finThree_not_isAcyclic_edgeFlowToDigraph_of_zero_dart :
    ∃ F ∈ (⊤ : SimpleGraph (Fin 3)).edgeFlowSpace,
      ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic F‖ ^ 2 ≤ 1 / 3 * ‖F‖ ^ 2 ∧
      ¬ (edgeFlowToDigraph (⊤ : SimpleGraph (Fin 3)) F).IsAcyclic := by
  refine ⟨0, (⊤ : SimpleGraph (Fin 3)).edgeFlowSpace.zero_mem, ?_, ?_⟩
  · have hmem : (0 : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart) ∈
        (⊤ : SimpleGraph (Fin 3)).edgeFlowSpace := (⊤ : SimpleGraph (Fin 3)).edgeFlowSpace.zero_mem
    rw [norm_sq_edgeFlowCyclic_finThree_eq hmem]
    simp
  · intro hacyc
    have h01 : (edgeFlowToDigraph (⊤ : SimpleGraph (Fin 3)) 0).Adj 0 1 := by
      rw [edgeFlowToDigraph_adj]
      exact ⟨by decide, by simp⟩
    have h10 : (edgeFlowToDigraph (⊤ : SimpleGraph (Fin 3)) 0).Adj 1 0 := by
      rw [edgeFlowToDigraph_adj]
      exact ⟨by decide, by simp⟩
    exact hacyc.not_transGen_symm (Relation.TransGen.single h01) (Relation.TransGen.single h10)

end TriangleTransitivity

end SimpleGraph
