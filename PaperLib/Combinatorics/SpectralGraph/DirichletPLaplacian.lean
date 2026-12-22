/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphCurvature.BakryEmery
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial $p$-Laplacian, Dirichlet Eigenvalues, and Cheeger Constants on Finite Graphs

This module develops the Dirichlet spectral theory of the combinatorial $p$-Laplacian on finite
simple graphs with pendant-vertex Dirichlet boundary (`SimpleGraph.IsPendant`), building on
`SimpleGraph.nonPendantSet`, `SimpleGraph.pLaplacian`, `SimpleGraph.normLapMatrix`, and
`SimpleGraph.edgeCutCount`:

1. **Dirichlet boundary, interior, and function space**: `SimpleGraph.dirichletBoundary`
   (pendant vertices), `SimpleGraph.dirichletInterior` (non-pendant vertices), degree and
   handshaking identities, isomorphism invariance, and the linear subspace
   `SimpleGraph.dirichletSpace` of functions vanishing on the boundary.
2. **$p$-Dirichlet energy, vertex $p$-norm, and $p$-Rayleigh quotient**: `SimpleGraph.pEdgeEnergy`,
   `SimpleGraph.pVertexNormPow`, `SimpleGraph.pRayleigh`, `SimpleGraph.dirichletPRayleigh`, and
   `SimpleGraph.normDirichletPRayleigh`, together with half-sum identities, absolute-value
   contraction, subgraph monotonicity, edge-cut indicator evaluations, and isomorphism invariance.
3. **Combinatorial $p$-Laplacian, normalized Laplacian, eigenpairs, and Cheeger inequality**:
   `SimpleGraph.combPLaplacian` (matching `- G.pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p`),
   bilinear and diagonal Green's formulas, `SimpleGraph.normLaplacianOp` bridged to
   `SimpleGraph.normLapMatrix`, `SimpleGraph.IsDirichletPEigenpair`, variational first
   eigenvalues `SimpleGraph.firstDirichletPEigenvalue`, `SimpleGraph.dirichletPEigenvalue`,
   `SimpleGraph.normDirichletEigenvalue`, the Dirichlet Cheeger constant
   `SimpleGraph.dirichletCheeger`, existence of Cheeger minimizers, and the Cheeger upper bound
   `λ_{1,p}(G) ≤ h_D(G)`.
4. **Sharp witness on `pathGraph 3`**: explicit evaluation showing non-vacuity and sharpness of
   `dirichletPEigenvalue_le_dirichletCheeger`.

## Main declarations

- `SimpleGraph.dirichletBoundary`, `SimpleGraph.dirichletInterior`,
  `SimpleGraph.two_le_degree_of_mem_dirichletInterior`,
  `SimpleGraph.two_mul_card_edgeFinset_sub_boundary`, `SimpleGraph.dirichletSpace`,
  `SimpleGraph.indicator_mem_dirichletSpace_of_subset`.
- `SimpleGraph.pEdgeEnergy`, `SimpleGraph.pEdgeEnergy_eq_half_sum`,
  `SimpleGraph.pEdgeEnergy_abs_le`, `SimpleGraph.pEdgeEnergy_two_eq_dotProduct_lapMatrix`,
  `SimpleGraph.pEdgeEnergy_indicator_eq_edgeCutCount`, `SimpleGraph.pEdgeEnergy_mono_of_le`,
  `SimpleGraph.pEdgeEnergy_lt_of_le_of_adj_ne`, `SimpleGraph.pVertexNormPow`,
  `SimpleGraph.pRayleigh`, `SimpleGraph.dirichletPRayleigh`, `SimpleGraph.normDirichletPRayleigh`.
- `SimpleGraph.combPLaplacian`, `SimpleGraph.combPLaplacian_eq_neg_pLaplacian`,
  `SimpleGraph.sum_mul_combPLaplacian_eq`, `SimpleGraph.sum_mul_combPLaplacian_eq_pEdgeEnergy`,
  `SimpleGraph.normLaplacianOp`, `SimpleGraph.normLaplacianOp_eq_mulVec_normLapMatrix`,
  `SimpleGraph.IsDirichletPEigenpair`, `SimpleGraph.IsDirichletPEigenpair.pRayleigh_eq`,
  `SimpleGraph.firstDirichletPEigenvalue`, `SimpleGraph.dirichletPEigenvalue`,
  `SimpleGraph.normDirichletEigenvalue`, `SimpleGraph.dirichletCheeger`,
  `SimpleGraph.exists_dirichletCheeger_minimizer`,
  `SimpleGraph.dirichletPEigenvalue_le_dirichletCheeger`.

## References

* Wankai He, Chengjie Yu, *Faber-Krahn inequalities for first Dirichlet eigenvalues of
  combinatorial $p$-Laplacian on graphs with boundary*, arXiv:2603.20814 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Finset Matrix

namespace SimpleGraph

/-! ### 1. Dirichlet Boundary, Interior, and Function Space -/

section BoundaryAndSpace

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The Dirichlet boundary of a finite simple graph `G`, consisting of its pendant vertices
(vertices of degree `1`). -/
@[expose]
def dirichletBoundary (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter G.IsPendant

/-- The Dirichlet interior of a finite simple graph `G`, consisting of its non-pendant
vertices. -/
@[expose]
def dirichletInterior (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ ¬ G.IsPendant v

/-- Definitional expansion of `SimpleGraph.dirichletBoundary`. -/
theorem dirichletBoundary_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.dirichletBoundary = Finset.univ.filter G.IsPendant := rfl

/-- Definitional expansion of `SimpleGraph.dirichletInterior`. -/
theorem dirichletInterior_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.dirichletInterior = Finset.univ.filter fun v ↦ ¬ G.IsPendant v := rfl

@[simp, grind =]
theorem mem_dirichletBoundary_iff {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ G.dirichletBoundary ↔ G.IsPendant v := by
  simp [dirichletBoundary_def]

@[simp, grind =]
theorem mem_dirichletInterior_iff {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ G.dirichletInterior ↔ ¬ G.IsPendant v := by
  simp [dirichletInterior_def]

/-- Membership in `G.dirichletInterior` agrees with membership in `G.nonPendantSet`. -/
theorem mem_dirichletInterior_iff_mem_nonPendantSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : v ∈ G.dirichletInterior ↔ v ∈ G.nonPendantSet := by
  simp

/-- The Dirichlet boundary and interior are disjoint. -/
theorem disjoint_dirichletBoundary_dirichletInterior (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint G.dirichletBoundary G.dirichletInterior := by
  rw [Finset.disjoint_left]
  intro v hvB hvI
  exact (mem_dirichletInterior_iff.mp hvI) (mem_dirichletBoundary_iff.mp hvB)

/-- The Dirichlet boundary and interior partition the vertex set `Finset.univ`. -/
theorem dirichletBoundary_union_dirichletInterior [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.dirichletBoundary ∪ G.dirichletInterior = Finset.univ := by
  ext v
  simp [em]

/-- Cardinality partition `|∂G| + |int G| = |V|`. -/
theorem card_dirichletBoundary_add_card_dirichletInterior (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.dirichletBoundary.card + G.dirichletInterior.card = Fintype.card V := by
  rw [dirichletBoundary_def, dirichletInterior_def,
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := G.IsPendant),
    Finset.card_univ]

/-- In a connected graph on at least `2` vertices, every interior vertex has degree at least `2`. -/
theorem two_le_degree_of_mem_dirichletInterior {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (h2 : 2 ≤ Fintype.card V) {v : V} (hv : v ∈ G.dirichletInterior) :
    2 ≤ G.degree v := by
  have hne0 : G.degree v ≠ 0 := by
    intro h0
    classical
    have hsub : (Finset.univ : Finset V) ⊆ {v} := fun w _ ↦ by
      rw [Finset.mem_singleton]
      obtain ⟨p⟩ := hConn v w
      cases p with
      | nil => rfl
      | @cons _ u _ hadj _ =>
        have hpos : 0 < G.degree v := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr hadj⟩
        omega
    have hcard : Fintype.card V ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  have hne1 : G.degree v ≠ 1 := by
    rw [mem_dirichletInterior_iff, isPendant_iff] at hv
    exact hv
  omega

/-- Interior degree-sum identity `∑ x ∈ G.dirichletInterior, G.degree x = 2 * |E(G)| - |∂G|`. -/
theorem two_mul_card_edgeFinset_sub_boundary (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x ∈ G.dirichletInterior, G.degree x = 2 * G.edgeFinset.card - G.dirichletBoundary.card := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) G.IsPendant
    (fun x ↦ G.degree x)
  have hB : ∑ x ∈ G.dirichletBoundary, G.degree x = G.dirichletBoundary.card := by
    calc ∑ x ∈ G.dirichletBoundary, G.degree x
        = ∑ _x ∈ G.dirichletBoundary, 1 :=
          Finset.sum_congr rfl fun x hx ↦ isPendant_iff.mp (mem_dirichletBoundary_iff.mp hx)
      _ = G.dirichletBoundary.card := by simp
  rw [← dirichletBoundary_def, ← dirichletInterior_def, hB, hsum] at hsplit
  omega

/-- Graph isomorphisms preserve Dirichlet boundary membership. -/
theorem Iso.mem_dirichletBoundary_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    e v ∈ H.dirichletBoundary ↔ v ∈ G.dirichletBoundary := by
  simp

/-- Graph isomorphisms preserve Dirichlet interior membership. -/
theorem Iso.mem_dirichletInterior_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    e v ∈ H.dirichletInterior ↔ v ∈ G.dirichletInterior := by
  simp

/-- Graph isomorphisms preserve the cardinality of `dirichletBoundary`. -/
theorem Iso.card_dirichletBoundary_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.dirichletBoundary.card = H.dirichletBoundary.card := by
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    exact (e.mem_dirichletBoundary_iff v).mpr hv
  · intro _ _ _ _ h
    exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simpa [e.mem_dirichletBoundary_iff] using hw

/-- Graph isomorphisms preserve the cardinality of `dirichletInterior`. -/
theorem Iso.card_dirichletInterior_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.dirichletInterior.card = H.dirichletInterior.card := by
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    exact (e.mem_dirichletInterior_iff v).mpr hv
  · intro _ _ _ _ h
    exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simpa [e.mem_dirichletInterior_iff] using hw

/-- The real vector space of functions `V → ℝ` vanishing on `G.dirichletBoundary`. -/
@[expose]
def dirichletSpace (G : SimpleGraph V) [DecidableRel G.Adj] : Submodule ℝ (V → ℝ) where
  carrier := {f : V → ℝ | ∀ x ∈ G.dirichletBoundary, f x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' _ _ := rfl
  smul_mem' c f hf x hx := by simp [hf x hx]

/-- Underlying set of `SimpleGraph.dirichletSpace`. -/
theorem coe_dirichletSpace (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.dirichletSpace : Set (V → ℝ)) = {f : V → ℝ | ∀ x ∈ G.dirichletBoundary, f x = 0} :=
  rfl

@[simp, grind =]
theorem mem_dirichletSpace_iff {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℝ} :
    f ∈ G.dirichletSpace ↔ ∀ x ∈ G.dirichletBoundary, f x = 0 :=
  Iff.rfl

/-- Pointwise absolute value preserves membership in `G.dirichletSpace`. -/
theorem abs_mem_dirichletSpace {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℝ}
    (hf : f ∈ G.dirichletSpace) : (fun x ↦ |f x|) ∈ G.dirichletSpace := by
  intro x hx
  simp [hf x hx]

/-- The indicator function `Set.indicator (U : Set V) 1` of any interior subset
`U ⊆ G.dirichletInterior` lies in `G.dirichletSpace`. -/
theorem indicator_mem_dirichletSpace_of_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} (hU : U ⊆ G.dirichletInterior) :
    Set.indicator (U : Set V) (1 : V → ℝ) ∈ G.dirichletSpace := by
  intro x hx
  have hxnot : x ∉ (U : Set V) := fun hxU ↦
    (Finset.disjoint_left.mp (disjoint_dirichletBoundary_dirichletInterior G) hx) (hU hxU)
  simp [Set.indicator_of_notMem hxnot]

/-- The `if`-indicator function `fun x ↦ if x ∈ U then 1 else 0` of any interior subset
`U ⊆ G.dirichletInterior` lies in `G.dirichletSpace`. -/
theorem ite_mem_dirichletSpace_of_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] {U : Finset V} (hU : U ⊆ G.dirichletInterior) :
    (fun x ↦ if x ∈ U then (1 : ℝ) else 0) ∈ G.dirichletSpace := by
  intro x hx
  have hxnot : x ∉ U := fun hxU ↦
    (Finset.disjoint_left.mp (disjoint_dirichletBoundary_dirichletInterior G) hx) (hU hxU)
  simp [hxnot]

end BoundaryAndSpace

/-! ### 2. $p$-Dirichlet Energy, Vertex $p$-Norm, and $p$-Rayleigh Quotient -/

section EnergyAndRayleigh

variable {V W : Type*} [Fintype V] [Fintype W]

private lemma sum_neighborFinset_eq_two_mul_sum_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : Sym2 V → ℝ) :
    ∑ x : V, ∑ y ∈ G.neighborFinset x, g s(x, y) = 2 * ∑ e ∈ G.edgeFinset, g e := by
  classical
  have hnb : ∑ x : V, ∑ y ∈ G.neighborFinset x, g s(x, y) =
      ∑ x : V, ∑ y : V, (if G.Adj x y then g s(x, y) else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hflt : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by
      ext y; simp [mem_neighborFinset]
    rw [hflt, Finset.sum_filter]
  have hdart :
      ∑ x : V, ∑ y : V, (if G.Adj x y then g s(x, y) else 0) = ∑ d : G.Dart, g d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (d : G.Dart) _ ↦ (d.fst, d.snd)) ?_ ?_ ?_ ?_
    · intro d _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩
    · intro d₁ _ d₂ _ h
      ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro p hp
      exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
    · intro d _
      rfl
  rw [hnb, hdart, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
    (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g d.edge
      = ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g e :=
        Finset.sum_congr rfl fun d hd ↦ congrArg g (Finset.mem_filter.mp hd).2
    _ = #(Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)) • g e := Finset.sum_const _
    _ = 2 * g e := by
        rw [G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), nsmul_eq_mul, Nat.cast_ofNat]

/-- The $p$-Dirichlet edge energy `∑_{e = {x, y} ∈ E(G)} |f x - f y|^p` of `f : V → ℝ`. -/
@[expose]
noncomputable def pEdgeEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (f : V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun x y ↦ |f x - f y| ^ p, fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩ e

/-- Definitional expansion of `SimpleGraph.pEdgeEnergy`. -/
theorem pEdgeEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (f : V → ℝ) :
    G.pEdgeEnergy p f =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y ↦ |f x - f y| ^ p, fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩ e :=
  rfl

/-- The $p$-Dirichlet edge energy is always nonnegative. -/
theorem pEdgeEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (f : V → ℝ) :
    0 ≤ G.pEdgeEnergy p f := by
  rw [pEdgeEnergy_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => exact Real.rpow_nonneg (abs_nonneg _) p

/-- Half-sum identity `G.pEdgeEnergy p f = (1 / 2) * ∑ x, ∑ y ~ x, |f x - f y|^p`. -/
theorem pEdgeEnergy_eq_half_sum (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (f : V → ℝ) :
    G.pEdgeEnergy p f =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, |f x - f y| ^ p := by
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y ↦ |f x - f y| ^ p, fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩
  have h := G.sum_neighborFinset_eq_two_mul_sum_edgeFinset g
  have hg : ∑ x : V, ∑ y ∈ G.neighborFinset x, g s(x, y) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, |f x - f y| ^ p := rfl
  rw [hg, ← pEdgeEnergy_def] at h
  linarith

@[simp, grind =]
theorem pEdgeEnergy_smul (G : SimpleGraph V) [DecidableRel G.Adj] (p c : ℝ) (f : V → ℝ) :
    G.pEdgeEnergy p (c • f) = |c| ^ p * G.pEdgeEnergy p f := by
  rw [pEdgeEnergy_eq_half_sum, pEdgeEnergy_eq_half_sum, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  exact Real.mul_rpow (abs_nonneg c) (abs_nonneg _)

/-- Contraction of the $p$-Dirichlet edge energy under taking pointwise absolute values
(`0 ≤ p`). -/
theorem pEdgeEnergy_abs_le (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ} (hp : 0 ≤ p)
    (f : V → ℝ) : G.pEdgeEnergy p (fun x ↦ |f x|) ≤ G.pEdgeEnergy p f := by
  rw [pEdgeEnergy_def, pEdgeEnergy_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.lift_mk]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) hp

/-- For `p = 2`, `G.pEdgeEnergy 2 f` equals the combinatorial Laplacian quadratic form. -/
theorem pEdgeEnergy_two_eq_dotProduct_lapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) :
    G.pEdgeEnergy 2 f = dotProduct f (G.lapMatrix ℝ *ᵥ f) := by
  rw [pEdgeEnergy_def, G.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset f]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.lift_mk, Real.rpow_two, sq_abs]

/-- For `0 < p`, the $p$-Dirichlet edge energy of the indicator of `U : Finset V` equals
`(G.edgeCutCount U : ℝ)`. -/
theorem pEdgeEnergy_indicator_eq_edgeCutCount [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) (U : Finset V) :
    G.pEdgeEnergy p (fun x ↦ if x ∈ U then 1 else 0) = (G.edgeCutCount U : ℝ) := by
  rw [pEdgeEnergy_eq_half_sum]
  have hnb :
      ∑ x : V, ∑ y ∈ G.neighborFinset x,
          |(if x ∈ U then (1 : ℝ) else 0) - (if y ∈ U then 1 else 0)| ^ p =
        ∑ x : V, ∑ y : V,
          (if G.Adj x y then
            |(if x ∈ U then (1 : ℝ) else 0) - (if y ∈ U then 1 else 0)| ^ p else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hflt : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by
      ext y; simp [mem_neighborFinset]
    rw [hflt, Finset.sum_filter]
  have hsplit :
      (∑ x : V, ∑ y : V,
          if G.Adj x y then
            |(if x ∈ U then (1 : ℝ) else 0) - (if y ∈ U then 1 else 0)| ^ p else 0) =
        (∑ x : V, ∑ y : V, if x ∈ U ∧ y ∉ U ∧ G.Adj x y then (1 : ℝ) else 0) +
        (∑ x : V, ∑ y : V, if x ∉ U ∧ y ∈ U ∧ G.Adj x y then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : G.Adj x y <;> by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
      simp [hadj, hx, hy, Real.zero_rpow hp.ne']
  have hc1 :
      (∑ x : V, ∑ y : V, if x ∈ U ∧ y ∉ U ∧ G.Adj x y then (1 : ℝ) else 0) =
        (G.edgeCutCount U : ℝ) := by
    rw [G.edgeCutCount_eq_card_filter, ← Fintype.sum_prod_type', ← Finset.sum_filter]
    simp
  have hc2 :
      (∑ x : V, ∑ y : V, if x ∉ U ∧ y ∈ U ∧ G.Adj x y then (1 : ℝ) else 0) =
        (G.edgeCutCount U : ℝ) := by
    rw [← G.edgeCutCount_compl, G.edgeCutCount_eq_card_filter, ← Fintype.sum_prod_type',
      ← Finset.sum_filter]
    simp [Finset.mem_compl]
  rw [hnb, hsplit, hc1, hc2]
  ring

/-- Subgraph monotonicity of $p$-Dirichlet edge energy (`H ≤ G`). -/
theorem pEdgeEnergy_mono_of_le {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (p : ℝ) (f : V → ℝ) : H.pEdgeEnergy p f ≤ G.pEdgeEnergy p f := by
  rw [pEdgeEnergy_def, pEdgeEnergy_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y => exact mem_edgeFinset.mpr (hHG (mem_edgeFinset.mp he))
  · intro e _ _
    induction e using Sym2.ind with
    | _ x y => exact Real.rpow_nonneg (abs_nonneg _) p

/-- Strict decrease of $p$-Dirichlet edge energy on deleting an edge `{u, v}` where `f u ≠ f v`. -/
theorem pEdgeEnergy_lt_of_le_of_adj_ne {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hHG : H ≤ G) (p : ℝ) {f : V → ℝ} {u v : V}
    (hadjG : G.Adj u v) (hadjH : ¬ H.Adj u v) (hne : f u ≠ f v) :
    H.pEdgeEnergy p f < G.pEdgeEnergy p f := by
  classical
  rw [pEdgeEnergy_def, pEdgeEnergy_def]
  have hsub : H.edgeFinset ⊆ G.edgeFinset := fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y => exact mem_edgeFinset.mpr (hHG (mem_edgeFinset.mp he))
  have heG : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr hadjG
  have heH : s(u, v) ∉ H.edgeFinset := fun h ↦ hadjH (mem_edgeFinset.mp h)
  let w : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y ↦ |f x - f y| ^ p, fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩
  have hpos : 0 < w s(u, v) := by
    simp only [w, Sym2.lift_mk]
    exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) p
  have hadd : (∑ e ∈ H.edgeFinset, w e) + w s(u, v) ≤ ∑ e ∈ G.edgeFinset, w e := by
    rw [add_comm, ← Finset.sum_insert heH]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset heG hsub) ?_
    intro e _ _
    induction e using Sym2.ind with
    | _ x y => exact Real.rpow_nonneg (abs_nonneg _) p
  change ∑ e ∈ H.edgeFinset, w e < ∑ e ∈ G.edgeFinset, w e
  linarith

/-- The weighted vertex $p$-norm power `∑ x : V, μ x * |f x|^p`. -/
@[expose]
noncomputable def pVertexNormPow (μ : V → ℝ) (p : ℝ) (f : V → ℝ) : ℝ :=
  ∑ x : V, μ x * |f x| ^ p

/-- Definitional expansion of `SimpleGraph.pVertexNormPow`. -/
theorem pVertexNormPow_def (μ : V → ℝ) (p : ℝ) (f : V → ℝ) :
    pVertexNormPow μ p f = ∑ x : V, μ x * |f x| ^ p := rfl

/-- Nonnegativity of `pVertexNormPow` under nonnegative vertex weights. -/
theorem pVertexNormPow_nonneg {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (p : ℝ) (f : V → ℝ) :
    0 ≤ pVertexNormPow μ p f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (Real.rpow_nonneg (abs_nonneg _) p)

/-- For `p ≠ 0` and `f ∈ G.dirichletSpace`, `pVertexNormPow μ p f` restricts to
`G.dirichletInterior`. -/
theorem pVertexNormPow_eq_sum_dirichletInterior {G : SimpleGraph V} [DecidableRel G.Adj]
    (μ : V → ℝ) {p : ℝ} (hp : p ≠ 0) {f : V → ℝ} (hf : f ∈ G.dirichletSpace) :
    pVertexNormPow μ p f = ∑ x ∈ G.dirichletInterior, μ x * |f x| ^ p := by
  classical
  rw [pVertexNormPow_def, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
    G.IsPendant (fun x ↦ μ x * |f x| ^ p)]
  have hB : ∑ x ∈ Finset.univ.filter G.IsPendant, μ x * |f x| ^ p = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hfx : f x = 0 := hf x (mem_dirichletBoundary_iff.mpr (Finset.mem_filter.mp hx).2)
    simp [hfx, Real.zero_rpow hp]
  rw [hB, zero_add, ← dirichletInterior_def]

/-- Strict positivity of `pVertexNormPow μ p f` for `p ≠ 0`, `f ∈ G.dirichletSpace`, `f ≠ 0`,
and strictly positive interior weights. -/
theorem pVertexNormPow_pos_of_mem_dirichletSpace {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ : V → ℝ} (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) {p : ℝ} (hp : p ≠ 0)
    {f : V → ℝ} (hf_mem : f ∈ G.dirichletSpace) (hf_ne : f ≠ 0) :
    0 < pVertexNormPow μ p f := by
  rw [pVertexNormPow_eq_sum_dirichletInterior μ hp hf_mem]
  have hne : ∃ x : V, f x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf_ne (funext h)
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_int : x₀ ∈ G.dirichletInterior := by
    rw [mem_dirichletInterior_iff]
    intro hxB
    exact hx₀ (hf_mem x₀ (mem_dirichletBoundary_iff.mpr hxB))
  refine Finset.sum_pos' ?_ ⟨x₀, hx₀_int, ?_⟩
  · intro x hx
    exact mul_nonneg (hμ x hx).le (Real.rpow_nonneg (abs_nonneg _) p)
  · exact mul_pos (hμ x₀ hx₀_int) (Real.rpow_pos_of_pos (abs_pos.mpr hx₀) p)

@[simp, grind =]
theorem pVertexNormPow_smul (μ : V → ℝ) (p c : ℝ) (f : V → ℝ) :
    pVertexNormPow μ p (c • f) = |c| ^ p * pVertexNormPow μ p f := by
  rw [pVertexNormPow_def, pVertexNormPow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  rw [Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  ring

/-- Taking pointwise absolute value leaves `pVertexNormPow` unchanged. -/
theorem pVertexNormPow_abs (μ : V → ℝ) (p : ℝ) (f : V → ℝ) :
    pVertexNormPow μ p (fun x ↦ |f x|) = pVertexNormPow μ p f := by
  simp [pVertexNormPow_def]

/-- For `0 < p`, `pVertexNormPow μ p` of the indicator of `U : Finset V` is `∑ x ∈ U, μ x`. -/
theorem pVertexNormPow_indicator [DecidableEq V] (μ : V → ℝ) {p : ℝ} (hp : 0 < p)
    (U : Finset V) :
    pVertexNormPow μ p (fun x ↦ if x ∈ U then 1 else 0) = ∑ x ∈ U, μ x := by
  rw [pVertexNormPow_def, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ U)
    (fun x ↦ μ x * |(if x ∈ U then (1 : ℝ) else 0)| ^ p)]
  have hU : ∑ x ∈ Finset.univ.filter (· ∈ U), μ x * |(if x ∈ U then (1 : ℝ) else 0)| ^ p =
      ∑ x ∈ U, μ x := by
    have hflt : Finset.univ.filter (· ∈ U) = U := by ext x; simp
    rw [hflt]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [hx]
  have hUc : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ U),
      μ x * |(if x ∈ U then (1 : ℝ) else 0)| ^ p = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnx : x ∉ U := (Finset.mem_filter.mp hx).2
    simp [hnx, Real.zero_rpow hp.ne']
  rw [hU, hUc, add_zero]

/-- The weighted $p$-Rayleigh quotient `G.pEdgeEnergy p f / pVertexNormPow μ p f`. -/
@[expose]
noncomputable def pRayleigh (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℝ) (p : ℝ)
    (f : V → ℝ) : ℝ :=
  G.pEdgeEnergy p f / pVertexNormPow μ p f

/-- Definitional expansion of `SimpleGraph.pRayleigh`. -/
theorem pRayleigh_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℝ) (p : ℝ) (f : V → ℝ) :
    G.pRayleigh μ p f = G.pEdgeEnergy p f / pVertexNormPow μ p f := rfl

/-- Nonnegativity of `pRayleigh` under nonnegative vertex weights. -/
theorem pRayleigh_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {μ : V → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : ℝ) (f : V → ℝ) : 0 ≤ G.pRayleigh μ p f :=
  div_nonneg (G.pEdgeEnergy_nonneg p f) (pVertexNormPow_nonneg hμ p f)

/-- Scale invariance of `pRayleigh` under nonzero scalar multiplication. -/
theorem pRayleigh_smul (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℝ) (p : ℝ)
    {c : ℝ} (hc : c ≠ 0) (f : V → ℝ) : G.pRayleigh μ p (c • f) = G.pRayleigh μ p f := by
  rw [pRayleigh_def, pRayleigh_def, pEdgeEnergy_smul, pVertexNormPow_smul]
  have hpos : |c| ^ p ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hc) p).ne'
  field_simp [hpos]

/-- Taking pointwise absolute values does not increase `pRayleigh` (`0 ≤ p`, nonnegative `μ`). -/
theorem pRayleigh_abs_le (G : SimpleGraph V) [DecidableRel G.Adj] {μ : V → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) {p : ℝ} (hp : 0 ≤ p) (f : V → ℝ) :
    G.pRayleigh μ p (fun x ↦ |f x|) ≤ G.pRayleigh μ p f := by
  rw [pRayleigh_def, pRayleigh_def, pVertexNormPow_abs]
  exact div_le_div_of_nonneg_right (G.pEdgeEnergy_abs_le hp f) (pVertexNormPow_nonneg hμ p f)

/-- The unweighted combinatorial Dirichlet $p$-Rayleigh quotient (`μ ≡ 1`). -/
@[expose]
noncomputable def dirichletPRayleigh (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (f : V → ℝ) : ℝ :=
  G.pRayleigh (fun _ ↦ 1) p f

/-- Definitional expansion of `SimpleGraph.dirichletPRayleigh`. -/
theorem dirichletPRayleigh_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (f : V → ℝ) :
    G.dirichletPRayleigh p f = G.pRayleigh (fun _ ↦ 1) p f := rfl

/-- The degree-weighted normalized Dirichlet $p$-Rayleigh quotient (`μ = G.degree`). -/
@[expose]
noncomputable def normDirichletPRayleigh (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (f : V → ℝ) : ℝ :=
  G.pRayleigh (fun v ↦ (G.degree v : ℝ)) p f

/-- Definitional expansion of `SimpleGraph.normDirichletPRayleigh`. -/
theorem normDirichletPRayleigh_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (f : V → ℝ) :
    G.normDirichletPRayleigh p f = G.pRayleigh (fun v ↦ (G.degree v : ℝ)) p f := rfl

/-- Isomorphism invariance of `SimpleGraph.pEdgeEnergy`. -/
theorem Iso.pEdgeEnergy_comp {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (p : ℝ) (f : W → ℝ) :
    G.pEdgeEnergy p (f ∘ e) = H.pEdgeEnergy p f := by
  rw [pEdgeEnergy_eq_half_sum, pEdgeEnergy_eq_half_sum]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_
  refine Finset.sum_bij (fun y _ ↦ e y) ?_ ?_ ?_ ?_
  · intro y hy
    exact (mem_neighborFinset H (e x) (e y)).mpr (e.map_rel_iff.mpr
      ((mem_neighborFinset G x y).mp hy))
  · intro _ _ _ _ h
    exact e.injective h
  · intro w hw
    refine ⟨e.symm w, (mem_neighborFinset G x (e.symm w)).mpr ?_, e.apply_symm_apply w⟩
    have := (mem_neighborFinset H (e x) w).mp hw
    rwa [← e.apply_symm_apply w, e.map_rel_iff] at this
  · intro y _
    rfl

/-- Isomorphism invariance of `SimpleGraph.pVertexNormPow`. -/
theorem Iso.pVertexNormPow_comp (e : V ≃ W) (μ : W → ℝ) (p : ℝ) (f : W → ℝ) :
    pVertexNormPow (μ ∘ e) p (f ∘ e) = pVertexNormPow μ p f :=
  Equiv.sum_comp e fun w ↦ μ w * |f w| ^ p

/-- Isomorphism invariance of `SimpleGraph.pRayleigh`. -/
theorem Iso.pRayleigh_comp {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (μ : W → ℝ) (p : ℝ) (f : W → ℝ) :
    G.pRayleigh (μ ∘ e) p (f ∘ e) = H.pRayleigh μ p f := by
  have hN : pVertexNormPow (μ ∘ e) p (f ∘ e) = pVertexNormPow μ p f :=
    Iso.pVertexNormPow_comp e.toEquiv μ p f
  rw [pRayleigh_def, pRayleigh_def, e.pEdgeEnergy_comp, hN]

/-- Isomorphism invariance of `SimpleGraph.dirichletPRayleigh`. -/
theorem Iso.dirichletPRayleigh_comp {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (p : ℝ) (f : W → ℝ) :
    G.dirichletPRayleigh p (f ∘ e) = H.dirichletPRayleigh p f := by
  rw [dirichletPRayleigh_def, dirichletPRayleigh_def]
  exact e.pRayleigh_comp (fun _ ↦ 1) p f

/-- Isomorphism invariance of `SimpleGraph.normDirichletPRayleigh`. -/
theorem Iso.normDirichletPRayleigh_comp {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (p : ℝ) (f : W → ℝ) :
    G.normDirichletPRayleigh p (f ∘ e) = H.normDirichletPRayleigh p f := by
  have hdeg : (fun w ↦ (H.degree w : ℝ)) ∘ e = fun v ↦ (G.degree v : ℝ) := by
    ext v; simp [e.degree_eq]
  have h := e.pRayleigh_comp (fun w ↦ (H.degree w : ℝ)) p f
  rwa [hdeg] at h

end EnergyAndRayleigh

/-! ### 3. Combinatorial $p$-Laplacian, Eigenpairs, First Eigenvalue, and Cheeger Constant -/

section PLaplacianAndSpectrum

variable {V W : Type*}

/-- The combinatorial $p$-Laplacian `(Δ_p f)(x) = ∑_{y ~ x} |f x - f y|^{p - 2} (f x - f y)`
with positive-definite sign convention `(Δ_2 f = L f)`. -/
@[expose]
noncomputable def combPLaplacian (G : SimpleGraph V) [G.LocallyFinite] (p : ℝ)
    (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, |f x - f y| ^ (p - 2) * (f x - f y)

/-- Definitional expansion of `SimpleGraph.combPLaplacian`. -/
theorem combPLaplacian_def (G : SimpleGraph V) [G.LocallyFinite] (p : ℝ)
    (f : V → ℝ) (x : V) :
    G.combPLaplacian p f x =
      ∑ y ∈ G.neighborFinset x, |f x - f y| ^ (p - 2) * (f x - f y) := rfl

@[simp]
theorem combPLaplacian_const (G : SimpleGraph V) [G.LocallyFinite] (p c : ℝ) (x : V) :
    G.combPLaplacian p (fun _ ↦ c) x = 0 := by
  simp [combPLaplacian_def]

/-- Sign bridge to `BakryEmery`'s `SimpleGraph.pLaplacian`:
`G.combPLaplacian p f x = - G.pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p f x`. -/
theorem combPLaplacian_eq_neg_pLaplacian (G : SimpleGraph V) [G.LocallyFinite] (p : ℝ)
    (f : V → ℝ) (x : V) :
    G.combPLaplacian p f x = - G.pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p f x := by
  rw [combPLaplacian_def, G.pLaplacian_unit, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [abs_sub_comm (f y) (f x)]
  ring

/-- For `p = 2` on a finite graph, `G.combPLaplacian 2 f` agrees with `G.lapMatrix ℝ *ᵥ f`. -/
theorem combPLaplacian_two_eq_lapMatrix_mulVec [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (x : V) :
    G.combPLaplacian 2 f x = (G.lapMatrix ℝ *ᵥ f) x := by
  rw [combPLaplacian_def, G.lapMatrix_mulVec_apply']
  simp

/-- Homogeneity of `SimpleGraph.combPLaplacian` under scalar multiplication. -/
theorem combPLaplacian_smul (G : SimpleGraph V) [G.LocallyFinite] (p c : ℝ) (f : V → ℝ)
    (x : V) : G.combPLaplacian p (c • f) x = |c| ^ (p - 2) * c * G.combPLaplacian p f x := by
  rw [combPLaplacian_def, combPLaplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  rw [Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  ring

/-- Bilinear Green's formula relating `combPLaplacian` to an edge sum over `G.edgeFinset`. -/
theorem sum_mul_combPLaplacian_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (f g : V → ℝ) :
    ∑ x : V, g x * G.combPLaplacian p f x =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y ↦ |f x - f y| ^ (p - 2) * (f x - f y) * (g x - g y),
          fun x y ↦ by dsimp only; rw [abs_sub_comm]; ring⟩ e := by
  classical
  let a : V → V → ℝ := fun x y ↦ |f x - f y| ^ (p - 2) * (f x - f y)
  have ha_skew : ∀ x y, a y x = - a x y := fun x y ↦ by
    simp only [a, abs_sub_comm (f y) (f x)]
    ring
  have hL : ∑ x : V, g x * G.combPLaplacian p f x =
      ∑ x : V, ∑ y : V, (if G.Adj x y then g x * a x y else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [combPLaplacian_def, Finset.mul_sum]
    have hflt : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by
      ext y; simp [mem_neighborFinset]
    rw [hflt, Finset.sum_filter]
  have hL_swap : ∑ x : V, g x * G.combPLaplacian p f x =
      - ∑ x : V, ∑ y : V, (if G.Adj x y then g y * a x y else 0) := by
    rw [hL, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [G.adj_comm]
    split_ifs
    · rw [ha_skew]; ring
    · ring
  let hsym : Sym2 V → ℝ := Sym2.lift
    ⟨fun x y ↦ a x y * (g x - g y), fun x y ↦ by dsimp only; rw [ha_skew]; ring⟩
  have hsum2 := G.sum_neighborFinset_eq_two_mul_sum_edgeFinset hsym
  have hnb2 : ∑ x : V, ∑ y ∈ G.neighborFinset x, hsym s(x, y) =
      ∑ x : V, ∑ y : V, (if G.Adj x y then (g x - g y) * a x y else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hflt : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by
      ext y; simp [mem_neighborFinset]
    rw [hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · simp only [hsym, Sym2.lift_mk]; ring
    · rfl
  have hadd : 2 * ∑ x : V, g x * G.combPLaplacian p f x =
      ∑ x : V, ∑ y : V, (if G.Adj x y then (g x - g y) * a x y else 0) := by
    calc 2 * ∑ x : V, g x * G.combPLaplacian p f x
        = (∑ x : V, ∑ y : V, if G.Adj x y then g x * a x y else 0) +
            (∑ x : V, ∑ y : V, if G.Adj x y then g x * a x y else 0) := by
          rw [← hL]; ring
      _ = (∑ x : V, ∑ y : V, if G.Adj x y then g x * a x y else 0) -
            (∑ x : V, ∑ y : V, if G.Adj x y then g y * a x y else 0) := by
          rw [sub_eq_add_neg, ← hL, ← hL_swap]
      _ = ∑ x : V, ∑ y : V, if G.Adj x y then (g x - g y) * a x y else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> ring
  rw [hnb2] at hsum2
  have heq : ∑ e ∈ G.edgeFinset, hsym e = ∑ x : V, g x * G.combPLaplacian p f x := by linarith
  exact heq.symm

/-- Diagonal Green's formula: for `0 < p`,
`∑ x, f x * G.combPLaplacian p f x = G.pEdgeEnergy p f`. -/
theorem sum_mul_combPLaplacian_eq_pEdgeEnergy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) (f : V → ℝ) :
    ∑ x : V, f x * G.combPLaplacian p f x = G.pEdgeEnergy p f := by
  rw [G.sum_mul_combPLaplacian_eq p f f, pEdgeEnergy_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.lift_mk]
    by_cases hxy : f x - f y = 0
    · simp [hxy, Real.zero_rpow hp.ne']
    · have hpos : 0 < |f x - f y| := abs_pos.mpr hxy
      calc |f x - f y| ^ (p - 2) * (f x - f y) * (f x - f y)
          = |f x - f y| ^ (p - 2) * |f x - f y| ^ (2 : ℝ) := by
            rw [mul_assoc, Real.rpow_two, sq_abs, sq]
        _ = |f x - f y| ^ ((p - 2) + 2) := (Real.rpow_add hpos (p - 2) 2).symm
        _ = |f x - f y| ^ p := by ring_nf

/-- The normalized combinatorial Laplacian operator `(Δ̃ f)(x) = (deg_G x)⁻¹ (Δ_2 f)(x)`. -/
@[expose]
noncomputable def normLaplacianOp (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ)
    (x : V) : ℝ :=
  (G.degree x : ℝ)⁻¹ * G.combPLaplacian 2 f x

/-- Definitional expansion of `SimpleGraph.normLaplacianOp`. -/
theorem normLaplacianOp_def (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    G.normLaplacianOp f x = (G.degree x : ℝ)⁻¹ * G.combPLaplacian 2 f x := rfl

/-- Congruence bridge identifying `SimpleGraph.normLaplacianOp` with Fan Chung's normalized
Laplacian matrix `SimpleGraph.normLapMatrix` unconditionally (under the `0⁻¹ = 0` convention). -/
theorem normLaplacianOp_eq_mulVec_normLapMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (x : V) :
    G.normLaplacianOp f x =
      (Real.sqrt (G.degree x))⁻¹ * (G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f)) x := by
  rw [normLaplacianOp_def, G.combPLaplacian_two_eq_lapMatrix_mulVec]
  by_cases hdeg : G.degree x = 0
  · have hcomb : (G.lapMatrix ℝ *ᵥ f) x = 0 := by
      rw [← G.combPLaplacian_two_eq_lapMatrix_mulVec, combPLaplacian_def]
      have hnb : G.neighborFinset x = ∅ := by
        rw [← Finset.card_eq_zero, card_neighborFinset_eq_degree, hdeg]
      simp [hnb]
    simp [hdeg, hcomb]
  · have hpos : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    have hsq : Real.sqrt (G.degree x) * Real.sqrt (G.degree x) = G.degree x :=
      Real.mul_self_sqrt hpos.le
    have hdeg_inv : (G.degree x : ℝ)⁻¹ =
        (Real.sqrt (G.degree x))⁻¹ * (Real.sqrt (G.degree x))⁻¹ := by
      conv_lhs => rw [← hsq, mul_inv]
    have hne : Real.sqrt (G.degree x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hmul : (G.sqrtDegMatrix *ᵥ (G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f))) x =
        (G.lapMatrix ℝ *ᵥ f) x := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        G.sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix]
    rw [sqrtDegMatrix_mulVec_apply] at hmul
    rw [← hmul, hdeg_inv, ← mul_assoc, mul_assoc (Real.sqrt (G.degree x))⁻¹ _ _,
      inv_mul_cancel₀ hne, mul_one]

section EigenAndCheeger

variable [Fintype V] [Fintype W]

/-- `(lam, f)` is a weighted Dirichlet $p$-eigenpair of `G` if `f ∈ G.dirichletSpace`, `f ≠ 0`,
and `G.combPLaplacian p f x = lam * μ x * (|f x|^{p - 2} f x)` at every interior vertex `x`. -/
@[expose]
def IsDirichletPEigenpair (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℝ)
    (p lam : ℝ) (f : V → ℝ) : Prop :=
  f ∈ G.dirichletSpace ∧ f ≠ 0 ∧
    ∀ x ∈ G.dirichletInterior, G.combPLaplacian p f x = lam * μ x * (|f x| ^ (p - 2) * f x)

/-- Definitional expansion of `SimpleGraph.IsDirichletPEigenpair`. -/
theorem isDirichletPEigenpair_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℝ)
    (p lam : ℝ) (f : V → ℝ) :
    G.IsDirichletPEigenpair μ p lam f ↔
      f ∈ G.dirichletSpace ∧ f ≠ 0 ∧
        ∀ x ∈ G.dirichletInterior, G.combPLaplacian p f x = lam * μ x * (|f x| ^ (p - 2) * f x) :=
  Iff.rfl

@[simp, grind =]
theorem isDirichletPEigenpair_iff {G : SimpleGraph V} [DecidableRel G.Adj] {μ : V → ℝ}
    {p lam : ℝ} {f : V → ℝ} :
    G.IsDirichletPEigenpair μ p lam f ↔
      f ∈ G.dirichletSpace ∧ f ≠ 0 ∧
        ∀ x ∈ G.dirichletInterior, G.combPLaplacian p f x = lam * μ x * (|f x| ^ (p - 2) * f x) :=
  Iff.rfl

/-- Any weighted Dirichlet $p$-eigenpair (`0 < p`, positive interior weights) has $p$-Rayleigh
quotient equal to its eigenvalue `lam`. -/
theorem IsDirichletPEigenpair.pRayleigh_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ : V → ℝ} {p lam : ℝ} {f : V → ℝ} (heig : G.IsDirichletPEigenpair μ p lam f)
    (hp : 0 < p) (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) :
    G.pRayleigh μ p f = lam := by
  classical
  obtain ⟨hf_mem, hf_ne, hf_eq⟩ := heig
  have hnorm_pos : 0 < pVertexNormPow μ p f :=
    pVertexNormPow_pos_of_mem_dirichletSpace hμ hp.ne' hf_mem hf_ne
  have hE : G.pEdgeEnergy p f = lam * pVertexNormPow μ p f := by
    rw [← G.sum_mul_combPLaplacian_eq_pEdgeEnergy hp f]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) G.IsPendant
      (fun x ↦ f x * G.combPLaplacian p f x)]
    have hB : ∑ x ∈ Finset.univ.filter G.IsPendant, f x * G.combPLaplacian p f x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hfx := hf_mem x (mem_dirichletBoundary_iff.mpr (Finset.mem_filter.mp hx).2)
      simp [hfx]
    rw [hB, zero_add, ← dirichletInterior_def,
      pVertexNormPow_eq_sum_dirichletInterior μ hp.ne' hf_mem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hf_eq x hx]
    by_cases hfx : f x = 0
    · simp [hfx, Real.zero_rpow hp.ne']
    · have hpos : 0 < |f x| := abs_pos.mpr hfx
      calc f x * (lam * μ x * (|f x| ^ (p - 2) * f x))
          = lam * (μ x * (|f x| ^ (p - 2) * (f x * f x))) := by ring
        _ = lam * (μ x * (|f x| ^ (p - 2) * |f x| ^ (2 : ℝ))) := by
            rw [Real.rpow_two, sq_abs, sq]
        _ = lam * (μ x * |f x| ^ ((p - 2) + 2)) := by
            rw [← Real.rpow_add hpos (p - 2) 2]
        _ = lam * (μ x * |f x| ^ p) := by ring_nf
  rw [pRayleigh_def, hE, mul_div_cancel_right₀ _ hnorm_pos.ne']

/-- Isomorphism invariance of `SimpleGraph.IsDirichletPEigenpair`. -/
theorem IsDirichletPEigenpair.iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (μ : W → ℝ) (p lam : ℝ)
    (f : W → ℝ) :
    G.IsDirichletPEigenpair (μ ∘ e) p lam (f ∘ e) ↔ H.IsDirichletPEigenpair μ p lam f := by
  have hmem : f ∘ e ∈ G.dirichletSpace ↔ f ∈ H.dirichletSpace := by
    simp only [mem_dirichletSpace_iff]
    refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ h (e v) ((e.mem_dirichletBoundary_iff v).mpr hv)⟩
    have := h (e.symm w) (by simpa [e.mem_dirichletBoundary_iff] using hw)
    simpa using this
  have hne : f ∘ e ≠ 0 ↔ f ≠ 0 := by
    refine ⟨fun h hf ↦ h (by ext v; simp [hf]),
      fun h hf ↦ h (by ext w; simpa using congrFun hf (e.symm w))⟩
  have hcomb : ∀ x : V, G.combPLaplacian p (f ∘ e) x = H.combPLaplacian p f (e x) := fun x ↦ by
    rw [combPLaplacian_def, combPLaplacian_def]
    refine Finset.sum_bij (fun y _ ↦ e y) ?_ ?_ ?_ ?_
    · intro y hy
      exact (mem_neighborFinset H (e x) (e y)).mpr (e.map_rel_iff.mpr
        ((mem_neighborFinset G x y).mp hy))
    · intro _ _ _ _ h
      exact e.injective h
    · intro w hw
      refine ⟨e.symm w, (mem_neighborFinset G x (e.symm w)).mpr ?_, e.apply_symm_apply w⟩
      have := (mem_neighborFinset H (e x) w).mp hw
      rwa [← e.apply_symm_apply w, e.map_rel_iff] at this
    · intro y _
      rfl
  simp only [isDirichletPEigenpair_iff, hmem, hne]
  constructor
  · rintro ⟨hm, hn, heq⟩
    refine ⟨hm, hn, fun w hw ↦ ?_⟩
    have hsw : e.symm w ∈ G.dirichletInterior := by
      simpa [e.mem_dirichletInterior_iff] using hw
    simpa [hcomb] using heq (e.symm w) hsw
  · rintro ⟨hm, hn, heq⟩
    refine ⟨hm, hn, fun x hx ↦ ?_⟩
    rw [hcomb]
    exact heq (e x) ((e.mem_dirichletInterior_iff x).mpr hx)

/-- The variational first weighted Dirichlet $p$-eigenvalue `λ_{1,p}(G, μ)`, guarded with `0`
when `G.dirichletInterior` is empty. -/
@[expose]
noncomputable def firstDirichletPEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (p : ℝ) : ℝ :=
  if (G.dirichletInterior).Nonempty then
    sInf {r : ℝ | ∃ f ∈ G.dirichletSpace, f ≠ 0 ∧ r = G.pRayleigh μ p f}
  else 0

/-- Definitional expansion of `SimpleGraph.firstDirichletPEigenvalue`. -/
theorem firstDirichletPEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℝ)
    (p : ℝ) :
    G.firstDirichletPEigenvalue μ p =
      if (G.dirichletInterior).Nonempty then
        sInf {r : ℝ | ∃ f ∈ G.dirichletSpace, f ≠ 0 ∧ r = G.pRayleigh μ p f}
      else 0 := rfl

/-- The unweighted combinatorial first Dirichlet $p$-eigenvalue `λ_{1,p}(G)`. -/
@[expose]
noncomputable def dirichletPEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) : ℝ :=
  G.firstDirichletPEigenvalue (fun _ ↦ 1) p

/-- Definitional expansion of `SimpleGraph.dirichletPEigenvalue`. -/
theorem dirichletPEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    G.dirichletPEigenvalue p = G.firstDirichletPEigenvalue (fun _ ↦ 1) p := rfl

/-- The normalized first Dirichlet eigenvalue `λ̃_1(G)` (`μ = G.degree`, `p = 2`). -/
@[expose]
noncomputable def normDirichletEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.firstDirichletPEigenvalue (fun v ↦ (G.degree v : ℝ)) 2

/-- Definitional expansion of `SimpleGraph.normDirichletEigenvalue`. -/
theorem normDirichletEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normDirichletEigenvalue = G.firstDirichletPEigenvalue (fun v ↦ (G.degree v : ℝ)) 2 := rfl

/-- The Dirichlet Cheeger constant `h_D(G) = inf_{∅ ≠ U ⊆ int G} |∂_E U| / |U|`, guarded with
`0` when `G.dirichletInterior` is empty. -/
@[expose]
noncomputable def dirichletCheeger [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℝ :=
  if (G.dirichletInterior).Nonempty then
    sInf {r : ℝ | ∃ U : Finset V, U.Nonempty ∧ U ⊆ G.dirichletInterior ∧
      r = (G.edgeCutCount U : ℝ) / (U.card : ℝ)}
  else 0

/-- Definitional expansion of `SimpleGraph.dirichletCheeger`. -/
theorem dirichletCheeger_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.dirichletCheeger =
      if (G.dirichletInterior).Nonempty then
        sInf {r : ℝ | ∃ U : Finset V, U.Nonempty ∧ U ⊆ G.dirichletInterior ∧
          r = (G.edgeCutCount U : ℝ) / (U.card : ℝ)}
      else 0 := rfl

/-- Nonnegativity of `SimpleGraph.firstDirichletPEigenvalue` under nonnegative weights. -/
theorem firstDirichletPEigenvalue_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {μ : V → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : ℝ) : 0 ≤ G.firstDirichletPEigenvalue μ p := by
  rw [firstDirichletPEigenvalue_def]
  split_ifs
  · refine Real.sInf_nonneg ?_
    rintro r ⟨f, _, _, rfl⟩
    exact G.pRayleigh_nonneg hμ p f
  · exact le_rfl

/-- Variational upper bound: `G.firstDirichletPEigenvalue μ p ≤ G.pRayleigh μ p f` for every
nonzero `f ∈ G.dirichletSpace`. -/
theorem firstDirichletPEigenvalue_le_pRayleigh (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (p : ℝ) {f : V → ℝ} (hf_mem : f ∈ G.dirichletSpace)
    (hf_ne : f ≠ 0) : G.firstDirichletPEigenvalue μ p ≤ G.pRayleigh μ p f := by
  have hInt : (G.dirichletInterior).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hf_ne
    ext x
    have hxI : x ∉ G.dirichletInterior := by simp [h]
    rw [mem_dirichletInterior_iff, not_not, ← mem_dirichletBoundary_iff] at hxI
    exact hf_mem x hxI
  rw [firstDirichletPEigenvalue_def, ite_eq_left hInt]
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf_mem, hf_ne, rfl⟩
  rintro r ⟨g, _, _, rfl⟩
  exact G.pRayleigh_nonneg hμ p g

/-- Variational lower bound on `G.firstDirichletPEigenvalue μ p` when `G.dirichletInterior` is
nonempty. -/
theorem le_firstDirichletPEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℝ)
    (p : ℝ) (hInt : (G.dirichletInterior).Nonempty) {c : ℝ}
    (hc : ∀ f ∈ G.dirichletSpace, f ≠ 0 → c ≤ G.pRayleigh μ p f) :
    c ≤ G.firstDirichletPEigenvalue μ p := by
  classical
  rw [firstDirichletPEigenvalue_def, ite_eq_left hInt]
  obtain ⟨v₀, hv₀⟩ := hInt
  let f₀ : V → ℝ := fun x ↦ if x = v₀ then 1 else 0
  have hf₀_mem : f₀ ∈ G.dirichletSpace := by
    intro x hx
    have hxne : x ≠ v₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_dirichletBoundary_dirichletInterior G) hx (h ▸ hv₀)
    simp [f₀, hxne]
  have hf₀_ne : f₀ ≠ 0 := by
    intro h
    have := congrFun h v₀
    simp [f₀] at this
  refine le_csInf ⟨G.pRayleigh μ p f₀, f₀, hf₀_mem, hf₀_ne, rfl⟩ ?_
  rintro r ⟨f, hf_mem, hf_ne, rfl⟩
  exact hc f hf_mem hf_ne

/-- Any Dirichlet $p$-eigenvalue (`0 < p`, positive weights) is at least
`G.firstDirichletPEigenvalue μ p`. -/
theorem IsDirichletPEigenpair.firstDirichletPEigenvalue_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {μ : V → ℝ} {p lam : ℝ} {f : V → ℝ}
    (heig : G.IsDirichletPEigenpair μ p lam f) (hp : 0 < p) (hμ : ∀ x, 0 < μ x) :
    G.firstDirichletPEigenvalue μ p ≤ lam := by
  have hle := G.firstDirichletPEigenvalue_le_pRayleigh (fun x ↦ (hμ x).le) p heig.1 heig.2.1
  rwa [heig.pRayleigh_eq hp fun x _ ↦ hμ x] at hle

/-- Isomorphism invariance of `SimpleGraph.firstDirichletPEigenvalue`. -/
theorem Iso.firstDirichletPEigenvalue_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (μ : W → ℝ) (p : ℝ) :
    G.firstDirichletPEigenvalue (μ ∘ e) p = H.firstDirichletPEigenvalue μ p := by
  have hInt : (G.dirichletInterior).Nonempty ↔ (H.dirichletInterior).Nonempty :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨e v, (e.mem_dirichletInterior_iff v).mpr hv⟩,
      fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa [e.mem_dirichletInterior_iff] using hw⟩⟩
  rw [firstDirichletPEigenvalue_def, firstDirichletPEigenvalue_def]
  by_cases hG : (G.dirichletInterior).Nonempty
  · have hH : (H.dirichletInterior).Nonempty := hInt.mp hG
    rw [ite_eq_left hG, ite_eq_left hH]
    congr 1
    ext r
    constructor
    · rintro ⟨f, hf_mem, hf_ne, rfl⟩
      refine ⟨f ∘ e.symm, ?_, ?_, ?_⟩
      · intro w hw
        exact hf_mem (e.symm w) (by simpa [e.mem_dirichletBoundary_iff] using hw)
      · intro h
        apply hf_ne
        ext v
        simpa using congrFun h (e v)
      · have hcomp : f = (f ∘ e.symm) ∘ e := by ext v; simp
        conv_lhs => rw [hcomp]
        exact e.pRayleigh_comp μ p (f ∘ e.symm)
    · rintro ⟨g, hg_mem, hg_ne, rfl⟩
      refine ⟨g ∘ e, ?_, ?_, (e.pRayleigh_comp μ p g).symm⟩
      · intro v hv
        exact hg_mem (e v) ((e.mem_dirichletBoundary_iff v).mpr hv)
      · intro h
        apply hg_ne
        ext w
        simpa using congrFun h (e.symm w)
  · have hH : ¬ (H.dirichletInterior).Nonempty := fun h ↦ hG (hInt.mpr h)
    rw [ite_eq_right hG, ite_eq_right hH]

/-- Isomorphism invariance of `SimpleGraph.dirichletPEigenvalue`. -/
theorem Iso.dirichletPEigenvalue_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (p : ℝ) :
    G.dirichletPEigenvalue p = H.dirichletPEigenvalue p := by
  rw [dirichletPEigenvalue_def, dirichletPEigenvalue_def]
  exact e.firstDirichletPEigenvalue_eq (fun _ ↦ 1) p

/-- Isomorphism invariance of `SimpleGraph.normDirichletEigenvalue`. -/
theorem Iso.normDirichletEigenvalue_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.normDirichletEigenvalue = H.normDirichletEigenvalue := by
  have hdeg : (fun w ↦ (H.degree w : ℝ)) ∘ e = fun v ↦ (G.degree v : ℝ) := by
    ext v; simp [e.degree_eq]
  have h := e.firstDirichletPEigenvalue_eq (fun w ↦ (H.degree w : ℝ)) 2
  rw [hdeg] at h
  simpa [normDirichletEigenvalue_def] using h

/-- Isomorphism invariance of `SimpleGraph.edgeCutCount` under `Finset.map`. -/
theorem Iso.edgeCutCount_map [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (U : Finset V) : H.edgeCutCount (U.map e.toEquiv.toEmbedding) = G.edgeCutCount U := by
  rw [H.edgeCutCount_eq_card_filter, G.edgeCutCount_eq_card_filter]
  refine (Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_).symm
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨Finset.mem_map.mpr ⟨u, hp.1, rfl⟩, fun hew ↦ ?_, e.map_rel_iff.mpr hp.2.2⟩
    obtain ⟨w, hw, hew'⟩ := Finset.mem_map.mp hew
    exact hp.2.1 (e.injective hew' ▸ hw)
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) (e.injective h.2)
  · rintro ⟨w₁, w₂⟩ hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply] at hw
    obtain ⟨⟨u, hu, rfl⟩, hw₂, hadj⟩ := hw
    refine ⟨(u, e.symm w₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, ?_, ?_⟩, ?_⟩
    · intro hmem
      exact hw₂ ⟨e.symm w₂, hmem, e.apply_symm_apply w₂⟩
    · have := hadj
      rwa [← e.apply_symm_apply w₂, e.map_rel_iff] at this
    · exact Prod.ext rfl (e.apply_symm_apply w₂)

/-- Isomorphism invariance of `SimpleGraph.dirichletCheeger`. -/
theorem Iso.dirichletCheeger_eq [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.dirichletCheeger = H.dirichletCheeger := by
  have hInt : (G.dirichletInterior).Nonempty ↔ (H.dirichletInterior).Nonempty :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨e v, (e.mem_dirichletInterior_iff v).mpr hv⟩,
      fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa [e.mem_dirichletInterior_iff] using hw⟩⟩
  rw [dirichletCheeger_def, dirichletCheeger_def]
  by_cases hG : (G.dirichletInterior).Nonempty
  · have hH : (H.dirichletInterior).Nonempty := hInt.mp hG
    rw [ite_eq_left hG, ite_eq_left hH]
    congr 1
    ext r
    constructor
    · rintro ⟨U, hUne, hUsub, rfl⟩
      refine ⟨U.map e.toEquiv.toEmbedding, Finset.map_nonempty.mpr hUne, ?_, ?_⟩
      · intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
        exact (e.mem_dirichletInterior_iff v).mpr (hUsub hv)
      · rw [e.edgeCutCount_map, Finset.card_map]
    · rintro ⟨U', hU'ne, hU'sub, rfl⟩
      refine ⟨U'.map e.symm.toEquiv.toEmbedding,
        Finset.map_nonempty.mpr hU'ne, ?_, ?_⟩
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
        simpa [e.mem_dirichletInterior_iff] using hU'sub hw
      · rw [e.symm.edgeCutCount_map, Finset.card_map]
  · have hH : ¬ (H.dirichletInterior).Nonempty := fun h ↦ hG (hInt.mpr h)
    rw [ite_eq_right hG, ite_eq_right hH]

/-- Nonnegativity of `SimpleGraph.dirichletCheeger`. -/
theorem dirichletCheeger_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.dirichletCheeger := by
  rw [dirichletCheeger_def]
  split_ifs
  · refine Real.sInf_nonneg ?_
    rintro r ⟨U, _, _, rfl⟩
    positivity
  · exact le_rfl

/-- Upper bound `G.dirichletCheeger ≤ |∂_E U| / |U|` for every nonempty
`U ⊆ G.dirichletInterior`. -/
theorem dirichletCheeger_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hUne : U.Nonempty) (hUsub : U ⊆ G.dirichletInterior) :
    G.dirichletCheeger ≤ (G.edgeCutCount U : ℝ) / (U.card : ℝ) := by
  have hInt : (G.dirichletInterior).Nonempty := hUne.mono hUsub
  rw [dirichletCheeger_def, ite_eq_left hInt]
  refine csInf_le ⟨0, ?_⟩ ⟨U, hUne, hUsub, rfl⟩
  rintro r ⟨U', _, _, rfl⟩
  positivity

/-- Lower bound on `G.dirichletCheeger` when `G.dirichletInterior` is nonempty. -/
theorem le_dirichletCheeger [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hInt : (G.dirichletInterior).Nonempty) {c : ℝ}
    (hc : ∀ U : Finset V, U.Nonempty → U ⊆ G.dirichletInterior →
      c ≤ (G.edgeCutCount U : ℝ) / (U.card : ℝ)) :
    c ≤ G.dirichletCheeger := by
  rw [dirichletCheeger_def, ite_eq_left hInt]
  obtain ⟨v₀, hv₀⟩ := hInt
  refine le_csInf ⟨(G.edgeCutCount {v₀} : ℝ) / (({v₀} : Finset V).card : ℝ),
      {v₀}, Finset.singleton_nonempty v₀, Finset.singleton_subset_iff.mpr hv₀, rfl⟩ ?_
  rintro r ⟨U, hUne, hUsub, rfl⟩
  exact hc U hUne hUsub

/-- Existence of an interior subset achieving the Dirichlet Cheeger constant
`G.dirichletCheeger`. -/
theorem exists_dirichletCheeger_minimizer [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hInt : (G.dirichletInterior).Nonempty) :
    ∃ U : Finset V, U.Nonempty ∧ U ⊆ G.dirichletInterior ∧
      G.dirichletCheeger = (G.edgeCutCount U : ℝ) / (U.card : ℝ) := by
  let T : Finset (Finset V) :=
    Finset.univ.filter fun U ↦ U.Nonempty ∧ U ⊆ G.dirichletInterior
  obtain ⟨v₀, hv₀⟩ := hInt
  have hT_ne : T.Nonempty := ⟨{v₀}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.singleton_nonempty v₀, Finset.singleton_subset_iff.mpr hv₀⟩⟩
  obtain ⟨U₀, hU₀_mem, hU₀_min⟩ :=
    Finset.exists_min_image T (fun U ↦ (G.edgeCutCount U : ℝ) / (U.card : ℝ)) hT_ne
  obtain ⟨hU₀_ne, hU₀_sub⟩ := (Finset.mem_filter.mp hU₀_mem).2
  refine ⟨U₀, hU₀_ne, hU₀_sub, le_antisymm (G.dirichletCheeger_le hU₀_ne hU₀_sub) ?_⟩
  refine G.le_dirichletCheeger ⟨v₀, hv₀⟩ fun U hUne hUsub ↦ ?_
  exact hU₀_min U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUne, hUsub⟩)

/-- Discrete Cheeger upper bound: for `0 < p`, `G.dirichletPEigenvalue p ≤ G.dirichletCheeger`. -/
theorem dirichletPEigenvalue_le_dirichletCheeger [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) :
    G.dirichletPEigenvalue p ≤ G.dirichletCheeger := by
  by_cases hInt : (G.dirichletInterior).Nonempty
  · refine G.le_dirichletCheeger hInt fun U hUne hUsub ↦ ?_
    let f : V → ℝ := fun x ↦ if x ∈ U then 1 else 0
    have hf_mem : f ∈ G.dirichletSpace := G.ite_mem_dirichletSpace_of_subset hUsub
    have hf_ne : f ≠ 0 := by
      obtain ⟨v, hv⟩ := hUne
      intro h
      have := congrFun h v
      simp [f, hv] at this
    have hle := G.firstDirichletPEigenvalue_le_pRayleigh (fun _ ↦ zero_le_one) p hf_mem hf_ne
    have hE : G.pEdgeEnergy p f = (G.edgeCutCount U : ℝ) :=
      G.pEdgeEnergy_indicator_eq_edgeCutCount hp U
    have hN : pVertexNormPow (fun _ ↦ 1) p f = (U.card : ℝ) := by
      simpa [f] using pVertexNormPow_indicator (fun _ ↦ (1 : ℝ)) hp U
    rw [← dirichletPEigenvalue_def] at hle
    rwa [pRayleigh_def, hE, hN] at hle
  · rw [dirichletPEigenvalue_def, firstDirichletPEigenvalue_def, dirichletCheeger_def,
      ite_eq_right hInt, ite_eq_right hInt]

end EigenAndCheeger

end PLaplacianAndSpectrum

/-! ### 4. Sharp Witness on `pathGraph 3` -/

section Witness

private lemma pathGraph_three_deg (v : Fin 3) :
    (pathGraph 3).degree v = if v = 1 then 2 else 1 := by
  fin_cases v <;> decide

/-- The Dirichlet boundary of `pathGraph 3` is `{0, 2}`. -/
theorem dirichletBoundary_pathGraph_three :
    (pathGraph 3).dirichletBoundary = ({0, 2} : Finset (Fin 3)) := by
  ext v
  fin_cases v <;> simp [isPendant_iff, pathGraph_three_deg]

/-- The Dirichlet interior of `pathGraph 3` is `{1}`. -/
theorem dirichletInterior_pathGraph_three :
    (pathGraph 3).dirichletInterior = ({1} : Finset (Fin 3)) := by
  ext v
  fin_cases v <;> simp [isPendant_iff, pathGraph_three_deg]

/-- The midpoint indicator `![0, 1, 0]` is a Dirichlet $p$-eigenfunction of `pathGraph 3`
with eigenvalue `2`. -/
theorem isDirichletPEigenpair_pathGraph_three (p : ℝ) :
    (pathGraph 3).IsDirichletPEigenpair (fun _ ↦ 1) p 2 ![0, 1, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [dirichletBoundary_pathGraph_three] at hx
    fin_cases x <;> simp at hx ⊢
  · intro h
    have := congrFun h 1
    simp at this
  · intro x hx
    rw [dirichletInterior_pathGraph_three, Finset.mem_singleton] at hx
    subst hx
    have hnb : (pathGraph 3).neighborFinset 1 = ({0, 2} : Finset (Fin 3)) := by decide
    rw [combPLaplacian_def, hnb, Finset.sum_pair (by decide)]
    norm_num

/-- Sharp evaluation `dirichletPEigenvalue (pathGraph 3) p = 2` for `0 < p`. -/
theorem dirichletPEigenvalue_pathGraph_three {p : ℝ} (hp : 0 < p) :
    (pathGraph 3).dirichletPEigenvalue p = 2 := by
  refine le_antisymm
    ((isDirichletPEigenpair_pathGraph_three p).firstDirichletPEigenvalue_le hp fun _ ↦ by norm_num)
    ?_
  refine (pathGraph 3).le_firstDirichletPEigenvalue (fun _ ↦ 1) p
    (by rw [dirichletInterior_pathGraph_three]; simp) fun f hf_mem hf_ne ↦ ?_
  have hf0 : f 0 = 0 := hf_mem 0 (by rw [dirichletBoundary_pathGraph_three]; simp)
  have hf2 : f 2 = 0 := hf_mem 2 (by rw [dirichletBoundary_pathGraph_three]; simp)
  have hf1 : f 1 ≠ 0 := by
    intro h1
    apply hf_ne
    ext v
    fin_cases v <;> simp [hf0, h1, hf2]
  have hnb1 : (pathGraph 3).neighborFinset 1 = ({0, 2} : Finset (Fin 3)) := by decide
  have hnb0 : (pathGraph 3).neighborFinset 0 = ({1} : Finset (Fin 3)) := by decide
  have hnb2 : (pathGraph 3).neighborFinset 2 = ({1} : Finset (Fin 3)) := by decide
  have hE : (pathGraph 3).pEdgeEnergy p f = 2 * |f 1| ^ p := by
    rw [pEdgeEnergy_eq_half_sum, Fin.sum_univ_three, hnb0, hnb1, hnb2,
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair (by decide),
      hf0, hf2]
    simp only [zero_sub, sub_zero, abs_neg]
    ring
  have hN : pVertexNormPow (fun _ ↦ 1) p f = |f 1| ^ p := by
    rw [pVertexNormPow_def, Fin.sum_univ_three, hf0, hf2]
    simp [Real.zero_rpow hp.ne']
  have hpos : 0 < |f 1| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hf1) p
  rw [pRayleigh_def, hE, hN, mul_div_cancel_right₀ _ hpos.ne']

/-- Exact evaluation `dirichletCheeger (pathGraph 3) = 2`, showing sharpness of
`dirichletPEigenvalue_le_dirichletCheeger`. -/
theorem dirichletCheeger_pathGraph_three : (pathGraph 3).dirichletCheeger = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := (pathGraph 3).dirichletCheeger_le (U := {1}) (Finset.singleton_nonempty 1)
      (by rw [dirichletInterior_pathGraph_three])
    have hcut : (pathGraph 3).edgeCutCount {1} = 2 := by decide
    simpa [hcut] using hle
  · refine (pathGraph 3).le_dirichletCheeger
      (by rw [dirichletInterior_pathGraph_three]; simp) fun U hUne hUsub ↦ ?_
    rw [dirichletInterior_pathGraph_three, Finset.subset_singleton_iff] at hUsub
    rcases hUsub with rfl | rfl
    · simp at hUne
    · have hcut : (pathGraph 3).edgeCutCount {1} = 2 := by decide
      simp [hcut]

/-- Exact evaluation `normDirichletEigenvalue (pathGraph 3) = 1`. -/
theorem normDirichletEigenvalue_pathGraph_three : (pathGraph 3).normDirichletEigenvalue = 1 := by
  have heig : (pathGraph 3).IsDirichletPEigenpair (fun v ↦ ((pathGraph 3).degree v : ℝ)) 2 1
      ![0, 1, 0] := by
    obtain ⟨hm, hn, heq⟩ := isDirichletPEigenpair_pathGraph_three 2
    refine ⟨hm, hn, fun x hx ↦ ?_⟩
    rw [dirichletInterior_pathGraph_three, Finset.mem_singleton] at hx
    subst hx
    simpa [pathGraph_three_deg] using heq 1 (by rw [dirichletInterior_pathGraph_three]; simp)
  refine le_antisymm
    (heig.firstDirichletPEigenvalue_le (by norm_num) fun v ↦ by
      fin_cases v <;> simp [pathGraph_three_deg])
    ?_
  refine (pathGraph 3).le_firstDirichletPEigenvalue (fun v ↦ ((pathGraph 3).degree v : ℝ)) 2
    (by rw [dirichletInterior_pathGraph_three]; simp) fun f hf_mem hf_ne ↦ ?_
  have hf0 : f 0 = 0 := hf_mem 0 (by rw [dirichletBoundary_pathGraph_three]; simp)
  have hf2 : f 2 = 0 := hf_mem 2 (by rw [dirichletBoundary_pathGraph_three]; simp)
  have hf1 : f 1 ≠ 0 := by
    intro h1; apply hf_ne; ext v; fin_cases v <;> simp [hf0, h1, hf2]
  have hnb1 : (pathGraph 3).neighborFinset 1 = ({0, 2} : Finset (Fin 3)) := by decide
  have hnb0 : (pathGraph 3).neighborFinset 0 = ({1} : Finset (Fin 3)) := by decide
  have hnb2 : (pathGraph 3).neighborFinset 2 = ({1} : Finset (Fin 3)) := by decide
  have hE : (pathGraph 3).pEdgeEnergy 2 f = 2 * |f 1| ^ (2 : ℝ) := by
    rw [pEdgeEnergy_eq_half_sum, Fin.sum_univ_three, hnb0, hnb1, hnb2,
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair (by decide), hf0, hf2]
    simp only [zero_sub, sub_zero, abs_neg]
    ring
  have hN : pVertexNormPow (fun v ↦ ((pathGraph 3).degree v : ℝ)) 2 f = 2 * |f 1| ^ (2 : ℝ) := by
    rw [pVertexNormPow_def, Fin.sum_univ_three, hf0, hf2]
    simp [pathGraph_three_deg]
  have hpos : 0 < 2 * |f 1| ^ (2 : ℝ) := by positivity
  rw [pRayleigh_def, hE, hN, div_self hpos.ne']

end Witness

end SimpleGraph
