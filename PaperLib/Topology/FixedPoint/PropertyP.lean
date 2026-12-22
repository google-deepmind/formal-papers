/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import PaperLib.Topology.MetricSpace.AdmissibleHull

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Liminf
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm
import TauCeti.Analysis.LocallyConvex.WeakSpace.RestrictScalars
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Property (P) for Sequences and Directed Nets

A pseudometric space $(X, d)$ satisfies *sequential property (P)* (`Metric.HasSeqPropertyP`) if
every pair of bounded sequences $(x_n)_{n \in \mathbb{N}}$ and $(z_n)_{n \in \mathbb{N}}$ with
$z_n \in \mathrm{ad}(\{x_m : m \ge n\})$ for all $n$ admits a point
$w \in \bigcap_{n \in \mathbb{N}} \mathrm{ad}(\{z_m : m \ge n\})$ satisfying
$$
  \limsup_{n \to \infty} d(w, x_n)
  \le \limsup_{m \to \infty} \limsup_{n \to \infty} d(z_m, x_n),
$$
and satisfies *net property (P)* (`Metric.HasNetPropertyP`) when the analogous condition holds
over every nonempty directed preordered index set.

We develop the basic interface (including the asymptotic radius identity
$\limsup_s d(y, x_s) = \inf_s r(y, \{x_j : j \ge s\})$, convexity and $1$-Lipschitz continuity of
the asymptotic radius functional, and isometric-equivalence invariance), prove that sequential
property (P) forces metric completeness (`Metric.completeSpace_of_hasSeqPropertyP`), establish net
property (P) on all proper pseudometric spaces (`Metric.hasNetPropertyP_of_properSpace`) and on all
norm-closed convex subsets of reflexive real seminormed spaces
(`Metric.hasNetPropertyP_of_isClosed_convex_of_reflexive`)—hence on all uniformly convex real
Banach spaces—and exhibit explicit counterexamples on $\ell^\infty(\mathbb{N})$ and $(0, 1]$. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Metric.HasSeqPropertyP`: sequential property (P) of Lim–Xu on a pseudometric space.
- `Metric.HasNetPropertyP`: directed-net property (P) over nonempty directed preorders.

## Main results

- `Metric.hasSeqPropertyP_def`, `Metric.hasSeqPropertyP_iff`, `Metric.hasNetPropertyP_def`,
  `Metric.hasNetPropertyP_iff`, `Metric.HasNetPropertyP.toSeq`,
  `Metric.HasNetPropertyP.hasSeqPropertyP`: unfolding characterizations and net-to-sequence
  specialization.
- `Metric.admissibleHull_image_isometryEquiv`, `Metric.IsometryEquiv.hasNetPropertyP`,
  `Metric.IsometryEquiv.hasSeqPropertyP`, `Metric.IsometryEquiv.hasNetPropertyP_iff`,
  `Metric.IsometryEquiv.hasSeqPropertyP_iff`, `Metric.hasNetPropertyP_of_subsingleton`,
  `Metric.hasSeqPropertyP_of_subsingleton`: isometric invariance and subsingleton base cases.
- `Metric.limsup_dist_triangle`, `Metric.lipschitzWith_limsup_dist`,
  `Metric.limsup_dist_eq_ciInf_relRadius`, `Metric.convexOn_limsup_dist`:
  asymptotic radius calculus for bounded nets.
- `Metric.completeSpace_of_hasSeqPropertyP`, `Metric.completeSpace_of_hasNetPropertyP`:
  completeness of any metric space satisfying sequential or net property (P).
- `Metric.hasNetPropertyP_of_properSpace`, `Metric.hasSeqPropertyP_of_properSpace`,
  `Metric.hasNetPropertyP_of_compactSpace`, `Metric.hasSeqPropertyP_of_compactSpace`,
  `Metric.hasNetPropertyP_real`, `Metric.hasSeqPropertyP_real`:
  property (P) for proper and compact pseudometric spaces and $\mathbb{R}$.
- `Metric.hasNetPropertyP_of_isClosed_convex_of_reflexive`,
  `Metric.hasSeqPropertyP_of_isClosed_convex_of_reflexive`,
  `Metric.hasNetPropertyP_of_reflexive`, `Metric.hasSeqPropertyP_of_reflexive`,
  `Metric.hasNetPropertyP_of_isClosed_convex_of_uniformConvexSpace`,
  `Metric.hasSeqPropertyP_of_isClosed_convex_of_uniformConvexSpace`:
  property (P) on norm-closed convex subsets of reflexive and uniformly convex Banach spaces.
- `Metric.not_hasSeqPropertyP_lp_top`, `Metric.not_hasNetPropertyP_lp_top`,
  `Metric.not_hasSeqPropertyP_Ioc`, `Metric.not_hasNetPropertyP_Ioc`:
  negative counterexamples separating $\ell^\infty(\mathbb{N})$ and $(0, 1]$ from property (P).

## References

- T.-C. Lim and H.-K. Xu, *Fixed point theorems for asymptotically nonexpansive mappings*,
  Nonlinear Analysis: Theory, Methods & Applications **22** (1994), 1345–1355,
  doi:10.1016/0362-546x(94)90116-3.
- D. Souza, R. Espínola, and M. Japón, *Orbital Lipschitzian mappings and semigroup actions on
  metric spaces*, Topological Methods in Nonlinear Analysis (2024), 1–18,
  doi:10.12775/tmna.2023.058.
- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press
  (1990), ISBN 9780521382892, doi:10.1017/cbo9780511526152.
- W. Takahashi, *Nonlinear Functional Analysis: Fixed Point Theory and Its Applications*,
  Yokohama Publishers (2000), Zbl 0997.47002.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer (2003), ISBN 9781441918055,
  doi:10.1007/978-0-387-21593-8.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace Metric

/-! ### Definitions and Basic Interface -/

section Defs

/-- A pseudometric space `X` satisfies *sequential property (P)* (`HasSeqPropertyP X`) if for any
bounded sequences `x, z : ℕ → X` with `z n ∈ admissibleHull (x '' Set.Ici n)` for all `n`, there
exists `w ∈ ⋂ n : ℕ, admissibleHull (z '' Set.Ici n)` such that
`limsup_n dist w (x n) ≤ limsup_m (limsup_n dist (z m) (x n))`. -/
@[expose]
def HasSeqPropertyP (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x z : ℕ → X), Bornology.IsBounded (Set.range x) → Bornology.IsBounded (Set.range z) →
    (∀ n : ℕ, z n ∈ admissibleHull (x '' Set.Ici n)) →
    ∃ w ∈ ⋂ n : ℕ, admissibleHull (z '' Set.Ici n),
      Filter.limsup (fun n ↦ dist w (x n)) Filter.atTop ≤
        Filter.limsup (fun m ↦ Filter.limsup (fun n ↦ dist (z m) (x n)) Filter.atTop)
          Filter.atTop

/-- Definitional unfolding of `Metric.HasSeqPropertyP`. -/
theorem hasSeqPropertyP_def (X : Type*) [PseudoMetricSpace X] :
    HasSeqPropertyP X =
      (∀ (x z : ℕ → X), Bornology.IsBounded (Set.range x) → Bornology.IsBounded (Set.range z) →
        (∀ n : ℕ, z n ∈ admissibleHull (x '' Set.Ici n)) →
        ∃ w ∈ ⋂ n : ℕ, admissibleHull (z '' Set.Ici n),
          Filter.limsup (fun n ↦ dist w (x n)) Filter.atTop ≤
            Filter.limsup (fun m ↦ Filter.limsup (fun n ↦ dist (z m) (x n)) Filter.atTop)
              Filter.atTop) :=
  rfl

/-- Characterization of `Metric.HasSeqPropertyP`. -/
theorem hasSeqPropertyP_iff (X : Type*) [PseudoMetricSpace X] :
    HasSeqPropertyP X ↔
      ∀ (x z : ℕ → X), Bornology.IsBounded (Set.range x) → Bornology.IsBounded (Set.range z) →
        (∀ n : ℕ, z n ∈ admissibleHull (x '' Set.Ici n)) →
        ∃ w ∈ ⋂ n : ℕ, admissibleHull (z '' Set.Ici n),
          Filter.limsup (fun n ↦ dist w (x n)) Filter.atTop ≤
            Filter.limsup (fun m ↦ Filter.limsup (fun n ↦ dist (z m) (x n)) Filter.atTop)
              Filter.atTop :=
  Iff.rfl

/-- A pseudometric space `X` satisfies *net property (P)* (`HasNetPropertyP.{v, u} X`) over
`v`-small directed index sets if for every nonempty directed preorder `ι : Type v` and bounded nets
`x, z : ι → X` with `z s ∈ admissibleHull (x '' Set.Ici s)` for all `s`, there exists
`w ∈ ⋂ s : ι, admissibleHull (z '' Set.Ici s)` such that
`limsup_s dist w (x s) ≤ limsup_t (limsup_s dist (z t) (x s))`. -/
@[expose]
def HasNetPropertyP.{v, u} (X : Type u) [PseudoMetricSpace X] : Prop :=
  ∀ {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (x z : ι → X),
    Bornology.IsBounded (Set.range x) → Bornology.IsBounded (Set.range z) →
    (∀ s : ι, z s ∈ admissibleHull (x '' Set.Ici s)) →
    ∃ w ∈ ⋂ s : ι, admissibleHull (z '' Set.Ici s),
      Filter.limsup (fun s ↦ dist w (x s)) Filter.atTop ≤
        Filter.limsup (fun t ↦ Filter.limsup (fun s ↦ dist (z t) (x s)) Filter.atTop)
          Filter.atTop

/-- Definitional unfolding of `Metric.HasNetPropertyP`. -/
theorem hasNetPropertyP_def.{v, u} (X : Type u) [PseudoMetricSpace X] :
    HasNetPropertyP.{v, u} X =
      (∀ {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (x z : ι → X),
        Bornology.IsBounded (Set.range x) → Bornology.IsBounded (Set.range z) →
        (∀ s : ι, z s ∈ admissibleHull (x '' Set.Ici s)) →
        ∃ w ∈ ⋂ s : ι, admissibleHull (z '' Set.Ici s),
          Filter.limsup (fun s ↦ dist w (x s)) Filter.atTop ≤
            Filter.limsup (fun t ↦ Filter.limsup (fun s ↦ dist (z t) (x s)) Filter.atTop)
              Filter.atTop) :=
  rfl

/-- Characterization of `Metric.HasNetPropertyP`. -/
theorem hasNetPropertyP_iff.{v, u} (X : Type u) [PseudoMetricSpace X] :
    HasNetPropertyP.{v, u} X ↔
      ∀ {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (x z : ι → X),
        Bornology.IsBounded (Set.range x) → Bornology.IsBounded (Set.range z) →
        (∀ s : ι, z s ∈ admissibleHull (x '' Set.Ici s)) →
        ∃ w ∈ ⋂ s : ι, admissibleHull (z '' Set.Ici s),
          Filter.limsup (fun s ↦ dist w (x s)) Filter.atTop ≤
            Filter.limsup (fun t ↦ Filter.limsup (fun s ↦ dist (z t) (x s)) Filter.atTop)
              Filter.atTop :=
  Iff.rfl

/-- Net property (P) in any index universe implies sequential property (P). -/
theorem HasNetPropertyP.toSeq.{v, u} {X : Type u} [PseudoMetricSpace X]
    (hX : HasNetPropertyP.{v, u} X) : HasSeqPropertyP X := by
  intro x z hx hz hzx
  let : Preorder (ULift.{v} ℕ) := Preorder.lift ULift.down
  let : IsDirectedOrder (ULift.{v} ℕ) :=
    ⟨fun a b ↦ ⟨ULift.up (max a.down b.down), le_max_left _ _, le_max_right _ _⟩⟩
  let : Nonempty (ULift.{v} ℕ) := ⟨ULift.up 0⟩
  let x' : ULift.{v} ℕ → X := x ∘ ULift.down
  let z' : ULift.{v} ℕ → X := z ∘ ULift.down
  have him : ∀ (f : ℕ → X) (n : ℕ),
      (f ∘ ULift.down) '' Set.Ici (ULift.up.{v} n) = f '' Set.Ici n := fun f n ↦ by
    ext y
    simp only [Set.mem_image, Set.mem_Ici, Function.comp_apply]
    exact ⟨fun ⟨s, hs, hsy⟩ ↦ ⟨s.down, hs, hsy⟩, fun ⟨m, hm, hmy⟩ ↦ ⟨ULift.up m, hm, hmy⟩⟩
  have hzx' : ∀ s : ULift.{v} ℕ, z' s ∈ admissibleHull (x' '' Set.Ici s) := fun s ↦ by
    have hs : ULift.up s.down = s := rfl
    rw [← hs, him x]
    exact hzx s.down
  obtain ⟨w, hw, hlim⟩ :=
    hX x' z' (hx.subset (Set.range_comp_subset_range _ _))
      (hz.subset (Set.range_comp_subset_range _ _)) hzx'
  have hmap_down : Filter.map ULift.down (Filter.atTop : Filter (ULift.{v} ℕ)) = Filter.atTop := by
    refine le_antisymm ?_ ?_
    · change Filter.Tendsto ULift.down Filter.atTop Filter.atTop
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [Filter.eventually_ge_atTop (ULift.up b)] with a ha
      exact ha
    · intro s hs
      rw [Filter.mem_map, Filter.mem_atTop_sets] at hs
      obtain ⟨a, ha⟩ := hs
      exact Filter.mem_atTop_sets.mpr ⟨a.down, fun b hb ↦ ha (ULift.up b) hb⟩
  have hlim_comp : ∀ g : ℕ → ℝ,
      Filter.limsup (fun s : ULift.{v} ℕ ↦ g s.down) Filter.atTop =
        Filter.limsup g Filter.atTop := fun g ↦ by
    rw [show (fun s : ULift.{v} ℕ ↦ g s.down) = g ∘ ULift.down from rfl,
      Filter.limsup_comp, hmap_down]
  have hlim1 : Filter.limsup (fun s : ULift.{v} ℕ ↦ dist w (x' s)) Filter.atTop =
      Filter.limsup (fun n : ℕ ↦ dist w (x n)) Filter.atTop :=
    hlim_comp (fun n ↦ dist w (x n))
  have hlim2 :
      Filter.limsup (fun t : ULift.{v} ℕ ↦
        Filter.limsup (fun s ↦ dist (z' t) (x' s)) Filter.atTop) Filter.atTop =
      Filter.limsup (fun m : ℕ ↦
        Filter.limsup (fun n ↦ dist (z m) (x n)) Filter.atTop) Filter.atTop := by
    simp_rw [show ∀ t : ULift.{v} ℕ,
        Filter.limsup (fun s ↦ dist (z' t) (x' s)) Filter.atTop =
          Filter.limsup (fun n ↦ dist (z t.down) (x n)) Filter.atTop from
      fun t ↦ hlim_comp (fun n ↦ dist (z t.down) (x n))]
    exact hlim_comp (fun m ↦ Filter.limsup (fun n ↦ dist (z m) (x n)) Filter.atTop)
  refine ⟨w, Set.mem_iInter.mpr fun n ↦ ?_, hlim1 ▸ hlim2 ▸ hlim⟩
  simpa only [z', him z n] using Set.mem_iInter.mp hw (ULift.up n)

/-- Net property (P) over countable (`Type 0`) directed index sets implies sequential
property (P). -/
theorem HasNetPropertyP.hasSeqPropertyP.{u} {X : Type u} [PseudoMetricSpace X]
    (hX : HasNetPropertyP.{0, u} X) : HasSeqPropertyP X :=
  HasNetPropertyP.toSeq hX

/-- Every subsingleton pseudometric space satisfies net property (P). -/
theorem hasNetPropertyP_of_subsingleton.{v, u} (X : Type u) [PseudoMetricSpace X]
    [Subsingleton X] : HasNetPropertyP.{v, u} X := by
  intro ι _ _ hne x z _ _ _
  let t₀ : ι := Classical.choice hne
  refine ⟨z t₀, Set.mem_iInter.mpr fun s ↦ subset_admissibleHull _ ?_, ?_⟩
  · exact ⟨s, Set.mem_Ici.mpr le_rfl, Subsingleton.elim _ _⟩
  · have h0 : ∀ a b : X, dist a b = 0 := fun a b ↦ by rw [Subsingleton.elim a b, dist_self]
    simp [h0]

/-- Every subsingleton pseudometric space satisfies sequential property (P). -/
theorem hasSeqPropertyP_of_subsingleton (X : Type*) [PseudoMetricSpace X] [Subsingleton X] :
    HasSeqPropertyP X :=
  HasNetPropertyP.hasSeqPropertyP (hasNetPropertyP_of_subsingleton X)

end Defs

/-! ### Isometric Invariance and Asymptotic Radius Calculus -/

section InvarianceAndCalculus

/-- An isometric equivalence preserves admissible hulls. -/
theorem admissibleHull_image_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (C : Set X) :
    e '' admissibleHull C = admissibleHull (e '' C) := by
  ext y
  simp only [Set.mem_image, mem_admissibleHull_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ cy r hr hsub
    have hpre : C ⊆ Metric.closedBall (e.symm cy) r := fun c hc ↦ by
      have hc' := Metric.mem_closedBall.mp (hsub ⟨c, hc, rfl⟩)
      rw [Metric.mem_closedBall, ← e.dist_eq, e.apply_symm_apply]
      exact hc'
    have hxmem := Metric.mem_closedBall.mp (hx (e.symm cy) r hr hpre)
    rw [← e.dist_eq, e.apply_symm_apply] at hxmem
    exact Metric.mem_closedBall.mpr hxmem
  · intro hy
    refine ⟨e.symm y, fun cx r hr hsub ↦ ?_, e.apply_symm_apply y⟩
    have him : e '' C ⊆ Metric.closedBall (e cx) r := by
      rintro _ ⟨c, hc, rfl⟩
      rw [Metric.mem_closedBall, e.dist_eq]
      exact Metric.mem_closedBall.mp (hsub hc)
    have hymem : dist (e.symm y) cx ≤ r := by
      rw [← e.dist_eq, e.apply_symm_apply]
      exact Metric.mem_closedBall.mp (hy (e cx) r hr him)
    exact Metric.mem_closedBall.mpr hymem

private lemma isometryEquiv_image_preimage_Ici {X Y ι : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Preorder ι] (e : X ≃ᵢ Y) (f : ι → Y) (s : ι) :
    e '' ((e.symm ∘ f) '' Set.Ici s) = f '' Set.Ici s := by
  rw [← Set.image_comp]
  have hcomp : e ∘ (e.symm ∘ f) = f := by
    ext t
    exact e.apply_symm_apply (f t)
  rw [hcomp]

private lemma isometryEquiv_transfer_propertyP_aux {X Y ι : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Preorder ι] (e : X ≃ᵢ Y) {x z : ι → Y}
    (hx : Bornology.IsBounded (Set.range x)) (hz : Bornology.IsBounded (Set.range z))
    (hzx : ∀ s : ι, z s ∈ admissibleHull (x '' Set.Ici s))
    (hstep :
      Bornology.IsBounded (Set.range (e.symm ∘ x)) →
      Bornology.IsBounded (Set.range (e.symm ∘ z)) →
      (∀ s : ι, (e.symm ∘ z) s ∈ admissibleHull ((e.symm ∘ x) '' Set.Ici s)) →
      ∃ w' ∈ ⋂ s : ι, admissibleHull ((e.symm ∘ z) '' Set.Ici s),
        Filter.limsup (fun s ↦ dist w' ((e.symm ∘ x) s)) Filter.atTop ≤
          Filter.limsup (fun t ↦
            Filter.limsup (fun s ↦ dist ((e.symm ∘ z) t) ((e.symm ∘ x) s)) Filter.atTop)
            Filter.atTop) :
    ∃ w ∈ ⋂ s : ι, admissibleHull (z '' Set.Ici s),
      Filter.limsup (fun s ↦ dist w (x s)) Filter.atTop ≤
        Filter.limsup (fun t ↦ Filter.limsup (fun s ↦ dist (z t) (x s)) Filter.atTop)
          Filter.atTop := by
  let x' : ι → X := e.symm ∘ x
  let z' : ι → X := e.symm ∘ z
  have hx' : Bornology.IsBounded (Set.range x') := by
    rw [Set.range_comp]
    exact e.symm.isometry.lipschitzWith.isBounded_image hx
  have hz' : Bornology.IsBounded (Set.range z') := by
    rw [Set.range_comp]
    exact e.symm.isometry.lipschitzWith.isBounded_image hz
  have hzx' : ∀ s : ι, z' s ∈ admissibleHull (x' '' Set.Ici s) := fun s ↦ by
    have hmem : e (z' s) ∈ admissibleHull (e '' (x' '' Set.Ici s)) := by
      rw [isometryEquiv_image_preimage_Ici, show e (z' s) = z s from e.apply_symm_apply (z s)]
      exact hzx s
    rw [← admissibleHull_image_isometryEquiv] at hmem
    obtain ⟨u, hu, hue⟩ := hmem
    exact e.injective hue ▸ hu
  obtain ⟨w', hw', hlim⟩ := hstep hx' hz' hzx'
  refine ⟨e w', Set.mem_iInter.mpr fun s ↦ ?_, ?_⟩
  · rw [← isometryEquiv_image_preimage_Ici e z s, ← admissibleHull_image_isometryEquiv]
    exact ⟨w', Set.mem_iInter.mp hw' s, rfl⟩
  · have h1 : (fun s ↦ dist (e w') (x s)) = (fun s ↦ dist w' (x' s)) := by
      ext s
      rw [show x s = e (x' s) from (e.apply_symm_apply (x s)).symm, e.dist_eq]
    have h2 : (fun t ↦ Filter.limsup (fun s ↦ dist (z t) (x s)) Filter.atTop) =
        (fun t ↦ Filter.limsup (fun s ↦ dist (z' t) (x' s)) Filter.atTop) := by
      ext t
      congr 1
      ext s
      rw [show z t = e (z' t) from (e.apply_symm_apply (z t)).symm,
        show x s = e (x' s) from (e.apply_symm_apply (x s)).symm, e.dist_eq]
    rwa [h1, h2]

/-- Net property (P) transfers forward along an isometric equivalence. -/
theorem IsometryEquiv.hasNetPropertyP.{v, u, w} {X : Type u} {Y : Type w} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (hX : HasNetPropertyP.{v, u} X) :
    HasNetPropertyP.{v, w} Y := by
  intro ι _ _ _ x z hx hz hzx
  exact isometryEquiv_transfer_propertyP_aux e hx hz hzx (hX (e.symm ∘ x) (e.symm ∘ z))

/-- Sequential property (P) transfers forward along an isometric equivalence. -/
theorem IsometryEquiv.hasSeqPropertyP {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (hX : HasSeqPropertyP X) : HasSeqPropertyP Y := by
  intro x z hx hz hzx
  exact isometryEquiv_transfer_propertyP_aux e hx hz hzx (hX (e.symm ∘ x) (e.symm ∘ z))

/-- Net property (P) is invariant under isometric equivalence. -/
theorem IsometryEquiv.hasNetPropertyP_iff.{v, u, w} {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    HasNetPropertyP.{v, u} X ↔ HasNetPropertyP.{v, w} Y :=
  ⟨IsometryEquiv.hasNetPropertyP e, IsometryEquiv.hasNetPropertyP e.symm⟩

/-- Sequential property (P) is invariant under isometric equivalence. -/
theorem IsometryEquiv.hasSeqPropertyP_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : HasSeqPropertyP X ↔ HasSeqPropertyP Y :=
  ⟨IsometryEquiv.hasSeqPropertyP e, IsometryEquiv.hasSeqPropertyP e.symm⟩

section LimsupDist

private lemma isBoundedUnder_le_dist_of_isBounded {X ι : Type*} [PseudoMetricSpace X]
    {f : Filter ι} {x : ι → X} (hx : Bornology.IsBounded (Set.range x)) (y : X) :
    f.IsBoundedUnder (· ≤ ·) (fun s ↦ dist y (x s)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall y).mp hx
  exact Filter.isBoundedUnder_of ⟨R, fun s ↦ Metric.mem_closedBall'.mp (hR ⟨s, rfl⟩)⟩

private lemma isCoboundedUnder_le_dist {X ι : Type*} [PseudoMetricSpace X]
    (f : Filter ι) [f.NeBot] (x : ι → X) (y : X) :
    f.IsCoboundedUnder (· ≤ ·) (fun s ↦ dist y (x s)) :=
  Filter.isCoboundedUnder_le_of_le f fun _ ↦ dist_nonneg

private lemma limsup_dist_nonneg {X ι : Type*} [PseudoMetricSpace X]
    {f : Filter ι} [f.NeBot] {x : ι → X} (hx : Bornology.IsBounded (Set.range x)) (y : X) :
    0 ≤ Filter.limsup (fun s ↦ dist y (x s)) f :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun _ ↦ dist_nonneg)
    (isBoundedUnder_le_dist_of_isBounded hx y)

private lemma isBoundedUnder_le_limsup_dist_of_isBounded {X ι : Type*} [PseudoMetricSpace X]
    {f g : Filter ι} [f.NeBot] {x z : ι → X}
    (hx : Bornology.IsBounded (Set.range x)) (hz : Bornology.IsBounded (Set.range z)) :
    g.IsBoundedUnder (· ≤ ·) (fun t ↦ Filter.limsup (fun s ↦ dist (z t) (x s)) f) := by
  by_cases hne : Nonempty X
  · obtain ⟨y₀⟩ := hne
    obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall y₀).mp hx
    obtain ⟨R₂, hR₂⟩ := (Metric.isBounded_iff_subset_closedBall y₀).mp hz
    refine Filter.isBoundedUnder_of ⟨R₂ + R₁, fun t ↦ ?_⟩
    refine Filter.limsup_le_of_le (isCoboundedUnder_le_dist f x (z t))
      (Filter.Eventually.of_forall fun s ↦ ?_)
    calc dist (z t) (x s) ≤ dist (z t) y₀ + dist y₀ (x s) := dist_triangle _ _ _
      _ ≤ R₂ + R₁ := add_le_add (Metric.mem_closedBall.mp (hR₂ ⟨t, rfl⟩))
        (Metric.mem_closedBall'.mp (hR₁ ⟨s, rfl⟩))
  · have hX : IsEmpty X := not_nonempty_iff.mp hne
    exact Filter.isBoundedUnder_of ⟨0, fun t ↦ (hX.false (z t)).elim⟩

private lemma isCoboundedUnder_le_limsup_dist {X ι : Type*} [PseudoMetricSpace X]
    (f g : Filter ι) [f.NeBot] [g.NeBot] {x : ι → X}
    (hx : Bornology.IsBounded (Set.range x)) (z : ι → X) :
    g.IsCoboundedUnder (· ≤ ·) (fun t ↦ Filter.limsup (fun s ↦ dist (z t) (x s)) f) :=
  Filter.isCoboundedUnder_le_of_le g fun t ↦ limsup_dist_nonneg hx (z t)

/-- Triangle inequality for the asymptotic radius functional `y ↦ Filter.limsup (dist y ∘ x) f`
along any bounded net `x`. -/
theorem limsup_dist_triangle {X ι : Type*} [PseudoMetricSpace X] {f : Filter ι} [f.NeBot]
    {x : ι → X} (hx : Bornology.IsBounded (Set.range x)) (y z : X) :
    Filter.limsup (fun s ↦ dist y (x s)) f ≤
      dist y z + Filter.limsup (fun s ↦ dist z (x s)) f := by
  have h1 : f.IsCoboundedUnder (· ≤ ·) (fun s ↦ dist y (x s)) := isCoboundedUnder_le_dist f x y
  have h2 : f.IsBoundedUnder (· ≤ ·) (fun s ↦ dist y z + dist z (x s)) := by
    obtain ⟨b, hb⟩ := isBoundedUnder_le_dist_of_isBounded (f := f) hx z
    exact ⟨dist y z + b, hb.mono fun s hs ↦ add_le_add le_rfl hs⟩
  calc Filter.limsup (fun s ↦ dist y (x s)) f
      ≤ Filter.limsup (fun s ↦ dist y z + dist z (x s)) f :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall fun s ↦ dist_triangle y z (x s)) h1 h2
    _ = dist y z + Filter.limsup (fun s ↦ dist z (x s)) f :=
        limsup_const_add f (fun s ↦ dist z (x s)) (dist y z)
          (isBoundedUnder_le_dist_of_isBounded hx z) (isCoboundedUnder_le_dist f x z)

/-- For any bounded net `x`, the asymptotic radius functional `y ↦ Filter.limsup (dist y ∘ x) f`
is `1`-Lipschitz. -/
theorem lipschitzWith_limsup_dist {X ι : Type*} [PseudoMetricSpace X] {f : Filter ι} [f.NeBot]
    {x : ι → X} (hx : Bornology.IsBounded (Set.range x)) :
    LipschitzWith 1 (fun y ↦ Filter.limsup (fun s ↦ dist y (x s)) f) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.mpr (limsup_dist_triangle hx y z),
    sub_le_iff_le_add.mpr (by rw [dist_comm y z]; exact limsup_dist_triangle hx z y)⟩

/-- Along a directed preorder, the asymptotic radius `Filter.limsup (dist y ∘ x) Filter.atTop` of
a bounded net `x` equals the infimum `⨅ s, relRadius y (x '' Set.Ici s)` of its tail relative
radii. -/
theorem limsup_dist_eq_ciInf_relRadius {X ι : Type*} [PseudoMetricSpace X]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {x : ι → X}
    (hx : Bornology.IsBounded (Set.range x)) (y : X) :
    Filter.limsup (fun s ↦ dist y (x s)) Filter.atTop =
      ⨅ s : ι, relRadius y (x '' Set.Ici s) := by
  have hsub_bd : ∀ s : ι, Bornology.IsBounded (x '' Set.Ici s) := fun s ↦
    hx.subset (Set.image_subset_range x (Set.Ici s))
  have hbdd : BddBelow (Set.range fun s : ι ↦ relRadius y (x '' Set.Ici s)) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact relRadius_nonneg⟩
  refine le_antisymm (le_ciInf fun s₀ ↦ ?_) ?_
  · refine Filter.limsup_le_of_le (isCoboundedUnder_le_dist Filter.atTop x y) ?_
    filter_upwards [Filter.eventually_ge_atTop s₀] with s hs
    exact dist_le_relRadius_of_isBounded (hsub_bd s₀) ⟨s, hs, rfl⟩
  · refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
    have ha_nn : 0 ≤ a := (limsup_dist_nonneg hx y).trans ha.le
    have hev : ∀ᶠ s in Filter.atTop, dist y (x s) < a :=
      Filter.eventually_lt_of_limsup_lt ha (isBoundedUnder_le_dist_of_isBounded hx y)
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hev
    have hrel : relRadius y (x '' Set.Ici s₀) ≤ a :=
      (relRadius_le_iff_of_isBounded (hsub_bd s₀) ha_nn).mpr
        (by rintro _ ⟨s, hs, rfl⟩; exact (hs₀ s hs).le)
    exact (ciInf_le hbdd s₀).trans hrel

/-- In a real seminormed space, the asymptotic radius functional `y ↦ Filter.limsup (dist y ∘ x) f`
of any bounded net `x` is convex on `Set.univ`. -/
theorem convexOn_limsup_dist {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Filter ι} [f.NeBot] {x : ι → E} (hx : Bornology.IsBounded (Set.range x)) :
    ConvexOn ℝ Set.univ (fun y ↦ Filter.limsup (fun s ↦ dist y (x s)) f) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  let ly := Filter.limsup (fun s ↦ dist y (x s)) f
  let lz := Filter.limsup (fun s ↦ dist z (x s)) f
  let ε : ℝ := c - (a * ly + b * lz)
  have hε : 0 < ε := sub_pos.mpr hc
  have hy_ev : ∀ᶠ s in f, dist y (x s) < ly + ε :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right ly hε)
      (isBoundedUnder_le_dist_of_isBounded hx y)
  have hz_ev : ∀ᶠ s in f, dist z (x s) < lz + ε :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right lz hε)
      (isBoundedUnder_le_dist_of_isBounded hx z)
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_dist f x (a • y + b • z)) ?_
  filter_upwards [hy_ev, hz_ev] with s hsy hsz
  have htri : dist (a • y + b • z) (x s) ≤ a * dist y (x s) + b * dist z (x s) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have heq : (a • y + b • z) - x s = a • (y - x s) + b • (z - x s) := by
      calc (a • y + b • z) - x s = (a • y + b • z) - (a + b) • x s := by rw [hab, one_smul]
        _ = a • (y - x s) + b • (z - x s) := by simp only [add_smul, smul_sub]; abel
    rw [heq]
    calc ‖a • (y - x s) + b • (z - x s)‖ ≤ ‖a • (y - x s)‖ + ‖b • (z - x s)‖ := norm_add_le _ _
      _ = a * ‖y - x s‖ + b * ‖z - x s‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc dist (a • y + b • z) (x s) ≤ a * dist y (x s) + b * dist z (x s) := htri
    _ ≤ a * (ly + ε) + b * (lz + ε) :=
      add_le_add (mul_le_mul_of_nonneg_left hsy.le ha) (mul_le_mul_of_nonneg_left hsz.le hb)
    _ = a * ly + b * lz + (a + b) * ε := by ring
    _ = c := by rw [hab, one_mul]; dsimp [ε]; ring

end LimsupDist

end InvarianceAndCalculus

/-! ### Completeness and Proper Metric Spaces -/

section CompletenessAndProper

/-- Every metric space satisfying sequential property (P) is complete. -/
theorem completeSpace_of_hasSeqPropertyP {X : Type*} [MetricSpace X] (hX : HasSeqPropertyP X) :
    CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have hx_bd : Bornology.IsBounded (Set.range x) := hx.isBounded_range
  obtain ⟨w, _, hlim⟩ :=
    hX x x hx_bd hx_bd fun n ↦ subset_admissibleHull _ ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hdouble : Filter.limsup (fun m ↦ Filter.limsup (fun n ↦ dist (x m) (x n)) Filter.atTop)
      Filter.atTop ≤ 0 := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (ε / 2) (half_pos hε)
    have houter : ∀ᶠ m in Filter.atTop,
        Filter.limsup (fun n ↦ dist (x m) (x n)) Filter.atTop ≤ ε / 2 := by
      refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
      refine Filter.limsup_le_of_le (isCoboundedUnder_le_dist Filter.atTop x (x m)) ?_
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hN m hm n hn).le⟩
    have hle : Filter.limsup (fun m ↦ Filter.limsup (fun n ↦ dist (x m) (x n)) Filter.atTop)
        Filter.atTop ≤ ε / 2 :=
      Filter.limsup_le_of_le (isCoboundedUnder_le_limsup_dist Filter.atTop Filter.atTop hx_bd x)
        houter
    exact hle.trans_lt (half_lt_self hε)
  have hw_le : Filter.limsup (fun n ↦ dist w (x n)) Filter.atTop ≤ 0 := hlim.trans hdouble
  refine ⟨w, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ n in Filter.atTop, dist w (x n) < ε :=
    Filter.eventually_lt_of_limsup_lt (hw_le.trans_lt hε)
      (isBoundedUnder_le_dist_of_isBounded hx_bd w)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, fun n hn ↦ by rw [dist_comm]; exact hN n hn⟩

/-- Every metric space satisfying net property (P) is complete. -/
theorem completeSpace_of_hasNetPropertyP.{v, u} {X : Type u} [MetricSpace X]
    (hX : HasNetPropertyP.{v, u} X) : CompleteSpace X :=
  completeSpace_of_hasSeqPropertyP hX.toSeq

/-- Every proper pseudometric space satisfies net property (P). -/
theorem hasNetPropertyP_of_properSpace.{v, u} {X : Type u} [PseudoMetricSpace X] [ProperSpace X] :
    HasNetPropertyP.{v, u} X := by
  intro ι _ _ hne x z hx hz _
  let t₀ : ι := Classical.choice hne
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (z t₀)).mp hz
  have hcomp : IsCompact (Metric.closedBall (z t₀) R) := ProperSpace.isCompact_closedBall (z t₀) R
  have hle : Filter.atTop.map z ≤ 𝓟 (Metric.closedBall (z t₀) R) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun t ↦ hR ⟨t, rfl⟩)
  obtain ⟨w, _, hw⟩ := hcomp hle
  refine ⟨w, Set.mem_iInter.mpr fun s ↦ ?_, ?_⟩
  · have hw_cl : w ∈ closure (z '' Set.Ici s) :=
      mapClusterPt_atTop_iff_forall_mem_closure.mp hw s
    exact closure_minimal (subset_admissibleHull _) (isClosed_admissibleHull _) hw_cl
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let L := Filter.limsup (fun t ↦ Filter.limsup (fun s ↦ dist (z t) (x s)) Filter.atTop)
      Filter.atTop
    have hev : ∀ᶠ t in Filter.atTop,
        Filter.limsup (fun s ↦ dist (z t) (x s)) Filter.atTop < L + ε / 2 :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right L (half_pos hε))
        (isBoundedUnder_le_limsup_dist_of_isBounded hx hz)
    have hfreq : ∃ᶠ t in Filter.atTop, z t ∈ Metric.ball w (ε / 2) :=
      hw.frequently (Metric.ball_mem_nhds w (half_pos hε))
    obtain ⟨t, ht_ball, ht_lim⟩ := (hfreq.and_eventually hev).exists
    have hdist : dist w (z t) < ε / 2 := by
      rw [dist_comm]
      exact Metric.mem_ball.mp ht_ball
    calc Filter.limsup (fun s ↦ dist w (x s)) Filter.atTop
        ≤ dist w (z t) + Filter.limsup (fun s ↦ dist (z t) (x s)) Filter.atTop :=
          limsup_dist_triangle hx w (z t)
      _ < ε / 2 + (L + ε / 2) := add_lt_add hdist ht_lim
      _ = L + ε := by ring

/-- Every proper pseudometric space satisfies sequential property (P). -/
theorem hasSeqPropertyP_of_properSpace {X : Type*} [PseudoMetricSpace X] [ProperSpace X] :
    HasSeqPropertyP X :=
  HasNetPropertyP.hasSeqPropertyP hasNetPropertyP_of_properSpace

/-- Every compact pseudometric space satisfies net property (P). -/
theorem hasNetPropertyP_of_compactSpace.{v, u} {X : Type u} [PseudoMetricSpace X] [CompactSpace X] :
    HasNetPropertyP.{v, u} X :=
  hasNetPropertyP_of_properSpace

/-- Every compact pseudometric space satisfies sequential property (P). -/
theorem hasSeqPropertyP_of_compactSpace {X : Type*} [PseudoMetricSpace X] [CompactSpace X] :
    HasSeqPropertyP X :=
  hasSeqPropertyP_of_properSpace

/-- The real line `ℝ` satisfies net property (P). -/
theorem hasNetPropertyP_real.{v} : HasNetPropertyP.{v, 0} ℝ :=
  hasNetPropertyP_of_properSpace

/-- The real line `ℝ` satisfies sequential property (P). -/
theorem hasSeqPropertyP_real : HasSeqPropertyP ℝ :=
  hasSeqPropertyP_of_properSpace

end CompletenessAndProper

/-! ### Reflexive Spaces and Closed Convex Subsets -/

section Reflexive

/-- Every norm-closed convex subset `C` of a reflexive real seminormed space `E` satisfies net
property (P) with respect to the induced pseudometric. -/
theorem hasNetPropertyP_of_isClosed_convex_of_reflexive.{v, u} {E : Type u}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (C : Set E) (hCcl : IsClosed C) (hCcvx : Convex ℝ C) :
    HasNetPropertyP.{v, u} C := by
  intro ι _ _ hne x z hx hz _
  -- Step 1: Extract a weak cluster point `w ∈ C` via weak compactness of `C ∩ closedBall`.
  let t₀ : ι := Classical.choice hne
  have hiso : Isometry (Subtype.val : C → E) := fun _ _ ↦ rfl
  have hxE : Bornology.IsBounded (Set.range fun s ↦ (x s).val) := by
    change Bornology.IsBounded (Set.range (Subtype.val ∘ x))
    rw [Set.range_comp]
    exact hiso.lipschitzWith.isBounded_image hx
  have hzE : Bornology.IsBounded (Set.range fun t ↦ (z t).val) := by
    change Bornology.IsBounded (Set.range (Subtype.val ∘ z))
    rw [Set.range_comp]
    exact hiso.lipschitzWith.isBounded_image hz
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (z t₀).val).mp hzE
  let K : Set E := C ∩ Metric.closedBall (z t₀).val R
  have hKcl : IsClosed K := hCcl.inter Metric.isClosed_closedBall
  have hKcvx : Convex ℝ K := hCcvx.inter (convex_closedBall (z t₀).val R)
  have hKbd : Bornology.IsBounded K := Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hKweak : IsCompact (toWeakSpace ℝ E '' K) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE hKcl hKcvx hKbd
  let zW : ι → WeakSpace ℝ E := fun t ↦ toWeakSpace ℝ E (z t).val
  have hle : Filter.atTop.map zW ≤ 𝓟 (toWeakSpace ℝ E '' K) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun t ↦
      ⟨(z t).val, ⟨(z t).property, hR ⟨t, rfl⟩⟩, rfl⟩)
  obtain ⟨wW, hwW_mem, hwW⟩ := hKweak hle
  obtain ⟨w₀, hw₀K, rfl⟩ := hwW_mem
  let w : C := ⟨w₀, hw₀K.1⟩
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' ℝ
  refine ⟨w, Set.mem_iInter.mpr fun s ↦ ?_, ?_⟩
  · -- Step 2: Show `w ∈ admissibleHull (z '' Set.Ici s)` using Mazur's weak-closure theorem.
    let A : Set C := admissibleHull (z '' Set.Ici s)
    let A' : Set E := Subtype.val '' A
    have hA'cl : IsClosed A' :=
      hCcl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp (isClosed_admissibleHull _)
    have hA'cvx : Convex ℝ A' := by
      let 𝓑 : Set (C × ℝ) := {p : C × ℝ | 0 < p.2 ∧ z '' Set.Ici s ⊆ Metric.closedBall p.1 p.2}
      have hA'_eq : A' = C ∩ ⋂ p ∈ 𝓑, Metric.closedBall p.1.val p.2 := by
        ext u
        simp only [A', A, admissibleHull_def, Set.mem_image, Subtype.exists, Set.mem_inter_iff,
          Set.mem_iInter, Metric.mem_closedBall, exists_and_right, exists_eq_right, 𝓑]
        exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, h⟩, fun ⟨hu, h⟩ ↦ ⟨hu, h⟩⟩
      rw [hA'_eq]
      exact hCcvx.inter (convex_iInter₂ fun p _ ↦ convex_closedBall p.1.val p.2)
    have hAw_cl : IsClosed (toWeakSpace ℝ E '' A') := by
      rw [← hA'cl.closure_eq, hA'cvx.toWeakSpace_closure ℝ]
      exact isClosed_closure
    have hw_cl : toWeakSpace ℝ E w₀ ∈ closure (zW '' Set.Ici s) :=
      mapClusterPt_atTop_iff_forall_mem_closure.mp hwW s
    have hsub : zW '' Set.Ici s ⊆ toWeakSpace ℝ E '' A' := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(z t).val, ⟨z t, subset_admissibleHull _ ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨u, huA', hu_eq⟩ := (closure_minimal hsub hAw_cl) hw_cl
    have huw : u = w₀ := (toWeakSpace ℝ E).injective hu_eq
    obtain ⟨v, hvA, hv_eq⟩ := huA'
    have hvw : v = w := Subtype.ext (hv_eq.trans huw)
    exact hvw ▸ hvA
  · -- Step 3: Bound the asymptotic radius at `w` via weak lower semicontinuity.
    let f : E → ℝ := fun y ↦ Filter.limsup (fun s ↦ dist y (x s).val) Filter.atTop
    have hf_lsc : LowerSemicontinuous f :=
      (lipschitzWith_limsup_dist hxE).continuous.lowerSemicontinuous
    have hf_qcvx : QuasiconvexOn ℝ Set.univ f := (convexOn_limsup_dist hxE).quasiconvexOn
    let g : WeakSpace ℝ E → ℝ := fun u ↦ f ((toWeakSpace ℝ E).symm u)
    have hg_lsc : LowerSemicontinuous g :=
      QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm hf_qcvx hf_lsc
    have hg_w : g (toWeakSpace ℝ E w₀) = Filter.limsup (fun s ↦ dist w (x s)) Filter.atTop := by
      simp only [g, LinearEquiv.symm_apply_apply, f]; rfl
    have hg_z : ∀ t, g (zW t) = Filter.limsup (fun s ↦ dist (z t) (x s)) Filter.atTop := fun t ↦ by
      simp only [g, zW, LinearEquiv.symm_apply_apply, f]; rfl
    rw [← hg_w]
    simp_rw [← hg_z]
    by_contra hlt
    push Not at hlt
    let L := Filter.limsup (fun t ↦ g (zW t)) Filter.atTop
    let y : ℝ := (L + g (toWeakSpace ℝ E w₀)) / 2
    have hLy : L < y := by dsimp [y, L]; linarith
    have hyw : y < g (toWeakSpace ℝ E w₀) := by dsimp [y, L]; linarith
    have hbd_g : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ g (zW t)) := by
      simpa only [hg_z] using isBoundedUnder_le_limsup_dist_of_isBounded (g := Filter.atTop) hx hz
    have hev : ∀ᶠ t in Filter.atTop, g (zW t) < y := Filter.eventually_lt_of_limsup_lt hLy hbd_g
    have hfreq : ∃ᶠ t in Filter.atTop, y < g (zW t) :=
      hwW.frequently (hg_lsc (toWeakSpace ℝ E w₀) y hyw)
    obtain ⟨t, ht1, ht2⟩ := (hfreq.and_eventually hev).exists
    exact absurd (ht1.trans ht2) (lt_irrefl y)

/-- Every norm-closed convex subset `C` of a reflexive real seminormed space `E` satisfies
sequential property (P) with respect to the induced pseudometric. -/
theorem hasSeqPropertyP_of_isClosed_convex_of_reflexive {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (C : Set E) (hCcl : IsClosed C) (hCcvx : Convex ℝ C) :
    HasSeqPropertyP C :=
  HasNetPropertyP.hasSeqPropertyP
    (hasNetPropertyP_of_isClosed_convex_of_reflexive hE C hCcl hCcvx)

/-- Every reflexive real seminormed space satisfies net property (P). -/
theorem hasNetPropertyP_of_reflexive.{v, u} {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    HasNetPropertyP.{v, u} E := by
  let e : (Set.univ : Set E) ≃ᵢ E :=
    { toEquiv := Equiv.Set.univ E
      isometry_toFun := fun _ _ ↦ rfl }
  have huniv : HasNetPropertyP.{v, u} (Set.univ : Set E) :=
    hasNetPropertyP_of_isClosed_convex_of_reflexive hE Set.univ isClosed_univ convex_univ
  intro ι _ _ _ x z hx hz hzx
  exact IsometryEquiv.hasNetPropertyP e huniv x z hx hz hzx

/-- Every reflexive real seminormed space satisfies sequential property (P). -/
theorem hasSeqPropertyP_of_reflexive {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    HasSeqPropertyP E :=
  HasNetPropertyP.hasSeqPropertyP (hasNetPropertyP_of_reflexive hE)

/-- Every norm-closed convex subset `C` of a uniformly convex real Banach space `E` satisfies
net property (P). -/
theorem hasNetPropertyP_of_isClosed_convex_of_uniformConvexSpace.{v, u} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] [CompleteSpace E]
    (C : Set E) (hCcl : IsClosed C) (hCcvx : Convex ℝ C) :
    HasNetPropertyP.{v, u} C :=
  hasNetPropertyP_of_isClosed_convex_of_reflexive
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace C hCcl hCcvx

/-- Every norm-closed convex subset `C` of a uniformly convex real Banach space `E` satisfies
sequential property (P). -/
theorem hasSeqPropertyP_of_isClosed_convex_of_uniformConvexSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] [CompleteSpace E]
    (C : Set E) (hCcl : IsClosed C) (hCcvx : Convex ℝ C) :
    HasSeqPropertyP C :=
  HasNetPropertyP.hasSeqPropertyP
    (hasNetPropertyP_of_isClosed_convex_of_uniformConvexSpace C hCcl hCcvx)

end Reflexive

/-! ### Counterexamples -/

section Witnesses

private noncomputable def lpPrefixOnes (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun k ↦ if k < n then 1 else 0, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp
    split_ifs <;> norm_num⟩⟩

private lemma lpPrefixOnes_apply (n k : ℕ) :
    lpPrefixOnes n k = if k < n then (1 : ℝ) else 0 := rfl

private noncomputable def lpPrefixOnesHalf (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun k ↦ if k < n then 1 else 1 / 2, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp
    split_ifs <;> norm_num⟩⟩

private lemma lpPrefixOnesHalf_apply (n k : ℕ) :
    lpPrefixOnesHalf n k = if k < n then (1 : ℝ) else 1 / 2 := rfl

private lemma abs_sub_le_dist_lp_top (u v : lp (fun _ : ℕ ↦ ℝ) ⊤) (k : ℕ) :
    |u k - v k| ≤ dist u v := by
  rw [dist_eq_norm, ← Real.norm_eq_abs, ← Pi.sub_apply, ← FunLike.coe_sub]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (u - v) k

private lemma lpPrefixOnes_isBounded : Bornology.IsBounded (Set.range lpPrefixOnes) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
  simp only [lpPrefixOnes_apply]
  split_ifs <;> norm_num

private lemma lpPrefixOnesHalf_isBounded : Bornology.IsBounded (Set.range lpPrefixOnesHalf) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
  simp only [lpPrefixOnesHalf_apply]
  split_ifs <;> norm_num

private lemma lpPrefixOnesHalf_mem_admissibleHull (n : ℕ) :
    lpPrefixOnesHalf n ∈ admissibleHull (lpPrefixOnes '' Set.Ici n) := by
  refine mem_admissibleHull_iff.mpr fun c r hr hsub ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine lp.norm_le_of_forall_le hr.le fun k ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
  have hxn : dist (lpPrefixOnes n) c ≤ r :=
    Metric.mem_closedBall.mp (hsub ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩)
  by_cases hk : k < n
  · have hcoord := (abs_sub_le_dist_lp_top (lpPrefixOnes n) c k).trans hxn
    simpa only [lpPrefixOnesHalf_apply, lpPrefixOnes_apply, hk, ↓reduceIte] using hcoord
  · have h0 : |0 - c k| ≤ r := by
      have hcoord := (abs_sub_le_dist_lp_top (lpPrefixOnes n) c k).trans hxn
      simpa only [lpPrefixOnes_apply, hk, ↓reduceIte] using hcoord
    have h1 : |1 - c k| ≤ r := by
      have hxk : dist (lpPrefixOnes (k + 1)) c ≤ r :=
        Metric.mem_closedBall.mp (hsub ⟨k + 1, Set.mem_Ici.mpr (by omega), rfl⟩)
      have hcoord := (abs_sub_le_dist_lp_top (lpPrefixOnes (k + 1)) c k).trans hxk
      simpa only [lpPrefixOnes_apply, Nat.lt_succ_self, ↓reduceIte] using hcoord
    have hmid : (1 / 2 : ℝ) - c k = ((0 - c k) + (1 - c k)) / 2 := by ring
    rw [show lpPrefixOnesHalf n k = 1 / 2 by simp only [lpPrefixOnesHalf_apply, hk, ↓reduceIte],
      hmid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |(0 - c k) + (1 - c k)| / 2 ≤ (|0 - c k| + |1 - c k|) / 2 :=
          div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ ≤ (r + r) / 2 := div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
      _ = r := by ring

private lemma eq_one_of_mem_iInter_admissibleHull_lpPrefixOnesHalf
    {w : lp (fun _ : ℕ ↦ ℝ) ⊤}
    (hw : w ∈ ⋂ n : ℕ, admissibleHull (lpPrefixOnesHalf '' Set.Ici n)) (k : ℕ) :
    w k = 1 := by
  have hw_k : w ∈ admissibleHull (lpPrefixOnesHalf '' Set.Ici (k + 1)) :=
    Set.mem_iInter.mp hw (k + 1)
  have hw_le : w k ≤ 1 := by
    have hsub0 : lpPrefixOnesHalf '' Set.Ici (k + 1) ⊆
        Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1 := by
      rintro _ ⟨m, _, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
      simp only [lpPrefixOnesHalf_apply]
      split_ifs <;> norm_num
    have hw0 := Metric.mem_closedBall.mp (mem_admissibleHull_iff.mp hw_k 0 1 zero_lt_one hsub0)
    rw [dist_zero_right] at hw0
    have hwk : |w k| ≤ 1 := by
      refine le_trans ?_ hw0
      simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero w k
    exact (abs_le.mp hwk).2
  have hge_one : 1 ≤ w k := by
    have hc_mem : Memℓp (fun j ↦ if j = k then (3 : ℝ) else 1 / 2) ⊤ :=
      memℓp_infty ⟨3, by rintro _ ⟨j, rfl⟩; dsimp; split_ifs <;> norm_num⟩
    let c : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨fun j ↦ if j = k then (3 : ℝ) else 1 / 2, hc_mem⟩
    have hsub_c : lpPrefixOnesHalf '' Set.Ici (k + 1) ⊆ Metric.closedBall c 2 := by
      rintro _ ⟨m, hm, rfl⟩
      rw [Set.mem_Ici] at hm
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine lp.norm_le_of_forall_le (by norm_num) fun j ↦ ?_
      rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
      change |lpPrefixOnesHalf m j - (if j = k then (3 : ℝ) else 1 / 2)| ≤ 2
      by_cases hj : j = k
      · have hkm : k < m := Nat.lt_of_succ_le hm
        rw [ite_eq_left hj, hj,
          show lpPrefixOnesHalf m k = 1 by simp only [lpPrefixOnesHalf_apply, hkm, ↓reduceIte]]
        norm_num
      · rw [ite_eq_right hj]
        simp only [lpPrefixOnesHalf_apply]
        split_ifs <;> norm_num
    have hwc : dist w c ≤ 2 :=
      Metric.mem_closedBall.mp (mem_admissibleHull_iff.mp hw_k c 2 (by norm_num) hsub_c)
    have hcoord : |w k - 3| ≤ 2 := by
      have hle := (abs_sub_le_dist_lp_top w c k).trans hwc
      have hck : c k = 3 := ite_eq_left rfl
      rwa [hck] at hle
    linarith [(abs_le.mp hcoord).1]
  exact le_antisymm hw_le hge_one

/-- The space `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`) does not satisfy sequential property (P). -/
theorem not_hasSeqPropertyP_lp_top : ¬ HasSeqPropertyP (lp (fun _ : ℕ ↦ ℝ) ⊤) := by
  intro hP
  -- Step 1: Apply sequential property (P) to `lpPrefixOnes` and `lpPrefixOnesHalf`.
  obtain ⟨w, hw, hlim⟩ := hP lpPrefixOnes lpPrefixOnesHalf
    lpPrefixOnes_isBounded lpPrefixOnesHalf_isBounded lpPrefixOnesHalf_mem_admissibleHull
  -- Step 2: Any candidate in the tail admissible-hull intersection is constantly `1`,
  -- forcing asymptotic radius at least `1`.
  have hw_one : ∀ k : ℕ, w k = 1 := eq_one_of_mem_iInter_admissibleHull_lpPrefixOnesHalf hw
  have hdist_ge : ∀ n : ℕ, 1 ≤ dist w (lpPrefixOnes n) := fun n ↦ by
    have hle := abs_sub_le_dist_lp_top w (lpPrefixOnes n) n
    rw [hw_one n,
      show lpPrefixOnes n n = 0 by simp only [lpPrefixOnes_apply, lt_irrefl, ↓reduceIte],
      sub_zero, abs_one] at hle
    exact hle
  have hlhs : 1 ≤ Filter.limsup (fun n ↦ dist w (lpPrefixOnes n)) Filter.atTop :=
    Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall hdist_ge)
      (isBoundedUnder_le_dist_of_isBounded lpPrefixOnes_isBounded w)
  -- Step 3: For every `m` and all `n ≥ m`, `dist (lpPrefixOnesHalf m) (lpPrefixOnes n) ≤ 1 / 2`.
  have hrhs :
      Filter.limsup (fun m ↦
        Filter.limsup (fun n ↦ dist (lpPrefixOnesHalf m) (lpPrefixOnes n)) Filter.atTop)
        Filter.atTop ≤ 1 / 2 := by
    refine Filter.limsup_le_of_le
      (isCoboundedUnder_le_limsup_dist Filter.atTop Filter.atTop lpPrefixOnes_isBounded
        lpPrefixOnesHalf)
      (Filter.Eventually.of_forall fun m ↦ ?_)
    refine Filter.limsup_le_of_le
      (isCoboundedUnder_le_dist Filter.atTop lpPrefixOnes (lpPrefixOnesHalf m))
      (Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le (by norm_num) fun k ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    simp only [lpPrefixOnesHalf_apply, lpPrefixOnes_apply]
    by_cases hkm : k < m
    · have hkn : k < n := lt_of_lt_of_le hkm hn
      rw [ite_eq_left hkm, ite_eq_left hkn]
      norm_num
    · rw [ite_eq_right hkm]
      split_ifs <;> norm_num
  linarith

/-- The space `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`) does not satisfy net property (P) in any
index universe. -/
theorem not_hasNetPropertyP_lp_top.{v} : ¬ HasNetPropertyP.{v, 0} (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
  fun h ↦ not_hasSeqPropertyP_lp_top h.toSeq

/-- The incomplete half-open interval `Set.Ioc (0 : ℝ) 1` does not satisfy sequential property
(P). -/
theorem not_hasSeqPropertyP_Ioc : ¬ HasSeqPropertyP (Set.Ioc (0 : ℝ) 1) := by
  intro h
  have hcomp : IsComplete (Set.Ioc (0 : ℝ) 1) :=
    completeSpace_coe_iff_isComplete.mp (completeSpace_of_hasSeqPropertyP h)
  have hcl : IsClosed (Set.Ioc (0 : ℝ) 1) := hcomp.isClosed
  have h0_mem : (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [← hcl.closure_eq, closure_Ioc (a := (0 : ℝ)) (b := (1 : ℝ)) zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  exact lt_irrefl (0 : ℝ) h0_mem.1

/-- The incomplete half-open interval `Set.Ioc (0 : ℝ) 1` does not satisfy net property (P) in
any index universe. -/
theorem not_hasNetPropertyP_Ioc.{v} : ¬ HasNetPropertyP.{v, 0} (Set.Ioc (0 : ℝ) 1) :=
  fun h ↦ not_hasSeqPropertyP_Ioc h.toSeq

end Witnesses

end Metric
