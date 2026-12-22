module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robust Network Design: Undirected Flows and Feasible Capacity Sets

This module formalizes undirected multicommodity networks, fractional routing flows, static
(oblivious) routing templates, and restricted-path routing, together with their feasible capacity
reservation sets under demand uncertainty and the multicommodity undirected cut lower bound.

## Main definitions

* `PaperLib.RobustNetwork.Network`: an undirected multicommodity network with edge and commodity
  endpoints, plus `Network.toSimpleGraph` and `Network.IsSimple`.
* `PaperLib.RobustNetwork.RoutingFlow`: a fractional multicommodity flow routing a demand vector,
  with `RoutingFlow.edgeLoad`, `zero`, `smul`, `add`, and `finsetSum`.
* `PaperLib.RobustNetwork.IsDynRoutable`, `PaperLib.RobustNetwork.dynCapSet`: dynamic fractional
  routing and its feasible capacity reservation set.
* `PaperLib.RobustNetwork.StaticTemplate`, `PaperLib.RobustNetwork.IsStatRoutableBy`,
  `PaperLib.RobustNetwork.statCapSet`: static (oblivious) fractional routing and its feasible
  capacity reservation set.
* `PaperLib.RobustNetwork.OrientedPathConnects`, `PaperLib.RobustNetwork.ValidPathSystem`,
  `PaperLib.RobustNetwork.IsPathRoutable`, `PaperLib.RobustNetwork.pathCapSet`: restricted-path
  dynamic routing and its feasible capacity reservation set.

## Main results

* `PaperLib.RobustNetwork.RoutingFlow.cut_lower_bound`: multicommodity undirected cut inequality.
* `PaperLib.RobustNetwork.convex_isDynRoutable`,
  `PaperLib.RobustNetwork.convex_isPathRoutable`: convexity of the routable demand set under
  dynamic and restricted-path routing.
* `PaperLib.RobustNetwork.statCapSet_subset_dynCapSet`: static routing is a restriction of dynamic
  routing on nonnegative demands.
* `PaperLib.RobustNetwork.pathCapSet_subset_dynCapSet`: restricted-path routing is a restriction
  of dynamic routing.

## References

* C. Chekuri, *Routing and network design with robustness to changing or uncertain traffic
  demands*, ACM SIGACT News 38(3) (2007), 106–129.
* W. Ben-Ameur and H. Kerivin, *Routing of uncertain traffic demands*, Optimization and
  Engineering 6(3) (2005), 283–313.
* Yacine Al-Najjar, Walid Ben-Ameur, Jérémie Leguay, *On the Approximability of Robust Network
  Design*, arXiv:2009.12291 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace RobustNetwork

open Finset

universe u v w

/-! ### 1. Undirected multicommodity networks and fractional routing -/

/-- An undirected multicommodity network with vertex type `V`, edge index type `E`, and commodity
index type `H`. Each edge `e` joins `edgeSrc e` and `edgeDst e`; each commodity `h` requests flow
between `commSrc h` and `commDst h`. -/
@[ext]
structure Network (V : Type u) (E : Type v) (H : Type w) where
  /-- One endpoint of each undirected edge. -/
  edgeSrc : E → V
  /-- The other endpoint of each undirected edge. -/
  edgeDst : E → V
  /-- Source vertex of each commodity. -/
  commSrc : H → V
  /-- Sink vertex of each commodity. -/
  commDst : H → V

namespace Network

variable {V : Type u} {E : Type v} {H : Type w}

/-- The underlying simple graph of a network, forgetting parallel edges and self-loops. -/
def toSimpleGraph (N : Network V E H) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b =>
    ∃ e : E, (N.edgeSrc e = a ∧ N.edgeDst e = b) ∨ (N.edgeSrc e = b ∧ N.edgeDst e = a)

/-- Adjacency in `N.toSimpleGraph`. -/
theorem toSimpleGraph_adj {N : Network V E H} {a b : V} :
    N.toSimpleGraph.Adj a b ↔
      a ≠ b ∧ ∃ e : E,
        (N.edgeSrc e = a ∧ N.edgeDst e = b) ∨ (N.edgeSrc e = b ∧ N.edgeDst e = a) := by
  simp only [toSimpleGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨e, h⟩ | ⟨e, h⟩⟩
    · exact ⟨hne, e, h⟩
    · exact ⟨hne, e, h.symm⟩
  · rintro ⟨hne, e, h⟩
    exact ⟨hne, Or.inl ⟨e, h⟩⟩

/-- A network is simple if it has no self-loops and no parallel edges. -/
def IsSimple (N : Network V E H) : Prop :=
  (∀ e : E, N.edgeSrc e ≠ N.edgeDst e) ∧
    ∀ e₁ e₂ : E, s(N.edgeSrc e₁, N.edgeDst e₁) = s(N.edgeSrc e₂, N.edgeDst e₂) → e₁ = e₂

theorem isSimple_iff {N : Network V E H} :
    N.IsSimple ↔
      (∀ e : E, N.edgeSrc e ≠ N.edgeDst e) ∧
        ∀ e₁ e₂ : E, s(N.edgeSrc e₁, N.edgeDst e₁) = s(N.edgeSrc e₂, N.edgeDst e₂) → e₁ = e₂ :=
  Iff.rfl

end Network

/-- A fractional multicommodity flow routing a demand vector `d : H → ℝ` on an undirected network
`N`. Each commodity `h` sends nonnegative flow `fwd h e` from `edgeSrc e` to `edgeDst e` and
`bwd h e` in the reverse direction, satisfying flow conservation at every vertex. -/
@[ext]
structure RoutingFlow {V : Type u} {E : Type v} {H : Type w} [Fintype E] [DecidableEq V]
    (N : Network V E H) (d : H → ℝ) where
  /-- Nonnegative flow in the `edgeSrc e → edgeDst e` direction. -/
  fwd : H → E → ℝ
  /-- Nonnegative flow in the `edgeDst e → edgeSrc e` direction. -/
  bwd : H → E → ℝ
  /-- Forward flow is nonnegative. -/
  fwd_nonneg : ∀ h e, 0 ≤ fwd h e
  /-- Backward flow is nonnegative. -/
  bwd_nonneg : ∀ h e, 0 ≤ bwd h e
  /-- Flow conservation at every vertex for every commodity. -/
  conserve : ∀ h v,
    (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
      (if N.edgeDst e = v then (1 : ℝ) else 0)) * (fwd h e - bwd h e)) =
      (if N.commSrc h = v then d h else 0) - (if N.commDst h = v then d h else 0)

namespace RoutingFlow

variable {V : Type u} {E : Type v} {H : Type w} [Fintype E] [DecidableEq V]

/-- Total fractional flow of all commodities traversing edge `e` in either direction. -/
def edgeLoad [Fintype H] {N : Network V E H} {d : H → ℝ} (f : RoutingFlow N d) (e : E) : ℝ :=
  ∑ h : H, (f.fwd h e + f.bwd h e)

theorem edgeLoad_nonneg [Fintype H] {N : Network V E H} {d : H → ℝ}
    (f : RoutingFlow N d) (e : E) : 0 ≤ f.edgeLoad e :=
  Finset.sum_nonneg fun h _ => add_nonneg (f.fwd_nonneg h e) (f.bwd_nonneg h e)

theorem edgeLoad_eq_sum [Fintype H] {N : Network V E H} {d : H → ℝ}
    (f : RoutingFlow N d) (e : E) : f.edgeLoad e = ∑ h : H, (f.fwd h e + f.bwd h e) := by
  rfl

/-- The zero flow routing the zero demand vector. -/
def zero (N : Network V E H) : RoutingFlow N 0 where
  fwd := 0
  bwd := 0
  fwd_nonneg _ _ := le_rfl
  bwd_nonneg _ _ := le_rfl
  conserve _ _ := by simp

@[simp]
theorem edgeLoad_zero [Fintype H] (N : Network V E H) (e : E) :
    (RoutingFlow.zero N).edgeLoad e = 0 := by
  simp [edgeLoad, zero]

/-- Nonnegative scalar multiple of a routing flow. -/
def smul {N : Network V E H} {d : H → ℝ} {a : ℝ} (ha : 0 ≤ a) (f : RoutingFlow N d) :
    RoutingFlow N (a • d) where
  fwd h e := a * f.fwd h e
  bwd h e := a * f.bwd h e
  fwd_nonneg h e := mul_nonneg ha (f.fwd_nonneg h e)
  bwd_nonneg h e := mul_nonneg ha (f.bwd_nonneg h e)
  conserve h v := by
    have hc := congrArg (a * ·) (f.conserve h v)
    simp only [Finset.mul_sum, mul_sub] at hc ⊢
    convert hc using 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      ring
    · split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]

@[simp]
theorem smul_fwd {N : Network V E H} {d : H → ℝ} {a : ℝ} (ha : 0 ≤ a) (f : RoutingFlow N d)
    (h : H) (e : E) : (f.smul ha).fwd h e = a * f.fwd h e := by rfl

@[simp]
theorem smul_bwd {N : Network V E H} {d : H → ℝ} {a : ℝ} (ha : 0 ≤ a) (f : RoutingFlow N d)
    (h : H) (e : E) : (f.smul ha).bwd h e = a * f.bwd h e := by rfl

@[simp]
theorem edgeLoad_smul [Fintype H] {N : Network V E H} {d : H → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (f : RoutingFlow N d) (e : E) : (f.smul ha).edgeLoad e = a * f.edgeLoad e := by
  simp only [edgeLoad, smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Pointwise sum of two routing flows. -/
def add {N : Network V E H} {d₁ d₂ : H → ℝ}
    (f₁ : RoutingFlow N d₁) (f₂ : RoutingFlow N d₂) : RoutingFlow N (d₁ + d₂) where
  fwd h e := f₁.fwd h e + f₂.fwd h e
  bwd h e := f₁.bwd h e + f₂.bwd h e
  fwd_nonneg h e := add_nonneg (f₁.fwd_nonneg h e) (f₂.fwd_nonneg h e)
  bwd_nonneg h e := add_nonneg (f₁.bwd_nonneg h e) (f₂.bwd_nonneg h e)
  conserve h v := by
    have hc := congrArg₂ (· + ·) (f₁.conserve h v) (f₂.conserve h v)
    simp only [← Finset.sum_add_distrib] at hc
    convert hc using 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      ring
    · simp only [Pi.add_apply]
      split_ifs <;> ring

@[simp]
theorem add_fwd {N : Network V E H} {d₁ d₂ : H → ℝ} (f₁ : RoutingFlow N d₁)
    (f₂ : RoutingFlow N d₂) (h : H) (e : E) : (f₁.add f₂).fwd h e = f₁.fwd h e + f₂.fwd h e := by
  rfl

@[simp]
theorem add_bwd {N : Network V E H} {d₁ d₂ : H → ℝ} (f₁ : RoutingFlow N d₁)
    (f₂ : RoutingFlow N d₂) (h : H) (e : E) : (f₁.add f₂).bwd h e = f₁.bwd h e + f₂.bwd h e := by
  rfl

@[simp]
theorem edgeLoad_add [Fintype H] {N : Network V E H} {d₁ d₂ : H → ℝ} (f₁ : RoutingFlow N d₁)
    (f₂ : RoutingFlow N d₂) (e : E) : (f₁.add f₂).edgeLoad e = f₁.edgeLoad e + f₂.edgeLoad e := by
  simp only [edgeLoad, add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Finite nonnegative linear combination of routing flows. -/
def finsetSum {ι : Type*} (s : Finset ι) {N : Network V E H} {d : ι → H → ℝ} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : ∀ i, RoutingFlow N (d i)) :
    RoutingFlow N (∑ i ∈ s, w i • d i) where
  fwd h e := ∑ i ∈ s, w i * (f i).fwd h e
  bwd h e := ∑ i ∈ s, w i * (f i).bwd h e
  fwd_nonneg h e := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) ((f i).fwd_nonneg h e)
  bwd_nonneg h e := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) ((f i).bwd_nonneg h e)
  conserve h v := by
    have hc : ∑ i ∈ s, w i * (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
        (if N.edgeDst e = v then (1 : ℝ) else 0)) * ((f i).fwd h e - (f i).bwd h e)) =
      ∑ i ∈ s, w i * ((if N.commSrc h = v then d i h else 0) -
        (if N.commDst h = v then d i h else 0)) :=
      Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ((f i).conserve h v)
    calc
      ∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then (1 : ℝ) else 0)) *
          ((∑ i ∈ s, w i * (f i).fwd h e) - (∑ i ∈ s, w i * (f i).bwd h e))
          = ∑ e : E, ∑ i ∈ s, w i * (((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then (1 : ℝ) else 0)) * ((f i).fwd h e - (f i).bwd h e)) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = ∑ i ∈ s, w i * (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then (1 : ℝ) else 0)) * ((f i).fwd h e - (f i).bwd h e)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i ∈ s, w i * ((if N.commSrc h = v then d i h else 0) -
            (if N.commDst h = v then d i h else 0)) := hc
      _ = (if N.commSrc h = v then (∑ i ∈ s, w i • d i) h else 0) -
            (if N.commDst h = v then (∑ i ∈ s, w i • d i) h else 0) := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
          rw [Finset.sum_sub_distrib]
          congr 1 <;>
          · split_ifs
            · rfl
            · simp

theorem edgeLoad_finsetSum [Fintype H] {ι : Type*} (s : Finset ι) {N : Network V E H}
    {d : ι → H → ℝ} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (f : ∀ i, RoutingFlow N (d i))
    (e : E) :
    (finsetSum s hw f).edgeLoad e = ∑ i ∈ s, w i * (f i).edgeLoad e := by
  simp only [edgeLoad, finsetSum]
  calc
    ∑ h : H, ((∑ i ∈ s, w i * (f i).fwd h e) + (∑ i ∈ s, w i * (f i).bwd h e))
        = ∑ h : H, ∑ i ∈ s, w i * ((f i).fwd h e + (f i).bwd h e) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (mul_add _ _ _).symm
    _ = ∑ i ∈ s, w i * ∑ h : H, ((f i).fwd h e + (f i).bwd h e) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- For a single commodity `h` and cut `S`, summing flow conservation over `S` equates the net
commodity flow crossing `S` to the net edge flow leaving `S`. -/
theorem sum_cut_conserve {N : Network V E H} {d : H → ℝ} (f : RoutingFlow N d) (h : H)
    (S : Finset V) :
    (∑ e : E, ((if N.edgeSrc e ∈ S then (1 : ℝ) else 0) -
      (if N.edgeDst e ∈ S then (1 : ℝ) else 0)) * (f.fwd h e - f.bwd h e)) =
      ((if N.commSrc h ∈ S then (1 : ℝ) else 0) - (if N.commDst h ∈ S then (1 : ℝ) else 0)) *
        d h := by
  have hsum : ∑ v ∈ S, ∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
      (if N.edgeDst e = v then (1 : ℝ) else 0)) * (f.fwd h e - f.bwd h e) =
    ∑ v ∈ S, ((if N.commSrc h = v then d h else 0) - (if N.commDst h = v then d h else 0)) :=
    Finset.sum_congr rfl fun v _ => f.conserve h v
  have hlhs : ∑ v ∈ S, ∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
      (if N.edgeDst e = v then (1 : ℝ) else 0)) * (f.fwd h e - f.bwd h e) =
    ∑ e : E, ((if N.edgeSrc e ∈ S then (1 : ℝ) else 0) -
      (if N.edgeDst e ∈ S then (1 : ℝ) else 0)) * (f.fwd h e - f.bwd h e) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq]
  have hrhs : ∑ v ∈ S, ((if N.commSrc h = v then d h else 0) -
      (if N.commDst h = v then d h else 0)) =
    ((if N.commSrc h ∈ S then (1 : ℝ) else 0) - (if N.commDst h ∈ S then (1 : ℝ) else 0)) *
      d h := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq]
    split_ifs <;> ring
  rw [← hlhs, hsum, hrhs]

/-- **Single-commodity undirected cut bound**: if a cut `S` separates `commSrc h` from `commDst h`,
then `|d h|` is at most the total flow of `h` on edges crossing `S`. -/
theorem abs_le_cut_flow {N : Network V E H} {d : H → ℝ} (f : RoutingFlow N d) {h : H}
    {S : Finset V} (hsep : N.commSrc h ∈ S ↔ N.commDst h ∉ S) :
    |d h| ≤ ∑ e : E with (N.edgeSrc e ∈ S ↔ N.edgeDst e ∉ S), (f.fwd h e + f.bwd h e) := by
  have heq := f.sum_cut_conserve h S
  have hcomm : |((if N.commSrc h ∈ S then (1 : ℝ) else 0) -
      (if N.commDst h ∈ S then (1 : ℝ) else 0)) * d h| = |d h| := by
    by_cases hs : N.commSrc h ∈ S
    · have ht : N.commDst h ∉ S := hsep.mp hs
      simp [hs, ht]
    · have ht : N.commDst h ∈ S := by_contra fun hnt => hs (hsep.mpr hnt)
      simp [hs, ht]
  rw [← hcomm, ← heq]
  calc
    |∑ e : E, ((if N.edgeSrc e ∈ S then (1 : ℝ) else 0) -
        (if N.edgeDst e ∈ S then (1 : ℝ) else 0)) * (f.fwd h e - f.bwd h e)|
        ≤ ∑ e : E, |((if N.edgeSrc e ∈ S then (1 : ℝ) else 0) -
            (if N.edgeDst e ∈ S then (1 : ℝ) else 0)) * (f.fwd h e - f.bwd h e)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ e : E with (N.edgeSrc e ∈ S ↔ N.edgeDst e ∉ S), |f.fwd h e - f.bwd h e| := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun e : E => N.edgeSrc e ∈ S ↔ N.edgeDst e ∉ S)]
        have hzero : ∑ e : E with ¬(N.edgeSrc e ∈ S ↔ N.edgeDst e ∉ S),
            |((if N.edgeSrc e ∈ S then (1 : ℝ) else 0) -
              (if N.edgeDst e ∈ S then (1 : ℝ) else 0)) * (f.fwd h e - f.bwd h e)| = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          by_cases hs : N.edgeSrc e ∈ S
          · have ht : N.edgeDst e ∈ S := by_contra fun hnt => he ⟨fun _ => hnt, fun _ => hs⟩
            simp [hs, ht]
          · have ht : N.edgeDst e ∉ S := fun ht' =>
              he ⟨fun h => (hs h).elim, fun hnt => (hnt ht').elim⟩
            simp [hs, ht]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        by_cases hs : N.edgeSrc e ∈ S
        · have ht : N.edgeDst e ∉ S := he.mp hs
          simp [hs, ht]
        · have ht : N.edgeDst e ∈ S := by_contra fun hnt => hs (he.mpr hnt)
          simp only [hs, ht, ↓reduceIte, zero_sub, neg_mul, one_mul, neg_sub]
          exact abs_sub_comm _ _
    _ ≤ ∑ e : E with (N.edgeSrc e ∈ S ↔ N.edgeDst e ∉ S), (f.fwd h e + f.bwd h e) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h1 := f.fwd_nonneg h e
        have h2 := f.bwd_nonneg h e
        rw [abs_le]
        constructor <;> linarith

/-- **Multicommodity undirected cut lower bound**: for any vertex cut `S`, the sum of `|d h|` over
commodities separated by `S` is at most the total edge load across `S`. -/
theorem cut_lower_bound [Fintype H] {N : Network V E H} {d : H → ℝ} (f : RoutingFlow N d)
    (S : Finset V) :
    (∑ h : H with (N.commSrc h ∈ S ↔ N.commDst h ∉ S), |d h|) ≤
      ∑ e : E with (N.edgeSrc e ∈ S ↔ N.edgeDst e ∉ S), f.edgeLoad e := by
  calc
    ∑ h : H with (N.commSrc h ∈ S ↔ N.commDst h ∉ S), |d h|
        ≤ ∑ h : H with (N.commSrc h ∈ S ↔ N.commDst h ∉ S),
            ∑ e : E with (N.edgeSrc e ∈ S ↔ N.edgeDst e ∉ S), (f.fwd h e + f.bwd h e) :=
          Finset.sum_le_sum fun h hh => f.abs_le_cut_flow (Finset.mem_filter.mp hh).2
    _ ≤ ∑ h : H, ∑ e : E with (N.edgeSrc e ∈ S ↔ N.edgeDst e ∉ S), (f.fwd h e + f.bwd h e) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun h =>
          Finset.sum_nonneg fun e _ => add_nonneg (f.fwd_nonneg h e) (f.bwd_nonneg h e)
    _ = ∑ e : E with (N.edgeSrc e ∈ S ↔ N.edgeDst e ∉ S), f.edgeLoad e := by
        rw [Finset.sum_comm]
        rfl

end RoutingFlow

/-! ### 2. Dynamic, static, and restricted-path feasible capacity sets -/

section RoutingSets

variable {V : Type u} {E : Type v} {H : Type w} [Fintype E] [Fintype H] [DecidableEq V]

/-- Demand `d` is dynamically routable under capacity vector `u`. -/
def IsDynRoutable (N : Network V E H) (u : E → ℝ) (d : H → ℝ) : Prop :=
  ∃ f : RoutingFlow N d, ∀ e, f.edgeLoad e ≤ u e

theorem isDynRoutable_iff {N : Network V E H} {u : E → ℝ} {d : H → ℝ} :
    IsDynRoutable N u d ↔ ∃ f : RoutingFlow N d, ∀ e, f.edgeLoad e ≤ u e :=
  Iff.rfl

theorem IsDynRoutable.mono {N : Network V E H} {u u' : E → ℝ} {d : H → ℝ}
    (h : IsDynRoutable N u d) (hle : ∀ e, u e ≤ u' e) : IsDynRoutable N u' d := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun e => (hf e).trans (hle e)⟩

theorem IsDynRoutable.zero {N : Network V E H} {u : E → ℝ} (hu : ∀ e, 0 ≤ u e) :
    IsDynRoutable N u 0 :=
  ⟨RoutingFlow.zero N, fun e => by simpa using hu e⟩

/-- Multicommodity cut lower bound for any dynamically routable demand vector. -/
theorem IsDynRoutable.cut_lower_bound {N : Network V E H} {u : E → ℝ} {d : H → ℝ}
    (h : IsDynRoutable N u d) (S : Finset V) :
    (∑ k : H with (N.commSrc k ∈ S ↔ N.commDst k ∉ S), |d k|) ≤
      ∑ e : E with (N.edgeSrc e ∈ S ↔ N.edgeDst e ∉ S), u e := by
  obtain ⟨f, hf⟩ := h
  exact (f.cut_lower_bound S).trans (Finset.sum_le_sum fun e _ => hf e)

/-- The set of demands routable under a fixed capacity vector `u` is convex. -/
theorem convex_isDynRoutable (N : Network V E H) (u : E → ℝ) :
    Convex ℝ {d | IsDynRoutable N u d} := by
  rintro d₁ ⟨f₁, hf₁⟩ d₂ ⟨f₂, hf₂⟩ a b ha hb hab
  refine ⟨(f₁.smul ha).add (f₂.smul hb), fun e => ?_⟩
  have hload : ((f₁.smul ha).add (f₂.smul hb)).edgeLoad e =
      a * f₁.edgeLoad e + b * f₂.edgeLoad e := by
    simp only [RoutingFlow.edgeLoad, RoutingFlow.add, RoutingFlow.smul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [hload]
  calc a * f₁.edgeLoad e + b * f₂.edgeLoad e
      ≤ a * u e + b * u e := add_le_add (mul_le_mul_of_nonneg_left (hf₁ e) ha)
        (mul_le_mul_of_nonneg_left (hf₂ e) hb)
    _ = u e := by rw [← add_mul, hab, one_mul]

/-- The feasible capacity reservation set `𝒰(𝒟)` under dynamic fractional routing. -/
def dynCapSet (N : Network V E H) (D : Set (H → ℝ)) : Set (E → ℝ) :=
  {u | (∀ e, 0 ≤ u e) ∧ ∀ d ∈ D, IsDynRoutable N u d}

theorem mem_dynCapSet_iff {N : Network V E H} {D : Set (H → ℝ)} {u : E → ℝ} :
    u ∈ dynCapSet N D ↔ (∀ e, 0 ≤ u e) ∧ ∀ d ∈ D, IsDynRoutable N u d := Iff.rfl

/-- A static (oblivious) routing template assigning a unit fractional flow to every commodity. -/
abbrev StaticTemplate (N : Network V E H) := RoutingFlow N (fun _ => 1)

/-- Demand `d` is routed within capacity `u` by static template `x`. -/
def IsStatRoutableBy (N : Network V E H) (x : StaticTemplate N) (u : E → ℝ) (d : H → ℝ) : Prop :=
  ∀ e, (∑ h : H, d h * (x.fwd h e + x.bwd h e)) ≤ u e

theorem isStatRoutableBy_iff {N : Network V E H} {x : StaticTemplate N} {u : E → ℝ} {d : H → ℝ} :
    IsStatRoutableBy N x u d ↔ ∀ e, (∑ h : H, d h * (x.fwd h e + x.bwd h e)) ≤ u e :=
  Iff.rfl

/-- The feasible capacity reservation set `𝒰_stat(𝒟)` under static (oblivious) routing. -/
def statCapSet (N : Network V E H) (D : Set (H → ℝ)) : Set (E → ℝ) :=
  {u | (∀ e, 0 ≤ u e) ∧ ∃ x : StaticTemplate N, ∀ d ∈ D, IsStatRoutableBy N x u d}

theorem mem_statCapSet_iff {N : Network V E H} {D : Set (H → ℝ)} {u : E → ℝ} :
    u ∈ statCapSet N D ↔
      (∀ e, 0 ≤ u e) ∧ ∃ x : StaticTemplate N, ∀ d ∈ D, IsStatRoutableBy N x u d := Iff.rfl

/-- Static routing is a special case of dynamic routing on nonnegative demands. -/
theorem statCapSet_subset_dynCapSet {N : Network V E H} {D : Set (H → ℝ)}
    (hD : ∀ d ∈ D, ∀ h, 0 ≤ d h) : statCapSet N D ⊆ dynCapSet N D := by
  rintro u ⟨hu0, x, hx⟩
  refine ⟨hu0, fun d hd => ?_⟩
  refine ⟨{
    fwd := fun h e => d h * x.fwd h e
    bwd := fun h e => d h * x.bwd h e
    fwd_nonneg := fun h e => mul_nonneg (hD d hd h) (x.fwd_nonneg h e)
    bwd_nonneg := fun h e => mul_nonneg (hD d hd h) (x.bwd_nonneg h e)
    conserve := fun h v => by
      have hc := congrArg (d h * ·) (x.conserve h v)
      simp only [Finset.mul_sum, mul_sub] at hc ⊢
      convert hc using 1
      · exact Finset.sum_congr rfl fun e _ => by ring
      · split_ifs <;> ring
  }, fun e => ?_⟩
  have heq : (∑ h : H, (d h * x.fwd h e + d h * x.bwd h e)) =
      ∑ h : H, d h * (x.fwd h e + x.bwd h e) :=
    Finset.sum_congr rfl fun h _ => (mul_add _ _ _).symm
  simpa [RoutingFlow.edgeLoad, heq] using hx d hd e

end RoutingSets

section PathDefs

variable {V : Type u} {E : Type v} {H : Type w}

/-- An oriented edge path `P : List (E × Bool)` connects `a` to `b` in `N`: `(e, false)` traverses
`edgeSrc e → edgeDst e`, while `(e, true)` traverses `edgeDst e → edgeSrc e`. -/
def OrientedPathConnects (N : Network V E H) : V → V → List (E × Bool) → Prop
  | a, b, [] => a = b
  | a, b, (e, dir) :: rest =>
      (if dir then N.edgeDst e else N.edgeSrc e) = a ∧
      OrientedPathConnects N (if dir then N.edgeSrc e else N.edgeDst e) b rest

@[simp]
theorem orientedPathConnects_nil (N : Network V E H) (a b : V) :
    OrientedPathConnects N a b [] ↔ a = b :=
  Iff.rfl

theorem orientedPathConnects_cons (N : Network V E H) (a b : V) (e : E) (dir : Bool)
    (rest : List (E × Bool)) :
    OrientedPathConnects N a b ((e, dir) :: rest) ↔
      (if dir then N.edgeDst e else N.edgeSrc e) = a ∧
      OrientedPathConnects N (if dir then N.edgeSrc e else N.edgeDst e) b rest :=
  Iff.rfl

/-- Number of times undirected edge `e` appears along oriented path `P`. -/
def pathEdgeCount [DecidableEq E] (P : List (E × Bool)) (e : E) : ℕ :=
  P.countP fun eb => decide (eb.1 = e)

@[simp]
theorem pathEdgeCount_nil [DecidableEq E] (e : E) :
    pathEdgeCount ([] : List (E × Bool)) e = 0 := by rfl

@[simp]
theorem pathEdgeCount_cons [DecidableEq E] (eb : E × Bool) (rest : List (E × Bool)) (e : E) :
    pathEdgeCount (eb :: rest) e = pathEdgeCount rest e + if eb.1 = e then 1 else 0 := by
  simp [pathEdgeCount, List.countP_cons]

theorem pathEdgeCount_le_length [DecidableEq E] (P : List (E × Bool)) (e : E) :
    pathEdgeCount P e ≤ P.length := by
  simpa [pathEdgeCount] using List.countP_le_length

/-- Every allowed path for every commodity `h` connects `commSrc h` to `commDst h`. -/
def ValidPathSystem (N : Network V E H) (paths : H → List (List (E × Bool))) : Prop :=
  ∀ h, ∀ P ∈ paths h, OrientedPathConnects N (N.commSrc h) (N.commDst h) P

theorem validPathSystem_iff {N : Network V E H} {paths : H → List (List (E × Bool))} :
    ValidPathSystem N paths ↔
      ∀ h, ∀ P ∈ paths h, OrientedPathConnects N (N.commSrc h) (N.commDst h) P :=
  Iff.rfl

/-- Demand `d` is fractionally routable along the restricted path lists `paths` within `u`. -/
def IsPathRoutable [Fintype H] [DecidableEq E] (_N : Network V E H)
    (paths : H → List (List (E × Bool))) (u : E → ℝ) (d : H → ℝ) : Prop :=
  ∃ w : (h : H) → Fin (paths h).length → ℝ,
    (∀ h p, 0 ≤ w h p) ∧
    (∀ h, (∑ p : Fin (paths h).length, w h p) = d h) ∧
    ∀ e, (∑ h : H, ∑ p : Fin (paths h).length,
      w h p * (pathEdgeCount ((paths h)[p]) e : ℝ)) ≤ u e

theorem isPathRoutable_iff [Fintype H] [DecidableEq E] {N : Network V E H}
    {paths : H → List (List (E × Bool))} {u : E → ℝ} {d : H → ℝ} :
    IsPathRoutable N paths u d ↔
      ∃ w : (h : H) → Fin (paths h).length → ℝ,
        (∀ h p, 0 ≤ w h p) ∧
        (∀ h, (∑ p : Fin (paths h).length, w h p) = d h) ∧
        ∀ e, (∑ h : H, ∑ p : Fin (paths h).length,
          w h p * (pathEdgeCount ((paths h)[p]) e : ℝ)) ≤ u e :=
  Iff.rfl

/-- Feasible capacity reservation set `𝒰_𝒫(𝒟)` under restricted-path dynamic routing. -/
def pathCapSet [Fintype H] [DecidableEq E] (N : Network V E H)
    (paths : H → List (List (E × Bool))) (D : Set (H → ℝ)) : Set (E → ℝ) :=
  {u | (∀ e, 0 ≤ u e) ∧ ∀ d ∈ D, IsPathRoutable N paths u d}

theorem mem_pathCapSet_iff [Fintype H] [DecidableEq E] {N : Network V E H}
    {paths : H → List (List (E × Bool))} {D : Set (H → ℝ)} {u : E → ℝ} :
    u ∈ pathCapSet N paths D ↔ (∀ e, 0 ≤ u e) ∧ ∀ d ∈ D, IsPathRoutable N paths u d := Iff.rfl

end PathDefs

section PathRouting

variable {V : Type u} {E : Type v} {H : Type w} [Fintype E] [DecidableEq V]

private lemma path_flow_conserve [DecidableEq E] (N : Network V E H) :
    ∀ (a b : V) (P : List (E × Bool)), OrientedPathConnects N a b P →
      ∀ v : V,
        (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then (1 : ℝ) else 0)) *
          ((P.countP (fun eb => decide (eb = (e, false))) : ℝ) -
            (P.countP (fun eb => decide (eb = (e, true))) : ℝ))) =
          (if a = v then (1 : ℝ) else 0) - (if b = v then (1 : ℝ) else 0)
  | a, b, [], hP, v => by
      simp only [OrientedPathConnects] at hP
      subst hP
      simp
  | a, b, (e₀, dir) :: rest, hP, v => by
      simp only [OrientedPathConnects] at hP
      obtain ⟨hstart, hrest⟩ := hP
      have ih := path_flow_conserve N _ b rest hrest v
      have hcountF (e : E) :
          (((e₀, dir) :: rest).countP (fun eb => decide (eb = (e, false))) : ℝ) =
            (if (e₀, dir) = (e, false) then (1 : ℝ) else 0) +
              (rest.countP (fun eb => decide (eb = (e, false))) : ℝ) := by
        rw [List.countP_cons]
        by_cases h : (e₀, dir) = (e, false) <;> simp [h, add_comm]
      have hcountT (e : E) :
          (((e₀, dir) :: rest).countP (fun eb => decide (eb = (e, true))) : ℝ) =
            (if (e₀, dir) = (e, true) then (1 : ℝ) else 0) +
              (rest.countP (fun eb => decide (eb = (e, true))) : ℝ) := by
        rw [List.countP_cons]
        by_cases h : (e₀, dir) = (e, true) <;> simp [h, add_comm]
      have hsplit : (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then (1 : ℝ) else 0)) *
          ((((e₀, dir) :: rest).countP (fun eb => decide (eb = (e, false))) : ℝ) -
            (((e₀, dir) :: rest).countP (fun eb => decide (eb = (e, true))) : ℝ))) =
        (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then (1 : ℝ) else 0)) *
          ((if (e₀, dir) = (e, false) then (1 : ℝ) else 0) -
            (if (e₀, dir) = (e, true) then (1 : ℝ) else 0))) +
        (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then (1 : ℝ) else 0)) *
          ((rest.countP (fun eb => decide (eb = (e, false))) : ℝ) -
            (rest.countP (fun eb => decide (eb = (e, true))) : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hcountF e, hcountT e]
        ring
      rw [hsplit, ih]
      have hsingle : (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then (1 : ℝ) else 0)) *
          ((if (e₀, dir) = (e, false) then (1 : ℝ) else 0) -
            (if (e₀, dir) = (e, true) then (1 : ℝ) else 0))) =
        (if a = v then (1 : ℝ) else 0) -
          (if (if dir then N.edgeSrc e₀ else N.edgeDst e₀) = v then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single e₀]
        · cases dir <;> simp [← hstart]
        · intro e _ hne
          have h1 : (e₀, dir) ≠ (e, false) := fun hc => hne (congrArg Prod.fst hc).symm
          have h2 : (e₀, dir) ≠ (e, true) := fun hc => hne (congrArg Prod.fst hc).symm
          simp [h1, h2]
        · intro hmem; exact (hmem (Finset.mem_univ e₀)).elim
      rw [hsingle]
      ring

/-- Every restricted-path routing induces a dynamic routing flow with identical edge loads. -/
theorem IsPathRoutable.isDynRoutable [Fintype H] [DecidableEq E] {N : Network V E H}
    {paths : H → List (List (E × Bool))} (hvalid : ValidPathSystem N paths) {u : E → ℝ}
    {d : H → ℝ} (h : IsPathRoutable N paths u d) : IsDynRoutable N u d := by
  obtain ⟨w, hw0, hwsum, hcap⟩ := h
  refine ⟨{
    fwd := fun h e => ∑ p : Fin (paths h).length,
      w h p * (((paths h)[p]).countP (fun eb => decide (eb = (e, false))) : ℝ)
    bwd := fun h e => ∑ p : Fin (paths h).length,
      w h p * (((paths h)[p]).countP (fun eb => decide (eb = (e, true))) : ℝ)
    fwd_nonneg := fun h e => Finset.sum_nonneg fun p _ =>
      mul_nonneg (hw0 h p) (Nat.cast_nonneg _)
    bwd_nonneg := fun h e => Finset.sum_nonneg fun p _ =>
      mul_nonneg (hw0 h p) (Nat.cast_nonneg _)
    conserve := fun h v => by
      calc
        ∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then (1 : ℝ) else 0)) *
            ((∑ p : Fin (paths h).length, w h p *
                (((paths h)[p]).countP (fun eb => decide (eb = (e, false))) : ℝ)) -
              (∑ p : Fin (paths h).length, w h p *
                (((paths h)[p]).countP (fun eb => decide (eb = (e, true))) : ℝ)))
            = ∑ p : Fin (paths h).length, w h p *
                ∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
                  (if N.edgeDst e = v then (1 : ℝ) else 0)) *
                  ((((paths h)[p]).countP (fun eb => decide (eb = (e, false))) : ℝ) -
                    (((paths h)[p]).countP (fun eb => decide (eb = (e, true))) : ℝ)) := by
              trans ∑ e : E, ∑ p : Fin (paths h).length, w h p *
                (((if N.edgeSrc e = v then (1 : ℝ) else 0) -
                  (if N.edgeDst e = v then (1 : ℝ) else 0)) *
                  ((((paths h)[p]).countP (fun eb => decide (eb = (e, false))) : ℝ) -
                    (((paths h)[p]).countP (fun eb => decide (eb = (e, true))) : ℝ)))
              · refine Finset.sum_congr rfl fun e _ => ?_
                rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                exact Finset.sum_congr rfl fun p _ => by ring
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ p : Fin (paths h).length, w h p *
              ((if N.commSrc h = v then (1 : ℝ) else 0) -
                (if N.commDst h = v then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun p _ =>
              congrArg (w h p * ·)
                (path_flow_conserve N _ _ _ (hvalid h _ (List.getElem_mem p.isLt)) v)
        _ = (if N.commSrc h = v then d h else 0) - (if N.commDst h = v then d h else 0) := by
            rw [← Finset.sum_mul, hwsum h]
            split_ifs <;> ring
  }, fun e => ?_⟩
  refine (le_of_eq ?_).trans (hcap e)
  simp only [RoutingFlow.edgeLoad]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_add, ← Nat.cast_add, pathEdgeCount]
  congr 2
  induction (paths h)[p] with
  | nil => simp
  | cons eb rest ih =>
    rcases eb with ⟨e', dir⟩
    cases dir <;> by_cases he : e' = e <;> simp [he, ih] <;> omega

/-- Restricted-path feasible capacities form a subset of dynamic feasible capacities. -/
theorem pathCapSet_subset_dynCapSet [Fintype H] [DecidableEq E] {N : Network V E H}
    {paths : H → List (List (E × Bool))} (hvalid : ValidPathSystem N paths) (D : Set (H → ℝ)) :
    pathCapSet N paths D ⊆ dynCapSet N D :=
  fun _ ⟨hu0, h⟩ => ⟨hu0, fun d hd => (h d hd).isDynRoutable hvalid⟩

end PathRouting

/-- Restricted-path routable demands form a convex set. -/
theorem convex_isPathRoutable {V : Type u} {E : Type v} {H : Type w} [Fintype H] [DecidableEq E]
    (N : Network V E H) (paths : H → List (List (E × Bool))) (u : E → ℝ) :
    Convex ℝ {d | IsPathRoutable N paths u d} := by
  rintro d₁ ⟨w₁, hw₁0, hw₁s, hw₁c⟩ d₂ ⟨w₂, hw₂0, hw₂s, hw₂c⟩ a b ha hb hab
  refine ⟨fun h p => a * w₁ h p + b * w₂ h p,
    fun h p => add_nonneg (mul_nonneg ha (hw₁0 h p)) (mul_nonneg hb (hw₂0 h p)),
    fun h => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁s h, hw₂s h]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul],
    fun e => ?_⟩
  calc
    ∑ h : H, ∑ p : Fin (paths h).length,
        (a * w₁ h p + b * w₂ h p) * (pathEdgeCount ((paths h)[p]) e : ℝ)
        = a * (∑ h : H, ∑ p : Fin (paths h).length,
            w₁ h p * (pathEdgeCount ((paths h)[p]) e : ℝ)) +
          b * (∑ h : H, ∑ p : Fin (paths h).length,
            w₂ h p * (pathEdgeCount ((paths h)[p]) e : ℝ)) := by
          simp only [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ a * u e + b * u e := add_le_add (mul_le_mul_of_nonneg_left (hw₁c e) ha)
        (mul_le_mul_of_nonneg_left (hw₂c e) hb)
    _ = u e := by rw [← add_mul, hab, one_mul]

end RobustNetwork

end PaperLib
