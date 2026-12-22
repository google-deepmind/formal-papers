/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Parallel
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Given
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S12
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.OArcCircuit
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S81
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S7b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CircleMove

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Bridge

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S5Final

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S6

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.Bridge

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Crosscap

/-!
# Graph Minors XV, Section 7: The Main Proof

This file formalizes Section 7 ("The main proof", pages 134–145) of N. Robertson and P. D. Seymour,
*Graph Minors. XV. Giant steps*, J. Combin. Theory Ser. B 68 (1996) 112–148, and proves the main
inductive step **Graph Minors XV, (1.2)** (`GM15Theorem12Statement`, `theorem_1_2`, page 115):
- **Outcomes `(S1)`, `(S2)`, `(S3)`** (`Section7S1`, `Section7S2`, `Section7S3`, page 135).
- **Graph Minors XV, (7.1)** (`GM15Theorem71Statement`, page 135): truncating a `(λ, μ)`-flat
  `Σ`-span of order `≥ θ` with `k` eyes at distance `≥ θ` to order `θ`.
- **Graph Minors XV, (7.2)** (`GM15Theorem72Statement`, page 135): disjointness of the atom
  zones `Z_i` and bridge unions `J_i`.
- **Graph Minors XV, (7.3)** (`GM15Theorem73Statement`, page 136): if clearing a `(3μ + 3)`-zone
  `Λ` yields a rigid drawing for which `Λ` is an eye in `G₀`, then `(S1)` holds.
- **Graph Minors XV, (7.4)** (`GM15Theorem74Statement`, `theorem_7_4`, page 137): if `(S1)` does not
  hold, `G₀` has a `T`-local 3-segregation `S₀` with an arrangement in `Σ` compatible with `H`
  (proved from `(7.3)` and Graph Minors XIV, `(10.1)`).
- **Graph Minors XV, (7.5)** (`GM15Theorem75Statement`, page 138): existence of `(3β + 3)`-zones
  `Λ_i` and `α₀`-normal closed discs `Δ_i` around the `k` eyes.
- **Graph Minors XV, (7.6)** (`GM15Theorem76Statement`, page 139): mutual disjointness of
  `G_1*, ..., G_k*`.
- **Graph Minors XV, (7.7)** (`GM15Theorem77Statement`, page 139): if no `(G_i*, Ω_i*)` has a
  crooked transaction of cardinality `π`, then `(S3)` holds.
- **Graph Minors XV, (7.8)** (`GM15Theorem78Statement`, `theorem_7_8`, page 142): if some
  `(G_i*, Ω_i*)` has a crooked transaction of cardinality `π`, then `(G₀ ∪ J_i, Ω_i)` has a
  transaction `P` with free ends in `T₁` that is a crosscap transaction of size `φ`, a leap
  transaction of size `τ₁`, or a doublecross transaction of size `τ₂` (proved from `(7.5)`, `(6.2)`,
  and Graph Minors X, `(12.2)`).
- **Graph Minors XV, (7.9)** (`GM15Theorem79Statement`, page 143): if `P` is a crosscap transaction
  of cardinality `φ`, then `(S2)` holds.
- **Graph Minors XV, (7.10)** (`GM15Theorem710Statement`, page 143): `P` is not a leap transaction
  of cardinality `τ₁`.
- **Graph Minors XV, (7.11)** (`GM15Theorem711Statement`, page 143): if `P` is a doublecross
  transaction of cardinality `τ₂`, then `(S1)` holds.
- **Graph Minors XV, (1.2)** (`GM15Theorem12Statement`, `theorem_1_2`, page 115): main inductive
  step of Graph Minors XV.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM15

open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14

universe u v w

variable {α : Type u} {β : Type v}

/-! ## Section 7 Constructions and Outcomes `(S1)`, `(S2)`, `(S3)` -/

/-- Outcome `(S1)` of Graph Minors XV, Section 7 (page 135):
"There is a $(\lambda', \mu)$-flat $\Sigma$-span of order $\theta'$ with $k + 1$ eyes,
mutually at distance $\theta'$." -/
def Section7S1 (S : Type w) [TopologicalSpace S] [T2Space S]
    (G : Graph α β) (θ_star : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (k μ lam' θ' : ℕ) : Prop :=
  ∃ (H' : Drawing S) (η' : SpanEmbedding H' G)
    (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d' : Set S → Set S → ℕ) (r : Fin (k + 1) → Set S),
    IsFlatSpan G H' η' θ_star θ' lam' μ T_star T' ∧
    HasTangleMetric H' θ' T' d' ∧
    Injective r ∧
    (∀ i : Fin (k + 1), IsDrawingEye G H' η' θ' T' (r i)) ∧
    (∀ i j : Fin (k + 1), i ≠ j → d' (r i) (r j) = θ')

/-- Outcome `(S2)` of Graph Minors XV, Section 7 (page 135):
"There is a $\Sigma'$-span of order $\phi$, where $\Sigma'$ is a surface obtained by adding a
crosscap to $\Sigma$." -/
def Section7S2 (S : Type w) [TopologicalSpace S]
    (G : Graph α β) (θ_star : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (φ : ℕ) : Prop :=
  ∃ (S' : Type w) (_ : TopologicalSpace S') (_ : T2Space S'),
    IsObtainedByAddingCrosscap S S' ∧
    ∃ (H' : Drawing S') (η' : SpanEmbedding H' G)
      (T' : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))),
      IsSigmaSpan G H' η' θ_star φ T_star T'

/-- Outcome `(S3)` of Graph Minors XV, Section 7 (page 135):
"There is a $\mathcal{T}^*$-central segregation of $G$ of type $(\rho, k)$ with an arrangement
in $\Sigma$." -/
def Section7S3 (S : Type w) [TopologicalSpace S]
    (G : Graph α β) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (p k : ℕ) : Prop :=
  ∃ (S_seg : Set (Society α β)) (α_disc : Society α β → Set S) (α_pt : α → S),
    IsCentralSegregation G T_star S_seg ∧
    IsSegregationOfType G p k S_seg ∧
    IsSurfaceArrangement S_seg α_disc α_pt

/-- For `1 ≤ i ≤ k`, `Z_i` is the union of all atoms `a` of `H` with `d(r_i, a) ≤ θ' + 12μ + 14`
(Graph Minors XV, Section 7, page 135). -/
def eyeAtomZone {S : Type w} [TopologicalSpace S]
    (H : Drawing S) (d : Set S → Set S → ℕ) (θ' μ : ℕ) (r_i : Set S) : Set S :=
  ⋃ a ∈ {a ∈ H.A | d r_i a ≤ θ' + 12 * μ + 14}, a

/-- For `1 ≤ i ≤ k`, `J_i` is the union of all bridges `B` of `η(H)` in `G` with
`V(B) ∩ η(V(H) ∩ Z_i) ≠ ∅` (Graph Minors XV, Section 7, page 135). -/
def eyeBridgeUnion {S : Type w} [TopologicalSpace S]
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (d : Set S → Set S → ℕ) (θ' μ : ℕ) (r_i : Set S) : Graph α β :=
  subgraphSUnion G
    {B : Graph α β | IsBridge G η.imageGraph B ∧
      (V(B) ∩ (η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ r_i))).Nonempty}

/-- `J₀` is the union of all bridges `B` of `η(H)` in `G` such that
`V(B) ∩ (Z₁ ∪ ... ∪ Z_k) = ∅` (Graph Minors XV, Section 7, page 135). -/
def remainingBridgeUnion {S : Type w} [TopologicalSpace S]
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (d : Set S → Set S → ℕ) {k : ℕ} (θ' μ : ℕ) (r : Fin k → Set S) : Graph α β :=
  subgraphSUnion G
    {B : Graph α β | IsBridge G η.imageGraph B ∧
      Disjoint V(B) (⋃ i : Fin k, η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ (r i)))}

/-- `G₀ = η(H) ∪ J₀` (Graph Minors XV, Section 7, page 136). -/
def section7G0 {S : Type w} [TopologicalSpace S]
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (d : Set S → Set S → ℕ) {k : ℕ} (θ' μ : ℕ) (r : Fin k → Set S) : Graph α β :=
  subgraphSUnion G {η.imageGraph, remainingBridgeUnion G H η d θ' μ r}

/-! ## Statements and Proofs of `(7.1)`–`(7.11)` -/

/-- Statement of Graph Minors XV, (7.1) (page 135):
"There is a $(\lambda, \mu)$-flat $\Sigma$-span of order $\theta$, with $k$ eyes mutually at
distance $\theta$." -/
def GM15Theorem71Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H₀ : Drawing S) (η₀ : SpanEmbedding H₀ G)
    (θ_star θ₀ θ lam μ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T₀ : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d₀ : Set S → Set S → ℕ),
    IsFlatSpan G H₀ η₀ θ_star θ₀ lam μ T_star T₀ →
    HasTangleMetric H₀ θ₀ T₀ d₀ →
    2 ≤ lam → 4 * lam + μ + 2 ≤ θ → 4 ≤ θ → θ ≤ θ₀ →
    HasEyesAtDistance G H₀ η₀ θ₀ T₀ d₀ k θ →
    ∃ (H : Drawing S) (η : SpanEmbedding H G)
      (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d : Set S → Set S → ℕ) (r : Fin k → Set S),
      IsFlatSpan G H η θ_star θ lam μ T_star T ∧
      HasTangleMetric H θ T d ∧
      Injective r ∧
      (∀ i : Fin k, IsDrawingEye G H η θ T (r i)) ∧
      (∀ i j : Fin k, i ≠ j → d (r i) (r j) = θ)

/-- **Graph Minors XV, (7.1)** (page 135):
Truncating a `(λ, μ)`-flat `Σ`-span `H₀, η₀, T₀` of order `θ₀ ≥ θ` with `k` eyes at distance `≥ θ`
to order `θ` yields a `(λ, μ)`-flat `Σ`-span of order `θ` with `k` eyes mutually at distance `θ`.
Proved from `(5.1)` (`theorem_5_1_proof`). -/
theorem theorem_7_1_proof
     :
    GM15Theorem71Statement.{u, v, w} := by
  intro S _ _ α β G H₀ η₀ θ_star θ₀ θ lam μ k T_star T₀ d₀
    hFlat₀ hMetric₀ hlam2 hθ_ord h4 hθ_le hEyes₀
  let T := GM10.truncation T₀ θ
  have hFlat : IsFlatSpan G H₀ η₀ θ_star θ lam μ T_star T :=
    theorem_5_1_proof G H₀ η₀ θ_star θ₀ θ lam lam μ μ T_star T₀
      hFlat₀ le_rfl le_rfl (by omega) hθ_le hθ_ord (by omega) (fun _ => hlam2)
  obtain ⟨d, hMetric, hd_eq, _⟩ :=
    hasTangleMetric_truncation_of_hasTangleMetric (θ₁ := θ) hMetric₀ (by omega) hθ_le
  rcases hEyes₀ with ⟨r, hr_inj, hr_eye, hr_dist⟩
  refine ⟨H₀, η₀, T, d, r, hFlat, hMetric, hr_inj, ?_, ?_⟩
  · intro i
    rcases hr_eye i with
      ⟨hr_R, C, a, b, c, d_v, P₁, P₂, hC_circ, hC_sub, hC_U, ha, hb, hc, hd_v,
        hnodup, hord, hFree, hdisj, hP₁, hP₂⟩
    have hcard4 : ({a, b, c, d_v} : Set S).ncard ≤ θ := by
      have h1 := ncard_insert_le a ({b, c, d_v} : Set S)
      have h2 := ncard_insert_le b ({c, d_v} : Set S)
      have h3 := ncard_insert_le c ({d_v} : Set S)
      have h4' : ({d_v} : Set S).ncard = 1 := ncard_singleton d_v
      omega
    have hFree' : IsFreeSet H₀.toHypergraph T θ {a, b, c, d_v} :=
      theorem_3_3_claim_2 hFlat₀.isSpan.isControlling.isTangle_H hFree Subset.rfl hcard4
    exact ⟨hr_R, C, a, b, c, d_v, P₁, P₂, hC_circ, hC_sub, hC_U, ha, hb, hc, hd_v,
      hnodup, hord, hFree', hdisj, hP₁, hP₂⟩
  · intro i j hij
    have hri : r i ∈ H₀.A := Or.inr (hr_eye i).1
    have hrj : r j ∈ H₀.A := Or.inr (hr_eye j).1
    rw [hd_eq (r i) hri (r j) hrj]
    exact min_eq_left (hr_dist i j hij)

/-- If `C` is a connected component of `deleteVertices G V(H_sub)` and `u', v' ∈ V(H_sub)` are
distinct vertices linked in `G` by edges `e₁, e₂` to vertices `x₁, x₂ ∈ V(C)`, then there is an
`H_sub`-path `P` in `G` with ends `u'` and `v'`. -/
theorem exists_isHPathWithEnds_of_component_attachments {G H_sub C : Graph α β}
    (hH : H_sub ≤ G) (hC : C ∈ graphComponents (deleteVertices G V(H_sub)))
    {u' v' x₁ x₂ : α} {e₁ e₂ : β}
    (hu' : u' ∈ V(H_sub)) (hv' : v' ∈ V(H_sub)) (huv' : u' ≠ v')
    (hx₁ : x₁ ∈ V(C)) (hx₂ : x₂ ∈ V(C))
    (he₁ : G.IsLink e₁ u' x₁) (he₂ : G.IsLink e₂ x₂ v') :
    ∃ P : Graph α β, IsHPathWithEnds G H_sub P u' v' := by
  have hC_del : C ≤ deleteVertices G V(H_sub) := hC.1
  have hdel_G : deleteVertices G V(H_sub) ≤ G := deleteVertices_le G V(H_sub)
  have hC_G : C ≤ G := hC_del.trans hdel_G
  have hVC_disj : ∀ w ∈ V(C), w ∉ V(H_sub) := fun w hw =>
    (hC_del.vertexSet_mono hw).2
  obtain ⟨W₀⟩ := hC.2.1.2 x₁ hx₁ x₂ hx₂
  obtain ⟨W, hW_sim, _, _⟩ := exists_isSimple_subwalk W₀
  obtain ⟨W_G, hWG_sup, hWG_ed⟩ := exists_walk_up_of_le hC_G W
  let W_full : GraphWalk G u' v' :=
    GraphWalk.cons he₁ (W_G.append (GraphWalk.cons he₂ (GraphWalk.nil he₂.right_mem)))
  have hWf_sup : W_full.support = u' :: (W.support ++ [v']) := by
    simp [W_full, GraphWalk.support_append, hWG_sup]
  have hWf_ed : W_full.edges = e₁ :: (W.edges ++ [e₂]) := by
    simp [W_full, GraphWalk.edges_append, hWG_ed]
  have hu'_not_W : u' ∉ W.support := fun h =>
    hVC_disj u' (W.mem_vertexSet_of_mem_support h) hu'
  have hv'_not_W : v' ∉ W.support := fun h =>
    hVC_disj v' (W.mem_vertexSet_of_mem_support h) hv'
  have hWf_sim : W_full.IsSimple := by
    unfold GraphWalk.IsSimple
    rw [hWf_sup, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hu'_not_W, huv'⟩
    · rw [List.nodup_append]
      refine ⟨hW_sim, List.nodup_singleton v', fun z hz w hw hzw => ?_⟩
      simp only [List.mem_singleton] at hw
      subst hw hzw
      exact hv'_not_W hz
  let P := walkSubgraph W_full
  refine ⟨P, hH, isGraphPathWithEnds_walkSubgraph hWf_sim, huv', hu', hv', ?_, ?_⟩
  · rw [vertexSet_walkSubgraph]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, hWf_sup, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hzW | rfl, hzH⟩
      · exact Or.inl rfl
      · exact False.elim (hVC_disj z (W.mem_vertexSet_of_mem_support hzW) hzH)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hu'⟩
      · exact ⟨Or.inr (Or.inr rfl), hv'⟩
  · rw [edgeSet_walkSubgraph]
    refine Set.disjoint_left.mpr fun e heP heH => ?_
    simp only [mem_ofPred_eq, hWf_ed, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at heP
    rcases heP with rfl | heW | rfl
    · have hlinkH : H_sub.IsLink e u' x₁ := (hH.isLink_iff heH).mpr he₁
      exact hVC_disj x₁ hx₁ hlinkH.right_mem
    · have heC : e ∈ E(C) := walk_edges_subset_edgeSet W e heW
      have he_del : e ∈ E(deleteVertices G V(H_sub)) := hC_del.edgeSet_mono heC
      obtain ⟨w₁, w₂, hlink_del⟩ := exists_isLink_of_mem_edgeSet he_del
      have hlink_G : G.IsLink e w₁ w₂ := hlink_del.mono hdel_G
      have hlink_H : H_sub.IsLink e w₁ w₂ := (hH.isLink_iff heH).mpr hlink_G
      exact hlink_del.left_mem.2 hlink_H.left_mem
    · have hlinkH : H_sub.IsLink e x₂ v' := (hH.isLink_iff heH).mpr he₂
      exact hVC_disj x₂ hx₂ hlinkH.left_mem

/-- Statement of Graph Minors XV, (7.2) (page 135):
"For $1 \le i < j \le k$, if $\sigma_1 \in Z_i$ and $\sigma_2 \in Z_j$ then $d(\sigma_1,
\sigma_2) \ge \theta - 2(\theta' + 12\mu + 14)$, and so $Z_i \cap Z_j = \emptyset$ and $J_i
\cap J_j \subseteq H$." -/
def GM15Theorem72Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' lam μ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S),
    IsFlatSpan G H η θ_star θ lam μ T_star T →
    HasTangleMetric H θ T d →
    1 ≤ μ → 2 * (θ' + 12 * μ + 14) + μ ≤ θ →
    Injective r →
    (∀ i : Fin k, IsDrawingEye G H η θ T (r i)) →
    (∀ i j : Fin k, i ≠ j → d (r i) (r j) = θ) →
    ∀ i j : Fin k, i ≠ j →
      (∀ σ₁ ∈ eyeAtomZone H d θ' μ (r i), ∀ σ₂ ∈ eyeAtomZone H d θ' μ (r j),
        θ - 2 * (θ' + 12 * μ + 14) ≤ pointDist H d σ₁ σ₂) ∧
      Disjoint (eyeAtomZone H d θ' μ (r i)) (eyeAtomZone H d θ' μ (r j)) ∧
      V(eyeBridgeUnion G H η d θ' μ (r i)) ∩ V(eyeBridgeUnion G H η d θ' μ (r j)) ⊆
        V(η.imageGraph)

/-- **Graph Minors XV, (7.2)** (pages 135–136):
For `i ≠ j`, points in `Z_i` and `Z_j` are at distance `≥ θ - 2(θ' + 12μ + 14)`, `Z_i ∩ Z_j = ∅`,
and `V(J_i) ∩ V(J_j) ⊆ V(η(H))`. -/
theorem theorem_7_2_proof :
    GM15Theorem72Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ θ' lam μ k T_star T d r
    hFlat hMetric hμ1 hθ hr_inj hr_eye hr_dist i j hij
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  obtain ⟨_, hd_refl, _, hd_symm, hd_tri, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  have hriA : r i ∈ H.A := Or.inr (hr_eye i).1
  have hrjA : r j ∈ H.A := Or.inr (hr_eye j).1
  have hd_ij : d (r i) (r j) = θ := hr_dist i j hij
  have hPart1 : ∀ σ₁ ∈ eyeAtomZone H d θ' μ (r i), ∀ σ₂ ∈ eyeAtomZone H d θ' μ (r j),
      θ - 2 * (θ' + 12 * μ + 14) ≤ pointDist H d σ₁ σ₂ := by
    intro σ₁ hσ₁ σ₂ hσ₂
    obtain ⟨a₁, ⟨ha₁A, hd₁⟩, hσa₁⟩ := mem_iUnion₂.mp hσ₁
    obtain ⟨a₂, ⟨ha₂A, hd₂⟩, hσa₂⟩ := mem_iUnion₂.mp hσ₂
    rw [pointDist_eq_of_mem_atom ha₁A ha₂A hσa₁ hσa₂]
    have htri₁ := hd_tri (r i) hriA a₁ ha₁A (r j) hrjA
    have htri₂ := hd_tri a₁ ha₁A a₂ ha₂A (r j) hrjA
    have hsym₂ := hd_symm a₂ ha₂A (r j) hrjA
    omega
  have hPart2 : Disjoint (eyeAtomZone H d θ' μ (r i)) (eyeAtomZone H d θ' μ (r j)) := by
    refine Set.disjoint_left.mpr fun σ hσ₁ hσ₂ => ?_
    have hge := hPart1 σ hσ₁ σ hσ₂
    obtain ⟨a, haA, hσa⟩ := exists_atom_of_point H σ
    rw [pointDist_eq_of_mem_atom haA haA hσa hσa, hd_refl a haA] at hge
    omega
  refine ⟨hPart1, hPart2, fun x ⟨hx₁, hx₂⟩ => ?_⟩
  by_contra hx_not
  simp only [eyeBridgeUnion, vertexSet_subgraphSUnion, mem_iUnion] at hx₁ hx₂
  obtain ⟨B₁, ⟨hB₁, z₁, hz₁B₁, u, ⟨huH, huZ₁⟩, rfl⟩, hxB₁⟩ := hx₁
  obtain ⟨B₂, ⟨hB₂, z₂, hz₂B₂, v, ⟨hvH, hvZ₂⟩, rfl⟩, hxB₂⟩ := hx₂
  have hB_comp : ∀ {B : Graph α β} {u_v : S},
      IsBridge G η.imageGraph B → x ∈ V(B) → u_v ∈ H.V → η.vMap u_v ∈ V(B) →
      ∃ C ∈ graphComponents (deleteVertices G V(η.imageGraph)),
        x ∈ V(C) ∧ ∃ e ∈ E(G), ∃ w ∈ V(C), G.IsLink e w (η.vMap u_v) := by
    intro B u_v hB hxB hu_vH hu_vB
    rcases hB.2.2 with ⟨e, _, w₁, hw₁, w₂, hw₂, _, hVB, _⟩ | ⟨C, hC, hVB, _⟩
    · rw [hVB] at hxB
      rcases hxB with rfl | rfl
      · exact False.elim (hx_not hw₁)
      · exact False.elim (hx_not hw₂)
    · rw [hVB] at hxB hu_vB
      have hxC : x ∈ V(C) := by
        rcases hxB with hxC | ⟨hxH, _⟩
        · exact hxC
        · exact False.elim (hx_not hxH)
      rcases hu_vB with hu_vC | ⟨_, e, heG, w, hwC, hlink⟩
      · exact False.elim ((hC.1.vertexSet_mono hu_vC).2 (η.bijOn_v.mapsTo hu_vH))
      · exact ⟨C, hC, hxC, e, heG, w, hwC, hlink⟩
  obtain ⟨C₁, hC₁, hxC₁, e₁, he₁G, x₁, hx₁C₁, hlink₁⟩ := hB_comp hB₁ hxB₁ huH hz₁B₁
  obtain ⟨C₂, hC₂, hxC₂, e₂, he₂G, x₂, hx₂C₂, hlink₂⟩ := hB_comp hB₂ hxB₂ hvH hz₂B₂
  have hC_eq : C₁ = C₂ := isGraphComponent_eq_of_mem_inter hC₁ hC₂ ⟨x, hxC₁, hxC₂⟩
  rw [← hC_eq] at hx₂C₂
  have huv_ne : u ≠ v := fun hEq =>
    Set.disjoint_left.mp hPart2 huZ₁ (hEq ▸ hvZ₂)
  have hvu_ne : η.vMap u ≠ η.vMap v :=
    fun hEq => huv_ne (η.bijOn_v.injOn huH hvH hEq)
  obtain ⟨P, hP⟩ :=
    exists_isHPathWithEnds_of_component_attachments η.imageGraph_le hC₁
      (η.bijOn_v.mapsTo huH) (η.bijOn_v.mapsTo hvH) hvu_ne hx₁C₁ hx₂C₂ hlink₁.symm hlink₂
  have hdist_uv : μ ≤ d {u} {v} := by
    have hge := hPart1 u huZ₁ v hvZ₂
    rw [pointDist_eq_of_mem_atom (Or.inl (Or.inl ⟨u, huH, rfl⟩))
      (Or.inl (Or.inl ⟨v, hvH, rfl⟩)) (mem_singleton u) (mem_singleton v)] at hge
    dsimp at hge
    omega
  have hord := hFlat.order_ge
  exact not_isMuSteppedSpan_of_isFlatSpan hFlat hMetric (by omega)
    ⟨P, u, v, huH, hvH, hP, hdist_uv⟩

/-- Four distinct vertices `a, b, c, d_v` occurring in cyclic order along a circuit `C` cross on
`C.U`: `PairsCrossOn C.U a c b d_v`. -/
private theorem pairsCrossOn_of_occurInCircuitOrder {S : Type w} [TopologicalSpace S]
    {C : Drawing S} {a b c d_v : S}
    (hnodup : ([a, b, c, d_v]).Nodup) (hord : OccurInCircuitOrder C a b c d_v) :
    PairsCrossOn C.U a c b d_v := by
  obtain ⟨φ, t₁, t₂, t₃, t₄, ht₀, h₁₂, h₂₃, h₃₄, h₄, ha, hb, hc, hd⟩ := hord
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false] at hnodup
  rcases hnodup with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩
  have haU : a ∈ C.U := ha ▸ (φ (Circle.exp t₁)).property
  have hbU : b ∈ C.U := hb ▸ (φ (Circle.exp t₂)).property
  have hcU : c ∈ C.U := hc ▸ (φ (Circle.exp t₃)).property
  have hdU : d_v ∈ C.U := hd ▸ (φ (Circle.exp t₄)).property
  refine ⟨haU, hbU, hcU, hdU, hac, hbd, hab, had, Ne.symm hbc, hcd, fun he => ?_⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let s₁ := t₁ / (2 * Real.pi)
  let s₂ := t₂ / (2 * Real.pi)
  let s₃ := t₃ / (2 * Real.pi)
  let s₄ := t₄ / (2 * Real.pi)
  have hs₁ : 0 ≤ s₁ := div_nonneg ht₀ hpi.le
  have hs₁₂ : s₁ < s₂ := div_lt_div_of_pos_right h₁₂ hpi
  have hs₂₃ : s₂ < s₃ := div_lt_div_of_pos_right h₂₃ hpi
  have hs₃₄ : s₃ < s₄ := div_lt_div_of_pos_right h₃₄ hpi
  have hs₄ : s₄ < s₁ + 1 := by
    have : s₄ < 1 := (div_lt_one hpi).mpr h₄
    linarith
  have hpt : ∀ t : ℝ, circlePt (t / (2 * Real.pi)) = Circle.exp t := fun t => by
    unfold circlePt
    rw [mul_div_cancel₀ t hpi.ne']
  let k : Circle → S := fun z => (φ z).val
  have hkemb : IsEmbedding k := IsEmbedding.subtypeVal.comp φ.isEmbedding
  set C₀ := C.U \ {a, c}
  have hb₀ : b ∈ C₀ := ⟨hbU, by
    rintro (rfl | rfl)
    · exact hab rfl
    · exact hbc rfl⟩
  have hd₀ : d_v ∈ C₀ := ⟨hdU, by
    rintro (rfl | rfl)
    · exact had rfl
    · exact hcd rfl⟩
  have hsub₀ : connectedComponentIn C₀ b ⊆ C₀ := connectedComponentIn_subset _ _
  have hpre : IsPreconnected (k ⁻¹' connectedComponentIn C₀ b) := by
    rw [← hkemb.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    · exact isPreconnected_connectedComponentIn
    · intro y hy
      have hyU : y ∈ C.U := (hsub₀ hy).1
      exact ⟨φ.symm ⟨y, hyU⟩, by simp [k]⟩
  refine circle_no_cross hs₁₂ hs₂₃ hs₃₄ hs₄ hpre ?_ ?_ ?_ ?_
  · intro hm
    have hka : k (circlePt s₁) = a := by dsimp [k, s₁]; rw [hpt]; exact ha
    exact (hsub₀ hm).2 (Or.inl hka)
  · intro hm
    have hkc : k (circlePt s₃) = c := by dsimp [k, s₃]; rw [hpt]; exact hc
    exact (hsub₀ hm).2 (Or.inr hkc)
  · have hkb : k (circlePt s₂) = b := by dsimp [k, s₂]; rw [hpt]; exact hb
    change k (circlePt s₂) ∈ connectedComponentIn C₀ b
    rw [hkb]
    exact mem_connectedComponentIn hb₀
  · have hkd : k (circlePt s₄) = d_v := by dsimp [k, s₄]; rw [hpt]; exact hd
    change k (circlePt s₄) ∈ connectedComponentIn C₀ b
    rw [hkd, he]
    exact mem_connectedComponentIn hd₀

/-- Pulling back a simple walk `W'` in `G` whose edges lie in `E(η.imageGraph)` to a simple walk
`W` in `Γ.toGraph`. -/
private theorem exists_walk_toGraph_of_edges_subset {S : Type w} [TopologicalSpace S]
    {G : Graph α β} {Γ : Drawing S} (η : SpanEmbedding Γ G)
    {u' v' : α} (W' : GraphWalk G u' v') (hW' : W'.IsSimple)
    {a b : S} (ha : a ∈ Γ.V) (hb : b ∈ Γ.V) (hu' : η.vMap a = u') (hv' : η.vMap b = v')
    (hed : ∀ e ∈ W'.edges, e ∈ E(η.imageGraph)) :
    ∃ W : GraphWalk Γ.toGraph a b,
      W.IsSimple ∧ W'.support = W.support.map η.vMap ∧ W'.edges = W.edges.map η.eMap := by
  induction W' generalizing a with
  | @nil u h =>
    have hab : a = b := η.bijOn_v.injOn ha hb (hu'.trans hv'.symm)
    subst hab
    exact ⟨.nil ha, List.nodup_singleton a, congrArg (· :: []) hu'.symm, rfl⟩
  | @cons u w v e' hlink r ih =>
    have hu_not : u ∉ r.support := (List.nodup_cons.mp hW').1
    have hnd_r : r.IsSimple := (List.nodup_cons.mp hW').2
    have he' : e' ∈ E(η.imageGraph) := hed e' List.mem_cons_self
    obtain ⟨e, he, hee'⟩ := η.bijOn_e.surjOn he'
    have hlink_im : η.imageGraph.IsLink (η.eMap e) (η.vMap a) w := by
      rw [hee', hu']
      exact (η.imageGraph_le.isLink_iff he').mpr hlink
    obtain ⟨c, hc, hcw⟩ := η.bijOn_v.surjOn hlink_im.right_mem
    have huw : u ≠ w := fun hEq => hu_not (hEq ▸ r.start_mem_support)
    have hac : a ≠ c := fun hEq => huw (hu'.symm.trans ((congrArg η.vMap hEq).trans hcw))
    have hlink_Γ : Γ.toGraph.IsLink e a c := by
      refine (η.isLink_iff_of_ne he ha hc hac).mp ?_
      rwa [hcw]
    obtain ⟨W_r, hWr_sim, hsup, hed_r⟩ :=
      ih hnd_r hc hcw hv' (fun f hf => hed f (List.mem_cons_of_mem e' hf))
    refine ⟨.cons hlink_Γ W_r, ?_, by simp [hu', hsup], by simp [hee', hed_r]⟩
    unfold GraphWalk.IsSimple at hWr_sim ⊢
    rw [GraphWalk.support_cons, List.nodup_cons]
    refine ⟨?_, hWr_sim⟩
    intro ha_mem
    apply hu_not
    rw [← hu', hsup]
    exact List.mem_map_of_mem ha_mem

/-- Along a walk `W'` in `G₀` starting at `η₀.vMap a` (`a ∈ H.V ∩ closure Λ`) whose edges are
disjoint from `E(η'.imageGraph)` and not all in `E(η₀.imageGraph)`, the first edge outside
`E(η₀.imageGraph)` has its start vertex in `η₀.vMap '' (H.V ∩ closure Λ)`. -/
private theorem exists_first_non_imageGraph_edge {S : Type w} [TopologicalSpace S] [T2Space S]
    {G₀ : Graph α β} {H : Drawing S} {d : Set S → Set S → ℕ} {lam : ℕ} {z Λ : Set S}
    (hZone : IsLambdaZoneAround H d lam z Λ)
    (η₀ : SpanEmbedding H G₀) (η' : SpanEmbedding (clearedSubdrawing H Λ) G₀)
    (hη'_e : ∀ e ∈ (clearedSubdrawing H Λ).E, η'.eMap e = η₀.eMap e)
    {u' v' : α} (W' : GraphWalk G₀ u' v')
    {a : S} (haV : a ∈ H.V) (ha_cl : a ∈ closure Λ) (hu' : η₀.vMap a = u')
    (hnot_H' : ∀ f ∈ W'.edges, f ∉ E(η'.imageGraph))
    (hex : ∃ f ∈ W'.edges, f ∉ E(η₀.imageGraph)) :
    ∃ v ∈ H.V, v ∈ closure Λ ∧ ∃ e x, e ∉ E(η₀.imageGraph) ∧ G₀.IsLink e (η₀.vMap v) x := by
  induction W' generalizing a with
  | nil _ =>
    rcases hex with ⟨_, hf, _⟩
    exact False.elim (List.not_mem_nil hf)
  | @cons u w v e₀ hlink r ih =>
    by_cases he₀ : e₀ ∈ E(η₀.imageGraph)
    · rcases hex with ⟨f, hf, hf_not⟩
      have hex_r : ∃ f ∈ r.edges, f ∉ E(η₀.imageGraph) := by
        rcases List.mem_cons.mp hf with rfl | hfr
        · exact False.elim (hf_not he₀)
        · exact ⟨f, hfr, hf_not⟩
      obtain ⟨f₀, hf₀, hf₀_eq⟩ := η₀.bijOn_e.surjOn he₀
      have hlink_im : η₀.imageGraph.IsLink (η₀.eMap f₀) u w := by
        rw [hf₀_eq]
        exact (η₀.imageGraph_le.isLink_iff he₀).mpr hlink
      obtain ⟨c, hcV, hcw⟩ := η₀.bijOn_v.surjOn hlink_im.right_mem
      have hinc_c : η₀.imageGraph.Inc (η₀.eMap f₀) (η₀.vMap c) := by
        rw [hcw]
        exact ⟨u, hlink_im.symm⟩
      have hc_f₀ : c ∈ closure f₀ := (η₀.inc_iff f₀ hf₀ c hcV).mp hinc_c
      have hf₀_not_H' : f₀ ∉ (clearedSubdrawing H Λ).E := fun hf₀' => by
        apply hnot_H' e₀ List.mem_cons_self
        rw [← hf₀_eq, ← hη'_e f₀ hf₀']
        exact η'.bijOn_e.mapsTo hf₀'
      have hf₀_Λ : f₀ ⊆ Λ := by
        rcases edge_subset_or_subset_compl_of_zone hZone hf₀ with hsub | hcompl
        · exact hsub
        · exfalso
          apply hf₀_not_H'
          rw [(clearedSubdrawing_V_and_E hZone).2]
          exact ⟨hf₀, hcompl⟩
      have hc_cl : c ∈ closure Λ := closure_mono hf₀_Λ hc_f₀
      exact ih hcV hc_cl hcw (fun f hf => hnot_H' f (List.mem_cons_of_mem e₀ hf)) hex_r
    · exact ⟨a, haV, ha_cl, e₀, w, he₀, hu' ▸ hlink⟩

/-- Statement of Graph Minors XV, (7.3) (page 136):
"If there is a* $(3\mu + 3)$*-zone* $\Lambda \subseteq \Sigma$ *for* $H$ *such that* $H \cap
(\Sigma - \Lambda)$ *is rigid and such that* $\Lambda$ *is an eye of* $H \cap (\Sigma -
\Lambda)$ *in* $G_0$ *with respect to the tangle of order* $\theta - 12\mu - 14$ *obtained
from* $\mathcal{T}$ *by clearing* $\Lambda$, *then (S1) holds." -/
def GM15Theorem73Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' lam lam' μ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S)
    (η₀ : SpanEmbedding H (section7G0 G H η d θ' μ r))
    (z Λ : Set S)
    (T₁ : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d₁ : Set S → Set S → ℕ)
    (η' : SpanEmbedding (clearedSubdrawing H Λ) (section7G0 G H η d θ' μ r)),
    IsFlatSpan G H η θ_star θ lam μ T_star T →
    HasTangleMetric H θ T d →
    12 ≤ μ → 4 ≤ lam' → 4 * lam' + μ + 2 ≤ θ' → 6 * μ + 14 < θ' →
    6 * (3 * μ + 3) + 5 * lam' + 3 * μ + 4 ≤ lam →
    θ' + 12 * μ + 14 ≤ θ →
    Injective r →
    (∀ i : Fin k, IsDrawingEye G H η θ T (r i)) →
    (∀ i j : Fin k, i ≠ j → d (r i) (r j) = θ) →
    (∀ v ∈ H.V, η₀.vMap v = η.vMap v) →
    (∀ e ∈ H.E, η₀.eMap e = η.eMap e) →
    IsLambdaZoneAround H d (3 * μ + 3) z Λ →
    IsClearedTangle H T d θ (3 * μ + 3) Λ T₁ d₁ →
    IsRigid (clearedSubdrawing H Λ) →
    (∀ v ∈ (clearedSubdrawing H Λ).V, η'.vMap v = η₀.vMap v) →
    (∀ e ∈ (clearedSubdrawing H Λ).E, η'.eMap e = η₀.eMap e) →
    IsDrawingEye (section7G0 G H η d θ' μ r) (clearedSubdrawing H Λ) η'
      (θ - 4 * (3 * μ + 3) - 2) T₁ Λ →
    Section7S1 S G θ_star T_star k μ lam' θ'

/-- **Graph Minors XV, (7.3)** (pages 136–137):
If there is a `(3μ + 3)`-zone `Λ ⊆ Σ` for `H` such that `H ∩ (Σ - Λ)` is rigid and `Λ` is an eye
of `H ∩ (Σ - Λ)` in `G₀` with respect to the tangle `T₁` obtained from `T` by clearing `Λ`, then
`(S1)` holds.
Proved from `(4.6)`, `(4.7)`, `(5.1)`, `(5.2)`, `(7.1)`, and Graph Minors XI, `(9.1)` and XII,
`(7.7)`, `(7.10)`, `(7.11)`. -/
theorem theorem_7_3_proof
     :
    GM15Theorem73Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ θ' lam lam' μ k T_star T d r η₀ z Λ T₁ d₁ η'
    hFlat hMetric hμ12 hlam'4 hθ' hθ'_gt hlam hθ hr_inj hr_eye hr_dist
    hη₀_v hη₀_e hZone hClear hRigid' hη'_v hη'_e hEyeΛ
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  let H' := clearedSubdrawing H Λ
  let G₀ := section7G0 G H η d θ' μ r
  let lam₁ := 3 * μ + 3
  let θ₁ := θ - (4 * lam₁ + 2)
  have hθ₁_eq : θ - 4 * lam₁ - 2 = θ₁ := by omega
  obtain ⟨_, hd_refl, _, hd_symm, hd_tri, hd_inc⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  obtain ⟨hΛR, hatom'⟩ := clearedSubdrawing_mem_R_and_atom hZone
  have hΛA : Λ ∈ H'.A := Or.inr hΛR
  have hSubH' : H'.IsSubdrawing H := clearedSubdrawing_isSubdrawing H Λ
  have h2cell' : (PaintingOrDrawing.drawing H').IsTwoCell :=
    clearedSubdrawing_isTwoCell hMetric.1.1 hZone
  obtain ⟨hV_H', hE_H'⟩ := clearedSubdrawing_V_and_E hZone
  -- Claim (1): `T₁` is a `(4 * lam₁ + 2)`-compression of `T` in `H'`.
  have hM₁ : HasTangleMetric H' θ₁ T₁ d₁ := hθ₁_eq ▸ hClear.hasMetric
  obtain ⟨_, hd₁_refl, _, hd₁_symm, hd₁_tri, _⟩ := gm11_theorem_9_1 H' θ₁ T₁ d₁ hS hConn hM₁
  have hComp₁ : IsLambdaCompression H H' θ (4 * lam₁ + 2) T T₁ d d₁ := by
    refine ⟨by omega, hMetric, hM₁, fun σ₁ σ₂ => ?_⟩
    obtain ⟨a₁, ha₁, hσ₁⟩ := exists_atom_of_point H σ₁
    obtain ⟨a₂, ha₂, hσ₂⟩ := exists_atom_of_point H σ₂
    obtain ⟨a₁', ha₁', hσ₁'⟩ := exists_atom_of_point H' σ₁
    obtain ⟨a₂', ha₂', hσ₂'⟩ := exists_atom_of_point H' σ₂
    rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂, pointDist_eq_of_mem_atom ha₁' ha₂' hσ₁' hσ₂']
    have hsub₁ := atom_subset_of_isSubdrawing hSubH' ha₁ ha₁' hσ₁ hσ₁'
    have hsub₂ := atom_subset_of_isSubdrawing hSubH' ha₂ ha₂' hσ₂ hσ₂'
    have hle := (hClear.dist_bounds a₁ ha₁ a₂ ha₂ a₁' ha₁' a₂' ha₂' hsub₁ hsub₂).1
    omega
  -- Every atom `a ∈ H.A` with `lam₁ < d z a` belongs to `H'.A`.
  have hAtoms : ∀ a ∈ H.A, lam₁ < d z a → a ∈ H'.A := by
    intro a ha hlt
    have hnot_sub : ¬ a ⊆ closure Λ := fun hsub => by
      have := hZone.dist_le a ha hsub
      omega
    obtain ⟨σ, hσa, hσ_not_cl⟩ := Set.not_subset.mp hnot_sub
    have hσ_not_Λ : σ ∉ Λ := fun h => hσ_not_cl (subset_closure h)
    obtain ⟨a', ha', hσa'⟩ := exists_atom_of_point H' σ
    have ha'_ne : a' ≠ Λ := fun hEq => hσ_not_Λ (hEq ▸ hσa')
    have ha'H : a' ∈ H.A := hatom' a' ha' ha'_ne
    exact atom_eq_of_mem ha ha'H hσa hσa' ▸ ha'
  -- Claim (2): There exists `v ∈ H.V ∩ closure Λ` with `η.vMap v ∈ V(J₀)`, hence `v ∉ Z_i` for all
  -- `i`.
  have hClaim2 : ∃ v ∈ H.V, v ∈ closure Λ ∧ ∀ i : Fin k, v ∉ eyeAtomZone H d θ' μ (r i) := by
    rcases hEyeΛ with
      ⟨_, C, a, b, c, d_v, P₁, P₂, hC_circ, hC_sub, hC_U, haC, hbC, hcC, hdC,
        hnodup, hord, _, hdisj_P, hP₁, hP₂⟩
    have haH' : a ∈ H'.V := hC_sub.1 haC
    have hbH' : b ∈ H'.V := hC_sub.1 hbC
    have hcH' : c ∈ H'.V := hC_sub.1 hcC
    have hdH' : d_v ∈ H'.V := hC_sub.1 hdC
    have haH : a ∈ H.V := hSubH'.1 haH'
    have hbH : b ∈ H.V := hSubH'.1 hbH'
    have hcH : c ∈ H.V := hSubH'.1 hcH'
    have hdH : d_v ∈ H.V := hSubH'.1 hdH'
    have ha_cl : a ∈ closure Λ := (hC_U ▸ C.V_subset_U haC).1
    have hb_cl : b ∈ closure Λ := (hC_U ▸ C.V_subset_U hbC).1
    obtain ⟨W₁₀, hW₁₀_sim, hVP₁, hEP₁⟩ := hP₁.2.1.2
    obtain ⟨W₁', hW₁'_sup, hW₁'_ed⟩ := exists_walk_up_of_le hP₁.2.1.1 W₁₀
    have hW₁'_sim : W₁'.IsSimple := by
      unfold GraphWalk.IsSimple; rw [hW₁'_sup]; exact hW₁₀_sim
    obtain ⟨W₂₀, hW₂₀_sim, hVP₂, hEP₂⟩ := hP₂.2.1.2
    obtain ⟨W₂', hW₂'_sup, hW₂'_ed⟩ := exists_walk_up_of_le hP₂.2.1.1 W₂₀
    have hW₂'_sim : W₂'.IsSimple := by
      unfold GraphWalk.IsSimple; rw [hW₂'_sup]; exact hW₂₀_sim
    have hNotBoth : ¬ ((∀ e ∈ W₁'.edges, e ∈ E(η₀.imageGraph)) ∧
        (∀ e ∈ W₂'.edges, e ∈ E(η₀.imageGraph))) := by
      rintro ⟨hE₁, hE₂⟩
      obtain ⟨W₁, hW₁_sim, hsup₁, hed₁⟩ :=
        exists_walk_toGraph_of_edges_subset η₀ W₁' hW₁'_sim haH hcH
          (hη'_v a haH').symm (hη'_v c hcH').symm hE₁
      obtain ⟨W₂, hW₂_sim, hsup₂, hed₂⟩ :=
        exists_walk_toGraph_of_edges_subset η₀ W₂' hW₂'_sim hbH hdH
          (hη'_v b hbH').symm (hη'_v d_v hdH').symm hE₂
      let Q₁ := walkDrawing H W₁
      let Q₂ := walkDrawing H W₂
      have hQ₁_sub : Q₁.IsSubdrawing H := walkDrawing_isSubdrawing H W₁
      have hQ₂_sub : Q₂.IsSubdrawing H := walkDrawing_isSubdrawing H W₂
      have hQ₁_path : Q₁.IsPathBetween a c := GM11.walkDrawing_isPathBetween H hW₁_sim
      have hQ₂_path : Q₂.IsPathBetween b d_v := GM11.walkDrawing_isPathBetween H hW₂_sim
      have hdisV : Disjoint Q₁.V Q₂.V := by
        rw [walkDrawing_V, walkDrawing_V]
        refine Set.disjoint_left.mpr fun v hv₁ hv₂ => ?_
        have hv₁' : η₀.vMap v ∈ V(P₁) := by
          rw [hVP₁, mem_ofPred_eq, ← hW₁'_sup, hsup₁]
          exact List.mem_map_of_mem hv₁
        have hv₂' : η₀.vMap v ∈ V(P₂) := by
          rw [hVP₂, mem_ofPred_eq, ← hW₂'_sup, hsup₂]
          exact List.mem_map_of_mem hv₂
        exact Set.disjoint_left.mp hdisj_P hv₁' hv₂'
      have hdisU : Disjoint Q₁.U Q₂.U := disjoint_U_of_disjoint_V hQ₁_sub hQ₂_sub hdisV
      have hQ_sub_cl : ∀ {u v : S} {W' : GraphWalk G₀ (η'.vMap u) (η'.vMap v)}
          {W : GraphWalk H.toGraph u v},
          W'.edges = W.edges.map η₀.eMap →
          (∀ f ∈ W'.edges, f ∉ E(η'.imageGraph)) →
          u ∈ C.V → (walkDrawing H W).U ⊆ closure Λ := by
        intro u v W' W hed hdisE huC
        rw [(walkDrawing H W).U_eq, walkDrawing_V, walkDrawing_E]
        have he_sub : ∀ e ∈ W.edges, closure e ⊆ closure Λ := by
          intro e heW
          have heH : e ∈ H.E := walk_edges_subset_edgeSet W e heW
          have he_not_H' : e ∉ H'.E := fun heH' => by
            have he' : η₀.eMap e ∈ W'.edges := hed ▸ List.mem_map_of_mem heW
            have he_im' : η₀.eMap e ∈ E(η'.imageGraph) := by
              rw [← hη'_e e heH']
              exact η'.bijOn_e.mapsTo heH'
            exact hdisE (η₀.eMap e) he' he_im'
          rcases edge_subset_or_subset_compl_of_zone hZone heH with hsub | hcompl
          · exact closure_mono hsub
          · exfalso
            apply he_not_H'
            rw [hE_H']
            exact ⟨heH, hcompl⟩
        refine union_subset ?_ (iUnion₂_subset fun e heW => he_sub e heW)
        have hsup_cl : ∀ {u₀ v₀ : S} (W₀ : GraphWalk H.toGraph u₀ v₀),
            u₀ ∈ closure Λ → (∀ e ∈ W₀.edges, closure e ⊆ closure Λ) →
            ∀ x ∈ W₀.support, x ∈ closure Λ := by
          intro u₀ v₀ W₀
          induction W₀ with
          | nil _ =>
            intro hu₀ _ x hx
            rw [GraphWalk.support_nil, List.mem_singleton] at hx
            exact hx ▸ hu₀
          | @cons u₁ w₁ v₁ e₀ hlink₀ r₀ ih =>
            intro hu₁ he₀ x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · exact hu₁
            · have hw₁ : w₁ ∈ closure e₀ ∩ H.V := by
                rw [hlink₀.2.2.2]
                exact mem_insert_of_mem _ (mem_singleton w₁)
              exact ih (he₀ e₀ List.mem_cons_self hw₁.1)
                (fun e he => he₀ e (List.mem_cons_of_mem e₀ he)) x hxr
        exact fun x hxW => hsup_cl W (hC_U ▸ C.V_subset_U huC).1 he_sub x hxW
      have hNotH'₁ : ∀ f ∈ W₁'.edges, f ∉ E(η'.imageGraph) := fun f hf hf' =>
        Set.disjoint_left.mp hP₁.2.2.2.2.2.2 (hEP₁ ▸ (hW₁'_ed ▸ hf)) hf'
      have hNotH'₂ : ∀ f ∈ W₂'.edges, f ∉ E(η'.imageGraph) := fun f hf hf' =>
        Set.disjoint_left.mp hP₂.2.2.2.2.2.2 (hEP₂ ▸ (hW₂'_ed ▸ hf)) hf'
      have hQ₁_cl : Q₁.U ⊆ closure Λ := hQ_sub_cl hed₁ hNotH'₁ haC
      have hQ₂_cl : Q₂.U ⊆ closure Λ := hQ_sub_cl hed₂ hNotH'₂ hbC
      have hcross_CU : PairsCrossOn C.U a c b d_v :=
        pairsCrossOn_of_occurInCircuitOrder hnodup hord
      have hbd_cl : discBd (closure Λ) = C.U := by
        rw [discBd_closure_eq_subBd hS hZone.isOpenDisc hZone.isOArc_bd hZone.isClosedDisc_closure,
          hC_U]
      obtain ⟨φ₁, -⟩ := GM14.isLine_of_isPathBetween hQ₁_path hcross_CU.2.2.2.2.1
      obtain ⟨φ₂, -⟩ := GM14.isLine_of_isPathBetween hQ₂_path hcross_CU.2.2.2.2.2.1
      have hQ₁_range : Q₁.U = range (fun z : unitInterval => (φ₁ z).val) := by
        ext x
        exact ⟨fun hx => ⟨φ₁.symm ⟨x, hx⟩, by simp⟩, fun ⟨z, hz⟩ => hz ▸ (φ₁ z).property⟩
      have hQ₂_range : Q₂.U = range (fun z : unitInterval => (φ₂ z).val) := by
        ext x
        exact ⟨fun hx => ⟨φ₂.symm ⟨x, hx⟩, by simp⟩, fun ⟨z, hz⟩ => hz ▸ (φ₂ z).property⟩
      have hQ₁_comp : IsCompact Q₁.U := by
        rw [hQ₁_range]; exact isCompact_range (continuous_subtypeVal.comp φ₁.continuous)
      have hQ₂_comp : IsCompact Q₂.U := by
        rw [hQ₂_range]; exact isCompact_range (continuous_subtypeVal.comp φ₂.continuous)
      have hQ₁_conn : IsConnected Q₁.U := by
        rw [hQ₁_range]; exact isConnected_range (continuous_subtypeVal.comp φ₁.continuous)
      have hQ₂_conn : IsConnected Q₂.U := by
        rw [hQ₂_range]; exact isConnected_range (continuous_subtypeVal.comp φ₂.continuous)
      have haQ₁ : a ∈ Q₁.U := Q₁.V_subset_U ((walkDrawing_V H W₁).symm ▸ W₁.start_mem_support)
      have hcQ₁ : c ∈ Q₁.U := Q₁.V_subset_U ((walkDrawing_V H W₁).symm ▸ W₁.end_mem_support)
      have hbQ₂ : b ∈ Q₂.U := Q₂.V_subset_U ((walkDrawing_V H W₂).symm ▸ W₂.start_mem_support)
      have hdQ₂ : d_v ∈ Q₂.U := Q₂.V_subset_U ((walkDrawing_V H W₂).symm ▸ W₂.end_mem_support)
      obtain ⟨x, hx₁, hx₂⟩ := disc_crossing (closure Λ) Q₁.U Q₂.U a c b d_v
        hZone.isClosedDisc_closure hQ₁_cl hQ₂_cl hQ₁_comp hQ₂_comp hQ₁_conn hQ₂_conn
        haQ₁ hcQ₁ hbQ₂ hdQ₂ (hbd_cl.symm ▸ hcross_CU)
      exact Set.disjoint_left.mp hdisU hx₁ hx₂
    have hNotH'₁ : ∀ f ∈ W₁'.edges, f ∉ E(η'.imageGraph) := fun f hf hf' =>
      Set.disjoint_left.mp hP₁.2.2.2.2.2.2 (hEP₁ ▸ (hW₁'_ed ▸ hf)) hf'
    have hNotH'₂ : ∀ f ∈ W₂'.edges, f ∉ E(η'.imageGraph) := fun f hf hf' =>
      Set.disjoint_left.mp hP₂.2.2.2.2.2.2 (hEP₂ ▸ (hW₂'_ed ▸ hf)) hf'
    have hex_v : ∃ v ∈ H.V, v ∈ closure Λ ∧
        ∃ e x, e ∉ E(η₀.imageGraph) ∧ G₀.IsLink e (η₀.vMap v) x := by
      by_cases hE₁ : ∀ e ∈ W₁'.edges, e ∈ E(η₀.imageGraph)
      · have hex₂ : ∃ e ∈ W₂'.edges, e ∉ E(η₀.imageGraph) := by
          by_contra hno
          push Not at hno
          exact hNotBoth ⟨hE₁, hno⟩
        exact exists_first_non_imageGraph_edge hZone η₀ η' hη'_e W₂' hbH hb_cl
          (hη'_v b hbH').symm hNotH'₂ hex₂
      · push Not at hE₁
        exact exists_first_non_imageGraph_edge hZone η₀ η' hη'_e W₁' haH ha_cl
          (hη'_v a haH').symm hNotH'₁ hE₁
    obtain ⟨v, hvH, hv_cl, e, x, he_not_im₀, hlink_e⟩ := hex_v
    have hE_im_eq : E(η₀.imageGraph) = E(η.imageGraph) := by
      rw [← η₀.bijOn_e.image_eq, ← η.bijOn_e.image_eq]
      exact image_congr hη₀_e
    have hJ₀_le_G : remainingBridgeUnion G H η d θ' μ r ≤ G :=
      subgraphSUnion_le (fun _ hB => hB.1.2.1)
    have hPair_le : ∀ Q ∈ ({η.imageGraph, remainingBridgeUnion G H η d θ' μ r} : Set (Graph α β)),
        Q ≤ G := by
      rintro Q (rfl | rfl)
      · exact η.imageGraph_le
      · exact hJ₀_le_G
    have he_G₀ : e ∈ E(G₀) := hlink_e.edge_mem
    have he_J₀ : e ∈ E(remainingBridgeUnion G H η d θ' μ r) := by
      change e ∈ E(subgraphSUnion G {η.imageGraph, remainingBridgeUnion G H η d θ' μ r}) at he_G₀
      rw [edgeSet_subgraphSUnion hPair_le] at he_G₀
      obtain ⟨Q, hQ, heQ⟩ := mem_iUnion₂.mp he_G₀
      rcases hQ with rfl | rfl
      · exact False.elim (he_not_im₀ (hE_im_eq.symm ▸ heQ))
      · exact heQ
    have hG₀_le_G : G₀ ≤ G := subgraphSUnion_le hPair_le
    have hJ₀_le_G₀ : remainingBridgeUnion G H η d θ' μ r ≤ G₀ :=
      le_subgraphSUnion hPair_le (Or.inr rfl)
    have hlink_J₀ : (remainingBridgeUnion G H η d θ' μ r).IsLink e (η₀.vMap v) x :=
      (hJ₀_le_G₀.isLink_iff he_J₀).mpr hlink_e
    have hv_J₀ : η.vMap v ∈ V(remainingBridgeUnion G H η d θ' μ r) := by
      rw [← hη₀_v v hvH]
      exact hlink_J₀.left_mem
    rw [remainingBridgeUnion, vertexSet_subgraphSUnion] at hv_J₀
    obtain ⟨B, ⟨_, hB_disj⟩, hvB⟩ := mem_iUnion₂.mp hv_J₀
    refine ⟨v, hvH, hv_cl, fun i hvi => ?_⟩
    exact Set.disjoint_left.mp hB_disj hvB
      (mem_iUnion.mpr ⟨i, v, ⟨hvH, hvi⟩, rfl⟩)
  obtain ⟨v₀, hv₀H, hv₀_cl, hv₀_not_Z⟩ := hClaim2
  have hv₀A : ({v₀} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v₀, hv₀H, rfl⟩)
  have hzv₀ : d z {v₀} ≤ lam₁ := hZone.dist_le {v₀} hv₀A (singleton_subset_iff.mpr hv₀_cl)
  have hrv₀ : ∀ i : Fin k, θ' + 12 * μ + 14 < d (r i) {v₀} := by
    intro i
    by_contra hle
    exact hv₀_not_Z i (mem_iUnion₂.mpr ⟨{v₀}, ⟨hv₀A, Nat.not_lt.mp hle⟩, mem_singleton v₀⟩)
  -- Claim (3): For `i : Fin k`, `θ' + 9 * μ + 11 < d z (r i)`.
  have hClaim3 : ∀ i : Fin k, θ' + 9 * μ + 11 < d z (r i) := by
    intro i
    have hriA : r i ∈ H.A := Or.inr (hr_eye i).1
    have hgt := hrv₀ i
    have htri := hd_tri (r i) hriA z hZone.z_mem {v₀} hv₀A
    have hsym := hd_symm (r i) hriA z hZone.z_mem
    omega
  have hri_H' : ∀ i : Fin k, r i ∈ H'.R := by
    intro i
    have hriA : r i ∈ H.A := Or.inr (hr_eye i).1
    have hgt := hClaim3 i
    exact region_mem_R_of_mem_A hS (hr_eye i).1 (hAtoms (r i) hriA (by omega))
  have hE_ne : H.E.Nonempty := edges_nonempty_of_tangle hS hMetric.1 (by omega)
  -- Claim (4): For `i : Fin k`, `θ' ≤ d₁ Λ (r i)`.
  have hClaim4 : ∀ i : Fin k, θ' ≤ d₁ Λ (r i) := by
    intro i
    have hriA : r i ∈ H.A := Or.inr (hr_eye i).1
    have hriA' : r i ∈ H'.A := Or.inr (hri_H' i)
    let S_R : Set (Set S) := {r₀ ∈ H.R | r₀ ⊆ Λ}
    have hS_R_fin : S_R.Finite :=
      (GM11.finite_R hS H).subset fun _ h => h.1
    have hv₀_u : v₀ ∈ closure (⋃ r₀ ∈ S_R, r₀) := by
      refine mem_closure_iff.mpr fun O hO hv₀O => ?_
      obtain ⟨x, hxO, hxΛ⟩ := mem_closure_iff.mp hv₀_cl O hO hv₀O
      obtain ⟨y, ⟨hyO, hyΛ⟩, hy_notU⟩ :=
        GM11.exists_notMem_U (Γ := H) hS
          (hO.inter hZone.isOpenDisc.1) ⟨x, hxO, hxΛ⟩
      obtain ⟨r₀, hr₀, hy_r₀⟩ := exists_region_of_notMem hy_notU
      have hr₀_Λ : r₀ ⊆ Λ :=
        atom_subset_of_isSubdrawing hSubH' (Or.inr hr₀) hΛA hy_r₀ hyΛ
      exact ⟨y, hyO, mem_iUnion₂.mpr ⟨r₀, ⟨hr₀, hr₀_Λ⟩, hy_r₀⟩⟩
    rw [hS_R_fin.closure_biUnion] at hv₀_u
    obtain ⟨aσ, ⟨haσR, haσ_sub⟩, hv₀_aσ⟩ := mem_iUnion₂.mp hv₀_u
    have haσA : aσ ∈ H.A := Or.inr haσR
    have hd_v₀_aσ : d {v₀} aσ ≤ 1 := hd_inc.1 hE_ne v₀ hv₀H aσ haσR hv₀_aσ
    have htri := hd_tri (r i) hriA aσ haσA {v₀} hv₀A
    have hsym₁ := hd_symm {v₀} hv₀A aσ haσA
    have hsym₂ := hd_symm (r i) hriA aσ haσA
    have hgt := hrv₀ i
    have hbd := (hClear.dist_bounds aσ haσA (r i) hriA Λ hΛA (r i) hriA' haσ_sub Subset.rfl).1
    omega
  -- Construct the lifted embedding `η'_G : SpanEmbedding H' G`.
  have hJ₀_le_G : remainingBridgeUnion G H η d θ' μ r ≤ G :=
    subgraphSUnion_le (fun _ hB => hB.1.2.1)
  have hPair_le : ∀ Q ∈ ({η.imageGraph, remainingBridgeUnion G H η d θ' μ r} : Set (Graph α β)),
      Q ≤ G := by
    rintro Q (rfl | rfl)
    · exact η.imageGraph_le
    · exact hJ₀_le_G
  have hG₀_le_G : G₀ ≤ G := subgraphSUnion_le hPair_le
  let η'_G : SpanEmbedding H' G :=
    { imageGraph := η'.imageGraph
      vMap := η'.vMap
      eMap := η'.eMap
      imageGraph_le := η'.imageGraph_le.trans hG₀_le_G
      bijOn_v := η'.bijOn_v
      bijOn_e := η'.bijOn_e
      inc_iff := η'.inc_iff }
  have hη'_G_v : ∀ v ∈ H'.V, η'_G.vMap v = η.vMap v :=
    fun v hv => (hη'_v v hv).trans (hη₀_v v (hSubH'.1 hv))
  have hη'_G_e : ∀ e ∈ H'.E, η'_G.eMap e = η.eMap e :=
    fun e he => (hη'_e e he).trans (hη₀_e e (hSubH'.2 he))
  have hV_sub_im : V(η'_G.imageGraph) ⊆ V(η.imageGraph) := by
    rw [← η'.bijOn_v.image_eq, ← η.bijOn_v.image_eq]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hSubH'.1 hv, (hη'_G_v v hv).symm⟩
  have hE_sub_im : E(η'_G.imageGraph) ⊆ E(η.imageGraph) := by
    rw [← η'.bijOn_e.image_eq, ← η.bijOn_e.image_eq]
    rintro _ ⟨e, he, rfl⟩
    exact ⟨e, hSubH'.2 he, (hη'_G_e e he).symm⟩
  -- Claim (5): For `i : Fin k`, `r i` is an eye of `H', T₁` in `G`.
  have hClaim5 : ∀ i : Fin k, IsDrawingEye G H' η'_G θ₁ T₁ (r i) := by
    intro i
    rcases hr_eye i with
      ⟨hri_R, C, a, b, c, d_v, P₁, P₂, hC_circ, hC_sub, hC_U, ha, hb, hc, hd_v,
        hnodup, hord, hFree, hdisj, hP₁, hP₂⟩
    have hri_ne_Λ : r i ≠ Λ := by
      intro hEq
      have hge := hClaim4 i
      rw [← hEq, hd₁_refl (r i) (Or.inr (hri_H' i))] at hge
      omega
    have hdis_ri_Λ : Disjoint (r i) Λ :=
      GM14.disjoint_of_mem_A_ne (Or.inr (hri_H' i)) hΛA hri_ne_Λ
    have hdis_CU_Λ : Disjoint C.U Λ := by
      rw [hC_U]
      refine Set.disjoint_left.mpr fun x hxbd hxΛ => ?_
      obtain ⟨y, hyΛ, hy_ri⟩ := mem_closure_iff.mp hxbd.1 Λ hZone.isOpenDisc.1 hxΛ
      exact Set.disjoint_left.mp hdis_ri_Λ hy_ri hyΛ
    have hC_sub' : C.IsSubdrawing H' := isSubdrawing_clearedSubdrawing hZone hC_sub hdis_CU_Λ
    let X : Set S := {a, b, c, d_v}
    have hX_card : X.ncard ≤ 4 := by
      have h1 := ncard_insert_le a ({b, c, d_v} : Set S)
      have h2 := ncard_insert_le b ({c, d_v} : Set S)
      have h3 := ncard_insert_le c ({d_v} : Set S)
      have h4 : ({d_v} : Set S).ncard = 1 := ncard_singleton d_v
      dsimp [X]
      omega
    have hDistX : ∀ v ∈ X, 2 * X.ncard + 5 * lam₁ + 2 < d z {v} := by
      intro v hvX
      have hvC : v ∈ C.V := by
        rcases hvX with rfl | rfl | rfl | rfl <;> assumption
      have hv_bd : v ∈ subBd (r i) := hC_U ▸ C.V_subset_U hvC
      have hvH : v ∈ H.V := hC_sub.1 hvC
      have hvA : ({v} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v, hvH, rfl⟩)
      have hriA : r i ∈ H.A := Or.inr hri_R
      have hd_rv : d {v} (r i) ≤ 1 := hd_inc.1 hE_ne v hvH (r i) hri_R hv_bd.1
      have htri := hd_tri z hZone.z_mem {v} hvA (r i) hriA
      have hgt := hClaim3 i
      omega
    have hFree' : IsFreeSet H'.toHypergraph T₁ θ₁ X :=
      theorem_4_7_proof H H' θ lam₁ T T₁ d d₁ z X
        hS hConn hMetric hZone.z_mem (by omega) hFree hDistX h2cell' hAtoms hComp₁
    have hPathH' : ∀ {P : Graph α β} {u w : S},
        u ∈ C.V → w ∈ C.V →
        IsHPathWithEnds G η.imageGraph P (η.vMap u) (η.vMap w) →
        IsHPathWithEnds G η'_G.imageGraph P (η'_G.vMap u) (η'_G.vMap w) := by
      intro P u w huC hwC hP
      have huH' : u ∈ H'.V := hC_sub'.1 huC
      have hwH' : w ∈ H'.V := hC_sub'.1 hwC
      have hu_eq : η'_G.vMap u = η.vMap u := hη'_G_v u huH'
      have hw_eq : η'_G.vMap w = η.vMap w := hη'_G_v w hwH'
      rw [hu_eq, hw_eq]
      refine ⟨η'_G.imageGraph_le, hP.2.1, hP.2.2.1,
        hu_eq ▸ η'_G.bijOn_v.mapsTo huH', hw_eq ▸ η'_G.bijOn_v.mapsTo hwH', ?_,
        hP.2.2.2.2.2.2.mono_right hE_sub_im⟩
      refine Subset.antisymm ?_ ?_
      · exact (inter_subset_inter_right _ hV_sub_im).trans (le_of_eq hP.2.2.2.2.2.1)
      · rintro x (rfl | rfl)
        · have hx_in : η.vMap u ∈ V(P) ∩ V(η.imageGraph) :=
            hP.2.2.2.2.2.1.symm ▸ Or.inl rfl
          exact ⟨hx_in.1, hu_eq ▸ η'_G.bijOn_v.mapsTo huH'⟩
        · have hx_in : η.vMap w ∈ V(P) ∩ V(η.imageGraph) :=
            hP.2.2.2.2.2.1.symm ▸ Or.inr rfl
          exact ⟨hx_in.1, hw_eq ▸ η'_G.bijOn_v.mapsTo hwH'⟩
    exact ⟨hri_H' i, C, a, b, c, d_v, P₁, P₂, hC_circ, hC_sub', hC_U, ha, hb, hc, hd_v,
      hnodup, hord, hFree', hdisj, hPathH' ha hc hP₁, hPathH' hb hd_v hP₂⟩
  -- Also `Λ` is an eye of `H', T₁` in `G`.
  have hEyeΛ_G : IsDrawingEye G H' η'_G θ₁ T₁ Λ := by
    rcases hEyeΛ with
      ⟨hΛ_R, C, a, b, c, d_v, P₁, P₂, hC_circ, hC_sub, hC_U, ha, hb, hc, hd_v,
        hnodup, hord, hFree, hdisj, hP₁, hP₂⟩
    have hFree' : IsFreeSet H'.toHypergraph T₁ θ₁ {a, b, c, d_v} := hθ₁_eq ▸ hFree
    have hP₁' : IsHPathWithEnds G η'_G.imageGraph P₁ (η'_G.vMap a) (η'_G.vMap c) :=
      ⟨η'_G.imageGraph_le, ⟨hP₁.2.1.1.trans hG₀_le_G, hP₁.2.1.2⟩, hP₁.2.2⟩
    have hP₂' : IsHPathWithEnds G η'_G.imageGraph P₂ (η'_G.vMap b) (η'_G.vMap d_v) :=
      ⟨η'_G.imageGraph_le, ⟨hP₂.2.1.1.trans hG₀_le_G, hP₂.2.1.2⟩, hP₂.2.2⟩
    exact ⟨hΛ_R, C, a, b, c, d_v, P₁, P₂, hC_circ, hC_sub, hC_U, ha, hb, hc, hd_v,
      hnodup, hord, hFree', hdisj, hP₁', hP₂'⟩
  -- Claim (6): By (4.6) and (5.2), `H', η'_G, T₁` is `(lam', μ)`-flat.
  have hV_rearr : ∀ v ∈ H.V, lam₁ < d z {v} → v ∈ H'.V ∧ η'_G.vMap v = η.vMap v := by
    intro v hv hlt
    have hv' : v ∈ H'.V :=
      vertex_mem_V_of_mem_A hS hv (hAtoms {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩)) hlt)
    exact ⟨hv', hη'_G_v v hv'⟩
  have hE_rearr : ∀ e ∈ H.E, lam₁ < d z e → e ∈ H'.E ∧ η'_G.eMap e = η.eMap e := by
    intro e he hlt
    have he' : e ∈ H'.E :=
      edge_mem_E_of_mem_A hS he (hAtoms e (Or.inl (Or.inr he)) hlt)
    exact ⟨he', hη'_G_e e he'⟩
  have hRearr : IsRearrangedWithin G H H' η η'_G θ_star θ lam₁ T_star T T₁ d d₁ z :=
    theorem_4_6_proof G H H' η η'_G θ_star θ lam₁ T_star T T₁ d d₁ z
      hFlat.isSpan hMetric hZone.z_mem (by omega) (by omega) hRigid' h2cell'
      hAtoms hV_rearr hE_rearr hComp₁
  have hFlat₁ : IsFlatSpan G H' η'_G θ_star θ₁ lam' μ T_star T₁ :=
    theorem_5_2_proof G H H' η η'_G θ_star θ lam lam₁ lam' μ T_star T T₁ d d₁ z
      hFlat (by omega) (by omega) hlam'4 hlam hRearr
  -- Claim (7): Apply (7.1) to `H', η'_G, T₁, d₁` with `k + 1` eyes `Fin.snoc r Λ`.
  let r' : Fin (k + 1) → Set S := Fin.snoc r Λ
  have hr'_inj : Injective r' := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j₀ =>
        exfalso
        simp only [r', Fin.snoc_last, Fin.snoc_castSucc] at hij
        have hge := hClaim4 j₀
        rw [← hij, hd₁_refl Λ hΛA] at hge
        omega
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last =>
        exfalso
        simp only [r', Fin.snoc_last, Fin.snoc_castSucc] at hij
        have hge := hClaim4 i₀
        rw [hij, hd₁_refl Λ hΛA] at hge
        omega
      | cast j₀ =>
        simp only [r', Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hr_inj hij)
  have hr'_eye : ∀ i : Fin (k + 1), IsDrawingEye G H' η'_G θ₁ T₁ (r' i) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [r', Fin.snoc_last]
      exact hEyeΛ_G
    | cast i₀ =>
      simp only [r', Fin.snoc_castSucc]
      exact hClaim5 i₀
  have hr'_dist : ∀ i j : Fin (k + 1), i ≠ j → θ' ≤ d₁ (r' i) (r' j) := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact False.elim (hij rfl)
      | cast j₀ =>
        simp only [r', Fin.snoc_last, Fin.snoc_castSucc]
        exact hClaim4 j₀
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last =>
        simp only [r', Fin.snoc_last, Fin.snoc_castSucc]
        rw [hd₁_symm (r i₀) (Or.inr (hri_H' i₀)) Λ hΛA]
        exact hClaim4 i₀
      | cast j₀ =>
        simp only [r', Fin.snoc_castSucc]
        have hij₀ : i₀ ≠ j₀ := fun h => hij (congrArg Fin.castSucc h)
        have hd_ij := hr_dist i₀ j₀ hij₀
        have hbd := (hClear.dist_bounds (r i₀) (Or.inr (hr_eye i₀).1) (r j₀) (Or.inr (hr_eye j₀).1)
          (r i₀) (Or.inr (hri_H' i₀)) (r j₀) (Or.inr (hri_H' j₀)) Subset.rfl Subset.rfl).1
        omega
  exact theorem_7_1_proof G H' η'_G θ_star θ₁ θ' lam' μ (k + 1) T_star T₁ d₁
    hFlat₁ hM₁ (by omega) hθ' (by omega) (by omega) ⟨r', hr'_inj, hr'_eye, hr'_dist⟩

/-- Statement of Graph Minors XV, (7.4) (page 137):
"If (S1) does not hold, there is a* $\mathcal{T}$*-local 3-segregation* $\mathcal{S}_0$ *of*
$G_0$ *and an arrangement* $\alpha_0$ *of it in* $\Sigma$ *compatible with* $H$." -/
def GM15Theorem74Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' lam lam' μ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S)
    (η₀ : SpanEmbedding H (section7G0 G H η d θ' μ r)),
    IsFlatSpan G H η θ_star θ lam μ T_star T →
    HasTangleMetric H θ T d →
    12 ≤ μ → Even μ → 4 ≤ lam' → 4 * lam' + μ + 2 ≤ θ' → 6 * μ + 14 < θ' →
    6 * (3 * μ + 3) + 5 * lam' + 3 * μ + 4 ≤ lam →
    θ' + 16 * μ + 17 ≤ θ →
    Injective r →
    (∀ i : Fin k, IsDrawingEye G H η θ T (r i)) →
    (∀ i j : Fin k, i ≠ j → d (r i) (r j) = θ) →
    (∀ v ∈ H.V, η₀.vMap v = η.vMap v) →
    (∀ e ∈ H.E, η₀.eMap e = η.eMap e) →
    ¬ IsMuSteppedSpan (section7G0 G H η d θ' μ r) H η₀ d μ →
    ¬ Section7S1 S G θ_star T_star k μ lam' θ' →
    ∃ (S₀ : Set (Society α β)) (α₀_disc : Society α β → Set S) (α₀_pt : α → S),
      IsThreeSegregation (section7G0 G H η d θ' μ r) S₀ ∧
      IsTangleLocal (section7G0 G H η d θ' μ r) H η₀ T S₀ ∧
      IsSurfaceArrangement S₀ α₀_disc α₀_pt ∧
      IsCompatibleWith (section7G0 G H η d θ' μ r) H η₀ S₀ α₀_disc α₀_pt

/-- **Graph Minors XV, (7.4)** (page 137):
If `(S1)` does not hold, there is a `T`-local 3-segregation `S₀` of `G₀` and an arrangement `α₀`
of it in `Σ` compatible with `H`.
Proved from `(7.3)` (`theorem_7_3_proof`) and Graph Minors XIV, `(10.1)`
(`GM14Theorem101Statement`). -/
theorem theorem_7_4_proof
     :
    GM15Theorem74Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ θ' lam lam' μ k T_star T d r η₀
    hFlat hMetric hμ12 hμ_even hlam'4 hθ' hθ'_gt hlam hθ hr_inj hr_eye hr_dist
    hη₀_v hη₀_e hnot_step hnot_S1
  have hClosed : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x => by
      by_contra hx
      exact Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  have h16μ : 16 * μ + 17 ≤ θ := le_trans (Nat.le_add_left _ _) hθ
  have h12μ : θ' + 12 * μ + 14 ≤ θ := by
    have : θ' + 12 * μ + 14 ≤ θ' + 16 * μ + 17 := by omega
    exact this.trans hθ
  have hJ₀_le : remainingBridgeUnion G H η d θ' μ r ≤ G :=
    subgraphSUnion_le (fun _ hB => hB.1.2.1)
  have hPair_le : ∀ Q ∈ ({η.imageGraph, remainingBridgeUnion G H η d θ' μ r} : Set (Graph α β)),
      Q ≤ G := by
    rintro Q (rfl | rfl)
    · exact η.imageGraph_le
    · exact hJ₀_le
  have hG₀_le : section7G0 G H η d θ' μ r ≤ G := subgraphSUnion_le hPair_le
  have hfinV₀ : V(section7G0 G H η d θ' μ r).Finite :=
    hFlat.isSpan.isControlling.isTangle_star.finite_V.subset hG₀_le.vertexSet_mono
  have hfinE₀ : E(section7G0 G H η d θ' μ r).Finite :=
    hFlat.isSpan.isControlling.isTangle_star.finite_E.subset hG₀_le.edgeSet_mono
  apply PaperLib.GraphMinor.GM14.gm14_theorem_10_1.{u, v, w}
      (section7G0 G H η d θ' μ r) H η₀ θ μ T d hClosed hConn hfinV₀ hfinE₀
    hFlat.isSpan.isRigid hMetric hμ12 hμ_even h16μ hnot_step
  intro z Λ T' d' η' hZone hClear hRigid' hη'_v hη'_e hEye
  exact hnot_S1 (theorem_7_3_proof G H η θ_star θ θ' lam lam' μ k
    T_star T d r η₀ z Λ T' d' η'
    hFlat hMetric hμ12 hlam'4 hθ' hθ'_gt hlam h12μ hr_inj hr_eye hr_dist
    hη₀_v hη₀_e hZone hClear hRigid' hη'_v hη'_e hEye)

/-- Data and properties produced by Graph Minors XV, (7.5) (page 138) for an eye `r_i` (`i : Fin
k`). -/
structure Section75EyeData {S : Type w} [TopologicalSpace S] [T2Space S]
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' π beta μ : ℕ) {k : ℕ}
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S)
    (S₀ : Set (Society α β)) (α₀_disc : Society α β → Set S) (α₀_pt : α → S)
    (i : Fin k) where
  /-- The `(3β + 3)`-zone `Λ_i` around `r_i`. -/
  Λ : Set S
  /-- The closed disc `Δ_i ⊆ Σ`. -/
  Δ : Set S
  /-- The cleared `(12β + 14)`-compression `T₁` of `T` in `H ∩ (Σ - Λ_i)`. -/
  T₁ : Set (Hypergraph S (Set S) × Hypergraph S (Set S))
  /-- The metric `d₁` of `T₁`. -/
  d₁ : Set S → Set S → ℕ
  /-- The restricted span embedding of `H ∩ (Σ - Λ_i)` into `G`. -/
  η_Λ : SpanEmbedding (clearedSubdrawing H Λ) G
  /-- The society `(G₀ ∪ J_i, Ω_i)` where `Ω_i` is a natural order of `V(H) ∩ bd(Λ_i)` from
  `bd(Λ_i)`. -/
  soc_Λ : Society α β
  /-- The society `(G_i*, Ω_i*) = (J_i ∪ α₀⁻¹(Δ_i), α₀⁻¹(bd(Δ_i)))`. -/
  soc_star : Society α β
  /-- `Λ_i` is a `(3β + 3)`-zone around `r_i`. -/
  isZone : IsLambdaZoneAround H d (3 * beta + 3) (r i) Λ
  /-- `T₁` is the tangle of order `θ - 4(3β + 3) - 2` obtained by clearing `Λ_i`. -/
  isCleared : IsClearedTangle H T d θ (3 * beta + 3) Λ T₁ d₁
  /-- `H ∩ (Σ - Λ_i), η_Λ, T₁` is a `Σ`-span of order `θ - 4(3β + 3) - 2` obtained from `H, η, T`
  by rearranging within `3β + 3` of `r_i`. -/
  isRearranged : IsRearrangedWithin G H (clearedSubdrawing H Λ) η η_Λ
    θ_star θ (3 * beta + 3) T_star T T₁ d d₁ (r i)
  /-- `(H ∩ (Σ - Λ_i)) ∩ bd(Λ_i)` is a circuit and `bd(Λ_i)` is an `O`-arc. -/
  isCircuit_bd : ((clearedSubdrawing H Λ).interSet (subBd Λ)).IsCircuit
  /-- `Λ_i` is a region of `H ∩ (Σ - Λ_i)`. -/
  mem_R_cleared : Λ ∈ (clearedSubdrawing H Λ).R
  /-- `Δ_i` is a closed disc with `bd(Δ_i)` `α₀`-normal. -/
  isClosedDisc_Δ : IsClosedDisc Δ
  /-- `bd(Δ_i)` is `α₀`-normal. -/
  isNormal_bd : IsArrangementNormal S₀ α₀_disc α₀_pt (subBd Δ)
  /-- `soc_Λ.G ≤ G`. -/
  soc_Λ_le : soc_Λ.G ≤ G
  /-- `soc_Λ.G = G₀ ∪ J_i`. -/
  soc_Λ_G : soc_Λ.G = subgraphUnion G (section7G0 G H η d θ' μ r)
      (eyeBridgeUnion G H η d θ' μ (r i))
  /-- `η_Λ` agrees with `η` on vertices of `H ∩ (Σ - Λ_i)`. -/
  vMap_eq : ∀ v ∈ (clearedSubdrawing H Λ).V, η_Λ.vMap v = η.vMap v
  /-- `η_Λ` agrees with `η` on edges of `H ∩ (Σ - Λ_i)`. -/
  eMap_eq : ∀ e ∈ (clearedSubdrawing H Λ).E, η_Λ.eMap e = η.eMap e
  /-- `soc_Λ.Ω.bar = η_Λ.vMap '' ((clearedSubdrawing H Λ).V ∩ subBd Λ)`. -/
  soc_Λ_bar : soc_Λ.Ω.bar = η_Λ.vMap '' ((clearedSubdrawing H Λ).V ∩ subBd Λ)
  /-- `Ω_i` is a natural order of `V(H) ∩ bd(Λ_i)` from `bd(Λ_i)`. -/
  soc_Λ_natural : ∃ inv_v : α → S,
    (∀ x ∈ soc_Λ.Ω.bar, inv_v x ∈ (clearedSubdrawing H Λ).V ∩ subBd Λ ∧ η_Λ.vMap (inv_v x) = x) ∧
    IsNaturalOrderFrom inv_v soc_Λ.Ω (subBd Λ)
  /-- `G_i* = J_i ∪ α₀⁻¹(Δ_i)`. -/
  soc_star_G : soc_star.G = subgraphUnion G (eyeBridgeUnion G H η d θ' μ (r i))
    (arrangementPullbackGraph (section7G0 G H η d θ' μ r) S₀ α₀_disc α₀_pt Δ)
  /-- `Ω_i* = α₀⁻¹(bd(Δ_i))`. -/
  soc_star_Ω : IsPullbackPerm S₀ α₀_pt (subBd Δ) soc_star.Ω
  /-- `Λ_i ⊆ Δ_i`. -/
  Λ_subset_Δ : Λ ⊆ Δ
  /-- `(i)` `V(J_i ∩ H) ⊆ Δ_i`. -/
  bridge_V_subset_Δ : ∀ v ∈ H.V, η.vMap v ∈ V(eyeBridgeUnion G H η d θ' μ (r i)) → v ∈ Δ
  /-- `(ii)` `d(r_i, x) ≤ 3β + 6` for all `x ∈ A(H)` with `x ∩ Δ_i ≠ ∅`. -/
  dist_le_of_inter_Δ : ∀ x ∈ H.A, (x ∩ Δ).Nonempty → d (r i) x ≤ 3 * beta + 6
  /-- `(iii)` `x ⊆ Δ_i - bd(Δ_i)` for every `x ∈ A(H)` with `d(r_i, x) < β`. -/
  subset_interior_Δ_of_dist_lt : ∀ x ∈ H.A, d (r i) x < beta → x ⊆ Δ \ subBd Δ
  /-- `(iv)` `H ∩ closure(Σ - Δ_i)` has a circuit. -/
  hasCircuit_compl_Δ : ∃ C : Drawing S, C.IsCircuit ∧ C.IsSubdrawing
      (H.interSet (closure (univ \ Δ)))
  /-- `(iv)` `H ∩ closure(Σ - Λ_i)` is rigid (Graph Minors XIV, (9.6)(iii)). The zone `Λ_i` is
  open, so `Σ - Λ_i` is closed and this is `H ∩ (Σ - Λ_i)`. -/
  isRigid_cleared : IsRigid (clearedSubdrawing H Λ)
  /-- Either (a) there is a crooked transaction `P_set` of cardinality `≥ π` in `soc_Λ` whose ends
  are
  free with respect to `T₁` and whose paths are `η(H ∩ (Σ - Λ_i))`-paths, or (b) `soc_star` has no
  crooked transaction of cardinality `π`. -/
  dichotomy :
    (∃ (P_set : Set (Graph α β)) (X : Set S),
      soc_Λ.IsCrookedTransaction P_set ∧
      π ≤ P_set.ncard ∧
      (∀ P ∈ P_set, ∀ a b : α,
        soc_Λ.IsOmegaPathWithEnds P a b →
        IsHPathWithEnds G η_Λ.imageGraph P a b) ∧
      X ⊆ (clearedSubdrawing H Λ).V ∩ subBd Λ ∧
      soc_Λ.transactionEnds P_set = η_Λ.vMap '' X ∧
      IsFreeSet (clearedSubdrawing H Λ).toHypergraph T₁ (θ - 4 * (3 * beta + 3) - 2) X) ∨
    (∀ P_set : Set (Graph α β), soc_star.IsCrookedTransaction P_set → P_set.ncard ≠ π)

attribute [nolint defsWithUnderscore]
  Section75EyeData.η_Λ Section75EyeData.soc_Λ Section75EyeData.soc_star

/-- Statement of Graph Minors XV, (7.5) (page 138):
"For $1 \le i \le k$ there is a $(3\beta + 3)$-zone $\Lambda_i$ around $r_i$ and a closed disc
$\Delta_i \subseteq \Sigma$ with $\text{bd}(\Delta_i)$ $\alpha_0$-normal, with the following
properties:
(i) $\Delta_1, \dots, \Delta_k$ are mutually disjoint, and for $1 \le i \le k$, $V(J_i \cap H)
\subseteq \Delta_i$
(ii) $d(r_i, x) \le 3\beta + 6$ for all $x \in A(H)$ with $x \cap \Delta_i \ne \emptyset$
(iii) $x \subseteq \Delta_i - \text{bd}(\Delta_i)$ for every $x \in A(H)$ with $d(r_i, x) < \beta$
(iv) $H \cap \overline{\Sigma - \Delta_i}$ has a circuit, and $H \cap \overline{\Sigma - \Lambda_i}$
is rigid
(v) for $1 \le i \le k$, one of the following holds:
(a) there is a crooked transaction $\mathcal{P}$ of cardinality $\pi$ in $(G_0 \cup J_i, \Omega_i)$
(where $\Omega_i$ is a natural order of $V(H) \cap \text{bd}(\Lambda_i)$ from
$\text{bd}(\Lambda_i)$)
such that $V(\mathcal{P})$ is free with respect to the $(12\beta + 14)$-compression of
$\mathcal{T}$ in $H \cap (\Sigma - \Lambda_i)$, and each $P \in \mathcal{P}$ meets $H \cap (\Sigma
- \Lambda_i)$ precisely in the ends of $P$
(b) there is no crooked transaction of cardinality $\pi$ in $(J_i \cup \alpha_0^{-1}(\Delta_i),
\alpha_0^{-1}(\text{bd}(\Delta_i)))$." -/
def GM15Theorem75Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' lam π beta μ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S)
    (η₀ : SpanEmbedding H (section7G0 G H η d θ' μ r))
    (S₀ : Set (Society α β)) (α₀_disc : Society α β → Set S) (α₀_pt : α → S),
    IsFlatSpan G H η θ_star θ lam μ T_star T →
    HasTangleMetric H θ T d →
    1 ≤ μ → 2 ≤ π → π ≠ 3 → beta = 2 * π + 8 →
    θ' + 13 * μ + 14 ≤ beta → 16 * beta + 17 ≤ θ → 6 * beta + 12 < θ →
    Injective r →
    (∀ i : Fin k, IsDrawingEye G H η θ T (r i)) →
    (∀ i j : Fin k, i ≠ j → d (r i) (r j) = θ) →
    (∀ v ∈ H.V, η₀.vMap v = η.vMap v) →
    (∀ e ∈ H.E, η₀.eMap e = η.eMap e) →
    IsThreeSegregation (section7G0 G H η d θ' μ r) S₀ →
    IsTangleLocal (section7G0 G H η d θ' μ r) H η₀ T S₀ →
    IsSurfaceArrangement S₀ α₀_disc α₀_pt →
    IsCompatibleWith (section7G0 G H η d θ' μ r) H η₀ S₀ α₀_disc α₀_pt →
    ∃ D : ∀ i : Fin k, Section75EyeData G H η θ_star θ θ' π beta μ T_star T d r S₀ α₀_disc α₀_pt i,
      Pairwise (fun i j : Fin k => Disjoint (D i).Δ (D j).Δ)

/-- If `B` is a bridge of `H_sub` in `G` and `u', v' ∈ V(B) ∩ V(H_sub)` are distinct, then there is
an `H_sub`-path `P` in `G` with ends `u'` and `v'`. -/
theorem exists_isHPathWithEnds_of_isBridge {G H_sub B : Graph α β}
    (hB : IsBridge G H_sub B) {u' v' : α}
    (hu'B : u' ∈ V(B)) (hv'B : v' ∈ V(B))
    (hu'H : u' ∈ V(H_sub)) (hv'H : v' ∈ V(H_sub)) (huv' : u' ≠ v') :
    ∃ P : Graph α β, IsHPathWithEnds G H_sub P u' v' := by
  rcases hB.2.2 with ⟨e, he, w₁, _, w₂, _, hlink_w, hVB, _⟩ | ⟨C, hC, hVB, _⟩
  · rw [hVB] at hu'B hv'B
    have hlink : G.IsLink e u' v' := by
      rcases hu'B with rfl | rfl <;> rcases hv'B with rfl | rfl
      · exact False.elim (huv' rfl)
      · exact hlink_w
      · exact hlink_w.symm
      · exact False.elim (huv' rfl)
    let W : GraphWalk G u' v' := GraphWalk.cons hlink (GraphWalk.nil hlink.right_mem)
    have hW_sup : W.support = [u', v'] := rfl
    have hW_ed : W.edges = [e] := rfl
    have hW_sim : W.IsSimple := by
      unfold GraphWalk.IsSimple
      rw [hW_sup]
      simp [huv']
    refine ⟨walkSubgraph W, hB.1, isGraphPathWithEnds_walkSubgraph hW_sim, huv', hu'H, hv'H, ?_, ?_⟩
    · rw [vertexSet_walkSubgraph, hW_sup]
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
        mem_insert_iff, mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h.elim (fun h₁ => h₁ ▸ hu'H) (fun h₂ => h₂ ▸ hv'H)⟩⟩
    · rw [edgeSet_walkSubgraph, hW_ed]
      refine Set.disjoint_left.mpr fun f hfP hfH => ?_
      simp only [mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hfP
      subst hfP
      exact he.2 hfH
  · rw [hVB] at hu'B hv'B
    have hVC_disj : ∀ w ∈ V(C), w ∉ V(H_sub) := fun w hw => (hC.1.vertexSet_mono hw).2
    have hu'E : ∃ e₁ ∈ E(G), ∃ x₁ ∈ V(C), G.IsLink e₁ x₁ u' := by
      rcases hu'B with hu'C | ⟨_, h⟩
      · exact False.elim (hVC_disj u' hu'C hu'H)
      · exact h
    have hv'E : ∃ e₂ ∈ E(G), ∃ x₂ ∈ V(C), G.IsLink e₂ x₂ v' := by
      rcases hv'B with hv'C | ⟨_, h⟩
      · exact False.elim (hVC_disj v' hv'C hv'H)
      · exact h
    obtain ⟨e₁, _, x₁, hx₁, hlink₁⟩ := hu'E
    obtain ⟨e₂, _, x₂, hx₂, hlink₂⟩ := hv'E
    exact exists_isHPathWithEnds_of_component_attachments hB.1 hC hu'H hv'H huv' hx₁ hx₂
      hlink₁.symm hlink₂

/-- **Graph Minors XV, (7.5), Claim (1)** (page 138):
"For* $1 \le i \le k$, *every* $v \in V(J_i \cap H)$ *satisfies* $d(r_i, v) \le \theta' +
13\mu + 13$." -/
theorem theorem_7_5_claim_1 {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ θ' lam μ k : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {r : Fin k → Set S}
    (hFlat : IsFlatSpan G H η θ_star θ lam μ T_star T)
    (hMetric : HasTangleMetric H θ T d)
    (hμ1 : 1 ≤ μ)
    (hr_eye : ∀ i : Fin k, IsDrawingEye G H η θ T (r i))
    (i : Fin k) {v : S} (hvH : v ∈ H.V)
    (hvJ : η.vMap v ∈ V(eyeBridgeUnion G H η d θ' μ (r i))) :
    d (r i) {v} ≤ θ' + 13 * μ + 13 := by
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  obtain ⟨_, _, _, _, hd_tri, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  simp only [eyeBridgeUnion, vertexSet_subgraphSUnion, mem_iUnion] at hvJ
  obtain ⟨B, ⟨hB, _, ⟨hzB, u, ⟨huH, huZ⟩, rfl⟩⟩, hvB⟩ := hvJ
  obtain ⟨a, ⟨haA, hd_ra⟩, hua⟩ := mem_iUnion₂.mp huZ
  have huA : ({u} : Set S) ∈ H.A := Or.inl (Or.inl ⟨u, huH, rfl⟩)
  have hua_eq : {u} = a := atom_eq_of_mem huA haA (mem_singleton u) hua
  have hd_ru : d (r i) {u} ≤ θ' + 12 * μ + 14 := hua_eq ▸ hd_ra
  by_cases huv : u = v
  · subst huv
    omega
  · have huv_map : η.vMap u ≠ η.vMap v := fun hEq => huv (η.bijOn_v.injOn huH hvH hEq)
    obtain ⟨P, hP⟩ := exists_isHPathWithEnds_of_isBridge hB hzB hvB
      (η.bijOn_v.mapsTo huH) (η.bijOn_v.mapsTo hvH) huv_map
    have hd_uv : d {u} {v} < μ := by
      by_contra hge
      have hord := hFlat.order_ge
      exact not_isMuSteppedSpan_of_isFlatSpan hFlat hMetric (by omega)
        ⟨P, u, v, huH, hvH, hP, Nat.not_lt.mp hge⟩
    have hriA : r i ∈ H.A := Or.inr (hr_eye i).1
    have hvA : ({v} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v, hvH, rfl⟩)
    have htri := hd_tri (r i) hriA {u} huA {v} hvA
    omega

end PaperLib.GraphMinor.GM15
end
