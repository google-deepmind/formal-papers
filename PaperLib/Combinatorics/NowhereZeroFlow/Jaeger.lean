/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.NowhereZeroFlow.Reconfiguration

import PaperLib.Combinatorics.Graph.TreePacking
import PaperLib.Combinatorics.NowhereZeroFlow.Lifting

/-!
# Bridge Obstruction, Characteristic-`2` Flows, and Jaeger's `4`-Flow and `8`-Flow Theorems

This module develops the cut-boundary identity and bridge obstruction for group-valued flows,
characteristic-`2` vertex, cut, and even-subgraph flow characterizations, fundamental-cycle
`ZMod 2`-flows on spanning trees together with dyadic lifting to integer `2 ^ d`-flows, and proves
**Jaeger's `4`-flow theorem** (every `4`-edge-connected finite multigraph admits a nowhere-zero
`(Fin 2 → ZMod 2)`-flow and integer `4`-flow) and **Jaeger's `8`-flow theorem** (every finite
bridgeless multigraph admits a nowhere-zero `(Fin 3 → ZMod 2)`-flow and integer `8`-flow), yielding
the equivalence between bridgelessness and existence of nowhere-zero `8`-flows on finite
multigraphs together with sharpness witnesses on `B_4`, `B_1`, and `K_4`.

## Main declarations

* `Graph.Orientation.sum_boundary_filter_mem`, `Graph.IsBridge.flow_eq_zero`,
  `Graph.IsBridge.not_isNowhereZeroFlow`, `Graph.IsBridge.not_isIntKFlow`: cut-boundary sum
  identity and vanishing of every flow on a bridge.
* `Graph.Orientation.boundary_eq_sum_isNonloopAt_of_add_self_eq_zero`,
  `Graph.Orientation.boundary_eq_sum_inc_of_loopless_of_add_self_eq_zero`,
  `Graph.Orientation.isFlow_iff_forall_sum_inc_eq_zero_of_loopless`,
  `Graph.Orientation.isNowhereZeroFlow_iff_of_loopless`,
  `Graph.Orientation.isFlow_iff_forall_sum_edgeCut_eq_zero_of_add_self_eq_zero`,
  `Graph.Orientation.isFlow_zmod2_iff_isEven_restrict`: characteristic-`2` vertex, cut, and
  even-subgraph flow characterizations.
* `Graph.Orientation.exists_isFlow_zmod2_of_isSpanningTree`,
  `Graph.Orientation.exists_isFlow_int_sign_of_isFlow_zmod2`,
  `Graph.Orientation.exists_isIntKFlow_two_pow_of_isNowhereZeroFlow`,
  `Graph.Orientation.exists_isIntKFlow_four_of_isNowhereZeroFlow`,
  `Graph.Orientation.exists_isIntKFlow_eight_of_isNowhereZeroFlow`: spanning-tree fundamental-cycle
  `ZMod 2`-flows and dyadic lifting to integer `2 ^ d`-, `4`-, and `8`-flows.
* `Graph.Orientation.exists_isNowhereZeroFlow_fin2_zmod2`,
  `Graph.Orientation.exists_isIntKFlow_four`: Jaeger's `4`-flow theorem.
* `Graph.Orientation.exists_isNowhereZeroFlow_fin3_zmod2`,
  `Graph.Orientation.exists_isIntKFlow_eight`,
  `Graph.Orientation.exists_isNowhereZeroFlow_fin3_zmod2_iff_forall_not_isBridge`,
  `Graph.Orientation.exists_isIntKFlow_eight_iff_forall_not_isBridge`,
  `Graph.Orientation.tfae_jaeger_eight_flow`: Jaeger's `8`-flow theorem and the four-way
  bridgeless `8`-flow characterization.
* `Graph.exists_four_le_edgeCut_and_isIntKFlow_four_banana_four`,
  `Graph.not_exists_isIntKFlow_eight_banana_one`,
  `Graph.completeFour_bridgeless_not_isIntKFlow_three_and_isIntKFlow_four`: concrete non-vacuity
  and sharpness witnesses on `B_4`, `B_1`, and `K_4`.

## References

* Jim Geelen, *OpenAI's proof of the Cycle Double Cover Theorem*, arXiv:2607.15399 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Set Function symmDiff
open scoped Graph Sym2

universe u v w

namespace Graph

/-! ### Cut-Boundary Identity, Bridge Obstruction, and Characteristic-`2` Flows -/

section BridgeAndCharTwo

variable {α : Type u} {β : Type v} {A : Type w} {G : Graph α β}

namespace Orientation

private theorem sum_filter_vertex_eq_sum_ite [Fintype V(G)] [Fintype E(G)] [AddCommGroup A]
    (P : α → Prop) [DecidablePred P] (endpt : E(G) → V(G)) [DecidableEq V(G)] (f : E(G) → A) :
    (∑ v : V(G) with P v.val, ∑ e : E(G) with endpt e = v, f e) =
      ∑ e : E(G), if P (endpt e).val then f e else 0 := by
  calc
    (∑ v : V(G) with P v.val, ∑ e : E(G) with endpt e = v, f e) =
        ∑ v : V(G), ∑ e : E(G), if P v.val ∧ endpt e = v then f e else 0 := by
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hp : P v.val <;> simp [hp]
    _ = ∑ e : E(G), ∑ v : V(G),
          if v = endpt e then (if P (endpt e).val then f e else 0) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v = endpt e
      · subst hv; simp
      · have hv' : endpt e ≠ v := Ne.symm hv
        simp [hv, hv']
    _ = ∑ e : E(G), if P (endpt e).val then f e else 0 := by simp

/-- Summing `o.boundary f` over the vertices of `G` lying in `S` yields the net inflow across
`G.edgeCut S` minus the net outflow across `G.edgeCut S`. -/
theorem sum_boundary_filter_mem [Fintype V(G)] [Fintype E(G)] {S : Set α}
    [DecidablePred (· ∈ S)] [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) :
    (∑ v : V(G) with v.val ∈ S, o.boundary f v) =
      (∑ e : E(G) with (o.head e).val ∈ S ∧ (o.tail e).val ∉ S, f e) -
        ∑ e : E(G) with (o.tail e).val ∈ S ∧ (o.head e).val ∉ S, f e := by
  classical
  have hb : ∀ v : V(G), o.boundary f v =
      (∑ e : E(G) with o.head e = v, f e) - ∑ e : E(G) with o.tail e = v, f e :=
    o.boundary_eq_sum f
  simp_rw [hb, Finset.sum_sub_distrib]
  rw [sum_filter_vertex_eq_sum_ite (· ∈ S) o.head f,
    sum_filter_vertex_eq_sum_ite (· ∈ S) o.tail f, ← Finset.sum_sub_distrib]
  simp_rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hh : (o.head e).val ∈ S <;> by_cases ht : (o.tail e).val ∈ S <;> simp [hh, ht]

end Orientation

/-- Every `A`-flow on a finite multigraph vanishes on every bridge of `G`. -/
theorem IsBridge.flow_eq_zero [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    {o : G.Orientation} {e : β} (hb : G.IsBridge e) {f : E(G) → A} (hf : o.IsFlow f) :
    f ⟨e, hb.mem_edgeSet⟩ = 0 := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G); classical
  obtain ⟨S, hS⟩ := isEdgeCut_iff.mp hb.isEdgeCut_singleton
  have hsum := o.sum_boundary_filter_mem (S := S) f
  rw [Finset.sum_eq_zero fun v _ ↦ (o.isFlow_def f).mp hf v] at hsum
  let e₀ : E(G) := ⟨e, hb.mem_edgeSet⟩
  have he₀_cut : e₀.val ∈ G.edgeCut S := hS ▸ mem_singleton e
  have hnot : ∀ d : E(G), d ≠ e₀ → d.val ∉ G.edgeCut S := fun d hd hm ↦
    hd (Subtype.ext (mem_singleton_iff.mp (hS ▸ hm)))
  rcases (o.isLink e₀).mem_edgeCut_iff.mp he₀_cut with ⟨htS, hhS⟩ | ⟨hhS, htS⟩
  · have h1 : (∑ d : E(G) with (o.head d).val ∈ S ∧ (o.tail d).val ∉ S, f d) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        obtain ⟨_, hd⟩ := Finset.mem_filter.mp hd
        exact (if h : d = e₀ then hhS (h ▸ hd.1)
          else hnot d h ((o.isLink d).mem_edgeCut_iff.mpr (.inr hd))).elim
    have h2 : (∑ d : E(G) with (o.tail d).val ∈ S ∧ (o.head d).val ∉ S, f d) = f e₀ :=
      Finset.sum_eq_single e₀
        (fun d hd hde ↦ (hnot d hde ((o.isLink d).mem_edgeCut_iff.mpr
          (.inl (Finset.mem_filter.mp hd).2))).elim)
        fun hn ↦ (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, htS, hhS⟩)).elim
    rw [h1, h2, zero_sub, eq_neg_iff_add_eq_zero, zero_add] at hsum; exact hsum
  · have h1 : (∑ d : E(G) with (o.head d).val ∈ S ∧ (o.tail d).val ∉ S, f d) = f e₀ :=
      Finset.sum_eq_single e₀
        (fun d hd hde ↦ (hnot d hde ((o.isLink d).mem_edgeCut_iff.mpr
          (.inr (Finset.mem_filter.mp hd).2))).elim)
        fun hn ↦ (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hhS, htS⟩)).elim
    have h2 : (∑ d : E(G) with (o.tail d).val ∈ S ∧ (o.head d).val ∉ S, f d) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        obtain ⟨_, hd⟩ := Finset.mem_filter.mp hd
        exact (if h : d = e₀ then htS (h ▸ hd.1)
          else hnot d h ((o.isLink d).mem_edgeCut_iff.mpr (.inl hd))).elim
    rw [h1, h2, sub_zero] at hsum; exact hsum.symm

/-- **Bridge Obstruction**: a finite multigraph containing a bridge admits no nowhere-zero `A`-flow
over any additive commutative group `A`. -/
theorem IsBridge.not_isNowhereZeroFlow [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    {o : G.Orientation} {e : β} (hb : G.IsBridge e) {f : E(G) → A} :
    ¬ o.IsNowhereZeroFlow f := fun hf ↦
  ((o.isNowhereZeroFlow_def f).mp hf).2 ⟨e, hb.mem_edgeSet⟩
    (hb.flow_eq_zero ((o.isNowhereZeroFlow_def f).mp hf).1)

/-- A finite multigraph containing a bridge admits no nowhere-zero integer `k`-flow for any `k`. -/
theorem IsBridge.not_isIntKFlow [Finite V(G)] [Finite E(G)] {o : G.Orientation} {e : β}
    (hb : G.IsBridge e) (k : ℕ) {F : E(G) → ℤ} : ¬ o.IsIntKFlow k F := fun hF ↦
  hb.not_isNowhereZeroFlow ((o.isIntKFlow_def k F).mp hF).1

namespace Orientation

private theorem neg_eq_self_of_add_self_eq_zero [AddCommGroup A] (hchar : ∀ a : A, a + a = 0)
    (a : A) : -a = a :=
  neg_eq_iff_add_eq_zero.mpr (hchar a)

private theorem add_self_eq_zero_of_module_zmod2 [AddCommGroup A] [Module (ZMod 2) A] (a : A) :
    a + a = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    a + a = (1 : ZMod 2) • a + (1 : ZMod 2) • a := by simp
    _ = ((1 : ZMod 2) + 1) • a := (add_smul 1 1 a).symm
    _ = 0 := by rw [h11, zero_smul]

/-- In any additive commutative group `A` of exponent dividing `2` (`∀ a, a + a = 0`), the boundary
`(o.boundary f) v` equals the sum of `f e` over all nonloop edges incident with `v`. -/
theorem boundary_eq_sum_isNonloopAt_of_add_self_eq_zero [Fintype E(G)]
    [DecidableRel G.IsNonloopAt] [AddCommGroup A] (o : G.Orientation)
    (hchar : ∀ a : A, a + a = 0) (f : E(G) → A) (v : V(G)) :
    o.boundary f v = ∑ e : E(G) with G.IsNonloopAt e.val v.val, f e := by
  classical
  rw [o.boundary_eq_sum f v, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [neg_eq_self_of_add_self_eq_zero hchar (f e)]
  by_cases hh : o.head e = v <;> by_cases ht : o.tail e = v
  · have hl : G.IsLoopAt e.val v.val := by
      have hlink := o.isLink e
      rwa [ht, hh, isLink_self_iff] at hlink
    simp [hh, ht, hchar (f e), hl.not_isNonloopAt v.val]
  · have hnl : G.IsNonloopAt e.val v.val := by
      refine ⟨(o.tail e).val, fun htv ↦ ht (Subtype.ext htv), ?_⟩
      have hlink := (o.isLink e).symm
      rwa [hh] at hlink
    simp [hh, ht, hnl]
  · have hnl : G.IsNonloopAt e.val v.val := by
      refine ⟨(o.head e).val, fun hhv ↦ hh (Subtype.ext hhv), ?_⟩
      have hlink := o.isLink e
      rwa [ht] at hlink
    simp [hh, ht, hnl]
  · have hnotinc : ¬ G.Inc e.val v.val := fun hinc ↦ by
      rcases hinc.eq_or_eq_of_isLink (o.isLink e) with hv | hv
      · exact ht (Subtype.ext hv.symm)
      · exact hh (Subtype.ext hv.symm)
    have hnnl : ¬ G.IsNonloopAt e.val v.val := fun hnl ↦ hnotinc hnl.inc
    simp [hh, ht, hnnl]

/-- On a loopless multigraph, in any additive commutative group `A` of exponent dividing `2`,
`(o.boundary f) v` equals the sum of `f e` over all edges incident with `v`. -/
theorem boundary_eq_sum_inc_of_loopless_of_add_self_eq_zero [G.Loopless] [Fintype E(G)]
    [DecidableRel G.Inc] [AddCommGroup A] (o : G.Orientation) (hchar : ∀ a : A, a + a = 0)
    (f : E(G) → A) (v : V(G)) :
    o.boundary f v = ∑ e : E(G) with G.Inc e.val v.val, f e := by
  let _ : DecidableRel G.IsNonloopAt := fun e x ↦
    decidable_of_iff (G.Inc e x) ⟨Inc.isNonloopAt, IsNonloopAt.inc⟩
  rw [o.boundary_eq_sum_isNonloopAt_of_add_self_eq_zero hchar f v]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨IsNonloopAt.inc, Inc.isNonloopAt⟩

/-- On a loopless finite-edge multigraph, an assignment `f : E(G) → A` into a `ZMod 2`-module
(such as `ZMod 2` or `Fin d → ZMod 2`) is a flow if and only if the incident sum vanishes at every
vertex. -/
theorem isFlow_iff_forall_sum_inc_eq_zero_of_loopless [G.Loopless] [Fintype E(G)]
    [DecidableRel G.Inc] [AddCommGroup A] [Module (ZMod 2) A] (o : G.Orientation)
    (f : E(G) → A) :
    o.IsFlow f ↔ ∀ v : V(G), (∑ e : E(G) with G.Inc e.val v.val, f e) = 0 := by
  rw [o.isFlow_def]
  exact forall_congr' fun v ↦ by
    rw [o.boundary_eq_sum_inc_of_loopless_of_add_self_eq_zero add_self_eq_zero_of_module_zmod2 f v]

/-- On a loopless finite-edge multigraph, an assignment `f : E(G) → A` into a `ZMod 2`-module
(such as `ZMod 2` or `Fin d → ZMod 2`) is a nowhere-zero flow if and only if `f` is nowhere zero
and the incident sum vanishes at every vertex. -/
theorem isNowhereZeroFlow_iff_of_loopless [G.Loopless] [Fintype E(G)] [DecidableRel G.Inc]
    [AddCommGroup A] [Module (ZMod 2) A] (o : G.Orientation) (f : E(G) → A) :
    o.IsNowhereZeroFlow f ↔
      (∀ e : E(G), f e ≠ 0) ∧ ∀ v : V(G), (∑ e : E(G) with G.Inc e.val v.val, f e) = 0 := by
  rw [o.isNowhereZeroFlow_def, o.isFlow_iff_forall_sum_inc_eq_zero_of_loopless, and_comm]

private theorem sum_boundary_filter_mem_eq_sum_edgeCut_of_add_self_eq_zero [Fintype V(G)]
    [Fintype E(G)] {S : Set α} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ G.edgeCut S)]
    [AddCommGroup A] (o : G.Orientation) (hchar : ∀ a : A, a + a = 0) (f : E(G) → A) :
    (∑ v : V(G) with v.val ∈ S, o.boundary f v) =
      ∑ e : E(G) with e.val ∈ G.edgeCut S, f e := by
  rw [o.sum_boundary_filter_mem (S := S) f, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [neg_eq_self_of_add_self_eq_zero hchar (f e)]
  have hmem := (o.isLink e).mem_edgeCut_iff (S := S)
  by_cases hh : (o.head e).val ∈ S <;> by_cases ht : (o.tail e).val ∈ S <;> simp [hh, ht, hmem]

/-- **Characteristic-`2` Cut-Sum Flow Characterization**: when `A` has exponent dividing `2`,
`f : E(G) → A` is a flow if and only if its sum across `G.edgeCut S` vanishes for every
`S : Set α`. -/
theorem isFlow_iff_forall_sum_edgeCut_eq_zero_of_add_self_eq_zero [Finite V(G)] [Fintype E(G)]
    [∀ S : Set α, DecidablePred (· ∈ G.edgeCut S)] [AddCommGroup A] (o : G.Orientation)
    (hchar : ∀ a : A, a + a = 0) (f : E(G) → A) :
    o.IsFlow f ↔ ∀ S : Set α, (∑ e : E(G) with e.val ∈ G.edgeCut S, f e) = 0 := by
  let _ := Fintype.ofFinite V(G)
  classical
  rw [o.isFlow_def]
  refine ⟨fun hf S ↦ ?_, fun hcut v ↦ ?_⟩
  · have h := o.sum_boundary_filter_mem_eq_sum_edgeCut_of_add_self_eq_zero (S := S) hchar f
    rw [Finset.sum_eq_zero fun w _ ↦ hf w] at h
    exact (Finset.sum_congr (by ext e; simp only [Finset.mem_filter]) fun _ _ ↦ rfl).trans h.symm
  · have h := o.sum_boundary_filter_mem_eq_sum_edgeCut_of_add_self_eq_zero (S := {v.val}) hchar f
    have hfilt : (Finset.univ.filter fun w : V(G) ↦ w.val ∈ ({v.val} : Set α)) = {v} := by
      ext w; simp [Subtype.ext_iff]
    rw [hfilt, Finset.sum_singleton] at h
    exact h.trans
      ((Finset.sum_congr (by ext e; simp only [Finset.mem_filter]) fun _ _ ↦ rfl).trans
        (hcut {v.val}))

/-- **Characteristic-`2` Even-Subgraph Flow Characterization**: on a finite multigraph `G`, an
assignment `f : E(G) → ZMod 2` is a flow if and only if its support spanning subgraph
`G.restrict {e | ∃ he : e ∈ E(G), f ⟨e, he⟩ ≠ 0}` is even. -/
theorem isFlow_zmod2_iff_isEven_restrict [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    (f : E(G) → ZMod 2) :
    o.IsFlow f ↔ (G.restrict {e | ∃ he : e ∈ E(G), f ⟨e, he⟩ ≠ 0}).IsEven := by
  let _ := Fintype.ofFinite E(G); classical
  let H := G.restrict {e | ∃ he : e ∈ E(G), f ⟨e, he⟩ ≠ 0}
  have _ : Finite V(H) := by rw [vertexSet_restrict]; infer_instance
  have _ : Finite E(H) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  have hchar : ∀ a : ZMod 2, a + a = 0 := by decide
  rw [o.isFlow_iff_forall_sum_edgeCut_eq_zero_of_add_self_eq_zero hchar f,
    H.isEven_iff_forall_even_ncard_edgeCut]
  refine forall_congr' fun S ↦ ?_
  let F : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ e.val ∈ G.edgeCut S ∧ f e ≠ 0
  have hsum_eq : (∑ e : E(G) with e.val ∈ G.edgeCut S, f e) = (F.card : ZMod 2) := by
    have hsplit : (∑ e : E(G) with e.val ∈ G.edgeCut S, f e) = ∑ e ∈ F, (1 : ZMod 2) := by
      simp_rw [F, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases h0 : f e = 0
      · simp [h0]
      · have h1 : f e = 1 := by
          revert h0; generalize f e = x; intro h0
          fin_cases x
          · exact (h0 rfl).elim
          · rfl
        simp [h1]
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_eq : F.card = (H.edgeCut S).ncard := by
    have hsub : H.edgeCut S ⊆ E(G) := H.edgeCut_subset_edgeSet.trans restrict_le.edgeSet_mono
    have hnc : {e : E(G) | e.val ∈ H.edgeCut S}.ncard = (H.edgeCut S).ncard :=
      (Set.ncard_subtype (· ∈ E(G)) (H.edgeCut S)).trans
        (congrArg Set.ncard (inter_eq_left.mpr hsub))
    rw [← hnc, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun e ↦ ?_)
    simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
      H, restrict_le.edgeCut_eq_inter, edgeSet_restrict, mem_inter_iff]
    exact ⟨fun ⟨hcut, hnz⟩ ↦ ⟨⟨e.property, e.property, hnz⟩, hcut⟩, fun ⟨⟨_, _, hnz⟩, hcut⟩ ↦
        ⟨hcut, hnz⟩⟩
  rw [hsum_eq, hcard_eq, ZMod.natCast_eq_zero_iff_even]

end Orientation

end BridgeAndCharTwo

/-! ### Fundamental-Cycle `ZMod 2`-Flows and Dyadic Integer Lifting -/

section FundamentalCycleAndDyadic

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Orientation

private theorem exists_fundamental_directedCycle {S : Set β} (hT : (G.restrict S).IsSpanningTree G)
    {e₀ : β} (he₀E : e₀ ∈ E(G)) (he₀S : e₀ ∉ S) :
    ∃ Q : G.DirectedCycle,
      e₀ ∈ Q.walk.edges ∧ ∀ f ∈ Q.walk.edges, f ≠ e₀ → f ∈ S := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he₀E
  by_cases hxy_eq : x = y
  · subst hxy_eq
    refine ⟨⟨x, hxy.left_mem, hxy.toWalk, hxy.isCycle_toWalk, false⟩, ?_, fun f hf hne ↦ ?_⟩
    · rw [IsLink.edges_toWalk]; simp
    · rw [IsLink.edges_toWalk, List.mem_singleton] at hf
      exact (hne hf).elim
  · have hxS : x ∈ V(G.restrict S) := by rw [vertexSet_restrict]; exact hxy.left_mem
    have hyS : y ∈ V(G.restrict S) := by rw [vertexSet_restrict]; exact hxy.right_mem
    obtain ⟨p, hp⟩ := (hT.isTree.connected.reachable hyS hxS).exists_isPath
    let pG : G.Walk y x := p.mapLe restrict_le
    have hpG : pG.IsPath := hp.mapLe restrict_le
    have hpG_mem : ∀ f ∈ pG.edges, f ∈ S := fun f hf ↦ by
      rw [Walk.edges_mapLe_eq_edges] at hf
      exact (p.edges_subset_edgeSet hf).2
    have he₀_not_pG : e₀ ∉ pG.edges := fun hm ↦ he₀S (hpG_mem e₀ hm)
    have hc : (Walk.cons e₀ hxy pG).IsCycle :=
      (Walk.cons_isCycle_iff e₀ hxy pG).mpr ⟨hpG, he₀_not_pG⟩
    refine ⟨⟨x, hxy.left_mem, Walk.cons e₀ hxy pG, hc, false⟩, by simp, fun f hf hne ↦ ?_⟩
    simp only [Walk.edges_cons, List.mem_cons] at hf
    exact hpG_mem f (hf.resolve_left hne)

/-- **Fundamental-Cycle `ZMod 2`-Flows**: given a spanning tree `G.restrict S` of a finite-edge
multigraph `G` and any co-tree edge subset `U ⊆ E(G) \ S`, there exists a `ZMod 2`-flow
`φ : E(G) → ZMod 2` taking value `1` on `U` and `0` on `(E(G) \ S) \ U`. -/
theorem exists_isFlow_zmod2_of_isSpanningTree [Finite E(G)] (o : G.Orientation)
    {S U : Set β} (hT : (G.restrict S).IsSpanningTree G) (hU : U ⊆ E(G) \ S) :
    ∃ φ : E(G) → ZMod 2, o.IsFlow φ ∧ ∀ e : E(G), e.val ∉ S → (φ e = 1 ↔ e.val ∈ U) := by
  let _ := Fintype.ofFinite E(G)
  classical
  let Usub := {e : E(G) // e.val ∈ U}
  have hQ : ∀ u : Usub, ∃ Q : G.DirectedCycle,
      u.val.val ∈ Q.walk.edges ∧ ∀ f ∈ Q.walk.edges, f ≠ u.val.val → f ∈ S :=
    fun u ↦ exists_fundamental_directedCycle hT u.val.property (hU u.property).2
  choose Q hQ_mem hQ_other using hQ
  let ψ : Usub → E(G) → ZMod 2 := fun u e ↦ ((Q u).indicator o e : ZMod 2)
  have hψ_flow : ∀ u : Usub, o.IsFlow (ψ u) := fun u ↦
    ((Q u).isFlow_indicator o).map (Int.castAddHom (ZMod 2))
  let φ : E(G) → ZMod 2 := fun e ↦ ∑ u : Usub, ψ u e
  refine ⟨φ, (o.isFlow_def φ).mpr fun v ↦ ?_, fun e heS ↦ ?_⟩
  · have hsum := o.boundary_sum (Finset.univ : Finset Usub) ψ v
    have hfn : (∑ u ∈ (Finset.univ : Finset Usub), ψ u) = φ := by
      ext d; simp [φ]
    rw [← hfn, hsum]
    exact Finset.sum_eq_zero fun u _ ↦ (o.isFlow_def (ψ u)).mp (hψ_flow u) v
  · have hterm : ∀ u : Usub, ψ u e = if e = u.val then 1 else 0 := fun u ↦ by
      by_cases heu : e = u.val
      · subst heu
        rcases (Q u).indicator_eq_one_or_neg_one o (hQ_mem u) with h1 | hm1
        · simp [ψ, h1]
        · simp [ψ, hm1]
      · have hnot : e.val ∉ (Q u).walk.edges := fun hm ↦
          heS (hQ_other u e.val hm fun hval ↦ heu (Subtype.ext hval))
        simp [ψ, heu, (Q u).indicator_eq_zero_of_notMem o hnot]
    have hφe : φ e = ∑ u : Usub, if e = u.val then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl fun u _ ↦ hterm u
    rw [hφe]
    by_cases heU : e.val ∈ U
    · refine ⟨fun _ ↦ heU, fun _ ↦ ?_⟩
      rw [Finset.sum_eq_single ⟨e, heU⟩]
      · simp
      · intro u _ hne
        have heu : e ≠ u.val := fun h ↦ hne (Subtype.ext h.symm)
        simp [heu]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · refine ⟨fun h1 ↦ ?_, fun h ↦ (heU h).elim⟩
      have h0 : (∑ u : Usub, if e = u.val then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have heu : e ≠ u.val := fun h ↦ heU (h ▸ u.property)
        simp [heu]
      rw [h0] at h1
      exact absurd h1 (by decide)

private theorem sum_head_extendSubgraph {A : Type w} [AddCommGroup A] {H : Graph α β} [Fintype E(G)]
    [Fintype E(H)] [DecidableEq V(G)] [DecidableEq V(H)] [DecidablePred (· ∈ V(H))]
    (o : G.Orientation) (hHG : H ≤ G) (g : E(H) → A) [DecidablePred (· ∈ E(H))] (v : V(G)) :
    (∑ e : E(G) with o.head e = v, if he : e.val ∈ E(H) then g ⟨e.val, he⟩ else 0) =
      if hv : v.val ∈ V(H) then
        ∑ eH : E(H) with (o.restrict hHG).head eH = ⟨v.val, hv⟩, g eH
      else 0 := by
  split_ifs with hv
  · let vH : V(H) := ⟨v.val, hv⟩
    rw [← Finset.sum_filter_of_ne (p := fun e : E(G) ↦ e.val ∈ E(H))
      (fun e _ hnz ↦ by by_contra hnot; exact hnz (by simp [hnot]))]
    refine Finset.sum_bij (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2⟩)
      (fun e he ↦ ?_) (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
      (fun eH heH ↦ ?_) (fun e he ↦ by simp [(Finset.mem_filter.mp he).2])
    · obtain ⟨he1, _⟩ := Finset.mem_filter.mp he
      rw [Finset.mem_filter] at he1 ⊢
      exact ⟨Finset.mem_univ _, Subtype.ext (by simpa [vH] using congrArg Subtype.val he1.2)⟩
    · rw [Finset.mem_filter] at heH
      exact ⟨⟨eH.val, hHG.edgeSet_mono eH.property⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Subtype.ext (by simpa [vH] using congrArg Subtype.val heH.2)⟩, eH.property⟩, rfl⟩
  · refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.mem_filter] at he
    have henot : e.val ∉ E(H) := fun heH ↦ by
      have hmem := ((o.restrict hHG).head ⟨e.val, heH⟩).property
      rw [coe_restrict_head] at hmem
      have hsub : Set.inclusion hHG.edgeSet_mono ⟨e.val, heH⟩ = e := Subtype.ext rfl
      rw [hsub, he.2] at hmem
      exact hv hmem
    simp [henot]

private theorem isFlow_extendSubgraph {A : Type w} [AddCommGroup A] {H : Graph α β} [Finite E(G)]
    [Finite E(H)] (o : G.Orientation) (hHG : H ≤ G) {g : E(H) → A}
    (hg : (o.restrict hHG).IsFlow g) [DecidablePred (· ∈ E(H))] :
    o.IsFlow (fun e : E(G) ↦ if he : e.val ∈ E(H) then g ⟨e.val, he⟩ else 0) := by
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(H); classical
  refine (o.isFlow_def _).mpr fun v ↦ ?_
  rw [o.boundary_eq_sum]
  have hhead := sum_head_extendSubgraph o hHG g v
  have htail := sum_head_extendSubgraph o.reverse hHG g v
  have hrh : ∀ eH : E(H), (o.reverse.restrict hHG).head eH = (o.restrict hHG).tail eH :=
    fun eH ↦ Subtype.ext (by rw [coe_restrict_head, reverse_head, coe_restrict_tail])
  simp only [reverse_head, hrh] at htail
  rw [hhead, htail]
  split_ifs with hv
  · rw [← (o.restrict hHG).boundary_eq_sum g ⟨v.val, hv⟩]
    exact ((o.restrict hHG).isFlow_def g).mp hg ⟨v.val, hv⟩
  · exact sub_self 0

/-- Every `ZMod 2`-flow `φ : E(G) → ZMod 2` on a finite multigraph lifts to a `{-1, 0, 1}`-valued
integral flow `F : E(G) → ℤ` having the exact same support as `φ`. -/
theorem exists_isFlow_int_sign_of_isFlow_zmod2 [Finite V(G)] [Finite E(G)] {o : G.Orientation}
    {φ : E(G) → ZMod 2} (hφ : o.IsFlow φ) :
    ∃ F : E(G) → ℤ, o.IsFlow F ∧ (∀ e : E(G), F e ∈ ({-1, 0, 1} : Set ℤ)) ∧
      ∀ e : E(G), F e ≠ 0 ↔ φ e ≠ 0 := by
  classical
  let H := G.restrict {e | ∃ he : e ∈ E(G), φ ⟨e, he⟩ ≠ 0}
  have _ : Finite V(H) := by rw [vertexSet_restrict]; infer_instance
  have _ : Finite E(H) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  have hHeven : H.IsEven := (o.isFlow_zmod2_iff_isEven_restrict φ).mp hφ
  obtain ⟨oH, hoH⟩ := hHeven.exists_eulerian_orientation
  let oRes : H.Orientation := o.restrict restrict_le
  let gH : E(H) → ℤ := oH.transportFlow oRes (fun _ ↦ (1 : ℤ))
  have hgH_flow : oRes.IsFlow gH :=
    (oH.isFlow_transportFlow_iff oRes _).mpr ((oH.isEulerian_def).mp hoH)
  let F : E(G) → ℤ := fun e ↦ if he : e.val ∈ E(H) then gH ⟨e.val, he⟩ else 0
  refine ⟨F, isFlow_extendSubgraph o restrict_le hgH_flow, fun e ↦ ?_, fun e ↦ ?_⟩
  · by_cases he : e.val ∈ E(H)
    · have hgH_eq : gH ⟨e.val, he⟩ = oH.relSign oRes ⟨e.val, he⟩ := by
        simp [gH, oH.transportFlow_def]
      rcases oH.relSign_eq_one_or_neg_one oRes ⟨e.val, he⟩ with h1 | hm1
      · simp [F, he, hgH_eq, h1]
      · simp [F, he, hgH_eq, hm1]
    · simp [F, he]
  · have hmemH : e.val ∈ E(H) ↔ φ e ≠ 0 := by simp [H, edgeSet_restrict, e.property]
    by_cases he : e.val ∈ E(H)
    · have hgH_eq : gH ⟨e.val, he⟩ = oH.relSign oRes ⟨e.val, he⟩ := by
        simp [gH, oH.transportFlow_def]
      rcases oH.relSign_eq_one_or_neg_one oRes ⟨e.val, he⟩ with h1 | hm1
      · simp [F, he, hgH_eq, h1, hmemH.mp he]
      · simp [F, he, hgH_eq, hm1, hmemH.mp he]
    · simp [F, he, hmemH.not.mp he]

private theorem dyadic_sum_bound_and_ne_zero :
    ∀ (d : ℕ) (g : Fin d → ℤ), (∀ i, g i ∈ ({-1, 0, 1} : Set ℤ)) →
      |∑ i : Fin d, (2 : ℤ) ^ (i : ℕ) * g i| ≤ (2 : ℤ) ^ d - 1 ∧
        ((∃ i, g i ≠ 0) → ∑ i : Fin d, (2 : ℤ) ^ (i : ℕ) * g i ≠ 0)
  | 0, g, _ => ⟨by simp, fun ⟨i, _⟩ ↦ i.elim0⟩
  | d + 1, g, hg => by
    obtain ⟨hbnd, hnz⟩ := dyadic_sum_bound_and_ne_zero d (fun j ↦ g j.succ) (fun j ↦ hg j.succ)
    have hsplit : (∑ i : Fin (d + 1), (2 : ℤ) ^ (i : ℕ) * g i) =
        g 0 + 2 * ∑ j : Fin d, (2 : ℤ) ^ (j : ℕ) * g j.succ := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Finset.mul_sum]
      refine congrArg (g 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Fin.val_succ, pow_succ', mul_assoc]
    rw [hsplit]
    have hg0 : g 0 = -1 ∨ g 0 = 0 ∨ g 0 = 1 := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hg 0
    have hg0_abs : |g 0| ≤ 1 := by rcases hg0 with h | h | h <;> simp [h]
    refine ⟨?_, fun ⟨i, hi⟩ hsum0 ↦ ?_⟩
    · have htri := abs_add_le (g 0) (2 * ∑ j : Fin d, (2 : ℤ) ^ (j : ℕ) * g j.succ)
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ 2)] at htri
      have hpow : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by ring
      omega
    · rcases hg0 with hm1 | h0 | h1
      · omega
      · have htail0 : (∑ j : Fin d, (2 : ℤ) ^ (j : ℕ) * g j.succ) = 0 := by omega
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact hi h0
        · exact hnz ⟨j, hi⟩ htail0
      · omega

/-- **Dyadic Lifting of `(Fin d → ZMod 2)`-Flows**: any nowhere-zero `(Fin d → ZMod 2)`-flow on a
finite multigraph lifts via weighted binary sums `∑ i, 2 ^ i • F_i` to a nowhere-zero integer
`2 ^ d`-flow. -/
theorem exists_isIntKFlow_two_pow_of_isNowhereZeroFlow [Finite V(G)] [Finite E(G)]
    {o : G.Orientation} {d : ℕ} {f : E(G) → Fin d → ZMod 2} (hf : o.IsNowhereZeroFlow f) :
    ∃ F : E(G) → ℤ, o.IsIntKFlow (2 ^ d) F := by
  obtain ⟨hf_flow, hf_nz⟩ := (o.isNowhereZeroFlow_def f).mp hf
  have hcoord : ∀ i : Fin d,
      ∃ Fi : E(G) → ℤ, o.IsFlow Fi ∧ (∀ e : E(G), Fi e ∈ ({-1, 0, 1} : Set ℤ)) ∧
        ∀ e : E(G), Fi e ≠ 0 ↔ f e i ≠ 0 := by
    intro i
    have hfi : o.IsFlow (fun e ↦ f e i) :=
      hf_flow.map (Pi.evalAddMonoidHom (fun _ : Fin d ↦ ZMod 2) i)
    exact exists_isFlow_int_sign_of_isFlow_zmod2 hfi
  choose Fc hFc_flow hFc_mem hFc_nz using hcoord
  let F : E(G) → ℤ := fun e ↦ ∑ i : Fin d, (2 : ℤ) ^ (i : ℕ) * Fc i e
  refine ⟨F, (o.isIntKFlow_def (2 ^ d) F).mpr ⟨(o.isNowhereZeroFlow_def F).mpr ⟨?_, ?_⟩, ?_⟩⟩
  · refine (o.isFlow_def F).mpr fun v ↦ ?_
    have hfn : F = ∑ i ∈ (Finset.univ : Finset (Fin d)), ((2 : ℤ) ^ (i : ℕ)) • Fc i := by
      ext e; simp [F, zsmul_eq_mul]
    rw [hfn, o.boundary_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [o.boundary_zsmul, (o.isFlow_def (Fc i)).mp (hFc_flow i) v, zsmul_zero]
  · intro e
    have hex : ∃ i : Fin d, Fc i e ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hf_nz e (funext fun i ↦ ?_)
      exact not_ne_iff.mp ((hFc_nz i e).not.mp (not_ne_iff.mpr (hall i)))
    exact (dyadic_sum_bound_and_ne_zero d (fun i ↦ Fc i e) (fun i ↦ hFc_mem i e)).2 hex
  · intro e
    have hbnd := (dyadic_sum_bound_and_ne_zero d (fun i ↦ Fc i e) (fun i ↦ hFc_mem i e)).1
    dsimp only [F]
    push_cast
    omega

/-- Any nowhere-zero `(Fin 2 → ZMod 2)`-flow on a finite multigraph yields a nowhere-zero integer
`4`-flow. -/
theorem exists_isIntKFlow_four_of_isNowhereZeroFlow [Finite V(G)] [Finite E(G)]
    {o : G.Orientation} {f : E(G) → Fin 2 → ZMod 2} (hf : o.IsNowhereZeroFlow f) :
    ∃ F : E(G) → ℤ, o.IsIntKFlow 4 F := by
  simpa using exists_isIntKFlow_two_pow_of_isNowhereZeroFlow hf

/-- Any nowhere-zero `(Fin 3 → ZMod 2)`-flow on a finite multigraph yields a nowhere-zero integer
`8`-flow. -/
theorem exists_isIntKFlow_eight_of_isNowhereZeroFlow [Finite V(G)] [Finite E(G)]
    {o : G.Orientation} {f : E(G) → Fin 3 → ZMod 2} (hf : o.IsNowhereZeroFlow f) :
    ∃ F : E(G) → ℤ, o.IsIntKFlow 8 F := by
  simpa using exists_isIntKFlow_two_pow_of_isNowhereZeroFlow hf

end Orientation

end FundamentalCycleAndDyadic

/-! ### Jaeger's `4`-Flow Theorem -/

section JaegerFourFlow

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem two_mul_ncard_crossPartitionEdgeSet_eq_sum_ncard_edgeCut [Finite V(G)] [Finite E(G)]
    {P : Set (Set α)} (hP : G.IsVertexPartition P) :
    2 * (G.crossPartitionEdgeSet P).ncard =
      ∑ S ∈ hP.finite.toFinset, (G.edgeCut S).ncard := by
  let _ := Fintype.ofFinite E(G)
  classical
  let Pfin : Finset (Set α) := hP.finite.toFinset
  have hnc_sub : ∀ T : Set β, T ⊆ E(G) →
      T.ncard = (Finset.univ.filter fun e : E(G) ↦ e.val ∈ T).card := fun T hT ↦ by
      have h1 : {e : E(G) | e.val ∈ T}.ncard = T.ncard :=
        (Set.ncard_subtype (· ∈ E(G)) T).trans (congrArg Set.ncard (inter_eq_left.mpr hT))
      rw [← h1, ← Set.ncard_coe_finset]
      exact congrArg Set.ncard (Set.ext fun _ ↦ by simp)
  rw [hnc_sub _ (G.crossPartitionEdgeSet_subset_edgeSet P)]
  have hrhs : (∑ S ∈ Pfin, (G.edgeCut S).ncard) =
      ∑ e : E(G), (Pfin.filter fun S ↦ e.val ∈ G.edgeCut S).card := by
    have hstep : ∀ S ∈ Pfin,
        (G.edgeCut S).ncard = ∑ e : E(G), if e.val ∈ G.edgeCut S then 1 else 0 := fun S _ ↦ by
      rw [hnc_sub _ G.edgeCut_subset_edgeSet, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hrhs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
  obtain ⟨Sx, hSxP, hxSx⟩ := hP.exists_mem hxy.left_mem
  obtain ⟨Sy, hSyP, hySy⟩ := hP.exists_mem hxy.right_mem
  have hx_iff : ∀ S ∈ P, x ∈ S ↔ S = Sx := fun S hSP ↦
    ⟨fun hxS ↦ hP.eq_of_mem hSP hSxP hxS hxSx, fun hEq ↦ hEq ▸ hxSx⟩
  have hy_iff : ∀ S ∈ P, y ∈ S ↔ S = Sy := fun S hSP ↦
    ⟨fun hyS ↦ hP.eq_of_mem hSP hSyP hyS hySy, fun hEq ↦ hEq ▸ hySy⟩
  have hcross_iff : e.val ∈ G.crossPartitionEdgeSet P ↔ Sx ≠ Sy := by
    rw [G.mem_crossPartitionEdgeSet_iff_of_isLink hxy]
    exact ⟨fun h hEq ↦ h Sx hSxP ⟨hxSx, hEq ▸ hySy⟩,
      fun hne S hSP ⟨hxS, hyS⟩ ↦ hne ((hx_iff S hSP).mp hxS |>.symm.trans ((hy_iff S hSP).mp hyS))⟩
  by_cases hne : Sx = Sy
  · have hemp : (Pfin.filter fun S ↦ e.val ∈ G.edgeCut S) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun S hSPfin hcut ↦ ?_
      have hSP : S ∈ P := hP.finite.mem_toFinset.mp hSPfin
      rw [hxy.mem_edgeCut_iff, hx_iff S hSP, hy_iff S hSP, hne] at hcut
      rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
    simp [hcross_iff, hne, hemp]
  · have hpair : (Pfin.filter fun S ↦ e.val ∈ G.edgeCut S) = {Sx, Sy} := by
      ext S
      simp only [Finset.mem_filter, Pfin, Set.Finite.mem_toFinset, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨hSP, hcut⟩ ↦ ?_, fun hSxy ↦ ?_⟩
      · rw [hxy.mem_edgeCut_iff, hx_iff S hSP, hy_iff S hSP] at hcut
        exact hcut.elim (.inl ∘ And.left) (.inr ∘ And.left)
      · rcases hSxy with hEq | hEq
        · subst S
          exact ⟨hSxP, hxy.mem_edgeCut_iff.mpr (.inl ⟨hxSx, fun hy ↦ hne ((hy_iff Sx hSxP).mp hy)⟩)⟩
        · subst S
          exact ⟨hSyP, hxy.mem_edgeCut_iff.mpr
            (.inr ⟨hySy, fun hx ↦ hne ((hx_iff Sy hSyP).mp hx).symm⟩)⟩
    simp [hcross_iff, hne, hpair, Finset.card_pair hne]

private theorem exists_pairwiseDisjoint_isSpanningTree_of_two_mul_le_edgeCut [Finite V(G)]
    [Finite E(G)] (hV2 : 2 ≤ V(G).ncard) (d : ℕ)
    (hcut : ∀ S : Set α, S.Nonempty → S ⊂ V(G) → 2 * d ≤ (G.edgeCut S).ncard) :
    ∃ Ts : Fin d → Set β,
      (∀ i, Ts i ⊆ E(G) ∧ (G.restrict (Ts i)).IsSpanningTree G) ∧ Pairwise (Disjoint on Ts) := by
  have hVne : V(G).Nonempty :=
    (Set.ncard_pos (Set.toFinite V(G))).mp (by omega)
  refine (G.exists_pairwiseDisjoint_isSpanningTree_iff hVne d).mpr fun P hP ↦ ?_
  by_cases hP1 : P.ncard ≤ 1
  · have h0 : P.ncard - 1 = 0 := by omega
    simp [h0]
  · have hP2 : 2 ≤ P.ncard := by omega
    have hproper : ∀ S ∈ P, S.Nonempty ∧ S ⊂ V(G) := fun S hSP ↦ by
      refine ⟨hP.nonempty_of_mem hSP, ssubset_iff_subset_ne.mpr ⟨hP.subset_vertexSet hSP, ?_⟩⟩
      rintro rfl
      obtain ⟨A, B, hAP, hBP, hAB⟩ := (Set.one_lt_ncard_iff hP.finite).mp (by omega)
      have hne : ∃ T ∈ P, T ≠ V(G) := by
        by_cases hAV : A = V(G)
        · exact ⟨B, hBP, fun hBV ↦ hAB (hAV.trans hBV.symm)⟩
        · exact ⟨A, hAP, hAV⟩
      obtain ⟨T, hTP, hTV⟩ := hne
      obtain ⟨x, hxT⟩ := hP.nonempty_of_mem hTP
      exact disjoint_left.mp (hP.pairwiseDisjoint hSP hTP hTV.symm)
        (hP.subset_vertexSet hTP hxT) hxT
    have hsum_ge : 2 * d * P.ncard ≤ ∑ S ∈ hP.finite.toFinset, (G.edgeCut S).ncard := by
      have hcard_fin : hP.finite.toFinset.card = P.ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      calc
        2 * d * P.ncard = ∑ _S ∈ hP.finite.toFinset, 2 * d := by
          rw [Finset.sum_const, hcard_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ S ∈ hP.finite.toFinset, (G.edgeCut S).ncard :=
          Finset.sum_le_sum fun S hSfin ↦
            let ⟨hSne, hSssub⟩ := hproper S (hP.finite.mem_toFinset.mp hSfin)
            hcut S hSne hSssub
    have hdouble := two_mul_ncard_crossPartitionEdgeSet_eq_sum_ncard_edgeCut hP
    have hmul_le : 2 * (d * (P.ncard - 1)) ≤ 2 * d * P.ncard := by
      have hsub : P.ncard - 1 ≤ P.ncard := Nat.sub_le P.ncard 1
      calc
        2 * (d * (P.ncard - 1)) = 2 * d * (P.ncard - 1) := (mul_assoc 2 d _).symm
        _ ≤ 2 * d * P.ncard := Nat.mul_le_mul_left (2 * d) hsub
    omega

namespace Orientation

private theorem isFlow_pi_of_forall [Finite E(G)] {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] (o : G.Orientation) {g : ∀ i, E(G) → M i}
    (hg : ∀ i, o.IsFlow (g i)) :
    o.IsFlow (fun e i ↦ g i e) := by
  let _ := Fintype.ofFinite E(G)
  classical
  refine (o.isFlow_def _).mpr fun v ↦ funext fun i ↦ ?_
  have hb := o.boundary_eq_sum (fun e j ↦ g j e) v
  have hbi := o.boundary_eq_sum (g i) v
  have hev := congrFun hb i
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply] at hev ⊢
  rw [hev, ← hbi]
  exact (o.isFlow_def (g i)).mp (hg i) v

private theorem isNowhereZeroFlow_const_of_ncard_vertexSet_le_one [Finite V(G)] [Finite E(G)]
    {M : Type*} [AddCommGroup M] (o : G.Orientation) (hV1 : V(G).ncard ≤ 1) {c : M}
    (hc : c ≠ 0) : o.IsNowhereZeroFlow (fun _ : E(G) ↦ c) := by
  let _ := Fintype.ofFinite E(G)
  classical
  have hsub : V(G).Subsingleton := (Set.ncard_le_one_iff_eq (Set.toFinite V(G))).mp hV1 |>.elim
    (fun hemp ↦ hemp ▸ subsingleton_empty) fun ⟨x, hx⟩ ↦ hx ▸ subsingleton_singleton
  refine (o.isNowhereZeroFlow_def _).mpr ⟨(o.isFlow_def _).mpr fun v ↦ ?_, fun _ ↦ hc⟩
  rw [o.boundary_eq_sum]
  have hht : ∀ e : E(G), o.head e = o.tail e := fun e ↦
    Subtype.ext (hsub (o.head e).property (o.tail e).property)
  have hfilt : (Finset.univ.filter fun e : E(G) ↦ o.head e = v) =
      Finset.univ.filter fun e : E(G) ↦ o.tail e = v := by
    ext e; simp [hht e]
  rw [hfilt, sub_self]

/-- **Jaeger's `4`-Flow Theorem (`(Fin 2 → ZMod 2)` Form)**: every finite multigraph `G` whose
proper nonempty vertex cuts all have size at least `4` admits a nowhere-zero
`(Fin 2 → ZMod 2)`-flow. -/
theorem exists_isNowhereZeroFlow_fin2_zmod2 [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    (hcut : ∀ S : Set α, S.Nonempty → S ⊂ V(G) → 4 ≤ (G.edgeCut S).ncard) :
    ∃ f : E(G) → Fin 2 → ZMod 2, o.IsNowhereZeroFlow f := by
  by_cases hV1 : V(G).ncard ≤ 1
  · refine ⟨fun _ ↦ ![1, 0], isNowhereZeroFlow_const_of_ncard_vertexSet_le_one o hV1 ?_⟩
    intro h0
    have h10 := congrFun h0 0
    simp at h10
  · obtain ⟨Ts, hTs, hdisj⟩ :=
      exists_pairwiseDisjoint_isSpanningTree_of_two_mul_le_edgeCut (G := G) (by omega) 2
        (by simpa using hcut)
    let T₀ := Ts 0
    let T₁ := Ts 1
    have hdisj01 : Disjoint T₀ T₁ := hdisj (by decide : (0 : Fin 2) ≠ 1)
    obtain ⟨φ₀, hφ₀_flow, hφ₀_out⟩ :=
      o.exists_isFlow_zmod2_of_isSpanningTree (U := E(G) \ T₀) (hTs 0).2 Subset.rfl
    let U₁ : Set β := {b ∈ E(G) \ T₁ | ∃ hb : b ∈ E(G), φ₀ ⟨b, hb⟩ = 0}
    obtain ⟨φ₁, hφ₁_flow, hφ₁_out⟩ :=
      o.exists_isFlow_zmod2_of_isSpanningTree (U := U₁) (hTs 1).2 (fun _ hb ↦ hb.1)
    let g : Fin 2 → E(G) → ZMod 2 := fun i e ↦ if i = 0 then φ₀ e else φ₁ e
    have hg_flow : ∀ i : Fin 2, o.IsFlow (g i) := fun i ↦ by
      fin_cases i <;> simpa [g]
    refine ⟨fun e i ↦ g i e, (o.isNowhereZeroFlow_def _).mpr ⟨isFlow_pi_of_forall o hg_flow, ?_⟩⟩
    intro e hf0
    have h0 : φ₀ e = 0 := by simpa [g] using congrFun hf0 0
    have h1 : φ₁ e = 0 := by simpa [g] using congrFun hf0 1
    have heT₀ : e.val ∈ T₀ := by
      by_contra hnotT₀
      have hφ₀1 : φ₀ e = 1 := (hφ₀_out e hnotT₀).mpr ⟨e.property, hnotT₀⟩
      rw [h0] at hφ₀1
      exact absurd hφ₀1 (by decide)
    have he_not_T₁ : e.val ∉ T₁ := disjoint_left.mp hdisj01 heT₀
    have heU₁ : e.val ∈ U₁ := ⟨⟨e.property, he_not_T₁⟩, e.property, h0⟩
    have hφ₁1 : φ₁ e = 1 := (hφ₁_out e he_not_T₁).mpr heU₁
    rw [h1] at hφ₁1
    exact absurd hφ₁1 (by decide)

/-- **Jaeger's `4`-Flow Theorem (Integer `4`-Flow Form)**: every finite multigraph `G` whose proper
nonempty vertex cuts all have size at least `4` admits a nowhere-zero integer `4`-flow. -/
theorem exists_isIntKFlow_four [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    (hcut : ∀ S : Set α, S.Nonempty → S ⊂ V(G) → 4 ≤ (G.edgeCut S).ncard) :
    ∃ F : E(G) → ℤ, o.IsIntKFlow 4 F := by
  obtain ⟨f, hf⟩ := o.exists_isNowhereZeroFlow_fin2_zmod2 hcut
  exact exists_isIntKFlow_four_of_isNowhereZeroFlow hf

end Orientation

end JaegerFourFlow

/-! ### Jaeger's `8`-Flow Theorem and the Bridgeless `8`-Flow Equivalence -/

section JaegerEightFlow

private theorem edgeCut_inter_vertexSet {α : Type u} {β : Type v} (G : Graph α β) (T : Set α) :
    G.edgeCut (V(G) ∩ T) = G.edgeCut T := by
  ext e
  simp only [mem_edgeCut_iff, mem_inter_iff]
  exact ⟨fun ⟨x, y, hxy, ⟨_, hxT⟩, hy⟩ ↦ ⟨x, y, hxy, hxT, fun hyT ↦ hy ⟨hxy.right_mem, hyT⟩⟩,
    fun ⟨x, y, hxy, hxT, hyT⟩ ↦ ⟨x, y, hxy, ⟨hxy.left_mem, hxT⟩, fun ⟨_, hyT'⟩ ↦ hyT hyT'⟩⟩

private theorem edgeCut_preimage_contractProj {α : Type u} {β : Type v} (G : Graph α β)
    (C : Set β) (U : Set (Quotient (G.contractSetoid C))) :
    G.edgeCut (G.contractProj C ⁻¹' U) = (G.contractEdges C).edgeCut U := by
  ext g
  simp only [mem_edgeCut_iff, mem_preimage, contractEdges_isLink]
  constructor
  · rintro ⟨x, y, hxy, hxU, hyU⟩
    have hgC : g ∉ C := fun hgC ↦ by
      have hr : (G.restrict C).Reachable x y := IsLink.reachable (e := g) ⟨hgC, hxy⟩
      have heq : G.contractProj C x = G.contractProj C y :=
        (G.contractProj_eq_iff_reachable_restrict hxy.left_mem).mpr hr
      exact hyU (heq ▸ hxU)
    exact ⟨G.contractProj C x, G.contractProj C y, ⟨x, y, hxy, hgC, rfl, rfl⟩, hxU, hyU⟩
  · rintro ⟨u, v, ⟨x, y, hxy, _, rfl, rfl⟩, hxU, hyU⟩
    exact ⟨x, y, hxy, hxU, hyU⟩

private theorem not_isBridge_contractEdges {α : Type u} {β : Type v} {G : Graph α β}
    (hbridge : ∀ e, ¬ G.IsBridge e) (C : Set β) (f : β) :
    ¬ (G.contractEdges C).IsBridge f := by
  intro hb
  obtain ⟨U, hU⟩ := isEdgeCut_iff.mp hb.isEdgeCut_singleton
  refine hbridge f (isEdgeCut_iff.mpr ⟨G.contractProj C ⁻¹' U, ?_⟩)
  rw [edgeCut_preimage_contractProj, hU]

private theorem exists_edgeCut_contractEdges_of_disjoint {α : Type u} {β : Type v} (G : Graph α β)
    {C : Set β} {T : Set α} (hdisj : Disjoint C (G.edgeCut T)) :
    ∃ U : Set (Quotient (G.contractSetoid C)), (G.contractEdges C).edgeCut U = G.edgeCut T := by
  let T₀ : Set α := V(G) ∩ T
  have hcut_eq : G.edgeCut T₀ = G.edgeCut T := edgeCut_inter_vertexSet G T
  have hres_empty : (G.restrict C).edgeCut T₀ = ∅ := by
    rw [restrict_le.edgeCut_eq_inter, hcut_eq]
    refine eq_empty_iff_forall_notMem.mpr fun g ⟨hgE, hgT⟩ ↦ ?_
    exact disjoint_left.mp hdisj hgE.2 hgT
  let U : Set (Quotient (G.contractSetoid C)) := G.contractProj C '' T₀
  refine ⟨U, ?_⟩
  rw [← edgeCut_preimage_contractProj, ← edgeCut_inter_vertexSet, ← hcut_eq]
  refine congrArg G.edgeCut (Set.ext fun x ↦ ?_)
  simp only [mem_inter_iff, mem_preimage, U, mem_image]
  refine ⟨fun ⟨hxV, a, haT₀, hax⟩ ↦ ?_, fun hxT₀ ↦ ⟨hxT₀.1, x, hxT₀, rfl⟩⟩
  have hr : (G.restrict C).Reachable a x :=
    (G.contractProj_eq_iff_reachable_restrict haT₀.1).mp hax
  exact hr.mem_of_edgeCut_eq_empty hres_empty haT₀

private theorem sum_symmDiff_eq_add_of_add_self_eq_zero {ι γ M : Type*} [Fintype ι]
    [AddCommGroup M] (hchar : ∀ a : M, a + a = 0) (f : ι → M) (val : ι → γ) (X Y : Set γ)
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ X ∆ Y)] :
    (∑ i : ι with val i ∈ X ∆ Y, f i) =
      (∑ i : ι with val i ∈ X, f i) + ∑ i : ι with val i ∈ Y, f i := by
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : val i ∈ X <;> by_cases hy : val i ∈ Y
  · have hxy : val i ∉ X ∆ Y := by rw [Set.mem_symmDiff]; simp [hx, hy]
    simp [hx, hy, hxy, hchar (f i)]
  · have hxy : val i ∈ X ∆ Y := by rw [Set.mem_symmDiff]; simp [hx, hy]
    simp [hx, hy, hxy]
  · have hxy : val i ∈ X ∆ Y := by rw [Set.mem_symmDiff]; simp [hx, hy]
    simp [hx, hy, hxy]
  · have hxy : val i ∉ X ∆ Y := by rw [Set.mem_symmDiff]; simp [hx, hy]
    simp [hx, hy, hxy]

private def doubleEdges {α : Type u} {β : Type v} (G : Graph α β) : Graph α (β × Bool) where
  vertexSet := V(G)
  edgeSet := E(G) ×ˢ Set.univ
  IsLink p x y := G.IsLink p.1 x y
  isLink_symm _ _ := { symm _ _ h := h.symm }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := h1.left_eq_or_eq h2
  edge_mem_iff_exists_isLink p := by simp [G.edge_mem_iff_exists_isLink p.1]
  left_mem_of_isLink _ _ _ h := h.left_mem

private theorem vertexSet_doubleEdges {α : Type u} {β : Type v} (G : Graph α β) :
    V(doubleEdges G) = V(G) := rfl

private theorem edgeSet_doubleEdges {α : Type u} {β : Type v} (G : Graph α β) :
    E(doubleEdges G) = E(G) ×ˢ Set.univ := rfl

private theorem doubleEdges_isLink {α : Type u} {β : Type v} (G : Graph α β) (p : β × Bool)
    (x y : α) : (doubleEdges G).IsLink p x y ↔ G.IsLink p.1 x y := Iff.rfl

private theorem edgeCut_doubleEdges {α : Type u} {β : Type v} (G : Graph α β) (S : Set α) :
    (doubleEdges G).edgeCut S = G.edgeCut S ×ˢ (Set.univ : Set Bool) := by
  ext ⟨e, b⟩
  simp [mem_edgeCut_iff, doubleEdges_isLink]

private theorem isSpanningTree_fst_image_of_doubleEdges {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {B : Set (β × Bool)} (hBE : B ⊆ E(doubleEdges G))
    (hBT : ((doubleEdges G).restrict B).IsSpanningTree (doubleEdges G)) :
    Prod.fst '' B ⊆ E(G) ∧ (G.restrict (Prod.fst '' B)).IsSpanningTree G := by
  let S : Set β := Prod.fst '' B
  have hSE : S ⊆ E(G) := by
    rintro _ ⟨p, hpB, rfl⟩
    exact (hBE hpB).1
  refine ⟨hSE, (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph S, ?_⟩⟩
  have _ : Finite V(G.restrict S) := by rw [vertexSet_restrict]; infer_instance
  have _ : Finite E(G.restrict S) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  have _ : Finite V((doubleEdges G).restrict B) := by
    rw [vertexSet_restrict, vertexSet_doubleEdges]; infer_instance
  have hG2fin : E(doubleEdges G).Finite := (Set.toFinite E(G)).prod Set.finite_univ
  have _ : Finite E((doubleEdges G).restrict B) :=
    (hG2fin.subset restrict_le.edgeSet_mono).to_subtype
  rw [isTree_iff_connected_and_ncard_vertexSet_eq]
  have hinj : Set.InjOn Prod.fst B := fun p₁ hp₁ p₂ hp₂ hp₁₂ ↦ by
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hBE hp₁).1
    have hl₁ : ((doubleEdges G).restrict B).IsLink p₁ x y := ⟨hp₁, hxy⟩
    have hl₂ : ((doubleEdges G).restrict B).IsLink p₂ x y :=
      ⟨hp₂, by rw [doubleEdges_isLink, ← hp₁₂]; exact hxy⟩
    exact (hBT.isTree.isForest.eq_of_isLink hl₁ hl₂).symm
  have hreach : ∀ {x y : α},
      ((doubleEdges G).restrict B).Reachable x y → (G.restrict S).Reachable x y := by
    intro x y hr
    obtain ⟨hx, ⟨w⟩⟩ := reachable_def.mp hr; clear hr
    induction w with
    | nil => exact Reachable.refl (by simpa [vertexSet_doubleEdges] using hx)
    | @cons a b _ p hp w' ih =>
      have hpS : (G.restrict S).IsLink p.1 a b := ⟨⟨p, hp.1, rfl⟩, hp.2⟩
      exact hpS.reachable.trans (ih hp.right_mem)
  refine ⟨connected_iff_forall_reachable.mpr ⟨?_, fun x y hx hy ↦ ?_⟩, ?_⟩
  · simpa [vertexSet_restrict, vertexSet_doubleEdges] using hBT.isTree.nonempty
  · rw [vertexSet_restrict] at hx hy
    exact hreach (hBT.isTree.connected.reachable (by simpa [vertexSet_doubleEdges] using hx)
      (by simpa [vertexSet_doubleEdges] using hy))
  · have hBT_card := hBT.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [vertexSet_restrict, vertexSet_doubleEdges, edgeSet_restrict, inter_eq_right.mpr hBE]
      at hBT_card
    rw [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr hSE, hinj.ncard_image]
    exact hBT_card

private theorem exists_isNowhereZeroFlow_fin3_zmod2_aux :
    ∀ (n : ℕ) {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)]
      (o : G.Orientation), V(G).ncard + E(G).ncard = n → (∀ e, ¬ G.IsBridge e) →
        ∃ f : E(G) → Fin 3 → ZMod 2, o.IsNowhereZeroFlow f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β G _ _ o hn hbridge
    by_cases hV1 : V(G).ncard ≤ 1
    · refine ⟨fun _ ↦ ![1, 0, 0],
        Orientation.isNowhereZeroFlow_const_of_ncard_vertexSet_le_one o hV1 ?_⟩
      intro h0
      have h10 := congrFun h0 0
      simp at h10
    · by_cases hdisc : ∃ S : Set α, S.Nonempty ∧ S ⊂ V(G) ∧ G.edgeCut S = ∅
      · obtain ⟨S, hSne, hSssub, hcut0⟩ := hdisc
        have hSV : S ⊆ V(G) := hSssub.subset
        let S' : Set α := V(G) \ S
        have hS'ne : S'.Nonempty := ne_empty_iff_nonempty.mp fun hemp ↦
          hSssub.ne (Subset.antisymm hSV fun x hxV ↦
            by_contra fun hxS ↦ notMem_empty x (hemp ▸ ⟨hxV, hxS⟩))
        let H₁ := G.induce S
        let H₂ := G.induce S'
        have _ : Finite V(H₁) := ((Set.toFinite V(G)).subset hSV).to_subtype
        have _ : Finite E(H₁) := (Set.toFinite E(G)).subset (induce_le hSV).edgeSet_mono
        have _ : Finite V(H₂) := ((Set.toFinite V(G)).subset sdiff_subset).to_subtype
        have _ : Finite E(H₂) := (Set.toFinite E(G)).subset (induce_le sdiff_subset).edgeSet_mono
        have hSpos : 0 < S.ncard := (Set.ncard_pos ((Set.toFinite V(G)).subset hSV)).mpr hSne
        have hS'pos : 0 < S'.ncard :=
          (Set.ncard_pos ((Set.toFinite V(G)).subset sdiff_subset)).mpr hS'ne
        have hVsplit : S'.ncard + S.ncard = V(G).ncard :=
          Set.ncard_sdiff_add_ncard_of_subset hSV (Set.toFinite V(G))
        have hE1_le : E(H₁).ncard ≤ E(G).ncard :=
          Set.ncard_le_ncard (induce_le hSV).edgeSet_mono (Set.toFinite E(G))
        have hE2_le : E(H₂).ncard ≤ E(G).ncard :=
          Set.ncard_le_ncard (induce_le sdiff_subset).edgeSet_mono (Set.toFinite E(G))
        have hc₁ : H₁ ≤c G := (edgeCut_eq_empty_iff hSV).mp hcut0
        have hc₂ : H₂ ≤c G :=
          (edgeCut_eq_empty_iff sdiff_subset).mp (G.edgeCut_vertexSet_diff (S := S) ▸ hcut0)
        have hb₁ : ∀ e, ¬ H₁.IsBridge e := fun e hb ↦
          hbridge e ((hc₁.isBridge_iff hb.mem_edgeSet).mpr hb)
        have hb₂ : ∀ e, ¬ H₂.IsBridge e := fun e hb ↦
          hbridge e ((hc₂.isBridge_iff hb.mem_edgeSet).mpr hb)
        have hlt₁ : V(H₁).ncard + E(H₁).ncard < n := by
          have hv1 : V(H₁).ncard = S.ncard := rfl
          omega
        have hlt₂ : V(H₂).ncard + E(H₂).ncard < n := by
          have hv2 : V(H₂).ncard = S'.ncard := rfl
          omega
        obtain ⟨f₁, hf₁⟩ := ih _ hlt₁ H₁ (o.restrict (induce_le hSV)) rfl hb₁
        obtain ⟨f₂, hf₂⟩ := ih _ hlt₂ H₂ (o.restrict (induce_le sdiff_subset)) rfl hb₂
        classical
        let g₁ : E(G) → Fin 3 → ZMod 2 := fun e ↦ if he : e.val ∈ E(H₁) then f₁ ⟨e.val, he⟩ else 0
        let g₂ : E(G) → Fin 3 → ZMod 2 := fun e ↦ if he : e.val ∈ E(H₂) then f₂ ⟨e.val, he⟩ else 0
        have hg₁_flow : o.IsFlow g₁ :=
          Orientation.isFlow_extendSubgraph o (induce_le hSV)
            (((o.restrict (induce_le hSV)).isNowhereZeroFlow_def f₁).mp hf₁).1
        have hg₂_flow : o.IsFlow g₂ :=
          Orientation.isFlow_extendSubgraph o (induce_le sdiff_subset)
            (((o.restrict (induce_le sdiff_subset)).isNowhereZeroFlow_def f₂).mp hf₂).1
        refine ⟨g₁ + g₂, (o.isNowhereZeroFlow_def _).mpr ⟨hg₁_flow.add hg₂_flow, fun e ↦ ?_⟩⟩
        obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
        have hnot_cut : e.val ∉ G.edgeCut S := by simp [hcut0]
        rw [hxy.mem_edgeCut_iff] at hnot_cut
        by_cases hxS : x ∈ S
        · have hyS : y ∈ S := by_contra fun hyS ↦ hnot_cut (.inl ⟨hxS, hyS⟩)
          have he₁ : e.val ∈ E(H₁) := ⟨x, y, hxy, hxS, hyS⟩
          have he₂ : e.val ∉ E(H₂) := by
            rintro ⟨x', y', hx'y', ⟨_, hx'nS⟩, ⟨_, hy'nS⟩⟩
            rcases hxy.eq_and_eq_or_eq_and_eq hx'y' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hx'nS hxS
            · exact hy'nS hxS
          simp [g₁, g₂, he₁, he₂,
            (((o.restrict (induce_le hSV)).isNowhereZeroFlow_def f₁).mp hf₁).2 ⟨e.val, he₁⟩]
        · have hy_notS : y ∉ S := fun hyS ↦ hnot_cut (.inr ⟨hyS, hxS⟩)
          have he₂ : e.val ∈ E(H₂) := ⟨x, y, hxy, ⟨hxy.left_mem, hxS⟩, ⟨hxy.right_mem, hy_notS⟩⟩
          have he₁ : e.val ∉ E(H₁) := by
            rintro ⟨x', y', hx'y', hx'S, hy'S⟩
            rcases hxy.eq_and_eq_or_eq_and_eq hx'y' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxS hx'S
            · exact hxS hy'S
          simp [g₁, g₂, he₁, he₂,
            (((o.restrict (induce_le sdiff_subset)).isNowhereZeroFlow_def f₂).mp hf₂).2 ⟨e.val,
                he₂⟩]
      · have hcut_ge_two : ∀ S : Set α, S.Nonempty → S ⊂ V(G) → 2 ≤ (G.edgeCut S).ncard := by
          intro S hSne hSssub
          have hne_empty : (G.edgeCut S).Nonempty := ne_empty_iff_nonempty.mp fun h0 ↦
            hdisc ⟨S, hSne, hSssub, h0⟩
          have hfin_cut : (G.edgeCut S).Finite :=
            (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
          have hpos : 0 < (G.edgeCut S).ncard := (Set.ncard_pos hfin_cut).mpr hne_empty
          have hne1 : (G.edgeCut S).ncard ≠ 1 := fun h1 ↦ by
            obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
            exact hbridge e (isEdgeCut_iff.mpr ⟨S, he⟩)
          omega
        by_cases hcut2 : ∃ S : Set α, S.Nonempty ∧ S ⊂ V(G) ∧ (G.edgeCut S).ncard = 2
        · obtain ⟨S, _, _, hS2⟩ := hcut2
          obtain ⟨e₁, e₂, he₁₂, hS_eq⟩ := Set.ncard_eq_two.mp hS2
          have he₁E : e₁ ∈ E(G) := G.edgeCut_subset_edgeSet (hS_eq ▸ mem_insert e₁ {e₂})
          have he₂E : e₂ ∈ E(G) :=
            G.edgeCut_subset_edgeSet (hS_eq ▸ mem_insert_of_mem e₁ (mem_singleton e₂))
          let G' := G.contractEdges {e₂}
          have _ : Finite V(G') := by
            rw [vertexSet_contractEdges]
            exact ((Set.toFinite V(G)).image (G.contractProj {e₂})).to_subtype
          have _ : Finite E(G') := by
            rw [edgeSet_contractEdges]
            exact ((Set.toFinite E(G)).sdiff).to_subtype
          have hV'_le : V(G').ncard ≤ V(G).ncard := by
            rw [vertexSet_contractEdges]
            exact Set.ncard_image_le (Set.toFinite V(G))
          have hE'_lt : E(G').ncard < E(G).ncard := by
            have hstep := Set.ncard_sdiff_singleton_add_one he₂E (Set.toFinite E(G))
            rw [edgeSet_contractEdges]
            omega
          obtain ⟨f', hf'⟩ := ih (V(G').ncard + E(G').ncard) (by omega) G'
            (Orientation.ofEdgeEnds G') rfl (not_isBridge_contractEdges hbridge {e₂})
          let _ := Fintype.ofFinite E(G)
          let _ := Fintype.ofFinite E(G')
          classical
          let o' := Orientation.ofEdgeEnds G'
          obtain ⟨hf'_flow, hf'_nz⟩ := (o'.isNowhereZeroFlow_def f').mp hf'
          have hchar : ∀ a : Fin 3 → ZMod 2, a + a = 0 :=
            Orientation.add_self_eq_zero_of_module_zmod2
          let e₁' : E(G') := ⟨e₁, by rw [edgeSet_contractEdges]; exact ⟨he₁E, he₁₂⟩⟩
          let f : E(G) → Fin 3 → ZMod 2 := fun e ↦
            if he : e.val = e₂ then f' e₁'
            else f' ⟨e.val, by rw [edgeSet_contractEdges]; exact ⟨e.property, he⟩⟩
          have hf_nz : ∀ e : E(G), f e ≠ 0 := fun e ↦ by
            by_cases he : e.val = e₂ <;> simp [f, he, hf'_nz]
          have hf_cut_avoid : ∀ T : Set α, e₂ ∉ G.edgeCut T →
              (∑ e : E(G) with e.val ∈ G.edgeCut T, f e) = 0 := by
            intro T he₂T
            obtain ⟨U, hU⟩ := exists_edgeCut_contractEdges_of_disjoint G (C := {e₂})
              (disjoint_singleton_left.mpr he₂T)
            have hsum' := (o'.isFlow_iff_forall_sum_edgeCut_eq_zero_of_add_self_eq_zero hchar f').mp
              hf'_flow U
            rw [← hsum']
            refine Finset.sum_bij (fun e he ↦ ⟨e.val, by
                rw [edgeSet_contractEdges]
                exact ⟨e.property, fun h2 ↦ he₂T (h2 ▸ (Finset.mem_filter.mp he).2)⟩⟩)
              (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun e' he' ↦ ?_) (fun e he ↦ ?_)
            · rw [Finset.mem_filter] at he ⊢
              exact ⟨Finset.mem_univ _, by rw [hU]; exact he.2⟩
            · rw [Finset.mem_filter] at he'
              have hsub : E(G') ⊆ E(G) := by rw [edgeSet_contractEdges]; exact sdiff_subset
              refine ⟨⟨e'.val, hsub e'.property⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by rw [← hU]; exact he'.2⟩, rfl⟩
            · have he_ne : e.val ≠ e₂ := fun h2 ↦ he₂T (h2 ▸ (Finset.mem_filter.mp he).2)
              simp [f, he_ne]
          have hf_cut_S : (∑ e : E(G) with e.val ∈ G.edgeCut S, f e) = 0 := by
            have hfilt : (Finset.univ.filter fun e : E(G) ↦ e.val ∈ G.edgeCut S) =
                {⟨e₁, he₁E⟩, ⟨e₂, he₂E⟩} := by
              ext e
              simp [hS_eq, Subtype.ext_iff]
            have hne_sub : (⟨e₁, he₁E⟩ : E(G)) ≠ ⟨e₂, he₂E⟩ :=
              fun h ↦ he₁₂ (congrArg Subtype.val h)
            have hf1 : f ⟨e₁, he₁E⟩ = f' e₁' := by simp [f, he₁₂, e₁']
            have hf2 : f ⟨e₂, he₂E⟩ = f' e₁' := by simp [f]
            rw [hfilt, Finset.sum_pair hne_sub, hf1, hf2]
            exact hchar (f' e₁')
          refine ⟨f, (o.isNowhereZeroFlow_def f).mpr
            ⟨(o.isFlow_iff_forall_sum_edgeCut_eq_zero_of_add_self_eq_zero hchar f).mpr fun T ↦ ?_,
              hf_nz⟩⟩
          by_cases he₂T : e₂ ∈ G.edgeCut T
          · have he₂TS : e₂ ∉ G.edgeCut (T ∆ S) := by
              rw [G.edgeCut_symmDiff, hS_eq]
              simp [Set.mem_symmDiff, he₂T]
            have hTS0 := hf_cut_avoid (T ∆ S) he₂TS
            have hsymm_eq : (∑ e : E(G) with e.val ∈ G.edgeCut (T ∆ S), f e) =
                (∑ e : E(G) with e.val ∈ G.edgeCut T, f e) +
                  ∑ e : E(G) with e.val ∈ G.edgeCut S, f e := by
              rw [G.edgeCut_symmDiff]
              exact sum_symmDiff_eq_add_of_add_self_eq_zero hchar f Subtype.val
                (G.edgeCut T) (G.edgeCut S)
            rw [hsymm_eq, hf_cut_S, add_zero] at hTS0
            exact hTS0
          · exact hf_cut_avoid T he₂T
        · have hcut_ge_three : ∀ S : Set α, S.Nonempty → S ⊂ V(G) → 3 ≤ (G.edgeCut S).ncard := by
            intro S hSne hSssub
            have h2 := hcut_ge_two S hSne hSssub
            have hne2 : (G.edgeCut S).ncard ≠ 2 := fun heq ↦ hcut2 ⟨S, hSne, hSssub, heq⟩
            omega
          let G₂ := doubleEdges G
          have _ : Finite V(G₂) := by rw [vertexSet_doubleEdges]; infer_instance
          have _ : Finite E(G₂) := by
            rw [edgeSet_doubleEdges]
            exact ((Set.toFinite E(G)).prod Set.finite_univ).to_subtype
          have hG₂_cut : ∀ S : Set α, S.Nonempty → S ⊂ V(G₂) → 2 * 3 ≤ (G₂.edgeCut S).ncard := by
            intro S hSne hSssub
            rw [vertexSet_doubleEdges] at hSssub
            have h3 := hcut_ge_three S hSne hSssub
            rw [edgeCut_doubleEdges, Set.ncard_prod]
            have huniv : (Set.univ : Set Bool).ncard = 2 := by
              rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
            rw [huniv]
            omega
          obtain ⟨Bs, hBs, hBdisj⟩ :=
            exists_pairwiseDisjoint_isSpanningTree_of_two_mul_le_edgeCut (G := G₂)
              (by rw [vertexSet_doubleEdges]; omega) 3 hG₂_cut
          let S_tree : Fin 3 → Set β := fun i ↦ Prod.fst '' Bs i
          have hStree : ∀ i : Fin 3, (G.restrict (S_tree i)).IsSpanningTree G := fun i ↦
            (isSpanningTree_fst_image_of_doubleEdges (hBs i).1 (hBs i).2).2
          have hno_triple : ∀ e : β, ¬ (e ∈ S_tree 0 ∧ e ∈ S_tree 1 ∧ e ∈ S_tree 2) := by
            rintro e ⟨⟨⟨_, b₀⟩, hb₀, rfl⟩, ⟨⟨_, b₁⟩, hb₁, rfl⟩, ⟨⟨_, b₂⟩, hb₂, rfl⟩⟩
            have hd01 := disjoint_left.mp (hBdisj (by decide : (0 : Fin 3) ≠ 1))
            have hd02 := disjoint_left.mp (hBdisj (by decide : (0 : Fin 3) ≠ 2))
            have hd12 := disjoint_left.mp (hBdisj (by decide : (1 : Fin 3) ≠ 2))
            cases b₀ <;> cases b₁ <;> cases b₂ <;>
              first | exact hd01 hb₀ hb₁ | exact hd02 hb₀ hb₂ | exact hd12 hb₁ hb₂
          obtain ⟨φ₀, hφ₀_flow, hφ₀_out⟩ :=
            o.exists_isFlow_zmod2_of_isSpanningTree (U := E(G) \ S_tree 0) (hStree 0) Subset.rfl
          let U₁ : Set β := {b ∈ E(G) \ S_tree 1 | ∃ hb : b ∈ E(G), φ₀ ⟨b, hb⟩ = 0}
          obtain ⟨φ₁, hφ₁_flow, hφ₁_out⟩ :=
            o.exists_isFlow_zmod2_of_isSpanningTree (U := U₁) (hStree 1) (fun _ hb ↦ hb.1)
          let U₂ : Set β :=
            {b ∈ E(G) \ S_tree 2 | ∃ hb : b ∈ E(G), φ₀ ⟨b, hb⟩ = 0 ∧ φ₁ ⟨b, hb⟩ = 0}
          obtain ⟨φ₂, hφ₂_flow, hφ₂_out⟩ :=
            o.exists_isFlow_zmod2_of_isSpanningTree (U := U₂) (hStree 2) (fun _ hb ↦ hb.1)
          let g : Fin 3 → E(G) → ZMod 2 :=
            fun i e ↦ if i = 0 then φ₀ e else if i = 1 then φ₁ e else φ₂ e
          have hg_flow : ∀ i : Fin 3, o.IsFlow (g i) := fun i ↦ by fin_cases i <;> simpa [g]
          refine ⟨fun e i ↦ g i e,
            (o.isNowhereZeroFlow_def _).mpr ⟨Orientation.isFlow_pi_of_forall o hg_flow, ?_⟩⟩
          intro e hf0
          have h0 : φ₀ e = 0 := by simpa [g] using congrFun hf0 0
          have h1 : φ₁ e = 0 := by simpa [g] using congrFun hf0 1
          have h2 : φ₂ e = 0 := by simpa [g] using congrFun hf0 2
          have heS₀ : e.val ∈ S_tree 0 := by
            by_contra hnot₀
            exact absurd (h0 ▸ (hφ₀_out e hnot₀).mpr ⟨e.property, hnot₀⟩) (by decide)
          have heS₁ : e.val ∈ S_tree 1 := by
            by_contra hnot₁
            exact absurd (h1 ▸ (hφ₁_out e hnot₁).mpr ⟨⟨e.property, hnot₁⟩, e.property, h0⟩)
                (by decide)
          have he_not_S₂ : e.val ∉ S_tree 2 := fun heS₂ ↦ hno_triple e.val ⟨heS₀, heS₁, heS₂⟩
          exact absurd (h2 ▸ (hφ₂_out e he_not_S₂).mpr ⟨⟨e.property, he_not_S₂⟩, e.property, h0,
              h1⟩)
            (by decide)

namespace Orientation

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Jaeger's `8`-Flow Theorem (`(Fin 3 → ZMod 2)` Form)**: every finite bridgeless multigraph `G`
admits a nowhere-zero `(Fin 3 → ZMod 2)`-flow. -/
theorem exists_isNowhereZeroFlow_fin3_zmod2 [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    (hbridge : ∀ e, ¬ G.IsBridge e) :
    ∃ f : E(G) → Fin 3 → ZMod 2, o.IsNowhereZeroFlow f :=
  exists_isNowhereZeroFlow_fin3_zmod2_aux (V(G).ncard + E(G).ncard) G o rfl hbridge

/-- **Jaeger's `8`-Flow Theorem (Integer `8`-Flow Form)**: every finite bridgeless multigraph `G`
admits a nowhere-zero integer `8`-flow. -/
theorem exists_isIntKFlow_eight [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    (hbridge : ∀ e, ¬ G.IsBridge e) :
    ∃ F : E(G) → ℤ, o.IsIntKFlow 8 F := by
  obtain ⟨f, hf⟩ := o.exists_isNowhereZeroFlow_fin3_zmod2 hbridge
  exact exists_isIntKFlow_eight_of_isNowhereZeroFlow hf

/-- A finite multigraph `G` admits a nowhere-zero `(Fin 3 → ZMod 2)`-flow if and only if `G` is
bridgeless. -/
theorem exists_isNowhereZeroFlow_fin3_zmod2_iff_forall_not_isBridge [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) :
    (∃ f : E(G) → Fin 3 → ZMod 2, o.IsNowhereZeroFlow f) ↔ ∀ e, ¬ G.IsBridge e :=
  ⟨fun ⟨_, hf⟩ _ hb ↦ hb.not_isNowhereZeroFlow hf, o.exists_isNowhereZeroFlow_fin3_zmod2⟩

/-- A finite multigraph `G` admits a nowhere-zero integer `8`-flow if and only if `G` is
bridgeless. -/
theorem exists_isIntKFlow_eight_iff_forall_not_isBridge [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) :
    (∃ F : E(G) → ℤ, o.IsIntKFlow 8 F) ↔ ∀ e, ¬ G.IsBridge e :=
  ⟨fun ⟨_, hF⟩ _ hb ↦ hb.not_isIntKFlow 8 hF, o.exists_isIntKFlow_eight⟩

/-- **Four-Way Bridgeless `8`-Flow Characterization (`TFAE`)**: for any finite multigraph `G` and
orientation `o : G.Orientation`, bridgelessness, existence of a nowhere-zero
`(Fin 3 → ZMod 2)`-flow, existence of a nowhere-zero integer `8`-flow, and existence of a
nowhere-zero `ZMod 8`-flow are equivalent. -/
theorem tfae_jaeger_eight_flow [Finite V(G)] [Finite E(G)] (o : G.Orientation) :
    List.TFAE
      [∀ e, ¬ G.IsBridge e,
       ∃ f : E(G) → Fin 3 → ZMod 2, o.IsNowhereZeroFlow f,
       ∃ F : E(G) → ℤ, o.IsIntKFlow 8 F,
       ∃ f : E(G) → ZMod 8, o.IsNowhereZeroFlow f] := by
  tfae_have 2 ↔ 1 := o.exists_isNowhereZeroFlow_fin3_zmod2_iff_forall_not_isBridge
  tfae_have 3 ↔ 1 := o.exists_isIntKFlow_eight_iff_forall_not_isBridge
  tfae_have 3 → 4 := fun ⟨F, hF⟩ ↦ ⟨_, o.isNowhereZeroFlow_cast_zmod (by decide : 2 ≤ 8) hF⟩
  tfae_have 4 → 1 := fun ⟨_, hf⟩ _ hb ↦ hb.not_isNowhereZeroFlow hf
  tfae_finish

end Orientation

end JaegerEightFlow

/-! ### Non-Vacuity and Sharpness Witnesses on `B_4`, `B_1`, and `K_4` -/

section Witnesses

/-- Positive `4`-flow witness on the `4`-edge banana multigraph `B_4`: `B_4` has a nontrivial
vertex set, satisfies `4 ≤ (B_4.edgeCut S).ncard` for every nonempty proper subset `S ⊂ V(B_4)`,
and admits both a nowhere-zero `(Fin 2 → ZMod 2)`-flow and a nowhere-zero integer `4`-flow. -/
theorem exists_four_le_edgeCut_and_isIntKFlow_four_banana_four :
    let G := Graph.banana false true (Set.univ : Set (Fin 4))
    V(G).Nontrivial ∧
      (∀ S : Set Bool, S.Nonempty → S ⊂ V(G) → 4 ≤ (G.edgeCut S).ncard) ∧
      ∀ o : G.Orientation,
        (∃ f : E(G) → Fin 2 → ZMod 2, o.IsNowhereZeroFlow f) ∧
        (∃ F : E(G) → ℤ, o.IsIntKFlow 4 F) := by
  intro G
  have _ : Finite V(G) := inferInstance; have _ : Finite E(G) := inferInstance
  have hcut : ∀ S : Set Bool, S.Nonempty → S ⊂ V(G) → 4 ≤ (G.edgeCut S).ncard := by
    intro S ⟨x, hxS⟩ hSssub
    have hx_only : S = {x} := by
      refine Subset.antisymm (fun y hyS ↦ ?_) (singleton_subset_iff.mpr hxS)
      by_contra hyx
      refine hSssub.not_ge fun z _ ↦ ?_
      cases x <;> cases y <;> cases z <;>
        first | exact (hyx rfl).elim | exact hxS | exact hyS
    subst hx_only
    have hcut_univ : G.edgeCut {x} = (Set.univ : Set (Fin 4)) := by
      dsimp only [G]
      cases x
      · exact edgeCut_banana_singleton Bool.false_ne_true _
      · rw [banana_comm]; exact edgeCut_banana_singleton Bool.false_ne_true.symm _
    rw [hcut_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨⟨false, by simp [G], true, by simp [G], Bool.false_ne_true⟩, hcut, fun o ↦
    ⟨o.exists_isNowhereZeroFlow_fin2_zmod2 hcut, o.exists_isIntKFlow_four hcut⟩⟩

/-- Negative sharpness witness on `B_1`: the single-edge banana multigraph has a bridge and
therefore admits no nowhere-zero integer `8`-flow under any orientation. -/
theorem not_exists_isIntKFlow_eight_banana_one :
    let G := Graph.banana false true (Set.univ : Set (Fin 1))
    G.IsBridge (0 : Fin 1) ∧ ∀ o : G.Orientation, ¬ ∃ F : E(G) → ℤ, o.IsIntKFlow 8 F := by
  intro G
  have _ : Finite V(G) := inferInstance; have _ : Finite E(G) := inferInstance
  have huniv : (Set.univ : Set (Fin 1)) = {0} := by ext i; fin_cases i; simp
  have hb : G.IsBridge 0 := by
    dsimp [G]; rw [huniv]; exact isBridge_banana_singleton Bool.false_ne_true 0
  exact ⟨hb, fun o ⟨F, hF⟩ ↦ hb.not_isIntKFlow 8 hF⟩

private def completeFourNbrs : Fin 4 → Fin 3 → Fin 4
  | 0 => ![1, 2, 3] | 1 => ![0, 2, 3] | 2 => ![0, 1, 3] | 3 => ![0, 1, 2]

private theorem completeFourNbrs_ne : ∀ (v : Fin 4) (j : Fin 3), completeFourNbrs v j ≠ v := by
  decide

private theorem completeFourNbrs_inj :
    ∀ (v : Fin 4) (i j : Fin 3), completeFourNbrs v i = completeFourNbrs v j → i = j := by decide

private theorem completeFourNbrs_surj :
    ∀ (v x : Fin 4), x ≠ v → ∃ j : Fin 3, completeFourNbrs v j = x := by decide

private theorem zmod3_eq_of_sum_eq_zero :
    ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 → b = a ∧ c = a := by decide

private theorem zmod3_eq_zero_of_neg_cycle :
    ∀ c0 c1 c2 : ZMod 3, c0 = -c1 → c1 = -c2 → c0 = -c2 → c0 = 0 := by decide

private theorem sum_inc_completeFour {M : Type*} [AddCommMonoid M]
    (G : Graph (Fin 4) (Sym2 (Fin 4))) (hG : G = Graph.ofSimpleGraph ⊤)
    [Fintype E(G)] [DecidableRel G.Inc] (v : Fin 4) (g : E(G) → M) :
    (∑ e : E(G) with G.Inc e.val v, g e) =
      ∑ j : Fin 3,
        g ⟨s(v, completeFourNbrs v j), by subst hG; simp [(completeFourNbrs_ne v j).symm]⟩ := by
  subst hG
  refine (Finset.sum_bij
    (fun (j : Fin 3) _ ↦
      (⟨s(v, completeFourNbrs v j), by simp [(completeFourNbrs_ne v j).symm]⟩ :
        E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4)))))
    (fun j _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨completeFourNbrs v j, by simp [(completeFourNbrs_ne v j).symm]⟩)
    (fun i _ j _ heq ↦ completeFourNbrs_inj v i j <|
      (Sym2.eq_iff.mp (Subtype.mk.inj heq)).elim And.right
        fun ⟨_, hvi⟩ ↦ ((completeFourNbrs_ne v i) hvi).elim)
    (fun e he ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  obtain ⟨_, hinc⟩ := Finset.mem_filter.mp he
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.inductionOn with
  | _ x y =>
    have hxy : x ≠ y := by simpa using he_mem
    rcases (by simpa [inc_ofSimpleGraph, hxy] using hinc : v = x ∨ v = y) with rfl | rfl
    · obtain ⟨j, hj⟩ := completeFourNbrs_surj v y hxy.symm
      exact ⟨j, Finset.mem_univ j, Subtype.ext (by simp [hj])⟩
    · obtain ⟨j, hj⟩ := completeFourNbrs_surj v x hxy
      exact ⟨j, Finset.mem_univ j, Subtype.ext (by simp [hj, Sym2.eq_swap])⟩

/-- Sharpness witness on the complete graph `K_4 = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))`:
`K_4` is bridgeless, has a singleton vertex cut `{0}` of size `3 < 4` (showing `4`-edge-connectivity
in Jaeger's `4`-flow theorem is sufficient rather than necessary), admits a nowhere-zero integer
`4`-flow (and integer `8`-flow), and admits no nowhere-zero integer `3`-flow under any
orientation. -/
theorem completeFour_bridgeless_not_isIntKFlow_three_and_isIntKFlow_four :
    let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    (∀ e, ¬ G.IsBridge e) ∧
      (G.edgeCut {(0 : Fin 4)}).ncard = 3 ∧
      (∀ o : G.Orientation, (∃ F : E(G) → ℤ, o.IsIntKFlow 4 F) ∧
        (∃ F : E(G) → ℤ, o.IsIntKFlow 8 F) ∧ ¬ ∃ F : E(G) → ℤ, o.IsIntKFlow 3 F) := by
  intro G
  have _ : Finite V(G) := inferInstance
  have _ : Finite E(G) := inferInstance
  have h3rd : ∀ u v : Fin 4, u ≠ v → ∃ w : Fin 4, w ≠ u ∧ w ≠ v := by decide
  have hnb : ∀ e, ¬ G.IsBridge e := by
    intro e hb
    have heE : e ∈ E(G) := hb.mem_edgeSet
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := by simpa [G] using heE
      obtain ⟨w, hwu, hwv⟩ := h3rd u v huv
      have hlink_uv : G.IsLink s(u, v) u v := by simp [G, huv]
      have hlink_vw : G.IsLink s(v, w) v w := by simp [G, hwv.symm]
      have hlink_wu : G.IsLink s(w, u) w u := by simp [G, hwu]
      let p : G.Walk v u := Walk.cons s(v, w) hlink_vw hlink_wu.toWalk
      have hp : p.IsPath := by
        rw [Walk.isPath_def]
        simp [p, IsLink.support_toWalk, huv.symm, hwu, hwv.symm]
      have hnot_mem : s(u, v) ∉ p.edges := by
        simp only [p, Walk.edges_cons, IsLink.edges_toWalk, List.mem_cons, List.not_mem_nil,
          or_false, Sym2.eq_iff]
        rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨_, h2⟩))
        · exact huv h1
        · exact hwu h1.symm
        · exact huv h2.symm
        · exact hwv h2.symm
      exact hb.notMem_edges_of_isCycle
        ((Walk.cons_isCycle_iff s(u, v) hlink_uv p).mpr ⟨hp, hnot_mem⟩) (by simp)
  have hcut0 : (G.edgeCut {(0 : Fin 4)}).ncard = 3 := by
    have hset : G.edgeCut {(0 : Fin 4)} = {s(0, 1), s(0, 2), s(0, 3)} := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        by_cases hab : a = b
        · subst hab
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨_, _, hxy, _, _⟩ := mem_edgeCut_iff.mp h
            have heE := hxy.edge_mem; simp [G] at heE
          · simp only [mem_insert_iff, mem_singleton_iff, Sym2.eq_iff] at h; omega
        · rw [(by simp [G, hab] : G.IsLink s(a, b) a b).mem_edgeCut_iff]
          fin_cases a <;> fin_cases b <;> simp at hab ⊢
    rw [hset]
    have hne12 : (s(0, 1) : Sym2 (Fin 4)) ≠ s(0, 2) := by decide
    have hne13 : (s(0, 1) : Sym2 (Fin 4)) ≠ s(0, 3) := by decide
    have hne23 : (s(0, 2) : Sym2 (Fin 4)) ≠ s(0, 3) := by decide
    rw [Set.ncard_insert_of_notMem (by simp [hne12, hne13]) ((finite_singleton _).insert _),
      Set.ncard_pair hne23]
  let valSym : Sym2 (Fin 4) → Fin 2 → ZMod 2 := fun s ↦
    if s = s(0, 1) ∨ s = s(2, 3) then ![1, 0]
    else if s = s(0, 2) ∨ s = s(1, 3) then ![0, 1]
    else ![1, 1]
  have hval_nz : ∀ s : Sym2 (Fin 4), valSym s ≠ 0 := by
    intro s; dsimp [valSym]; split_ifs
    · intro h; simpa using congrFun h 0
    · intro h; simpa using congrFun h 1
    · intro h; simpa using congrFun h 0
  have hval_sum : ∀ (v : Fin 4) (i : Fin 2),
      valSym s(v, completeFourNbrs v 0) i + valSym s(v, completeFourNbrs v 1) i +
        valSym s(v, completeFourNbrs v 2) i = 0 := by decide
  refine ⟨hnb, hcut0, fun o ↦ ⟨?_, o.exists_isIntKFlow_eight hnb, ?_⟩⟩
  · let _ := Fintype.ofFinite E(G); classical
    let f : E(G) → Fin 2 → ZMod 2 := fun e ↦ valSym e.val
    have hf : o.IsNowhereZeroFlow f := by
      rw [o.isNowhereZeroFlow_iff_of_loopless]
      refine ⟨fun e ↦ hval_nz e.val, fun ⟨v, _⟩ ↦ ?_⟩
      rw [sum_inc_completeFour G rfl v f, Fin.sum_univ_three]
      ext i
      simpa only [Pi.add_apply, Pi.zero_apply] using hval_sum v i
    exact o.exists_isIntKFlow_four_of_isNowhereZeroFlow hf
  · rintro ⟨F, hF⟩
    have hf3 := o.isNowhereZeroFlow_cast_zmod (by decide : 2 ≤ 3) hF
    let f : E(G) → ZMod 3 := fun e ↦ (F e : ZMod 3)
    let _ := Fintype.ofFinite E(G); classical
    obtain ⟨hf_flow, hf_nz⟩ := (o.isNowhereZeroFlow_def f).mp hf3
    have hkirch := (o.isFlow_iff_sum_outwardVal_inc_eq_zero f).mp hf_flow
    have hconst_out : ∀ v : Fin 4, ∃ c : ZMod 3, c ≠ 0 ∧
        ∀ (w : Fin 4) (hw : w ≠ v),
          o.outwardVal f ⟨v, trivial⟩ ⟨s(v, w), by simp [G, hw.symm]⟩ = c := by
      intro v
      let ej : Fin 3 → E(G) := fun j ↦
        ⟨s(v, completeFourNbrs v j), by simp [G, (completeFourNbrs_ne v j).symm]⟩
      let outv : Fin 3 → ZMod 3 := fun j ↦ o.outwardVal f ⟨v, trivial⟩ (ej j)
      have hout_nz : ∀ j : Fin 3, outv j ≠ 0 := fun j ↦ by
        have hinc : G.Inc (ej j).val v :=
          ⟨completeFourNbrs v j, by simp [G, ej, (completeFourNbrs_ne v j).symm]⟩
        exact (o.outwardVal_ne_zero_iff f (v := ⟨v, trivial⟩) hinc).mpr (hf_nz (ej j))
      have hk := hkirch ⟨v, trivial⟩
      rw [sum_inc_completeFour G rfl v (o.outwardVal f ⟨v, trivial⟩), Fin.sum_univ_three] at hk
      have heq012 := zmod3_eq_of_sum_eq_zero (outv 0) (outv 1) (outv 2)
        (hout_nz 0) (hout_nz 1) (hout_nz 2) hk
      refine ⟨outv 0, hout_nz 0, fun w hw ↦ ?_⟩
      obtain ⟨j, rfl⟩ := completeFourNbrs_surj v w hw
      change outv j = outv 0
      fin_cases j
      · rfl
      · exact heq012.1
      · exact heq012.2
    choose col hcol_nz hcol using hconst_out
    have hlink_neg : ∀ u w : Fin 4, (huw : u ≠ w) → col u = -col w := by
      intro u w huw
      let e : E(G) := ⟨s(u, w), by simp [G, huw]⟩
      have he_swap : e = ⟨s(w, u), by simp [G, huw.symm]⟩ := Subtype.ext Sym2.eq_swap
      have hlink_e : G.IsLink e.val u w := by simp [G, e, huw]
      have hcol_u : col u = o.outwardVal f ⟨u, trivial⟩ e := (hcol u w huw.symm).symm
      have hcol_w : col w = o.outwardVal f ⟨w, trivial⟩ e := by
        rw [he_swap]; exact (hcol w u huw).symm
      have huw_sub : (⟨u, trivial⟩ : V(G)) ≠ ⟨w, trivial⟩ := fun h ↦ huw (Subtype.mk.inj h)
      rcases hlink_e.eq_and_eq_or_eq_and_eq (o.isLink e) with ⟨htu, hhw⟩ | ⟨hhu, htw⟩
      · have hteq : o.tail e = ⟨u, trivial⟩ := Subtype.ext htu.symm
        have hheq : o.head e = ⟨w, trivial⟩ := Subtype.ext hhw.symm
        rw [hcol_u, hcol_w, o.outwardVal_eq_of_tail f hteq (hheq ▸ huw_sub.symm),
          o.outwardVal_eq_of_head f (hteq ▸ huw_sub) hheq, neg_neg]
      · have hteq : o.tail e = ⟨w, trivial⟩ := Subtype.ext htw.symm
        have hheq : o.head e = ⟨u, trivial⟩ := Subtype.ext hhu.symm
        rw [hcol_u, hcol_w, o.outwardVal_eq_of_head f (hteq ▸ huw_sub.symm) hheq,
          o.outwardVal_eq_of_tail f hteq (hheq ▸ huw_sub)]
    exact hcol_nz 0 (zmod3_eq_zero_of_neg_cycle (col 0) (col 1) (col 2)
      (hlink_neg 0 1 (by decide)) (hlink_neg 1 2 (by decide)) (hlink_neg 0 2 (by decide)))

end Witnesses

end Graph
