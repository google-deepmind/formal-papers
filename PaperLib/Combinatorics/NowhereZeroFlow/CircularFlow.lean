/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.NowhereZeroFlow.GroupFlow
public import PaperLib.Combinatorics.NowhereZeroFlow.Jaeger
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Hoffman

/-!
# Circular Nowhere-Zero Flows, Circular Flow Number, and Balanced Valuations

This module develops circular nowhere-zero $r$-flows (`Graph.Orientation.IsCircularFlow`,
`Graph.HasCircularFlow`), the circular flow number $\phi(G)$ (`Graph.circularFlowNumber`), and
balanced valuations (`Graph.IsBalancedValuation`, `Graph.IsOrientableBalancedValuation`,
`Graph.phiCut`, `Graph.valuationFlowNumber`) on finite multigraphs (`Graph α β`).

Using Hoffman's feasibility and circulation theorems (`TauCeti.ExcessFlow.exists_mem_of_forall_cut`
and `TauCeti.exists_isCirculation_iff`), we prove Jaeger's balanced-valuation characterization of
circular nowhere-zero $r$-flows
(`Graph.exists_hasCircularFlow_iff_exists_orientableBalancedValuation`
and its loopless extension to $r \ge 1$), deduce contraction monotonicity of circular flow numbers,
show attainment of $\phi(G)$ for finite bridgeless multigraphs via finiteness of the set of balanced
valuations, and extract nowhere-zero integer $k$-flows and $(\mathbb{Z}/2\mathbb{Z})^2$-flows
when $\phi(G) \le 4$.

## Main declarations

* `Graph.Orientation.IsCircularFlow`, `Graph.HasCircularFlow`, `Graph.circularFlowNumber`:
  circular nowhere-zero $r$-flows, feasibility, and the infimum circular flow number.
* `Graph.Orientation.exists_isCircularFlow_of_abs_mem_Icc`, `Graph.HasCircularFlow.of_isIntKFlow`,
  `Graph.HasCircularFlow.exists_isIntKFlow_nat`, `Graph.HasCircularFlow.contractEdges`,
  `Graph.circularFlowNumber_contractEdges_le`, `Graph.Iso.hasCircularFlow_iff`,
  `Graph.Iso.circularFlowNumber_eq`, `Graph.IsBridge.not_hasCircularFlow`: orientation adjustment,
  integer flow extraction, contraction monotonicity, isomorphism invariance, and bridge obstruction.
* `Graph.vertexSum`, `Graph.IsBalancedValuation`, `Graph.IsOrientableBalancedValuation`,
  `Graph.phiCut`, `Graph.valuationFlowNumber`: vertex valuation sums, balanced and orientable
  balanced valuations, cut ratios $\phi(S, b)$, and $\phi(b) = \sup_{S \sqsubset G} \phi(S, b)$.
* `Graph.exists_hasCircularFlow_iff_exists_orientableBalancedValuation`,
  `Graph.exists_hasCircularFlow_iff_exists_orientableBalancedValuation_of_loopless`,
  `Graph.circularFlowNumber_eq_sInf_valuationFlowNumber`,
  `Graph.exists_valuationFlowNumber_eq_circularFlowNumber`,
  `Graph.hasCircularFlow_circularFlowNumber`,
  `Graph.exists_isNowhereZeroFlow_fin2_zmod2_of_circularFlowNumber_le_four`:
  balanced-valuation characterization, attainment of $\phi(G)$, and $(\mathbb{Z}/2\mathbb{Z})^2$
  flow extraction when $\phi(G) \le 4$.
* `Graph.circularFlowNumber_banana_bool_fin_two`, `Graph.not_hasCircularFlow_banana_bool_fin_one`,
  `Graph.hasCircularFlow_k4_four_and_not_three`: non-vacuity and sharpness witnesses on $B_2$,
  $B_1$, and $K_4$.

## References

* Robert Lukoťka, *Circular flow number of Goldberg snarks*, arXiv:2109.02921 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Set TauCeti
open scoped Graph Sym2

universe u v u' v'

namespace Graph

/-! ### Circular Nowhere-Zero `r`-Flows and Circular Flow Number -/

section CircularFlows

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

namespace Orientation

/-- A circular nowhere-zero `r`-flow on `G` under orientation `o`: an `ℝ`-valued flow taking
values in `[1, r - 1]` on every edge. Note that on edgeless graphs this condition holds vacuously
for any `r`; the bound `1 ≤ r` is enforced by `Graph.HasCircularFlow`. -/
def IsCircularFlow {G : Graph α β} [Finite E(G)] (o : G.Orientation) (r : ℝ)
    (f : E(G) → ℝ) : Prop :=
  o.IsFlow f ∧ ∀ e : E(G), f e ∈ Set.Icc (1 : ℝ) (r - 1)

theorem isCircularFlow_def {G : Graph α β} [Finite E(G)] (o : G.Orientation) (r : ℝ)
    (f : E(G) → ℝ) :
    o.IsCircularFlow r f ↔ o.IsFlow f ∧ ∀ e : E(G), f e ∈ Set.Icc (1 : ℝ) (r - 1) := Iff.rfl

theorem IsCircularFlow.isFlow {G : Graph α β} [Finite E(G)] {o : G.Orientation} {r : ℝ}
    {f : E(G) → ℝ} (hf : o.IsCircularFlow r f) : o.IsFlow f := hf.1

theorem IsCircularFlow.mem_Icc {G : Graph α β} [Finite E(G)] {o : G.Orientation} {r : ℝ}
    {f : E(G) → ℝ} (hf : o.IsCircularFlow r f) (e : E(G)) :
    f e ∈ Set.Icc (1 : ℝ) (r - 1) := hf.2 e

theorem IsCircularFlow.mono {G : Graph α β} [Finite E(G)] {o : G.Orientation} {r₁ r₂ : ℝ}
    {f : E(G) → ℝ} (h : r₁ ≤ r₂) (hf : o.IsCircularFlow r₁ f) : o.IsCircularFlow r₂ f :=
  ⟨hf.1, fun e ↦ ⟨(hf.2 e).1, (hf.2 e).2.trans (sub_le_sub_right h 1)⟩⟩

private theorem boundary_reorient_abs {G : Graph α β} [Finite E(G)] (o : G.Orientation)
    (f : E(G) → ℝ) (v : V(G)) :
    let o' : G.Orientation :=
      { tail := fun e ↦ if f e < 0 then o.head e else o.tail e
        head := fun e ↦ if f e < 0 then o.tail e else o.head e
        isLink := fun e ↦ by split_ifs <;> [exact (o.isLink e).symm; exact o.isLink e] }
    o'.boundary (fun e ↦ |f e|) v = o.boundary f v := by
  let := Fintype.ofFinite E(G); classical
  intro o'
  rw [o'.boundary_eq_sum, o.boundary_eq_sum]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only [o']
  by_cases hneg : f e < 0
  · rw [abs_of_neg hneg]
    simp only [hneg, ↓reduceIte]
    by_cases hh : o.head e = v <;> by_cases ht : o.tail e = v <;> simp [hh, ht]
  · rw [abs_of_nonneg (not_lt.mp hneg)]
    simp only [hneg, ↓reduceIte]

/-- Reorienting negatively-weighted edges turns any `ℝ`-flow whose edge magnitudes lie in
`[1, r - 1]` into a circular nowhere-zero `r`-flow. -/
theorem exists_isCircularFlow_of_abs_mem_Icc {G : Graph α β} [Finite E(G)] {o : G.Orientation}
    {r : ℝ} {f : E(G) → ℝ} (hf : o.IsFlow f)
    (hbnd : ∀ e : E(G), |f e| ∈ Set.Icc (1 : ℝ) (r - 1)) :
    ∃ (o' : G.Orientation) (f' : E(G) → ℝ), o'.IsCircularFlow r f' := by
  let o' : G.Orientation :=
    { tail := fun e ↦ if f e < 0 then o.head e else o.tail e
      head := fun e ↦ if f e < 0 then o.tail e else o.head e
      isLink := fun e ↦ by split_ifs <;> [exact (o.isLink e).symm; exact o.isLink e] }
  refine ⟨o', fun e ↦ |f e|, (o'.isFlow_def _).mpr fun v ↦ ?_, hbnd⟩
  rw [boundary_reorient_abs o f v, (o.isFlow_def f).mp hf v]

/-- Every nowhere-zero integer `k`-flow yields a circular nowhere-zero `k`-flow after reorienting
negative-valued edges. -/
theorem exists_isCircularFlow_of_isIntKFlow {G : Graph α β} [Finite E(G)] {o : G.Orientation}
    {k : ℕ} {F : E(G) → ℤ} (hF : o.IsIntKFlow k F) :
    ∃ (o' : G.Orientation) (f : E(G) → ℝ), o'.IsCircularFlow (k : ℝ) f := by
  obtain ⟨hnz, hlt⟩ := (o.isIntKFlow_def k F).mp hF
  obtain ⟨hflow, hnz⟩ := (o.isNowhereZeroFlow_def F).mp hnz
  refine exists_isCircularFlow_of_abs_mem_Icc (o := o) (f := fun e ↦ (F e : ℝ)) ?_ ?_
  · exact hflow.map (Int.castAddHom ℝ)
  · intro e
    have h1 : (1 : ℤ) ≤ |F e| := Int.one_le_abs (hnz e)
    have h2 : |F e| ≤ (k : ℤ) - 1 := Int.le_sub_one_of_lt (hlt e)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end Orientation

/-- `G` admits a circular nowhere-zero `r`-flow (`r ≥ 1` and there exist an orientation and a
circular nowhere-zero `r`-flow). When `E(G)` is nonempty, `2 ≤ r` is automatic. -/
def HasCircularFlow (G : Graph α β) [Finite E(G)] (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ (o : G.Orientation) (f : E(G) → ℝ), o.IsCircularFlow r f

theorem hasCircularFlow_def (G : Graph α β) [Finite E(G)] (r : ℝ) :
    G.HasCircularFlow r ↔ 1 ≤ r ∧ ∃ (o : G.Orientation) (f : E(G) → ℝ), o.IsCircularFlow r f :=
  Iff.rfl

theorem HasCircularFlow.one_le {G : Graph α β} [Finite E(G)] {r : ℝ}
    (h : G.HasCircularFlow r) : 1 ≤ r := h.1

theorem HasCircularFlow.two_le_of_edgeSet_nonempty {G : Graph α β} [Finite E(G)]
    (hE : E(G).Nonempty) {r : ℝ} (h : G.HasCircularFlow r) : 2 ≤ r := by
  obtain ⟨-, o, f, hf⟩ := h
  obtain ⟨e, he⟩ := hE
  have h1 := (hf.mem_Icc ⟨e, he⟩).1
  have h2 := (hf.mem_Icc ⟨e, he⟩).2
  linarith

theorem hasCircularFlow_iff_of_edgeSet_nonempty {G : Graph α β} [Finite E(G)]
    (hE : E(G).Nonempty) {r : ℝ} :
    G.HasCircularFlow r ↔ ∃ (o : G.Orientation) (f : E(G) → ℝ), o.IsCircularFlow r f := by
  refine ⟨fun h ↦ h.2, fun ⟨o, f, hf⟩ ↦ ⟨?_, o, f, hf⟩⟩
  obtain ⟨e, he⟩ := hE
  have h1 := (hf.mem_Icc ⟨e, he⟩).1
  have h2 := (hf.mem_Icc ⟨e, he⟩).2
  linarith

theorem HasCircularFlow.mono {G : Graph α β} [Finite E(G)] {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂)
    (h : G.HasCircularFlow r₁) : G.HasCircularFlow r₂ :=
  ⟨h.1.trans hle, let ⟨o, f, hf⟩ := h.2; ⟨o, f, hf.mono hle⟩⟩

theorem HasCircularFlow.of_isIntKFlow {G : Graph α β} [Finite E(G)] {o : G.Orientation}
    {k : ℕ} (hk : 1 ≤ k) {F : E(G) → ℤ} (hF : o.IsIntKFlow k F) :
    G.HasCircularFlow (k : ℝ) :=
  ⟨by exact_mod_cast hk, Orientation.exists_isCircularFlow_of_isIntKFlow hF⟩

private theorem excessAt_of_assignment {G : Graph α β} [Fintype V(G)] [Finite E(G)]
    {A : Type*} [AddCommGroup A] (o : G.Orientation) [∀ x y, Fintype (o.Hom x y)]
    (g : Assignment o.Hom A) (v : V(G)) :
    o.boundary (fun e ↦ g (o.arrow e)) v = excessAt g v := by
  rw [o.boundary_eq_excessAt]
  congr 1
  funext x y a
  rw [o.toAssignment_apply]
  rcases a with ⟨e, rfl, rfl⟩
  exact congrArg (fun h : o.Hom _ _ ↦ g h) (Orientation.Hom.ext (o.arrow_edge e))

private theorem arrowSum_one_eq_card_filter {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)]
    [Fintype E(G)] {K : Type*} [AddCommMonoidWithOne K] (o : G.Orientation)
    [∀ x y, Fintype (o.Hom x y)] (S : Finset V(G)) :
    arrowSum (1 : Assignment o.Hom K) Sᶜ S =
      ((Finset.univ.filter fun e : E(G) ↦ o.tail e ∉ S ∧ o.head e ∈ S).card : K) := by
  classical
  rw [arrowSum_one]
  refine congrArg Nat.cast ?_
  have eEquiv : {a : o.TotalHom // a.1 ∈ Sᶜ ∧ a.2.1 ∈ S} ≃
      {e : E(G) // o.tail e ∉ S ∧ o.head e ∈ S} :=
    { toFun := fun a ↦ ⟨o.totalHomEquiv a.val, by
        rw [o.totalHomEquiv_apply]
        have ht := a.property.1
        have hh := a.property.2
        rw [← a.val.2.2.tail_eq, Finset.mem_compl] at ht
        rw [← a.val.2.2.head_eq] at hh
        exact ⟨ht, hh⟩⟩
      invFun := fun e ↦ ⟨o.totalHomEquiv.symm e.val, by
        rw [o.totalHomEquiv_symm_apply]
        simpa [Finset.mem_compl] using e.property⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (o.totalHomEquiv.symm_apply_apply a)
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (o.totalHomEquiv.apply_symm_apply e) }
  have h1 : (Finset.univ.filter fun a : o.TotalHom ↦ a.1 ∈ Sᶜ ∧ a.2.1 ∈ S).card =
      Fintype.card {a : o.TotalHom // a.1 ∈ Sᶜ ∧ a.2.1 ∈ S} :=
    (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter fun e : E(G) ↦ o.tail e ∉ S ∧ o.head e ∈ S).card =
      Fintype.card {e : E(G) // o.tail e ∉ S ∧ o.head e ∈ S} :=
    (Fintype.card_subtype _).symm
  exact (h1.trans (Fintype.card_congr eEquiv)).trans h2.symm

private theorem arrowSum_const_eq_card_filter_mul {G : Graph α β} [Fintype V(G)]
    [DecidableEq V(G)] [Fintype E(G)] {K : Type*} [Semiring K] (o : G.Orientation)
    [∀ x y, Fintype (o.Hom x y)] (c : K) (S : Finset V(G)) :
    arrowSum (fun _ _ _ ↦ c : Assignment o.Hom K) Sᶜ S =
      ((Finset.univ.filter fun e : E(G) ↦ o.tail e ∉ S ∧ o.head e ∈ S).card : K) * c := by
  have hfn : (fun _ _ _ ↦ c : Assignment o.Hom K) = c • (1 : Assignment o.Hom K) := by
    funext x y e; simp
  have hsmul : ∀ f : Assignment o.Hom K, arrowSum (c • f) Sᶜ S = c * arrowSum f Sᶜ S := fun f ↦ by
    simp only [arrowSum_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hfn, hsmul, arrowSum_one_eq_card_filter]
  exact (Nat.cast_comm _ c).symm

private theorem arrowSum_one_swap_eq_card_filter {G : Graph α β} [Fintype V(G)]
    [DecidableEq V(G)] [Fintype E(G)] {K : Type*} [AddCommMonoidWithOne K] (o : G.Orientation)
    [∀ x y, Fintype (o.Hom x y)] (S : Finset V(G)) :
    arrowSum (1 : Assignment o.Hom K) S Sᶜ =
      ((Finset.univ.filter fun e : E(G) ↦ o.tail e ∈ S ∧ o.head e ∉ S).card : K) := by
  have h := arrowSum_one_eq_card_filter (K := K) o Sᶜ
  simp only [compl_compl] at h
  rw [h]
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext e
  simp [Finset.mem_compl]

private theorem arrowSum_const_swap_eq_card_filter_mul {G : Graph α β} [Fintype V(G)]
    [DecidableEq V(G)] [Fintype E(G)] {K : Type*} [Semiring K] (o : G.Orientation)
    [∀ x y, Fintype (o.Hom x y)] (c : K) (S : Finset V(G)) :
    arrowSum (fun _ _ _ ↦ c : Assignment o.Hom K) S Sᶜ =
      ((Finset.univ.filter fun e : E(G) ↦ o.tail e ∈ S ∧ o.head e ∉ S).card : K) * c := by
  have h := arrowSum_const_eq_card_filter_mul (K := K) o c Sᶜ
  simp only [compl_compl] at h
  refine Eq.trans h (congrArg (· * c) (congrArg Nat.cast (congrArg Finset.card ?_)))
  ext e
  simp [Finset.mem_compl]

/-- If a finite multigraph admits a circular nowhere-zero `k`-flow for an integer `k ≥ 2`, then
it admits a nowhere-zero integer `k`-flow taking values in `[1, k - 1]`. -/
theorem HasCircularFlow.exists_isIntKFlow_nat {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {k : ℕ} (hk : 2 ≤ k) (h : G.HasCircularFlow (k : ℝ)) :
    ∃ (o : G.Orientation) (F : E(G) → ℤ),
      o.IsIntKFlow k F ∧ ∀ e : E(G), 1 ≤ F e ∧ F e ≤ (k : ℤ) - 1 := by
  let := Fintype.ofFinite V(G); let := Fintype.ofFinite E(G); classical
  obtain ⟨-, o, f, hf_flow, hf_bnd⟩ := h
  let : ∀ x y : V(G), Fintype (o.Hom x y) := fun x y ↦ Fintype.ofFinite (o.Hom x y)
  let loR : Assignment o.Hom ℝ := fun _ _ _ ↦ 1
  let hiR : Assignment o.Hom ℝ := fun _ _ _ ↦ (k : ℝ) - 1
  have hloR : loR ≤ hiR := fun _ _ _ ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [loR, hiR]; linarith
  have hf_circ : ∃ g : Assignment o.Hom ℝ, g ∈ Set.Icc loR hiR ∧ IsCirculation g := by
    refine ⟨o.toAssignment f, ⟨fun _ _ a ↦ ?_, fun _ _ a ↦ ?_⟩, ?_⟩
    · rw [o.toAssignment_apply]; exact (hf_bnd a.edge).1
    · rw [o.toAssignment_apply]; exact (hf_bnd a.edge).2
    · rw [isCirculation_iff]
      intro v
      rw [← o.boundary_eq_excessAt f v]
      exact (o.isFlow_def f).mp hf_flow v
  have hcutR := (exists_isCirculation_iff hloR).mp hf_circ
  let loZ : Assignment o.Hom ℤ := fun _ _ _ ↦ 1
  let hiZ : Assignment o.Hom ℤ := fun _ _ _ ↦ (k : ℤ) - 1
  have hloZ : loZ ≤ hiZ := fun _ _ _ ↦ by dsimp [loZ, hiZ]; omega
  have hcutZ : ∀ S : Finset V(G), arrowSum loZ Sᶜ S ≤ arrowSum hiZ S Sᶜ := fun S ↦ by
    have hR := hcutR S
    rw [show loR = 1 from rfl, arrowSum_one_eq_card_filter,
      arrowSum_const_swap_eq_card_filter_mul] at hR
    rw [show loZ = 1 from rfl, arrowSum_one_eq_card_filter,
      arrowSum_const_swap_eq_card_filter_mul]
    have hR' : ((Finset.univ.filter fun e : E(G) ↦ o.tail e ∉ S ∧ o.head e ∈ S).card : ℝ) ≤
        ((Finset.univ.filter fun e : E(G) ↦ o.tail e ∈ S ∧ o.head e ∉ S).card : ℝ) *
          ((k : ℤ) - 1 : ℤ) := by
      simpa using hR
    exact_mod_cast hR'
  obtain ⟨gZ, hgZ_Icc, hgZ_circ⟩ := (exists_isCirculation_iff hloZ).mpr hcutZ
  refine ⟨o, fun e ↦ gZ (o.arrow e), (o.isIntKFlow_def k _).mpr
    ⟨(o.isNowhereZeroFlow_def _).mpr ⟨(o.isFlow_def _).mpr fun v ↦ ?_, fun e ↦ ?_⟩,
      fun e ↦ ?_⟩, fun e ↦ ⟨hgZ_Icc.1 _ _ _, hgZ_Icc.2 _ _ _⟩⟩
  · rw [excessAt_of_assignment]
    exact (isCirculation_iff gZ).mp hgZ_circ v
  · have := hgZ_Icc.1 _ _ (o.arrow e); dsimp [loZ] at this; omega
  · have h1 := hgZ_Icc.1 _ _ (o.arrow e); have h2 := hgZ_Icc.2 _ _ (o.arrow e)
    dsimp [loZ, hiZ] at h1 h2
    rw [abs_of_nonneg (by omega)]
    omega

/-- A finite multigraph containing a bridge admits no circular nowhere-zero `r`-flow. -/
theorem IsBridge.not_hasCircularFlow {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β}
    (hb : G.IsBridge e) (r : ℝ) : ¬ G.HasCircularFlow r := by
  rintro ⟨-, o, f, hf_flow, hf_bnd⟩
  have h0 : f ⟨e, hb.mem_edgeSet⟩ = 0 := hb.flow_eq_zero hf_flow
  have h1 := (hf_bnd ⟨e, hb.mem_edgeSet⟩).1
  linarith

private theorem hasCircularFlow_of_iso {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] (Φ : G.Iso H) {r : ℝ}
    (h : G.HasCircularFlow r) : H.HasCircularFlow r := by
  let := Fintype.ofFinite E(G); let := Fintype.ofFinite H.edgeSet; classical
  obtain ⟨hr, o, f, hf_flow, hf_bnd⟩ := h
  refine ⟨hr, Φ.mapOrientation o, f ∘ Φ.edgeEquiv.symm, (Orientation.isFlow_def _ _).mpr fun w ↦ ?_,
    fun e' ↦ hf_bnd (Φ.edgeEquiv.symm e')⟩
  let o' := Φ.mapOrientation o
  have hsub (q : E(H) → V(H)) (q₀ : E(G) → V(G))
      (hq : ∀ e', q e' = Φ.vertexEquiv (q₀ (Φ.edgeEquiv.symm e'))) :
      (∑ e' : E(H) with q e' = w, (f ∘ Φ.edgeEquiv.symm) e') =
        ∑ e : E(G) with q₀ e = Φ.vertexEquiv.symm w, f e :=
    Finset.sum_bij (fun (e' : E(H)) _ ↦ Φ.edgeEquiv.symm e')
      (fun e' he' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        exact Φ.vertexEquiv.injective (by rw [← hq e', he', Equiv.apply_symm_apply]))
      (fun _ _ _ _ h ↦ Φ.edgeEquiv.symm.injective h)
      (fun e he ↦ ⟨Φ.edgeEquiv e, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        have := hq (Φ.edgeEquiv e)
        rw [Equiv.symm_apply_apply] at this
        rw [this, he, Equiv.apply_symm_apply], by simp⟩)
      fun _ _ ↦ rfl
  have hbd : o'.boundary (f ∘ Φ.edgeEquiv.symm) w = o.boundary f (Φ.vertexEquiv.symm w) := by
    rw [o'.boundary_eq_sum, o.boundary_eq_sum,
      hsub o'.head o.head
        (fun e' ↦ by simpa [o'] using Φ.mapOrientation_head o (Φ.edgeEquiv.symm e')),
      hsub o'.tail o.tail
        (fun e' ↦ by simpa [o'] using Φ.mapOrientation_tail o (Φ.edgeEquiv.symm e'))]
  rw [hbd]
  exact (o.isFlow_def f).mp hf_flow _

/-- Multigraph isomorphisms preserve existence of a circular nowhere-zero `r`-flow. -/
theorem Iso.hasCircularFlow_iff {G : Graph α β} {H : Graph α' β'} [Finite E(G)] [Finite E(H)]
    (Φ : G.Iso H) (r : ℝ) :
    G.HasCircularFlow r ↔ H.HasCircularFlow r :=
  ⟨hasCircularFlow_of_iso Φ, hasCircularFlow_of_iso Φ.symm⟩

/-- Contracting any edge set `C` preserves existence of a circular nowhere-zero `r`-flow. -/
theorem HasCircularFlow.contractEdges {G : Graph α β} [Finite V(G)] [Finite E(G)] {r : ℝ}
    (h : G.HasCircularFlow r) (C : Set β) : (G.contractEdges C).HasCircularFlow r := by
  let := Fintype.ofFinite V(G); let := Fintype.ofFinite E(G)
  let := Fintype.ofFinite E(G.contractEdges C); classical
  obtain ⟨hr, o, f, hf_flow, hf_bnd⟩ := h
  let o' := o.contractEdges C
  let f' : E(G.contractEdges C) → ℝ :=
      fun e ↦ f ⟨e.val, ((G.edgeSet_contractEdges C).subset e.property).1⟩
  refine ⟨hr, o', f', (o'.isFlow_def f').mpr fun w ↦ ?_, fun e ↦ hf_bnd _⟩
  have hsum_zero : ∑ v : V(G) with G.contractProj C v.val = w.val, o.boundary f v = 0 :=
    Finset.sum_eq_zero fun v _ ↦ (o.isFlow_def f).mp hf_flow v
  have hsplit : (∑ v : V(G) with G.contractProj C v.val = w.val, o.boundary f v) =
      o'.boundary f' w := by
    have hq (q : E(G) → V(G)) :
        (∑ v : V(G) with G.contractProj C v.val = w.val, ∑ e : E(G) with q e = v, f e) =
          ∑ e : E(G) with G.contractProj C (q e).val = w.val, f e := by
      simp_rw [Finset.sum_filter]
      have hinner (v : V(G)) :
          (if G.contractProj C v.val = w.val then ∑ e : E(G), (if q e = v then f e else 0) else 0) =
            ∑ e : E(G), if G.contractProj C v.val = w.val ∧ q e = v then f e else 0 := by
        by_cases hv : G.contractProj C v.val = w.val <;> simp [hv]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hterm (v : V(G)) :
          (if G.contractProj C v.val = w.val ∧ q e = v then f e else 0) =
            if v = q e then (if G.contractProj C (q e).val = w.val then f e else 0) else 0 := by
        by_cases hv : v = q e
        · subst hv; simp [eq_comm]
        · simp [hv, Ne.symm hv]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [o.boundary_eq_sum, Finset.sum_sub_distrib, hq]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    have hsplit_e :
        (∑ e : E(G), ((if G.contractProj C (o.head e).val = w.val then f e else 0) -
          (if G.contractProj C (o.tail e).val = w.val then f e else 0))) =
        (∑ e : E(G) with e.val ∉ C, ((if G.contractProj C (o.head e).val = w.val then f e else 0) -
          (if G.contractProj C (o.tail e).val = w.val then f e else 0))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases heC : e.val ∈ C
      · have hreach : (G.restrict C).Reachable (o.tail e).val (o.head e).val :=
          IsLink.reachable (e := e.val) (by rw [G.restrict_isLink]; exact ⟨heC, o.isLink e⟩)
        have hproj : G.contractProj C (o.tail e).val = G.contractProj C (o.head e).val :=
          (G.contractProj_eq_iff_reachable_restrict (o.tail e).property).mpr hreach
        simp [heC, hproj]
      · simp [heC]
    rw [hsplit_e, o'.boundary_eq_sum]
    have hc (qc : E(G.contractEdges C) → V(G.contractEdges C)) (q : E(G) → V(G))
        (hqc : ∀ e' : E(G.contractEdges C),
          (qc e').val = G.contractProj C (q ⟨e'.val,
              ((G.edgeSet_contractEdges C).subset e'.property).1⟩).val) :
        (∑ e' : E(G.contractEdges C) with qc e' = w, f' e') =
          ∑ e : E(G) with e.val ∉ C ∧ G.contractProj C (q e).val = w.val, f e := by
      refine (Finset.sum_bij
        (fun (e' : E(G.contractEdges C)) _ ↦ ⟨e'.val,
            ((G.edgeSet_contractEdges C).subset e'.property).1⟩)
        (fun e' he' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
          have heC : e'.val ∉ C := ((G.edgeSet_contractEdges C).subset e'.property).2
          exact ⟨heC, (hqc e').symm.trans (congrArg Subtype.val he')⟩)
        (fun e₁ _ e₂ _ h ↦ Subtype.ext (congrArg (Subtype.val : E(G) → β) h))
        (fun e he ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          have he' : e.val ∈ E(G.contractEdges C) := by
            rw [G.edgeSet_contractEdges]; exact ⟨e.property, he.1⟩
          refine ⟨⟨e.val, he'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩,
            Subtype.ext rfl⟩
          exact (hqc ⟨e.val, he'⟩).trans he.2)
        fun _ _ ↦ rfl)
    rw [Finset.sum_sub_distrib]
    have hs (q : E(G) → V(G)) :
        (∑ e : E(G) with e.val ∉ C, if G.contractProj C (q e).val = w.val then f e else 0) =
          ∑ e : E(G) with e.val ∉ C ∧ G.contractProj C (q e).val = w.val, f e := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e.val ∉ C <;> by_cases hqw : G.contractProj C (q e).val =
          w.val <;> simp [he, hqw]
    rw [hs, hs, hc o'.head o.head fun e' ↦ o.contractEdges_head C e',
      hc o'.tail o.tail fun e' ↦ o.contractEdges_tail C e']
  exact hsplit.symm.trans hsum_zero

/-- The circular flow number $\phi(G) = \inf \{r \in \mathbb{R} \mid G \text{ has a circular
nowhere-zero } r\text{-flow}\}$. Equals `0` if `G` has a bridge (i.e., no circular flow). -/
noncomputable def circularFlowNumber (G : Graph α β) [Finite E(G)] : ℝ :=
  sInf {r : ℝ | G.HasCircularFlow r}

theorem circularFlowNumber_def (G : Graph α β) [Finite E(G)] :
    G.circularFlowNumber = sInf {r : ℝ | G.HasCircularFlow r} := by
  unfold circularFlowNumber
  rfl

theorem bddBelow_hasCircularFlow (G : Graph α β) [Finite E(G)] :
    BddBelow {r : ℝ | G.HasCircularFlow r} := ⟨1, fun _ h ↦ h.one_le⟩

theorem circularFlowNumber_le_of_hasCircularFlow {G : Graph α β} [Finite E(G)] {r : ℝ}
    (h : G.HasCircularFlow r) : G.circularFlowNumber ≤ r :=
  csInf_le (bddBelow_hasCircularFlow G) h

theorem le_circularFlowNumber {G : Graph α β} [Finite E(G)] {c : ℝ}
    (hne : ∃ r, G.HasCircularFlow r) (h : ∀ r, G.HasCircularFlow r → c ≤ r) :
    c ≤ G.circularFlowNumber :=
  le_csInf hne h

theorem one_le_circularFlowNumber {G : Graph α β} [Finite E(G)]
    (hne : ∃ r, G.HasCircularFlow r) : 1 ≤ G.circularFlowNumber :=
  le_circularFlowNumber hne fun _ hr ↦ hr.one_le

theorem two_le_circularFlowNumber_of_edgeSet_nonempty {G : Graph α β} [Finite E(G)]
    (hE : E(G).Nonempty) (hne : ∃ r, G.HasCircularFlow r) : 2 ≤ G.circularFlowNumber :=
  le_circularFlowNumber hne fun _ hr ↦ hr.two_le_of_edgeSet_nonempty hE

theorem circularFlowNumber_nonneg (G : Graph α β) [Finite E(G)] : 0 ≤ G.circularFlowNumber := by
  by_cases hne : ∃ r, G.HasCircularFlow r
  · exact le_trans zero_le_one (one_le_circularFlowNumber hne)
  · have hemp : {r : ℝ | G.HasCircularFlow r} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (not_exists.mp hne)
    rw [circularFlowNumber_def, hemp, Real.sInf_empty]

/-- Multigraph isomorphisms preserve `Graph.circularFlowNumber`. -/
theorem Iso.circularFlowNumber_eq {G : Graph α β} {H : Graph α' β'} [Finite E(G)] [Finite E(H)]
    (Φ : G.Iso H) : G.circularFlowNumber = H.circularFlowNumber := by
  simp only [circularFlowNumber_def, Φ.hasCircularFlow_iff]

/-- Edge contraction cannot increase `Graph.circularFlowNumber` when `G` admits a circular flow:
`(G.contractEdges C).circularFlowNumber ≤ G.circularFlowNumber`. -/
theorem circularFlowNumber_contractEdges_le (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hne : ∃ r, G.HasCircularFlow r) (C : Set β) :
    (G.contractEdges C).circularFlowNumber ≤ G.circularFlowNumber :=
  csInf_le_csInf (bddBelow_hasCircularFlow _) hne fun _ hr ↦ hr.contractEdges C

end CircularFlows

/-! ### Balanced Valuations and Cut Ratios -/

section BalancedValuations

variable {α : Type u} {β : Type v}

private theorem ncard_edgeCut_eq_filter_card {G : Graph α β} [Fintype E(G)] (o : G.Orientation)
    (S : Set α) [DecidablePred (· ∈ S)] :
    (G.edgeCut S).ncard =
      (Finset.univ.filter fun e : E(G) ↦ (o.head e).val ∈ S ∧ (o.tail e).val ∉ S).card +
        (Finset.univ.filter fun e : E(G) ↦ (o.tail e).val ∈ S ∧ (o.head e).val ∉ S).card := by
  classical
  let F₁ : Finset E(G) :=
    Finset.univ.filter fun e : E(G) ↦ (o.head e).val ∈ S ∧ (o.tail e).val ∉ S
  let F₂ : Finset E(G) :=
    Finset.univ.filter fun e : E(G) ↦ (o.tail e).val ∈ S ∧ (o.head e).val ∉ S
  have hd : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_filter]
    intro e _ h1 h2
    exact h1.2 h2.1
  rw [← Finset.card_union_of_disjoint hd, ← Set.ncard_coe_finset]
  have hnc : (G.edgeCut S).ncard = {e : E(G) | e.val ∈ G.edgeCut S}.ncard :=
    ((Set.ncard_subtype (· ∈ E(G)) (G.edgeCut S)).trans
      (congrArg Set.ncard (Set.inter_eq_left.mpr G.edgeCut_subset_edgeSet))).symm
  rw [hnc]
  refine congrArg Set.ncard (Set.ext fun e ↦ ?_)
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq, F₁, F₂, (o.isLink e).mem_edgeCut_iff]
  exact or_comm

private theorem finite_csInf_mem {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    sInf S ∈ S := by
  classical
  let F := hfin.toFinset
  have hFne : F.Nonempty := by simpa [F] using hne
  have hmin : F.min' hFne ∈ S := hfin.mem_toFinset.mp (Finset.min'_mem F hFne)
  have hle : F.min' hFne ≤ sInf S :=
    le_csInf hne fun x hx ↦ Finset.min'_le F x (hfin.mem_toFinset.mpr hx)
  have hge : sInf S ≤ F.min' hFne :=
    csInf_le ⟨F.min' hFne, fun x hx ↦ Finset.min'_le F x (hfin.mem_toFinset.mpr hx)⟩ hmin
  rwa [le_antisymm hge hle]

/-- Sum of an integer vertex valuation `b : α → ℤ` over the actual vertices `V(G) ∩ S`. -/
noncomputable def vertexSum (G : Graph α β) [Finite V(G)] (b : α → ℤ) (S : Set α) : ℤ := by
  let _ := Fintype.ofFinite V(G); classical
  exact ∑ v : V(G) with v.val ∈ S, b v.val

theorem vertexSum_def (G : Graph α β) [Fintype V(G)] (b : α → ℤ) (S : Set α)
    [DecidablePred (· ∈ S)] :
    G.vertexSum b S = ∑ v : V(G) with v.val ∈ S, b v.val := by
  unfold vertexSum
  congr!

@[simp]
theorem vertexSum_empty {G : Graph α β} [Finite V(G)] (b : α → ℤ) : G.vertexSum b ∅ = 0 := by
  let := Fintype.ofFinite V(G); classical simp [vertexSum_def]

@[simp]
theorem vertexSum_zero {G : Graph α β} [Finite V(G)] (S : Set α) : G.vertexSum 0 S = 0 := by
  let := Fintype.ofFinite V(G); classical simp [vertexSum_def]

@[simp]
theorem vertexSum_neg {G : Graph α β} [Finite V(G)] (b : α → ℤ) (S : Set α) :
    G.vertexSum (-b) S = -G.vertexSum b S := by
  let := Fintype.ofFinite V(G); classical
  simp [vertexSum_def, Finset.sum_neg_distrib]

@[simp]
theorem vertexSum_add {G : Graph α β} [Finite V(G)] (b₁ b₂ : α → ℤ) (S : Set α) :
    G.vertexSum (b₁ + b₂) S = G.vertexSum b₁ S + G.vertexSum b₂ S := by
  let := Fintype.ofFinite V(G); classical
  simp [vertexSum_def, Finset.sum_add_distrib]

@[simp]
theorem vertexSum_sub {G : Graph α β} [Finite V(G)] (b₁ b₂ : α → ℤ) (S : Set α) :
    G.vertexSum (b₁ - b₂) S = G.vertexSum b₁ S - G.vertexSum b₂ S := by
  let := Fintype.ofFinite V(G); classical
  simp [vertexSum_def, Finset.sum_sub_distrib]

@[simp]
theorem vertexSum_inter_vertexSet {G : Graph α β} [Finite V(G)] (b : α → ℤ) (S : Set α) :
    G.vertexSum b (S ∩ V(G)) = G.vertexSum b S := by
  let := Fintype.ofFinite V(G); classical
  rw [vertexSum_def, vertexSum_def]
  refine Finset.sum_congr (Finset.filter_congr fun v _ ↦ by simp [v.property]) fun _ _ ↦ rfl

@[simp]
theorem vertexSum_singleton {G : Graph α β} [Finite V(G)] (b : α → ℤ) {v : α} (hv : v ∈ V(G)) :
    G.vertexSum b {v} = b v := by
  let := Fintype.ofFinite V(G); classical
  rw [vertexSum_def]
  have hf : (Finset.univ.filter fun w : V(G) ↦ w.val ∈ ({v} : Set α)) = {⟨v, hv⟩} := by
    ext w; simp [Subtype.ext_iff]
  rw [hf, Finset.sum_singleton]

theorem vertexSum_union_disjoint {G : Graph α β} [Finite V(G)] (b : α → ℤ) {S T : Set α}
    (hdisj : Disjoint (S ∩ V(G)) (T ∩ V(G))) :
    G.vertexSum b (S ∪ T) = G.vertexSum b S + G.vertexSum b T := by
  let := Fintype.ofFinite V(G); classical
  rw [vertexSum_def, vertexSum_def, vertexSum_def]
  have hunion : (Finset.univ.filter fun v : V(G) ↦ v.val ∈ S ∪ T) =
      (Finset.univ.filter fun v : V(G) ↦ v.val ∈ S) ∪
        (Finset.univ.filter fun v : V(G) ↦ v.val ∈ T) := by
    ext v; simp [Finset.mem_union, Set.mem_union]
  have hd : Disjoint (Finset.univ.filter fun v : V(G) ↦ v.val ∈ S)
      (Finset.univ.filter fun v : V(G) ↦ v.val ∈ T) := by
    rw [Finset.disjoint_filter]
    intro v _ hvS hvT
    exact Set.disjoint_left.mp hdisj ⟨hvS, v.property⟩ ⟨hvT, v.property⟩
  rw [hunion, Finset.sum_union hd]

theorem vertexSum_sdiff {G : Graph α β} [Finite V(G)] (b : α → ℤ) {S T : Set α} (hT : T ⊆ S) :
    G.vertexSum b (S \ T) = G.vertexSum b S - G.vertexSum b T := by
  have hunion : (S \ T) ∪ T = S := Set.sdiff_union_of_subset hT
  have hdisj : Disjoint ((S \ T) ∩ V(G)) (T ∩ V(G)) :=
    disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left
  have hadd := vertexSum_union_disjoint (G := G) b hdisj
  rw [hunion] at hadd
  omega

theorem vertexSum_add_vertexSum_diff {G : Graph α β} [Finite V(G)] (b : α → ℤ) (S : Set α) :
    G.vertexSum b S + G.vertexSum b (V(G) \ S) = G.vertexSum b V(G) := by
  have hdisj : Disjoint ((S ∩ V(G)) ∩ V(G)) ((V(G) \ S) ∩ V(G)) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2.1.2 hx1.1.1
  have hunion : (S ∩ V(G)) ∪ (V(G) \ S) = V(G) := by
    ext x; simp only [Set.mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
  have h := vertexSum_union_disjoint (G := G) b hdisj
  rw [hunion, vertexSum_inter_vertexSet] at h
  exact h.symm

/-- A balanced valuation on a finite multigraph `G`: an integer vertex valuation `b : α → ℤ`
with total sum `0` over `V(G)`, `b(S) ≤ ∂(S)` for every vertex set `S`, and `b(v) ≡ ∂({v}) (mod 2)`
for every `v ∈ V(G)`. -/
structure IsBalancedValuation (G : Graph α β) [Finite V(G)] [Finite E(G)] (b : α → ℤ) : Prop where
  /-- Total valuation over `V(G)` vanishes (`b(V(G)) = 0`). -/
  vertexSum_vertexSet : G.vertexSum b V(G) = 0
  /-- Valuation of every subset is bounded above by its cut size (`b(S) ≤ ∂(S)`). -/
  vertexSum_le_ncard_edgeCut : ∀ S : Set α, G.vertexSum b S ≤ ((G.edgeCut S).ncard : ℤ)
  /-- Vertex parity matches nonloop cut-degree parity (`b(v) ≡ ∂({v}) (mod 2)`). -/
  modEq_ncard_edgeCut_singleton :
    ∀ v ∈ V(G), Int.ModEq 2 (b v) ((G.edgeCut {v}).ncard : ℤ)

theorem isBalancedValuation_def {G : Graph α β} [Finite V(G)] [Finite E(G)] (b : α → ℤ) :
    G.IsBalancedValuation b ↔
      G.vertexSum b V(G) = 0 ∧
        (∀ S : Set α, G.vertexSum b S ≤ ((G.edgeCut S).ncard : ℤ)) ∧
        (∀ v ∈ V(G), Int.ModEq 2 (b v) ((G.edgeCut {v}).ncard : ℤ)) :=
  ⟨fun h ↦ ⟨h.vertexSum_vertexSet, h.vertexSum_le_ncard_edgeCut, h.modEq_ncard_edgeCut_singleton⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsBalancedValuation

theorem vertexSum_diff_eq_neg {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsBalancedValuation b) (S : Set α) :
    G.vertexSum b (V(G) \ S) = -G.vertexSum b S := by
  have h := vertexSum_add_vertexSum_diff (G := G) b S
  rw [hb.vertexSum_vertexSet] at h
  omega

/-- Negating a balanced valuation produces a balanced valuation (`-b`). -/
theorem neg {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsBalancedValuation b) : G.IsBalancedValuation (-b) where
  vertexSum_vertexSet := by rw [vertexSum_neg, hb.vertexSum_vertexSet, neg_zero]
  vertexSum_le_ncard_edgeCut S := by
    rw [vertexSum_neg, ← hb.vertexSum_diff_eq_neg S, ← G.edgeCut_vertexSet_diff (S := S)]
    exact hb.vertexSum_le_ncard_edgeCut _
  modEq_ncard_edgeCut_singleton v hv := by
    have hm := hb.modEq_ncard_edgeCut_singleton v hv
    rw [Int.ModEq] at hm ⊢
    change (-b v) % 2 = ((G.edgeCut {v}).ncard : ℤ) % 2
    omega

theorem vertexSum_eq_zero_of_edgeCut_empty {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {b : α → ℤ} (hb : G.IsBalancedValuation b) {S : Set α} (hS : G.edgeCut S = ∅) :
    G.vertexSum b S = 0 := by
  have h1 := hb.vertexSum_le_ncard_edgeCut S
  have h2 := hb.vertexSum_le_ncard_edgeCut (V(G) \ S)
  rw [hS, ncard_empty] at h1
  rw [G.edgeCut_vertexSet_diff, hS, ncard_empty] at h2
  rw [hb.vertexSum_diff_eq_neg] at h2
  omega

theorem modEq_degree {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsBalancedValuation b) {v : α} (hv : v ∈ V(G)) :
    Int.ModEq 2 (b v) (G.degree v : ℤ) := by
  have hdeg := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut
    (S := ({v} : Finset α)) (by simpa using hv)
  simp only [Finset.coe_singleton, Finset.sum_singleton] at hdeg
  have hm := hb.modEq_ncard_edgeCut_singleton v hv
  rw [Int.ModEq] at hm ⊢
  omega

private theorem modEq_ncard_edgeCut_of_orientation {G : Graph α β} [Fintype V(G)] [Finite E(G)]
    (o : G.Orientation) (S : Set α) [DecidablePred (· ∈ S)] :
    Int.ModEq 2 (∑ v : V(G) with v.val ∈ S, o.boundary (fun _ ↦ (1 : ℤ)) v)
      ((G.edgeCut S).ncard : ℤ) := by
  let := Fintype.ofFinite E(G)
  have hsum := o.sum_boundary_filter_mem (S := S) (fun _ ↦ (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hcut := ncard_edgeCut_eq_filter_card o S
  rw [hsum, hcut, Int.ModEq]
  omega

theorem modEq_ncard_edgeCut {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsBalancedValuation b) (S : Set α) :
    Int.ModEq 2 (G.vertexSum b S) ((G.edgeCut S).ncard : ℤ) := by
  let := Fintype.ofFinite V(G); let := Fintype.ofFinite E(G); classical
  let o := Orientation.ofEdgeEnds G
  have hcut := modEq_ncard_edgeCut_of_orientation o S
  have hsingle (v : V(G)) : Int.ModEq 2 (b v.val) (o.boundary (fun _ ↦ (1 : ℤ)) v) := by
    have h1 := hb.modEq_ncard_edgeCut_singleton v.val v.property
    have h2 := modEq_ncard_edgeCut_of_orientation o {v.val}
    have hf : (Finset.univ.filter fun w : V(G) ↦ w.val ∈ ({v.val} : Set α)) = {v} := by
      ext w; simp [Subtype.ext_iff]
    rw [hf, Finset.sum_singleton] at h2
    exact h1.trans h2.symm
  have hsum : Int.ModEq 2 (G.vertexSum b S)
      (∑ v : V(G) with v.val ∈ S, o.boundary (fun _ ↦ (1 : ℤ)) v) := by
    rw [vertexSum_def]
    have hsub :
        (∑ v : V(G) with v.val ∈ S, b v.val) -
          (∑ v : V(G) with v.val ∈ S, o.boundary (fun _ ↦ (1 : ℤ)) v) =
          ∑ v : V(G) with v.val ∈ S, (b v.val - o.boundary (fun _ ↦ (1 : ℤ)) v) := by
      rw [Finset.sum_sub_distrib]
    have hdvd : (2 : ℤ) ∣
        (∑ v : V(G) with v.val ∈ S, b v.val) -
          (∑ v : V(G) with v.val ∈ S, o.boundary (fun _ ↦ (1 : ℤ)) v) := by
      rw [hsub]
      refine Finset.dvd_sum fun v _ ↦ Int.dvd_iff_emod_eq_zero.mpr ?_
      have hsv := hsingle v
      rw [Int.ModEq] at hsv
      omega
    rw [Int.ModEq]
    omega
  exact hsum.trans hcut

theorem even_ncard_edgeCut_add_vertexSum {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsBalancedValuation b) (S : Set α) :
    Even (((G.edgeCut S).ncard : ℤ) + G.vertexSum b S) := by
  have h := hb.modEq_ncard_edgeCut S
  rw [Int.even_iff]
  rw [Int.ModEq] at h
  omega

theorem even_ncard_edgeCut_sub_vertexSum {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsBalancedValuation b) (S : Set α) :
    Even (((G.edgeCut S).ncard : ℤ) - G.vertexSum b S) := by
  have h := hb.modEq_ncard_edgeCut S
  rw [Int.even_iff]
  rw [Int.ModEq] at h
  omega

theorem abs_le_ncard_edgeCut_singleton {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsBalancedValuation b) {v : α} (hv : v ∈ V(G)) :
    |b v| ≤ ((G.edgeCut {v}).ncard : ℤ) := by
  have h1 := hb.vertexSum_le_ncard_edgeCut {v}
  have h2 := hb.vertexSum_le_ncard_edgeCut (V(G) \ {v})
  rw [vertexSum_singleton b hv] at h1
  rw [hb.vertexSum_diff_eq_neg, vertexSum_singleton b hv, G.edgeCut_vertexSet_diff] at h2
  exact abs_le.mpr ⟨by omega, h1⟩

theorem abs_le_degree {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsBalancedValuation b) {v : α} (hv : v ∈ V(G)) :
    |b v| ≤ (G.degree v : ℤ) := by
  have hdeg := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut
    (S := ({v} : Finset α)) (by simpa using hv)
  simp only [Finset.coe_singleton, Finset.sum_singleton] at hdeg
  have h1 := hb.abs_le_ncard_edgeCut_singleton hv
  omega

end IsBalancedValuation

/-- An orientable balanced valuation on a finite multigraph `G`: a balanced valuation `b` such
that `b(S) < ∂(S)` strictly for every subset `S` with `∂(S) > 0` (`S ⊑ G`). -/
structure IsOrientableBalancedValuation (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (b : α → ℤ) : Prop extends G.IsBalancedValuation b where
  /-- Strict cut inequality `b(S) < ∂(S)` whenever `G.edgeCut S` is nonempty. -/
  vertexSum_lt_ncard_edgeCut :
    ∀ S : Set α, (G.edgeCut S).Nonempty → G.vertexSum b S < ((G.edgeCut S).ncard : ℤ)

theorem isOrientableBalancedValuation_def {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (b : α → ℤ) :
    G.IsOrientableBalancedValuation b ↔
      G.IsBalancedValuation b ∧
        ∀ S : Set α, (G.edgeCut S).Nonempty → G.vertexSum b S < ((G.edgeCut S).ncard : ℤ) :=
  ⟨fun h ↦ ⟨h.toIsBalancedValuation, h.vertexSum_lt_ncard_edgeCut⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsOrientableBalancedValuation

theorem isBalancedValuation {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) : G.IsBalancedValuation b :=
  hb.toIsBalancedValuation

theorem neg {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) : G.IsOrientableBalancedValuation (-b) where
  toIsBalancedValuation := hb.toIsBalancedValuation.neg
  vertexSum_lt_ncard_edgeCut S hne := by
    rw [vertexSum_neg, ← hb.toIsBalancedValuation.vertexSum_diff_eq_neg S,
      ← G.edgeCut_vertexSet_diff (S := S)]
    exact hb.vertexSum_lt_ncard_edgeCut _ (by simpa [G.edgeCut_vertexSet_diff] using hne)

theorem not_isBridge {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) {e : β} : ¬ G.IsBridge e := by
  intro hbr
  obtain ⟨S, hS⟩ := isEdgeCut_iff.mp hbr.isEdgeCut_singleton
  have hne : (G.edgeCut S).Nonempty := ⟨e, hS ▸ Set.mem_singleton e⟩
  have hnc : (G.edgeCut S).ncard = 1 := by rw [hS, ncard_singleton]
  have h1 := hb.vertexSum_lt_ncard_edgeCut S hne
  have h2 := hb.neg.vertexSum_lt_ncard_edgeCut S hne
  rw [vertexSum_neg, hnc] at h2
  rw [hnc] at h1
  have h0 : G.vertexSum b S = 0 := by omega
  have hm := hb.toIsBalancedValuation.modEq_ncard_edgeCut S
  rw [h0, hnc] at hm
  exact absurd hm (by decide)

end IsOrientableBalancedValuation

/-- Cut ratio $\phi(S, b) = (\partial(S) + b(S)) / (\partial(S) - b(S)) + 1$ for a subset
`S` and valuation `b`. -/
noncomputable def phiCut (G : Graph α β) [Finite V(G)] (b : α → ℤ) (S : Set α) : ℝ :=
  (((G.edgeCut S).ncard : ℝ) + (G.vertexSum b S : ℝ)) /
    (((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ)) + 1

theorem phiCut_def {G : Graph α β} [Finite V(G)] (b : α → ℤ) (S : Set α) :
    G.phiCut b S =
      (((G.edgeCut S).ncard : ℝ) + (G.vertexSum b S : ℝ)) /
        (((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ)) + 1 := by
  unfold phiCut
  rfl

theorem phiCut_vertexSum_vertexSet_zero {G : Graph α β} [Finite V(G)] {b : α → ℤ}
    (hb0 : G.vertexSum b V(G) = 0) (S : Set α) :
    G.phiCut b (V(G) \ S) = G.phiCut (-b) S := by
  have hdiff : G.vertexSum b (V(G) \ S) = -G.vertexSum b S := by
    have h := vertexSum_add_vertexSum_diff (G := G) b S
    rw [hb0] at h
    omega
  simp only [phiCut_def, G.edgeCut_vertexSet_diff, hdiff, vertexSum_neg, Int.cast_neg]

theorem phiCut_le_iff {G : Graph α β} [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) {S : Set α} (hS : (G.edgeCut S).Nonempty)
    {r : ℝ} :
    G.phiCut b S ≤ r ↔
      (((G.edgeCut S).ncard : ℝ) + (G.vertexSum b S : ℝ)) ≤
        (r - 1) * (((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ)) := by
  have hden : 0 < ((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ) := by
    have hlt := hb.vertexSum_lt_ncard_edgeCut S hS
    have : (G.vertexSum b S : ℝ) < ((G.edgeCut S).ncard : ℝ) := by exact_mod_cast hlt
    linarith
  rw [phiCut_def, ← le_sub_iff_add_le, div_le_iff₀ hden]

/-- Valuation flow number $\phi(b) = \max(1, \sup_{S \sqsubset G} \phi(S, b))$.
Agrees with $\max_{S \sqsubset G} \phi(S, b)$ whenever `G` has a nonempty edge cut, and equals
`1` when all edge cuts are empty. -/
noncomputable def valuationFlowNumber (G : Graph α β) [Finite V(G)] (b : α → ℤ) : ℝ :=
  sSup (insert (1 : ℝ) {r : ℝ | ∃ S : Set α, (G.edgeCut S).Nonempty ∧ G.phiCut b S = r})

theorem valuationFlowNumber_def {G : Graph α β} [Finite V(G)] (b : α → ℤ) :
    G.valuationFlowNumber b =
      sSup (insert (1 : ℝ) {r : ℝ | ∃ S : Set α, (G.edgeCut S).Nonempty ∧ G.phiCut b S = r}) := by
  unfold valuationFlowNumber
  rfl

private theorem finite_valuationFlowSet (G : Graph α β) [Finite V(G)] (b : α → ℤ) :
    (insert (1 : ℝ) {r : ℝ | ∃ S : Set α, (G.edgeCut S).Nonempty ∧ G.phiCut b S = r}).Finite := by
  let := Fintype.ofFinite V(G); classical
  refine Set.Finite.insert 1 ?_
  let img := Finset.univ.image (fun T : Finset V(G) ↦
    G.phiCut b (Subtype.val '' (T : Set V(G))))
  refine img.finite_toSet.subset ?_
  rintro r ⟨S, -, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  let T : Finset V(G) := Finset.univ.filter fun v : V(G) ↦ v.val ∈ S
  refine ⟨T, Finset.mem_univ _, ?_⟩
  have hset : Subtype.val '' (T : Set V(G)) = S ∩ V(G) := by
    ext x; simp [T, and_comm]
  have hecut : G.edgeCut (S ∩ V(G)) = G.edgeCut S := by
    ext e
    simp only [mem_edgeCut_iff]
    exact ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨u, v, huv, hu.1, fun h ↦ hv ⟨h, huv.right_mem⟩⟩,
      fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨u, v, huv, ⟨hu, huv.left_mem⟩, fun h ↦ hv h.1⟩⟩
  simp only [phiCut_def, hset, hecut, vertexSum_inter_vertexSet]

theorem one_le_valuationFlowNumber (G : Graph α β) [Finite V(G)] (b : α → ℤ) :
    1 ≤ G.valuationFlowNumber b := by
  rw [valuationFlowNumber_def]
  exact le_csSup (finite_valuationFlowSet G b).bddAbove (Set.mem_insert 1 _)

theorem phiCut_le_valuationFlowNumber {G : Graph α β} [Finite V(G)] (b : α → ℤ) {S : Set α}
    (hS : (G.edgeCut S).Nonempty) : G.phiCut b S ≤ G.valuationFlowNumber b := by
  rw [valuationFlowNumber_def]
  exact le_csSup (finite_valuationFlowSet G b).bddAbove (Set.mem_insert_of_mem 1 ⟨S, hS, rfl⟩)

theorem valuationFlowNumber_le_iff {G : Graph α β} [Finite V(G)] (b : α → ℤ) {r : ℝ}
    (hr : 1 ≤ r) :
    G.valuationFlowNumber b ≤ r ↔
      ∀ S : Set α, (G.edgeCut S).Nonempty → G.phiCut b S ≤ r := by
  rw [valuationFlowNumber_def]
  refine ⟨fun h S hS ↦ (le_csSup (finite_valuationFlowSet G b).bddAbove
      (Set.mem_insert_of_mem 1 ⟨S, hS, rfl⟩)).trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.insert_nonempty 1 _) ?_
  rintro x (rfl | ⟨S, hS, rfl⟩)
  exacts [hr, h S hS]

theorem valuationFlowNumber_neg {G : Graph α β} [Finite V(G)] {b : α → ℤ}
    (hb0 : G.vertexSum b V(G) = 0) :
    G.valuationFlowNumber (-b) = G.valuationFlowNumber b := by
  simp only [valuationFlowNumber_def]
  congr 1
  ext r
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine or_congr Iff.rfl ⟨fun ⟨S, hS, hEq⟩ ↦ ?_, fun ⟨S, hS, hEq⟩ ↦ ?_⟩
  · refine ⟨V(G) \ S, by simpa [G.edgeCut_vertexSet_diff] using hS, ?_⟩
    rw [phiCut_vertexSum_vertexSet_zero hb0, hEq]
  · refine ⟨V(G) \ S, by simpa [G.edgeCut_vertexSet_diff] using hS, ?_⟩
    rw [← hEq, phiCut_vertexSum_vertexSet_zero (by rw [vertexSum_neg, hb0, neg_zero]), neg_neg]

theorem two_le_valuationFlowNumber_of_nonempty_cut {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b) {S₀ : Set α}
    (hS₀ : (G.edgeCut S₀).Nonempty) :
    2 ≤ G.valuationFlowNumber b := by
  have aux (S : Set α) (hS : (G.edgeCut S).Nonempty) (hnn : 0 ≤ G.vertexSum b S) :
      2 ≤ G.valuationFlowNumber b := by
    have hcutpos : (0 : ℝ) < (G.edgeCut S).ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite E(G) |>.subset G.edgeCut_subset_edgeSet)).mpr hS
    have hb0 : (0 : ℝ) ≤ G.vertexSum b S := by exact_mod_cast hnn
    have hden : (0 : ℝ) < (G.edgeCut S).ncard - G.vertexSum b S := by
      have : (G.vertexSum b S : ℝ) < (G.edgeCut S).ncard := by
        exact_mod_cast hb.vertexSum_lt_ncard_edgeCut S hS
      linarith
    have h1 : 1 ≤ G.phiCut b S - 1 := by
      rw [phiCut_def, add_sub_cancel_right, le_div_iff₀ hden, one_mul]; linarith
    exact (by linarith : 2 ≤ G.phiCut b S).trans (phiCut_le_valuationFlowNumber b hS)
  by_cases hnonneg : 0 ≤ G.vertexSum b S₀
  · exact aux S₀ hS₀ hnonneg
  · exact aux (V(G) \ S₀) (by simpa [G.edgeCut_vertexSet_diff] using hS₀)
      (by rw [hb.isBalancedValuation.vertexSum_diff_eq_neg]; omega)

theorem two_le_valuationFlowNumber_of_loopless {G : Graph α β} [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hE : E(G).Nonempty) {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) :
    2 ≤ G.valuationFlowNumber b := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
  have hne : u ≠ v := huv.ne
  have hS : (G.edgeCut {u}).Nonempty := ⟨e, huv.mem_edgeCut_iff.mpr (.inl ⟨rfl, hne.symm⟩)⟩
  exact two_le_valuationFlowNumber_of_nonempty_cut hb hS

end BalancedValuations

/-! ### Balanced Valuation Theorem and Flow Attainment -/

section BalancedValuationTheorem

variable {α : Type u} {β : Type v}

private theorem hasCircularFlow_to_orientableBalancedValuation {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {r : ℝ} (h : G.HasCircularFlow r) :
    ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧
      ∀ S : Set α, (G.edgeCut S).Nonempty → G.phiCut b S ≤ r := by
  let := Fintype.ofFinite V(G); let := Fintype.ofFinite E(G); classical
  obtain ⟨-, o, f, hf_flow, hf_bnd⟩ := h
  let b : α → ℤ := fun x ↦ if hx : x ∈ V(G) then o.boundary (fun _ ↦ (1 : ℤ)) ⟨x, hx⟩ else 0
  have hb_sum (S : Set α) :
      G.vertexSum b S = ∑ v : V(G) with v.val ∈ S, o.boundary (fun _ ↦ (1 : ℤ)) v := by
    rw [vertexSum_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [b, v.property]
  have hin_out (S : Set α) :
      let F_in := Finset.univ.filter fun e : E(G) ↦ (o.head e).val ∈ S ∧ (o.tail e).val ∉ S
      let F_out := Finset.univ.filter fun e : E(G) ↦ (o.tail e).val ∈ S ∧ (o.head e).val ∉ S
      (G.edgeCut S).ncard = F_in.card + F_out.card ∧
        G.vertexSum b S = (F_in.card : ℤ) - (F_out.card : ℤ) ∧
        (∑ e ∈ F_in, f e) = ∑ e ∈ F_out, f e := by
    intro F_in F_out
    have hnc := ncard_edgeCut_eq_filter_card o S
    have hb_eq : G.vertexSum b S = (F_in.card : ℤ) - (F_out.card : ℤ) := by
      rw [hb_sum, o.sum_boundary_filter_mem (S := S) (fun _ ↦ (1 : ℤ))]
      simp [F_in, F_out]
    have hf_eq : (∑ e ∈ F_in, f e) = ∑ e ∈ F_out, f e := by
      have h0 : (∑ v : V(G) with v.val ∈ S, o.boundary f v) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ (o.isFlow_def f).mp hf_flow v
      rw [o.sum_boundary_filter_mem (S := S) f] at h0
      exact sub_eq_zero.mp h0
    exact ⟨hnc, hb_eq, hf_eq⟩
  have hb_bal : G.IsBalancedValuation b :=
    { vertexSum_vertexSet := by
        rw [hb_sum]
        have hf : (Finset.univ.filter fun v : V(G) ↦ v.val ∈ V(G)) = Finset.univ := by
          ext v; simp
        rw [hf]
        exact o.sum_boundary_eq_zero _
      vertexSum_le_ncard_edgeCut := fun S ↦ by
        obtain ⟨hnc, hb_eq, _⟩ := hin_out S
        omega
      modEq_ncard_edgeCut_singleton := fun v hv ↦ by
        obtain ⟨hnc, hb_eq, _⟩ := hin_out {v}
        rw [vertexSum_singleton b hv] at hb_eq
        rw [hnc, hb_eq, Int.ModEq]
        omega }
  have hb_ori : G.IsOrientableBalancedValuation b :=
    { toIsBalancedValuation := hb_bal
      vertexSum_lt_ncard_edgeCut := fun S hne ↦ by
        obtain ⟨hnc, hb_eq, hf_eq⟩ := hin_out S
        set F_in := Finset.univ.filter fun e : E(G) ↦ (o.head e).val ∈ S ∧ (o.tail e).val ∉ S
        set F_out := Finset.univ.filter fun e : E(G) ↦ (o.tail e).val ∈ S ∧ (o.head e).val ∉ S
        have hpos_sum : 0 < F_in.card + F_out.card := by
          rw [← hnc]
          exact (Set.ncard_pos ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet)).mpr hne
        have hfout_pos : 0 < F_out.card := by
          by_contra h0
          have hfz : F_out = ∅ := Finset.card_eq_zero.mp (by omega)
          have hfin_pos : 0 < F_in.card := by omega
          obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hfin_pos
          have hle : (1 : ℝ) ≤ ∑ e ∈ F_in, f e := by
            have := Finset.single_le_sum (fun e _ ↦ le_trans zero_le_one (hf_bnd e).1) he₀
            linarith [(hf_bnd e₀).1]
          rw [hf_eq, hfz, Finset.sum_empty] at hle
          linarith
        omega }
  refine ⟨b, hb_ori, fun S hne ↦ ?_⟩
  obtain ⟨hnc, hb_eq, hf_eq⟩ := hin_out S
  set F_in := Finset.univ.filter fun e : E(G) ↦ (o.head e).val ∈ S ∧ (o.tail e).val ∉ S
  set F_out := Finset.univ.filter fun e : E(G) ↦ (o.tail e).val ∈ S ∧ (o.head e).val ∉ S
  have hlo : (F_in.card : ℝ) ≤ ∑ e ∈ F_in, f e := by
    calc (F_in.card : ℝ) = ∑ _e ∈ F_in, (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ F_in, f e := Finset.sum_le_sum fun e _ ↦ (hf_bnd e).1
  have hhi : (∑ e ∈ F_out, f e) ≤ (F_out.card : ℝ) * (r - 1) := by
    calc (∑ e ∈ F_out, f e) ≤ ∑ _e ∈ F_out, (r - 1) :=
          Finset.sum_le_sum fun e _ ↦ (hf_bnd e).2
      _ = (F_out.card : ℝ) * (r - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [phiCut_le_iff hb_ori hne]
  have h1 : ((G.edgeCut S).ncard : ℝ) + (G.vertexSum b S : ℝ) = 2 * (F_in.card : ℝ) := by
    have : ((G.edgeCut S).ncard : ℤ) + G.vertexSum b S = 2 * (F_in.card : ℤ) := by omega
    exact_mod_cast this
  have h2 : ((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ) = 2 * (F_out.card : ℝ) := by
    have : ((G.edgeCut S).ncard : ℤ) - G.vertexSum b S = 2 * (F_out.card : ℤ) := by omega
    exact_mod_cast this
  rw [h1, h2]
  nlinarith

private theorem orientableBalancedValuation_to_hasCircularFlow {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b)
    {r : ℝ} (hr : 2 ≤ r) (hphi : ∀ S : Set α, (G.edgeCut S).Nonempty → G.phiCut b S ≤ r) :
    G.HasCircularFlow r := by
  let := Fintype.ofFinite V(G); let := Fintype.ofFinite E(G); classical
  let o₀ := Orientation.ofEdgeEnds G
  let : ∀ x y : V(G), Fintype (o₀.Hom x y) := fun x y ↦ Fintype.ofFinite (o₀.Hom x y)
  let b₀ : V(G) → ℤ := o₀.boundary (fun _ ↦ (1 : ℤ))
  have hb_even (v : V(G)) : Int.ModEq 2 (b v.val) (b₀ v) := by
    have h1 := hb.modEq_ncard_edgeCut_singleton v.val v.property
    have h2 := IsBalancedValuation.modEq_ncard_edgeCut_of_orientation o₀ {v.val}
    have hf : (Finset.univ.filter fun w : V(G) ↦ w.val ∈ ({v.val} : Set α)) = {v} := by
      ext w; simp [Subtype.ext_iff]
    rw [hf, Finset.sum_singleton] at h2
    exact h1.trans h2.symm
  let d : V(G) → ℤ := fun v ↦ (b v.val + b₀ v) / 2
  have hd2 (v : V(G)) : 2 * d v = b v.val + b₀ v := by
    have hm := hb_even v
    rw [Int.ModEq] at hm
    dsimp only [d]
    omega
  have hd_sum : ∑ v : V(G), d v = 0 := by
    have h2sum : 2 * ∑ v : V(G), d v = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun v _ ↦ hd2 v, Finset.sum_add_distrib]
      have hbv : ∑ v : V(G), b v.val = G.vertexSum b V(G) := by
        rw [vertexSum_def]
        refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).symm
        ext v; simp
      rw [hbv, hb.vertexSum_vertexSet, o₀.sum_boundary_eq_zero, add_zero]
    omega
  have in_out_o (o' : G.Orientation) (S : Finset V(G)) :
      let Sα : Set α := Subtype.val '' (S : Set V(G))
      let F_in := Finset.univ.filter fun e : E(G) ↦ (o'.head e).val ∈ Sα ∧ (o'.tail e).val ∉ Sα
      let F_out := Finset.univ.filter fun e : E(G) ↦ (o'.tail e).val ∈ Sα ∧ (o'.head e).val ∉ Sα
      (G.edgeCut Sα).ncard = F_in.card + F_out.card ∧
        (∑ v ∈ S, o'.boundary (fun _ ↦ (1 : ℤ)) v) = (F_in.card : ℤ) - (F_out.card : ℤ) ∧
        F_in.card = (Finset.univ.filter fun e : E(G) ↦ o'.tail e ∉ S ∧ o'.head e ∈ S).card ∧
        F_out.card = (Finset.univ.filter fun e : E(G) ↦ o'.tail e ∈ S ∧ o'.head e ∉ S).card := by
    intro Sα F_in F_out
    have hmem_iff : ∀ v : V(G), v.val ∈ Sα ↔ v ∈ S := fun v ↦ by
      simp [Sα, Subtype.val_injective.mem_set_image]
    have hF : (Finset.univ.filter fun v : V(G) ↦ v.val ∈ Sα) = S := by
      ext v; simp [hmem_iff]
    have hnc := ncard_edgeCut_eq_filter_card o' Sα
    have hsum : (∑ v ∈ S, o'.boundary (fun _ ↦ (1 : ℤ)) v) =
        (F_in.card : ℤ) - (F_out.card : ℤ) := by
      have hb1 := o'.sum_boundary_filter_mem (S := Sα) (fun _ ↦ (1 : ℤ))
      rw [hF] at hb1
      simpa [F_in, F_out] using hb1
    have h1 : F_in.card =
        (Finset.univ.filter fun e : E(G) ↦ o'.tail e ∉ S ∧ o'.head e ∈ S).card := by
      congr 1; ext e; simp [F_in, hmem_iff, and_comm]
    have h2 : F_out.card =
        (Finset.univ.filter fun e : E(G) ↦ o'.tail e ∈ S ∧ o'.head e ∉ S).card := by
      congr 1; ext e; simp [F_out, hmem_iff]
    exact ⟨hnc, hsum, h1, h2⟩
  let loZ : Assignment o₀.Hom ℤ := 0
  let hiZ : Assignment o₀.Hom ℤ := 1
  have hcutZ : ∀ S : Finset V(G), (∑ v ∈ S, d v) + arrowSum loZ S Sᶜ ≤ arrowSum hiZ Sᶜ S := by
    intro S
    let Sα : Set α := Subtype.val '' (S : Set V(G))
    obtain ⟨hnc, hsum₀, hfin, _⟩ := in_out_o o₀ S
    have hbv : G.vertexSum b Sα = ∑ v ∈ S, b v.val := by
      rw [vertexSum_def]
      refine Finset.sum_congr (by ext v; simp [Sα]) fun _ _ ↦ rfl
    have hcut_b := hb.vertexSum_le_ncard_edgeCut Sα
    rw [hbv, hnc] at hcut_b
    have h2d : 2 * ∑ v ∈ S, d v = (∑ v ∈ S, b v.val) + ∑ v ∈ S, b₀ v := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun v _ ↦ hd2 v, Finset.sum_add_distrib]
    change (∑ v ∈ S, d v) + arrowSum (0 : Assignment o₀.Hom ℤ) S Sᶜ ≤
      arrowSum (1 : Assignment o₀.Hom ℤ) Sᶜ S
    rw [arrowSum_zero, add_zero, arrowSum_one_eq_card_filter, ← hfin]
    dsimp only [b₀] at h2d
    omega
  obtain ⟨x, hx_mem⟩ := ExcessFlow.exists_mem_of_forall_cut (lo := loZ) (hi := hiZ)
    (fun _ _ _ ↦ by norm_num [loZ, hiZ]) hd_sum hcutZ ⊤
    (fun _ _ _ ↦ AddSubgroup.mem_top _) (fun _ _ _ ↦ AddSubgroup.mem_top _)
    (fun _ ↦ AddSubgroup.mem_top _)
  let o : G.Orientation :=
    { tail := fun e ↦ if x.val (o₀.arrow e) = 1 then o₀.tail e else o₀.head e
      head := fun e ↦ if x.val (o₀.arrow e) = 1 then o₀.head e else o₀.tail e
      isLink := fun e ↦ by split_ifs <;> [exact o₀.isLink e; exact (o₀.isLink e).symm] }
  have ho_b (v : V(G)) : o.boundary (fun _ ↦ (1 : ℤ)) v = b v.val := by
    have hx_01 (e : E(G)) : x.val (o₀.arrow e) = 0 ∨ x.val (o₀.arrow e) = 1 := by
      have hlo := x.mem_Icc.1 _ _ (o₀.arrow e)
      have hhi := x.mem_Icc.2 _ _ (o₀.arrow e)
      dsimp [loZ, hiZ] at hlo hhi
      omega
    have hsplit : o.boundary (fun _ ↦ (1 : ℤ)) v =
        o₀.boundary (fun e ↦ 2 * x.val (o₀.arrow e) - 1) v := by
      rw [o.boundary_eq_sum, o₀.boundary_eq_sum]
      simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [o]
      rcases hx_01 e with h0 | h1
      · simp [h0]; split_ifs <;> ring
      · simp [h1]
    have hfn : (fun e : E(G) ↦ 2 * x.val (o₀.arrow e) - 1) =
        (2 : ℤ) • (fun e : E(G) ↦ x.val (o₀.arrow e)) - (fun _ ↦ (1 : ℤ)) := by
      ext e; simp [zsmul_eq_mul]
    rw [hsplit, hfn, o₀.boundary_sub, o₀.boundary_zsmul, excessAt_of_assignment, x.excessAt_eq,
      zsmul_eq_mul]
    change 2 * d v - o₀.boundary (fun _ ↦ 1) v = b v.val
    rw [hd2 v]
    dsimp only [b₀]
    ring
  let : ∀ x y : V(G), Fintype (o.Hom x y) := fun x y ↦ Fintype.ofFinite (o.Hom x y)
  let loR : Assignment o.Hom ℝ := fun _ _ _ ↦ 1
  let hiR : Assignment o.Hom ℝ := fun _ _ _ ↦ r - 1
  have hloR : loR ≤ hiR := fun _ _ _ ↦ by dsimp [loR, hiR]; linarith
  have hcutR : ∀ S : Finset V(G), arrowSum loR Sᶜ S ≤ arrowSum hiR S Sᶜ := by
    intro S
    let Sα : Set α := Subtype.val '' (S : Set V(G))
    obtain ⟨hnc, hsum, hfin, hfout⟩ := in_out_o o S
    change (G.edgeCut Sα).ncard =
      (Finset.univ.filter fun e : E(G) ↦ (o.head e).val ∈ Sα ∧ (o.tail e).val ∉ Sα).card +
        (Finset.univ.filter fun e : E(G) ↦ (o.tail e).val ∈ Sα ∧ (o.head e).val ∉ Sα).card at hnc
    change (∑ v ∈ S, o.boundary (fun _ ↦ (1 : ℤ)) v) =
      ((Finset.univ.filter fun e : E(G) ↦ (o.head e).val ∈ Sα ∧ (o.tail e).val ∉ Sα).card : ℤ) -
        ((Finset.univ.filter fun e : E(G) ↦ (o.tail e).val ∈ Sα ∧ (o.head e).val ∉ Sα).card : ℤ)
      at hsum
    change (Finset.univ.filter fun e : E(G) ↦ (o.head e).val ∈ Sα ∧ (o.tail e).val ∉ Sα).card =
      (Finset.univ.filter fun e : E(G) ↦ o.tail e ∉ S ∧ o.head e ∈ S).card at hfin
    change (Finset.univ.filter fun e : E(G) ↦ (o.tail e).val ∈ Sα ∧ (o.head e).val ∉ Sα).card =
      (Finset.univ.filter fun e : E(G) ↦ o.tail e ∈ S ∧ o.head e ∉ S).card at hfout
    have hbv : G.vertexSum b Sα = ∑ v ∈ S, b v.val := by
      rw [vertexSum_def]
      refine Finset.sum_congr (by ext v; simp [Sα]) fun _ _ ↦ rfl
    have hbo : (∑ v ∈ S, o.boundary (fun _ ↦ (1 : ℤ)) v) = ∑ v ∈ S, b v.val :=
      Finset.sum_congr rfl fun v _ ↦ ho_b v
    rw [hbo, ← hbv] at hsum
    rw [show loR = 1 from rfl, arrowSum_one_eq_card_filter,
      arrowSum_const_swap_eq_card_filter_mul, ← hfin, ← hfout]
    by_cases hne : (G.edgeCut Sα).Nonempty
    · have hphiS := (phiCut_le_iff hb hne).mp (hphi Sα hne)
      set F_in := Finset.univ.filter fun e : E(G) ↦ (o.head e).val ∈ Sα ∧ (o.tail e).val ∉ Sα
      set F_out := Finset.univ.filter fun e : E(G) ↦ (o.tail e).val ∈ Sα ∧ (o.head e).val ∉ Sα
      have h1 : ((G.edgeCut Sα).ncard : ℝ) + (G.vertexSum b Sα : ℝ) =
          2 * (F_in.card : ℝ) := by
        have : ((G.edgeCut Sα).ncard : ℤ) + G.vertexSum b Sα = 2 * (F_in.card : ℤ) := by omega
        exact_mod_cast this
      have h2 : ((G.edgeCut Sα).ncard : ℝ) - (G.vertexSum b Sα : ℝ) =
          2 * (F_out.card : ℝ) := by
        have : ((G.edgeCut Sα).ncard : ℤ) - G.vertexSum b Sα = 2 * (F_out.card : ℤ) := by omega
        exact_mod_cast this
      rw [h1, h2] at hphiS
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, ncard_empty] at hnc
      have hin0 :
          (Finset.univ.filter fun e : E(G) ↦ (o.head e).val ∈ Sα ∧
              (o.tail e).val ∉ Sα).card = 0 := by
        omega
      have hout0 :
          (Finset.univ.filter fun e : E(G) ↦ (o.tail e).val ∈ Sα ∧
              (o.head e).val ∉ Sα).card = 0 := by
        omega
      simp [hin0, hout0]
  obtain ⟨gR, hgR_Icc, hgR_circ⟩ := (exists_isCirculation_iff hloR).mpr hcutR
  refine ⟨by linarith, o, fun e ↦ gR (o.arrow e), (o.isFlow_def _).mpr fun v ↦ ?_,
    fun e ↦ ⟨hgR_Icc.1 _ _ _, hgR_Icc.2 _ _ _⟩⟩
  rw [excessAt_of_assignment]
  exact (isCirculation_iff gR).mp hgR_circ v

/-- **Balanced Valuation Theorem (`r ≥ 2`)**: a finite multigraph `G` admits a circular
nowhere-zero `r`-flow (`2 ≤ r`) if and only if it admits an orientable balanced valuation `b`
satisfying `phiCut G b S ≤ r` for every nonempty edge cut `G.edgeCut S`. -/
theorem exists_hasCircularFlow_iff_exists_orientableBalancedValuation {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {r : ℝ} (hr : 2 ≤ r) :
    G.HasCircularFlow r ↔
      ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧
        ∀ S : Set α, (G.edgeCut S).Nonempty → G.phiCut b S ≤ r :=
  ⟨hasCircularFlow_to_orientableBalancedValuation,
    fun ⟨_, hb, hphi⟩ ↦ orientableBalancedValuation_to_hasCircularFlow hb hr hphi⟩

/-- **Balanced Valuation Theorem (Loopless Form, `r ≥ 1`)**: for a finite loopless multigraph
`G` and `1 ≤ r`, `G` admits a circular nowhere-zero `r`-flow if and only if it admits an
orientable balanced valuation `b` with `G.valuationFlowNumber b ≤ r`. -/
theorem exists_hasCircularFlow_iff_exists_orientableBalancedValuation_of_loopless
    {G : Graph α β} [Finite V(G)] [Finite E(G)] [G.Loopless] {r : ℝ} (hr : 1 ≤ r) :
    G.HasCircularFlow r ↔
      ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧ G.valuationFlowNumber b ≤ r := by
  by_cases hE : E(G).Nonempty
  · constructor
    · intro h
      have hr2 : 2 ≤ r := h.two_le_of_edgeSet_nonempty hE
      obtain ⟨b, hb, hphi⟩ := hasCircularFlow_to_orientableBalancedValuation h
      exact ⟨b, hb, (valuationFlowNumber_le_iff b hr).mpr hphi⟩
    · rintro ⟨b, hb, hval⟩
      have hr2 : 2 ≤ r := (two_le_valuationFlowNumber_of_loopless hE hb).trans hval
      exact orientableBalancedValuation_to_hasCircularFlow hb hr2
        ((valuationFlowNumber_le_iff b hr).mp hval)
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    have hcut0 (S : Set α) : G.edgeCut S = ∅ := Set.eq_empty_of_subset G.edgeCut_subset_edgeSet hE
    constructor
    · intro _
      refine ⟨0, ⟨⟨by simp, fun S ↦ by simp, fun v _ ↦ by simp [hcut0 {v}, Int.ModEq]⟩,
        fun S hne ↦ absurd hne (by simp [hcut0 S])⟩,
        (valuationFlowNumber_le_iff 0 hr).mpr fun S hne ↦ absurd hne (by simp [hcut0 S])⟩
    · intro _
      refine ⟨hr, Orientation.ofEdgeEnds G, fun e ↦ absurd e.property (by simp [hE]),
        (Orientation.isFlow_def _ _).mpr fun v ↦ ?_, fun e ↦ absurd e.property (by simp [hE])⟩
      let := Fintype.ofFinite E(G)
      have : IsEmpty E(G) := Set.isEmpty_coe_sort.mpr hE
      classical rw [Orientation.boundary_eq_sum]; simp

private theorem exists_orientableBalancedValuation_of_bridgeless {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hbr : ∀ e ∈ E(G), ¬ G.IsBridge e) :
    ∃ b : α → ℤ, G.IsOrientableBalancedValuation b := by
  let o := Orientation.ofEdgeEnds G
  obtain ⟨F, hF⟩ := (o.exists_isIntKFlow_eight_iff_forall_not_isBridge).mpr
    (fun e hb ↦ hbr e hb.mem_edgeSet hb)
  obtain ⟨b, hb, _⟩ := hasCircularFlow_to_orientableBalancedValuation
    (HasCircularFlow.of_isIntKFlow (by omega) hF)
  exact ⟨b, hb⟩

/-- For any finite loopless multigraph `G`, `G.circularFlowNumber` equals the infimum of
`G.valuationFlowNumber b` over all orientable balanced valuations `b` of `G`. -/
theorem circularFlowNumber_eq_sInf_valuationFlowNumber {G : Graph α β}
    [Finite V(G)] [Finite E(G)] [G.Loopless] :
    G.circularFlowNumber = sInf {r : ℝ |
      ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧ G.valuationFlowNumber b = r} := by
  let S₁ := {r : ℝ | G.HasCircularFlow r}
  let S₂ := {r : ℝ | ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧ G.valuationFlowNumber b = r}
  by_cases hbr : ∀ e ∈ E(G), ¬ G.IsBridge e
  · obtain ⟨b₀, hb₀⟩ := exists_orientableBalancedValuation_of_bridgeless hbr
    have hne₂ : S₂.Nonempty := ⟨G.valuationFlowNumber b₀, b₀, hb₀, rfl⟩
    have h1_₂ : ∀ r ∈ S₂, 1 ≤ r := by
      rintro _ ⟨b, _, rfl⟩; exact one_le_valuationFlowNumber G b
    have hne₁ : S₁.Nonempty :=
      ⟨G.valuationFlowNumber b₀,
        (exists_hasCircularFlow_iff_exists_orientableBalancedValuation_of_loopless
          (one_le_valuationFlowNumber G b₀)).mpr ⟨b₀, hb₀, le_rfl⟩⟩
    apply le_antisymm
    · refine le_csInf hne₂ ?_
      rintro _ ⟨b, hb, rfl⟩
      refine csInf_le (bddBelow_hasCircularFlow G) ?_
      exact (exists_hasCircularFlow_iff_exists_orientableBalancedValuation_of_loopless
        (one_le_valuationFlowNumber G b)).mpr ⟨b, hb, le_rfl⟩
    · refine le_csInf hne₁ fun r hr ↦ ?_
      obtain ⟨b, hb, hle⟩ :=
        (exists_hasCircularFlow_iff_exists_orientableBalancedValuation_of_loopless hr.one_le).mp hr
      exact (csInf_le ⟨1, h1_₂⟩ ⟨b, hb, rfl⟩).trans hle
  · push Not at hbr
    obtain ⟨e, -, he⟩ := hbr
    have hemp₁ : S₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ he.not_hasCircularFlow r hr
    have hemp₂ : S₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r ⟨_, hb, _⟩ ↦ hb.not_isBridge he
    dsimp only [S₁, S₂] at hemp₁ hemp₂
    rw [circularFlowNumber_def, hemp₁, hemp₂]

private theorem finite_valuationFlowNumber_image (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    {r : ℝ | ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧
      G.valuationFlowNumber b = r}.Finite := by
  let := Fintype.ofFinite V(G); classical
  let box : Finset (V(G) → ℤ) :=
    Fintype.piFinset fun v : V(G) ↦ Finset.Icc (-(G.degree v.val : ℤ)) (G.degree v.val : ℤ)
  let ext (f : V(G) → ℤ) (x : α) : ℤ := if hx : x ∈ V(G) then f ⟨x, hx⟩ else 0
  have hext (b : α → ℤ) (x : α) (hx : x ∈ V(G)) : ext (fun v : V(G) ↦ b v.val) x = b x := by
    simp [ext, hx]
  have hphi_ext (b : α → ℤ) :
      G.valuationFlowNumber b = G.valuationFlowNumber (ext fun v : V(G) ↦ b v.val) := by
    have hvsum (S : Set α) : G.vertexSum b S = G.vertexSum (ext fun v : V(G) ↦ b v.val) S := by
      rw [vertexSum_def, vertexSum_def]
      exact Finset.sum_congr rfl fun v _ ↦ (hext b v.val v.property).symm
    simp only [valuationFlowNumber_def, phiCut_def, hvsum]
  refine (box.finite_toSet.image (fun f ↦ G.valuationFlowNumber (ext f))).subset ?_
  rintro r ⟨b, hb, rfl⟩
  refine ⟨fun v : V(G) ↦ b v.val, ?_, (hphi_ext b).symm⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro v
  rw [Finset.mem_Icc]
  exact abs_le.mp (hb.toIsBalancedValuation.abs_le_degree v.property)

/-- For any finite loopless bridgeless multigraph `G`, there exists an orientable balanced
valuation `b` attaining `G.valuationFlowNumber b = G.circularFlowNumber`. -/
theorem exists_valuationFlowNumber_eq_circularFlowNumber {G : Graph α β}
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hbr : ∀ e ∈ E(G), ¬ G.IsBridge e) :
    ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧
      G.valuationFlowNumber b = G.circularFlowNumber := by
  let S₂ := {r : ℝ | ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧ G.valuationFlowNumber b = r}
  obtain ⟨b₀, hb₀⟩ := exists_orientableBalancedValuation_of_bridgeless hbr
  have hne : S₂.Nonempty := ⟨G.valuationFlowNumber b₀, b₀, hb₀, rfl⟩
  have hmem := finite_csInf_mem (finite_valuationFlowNumber_image G) hne
  rw [← circularFlowNumber_eq_sInf_valuationFlowNumber] at hmem
  exact hmem

/-- Every finite bridgeless multigraph attains a circular nowhere-zero
`G.circularFlowNumber`-flow. -/
theorem hasCircularFlow_circularFlowNumber {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e ∈ E(G), ¬ G.IsBridge e) :
    G.HasCircularFlow G.circularFlowNumber := by
  by_cases hE : E(G).Nonempty
  · let S := {r : ℝ | ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧
      max 2 (G.valuationFlowNumber b) = r}
    have hfin : S.Finite := by
      refine ((finite_valuationFlowNumber_image G).image (max 2)).subset ?_
      rintro r ⟨b, hb, rfl⟩
      exact ⟨G.valuationFlowNumber b, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨b₀, hb₀⟩ := exists_orientableBalancedValuation_of_bridgeless hbr
    have hne : S.Nonempty := ⟨max 2 (G.valuationFlowNumber b₀), b₀, hb₀, rfl⟩
    have hmin_mem : sInf S ∈ S := finite_csInf_mem hfin hne
    have hEq : G.circularFlowNumber = sInf S := by
      apply le_antisymm
      · refine le_csInf hne ?_
        rintro _ ⟨b, hb, rfl⟩
        refine csInf_le (bddBelow_hasCircularFlow G) ?_
        exact (exists_hasCircularFlow_iff_exists_orientableBalancedValuation (le_max_left 2 _)).mpr
          ⟨b, hb, fun S₀ hS₀ ↦ (phiCut_le_valuationFlowNumber b hS₀).trans (le_max_right 2 _)⟩
      · refine le_circularFlowNumber ?_ ?_
        · obtain ⟨b, hb, _⟩ := hmin_mem
          exact ⟨max 2 (G.valuationFlowNumber b),
            (exists_hasCircularFlow_iff_exists_orientableBalancedValuation (le_max_left 2 _)).mpr
              ⟨b, hb, fun S₀ hS₀ ↦ (phiCut_le_valuationFlowNumber b hS₀).trans (le_max_right 2 _)⟩⟩
        · intro r hr
          have hr2 : 2 ≤ r := hr.two_le_of_edgeSet_nonempty hE
          obtain ⟨b, hb, hphi⟩ := hasCircularFlow_to_orientableBalancedValuation hr
          have hval : G.valuationFlowNumber b ≤ r :=
            (valuationFlowNumber_le_iff b (le_trans one_le_two hr2)).mpr hphi
          exact csInf_le (hfin.bddBelow) ⟨b, hb, rfl⟩ |>.trans (max_le hr2 hval)
    rw [hEq]
    obtain ⟨b, hb, heq⟩ := hmin_mem
    rw [← heq]
    exact (exists_hasCircularFlow_iff_exists_orientableBalancedValuation (le_max_left 2 _)).mpr
      ⟨b, hb, fun S₀ hS₀ ↦ (phiCut_le_valuationFlowNumber b hS₀).trans (le_max_right 2 _)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    have h1 : G.HasCircularFlow 1 := by
      refine ⟨le_rfl, Orientation.ofEdgeEnds G, fun e ↦ absurd e.property (by simp [hE]),
        (Orientation.isFlow_def _ _).mpr fun v ↦ ?_, fun e ↦ absurd e.property (by simp [hE])⟩
      let := Fintype.ofFinite E(G)
      have : IsEmpty E(G) := Set.isEmpty_coe_sort.mpr hE
      classical rw [Orientation.boundary_eq_sum]; simp
    have hle : G.circularFlowNumber ≤ 1 := circularFlowNumber_le_of_hasCircularFlow h1
    have hge : 1 ≤ G.circularFlowNumber := one_le_circularFlowNumber ⟨1, h1⟩
    rw [le_antisymm hle hge]
    exact h1

/-- Every finite bridgeless multigraph with `G.circularFlowNumber ≤ 4` admits a nowhere-zero
`(Fin 2 → ZMod 2)`-flow. -/
theorem exists_isNowhereZeroFlow_fin2_zmod2_of_circularFlowNumber_le_four {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hbr : ∀ e ∈ E(G), ¬ G.IsBridge e)
    (hle : G.circularFlowNumber ≤ 4) :
    ∃ (o : G.Orientation) (f : E(G) → Fin 2 → ZMod 2), o.IsNowhereZeroFlow f := by
  have hflow4 : G.HasCircularFlow 4 := (hasCircularFlow_circularFlowNumber hbr).mono hle
  obtain ⟨o, F, hF, _⟩ := hflow4.exists_isIntKFlow_nat (k := 4) (by omega)
  exact ⟨o, (o.exists_isNowhereZeroFlow_iff_exists_isIntKFlow (k := 4) (by omega)
    (A := Fin 2 → ZMod 2) (by simp [ZMod.card])).mpr ⟨F, hF⟩⟩

end BalancedValuationTheorem

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: the 2-edge banana multigraph `B₂` has `circularFlowNumber = 2` and admits an
orientable balanced valuation `b(false) = b(true) = 0`. -/
theorem circularFlowNumber_banana_bool_fin_two :
    let B₂ := Graph.banana false true (Set.univ : Set (Fin 2))
    B₂.circularFlowNumber = 2 ∧ B₂.HasCircularFlow 2 ∧
      B₂.IsOrientableBalancedValuation (0 : Bool → ℤ) := by
  let B₂ := Graph.banana false true (Set.univ : Set (Fin 2))
  let o : B₂.Orientation :=
    { tail := fun e ↦ if e.val = 0 then ⟨false, by simp [B₂]⟩ else ⟨true, by simp [B₂]⟩
      head := fun e ↦ if e.val = 0 then ⟨true, by simp [B₂]⟩ else ⟨false, by simp [B₂]⟩
      isLink := fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [B₂] }
  let f : E(B₂) → ℝ := fun _ ↦ 1
  have hflow : o.IsFlow f := (o.isFlow_def f).mpr fun v ↦ by
    let := Fintype.ofFinite E(B₂); classical
    rw [o.boundary_eq_sum]
    have hcard (q : E(B₂) → V(B₂)) :
        (∑ e : E(B₂) with q e = v, f e) =
          ((Finset.univ.filter fun i : Fin 2 ↦ q ⟨i, Set.mem_univ _⟩ = v).card : ℝ) := by
      simp only [f, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
      refine Finset.card_bij (fun e _ ↦ e.val) (fun e he ↦ by simpa using he)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, Set.mem_univ _⟩, by simpa using hi, rfl⟩)
    rw [hcard, hcard]
    rcases v with ⟨b, _⟩
    cases b
    · have h0 : (Finset.univ.filter fun i : Fin 2 ↦
          o.head ⟨i, Set.mem_univ _⟩ = ⟨false, by simp [B₂]⟩).card = 1 := by decide
      have h1 : (Finset.univ.filter fun i : Fin 2 ↦
          o.tail ⟨i, Set.mem_univ _⟩ = ⟨false, by simp [B₂]⟩).card = 1 := by decide
      rw [h0, h1, sub_self]
    · have h0 : (Finset.univ.filter fun i : Fin 2 ↦
          o.head ⟨i, Set.mem_univ _⟩ = ⟨true, by simp [B₂]⟩).card = 1 := by decide
      have h1 : (Finset.univ.filter fun i : Fin 2 ↦
          o.tail ⟨i, Set.mem_univ _⟩ = ⟨true, by simp [B₂]⟩).card = 1 := by decide
      rw [h0, h1, sub_self]
  have hcirc2 : B₂.HasCircularFlow 2 := ⟨by norm_num, o, f, hflow, fun _ ↦ ⟨le_rfl, by norm_num⟩⟩
  have hle : B₂.circularFlowNumber ≤ 2 := circularFlowNumber_le_of_hasCircularFlow hcirc2
  have hge : 2 ≤ B₂.circularFlowNumber :=
    two_le_circularFlowNumber_of_edgeSet_nonempty ⟨0, by simp [B₂]⟩ ⟨2, hcirc2⟩
  refine ⟨le_antisymm hle hge, hcirc2, ⟨⟨by simp, fun _ ↦ by simp, fun v _ ↦ ?_⟩, fun S hne ↦ ?_⟩⟩
  · have hbdeg : (B₂.edgeCut {v}).ncard = 2 := by
      cases v
      · rw [edgeCut_banana_singleton Bool.false_ne_true]; simp
      · have hcomm : B₂.edgeCut {true} = B₂.edgeCut {false} := by
          ext e; simp [B₂, mem_edgeCut_iff]
        rw [hcomm, edgeCut_banana_singleton Bool.false_ne_true]; simp
    rw [hbdeg, Pi.zero_apply]; decide
  · rw [vertexSum_zero]
    exact_mod_cast (Set.ncard_pos ((Set.toFinite E(B₂)).subset B₂.edgeCut_subset_edgeSet)).mpr hne

/-- Negative witness: the 1-edge banana multigraph `B₁` has a bridge and admits neither a
circular nowhere-zero `r`-flow nor an orientable balanced valuation. -/
theorem not_hasCircularFlow_banana_bool_fin_one (r : ℝ) :
    let B₁ := Graph.banana false true (Set.univ : Set (Fin 1))
    ¬ B₁.HasCircularFlow r ∧ ¬ ∃ b : Bool → ℤ, B₁.IsOrientableBalancedValuation b := by
  let B₁ := Graph.banana false true (Set.univ : Set (Fin 1))
  have hb : B₁.IsBridge (0 : Fin 1) := by
    rw [IsBridge, isEdgeCut_iff]
    refine ⟨{false}, ?_⟩
    rw [edgeCut_banana_singleton Bool.false_ne_true]
    ext x; fin_cases x; simp
  exact ⟨hb.not_hasCircularFlow r, fun ⟨b, hbv⟩ ↦ hbv.not_isBridge hb⟩

/-- Sharpness witness on `K_4`: `K_4` admits a circular `4`-flow and no circular `3`-flow. -/
theorem hasCircularFlow_k4_four_and_not_three :
    let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    K₄.HasCircularFlow 4 ∧ ¬ K₄.HasCircularFlow 3 := by
  let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
  obtain ⟨_, _, o, F, hF4⟩ := flowCount_k4_klein_eq_zmod_four
  have hnot3 := flowCount_k4_zmod_three.2
  refine ⟨HasCircularFlow.of_isIntKFlow (k := 4) (by decide) hF4, fun h3 ↦ ?_⟩
  obtain ⟨o', F', hF3, _⟩ := h3.exists_isIntKFlow_nat (k := 3) (by decide)
  exact hnot3 ⟨o', F', hF3⟩

end Witnesses

end Graph
