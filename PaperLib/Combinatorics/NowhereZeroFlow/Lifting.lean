/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.NowhereZeroFlow.Reconfiguration
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.Network.Rounding

/-!
# Integer Flow Lifting and Reconfiguration Transfer

Rounding of $[0, 1]$-valued assignments with integral boundary, integer lifts of nowhere-zero
$\mathbb{Z}_k$-flows, Tutte's lifting theorem, connectedness of lift fibres in $\mathcal{F}(G, k)$,
lifting of cycle steps of value $1$ and $2$, and transfer of $\{ \pm 1, \pm 2 \}$-reconfiguration
of $\mathbb{Z}_k$-flows to integer $k$-flow-connectedness on finite multigraphs (`Graph α β`).

## Main declarations

* `Graph.Orientation.exists_zeroOne_rounding`: $\{0, 1\}$-rounding of $[0, 1]$-valued edge
  assignments preserving integral vertex boundaries and boundary values $\{0, 1\}$.
* `Graph.Orientation.IsIntLift`, `Graph.Orientation.isIntLift_def`,
  `Graph.Orientation.isIntLift_transportFlow_iff`, `Graph.Orientation.IsIntLift.isIntKFlow`,
  `Graph.Orientation.IsIntLift.mod_eq`, `Graph.Orientation.isNowhereZeroFlow_cast_zmod`:
  integer lifts of nowhere-zero `ZMod k`-flows and residue reduction of integer `k`-flows.
* `Graph.Orientation.exists_intLift`: Tutte's lifting theorem for nowhere-zero `ZMod k`-flows.
* `Graph.Orientation.intLift_reachable_of_same_mod`: connectedness of the fibre of integer lifts
  of a fixed `ZMod k`-flow inside `o.intFlowGraph k`.
* `Graph.Orientation.isIntLift_add_indicator_of_step_one`,
  `Graph.Orientation.exists_intLift_step_two`: lifting of single-cycle steps of values `1` and `2`.
* `Graph.Orientation.isKFlowConnected_of_isTJoined_pm_one_two`,
  `Graph.isKFlowConnected_of_isTJoined_pm_one_two`: transfer from
  `{1, -1, 2, -2}`-joinedness of `ZMod k`-flows to integer `k`-flow-connectedness.
* `Graph.exists_isIntLift_banana_bool_fin_two_three`,
  `Graph.exists_not_isIntLift_banana_bool_fin_two_three`: positive and negative non-vacuity
  witnesses for `Graph.Orientation.IsIntLift`.
-/

public section

open Finset Set TauCeti
open scoped Graph

universe u v

namespace Graph

section Lifting

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Orientation

/-! ### $\{0, 1\}$-Rounding Lemma -/

/-- **Rounding lemma**: any `[0, 1]`-valued edge assignment `x : E(G) → ℝ` with integral boundary
at every vertex admits a `{0, 1}`-valued rounding `z : E(G) → ℤ` having the same boundary at every
vertex and agreeing with `x` wherever `x e ∈ {0, 1}`. -/
theorem exists_zeroOne_rounding [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    (x : E(G) → ℝ) (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ v : V(G), ∃ b : ℤ, o.boundary x v = b) :
    ∃ z : E(G) → ℤ, (∀ e, z e = 0 ∨ z e = 1) ∧
      (∀ v : V(G), ((o.boundary z v : ℤ) : ℝ) = o.boundary x v) ∧
      (∀ e, (x e = 0 → z e = 0) ∧ (x e = 1 → z e = 1)) := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G); classical
  let _ : ∀ u v : V(G), Fintype (o.Hom u v) := fun u v ↦ Fintype.ofFinite (o.Hom u v)
  let b : V(G) → ℤ := fun v ↦ (hb v).choose
  have hb_eq (v : V(G)) : o.boundary x v = (b v : ℝ) := (hb v).choose_spec
  obtain ⟨g, hg_ex, hg_bd⟩ := exists_integerRounding_real (o.toAssignment x) b fun v ↦ by
    rw [← o.boundary_eq_excessAt x v, hb_eq v]
  let z : E(G) → ℤ := fun e ↦ g (o.arrow e)
  have hto : o.toAssignment z = g := by
    funext u v a
    rcases a with ⟨e, ht, hh⟩
    subst ht hh
    rw [o.toAssignment_apply]
    change g (o.arrow e) = g ⟨e, rfl, rfl⟩
    congr 1
    exact Hom.ext (by simp)
  have hz_bd (e : E(G)) : ⌊x e⌋ ≤ z e ∧ z e ≤ ⌈x e⌉ := by
    simpa [z, o.toAssignment_apply] using hg_bd (o.arrow e)
  refine ⟨z, fun e ↦ ?_, fun v ↦ ?_, fun e ↦ ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_⟩⟩
  · have h0 : (0 : ℤ) ≤ ⌊x e⌋ := Int.le_floor.mpr (by simpa using (hx e).1)
    have h1 : ⌈x e⌉ ≤ (1 : ℤ) := Int.ceil_le.mpr (by simpa using (hx e).2)
    have := hz_bd e
    omega
  · rw [o.boundary_eq_excessAt z v, hto, hg_ex v, hb_eq v]
  · have := hz_bd e
    rw [hx0, Int.floor_zero, Int.ceil_zero] at this
    omega
  · have := hz_bd e
    rw [hx1, Int.floor_one, Int.ceil_one] at this
    omega

/-! ### Integer Lifts of `ZMod k`-Flows -/

/-- An integer lift of `f : E(G) → ZMod k` under `o` is an integer `k`-flow `F` whose residues
modulo `k` agree with `f` on every edge. -/
@[expose] def IsIntLift [Finite E(G)] (o : G.Orientation) (k : ℕ) (f : E(G) → ZMod k)
    (F : E(G) → ℤ) : Prop :=
  o.IsIntKFlow k F ∧ ∀ e, (F e : ZMod k) = f e

theorem isIntLift_def [Finite E(G)] (o : G.Orientation) (k : ℕ) (f : E(G) → ZMod k)
    (F : E(G) → ℤ) :
    o.IsIntLift k f F ↔ o.IsIntKFlow k F ∧ ∀ e, (F e : ZMod k) = f e := Iff.rfl

theorem IsIntLift.isIntKFlow [Finite E(G)] {o : G.Orientation} {k : ℕ} {f : E(G) → ZMod k}
    {F : E(G) → ℤ} (h : o.IsIntLift k f F) : o.IsIntKFlow k F := h.1

theorem IsIntLift.mod_eq [Finite E(G)] {o : G.Orientation} {k : ℕ} {f : E(G) → ZMod k}
    {F : E(G) → ℤ} (h : o.IsIntLift k f F) (e : E(G)) : (F e : ZMod k) = f e := h.2 e

@[simp] theorem isIntLift_transportFlow_iff [Finite E(G)] (o₁ o₂ : G.Orientation) (k : ℕ)
    (f : E(G) → ZMod k) (F : E(G) → ℤ) :
    o₂.IsIntLift k (o₁.transportFlow o₂ f) (o₁.transportFlow o₂ F) ↔ o₁.IsIntLift k f F := by
  simp only [isIntLift_def, isIntKFlow_transportFlow_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun e ↦ ?_
  rw [transportFlow_def, transportFlow_def]
  rcases o₁.relSign_eq_one_or_neg_one o₂ e with h | h <;> simp [h]

/-- Reducing a nowhere-zero integer `k`-flow modulo `k` (`2 ≤ k`) produces a nowhere-zero
`ZMod k`-flow. -/
theorem isNowhereZeroFlow_cast_zmod [Finite E(G)] (o : G.Orientation) {k : ℕ}
    (hk : 2 ≤ k) {F : E(G) → ℤ} (hF : o.IsIntKFlow k F) :
    o.IsNowhereZeroFlow (fun e ↦ (F e : ZMod k)) := by
  obtain ⟨hFnz, hFbd⟩ := (o.isIntKFlow_def k F).mp hF
  obtain ⟨hFflow, hFne⟩ := (o.isNowhereZeroFlow_def F).mp hFnz
  refine (o.isNowhereZeroFlow_def _).mpr ⟨?_, fun e h0 ↦ ?_⟩
  · exact hFflow.map (Int.castAddHom (ZMod k))
  · obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (F e) k).mp h0
    have hlt := abs_lt.mp (hFbd e)
    have hne := hFne e
    have hqne : q ≠ 0 := fun hq0 ↦ hne (by simp [hq, hq0])
    have hkpos : (0 : ℤ) < (k : ℤ) := by omega
    rcases lt_or_gt_of_ne hqne with hqneg | hqpos
    · have : (k : ℤ) * q ≤ -(k : ℤ) := by nlinarith
      omega
    · have : (k : ℤ) ≤ (k : ℤ) * q := by nlinarith
      omega

/-! ### Auxiliary Lifting Lemmas -/

private theorem boundary_div_real [Finite E(G)] (o : G.Orientation) (k : ℕ) (r : E(G) → ℤ)
    (v : V(G)) :
    o.boundary (fun e ↦ (r e : ℝ) / (k : ℝ)) v = ((o.boundary r v : ℤ) : ℝ) / (k : ℝ) := by
  let φ : ℤ →+ ℝ := (AddMonoidHom.mulRight ((k : ℝ)⁻¹)).comp (Int.castAddHom ℝ)
  have hcomp : φ ∘ r = fun e ↦ (r e : ℝ) / (k : ℝ) := funext fun e ↦ by
    simp [φ, div_eq_mul_inv]
  rw [← hcomp, ← o.map_boundary φ r v]
  simp [φ, div_eq_mul_inv]

private theorem dvd_boundary_val_of_isFlow [Finite E(G)] (o : G.Orientation) {k : ℕ}
    (hk : 2 ≤ k) {f : E(G) → ZMod k} (hf : o.IsFlow f) (v : V(G)) :
    (k : ℤ) ∣ o.boundary (fun e ↦ ((f e).val : ℤ)) v := by
  have : NeZero k := ⟨by omega⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmap := o.map_boundary (Int.castAddHom (ZMod k)) (fun e ↦ ((f e).val : ℤ)) v
  have hcomp : Int.castAddHom (ZMod k) ∘ (fun e ↦ ((f e).val : ℤ)) = f := funext fun e ↦ by simp
  rw [hcomp, (o.isFlow_def f).mp hf v] at hmap
  simpa using hmap

private theorem val_pos_and_lt [Finite E(G)] {o : G.Orientation} {k : ℕ} (hk : 2 ≤ k)
    {f : E(G) → ZMod k} (hf : o.IsNowhereZeroFlow f) (e : E(G)) :
    1 ≤ ((f e).val : ℤ) ∧ ((f e).val : ℤ) < (k : ℤ) := by
  have : NeZero k := ⟨by omega⟩
  have hne : f e ≠ 0 := ((o.isNowhereZeroFlow_def f).mp hf).2 e
  have hval_ne : (f e).val ≠ 0 := fun h ↦ hne ((ZMod.val_eq_zero (f e)).mp h)
  have hlt : (f e).val < k := ZMod.val_lt (f e)
  omega

private theorem isIntLift_of_rounding [Finite E(G)] (o : G.Orientation) {k : ℕ} (hk : 2 ≤ k)
    {f : E(G) → ZMod k} (hf : o.IsNowhereZeroFlow f) {z : E(G) → ℤ}
    (hz01 : ∀ e, z e = 0 ∨ z e = 1)
    (hzbd : ∀ v : V(G),
      ((o.boundary z v : ℤ) : ℝ) =
        ((o.boundary (fun e ↦ ((f e).val : ℤ)) v : ℤ) : ℝ) / (k : ℝ)) :
    o.IsIntLift k f (fun e ↦ ((f e).val : ℤ) - (k : ℤ) * z e) := by
  have : NeZero k := ⟨by omega⟩
  let r : E(G) → ℤ := fun e ↦ ((f e).val : ℤ)
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hflow : o.IsFlow (fun e ↦ r e - (k : ℤ) * z e) := (o.isFlow_def _).mpr fun v ↦ by
    have heq : (fun e ↦ r e - (k : ℤ) * z e) = r - (k : ℤ) • z := funext fun e ↦ by simp
    rw [heq, o.boundary_sub, o.boundary_zsmul, zsmul_eq_mul, sub_eq_zero]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [hzbd v, mul_div_cancel₀ _ hkR]
  have hnz : ∀ e : E(G), r e - (k : ℤ) * z e ≠ 0 := fun e ↦ by
    have ⟨h1, h2⟩ := val_pos_and_lt hk hf e
    rcases hz01 e with h0 | h0 <;> simp only [r, h0] <;> omega
  have hlt : ∀ e : E(G), |r e - (k : ℤ) * z e| < (k : ℤ) := fun e ↦ by
    have ⟨h1, h2⟩ := val_pos_and_lt hk hf e
    rw [abs_lt]
    rcases hz01 e with h0 | h0 <;> simp only [r, h0] <;> omega
  refine (o.isIntLift_def k f _).mpr
    ⟨(o.isIntKFlow_def k _).mpr ⟨(o.isNowhereZeroFlow_def _).mpr ⟨hflow, hnz⟩, hlt⟩, fun e ↦ ?_⟩
  simp

private theorem intLift_eq_val_or_sub [Finite E(G)] {o : G.Orientation} {k : ℕ} (hk : 2 ≤ k)
    {f : E(G) → ZMod k} {F : E(G) → ℤ} (hF : o.IsIntLift k f F) (e : E(G)) :
    F e = ((f e).val : ℤ) ∨ F e = ((f e).val : ℤ) - (k : ℤ) := by
  have : NeZero k := ⟨by omega⟩
  have hlt_val : (f e).val < k := ZMod.val_lt (f e)
  have hmod : (F e : ZMod k) = (((f e).val : ℤ) : ZMod k) := by
    rw [hF.mod_eq e, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (F e) ((f e).val : ℤ) k).mp hmod
  have hbd := abs_lt.mp (((o.isIntKFlow_def k F).mp hF.isIntKFlow).2 e)
  have hkpos : (0 : ℤ) < (k : ℤ) := by omega
  have hq0 : -1 < q := by nlinarith
  have hq2 : q < 2 := by nlinarith
  have hqcases : q = 0 ∨ q = 1 := by omega
  rcases hqcases with rfl | rfl <;> omega

/-! ### Tutte's Lifting Theorem and Lift-Fibre Connectedness -/

/-- **Tutte's lifting theorem**: for `2 ≤ k`, every nowhere-zero `ZMod k`-flow on a finite
multigraph admits an integer lift to a nowhere-zero integer `k`-flow. -/
theorem exists_intLift [Finite V(G)] [Finite E(G)] (o : G.Orientation) {k : ℕ}
    (hk : 2 ≤ k) {f : E(G) → ZMod k} (hf : o.IsNowhereZeroFlow f) :
    ∃ F : E(G) → ℤ, o.IsIntLift k f F := by
  let r : E(G) → ℤ := fun e ↦ ((f e).val : ℤ)
  let x : E(G) → ℝ := fun e ↦ (r e : ℝ) / (k : ℝ)
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ by
    have ⟨h1, h2⟩ := val_pos_and_lt hk hf e
    refine ⟨div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ r e by dsimp [r]; omega)) hkR.le,
      (div_le_one hkR).mpr ?_⟩
    exact_mod_cast (show r e ≤ (k : ℤ) by dsimp [r]; omega)
  have hb : ∀ v : V(G), ∃ b : ℤ, o.boundary x v = b := fun v ↦ by
    obtain ⟨q, hq⟩ := o.dvd_boundary_val_of_isFlow hk ((o.isNowhereZeroFlow_def f).mp hf).1 v
    refine ⟨q, ?_⟩
    rw [o.boundary_div_real k r v, hq]
    push_cast
    exact mul_div_cancel_left₀ (q : ℝ) hkR.ne'
  obtain ⟨z, hz01, hzbd, -⟩ := o.exists_zeroOne_rounding x hx hb
  exact ⟨fun e ↦ r e - (k : ℤ) * z e, o.isIntLift_of_rounding hk hf hz01 fun v ↦ by
    rw [hzbd v, o.boundary_div_real k r v]⟩

private theorem exists_walk_in_lift_fibre [Finite E(G)] (o : G.Orientation) {k : ℕ} (hk : 2 ≤ k)
    {f : E(G) → ZMod k} :
    ∀ (Qs : List G.DirectedCycle) (F F' : E(G) → ℤ)
      (hF : o.IsIntLift k f F) (hF' : o.IsIntLift k f F'),
      Qs.Pairwise (fun Q₁ Q₂ ↦ Q₁.walk.edges.Disjoint Q₂.walk.edges) →
      (∀ e, F' e = F e + (k : ℤ) * (Qs.map (fun Q ↦ Q.indicator o e)).sum) →
      ∃ p : (o.intFlowGraph k).Walk ⟨F, hF.1⟩ ⟨F', hF'.1⟩,
        ∀ v ∈ p.support, o.IsIntLift k f v.val
  | [], F, F', hF, hF', _, hEq => by
    have hFF' : F = F' := funext fun e ↦ by simpa using (hEq e).symm
    subst hFF'
    exact ⟨.nil, fun v hv ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
      rw [hv]
      exact hF⟩
  | Q :: rest, F, F', hF, hF', hdisj, hEq => by
    rw [List.pairwise_cons] at hdisj
    let G₁ : E(G) → ℤ := fun e ↦ F e + (k : ℤ) * Q.indicator o e
    have hG₁_or (e : E(G)) : G₁ e = F e ∨ G₁ e = F' e := by
      by_cases heQ : e.val ∈ Q.walk.edges
      · right
        have hrest0 : (rest.map (fun Q' ↦ Q'.indicator o e)).sum = 0 :=
          List.sum_eq_zero fun x hx ↦ by
            obtain ⟨Q', hQ'mem, rfl⟩ := List.mem_map.mp hx
            exact Q'.indicator_eq_zero_of_notMem o (fun hm ↦ hdisj.1 Q' hQ'mem heQ hm)
        simpa [G₁, hrest0] using (hEq e).symm
      · left
        simp [G₁, Q.indicator_eq_zero_of_notMem o heQ]
    have hG₁_flow : o.IsFlow G₁ := by
      have hG₁_eq : G₁ = F + (k : ℤ) • Q.indicator o := funext fun e ↦ by simp [G₁]
      rw [hG₁_eq]
      exact ((o.isNowhereZeroFlow_def F).mp ((o.isIntKFlow_def k F).mp hF.isIntKFlow).1).1.add
        ((Q.isFlow_indicator o).zsmul (k : ℤ))
    have hG₁_nz : ∀ e : E(G), G₁ e ≠ 0 := fun e ↦ by
      rcases hG₁_or e with h | h <;> rw [h]
      · exact ((o.isNowhereZeroFlow_def F).mp ((o.isIntKFlow_def k F).mp hF.isIntKFlow).1).2 e
      · exact ((o.isNowhereZeroFlow_def F').mp ((o.isIntKFlow_def k F').mp hF'.isIntKFlow).1).2 e
    have hG₁_lt : ∀ e : E(G), |G₁ e| < (k : ℤ) := fun e ↦ by
      rcases hG₁_or e with h | h <;> rw [h]
      · exact ((o.isIntKFlow_def k F).mp hF.isIntKFlow).2 e
      · exact ((o.isIntKFlow_def k F').mp hF'.isIntKFlow).2 e
    have hG₁_mod : ∀ e : E(G), (G₁ e : ZMod k) = f e := fun e ↦ by
      rcases hG₁_or e with h | h <;> rw [h]
      · exact hF.mod_eq e
      · exact hF'.mod_eq e
    have hG₁ : o.IsIntLift k f G₁ :=
      (o.isIntLift_def k f G₁).mpr
        ⟨(o.isIntKFlow_def k G₁).mpr ⟨(o.isNowhereZeroFlow_def G₁).mpr ⟨hG₁_flow, hG₁_nz⟩, hG₁_lt⟩,
          hG₁_mod⟩
    have hadj : (o.intFlowGraph k).Adj ⟨F, hF.1⟩ ⟨G₁, hG₁.1⟩ := by
      rw [o.intFlowGraph_adj_iff]
      refine ⟨(k : ℤ), (o.isFlowStep_def (k : ℤ) F G₁).mpr
        ⟨((o.isIntKFlow_def k F).mp hF.isIntKFlow).1,
          ((o.isIntKFlow_def k G₁).mp hG₁.isIntKFlow).1, by omega, Q, fun e ↦ ?_⟩⟩
      simp [G₁, mul_comm]
    obtain ⟨p, hp⟩ := exists_walk_in_lift_fibre o hk rest G₁ F' hG₁ hF' hdisj.2 fun e ↦ by
      have h1 := hEq e
      rw [List.map_cons, List.sum_cons, mul_add, ← add_assoc] at h1
      exact h1
    refine ⟨.cons hadj p, fun v hv ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hvp
    · exact hF
    · exact hp v hvp

/-- **Lift-fibre connectedness**: any two integer lifts `F, F'` of the same `ZMod k`-flow `f`
(`2 ≤ k`) are joined by a walk in `o.intFlowGraph k` whose vertices are all integer lifts of `f`. -/
theorem intLift_reachable_of_same_mod [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    {k : ℕ} (hk : 2 ≤ k) {f : E(G) → ZMod k} {F F' : E(G) → ℤ}
    (hF : o.IsIntLift k f F) (hF' : o.IsIntLift k f F') :
    ∃ p : (o.intFlowGraph k).Walk ⟨F, hF.1⟩ ⟨F', hF'.1⟩,
      ∀ v ∈ p.support, o.IsIntLift k f v.val := by
  let h : E(G) → ℤ := fun e ↦ (F' e - F e) / (k : ℤ)
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have hdiv_neg : (-(k : ℤ)) / (k : ℤ) = -1 := by
    rw [show -(k : ℤ) = (k : ℤ) * (-1) by ring, Int.mul_ediv_cancel_left (-1) hk0]
  have hmul (e : E(G)) : F' e - F e = (k : ℤ) * h e := by
    rcases intLift_eq_val_or_sub hk hF e with h1 | h1 <;>
    rcases intLift_eq_val_or_sub hk hF' e with h2 | h2
    · simp [h, h1, h2]
    · simp only [h, h1, h2, sub_sub_cancel_left, hdiv_neg]; ring
    · simp only [h, h1, h2, sub_sub_cancel, Int.ediv_self hk0, mul_one]
    · simp [h, h1, h2]
  have hsign : ∀ e, h e = -1 ∨ h e = 0 ∨ h e = 1 := fun e ↦ by
    have hm := hmul e
    rcases intLift_eq_val_or_sub hk hF e with h1 | h1 <;>
    rcases intLift_eq_val_or_sub hk hF' e with h2 | h2 <;>
    · rw [h1, h2] at hm
      have hkpos : (0 : ℤ) < (k : ℤ) := by omega
      have hlo : -(k : ℤ) ≤ (k : ℤ) * h e := by omega
      have hhi : (k : ℤ) * h e ≤ (k : ℤ) := by omega
      have : -1 ≤ h e := by nlinarith
      have : h e ≤ 1 := by nlinarith
      omega
  have hflow : o.IsFlow h := (o.isFlow_def h).mpr fun v ↦ by
    have hdiff : o.IsFlow (F' - F) :=
      ((o.isNowhereZeroFlow_def F').mp ((o.isIntKFlow_def k F').mp hF'.isIntKFlow).1).1.sub
        ((o.isNowhereZeroFlow_def F).mp ((o.isIntKFlow_def k F).mp hF.isIntKFlow).1).1
    have hEq : F' - F = (k : ℤ) • h := funext fun e ↦ by simpa [Pi.sub_apply] using hmul e
    have hbd0 : (k : ℤ) * o.boundary h v = 0 := by
      have := (o.isFlow_def (F' - F)).mp hdiff v
      rwa [hEq, o.boundary_zsmul, zsmul_eq_mul] at this
    exact (mul_eq_zero.mp hbd0).resolve_left hk0
  obtain ⟨Qs, hdisj, hsum, -⟩ := o.exists_cycle_decomposition_of_isFlow_sign hflow hsign
  exact exists_walk_in_lift_fibre o hk Qs F F' hF hF' hdisj fun e ↦ by
    rw [← hsum e, ← hmul e]
    omega

/-! ### Lifting Single-Cycle Steps of Value `1` and `2` -/

/-- **Step with value `1`**: if `f` and `f + χ_Q` are nowhere-zero `ZMod k`-flows (`2 ≤ k`), then
for every integer lift `F` of `f`, `F + χ_Q` is an integer lift of `f + χ_Q`. -/
theorem isIntLift_add_indicator_of_step_one [Finite E(G)] (o : G.Orientation)
    {k : ℕ} (hk : 2 ≤ k) (Q : G.DirectedCycle) {f : E(G) → ZMod k}
    (hf : o.IsNowhereZeroFlow f)
    (hf' : o.IsNowhereZeroFlow (fun e ↦ f e + Q.indicator o e • (1 : ZMod k)))
    {F : E(G) → ℤ} (hF : o.IsIntLift k f F) :
    o.IsIntLift k (fun e ↦ f e + Q.indicator o e • (1 : ZMod k))
      (fun e ↦ F e + Q.indicator o e) := by
  have : NeZero k := ⟨by omega⟩
  have hflow : o.IsFlow (fun e ↦ F e + Q.indicator o e) :=
    ((o.isNowhereZeroFlow_def F).mp ((o.isIntKFlow_def k F).mp hF.isIntKFlow).1).1.add
      (Q.isFlow_indicator o)
  have hmod : ∀ e : E(G), ((F e + Q.indicator o e : ℤ) : ZMod k) =
      f e + Q.indicator o e • (1 : ZMod k) := fun e ↦ by
    simp [hF.mod_eq e]
  have hnz_lt (e : E(G)) :
      F e + Q.indicator o e ≠ 0 ∧ |F e + Q.indicator o e| < (k : ℤ) := by
    have ⟨h1, h2⟩ := val_pos_and_lt hk hf e
    have hFcases := intLift_eq_val_or_sub hk hF e
    have hf'ne : f e + Q.indicator o e • (1 : ZMod k) ≠ 0 :=
      ((o.isNowhereZeroFlow_def _).mp hf').2 e
    rcases Q.indicator_mem_sign o e with hs | hs | hs
    · have hne1 : ((f e).val : ℤ) ≠ 1 := fun hval1 ↦ hf'ne (by
        have hfe : f e = 1 := by
          rw [← ZMod.natCast_zmod_val (f e)]
          have : (f e).val = 1 := by omega
          simp [this]
        simp [hs, hfe])
      rw [hs, abs_lt]
      rcases hFcases with hFe | hFe <;> rw [hFe] <;> omega
    · rw [hs, add_zero]
      exact ⟨((o.isNowhereZeroFlow_def F).mp ((o.isIntKFlow_def k F).mp hF.isIntKFlow).1).2 e,
        ((o.isIntKFlow_def k F).mp hF.isIntKFlow).2 e⟩
    · have hnek : ((f e).val : ℤ) ≠ (k : ℤ) - 1 := fun hvalk ↦ hf'ne (by
        have hsum : ((((f e).val : ℤ) + 1 : ℤ) : ZMod k) = 0 := by
          rw [show ((f e).val : ℤ) + 1 = (k : ℤ) by omega]
          simp
        simpa [hs] using hsum)
      rw [hs, abs_lt]
      rcases hFcases with hFe | hFe <;> rw [hFe] <;> omega
  exact (o.isIntLift_def k _ _).mpr
    ⟨(o.isIntKFlow_def k _).mpr
      ⟨(o.isNowhereZeroFlow_def _).mpr ⟨hflow, fun e ↦ (hnz_lt e).1⟩, fun e ↦ (hnz_lt e).2⟩, hmod⟩

/-- **Step with value `2`**: if `f` and `f + 2 χ_Q` are nowhere-zero `ZMod k`-flows (`3 ≤ k`),
then there exists an integer lift `F` of `f` such that `F + 2 χ_Q` is an integer lift of
`f + 2 χ_Q`. -/
theorem exists_intLift_step_two [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    {k : ℕ} (hk : 3 ≤ k) (Q : G.DirectedCycle) {f : E(G) → ZMod k}
    (hf : o.IsNowhereZeroFlow f)
    (hf' : o.IsNowhereZeroFlow (fun e ↦ f e + Q.indicator o e • (2 : ZMod k))) :
    ∃ F : E(G) → ℤ, o.IsIntLift k f F ∧
      o.IsIntLift k (fun e ↦ f e + Q.indicator o e • (2 : ZMod k))
        (fun e ↦ F e + 2 * Q.indicator o e) := by
  have hk2 : 2 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  let r : E(G) → ℤ := fun e ↦ ((f e).val : ℤ)
  let x : E(G) → ℝ := fun e ↦ ((r e + Q.indicator o e : ℤ) : ℝ) / (k : ℝ)
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ by
    have ⟨h1, h2⟩ := val_pos_and_lt hk2 hf e
    rcases Q.indicator_mem_sign o e with hs | hs | hs <;>
      exact ⟨div_nonneg (by exact_mod_cast (by dsimp [r]; omega :
          (0 : ℤ) ≤ r e + Q.indicator o e)) hkR.le,
        (div_le_one hkR).mpr (by exact_mod_cast (by dsimp [r]; omega :
          r e + Q.indicator o e ≤ (k : ℤ)))⟩
  have hbd_x (v : V(G)) : o.boundary x v = ((o.boundary r v : ℤ) : ℝ) / (k : ℝ) := by
    rw [o.boundary_div_real k (fun e ↦ r e + Q.indicator o e) v]
    have hsum : (fun e ↦ r e + Q.indicator o e) = r + Q.indicator o := rfl
    rw [hsum, o.boundary_add, (o.isFlow_def _).mp (Q.isFlow_indicator o) v, add_zero]
  have hb : ∀ v : V(G), ∃ b : ℤ, o.boundary x v = b := fun v ↦ by
    obtain ⟨q, hq⟩ := o.dvd_boundary_val_of_isFlow hk2 ((o.isNowhereZeroFlow_def f).mp hf).1 v
    refine ⟨q, ?_⟩
    rw [hbd_x v, hq]
    push_cast
    exact mul_div_cancel_left₀ (q : ℝ) hkR.ne'
  obtain ⟨z, hz01, hzbd, hz_end⟩ := o.exists_zeroOne_rounding x hx hb
  let F : E(G) → ℤ := fun e ↦ r e - (k : ℤ) * z e
  have hF : o.IsIntLift k f F :=
    o.isIntLift_of_rounding hk2 hf hz01 fun v ↦ by rw [hzbd v, hbd_x v]
  have hF'_flow : o.IsFlow (fun e ↦ F e + 2 * Q.indicator o e) := by
    have hEq : (fun e ↦ F e + 2 * Q.indicator o e) = F + (2 : ℤ) • Q.indicator o :=
      funext fun e ↦ by simp
    rw [hEq]
    exact ((o.isNowhereZeroFlow_def F).mp ((o.isIntKFlow_def k F).mp hF.isIntKFlow).1).1.add
      ((Q.isFlow_indicator o).zsmul 2)
  have hF'_mod : ∀ e : E(G), ((F e + 2 * Q.indicator o e : ℤ) : ZMod k) =
      f e + Q.indicator o e • (2 : ZMod k) := fun e ↦ by
    simp [hF.mod_eq e, mul_comm]
  have hF'_nz_lt (e : E(G)) :
      F e + 2 * Q.indicator o e ≠ 0 ∧ |F e + 2 * Q.indicator o e| < (k : ℤ) := by
    have ⟨h1, h2⟩ := val_pos_and_lt hk2 hf e
    have hf'ne : f e + Q.indicator o e • (2 : ZMod k) ≠ 0 :=
      ((o.isNowhereZeroFlow_def _).mp hf').2 e
    rcases Q.indicator_mem_sign o e with hs | hs | hs
    · have hne2 : r e ≠ 2 := fun hr2 ↦ hf'ne (by
        have hfe : f e = 2 := by
          rw [← ZMod.natCast_zmod_val (f e)]
          have : (f e).val = 2 := by dsimp [r] at hr2; omega
          simp [this]
        simp [hs, hfe])
      by_cases hr1 : r e = 1
      · have hx0 : x e = 0 := by simp [x, hr1, hs]
        have hz_eq : z e = 0 := (hz_end e).1 hx0
        rw [abs_lt]
        simp only [F, hr1, hz_eq, hs]
        omega
      · rw [abs_lt]
        rcases hz01 e with hz | hz <;> simp only [F, hz, hs] <;> dsimp [r] at hr1 hne2 ⊢ <;> omega
    · simp only [hs, mul_zero, add_zero]
      exact ⟨((o.isNowhereZeroFlow_def F).mp ((o.isIntKFlow_def k F).mp hF.isIntKFlow).1).2 e,
        ((o.isIntKFlow_def k F).mp hF.isIntKFlow).2 e⟩
    · have hnek2 : r e ≠ (k : ℤ) - 2 := fun hrk2 ↦ hf'ne (by
        have hsum : ((r e + 2 : ℤ) : ZMod k) = 0 := by
          rw [show r e + 2 = (k : ℤ) by omega]
          simp
        simpa [r, hs] using hsum)
      by_cases hrk1 : r e = (k : ℤ) - 1
      · have hx1 : x e = 1 := by
          simp only [x, hrk1, hs]
          rw [show ((k : ℤ) - 1 + 1 : ℤ) = (k : ℤ) by omega]
          exact div_self hkR.ne'
        have hz_eq : z e = 1 := (hz_end e).2 hx1
        rw [abs_lt]
        simp only [F, hrk1, hz_eq, hs]
        omega
      · rw [abs_lt]
        rcases hz01 e with hz | hz <;> simp only [F, hz, hs] <;> dsimp [r] at hrk1 hnek2 ⊢ <;> omega
  refine ⟨F, hF, (o.isIntLift_def k _ _).mpr
    ⟨(o.isIntKFlow_def k _).mpr
      ⟨(o.isNowhereZeroFlow_def _).mpr ⟨hF'_flow, fun e ↦ (hF'_nz_lt e).1⟩,
        fun e ↦ (hF'_nz_lt e).2⟩, hF'_mod⟩⟩

/-! ### Transfer from `ZMod k`-Flows to Integer `k`-Flows -/

/-- **Transfer proposition (orientation-indexed)**: for `3 ≤ k`, if every two nowhere-zero
`ZMod k`-flows of `G` under `o` are `{1, -1, 2, -2}`-joined, then `o.intFlowGraph k` is
preconnected (`o.IsKFlowConnected k`). -/
theorem isKFlowConnected_of_isTJoined_pm_one_two [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) {k : ℕ} (hk : 3 ≤ k)
    (hconn : ∀ f₁ f₂ : E(G) → ZMod k, o.IsNowhereZeroFlow f₁ → o.IsNowhereZeroFlow f₂ →
      o.IsTJoined ({(1 : ZMod k), -1, 2, -2} : Set (ZMod k)) f₁ f₂) :
    o.IsKFlowConnected k := by
  have hk2 : 2 ≤ k := by omega
  have hlift : ∀ {g₁ g₂ : E(G) → ZMod k},
      o.IsTJoined ({(1 : ZMod k), -1, 2, -2} : Set (ZMod k)) g₁ g₂ →
      ∀ {F₁ F₂ : E(G) → ℤ} (hF₁ : o.IsIntLift k g₁ F₁) (hF₂ : o.IsIntLift k g₂ F₂),
        (o.intFlowGraph k).Reachable ⟨F₁, hF₁.1⟩ ⟨F₂, hF₂.1⟩ := by
    intro g₁ g₂ hjoin
    rw [o.isTJoined_def] at hjoin
    induction hjoin with
    | refl =>
      intro F₁ F₂ hF₁ hF₂
      obtain ⟨p, -⟩ := o.intLift_reachable_of_same_mod hk2 hF₁ hF₂
      exact ⟨p⟩
    | @tail gmid g₂ _ hstep ih =>
      intro F₁ F₂ hF₁ hF₂
      obtain ⟨t, ht_mem, hfs⟩ := (o.isTStep_def _ _ _).mp hstep
      have hpos_step : o.IsFlowStep (1 : ZMod k) gmid g₂ ∨ o.IsFlowStep (2 : ZMod k) gmid g₂ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht_mem
        rcases ht_mem with rfl | rfl | rfl | rfl
        · exact .inl hfs
        · exact .inl (by simpa using hfs.neg_val)
        · exact .inr hfs
        · exact .inr (by simpa using hfs.neg_val)
      rcases hpos_step with h1 | h2
      · obtain ⟨hgmid, hg₂, -, Q, hQ⟩ := (o.isFlowStep_def _ _ _).mp h1
        have hg₂_eq : g₂ = fun e ↦ gmid e + Q.indicator o e • (1 : ZMod k) := funext hQ
        obtain ⟨Fmid, hFmid⟩ := o.exists_intLift hk2 hgmid
        have hFmid' : o.IsIntLift k g₂ (fun e ↦ Fmid e + Q.indicator o e) :=
          hg₂_eq ▸ o.isIntLift_add_indicator_of_step_one hk2 Q hgmid (hg₂_eq ▸ hg₂) hFmid
        have hadj : (o.intFlowGraph k).Adj ⟨Fmid, hFmid.1⟩
            ⟨fun e ↦ Fmid e + Q.indicator o e, hFmid'.1⟩ := by
          rw [o.intFlowGraph_adj_iff]
          exact ⟨1, (o.isFlowStep_def 1 Fmid _).mpr
            ⟨((o.isIntKFlow_def k Fmid).mp hFmid.isIntKFlow).1,
              ((o.isIntKFlow_def k _).mp hFmid'.isIntKFlow).1, one_ne_zero, Q,
              fun e ↦ by simp⟩⟩
        obtain ⟨p_end, -⟩ := o.intLift_reachable_of_same_mod hk2 hFmid' hF₂
        exact ((ih hF₁ hFmid).trans hadj.reachable).trans ⟨p_end⟩
      · obtain ⟨hgmid, hg₂, -, Q, hQ⟩ := (o.isFlowStep_def _ _ _).mp h2
        have hg₂_eq : g₂ = fun e ↦ gmid e + Q.indicator o e • (2 : ZMod k) := funext hQ
        obtain ⟨Fmid, hFmid, hFmid'⟩ := o.exists_intLift_step_two hk Q hgmid (hg₂_eq ▸ hg₂)
        have hFmid'_g₂ : o.IsIntLift k g₂ (fun e ↦ Fmid e + 2 * Q.indicator o e) :=
          hg₂_eq.symm ▸ hFmid'
        have hadj : (o.intFlowGraph k).Adj ⟨Fmid, hFmid.1⟩
            ⟨fun e ↦ Fmid e + 2 * Q.indicator o e, hFmid'_g₂.1⟩ := by
          rw [o.intFlowGraph_adj_iff]
          exact ⟨2, (o.isFlowStep_def 2 Fmid _).mpr
            ⟨((o.isIntKFlow_def k Fmid).mp hFmid.isIntKFlow).1,
              ((o.isIntKFlow_def k _).mp hFmid'_g₂.isIntKFlow).1, by omega, Q,
              fun e ↦ by simp [mul_comm]⟩⟩
        obtain ⟨p_end, -⟩ := o.intLift_reachable_of_same_mod hk2 hFmid'_g₂ hF₂
        exact ((ih hF₁ hFmid).trans hadj.reachable).trans ⟨p_end⟩
  rw [o.isKFlowConnected_def]
  intro u v
  let f₁ : E(G) → ZMod k := fun e ↦ (u.val e : ZMod k)
  let f₂ : E(G) → ZMod k := fun e ↦ (v.val e : ZMod k)
  have hf₁ : o.IsNowhereZeroFlow f₁ := o.isNowhereZeroFlow_cast_zmod hk2 u.property
  have hf₂ : o.IsNowhereZeroFlow f₂ := o.isNowhereZeroFlow_cast_zmod hk2 v.property
  exact hlift (hconn f₁ f₂ hf₁ hf₂) ⟨u.property, fun _ ↦ rfl⟩ ⟨v.property, fun _ ↦ rfl⟩

end Orientation

/-- **Transfer proposition**: for `3 ≤ k`, if under every orientation of `G` any two nowhere-zero
`ZMod k`-flows are `{1, -1, 2, -2}`-joined, then `G` is `k`-flow-connected. -/
theorem isKFlowConnected_of_isTJoined_pm_one_two [Finite V(G)] [Finite E(G)]
    {k : ℕ} (hk : 3 ≤ k)
    (hconn : ∀ (o : G.Orientation) (f₁ f₂ : E(G) → ZMod k),
      o.IsNowhereZeroFlow f₁ → o.IsNowhereZeroFlow f₂ →
      o.IsTJoined ({(1 : ZMod k), -1, 2, -2} : Set (ZMod k)) f₁ f₂) :
    G.IsKFlowConnected k :=
  (G.isKFlowConnected_def k).mpr
    ((Orientation.ofEdgeEnds G).isKFlowConnected_of_isTJoined_pm_one_two hk
      (hconn (Orientation.ofEdgeEnds G)))

end Lifting

/-! ### Non-Vacuity Positive and Negative Witnesses -/

section Witnesses

private def bananaTwoOrient :
    (Graph.banana false true (Set.univ : Set (Fin 2))).Orientation :=
  ⟨fun _ ↦ ⟨false, by simp⟩, fun _ ↦ ⟨true, by simp⟩, fun _ ↦ by simp⟩

private theorem bananaTwo_isFlow_iff {A : Type*} [AddCommGroup A]
    (f : E(Graph.banana false true (Set.univ : Set (Fin 2))) → A) :
    bananaTwoOrient.IsFlow f ↔
      f ⟨0, Set.mem_univ _⟩ + f ⟨1, Set.mem_univ _⟩ = 0 := by
  let _ : Fintype E(Graph.banana false true (Set.univ : Set (Fin 2))) := Fintype.ofFinite _
  have hsum : (∑ e : E(Graph.banana false true (Set.univ : Set (Fin 2))), f e) =
      f ⟨0, Set.mem_univ _⟩ + f ⟨1, Set.mem_univ _⟩ := by
    have hbij : (∑ e : E(Graph.banana false true (Set.univ : Set (Fin 2))), f e) =
        ∑ i : Fin 2, f ⟨i, Set.mem_univ _⟩ :=
      Finset.sum_bij (fun e _ ↦ e.val) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun i _ ↦ ⟨⟨i, Set.mem_univ _⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [hbij, Fin.sum_univ_two]
  have hbd (v : V(Graph.banana false true (Set.univ : Set (Fin 2)))) :
      bananaTwoOrient.boundary f v =
        if v.val = true then f ⟨0, Set.mem_univ _⟩ + f ⟨1, Set.mem_univ _⟩
        else -(f ⟨0, Set.mem_univ _⟩ + f ⟨1, Set.mem_univ _⟩) := by
    rw [bananaTwoOrient.boundary_eq_sum]
    rcases (show v.val = false ∨ v.val = true by cases v.val <;> simp) with hv | hv <;>
      · have hv' : v = ⟨_, by simp⟩ := Subtype.ext hv; subst hv'
        simp [bananaTwoOrient, hsum]
  rw [Orientation.isFlow_def]
  exact ⟨fun hf ↦ by simpa using (hbd ⟨true, by simp⟩).symm.trans (hf _),
    fun h0 v ↦ by rw [hbd v, h0]; simp⟩

/-- Positive witness: on the 2-edge banana multigraph on `Bool`, there exist an orientation, a
nowhere-zero `ZMod 3`-flow, and an integer `3`-flow lifting it. -/
theorem exists_isIntLift_banana_bool_fin_two_three :
    let G := Graph.banana false true (Set.univ : Set (Fin 2))
    ∃ (o : G.Orientation) (f : E(G) → ZMod 3) (F : E(G) → ℤ),
      o.IsNowhereZeroFlow f ∧ o.IsIntLift 3 f F := by
  dsimp only
  set G := Graph.banana false true (Set.univ : Set (Fin 2))
  let f : E(G) → ZMod 3 := fun e ↦ if e.val = 0 then 1 else 2
  let F : E(G) → ℤ := fun e ↦ if e.val = 0 then 1 else -1
  have hf : bananaTwoOrient.IsNowhereZeroFlow f :=
    (bananaTwoOrient.isNowhereZeroFlow_def f).mpr
      ⟨(bananaTwo_isFlow_iff f).mpr (by decide),
        fun ⟨i, _⟩ ↦ by change (if i = 0 then (1 : ZMod 3) else 2) ≠ 0; fin_cases i <;> decide⟩
  have hF : bananaTwoOrient.IsIntKFlow 3 F :=
    (bananaTwoOrient.isIntKFlow_def 3 F).mpr
      ⟨(bananaTwoOrient.isNowhereZeroFlow_def F).mpr
        ⟨(bananaTwo_isFlow_iff F).mpr (by decide),
          fun ⟨i, _⟩ ↦ by change (if i = 0 then (1 : ℤ) else -1) ≠ 0; fin_cases i <;> decide⟩,
        fun ⟨i, _⟩ ↦ by
          change |(if i = 0 then (1 : ℤ) else -1)| < (3 : ℕ)
          fin_cases i <;> decide⟩
  refine ⟨bananaTwoOrient, f, F, hf,
    (bananaTwoOrient.isIntLift_def 3 f F).mpr ⟨hF, fun ⟨i, _⟩ ↦ ?_⟩⟩
  change ((if i = 0 then (1 : ℤ) else -1 : ℤ) : ZMod 3) = if i = 0 then 1 else 2
  fin_cases i <;> decide

/-- Negative witness: on the 2-edge banana multigraph on `Bool`, there exist an orientation, a
nowhere-zero `ZMod 3`-flow `f`, and a nowhere-zero integer `3`-flow `F` that is not an integer
lift of `f`. -/
theorem exists_not_isIntLift_banana_bool_fin_two_three :
    let G := Graph.banana false true (Set.univ : Set (Fin 2))
    ∃ (o : G.Orientation) (f : E(G) → ZMod 3) (F : E(G) → ℤ),
      o.IsNowhereZeroFlow f ∧ o.IsIntKFlow 3 F ∧ ¬ o.IsIntLift 3 f F := by
  dsimp only
  set G := Graph.banana false true (Set.univ : Set (Fin 2))
  let f : E(G) → ZMod 3 := fun e ↦ if e.val = 0 then 1 else 2
  let F : E(G) → ℤ := fun e ↦ if e.val = 0 then 2 else -2
  have hf : bananaTwoOrient.IsNowhereZeroFlow f :=
    (bananaTwoOrient.isNowhereZeroFlow_def f).mpr
      ⟨(bananaTwo_isFlow_iff f).mpr (by decide),
        fun ⟨i, _⟩ ↦ by change (if i = 0 then (1 : ZMod 3) else 2) ≠ 0; fin_cases i <;> decide⟩
  have hF : bananaTwoOrient.IsIntKFlow 3 F :=
    (bananaTwoOrient.isIntKFlow_def 3 F).mpr
      ⟨(bananaTwoOrient.isNowhereZeroFlow_def F).mpr
        ⟨(bananaTwo_isFlow_iff F).mpr (by decide),
          fun ⟨i, _⟩ ↦ by change (if i = 0 then (2 : ℤ) else -2) ≠ 0; fin_cases i <;> decide⟩,
        fun ⟨i, _⟩ ↦ by
          change |(if i = 0 then (2 : ℤ) else -2)| < (3 : ℕ)
          fin_cases i <;> decide⟩
  refine ⟨bananaTwoOrient, f, F, hf, hF, fun hlift ↦ ?_⟩
  have h0 := hlift.mod_eq ⟨0, Set.mem_univ _⟩
  exact absurd h0 (by change ((2 : ℤ) : ZMod 3) ≠ 1; decide)

end Witnesses

end Graph
