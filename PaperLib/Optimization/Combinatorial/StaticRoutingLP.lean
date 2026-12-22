module

public import PaperLib.Optimization.Combinatorial.ObliviousTreeRouting
public import PaperLib.Optimization.Combinatorial.RobustNetworkEncoding
public import PaperLib.Optimization.LinearProgramming.EllipsoidLP

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dualized Connected-Static Routing Linear Program for Robust Network Design

This module constructs the polynomial-size Ben-Ameur–Kerivin dualized static-routing linear
program (`staticRoutingLP`) for encoded linear-cost robust network design instances over active
vertices and active auxiliary variables, together with the deterministic rational algorithm
`linearCostLogApprox` (calling `PaperLib.Optimization.EllipsoidLP.lpMinimize`), exact
undirected reachability correctness, exact LP characterization over ordered rings, and soundness.

## Main definitions

* `PaperLib.RobustNetwork.activeVerts`, `PaperLib.RobustNetwork.reachStep`,
  `PaperLib.RobustNetwork.reachBools`, `PaperLib.RobustNetwork.isCommConnected`: polynomial-size
  active vertex list and fixed-width undirected connectivity test.
* `PaperLib.RobustNetwork.maxRowLen`, `PaperLib.RobustNetwork.activeAux`: active auxiliary
  variable count bounded in unary by the polytope constraint list.
* `PaperLib.RobustNetwork.ratDenomProd`, `PaperLib.RobustNetwork.clearRatList`: integer
  denominator clearing for rational cost lists.
* `PaperLib.RobustNetwork.staticRoutingLP`, `PaperLib.RobustNetwork.linearCostLogApprox`:
  dualized connected-static routing LP and deterministic LP-based capacity reservation algorithm.
* `PaperLib.RobustNetwork.staticU`, `PaperLib.RobustNetwork.staticF`,
  `PaperLib.RobustNetwork.staticG`, `PaperLib.RobustNetwork.staticPi`,
  `PaperLib.RobustNetwork.staticPackVec`: 4-block variable projections and packing.

## Main results

* `PaperLib.RobustNetwork.isCommConnected_iff_exists_path`: exactness of `isCommConnected`.
* `PaperLib.RobustNetwork.demand_eq_zero_of_not_connected`: disconnected commodities carry zero
  demand on every well-formed instance.
* `PaperLib.RobustNetwork.staticRoutingLP_sat_iff`: exact characterization of feasible solutions
  of `staticRoutingLP` over any ordered commutative ring.
* `PaperLib.RobustNetwork.staticRoutingLP_sound`: every feasible solution of `staticRoutingLP`
  induces a dynamically feasible capacity reservation vector in `inst.capSet`.

## References

* W. Ben-Ameur and H. Kerivin, *Routing of uncertain traffic demands*, Optimization and
  Engineering 6(3) (2005), 283–313. DOI: 10.1007/s11081-005-1741-7.
* C. Chekuri, *Routing and network design with robustness to changing or uncertain traffic
  demands*, ACM SIGACT News 38(3) (2007), 106–129. DOI: 10.1145/1324215.1324242.
-/

public section

namespace PaperLib

namespace RobustNetwork

open Finset Matrix
open PaperLib.Computability.PCSP (LPFeasibility)
open PaperLib.Optimization.EllipsoidLP

/-! ### 1. Computable dualized static-routing LP and approximation algorithm -/

/-- List of all endpoints of edges in `N` (length `2 * N.edges.length`, polynomial in encoding
size regardless of `N.numVertices`). -/
@[expose] def activeVerts (N : EncodedNetwork) : List ℕ :=
  N.edges.flatMap fun e => [e.1, e.2]

/-- One fixed-width undirected reachability relaxation step over `V = activeVerts N`. -/
@[expose] def reachStep (edges : List (ℕ × ℕ)) (V : List ℕ) (reached : List Bool) : List Bool :=
  V.map fun v =>
    (List.range V.length).any fun i =>
      reached.getD i false &&
        (decide (V.getD i 0 = v) ||
          edges.any fun e =>
            (decide (e.1 = V.getD i 0) && decide (e.2 = v)) ||
            (decide (e.2 = V.getD i 0) && decide (e.1 = v)))

/-- Reachability bitmask over `activeVerts N` from source vertex `s` after `|E| + 1` rounds. -/
@[expose] def reachBools (N : EncodedNetwork) (s : ℕ) : List Bool :=
  let V := activeVerts N
  let init := V.map fun v => decide (v = s)
  (List.range (N.edges.length + 1)).foldl (fun acc _ => reachStep N.edges V acc) init

@[simp]
theorem activeVerts_length (N : EncodedNetwork) :
    (activeVerts N).length = 2 * N.edges.length := by
  unfold activeVerts
  induction N.edges with
  | nil => simp
  | cons e es ih => simp [List.flatMap_cons, ih]; omega

@[simp]
theorem reachStep_length (edges : List (ℕ × ℕ)) (V : List ℕ) (reached : List Bool) :
    (reachStep edges V reached).length = V.length := by
  simp [reachStep]

/-- Exact polynomial-time undirected connectivity test between `s` and `t` in `N`. -/
@[expose] def isCommConnected (N : EncodedNetwork) (s t : ℕ) : Bool :=
  let V := activeVerts N
  let R := reachBools N s
  decide (s = t) ||
    (List.range V.length).any fun i => R.getD i false && decide (V.getD i 0 = t)

/-- Maximum coefficient-row length appearing in a constraint list `C`. -/
@[expose] def maxRowLen (C : List LinearInequality) : ℕ :=
  C.foldl (fun acc c => max acc c.coeffs.length) 0

/-- Number of active auxiliary variables `min P.numAux (maxRowLen P.constraints - numComm)`,
computed as a unary-bounded filter length so binary `P.numAux` never causes blowup. -/
@[expose] def activeAux (P : EncodedPolytope) (numComm : ℕ) : ℕ :=
  ((List.range (maxRowLen P.constraints - numComm)).filter fun i => decide (i < P.numAux)).length

/-- Product of denominators of a rational list (always positive). -/
@[expose] def ratDenomProd (qs : List ℚ) : ℕ :=
  qs.foldl (fun acc q => acc * q.den) 1

/-- Integer vector obtained by multiplying every entry of `qs` by `ratDenomProd qs`. -/
@[expose] def clearRatList (qs : List ℚ) : List ℤ :=
  let D := ratDenomProd qs
  qs.map fun q => q.num * ((D / q.den : ℕ) : ℤ)

@[simp]
theorem clearRatList_length (qs : List ℚ) : (clearRatList qs).length = qs.length := by
  simp [clearRatList]

/-- Edge-vertex incidence entry `1_{e.1 = v} - 1_{e.2 = v}` for edge index `e` and vertex `v`. -/
@[expose] def edgeIncInt (edges : List (ℕ × ℕ)) (e v : ℕ) : ℤ :=
  let ep := edges.getD e (0, 0)
  (if ep.1 = v then (1 : ℤ) else 0) - (if ep.2 = v then (1 : ℤ) else 0)

/-- Flat `rows × cols` matrix row with `val` at entry `(r0, c0)` and `0` elsewhere. -/
@[expose] def gridUnitRow (rows cols r0 c0 : ℕ) (val : ℤ) : List ℤ :=
  (List.range rows).flatMap fun r =>
    (List.range cols).map fun c => if r = r0 ∧ c = c0 then val else 0

/-- Dualized connected-static routing LP `(nVars, constraints, obj)` for `inst`.
Variables are laid out in four contiguous blocks:
* `u` (`m` variables): edge capacities `u_e`,
* `f` (`k * m` variables): forward unit flow `f_{h, e}`,
* `g` (`k * m` variables): backward unit flow `g_{h, e}`,
* `π` (`m * R` variables): dual polytope multipliers `π_{e, r}`. -/
@[expose] def staticRoutingLP (inst : EncodedLinearCostInstance) :
    ℕ × List PaperLib.Computability.PCSP.LinearInequality × List ℤ :=
  let m := inst.network.edges.length
  let k := inst.network.commodities.length
  let R := inst.polytope.constraints.length
  let nVars := m + 2 * k * m + m * R
  let V := activeVerts inst.network
  let A := activeAux inst.polytope k
  let zU := List.replicate m (0 : ℤ)
  let zFG := List.replicate (k * m) (0 : ℤ)
  let zPi := List.replicate (m * R) (0 : ℤ)
  let nonnegRows : List PaperLib.Computability.PCSP.LinearInequality :=
    (List.range nVars).map fun idx => ⟨unitRow nVars idx (-1), 0⟩
  let flowRows : List PaperLib.Computability.PCSP.LinearInequality :=
    (List.range k).flatMap fun h =>
      let st := inst.network.commodities.getD h (0, 0)
      let conn := isCommConnected inst.network st.1 st.2
      V.flatMap fun v =>
        let rhs : ℤ :=
          if conn then (if st.1 = v then (1 : ℤ) else 0) - (if st.2 = v then (1 : ℤ) else 0)
          else 0
        let posF := (List.range k).flatMap fun h' =>
          (List.range m).map fun e => if h' = h then edgeIncInt inst.network.edges e v else 0
        let posG := (List.range k).flatMap fun h' =>
          (List.range m).map fun e => if h' = h then -(edgeIncInt inst.network.edges e v) else 0
        let negF := (List.range k).flatMap fun h' =>
          (List.range m).map fun e => if h' = h then -(edgeIncInt inst.network.edges e v) else 0
        let negG := (List.range k).flatMap fun h' =>
          (List.range m).map fun e => if h' = h then edgeIncInt inst.network.edges e v else 0
        [⟨zU ++ posF ++ posG ++ zPi, rhs⟩, ⟨zU ++ negF ++ negG ++ zPi, -rhs⟩]
  let demandRows : List PaperLib.Computability.PCSP.LinearInequality :=
    (List.range m).flatMap fun e =>
      (List.range k).map fun h =>
        let fg := gridUnitRow k m h e 1
        let piBlock := (List.range m).flatMap fun e' =>
          (List.range R).map fun r =>
            if e' = e then -((inst.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD h 0) else 0
        ⟨zU ++ fg ++ fg ++ piBlock, 0⟩
  let auxRows : List PaperLib.Computability.PCSP.LinearInequality :=
    (List.range m).flatMap fun e =>
      (List.range A).flatMap fun a =>
        let posPi := (List.range m).flatMap fun e' =>
          (List.range R).map fun r =>
            if e' = e then (inst.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD (k + a) 0 else 0
        let negPi := (List.range m).flatMap fun e' =>
          (List.range R).map fun r =>
            if e' = e then -((inst.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD (k + a) 0)
            else 0
        [⟨zU ++ zFG ++ zFG ++ posPi, 0⟩, ⟨zU ++ zFG ++ zFG ++ negPi, 0⟩]
  let capRows : List PaperLib.Computability.PCSP.LinearInequality :=
    (List.range m).map fun e =>
      let piBlock := (List.range m).flatMap fun e' =>
        (List.range R).map fun r =>
          if e' = e then (inst.polytope.constraints.getD r ⟨[], 0⟩).bound else 0
      ⟨unitRow m e (-1) ++ zFG ++ zFG ++ piBlock, 0⟩
  let allRows := nonnegRows ++ flowRows ++ demandRows ++ auxRows ++ capRows
  (nVars, allRows, clearRatList inst.costs)

/-- Deterministic polynomial-time `144 * log (max 2 |V|)`-approximation algorithm for dynamic
linear-cost robust network design, solving the dualized connected-static routing LP exactly via
`lpMinimize`. -/
@[expose] def linearCostLogApprox (inst : EncodedLinearCostInstance) : List ℚ :=
  let m := inst.network.edges.length
  let lp := staticRoutingLP inst
  match lpMinimize lp.1 lp.2.1 lp.2.2 with
  | some z => z.take m
  | none => List.replicate m 0

theorem staticRoutingLP_obj_eq (inst : EncodedLinearCostInstance) :
    (staticRoutingLP inst).2.2 = clearRatList inst.costs := by
  rfl

theorem linearCostLogApprox_eq_take_of_some {inst : EncodedLinearCostInstance} {z : List ℚ}
    (h : lpMinimize (staticRoutingLP inst).1 (staticRoutingLP inst).2.1 (staticRoutingLP inst).2.2 =
      some z) :
    linearCostLogApprox inst = z.take inst.network.edges.length := by
  simp [linearCostLogApprox, h]

theorem linearCostLogApprox_eq_elim (inst : EncodedLinearCostInstance) :
    linearCostLogApprox inst =
      (lpMinimize (staticRoutingLP inst).1 (staticRoutingLP inst).2.1
        (staticRoutingLP inst).2.2).elim
        (List.replicate inst.network.edges.length (0 : ℚ))
        (fun z => z.take inst.network.edges.length) := by
  dsimp only [linearCostLogApprox]
  cases lpMinimize (staticRoutingLP inst).1
    (staticRoutingLP inst).2.1 (staticRoutingLP inst).2.2 <;> rfl

/-! ### 2. List, active-auxiliary, and denominator-clearing lemmas -/

private theorem list_getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

private theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        h x List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
      ring

private theorem getD_flatMap_range_map {α : Type*} (f : ℕ → ℕ → α) (d : α) (rows cols : ℕ)
    {r c : ℕ} (hr : r < rows) (hc : c < cols) :
    (((List.range rows).flatMap fun r' => (List.range cols).map fun c' => f r' c').getD
      (r * cols + c) d) = f r c := by
  have haux : ∀ (n r : ℕ), r < n →
      ∀ (g : ℕ → ℕ → α),
        (((List.range n).flatMap fun r' => (List.range cols).map fun c' => g r' c').getD
          (r * cols + c) d) = g r c := by
    intro n
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
        intro r hr g
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        cases r with
        | zero =>
            simp only [Nat.zero_mul, zero_add]
            rw [List.getD_append _ _ _ _ (by simp [hc]), list_getD_map_range _ d hc]
        | succ r =>
            have hlen : ((List.range cols).map fun c' => g 0 c').length = cols := by simp
            have hge : cols ≤ (r + 1) * cols + c := by rw [Nat.succ_mul]; omega
            rw [List.getD_append_right _ _ _ _ (by omega), hlen]
            have hsub : (r + 1) * cols + c - cols = r * cols + c := by rw [Nat.succ_mul]; omega
            rw [hsub]
            exact ih r (by omega) (fun r' c' => g (r' + 1) c')
  exact haux rows r hr f

theorem activeAux_eq_min (P : EncodedPolytope) (numComm : ℕ) :
    activeAux P numComm = min P.numAux (maxRowLen P.constraints - numComm) := by
  have haux : ∀ (a n : ℕ), ((List.range n).filter fun i => decide (i < a)).length = min a n := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
        split_ifs <;> simp <;> omega
  exact haux P.numAux (maxRowLen P.constraints - numComm)

private theorem foldl_max_ge_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun a x => max a (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
      rw [List.foldl_cons]
      exact (le_max_left init (f x)).trans (ih _)

private theorem foldl_max_ge_mem {α : Type*} (f : α → ℕ) {l : List α} {x : α} (hx : x ∈ l)
    (init : ℕ) : f x ≤ l.foldl (fun a y => max a (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hys
      · exact (le_max_right init (f x)).trans (foldl_max_ge_init f ys _)
      · exact ih hys _

theorem coeffs_getD_eq_zero_of_ge_activeAux (P : EncodedPolytope) (numComm : ℕ)
    {c : LinearInequality} (hc : c ∈ P.constraints) {a : ℕ}
    (ha_ge : activeAux P numComm ≤ a) (ha_lt : a < P.numAux) :
    c.coeffs.getD (numComm + a) 0 = 0 := by
  rw [activeAux_eq_min] at ha_ge
  have hlen : c.coeffs.length ≤ maxRowLen P.constraints :=
    foldl_max_ge_mem (fun x : LinearInequality => x.coeffs.length) hc 0
  have hge : c.coeffs.length ≤ numComm + a := by omega
  exact List.getD_eq_default _ _ hge

theorem ratDenomProd_pos (qs : List ℚ) : 0 < ratDenomProd qs := by
  have haux : ∀ (l : List ℚ) (acc : ℕ), 0 < acc → 0 < l.foldl (fun a q => a * q.den) acc := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons q qs ih =>
        intro acc hacc
        rw [List.foldl_cons]
        exact ih _ (Nat.mul_pos hacc q.den_pos)
  exact haux qs 1 Nat.one_pos

theorem dvd_ratDenomProd {qs : List ℚ} {q : ℚ} (hq : q ∈ qs) :
    q.den ∣ ratDenomProd qs := by
  have hmul : ∀ (l : List ℚ) (acc d : ℕ), d ∣ acc → d ∣ l.foldl (fun a r => a * r.den) acc := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons r rs ih =>
        intro acc d hd
        rw [List.foldl_cons]
        exact ih _ _ (dvd_mul_of_dvd_left hd r.den)
  have hgen : ∀ (l : List ℚ) (acc : ℕ), q ∈ l → q.den ∣ l.foldl (fun a r => a * r.den) acc := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons r rs ih =>
        intro acc h
        rw [List.foldl_cons]
        rcases List.mem_cons.mp h with rfl | hrs
        · exact hmul rs _ _ (dvd_mul_left q.den acc)
        · exact ih _ hrs
  exact hgen qs 1 hq

theorem clearRatList_getD_cast (qs : List ℚ) {e : ℕ} (he : e < qs.length) :
    ((clearRatList qs).getD e 0 : ℝ) = (ratDenomProd qs : ℝ) * (qs.getD e 0 : ℝ) := by
  rw [clearRatList, List.getD_eq_getElem _ _ (by simp [he]), List.getElem_map,
    List.getD_eq_getElem _ _ he]
  set q := qs[e]
  have hdvd : q.den ∣ ratDenomProd qs := dvd_ratDenomProd (List.getElem_mem he)
  have hmul : ratDenomProd qs / q.den * q.den = ratDenomProd qs := Nat.div_mul_cancel hdvd
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
  have hden_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hmulR : ((ratDenomProd qs / q.den : ℕ) : ℝ) * (q.den : ℝ) = (ratDenomProd qs : ℝ) := by
    exact_mod_cast hmul
  rw [hq, Int.cast_mul, Int.cast_natCast]
  field_simp [hden_ne]
  rw [mul_assoc, hmulR, mul_comm]

/-! ### 3. Undirected reachability exactness and disconnected-commodity vanishing -/

private theorem reachStep_getD_true_iff (edges : List (ℕ × ℕ)) (V : List ℕ) (R : List Bool)
    {j : ℕ} (hj : j < V.length) :
    (reachStep edges V R).getD j false = true ↔
      ∃ i < V.length, R.getD i false = true ∧
        (V.getD i 0 = V.getD j 0 ∨
          ∃ e ∈ edges, (e.1 = V.getD i 0 ∧ e.2 = V.getD j 0) ∨
            (e.2 = V.getD i 0 ∧ e.1 = V.getD j 0)) := by
  rw [reachStep, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
    ← List.getD_eq_getElem V 0 hj]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]

/-- `isCommConnected N s t` holds iff `s` and `t` are connected by an oriented edge path in `N`. -/
theorem isCommConnected_iff_exists_path (N : EncodedNetwork) (s t : ℕ) :
    isCommConnected N s t = true ↔
      ∃ P : List (Fin N.edges.length × Bool), OrientedPathConnects N.toNatNetwork s t P := by
  set V := activeVerts N
  set init := V.map fun v => decide (v = s)
  have hsound_round : ∀ (r : ℕ) (i : ℕ), i < V.length →
      ((List.range r).foldl (fun acc _ => reachStep N.edges V acc) init).getD i false = true →
      ∃ P : List (Fin N.edges.length × Bool),
        OrientedPathConnects N.toNatNetwork s (V.getD i 0) P := by
    intro r
    induction r with
    | zero =>
        intro i hi h
        simp only [List.range_zero, List.foldl_nil, init] at h
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, decide_eq_true_eq] at h
        rw [List.getD_eq_getElem _ _ hi, h]
        exact ⟨[], (orientedPathConnects_nil _ _ _).mpr rfl⟩
    | succ r ih =>
        intro i hi h
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
        obtain ⟨j, hj, hRj, hstep⟩ := (reachStep_getD_true_iff N.edges V _ hi).mp h
        obtain ⟨P, hP⟩ := ih j hj hRj
        rcases hstep with heq | ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨P, heq ▸ hP⟩
        · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
          refine ⟨P ++ [(⟨idx, hidx⟩, false)], orientedPathConnects_append N.toNatNetwork hP ?_⟩
          simp [orientedPathConnects_cons, h1, h2]
        · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
          refine ⟨P ++ [(⟨idx, hidx⟩, true)], orientedPathConnects_append N.toNatNetwork hP ?_⟩
          simp [orientedPathConnects_cons, h1, h2]
  have hmono_round : ∀ (r i : ℕ), i < V.length →
      ((List.range r).foldl (fun acc _ => reachStep N.edges V acc) init).getD i false = true →
      ((List.range (r + 1)).foldl (fun acc _ => reachStep N.edges V acc) init).getD i false =
        true := by
    intro r i hi h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (reachStep_getD_true_iff N.edges V _ hi).mpr ⟨i, hi, h, Or.inl rfl⟩
  have hmono_le : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ i < V.length,
      ((List.range r₁).foldl (fun acc _ => reachStep N.edges V acc) init).getD i false = true →
      ((List.range r₂).foldl (fun acc _ => reachStep N.edges V acc) init).getD i false = true := by
    intro r₁ r₂ hle
    induction hle with
    | refl => intro _ _ h; exact h
    | step _ ih => intro i hi h; exact hmono_round _ i hi (ih i hi h)
  have hmem_V : ∀ (e : Fin N.edges.length),
      (∃ i < V.length, V.getD i 0 = N.edges[e.val].1) ∧
      (∃ i < V.length, V.getD i 0 = N.edges[e.val].2) := by
    intro e
    have h1 : N.edges[e.val].1 ∈ V :=
      List.mem_flatMap.mpr ⟨N.edges[e.val], List.getElem_mem e.isLt, by simp⟩
    have h2 : N.edges[e.val].2 ∈ V :=
      List.mem_flatMap.mpr ⟨N.edges[e.val], List.getElem_mem e.isLt, by simp⟩
    obtain ⟨i1, hi1, he1⟩ := List.getElem_of_mem h1
    obtain ⟨i2, hi2, he2⟩ := List.getElem_of_mem h2
    exact ⟨⟨i1, hi1, by rw [List.getD_eq_getElem _ _ hi1, he1]⟩,
      ⟨i2, hi2, by rw [List.getD_eq_getElem _ _ hi2, he2]⟩⟩
  have hcomp_path : ∀ (P : List (Fin N.edges.length × Bool)) (v : ℕ),
      P ≠ [] → OrientedPathConnects N.toNatNetwork s v P →
      ∃ j < V.length, V.getD j 0 = v ∧
        ((List.range P.length).foldl (fun acc _ => reachStep N.edges V acc) init).getD j false =
          true := by
    intro P
    induction P using List.reverseRecOn with
    | nil => intro _ hne; exact (hne rfl).elim
    | append_singleton P eb ih =>
        intro v _ hconn
        rcases eb with ⟨e, dir⟩
        obtain ⟨u, hPu, hlast⟩ := orientedPathConnects_take_drop N.toNatNetwork hconn P.length
          (by simp)
        rw [List.take_left] at hPu
        rw [List.drop_left] at hlast
        rw [orientedPathConnects_cons, orientedPathConnects_nil] at hlast
        simp only [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst]
          at hlast
        have hu_edge : (N.edges[e.val].1 = u ∧ N.edges[e.val].2 = v) ∨
            (N.edges[e.val].2 = u ∧ N.edges[e.val].1 = v) := by
          cases dir
          · exact Or.inl ⟨hlast.1, hlast.2⟩
          · exact Or.inr ⟨hlast.1, hlast.2⟩
        have hv_in_V : ∃ j < V.length, V.getD j 0 = v := by
          rcases hu_edge with ⟨_, hveq⟩ | ⟨_, hveq⟩
          · rw [← hveq]; exact (hmem_V e).2
          · rw [← hveq]; exact (hmem_V e).1
        obtain ⟨j, hj, hVj⟩ := hv_in_V
        refine ⟨j, hj, hVj, ?_⟩
        rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        refine (reachStep_getD_true_iff N.edges V _ hj).mpr ?_
        cases P with
        | nil =>
            rw [orientedPathConnects_nil] at hPu
            subst hPu
            have hs_in_V : ∃ i < V.length, V.getD i 0 = s := by
              rcases hu_edge with ⟨hseq, _⟩ | ⟨hseq, _⟩
              · rw [← hseq]; exact (hmem_V e).1
              · rw [← hseq]; exact (hmem_V e).2
            obtain ⟨i, hi, hVi⟩ := hs_in_V
            refine ⟨i, hi, ?_, Or.inr ⟨N.edges[e.val], List.getElem_mem e.isLt, by
              rw [hVi, hVj]; exact hu_edge⟩⟩
            simp only [List.length_nil, List.range_zero, List.foldl_nil, init]
            rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, decide_eq_true_eq]
            rwa [List.getD_eq_getElem _ _ hi] at hVi
        | cons x xs =>
            obtain ⟨i, hi, hVi, hRi⟩ := ih u (by simp) hPu
            exact ⟨i, hi, hRi, Or.inr ⟨N.edges[e.val], List.getElem_mem e.isLt, by
              rw [hVi, hVj]; exact hu_edge⟩⟩
  constructor
  · intro h
    simp only [isCommConnected, reachBools, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
    rcases h with rfl | ⟨i, hi, hRi, hVi⟩
    · exact ⟨[], (orientedPathConnects_nil _ _ _).mpr rfl⟩
    · obtain ⟨P, hP⟩ := hsound_round (N.edges.length + 1) i hi hRi
      exact ⟨P, hVi ▸ hP⟩
  · rintro ⟨P, hP⟩
    by_cases hst : s = t
    · simp [isCommConnected, hst]
    · obtain ⟨Q, hQlen, hQconn, _⟩ :=
        exists_short_orientedPath N.toNatNetwork (lam := fun _ => 0) (fun _ => le_rfl) hP
      have hQne : Q ≠ [] := by
        rintro rfl
        exact hst ((orientedPathConnects_nil _ _ _).mp hQconn)
      obtain ⟨j, hj, hVj, hRj⟩ := hcomp_path Q t hQne hQconn
      rw [Fintype.card_fin] at hQlen
      have hRfull := hmono_le (show Q.length ≤ N.edges.length + 1 by omega) j hj hRj
      simp only [isCommConnected, reachBools, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact Or.inr ⟨j, hj, hRfull, hVj⟩

/-- Any commodity whose endpoints are disconnected in `N` must carry zero demand on `inst.demandSet`
whenever `inst.WellFormed`. -/
theorem demand_eq_zero_of_not_connected {inst : EncodedLinearCostInstance}
    (hwf : inst.WellFormed) {h : Fin inst.network.commodities.length}
    (hconn : isCommConnected inst.network
      inst.network.commodities[h.val].1 inst.network.commodities[h.val].2 = false)
    {d : Fin inst.network.commodities.length → ℝ} (hd : d ∈ inst.demandSet) :
    d h = 0 := by
  have hwf' := (EncodedLinearCostInstance.wellFormed_iff inst).mp hwf
  have hv := (EncodedNetwork.validEndpoints_iff inst.network).mp hwf'.1
  obtain ⟨u0, hu0⟩ := hwf'.2.2.2.2.2.2.2
  have hrout := (mem_dynCapSet_iff.mp (EncodedLinearCostInstance.capSet_eq inst ▸ hu0)).2 d hd
  let s := inst.network.commodities[h.val].1
  let t := inst.network.commodities[h.val].2
  let S : Finset ℕ := (Finset.range inst.network.numVertices).filter fun v =>
    isCommConnected inst.network s v = true
  have hs_in : s ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨(hv.2 _ (List.getElem_mem h.isLt)).1, ?_⟩
    exact (isCommConnected_iff_exists_path inst.network s s).mpr
      ⟨[], (orientedPathConnects_nil _ _ _).mpr rfl⟩
  have ht_not : t ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, not_and]
    intro _ hst; rw [hconn] at hst; cases hst
  have hno_cross : ∀ e : Fin inst.network.edges.length,
      ¬(inst.network.toNatNetwork.edgeSrc e ∈ S ↔ inst.network.toNatNetwork.edgeDst e ∉ S) := by
    intro e hcross
    have he1 := hv.1 _ (List.getElem_mem e.isLt)
    have hiff : inst.network.edges[e.val].1 ∈ S ↔ inst.network.edges[e.val].2 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range, he1.1, he1.2, true_and,
        isCommConnected_iff_exists_path]
      constructor
      · rintro ⟨P, hP⟩
        refine ⟨P ++ [(e, false)], orientedPathConnects_append inst.network.toNatNetwork hP ?_⟩
        simp [orientedPathConnects_cons]
      · rintro ⟨P, hP⟩
        refine ⟨P ++ [(e, true)], orientedPathConnects_append inst.network.toNatNetwork hP ?_⟩
        simp [orientedPathConnects_cons]
    simp only [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst] at hcross
    tauto
  have hcut := hrout.cut_lower_bound S
  have hrhs : (∑ e : Fin inst.network.edges.length with
      (inst.network.toNatNetwork.edgeSrc e ∈ S ↔ inst.network.toNatNetwork.edgeDst e ∉ S), u0 e) =
      0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    exact (hno_cross e (Finset.mem_filter.mp he).2).elim
  rw [hrhs] at hcut
  have hsingle : |d h| ≤ ∑ k : Fin inst.network.commodities.length with
      (inst.network.toNatNetwork.commSrc k ∈ S ↔ inst.network.toNatNetwork.commDst k ∉ S), |d k| :=
    Finset.single_le_sum (fun k _ => abs_nonneg (d k))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ h, by
        simp only [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst]
        exact ⟨fun _ => ht_not, fun _ => hs_in⟩⟩)
  exact abs_nonpos_iff.mp (hsingle.trans hcut)

/-! ### 4. Block-vector projections, packing, and exact LP characterization -/

/-- Capacity block projection `u_e` from a flat LP variable vector. -/
def staticU {K : Type*} {m k R : ℕ} (z : Fin (m + 2 * k * m + m * R) → K) (e : Fin m) : K :=
  z ⟨e.val, by omega⟩

/-- Forward unit-flow block projection `f_{h, e}` from a flat LP variable vector. -/
def staticF {K : Type*} {m k R : ℕ} (z : Fin (m + 2 * k * m + m * R) → K)
    (h : Fin k) (e : Fin m) : K :=
  z ⟨m + (h.val * m + e.val), by
    have h1 : h.val * m + e.val < k * m := by
      have : (h.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m h.isLt
      nlinarith [e.isLt]
    have h2 : 2 * k * m = k * m + k * m := by ring
    omega⟩

/-- Backward unit-flow block projection `g_{h, e}` from a flat LP variable vector. -/
def staticG {K : Type*} {m k R : ℕ} (z : Fin (m + 2 * k * m + m * R) → K)
    (h : Fin k) (e : Fin m) : K :=
  z ⟨m + k * m + (h.val * m + e.val), by
    have h1 : h.val * m + e.val < k * m := by
      have : (h.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m h.isLt
      nlinarith [e.isLt]
    have h2 : 2 * k * m = k * m + k * m := by ring
    omega⟩

/-- Dual multiplier block projection `π_{e, r}` from a flat LP variable vector. -/
def staticPi {K : Type*} {m k R : ℕ} (z : Fin (m + 2 * k * m + m * R) → K)
    (e : Fin m) (r : Fin R) : K :=
  z ⟨m + 2 * k * m + (e.val * R + r.val), by
    have h1 : e.val * R + r.val < m * R := by
      have : (e.val + 1) * R ≤ m * R := Nat.mul_le_mul_right R e.isLt
      nlinarith [r.isLt]
    omega⟩

/-- Pack `(u, f, g, π)` into a flat vector of length `m + 2 * k * m + m * R`. -/
def staticPackVec {K : Type*} {m k R : ℕ} (u : Fin m → K) (f g : Fin k → Fin m → K)
    (pi : Fin m → Fin R → K) : Fin (m + 2 * k * m + m * R) → K := fun idx =>
  if h1 : idx.val < m then
    u ⟨idx.val, h1⟩
  else if h2 : idx.val < m + k * m then
    let off := idx.val - m
    have hm : 0 < m := by
      by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; omega
    f ⟨off / m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ ⟨off % m, Nat.mod_lt _ hm⟩
  else if h3 : idx.val < m + 2 * k * m then
    let off := idx.val - (m + k * m)
    have hm : 0 < m := by
      by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; omega
    have h2km : 2 * k * m = k * m + k * m := by ring
    g ⟨off / m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ ⟨off % m, Nat.mod_lt _ hm⟩
  else
    let off := idx.val - (m + 2 * k * m)
    have hR : 0 < R := by
      by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; have := idx.isLt; omega
    pi ⟨off / R, Nat.div_lt_of_lt_mul (by rw [mul_comm]; have := idx.isLt; omega)⟩
      ⟨off % R, Nat.mod_lt _ hR⟩

theorem staticU_apply {K : Type*} {m k R : ℕ} (z : Fin (m + 2 * k * m + m * R) → K) (e : Fin m) :
    staticU z e = z ⟨e.val, by omega⟩ := by
  simp [staticU]

@[simp]
theorem staticU_packVec {K : Type*} {m k R : ℕ} (u : Fin m → K) (f g : Fin k → Fin m → K)
    (pi : Fin m → Fin R → K) (e : Fin m) : staticU (staticPackVec u f g pi) e = u e := by
  simp [staticU, staticPackVec, e.isLt]

@[simp]
theorem staticF_packVec {K : Type*} {m k R : ℕ} (u : Fin m → K) (f g : Fin k → Fin m → K)
    (pi : Fin m → Fin R → K) (h : Fin k) (e : Fin m) :
    staticF (staticPackVec u f g pi) h e = f h e := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 e
  have h1 : h.val * m + e.val < k * m := by
    have : (h.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m h.isLt; nlinarith [e.isLt]
  have hnot1 : ¬(m + (h.val * m + e.val) < m) := by omega
  have h2 : m + (h.val * m + e.val) < m + k * m := by omega
  simp only [staticF, staticPackVec, hnot1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hdiv : (h.val * m + e.val) / m = h.val := by
    rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, add_zero]
  have hmod : (h.val * m + e.val) % m = e.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

@[simp]
theorem staticG_packVec {K : Type*} {m k R : ℕ} (u : Fin m → K) (f g : Fin k → Fin m → K)
    (pi : Fin m → Fin R → K) (h : Fin k) (e : Fin m) :
    staticG (staticPackVec u f g pi) h e = g h e := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 e
  have h1 : h.val * m + e.val < k * m := by
    have : (h.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m h.isLt; nlinarith [e.isLt]
  have h2km : 2 * k * m = k * m + k * m := by ring
  have hnot1 : ¬(m + k * m + (h.val * m + e.val) < m) := by omega
  have hnot2 : ¬(m + k * m + (h.val * m + e.val) < m + k * m) := by omega
  have h3 : m + k * m + (h.val * m + e.val) < m + 2 * k * m := by omega
  simp only [staticG, staticPackVec, hnot1, hnot2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hdiv : (h.val * m + e.val) / m = h.val := by
    rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, add_zero]
  have hmod : (h.val * m + e.val) % m = e.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

@[simp]
theorem staticPi_packVec {K : Type*} {m k R : ℕ} (u : Fin m → K) (f g : Fin k → Fin m → K)
    (pi : Fin m → Fin R → K) (e : Fin m) (r : Fin R) :
    staticPi (staticPackVec u f g pi) e r = pi e r := by
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 r
  have h1 : e.val * R + r.val < m * R := by
    have : (e.val + 1) * R ≤ m * R := Nat.mul_le_mul_right R e.isLt; nlinarith [r.isLt]
  have h2km : 2 * k * m = k * m + k * m := by ring
  have hnot1 : ¬(m + 2 * k * m + (e.val * R + r.val) < m) := by omega
  have hnot2 : ¬(m + 2 * k * m + (e.val * R + r.val) < m + k * m) := by omega
  have hnot3 : ¬(m + 2 * k * m + (e.val * R + r.val) < m + 2 * k * m) := by omega
  simp only [staticPi, staticPackVec, hnot1, hnot2, hnot3, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hdiv : (e.val * R + r.val) / R = e.val := by
    rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt r.isLt, add_zero]
  have hmod : (e.val * R + r.val) % R = r.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

theorem sum_fin_add_split {M : Type*} [AddCommMonoid M] {a b : ℕ} (f : Fin (a + b) → M) :
    (∑ idx : Fin (a + b), f idx) =
      (∑ i : Fin a, f ⟨i.val, by omega⟩) + ∑ j : Fin b, f ⟨a + j.val, by omega⟩ := by
  rw [Fin.sum_univ_add]
  rfl

private theorem sum_fin_mul_split {M : Type*} [AddCommMonoid M] {a b : ℕ} (f : Fin (a * b) → M) :
    (∑ idx : Fin (a * b), f idx) =
      ∑ i : Fin a, ∑ j : Fin b, f ⟨i.val * b + j.val, by
        have : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
        nlinarith [j.isLt]⟩ := by
  induction a with
  | zero => simp
  | succ a ih =>
      have hmul : (a + 1) * b = a * b + b := Nat.succ_mul a b
      let f' : Fin (a * b + b) → M := fun idx => f ⟨idx.val, hmul.symm ▸ idx.isLt⟩
      have h1 : (∑ idx : Fin ((a + 1) * b), f idx) = ∑ idx : Fin (a * b + b), f' idx :=
        Fintype.sum_equiv (finCongr hmul) f f' fun _ => rfl
      rw [h1, sum_fin_add_split, Fin.sum_univ_castSucc]
      congr 1
      exact ih fun idx => f ⟨idx.val, by omega⟩

private theorem eval_blockRow {K : Type*} [CommRing K] {m k R : ℕ}
    (rowU rowF rowG rowPi : List ℤ)
    (hU : rowU.length = m) (hF : rowF.length = k * m) (hG : rowG.length = k * m)
    (z : Fin (m + 2 * k * m + m * R) → K) :
    (∑ idx : Fin (m + 2 * k * m + m * R),
      (((rowU ++ rowF ++ rowG ++ rowPi).getD idx.val 0 : ℤ) : K) * z idx) =
      (∑ e : Fin m, (rowU.getD e.val 0 : K) * staticU z e) +
      (∑ h : Fin k, ∑ e : Fin m, (rowF.getD (h.val * m + e.val) 0 : K) * staticF z h e) +
      (∑ h : Fin k, ∑ e : Fin m, (rowG.getD (h.val * m + e.val) 0 : K) * staticG z h e) +
      (∑ e : Fin m, ∑ r : Fin R, (rowPi.getD (e.val * R + r.val) 0 : K) * staticPi z e r) := by
  have h2km : 2 * k * m = k * m + k * m := by ring
  rw [sum_fin_add_split]
  have hfirst :
      (∑ idx : Fin (m + 2 * k * m),
        (((rowU ++ rowF ++ rowG ++ rowPi).getD idx.val 0 : ℤ) : K) *
          z ⟨idx.val, by omega⟩) =
      (∑ e : Fin m, (rowU.getD e.val 0 : K) * staticU z e) +
      (∑ h : Fin k, ∑ e : Fin m, (rowF.getD (h.val * m + e.val) 0 : K) * staticF z h e) +
      (∑ h : Fin k, ∑ e : Fin m, (rowG.getD (h.val * m + e.val) 0 : K) * staticG z h e) := by
    have heq : m + 2 * k * m = m + (k * m + k * m) := by ring
    let f1 : Fin (m + 2 * k * m) → K := fun idx =>
      (((rowU ++ rowF ++ rowG ++ rowPi).getD idx.val 0 : ℤ) : K) * z ⟨idx.val, by omega⟩
    let f2 : Fin (m + (k * m + k * m)) → K := fun idx => f1 ⟨idx.val, by omega⟩
    have hre : (∑ idx : Fin (m + 2 * k * m), f1 idx) = ∑ idx : Fin (m + (k * m + k * m)), f2 idx :=
      Fintype.sum_equiv (finCongr heq) f1 f2 fun _ => rfl
    rw [show (∑ idx : Fin (m + 2 * k * m),
        (((rowU ++ rowF ++ rowG ++ rowPi).getD idx.val 0 : ℤ) : K) * z ⟨idx.val, by omega⟩) =
        ∑ idx : Fin (m + 2 * k * m), f1 idx from rfl, hre, sum_fin_add_split, sum_fin_add_split,
        ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun e _ => ?_
      have hget : (rowU ++ rowF ++ rowG ++ rowPi).getD e.val 0 = rowU.getD e.val 0 := by
        rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
      simp only [f2, f1, hget, staticU]
    · rw [sum_fin_mul_split]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun e _ => ?_
      have h1 : h.val * m + e.val < k * m := by
        have : (h.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m h.isLt; nlinarith [e.isLt]
      have hget : (rowU ++ rowF ++ rowG ++ rowPi).getD (m + (h.val * m + e.val)) 0 =
          rowF.getD (h.val * m + e.val) 0 := by
        rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
          hU, Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by omega)]
      simp only [f2, f1, hget, staticF]
    · rw [sum_fin_mul_split]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun e _ => ?_
      have h1 : h.val * m + e.val < k * m := by
        have : (h.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m h.isLt; nlinarith [e.isLt]
      have hget : (rowU ++ rowF ++ rowG ++ rowPi).getD (m + (k * m + (h.val * m + e.val))) 0 =
          rowG.getD (h.val * m + e.val) 0 := by
        rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
          hU, Nat.add_sub_cancel_left, List.getD_append_right _ _ _ _ (by omega),
          hF, Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by omega)]
      simp only [f2, f1, hget, staticG]
      congr 1; congr 1; exact Fin.ext (by dsimp; omega)
  rw [hfirst]
  congr 1
  rw [sum_fin_mul_split]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => ?_
  have hlen : (rowU ++ rowF ++ rowG).length = m + 2 * k * m := by
    simp only [List.length_append, hU, hF, hG]; ring
  have hget : (rowU ++ rowF ++ rowG ++ rowPi).getD (m + 2 * k * m + (e.val * R + r.val)) 0 =
      rowPi.getD (e.val * R + r.val) 0 := by
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left]
  simp only [hget, staticPi]

/-- Exact characterization of feasible vectors of `staticRoutingLP inst` over an ordered ring. -/
theorem staticRoutingLP_sat_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (inst : EncodedLinearCostInstance)
    (z : Fin (inst.network.edges.length +
      2 * inst.network.commodities.length * inst.network.edges.length +
      inst.network.edges.length * inst.polytope.constraints.length) → K) :
    ((LPFeasibility.matrix (staticRoutingLP inst).2.1 (staticRoutingLP inst).1).map
        (Int.cast : ℤ → K) *ᵥ z ≤
      fun i => (LPFeasibility.rhs (staticRoutingLP inst).2.1 i : K)) ↔
      (∀ e : Fin inst.network.edges.length, 0 ≤ staticU z e) ∧
      (∀ (h : Fin inst.network.commodities.length) (e : Fin inst.network.edges.length),
        0 ≤ staticF z h e ∧ 0 ≤ staticG z h e) ∧
      (∀ (e : Fin inst.network.edges.length) (r : Fin inst.polytope.constraints.length),
        0 ≤ staticPi z e r) ∧
      (∀ (h : Fin inst.network.commodities.length), ∀ v ∈ activeVerts inst.network,
        (∑ e : Fin inst.network.edges.length,
          ((if inst.network.edges[e.val].1 = v then (1 : K) else 0) -
           (if inst.network.edges[e.val].2 = v then (1 : K) else 0)) *
          (staticF z h e - staticG z h e)) =
        if isCommConnected inst.network
            inst.network.commodities[h.val].1 inst.network.commodities[h.val].2 then
          (if inst.network.commodities[h.val].1 = v then (1 : K) else 0) -
          (if inst.network.commodities[h.val].2 = v then (1 : K) else 0)
        else 0) ∧
      (∀ (e : Fin inst.network.edges.length) (h : Fin inst.network.commodities.length),
        staticF z h e + staticG z h e ≤
          ∑ r : Fin inst.polytope.constraints.length,
            (inst.polytope.constraints[r.val].coeffs.getD h.val 0 : K) * staticPi z e r) ∧
      (∀ (e : Fin inst.network.edges.length)
         (a : Fin (activeAux inst.polytope inst.network.commodities.length)),
        (∑ r : Fin inst.polytope.constraints.length,
          (inst.polytope.constraints[r.val].coeffs.getD
            (inst.network.commodities.length + a.val) 0 : K) * staticPi z e r) = 0) ∧
      (∀ e : Fin inst.network.edges.length,
        (∑ r : Fin inst.polytope.constraints.length,
          (inst.polytope.constraints[r.val].bound : K) * staticPi z e r) ≤ staticU z e) := by
  let m := inst.network.edges.length
  let k := inst.network.commodities.length
  let R := inst.polytope.constraints.length
  let nVars := m + 2 * k * m + m * R
  have h2km : 2 * k * m = k * m + k * m := by ring
  have hmat_iff :
      ((LPFeasibility.matrix (staticRoutingLP inst).2.1 (staticRoutingLP inst).1).map
          (Int.cast : ℤ → K) *ᵥ z ≤
        fun i => (LPFeasibility.rhs (staticRoutingLP inst).2.1 i : K)) ↔
      ∀ ineq ∈ (staticRoutingLP inst).2.1,
        (∑ idx : Fin nVars, (ineq.coeffs.getD idx.val 0 : K) * z idx) ≤ (ineq.bound : K) := by
    constructor
    · intro h ineq hineq
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hineq
      exact h ⟨r, hr⟩
    · intro h r
      exact h _ (List.getElem_mem r.isLt)
  rw [hmat_iff]
  have hlen_zU : (List.replicate m (0 : ℤ)).length = m := List.length_replicate
  have hlen_zFG : (List.replicate (k * m) (0 : ℤ)).length = k * m := List.length_replicate
  have hlen_unit : ∀ e, (unitRow m e (-1)).length = m := fun e => unitRow_length m e (-1)
  have hlen_grid : ∀ h e, (gridUnitRow k m h e 1).length = k * m := fun h e => by
    simp [gridUnitRow]
  have hlen_flow : ∀ F : ℕ → ℕ → ℤ,
      ((List.range k).flatMap fun h' => (List.range m).map fun e => F h' e).length = k * m :=
    fun F => by
      simp
  have hsum_rep0 : ∀ (n : ℕ) (g : Fin n → K),
      (∑ i : Fin n, (((List.replicate n (0 : ℤ)).getD i.val 0 : ℤ) : K) * g i) = 0 := fun n g =>
    Finset.sum_eq_zero fun i _ => by rw [List.getD_replicate _ i.isLt, Int.cast_zero, zero_mul]
  have hsum_rep0_2 : ∀ (a b : ℕ) (g : Fin a → Fin b → K),
      (∑ i : Fin a, ∑ j : Fin b,
        (((List.replicate (a * b) (0 : ℤ)).getD (i.val * b + j.val) 0 : ℤ) : K) * g i j) = 0 :=
    fun a b g => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      have hlt : i.val * b + j.val < a * b := by
        have : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt; nlinarith [j.isLt]
      rw [List.getD_replicate _ hlt, Int.cast_zero, zero_mul]
  have heval_nonneg : ∀ idx : Fin nVars,
      (∑ t : Fin nVars, ((unitRow nVars idx.val (-1)).getD t.val 0 : K) * z t) = -z idx :=
        fun idx => by
    rw [Finset.sum_eq_single idx]
    · rw [unitRow_getD_of_lt _ _ _ idx.isLt]; simp
    · intro t _ hne
      rw [unitRow_getD_of_lt _ _ _ t.isLt]
      have : t.val ≠ idx.val := fun h => hne (Fin.ext h)
      simp [this]
    · intro hm'; exact (hm' (Finset.mem_univ _)).elim
  have hnn_iff : (∀ idx : Fin nVars, 0 ≤ z idx) ↔
      (∀ e : Fin m, 0 ≤ staticU z e) ∧
      (∀ (h : Fin k) (e : Fin m), 0 ≤ staticF z h e ∧ 0 ≤ staticG z h e) ∧
      (∀ (e : Fin m) (r : Fin R), 0 ≤ staticPi z e r) := by
    constructor
    · intro hz
      exact ⟨fun e => hz _, fun h e => ⟨hz _, hz _⟩, fun e r => hz _⟩
    · rintro ⟨hu, hfg, hpi⟩ idx
      by_cases h1 : idx.val < m
      · exact hu ⟨idx.val, h1⟩
      · by_cases h2 : idx.val < m + k * m
        · have hm0 : 0 < m := by
            by_contra h0
            have hm0' : m = 0 := Nat.eq_zero_of_not_pos h0
            simp only [hm0', mul_zero, add_zero] at h1 h2
            omega
          have hq : (idx.val - m) / m < k :=
            Nat.div_lt_of_lt_mul (by have : k * m = m * k := mul_comm k m; omega)
          have hr : (idx.val - m) % m < m := Nat.mod_lt _ hm0
          have heq : m + ((idx.val - m) / m * m + (idx.val - m) % m) = idx.val := by
            have hdm := Nat.div_add_mod (idx.val - m) m
            rw [mul_comm] at hdm
            omega
          have h := (hfg ⟨(idx.val - m) / m, hq⟩ ⟨(idx.val - m) % m, hr⟩).1
          exact (show staticF z ⟨_, hq⟩ ⟨_, hr⟩ = z idx from congrArg z (Fin.ext heq)) ▸ h
        · by_cases h3 : idx.val < m + 2 * k * m
          · have hm0 : 0 < m := by
              by_contra h0
              have hm0' : m = 0 := Nat.eq_zero_of_not_pos h0
              simp only [hm0', mul_zero, add_zero] at h2 h3
              omega
            have hq : (idx.val - (m + k * m)) / m < k :=
              Nat.div_lt_of_lt_mul (by have : k * m = m * k := mul_comm k m; omega)
            have hr : (idx.val - (m + k * m)) % m < m := Nat.mod_lt _ hm0
            have heq : m + k * m + ((idx.val - (m + k * m)) / m * m + (idx.val - (m + k * m)) % m) =
                idx.val := by
              have hdm := Nat.div_add_mod (idx.val - (m + k * m)) m
              rw [mul_comm] at hdm
              omega
            have h := (hfg ⟨(idx.val - (m + k * m)) / m, hq⟩ ⟨(idx.val - (m + k * m)) % m, hr⟩).2
            exact (show staticG z ⟨_, hq⟩ ⟨_, hr⟩ = z idx from congrArg z (Fin.ext heq)) ▸ h
          · have hR0 : 0 < R := by
              by_contra h0
              have hR0' : R = 0 := Nat.eq_zero_of_not_pos h0
              have hlt : idx.val < m + 2 * k * m + m * R := idx.isLt
              simp only [hR0', mul_zero, add_zero] at hlt
              omega
            have hq : (idx.val - (m + 2 * k * m)) / R < m :=
              Nat.div_lt_of_lt_mul (by
                have hlt : idx.val < m + 2 * k * m + m * R := idx.isLt
                have : m * R = R * m := mul_comm m R
                omega)
            have hr : (idx.val - (m + 2 * k * m)) % R < R := Nat.mod_lt _ hR0
            have heq : m + 2 * k * m + ((idx.val - (m + 2 * k * m)) / R * R +
                (idx.val - (m + 2 * k * m)) % R) = idx.val := by
              have hdm := Nat.div_add_mod (idx.val - (m + 2 * k * m)) R
              rw [mul_comm] at hdm
              omega
            have h :=
              hpi ⟨(idx.val - (m + 2 * k * m)) / R, hq⟩ ⟨(idx.val - (m + 2 * k * m)) % R, hr⟩
            exact (show staticPi z ⟨_, hq⟩ ⟨_, hr⟩ = z idx from congrArg z (Fin.ext heq)) ▸ h
  have heval_flow : ∀ (h : Fin k) (v : ℕ) (sgn : ℤ),
      let rowF := (List.range k).flatMap fun h' =>
        (List.range m).map fun e => if h' =
          h.val then sgn * edgeIncInt inst.network.edges e v else 0
      let rowG := (List.range k).flatMap fun h' =>
        (List.range m).map fun e =>
          if h' = h.val then -(sgn * edgeIncInt inst.network.edges e v) else 0
      (∑ idx : Fin nVars,
        (((List.replicate m (0 : ℤ) ++ rowF ++ rowG ++ List.replicate (m * R) (0 : ℤ)).getD
          idx.val 0 : ℤ) : K) * z idx) =
      (sgn : K) * ∑ e : Fin m,
        ((if inst.network.edges[e.val].1 = v then (1 : K) else 0) -
         (if inst.network.edges[e.val].2 = v then (1 : K) else 0)) *
          (staticF z h e - staticG z h e) := by
    intro h v sgn rowF rowG
    rw [eval_blockRow _ _ _ _ hlen_zU (hlen_flow _) (hlen_flow _), hsum_rep0, hsum_rep0_2,
      zero_add, add_zero]
    have hFsum : (∑ h' : Fin k, ∑ e : Fin m,
          (rowF.getD (h'.val * m + e.val) 0 : K) * staticF z h' e) =
        (sgn : K) * ∑ e : Fin m,
          ((if inst.network.edges[e.val].1 = v then (1 : K) else 0) -
           (if inst.network.edges[e.val].2 = v then (1 : K) else 0)) * staticF z h e := by
      rw [Finset.sum_eq_single h]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [getD_flatMap_range_map _ 0 k m h.isLt e.isLt]
        simp only [↓reduceIte, edgeIncInt, List.getD_eq_getElem _ _ e.isLt, Int.cast_mul,
          Int.cast_sub]
        split_ifs <;> simp
      · intro h' _ hne
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [getD_flatMap_range_map _ 0 k m h'.isLt e.isLt]
        have : h'.val ≠ h.val := fun he => hne (Fin.ext he)
        simp [this]
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    have hGsum : (∑ h' : Fin k, ∑ e : Fin m,
          (rowG.getD (h'.val * m + e.val) 0 : K) * staticG z h' e) =
        -((sgn : K) * ∑ e : Fin m,
          ((if inst.network.edges[e.val].1 = v then (1 : K) else 0) -
           (if inst.network.edges[e.val].2 = v then (1 : K) else 0)) * staticG z h e) := by
      rw [Finset.sum_eq_single h]
      · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [getD_flatMap_range_map _ 0 k m h.isLt e.isLt]
        simp only [↓reduceIte, edgeIncInt, List.getD_eq_getElem _ _ e.isLt, Int.cast_neg,
          Int.cast_mul, Int.cast_sub]
        split_ifs <;> simp
      · intro h' _ hne
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [getD_flatMap_range_map _ 0 k m h'.isLt e.isLt]
        have : h'.val ≠ h.val := fun he => hne (Fin.ext he)
        simp [this]
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    rw [hFsum, hGsum, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  have heval_grid : ∀ (h0 : Fin k) (e0 : Fin m) (F : Fin k → Fin m → K),
      (∑ h : Fin k, ∑ e : Fin m,
        ((gridUnitRow k m h0.val e0.val 1).getD (h.val * m + e.val) 0 : K) * F h e) = F h0 e0 := by
    intro h0 e0 F
    rw [Finset.sum_eq_single h0]
    · rw [Finset.sum_eq_single e0]
      · rw [gridUnitRow, getD_flatMap_range_map _ 0 k m h0.isLt e0.isLt]; simp
      · intro e _ hne
        rw [gridUnitRow, getD_flatMap_range_map _ 0 k m h0.isLt e.isLt]
        have : e.val ≠ e0.val := fun h => hne (Fin.ext h)
        simp [this]
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    · intro h _ hne
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [gridUnitRow, getD_flatMap_range_map _ 0 k m h.isLt e.isLt]
      have : h.val ≠ h0.val := fun he => hne (Fin.ext he)
      simp [this]
    · intro hm'; exact (hm' (Finset.mem_univ _)).elim
  have heval_pi : ∀ (e0 : Fin m) (val : ℕ → ℤ),
      (∑ e : Fin m, ∑ r : Fin R,
        ((((List.range m).flatMap fun e' =>
          (List.range R).map fun r' => if e' = e0.val then val r' else 0).getD
            (e.val * R + r.val) 0 : ℤ) : K) * staticPi z e r) =
      ∑ r : Fin R, (val r.val : K) * staticPi z e0 r := by
    intro e0 val
    rw [Finset.sum_eq_single e0]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [getD_flatMap_range_map _ 0 m R e0.isLt r.isLt]; simp
    · intro e _ hne
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [getD_flatMap_range_map _ 0 m R e.isLt r.isLt]
      have : e.val ≠ e0.val := fun h => hne (Fin.ext h)
      simp [this]
    · intro hm'; exact (hm' (Finset.mem_univ _)).elim
  have hsplit_mem : ∀ ineq : PaperLib.Computability.PCSP.LinearInequality,
      ineq ∈ (staticRoutingLP inst).2.1 ↔
        (∃ idx < nVars, ineq = ⟨unitRow nVars idx (-1), 0⟩) ∨
        (∃ h < k, ∃ v ∈ activeVerts inst.network,
          let st := inst.network.commodities.getD h (0, 0)
          let rhs : ℤ := if isCommConnected inst.network st.1 st.2 then
            (if st.1 = v then (1 : ℤ) else 0) - (if st.2 = v then (1 : ℤ) else 0) else 0
          ineq = ⟨List.replicate m (0 : ℤ) ++
            ((List.range k).flatMap fun h' =>
              (List.range m).map fun e =>
                if h' = h then edgeIncInt inst.network.edges e v else 0) ++
            ((List.range k).flatMap fun h' =>
              (List.range m).map fun e =>
                if h' = h then -(edgeIncInt inst.network.edges e v) else 0) ++
            List.replicate (m * R) (0 : ℤ), rhs⟩ ∨
          ineq = ⟨List.replicate m (0 : ℤ) ++
            ((List.range k).flatMap fun h' =>
              (List.range m).map fun e =>
                if h' = h then -(edgeIncInt inst.network.edges e v) else 0) ++
            ((List.range k).flatMap fun h' =>
              (List.range m).map fun e =>
                if h' = h then edgeIncInt inst.network.edges e v else 0) ++
            List.replicate (m * R) (0 : ℤ), -rhs⟩) ∨
        (∃ e < m, ∃ h < k,
          ineq = ⟨List.replicate m (0 : ℤ) ++ gridUnitRow k m h e 1 ++ gridUnitRow k m h e 1 ++
            ((List.range m).flatMap fun e' => (List.range R).map fun r =>
              if e' = e then -((inst.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD h 0) else 0),
            0⟩) ∨
        (∃ e < m, ∃ a < activeAux inst.polytope k,
          ineq = ⟨List.replicate m (0 : ℤ) ++ List.replicate (k * m) (0 : ℤ) ++
            List.replicate (k * m) (0 : ℤ) ++
            ((List.range m).flatMap fun e' => (List.range R).map fun r =>
              if e' = e then (inst.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD (k + a) 0
              else 0), 0⟩ ∨
          ineq = ⟨List.replicate m (0 : ℤ) ++ List.replicate (k * m) (0 : ℤ) ++
            List.replicate (k * m) (0 : ℤ) ++
            ((List.range m).flatMap fun e' => (List.range R).map fun r =>
              if e' = e then -((inst.polytope.constraints.getD r ⟨[], 0⟩).coeffs.getD (k + a) 0)
              else 0), 0⟩) ∨
        (∃ e < m,
          ineq = ⟨unitRow m e (-1) ++ List.replicate (k * m) (0 : ℤ) ++
            List.replicate (k * m) (0 : ℤ) ++
            ((List.range m).flatMap fun e' => (List.range R).map fun r =>
              if e' = e then (inst.polytope.constraints.getD r ⟨[], 0⟩).bound else 0), 0⟩) := by
    intro ineq
    constructor
    · intro h
      simp only [staticRoutingLP, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((⟨idx, hidx, rfl⟩ | ⟨h, hk, v, hv, h2⟩) | ⟨e, he, h, hk, rfl⟩) |
          ⟨e, he, a, ha, h2⟩) | ⟨e, he, rfl⟩
      · exact Or.inl ⟨idx, hidx, rfl⟩
      · exact Or.inr (Or.inl ⟨h, hk, v, hv, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨e, he, h, hk, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, a, ha, h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩)))
    · intro h
      simp only [staticRoutingLP, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      rcases h with ⟨idx, hidx, rfl⟩ | ⟨h, hk, v, hv, h2⟩ | ⟨e, he, h, hk, rfl⟩ |
          ⟨e, he, a, ha, h2⟩ | ⟨e, he, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨idx, hidx, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hk, v, hv, h2⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨e, he, h, hk, rfl⟩))
      · exact Or.inl (Or.inr ⟨e, he, a, ha, h2⟩)
      · exact Or.inr ⟨e, he, rfl⟩
  have hcast_rhs : ∀ (h : Fin k) (v : ℕ),
      ((if isCommConnected inst.network
          (inst.network.commodities.getD h.val (0, 0)).1
          (inst.network.commodities.getD h.val (0, 0)).2 then
          (if (inst.network.commodities.getD h.val (0, 0)).1 = v then (1 : ℤ) else 0) -
          (if (inst.network.commodities.getD h.val (0, 0)).2 = v then (1 : ℤ) else 0)
        else 0 : ℤ) : K) =
      if isCommConnected inst.network
          inst.network.commodities[h.val].1 inst.network.commodities[h.val].2 then
        (if inst.network.commodities[h.val].1 = v then (1 : K) else 0) -
        (if inst.network.commodities[h.val].2 = v then (1 : K) else 0)
      else 0 := fun h v => by
    rw [List.getD_eq_getElem _ _ h.isLt]
    split_ifs <;> simp
  constructor
  · intro hall
    have hz_nn : ∀ idx : Fin nVars, 0 ≤ z idx := fun idx => by
      have h := hall _ ((hsplit_mem _).mpr (Or.inl ⟨idx.val, idx.isLt, rfl⟩))
      rw [heval_nonneg idx, Int.cast_zero] at h
      exact neg_nonpos.mp h
    obtain ⟨hu_nn, hfg_nn, hpi_nn⟩ := hnn_iff.mp hz_nn
    refine ⟨hu_nn, hfg_nn, hpi_nn, ?_, ?_, ?_, ?_⟩
    · intro h v hv
      have h1 := hall _ ((hsplit_mem _).mpr (Or.inr (Or.inl ⟨h.val, h.isLt, v, hv, Or.inl rfl⟩)))
      have h2 := hall _ ((hsplit_mem _).mpr (Or.inr (Or.inl ⟨h.val, h.isLt, v, hv, Or.inr rfl⟩)))
      have he1 := heval_flow h v 1
      have he2 := heval_flow h v (-1)
      simp only [one_mul, Int.cast_one, Int.cast_neg, neg_mul, neg_neg] at he1 he2
      rw [he1, hcast_rhs h v] at h1
      rw [he2, Int.cast_neg, hcast_rhs h v] at h2
      exact le_antisymm h1 (neg_le_neg_iff.mp h2)
    · intro e h
      have h1 := hall _ ((hsplit_mem _).mpr (Or.inr (Or.inr (Or.inl ⟨e.val, e.isLt, h.val, h.isLt,
        rfl⟩))))
      rw [eval_blockRow _ _ _ _ hlen_zU (hlen_grid _ _) (hlen_grid _ _), hsum_rep0, zero_add,
        heval_grid h e (staticF z), heval_grid h e (staticG z), heval_pi e, Int.cast_zero] at h1
      have hpi_neg :
          (∑ r : Fin R, ((-((inst.polytope.constraints.getD r.val ⟨[],
            0⟩).coeffs.getD h.val 0) : ℤ) :
            K) * staticPi z e r) =
          -(∑ r : Fin R,
            (inst.polytope.constraints[r.val].coeffs.getD h.val 0 : K) * staticPi z e r) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [List.getD_eq_getElem _ _ r.isLt, Int.cast_neg, neg_mul]
      rw [hpi_neg] at h1
      exact le_of_sub_nonpos (by simpa [sub_eq_add_neg] using h1)
    · intro e a
      have h1 := hall _ ((hsplit_mem _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.val, e.isLt, a.val, a.isLt, Or.inl rfl⟩)))))
      have h2 := hall _ ((hsplit_mem _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.val, e.isLt, a.val, a.isLt, Or.inr rfl⟩)))))
      rw [eval_blockRow _ _ _ _ hlen_zU hlen_zFG hlen_zFG, hsum_rep0, hsum_rep0_2, hsum_rep0_2,
        add_zero, add_zero, zero_add, heval_pi e, Int.cast_zero] at h1 h2
      have hp1 : (∑ r : Fin R,
          (((inst.polytope.constraints.getD r.val ⟨[], 0⟩).coeffs.getD (k + a.val) 0 : ℤ) : K) *
            staticPi z e r) =
          ∑ r : Fin R,
            (inst.polytope.constraints[r.val].coeffs.getD (k + a.val) 0 : K) * staticPi z e r :=
        Finset.sum_congr rfl fun r _ => by rw [List.getD_eq_getElem _ _ r.isLt]
      have hp2 : (∑ r : Fin R,
          ((-((inst.polytope.constraints.getD r.val ⟨[], 0⟩).coeffs.getD (k + a.val) 0) : ℤ) : K) *
            staticPi z e r) =
          -(∑ r : Fin R,
            (inst.polytope.constraints[r.val].coeffs.getD (k + a.val) 0 : K) * staticPi z e r) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ => by
          rw [List.getD_eq_getElem _ _ r.isLt, Int.cast_neg, neg_mul]
      rw [hp1] at h1; rw [hp2] at h2
      exact le_antisymm h1 (neg_nonpos.mp h2)
    · intro e
      have h1 := hall _ ((hsplit_mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.val, e.isLt,
        rfl⟩)))))
      rw [eval_blockRow _ _ _ _ (hlen_unit e.val) hlen_zFG hlen_zFG, hsum_rep0_2, hsum_rep0_2,
        add_zero, add_zero, heval_pi e, Int.cast_zero] at h1
      have hu_term : (∑ e' : Fin m, ((unitRow m e.val (-1)).getD e'.val 0 : K) * staticU z e') =
        -staticU z e := by
        rw [Finset.sum_eq_single e]
        · rw [unitRow_getD_of_lt _ _ _ e.isLt]; simp
        · intro e' _ hne
          rw [unitRow_getD_of_lt _ _ _ e'.isLt]
          have : e'.val ≠ e.val := fun h => hne (Fin.ext h)
          simp [this]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [hu_term] at h1
      have hp : (∑ r : Fin R, ((inst.polytope.constraints.getD r.val ⟨[], 0⟩).bound : K) *
          staticPi z e r) =
          ∑ r : Fin R, (inst.polytope.constraints[r.val].bound : K) * staticPi z e r :=
        Finset.sum_congr rfl fun r _ => by rw [List.getD_eq_getElem _ _ r.isLt]
      rw [hp] at h1
      exact le_of_sub_nonpos (by simpa [sub_eq_add_neg, add_comm] using h1)
  · rintro ⟨hu_nn, hfg_nn, hpi_nn, hflow, hdem, haux, hcap⟩ ineq hineq
    rcases (hsplit_mem ineq).mp hineq with
      ⟨idx, hidx, rfl⟩ |
      ⟨h, hh, v, hv, rfl | rfl⟩ |
      ⟨e, he, h, hh, rfl⟩ |
      ⟨e, he, a, ha, rfl | rfl⟩ |
      ⟨e, he, rfl⟩
    · rw [heval_nonneg ⟨idx, hidx⟩, Int.cast_zero]
      exact neg_nonpos.mpr (hnn_iff.mpr ⟨hu_nn, hfg_nn, hpi_nn⟩ ⟨idx, hidx⟩)
    · have he1 := heval_flow ⟨h, hh⟩ v 1
      simp only [one_mul, Int.cast_one] at he1
      rw [he1, hcast_rhs ⟨h, hh⟩ v, hflow ⟨h, hh⟩ v hv]
    · have he2 := heval_flow ⟨h, hh⟩ v (-1)
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg] at he2
      rw [he2, Int.cast_neg, hcast_rhs ⟨h, hh⟩ v, hflow ⟨h, hh⟩ v hv]
    · rw [eval_blockRow _ _ _ _ hlen_zU (hlen_grid _ _) (hlen_grid _ _), hsum_rep0, zero_add,
        heval_grid ⟨h, hh⟩ ⟨e, he⟩ (staticF z), heval_grid ⟨h, hh⟩ ⟨e, he⟩ (staticG z),
        heval_pi ⟨e, he⟩, Int.cast_zero]
      have hpi_neg :
          (∑ r : Fin R, ((-((inst.polytope.constraints.getD r.val ⟨[], 0⟩).coeffs.getD h 0) : ℤ) :
            K) * staticPi z ⟨e, he⟩ r) =
          -(∑ r : Fin R,
            (inst.polytope.constraints[r.val].coeffs.getD h 0 : K) * staticPi z ⟨e, he⟩ r) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ => by
          rw [List.getD_eq_getElem _ _ r.isLt, Int.cast_neg, neg_mul]
      rw [hpi_neg]
      have hd := hdem ⟨e, he⟩ ⟨h, hh⟩
      simpa [sub_eq_add_neg] using sub_nonpos.mpr hd
    · rw [eval_blockRow _ _ _ _ hlen_zU hlen_zFG hlen_zFG, hsum_rep0, hsum_rep0_2, hsum_rep0_2,
        add_zero, add_zero, zero_add, heval_pi ⟨e, he⟩, Int.cast_zero]
      have hp : (∑ r : Fin R,
          (((inst.polytope.constraints.getD r.val ⟨[], 0⟩).coeffs.getD (k + a) 0 : ℤ) : K) *
            staticPi z ⟨e, he⟩ r) = 0 := by
        trans ∑ r : Fin R, (inst.polytope.constraints[r.val].coeffs.getD (k + a) 0 : K) *
          staticPi z ⟨e, he⟩ r
        · exact Finset.sum_congr rfl fun r _ => by rw [List.getD_eq_getElem _ _ r.isLt]
        · exact haux ⟨e, he⟩ ⟨a, ha⟩
      rw [hp]
    · rw [eval_blockRow _ _ _ _ hlen_zU hlen_zFG hlen_zFG, hsum_rep0, hsum_rep0_2, hsum_rep0_2,
        add_zero, add_zero, zero_add, heval_pi ⟨e, he⟩, Int.cast_zero]
      have hp : (∑ r : Fin R,
          ((-((inst.polytope.constraints.getD r.val ⟨[], 0⟩).coeffs.getD (k + a) 0) : ℤ) : K) *
            staticPi z ⟨e, he⟩ r) = 0 := by
        have h0 := haux ⟨e, he⟩ ⟨a, ha⟩
        have h1 : (∑ r : Fin R,
            (((inst.polytope.constraints.getD r.val ⟨[], 0⟩).coeffs.getD (k + a) 0 : ℤ) : K) *
              staticPi z ⟨e, he⟩ r) = 0 := by
          trans ∑ r : Fin R, (inst.polytope.constraints[r.val].coeffs.getD (k + a) 0 : K) *
            staticPi z ⟨e, he⟩ r
          · exact Finset.sum_congr rfl fun r _ => by rw [List.getD_eq_getElem _ _ r.isLt]
          · exact h0
        have h2 : (∑ r : Fin R,
            ((-((inst.polytope.constraints.getD r.val ⟨[], 0⟩).coeffs.getD (k + a) 0) : ℤ) : K) *
              staticPi z ⟨e, he⟩ r) =
            -(∑ r : Fin R,
              (((inst.polytope.constraints.getD r.val ⟨[], 0⟩).coeffs.getD (k + a) 0 : ℤ) : K) *
                staticPi z ⟨e, he⟩ r) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun r _ => by rw [Int.cast_neg, neg_mul]
        rw [h2, h1, neg_zero]
      rw [hp]
    · rw [eval_blockRow _ _ _ _ (hlen_unit e) hlen_zFG hlen_zFG, hsum_rep0_2, hsum_rep0_2,
        add_zero, add_zero, heval_pi ⟨e, he⟩, Int.cast_zero]
      have hu_term : (∑ e' : Fin m, ((unitRow m e (-1)).getD e'.val 0 : K) * staticU z e') =
          -staticU z ⟨e, he⟩ := by
        rw [Finset.sum_eq_single ⟨e, he⟩]
        · rw [unitRow_getD_of_lt _ _ _ he]; simp
        · intro e' _ hne
          rw [unitRow_getD_of_lt _ _ _ e'.isLt]
          have : e'.val ≠ e := fun h => hne (Fin.ext h)
          simp [this]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [hu_term]
      have hp : (∑ r : Fin R, ((inst.polytope.constraints.getD r.val ⟨[], 0⟩).bound : K) *
          staticPi z ⟨e, he⟩ r) =
          ∑ r : Fin R, (inst.polytope.constraints[r.val].bound : K) * staticPi z ⟨e, he⟩ r :=
        Finset.sum_congr rfl fun r _ => by rw [List.getD_eq_getElem _ _ r.isLt]
      rw [hp]
      have hc := hcap ⟨e, he⟩
      rw [add_comm]
      simpa [sub_eq_add_neg] using sub_nonpos.mpr hc

/-! ### 5. Soundness of `staticRoutingLP` -/

/-- Every feasible solution `z` of `staticRoutingLP inst` yields a dynamically feasible capacity
reservation vector `staticU z ∈ inst.capSet`. -/
theorem staticRoutingLP_sound {inst : EncodedLinearCostInstance} (hwf : inst.WellFormed)
    {z : Fin (inst.network.edges.length +
      2 * inst.network.commodities.length * inst.network.edges.length +
      inst.network.edges.length * inst.polytope.constraints.length) → ℝ}
    (hz : (LPFeasibility.matrix (staticRoutingLP inst).2.1 (staticRoutingLP inst).1).map
        (Int.cast : ℤ → ℝ) *ᵥ z ≤
      fun i => (LPFeasibility.rhs (staticRoutingLP inst).2.1 i : ℝ)) :
    staticU z ∈ inst.capSet := by
  obtain ⟨hu_nn, hfg_nn, hpi_nn, hflow, hdem, haux, hcap⟩ :=
    (staticRoutingLP_sat_iff inst z).mp hz
  rw [EncodedLinearCostInstance.capSet_eq, mem_dynCapSet_iff]
  refine ⟨hu_nn, fun d hd => ?_⟩
  obtain ⟨hd0, ψ, hψ⟩ :=
    (EncodedPolytope.mem_demandSetAt_iff inst.polytope _ d).mp
      (EncodedLinearCostInstance.demandSet_eq inst ▸ hd)
  rw [isDynRoutable_iff]
  refine ⟨{
    fwd := fun h e => d h * staticF z h e
    bwd := fun h e => d h * staticG z h e
    fwd_nonneg := fun h e => mul_nonneg (hd0 h) (hfg_nn h e).1
    bwd_nonneg := fun h e => mul_nonneg (hd0 h) (hfg_nn h e).2
    conserve := fun h v => by
      by_cases hv : v ∈ activeVerts inst.network
      · have hc := congrArg (d h * ·) (hflow h v hv)
        have hlhs :
            (∑ e : Fin inst.network.edges.length,
              ((if inst.network.toNatNetwork.edgeSrc e = v then (1 : ℝ) else 0) -
               (if inst.network.toNatNetwork.edgeDst e = v then (1 : ℝ) else 0)) *
              (d h * staticF z h e - d h * staticG z h e)) =
            d h * ∑ e : Fin inst.network.edges.length,
              ((if inst.network.edges[e.val].1 = v then (1 : ℝ) else 0) -
               (if inst.network.edges[e.val].2 = v then (1 : ℝ) else 0)) *
              (staticF z h e - staticG z h e) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst]
          ring
        rw [hlhs, hc]
        cases hconn : isCommConnected inst.network
            inst.network.commodities[h.val].1 inst.network.commodities[h.val].2 with
        | true =>
            simp only [↓reduceIte, EncodedNetwork.toNatNetwork_commSrc,
              EncodedNetwork.toNatNetwork_commDst]
            split_ifs <;> ring
        | false =>
            have hdh0 : d h = 0 := demand_eq_zero_of_not_connected hwf hconn hd
            simp [hdh0]
      · have hno_inc : ∀ e : Fin inst.network.edges.length,
            inst.network.edges[e.val].1 ≠ v ∧ inst.network.edges[e.val].2 ≠ v := fun e => by
          constructor <;> intro heq <;> exact hv (List.mem_flatMap.mpr
            ⟨inst.network.edges[e.val], List.getElem_mem e.isLt, by simp [heq]⟩)
        have hlhs : (∑ e : Fin inst.network.edges.length,
            ((if inst.network.toNatNetwork.edgeSrc e = v then (1 : ℝ) else 0) -
             (if inst.network.toNatNetwork.edgeDst e = v then (1 : ℝ) else 0)) *
            (d h * staticF z h e - d h * staticG z h e)) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            simp [(hno_inc e).1, (hno_inc e).2]
        rw [hlhs]
        by_cases hst : inst.network.commodities[h.val].1 = inst.network.commodities[h.val].2
        · simp [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst, hst]
        · by_cases hvs : inst.network.commodities[h.val].1 = v ∨
              inst.network.commodities[h.val].2 = v
          · have hdisc : isCommConnected inst.network
                inst.network.commodities[h.val].1 inst.network.commodities[h.val].2 = false := by
              rw [Bool.eq_false_iff]
              intro hc
              obtain ⟨P, hP⟩ := (isCommConnected_iff_exists_path inst.network _ _).mp hc
              rcases hvs with hvs | hvt
              · cases P with
                | nil => exact hst ((orientedPathConnects_nil _ _ _).mp hP)
                | cons eb _ =>
                    rcases eb with ⟨e, dir⟩
                    rw [orientedPathConnects_cons] at hP
                    simp only [EncodedNetwork.toNatNetwork_edgeSrc,
                      EncodedNetwork.toNatNetwork_edgeDst] at hP
                    cases dir
                    · exact (hno_inc e).1 (hP.1.trans hvs)
                    · exact (hno_inc e).2 (hP.1.trans hvs)
              · have hrev := orientedPathConnects_reverse inst.network.toNatNetwork hP
                cases hQ : reverseOrientedPath P with
                | nil =>
                    rw [hQ] at hrev
                    exact hst ((orientedPathConnects_nil _ _ _).mp hrev).symm
                | cons eb _ =>
                    rcases eb with ⟨e, dir⟩
                    rw [hQ, orientedPathConnects_cons] at hrev
                    simp only [EncodedNetwork.toNatNetwork_edgeSrc,
                      EncodedNetwork.toNatNetwork_edgeDst] at hrev
                    cases dir
                    · exact (hno_inc e).1 (hrev.1.trans hvt)
                    · exact (hno_inc e).2 (hrev.1.trans hvt)
            have hdh0 : d h = 0 := demand_eq_zero_of_not_connected hwf hdisc hd
            simp [hdh0]
          · push Not at hvs
            simp [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst,
              hvs.1, hvs.2]
  }, fun e => ?_⟩
  rw [RoutingFlow.edgeLoad_eq_sum]
  have haux_full : ∀ a : Fin inst.polytope.numAux,
      (∑ r : Fin inst.polytope.constraints.length,
        (inst.polytope.constraints[r.val].coeffs.getD
          (inst.network.commodities.length + a.val) 0 : ℝ) * staticPi z e r) = 0 := by
    intro a
    by_cases ha : a.val < activeAux inst.polytope inst.network.commodities.length
    · exact haux e ⟨a.val, ha⟩
    · refine Finset.sum_eq_zero fun r _ => ?_
      rw [coeffs_getD_eq_zero_of_ge_activeAux inst.polytope inst.network.commodities.length
        (List.getElem_mem r.isLt) (not_lt.mp ha) a.isLt]
      simp
  calc ∑ h : Fin inst.network.commodities.length, (d h * staticF z h e + d h * staticG z h e)
      = ∑ h : Fin inst.network.commodities.length, d h * (staticF z h e + staticG z h e) :=
        Finset.sum_congr rfl fun h _ => by ring
    _ ≤ ∑ h : Fin inst.network.commodities.length, d h *
          (∑ r : Fin inst.polytope.constraints.length,
            (inst.polytope.constraints[r.val].coeffs.getD h.val 0 : ℝ) * staticPi z e r) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hdem e h) (hd0 h)
    _ = ∑ r : Fin inst.polytope.constraints.length, staticPi z e r *
          (∑ h : Fin inst.network.commodities.length,
            (inst.polytope.constraints[r.val].coeffs.getD h.val 0 : ℝ) * d h) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun h _ => by ring
    _ = ∑ r : Fin inst.polytope.constraints.length, staticPi z e r *
          ((∑ h : Fin inst.network.commodities.length,
              (inst.polytope.constraints[r.val].coeffs.getD h.val 0 : ℝ) * d h) +
           (∑ a : Fin inst.polytope.numAux,
              (inst.polytope.constraints[r.val].coeffs.getD
                (inst.network.commodities.length + a.val) 0 : ℝ) * ψ a)) := by
        have hzero : (∑ r : Fin inst.polytope.constraints.length, staticPi z e r *
            (∑ a : Fin inst.polytope.numAux,
              (inst.polytope.constraints[r.val].coeffs.getD
                (inst.network.commodities.length + a.val) 0 : ℝ) * ψ a)) = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun a _ => ?_
          have h1 : (∑ r : Fin inst.polytope.constraints.length, staticPi z e r *
              ((inst.polytope.constraints[r.val].coeffs.getD
                (inst.network.commodities.length + a.val) 0 : ℝ) * ψ a)) =
              ψ a * (∑ r : Fin inst.polytope.constraints.length,
                (inst.polytope.constraints[r.val].coeffs.getD
                  (inst.network.commodities.length + a.val) 0 : ℝ) * staticPi z e r) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
          rw [h1, haux_full a, mul_zero]
        have hadd : (∑ r : Fin inst.polytope.constraints.length, staticPi z e r *
            ((∑ h : Fin inst.network.commodities.length,
                (inst.polytope.constraints[r.val].coeffs.getD h.val 0 : ℝ) * d h) +
             (∑ a : Fin inst.polytope.numAux,
                (inst.polytope.constraints[r.val].coeffs.getD
                  (inst.network.commodities.length + a.val) 0 : ℝ) * ψ a))) =
            (∑ r : Fin inst.polytope.constraints.length, staticPi z e r *
              (∑ h : Fin inst.network.commodities.length,
                (inst.polytope.constraints[r.val].coeffs.getD h.val 0 : ℝ) * d h)) +
            (∑ r : Fin inst.polytope.constraints.length, staticPi z e r *
              (∑ a : Fin inst.polytope.numAux,
                (inst.polytope.constraints[r.val].coeffs.getD
                  (inst.network.commodities.length + a.val) 0 : ℝ) * ψ a)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => mul_add _ _ _
        rw [hadd, hzero, add_zero]
    _ ≤ ∑ r : Fin inst.polytope.constraints.length,
          (inst.polytope.constraints[r.val].bound : ℝ) * staticPi z e r := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [mul_comm (inst.polytope.constraints[r.val].bound : ℝ)]
        exact mul_le_mul_of_nonneg_left (hψ _ (List.getElem_mem r.isLt)) (hpi_nn e r)
    _ ≤ staticU z e := hcap e

end RobustNetwork

end PaperLib
