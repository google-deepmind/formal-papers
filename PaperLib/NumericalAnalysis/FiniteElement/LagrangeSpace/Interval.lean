module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.LocallyFinite

/-!
# Univariate High-Order Conforming Lagrange Finite Element Spaces

Develops the univariate $P_r$ $C^0$-conforming Lagrange finite element space on a partitioned closed
interval $[a, b]$ under standard Lean axioms: equispaced reference nodes
`FiniteElement.refEquispacedNode`, cardinal Lagrange basis polynomials
`FiniteElement.refLagrangePoly` with Kronecker delta, degree bound, and partition of unity,
partition mesh size `FiniteElement.intervalMeshSize`, conforming piecewise polynomial submodule
`FiniteElement.intervalLagrangeSubmodule`, global nodes `FiniteElement.globalIntervalNode`, global
cardinal basis `FiniteElement.intervalLagrangeBasisFun`, spanning and linear independence theorems,
and the exact dimension identity `FiniteElement.finrank_intervalLagrangeSubmodule`
($\dim V_h^r = r N + 1$).

## References

* Arushi Arushi, Naresh Kumar, *A High-Order Conformal FEM for Multidimensional Nonlinear
  Collisional Breakage Equations: Analysis and Computation*, arXiv:2604.10613 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set TopologicalSpace

namespace FiniteElement

/-! ### Univariate High-Order Conforming Lagrange Space on `[a, b]` -/

section IntervalLagrange

/-- Equispaced reference node `k / r ∈ [0, 1]` (`0` when `r = 0`) for `k : Fin (r + 1)`. -/
def refEquispacedNode (r : ℕ) (k : Fin (r + 1)) : ℝ := (k.val : ℝ) / (r : ℝ)

theorem refEquispacedNode_def (r : ℕ) :
    refEquispacedNode r = fun k : Fin (r + 1) ↦ (k.val : ℝ) / (r : ℝ) := by rfl

@[simp, grind =]
theorem refEquispacedNode_apply (r : ℕ) (k : Fin (r + 1)) :
    refEquispacedNode r k = (k.val : ℝ) / (r : ℝ) := by rfl

/-- Left reference endpoint `refEquispacedNode r 0 = 0`. -/
theorem refEquispacedNode_zero (r : ℕ) : refEquispacedNode r 0 = 0 := by simp

/-- Right reference endpoint `refEquispacedNode r (Fin.last r) = 1` for `1 ≤ r`. -/
theorem refEquispacedNode_last {r : ℕ} (hr : 1 ≤ r) :
    refEquispacedNode r (Fin.last r) = 1 := by
  simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0)]

/-- Strict monotonicity of `refEquispacedNode r` on `Fin (r + 1)`. -/
theorem refEquispacedNode_strictMono (r : ℕ) : StrictMono (refEquispacedNode r) := by
  intro k l hkl
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · omega
  · exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hkl) (Nat.cast_pos.mpr hr)

/-- Injectivity of `refEquispacedNode r` on `Fin (r + 1)`. -/
theorem refEquispacedNode_injective (r : ℕ) : Function.Injective (refEquispacedNode r) :=
  (refEquispacedNode_strictMono r).injective

/-- Every reference node `refEquispacedNode r k` belongs to `[0, 1]`. -/
theorem refEquispacedNode_mem_Icc (r : ℕ) (k : Fin (r + 1)) :
    refEquispacedNode r k ∈ Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    exact ⟨div_nonneg (Nat.cast_nonneg _) hr'.le,
      (div_le_one hr').mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩

/-- Reference cardinal Lagrange basis polynomial of degree `≤ r` at `refEquispacedNode r k`. -/
private def refLagrangePoly (r : ℕ) (k : Fin (r + 1)) : Polynomial ℝ :=
  Lagrange.basis Finset.univ (refEquispacedNode r) k

private theorem refLagrangePoly_def (r : ℕ) (k : Fin (r + 1)) :
    refLagrangePoly r k = Lagrange.basis Finset.univ (refEquispacedNode r) k := by rfl

/-- Kronecker delta property of `refLagrangePoly r k` at `refEquispacedNode r l`. -/
private theorem eval_refLagrangePoly_node (r : ℕ) (k l : Fin (r + 1)) :
    (refLagrangePoly r k).eval (refEquispacedNode r l) = if k = l then 1 else 0 := by
  rw [refLagrangePoly_def]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    exact Lagrange.eval_basis_self (refEquispacedNode_injective r).injOn (Finset.mem_univ k)
  · simp only [hkl, ↓reduceIte]
    exact Lagrange.eval_basis_of_ne hkl (Finset.mem_univ l)

/-- Degree bound `(refLagrangePoly r k).natDegree ≤ r`. -/
private theorem natDegree_refLagrangePoly_le (r : ℕ) (k : Fin (r + 1)) :
    (refLagrangePoly r k).natDegree ≤ r := by
  rw [refLagrangePoly_def, Polynomial.natDegree_le_iff_degree_le,
    Lagrange.degree_basis (refEquispacedNode_injective r).injOn (Finset.mem_univ k)]
  simp

/-- Partition of unity `∑ k, refLagrangePoly r k = 1`. -/
private theorem sum_refLagrangePoly (r : ℕ) : ∑ k : Fin (r + 1), refLagrangePoly r k = 1 := by
  simp_rw [refLagrangePoly_def]
  exact Lagrange.sum_basis (refEquispacedNode_injective r).injOn Finset.univ_nonempty

/-- Maximal subinterval length `max_{i : Fin N} (xNode (i + 1) - xNode i)` for `1 ≤ N`. -/
def intervalMeshSize {N : ℕ} (hN : 1 ≤ N) (xNode : Fin (N + 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i : Fin N ↦ xNode i.succ - xNode i.castSucc

theorem intervalMeshSize_def {N : ℕ} (hN : 1 ≤ N) (xNode : Fin (N + 1) → ℝ) :
    intervalMeshSize hN xNode = Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      fun i : Fin N ↦ xNode i.succ - xNode i.castSucc := by rfl

/-- Every subinterval length `xNode i.succ - xNode i.castSucc` is bounded by `intervalMeshSize`. -/
theorem sub_le_intervalMeshSize {N : ℕ} (hN : 1 ≤ N) (xNode : Fin (N + 1) → ℝ) (i : Fin N) :
    xNode i.succ - xNode i.castSucc ≤ intervalMeshSize hN xNode :=
  Finset.le_sup' (fun j : Fin N ↦ xNode j.succ - xNode j.castSucc) (Finset.mem_univ i)

/-- Strict positivity of `intervalMeshSize` for a strictly increasing partition `xNode`. -/
theorem intervalMeshSize_pos {N : ℕ} (hN : 1 ≤ N) {xNode : Fin (N + 1) → ℝ}
    (hx : StrictMono xNode) : 0 < intervalMeshSize hN xNode :=
  (sub_pos.mpr (hx Fin.castSucc_lt_succ)).trans_le (sub_le_intervalMeshSize hN xNode ⟨0, hN⟩)

/-- Conforming $P_r$ Lagrange finite element submodule of `C(Set.Icc a b, ℝ)` associated with
partition nodes `xNode : Fin (N + 1) → ℝ`. -/
def intervalLagrangeSubmodule (a b : ℝ) {N : ℕ} (xNode : Fin (N + 1) → ℝ) (r : ℕ) :
    Submodule ℝ C(Set.Icc a b, ℝ) where
  carrier := {v | ∀ i : Fin N, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
    ∀ x : Set.Icc a b, x.val ∈ Icc (xNode i.castSucc) (xNode i.succ) → v x = p.eval x.val}
  zero_mem' := fun _ ↦ ⟨0, by simp, fun _ _ ↦ by simp⟩
  add_mem' := fun {u v} hu hv i ↦ by
    obtain ⟨pu, hpu, hueq⟩ := hu i; obtain ⟨pv, hpv, hveq⟩ := hv i
    exact ⟨pu + pv, (pu.natDegree_add_le pv).trans (max_le hpu hpv),
      fun x hx ↦ by simp [hueq x hx, hveq x hx]⟩
  smul_mem' := fun c {v} hv i ↦ by
    obtain ⟨p, hp, hveq⟩ := hv i
    exact ⟨c • p, (Polynomial.natDegree_smul_le c p).trans hp, fun x hx ↦ by simp [hveq x hx]⟩

theorem mem_intervalLagrangeSubmodule_iff {a b : ℝ} {N : ℕ} {xNode : Fin (N + 1) → ℝ} {r : ℕ}
    {v : C(Set.Icc a b, ℝ)} :
    v ∈ intervalLagrangeSubmodule a b xNode r ↔
      ∀ i : Fin N, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
        ∀ x : Set.Icc a b, x.val ∈ Icc (xNode i.castSucc) (xNode i.succ) → v x = p.eval x.val := by
  rfl

/-- Global degree-`r` Lagrange nodal point `j : Fin (r * N + 1)` across `xNode`. -/
def globalIntervalNode {N r : ℕ} (hr : 1 ≤ r) (xNode : Fin (N + 1) → ℝ)
    (j : Fin (r * N + 1)) : ℝ :=
  if hj : j.val < r * N then
    let e : Fin N := ⟨j.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hj)⟩
    xNode e.castSucc + ((j.val % r : ℕ) : ℝ) / (r : ℝ) * (xNode e.succ - xNode e.castSucc)
  else xNode (Fin.last N)

theorem globalIntervalNode_def {N r : ℕ} (hr : 1 ≤ r) (xNode : Fin (N + 1) → ℝ) :
    globalIntervalNode hr xNode = fun j : Fin (r * N + 1) ↦
      if hj : j.val < r * N then
        let e : Fin N := ⟨j.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hj)⟩
        xNode e.castSucc + ((j.val % r : ℕ) : ℝ) / (r : ℝ) * (xNode e.succ - xNode e.castSucc)
      else xNode (Fin.last N) := by rfl

theorem globalIntervalNode_apply {N r : ℕ} (hr : 1 ≤ r) (xNode : Fin (N + 1) → ℝ)
    (j : Fin (r * N + 1)) :
    globalIntervalNode hr xNode j =
      if hj : j.val < r * N then
        let e : Fin N := ⟨j.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hj)⟩
        xNode e.castSucc + ((j.val % r : ℕ) : ℝ) / (r : ℝ) * (xNode e.succ - xNode e.castSucc)
      else xNode (Fin.last N) := by rfl

private def intervalLocalToGlobal {N r : ℕ} (e : Fin N) (k : Fin (r + 1)) : Fin (r * N + 1) :=
  ⟨r * e.val + k.val, by have := e.isLt; have := k.isLt; nlinarith⟩

private lemma globalIntervalNode_localToGlobal {N r : ℕ} (hr : 1 ≤ r) (xNode : Fin (N + 1) → ℝ)
    (e : Fin N) (k : Fin (r + 1)) :
    globalIntervalNode hr xNode (intervalLocalToGlobal e k) =
      xNode e.castSucc + refEquispacedNode r k * (xNode e.succ - xNode e.castSucc) := by
  have hrer : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hkr | hkr
  · have hlt : (intervalLocalToGlobal e k).val < r * N := by
      change r * e.val + k.val < r * N; have := e.isLt; nlinarith
    have hdiv : (r * e.val + k.val) / r = e.val := by
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hkr, add_zero]
    have hmod : (r * e.val + k.val) % r = k.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkr]
    simp only [globalIntervalNode_apply, hlt, ↓reduceDIte]
    have he : (⟨(intervalLocalToGlobal e k).val / r,
        (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hlt)⟩ : Fin N) = e := Fin.ext hdiv
    change xNode _ + (((r * e.val + k.val) % r : ℕ) : ℝ) / (r : ℝ) * (xNode _ - xNode _) = _
    rw [he, hmod, refEquispacedNode_apply]
  · rcases Nat.lt_or_eq_of_le e.isLt with heN | heN
    · have hlt : (intervalLocalToGlobal e k).val < r * N := by
        change r * e.val + k.val < r * N; rw [hkr]; nlinarith
      have hdiv : (r * e.val + k.val) / r = e.val + 1 := by
        rw [hkr, show r * e.val + r = r * (e.val + 1) by ring, Nat.mul_div_right _ hr]
      have hmod : (r * e.val + k.val) % r = 0 := by
        rw [hkr, show r * e.val + r = r * (e.val + 1) by ring, Nat.mul_mod_right]
      simp only [globalIntervalNode_apply, hlt, ↓reduceDIte]
      have he1 : (⟨(intervalLocalToGlobal e k).val / r,
          (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hlt)⟩ : Fin N).castSucc =
            e.succ := Fin.ext hdiv
      change xNode _ + (((r * e.val + k.val) % r : ℕ) : ℝ) / (r : ℝ) * (xNode _ - xNode _) = _
      rw [he1, hmod, refEquispacedNode_apply, hkr, div_self hrer]; simp
    · have hnlt : ¬ (intervalLocalToGlobal e k).val < r * N := by
        change ¬ r * e.val + k.val < r * N; rw [hkr]; nlinarith
      simp only [globalIntervalNode_apply, hnlt, ↓reduceDIte]
      rw [refEquispacedNode_apply, hkr, div_self hrer, one_mul,
        (show e.succ = Fin.last N from Fin.ext heN)]
      ring

private lemma exists_localToGlobal_of_fin {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (j : Fin (r * N + 1)) :
    ∃ (e : Fin N) (k : Fin (r + 1)), intervalLocalToGlobal e k = j := by
  by_cases hj : j.val < r * N
  · exact ⟨⟨j.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hj)⟩,
      ⟨j.val % r, (Nat.mod_lt _ hr).trans (Nat.lt_succ_self r)⟩, Fin.ext (Nat.div_add_mod j.val r)⟩
  · refine ⟨⟨N - 1, by omega⟩, ⟨r, Nat.lt_succ_self r⟩, Fin.ext ?_⟩
    simp only [intervalLocalToGlobal]
    have : r * (N - 1) + r = r * N := by rcases N with _ | N' <;> [omega; simp [Nat.mul_add]]
    omega

/-- `globalIntervalNode hr xNode` is strictly increasing when `xNode` is strictly increasing. -/
theorem globalIntervalNode_strictMono {N r : ℕ} (hr : 1 ≤ r) {xNode : Fin (N + 1) → ℝ}
    (hx : StrictMono xNode) : StrictMono (globalIntervalNode hr xNode) := by
  rw [Fin.strictMono_iff_lt_succ]; intro j
  let e : Fin N := ⟨j.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using j.isLt)⟩
  have hmod : j.val % r < r := Nat.mod_lt _ hr
  let k₀ : Fin (r + 1) := ⟨j.val % r, hmod.trans (Nat.lt_succ_self r)⟩
  let k₁ : Fin (r + 1) := ⟨j.val % r + 1, Nat.succ_lt_succ hmod⟩
  rw [show j.castSucc = intervalLocalToGlobal e k₀ from Fin.ext (Nat.div_add_mod j.val r).symm,
    show j.succ = intervalLocalToGlobal e k₁ from Fin.ext (by
      simp [intervalLocalToGlobal, e, k₁, ← add_assoc, Nat.div_add_mod]),
    globalIntervalNode_localToGlobal, globalIntervalNode_localToGlobal]
  have hpos : 0 < xNode e.succ - xNode e.castSucc := sub_pos.mpr (hx Fin.castSucc_lt_succ)
  have hklt := refEquispacedNode_strictMono r (show k₀ < k₁ from Nat.lt_succ_self _)
  nlinarith

/-- Injectivity of `globalIntervalNode hr xNode` for strictly increasing `xNode`. -/
theorem globalIntervalNode_injective {N r : ℕ} (hr : 1 ≤ r) {xNode : Fin (N + 1) → ℝ}
    (hx : StrictMono xNode) : Function.Injective (globalIntervalNode hr xNode) :=
  (globalIntervalNode_strictMono hr hx).injective

/-- Every `globalIntervalNode` lies in `[a, b]` when `xNode` is strictly increasing from `a` to
`b`. -/
theorem globalIntervalNode_mem_Icc {a b : ℝ} {N r : ℕ} (hr : 1 ≤ r) {xNode : Fin (N + 1) → ℝ}
    (hx : StrictMono xNode) (hx0 : xNode 0 = a) (hxN : xNode (Fin.last N) = b)
    (j : Fin (r * N + 1)) : globalIntervalNode hr xNode j ∈ Icc a b := by
  have h0 : globalIntervalNode hr xNode 0 = a := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [globalIntervalNode_apply, hx0]
    · simp [globalIntervalNode_apply, Nat.mul_pos hr hN, hx0]
  have hlast : globalIntervalNode hr xNode (Fin.last (r * N)) = b := by
    simp [globalIntervalNode_apply, hxN]
  exact ⟨h0 ▸ (globalIntervalNode_strictMono hr hx).monotone (Fin.zero_le j),
    hlast ▸ (globalIntervalNode_strictMono hr hx).monotone (Fin.le_last j)⟩

private def subintervalLocalPoly {N r : ℕ} (xNode : Fin (N + 1) → ℝ)
    (y : Fin (r * N + 1) → ℝ) (e : Fin N) : Polynomial ℝ :=
  ∑ k : Fin (r + 1), Polynomial.C (y (intervalLocalToGlobal e k)) *
    (refLagrangePoly r k).comp (Polynomial.C ((xNode e.succ - xNode e.castSucc)⁻¹) *
      (Polynomial.X - Polynomial.C (xNode e.castSucc)))

private lemma natDegree_subintervalLocalPoly_le {N r : ℕ} (xNode : Fin (N + 1) → ℝ)
    (y : Fin (r * N + 1) → ℝ) (e : Fin N) : (subintervalLocalPoly xNode y e).natDegree ≤ r := by
  let q : Polynomial ℝ := Polynomial.C ((xNode e.succ - xNode e.castSucc)⁻¹) *
    (Polynomial.X - Polynomial.C (xNode e.castSucc))
  have hsub : (Polynomial.X - Polynomial.C (xNode e.castSucc)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have haff : q.natDegree ≤ 1 := by
    have hmul := Polynomial.natDegree_mul_le
      (p := Polynomial.C ((xNode e.succ - xNode e.castSucc)⁻¹))
      (q := Polynomial.X - Polynomial.C (xNode e.castSucc))
    have hC : (Polynomial.C ((xNode e.succ - xNode e.castSucc)⁻¹)).natDegree = 0 :=
      Polynomial.natDegree_C _
    change q.natDegree ≤ _ at hmul
    omega
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  calc (Polynomial.C (y (intervalLocalToGlobal e k)) * (refLagrangePoly r k).comp q).natDegree
    _ ≤ ((refLagrangePoly r k).comp q).natDegree := by
        simpa using Polynomial.natDegree_mul_le (p := Polynomial.C (y (intervalLocalToGlobal e k)))
          (q := (refLagrangePoly r k).comp q)
    _ ≤ (refLagrangePoly r k).natDegree * 1 :=
        Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff)
    _ ≤ r := by simpa using natDegree_refLagrangePoly_le r k

private lemma eval_subintervalLocalPoly_localNode {N r : ℕ} {xNode : Fin (N + 1) → ℝ}
    (hx : StrictMono xNode) (y : Fin (r * N + 1) → ℝ) (e : Fin N) (l : Fin (r + 1)) :
    (subintervalLocalPoly xNode y e).eval
      (xNode e.castSucc + refEquispacedNode r l * (xNode e.succ - xNode e.castSucc)) =
      y (intervalLocalToGlobal e l) := by
  have hne : xNode e.succ - xNode e.castSucc ≠ 0 := (sub_pos.mpr (hx Fin.castSucc_lt_succ)).ne'
  have harg : (Polynomial.C ((xNode e.succ - xNode e.castSucc)⁻¹) *
      (Polynomial.X - Polynomial.C (xNode e.castSucc))).eval
        (xNode e.castSucc + refEquispacedNode r l * (xNode e.succ - xNode e.castSucc)) =
      refEquispacedNode r l := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      add_sub_cancel_left]; field_simp [hne]
  change Polynomial.evalRingHom _ (subintervalLocalPoly xNode y e) = _
  rw [subintervalLocalPoly, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, harg, eval_refLagrangePoly_node, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma iUnion_subintervals_eq_univ {a b : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {xNode : Fin (N + 1) → ℝ} (hx : StrictMono xNode) (hx0 : xNode 0 = a)
    (hxN : xNode (Fin.last N) = b) :
    (⋃ e : Fin N, {x : Set.Icc a b | x.val ∈ Icc (xNode e.castSucc) (xNode e.succ)}) = univ := by
  ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun m ↦ xNode m ≤ x.val
  have h0S : (0 : Fin (N + 1)) ∈ S := by simp [S, hx0, x.property.1]
  let m := S.max' ⟨0, h0S⟩
  have hm_le : xNode m ≤ x.val := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  by_cases hmN : m = Fin.last N
  · have hxEq : x.val = xNode (Fin.last N) := le_antisymm (hxN ▸ x.property.2) (hmN ▸ hm_le)
    let e : Fin N := ⟨N - 1, by omega⟩
    have he : e.succ = Fin.last N := Fin.ext (by simp [e]; omega)
    exact ⟨e, hxEq ▸ he ▸ hx.monotone Fin.castSucc_lt_succ.le, hxEq ▸ he ▸ le_rfl⟩
  · let e : Fin N := ⟨m.val, lt_of_le_of_ne (Fin.le_last m) fun h ↦ hmN (Fin.ext h)⟩
    refine ⟨e, (show e.castSucc = m from Fin.ext rfl) ▸ hm_le, ?_⟩
    by_contra hgt; push Not at hgt
    have : m.val + 1 ≤ m.val :=
      Finset.le_max' S e.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
    omega

private lemma subintervalLocalPoly_agree_on_inter {N r : ℕ} (hr : 1 ≤ r)
    {xNode : Fin (N + 1) → ℝ} (hx : StrictMono xNode) (y : Fin (r * N + 1) → ℝ)
    (e₁ e₂ : Fin N) {t : ℝ}
    (ht₁ : t ∈ Icc (xNode e₁.castSucc) (xNode e₁.succ))
    (ht₂ : t ∈ Icc (xNode e₂.castSucc) (xNode e₂.succ)) :
    (subintervalLocalPoly xNode y e₁).eval t = (subintervalLocalPoly xNode y e₂).eval t := by
  have key : ∀ {i j : Fin N}, i < j →
      t ∈ Icc (xNode i.castSucc) (xNode i.succ) → t ∈ Icc (xNode j.castSucc) (xNode j.succ) →
      (subintervalLocalPoly xNode y i).eval t = (subintervalLocalPoly xNode y j).eval t := by
    intro i j hij hi hj
    have hle : xNode i.succ ≤ xNode j.castSucc := hx.monotone hij
    have ht1 : t = xNode i.succ := le_antisymm hi.2 (hle.trans hj.1)
    have ht2 : t = xNode j.castSucc := le_antisymm (hi.2.trans hle) hj.1
    have hi_val : i.val + 1 = j.val := congrArg Fin.val (hx.injective (ht1.symm.trans ht2))
    have ht1' : t = xNode i.castSucc +
        refEquispacedNode r (Fin.last r) * (xNode i.succ - xNode i.castSucc) := by
      rw [refEquispacedNode_last hr, one_mul, add_sub_cancel, ht1]
    have ht2' : t = xNode j.castSucc +
        refEquispacedNode r 0 * (xNode j.succ - xNode j.castSucc) := by
      rw [refEquispacedNode_zero, zero_mul, add_zero, ht2]
    have hlg : intervalLocalToGlobal (r := r) i (Fin.last r) = intervalLocalToGlobal j 0 := by
      apply Fin.ext
      simp only [intervalLocalToGlobal, Fin.val_last, Fin.val_zero, add_zero, ← hi_val]; ring
    calc (subintervalLocalPoly xNode y i).eval t
      _ = y (intervalLocalToGlobal i (Fin.last r)) := by
          conv_lhs => rw [ht1']
          exact eval_subintervalLocalPoly_localNode hx y i (Fin.last r)
      _ = y (intervalLocalToGlobal j 0) := by rw [hlg]
      _ = (subintervalLocalPoly xNode y j).eval t := by
          symm; conv_lhs => rw [ht2']
          exact eval_subintervalLocalPoly_localNode hx y j 0
  rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
  · exact key hlt ht₁ ht₂
  · rfl
  · exact (key hgt ht₂ ht₁).symm

private def intervalGlobalInterp {a b : ℝ} {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (xNode : Fin (N + 1) → ℝ) (hxMono : StrictMono xNode)
    (hx0 : xNode 0 = a) (hxN : xNode (Fin.last N) = b)
    (y : Fin (r * N + 1) → ℝ) : C(Set.Icc a b, ℝ) :=
  let S : Fin N → Set (Set.Icc a b) :=
    fun e ↦ {x : Set.Icc a b | x.val ∈ Icc (xNode e.castSucc) (xNode e.succ)}
  let f : ∀ e : Fin N, S e → ℝ := fun e x ↦ (subintervalLocalPoly xNode y e).eval x.val.val
  have hf : ∀ (e₁ e₂ : Fin N) (x : Set.Icc a b) (h₁ : x ∈ S e₁) (h₂ : x ∈ S e₂),
      f e₁ ⟨x, h₁⟩ = f e₂ ⟨x, h₂⟩ :=
    fun e₁ e₂ _ h₁ h₂ ↦ subintervalLocalPoly_agree_on_inter hr hxMono y e₁ e₂ h₁ h₂
  have hcov : ⋃ e : Fin N, S e = univ := iUnion_subintervals_eq_univ hN hxMono hx0 hxN
  { toFun := Set.liftCover S f hf hcov
    continuous_toFun := by
      refine (locallyFinite_of_finite S).continuous hcov
        (fun e ↦ isClosed_Icc.preimage continuous_subtypeVal) fun e ↦ ?_
      refine (((subintervalLocalPoly xNode y e).continuous.comp
        continuous_subtypeVal).continuousOn).congr fun x hx ↦ ?_
      exact Set.liftCover_of_mem (S := S) hx }

private lemma intervalGlobalInterp_apply_of_mem {a b : ℝ} {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (xNode : Fin (N + 1) → ℝ) (hxMono : StrictMono xNode)
    (hx0 : xNode 0 = a) (hxN : xNode (Fin.last N) = b)
    (y : Fin (r * N + 1) → ℝ) (e : Fin N) {x : Set.Icc a b}
    (hx : x.val ∈ Icc (xNode e.castSucc) (xNode e.succ)) :
    intervalGlobalInterp hN hr xNode hxMono hx0 hxN y x =
      (subintervalLocalPoly xNode y e).eval x.val := by
  dsimp only [intervalGlobalInterp, ContinuousMap.coe_mk]
  exact Set.liftCover_of_mem (S := fun e : Fin N ↦
    {z : Set.Icc a b | z.val ∈ Icc (xNode e.castSucc) (xNode e.succ)}) (i := e) hx

/-- Global cardinal Lagrange basis function `φ_i ∈ C(Set.Icc a b, ℝ)` for `i : Fin (r * N + 1)`. -/
def intervalLagrangeBasisFun {a b : ℝ} {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (xNode : Fin (N + 1) → ℝ) (hxMono : StrictMono xNode)
    (hx0 : xNode 0 = a) (hxN : xNode (Fin.last N) = b)
    (i : Fin (r * N + 1)) : C(Set.Icc a b, ℝ) :=
  intervalGlobalInterp hN hr xNode hxMono hx0 hxN (Pi.single i 1)

/-- Each `intervalLagrangeBasisFun` belongs to `intervalLagrangeSubmodule a b xNode r`. -/
theorem intervalLagrangeBasisFun_mem {a b : ℝ} {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (xNode : Fin (N + 1) → ℝ) (hxMono : StrictMono xNode)
    (hx0 : xNode 0 = a) (hxN : xNode (Fin.last N) = b) (i : Fin (r * N + 1)) :
    intervalLagrangeBasisFun hN hr xNode hxMono hx0 hxN i ∈
      intervalLagrangeSubmodule a b xNode r := fun e ↦
  ⟨subintervalLocalPoly xNode (Pi.single i 1) e,
    natDegree_subintervalLocalPoly_le xNode (Pi.single i 1) e,
    fun _ hx ↦ intervalGlobalInterp_apply_of_mem hN hr xNode hxMono hx0 hxN (Pi.single i 1) e hx⟩

/-- Global Kronecker delta identity for `intervalLagrangeBasisFun` at `globalIntervalNode`. -/
theorem intervalLagrangeBasisFun_node {a b : ℝ} {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (xNode : Fin (N + 1) → ℝ) (hxMono : StrictMono xNode)
    (hx0 : xNode 0 = a) (hxN : xNode (Fin.last N) = b) (i j : Fin (r * N + 1)) :
    intervalLagrangeBasisFun hN hr xNode hxMono hx0 hxN i
      ⟨globalIntervalNode hr xNode j, globalIntervalNode_mem_Icc hr hxMono hx0 hxN j⟩ =
      if i = j then 1 else 0 := by
  obtain ⟨e, l, rfl⟩ := exists_localToGlobal_of_fin hN hr j
  have hmem : globalIntervalNode hr xNode (intervalLocalToGlobal e l) ∈
      Icc (xNode e.castSucc) (xNode e.succ) := by
    rw [globalIntervalNode_localToGlobal]
    have hpos : 0 ≤ xNode e.succ - xNode e.castSucc :=
      sub_nonneg.mpr (hxMono.monotone Fin.castSucc_lt_succ.le)
    obtain ⟨h0, h1⟩ := refEquispacedNode_mem_Icc r l; exact ⟨by nlinarith, by nlinarith⟩
  rw [intervalLagrangeBasisFun,
    intervalGlobalInterp_apply_of_mem hN hr xNode hxMono hx0 hxN _ e hmem]
  simp only [globalIntervalNode_localToGlobal, eval_subintervalLocalPoly_localNode hxMono]
  by_cases hij : i = intervalLocalToGlobal e l
  · subst hij; simp
  · simp [hij]

/-- Linear independence of the global 1D Lagrange basis functions. -/
theorem linearIndependent_intervalLagrangeBasisFun {a b : ℝ} {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (xNode : Fin (N + 1) → ℝ) (hxMono : StrictMono xNode)
    (hx0 : xNode 0 = a) (hxN : xNode (Fin.last N) = b) :
    LinearIndependent ℝ (intervalLagrangeBasisFun hN hr xNode hxMono hx0 hxN) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have heval := DFunLike.congr_fun hc
    ⟨globalIntervalNode hr xNode j, globalIntervalNode_mem_Icc hr hxMono hx0 hxN j⟩
  simp only [FunLike.coe_sum, FunLike.coe_smul, zero_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    intervalLagrangeBasisFun_node hN hr xNode hxMono hx0 hxN] at heval
  simpa using heval

/-- The global 1D Lagrange basis functions span `intervalLagrangeSubmodule a b xNode r`. -/
theorem span_intervalLagrangeBasisFun {a b : ℝ} {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (xNode : Fin (N + 1) → ℝ) (hxMono : StrictMono xNode)
    (hx0 : xNode 0 = a) (hxN : xNode (Fin.last N) = b) :
    Submodule.span ℝ (Set.range (intervalLagrangeBasisFun hN hr xNode hxMono hx0 hxN)) =
      intervalLagrangeSubmodule a b xNode r := by
  classical
  refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
  · rintro _ ⟨i, rfl⟩; exact intervalLagrangeBasisFun_mem hN hr xNode hxMono hx0 hxN i
  · let z : Fin (r * N + 1) → Set.Icc a b := fun i ↦
      ⟨globalIntervalNode hr xNode i, globalIntervalNode_mem_Icc hr hxMono hx0 hxN i⟩
    let w : C(Set.Icc a b, ℝ) :=
      ∑ i : Fin (r * N + 1), v (z i) • intervalLagrangeBasisFun hN hr xNode hxMono hx0 hxN i
    have hw_span : w ∈ Submodule.span ℝ
        (Set.range (intervalLagrangeBasisFun hN hr xNode hxMono hx0 hxN)) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hw_sub : w ∈ intervalLagrangeSubmodule a b xNode r :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (intervalLagrangeBasisFun_mem hN hr xNode hxMono hx0 hxN i)
    have hw_nodes : ∀ j : Fin (r * N + 1), w (z j) = v (z j) := fun j ↦ by
      simp only [w, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, z,
        intervalLagrangeBasisFun_node hN hr xNode hxMono hx0 hxN, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    suffices hvw : v = w by rwa [hvw]
    ext x
    obtain ⟨e, hxe⟩ := mem_iUnion.mp
      (Set.eq_univ_iff_forall.mp (iUnion_subintervals_eq_univ hN hxMono hx0 hxN) x)
    obtain ⟨pv, hpv, hveq⟩ := hv e; obtain ⟨pw, hpw, hweq⟩ := hw_sub e
    have hd_deg : (pv - pw).natDegree ≤ r := (pv.natDegree_sub_le pw).trans (max_le hpv hpw)
    let pts : Finset ℝ := Finset.univ.image fun k : Fin (r + 1) ↦
      xNode e.castSucc + refEquispacedNode r k * (xNode e.succ - xNode e.castSucc)
    have hinj : Function.Injective (fun k : Fin (r + 1) ↦
        xNode e.castSucc + refEquispacedNode r k * (xNode e.succ - xNode e.castSucc)) := by
      intro k₁ k₂ h
      exact refEquispacedNode_injective r
        (mul_right_cancel₀ (sub_pos.mpr (hxMono Fin.castSucc_lt_succ)).ne' (add_left_cancel h))
    have hcard : pts.card = r + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hd_roots : ∀ t ∈ pts, (pv - pw).eval t = 0 := by
      intro t ht; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      have ht_sub : (z (intervalLocalToGlobal e k)).val ∈
          Icc (xNode e.castSucc) (xNode e.succ) := by
        change globalIntervalNode hr xNode (intervalLocalToGlobal e k) ∈ _
        rw [globalIntervalNode_localToGlobal]
        have hpos : 0 ≤ xNode e.succ - xNode e.castSucc :=
          sub_nonneg.mpr (hxMono.monotone Fin.castSucc_lt_succ.le)
        obtain ⟨h0, h1⟩ := refEquispacedNode_mem_Icc r k; exact ⟨by nlinarith, by nlinarith⟩
      have hv_k := hveq (z (intervalLocalToGlobal e k)) ht_sub
      have hw_k := hweq (z (intervalLocalToGlobal e k)) ht_sub
      have hvw_k := hw_nodes (intervalLocalToGlobal e k)
      rw [Polynomial.eval_sub, ← globalIntervalNode_localToGlobal hr xNode e k]
      change pv.eval (z (intervalLocalToGlobal e k)).val -
        pw.eval (z (intervalLocalToGlobal e k)).val = 0
      linarith
    have hd_zero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (pv - pw) pts
      hd_roots (by omega)
    have hpeq : pv.eval x.val = pw.eval x.val :=
      sub_eq_zero.mp (by rw [← Polynomial.eval_sub, hd_zero, Polynomial.eval_zero])
    rw [hveq x hxe, hweq x hxe, hpeq]

/-- Exact dimension formula `finrank ℝ (intervalLagrangeSubmodule a b xNode r) = r * N + 1`. -/
theorem finrank_intervalLagrangeSubmodule {a b : ℝ} {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (xNode : Fin (N + 1) → ℝ) (hxMono : StrictMono xNode)
    (hx0 : xNode 0 = a) (hxN : xNode (Fin.last N) = b) :
    Module.finrank ℝ (intervalLagrangeSubmodule a b xNode r) = r * N + 1 := by
  rw [← span_intervalLagrangeBasisFun hN hr xNode hxMono hx0 hxN,
    finrank_span_eq_card (linearIndependent_intervalLagrangeBasisFun hN hr xNode hxMono hx0 hxN),
    Fintype.card_fin]

end IntervalLagrange

end FiniteElement

end
