/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Discrete Maximum Principle, Voltage Oscillation Bounds, Resistance Metric, and Eigenbases

Componentwise maximum principles for equilibrium potentials, total-variation voltage oscillation
bounds for balanced current injections, effective-resistance triangle inequalities and shortest-path
distance upper bounds, and orthonormal-eigenbasis formulas for Hermitian pseudoinverses and
Moore–Penrose effective resistances.

## Main declarations

- **Discrete maximum principle on reachable components**:
  `ElectricalNetwork.ResistorNetwork.IsUnitPotential.neg`,
  `ElectricalNetwork.ResistorNetwork.IsUnitPotential.le_of_reachable`,
  `ElectricalNetwork.ResistorNetwork.IsUnitPotential.le_and_ge_of_reachable`,
  `ElectricalNetwork.ResistorNetwork.IsUnitPotential.le_and_ge_of_connected`.
- **Voltage oscillation bound**:
  `ElectricalNetwork.ResistorNetwork.abs_hermitianPseudoInverse_mulVec_sub_le`,
  `ElectricalNetwork.ResistorNetwork.abs_sub_le_of_netCurrent_eq`.
- **Resistance metric triangle inequalities and graph distance upper bounds**:
  `ElectricalNetwork.ResistorNetwork.effectiveResistance_triangle`,
  `ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_triangle`,
  `ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_sqrt_triangle`,
  `SimpleGraph.effectiveResistance_adj_le`,
  `SimpleGraph.effectiveResistance_adj_le_of_pos`,
  `SimpleGraph.effectiveResistance_le_walk_length`,
  `SimpleGraph.effectiveResistance_le_dist`,
  `SimpleGraph.effectiveResistance_le_mul_dist`.
- **Orthonormal eigenbasis pseudoinverse and resistance diagonalization**:
  `Matrix.IsHermitian.hermitianPseudoInverse_eq_of_orthonormalBasis`,
  `Matrix.IsHermitian.hermitianPseudoInverse_mulVec_eq_of_orthonormalBasis`,
  `Matrix.IsHermitian.dotProduct_hermitianPseudoInverse_mulVec_eq_of_orthonormalBasis`,
  `ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_eq_of_orthonormalBasis`,
  `ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_orthonormalBasis`.
- **Nontrivial witnesses**:
  `ElectricalNetwork.exists_voltage_bound_path_fin_three_witness`,
  `ElectricalNetwork.exists_effectiveResistance_triangle_fin_three_witness`,
  `ElectricalNetwork.exists_orthonormalBasis_mpEffectiveResistance_fin_two_witness`.

## References

* Dean Kraizberg, *Dynamic Averaging on Regular Graphs*, arXiv:2607.00966 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace ElectricalNetwork

namespace ResistorNetwork

/-! ### 1. Discrete Maximum Principle on Reachable Components -/

section MaximumPrinciple

variable {V : Type*} [Fintype V]

/-- Negating a unit `s`-to-`t` equilibrium potential produces a unit `t`-to-`s` equilibrium
potential. -/
theorem IsUnitPotential.neg {N : ResistorNetwork V} {s t : V} {φ : V → ℝ}
    (hφ : N.IsUnitPotential s t φ) : N.IsUnitPotential t s (-φ) := fun x ↦ by
  have hlin := congrFun (N.laplacianLin.map_neg φ) x
  simp only [laplacianLin_apply, Pi.neg_apply] at hlin
  change N.netCurrent (-φ) x = unitDemand t s x
  rw [hlin, hφ x, unitDemand_def, unitDemand_def]
  ring

omit [Fintype V] in
private lemma exists_adj_notMem_mem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (w : G.Walk a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ y z : V, G.Adj y z ∧ y ∉ S ∧ z ∈ S := by
  induction w with
  | nil => exact absurd hb ha
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ⟨u, v, hadj, ha, hv⟩
    · exact ih hv hb

/-- **Upper discrete maximum principle** on the reachable component of `s`: if `φ` is a unit
`s`-to-`t` equilibrium potential, then `φ x ≤ φ s` for every `x` reachable from `s`. -/
theorem IsUnitPotential.le_of_reachable {N : ResistorNetwork V} {s t : V} {φ : V → ℝ}
    (hφ : N.IsUnitPotential s t φ) {x : V} (hsx : N.supportGraph.Reachable s x) :
    φ x ≤ φ s := by
  classical
  let C : Finset V := Finset.univ.filter fun y ↦ N.supportGraph.Reachable s y
  have hsC : s ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ s, SimpleGraph.Reachable.rfl⟩
  have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsx⟩
  obtain ⟨x₀, hx₀C, hx₀max⟩ := Finset.exists_max_image C φ ⟨s, hsC⟩
  by_contra! hlt
  have hM_lt : φ s < φ x₀ := lt_of_lt_of_le hlt (hx₀max x hxC)
  set M : ℝ := φ x₀
  let S : Set V := {y : V | N.supportGraph.Reachable s y ∧ φ y = M}
  have hs_not : s ∉ S := fun ⟨_, h⟩ ↦ hM_lt.ne h
  have hx₀_mem : x₀ ∈ S := ⟨(Finset.mem_filter.mp hx₀C).2, rfl⟩
  obtain ⟨w⟩ := (Finset.mem_filter.mp hx₀C).2
  obtain ⟨y, z, hyz, hyS, hzS⟩ := exists_adj_notMem_mem_of_walk w hs_not hx₀_mem
  have hy_reach : N.supportGraph.Reachable s y := hzS.1.trans (SimpleGraph.Adj.reachable hyz.symm)
  have hyC : y ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_reach⟩
  have hy_lt : φ y < M := lt_of_le_of_ne (hx₀max y hyC) fun h ↦ hyS ⟨hy_reach, h⟩
  have hz_ne_s : z ≠ s := fun h ↦ hs_not (h ▸ hzS)
  have hterm_nonneg : ∀ u ∈ Finset.univ, 0 ≤ N.conductance z u * (φ z - φ u) := fun u _ ↦ by
    by_cases hsu : N.supportGraph.Reachable s u
    · exact mul_nonneg (N.conductance_nonneg z u)
        (sub_nonneg.mpr (hzS.2.symm ▸ hx₀max u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsu⟩)))
    · have hc0 : N.conductance z u = 0 := by
        by_contra hcne
        have hpos : 0 < N.conductance z u :=
          lt_of_le_of_ne (N.conductance_nonneg z u) (Ne.symm hcne)
        exact hsu (hzS.1.trans (SimpleGraph.Adj.reachable hpos))
      rw [hc0, zero_mul]
  have hy_pos : 0 < N.conductance z y * (φ z - φ y) := by
    have hcond : 0 < N.conductance z y := (N.supportGraph_adj z y).mp hyz.symm
    have hdiff : 0 < φ z - φ y := by linarith [hzS.2]
    exact mul_pos hcond hdiff
  have hnet_pos : 0 < N.netCurrent φ z := by
    rw [netCurrent_apply]
    exact Finset.sum_pos' hterm_nonneg ⟨y, Finset.mem_univ y, hy_pos⟩
  have hnet_nonpos : N.netCurrent φ z ≤ 0 := by
    rw [hφ z, unitDemand_def]
    simp only [hz_ne_s, ↓reduceIte, zero_sub, neg_nonpos]
    split_ifs <;> norm_num
  linarith

/-- **Discrete maximum principle on a reachable component**: if `φ` is a unit `s`-to-`t`
equilibrium potential and `s` reaches `t` and `x`, then `φ t ≤ φ x ≤ φ s`. -/
theorem IsUnitPotential.le_and_ge_of_reachable {N : ResistorNetwork V} {s t : V} {φ : V → ℝ}
    (hφ : N.IsUnitPotential s t φ) (hst : N.supportGraph.Reachable s t)
    {x : V} (hsx : N.supportGraph.Reachable s x) : φ t ≤ φ x ∧ φ x ≤ φ s := by
  refine ⟨?_, hφ.le_of_reachable hsx⟩
  have htx : N.supportGraph.Reachable t x := hst.symm.trans hsx
  have hneg := hφ.neg.le_of_reachable htx
  simp only [Pi.neg_apply, neg_le_neg_iff] at hneg
  exact hneg

/-- **Global discrete maximum principle on connected networks**: for a connected network `N` and
a unit `s`-to-`t` equilibrium potential `φ`, every vertex satisfies `φ t ≤ φ x ≤ φ s`. -/
theorem IsUnitPotential.le_and_ge_of_connected {N : ResistorNetwork V} (hconn : N.Connected)
    {s t : V} {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) (x : V) :
    φ t ≤ φ x ∧ φ x ≤ φ s :=
  hφ.le_and_ge_of_reachable (hconn.preconnected s t) (hconn.preconnected s x)

end MaximumPrinciple

/-! ### 2. Voltage Oscillation Bound for Balanced Injections -/

section VoltageOscillation

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dotProduct_hermitianPseudoInverse_mulVec_comm (N : ResistorNetwork V)
    (x y : V → ℝ) :
    x ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec y =
      N.laplacianMatrix.hermitianPseudoInverse.mulVec x ⬝ᵥ y := by
  set P := N.laplacianMatrix.hermitianPseudoInverse
  have hPsymm : ∀ i j : V, P i j = P j i := fun i j ↦ by
    have hH := Matrix.isHermitian_hermitianPseudoInverse N.laplacianMatrix
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq i) j).symm
  calc x ⬝ᵥ P.mulVec y
      = ∑ i : V, x i * ∑ j : V, P i j * y j := rfl
    _ = ∑ i : V, ∑ j : V, x i * (P i j * y j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : V, ∑ i : V, P j i * x i * y j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hPsymm j i]
        ring
    _ = ∑ j : V, (∑ i : V, P j i * x i) * y j :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = P.mulVec x ⬝ᵥ y := rfl

/-- **Voltage oscillation bound**: for a connected resistor network `N`, a balanced current
injection `θ : V → ℝ` (`∑ i, θ i = 0`), and any vertices `u, v : V`, the potential difference
`ψ u - ψ v` of `ψ := L_N⁺ θ` satisfies `|ψ u - ψ v| ≤ ((∑ i, |θ i|) / 2) * R_eff(N; u, v)`. -/
theorem abs_hermitianPseudoInverse_mulVec_sub_le {N : ResistorNetwork V} (hconn : N.Connected)
    {θ : V → ℝ} (hθ : ∑ i : V, θ i = 0) (u v : V) :
    |N.laplacianMatrix.hermitianPseudoInverse.mulVec θ u -
        N.laplacianMatrix.hermitianPseudoInverse.mulVec θ v| ≤
      ((∑ i : V, |θ i|) / 2) * N.effectiveResistance u v := by
  set ψ := N.laplacianMatrix.hermitianPseudoInverse.mulVec θ
  set g := N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand u v)
  have hg : N.IsUnitPotential u v g :=
    isUnitPotential_hermitianPseudoInverse_mulVec (hconn.preconnected u v)
  have hbounds : ∀ i : V, g v ≤ g i ∧ g i ≤ g u := hg.le_and_ge_of_connected hconn
  have hReff : N.effectiveResistance u v = g u - g v :=
    effectiveResistance_eq_of_isUnitPotential hg
  have hpair : ψ u - ψ v = g ⬝ᵥ θ := by
    rw [← sum_mul_unitDemand ψ u v]
    have hdot : ∑ x : V, ψ x * unitDemand u v x = ψ ⬝ᵥ unitDemand u v := rfl
    rw [hdot, ← dotProduct_hermitianPseudoInverse_mulVec_comm N θ (unitDemand u v),
      dotProduct_comm]
  let θp : V → ℝ := fun i ↦ max (θ i) 0
  let θm : V → ℝ := fun i ↦ max (-θ i) 0
  have hθp_nonneg : ∀ i, 0 ≤ θp i := fun i ↦ le_max_right _ _
  have hθm_nonneg : ∀ i, 0 ≤ θm i := fun i ↦ le_max_right _ _
  have hsplit : ∀ i, θ i = θp i - θm i := fun i ↦ by
    rcases le_total 0 (θ i) with hi | hi <;> simp [θp, θm, hi]
  have habs_split : ∀ i, |θ i| = θp i + θm i := fun i ↦ by
    rcases le_total 0 (θ i) with hi | hi
    · rw [abs_of_nonneg hi]; simp [θp, θm, hi]
    · rw [abs_of_nonpos hi]; simp [θp, θm, hi]
  have hsum_eq : ∑ i : V, θp i = ∑ i : V, θm i := by
    have h0 : ∑ i : V, (θp i - θm i) = 0 := by simpa only [← hsplit] using hθ
    rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
    exact h0
  have hsum_pm : ∑ i : V, θp i = (∑ i : V, |θ i|) / 2 := by
    have h1 : ∑ i : V, |θ i| = ∑ i : V, (θp i + θm i) :=
      Finset.sum_congr rfl fun i _ ↦ habs_split i
    rw [Finset.sum_add_distrib, ← hsum_eq] at h1
    linarith
  have hsum_mp : ∑ i : V, θm i = (∑ i : V, |θ i|) / 2 := hsum_eq.symm.trans hsum_pm
  have hdot_split : g ⬝ᵥ θ = (∑ i : V, g i * θp i) - ∑ i : V, g i * θm i := by
    simp only [dotProduct, hsplit, mul_sub, Finset.sum_sub_distrib]
  have hp_le : ∑ i : V, g i * θp i ≤ g u * ∑ i : V, θp i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hbounds i).2 (hθp_nonneg i)
  have hp_ge : g v * ∑ i : V, θp i ≤ ∑ i : V, g i * θp i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hbounds i).1 (hθp_nonneg i)
  have hm_le : ∑ i : V, g i * θm i ≤ g u * ∑ i : V, θm i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hbounds i).2 (hθm_nonneg i)
  have hm_ge : g v * ∑ i : V, θm i ≤ ∑ i : V, g i * θm i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hbounds i).1 (hθm_nonneg i)
  rw [hsum_pm] at hp_le hp_ge
  rw [hsum_mp] at hm_le hm_ge
  rw [hpair, hReff, abs_le]
  constructor <;> linarith

omit [DecidableEq V] in
/-- **Voltage oscillation bound for arbitrary solutions** of Poisson's equation `L_N ψ = θ` on a
connected network `N`. -/
theorem abs_sub_le_of_netCurrent_eq {N : ResistorNetwork V} (hconn : N.Connected)
    {ψ θ : V → ℝ} (hψ : ∀ i, N.netCurrent ψ i = θ i) (u v : V) :
    |ψ u - ψ v| ≤ ((∑ i : V, |θ i|) / 2) * N.effectiveResistance u v := by
  classical
  have hθ : ∑ i : V, θ i = 0 := by
    simp_rw [← hψ]
    exact N.sum_netCurrent_eq_zero ψ
  set φ := N.laplacianMatrix.hermitianPseudoInverse.mulVec θ
  have hLφ : N.laplacianMatrix.mulVec φ = θ := by
    have hLψ : N.laplacianMatrix.mulVec ψ = θ := by
      rw [laplacianMatrix_mulVec_eq_netCurrent]
      exact funext hψ
    calc N.laplacianMatrix.mulVec φ
        = N.laplacianMatrix.mulVec (N.laplacianMatrix.hermitianPseudoInverse.mulVec
            (N.laplacianMatrix.mulVec ψ)) := by rw [hLψ]
      _ = (N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse *
            N.laplacianMatrix).mulVec ψ := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = θ := by rw [Matrix.mul_hermitianPseudoInverse_mul N.isHermitian_laplacianMatrix, hLψ]
  have hdiff : N.laplacianMatrix.mulVec (ψ - φ) = 0 := by
    rw [Matrix.mulVec_sub, laplacianMatrix_mulVec_eq_netCurrent, funext hψ, hLφ, sub_self]
  obtain ⟨c, hc⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn (ψ - φ)).mp hdiff
  have huv : ψ u - ψ v = φ u - φ v := by
    have hcu := hc u
    have hcv := hc v
    simp only [Pi.sub_apply] at hcu hcv
    linarith
  rw [huv]
  exact N.abs_hermitianPseudoInverse_mulVec_sub_le hconn hθ u v

end VoltageOscillation

/-! ### 3. Effective Resistance Triangle Inequalities and Graph Distance Bounds -/

section MetricBounds

variable {V : Type*} [Fintype V]

/-- **Triangle inequality for effective resistance** on reachable triples `(x, y, z)`. -/
theorem effectiveResistance_triangle {N : ResistorNetwork V} {x y z : V}
    (hxy : N.supportGraph.Reachable x y) (hyz : N.supportGraph.Reachable y z) :
    N.effectiveResistance x z ≤ N.effectiveResistance x y + N.effectiveResistance y z := by
  obtain ⟨φ₁, hφ₁⟩ := (N.exists_isUnitPotential_iff_reachable x y).mpr hxy
  obtain ⟨φ₂, hφ₂⟩ := (N.exists_isUnitPotential_iff_reachable y z).mpr hyz
  have hφ : N.IsUnitPotential x z (φ₁ + φ₂) := fun w ↦ by
    have hlin := congrFun (N.laplacianLin.map_add φ₁ φ₂) w
    simp only [laplacianLin_apply, Pi.add_apply] at hlin
    change N.netCurrent (φ₁ + φ₂) w = unitDemand x z w
    rw [hlin, hφ₁ w, hφ₂ w, unitDemand_def, unitDemand_def, unitDemand_def]
    ring
  have h₁ := hφ₁.le_and_ge_of_reachable hxy (hxy.trans hyz)
  have h₂ := hφ₂.le_and_ge_of_reachable hyz hxy.symm
  rw [effectiveResistance_eq_of_isUnitPotential hφ,
    effectiveResistance_eq_of_isUnitPotential hφ₁,
    effectiveResistance_eq_of_isUnitPotential hφ₂]
  simp only [Pi.add_apply]
  linarith [h₁.1, h₂.2]

/-- Triangle inequality for Moore–Penrose effective resistance on reachable triples `(x, y, z)`. -/
theorem mpEffectiveResistance_triangle [DecidableEq V] {N : ResistorNetwork V} {x y z : V}
    (hxy : N.supportGraph.Reachable x y) (hyz : N.supportGraph.Reachable y z) :
    N.mpEffectiveResistance x z ≤ N.mpEffectiveResistance x y + N.mpEffectiveResistance y z := by
  rw [mpEffectiveResistance_eq_effectiveResistance (hxy.trans hyz),
    mpEffectiveResistance_eq_effectiveResistance hxy,
    mpEffectiveResistance_eq_effectiveResistance hyz]
  exact effectiveResistance_triangle hxy hyz

/-- **Unconditional Euclidean metric triangle inequality** for
`Real.sqrt (N.mpEffectiveResistance)`: valid for all vertices `x, y, z : V`, even across
disconnected components. -/
theorem mpEffectiveResistance_sqrt_triangle [DecidableEq V] (N : ResistorNetwork V) (x y z : V) :
    Real.sqrt (N.mpEffectiveResistance x z) ≤
      Real.sqrt (N.mpEffectiveResistance x y) + Real.sqrt (N.mpEffectiveResistance y z) := by
  set T := (CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse).toEuclideanLin
  have hnorm : ∀ a b : V,
      Real.sqrt (N.mpEffectiveResistance a b) = ‖T (WithLp.toLp 2 (unitDemand a b))‖ := fun a b ↦ by
    rw [mpEffectiveResistance_eq_norm_sq_cfc_sqrt, Real.sqrt_sq (norm_nonneg _)]
  have hadd : unitDemand x z = unitDemand x y + unitDemand y z := funext fun w ↦ by
    simp only [Pi.add_apply, unitDemand_def]
    ring
  have htoLp : WithLp.toLp 2 (unitDemand x y + unitDemand y z) =
      WithLp.toLp 2 (unitDemand x y) + WithLp.toLp 2 (unitDemand y z) := rfl
  rw [hnorm x z, hnorm x y, hnorm y z, hadd, htoLp, map_add]
  exact norm_add_le _ _

end MetricBounds

end ResistorNetwork

end ElectricalNetwork

namespace SimpleGraph

open ElectricalNetwork

variable {V : Type*} [Fintype V]

/-- **Adjacent-edge resistance upper bound**: for any adjacent vertices `u` and `v` in `G`,
`G.effectiveResistance 1 u v ≤ 1`. -/
theorem effectiveResistance_adj_le {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    G.effectiveResistance 1 u v ≤ 1 := by
  classical
  have huv : u ≠ v := hadj.ne
  let θ : V → V → ℝ := fun x y ↦
    (if x = u ∧ y = v then (1 : ℝ) else 0) - (if x = v ∧ y = u then 1 else 0)
  have hflow : (G.resistorNetwork 1).IsFlow θ := by
    refine ⟨fun x y ↦ ?_, fun x y hc0 ↦ ?_⟩
    · dsimp only [θ]
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; simp [huv, huv.symm]
      · by_cases h2 : x = v ∧ y = u
        · rcases h2 with ⟨rfl, rfl⟩; simp [huv, huv.symm]
        · simp [h1, h2, and_comm]
    · have hnadj : ¬ G.Adj x y := fun h ↦ by
        rw [resistorNetwork_conductance_of_adj one_pos h] at hc0
        norm_num at hc0
      have h1 : ¬ (x = u ∧ y = v) := fun ⟨hx, hy⟩ ↦ hnadj (hx ▸ hy ▸ hadj)
      have h2 : ¬ (x = v ∧ y = u) := fun ⟨hx, hy⟩ ↦ hnadj (hx ▸ hy ▸ hadj.symm)
      simp [θ, h1, h2]
  have hdiv : ∀ x : V, flowDivergence θ x = unitDemand u v x := fun x ↦ by
    rw [flowDivergence_apply]
    simp only [θ, Finset.sum_sub_distrib]
    have hs1 : (∑ y : V, if x = u ∧ y = v then (1 : ℝ) else 0) = if x = u then 1 else 0 := by
      by_cases hxu : x = u
      · simp only [hxu, true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [hxu]
    have hs2 : (∑ y : V, if x = v ∧ y = u then (1 : ℝ) else 0) = if x = v then 1 else 0 := by
      by_cases hxv : x = v
      · simp only [hxv, true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [hxv]
    rw [hs1, hs2, unitDemand_def]
  have henergy : (G.resistorNetwork 1).flowEnergy θ = 1 := by
    rw [ResistorNetwork.flowEnergy_def]
    have hterm : ∀ x y : V, (G.resistorNetwork 1).resistance x y * (θ x y) ^ 2 =
        if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : ℝ) else 0 := fun x y ↦ by
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have h2 : ¬ (x = y ∧ y = x) := fun ⟨h, _⟩ ↦ huv h
        rw [ResistorNetwork.resistance_def, resistorNetwork_conductance_of_adj one_pos hadj]
        simp [θ, h2]
      · by_cases h2 : x = v ∧ y = u
        · rcases h2 with ⟨rfl, rfl⟩
          rw [ResistorNetwork.resistance_def, resistorNetwork_conductance_of_adj one_pos hadj.symm]
          simp [θ, h1]
        · simp [θ, h1, h2]
    simp_rw [hterm]
    have hrow : ∀ x : V, (∑ y : V, if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : ℝ) else 0) =
        (if x = u then 1 else 0) + (if x = v then 1 else 0) := fun x ↦ by
      by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte, huv, false_and, or_false, true_and, Finset.sum_ite_eq',
          Finset.mem_univ, add_zero]
      · by_cases hxv : x = v
        · subst hxv
          simp only [huv.symm, false_and, false_or, true_and, ↓reduceIte, Finset.sum_ite_eq',
            Finset.mem_univ, zero_add]
        · simp [hxu, hxv]
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  rw [effectiveResistance_def]
  exact (ResistorNetwork.effectiveResistance_le_flowEnergy ⟨hflow, hdiv⟩).trans_eq henergy

/-- Scaled adjacent-edge resistance upper bound for any positive uniform edge resistance `R`. -/
theorem effectiveResistance_adj_le_of_pos {G : SimpleGraph V} {R : ℝ} (hR : 0 < R)
    {u v : V} (hadj : G.Adj u v) : G.effectiveResistance R u v ≤ R := by
  rw [effectiveResistance_scale_of_pos G hR]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (effectiveResistance_adj_le hadj) hR.le

/-- **Walk-length upper bound**: for any walk `p` from `u` to `v` in `G`,
`G.effectiveResistance 1 u v ≤ p.length`. -/
theorem effectiveResistance_le_walk_length {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    G.effectiveResistance 1 u v ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp [effectiveResistance_def]
  | @cons a b c hadj q ih =>
    have hab : (G.resistorNetwork 1).supportGraph.Reachable a b := by
      rw [resistorNetwork_supportGraph_of_pos G one_pos]
      exact hadj.reachable
    have hbc : (G.resistorNetwork 1).supportGraph.Reachable b c := by
      rw [resistorNetwork_supportGraph_of_pos G one_pos]
      exact ⟨q⟩
    have htri := ResistorNetwork.effectiveResistance_triangle hab hbc
    rw [← effectiveResistance_def, ← effectiveResistance_def, ← effectiveResistance_def] at htri
    have hstep := effectiveResistance_adj_le hadj
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Graph-distance upper bound**: whenever `u` and `v` are reachable in `G`,
`G.effectiveResistance 1 u v ≤ G.dist u v`. -/
theorem effectiveResistance_le_dist {G : SimpleGraph V} {u v : V} (hreach : G.Reachable u v) :
    G.effectiveResistance 1 u v ≤ (G.dist u v : ℝ) := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  simpa only [hp] using effectiveResistance_le_walk_length p

/-- Scaled graph-distance upper bound for any positive uniform edge resistance `R`. -/
theorem effectiveResistance_le_mul_dist {G : SimpleGraph V} {R : ℝ} (hR : 0 < R)
    {u v : V} (hreach : G.Reachable u v) :
    G.effectiveResistance R u v ≤ R * (G.dist u v : ℝ) := by
  rw [effectiveResistance_scale_of_pos G hR]
  exact mul_le_mul_of_nonneg_left (effectiveResistance_le_dist hreach) hR.le

end SimpleGraph

/-! ### 4. Orthonormal Eigenbasis Pseudoinverse and Resistance Diagonalization -/

namespace Matrix

section EigenbasisPseudoInverse

variable {V ι : Type*}

private lemma sum_mulVec_real [Fintype V] [Fintype ι] (M : ι → Matrix V V ℝ) (x : V → ℝ) :
    (∑ i : ι, M i).mulVec x = ∑ i : ι, (M i).mulVec x := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma vecMulVec_mulVec_real [Fintype V] (u v x : V → ℝ) :
    (Matrix.vecMulVec u v).mulVec x = (v ⬝ᵥ x) • u := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ c : V, u r * v c * x c
      = ∑ c : V, u r * (v c * x c) := Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    _ = u r * ∑ c : V, v c * x c := (Finset.mul_sum _ _ _).symm
    _ = (∑ c : V, v c * x c) * u r := mul_comm _ _

private lemma vecMulVec_mul_vecMulVec_real [Fintype V] (u v w z : V → ℝ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (v ⬝ᵥ w) • Matrix.vecMulVec u z := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc ∑ k : V, u r * v k * (w k * z c)
      = ∑ k : V, u r * z c * (v k * w k) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = u r * z c * ∑ k : V, v k * w k := (Finset.mul_sum _ _ _).symm
    _ = (∑ k : V, v k * w k) * (u r * z c) := mul_comm _ _

private lemma isHermitian_vecMulVec_self_real (u : V → ℝ) :
    (Matrix.vecMulVec u u).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma orthonormalBasis_dotProduct_ite [Fintype V] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (i j : ι) :
    (⇑(b i) : V → ℝ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  have hinner : ⟪b i, b j⟫_ℝ = (⇑(b j) : V → ℝ) ⬝ᵥ ⇑(b i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [dotProduct_comm, ← hinner, b.inner_eq_ite]

private lemma orthonormalBasis_sum_dotProduct [Fintype V] [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (x : V → ℝ) :
    ∑ i : ι, (⇑(b i) ⬝ᵥ x) • (⇑(b i) : V → ℝ) = x := by
  have hsum := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 x))
  have hinner : ∀ i : ι, ⟪b i, WithLp.toLp 2 x⟫_ℝ = ⇑(b i) ⬝ᵥ x := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hsum
  simpa only [hinner] using hsum

private lemma sum_smul_vecMulVec_mul [Fintype V] [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (c d : ι → ℝ) :
    (∑ i : ι, c i • Matrix.vecMulVec ⇑(b i) ⇑(b i)) *
        (∑ j : ι, d j • Matrix.vecMulVec ⇑(b j) ⇑(b j)) =
      ∑ i : ι, (c i * d i) • Matrix.vecMulVec ⇑(b i) ⇑(b i) := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    vecMulVec_mul_vecMulVec_real, orthonormalBasis_dotProduct_ite b, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ j : ι, (c i * d j * if i = j then (1 : ℝ) else 0) •
        Matrix.vecMulVec ⇑(b i) ⇑(b j) =
      if i = j then (c i * d i) • Matrix.vecMulVec ⇑(b i) ⇑(b i) else 0 := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma isHermitian_sum_smul_vecMulVec [Fintype V] [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (c : ι → ℝ) :
    (∑ i : ι, c i • Matrix.vecMulVec ⇑(b i) ⇑(b i)).IsHermitian := by
  change (∑ i : ι, c i • Matrix.vecMulVec ⇑(b i) ⇑(b i))ᴴ =
    ∑ i : ι, c i • Matrix.vecMulVec ⇑(b i) ⇑(b i)
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, star_trivial, (isHermitian_vecMulVec_self_real ⇑(b i)).eq]

/-- **Orthonormal eigenbasis formula for the Hermitian Moore–Penrose pseudoinverse**: if
`b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)` diagonalizes a real symmetric matrix `A` with
`A *ᵥ ⇑(b i) = lam i • ⇑(b i)`, then `A⁺ = ∑ i, (lam i)⁻¹ • vecMulVec (b i) (b i)`. -/
theorem IsHermitian.hermitianPseudoInverse_eq_of_orthonormalBasis
    [Fintype V] [DecidableEq V] [Fintype ι] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ)
    (heig : ∀ i, A *ᵥ ⇑(b i) = lam i • ⇑(b i)) :
    A.hermitianPseudoInverse = ∑ i : ι, (lam i)⁻¹ • Matrix.vecMulVec ⇑(b i) ⇑(b i) := by
  classical
  let P : ι → Matrix V V ℝ := fun i ↦ Matrix.vecMulVec ⇑(b i) ⇑(b i)
  have hA_eq : A = ∑ i : ι, lam i • P i := by
    apply Matrix.mulVec_injective
    funext x
    rw [sum_mulVec_real]
    have hmul : ∀ i : ι, (lam i • P i).mulVec x = (lam i * (⇑(b i) ⬝ᵥ x)) • ⇑(b i) := fun i ↦ by
      rw [Matrix.smul_mulVec, vecMulVec_mulVec_real, smul_smul]
    simp_rw [hmul]
    have hx := orthonormalBasis_sum_dotProduct b x
    have hAx : A.mulVec x = A.mulVec (∑ i : ι, (⇑(b i) ⬝ᵥ x) • (⇑(b i) : V → ℝ)) := by
      congr 1; exact hx.symm
    rw [hAx, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, heig i, smul_smul, mul_comm]
  let D : Matrix V V ℝ := ∑ i : ι, (lam i)⁻¹ • P i
  symm
  refine Matrix.eq_hermitianPseudoInverse_of_penrose hA ?_ ?_ ?_ ?_
  · rw [hA_eq, sum_smul_vecMulVec_mul b lam (fun i ↦ (lam i)⁻¹),
      sum_smul_vecMulVec_mul b (fun i ↦ lam i * (lam i)⁻¹) lam]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_inv_mul_cancel]
  · change D * A * D = D
    rw [hA_eq, sum_smul_vecMulVec_mul b (fun i ↦ (lam i)⁻¹) lam,
      sum_smul_vecMulVec_mul b (fun i ↦ (lam i)⁻¹ * lam i) (fun i ↦ (lam i)⁻¹)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinv : (lam i)⁻¹ * lam i * (lam i)⁻¹ = (lam i)⁻¹ := by
      simpa only [inv_inv] using mul_inv_mul_cancel (lam i)⁻¹
    rw [hinv]
  · rw [hA_eq, sum_smul_vecMulVec_mul b lam (fun i ↦ (lam i)⁻¹)]
    exact isHermitian_sum_smul_vecMulVec b _
  · change (D * A).IsHermitian
    rw [hA_eq, sum_smul_vecMulVec_mul b (fun i ↦ (lam i)⁻¹) lam]
    exact isHermitian_sum_smul_vecMulVec b _

/-- Action of `A.hermitianPseudoInverse` on `x : V → ℝ` in an orthonormal eigenbasis `b` of `A`.
-/
theorem IsHermitian.hermitianPseudoInverse_mulVec_eq_of_orthonormalBasis
    [Fintype V] [DecidableEq V] [Fintype ι] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ)
    (heig : ∀ i, A *ᵥ ⇑(b i) = lam i • ⇑(b i)) (x : V → ℝ) :
    A.hermitianPseudoInverse.mulVec x = ∑ i : ι, ((lam i)⁻¹ * (x ⬝ᵥ ⇑(b i))) • ⇑(b i) := by
  rw [hA.hermitianPseudoInverse_eq_of_orthonormalBasis b lam heig, sum_mulVec_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, vecMulVec_mulVec_real, smul_smul, dotProduct_comm]

/-- Quadratic form of `A.hermitianPseudoInverse` in an orthonormal eigenbasis `b` of `A`:
`x ⬝ᵥ A⁺ *ᵥ x = ∑ i, (lam i)⁻¹ * (x ⬝ᵥ b i) ^ 2`. -/
theorem IsHermitian.dotProduct_hermitianPseudoInverse_mulVec_eq_of_orthonormalBasis
    [Fintype V] [DecidableEq V] [Fintype ι] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ)
    (heig : ∀ i, A *ᵥ ⇑(b i) = lam i • ⇑(b i)) (x : V → ℝ) :
    x ⬝ᵥ A.hermitianPseudoInverse.mulVec x = ∑ i : ι, (lam i)⁻¹ * (x ⬝ᵥ ⇑(b i)) ^ 2 := by
  rw [hA.hermitianPseudoInverse_mulVec_eq_of_orthonormalBasis b lam heig, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]
  ring

end EigenbasisPseudoInverse

end Matrix

namespace ElectricalNetwork.ResistorNetwork

section EigenbasisResistance

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- **Spectral eigenbasis formula for Moore–Penrose effective resistance**: given an orthonormal
eigenbasis `b` of `N.laplacianMatrix` with eigenvalues `lam`,
`N.mpEffectiveResistance s t = ∑ i, (lam i)⁻¹ * (b i s - b i t) ^ 2`. -/
theorem mpEffectiveResistance_eq_of_orthonormalBasis (N : ResistorNetwork V)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ)
    (heig : ∀ i, N.laplacianMatrix *ᵥ ⇑(b i) = lam i • ⇑(b i)) (s t : V) :
    N.mpEffectiveResistance s t = ∑ i : ι, (lam i)⁻¹ * (b i s - b i t) ^ 2 := by
  rw [mpEffectiveResistance_def,
    Matrix.IsHermitian.dotProduct_hermitianPseudoInverse_mulVec_eq_of_orthonormalBasis
      N.isHermitian_laplacianMatrix b lam heig]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpair : unitDemand s t ⬝ᵥ ⇑(b i) = b i s - b i t := by
    rw [dotProduct_comm]
    exact sum_mul_unitDemand (⇑(b i)) s t
  rw [hpair]

/-- Spectral eigenbasis formula for Thomson's `effectiveResistance` on reachable pairs `(s, t)`. -/
theorem effectiveResistance_eq_of_orthonormalBasis (N : ResistorNetwork V)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ)
    (heig : ∀ i, N.laplacianMatrix *ᵥ ⇑(b i) = lam i • ⇑(b i)) {s t : V}
    (hreach : N.supportGraph.Reachable s t) :
    N.effectiveResistance s t = ∑ i : ι, (lam i)⁻¹ * (b i s - b i t) ^ 2 := by
  rw [← mpEffectiveResistance_eq_effectiveResistance hreach]
  exact N.mpEffectiveResistance_eq_of_orthonormalBasis b lam heig s t

end EigenbasisResistance

end ElectricalNetwork.ResistorNetwork

/-! ### 5. Concrete Nontrivial Witnesses -/

namespace ElectricalNetwork

section Witnesses

private lemma fin3_eq_one {x : Fin 3} (h0 : x ≠ 0) (h2 : x ≠ 2) : x = 1 :=
  Fin.ext (by have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h2; omega)

private lemma pathGraph_three_connected :
    ((SimpleGraph.pathGraph 3).resistorNetwork 1).Connected := by
  rw [SimpleGraph.resistorNetwork_connected_iff_of_pos _ one_pos]
  exact SimpleGraph.connected_pathGraph.mpr (by decide)

private lemma pathGraph_three_effectiveResistance_zero_one :
    ((SimpleGraph.pathGraph 3).resistorNetwork 1).effectiveResistance 0 1 = 1 := by
  let φ : Fin 3 → ℝ := fun | 0 => 1 | 1 => 0 | 2 => 0
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide
  have h02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by decide
  have hφ : ((SimpleGraph.pathGraph 3).resistorNetwork 1).IsUnitPotential 0 1 φ := by
    rw [ResistorNetwork.isUnitPotential_iff_of_ne _ (by decide : (0 : Fin 3) ≠ 1)]
    refine ⟨?_, ?_, fun x hx0 hx1 ↦ ?_⟩
    · simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
        SimpleGraph.resistorNetwork_conductance_of_not_adj 1
          ((SimpleGraph.pathGraph 3).loopless.irrefl 0),
        SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01,
        SimpleGraph.resistorNetwork_conductance_of_not_adj 1 h02]; norm_num
    · simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
        SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01.symm,
        SimpleGraph.resistorNetwork_conductance_of_not_adj 1
          ((SimpleGraph.pathGraph 3).loopless.irrefl 1),
        SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12]; norm_num
    · have hx2 : x = 2 := Fin.ext (by
        have := Fin.val_ne_of_ne hx0; have := Fin.val_ne_of_ne hx1; omega)
      subst hx2
      simp only [ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
        SimpleGraph.resistorNetwork_conductance_of_not_adj 1 fun h ↦ h02 h.symm,
        SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12.symm,
        SimpleGraph.resistorNetwork_conductance_of_not_adj 1
          ((SimpleGraph.pathGraph 3).loopless.irrefl 2)]; norm_num
  rw [ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
  simp [φ]

private lemma pseudoInverse_mulVec_sub_eq_of_netCurrent_sub_const
    {V : Type*} [Fintype V] [DecidableEq V] {N : ResistorNetwork V} (hconn : N.Connected)
    {θ φ : V → ℝ} {c : ℝ} (hLφ : ∀ i, N.netCurrent φ i = θ i - c) (u v : V) :
    N.laplacianMatrix.hermitianPseudoInverse.mulVec θ u -
        N.laplacianMatrix.hermitianPseudoInverse.mulVec θ v = φ u - φ v := by
  have hPconst : N.laplacianMatrix.hermitianPseudoInverse.mulVec (fun _ ↦ c) = 0 := by
    have hPJ := N.hermitianPseudoInverse_laplacianMatrix_mul_allOnes
    funext i
    have h0 : (N.laplacianMatrix.hermitianPseudoInverse * allOnesMatrix V) i u = 0 := by
      rw [hPJ]; rfl
    simp only [Matrix.mul_apply, allOnesMatrix_apply, mul_one] at h0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    calc ∑ j : V, N.laplacianMatrix.hermitianPseudoInverse i j * c
        = (∑ j : V, N.laplacianMatrix.hermitianPseudoInverse i j) * c := by
          rw [← Finset.sum_mul]
      _ = 0 := by rw [h0, zero_mul]
  have hθ : θ = N.laplacianMatrix.mulVec φ + (fun _ ↦ c) := funext fun i ↦ by
    rw [Pi.add_apply, ResistorNetwork.laplacianMatrix_mulVec_eq_netCurrent, hLφ i]; ring
  have hLP : N.laplacianMatrix.mulVec (N.laplacianMatrix.hermitianPseudoInverse.mulVec θ - φ) =
      0 := by
    rw [Matrix.mulVec_sub]
    nth_rw 1 [hθ]
    rw [Matrix.mulVec_add, hPconst, add_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_hermitianPseudoInverse_mul N.isHermitian_laplacianMatrix, sub_self]
  obtain ⟨k, hk⟩ :=
    (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn _).mp hLP
  have hku := hk u
  have hkv := hk v
  simp only [Pi.sub_apply] at hku hkv
  linarith

/-- Concrete voltage-oscillation witness on `P_3` (`Fin 3`):
- `θ₁ = δ_{0, 2}` attains exact equality `|(L⁺ θ₁) 0 - (L⁺ θ₁) 2| = (∑ |θ₁| / 2) * R_eff(0, 2) = 2`;
- `θ₂ = ![1, -2, 1]` (`∑ θ₂ = 0`) gives strict inequality `0 < 4`;
- `θ₃ = ![1, 0, 0]` (`∑ θ₃ = 1 ≠ 0`) violates the bound at `(0, 1)` (`2 / 3 > 1 / 2`). -/
theorem exists_voltage_bound_path_fin_three_witness :
    let N := (SimpleGraph.pathGraph 3).resistorNetwork 1
    let θ₁ : Fin 3 → ℝ := unitDemand 0 2
    let θ₂ : Fin 3 → ℝ := ![1, -2, 1]
    let θ₃ : Fin 3 → ℝ := ![1, 0, 0]
    N.Connected ∧
      |N.laplacianMatrix.hermitianPseudoInverse.mulVec θ₁ 0 -
          N.laplacianMatrix.hermitianPseudoInverse.mulVec θ₁ 2| =
        ((∑ i : Fin 3, |θ₁ i|) / 2) * N.effectiveResistance 0 2 ∧
      |N.laplacianMatrix.hermitianPseudoInverse.mulVec θ₂ 0 -
          N.laplacianMatrix.hermitianPseudoInverse.mulVec θ₂ 2| <
        ((∑ i : Fin 3, |θ₂ i|) / 2) * N.effectiveResistance 0 2 ∧
      ∑ i : Fin 3, θ₃ i ≠ 0 ∧
      ((∑ i : Fin 3, |θ₃ i|) / 2) * N.effectiveResistance 0 1 <
        |N.laplacianMatrix.hermitianPseudoInverse.mulVec θ₃ 0 -
          N.laplacianMatrix.hermitianPseudoInverse.mulVec θ₃ 1| := by
  intro N θ₁ θ₂ θ₃
  have hconn := pathGraph_three_connected
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide
  have h02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by decide
  have hReff02 : N.effectiveResistance 0 2 = 2 := by
    simpa only [SimpleGraph.effectiveResistance_def, mul_one] using
      SimpleGraph.effectiveResistance_pathGraph_three (R := 1) one_pos
  have hReff01 : N.effectiveResistance 0 1 = 1 := pathGraph_three_effectiveResistance_zero_one
  have hpot1 : N.IsUnitPotential 0 2 (fun | 0 => (2 : ℝ) | 1 => 1 | 2 => 0) := by
    rw [ResistorNetwork.isUnitPotential_iff_of_ne _ (by decide : (0 : Fin 3) ≠ 2)]
    refine ⟨?_, ?_, fun x hx0 hx2 ↦ ?_⟩
    · simp only [N, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
        SimpleGraph.resistorNetwork_conductance_of_not_adj 1
          ((SimpleGraph.pathGraph 3).loopless.irrefl 0),
        SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01,
        SimpleGraph.resistorNetwork_conductance_of_not_adj 1 h02]; norm_num
    · simp only [N, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
        SimpleGraph.resistorNetwork_conductance_of_not_adj 1 fun h ↦ h02 h.symm,
        SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12.symm,
        SimpleGraph.resistorNetwork_conductance_of_not_adj 1
          ((SimpleGraph.pathGraph 3).loopless.irrefl 2)]; norm_num
    · rw [fin3_eq_one hx0 hx2]
      simp only [N, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
        SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01.symm,
        SimpleGraph.resistorNetwork_conductance_of_not_adj 1
          ((SimpleGraph.pathGraph 3).loopless.irrefl 1),
        SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12]; norm_num
  have hL1 : ∀ i, N.netCurrent (fun | 0 => (2 : ℝ) | 1 => 1 | 2 => 0) i = θ₁ i - 0 := fun i ↦ by
    rw [hpot1 i, sub_zero]
  have hd1 := pseudoInverse_mulVec_sub_eq_of_netCurrent_sub_const hconn hL1 0 2
  have hsum1 : ∑ i : Fin 3, |θ₁ i| = 2 := by
    simp [θ₁, Fin.sum_univ_three, unitDemand_apply_left (by decide : (0 : Fin 3) ≠ 2),
      unitDemand_apply_right (by decide : (0 : Fin 3) ≠ 2),
      unitDemand_apply_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  have hL2_0 : N.netCurrent ![1, 0, 1] 0 = θ₂ 0 - 0 := by
    simp only [N, θ₂, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1
        ((SimpleGraph.pathGraph 3).loopless.irrefl 0),
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1 h02]; norm_num
  have hL2_1 : N.netCurrent ![1, 0, 1] 1 = θ₂ 1 - 0 := by
    simp only [N, θ₂, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01.symm,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1
        ((SimpleGraph.pathGraph 3).loopless.irrefl 1),
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12]; norm_num
  have hL2_2 : N.netCurrent ![1, 0, 1] 2 = θ₂ 2 - 0 := by
    simp only [N, θ₂, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1 fun h ↦ h02 h.symm,
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12.symm,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1
        ((SimpleGraph.pathGraph 3).loopless.irrefl 2)]; norm_num
  have hL2 : ∀ i : Fin 3, N.netCurrent ![1, 0, 1] i = θ₂ i - 0 := fun i ↦ by
    fin_cases i
    · exact hL2_0
    · exact hL2_1
    · exact hL2_2
  have hd2 := pseudoInverse_mulVec_sub_eq_of_netCurrent_sub_const hconn hL2 0 2
  have hsum2 : ∑ i : Fin 3, |θ₂ i| = 4 := by
    simp [θ₂, Fin.sum_univ_three]; norm_num
  have hL3_0 : N.netCurrent ![1, 1 / 3, 0] 0 = θ₃ 0 - (1 / 3 : ℝ) := by
    simp only [N, θ₃, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1
        ((SimpleGraph.pathGraph 3).loopless.irrefl 0),
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1 h02]; norm_num
  have hL3_1 : N.netCurrent ![1, 1 / 3, 0] 1 = θ₃ 1 - (1 / 3 : ℝ) := by
    simp only [N, θ₃, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01.symm,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1
        ((SimpleGraph.pathGraph 3).loopless.irrefl 1),
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12]; norm_num
  have hL3_2 : N.netCurrent ![1, 1 / 3, 0] 2 = θ₃ 2 - (1 / 3 : ℝ) := by
    simp only [N, θ₃, ResistorNetwork.netCurrent_apply, Fin.sum_univ_three,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1 fun h ↦ h02 h.symm,
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12.symm,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1
        ((SimpleGraph.pathGraph 3).loopless.irrefl 2)]; norm_num
  have hL3 : ∀ i : Fin 3, N.netCurrent ![1, 1 / 3, 0] i = θ₃ i - (1 / 3 : ℝ) := fun i ↦ by
    fin_cases i
    · exact hL3_0
    · exact hL3_1
    · exact hL3_2
  have hd3 := pseudoInverse_mulVec_sub_eq_of_netCurrent_sub_const hconn hL3 0 1
  have hsum3_ne : ∑ i : Fin 3, θ₃ i ≠ 0 := by simp [θ₃, Fin.sum_univ_three]
  have hsum3_abs : ∑ i : Fin 3, |θ₃ i| = 1 := by simp [θ₃, Fin.sum_univ_three]
  refine ⟨hconn, ?_, ?_, hsum3_ne, ?_⟩
  · rw [hd1, hsum1, hReff02]; norm_num
  · rw [hd2, hsum2, hReff02]; norm_num
  · rw [hd3, hsum3_abs, hReff01]; norm_num

/-- Concrete triangle-inequality and distance-bound witness on `Fin 3`:
- on `pathGraph 3`, `R_eff(0, 2) = 2 = R_eff(0, 1) + R_eff(1, 2) = dist(0, 2)` (equality in both
  `effectiveResistance_triangle` and `effectiveResistance_le_dist`), while `√2 < √1 + √1`;
- on `K_3`, `R_eff(0, 2) = 2 / 3 < 2 / 3 + 2 / 3` and `R_eff(0, 2) = 2 / 3 < 1 = dist(0, 2)`. -/
theorem exists_effectiveResistance_triangle_fin_three_witness :
    let P₃ := SimpleGraph.pathGraph 3
    let K₃ : SimpleGraph (Fin 3) := ⊤
    P₃.effectiveResistance 1 0 2 =
        P₃.effectiveResistance 1 0 1 + P₃.effectiveResistance 1 1 2 ∧
      P₃.effectiveResistance 1 0 2 = (P₃.dist 0 2 : ℝ) ∧
      Real.sqrt ((P₃.resistorNetwork 1).mpEffectiveResistance 0 2) <
        Real.sqrt ((P₃.resistorNetwork 1).mpEffectiveResistance 0 1) +
          Real.sqrt ((P₃.resistorNetwork 1).mpEffectiveResistance 1 2) ∧
      K₃.effectiveResistance 1 0 2 <
        K₃.effectiveResistance 1 0 1 + K₃.effectiveResistance 1 1 2 ∧
      K₃.effectiveResistance 1 0 2 < (K₃.dist 0 2 : ℝ) := by
  intro P₃ K₃
  have hP02 : P₃.effectiveResistance 1 0 2 = 2 := by
    simpa only [mul_one] using SimpleGraph.effectiveResistance_pathGraph_three (R := 1) one_pos
  have hP01 : P₃.effectiveResistance 1 0 1 = 1 := by
    rw [SimpleGraph.effectiveResistance_def]; exact pathGraph_three_effectiveResistance_zero_one
  have hP12 : P₃.effectiveResistance 1 1 2 = 1 := by
    let σ : P₃ ≃g P₃ :=
      { toFun := fun | 0 => 2 | 1 => 1 | 2 => 0
        invFun := fun | 0 => 2 | 1 => 1 | 2 => 0
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl
        map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }
    have hiso := SimpleGraph.effectiveResistance_map_iso σ 1 0 1
    have hs0 : σ 0 = 2 := rfl
    have hs1 : σ 1 = 1 := rfl
    rw [hs0, hs1] at hiso
    rw [SimpleGraph.effectiveResistance_def, ResistorNetwork.effectiveResistance_symm,
      ← SimpleGraph.effectiveResistance_def, hiso, hP01]
  have hPdist : P₃.dist 0 2 = 2 := by
    have h01 : P₃.Adj 0 1 := by decide
    have h12 : P₃.Adj 1 2 := by decide
    have hle : P₃.dist 0 2 ≤ 2 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil))
    have hgt : 1 < P₃.dist 0 2 :=
      (h01.reachable.trans h12.reachable).one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
    omega
  have hPmp02 : (P₃.resistorNetwork 1).mpEffectiveResistance 0 2 = 2 := by
    rw [ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
      pathGraph_three_connected, ← SimpleGraph.effectiveResistance_def, hP02]
  have hPmp01 : (P₃.resistorNetwork 1).mpEffectiveResistance 0 1 = 1 := by
    rw [ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
      pathGraph_three_connected, ← SimpleGraph.effectiveResistance_def, hP01]
  have hPmp12 : (P₃.resistorNetwork 1).mpEffectiveResistance 1 2 = 1 := by
    rw [ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
      pathGraph_three_connected, ← SimpleGraph.effectiveResistance_def, hP12]
  have hsqrt : Real.sqrt 2 < Real.sqrt 1 + Real.sqrt 1 := by
    rw [Real.sqrt_one]
    have hs : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      norm_num
    linarith
  have hKconn : K₃.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable huv
  have hKreg : K₃.IsRegularOfDegree 2 := show ∀ v : Fin 3, K₃.degree v = 2 by decide
  have hK : ∀ {a b : Fin 3}, a ≠ b → K₃.effectiveResistance 1 a b = 2 / 3 := fun {a b} hab ↦ by
    have het := SimpleGraph.exists_nontrivial_isEdgeTransitive_and_not.1
    rw [het.effectiveResistance_eq_of_isRegularOfDegree hKconn hKreg one_pos hab]
    norm_num
  have hK02 := hK (by decide : (0 : Fin 3) ≠ 2)
  have hK01 := hK (by decide : (0 : Fin 3) ≠ 1)
  have hK12 := hK (by decide : (1 : Fin 3) ≠ 2)
  have hKdist : K₃.dist 0 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hP02, hP01, hP12]; norm_num
  · rw [hP02, hPdist]; norm_num
  · rw [hPmp02, hPmp01, hPmp12]; exact hsqrt
  · rw [hK02, hK01, hK12]; norm_num
  · rw [hK02, hKdist]; norm_num

/-- Concrete Hadamard orthonormal-eigenbasis witness on `K_2` (`Fin 2`): diagonalizes
`N.laplacianMatrix` with eigenvalues `(0, 2)` and verifies `N.mpEffectiveResistance 0 1 = 1` via
`mpEffectiveResistance_eq_of_orthonormalBasis`. -/
theorem exists_orthonormalBasis_mpEffectiveResistance_fin_two_witness :
    let N := (⊤ : SimpleGraph (Fin 2)).resistorNetwork 1
    ∃ (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (lam : Fin 2 → ℝ),
      lam 0 = 0 ∧ lam 1 = 2 ∧
      (∀ i, N.laplacianMatrix *ᵥ ⇑(b i) = lam i • ⇑(b i)) ∧
      N.mpEffectiveResistance 0 1 = ∑ i : Fin 2, (lam i)⁻¹ * (b i 0 - b i 1) ^ 2 ∧
      N.mpEffectiveResistance 0 1 = 1 := by
  intro N
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun
    | 0 => WithLp.toLp 2 ![c, c]
    | 1 => WithLp.toLp 2 ![c, -c]
  have hv00 : ⟪v 0, v 0⟫_ℝ = 1 := by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hc2]
  have hv01 : ⟪v 0, v 1⟫_ℝ = 0 := by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hv10 : ⟪v 1, v 0⟫_ℝ = 0 := by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hv11 : ⟪v 1, v 1⟫_ℝ = 1 := by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hc2]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hv00
    · exact hv01
    · exact hv10
    · exact hv11
  have hsp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have h0 : ⟪v 0, x⟫_ℝ = 0 := hx (v 0) (Submodule.subset_span ⟨0, rfl⟩)
    have h1 : ⟪v 1, x⟫_ℝ = 0 := hx (v 1) (Submodule.subset_span ⟨1, rfl⟩)
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hc_ne : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hx0 : x 0 = 0 := mul_left_cancel₀ hc_ne (by linarith)
    have hx1 : x 1 = 0 := mul_left_cancel₀ hc_ne (by linarith)
    ext k
    fin_cases k
    · exact hx0
    · exact hx1
  let b := OrthonormalBasis.mkOfOrthogonalEqBot hon hsp
  let lam : Fin 2 → ℝ := fun | 0 => 0 | 1 => 2
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hc00 : N.conductance 0 0 = 0 := N.conductance_self 0
  have hc11 : N.conductance 1 1 = 0 := N.conductance_self 1
  have hc01 : N.conductance 0 1 = 1 := by
    simpa only [inv_one] using SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01
  have hc10 : N.conductance 1 0 = 1 := by
    simpa only [inv_one] using SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01.symm
  have heig0 : N.laplacianMatrix *ᵥ ⇑(b 0) = lam 0 • ⇑(b 0) := by
    rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
    have hk0 : (N.laplacianMatrix *ᵥ v 0) 0 = (lam 0 • v 0) 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ResistorNetwork.laplacianMatrix_apply,
        hc00, hc01, v, lam]
    have hk1 : (N.laplacianMatrix *ᵥ v 0) 1 = (lam 0 • v 0) 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ResistorNetwork.laplacianMatrix_apply,
        hc10, hc11, v, lam]
    ext k
    fin_cases k
    · exact hk0
    · exact hk1
  have heig1 : N.laplacianMatrix *ᵥ ⇑(b 1) = lam 1 • ⇑(b 1) := by
    rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
    have hk0 : (N.laplacianMatrix *ᵥ v 1) 0 = (lam 1 • v 1) 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ResistorNetwork.laplacianMatrix_apply,
        hc00, hc01, v, lam]; ring
    have hk1 : (N.laplacianMatrix *ᵥ v 1) 1 = (lam 1 • v 1) 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ResistorNetwork.laplacianMatrix_apply,
        hc10, hc11, v, lam]; ring
    ext k
    fin_cases k
    · exact hk0
    · exact hk1
  have heig : ∀ i : Fin 2, N.laplacianMatrix *ᵥ ⇑(b i) = lam i • ⇑(b i) := fun i ↦ by
    fin_cases i
    · exact heig0
    · exact heig1
  have hspec := N.mpEffectiveResistance_eq_of_orthonormalBasis b lam heig 0 1
  have hval : ∑ i : Fin 2, (lam i)⁻¹ * (b i 0 - b i 1) ^ 2 = 1 := by
    simp only [b, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Fin.sum_univ_two, v, lam,
      inv_zero, zero_mul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : (c - -c) ^ 2 = 4 * c ^ 2 := by ring
    rw [hsq, hc2]
    norm_num
  exact ⟨b, lam, rfl, rfl, heig, hspec, hspec.trans hval⟩

end Witnesses

end ElectricalNetwork

end
