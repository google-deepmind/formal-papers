/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Cyclic Block Coordinate Descent on Compact Convex Product Sets

Convergence theory for cyclic block coordinate minimization (nonlinear block Gauss--Seidel) of a
convex, Fréchet-differentiable objective over a finite Cartesian product of nonempty compact convex
sets, following Grippo and Sciandrone (*Operations Research Letters* 26 (2000), 127--136,
Proposition 6):

1. **First-order convexity and flat-segment gradient invariance
   (`Optimization.BlockCoordinateDescent.gradient_eq_of_convexOn_eq_midpoint`,
   `Optimization.BlockCoordinateDescent.isMinOn_of_convexOn_fderiv_nonneg`)**:
   if a convex Fréchet-differentiable function attains equal values at two points and at their
   midpoint, its Fréchet derivatives at the two endpoints coincide; moreover, nonnegativity of
   directional derivatives into a convex set certifies global optimality.
2. **Cyclic block coordinate descent sequences and cluster-point attainment
   (`Optimization.IsCyclicBlockCoordinateSequence`,
   `Optimization.BlockCoordinateDescent.exists_mapClusterPt_of_isCompact`,
   `Optimization.BlockCoordinateDescent.isMinOn_of_mapClusterPt`)**:
   every cyclic block coordinate descent sequence on a product of nonempty compact convex sets in
   finite-dimensional real normed spaces admits cluster points, and every cluster point is a
   global minimizer on the product set.

## Main declarations

- `Optimization.IsCyclicBlockCoordinateSequence`: cyclic block coordinate minimization sequence over
  a finite product `Set.pi Set.univ X` with intermediate block updates.
- `Optimization.BlockCoordinateDescent.gradient_eq_of_convexOn_eq_midpoint`: equality of Fréchet
  derivatives at endpoints of a flat midpoint segment of a convex differentiable function.
- `Optimization.BlockCoordinateDescent.isMinOn_of_convexOn_fderiv_nonneg`: variational inequality
  sufficiency for global minimality of a convex differentiable function on a convex set.
- `Optimization.BlockCoordinateDescent.exists_mapClusterPt_of_isCompact`: existence of cluster
  points for sequences in a finite product of compact sets in proper spaces.
- `Optimization.BlockCoordinateDescent.isMinOn_of_mapClusterPt`: global optimality of every
  cluster point of a cyclic block coordinate descent sequence on a compact convex product set.
- `Optimization.BlockCoordinateDescent.exists_globalMinimizer_of_cyclicBCD`: existence of at least
  one cluster-point global minimizer from any cyclic block coordinate descent sequence.

## References

* Hoi-To Wai, Wing-Kin Ma, *A Decentralized Method for Joint Admission Control and Beamforming
  in Coordinated Multicell Downlink*, arXiv:1211.4665 (2012) (source licensed under CC BY 3.0).
-/

public section

open Filter Topology

namespace Optimization

universe u v

section FirstOrderConvex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma tendsto_rightSlope_line {F : V → ℝ} {x v : V} (hdx : DifferentiableAt ℝ F x) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (F (x + t • v) - F x)) (𝓝[>] 0) (𝓝 (fderiv ℝ F x v)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfd : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
    simpa using hdx.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (x + t • v)) (fderiv ℝ F x v) 0 := by
    simpa [Function.comp_def] using hfd.comp_hasDerivAt (0 : ℝ) hline
  have hsl := hcomp.tendsto_slope_zero
  simp only [zero_add, add_zero, zero_smul, smul_eq_mul] at hsl
  exact hsl.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))

namespace BlockCoordinateDescent

/-- If `F : V → ℝ` is convex on `Set.univ`, Fréchet differentiable at `a`, `b`, and their midpoint
`m = (1 / 2 : ℝ) • (a + b)`, and satisfies `F a = F b = F m`, then `fderiv ℝ F a = fderiv ℝ F b`. -/
theorem gradient_eq_of_convexOn_eq_midpoint {F : V → ℝ} (hconv : ConvexOn ℝ Set.univ F)
    {a b : V} (hda : DifferentiableAt ℝ F a) (hdb : DifferentiableAt ℝ F b)
    (hdm : DifferentiableAt ℝ F ((1 / 2 : ℝ) • (a + b)))
    (hab : F a = F b) (hm : F ((1 / 2 : ℝ) • (a + b)) = F a) :
    fderiv ℝ F a = fderiv ℝ F b := by
  suffices hmid : ∀ {x y : V}, DifferentiableAt ℝ F x →
      DifferentiableAt ℝ F ((1 / 2 : ℝ) • (x + y)) →
      F x = F y → F ((1 / 2 : ℝ) • (x + y)) = F x →
      fderiv ℝ F ((1 / 2 : ℝ) • (x + y)) = fderiv ℝ F x by
    have h1 := hmid hda hdm hab hm
    have hcomm : (1 / 2 : ℝ) • (b + a) = (1 / 2 : ℝ) • (a + b) := by rw [add_comm]
    have h2 := hmid hdb (hcomm ▸ hdm) hab.symm (by rw [hcomm, hm, hab])
    rw [hcomm] at h2
    exact h1.symm.trans h2
  intro x y hdx hdm' hxy hm'
  set m := (1 / 2 : ℝ) • (x + y)
  have hle : ∀ v : V, fderiv ℝ F m v ≤ fderiv ℝ F x v := by
    intro v
    have h_m := tendsto_rightSlope_line (v := (1 / 2 : ℝ) • v) hdm'
    have h_x := (tendsto_rightSlope_line (v := v) hdx).const_mul (1 / 2 : ℝ)
    have h_le_nhds : fderiv ℝ F m ((1 / 2 : ℝ) • v) ≤ (1 / 2 : ℝ) * fderiv ℝ F x v := by
      refine le_of_tendsto_of_tendsto h_m h_x ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hpt : m + t • ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (x + t • v) := by
        simp only [m]
        module
      have hc := hconv.2 (Set.mem_univ y) (Set.mem_univ (x + t • v))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [← hpt] at hc
      simp only [smul_eq_mul] at hc
      have hsub : F (m + t • ((1 / 2 : ℝ) • v)) - F m ≤ (1 / 2 : ℝ) * (F (x + t • v) - F x) := by
        linarith [hm', hxy]
      have ht_inv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
      calc
        t⁻¹ * (F (m + t • ((1 / 2 : ℝ) • v)) - F m)
            ≤ t⁻¹ * ((1 / 2 : ℝ) * (F (x + t • v) - F x)) :=
          mul_le_mul_of_nonneg_left hsub ht_inv
        _ = (1 / 2 : ℝ) * (t⁻¹ * (F (x + t • v) - F x)) := by ring
    rw [map_smul, smul_eq_mul] at h_le_nhds
    linarith
  ext v
  have h1 := hle v
  have h2 := hle (-v)
  simp only [map_neg] at h2
  linarith

/-- If `F : V → ℝ` is convex on `Set.univ` and Fréchet differentiable at `x`, and satisfies
`0 ≤ fderiv ℝ F x (y - x)` for all `y ∈ s`, then `x` is a global minimizer of `F` on `s`. -/
theorem isMinOn_of_convexOn_fderiv_nonneg {F : V → ℝ} (hconv : ConvexOn ℝ Set.univ F)
    {s : Set V} {x : V} (hdx : DifferentiableAt ℝ F x)
    (hgrad : ∀ y ∈ s, 0 ≤ fderiv ℝ F x (y - x)) :
    IsMinOn F s x := by
  intro y hy
  have hd := tendsto_rightSlope_line (v := y - x) hdx
  have hle : fderiv ℝ F x (y - x) ≤ F y - F x := by
    refine le_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ⟨ht0, ht1⟩
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hc := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [← hpt] at hc
    simp only [smul_eq_mul] at hc
    have hsub : F (x + t • (y - x)) - F x ≤ t * (F y - F x) := by linarith
    calc
      t⁻¹ * (F (x + t • (y - x)) - F x) ≤ t⁻¹ * (t * (F y - F x)) :=
        mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht0.le)
      _ = F y - F x := by rw [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
  exact le_of_sub_nonneg (le_trans (hgrad y hy) hle)

end BlockCoordinateDescent

end FirstOrderConvex

section CyclicBCD

variable {ι : Type u} {E : ι → Type v}

private lemma mem_pi_of_update [DecidableEq ι] {X : ∀ i, Set (E i)} {u : ∀ i, E i}
    (hu : u ∈ Set.pi Set.univ X) {i : ι} {y : E i} (hy : y ∈ X i) :
    Function.update u i y ∈ Set.pi Set.univ X := by
  intro j _
  by_cases hji : j = i
  · subst hji; simpa using hy
  · simpa [Function.update_of_ne hji] using hu j (Set.mem_univ j)

private lemma intermediate_mem_pi [DecidableEq ι] {X : ∀ i, Set (E i)} {F : (∀ i, E i) → ℝ}
    {m : ℕ} {e : Fin m ≃ ι} {z : ℕ → Fin (m + 1) → ∀ i, E i}
    (hz0 : ∀ k, z k 0 ∈ Set.pi Set.univ X)
    (hstep : ∀ k (s : Fin m), ∃ y ∈ X (e s),
      z k s.succ = Function.update (z k s.castSucc) (e s) y ∧
      IsMinOn (fun w ↦ F (Function.update (z k s.castSucc) (e s) w)) (X (e s)) y)
    (k : ℕ) (s : Fin (m + 1)) :
    z k s ∈ Set.pi Set.univ X := by
  induction s using Fin.induction with
  | zero => exact hz0 k
  | succ s ih =>
    obtain ⟨y, hyX, hzu, _⟩ := hstep k s
    rw [hzu]
    exact mem_pi_of_update ih hyX

private lemma intermediate_antitone [DecidableEq ι] {X : ∀ i, Set (E i)} {F : (∀ i, E i) → ℝ}
    {m : ℕ} {e : Fin m ≃ ι} {z : ℕ → Fin (m + 1) → ∀ i, E i}
    (hz0 : ∀ k, z k 0 ∈ Set.pi Set.univ X)
    (hstep : ∀ k (s : Fin m), ∃ y ∈ X (e s),
      z k s.succ = Function.update (z k s.castSucc) (e s) y ∧
      IsMinOn (fun w ↦ F (Function.update (z k s.castSucc) (e s) w)) (X (e s)) y)
    (k : ℕ) :
    Antitone (fun s : Fin (m + 1) ↦ F (z k s)) := by
  refine Fin.antitone_iff_succ_le.mpr fun s ↦ ?_
  obtain ⟨y, _, hzu, hmin⟩ := hstep k s
  have hmem : z k s.castSucc (e s) ∈ X (e s) :=
    intermediate_mem_pi hz0 hstep k s.castSucc (e s) (Set.mem_univ _)
  have hle := hmin hmem
  rw [Set.mem_ofPred_eq] at hle
  dsimp only at hle
  rw [Function.update_eq_self] at hle
  simpa [hzu] using hle

private lemma intermediate_coord_eq_of_le [DecidableEq ι] {m : ℕ} {e : Fin m ≃ ι}
    {z : ℕ → Fin (m + 1) → ∀ i, E i}
    (hstep : ∀ k (s : Fin m), ∃ y,
      z k s.succ = Function.update (z k s.castSucc) (e s) y)
    (k : ℕ) {j : Fin (m + 1)} {s : Fin m} (hjs : j.val ≤ s.val) :
    z k j (e s) = z k 0 (e s) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    obtain ⟨y, hzu⟩ := hstep k j
    have hj_lt : j.val < s.val := Nat.lt_of_succ_le hjs
    have hne : e s ≠ e j := e.injective.ne (Fin.ne_of_lt hj_lt).symm
    rw [hzu, Function.update_of_ne hne]
    exact ih hj_lt.le

private lemma exists_joint_subseq_pi [∀ i, TopologicalSpace (E i)]
    [∀ i, T2Space (E i)] [FirstCountableTopology (∀ i, E i)]
    {X : ∀ i, Set (E i)} (hX_comp : ∀ i, IsCompact (X i))
    {m : ℕ} (z : ℕ → Fin (m + 1) → ∀ i, E i)
    (hz_mem : ∀ k j, z k j ∈ Set.pi Set.univ X)
    {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀) {xLim : ∀ i, E i}
    (hxLim : Tendsto (fun n ↦ z (φ₀ n) 0) atTop (𝓝 xLim)) :
    ∃ (ψ : ℕ → ℕ) (zbar : Fin (m + 1) → ∀ i, E i),
      StrictMono ψ ∧
      zbar 0 = xLim ∧
      (∀ j, zbar j ∈ Set.pi Set.univ X) ∧
      (∀ j, Tendsto (fun n ↦ z (ψ n) j) atTop (𝓝 (zbar j))) := by
  classical
  have hpi : IsCompact (Set.pi Set.univ X) := isCompact_univ_pi hX_comp
  have hex : ∀ r : ℕ, r ≤ m + 1 →
      ∃ (ψ : ℕ → ℕ) (zbar : Fin (m + 1) → ∀ i, E i),
        StrictMono ψ ∧
        zbar 0 = xLim ∧
        (∀ j, zbar j ∈ Set.pi Set.univ X) ∧
        (∀ j : Fin (m + 1), j.val < r → Tendsto (fun n ↦ z (ψ n) j) atTop (𝓝 (zbar j))) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨φ₀, fun _ ↦ xLim, hφ₀, rfl, fun _ ↦ hpi.isClosed.mem_of_tendsto hxLim
        (Filter.Eventually.of_forall fun n ↦ hz_mem (φ₀ n) 0), fun j hj ↦ by omega⟩
    | succ r ih =>
      intro hr
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨φ₀, fun _ ↦ xLim, hφ₀, rfl, fun _ ↦ hpi.isClosed.mem_of_tendsto hxLim
          (Filter.Eventually.of_forall fun n ↦ hz_mem (φ₀ n) 0), fun j hj ↦ ?_⟩
        have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
        subst hj0
        exact hxLim
      · obtain ⟨ψ₁, zbar₁, hψ₁, hz0₁, hzmem₁, hconv₁⟩ := ih (by omega)
        let idx : Fin (m + 1) := ⟨r, hr⟩
        obtain ⟨w, hw_mem, α, hα, hw_conv⟩ :=
          hpi.tendsto_subseq (x := fun n ↦ z (ψ₁ n) idx) (fun n ↦ hz_mem (ψ₁ n) idx)
        refine ⟨ψ₁ ∘ α, Function.update zbar₁ idx w, hψ₁.comp hα, ?_, ?_, ?_⟩
        · have hidx_ne : (0 : Fin (m + 1)) ≠ idx := by
            intro h
            have : (0 : ℕ) = r := congrArg Fin.val h
            exact hr0 this.symm
          rw [Function.update_of_ne hidx_ne, hz0₁]
        · intro j
          by_cases hji : j = idx
          · subst hji; simpa using hw_mem
          · rw [Function.update_of_ne hji]; exact hzmem₁ j
        · intro j hj
          by_cases hji : j = idx
          · subst hji
            simpa [Function.comp_def] using hw_conv
          · have hjr : j.val < r := by
              have : j.val ≠ r := fun h ↦ hji (Fin.ext h)
              omega
            rw [Function.update_of_ne hji]
            exact (hconv₁ j hjr).comp hα.tendsto_atTop
  obtain ⟨ψ, zbar, hψ, hzbar0, hzbar_mem, hzbar_conv⟩ := hex (m + 1) le_rfl
  exact ⟨ψ, zbar, hψ, hzbar0, hzbar_mem, fun j ↦ hzbar_conv j j.isLt⟩

namespace BlockCoordinateDescent

/-- Every sequence in a finite product of compact sets admits at least one cluster point in the
product set. -/
theorem exists_mapClusterPt_of_isCompact [Finite ι] [∀ i, PseudoMetricSpace (E i)]
    {X : ∀ i, Set (E i)} (hX_comp : ∀ i, IsCompact (X i))
    {x : ℕ → ∀ i, E i} (hx_mem : ∀ k, x k ∈ Set.pi Set.univ X) :
    ∃ xLim ∈ Set.pi Set.univ X, MapClusterPt xLim atTop x := by
  have hpi : IsCompact (Set.pi Set.univ X) := isCompact_univ_pi hX_comp
  obtain ⟨xLim, hxLim_mem, φ, hφ, hconv⟩ := hpi.tendsto_subseq hx_mem
  refine ⟨xLim, hxLim_mem, ?_⟩
  rw [MapClusterPt]
  exact (ClusterPt.of_le_nhds hconv).mono (Filter.map_mono hφ.tendsto_atTop)

end BlockCoordinateDescent

variable [Fintype ι] [DecidableEq ι]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- A sequence `x : ℕ → ∀ i, E i` is a *cyclic block coordinate descent sequence* for an
objective `F : (∀ i, E i) → ℝ` over the product feasible set `Set.pi Set.univ X` if there exists a
block ordering `e : Fin (Fintype.card ι) ≃ ι` and intermediate block iterates
`z : ℕ → Fin (Fintype.card ι + 1) → ∀ i, E i` such that at each outer step `k`, `z k 0 = x k`,
`z k (Fin.last _) = x (k + 1)`, and each substep `s` updates block `e s` to a global minimizer
of `F` over `X (e s)` with all other blocks held fixed. -/
def IsCyclicBlockCoordinateSequence (X : ∀ i, Set (E i)) (F : (∀ i, E i) → ℝ)
    (x : ℕ → ∀ i, E i) : Prop :=
  ∃ (e : Fin (Fintype.card ι) ≃ ι)
    (z : ℕ → Fin (Fintype.card ι + 1) → ∀ i, E i),
    (∀ k, x k ∈ Set.pi Set.univ X) ∧
    (∀ k, z k 0 = x k) ∧
    (∀ k, z k (Fin.last (Fintype.card ι)) = x (k + 1)) ∧
    (∀ k (s : Fin (Fintype.card ι)),
      ∃ y ∈ X (e s),
        z k s.succ = Function.update (z k s.castSucc) (e s) y ∧
        IsMinOn (fun w ↦ F (Function.update (z k s.castSucc) (e s) w)) (X (e s)) y)

namespace BlockCoordinateDescent

/-- **Grippo--Sciandrone (2000) Proposition 6 (convex differentiable case)**: every cluster point
`xLim` of a cyclic block coordinate descent sequence `x` for a convex Fréchet-differentiable
objective `F` over a finite product `Set.pi Set.univ X` of compact convex sets in real normed
spaces belongs to `Set.pi Set.univ X` and is a global minimizer of `F` on `Set.pi Set.univ X`. -/
theorem isMinOn_of_mapClusterPt
    {X : ∀ i, Set (E i)} (hX_comp : ∀ i, IsCompact (X i)) (hX_conv : ∀ i, Convex ℝ (X i))
    {F : (∀ i, E i) → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F)
    {x : ℕ → ∀ i, E i} (hx_bcd : IsCyclicBlockCoordinateSequence X F x)
    {xLim : ∀ i, E i} (hx_clust : MapClusterPt xLim atTop x) :
    xLim ∈ Set.pi Set.univ X ∧ IsMinOn F (Set.pi Set.univ X) xLim := by
  set m := Fintype.card ι
  obtain ⟨e, z, hx_mem, hz0, hzlast, hstep⟩ := hx_bcd
  have hpi : IsCompact (Set.pi Set.univ X) := isCompact_univ_pi hX_comp
  have hz0_mem : ∀ k, z k 0 ∈ Set.pi Set.univ X := fun k ↦ by rw [hz0 k]; exact hx_mem k
  have hz_mem : ∀ k j, z k j ∈ Set.pi Set.univ X := intermediate_mem_pi hz0_mem hstep
  have hz_anti : ∀ k, Antitone (fun s : Fin (m + 1) ↦ F (z k s)) :=
    intermediate_antitone hz0_mem hstep
  have hx_anti : Antitone (fun k ↦ F (x k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hle := hz_anti k (Fin.zero_le (Fin.last m))
    dsimp only at hle
    rwa [hz0 k, hzlast k] at hle
  have hx_bdd : BddBelow (Set.range (fun k ↦ F (x k))) := by
    obtain ⟨B, hB⟩ := (hpi.image hF_diff.continuous).bddBelow
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hB ⟨x k, hx_mem k, rfl⟩
  set L := ⨅ k, F (x k)
  have hx_lim : Tendsto (fun k ↦ F (x k)) atTop (𝓝 L) := tendsto_atTop_ciInf hx_anti hx_bdd
  have hz_lim : ∀ j : Fin (m + 1), Tendsto (fun k ↦ F (z k j)) atTop (𝓝 L) := by
    intro j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hx_lim.comp (tendsto_add_atTop_nat 1)) hx_lim
      (fun k ↦ ?_) (fun k ↦ ?_)
    · have hle := hz_anti k (Fin.le_last j)
      dsimp only at hle ⊢
      rwa [hzlast k] at hle
    · have hle := hz_anti k (Fin.zero_le j)
      dsimp only at hle
      rwa [hz0 k] at hle
  obtain ⟨φ₀, hφ₀, hxLim_sub⟩ := subseq_tendsto_of_neBot hx_clust
  have hz0_sub : Tendsto (fun n ↦ z (φ₀ n) 0) atTop (𝓝 xLim) := by
    simpa [hz0, Function.comp_def] using hxLim_sub
  obtain ⟨ψ, zbar, hψ, hzbar0, hzbar_mem, hzbar_conv⟩ :=
    exists_joint_subseq_pi hX_comp z hz_mem hφ₀ hz0_sub
  have hxLim_mem : xLim ∈ Set.pi Set.univ X := hzbar0 ▸ hzbar_mem 0
  have hFzbar : ∀ j : Fin (m + 1), F (zbar j) = L := by
    intro j
    have h1 : Tendsto (fun n ↦ F (z (ψ n) j)) atTop (𝓝 (F (zbar j))) :=
      (hF_diff.continuous.tendsto (zbar j)).comp (hzbar_conv j)
    have h2 : Tendsto (fun n ↦ F (z (ψ n) j)) atTop (𝓝 L) :=
      (hz_lim j).comp hψ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hzbar_submin : ∀ (s : Fin m) {w : E (e s)}, w ∈ X (e s) →
      L ≤ F (Function.update (zbar s.castSucc) (e s) w) := by
    intro s w hw
    have h_lhs : Tendsto (fun n ↦ F (z (ψ n) s.succ)) atTop (𝓝 L) :=
      (hz_lim s.succ).comp hψ.tendsto_atTop
    have h_upd_cont : Continuous (fun u : ∀ i, E i ↦ Function.update u (e s) w) := by
      refine continuous_pi fun i ↦ ?_
      by_cases his : i = e s
      · subst his; simp [continuous_const]
      · simp [Function.update_of_ne his, continuous_apply i]
    have h_rhs : Tendsto (fun n ↦ F (Function.update (z (ψ n) s.castSucc) (e s) w)) atTop
        (𝓝 (F (Function.update (zbar s.castSucc) (e s) w))) :=
      ((hF_diff.continuous.comp h_upd_cont).tendsto (zbar s.castSucc)).comp
        (hzbar_conv s.castSucc)
    refine le_of_tendsto_of_tendsto h_lhs h_rhs (Filter.Eventually.of_forall fun n ↦ ?_)
    obtain ⟨y, _, hzu, hmin⟩ := hstep (ψ n) s
    dsimp only
    rw [hzu]
    exact hmin hw
  have hzbar_grad : ∀ j : Fin (m + 1), fderiv ℝ F (zbar j) = fderiv ℝ F xLim := by
    intro j
    induction j using Fin.induction with
    | zero => rw [hzbar0]
    | succ s ih =>
      have hsucc_eq : zbar s.succ =
          Function.update (zbar s.castSucc) (e s) (zbar s.succ (e s)) := by
        ext i
        by_cases his : i = e s
        · subst his; simp
        · rw [Function.update_of_ne his]
          have hseq : ∀ n, z (ψ n) s.succ i = z (ψ n) s.castSucc i := by
            intro n
            obtain ⟨y, _, hzu, _⟩ := hstep (ψ n) s
            rw [hzu, Function.update_of_ne his]
          exact tendsto_nhds_unique (((continuous_apply i).tendsto _).comp (hzbar_conv s.succ))
            ((((continuous_apply i).tendsto _).comp (hzbar_conv s.castSucc)).congr'
              (Filter.Eventually.of_forall fun n ↦ (hseq n).symm))
      set wmid : E (e s) :=
        (1 / 2 : ℝ) • (zbar s.castSucc (e s) + zbar s.succ (e s))
      have hwmid_mem : wmid ∈ X (e s) := by
        have h1 : zbar s.castSucc (e s) ∈ X (e s) := hzbar_mem s.castSucc (e s) (Set.mem_univ _)
        have h2 : zbar s.succ (e s) ∈ X (e s) := hzbar_mem s.succ (e s) (Set.mem_univ _)
        have hcomb := hX_conv (e s) h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simpa [wmid, smul_add] using hcomb
      have hmid_upd : Function.update (zbar s.castSucc) (e s) wmid =
          (1 / 2 : ℝ) • (zbar s.castSucc + zbar s.succ) := by
        ext i
        by_cases his : i = e s
        · subst his; simp [wmid]
        · rw [Function.update_of_ne his]
          have hcoord : zbar s.succ i = zbar s.castSucc i := by
            rw [hsucc_eq, Function.update_of_ne his]
          simp only [Pi.smul_apply, Pi.add_apply, hcoord]
          module
      have hge : L ≤ F ((1 / 2 : ℝ) • (zbar s.castSucc + zbar s.succ)) := by
        rw [← hmid_upd]
        exact hzbar_submin s hwmid_mem
      have hle : F ((1 / 2 : ℝ) • (zbar s.castSucc + zbar s.succ)) ≤ L := by
        have hc := hF_conv.2 (Set.mem_univ (zbar s.castSucc)) (Set.mem_univ (zbar s.succ))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        rw [← smul_add] at hc
        simp only [smul_eq_mul] at hc
        linarith [hFzbar s.castSucc, hFzbar s.succ]
      have heq_grad := gradient_eq_of_convexOn_eq_midpoint hF_conv
        (hF_diff (zbar s.castSucc)) (hF_diff (zbar s.succ))
        (hF_diff ((1 / 2 : ℝ) • (zbar s.castSucc + zbar s.succ)))
        ((hFzbar s.castSucc).trans (hFzbar s.succ).symm)
        ((le_antisymm hle hge).trans (hFzbar s.castSucc).symm)
      exact heq_grad.symm.trans ih
  have hzbar_coord : ∀ s : Fin m, zbar s.castSucc (e s) = xLim (e s) := by
    intro s
    have hseq : ∀ n, z (ψ n) s.castSucc (e s) = z (ψ n) 0 (e s) :=
      fun n ↦ intermediate_coord_eq_of_le (fun k t ↦ by
        obtain ⟨y, _, hzu, _⟩ := hstep k t; exact ⟨y, hzu⟩) (ψ n) le_rfl
    have heq := tendsto_nhds_unique
      (((continuous_apply (e s)).tendsto _).comp (hzbar_conv s.castSucc))
      ((((continuous_apply (e s)).tendsto _).comp (hzbar_conv 0)).congr'
        (Filter.Eventually.of_forall fun n ↦ (hseq n).symm))
    rwa [hzbar0] at heq
  refine ⟨hxLim_mem, isMinOn_of_convexOn_fderiv_nonneg hF_conv (hF_diff xLim) fun y hy ↦ ?_⟩
  have hblock_vi : ∀ s : Fin m, 0 ≤ fderiv ℝ F xLim (Pi.single (e s) (y (e s) - xLim (e s))) := by
    intro s
    have hd := tendsto_rightSlope_line (v := Pi.single (e s) (y (e s) - xLim (e s)))
      (hF_diff (zbar s.castSucc))
    have hnonneg :
        0 ≤ fderiv ℝ F (zbar s.castSucc) (Pi.single (e s) (y (e s) - xLim (e s))) := by
      refine ge_of_tendsto hd ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ⟨ht0, ht1⟩
      set wt : E (e s) := (1 - t) • zbar s.castSucc (e s) + t • y (e s)
      have hwt_mem : wt ∈ X (e s) :=
        hX_conv (e s) (hzbar_mem s.castSucc (e s) (Set.mem_univ _)) (hy (e s) (Set.mem_univ _))
          (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hline_eq : zbar s.castSucc + t • Pi.single (e s) (y (e s) - xLim (e s)) =
          Function.update (zbar s.castSucc) (e s) wt := by
        ext i
        by_cases his : i = e s
        · subst his
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Function.update_self, wt]
          rw [hzbar_coord s]
          module
        · simp [Function.update_of_ne his, Pi.single_eq_of_ne his]
      rw [hline_eq, hFzbar s.castSucc]
      have hge := hzbar_submin s hwt_mem
      exact mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr hge)
    rwa [hzbar_grad s.castSucc] at hnonneg
  have hdecomp : y - xLim = ∑ s : Fin m, Pi.single (e s) (y (e s) - xLim (e s)) := by
    rw [Equiv.sum_comp e (fun i ↦ Pi.single i (y i - xLim i))]
    ext i
    simp [Finset.sum_apply]
  rw [hdecomp, map_sum]
  exact Finset.sum_nonneg fun s _ ↦ hblock_vi s

/-- Every cyclic block coordinate descent sequence for a convex Fréchet-differentiable objective
`F` over a finite product `Set.pi Set.univ X` of compact convex sets in real normed spaces admits a
global minimizer as a cluster point. -/
theorem exists_globalMinimizer_of_cyclicBCD
    {X : ∀ i, Set (E i)} (hX_comp : ∀ i, IsCompact (X i)) (hX_conv : ∀ i, Convex ℝ (X i))
    {F : (∀ i, E i) → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F)
    {x : ℕ → ∀ i, E i} (hx_bcd : IsCyclicBlockCoordinateSequence X F x) :
    ∃ xLim ∈ Set.pi Set.univ X, MapClusterPt xLim atTop x ∧ IsMinOn F (Set.pi Set.univ X) xLim := by
  obtain ⟨e, z, hx_mem, hz0, hzlast, hstep⟩ := hx_bcd
  obtain ⟨xLim, _, hx_clust⟩ := exists_mapClusterPt_of_isCompact hX_comp hx_mem
  obtain ⟨hxLim_mem, hxLim_min⟩ := isMinOn_of_mapClusterPt hX_comp hX_conv hF_conv hF_diff
    ⟨e, z, hx_mem, hz0, hzlast, hstep⟩ hx_clust
  exact ⟨xLim, hxLim_mem, hx_clust, hxLim_min⟩

end BlockCoordinateDescent

end CyclicBCD

end Optimization
