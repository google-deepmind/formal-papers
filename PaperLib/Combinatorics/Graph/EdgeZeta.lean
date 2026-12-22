/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.PrimeCycle
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Edge, Metric, and Ihara Zeta Functions and the Stark--Terras Determinant Formula

This module defines the edge, metric, and Ihara zeta functions of a universe-polymorphic Serre
graph `Γ : TauCeti.SerreGraph` as genuine Euler products (`∏'`) over `Γ.PrimeCycle`, introduces
the weighted Hashimoto (oriented-edge transition) matrix and its determinant reciprocals, and
proves the Stark--Terras two-term determinant formula relating the convergent Euler product to
`det (I - W)⁻¹`.

## Main declarations

* `TauCeti.SerreGraph.edgeZeta`, `TauCeti.SerreGraph.metricZeta`,
  `TauCeti.SerreGraph.iharaZeta`: Euler products over `Γ.PrimeCycle` for edge-transition weights,
  metric edge lengths, and combinatorial cycle lengths.
* `TauCeti.SerreGraph.cpow_metricLength_eq_edgeNorm`, `TauCeti.SerreGraph.metricZeta_eq_edgeZeta`,
  `TauCeti.SerreGraph.iharaZeta_eq_metricZeta_one`: specialization hierarchy from `edgeZeta` to
  `metricZeta` and `iharaZeta`.
* `TauCeti.SerreGraph.hashimotoMatrix`, `TauCeti.SerreGraph.edgeZetaInv`,
  `TauCeti.SerreGraph.metricZetaInv`, `TauCeti.SerreGraph.iharaZetaInvPoly`,
  `TauCeti.SerreGraph.iharaZetaInv`: the weighted Hashimoto matrix and polynomial/complex
  determinant reciprocals.
* `TauCeti.SerreGraph.edgeZeta_starkTerras`, `TauCeti.SerreGraph.metricZeta_starkTerras`,
  `TauCeti.SerreGraph.iharaZeta_starkTerras`: Stark--Terras two-term determinant identities.
* `TauCeti.SerreGraph.isEmpty_primeCycle_segment`, `TauCeti.SerreGraph.segment_edgeZeta_witness`,
  `TauCeti.SerreGraph.rose_unit_edgeZeta_witness`: concrete witnesses on `segment` and `rose Unit`.

## References

* Mariia Vetluzhskikh, Dmitry Zakharov, *Critical groups in harmonic abelian quotients*,
  arXiv:2409.04629 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

universe u v

namespace TauCeti.SerreGraph

/-! ### Edge, Metric, and Ihara Zeta Functions (Euler Products) and Reciprocals -/

section ZetaDefinitions

variable (Γ : SerreGraph.{u, v})

/-- The edge zeta function `ζ_E(w, Γ) = ∏_{P ∈ 𝔓(Γ)} (1 - N_E(P, w))⁻¹` as an Euler product. -/
noncomputable def edgeZeta (w : Γ.E → Γ.E → ℂ) : ℂ := ∏' P : Γ.PrimeCycle, (1 - P.edgeNorm w)⁻¹

/-- Definitional unfolding of `TauCeti.SerreGraph.edgeZeta`. -/
theorem edgeZeta_def (w : Γ.E → Γ.E → ℂ) :
    Γ.edgeZeta w = ∏' P : Γ.PrimeCycle, (1 - P.edgeNorm w)⁻¹ := by rfl

/-- The metric zeta function `ζ_M(s, x; Γ) = ∏_{P ∈ 𝔓(Γ)} (1 - s^{ℓ_x(P)})⁻¹`. -/
noncomputable def metricZeta (s : ℂ) (x : Γ.Edge → ℂ) : ℂ :=
  ∏' P : Γ.PrimeCycle, (1 - s ^ P.metricLength x)⁻¹

/-- Definitional unfolding of `TauCeti.SerreGraph.metricZeta`. -/
theorem metricZeta_def (s : ℂ) (x : Γ.Edge → ℂ) :
    Γ.metricZeta s x = ∏' P : Γ.PrimeCycle, (1 - s ^ P.metricLength x)⁻¹ := by rfl

/-- The Ihara zeta function `ζ_Γ(s) = ∏_{P ∈ 𝔓(Γ)} (1 - s^{|P|})⁻¹` as an Euler product. -/
noncomputable def iharaZeta (s : ℂ) : ℂ := ∏' P : Γ.PrimeCycle, (1 - s ^ P.length)⁻¹

/-- Definitional unfolding of `TauCeti.SerreGraph.iharaZeta`. -/
theorem iharaZeta_def (s : ℂ) : Γ.iharaZeta s = ∏' P : Γ.PrimeCycle, (1 - s ^ P.length)⁻¹ := by rfl

/-- For `s ≠ 0`, `s ^ P.metricLength x` coincides with the multiplicative edge norm for weight
`w e _ = s ^ x (Γ.edge e)`. -/
theorem cpow_metricLength_eq_edgeNorm {s : ℂ} (hs : s ≠ 0) (x : Γ.Edge → ℂ)
    (P : Γ.PrimeCycle) : s ^ P.metricLength x = P.edgeNorm (fun e _ ↦ s ^ x (Γ.edge e)) := by
  induction P using PrimeCycle.ind with
  | _ C =>
    rw [PrimeCycle.metricLength_mk, PrimeCycle.edgeNorm_mk, RootedClosedWalk.edgeNorm_def]
    induction (Finset.univ : Finset (Fin C.val.len)) using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Complex.cpow_add _ _ hs, ih]

/-- For `s ≠ 0`, `Γ.metricZeta s x` specializes `Γ.edgeZeta` at `w e _ = s ^ x (Γ.edge e)`. -/
theorem metricZeta_eq_edgeZeta {s : ℂ} (hs : s ≠ 0) (x : Γ.Edge → ℂ) :
    Γ.metricZeta s x = Γ.edgeZeta (fun e _ ↦ s ^ x (Γ.edge e)) := by
  dsimp [metricZeta, edgeZeta]; congr 1; ext P; rw [Γ.cpow_metricLength_eq_edgeNorm hs x P]

/-- Setting edge weights identically equal to `1` specializes `Γ.metricZeta` to `Γ.iharaZeta`. -/
theorem iharaZeta_eq_metricZeta_one (s : ℂ) : Γ.iharaZeta s = Γ.metricZeta s (fun _ ↦ 1) := by
  dsimp [iharaZeta, metricZeta]; congr 1; ext P
  induction P using PrimeCycle.ind with
  | _ C => rw [PrimeCycle.length_mk, PrimeCycle.metricLength_mk]; simp

/-- The weighted Hashimoto (oriented-edge adjacency) matrix `W` indexed by `Γ.E × Γ.E`, with
entry `w e f` when `Γ.tgt e = Γ.src f` and `f ≠ Γ.rev e`, and `0` otherwise. -/
noncomputable def hashimotoMatrix {R : Type*} [Zero R] (w : Γ.E → Γ.E → R) : Matrix Γ.E Γ.E R :=
  fun e f ↦ by classical exact if Γ.tgt e = Γ.src f ∧ f ≠ Γ.rev e then w e f else 0

/-- Entry formula for `TauCeti.SerreGraph.hashimotoMatrix`. -/
@[simp, grind =]
theorem hashimotoMatrix_apply {R : Type*} [Zero R] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (w : Γ.E → Γ.E → R) (e f : Γ.E) :
    Γ.hashimotoMatrix w e f = if Γ.tgt e = Γ.src f ∧ f ≠ Γ.rev e then w e f else 0 := by
  dsimp only [hashimotoMatrix]; convert rfl

/-- The determinant reciprocal `det (I - W)` of the edge zeta function on a finite-dart graph. -/
noncomputable def edgeZetaInv [Finite Γ.E] {R : Type*} [CommRing R] (w : Γ.E → Γ.E → R) : R := by
  classical let _ : Fintype Γ.E := Fintype.ofFinite Γ.E; exact (1 - Γ.hashimotoMatrix w).det

/-- Explicit determinant formula for `TauCeti.SerreGraph.edgeZetaInv`. -/
theorem edgeZetaInv_eq [Fintype Γ.E] [DecidableEq Γ.E] {R : Type*} [CommRing R]
    (w : Γ.E → Γ.E → R) : Γ.edgeZetaInv w = (1 - Γ.hashimotoMatrix w).det := by
  classical
  dsimp only [edgeZetaInv]; rw [Subsingleton.elim (Fintype.ofFinite Γ.E) ‹Fintype Γ.E›]
  congr 1; apply Matrix.ext; intro e f; simp only [Matrix.sub_apply, Matrix.one_apply]
  by_cases hef : e = f <;> simp [hef]

/-- The determinant reciprocal `det (I - W_x(s))` of the metric zeta function. -/
noncomputable def metricZetaInv [Finite Γ.E] (s : ℂ) (x : Γ.Edge → ℂ) : ℂ :=
  Γ.edgeZetaInv (fun e _ ↦ s ^ x (Γ.edge e))

/-- Definitional unfolding of `TauCeti.SerreGraph.metricZetaInv`. -/
theorem metricZetaInv_def [Finite Γ.E] (s : ℂ) (x : Γ.Edge → ℂ) :
    Γ.metricZetaInv s x = Γ.edgeZetaInv (fun e _ ↦ s ^ x (Γ.edge e)) := by rfl

/-- `Γ.metricZetaInv s x` specializes `Γ.edgeZetaInv` at `w e _ = s ^ x (Γ.edge e)`. -/
theorem metricZetaInv_eq_edgeZetaInv [Finite Γ.E] (s : ℂ) (x : Γ.Edge → ℂ) :
    Γ.metricZetaInv s x = Γ.edgeZetaInv (fun e _ ↦ s ^ x (Γ.edge e)) := Γ.metricZetaInv_def s x

/-- The integer Ihara zeta reciprocal polynomial `det (I - X W_1) ∈ ℤ[X]`. -/
noncomputable def iharaZetaInvPoly [Finite Γ.E] : Polynomial ℤ :=
  Γ.edgeZetaInv (fun _ _ ↦ Polynomial.X)

/-- Definitional unfolding of `TauCeti.SerreGraph.iharaZetaInvPoly`. -/
theorem iharaZetaInvPoly_def [Finite Γ.E] :
    Γ.iharaZetaInvPoly = Γ.edgeZetaInv (fun _ _ ↦ Polynomial.X) := by rfl

/-- The complex Ihara zeta reciprocal `det (I - s W_1)`. -/
noncomputable def iharaZetaInv [Finite Γ.E] (s : ℂ) : ℂ := Γ.edgeZetaInv (fun _ _ ↦ s)

/-- Definitional unfolding of `TauCeti.SerreGraph.iharaZetaInv`. -/
theorem iharaZetaInv_def [Finite Γ.E] (s : ℂ) :
    Γ.iharaZetaInv s = Γ.edgeZetaInv (fun _ _ ↦ s) := by rfl

/-- Evaluating `Γ.iharaZetaInvPoly` at `s : ℂ` gives `Γ.iharaZetaInv s`. -/
theorem iharaZetaInv_eq_aeval_iharaZetaInvPoly [Finite Γ.E] (s : ℂ) :
    Γ.iharaZetaInv s = Polynomial.aeval s Γ.iharaZetaInvPoly := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  rw [Γ.iharaZetaInv_def, Γ.iharaZetaInvPoly_def, Γ.edgeZetaInv_eq, Γ.edgeZetaInv_eq,
    AlgHom.map_det (Polynomial.aeval s)]
  congr 1; ext e f
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    map_sub, hashimotoMatrix_apply]
  split_ifs <;> simp

/-- Setting `x = 1` specializes `Γ.metricZetaInv s x` to `Γ.iharaZetaInv s`. -/
theorem iharaZetaInv_eq_metricZetaInv_one [Finite Γ.E] (s : ℂ) :
    Γ.iharaZetaInv s = Γ.metricZetaInv s (fun _ ↦ 1) := by
  rw [Γ.iharaZetaInv_def, Γ.metricZetaInv_def]; congr 1; ext e f; simp

end ZetaDefinitions

/-! ### Stark--Terras Two-Term Determinant Formula -/

section StarkTerras

private lemma pow_succ_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (W : Matrix n n R) (m : ℕ) (a b : n) :
    (W ^ (m + 1)) a b = ∑ f : Fin (m + 1) → n, (if f 0 = a then 1 else 0) *
      (∏ i : Fin m, W (f i.castSucc) (f i.succ)) * W (f (Fin.last m)) b := by
  induction m generalizing b with
  | zero =>
    simp only [Nat.zero_add, pow_one]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) n) _
      (fun x : n ↦ (if x = a then 1 else 0) * W x b) fun _ ↦ by simp]; simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, Finset.sum_mul]; rw [Finset.sum_comm]
    let eqv : (Fin (m + 1) → n) × n ≃ (Fin (m + 2) → n) :=
      { toFun p := Fin.snoc p.1 p.2, invFun g := (Fin.init g, g (Fin.last (m + 1)))
        left_inv p := by ext i <;> simp [Fin.init]
        right_inv g := Fin.snoc_init_self g }
    symm; rw [← eqv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have h0 : Fin.snoc (α := fun _ ↦ n) f c 0 = f 0 := by simp
    have hlast : Fin.snoc (α := fun _ ↦ n) f c (Fin.last (m + 1)) = c :=
      Fin.snoc_last (α := fun _ ↦ n) c f
    change ((if eqv (f, c) 0 = a then 1 else 0) * (∏ i : Fin (m + 1),
        W (eqv (f, c) i.castSucc) (eqv (f, c) i.succ)) * W (eqv (f, c) (Fin.last (m + 1))) b) = _
    rw [show eqv (f, c) = Fin.snoc (α := fun _ ↦ n) f c from rfl, h0, hlast,
      Fin.prod_univ_castSucc]
    have hprod : (∏ i : Fin m, W (Fin.snoc (α := fun _ ↦ n) f c i.castSucc.castSucc)
          (Fin.snoc (α := fun _ ↦ n) f c i.castSucc.succ)) =
        ∏ i : Fin m, W (f i.castSucc) (f i.succ) := Finset.prod_congr rfl fun i _ ↦ by
      rw [Fin.snoc_castSucc (α := fun _ ↦ n) c f i.castSucc,
        show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl,
        Fin.snoc_castSucc (α := fun _ ↦ n) c f i.succ]
    have hmid : W (Fin.snoc (α := fun _ ↦ n) f c (Fin.last m).castSucc)
          (Fin.snoc (α := fun _ ↦ n) f c (Fin.last m).succ) = W (f (Fin.last m)) c := by
      rw [Fin.snoc_castSucc (α := fun _ ↦ n) c f (Fin.last m), Fin.succ_last, hlast]
    rw [hprod, hmid]; ring

private lemma trace_hashimoto_pow_eq_sum_walks (Γ : SerreGraph.{u, v}) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (w : Γ.E → Γ.E → ℂ) (m : ℕ) :
    ((Γ.hashimotoMatrix w) ^ (m + 1)).trace = ∑ g : Fin (m + 1) → Γ.E,
      if (∀ i : Fin (m + 1),
        Γ.tgt (g i) = Γ.src (g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) ∧
        g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ ≠ Γ.rev (g i))
      then ∏ i : Fin (m + 1),
        w (g i) (g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) else 0 := by
  change (∑ e : Γ.E, ((Γ.hashimotoMatrix w) ^ (m + 1)) e e) = _
  rw [Finset.sum_congr rfl fun e _ ↦ pow_succ_apply (Γ.hashimotoMatrix w) m e e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_eq_single (g 0) (fun e _ he ↦ by simp [he.symm]) (by simp)]
  simp only [↓reduceIte, one_mul]
  have hprod : (∏ i : Fin m, Γ.hashimotoMatrix w (g i.castSucc) (g i.succ)) *
      Γ.hashimotoMatrix w (g (Fin.last m)) (g 0) = ∏ i : Fin (m + 1),
        Γ.hashimotoMatrix w (g i) (g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) := by
    rw [Fin.prod_univ_castSucc]; congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show (⟨(i.castSucc.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
          i.succ from Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)]
    · rw [show (⟨((Fin.last m).val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
        0 from Fin.ext (by simp [Fin.last])]
  rw [hprod]; split_ifs with hg
  · exact Finset.prod_congr rfl fun i _ ↦ by
      rw [hashimotoMatrix_apply]; exact ite_eq_left_iff.mpr fun h ↦ (h (hg i)).elim
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (m + 1),
        ¬(Γ.tgt (g i) = Γ.src (g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) ∧
          g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ ≠ Γ.rev (g i)) := by
      by_contra hall; exact hg fun i ↦ by_contra fun hi ↦ hall ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
      rw [hashimotoMatrix_apply]; exact ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim

section OperatorNorm

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_det_one_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (z : ℂ) (hzW : ‖z • W‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ (1 - w • W).det) (-((1 - z • W).adjugate * W).trace) z := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hzW
  let uinv : Matrix n n ℂ := ↑u⁻¹
  have hu_mul : uinv * (1 - z • W) = 1 := hu ▸ Units.inv_mul u
  have hmul_u : (1 - z • W) * uinv = 1 := hu ▸ Units.mul_inv u
  have hdet_eq : ∀ t : ℂ, (1 - (z + t) • W).det =
      (1 - z • W).det * (1 + t • (-uinv * W)).det := fun t ↦ by
    rw [← Matrix.det_mul]; congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, hmul_u, Matrix.one_mul, smul_neg, add_smul, sub_add_eq_sub_sub,
      sub_eq_add_neg]
  have hd1 : HasDerivAt (fun t : ℂ ↦ (1 - (z + t) • W).det)
      ((1 - z • W).det * (-uinv * W).trace) 0 :=
    ((Matrix.hasDerivAt_det_one_add_smul (-uinv * W)).const_mul
      (1 - z • W).det).congr_of_eventuallyEq (Filter.Eventually.of_forall hdet_eq)
  have hd2 : HasDerivAt (fun w : ℂ ↦ (1 - w • W).det) ((1 - z • W).det * (-uinv * W).trace) z :=
    ((hd1.comp_of_eq z ((hasDerivAt_id z).sub_const z) (sub_self z).symm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by dsimp; rw [add_sub_cancel])).congr_deriv (mul_one _)
  refine hd2.congr_deriv ?_
  have hadj : (1 - z • W).adjugate = (1 - z • W).det • uinv := by
    calc (1 - z • W).adjugate = (uinv * (1 - z • W)) * (1 - z • W).adjugate := by
          rw [hu_mul, Matrix.one_mul]
      _ = uinv * ((1 - z • W).det • 1) := by rw [Matrix.mul_assoc, Matrix.mul_adjugate]
      _ = (1 - z • W).det • uinv := by simp
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.neg_mul, Matrix.trace_neg,
    mul_neg]

private lemma det_one_sub_eq_exp_neg_tsum_trace {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (hW : ∀ i : n, (∑ j : n, ‖W i j‖) < 1) :
    (1 - W).det = Complex.exp (-∑' m : ℕ, (W ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ)) := by
  by_cases hne : Nonempty n
  · have _ : NormOneClass (Matrix n n ℂ) := Matrix.linfty_opNormOneClass
    have hnormW : ‖W‖ < 1 := by
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast (Finset.sup_lt_iff zero_lt_one).mpr fun i _ ↦ by
        rw [← NNReal.coe_lt_coe, NNReal.coe_one, NNReal.coe_sum]; exact hW i
    have hnonneg : 0 ≤ ‖W‖ := norm_nonneg W
    let r : ℝ := (1 + ‖W‖) / 2
    let R : ℝ := if ‖W‖ = 0 then 2 else r / ‖W‖
    let ρ : ℝ := if ‖W‖ = 0 then 1 / 2 else (‖W‖ + r) / 2
    have hR1 : 1 < R := by
      dsimp [R, r]; split_ifs with h0
      · norm_num
      · rw [one_lt_div (lt_of_le_of_ne hnonneg (Ne.symm h0))]; linarith
    have hρ0 : 0 ≤ ρ := by dsimp [ρ, r]; split_ifs <;> linarith
    have hρ1 : ρ < 1 := by dsimp [ρ, r]; split_ifs <;> linarith
    let S : Set ℂ := Metric.ball (0 : ℂ) ((1 + R) / 2)
    have h0_mem : (0 : ℂ) ∈ S := Metric.mem_ball_self (by linarith)
    have h1_mem : (1 : ℂ) ∈ S := by rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith
    have hzW_bound : ∀ z ∈ S, ‖z‖ * ‖W‖ ≤ ρ := fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz
      by_cases h0 : ‖W‖ = 0
      · simp [ρ, h0]
      · simp only [R, ρ, h0, ↓reduceIte] at hz ⊢
        have hz' := mul_lt_mul_of_pos_right hz (lt_of_le_of_ne hnonneg (Ne.symm h0))
        have heq : ((1 + r / ‖W‖) / 2) * ‖W‖ = (‖W‖ + r) / 2 := by field_simp [h0]
        linarith
    let cardN : ℝ := (Fintype.card n : ℝ)
    have htrace_le : ∀ A : Matrix n n ℂ, ‖A.trace‖ ≤ cardN * ‖A‖ := fun A ↦ by
      calc ‖∑ i : n, A i i‖ ≤ ∑ i : n, ‖A i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : n, ‖A‖ := Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_linfty_opNorm A i i
        _ = cardN * ‖A‖ := by simp [cardN]
    let g : ℕ → ℂ → ℂ := fun m z ↦ z ^ (m + 1) * (W ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ)
    let g' : ℕ → ℂ → ℂ := fun m z ↦ z ^ m * (W ^ (m + 1)).trace
    have hg_deriv : ∀ m z, z ∈ S → HasDerivAt (g m) (g' m z) z := fun m z _ ↦ by
      have hd : HasDerivAt (fun w : ℂ ↦ w ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * z ^ m) z := by
        simpa using hasDerivAt_pow (m + 1) z
      have hne0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact ((hd.mul_const _).div_const _).congr_deriv (by dsimp [g']; field_simp [hne0])
    have hg'_bound : ∀ m z, z ∈ S → ‖g' m z‖ ≤ cardN * ρ ^ m := fun m z hz ↦ by
      dsimp [g']; rw [norm_mul, norm_pow]
      calc ‖z‖ ^ m * ‖(W ^ (m + 1)).trace‖
          ≤ ‖z‖ ^ m * (cardN * ‖W ^ (m + 1)‖) :=
            mul_le_mul_of_nonneg_left (htrace_le _) (by positivity)
        _ ≤ ‖z‖ ^ m * (cardN * ‖W‖ ^ (m + 1)) := by gcongr; exact norm_pow_le W (m + 1)
        _ = cardN * ((‖z‖ * ‖W‖) ^ m * ‖W‖) := by rw [pow_succ, mul_pow]; ring
        _ ≤ cardN * (ρ ^ m * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_pow_left₀ (by positivity) (hzW_bound z hz) m)
              (le_of_lt hnormW) hnonneg (pow_nonneg hρ0 m)) (Nat.cast_nonneg _)
        _ = cardN * ρ ^ m := by ring
    have hF_deriv : ∀ z ∈ S, HasDerivAt (fun w ↦ ∑' m : ℕ, g m w) (∑' m : ℕ, g' m z) z :=
      fun z hz ↦ hasDerivAt_tsum_of_isPreconnected
        ((summable_geometric_of_lt_one hρ0 hρ1).mul_left cardN) Metric.isOpen_ball
        (convex_ball (0 : ℂ) ((1 + R) / 2)).isPreconnected hg_deriv hg'_bound h0_mem
        (by simp [g]) hz
    let H : ℂ → ℂ := fun z ↦ (1 - z • W).det * Complex.exp (∑' m : ℕ, g m z)
    have hH_deriv : ∀ z ∈ S, HasDerivAt H 0 z := fun z hz ↦ by
      have hzW_lt1 : ‖z • W‖ < 1 := by rw [norm_smul]; exact lt_of_le_of_lt (hzW_bound z hz) hρ1
      have hgeom := hasSum_geom_series_inverse (z • W) hzW_lt1
      let U : Matrix n n ℂ := ∑' m : ℕ, (z • W) ^ m
      have hinv : U * (1 - z • W) = 1 := by
        have := Ring.inverse_mul_cancel (1 - z • W) (isUnit_one_sub_of_norm_lt_one hzW_lt1)
        rwa [← hgeom.tsum_eq] at this
      have hadj : (1 - z • W).adjugate * W = (1 - z • W).det • (U * W) := by
        calc (1 - z • W).adjugate * W
            = ((U * (1 - z • W)) * (1 - z • W).adjugate) * W := by rw [hinv, Matrix.one_mul]
          _ = (U * ((1 - z • W).det • 1)) * W := by
              rw [Matrix.mul_assoc U (1 - z • W) (1 - z • W).adjugate, Matrix.mul_adjugate]
          _ = (1 - z • W).det • (U * W) := by simp
      have htrace_eq : ((1 - z • W).adjugate * W).trace =
          (1 - z • W).det * (∑' m : ℕ, g' m z) := by
        rw [hadj, Matrix.trace_smul, smul_eq_mul]; congr 1
        let mulR : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
          LinearMap.mkContinuous (LinearMap.mulRight ℂ W) ‖W‖ fun A ↦ by
            simpa [mul_comm] using Matrix.linfty_opNorm_mul A W
        let trL : Matrix n n ℂ →L[ℂ] ℂ :=
          LinearMap.mkContinuous (Matrix.traceLinearMap n ℂ ℂ) cardN htrace_le
        change (trL.comp mulR) (∑' m : ℕ, (z • W) ^ m) = _
        rw [(trL.comp mulR).map_tsum hgeom.summable]
        refine tsum_congr fun m ↦ ?_
        change ((z • W) ^ m * W).trace = z ^ m * (W ^ (m + 1)).trace
        rw [smul_pow, Matrix.smul_mul, Matrix.trace_smul, ← pow_succ, smul_eq_mul]
      have hd := hasDerivAt_det_one_sub_smul W z hzW_lt1
      rw [htrace_eq] at hd
      exact (hd.mul (hF_deriv z hz).cexp).congr_deriv (by ring)
    have hH10 : H 1 = H 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) ((1 + R) / 2)).isPreconnected
      (fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hH_deriv z hz).deriv) h1_mem h0_mem
    have hH0 : H 0 = 1 := by dsimp [H, g]; simp
    have hH1 : H 1 = (1 - W).det *
        Complex.exp (∑' m : ℕ, (W ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ)) := by dsimp [H, g]; simp
    rw [hH1, hH0] at hH10
    calc (1 - W).det = (1 - W).det *
            Complex.exp (∑' m : ℕ, (W ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ)) *
            Complex.exp (-∑' m : ℕ, (W ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (-∑' m : ℕ, (W ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ)) := by
          rw [hH10, one_mul]
  · rw [not_nonempty_iff] at hne; simp

end OperatorNorm

private lemma darts_eq_of_walk_eq' {Γ : SerreGraph.{u, v}} {C₁ C₂ : Γ.RootedClosedWalk}
    (h : C₁ = C₂) (k : ℕ) (hk₁ : k < C₁.len) (hk₂ : k < C₂.len) :
    C₁.darts ⟨k, hk₁⟩ = C₂.darts ⟨k, hk₂⟩ := by subst h; rfl

private noncomputable def primeCycleRep {Γ : SerreGraph.{u, v}} (P : Γ.PrimeCycle) :
    Γ.PrimitiveClosedWalk := Classical.choose (PrimeCycle.mk_surjective P)

private lemma primeCycleRep_mk {Γ : SerreGraph.{u, v}} (P : Γ.PrimeCycle) :
    PrimeCycle.mk (primeCycleRep P) = P := Classical.choose_spec (PrimeCycle.mk_surjective P)

private noncomputable def primeShiftRepeatEquiv (Γ : SerreGraph.{u, v}) :
    (Σ pc : Γ.PrimeCycle × ℕ, Fin pc.1.length) ≃
      (Σ m : ℕ, {g : Fin (m + 1) → Γ.E // ∀ i : Fin (m + 1),
        Γ.tgt (g i) = Γ.src (g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) ∧
        g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ ≠ Γ.rev (g i)}) := by
  let toWalk : (Σ pc : Γ.PrimeCycle × ℕ, Fin pc.1.length) →
      {W : Γ.RootedClosedWalk // W.IsReducedClosedWalk} := fun ⟨⟨P, k⟩, r⟩ ↦
    let P₀ := primeCycleRep P
    ⟨(P₀.val.rotate r.val).repeatWalk (k + 1) (Nat.succ_pos k),
      (isReducedClosedWalk_repeatWalk_iff _ (Nat.succ_pos k)).mpr
        (((isPrimitiveClosedWalk_iff _).mp P₀.property).1.rotate r.val)⟩
  have hbij1 : Function.Bijective toWalk := ⟨fun ⟨⟨P₁, k₁⟩, r₁⟩ ⟨⟨P₂, k₂⟩, r₂⟩ heq ↦ by
    have hW := congrArg Subtype.val heq; dsimp [toWalk] at hW
    have hC : ((primeCycleRep P₁).val.rotate r₁.val).repeatWalk (k₁ + 1) (Nat.succ_pos k₁)
        |>.IsReducedClosedWalk :=
      (isReducedClosedWalk_repeatWalk_iff _ (Nat.succ_pos k₁)).mpr
        (((isPrimitiveClosedWalk_iff _).mp (primeCycleRep P₁).property).1.rotate _)
    have hu := (existsUnique_primitive_repeat hC).unique
      (y₁ := (⟨(primeCycleRep P₁).val.rotate r₁.val, (primeCycleRep P₁).property.rotate r₁.val⟩,
        ⟨k₁ + 1, Nat.succ_le_succ (Nat.zero_le k₁)⟩))
      (y₂ := (⟨(primeCycleRep P₂).val.rotate r₂.val, (primeCycleRep P₂).property.rotate r₂.val⟩,
        ⟨k₂ + 1, Nat.succ_le_succ (Nat.zero_le k₂)⟩)) rfl hW
    have hP12 : (primeCycleRep P₁).val.rotate r₁.val = (primeCycleRep P₂).val.rotate r₂.val :=
      congrArg (fun p ↦ p.1.val) hu
    have hk12 : k₁ = k₂ := Nat.succ.inj (congrArg (fun p ↦ p.2.val) hu)
    subst hk12
    have hPeq : P₁ = P₂ := by
      rw [← primeCycleRep_mk P₁, ← primeCycleRep_mk P₂, PrimeCycle.mk_eq_mk_iff]
      refine ⟨r₁.val + ((primeCycleRep P₂).val.len - r₂.val % (primeCycleRep P₂).val.len), ?_⟩
      have hsub : (r₂.val + ((primeCycleRep P₂).val.len - r₂.val % (primeCycleRep P₂).val.len)) %
          (primeCycleRep P₂).val.len = 0 := by
        have hdiv := Nat.div_add_mod r₂.val (primeCycleRep P₂).val.len
        have hlt := Nat.mod_lt r₂.val (primeCycleRep P₂).val.len_pos
        have h : r₂.val + ((primeCycleRep P₂).val.len - r₂.val % (primeCycleRep P₂).val.len) =
            (primeCycleRep P₂).val.len * (r₂.val / (primeCycleRep P₂).val.len + 1) := by
          rw [mul_add, mul_one]; omega
        rw [h, Nat.mul_mod_right]
      rw [← RootedClosedWalk.rotate_rotate, hP12, RootedClosedWalk.rotate_rotate,
        ← RootedClosedWalk.rotate_mod_len _ (r₂.val + _), hsub, RootedClosedWalk.rotate_zero]
    subst hPeq
    have hlen_rep : P₁.length = (primeCycleRep P₁).val.len := by
      simpa [primeCycleRep_mk] using PrimeCycle.length_mk (primeCycleRep P₁)
    have hr1_lt : r₁.val < (primeCycleRep P₁).val.len := hlen_rep ▸ r₁.isLt
    have hr2_lt : r₂.val < (primeCycleRep P₁).val.len := hlen_rep ▸ r₂.isLt
    have hrot_diff : (primeCycleRep P₁).val.rotate (r₁.val +
        ((primeCycleRep P₁).val.len - r₂.val)) =
        (primeCycleRep P₁).val := by
      rw [← RootedClosedWalk.rotate_rotate, hP12, RootedClosedWalk.rotate_rotate,
        Nat.add_sub_of_le (le_of_lt hr2_lt), RootedClosedWalk.rotate_len]
    obtain ⟨q, hq⟩ := ((primeCycleRep P₁).property.rotate_eq_iff _).mp hrot_diff
    have hq1 : q = 1 := by
      rcases q with _ | _ | q'
      · omega
      · rfl
      · rw [Nat.mul_succ, Nat.mul_succ] at hq
        omega
    have hfin : r₁ = r₂ := Fin.ext (by subst hq1; omega)
    subst hfin; rfl,
    fun ⟨W, hW⟩ ↦ by
      obtain ⟨⟨⟨P₀, hP₀⟩, ⟨c, hc⟩⟩, hW_eq, _⟩ := existsUnique_primitive_repeat hW
      let P : Γ.PrimeCycle := PrimeCycle.mk ⟨P₀, hP₀⟩
      obtain ⟨r, hr⟩ := (PrimeCycle.mk_eq_mk_iff (primeCycleRep P) ⟨P₀, hP₀⟩).mp
        (primeCycleRep_mk P)
      have hlenP : P.length = (primeCycleRep P).val.len := by
        simpa [primeCycleRep_mk] using PrimeCycle.length_mk (primeCycleRep P)
      let rFin : Fin P.length := ⟨r % P.length, Nat.mod_lt _ P.length_pos⟩
      refine ⟨⟨⟨P, c - 1⟩, rFin⟩, Subtype.ext ?_⟩
      dsimp [toWalk]
      have hr_mod : (primeCycleRep P).val.rotate rFin.val = P₀ := by
        dsimp [rFin]; rw [hlenP, RootedClosedWalk.rotate_mod_len, hr]
      have hc1 : c - 1 + 1 = c := Nat.sub_add_cancel hc
      have hlen_eq : (((primeCycleRep P).val.rotate rFin.val).repeatWalk
          (c - 1 + 1) (Nat.succ_pos (c - 1))).len = W.len := by
        rw [RootedClosedWalk.len_repeatWalk, hr_mod, hc1, hW_eq, RootedClosedWalk.len_repeatWalk]
      refine RootedClosedWalk.ext_of_len_eq hlen_eq fun j _ hj₂ ↦ ?_
      rw [RootedClosedWalk.darts_repeatWalk]
      have hlen0 : ((primeCycleRep P).val.rotate rFin.val).len = P₀.len :=
        congrArg RootedClosedWalk.len hr_mod
      have hd1 := darts_eq_of_walk_eq' hr_mod (j % ((primeCycleRep P).val.rotate rFin.val).len)
        (Nat.mod_lt _ ((primeCycleRep P).val.rotate rFin.val).len_pos)
        (by rw [hlen0]; exact Nat.mod_lt _ P₀.len_pos)
      have hd2 := darts_eq_of_walk_eq' hW_eq.symm j (hW_eq ▸ hj₂) hj₂
      rw [RootedClosedWalk.darts_repeatWalk] at hd2
      rw [hd1, show (⟨j % ((primeCycleRep P).val.rotate rFin.val).len,
        by rw [hlen0]; exact Nat.mod_lt _ P₀.len_pos⟩ : Fin P₀.len) =
        ⟨j % P₀.len, Nat.mod_lt _ P₀.len_pos⟩ from Fin.ext (by dsimp; rw [hlen0]), hd2]⟩
  let eqv2 : {W : Γ.RootedClosedWalk // W.IsReducedClosedWalk} ≃
      (Σ m : ℕ, {g : Fin (m + 1) → Γ.E // ∀ i : Fin (m + 1),
        Γ.tgt (g i) = Γ.src (g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) ∧
        g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ ≠ Γ.rev (g i)}) :=
    { toFun := fun ⟨W, hW⟩ ↦
        let hm : W.len - 1 + 1 = W.len := Nat.sub_add_cancel W.len_pos
        ⟨W.len - 1, ⟨fun i ↦ W.darts ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hm⟩, fun i ↦ by
          have h1 := W.contiguous ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hm⟩
          have h2 := isReducedClosedWalk_iff W |>.mp hW ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hm⟩
          have hidx : W.nextIdx ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hm⟩ =
              ⟨(i.val + 1) % (W.len - 1 + 1),
                Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.succ_pos (W.len - 1))) hm⟩ :=
            Fin.ext ((W.val_nextIdx _).trans (congrArg ((i.val + 1) % ·) hm.symm))
          have hidx' : (⟨(i.val + 1) % W.len, Nat.mod_lt _ W.len_pos⟩ : Fin W.len) =
              ⟨(i.val + 1) % (W.len - 1 + 1),
                Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.succ_pos (W.len - 1))) hm⟩ :=
            Fin.ext (congrArg ((i.val + 1) % ·) hm.symm)
          rw [hidx'] at h1; rw [hidx] at h2; exact ⟨h1, h2⟩⟩⟩
      invFun := fun ⟨m, ⟨g, hg⟩⟩ ↦
        let W₀ : Γ.RootedClosedWalk := ⟨m + 1, Nat.succ_pos m, g, fun i ↦ (hg i).1⟩
        ⟨W₀, (isReducedClosedWalk_iff W₀).mpr fun i ↦ by
          have hnext : W₀.nextIdx i = ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ :=
            Fin.ext (W₀.val_nextIdx i)
          rw [hnext]; exact (hg i).2⟩
      left_inv := fun ⟨W, _⟩ ↦ Subtype.ext <|
        RootedClosedWalk.ext_of_len_eq (Nat.sub_add_cancel W.len_pos) fun _ _ _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Equiv.ofBijective toWalk hbij1).trans eqv2

/-- **Stark--Terras Two-Term Determinant Formula**: on a finite-dart Serre graph `Γ`, for any
complex edge-transition weights `w : Γ.E → Γ.E → ℂ` satisfying
`∀ e f, ‖w e f‖ * (Nat.card Γ.E : ℝ) < 1`, the Euler product `Γ.edgeZeta w` is multipliable,
nonzero, and its reciprocal equals `Γ.edgeZetaInv w = det (I - W)`. -/
theorem edgeZeta_starkTerras (Γ : SerreGraph.{u, v}) [Finite Γ.E]
    (w : Γ.E → Γ.E → ℂ) (hw : ∀ e f : Γ.E, ‖w e f‖ * (Nat.card Γ.E : ℝ) < 1) :
    Multipliable (fun P : Γ.PrimeCycle ↦ (1 - P.edgeNorm w)⁻¹) ∧
      Γ.edgeZeta w ≠ 0 ∧ (Γ.edgeZeta w)⁻¹ = Γ.edgeZetaInv w := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  have hcardE : (Nat.card Γ.E : ℝ) = (Fintype.card Γ.E : ℝ) := by rw [Nat.card_eq_fintype_card]
  by_cases hEmpty : IsEmpty Γ.E
  · have _ : IsEmpty Γ.PrimeCycle :=
      ⟨fun P ↦ PrimeCycle.ind (fun C ↦ hEmpty.false (C.val.darts ⟨0, C.val.len_pos⟩)) P⟩
    have hinv : Γ.edgeZetaInv w = 1 := by rw [Γ.edgeZetaInv_eq]; simp
    exact ⟨multipliable_empty, by simp [edgeZeta], by simp [edgeZeta, hinv]⟩
  · rw [not_isEmpty_iff] at hEmpty
    have hcard_pos : (0 : ℝ) < (Fintype.card Γ.E : ℝ) := by exact_mod_cast Fintype.card_pos
    let Mnn : NNReal := (Finset.univ : Finset (Γ.E × Γ.E)).sup fun p ↦ ‖w p.1 p.2‖₊
    let M : ℝ := (Mnn : ℝ)
    have hM0 : 0 ≤ M := Mnn.coe_nonneg
    have hw_le_M : ∀ e f : Γ.E, ‖w e f‖ ≤ M := fun e f ↦
      NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun p : Γ.E × Γ.E ↦ ‖w p.1 p.2‖₊) (Finset.mem_univ (e, f)))
    have hM_card_lt1 : M * (Fintype.card Γ.E : ℝ) < 1 := by
      have hsup : Mnn < Real.toNNReal (1 / (Fintype.card Γ.E : ℝ)) :=
        (Finset.sup_lt_iff (Real.toNNReal_pos.mpr (div_pos zero_lt_one hcard_pos))).mpr
          fun ⟨e, f⟩ _ ↦ by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), lt_div_iff₀ hcard_pos,
              ← hcardE]
            exact hw e f
      have hlt : M < 1 / (Fintype.card Γ.E : ℝ) := by
        have := NNReal.coe_lt_coe.mpr hsup
        rwa [Real.coe_toNNReal _ (by positivity)] at this
      rwa [lt_div_iff₀ hcard_pos] at hlt
    have hM_lt1 : M < 1 := by
      have : (1 : ℝ) ≤ (Fintype.card Γ.E : ℝ) := by exact_mod_cast Fintype.card_pos
      nlinarith
    have hnorm_prime_lt1 : ∀ P : Γ.PrimeCycle, ‖P.edgeNorm w‖ < 1 := fun P ↦ by
      induction P using PrimeCycle.ind with
      | _ C =>
        rw [PrimeCycle.edgeNorm_mk, RootedClosedWalk.edgeNorm_def, norm_prod]
        have hle : ∏ i : Fin C.val.len, ‖w (C.val.darts i) (C.val.darts (C.val.nextIdx i))‖ ≤
            M ^ C.val.len := by
          calc _ ≤ ∏ _i : Fin C.val.len, M := by gcongr with i; exact hw_le_M _ _
            _ = M ^ C.val.len := by simp
        exact lt_of_le_of_lt hle (pow_lt_one₀ hM0 hM_lt1 C.val.len_pos.ne')
    have hdet_exp : Γ.edgeZetaInv w =
        Complex.exp (-∑' m : ℕ, ((Γ.hashimotoMatrix w) ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ)) := by
      rw [Γ.edgeZetaInv_eq]
      refine det_one_sub_eq_exp_neg_tsum_trace _ fun e ↦ ?_
      calc ∑ f : Γ.E, ‖Γ.hashimotoMatrix w e f‖ ≤ ∑ _f : Γ.E, M :=
            Finset.sum_le_sum fun f _ ↦ by
              rw [hashimotoMatrix_apply]; split_ifs <;> [exact hw_le_M e f; simp [hM0]]
        _ = (Fintype.card Γ.E : ℝ) * M := by simp
        _ < 1 := by linarith
    let walkType := fun m : ℕ ↦ {g : Fin (m + 1) → Γ.E // ∀ i : Fin (m + 1),
      Γ.tgt (g i) = Γ.src (g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) ∧
      g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ ≠ Γ.rev (g i)}
    let walkVal : (Σ m : ℕ, walkType m) → ℂ := fun ⟨m, f⟩ ↦
      (∏ i : Fin (m + 1), w (f.val i) (f.val ⟨(i.val + 1) % (m +
          1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) /
        ((m + 1 : ℕ) : ℂ)
    have hwalk_sum : Summable walkVal := Summable.of_norm <|
      (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun _ ↦ Summable.of_finite,
        ((summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (by positivity) hM_card_lt1)).of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ by
            rw [tsum_fintype]
            have hcard_walk : Fintype.card (walkType m) ≤ (Fintype.card Γ.E) ^ (m + 1) := by
              calc Fintype.card (walkType m)
                  ≤ Fintype.card (Fin (m + 1) → Γ.E) := Fintype.card_subtype_le _
                _ = (Fintype.card Γ.E) ^ (m + 1) := by simp
            calc ∑ f : walkType m, ‖walkVal ⟨m, f⟩‖ ≤ ∑ _f : walkType m, M ^ (m + 1) :=
                  Finset.sum_le_sum fun f _ ↦ by
                    dsimp [walkVal]; rw [norm_div, norm_prod, Complex.norm_natCast]
                    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
                    refine (div_le_self (by positivity) hm1).trans ?_
                    calc _ ≤ ∏ _i : Fin (m + 1), M := by gcongr with i; exact hw_le_M _ _
                      _ = M ^ (m + 1) := by simp
              _ = (Fintype.card (walkType m) : ℝ) * M ^ (m + 1) := by simp
              _ ≤ ((Fintype.card Γ.E : ℝ) ^ (m + 1)) * M ^ (m + 1) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_walk) (pow_nonneg hM0 _)
              _ = (M * (Fintype.card Γ.E : ℝ)) ^ (m + 1) := by rw [mul_comm, mul_pow]⟩
    let primeTerm : Γ.PrimeCycle × ℕ → ℂ := fun ⟨P, k⟩ ↦ (P.edgeNorm w) ^ (k + 1) / ((k : ℂ) + 1)
    let primeShiftVal : (Σ pc : Γ.PrimeCycle × ℕ, Fin pc.1.length) → ℂ := fun ⟨⟨P, k⟩, _⟩ ↦
      (P.edgeNorm w) ^ (k + 1) / (((k + 1) * P.length : ℕ) : ℂ)
    have hbij_val : walkVal ∘ (primeShiftRepeatEquiv Γ) = primeShiftVal := by
      ext ⟨⟨P, k⟩, r⟩; dsimp [walkVal, primeShiftVal, primeShiftRepeatEquiv]
      let P₀ := primeCycleRep P
      have hP_eq : P = PrimeCycle.mk P₀ := (primeCycleRep_mk P).symm
      have hlen_P₀ : P₀.val.len = P.length := by rw [← PrimeCycle.length_mk P₀, ← hP_eq]
      let Wrep := (P₀.val.rotate r.val).repeatWalk (k + 1) (Nat.succ_pos k)
      have hm : Wrep.len - 1 + 1 = Wrep.len := Nat.sub_add_cancel Wrep.len_pos
      have hlen_eq : Wrep.len - 1 + 1 = (k + 1) * P.length := by
        rw [hm, RootedClosedWalk.len_repeatWalk, RootedClosedWalk.len_rotate, hlen_P₀]
      have hnum : (∏ i : Fin (Wrep.len - 1 +
          1), w (Wrep.darts ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hm⟩)
          (Wrep.darts ⟨(i.val + 1) % (Wrep.len - 1 + 1),
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.succ_pos (Wrep.len - 1))) hm⟩)) =
          (P.edgeNorm w) ^ (k + 1) := by
        have h1 : (∏ i : Fin (Wrep.len - 1 +
            1), w (Wrep.darts ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hm⟩)
            (Wrep.darts ⟨(i.val + 1) % (Wrep.len - 1 + 1),
              Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.succ_pos (Wrep.len - 1))) hm⟩)) =
            Wrep.edgeNorm w := by
          rw [Wrep.edgeNorm_def]
          refine Fintype.prod_equiv (finCongr hm) _ _ fun i ↦ ?_
          congr 1
          exact congrArg Wrep.darts
            (Fin.ext ((congrArg ((i.val +
                1) % ·) hm).trans (Wrep.val_nextIdx (finCongr hm i)).symm))
        rw [h1, RootedClosedWalk.edgeNorm_repeatWalk, RootedClosedWalk.edgeNorm_rotate, hP_eq,
          PrimeCycle.edgeNorm_mk]
      change (∏ i : Fin (Wrep.len - 1 + 1), w (Wrep.darts ⟨i.val, _⟩)
        (Wrep.darts ⟨(i.val + 1) % (Wrep.len - 1 + 1), _⟩)) / ((Wrep.len - 1 + 1 : ℕ) : ℂ) = _
      rw [hnum, hlen_eq]
    have hps_sum : Summable primeShiftVal := by
      rw [← hbij_val, (primeShiftRepeatEquiv Γ).summable_iff]; exact hwalk_sum
    have hshift_eq : ∀ pc : Γ.PrimeCycle × ℕ,
        (∑' r : Fin pc.1.length, primeShiftVal ⟨pc, r⟩) = primeTerm pc := fun ⟨P, k⟩ ↦ by
      rw [tsum_fintype]; dsimp [primeShiftVal, primeTerm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hlen0 : (P.length : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.length_pos.ne'
      have hk0 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      push_cast; field_simp [hlen0, hk0]
    have hpc_sum : Summable primeTerm := hps_sum.sigma.congr hshift_eq
    have htsum_eq : (∑' pc : Γ.PrimeCycle × ℕ, primeTerm pc) =
        ∑' m : ℕ, ((Γ.hashimotoMatrix w) ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ) := by
      calc (∑' pc : Γ.PrimeCycle × ℕ, primeTerm pc)
          = ∑' pc : Γ.PrimeCycle × ℕ, ∑' r : Fin pc.1.length, primeShiftVal ⟨pc, r⟩ :=
            tsum_congr fun pc ↦ (hshift_eq pc).symm
        _ = ∑' x : (Σ pc : Γ.PrimeCycle × ℕ, Fin pc.1.length), primeShiftVal x :=
            (hps_sum.tsum_sigma' fun _ ↦ Summable.of_finite).symm
        _ = ∑' y : (Σ m : ℕ, walkType m), walkVal y := by
            rw [← hbij_val]; exact (primeShiftRepeatEquiv Γ).tsum_eq walkVal
        _ = ∑' m : ℕ, ∑' f : walkType m, walkVal ⟨m, f⟩ :=
            hwalk_sum.tsum_sigma' fun _ ↦ Summable.of_finite
        _ = ∑' m : ℕ, ((Γ.hashimotoMatrix w) ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ) :=
            tsum_congr fun m ↦ by
              rw [tsum_fintype, trace_hashimoto_pow_eq_sum_walks]; dsimp [walkVal, walkType]
              rw [← Finset.sum_div, ← Finset.sum_filter]; congr 1
              exact (Finset.sum_subtype _ (fun _ ↦ by simp) (fun g : Fin (m + 1) → Γ.E ↦
                ∏ i : Fin (m + 1), w (g i) (g ⟨(i.val + 1) % (m + 1),
                  Nat.mod_lt _ (Nat.succ_pos m)⟩))).symm
    have hP_sum : Summable (fun P : Γ.PrimeCycle ↦ -Complex.log (1 - P.edgeNorm w)) :=
      hpc_sum.prod.congr fun P ↦ (Complex.hasSum_taylorSeries_neg_log' (hnorm_prime_lt1 P)).tsum_eq
    have hP_tsum : (∑' P : Γ.PrimeCycle, -Complex.log (1 - P.edgeNorm w)) =
        ∑' m : ℕ, ((Γ.hashimotoMatrix w) ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ) := by
      rw [← htsum_eq, hpc_sum.tsum_prod' fun P ↦ hpc_sum.prod_factor P]
      exact tsum_congr fun P ↦
        ((Complex.hasSum_taylorSeries_neg_log' (hnorm_prime_lt1 P)).tsum_eq).symm
    have hexp_prod : HasProd (fun P : Γ.PrimeCycle ↦ (1 - P.edgeNorm w)⁻¹)
        (Complex.exp (∑' m : ℕ, ((Γ.hashimotoMatrix w) ^ (m + 1)).trace / ((m + 1 : ℕ) : ℂ))) := by
      have hfn : (Complex.exp ∘ fun P : Γ.PrimeCycle ↦ -Complex.log (1 - P.edgeNorm w)) =
          fun P : Γ.PrimeCycle ↦ (1 - P.edgeNorm w)⁻¹ := funext fun P ↦ by
        dsimp
        have hne1 : 1 - P.edgeNorm w ≠ 0 := fun h0 ↦ by
          have := hnorm_prime_lt1 P; rw [(sub_eq_zero.mp h0).symm, norm_one] at this
          exact lt_irrefl 1 this
        rw [Complex.exp_neg, Complex.exp_log hne1]
      rw [← hfn]
      exact (hP_tsum ▸ hP_sum.hasSum).cexp
    exact ⟨hexp_prod.multipliable,
      by rw [edgeZeta, hexp_prod.tprod_eq]; exact Complex.exp_ne_zero _,
      by rw [edgeZeta, hexp_prod.tprod_eq, ← Complex.exp_neg, hdet_exp]⟩

/-- **Metric Zeta Stark--Terras Specialization**: for `s ≠ 0` and edge weights `x : Γ.Edge → ℂ`
with `∀ q, ‖s ^ x q‖ * (Nat.card Γ.E : ℝ) < 1`, the metric zeta Euler product converges to the
nonzero reciprocal of `Γ.metricZetaInv s x`. -/
theorem metricZeta_starkTerras (Γ : SerreGraph.{u, v}) [Finite Γ.E]
    {s : ℂ} (hs : s ≠ 0) (x : Γ.Edge → ℂ)
    (hx : ∀ q : Γ.Edge, ‖s ^ x q‖ * (Nat.card Γ.E : ℝ) < 1) :
    Multipliable (fun P : Γ.PrimeCycle ↦ (1 - s ^ P.metricLength x)⁻¹) ∧
      Γ.metricZeta s x ≠ 0 ∧ (Γ.metricZeta s x)⁻¹ = Γ.metricZetaInv s x := by
  have hst := Γ.edgeZeta_starkTerras (fun e _ ↦ s ^ x (Γ.edge e)) fun e _ ↦ hx (Γ.edge e)
  have hterm : (fun P : Γ.PrimeCycle ↦ (1 - s ^ P.metricLength x)⁻¹) =
      fun P : Γ.PrimeCycle ↦ (1 - P.edgeNorm (fun e _ ↦ s ^ x (Γ.edge e)))⁻¹ :=
    funext fun P ↦ by rw [Γ.cpow_metricLength_eq_edgeNorm hs x P]
  rw [hterm, Γ.metricZeta_eq_edgeZeta hs x, Γ.metricZetaInv_def]; exact hst

/-- **Ihara Zeta Two-Term Determinant Formula**: on a finite-dart Serre graph `Γ`, for every
`s : ℂ` with `‖s‖ * (Nat.card Γ.E : ℝ) < 1`, the Euler product `Γ.iharaZeta s` is multipliable,
nonzero, and its reciprocal equals `Γ.iharaZetaInv s = det (I - s W_1)`. -/
theorem iharaZeta_starkTerras (Γ : SerreGraph.{u, v}) [Finite Γ.E]
    {s : ℂ} (hs : ‖s‖ * (Nat.card Γ.E : ℝ) < 1) :
    Multipliable (fun P : Γ.PrimeCycle ↦ (1 - s ^ P.length)⁻¹) ∧
      Γ.iharaZeta s ≠ 0 ∧ (Γ.iharaZeta s)⁻¹ = Γ.iharaZetaInv s := by
  have hst := Γ.edgeZeta_starkTerras (fun _ _ ↦ s) fun _ _ ↦ hs
  have hterm : (fun P : Γ.PrimeCycle ↦ (1 - s ^ P.length)⁻¹) =
      fun P : Γ.PrimeCycle ↦ (1 - P.edgeNorm (fun _ _ ↦ s))⁻¹ := funext fun P ↦ by
    induction P using PrimeCycle.ind with
    | _ C => rw [PrimeCycle.length_mk, PrimeCycle.edgeNorm_mk, RootedClosedWalk.edgeNorm_def]; simp
  rw [hterm, show Γ.iharaZeta s = Γ.edgeZeta (fun _ _ ↦ s) by
    dsimp [iharaZeta, edgeZeta]; rw [hterm], Γ.iharaZetaInv_def]; exact hst

end StarkTerras

/-! ### Concrete Non-Vacuity Witnesses on `segment` and `rose Unit` -/
section Witnesses

/-- Darts of `segment` form a finite type (`Bool`). -/
local instance instFintypeSegmentDartEdgeZeta : Fintype segment.E := inferInstanceAs (Fintype Bool)

/-- Vertices of `segment` carry decidable equality (`Bool`). -/
local instance instDecidableEqSegmentVEdgeZeta : DecidableEq segment.V :=
  inferInstanceAs (DecidableEq Bool)

/-- Darts of `rose Unit` form a finite type (`Unit × Bool`). -/
local instance instFintypeRoseUnitDartEdgeZeta : Fintype (rose Unit).E :=
  inferInstanceAs (Fintype (Unit × Bool))

/-- Vertices of `rose Unit` carry decidable equality (`PUnit`). -/
local instance instDecidableEqRoseUnitVEdgeZeta : DecidableEq (rose Unit).V :=
  inferInstanceAs (DecidableEq PUnit)

private lemma segment_no_transition {e f : segment.E} (ht : segment.tgt e = segment.src f)
    (hne : f ≠ segment.rev e) : False := by
  have hsrc : ∀ b : segment.E, (segment.src b : Bool) = (b : Bool) := segment_src
  have htgt : ∀ b : segment.E, (segment.tgt b : Bool) = !(b : Bool) := segment_tgt
  have hrev : ∀ b : segment.E, segment.rev b = (!(b : Bool) : segment.E) := segment_rev
  have ht' : (segment.tgt e : Bool) = (segment.src f : Bool) := ht
  rw [htgt, hsrc] at ht'
  exact hne ((hrev e).symm ▸ ht'.symm)

/-- The single-edge tree `segment` has no prime cycles. -/
theorem isEmpty_primeCycle_segment : IsEmpty segment.PrimeCycle :=
  ⟨fun P ↦ PrimeCycle.ind (fun C ↦ by
    have hcont := C.val.contiguous ⟨0, C.val.len_pos⟩
    have hred :=
      isReducedClosedWalk_iff C.val |>.mp
          ((isPrimitiveClosedWalk_iff C.val).mp C.property).1 ⟨0, C.val.len_pos⟩
    have hidx : (⟨(0 + 1) % C.val.len, Nat.mod_lt _ C.val.len_pos⟩ : Fin C.val.len) =
        C.val.nextIdx ⟨0, C.val.len_pos⟩ := Fin.ext (C.val.val_nextIdx ⟨0, C.val.len_pos⟩).symm
    rw [hidx] at hcont
    exact segment_no_transition hcont hred) P⟩

/-- Concrete witness on the tree `segment`: both `segment.edgeZeta w` and `segment.edgeZetaInv w`
are identically `1` for every weight `w`. -/
theorem segment_edgeZeta_witness (w : segment.E → segment.E → ℂ) :
    segment.edgeZeta w = 1 ∧ segment.edgeZetaInv w = 1 := by
  have _ : IsEmpty segment.PrimeCycle := isEmpty_primeCycle_segment
  refine ⟨by simp [edgeZeta], ?_⟩
  rw [segment.edgeZetaInv_eq]
  have hzero : segment.hashimotoMatrix w = 0 := Matrix.ext fun e f ↦ by
    rw [hashimotoMatrix_apply]
    exact ite_eq_right_iff.mpr fun ⟨ht, hne⟩ ↦ (segment_no_transition ht hne).elim
  rw [hzero, sub_zero, Matrix.det_one]

/-- Concrete witness on `rose Unit`: for every edge-transition weight `w`, both the Euler product
`(rose Unit).edgeZeta w` and the Hashimoto determinant `(rose Unit).edgeZetaInv w` evaluate
explicitly in terms of the two loop self-transitions. -/
theorem rose_unit_edgeZeta_witness (w : (rose Unit).E → (rose Unit).E → ℂ) :
    (rose Unit).edgeZeta w =
        (1 - w ((PUnit.unit, false) : (rose Unit).E) ((PUnit.unit, false) : (rose Unit).E))⁻¹ *
          (1 - w ((PUnit.unit, true) : (rose Unit).E) ((PUnit.unit, true) : (rose Unit).E))⁻¹ ∧
      (rose Unit).edgeZetaInv w =
        (1 - w ((PUnit.unit, false) : (rose Unit).E) ((PUnit.unit, false) : (rose Unit).E)) *
          (1 - w ((PUnit.unit, true) : (rose Unit).E) ((PUnit.unit, true) : (rose Unit).E)) := by
  have ⟨_, hnorm⟩ := rose_unit_primeCycle_witness w
  refine ⟨by rw [edgeZeta_def, ← roseUnitPrimeCycleEquiv.tprod_eq, tprod_fintype,
    Fintype.prod_bool, hnorm false, hnorm true, mul_comm], ?_⟩
  rw [(rose Unit).edgeZetaInv_eq]
  let eqv : Fin 2 ≃ (rose Unit).E :=
    { toFun i := ((PUnit.unit, i.val == 1) : (rose Unit).E), invFun e := if Prod.snd e then 1 else 0
      left_inv i := by fin_cases i <;> rfl
      right_inv e := by rcases e with ⟨⟨⟩, b⟩; cases b <;> rfl }
  have hdiag (i : Fin 2) : ((1 - (rose Unit).hashimotoMatrix w).submatrix eqv eqv) i i =
      1 - w (eqv i) (eqv i) := by
    rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply_eq, hashimotoMatrix_apply]
    exact congrArg (1 - ·) (ite_eq_left_iff.mpr fun h ↦
      (h ⟨Subsingleton.elim _ _, ((rose Unit).rev_ne _).symm⟩).elim)
  have hoff {i j : Fin 2} (hne : eqv i ≠ eqv j) (hrev : eqv j = (rose Unit).rev (eqv i)) :
      ((1 - (rose Unit).hashimotoMatrix w).submatrix eqv eqv) i j = 0 := by
    rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply_ne hne, hashimotoMatrix_apply]
    simp [hrev]
  have heqv0 : eqv 0 = ((PUnit.unit, false) : (rose Unit).E) := rfl
  have heqv1 : eqv 1 = ((PUnit.unit, true) : (rose Unit).E) := rfl
  rw [← Matrix.det_submatrix_equiv_self eqv, Matrix.det_fin_two, hdiag 0, hdiag 1,
    hoff (by decide) rfl, hoff (by decide) rfl, heqv0, heqv1]
  ring

end Witnesses

end TauCeti.SerreGraph
