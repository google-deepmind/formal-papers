/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.Basic
public import PaperLib.Analysis.C0DirectSum.Theory
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Duality and Weak*-Compactness for Countable $c_0$-Sums of Finite-Dimensional Spaces

Relates the countable $c_0$-direct sum `c0Sum F ≤ lp F ⊤` isometrically to the canonical
`C0DirectSum ℝ F`, factors `singleC0`, `lpOnePairing`, and `c0SumDualEquiv` through
`C0DirectSum.single` and `C0DirectSum.dualEquiv`, establishes the quotient dual equivalence
`(c0Sum ⧸ W)* ≃L[ℝ] Wᗮ`, and proves coordinatewise sequential weak*-compactness of the unit ball
of `Wᗮ` inside `lp G 1`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

section C0Sum

/-- The countable $c_0$-direct sum of a sequence of normed spaces `F : ℕ → Type*`, realized as a
closed submodule of `lp F ⊤`. -/
@[expose]
def c0Sum (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)] [∀ m, NormedSpace ℝ (F m)] :
    Submodule ℝ (lp F ⊤) where
  carrier := {x : lp F ⊤ | Tendsto (fun m ↦ ‖x m‖) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have h0 : Tendsto (fun m ↦ ‖x m‖ + ‖y m‖) atTop (𝓝 0) := by
      simpa using hx.add hy
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_ ?_
    · intro m; exact norm_nonneg _
    · intro m
      change ‖(x + y) m‖ ≤ ‖x m‖ + ‖y m‖
      rw [FunLike.coe_add, Pi.add_apply]
      exact norm_add_le (x m) (y m)
  smul_mem' c {x} hx := by
    have h0 : Tendsto (fun m ↦ ‖c‖ * ‖x m‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_ ?_
    · intro m; exact norm_nonneg _
    · intro m
      change ‖(c • x) m‖ ≤ ‖c‖ * ‖x m‖
      rw [FunLike.coe_smul, Pi.smul_apply, norm_smul]

@[simp]
theorem mem_c0Sum (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)] [∀ m, NormedSpace ℝ (F m)]
    {x : lp F ⊤} :
    x ∈ c0Sum F ↔ Tendsto (fun m ↦ ‖x m‖) atTop (𝓝 0) := Iff.rfl

/-- `c0Sum F` is closed in `lp F ⊤`. -/
theorem isClosed_c0Sum (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] :
    IsClosed (c0Sum F : Set (lp F ⊤)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hx
  change Tendsto (fun m ↦ ‖x m‖) atTop (𝓝 0)
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hx (ε / 2) (by positivity)
  have huN : Tendsto (fun m ↦ ‖(u N) m‖) atTop (𝓝 0) := hu N
  rw [Metric.tendsto_atTop] at huN
  obtain ⟨M, hM⟩ := huN (ε / 2) (by positivity)
  refine ⟨M, fun m hm ↦ ?_⟩
  have h1 : dist ‖(u N) m‖ 0 < ε / 2 := hM m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
  have h2 : ‖x m - (u N) m‖ ≤ dist (u N) x := by
    rw [dist_comm, dist_eq_norm]
    have hsub : x m - (u N) m = (x - u N) m := by
      rw [FunLike.coe_sub, Pi.sub_apply]
    rw [hsub]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x - u N) m
  have h3 : dist (u N) x < ε / 2 := hN N le_rfl
  have htri : ‖x m‖ ≤ ‖x m - (u N) m‖ + ‖(u N) m‖ := by
    simpa [sub_add_cancel] using norm_add_le (x m - (u N) m) ((u N) m)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

/-- Canonical linear isometric equivalence `c0Sum F ≃ₗᵢ[ℝ] C0DirectSum ℝ F`. -/
@[expose]
noncomputable def c0SumEquiv (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] :
    c0Sum F ≃ₗᵢ[ℝ] C0DirectSum ℝ F where
  toFun x := C0DirectSum.mk (fun m ↦ x.val m) (Nat.cofinite_eq_atTop ▸ x.property)
  invFun y :=
    ⟨⟨fun m ↦ y m, memℓp_infty (by
      obtain ⟨C, hC⟩ := y.bddAbove_range_norm
      exact ⟨C, Set.forall_mem_range.mpr fun m ↦ hC ⟨m, rfl⟩⟩)⟩,
      Nat.cofinite_eq_atTop ▸ y.tendsto_norm_cofinite⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖C0DirectSum.mk (𝕜 := ℝ) (fun m ↦ x.val m) _‖ = ‖x.val‖
    rw [C0DirectSum.norm_def, lp.norm_eq_ciSup]

@[simp]
theorem c0SumEquiv_apply (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (x : c0Sum F) (m : ℕ) :
    c0SumEquiv F x m = x.val m := rfl

@[simp]
theorem c0SumEquiv_symm_apply (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (y : C0DirectSum ℝ F) (m : ℕ) :
    ((c0SumEquiv F).symm y).val m = y m := rfl

/-- Single-coordinate inclusion `F m →L[ℝ] c0Sum F`, factored through `C0DirectSum.single`. -/
@[expose]
noncomputable def singleC0 (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (m : ℕ) : F m →L[ℝ] c0Sum F :=
  (c0SumEquiv F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (C0DirectSum.single (𝕜 := ℝ) m)

@[simp]
theorem singleC0_apply_same (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (m : ℕ) (v : F m) :
    ((singleC0 F m v).val) m = v := by
  change ((c0SumEquiv F).symm (C0DirectSum.single (𝕜 := ℝ) m v)).val m = v
  rw [c0SumEquiv_symm_apply, C0DirectSum.single_eq_same]

@[simp]
theorem singleC0_apply_ne (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] {m k : ℕ} (h : k ≠ m) (v : F m) :
    ((singleC0 F m v).val) k = 0 := by
  change ((c0SumEquiv F).symm (C0DirectSum.single (𝕜 := ℝ) m v)).val k = 0
  rw [c0SumEquiv_symm_apply, C0DirectSum.single_eq_of_ne h]

theorem coe_sum_singleC0 (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (s : Finset ℕ) (f : ∀ m, F m) (k : ℕ) :
    ((∑ m ∈ s, singleC0 F m (f m)).val) k = ∑ m ∈ s, ((singleC0 F m (f m)).val) k := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add,
      FunLike.coe_add, Pi.add_apply, ih]

theorem norm_singleC0_sum_le (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (N : ℕ) (f : ∀ m, F m) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖∑ m ∈ Finset.range N, singleC0 F m (f m)‖ ≤ 1 := by
  have heq : ∑ m ∈ Finset.range N, singleC0 F m (f m) =
      (c0SumEquiv F).symm (∑ m ∈ Finset.range N, C0DirectSum.single (𝕜 := ℝ) m (f m)) := by
    rw [map_sum]; rfl
  rw [heq, LinearIsometryEquiv.norm_map, C0DirectSum.norm_sum_single]
  exact NNReal.coe_le_one.mpr (Finset.sup_le fun m _ ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact hf m)

/-- Partial-sum approximation of elements of `c0Sum F` by finite sums of `singleC0`. -/
theorem tendsto_sum_singleC0 (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)]
    [∀ m, NormedSpace ℝ (F m)] (x : c0Sum F) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range N, singleC0 F m (x.val m)) atTop (𝓝 x) := by
  have hsum : Tendsto
      (fun N ↦ ∑ m ∈ Finset.range N, C0DirectSum.single (𝕜 := ℝ) m (c0SumEquiv F x m))
      atTop (𝓝 (c0SumEquiv F x)) :=
    (C0DirectSum.hasSum_single (c0SumEquiv F x)).tendsto_sum_nat
  have hcont : Tendsto
      (fun N ↦ (c0SumEquiv F).symm
        (∑ m ∈ Finset.range N, C0DirectSum.single (𝕜 := ℝ) m (c0SumEquiv F x m)))
      atTop (𝓝 ((c0SumEquiv F).symm (c0SumEquiv F x))) :=
    (c0SumEquiv F).symm.continuous.continuousAt.tendsto.comp hsum
  simp only [map_sum, LinearIsometryEquiv.symm_apply_apply, c0SumEquiv_apply] at hcont
  exact hcont

end C0Sum

section Duality

variable (G : ℕ → Type) [∀ m, NormedAddCommGroup (G m)] [∀ m, NormedSpace ℝ (G m)]

/-- The underlying bounded linear functional of `lpOnePairing G z`. -/
@[expose]
noncomputable def pairingCLM (z : lp G 1) :
    StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))) :=
  (C0DirectSum.dualEquiv ℝ (fun m ↦ StrongDual ℝ (G m))
    ⟨fun m ↦ NormedSpace.inclusionInDoubleDualLi ℝ (z m), by
      rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, LinearIsometry.norm_map]
      simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable⟩).comp
    (c0SumEquiv (fun m ↦ StrongDual ℝ (G m))).toContinuousLinearEquiv.toContinuousLinearMap

/-- Canonical isometric embedding
`lp G 1 →ₗᵢ[ℝ] StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))`. -/
@[expose]
noncomputable def lpOnePairing :
    lp G 1 →ₗᵢ[ℝ] StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))) where
  toFun := pairingCLM G
  map_add' z w := by
    have hadd : (⟨fun m ↦ NormedSpace.inclusionInDoubleDualLi ℝ ((z + w) m), by
        rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one, LinearIsometry.norm_map]
        simpa using
          (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (z + w)).summable⟩ :
          lp (fun m ↦ StrongDual ℝ (StrongDual ℝ (G m))) 1) =
        ⟨fun m ↦ NormedSpace.inclusionInDoubleDualLi ℝ (z m), by
          rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
          simp only [ENNReal.toReal_one, Real.rpow_one, LinearIsometry.norm_map]
          simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable⟩ +
        ⟨fun m ↦ NormedSpace.inclusionInDoubleDualLi ℝ (w m), by
          rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
          simp only [ENNReal.toReal_one, Real.rpow_one, LinearIsometry.norm_map]
          simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) w).summable⟩ :=
      lp.ext (funext fun m ↦ by
        change NormedSpace.inclusionInDoubleDualLi ℝ ((z + w) m) =
          NormedSpace.inclusionInDoubleDualLi ℝ (z m) +
            NormedSpace.inclusionInDoubleDualLi ℝ (w m)
        rw [FunLike.coe_add, Pi.add_apply, map_add])
    dsimp only [pairingCLM]
    rw [hadd, map_add, ContinuousLinearMap.add_comp]
  map_smul' c z := by
    have hsmul : (⟨fun m ↦ NormedSpace.inclusionInDoubleDualLi ℝ ((c • z) m), by
        rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one, LinearIsometry.norm_map]
        simpa using
          (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (c • z)).summable⟩ :
          lp (fun m ↦ StrongDual ℝ (StrongDual ℝ (G m))) 1) =
        c • ⟨fun m ↦ NormedSpace.inclusionInDoubleDualLi ℝ (z m), by
          rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
          simp only [ENNReal.toReal_one, Real.rpow_one, LinearIsometry.norm_map]
          simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable⟩ :=
      lp.ext (funext fun m ↦ by
        change NormedSpace.inclusionInDoubleDualLi ℝ ((c • z) m) =
          c • NormedSpace.inclusionInDoubleDualLi ℝ (z m)
        rw [FunLike.coe_smul, Pi.smul_apply, map_smul])
    dsimp only [pairingCLM]
    rw [hsmul, map_smul, RingHom.id_apply, ContinuousLinearMap.smul_comp]
  norm_map' z := by
    let e := c0SumEquiv (fun m ↦ StrongDual ℝ (G m))
    let f := e.toContinuousLinearEquiv.toContinuousLinearMap
    let zz : lp (fun m ↦ StrongDual ℝ (StrongDual ℝ (G m))) 1 :=
      ⟨fun m ↦ NormedSpace.inclusionInDoubleDualLi ℝ (z m), by
        rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one, LinearIsometry.norm_map]
        simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable⟩
    let φ := C0DirectSum.dualEquiv ℝ (fun m ↦ StrongDual ℝ (G m)) zz
    have hf : ‖f‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound f zero_le_one fun x ↦ by
      rw [one_mul]; exact (e.norm_map x).le
    have hcomp : ‖φ.comp f‖ = ‖φ‖ := by
      refine le_antisymm ?_ (ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg _) fun y ↦ ?_)
      · exact (φ.opNorm_comp_le f).trans
          (by simpa using mul_le_of_le_one_right (norm_nonneg φ) hf)
      · have hy : φ y = (φ.comp f) (e.symm y) := by simp [f]
        rw [hy]
        calc ‖(φ.comp f) (e.symm y)‖ ≤ ‖φ.comp f‖ * ‖e.symm y‖ := (φ.comp f).le_opNorm _
          _ = ‖φ.comp f‖ * ‖y‖ := by rw [e.symm.norm_map]
    change ‖φ.comp f‖ = ‖z‖
    rw [hcomp, LinearIsometryEquiv.norm_map,
      lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal) zz,
      lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal) z]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    exact tsum_congr fun m ↦ (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map (z m)

@[simp]
theorem lpOnePairing_apply (z : lp G 1) (x : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    lpOnePairing G z x = ∑' m, (x.val m) (z m) := rfl

/-- Summability of coordinatewise pairings between `lp G 1` and
`c0Sum (fun m ↦ StrongDual ℝ (G m))`. -/
theorem summable_pairing (z : lp G 1) (x : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    Summable (fun m ↦ (x.val m) (z m)) := by
  have hz : Summable (fun m ↦ ‖z m‖) := by
    simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z).summable
  refine Summable.of_norm_bounded (g := fun m ↦ ‖x.val‖ * ‖z m‖) (hz.mul_left _) fun m ↦ ?_
  rw [Real.norm_eq_abs]
  calc |(x.val m) (z m)| ≤ ‖x.val m‖ * ‖z m‖ := (x.val m).le_opNorm _
    _ ≤ ‖x.val‖ * ‖z m‖ :=
        mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero x.val m)
          (norm_nonneg _)

theorem pairing_bound (z : lp G 1) (x : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    |∑' m, (x.val m) (z m)| ≤ ‖z‖ * ‖x‖ := by
  calc |∑' m, (x.val m) (z m)| = ‖lpOnePairing G z x‖ := rfl
    _ ≤ ‖lpOnePairing G z‖ * ‖x‖ := (lpOnePairing G z).le_opNorm x
    _ = ‖z‖ * ‖x‖ := by rw [(lpOnePairing G).norm_map]

/-- The annihilator submodule of `W ≤ c0Sum (fun m ↦ StrongDual ℝ (G m))` inside `lp G 1`. -/
@[expose]
def annihilatorSubmodule (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))) :
    Submodule ℝ (lp G 1) where
  carrier := {z : lp G 1 | ∀ x ∈ W, lpOnePairing G z x = 0}
  zero_mem' x _ := by simp
  add_mem' {z w} hz hw x hx := by simp [map_add, hz x hx, hw x hx]
  smul_mem' c {z} hz x hx := by simp [map_smul, hz x hx]

@[simp]
theorem mem_annihilatorSubmodule {W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))}
    {z : lp G 1} :
    z ∈ annihilatorSubmodule G W ↔ ∀ x ∈ W, lpOnePairing G z x = 0 := Iff.rfl

variable [∀ m, FiniteDimensional ℝ (G m)]

private noncomputable def doubleDualEquiv (m : ℕ) :
    G m ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ (G m)) :=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ)
    (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := G m))

private theorem surjective_lpOnePairing : Function.Surjective (lpOnePairing G) := by
  intro φ
  let e0 := c0SumEquiv (fun m ↦ StrongDual ℝ (G m))
  let ψ : StrongDual ℝ (C0DirectSum ℝ (fun m ↦ StrongDual ℝ (G m))) :=
    φ.comp e0.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let w := (C0DirectSum.dualEquiv ℝ (fun m ↦ StrongDual ℝ (G m))).symm ψ
  let z : lp G 1 := ⟨fun m ↦ (doubleDualEquiv G m).symm (w m), by
    rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, LinearIsometryEquiv.norm_map]
    simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) w).summable⟩
  refine ⟨z, ContinuousLinearMap.ext fun x ↦ ?_⟩
  rw [lpOnePairing_apply]
  have hw : C0DirectSum.dualEquiv ℝ (fun m ↦ StrongDual ℝ (G m)) w (e0 x) = φ x := by
    dsimp only [w]
    rw [LinearIsometryEquiv.apply_symm_apply]
    dsimp only [ψ]
    simp
  rw [← hw, C0DirectSum.dualEquiv_apply]
  refine tsum_congr fun m ↦ ?_
  have hm : w m = doubleDualEquiv G m (z m) := ((doubleDualEquiv G m).apply_symm_apply (w m)).symm
  rw [hm]
  rfl

/-- Isometric dual equivalence `lp G 1 ≃ₗᵢ[ℝ] StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))`,
factored through `C0DirectSum.dualEquiv`. -/
@[expose]
noncomputable def c0SumDualEquiv :
    lp G 1 ≃ₗᵢ[ℝ] StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))) :=
  LinearIsometryEquiv.ofSurjective (lpOnePairing G) (by exact surjective_lpOnePairing G)

@[simp]
theorem c0SumDualEquiv_apply (z : lp G 1) :
    c0SumDualEquiv G z = lpOnePairing G z := rfl

/-- Isomorphism between the strong dual of `c0Sum ⧸ W` and `annihilatorSubmodule G W` when `W`
is closed. -/
@[expose]
noncomputable def quotientDualEquiv
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))] :
    StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) ≃L[ℝ]
      annihilatorSubmodule G W := by
  let q : c0Sum (fun m ↦ StrongDual ℝ (G m)) →L[ℝ]
      (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) := W.mkQL
  have hmem : ∀ ψ : StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W),
      (c0SumDualEquiv G).symm (ψ.comp q) ∈ annihilatorSubmodule G W := fun ψ x hx ↦ by
    have hcomp : lpOnePairing G ((c0SumDualEquiv G).symm (ψ.comp q)) = ψ.comp q :=
      LinearIsometryEquiv.apply_symm_apply (c0SumDualEquiv G) (ψ.comp q)
    rw [hcomp]
    change ψ (W.mkQ x) = 0
    have hx0 : W.mkQ x = 0 := (Submodule.ker_mkQ W).ge hx
    rw [hx0, map_zero]
  let toFun : StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) →ₗ[ℝ]
      annihilatorSubmodule G W :=
    { toFun := fun ψ ↦ ⟨(c0SumDualEquiv G).symm (ψ.comp q), hmem ψ⟩
      map_add' := fun ψ₁ ψ₂ ↦ by ext m; simp [ContinuousLinearMap.add_comp]
      map_smul' := fun c ψ ↦ by ext m; simp [ContinuousLinearMap.smul_comp] }
  let invFun : annihilatorSubmodule G W →ₗ[ℝ]
      StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) :=
    { toFun := fun z ↦
        W.liftQL (lpOnePairing G z.val) fun x hx ↦ (mem_annihilatorSubmodule G).mp z.property x hx
      map_add' := fun z₁ z₂ ↦ by
        ext y
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change (lpOnePairing G (z₁ + z₂).val) x =
          (lpOnePairing G z₁.val) x + (lpOnePairing G z₂.val) x
        rw [Submodule.coe_add, map_add, add_apply]
      map_smul' := fun c z ↦ by
        ext y
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change (lpOnePairing G (c • z).val) x = c * (lpOnePairing G z.val) x
        rw [SetLike.val_smul, map_smul, smul_apply, smul_eq_mul] }
  let eLin : StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) ≃ₗ[ℝ]
      annihilatorSubmodule G W :=
    { toLinearMap := toFun
      invFun := invFun
      left_inv := fun ψ ↦ by
        ext y
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hcomp : lpOnePairing G ((c0SumDualEquiv G).symm (ψ.comp q)) = ψ.comp q :=
          LinearIsometryEquiv.apply_symm_apply (c0SumDualEquiv G) (ψ.comp q)
        change (lpOnePairing G ((c0SumDualEquiv G).symm (ψ.comp q))) x =
          ψ (Submodule.Quotient.mk x)
        exact DFunLike.congr_fun hcomp x
      right_inv := fun z ↦ by
        ext m
        have hcomp : (invFun z).comp q = lpOnePairing G z.val := by
          ext x
          change (lpOnePairing G z.val) x = lpOnePairing G z.val x
          rfl
        change ((c0SumDualEquiv G).symm ((invFun z).comp q)) m = z.val m
        rw [hcomp]
        change ((c0SumDualEquiv G).symm (c0SumDualEquiv G z.val)) m = z.val m
        rw [LinearIsometryEquiv.symm_apply_apply] }
  have hmkQL : ‖q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le W x
  have hliftQL : ∀ z : annihilatorSubmodule G W,
      ‖W.liftQL (lpOnePairing G z.val) (fun x hx ↦
          (mem_annihilatorSubmodule G).mp z.property x hx)‖ ≤
        ‖lpOnePairing G z.val‖ := fun z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt y hε
    change |(lpOnePairing G z.val) a| ≤
      ‖lpOnePairing G z.val‖ * ‖(Submodule.Quotient.mk a :
        c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)‖ + ε
    have hnorm : |(lpOnePairing G z.val) a| ≤ ‖lpOnePairing G z.val‖ * ‖a‖ :=
      (lpOnePairing G z.val).le_opNorm a
    by_cases hf : ‖lpOnePairing G z.val‖ = 0
    · simp only [hf, zero_mul, zero_add] at hnorm ⊢
      exact hnorm.trans hε.le
    · have hf_pos : 0 < ‖lpOnePairing G z.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf)
      have hδ : 0 < ε / ‖lpOnePairing G z.val‖ := div_pos hε hf_pos
      obtain ⟨b, hb_eq, hb_lt⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk a :
        c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W) hδ
      have hval : (lpOnePairing G z.val) a = (lpOnePairing G z.val) b := by
        have hsub : b - a ∈ W := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hb_eq, sub_self]
        have hz := (mem_annihilatorSubmodule G).mp z.property (b - a) hsub
        rw [map_sub, sub_eq_zero] at hz
        exact hz.symm
      rw [hval]
      calc |(lpOnePairing G z.val) b|
          ≤ ‖lpOnePairing G z.val‖ * ‖b‖ := (lpOnePairing G z.val).le_opNorm b
        _ ≤ ‖lpOnePairing G z.val‖ * (‖(Submodule.Quotient.mk a :
              c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)‖ + ε / ‖lpOnePairing G z.val‖) :=
            mul_le_mul_of_nonneg_left hb_lt.le hf_pos.le
        _ = ‖lpOnePairing G z.val‖ * ‖(Submodule.Quotient.mk a :
              c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)‖ + ε := by
            rw [mul_add, mul_div_cancel₀ _ hf]
  refine
    { toLinearEquiv := eLin
      continuous_toFun := by
        refine AddMonoidHomClass.continuous_of_bound eLin.toLinearMap 1 fun ψ ↦ ?_
        rw [one_mul]
        change ‖(c0SumDualEquiv G).symm (ψ.comp q)‖ ≤ ‖ψ‖
        rw [LinearIsometryEquiv.norm_map]
        calc ‖ψ.comp q‖ ≤ ‖ψ‖ * ‖q‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hmkQL (norm_nonneg _)
          _ = ‖ψ‖ := mul_one _
      continuous_invFun := by
        refine AddMonoidHomClass.continuous_of_bound eLin.symm.toLinearMap 1 fun z ↦ ?_
        rw [one_mul]
        change ‖W.liftQL (lpOnePairing G z.val) _‖ ≤ ‖z.val‖
        calc ‖W.liftQL (lpOnePairing G z.val) _‖
            ≤ ‖lpOnePairing G z.val‖ := hliftQL z
          _ = ‖z.val‖ := (lpOnePairing G).norm_map _ }

@[simp]
theorem quotientDualEquiv_val
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))]
    (ψ : StrongDual ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)) ⧸ W)) :
    (quotientDualEquiv G W ψ).val = (c0SumDualEquiv G).symm (ψ.comp W.mkQL) := rfl

@[simp]
theorem quotientDualEquiv_symm_apply_mk
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))]
    (u : annihilatorSubmodule G W) (y : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    (quotientDualEquiv G W).symm u (Submodule.Quotient.mk y) = lpOnePairing G u.val y := rfl

theorem quotientDualEquiv_symm_apply_mkQL
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    [hW : IsClosed (W : Set (c0Sum (fun m ↦ StrongDual ℝ (G m))))]
    (u : annihilatorSubmodule G W) (y : c0Sum (fun m ↦ StrongDual ℝ (G m))) :
    (quotientDualEquiv G W).symm u (W.mkQL y) = lpOnePairing G u.val y := rfl

/-- Coordinatewise sequential weak*-compactness of the unit ball of `annihilatorSubmodule G W`. -/
theorem annihilator_ball_seqCompact
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    (z : ℕ → lp G 1) (hzW : ∀ n, z n ∈ annihilatorSubmodule G W) (hz1 : ∀ n, ‖z n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (z_inf : lp G 1), StrictMono φ ∧
      z_inf ∈ annihilatorSubmodule G W ∧ ‖z_inf‖ ≤ 1 ∧
      ∀ m : ℕ, Tendsto (fun k ↦ (z (φ k)) m) atTop (𝓝 (z_inf m)) := by
  let K : Set (Π m : ℕ, G m) := Set.univ.pi fun m ↦ Metric.closedBall (0 : G m) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun m ↦ isCompact_closedBall 0 1
  let seq : ℕ → K := fun n ↦ ⟨fun m ↦ (z n) m, fun m _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (lp.norm_apply_le_norm one_ne_zero (z n) m) (hz1 n)⟩
  have hK_seq : IsSeqCompact K := hK_compact.isSeqCompact
  obtain ⟨w, hwK, φ, hφ_strict, hφ_tend⟩ := hK_seq.subseq_of_frequently_in
    (Filter.Frequently.of_forall fun n ↦ (seq n).property)
  have hcoord : ∀ m : ℕ, Tendsto (fun k ↦ (z (φ k)) m) atTop (𝓝 (w m)) := fun m ↦
    (continuous_apply m).continuousAt.tendsto.comp hφ_tend
  have htend_sum : ∀ {s : Finset ℕ} {f : ℕ → ℕ → ℝ} {l : ℕ → ℝ},
      (∀ m ∈ s, Tendsto (fun k ↦ f m k) atTop (𝓝 (l m))) →
      Tendsto (fun k ↦ ∑ m ∈ s, f m k) atTop (𝓝 (∑ m ∈ s, l m)) := by
    intro s f l hf
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))
  have hfin_bound : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖w m‖ ≤ 1 := fun N ↦ by
    have ht : Tendsto (fun k ↦ ∑ m ∈ Finset.range N, ‖(z (φ k)) m‖) atTop
        (𝓝 (∑ m ∈ Finset.range N, ‖w m‖)) :=
      htend_sum fun m _ ↦ (hcoord m).norm
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun k ↦ ?_)
    have hsum : Summable (fun m ↦ ‖(z (φ k)) m‖) := by
      simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (z (φ k))).summable
    have hsum_le : ∑ m ∈ Finset.range N, ‖(z (φ k)) m‖ ≤ ‖z (φ k)‖ := by
      have hts : ‖z (φ k)‖ = ∑' m, ‖(z (φ k)) m‖ := by
        rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
        simp
      rw [hts]
      exact hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
    exact le_trans hsum_le (hz1 (φ k))
  have hw_mem : Memℓp w 1 := by
    rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hfin_bound
  let z_inf : lp G 1 := ⟨w, hw_mem⟩
  have hz_inf_norm : ‖z_inf‖ ≤ 1 := by
    have hhas := (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z_inf).tendsto_sum_nat
    exact le_of_tendsto (by simpa [z_inf] using hhas) (Filter.Eventually.of_forall hfin_bound)
  have hpair : ∀ x : c0Sum (fun m ↦ StrongDual ℝ (G m)),
      Tendsto (fun k ↦ lpOnePairing G (z (φ k)) x) atTop (𝓝 (lpOnePairing G z_inf x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hx : Tendsto (fun m ↦ ‖x.val m‖) atTop (𝓝 0) := x.property
    rw [Metric.tendsto_atTop] at hx
    obtain ⟨M, hM⟩ := hx (ε / 4) (by positivity)
    have hfin_lim : Tendsto (fun k ↦ ∑ m ∈ Finset.range M, ((x.val m) ((z (φ k)) m) -
        (x.val m) (w m)))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _m ∈ Finset.range M, (0 : ℝ) := by simp
      rw [h0]
      refine htend_sum fun m _ ↦ ?_
      have ht := ((x.val m).continuous.continuousAt.tendsto.comp (hcoord m)).sub_const ((x.val m)
          (w m))
      simpa using ht
    rw [Metric.tendsto_atTop] at hfin_lim
    obtain ⟨K₀, hK₀⟩ := hfin_lim (ε / 4) (by positivity)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hdiff : lpOnePairing G (z (φ k)) x - lpOnePairing G z_inf x =
        ∑' m, ((x.val m) ((z (φ k)) m) - (x.val m) (w m)) := by
      rw [lpOnePairing_apply, lpOnePairing_apply]
      exact ((summable_pairing G (z (φ k)) x).tsum_sub (summable_pairing G z_inf x)).symm
    have hsplit : ∑' m, ((x.val m) ((z (φ k)) m) - (x.val m) (w m)) =
        (∑ m ∈ Finset.range M, ((x.val m) ((z (φ k)) m) - (x.val m) (w m))) +
          ∑' m : {m : ℕ // m ∉ Finset.range M},
            ((x.val m.val) ((z (φ k)) m.val) - (x.val m.val) (w m.val)) := by
      have hs := (summable_pairing G (z (φ k)) x).sub (summable_pairing G z_inf x)
      exact (hs.sum_add_tsum_compl (s := Finset.range M)).symm
    have h1_sum : Summable (fun m ↦ ‖(z (φ k)) m‖) := by
      simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (z (φ k))).summable
    have h2_sum : Summable (fun m ↦ ‖w m‖) := by
      simpa [z_inf] using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) z_inf).summable
    have htail_sum : Summable (fun m : {m : ℕ // m ∉ Finset.range M} ↦
        (ε / 4) * (‖(z (φ k)) m.val‖ + ‖w m.val‖)) :=
      ((h1_sum.add h2_sum).subtype _).mul_left _
    have htail_norm : |∑' m : {m : ℕ // m ∉ Finset.range M},
        ((x.val m.val) ((z (φ k)) m.val) - (x.val m.val) (w m.val))| ≤ ε / 2 := by
      have hs_sub : Summable (fun m : {m : ℕ // m ∉ Finset.range M} ↦
          (x.val m.val) ((z (φ k)) m.val) - (x.val m.val) (w m.val)) :=
        ((summable_pairing G (z (φ k)) x).sub (summable_pairing G z_inf x)).subtype _
      calc |∑' m : {m : ℕ // m ∉ Finset.range M},
            ((x.val m.val) ((z (φ k)) m.val) - (x.val m.val) (w m.val))|
          ≤ ∑' m : {m : ℕ // m ∉ Finset.range M},
              |(x.val m.val) ((z (φ k)) m.val) - (x.val m.val) (w m.val)| :=
            norm_tsum_le_tsum_norm hs_sub.norm
        _ ≤ ∑' m : {m : ℕ // m ∉ Finset.range M}, (ε / 4) * (‖(z (φ k)) m.val‖ + ‖w m.val‖) := by
            refine Summable.tsum_le_tsum (fun m ↦ ?_) hs_sub.norm htail_sum
            change |(x.val m.val) ((z (φ k)) m.val) - (x.val m.val) (w m.val)| ≤ _
            rw [← map_sub]
            have hm_ge : M ≤ m.val := by
              have hnot : ¬m.val < M := fun hlt ↦ m.property (Finset.mem_range.mpr hlt)
              omega
            have hm_norm : ‖x.val m.val‖ < ε / 4 := by
              have hd := hM m.val hm_ge
              rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
            calc |(x.val m.val) ((z (φ k)) m.val - w m.val)|
                ≤ ‖x.val m.val‖ * ‖(z (φ k)) m.val - w m.val‖ := (x.val m.val).le_opNorm _
              _ ≤ (ε / 4) * (‖(z (φ k)) m.val‖ + ‖w m.val‖) :=
                  mul_le_mul hm_norm.le (norm_sub_le _ _) (norm_nonneg _) (by positivity)
        _ = (ε / 4) * ∑' m : {m : ℕ // m ∉ Finset.range M},
              (‖(z (φ k)) m.val‖ + ‖w m.val‖) := tsum_mul_left
        _ ≤ (ε / 4) * (1 + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hadd : (∑' m : {m : ℕ // m ∉ Finset.range M},
                (‖(z (φ k)) m.val‖ + ‖w m.val‖)) =
                (∑' m : {m : ℕ // m ∉ Finset.range M}, ‖(z (φ k)) m.val‖) +
                  ∑' m : {m : ℕ // m ∉ Finset.range M}, ‖w m.val‖ :=
              (h1_sum.subtype _).tsum_add (h2_sum.subtype _)
            rw [hadd]
            have hb1 : ∑' m : {m : ℕ // m ∉ Finset.range M}, ‖(z (φ k)) m.val‖ ≤ ‖z (φ k)‖ := by
              have hts : ‖z (φ k)‖ = ∑' m, ‖(z (φ k)) m‖ := by
                rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp
              rw [hts]
              have heq := tsum_subtype ({m : ℕ | m ∉ Finset.range M} : Set ℕ)
                (fun m ↦ ‖(z (φ k)) m‖)
              change (∑' m : {m : ℕ | m ∉ Finset.range M}, ‖(z (φ k)) m.val‖) ≤ _
              rw [heq]
              exact Summable.tsum_le_tsum (fun m ↦ by
                by_cases hM_le : M ≤ m <;> simp [Set.indicator, hM_le])
                (h1_sum.indicator _) h1_sum
            have hb2 : ∑' m : {m : ℕ // m ∉ Finset.range M}, ‖w m.val‖ ≤ ‖z_inf‖ := by
              have hts : ‖z_inf‖ = ∑' m, ‖w m‖ := by
                rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
                dsimp only [z_inf]
                simp
              rw [hts]
              have heq := tsum_subtype ({m : ℕ | m ∉ Finset.range M} : Set ℕ) (fun m ↦ ‖w m‖)
              change (∑' m : {m : ℕ | m ∉ Finset.range M}, ‖w m.val‖) ≤ _
              rw [heq]
              exact Summable.tsum_le_tsum (fun m ↦ by
                by_cases hM_le : M ≤ m <;> simp [Set.indicator, hM_le])
                (h2_sum.indicator _) h2_sum
            linarith [hz1 (φ k), hz_inf_norm]
        _ = ε / 2 := by ring
    have hfin_k := hK₀ k hk
    rw [Real.dist_eq, sub_zero] at hfin_k
    rw [Real.dist_eq, hdiff, hsplit]
    calc |∑ m ∈ Finset.range M, ((x.val m) ((z (φ k)) m) - (x.val m) (w m)) +
            ∑' m : {m : ℕ // m ∉ Finset.range M},
              ((x.val m.val) ((z (φ k)) m.val) - (x.val m.val) (w m.val))|
        ≤ |∑ m ∈ Finset.range M, ((x.val m) ((z (φ k)) m) - (x.val m) (w m))| +
            |∑' m : {m : ℕ // m ∉ Finset.range M},
              ((x.val m.val) ((z (φ k)) m.val) - (x.val m.val) (w m.val))| :=
          abs_add_le _ _
      _ < ε / 4 + ε / 2 := add_lt_add_of_lt_of_le hfin_k htail_norm
      _ < ε := by linarith
  have hz_inf_W : z_inf ∈ annihilatorSubmodule G W := fun x hx ↦ by
    have ht := hpair x
    have h0 : (fun k ↦ lpOnePairing G (z (φ k)) x) = fun _ ↦ 0 :=
      funext fun k ↦ hzW (φ k) x hx
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact ⟨φ, z_inf, hφ_strict, hz_inf_W, hz_inf_norm, hcoord⟩

end Duality

end JohnsonSzankowski

end NormedSpace
