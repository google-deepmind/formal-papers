module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Simons' Inequality and Rainwater's Theorem

This module proves Simons' inequality for uniformly bounded sequences of real functions attaining
their suprema on convex-combination averages over a boundary set, deduces Rainwater's theorem for
sequential weak convergence in real and complex seminormed spaces without completeness or
separability assumptions, characterizes sequential weak convergence in $C(K, \mathbb{R})$ on
compact Hausdorff spaces, and provides non-norm-convergent and unbounded sharpness witnesses.

## Main declarations

* `NormedSpace.simons_inequality`, `NormedSpace.lt_limsup_of_forall_le_simons`: Simons'
  inequality and its contrapositive `limsup` criterion on `EReal`.
* `NormedSpace.tendsto_toWeakSpace_of_forall_mem_extremePoints_real`,
  `NormedSpace.tendsto_toWeakSpace_iff_forall_mem_extremePoints_real`: Rainwater's theorem over
  `ℝ` for norm-bounded sequences in any real seminormed space.
* `NormedSpace.tendsto_toWeakSpace_of_forall_mem_extremePoints`,
  `NormedSpace.tendsto_toWeakSpace_iff_forall_mem_extremePoints`,
  `NormedSpace.tendsto_toWeakSpace_iff_isBounded_and_forall_mem_extremePoints`: Rainwater's
  theorem over `RCLike 𝕜` (`ℝ` or `ℂ`) via `StrongDual.extendRCLikeₗᵢ`.
* `ContinuousMap.tendsto_toWeakSpace_iff_forall_tendsto`: equivalence of sequential weak
  convergence and pointwise convergence for bounded sequences in `C(K, ℝ)` (`CompactSpace K`,
  `T2Space K`).
* `ContinuousMap.exists_isBounded_tendsto_toWeakSpace_not_tendsto_Icc`: bounded weakly null
  sequence in `C([0, 1], ℝ)` that does not converge in norm.
* `ZeroAtInftyContinuousMap.exists_forall_mem_extremePoints_tendsto_not_tendsto_toWeakSpace`:
  unbounded sequence in `C₀(ℕ, ℝ)` converging to `0` on every dual extreme point without converging
  weakly to `0`, witnessing sharpness of norm boundedness in Rainwater's theorem.

## References

* Armando W. Gutiérrez, Olavi Nevanlinna, *Metric functionals and weak convergence*,
  arXiv:2506.04154 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set
open scoped Topology ZeroAtInfty

namespace NormedSpace

/-! ### Simons' inequality -/

section SimonsHelpers

private def IsConvFrom (k : ℕ) (s : Finset ℕ) (α : ℕ → ℝ) : Prop :=
  (∀ n ∈ s, k ≤ n) ∧ (∀ n, 0 ≤ α n) ∧ (∀ n ∉ s, α n = 0) ∧ (∑ n ∈ s, α n) = 1

private def evalConv {Z : Type*} (w : ℕ → Z → ℝ) (s : Finset ℕ) (α : ℕ → ℝ) (z : Z) : ℝ :=
  ∑ n ∈ s, α n * w n z

private lemma abs_evalConv_le {Z : Type*} {w : ℕ → Z → ℝ} {C : ℝ}
    (hC : ∀ n z, |w n z| ≤ C) {k : ℕ} {s : Finset ℕ} {α : ℕ → ℝ}
    (hα : IsConvFrom k s α) (z : Z) :
    |evalConv w s α z| ≤ C := by
  calc
    |evalConv w s α z| ≤ ∑ n ∈ s, |α n * w n z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ s, α n * |w n z| := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hα.2.1 n)]
    _ ≤ ∑ n ∈ s, α n * C :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hC n z) (hα.2.1 n)
    _ = (∑ n ∈ s, α n) * C := (Finset.sum_mul s α C).symm
    _ = C := by rw [hα.2.2.2, one_mul]

private lemma isConvFrom_mono {k m : ℕ} (hkm : k ≤ m) {s : Finset ℕ} {α : ℕ → ℝ}
    (hα : IsConvFrom m s α) : IsConvFrom k s α :=
  ⟨fun n hn ↦ hkm.trans (hα.1 n hn), hα.2⟩

private lemma isConvFrom_single (k : ℕ) :
    IsConvFrom k {k} (fun n ↦ if n = k then 1 else 0) := by
  refine ⟨fun n hn ↦ ?_, fun n ↦ ?_, fun n hn ↦ ?_, by simp⟩
  · rw [Finset.mem_singleton] at hn
    exact hn.ge
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.mem_singleton] at hn
    exact ite_eq_right fun h ↦ (hn h).elim

private lemma isConvFrom_biUnion {ι Z : Type*} {w : ℕ → Z → ℝ} {k : ℕ}
    (m : Finset ι) {μ : ι → ℝ} (hμ0 : ∀ i ∈ m, 0 ≤ μ i) (hμ1 : (∑ i ∈ m, μ i) = 1)
    {s : ι → Finset ℕ} {α : ι → ℕ → ℝ} (hα : ∀ i ∈ m, IsConvFrom k (s i) (α i)) :
    IsConvFrom k (m.biUnion s) (fun n ↦ ∑ i ∈ m, μ i * α i n) ∧
      ∀ z : Z, evalConv w (m.biUnion s) (fun n ↦ ∑ i ∈ m, μ i * α i n) z =
        ∑ i ∈ m, μ i * evalConv w (s i) (α i) z := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun z ↦ ?_⟩
  · intro n hn
    obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.1 hn
    exact (hα i hi).1 n hni
  · intro n
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hμ0 i hi) ((hα i hi).2.1 n)
  · intro n hn
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hni : n ∉ s i := fun h ↦ hn (Finset.mem_biUnion.2 ⟨i, hi, h⟩)
    rw [(hα i hi).2.2.1 n hni, mul_zero]
  · calc
      ∑ n ∈ m.biUnion s, ∑ i ∈ m, μ i * α i n
          = ∑ i ∈ m, ∑ n ∈ m.biUnion s, μ i * α i n := Finset.sum_comm
      _ = ∑ i ∈ m, μ i * ∑ n ∈ m.biUnion s, α i n :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i ∈ m, μ i * ∑ n ∈ s i, α i n := by
          refine Finset.sum_congr rfl fun i hi ↦ congrArg (μ i * ·) ?_
          symm
          refine Finset.sum_subset (Finset.subset_biUnion_of_mem s hi) fun n _ hni ↦
            (hα i hi).2.2.1 n hni
      _ = ∑ i ∈ m, μ i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(hα i hi).2.2.2, mul_one]
      _ = 1 := hμ1
  · simp only [evalConv]
    calc
      ∑ n ∈ m.biUnion s, (∑ i ∈ m, μ i * α i n) * w n z
          = ∑ n ∈ m.biUnion s, ∑ i ∈ m, μ i * (α i n * w n z) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
      _ = ∑ i ∈ m, ∑ n ∈ m.biUnion s, μ i * (α i n * w n z) := Finset.sum_comm
      _ = ∑ i ∈ m, μ i * ∑ n ∈ m.biUnion s, α i n * w n z :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i ∈ m, μ i * ∑ n ∈ s i, α i n * w n z := by
          refine Finset.sum_congr rfl fun i hi ↦ congrArg (μ i * ·) ?_
          symm
          refine Finset.sum_subset (Finset.subset_biUnion_of_mem s hi) fun n _ hni ↦ by
            rw [(hα i hi).2.2.1 n hni, zero_mul]

private lemma two_zpow_eq_two_mul (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
  have hne : (2 : ℝ) ≠ 0 := by norm_num
  rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hne]
  norm_num
  ring

private lemma sum_two_zpow_add_eq_one (d : ℕ) :
    (∑ m ∈ Finset.range d, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) + (2 : ℝ) ^ (-(d : ℤ)) = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hpow : (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(d : ℤ)) := by
      rw [two_zpow_eq_two_mul d]
      ring
    rw [hpow, ih]

private lemma tsum_two_zpow_shift (K₀ : ℕ) :
    HasSum (fun m : ℕ ↦ (2 : ℝ) ^ (-((K₀ + m + 1 : ℕ) : ℤ))) ((2 : ℝ) ^ (-(K₀ : ℤ))) := by
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
    have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
  have hmul : HasSum (fun m : ℕ ↦ (2 : ℝ) ^ (-((K₀ + 1 : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ m)
      ((2 : ℝ) ^ (-((K₀ + 1 : ℕ) : ℤ)) * 2) :=
    hgeom.mul_left _
  have hlim : (2 : ℝ) ^ (-((K₀ + 1 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-(K₀ : ℤ)) := by
    rw [two_zpow_eq_two_mul K₀]
    ring
  rw [hlim] at hmul
  refine hmul.congr_fun fun m ↦ ?_
  have hne : (2 : ℝ) ≠ 0 := by norm_num
  have heq : (-((K₀ + m + 1 : ℕ) : ℤ)) = -((K₀ + 1 : ℕ) : ℤ) + -(m : ℤ) := by
    push_cast
    ring
  rw [heq, zpow_add₀ hne]
  congr 1
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma abs_add_two_zpow_evalConv_le {Z : Type*} {w : ℕ → Z → ℝ} {C : ℝ}
    (hC : ∀ n z, |w n z| ≤ C) {k : ℕ} {U : Z → ℝ} (hU : ∀ z : Z, |U z| ≤ C)
    {s : Finset ℕ} {α : ℕ → ℝ} (hα : IsConvFrom k s α) (z : Z) :
    |U z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w s α z| ≤ C + C := by
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) := zpow_nonneg (by norm_num) _
  have h2le : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hU z)
  have hq : |evalConv w s α z| ≤ C := abs_evalConv_le hC hα z
  calc
    |U z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w s α z|
        ≤ |U z| + |(2 : ℝ) ^ (-(k : ℤ)) * evalConv w s α z| := abs_add_le _ _
    _ = |U z| + (2 : ℝ) ^ (-(k : ℤ)) * |evalConv w s α z| := by
        rw [abs_mul, abs_of_nonneg h2pos]
    _ ≤ C + 1 * C := add_le_add (hU z) (mul_le_mul h2le hq (abs_nonneg _) (by norm_num))
    _ = C + C := by rw [one_mul]

private lemma simonsObj_bounds {Z : Type*} {w : ℕ → Z → ℝ} {C : ℝ}
    (hC : ∀ n z, |w n z| ≤ C) [Nonempty Z] (k : ℕ) (U : Z → ℝ) (hU : ∀ z : Z, |U z| ≤ C) :
    (∀ q : { q : Finset ℕ × (ℕ → ℝ) // IsConvFrom k q.1 q.2 },
      BddAbove (Set.range (fun z : Z ↦
        U z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w q.val.1 q.val.2 z))) ∧
    BddBelow (Set.range (fun q : { q : Finset ℕ × (ℕ → ℝ) // IsConvFrom k q.1 q.2 } ↦
      sSup (Set.range (fun z : Z ↦
        U z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w q.val.1 q.val.2 z)))) := by
  have hbdd_z (q : { q : Finset ℕ × (ℕ → ℝ) // IsConvFrom k q.1 q.2 }) :
      BddAbove (Set.range (fun z : Z ↦
        U z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w q.val.1 q.val.2 z)) := by
    refine ⟨C + C, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (abs_le.1 (abs_add_two_zpow_evalConv_le hC hU q.property z)).2
  refine ⟨hbdd_z, ⟨-C - C, ?_⟩⟩
  rintro _ ⟨q, rfl⟩
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have h1 := (abs_le.1 (abs_add_two_zpow_evalConv_le hC hU q.property z₀)).1
  have hz₀ := le_csSup (hbdd_z q) ⟨z₀, rfl⟩
  linarith

private lemma exists_convStep {Z : Type*} (w : ℕ → Z → ℝ)
    (k : ℕ) (U : Z → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ p : Finset ℕ × (ℕ → ℝ),
      IsConvFrom k p.1 p.2 ∧
        sSup (Set.range (fun z : Z ↦ U z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w p.1 p.2 z)) <
          sInf (Set.range (fun q : { q : Finset ℕ × (ℕ → ℝ) // IsConvFrom k q.1 q.2 } ↦
            sSup (Set.range (fun z : Z ↦
              U z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w q.val.1 q.val.2 z)))) + η := by
  let Conv := { q : Finset ℕ × (ℕ → ℝ) // IsConvFrom k q.1 q.2 }
  let obj : Conv → ℝ := fun q ↦
    sSup (Set.range (fun z : Z ↦ U z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w q.val.1 q.val.2 z))
  have hConv_ne : Nonempty Conv := ⟨⟨({k}, fun n ↦ if n = k then 1 else 0), isConvFrom_single k⟩⟩
  have hlt : sInf (Set.range obj) < sInf (Set.range obj) + η := lt_add_of_pos_right _ hη
  obtain ⟨r, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt (Set.range_nonempty obj) hlt
  exact ⟨q.val, q.property, hq⟩

private noncomputable def chooseConvStep {Z : Type*} (w : ℕ → Z → ℝ)
    (k : ℕ) (U : Z → ℝ) (η : ℝ) (hη : 0 < η) :
    { p : Finset ℕ × (ℕ → ℝ) //
      IsConvFrom k p.1 p.2 ∧
        sSup (Set.range (fun z : Z ↦ U z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w p.1 p.2 z)) <
          sInf (Set.range (fun q : { q : Finset ℕ × (ℕ → ℝ) // IsConvFrom k q.1 q.2 } ↦
            sSup (Set.range (fun z : Z ↦
              U z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w q.val.1 q.val.2 z)))) + η } :=
  let h := exists_convStep w k U η hη
  ⟨Classical.choose h, Classical.choose_spec h⟩

private lemma simons_tsum_conv {Z : Type*} (w : ℕ → Z → ℝ) {C : ℝ}
    (hC : ∀ n z, |w n z| ≤ C) (s : ℕ → Finset ℕ) (α : ℕ → ℕ → ℝ)
    (hq : ∀ j, IsConvFrom j (s j) (α j)) :
    ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧ Summable t ∧ (∑' n, t n) = 1 ∧
      ∀ z : Z, (∑' n, t n * w n z) =
        ∑' j : ℕ, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * evalConv w (s j) (α j) z := by
  let f : ℕ → ℕ → ℝ := fun j n ↦ (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * α j n
  have hf_nonneg (j n : ℕ) : 0 ≤ f j n :=
    mul_nonneg (zpow_nonneg (by norm_num) _) ((hq j).2.1 n)
  have hf_row (j : ℕ) : HasSum (fun n ↦ f j n) ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
    have hfin : HasSum (fun n ↦ f j n) (∑ n ∈ s j, f j n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        simp only [f, (hq j).2.2.1 n hn, mul_zero]
    have hsum_eq : (∑ n ∈ s j, f j n) = (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by
      simp only [f, ← Finset.mul_sum, (hq j).2.2.2, mul_one]
    exact hsum_eq ▸ hfin
  have hpow_hasSum : HasSum (fun j : ℕ ↦ (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) 1 := by
    simpa using tsum_two_zpow_shift 0
  have hf_summ : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p ↦ hf_nonneg p.1 p.2)).2
      ⟨fun j ↦ (hf_row j).summable, ?_⟩
    simpa only [Function.uncurry_apply_pair, fun j ↦ (hf_row j).tsum_eq] using
      hpow_hasSum.summable
  let t : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range (n + 1), f j n
  have ht_col (n : ℕ) : HasSum (fun j ↦ f j n) (t n) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    have hnj : n ∉ s j := fun hns ↦ by
      have := (hq j).1 n hns
      omega
    simp [f, (hq j).2.2.1 n hnj]
  have ht_summ : Summable t := by
    have hswap : Summable (fun n ↦ ∑' j, f j n) := hf_summ.prod_symm.prod
    simpa only [fun n ↦ (ht_col n).tsum_eq] using hswap
  have ht_sum_one : (∑' n, t n) = 1 := by
    calc
      ∑' n, t n = ∑' n, ∑' j, f j n := by simp only [fun n ↦ (ht_col n).tsum_eq]
      _ = ∑' j, ∑' n, f j n := hf_summ.tsum_comm
      _ = ∑' j, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by simp only [fun j ↦ (hf_row j).tsum_eq]
      _ = 1 := hpow_hasSum.tsum_eq
  refine ⟨t, fun n ↦ Finset.sum_nonneg fun j _ ↦ hf_nonneg j n, ht_summ, ht_sum_one, fun z ↦ ?_⟩
  let g : ℕ → ℕ → ℝ := fun j n ↦ f j n * w n z
  have hg_summ : Summable (Function.uncurry g) := by
    refine (hf_summ.mul_left C).of_norm_bounded fun p ↦ ?_
    change |f p.1 p.2 * w p.2 z| ≤ C * f p.1 p.2
    rw [abs_mul, abs_of_nonneg (hf_nonneg p.1 p.2), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC p.2 z) (hf_nonneg p.1 p.2)
  have hg_col (n : ℕ) : HasSum (fun j ↦ g j n) (t n * w n z) := (ht_col n).mul_right (w n z)
  have hg_row (j : ℕ) :
      HasSum (fun n ↦ g j n) ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * evalConv w (s j) (α j) z) := by
    have hfin : HasSum (fun n ↦ g j n) (∑ n ∈ s j, g j n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        simp only [g, f, (hq j).2.2.1 n hn, mul_zero, zero_mul]
    have hsum_eq : (∑ n ∈ s j, g j n) =
        (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * evalConv w (s j) (α j) z := by
      simp only [g, f, evalConv, Finset.mul_sum, mul_assoc]
    exact hsum_eq ▸ hfin
  calc
    ∑' n, t n * w n z = ∑' n, ∑' j, g j n := by simp only [fun n ↦ (hg_col n).tsum_eq]
    _ = ∑' j, ∑' n, g j n := hg_summ.tsum_comm
    _ = ∑' j, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * evalConv w (s j) (α j) z := by
        simp only [fun j ↦ (hg_row j).tsum_eq]

private lemma simons_tail_conv {Z : Type*} (w : ℕ → Z → ℝ) (U : ℕ → Z → ℝ)
    (s : ℕ → Finset ℕ) (α : ℕ → ℕ → ℝ) (hq : ∀ j, IsConvFrom j (s j) (α j))
    (hU_sum : ∀ k z,
      U k z = ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * evalConv w (s j) (α j) z)
    (k d : ℕ) :
    ∃ s' : Finset ℕ, ∃ α' : ℕ → ℝ,
      IsConvFrom k s' α' ∧
        ∀ z : Z, U k z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w s' α' z =
          U (k + d) z + (2 : ℝ) ^ (-((k + d : ℕ) : ℤ)) * evalConv w (s (k + d)) (α (k + d)) z := by
  let μ : Option (Fin d) → ℝ := fun
    | some m => (2 : ℝ) ^ (-((m.val + 1 : ℕ) : ℤ))
    | none => (2 : ℝ) ^ (-(d : ℤ))
  let sFam : Option (Fin d) → Finset ℕ := fun
    | some m => s (k + m.val)
    | none => s (k + d)
  let αFam : Option (Fin d) → ℕ → ℝ := fun
    | some m => α (k + m.val)
    | none => α (k + d)
  have hμ0 : ∀ i ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ μ i := fun i _ ↦ by
    cases i <;> exact zpow_nonneg (by norm_num) _
  have hμ1 : (∑ i : Option (Fin d), μ i) = 1 := by
    rw [Fintype.sum_option, add_comm]
    have hfin : (∑ m : Fin d, μ (some m)) =
        ∑ m ∈ Finset.range d, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) :=
      Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) d
    rw [hfin]
    exact sum_two_zpow_add_eq_one d
  have hαFam : ∀ i ∈ (Finset.univ : Finset (Option (Fin d))), IsConvFrom k (sFam i) (αFam i) := by
    intro i _
    cases i with
    | some m => exact isConvFrom_mono (by omega) (hq (k + m.val))
    | none => exact isConvFrom_mono (by omega) (hq (k + d))
  obtain ⟨hcomb, heval⟩ := isConvFrom_biUnion Finset.univ hμ0 hμ1 hαFam
  refine ⟨_, _, hcomb, fun z ↦ ?_⟩
  rw [heval z, Fintype.sum_option]
  have hfin : (∑ m : Fin d, μ (some m) * evalConv w (sFam (some m)) (αFam (some m)) z) =
      ∑ m ∈ Finset.range d, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) *
        evalConv w (s (k + m)) (α (k + m)) z :=
    Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) *
      evalConv w (s (k + m)) (α (k + m)) z) d
  rw [hfin]
  have hne2 : (2 : ℝ) ≠ 0 := by norm_num
  have heq_sum : (2 : ℝ) ^ (-(k : ℤ)) *
      (μ none * evalConv w (sFam none) (αFam none) z +
        ∑ m ∈ Finset.range d, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) *
          evalConv w (s (k + m)) (α (k + m)) z) =
      (∑ m ∈ Finset.range d,
        (2 : ℝ) ^ (-((k + m + 1 : ℕ) : ℤ)) * evalConv w (s (k + m)) (α (k + m)) z) +
        (2 : ℝ) ^ (-((k + d : ℕ) : ℤ)) * evalConv w (s (k + d)) (α (k + d)) z := by
    rw [mul_add, Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc]
      congr 1
      have hpow : (-((k : ℤ))) + (-((m + 1 : ℕ) : ℤ)) = -((k + m + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [← zpow_add₀ hne2, hpow]
    · simp only [μ, sFam, αFam, ← mul_assoc]
      congr 1
      have hpow : (-((k : ℤ))) + (-(d : ℤ)) = -((k + d : ℕ) : ℤ) := by
        push_cast; ring
      rw [← zpow_add₀ hne2, hpow]
  rw [heq_sum, hU_sum (k + d) z, hU_sum k z, Finset.sum_range_add]
  ring

private lemma simons_U_upper {Z : Type*} (w : ℕ → Z → ℝ) (U : ℕ → Z → ℝ)
    (s : ℕ → Finset ℕ) (α : ℕ → ℕ → ℝ) (M ε : ℝ) (hε : 0 < ε)
    (hU_zero : ∀ z : Z, U 0 z = 0)
    (hU_succ : ∀ k z,
      U (k + 1) z = U k z + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * evalConv w (s k) (α k) z)
    (hstep_sup : ∀ k z,
      U k z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w (s k) (α k) z ≤
        M + (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (ε / 2))
    (k : ℕ) (z : Z) :
    U k z ≤ (1 - (2 : ℝ) ^ (-(k : ℤ))) * M + (2 : ℝ) ^ (-(k : ℤ)) * (ε / 4) := by
  have hupper : ∀ m : ℕ,
      U m z ≤ (1 - (2 : ℝ) ^ (-(m : ℤ))) * M +
        (2 : ℝ) ^ (-(m : ℤ)) * ((ε / 4) * (1 - (2 : ℝ) ^ (-(m : ℤ)))) := by
    intro m
    induction m with
    | zero => simp [hU_zero]
    | succ m ih =>
      have hpow := two_zpow_eq_two_mul m
      have hmid : U (m + 1) z = (1 / 2 : ℝ) * U m z +
          (1 / 2 : ℝ) * (U m z + (2 : ℝ) ^ (-(m : ℤ)) * evalConv w (s m) (α m) z) := by
        rw [hU_succ m z, hpow]
        ring
      have hcomb := add_le_add
        (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (mul_le_mul_of_nonneg_left (hstep_sup m z) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      rw [← hmid] at hcomb
      have h4pow : (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
        rw [← mul_zpow]
        norm_num
      have hrhs : (1 / 2 : ℝ) * ((1 - (2 : ℝ) ^ (-(m : ℤ))) * M +
            (2 : ℝ) ^ (-(m : ℤ)) * ((ε / 4) * (1 - (2 : ℝ) ^ (-(m : ℤ))))) +
          (1 / 2 : ℝ) * (M + (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * (ε / 2)) =
          (1 - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) * M +
            (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) *
              ((ε / 4) * (1 - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) := by
        rw [h4pow, hpow]
        ring
      exact hcomb.trans_eq hrhs
  refine (hupper k).trans ?_
  gcongr
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (zpow_nonneg (by norm_num) _))

private lemma simons_V_diff {Z : Type*} (w : ℕ → Z → ℝ) {C : ℝ}
    (hC : ∀ n z, |w n z| ≤ C) (U : ℕ → Z → ℝ) (Uinf : Z → ℝ)
    (s : ℕ → Finset ℕ) (α : ℕ → ℕ → ℝ) (hq : ∀ j, IsConvFrom j (s j) (α j))
    (hUinf_tail : ∀ k z,
      Uinf z = U k z + ∑' m : ℕ, (2 : ℝ) ^ (-((k + m + 1 : ℕ) : ℤ)) *
        evalConv w (s (k + m)) (α (k + m)) z)
    (N : ℕ) (z : Z) :
    |(U N z + (2 : ℝ) ^ (-(N : ℤ)) * evalConv w (s N) (α N) z) - Uinf z| ≤
      2 * (2 : ℝ) ^ (-(N : ℤ)) * C := by
  rw [hUinf_tail N z]
  have hsub : (U N z + (2 : ℝ) ^ (-(N : ℤ)) * evalConv w (s N) (α N) z) -
      (U N z + ∑' m : ℕ, (2 : ℝ) ^ (-((N + m + 1 : ℕ) : ℤ)) *
        evalConv w (s (N + m)) (α (N + m)) z) =
      (2 : ℝ) ^ (-(N : ℤ)) * evalConv w (s N) (α N) z -
        ∑' m : ℕ, (2 : ℝ) ^ (-((N + m + 1 : ℕ) : ℤ)) *
          evalConv w (s (N + m)) (α (N + m)) z := by
    ring
  rw [hsub]
  have htail_norm :
      ‖∑' m : ℕ, (2 : ℝ) ^ (-((N + m + 1 : ℕ) : ℤ)) *
          evalConv w (s (N + m)) (α (N + m)) z‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) * C := by
    refine tsum_of_norm_bounded ((tsum_two_zpow_shift N).mul_right C) fun m ↦ ?_
    change |(2 : ℝ) ^ (-((N + m + 1 : ℕ) : ℤ)) * evalConv w (s (N + m)) (α (N + m)) z| ≤
      (2 : ℝ) ^ (-((N + m + 1 : ℕ) : ℤ)) * C
    rw [abs_mul, abs_of_nonneg (zpow_nonneg (by norm_num) _)]
    exact mul_le_mul_of_nonneg_left (abs_evalConv_le hC (hq (N + m)) z)
      (zpow_nonneg (by norm_num) _)
  have hhead_norm :
      |(2 : ℝ) ^ (-(N : ℤ)) * evalConv w (s N) (α N) z| ≤ (2 : ℝ) ^ (-(N : ℤ)) * C := by
    rw [abs_mul, abs_of_nonneg (zpow_nonneg (by norm_num) _)]
    exact mul_le_mul_of_nonneg_left (abs_evalConv_le hC (hq N) z) (zpow_nonneg (by norm_num) _)
  exact (abs_sub _ _).trans ((add_le_add hhead_norm htail_norm).trans_eq (by ring))

private lemma tendsto_add_two_mul_two_zpow_const (M C : ℝ) (k : ℕ) :
    Tendsto (fun d : ℕ ↦ M + 2 * (2 : ℝ) ^ (-((k + d : ℕ) : ℤ)) * C) atTop (𝓝 M) := by
  have h2 : Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ (-((k + d : ℕ) : ℤ))) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat k)).congr fun d ↦ by
      rw [Function.comp_apply, add_comm d k, zpow_neg, zpow_natCast, one_div, inv_pow]
  simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul h2).mul_const C)

private lemma simons_tail_b {Z : Type*} (w : ℕ → Z → ℝ) {C : ℝ}
    (hC : ∀ n z, |w n z| ≤ C) (s : ℕ → Finset ℕ) (α : ℕ → ℕ → ℝ)
    (hq : ∀ j, IsConvFrom j (s j) (α j)) {b : Z} {K₀ : ℕ} {B_val : ℝ}
    (hK₀ : ∀ n, K₀ ≤ n → w n b ≤ B_val) :
    (∑' m : ℕ, (2 : ℝ) ^ (-((K₀ + m + 1 : ℕ) : ℤ)) * evalConv w (s (K₀ + m)) (α (K₀ + m)) b) ≤
      (2 : ℝ) ^ (-(K₀ : ℤ)) * B_val := by
  have hsumm_lhs : Summable (fun m : ℕ ↦
      (2 : ℝ) ^ (-((K₀ + m + 1 : ℕ) : ℤ)) * evalConv w (s (K₀ + m)) (α (K₀ + m)) b) := by
    refine ((tsum_two_zpow_shift K₀).summable.mul_left C).of_norm_bounded fun m ↦ ?_
    change |(2 : ℝ) ^ (-((K₀ + m + 1 : ℕ) : ℤ)) * evalConv w (s (K₀ + m)) (α (K₀ + m)) b| ≤
      C * (2 : ℝ) ^ (-((K₀ + m + 1 : ℕ) : ℤ))
    rw [abs_mul, abs_of_nonneg (zpow_nonneg (by norm_num) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_evalConv_le hC (hq (K₀ + m)) b)
      (zpow_nonneg (by norm_num) _)
  have hpt (m : ℕ) :
      (2 : ℝ) ^ (-((K₀ + m + 1 : ℕ) : ℤ)) * evalConv w (s (K₀ + m)) (α (K₀ + m)) b ≤
        (2 : ℝ) ^ (-((K₀ + m + 1 : ℕ) : ℤ)) * B_val := by
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (by norm_num) _)
    calc
      evalConv w (s (K₀ + m)) (α (K₀ + m)) b
          ≤ ∑ n ∈ s (K₀ + m), α (K₀ + m) n * B_val := by
            refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ ((hq _).2.1 n)
            exact hK₀ n ((Nat.le_add_right K₀ m).trans ((hq _).1 n hn))
      _ = (∑ n ∈ s (K₀ + m), α (K₀ + m) n) * B_val := (Finset.sum_mul _ _ _).symm
      _ = B_val := by rw [(hq _).2.2.2, one_mul]
  calc
    ∑' m : ℕ, (2 : ℝ) ^ (-((K₀ + m + 1 : ℕ) : ℤ)) * evalConv w (s (K₀ + m)) (α (K₀ + m)) b
        ≤ ∑' m : ℕ, (2 : ℝ) ^ (-((K₀ + m + 1 : ℕ) : ℤ)) * B_val :=
          hsumm_lhs.tsum_le_tsum hpt ((tsum_two_zpow_shift K₀).summable.mul_right _)
    _ = (2 : ℝ) ^ (-(K₀ : ℤ)) * B_val := by
        rw [tsum_mul_right, (tsum_two_zpow_shift K₀).tsum_eq]

end SimonsHelpers

section SimonsInequality

variable {Z : Type*} {B : Set Z} {w : ℕ → Z → ℝ}

/-- **Simons' inequality**: if a uniformly bounded sequence `w : ℕ → Z → ℝ` satisfies the
convex-series attainment property on `B ⊆ Z` and `limsup_{n → ∞} w n b ≤ r` in `EReal` for every
`b ∈ B`, then for every `ε > 0` there is a finite convex combination of `(w n)` strictly bounded
above by `r + ε` uniformly on `Z`. -/
theorem simons_inequality
    (hbound : ∃ C : ℝ, ∀ n z, |w n z| ≤ C)
    (hattain : ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → Summable t → (∑' n, t n) = 1 →
      ∃ b ∈ B, ∀ z : Z, (∑' n, t n * w n z) ≤ ∑' n, t n * w n b)
    {r ε : ℝ}
    (hlim : ∀ b ∈ B, Filter.limsup (fun n ↦ (w n b : EReal)) Filter.atTop ≤ (r : EReal))
    (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (c : ℕ → ℝ),
      (∀ n ∈ s, 0 ≤ c n) ∧ (∑ n ∈ s, c n) = 1 ∧
        ∀ z : Z, (∑ n ∈ s, c n * w n z) < r + ε := by
  classical
  have ht0_summ : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    exact ite_eq_right fun h ↦ (hn h).elim
  have ht0_sum : (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0) = 1 := by
    rw [tsum_eq_single (0 : ℕ)]
    · simp
    · intro n hn
      exact ite_eq_right fun h ↦ (hn h).elim
  obtain ⟨b₀, _⟩ := hattain (fun n ↦ if n = 0 then 1 else 0)
    (fun n ↦ by split_ifs <;> norm_num) ht0_summ ht0_sum
  have hZne : Nonempty Z := ⟨b₀⟩
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 b₀)
  by_contra hcontra
  push Not at hcontra
  let η : ℕ → ℝ := fun k ↦ (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (ε / 2)
  have hη_pos (k : ℕ) : 0 < η k := mul_pos (zpow_pos (by norm_num) _) (half_pos hε)
  let State (k : ℕ) := { U : Z → ℝ // ∀ z : Z, |U z| ≤ (1 - (2 : ℝ) ^ (-(k : ℤ))) * C }
  let step : ∀ k : ℕ, State k := Nat.rec
    ⟨0, fun z ↦ by simp⟩
    (fun k U ↦
      let q := chooseConvStep w k U.val (η k) (hη_pos k)
      ⟨fun z ↦ U.val z + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * evalConv w q.val.1 q.val.2 z, fun z ↦ by
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := zpow_nonneg (by norm_num) _
        calc
          |U.val z + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * evalConv w q.val.1 q.val.2 z|
              ≤ |U.val z| + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * |evalConv w q.val.1 q.val.2 z| := by
                simpa only [abs_mul, abs_of_nonneg h2pos] using
                  abs_add_le (U.val z)
                    ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * evalConv w q.val.1 q.val.2 z)
          _ ≤ (1 - (2 : ℝ) ^ (-(k : ℤ))) * C + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * C :=
              add_le_add (U.property z)
                (mul_le_mul_of_nonneg_left (abs_evalConv_le hC q.property.1 z) h2pos)
          _ = (1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) * C := by
              rw [two_zpow_eq_two_mul k]; ring⟩)
  let U : ℕ → Z → ℝ := fun k ↦ (step k).val
  have hUk_bound (k : ℕ) (z : Z) : |U k z| ≤ C := ((step k).property z).trans <|
    mul_le_of_le_one_left hC0 (sub_le_self _ (zpow_nonneg (by norm_num) _))
  let q := fun k ↦ chooseConvStep w k (U k) (η k) (hη_pos k)
  let s : ℕ → Finset ℕ := fun k ↦ (q k).val.1
  let α : ℕ → ℕ → ℝ := fun k ↦ (q k).val.2
  have hq_conv (k : ℕ) : IsConvFrom k (s k) (α k) := (q k).property.1
  have hU_zero (z : Z) : U 0 z = 0 := rfl
  have hU_succ (k : ℕ) (z : Z) :
      U (k + 1) z = U k z + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * evalConv w (s k) (α k) z := rfl
  have hU_sum (k : ℕ) (z : Z) :
      U k z = ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * evalConv w (s j) (α j) z := by
    induction k with
    | zero => simp [hU_zero]
    | succ k ih => rw [Finset.sum_range_succ, ← ih, hU_succ]
  obtain ⟨t, ht_nonneg, ht_summ, ht_sum_one, hUinf_eq⟩ :=
    simons_tsum_conv w hC s α hq_conv
  obtain ⟨b, hbB, hbmax⟩ := hattain t ht_nonneg ht_summ ht_sum_one
  let Uinf : Z → ℝ := fun z ↦ ∑' n, t n * w n z
  let M : ℝ := Uinf b
  have hUinf_tail (k : ℕ) (z : Z) :
      Uinf z = U k z + ∑' m : ℕ, (2 : ℝ) ^ (-((k + m + 1 : ℕ) : ℤ)) *
        evalConv w (s (k + m)) (α (k + m)) z := by
    have hpow_summ : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
      simpa only [zero_add] using (tsum_two_zpow_shift 0).summable
    have hsumm_j : Summable (fun j : ℕ ↦
        (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * evalConv w (s j) (α j) z) := by
      refine (hpow_summ.mul_left C).of_norm_bounded fun j ↦ ?_
      change |(2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * evalConv w (s j) (α j) z| ≤
        C * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))
      rw [abs_mul, abs_of_nonneg (zpow_nonneg (by norm_num) _), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_evalConv_le hC (hq_conv j) z)
        (zpow_nonneg (by norm_num) _)
    rw [show Uinf z = ∑' j, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * evalConv w (s j) (α j) z from
      hUinf_eq z, ← hsumm_j.sum_add_tsum_nat_add k, hU_sum k z]
    congr 1
    exact tsum_congr fun m ↦ by rw [add_comm m k]
  let V : ℕ → Z → ℝ := fun N z ↦ U N z + (2 : ℝ) ^ (-(N : ℤ)) * evalConv w (s N) (α N) z
  have hV_diff := simons_V_diff w hC U Uinf s α hq_conv hUinf_tail
  have htail_conv := simons_tail_conv w U s α hq_conv hU_sum
  have hM_ge : r + ε ≤ M := by
    have hbound_N (N : ℕ) : r + ε ≤ M + 2 * (2 : ℝ) ^ (-(N : ℤ)) * C := by
      obtain ⟨sN, αN, hN_conv, hN_eq⟩ := htail_conv 0 N
      have hN0 : U 0 = 0 := rfl
      obtain ⟨zN, hzN⟩ := hcontra sN αN (fun n _ ↦ hN_conv.2.1 n) hN_conv.2.2.2
      have hV_eq : evalConv w sN αN zN = V N zN := by simpa [hN0, V] using hN_eq zN
      change evalConv w sN αN zN ≥ r + ε at hzN
      rw [hV_eq] at hzN
      linarith [(abs_le.1 (hV_diff N zN)).2, hbmax zN]
    have htend : Tendsto (fun N : ℕ ↦ M + 2 * (2 : ℝ) ^ (-(N : ℤ)) * C) atTop (𝓝 M) := by
      simpa only [zero_add] using tendsto_add_two_mul_two_zpow_const M C 0
    exact ge_of_tendsto htend (Eventually.of_forall hbound_N)
  have hstep_sup (k : ℕ) (z : Z) :
      U k z + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w (s k) (α k) z ≤ M + η k := by
    let objFun := fun q' : { q' : Finset ℕ × (ℕ → ℝ) // IsConvFrom k q'.1 q'.2 } ↦
      sSup (Set.range (fun z' : Z ↦
        U k z' + (2 : ℝ) ^ (-(k : ℤ)) * evalConv w q'.val.1 q'.val.2 z'))
    have hbounds := simonsObj_bounds hC k (U k) (hUk_bound k)
    have hinf_le : sInf (Set.range objFun) ≤ M := by
      have hbound_d (d : ℕ) :
          sInf (Set.range objFun) ≤ M + 2 * (2 : ℝ) ^ (-((k + d : ℕ) : ℤ)) * C := by
        obtain ⟨s', α', hs', heq'⟩ := htail_conv k d
        have hobj_le : objFun ⟨(s', α'), hs'⟩ ≤ M + 2 * (2 : ℝ) ^ (-((k + d : ℕ) : ℤ)) * C := by
          refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨z', rfl⟩
          dsimp only
          rw [heq' z']
          linarith [(abs_le.1 (hV_diff (k + d) z')).2, hbmax z']
        exact (csInf_le hbounds.2 ⟨⟨(s', α'), hs'⟩, rfl⟩).trans hobj_le
      exact ge_of_tendsto (tendsto_add_two_mul_two_zpow_const M C k)
        (Eventually.of_forall hbound_d)
    have hz_le := le_csSup (hbounds.1 ⟨(s k, α k), hq_conv k⟩) ⟨z, rfl⟩
    have hq_lt := (q k).property.2.le
    linarith
  have hUk_le := simons_U_upper w U s α M ε hε hU_zero hU_succ hstep_sup
  have hlim_lt : Filter.limsup (fun n ↦ (w n b : EReal)) Filter.atTop <
      ((r + ε / 4 : ℝ) : EReal) :=
    (hlim b hbB).trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right r (by positivity)))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt hlim_lt)
  have htail_b := simons_tail_b w hC s α hq_conv
    (fun n hn ↦ (EReal.coe_lt_coe_iff.1 (hK₀ n hn)).le)
  have hM_le : M ≤ r + ε / 2 := by
    have hM_eq := hUinf_tail K₀ b
    have hcomb := add_le_add (hUk_le K₀ b) htail_b
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(K₀ : ℤ)) := zpow_pos (by norm_num) _
    have hscaled : (2 : ℝ) ^ (-(K₀ : ℤ)) * M ≤ (2 : ℝ) ^ (-(K₀ : ℤ)) * (r + ε / 2) := by
      linarith [hM_eq]
    exact le_of_mul_le_mul_left hscaled hpow_pos
  linarith

/-- Contrapositive `EReal` `limsup` criterion from Simons' inequality: if a sequence `(w n)`
attaining its suprema on convex-weight series over `B ⊆ Z` satisfies `b ≤ w n z₀` for all `n` at
some `z₀ ∈ Z` with `a < b`, then some `p ∈ B` satisfies `a < limsup_{n → ∞} w n p` in `EReal`. -/
theorem lt_limsup_of_forall_le_simons
    (hbound : ∃ C : ℝ, ∀ n z, |w n z| ≤ C)
    (hattain : ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → Summable t → (∑' n, t n) = 1 →
      ∃ b ∈ B, ∀ z : Z, (∑' n, t n * w n z) ≤ ∑' n, t n * w n b)
    {z₀ : Z} {a b : ℝ} (hab : a < b) (hz₀ : ∀ n, b ≤ w n z₀) :
    ∃ p ∈ B, (a : EReal) < Filter.limsup (fun n ↦ (w n p : EReal)) Filter.atTop := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨s, c, hc0, hc1, hlt⟩ :=
    simons_inequality hbound hattain hcontra (r := a) (ε := b - a) (sub_pos.2 hab)
  have hle : b ≤ ∑ n ∈ s, c n * w n z₀ := by
    calc
      b = (∑ n ∈ s, c n) * b := by rw [hc1, one_mul]
      _ = ∑ n ∈ s, c n * b := Finset.sum_mul s c b
      _ ≤ ∑ n ∈ s, c n * w n z₀ :=
          Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hz₀ n) (hc0 n hn)
  have hltz := hlt z₀
  rw [add_sub_cancel] at hltz
  exact hltz.not_ge hle

end SimonsInequality

/-! ### Bauer's maximum principle (private) and Rainwater's theorem -/

section RainwaterReal

private lemma exists_mem_extremePoints_isMaxOn_of_continuousOn {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {f : E → ℝ} (hf_cont : ContinuousOn f K)
    (hf_aff : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y) :
    ∃ e ∈ K.extremePoints ℝ, IsMaxOn f K e := by
  obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK.exists_isMaxOn hKne hf_cont
  let M : Set E := {x ∈ K | ∀ y ∈ K, f y ≤ f x}
  have hM_eq : M = K ∩ f ⁻¹' Set.Ici (f x₀) := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1, hx.2 x₀ hx₀K⟩, fun hx ↦ ⟨hx.1, fun y hy ↦ (hx₀_max hy).trans hx.2⟩⟩
  have hM_closed : IsClosed M :=
    hM_eq ▸ hf_cont.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici
  have hM_comp : IsCompact M := hK.of_isClosed_subset hM_closed fun _ hx ↦ hx.1
  have hM_ne : M.Nonempty := ⟨x₀, hx₀K, fun y hy ↦ hx₀_max hy⟩
  have hM_ext : IsExtreme ℝ K M := by
    refine ⟨fun _ hx ↦ hx.1, ?_⟩
    rintro x₁ hx₁ x₂ hx₂ x hxM ⟨a, b, ha, hb, hab, hcomb⟩
    have haff := hf_aff x₁ hx₁ x₂ hx₂ a b ha.le hb.le hab
    rw [hcomb] at haff
    have h1' : a * f x₁ ≤ a * f x := mul_le_mul_of_nonneg_left (hxM.2 x₁ hx₁) ha.le
    have h2' : b * f x₂ ≤ b * f x := mul_le_mul_of_nonneg_left (hxM.2 x₂ hx₂) hb.le
    have hsum : a * f x + b * f x = f x := by linear_combination hab * f x
    have ha_eq : a * f x₁ = a * f x := by linarith
    have heq1 : f x₁ = f x := mul_left_cancel₀ ha.ne' ha_eq
    exact ⟨hx₁, fun y hy ↦ heq1.symm ▸ hxM.2 y hy⟩
  obtain ⟨e, he⟩ := hM_comp.extremePoints_nonempty hM_ne
  exact ⟨e, hM_ext.extremePoints_subset_extremePoints he, (extremePoints_subset he).2⟩

private lemma weakDual_closedBall_attains_tsum {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {y : ℕ → E} {C : ℝ} (hy : ∀ n, ‖y n‖ ≤ C)
    {t : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (htsum : Summable t) :
    ∃ e ∈ (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ,
      ∀ g ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1,
        (∑' n, t n * g (y n)) ≤ ∑' n, t n * e (y n) := by
  let K : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  let F : WeakDual ℝ E → ℝ := fun g ↦ ∑' n, t n * g (y n)
  have hC0 : 0 ≤ C := (norm_nonneg (y 0)).trans (hy 0)
  have hsumm_g (g : WeakDual ℝ E) : Summable (fun n ↦ t n * g (y n)) := by
    refine (htsum.mul_left (‖WeakDual.toStrongDual g‖ * C)).of_norm_bounded fun n ↦ ?_
    have hgn : ‖g (y n)‖ ≤ ‖WeakDual.toStrongDual g‖ * C :=
      ((WeakDual.toStrongDual g).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _))
    change |t n * g (y n)| ≤ (‖WeakDual.toStrongDual g‖ * C) * t n
    rw [abs_mul, abs_of_nonneg (ht0 n), mul_comm]
    exact mul_le_mul_of_nonneg_right hgn (ht0 n)
  have hF_aff : ∀ g₁ ∈ K, ∀ g₂ ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      F (a • g₁ + b • g₂) = a * F g₁ + b * F g₂ := by
    intro g₁ _ g₂ _ a b _ _ _
    simp only [F]
    calc
      ∑' n, t n * (a • g₁ + b • g₂) (y n)
          = ∑' n, (a * (t n * g₁ (y n)) + b * (t n * g₂ (y n))) := by
              refine tsum_congr fun n ↦ ?_
              change t n * (a * g₁ (y n) + b * g₂ (y n)) =
                a * (t n * g₁ (y n)) + b * (t n * g₂ (y n))
              ring
      _ = (∑' n, a * (t n * g₁ (y n))) + ∑' n, b * (t n * g₂ (y n)) :=
          ((hsumm_g g₁).mul_left a).tsum_add ((hsumm_g g₂).mul_left b)
      _ = a * (∑' n, t n * g₁ (y n)) + b * (∑' n, t n * g₂ (y n)) := by
          rw [tsum_mul_left, tsum_mul_left]
  have hF_unif : TendstoUniformlyOn
      (fun N (g : WeakDual ℝ E) ↦ ∑ n ∈ Finset.range N, t n * g (y n))
      F Filter.atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε' hε'
    have htsum_C : HasSum (fun n ↦ t n * C) (∑' n, t n * C) := (htsum.mul_right C).hasSum
    have htend_tail :
        Filter.Tendsto (fun N : ℕ ↦ (∑' n, t n * C) - ∑ n ∈ Finset.range N, t n * C)
          Filter.atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' n, t n * C)).sub htsum_C.tendsto_sum_nat
    filter_upwards [htend_tail.eventually (Metric.ball_mem_nhds 0 hε')] with N hN g hgK
    rw [Real.dist_eq]
    have hdiff : F g - ∑ n ∈ Finset.range N, t n * g (y n) =
        ∑' m : ℕ, t (m + N) * g (y (m + N)) := by
      dsimp only [F]
      rw [← (hsumm_g g).sum_add_tsum_nat_add N]
      ring_nf
      exact tsum_congr fun m ↦ by rw [add_comm m N]
    have htail_le : ‖∑' m : ℕ, t (m + N) * g (y (m + N))‖ ≤
        (∑' n, t n * C) - ∑ n ∈ Finset.range N, t n * C := by
      have hsumm_m : HasSum (fun m : ℕ ↦ t (m + N) * C)
          ((∑' n, t n * C) - ∑ n ∈ Finset.range N, t n * C) := by
        simpa only [add_comm N _] using (hasSum_nat_add_iff' N).2 htsum_C
      refine tsum_of_norm_bounded hsumm_m fun m ↦ ?_
      have hg_norm : ‖WeakDual.toStrongDual g‖ ≤ 1 := mem_closedBall_zero_iff.1 hgK
      have hgn : ‖g (y (m + N))‖ ≤ C :=
        ((WeakDual.toStrongDual g).le_opNorm _).trans
          ((mul_le_mul hg_norm (hy (m + N)) (norm_nonneg _) zero_le_one).trans (one_mul C).le)
      change |t (m + N) * g (y (m + N))| ≤ t (m + N) * C
      rw [abs_mul, abs_of_nonneg (ht0 (m + N))]
      exact mul_le_mul_of_nonneg_left hgn (ht0 (m + N))
    have hN' : (∑' n, t n * C) - ∑ n ∈ Finset.range N, t n * C < ε' := by
      rw [Real.dist_eq, sub_zero] at hN
      exact (le_abs_self _).trans_lt hN
    calc
      |F g - ∑ n ∈ Finset.range N, t n * g (y n)|
          = ‖∑' m : ℕ, t (m + N) * g (y (m + N))‖ := by rw [hdiff]; rfl
      _ ≤ (∑' n, t n * C) - ∑ n ∈ Finset.range N, t n * C := htail_le
      _ < ε' := hN'
  have hpart_cont (N : ℕ) :
      Continuous (fun g : WeakDual ℝ E ↦ ∑ n ∈ Finset.range N, t n * g (y n)) := by
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (continuous_const.mul (WeakDual.continuous_eval continuous_id (y N)))
  have hF_cont : ContinuousOn F K :=
    hF_unif.continuousOn (Eventually.of_forall fun N ↦ (hpart_cont N).continuousOn).frequently
  exact exists_mem_extremePoints_isMaxOn_of_continuousOn
    (WeakDual.isCompact_closedBall 0 1) ⟨0, by simp⟩ hF_cont hF_aff

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Rainwater's theorem (real case)**: in any real seminormed space `E` (with no completeness or
separability assumptions), a norm-bounded sequence `(u n)` converges weakly to `x` if
`f (u n) → f x` for every real extreme point `f` of the closed dual unit ball. -/
theorem tendsto_toWeakSpace_of_forall_mem_extremePoints_real {u : ℕ → E}
    (hbdd : Bornology.IsBounded (Set.range u)) {x : E}
    (hext : ∀ f ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1),
      Filter.Tendsto (fun n ↦ f (u n)) Filter.atTop (𝓝 (f x))) :
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) Filter.atTop
      (𝓝 (toWeakSpace ℝ E x)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  by_cases hf0 : ‖f‖ = 0
  · have hf_eq : f = 0 := ContinuousLinearMap.ext fun y ↦ norm_eq_zero.1
      (le_antisymm ((f.le_opNorm y).trans (by rw [hf0, zero_mul])) (norm_nonneg _))
    simp only [hf_eq, zero_apply]
    exact tendsto_const_nhds
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    set f₀ : StrongDual ℝ E := ‖f‖⁻¹ • f
    have hf₀_norm : ‖f₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hf_pos), inv_mul_cancel₀ hf0]
    suffices h0 : Filter.Tendsto (fun n ↦ f₀ (u n - x)) Filter.atTop (𝓝 0) by
      have hsub : Filter.Tendsto (fun n ↦ f (u n) - f x) Filter.atTop (𝓝 0) := by
        have h' := h0.const_mul ‖f‖
        rw [mul_zero] at h'
        refine h'.congr fun n ↦ ?_
        rw [show f₀ = ‖f‖⁻¹ • f from rfl, smul_apply, smul_eq_mul, map_sub, ← mul_assoc,
          mul_inv_cancel₀ hf0, one_mul]
      simpa using (hsub.add_const (f x))
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨δ, hδ, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n in Filter.atTop, δ ≤ |f₀ (u n - x)| := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hdn⟩ := hfreq N
      rw [Real.dist_eq, sub_zero] at hdn
      exact ⟨n, hn, hdn⟩
    have hbranch : (∃ᶠ n in Filter.atTop, δ ≤ f₀ (u n - x)) ∨
        (∃ᶠ n in Filter.atTop, δ ≤ (-f₀) (u n - x)) := by
      by_contra hboth
      push Not at hboth
      have hev2 : ∀ᶠ n in Filter.atTop, -f₀ (u n - x) < δ := by
        simpa only [neg_apply] using hboth.2
      obtain ⟨n, h1, h2⟩ := (hfreq'.and_eventually (hboth.1.and hev2)).exists
      exact h1.not_gt (abs_lt.2 ⟨by linarith, h2.1⟩)
    obtain ⟨g₀, hg₀_norm, hfreq_g₀⟩ :
        ∃ g₀ : StrongDual ℝ E, ‖g₀‖ ≤ 1 ∧ ∃ᶠ n in Filter.atTop, δ ≤ g₀ (u n - x) := by
      rcases hbranch with h1 | h2
      · exact ⟨f₀, hf₀_norm.le, h1⟩
      · exact ⟨-f₀, by rw [norm_neg]; exact hf₀_norm.le, h2⟩
    obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq_g₀
    let K : Set (WeakDual ℝ E) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
    let Z := K
    let B : Set Z := Subtype.val ⁻¹' K.extremePoints ℝ
    let w : ℕ → Z → ℝ := fun n z ↦ z.val (u (φ n) - x)
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
    let C : ℝ := R + ‖x‖
    have hux_bound (n : ℕ) : ‖u (φ n) - x‖ ≤ C :=
      (norm_sub_le (u (φ n)) x).trans (add_le_add (hR _ (mem_range_self _)) le_rfl)
    have hbound : ∃ C' : ℝ, ∀ n z, |w n z| ≤ C' := ⟨C, fun n z ↦ by
      have hz_norm : ‖WeakDual.toStrongDual z.val‖ ≤ 1 := mem_closedBall_zero_iff.1 z.property
      calc
        |w n z| = ‖(WeakDual.toStrongDual z.val) (u (φ n) - x)‖ := rfl
        _ ≤ ‖WeakDual.toStrongDual z.val‖ * ‖u (φ n) - x‖ :=
            (WeakDual.toStrongDual z.val).le_opNorm _
        _ ≤ 1 * C := mul_le_mul hz_norm (hux_bound n) (norm_nonneg _) zero_le_one
        _ = C := one_mul C⟩
    have hattain : ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → Summable t → (∑' n, t n) = 1 →
        ∃ b ∈ B, ∀ z : Z, (∑' n, t n * w n z) ≤ ∑' n, t n * w n b := by
      intro t ht0 htsum _
      obtain ⟨e, he_ext, he_max⟩ := weakDual_closedBall_attains_tsum hux_bound ht0 htsum
      exact ⟨⟨e, he_ext.1⟩, he_ext, fun z ↦ he_max z.val z.property⟩
    let z₀ : Z := ⟨StrongDual.toWeakDual g₀, mem_closedBall_zero_iff.2 hg₀_norm⟩
    obtain ⟨p, hpB, hp_lt⟩ := lt_limsup_of_forall_le_simons hbound hattain hδ (z₀ := z₀) hφ
    have hp_strong : WeakDual.toStrongDual p.val ∈
        Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1) := by
      have himg : WeakDual.toStrongDual '' K.extremePoints ℝ =
          Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1) := by
        rw [image_extremePoints]
        congr 1
        exact WeakDual.toStrongDual.toEquiv.image_preimage _
      rw [← himg]
      exact ⟨p.val, hpB, rfl⟩
    have hp_tend := hext _ hp_strong
    have hp_sub : Filter.Tendsto (fun n ↦ w n p) Filter.atTop (𝓝 0) := by
      have hsub : Filter.Tendsto (fun n ↦ p.val (u n - x)) Filter.atTop (𝓝 0) := by
        simpa only [WeakDual.toStrongDual_apply, map_sub, sub_self] using
          hp_tend.sub_const ((WeakDual.toStrongDual p.val) x)
      exact hsub.comp hφ_mono.tendsto_atTop
    have hp_ereal : Filter.Tendsto (fun n ↦ (w n p : EReal)) Filter.atTop (𝓝 (0 : EReal)) :=
      ((EReal.continuous_coe_iff.2 continuous_id).tendsto 0).comp hp_sub
    rw [hp_ereal.limsup_eq] at hp_lt
    exact (lt_irrefl (0 : EReal)) hp_lt

/-- **Rainwater's theorem (equivalence form over `ℝ`)**: a norm-bounded sequence `(u n)` in a
real seminormed space converges weakly to `x` if and only if `f (u n) → f x` for every real
extreme point `f` of the closed dual unit ball. -/
theorem tendsto_toWeakSpace_iff_forall_mem_extremePoints_real {u : ℕ → E}
    (hbdd : Bornology.IsBounded (Set.range u)) {x : E} :
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ E x)) ↔
      ∀ f ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1),
        Filter.Tendsto (fun n ↦ f (u n)) Filter.atTop (𝓝 (f x)) :=
  ⟨fun h f _ ↦ TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 h f,
   tendsto_toWeakSpace_of_forall_mem_extremePoints_real hbdd⟩

end RainwaterReal

section RainwaterRCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- **Rainwater's theorem (real or complex case)**: over `RCLike 𝕜` (`ℝ` or `ℂ`), in any
seminormed space `E`, a norm-bounded sequence `(u n)` converges weakly to `x` if `f (u n) → f x`
for every real extreme point `f` of `Metric.closedBall (0 : StrongDual 𝕜 E) 1`. -/
theorem tendsto_toWeakSpace_of_forall_mem_extremePoints {u : ℕ → E}
    (hbdd : Bornology.IsBounded (Set.range u)) {x : E}
    (hext : ∀ f ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 E) 1),
      Filter.Tendsto (fun n ↦ f (u n)) Filter.atTop (𝓝 (f x))) :
    Filter.Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) Filter.atTop (𝓝 (toWeakSpace 𝕜 E x)) := by
  have hext_real : ∀ g ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1),
      Filter.Tendsto (fun n ↦ g (u n)) Filter.atTop (𝓝 (g x)) := by
    intro g hg
    let e : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual 𝕜 E := StrongDual.extendRCLikeₗᵢ
    have heg : e g ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 E) 1) := by
      have himg : e '' Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1) =
          Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 E) 1) := by
        rw [image_extremePoints, e.image_closedBall, map_zero]
      rw [← himg]
      exact ⟨g, hg, rfl⟩
    have htend := hext (e g) heg
    have hre := (RCLike.continuous_re.tendsto ((e g) x)).comp htend
    have he_re (y : E) : RCLike.re ((e g) y) = g y :=
      StrongDual.re_extendRCLike_apply g y
    simpa only [Function.comp_def, he_re] using hre
  have hweak_real :
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ E x)) :=
    tendsto_toWeakSpace_of_forall_mem_extremePoints_real hbdd hext_real
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak_real ⊢
  intro f
  let fr : StrongDual ℝ E := (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).symm f
  have hfr_eq : StrongDual.extendRCLike fr = f :=
    (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).apply_symm_apply f
  let smulI : E →L[ℝ] E := ((RCLike.I : 𝕜) • ContinuousLinearMap.id 𝕜 E).restrictScalars ℝ
  let frI : StrongDual ℝ E := fr.comp smulI
  have ht1 := hweak_real fr
  have ht2 := hweak_real frI
  have h1 : Filter.Tendsto (fun n ↦ (fr (u n) : 𝕜)) Filter.atTop (𝓝 (fr x : 𝕜)) :=
    (RCLike.continuous_ofReal.tendsto (fr x)).comp ht1
  have h2 : Filter.Tendsto (fun n ↦ (RCLike.I : 𝕜) * (frI (u n) : 𝕜)) Filter.atTop
      (𝓝 ((RCLike.I : 𝕜) * (frI x : 𝕜))) :=
    tendsto_const_nhds.mul ((RCLike.continuous_ofReal.tendsto (frI x)).comp ht2)
  have hsub := h1.sub h2
  refine hsub.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans ?_
  · rw [← hfr_eq, StrongDual.extendRCLike_apply]
    rfl
  · rw [← hfr_eq, StrongDual.extendRCLike_apply]
    rfl

/-- **Rainwater's theorem (equivalence form over `RCLike 𝕜`)**: a norm-bounded sequence `(u n)` in a
real or complex seminormed space converges weakly to `x` if and only if `f (u n) → f x` for every
real extreme point `f` of `Metric.closedBall (0 : StrongDual 𝕜 E) 1`. -/
theorem tendsto_toWeakSpace_iff_forall_mem_extremePoints {u : ℕ → E}
    (hbdd : Bornology.IsBounded (Set.range u)) {x : E} :
    Filter.Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) Filter.atTop (𝓝 (toWeakSpace 𝕜 E x)) ↔
      ∀ f ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 E) 1),
        Filter.Tendsto (fun n ↦ f (u n)) Filter.atTop (𝓝 (f x)) :=
  ⟨fun h f _ ↦ TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 h f,
   tendsto_toWeakSpace_of_forall_mem_extremePoints hbdd⟩

/-- **Boundedness plus extreme-point convergence**: a sequence `(u n)` in a real or complex
seminormed space converges weakly to `x` if and only if its range is norm-bounded and
`f (u n) → f x` for every real extreme point `f` of
`Metric.closedBall (0 : StrongDual 𝕜 E) 1`. -/
theorem tendsto_toWeakSpace_iff_isBounded_and_forall_mem_extremePoints {u : ℕ → E} {x : E} :
    Filter.Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) Filter.atTop (𝓝 (toWeakSpace 𝕜 E x)) ↔
      Bornology.IsBounded (Set.range u) ∧
        ∀ f ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 E) 1),
          Filter.Tendsto (fun n ↦ f (u n)) Filter.atTop (𝓝 (f x)) :=
  ⟨fun h ↦ ⟨h.isBounded_range_of_toWeakSpace,
      (tendsto_toWeakSpace_iff_forall_mem_extremePoints h.isBounded_range_of_toWeakSpace).1 h⟩,
   fun ⟨hbdd, hext⟩ ↦ tendsto_toWeakSpace_of_forall_mem_extremePoints hbdd hext⟩

end RainwaterRCLike

end NormedSpace

/-! ### Compact-space `C(K, ℝ)` characterization and witnesses -/

namespace ContinuousMap

section Rainwater

/-- **Weak convergence in `C(K, ℝ)`**: on a compact Hausdorff space `K`, a norm-bounded sequence
`(u n)` in `C(K, ℝ)` converges weakly to `f` if and only if `u n t → f t` for every `t : K`. -/
theorem tendsto_toWeakSpace_iff_forall_tendsto {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {u : ℕ → C(K, ℝ)}
    (hbdd : Bornology.IsBounded (Set.range u)) {f : C(K, ℝ)} :
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ C(K, ℝ) (u n)) Filter.atTop
        (𝓝 (toWeakSpace ℝ C(K, ℝ) f)) ↔
      ∀ t : K, Filter.Tendsto (fun n ↦ u n t) Filter.atTop (𝓝 (f t)) := by
  constructor
  · intro h t
    exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 h (ContinuousMap.evalCLM ℝ t)
  · intro hpt
    rcases isEmpty_or_nonempty K with hK | hK
    · have hu_eq (n : ℕ) : u n = f := ContinuousMap.ext fun t ↦ (IsEmpty.false t).elim
      simp only [hu_eq]
      exact tendsto_const_nhds
    · refine NormedSpace.tendsto_toWeakSpace_of_forall_mem_extremePoints_real hbdd fun φ hφ ↦ ?_
      obtain ⟨x, ζ, _, rfl⟩ := ContinuousMap.mem_extremePoints_dual_closedBall_one_iff.1 hφ
      simpa only [_root_.smul_apply, ContinuousMap.evalCLM_apply, smul_eq_mul] using
        (hpt x).const_mul ζ

/-- **Positive witness on `C([0, 1], ℝ)`**: the tent sequence
`t ↦ max 0 (1 - |(n + 1) * t - 1|)` is norm-bounded and converges weakly to `0` in `C([0, 1], ℝ)`
without converging in norm. -/
theorem exists_isBounded_tendsto_toWeakSpace_not_tendsto_Icc :
    ∃ u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ),
      Bornology.IsBounded (Set.range u) ∧
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ C(Set.Icc (0 : ℝ) 1, ℝ) (u n)) Filter.atTop
        (𝓝 (toWeakSpace ℝ C(Set.Icc (0 : ℝ) 1, ℝ) 0)) ∧
      ¬ Filter.Tendsto u Filter.atTop (𝓝 0) := by
  let u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦
    ⟨fun t ↦ max 0 (1 - |((n : ℝ) + 1) * t.val - 1|), by fun_prop⟩
  have hu_le (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : 0 ≤ u n t ∧ u n t ≤ 1 := by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    linarith [abs_nonneg (((n : ℝ) + 1) * t.val - 1)]
  have hu_norm_le (n : ℕ) : ‖u n‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_le n t).1]
    exact (hu_le n t).2
  have hbdd : Bornology.IsBounded (Set.range u) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hu_norm_le n
  have hpt (t : Set.Icc (0 : ℝ) 1) : Filter.Tendsto (fun n ↦ u n t) Filter.atTop (𝓝 0) := by
    rcases eq_or_lt_of_le t.property.1 with ht0 | ht_pos
    · have hzero (n : ℕ) : u n t = 0 := by
        simp [u, ← ht0]
      simp only [hzero]
      exact tendsto_const_nhds
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 / t.val)
      have hev : ∀ᶠ n in Filter.atTop, u n t = 0 := by
        rw [Filter.eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        have hmul : 2 ≤ ((n : ℝ) + 1) * t.val := by
          have h1 : 2 / t.val < (n : ℝ) + 1 := hN.trans_le (by linarith)
          exact ((div_lt_iff₀ ht_pos).1 h1).le
        have habs : 1 ≤ |((n : ℝ) + 1) * t.val - 1| := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        exact max_eq_left (by linarith)
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hweak : Filter.Tendsto (fun n ↦ toWeakSpace ℝ C(Set.Icc (0 : ℝ) 1, ℝ) (u n))
      Filter.atTop (𝓝 (toWeakSpace ℝ C(Set.Icc (0 : ℝ) 1, ℝ) 0)) :=
    (tendsto_toWeakSpace_iff_forall_tendsto hbdd).2 fun t ↦ by simpa using hpt t
  refine ⟨u, hbdd, hweak, fun hnorm ↦ ?_⟩
  have hev : ∀ᶠ n in Filter.atTop, ‖u n‖ < 1 := by
    simpa [dist_zero_right] using hnorm.eventually (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨n, hn⟩ := hev.exists
  let tn : Set.Icc (0 : ℝ) 1 := ⟨((n : ℝ) + 1)⁻¹,
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩⟩
  have htn_val : u n tn = 1 := by
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [u, tn, mul_inv_cancel₀ hne]
  have h1_le : (1 : ℝ) ≤ ‖u n‖ := by
    simpa [htn_val] using (u n).norm_coe_le_norm tn
  linarith

end Rainwater

end ContinuousMap

namespace ZeroAtInftyContinuousMap

section RainwaterSharpness

/-- **Sharpness of norm boundedness in Rainwater's theorem**: on `C₀(ℕ, ℝ)`, the unbounded
sequence `u n = (n + 1) • single n 1` converges to `0` on every real extreme point of the closed
dual unit ball, yet does not converge weakly to `0`. -/
theorem exists_forall_mem_extremePoints_tendsto_not_tendsto_toWeakSpace :
    ∃ u : ℕ → C₀(ℕ, ℝ),
      (∀ φ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C₀(ℕ, ℝ)) 1),
        Filter.Tendsto (fun n ↦ φ (u n)) Filter.atTop (𝓝 (φ 0))) ∧
      ¬ Filter.Tendsto (fun n ↦ toWeakSpace ℝ C₀(ℕ, ℝ) (u n)) Filter.atTop
          (𝓝 (toWeakSpace ℝ C₀(ℕ, ℝ) 0)) := by
  let u : ℕ → C₀(ℕ, ℝ) := fun n ↦ ((n : ℝ) + 1) • single n (1 : ℝ)
  refine ⟨u, fun φ hφ ↦ ?_, fun hweak ↦ ?_⟩
  · obtain ⟨k, ζ, _, rfl⟩ :=
      ZeroAtInftyContinuousMap.mem_extremePoints_dual_closedBall_one_iff.1 hφ
    have hev : ∀ᶠ n in Filter.atTop,
        (ζ • evalCLM ℝ k) (u n) = (ζ • evalCLM ℝ k) 0 := by
      rw [Filter.eventually_atTop]
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      have hne : k ≠ n := by omega
      simp [u, single_apply, hne]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hweak.isBounded_range_of_toWeakSpace
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hnorm : ‖u n‖ = (n : ℝ) + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_single, norm_one, mul_one]
    have hle := hC (u n) (mem_range_self n)
    linarith

end RainwaterSharpness

end ZeroAtInftyContinuousMap
