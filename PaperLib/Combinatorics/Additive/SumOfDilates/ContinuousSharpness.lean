module

public import PaperLib.Analysis.Matrix.RealBlockSchur
public import PaperLib.Combinatorics.Additive.SumOfDilates.ExpansionFactor
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Real

/-!
# Continuous Sharpness of Mahler-Type Dilation Expansion

This module proves the continuous sharpness upper bound for sum of dilates in Euclidean space
and finite-dimensional real Haar spaces: for every real square matrix `M` (or endomorphism `T`)
and `ε > 0`, there is a centrally symmetric compact convex body `K` with `0 ∈ interior K` and
`μ (K + T '' K) ≤ ENNReal.ofReal (T.dilateExpansion + ε) * μ K`.

1. `Matrix.blockDiskBody` & `Matrix.blockDilateFactor`: product bodies `[-1, 1]^k × D₂^ℓ`,
   shown convex, compact, centrally symmetric, with `0 ∈ interior (blockDiskBody bs)`.
2. Exact block-diagonal volume `ENNReal.ofReal (blockDilateFactor bs) * volume (blockDiskBody bs)`
   and off-diagonal error control `1 + √2 * N * δ` under real conformal block-Schur form.
3. Continuous sharpness for matrices (`exists_convex_isCompact_volume_add_mulVec_le`), general
   Haar measures (`exists_convex_isCompact_addHaar_add_image_le`), coordinate spaces, and inner
   product spaces.
4. Sharpness and strict-inequality witnesses: `conformalBlock2 1 1` attains `ε = 0` on the
   unit disk, while `![![1, 1], ![0, 1]]` satisfies `4 * volume K < volume (K + J '' K)` for all
   compact `K` with `0 < volume K`.

## References

* D. Krachun, F. Petrov, *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*,
  arXiv:2311.09399 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped Pointwise ENNReal NNReal Topology

namespace Matrix

/-! ### 1. Block Product Bodies of Intervals and Euclidean Disks -/

/-- Centered symmetric convex product body `[-1, 1]^k × D₂^ℓ ⊆ ℝ^{blockSumDim bs}` associated
to a block-Schur descriptor list `bs : List (ℝ ⊕ ℝ × ℝ)`. -/
def blockDiskBody : ∀ (bs : List (ℝ ⊕ ℝ × ℝ)), Set (Fin (blockSumDim bs) → ℝ)
  | [] => {0}
  | Sum.inl r :: bs' =>
      {x | |x (Fin.cast (blockSumDim_cons_inl r bs').symm 0)| ≤ 1 ∧
        (fun j : Fin (blockSumDim bs') ↦
          x (Fin.cast (blockSumDim_cons_inl r bs').symm j.succ)) ∈ blockDiskBody bs'}
  | Sum.inr p :: bs' =>
      {x | x (Fin.cast (blockSumDim_cons_inr p bs').symm 0) ^ 2 +
          x (Fin.cast (blockSumDim_cons_inr p bs').symm 1) ^ 2 ≤ 1 ∧
        (fun j : Fin (blockSumDim bs') ↦
          x (Fin.cast (blockSumDim_cons_inr p bs').symm j.succ.succ)) ∈ blockDiskBody bs'}

theorem blockDiskBody_nil :
    blockDiskBody [] = ({0} : Set (Fin (blockSumDim []) → ℝ)) := by simp [blockDiskBody]

theorem blockDiskBody_cons_inl (r : ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockDiskBody (Sum.inl r :: bs) =
      {x | |x (Fin.cast (blockSumDim_cons_inl r bs).symm 0)| ≤ 1 ∧
        (fun j : Fin (blockSumDim bs) ↦
          x (Fin.cast (blockSumDim_cons_inl r bs).symm j.succ)) ∈ blockDiskBody bs} := by
  simp [blockDiskBody]

theorem blockDiskBody_cons_inr (p : ℝ × ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockDiskBody (Sum.inr p :: bs) =
      {x | x (Fin.cast (blockSumDim_cons_inr p bs).symm 0) ^ 2 +
          x (Fin.cast (blockSumDim_cons_inr p bs).symm 1) ^ 2 ≤ 1 ∧
        (fun j : Fin (blockSumDim bs) ↦
          x (Fin.cast (blockSumDim_cons_inr p bs).symm j.succ.succ)) ∈ blockDiskBody bs} := by
  simp [blockDiskBody]

@[simp]
theorem mem_blockDiskBody_nil (x : Fin (blockSumDim []) → ℝ) : x ∈ blockDiskBody [] := by
  have : IsEmpty (Fin (blockSumDim [])) :=
    ⟨fun i ↦ Nat.not_lt_zero i.val (blockSumDim_nil ▸ i.isLt)⟩
  rw [blockDiskBody_nil, Set.mem_singleton_iff]; exact Subsingleton.elim x 0

@[simp, grind =]
theorem mem_blockDiskBody_cons_inl (r : ℝ) (bs : List (ℝ ⊕ ℝ × ℝ))
    (x : Fin (blockSumDim (Sum.inl r :: bs)) → ℝ) :
    x ∈ blockDiskBody (Sum.inl r :: bs) ↔
      |x (Fin.cast (blockSumDim_cons_inl r bs).symm 0)| ≤ 1 ∧
        (fun j : Fin (blockSumDim bs) ↦
          x (Fin.cast (blockSumDim_cons_inl r bs).symm j.succ)) ∈ blockDiskBody bs := by
  rw [blockDiskBody_cons_inl]; rfl

@[simp, grind =]
theorem mem_blockDiskBody_cons_inr (p : ℝ × ℝ) (bs : List (ℝ ⊕ ℝ × ℝ))
    (x : Fin (blockSumDim (Sum.inr p :: bs)) → ℝ) :
    x ∈ blockDiskBody (Sum.inr p :: bs) ↔
      x (Fin.cast (blockSumDim_cons_inr p bs).symm 0) ^ 2 +
          x (Fin.cast (blockSumDim_cons_inr p bs).symm 1) ^ 2 ≤ 1 ∧
        (fun j : Fin (blockSumDim bs) ↦
          x (Fin.cast (blockSumDim_cons_inr p bs).symm j.succ.succ)) ∈ blockDiskBody bs := by
  rw [blockDiskBody_cons_inr]; rfl

/-- Block dilation factor `∏ z ∈ blockRoots bs, (1 + ‖z‖)` associated to `bs`. -/
def blockDilateFactor (bs : List (ℝ ⊕ ℝ × ℝ)) : ℝ :=
  ((blockRoots bs).map (fun z ↦ 1 + ‖z‖)).prod

/-- Definitional expansion of `Matrix.blockDilateFactor`. -/
theorem blockDilateFactor_def (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockDilateFactor bs = ((blockRoots bs).map (fun z ↦ 1 + ‖z‖)).prod := by rfl

@[simp, grind =]
theorem blockDilateFactor_nil : blockDilateFactor [] = 1 := by simp [blockDilateFactor_def]

@[simp, grind =]
theorem blockDilateFactor_cons_inl (r : ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockDilateFactor (Sum.inl r :: bs) = (1 + |r|) * blockDilateFactor bs := by
  simp [blockDilateFactor_def, Real.norm_eq_abs]

private lemma norm_ofReal_pm_ofReal_mul_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = Real.sqrt (a ^ 2 + b ^ 2) ∧
      ‖(a : ℂ) - (b : ℂ) * Complex.I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  constructor <;> rw [Complex.norm_def, Complex.normSq_apply] <;> simp [sq]

@[simp, grind =]
theorem blockDilateFactor_cons_inr (a b : ℝ) (bs : List (ℝ ⊕ ℝ × ℝ)) :
    blockDilateFactor (Sum.inr (a, b) :: bs) =
      (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 * blockDilateFactor bs := by
  simp only [blockDilateFactor_def, blockRoots_cons_inr, Multiset.map_cons, Multiset.prod_cons,
    (norm_ofReal_pm_ofReal_mul_I a b).1, (norm_ofReal_pm_ofReal_mul_I a b).2]; ring

/-- Every `Matrix.blockDilateFactor bs` is at least `1`. -/
theorem one_le_blockDilateFactor (bs : List (ℝ ⊕ ℝ × ℝ)) : 1 ≤ blockDilateFactor bs := by
  rw [blockDilateFactor_def]; refine Multiset.one_le_prod fun x hx ↦ ?_
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx; linarith [norm_nonneg z]

/-- For `A` in real conformal block-Schur form with descriptor `bs`, `blockDilateFactor bs` equals
`A.dilateExpansion`. -/
theorem IsRealBlockSchur.blockDilateFactor_eq_dilateExpansion {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {bs : List (ℝ ⊕ ℝ × ℝ)} (hA : A.IsRealBlockSchur bs) :
    blockDilateFactor bs = A.dilateExpansion := by
  rw [blockDilateFactor_def, dilateExpansion_def, hA.charpoly_map_roots]

/-- The origin belongs to `Matrix.blockDiskBody bs` for every `bs`. -/
theorem zero_mem_blockDiskBody :
    ∀ (bs : List (ℝ ⊕ ℝ × ℝ)), (0 : Fin (blockSumDim bs) → ℝ) ∈ blockDiskBody bs
  | [] => mem_blockDiskBody_nil _
  | Sum.inl r :: bs' =>
      (mem_blockDiskBody_cons_inl r bs' 0).mpr ⟨by simp, zero_mem_blockDiskBody bs'⟩
  | Sum.inr p :: bs' =>
      (mem_blockDiskBody_cons_inr p bs' 0).mpr ⟨by norm_num, zero_mem_blockDiskBody bs'⟩

/-- `Matrix.blockDiskBody bs` is centrally symmetric. -/
@[simp]
theorem neg_mem_blockDiskBody_iff :
    ∀ {bs : List (ℝ ⊕ ℝ × ℝ)} {x : Fin (blockSumDim bs) → ℝ},
      -x ∈ blockDiskBody bs ↔ x ∈ blockDiskBody bs
  | [], _ => by simp
  | Sum.inl r :: bs', _ => by
      simp only [mem_blockDiskBody_cons_inl, Pi.neg_apply, abs_neg]
      exact and_congr_right fun _ ↦ neg_mem_blockDiskBody_iff (bs := bs')
  | Sum.inr p :: bs', _ => by
      simp only [mem_blockDiskBody_cons_inr, Pi.neg_apply, neg_sq]
      exact and_congr_right fun _ ↦ neg_mem_blockDiskBody_iff (bs := bs')

/-- Every coordinate of a point in `Matrix.blockDiskBody bs` has absolute value at most `1`. -/
theorem abs_apply_le_one_of_mem_blockDiskBody :
    ∀ {bs : List (ℝ ⊕ ℝ × ℝ)} {x : Fin (blockSumDim bs) → ℝ},
      x ∈ blockDiskBody bs → ∀ i : Fin (blockSumDim bs), |x i| ≤ 1
  | [], _, _, i => False.elim (Nat.not_lt_zero i.val (blockSumDim_nil ▸ i.isLt))
  | Sum.inl r :: bs', x, hx, i => by
      rw [mem_blockDiskBody_cons_inl] at hx
      let c := Fin.cast (blockSumDim_cons_inl r bs').symm
      rw [show i = c (Fin.cast (blockSumDim_cons_inl r bs') i) from Fin.ext rfl]
      exact Fin.cases (motive := fun k ↦ |x (c k)| ≤ 1) hx.1
        (fun j ↦ abs_apply_le_one_of_mem_blockDiskBody hx.2 j) _
  | Sum.inr p :: bs', x, hx, i => by
      rw [mem_blockDiskBody_cons_inr] at hx
      let c := Fin.cast (blockSumDim_cons_inr p bs').symm
      rw [show i = c (Fin.cast (blockSumDim_cons_inr p bs') i) from Fin.ext rfl]
      have h01 : x (c 0) ^ 2 + x (c (Fin.succ 0)) ^ 2 ≤ 1 := hx.1
      exact Fin.cases (motive := fun k ↦ |x (c k)| ≤ 1)
        (abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [h01, sq_nonneg (x (c (Fin.succ 0)))])
          zero_le_one))
        (Fin.cases (motive := fun k ↦ |x (c k.succ)| ≤ 1)
          (abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [h01, sq_nonneg (x (c 0))]) zero_le_one))
          (fun j ↦ abs_apply_le_one_of_mem_blockDiskBody hx.2 j)) _

private lemma preimage_unitDisk2_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] (Fin 2 → ℝ)) : Convex ℝ {x : V | L x 0 ^ 2 + L x 1 ^ 2 ≤ 1} := by
  let P2 : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ⟨⟨fun x ↦ WithLp.toLp 2 (L x), fun x y ↦ by dsimp; rw [map_add, WithLp.toLp_add]⟩,
      fun c x ↦ by dsimp; rw [map_smul, WithLp.toLp_smul]⟩
  rw [show {x : V | L x 0 ^ 2 + L x 1 ^ 2 ≤ 1} =
      P2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 by
    ext x; simp only [Set.mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right,
      EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sqrt_le_one]; rfl]
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).linear_preimage P2

/-- `Matrix.blockDiskBody bs` is convex for every `bs`. -/
theorem convex_blockDiskBody :
    ∀ (bs : List (ℝ ⊕ ℝ × ℝ)), Convex ℝ (blockDiskBody bs)
  | [] => by rw [blockDiskBody_nil]; exact convex_singleton 0
  | Sum.inl r :: bs' => by
      let c := Fin.cast (blockSumDim_cons_inl r bs').symm
      let L : (Fin (blockSumDim (Sum.inl r :: bs')) → ℝ) →ₗ[ℝ] (Fin (blockSumDim bs') → ℝ) :=
        ⟨⟨fun x j ↦ x (c j.succ), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      rw [blockDiskBody_cons_inl, show {x : Fin (blockSumDim (Sum.inl r :: bs')) → ℝ |
          |x (c 0)| ≤ 1 ∧ (fun j ↦ x (c j.succ)) ∈ blockDiskBody bs'} =
          ((LinearMap.proj (R := ℝ) (c 0)) ⁻¹' Icc (-1) 1) ∩ (L ⁻¹' blockDiskBody bs') by
        ext x; dsimp only [c, L]; simp [abs_le]]
      exact ((convex_Icc (-1 : ℝ) 1).linear_preimage _).inter
        ((convex_blockDiskBody bs').linear_preimage L)
  | Sum.inr p :: bs' => by
      let c := Fin.cast (blockSumDim_cons_inr p bs').symm
      let P : (Fin (blockSumDim (Sum.inr p :: bs')) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        ⟨⟨fun x ↦ ![x (c 0), x (c 1)], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
          fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩
      let L : (Fin (blockSumDim (Sum.inr p :: bs')) → ℝ) →ₗ[ℝ] (Fin (blockSumDim bs') → ℝ) :=
        ⟨⟨fun x j ↦ x (c j.succ.succ), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      rw [blockDiskBody_cons_inr]
      exact (preimage_unitDisk2_convex P).inter ((convex_blockDiskBody bs').linear_preimage L)

private lemma isClosed_blockDiskBody :
    ∀ (bs : List (ℝ ⊕ ℝ × ℝ)), IsClosed (blockDiskBody bs)
  | [] => by rw [blockDiskBody_nil]; exact isClosed_singleton
  | Sum.inl r :: bs' => by
      let c := Fin.cast (blockSumDim_cons_inl r bs').symm; rw [blockDiskBody_cons_inl]
      exact (isClosed_le (continuous_abs.comp (continuous_apply (c 0))) continuous_const).inter
        ((isClosed_blockDiskBody bs').preimage (continuous_pi fun j ↦ continuous_apply (c j.succ)))
  | Sum.inr p :: bs' => by
      let c := Fin.cast (blockSumDim_cons_inr p bs').symm; rw [blockDiskBody_cons_inr]
      exact (isClosed_le (((continuous_apply (c 0)).pow 2).add
        ((continuous_apply (c 1)).pow 2)) continuous_const).inter ((isClosed_blockDiskBody
          bs').preimage (continuous_pi fun j ↦ continuous_apply (c j.succ.succ)))

/-- `Matrix.blockDiskBody bs` is compact for every `bs`. -/
theorem isCompact_blockDiskBody (bs : List (ℝ ⊕ ℝ × ℝ)) : IsCompact (blockDiskBody bs) :=
  (isCompact_univ_pi fun _ : Fin (blockSumDim bs) ↦
      isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_blockDiskBody bs)
    fun _ hx i _ ↦ abs_le.mp (abs_apply_le_one_of_mem_blockDiskBody hx i)

private lemma mem_blockDiskBody_of_abs_le_half :
    ∀ (bs : List (ℝ ⊕ ℝ × ℝ)) {x : Fin (blockSumDim bs) → ℝ},
      (∀ i, |x i| ≤ 1 / 2) → x ∈ blockDiskBody bs
  | [], _, _ => mem_blockDiskBody_nil _
  | Sum.inl r :: bs', x, hx => (mem_blockDiskBody_cons_inl r bs' x).mpr
      ⟨(hx _).trans (by norm_num), mem_blockDiskBody_of_abs_le_half bs' fun _ ↦ hx _⟩
  | Sum.inr p :: bs', x, hx => by
      rw [mem_blockDiskBody_cons_inr]
      have h0 := abs_le.mp (hx (Fin.cast (blockSumDim_cons_inr p bs').symm 0))
      have h1 := abs_le.mp (hx (Fin.cast (blockSumDim_cons_inr p bs').symm 1))
      exact ⟨by nlinarith, mem_blockDiskBody_of_abs_le_half bs' fun _ ↦ hx _⟩

/-- The origin belongs to the interior of `Matrix.blockDiskBody bs` for every `bs`. -/
theorem zero_mem_interior_blockDiskBody (bs : List (ℝ ⊕ ℝ × ℝ)) :
    (0 : Fin (blockSumDim bs) → ℝ) ∈ interior (blockDiskBody bs) := by
  refine mem_interior.mpr ⟨Metric.ball 0 (1 / 2), fun x hx ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact mem_blockDiskBody_of_abs_le_half bs fun i ↦
    ((Real.norm_eq_abs (x i)) ▸ (norm_le_pi_norm x i)).trans hx.le

/-- `Matrix.blockDiskBody bs` has strictly positive Lebesgue measure. -/
theorem volume_blockDiskBody_pos (bs : List (ℝ ⊕ ℝ × ℝ)) : 0 < volume (blockDiskBody bs) :=
  lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨0, zero_mem_interior_blockDiskBody bs⟩)
    (measure_mono interior_subset)

/-- `Matrix.blockDiskBody bs` has finite Lebesgue measure. -/
theorem volume_blockDiskBody_lt_top (bs : List (ℝ ⊕ ℝ × ℝ)) : volume (blockDiskBody bs) < ⊤ :=
  (isCompact_blockDiskBody bs).measure_lt_top

/-- `Matrix.blockDiskBody bs` has strictly positive real Lebesgue measure. -/
theorem volume_real_blockDiskBody_pos (bs : List (ℝ ⊕ ℝ × ℝ)) :
    0 < volume.real (blockDiskBody bs) :=
  ENNReal.toReal_pos (volume_blockDiskBody_pos bs).ne' (volume_blockDiskBody_lt_top bs).ne

/-! ### 2. Conformal Block Action, Diagonal Volume, and Off-Diagonal Error Bound -/

private def unitDisk2 : Set (Fin 2 → ℝ) := {v | v 0 ^ 2 + v 1 ^ 2 ≤ 1}

private lemma convex_unitDisk2 : Convex ℝ unitDisk2 :=
  preimage_unitDisk2_convex (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))

private lemma isCompact_unitDisk2 : IsCompact unitDisk2 := by
  refine (isCompact_univ_pi fun _ : Fin 2 ↦
      isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const)
    fun x hx i _ ↦ ?_
  have hx' : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx
  fin_cases i <;> exact abs_le_of_sq_le_sq' (by dsimp at *; nlinarith) zero_le_one

/-- Image of the Euclidean unit disk `D₂` under `conformalBlock2 a b` equals
`√(a^2 + b^2) • D₂`. -/
theorem conformalBlock2_mulVecLin_image_unitDisk (a b : ℝ) :
    (conformalBlock2 a b).mulVecLin '' {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1} =
      Real.sqrt (a ^ 2 + b ^ 2) • {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1} := by
  set D₂ : Set (Fin 2 → ℝ) := {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1}
  set ρ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hnorm_mulVec (x y : ℝ) (v : Fin 2 → ℝ) :
      ((conformalBlock2 x y *ᵥ v) 0) ^ 2 + ((conformalBlock2 x y *ᵥ v) 1) ^ 2 =
        (x ^ 2 + y ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, conformalBlock2_zero_zero,
      conformalBlock2_zero_one, conformalBlock2_one_zero, conformalBlock2_one_one]; ring
  have hinv_mat : conformalBlock2 a b * conformalBlock2 a (-b) = (a ^ 2 + b ^ 2) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hρ_sq : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    have hzero (v : Fin 2 → ℝ) : (conformalBlock2 a b).mulVecLin v = 0 := by
      ext i; fin_cases i <;> simp [ha, hb, mulVec, dotProduct]
    have hρ0 : ρ = 0 := by simp [ρ, h0]
    ext w; exact ⟨fun ⟨v, _, h⟩ ↦ h ▸ hzero v ▸ ⟨0, by norm_num [D₂], by simp [hρ0]⟩,
      fun ⟨_, _, h⟩ ↦ h ▸ ⟨0, by norm_num [D₂], by simp [hzero, hρ0]⟩⟩
  · have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨ρ⁻¹ • (conformalBlock2 a b).mulVecLin v, ?_, by simp [smul_smul, hρ_pos.ne']⟩
      simp only [D₂, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mulVecLin_apply]
      rw [show (ρ⁻¹ * (conformalBlock2 a b *ᵥ v) 0) ^ 2 + (ρ⁻¹ * (conformalBlock2 a b *ᵥ v) 1) ^ 2
        = (ρ ^ 2)⁻¹ * (((conformalBlock2 a b *ᵥ v) 0) ^ 2 +
          ((conformalBlock2 a b *ᵥ v) 1) ^ 2) by ring, hnorm_mulVec, hρ_sq, inv_mul_cancel_left₀ h0]
      exact hv
    · rintro ⟨u, hu, rfl⟩; let c := ρ / (a ^ 2 + b ^ 2)
      refine ⟨c • (conformalBlock2 a (-b) *ᵥ u), ?_, ?_⟩
      · simp only [D₂, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
        rw [show (c * (conformalBlock2 a (-b) *ᵥ u) 0) ^ 2 +
            (c * (conformalBlock2 a (-b) *ᵥ u) 1) ^ 2 = c ^ 2 *
              (((conformalBlock2 a (-b) *ᵥ u) 0) ^ 2 + ((conformalBlock2 a (-b) *ᵥ u) 1) ^ 2)
            by ring, hnorm_mulVec, neg_sq]
        dsimp only [c]; rw [div_pow, hρ_sq]; field_simp [h0]; exact hu
      · rw [show (conformalBlock2 a b).mulVecLin (c • (conformalBlock2 a (-b) *ᵥ u)) =
            c • ((conformalBlock2 a b * conformalBlock2 a (-b)) *ᵥ u) by
              simp [Matrix.mulVec_mulVec],
          hinv_mat, smul_mulVec, one_mulVec, smul_smul]
        congr 1; dsimp only [c]; field_simp [h0]

private lemma interval_add_mul_image (r : ℝ) :
    Icc (-1 : ℝ) 1 + (fun t : ℝ ↦ r * t) '' Icc (-1 : ℝ) 1 = (1 + |r|) • Icc (-1 : ℝ) 1 := by
  have h1 : (fun t : ℝ ↦ r * t) '' Icc (-1 : ℝ) 1 = |r| • Icc (-1 : ℝ) 1 := by
    ext z; simp only [mem_image, mem_Icc, smul_eq_mul, Set.mem_smul_set]; constructor <;>
    · rintro ⟨t, ht, rfl⟩; rcases le_total 0 r with hr | hr
      · exact ⟨t, ht, by simp [abs_of_nonneg hr]⟩
      · exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [abs_of_nonpos hr]; ring⟩
  rw [h1]; nth_rw 1 [← one_smul ℝ (Icc (-1 : ℝ) 1)]
  rw [← (convex_Icc (-1 : ℝ) 1).add_smul zero_le_one (abs_nonneg r)]

private def splitConsEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0

private lemma splitConsEquiv_apply {n : ℕ} (x : Fin (n + 1) → ℝ) :
    splitConsEquiv n x = (x 0, fun j : Fin n ↦ x j.succ) := by
  ext <;> [rfl; (simp [splitConsEquiv]; rfl)]

private def splitTwoEquiv (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

private def splitBlock2Equiv (n : ℕ) : (Fin (n + 2) → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 2) ↦ ℝ) (splitTwoEquiv n)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin n ↦ ℝ))

private lemma splitBlock2Equiv_apply {n : ℕ} (x : Fin (n + 2) → ℝ) :
    splitBlock2Equiv n x = (![x 0, x 1], fun j : Fin n ↦ x j.succ.succ) := by
  have h2 (j : Fin n) : splitTwoEquiv n (Sum.inr j) = j.succ.succ := by
    ext; simp [splitTwoEquiv, finSumFinEquiv_apply_right]
  ext i <;> [fin_cases i <;> rfl;
    (change x (splitTwoEquiv n (Sum.inr i)) = x i.succ.succ; rw [h2])]

private lemma blockDiagonalPart_cons_inl {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {r : ℝ} {bs : List (ℝ ⊕ ℝ × ℝ)} (hA : A.IsRealBlockSchur (Sum.inl r :: bs))
    (y : Fin (n + 1) → ℝ) :
    (A.blockDiagonalPart (fun i : Fin (n + 1) ↦ blockIndex (Sum.inl r :: bs) i.val)) *ᵥ y =
      Fin.cons (r * y 0) (((A.submatrix Fin.succ Fin.succ).blockDiagonalPart
        (fun j : Fin n ↦ blockIndex bs j.val)) *ᵥ (fun j : Fin n ↦ y j.succ)) := by
  rw [isRealBlockSchur_cons_inl] at hA; ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, blockDiagonalPart_apply, hA.1, Fin.val_succ]
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, blockDiagonalPart_apply, blockIndex_cons_inl_succ]

private lemma blockDiagonalPart_cons_inr {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    {a b : ℝ} {bs : List (ℝ ⊕ ℝ × ℝ)} (hA : A.IsRealBlockSchur (Sum.inr (a, b) :: bs))
    (y : Fin (n + 2) → ℝ) :
    (A.blockDiagonalPart (fun i : Fin (n + 2) ↦ blockIndex (Sum.inr (a, b) :: bs) i.val)) *ᵥ y =
      let Bv := conformalBlock2 a b *ᵥ ![y 0, y 1]
      Fin.cons (Bv 0) (Fin.cons (Bv 1)
        (((A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).blockDiagonalPart
          (fun j : Fin n ↦ blockIndex bs j.val)) *ᵥ (fun j : Fin n ↦ y j.succ.succ))) := by
  rw [isRealBlockSchur_cons_inr] at hA
  ext i; refine Fin.cases ?_ (Fin.cases ?_ (fun k ↦ ?_)) i
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, blockDiagonalPart_apply, hA.2.1, hA.2.2.1,
      Fin.val_succ]
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, blockDiagonalPart_apply, hA.2.2.2.1, hA.2.2.2.2.1,
      Fin.val_succ]
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, blockDiagonalPart_apply,
      blockIndex_cons_inr_succ_succ]

private lemma blockDiagonalPart_cast_mulVec {m n : ℕ} (h : m = n) (bs : List (ℝ ⊕ ℝ × ℝ))
    (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (finCongr h)
    e ((A.blockDiagonalPart (fun i : Fin m ↦ blockIndex bs i.val)) *ᵥ x) =
      ((A.submatrix (Fin.cast h.symm) (Fin.cast h.symm)).blockDiagonalPart
        (fun i : Fin n ↦ blockIndex bs i.val)) *ᵥ (e x) := by
  intro e; ext i
  change ((A.blockDiagonalPart (fun i : Fin m ↦ blockIndex bs i.val)) *ᵥ x) (Fin.cast h.symm i) = _
  simp only [mulVec, dotProduct, blockDiagonalPart_apply]
  refine Fintype.sum_equiv (finCongr h) _ _ fun j ↦ ?_
  have hx : e x (finCongr h j) = x j := by
    change x (Fin.cast h.symm (Fin.cast h j)) = x j; simp
  rw [hx]; simp only [finCongr, Equiv.coe_fn_mk, submatrix_apply]; congr 3

private lemma measurableSet_compact_add_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsCompact K) (L : E →ₗ[ℝ] E) : MeasurableSet (K + L '' K) :=
  (hK.add (hK.image (LinearMap.continuous_of_finiteDimensional L))).measurableSet

private lemma volume_prod_sum_step {α β γ : Type*} [Add α] [Add β] [Add γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [SFinite ρ]
    (e : α ≃ᵐ β × γ) (he_mp : MeasurePreserving e μ (ν.prod ρ))
    (he_add : ∀ x y, e (x + y) = ((e x).1 + (e y).1, (e x).2 + (e y).2))
    {S : Set α} {B sB : Set β} {C : Set γ} {L₁ : β → β} {L₂ : γ → γ} {L : α → α}
    (hB : MeasurableSet B) (hsB : MeasurableSet sB) (hC : MeasurableSet C)
    (hCL₂ : MeasurableSet (C + L₂ '' C)) (hS : ∀ z, z ∈ S ↔ (e z).1 ∈ B ∧ (e z).2 ∈ C)
    (hL : ∀ x, e (L x) = (L₁ (e x).1, L₂ (e x).2)) (hB_sum : B + L₁ '' B = sB) :
    μ S = ν B * ρ C ∧ μ (S + L '' S) = ν sB * ρ (C + L₂ '' C) := by
  have hstep {T₁ : Set β} {T₂ : Set γ} (h1 : MeasurableSet T₁) (h2 : MeasurableSet T₂) {U : Set α}
      (himg : e '' U = T₁ ×ˢ T₂) : μ U = ν T₁ * ρ T₂ := by
    rw [← e.preimage_image U, himg, he_mp.measure_preimage (h1.prod h2).nullMeasurableSet,
      Measure.prod_prod]
  refine ⟨hstep hB hC ?_, hstep hsB hCL₂ ?_⟩
  · ext ⟨b, c⟩; exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ (hS z).mp hz, fun ⟨hb, hc⟩ ↦
      ⟨e.symm (b, c), (hS _).mpr (by simpa [e.apply_symm_apply] using ⟨hb, hc⟩),
        e.apply_symm_apply _⟩⟩
  · rw [← hB_sum]; ext ⟨b, c⟩; constructor
    · rintro ⟨z, ⟨x₁, hx₁, _, ⟨x₂, hx₂, rfl⟩, rfl⟩, hz⟩; rw [← hz, he_add, hL]
      exact ⟨⟨_, ((hS x₁).mp hx₁).1, _, ⟨_, ((hS x₂).mp hx₂).1, rfl⟩, rfl⟩,
        ⟨_, ((hS x₁).mp hx₁).2, _, ⟨_, ((hS x₂).mp hx₂).2, rfl⟩, rfl⟩⟩
    · rintro ⟨⟨b₁, hb₁, _, ⟨b₂, hb₂, rfl⟩, rfl⟩, ⟨c₁, hc₁, _, ⟨c₂, hc₂, rfl⟩, rfl⟩⟩
      refine ⟨e.symm (b₁, c₁) + L (e.symm (b₂, c₂)), add_mem_add
        ((hS _).mpr (by simpa using ⟨hb₁, hc₁⟩)) ⟨_, (hS _).mpr (by simpa using ⟨hb₂, hc₂⟩), rfl⟩,
        by rw [he_add, hL, e.apply_symm_apply, e.apply_symm_apply]⟩

/-- Exact volume of `blockDiskBody bs + D_A '' blockDiskBody bs` for `A` in real conformal
block-Schur form with block-diagonal part `D_A`. -/
theorem volume_blockDiskBody_add_blockDiagonalPart_image :
    ∀ (bs : List (ℝ ⊕ ℝ × ℝ)) {A : Matrix (Fin (blockSumDim bs)) (Fin (blockSumDim bs)) ℝ},
      A.IsRealBlockSchur bs →
      volume (blockDiskBody bs +
        (A.blockDiagonalPart (fun i : Fin (blockSumDim bs) ↦ blockIndex bs i.val)).mulVecLin ''
          blockDiskBody bs) =
        ENNReal.ofReal (blockDilateFactor bs) * volume (blockDiskBody bs)
  | [], A, _ => by
      have : IsEmpty (Fin (blockSumDim [])) :=
        ⟨fun i ↦ Nat.not_lt_zero i.val (blockSumDim_nil ▸ i.isLt)⟩
      rw [show blockDiskBody [] + (A.blockDiagonalPart (fun i : Fin (blockSumDim []) ↦
          blockIndex [] i.val)).mulVecLin '' blockDiskBody [] = blockDiskBody [] by
        ext x; rw [Subsingleton.elim x 0]; exact ⟨fun _ ↦ mem_blockDiskBody_nil 0, fun _ ↦
          ⟨0, mem_blockDiskBody_nil 0, _, ⟨0, mem_blockDiskBody_nil 0, rfl⟩, by simp⟩⟩,
        blockDilateFactor_nil, ENNReal.ofReal_one, one_mul]
  | Sum.inl r :: bs', A, hA => by
      let N := blockSumDim bs'; have hdim := blockSumDim_cons_inl r bs'
      let eCast := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) ↦ ℝ) (finCongr hdim)
      let e := eCast.trans (splitConsEquiv N)
      have he_mp : MeasurePreserving e volume (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).comp
          (MeasureTheory.volume_measurePreserving_piCongrLeft _ (finCongr hdim))
      let A1 := A.submatrix (Fin.cast hdim.symm) (Fin.cast hdim.symm)
      have hA1 : A1.IsRealBlockSchur (Sum.inl r :: bs') :=
        (isRealBlockSchur_cast (Sum.inl r :: bs') hdim.symm A).mpr hA
      have hA' := ((isRealBlockSchur_cons_inl A1 r bs').mp hA1).2.2
      let D' := (A1.submatrix Fin.succ Fin.succ).blockDiagonalPart
        (fun j : Fin N ↦ blockIndex bs' j.val)
      obtain ⟨hvol_body, hvol_sum⟩ := volume_prod_sum_step (L₂ := D'.mulVecLin) e he_mp
        (fun x y ↦ by simp only [e, MeasurableEquiv.trans_apply, splitConsEquiv_apply]; ext <;> rfl)
        measurableSet_Icc (isCompact_Icc.smul (1 + |r|)).measurableSet
        (isCompact_blockDiskBody bs').measurableSet
        (measurableSet_compact_add_linear (isCompact_blockDiskBody bs') D'.mulVecLin)
        (fun z ↦ by
          rw [mem_blockDiskBody_cons_inl, abs_le]
          simp only [e, MeasurableEquiv.trans_apply, splitConsEquiv_apply, mem_Icc]; rfl)
        (fun x ↦ by
          simp only [e, MeasurableEquiv.trans_apply, splitConsEquiv_apply]
          rw [blockDiagonalPart_cast_mulVec hdim _ A x, blockDiagonalPart_cons_inl hA1 (eCast x)]
          ext <;> rfl)
        (interval_add_mul_image r)
      change volume (blockDiskBody (Sum.inl r :: bs') + (A.blockDiagonalPart
        (fun i ↦ blockIndex (Sum.inl r :: bs') i.val)).mulVec '' _) = _
      rw [hvol_sum, hvol_body, Measure.addHaar_smul_of_nonneg volume (by positivity),
        Module.finrank_self, pow_one, volume_blockDiskBody_add_blockDiagonalPart_image bs' hA',
        blockDilateFactor_cons_inl, ENNReal.ofReal_mul (by positivity)]; ring
  | Sum.inr (a, b) :: bs', A, hA => by
      let N := blockSumDim bs'; have hdim := blockSumDim_cons_inr (a, b) bs'
      let eCast := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 2) ↦ ℝ) (finCongr hdim)
      let e := eCast.trans (splitBlock2Equiv N)
      have he_mp : MeasurePreserving e volume (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact ((MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
          (fun _ : Fin 2 ⊕ Fin N ↦ ℝ)).comp (MeasureTheory.volume_measurePreserving_piCongrLeft
            (fun _ : Fin (N + 2) ↦ ℝ) (splitTwoEquiv N)).symm).comp
          (MeasureTheory.volume_measurePreserving_piCongrLeft _ (finCongr hdim))
      let A2 := A.submatrix (Fin.cast hdim.symm) (Fin.cast hdim.symm)
      have hA2 : A2.IsRealBlockSchur (Sum.inr (a, b) :: bs') :=
        (isRealBlockSchur_cast (Sum.inr (a, b) :: bs') hdim.symm A).mpr hA
      have hA' := ((isRealBlockSchur_cons_inr A2 a b bs').mp hA2).2.2.2.2.2.2
      let D' := (A2.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).blockDiagonalPart
        (fun j : Fin N ↦ blockIndex bs' j.val)
      let B := conformalBlock2 a b; let ρ := Real.sqrt (a ^ 2 + b ^ 2)
      have hD2_sum : unitDisk2 + B.mulVecLin '' unitDisk2 = (1 + ρ) • unitDisk2 := by
        have hadd := convex_unitDisk2.add_smul zero_le_one (Real.sqrt_nonneg (a ^ 2 + b ^ 2))
        rw [one_smul] at hadd
        rw [show unitDisk2 + B.mulVecLin '' unitDisk2 = unitDisk2 + ρ • unitDisk2 by
          rw [unitDisk2, conformalBlock2_mulVecLin_image_unitDisk], ← hadd]
      obtain ⟨hvol_body, hvol_sum⟩ := volume_prod_sum_step (L₂ := D'.mulVecLin) e he_mp
        (fun x y ↦ by
          simp only [e, MeasurableEquiv.trans_apply, splitBlock2Equiv_apply]
          ext i <;> [fin_cases i <;> rfl; rfl])
        isCompact_unitDisk2.measurableSet (isCompact_unitDisk2.smul (1 + ρ)).measurableSet
        (isCompact_blockDiskBody bs').measurableSet
        (measurableSet_compact_add_linear (isCompact_blockDiskBody bs') D'.mulVecLin)
        (fun z ↦ by
          rw [mem_blockDiskBody_cons_inr]; simp only [e, MeasurableEquiv.trans_apply,
            splitBlock2Equiv_apply, unitDisk2, Set.mem_ofPred_eq]; rfl)
        (fun x ↦ by
          simp only [e, MeasurableEquiv.trans_apply, splitBlock2Equiv_apply, mulVecLin_apply]
          rw [blockDiagonalPart_cast_mulVec hdim _ A x, blockDiagonalPart_cons_inr hA2 (eCast x)]
          ext i <;> [fin_cases i <;> simp [B]; rfl])
        hD2_sum
      change volume (blockDiskBody (Sum.inr (a, b) :: bs') + (A.blockDiagonalPart
        (fun i ↦ blockIndex (Sum.inr (a, b) :: bs') i.val)).mulVec '' _) = _
      rw [hvol_sum, hvol_body, Measure.addHaar_smul_of_nonneg volume (by positivity),
        Module.finrank_pi, Fintype.card_fin,
        volume_blockDiskBody_add_blockDiagonalPart_image bs' hA', blockDilateFactor_cons_inr,
        ENNReal.ofReal_mul (by positivity)]; ring

private lemma inv_smul_add_mem_blockDiskBody :
    ∀ (bs : List (ℝ ⊕ ℝ × ℝ)) {x w : Fin (blockSumDim bs) → ℝ} {r : ℝ},
      0 ≤ r → x ∈ blockDiskBody bs → (∀ i, |w i| ≤ r) →
      (1 + Real.sqrt 2 * r)⁻¹ • (x + w) ∈ blockDiskBody bs
  | [], _, _, _, _, _, _ => mem_blockDiskBody_nil _
  | Sum.inl r₀ :: bs', x, w, r, hr, hx, hw => by
      rw [mem_blockDiskBody_cons_inl] at hx ⊢
      let s : ℝ := 1 + Real.sqrt 2 * r; have hs_pos : 0 < s := by positivity
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
      let i0 := Fin.cast (blockSumDim_cons_inl r₀ bs').symm 0
      refine ⟨?_, inv_smul_add_mem_blockDiskBody bs' hr hx.2 (fun _ ↦ hw _)⟩
      change |s⁻¹ * (x i0 + w i0)| ≤ 1; rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      have h0 : |x i0 + w i0| ≤ 1 + r := (abs_add_le _ _).trans (add_le_add hx.1 (hw i0))
      exact (mul_le_mul_of_nonneg_left (by dsimp [s]; nlinarith) (by positivity)).trans_eq
        (inv_mul_cancel₀ hs_pos.ne')
  | Sum.inr p :: bs', x, w, r, hr, hx, hw => by
      rw [mem_blockDiskBody_cons_inr] at hx ⊢
      let s : ℝ := 1 + Real.sqrt 2 * r; have hs_pos : 0 < s := by positivity
      let i0 := Fin.cast (blockSumDim_cons_inr p bs').symm 0
      let i1 := Fin.cast (blockSumDim_cons_inr p bs').symm 1
      refine ⟨?_, inv_smul_add_mem_blockDiskBody bs' hr hx.2 (fun _ ↦ hw _)⟩
      have hsq_w : w i0 ^ 2 + w i1 ^ 2 ≤ (Real.sqrt 2 * r) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [abs_le.mp (hw i0), abs_le.mp (hw i1)]
      have hcs : (x i0 * w i0 + x i1 * w i1) ^ 2 ≤ (Real.sqrt 2 * r) ^ 2 := by
        nlinarith [sq_nonneg (x i0 * w i1 - x i1 * w i0), hx.1, hsq_w]
      have htot : (x i0 + w i0) ^ 2 + (x i1 + w i1) ^ 2 ≤ s ^ 2 := by
        have := (abs_le_of_sq_le_sq' hcs (by positivity)).2; dsimp [s]; nlinarith [hx.1, hsq_w]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      nlinarith [sq_nonneg s⁻¹, show s⁻¹ ^ 2 * s ^ 2 = 1 by field_simp [hs_pos.ne']]

/-- **Off-diagonal error volume bound on `blockDiskBody bs`**: if `A` is in real conformal
block-Schur form with strictly block-upper entries bounded by `δ ≥ 0`, then
`volume (blockDiskBody bs + A.mulVecLin '' blockDiskBody bs)` is bounded by
`ENNReal.ofReal ((1 + √2 * N * δ)^N * blockDilateFactor bs) * volume (blockDiskBody bs)`. -/
theorem volume_blockDiskBody_add_mulVec_le_of_isRealBlockSchur {bs : List (ℝ ⊕ ℝ × ℝ)}
    {A : Matrix (Fin (blockSumDim bs)) (Fin (blockSumDim bs)) ℝ} (hA : A.IsRealBlockSchur bs)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hoff : ∀ i j : Fin (blockSumDim bs),
      blockIndex bs i.val < blockIndex bs j.val → |A i j| ≤ δ) :
    volume (blockDiskBody bs + A.mulVecLin '' blockDiskBody bs) ≤
      ENNReal.ofReal ((1 + Real.sqrt 2 * (blockSumDim bs : ℝ) * δ) ^ blockSumDim bs *
        blockDilateFactor bs) * volume (blockDiskBody bs) := by
  let N := blockSumDim bs; let b : Fin N → ℕ := fun i ↦ blockIndex bs i.val
  let D_A := A.blockDiagonalPart b; let U_A := blockUpperPart b A
  have hsplit : D_A + U_A = A := by
    have h := blockLowerPart_add_blockDiagonalPart_add_blockUpperPart b A
    rwa [hA.blockLowerPart_eq_zero, zero_add] at h
  let r : ℝ := (N : ℝ) * δ; let s : ℝ := 1 + Real.sqrt 2 * r
  have hr_nonneg : 0 ≤ r := by positivity
  have hs_ge_one : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  have hs_pos : 0 < s := by positivity
  have hsub : blockDiskBody bs + A.mulVecLin '' blockDiskBody bs ⊆
      s • (blockDiskBody bs + D_A.mulVecLin '' blockDiskBody bs) := by
    rintro z ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    have hw_bound (i : Fin N) : |(U_A *ᵥ y) i| ≤ r := by
      rw [mulVec, dotProduct]
      calc |∑ j : Fin N, U_A i j * y j|
          ≤ ∑ j : Fin N, |U_A i j| * |y j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
        _ ≤ ∑ _j : Fin N, δ * 1 := Finset.sum_le_sum fun j _ ↦ mul_le_mul (by
              dsimp only [U_A]; rw [blockUpperPart_apply]
              split_ifs with hij <;> [exact hoff i j hij; simpa [abs_zero] using hδ])
            (abs_apply_le_one_of_mem_blockDiskBody hy j) (abs_nonneg _) hδ
        _ = r := by simp [r, N]
    have hx' := inv_smul_add_mem_blockDiskBody bs hr_nonneg hx hw_bound
    have hy' : s⁻¹ • y ∈ blockDiskBody bs := by
      simpa using (convex_blockDiskBody bs) (zero_mem_blockDiskBody bs) hy
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hs_ge_one)) (inv_nonneg.mpr hs_pos.le) (by ring)
    refine ⟨s⁻¹ • (x + U_A *ᵥ y) + D_A.mulVecLin (s⁻¹ • y), add_mem_add hx' ⟨s⁻¹ • y, hy', rfl⟩,
      ?_⟩
    have hA_eq : A *ᵥ y = D_A *ᵥ y + U_A *ᵥ y := by rw [← hsplit, Matrix.add_mulVec]
    simp only [mulVecLin_apply, smul_add, mulVec_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne',
      one_smul] at hA_eq ⊢; rw [hA_eq]; abel
  calc volume (blockDiskBody bs + A.mulVecLin '' blockDiskBody bs)
      ≤ volume (s • (blockDiskBody bs + D_A.mulVecLin '' blockDiskBody bs)) := measure_mono hsub
    _ = ENNReal.ofReal (s ^ blockSumDim bs) *
          (ENNReal.ofReal (blockDilateFactor bs) * volume (blockDiskBody bs)) := by
        rw [Measure.addHaar_smul_of_nonneg volume hs_pos.le, Module.finrank_pi, Fintype.card_fin,
          volume_blockDiskBody_add_blockDiagonalPart_image bs hA]
    _ = ENNReal.ofReal ((1 + Real.sqrt 2 * (blockSumDim bs : ℝ) * δ) ^ blockSumDim bs *
          blockDilateFactor bs) * volume (blockDiskBody bs) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le _)]
        dsimp only [s, r, N]; ring_nf

/-! ### 3. Main Continuous Sharpness Theorems -/

private lemma one_add_pow_le_one_add_two_pow_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n ≤ 1 + ((2 ^ n : ℝ) - 1) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hmul : (1 + ((2 ^ n : ℝ) - 1) * x) * (1 + x) ≤ 1 + ((2 ^ (n + 1) : ℝ) - 1) * x := by
        rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left (show x ^ 2 ≤ x by nlinarith)
          (sub_nonneg.mpr hpow)]
      exact ((mul_le_mul_of_nonneg_right ih (by linarith)).trans_eq'
        (pow_succ (1 + x) n)).trans hmul

private lemma linearEquiv_image_add_transfer {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) (T₁ : E₁ →ₗ[ℝ] E₁) (T₂ : E₂ →ₗ[ℝ] E₂)
    (he_inter : ∀ x, T₂ (e x) = e (T₁ x)) {K₀ : Set E₁} (hK₀_conv : Convex ℝ K₀)
    (hK₀_cpt : IsCompact K₀) (hK₀_int : (0 : E₁) ∈ interior K₀) (hK₀_symm : ∀ x, -x ∈ K₀ ↔ x ∈ K₀) :
    let K := e '' K₀
    Convex ℝ K ∧ IsCompact K ∧ (0 : E₂) ∈ interior K ∧ (∀ x, -x ∈ K ↔ x ∈ K) ∧
      K + T₂ '' K = e '' (K₀ + T₁ '' K₀) := by
  refine ⟨hK₀_conv.linear_image e.toLinearMap,
    hK₀_cpt.image (LinearMap.continuous_of_finiteDimensional _),
    e.map_zero ▸ (LinearMap.isOpenMap_of_finiteDimensional _ e.surjective).image_interior_subset _
      ⟨0, hK₀_int, rfl⟩,
    fun x ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨-y, (hK₀_symm y).mpr hy, by rw [map_neg, hyx, neg_neg]⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨-y, (hK₀_symm y).mpr hy, h ▸ map_neg e y⟩⟩, Set.ext fun z ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩, hadd⟩
    change e x₁ + T₂ (e x₂) = z at hadd; rw [he_inter x₂, ← map_add] at hadd
    exact ⟨x₁ + T₁ x₂, add_mem_add hx₁ ⟨x₂, hx₂, rfl⟩, hadd⟩
  · rintro ⟨w, ⟨x₁, hx₁, _, ⟨x₂, hx₂, rfl⟩, rfl⟩, rfl⟩
    rw [map_add, ← he_inter x₂]
    exact ⟨e x₁, ⟨x₁, hx₁, rfl⟩, T₂ (e x₂), ⟨e x₂, ⟨x₂, hx₂, rfl⟩, rfl⟩, rfl⟩

private lemma measureReal_le_of_ennreal_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S K : Set α} {c : ℝ} (hc : 0 ≤ c) (hK : μ K < ⊤) (hle : μ S ≤ ENNReal.ofReal c * μ K) :
    μ.real S ≤ c * μ.real K := by
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.ne) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← measureReal_def, ← measureReal_def] at hto

/-- **Continuous sharpness of Mahler-type expansion factor (matrix form)**: for every real
square matrix `M : Matrix (Fin n) (Fin n) ℝ` and every `ε > 0`, there exists a centrally
symmetric compact convex body `K : Set (Fin n → ℝ)` with `0 ∈ interior K` (hence
`0 < volume.real K`) such that
`volume (K + M.mulVecLin '' K) ≤ ENNReal.ofReal (M.dilateExpansion + ε) * volume K` and
`volume.real (K + M.mulVecLin '' K) ≤ (M.dilateExpansion + ε) * volume.real K`. -/
theorem exists_convex_isCompact_volume_add_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Fin n → ℝ),
      Convex ℝ K ∧ IsCompact K ∧ (0 : Fin n → ℝ) ∈ interior K ∧ (∀ x, -x ∈ K ↔ x ∈ K) ∧
      0 < volume.real K ∧
      volume (K + M.mulVecLin '' K) ≤ ENNReal.ofReal (M.dilateExpansion + ε) * volume K ∧
      volume.real (K + M.mulVecLin '' K) ≤ (M.dilateExpansion + ε) * volume.real K := by
  let H : ℝ := M.dilateExpansion; have hH : 1 ≤ H := M.one_le_dilateExpansion
  let denom : ℝ := Real.sqrt 2 * (n : ℝ) + 1; have hdenom_pos : 0 < denom := by positivity
  let η : ℝ := min 1 (ε / (H * (2 ^ n : ℝ)))
  have hη_pos : 0 < η := lt_min one_pos (div_pos hε (by positivity))
  let δ : ℝ := η / denom; have hδ_pos : 0 < δ := div_pos hη_pos hdenom_pos
  obtain ⟨bs, P, hP, hdim, hschur, hroots, hoff, _⟩ :=
    exists_isUnit_realBlockSchur_offDiag_lt M hδ_pos
  let A := P⁻¹ * M * P; let A' := A.submatrix (Fin.cast hdim) (Fin.cast hdim)
  have hA'_schur : A'.IsRealBlockSchur bs := (isRealBlockSchur_cast bs hdim A).mpr hschur
  have hdil_eq : blockDilateFactor bs = H := by
    change blockDilateFactor bs = M.dilateExpansion
    rw [blockDilateFactor_def, ← hroots, dilateExpansion_def]
  have hbound0 := volume_blockDiskBody_add_mulVec_le_of_isRealBlockSchur hA'_schur hδ_pos.le
    fun i j hij ↦ (hoff (Fin.cast hdim i) (Fin.cast hdim j) hij.ne).le
  let x_val : ℝ := Real.sqrt 2 * (n : ℝ) * δ
  have hx_le_η : x_val ≤ η := by
    have hdiv : Real.sqrt 2 * (n : ℝ) / denom ≤ 1 :=
      (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
    simpa [x_val, δ, mul_div_assoc', div_mul_eq_mul_div] using
      mul_le_mul_of_nonneg_right hdiv hη_pos.le
  have hscalar : (1 + Real.sqrt 2 * (blockSumDim bs : ℝ) * δ) ^ blockSumDim bs *
      blockDilateFactor bs ≤ H + ε := by
    have h2 : ((2 ^ n : ℝ) - 1) * x_val ≤ (2 ^ n : ℝ) * x_val := by gcongr; linarith
    have h3 : (2 ^ n : ℝ) * x_val ≤ ε / H :=
      (mul_le_mul_of_nonneg_left (hx_le_η.trans (min_le_right _ _)) (by positivity)).trans_eq
        (by field_simp [(by linarith : H ≠ 0), (by positivity : (2 ^ n : ℝ) ≠ 0)])
    have hpow : (1 + x_val) ^ n ≤ 1 + ε / H := (one_add_pow_le_one_add_two_pow_mul
      (by positivity) (hx_le_η.trans (min_le_left _ _)) n).trans (by linarith)
    rw [hdil_eq, hdim]
    exact (mul_le_mul_of_nonneg_right hpow (by linarith)).trans_eq
      (by field_simp [(by linarith : H ≠ 0)])
  have hbound1 := hbound0.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hscalar)
    (by positivity))
  let eDimMeas := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (finCongr hdim)
  let eDimLin := LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim).symm
  let hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let P_equiv : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.toLin'OfInv (nonsing_inv_mul P hdet) (mul_nonsing_inv P hdet)
  let e : (Fin (blockSumDim bs) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := eDimLin.trans P_equiv
  let K₀ := blockDiskBody bs; let K := e '' K₀
  have he_inter (x : Fin (blockSumDim bs) → ℝ) : M.mulVecLin (e x) = e (A'.mulVecLin x) := by
    have hdim_inter : A.mulVecLin (eDimLin x) = eDimLin (A'.mulVecLin x) := by
      ext i; change ∑ j : Fin n, A i j * x (Fin.cast hdim.symm j) =
        ∑ k : Fin (blockSumDim bs), A' (Fin.cast hdim.symm i) k * x k
      exact Fintype.sum_equiv (finCongr hdim).symm _ _ fun j ↦
        by simp [A', submatrix_apply, finCongr]
    have hMP : M * P = P * A := by
      simp only [A, ← Matrix.mul_assoc, mul_nonsing_inv P hdet, Matrix.one_mul]
    calc M.mulVecLin (e x) = M *ᵥ (P *ᵥ eDimLin x) := rfl
      _ = (M * P) *ᵥ eDimLin x := Matrix.mulVec_mulVec (eDimLin x) M P
      _ = P.mulVecLin (A.mulVecLin (eDimLin x)) := by
          rw [hMP, mulVecLin_apply]; exact (Matrix.mulVec_mulVec (eDimLin x) P A).symm
      _ = e (A'.mulVecLin x) := by rw [hdim_inter]; rfl
  obtain ⟨hK_conv, hK_cpt, hK_int, hK_symm, hsum_eq⟩ := linearEquiv_image_add_transfer
    e A'.mulVecLin M.mulVecLin he_inter (convex_blockDiskBody bs) (isCompact_blockDiskBody bs)
    (zero_mem_interior_blockDiskBody bs) fun _ ↦ neg_mem_blockDiskBody_iff
  have hvol_eDim (S : Set (Fin (blockSumDim bs) → ℝ)) (hS : MeasurableSet S) :
      volume (eDimLin '' S) = volume S := by
    rw [show eDimLin '' S = eDimMeas '' S from Set.ext fun _ ↦ Iff.rfl,
      ← (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ)
        (finCongr hdim)).measure_preimage
          (eDimMeas.measurableSet_image.mpr hS).nullMeasurableSet, eDimMeas.preimage_image]
  have he_img (S : Set (Fin (blockSumDim bs) → ℝ)) : e '' S = P.mulVecLin '' (eDimLin '' S) := by
    ext z; simp [e, P_equiv]; rfl
  have hmain_enn : volume (K + M.mulVecLin '' K) ≤ ENNReal.ofReal (H + ε) * volume K := by
    rw [hsum_eq, show K = e '' K₀ from rfl, he_img, he_img K₀, Measure.addHaar_image_linearMap,
      Measure.addHaar_image_linearMap, hvol_eDim K₀ (isCompact_blockDiskBody bs).measurableSet,
      hvol_eDim _ (measurableSet_compact_add_linear (isCompact_blockDiskBody bs) A'.mulVecLin)]
    exact (mul_le_mul_of_nonneg_left hbound1 (by positivity)).trans_eq (by ring)
  exact ⟨K, hK_conv, hK_cpt, hK_int, hK_symm, ENNReal.toReal_pos
    (lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨0, hK_int⟩)
      (measure_mono interior_subset)).ne' hK_cpt.measure_lt_top.ne, hmain_enn,
    measureReal_le_of_ennreal_mul_le volume (by linarith) hK_cpt.measure_lt_top hmain_enn⟩

end Matrix

namespace LinearMap

/-- **Continuous sharpness of Mahler-type expansion factor (general Haar measure form)**: for any
finite-dimensional real normed vector space `E`, any additive Haar measure `μ` on `E`, any real
endomorphism `T : Module.End ℝ E`, and any `ε > 0`, there exists a centrally symmetric compact
convex body `K : Set E` with `0 ∈ interior K` (hence `0 < μ.real K`) such that
`μ (K + T '' K) ≤ ENNReal.ofReal (T.dilateExpansion + ε) * μ K` and
`μ.real (K + T '' K) ≤ (T.dilateExpansion + ε) * μ.real K`. -/
theorem exists_convex_isCompact_addHaar_add_image_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (T : Module.End ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E,
      Convex ℝ K ∧ IsCompact K ∧ (0 : E) ∈ interior K ∧ (∀ x, -x ∈ K ↔ x ∈ K) ∧
      0 < μ.real K ∧
      μ (K + T '' K) ≤ ENNReal.ofReal (T.dilateExpansion + ε) * μ K ∧
      μ.real (K + T '' K) ≤ (T.dilateExpansion + ε) * μ.real K := by
  let d := Module.finrank ℝ E; let b := Module.finBasis ℝ E
  let e : (Fin d → ℝ) ≃L[ℝ] E := b.equivFunL.symm
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b T
  have hdil : M.dilateExpansion = T.dilateExpansion := by
    rw [Matrix.dilateExpansion_def, LinearMap.dilateExpansion_def, LinearMap.charpoly_toMatrix]
  obtain ⟨K₀, hK₀_conv, hK₀_cpt, hK₀_int, hK₀_symm, _, hK₀_enn, _⟩ :=
    Matrix.exists_convex_isCompact_volume_add_mulVec_le M hε
  let K : Set E := e '' K₀
  have he_rep (v : Fin d → ℝ) : ⇑(b.repr (e v)) = v := by
    ext i; simpa [e, Module.Basis.equivFun_apply] using congrFun (b.equivFunL.apply_symm_apply v) i
  have he_inter (x : Fin d → ℝ) : T (e x) = e (M.mulVecLin x) := by
    have hmul := LinearMap.toMatrix_mulVec_repr b b T (e x)
    rw [he_rep x] at hmul; apply b.repr.injective; ext i
    exact (congrFun hmul i).symm.trans (congrFun (he_rep (M.mulVecLin x)) i).symm
  obtain ⟨hK_conv, hK_cpt, hK_int, hK_symm, hsum_eq⟩ := Matrix.linearEquiv_image_add_transfer
    e.toLinearEquiv M.mulVecLin T he_inter hK₀_conv hK₀_cpt hK₀_int hK₀_symm
  let bHaar : Measure E := b.addHaar
  have hbHaar_map : Measure.map e (volume : Measure (Fin d → ℝ)) = bHaar := by
    have hmap := Module.Basis.map_addHaar (Pi.basisFun ℝ (Fin d)) e
    have hvol : (Pi.basisFun ℝ (Fin d)).addHaar = volume := by
      rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
        MeasureTheory.addHaarMeasure_eq_volume_pi]
    have hbas : (Pi.basisFun ℝ (Fin d)).map (e : (Fin d → ℝ) ≃ₗ[ℝ] E) = b := by
      ext i; rw [Module.Basis.map_apply, Pi.basisFun_apply]; apply b.repr.injective; ext j
      change ⇑(b.repr (e (Pi.single i (1 : ℝ)))) j = _
      rw [he_rep, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    rwa [hvol, hbas] at hmap
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ bHaar
  have hμ_img (S : Set (Fin d → ℝ)) (hS : MeasurableSet S) :
      μ (e '' S) = (c : ℝ≥0∞) * volume S := by
    have hS' : MeasurableSet (e '' S) :=
      e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
    rw [Measure.isAddLeftInvariant_eq_smul μ bHaar, Measure.coe_nnreal_smul_apply]; congr 1
    rw [← hbHaar_map, Measure.map_apply e.continuous.measurable hS',
      Set.preimage_image_eq _ e.injective]
  have hmain_enn : μ (K + T '' K) ≤ ENNReal.ofReal (T.dilateExpansion + ε) * μ K := by
    rw [show K + T '' K = e '' (K₀ + M.mulVecLin '' K₀) from hsum_eq, show K = e '' K₀ from rfl,
      hμ_img _ (Matrix.measurableSet_compact_add_linear hK₀_cpt M.mulVecLin),
      hμ_img K₀ hK₀_cpt.measurableSet, ← hdil]
    exact (mul_le_mul_of_nonneg_left hK₀_enn (by positivity)).trans_eq (by ring)
  exact ⟨K, hK_conv, hK_cpt, hK_int, hK_symm, ENNReal.toReal_pos
    (lt_of_lt_of_le (isOpen_interior.measure_pos μ ⟨0, hK_int⟩)
      (measure_mono interior_subset)).ne' hK_cpt.measure_lt_top.ne, hmain_enn,
    Matrix.measureReal_le_of_ennreal_mul_le μ
      (by linarith [T.dilateExpansion_nonneg]) hK_cpt.measure_lt_top hmain_enn⟩

/-- **Continuous sharpness of Mahler-type expansion factor (coordinate-space form)**:
specialization to real endomorphisms `T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)` with Lebesgue volume. -/
theorem exists_convex_isCompact_volume_pi_add_image_le {d : ℕ}
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Fin d → ℝ),
      Convex ℝ K ∧ IsCompact K ∧ (0 : Fin d → ℝ) ∈ interior K ∧ (∀ x, -x ∈ K ↔ x ∈ K) ∧
      0 < volume.real K ∧
      volume (K + T '' K) ≤ ENNReal.ofReal (T.dilateExpansion + ε) * volume K ∧
      volume.real (K + T '' K) ≤ (T.dilateExpansion + ε) * volume.real K := by
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' T
  have hM : M.mulVecLin = T := by ext x i; simp [M]
  have hdil : M.dilateExpansion = T.dilateExpansion := by
    rw [show M.dilateExpansion = M.mulVecLin.dilateExpansion from
      Matrix.dilateExpansion_eq_toLin' M, hM]
  simpa only [hM, hdil] using Matrix.exists_convex_isCompact_volume_add_mulVec_le M hε

/-- **Continuous sharpness of Mahler-type expansion factor (inner-product-space form)**:
specialization to any finite-dimensional real inner product space `E` with canonical Lebesgue
volume. -/
theorem exists_convex_isCompact_volume_add_image_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : Module.End ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E,
      Convex ℝ K ∧ IsCompact K ∧ (0 : E) ∈ interior K ∧ (∀ x, -x ∈ K ↔ x ∈ K) ∧
      0 < volume.real K ∧
      volume (K + T '' K) ≤ ENNReal.ofReal (T.dilateExpansion + ε) * volume K ∧
      volume.real (K + T '' K) ≤ (T.dilateExpansion + ε) * volume.real K :=
  exists_convex_isCompact_addHaar_add_image_le volume T hε

end LinearMap

namespace Matrix

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

/-- Expansion factor of any `2 × 2` real conformal block `Matrix.conformalBlock2 a b`. -/
theorem dilateExpansion_conformalBlock2 (a b : ℝ) :
    (conformalBlock2 a b).dilateExpansion = (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
  rw [dilateExpansion_def, roots_charpoly_map_conformalBlock2]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
    mul_one, (norm_ofReal_pm_ofReal_mul_I a b).1, (norm_ofReal_pm_ofReal_mul_I a b).2]; ring

private lemma volume_unitDisk2 :
    volume unitDisk2 = ENNReal.ofReal Real.pi ∧ volume.real unitDisk2 = Real.pi := by
  have hset : unitDisk2 =
      (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x; simp only [unitDisk2, Set.mem_ofPred_eq, mem_preimage, Metric.mem_closedBall,
      dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Real.sqrt_le_one]
  have hvol : volume unitDisk2 = ENNReal.ofReal Real.pi := by
    rw [hset, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, EuclideanSpace.volume_closedBall_fin_two]; simp
  exact ⟨hvol, by rw [measureReal_def, hvol, ENNReal.toReal_ofReal Real.pi_pos.le]⟩

/-- Volume of the unit disk `blockDiskBody [Sum.inr (1, 1)]` in `Fin (blockSumDim _) → ℝ` equals
`π`. -/
theorem volume_blockDiskBody_conformalBlock2_one_one :
    volume (blockDiskBody [Sum.inr (1, 1)]) = ENNReal.ofReal Real.pi ∧
      volume.real (blockDiskBody [Sum.inr (1, 1)]) = Real.pi := by
  have hdim : blockSumDim [Sum.inr (1, 1)] = 2 := by simp
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) (finCongr hdim)
  have he_img : e '' blockDiskBody [Sum.inr (1, 1)] = unitDisk2 := by
    ext v; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ((mem_blockDiskBody_cons_inr _ _ _).mp hx).1,
      fun hv ↦ ⟨e.symm v, (mem_blockDiskBody_cons_inr _ _ _).mpr ⟨hv, mem_blockDiskBody_nil _⟩,
        e.apply_symm_apply v⟩⟩
  have hvol : volume (blockDiskBody [Sum.inr (1, 1)]) = volume unitDisk2 := by
    rw [← he_img, ← (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ ℝ)
      (finCongr hdim)).measure_preimage (e.measurableSet_image.mpr
        (isCompact_blockDiskBody _).measurableSet).nullMeasurableSet, e.preimage_image]
  exact ⟨hvol.trans volume_unitDisk2.1,
    by rw [measureReal_def, hvol, ← measureReal_def, volume_unitDisk2.2]⟩

/-- **Sharpness witness (`ε = 0` attainment)**: for `M = ![![1, -1], ![1, 1]]`
(`= conformalBlock2 1 1`), the centered unit disk `K = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1}`
attains exact equality with `ε = 0` (`H(M) = (1 + √2)^2`, `volume.real K = π`, and
`volume.real (K + M.mulVecLin '' K) = M.dilateExpansion * volume.real K`). -/
theorem conformalBlock2_one_one_disk_sharpness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 1]]
    let K : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}
    Convex ℝ K ∧ IsCompact K ∧ (0 : Fin 2 → ℝ) ∈ interior K ∧ (∀ x, -x ∈ K ↔ x ∈ K) ∧
      M.dilateExpansion = (1 + Real.sqrt 2) ^ 2 ∧ volume.real K = Real.pi ∧
      0 < volume.real K ∧
      volume (K + M.mulVecLin '' K) = ENNReal.ofReal M.dilateExpansion * volume K ∧
      volume.real (K + M.mulVecLin '' K) = M.dilateExpansion * volume.real K := by
  intro M K
  have hM : M = conformalBlock2 1 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hdil : M.dilateExpansion = (1 + Real.sqrt 2) ^ 2 := by
    rw [hM, dilateExpansion_conformalBlock2]; norm_num
  have hK_int : (0 : Fin 2 → ℝ) ∈ interior K := by
    refine mem_interior.mpr ⟨Metric.ball 0 (1 / 2), fun x hx ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h0 := abs_lt.mp ((Real.norm_eq_abs (x 0)) ▸ (norm_le_pi_norm x 0).trans_lt hx)
    have h1 := abs_lt.mp ((Real.norm_eq_abs (x 1)) ▸ (norm_le_pi_norm x 1).trans_lt hx)
    change x 0 ^ 2 + x 1 ^ 2 ≤ 1; nlinarith
  have hsum : K + M.mulVecLin '' K = (1 + Real.sqrt 2) • K := by
    have hadd := convex_unitDisk2.add_smul zero_le_one (Real.sqrt_nonneg (1 ^ 2 + 1 ^ 2))
    rw [one_smul] at hadd
    have himg := conformalBlock2_mulVecLin_image_unitDisk 1 1; rw [← hM] at himg
    change unitDisk2 + M.mulVecLin '' unitDisk2 = _
    rw [show M.mulVecLin '' unitDisk2 = Real.sqrt (1 ^ 2 + 1 ^ 2) • unitDisk2 from himg, ← hadd,
      show (1 ^ 2 + 1 ^ 2 : ℝ) = 2 by norm_num]; rfl
  have hvol_eq : volume (K + M.mulVecLin '' K) = ENNReal.ofReal M.dilateExpansion * volume K := by
    rw [hsum, Measure.addHaar_smul_of_nonneg volume (by positivity), Module.finrank_pi,
      Fintype.card_fin, hdil]
  obtain ⟨_, hrealK⟩ := volume_unitDisk2
  exact ⟨convex_unitDisk2, isCompact_unitDisk2, hK_int, fun x ↦ by simp [K], hdil, hrealK,
    hrealK ▸ Real.pi_pos, hvol_eq, by
      rw [measureReal_def, hvol_eq, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (le_trans zero_le_one M.one_le_dilateExpansion), ← measureReal_def]⟩

/-- Expansion factor of the `2 × 2` Jordan block `Matrix.of ![![1, 1], ![0, 1]]` equals `4`. -/
theorem dilateExpansion_jordanBlock2_one :
    (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]).dilateExpansion = 4 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  have hcp : J.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two, show J.trace = 2 by rw [Matrix.trace, Fin.sum_univ_two]; norm_num
      [J], show J.det = 1 by rw [Matrix.det_fin_two]; norm_num [J], map_one, map_ofNat]; ring
  rw [show J.dilateExpansion = J.mulVecLin.dilateExpansion from dilateExpansion_eq_toLin' J,
    LinearMap.dilateExpansion_eq_dilateFactor, Matrix.charpoly_mulVecLin, hcp,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, map_one, sq, Polynomial.dilateFactor_mul, Polynomial.dilateFactor_X_sub_C]
  norm_num

/-! #### Strict Lower Bound for the Non-Diagonalizable Jordan Block -/

private lemma volume_pos_support_compact {C : Set ℝ} (hCc : IsCompact C) (hCpos : 0 < volume C) :
    let C₀ := {x ∈ C | ∀ r : ℝ, 0 < r → 0 < volume (C ∩ Metric.ball x r)}
    IsCompact C₀ ∧ C₀.Nonempty ∧ volume (C \ C₀) = 0 ∧ volume C₀ = volume C := by
  intro C₀; have hC₀_sub : C₀ ⊆ C := fun _ hx ↦ hx.1
  have hzero_ball {x : ℝ} (hxC : x ∈ C) (hx0 : x ∉ C₀) :
      ∃ r : ℝ, 0 < r ∧ volume (C ∩ Metric.ball x r) = 0 := by
    have hnot : ¬ ∀ r : ℝ, 0 < r → 0 < volume (C ∩ Metric.ball x r) := fun h ↦ hx0 ⟨hxC, h⟩
    push Not at hnot; obtain ⟨r, hr, hr0⟩ := hnot; exact ⟨r, hr, nonpos_iff_eq_zero.mp hr0⟩
  have hC₀_closed : IsClosed C₀ := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
    by_cases hxC : x ∈ C
    · obtain ⟨r, hr, hr0⟩ := hzero_ball hxC hx
      refine ⟨Metric.ball x (r / 2), fun y hy hy0 ↦ (hy0.2 (r / 2) (half_pos hr)).ne'
        (nonpos_iff_eq_zero.mp ((measure_mono (Set.inter_subset_inter_right C fun z hz ↦ by
          rw [Metric.mem_ball] at hy hz ⊢; linarith [dist_triangle z y x])).trans_eq hr0)),
        Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr)⟩
    · exact ⟨Cᶜ, fun y hy hy0 ↦ hy hy0.1, hCc.isClosed.isOpen_compl, hxC⟩
  let Q : Set (ℚ × ℕ) := {p | volume (C ∩ Metric.ball (p.1 : ℝ) (1 / ((p.2 : ℝ) + 1))) = 0}
  have hdiff_sub : C \ C₀ ⊆ ⋃ p ∈ Q, C ∩ Metric.ball (p.1 : ℝ) (1 / ((p.2 : ℝ) + 1)) := by
    intro x ⟨hxC, hx0⟩; obtain ⟨r, hr, hr0⟩ := hzero_ball hxC hx0
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
    have hrad : (2 : ℝ) / ((n : ℝ) + 1) < r := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hr).mp hn]
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - 1 / ((n : ℝ) + 1) < x + 1 / ((n : ℝ) + 1) by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have hsub : Metric.ball (q : ℝ) (1 / ((n : ℝ) + 1)) ⊆ Metric.ball x r := fun z hz ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz ⊢
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by ring
      constructor <;> linarith
    exact Set.mem_iUnion₂.mpr ⟨(q, n), nonpos_iff_eq_zero.mp
      ((measure_mono (Set.inter_subset_inter_right C hsub)).trans_eq hr0), hxC,
      by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  have hdiff_zero : volume (C \ C₀) = 0 := nonpos_iff_eq_zero.mp ((measure_mono hdiff_sub).trans
    ((measure_biUnion_le volume (Set.to_countable Q) _).trans (by simp [Q])))
  have hvol_eq : volume C₀ = volume C := by
    rw [← Set.sdiff_sdiff_cancel_left hC₀_sub, measure_sdiff_null hdiff_zero]
  have hC₀_ne : C₀.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hvol_eq
    exact hCpos.ne' hvol_eq.symm
  exact ⟨hCc.of_isClosed_subset hC₀_closed hC₀_sub, hC₀_ne, hdiff_zero, hvol_eq⟩

private lemma exists_interval_of_volume_add_self_le {C : Set ℝ} (hCc : IsCompact C)
    (hCpos : 0 < volume C) (hle : volume (C + C) ≤ 2 * volume C) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ C ∧ b - a = volume.real C := by
  obtain ⟨hC₀_cpt, hC₀_ne, hdiff0, hvol_eq⟩ := volume_pos_support_compact hCc hCpos
  let C₀ := {x ∈ C | ∀ r : ℝ, 0 < r → 0 < volume (C ∩ Metric.ball x r)}
  change volume C₀ = volume C at hvol_eq; have hC₀_sub : C₀ ⊆ C := fun _ hx ↦ hx.1
  let a := sInf C₀; let b := sSup C₀
  have ha_mem : a ∈ C₀ := hC₀_cpt.sInf_mem hC₀_ne; have hb_mem : b ∈ C₀ := hC₀_cpt.sSup_mem hC₀_ne
  have hC₀_sub_Icc : C₀ ⊆ Icc a b := fun _ hx ↦
    ⟨csInf_le hC₀_cpt.bddBelow hx, le_csSup hC₀_cpt.bddAbove hx⟩
  have hball_pos (y : ℝ) (hy : y ∈ C₀) {r : ℝ} (hr : 0 < r) :
      0 < volume (C₀ ∩ Metric.ball y r) := by
    have hlt := hy.2 r hr; rw [← measure_sdiff_null hdiff0 (s := C ∩ Metric.ball y r)] at hlt
    exact hlt.trans_le (measure_mono fun z ⟨⟨hzC, hzb⟩, hz0⟩ ↦
      ⟨by by_contra h; exact hz0 ⟨hzC, h⟩, hzb⟩)
  have hab_lt : a < b := by
    by_contra hle_ab
    have h0 := (measure_mono (μ := volume) fun _ hx ↦ le_antisymm
      ((hC₀_sub_Icc hx).2.trans (not_lt.mp hle_ab)) (hC₀_sub_Icc hx).1).trans_eq
        Real.volume_singleton
    exact hCpos.ne' (hvol_eq ▸ nonpos_iff_eq_zero.mp h0)
  have hIcc_sub : Icc a b ⊆ C₀ := by
    intro x hxI; by_contra hx0
    have hax : a < x := lt_of_le_of_ne hxI.1 fun h ↦ hx0 (h ▸ ha_mem)
    have hxb : x < b := lt_of_le_of_ne hxI.2 fun h ↦ hx0 (h.symm ▸ hb_mem)
    let L := C₀ ∩ Iic x; let R := C₀ ∩ Ici x
    have hLc := hC₀_cpt.inter_right (isClosed_Iic (a := x))
    have hRc := hC₀_cpt.inter_right (isClosed_Ici (a := x))
    let c := sSup L; let d := sInf R
    have hc_mem := hLc.sSup_mem ⟨a, ha_mem, hax.le⟩; have hd_mem := hRc.sInf_mem ⟨b, hb_mem, hxb.le⟩
    have hcd_lt : c < d := lt_trans (lt_of_le_of_ne hc_mem.2 fun h ↦ hx0 (h ▸ hc_mem.1))
      (lt_of_le_of_ne hd_mem.2 fun h ↦ hx0 (h.symm ▸ hd_mem.1))
    have hcd_empty : ∀ z ∈ C₀, ¬ (c < z ∧ z < d) := fun z hz ⟨hcz, hzd⟩ ↦ by
      rcases le_or_gt z x with hzx | hxz
      · exact hcz.not_ge (le_csSup hLc.bddAbove ⟨hz, hzx⟩)
      · exact hzd.not_ge (csInf_le hRc.bddBelow ⟨hz, hxz.le⟩)
    have hac : a < c := lt_of_le_of_ne (le_csSup hLc.bddAbove ⟨ha_mem, hax.le⟩) fun h ↦ by
      have hsub_emp : C₀ ∩ Metric.ball a (d - a) ⊆ {a} := fun z ⟨hz0, hzb⟩ ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hzb; refine le_antisymm ?_ (hC₀_sub_Icc hz0).1
        by_contra hgt; exact hcd_empty z hz0 ⟨h ▸ not_le.mp hgt, by linarith⟩
      exact (hball_pos a ha_mem (by linarith [le_csSup hLc.bddAbove ⟨ha_mem, hax.le⟩, hcd_lt])).ne'
        (nonpos_iff_eq_zero.mp ((measure_mono hsub_emp).trans_eq Real.volume_singleton))
    have hdb : d ≤ b := csInf_le hRc.bddBelow ⟨hb_mem, hxb.le⟩
    let S : Set ℝ := c +ᵥ (C₀ ∩ Ioo a (a + (d - c)))
    have hS_pos : 0 < volume S := by
      have hlt := hball_pos a ha_mem (sub_pos.mpr hcd_lt)
      rw [← measure_sdiff_null (Real.volume_singleton (a := a))
        (s := C₀ ∩ Metric.ball a (d - c))] at hlt; rw [measure_vadd]
      refine hlt.trans_le (measure_mono fun z ⟨⟨hz0, hzb⟩, hza⟩ ↦ ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hzb
      exact ⟨hz0, lt_of_le_of_ne (hC₀_sub_Icc hz0).1 (Ne.symm hza), by linarith⟩
    let T₁ : Set ℝ := (a +ᵥ C₀) ∩ Iio (a + b); let T₂ : Set ℝ := (b +ᵥ C₀) ∩ Ioi (a + b)
    have hT₁_eq : volume T₁ = volume C₀ := by
      rw [show T₁ = (a +ᵥ C₀) \ {a + b} from Set.ext fun z ↦ ⟨fun ⟨h, hl⟩ ↦ ⟨h, hl.ne⟩,
        fun ⟨⟨y, hy, hyz⟩, h⟩ ↦ ⟨⟨y, hy, hyz⟩, lt_of_le_of_ne (by
          change a + y = z at hyz; linarith [(hC₀_sub_Icc hy).2]) h⟩⟩,
        measure_sdiff_null Real.volume_singleton, measure_vadd]
    have hT₂_eq : volume T₂ = volume C₀ := by
      rw [show T₂ = (b +ᵥ C₀) \ {a + b} from Set.ext fun z ↦ ⟨fun ⟨h, hg⟩ ↦ ⟨h, hg.ne'⟩,
        fun ⟨⟨y, hy, hyz⟩, h⟩ ↦ ⟨⟨y, hy, hyz⟩, lt_of_le_of_ne (by
          change b + y = z at hyz; linarith [(hC₀_sub_Icc hy).1]) (Ne.symm h)⟩⟩,
        measure_sdiff_null Real.volume_singleton, measure_vadd]
    have hS_Ioo : S ⊆ Ioo (a + c) (a + d) := fun z ⟨t, ⟨_, hta, htd⟩, htz⟩ ↦ by
      dsimp only at htz; rw [vadd_eq_add] at htz; exact ⟨by linarith, by linarith⟩
    have hdisj_12 : Disjoint T₁ T₂ := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt.mpr h2.2.le h1.2
    have hdisj_S1 : Disjoint S T₁ := Set.disjoint_iff.mpr fun z ⟨hzS, ⟨y, hy, hyz⟩, _⟩ ↦ by
      have hzI := hS_Ioo hzS; dsimp only at hyz; rw [vadd_eq_add] at hyz; rw [← hyz] at hzI
      exact hcd_empty y hy ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
    have hdisj_S2 : Disjoint S T₂ := Set.disjoint_iff.mpr fun _ ⟨hzS, _, hz2⟩ ↦
      (lt_of_lt_of_le (hS_Ioo hzS).2 (by linarith)).not_ge hz2.le
    have hC₀m : MeasurableSet C₀ := hC₀_cpt.isClosed.measurableSet
    have hsum_ge : volume S + volume T₁ + volume T₂ ≤ volume (C + C) := by
      rw [← measure_union hdisj_S1 (((MeasurableEquiv.addLeft a).measurableSet_image.mpr
          hC₀m).inter measurableSet_Iio), ← measure_union (Disjoint.union_left hdisj_S2 hdisj_12)
          (((MeasurableEquiv.addLeft b).measurableSet_image.mpr hC₀m).inter measurableSet_Ioi)]
      exact measure_mono (Set.union_subset (Set.union_subset
        (fun z ⟨t, ht, hz⟩ ↦ hz ▸ add_mem_add (hC₀_sub hc_mem.1) (hC₀_sub ht.1))
        (fun z ⟨⟨y, hy, hz⟩, _⟩ ↦ hz ▸ add_mem_add (hC₀_sub ha_mem) (hC₀_sub hy)))
        (fun z ⟨⟨y, hy, hz⟩, _⟩ ↦ hz ▸ add_mem_add (hC₀_sub hb_mem) (hC₀_sub hy)))
    rw [hT₁_eq, hT₂_eq, hvol_eq, add_assoc, ← two_mul] at hsum_ge
    exact hS_pos.ne' (nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hCc.measure_lt_top.ne)).mp
      (by simpa using hsum_ge.trans hle)))
  exact ⟨a, b, hab_lt, hIcc_sub.trans hC₀_sub, by
    rw [measureReal_def, ← hvol_eq, Subset.antisymm hC₀_sub_Icc hIcc_sub, ← measureReal_def,
      Real.volume_real_Icc_of_le hab_lt.le]⟩

private lemma isClosed_slice_ge {S : Set (ℝ × ℝ)} (hSc : IsCompact S) (s : ℝ) :
    IsClosed {y : ℝ | s ≤ volume.real {x : ℝ | (x, y) ∈ S}} := by
  rw [← isSeqClosed_iff_isClosed]; intro y_seq y hy_mem hy_lim
  change s ≤ volume.real {x : ℝ | (x, y) ∈ S}; by_contra hlt; push Not at hlt
  set A := {x : ℝ | (x, y) ∈ S}; let ε : ℝ := (s - volume.real A) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hAcpt : IsCompact A := by
    obtain ⟨R, hR⟩ := hSc.isBounded.subset_closedBall (0 : ℝ × ℝ)
    exact (isCompact_closedBall 0 R).of_isClosed_subset
      (hSc.isClosed.preimage (continuous_id.prodMk continuous_const)) fun x hx ↦
        mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans (mem_closedBall_zero_iff.mp (hR hx)))
  have hA_lt_top : volume A < ⊤ := hAcpt.measure_lt_top
  obtain ⟨U, hAU, hUopen, hU_lt⟩ := A.exists_isOpen_lt_of_lt (volume A + ENNReal.ofReal ε)
    (ENNReal.lt_add_right hA_lt_top.ne (ENNReal.ofReal_pos.mpr hε).ne')
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, {x : ℝ | (x, y_seq n) ∈ S} ⊆ U := by
    by_contra hnot; push Not at hnot
    have hnot' : ∀ N : ℕ, ∃ n ≥ N, ∃ x, (x, y_seq n) ∈ S ∧ x ∉ U := fun N ↦ by
      obtain ⟨n, hn, hns⟩ := hnot N; obtain ⟨x, hx1, hx2⟩ := Set.not_subset.mp hns
      exact ⟨n, hn, x, hx1, hx2⟩
    choose φ hφ_ge xseq hxseq using hnot'
    obtain ⟨p, hp_mem, ψ, hψ_strict, hψ_lim⟩ :=
      (hSc.inter_right (hUopen.isClosed_compl.prod isClosed_univ)).tendsto_subseq
        fun N ↦ ⟨(hxseq N).1, (hxseq N).2, trivial⟩
    have hp2 : p.2 = y := tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hψ_lim)
      (hy_lim.comp (tendsto_atTop_atTop.mpr fun M ↦
        ⟨M, fun k hk ↦ (hφ_ge (ψ k)).trans' ((hψ_strict.id_le k).trans' hk)⟩))
    exact hp_mem.2.1 (hAU (by change (p.1, y) ∈ S; rw [← hp2]; exact hp_mem.1))
  have htop : volume A + ENNReal.ofReal ε < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hA_lt_top, ENNReal.ofReal_lt_top⟩
  have hreal_le := ENNReal.toReal_mono (hU_lt.trans htop).ne (measure_mono (hN N le_rfl))
  have hU_real := ENNReal.toReal_strict_mono htop.ne hU_lt
  rw [ENNReal.toReal_add hA_lt_top.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hU_real
  simp_rw [← measureReal_def] at hreal_le hU_real; dsimp [ε] at hU_real
  have hN_mem : s ≤ volume.real {x | (x, y_seq N) ∈ S} := hy_mem N; linarith

private lemma prod_compact_slice_integral {S : Set (ℝ × ℝ)} (hSc : IsCompact S) {B : ℝ}
    (hB : 0 < B) (hSB : S ⊆ Icc (-B) B ×ˢ Icc (-B) B) :
    let f : ℝ → ℝ := fun y ↦ volume.real {x : ℝ | (x, y) ∈ S}
    (∀ y, 0 ≤ f y ∧ f y ≤ 2 * B) ∧ (∀ y, y ∉ Icc (-B) B → f y = 0) ∧
      Integrable f ∧ volume.real S = ∫ y, f y := by
  intro f
  have hmeas_le (y : ℝ) : volume {x : ℝ | (x, y) ∈ S} ≤ volume (Icc (-B) B) :=
    measure_mono fun _ hx ↦ (hSB hx).1
  have hbdd (y : ℝ) : 0 ≤ f y ∧ f y ≤ 2 * B := ⟨measureReal_nonneg, by
    have hle := ENNReal.toReal_mono measure_Icc_lt_top.ne (hmeas_le y)
    rw [← measureReal_def, ← measureReal_def, Real.volume_real_Icc_of_le (by linarith)] at hle
    exact hle.trans (by linarith)⟩
  have hsupp (y : ℝ) (hy : y ∉ Icc (-B) B) : f y = 0 := by
    dsimp only [f]; rw [show {x : ℝ | (x, y) ∈ S} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hy (hSB hx).2, measureReal_empty]
  have hf_int : Integrable f :=
    (IntegrableOn.of_bound measure_Icc_lt_top (measurable_measure_prodMk_right
      hSc.isClosed.measurableSet).ennreal_toReal.aestronglyMeasurable (2 * B)
      (ae_of_all _ fun y ↦ by
        change ‖f y‖ ≤ 2 * B; rw [Real.norm_of_nonneg (hbdd y).1]; exact (hbdd y).2)
      ).integrable_of_ae_notMem_eq_zero (ae_of_all _ hsupp)
  have hvol_eq : volume.real S = ∫ y, f y := by
    have hprod : volume S = ∫⁻ y, volume {x : ℝ | (x, y) ∈ S} := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hSc.isClosed.measurableSet]; rfl
    have hof (y : ℝ) : volume {x : ℝ | (x, y) ∈ S} = ENNReal.ofReal (f y) :=
      (ENNReal.ofReal_toReal ((hmeas_le y).trans_lt measure_Icc_lt_top).ne).symm
    simp_rw [hof] at hprod
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun y ↦ (hbdd y).1)] at hprod
    rw [measureReal_def, ← ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg
      (integral_nonneg fun y ↦ (hbdd y).1), ENNReal.ofReal_toReal hSc.measure_lt_top.ne, hprod]
  exact ⟨hbdd, hsupp, hf_int, hvol_eq⟩

private lemma no_discrete_double_mid_ineq {p : ℝ → ℝ} {a b s B : ℝ} (hs : 0 < s) (hab : a < b)
    (hp_bdd : ∀ y, 0 ≤ p y ∧ p y ≤ B)
    (hineq : ∀ h : ℝ, 0 < h → h < min s ((b - a) / 8) →
      ∀ᵐ y ∂volume.restrict (Icc (a + h) (b - h)), p (y - h) + p (y + h) + 2 * h ≤ 2 * p y) :
    False := by
  have hB : 0 ≤ B := le_trans (hp_bdd 0).1 (hp_bdd 0).2
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (max ((b - a) / s) (3 * (B + 1) / (b - a))))
  have hm4 : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hm_s : (b - a) / s < m := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm_B : 3 * (B + 1) / (b - a) < m :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm
  let h : ℝ := (b - a) / (2 * (m : ℝ) + 2)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by linarith)
  have hh_lt : h < min s ((b - a) / 8) := lt_min
    (by rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * m + 2)]; nlinarith [(div_lt_iff₀ hs).mp hm_s])
    (div_lt_div_of_pos_left (sub_pos.mpr hab) (by norm_num) (by linarith))
  let N : Set ℝ := {y | ¬ (p (y - h) + p (y + h) + 2 * h ≤ 2 * p y)} ∩ Icc (a + h) (b - h)
  have hae : volume N = 0 := by
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp (hineq h hh_pos hh_lt)
    rw [ae_iff] at h1; rw [← h1]; congr 2; ext y
    simp only [N, mem_inter_iff, mem_ofPred_eq, not_imp, and_comm]
  have hBad_zero : volume (⋃ k ∈ Finset.range (2 * m), (-((k : ℝ) * h)) +ᵥ N) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_biUnion_le volume
      (Finset.range (2 * m)).countable_toSet _).trans (by simp [measure_vadd, hae]))
  have hIoo_pos : 0 < volume (Ioo a (a + h)) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
  obtain ⟨x, hxI, hxBad⟩ := Set.not_subset.mp fun hsub ↦
    hIoo_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hBad_zero))
  let u : ℕ → ℝ := fun k ↦ p (x + (k : ℝ) * h)
  have hu_step (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m - 1) :
      u (k - 1) + u (k + 1) + 2 * h ≤ 2 * u k := by
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk2' : (k : ℝ) + 1 ≤ 2 * m := by exact_mod_cast (show k + 1 ≤ 2 * m by omega)
    have hmul : (2 * (m : ℝ) + 2) * h = b - a := mul_div_cancel₀ _ (by linarith)
    have hxk_mem : x + (k : ℝ) * h ∈ Icc (a + h) (b - h) :=
      ⟨by nlinarith [hxI.1], by nlinarith [hxI.2]⟩
    have hgood : p (x + (k : ℝ) * h - h) + p (x + (k : ℝ) * h + h) + 2 * h ≤
        2 * p (x + (k : ℝ) * h) := by
      by_contra hbad; exact hxBad (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega),
        ⟨x + (k : ℝ) * h, ⟨hbad, hxk_mem⟩, by simp [vadd_eq_add]⟩⟩)
    dsimp only [u]; rwa [show x + ((k - 1 : ℕ) : ℝ) * h = x + (k : ℝ) * h - h by
      rw [Nat.cast_sub hk1, Nat.cast_one]; ring, show x + ((k + 1 : ℕ) : ℝ) * h =
      x + (k : ℝ) * h + h by rw [Nat.cast_add, Nat.cast_one]; ring]
  have hdiff : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      u (m - j) + u (m + j) - (u (m - (j - 1)) + u (m + (j - 1))) ≤ -(4 * (j : ℝ) - 2) * h := by
    intro j hj1 hjm; induction j, hj1 using Nat.le_induction with
    | base => simpa using (by linarith [hu_step m (by omega) (by omega)])
    | succ j hj1 ih =>
        have h1 := hu_step (m - j) (by omega) (by omega)
        have h2 := hu_step (m + j) (by omega) (by omega)
        have hih := ih (Nat.le_of_succ_le hjm)
        rw [show m - (j + 1) = m - j - 1 by omega, show m - (j + 1 - 1) = m - j by omega,
          show m + (j + 1 - 1) = m + j by omega, show m + (j + 1) = m + j + 1 by omega]
        rw [show m - (j - 1) = m - j + 1 by omega, show m + (j - 1) = m + j - 1 by omega] at hih
        rw [Nat.cast_add, Nat.cast_one]; linarith
  have hquad : ∀ j : ℕ, j ≤ m → u (m - j) + u (m + j) + 2 * (j : ℝ) ^ 2 * h ≤ 2 * u m := by
    intro j hjm; induction j with
    | zero => simp; linarith
    | succ j ih =>
        have h1 := hdiff (j + 1) (Nat.succ_pos j) hjm; have h2 := ih (Nat.le_of_succ_le hjm)
        simp only [Nat.add_sub_cancel] at h1; rw [Nat.cast_add, Nat.cast_one] at h1 ⊢; linarith
  have htop := hquad m le_rfl; simp only [Nat.sub_self] at htop; rw [two_mul] at htop
  have h1 : 3 * (B + 1) < (m : ℝ) * (b - a) := (div_lt_iff₀ (sub_pos.mpr hab)).mp hm_B
  have h5 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sub_pos.mpr hab).le
    (by linarith) (by linarith) : (b - a) / (3 * m) ≤ h) (sq_nonneg (m : ℝ))
  rw [show (m : ℝ) ^ 2 * ((b - a) / (3 * (m : ℝ))) = (m : ℝ) * (b - a) / 3 by field_simp] at h5
  linarith [show 0 ≤ u 0 by simpa [u] using (hp_bdd x).1,
    (hp_bdd (x + ((m + m : ℕ) : ℝ) * h)).1, (hp_bdd (x + (m : ℝ) * h)).2]

private lemma slice_layercake_on_Ioi {f : ℝ → ℝ} {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hf_bdd : ∀ y, 0 ≤ f y ∧ f y ≤ 2 * B) (hf_supp : ∀ y ∉ Icc (-B) B, f y = 0)
    (hf_int : Integrable f) :
    let φ : ℝ → ℝ := fun t ↦ volume.real {y : ℝ | t ≤ f y}
    (∀ t ∈ Ioi 0, {y : ℝ | t ≤ f y} ⊆ Icc (-B) B) ∧ (∀ t ∈ Ioi 0, volume {y : ℝ | t ≤ f y} < ⊤) ∧
      IntegrableOn (fun t ↦ φ (c * t)) (Ioi 0) volume ∧ ∫ y, f y = ∫ t in Ioi 0, φ t := by
  intro φ
  have hsub (t : ℝ) (ht : t ∈ Ioi 0) : {y : ℝ | t ≤ f y} ⊆ Icc (-B) B := fun y hy ↦ by
    by_contra hyB; have hf0 : f y = 0 := hf_supp y hyB
    have htf : t ≤ f y := hy; linarith [mem_Ioi.mp ht]
  let ψ : ℝ → ℝ := fun t ↦ volume.real (Icc (-B) B ∩ {y : ℝ | c * t ≤ f y})
  have hmeas_le (t : ℝ) : volume (Icc (-B) B ∩ {y : ℝ | c * t ≤ f y}) ≤ volume (Icc (-B) B) :=
    measure_mono Set.inter_subset_left
  have hanti : Antitone ψ := fun _ _ hst ↦ ENNReal.toReal_mono
    ((hmeas_le _).trans_lt measure_Icc_lt_top).ne (measure_mono (Set.inter_subset_inter_right _
      fun _ hy ↦ (mul_le_mul_of_nonneg_left hst hc.le).trans hy))
  have hbdd (t : ℝ) : 0 ≤ ψ t ∧ ψ t ≤ 2 * B := ⟨measureReal_nonneg, by
    have hle := ENNReal.toReal_mono measure_Icc_lt_top.ne (hmeas_le t)
    rw [← measureReal_def, ← measureReal_def, Real.volume_real_Icc_of_le (by linarith)] at hle
    exact hle.trans (by linarith)⟩
  have hint : IntegrableOn ψ (Ioi 0) volume :=
    (IntegrableOn.of_bound (s := Ioc 0 (2 * B / c)) measure_Ioc_lt_top
      hanti.measurable.aestronglyMeasurable (2 * B)
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hbdd t).1]; exact (hbdd t).2)
      ).of_forall_sdiff_eq_zero measurableSet_Ioi fun t ⟨ht1, ht2⟩ ↦ by
      rw [mem_Ioc, not_and_or, not_le] at ht2
      have hct : 2 * B < c * t := ((div_lt_iff₀ hc).mp (ht2.resolve_left
        (not_not.mpr (mem_Ioi.mp ht1)))).trans_eq (mul_comm _ _)
      have hemp : Icc (-B) B ∩ {y : ℝ | c * t ≤ f y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun y hy ↦ by have hcty : c * t ≤ f y := hy.2; linarith [(hf_bdd y).2]
      dsimp only [ψ]; rw [hemp, measureReal_empty]
  exact ⟨hsub, fun t ht ↦ (measure_mono (hsub t ht)).trans_lt measure_Icc_lt_top,
    hint.congr_fun (fun t ht ↦ by dsimp only [ψ, φ]; rw [Set.inter_eq_right.mpr
      (hsub (c * t) (mul_pos hc ht))]) measurableSet_Ioi,
    hf_int.integral_eq_integral_meas_le (ae_of_all _ fun y ↦ (hf_bdd y).1)⟩

/-- **Strict lower bound for the non-diagonalizable Jordan block**: for
`J = ![![1, 1], ![0, 1]]`, `J.dilateExpansion = 4`, and for EVERY compact `K : Set (Fin 2 → ℝ)`
with `0 < volume K`, `ENNReal.ofReal J.dilateExpansion * volume K < volume (K + J.mulVecLin '' K)`
and `J.dilateExpansion * volume.real K < volume.real (K + J.mulVecLin '' K)`. Thus the `ε > 0`
slack in `Matrix.exists_convex_isCompact_volume_add_mulVec_le` is unavoidable in general. -/
theorem jordanBlock2_one_strict_volume_lt {K : Set (Fin 2 → ℝ)} (hKc : IsCompact K)
    (hKpos : 0 < volume K) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    ENNReal.ofReal J.dilateExpansion * volume K < volume (K + J.mulVecLin '' K) ∧
      J.dilateExpansion * volume.real K < volume.real (K + J.mulVecLin '' K) := by
  intro J; have hJ_dil : J.dilateExpansion = 4 := dilateExpansion_jordanBlock2_one
  have hsum_cpt : IsCompact (K + J.mulVecLin '' K) :=
    hKc.add (hKc.image (LinearMap.continuous_of_finiteDimensional _))
  suffices hreal : J.dilateExpansion * volume.real K < volume.real (K + J.mulVecLin '' K) by
    refine ⟨?_, hreal⟩
    rw [← ENNReal.ofReal_toReal hKc.measure_lt_top.ne, ← ENNReal.ofReal_toReal
      hsum_cpt.measure_lt_top.ne, ← ENNReal.ofReal_mul (by rw [hJ_dil]; norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
      (hJ_dil ▸ mul_nonneg (by norm_num) measureReal_nonneg) hreal)).mpr hreal
  by_contra hnot; push Not at hnot
  have hle : volume.real (K + J.mulVecLin '' K) ≤ 4 * volume.real K := by rwa [hJ_dil] at hnot
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he_symm (x y : ℝ) : e.symm (x, y) = ![x, y] := by ext i; fin_cases i <;> rfl
  have he_cont : Continuous e := (continuous_apply 0).prodMk (continuous_apply 1)
  let S : Set (ℝ × ℝ) := e '' K; let D : Set (ℝ × ℝ) := e '' (K + J.mulVecLin '' K)
  have hSc : IsCompact S := hKc.image he_cont; have hDc : IsCompact D := hsum_cpt.image he_cont
  have hvol (T : Set (Fin 2 → ℝ)) (hTc : IsCompact (e '' T)) : volume (e '' T) = volume T := by
    rw [← (MeasureTheory.volume_preserving_finTwoArrow ℝ).measure_preimage
      hTc.measurableSet.nullMeasurableSet, e.preimage_image]
  have hvolS : volume S = volume K := hvol K hSc
  have hvolD : volume D = volume (K + J.mulVecLin '' K) := hvol _ hDc
  have hS_pos : 0 < volume.real S := by
    rw [measureReal_def, hvolS]; exact ENNReal.toReal_pos hKpos.ne' hKc.measure_lt_top.ne
  have hle_SD : volume.real D ≤ 4 * volume.real S := by
    simpa [measureReal_def, hvolS, hvolD] using hle
  obtain ⟨R, hR⟩ := (hSc.union hDc).isBounded.subset_closedBall (0 : ℝ × ℝ)
  let B : ℝ := max R 1; have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub_box {T : Set (ℝ × ℝ)} (hT : T ⊆ S ∪ D) : T ⊆ Icc (-B) B ×ˢ Icc (-B) B := fun q hq ↦
    have hq' := mem_closedBall_zero_iff.mp (hR (hT hq))
    ⟨abs_le.mp ((le_max_left _ _).trans (hq'.trans (le_max_left R 1))),
      abs_le.mp ((le_max_right _ _).trans (hq'.trans (le_max_left R 1)))⟩
  let S_y (y : ℝ) : Set ℝ := {x | (x, y) ∈ S}; let D_y (v : ℝ) : Set ℝ := {u | (u, v) ∈ D}
  let p (y : ℝ) : ℝ := volume.real (S_y y); let q (v : ℝ) : ℝ := volume.real (D_y v)
  obtain ⟨hp_bdd, hp_supp, hp_int, hS_int⟩ :=
    prod_compact_slice_integral hSc hB (hsub_box subset_union_left)
  obtain ⟨hq_bdd, hq_supp, hq_int, hD_int⟩ :=
    prod_compact_slice_integral hDc hB (hsub_box subset_union_right)
  have hS_y_cpt (y : ℝ) : IsCompact (S_y y) := isCompact_Icc.of_isClosed_subset
    (hSc.isClosed.preimage (continuous_id.prodMk continuous_const))
    fun x hx ↦ (hsub_box subset_union_left hx).1
  have hD_y_fin (v : ℝ) : volume (D_y v) < ⊤ := (measure_mono (μ := volume) (s := D_y v)
    fun u hu ↦ (hsub_box subset_union_right hu).1).trans_lt measure_Icc_lt_top
  have he_iff (x y : ℝ) : (x, y) ∈ S ↔ ![x, y] ∈ K :=
    ⟨fun ⟨v, hv, hve⟩ ↦ (by rw [← e.symm_apply_apply v, hve, he_symm] : v = ![x, y]) ▸ hv,
      fun hv ↦ ⟨![x, y], hv, by rw [← he_symm, e.apply_symm_apply]⟩⟩
  have hD_add (x₁ y₁ x₂ y₂ : ℝ) (h1 : x₁ ∈ S_y y₁) (h2 : x₂ ∈ S_y y₂) :
      x₁ + x₂ + y₂ ∈ D_y (y₁ + y₂) := by
    have hJ2 : J.mulVecLin ![x₂, y₂] = ![x₂ + y₂, y₂] := by
      ext i; fin_cases i <;> simp [J, mulVec, dotProduct, Fin.sum_univ_two]
    refine ⟨![x₁ + x₂ + y₂, y₁ + y₂], ⟨![x₁, y₁], (he_iff x₁ y₁).mp h1, J.mulVecLin ![x₂, y₂],
      ⟨![x₂, y₂], (he_iff x₂ y₂).mp h2, rfl⟩,
      by rw [hJ2]; ext i; fin_cases i <;> simp [add_assoc]⟩, by rw [← he_symm, e.apply_symm_apply]⟩
  have hslice_add_real (y₁ y₂ : ℝ) (hp1 : 0 < p y₁) (hp2 : 0 < p y₂) :
      p y₁ + p y₂ ≤ q (y₁ + y₂) := by
    have hsub : y₂ +ᵥ (S_y y₁ + S_y y₂) ⊆ D_y (y₁ + y₂) := by
      rintro u ⟨w, ⟨x₁, h1, x₂, h2, rfl⟩, rfl⟩
      simpa [vadd_eq_add, add_comm, add_left_comm, add_assoc] using hD_add x₁ y₁ x₂ y₂ h1 h2
    have hto := ENNReal.toReal_mono (hD_y_fin (y₁ + y₂)).ne
      ((TauCeti.Real.volume_add_volume_le_of_isCompact
        (Set.ne_empty_iff_nonempty.mp fun h ↦ by simp [p, h] at hp1) (hS_y_cpt y₁)
        (Set.ne_empty_iff_nonempty.mp fun h ↦ by simp [p, h] at hp2) (hS_y_cpt y₂)).trans
          ((measure_vadd volume y₂ _).symm.trans_le (measure_mono hsub)))
    rwa [ENNReal.toReal_add (hS_y_cpt y₁).measure_lt_top.ne
      (hS_y_cpt y₂).measure_lt_top.ne] at hto
  have h2p_le_q (y : ℝ) : 2 * p y ≤ q (2 * y) := by
    by_cases hp0 : 0 < p y
    · simpa [two_mul] using hslice_add_real y y hp0 hp0
    · rw [le_antisymm (not_lt.mp hp0) (hp_bdd y).1, mul_zero]; exact (hq_bdd _).1
  have hae_q2 : ∀ᵐ y : ℝ, q (2 * y) = 2 * p y := by
    have hcomp : ∫ y : ℝ, q (2 * y) = (1 / 2 : ℝ) * ∫ v : ℝ, q v := by
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)] using
        MeasureTheory.Measure.integral_comp_mul_left q 2
    have hint_le : ∫ y, (q (2 * y) - 2 * p y) ≤ 0 := by
      rw [integral_sub (hq_int.comp_mul_left' (by norm_num)) (hp_int.const_mul 2),
        integral_const_mul, hcomp, ← hD_int, ← hS_int]; linarith
    have hnn : 0 ≤ fun y ↦ q (2 * y) - 2 * p y := fun y ↦ sub_nonneg.mpr (h2p_le_q y)
    filter_upwards [(MeasureTheory.integral_eq_zero_iff_of_nonneg hnn
      ((hq_int.comp_mul_left' (by norm_num)).sub (hp_int.const_mul 2))).mp
        (le_antisymm hint_le (integral_nonneg hnn))] with y hy; exact sub_eq_zero.mp hy
  let φ (t : ℝ) : ℝ := volume.real {y : ℝ | t ≤ p y}
  let ψ₁ (u : ℝ) : ℝ := volume.real {v : ℝ | u ≤ q v}; let ψ (t : ℝ) : ℝ := ψ₁ (2 * t)
  obtain ⟨hp_sub, _, hφ_int, hS_layer0⟩ :=
    slice_layercake_on_Ioi hB one_pos hp_bdd hp_supp hp_int
  obtain ⟨hq_sub, hq_fin, hψ_int, hD_layer0⟩ :=
    slice_layercake_on_Ioi hB (by norm_num : (0 : ℝ) < 2) hq_bdd hq_supp hq_int
  have hS_layer : volume.real S = ∫ t in Ioi 0, φ t := by
    simpa [φ, one_mul] using hS_int.trans hS_layer0
  have hφ_int' : IntegrableOn φ (Ioi 0) volume := by simpa [one_mul] using hφ_int
  have hψ_layer : ∫ t in Ioi 0, ψ t = (1 / 2 : ℝ) * volume.real D := by
    simpa [ψ, mul_zero, smul_eq_mul, hD_int.trans hD_layer0] using
      MeasureTheory.integral_comp_mul_left_Ioi ψ₁ 0 (by norm_num : (0 : ℝ) < 2)
  have hsum_slice (t : ℝ) (ht0 : 0 < t) :
      {y : ℝ | t ≤ p y} + {y : ℝ | t ≤ p y} ⊆ {v : ℝ | 2 * t ≤ q v} := fun v ⟨y₁, h1, y₂, h2, h⟩ ↦
    h ▸ (by linarith [show t ≤ p y₁ from h1, show t ≤ p y₂ from h2] : 2 * t ≤ p y₁ + p y₂).trans
      (hslice_add_real y₁ y₂ (lt_of_lt_of_le ht0 h1) (lt_of_lt_of_le ht0 h2))
  have h2φ_le_ψ : ∀ t ∈ Ioi 0, 2 * φ t ≤ ψ t := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht; let U := {y : ℝ | t ≤ p y}
    by_cases hUne : U.Nonempty
    · have hU_cpt : IsCompact U :=
        isCompact_Icc.of_isClosed_subset (isClosed_slice_ge hSc t) (hp_sub t ht)
      have hto := ENNReal.toReal_mono (hq_fin (2 * t) (mem_Ioi.mpr (by linarith))).ne
        ((TauCeti.Real.volume_add_volume_le_of_isCompact hUne hU_cpt hUne hU_cpt).trans
          (measure_mono (hsum_slice t ht0)))
      rwa [ENNReal.toReal_add hU_cpt.measure_lt_top.ne hU_cpt.measure_lt_top.ne, ← two_mul] at hto
    · rw [Set.not_nonempty_iff_eq_empty] at hUne
      change 2 * volume.real U ≤ ψ t; rw [hUne, measureReal_empty, mul_zero]
      exact measureReal_nonneg
  have hae_psi : ∀ᵐ t ∂volume.restrict (Ioi 0), ψ t = 2 * φ t := by
    have hnn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ ψ t - 2 * φ t :=
      (ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun t ht ↦ sub_nonneg.mpr (h2φ_le_ψ t ht))
    have hint0 := le_antisymm (by
      rw [integral_sub hψ_int (hφ_int'.const_mul 2), integral_const_mul, hψ_layer, ← hS_layer]
      linarith) (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ sub_nonneg.mpr (h2φ_le_ψ t ht))
    filter_upwards [(MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae hnn
      (hψ_int.sub (hφ_int'.const_mul 2))).mp hint0] with t ht; exact sub_eq_zero.mp ht
  have hfreq_pos : ∃ᵐ t ∂volume.restrict (Ioi 0), 0 < φ t := by
    by_contra hnot
    have hae0 : ∀ᵐ t ∂volume.restrict (Ioi 0), φ t = 0 := by
      filter_upwards [Filter.not_frequently.mp hnot] with t ht
      exact le_antisymm (not_lt.mp ht) measureReal_nonneg
    linarith [hS_layer, integral_eq_zero_of_ae hae0]
  obtain ⟨s, hs_pos_phi, hs_psi, hs_Ioi⟩ :=
    (hfreq_pos.and_eventually (hae_psi.and (ae_restrict_mem measurableSet_Ioi))).exists
  have hs_pos : 0 < s := mem_Ioi.mp hs_Ioi; let U_s := {y : ℝ | s ≤ p y}
  have hUs_cpt : IsCompact U_s :=
    isCompact_Icc.of_isClosed_subset (isClosed_slice_ge hSc s) (hp_sub s hs_Ioi)
  have hUs_pos : 0 < volume U_s :=
    (ENNReal.ofReal_pos.mpr hs_pos_phi).trans_eq (ENNReal.ofReal_toReal hUs_cpt.measure_lt_top.ne)
  have hUs_vol_le : volume (U_s + U_s) ≤ 2 * volume U_s := by
    calc volume (U_s + U_s) ≤ volume {v : ℝ | 2 * s ≤ q v} := measure_mono (hsum_slice s hs_pos)
      _ = ENNReal.ofReal (ψ s) :=
          (ENNReal.ofReal_toReal (hq_fin (2 * s) (mem_Ioi.mpr (by linarith))).ne).symm
      _ = 2 * volume U_s := by
          rw [hs_psi, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
            show φ s = volume.real U_s from rfl, measureReal_def,
            ENNReal.ofReal_toReal hUs_cpt.measure_lt_top.ne]
  obtain ⟨a, b, hab, hIab, _⟩ := exists_interval_of_volume_add_self_le hUs_cpt hUs_pos hUs_vol_le
  refine no_discrete_double_mid_ineq hs_pos hab hp_bdd fun h hh_pos hh_lt ↦ ?_
  let Bad0 : Set ℝ := {y : ℝ | q (2 * y) ≠ 2 * p y}
  have hBad0 : volume Bad0 = 0 := ae_iff.mp (by filter_upwards [hae_q2] with y hy; simpa using hy)
  have hIcc_vol0 (c : ℝ) : volume (c +ᵥ Bad0) = 0 := by rw [measure_vadd, hBad0]
  have hae_good : ∀ᵐ y ∂volume.restrict (Icc (a + h) (b - h)),
      y ∉ Bad0 ∧ y ∉ h +ᵥ Bad0 ∧ y ∉ (-h) +ᵥ Bad0 := ae_restrict_of_ae
    ((ae_iff.mpr (by simpa [Bad0] using hBad0)).and ((ae_iff.mpr (by simpa using hIcc_vol0 h)).and
      (ae_iff.mpr (by simpa using hIcc_vol0 (-h)))))
  have hslice_interval (z : ℝ) (hz : z ∈ Icc a b) (hqz : q (2 * z) = 2 * p z) :
      ∃ u v : ℝ, u < v ∧ Icc u v ⊆ S_y z ∧ v - u = p z ∧ s ≤ v - u := by
    have hz_ge : s ≤ p z := hIab hz
    have hpos : 0 < volume (S_y z) := (ENNReal.ofReal_pos.mpr
      (lt_of_lt_of_le hs_pos hz_ge)).trans_eq
        (ENNReal.ofReal_toReal (hS_y_cpt z).measure_lt_top.ne)
    have hle_z : volume (S_y z + S_y z) ≤ 2 * volume (S_y z) := by
      have hsub : z +ᵥ (S_y z + S_y z) ⊆ D_y (2 * z) := by
        rintro w ⟨w', ⟨x₁, h1, x₂, h2, rfl⟩, rfl⟩
        simpa [vadd_eq_add, two_mul, add_comm, add_left_comm, add_assoc] using
          hD_add x₁ z x₂ z h1 h2
      calc volume (S_y z + S_y z)
          = volume (z +ᵥ (S_y z + S_y z)) := (measure_vadd volume z _).symm
        _ ≤ volume (D_y (2 * z)) := measure_mono hsub
        _ = ENNReal.ofReal (q (2 * z)) := (ENNReal.ofReal_toReal (hD_y_fin (2 * z)).ne).symm
        _ = 2 * volume (S_y z) := by
            rw [hqz, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
              show p z = volume.real (S_y z) from rfl, measureReal_def,
              ENNReal.ofReal_toReal (hS_y_cpt z).measure_lt_top.ne]
    obtain ⟨u, v, huv, hI, hlen⟩ := exists_interval_of_volume_add_self_le (hS_y_cpt z) hpos hle_z
    exact ⟨u, v, huv, hI, hlen, hlen.symm ▸ hz_ge⟩
  refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_good] with y hy hyIcc
  obtain ⟨hy0, hy_sub, hy_add⟩ := hy hyIcc
  have hq_m : q (2 * (y - h)) = 2 * p (y - h) :=
    not_ne_iff.mp fun hm ↦ hy_sub ⟨y - h, hm, by simp [vadd_eq_add]⟩
  have hq_p : q (2 * (y + h)) = 2 * p (y + h) :=
    not_ne_iff.mp fun hp ↦ hy_add ⟨y + h, hp, by simp [vadd_eq_add]⟩
  obtain ⟨u₁, v₁, huv₁, hI₁, _, _⟩ :=
    hslice_interval (y - h) ⟨by linarith [hyIcc.1], by linarith [hyIcc.2]⟩ hq_m
  obtain ⟨u₂, v₂, huv₂, hI₂, _, _⟩ :=
    hslice_interval (y + h) ⟨by linarith [hyIcc.1], by linarith [hyIcc.2]⟩ hq_p
  have h2h_lt : 2 * h < (v₁ - u₁) + (v₂ - u₂) := by
    have : h < s := hh_lt.trans_le (min_le_left _ _); linarith
  have hIcc_sum (z : ℝ) (hz : z ∈ Icc (u₁ + u₂) (v₁ + v₂)) : z ∈ S_y (y - h) + S_y (y + h) := by
    let x₁ := min v₁ (z - u₂)
    refine ⟨x₁, hI₁ ⟨le_min huv₁.le (by linarith [hz.1]), min_le_left _ _⟩, z - x₁, hI₂ ?_,
      by ring⟩
    rcases le_total v₁ (z - u₂) with hle' | hle'
    · simp only [x₁, min_eq_left hle']; exact ⟨by linarith, by linarith [hz.2]⟩
    · simp only [x₁, min_eq_right hle']; exact ⟨by linarith, by linarith [huv₂]⟩
  have hbig_sub : Icc (u₁ + u₂ + (y - h)) (v₁ + v₂ + (y + h)) ⊆ D_y (2 * y) := fun z hz ↦ by
    rcases le_total z (v₁ + v₂ + (y - h)) with hzl | hzr
    · obtain ⟨x₁, hx₁, x₂, hx₂, _⟩ := hIcc_sum (z - (y - h)) ⟨by linarith [hz.1], by linarith⟩
      simpa [show x₂ + x₁ + (y - h) = z by linarith, show (y + h) + (y - h) = 2 * y by ring] using
        hD_add x₂ (y + h) x₁ (y - h) hx₂ hx₁
    · obtain ⟨x₁, hx₁, x₂, hx₂, _⟩ :=
        hIcc_sum (z - (y + h)) ⟨by linarith [hz.1, h2h_lt], by linarith [hz.2]⟩
      simpa [show x₁ + x₂ + (y + h) = z by linarith, show (y - h) + (y + h) = 2 * y by ring] using
        hD_add x₁ (y - h) x₂ (y + h) hx₁ hx₂
  have hvol_le := ENNReal.toReal_mono (hD_y_fin (2 * y)).ne (measure_mono hbig_sub)
  rw [← measureReal_def, Real.volume_real_Icc_of_le (by linarith [huv₁, huv₂, hh_pos])] at hvol_le
  have hq_y : q (2 * y) = 2 * p y := not_ne_iff.mp hy0
  change (v₁ + v₂ + (y + h)) - (u₁ + u₂ + (y - h)) ≤ q (2 * y) at hvol_le; linarith

end Matrix
