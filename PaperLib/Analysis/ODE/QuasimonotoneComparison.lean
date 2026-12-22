/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.ODE.Gronwall

/-!
# Metzler Matrices and Kamke–Ważewski–Lakshmikantham Quasimonotone ODE Comparison

This module develops `2 × 2` Metzler–Hurwitz inverse positivity (`M`-matrix monotonicity of `-M`)
extending `Matrix.IsMetzler` (`PaperLib.LinearAlgebra.Matrix.Metzler`), quasimonotone
nondecreasing vector fields on `ι → ℝ`, and the Kamke–Ważewski–Lakshmikantham componentwise
comparison and box invariance theorems for finite-dimensional systems of differential inequalities
on compact intervals `[a, b]`:

1. **Principal submatrices and `2 × 2` Metzler–Hurwitz inverse positivity** (`namespace Matrix`):
   principal submatrix closure `Matrix.isMetzler_submatrix`; the `2 × 2` characterization
   `Matrix.isMetzler_fin_two_iff`; the entrywise `2 × 2` Metzler–Hurwitz stability criterion
   `Matrix.IsMetzler.isHurwitzStable_fin_two_iff`
   (`M 0 0 < 0 ∧ M 1 1 < 0 ∧ M 0 1 * M 1 0 < M 0 0 * M 1 1`); entrywise nonnegativity of `-M⁻¹`
   (`Matrix.IsMetzler.neg_inv_nonneg_fin_two`); and inverse monotonicity
   (`Matrix.IsMetzler.le_of_mulVec_le_fin_two`, `Matrix.IsMetzler.nonneg_of_mulVec_nonpos_fin_two`).
2. **Quasimonotone nondecreasing vector fields** (`namespace ODE`):
   `ODE.IsQuasimonotoneNondecreasingOn`, domain monotonicity, closure under addition, constants,
   and nonnegative scaling, the equivalence between quasimonotonicity of affine maps
   `w ↦ M *ᵥ w + b` and `M.IsMetzler` (`Matrix.IsMetzler.isQuasimonotoneNondecreasingOn_mulVec_add`,
   `ODE.isQuasimonotoneNondecreasingOn_mulVec_add_iff`), and quasimonotonicity of state-dependent
   Metzler systems `w ↦ M w *ᵥ w + b w` on the nonnegative orthant
   (`ODE.isQuasimonotoneNondecreasingOn_param_mulVec_add`).
3. **Kamke–Ważewski–Lakshmikantham quasimonotone and Metzler ODE comparison** (`namespace ODE`):
   right-hand derivative of the positive part `s ↦ max (d s) 0`
   (`ODE.hasDerivWithinAt_max_zero_Ici`), componentwise comparison `v t ≤ ρ t` on `[a, b]` for
   quasimonotone upper-Lipschitz systems (`ODE.quasimonotone_comparison_le_of_le`),
   barrier-localized comparison via compact first-exit continuation
   (`ODE.quasimonotone_comparison_le_of_lt_barrier`), linear/affine Metzler comparison with and
   without a strict barrier (`ODE.metzler_comparison_le_of_le`,
   `ODE.metzler_comparison_le_of_lt_barrier`), forward box invariance `[0, ρf]` for nonautonomous
   Metzler systems (`ODE.metzler_box_invariant_of_le`), and coupled positive/sharpness witnesses on
   `Fin 2` (`ODE.exists_metzler_comparison_witness`,
   `ODE.exists_nonMetzler_comparison_counterexample`).

## Main declarations

* `Matrix.isMetzler_submatrix`, `Matrix.isMetzler_fin_two_iff`,
  `Matrix.IsMetzler.isHurwitzStable_fin_two_iff`, `Matrix.IsMetzler.neg_inv_nonneg_fin_two`,
  `Matrix.IsMetzler.le_of_mulVec_le_fin_two`, `Matrix.IsMetzler.nonneg_of_mulVec_nonpos_fin_two`,
  `Matrix.IsMetzler.isQuasimonotoneNondecreasingOn_mulVec_add`.
* `ODE.IsQuasimonotoneNondecreasingOn`, `ODE.isQuasimonotoneNondecreasingOn_def`,
  `ODE.isQuasimonotoneNondecreasingOn_iff`, `ODE.IsQuasimonotoneNondecreasingOn.mono`,
  `ODE.IsQuasimonotoneNondecreasingOn.add`, `ODE.isQuasimonotoneNondecreasingOn_const`,
  `ODE.IsQuasimonotoneNondecreasingOn.smul`, `ODE.isQuasimonotoneNondecreasingOn_mulVec_add_iff`,
  `ODE.isQuasimonotoneNondecreasingOn_param_mulVec_add`.
* `ODE.hasDerivWithinAt_max_zero_Ici`, `ODE.quasimonotone_comparison_le_of_le`,
  `ODE.quasimonotone_comparison_le_of_lt_barrier`, `ODE.metzler_comparison_le_of_le`,
  `ODE.metzler_comparison_le_of_lt_barrier`, `ODE.metzler_box_invariant_of_le`,
  `ODE.exists_metzler_comparison_witness`, `ODE.exists_nonMetzler_comparison_counterexample`.

## References

* Luis Pabon, Johannes Köhler, Revant Kasichainula, Marco Pavone, *Full-Order Safety for
  Nonlinear Reduced-Order MPC*, arXiv:2610.19250 (2026) (source licensed under CC BY 4.0).
-/

open Filter Matrix Set
open scoped Topology

/-! ### 1. Principal Submatrices and `2 × 2` Metzler–Hurwitz Theory -/

namespace Matrix

/-- Every principal submatrix of a Metzler matrix along an injective index map is Metzler. -/
public theorem isMetzler_submatrix {ι κ R : Type*} [Zero R] [LE R] {M : Matrix ι ι R}
    (hM : M.IsMetzler) {e : κ → ι} (he : Function.Injective e) :
    (M.submatrix e e).IsMetzler :=
  fun i j hij ↦ hM (e i) (e j) (he.ne hij)

/-- A `2 × 2` matrix `M` is Metzler if and only if its two off-diagonal entries `M 0 1` and
`M 1 0` are nonnegative. -/
public theorem isMetzler_fin_two_iff {R : Type*} [Zero R] [LE R] {M : Matrix (Fin 2) (Fin 2) R} :
    M.IsMetzler ↔ 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 1 0 (by decide)⟩
  · rintro ⟨h01, h10⟩ i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h10
    · exact absurd rfl hij

/-- **`2 × 2` Metzler–Hurwitz stability criterion**: a `2 × 2` real Metzler matrix `M` is Hurwitz
stable if and only if both diagonal entries are strictly negative (`M 0 0 < 0` and `M 1 1 < 0`)
and `M 0 1 * M 1 0 < M 0 0 * M 1 1`. -/
public theorem IsMetzler.isHurwitzStable_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsMetzler) :
    M.IsHurwitzStable ↔ M 0 0 < 0 ∧ M 1 1 < 0 ∧ M 0 1 * M 1 0 < M 0 0 * M 1 1 := by
  obtain ⟨h01, h10⟩ := isMetzler_fin_two_iff.mp hM
  have hprod : 0 ≤ M 0 1 * M 1 0 := mul_nonneg h01 h10
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  constructor
  · rintro ⟨htr, hdet⟩
    have hmul : M 0 1 * M 1 0 < M 0 0 * M 1 1 := by linarith
    have h00 : M 0 0 < 0 := by
      by_contra h
      have h' : 0 ≤ M 0 0 := not_lt.mp h
      have h11 : M 1 1 < 0 := by linarith
      nlinarith
    have h11 : M 1 1 < 0 := by
      by_contra h
      have h' : 0 ≤ M 1 1 := not_lt.mp h
      nlinarith
    exact ⟨h00, h11, hmul⟩
  · rintro ⟨h00, h11, hmul⟩
    exact ⟨by linarith, by linarith⟩

/-- **Inverse nonnegativity of `-M` for `2 × 2` Metzler–Hurwitz matrices**: if
`M : Matrix (Fin 2) (Fin 2) ℝ` is Metzler and Hurwitz stable, then every entry of `-M⁻¹` is
nonnegative (`-M` is a nonsingular `M`-matrix). -/
public theorem IsMetzler.neg_inv_nonneg_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsMetzler)
    (hH : M.IsHurwitzStable) (i j : Fin 2) : 0 ≤ (-M⁻¹) i j := by
  obtain ⟨h01, h10⟩ := isMetzler_fin_two_iff.mp hM
  obtain ⟨h00, h11, _⟩ := hM.isHurwitzStable_fin_two_iff.mp hH
  have hdet : 0 < M.det := ((Matrix.isHurwitzStable_fin_two_iff M).mp hH).2
  have hd_inv : 0 < M.det⁻¹ := inv_pos.mpr hdet
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [Ring.inverse_eq_inv'] <;> nlinarith

/-- **Inverse monotonicity for `2 × 2` Metzler–Hurwitz matrices**: if
`M : Matrix (Fin 2) (Fin 2) ℝ` is Metzler and Hurwitz stable, then `M *ᵥ w ≤ M *ᵥ v` implies
`v ≤ w`. -/
public theorem IsMetzler.le_of_mulVec_le_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsMetzler)
    (hH : M.IsHurwitzStable) {v w : Fin 2 → ℝ} (h : M *ᵥ w ≤ M *ᵥ v) : v ≤ w := by
  have hsub : 0 ≤ M *ᵥ v - M *ᵥ w := fun i ↦ sub_nonneg.mpr (h i)
  have hvw : w - v = (-M⁻¹) *ᵥ (M *ᵥ v - M *ᵥ w) := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hH.isUnit_det, Matrix.one_mulVec, Matrix.one_mulVec, neg_sub]
  intro i
  rw [← sub_nonneg]
  have hi := congrFun hvw i
  rw [Pi.sub_apply] at hi
  rw [hi, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM.neg_inv_nonneg_fin_two hH i j) (hsub j)

/-- For a `2 × 2` Metzler–Hurwitz matrix `M`, `M *ᵥ w ≤ 0` implies `0 ≤ w`. -/
public theorem IsMetzler.nonneg_of_mulVec_nonpos_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsMetzler) (hH : M.IsHurwitzStable) {w : Fin 2 → ℝ} (h : M *ᵥ w ≤ 0) : 0 ≤ w :=
  hM.le_of_mulVec_le_fin_two hH (by simpa only [Matrix.mulVec_zero] using h)

end Matrix

/-! ### 2. Quasimonotone Nondecreasing Vector Fields -/

namespace ODE

/-- A vector field `G : (ι → ℝ) → (ι → ℝ)` is **quasimonotone nondecreasing** (in the sense of
Kamke and Ważewski) on a subset `S ⊆ (ι → ℝ)` if whenever `w, w' ∈ S` satisfy `w ≤ w'` and
`w i = w' i` at coordinate `i`, we have `G w i ≤ G w' i`. -/
@[expose] public def IsQuasimonotoneNondecreasingOn {ι : Type*} (S : Set (ι → ℝ))
    (G : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ ⦃w w'⦄, w ∈ S → w' ∈ S → w ≤ w' → ∀ i, w i = w' i → G w i ≤ G w' i

/-- Definitional equality for `ODE.IsQuasimonotoneNondecreasingOn`. -/
public theorem isQuasimonotoneNondecreasingOn_def {ι : Type*} (S : Set (ι → ℝ))
    (G : (ι → ℝ) → (ι → ℝ)) :
    IsQuasimonotoneNondecreasingOn S G =
      (∀ ⦃w w'⦄, w ∈ S → w' ∈ S → w ≤ w' → ∀ i, w i = w' i → G w i ≤ G w' i) := rfl

/-- Characterization of `ODE.IsQuasimonotoneNondecreasingOn`. -/
public theorem isQuasimonotoneNondecreasingOn_iff {ι : Type*} {S : Set (ι → ℝ)}
    {G : (ι → ℝ) → (ι → ℝ)} :
    IsQuasimonotoneNondecreasingOn S G ↔
      ∀ ⦃w w'⦄, w ∈ S → w' ∈ S → w ≤ w' → ∀ i, w i = w' i → G w i ≤ G w' i := Iff.rfl

/-- Quasimonotonicity is preserved under restricting to a smaller domain `S₁ ⊆ S₂`. -/
public theorem IsQuasimonotoneNondecreasingOn.mono {ι : Type*} {S₁ S₂ : Set (ι → ℝ)}
    {G : (ι → ℝ) → (ι → ℝ)} (hG : IsQuasimonotoneNondecreasingOn S₂ G) (hS : S₁ ⊆ S₂) :
    IsQuasimonotoneNondecreasingOn S₁ G :=
  fun _ _ hw hw' hle i hwi ↦ hG (hS hw) (hS hw') hle i hwi

/-- The pointwise sum of two quasimonotone nondecreasing vector fields on `S` is quasimonotone
nondecreasing on `S`. -/
public theorem IsQuasimonotoneNondecreasingOn.add {ι : Type*} {S : Set (ι → ℝ)}
    {G₁ G₂ : (ι → ℝ) → (ι → ℝ)} (h₁ : IsQuasimonotoneNondecreasingOn S G₁)
    (h₂ : IsQuasimonotoneNondecreasingOn S G₂) :
    IsQuasimonotoneNondecreasingOn S (fun w ↦ G₁ w + G₂ w) :=
  fun _ _ hw hw' hle i hwi ↦ add_le_add (h₁ hw hw' hle i hwi) (h₂ hw hw' hle i hwi)

/-- Every constant vector field `w ↦ b` is quasimonotone nondecreasing on any set `S`. -/
public theorem isQuasimonotoneNondecreasingOn_const {ι : Type*} (S : Set (ι → ℝ)) (b : ι → ℝ) :
    IsQuasimonotoneNondecreasingOn S (fun _ ↦ b) :=
  fun _ _ _ _ _ _ _ ↦ le_rfl

/-- Scaling a quasimonotone nondecreasing vector field by a nonnegative constant `0 ≤ c`
preserves quasimonotonicity. -/
public theorem IsQuasimonotoneNondecreasingOn.smul {ι : Type*} {S : Set (ι → ℝ)} {c : ℝ}
    (hc : 0 ≤ c) {G : (ι → ℝ) → (ι → ℝ)} (hG : IsQuasimonotoneNondecreasingOn S G) :
    IsQuasimonotoneNondecreasingOn S (fun w ↦ c • G w) :=
  fun _ _ hw hw' hle i hwi ↦ mul_le_mul_of_nonneg_left (hG hw hw' hle i hwi) hc

end ODE

namespace Matrix

/-- For any Metzler matrix `M`, the affine vector field `w ↦ M *ᵥ w + b` is quasimonotone
nondecreasing on every domain `S ⊆ (ι → ℝ)`. -/
public theorem IsMetzler.isQuasimonotoneNondecreasingOn_mulVec_add {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsMetzler) (S : Set (ι → ℝ)) (b : ι → ℝ) :
    ODE.IsQuasimonotoneNondecreasingOn S (fun w ↦ M *ᵥ w + b) := by
  intro w w' _ _ hle i hwi
  simp only [Pi.add_apply, add_le_add_iff_right, Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [hwi]
  · exact mul_le_mul_of_nonneg_left (hle j) (hM i j hij)

end Matrix

namespace ODE

/-- An affine vector field `w ↦ M *ᵥ w + b` is quasimonotone nondecreasing on the whole space
`Set.univ` if and only if `M` is a Metzler matrix. -/
public theorem isQuasimonotoneNondecreasingOn_mulVec_add_iff {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {b : ι → ℝ} :
    IsQuasimonotoneNondecreasingOn Set.univ (fun w ↦ M *ᵥ w + b) ↔ M.IsMetzler := by
  classical
  refine ⟨fun h i j hij ↦ ?_, fun hM ↦ hM.isQuasimonotoneNondecreasingOn_mulVec_add Set.univ b⟩
  have hle : (0 : ι → ℝ) ≤ Pi.single j 1 := fun k ↦ by
    by_cases hkj : k = j <;> simp [hkj]
  have hwi : (0 : ι → ℝ) i = (Pi.single j (1 : ℝ) : ι → ℝ) i := by
    simp [Pi.single_eq_of_ne hij]
  have hcomp := h (Set.mem_univ 0) (Set.mem_univ (Pi.single j 1)) hle i hwi
  simpa only [Pi.add_apply, add_le_add_iff_right, Matrix.mulVec_zero, Pi.zero_apply,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using hcomp

/-- **Quasimonotonicity of state-dependent Metzler systems on nonnegative domains**: if `S` lies in
the nonnegative orthant (`∀ w ∈ S, 0 ≤ w`), `M w` is Metzler for every `w ∈ S`, and both `M w`
and `b w` are entrywise nondecreasing with respect to `w ∈ S`, then `w ↦ M w *ᵥ w + b w` is
quasimonotone nondecreasing on `S`. -/
public theorem isQuasimonotoneNondecreasingOn_param_mulVec_add {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} {M : (ι → ℝ) → Matrix ι ι ℝ} {b : (ι → ℝ) → (ι → ℝ)}
    (hS_nonneg : ∀ w ∈ S, 0 ≤ w) (hM_metz : ∀ w ∈ S, (M w).IsMetzler)
    (hM_mono : ∀ ⦃w w'⦄, w ∈ S → w' ∈ S → w ≤ w' → ∀ i j, M w i j ≤ M w' i j)
    (hb_mono : ∀ ⦃w w'⦄, w ∈ S → w' ∈ S → w ≤ w' → b w ≤ b w') :
    IsQuasimonotoneNondecreasingOn S (fun w ↦ M w *ᵥ w + b w) := by
  intro w w' hw hw' hle i hwi
  simp only [Pi.add_apply]
  refine add_le_add ?_ (hb_mono hw hw' hle i)
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hwj : 0 ≤ w j := hS_nonneg w hw j
  by_cases hij : i = j
  · subst hij
    rw [hwi]
    exact mul_le_mul_of_nonneg_right (hM_mono hw hw' hle i i) (hwi ▸ hwj)
  · calc
      M w i j * w j ≤ M w' i j * w j :=
        mul_le_mul_of_nonneg_right (hM_mono hw hw' hle i j) hwj
      _ ≤ M w' i j * w' j :=
        mul_le_mul_of_nonneg_left (hle j) (hM_metz w' hw' i j hij)

/-! ### 3. Kamke–Ważewski–Lakshmikantham Quasimonotone & Metzler Comparison Theorems -/

private lemma abs_max_zero_sub_max_zero_le (u v : ℝ) :
    |max u 0 - max v 0| ≤ |u - v| := by
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · simp [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg, abs_of_nonneg hv,
      abs_of_nonpos (sub_nonpos.mpr (hu.trans hv))]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, sub_zero, abs_of_nonneg hu,
      abs_of_nonneg (sub_nonneg.mpr (hv.trans hu))]
    linarith
  · simp [max_eq_left hu, max_eq_left hv]

/-- **Right derivative of the positive part `s ↦ max (d s) 0`**: if `d : ℝ → ℝ` has right
derivative `d'` at `t`, then `s ↦ max (d s) 0` has right derivative `0` when `d t < 0`, `d'` when
`0 < d t`, and `max d' 0` when `d t = 0`. -/
public theorem hasDerivWithinAt_max_zero_Ici {d : ℝ → ℝ} {d' t : ℝ}
    (hd : HasDerivWithinAt d d' (Set.Ici t) t) :
    HasDerivWithinAt (fun s ↦ max (d s) 0)
      (if d t < 0 then 0 else if 0 < d t then d' else max d' 0) (Set.Ici t) t := by
  split_ifs with hneg hpos
  · have hev : (fun s ↦ max (d s) 0) =ᶠ[𝓝[Set.Ici t] t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hd.continuousWithinAt.eventually (gt_mem_nhds hneg)] with s hs
      exact max_eq_right hs.le
    exact (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).congr_of_eventuallyEq hev
      (max_eq_right hneg.le)
  · have hev : (fun s ↦ max (d s) 0) =ᶠ[𝓝[Set.Ici t] t] d := by
      filter_upwards [hd.continuousWithinAt.eventually (lt_mem_nhds hpos)] with s hs
      exact max_eq_left hs.le
    exact hd.congr_of_eventuallyEq hev (max_eq_left hpos.le)
  · have hdt : d t = 0 := by linarith
    rw [hasDerivWithinAt_iff_tendsto]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
      (hasDerivWithinAt_iff_tendsto.mp hd)
    filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [Real.norm_eq_abs, smul_eq_mul, hdt, max_self, sub_zero]
    have hmul : (s - t) * max d' 0 = max ((s - t) * d') 0 := by
      rw [mul_max_of_nonneg d' 0 (sub_nonneg.mpr hs), mul_zero]
    rw [hmul]
    exact abs_max_zero_sub_max_zero_le (d s) ((s - t) * d')

/-- **Kamke–Ważewski–Lakshmikantham quasimonotone ODE comparison theorem on `[a, b]`**:
if `G t` is quasimonotone nondecreasing and upper `L`-Lipschitz in the `ℓ¹` sum on `S t` for each
`t ∈ [a, b)`, and `v, ρ : ℝ → (ι → ℝ)` are continuous on `[a, b]` with right derivatives `v' t`
and `ρ' t` on `[a, b)` satisfying `v t ∈ S t`, `ρ t ∈ S t`, `v t ⊔ ρ t ∈ S t`,
`v' t ≤ G t (v t)`, `G t (ρ t) ≤ ρ' t`, and `v a ≤ ρ a`, then `v t ≤ ρ t` for all `t ∈ [a, b]`. -/
public theorem quasimonotone_comparison_le_of_le {ι : Type*} [Fintype ι] {a b L : ℝ}
    {S : ℝ → Set (ι → ℝ)} {G : ℝ → (ι → ℝ) → (ι → ℝ)} {v ρ v' ρ' : ℝ → (ι → ℝ)}
    (hL : 0 ≤ L)
    (hv_cont : ∀ i, ContinuousOn (fun t ↦ v t i) (Set.Icc a b))
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Set.Icc a b))
    (hv_deriv : ∀ t ∈ Set.Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ v s i) (v' t i) (Set.Ici t) t)
    (hρ_deriv : ∀ t ∈ Set.Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ ρ s i) (ρ' t i) (Set.Ici t) t)
    (hv_mem : ∀ t ∈ Set.Ico a b, v t ∈ S t)
    (hρ_mem : ∀ t ∈ Set.Ico a b, ρ t ∈ S t)
    (hsup_mem : ∀ t ∈ Set.Ico a b, (fun i ↦ max (v t i) (ρ t i)) ∈ S t)
    (hG_qm : ∀ t ∈ Set.Ico a b, IsQuasimonotoneNondecreasingOn (S t) (G t))
    (hG_lip : ∀ t ∈ Set.Ico a b, ∀ ⦃w w'⦄, w ∈ S t → w' ∈ S t → w ≤ w' →
      ∀ i, G t w' i - G t w i ≤ L * ∑ j, (w' j - w j))
    (hv_le : ∀ t ∈ Set.Ico a b, ∀ i, v' t i ≤ G t (v t) i)
    (hρ_ge : ∀ t ∈ Set.Ico a b, ∀ i, G t (ρ t) i ≤ ρ' t i)
    (hinit : v a ≤ ρ a) :
    ∀ t ∈ Set.Icc a b, v t ≤ ρ t := by
  let f : ℝ → ℝ := fun t ↦ ∑ i : ι, max (v t i - ρ t i) 0
  let f' : ℝ → ℝ := fun t ↦ ∑ i : ι,
    if v t i - ρ t i < 0 then 0 else if 0 < v t i - ρ t i then v' t i - ρ' t i
    else max (v' t i - ρ' t i) 0
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    have hterm (i : ι) : ContinuousOn (fun t ↦ max (v t i - ρ t i) 0) (Set.Icc a b) :=
      continuous_max.comp_continuousOn (((hv_cont i).sub (hρ_cont i)).prodMk continuousOn_const)
    change ContinuousOn (fun t ↦ ∑ i : ι, max (v t i - ρ t i) 0) (Set.Icc a b)
    fun_prop
  have hf_deriv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt f (f' t) (Set.Ici t) t := fun t ht ↦
    HasDerivWithinAt.fun_sum fun i _ ↦
      hasDerivWithinAt_max_zero_Ici ((hv_deriv t ht i).fun_sub (hρ_deriv t ht i))
  have hf_nonneg : ∀ t, 0 ≤ f t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hf_a : f a ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ max_le (sub_nonpos.mpr (hinit i)) le_rfl
  have hf'_bound : ∀ t ∈ Set.Ico a b, f' t ≤ ((Fintype.card ι : ℝ) * L) * f t + 0 := by
    intro t ht
    have hsum_const : (∑ _i : ι, L * f t) = ((Fintype.card ι : ℝ) * L) * f t + 0 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, add_zero]
    rw [← hsum_const]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hLf : 0 ≤ L * f t := mul_nonneg hL (hf_nonneg t)
    split_ifs with hneg hpos
    · exact hLf
    · have hle_i : ρ t i ≤ v t i := sub_nonneg.mp (not_lt.mp hneg)
      let w : ι → ℝ := fun j ↦ max (v t j) (ρ t j)
      have hqm_i : G t (v t) i ≤ G t w i :=
        hG_qm t ht (hv_mem t ht) (hsup_mem t ht) (fun j ↦ le_max_left _ _) i
          (max_eq_left hle_i).symm
      have hlip_i : G t w i - G t (ρ t) i ≤ L * f t := by
        have hsum_eq : (∑ j : ι, (w j - ρ t j)) = f t :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp [w]
            rw [← max_sub_sub_right, sub_self]
        rw [← hsum_eq]
        exact hG_lip t ht (hρ_mem t ht) (hsup_mem t ht) (fun j ↦ le_max_right _ _) i
      linarith [hv_le t ht i, hρ_ge t ht i]
    · have hle_i : ρ t i ≤ v t i := sub_nonneg.mp (not_lt.mp hneg)
      let w : ι → ℝ := fun j ↦ max (v t j) (ρ t j)
      have hqm_i : G t (v t) i ≤ G t w i :=
        hG_qm t ht (hv_mem t ht) (hsup_mem t ht) (fun j ↦ le_max_left _ _) i
          (max_eq_left hle_i).symm
      have hlip_i : G t w i - G t (ρ t) i ≤ L * f t := by
        have hsum_eq : (∑ j : ι, (w j - ρ t j)) = f t :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp [w]
            rw [← max_sub_sub_right, sub_self]
        rw [← hsum_eq]
        exact hG_lip t ht (hρ_mem t ht) (hsup_mem t ht) (fun j ↦ le_max_right _ _) i
      exact max_le (by linarith [hv_le t ht i, hρ_ge t ht i]) hLf
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hf_cont
    (fun x hx _ hr ↦ (hf_deriv x hx).liminf_right_slope_le hr) hf_a hf'_bound
  intro t ht i
  have hft : f t ≤ 0 := by simpa only [gronwallBound_ε0_δ0] using hgron t ht
  have hi : max (v t i - ρ t i) 0 ≤ f t :=
    Finset.single_le_sum (fun j _ ↦ le_max_right (v t j - ρ t j) 0) (Finset.mem_univ i)
  exact sub_nonpos.mp ((le_max_left _ _).trans (hi.trans hft))

/-- **Barrier-localized Kamke–Ważewski–Lakshmikantham quasimonotone comparison theorem**:
if the upper comparison trajectory `ρ` remains strictly below a barrier `ρBar` on `[a, b]`
(`∀ t ∈ [a, b], ∀ i, ρ t i < ρBar i`), then the domain membership and differential inequality
hypotheses on `v` need only be verified while `v t ≤ ρBar`; compact first-exit continuation
forces `v t ≤ ρ t < ρBar` throughout `[a, b]`. -/
public theorem quasimonotone_comparison_le_of_lt_barrier {ι : Type*} [Fintype ι] {a b L : ℝ}
    {ρBar : ι → ℝ} {S : ℝ → Set (ι → ℝ)} {G : ℝ → (ι → ℝ) → (ι → ℝ)}
    {v ρ v' ρ' : ℝ → (ι → ℝ)} (hL : 0 ≤ L)
    (hv_cont : ∀ i, ContinuousOn (fun t ↦ v t i) (Set.Icc a b))
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Set.Icc a b))
    (hv_deriv : ∀ t ∈ Set.Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ v s i) (v' t i) (Set.Ici t) t)
    (hρ_deriv : ∀ t ∈ Set.Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ ρ s i) (ρ' t i) (Set.Ici t) t)
    (hv_mem : ∀ t ∈ Set.Ico a b, v t ≤ ρBar → v t ∈ S t)
    (hρ_mem : ∀ t ∈ Set.Ico a b, ρ t ∈ S t)
    (hsup_mem : ∀ t ∈ Set.Ico a b, v t ≤ ρBar → (fun i ↦ max (v t i) (ρ t i)) ∈ S t)
    (hG_qm : ∀ t ∈ Set.Ico a b, IsQuasimonotoneNondecreasingOn (S t) (G t))
    (hG_lip : ∀ t ∈ Set.Ico a b, ∀ ⦃w w'⦄, w ∈ S t → w' ∈ S t → w ≤ w' →
      ∀ i, G t w' i - G t w i ≤ L * ∑ j, (w' j - w j))
    (hv_le : ∀ t ∈ Set.Ico a b, v t ≤ ρBar → ∀ i, v' t i ≤ G t (v t) i)
    (hρ_ge : ∀ t ∈ Set.Ico a b, ∀ i, G t (ρ t) i ≤ ρ' t i)
    (hbar : ∀ t ∈ Set.Icc a b, ∀ i, ρ t i < ρBar i)
    (hinit : v a ≤ ρ a) :
    ∀ t ∈ Set.Icc a b, v t ≤ ρ t := by
  let B : Set ℝ := ⋃ i : ι, Set.Icc a b ∩ (fun t ↦ v t i) ⁻¹' Set.Ici (ρBar i)
  have hB_closed : IsClosed B :=
    isClosed_iUnion_of_finite fun i ↦
      (hv_cont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hB_sub : B ⊆ Set.Icc a b := Set.iUnion_subset fun _ ↦ Set.inter_subset_left
  have hB_compact : IsCompact B := isCompact_Icc.of_isClosed_subset hB_closed hB_sub
  have hv_bar : ∀ t ∈ Set.Icc a b, v t ≤ ρBar := by
    by_contra hnot
    simp only [Pi.le_def, not_forall, not_le] at hnot
    obtain ⟨t₀, ht₀, i₀, hi₀⟩ := hnot
    have hB_ne : B.Nonempty := ⟨t₀, Set.mem_iUnion.mpr ⟨i₀, ht₀, hi₀.le⟩⟩
    let tStar : ℝ := sInf B
    have htStar_mem : tStar ∈ B := hB_compact.sInf_mem hB_ne
    have htStar_Icc : tStar ∈ Set.Icc a b := hB_sub htStar_mem
    obtain ⟨iStar, _, hiStar⟩ := Set.mem_iUnion.mp htStar_mem
    have hsub_Icc : Set.Icc a tStar ⊆ Set.Icc a b := Set.Icc_subset_Icc_right htStar_Icc.2
    have hsub_Ico : Set.Ico a tStar ⊆ Set.Ico a b := Set.Ico_subset_Ico_right htStar_Icc.2
    have hbefore : ∀ t ∈ Set.Ico a tStar, v t ≤ ρBar := by
      intro t ht i
      by_contra hlt
      have htB : t ∈ B :=
        Set.mem_iUnion.mpr ⟨i, ⟨ht.1, ht.2.le.trans htStar_Icc.2⟩, (not_le.mp hlt).le⟩
      exact not_le_of_gt ht.2 (csInf_le hB_compact.bddBelow htB)
    have hcomp := quasimonotone_comparison_le_of_le hL
      (fun i ↦ (hv_cont i).mono hsub_Icc) (fun i ↦ (hρ_cont i).mono hsub_Icc)
      (fun t ht ↦ hv_deriv t (hsub_Ico ht)) (fun t ht ↦ hρ_deriv t (hsub_Ico ht))
      (fun t ht ↦ hv_mem t (hsub_Ico ht) (hbefore t ht))
      (fun t ht ↦ hρ_mem t (hsub_Ico ht))
      (fun t ht ↦ hsup_mem t (hsub_Ico ht) (hbefore t ht))
      (fun t ht ↦ hG_qm t (hsub_Ico ht))
      (fun t ht ↦ hG_lip t (hsub_Ico ht))
      (fun t ht ↦ hv_le t (hsub_Ico ht) (hbefore t ht))
      (fun t ht ↦ hρ_ge t (hsub_Ico ht)) hinit tStar ⟨htStar_Icc.1, le_rfl⟩
    exact not_lt_of_ge hiStar ((hcomp iStar).trans_lt (hbar tStar htStar_Icc iStar))
  exact quasimonotone_comparison_le_of_le hL hv_cont hρ_cont hv_deriv hρ_deriv
    (fun t ht ↦ hv_mem t ht (hv_bar t (Set.Ico_subset_Icc_self ht))) hρ_mem
    (fun t ht ↦ hsup_mem t ht (hv_bar t (Set.Ico_subset_Icc_self ht))) hG_qm hG_lip
    (fun t ht ↦ hv_le t ht (hv_bar t (Set.Ico_subset_Icc_self ht))) hρ_ge hinit

/-- **Linear/affine Metzler ODE comparison theorem on `[a, b]`**: if `M t` is Metzler and bounded
above entrywise by `K ≥ 0` on `[a, b)`, and `v, ρ : ℝ → (ι → ℝ)` are continuous on `[a, b]` with
right derivatives satisfying `v' t ≤ M t *ᵥ v t + bVec t` and `M t *ᵥ ρ t + bVec t ≤ ρ' t` on
`[a, b)` with `v a ≤ ρ a`, then `v t ≤ ρ t` for all `t ∈ [a, b]`. -/
public theorem metzler_comparison_le_of_le {ι : Type*} [Fintype ι] {a b K : ℝ}
    {M : ℝ → Matrix ι ι ℝ} {bVec v ρ v' ρ' : ℝ → (ι → ℝ)} (hK : 0 ≤ K)
    (hv_cont : ∀ i, ContinuousOn (fun t ↦ v t i) (Set.Icc a b))
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Set.Icc a b))
    (hv_deriv : ∀ t ∈ Set.Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ v s i) (v' t i) (Set.Ici t) t)
    (hρ_deriv : ∀ t ∈ Set.Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ ρ s i) (ρ' t i) (Set.Ici t) t)
    (hM_metz : ∀ t ∈ Set.Ico a b, (M t).IsMetzler)
    (hM_bdd : ∀ t ∈ Set.Ico a b, ∀ i j, M t i j ≤ K)
    (hv_le : ∀ t ∈ Set.Ico a b, v' t ≤ M t *ᵥ v t + bVec t)
    (hρ_ge : ∀ t ∈ Set.Ico a b, M t *ᵥ ρ t + bVec t ≤ ρ' t)
    (hinit : v a ≤ ρ a) :
    ∀ t ∈ Set.Icc a b, v t ≤ ρ t := by
  refine quasimonotone_comparison_le_of_le (S := fun _ ↦ Set.univ)
    (G := fun t w ↦ M t *ᵥ w + bVec t) hK hv_cont hρ_cont hv_deriv hρ_deriv
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun t ht ↦ (hM_metz t ht).isQuasimonotoneNondecreasingOn_mulVec_add Set.univ (bVec t))
    (fun t ht w w' _ _ hle i ↦ ?_) hv_le hρ_ge hinit
  simp only [Pi.add_apply, add_sub_add_right_eq_sub, Matrix.mulVec, dotProduct,
    ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hM_bdd t ht i j) (sub_nonneg.mpr (hle j))

/-- **Barrier-localized Metzler ODE comparison theorem on `[a, b]`**: if `ρ` remains strictly
below `ρBar` on `[a, b]` and `v' t ≤ M t *ᵥ v t + bVec t` holds whenever `v t ≤ ρBar`, then
`v a ≤ ρ a` implies `v t ≤ ρ t` for all `t ∈ [a, b]`. -/
public theorem metzler_comparison_le_of_lt_barrier {ι : Type*} [Fintype ι] {a b K : ℝ}
    {ρBar : ι → ℝ} {M : ℝ → Matrix ι ι ℝ} {bVec v ρ v' ρ' : ℝ → (ι → ℝ)} (hK : 0 ≤ K)
    (hv_cont : ∀ i, ContinuousOn (fun t ↦ v t i) (Set.Icc a b))
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Set.Icc a b))
    (hv_deriv : ∀ t ∈ Set.Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ v s i) (v' t i) (Set.Ici t) t)
    (hρ_deriv : ∀ t ∈ Set.Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ ρ s i) (ρ' t i) (Set.Ici t) t)
    (hM_metz : ∀ t ∈ Set.Ico a b, (M t).IsMetzler)
    (hM_bdd : ∀ t ∈ Set.Ico a b, ∀ i j, M t i j ≤ K)
    (hv_le : ∀ t ∈ Set.Ico a b, v t ≤ ρBar → v' t ≤ M t *ᵥ v t + bVec t)
    (hρ_ge : ∀ t ∈ Set.Ico a b, M t *ᵥ ρ t + bVec t ≤ ρ' t)
    (hbar : ∀ t ∈ Set.Icc a b, ∀ i, ρ t i < ρBar i)
    (hinit : v a ≤ ρ a) :
    ∀ t ∈ Set.Icc a b, v t ≤ ρ t := by
  refine quasimonotone_comparison_le_of_lt_barrier (S := fun _ ↦ Set.univ)
    (G := fun t w ↦ M t *ᵥ w + bVec t) hK hv_cont hρ_cont hv_deriv hρ_deriv
    (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ Set.mem_univ _)
    (fun t ht ↦ (hM_metz t ht).isQuasimonotoneNondecreasingOn_mulVec_add Set.univ (bVec t))
    (fun t ht w w' _ _ hle i ↦ ?_) hv_le hρ_ge hbar hinit
  simp only [Pi.add_apply, add_sub_add_right_eq_sub, Matrix.mulVec, dotProduct,
    ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hM_bdd t ht i j) (sub_nonneg.mpr (hle j))

/-- **Forward box invariance `[0, ρf]` for nonautonomous Metzler systems**: if `M t` is Metzler
with `|M t i j| ≤ K` and `M t i j ≤ MBar i j`, `0 ≤ bVec t ≤ bBar`, `MBar *ᵥ ρf + bBar ≤ 0`, and
`ρ' t = M t *ᵥ ρ t + bVec t` on `[a, b)` with `0 ≤ ρ a ≤ ρf`, then `0 ≤ ρ t ≤ ρf` for all
`t ∈ [a, b]`. -/
public theorem metzler_box_invariant_of_le {ι : Type*} [Fintype ι] {a b K : ℝ} {ρf : ι → ℝ}
    {M : ℝ → Matrix ι ι ℝ} {MBar : Matrix ι ι ℝ} {bVec ρ ρ' : ℝ → (ι → ℝ)} {bBar : ι → ℝ}
    (hK : 0 ≤ K)
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Set.Icc a b))
    (hρ_deriv : ∀ t ∈ Set.Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ ρ s i) (ρ' t i) (Set.Ici t) t)
    (hM_metz : ∀ t ∈ Set.Ico a b, (M t).IsMetzler)
    (hM_bdd : ∀ t ∈ Set.Ico a b, ∀ i j, |M t i j| ≤ K)
    (hM_le : ∀ t ∈ Set.Ico a b, ∀ i j, M t i j ≤ MBar i j)
    (hb_nonneg : ∀ t ∈ Set.Ico a b, 0 ≤ bVec t)
    (hb_le : ∀ t ∈ Set.Ico a b, bVec t ≤ bBar)
    (hρ_eq : ∀ t ∈ Set.Ico a b, ρ' t = M t *ᵥ ρ t + bVec t)
    (hinv : MBar *ᵥ ρf + bBar ≤ 0)
    (hinit_nonneg : 0 ≤ ρ a)
    (hinit_le : ρ a ≤ ρf) :
    ∀ t ∈ Set.Icc a b, 0 ≤ ρ t ∧ ρ t ≤ ρf := by
  have hM_upper : ∀ t ∈ Set.Ico a b, ∀ i j, M t i j ≤ K :=
    fun t ht i j ↦ (le_abs_self _).trans (hM_bdd t ht i j)
  have h_lower : ∀ t ∈ Set.Icc a b, 0 ≤ ρ t :=
    metzler_comparison_le_of_le (v := fun _ ↦ (0 : ι → ℝ)) (v' := fun _ ↦ (0 : ι → ℝ)) hK
      (fun _ ↦ continuousOn_const) hρ_cont
      (fun t _ _ ↦ hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)) hρ_deriv hM_metz hM_upper
      (fun t ht i ↦ by
        simpa only [Pi.add_apply, Matrix.mulVec_zero, Pi.zero_apply, zero_add] using
          hb_nonneg t ht i)
      (fun t ht ↦ (hρ_eq t ht).symm.le) hinit_nonneg
  have hρf_nonneg : 0 ≤ ρf := hinit_nonneg.trans hinit_le
  have h_upper : ∀ t ∈ Set.Icc a b, ρ t ≤ ρf :=
    metzler_comparison_le_of_le (v := ρ) (v' := ρ') (ρ := fun _ ↦ ρf)
      (ρ' := fun _ ↦ (0 : ι → ℝ)) hK
      hρ_cont (fun _ ↦ continuousOn_const) hρ_deriv
      (fun t _ i ↦ hasDerivWithinAt_const t (Set.Ici t) (ρf i)) hM_metz hM_upper
      (fun t ht ↦ (hρ_eq t ht).le)
      (fun t ht i ↦ by
        refine le_trans ?_ (hinv i)
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        exact add_le_add (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hM_le t ht i j) (hρf_nonneg j)) (hb_le t ht i))
      hinit_le
  exact fun t ht ↦ ⟨h_lower t ht, h_upper t ht⟩

/-! ### 4. Coupled Positive Witnesses and Non-Metzler Sharpness Counterexample -/

/-- **Non-vacuity witness for `2 × 2` Metzler–Hurwitz inverse positivity**: the genuinely coupled
`2 × 2` matrix `M = [[-2, 1], [1, -2]]` has strictly positive off-diagonal coupling, is both
Metzler and Hurwitz stable, and satisfies `0 ≤ (-M⁻¹) i j` for all `i, j` and
`0 ≤ (-M⁻¹) *ᵥ ![1, 1]`. -/
public theorem exists_metzler_comparison_witness :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      0 < M 0 1 ∧ 0 < M 1 0 ∧ M.IsMetzler ∧ M.IsHurwitzStable ∧
      (∀ i j, 0 ≤ (-M⁻¹) i j) ∧ 0 ≤ (-M⁻¹) *ᵥ ![1, 1] := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 1, -2]
  have hM_metz : M.IsMetzler := by
    rw [Matrix.isMetzler_fin_two_iff]
    norm_num [M]
  have hM_hurw : M.IsHurwitzStable := by
    rw [hM_metz.isHurwitzStable_fin_two_iff]
    norm_num [M]
  refine ⟨M, by norm_num [M], by norm_num [M], hM_metz, hM_hurw,
    hM_metz.neg_inv_nonneg_fin_two hM_hurw, ?_⟩
  have hle : M *ᵥ (-M⁻¹ *ᵥ ![1, 1]) ≤ 0 := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M hM_hurw.isUnit_det, Matrix.one_mulVec]
    intro i
    fin_cases i <;> norm_num
  exact hM_metz.nonneg_of_mulVec_nonpos_fin_two hM_hurw hle

/-- **Sharpness counterexample without the Metzler hypothesis**: for the non-Metzler `2 × 2`
matrix `M = [[0, -1], [0, 0]]` (`M 0 1 = -1 < 0`), the exact linear ODE solutions
`v t = ![1 - t, 1]` (`v' t = M *ᵥ v t`) and `ρ t = ![1 - 2 * t, 2]` (`ρ' t = M *ᵥ ρ t`) satisfy
`v 0 ≤ ρ 0` (`![1, 1] ≤ ![1, 2]`), yet `¬ (v 1 ≤ ρ 1)` (`v 1 0 = 0 > -1 = ρ 1 0`). Thus the
Metzler sign condition on off-diagonal couplings is indispensable for componentwise ODE
comparison. -/
public theorem exists_nonMetzler_comparison_counterexample :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (v ρ : ℝ → (Fin 2 → ℝ)),
      ¬ M.IsMetzler ∧
      (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun s ↦ v s i) ((M *ᵥ v t) i) t) ∧
      (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun s ↦ ρ s i) ((M *ᵥ ρ t) i) t) ∧
      v 0 ≤ ρ 0 ∧ ¬ (v 1 ≤ ρ 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 0, 0]
  let v : ℝ → (Fin 2 → ℝ) := fun t ↦ ![1 - t, 1]
  let ρ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![1 - 2 * t, 2]
  refine ⟨M, v, ρ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isMetzler_fin_two_iff]
    norm_num [M]
  · intro t i
    fin_cases i
    · change HasDerivAt (fun s ↦ v s 0) ((M *ᵥ v t) 0) t
      have hmv : (M *ᵥ v t) 0 = -1 := by
        simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmv]
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
      · ext s; simp [v]
      · ring
    · change HasDerivAt (fun s ↦ v s 1) ((M *ᵥ v t) 1) t
      have hmv : (M *ᵥ v t) 1 = 0 := by
        simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmv]
      exact hasDerivAt_const t (1 : ℝ)
  · intro t i
    fin_cases i
    · change HasDerivAt (fun s ↦ ρ s 0) ((M *ᵥ ρ t) 0) t
      have hmv : (M *ᵥ ρ t) 0 = -2 := by
        simp [M, ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmv]
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2) using 1
      · ext s; simp [ρ]
      · ring
    · change HasDerivAt (fun s ↦ ρ s 1) ((M *ᵥ ρ t) 1) t
      have hmv : (M *ᵥ ρ t) 1 = 0 := by
        simp [M, ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmv]
      exact hasDerivAt_const t (2 : ℝ)
  · intro i
    fin_cases i <;> norm_num [v, ρ]
  · intro hle
    have h0 := hle 0
    norm_num [v, ρ] at h0

end ODE
