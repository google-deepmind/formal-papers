module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Positivity

/-!
# Scalar Product Integration on Real Intervals

Riemann–Stieltjes-style interval-function product integration
$\prod_{(a, b]} (1 + \alpha(\mathrm{d}u))$ defined via `IntervalSubdivision` mesh convergence,
together with uniqueness, zero/degenerate evaluations, interval multiplicativity for functions
dominated by right-continuous monotone variation (including locally finite measures, Stieltjes
functions, and `SignedMeasure`), exponential evaluation for continuous monotone integrators, exact
finite-atomic product evaluation for measures and signed measures supported on finite sets, and
jump-separation witnesses.

## Main definitions

- `PaperLib.MeasureTheory.partitionProd`: finite subdivision product
  `∏ i : Fin P.n, (1 + α (P.pts i.castSucc) (P.pts i.succ))`.
- `PaperLib.MeasureTheory.HasProductIntegral`, `PaperLib.MeasureTheory.productIntegral`:
  mesh-limit predicate and totalized product integral on `[a, b]` (defaulting to `1` on
  empty/inverted intervals `b < a`).

## Main results

- `PaperLib.MeasureTheory.HasProductIntegral.unique`,
  `PaperLib.MeasureTheory.HasProductIntegral.productIntegral_eq`,
  `PaperLib.MeasureTheory.productIntegral_self`, `PaperLib.MeasureTheory.productIntegral_of_gt`,
  `PaperLib.MeasureTheory.productIntegral_zero`, `PaperLib.MeasureTheory.productIntegral_congr`:
  uniqueness and basic algebraic/boundary API.
- `PaperLib.MeasureTheory.HasProductIntegral.mul_of_le_rightContinuous`,
  `PaperLib.MeasureTheory.HasProductIntegral.mul_of_measure`,
  `PaperLib.MeasureTheory.HasProductIntegral.mul_of_signedMeasure`,
  `PaperLib.MeasureTheory.productIntegral_mul`: interval multiplicativity across `(a, b]` and
  `(b, c]`.
- `PaperLib.MeasureTheory.hasProductIntegral_sub_of_continuousOn`,
  `PaperLib.MeasureTheory.productIntegral_sub_of_continuousOn`: exact exponential evaluation
  `Real.exp (A b - A a)` for continuous monotone `A` on `[a, b]`.
- `PaperLib.MeasureTheory.hasProductIntegral_sum_finset`,
  `PaperLib.MeasureTheory.hasProductIntegral_integral_of_measure_sdiff_eq_zero`,
  `PaperLib.MeasureTheory.hasProductIntegral_signedMeasure_of_totalVariation_sdiff_eq_zero`: exact
  finite product evaluations for discrete/atomic measures and signed measures.
- `PaperLib.MeasureTheory.productIntegral_id`,
  `PaperLib.MeasureTheory.exists_productIntegral_ne_exp`: concrete continuous-exponential and
  atomic-jump separation witnesses.

## References

- R. D. Gill and S. Johansen, *A Survey of Product-Integration with a View Toward Application in
  Survival Analysis*, Ann. Statist. 18 (1990), no. 4, 1501–1555, DOI `10.1214/aos/1176347865`.
- J. D. Dollard and C. N. Friedman, *Product Integration with Application to Differential
  Equations*, Cambridge University Press, 1984, DOI `10.1017/cbo9781107340701`.
- P. R. Masani, *Multiplicative Riemann integration in normed rings*, Trans. Amer. Math. Soc.
  61 (1947), 147–192, DOI `10.1090/s0002-9947-1947-0018719-6`.
- J. S. Mac Nerney, *Integral equations and semigroups*, Illinois J. Math. 7 (1963), no. 1,
  DOI `10.1215/ijm/1255637489`.
* Robert L. Strawderman, Benjamin R. Baer, *On the Role of Volterra Integral Equations in
  Self-Consistent, Product-Limit, Inverse Probability of Censoring Weighted, and
  Redistribution-to-the-Right Estimators for the Survival Function*, arXiv:2301.09020 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace PaperLib.MeasureTheory

/-! ### Subdivision products and product integral definitions -/

section CoreDefs

/-- Finite subdivision product $\prod_{i=0}^{P.n - 1} (1 + \alpha(t_i, t_{i+1}))$ over an
`IntervalSubdivision a b`. -/
noncomputable def partitionProd (α : ℝ → ℝ → ℝ) {a b : ℝ} (P : IntervalSubdivision a b) : ℝ :=
  ∏ i : Fin P.n, (1 + α (P.pts i.castSucc) (P.pts i.succ))

/-- Definitional expansion of `partitionProd`. -/
theorem partitionProd_def (α : ℝ → ℝ → ℝ) {a b : ℝ} (P : IntervalSubdivision a b) :
    partitionProd α P = ∏ i : Fin P.n, (1 + α (P.pts i.castSucc) (P.pts i.succ)) := by rfl

/-- When `α` vanishes identically, every `partitionProd α P` equals `1`. -/
@[simp, grind =]
theorem partitionProd_zero {a b : ℝ} (P : IntervalSubdivision a b) :
    partitionProd (fun _ _ ↦ 0) P = 1 := by
  simp [partitionProd_def]

/-- Congruence of `partitionProd` on subintervals of `[a, b]`. -/
theorem partitionProd_congr {α β : ℝ → ℝ → ℝ} {a b : ℝ} {P : IntervalSubdivision a b}
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → α u v = β u v) :
    partitionProd α P = partitionProd β P := by
  rw [partitionProd_def, partitionProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 := P.pts_mem_Icc i.castSucc
  have h2 := P.pts_mem_Icc i.succ
  rw [h _ _ h1.1 (P.pts_castSucc_le_succ i) h2.2]

/-- If every factor `1 + α (P.pts i.castSucc) (P.pts i.succ)` is strictly positive, then
`partitionProd α P > 0`. -/
theorem partitionProd_pos_of_pos {α : ℝ → ℝ → ℝ} {a b : ℝ} {P : IntervalSubdivision a b}
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → 0 < 1 + α u v) :
    0 < partitionProd α P := by
  rw [partitionProd_def]
  exact Finset.prod_pos fun i _ ↦
    h _ _ (P.pts_mem_Icc i.castSucc).1 (P.pts_castSucc_le_succ i) (P.pts_mem_Icc i.succ).2

/-- If every factor `1 + α (P.pts i.castSucc) (P.pts i.succ)` is nonnegative, then
`0 ≤ partitionProd α P`. -/
theorem partitionProd_nonneg_of_nonneg {α : ℝ → ℝ → ℝ} {a b : ℝ} {P : IntervalSubdivision a b}
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → 0 ≤ 1 + α u v) :
    0 ≤ partitionProd α P := by
  rw [partitionProd_def]
  exact Finset.prod_nonneg fun i _ ↦
    h _ _ (P.pts_mem_Icc i.castSucc).1 (P.pts_castSucc_le_succ i) (P.pts_mem_Icc i.succ).2

/-- Mesh-limit product integrability predicate: `HasProductIntegral α a b L` holds when `a ≤ b`
and `partitionProd α P → L` as `P.mesh → 0` over subdivisions `P : IntervalSubdivision a b`. -/
def HasProductIntegral (α : ℝ → ℝ → ℝ) (a b L : ℝ) : Prop :=
  a ≤ b ∧ ∀ ε > 0, ∃ δ > 0, ∀ P : IntervalSubdivision a b,
    P.mesh < δ → |partitionProd α P - L| < ε

/-- Definitional expansion of `HasProductIntegral`. -/
theorem hasProductIntegral_def (α : ℝ → ℝ → ℝ) (a b L : ℝ) :
    HasProductIntegral α a b L =
      (a ≤ b ∧ ∀ ε > 0, ∃ δ > 0, ∀ P : IntervalSubdivision a b,
        P.mesh < δ → |partitionProd α P - L| < ε) := by rfl

/-- Characterization of `HasProductIntegral`. -/
theorem hasProductIntegral_iff {α : ℝ → ℝ → ℝ} {a b L : ℝ} :
    HasProductIntegral α a b L ↔
      a ≤ b ∧ ∀ ε > 0, ∃ δ > 0, ∀ P : IntervalSubdivision a b,
        P.mesh < δ → |partitionProd α P - L| < ε := by rfl

/-- `HasProductIntegral α a b L` implies `a ≤ b`. -/
theorem HasProductIntegral.le {α : ℝ → ℝ → ℝ} {a b L : ℝ}
    (h : HasProductIntegral α a b L) : a ≤ b := h.1

/-- Product integral $\Prodi_{(a, b]} (1 + \alpha(\mathrm{d}u))$, returning the unique mesh limit
when `∃ L, HasProductIntegral α a b L` and defaulting to `1` otherwise (matching the empty product
convention when `b < a`). -/
noncomputable def productIntegral (α : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ L, HasProductIntegral α a b L then Classical.choose h else 1

/-- Definitional expansion of `productIntegral`. -/
theorem productIntegral_def (α : ℝ → ℝ → ℝ) (a b : ℝ) :
    productIntegral α a b =
      let _ := Classical.propDecidable
      if h : ∃ L, HasProductIntegral α a b L then Classical.choose h else 1 := by rfl

end CoreDefs

/-! ### Uniqueness, congruence, and boundary properties -/

section BasicProperties

/-- Uniqueness of the product integral limit on `[a, b]`. -/
theorem HasProductIntegral.unique {α : ℝ → ℝ → ℝ} {a b L₁ L₂ : ℝ}
    (h₁ : HasProductIntegral α a b L₁) (h₂ : HasProductIntegral α a b L₂) : L₁ = L₂ := by
  by_contra hne
  set ε : ℝ := |L₁ - L₂| / 2
  have hε : 0 < ε := by positivity [sub_ne_zero.mpr hne]
  obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 ε hε
  obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 ε hε
  have hmesh := IntervalSubdivision.tendsto_mesh_uniform h₁.le
  rw [Metric.tendsto_atTop] at hmesh
  obtain ⟨k, hk⟩ := hmesh (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  set P := IntervalSubdivision.uniform h₁.le (k + 1) (Nat.succ_pos k)
  have hP_lt : P.mesh < min δ₁ δ₂ := by
    have hhk := hk k (le_refl k)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (IntervalSubdivision.mesh_nonneg _)] at hhk
  have e₁ := hP₁ P (hP_lt.trans_le (min_le_left _ _))
  have e₂ := hP₂ P (hP_lt.trans_le (min_le_right _ _))
  have htri : |L₁ - L₂| ≤ |partitionProd α P - L₁| + |partitionProd α P - L₂| := by
    have := abs_sub_le L₁ (partitionProd α P) L₂
    rwa [abs_sub_comm L₁ (partitionProd α P)] at this
  have hε2 : |L₁ - L₂| = 2 * ε := by dsimp only [ε]; ring
  linarith

/-- Whenever `HasProductIntegral α a b L` holds, `productIntegral α a b = L`. -/
theorem HasProductIntegral.productIntegral_eq {α : ℝ → ℝ → ℝ} {a b L : ℝ}
    (h : HasProductIntegral α a b L) : productIntegral α a b = L := by
  have hex : ∃ M, HasProductIntegral α a b M := ⟨L, h⟩
  rw [productIntegral_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).unique h

/-- If `∃ L, HasProductIntegral α a b L`, then `productIntegral α a b = L` iff
`HasProductIntegral α a b L`. -/
theorem productIntegral_eq_iff {α : ℝ → ℝ → ℝ} {a b L : ℝ}
    (hex : ∃ M, HasProductIntegral α a b M) :
    productIntegral α a b = L ↔ HasProductIntegral α a b L :=
  ⟨fun heq ↦ by obtain ⟨_, hM⟩ := hex; rw [hM.productIntegral_eq] at heq; exact heq ▸ hM,
    HasProductIntegral.productIntegral_eq⟩

/-- When `b < a`, `productIntegral α a b` takes the empty-product value `1`. -/
theorem productIntegral_of_gt {α : ℝ → ℝ → ℝ} {a b : ℝ} (h : b < a) :
    productIntegral α a b = 1 := by
  have hneg : ¬ ∃ L, HasProductIntegral α a b L := fun ⟨_, hL⟩ ↦ h.not_ge hL.le
  rw [productIntegral_def, dite_eq_right hneg]

/-- Congruence of `HasProductIntegral` for interval functions agreeing on `a ≤ u ≤ v ≤ b`. -/
theorem HasProductIntegral.congr {α β : ℝ → ℝ → ℝ} {a b L : ℝ}
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → α u v = β u v)
    (hα : HasProductIntegral α a b L) : HasProductIntegral β a b L := by
  refine ⟨hα.le, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hP⟩ := hα.2 ε hε
  refine ⟨δ, hδ, fun P hmesh ↦ ?_⟩
  rw [← partitionProd_congr h]
  exact hP P hmesh

/-- Bidirectional congruence of `HasProductIntegral` on `a ≤ u ≤ v ≤ b`. -/
theorem hasProductIntegral_congr {α β : ℝ → ℝ → ℝ} {a b L : ℝ}
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → α u v = β u v) :
    HasProductIntegral α a b L ↔ HasProductIntegral β a b L :=
  ⟨HasProductIntegral.congr h,
    HasProductIntegral.congr fun u v hau huv hvb ↦ (h u v hau huv hvb).symm⟩

/-- Congruence of `productIntegral` for interval functions agreeing on `a ≤ u ≤ v ≤ b`. -/
theorem productIntegral_congr {α β : ℝ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → α u v = β u v) :
    productIntegral α a b = productIntegral β a b := by
  by_cases hα : ∃ L, HasProductIntegral α a b L
  · obtain ⟨L, hL⟩ := hα
    rw [hL.productIntegral_eq, (hL.congr h).productIntegral_eq]
  · have hβ : ¬ ∃ L, HasProductIntegral β a b L := fun ⟨L, hL⟩ ↦
      hα ⟨L, (hasProductIntegral_congr h).mpr hL⟩
    rw [productIntegral_def, productIntegral_def, dite_eq_right hα, dite_eq_right hβ]

/-- Over a degenerate interval `[a, a]`, if `α a a = 0` then `HasProductIntegral α a a 1`. -/
theorem hasProductIntegral_self {α : ℝ → ℝ → ℝ} {a : ℝ} (ha : α a a = 0) :
    HasProductIntegral α a a 1 := by
  refine ⟨le_rfl, fun ε hε ↦ ⟨1, one_pos, fun P _ ↦ ?_⟩⟩
  have hprod : partitionProd α P = 1 := by
    rw [partitionProd_def]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have h1 : P.pts i.castSucc = a := le_antisymm (P.pts_mem_Icc i.castSucc).2 (P.pts_mem_Icc _).1
    have h2 : P.pts i.succ = a := le_antisymm (P.pts_mem_Icc i.succ).2 (P.pts_mem_Icc _).1
    rw [h1, h2, ha, add_zero]
  simpa [hprod] using hε

/-- Over `[a, a]`, if `α a a = 0` then `productIntegral α a a = 1`. -/
theorem productIntegral_self {α : ℝ → ℝ → ℝ} {a : ℝ} (ha : α a a = 0) :
    productIntegral α a a = 1 :=
  (hasProductIntegral_self ha).productIntegral_eq

/-- For `a ≤ b`, the zero interval function has product integral `1`. -/
theorem hasProductIntegral_zero {a b : ℝ} (hab : a ≤ b) :
    HasProductIntegral (fun _ _ ↦ 0) a b 1 :=
  ⟨hab, fun ε hε ↦ ⟨1, one_pos, fun P _ ↦ by simpa using hε⟩⟩

/-- For all `a b : ℝ`, `productIntegral (fun _ _ ↦ 0) a b = 1`. -/
@[simp, grind =]
theorem productIntegral_zero (a b : ℝ) : productIntegral (fun _ _ ↦ 0) a b = 1 := by
  rcases le_or_gt a b with hab | hba
  · exact (hasProductIntegral_zero hab).productIntegral_eq
  · exact productIntegral_of_gt hba

/-- If `HasProductIntegral α a b L` holds and `0 ≤ 1 + α u v` on `a ≤ u ≤ v ≤ b`, then `0 ≤ L`. -/
theorem HasProductIntegral.nonneg_of_nonneg {α : ℝ → ℝ → ℝ} {a b L : ℝ}
    (hL : HasProductIntegral α a b L)
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → 0 ≤ 1 + α u v) : 0 ≤ L := by
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ, hP⟩ := hL.2 (-L) (neg_pos.mpr hlt)
  have hmesh := IntervalSubdivision.tendsto_mesh_uniform hL.le
  rw [Metric.tendsto_atTop] at hmesh
  obtain ⟨k, hk⟩ := hmesh δ hδ
  set P := IntervalSubdivision.uniform hL.le (k + 1) (Nat.succ_pos k)
  have hP_lt : P.mesh < δ := by
    have hhk := hk k (le_refl k)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (IntervalSubdivision.mesh_nonneg _)] at hhk
  have e := hP P hP_lt
  have hnn := partitionProd_nonneg_of_nonneg (P := P) h
  linarith [(abs_lt.mp e).2]

/-- If `0 ≤ 1 + α u v` on `a ≤ u ≤ v ≤ b`, then `0 ≤ productIntegral α a b`. -/
theorem productIntegral_nonneg_of_nonneg {α : ℝ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → 0 ≤ 1 + α u v) :
    0 ≤ productIntegral α a b := by
  by_cases hex : ∃ L, HasProductIntegral α a b L
  · obtain ⟨L, hL⟩ := hex
    rw [hL.productIntegral_eq]
    exact hL.nonneg_of_nonneg h
  · rw [productIntegral_def, dite_eq_right hex]
    exact zero_le_one

end BasicProperties

/-! ### Subdivision splitting, concatenation, and interval multiplicativity -/

section Multiplicativity

private def appendSubdivision {a b c : ℝ} (P : IntervalSubdivision a b)
    (Q : IntervalSubdivision b c) : IntervalSubdivision a c where
  n := P.n + Q.n
  hn := Nat.add_pos_left P.hn Q.n
  pts i :=
    if h : i.val ≤ P.n then P.pts ⟨i.val, Nat.lt_succ_of_le h⟩
    else Q.pts ⟨i.val - P.n, by omega⟩
  monotone i j hij := by
    have hij' : i.val ≤ j.val := hij
    dsimp only
    split_ifs with hi hj hj
    · exact P.monotone (Fin.mk_le_mk.mpr hij')
    · exact (P.pts_mem_Icc _).2.trans (Q.pts_mem_Icc _).1
    · omega
    · exact Q.monotone (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij' P.n))
  pts_zero := by
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact P.pts_zero
  pts_last := by
    have hq : ¬ P.n + Q.n ≤ P.n := by have := Q.hn; omega
    simp only [Fin.val_last, hq, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact Q.pts_last

private lemma appendSubdivision_mesh {a b c : ℝ} (P : IntervalSubdivision a b)
    (Q : IntervalSubdivision b c) : (appendSubdivision P Q).mesh ≤ max P.mesh Q.mesh := by
  rw [IntervalSubdivision.mesh_le_iff]
  rintro ⟨i, hi_lt⟩
  have hi_lt' : i < P.n + Q.n := hi_lt
  change (appendSubdivision P Q).pts ⟨i + 1, Nat.succ_lt_succ hi_lt'⟩ -
      (appendSubdivision P Q).pts ⟨i, Nat.lt_succ_of_lt hi_lt'⟩ ≤ max P.mesh Q.mesh
  dsimp only [appendSubdivision]
  by_cases hi : i + 1 ≤ P.n
  · have hi0 : i ≤ P.n := by omega
    rw [dite_eq_left hi, dite_eq_left hi0]
    let j : Fin P.n := ⟨i, by omega⟩
    exact (P.sub_le_mesh j).trans (le_max_left _ _)
  · have hi0 : P.n ≤ i := by omega
    rcases eq_or_lt_of_le hi0 with heq | _
    · have h0 : i ≤ P.n := heq.symm.le
      rw [dite_eq_right hi, dite_eq_left h0]
      have hPlast : P.pts ⟨i, Nat.lt_succ_of_le h0⟩ = b := by
        have hEq : (⟨i, Nat.lt_succ_of_le h0⟩ : Fin (P.n + 1)) = Fin.last P.n :=
          Fin.ext heq.symm
        rw [hEq, P.pts_last]
      have hQ1 : Q.pts ⟨i + 1 - P.n, by omega⟩ =
          Q.pts (⟨0, Q.hn⟩ : Fin Q.n).succ := by
        congr 1; apply Fin.ext; simp [heq]
      have hQ0 : Q.pts (⟨0, Q.hn⟩ : Fin Q.n).castSucc = b :=
        (congrArg Q.pts (Fin.ext rfl)).trans Q.pts_zero
      rw [hPlast, hQ1, show Q.pts (⟨0, Q.hn⟩ : Fin Q.n).succ - b =
          Q.pts (⟨0, Q.hn⟩ : Fin Q.n).succ - Q.pts (⟨0, Q.hn⟩ : Fin Q.n).castSucc from
        congrArg (Q.pts (⟨0, Q.hn⟩ : Fin Q.n).succ - ·) hQ0.symm]
      exact (Q.sub_le_mesh ⟨0, Q.hn⟩).trans (le_max_right _ _)
    · have hnot0 : ¬ i ≤ P.n := by omega
      rw [dite_eq_right hi, dite_eq_right hnot0]
      let j : Fin Q.n := ⟨i - P.n, by omega⟩
      have hQ1 : Q.pts ⟨i + 1 - P.n, by omega⟩ = Q.pts j.succ := by
        congr 1; apply Fin.ext; simp only [j, Fin.val_succ]; omega
      have hQ0 : Q.pts ⟨i - P.n, by omega⟩ = Q.pts j.castSucc := rfl
      rw [hQ1, hQ0]
      exact (Q.sub_le_mesh j).trans (le_max_right _ _)

private lemma partitionProd_appendSubdivision (α : ℝ → ℝ → ℝ) {a b c : ℝ}
    (P : IntervalSubdivision a b) (Q : IntervalSubdivision b c) :
    partitionProd α (appendSubdivision P Q) = partitionProd α P * partitionProd α Q := by
  rw [partitionProd_def, partitionProd_def, partitionProd_def]
  change (∏ i : Fin (P.n + Q.n), _) = _
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (Fin.castAdd Q.n i).castSucc.val ≤ P.n := by
      simp only [Fin.val_castSucc, Fin.val_castAdd]; omega
    have his : (Fin.castAdd Q.n i).succ.val ≤ P.n := by
      simp only [Fin.val_succ, Fin.val_castAdd]; omega
    dsimp only [appendSubdivision]
    rw [dite_eq_left his, dite_eq_left hi]
    rfl
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hjs : ¬ (Fin.natAdd P.n j).succ.val ≤ P.n := by
      simp only [Fin.val_succ, Fin.val_natAdd]; omega
    dsimp only [appendSubdivision]
    rw [dite_eq_right hjs]
    have hQsucc : Q.pts ⟨(Fin.natAdd P.n j).succ.val - P.n, by omega⟩ = Q.pts j.succ := by
      congr 1; apply Fin.ext; simp only [Fin.val_succ, Fin.val_natAdd]; omega
    rw [hQsucc]
    by_cases hj0 : j.val = 0
    · have hjc : (Fin.natAdd P.n j).castSucc.val ≤ P.n := by
        simp only [Fin.val_castSucc, Fin.val_natAdd, hj0, add_zero, le_refl]
      rw [dite_eq_left hjc]
      have hPl : P.pts ⟨(Fin.natAdd P.n j).castSucc.val, Nat.lt_succ_of_le hjc⟩ = b := by
        have hEq : (⟨(Fin.natAdd P.n j).castSucc.val, Nat.lt_succ_of_le hjc⟩ : Fin (P.n + 1)) =
            Fin.last P.n := Fin.ext (by simp [hj0])
        rw [hEq, P.pts_last]
      have hQ0 : Q.pts j.castSucc = b := by
        have hEq : j.castSucc = 0 := Fin.ext (by simp [hj0])
        rw [hEq, Q.pts_zero]
      rw [hPl, hQ0]
    · have hjc : ¬ (Fin.natAdd P.n j).castSucc.val ≤ P.n := by
        simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
      rw [dite_eq_right hjc]
      have hQcast : Q.pts ⟨(Fin.natAdd P.n j).castSucc.val - P.n, by omega⟩ = Q.pts j.castSucc := by
        congr 1; apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
      rw [hQcast]

/-- If `HasProductIntegral` holds on `[a, b]`, `[b, c]`, and `[a, c]`, then the product integral
on `[a, c]` equals the product of the product integrals on `[a, b]` and `[b, c]`. -/
theorem HasProductIntegral.eq_mul {α : ℝ → ℝ → ℝ} {a b c L₁ L₂ L : ℝ}
    (h₁ : HasProductIntegral α a b L₁) (h₂ : HasProductIntegral α b c L₂)
    (h : HasProductIntegral α a c L) : L = L₁ * L₂ := by
  by_contra hne
  set ε : ℝ := |L - L₁ * L₂| / 2
  have hε : 0 < ε := by positivity [sub_ne_zero.mpr hne]
  obtain ⟨δ, hδ, hP⟩ := h.2 (ε / 2) (by linarith)
  obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 (min 1 (ε / (4 * (|L₂| + 1))))
    (lt_min one_pos (by positivity))
  obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 (ε / (4 * (|L₁| + 1))) (by positivity)
  have hm₁ := IntervalSubdivision.tendsto_mesh_uniform h₁.le
  have hm₂ := IntervalSubdivision.tendsto_mesh_uniform h₂.le
  rw [Metric.tendsto_atTop] at hm₁ hm₂
  obtain ⟨k₁, hk₁⟩ := hm₁ (min δ δ₁) (lt_min hδ hδ₁)
  obtain ⟨k₂, hk₂⟩ := hm₂ (min δ δ₂) (lt_min hδ hδ₂)
  set P := IntervalSubdivision.uniform h₁.le (k₁ + 1) (Nat.succ_pos k₁)
  set Q := IntervalSubdivision.uniform h₂.le (k₂ + 1) (Nat.succ_pos k₂)
  have hPm : P.mesh < min δ δ₁ := by
    have hhk := hk₁ k₁ (le_refl k₁)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (IntervalSubdivision.mesh_nonneg _)] at hhk
  have hQm : Q.mesh < min δ δ₂ := by
    have hhk := hk₂ k₂ (le_refl k₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (IntervalSubdivision.mesh_nonneg _)] at hhk
  have hPQm : (appendSubdivision P Q).mesh < δ :=
    (appendSubdivision_mesh P Q).trans_lt (max_lt (hPm.trans_le (min_le_left _ _))
      (hQm.trans_le (min_le_left _ _)))
  have e := hP (appendSubdivision P Q) hPQm
  rw [partitionProd_appendSubdivision] at e
  have e₁ := hP₁ P (hPm.trans_le (min_le_right _ _))
  have e₂ := hP₂ Q (hQm.trans_le (min_le_right _ _))
  have hP_abs : |partitionProd α P| ≤ |L₁| + 1 := by
    have := (abs_sub_abs_le_abs_sub (partitionProd α P) L₁).trans e₁.le
    linarith [min_le_left (1 : ℝ) (ε / (4 * (|L₂| + 1)))]
  have hdiff : partitionProd α P * partitionProd α Q - L₁ * L₂ =
      partitionProd α P * (partitionProd α Q - L₂) + (partitionProd α P - L₁) * L₂ := by ring
  have hbd1 : |partitionProd α P * (partitionProd α Q - L₂)| < ε / 4 := by
    rw [abs_mul]
    have hlt1 : |partitionProd α Q - L₂| * |partitionProd α P| <
        (ε / (4 * (|L₁| + 1))) * (|L₁| + 1) := by
      rcases eq_or_lt_of_le (abs_nonneg (partitionProd α P)) with h0 | hpos
      · rw [← h0, mul_zero]; positivity
      · exact (mul_lt_mul_of_pos_right e₂ hpos).trans_le
          (mul_le_mul_of_nonneg_left hP_abs (by positivity))
    rw [mul_comm] at hlt1
    have hsimp : ε / (4 * (|L₁| + 1)) * (|L₁| + 1) = ε / 4 := by
      have : |L₁| + 1 ≠ 0 := by positivity
      field_simp
    linarith
  have hbd2 : |(partitionProd α P - L₁) * L₂| < ε / 4 := by
    rw [abs_mul]
    have e₁' : |partitionProd α P - L₁| < ε / (4 * (|L₂| + 1)) :=
      e₁.trans_le (min_le_right _ _)
    have hlt2 : |partitionProd α P - L₁| * |L₂| < (ε / (4 * (|L₂| + 1))) * (|L₂| + 1) := by
      rcases eq_or_lt_of_le (abs_nonneg L₂) with h0 | hpos
      · rw [← h0, mul_zero]; positivity
      · exact (mul_lt_mul_of_pos_right e₁' hpos).trans_le
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
    have hsimp : ε / (4 * (|L₂| + 1)) * (|L₂| + 1) = ε / 4 := by
      have : |L₂| + 1 ≠ 0 := by positivity
      field_simp
    linarith
  have hprod_lt : |partitionProd α P * partitionProd α Q - L₁ * L₂| < ε / 2 := by
    rw [hdiff]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have htri : |L - L₁ * L₂| ≤
      |partitionProd α P * partitionProd α Q - L| +
        |partitionProd α P * partitionProd α Q - L₁ * L₂| := by
    have := abs_sub_le L (partitionProd α P * partitionProd α Q) (L₁ * L₂)
    rwa [abs_sub_comm L (partitionProd α P * partitionProd α Q)] at this
  have hε2 : |L - L₁ * L₂| = 2 * ε := by dsimp only [ε]; ring
  linarith

private lemma prod_fin_split (n : ℕ) (k : Fin n) (g : Fin n → ℝ) :
    (∏ i : Fin n, g i) =
      (∏ i : Fin k.val, g ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩) * g k *
        (∏ j : Fin (n - (k.val + 1)), g ⟨k.val + 1 + j.val, by omega⟩) := by
  have hm : n = k.val + (1 + (n - (k.val + 1))) := by have := k.isLt; omega
  let e : Fin (k.val + (1 + (n - (k.val + 1)))) ≃ Fin n := (Fin.castOrderIso hm.symm).toEquiv
  rw [← Fintype.prod_equiv e (fun z ↦ g (e z)) g (fun _ ↦ rfl),
    Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_succ (n := 0), Fin.prod_univ_zero,
    mul_one, ← mul_assoc]
  have h1 : (∏ i : Fin k.val, g (e (Fin.castAdd (1 + (n - (k.val + 1))) i))) =
      ∏ i : Fin k.val, g ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ :=
    Finset.prod_congr rfl fun i _ ↦ congrArg g (Fin.ext (by simp [e]))
  have h2 : g (e (Fin.natAdd k.val (Fin.castAdd (n - (k.val + 1)) 0))) = g k :=
    congrArg g (Fin.ext (by simp [e]))
  have h3 : (∏ j : Fin (n - (k.val + 1)), g (e (Fin.natAdd k.val (Fin.natAdd 1 j)))) =
      ∏ j : Fin (n - (k.val + 1)), g ⟨k.val + 1 + j.val, by omega⟩ :=
    Finset.prod_congr rfl fun j _ ↦ congrArg g (Fin.ext (by simp [e, add_assoc]))
  rw [h1, h2, h3]

private def prefixInsertSubdivision {a b c : ℝ} (P : IntervalSubdivision a c) (k : Fin P.n)
    (hlo : P.pts k.castSucc < b) (_hhi : b ≤ P.pts k.succ) : IntervalSubdivision a b where
  n := k.val + 1
  hn := Nat.succ_pos k.val
  pts i := if h : i.val ≤ k.val then P.pts ⟨i.val, by have := k.isLt; omega⟩ else b
  monotone i j hij := by
    have hij' : i.val ≤ j.val := hij
    dsimp only
    split_ifs with hi hj hj
    · exact P.monotone (Fin.mk_le_mk.mpr hij')
    · exact (P.monotone (Fin.mk_le_mk.mpr hi)).trans hlo.le
    · omega
    · exact le_rfl
  pts_zero := by
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact P.pts_zero
  pts_last := by
    have hnot : ¬ (Fin.last (k.val + 1)).val ≤ k.val := by simp
    rw [dite_eq_right hnot]

private lemma prefixInsertSubdivision_mesh {a b c : ℝ} (P : IntervalSubdivision a c)
    (k : Fin P.n) (hlo : P.pts k.castSucc < b) (hhi : b ≤ P.pts k.succ) :
    (prefixInsertSubdivision P k hlo hhi).mesh ≤ P.mesh := by
  rw [IntervalSubdivision.mesh_le_iff]
  rintro ⟨i, hi_lt⟩
  change i < k.val + 1 at hi_lt
  change (prefixInsertSubdivision P k hlo hhi).pts ⟨i + 1, Nat.succ_lt_succ hi_lt⟩ -
      (prefixInsertSubdivision P k hlo hhi).pts ⟨i, Nat.lt_succ_of_lt hi_lt⟩ ≤ P.mesh
  dsimp only [prefixInsertSubdivision]
  have hi0 : i ≤ k.val := by omega
  rw [dite_eq_left hi0]
  by_cases hi1 : i + 1 ≤ k.val
  · rw [dite_eq_left hi1]
    exact P.sub_le_mesh ⟨i, by have := k.isLt; omega⟩
  · have hkeq : i = k.val := by omega
    rw [dite_eq_right hi1]
    have hPeq : P.pts ⟨i, by have := k.isLt; omega⟩ = P.pts k.castSucc :=
      congrArg P.pts (Fin.ext hkeq)
    rw [hPeq]
    exact (sub_le_sub_right hhi _).trans (P.sub_le_mesh k)

private lemma partitionProd_prefixInsertSubdivision (α : ℝ → ℝ → ℝ) {a b c : ℝ}
    (P : IntervalSubdivision a c) (k : Fin P.n) (hlo : P.pts k.castSucc < b)
    (hhi : b ≤ P.pts k.succ) :
    partitionProd α (prefixInsertSubdivision P k hlo hhi) =
      (∏ i : Fin k.val,
        (1 + α (P.pts ⟨i.val, by have := i.isLt; have := k.isLt; omega⟩)
          (P.pts ⟨i.val + 1, by have := i.isLt; have := k.isLt; omega⟩))) *
        (1 + α (P.pts k.castSucc) b) := by
  rw [partitionProd_def]
  change (∏ i : Fin (k.val + 1), _) = _
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [prefixInsertSubdivision]
    have h1 : i.castSucc.castSucc.val ≤ k.val := by simp only [Fin.val_castSucc]; omega
    have h2 : i.castSucc.succ.val ≤ k.val := by simp only [Fin.val_succ, Fin.val_castSucc]; omega
    rw [dite_eq_left h1, dite_eq_left h2]
    rfl
  · dsimp only [prefixInsertSubdivision]
    have h1 : (Fin.last k.val).castSucc.val ≤ k.val := by simp
    have h2 : ¬ (Fin.last k.val).succ.val ≤ k.val := by simp
    rw [dite_eq_left h1, dite_eq_right h2]
    rfl

private def suffixInsertSubdivision {a b c : ℝ} (P : IntervalSubdivision a c) (k : Fin P.n)
    (_hlo : P.pts k.castSucc < b) (hhi : b ≤ P.pts k.succ) : IntervalSubdivision b c where
  n := P.n - k.val
  hn := by have := k.isLt; omega
  pts j := if j.val = 0 then b else P.pts ⟨k.val + j.val, by have := j.isLt; omega⟩
  monotone i j hij := by
    have : i.val ≤ j.val := hij
    dsimp only
    split_ifs with hi hj hj
    · exact le_rfl
    · exact hhi.trans (P.monotone (Fin.mk_le_mk.mpr (by omega)))
    · omega
    · exact P.monotone (Fin.mk_le_mk.mpr (by omega))
  pts_zero := by simp
  pts_last := by
    have hnz : (Fin.last (P.n - k.val)).val ≠ 0 := by have := k.isLt; simp; omega
    rw [ite_eq_right hnz]
    have hval : k.val + (Fin.last (P.n - k.val)).val = P.n := by
      have := k.isLt; simp [Nat.add_sub_of_le (Nat.le_of_lt this)]
    have heq : (⟨k.val + (Fin.last (P.n - k.val)).val, by omega⟩ : Fin (P.n + 1)) =
        Fin.last P.n := Fin.ext hval
    rw [heq, P.pts_last]

private lemma suffixInsertSubdivision_mesh {a b c : ℝ} (P : IntervalSubdivision a c)
    (k : Fin P.n) (hlo : P.pts k.castSucc < b) (hhi : b ≤ P.pts k.succ) :
    (suffixInsertSubdivision P k hlo hhi).mesh ≤ P.mesh := by
  rw [IntervalSubdivision.mesh_le_iff]
  rintro ⟨j, hj_lt⟩
  change j < P.n - k.val at hj_lt
  change (suffixInsertSubdivision P k hlo hhi).pts ⟨j + 1, Nat.succ_lt_succ hj_lt⟩ -
      (suffixInsertSubdivision P k hlo hhi).pts ⟨j, Nat.lt_succ_of_lt hj_lt⟩ ≤ P.mesh
  dsimp only [suffixInsertSubdivision]
  rw [ite_eq_right (Nat.succ_ne_zero j)]
  by_cases hj0 : j = 0
  · rw [ite_eq_left hj0]
    have hPeq : P.pts ⟨k.val + (j + 1), by omega⟩ = P.pts k.succ :=
      congrArg P.pts (Fin.ext (by simp [hj0]))
    rw [hPeq]
    exact (sub_le_sub_left hlo.le _).trans (P.sub_le_mesh k)
  · rw [ite_eq_right hj0]
    let i : Fin P.n := ⟨k.val + j, by omega⟩
    have hP1 : P.pts ⟨k.val + (j + 1), by omega⟩ = P.pts i.succ :=
      congrArg P.pts (Fin.ext (by simp [i]; omega))
    have hP0 : P.pts ⟨k.val + j, by omega⟩ = P.pts i.castSucc := rfl
    rw [hP1, hP0]
    exact P.sub_le_mesh i

private lemma partitionProd_suffixInsertSubdivision (α : ℝ → ℝ → ℝ) {a b c : ℝ}
    (P : IntervalSubdivision a c) (k : Fin P.n) (hlo : P.pts k.castSucc < b)
    (hhi : b ≤ P.pts k.succ) :
    partitionProd α (suffixInsertSubdivision P k hlo hhi) =
      (1 + α b (P.pts k.succ)) *
        ∏ j : Fin (P.n - (k.val + 1)),
          (1 + α (P.pts ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩)
            (P.pts ⟨k.val + 1 + j.val + 1, by have := j.isLt; omega⟩)) := by
  rw [partitionProd_def]
  have hm : P.n - k.val = 1 + (P.n - (k.val + 1)) := by have := k.isLt; omega
  let e : Fin (1 + (P.n - (k.val + 1))) ≃ Fin (P.n - k.val) :=
    (Fin.castOrderIso hm.symm).toEquiv
  let f : Fin (P.n - k.val) → ℝ := fun j ↦
    1 + α ((suffixInsertSubdivision P k hlo hhi).pts j.castSucc)
      ((suffixInsertSubdivision P k hlo hhi).pts j.succ)
  change (∏ j : Fin (P.n - k.val), f j) = _
  rw [← Fintype.prod_equiv e (fun z ↦ f (e z)) f (fun _ ↦ rfl),
    Fin.prod_univ_add, Fin.prod_univ_succ (n := 0), Fin.prod_univ_zero, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [f, suffixInsertSubdivision]
  have h0 : (e (Fin.natAdd 1 j)).castSucc.val ≠ 0 := by
    simp [e, Fin.val_castSucc, Fin.val_natAdd]
  have h1 : (e (Fin.natAdd 1 j)).succ.val ≠ 0 := by
    simp [e, Fin.val_succ]
  rw [ite_eq_right h0, ite_eq_right h1]
  congr 3
  · exact Fin.ext (by simp [e, Fin.val_castSucc, Fin.val_natAdd]; omega)
  · exact Fin.ext (by simp [e, Fin.val_succ, Fin.val_natAdd]; omega)

private lemma abs_prod_subset_le_exp {α : ℝ → ℝ → ℝ} {a c : ℝ} (P : IntervalSubdivision a c)
    {V : ℝ → ℝ} (hV_mono : ∀ x y, a ≤ x → x ≤ y → y ≤ c → V x ≤ V y)
    (hbound : ∀ x y, a ≤ x → x ≤ y → y ≤ c → |α x y| ≤ V y - V x) (S : Finset (Fin P.n)) :
    (∏ i ∈ S, |1 + α (P.pts i.castSucc) (P.pts i.succ)|) ≤ Real.exp (V c - V a) := by
  have hle_exp : ∀ i : Fin P.n,
      |1 + α (P.pts i.castSucc) (P.pts i.succ)| ≤
        Real.exp (V (P.pts i.succ) - V (P.pts i.castSucc)) := fun i ↦ by
    have h1 := P.pts_mem_Icc i.castSucc
    have h2 := P.pts_mem_Icc i.succ
    have hle := P.pts_castSucc_le_succ i
    calc |1 + α (P.pts i.castSucc) (P.pts i.succ)|
        ≤ 1 + |α (P.pts i.castSucc) (P.pts i.succ)| := by
          simpa using abs_add_le 1 (α (P.pts i.castSucc) (P.pts i.succ))
      _ ≤ 1 + (V (P.pts i.succ) - V (P.pts i.castSucc)) := by
          linarith [hbound _ _ h1.1 hle h2.2]
      _ ≤ Real.exp (V (P.pts i.succ) - V (P.pts i.castSucc)) := by
          linarith [Real.add_one_le_exp (V (P.pts i.succ) - V (P.pts i.castSucc))]
  have hsum_le : (∑ i ∈ S, (V (P.pts i.succ) - V (P.pts i.castSucc))) ≤ V c - V a := by
    have hnn : ∀ i : Fin P.n, 0 ≤ V (P.pts i.succ) - V (P.pts i.castSucc) := fun i ↦
      sub_nonneg.mpr (hV_mono _ _ (P.pts_mem_Icc i.castSucc).1 (P.pts_castSucc_le_succ i)
        (P.pts_mem_Icc i.succ).2)
    calc (∑ i ∈ S, (V (P.pts i.succ) - V (P.pts i.castSucc)))
        ≤ ∑ i : Fin P.n, (V (P.pts i.succ) - V (P.pts i.castSucc)) :=
          Finset.sum_le_univ_sum_of_nonneg hnn
      _ = V c - V a := Order.sum_sub_apply_of_endpoints V P.pts_zero P.pts_last
  calc (∏ i ∈ S, |1 + α (P.pts i.castSucc) (P.pts i.succ)|)
      ≤ ∏ i ∈ S, Real.exp (V (P.pts i.succ) - V (P.pts i.castSucc)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hle_exp i)
    _ = Real.exp (∑ i ∈ S, (V (P.pts i.succ) - V (P.pts i.castSucc))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (V c - V a) := Real.exp_le_exp.mpr hsum_le

/-- **Interval multiplicativity of product integration**: if `a ≤ b ≤ c`, `α` is additive on
consecutive subintervals of `[a, c]`, `|α x y| ≤ V y - V x` for a monotone function `V` that is
right-continuous at `b`, and `HasProductIntegral` holds on `[a, b]` and `[b, c]`, then it holds on
`[a, c]` with limit `L₁ * L₂`. -/
theorem HasProductIntegral.mul_of_le_rightContinuous {α : ℝ → ℝ → ℝ} {a b c L₁ L₂ : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hadd : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ c → α x z = α x y + α y z)
    {V : ℝ → ℝ} (hV_mono : ∀ x y, a ≤ x → x ≤ y → y ≤ c → V x ≤ V y)
    (hbound : ∀ x y, a ≤ x → x ≤ y → y ≤ c → |α x y| ≤ V y - V x)
    (hV_rc : ContinuousWithinAt V (Set.Ici b) b)
    (h₁ : HasProductIntegral α a b L₁) (h₂ : HasProductIntegral α b c L₂) :
    HasProductIntegral α a c (L₁ * L₂) := by
  have haa : α a a = 0 := by
    have := hadd a a a le_rfl le_rfl le_rfl (hab.trans hbc); linarith
  have hbb : α b b = 0 := by
    have := hadd b b b hab le_rfl le_rfl hbc; linarith
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hL1 : L₁ = 1 := h₁.unique (hasProductIntegral_self haa)
    simpa [hL1] using h₂
  rcases eq_or_lt_of_le hbc with rfl | hbc_lt
  · have hL2 : L₂ = 1 := h₂.unique (hasProductIntegral_self hbb)
    simpa [hL2] using h₁
  refine ⟨hab.trans hbc, fun ε hε ↦ ?_⟩
  set M : ℝ := Real.exp (V c - V a)
  have hM_pos : 0 < M := Real.exp_pos _
  have hVac_nn : 0 ≤ V c - V a := sub_nonneg.mpr (hV_mono a c le_rfl (hab.trans hbc) le_rfl)
  set η : ℝ := ε / (4 * M * (V c - V a + 1))
  have hη : 0 < η := by positivity
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hV_rc
  obtain ⟨δV, hδV, hV_close⟩ := hV_rc η hη
  obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 (min 1 (ε / (4 * (|L₂| + 1))))
    (lt_min one_pos (by positivity))
  obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 (ε / (4 * (|L₁| + 1))) (by positivity)
  refine ⟨min δV (min δ₁ δ₂), lt_min hδV (lt_min hδ₁ hδ₂), fun P hmesh ↦ ?_⟩
  have hmeshV : P.mesh < δV := hmesh.trans_le (min_le_left _ _)
  have hmesh1 : P.mesh < δ₁ := hmesh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hmesh2 : P.mesh < δ₂ := hmesh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨k, hklo, hkhi⟩ := P.exists_pts_castSucc_lt_and_le_pts_succ ⟨hab_lt, hbc_lt.le⟩
  set P_L : IntervalSubdivision a b := prefixInsertSubdivision P k hklo hkhi
  set P_R : IntervalSubdivision b c := suffixInsertSubdivision P k hklo hkhi
  have hPL_m : P_L.mesh < δ₁ := (prefixInsertSubdivision_mesh P k hklo hkhi).trans_lt hmesh1
  have hPR_m : P_R.mesh < δ₂ := (suffixInsertSubdivision_mesh P k hklo hkhi).trans_lt hmesh2
  have e₁ := hP₁ P_L hPL_m
  have e₂ := hP₂ P_R hPR_m
  have hPL_abs : |partitionProd α P_L| ≤ |L₁| + 1 := by
    have := (abs_sub_abs_le_abs_sub (partitionProd α P_L) L₁).trans e₁.le
    linarith [min_le_left (1 : ℝ) (ε / (4 * (|L₂| + 1)))]
  have hdiff_LR : |partitionProd α P_L * partitionProd α P_R - L₁ * L₂| < ε / 2 := by
    have hdiff : partitionProd α P_L * partitionProd α P_R - L₁ * L₂ =
        partitionProd α P_L * (partitionProd α P_R - L₂) + (partitionProd α P_L - L₁) * L₂ := by
      ring
    have hbd1 : |partitionProd α P_L * (partitionProd α P_R - L₂)| < ε / 4 := by
      rw [abs_mul]
      have hlt : |partitionProd α P_R - L₂| * |partitionProd α P_L| <
          (ε / (4 * (|L₁| + 1))) * (|L₁| + 1) := by
        rcases eq_or_lt_of_le (abs_nonneg (partitionProd α P_L)) with h0 | hpos
        · rw [← h0, mul_zero]; positivity
        · exact (mul_lt_mul_of_pos_right e₂ hpos).trans_le
            (mul_le_mul_of_nonneg_left hPL_abs (by positivity))
      rw [mul_comm] at hlt
      have : |L₁| + 1 ≠ 0 := by positivity
      have hsimp : ε / (4 * (|L₁| + 1)) * (|L₁| + 1) = ε / 4 := by field_simp
      linarith
    have hbd2 : |(partitionProd α P_L - L₁) * L₂| < ε / 4 := by
      rw [abs_mul]
      have e₁' : |partitionProd α P_L - L₁| < ε / (4 * (|L₂| + 1)) :=
        e₁.trans_le (min_le_right _ _)
      have hlt : |partitionProd α P_L - L₁| * |L₂| < (ε / (4 * (|L₂| + 1))) * (|L₂| + 1) := by
        rcases eq_or_lt_of_le (abs_nonneg L₂) with h0 | hpos
        · rw [← h0, mul_zero]; positivity
        · exact (mul_lt_mul_of_pos_right e₁' hpos).trans_le
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
      have : |L₂| + 1 ≠ 0 := by positivity
      have hsimp : ε / (4 * (|L₂| + 1)) * (|L₂| + 1) = ε / 4 := by field_simp
      linarith
    rw [hdiff]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hcell_split : partitionProd α P - partitionProd α P_L * partitionProd α P_R =
      ((∏ i : Fin k.val,
          (1 + α (P.pts ⟨i.val, by omega⟩) (P.pts ⟨i.val + 1, by omega⟩))) *
        ∏ j : Fin (P.n - (k.val + 1)),
          (1 + α (P.pts ⟨k.val + 1 + j.val, by omega⟩)
            (P.pts ⟨k.val + 1 + j.val + 1, by omega⟩))) *
        ((1 + α (P.pts k.castSucc) (P.pts k.succ)) -
          (1 + α (P.pts k.castSucc) b) * (1 + α b (P.pts k.succ))) := by
    rw [partitionProd_def, prod_fin_split P.n k, partitionProd_prefixInsertSubdivision,
      partitionProd_suffixInsertSubdivision]
    have hp_congr : (∏ i : Fin k.val,
          (1 + α (P.pts (⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ : Fin P.n).castSucc)
            (P.pts (⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ : Fin P.n).succ))) =
        ∏ i : Fin k.val, (1 + α (P.pts ⟨i.val, by omega⟩) (P.pts ⟨i.val + 1, by omega⟩)) :=
      Finset.prod_congr rfl fun _ _ ↦ rfl
    have hs_congr : (∏ j : Fin (P.n - (k.val + 1)),
          (1 + α (P.pts (⟨k.val + 1 + j.val, by omega⟩ : Fin P.n).castSucc)
            (P.pts (⟨k.val + 1 + j.val, by omega⟩ : Fin P.n).succ))) =
        ∏ j : Fin (P.n - (k.val + 1)),
          (1 + α (P.pts ⟨k.val + 1 + j.val, by omega⟩)
            (P.pts ⟨k.val + 1 + j.val + 1, by omega⟩)) :=
      Finset.prod_congr rfl fun _ _ ↦ rfl
    rw [hp_congr, hs_congr]
    ring
  set S : Finset (Fin P.n) := Finset.univ.erase k
  have hS_abs : |((∏ i : Fin k.val,
          (1 + α (P.pts ⟨i.val, by omega⟩) (P.pts ⟨i.val + 1, by omega⟩))) *
        ∏ j : Fin (P.n - (k.val + 1)),
          (1 + α (P.pts ⟨k.val + 1 + j.val, by omega⟩)
            (P.pts ⟨k.val + 1 + j.val + 1, by omega⟩)))| ≤ M := by
    let gAbs : Fin P.n → ℝ := fun i ↦ |1 + α (P.pts i.castSucc) (P.pts i.succ)|
    let S_pre : Finset (Fin P.n) := Finset.univ.filter fun i ↦ i.val < k.val
    let S_suf : Finset (Fin P.n) := Finset.univ.filter fun i ↦ k.val < i.val
    have hdisj : Disjoint S_pre S_suf := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      omega
    have hS_eq : S_pre ∪ S_suf = S := by
      ext i
      simp only [S, S_pre, S_suf, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, true_and, and_true]
      exact ⟨by rintro (h | h) <;> intro heq <;> simp [heq] at h,
        fun hne ↦ lt_or_gt_of_ne fun heq ↦ hne (Fin.ext heq)⟩
    have hpre_prod : (∏ i ∈ S_pre, gAbs i) =
        ∏ i : Fin k.val, |1 + α (P.pts ⟨i.val, by omega⟩) (P.pts ⟨i.val + 1, by omega⟩)| :=
      (Finset.prod_bij (fun (i : Fin k.val) _ ↦ ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin P.n → ℕ) h))
        (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hsuf_prod : (∏ i ∈ S_suf, gAbs i) =
        ∏ j : Fin (P.n - (k.val + 1)),
          |1 + α (P.pts ⟨k.val + 1 + j.val, by omega⟩)
            (P.pts ⟨k.val + 1 + j.val + 1, by omega⟩)| :=
      (Finset.prod_bij
        (fun (j : Fin (P.n - (k.val + 1))) _ ↦
          (⟨k.val + 1 + j.val, by have := j.isLt; omega⟩ : Fin P.n))
        (fun j _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_add_right j.val (Nat.lt_succ_self k.val)⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg (Fin.val : Fin P.n → ℕ) h)))
        (fun i hi ↦ ⟨⟨i.val - (k.val + 1), by
            have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩, Finset.mem_univ _,
          Fin.ext (Nat.add_sub_of_le (Finset.mem_filter.mp hi).2)⟩)
        (fun _ _ ↦ rfl)).symm
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod, ← hpre_prod, ← hsuf_prod,
      ← Finset.prod_union hdisj, hS_eq]
    exact abs_prod_subset_le_exp P hV_mono hbound S
  have hcell_add :
      (1 + α (P.pts k.castSucc) (P.pts k.succ)) -
        (1 + α (P.pts k.castSucc) b) * (1 + α b (P.pts k.succ)) =
      -(α (P.pts k.castSucc) b * α b (P.pts k.succ)) := by
    have h1 := P.pts_mem_Icc k.castSucc
    have h2 := P.pts_mem_Icc k.succ
    rw [hadd _ b _ h1.1 hklo.le hkhi h2.2]
    ring
  have hcell_bd :
      |(1 + α (P.pts k.castSucc) (P.pts k.succ)) -
        (1 + α (P.pts k.castSucc) b) * (1 + α b (P.pts k.succ))| ≤
      (V c - V a) * (V (P.pts k.succ) - V b) := by
    rw [hcell_add, abs_neg, abs_mul]
    have h1 := P.pts_mem_Icc k.castSucc
    have h2 := P.pts_mem_Icc k.succ
    have hL : |α (P.pts k.castSucc) b| ≤ V c - V a := by
      calc |α (P.pts k.castSucc) b|
          ≤ V b - V (P.pts k.castSucc) := hbound _ _ h1.1 hklo.le hbc_lt.le
        _ ≤ V c - V a :=
          sub_le_sub (hV_mono b c hab_lt.le hbc_lt.le le_rfl)
            (hV_mono a (P.pts k.castSucc) le_rfl h1.1 h1.2)
    have hR : |α b (P.pts k.succ)| ≤ V (P.pts k.succ) - V b :=
      hbound _ _ hab_lt.le hkhi h2.2
    exact mul_le_mul hL hR (abs_nonneg _) hVac_nn
  have hV_dist : dist (P.pts k.succ) b < δV := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hkhi)]
    calc P.pts k.succ - b ≤ P.pts k.succ - P.pts k.castSucc := sub_le_sub_left hklo.le _
      _ ≤ P.mesh := P.sub_le_mesh k
      _ < δV := hmeshV
  have hV_eta : V (P.pts k.succ) - V b < η := by
    have hlt := hV_close hkhi hV_dist
    rw [Real.dist_eq] at hlt
    exact (le_abs_self _).trans_lt hlt
  have hsplit_lt : |partitionProd α P - partitionProd α P_L * partitionProd α P_R| < ε / 2 := by
    rw [hcell_split, abs_mul]
    calc _ ≤ M * ((V c - V a) * (V (P.pts k.succ) - V b)) :=
          mul_le_mul hS_abs hcell_bd (abs_nonneg _) hM_pos.le
      _ < M * ((V c - V a + 1) * η) := by
          apply mul_lt_mul_of_pos_left _ hM_pos
          have hnn : 0 ≤ V (P.pts k.succ) - V b :=
            sub_nonneg.mpr (hV_mono b (P.pts k.succ) hab_lt.le hkhi (P.pts_mem_Icc k.succ).2)
          exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnn).trans_lt
            (mul_lt_mul_of_pos_left hV_eta (by linarith))
      _ < ε / 2 := by
          dsimp only [η]
          have hnz : V c - V a + 1 ≠ 0 := by linarith
          have hM0 : M ≠ 0 := hM_pos.ne'
          calc M * ((V c - V a + 1) * (ε / (4 * M * (V c - V a + 1)))) = ε / 4 := by field_simp
            _ < ε / 2 := by linarith
  calc |partitionProd α P - L₁ * L₂|
      ≤ |partitionProd α P - partitionProd α P_L * partitionProd α P_R| +
          |partitionProd α P_L * partitionProd α P_R - L₁ * L₂| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hsplit_lt hdiff_LR
    _ = ε := by ring

private lemma measure_Ioc_lt_top (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (x y : ℝ) :
    ν (Ioc x y) < ⊤ :=
  (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top

private lemma measureReal_Ioc_rightContinuous (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    (a b : ℝ) : ContinuousWithinAt (fun t ↦ ν.real (Ioc a t)) (Set.Ici b) b := by
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hfin : ν (Ioc b (b + 1)) ≠ ⊤ := (measure_Ioc_lt_top ν b (b + 1)).ne
  have hinter : (⋂ n : ℕ, Ioc b (b + 1 / ((n : ℝ) + 1))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall, not_and, not_le]
    by_cases hbx : b < x
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hbx : (0 : ℝ) < x - b)
      exact ⟨n, fun _ ↦ by linarith⟩
    · exact ⟨0, fun h ↦ absurd h hbx⟩
  have h0_fin : ν (Ioc b (b + 1 / ((0 : ℕ) + 1))) ≠ ⊤ := by
    norm_num
    exact hfin
  have htend : Tendsto (fun n : ℕ ↦ ν (Ioc b (b + 1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    let s : ℕ → Set ℝ := fun n ↦ Ioc b (b + 1 / ((n : ℝ) + 1))
    have h0 := tendsto_measure_iInter_atTop (μ := ν) (s := s)
      (fun _ ↦ nullMeasurableSet_Ioc)
      (fun m n hmn ↦ Ioc_subset_Ioc_right (by
        have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
        linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) hle]))
      ⟨0, h0_fin⟩
    simpa only [s, hinter, Function.comp_def, measure_empty] using h0
  rw [ENNReal.tendsto_atTop_zero] at htend
  obtain ⟨N, hN⟩ := htend (ENNReal.ofReal (ε / 2)) (by positivity)
  set δ : ℝ := min 1 (1 / ((N : ℝ) + 1))
  refine ⟨δ, lt_min one_pos (by positivity), fun {t} ht hdist ↦ ?_⟩
  rcases le_or_gt t a with hta | hat
  · have hba : b ≤ a := ht.trans hta
    simp [Ioc_eq_empty (not_lt.mpr hta), Ioc_eq_empty (not_lt.mpr hba), hε]
  · have hbt_lt : t - b < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht)] at hdist
      exact hdist
    have hIoc_sub : Ioc b t ⊆ Ioc b (b + 1 / ((N : ℝ) + 1)) :=
      Ioc_subset_Ioc_right (by linarith [min_le_right (1 : ℝ) (1 / ((N : ℝ) + 1))])
    have hmeas_bt : ν (Ioc b t) ≤ ENNReal.ofReal (ε / 2) :=
      (measure_mono hIoc_sub).trans (hN N le_rfl)
    have hreal_bt : ν.real (Ioc b t) ≤ ε / 2 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_bt).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    rcases le_or_gt a b with hab | hba
    · have hunion : Ioc a t = Ioc a b ∪ Ioc b t := (Ioc_union_Ioc_eq_Ioc hab ht).symm
      have hdiff : ν.real (Ioc a t) - ν.real (Ioc a b) = ν.real (Ioc b t) := by
        rw [hunion, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (measure_Ioc_lt_top ν a b).ne (measure_Ioc_lt_top ν b t).ne]
        ring
      rw [Real.dist_eq, hdiff, abs_of_nonneg measureReal_nonneg]
      linarith
    · have hIb : ν.real (Ioc a b) = 0 := by simp [Ioc_eq_empty (not_lt.mpr hba.le)]
      have hsub : Ioc a t ⊆ Ioc b t := Ioc_subset_Ioc_left hba.le
      rw [Real.dist_eq, hIb, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact ((measureReal_mono hsub (measure_Ioc_lt_top ν b t).ne).trans hreal_bt).trans_lt
        (by linarith)

/-- **Interval multiplicativity for Lebesgue–Stieltjes measure integrators**: for a locally finite
measure `ν` and a measurable bounded integrand `h` on `(a, c]`, `HasProductIntegral` is
multiplicative across `[a, b]` and `[b, c]`. -/
theorem HasProductIntegral.mul_of_measure (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {h : ℝ → ℝ} {a b c L₁ L₂ M : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hh_meas : AEStronglyMeasurable h (ν.restrict (Ioc a c)))
    (hh_bd : ∀ x ∈ Ioc a c, |h x| ≤ M)
    (h₁ : HasProductIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a b L₁)
    (h₂ : HasProductIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) b c L₂) :
    HasProductIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a c (L₁ * L₂) := by
  have hint_ac : IntegrableOn h (Ioc a c) ν :=
    IntegrableOn.of_bound (measure_Ioc_lt_top ν a c) hh_meas (C := max M 0)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all ν fun x hx ↦ by
        simpa [Real.norm_eq_abs] using (hh_bd x hx).trans (le_max_left M 0)))
  have hadd : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ c →
      (∫ t in Ioc x z, h t ∂ν) = (∫ t in Ioc x y, h t ∂ν) + ∫ t in Ioc y z, h t ∂ν := by
    intro x y z hax hxy hyz hzc
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_ac.mono_set (Ioc_subset_Ioc hax (hyz.trans hzc)))
      (hint_ac.mono_set (Ioc_subset_Ioc (hax.trans hxy) hzc)),
      Ioc_union_Ioc_eq_Ioc hxy hyz]
  let V : ℝ → ℝ := fun t ↦ max M 0 * ν.real (Ioc a t)
  have hV_mono : ∀ x y, a ≤ x → x ≤ y → y ≤ c → V x ≤ V y := fun x y _ hxy _ ↦
    mul_le_mul_of_nonneg_left (measureReal_mono (Ioc_subset_Ioc_right hxy)
      (measure_Ioc_lt_top ν a y).ne) (le_max_right M 0)
  have hbound : ∀ x y, a ≤ x → x ≤ y → y ≤ c →
      |∫ t in Ioc x y, h t ∂ν| ≤ V y - V x := by
    intro x y hax hxy hyc
    have hnorm : ‖∫ t in Ioc x y, h t ∂ν‖ ≤ max M 0 * ν.real (Ioc x y) := by
      refine norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top ν x y) fun t ht ↦ ?_
      have htac : t ∈ Ioc a c := Ioc_subset_Ioc hax hyc ht
      simpa [Real.norm_eq_abs] using (hh_bd t htac).trans (le_max_left M 0)
    have hunion : Ioc a y = Ioc a x ∪ Ioc x y := (Ioc_union_Ioc_eq_Ioc hax hxy).symm
    have hdiff : ν.real (Ioc a y) - ν.real (Ioc a x) = ν.real (Ioc x y) := by
      rw [hunion, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (measure_Ioc_lt_top ν a x).ne (measure_Ioc_lt_top ν x y).ne]
      ring
    rw [Real.norm_eq_abs] at hnorm
    calc |∫ t in Ioc x y, h t ∂ν| ≤ max M 0 * ν.real (Ioc x y) := hnorm
      _ = V y - V x := by dsimp only [V]; rw [← hdiff]; ring
  have hV_rc : ContinuousWithinAt V (Set.Ici b) b :=
    continuousWithinAt_const.mul (measureReal_Ioc_rightContinuous ν a b)
  exact HasProductIntegral.mul_of_le_rightContinuous hab hbc hadd hV_mono hbound hV_rc h₁ h₂

/-- **Interval multiplicativity for signed-measure integrators**: for `μ : SignedMeasure ℝ` and a
measurable bounded integrand `h` on `(a, c]`, `HasProductIntegral` of
`u v ↦ ∫ x in Ioc u v, h x ∂μ⁺ - ∫ x in Ioc u v, h x ∂μ⁻` is multiplicative across `[a, b]` and
`[b, c]`. -/
theorem HasProductIntegral.mul_of_signedMeasure (μ : SignedMeasure ℝ) {h : ℝ → ℝ}
    {a b c L₁ L₂ M : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hh_meas : AEStronglyMeasurable h (μ.totalVariation.restrict (Ioc a c)))
    (hh_bd : ∀ x ∈ Ioc a c, |h x| ≤ M)
    (h₁ : HasProductIntegral (fun u v ↦
      (∫ x in Ioc u v, h x ∂μ.toJordanDecomposition.posPart) -
        ∫ x in Ioc u v, h x ∂μ.toJordanDecomposition.negPart) a b L₁)
    (h₂ : HasProductIntegral (fun u v ↦
      (∫ x in Ioc u v, h x ∂μ.toJordanDecomposition.posPart) -
        ∫ x in Ioc u v, h x ∂μ.toJordanDecomposition.negPart) b c L₂) :
    HasProductIntegral (fun u v ↦
      (∫ x in Ioc u v, h x ∂μ.toJordanDecomposition.posPart) -
        ∫ x in Ioc u v, h x ∂μ.toJordanDecomposition.negPart) a c (L₁ * L₂) := by
  let νp := μ.toJordanDecomposition.posPart
  let νn := μ.toJordanDecomposition.negPart
  have hle_p : νp ≤ μ.totalVariation := Measure.le_add_right le_rfl
  have hle_n : νn ≤ μ.totalVariation := Measure.le_add_left le_rfl
  have hint_p : IntegrableOn h (Ioc a c) νp :=
    IntegrableOn.of_bound (measure_lt_top νp (Ioc a c))
      (hh_meas.mono_measure (Measure.restrict_mono_measure hle_p (Ioc a c))) (C := max M 0)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all νp fun x hx ↦ by
        simpa [Real.norm_eq_abs] using (hh_bd x hx).trans (le_max_left M 0)))
  have hint_n : IntegrableOn h (Ioc a c) νn :=
    IntegrableOn.of_bound (measure_lt_top νn (Ioc a c))
      (hh_meas.mono_measure (Measure.restrict_mono_measure hle_n (Ioc a c))) (C := max M 0)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all νn fun x hx ↦ by
        simpa [Real.norm_eq_abs] using (hh_bd x hx).trans (le_max_left M 0)))
  have hadd : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ c →
      ((∫ t in Ioc x z, h t ∂νp) - ∫ t in Ioc x z, h t ∂νn) =
        ((∫ t in Ioc x y, h t ∂νp) - ∫ t in Ioc x y, h t ∂νn) +
          ((∫ t in Ioc y z, h t ∂νp) - ∫ t in Ioc y z, h t ∂νn) := by
    intro x y z hax hxy hyz hzc
    have hp : (∫ t in Ioc x z, h t ∂νp) = (∫ t in Ioc x y, h t ∂νp) + ∫ t in Ioc y z, h t ∂νp := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_p.mono_set (Ioc_subset_Ioc hax (hyz.trans hzc)))
        (hint_p.mono_set (Ioc_subset_Ioc (hax.trans hxy) hzc)), Ioc_union_Ioc_eq_Ioc hxy hyz]
    have hn : (∫ t in Ioc x z, h t ∂νn) = (∫ t in Ioc x y, h t ∂νn) + ∫ t in Ioc y z, h t ∂νn := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_n.mono_set (Ioc_subset_Ioc hax (hyz.trans hzc)))
        (hint_n.mono_set (Ioc_subset_Ioc (hax.trans hxy) hzc)), Ioc_union_Ioc_eq_Ioc hxy hyz]
    rw [hp, hn]; ring
  let V : ℝ → ℝ := fun t ↦ max M 0 * μ.totalVariation.real (Ioc a t)
  have hV_mono : ∀ x y, a ≤ x → x ≤ y → y ≤ c → V x ≤ V y := fun x y _ hxy _ ↦
    mul_le_mul_of_nonneg_left (measureReal_mono (Ioc_subset_Ioc_right hxy)
      (measure_lt_top _ _).ne) (le_max_right M 0)
  have hbound : ∀ x y, a ≤ x → x ≤ y → y ≤ c →
      |(∫ t in Ioc x y, h t ∂νp) - ∫ t in Ioc x y, h t ∂νn| ≤ V y - V x := by
    intro x y hax hxy hyc
    have hnp : ‖∫ t in Ioc x y, h t ∂νp‖ ≤ max M 0 * νp.real (Ioc x y) := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top νp (Ioc x y)) fun t ht ↦ ?_
      simpa [Real.norm_eq_abs] using (hh_bd t (Ioc_subset_Ioc hax hyc ht)).trans (le_max_left M 0)
    have hnn : ‖∫ t in Ioc x y, h t ∂νn‖ ≤ max M 0 * νn.real (Ioc x y) := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top νn (Ioc x y)) fun t ht ↦ ?_
      simpa [Real.norm_eq_abs] using (hh_bd t (Ioc_subset_Ioc hax hyc ht)).trans (le_max_left M 0)
    rw [Real.norm_eq_abs] at hnp hnn
    have htv : νp.real (Ioc x y) + νn.real (Ioc x y) = μ.totalVariation.real (Ioc x y) := by
      rw [SignedMeasure.totalVariation, measureReal_add_apply]
    have hunion : Ioc a y = Ioc a x ∪ Ioc x y := (Ioc_union_Ioc_eq_Ioc hax hxy).symm
    have hdiff : μ.totalVariation.real (Ioc a y) - μ.totalVariation.real (Ioc a x) =
        μ.totalVariation.real (Ioc x y) := by
      rw [hunion, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (measure_lt_top _ _).ne (measure_lt_top _ _).ne]
      ring
    calc |(∫ t in Ioc x y, h t ∂νp) - ∫ t in Ioc x y, h t ∂νn|
        ≤ |∫ t in Ioc x y, h t ∂νp| + |∫ t in Ioc x y, h t ∂νn| := abs_sub _ _
      _ ≤ max M 0 * νp.real (Ioc x y) + max M 0 * νn.real (Ioc x y) := add_le_add hnp hnn
      _ = max M 0 * μ.totalVariation.real (Ioc x y) := by rw [← mul_add, htv]
      _ = V y - V x := by dsimp only [V]; rw [← hdiff]; ring
  have hV_rc : ContinuousWithinAt V (Set.Ici b) b :=
    continuousWithinAt_const.mul (measureReal_Ioc_rightContinuous μ.totalVariation a b)
  exact HasProductIntegral.mul_of_le_rightContinuous hab hbc hadd hV_mono hbound hV_rc h₁ h₂

/-- `productIntegral` is multiplicative across `[a, b]` and `[b, c]` whenever `a ≤ b ≤ c`, `α` is
additive, bounded by increments of a monotone `V` right-continuous at `b`, and integrable on both
subintervals. -/
theorem productIntegral_mul {α : ℝ → ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hadd : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ c → α x z = α x y + α y z)
    {V : ℝ → ℝ} (hV_mono : ∀ x y, a ≤ x → x ≤ y → y ≤ c → V x ≤ V y)
    (hbound : ∀ x y, a ≤ x → x ≤ y → y ≤ c → |α x y| ≤ V y - V x)
    (hV_rc : ContinuousWithinAt V (Set.Ici b) b)
    (h₁ : ∃ L₁, HasProductIntegral α a b L₁) (h₂ : ∃ L₂, HasProductIntegral α b c L₂) :
    productIntegral α a c = productIntegral α a b * productIntegral α b c := by
  obtain ⟨L₁, hL₁⟩ := h₁
  obtain ⟨L₂, hL₂⟩ := h₂
  rw [hL₁.productIntegral_eq, hL₂.productIntegral_eq,
    (hL₁.mul_of_le_rightContinuous hab hbc hadd hV_mono hbound hV_rc hL₂).productIntegral_eq]

end Multiplicativity

/-! ### Continuous monotone integrators: exponential evaluation -/

section ContinuousMonotone

private lemma sub_half_sq_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt φ ((1 + t)⁻¹ - 1 + t) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [show (0 : ℝ) ≤ t from ht]
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
      ((hasDerivAt_id' t).const_add (1 : ℝ)).log ht1
    change HasDerivAt φ ((1 + t)⁻¹ - 1 + t) t
    exact ((hlog.sub (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
      (by norm_num)
  have hmono : MonotoneOn φ (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ((ContinuousOn.log ?_ ?_).sub continuousOn_id).add
        ((continuousOn_pow 2).div_const 2)
      · exact continuousOn_const.add continuousOn_id
      · intro t ht; linarith [show (0 : ℝ) ≤ t from ht]
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : (0 : ℝ) ≤ t := le_of_lt ht
      rw [(hderiv t ht_pos).deriv]
      have : 0 < 1 + t := by linarith
      have hid : (1 + t)⁻¹ - 1 + t = t ^ 2 / (1 + t) := by field_simp; ring
      rw [hid]
      positivity
  have h0 : φ 0 ≤ φ x := hmono self_mem_Ici hx hx
  dsimp only [φ] at h0
  norm_num at h0
  linarith

private lemma sub_log_one_add_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.log (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  linarith [Real.log_le_sub_one_of_pos h1]

/-- For a monotone continuous function `A` on `[a, b]` (`a ≤ b`), the product integral of
increments `u v ↦ A v - A u` equals `Real.exp (A b - A a)`. -/
theorem hasProductIntegral_sub_of_continuousOn {A : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn A (Set.Icc a b)) (hcont : ContinuousOn A (Set.Icc a b)) :
    HasProductIntegral (fun u v ↦ A v - A u) a b (Real.exp (A b - A a)) := by
  refine ⟨hab, fun ε hε ↦ ?_⟩
  have huc : UniformContinuousOn A (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  have hexp_cont : ContinuousAt Real.exp (A b - A a) := Real.continuous_exp.continuousAt
  rw [Metric.continuousAt_iff] at hexp_cont
  obtain ⟨η, hη, hη_close⟩ := hexp_cont ε hε
  set K : ℝ := A b - A a + 1
  have hK_pos : 0 < K := by
    have hle := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have : 0 ≤ A b - A a := sub_nonneg.mpr hle
    linarith
  set θ : ℝ := min η (η / K)
  have hθ_pos : 0 < θ := lt_min hη (by positivity)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_close⟩ := huc θ hθ_pos
  refine ⟨δ, hδ, fun P hmesh ↦ ?_⟩
  have hd_nn : ∀ i : Fin P.n, 0 ≤ A (P.pts i.succ) - A (P.pts i.castSucc) := fun i ↦
    sub_nonneg.mpr (hmono (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ)
      (P.pts_castSucc_le_succ i))
  have hd_lt : ∀ i : Fin P.n, A (P.pts i.succ) - A (P.pts i.castSucc) < θ := fun i ↦ by
    have hdist : dist (P.pts i.succ) (P.pts i.castSucc) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (P.sub_nonneg_pts i)]
      exact (P.sub_le_mesh i).trans_lt hmesh
    have hA := hδ_close (P.pts i.succ) (P.pts_mem_Icc i.succ)
      (P.pts i.castSucc) (P.pts_mem_Icc i.castSucc) hdist
    rw [Real.dist_eq, abs_of_nonneg (hd_nn i)] at hA
    exact hA
  have hprod_exp : partitionProd (fun u v ↦ A v - A u) P =
      Real.exp (∑ i : Fin P.n, Real.log (1 + (A (P.pts i.succ) - A (P.pts i.castSucc)))) := by
    rw [partitionProd_def, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpos : 0 < 1 + (A (P.pts i.succ) - A (P.pts i.castSucc)) := by linarith [hd_nn i]
    exact (Real.exp_log hpos).symm
  set Slog : ℝ := ∑ i : Fin P.n, Real.log (1 + (A (P.pts i.succ) - A (P.pts i.castSucc)))
  have hS_tel : (∑ i : Fin P.n, (A (P.pts i.succ) - A (P.pts i.castSucc))) = A b - A a :=
    Order.sum_sub_apply_of_endpoints A P.pts_zero P.pts_last
  have hgap_nn : 0 ≤ (A b - A a) - Slog := by
    rw [← hS_tel, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ ↦ sub_log_one_add_nonneg (hd_nn i)
  have hgap_lt : (A b - A a) - Slog < η := by
    have h1 : (A b - A a) - Slog ≤
        (1 / 2 : ℝ) * ∑ i : Fin P.n, (A (P.pts i.succ) - A (P.pts i.castSucc)) ^ 2 := by
      rw [← hS_tel, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      linarith [sub_half_sq_le_log_one_add (hd_nn i)]
    have h2 : (∑ i : Fin P.n, (A (P.pts i.succ) - A (P.pts i.castSucc)) ^ 2) ≤
        θ * (A b - A a) := by
      rw [← hS_tel, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : (A (P.pts i.succ) - A (P.pts i.castSucc)) ^ 2 =
          (A (P.pts i.succ) - A (P.pts i.castSucc)) *
            (A (P.pts i.succ) - A (P.pts i.castSucc)) := sq _
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (hd_lt i).le (hd_nn i)
    have hnn_ab : 0 ≤ A b - A a :=
      sub_nonneg.mpr (hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
    have h3 : θ * (A b - A a) ≤ (η / K) * (A b - A a) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hnn_ab
    have h4 : (η / K) * (A b - A a) < η := by
      have hlt : A b - A a < K := by dsimp only [K]; linarith
      calc (η / K) * (A b - A a) = η * ((A b - A a) / K) := by ring
        _ < η * 1 := mul_lt_mul_of_pos_left ((div_lt_one hK_pos).mpr hlt) hη
        _ = η := mul_one η
    linarith
  have hS_dist : dist Slog (A b - A a) < η := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hgap_nn]
    exact hgap_lt
  rw [hprod_exp]
  simpa [Real.dist_eq] using hη_close hS_dist

/-- Evaluation of `productIntegral (fun u v ↦ A v - A u) a b` for continuous monotone `A` on
`[a, b]`. -/
theorem productIntegral_sub_of_continuousOn {A : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn A (Set.Icc a b)) (hcont : ContinuousOn A (Set.Icc a b)) :
    productIntegral (fun u v ↦ A v - A u) a b = Real.exp (A b - A a) :=
  (hasProductIntegral_sub_of_continuousOn hab hmono hcont).productIntegral_eq

end ContinuousMonotone

/-! ### Finite-atomic integrators and Lebesgue–Stieltjes evaluation -/

section AtomicEvaluations

private noncomputable def minSep (S : Finset ℝ) : ℝ :=
  let diffs := (S.product S).filter (fun p ↦ p.1 < p.2)
  if h : diffs.Nonempty then
    diffs.inf' h (fun p ↦ p.2 - p.1)
  else 1

private lemma minSep_pos (S : Finset ℝ) : 0 < minSep S := by
  dsimp only [minSep]
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro p hp
    exact sub_pos.mpr (Finset.mem_filter.mp hp).2
  · exact one_pos

private lemma minSep_le_sub {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) :
    minSep S ≤ y - x := by
  dsimp only [minSep]
  have hmem : (x, y) ∈ (S.product S).filter (fun p ↦ p.1 < p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  have hne : ((S.product S).filter (fun p ↦ p.1 < p.2)).Nonempty := ⟨(x, y), hmem⟩
  rw [dite_eq_left hne]
  exact Finset.inf'_le (fun p : ℝ × ℝ ↦ p.2 - p.1) hmem

/-- Exact finite-product evaluation for discrete jump sums over a finite support `S : Finset ℝ`:
once `P.mesh < minSep (S.filter (a < · ≤ b))`, every cell `(t_i, t_{i+1}]` contains at most one jump
point, so `partitionProd` equals `∏ x ∈ S.filter (a < · ≤ b), (1 + f x)` identically. -/
theorem hasProductIntegral_sum_finset (S : Finset ℝ) (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    HasProductIntegral (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), f x) a b
      (∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ b), (1 + f x)) := by
  classical
  let S_ab : Finset ℝ := S.filter (fun x ↦ a < x ∧ x ≤ b)
  refine ⟨hab, fun ε hε ↦ ⟨minSep S_ab, minSep_pos S_ab, fun P hmesh ↦ ?_⟩⟩
  have h_at_most_one : ∀ (i : Fin P.n) {x y : ℝ},
      x ∈ S_ab → y ∈ S_ab →
      P.pts i.castSucc < x → x ≤ P.pts i.succ →
      P.pts i.castSucc < y → y ≤ P.pts i.succ → x = y := by
    intro i x y hx hy hxi1 hxi2 hyi1 hyi2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := minSep_le_sub hx hy hlt
      have : y - x < P.pts i.succ - P.pts i.castSucc := by linarith
      linarith [P.sub_le_mesh i]
    · have h1 := minSep_le_sub hy hx hgt
      have : x - y < P.pts i.succ - P.pts i.castSucc := by linarith
      linarith [P.sub_le_mesh i]
  have hcell_assign : ∀ x ∈ S_ab, ∃! i : Fin P.n,
      P.pts i.castSucc < x ∧ x ≤ P.pts i.succ := fun x hx ↦
    P.isIntervalSubdivision.existsUnique_mem_Ioc (Finset.mem_filter.mp hx).2
  let idx : ∀ x ∈ S_ab, Fin P.n := fun x hx ↦ Classical.choose (hcell_assign x hx)
  have hidx_mem : ∀ x (hx : x ∈ S_ab),
      P.pts (idx x hx).castSucc < x ∧ x ≤ P.pts (idx x hx).succ := fun x hx ↦
    (Classical.choose_spec (hcell_assign x hx)).1
  have hidx_uniq : ∀ x (hx : x ∈ S_ab) (i : Fin P.n),
      P.pts i.castSucc < x → x ≤ P.pts i.succ → idx x hx = i := fun x hx i h1 h2 ↦
    ((Classical.choose_spec (hcell_assign x hx)).2 i ⟨h1, h2⟩).symm
  let g : Fin P.n → ℝ := fun i ↦
    1 + ∑ x ∈ S.filter (fun x ↦ P.pts i.castSucc < x ∧ x ≤ P.pts i.succ), f x
  let J : Finset (Fin P.n) := S_ab.attach.image fun p ↦ idx p.val p.property
  have hother : ∀ i ∈ Finset.univ, i ∉ J → g i = 1 := by
    intro i _ hiJ
    dsimp only [g]
    have hemp : S.filter (fun x ↦ P.pts i.castSucc < x ∧ x ≤ P.pts i.succ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hxi
      have hxab : x ∈ S_ab := Finset.mem_filter.mpr
        ⟨hx, (P.pts_mem_Icc i.castSucc).1.trans_lt hxi.1,
          hxi.2.trans (P.pts_mem_Icc i.succ).2⟩
      exact hiJ (Finset.mem_image.mpr
        ⟨⟨x, hxab⟩, Finset.mem_attach _ _, hidx_uniq x hxab i hxi.1 hxi.2⟩)
    rw [hemp, Finset.sum_empty, add_zero]
  have hmatch : ∀ x (hx : x ∈ S_ab), 1 + f x = g (idx x hx) := by
    intro x hx
    dsimp only [g]
    have hfilt : S.filter (fun y ↦ P.pts (idx x hx).castSucc < y ∧ y ≤ P.pts (idx x hx).succ) =
        {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hyS, hy1, hy2⟩
        have hyab : y ∈ S_ab := Finset.mem_filter.mpr
          ⟨hyS, (P.pts_mem_Icc (idx x hx).castSucc).1.trans_lt hy1,
            hy2.trans (P.pts_mem_Icc (idx x hx).succ).2⟩
        exact (h_at_most_one (idx x hx) hx hyab (hidx_mem x hx).1 (hidx_mem x hx).2 hy1 hy2).symm
      · intro hy
        rw [hy]
        exact ⟨(Finset.mem_filter.mp hx).1, hidx_mem x hx⟩
    rw [hfilt, Finset.sum_singleton]
  have hsub : (∏ i ∈ J, g i) = ∏ i : Fin P.n, g i :=
    Finset.prod_subset (Finset.subset_univ J) hother
  have hbij : (∏ x ∈ S_ab, (1 + f x)) = ∏ i ∈ J, g i := by
    refine Finset.prod_bij (fun x hx ↦ idx x hx)
      (fun x hx ↦ Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ h_at_most_one (idx x₁ hx₁) hx₁ hx₂
        (hidx_mem x₁ hx₁).1 (hidx_mem x₁ hx₁).2
        (heq ▸ (hidx_mem x₂ hx₂).1) (heq ▸ (hidx_mem x₂ hx₂).2))
      (fun i hi ↦ by
        obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨x, hx, rfl⟩)
      hmatch
  have heq : (∏ x ∈ S_ab, (1 + f x)) = partitionProd
      (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), f x) P := by
    rw [hbij, hsub, partitionProd_def]
  rw [← heq, sub_self, abs_zero]
  exact hε

/-- `productIntegral` evaluation of discrete jump sums over a finite support `S : Finset ℝ`. -/
theorem productIntegral_sum_finset (S : Finset ℝ) (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    productIntegral (fun u v ↦ ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), f x) a b =
      ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ b), (1 + f x) :=
  (hasProductIntegral_sum_finset S f hab).productIntegral_eq

private lemma abs_le_fold_max (h : ℝ → ℝ) (F : Finset ℝ) {x : ℝ} (hx : x ∈ F) :
    |h x| ≤ F.fold max 0 fun y ↦ |h y| := by
  induction F using Finset.induction with
  | empty => simp at hx
  | @insert y s hny ih =>
    rw [Finset.fold_insert hny]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

private lemma integrableOn_finset_of_locallyFinite (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    (h : ℝ → ℝ) (F : Finset ℝ) : IntegrableOn h (F : Set ℝ) ν := by
  classical
  have hmeas_sum : Measurable (fun x : ℝ ↦ ∑ y ∈ F, if x = y then h y else 0) :=
    Finset.measurable_sum F fun y _ ↦
      Measurable.ite (measurableSet_singleton y) measurable_const measurable_const
  have hae : (fun x : ℝ ↦ ∑ y ∈ F, if x = y then h y else 0) =ᵐ[ν.restrict F] h := by
    rw [Filter.EventuallyEq, ae_restrict_iff' F.measurableSet]
    refine ae_of_all ν fun x hx ↦ ?_
    have hxF : x ∈ F := Finset.mem_coe.mp hx
    rw [Finset.sum_eq_single x (fun y _ hne ↦ ite_eq_right hne.symm)
      (fun hnx ↦ absurd hxF hnx), ite_eq_left rfl]
  have hmeas : AEStronglyMeasurable h (ν.restrict F) :=
    hmeas_sum.aestronglyMeasurable.congr hae
  have hν_fin : ν (F : Set ℝ) < ⊤ := by
    have hcov : (F : Set ℝ) = ⋃ x ∈ F, ({x} : Set ℝ) := by ext x; simp
    rw [hcov]
    exact lt_of_le_of_lt (measure_biUnion_finset_le _ _)
      (ENNReal.sum_lt_top.mpr fun x _ ↦ isCompact_singleton.measure_lt_top)
  refine IntegrableOn.of_bound hν_fin hmeas (C := F.fold max 0 fun y ↦ |h y|) ?_
  rw [ae_restrict_iff' F.measurableSet]
  refine ae_of_all ν fun x hx ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_le_fold_max h F (Finset.mem_coe.mp hx)

/-- Exact finite-sum reduction of the Lebesgue–Stieltjes integral `∫ x in Ioc u v, h x ∂ν` when `ν`
is locally finite and supported on `S : Finset ℝ` over `Ioc a b`. -/
theorem setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {S : Finset ℝ} {a b u v : ℝ} (hau : a ≤ u) (hvb : v ≤ b)
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) (h : ℝ → ℝ) :
    ∫ x in Ioc u v, h x ∂ν = ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), ν.real {x} * h x := by
  let F : Finset ℝ := S.filter (fun x ↦ u < x ∧ x ≤ v)
  have hsub : Ioc u v ⊆ Ioc a b := Ioc_subset_Ioc hau hvb
  have hnull : ν (Ioc u v \ (F : Set ℝ)) = 0 := by
    refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hsupp
    refine ⟨hsub hx1, fun hxS ↦ hx2 ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxS, hx1⟩)
  have hF_sub : (F : Set ℝ) ⊆ Ioc u v := fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hae_set : (F : Set ℝ) =ᵐ[ν] Ioc u v := by
    rw [ae_eq_set]
    exact ⟨by simp [sdiff_eq_empty.mpr hF_sub], hnull⟩
  rw [← setIntegral_congr_set hae_set,
    setIntegral_finset F (integrableOn_finset_of_locallyFinite ν h F)]
  dsimp only [F]
  refine Finset.sum_congr rfl fun x _ ↦ smul_eq_mul _ _

/-- Exact finite-product evaluation of `HasProductIntegral` for a locally finite measure `ν`
supported on `S : Finset ℝ` over `Ioc a b`. -/
theorem hasProductIntegral_integral_of_measure_sdiff_eq_zero (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {S : Finset ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) (h : ℝ → ℝ) :
    HasProductIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a b
      (∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ b), (1 + h x * ν.real {x})) := by
  have hcongr : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      (∫ x in Ioc u v, h x ∂ν) =
        ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), (h x * ν.real {x}) := by
    intro u v hau _ hvb
    rw [setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero ν hau hvb hsupp h]
    refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  exact (hasProductIntegral_congr hcongr).mpr
    (hasProductIntegral_sum_finset S (fun x ↦ h x * ν.real {x}) hab)

/-- Exact finite-product evaluation of `productIntegral` for a locally finite measure `ν` supported
on `S : Finset ℝ` over `Ioc a b`. -/
theorem productIntegral_integral_of_measure_sdiff_eq_zero (ν : Measure ℝ)
    [IsLocallyFiniteMeasure ν] {S : Finset ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp : ν (Ioc a b \ (S : Set ℝ)) = 0) (h : ℝ → ℝ) :
    productIntegral (fun u v ↦ ∫ x in Ioc u v, h x ∂ν) a b =
      ∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ b), (1 + h x * ν.real {x}) :=
  (hasProductIntegral_integral_of_measure_sdiff_eq_zero ν hab hsupp h).productIntegral_eq

/-- Exact finite-product evaluation of `HasProductIntegral` for a `SignedMeasure ℝ` whose total
variation is supported on `S : Finset ℝ` over `Ioc a b`. -/
theorem hasProductIntegral_signedMeasure_of_totalVariation_sdiff_eq_zero (μ : SignedMeasure ℝ)
    {S : Finset ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp : μ.totalVariation (Ioc a b \ (S : Set ℝ)) = 0) (h : ℝ → ℝ) :
    HasProductIntegral (fun u v ↦
      (∫ x in Ioc u v, h x ∂μ.toJordanDecomposition.posPart) -
        ∫ x in Ioc u v, h x ∂μ.toJordanDecomposition.negPart) a b
      (∏ x ∈ S.filter (fun x ↦ a < x ∧ x ≤ b), (1 + h x * (μ {x}))) := by
  let νp := μ.toJordanDecomposition.posPart
  let νn := μ.toJordanDecomposition.negPart
  have hp0 : νp (Ioc a b \ (S : Set ℝ)) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_add_right le_rfl (Ioc a b \ (S : Set ℝ))).trans hsupp.le)
  have hn0 : νn (Ioc a b \ (S : Set ℝ)) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_add_left le_rfl (Ioc a b \ (S : Set ℝ))).trans hsupp.le)
  have hcongr : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      ((∫ x in Ioc u v, h x ∂νp) - ∫ x in Ioc u v, h x ∂νn) =
        ∑ x ∈ S.filter (fun x ↦ u < x ∧ x ≤ v), h x * (μ {x}) := by
    intro u v hau _ hvb
    rw [setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero νp hau hvb hp0 h,
      setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero νn hau hvb hn0 h,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [μ.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton x)]
    change νp.real {x} * h x - νn.real {x} * h x = h x * (νp.real {x} - νn.real {x})
    ring
  exact (hasProductIntegral_congr hcongr).mpr
    (hasProductIntegral_sum_finset S (fun x ↦ h x * μ {x}) hab)

end AtomicEvaluations

/-! ### Witnesses -/

section Witnesses

/-- Continuous-monotone exponential witness: $\Prodi_{(a, b]} (1 + \mathrm{d}u) = e^{b - a}$ for
`a ≤ b`. -/
theorem productIntegral_id {a b : ℝ} (hab : a ≤ b) :
    productIntegral (fun u v ↦ v - u) a b = Real.exp (b - a) :=
  productIntegral_sub_of_continuousOn hab monotoneOn_id continuousOn_id

/-- Atomic jump separation witness: for the Dirac point mass at `1`, the product integral on
`(0, 1]` equals `2`, strictly separating it from `Real.exp 1`. -/
theorem exists_productIntegral_ne_exp :
    productIntegral (fun u v ↦ ∫ _ in Ioc u v, (1 : ℝ) ∂Measure.dirac 1) 0 1 = 2 ∧
      productIntegral (fun u v ↦ ∫ _ in Ioc u v, (1 : ℝ) ∂Measure.dirac 1) 0 1 ≠ Real.exp 1 := by
  have hsupp : (Measure.dirac (1 : ℝ)) (Ioc 0 1 \ ({1} : Finset ℝ)) = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_Ioc.diff (Finset.finite_toSet _).measurableSet)]
    simp
  have heq : productIntegral (fun u v ↦ ∫ _ in Ioc u v, (1 : ℝ) ∂Measure.dirac 1) 0 1 = 2 := by
    rw [productIntegral_integral_of_measure_sdiff_eq_zero (Measure.dirac (1 : ℝ)) zero_le_one
      hsupp (fun _ ↦ 1)]
    have hfilt : ({1} : Finset ℝ).filter (fun x ↦ 0 < x ∧ x ≤ 1) = {1} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith, by linarith⟩⟩
    rw [hfilt, Finset.prod_singleton, measureReal_def,
      Measure.dirac_apply_of_mem (rfl : (1 : ℝ) ∈ ({1} : Set ℝ)), ENNReal.toReal_one, mul_one]
    norm_num
  refine ⟨heq, fun h ↦ ?_⟩
  rw [heq] at h
  have hexp : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  linarith

end Witnesses

end PaperLib.MeasureTheory
