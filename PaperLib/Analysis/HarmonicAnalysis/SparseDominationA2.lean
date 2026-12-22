module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.CoifmanFefferman
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Doubling
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Dyadic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.HagelsteinParissis
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.LogBMO
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.ReverseHolder
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.ReverseHolder
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Stability
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
public import PaperLib.Analysis.HarmonicAnalysis.GrandMaximalSparse

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel

/-!
# Lerner's Sparse Domination and Hytönen's Sharp $A_2$ Theorem

This module completes the pure-proof under standard Lean axioms of Hytönen's sharp
linear-$[w]_{A_2}$ weighted norm
inequality for standard Calderón–Zygmund operators on finite-dimensional real inner product spaces,
following Lerner's 2016 sparse domination proof and Moen's sharp sparse $A_2$ bound:

1. **Recursive sparse domination** (`MeasureTheory.exists_sparse_domination_on_cube`): iterates the
   shifted Calderón–Zygmund stopping decomposition of `badSet q` and covers the `5`-dilates via the
   `3^d` shifted dyadic grids to dominate `‖T' (g · 1_{5 Q₀})‖ₑ` a.e. on `Q₀` by `3^d` sparse
   operators.
2. **Weighted $L^2(w)$ bound on `ι → ℝ`** (`MeasureTheory.exists_sharp_A2_bound_pi`): combines
   sparse domination with Moen's sharp bound (`MeasureTheory.lintegral_sq_sparseOp_rpow_le`),
   exhaustion by `expandingCube K`, `L²` dominated convergence, a.e. subsequence extraction, and
   Fatou's lemma.
3. **Coordinate transfer to inner product spaces**
   (`MeasureTheory.hytonen_sharp_A2_of_standardKernel`): transfers kernel estimates, weak type
   `(1, 1)`, off-support representation, and $A_2$ ball/cube characteristics via
   `stdOrthonormalBasis ℝ V` to yield the sharp linear-$[w]_{A_2}$ theorem on any nontrivial
   finite-dimensional real inner product space `V`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Lerner's Recursive Sparse Domination on a Cube -/

section SparseDomination

variable {ι H G : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Lerner's recursive sparse domination theorem**: for a Calderón–Zygmund operator `T'` on
`L²(ι → ℝ)` of weak type `(1, 1)` with standard kernel `K'`, there exists a constant `C : ℝ≥0`
depending only on `d, C₁, δ, A_T` such that for every shifted dyadic cube `Q₀ = Q^{ω₀}(q₀)` and
every `g ∈ L²(ι → ℝ; H)`, there exist `3^d` sparse families `𝒮 ω` with disjoint measurable pieces
`E ω r ⊆ Q^ω(r)` satisfying `|Q^ω(r)| ≤ 2 * 16^d * |E ω r|` and
`‖T' (g · 1_{5 Q₀}) x‖ₑ ≤ C * ∑ ω, sparseOp ω (𝒮 ω) (‖g ·‖ₑ) x` for a.e. `x ∈ Q₀`. -/
theorem exists_sparse_domination_on_cube
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {K' : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G} {C₀ C₁ A_T : ℝ≥0} {δ : ℝ}
    (hK'_meas : StronglyMeasurable (Function.uncurry K')) (hδ : 0 < δ)
    (hsize : ∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ)))
    (hsmooth₁ : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K' x y - K' x' y‖ ≤
        C₁ * (dist x x' ^ δ * dist x' y ^ (-((Fintype.card ι : ℝ) + δ))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (s : Set (ι → ℝ)), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y))
    (hweak : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ) :
    ∃ C : ℝ≥0, ∀ (ω₀ : ι → Fin 3) (q₀ : ℤ × (ι → ℤ)) (g : Lp H 2 (volume : Measure (ι → ℝ))),
      ∃ (𝒮 : (ι → Fin 3) → Set (ℤ × (ι → ℤ)))
        (E : (ι → Fin 3) → ℤ × (ι → ℤ) → Set (ι → ℝ)),
        (∀ ω r, r ∈ 𝒮 ω → MeasurableSet (E ω r)) ∧
        (∀ ω r, r ∈ 𝒮 ω → E ω r ⊆ shiftedDyadicCube ω r.1 r.2) ∧
        (∀ ω, (𝒮 ω).PairwiseDisjoint (E ω)) ∧
        (∀ ω r, r ∈ 𝒮 ω →
          volume (shiftedDyadicCube ω r.1 r.2) ≤
            (2 * (16 : ℝ≥0∞) ^ Fintype.card ι) * volume (E ω r)) ∧
        ∀ᵐ x ∂volume.restrict (shiftedDyadicCube ω₀ q₀.1 q₀.2),
          ‖T' (lpIndicator (fiveCube ω₀ q₀.1 q₀.2) (measurableSet_fiveCube ω₀ q₀.1 q₀.2) g) x‖ₑ ≤
            (C : ℝ≥0∞) * ∑ ω : ι → Fin 3, sparseOp ω (𝒮 ω) (fun y => ‖g y‖ₑ) x := by
  classical
  -- Explicit finite constants depending only on `d, C₁, δ, A_T`
  set d := Fintype.card ι
  set C_osc : ℝ≥0∞ :=
    ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * d) / (1 - (2 : ℝ) ^ (-δ)))
  set C_loc : ℝ≥0∞ := 3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ d
  set C_hl : ℝ≥0∞ := C_osc + C_loc
  set B_M : ℝ≥0∞ := 2 * C_hl * (4 : ℝ≥0∞) ^ d + 72 * (A_T : ℝ≥0∞)
  set α : ℝ≥0∞ := 8 * (2 : ℝ≥0∞) ^ d * (5 : ℝ≥0∞) ^ d * ((4 : ℝ≥0∞) ^ d + B_M + 1)
  set C_step : ℝ≥0∞ := (1 + C_loc) * α
  set C_tot : ℝ≥0∞ := C_step * (16 : ℝ≥0∞) ^ d
  have hC_tot_fin : C_tot ≠ ∞ := by
    have h1 : C_osc ≠ ∞ := ENNReal.ofReal_ne_top
    have h2 : C_loc ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) (by simp)) (ENNReal.pow_ne_top (by norm_num))
    have h3 : B_M ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨h1, h2⟩))
        (ENNReal.pow_ne_top (by norm_num)),
        ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top⟩
    have h4 : α ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num)))
        (ENNReal.pow_ne_top (by norm_num)))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (by norm_num), h3⟩,
        ENNReal.one_ne_top⟩)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, h2⟩)
      h4) (ENNReal.pow_ne_top (by norm_num))
  have hα_pos : α ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ (by norm_num))) (by simp)
  have hα_fin : α ≠ ∞ := by
    intro htop
    have h1 : (1 + C_loc) * α = ∞ := by rw [htop, ENNReal.mul_top (by simp)]
    have h2 : C_tot = ∞ := by
      dsimp only [C_tot, C_step]; rw [h1, ENNReal.top_mul (pow_ne_zero _ (by norm_num))]
    exact hC_tot_fin h2
  refine ⟨C_tot.toNNReal, fun ω₀ q₀ g => ?_⟩
  rw [ENNReal.coe_toNNReal hC_tot_fin]
  -- Cube notation along the fixed grid `ω₀`
  let Q : ℤ × (ι → ℤ) → Set (ι → ℝ) := fun q => shiftedDyadicCube ω₀ q.1 q.2
  let F5 : ℤ × (ι → ℤ) → Set (ι → ℝ) := fun q => fiveCube ω₀ q.1 q.2
  let hCube : ℤ × (ι → ℤ) → Lp H 2 (volume : Measure (ι → ℝ)) :=
    fun q => lpIndicator (F5 q) (measurableSet_fiveCube ω₀ q.1 q.2) g
  let aCube : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q => ⨍⁻ y in F5 q, ‖g y‖ₑ ∂volume
  let badSet : ℤ × (ι → ℤ) → Set (ι → ℝ) := fun q =>
    Q q ∩ ({x | α * aCube q < TauCeti.maximalFunction volume (hCube q) x} ∪
      {x | α * aCube q < grandMaximalOp T' ω₀ (hCube q) x})
  let thresh : ℝ≥0∞ := (4 * (2 : ℝ≥0∞) ^ d)⁻¹
  let children : ℤ × (ι → ℤ) → Set (ℤ × (ι → ℤ)) :=
    fun q => shiftedCZCubes ω₀ ((badSet q).indicator 1) thresh
  let E0 : ℤ × (ι → ℤ) → Set (ι → ℝ) := fun q => Q q \ ⋃ p ∈ children q, Q p
  have hthresh_pos : thresh ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num)))
  have hthresh_fin : thresh ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
  have hbad_meas : ∀ q, MeasurableSet (badSet q) := fun q =>
    (measurableSet_shiftedDyadicCube ω₀ q.1 q.2).inter
      ((measurableSet_lt measurable_const (TauCeti.measurable_maximalFunction volume _)).union
        (measurableSet_lt measurable_const (measurable_grandMaximalOp T' ω₀ _)))
  have haCube_fin : ∀ q, aCube q < ∞ := fun q => by
    dsimp only [aCube]
    rw [setLAverage_eq]
    have hF5_pos : volume (F5 q) ≠ 0 := by
      rw [volume_fiveCube ω₀ q.1 q.2]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (volume_shiftedDyadicCube_pos ω₀ q.1 q.2).ne'
    have hF5_fin : volume (F5 q) < ∞ := by
      rw [volume_fiveCube ω₀ q.1 q.2]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
        (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2).lt_top
    exact ENNReal.div_lt_top (setLIntegral_enorm_lt_top_of_memLp g hF5_fin).ne hF5_pos
  -- Step A: Measure of `badSet q` is at most `(8 * 2^d)⁻¹ * volume (Q q)`
  have hbad_vol : ∀ q, volume (badSet q) ≤ (8 * (2 : ℝ≥0∞) ^ d)⁻¹ * volume (Q q) := fun q => by
    rcases eq_or_ne (aCube q) 0 with ha0 | ha0
    · have hL1 : ∫⁻ y, ‖hCube q y‖ₑ = 0 := by
        rw [lintegral_enorm_lpIndicator]
        have hF5_fin : volume (F5 q) ≠ ∞ := by
          rw [volume_fiveCube ω₀ q.1 q.2]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
            (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2)
        rw [← measure_mul_setLAverage _ hF5_fin]
        change volume (F5 q) * aCube q = 0
        rw [ha0, mul_zero]
      have h0 : hCube q = 0 := lp_eq_zero_of_lintegral_enorm_eq_zero hL1
      have hM0 : ∀ x, TauCeti.maximalFunction volume (hCube q) x = 0 := fun x => by
        rw [h0]
        refine (TauCeti.maximalFunction_congr_ae (g := fun _ : ι → ℝ => (0 : H))
          ((Lp.coeFn_zero H 2 (volume : Measure (ι → ℝ))).mono fun y hy => by
            rw [hy]; rfl)).trans ?_
        simp
      have hG0 : ∀ x, grandMaximalOp T' ω₀ (hCube q) x = 0 := fun x => by
        rw [h0]; exact grandMaximalOp_zero T' ω₀ x
      have hemp : badSet q = ∅ := by
        ext x; simp [badSet, hM0, hG0]
      rw [hemp, measure_empty]; exact zero_le
    · have hαa_pos : α * aCube q ≠ 0 := mul_ne_zero hα_pos ha0
      have hαa_fin : α * aCube q ≠ ∞ := ENNReal.mul_ne_top hα_fin (haCube_fin q).ne
      have hL1_eq : ∫⁻ y, ‖hCube q y‖ₑ = (5 : ℝ≥0∞) ^ d * volume (Q q) * aCube q := by
        rw [lintegral_enorm_lpIndicator]
        have hF5_fin : volume (F5 q) ≠ ∞ := by
          rw [volume_fiveCube ω₀ q.1 q.2]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
            (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2)
        rw [← measure_mul_setLAverage _ hF5_fin, volume_fiveCube ω₀ q.1 q.2]
      have hwk_M := TauCeti.mul_measure_lt_maximalFunction_le volume (hCube q) (α * aCube q)
      rw [Module.finrank_fintype_fun_eq_card] at hwk_M
      have hwk_G := mul_volume_lt_grandMaximalOp_le T' hK'_meas hδ hsize hsmooth₁ hrep hweak ω₀
        (isCompact_fiveCube ω₀ q.1 q.2)
        (ae_eq_zero_of_notMem_lpIndicator (F5 q) (measurableSet_fiveCube ω₀ q.1 q.2) g)
        (α * aCube q)
      have hle : (α * aCube q) * volume (badSet q) ≤
          (α * aCube q) * ((8 * (2 : ℝ≥0∞) ^ d)⁻¹ * volume (Q q)) := by
        calc (α * aCube q) * volume (badSet q)
            ≤ (α * aCube q) * volume
                ({x | α * aCube q < TauCeti.maximalFunction volume (hCube q) x} ∪
                  {x | α * aCube q < grandMaximalOp T' ω₀ (hCube q) x}) :=
              mul_le_mul_right (measure_mono inter_subset_right) _
          _ ≤ (α * aCube q) *
                volume {x | α * aCube q < TauCeti.maximalFunction volume (hCube q) x} +
                (α * aCube q) * volume {x | α * aCube q < grandMaximalOp T' ω₀ (hCube q) x} := by
              rw [← mul_add]; exact mul_le_mul_right (measure_union_le _ _) _
          _ ≤ (4 : ℝ≥0∞) ^ d * (∫⁻ y, ‖hCube q y‖ₑ) + B_M * (∫⁻ y, ‖hCube q y‖ₑ) :=
              add_le_add hwk_M hwk_G
          _ = ((4 : ℝ≥0∞) ^ d + B_M) * ((5 : ℝ≥0∞) ^ d * volume (Q q) * aCube q) := by
              rw [← add_mul, hL1_eq]
          _ ≤ ((4 : ℝ≥0∞) ^ d + B_M + 1) * ((5 : ℝ≥0∞) ^ d * volume (Q q) * aCube q) :=
              mul_le_mul_left le_self_add _
          _ = (α * aCube q) * ((8 * (2 : ℝ≥0∞) ^ d)⁻¹ * volume (Q q)) := by
              have hinv : (8 * (2 : ℝ≥0∞) ^ d) * (8 * (2 : ℝ≥0∞) ^ d)⁻¹ = 1 :=
                ENNReal.mul_inv_cancel
                  (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
                  (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num)))
              dsimp only [α]
              calc ((4 : ℝ≥0∞) ^ d + B_M + 1) * ((5 : ℝ≥0∞) ^ d * volume (Q q) * aCube q)
                  = ((8 * (2 : ℝ≥0∞) ^ d) * (8 * (2 : ℝ≥0∞) ^ d)⁻¹) *
                      (((4 : ℝ≥0∞) ^ d + B_M + 1) * ((5 : ℝ≥0∞) ^ d * volume (Q q) * aCube q)) := by
                    rw [hinv, one_mul]
                _ = 8 * (2 : ℝ≥0∞) ^ d * (5 : ℝ≥0∞) ^ d * ((4 : ℝ≥0∞) ^ d + B_M + 1) * aCube q *
                      ((8 * (2 : ℝ≥0∞) ^ d)⁻¹ * volume (Q q)) := by ring
      exact (ENNReal.mul_le_mul_iff_right hαa_pos hαa_fin).mp hle
  -- Step B: Properties of `children q` and `E0 q`
  have havg_bad : ∀ q, ⨍⁻ x in Q q, (badSet q).indicator (1 : (ι → ℝ) → ℝ≥0∞) x ∂volume ≤
      thresh := fun q => by
    rw [setLAverage_eq, lintegral_indicator_one (hbad_meas q),
      Measure.restrict_apply (hbad_meas q),
      inter_eq_left.mpr (inter_subset_left : badSet q ⊆ Q q)]
    refine (ENNReal.div_le_div_right (hbad_vol q) _).trans ?_
    rw [ENNReal.div_eq_inv_mul, mul_comm (volume (Q q))⁻¹, mul_assoc,
      ENNReal.mul_inv_cancel (volume_shiftedDyadicCube_pos ω₀ q.1 q.2).ne'
        (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2), mul_one]
    exact ENNReal.inv_le_inv.mpr (mul_le_mul_left (by norm_num) _)
  have hchild_sub : ∀ q p, p ∈ children q → Q p ⊆ Q q := fun q p hp => by
    have hind_eq : (badSet q).indicator (1 : (ι → ℝ) → ℝ≥0∞) =
        (Q q).indicator ((badSet q).indicator (1 : (ι → ℝ) → ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ Q q
      · simp [hx]
      · have hnb : x ∉ badSet q := fun h => hx h.1
        simp [hx, hnb]
    dsimp only [children] at hp
    rw [hind_eq] at hp
    exact shiftedDyadicCube_subset_of_mem_shiftedCZCubes_indicator (q₀ := q) (havg_bad q) hp
  have hchild_lt : ∀ q p, p ∈ children q → p.1 < q.1 := by
    intro q p hp
    have hsub := hchild_sub q p hp
    have hvol : volume (Q p) ≤ volume (Q q) := measure_mono hsub
    have hle : p.1 ≤ q.1 := by
      by_contra hgt
      push Not at hgt
      have hstrict : (2 : ℝ) ^ q.1 < (2 : ℝ) ^ p.1 :=
        zpow_lt_zpow_right₀ one_lt_two hgt
      have hpos_d : 0 < d := Fintype.card_pos
      have hv_lt : volume (Q q) < volume (Q p) := by
        dsimp only [Q]
        rw [volume_shiftedDyadicCube, volume_shiftedDyadicCube]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (pow_lt_pow_left₀ hstrict (by positivity) hpos_d.ne')
      exact not_lt_of_ge hvol hv_lt
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨x, hx⟩ := shiftedDyadicCube_nonempty ω₀ p.1 p.2
      have hxq : x ∈ Q q := hsub hx
      have hm : p.2 = q.2 := by
        have h1 := mem_shiftedDyadicCube.mp hx
        have h2 := mem_shiftedDyadicCube.mp hxq
        rw [heq] at h1
        exact h1.symm.trans h2
      have hpq : p = q := Prod.ext heq hm
      rw [hpq] at hp
      exact not_lt_of_ge (havg_bad q) (mem_shiftedCZCubes.mp hp).1
  have hchild_vol : ∀ q, volume (⋃ p ∈ children q, Q p) ≤ volume (Q q) / 2 := fun q => by
    have hcz := mul_volume_biUnion_shiftedCZCubes_le (ω := ω₀)
      (g := (badSet q).indicator (1 : (ι → ℝ) → ℝ≥0∞)) (t := thresh)
    rw [lintegral_indicator_one (hbad_meas q)] at hcz
    have hle : thresh * volume (⋃ p ∈ children q, Q p) ≤ thresh * (volume (Q q) / 2) := by
      refine hcz.trans ((Measure.restrict_apply_le _ _).trans ((hbad_vol q).trans_eq ?_))
      dsimp only [thresh]
      rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
        ← ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)),
        show (4 * (2 : ℝ≥0∞) ^ d) * 2 = 8 * (2 : ℝ≥0∞) ^ d by ring]
    exact (ENNReal.mul_le_mul_iff_right hthresh_pos hthresh_fin).mp hle
  have hE0_meas : ∀ q, MeasurableSet (E0 q) := fun q =>
    (measurableSet_shiftedDyadicCube ω₀ q.1 q.2).diff
      (MeasurableSet.biUnion (to_countable _) fun p _ => measurableSet_shiftedDyadicCube ω₀ p.1 p.2)
  have hE0_sparse : ∀ q, volume (Q q) ≤ 2 * volume (E0 q) := fun q => by
    have hU_sub : (⋃ p ∈ children q, Q p) ⊆ Q q := iUnion₂_subset (hchild_sub q)
    have hU_meas : MeasurableSet (⋃ p ∈ children q, Q p) :=
      MeasurableSet.biUnion (to_countable _) fun p _ => measurableSet_shiftedDyadicCube ω₀ p.1 p.2
    have hadd : volume (Q q) = volume (E0 q) + volume (⋃ p ∈ children q, Q p) := by
      have hunion : Q q = E0 q ∪ (⋃ p ∈ children q, Q p) := (sdiff_union_of_subset hU_sub).symm
      rw [hunion, measure_union disjoint_sdiff_left hU_meas]
    have hle : volume (Q q) ≤ volume (E0 q) + volume (Q q) / 2 := by
      calc volume (Q q) = volume (E0 q) + volume (⋃ p ∈ children q, Q p) := hadd
        _ ≤ volume (E0 q) + volume (Q q) / 2 := add_le_add_right (hchild_vol q) _
    have hhalf_fin : volume (Q q) / 2 ≠ ∞ :=
      ENNReal.div_ne_top (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2) (by norm_num)
    have hhalf : volume (Q q) / 2 ≤ volume (E0 q) := by
      have h1 : volume (Q q) / 2 + volume (Q q) / 2 ≤ volume (E0 q) + volume (Q q) / 2 := by
        rwa [ENNReal.add_halves]
      exact (ENNReal.add_le_add_iff_right hhalf_fin).mp h1
    calc volume (Q q) = 2 * (volume (Q q) / 2) := by
          rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ ≤ 2 * volume (E0 q) := mul_le_mul_right hhalf 2
  have hchild_good_ne : ∀ q p, p ∈ children q → (Q p \ badSet q).Nonempty := by
    intro q p hp
    have hle := setLAverage_le_of_mem_shiftedCZCubes hp
    rw [setLAverage_eq, lintegral_indicator_one (hbad_meas q),
      Measure.restrict_apply (hbad_meas q)] at hle
    have h4 : (2 : ℝ≥0∞) ^ d * thresh = (4 : ℝ≥0∞)⁻¹ := by
      dsimp only [thresh]
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm (4 : ℝ≥0∞)⁻¹,
        ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num))
          (ENNReal.pow_ne_top (by norm_num)), one_mul]
    rw [h4] at hle
    have hvol_lt : volume (badSet q ∩ Q p) < volume (Q p) := by
      have hqp_pos := volume_shiftedDyadicCube_pos ω₀ p.1 p.2
      have hqp_fin := volume_shiftedDyadicCube_ne_top ω₀ p.1 p.2
      have hmul := (ENNReal.div_le_iff_le_mul (Or.inl hqp_pos.ne') (Or.inl hqp_fin)).mp hle
      refine hmul.trans_lt ?_
      dsimp only [Q]
      simpa using ENNReal.mul_lt_mul_left hqp_pos.ne' hqp_fin
        (show (4 : ℝ≥0∞)⁻¹ < 1 by rw [ENNReal.inv_lt_one]; norm_num)
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have heq : badSet q ∩ Q p = Q p := inter_eq_right.mpr hemp
    rw [heq] at hvol_lt
    exact lt_irrefl _ hvol_lt
  -- Step C: One-step Lerner pointwise inequality on `Q q`
  have hone_step : ∀ q, ∀ᵐ x ∂volume.restrict (Q q),
      ‖T' (hCube q) x‖ₑ ≤ C_step * aCube q * (Q q).indicator 1 x +
        ∑' p : children q, (Q p.val).indicator (fun y => ‖T' (hCube p.val) y‖ₑ) x := by
    intro q
    -- Part 1: On `E0 q`, `x ∉ badSet q` a.e., so local pointwise bound gives `≤ C_step * aCube q`
    have hae_E0 : ∀ᵐ x ∂volume.restrict (E0 q),
        ‖T' (hCube q) x‖ₑ ≤ C_step * aCube q := by
      have hind_le := ae_le_of_forall_notMem_shiftedCZCubes (ω := ω₀)
        (g := (badSet q).indicator (1 : (ι → ℝ) → ℝ≥0∞)) (t := thresh)
        (aemeasurable_const.indicator (hbad_meas q))
        (by
          rw [lintegral_indicator_one (hbad_meas q)]
          exact ((hbad_vol q).trans_lt
            (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity))
              (volume_shiftedDyadicCube_ne_top ω₀ q.1 q.2).lt_top)).ne)
        hthresh_pos
      have hloc := ae_enorm_le_grandMaximalOp_add_maximalFunction T' hweak ω₀ (hCube q)
      filter_upwards [ae_restrict_mem (hE0_meas q), ae_restrict_of_ae hind_le,
        ae_restrict_of_ae hloc] with x hxE hxCZ hxloc
      have hnot_bad : x ∉ badSet q := by
        intro hmem
        have h1 : (1 : ℝ≥0∞) ≤ thresh := by
          have hcz := hxCZ fun p hp => fun hxp => hxE.2 (mem_biUnion hp hxp)
          simpa [indicator_of_mem hmem] using hcz
        have hlt1 : thresh < 1 := by
          dsimp only [thresh]
          rw [ENNReal.inv_lt_one]
          have h1d : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d := one_le_pow₀ (by norm_num)
          calc (1 : ℝ≥0∞) < 4 := by norm_num
            _ = 4 * 1 := (mul_one 4).symm
            _ ≤ 4 * (2 : ℝ≥0∞) ^ d := mul_le_mul_right h1d 4
        exact not_lt_of_ge h1 hlt1
      have hnot_or : ¬ (α * aCube q < TauCeti.maximalFunction volume (hCube q) x ∨
          α * aCube q < grandMaximalOp T' ω₀ (hCube q) x) :=
        fun hor => hnot_bad ⟨hxE.1, hor⟩
      rw [not_or, not_lt, not_lt] at hnot_or
      calc ‖T' (hCube q) x‖ₑ
          ≤ grandMaximalOp T' ω₀ (hCube q) x +
              C_loc * TauCeti.maximalFunction volume (hCube q) x := hxloc
        _ ≤ α * aCube q + C_loc * (α * aCube q) :=
            add_le_add hnot_or.2 (mul_le_mul_right hnot_or.1 C_loc)
        _ = C_step * aCube q := by dsimp only [C_step]; ring
    -- Part 2: On each child `Q p`, `‖T' (hCube q) x‖ₑ ≤ α * aCube q + ‖T' (hCube p) x‖ₑ`
    have hae_child : ∀ p : children q, ∀ᵐ x ∂volume.restrict (Q p.val),
        ‖T' (hCube q) x‖ₑ ≤ C_step * aCube q + ‖T' (hCube p.val) x‖ₑ := by
      intro p
      obtain ⟨z, hzQp, hz_not_bad⟩ := hchild_good_ne q p.val p.property
      have hF5_sub : F5 p.val ⊆ F5 q :=
        fiveCube_mono_of_subset (hchild_lt q p.val p.property).le (hchild_sub q p.val p.property)
      have hsplit : hCube p.val +
          lpIndicator (F5 p.val)ᶜ (measurableSet_fiveCube ω₀ p.val.1 p.val.2).compl (hCube q) =
          hCube q := by
        have h1 : hCube p.val =
            lpIndicator (F5 p.val) (measurableSet_fiveCube ω₀ p.val.1 p.val.2) (hCube q) :=
          (lpIndicator_of_subset hF5_sub (measurableSet_fiveCube ω₀ p.val.1 p.val.2)
            (measurableSet_fiveCube ω₀ q.1 q.2) g).symm
        rw [h1, lpIndicator_add_compl]
      have hG_le : grandMaximalOp T' ω₀ (hCube q) z ≤ α * aCube q := by
        by_contra hlt
        push Not at hlt
        exact hz_not_bad ⟨hchild_sub q p.val p.property hzQp, Or.inr hlt⟩
      have hout_le : ∀ᵐ x ∂volume.restrict (Q p.val),
          ‖T' (lpIndicator (F5 p.val)ᶜ (measurableSet_fiveCube ω₀ p.val.1 p.val.2).compl
              (hCube q)) x‖ₑ ≤
            α * aCube q :=
        (ae_le_essSup (μ := volume.restrict (Q p.val))).mono fun _ hx =>
          hx.trans ((essSup_le_grandMaximalOp T' ω₀ (hCube q) hzQp).trans hG_le)
      have hTadd : T' (hCube q) = T' (hCube p.val) +
          T' (lpIndicator (F5 p.val)ᶜ (measurableSet_fiveCube ω₀ p.val.1 p.val.2).compl
              (hCube q)) := by
        rw [← map_add, hsplit]
      filter_upwards [hout_le, ae_restrict_of_ae (Lp.coeFn_add (T' (hCube p.val))
        (T' (lpIndicator (F5 p.val)ᶜ (measurableSet_fiveCube ω₀ p.val.1 p.val.2).compl (hCube q))))]
        with x hxout hadd
      have hα_le : α ≤ C_step := by
        dsimp only [C_step]
        calc α = 1 * α := (one_mul α).symm
          _ ≤ (1 + C_loc) * α := mul_le_mul_left le_self_add α
      calc ‖T' (hCube q) x‖ₑ
          = ‖T' (hCube p.val) x +
              T' (lpIndicator (F5 p.val)ᶜ (measurableSet_fiveCube ω₀ p.val.1 p.val.2).compl
                (hCube q)) x‖ₑ := by rw [hTadd, hadd, Pi.add_apply]
        _ ≤ ‖T' (hCube p.val) x‖ₑ +
              ‖T' (lpIndicator (F5 p.val)ᶜ (measurableSet_fiveCube ω₀ p.val.1 p.val.2).compl
                (hCube q)) x‖ₑ := eNorm_add_le _ _
        _ ≤ ‖T' (hCube p.val) x‖ₑ + α * aCube q := add_le_add_right hxout _
        _ ≤ C_step * aCube q + ‖T' (hCube p.val) x‖ₑ := by
            rw [add_comm]; exact add_le_add_left (mul_le_mul_left hα_le _) _
    -- Combine `E0 q` and all children `p ∈ children q`
    have hres_E0 : ∀ᵐ x, x ∈ E0 q → ‖T' (hCube q) x‖ₑ ≤ C_step * aCube q :=
      (ae_restrict_iff' (hE0_meas q)).mp hae_E0
    have hres_ch : ∀ᵐ x, ∀ p : children q, x ∈ Q p.val →
        ‖T' (hCube q) x‖ₑ ≤ C_step * aCube q + ‖T' (hCube p.val) x‖ₑ :=
      ae_all_iff.mpr fun p => (ae_restrict_iff'
          (measurableSet_shiftedDyadicCube ω₀ p.val.1 p.val.2)).mp
        (hae_child p)
    filter_upwards [ae_restrict_mem (measurableSet_shiftedDyadicCube ω₀ q.1 q.2),
      ae_restrict_of_ae hres_E0, ae_restrict_of_ae hres_ch] with x hxQ hxE hxch
    rw [indicator_of_mem hxQ, Pi.one_apply, mul_one]
    by_cases hxU : x ∈ ⋃ p ∈ children q, Q p
    · rw [mem_iUnion₂] at hxU
      obtain ⟨p, hp, hxp⟩ := hxU
      refine (hxch ⟨p, hp⟩ hxp).trans (add_le_add_right ?_ _)
      have hterm : ‖T' (hCube p) x‖ₑ = (Q p).indicator (fun y => ‖T' (hCube p) y‖ₑ) x :=
        (indicator_of_mem hxp (fun y => ‖T' (hCube p) y‖ₑ)).symm
      rw [hterm]
      exact le_tsum
        (f := fun r : children q => (Q r.val).indicator (fun y => ‖T' (hCube r.val) y‖ₑ) x) ⟨p, hp⟩
    · exact (hxE ⟨hxQ, hxU⟩).trans le_self_add
  -- Step D: Generations `gen n`, disjointness, descendant inclusion, and geometric decay
  obtain ⟨gen, hgen0, hgen_succ⟩ : ∃ gen : ℕ → Set (ℤ × (ι → ℤ)),
      gen 0 = {q₀} ∧ ∀ n, gen (n + 1) = ⋃ q ∈ gen n, children q :=
    ⟨Nat.rec {q₀} (fun _ prev => ⋃ q ∈ prev, children q), rfl, fun _ => rfl⟩
  have hgen_disj : ∀ n, (gen n).PairwiseDisjoint Q := by
    intro n
    induction n with
    | zero =>
      rw [hgen0]
      exact pairwiseDisjoint_singleton q₀ Q
    | succ n ih =>
      intro p₁ hp₁ p₂ hp₂ hne
      rw [hgen_succ, mem_iUnion₂] at hp₁ hp₂
      obtain ⟨q₁, hq₁, hp₁c⟩ := hp₁
      obtain ⟨q₂, hq₂, hp₂c⟩ := hp₂
      by_cases hqq : q₁ = q₂
      · subst hqq
        exact pairwiseDisjoint_shiftedCZCubes hp₁c hp₂c hne
      · exact (ih hq₁ hq₂ hqq).mono (hchild_sub q₁ p₁ hp₁c) (hchild_sub q₂ p₂ hp₂c)
  have hdesc : ∀ {n m : ℕ}, n < m → ∀ q' ∈ gen m,
      ∃ q ∈ gen n, ∃ p ∈ children q, Q q' ⊆ Q p ∧ q'.1 ≤ p.1 := by
    intro n m hnm
    induction m with
    | zero => omega
    | succ m ih =>
      intro q' hq'
      rw [hgen_succ, mem_iUnion₂] at hq'
      obtain ⟨r, hr, hq'c⟩ := hq'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hnm) with hlt | heq
      · obtain ⟨q, hq, p, hp, hsub, hlev⟩ := ih hlt r hr
        exact ⟨q, hq, p, hp, (hchild_sub r q' hq'c).trans hsub, (hchild_lt r q' hq'c).le.trans hlev⟩
      · subst heq
        exact ⟨r, hr, q', hq'c, Subset.rfl, le_rfl⟩
  have hgen_inter : ∀ {n m : ℕ}, n ≠ m → Disjoint (gen n) (gen m) := by
    intro n m hne
    rw [disjoint_left]
    intro q hqn hqm
    wlog hlt : n < m generalizing n m
    · exact this hne.symm hqm hqn (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    obtain ⟨r, hr, p, hp, hsub, hlev⟩ := hdesc hlt q hqm
    have hsub' : Q q ⊆ Q r := hsub.trans (hchild_sub r p hp)
    have hqr : q = r := by
      by_contra hneq
      obtain ⟨x, hx⟩ := shiftedDyadicCube_nonempty ω₀ q.1 q.2
      exact (disjoint_left.mp (hgen_disj n hqn hr hneq) hx) (hsub' hx)
    subst hqr
    have := hchild_lt q p hp
    omega
  set ℱ : Set (ℤ × (ι → ℤ)) := ⋃ n : ℕ, gen n
  have hE0_disj : ℱ.PairwiseDisjoint E0 := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [mem_iUnion] at hq₁ hq₂
    obtain ⟨n₁, hn₁⟩ := hq₁
    obtain ⟨n₂, hn₂⟩ := hq₂
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · obtain ⟨r, hr, p, hp, hsub, _⟩ := hdesc hlt q₂ hn₂
      by_cases hrq : r = q₁
      · subst hrq
        exact disjoint_sdiff_left.mono_right
          (sdiff_subset.trans (hsub.trans (subset_biUnion_of_mem hp)))
      · exact (hgen_disj n₁ hn₁ hr (Ne.symm hrq)).mono sdiff_subset
          (sdiff_subset.trans (hsub.trans (hchild_sub r p hp)))
    · exact (hgen_disj n₁ hn₁ hn₂ hne).mono sdiff_subset sdiff_subset
    · obtain ⟨r, hr, p, hp, hsub, _⟩ := hdesc hgt q₁ hn₁
      by_cases hrq : r = q₂
      · subst hrq
        exact disjoint_sdiff_right.mono_left
          (sdiff_subset.trans (hsub.trans (subset_biUnion_of_mem hp)))
      · exact (hgen_disj n₂ hr hn₂ hrq).mono
          (sdiff_subset.trans (hsub.trans (hchild_sub r p hp))) sdiff_subset
  -- Geometric decay of `U n = ⋃ q ∈ gen n, Q q`
  let U : ℕ → Set (ι → ℝ) := fun n => ⋃ q ∈ gen n, Q q
  have hU_vol : ∀ n : ℕ, volume (U n) ≤ ((2 : ℝ≥0∞)⁻¹) ^ n * volume (Q q₀) := by
    intro n
    induction n with
    | zero => simp [U, hgen0]
    | succ n ih =>
      have hU_succ : U (n + 1) = ⋃ q ∈ gen n, ⋃ p ∈ children q, Q p := by
        dsimp only [U]
        rw [hgen_succ]
        ext x
        simp only [mem_iUnion, exists_prop]
        exact ⟨fun ⟨p, ⟨q, hq, hp⟩, hxp⟩ => ⟨q, hq, p, hp, hxp⟩,
          fun ⟨q, hq, p, hp, hxp⟩ => ⟨p, ⟨q, hq, hp⟩, hxp⟩⟩
      have hU_meas : volume (U n) = ∑' q : gen n, volume (Q q.val) := by
        dsimp only [U]
        exact measure_biUnion (to_countable _) (hgen_disj n)
          (fun q _ => measurableSet_shiftedDyadicCube ω₀ q.1 q.2)
      calc volume (U (n + 1))
          = volume (⋃ q : gen n, ⋃ p ∈ children q.val, Q p) := by
            rw [hU_succ, iUnion_subtype]
        _ ≤ ∑' q : gen n, volume (⋃ p ∈ children q.val, Q p) := measure_iUnion_le _
        _ ≤ ∑' q : gen n, (2 : ℝ≥0∞)⁻¹ * volume (Q q.val) :=
            tsum_le_tsum fun q => by
              rw [← ENNReal.div_eq_inv_mul]; exact hchild_vol q.val
        _ = (2 : ℝ≥0∞)⁻¹ * ∑' q : gen n, volume (Q q.val) := ENNReal.tsum_mul_left
        _ = (2 : ℝ≥0∞)⁻¹ * volume (U n) := by rw [← hU_meas]
        _ ≤ (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹) ^ n * volume (Q q₀)) := mul_le_mul_right ih _
        _ = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * volume (Q q₀) := by rw [pow_succ']; ring
  have hInter_null : volume (⋂ n : ℕ, U n) = 0 := by
    refine le_antisymm ?_ zero_le
    have htend : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n * volume (Q q₀)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.inv_lt_one]; norm_num)
      simpa using ENNReal.Tendsto.mul_const h0
        (Or.inr (volume_shiftedDyadicCube_ne_top ω₀ q₀.1 q₀.2))
    exact ge_of_tendsto htend (.of_forall fun n =>
      (measure_mono (iInter_subset U n)).trans (hU_vol n))
  -- Step E: Telescoping induction on `N`, then taking `x ∉ ⋂ n, U n`
  have htele : ∀ N : ℕ, ∀ᵐ x ∂volume.restrict (Q q₀),
      ‖T' (hCube q₀) x‖ₑ ≤
        C_step * (∑ n ∈ Finset.range N, ∑' q : gen n, aCube q.val * (Q q.val).indicator 1 x) +
        ∑' q : gen N, (Q q.val).indicator (fun y => ‖T' (hCube q.val) y‖ₑ) x := by
    intro N
    induction N with
    | zero =>
      filter_upwards [ae_restrict_mem (measurableSet_shiftedDyadicCube ω₀ q₀.1 q₀.2)] with x hx
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
      have hmem : q₀ ∈ gen 0 := by rw [hgen0]; exact mem_singleton q₀
      have hle := le_tsum (f := fun q : gen 0 =>
        (Q q.val).indicator (fun y => ‖T' (hCube q.val) y‖ₑ) x) ⟨q₀, hmem⟩
      simpa [indicator_of_mem hx] using hle
    | succ N ih =>
      have hall : ∀ᵐ x, ∀ q : gen N, x ∈ Q q.val →
          ‖T' (hCube q.val) x‖ₑ ≤ C_step * aCube q.val * (Q q.val).indicator 1 x +
            ∑' p : children q.val, (Q p.val).indicator (fun y => ‖T' (hCube p.val) y‖ₑ) x :=
        ae_all_iff.mpr fun q =>
          (ae_restrict_iff' (measurableSet_shiftedDyadicCube ω₀ q.val.1 q.val.2)).mp
              (hone_step q.val)
      filter_upwards [ih, ae_restrict_of_ae hall] with x hx_ih hx_step
      refine hx_ih.trans ?_
      rw [Finset.sum_range_succ, mul_add, add_assoc]
      refine add_le_add_right ?_ _
      by_cases hxUN : x ∈ U N
      · rw [mem_iUnion₂] at hxUN
        obtain ⟨q, hqN, hxq⟩ := hxUN
        have htsum_N : (∑' r : gen N, (Q r.val).indicator (fun y => ‖T' (hCube r.val) y‖ₑ) x) =
            ‖T' (hCube q) x‖ₑ := by
          refine (tsum_eq_single (⟨q, hqN⟩ : gen N) fun r hr => ?_).trans (indicator_of_mem hxq _)
          have hnot : x ∉ Q r.val := fun hxr =>
            disjoint_left.mp (hgen_disj N hqN r.property (fun heq => hr
                (Subtype.ext heq.symm))) hxq hxr
          exact indicator_of_notMem hnot _
        rw [htsum_N]
        refine (hx_step ⟨q, hqN⟩ hxq).trans (add_le_add ?_ ?_)
        · rw [mul_assoc]
          exact mul_le_mul_right
            (le_tsum (f := fun r : gen N => aCube r.val * (Q r.val).indicator 1 x) ⟨q, hqN⟩) C_step
        · by_cases hxC : ∃ p ∈ children q, x ∈ Q p
          · obtain ⟨p, hpc, hxp⟩ := hxC
            have hp_next : p ∈ gen (N + 1) := by rw [hgen_succ]; exact mem_biUnion hqN hpc
            have htsum_C : (∑' r : children q, (Q r.val).indicator (fun y => ‖T'
                (hCube r.val) y‖ₑ) x) =
                ‖T' (hCube p) x‖ₑ := by
              refine (tsum_eq_single (⟨p, hpc⟩ : children q) fun r hr => ?_).trans
                (indicator_of_mem hxp _)
              have hnot : x ∉ Q r.val := fun hxr =>
                disjoint_left.mp (pairwiseDisjoint_shiftedCZCubes hpc r.property
                  (fun heq => hr (Subtype.ext heq.symm))) hxp hxr
              exact indicator_of_notMem hnot _
            rw [htsum_C, ← indicator_of_mem hxp (fun y => ‖T' (hCube p) y‖ₑ)]
            exact le_tsum
              (f := fun r : gen (N + 1) => (Q r.val).indicator (fun y => ‖T' (hCube r.val) y‖ₑ) x)
              ⟨p, hp_next⟩
          · push Not at hxC
            have h0 : (∑' r : children q, (Q r.val).indicator (fun y => ‖T'
                (hCube r.val) y‖ₑ) x) = 0 :=
              tsum_eq_zero_iff.mpr fun r => indicator_of_notMem (hxC r.val r.property) _
            rw [h0]; exact zero_le
      · have h0 : (∑' r : gen N, (Q r.val).indicator (fun y => ‖T' (hCube r.val) y‖ₑ) x) = 0 :=
          tsum_eq_zero_iff.mpr fun r =>
            indicator_of_notMem (fun hxr => hxUN (mem_biUnion r.property hxr)) _
        rw [h0]; exact zero_le
  -- Combine telescoping with `x ∉ ⋂ n, U n` to bound by `C_step * ∑' q : ℱ`
  have hdom_F : ∀ᵐ x ∂volume.restrict (Q q₀),
      ‖T' (hCube q₀) x‖ₑ ≤ C_step * ∑' q : ℱ, aCube q.val * (Q q.val).indicator 1 x := by
    have hnot_inter : ∀ᵐ x, x ∉ ⋂ n : ℕ, U n := by
      rw [ae_iff]
      simpa only [Classical.not_not, ofPred_mem_eq] using hInter_null
    filter_upwards [ae_all_iff.mpr htele, ae_restrict_of_ae hnot_inter] with x hxN hx_out
    rw [mem_iInter, not_forall] at hx_out
    obtain ⟨N, hN⟩ := hx_out
    have hrem0 : (∑' q : gen N, (Q q.val).indicator (fun y => ‖T' (hCube q.val) y‖ₑ) x) = 0 :=
      tsum_eq_zero_iff.mpr fun q =>
        indicator_of_notMem (fun hxq => hN (mem_biUnion q.property hxq)) _
    have hN_le := hxN N
    rw [hrem0, add_zero] at hN_le
    refine hN_le.trans (mul_le_mul_right ?_ C_step)
    -- Bound finite sum over `n < N` by `tsum` over `ℱ = ⋃ n, gen n`
    let goodN : Finset ℕ := (Finset.range N).filter fun n => ∃ q ∈ gen n, x ∈ Q q
    have hpick : ∀ n ∈ goodN, ∃ q ∈ gen n, x ∈ Q q := fun n hn => (Finset.mem_filter.mp hn).2
    choose q_of hq_gen hq_mem using hpick
    have hsum_eq : ∑ n ∈ Finset.range N, ∑' q : gen n, aCube q.val * (Q q.val).indicator 1 x =
        ∑ n ∈ goodN.attach, aCube (q_of n.val n.property) * (Q
            (q_of n.val n.property)).indicator 1 x := by
      have hfilt : ∑ n ∈ Finset.range N, ∑' q : gen n, aCube q.val * (Q q.val).indicator 1 x =
          ∑ n ∈ goodN, ∑' q : gen n, aCube q.val * (Q q.val).indicator 1 x := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
        have hno : ∀ q ∈ gen n, x ∉ Q q := by
          intro q hq hxq; exact hnot (Finset.mem_filter.mpr ⟨hn, q, hq, hxq⟩)
        exact tsum_eq_zero_iff.mpr fun q => by
          rw [indicator_of_notMem (hno q.val q.property), mul_zero]
      rw [hfilt, ← Finset.sum_attach goodN]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine tsum_eq_single
          (⟨q_of n.val n.property, hq_gen n.val n.property⟩ : gen n.val) fun r hr => ?_
      have hnot : x ∉ Q r.val := fun hxr =>
        disjoint_left.mp (hgen_disj n.val (hq_gen n.val n.property) r.property
          (fun heq => hr (Subtype.ext heq.symm))) (hq_mem n.val n.property) hxr
      rw [indicator_of_notMem hnot, mul_zero]
    rw [hsum_eq]
    let emb : {n // n ∈ goodN} → ℱ :=
        fun n => ⟨q_of n.val n.property, mem_iUnion.mpr ⟨n.val, hq_gen n.val n.property⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro n₁ n₂ heq
      have hval : q_of n₁.val n₁.property = q_of n₂.val n₂.property := congrArg Subtype.val heq
      by_contra hne
      have hne' : n₁.val ≠ n₂.val := fun h => hne (Subtype.ext h)
      exact disjoint_left.mp (hgen_inter hne') (hq_gen n₁.val n₁.property)
          (hval ▸ hq_gen n₂.val n₂.property)
    calc ∑ n ∈ goodN.attach, aCube (q_of n.val n.property) * (Q
        (q_of n.val n.property)).indicator 1 x
        = ∑ q ∈ goodN.attach.image emb, aCube q.val * (Q q.val).indicator 1 x := by
          rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      _ ≤ ∑' q : ℱ, aCube q.val * (Q q.val).indicator 1 x := sum_le_tsum _
  -- Step F: Three-lattice covering groups `ℱ` into `3^d` sparse families `𝒮 ω`
  have hcov : ∀ q : ℤ × (ι → ℤ),
      ∃ ω : ι → Fin 3, ∃ m' : ι → ℤ, F5 q ⊆ shiftedDyadicCube ω (q.1 + 4) m' :=
    fun q => exists_shiftedDyadicCube_superset_fiveCube ω₀ q.1 q.2
  choose ω_of m_of hF5_cov using hcov
  let r_of : ℤ × (ι → ℤ) → ℤ × (ι → ℤ) := fun q => (q.1 + 4, m_of q)
  let 𝒮 : (ι → Fin 3) → Set (ℤ × (ι → ℤ)) :=
    fun ω => {r | ∃ q ∈ ℱ, ω_of q = ω ∧ r_of q = r}
  let fiber : (ι → Fin 3) → ℤ × (ι → ℤ) → Set (ℤ × (ι → ℤ)) :=
    fun ω r => {q ∈ ℱ | ω_of q = ω ∧ r_of q = r}
  let E : (ι → Fin 3) → ℤ × (ι → ℤ) → Set (ι → ℝ) :=
    fun ω r => ⋃ q ∈ fiber ω r, E0 q
  refine ⟨𝒮, E, ?_, ?_, ?_, ?_, ?_⟩
  · -- Measurability of `E ω r`
    intro ω r _
    exact MeasurableSet.biUnion (to_countable _) fun q _ => hE0_meas q
  · -- Inclusion `E ω r ⊆ shiftedDyadicCube ω r.1 r.2`
    intro ω r _
    refine iUnion₂_subset fun q ⟨_, hωq, hrq⟩ => ?_
    calc E0 q ⊆ Q q := sdiff_subset
      _ ⊆ F5 q := shiftedDyadicCube_subset_fiveCube ω₀ q.1 q.2
      _ ⊆ shiftedDyadicCube (ω_of q) (q.1 + 4) (m_of q) := hF5_cov q
      _ = shiftedDyadicCube ω r.1 r.2 := by rw [hωq, ← hrq]
  · -- Pairwise disjointness of `E ω` across `𝒮 ω`
    intro ω r₁ _ r₂ _ hne
    refine disjoint_iUnion₂_left.mpr fun q₁ hq₁ => disjoint_iUnion₂_right.mpr fun q₂ hq₂ => ?_
    have hqne : q₁ ≠ q₂ := fun heq => hne (hq₁.2.2.symm.trans (heq ▸ hq₂.2.2))
    exact hE0_disj hq₁.1 hq₂.1 hqne
  · -- Sparsity: `|Q^ω(r)| ≤ 2 * 16^d * |E ω r|`
    intro ω r hr
    obtain ⟨q, hqF, hωq, hrq⟩ := hr
    have hr1 : r.1 = q.1 + 4 := by rw [← hrq]
    have hvol_r : volume (shiftedDyadicCube ω r.1 r.2) = (16 : ℝ≥0∞) ^ d * volume (Q q) := by
      dsimp only [Q]
      rw [hr1, volume_shiftedDyadicCube, volume_shiftedDyadicCube,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow,
        ENNReal.ofReal_mul (by positivity)]
      have h16 : ENNReal.ofReal (((2 : ℝ) ^ (4 : ℤ)) ^ d) = (16 : ℝ≥0∞) ^ d := by
        rw [show ((2 : ℝ) ^ (4 : ℤ)) = 16 by norm_num, ENNReal.ofReal_pow (by norm_num)]
        simp
      rw [mul_comm, h16]
    calc volume (shiftedDyadicCube ω r.1 r.2)
        = (16 : ℝ≥0∞) ^ d * volume (Q q) := hvol_r
      _ ≤ (16 : ℝ≥0∞) ^ d * (2 * volume (E0 q)) := mul_le_mul_right (hE0_sparse q) _
      _ ≤ (2 * (16 : ℝ≥0∞) ^ d) * volume (E ω r) := by
          rw [show (16 : ℝ≥0∞) ^ d * (2 * volume (E0 q)) =
            (2 * (16 : ℝ≥0∞) ^ d) * volume (E0 q) by ring]
          exact mul_le_mul_right (measure_mono (subset_biUnion_of_mem (u := E0)
            (show q ∈ fiber ω r from ⟨hqF, hωq, hrq⟩))) _
  · -- Pointwise domination via finite-subset regrouping
    filter_upwards [hdom_F] with x hx
    refine hx.trans ?_
    dsimp only [C_tot]
    rw [mul_assoc C_step]
    refine mul_le_mul_right ?_ C_step
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hmap : ∀ q ∈ s, ω_of q.val ∈ (Finset.univ : Finset (ι → Fin 3)) :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    set sω := s.filter fun q => ω_of q.val = ω
    set Rset : Finset (ℤ × (ι → ℤ)) := sω.image fun q => r_of q.val
    have hmap2 : ∀ q ∈ sω, r_of q.val ∈ Rset := fun q hq => Finset.mem_image_of_mem _ hq
    rw [← Finset.sum_fiberwise_of_maps_to hmap2, sparseOp_def]
    have hRsub : ∀ r ∈ Rset, r ∈ 𝒮 ω := fun r hr => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨q.val, q.property, (Finset.mem_filter.mp hq).2, rfl⟩
    calc ∑ r ∈ Rset, ∑ q ∈ sω.filter (fun q => r_of q.val = r),
            aCube q.val * (Q q.val).indicator 1 x
        ≤ ∑ r ∈ Rset, (16 : ℝ≥0∞) ^ d *
            ((⨍⁻ y in shiftedDyadicCube ω r.1 r.2, ‖g y‖ₑ ∂volume) *
              (shiftedDyadicCube ω r.1 r.2).indicator 1 x) := by
          refine Finset.sum_le_sum fun r _ => ?_
          set fib := sω.filter fun q => r_of q.val = r
          by_cases hex : ∃ q ∈ fib, x ∈ Q q.val
          · obtain ⟨q₁, hq₁fib, hxq₁⟩ := hex
            have hq₁sω : q₁ ∈ sω := (Finset.mem_filter.mp hq₁fib).1
            have hr₁ : r_of q₁.val = r := (Finset.mem_filter.mp hq₁fib).2
            have hω₁ : ω_of q₁.val = ω := (Finset.mem_filter.mp hq₁sω).2
            have hsingle : ∑ q ∈ fib, aCube q.val * (Q q.val).indicator 1 x = aCube q₁.val := by
              rw [Finset.sum_eq_single q₁]
              · rw [indicator_of_mem hxq₁, Pi.one_apply, mul_one]
              · intro q hq hne
                have hrq : r_of q.val = r := (Finset.mem_filter.mp hq).2
                have hlev : q.val.1 = q₁.val.1 := by
                  have h1 : q.val.1 + 4 = r.1 := congrArg Prod.fst hrq
                  have h2 : q₁.val.1 + 4 = r.1 := congrArg Prod.fst hr₁
                  omega
                have hmne : q.val.2 ≠ q₁.val.2 := fun hm =>
                  hne (Subtype.ext (Prod.ext hlev hm))
                have hnot : x ∉ Q q.val := fun hxq => by
                  have hxq' : x ∈ shiftedDyadicCube ω₀ q₁.val.1 q.val.2 := hlev ▸ hxq
                  exact disjoint_left.mp (disjoint_shiftedDyadicCube.mpr hmne) hxq' hxq₁
                rw [indicator_of_notMem hnot, mul_zero]
              · intro hnot; exact absurd hq₁fib hnot
            rw [hsingle]
            have hsub_r : F5 q₁.val ⊆ shiftedDyadicCube ω r.1 r.2 := by
              rw [← hω₁, ← hr₁]; exact hF5_cov q₁.val
            have hxr : x ∈ shiftedDyadicCube ω r.1 r.2 :=
              hsub_r (shiftedDyadicCube_subset_fiveCube ω₀ q₁.val.1 q₁.val.2 hxq₁)
            rw [indicator_of_mem hxr, Pi.one_apply, mul_one]
            have hvol_r : volume (shiftedDyadicCube ω r.1 r.2) =
                (16 : ℝ≥0∞) ^ d * volume (Q q₁.val) := by
              have hr1' : r.1 = q₁.val.1 + 4 := by rw [← hr₁]
              dsimp only [Q]
              rw [hr1', volume_shiftedDyadicCube, volume_shiftedDyadicCube,
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow,
                ENNReal.ofReal_mul (by positivity)]
              have h16 : ENNReal.ofReal (((2 : ℝ) ^ (4 : ℤ)) ^ d) = (16 : ℝ≥0∞) ^ d := by
                rw [show ((2 : ℝ) ^ (4 : ℤ)) = 16 by norm_num, ENNReal.ofReal_pow (by norm_num)]
                simp
              rw [mul_comm, h16]
            have hvol_le : volume (Q q₁.val) ≤ volume (F5 q₁.val) :=
              measure_mono (shiftedDyadicCube_subset_fiveCube ω₀ q₁.val.1 q₁.val.2)
            dsimp only [aCube]
            rw [setLAverage_eq, setLAverage_eq, hvol_r]
            calc (∫⁻ y in F5 q₁.val, ‖g y‖ₑ) / volume (F5 q₁.val)
                ≤ (∫⁻ y in shiftedDyadicCube ω r.1 r.2, ‖g y‖ₑ) / volume (Q q₁.val) :=
                  ENNReal.div_le_div (lintegral_mono_set hsub_r) hvol_le
              _ = (16 : ℝ≥0∞) ^ d *
                    ((∫⁻ y in shiftedDyadicCube ω r.1 r.2, ‖g y‖ₑ) /
                      ((16 : ℝ≥0∞) ^ d * volume (Q q₁.val))) := by
                  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
                    ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
                      (Or.inl (ENNReal.pow_ne_top (by norm_num))),
                    ← mul_assoc, ← mul_assoc,
                    ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num))
                      (ENNReal.pow_ne_top (by norm_num)), one_mul]
          · push Not at hex
            have h0 : ∑ q ∈ fib, aCube q.val * (Q q.val).indicator 1 x = 0 :=
              Finset.sum_eq_zero fun q hq => by rw [indicator_of_notMem (hex q hq), mul_zero]
            rw [h0]; exact zero_le
      _ = (16 : ℝ≥0∞) ^ d * ∑ r ∈ Rset,
            (⨍⁻ y in shiftedDyadicCube ω r.1 r.2, ‖g y‖ₑ ∂volume) *
              (shiftedDyadicCube ω r.1 r.2).indicator 1 x := by rw [Finset.mul_sum]
      _ ≤ (16 : ℝ≥0∞) ^ d * ∑' r : 𝒮 ω,
            (⨍⁻ y in shiftedDyadicCube ω r.val.1 r.val.2, ‖g y‖ₑ ∂volume) *
              (shiftedDyadicCube ω r.val.1 r.val.2).indicator 1 x := by
          refine mul_le_mul_right ?_ _
          let embR : {r // r ∈ Rset} → 𝒮 ω := fun r => ⟨r.val, hRsub r.val r.property⟩
          have hinj : Function.Injective embR := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : 𝒮 ω → _) h)
          calc ∑ r ∈ Rset,
                (⨍⁻ y in shiftedDyadicCube ω r.1 r.2, ‖g y‖ₑ ∂volume) *
                  (shiftedDyadicCube ω r.1 r.2).indicator 1 x
              = ∑ r ∈ Rset.attach,
                  (⨍⁻ y in shiftedDyadicCube ω r.val.1 r.val.2, ‖g y‖ₑ ∂volume) *
                    (shiftedDyadicCube ω r.val.1 r.val.2).indicator 1 x :=
                (Finset.sum_attach Rset _).symm
            _ = ∑ r ∈ Rset.attach.image embR,
                  (⨍⁻ y in shiftedDyadicCube ω r.val.1 r.val.2, ‖g y‖ₑ ∂volume) *
                    (shiftedDyadicCube ω r.val.1 r.val.2).indicator 1 x := by
                rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            _ ≤ _ := sum_le_tsum _

end SparseDomination


/-! ### 2. Weighted $L^2(w)$ Bound on `ι → ℝ` via Sparse Domination and Moen's Theorem -/

section WeightedL2Pi

variable {ι H G : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma finset_sum_sq_le {α : Type*} (s : Finset α) (u : α → ℝ≥0∞) :
    (∑ a ∈ s, u a) ^ (2 : ℝ) ≤ (s.card : ℝ≥0∞) ^ (2 : ℝ) * ∑ a ∈ s, u a ^ (2 : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp
  · obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image s u hs_ne
    have hle : ∑ a ∈ s, u a ≤ (s.card : ℝ≥0∞) * u a₀ := by
      calc ∑ a ∈ s, u a ≤ ∑ _a ∈ s, u a₀ := Finset.sum_le_sum fun a ha => hmax a ha
        _ = (s.card : ℝ≥0∞) * u a₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (∑ a ∈ s, u a) ^ (2 : ℝ)
        ≤ ((s.card : ℝ≥0∞) * u a₀) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle zero_le_two
      _ = (s.card : ℝ≥0∞) ^ (2 : ℝ) * u a₀ ^ (2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ zero_le_two
      _ ≤ (s.card : ℝ≥0∞) ^ (2 : ℝ) * ∑ b ∈ s, u b ^ (2 : ℝ) :=
          mul_le_mul_right (Finset.single_le_sum (f := fun b => u b ^ (2 : ℝ))
            (fun _ _ => zero_le) ha₀) _

/-- **Sharp linear-$A_2$ weighted $L^2$ bound on `ι → ℝ`**: for a Calderón–Zygmund operator `T'` on
`L²(ι → ℝ)` of weak type `(1, 1)` with standard kernel `K'`, there exists `C : ℝ≥0` depending only
on `d, C₁, δ, A_T` such that for every weight `w` with dyadic $A_2$ characteristic at most `K_w`,
`(∫⁻ ‖T' f‖ₑ² w)^(1/2) ≤ C * K_w * (∫⁻ ‖f‖ₑ² w)^(1/2)`. -/
theorem exists_sharp_A2_bound_pi
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {K' : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G} {C₀ C₁ A_T : ℝ≥0} {δ : ℝ}
    (hK'_meas : StronglyMeasurable (Function.uncurry K')) (hδ : 0 < δ)
    (hsize : ∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ)))
    (hsmooth₁ : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K' x y - K' x' y‖ ≤
        C₁ * (dist x x' ^ δ * dist x' y ^ (-((Fintype.card ι : ℝ) + δ))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (s : Set (ι → ℝ)), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y))
    (hweak : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ) :
    ∃ C : ℝ≥0, ∀ (w : (ι → ℝ) → ℝ≥0∞) (K_w : ℝ≥0∞),
      AEMeasurable w volume →
      (∀ᵐ x, 0 < w x ∧ w x < ∞) →
      (∀ (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ), ∫⁻ x in shiftedDyadicCube ω k m, w x < ∞) →
      (∀ (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ), ∫⁻ x in shiftedDyadicCube ω k m, (w x)⁻¹ < ∞) →
      (∀ (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ),
        (⨍⁻ x in shiftedDyadicCube ω k m, w x ∂volume) *
          (⨍⁻ x in shiftedDyadicCube ω k m, (w x)⁻¹ ∂volume) ≤ K_w) →
      ∀ f : Lp H 2 (volume : Measure (ι → ℝ)),
        (∫⁻ x, ‖T' f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) ≤
          (C : ℝ≥0∞) * K_w * (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) := by
  classical
  obtain ⟨C_sp, hsp⟩ :=
    exists_sparse_domination_on_cube T' hK'_meas hδ hsize hsmooth₁ hrep hweak
  set d := Fintype.card ι
  set M_s : ℝ≥0 := 2 * 16 ^ d
  set N : ℝ≥0 := 3 ^ d
  set C_tot : ℝ≥0 := C_sp * N * N * (8 * M_s)
  refine ⟨C_tot, fun w K_w hw_meas hw_pos hw_fin hσ_fin hA2 f => ?_⟩
  let ω₀ : ι → Fin 3 := fun _ => 1
  let mK : ℕ → ι → ℤ := fun K => shiftedDyadicIndex ω₀ K 0
  let QK : ℕ → Set (ι → ℝ) := fun K => expandingCube K
  have hQK_eq : ∀ K : ℕ, QK K = shiftedDyadicCube ω₀ K (mK K) := fun K => expandingCube_def K
  have hQK_meas : ∀ K : ℕ, MeasurableSet (QK K) := fun K => by
    rw [hQK_eq]; exact measurableSet_shiftedDyadicCube ω₀ K (mK K)
  let fK : ℕ → Lp H 2 (volume : Measure (ι → ℝ)) := fun K => lpIndicator (QK K) (hQK_meas K) f
  have hfive_fK : ∀ K : ℕ,
      lpIndicator (fiveCube ω₀ K (mK K)) (measurableSet_fiveCube ω₀ K (mK K)) (fK K) = fK K := by
    intro K
    dsimp only [fK]
    rw [lpIndicator_inter]
    refine Lp.ext_iff.mpr ?_
    filter_upwards [coeFn_lpIndicator (fiveCube ω₀ K (mK K) ∩ QK K)
        ((measurableSet_fiveCube ω₀ K (mK K)).inter (hQK_meas K)) f,
      coeFn_lpIndicator (QK K) (hQK_meas K) f] with x h1 h2
    have hinter : fiveCube ω₀ K (mK K) ∩ QK K = QK K :=
      inter_eq_right.mpr (by rw [hQK_eq]; exact shiftedDyadicCube_subset_fiveCube ω₀ K (mK K))
    rw [h1, h2, hinter]
  -- Step 1: Uniform weighted `L²(w)` bound on `QK K` for every `K : ℕ`
  have hbound_K : ∀ K : ℕ,
      ∫⁻ x in QK K, ‖T' (fK K) x‖ₑ ^ (2 : ℝ) * w x ≤
        ((C_tot : ℝ≥0∞) * K_w) ^ (2 : ℝ) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x := by
    intro K
    obtain ⟨𝒮, E, hE_meas, hE_sub, hE_disj, hE_sparse, hdom⟩ := hsp ω₀ (K, mK K) (fK K)
    rw [hfive_fK K, ← hQK_eq K] at hdom
    have hfK_le : ∫⁻ x, ‖fK K x‖ₑ ^ (2 : ℝ) * w x ≤ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x := by
      refine lintegral_mono_ae ?_
      filter_upwards [coeFn_lpIndicator (QK K) (hQK_meas K) f] with x hx
      refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ zero_le_two) (w x)
      rw [hx]
      by_cases hmem : x ∈ QK K <;> simp [hmem]
    have hmoen : ∀ ω : ι → Fin 3,
        ∫⁻ x, sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x ^ (2 : ℝ) * w x ≤
          (8 * (M_s : ℝ≥0∞) * K_w) ^ (2 : ℝ) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x := by
      intro ω
      have hsp_bd := lintegral_sq_sparseOp_rpow_le ω (𝒮 ω)
        (fun r hr => hE_meas ω r hr)
        (fun r hr => hE_sub ω r hr)
        (hE_disj ω)
        (fun r hr => by
          have h := hE_sparse ω r hr
          simpa [M_s] using h)
        hw_meas hw_pos
        (fun r _ => hw_fin ω r.1 r.2)
        (fun r _ => hσ_fin ω r.1 r.2)
        (fun r _ => hA2 ω r.1 r.2)
        (Lp.aestronglyMeasurable (fK K)).eNorm
      have hsq := ENNReal.rpow_le_rpow hsp_bd zero_le_two
      rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ← ENNReal.rpow_mul] at hsq
      have h12 : ((1 : ℝ) / 2) * 2 = 1 := by norm_num
      rw [h12, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
      exact hsq.trans (mul_le_mul_right hfK_le _)
    have hcard : ((Finset.univ : Finset (ι → Fin 3)).card : ℝ≥0∞) = (N : ℝ≥0∞) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp [N, d]
    have hN_le : (N : ℝ≥0∞) ≤ (N : ℝ≥0∞) ^ (2 : ℝ) := by
      have h1N : (1 : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
        have : (1 : ℝ≥0) ≤ N := one_le_pow₀ (by norm_num)
        exact_mod_cast this
      calc (N : ℝ≥0∞) = (N : ℝ≥0∞) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ≥0∞) * (N : ℝ≥0∞) := mul_le_mul_right h1N _
        _ = (N : ℝ≥0∞) ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
    have hpt_sq : ∀ᵐ x ∂volume.restrict (QK K),
        ‖T' (fK K) x‖ₑ ^ (2 : ℝ) * w x ≤
          ((C_sp : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞) ^ (2 : ℝ)) *
            ∑ ω : ι → Fin 3,
              sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x ^ (2 : ℝ) * w x := by
      filter_upwards [hdom] with x hx
      have hsq := ENNReal.rpow_le_rpow hx zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two] at hsq
      have hsum_sq := finset_sum_sq_le (Finset.univ : Finset (ι → Fin 3))
        (fun ω => sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x)
      rw [hcard] at hsum_sq
      calc ‖T' (fK K) x‖ₑ ^ (2 : ℝ) * w x
          ≤ ((C_sp : ℝ≥0∞) ^ (2 : ℝ) *
              (∑ ω : ι → Fin 3, sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x) ^ (2 : ℝ)) * w x :=
            mul_le_mul_left hsq (w x)
        _ ≤ ((C_sp : ℝ≥0∞) ^ (2 : ℝ) *
              ((N : ℝ≥0∞) ^ (2 : ℝ) *
                ∑ ω : ι → Fin 3, sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x ^ (2 : ℝ))) * w x :=
            mul_le_mul_left (mul_le_mul_right hsum_sq _) (w x)
        _ = ((C_sp : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞) ^ (2 : ℝ)) *
              ∑ ω : ι → Fin 3,
                sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x ^ (2 : ℝ) * w x := by
            rw [mul_assoc, mul_assoc, Finset.sum_mul, ← mul_assoc ((C_sp : ℝ≥0∞) ^ (2 : ℝ))]
    have hmeas_sum : AEMeasurable
        (fun x => ∑ ω : ι → Fin 3,
          sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x ^ (2 : ℝ) * w x) volume :=
      Finset.aemeasurable_fun_sum Finset.univ fun ω _ =>
        ((measurable_sparseOp ω (𝒮 ω) _).pow_const (2 : ℝ)).aemeasurable.mul hw_meas
    calc ∫⁻ x in QK K, ‖T' (fK K) x‖ₑ ^ (2 : ℝ) * w x
        ≤ ∫⁻ x in QK K,
            ((C_sp : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞) ^ (2 : ℝ)) *
              ∑ ω : ι → Fin 3,
                sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x ^ (2 : ℝ) * w x :=
          lintegral_mono_ae hpt_sq
      _ ≤ ∫⁻ x,
            ((C_sp : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞) ^ (2 : ℝ)) *
              ∑ ω : ι → Fin 3,
                sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x ^ (2 : ℝ) * w x :=
          setLIntegral_le_lintegral (QK K) _
      _ = ((C_sp : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞) ^ (2 : ℝ)) *
            ∑ ω : ι → Fin 3,
              ∫⁻ x, sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x ^ (2 : ℝ) * w x := by
          rw [lintegral_const_mul'' _ hmeas_sum,
            lintegral_finsetSum'
              (f := fun ω x => sparseOp ω (𝒮 ω) (fun y => ‖fK K y‖ₑ) x ^ (2 : ℝ) * w x)
              Finset.univ fun ω _ =>
                ((measurable_sparseOp ω (𝒮 ω) _).pow_const (2 : ℝ)).aemeasurable.mul hw_meas]
      _ ≤ ((C_sp : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞) ^ (2 : ℝ)) *
            ∑ _ω : ι → Fin 3,
              ((8 * (M_s : ℝ≥0∞) * K_w) ^ (2 : ℝ) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x) :=
          mul_le_mul_right (Finset.sum_le_sum fun ω _ => hmoen ω) _
      _ = ((C_sp : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞) ^ (2 : ℝ)) *
            ((N : ℝ≥0∞) * ((8 * (M_s : ℝ≥0∞) * K_w) ^ (2 : ℝ) *
              ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ((C_sp : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞) ^ (2 : ℝ)) *
            ((N : ℝ≥0∞) ^ (2 : ℝ) * ((8 * (M_s : ℝ≥0∞) * K_w) ^ (2 : ℝ) *
              ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x)) :=
          mul_le_mul_right (mul_le_mul_left hN_le _) _
      _ = ((C_tot : ℝ≥0∞) * K_w) ^ (2 : ℝ) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x := by
          have hC_sq : ((C_tot : ℝ≥0∞) * K_w) ^ (2 : ℝ) =
              (C_sp : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞) ^ (2 : ℝ) *
                (8 * (M_s : ℝ≥0∞) * K_w) ^ (2 : ℝ) := by
            rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two,
              sq, sq, sq, sq]
            dsimp only [C_tot]
            push_cast
            ring
          rw [hC_sq]; ring
  -- Step 2: `fK K → f` in `L²(volume)` by dominated convergence
  have hfK_tend : Tendsto fK atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
      (.of_forall fun K => Lp.aestronglyMeasurable (fK K))
      (Lp.memLp f) (C := 1)
      (.of_forall fun K => by
        filter_upwards [coeFn_lpIndicator (QK K) (hQK_meas K) f] with x hx
        rw [hx, ENNReal.coe_one, one_mul]
        by_cases hmem : x ∈ QK K <;> simp [hmem])
      ?_
    filter_upwards [ae_all_iff.mpr fun K => coeFn_lpIndicator (QK K) (hQK_meas K) f] with x hx
    have hmem_ex : ∃ K₀ : ℕ, x ∈ QK K₀ := by
      have hxU : x ∈ ⋃ K : ℕ, QK K := by
        change x ∈ ⋃ K : ℕ, expandingCube K
        rw [iUnion_expandingCube]; exact mem_univ x
      exact mem_iUnion.mp hxU
    obtain ⟨K₀, hK₀⟩ := hmem_ex
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with K hK
    symm
    rw [hx K, indicator_of_mem (expandingCube_mono hK hK₀)]
  -- Step 3: Extract an a.e. convergent subsequence of `T' (fK K)` and apply Fatou's lemma
  have hTfK_tend : Tendsto (fun K => T' (fK K)) atTop (𝓝 (T' f)) :=
    (T'.continuous.tendsto f).comp hfK_tend
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hTfK_tend).exists_seq_tendsto_ae
  let u : ℕ → (ι → ℝ) → ℝ≥0∞ := fun n =>
    (QK (φ n)).indicator (fun y => ‖T' (fK (φ n)) y‖ₑ ^ (2 : ℝ) * w y)
  have hu_meas : ∀ n : ℕ, AEMeasurable (u n) volume := fun n =>
    (((Lp.aestronglyMeasurable (T' (fK (φ n)))).eNorm.pow_const (2 : ℝ)).mul hw_meas).indicator
      (hQK_meas (φ n))
  have hu_ae : ∀ᵐ x, ‖T' f x‖ₑ ^ (2 : ℝ) * w x = liminf (fun n => u n x) atTop := by
    filter_upwards [hφ_ae, hw_pos] with x hx_tend ⟨_, hwx_top⟩
    have hmem_ex : ∃ K₀ : ℕ, x ∈ QK K₀ := by
      have hxU : x ∈ ⋃ K : ℕ, QK K := by
        change x ∈ ⋃ K : ℕ, expandingCube K
        rw [iUnion_expandingCube]; exact mem_univ x
      exact mem_iUnion.mp hxU
    obtain ⟨K₀, hK₀⟩ := hmem_ex
    have hlim_u : Tendsto (fun n => u n x) atTop (𝓝 (‖T' f x‖ₑ ^ (2 : ℝ) * w x)) := by
      have hlim_base : Tendsto (fun n => ‖T' (fK (φ n)) x‖ₑ ^ (2 : ℝ) * w x)
          atTop (𝓝 (‖T' f x‖ₑ ^ (2 : ℝ) * w x)) := by
        have hen : Tendsto (fun n => ‖T' (fK (φ n)) x‖ₑ) atTop (𝓝 ‖T' f x‖ₑ) :=
          (continuous_eNorm.tendsto _).comp hx_tend
        have hsq : Tendsto (fun n => ‖T' (fK (φ n)) x‖ₑ ^ (2 : ℝ)) atTop
            (𝓝 (‖T' f x‖ₑ ^ (2 : ℝ))) :=
          (ENNReal.continuous_rpow_const.tendsto _).comp hen
        exact ENNReal.Tendsto.mul_const hsq (Or.inr hwx_top.ne)
      refine hlim_base.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with n hn
      have hmem : x ∈ QK (φ n) := expandingCube_mono (hn.trans (hφ_mono.id_le n)) hK₀
      dsimp only [u]
      exact (indicator_of_mem hmem (fun y => ‖T' (fK (φ n)) y‖ₑ ^ (2 : ℝ) * w y)).symm
    exact hlim_u.liminf_eq.symm
  have hsq_le : ∫⁻ x, ‖T' f x‖ₑ ^ (2 : ℝ) * w x ≤
      ((C_tot : ℝ≥0∞) * K_w) ^ (2 : ℝ) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x := by
    calc ∫⁻ x, ‖T' f x‖ₑ ^ (2 : ℝ) * w x
        = ∫⁻ x, liminf (fun n => u n x) atTop := lintegral_congr_ae hu_ae
      _ ≤ liminf (fun n => ∫⁻ x, u n x) atTop := lintegral_liminf_le' hu_meas
      _ ≤ ((C_tot : ℝ≥0∞) * K_w) ^ (2 : ℝ) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x := by
          refine Filter.liminf_le_of_frequently_le' (.of_forall fun n => ?_)
          dsimp only [u]
          rw [lintegral_indicator (hQK_meas (φ n))]
          exact hbound_K (φ n)
  have hr := ENNReal.rpow_le_rpow hsq_le (show (0 : ℝ) ≤ 1 / 2 by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hr
  exact hr

end WeightedL2Pi

/-! ### 3. Coordinate Transfer to Finite-Dimensional Real Inner Product Spaces -/

section CoordinateTransfer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private noncomputable def coord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    (ι → ℝ) ≃ᵐ V :=
  (MeasurableEquiv.toLp 2 (ι → ℝ)).trans b.measurableEquiv.symm

private lemma coord_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (x : ι → ℝ) :
    coord b x = b.repr.symm (toLp 2 x) :=
  rfl

private lemma continuous_coord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    Continuous (coord b) :=
  b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 _)

private lemma dist_le_dist_coord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (x x' : ι → ℝ) : dist x x' ≤ dist (coord b x) (coord b x') := by
  rw [coord_apply, coord_apply, LinearIsometryEquiv.dist_map]
  simpa using (PiLp.lipschitzWith_ofLp 2 (fun _ : ι => ℝ)).dist_le_mul (toLp 2 x) (toLp 2 x')

private lemma dist_coord_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (x x' : ι → ℝ) :
    dist (coord b x) (coord b x') ≤ NNReal.sqrt (Fintype.card ι) * dist x x' := by
  rw [coord_apply, coord_apply, LinearIsometryEquiv.dist_map]
  have h := (PiLp.lipschitzWith_toLp 2 (fun _ : ι => ℝ)).dist_le_mul x x'
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
  rwa [NNReal.sqrt_eq_rpow]

variable [FiniteDimensional ℝ V]

private lemma measurePreserving_coord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    MeasurePreserving (coord b) :=
  b.measurePreserving_measurableEquiv.symm.comp (PiLp.volume_preserving_toLp ι)

private noncomputable def lpCoord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E 2 (volume : Measure V) ≃ₗᵢ[ℝ] Lp E 2 (volume : Measure (ι → ℝ)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_coord b)
    (measurePreserving_coord b).symm (.of_forall fun v => (coord b).apply_symm_apply v)

private lemma coeFn_lpCoord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Lp E 2 (volume : Measure V)) : lpCoord b E f =ᵐ[volume] f ∘ coord b :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ..

private lemma coeFn_lpCoord_symm {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Lp E 2 (volume : Measure (ι → ℝ))) :
    (lpCoord b E).symm f =ᵐ[volume] f ∘ (coord b).symm :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ..

private noncomputable def coordConj {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) :
    Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp F 2 (volume : Measure (ι → ℝ)) :=
  (lpCoord b F : Lp F 2 (volume : Measure V) →L[ℝ] _) ∘L T ∘L
    ((lpCoord b E).symm : Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] _)

private lemma coordConj_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
    (f : Lp E 2 (volume : Measure (ι → ℝ))) :
    coordConj b T f = lpCoord b F (T ((lpCoord b E).symm f)) :=
  rfl

private lemma coordConj_lpCoord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
    (f : Lp E 2 (volume : Measure V)) :
    coordConj b T (lpCoord b E f) = lpCoord b F (T f) := by
  rw [coordConj_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem hytonen_sharp_A2_of_orthonormalBasis [Nontrivial V]
    {ι H G : Type*} [Fintype ι] [Nonempty ι] (b : OrthonormalBasis ι ℝ V)
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} {C₀ C₁ A_T : ℝ≥0} {δ : ℝ}
    (hK_meas : StronglyMeasurable (Function.uncurry K)) (hδ : 0 < δ)
    (hsize : ∀ x y, x ≠ y → ‖K x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ)))
    (hsmooth₁ : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K x y - K x' y‖ ≤
        C₁ * (dist x x' ^ δ * dist x' y ^ (-(Module.finrank ℝ V + δ))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z))
    (hweak : ∀ (f : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖T f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ) :
    ∃ C : ℝ≥0, ∀ (w : V → ℝ≥0∞), IsMuckenhouptWeight (volume : Measure V) 2 w →
      ∀ f : Lp H 2 (volume : Measure V),
        (∫⁻ x, ‖T f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) ≤
          (C : ℝ≥0∞) * muckenhouptConst (volume : Measure V) 2 w *
            (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) := by
  set e := coord b
  have he := measurePreserving_coord b
  set T' := coordConj b T
  set K' : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G := fun x y => K (e x) (e y)
  have hdim : Module.finrank ℝ V = Fintype.card ι := b.repr.toLinearEquiv.finrank_eq.trans
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := ι))
  set d := Fintype.card ι
  set L : ℝ≥0 := NNReal.sqrt d
  have hL_ge1 : 1 ≤ L := NNReal.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)
  have hL_pos : (0 : ℝ) < L := by
    have : (0 : ℝ≥0) < L := zero_lt_one.trans_le hL_ge1
    exact_mod_cast this
  -- Transfer kernel measurability, size, and first-variable smoothness to `ι → ℝ`
  have hK'_meas : StronglyMeasurable (Function.uncurry K') :=
    hK_meas.comp_measurable (e.measurable.prodMap e.measurable)
  have hsize' : ∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-(d : ℝ)) := fun x y hne => by
    have hxy : 0 < dist x y := dist_pos.mpr hne
    have hdist : dist x y ≤ dist (e x) (e y) := dist_le_dist_coord b x y
    have h := hsize (e x) (e y) (dist_pos.mp (hxy.trans_le hdist))
    rw [hdim] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hxy hdist (neg_nonpos.mpr (Nat.cast_nonneg _))) C₀.coe_nonneg)
  set C₁' : ℝ≥0 := C₁ * L ^ δ + 2 * C₀ * (2 * L) ^ ((d : ℝ) + δ)
  have hsmooth₁' : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K' x y - K' x' y‖ ≤ C₁' * (dist x x' ^ δ * dist x' y ^ (-((d : ℝ) + δ))) := by
    intro x x' y hcond
    have hsize_flip : ∀ u v, 0 < dist u v → ‖K (e v) (e u)‖ ≤ C₀ * dist u v ^ (-(d : ℝ)) :=
      fun u v huv => by
        rw [dist_comm] at huv ⊢
        exact hsize' v u (dist_pos.mp huv)
    have hsm_flip : ∀ u v v', (2 * L : ℝ≥0) * dist v v' < dist u v' →
        ‖K (e v) (e u) - K (e v') (e u)‖ ≤
          (C₁ * L ^ δ : ℝ≥0) * (dist v v' ^ δ * dist u v' ^ (-((d : ℝ) + δ))) := by
      intro u v v' h
      have h1 : dist (e v) (e v') ≤ L * dist v v' := dist_coord_le b v v'
      have h2 : dist v' u ≤ dist (e v') (e u) := dist_le_dist_coord b v' u
      have huv' : 0 < dist u v' := lt_of_le_of_lt (by positivity) h
      rw [dist_comm u v'] at h huv' ⊢
      push_cast at h ⊢
      have hraw := hsmooth₁ (e v) (e v') (e u) (by linarith)
      rw [hdim] at hraw
      refine hraw.trans ?_
      have h3 : dist (e v) (e v') ^ δ ≤ (L : ℝ) ^ δ * dist v v' ^ δ := by
        rw [← Real.mul_rpow L.coe_nonneg dist_nonneg]
        exact Real.rpow_le_rpow dist_nonneg h1 hδ.le
      have h4 : dist (e v') (e u) ^ (-((d : ℝ) + δ)) ≤ dist v' u ^ (-((d : ℝ) + δ)) :=
        Real.rpow_le_rpow_of_nonpos huv' h2 (by linarith [Nat.cast_nonneg (α := ℝ) d])
      calc (C₁ : ℝ) * (dist (e v) (e v') ^ δ * dist (e v') (e u) ^ (-((d : ℝ) + δ)))
          ≤ (C₁ : ℝ) * (((L : ℝ) ^ δ * dist v v' ^ δ) * dist v' u ^ (-((d : ℝ) + δ))) := by
            gcongr
        _ = (C₁ : ℝ) * (L : ℝ) ^ δ * (dist v v' ^ δ * dist v' u ^ (-((d : ℝ) + δ))) := by ring
    have hres := TauCeti.norm_sub_le_mul_rpow_of_norm_le_mul_rpow
      (K := fun u v => K (e v) (e u)) (n := (d : ℝ)) (δ := δ) (x := y) (y := x) (y' := x')
      (Nat.cast_nonneg d) (by linarith [Nat.cast_nonneg (α := ℝ) d])
      (le_mul_of_one_le_right zero_le_two hL_ge1) hsize_flip hsm_flip
      (by rwa [dist_comm y x'])
    simpa only [dist_comm y x', C₁', K'] using hres
  -- Transfer off-support kernel representation to `ι → ℝ`
  have hrep' : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (s : Set (ι → ℝ)), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y) := by
    intro f s hs hf
    set g := (lpCoord b H).symm f
    have hg := coeFn_lpCoord_symm b f
    have hsV : IsCompact (e '' s) := hs.image (continuous_coord b)
    have hgs : ∀ᵐ v, v ∉ e '' s → g v = 0 := by
      filter_upwards [hg, he.symm.quasiMeasurePreserving.ae hf] with v hv hv' hvs
      rw [hv]
      exact hv' fun hmem => hvs ⟨e.symm v, hmem, e.apply_symm_apply v⟩
    have hge : g ∘ e =ᵐ[volume] f := by
      filter_upwards [he.quasiMeasurePreserving.ae_eq_comp hg] with x hx
      simpa using hx
    filter_upwards [coeFn_lpCoord b (T g), he.quasiMeasurePreserving.ae (hrep g _ hsV hgs)]
      with x hx hrepx hxs
    rw [coordConj_apply, hx, Function.comp_apply,
      hrepx fun ⟨z, hz, hzx⟩ => hxs (e.injective hzx ▸ hz),
      ← he.integral_comp' (fun z => K (e x) z (g z))]
    exact integral_congr_ae (hge.mono fun z hz => congrArg (K (e x) (e z)) hz)
  -- Transfer weak-`(1, 1)` bound to `ι → ℝ`
  have hweak' : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ := by
    intro f t
    set g := (lpCoord b H).symm f
    have hge : g ∘ e =ᵐ[volume] f := by
      filter_upwards [he.quasiMeasurePreserving.ae_eq_comp (coeFn_lpCoord_symm b f)] with x hx
      simpa using hx
    have hTge : (T' f : (ι → ℝ) → G) =ᵐ[volume] (T g : V → G) ∘ e := coeFn_lpCoord b (T g)
    have hmeas_eq : volume {x | t < ‖T' f x‖ₑ} = volume {v | t < ‖T g v‖ₑ} := by
      have hset : ({x | t < ‖T' f x‖ₑ} : Set (ι → ℝ)) =ᵐ[volume]
          e ⁻¹' {v | t < ‖T g v‖ₑ} := by
        filter_upwards [hTge] with x hx
        simp only [mem_ofPred_eq, mem_preimage, hx, Function.comp_apply]
      rw [measure_congr hset, ← e.measurableEmbedding.map_apply, he.map_eq]
    have hL1_eq : ∫⁻ x, ‖f x‖ₑ = ∫⁻ v, ‖g v‖ₑ := by
      calc ∫⁻ x, ‖f x‖ₑ = ∫⁻ x, ‖g (e x)‖ₑ :=
            lintegral_congr_ae (hge.symm.mono fun x hx => by dsimp only; rw [hx]; rfl)
        _ = ∫⁻ v, ‖g v‖ₑ := he.lintegral_comp_emb e.measurableEmbedding (fun v => ‖g v‖ₑ)
    rw [hmeas_eq, hL1_eq]
    exact hweak g t
  -- Obtain sharp `A₂` bound on `ι → ℝ`
  obtain ⟨C_pi, hpi⟩ :=
    exists_sharp_A2_bound_pi T' hK'_meas hδ hsize' hsmooth₁' hrep' hweak'
  -- Ball-to-cube volume ratio `γ = (√d)^d * volume (ball (0 : V) 1)`
  set γ : ℝ≥0∞ := ENNReal.ofReal (L : ℝ) ^ d * volume (ball (0 : V) 1)
  have hγ_pos : γ ≠ 0 := mul_ne_zero
    (pow_ne_zero d (ENNReal.ofReal_pos.mpr hL_pos).ne')
    (measure_ball_pos (volume : Measure V) 0 one_pos).ne'
  have hγ_fin : γ ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne
  refine ⟨C_pi * γ.toNNReal * γ.toNNReal, fun w hw f => ?_⟩
  set w' : (ι → ℝ) → ℝ≥0∞ := w ∘ e
  have hw'_meas : AEMeasurable w' volume :=
    AEMeasurable.comp_quasiMeasurePreserving hw.1 he.quasiMeasurePreserving
  have hw'_pos : ∀ᵐ x, 0 < w' x ∧ w' x < ∞ := he.quasiMeasurePreserving.ae hw.2.1
  -- Dual weight `σ v = (w v)⁻¹` is also an `A₂` weight
  have hσ_wt : IsMuckenhouptWeight (volume : Measure V) 2 (fun v => (w v)⁻¹) := by
    have heq : (fun v => w v ^ (-(1 / ((2 : ℝ) - 1)))) = fun v => (w v)⁻¹ := by
      ext v
      rw [show -(1 / ((2 : ℝ) - 1)) = (-1 : ℝ) by norm_num, ENNReal.rpow_neg_one]
    have hdual := (isMuckenhouptWeight_dual_iff Real.HolderConjugate.two_two hw.1 hw.2.1).mpr hw
    rwa [heq] at hdual
  -- For every shifted dyadic cube `Q`, `e '' Q ⊆ ball (e c) (L * 2^k)` with volume `γ * |Q|`
  have hcube_ball : ∀ (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ),
      let r : ℝ := (L : ℝ) * (2 : ℝ) ^ k
      0 < r ∧ e '' shiftedDyadicCube ω k m ⊆ ball (e (shiftedCenter ω k m)) r ∧
        volume (ball (e (shiftedCenter ω k m)) r) = γ * volume (shiftedDyadicCube ω k m) := by
    intro ω k m
    set c := shiftedCenter ω k m
    set r : ℝ := (L : ℝ) * (2 : ℝ) ^ k
    have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hr_pos : 0 < r := mul_pos hL_pos hk_pos
    refine ⟨hr_pos, ?_, ?_⟩
    · rintro v ⟨y, hy, rfl⟩
      rw [mem_ball]
      have hyc : dist y c ≤ (2 : ℝ) ^ k / 2 :=
        mem_closedBall.mp (shiftedDyadicCube_subset_closedBall ω k m hy)
      have h1 : dist (e y) (e c) ≤ (L : ℝ) * dist y c := dist_coord_le b y c
      have h2 : (L : ℝ) * dist y c ≤ (L : ℝ) * ((2 : ℝ) ^ k / 2) :=
        mul_le_mul_of_nonneg_left hyc L.coe_nonneg
      have h3 : (L : ℝ) * ((2 : ℝ) ^ k / 2) < r := by dsimp only [r]; nlinarith
      exact h1.trans_lt (h2.trans_lt h3)
    · rw [Measure.addHaar_ball (volume : Measure V) (e c) hr_pos.le, hdim,
        volume_shiftedDyadicCube ω k m]
      dsimp only [r, γ, d]
      rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow L.coe_nonneg]
      ring
  have hw'_fin : ∀ (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ),
      ∫⁻ x in shiftedDyadicCube ω k m, w' x < ∞ := by
    intro ω k m
    obtain ⟨hr_pos, hsub, _⟩ := hcube_ball ω k m
    dsimp only [w', Function.comp_apply, e]
    rw [he.setLIntegral_comp_emb e.measurableEmbedding w (shiftedDyadicCube ω k m)]
    refine (lintegral_mono_set hsub).trans_lt ?_
    rw [← withDensity_apply _ measurableSet_ball]
    exact hw.withDensity_ball_lt_top one_lt_two hr_pos measure_ball_lt_top
  have hσ'_fin : ∀ (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ),
      ∫⁻ x in shiftedDyadicCube ω k m, (w' x)⁻¹ < ∞ := by
    intro ω k m
    obtain ⟨hr_pos, hsub, _⟩ := hcube_ball ω k m
    dsimp only [w', Function.comp_apply, e]
    rw [he.setLIntegral_comp_emb e.measurableEmbedding (fun v => (w v)⁻¹)
      (shiftedDyadicCube ω k m)]
    refine (lintegral_mono_set hsub).trans_lt ?_
    rw [← withDensity_apply _ measurableSet_ball]
    exact hσ_wt.withDensity_ball_lt_top one_lt_two hr_pos measure_ball_lt_top
  have hA2' : ∀ (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ),
      (⨍⁻ x in shiftedDyadicCube ω k m, w' x ∂volume) *
        (⨍⁻ x in shiftedDyadicCube ω k m, (w' x)⁻¹ ∂volume) ≤
          γ * γ * muckenhouptConst (volume : Measure V) 2 w := by
    intro ω k m
    obtain ⟨hr_pos, hsub, hvol_eq⟩ := hcube_ball ω k m
    set Q := shiftedDyadicCube ω k m
    set B := ball (e (shiftedCenter ω k m)) ((L : ℝ) * (2 : ℝ) ^ k)
    have havg_le : ∀ u : V → ℝ≥0∞,
        ⨍⁻ x in Q, u (e x) ∂volume ≤ γ * ⨍⁻ v in B, u v ∂volume := fun u => by
      rw [setLAverage_eq, setLAverage_eq,
        he.setLIntegral_comp_emb e.measurableEmbedding u Q, hvol_eq]
      calc (∫⁻ v in e '' Q, u v) / volume Q
          ≤ (∫⁻ v in B, u v) / volume Q := ENNReal.div_le_div_right (lintegral_mono_set hsub) _
        _ = γ * ((∫⁻ v in B, u v) / (γ * volume Q)) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl hγ_pos) (Or.inl hγ_fin),
              ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hγ_pos hγ_fin, one_mul]
    have hball_A2 : (⨍⁻ v in B, w v ∂volume) * (⨍⁻ v in B, (w v)⁻¹ ∂volume) ≤
        muckenhouptConst (volume : Measure V) 2 w := by
      have h := mul_rpow_setLAverage_le_muckenhouptConst (volume : Measure V) 2 w
        (e (shiftedCenter ω k m)) hr_pos
      rw [show -(1 / ((2 : ℝ) - 1)) = (-1 : ℝ) by norm_num,
        show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
      simpa only [ENNReal.rpow_neg_one] using h
    calc (⨍⁻ x in Q, w' x ∂volume) * (⨍⁻ x in Q, (w' x)⁻¹ ∂volume)
        ≤ (γ * ⨍⁻ v in B, w v ∂volume) * (γ * ⨍⁻ v in B, (w v)⁻¹ ∂volume) :=
          mul_le_mul' (havg_le w) (havg_le (fun v => (w v)⁻¹))
      _ = γ * γ * ((⨍⁻ v in B, w v ∂volume) * (⨍⁻ v in B, (w v)⁻¹ ∂volume)) := by ring
      _ ≤ γ * γ * muckenhouptConst (volume : Measure V) 2 w := mul_le_mul_right hball_A2 _
  -- Apply the `ι → ℝ` bound to `f' = lpCoord b H f` and pull back to `V`
  set f' := lpCoord b H f
  have hres := hpi w' (γ * γ * muckenhouptConst (volume : Measure V) 2 w)
    hw'_meas hw'_pos hw'_fin hσ'_fin hA2' f'
  have hTf_eq : ∫⁻ v, ‖T f v‖ₑ ^ (2 : ℝ) * w v = ∫⁻ x, ‖T' f' x‖ₑ ^ (2 : ℝ) * w' x := by
    have hTae : (T' f' : (ι → ℝ) → G) =ᵐ[volume] (T f : V → G) ∘ e := by
      dsimp only [T', f']; rw [coordConj_lpCoord]; exact coeFn_lpCoord b (T f)
    rw [← he.lintegral_comp_emb e.measurableEmbedding (fun v => ‖T f v‖ₑ ^ (2 : ℝ) * w v)]
    exact lintegral_congr_ae (hTae.symm.mono fun x hx => by
      dsimp only [w', Function.comp_apply, e] at hx ⊢; rw [hx])
  have hf_eq : ∫⁻ x, ‖f' x‖ₑ ^ (2 : ℝ) * w' x = ∫⁻ v, ‖f v‖ₑ ^ (2 : ℝ) * w v := by
    rw [← he.lintegral_comp_emb e.measurableEmbedding (fun v => ‖f v‖ₑ ^ (2 : ℝ) * w v)]
    exact lintegral_congr_ae ((coeFn_lpCoord b f).mono fun x hx => by
      dsimp only [f', w', Function.comp_apply, e] at hx ⊢; rw [hx])
  rw [hTf_eq, ← hf_eq]
  refine hres.trans_eq ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_toNNReal hγ_fin]
  ring

end CoordinateTransfer

/-- **Hytönen's Sharp $A_2$ Bound from Standard Kernel and Weak-`(1, 1)` Estimates**: proved in Lean
with standard axioms, sharp linear-$[w]_{A_2}$ weighted $L^2$ inequality for any real-linear
operator `T` on `L²(V)` with
standard kernel `K` (size + first-variable Hölder smoothness + off-support representation) and weak
type `(1, 1)` bound. -/
theorem hytonen_sharp_A2_of_standardKernel
    {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} {C₀ C₁ A_T : ℝ≥0} {δ : ℝ}
    (hK_meas : StronglyMeasurable (Function.uncurry K)) (hδ : 0 < δ)
    (hsize : ∀ x y, x ≠ y → ‖K x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ)))
    (hsmooth₁ : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K x y - K x' y‖ ≤
        C₁ * (dist x x' ^ δ * dist x' y ^ (-(Module.finrank ℝ V + δ))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, K x z (f z))
    (hweak : ∀ (f : Lp H 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖T f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ) :
    ∃ C : ℝ≥0, ∀ (w : V → ℝ≥0∞), IsMuckenhouptWeight (volume : Measure V) 2 w →
      ∀ f : Lp H 2 (volume : Measure V),
        (∫⁻ x, ‖T f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) ≤
          (C : ℝ≥0∞) * muckenhouptConst (volume : Measure V) 2 w *
            (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * w x) ^ ((1 : ℝ) / 2) :=
  @hytonen_sharp_A2_of_orthonormalBasis V _ _ _ _ _ _ (Fin (Module.finrank ℝ V)) H G _
    (Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := ℝ) (M := V)))
    (stdOrthonormalBasis ℝ V) _ _ _ _ T K C₀ C₁ A_T δ hK_meas hδ hsize hsmooth₁ hrep hweak

end MeasureTheory
