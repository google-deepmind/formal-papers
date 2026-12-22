module

public import PaperLib.Analysis.OrliczSobolev.BanachSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Orlicz Legendre–Fenchel Duality, Weak-Star Sequential Compactness, and Vallée-Poussin Upgrades

Legendre–Fenchel biconjugation `IsNFunction.nComplement_nComplement`, the Krasnosel'skii–Rutickii /
Rao–Ren Riesz representation `(orliczClosure E (nComplement Φ) μ)* ≅ OrliczSpace E Φ μ`,
unconditional weak-star sequential compactness on norm-bounded sequences in `OrliczSpace E Φ μ`,
Fatou and weak-star lower semicontinuity of Orlicz modulars and norms, and de la Vallée-Poussin
convergence upgrades from convergence in measure or almost-everywhere convergence to Luxemburg norm.

## Main declarations
* `IsNFunction.nComplement_nComplement`, `OrliczSpace.orliczPairing`,
  `OrliczSpace.orliczClosurePairing`, `OrliczSpace.orliczClosurePairing_injective`,
  `OrliczSpace.exists_orliczClosurePairing_eq`.
* `OrliczSpace.exists_subseq_weakStar_tendsto`,
  `OrliczSpace.exists_subseq_weakStar_tendsto_of_delta2`.
* `orliczModular_le_liminf_of_ae_tendsto`, `integral_le_liminf_of_ae_tendsto`,
  `OrliczSpace.orliczModular_le_liminf_of_weakStar`, `OrliczSpace.integral_le_liminf_of_weakStar`,
  `OrliczSpace.enorm_le_liminf_of_weakStar`, `OrliczSpace.norm_le_liminf_of_weakStar`,
  `tendsto_luxemburgNorm_of_tendstoInMeasure_of_valleePoussin`,
  `tendsto_luxemburgNorm_of_ae_tendsto_of_valleePoussin`.

## References

* Lucas da Silva, Marco Souto, *A Generalized Choquard equation with weighted anisotropic
  Stein-Weiss potential on nonreflexive Orlicz-Sobolev Spaces*, arXiv:2301.08899 (2023) (source
  licensed under CC0 1.0).
-/

@[expose] public noncomputable section
open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace MeasureTheory
section Biconjugation

/-- **Legendre–Fenchel biconjugation for real $N$-functions**: `nComplement (nComplement Φ) = Φ`. -/
theorem IsNFunction.nComplement_nComplement {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    MeasureTheory.nComplement (MeasureTheory.nComplement Φ) = Φ := by
  funext t; rw [← hΦ.abs t, ← nComplement_abs (MeasureTheory.nComplement Φ) t]
  set x := |t|; have hx0 : 0 ≤ x := abs_nonneg t
  refine le_antisymm ?_ ?_
  · rw [nComplement_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.nComplement.map_zero]⟩ fun _ ⟨s, hs, h⟩ ↦ ?_
    subst h; have h1 := abs_mul_le_add_nComplement hΦ x s
    rw [abs_mul, abs_of_nonneg hx0, abs_of_nonneg hs, mul_comm] at h1
    rw [abs_of_nonneg hx0]; linarith
  · rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
    · rw [← hx_eq, hΦ.map_zero, hΦ.nComplement.nComplement_zero]
    let S : Set ℝ := {y | ∃ v > x, y = (Φ v - Φ x) / (v - x)}
    have hS_ne : S.Nonempty := ⟨(Φ (x + 1) - Φ x) / (x + 1 - x), x + 1, by linarith, rfl⟩
    have hS_bdd : BddBelow S := ⟨(Φ x - Φ 0) / (x - 0), fun _ ⟨v, hv, h⟩ ↦
      h ▸ hΦ.convexOn.slope_mono_adjacent (mem_univ 0) (mem_univ v) hx_pos hv⟩
    let s : ℝ := sInf S
    have hs_nn : 0 ≤ s := (show 0 ≤ (Φ x - Φ 0) / (x - 0) by
        rw [hΦ.map_zero, sub_zero, sub_zero]; exact div_nonneg (hΦ.nonneg x) hx_pos.le).trans
      (le_csInf hS_ne fun _ ⟨v, hv, h⟩ ↦
        h ▸ hΦ.convexOn.slope_mono_adjacent (mem_univ 0) (mem_univ v) hx_pos hv)
    have hsup : ∀ u : ℝ, Φ x + s * (u - x) ≤ Φ u := fun u ↦ by
      rcases lt_trichotomy u x with hux | rfl | hxu
      · have hle := le_csInf hS_ne fun _ ⟨v, hv, h⟩ ↦
          h ▸ hΦ.convexOn.slope_mono_adjacent (mem_univ u) (mem_univ v) hux hv
        rw [div_le_iff₀ (sub_pos.2 hux)] at hle; linarith
      · simp
      · have hle := csInf_le hS_bdd ⟨u, hxu, rfl⟩
        rw [le_div_iff₀ (sub_pos.2 hxu)] at hle; linarith
    have hcomp : MeasureTheory.nComplement Φ s ≤ x * s - Φ x := by
      rw [nComplement_def]
      refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ fun _ ⟨u, _, h⟩ ↦ ?_
      subst h; rw [abs_of_nonneg hs_nn]; linarith [hsup u]
    have hsub := hΦ.nComplement.sub_le_nComplement hs_nn x
    rw [abs_of_nonneg hx0] at hsub; linarith

end Biconjugation

section DualityAndWeakStarCompactness
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {μ : Measure α}

private lemma measurable_finset_sup' {f : ℕ → α → ℝ} (hf : ∀ j, Measurable (f j))
    (s : Finset ℕ) (hs : s.Nonempty) : Measurable fun x ↦ s.sup' hs (fun j ↦ f j x) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a
    · simp_rw [Finset.sup'_cons ht]; exact (hf a).sup (ih ht)

private def ratNonnegSeq (n : ℕ) : ℝ := ((Nat.unpair n).1 : ℝ) / ((Nat.unpair n).2 + 1 : ℝ)

private lemma ratNonnegSeq_nonneg (n : ℕ) : 0 ≤ ratNonnegSeq n := by
  dsimp [ratNonnegSeq]; positivity

private lemma iSup_ratNonnegSeq_sub_nComplement {y : ℝ} (hy : 0 ≤ y) :
    (⨆ N : ℕ, ENNReal.ofReal ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
      fun j ↦ y * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j))) = ENNReal.ofReal (Φ y) := by
  let M : ℕ → ℝ := fun N ↦ (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    fun j ↦ y * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j)
  have hle : (⨆ N : ℕ, ENNReal.ofReal (M N)) ≤ ENNReal.ofReal (Φ y) := iSup_le fun N ↦
    ENNReal.ofReal_le_ofReal (Finset.sup'_le _ _ fun j _ ↦ by
      have h := abs_mul_le_add_nComplement hΦ.out y (ratNonnegSeq j)
      rw [abs_mul, abs_of_nonneg hy, abs_of_nonneg (ratNonnegSeq_nonneg j)] at h; linarith)
  refine le_antisymm hle ?_
  have hne : (⨆ N : ℕ, ENNReal.ofReal (M N)) ≠ ∞ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  rw [ENNReal.ofReal_le_iff_le_toReal hne, ← hΦ.out.nComplement_nComplement, nComplement_def]
  refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.out.nComplement.map_zero]⟩ fun _ ⟨s, hs, h⟩ ↦ ?_
  subst h; rw [abs_of_nonneg hy]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : Continuous (fun t : ℝ ↦ y * t - nComplement Φ t) :=
    (continuous_const.mul continuous_id).sub hΦ.out.nComplement.continuous
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := s)) ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < s + δ by linarith)
  have hq_nn : 0 ≤ q := Rat.cast_nonneg.1 (hs.trans hq1.le)
  let j : ℕ := Nat.pair q.num.toNat (q.den - 1)
  have hqj : ratNonnegSeq j = (q : ℝ) := by
    dsimp [ratNonnegSeq, j]; rw [Nat.unpair_pair, Rat.cast_def]
    rw [show (q.num.toNat : ℝ) = (q.num : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq_nn),
      show ((q.den - 1 : ℕ) : ℝ) + 1 = (q.den : ℝ) by exact_mod_cast Nat.sub_add_cancel q.pos]
  have hdist : dist (ratNonnegSeq j) s < δ := by
    rw [hqj, Real.dist_eq, abs_of_pos (sub_pos.2 hq1)]; linarith
  have hval := hδ_ball hdist; rw [Real.dist_eq, abs_lt] at hval
  have hMj : y * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j) ≤ M j :=
    Finset.le_sup' (fun k ↦ y * ratNonnegSeq k - nComplement Φ (ratNonnegSeq k))
      (Finset.mem_range.2 (Nat.lt_succ_self j))
  have hM_le : M j ≤ (⨆ N : ℕ, ENNReal.ofReal (M N)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne).1 (le_iSup (fun N ↦ ENNReal.ofReal (M N)) j)
  linarith

private def dualTestFun (Φ : ℝ → ℝ) (u : α → E) (R : ℝ) : ℕ → α → E
  | 0, _ => 0
  | N + 1, x =>
    let Mprev := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
      fun j ↦ (‖u x‖ / R) * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j)
    let cur := (‖u x‖ / R) * ratNonnegSeq (N + 1) - nComplement Φ (ratNonnegSeq (N + 1))
    if Mprev < cur then (ratNonnegSeq (N + 1) / ‖u x‖) • u x else dualTestFun Φ u R N x

omit hΦ in
private lemma stronglyMeasurable_dualTestFun {u : α → E} (hu : StronglyMeasurable u) (R : ℝ)
    (N : ℕ) : StronglyMeasurable (dualTestFun Φ u R N) := by
  induction N with
  | zero => exact stronglyMeasurable_const
  | succ N ih =>
    have hm_j : ∀ j, Measurable fun x ↦
        (‖u x‖ / R) * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j) := fun j ↦
      ((hu.norm.measurable.div_const R).mul_const _).sub measurable_const
    exact StronglyMeasurable.ite
      (measurableSet_lt (measurable_finset_sup' hm_j _ _) (hm_j (N + 1)))
      (((measurable_const.div hu.norm.measurable).stronglyMeasurable).smul hu) ih

omit [MeasurableSpace α] hΦ in
private lemma norm_dualTestFun_le (u : α → E) (R : ℝ) (N : ℕ) (x : α) :
    ‖dualTestFun Φ u R N x‖ ≤ ∑ j ∈ Finset.range (N + 1), ratNonnegSeq j := by
  induction N with
  | zero => simp [dualTestFun, ratNonnegSeq]
  | succ N ih =>
    simp only [dualTestFun]; split_ifs with hlt
    · have hle : ‖(ratNonnegSeq (N + 1) / ‖u x‖) • u x‖ ≤ ratNonnegSeq (N + 1) := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ratNonnegSeq_nonneg _) (norm_nonneg _))]
        rcases eq_or_ne ‖u x‖ 0 with h0 | h0
        · simp [h0, ratNonnegSeq_nonneg]
        · rw [div_mul_cancel₀ _ h0]
      exact hle.trans (Finset.single_le_sum (fun j _ ↦ ratNonnegSeq_nonneg j)
        (Finset.mem_range.2 (Nat.lt_succ_self _)))
    · exact ih.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
        fun j _ _ ↦ ratNonnegSeq_nonneg j)

omit [MeasurableSpace α] in
private lemma inner_sub_nComplement_dualTestFun {u : α → E} {R : ℝ} (hR : 0 < R) (N : ℕ) (x : α) :
    ⟪R⁻¹ • u x, dualTestFun Φ u R N x⟫ - nComplement Φ ‖dualTestFun Φ u R N x‖ =
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
        fun j ↦ (‖u x‖ / R) * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j) := by
  induction N with
  | zero => simp [dualTestFun, ratNonnegSeq, hΦ.out.nComplement.map_zero]
  | succ N ih =>
    let f : ℕ → ℝ := fun j ↦ (‖u x‖ / R) * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j)
    have hsup_eq : (Finset.range (N + 2)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ f =
        max ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ f)
          (f (N + 1)) := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) (max_le
        (Finset.sup'_mono _ (Finset.range_mono (Nat.le_succ _)) _)
        (Finset.le_sup' f (Finset.mem_range.2 (Nat.lt_succ_self _))))
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hj) with hlt | rfl
      · exact (Finset.le_sup' f (Finset.mem_range.2 hlt)).trans (le_max_left _ _)
      · exact le_max_right _ _
    change ⟪R⁻¹ • u x, dualTestFun Φ u R (N + 1) x⟫ -
        nComplement Φ ‖dualTestFun Φ u R (N + 1) x‖ =
      (Finset.range (N + 2)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ f
    rw [hsup_eq]; simp only [dualTestFun]; split_ifs with hlt
    · have hu0 : ‖u x‖ ≠ 0 := fun h0 ↦ by
        have hge0 : (0 : ℝ) ≤
            (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ f := by
          simpa [f, ratNonnegSeq, hΦ.out.nComplement.map_zero] using
            Finset.le_sup' f (Finset.mem_range.2 (Nat.succ_pos N))
        have hcur : f (N + 1) ≤ 0 := by
          dsimp [f]; rw [h0, zero_div, zero_mul, zero_sub]
          linarith [hΦ.out.nComplement.nonneg (ratNonnegSeq (N + 1))]
        exact (not_lt_of_ge (hcur.trans hge0)) hlt
      rw [show ‖(ratNonnegSeq (N + 1) / ‖u x‖) • u x‖ = ratNonnegSeq (N + 1) by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ratNonnegSeq_nonneg _) (norm_nonneg _)),
            div_mul_cancel₀ _ hu0],
        show ⟪R⁻¹ • u x, (ratNonnegSeq (N + 1) / ‖u x‖) • u x⟫ =
            (‖u x‖ / R) * ratNonnegSeq (N + 1) by
          rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
          simp only [RCLike.conj_to_real]; field_simp [hu0, hR.ne'],
        max_eq_right hlt.le]
    · rw [ih, max_eq_left (not_lt.1 hlt)]

/-- Pointwise inner products of elements in dual Orlicz spaces are Bochner integrable. -/
theorem OrliczSpace.integrable_inner (u : OrliczSpace E Φ μ)
    (v : OrliczSpace E (nComplement Φ) μ) : Integrable (fun x ↦ ⟪u x, v x⟫) μ := by
  refine ⟨(OrliczSpace.aestronglyMeasurable u).inner (OrliczSpace.aestronglyMeasurable v), ?_⟩
  have hle := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ.out.isYoungFunction
    (OrliczSpace.aestronglyMeasurable u) (OrliczSpace.aestronglyMeasurable v)
  rw [← toYoungFunction_nComplement hΦ.out] at hle
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (hle.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (OrliczSpace.eLuxemburgNorm_lt_top u)) (OrliczSpace.eLuxemburgNorm_lt_top v)))
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm (u x) (v x))

/-- Hölder bound `|∫ ⟪u, v⟫| ≤ 2 ‖u‖ ‖v‖` on `OrliczSpace`. -/
theorem OrliczSpace.abs_integral_inner_le (u : OrliczSpace E Φ μ)
    (v : OrliczSpace E (nComplement Φ) μ) : |∫ x, ⟪u x, v x⟫ ∂μ| ≤ 2 * ‖u‖ * ‖v‖ := by
  have hprod : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ := by
    refine ⟨(OrliczSpace.aestronglyMeasurable u).norm.mul
      (OrliczSpace.aestronglyMeasurable v).norm, ?_⟩
    have hle := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ.out.isYoungFunction
      (OrliczSpace.aestronglyMeasurable u) (OrliczSpace.aestronglyMeasurable v)
    rw [← toYoungFunction_nComplement hΦ.out] at hle
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm])
      (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
        (OrliczSpace.eLuxemburgNorm_lt_top u)) (OrliczSpace.eLuxemburgNorm_lt_top v)))
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono (OrliczSpace.integrable_inner u v).norm hprod
      fun x ↦ abs_real_inner_le_norm (u x) (v x)).trans
      (integral_norm_mul_le_two_mul_luxemburgNorm hΦ.out
        (OrliczSpace.memOrlicz u) (OrliczSpace.memOrlicz v))

/-- The continuous bilinear **Orlicz duality pairing** `orliczPairing u v = ∫ x, ⟪u x, v x⟫ ∂μ`. -/
def OrliczSpace.orliczPairing :
    OrliczSpace E Φ μ →L[ℝ] OrliczSpace E (nComplement Φ) μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ x, ⟪u x, v x⟫ ∂μ
          map_add' := fun v₁ v₂ ↦ (integral_congr_ae <| (OrliczSpace.coeFn_add v₁ v₂).mono
            fun x hx ↦ by
              change ⟪u x, (v₁ + v₂) x⟫ = _; rw [hx, Pi.add_apply, inner_add_right]).trans
            (integral_add (OrliczSpace.integrable_inner u v₁) (OrliczSpace.integrable_inner u v₂))
          map_smul' := fun c v ↦ by
            simpa using (integral_congr_ae <| (OrliczSpace.coeFn_smul c v).mono fun x hx ↦ by
              change ⟪u x, (c • v) x⟫ = _; rw [hx, Pi.smul_apply, real_inner_smul_right]).trans
              (integral_const_mul c _) }
      map_add' := fun u₁ u₂ ↦ by
        ext v; exact (integral_congr_ae <| (OrliczSpace.coeFn_add u₁ u₂).mono fun x hx ↦ by
          change ⟪(u₁ + u₂) x, v x⟫ = _; rw [hx, Pi.add_apply, inner_add_left]).trans
          (integral_add (OrliczSpace.integrable_inner u₁ v) (OrliczSpace.integrable_inner u₂ v))
      map_smul' := fun c u ↦ by
        ext v; exact (integral_congr_ae <| (OrliczSpace.coeFn_smul c u).mono fun x hx ↦ by
          change ⟪(c • u) x, v x⟫ = _; rw [hx, Pi.smul_apply, real_inner_smul_left]).trans
          (integral_const_mul c _) }
    2 fun u v ↦ OrliczSpace.abs_integral_inner_le u v

@[simp, grind =] theorem OrliczSpace.orliczPairing_apply (u : OrliczSpace E Φ μ)
    (v : OrliczSpace E (nComplement Φ) μ) :
    OrliczSpace.orliczPairing u v = ∫ x, ⟪u x, v x⟫ ∂μ := rfl

/-- Operator norm bound for `orliczPairing`. -/
theorem OrliczSpace.norm_orliczPairing_le (u : OrliczSpace E Φ μ)
    (v : OrliczSpace E (nComplement Φ) μ) :
    |OrliczSpace.orliczPairing u v| ≤ 2 * ‖u‖ * ‖v‖ := OrliczSpace.abs_integral_inner_le u v

/-- Restriction of the Orlicz duality pairing to `orliczClosure E (nComplement Φ) μ`. -/
def OrliczSpace.orliczClosurePairing :
    OrliczSpace E Φ μ →L[ℝ] StrongDual ℝ (orliczClosure E (nComplement Φ) μ) :=
  (ContinuousLinearMap.compL ℝ (orliczClosure E (nComplement Φ) μ)
    (OrliczSpace E (nComplement Φ) μ) ℝ).flip (orliczClosure E (nComplement Φ) μ).subtypeL
    |>.comp OrliczSpace.orliczPairing

@[simp, grind =] theorem OrliczSpace.orliczClosurePairing_apply (u : OrliczSpace E Φ μ)
    (v : orliczClosure E (nComplement Φ) μ) :
    OrliczSpace.orliczClosurePairing u v = ∫ x, ⟪u x, v.val x⟫ ∂μ := rfl

/-- Operator norm bound `‖orliczClosurePairing u‖ ≤ 2 ‖u‖`. -/
theorem OrliczSpace.norm_orliczClosurePairing_le (u : OrliczSpace E Φ μ) :
    ‖OrliczSpace.orliczClosurePairing u‖ ≤ 2 * ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    OrliczSpace.norm_orliczPairing_le u v.val

private lemma dualTestFun_spec {u : α → E} (hu : StronglyMeasurable u)
    {R : ℝ} {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (N : ℕ) :
    let v : α → E := A.indicator (dualTestFun Φ u R N)
    let B : ℝ := ∑ j ∈ Finset.range (N + 1), ratNonnegSeq j
    (0 ≤ B) ∧ (∀ x, ‖v x‖ ≤ B) ∧ IntegrableOn (fun x ↦ nComplement Φ ‖v x‖) A μ ∧
      ∃ hv : MemOrlicz (toYoungFunction (nComplement Φ)) v μ,
        hv.toOrliczSpace v ∈ orliczClosure E (nComplement Φ) μ := by
  intro v B
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ ratNonnegSeq_nonneg j
  have hv_sm : StronglyMeasurable v :=
    (stronglyMeasurable_dualTestFun (Φ := Φ) hu R N).indicator hA
  have hv_bd : ∀ x, ‖v x‖ ≤ B := fun x ↦ by
    by_cases hx : x ∈ A
    · simpa only [v, indicator_of_mem hx] using norm_dualTestFun_le u R N x
    · simpa only [v, indicator_of_notMem hx, norm_zero] using hB
  have hcomp_on : IntegrableOn (fun x ↦ nComplement Φ ‖v x‖) A μ :=
    IntegrableOn.of_bound hμA.lt_top
      (hΦ.out.nComplement.continuous.comp_aestronglyMeasurable hv_sm.aestronglyMeasurable.norm)
      (nComplement Φ B) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hΦ.out.nComplement.nonneg _)]
        exact hΦ.out.nComplement.strictMonoOn_Ici.monotoneOn (norm_nonneg _) hB (hv_bd x))
  have hv_mem : MemOrlicz (toYoungFunction (nComplement Φ)) v μ :=
    memOrlicz_of_bdd_support hv_sm.aestronglyMeasurable hA hμA hB hv_bd
      (fun x hx ↦ indicator_of_notMem hx _)
  refine ⟨hB, hv_bd, hcomp_on, hv_mem,
    mem_orliczClosure_of_ae_bound_of_support hA hμA hB ?_ ?_⟩
  · filter_upwards [OrliczSpace.coeFn_toOrliczSpace hv_mem] with x hx; rw [hx]; exact hv_bd x
  · filter_upwards [OrliczSpace.coeFn_toOrliczSpace hv_mem] with x hx hna
    rw [hx]; exact indicator_of_notMem hna _

private lemma dual_lintegral_bound_of_pairing {u : α → E} (hu : StronglyMeasurable u)
    {R : ℝ≥0} (hR : 0 < R) [SigmaFinite μ] {C : ℝ≥0∞}
    (hint : ∀ k N, Integrable (fun x ↦
      ⟪u x, (spanningSets μ k).indicator (dualTestFun Φ u (R : ℝ) N) x⟫) μ)
    (hbound : ∀ k N,
      ENNReal.ofReal
        ((∫ x, ⟪u x, (spanningSets μ k).indicator (dualTestFun Φ u (R : ℝ) N) x⟫ ∂μ) / (R : ℝ) -
          ∫ x in spanningSets μ k,
            nComplement Φ ‖(spanningSets μ k).indicator (dualTestFun Φ u (R : ℝ) N) x‖ ∂μ) ≤ C) :
    ∫⁻ x, toYoungFunction Φ (‖u x‖₊ / R) ∂μ ≤ C := by
  have hR_pos : 0 < (R : ℝ) := NNReal.coe_pos.2 hR
  let M : ℕ → α → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
      fun j ↦ (‖u x‖ / (R : ℝ)) * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j)
  have hM_nn : ∀ N x, 0 ≤ M N x := fun N x ↦ by
    simpa [M, ratNonnegSeq, hΦ.out.nComplement.map_zero] using Finset.le_sup'
      (fun j ↦ (‖u x‖ / (R : ℝ)) * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j))
      (Finset.mem_range.2 (Nat.succ_pos N))
  have hM_meas : ∀ N, Measurable (M N) := fun N ↦
    measurable_finset_sup' (fun j ↦ ((hu.norm.measurable.div_const (R : ℝ)).mul_const _).sub
      measurable_const) _ _
  have hk_le : ∀ k N, ∫⁻ x in spanningSets μ k, ENNReal.ofReal (M N x) ∂μ ≤ C := by
    intro k N; set A := spanningSets μ k
    let v : α → E := A.indicator (dualTestFun Φ u (R : ℝ) N)
    obtain ⟨_, _, hcomp_int, _⟩ := dualTestFun_spec (Φ := Φ) hu (R := (R : ℝ))
      (measurableSet_spanningSets μ k) (measure_spanningSets_lt_top μ k).ne N
    have hM_eq : ∀ x ∈ A, M N x = ⟪u x, v x⟫ / (R : ℝ) - nComplement Φ ‖v x‖ := fun x hx ↦ by
      have hvx : v x = dualTestFun Φ u (R : ℝ) N x := indicator_of_mem hx _
      change (Finset.range (N + 1)).sup' _ _ = _
      rw [← inner_sub_nComplement_dualTestFun (Φ := Φ) hR_pos N x, hvx, real_inner_smul_left]
      ring
    have hinner_supp : ∫ x, ⟪u x, v x⟫ ∂μ = ∫ x in A, ⟪u x, v x⟫ ∂μ := by
      rw [← integral_indicator (measurableSet_spanningSets μ k)]
      congr 1; ext x; by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        change ⟪u x, A.indicator _ x⟫ = 0; rw [indicator_of_notMem hx, inner_zero_right]
    have hdiff_int : IntegrableOn (M N) A μ :=
      (((hint k N).div_const (R : ℝ)).integrableOn.sub hcomp_int).congr_fun
        (fun x hx ↦ (hM_eq x hx).symm) (measurableSet_spanningSets μ k)
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall fun x ↦ hM_nn N x),
      setIntegral_congr_fun (measurableSet_spanningSets μ k) hM_eq,
      integral_sub ((hint k N).div_const (R : ℝ)).integrableOn hcomp_int, integral_div,
      ← hinner_supp]
    exact hbound k N
  have hk_sup : ∀ k, ∫⁻ x in spanningSets μ k, toYoungFunction Φ (‖u x‖₊ / R) ∂μ ≤ C := fun k ↦ by
    have hcongr : ∫⁻ x in spanningSets μ k, toYoungFunction Φ (‖u x‖₊ / R) ∂μ =
        ∫⁻ x in spanningSets μ k, ⨆ N, ENNReal.ofReal (M N x) ∂μ := lintegral_congr fun x ↦ by
      rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]
      exact (iSup_ratNonnegSeq_sub_nComplement (Φ := Φ)
        (div_nonneg (norm_nonneg _) hR_pos.le)).symm
    rw [hcongr, lintegral_iSup (fun N ↦ (hM_meas N).ennreal_ofReal)
        (fun N₁ N₂ hN x ↦ ENNReal.ofReal_le_ofReal
          (Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hN 1)) _))]
    exact iSup_le (hk_le k)
  let fn : ℕ → α → ℝ≥0∞ := fun k ↦
    (spanningSets μ k).indicator (fun y ↦ toYoungFunction Φ (‖u y‖₊ / R))
  have hunion : ∫⁻ x, toYoungFunction Φ (‖u x‖₊ / R) ∂μ = ∫⁻ x, ⨆ k, fn k x ∂μ :=
    lintegral_congr fun x ↦ by
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
      exact le_antisymm ((indicator_of_mem hk₀ _).symm.trans_le (le_iSup (fun k ↦ fn k x) k₀))
        (iSup_le fun _ ↦ indicator_le_self _ _ x)
  rw [hunion, lintegral_iSup (f := fn)
    (fun k ↦ (hΦ.out.isYoungFunction.measurable.comp
      (hu.nnNorm.measurable.div_const _)).indicator (measurableSet_spanningSets μ k))
    (fun k₁ k₂ hk x ↦ indicator_le_indicator_of_subset (monotone_spanningSets μ hk)
      (fun _ ↦ zero_le) x)]
  exact iSup_le fun k ↦ (lintegral_indicator (measurableSet_spanningSets μ k) _).symm ▸ hk_sup k

/-- **Injectivity of `orliczClosurePairing`** on any `σ`-finite measure space. -/
theorem OrliczSpace.orliczClosurePairing_injective [SigmaFinite μ] :
    Function.Injective (OrliczSpace.orliczClosurePairing (α := α) (E := E) (Φ := Φ) (μ := μ)) := by
  intro u₁ u₂ h; suffices h0 : u₁ - u₂ = 0 from sub_eq_zero.1 h0
  set u := u₁ - u₂
  have hpair0 : ∀ v : orliczClosure E (nComplement Φ) μ, ∫ x, ⟪u x, v.val x⟫ ∂μ = 0 := fun v ↦ by
    have hv := DFunLike.congr_fun h v; simp only [OrliczSpace.orliczClosurePairing_apply] at hv
    rw [integral_congr_ae ((OrliczSpace.coeFn_sub u₁ u₂).mono fun x hx ↦ by
        change ⟪(u₁ - u₂) x, v.val x⟫ = _; rw [hx, Pi.sub_apply, inner_sub_left]),
      integral_sub (OrliczSpace.integrable_inner u₁ v.val) (OrliczSpace.integrable_inner u₂ v.val),
      hv, sub_self]
  have hle : ∀ ε : ℝ≥0, 0 < ε → eLuxemburgNorm (toYoungFunction Φ) u μ ≤ (ε : ℝ≥0∞) := by
    intro ε hε
    rw [eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction (OrliczSpace.aestronglyMeasurable u) hε]
    refine dual_lintegral_bound_of_pairing (Φ := Φ) (μ := μ) (OrliczSpace.stronglyMeasurable u) hε
      (fun k N ↦ ?_) (fun k N ↦ ?_)
    · obtain ⟨_, _, _, hv, _⟩ := dualTestFun_spec (Φ := Φ) (OrliczSpace.stronglyMeasurable u)
        (R := (ε : ℝ)) (measurableSet_spanningSets μ k) (measure_spanningSets_lt_top μ k).ne N
      exact (OrliczSpace.integrable_inner u (hv.toOrliczSpace _)).congr
        ((OrliczSpace.coeFn_toOrliczSpace hv).mono fun x hx ↦ congrArg (⟪u x, ·⟫) hx)
    · obtain ⟨_, _, _, hv, hv_cl⟩ := dualTestFun_spec (Φ := Φ)
        (OrliczSpace.stronglyMeasurable u) (R := (ε : ℝ)) (measurableSet_spanningSets μ k)
        (measure_spanningSets_lt_top μ k).ne N
      have hi0 : ∫ x, ⟪u x, (spanningSets μ k).indicator (dualTestFun Φ u (ε : ℝ) N) x⟫ ∂μ = 0 := by
        rw [← hpair0 ⟨hv.toOrliczSpace _, hv_cl⟩]
        exact integral_congr_ae ((OrliczSpace.coeFn_toOrliczSpace hv).symm.mono fun x hx ↦
          congrArg (⟪u x, ·⟫) hx)
      rw [hi0, zero_div, zero_sub, ENNReal.ofReal_of_nonpos
        (neg_nonpos.2 (integral_nonneg fun _ ↦ hΦ.out.nComplement.nonneg _))]
      exact zero_le_one
  have he0 : eLuxemburgNorm (toYoungFunction Φ) u μ = 0 :=
    nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      rw [zero_add]; exact hle ε hε
  exact OrliczSpace.eq_zero_iff_ae_eq_zero.2
    ((eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.out.isYoungFunction
      (OrliczSpace.aestronglyMeasurable u)).1 he0)

private def dualSignedMeasure (Λ : StrongDual ℝ (orliczClosure E (nComplement Φ) μ))
    {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (e : E) : SignedMeasure α := by
  classical
  let indCl (B : Set α) (hB : MeasurableSet B) (hμB : μ B ≠ ∞) :
      orliczClosure E (nComplement Φ) μ :=
    ⟨OrliczSpace.indicatorConst hB hμB e, indicatorConst_mem_orliczClosure hB hμB e⟩
  refine
    { measureOf' := fun B ↦ if hB : MeasurableSet B then
        Λ (indCl (B ∩ A) (hB.inter hA)
          (ne_top_of_le_ne_top hμA (measure_mono inter_subset_right))) else 0
      empty' := by
        simp only [MeasurableSet.empty, ↓reduceDIte, empty_inter]
        have hz : indCl ∅ MeasurableSet.empty (by simp) = 0 := Subtype.ext <|
          OrliczSpace.eq_zero_iff_ae_eq_zero.2 <|
            (OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φ)
              MeasurableSet.empty (by simp) e).mono fun x hx ↦ by
              rw [hx, indicator_empty]; rfl
        rw [hz, map_zero]
      not_measurable' := fun _ hB ↦ dite_eq_right hB
      m_iUnion' := fun f hf hdisj ↦ ?_ }
  simp only [MeasurableSet.iUnion hf, ↓reduceDIte, hf, HasSum]
  let S : Set α := (⋃ j, f j) ∩ A
  have hS_meas : MeasurableSet S := (MeasurableSet.iUnion hf).inter hA
  have hS_fin : μ S ≠ ∞ := ne_top_of_le_ne_top hμA (measure_mono inter_subset_right)
  let rem (s : Finset ℕ) : Set α := S \ (⋃ j ∈ s, f j ∩ A)
  have hrem_meas : ∀ s : Finset ℕ, MeasurableSet (rem s) := fun s ↦
    hS_meas.diff (Finset.measurableSet_biUnion s fun j _ ↦ (hf j).inter hA)
  have hrem_fin : ∀ s : Finset ℕ, μ (rem s) ≠ ∞ := fun s ↦
    ne_top_of_le_ne_top hS_fin (measure_mono sdiff_subset)
  have hsub : ∀ s : Finset ℕ, (⋃ j ∈ s, f j ∩ A) ⊆ S := fun s x hx ↦ by
    rcases mem_iUnion₂.1 hx with ⟨j, _, hxj, hxA⟩; exact ⟨mem_iUnion.2 ⟨j, hxj⟩, hxA⟩
  have hdisj_k : Pairwise fun j₁ j₂ ↦ Disjoint (f j₁ ∩ A) (f j₂ ∩ A) :=
    fun _ _ hne ↦ (hdisj hne).mono inter_subset_left inter_subset_left
  have hsum_eq : ∀ s : Finset ℕ,
      ∑ j ∈ s, indCl (f j ∩ A) ((hf j).inter hA)
        (ne_top_of_le_ne_top hμA (measure_mono inter_subset_right)) =
      indCl S hS_meas hS_fin - indCl (rem s) (hrem_meas s) (hrem_fin s) := by
    intro s; refine Subtype.ext ?_
    rw [AddSubgroupClass.coe_sub, Submodule.coe_sum]; apply OrliczSpace.ext
    filter_upwards [OrliczSpace.coeFn_finsetSum s (fun j ↦ OrliczSpace.indicatorConst
        (Φ := nComplement Φ) ((hf j).inter hA)
        (ne_top_of_le_ne_top hμA (measure_mono inter_subset_right)) e),
      ae_all_iff.2 fun j : s ↦ OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φ)
        ((hf j.val).inter hA) (ne_top_of_le_ne_top hμA (measure_mono inter_subset_right)) e,
      OrliczSpace.coeFn_sub (OrliczSpace.indicatorConst (Φ := nComplement Φ) hS_meas hS_fin e)
        (OrliczSpace.indicatorConst (Φ := nComplement Φ) (hrem_meas s) (hrem_fin s) e),
      OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φ) hS_meas hS_fin e,
      OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φ) (hrem_meas s) (hrem_fin s) e]
      with x hfin hind hsub_ae hS_ae hrem_ae
    have hind' : ∀ j ∈ s, (OrliczSpace.indicatorConst (Φ := nComplement Φ) ((hf j).inter hA)
        (ne_top_of_le_ne_top hμA (measure_mono inter_subset_right)) e) x =
        (f j ∩ A).indicator (fun _ ↦ e) x := fun j hj ↦ hind ⟨j, hj⟩
    rw [hfin, Finset.sum_apply, Finset.sum_congr rfl hind', hsub_ae, Pi.sub_apply, hS_ae, hrem_ae]
    by_cases hxU : x ∈ ⋃ j ∈ s, f j ∩ A
    · rcases mem_iUnion₂.1 hxU with ⟨j₀, hj₀, hxj₀⟩
      rw [Finset.sum_eq_single j₀
        (fun j _ hne ↦ indicator_of_notMem (fun hxj ↦ Set.disjoint_left.1 (hdisj_k hne) hxj hxj₀) _)
        (fun hnot ↦ (hnot hj₀).elim), indicator_of_mem hxj₀, indicator_of_mem (hsub s hxU),
        indicator_of_notMem (fun h ↦ ((Set.mem_sdiff (x := x)).1 h).2 hxU), sub_zero]
    · rw [Finset.sum_eq_zero fun j hj ↦
        indicator_of_notMem (fun hxj ↦ hxU (mem_iUnion₂.2 ⟨j, hj, hxj⟩)) _]
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS, indicator_of_mem (show x ∈ rem s from ⟨hxS, hxU⟩), sub_self]
      · rw [indicator_of_notMem hxS,
          indicator_of_notMem (fun h ↦ hxS ((Set.mem_sdiff (x := x)).1 h).1), sub_self]
  have hrem_tend : Tendsto (fun s : Finset ℕ ↦ μ (rem s)) atTop (𝓝 0) := by
    have hhas : Tendsto (fun s : Finset ℕ ↦ ∑ j ∈ s, μ (f j ∩ A)) atTop (𝓝 (μ S)) := by
      rw [show S = ⋃ j, f j ∩ A from iUnion_inter _ _,
        measure_iUnion hdisj_k fun j ↦ (hf j).inter hA]
      exact CompleteLattice.summable.hasSum
    have hdiff : ∀ s : Finset ℕ, μ (rem s) = μ S - ∑ j ∈ s, μ (f j ∩ A) := fun s ↦ by
      rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj_k hne) fun j _ ↦ (hf j).inter hA]
      exact measure_sdiff (hsub s)
        (Finset.measurableSet_biUnion s fun j _ ↦ (hf j).inter hA).nullMeasurableSet
        (ne_top_of_le_ne_top hS_fin (measure_mono (hsub s)))
    simp_rw [hdiff]
    simpa only [Function.comp_def, tsub_self] using
      ((ENNReal.continuous_sub_left hS_fin).continuousAt (x := μ S)).tendsto.comp hhas
  have hvec_tend : Tendsto (fun s : Finset ℕ ↦ indCl (rem s) (hrem_meas s) (hrem_fin s)) atTop
      (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (OrliczSpace.tendsto_norm_indicatorConst_of_tendsto_measure
      (Φ := nComplement Φ) hrem_meas hrem_fin hrem_tend e)
  refine (show Tendsto (fun s : Finset ℕ ↦
      Λ (indCl S hS_meas hS_fin) - Λ (indCl (rem s) (hrem_meas s) (hrem_fin s))) atTop
      (𝓝 (Λ (indCl S hS_meas hS_fin))) by
    simpa [map_zero, sub_zero] using tendsto_const_nhds.sub
      ((Λ.continuous.tendsto 0).comp hvec_tend)).congr fun s ↦ ?_
  rw [← map_sub, ← hsum_eq s, map_sum]

private lemma dualSignedMeasure_apply (Λ : StrongDual ℝ (orliczClosure E (nComplement Φ) μ))
    {A B : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (e : E) (hB : MeasurableSet B) :
    dualSignedMeasure Λ hA hμA e B =
      Λ ⟨OrliczSpace.indicatorConst (hB.inter hA)
        (ne_top_of_le_ne_top hμA (measure_mono inter_subset_right)) e,
        indicatorConst_mem_orliczClosure _ _ _⟩ := by
  classical exact dite_eq_left hB

private lemma dualSignedMeasure_ac (Λ : StrongDual ℝ (orliczClosure E (nComplement Φ) μ))
    {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (e : E) :
    dualSignedMeasure Λ hA hμA e ≪ᵥ (μ.restrict A).toENNRealVectorMeasure := by
  intro B hB0
  by_cases hB : MeasurableSet B
  · rw [dualSignedMeasure_apply Λ hA hμA e hB]
    have hμ0 : μ (B ∩ A) = 0 := by
      simpa [Measure.toENNRealVectorMeasure, hB, Measure.restrict_apply hB] using hB0
    have hz : (⟨OrliczSpace.indicatorConst (Φ := nComplement Φ) (hB.inter hA)
        (ne_top_of_le_ne_top hμA (measure_mono inter_subset_right)) e,
        indicatorConst_mem_orliczClosure _ _ _⟩ : orliczClosure E (nComplement Φ) μ) = 0 :=
      Subtype.ext <| OrliczSpace.eq_zero_iff_ae_eq_zero.2 <| by
        filter_upwards [OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φ) (hB.inter hA) _ e,
          measure_eq_zero_iff_ae_notMem.1 hμ0] with x hx hnx
        rw [hx, indicator_of_notMem hnx]; rfl
    rw [hz, map_zero]
  · exact (dualSignedMeasure Λ hA hμA e).not_measurable hB

/-- **Krasnosel'skii–Rutickii / Rao–Ren Orlicz Riesz Representation Theorem** (no `Δ₂`). -/
theorem OrliczSpace.exists_orliczClosurePairing_eq [FiniteDimensional ℝ E] [SigmaFinite μ]
    (Λ : StrongDual ℝ (orliczClosure E (nComplement Φ) μ)) :
    ∃ u : OrliczSpace E Φ μ, OrliczSpace.orliczClosurePairing u = Λ ∧ ‖u‖ ≤ ‖Λ‖ := by
  rcases eq_or_lt_of_le (norm_nonneg Λ) with hΛ0 | hΛ_pos
  · refine ⟨0, ?_, by simp⟩
    have h0 : Λ = 0 := norm_eq_zero.1 hΛ0.symm; subst h0
    ext v; simp only [OrliczSpace.orliczClosurePairing_apply, zero_apply]
    exact integral_eq_zero_of_ae (OrliczSpace.coeFn_zero.mono fun x hx ↦ by
      change ⟪(0 : OrliczSpace E Φ μ) x, v.val x⟫ = 0; rw [hx, Pi.zero_apply, inner_zero_left])
  let b := stdOrthonormalBasis ℝ E
  let A : ℕ → Set α := spanningSets μ
  have hA_meas : ∀ k, MeasurableSet (A k) := measurableSet_spanningSets μ
  have hA_fin : ∀ k, μ (A k) ≠ ∞ := fun k ↦ (measure_spanningSets_lt_top μ k).ne
  let indCl (B : Set α) (hB : MeasurableSet B) (hμB : μ B ≠ ∞) (c : E) :
      orliczClosure E (nComplement Φ) μ :=
    ⟨OrliczSpace.indicatorConst hB hμB c, indicatorConst_mem_orliczClosure hB hμB c⟩
  let σ (k : ℕ) (i : Fin (Module.finrank ℝ E)) : SignedMeasure α :=
    dualSignedMeasure Λ (hA_meas k) (hA_fin k) (b i)
  let g (k : ℕ) (i : Fin (Module.finrank ℝ E)) : α → ℝ := (σ k i).rnDeriv (μ.restrict (A k))
  have hg_int : ∀ k i, Integrable (g k i) (μ.restrict (A k)) := fun _ _ ↦
    SignedMeasure.integrable_rnDeriv _ _
  have hg_eq : ∀ k i {B : Set α} (hB : MeasurableSet B),
      ∫ x in B ∩ A k, g k i x ∂μ =
        Λ (indCl (B ∩ A k) (hB.inter (hA_meas k))
          (ne_top_of_le_ne_top (hA_fin k) (measure_mono inter_subset_right)) (b i)) :=
    fun k i B hB ↦ by
      have hval := congrArg (fun ν : SignedMeasure α ↦ ν B)
        (SignedMeasure.withDensityᵥ_rnDeriv_eq (σ k i) (μ.restrict (A k))
          (dualSignedMeasure_ac Λ (hA_meas k) (hA_fin k) (b i)))
      rwa [withDensityᵥ_apply (hg_int k i) hB, Measure.restrict_restrict hB,
        dualSignedMeasure_apply Λ (hA_meas k) (hA_fin k) (b i) hB] at hval
  have hg_compat : ∀ {j k : ℕ}, j ≤ k → ∀ i, g j i =ᵐ[μ.restrict (A j)] g k i := by
    intro j k hjk i
    have hsub : A j ⊆ A k := monotone_spanningSets μ hjk
    have : IsFiniteMeasure (μ.restrict (A j)) := ⟨by simp [(hA_fin j).lt_top]⟩
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μ.restrict (A j))
      (fun _ _ _ ↦ (hg_int j i).integrableOn)
      (fun _ _ _ ↦ ((hg_int k i).mono_measure (Measure.restrict_mono hsub le_rfl)).integrableOn)
      fun B hB _ ↦ ?_
    rw [Measure.restrict_restrict hB, hg_eq j i hB]
    simpa [inter_eq_left.2 (inter_subset_right.trans hsub)] using
      (hg_eq k i (hB.inter (hA_meas j))).symm
  let D : ℕ → Set α := disjointed A
  have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hA_meas
  have hD_disj : Pairwise fun j₁ j₂ ↦ Disjoint (D j₁) (D j₂) := disjoint_disjointed A
  let uk (k : ℕ) (x : α) : E := ∑ i, g k i x • b i
  let u : α → E := fun x ↦ ∑' k, (D k).indicator (uk k) x
  have hu_sm : StronglyMeasurable u := stronglyMeasurable_of_tendsto atTop
    (f := fun N x ↦ ∑ k ∈ Finset.range N, (D k).indicator (uk k) x)
    (fun N ↦ Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
      (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        (SignedMeasure.measurable_rnDeriv _ _).stronglyMeasurable.smul
          stronglyMeasurable_const).indicator (hD_meas k))
    (tendsto_pi_nhds.2 fun x ↦ by
      let k₀ := spanningSetsIndex μ x
      have hk₀ : x ∈ D k₀ := mem_disjointed_spanningSetsIndex μ x
      have hts : u x = uk k₀ x := by
        dsimp [u]
        rw [tsum_eq_single k₀ fun k hne ↦
          indicator_of_notMem (fun hxk ↦ Set.disjoint_left.1 (hD_disj hne) hxk hk₀) _]
        exact indicator_of_mem hk₀ _
      rw [hts]; refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
      rw [Finset.sum_eq_single k₀
        (fun k _ hne ↦ indicator_of_notMem (fun hxk ↦ Set.disjoint_left.1 (hD_disj hne) hxk hk₀) _)
        (fun hnot ↦ (hnot (Finset.mem_range.2 (Nat.lt_of_succ_le hN))).elim)]
      exact indicator_of_mem hk₀ _)
  have hu_eq_uk : ∀ k, u =ᵐ[μ.restrict (A k)] uk k := by
    intro k
    have hAk_eq : A k = ⋃ j ∈ Finset.range (k + 1), D j := by
      dsimp [D, A]; rw [biUnion_range_succ_disjointed, (monotone_spanningSets μ).partialSups_eq]
    have hDj : ∀ j ∈ Finset.range (k + 1), u =ᵐ[μ.restrict (D j)] uk k := fun j hj ↦ by
      have hu_j : u =ᵐ[μ.restrict (D j)] uk j :=
        (ae_restrict_mem (hD_meas j)).mono fun x hxj ↦ by
          dsimp [u]
          rw [tsum_eq_single j fun m hne ↦
            indicator_of_notMem (fun hxm ↦ Set.disjoint_left.1 (hD_disj hne) hxm hxj) _]
          exact indicator_of_mem hxj _
      have hj_k : uk j =ᵐ[μ.restrict (D j)] uk k := by
        filter_upwards [ae_all_iff.2 fun i ↦ ae_restrict_of_ae_restrict_of_subset
          (disjointed_subset A j) (hg_compat (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) i)]
          with x hx; dsimp [uk]; simp_rw [hx]
      exact hu_j.trans hj_k
    exact (ae_restrict_iff' (hA_meas k)).2 <|
      ((ae_ball_iff (Finset.countable_toSet _)).2 fun j hj ↦
        (ae_restrict_iff' (hD_meas j)).1 (hDj j hj)).mono fun x hx hxA ↦ by
        rcases mem_iUnion₂.1 (hAk_eq ▸ hxA) with ⟨j, hj, hxj⟩; exact hx j hj hxj
  have hu_int_Ak : ∀ k, IntegrableOn u (A k) μ := fun k ↦
    (integrable_finsetSum _ fun i _ ↦ (hg_int k i).smul_const (b i)).congr (hu_eq_uk k).symm
  have hΛ_ind_Ak : ∀ k {B : Set α} (hB : MeasurableSet B) (hBA : B ⊆ A k) (c : E),
      Λ (indCl B hB (ne_top_of_le_ne_top (hA_fin k) (measure_mono hBA)) c) =
        ∫ x in B, ⟪u x, c⟫ ∂μ := by
    intro k B hB hBA c
    have hμB : μ B ≠ ∞ := ne_top_of_le_ne_top (hA_fin k) (measure_mono hBA)
    have hind_c : indCl B hB hμB c = ∑ i, ⟪b i, c⟫ • indCl B hB hμB (b i) := by
      refine Subtype.ext ?_; rw [Submodule.coe_sum]; apply OrliczSpace.ext
      filter_upwards [OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φ) hB hμB c,
        OrliczSpace.coeFn_finsetSum Finset.univ (fun i ↦
          ⟪b i, c⟫ • OrliczSpace.indicatorConst (Φ := nComplement Φ) hB hμB (b i)),
        ae_all_iff.2 fun i ↦ (OrliczSpace.coeFn_smul ⟪b i, c⟫
          (OrliczSpace.indicatorConst (Φ := nComplement Φ) hB hμB (b i))).trans
          ((OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φ) hB hμB (b i)).const_smul _)]
        with x h1 h2 h3
      have h3' : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
          (⟪b i, c⟫ • OrliczSpace.indicatorConst (Φ := nComplement Φ) hB hμB (b i)) x =
          ⟪b i, c⟫ • B.indicator (fun _ ↦ b i) x := fun i _ ↦ h3 i
      change (OrliczSpace.indicatorConst (Φ := nComplement Φ) hB hμB c) x =
        (∑ i, ⟪b i, c⟫ • OrliczSpace.indicatorConst (Φ := nComplement Φ) hB hμB (b i)) x
      rw [h1, h2, Finset.sum_apply, Finset.sum_congr rfl h3']
      by_cases hx : x ∈ B <;> simp [hx, b.sum_repr' c]
    have hg_on : ∀ i, IntegrableOn (g k i) (A k) μ := hg_int k
    rw [hind_c, map_sum, Finset.sum_congr rfl fun i _ ↦ show
        Λ (⟪b i, c⟫ • indCl B hB hμB (b i)) = ∫ x in B, g k i x * ⟪b i, c⟫ ∂μ by
        rw [map_smul, smul_eq_mul, integral_mul_const, mul_comm]
        congr 1; simpa [inter_eq_left.2 hBA] using (hg_eq k i hB).symm,
      ← integral_finsetSum _ fun i _ ↦ ((hg_on i).mono_set hBA).mul_const _]
    refine setIntegral_congr_ae hB ?_
    filter_upwards [(ae_restrict_iff' (hA_meas k)).1 (hu_eq_uk k)] with x hx hxB
    rw [hx (hBA hxB)]; dsimp [uk]; rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
  have hΛ_bdd_Ak : ∀ k {v : OrliczSpace E (nComplement Φ) μ} {M : ℝ} (hM : 0 ≤ M)
      (hv_cl : v ∈ orliczClosure E (nComplement Φ) μ)
      (hbdd : ∀ᵐ x ∂μ, ‖v x‖ ≤ M) (hsupp : ∀ᵐ x ∂μ, x ∉ A k → v x = 0),
      Λ ⟨v, hv_cl⟩ = ∫ x, ⟪u x, v x⟫ ∂μ := by
    intro k v M hM hv_cl hbdd hsupp
    obtain ⟨hs_mem, hs_norm, hs_supp, hs_ae, hs_tend⟩ :=
      tendsto_approxBounded_orlicz (hA_meas k) (hA_fin k) hM hbdd hsupp
    let s : ℕ → SimpleFunc α E :=
      fun n ↦ ((OrliczSpace.stronglyMeasurable v).approxBounded M n).restrict (A k)
    have hs_cl : ∀ n, (hs_mem n).toOrliczSpace (s n) ∈ orliczClosure E (nComplement Φ) μ := fun n ↦
      simpleFunc_mem_orliczClosure (hA_meas k) (hA_fin k) (hs_supp n) (hs_mem n)
    have hs_eq : ∀ n, Λ ⟨(hs_mem n).toOrliczSpace (s n), hs_cl n⟩ = ∫ x, ⟪u x, s n x⟫ ∂μ := by
      intro n
      have hdecomp : (⟨(hs_mem n).toOrliczSpace (s n), hs_cl n⟩ :
          orliczClosure E (nComplement Φ) μ) =
          ∑ y ∈ (s n).range, indCl ((s n) ⁻¹' {y} ∩ A k)
            (((s n).measurableSet_fiber y).inter (hA_meas k))
            (ne_top_of_le_ne_top (hA_fin k) (measure_mono inter_subset_right)) y := by
        refine Subtype.ext ?_; rw [Submodule.coe_sum]
        exact simpleFunc_eq_sum_indicatorConst (hA_meas k) (hA_fin k) (hs_supp n) (hs_mem n)
      rw [hdecomp, map_sum, Finset.sum_congr rfl fun y _ ↦ show
          Λ (indCl ((s n) ⁻¹' {y} ∩ A k) (((s n).measurableSet_fiber y).inter (hA_meas k))
            (ne_top_of_le_ne_top (hA_fin k) (measure_mono inter_subset_right)) y) =
          ∫ x, ((s n) ⁻¹' {y} ∩ A k).indicator (fun z ↦ ⟪u z, y⟫) x ∂μ by
        rw [hΛ_ind_Ak k (((s n).measurableSet_fiber y).inter (hA_meas k)) inter_subset_right y,
          integral_indicator (((s n).measurableSet_fiber y).inter (hA_meas k))],
        ← integral_finsetSum _ fun y _ ↦
          (integrable_indicator_iff (((s n).measurableSet_fiber y).inter (hA_meas k))).2 <|
            (((hu_int_Ak k).mono_set inter_subset_right).norm.mul_const ‖y‖).mono'
              (hu_sm.aestronglyMeasurable.restrict.inner aestronglyMeasurable_const)
              (Eventually.of_forall fun z ↦ by
                rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (u z) y)]
      congr 1; ext x; by_cases hxA : x ∈ A k
      · rw [Finset.sum_eq_single (s n x)]
        · simp [hxA]
        · intro y _ hy; simp [Set.indicator, hy.symm]
        · intro hnot; exact (hnot ((s n).mem_range_self x)).elim
      · rw [hs_supp n x hxA, inner_zero_right, Finset.sum_eq_zero]
        intro y _; simp [Set.indicator, hxA]
    have hint_tend : Tendsto (fun n ↦ ∫ x, ⟪u x, s n x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪u x, v x⟫ ∂μ)) :=
      tendsto_integral_of_dominated_convergence
        (fun x ↦ (A k).indicator (fun z ↦ ‖u z‖ * M) x)
        (fun n ↦ hu_sm.aestronglyMeasurable.inner (s n).aestronglyMeasurable)
        ((integrable_indicator_iff (hA_meas k)).2 ((hu_int_Ak k).norm.mul_const M))
        (fun n ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ A k
          · rw [indicator_of_mem hx, Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hs_norm n x) (norm_nonneg _))
          · rw [indicator_of_notMem hx, hs_supp n x hx, inner_zero_right, _root_.norm_zero])
        (hs_ae.mono fun _ htx ↦ tendsto_const_nhds.inner htx)
    exact tendsto_nhds_unique ((Λ.continuous.tendsto _).comp (tendsto_subtype_rng.2 hs_tend))
      (hint_tend.congr fun n ↦ (hs_eq n).symm)
  have hu_eNorm_le : eLuxemburgNorm (toYoungFunction Φ) u μ ≤ ENNReal.ofReal ‖Λ‖ := by
    let Λnn : ℝ≥0 := ⟨‖Λ‖, hΛ_pos.le⟩
    have hΛnn_pos : 0 < Λnn := hΛ_pos
    rw [show ENNReal.ofReal ‖Λ‖ = (Λnn : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal hΛ_pos.le,
      eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction hu_sm.aestronglyMeasurable hΛnn_pos]
    refine dual_lintegral_bound_of_pairing (Φ := Φ) (μ := μ) hu_sm hΛnn_pos
      (fun k N ↦ ?_) (fun k N ↦ ?_)
    · let B : ℝ := ∑ j ∈ Finset.range (N + 1), ratNonnegSeq j
      refine ((integrable_indicator_iff (hA_meas k)).2 ((hu_int_Ak k).norm.mul_const B)).mono'
        (hu_sm.aestronglyMeasurable.inner ((stronglyMeasurable_dualTestFun (Φ := Φ) hu_sm ‖Λ‖
          N).indicator (hA_meas k)).aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ A k
            · rw [indicator_of_mem hx, indicator_of_mem hx, Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (norm_dualTestFun_le u ‖Λ‖ N x) (norm_nonneg _))
            · rw [indicator_of_notMem hx, indicator_of_notMem hx, inner_zero_right,
                _root_.norm_zero])
    · let v : α → E := (A k).indicator (dualTestFun Φ u ‖Λ‖ N)
      obtain ⟨hB, hv_bd, hcomp_int, hv_mem, hv_cl⟩ := dualTestFun_spec (Φ := Φ) hu_sm (R := ‖Λ‖)
        (hA_meas k) (hA_fin k) N
      have hpair : Λ ⟨hv_mem.toOrliczSpace v, hv_cl⟩ = ∫ x, ⟪u x, v x⟫ ∂μ :=
        (hΛ_bdd_Ak k hB hv_cl
          ((OrliczSpace.coeFn_toOrliczSpace hv_mem).mono fun x hx ↦ hx ▸ hv_bd x)
          ((OrliczSpace.coeFn_toOrliczSpace hv_mem).mono fun x hx hna ↦
            hx ▸ indicator_of_notMem hna _)).trans
          (integral_congr_ae ((OrliczSpace.coeFn_toOrliczSpace hv_mem).mono fun x hx ↦
            congrArg (⟪u x, ·⟫) hx))
      set I : ℝ := ∫ x in A k, nComplement Φ ‖v x‖ ∂μ
      have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ hΦ.out.nComplement.nonneg _
      have hI_mod : orliczModular (toYoungFunction (nComplement Φ)) v μ = ENNReal.ofReal I := by
        rw [orliczModular_def, ofReal_integral_eq_lintegral_ofReal hcomp_int
          (Eventually.of_forall fun _ ↦ hΦ.out.nComplement.nonneg _),
          ← lintegral_indicator (hA_meas k)]
        exact lintegral_congr fun x ↦ by
          by_cases hx : x ∈ A k <;> simp [v, hx, toYoungFunction_apply, hΦ.out.nComplement.map_zero]
      have hv_norm_le : ‖hv_mem.toOrliczSpace v‖ ≤ max 1 I := by
        rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def]
        let c : ℝ≥0 := ⟨max 1 I, le_max_of_le_left zero_le_one⟩
        have hc1 : (1 : ℝ≥0) ≤ c := le_max_left 1 I
        have hc0 : 0 < c := zero_lt_one.trans_le hc1
        have hle_c : eLuxemburgNorm (toYoungFunction (nComplement Φ)) v μ ≤ (c : ℝ≥0∞) := by
          rw [eLuxemburgNorm_le_coe_iff hΦ.out.nComplement.isYoungFunction
            hv_mem.aestronglyMeasurable hc0]
          calc ∫⁻ x, toYoungFunction (nComplement Φ) (‖v x‖₊ / c) ∂μ
              ≤ ∫⁻ x, ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * toYoungFunction (nComplement Φ) ‖v x‖₊ ∂μ :=
                lintegral_mono fun x ↦ by
                  simpa [div_eq_inv_mul] using
                    hΦ.out.nComplement.isYoungFunction.map_mul_le (inv_le_one_of_one_le₀ hc1) ‖v x‖₊
            _ = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal I := by
                rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← orliczModular_def, hI_mod]
            _ ≤ 1 := by
                have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.2 hc0
                rw [show ((c⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((c : ℝ)⁻¹) by
                    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv],
                  ← ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le), ← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal
                  ((inv_mul_le_iff₀ hc_pos).2 (by rw [mul_one]; exact le_max_right 1 I))
        exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle_c).trans_eq (ENNReal.coe_toReal c)
      have h2 : (∫ x, ⟪u x, v x⟫ ∂μ) / ‖Λ‖ ≤ max 1 I :=
        (div_le_iff₀ hΛ_pos).2 <| ((le_abs_self _).trans <| hpair ▸ (Λ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hv_norm_le hΛ_pos.le)).trans_eq (mul_comm _ _)
      have hΛ_le : (∫ x, ⟪u x, v x⟫ ∂μ) / ‖Λ‖ - I ≤ 1 := by
        rcases le_total 1 I with h1I | hI1
        · rw [max_eq_right h1I] at h2; linarith
        · rw [max_eq_left hI1] at h2; linarith [hI_nn]
      exact (ENNReal.ofReal_le_ofReal hΛ_le).trans_eq ENNReal.ofReal_one
  have hu_mem : MemOrlicz (toYoungFunction Φ) u μ :=
    memOrlicz_iff.2 ⟨hu_sm.aestronglyMeasurable, hu_eNorm_le.trans_lt ENNReal.ofReal_lt_top⟩
  let U : OrliczSpace E Φ μ := hu_mem.toOrliczSpace u
  refine ⟨U, ?_, by
    rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def]
    simpa [hΛ_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hu_eNorm_le⟩
  have hker : ∀ v ∈ Submodule.span ℝ {f : OrliczSpace E (nComplement Φ) μ |
      ∃ (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E),
        f = OrliczSpace.indicatorConst hs hμs c},
      ∀ hv : v ∈ orliczClosure E (nComplement Φ) μ,
        OrliczSpace.orliczClosurePairing U ⟨v, hv⟩ = Λ ⟨v, hv⟩ := by
    intro v hv_span; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_span
    · rintro _ ⟨s, hs, hμs, c, rfl⟩ _
      have h_Ak : ∀ k, Λ (indCl (s ∩ A k) (hs.inter (hA_meas k))
          (ne_top_of_le_ne_top hμs (measure_mono inter_subset_left)) c) =
          OrliczSpace.orliczClosurePairing U (indCl (s ∩ A k) (hs.inter (hA_meas k))
            (ne_top_of_le_ne_top hμs (measure_mono inter_subset_left)) c) := fun k ↦ by
        rw [hΛ_ind_Ak k (hs.inter (hA_meas k)) inter_subset_right c,
          OrliczSpace.orliczClosurePairing_apply, ← integral_indicator (hs.inter (hA_meas k))]
        refine integral_congr_ae ?_
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace hu_mem,
          OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φ) (hs.inter (hA_meas k))
            (ne_top_of_le_ne_top hμs (measure_mono inter_subset_left)) c] with x hxU hxi
        dsimp only [U, indCl]; rw [hxU, hxi]; by_cases hx : x ∈ s ∩ A k <;> simp [hx]
      have hdiff_tend : Tendsto (fun k ↦ μ (s \ A k)) atTop (𝓝 0) := by
        have hinter : (⋂ k, s \ A k) = ∅ := by
          ext x; simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall]
          exact ⟨spanningSetsIndex μ x, fun h ↦ h.2 (mem_spanningSetsIndex μ x)⟩
        have ht := tendsto_measure_iInter_atTop
          (fun k ↦ (hs.diff (hA_meas k)).nullMeasurableSet)
          (fun _ _ hk ↦ Set.sdiff_subset_sdiff_right (monotone_spanningSets μ hk))
          ⟨0, ne_top_of_le_ne_top hμs (measure_mono sdiff_subset)⟩
        simpa [Function.comp_def, hinter] using ht
      have hind_tend : Tendsto (fun k ↦ indCl (s ∩ A k) (hs.inter (hA_meas k))
          (ne_top_of_le_ne_top hμs (measure_mono inter_subset_left)) c) atTop
          (𝓝 (indCl s hs hμs c)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hsub_eq : ∀ k, ‖indCl (s ∩ A k) (hs.inter (hA_meas k))
              (ne_top_of_le_ne_top hμs (measure_mono inter_subset_left)) c -
              indCl s hs hμs c‖ =
            ‖OrliczSpace.indicatorConst (Φ := nComplement Φ) (hs.diff (hA_meas k))
              (ne_top_of_le_ne_top hμs (measure_mono sdiff_subset)) c‖ := fun k ↦ by
          rw [← Submodule.norm_coe, AddSubgroupClass.coe_sub]
          dsimp only [indCl]
          rw [OrliczSpace.norm_indicatorConst_sub_indicatorConst, OrliczSpace.norm_indicatorConst,
            show symmDiff (s ∩ A k) s = s \ A k by
              ext x; simp only [Set.mem_symmDiff, mem_inter_iff, Set.mem_sdiff]; tauto]
        simp_rw [hsub_eq]
        exact OrliczSpace.tendsto_norm_indicatorConst_of_tendsto_measure (Φ := nComplement Φ)
          (fun k ↦ hs.diff (hA_meas k))
          (fun k ↦ ne_top_of_le_ne_top hμs (measure_mono sdiff_subset)) hdiff_tend c
      exact tendsto_nhds_unique
        (((OrliczSpace.orliczClosurePairing U).continuous.tendsto _).comp hind_tend)
        (((Λ.continuous.tendsto _).comp hind_tend).congr fun k ↦ h_Ak k)
    · intro hv_cl; rw [show (⟨0, hv_cl⟩ : orliczClosure E (nComplement Φ) μ) = 0 from rfl,
        map_zero, map_zero]
    · intro x y hx hy ihx ihy hxy
      have hx' := Submodule.le_topologicalClosure _ hx
      have hy' := Submodule.le_topologicalClosure _ hy
      rw [show (⟨x + y, hxy⟩ : orliczClosure E (nComplement Φ) μ) = ⟨x, hx'⟩ + ⟨y, hy'⟩ from rfl,
        map_add, map_add, ihx hx', ihy hy']
    · intro r x hx ihx hrx
      have hx' := Submodule.le_topologicalClosure _ hx
      rw [show (⟨r • x, hrx⟩ : orliczClosure E (nComplement Φ) μ) = r • ⟨x, hx'⟩ from rfl,
        map_smul, map_smul, ihx hx']
  ext ⟨v, hv⟩
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.1 hv
  have hseq_sub : Tendsto (fun n ↦ (⟨seq n, Submodule.le_topologicalClosure _ (hseq_mem n)⟩ :
      orliczClosure E (nComplement Φ) μ)) atTop (𝓝 ⟨v, hv⟩) := tendsto_subtype_rng.2 hseq_tend
  exact tendsto_nhds_unique
    (((OrliczSpace.orliczClosurePairing U).continuous.tendsto _).comp hseq_sub)
    (((Λ.continuous.tendsto _).comp hseq_sub).congr fun n ↦ (hker (seq n) (hseq_mem n) _).symm)

/-- **Unconditional weak-star sequential compactness in `OrliczSpace E Φ μ`**. -/
theorem OrliczSpace.exists_subseq_weakStar_tendsto [FiniteDimensional ℝ E] [SigmaFinite μ]
    [IsSeparable μ] {u : ℕ → OrliczSpace E Φ μ} (hbdd : ∃ R, ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (u₀ : OrliczSpace E Φ μ), StrictMono φ ∧
      ∀ v : orliczClosure E (nComplement Φ) μ,
        Tendsto (fun n ↦ ∫ x, ⟪u (φ n) x, v.val x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪u₀ x, v.val x⟫ ∂μ)) := by
  obtain ⟨R, hR⟩ := hbdd
  have hmem : ∀ n, StrongDual.toWeakDual (OrliczSpace.orliczClosurePairing (u n)) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ
        (orliczClosure E (nComplement Φ) μ)) (2 * max R 0) := fun n ↦ by
    simp only [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
      dist_zero_right]
    exact (OrliczSpace.norm_orliczClosurePairing_le (u n)).trans
      (by linarith [hR n, le_max_left R 0])
  obtain ⟨Λ_w, _, φ, hφ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (orliczClosure E (nComplement Φ) μ) 0 (2 * max R 0)) hmem
  obtain ⟨u₀, hu₀_eq, _⟩ :=
    OrliczSpace.exists_orliczClosurePairing_eq (WeakDual.toStrongDual Λ_w)
  refine ⟨φ, u₀, hφ, fun v ↦ ?_⟩
  have hlim_eq : Λ_w v = ∫ x, ⟪u₀ x, v.val x⟫ ∂μ := by
    simpa [OrliczSpace.orliczClosurePairing_apply] using (DFunLike.congr_fun hu₀_eq v).symm
  simpa [Function.comp_def, OrliczSpace.orliczClosurePairing_apply, hlim_eq] using
    ((WeakDual.continuous_eval continuous_id v).tendsto Λ_w).comp hlim

/-- **Full-space weak-star sequential compactness** when `nComplement Φ` satisfies global `Δ₂`. -/
theorem OrliczSpace.exists_subseq_weakStar_tendsto_of_delta2 [FiniteDimensional ℝ E] [SigmaFinite μ]
    [IsSeparable μ] (hΔ2c : SatisfiesDelta2 (toYoungFunction (nComplement Φ)))
    {u : ℕ → OrliczSpace E Φ μ} (hbdd : ∃ R, ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (u₀ : OrliczSpace E Φ μ), StrictMono φ ∧
      ∀ v : OrliczSpace E (nComplement Φ) μ,
        Tendsto (fun n ↦ ∫ x, ⟪u (φ n) x, v x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪u₀ x, v x⟫ ∂μ)) := by
  obtain ⟨φ, u₀, hφ, hlim⟩ := OrliczSpace.exists_subseq_weakStar_tendsto hbdd
  have htop : orliczClosure E (nComplement Φ) μ = ⊤ := OrliczSpace.orliczClosure_eq_top hΔ2c
  exact ⟨φ, u₀, hφ, fun v ↦ hlim ⟨v, htop ▸ Submodule.mem_top⟩⟩

end DualityAndWeakStarCompactness

section LowerSemicontinuityAndValleePoussin
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

private lemma real_le_liminf_of_ofReal_le_liminf {f : ℕ → ℝ} {a C : ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ C)
    (h : ENNReal.ofReal a ≤ liminf (fun n ↦ ENNReal.ofReal (f n)) atTop) :
    a ≤ liminf f atTop := by
  set L := liminf f atTop
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfreq : ∃ᶠ n in atTop, f n < L + ε :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop hf_le) (lt_add_of_pos_right L hε)
  have hlim : liminf (fun n ↦ ENNReal.ofReal (f n)) atTop ≤ ENNReal.ofReal (L + ε) :=
    liminf_le_of_frequently_le' (hfreq.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn.le)
  have hL_nn : 0 ≤ L :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hf_le) (Eventually.of_forall hf_nn)
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (h.trans hlim)

private lemma integral_le_liminf_of_orliczModular_le_liminf {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {μ : Measure α} {u : ℕ → α → E} {u₀ : α → E} (hu₀ : AEStronglyMeasurable u₀ μ)
    (hlsc : orliczModular (toYoungFunction Φ) u₀ μ ≤
      liminf (fun n ↦ orliczModular (toYoungFunction Φ) (u n) μ) atTop)
    (hint : ∀ n, Integrable (fun x ↦ Φ ‖u n x‖) μ) {C : ℝ} (hC : ∀ n, ∫ x, Φ ‖u n x‖ ∂μ ≤ C) :
    Integrable (fun x ↦ Φ ‖u₀ x‖) μ ∧
      ∫ x, Φ ‖u₀ x‖ ∂μ ≤ liminf (fun n ↦ ∫ x, Φ ‖u n x‖ ∂μ) atTop := by
  have hmod_eq : ∀ n, orliczModular (toYoungFunction Φ) (u n) μ =
      ENNReal.ofReal (∫ x, Φ ‖u n x‖ ∂μ) := fun n ↦ by
    rw [orliczModular_def, ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall fun _ ↦ hΦ.nonneg _)]
    exact lintegral_congr fun _ ↦ toYoungFunction_apply Φ _
  simp_rw [hmod_eq, show orliczModular (toYoungFunction Φ) u₀ μ =
      ∫⁻ x, ENNReal.ofReal (Φ ‖u₀ x‖) ∂μ by
    rw [orliczModular_def]; exact lintegral_congr fun _ ↦ toYoungFunction_apply Φ _] at hlsc
  have hbdd_lim : liminf (fun n ↦ ENNReal.ofReal (∫ x, Φ ‖u n x‖ ∂μ)) atTop ≤ ENNReal.ofReal C :=
    liminf_le_of_frequently_le'
      (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hC n)).frequently
  have hu₀_int : Integrable (fun x ↦ Φ ‖u₀ x‖) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hΦ.continuous.comp_aestronglyMeasurable hu₀.norm)
      (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).1
      ((hlsc.trans hbdd_lim).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hu₀_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hu₀_int
    (Eventually.of_forall fun _ ↦ hΦ.nonneg _)] at hlsc
  exact real_le_liminf_of_ofReal_le_liminf (fun n ↦ integral_nonneg fun _ ↦ hΦ.nonneg _) hC hlsc

/-- **Fatou modular lower semicontinuity** in `ℝ≥0∞` under almost-everywhere convergence. -/
theorem orliczModular_le_liminf_of_ae_tendsto {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {μ : Measure α}
    {u : ℕ → α → E} {u₀ : α → E} (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))) :
    orliczModular (toYoungFunction Φ) u₀ μ ≤
      liminf (fun n ↦ orliczModular (toYoungFunction Φ) (u n) μ) atTop := by
  simp only [orliczModular_def]
  have hlim : ∀ᵐ x ∂μ,
      toYoungFunction Φ ‖u₀ x‖₊ = liminf (fun n ↦ toYoungFunction Φ ‖u n x‖₊) atTop := by
    filter_upwards [hae] with x hx
    have ht : Tendsto (fun n ↦ toYoungFunction Φ ‖u n x‖₊) atTop (𝓝 (toYoungFunction Φ ‖u₀ x‖₊)) :=
      by simpa [Function.comp_def, toYoungFunction_apply] using
        ((ENNReal.continuous_ofReal.comp
          (hΦ.continuous.comp NNReal.continuous_coe)).tendsto ‖u₀ x‖₊).comp hx.nnNorm
    exact ht.liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  exact lintegral_liminf_le' fun n ↦
    hΦ.isYoungFunction.measurable.comp_aemeasurable (hu n).nnNorm.aemeasurable

/-- **Bochner Fatou modular lower semicontinuity** under almost-everywhere convergence. -/
theorem integral_le_liminf_of_ae_tendsto {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {μ : Measure α}
    {u : ℕ → α → E} {u₀ : α → E} (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)))
    (hint : ∀ n, Integrable (fun x ↦ Φ ‖u n x‖) μ) {C : ℝ} (hC : ∀ n, ∫ x, Φ ‖u n x‖ ∂μ ≤ C) :
    Integrable (fun x ↦ Φ ‖u₀ x‖) μ ∧
      ∫ x, Φ ‖u₀ x‖ ∂μ ≤ liminf (fun n ↦ ∫ x, Φ ‖u n x‖ ∂μ) atTop :=
  integral_le_liminf_of_orliczModular_le_liminf hΦ (aestronglyMeasurable_of_tendsto_ae atTop hu hae)
    (orliczModular_le_liminf_of_ae_tendsto hΦ hu hae) hint hC

/-- **Weak-star modular lower semicontinuity** (unconditional for any real $N$-function `Φ`). -/
theorem OrliczSpace.orliczModular_le_liminf_of_weakStar [InnerProductSpace ℝ E] {μ : Measure α}
    [SigmaFinite μ] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    {u : ℕ → OrliczSpace E Φ μ} {u₀ : OrliczSpace E Φ μ}
    (hw : ∀ v : orliczClosure E (nComplement Φ) μ,
      Tendsto (fun n ↦ ∫ x, ⟪u n x, v.val x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪u₀ x, v.val x⟫ ∂μ))) :
    orliczModular (toYoungFunction Φ) u₀ μ ≤
      liminf (fun n ↦ orliczModular (toYoungFunction Φ) (u n) μ) atTop := by
  rw [show orliczModular (toYoungFunction Φ) u₀ μ =
      ∫⁻ x, toYoungFunction Φ (‖u₀ x‖₊ / (1 : ℝ≥0)) ∂μ by
    rw [orliczModular_def]; exact lintegral_congr fun _ ↦ by simp]
  refine dual_lintegral_bound_of_pairing (Φ := Φ) (μ := μ) (OrliczSpace.stronglyMeasurable u₀)
    zero_lt_one (fun k N ↦ ?_) (fun k N ↦ ?_)
  · obtain ⟨_, _, _, hv, _⟩ := dualTestFun_spec (Φ := Φ) (OrliczSpace.stronglyMeasurable u₀)
      (R := 1) (measurableSet_spanningSets μ k) (measure_spanningSets_lt_top μ k).ne N
    exact (OrliczSpace.integrable_inner u₀ (hv.toOrliczSpace _)).congr
      ((OrliczSpace.coeFn_toOrliczSpace hv).mono fun x hx ↦ congrArg (⟪u₀ x, ·⟫) hx)
  · set A := spanningSets μ k
    let v : α → E := A.indicator (dualTestFun Φ u₀ 1 N)
    obtain ⟨_, _, hcomp_on, hv_mem, hv_cl⟩ := dualTestFun_spec (Φ := Φ)
      (OrliczSpace.stronglyMeasurable u₀) (R := 1) (measurableSet_spanningSets μ k)
      (measure_spanningSets_lt_top μ k).ne N
    let I : ℝ := ∫ x in A, nComplement Φ ‖v x‖ ∂μ
    have hcomp_eq : A.indicator (fun x ↦ nComplement Φ ‖v x‖) = fun x ↦ nComplement Φ ‖v x‖ := by
      ext x; by_cases hx : x ∈ A <;> simp [v, hx, hΦ.out.nComplement.map_zero]
    have hcomp_int : Integrable (fun x ↦ nComplement Φ ‖v x‖) μ :=
      hcomp_eq ▸ (integrable_indicator_iff (measurableSet_spanningSets μ k)).2 hcomp_on
    have hI_eq : I = ∫ x, nComplement Φ ‖v x‖ ∂μ := by
      dsimp [I]; rw [← integral_indicator (measurableSet_spanningSets μ k), hcomp_eq]
    have hstep : ∀ n, ENNReal.ofReal ((∫ x, ⟪u n x, v x⟫ ∂μ) - I) ≤
        orliczModular (toYoungFunction Φ) (u n) μ := fun n ↦ by
      rcases eq_or_ne (orliczModular (toYoungFunction Φ) (u n) μ) ∞ with htop | hfin
      · rw [htop]; exact le_top
      have hu_int : Integrable (fun x ↦ Φ ‖u n x‖) μ :=
        (lintegral_ofReal_ne_top_iff_integrable
          (hΦ.out.continuous.comp_aestronglyMeasurable
            (OrliczSpace.aestronglyMeasurable (u n)).norm)
          (Eventually.of_forall fun _ ↦ hΦ.out.nonneg _)).1
          (by simpa [orliczModular_def, toYoungFunction_apply] using hfin)
      have hinner_int : Integrable (fun x ↦ ⟪u n x, v x⟫) μ :=
        (OrliczSpace.integrable_inner (u n) (hv_mem.toOrliczSpace v)).congr
          ((OrliczSpace.coeFn_toOrliczSpace hv_mem).mono fun x hx ↦ congrArg (⟪u n x, ·⟫) hx)
      have hle : (∫ x, ⟪u n x, v x⟫ ∂μ) - I ≤ ∫ x, Φ ‖u n x‖ ∂μ := by
        rw [hI_eq, ← integral_sub hinner_int hcomp_int]
        refine integral_mono (hinner_int.sub hcomp_int) hu_int fun x ↦ ?_
        have hy := abs_mul_le_add_nComplement hΦ.out ‖u n x‖ ‖v x‖
        rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hy
        linarith [(le_abs_self _).trans (abs_real_inner_le_norm (u n x) (v x))]
      rw [orliczModular_def, show ∫⁻ x, toYoungFunction Φ ‖u n x‖₊ ∂μ =
          ∫⁻ x, ENNReal.ofReal (Φ ‖u n x‖) ∂μ from
          lintegral_congr fun _ ↦ toYoungFunction_apply Φ _,
        ← ofReal_integral_eq_lintegral_ofReal hu_int
          (Eventually.of_forall fun _ ↦ hΦ.out.nonneg _)]
      exact ENNReal.ofReal_le_ofReal hle
    have htend : Tendsto (fun n ↦ ENNReal.ofReal ((∫ x, ⟪u n x, v x⟫ ∂μ) - I)) atTop
        (𝓝 (ENNReal.ofReal ((∫ x, ⟪u₀ x, v x⟫ ∂μ) - I))) := by
      have h1 := hw ⟨hv_mem.toOrliczSpace v, hv_cl⟩
      simp_rw [show ∀ w : OrliczSpace E Φ μ, ∫ x, ⟪w x, (hv_mem.toOrliczSpace v) x⟫ ∂μ =
          ∫ x, ⟪w x, v x⟫ ∂μ from fun w ↦ integral_congr_ae
        ((OrliczSpace.coeFn_toOrliczSpace hv_mem).mono fun x hx ↦ congrArg (⟪w x, ·⟫) hx)] at h1
      exact (ENNReal.continuous_ofReal.tendsto _).comp (h1.sub tendsto_const_nhds)
    rw [NNReal.coe_one, div_one, ← htend.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hstep)

/-- **Bochner weak-star modular lower semicontinuity**. -/
theorem OrliczSpace.integral_le_liminf_of_weakStar [InnerProductSpace ℝ E] {μ : Measure α}
    [SigmaFinite μ] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    {u : ℕ → OrliczSpace E Φ μ} {u₀ : OrliczSpace E Φ μ}
    (hw : ∀ v : orliczClosure E (nComplement Φ) μ,
      Tendsto (fun n ↦ ∫ x, ⟪u n x, v.val x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪u₀ x, v.val x⟫ ∂μ)))
    (hint : ∀ n, Integrable (fun x ↦ Φ ‖u n x‖) μ) {C : ℝ} (hC : ∀ n, ∫ x, Φ ‖u n x‖ ∂μ ≤ C) :
    Integrable (fun x ↦ Φ ‖u₀ x‖) μ ∧
      ∫ x, Φ ‖u₀ x‖ ∂μ ≤ liminf (fun n ↦ ∫ x, Φ ‖u n x‖ ∂μ) atTop :=
  integral_le_liminf_of_orliczModular_le_liminf hΦ.out (OrliczSpace.aestronglyMeasurable u₀)
    (OrliczSpace.orliczModular_le_liminf_of_weakStar hw) hint hC

/-- **Weak-star Luxemburg norm lower semicontinuity** (in `ℝ≥0∞`, unconditional). -/
theorem OrliczSpace.enorm_le_liminf_of_weakStar [InnerProductSpace ℝ E] {μ : Measure α}
    [SigmaFinite μ] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    {u : ℕ → OrliczSpace E Φ μ} {u₀ : OrliczSpace E Φ μ}
    (hw : ∀ v : orliczClosure E (nComplement Φ) μ,
      Tendsto (fun n ↦ ∫ x, ⟪u n x, v.val x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪u₀ x, v.val x⟫ ∂μ))) :
    ‖u₀‖ₑ ≤ liminf (fun n ↦ ‖u n‖ₑ) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  set L := liminf (fun n ↦ ‖u n‖ₑ) atTop
  let R : ℝ≥0 := L.toNNReal + ε
  have hR_pos : (0 : ℝ) < (R : ℝ) := NNReal.coe_pos.2 (add_pos_of_nonneg_of_pos zero_le hε)
  have hinv : ‖(R : ℝ)⁻¹‖ₑ = ((R : ℝ≥0∞))⁻¹ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le),
      ENNReal.ofReal_inv_of_pos hR_pos, ENNReal.ofReal_coe_nnreal]
  have hscale : ∀ w : OrliczSpace E Φ μ,
      orliczModular (toYoungFunction Φ) (((R : ℝ)⁻¹ • w : OrliczSpace E Φ μ)) μ ≤ 1 ↔
        ‖w‖ₑ ≤ (R : ℝ≥0∞) := fun w ↦ by
    rw [← eLuxemburgNorm_le_one_iff hΦ.out.isYoungFunction (OrliczSpace.aestronglyMeasurable _),
      eLuxemburgNorm_congr_ae (OrliczSpace.coeFn_smul _ _),
      eLuxemburgNorm_const_smul hΦ.out.isYoungFunction, ← OrliczSpace.enorm_def w, hinv,
      ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 (NNReal.coe_pos.1 hR_pos).ne')
        ENNReal.coe_ne_top, mul_one]
  have hLR : L < (R : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal htop.ne, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right _ hε
  have hfreq : ∃ᶠ n in atTop, ‖u n‖ₑ < (R : ℝ≥0∞) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hLR
  have hw_scaled : ∀ v : orliczClosure E (nComplement Φ) μ,
      Tendsto (fun n ↦ ∫ x, ⟪((R : ℝ)⁻¹ • u n) x, v.val x⟫ ∂μ) atTop
        (𝓝 (∫ x, ⟪((R : ℝ)⁻¹ • u₀) x, v.val x⟫ ∂μ)) := fun v ↦ by
    simpa only [show ∀ w : OrliczSpace E Φ μ, (R : ℝ)⁻¹ * ∫ x, ⟪w x, v.val x⟫ ∂μ =
        ∫ x, ⟪((R : ℝ)⁻¹ • w) x, v.val x⟫ ∂μ from fun w ↦ by
      rw [← integral_const_mul]
      exact integral_congr_ae ((OrliczSpace.coeFn_smul (R : ℝ)⁻¹ w).mono fun x hx ↦ by
        change (R : ℝ)⁻¹ * ⟪w x, v.val x⟫ = ⟪((R : ℝ)⁻¹ • w) x, v.val x⟫
        rw [hx, Pi.smul_apply, real_inner_smul_left])] using (hw v).const_mul (R : ℝ)⁻¹
  have hmod_le : orliczModular (toYoungFunction Φ) (((R : ℝ)⁻¹ • u₀ : OrliczSpace E Φ μ)) μ ≤ 1 :=
    (OrliczSpace.orliczModular_le_liminf_of_weakStar hw_scaled).trans
      (liminf_le_of_frequently_le' (hfreq.mono fun n hn ↦ (hscale (u n)).2 hn.le))
  simpa [R, ENNReal.coe_add, ENNReal.coe_toNNReal htop.ne] using (hscale u₀).1 hmod_le

/-- **Weak-star Luxemburg norm lower semicontinuity** (real-valued, for norm-bounded sequences). -/
theorem OrliczSpace.norm_le_liminf_of_weakStar [InnerProductSpace ℝ E] {μ : Measure α}
    [SigmaFinite μ] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    {u : ℕ → OrliczSpace E Φ μ} {u₀ : OrliczSpace E Φ μ}
    (hw : ∀ v : orliczClosure E (nComplement Φ) μ,
      Tendsto (fun n ↦ ∫ x, ⟪u n x, v.val x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪u₀ x, v.val x⟫ ∂μ)))
    {R : ℝ} (hR : ∀ n, ‖u n‖ ≤ R) :
    ‖u₀‖ ≤ liminf (fun n ↦ ‖u n‖) atTop := by
  have he := OrliczSpace.enorm_le_liminf_of_weakStar hw
  simp_rw [← ofReal_norm] at he
  exact real_le_liminf_of_ofReal_le_liminf (fun n ↦ norm_nonneg (u n)) hR he

/-- **de la Vallée-Poussin convergence upgrade in Orlicz norm** (from convergence in measure). -/
theorem tendsto_luxemburgNorm_of_tendstoInMeasure_of_valleePoussin {Φ Ψ : ℝ → ℝ} {μ : Measure α}
    [IsFiniteMeasure μ] (hΦ : IsNFunction Φ) (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    {u : ℕ → α → E} {u₀ : α → E} (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu₀ : AEStronglyMeasurable u₀ μ) (hmeas : TendstoInMeasure μ u atTop u₀)
    (hΨ_meas : Measurable Ψ) (hΨ_nn : ∀ t ≥ 0, 0 ≤ Ψ t) (hΨ_pos : ∀ᶠ t in atTop, 0 < Ψ t)
    (hΨ_dom : Tendsto (fun t ↦ Φ t / Ψ t) atTop (𝓝 0)) {C : ℝ} (hC_nn : 0 ≤ C)
    (hC_u : ∀ n, ∫⁻ x, ENNReal.ofReal (Ψ ‖u n x‖) ∂μ ≤ ENNReal.ofReal C)
    (hC_u0 : ∫⁻ x, ENNReal.ofReal (Ψ ‖u₀ x‖) ∂μ ≤ ENNReal.ofReal C) :
    Tendsto (fun n ↦ luxemburgNorm Φ (u n - u₀) μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let c : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩; have hc : 0 < c := half_pos hε
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.2 hc
  obtain ⟨K, hK_pos, hK⟩ := (satisfiesDelta2_toYoungFunction_iff hΦ).1 hΔ2
  obtain ⟨m, hm⟩ := exists_nat_ge (2 / (c : ℝ))
  have h2m : 2 / (c : ℝ) ≤ (2 : ℝ) ^ m :=
    hm.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m)))
  have hpow : ∀ (k : ℕ) (t : ℝ), Φ ((2 : ℝ) ^ k * t) ≤ K ^ k * Φ t := fun k ↦ by
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t; rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      exact (hK _).trans (mul_le_mul_of_nonneg_left (ih t) hK_pos.le)
  let Kc : ℝ := K ^ m; have hKc_pos : 0 < Kc := pow_pos hK_pos m
  have hΦ_mono : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → s ≤ t → Φ s ≤ Φ t :=
    fun hs ht hst ↦ hΦ.strictMonoOn_Ici.monotoneOn hs ht hst
  have hsub_bound : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Φ ((a + b) / (c : ℝ)) ≤ Kc * (Φ a + Φ b) := by
    intro a b ha hb
    have hconv := hΦ.convexOn.2 (mem_univ (2 / (c : ℝ) * a)) (mem_univ (2 / (c : ℝ) * b))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, show (1 / 2 : ℝ) * (2 / (c : ℝ) * a) +
        (1 / 2 : ℝ) * (2 / (c : ℝ) * b) = (a + b) / (c : ℝ) by ring] at hconv
    have ha_le := (hΦ_mono (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right h2m ha)).trans (hpow m a)
    have hb_le := (hΦ_mono (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right h2m hb)).trans (hpow m b)
    linarith [mul_nonneg hKc_pos.le (hΦ.nonneg a), mul_nonneg hKc_pos.le (hΦ.nonneg b)]
  let μu : ℝ := (μ univ).toReal
  have ht_δ : Tendsto (fun δ : ℝ ↦ Φ (δ / (c : ℝ)) * μu) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ ↦ Φ (δ / (c : ℝ)) * μu) :=
      (hΦ.continuous.comp (continuous_id.div_const (c : ℝ))).mul continuous_const
    simpa [hΦ.map_zero] using hcont.tendsto 0
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 ht_δ (1 / 4) (by norm_num))
  let δ : ℝ := δ₀ / 2; have hδ : 0 < δ := half_pos hδ₀
  have hδ_le : Φ (δ / (c : ℝ)) * μu ≤ 1 / 4 := by
    have h1 := hball (y := δ₀ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀)]; linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hΦ.nonneg _) ENNReal.toReal_nonneg)]
      at h1
    exact h1.le
  let ε₀ : ℝ := (1 / 4) / (4 * Kc * (C + 1)); have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((hΨ_dom.eventually (Metric.ball_mem_nhds 0 hε₀_pos)).and hΨ_pos)
  let M : ℝ := max M₀ 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bound : ∀ t ≥ M, Φ t ≤ ε₀ * Ψ t := fun t ht ↦ by
    obtain ⟨h1, hpos⟩ := hM₀ t ((le_max_left M₀ 1).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hΦ.nonneg t) hpos.le)] at h1
    exact (div_le_iff₀ hpos).1 h1.le
  let B : ℝ := Φ (2 * M / (c : ℝ)); have hB_pos : 0 < B := hΦ.pos_of_ne_zero (by positivity)
  have hμ_small : ∀ᶠ n in atTop, μ {x | δ ≤ ‖u n x - u₀ x‖} ≤ ENNReal.ofReal ((1 / 4) / B) := by
    filter_upwards [(hmeas (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < (1 / 4) / B)))] with n hn
    exact (measure_mono fun x hx ↦ by
      rw [Set.mem_ofPred_eq, edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal hx).trans
      hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hμ_small
  refine ⟨N, fun n hn ↦ ?_⟩
  let S : Set α := {x | δ ≤ ‖u n x - u₀ x‖}
  have hpt : ∀ x, toYoungFunction Φ (‖u n x - u₀ x‖₊ / c) ≤
      ENNReal.ofReal (Φ (δ / (c : ℝ))) + S.indicator (fun _ ↦ ENNReal.ofReal B) x +
      ENNReal.ofReal (2 * Kc * ε₀) * (ENNReal.ofReal (Ψ ‖u n x‖) + ENNReal.ofReal (Ψ ‖u₀ x‖)) := by
    intro x; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]
    by_cases hδx : ‖u n x - u₀ x‖ ≤ δ
    · exact (ENNReal.ofReal_le_ofReal (hΦ_mono (by positivity) (by positivity)
        (div_le_div_of_nonneg_right hδx hc_pos.le))).trans (le_add_right (le_add_right le_rfl))
    · push Not at hδx
      by_cases hMx : ‖u n x‖ ≤ M ∧ ‖u₀ x‖ ≤ M
      · have hleB : ENNReal.ofReal (Φ (‖u n x - u₀ x‖ / (c : ℝ))) ≤
            S.indicator (fun _ ↦ ENNReal.ofReal B) x := by
          rw [indicator_of_mem (show x ∈ S from hδx.le)]
          exact ENNReal.ofReal_le_ofReal (hΦ_mono (by positivity) (by positivity)
            (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hMx.1, hMx.2]))
              hc_pos.le))
        exact hleB.trans (le_add_right (le_add_left le_rfl))
      · refine le_trans ?_ (le_add_left le_rfl)
        rw [← ENNReal.ofReal_add (hΨ_nn _ (norm_nonneg _)) (hΨ_nn _ (norm_nonneg _)),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        let t : ℝ := max ‖u n x‖ ‖u₀ x‖
        have htM : M ≤ t := by
          by_contra hlt; push Not at hlt
          exact hMx ⟨(le_max_left _ _).trans hlt.le, (le_max_right _ _).trans hlt.le⟩
        have hsum_le : Φ ‖u n x‖ + Φ ‖u₀ x‖ ≤ 2 * Φ t := by
          have h1 : Φ ‖u n x‖ ≤ Φ t := hΦ_mono (norm_nonneg _)
            ((norm_nonneg (u n x)).trans (le_max_left ‖u n x‖ ‖u₀ x‖)) (le_max_left ‖u n x‖ ‖u₀ x‖)
          have h2 : Φ ‖u₀ x‖ ≤ Φ t := hΦ_mono (norm_nonneg _)
            ((norm_nonneg (u₀ x)).trans (le_max_right ‖u n x‖ ‖u₀ x‖)) (le_max_right ‖u n x‖ ‖u₀ x‖)
          linarith
        have hΨt : Ψ t ≤ Ψ ‖u n x‖ + Ψ ‖u₀ x‖ := by
          rcases le_total ‖u n x‖ ‖u₀ x‖ with hle | hle
          · rw [show t = ‖u₀ x‖ from max_eq_right hle]; linarith [hΨ_nn ‖u n x‖ (norm_nonneg _)]
          · rw [show t = ‖u n x‖ from max_eq_left hle]; linarith [hΨ_nn ‖u₀ x‖ (norm_nonneg _)]
        calc Φ (‖u n x - u₀ x‖ / (c : ℝ))
            ≤ Kc * (Φ ‖u n x‖ + Φ ‖u₀ x‖) :=
              (hΦ_mono (by positivity) (by positivity)
                (div_le_div_of_nonneg_right (norm_sub_le _ _) hc_pos.le)).trans
                (hsub_bound ‖u n x‖ ‖u₀ x‖ (norm_nonneg _) (norm_nonneg _))
          _ ≤ Kc * (2 * (ε₀ * Ψ t)) := mul_le_mul_of_nonneg_left
              (hsum_le.trans (mul_le_mul_of_nonneg_left (hM_bound t htM) zero_le_two)) hKc_pos.le
          _ ≤ 2 * Kc * ε₀ * (Ψ ‖u n x‖ + Ψ ‖u₀ x‖) := by
              rw [show Kc * (2 * (ε₀ * Ψ t)) = 2 * Kc * ε₀ * Ψ t by ring]
              exact mul_le_mul_of_nonneg_left hΨt (by positivity)
  have hS_nm : NullMeasurableSet S μ :=
    nullMeasurableSet_le aemeasurable_const (((hu n).sub hu₀).norm.aemeasurable)
  have hΨu_am : AEMeasurable (fun x ↦ ENNReal.ofReal (Ψ ‖u n x‖)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hΨ_meas.comp_aemeasurable (hu n).norm.aemeasurable)
  have hΨ0_am : AEMeasurable (fun x ↦ ENNReal.ofReal (Ψ ‖u₀ x‖)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hΨ_meas.comp_aemeasurable hu₀.norm.aemeasurable)
  have hind_am : AEMeasurable (S.indicator fun _ : α ↦ ENNReal.ofReal B) μ :=
    aemeasurable_const.indicator₀ hS_nm
  have hdiff_le : ∫⁻ x, toYoungFunction Φ (‖u n x - u₀ x‖₊ / c) ∂μ ≤ 1 := by
    calc ∫⁻ x, toYoungFunction Φ (‖u n x - u₀ x‖₊ / c) ∂μ
        ≤ (∫⁻ _ : α, ENNReal.ofReal (Φ (δ / (c : ℝ))) ∂μ +
            ∫⁻ x, S.indicator (fun _ ↦ ENNReal.ofReal B) x ∂μ) +
          ENNReal.ofReal (2 * Kc * ε₀) *
            (∫⁻ x, ENNReal.ofReal (Ψ ‖u n x‖) ∂μ + ∫⁻ x, ENNReal.ofReal (Ψ ‖u₀ x‖) ∂μ) := by
          refine (lintegral_mono hpt).trans_eq ?_
          have h12_am : AEMeasurable
              (fun a ↦ ENNReal.ofReal (Φ (δ / (c : ℝ))) + S.indicator (fun _ ↦ ENNReal.ofReal B) a)
              μ := aemeasurable_const.add hind_am
          have h34_am : AEMeasurable
              (fun a ↦ ENNReal.ofReal (Ψ ‖u n a‖) + ENNReal.ofReal (Ψ ‖u₀ a‖)) μ :=
            hΨu_am.add hΨ0_am
          rw [lintegral_add_left' h12_am, lintegral_add_left' aemeasurable_const,
            lintegral_const_mul'' _ h34_am, lintegral_add_left' hΨu_am]
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μ univ),
              ← ENNReal.ofReal_mul (hΦ.nonneg _)]
            exact ENNReal.ofReal_le_ofReal hδ_le
          · rw [lintegral_indicator₀ hS_nm, setLIntegral_const]
            exact (mul_le_mul_of_nonneg_left (hN n hn) zero_le).trans_eq (by
              rw [← ENNReal.ofReal_mul hB_pos.le, mul_div_cancel₀ _ hB_pos.ne'])
          · refine (mul_le_mul_of_nonneg_left (add_le_add (hC_u n) hC_u0) zero_le).trans ?_
            rw [← ENNReal.ofReal_add hC_nn hC_nn, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have heq : 2 * Kc * ε₀ * (C + C) = (1 / 4) * (C / (C + 1)) := by
              dsimp [ε₀]; field_simp; ring
            rw [heq]; have : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith); linarith
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hle_c := (eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction ((hu n).sub hu₀) hc).2 hdiff_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (luxemburgNorm_nonneg _ _ _), luxemburgNorm_def]
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle_c).trans_lt (half_lt_self hε)

/-- **de la Vallée-Poussin convergence upgrade in Orlicz norm** (from a.e. convergence). -/
theorem tendsto_luxemburgNorm_of_ae_tendsto_of_valleePoussin {Φ Ψ : ℝ → ℝ} {μ : Measure α}
    [IsFiniteMeasure μ] (hΦ : IsNFunction Φ) (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    {u : ℕ → α → E} {u₀ : α → E} (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)))
    (hΨ_cont : Continuous Ψ) (hΨ_nn : ∀ t ≥ 0, 0 ≤ Ψ t) (hΨ_pos : ∀ᶠ t in atTop, 0 < Ψ t)
    (hΨ_dom : Tendsto (fun t ↦ Φ t / Ψ t) atTop (𝓝 0))
    (hΨ_int : ∀ n, Integrable (fun x ↦ Ψ ‖u n x‖) μ) {C : ℝ} (hC_nn : 0 ≤ C)
    (hC : ∀ n, ∫ x, Ψ ‖u n x‖ ∂μ ≤ C) :
    Tendsto (fun n ↦ luxemburgNorm Φ (u n - u₀) μ) atTop (𝓝 0) := by
  have hu₀ : AEStronglyMeasurable u₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hu hae
  have hC_u : ∀ n, ∫⁻ x, ENNReal.ofReal (Ψ ‖u n x‖) ∂μ ≤ ENNReal.ofReal C := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hΨ_int n)
      (Eventually.of_forall fun _ ↦ hΨ_nn _ (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hC_u0 : ∫⁻ x, ENNReal.ofReal (Ψ ‖u₀ x‖) ∂μ ≤ ENNReal.ofReal C := by
    have hlim : ∀ᵐ x ∂μ, ENNReal.ofReal (Ψ ‖u₀ x‖) =
        liminf (fun n ↦ ENNReal.ofReal (Ψ ‖u n x‖)) atTop := by
      filter_upwards [hae] with x hx
      exact (((ENNReal.continuous_ofReal.comp hΨ_cont).tendsto ‖u₀ x‖).comp hx.norm).liminf_eq.symm
    rw [lintegral_congr_ae hlim]
    exact (lintegral_liminf_le' fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (hΨ_cont.measurable.comp_aemeasurable (hu n).norm.aemeasurable)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hC_u).frequently)
  exact tendsto_luxemburgNorm_of_tendstoInMeasure_of_valleePoussin hΦ hΔ2 hu hu₀
    (tendstoInMeasure_of_tendsto_ae hu hae) hΨ_cont.measurable hΨ_nn hΨ_pos hΨ_dom hC_nn hC_u hC_u0

end LowerSemicontinuityAndValleePoussin

end MeasureTheory
