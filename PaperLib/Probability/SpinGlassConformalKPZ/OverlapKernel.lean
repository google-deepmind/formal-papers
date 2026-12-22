module

public import PaperLib.Probability.StatisticalMechanics.ReplicaOverlap.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Joint.Representation
import TauCeti.Probability.ProductMeasure

/-!
# Cell-Noise Elimination for Exchangeable PSD Overlap Arrays

Pure-proof under standard Lean axioms that the off-diagonal entries of any exchangeable replica
overlap law
`μ : ProbabilityMeasure OverlapArray` (`IsReplicaOverlapLaw μ`) admit a symmetric kernel
representation `r : I → I → I → ℝ` without cell noise:

1. Apply the TauCeti Aldous–Hoover representation theorem
   (`TauCeti.Probability.JointlyExchangeable.exists_map_jointArray_eq`) to represent `μ` by a
   measurable coding `F : I × I × I × I → Set.Icc (-1 : ℝ) 1`.
2. Average out the cell noise `g (u, x, y) = ∫ z, (F (u, x, y, z) : ℝ) ∂volume` and test the PSD
   form on `c = (1, -w₁, ..., -w_N)` where `w_i = F(...) - g(...)`. Integrating out `cell s(0, i)`
   kills all cross terms `i ≠ j`, giving `0 ≤ 1 - N * σ²` for all `N`, hence `σ² = 0`.
3. Symmetrize `r u x y = (g (u, x, y) + g (u, y, x)) / 2` to obtain an everywhere-symmetric
   measurable kernel `r : I → I → I → ℝ` valued in `[-1, 1]` representing all finite-dimensional
   off-diagonal events of `μ` under `(volume : Measure I).prod (Measure.pi fun _ : Fin m ↦ volume)`.

## Main declarations

* `ProbabilityTheory.exists_symmetric_overlapKernel`
-/

public section

open MeasureTheory Set unitInterval
open TauCeti.Probability.AldousHoover

namespace ProbabilityTheory

private lemma map_noiseMeasure_pair_pi {β : Type*} [Fintype β]
    (q : NoiseIndex Unit (Sym2 ℕ)) (e : β → NoiseIndex Unit (Sym2 ℕ))
    (he : Function.Injective e) (hq : ∀ b, e b ≠ q) :
    (noiseMeasure Unit (Sym2 ℕ)).map (fun ω ↦ (ω q, fun b : β ↦ ω (e b))) =
      (volume : Measure I).prod (Measure.pi fun _ : β ↦ (volume : Measure I)) := by
  let f : Option β → NoiseIndex Unit (Sym2 ℕ)
    | none => q
    | some b => e b
  have hf : Function.Injective f := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact ((hq b) h.symm).elim
    · exact ((hq a) h).elim
    · exact congrArg some (he h)
  let split : (Option β → I) → I × (β → I) := fun y ↦ (y none, fun b ↦ y (some b))
  have hsplit : Measurable split :=
    (measurable_pi_apply none).prodMk (Measurable.of_eval fun b ↦ measurable_pi_apply (some b))
  have hpull : Measurable (fun (ω : NoiseIndex Unit (Sym2 ℕ) → I) (o : Option β) ↦ ω (f o)) :=
    Measurable.of_eval fun o ↦ measurable_pi_apply (f o)
  have hcomp : (fun ω : NoiseIndex Unit (Sym2 ℕ) → I ↦ (ω q, fun b : β ↦ ω (e b))) =
      split ∘ (fun ω o ↦ ω (f o)) := by
    funext ω; rfl
  rw [hcomp, ← Measure.map_map hsplit hpull, noiseMeasure_def,
    Measure.map_infinitePi_infinitePi_of_inj hf,
    TauCeti.MeasureTheory.Measure.infinitePi_map_none_some
      (fun _ : Option β ↦ (volume : Measure I)),
    Measure.infinitePi_eq_pi]

private def idx3 (i j : ℕ) : Fin 3 → NoiseIndex Unit (Sym2 ℕ) :=
  ![NoiseIndex.global, NoiseIndex.vertex () i, NoiseIndex.vertex () j]

private lemma idx3_injective (i j : ℕ) (hij : i ≠ j) : Function.Injective (idx3 i j) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [idx3]

private lemma idx3_ne_cell (i j : ℕ) (b : Fin 3) : idx3 i j b ≠ NoiseIndex.cell s(i, j) := by
  fin_cases b <;> simp [idx3]

private def idx6 (i j : ℕ) : Fin 6 → NoiseIndex Unit (Sym2 ℕ) :=
  ![NoiseIndex.global, NoiseIndex.vertex () 0, NoiseIndex.vertex () i,
    NoiseIndex.vertex () j, NoiseIndex.cell s(0, j), NoiseIndex.cell s(i, j)]

private lemma idx6_injective (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) :
    Function.Injective (idx6 i j) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [idx6]; omega

private lemma idx6_ne_cell (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) (b : Fin 6) :
    idx6 i j b ≠ NoiseIndex.cell s(0, i) := by
  fin_cases b <;> simp [idx6] <;> omega

private lemma integral_prod_zero_left {β : Type*} [MeasurableSpace β]
    {μ : Measure β} [IsProbabilityMeasure μ]
    {D : I × β → ℝ} {H : β → ℝ}
    (hD_meas : Measurable D) (hH_meas : Measurable H)
    {MD MH : ℝ} (hMD : 0 ≤ MD) (hD_bdd : ∀ z y, |D (z, y)| ≤ MD) (hH_bdd : ∀ y, |H y| ≤ MH)
    (hD_zero : ∀ y, ∫ z : I, D (z, y) ∂(volume : Measure I) = 0) :
    ∫ p : I × β, D p * H p.2 ∂((volume : Measure I).prod μ) = 0 := by
  have hint : Integrable (fun p : I × β ↦ D p * H p.2) ((volume : Measure I).prod μ) := by
    refine Integrable.of_bound
      (hD_meas.mul (hH_meas.comp measurable_snd)).aestronglyMeasurable
      (MD * max MH 0) (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hD_bdd p.1 p.2) ((hH_bdd p.2).trans (le_max_left _ _))
      (abs_nonneg _) hMD
  rw [integral_prod_symm _ hint]
  have hinner : ∀ y : β, ∫ z : I, D (z, y) * H y ∂(volume : Measure I) = 0 := fun y ↦ by
    rw [integral_mul_const, hD_zero y, zero_mul]
  simp_rw [hinner, integral_zero]

private noncomputable def cellMean (F : I × I × I × I → Set.Icc (-1 : ℝ) 1)
    (p : I × I × I) : ℝ :=
  ∫ z : I, (F (p.1, p.2.1, p.2.2, z) : ℝ) ∂(volume : Measure I)

private lemma measurable_cellMean {F : I × I × I × I → Set.Icc (-1 : ℝ) 1} (hF : Measurable F) :
    Measurable (cellMean F) := by
  have hpair : Measurable (fun q : (I × I × I) × I ↦ (F (q.1.1, q.1.2.1, q.1.2.2, q.2) : ℝ)) :=
    continuous_subtypeVal.measurable.comp (hF.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))))
  exact (hpair.stronglyMeasurable.integral_prod_right').measurable

private lemma abs_cellMean_le_one (F : I × I × I × I → Set.Icc (-1 : ℝ) 1) (p : I × I × I) :
    |cellMean F p| ≤ 1 := by
  have h1 : ‖∫ z : I, (F (p.1, p.2.1, p.2.2, z) : ℝ) ∂(volume : Measure I)‖ ≤
      ∫ _z : I, (1 : ℝ) ∂(volume : Measure I) := by
    refine norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (F (p.1, p.2.1, p.2.2, z)).property
  rw [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at h1
  exact h1

private noncomputable def cellDev (F : I × I × I × I → Set.Icc (-1 : ℝ) 1)
    (u x y z : I) : ℝ :=
  (F (u, x, y, z) : ℝ) - cellMean F (u, x, y)

private lemma abs_cellDev_le_two (F : I × I × I × I → Set.Icc (-1 : ℝ) 1) (u x y z : I) :
    |cellDev F u x y z| ≤ 2 := by
  have h1 : |(F (u, x, y, z) : ℝ)| ≤ 1 := abs_le.mpr (F (u, x, y, z)).property
  have h2 : |cellMean F (u, x, y)| ≤ 1 := abs_cellMean_le_one F (u, x, y)
  have h3 := abs_sub (F (u, x, y, z) : ℝ) (cellMean F (u, x, y))
  dsimp only [cellDev]
  linarith [h3]

private lemma integral_cellDev_eq_zero {F : I × I × I × I → Set.Icc (-1 : ℝ) 1}
    (hF : Measurable F) (u x y : I) :
    ∫ z : I, cellDev F u x y z ∂(volume : Measure I) = 0 := by
  have hslice : Measurable (fun z : I ↦ (F (u, x, y, z) : ℝ)) :=
    continuous_subtypeVal.measurable.comp (hF.comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  have hint : Integrable (fun z : I ↦ (F (u, x, y, z) : ℝ)) (volume : Measure I) :=
    Integrable.of_bound hslice.aestronglyMeasurable 1
      (.of_forall fun z ↦ abs_le.mpr (F (u, x, y, z)).property)
  change ∫ z : I, ((F (u, x, y, z) : ℝ) - cellMean F (u, x, y)) ∂(volume : Measure I) = 0
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  exact sub_self _

private lemma measurable_cellDev_pair {β : Type*} [MeasurableSpace β]
    {F : I × I × I × I → Set.Icc (-1 : ℝ) 1} (hF : Measurable F)
    {a b c : β → I} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun p : I × β ↦ cellDev F (a p.2) (b p.2) (c p.2) p.1) := by
  have h1 : Measurable (fun p : I × β ↦ (F (a p.2, b p.2, c p.2, p.1) : ℝ)) :=
    continuous_subtypeVal.measurable.comp (hF.comp
      ((ha.comp measurable_snd).prodMk ((hb.comp measurable_snd).prodMk
        ((hc.comp measurable_snd).prodMk measurable_fst))))
  have h2 : Measurable (fun p : I × β ↦ cellMean F (a p.2, b p.2, c p.2)) :=
    (measurable_cellMean hF).comp
      ((ha.comp measurable_snd).prodMk ((hb.comp measurable_snd).prodMk (hc.comp measurable_snd)))
  exact h1.sub h2

private lemma psd_cell_quad_expand {N : ℕ} {Q : OverlapArray} (hQ : Q ∈ psdOverlapCone)
    (w : Fin N → ℝ) :
    0 ≤ 1 - 2 * (∑ i : Fin N, w i * overlapCoord 0 (i.val + 1) Q) +
      (∑ i : Fin N, w i ^ 2) +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        w i * w j * overlapCoord (i.val + 1) (j.val + 1) Q := by
  obtain ⟨hsym, hpsd⟩ := mem_psdOverlapCone_iff.mp hQ
  let c : Fin (N + 1) → ℝ := Fin.cons 1 (fun i : Fin N ↦ -w i)
  have h0 : 0 ≤ ∑ a : Fin (N + 1), ∑ b : Fin (N + 1), c a * c b * overlapCoord a b Q :=
    hpsd (N + 1) c
  rw [Fin.sum_univ_succ] at h0
  simp_rw [Fin.sum_univ_succ] at h0
  have h00 : c 0 * c 0 * overlapCoord 0 0 Q ≤ 1 := by
    simp only [c, Fin.cons_zero, one_mul, overlapCoord_apply]
    exact (Q (0, 0)).property.2
  have h0j : ∑ j : Fin N, c 0 * c j.succ * overlapCoord 0 (j.val + 1) Q =
      -∑ j : Fin N, w j * overlapCoord 0 (j.val + 1) Q := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [c]
  have hi0 : ∑ i : Fin N, c i.succ * c 0 * overlapCoord (i.val + 1) 0 Q =
      -∑ i : Fin N, w i * overlapCoord 0 (i.val + 1) Q := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : overlapCoord (i.val + 1) 0 Q = overlapCoord 0 (i.val + 1) Q := by
      simp only [overlapCoord_apply, hsym (i.val + 1) 0]
    rw [hs]
    simp [c]
  have hij : ∑ i : Fin N, ∑ j : Fin N,
        c i.succ * c j.succ * overlapCoord (i.val + 1) (j.val + 1) Q ≤
      (∑ i : Fin N, w i ^ 2) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          w i * w j * overlapCoord (i.val + 1) (j.val + 1) Q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by simp [c]))
    have h1 : overlapCoord (i.val + 1) (i.val + 1) Q ≤ 1 := by
      rw [overlapCoord_apply]
      exact (Q (i.val + 1, i.val + 1)).property.2
    have hdiag : c i.succ * c i.succ * overlapCoord (i.val + 1) (i.val + 1) Q =
        w i ^ 2 * overlapCoord (i.val + 1) (i.val + 1) Q := by
      simp [c, sq]
    rw [hdiag]
    nlinarith [sq_nonneg (w i)]
  rw [Finset.sum_add_distrib] at h0
  simp only [Fin.val_zero, Fin.val_succ] at h0
  rw [h0j, hi0] at h0
  linarith

private lemma cellDev_ae_zero_of_psd {F : I × I × I × I → Set.Icc (-1 : ℝ) 1} (hF : Measurable F)
    (hν_psd : ∀ᵐ ω ∂(noiseMeasure Unit (Sym2 ℕ)), (fun p ↦ jointArray F p ω) ∈ psdOverlapCone) :
    ∀ᵐ p ∂((volume : Measure I).prod (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I))),
      cellDev F (p.2 0) (p.2 1) (p.2 2) p.1 = 0 := by
  let ν : Measure (NoiseIndex Unit (Sym2 ℕ) → I) := noiseMeasure Unit (Sym2 ℕ)
  let J : (NoiseIndex Unit (Sym2 ℕ) → I) → OverlapArray := fun ω p ↦ jointArray F p ω
  have hJ : Measurable J := measurable_jointArray F hF
  let μ3 : Measure (Fin 3 → I) := Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)
  have hd_meas3 : Measurable (fun p : I × (Fin 3 → I) ↦ cellDev F (p.2 0) (p.2 1) (p.2 2) p.1) :=
    measurable_cellDev_pair hF
      (a := fun y : Fin 3 → I ↦ y 0) (b := fun y : Fin 3 → I ↦ y 1)
      (c := fun y : Fin 3 → I ↦ y 2)
      (measurable_pi_apply (0 : Fin 3)) (measurable_pi_apply (1 : Fin 3))
      (measurable_pi_apply (2 : Fin 3))
  let σ2 : ℝ := ∫ p : I × (Fin 3 → I),
    (cellDev F (p.2 0) (p.2 1) (p.2 2) p.1) ^ 2 ∂((volume : Measure I).prod μ3)
  have hσ2_nonneg : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hσ2_bound : ∀ N : ℕ, (N : ℝ) * σ2 ≤ 1 := by
    intro N
    let w : Fin N → (NoiseIndex Unit (Sym2 ℕ) → I) → ℝ := fun i ω ↦
      cellDev F (ω .global) (ω (.vertex () 0)) (ω (.vertex () (i.val + 1)))
        (ω (.cell s(0, i.val + 1)))
    let φ3 : Fin N → (NoiseIndex Unit (Sym2 ℕ) → I) → I × (Fin 3 → I) := fun i ω ↦
      (ω (.cell s(0, i.val + 1)), fun b : Fin 3 ↦ ω (idx3 0 (i.val + 1) b))
    have hφ3_meas : ∀ i : Fin N, Measurable (φ3 i) := fun i ↦
      (measurable_pi_apply _).prodMk (Measurable.of_eval fun b ↦ measurable_pi_apply _)
    have hφ3_map : ∀ i : Fin N, ν.map (φ3 i) = (volume : Measure I).prod μ3 := fun i ↦
      map_noiseMeasure_pair_pi (NoiseIndex.cell s(0, i.val + 1)) (idx3 0 (i.val + 1))
        (idx3_injective 0 (i.val + 1) (by omega)) (idx3_ne_cell 0 (i.val + 1))
    have hw_eq_φ : ∀ i ω, w i ω =
        cellDev F ((φ3 i ω).2 0) ((φ3 i ω).2 1) ((φ3 i ω).2 2) (φ3 i ω).1 := fun i ω ↦ by
      simp [w, φ3, idx3]
    have hw_meas : ∀ i : Fin N, Measurable (w i) := fun i ↦ by
      have heq : w i = (fun p : I × (Fin 3 → I) ↦ cellDev F (p.2 0) (p.2 1) (p.2 2) p.1) ∘ φ3 i :=
        funext (hw_eq_φ i)
      rw [heq]
      exact hd_meas3.comp (hφ3_meas i)
    have hsq_eq : ∀ i : Fin N, ∫ ω, (w i ω) ^ 2 ∂ν = σ2 := fun i ↦ by
      simp_rw [hw_eq_φ i]
      rw [← integral_map (hφ3_meas i).aemeasurable (hd_meas3.pow_const 2).aestronglyMeasurable,
        hφ3_map i]
    have hwg_zero : ∀ i : Fin N,
        ∫ ω, w i ω * cellMean F (ω .global, ω (.vertex () 0), ω (.vertex () (i.val + 1))) ∂ν =
          0 := by
      intro i
      let H : (Fin 3 → I) → ℝ := fun y ↦ cellMean F (y 0, y 1, y 2)
      have hH_meas : Measurable H := (measurable_cellMean hF).comp
        ((measurable_pi_apply (0 : Fin 3)).prodMk
          ((measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3))))
      have hpt : ∀ ω, w i ω * cellMean F (ω .global, ω (.vertex () 0),
            ω (.vertex () (i.val + 1))) =
          cellDev F ((φ3 i ω).2 0) ((φ3 i ω).2 1) ((φ3 i ω).2 2) (φ3 i ω).1 * H (φ3 i ω).2 :=
        fun ω ↦ by simp [w, φ3, idx3, H]
      simp_rw [hpt]
      have hm : Measurable (fun p : I × (Fin 3 → I) ↦
          cellDev F (p.2 0) (p.2 1) (p.2 2) p.1 * H p.2) :=
        hd_meas3.mul (hH_meas.comp measurable_snd)
      rw [← integral_map (hφ3_meas i).aemeasurable hm.aestronglyMeasurable, hφ3_map i]
      exact integral_prod_zero_left hd_meas3 hH_meas (by positivity)
        (fun z y ↦ abs_cellDev_le_two F _ _ _ z) (fun y ↦ abs_cellMean_le_one F _)
        (fun y ↦ integral_cellDev_eq_zero hF _ _ _)
    have hint_w2 : ∀ i : Fin N, Integrable (fun ω ↦ (w i ω) ^ 2) ν := fun i ↦
      Integrable.of_bound ((hw_meas i).pow_const 2).aestronglyMeasurable 4 (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        have h : |w i ω| ≤ 2 := abs_cellDev_le_two F _ _ _ _
        nlinarith [abs_nonneg (w i ω)])
    have hwQ_eq : ∀ i : Fin N, ∫ ω, w i ω * overlapCoord 0 (i.val + 1) (J ω) ∂ν = σ2 := by
      intro i
      have hpt : ∀ ω, w i ω * overlapCoord 0 (i.val + 1) (J ω) =
          (w i ω) ^ 2 +
            w i ω * cellMean F (ω .global, ω (.vertex () 0), ω (.vertex () (i.val + 1))) := by
        intro ω
        simp only [overlapCoord_apply, J, jointArray_apply, w, cellDev]
        ring
      have hg_m : Measurable (fun ω : NoiseIndex Unit (Sym2 ℕ) → I ↦
          cellMean F (ω .global, ω (.vertex () 0), ω (.vertex () (i.val + 1)))) :=
        (measurable_cellMean hF).comp ((measurable_pi_apply _).prodMk
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
      have hint2 : Integrable (fun ω ↦
          w i ω * cellMean F (ω .global, ω (.vertex () 0), ω (.vertex () (i.val + 1)))) ν :=
        Integrable.of_bound ((hw_meas i).mul hg_m).aestronglyMeasurable 2 (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (abs_cellDev_le_two F _ _ _ _) (abs_cellMean_le_one F _)
            (abs_nonneg _) (by positivity)).trans (by norm_num))
      simp_rw [hpt]
      rw [integral_add (hint_w2 i) hint2, hsq_eq i, hwg_zero i, add_zero]
    have hcross_zero : ∀ i j : Fin N, i ≠ j →
        ∫ ω, w i ω * w j ω * overlapCoord (i.val + 1) (j.val + 1) (J ω) ∂ν = 0 := by
      intro i j hij
      have hij_val : i.val + 1 ≠ j.val + 1 := fun h ↦ hij (Fin.ext (by omega))
      let φ6 : (NoiseIndex Unit (Sym2 ℕ) → I) → I × (Fin 6 → I) := fun ω ↦
        (ω (.cell s(0, i.val + 1)), fun b : Fin 6 ↦ ω (idx6 (i.val + 1) (j.val + 1) b))
      have hφ6_meas : Measurable φ6 :=
        (measurable_pi_apply _).prodMk (Measurable.of_eval fun b ↦ measurable_pi_apply _)
      have hφ6_map : ν.map φ6 =
          (volume : Measure I).prod (Measure.pi fun _ : Fin 6 ↦ (volume : Measure I)) :=
        map_noiseMeasure_pair_pi (NoiseIndex.cell s(0, i.val + 1)) (idx6 (i.val + 1) (j.val + 1))
          (idx6_injective (i.val + 1) (j.val + 1) (by omega) (by omega) hij_val)
          (idx6_ne_cell (i.val + 1) (j.val + 1) (by omega) (by omega) hij_val)
      have hd_meas6 : Measurable (fun p : I × (Fin 6 → I) ↦
          cellDev F (p.2 0) (p.2 1) (p.2 2) p.1) :=
        measurable_cellDev_pair hF
          (a := fun y : Fin 6 → I ↦ y 0) (b := fun y : Fin 6 → I ↦ y 1)
          (c := fun y : Fin 6 → I ↦ y 2)
          (measurable_pi_apply (0 : Fin 6)) (measurable_pi_apply (1 : Fin 6))
          (measurable_pi_apply (2 : Fin 6))
      let H : (Fin 6 → I) → ℝ := fun y ↦
        cellDev F (y 0) (y 1) (y 3) (y 4) * (F (y 0, y 2, y 3, y 5) : ℝ)
      have hH_meas : Measurable H := by
        have hm1 : Measurable (fun y : Fin 6 → I ↦ (F (y 0, y 1, y 3, y 4) : ℝ)) :=
          continuous_subtypeVal.measurable.comp (hF.comp ((measurable_pi_apply (0 : Fin 6)).prodMk
            ((measurable_pi_apply (1 : Fin 6)).prodMk
              ((measurable_pi_apply (3 : Fin 6)).prodMk (measurable_pi_apply (4 : Fin 6))))))
        have hm2 : Measurable (fun y : Fin 6 → I ↦ cellMean F (y 0, y 1, y 3)) :=
          (measurable_cellMean hF).comp ((measurable_pi_apply (0 : Fin 6)).prodMk
            ((measurable_pi_apply (1 : Fin 6)).prodMk (measurable_pi_apply (3 : Fin 6))))
        have hm3 : Measurable (fun y : Fin 6 → I ↦ (F (y 0, y 2, y 3, y 5) : ℝ)) :=
          continuous_subtypeVal.measurable.comp (hF.comp ((measurable_pi_apply (0 : Fin 6)).prodMk
            ((measurable_pi_apply (2 : Fin 6)).prodMk
              ((measurable_pi_apply (3 : Fin 6)).prodMk (measurable_pi_apply (5 : Fin 6))))))
        exact (hm1.sub hm2).mul hm3
      have hH_bdd : ∀ y : Fin 6 → I, |H y| ≤ 2 := fun y ↦ by
        rw [abs_mul]
        exact (mul_le_mul (abs_cellDev_le_two F _ _ _ _) (abs_le.mpr (F _).property)
          (abs_nonneg _) (by positivity)).trans (by norm_num)
      have hpt : ∀ ω, w i ω * w j ω * overlapCoord (i.val + 1) (j.val + 1) (J ω) =
          cellDev F ((φ6 ω).2 0) ((φ6 ω).2 1) ((φ6 ω).2 2) (φ6 ω).1 * H (φ6 ω).2 := fun ω ↦ by
        simp only [φ6, idx6, H, w, overlapCoord_apply, J, jointArray_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      simp_rw [hpt]
      have hm : Measurable (fun p : I × (Fin 6 → I) ↦
          cellDev F (p.2 0) (p.2 1) (p.2 2) p.1 * H p.2) :=
        hd_meas6.mul (hH_meas.comp measurable_snd)
      rw [← integral_map hφ6_meas.aemeasurable hm.aestronglyMeasurable, hφ6_map]
      exact integral_prod_zero_left hd_meas6 hH_meas (by positivity)
        (fun z y ↦ abs_cellDev_le_two F _ _ _ z) hH_bdd (fun y ↦ integral_cellDev_eq_zero hF _ _ _)
    let S1 : (NoiseIndex Unit (Sym2 ℕ) → I) → ℝ := fun ω ↦
      ∑ i : Fin N, w i ω * overlapCoord 0 (i.val + 1) (J ω)
    let S2 : (NoiseIndex Unit (Sym2 ℕ) → I) → ℝ := fun ω ↦ ∑ i : Fin N, (w i ω) ^ 2
    let S3 : (NoiseIndex Unit (Sym2 ℕ) → I) → ℝ := fun ω ↦
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        w i ω * w j ω * overlapCoord (i.val + 1) (j.val + 1) (J ω)
    have hint_wQ : ∀ i : Fin N, Integrable (fun ω ↦ w i ω * overlapCoord 0 (i.val + 1) (J ω)) ν :=
      fun i ↦ Integrable.of_bound
        ((hw_meas i).mul ((measurable_overlapCoord 0 (i.val + 1)).comp hJ)).aestronglyMeasurable
        2 (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, overlapCoord_apply]
          exact (mul_le_mul (abs_cellDev_le_two F _ _ _ _) (abs_le.mpr (J ω (0, i.val +
              1)).property)
            (abs_nonneg _) (by positivity)).trans (by norm_num))
    have hint_cross : ∀ i j : Fin N,
        Integrable (fun ω ↦ w i ω * w j ω * overlapCoord (i.val + 1) (j.val + 1) (J ω)) ν :=
      fun i j ↦ Integrable.of_bound
        (((hw_meas i).mul (hw_meas j)).mul
          ((measurable_overlapCoord (i.val + 1) (j.val + 1)).comp hJ)).aestronglyMeasurable
        4 (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, overlapCoord_apply]
          have hi : |w i ω| ≤ 2 := abs_cellDev_le_two F _ _ _ _
          have hj : |w j ω| ≤ 2 := abs_cellDev_le_two F _ _ _ _
          have hq : |(J ω (i.val + 1, j.val + 1) : ℝ)| ≤ 1 :=
            abs_le.mpr (J ω (i.val + 1, j.val + 1)).property
          have hmul : |w i ω| * |w j ω| ≤ 4 := by
            nlinarith [abs_nonneg (w i ω), abs_nonneg (w j ω)]
          exact (mul_le_mul hmul hq (abs_nonneg _) (by positivity)).trans (by norm_num))
    have hint_S1 : Integrable S1 ν := integrable_finsetSum Finset.univ fun i _ ↦ hint_wQ i
    have hint_S2 : Integrable S2 ν := integrable_finsetSum Finset.univ fun i _ ↦ hint_w2 i
    have hint_S3 : Integrable S3 ν := integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) fun j _ ↦ hint_cross i j
    have hval_S1 : ∫ ω, S1 ω ∂ν = (N : ℝ) * σ2 := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_wQ i]
      calc ∑ i : Fin N, ∫ ω, w i ω * overlapCoord 0 (i.val + 1) (J ω) ∂ν
          = ∑ _i : Fin N, σ2 := Finset.sum_congr rfl fun i _ ↦ hwQ_eq i
        _ = (N : ℝ) * σ2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
    have hval_S2 : ∫ ω, S2 ω ∂ν = (N : ℝ) * σ2 := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_w2 i]
      calc ∑ i : Fin N, ∫ ω, (w i ω) ^ 2 ∂ν
          = ∑ _i : Fin N, σ2 := Finset.sum_congr rfl fun i _ ↦ hsq_eq i
        _ = (N : ℝ) * σ2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
    have hval_S3 : ∫ ω, S3 ω ∂ν = 0 := by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum (Finset.univ.erase i) fun j _ ↦ hint_cross i j]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_finsetSum (Finset.univ.erase i) fun j _ ↦ hint_cross i j]
      exact Finset.sum_eq_zero fun j hj ↦ hcross_zero i j (Finset.ne_of_mem_erase hj).symm
    have hae_nonneg : ∀ᵐ ω ∂ν, 0 ≤ (1 - 2 * S1 ω) + S2 ω + S3 ω := by
      filter_upwards [hν_psd] with ω hω
      exact psd_cell_quad_expand hω (fun i ↦ w i ω)
    have hint_pos : 0 ≤ ∫ ω, ((1 - 2 * S1 ω) + S2 ω + S3 ω) ∂ν :=
      integral_nonneg_of_ae hae_nonneg
    have hstep1 : ∫ ω, ((1 - 2 * S1 ω) + S2 ω + S3 ω) ∂ν =
        (∫ ω, ((1 - 2 * S1 ω) + S2 ω) ∂ν) + ∫ ω, S3 ω ∂ν :=
      integral_add (((integrable_const (1 : ℝ)).sub (hint_S1.const_mul 2)).add hint_S2) hint_S3
    have hstep2 : ∫ ω, ((1 - 2 * S1 ω) + S2 ω) ∂ν =
        (∫ ω, (1 - 2 * S1 ω) ∂ν) + ∫ ω, S2 ω ∂ν :=
      integral_add ((integrable_const (1 : ℝ)).sub (hint_S1.const_mul 2)) hint_S2
    have hstep3 : ∫ ω, (1 - 2 * S1 ω) ∂ν = 1 - 2 * ∫ ω, S1 ω ∂ν := by
      rw [integral_sub (integrable_const (1 : ℝ)) (hint_S1.const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    rw [hstep1, hstep2, hstep3, hval_S1, hval_S2, hval_S3] at hint_pos
    linarith
  have hσ2_zero : σ2 = 0 := by
    by_contra hne
    have hpos : 0 < σ2 := lt_of_le_of_ne hσ2_nonneg (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / σ2)
    have h1 : 1 < (N : ℝ) * σ2 := by
      have h := mul_lt_mul_of_pos_right hN hpos
      rwa [div_mul_cancel₀ _ hpos.ne'] at h
    linarith [hσ2_bound N]
  have hint_sq : Integrable
      (fun p : I × (Fin 3 → I) ↦ (cellDev F (p.2 0) (p.2 1) (p.2 2) p.1) ^ 2)
      ((volume : Measure I).prod μ3) :=
    Integrable.of_bound (hd_meas3.pow_const 2).aestronglyMeasurable 4 (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      have h : |cellDev F (p.2 0) (p.2 1) (p.2 2) p.1| ≤ 2 := abs_cellDev_le_two F _ _ _ _
      nlinarith [abs_nonneg (cellDev F (p.2 0) (p.2 1) (p.2 2) p.1)])
  have hae_sq : ∀ᵐ p ∂((volume : Measure I).prod μ3),
      (cellDev F (p.2 0) (p.2 1) (p.2 2) p.1) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hσ2_zero
  filter_upwards [hae_sq] with p hp using sq_eq_zero_iff.mp hp

/-- **Symmetric Kernel Representation without Cell Noise**: for every exchangeable replica overlap
law `μ : ProbabilityMeasure OverlapArray`, there exists a measurable, everywhere-symmetric kernel
`r : I → I → I → ℝ` valued in `[-1, 1]` whose vertex-indexed evaluations `(r u (y i) (y j))_{i≠j}`
reproduce the `μ`-measure of every measurable off-diagonal event on `Fin m × Fin m`. -/
theorem exists_symmetric_overlapKernel (μ : ProbabilityMeasure OverlapArray)
    (hrep : IsReplicaOverlapLaw μ) :
    ∃ r : I → I → I → ℝ,
      Measurable (fun p : I × I × I ↦ r p.1 p.2.1 p.2.2) ∧
      (∀ u x y, r u x y = r u y x) ∧
      (∀ u x y, -1 ≤ r u x y ∧ r u x y ≤ 1) ∧
      ∀ (m : ℕ) (S : Set (Fin m × Fin m → ℝ)),
        MeasurableSet S →
        (∀ A B : Fin m × Fin m → ℝ,
          (∀ i j : Fin m, i ≠ j → A (i, j) = B (i, j)) → (A ∈ S ↔ B ∈ S)) →
        (μ : Measure OverlapArray)
            {Q | (fun p : Fin m × Fin m ↦ overlapCoord p.1 p.2 Q) ∈ S} =
          ((volume : Measure I).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure I)))
            {p | (fun q : Fin m × Fin m ↦ r p.1 (p.2 q.1) (p.2 q.2)) ∈ S} := by
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  obtain ⟨hexch, hpsd⟩ := isReplicaOverlapLaw_iff.mp hrep
  have hje := isWeaklyExchangeable_iff_jointlyExchangeable.mp hexch
  obtain ⟨F, hF, hmap⟩ := hje.exists_map_jointArray_eq
  let ν : Measure (NoiseIndex Unit (Sym2 ℕ) → I) := noiseMeasure Unit (Sym2 ℕ)
  let J : (NoiseIndex Unit (Sym2 ℕ) → I) → OverlapArray := fun ω p ↦ jointArray F p ω
  have hJ : Measurable J := measurable_jointArray F hF
  have hν_psd : ∀ᵐ ω ∂ν, J ω ∈ psdOverlapCone := by
    have h1 : ν (J ⁻¹' psdOverlapCone) = 1 := by
      rw [← Measure.map_apply hJ isClosed_psdOverlapCone.measurableSet, hmap]
      exact hpsd
    exact (mem_ae_iff_prob_eq_one (isClosed_psdOverlapCone.measurableSet.preimage hJ)).mpr h1
  have hd_ae_zero := cellDev_ae_zero_of_psd hF hν_psd
  let μ3 : Measure (Fin 3 → I) := Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)
  have hcoord_ae_g : ∀ i j : ℕ, i ≠ j →
      ∀ᵐ ω ∂ν, overlapCoord i j (J ω) =
        cellMean F (ω .global, ω (.vertex () i), ω (.vertex () j)) := by
    intro i j hij
    let φ : (NoiseIndex Unit (Sym2 ℕ) → I) → I × (Fin 3 → I) := fun ω ↦
      (ω (.cell s(i, j)), fun b : Fin 3 ↦ ω (idx3 i j b))
    have hφ : Measurable φ :=
      (measurable_pi_apply _).prodMk (Measurable.of_eval fun b ↦ measurable_pi_apply _)
    have hmp : MeasurePreserving φ ν ((volume : Measure I).prod μ3) :=
      ⟨hφ, map_noiseMeasure_pair_pi (NoiseIndex.cell s(i, j)) (idx3 i j)
        (idx3_injective i j hij) (idx3_ne_cell i j)⟩
    have hae_pull := hmp.quasiMeasurePreserving.ae hd_ae_zero
    filter_upwards [hae_pull] with ω hω
    have h0 : cellDev F (ω .global) (ω (.vertex () i)) (ω (.vertex () j)) (ω (.cell s(i, j))) =
        0 := by
      simpa only [φ, idx3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hω
    have hsub : (F (ω .global, ω (.vertex () i), ω (.vertex () j), ω (.cell s(i, j))) : ℝ) -
        cellMean F (ω .global, ω (.vertex () i), ω (.vertex () j)) = 0 := h0
    simp only [overlapCoord_apply, J, jointArray_apply]
    exact sub_eq_zero.mp hsub
  let r : I → I → I → ℝ := fun u x y ↦ (cellMean F (u, x, y) + cellMean F (u, y, x)) / 2
  have hr_meas : Measurable (fun p : I × I × I ↦ r p.1 p.2.1 p.2.2) := by
    have hswap : Measurable (fun p : I × I × I ↦ cellMean F (p.1, p.2.2, p.2.1)) :=
      (measurable_cellMean hF).comp (measurable_fst.prodMk
        ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
    exact ((measurable_cellMean hF).add hswap).div_const 2
  refine ⟨r, hr_meas, fun u x y ↦ by simp [r, add_comm], fun u x y ↦ ?_, ?_⟩
  · have h1 := abs_le.mp (abs_cellMean_le_one F (u, x, y))
    have h2 := abs_le.mp (abs_cellMean_le_one F (u, y, x))
    dsimp only [r]
    constructor <;> linarith
  · intro m S hS hoff
    have hcoord_ae_r : ∀ᵐ ω ∂ν, ∀ i j : Fin m, i ≠ j →
        overlapCoord i j (J ω) = r (ω .global) (ω (.vertex () i)) (ω (.vertex () j)) := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases hij : i = j
      · exact .of_forall fun _ h ↦ (h hij).elim
      · have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        filter_upwards [hν_psd, hcoord_ae_g i j hij_val, hcoord_ae_g j i hij_val.symm] with
            ω hω h1 h2 _
        have hsym := (mem_psdOverlapCone_iff.mp hω).1 (i : ℕ) (j : ℕ)
        have heq_coord : overlapCoord i j (J ω) = overlapCoord j i (J ω) := by
          simp only [overlapCoord_apply, hsym]
        change overlapCoord i j (J ω) =
          (cellMean F (ω .global, ω (.vertex () i), ω (.vertex () j)) +
            cellMean F (ω .global, ω (.vertex () j), ω (.vertex () i))) / 2
        linarith
    have hmeas_lhs : Measurable (fun Q : OverlapArray ↦
        fun p : Fin m × Fin m ↦ overlapCoord p.1 p.2 Q) :=
      Measurable.of_eval fun p ↦ measurable_overlapCoord p.1 p.2
    have hstep1 : μ0 {Q | (fun p : Fin m × Fin m ↦ overlapCoord p.1 p.2 Q) ∈ S} =
        ν {ω | (fun p : Fin m × Fin m ↦ overlapCoord p.1 p.2 (J ω)) ∈ S} := by
      dsimp only [μ0]
      rw [← hmap]
      exact Measure.map_apply hJ (hS.preimage hmeas_lhs)
    have hstep2 : ν {ω | (fun p : Fin m × Fin m ↦ overlapCoord p.1 p.2 (J ω)) ∈ S} =
        ν {ω | (fun q : Fin m × Fin m ↦
          r (ω .global) (ω (.vertex () q.1)) (ω (.vertex () q.2))) ∈ S} := by
      refine measure_congr ?_
      filter_upwards [hcoord_ae_r] with ω hω
      exact hoff _ _ hω
    let ψ : (NoiseIndex Unit (Sym2 ℕ) → I) → I × (Fin m → I) :=
      fun ω ↦ (ω .global, fun i : Fin m ↦ ω (.vertex () i.val))
    have hψ : Measurable ψ :=
      (measurable_pi_apply _).prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply _)
    have hmap_ψ : ν.map ψ =
        (volume : Measure I).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure I)) :=
      map_noiseMeasure_pair_pi NoiseIndex.global (fun i : Fin m ↦ NoiseIndex.vertex () i.val)
        (fun a b h ↦ Fin.ext (by injection h)) (fun _ h ↦ by cases h)
    have hr_mat : Measurable (fun p : I × (Fin m → I) ↦
        fun q : Fin m × Fin m ↦ r p.1 (p.2 q.1) (p.2 q.2)) := by
      refine Measurable.of_eval fun q ↦ ?_
      have harg : Measurable (fun p : I × (Fin m → I) ↦ (p.1, p.2 q.1, p.2 q.2)) :=
        measurable_fst.prodMk
          (((measurable_pi_apply q.1).comp measurable_snd).prodMk
            ((measurable_pi_apply q.2).comp measurable_snd))
      exact hr_meas.comp harg
    rw [hstep1, hstep2, ← hmap_ψ]
    exact (Measure.map_apply hψ (hS.preimage hr_mat)).symm

end ProbabilityTheory
