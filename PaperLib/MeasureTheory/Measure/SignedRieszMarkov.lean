module

public import PaperLib.MeasureTheory.Measure.RadonDecomposition
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Banach-Lattice Signed Measures and the Compact Signed Riesz–Markov–Kakutani Theorem

Equips finite signed measures on a measurable space `α` with their total-variation Banach-lattice
structure via the thin wrapper `MeasureTheory.RadonSignedMeasure α`, establishes the isometric and
order-preserving Riesz–Markov–Kakutani representation `StrongDual ℝ C(K, ℝ) ≃ₗᵢ[ℝ]
RadonSignedMeasure K` on every compact metric space `K`, and proves non-reflexivity of `C(K, ℝ)`,
`StrongDual ℝ C(K, ℝ)`, and `RadonSignedMeasure K` whenever `K` is infinite.

## Main declarations

- **Banach-lattice structure on signed measures**: `MeasureTheory.RadonSignedMeasure`,
  `MeasureTheory.RadonSignedMeasure.ofSignedMeasure`,
  `MeasureTheory.RadonSignedMeasure.toSignedMeasureEquiv`,
  `MeasureTheory.RadonSignedMeasure.ofMeasure`,
  `MeasureTheory.RadonSignedMeasure.dirac`,
  `MeasureTheory.RadonSignedMeasure.instNormedAddCommGroup`,
  `MeasureTheory.RadonSignedMeasure.instNormedSpace`,
  `MeasureTheory.RadonSignedMeasure.instCompleteSpace`,
  `MeasureTheory.RadonSignedMeasure.instLattice`,
  `MeasureTheory.RadonSignedMeasure.instHasSolidNorm`,
  `MeasureTheory.RadonSignedMeasure.abs_eq_totalVariation`.
- **Compact signed Riesz–Markov–Kakutani theorem**:
  `MeasureTheory.RadonSignedMeasure.toContinuousMapDual`,
  `MeasureTheory.signedRieszMarkovEquiv`,
  `MeasureTheory.signedRieszMarkovEquiv_apply_integral`,
  `MeasureTheory.signedRieszMarkovEquiv_nonneg_iff`,
  `MeasureTheory.signedRieszMarkovEquiv_symm_nonneg_iff`.
- **Non-reflexivity for infinite compact metric spaces and witnesses**:
  `MeasureTheory.not_surjective_inclusionInDoubleDual_continuousMap`,
  `MeasureTheory.not_surjective_inclusionInDoubleDual_dual_continuousMap`,
  `MeasureTheory.not_surjective_inclusionInDoubleDual_radonSignedMeasure`,
  `MeasureTheory.not_surjective_inclusionInDoubleDual_radonSignedMeasure_unitInterval`,
  `MeasureTheory.surjective_inclusionInDoubleDual_radonSignedMeasure_twoPoint`.

## References

* R. B. Vinter, *Multifunctions of Bounded Variation, Preliminary Version I*, arXiv:1411.0155
  (2014) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace MeasureTheory

/-! ### 1. Total-variation Banach-lattice wrapper `RadonSignedMeasure` -/

/-- Thin wrapper around `MeasureTheory.SignedMeasure α` carrying the total-variation Banach norm
`μ.toSignedMeasure.radonNorm` and the setwise vector-lattice order. -/
@[ext]
structure RadonSignedMeasure (α : Type*) [MeasurableSpace α] where
  /-- The underlying `SignedMeasure α`. -/
  toSignedMeasure : SignedMeasure α

namespace RadonSignedMeasure

section Basic

variable {α : Type*} [MeasurableSpace α]

/-- Wrap a `SignedMeasure α` as a `RadonSignedMeasure α`. -/
def ofSignedMeasure (μ : SignedMeasure α) : RadonSignedMeasure α := ⟨μ⟩

theorem ofSignedMeasure_def (μ : SignedMeasure α) : ofSignedMeasure μ = ⟨μ⟩ := by
  rw [ofSignedMeasure]

@[simp, grind =]
theorem toSignedMeasure_ofSignedMeasure (μ : SignedMeasure α) :
    (ofSignedMeasure μ).toSignedMeasure = μ := by
  rw [ofSignedMeasure_def]

@[simp, grind =]
theorem ofSignedMeasure_toSignedMeasure (μ : RadonSignedMeasure α) :
    ofSignedMeasure μ.toSignedMeasure = μ := by
  rw [ofSignedMeasure_def]

instance instFunLike : FunLike (RadonSignedMeasure α) (Set α) ℝ where
  coe μ := ⇑μ.toSignedMeasure
  coe_injective _ _ h := RadonSignedMeasure.ext (DFunLike.coe_injective h)

@[simp, grind =]
theorem coe_toSignedMeasure (μ : RadonSignedMeasure α) (s : Set α) :
    μ.toSignedMeasure s = μ s := rfl

@[simp, grind =]
theorem ofSignedMeasure_apply (μ : SignedMeasure α) (s : Set α) :
    ofSignedMeasure μ s = μ s := by
  rw [← coe_toSignedMeasure, toSignedMeasure_ofSignedMeasure]

/-- Coerce a finite positive measure into `RadonSignedMeasure α`. -/
def ofMeasure (ρ : Measure α) [IsFiniteMeasure ρ] : RadonSignedMeasure α :=
  ofSignedMeasure ρ.toSignedMeasure

theorem ofMeasure_def (ρ : Measure α) [IsFiniteMeasure ρ] :
    ofMeasure ρ = ofSignedMeasure ρ.toSignedMeasure := by
  rw [ofMeasure]

@[simp]
theorem ofMeasure_apply {ρ : Measure α} [IsFiniteMeasure ρ] {s : Set α} (hs : MeasurableSet s) :
    ofMeasure ρ s = ρ.real s := by
  rw [ofMeasure_def, ofSignedMeasure_apply]
  exact Measure.toSignedMeasure_apply_measurable hs

/-- Dirac point mass as a `RadonSignedMeasure α`. -/
def dirac (x : α) : RadonSignedMeasure α := ofMeasure (Measure.dirac x)

theorem dirac_def (x : α) : dirac x = ofMeasure (Measure.dirac x) := by
  rw [dirac]

@[simp]
theorem dirac_apply (x : α) {s : Set α} (hs : MeasurableSet s) :
    dirac x s = s.indicator 1 x := by
  classical
  rw [dirac_def, ofMeasure_apply hs, measureReal_def, Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx]

/-- `RadonSignedMeasure α` is a normed additive commutative group under total variation. -/
instance instNormedAddCommGroup : NormedAddCommGroup (RadonSignedMeasure α) where
  zero := ⟨0⟩
  add μ ν := ⟨μ.toSignedMeasure + ν.toSignedMeasure⟩
  neg μ := ⟨-μ.toSignedMeasure⟩
  sub μ ν := ⟨μ.toSignedMeasure - ν.toSignedMeasure⟩
  nsmul n μ := ⟨n • μ.toSignedMeasure⟩
  zsmul z μ := ⟨z • μ.toSignedMeasure⟩
  add_assoc _ _ _ := RadonSignedMeasure.ext (add_assoc _ _ _)
  zero_add _ := RadonSignedMeasure.ext (zero_add _)
  add_zero _ := RadonSignedMeasure.ext (add_zero _)
  nsmul_zero _ := RadonSignedMeasure.ext (zero_nsmul _)
  nsmul_succ _ _ := RadonSignedMeasure.ext (succ_nsmul _ _)
  zsmul_zero' _ := RadonSignedMeasure.ext (zero_zsmul _)
  zsmul_succ' n μ := RadonSignedMeasure.ext (by
    change (Int.ofNat n.succ) • μ.toSignedMeasure =
      (Int.ofNat n) • μ.toSignedMeasure + μ.toSignedMeasure
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n μ := RadonSignedMeasure.ext (by
    change (Int.negSucc n) • μ.toSignedMeasure = -((Int.ofNat n.succ) • μ.toSignedMeasure)
    rw [negSucc_zsmul]; rfl)
  neg_add_cancel _ := RadonSignedMeasure.ext (neg_add_cancel _)
  add_comm _ _ := RadonSignedMeasure.ext (add_comm _ _)
  sub_eq_add_neg _ _ := RadonSignedMeasure.ext (sub_eq_add_neg _ _)
  norm μ := μ.toSignedMeasure.radonNorm
  dist μ ν := (μ.toSignedMeasure - ν.toSignedMeasure).radonNorm
  dist_self μ := by simp
  dist_comm μ ν := by rw [← neg_sub, SignedMeasure.radonNorm_neg]
  dist_triangle μ ν τ := by
    have h : μ.toSignedMeasure - τ.toSignedMeasure =
        (μ.toSignedMeasure - ν.toSignedMeasure) + (ν.toSignedMeasure - τ.toSignedMeasure) := by abel
    rw [h]
    exact (μ.toSignedMeasure - ν.toSignedMeasure).radonNorm_add_le _
  dist_eq μ ν := by
    change (μ.toSignedMeasure - ν.toSignedMeasure).radonNorm =
      (-μ.toSignedMeasure + ν.toSignedMeasure).radonNorm
    rw [show -μ.toSignedMeasure + ν.toSignedMeasure = -(μ.toSignedMeasure - ν.toSignedMeasure) by
      abel, SignedMeasure.radonNorm_neg]
  eq_of_dist_eq_zero {μ ν} h := by
    rw [SignedMeasure.radonNorm_eq_zero_iff] at h
    exact RadonSignedMeasure.ext (sub_eq_zero.mp h)

/-- `RadonSignedMeasure α` is a real normed space under total variation. -/
instance instNormedSpace : NormedSpace ℝ (RadonSignedMeasure α) where
  smul c μ := ⟨c • μ.toSignedMeasure⟩
  one_smul _ := RadonSignedMeasure.ext (one_smul ℝ _)
  mul_smul a b _ := RadonSignedMeasure.ext (mul_smul a b _)
  smul_zero a := RadonSignedMeasure.ext (smul_zero a)
  smul_add a _ _ := RadonSignedMeasure.ext (smul_add a _ _)
  add_smul a b _ := RadonSignedMeasure.ext (add_smul a b _)
  zero_smul _ := RadonSignedMeasure.ext (zero_smul ℝ _)
  norm_smul_le c μ := by
    change (c • μ.toSignedMeasure).radonNorm ≤ ‖c‖ * μ.toSignedMeasure.radonNorm
    rw [SignedMeasure.radonNorm_smul, Real.norm_eq_abs]

@[simp] theorem toSignedMeasure_zero : (0 : RadonSignedMeasure α).toSignedMeasure = 0 := rfl

@[simp] theorem toSignedMeasure_add (μ ν : RadonSignedMeasure α) :
    (μ + ν).toSignedMeasure = μ.toSignedMeasure + ν.toSignedMeasure := rfl

@[simp] theorem toSignedMeasure_neg (μ : RadonSignedMeasure α) :
    (-μ).toSignedMeasure = -μ.toSignedMeasure := rfl

@[simp] theorem toSignedMeasure_sub (μ ν : RadonSignedMeasure α) :
    (μ - ν).toSignedMeasure = μ.toSignedMeasure - ν.toSignedMeasure := rfl

@[simp] theorem toSignedMeasure_smul (c : ℝ) (μ : RadonSignedMeasure α) :
    (c • μ).toSignedMeasure = c • μ.toSignedMeasure := rfl

@[simp] theorem zero_apply (s : Set α) : (0 : RadonSignedMeasure α) s = 0 := rfl

@[simp] theorem add_apply (μ ν : RadonSignedMeasure α) (s : Set α) :
    (μ + ν) s = μ s + ν s := rfl

@[simp] theorem neg_apply (μ : RadonSignedMeasure α) (s : Set α) : (-μ) s = -μ s := rfl

@[simp] theorem sub_apply (μ ν : RadonSignedMeasure α) (s : Set α) :
    (μ - ν) s = μ s - ν s := rfl

@[simp] theorem smul_apply (c : ℝ) (μ : RadonSignedMeasure α) (s : Set α) :
    (c • μ) s = c * μ s := rfl

theorem norm_def (μ : RadonSignedMeasure α) : ‖μ‖ = μ.toSignedMeasure.radonNorm := rfl

@[simp]
theorem norm_ofSignedMeasure (μ : SignedMeasure α) :
    ‖ofSignedMeasure μ‖ = μ.radonNorm := by
  rw [norm_def, toSignedMeasure_ofSignedMeasure]

/-- Evaluating a `RadonSignedMeasure` on any set is bounded in absolute value by its norm. -/
theorem abs_apply_le_norm (μ : RadonSignedMeasure α) (s : Set α) : |μ s| ≤ ‖μ‖ :=
  μ.toSignedMeasure.abs_apply_le_radonNorm s

/-- Canonical `ℝ`-linear equivalence between `RadonSignedMeasure α` and `SignedMeasure α`. -/
def toSignedMeasureEquiv : RadonSignedMeasure α ≃ₗ[ℝ] SignedMeasure α where
  toFun := toSignedMeasure
  invFun := ofSignedMeasure
  left_inv _ := ofSignedMeasure_toSignedMeasure _
  right_inv _ := toSignedMeasure_ofSignedMeasure _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toSignedMeasureEquiv_apply (μ : RadonSignedMeasure α) :
    toSignedMeasureEquiv μ = μ.toSignedMeasure := by
  rw [toSignedMeasureEquiv]; rfl

@[simp]
theorem toSignedMeasureEquiv_symm_apply (μ : SignedMeasure α) :
    toSignedMeasureEquiv.symm μ = ofSignedMeasure μ := by
  rw [toSignedMeasureEquiv]; rfl

@[simp]
theorem norm_ofMeasure (ρ : Measure α) [IsFiniteMeasure ρ] :
    ‖ofMeasure ρ‖ = ρ.real Set.univ := by
  have hjd : ρ.toSignedMeasure.toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [ofMeasure_def, norm_ofSignedMeasure, SignedMeasure.radonNorm_def,
    SignedMeasure.totalVariation, hjd, add_zero]

@[simp]
theorem norm_dirac (x : α) : ‖dirac x‖ = 1 := by
  rw [dirac_def, norm_ofMeasure, measureReal_def]; simp

end Basic

/-! ### 2. Completeness under total variation -/

section Banach

variable {α : Type*} [MeasurableSpace α]

private theorem sum_measure_isFiniteMeasure {ν : ℕ → Measure α}
    (hsum : Summable fun n ↦ (ν n).real Set.univ) (hfin : ∀ n, IsFiniteMeasure (ν n)) :
    IsFiniteMeasure (Measure.sum ν) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  let f : ℕ → ℝ≥0 := fun n ↦ ⟨(ν n).real Set.univ, measureReal_nonneg⟩
  have hf : Summable f := NNReal.summable_coe.mp hsum
  have heq : (fun n ↦ ν n Set.univ) = fun n ↦ (f n : ℝ≥0∞) := by
    ext n
    have := hfin n
    have h1 : (f n : ℝ≥0∞) = ENNReal.ofReal ((ν n).real Set.univ) :=
      (ENNReal.ofReal_eq_coe_nnreal measureReal_nonneg).symm
    rw [h1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (ν n) Set.univ)]
  rw [heq]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr hf).lt_top

private theorem sum_measure_real_apply {ν : ℕ → Measure α}
    (hsum : Summable fun n ↦ (ν n).real Set.univ) (hfin : ∀ n, IsFiniteMeasure (ν n))
    {s : Set α} (hs : MeasurableSet s) :
    (Measure.sum ν).real s = ∑' n : ℕ, (ν n).real s := by
  have hsum_s : Summable fun n ↦ (ν n).real s :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ by have := hfin n; exact measureReal_mono (subset_univ s)) hsum
  let f : ℕ → ℝ≥0 := fun n ↦ ⟨(ν n).real s, measureReal_nonneg⟩
  have hf : Summable f := NNReal.summable_coe.mp hsum_s
  have heq : (fun n ↦ ν n s) = fun n ↦ (f n : ℝ≥0∞) := by
    ext n
    have := hfin n
    have h1 : (f n : ℝ≥0∞) = ENNReal.ofReal ((ν n).real s) :=
      (ENNReal.ofReal_eq_coe_nnreal measureReal_nonneg).symm
    rw [h1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (ν n) s)]
  rw [measureReal_def, Measure.sum_apply _ hs, heq, ← ENNReal.coe_tsum hf, ENNReal.coe_toReal]
  exact NNReal.coe_tsum

private theorem finset_range_sum_apply (u : ℕ → RadonSignedMeasure α) (m : ℕ) (s : Set α) :
    (∑ i ∈ Finset.range m, u i) s = ∑ i ∈ Finset.range m, u i s := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, add_apply, ih]

/-- `RadonSignedMeasure α` is a Banach space under the total variation norm. -/
instance instCompleteSpace : CompleteSpace (RadonSignedMeasure α) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  let p : ℕ → Measure α := fun n ↦ (u n).toSignedMeasure.toJordanDecomposition.posPart
  let q : ℕ → Measure α := fun n ↦ (u n).toSignedMeasure.toJordanDecomposition.negPart
  have hnorm_eq (n : ℕ) : ‖u n‖ = (p n).real Set.univ + (q n).real Set.univ := by
    rw [norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, measureReal_add_apply]
  have hp_sum : Summable fun n ↦ (p n).real Set.univ :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ le_trans (le_add_of_nonneg_right measureReal_nonneg) (hnorm_eq n).ge) hu
  have hq_sum : Summable fun n ↦ (q n).real Set.univ :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ le_trans (le_add_of_nonneg_left measureReal_nonneg) (hnorm_eq n).ge) hu
  have hP_fin : IsFiniteMeasure (Measure.sum p) :=
    sum_measure_isFiniteMeasure hp_sum (fun _ ↦ inferInstance)
  have hQ_fin : IsFiniteMeasure (Measure.sum q) :=
    sum_measure_isFiniteMeasure hq_sum (fun _ ↦ inferInstance)
  let L : RadonSignedMeasure α := ofMeasure (Measure.sum p) - ofMeasure (Measure.sum q)
  refine ⟨L, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (tendsto_sum_nat_add fun n ↦ ‖u n‖)
  have hp_m : Summable fun k ↦ (p (k + m)).real Set.univ := (summable_nat_add_iff m).mpr hp_sum
  have hq_m : Summable fun k ↦ (q (k + m)).real Set.univ := (summable_nat_add_iff m).mpr hq_sum
  have hPm_fin : IsFiniteMeasure (Measure.sum fun k ↦ p (k + m)) :=
    sum_measure_isFiniteMeasure hp_m (fun _ ↦ inferInstance)
  have hQm_fin : IsFiniteMeasure (Measure.sum fun k ↦ q (k + m)) :=
    sum_measure_isFiniteMeasure hq_m (fun _ ↦ inferInstance)
  have hdiff : (∑ i ∈ Finset.range m, u i) - L =
      ofMeasure (Measure.sum fun k ↦ q (k + m)) - ofMeasure (Measure.sum fun k ↦ p (k + m)) := by
    ext s hs
    have hsplit (ν : ℕ → Measure α) (hν : Summable fun n ↦ (ν n).real Set.univ)
        (hνf : ∀ n, IsFiniteMeasure (ν n)) :
        (Measure.sum ν).real s =
          (∑ i ∈ Finset.range m, (ν i).real s) + (Measure.sum fun k ↦ ν (k + m)).real s := by
      have hsum_s : Summable fun n ↦ (ν n).real s :=
        Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
          (fun n ↦ by have := hνf n; exact measureReal_mono (subset_univ s)) hν
      have h1 := sum_measure_real_apply hν hνf hs
      have h2 := sum_measure_real_apply (ν := fun k ↦ ν (k + m))
        ((summable_nat_add_iff m).mpr hν) (fun k ↦ hνf (k + m)) hs
      rw [h1, h2, ← hsum_s.sum_add_tsum_nat_add m]
    have hsum_u : (∑ i ∈ Finset.range m, u i) s =
        (∑ i ∈ Finset.range m, (p i).real s) - (∑ i ∈ Finset.range m, (q i).real s) := by
      rw [finset_range_sum_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        (u i).toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs
    change ((∑ i ∈ Finset.range m, u i) - L) s =
      (ofMeasure (Measure.sum fun k ↦ q (k + m)) - ofMeasure (Measure.sum fun k ↦ p (k + m))) s
    rw [sub_apply, sub_apply, sub_apply, hsum_u, ofMeasure_apply hs, ofMeasure_apply hs,
      ofMeasure_apply hs, ofMeasure_apply hs,
      hsplit p hp_sum (fun _ ↦ inferInstance), hsplit q hq_sum (fun _ ↦ inferInstance)]
    ring
  rw [hdiff]
  calc ‖ofMeasure (Measure.sum fun k ↦ q (k + m)) - ofMeasure (Measure.sum fun k ↦ p (k + m))‖
      ≤ ‖ofMeasure (Measure.sum fun k ↦ q (k + m))‖ +
          ‖ofMeasure (Measure.sum fun k ↦ p (k + m))‖ := norm_sub_le _ _
    _ = (∑' k : ℕ, (q (k + m)).real Set.univ) + (∑' k : ℕ, (p (k + m)).real Set.univ) := by
        rw [norm_ofMeasure, norm_ofMeasure,
          sum_measure_real_apply hq_m (fun _ ↦ inferInstance) MeasurableSet.univ,
          sum_measure_real_apply hp_m (fun _ ↦ inferInstance) MeasurableSet.univ]
    _ = ∑' k : ℕ, ‖u (k + m)‖ := by
        rw [← hq_m.tsum_add hp_m]
        exact tsum_congr fun k ↦ by rw [hnorm_eq (k + m), add_comm]

end Banach

/-! ### 3. Setwise vector-lattice order and solid norm -/

section Order

variable {α : Type*} [MeasurableSpace α]

/-- Setwise partial order `μ ≤ ν ↔ ∀ s, MeasurableSet s → μ s ≤ ν s` on `RadonSignedMeasure α`. -/
instance instPartialOrder : PartialOrder (RadonSignedMeasure α) where
  le μ ν := μ.toSignedMeasure ≤ ν.toSignedMeasure
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := RadonSignedMeasure.ext (le_antisymm h₁ h₂)

theorem le_iff {μ ν : RadonSignedMeasure α} :
    μ ≤ ν ↔ ∀ s : Set α, MeasurableSet s → μ s ≤ ν s := Iff.rfl

theorem nonneg_iff {μ : RadonSignedMeasure α} :
    0 ≤ μ ↔ ∀ s : Set α, MeasurableSet s → 0 ≤ μ s := Iff.rfl

theorem ofMeasure_nonneg (ρ : Measure α) [IsFiniteMeasure ρ] : 0 ≤ ofMeasure ρ :=
  nonneg_iff.mpr fun s hs ↦ by rw [ofMeasure_apply hs]; exact measureReal_nonneg

theorem dirac_nonneg (x : α) : 0 ≤ dirac x := ofMeasure_nonneg (Measure.dirac x)

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (RadonSignedMeasure α) where
  add_le_add_left μ ν h τ := le_iff.mpr fun s hs ↦ by
    rw [add_apply, add_apply]; linarith [le_iff.mp h s hs]

instance instPosSMulMono : PosSMulMono ℝ (RadonSignedMeasure α) where
  smul_le_smul_of_nonneg_left _ hc _ _ h := le_iff.mpr fun s hs ↦ by
    rw [smul_apply, smul_apply]
    exact mul_le_mul_of_nonneg_left (le_iff.mp h s hs) hc

/-- Positive part `μ⁺` of a `RadonSignedMeasure α`, via Jordan decomposition. -/
def posPart (μ : RadonSignedMeasure α) : RadonSignedMeasure α :=
  ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart

/-- Negative part `μ⁻` of a `RadonSignedMeasure α`, via Jordan decomposition. -/
def negPart (μ : RadonSignedMeasure α) : RadonSignedMeasure α :=
  ofMeasure μ.toSignedMeasure.toJordanDecomposition.negPart

theorem posPart_def (μ : RadonSignedMeasure α) :
    μ.posPart = ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart := by rw [posPart]

theorem negPart_def (μ : RadonSignedMeasure α) :
    μ.negPart = ofMeasure μ.toSignedMeasure.toJordanDecomposition.negPart := by rw [negPart]

theorem posPart_nonneg (μ : RadonSignedMeasure α) : 0 ≤ μ.posPart := ofMeasure_nonneg _

theorem negPart_nonneg (μ : RadonSignedMeasure α) : 0 ≤ μ.negPart := ofMeasure_nonneg _

theorem posPart_sub_negPart (μ : RadonSignedMeasure α) : μ.posPart - μ.negPart = μ := by
  ext s hs
  change (μ.posPart - μ.negPart) s = μ s
  rw [sub_apply, posPart_def, negPart_def, ofMeasure_apply hs, ofMeasure_apply hs,
    ← coe_toSignedMeasure, μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs]

theorem le_posPart (μ : RadonSignedMeasure α) : μ ≤ μ.posPart :=
  le_iff.mpr fun s hs ↦ by
    have hsub := congrArg (fun ν : RadonSignedMeasure α ↦ ν s) (posPart_sub_negPart μ)
    rw [sub_apply] at hsub
    linarith [nonneg_iff.mp (negPart_nonneg μ) s hs]

theorem posPart_le_of_le {μ τ : RadonSignedMeasure α} (h0 : 0 ≤ τ) (hμ : μ ≤ τ) :
    μ.posPart ≤ τ := by
  obtain ⟨S, hS, hSpos, hSneg⟩ := μ.toSignedMeasure.toJordanDecomposition.mutuallySingular
  refine le_iff.mpr fun A hA ↦ ?_
  have h1 : μ.toSignedMeasure.toJordanDecomposition.posPart (A ∩ S) = 0 :=
    measure_mono_null inter_subset_right hSpos
  have h2 : μ.toSignedMeasure.toJordanDecomposition.negPart (A ∩ Sᶜ) = 0 :=
    measure_mono_null inter_subset_right hSneg
  have hAsplit : A = (A ∩ Sᶜ) ∪ (A ∩ S) := (inter_union_compl A S).symm.trans (union_comm _ _)
  have hdisj : Disjoint (A ∩ Sᶜ) (A ∩ S) :=
    disjoint_compl_left.mono inter_subset_right inter_subset_right
  have hpos_eq : μ.posPart A = μ (A ∩ Sᶜ) := by
    have hp1 : μ.toSignedMeasure.toJordanDecomposition.posPart.real A =
        μ.toSignedMeasure.toJordanDecomposition.posPart.real (A ∩ Sᶜ) := by
      conv_lhs => rw [hAsplit]
      rw [measureReal_union hdisj (hA.inter hS),
        measureReal_def (s := A ∩ S), h1, ENNReal.toReal_zero, add_zero]
    have hneg0 : μ.toSignedMeasure.toJordanDecomposition.negPart.real (A ∩ Sᶜ) = 0 := by
      rw [measureReal_def, h2, ENNReal.toReal_zero]
    rw [posPart_def, ofMeasure_apply hA, hp1, ← coe_toSignedMeasure,
      μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real (hA.inter hS.compl),
      hneg0, sub_zero]
  have hτ_split : τ A = τ (A ∩ Sᶜ) + τ (A ∩ S) := by
    change τ.toSignedMeasure A = τ.toSignedMeasure (A ∩ Sᶜ) + τ.toSignedMeasure (A ∩ S)
    rw [← VectorMeasure.of_union hdisj (hA.inter hS.compl) (hA.inter hS), ← hAsplit]
  rw [hpos_eq, hτ_split]
  linarith [le_iff.mp hμ (A ∩ Sᶜ) (hA.inter hS.compl), nonneg_iff.mp h0 (A ∩ S) (hA.inter hS)]

/-- `RadonSignedMeasure α` is a vector lattice under the setwise order, with join
`μ ⊔ ν = ν + (μ - ν)⁺` and meet `μ ⊓ ν = μ - (μ - ν)⁺`. -/
instance instLattice : Lattice (RadonSignedMeasure α) where
  sup μ ν := ν + (μ - ν).posPart
  le_sup_left μ ν := by
    have h := add_le_add_right (le_posPart (μ - ν)) ν
    simpa [add_sub_cancel] using h
  le_sup_right μ ν := by
    simpa using add_le_add_right (posPart_nonneg (μ - ν)) ν
  sup_le μ ν τ hμ hν := by
    have h1 : 0 ≤ τ - ν := sub_nonneg.mpr hν
    have h2 : μ - ν ≤ τ - ν := sub_le_sub_right hμ ν
    have h3 := add_le_add_right (posPart_le_of_le h1 h2) ν
    simpa [add_sub_cancel] using h3
  inf μ ν := μ - (μ - ν).posPart
  inf_le_left μ ν := sub_le_self μ (posPart_nonneg (μ - ν))
  inf_le_right μ ν := by
    have h := sub_le_sub_left (le_posPart (μ - ν)) μ
    simpa using h
  le_inf τ μ ν hμ hν := by
    have h1 : 0 ≤ μ - τ := sub_nonneg.mpr hμ
    have h2 : μ - ν ≤ μ - τ := sub_le_sub_left hν μ
    have h3 := sub_le_sub_left (posPart_le_of_le h1 h2) μ
    simpa using h3

@[simp]
theorem sup_zero_eq_posPart (μ : RadonSignedMeasure α) : μ ⊔ 0 = μ.posPart := by
  change 0 + (μ - 0).posPart = μ.posPart; simp

theorem negPart_eq_neg_sup_zero (μ : RadonSignedMeasure α) : μ.negPart = (-μ) ⊔ 0 := by
  rw [sup_zero_eq_posPart, posPart_def, negPart_def, toSignedMeasure_neg,
    SignedMeasure.toJordanDecomposition_neg]
  rfl

/-- The lattice absolute value `|μ|` coincides with the total variation measure `|μ|`. -/
theorem abs_eq_totalVariation (μ : RadonSignedMeasure α) :
    |μ| = ofMeasure μ.toSignedMeasure.totalVariation := by
  have h1 : μ ≤ ofMeasure μ.toSignedMeasure.totalVariation := le_iff.mpr fun s hs ↦ by
    rw [ofMeasure_apply hs, SignedMeasure.totalVariation, measureReal_add_apply,
      ← coe_toSignedMeasure, μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs]
    have hq0 : (0 : ℝ) ≤ μ.toSignedMeasure.toJordanDecomposition.negPart.real s :=
      measureReal_nonneg
    linarith
  have h2 : -μ ≤ ofMeasure μ.toSignedMeasure.totalVariation := le_iff.mpr fun s hs ↦ by
    rw [neg_apply, ofMeasure_apply hs, SignedMeasure.totalVariation, measureReal_add_apply,
      ← coe_toSignedMeasure, μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs]
    have hp0 : (0 : ℝ) ≤ μ.toSignedMeasure.toJordanDecomposition.posPart.real s :=
      measureReal_nonneg
    linarith
  refine le_antisymm (sup_le h1 h2) ?_
  have h0 : 0 ≤ |μ| := abs_nonneg μ
  have hpos : μ.posPart ≤ |μ| := posPart_le_of_le h0 (le_abs_self μ)
  have hneg : μ.negPart ≤ |μ| := by
    rw [negPart_eq_neg_sup_zero, sup_zero_eq_posPart]
    exact posPart_le_of_le h0 (neg_le_abs μ)
  obtain ⟨S, hS, hSpos, hSneg⟩ := μ.toSignedMeasure.toJordanDecomposition.mutuallySingular
  refine le_iff.mpr fun A hA ↦ ?_
  have h1' : μ.toSignedMeasure.toJordanDecomposition.posPart (A ∩ S) = 0 :=
    measure_mono_null inter_subset_right hSpos
  have h2' : μ.toSignedMeasure.toJordanDecomposition.negPart (A ∩ Sᶜ) = 0 :=
    measure_mono_null inter_subset_right hSneg
  have hAsplit : A = (A ∩ Sᶜ) ∪ (A ∩ S) := (inter_union_compl A S).symm.trans (union_comm _ _)
  have hdisj : Disjoint (A ∩ Sᶜ) (A ∩ S) :=
    disjoint_compl_left.mono inter_subset_right inter_subset_right
  have hp_eq : μ.toSignedMeasure.toJordanDecomposition.posPart.real A = μ.posPart (A ∩ Sᶜ) := by
    rw [posPart_def, ofMeasure_apply (hA.inter hS.compl)]
    conv_lhs => rw [hAsplit]
    rw [measureReal_union hdisj (hA.inter hS),
      measureReal_def (s := A ∩ S), h1', ENNReal.toReal_zero, add_zero]
  have hn_eq : μ.toSignedMeasure.toJordanDecomposition.negPart.real A = μ.negPart (A ∩ S) := by
    rw [negPart_def, ofMeasure_apply (hA.inter hS)]
    conv_lhs => rw [hAsplit]
    rw [measureReal_union hdisj (hA.inter hS),
      measureReal_def (s := A ∩ Sᶜ), h2', ENNReal.toReal_zero, zero_add]
  have habs_split : |μ| A = |μ| (A ∩ Sᶜ) + |μ| (A ∩ S) := by
    change |μ|.toSignedMeasure A = |μ|.toSignedMeasure (A ∩ Sᶜ) + |μ|.toSignedMeasure (A ∩ S)
    rw [← VectorMeasure.of_union hdisj (hA.inter hS.compl) (hA.inter hS), ← hAsplit]
  rw [ofMeasure_apply hA, SignedMeasure.totalVariation, measureReal_add_apply, hp_eq, hn_eq,
    habs_split]
  exact add_le_add (le_iff.mp hpos (A ∩ Sᶜ) (hA.inter hS.compl))
    (le_iff.mp hneg (A ∩ S) (hA.inter hS))

/-- The total-variation norm on `RadonSignedMeasure α` is solid, making it a Banach lattice. -/
instance instHasSolidNorm : HasSolidNorm (RadonSignedMeasure α) where
  solid μ ν h := by
    have huniv : |μ| Set.univ ≤ |ν| Set.univ := le_iff.mp h Set.univ MeasurableSet.univ
    rw [abs_eq_totalVariation μ, abs_eq_totalVariation ν,
      ofMeasure_apply MeasurableSet.univ, ofMeasure_apply MeasurableSet.univ] at huniv
    exact huniv

/-- A nonnegative `RadonSignedMeasure` has vanishing negative Jordan part. -/
theorem negPart_eq_zero_of_nonneg {μ : RadonSignedMeasure α} (hμ : 0 ≤ μ) :
    μ.toSignedMeasure.toJordanDecomposition.negPart = 0 := by
  have hneg : μ.negPart = 0 := by
    rw [negPart_eq_neg_sup_zero]
    exact sup_eq_right.mpr (neg_nonpos.mpr hμ)
  ext s hs
  have h0 : μ.negPart s = 0 := by rw [hneg, zero_apply]
  rw [negPart_def, ofMeasure_apply hs, measureReal_eq_zero_iff (measure_ne_top _ _)] at h0
  simpa using h0

end Order
end RadonSignedMeasure

/-! ### 4. Compact signed Riesz–Markov–Kakutani representation -/

section DualPosDecomposition

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Positive-part upper envelope `p(f) = sup {φ g | 0 ≤ g ≤ f}` for `φ ∈ C(K, ℝ)*`. -/
private def dualPosEnvelope (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ g : C(K, ℝ), 0 ≤ g ∧ g ≤ f ∧ φ g = r}

private theorem dualPosEnvelope_bddAbove (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) :
    BddAbove {r : ℝ | ∃ g : C(K, ℝ), 0 ≤ g ∧ g ≤ f ∧ φ g = r} := by
  refine ⟨‖φ‖ * ‖f‖, ?_⟩
  rintro _ ⟨g, hg0, hgf, rfl⟩
  have hgnorm : ‖g‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g x from hg0 x)]
    exact (hgf x).trans ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f x))
  calc φ g ≤ |φ g| := le_abs_self _
    _ = ‖φ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
    _ ≤ ‖φ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hgnorm (norm_nonneg φ)

omit [CompactSpace K] in
private theorem dualPosEnvelope_nonempty (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    {r : ℝ | ∃ g : C(K, ℝ), 0 ≤ g ∧ g ≤ f ∧ φ g = r}.Nonempty :=
  ⟨0, 0, le_rfl, hf, map_zero φ⟩

private theorem zero_le_dualPosEnvelope (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    0 ≤ dualPosEnvelope φ f :=
  le_csSup (dualPosEnvelope_bddAbove φ f) ⟨0, le_rfl, hf, map_zero φ⟩

private theorem apply_le_dualPosEnvelope (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    φ f ≤ dualPosEnvelope φ f :=
  le_csSup (dualPosEnvelope_bddAbove φ f) ⟨f, hf, le_rfl, rfl⟩

private theorem dualPosEnvelope_add (φ : StrongDual ℝ C(K, ℝ)) {f₁ f₂ : C(K, ℝ)}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    dualPosEnvelope φ (f₁ + f₂) = dualPosEnvelope φ f₁ + dualPosEnvelope φ f₂ := by
  have hf12 : 0 ≤ f₁ + f₂ := fun x ↦ add_nonneg (hf₁ x) (hf₂ x)
  refine le_antisymm ?_ ?_
  · refine csSup_le (dualPosEnvelope_nonempty φ hf12) ?_
    rintro _ ⟨g, hg0, hgf, rfl⟩
    let g₁ : C(K, ℝ) := g ⊓ f₁
    let g₂ : C(K, ℝ) := g - g₁
    have hg₁0 : 0 ≤ g₁ := le_inf hg0 hf₁
    have hg₁f : g₁ ≤ f₁ := inf_le_right
    have hg₂0 : 0 ≤ g₂ := fun x ↦ sub_nonneg.mpr (min_le_left (g x) (f₁ x))
    have hg₂f : g₂ ≤ f₂ := fun x ↦ by
      have hgx : g x ≤ f₁ x + f₂ x := hgf x
      change g x - min (g x) (f₁ x) ≤ f₂ x
      rcases le_total (g x) (f₁ x) with h | h
      · rw [min_eq_left h, sub_self]; exact hf₂ x
      · rw [min_eq_right h]; linarith
    have hg_eq : g = g₁ + g₂ := (add_sub_cancel g₁ g).symm
    rw [hg_eq, map_add]
    exact add_le_add
      (le_csSup (dualPosEnvelope_bddAbove φ f₁) ⟨g₁, hg₁0, hg₁f, rfl⟩)
      (le_csSup (dualPosEnvelope_bddAbove φ f₂) ⟨g₂, hg₂0, hg₂f, rfl⟩)
  · rw [← le_sub_iff_add_le]
    refine csSup_le (dualPosEnvelope_nonempty φ hf₁) ?_
    rintro _ ⟨g₁, hg₁0, hg₁f, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le (dualPosEnvelope_nonempty φ hf₂) ?_
    rintro _ ⟨g₂, hg₂0, hg₂f, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← map_add]
    exact le_csSup (dualPosEnvelope_bddAbove φ (f₁ + f₂))
      ⟨g₁ + g₂, fun x ↦ add_nonneg (hg₁0 x) (hg₂0 x),
        fun x ↦ add_le_add (hg₁f x) (hg₂f x), rfl⟩

private theorem dualPosEnvelope_smul (φ : StrongDual ℝ C(K, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    {f : C(K, ℝ)} (hf : 0 ≤ f) :
    dualPosEnvelope φ (c • f) = c * dualPosEnvelope φ f := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_smul, zero_mul, dualPosEnvelope]
    refine le_antisymm (csSup_le (dualPosEnvelope_nonempty φ le_rfl) ?_)
      (le_csSup (dualPosEnvelope_bddAbove φ 0) ⟨0, le_rfl, le_rfl, map_zero φ⟩)
    rintro _ ⟨g, hg0, hgf, rfl⟩
    have hg : g = 0 := le_antisymm hgf hg0
    simp [hg]
  · have hcf : 0 ≤ c • f := fun x ↦ mul_nonneg hc (hf x)
    refine le_antisymm ?_ ?_
    · refine csSup_le (dualPosEnvelope_nonempty φ hcf) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      have h1 : 0 ≤ c⁻¹ • g := fun x ↦ mul_nonneg (inv_nonneg.mpr hc) (hg0 x)
      have h2 : c⁻¹ • g ≤ f := fun x ↦ by
        change c⁻¹ * g x ≤ f x
        rw [inv_mul_le_iff₀ hc_pos]; exact hgf x
      have hle := le_csSup (dualPosEnvelope_bddAbove φ f) ⟨c⁻¹ • g, h1, h2, rfl⟩
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hc_pos] at hle
      exact hle
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (dualPosEnvelope_nonempty φ hf) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      rw [le_div_iff₀' hc_pos, ← smul_eq_mul, ← map_smul]
      exact le_csSup (dualPosEnvelope_bddAbove φ (c • f))
        ⟨c • g, fun x ↦ mul_nonneg hc (hg0 x),
          fun x ↦ mul_le_mul_of_nonneg_left (hgf x) hc, rfl⟩

/-- Jordan positive linear part `φ⁺ : C(K, ℝ) →ₗ[ℝ] ℝ` of `φ ∈ C(K, ℝ)*`. -/
private def dualPosLinear (φ : StrongDual ℝ C(K, ℝ)) : C(K, ℝ) →ₗ[ℝ] ℝ where
  toFun f := dualPosEnvelope φ (f ⊔ 0) - dualPosEnvelope φ ((-f) ⊔ 0)
  map_add' f g := by
    have hpos (h : C(K, ℝ)) : h = (h ⊔ 0) - ((-h) ⊔ 0) := by
      ext x
      change h x = max (h x) 0 - max (-h x) 0
      rcases le_total 0 (h x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
    have hbal : ((f + g) ⊔ 0) + ((-f) ⊔ 0) + ((-g) ⊔ 0) =
        ((-(f + g)) ⊔ 0) + (f ⊔ 0) + (g ⊔ 0) := by
      ext x
      have h1 := congrArg (fun u : C(K, ℝ) ↦ u x) (hpos f)
      have h2 := congrArg (fun u : C(K, ℝ) ↦ u x) (hpos g)
      have h3 := congrArg (fun u : C(K, ℝ) ↦ u x) (hpos (f + g))
      change ((f + g) ⊔ 0) x + ((-f) ⊔ 0) x + ((-g) ⊔ 0) x =
        ((-(f + g)) ⊔ 0) x + (f ⊔ 0) x + (g ⊔ 0) x
      change f x = (f ⊔ 0) x - ((-f) ⊔ 0) x at h1
      change g x = (g ⊔ 0) x - ((-g) ⊔ 0) x at h2
      change f x + g x = ((f + g) ⊔ 0) x - ((-(f + g)) ⊔ 0) x at h3
      linarith
    have hnn (u v : C(K, ℝ)) : 0 ≤ (u ⊔ 0) + (v ⊔ 0) :=
      fun x ↦ add_nonneg ((le_sup_right : (0 : C(K, ℝ)) ≤ u ⊔ 0) x)
        ((le_sup_right : (0 : C(K, ℝ)) ≤ v ⊔ 0) x)
    have heq := congrArg (dualPosEnvelope φ) hbal
    rw [dualPosEnvelope_add φ (hnn _ _) le_sup_right,
      dualPosEnvelope_add φ le_sup_right le_sup_right,
      dualPosEnvelope_add φ (hnn _ _) le_sup_right,
      dualPosEnvelope_add φ le_sup_right le_sup_right] at heq
    linarith
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · have h1 : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
        ext x; change max (c * f x) 0 = c * max (f x) 0
        rw [mul_max_of_nonneg (f x) 0 hc, mul_zero]
      have h2 : (-(c • f)) ⊔ 0 = c • ((-f) ⊔ 0) := by
        ext x; change max (-(c * f x)) 0 = c * max (-f x) 0
        rw [mul_max_of_nonneg (-f x) 0 hc, mul_zero, mul_neg]
      rw [h1, h2, dualPosEnvelope_smul φ hc le_sup_right, dualPosEnvelope_smul φ hc le_sup_right]
      ring
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      have h1 : (c • f) ⊔ 0 = (-c) • ((-f) ⊔ 0) := by
        ext x; change max (c * f x) 0 = (-c) * max (-f x) 0
        rw [mul_max_of_nonneg (-f x) 0 hnc, mul_zero, neg_mul, mul_neg, neg_neg]
      have h2 : (-(c • f)) ⊔ 0 = (-c) • (f ⊔ 0) := by
        ext x; change max (-(c * f x)) 0 = (-c) * max (f x) 0
        rw [mul_max_of_nonneg (f x) 0 hnc, mul_zero, neg_mul]
      rw [h1, h2, dualPosEnvelope_smul φ hnc le_sup_right, dualPosEnvelope_smul φ hnc le_sup_right]
      ring

private theorem dualPosLinear_apply_of_nonneg (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)}
    (hf : 0 ≤ f) : dualPosLinear φ f = dualPosEnvelope φ f := by
  change dualPosEnvelope φ (f ⊔ 0) - dualPosEnvelope φ ((-f) ⊔ 0) = dualPosEnvelope φ f
  have h1 : f ⊔ 0 = f := sup_eq_left.mpr hf
  have h2 : (-f) ⊔ 0 = 0 := sup_eq_right.mpr fun x ↦ neg_nonpos.mpr (hf x)
  have h0 : dualPosEnvelope φ 0 = 0 := by
    simpa using dualPosEnvelope_smul φ le_rfl (le_rfl : (0 : C(K, ℝ)) ≤ 0)
  rw [h1, h2, h0, sub_zero]

end DualPosDecomposition

section RieszMarkov

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Canonical linear isometry sending a `RadonSignedMeasure K` to the continuous dual functional
`f ↦ ∫ f dμ⁺ - ∫ f dμ⁻` on `C(K, ℝ)`. -/
def RadonSignedMeasure.toContinuousMapDual : RadonSignedMeasure K →ₗᵢ[ℝ] StrongDual ℝ C(K, ℝ) :=
  let emb : C(K, ℝ) ≃ₗᵢ[ℝ] C₀(K, ℝ) :=
    { toFun := fun f ↦ ⟨f, (HasCompactSupport.of_compactSpace f).is_zero_at_infty⟩
      invFun := fun f ↦ f.toContinuousMap
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun f ↦ by rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; rfl }
  { toLinearMap :=
      { toFun := fun μ ↦ μ.toSignedMeasure.toC0DualCLM.comp (emb : C(K, ℝ) →L[ℝ] C₀(K, ℝ))
        map_add' := fun μ ν ↦ by ext f; simp [map_add]
        map_smul' := fun c μ ↦ by ext f; simp [map_smul] }
    norm_map' := fun μ ↦ by
      change ‖μ.toSignedMeasure.toC0DualCLM.comp (emb : C(K, ℝ) →L[ℝ] C₀(K, ℝ))‖ =
        μ.toSignedMeasure.radonNorm
      rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
      exact μ.toSignedMeasure.norm_toC0DualCLM }

@[grind =]
theorem RadonSignedMeasure.toContinuousMapDual_apply (μ : RadonSignedMeasure K) (f : C(K, ℝ)) :
    μ.toContinuousMapDual f =
      ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart := by
  rw [toContinuousMapDual]; rfl

@[simp]
theorem RadonSignedMeasure.toContinuousMapDual_ofMeasure (ρ : Measure K) [IsFiniteMeasure ρ]
    (f : C(K, ℝ)) :
    (RadonSignedMeasure.ofMeasure ρ).toContinuousMapDual f = ∫ x, f x ∂ρ := by
  have hjd : ρ.toSignedMeasure.toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [toContinuousMapDual_apply, ofMeasure_def, toSignedMeasure_ofSignedMeasure, hjd]
  simp

@[simp]
theorem RadonSignedMeasure.toContinuousMapDual_dirac (x : K) (f : C(K, ℝ)) :
    (RadonSignedMeasure.dirac x).toContinuousMapDual f = f x := by
  rw [dirac_def, toContinuousMapDual_ofMeasure, integral_dirac]

/-- Every continuous linear functional on `C(K, ℝ)` is represented by a `RadonSignedMeasure K`. -/
theorem RadonSignedMeasure.toContinuousMapDual_surjective :
    Function.Surjective (RadonSignedMeasure.toContinuousMapDual (K := K)) := by
  intro φ
  let L₁ : C(K, ℝ) →ₗ[ℝ] ℝ := dualPosLinear φ
  let L₂ : C(K, ℝ) →ₗ[ℝ] ℝ := dualPosLinear φ - φ.toLinearMap
  have hL₁ : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ L₁ f := fun f hf ↦ by
    dsimp [L₁]; rw [dualPosLinear_apply_of_nonneg φ hf]; exact zero_le_dualPosEnvelope φ hf
  have hL₂ : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ L₂ f := fun f hf ↦ by
    change 0 ≤ dualPosLinear φ f - φ f
    rw [dualPosLinear_apply_of_nonneg φ hf, sub_nonneg]
    exact apply_le_dualPosEnvelope φ hf
  obtain ⟨μ₁, hreg₁, hμ₁⟩ := LinearMap.exists_regular_integral_eq L₁ hL₁
  obtain ⟨μ₂, hreg₂, hμ₂⟩ := LinearMap.exists_regular_integral_eq L₂ hL₂
  have : IsFiniteMeasure μ₁ := ⟨isCompact_univ.measure_lt_top⟩
  have : IsFiniteMeasure μ₂ := ⟨isCompact_univ.measure_lt_top⟩
  refine ⟨RadonSignedMeasure.ofMeasure μ₁ - RadonSignedMeasure.ofMeasure μ₂, ?_⟩
  ext f
  rw [← LinearIsometry.coe_toLinearMap, map_sub, LinearIsometry.coe_toLinearMap, _root_.sub_apply,
    RadonSignedMeasure.toContinuousMapDual_ofMeasure,
    RadonSignedMeasure.toContinuousMapDual_ofMeasure, hμ₁ f, hμ₂ f]
  change dualPosLinear φ f - (dualPosLinear φ f - φ f) = φ f
  ring

/-- **Compact Signed Riesz–Markov–Kakutani Representation Theorem**: on any compact metric space
`K`, the strong dual `StrongDual ℝ C(K, ℝ)` is linearly isometric to `RadonSignedMeasure K`. -/
def signedRieszMarkovEquiv : StrongDual ℝ C(K, ℝ) ≃ₗᵢ[ℝ] RadonSignedMeasure K :=
  (LinearIsometryEquiv.ofSurjective
    (RadonSignedMeasure.toContinuousMapDual (K := K))
    RadonSignedMeasure.toContinuousMapDual_surjective).symm

theorem signedRieszMarkovEquiv_symm_apply (μ : RadonSignedMeasure K) :
    signedRieszMarkovEquiv.symm μ = μ.toContinuousMapDual := by
  rw [signedRieszMarkovEquiv]; rfl

theorem signedRieszMarkovEquiv_symm_apply_apply (μ : RadonSignedMeasure K) (f : C(K, ℝ)) :
    signedRieszMarkovEquiv.symm μ f =
      ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart := by
  rw [signedRieszMarkovEquiv_symm_apply, RadonSignedMeasure.toContinuousMapDual_apply]

/-- Integral representation formula for `signedRieszMarkovEquiv φ`. -/
theorem signedRieszMarkovEquiv_apply_integral (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) :
    φ f =
      ∫ x, f x ∂(signedRieszMarkovEquiv φ).toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, f x ∂(signedRieszMarkovEquiv φ).toSignedMeasure.toJordanDecomposition.negPart := by
  have h := congrArg (fun L : StrongDual ℝ C(K, ℝ) ↦ L f)
    (signedRieszMarkovEquiv.symm_apply_apply φ)
  rw [signedRieszMarkovEquiv_symm_apply_apply] at h
  exact h.symm

@[simp]
theorem signedRieszMarkovEquiv_symm_ofMeasure (ρ : Measure K) [IsFiniteMeasure ρ] (f : C(K, ℝ)) :
    signedRieszMarkovEquiv.symm (RadonSignedMeasure.ofMeasure ρ) f = ∫ x, f x ∂ρ := by
  rw [signedRieszMarkovEquiv_symm_apply, RadonSignedMeasure.toContinuousMapDual_ofMeasure]

@[simp]
theorem signedRieszMarkovEquiv_symm_dirac (x : K) (f : C(K, ℝ)) :
    signedRieszMarkovEquiv.symm (RadonSignedMeasure.dirac x) f = f x := by
  rw [signedRieszMarkovEquiv_symm_apply, RadonSignedMeasure.toContinuousMapDual_dirac]

/-- A continuous functional `φ ∈ C(K, ℝ)*` corresponds to a nonnegative measure under
`signedRieszMarkovEquiv` if and only if `φ` is positive on nonnegative continuous functions. -/
theorem signedRieszMarkovEquiv_nonneg_iff (φ : StrongDual ℝ C(K, ℝ)) :
    0 ≤ signedRieszMarkovEquiv φ ↔ ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ φ f := by
  refine ⟨fun hμ f hf ↦ ?_, fun hφ ↦ ?_⟩
  · rw [signedRieszMarkovEquiv_apply_integral φ f,
      RadonSignedMeasure.negPart_eq_zero_of_nonneg hμ, integral_zero_measure, sub_zero]
    exact integral_nonneg fun x ↦ hf x
  · obtain ⟨ρ, hreg, hρ⟩ := LinearMap.exists_regular_integral_eq φ.toLinearMap hφ
    have : IsFiniteMeasure ρ := ⟨isCompact_univ.measure_lt_top⟩
    have heq : signedRieszMarkovEquiv.symm (RadonSignedMeasure.ofMeasure ρ) = φ := by
      ext f; rw [signedRieszMarkovEquiv_symm_ofMeasure, hρ f]; rfl
    have hμ : signedRieszMarkovEquiv φ = RadonSignedMeasure.ofMeasure ρ := by
      rw [← heq, (signedRieszMarkovEquiv (K := K)).apply_symm_apply]
    rw [hμ]
    exact RadonSignedMeasure.ofMeasure_nonneg ρ

/-- A signed measure `μ : RadonSignedMeasure K` is nonnegative if and only if its dual functional
is positive on nonnegative continuous functions. -/
theorem signedRieszMarkovEquiv_symm_nonneg_iff (μ : RadonSignedMeasure K) :
    0 ≤ μ ↔ ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ signedRieszMarkovEquiv.symm μ f := by
  have h := signedRieszMarkovEquiv_nonneg_iff (signedRieszMarkovEquiv.symm μ)
  rwa [(signedRieszMarkovEquiv (K := K)).apply_symm_apply] at h

end RieszMarkov

/-! ### 5. Non-reflexivity for infinite compact metric spaces and concrete witnesses -/

section NonReflexive

/-- Point-mass evaluation `μ ↦ μ {x₀}` as a continuous linear functional on
`RadonSignedMeasure α`. -/
def RadonSignedMeasure.evalSingletonCLM {α : Type*} [MeasurableSpace α] (x₀ : α) :
    StrongDual ℝ (RadonSignedMeasure α) :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ μ {x₀}
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun μ ↦ by
      change ‖μ {x₀}‖ ≤ 1 * ‖μ‖
      rw [Real.norm_eq_abs, one_mul]
      exact μ.abs_apply_le_norm {x₀}

@[simp]
theorem RadonSignedMeasure.evalSingletonCLM_apply {α : Type*} [MeasurableSpace α]
    (x₀ : α) (μ : RadonSignedMeasure α) :
    RadonSignedMeasure.evalSingletonCLM x₀ μ = μ {x₀} := by
  rw [evalSingletonCLM]; rfl

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- On any infinite compact metric space `K`, `C(K, ℝ)` is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual_continuousMap [Infinite K] :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ C(K, ℝ)) := by
  intro hsurj
  obtain ⟨x₀, hx₀⟩ := (@Set.infinite_univ K _).exists_accPt_principal
  let Φ : StrongDual ℝ (StrongDual ℝ C(K, ℝ)) :=
    (RadonSignedMeasure.evalSingletonCLM x₀).comp
      (signedRieszMarkovEquiv (K := K)).toLinearIsometry.toContinuousLinearMap
  obtain ⟨f, hf⟩ := hsurj Φ
  have hf_val (x : K) : f x = ({x₀} : Set K).indicator 1 x := by
    have h1 := congrArg (fun L : StrongDual ℝ (StrongDual ℝ C(K, ℝ)) ↦
      L (signedRieszMarkovEquiv.symm (RadonSignedMeasure.dirac x))) hf
    simpa [Φ, NormedSpace.dual_def,
      RadonSignedMeasure.dirac_apply x (measurableSet_singleton x₀)] using h1
  have hzero_compl : ({x₀}ᶜ : Set K) ⊆ f ⁻¹' {0} := fun x hx ↦ by
    rw [mem_preimage, mem_singleton_iff, hf_val x, indicator_of_notMem hx]
  have hmem_clos : x₀ ∈ closure ({x₀}ᶜ : Set K) := by
    rw [mem_closure_iff_clusterPt]
    simpa [ClusterPt, AccPt, nhdsWithin] using hx₀
  have hfx₀ : f x₀ = 0 :=
    ((isClosed_singleton.preimage f.continuous).closure_subset_iff.mpr hzero_compl) hmem_clos
  have hfx₁ : f x₀ = 1 := by simp [hf_val x₀]
  exact zero_ne_one (hfx₀.symm.trans hfx₁)

/-- On any infinite compact metric space `K`, `StrongDual ℝ C(K, ℝ)` is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual_dual_continuousMap [Infinite K] :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ C(K, ℝ))) := by
  rw [TauCeti.surjective_inclusionInDoubleDual_strongDual_iff]
  exact not_surjective_inclusionInDoubleDual_continuousMap

/-- On any infinite compact metric space `K`, `RadonSignedMeasure K` is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual_radonSignedMeasure [Infinite K] :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (RadonSignedMeasure K)) := by
  have heq := (signedRieszMarkovEquiv (K := K)).toContinuousLinearEquiv
    |>.surjective_inclusionInDoubleDual_iff
  rw [← heq]
  exact not_surjective_inclusionInDoubleDual_dual_continuousMap

end NonReflexive

section Witnesses

/-- Concrete infinite witness: `RadonSignedMeasure unitInterval` is not reflexive, and carries
nontrivial positive and non-positive signed measures. -/
theorem not_surjective_inclusionInDoubleDual_radonSignedMeasure_unitInterval :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (RadonSignedMeasure unitInterval)) ∧
      (0 ≤ RadonSignedMeasure.dirac (0 : unitInterval)) ∧
      ¬ (0 ≤ RadonSignedMeasure.dirac (0 : unitInterval) -
          RadonSignedMeasure.dirac (1 : unitInterval)) := by
  have : Infinite unitInterval := Set.infinite_coe_iff.mpr (Set.Icc_infinite zero_lt_one)
  refine ⟨not_surjective_inclusionInDoubleDual_radonSignedMeasure,
    RadonSignedMeasure.dirac_nonneg 0, fun h ↦ ?_⟩
  have h1 := RadonSignedMeasure.nonneg_iff.mp h {(1 : unitInterval)} (measurableSet_singleton 1)
  rw [RadonSignedMeasure.sub_apply,
    RadonSignedMeasure.dirac_apply 0 (measurableSet_singleton 1),
    RadonSignedMeasure.dirac_apply 1 (measurableSet_singleton 1)] at h1
  have h01 : (0 : unitInterval) ≠ (1 : unitInterval) := by
    intro heq
    have := congrArg Subtype.val heq
    norm_num at this
  simp [h01] at h1
  linarith

/-- Concrete finite contrast witness: on the two-point compact metric space `({0, 1} : Set ℝ)`,
`RadonSignedMeasure ({0, 1} : Set ℝ)` is finite-dimensional and hence reflexive. -/
theorem surjective_inclusionInDoubleDual_radonSignedMeasure_twoPoint :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (RadonSignedMeasure ({(0 : ℝ), 1} : Set ℝ))) := by
  have : CompactSpace ({(0 : ℝ), 1} : Set ℝ) :=
    isCompact_iff_compactSpace.mp (Set.toFinite _).isCompact
  have heq := (signedRieszMarkovEquiv (K := ({(0 : ℝ), 1} : Set ℝ))).toContinuousLinearEquiv
    |>.surjective_inclusionInDoubleDual_iff
  rw [← heq, TauCeti.surjective_inclusionInDoubleDual_strongDual_iff]
  let e : C(({(0 : ℝ), 1} : Set ℝ), ℝ) ≃ₗ[ℝ] (({(0 : ℝ), 1} : Set ℝ) → ℝ) :=
    { toFun := fun f i ↦ f i
      invFun := fun g ↦ ⟨g, continuous_of_discreteTopology⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℝ C(({(0 : ℝ), 1} : Set ℝ), ℝ) := Module.Finite.equiv e.symm
  exact TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

end Witnesses

end MeasureTheory
