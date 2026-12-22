module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ShiftedLatticeSobolev
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.IntegrationLattice

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shift-Averaged Worst-Case Errors for Lattice Rules in Weighted Sobolev Spaces

This module establishes the exact Dick–Kuo–Sloan (2013, Lemma 5.5) formulas for the
shift-averaged squared worst-case error of randomly shifted equal-weight quadrature rules and
rank-one lattice rules in weighted anchored (`c ∈ [0, 1]`) and unanchored first-order mixed
Sobolev spaces on `[0, 1]^d`, for both general subset weights `γ : Finset (Fin d) → ℝ` and
product weights `γ ν = ∏ j ∈ ν, γ₁ j`.

## Main declarations

- `QMC.setIntegral_fract_add_Icc`, `QMC.setIntegral_unitCube_finsetProd`: shift invariance of
  fractional-part integrals on `[0, 1]` and coordinatewise factorization of subset-product
  integrals on `[0, 1]^d`.
- `QMC.anchoredWceConst`, `QMC.anchoredWceConst_def`, `QMC.setIntegral_anchoredKernel1D_right`,
  `QMC.setIntegral_anchoredKernel1D_double`, `QMC.setIntegral_anchoredKernel1D_shift_left`,
  `QMC.setIntegral_anchoredKernel1D_shift_pair`, `QMC.setIntegral_unanchoredKernel1D_right`,
  `QMC.setIntegral_unanchoredKernel1D_double`, `QMC.setIntegral_unanchoredKernel1D_shift_left`,
  `QMC.setIntegral_unanchoredKernel1D_shift_pair`: one-dimensional unit-cube kernel integrals and
  shift-averaged Bernoulli formulas.
- `QMC.norm_equalWeightErrorCLM_sq_of_prod`,
  `QMC.integrableOn_norm_equalWeightErrorCLM_sq_weightedAnchored`,
  `QMC.integrableOn_norm_equalWeightErrorCLM_sq_weightedUnanchored`,
  `QMC.shiftAvgWorstCaseErrorSq_weightedAnchored`,
  `QMC.shiftAvgWorstCaseErrorSq_weightedUnanchored`,
  `QMC.shiftAvgWorstCaseErrorSq_rankOne_weightedAnchored`,
  `QMC.shiftAvgWorstCaseErrorSq_rankOne_weightedUnanchored`,
  `QMC.shiftAvgWorstCaseErrorSq_rankOne_productWeights`: unshifted product-kernel RKHS error
  expansion, integrability, and exact shift-averaged squared worst-case error formulas for
  general and rank-one lattice point sets.

## References

* Huicong Zhong, Xiaobing Feng, *An efficient implementation algorithm for quasi-Monte Carlo
  approximations of high-dimensional integrals*, arXiv:2404.08867 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace
open MeasureTheory Set ContinuousLinearMap InnerProductSpace

namespace QMC

/-! ### 1. Fractional-shift invariance on `[0, 1]` and subset-product Fubini on `[0, 1]^d` -/

section UnitCubeFactorization

private lemma ae_notMem_pair (a b : ℝ) : ∀ᵐ x ∂volume, x ∉ ({a, b} : Set ℝ) := by
  simp only [ae_iff, not_not]
  exact (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume

private lemma fract_add_eq_add_of_mem_Ioo {a Δ : ℝ} (ha : 0 ≤ a)
    (hΔ : Δ ∈ Ioo (0 : ℝ) (1 - a)) : Int.fract (a + Δ) = Δ + a := by
  rw [add_comm a Δ, Int.fract_eq_self]
  exact ⟨by linarith [hΔ.1], by linarith [hΔ.2]⟩

private lemma fract_add_eq_sub_of_mem_Ioo {a Δ : ℝ} (ha1 : a < 1)
    (hΔ : Δ ∈ Ioo (1 - a) 1) : Int.fract (a + Δ) = Δ + (a - 1) := by
  have h1 : Int.fract (a + Δ) = Int.fract ((Δ + (a - 1)) + ((1 : ℤ) : ℝ)) := by
    congr 1; push_cast; ring
  rw [h1, Int.fract_add_intCast, Int.fract_eq_self]
  exact ⟨by linarith [hΔ.1], by linarith [hΔ.2]⟩

private lemma fract_add_ae_left {f : ℝ → ℝ} (t : ℝ) :
    ∀ᵐ Δ ∂volume, Δ ∈ uIoc (0 : ℝ) (1 - Int.fract t) →
      f (Int.fract (t + Δ)) = f (Δ + Int.fract t) := by
  let a := Int.fract t
  have ha0 : 0 ≤ a := Int.fract_nonneg t
  have ha1 : 0 ≤ 1 - a := by linarith [Int.fract_lt_one t]
  refine (ae_notMem_pair 0 (1 - a)).mono fun Δ hΔ hmem ↦ ?_
  rw [Set.uIoc_of_le ha1] at hmem
  have hne : Δ ≠ 1 - a := fun heq ↦ hΔ (by simp [heq])
  have hIoo : Δ ∈ Ioo (0 : ℝ) (1 - a) := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  have ht : Int.fract (t + Δ) = Int.fract (a + Δ) := by
    have hsum : t + Δ = (a + Δ) + (⌊t⌋ : ℝ) := by
      have hf := Int.fract_add_floor t
      dsimp only [a]; linarith
    rw [hsum, Int.fract_add_intCast]
  rw [ht, fract_add_eq_add_of_mem_Ioo ha0 hIoo]

private lemma fract_add_ae_right {f : ℝ → ℝ} (t : ℝ) :
    ∀ᵐ Δ ∂volume, Δ ∈ uIoc (1 - Int.fract t) 1 →
      f (Int.fract (t + Δ)) = f (Δ + (Int.fract t - 1)) := by
  let a := Int.fract t
  have ha1 : a < 1 := Int.fract_lt_one t
  have hle : 1 - a ≤ 1 := by linarith [Int.fract_nonneg t]
  refine (ae_notMem_pair (1 - a) 1).mono fun Δ hΔ hmem ↦ ?_
  rw [Set.uIoc_of_le hle] at hmem
  have hne : Δ ≠ 1 := fun heq ↦ hΔ (by simp [heq])
  have hIoo : Δ ∈ Ioo (1 - a) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  have ht : Int.fract (t + Δ) = Int.fract (a + Δ) := by
    have hsum : t + Δ = (a + Δ) + (⌊t⌋ : ℝ) := by
      have hf := Int.fract_add_floor t
      dsimp only [a]; linarith
    rw [hsum, Int.fract_add_intCast]
  rw [ht, fract_add_eq_sub_of_mem_Ioo ha1 hIoo]

private lemma intervalIntegrable_fract_add_pieces {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (0 : ℝ) 1) volume) (t : ℝ) :
    IntervalIntegrable f volume 0 (Int.fract t) ∧
      IntervalIntegrable f volume (Int.fract t) 1 ∧
      IntervalIntegrable (fun Δ ↦ f (Int.fract (t + Δ))) volume 0 (1 - Int.fract t) ∧
      IntervalIntegrable (fun Δ ↦ f (Int.fract (t + Δ))) volume (1 - Int.fract t) 1 := by
  let a := Int.fract t
  have ha0 : 0 ≤ a := Int.fract_nonneg t
  have ha1 : a < 1 := Int.fract_lt_one t
  have hf0 : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hf
  have hfa1 : IntervalIntegrable f volume a 1 := hf0.mono_set (by
    rw [Set.uIcc_of_le ha1.le, Set.uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha0 le_rfl)
  have hf0a : IntervalIntegrable f volume 0 a := hf0.mono_set (by
    rw [Set.uIcc_of_le ha0, Set.uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ha1.le)
  have hcomp1 : IntervalIntegrable (fun Δ ↦ f (Δ + a)) volume 0 (1 - a) := by
    simpa only [sub_self] using hfa1.comp_add_right a
  have hcomp2 : IntervalIntegrable (fun Δ ↦ f (Δ + (a - 1))) volume (1 - a) 1 := by
    simpa [sub_sub_cancel] using hf0a.comp_add_right (a - 1)
  have hi1 : IntervalIntegrable (fun Δ ↦ f (Int.fract (t + Δ))) volume 0 (1 - a) :=
    hcomp1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      ((fract_add_ae_left (f := f) t).mono fun Δ hΔ hm ↦ (hΔ hm).symm))
  have hi2 : IntervalIntegrable (fun Δ ↦ f (Int.fract (t + Δ))) volume (1 - a) 1 :=
    hcomp2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      ((fract_add_ae_right (f := f) t).mono fun Δ hΔ hm ↦ (hΔ hm).symm))
  exact ⟨hf0a, hfa1, hi1, hi2⟩

private lemma integrableOn_fract_add_Icc {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (0 : ℝ) 1) volume) (t : ℝ) :
    IntegrableOn (fun Δ ↦ f (Int.fract (t + Δ))) (Icc (0 : ℝ) 1) volume := by
  obtain ⟨_, _, hi1, hi2⟩ := intervalIntegrable_fract_add_pieces hf t
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 (hi1.trans hi2)

/-- Shift invariance of unit-interval Lebesgue integration under fractional-part translation:
for any `f` integrable on `[0, 1]` and any `t ∈ ℝ`,
`∫ Δ in [0, 1], f (Int.fract (t + Δ)) = ∫ u in [0, 1], f u`. -/
theorem setIntegral_fract_add_Icc {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (0 : ℝ) 1) volume) (t : ℝ) :
    ∫ Δ in Icc (0 : ℝ) 1, f (Int.fract (t + Δ)) = ∫ u in Icc (0 : ℝ) 1, f u := by
  let a := Int.fract t
  obtain ⟨hf0a, hfa1, hi1, hi2⟩ := intervalIntegrable_fract_add_pieces hf t
  have heq1 : ∫ Δ in (0 : ℝ)..(1 - a), f (Int.fract (t + Δ)) = ∫ u in a..1, f u := by
    rw [intervalIntegral.integral_congr_ae (fract_add_ae_left (f := f) t),
      intervalIntegral.integral_comp_add_right f a]
    simp only [zero_add]
    rw [show 1 - Int.fract t + a = 1 by dsimp only [a]; ring]
  have heq2 : ∫ Δ in (1 - a)..1, f (Int.fract (t + Δ)) = ∫ u in (0 : ℝ)..a, f u := by
    rw [intervalIntegral.integral_congr_ae (fract_add_ae_right (f := f) t),
      intervalIntegral.integral_comp_add_right f (a - 1)]
    rw [show 1 - Int.fract t + (a - 1) = 0 by dsimp only [a]; ring,
      show (1 : ℝ) + (a - 1) = a by ring]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, heq1, heq2, add_comm,
    intervalIntegral.integral_add_adjacent_intervals hf0a hfa1,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

private lemma integrableOn_unitCube_finsetProd :
    ∀ {d : ℕ} (s : Finset (Fin d)) {φ : Fin d → ℝ → ℝ},
      (∀ j ∈ s, IntegrableOn (φ j) (Icc (0 : ℝ) 1) volume) →
      IntegrableOn (fun x : Fin d → ℝ ↦ ∏ j ∈ s, φ j (x j)) (unitCube d) volume
  | 0, s, _, _ => by
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 j
    subst hs
    simpa only [Finset.prod_empty] using integrableOn_unitCube_of_continuousOn continuousOn_const
  | d + 1, s, φ, hφ => by
    let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.succ, Fin.succ_injective d⟩
    let s' : Finset (Fin d) := s.preimage Fin.succ (Fin.succ_injective d).injOn
    let ψ0 : ℝ → ℝ := if (0 : Fin (d + 1)) ∈ s then φ 0 else fun _ ↦ (1 : ℝ)
    let ψtail : (Fin d → ℝ) → ℝ := fun y ↦ ∏ i ∈ s', φ i.succ (y i)
    have hψ0 : IntegrableOn ψ0 (Icc (0 : ℝ) 1) volume := by
      dsimp only [ψ0]
      split_ifs with h0
      · exact hφ 0 h0
      · exact continuousOn_const.integrableOn_Icc
    have hψtail : IntegrableOn ψtail (unitCube d) volume :=
      integrableOn_unitCube_finsetProd s' fun i hi ↦
        hφ i.succ (Finset.mem_preimage.1 hi)
    have hprod : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ ψ0 p.1 * ψtail p.2)
        (Icc (0 : ℝ) 1 ×ˢ unitCube d) (volume.prod volume) := by
      have := hψ0.integrable.mul_prod hψtail.integrable
      rwa [Measure.prod_restrict] at this
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0)
        volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0) ⁻¹'
        (Icc (0 : ℝ) 1 ×ˢ unitCube d) = unitCube (d + 1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero, unitCube_def, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      exact ⟨fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
    have hcomp : IntegrableOn
        ((fun p : ℝ × (Fin d → ℝ) ↦ ψ0 p.1 * ψtail p.2) ∘
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0)
        (unitCube (d + 1)) volume := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).measurableEmbedding).2 hprod
    refine hcomp.congr_fun (fun x _ ↦ ?_) (measurableSet_unitCube (d + 1))
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero]
    have hsplit : s = if (0 : Fin (d + 1)) ∈ s then insert 0 (s'.map emb) else s'.map emb := by
      ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · split_ifs with h0 <;> simp [emb, h0]
      · split_ifs with h0 <;> simp [emb, s']
    by_cases h0 : (0 : Fin (d + 1)) ∈ s
    · have h0_not : (0 : Fin (d + 1)) ∉ s'.map emb := by simp [emb]
      have hψ0_eq : ψ0 (x 0) = φ 0 (x 0) := by simp only [ψ0, h0, ↓reduceIte]
      rw [hψ0_eq]
      conv_rhs => rw [hsplit, ite_eq_left_iff.mpr (fun h ↦ (h h0).elim),
        Finset.prod_insert h0_not, Finset.prod_map]
      rfl
    · have hψ0_eq : ψ0 (x 0) = 1 := by simp only [ψ0, h0, ↓reduceIte]
      rw [hψ0_eq, one_mul]
      conv_rhs => rw [hsplit, ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim), Finset.prod_map]
      rfl

/-- Coordinatewise Fubini factorization for subset-product integrands over the unit cube
`[0, 1]^d`. -/
theorem setIntegral_unitCube_finsetProd :
    ∀ {d : ℕ} (s : Finset (Fin d)) {φ : Fin d → ℝ → ℝ},
      (∀ j ∈ s, IntegrableOn (φ j) (Icc (0 : ℝ) 1) volume) →
      ∫ x in unitCube d, (∏ j ∈ s, φ j (x j)) = ∏ j ∈ s, ∫ t in Icc (0 : ℝ) 1, φ j t
  | 0, s, _, _ => by
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 j
    subst hs
    simp only [Finset.prod_empty, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      volume_unitCube, ENNReal.toReal_one]
  | d + 1, s, φ, hφ => by
    let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.succ, Fin.succ_injective d⟩
    let s' : Finset (Fin d) := s.preimage Fin.succ (Fin.succ_injective d).injOn
    have hint := integrableOn_unitCube_finsetProd s hφ
    rw [setIntegral_unitCube_succ hint]
    have hsplit : s = if (0 : Fin (d + 1)) ∈ s then insert 0 (s'.map emb) else s'.map emb := by
      ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · split_ifs with h0 <;> simp [emb, h0]
      · split_ifs with h0 <;> simp [emb, s']
    by_cases h0 : (0 : Fin (d + 1)) ∈ s
    · have h0_not : (0 : Fin (d + 1)) ∉ s'.map emb := by simp [emb]
      have hfac : ∀ (t : ℝ) (y : Fin d → ℝ),
          ∏ j ∈ s, φ j ((Fin.cons t y : Fin (d + 1) → ℝ) j) =
            φ 0 t * ∏ i ∈ s', φ i.succ (y i) := fun t y ↦ by
        conv_lhs => rw [hsplit, ite_eq_left_iff.mpr (fun h ↦ (h h0).elim),
          Finset.prod_insert h0_not, Finset.prod_map]
        rfl
      simp_rw [hfac, integral_const_mul, intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        setIntegral_unitCube_finsetProd s' fun i hi ↦ hφ i.succ (Finset.mem_preimage.1 hi)]
      conv_rhs => rw [hsplit, ite_eq_left_iff.mpr (fun h ↦ (h h0).elim),
        Finset.prod_insert h0_not, Finset.prod_map]
      rfl
    · have hfac : ∀ (t : ℝ) (y : Fin d → ℝ),
          ∏ j ∈ s, φ j ((Fin.cons t y : Fin (d + 1) → ℝ) j) =
            ∏ i ∈ s', φ i.succ (y i) := fun t y ↦ by
        conv_lhs => rw [hsplit, ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim), Finset.prod_map]
        rfl
      simp_rw [hfac]
      rw [intervalIntegral.integral_const, sub_zero, one_smul,
        setIntegral_unitCube_finsetProd s' fun i hi ↦ hφ i.succ (Finset.mem_preimage.1 hi)]
      conv_rhs => rw [hsplit, ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim), Finset.prod_map]
      rfl

end UnitCubeFactorization

/-! ### 2. One-dimensional kernel integrals and shift-pair Bernoulli formulas -/

section Kernel1DIntegrals

/-- Anchor-dependent constant `c^2 - c + 1 / 3 = ∫_0^1 ∫_0^1 K_c^{\mathrm{anch}}(x, y) dx dy`
appearing in the shift-averaged worst-case error formula for weighted anchored Sobolev spaces. -/
noncomputable def anchoredWceConst (c : ℝ) : ℝ := c ^ 2 - c + 1 / 3

/-- Definitional unfolding of `QMC.anchoredWceConst`. -/
theorem anchoredWceConst_def (c : ℝ) : anchoredWceConst c = c ^ 2 - c + 1 / 3 := by
  rfl

private lemma continuous_uncurry_anchoredKernel1D (c : ℝ) :
    Continuous (Function.uncurry (anchoredKernel1D c)) := by
  have heq : Function.uncurry (anchoredKernel1D c) =
      fun p : ℝ × ℝ ↦ (|p.1 - c| + |p.2 - c| - |p.1 - p.2|) / 2 := by
    ext ⟨x, y⟩; exact anchoredKernel1D_def c x y
  rw [heq]
  exact (((continuous_fst.sub continuous_const).abs.add
    (continuous_snd.sub continuous_const).abs).sub
    (continuous_fst.sub continuous_snd).abs).div_const 2

private lemma intervalIntegral_quad_poly (a b c₂ c₁ c₀ : ℝ) :
    ∫ x in a..b, (c₂ * x ^ 2 + c₁ * x + c₀) =
      (c₂ / 3 * b ^ 3 + c₁ / 2 * b ^ 2 + c₀ * b) -
        (c₂ / 3 * a ^ 3 + c₁ / 2 * a ^ 2 + c₀ * a) := by
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume a b :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable a b
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b :=
    continuous_const.intervalIntegrable a b
  have h0 : ∫ x in a..b, (c₂ * x ^ 2 + c₁ * x + c₀) =
      (∫ x in a..b, (c₂ * x ^ 2 + c₁ * x)) + ∫ _x in a..b, c₀ :=
    intervalIntegral.integral_add (hi2.add hi1) hi0
  have h1 : ∫ x in a..b, (c₂ * x ^ 2 + c₁ * x) =
      (∫ x in a..b, c₂ * x ^ 2) + ∫ x in a..b, c₁ * x :=
    intervalIntegral.integral_add hi2 hi1
  rw [h0, h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, integral_pow 2,
    show (∫ x in a..b, x) = ∫ x in a..b, x ^ 1 by simp, integral_pow 1]
  norm_num; ring

private lemma setIntegral_abs_sub_Icc {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ u in Icc (0 : ℝ) 1, |u - a| = a ^ 2 - a + 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hint : IntervalIntegrable (fun u : ℝ ↦ |u - a|) volume 0 1 :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable 0 1
  have h1 : IntervalIntegrable (fun u : ℝ ↦ |u - a|) volume 0 a :=
    hint.mono_set (by
      rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl ha.2)
  have h2 : IntervalIntegrable (fun u : ℝ ↦ |u - a|) volume a 1 :=
    hint.mono_set (by
      rw [Set.uIcc_of_le ha.2, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha.1 le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have heq1 : ∫ u in (0 : ℝ)..a, |u - a| = ∫ u in (0 : ℝ)..a, ((0 : ℝ) * u ^ 2 + (-1) * u + a) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ha.1] at hu
    rw [abs_of_nonpos (sub_nonpos.2 hu.2)]; ring
  have heq2 : ∫ u in a..1, |u - a| = ∫ u in a..1, ((0 : ℝ) * u ^ 2 + 1 * u + (-a)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ha.2] at hu
    rw [abs_of_nonneg (sub_nonneg.2 hu.1)]; ring
  rw [heq1, heq2, intervalIntegral_quad_poly, intervalIntegral_quad_poly]
  ring

/-- Unit-interval marginal integral of `anchoredKernel1D c x` for `c, x ∈ [0, 1]`. -/
theorem setIntegral_anchoredKernel1D_right {c x : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c x y = (|x - c| + c ^ 2 - c - x ^ 2 + x) / 2 := by
  have hint1 : IntegrableOn (fun _ : ℝ ↦ |x - c|) (Icc (0 : ℝ) 1) volume :=
    continuousOn_const.integrableOn_Icc
  have hint2 : IntegrableOn (fun y : ℝ ↦ |y - c|) (Icc (0 : ℝ) 1) volume :=
    (continuous_id.sub continuous_const).abs.continuousOn.integrableOn_Icc
  have hint12 : IntegrableOn (fun y : ℝ ↦ |x - c| + |y - c|) (Icc (0 : ℝ) 1) volume :=
    hint1.add hint2
  have hint3 : IntegrableOn (fun y : ℝ ↦ |x - y|) (Icc (0 : ℝ) 1) volume :=
    (continuous_const.sub continuous_id).abs.continuousOn.integrableOn_Icc
  have hfn : (fun y : ℝ ↦ anchoredKernel1D c x y) =
      fun y ↦ (|x - c| + |y - c| - |x - y|) * (2 : ℝ)⁻¹ :=
    funext fun y ↦ by rw [anchoredKernel1D_def, div_eq_mul_inv]
  have hswap : ∫ y in Icc (0 : ℝ) 1, |x - y| = ∫ y in Icc (0 : ℝ) 1, |y - x| :=
    setIntegral_congr_fun measurableSet_Icc fun y _ ↦ abs_sub_comm x y
  rw [hfn, integral_mul_const, integral_sub hint12 hint3, integral_add hint1 hint2,
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one,
    one_mul, setIntegral_abs_sub_Icc hc, hswap, setIntegral_abs_sub_Icc hx]
  ring

/-- Double `[0, 1]^2` integral of the anchored one-dimensional Sobolev kernel:
`∫ x in [0, 1], ∫ y in [0, 1], anchoredKernel1D c x y = anchoredWceConst c` for `c ∈ [0, 1]`. -/
theorem setIntegral_anchoredKernel1D_double {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c x y = anchoredWceConst c := by
  have hcongr : EqOn (fun x : ℝ ↦ ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c x y)
      (fun x : ℝ ↦ (|x - c| + (c ^ 2 - c) + (-x ^ 2 + x)) * (2 : ℝ)⁻¹) (Icc (0 : ℝ) 1) :=
    fun x hx ↦ by dsimp only; rw [setIntegral_anchoredKernel1D_right hc hx]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  have hint1 : IntegrableOn (fun x : ℝ ↦ |x - c|) (Icc (0 : ℝ) 1) volume :=
    (continuous_id.sub continuous_const).abs.continuousOn.integrableOn_Icc
  have hint2 : IntegrableOn (fun _ : ℝ ↦ c ^ 2 - c) (Icc (0 : ℝ) 1) volume :=
    continuousOn_const.integrableOn_Icc
  have hint12 : IntegrableOn (fun x : ℝ ↦ |x - c| + (c ^ 2 - c)) (Icc (0 : ℝ) 1) volume :=
    hint1.add hint2
  have hint3 : IntegrableOn (fun x : ℝ ↦ -x ^ 2 + x) (Icc (0 : ℝ) 1) volume :=
    ((continuous_pow 2).neg.add continuous_id).continuousOn.integrableOn_Icc
  have hint_poly : ∫ x in Icc (0 : ℝ) 1, (-x ^ 2 + x) = 1 / 6 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hq : ∫ x in (0 : ℝ)..1, (-x ^ 2 + x) =
        ∫ x in (0 : ℝ)..1, ((-1 : ℝ) * x ^ 2 + 1 * x + 0) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hq, intervalIntegral_quad_poly]; ring
  rw [integral_mul_const, integral_add hint12 hint3, integral_add hint1 hint2,
    setIntegral_abs_sub_Icc hc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero,
    max_eq_left zero_le_one, one_mul, hint_poly, anchoredWceConst_def]
  ring

/-- Shift-averaged marginal `[0, 1]` integral of `anchoredKernel1D c` for `c ∈ [0, 1]`. -/
theorem setIntegral_anchoredKernel1D_shift_left {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ∫ Δ in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c (Int.fract (x + Δ)) y =
      anchoredWceConst c := by
  let g : ℝ → ℝ := fun u ↦ ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c u y
  have hg_cont : Continuous (fun u : ℝ ↦ (|u - c| + c ^ 2 - c - u ^ 2 + u) / 2) :=
    (((((continuous_id.sub continuous_const).abs.add continuous_const).sub
      continuous_const).sub (continuous_pow 2)).add continuous_id).div_const 2
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) volume :=
    hg_cont.continuousOn.integrableOn_Icc.congr_fun
      (fun u hu ↦ (setIntegral_anchoredKernel1D_right hc hu).symm) measurableSet_Icc
  change ∫ Δ in Icc (0 : ℝ) 1, g (Int.fract (x + Δ)) = anchoredWceConst c
  rw [setIntegral_fract_add_Icc hg_int x]
  exact setIntegral_anchoredKernel1D_double hc

private lemma bernoulliFun_two_fract_sub_comm (x y : ℝ) :
    bernoulliFun 2 (Int.fract (y - x)) = bernoulliFun 2 (Int.fract (x - y)) := by
  by_cases h0 : Int.fract (y - x) = 0
  · have h0' : Int.fract (x - y) = 0 := by
      rw [show x - y = -(y - x) by ring, Int.fract_neg_eq_zero]
      exact h0
    rw [h0, h0']
  · have h1 : Int.fract (x - y) = 1 - Int.fract (y - x) := by
      rw [show x - y = -(y - x) by ring]
      exact Int.fract_neg h0
    rw [h1, bernoulliFun_eval_one_sub]
    norm_num

private lemma intervalIntegrable_split_one_sub {f : ℝ → ℝ} (hf : Measurable f)
    (hbd : ∀ u ∈ Icc (0 : ℝ) 1, ‖f u‖ ≤ (2 : ℝ)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IntervalIntegrable f volume 0 (1 - δ) ∧ IntervalIntegrable f volume (1 - δ) 1 := by
  have hint_all : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (Integrable.mono' (integrableOn_const (C := (2 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
        hf.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hbd))
  refine ⟨hint_all.mono_set ?_, hint_all.mono_set ?_⟩
  · rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by linarith) (by linarith)
  · rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by linarith) le_rfl

private lemma fract_add_shift_rel (x y Δ : ℝ) :
    Int.fract (y + Δ) = Int.fract (Int.fract (x + Δ) + Int.fract (y - x)) := by
  have hsum : y + Δ = (Int.fract (x + Δ) + Int.fract (y - x)) +
      ((⌊x + Δ⌋ + ⌊y - x⌋ : ℤ) : ℝ) := by
    have h1 := Int.fract_add_floor (x + Δ)
    have h2 := Int.fract_add_floor (y - x)
    push_cast; linarith
  rw [hsum, Int.fract_add_intCast]

private lemma setIntegral_abs_id_sub_fract_add {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∫ u in Icc (0 : ℝ) 1, |u - Int.fract (u + δ)| = 2 * (δ - δ ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hmeas : Measurable (fun u : ℝ ↦ |u - Int.fract (u + δ)|) :=
    continuous_abs.measurable.comp
      (measurable_id.sub (measurable_fract.comp (measurable_id.add_const δ)))
  have hle2 : ∀ u ∈ Icc (0 : ℝ) 1, ‖|u - Int.fract (u + δ)|‖ ≤ (2 : ℝ) := fun u hu ↦ by
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_sub_le_iff.2 ⟨by linarith [hu.2, Int.fract_nonneg (u + δ)],
      by linarith [hu.1, Int.fract_lt_one (u + δ)]⟩
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_split_one_sub hmeas hle2 hδ0 hδ1
  have hae1 : ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) (1 - δ) → |u - Int.fract (u + δ)| = δ := by
    refine (ae_notMem_pair 0 (1 - δ)).mono fun u hu hm ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hm
    have hu' : u ∈ Ioo (0 : ℝ) (1 - δ) := ⟨hm.1, lt_of_le_of_ne hm.2 fun h ↦ hu (by simp [h])⟩
    rw [add_comm u δ, fract_add_eq_add_of_mem_Ioo hδ0 hu',
      show u - (u + δ) = -δ by ring, abs_neg, abs_of_nonneg hδ0]
  have hae2 : ∀ᵐ u ∂volume, u ∈ uIoc (1 - δ) 1 → |u - Int.fract (u + δ)| = 1 - δ := by
    refine (ae_notMem_pair (1 - δ) 1).mono fun u hu hm ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hm
    have hu' : u ∈ Ioo (1 - δ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 fun h ↦ hu (by simp [h])⟩
    rw [add_comm u δ, fract_add_eq_sub_of_mem_Ioo hδ1 hu',
      show u - (u + (δ - 1)) = 1 - δ by ring, abs_of_nonneg (by linarith)]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Shift-averaged pair integral of `anchoredKernel1D c` for `c ∈ [0, 1]`:
`∫ Δ in [0, 1], anchoredKernel1D c (Int.fract (x + Δ)) (Int.fract (y + Δ))` equals
`bernoulliFun 2 (Int.fract (x - y)) + anchoredWceConst c`. -/
theorem setIntegral_anchoredKernel1D_shift_pair {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    ∫ Δ in Icc (0 : ℝ) 1, anchoredKernel1D c (Int.fract (x + Δ)) (Int.fract (y + Δ)) =
      bernoulliFun 2 (Int.fract (x - y)) + anchoredWceConst c := by
  let δ := Int.fract (y - x)
  have hδ0 : 0 ≤ δ := Int.fract_nonneg (y - x)
  have hδ1 : δ < 1 := Int.fract_lt_one (y - x)
  have hcongr : (fun Δ : ℝ ↦ anchoredKernel1D c (Int.fract (x + Δ)) (Int.fract (y + Δ))) =
      fun Δ ↦ anchoredKernel1D c (Int.fract (x + Δ)) (Int.fract (Int.fract (x + Δ) + δ)) :=
    funext fun Δ ↦ by rw [fract_add_shift_rel x y Δ]
  let g : ℝ → ℝ := fun u ↦ anchoredKernel1D c u (Int.fract (u + δ))
  have hg_meas : Measurable g :=
    (continuous_uncurry_anchoredKernel1D c).measurable.comp
      (measurable_id.prodMk (measurable_fract.comp (measurable_id.add_const δ)))
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) volume := by
    refine Integrable.mono'
      (integrableOn_const (C := (2 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
      hg_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, anchoredKernel1D_def]
    have h1 : |u - c| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hu.2, hc.1], by linarith [hu.1, hc.2]⟩
    have h2 : |Int.fract (u + δ) - c| ≤ 1 := abs_sub_le_iff.2
      ⟨by linarith [Int.fract_lt_one (u + δ), hc.1], by linarith [Int.fract_nonneg (u + δ), hc.2]⟩
    have h3 : |u - Int.fract (u + δ)| ≤ 1 := abs_sub_le_iff.2
      ⟨by linarith [hu.2, Int.fract_nonneg (u + δ)], by linarith [hu.1, Int.fract_lt_one (u + δ)]⟩
    rw [abs_div, abs_two]
    have htri := abs_sub_le (|u - c| + |Int.fract (u + δ) - c|) 0 |u - Int.fract (u + δ)|
    have htri2 := abs_add_le |u - c| |Int.fract (u + δ) - c|
    simp only [sub_zero, zero_sub, abs_neg, abs_abs] at htri htri2
    linarith
  rw [hcongr]
  change ∫ Δ in Icc (0 : ℝ) 1, g (Int.fract (x + Δ)) = _
  rw [setIntegral_fract_add_Icc hg_int x]
  have hint1 : IntegrableOn (fun u : ℝ ↦ |u - c|) (Icc (0 : ℝ) 1) volume :=
    (continuous_id.sub continuous_const).abs.continuousOn.integrableOn_Icc
  have hint2 : IntegrableOn (fun u : ℝ ↦ |Int.fract (δ + u) - c|) (Icc (0 : ℝ) 1) volume :=
    integrableOn_fract_add_Icc hint1 δ
  have hint12 : IntegrableOn (fun u : ℝ ↦ |u - c| + |Int.fract (δ + u) - c|)
      (Icc (0 : ℝ) 1) volume := hint1.add hint2
  have hmeas_diff : Measurable (fun u : ℝ ↦ |u - Int.fract (u + δ)|) :=
    continuous_abs.measurable.comp
      (measurable_id.sub (measurable_fract.comp (measurable_id.add_const δ)))
  have hint3 : IntegrableOn (fun u : ℝ ↦ |u - Int.fract (u + δ)|) (Icc (0 : ℝ) 1) volume := by
    refine Integrable.mono'
      (integrableOn_const (C := (2 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
      hmeas_diff.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_sub_le_iff.2 ⟨by linarith [hu.2, Int.fract_nonneg (u + δ)],
      by linarith [hu.1, Int.fract_lt_one (u + δ)]⟩
  have hg_eq : g = fun u ↦ (|u - c| + |Int.fract (δ + u) - c| - |u - Int.fract (u + δ)|) *
      (2 : ℝ)⁻¹ := funext fun u ↦ by
    dsimp only [g]
    rw [anchoredKernel1D_def, add_comm δ u, div_eq_mul_inv]
  change ∫ u in Icc (0 : ℝ) 1, g u = _
  rw [hg_eq, integral_mul_const, integral_sub hint12 hint3, integral_add hint1 hint2,
    setIntegral_fract_add_Icc hint1 δ, setIntegral_abs_sub_Icc hc,
    setIntegral_abs_id_sub_fract_add hδ0 hδ1, ← bernoulliFun_two_fract_sub_comm x y]
  dsimp only [δ]
  rw [bernoulliFun_two, anchoredWceConst_def]
  ring

/-- Unit-interval marginal integral of `unanchoredKernel1D x` vanishes identically for
`x ∈ [0, 1]`. -/
theorem setIntegral_unanchoredKernel1D_right {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in Icc (0 : ℝ) 1, unanchoredKernel1D x y = 0 := by
  have hcongr : EqOn (fun y : ℝ ↦ unanchoredKernel1D x y)
      (fun y ↦ (1 / 2 : ℝ) * bernoulliFun 2 |x - y| + (x - 1 / 2) * (y - 1 / 2))
      (Icc (0 : ℝ) 1) := fun y hy ↦ unanchoredKernel1D_eq_bernoulli hx hy
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  have hint1 : IntegrableOn (fun y : ℝ ↦ (1 / 2 : ℝ) * bernoulliFun 2 |x - y|)
      (Icc (0 : ℝ) 1) volume :=
    (continuous_const.mul ((continuous_bernoulliFun (k := 2)).comp
      (continuous_const.sub continuous_id).abs)).continuousOn.integrableOn_Icc
  have hint2 : IntegrableOn (fun y : ℝ ↦ (x - 1 / 2) * (y - 1 / 2)) (Icc (0 : ℝ) 1) volume :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn.integrableOn_Icc
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hlin : ∫ y in Icc (0 : ℝ) 1, (y - 1 / 2) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hq : ∫ y in (0 : ℝ)..1, (y - 1 / 2) =
        ∫ y in (0 : ℝ)..1, ((0 : ℝ) * y ^ 2 + 1 * y + (-1 / 2)) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hq, intervalIntegral_quad_poly]; ring
  have hbern : ∫ y in Icc (0 : ℝ) 1, bernoulliFun 2 |x - y| = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcont : Continuous (fun y : ℝ ↦ bernoulliFun 2 |x - y|) :=
      (continuous_bernoulliFun (k := 2)).comp (continuous_const.sub continuous_id).abs
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ bernoulliFun 2 |x - y|) volume 0 x :=
      hcont.intervalIntegrable 0 x
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ bernoulliFun 2 |x - y|) volume x 1 :=
      hcont.intervalIntegrable x 1
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have heq1 : ∫ y in (0 : ℝ)..x, bernoulliFun 2 |x - y| =
        ∫ y in (0 : ℝ)..x, ((1 : ℝ) * y ^ 2 + (-2 * x + 1) * y + (x ^ 2 - x + 1 / 6)) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hy
      rw [abs_of_nonneg (sub_nonneg.2 hy.2), bernoulliFun_two]; ring
    have heq2 : ∫ y in x..1, bernoulliFun 2 |x - y| =
        ∫ y in x..1, ((1 : ℝ) * y ^ 2 + (-2 * x - 1) * y + (x ^ 2 + x + 1 / 6)) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx.2] at hy
      rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hy.1), bernoulliFun_two]; ring
    rw [heq1, heq2, intervalIntegral_quad_poly, intervalIntegral_quad_poly]
    ring
  rw [hbern, hlin]; ring

/-- Double `[0, 1]^2` integral of `unanchoredKernel1D` vanishes identically. -/
theorem setIntegral_unanchoredKernel1D_double :
    ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, unanchoredKernel1D x y = 0 := by
  have hzero : EqOn (fun x : ℝ ↦ ∫ y in Icc (0 : ℝ) 1, unanchoredKernel1D x y)
      (fun _ ↦ (0 : ℝ)) (Icc (0 : ℝ) 1) :=
    fun _ hx ↦ setIntegral_unanchoredKernel1D_right hx
  rw [setIntegral_congr_fun measurableSet_Icc hzero, integral_zero]

/-- Shift-averaged marginal `[0, 1]` integral of `unanchoredKernel1D` vanishes identically. -/
theorem setIntegral_unanchoredKernel1D_shift_left (x : ℝ) :
    ∫ Δ in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, unanchoredKernel1D (Int.fract (x + Δ)) y = 0 := by
  have hzero : (fun Δ : ℝ ↦ ∫ y in Icc (0 : ℝ) 1, unanchoredKernel1D (Int.fract (x + Δ)) y) =
      fun _ ↦ (0 : ℝ) := funext fun Δ ↦
    setIntegral_unanchoredKernel1D_right ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [hzero, integral_zero]

private lemma unanchoredKernel1D_eq_clamp (x y : ℝ) :
    unanchoredKernel1D x y =
      unanchoredKernel1D (max 0 (min 1 x)) (max 0 (min 1 y)) := by
  have hfeat : ∀ z t : ℝ, unanchoredFeature1D z t = unanchoredFeature1D (max 0 (min 1 z)) t :=
    fun z t ↦ by
      have h : max 0 (min 1 (max 0 (min 1 z))) = max 0 (min 1 z) := by
        have h0 : 0 ≤ max (0 : ℝ) (min 1 z) := le_max_left 0 _
        have h1 : max (0 : ℝ) (min 1 z) ≤ 1 := max_le zero_le_one (min_le_left 1 z)
        rw [min_eq_right h1, max_eq_right h0]
      simp only [unanchoredFeature1D_def, h]
  simp only [unanchoredKernel1D_def, ← hfeat]

private lemma continuous_uncurry_unanchoredKernel1D :
    Continuous (Function.uncurry unanchoredKernel1D) := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Icc (0 : ℝ) 1 := fun u ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩
  have heq : Function.uncurry unanchoredKernel1D = fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * bernoulliFun 2 |clamp p.1 - clamp p.2| +
        (clamp p.1 - 1 / 2) * (clamp p.2 - 1 / 2) := by
    ext ⟨x, y⟩
    dsimp only [Function.uncurry]
    rw [unanchoredKernel1D_eq_clamp x y,
      unanchoredKernel1D_eq_bernoulli (hclamp_mem x) (hclamp_mem y)]
  rw [heq]
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * bernoulliFun 2 |clamp p.1 - clamp p.2|) :=
    continuous_const.mul ((continuous_bernoulliFun (k := 2)).comp
      ((hclamp_cont.comp continuous_fst).sub (hclamp_cont.comp continuous_snd)).abs)
  have h2 : Continuous (fun p : ℝ × ℝ ↦ (clamp p.1 - 1 / 2) * (clamp p.2 - 1 / 2)) :=
    ((hclamp_cont.comp continuous_fst).sub continuous_const).mul
      ((hclamp_cont.comp continuous_snd).sub continuous_const)
  exact h1.add h2

private lemma setIntegral_sub_half_mul_fract_sub_half {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∫ u in Icc (0 : ℝ) 1, (u - 1 / 2) * (Int.fract (u + δ) - 1 / 2) =
      (1 / 2 : ℝ) * bernoulliFun 2 δ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hmeas : Measurable (fun u : ℝ ↦ (u - 1 / 2) * (Int.fract (u + δ) - 1 / 2)) :=
    (measurable_id.sub_const _).mul
      ((measurable_fract.comp (measurable_id.add_const δ)).sub_const _)
  have hbd : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖(u - 1 / 2) * (Int.fract (u + δ) - 1 / 2)‖ ≤ (2 : ℝ) := fun u hu ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |u - 1 / 2| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h2 : |Int.fract (u + δ) - 1 / 2| ≤ 1 := abs_sub_le_iff.2
      ⟨by linarith [Int.fract_lt_one (u + δ)], by linarith [Int.fract_nonneg (u + δ)]⟩
    nlinarith [abs_nonneg (u - 1 / 2), abs_nonneg (Int.fract (u + δ) - 1 / 2)]
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_split_one_sub hmeas hbd hδ0 hδ1
  have hae1 : ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) (1 - δ) →
      (u - 1 / 2) * (Int.fract (u + δ) - 1 / 2) =
        (1 : ℝ) * u ^ 2 + (δ - 1) * u + (1 / 4 - δ / 2) := by
    refine (ae_notMem_pair 0 (1 - δ)).mono fun u hu hm ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hm
    have hu' : u ∈ Ioo (0 : ℝ) (1 - δ) := ⟨hm.1, lt_of_le_of_ne hm.2 fun h ↦ hu (by simp [h])⟩
    rw [add_comm u δ, fract_add_eq_add_of_mem_Ioo hδ0 hu']; ring
  have hae2 : ∀ᵐ u ∂volume, u ∈ uIoc (1 - δ) 1 →
      (u - 1 / 2) * (Int.fract (u + δ) - 1 / 2) =
        (1 : ℝ) * u ^ 2 + (δ - 2) * u + (3 / 4 - δ / 2) := by
    refine (ae_notMem_pair (1 - δ) 1).mono fun u hu hm ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hm
    have hu' : u ∈ Ioo (1 - δ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 fun h ↦ hu (by simp [h])⟩
    rw [add_comm u δ, fract_add_eq_sub_of_mem_Ioo hδ1 hu']; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral_quad_poly, intervalIntegral_quad_poly, bernoulliFun_two]
  ring

/-- Shift-averaged pair integral of `unanchoredKernel1D`:
`∫ Δ in [0, 1], unanchoredKernel1D (Int.fract (x + Δ)) (Int.fract (y + Δ))` equals
`bernoulliFun 2 (Int.fract (x - y))`. -/
theorem setIntegral_unanchoredKernel1D_shift_pair (x y : ℝ) :
    ∫ Δ in Icc (0 : ℝ) 1, unanchoredKernel1D (Int.fract (x + Δ)) (Int.fract (y + Δ)) =
      bernoulliFun 2 (Int.fract (x - y)) := by
  let δ := Int.fract (y - x)
  have hδ0 : 0 ≤ δ := Int.fract_nonneg (y - x)
  have hδ1 : δ < 1 := Int.fract_lt_one (y - x)
  have hcongr : (fun Δ : ℝ ↦ unanchoredKernel1D (Int.fract (x + Δ)) (Int.fract (y + Δ))) =
      fun Δ ↦ unanchoredKernel1D (Int.fract (x + Δ)) (Int.fract (Int.fract (x + Δ) + δ)) :=
    funext fun Δ ↦ by rw [fract_add_shift_rel x y Δ]
  let g : ℝ → ℝ := fun u ↦ unanchoredKernel1D u (Int.fract (u + δ))
  have hg_meas : Measurable g :=
    continuous_uncurry_unanchoredKernel1D.measurable.comp
      (measurable_id.prodMk (measurable_fract.comp (measurable_id.add_const δ)))
  have hmem_Icc : ∀ u : ℝ, Int.fract (u + δ) ∈ Icc (0 : ℝ) 1 :=
    fun u ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hbd_g : ∀ u ∈ Icc (0 : ℝ) 1, ‖g u‖ ≤ (2 : ℝ) := fun u hu ↦ by
    dsimp only [g]
    rw [unanchoredKernel1D_eq_bernoulli hu (hmem_Icc u), Real.norm_eq_abs, bernoulliFun_two]
    set t := |u - Int.fract (u + δ)|
    have ht0 : 0 ≤ t := abs_nonneg _
    have ht1 : t ≤ 1 := abs_sub_le_iff.2
      ⟨by linarith [hu.2, Int.fract_nonneg (u + δ)], by linarith [hu.1, Int.fract_lt_one (u + δ)]⟩
    have hb_bd : |t ^ 2 - t + 6⁻¹| ≤ 1 :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hlin_bd : |(u - 1 / 2) * (Int.fract (u + δ) - 1 / 2)| ≤ 1 := by
      rw [abs_mul]
      have h1 : |u - 1 / 2| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h2 : |Int.fract (u + δ) - 1 / 2| ≤ 1 := abs_sub_le_iff.2
        ⟨by linarith [Int.fract_lt_one (u + δ)], by linarith [Int.fract_nonneg (u + δ)]⟩
      nlinarith [abs_nonneg (u - 1 / 2), abs_nonneg (Int.fract (u + δ) - 1 / 2)]
    have htri := abs_add_le ((1 / 2 : ℝ) * (t ^ 2 - t + 6⁻¹))
      ((u - 1 / 2) * (Int.fract (u + δ) - 1 / 2))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    linarith
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) volume :=
    Integrable.mono'
      (integrableOn_const (C := (2 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
      hg_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hbd_g)
  rw [hcongr]
  change ∫ Δ in Icc (0 : ℝ) 1, g (Int.fract (x + Δ)) = _
  rw [setIntegral_fract_add_Icc hg_int x]
  have hae_g : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)),
      g u = (1 / 2 : ℝ) * bernoulliFun 2 δ + (u - 1 / 2) * (Int.fract (u + δ) - 1 / 2) := by
    have hae1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by
      simp only [ae_iff, not_not]; exact measure_singleton 1
    refine (ae_restrict_iff' measurableSet_Icc).2 (hae1.mono fun u hu1 huIcc ↦ ?_)
    have hu1' : u < 1 := lt_of_le_of_ne huIcc.2 hu1
    dsimp only [g]
    rw [unanchoredKernel1D_eq_bernoulli huIcc (hmem_Icc u)]
    congr 2
    by_cases hlt : u + δ < 1
    · have hfr : Int.fract (u + δ) = u + δ :=
        Int.fract_eq_self.2 ⟨by linarith [huIcc.1], hlt⟩
      rw [hfr, show u - (u + δ) = -δ by ring, abs_neg, abs_of_nonneg hδ0]
    · have hle : 1 ≤ u + δ := le_of_not_gt hlt
      have hfr : Int.fract (u + δ) = u + δ - 1 := by
        have h1 : Int.fract (u + δ) = Int.fract ((u + δ - 1) + ((1 : ℤ) : ℝ)) := by
          congr 1; push_cast; ring
        rw [h1, Int.fract_add_intCast, Int.fract_eq_self]
        exact ⟨by linarith, by linarith⟩
      rw [hfr, show u - (u + δ - 1) = 1 - δ by ring, abs_of_nonneg (by linarith),
        bernoulliFun_eval_one_sub]
      norm_num
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ) * bernoulliFun 2 δ)
      (Icc (0 : ℝ) 1) volume := continuousOn_const.integrableOn_Icc
  have hint_lin : IntegrableOn (fun u : ℝ ↦ (u - 1 / 2) * (Int.fract (u + δ) - 1 / 2))
      (Icc (0 : ℝ) 1) volume := by
    refine Integrable.mono'
      (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
      ((measurable_id.sub_const _).mul
        ((measurable_fract.comp (measurable_id.add_const δ)).sub_const _)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |u - 1 / 2| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h2 : |Int.fract (u + δ) - 1 / 2| ≤ 1 := abs_sub_le_iff.2
      ⟨by linarith [Int.fract_lt_one (u + δ)], by linarith [Int.fract_nonneg (u + δ)]⟩
    nlinarith [abs_nonneg (u - 1 / 2), abs_nonneg (Int.fract (u + δ) - 1 / 2)]
  change ∫ u in Icc (0 : ℝ) 1, g u = _
  rw [integral_congr_ae hae_g, integral_add hint_const hint_lin, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, one_mul,
    setIntegral_sub_half_mul_fract_sub_half hδ0 hδ1, ← bernoulliFun_two_fract_sub_comm x y]
  ring

end Kernel1DIntegrals

/-! ### 3. Integrability and shift-averaged worst-case error formulas -/

section ShiftAveragedWCE

private lemma continuous_clamped_marginal_1D {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1)) :
    Continuous (fun u : ℝ ↦ ∫ t in Icc (0 : ℝ) 1, K1 (max 0 (min 1 u)) t) := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Icc (0 : ℝ) 1 := fun u ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hK1.continuousOn
  refine continuous_of_dominated (bound := fun _ : ℝ ↦ C) ?_ ?_ ?_ ?_
  · intro u
    exact ((hK1.comp (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
      measurableSet_Icc)
  · intro u
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_
    exact hC (clamp u, t) ⟨hclamp_mem u, ht⟩
  · exact integrableOn_const (C := C) (hs := isCompact_Icc.measure_lt_top.ne)
  · exact Filter.Eventually.of_forall fun t ↦
      hK1.comp (hclamp_cont.prodMk continuous_const)

private lemma integrableOn_shift_left_1D {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1)) (a : ℝ) :
    IntegrableOn (fun δ : ℝ ↦ ∫ t in Icc (0 : ℝ) 1, K1 (Int.fract (a + δ)) t)
      (Icc (0 : ℝ) 1) volume := by
  let h : ℝ → ℝ := fun u ↦ ∫ t in Icc (0 : ℝ) 1, K1 (max 0 (min 1 u)) t
  have hh_cont : Continuous h := continuous_clamped_marginal_1D hK1
  have hclamp : ∀ δ : ℝ, (∫ t in Icc (0 : ℝ) 1, K1 (Int.fract (a + δ)) t) =
      h (Int.fract (a + δ)) := fun δ ↦ by
    have h0 : 0 ≤ Int.fract (a + δ) := Int.fract_nonneg _
    have h1 : Int.fract (a + δ) ≤ 1 := (Int.fract_lt_one _).le
    dsimp only [h]
    rw [min_eq_right h1, max_eq_right h0]
  simp_rw [hclamp]
  exact integrableOn_fract_add_Icc hh_cont.continuousOn.integrableOn_Icc a

private lemma integrableOn_shift_pair_1D {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1)) (a b : ℝ) :
    IntegrableOn (fun δ : ℝ ↦ K1 (Int.fract (a + δ)) (Int.fract (b + δ)))
      (Icc (0 : ℝ) 1) volume := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hK1.continuousOn
  have hmeas : Measurable (fun δ : ℝ ↦ K1 (Int.fract (a + δ)) (Int.fract (b + δ))) :=
    hK1.measurable.comp ((measurable_fract.comp (measurable_id.const_add a)).prodMk
      (measurable_fract.comp (measurable_id.const_add b)))
  refine Integrable.mono'
    (integrableOn_const (C := C) (hs := isCompact_Icc.measure_lt_top.ne))
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun δ ↦ ?_)
  exact hC (Int.fract (a + δ), Int.fract (b + δ))
    (Set.mk_mem_prod ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

private lemma integrableOn_marginal_prod {d : ℕ} {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1)) (ν : Finset (Fin d)) :
    IntegrableOn (fun z : Fin d → ℝ ↦ ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, K1 (z j) y)
      (unitCube d) volume := by
  let h : ℝ → ℝ := fun u ↦ ∫ t in Icc (0 : ℝ) 1, K1 (max 0 (min 1 u)) t
  have hcont : Continuous (fun z : Fin d → ℝ ↦ ∏ j ∈ ν, h (z j)) :=
    continuous_finsetProd ν fun j _ ↦ (continuous_clamped_marginal_1D hK1).comp (continuous_apply j)
  refine hcont.continuousOn.integrableOn_compact (isCompact_unitCube d) |>.congr_fun
    (fun z hz ↦ ?_) (measurableSet_unitCube d)
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj := hz j (Set.mem_univ j)
  dsimp only [h]
  rw [min_eq_right hj.2, max_eq_right hj.1]

private lemma integrableOn_prod_K1 {d : ℕ} {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1)) (ν : Finset (Fin d)) (x : Fin d → ℝ) :
    IntegrableOn (fun y : Fin d → ℝ ↦ ∏ j ∈ ν, K1 (x j) (y j)) (unitCube d) volume :=
  (continuous_finsetProd ν fun j _ ↦
    (hK1.comp (continuous_const.prodMk continuous_id)).comp (continuous_apply j)).continuousOn
    |>.integrableOn_compact (isCompact_unitCube d)

/-- Exact RKHS squared worst-case error expansion for an equal-weight quadrature rule under any
product-sum reproducing kernel `∑ ν, γ ν * ∏ j ∈ ν, K1 (x j) (y j)` with continuous `K1`. -/
theorem norm_equalWeightErrorCLM_sq_of_prod {n d : ℕ}
    {γ : Finset (Fin d) → ℝ} {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1))
    (hk : Matrix.PosSemidef
      (fun x y : Fin d → ℝ ↦ ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (x j) (y j)))
    (hInt : Integrable hk.kolmogorovFeature (volume.restrict (unitCube d)))
    (Q : Fin n → Fin d → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    ‖equalWeightErrorCLM hμ Q‖ ^ 2 =
      (∑ ν : Finset (Fin d),
          γ ν * ∏ _j ∈ ν, ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, K1 z y) -
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, (∫ y in Icc (0 : ℝ) 1, K1 (Q i j) y) +
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, K1 (Q i j) (Q l j) := by
  intro _ hμ
  rw [equalWeightErrorCLM_def, hk.norm_quadratureErrorCLM_kernelMeanEmbedding_sq hInt Q
    (fun _ ↦ (n : ℝ)⁻¹)]
  have hK1_swap : Continuous (Function.uncurry fun a b : ℝ ↦ K1 b a) := hK1.comp continuous_swap
  have hT1 : (∫ y in unitCube d, ∫ z in unitCube d,
        ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (z j) (y j)) =
      ∑ ν : Finset (Fin d), γ ν *
        ∏ _j ∈ ν, ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, K1 z y := by
    have hinner : ∀ y : Fin d → ℝ, (∫ z in unitCube d,
          ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (z j) (y j)) =
        ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, ∫ z in Icc (0 : ℝ) 1, K1 z (y j) := fun y ↦ by
      rw [integral_finsetSum Finset.univ fun ν _ ↦
        (integrableOn_prod_K1 hK1_swap ν y).const_mul (γ ν)]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      exact setIntegral_unitCube_finsetProd ν fun j _ ↦
        (hK1.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc
    simp_rw [hinner]
    rw [integral_finsetSum Finset.univ fun ν _ ↦
      ((integrableOn_marginal_prod hK1_swap ν).const_mul (γ ν))]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hmar : IntegrableOn (fun y : ℝ ↦ ∫ z in Icc (0 : ℝ) 1, K1 z y)
        (Icc (0 : ℝ) 1) volume :=
      (continuous_clamped_marginal_1D hK1_swap).continuousOn.integrableOn_Icc.congr_fun
        (fun u hu ↦ by dsimp only; rw [min_eq_right hu.2, max_eq_right hu.1]) measurableSet_Icc
    exact setIntegral_unitCube_finsetProd ν (φ := fun _ y ↦ ∫ z in Icc (0 : ℝ) 1, K1 z y)
      fun _ _ ↦ hmar
  have hT2 : (∑ i : Fin n, (n : ℝ)⁻¹ * ∫ y in unitCube d,
        ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (Q i j) (y j)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
        γ ν * ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, K1 (Q i j) y := by
    rw [← Finset.mul_sum]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_finsetSum Finset.univ fun ν _ ↦
      (integrableOn_prod_K1 hK1 ν (Q i)).const_mul (γ ν)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    exact setIntegral_unitCube_finsetProd ν fun j _ ↦
      (hK1.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc
  have hT3 : (∑ i : Fin n, ∑ l : Fin n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ *
        ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (Q i j) (Q l j)) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
        γ ν * ∏ j ∈ ν, K1 (Q i j) (Q l j) := by
    simp_rw [← sq, ← Finset.mul_sum]
  rw [hT1, hT2, hT3]
  ring

private lemma setIntegral_double_anchoredKernel1D {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, anchoredKernel1D c z y = anchoredWceConst c := by
  have hsym : ∀ y : ℝ, ∫ z in Icc (0 : ℝ) 1, anchoredKernel1D c z y =
      ∫ z in Icc (0 : ℝ) 1, anchoredKernel1D c y z := fun y ↦
    setIntegral_congr_fun measurableSet_Icc fun z _ ↦ anchoredKernel1D_symm c z y
  simp_rw [hsym]
  exact setIntegral_anchoredKernel1D_double hc

private lemma setIntegral_double_unanchoredKernel1D :
    ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, unanchoredKernel1D z y = 0 := by
  have hsym : ∀ y : ℝ, ∫ z in Icc (0 : ℝ) 1, unanchoredKernel1D z y =
      ∫ z in Icc (0 : ℝ) 1, unanchoredKernel1D y z := fun y ↦
    setIntegral_congr_fun measurableSet_Icc fun z _ ↦ unanchoredKernel1D_symm z y
  simp_rw [hsym]
  exact setIntegral_unanchoredKernel1D_double

private lemma integrableOn_shifted_kernel_parts {n d : ℕ}
    {γ : Finset (Fin d) → ℝ} {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1)) (P : Fin n → Fin d → ℝ) (c0 : ℝ) :
    IntegrableOn (fun _ : Fin d → ℝ ↦ c0) (unitCube d) volume ∧
      IntegrableOn
        (fun Δ : Fin d → ℝ ↦ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, K1 (Int.fract (P i j + Δ j)) y)
        (unitCube d) volume ∧
      IntegrableOn
        (fun Δ : Fin d → ℝ ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, K1 (Int.fract (P i j + Δ j)) (Int.fract (P l j + Δ j)))
        (unitCube d) volume := by
  refine ⟨integrableOn_unitCube_of_continuousOn continuousOn_const, ?_, ?_⟩
  · refine Integrable.const_mul ?_ _
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    refine integrable_finsetSum Finset.univ fun ν _ ↦ ?_
    exact (integrableOn_unitCube_finsetProd ν fun j _ ↦
      integrableOn_shift_left_1D hK1 (P i j)).const_mul _
  · refine Integrable.const_mul ?_ _
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    refine integrable_finsetSum Finset.univ fun l _ ↦ ?_
    refine integrable_finsetSum Finset.univ fun ν _ ↦ ?_
    exact (integrableOn_unitCube_finsetProd ν fun j _ ↦
      integrableOn_shift_pair_1D hK1 (P i j) (P l j)).const_mul _

private lemma integrableOn_norm_equalWeightErrorCLM_sq_of_prod {n d : ℕ}
    {γ : Finset (Fin d) → ℝ} {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1))
    (hk : Matrix.PosSemidef
      (fun x y : Fin d → ℝ ↦ ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (x j) (y j)))
    (hInt : Integrable hk.kolmogorovFeature (volume.restrict (unitCube d)))
    (P : Fin n → Fin d → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    IntegrableOn (fun Δ : Fin d → ℝ ↦ ‖equalWeightErrorCLM
      (hk.kernelMeanEmbedding (volume.restrict (unitCube d))) (shiftedPointSet P Δ)‖ ^ 2)
      (unitCube d) volume := by
  intro
  let c0 : ℝ := ∑ ν : Finset (Fin d),
    γ ν * ∏ _j ∈ ν, ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, K1 z y
  have heq : (fun Δ : Fin d → ℝ ↦
        ‖equalWeightErrorCLM (hk.kernelMeanEmbedding (volume.restrict (unitCube d)))
          (shiftedPointSet P Δ)‖ ^ 2) =
      fun Δ ↦ c0 -
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
            γ ν * ∏ j ∈ ν, (∫ y in Icc (0 : ℝ) 1, K1 (Int.fract (P i j + Δ j)) y) +
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
            γ ν * ∏ j ∈ ν, K1 (Int.fract (P i j + Δ j)) (Int.fract (P l j + Δ j)) := by
    ext Δ
    simpa only [shiftedPointSet_apply, shiftedNode_apply] using
      norm_equalWeightErrorCLM_sq_of_prod hK1 hk hInt (shiftedPointSet P Δ)
  obtain ⟨h1, h2, h3⟩ := integrableOn_shifted_kernel_parts (γ := γ) hK1 P c0
  rw [heq]
  exact ((h1.sub h2).add h3).congr_fun
    (fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]) (measurableSet_unitCube d)

private lemma integrableOn_norm_equalWeightErrorCLM_sq_weighted {n d : ℕ}
    {γ : Finset (Fin d) → ℝ} {K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1))
    (hK : K = fun x y : Fin d → ℝ ↦ ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (x j) (y j))
    (hk : Matrix.PosSemidef K)
    (hInt : Integrable hk.kolmogorovFeature (volume.restrict (unitCube d)))
    (P : Fin n → Fin d → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    IntegrableOn (fun Δ : Fin d → ℝ ↦ ‖equalWeightErrorCLM
      (hk.kernelMeanEmbedding (volume.restrict (unitCube d))) (shiftedPointSet P Δ)‖ ^ 2)
      (unitCube d) volume := by
  subst hK
  exact integrableOn_norm_equalWeightErrorCLM_sq_of_prod hK1 hk hInt P

/-- Bochner integrability on `[0, 1]^d` of the squared shifted worst-case error for the weighted
anchored Sobolev kernel. -/
theorem integrableOn_norm_equalWeightErrorCLM_sq_weightedAnchored {n d : ℕ}
    {γ : Finset (Fin d) → ℝ} {c : ℝ}
    (hk : Matrix.PosSemidef (weightedAnchoredKernel γ c)) (P : Fin n → Fin d → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    IntegrableOn (fun Δ : Fin d → ℝ ↦ ‖equalWeightErrorCLM
      (hk.kernelMeanEmbedding (volume.restrict (unitCube d))) (shiftedPointSet P Δ)‖ ^ 2)
      (unitCube d) volume :=
  integrableOn_norm_equalWeightErrorCLM_sq_weighted (continuous_uncurry_anchoredKernel1D c)
    (funext fun x ↦ funext fun y ↦ weightedAnchoredKernel_def γ c x y) hk
    (integrable_kolmogorovFeature_weightedAnchored hk) P

/-- Bochner integrability on `[0, 1]^d` of the squared shifted worst-case error for the weighted
unanchored Sobolev kernel. -/
theorem integrableOn_norm_equalWeightErrorCLM_sq_weightedUnanchored {n d : ℕ}
    {γ : Finset (Fin d) → ℝ}
    (hk : Matrix.PosSemidef (weightedUnanchoredKernel γ)) (P : Fin n → Fin d → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    IntegrableOn (fun Δ : Fin d → ℝ ↦ ‖equalWeightErrorCLM
      (hk.kernelMeanEmbedding (volume.restrict (unitCube d))) (shiftedPointSet P Δ)‖ ^ 2)
      (unitCube d) volume :=
  integrableOn_norm_equalWeightErrorCLM_sq_weighted continuous_uncurry_unanchoredKernel1D
    (funext fun x ↦ funext fun y ↦ weightedUnanchoredKernel_def γ x y) hk
    (integrable_kolmogorovFeature_weightedUnanchored hk) P

private lemma shiftAvgWorstCaseErrorSq_of_prod {n d : ℕ} (hn : 0 < n)
    {γ : Finset (Fin d) → ℝ} {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1))
    (hk : Matrix.PosSemidef
      (fun x y : Fin d → ℝ ↦ ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (x j) (y j)))
    (hInt : Integrable hk.kolmogorovFeature (volume.restrict (unitCube d)))
    (P : Fin n → Fin d → ℝ) (α : ℝ)
    (hD : ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, K1 z y = α)
    (hL : ∀ i j, ∫ δ in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, K1 (Int.fract (P i j + δ)) y = α)
    (pair : Fin n → Fin n → Fin d → ℝ)
    (hP : ∀ i l j,
      ∫ δ in Icc (0 : ℝ) 1, K1 (Int.fract (P i j + δ)) (Int.fract (P l j + δ)) = pair i l j) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    shiftAvgWorstCaseErrorSq hμ P =
      ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∏ j ∈ ν, pair i l j - α ^ ν.card) := by
  intro _ hμ
  rw [shiftAvgWorstCaseErrorSq_def]
  let c0 : ℝ := ∑ ν : Finset (Fin d), γ ν * α ^ ν.card
  have heq : (fun Δ : Fin d → ℝ ↦
        ‖equalWeightErrorCLM (hk.kernelMeanEmbedding (volume.restrict (unitCube d)))
          (shiftedPointSet P Δ)‖ ^ 2) =
      fun Δ ↦ c0 -
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
            γ ν * ∏ j ∈ ν, (∫ y in Icc (0 : ℝ) 1, K1 (Int.fract (P i j + Δ j)) y) +
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
            γ ν * ∏ j ∈ ν, K1 (Int.fract (P i j + Δ j)) (Int.fract (P l j + Δ j)) := by
    ext Δ
    have hsq := norm_equalWeightErrorCLM_sq_of_prod hK1 hk hInt (shiftedPointSet P Δ)
    simp only [shiftedPointSet_apply, shiftedNode_apply, hD, Finset.prod_const] at hsq
    exact hsq
  obtain ⟨h1, h2, h3⟩ := integrableOn_shifted_kernel_parts (γ := γ) hK1 P c0
  have h12 : IntegrableOn
      (fun Δ : Fin d → ℝ ↦ c0 - 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
        γ ν * ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, K1 (Int.fract (P i j + Δ j)) y)
      (unitCube d) volume :=
    (h1.sub h2).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]) (measurableSet_unitCube d)
  have hI1 : ∫ _ in unitCube d, c0 = c0 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_unitCube, ENNReal.toReal_one, one_mul]
  have hI2 : ∫ Δ in unitCube d,
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, K1 (Int.fract (P i j + Δ j)) y =
      2 * c0 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun ν _ ↦
        (integrableOn_unitCube_finsetProd ν fun j _ ↦
          integrableOn_shift_left_1D hK1 (P i j)).const_mul (γ ν)]
    have hinner : ∀ i : Fin n, ∫ Δ in unitCube d, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, K1 (Int.fract (P i j + Δ j)) y = c0 := fun i ↦ by
      rw [integral_finsetSum Finset.univ fun ν _ ↦
        (integrableOn_unitCube_finsetProd ν fun j _ ↦
          integrableOn_shift_left_1D hK1 (P i j)).const_mul (γ ν)]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [integral_const_mul, setIntegral_unitCube_finsetProd ν fun j _ ↦
        integrableOn_shift_left_1D hK1 (P i j)]
      simp_rw [hL i]
      rw [Finset.prod_const]
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    calc
      2 * (n : ℝ)⁻¹ * ((n : ℝ) * c0) = 2 * ((n : ℝ)⁻¹ * (n : ℝ)) * c0 := by ring
      _ = 2 * c0 := by rw [inv_mul_cancel₀ hn0, mul_one]
  have hI3 : ∫ Δ in unitCube d,
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, K1 (Int.fract (P i j + Δ j)) (Int.fract (P l j + Δ j)) =
      ∑ ν : Finset (Fin d),
        γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∏ j ∈ ν, pair i l j) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦
        integrable_finsetSum Finset.univ fun ν _ ↦
          (integrableOn_unitCube_finsetProd ν fun j _ ↦
            integrableOn_shift_pair_1D hK1 (P i j) (P l j)).const_mul (γ ν)]
    have hinner : ∀ i l : Fin n, ∫ Δ in unitCube d, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, K1 (Int.fract (P i j + Δ j)) (Int.fract (P l j + Δ j)) =
        ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, pair i l j := fun i l ↦ by
      rw [integral_finsetSum Finset.univ fun ν _ ↦
        (integrableOn_unitCube_finsetProd ν fun j _ ↦
          integrableOn_shift_pair_1D hK1 (P i j) (P l j)).const_mul (γ ν)]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [integral_const_mul, setIntegral_unitCube_finsetProd ν fun j _ ↦
        integrableOn_shift_pair_1D hK1 (P i j) (P l j)]
      simp_rw [hP i l]
    have houter : ∀ i : Fin n, ∫ Δ in unitCube d, ∑ l : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, K1 (Int.fract (P i j + Δ j)) (Int.fract (P l j + Δ j)) =
        ∑ l : Fin n, ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, pair i l j := fun i ↦ by
      rw [integral_finsetSum Finset.univ fun l _ ↦
        integrable_finsetSum Finset.univ fun ν _ ↦
          (integrableOn_unitCube_finsetProd ν fun j _ ↦
            integrableOn_shift_pair_1D hK1 (P i j) (P l j)).const_mul (γ ν)]
      exact Finset.sum_congr rfl fun l _ ↦ hinner i l
    simp_rw [houter]
    calc
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, pair i l j
          = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ ν : Finset (Fin d), ∑ l : Fin n,
              γ ν * ∏ j ∈ ν, pair i l j := by
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (n : ℝ)⁻¹ ^ 2 * ∑ ν : Finset (Fin d), ∑ i : Fin n, ∑ l : Fin n,
            γ ν * ∏ j ∈ ν, pair i l j := by congr 1; exact Finset.sum_comm
      _ = ∑ ν : Finset (Fin d), (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
            γ ν * ∏ j ∈ ν, pair i l j := Finset.mul_sum _ _ _
      _ = ∑ ν : Finset (Fin d),
            γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∏ j ∈ ν, pair i l j) := by
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            simp_rw [← Finset.mul_sum]; ring
  rw [heq, integral_add h12 h3, integral_sub h1 h2, hI1, hI2, hI3]
  have hcombine : c0 - 2 * c0 + ∑ ν : Finset (Fin d),
        γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∏ j ∈ ν, pair i l j) =
      ∑ ν : Finset (Fin d),
        γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∏ j ∈ ν, pair i l j - α ^ ν.card) := by
    rw [show c0 - 2 * c0 = -c0 by ring, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [hcombine, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
  have hempty : γ (∅ : Finset (Fin d)) *
      ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∏ j ∈ (∅ : Finset (Fin d)), pair i l j -
        α ^ (∅ : Finset (Fin d)).card) = 0 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only [Finset.prod_empty, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Finset.card_empty, pow_zero]
    rw [show (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (n : ℝ)) = 1 by field_simp [hn0], sub_self, mul_zero]
  rw [hempty, zero_add]

private lemma shiftAvgWorstCaseErrorSq_weighted {n d : ℕ} (hn : 0 < n)
    {γ : Finset (Fin d) → ℝ} {K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1))
    (hK : K = fun x y : Fin d → ℝ ↦ ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (x j) (y j))
    (hk : Matrix.PosSemidef K)
    (hInt : Integrable hk.kolmogorovFeature (volume.restrict (unitCube d)))
    (P : Fin n → Fin d → ℝ) (α : ℝ)
    (hD : ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, K1 z y = α)
    (hL : ∀ i j, ∫ δ in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, K1 (Int.fract (P i j + δ)) y = α)
    (pair : Fin n → Fin n → Fin d → ℝ)
    (hP : ∀ i l j,
      ∫ δ in Icc (0 : ℝ) 1, K1 (Int.fract (P i j + δ)) (Int.fract (P l j + δ)) = pair i l j) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    shiftAvgWorstCaseErrorSq hμ P =
      ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∏ j ∈ ν, pair i l j - α ^ ν.card) := by
  subst hK
  exact shiftAvgWorstCaseErrorSq_of_prod hn hK1 hk hInt P α hD hL pair hP

/-- Dick–Kuo–Sloan (2013, Lemma 5.5) shift-averaged squared worst-case error formula in the
weighted anchored Sobolev space (`c ∈ [0, 1]`). -/
theorem shiftAvgWorstCaseErrorSq_weightedAnchored {n d : ℕ} (hn : 0 < n)
    {γ : Finset (Fin d) → ℝ} (hγ : ∀ ν, 0 ≤ γ ν) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (P : Fin n → Fin d → ℝ) :
    let hk := posSemidef_weightedAnchoredKernel hγ c
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    shiftAvgWorstCaseErrorSq hμ P =
      ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
          ∏ j ∈ ν, (bernoulliFun 2 (Int.fract (P i j - P l j)) + anchoredWceConst c) -
          anchoredWceConst c ^ ν.card) := by
  intro hk _ hμ
  have hK : weightedAnchoredKernel γ c = fun x y : Fin d → ℝ ↦
      ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, anchoredKernel1D c (x j) (y j) :=
    funext fun x ↦ funext fun y ↦ weightedAnchoredKernel_def γ c x y
  exact shiftAvgWorstCaseErrorSq_weighted hn (continuous_uncurry_anchoredKernel1D c) hK hk
    (integrable_kolmogorovFeature_weightedAnchored hk) P (anchoredWceConst c)
    (setIntegral_double_anchoredKernel1D hc)
    (fun i j ↦ setIntegral_anchoredKernel1D_shift_left hc (P i j))
    (fun i l j ↦ bernoulliFun 2 (Int.fract (P i j - P l j)) + anchoredWceConst c)
    (fun i l j ↦ setIntegral_anchoredKernel1D_shift_pair hc (P i j) (P l j))

/-- Dick–Kuo–Sloan (2013, Lemma 5.5) shift-averaged squared worst-case error formula in the
weighted unanchored Sobolev space. -/
theorem shiftAvgWorstCaseErrorSq_weightedUnanchored {n d : ℕ} (hn : 0 < n)
    {γ : Finset (Fin d) → ℝ} (hγ : ∀ ν, 0 ≤ γ ν) (P : Fin n → Fin d → ℝ) :
    let hk := posSemidef_weightedUnanchoredKernel hγ
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    shiftAvgWorstCaseErrorSq hμ P =
      ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
          ∏ j ∈ ν, bernoulliFun 2 (Int.fract (P i j - P l j))) := by
  intro hk _ hμ
  have hK : weightedUnanchoredKernel γ = fun x y : Fin d → ℝ ↦
      ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, unanchoredKernel1D (x j) (y j) :=
    funext fun x ↦ funext fun y ↦ weightedUnanchoredKernel_def γ x y
  have hres := shiftAvgWorstCaseErrorSq_weighted hn continuous_uncurry_unanchoredKernel1D hK hk
    (integrable_kolmogorovFeature_weightedUnanchored hk) P 0
    setIntegral_double_unanchoredKernel1D
    (fun i j ↦ setIntegral_unanchoredKernel1D_shift_left (P i j))
    (fun i l j ↦ bernoulliFun 2 (Int.fract (P i j - P l j)))
    (fun i l j ↦ setIntegral_unanchoredKernel1D_shift_pair (P i j) (P l j))
  have hclean : ∀ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
      γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
          ∏ j ∈ ν, bernoulliFun 2 (Int.fract (P i j - P l j)) - (0 : ℝ) ^ ν.card) =
      γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
          ∏ j ∈ ν, bernoulliFun 2 (Int.fract (P i j - P l j))) := fun ν hν ↦ by
    have hne : ν.card ≠ 0 :=
      Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 (Finset.mem_erase.1 hν).1)
    rw [zero_pow hne, sub_zero]
  exact hres.trans (Finset.sum_congr rfl hclean)

end ShiftAveragedWCE

/-! ### 4. Rank-one lattice rules and product weights -/

section RankOneLatticeWCE

private lemma fract_rankOneNode_sub {n d : ℕ} (hn : 0 < n) (z : Fin d → ℤ) (i l : Fin n)
    (j : Fin d) :
    let k : Fin n := ⟨(i.val + n - l.val) % n, Nat.mod_lt _ hn⟩
    Int.fract (rankOneNode n z i.val j - rankOneNode n z l.val j) =
      Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ)) := by
  intro k
  rw [rankOneNode_apply, rankOneNode_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hfrac : Int.fract ((i.val : ℝ) * (z j : ℝ) / (n : ℝ)) -
      Int.fract ((l.val : ℝ) * (z j : ℝ) / (n : ℝ)) =
      ((i.val : ℝ) - (l.val : ℝ)) * (z j : ℝ) / (n : ℝ) +
        ((⌊(l.val : ℝ) * (z j : ℝ) / (n : ℝ)⌋ -
          ⌊(i.val : ℝ) * (z j : ℝ) / (n : ℝ)⌋ : ℤ) : ℝ) := by
    rw [Int.fract, Int.fract]
    push_cast
    ring
  rw [hfrac, Int.fract_add_intCast]
  by_cases hli : l.val ≤ i.val
  · have hk : k.val = i.val - l.val := by
      dsimp only [k]
      rw [show i.val + n - l.val = (i.val - l.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hk, Nat.cast_sub hli]
  · have hil : i.val < l.val := lt_of_not_ge hli
    have hk : k.val = i.val + n - l.val := by
      dsimp only [k]
      exact Nat.mod_eq_of_lt (by omega)
    have hid : ((i.val : ℝ) - (l.val : ℝ)) * (z j : ℝ) / (n : ℝ) =
        (k.val : ℝ) * (z j : ℝ) / (n : ℝ) + ((-z j : ℤ) : ℝ) := by
      have hsub : (k.val : ℝ) = (i.val : ℝ) + (n : ℝ) - (l.val : ℝ) := by
        rw [hk]
        have : l.val ≤ i.val + n := by omega
        rw [Nat.cast_sub this, Nat.cast_add]
      rw [hsub]
      push_cast
      field_simp [hn0]
      ring
    rw [hid, Int.fract_add_intCast]

private lemma sum_fin_sub_rankOne_eq {n d : ℕ} (hn : 0 < n) (z : Fin d → ℤ)
    (ν : Finset (Fin d)) (g : Fin d → ℝ → ℝ) :
    (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
        ∏ j ∈ ν, g j (Int.fract (rankOneNode n z i.val j - rankOneNode n z l.val j)) =
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        ∏ j ∈ ν, g j (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [Finset.sum_comm]
  have hinner : ∀ l : Fin n,
      (∑ i : Fin n,
        ∏ j ∈ ν, g j (Int.fract (rankOneNode n z i.val j - rankOneNode n z l.val j))) =
      ∑ k : Fin n, ∏ j ∈ ν, g j (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) := fun l ↦ by
    refine Finset.sum_bij (fun i _ ↦ ⟨(i.val + n - l.val) % n, Nat.mod_lt _ hn⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ ?_)
      (fun k _ ↦ ?_)
      (fun i _ ↦ ?_)
    · have hv : (i₁.val + n - l.val) % n = (i₂.val + n - l.val) % n := Fin.ext_iff.1 h
      ext
      have h1 := i₁.isLt
      have h2 := i₂.isLt
      have hl := l.isLt
      by_cases hi1 : l.val ≤ i₁.val <;> by_cases hi2 : l.val ≤ i₂.val
      · rw [show i₁.val + n - l.val = (i₁.val - l.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show i₂.val + n - l.val = (i₂.val - l.val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rw [show i₁.val + n - l.val = (i₁.val - l.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rw [Nat.mod_eq_of_lt (by omega), show i₂.val + n - l.val = (i₂.val - l.val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
    · refine ⟨⟨(k.val + l.val) % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      have hk := k.isLt
      have hl := l.isLt
      by_cases hkl : k.val + l.val < n
      · rw [Nat.mod_eq_of_lt hkl, show k.val + l.val + n - l.val = k.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hm : (k.val + l.val - n) % n = k.val + l.val - n := Nat.mod_eq_of_lt (by omega)
        rw [show k.val + l.val = (k.val + l.val - n) + n by omega, Nat.add_mod_right, hm,
          show k.val + l.val - n + n - l.val = k.val by omega, Nat.mod_eq_of_lt hk]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [fract_rankOneNode_sub hn z i l j]
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc
    (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ k : Fin n,
        ∏ j ∈ ν, g j (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ)))) =
        ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (n : ℝ))) * ∑ k : Fin n,
          ∏ j ∈ ν, g j (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) := by ring
    _ = (n : ℝ)⁻¹ * ∑ k : Fin n,
          ∏ j ∈ ν, g j (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) := by
        rw [inv_mul_cancel₀ hn0, mul_one]

/-- Shift-averaged squared worst-case error formula for a randomly shifted rank-one lattice rule in
the weighted anchored Sobolev space (`c ∈ [0, 1]`). -/
theorem shiftAvgWorstCaseErrorSq_rankOne_weightedAnchored {n d : ℕ} (hn : 0 < n)
    {γ : Finset (Fin d) → ℝ} (hγ : ∀ ν, 0 ≤ γ ν) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (z : Fin d → ℤ) :
    let hk := posSemidef_weightedAnchoredKernel hγ c
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    let P : Fin n → Fin d → ℝ := fun i ↦ rankOneNode n z i.val
    shiftAvgWorstCaseErrorSq hμ P =
      ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        γ ν * ((n : ℝ)⁻¹ * ∑ k : Fin n,
          ∏ j ∈ ν, (bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) +
            anchoredWceConst c) -
          anchoredWceConst c ^ ν.card) := by
  intro hk _ hμ P
  rw [shiftAvgWorstCaseErrorSq_weightedAnchored hn hγ hc P]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 2
  exact sum_fin_sub_rankOne_eq hn z ν (fun _ u ↦ bernoulliFun 2 u + anchoredWceConst c)

/-- Shift-averaged squared worst-case error formula for a randomly shifted rank-one lattice rule in
the weighted unanchored Sobolev space. -/
theorem shiftAvgWorstCaseErrorSq_rankOne_weightedUnanchored {n d : ℕ} (hn : 0 < n)
    {γ : Finset (Fin d) → ℝ} (hγ : ∀ ν, 0 ≤ γ ν) (z : Fin d → ℤ) :
    let hk := posSemidef_weightedUnanchoredKernel hγ
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    let P : Fin n → Fin d → ℝ := fun i ↦ rankOneNode n z i.val
    shiftAvgWorstCaseErrorSq hμ P =
      ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        γ ν * ((n : ℝ)⁻¹ * ∑ k : Fin n,
          ∏ j ∈ ν, bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ)))) := by
  intro hk _ hμ P
  rw [shiftAvgWorstCaseErrorSq_weightedUnanchored hn hγ P]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 1
  exact sum_fin_sub_rankOne_eq hn z ν (fun _ u ↦ bernoulliFun 2 u)

/-- Closed product-weight forms of the shift-averaged squared worst-case error for randomly shifted
rank-one lattice rules in weighted anchored and unanchored Sobolev spaces (Dick–Kuo–Sloan 2013,
Lemma 5.5). -/
theorem shiftAvgWorstCaseErrorSq_rankOne_productWeights {n d : ℕ} (hn : 0 < n)
    {γ₁ : Fin d → ℝ} (hγ₁ : ∀ j, 0 ≤ γ₁ j) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (z : Fin d → ℤ) :
    let γ : Finset (Fin d) → ℝ := fun ν ↦ ∏ j ∈ ν, γ₁ j
    let hk_anch := posSemidef_weightedAnchoredKernel
      (γ := γ) (fun _ ↦ Finset.prod_nonneg fun j _ ↦ hγ₁ j) c
    let hk_unanch := posSemidef_weightedUnanchoredKernel
      (γ := γ) (fun _ ↦ Finset.prod_nonneg fun j _ ↦ hγ₁ j)
    let _ : RKHS ℝ hk_anch.KolmogorovSpace (Fin d → ℝ) ℝ := hk_anch.rkhs
    let _ : RKHS ℝ hk_unanch.KolmogorovSpace (Fin d → ℝ) ℝ := hk_unanch.rkhs
    let hμ_anch := hk_anch.kernelMeanEmbedding (volume.restrict (unitCube d))
    let hμ_unanch := hk_unanch.kernelMeanEmbedding (volume.restrict (unitCube d))
    let P : Fin n → Fin d → ℝ := fun i ↦ rankOneNode n z i.val
    shiftAvgWorstCaseErrorSq hμ_anch P =
        -(∏ j : Fin d, (1 + γ₁ j * anchoredWceConst c)) +
          (n : ℝ)⁻¹ * ∑ k : Fin n,
            ∏ j : Fin d, (1 + γ₁ j *
              (bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) +
                anchoredWceConst c)) ∧
      shiftAvgWorstCaseErrorSq hμ_unanch P =
        -(1 : ℝ) +
          (n : ℝ)⁻¹ * ∑ k : Fin n,
            ∏ j : Fin d, (1 + γ₁ j *
              bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ)))) := by
  intro γ hk_anch hk_unanch _ _ hμ_anch hμ_unanch P
  have hγ : ∀ ν, 0 ≤ γ ν := fun ν ↦ Finset.prod_nonneg fun j _ ↦ hγ₁ j
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hinv_n : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn0
  have hpow : (Finset.univ : Finset (Fin d)).powerset = Finset.univ := by ext ν; simp
  constructor
  · rw [shiftAvgWorstCaseErrorSq_rankOne_weightedAnchored hn hγ hc z]
    let g : Finset (Fin d) → ℝ := fun ν ↦ γ ν * ((n : ℝ)⁻¹ * ∑ k : Fin n,
      ∏ j ∈ ν, (bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) +
        anchoredWceConst c) -
      anchoredWceConst c ^ ν.card)
    change ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)), g ν = _
    have hempty : g ∅ = 0 := by simp [g, γ, hinv_n]
    have hsplit : ∑ ν : Finset (Fin d), g ν =
        ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)), g ν := by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (∅ : Finset (Fin d))),
        hempty, zero_add]
    rw [← hsplit]
    have hterm : ∀ ν : Finset (Fin d),
        g ν =
          (n : ℝ)⁻¹ * ∑ k : Fin n, ∏ j ∈ ν, (γ₁ j *
              (bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) +
                anchoredWceConst c)) -
            ∏ j ∈ ν, (γ₁ j * anchoredWceConst c) := fun ν ↦ by
      dsimp only [g, γ]
      rw [mul_sub, mul_left_comm (∏ j ∈ ν, γ₁ j) (n : ℝ)⁻¹ _, Finset.mul_sum]
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Finset.prod_const, Finset.prod_mul_distrib]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hprod1 : ∑ ν : Finset (Fin d), ∏ j ∈ ν, (γ₁ j * anchoredWceConst c) =
        ∏ j : Fin d, (1 + γ₁ j * anchoredWceConst c) := by
      rw [Finset.prod_one_add, hpow]
    have hprod2 : ∑ ν : Finset (Fin d), (n : ℝ)⁻¹ * ∑ k : Fin n,
          ∏ j ∈ ν, (γ₁ j *
            (bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) +
              anchoredWceConst c)) =
        (n : ℝ)⁻¹ * ∑ k : Fin n,
          ∏ j : Fin d, (1 + γ₁ j *
            (bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) +
              anchoredWceConst c)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.prod_one_add, hpow]
    rw [hprod1, hprod2]; ring
  · rw [shiftAvgWorstCaseErrorSq_rankOne_weightedUnanchored hn hγ z]
    let g : Finset (Fin d) → ℝ := fun ν ↦ γ ν * ((n : ℝ)⁻¹ * ∑ k : Fin n,
      ∏ j ∈ ν, bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))))
    change ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)), g ν = _
    have hempty : g ∅ = 1 := by simp [g, γ, hinv_n]
    have hsplit : ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)), g ν =
        -1 + ∑ ν : Finset (Fin d), g ν := by
      have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (∅ : Finset (Fin d)))
      linarith [hempty, h1]
    rw [hsplit]
    have hterm : ∀ ν : Finset (Fin d),
        g ν =
          (n : ℝ)⁻¹ * ∑ k : Fin n, ∏ j ∈ ν, (γ₁ j *
              bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ)))) := fun ν ↦ by
      dsimp only [g, γ]
      rw [mul_left_comm (∏ j ∈ ν, γ₁ j) (n : ℝ)⁻¹ _, Finset.mul_sum]
      simp_rw [← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hprod : ∑ k : Fin n, ∑ ν : Finset (Fin d),
          ∏ j ∈ ν, (γ₁ j * bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ)))) =
        ∑ k : Fin n, ∏ j : Fin d, (1 + γ₁ j *
          bernoulliFun 2 (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ)))) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Finset.prod_one_add, hpow]
    rw [hprod]

end RankOneLatticeWCE

end QMC
