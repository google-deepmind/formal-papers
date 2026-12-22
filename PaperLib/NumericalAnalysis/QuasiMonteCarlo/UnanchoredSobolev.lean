module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unanchored Higher-Order Sobolev Spaces on the Unit Cube

This module defines coordinatewise mixed partial derivatives `QMC.mixedPartialDeriv`, mixed `C^α`
smoothness `QMC.IsMixedSmooth`, partial unit-cube integrals `QMC.partialCubeIntegral`, and the
weighted higher-order unanchored Sobolev norm `QMC.sobolevNorm` (`‖F‖_{s, α, γ, q, ∞}` for
`1 ≤ q ≤ ∞`, Dick–Kuo–Le Gia–Nuyens–Schwab 2014 / Dick–Kuo–Le Gia–Schwab 2016) on `[0, 1]^s`.

## Main declarations

- `QMC.isCompact_unitCube`, `QMC.volume_unitCube`, `QMC.setIntegral_unitCube_succ`: unit-cube
  measure and Fubini infrastructure.
- `QMC.sum_rpow_le_rpow_sum`, `QMC.rpow_sum_le_sum_rpow`: elementary convex and concave power-sum
  inequalities (`q ≥ 1` and `0 < λ ≤ 1`).
- `QMC.mixedPartialDeriv`, `QMC.IsMixedSmooth`: coordinatewise iterated partial derivatives and
  mixed `C^α` smoothness on `[0, 1]^s`.
- `QMC.partialCubeIntegral`, `QMC.continuousOn_partialCubeIntegral`,
  `QMC.hasDerivAt_partialCubeIntegral_param`: partial cube integrals, continuity, and parametric
  differentiation.
- `QMC.sobolevMultiIndex`, `QMC.sobolevTauSet`, `QMC.sobolevBlock`, `QMC.sobolevNorm`:
  unanchored higher-order Sobolev norm `‖F‖_{s, α, γ, q, ∞}` and its comparison/derivative bounds.

## References

* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace QMC

/-! ### Unit-cube measure helpers and elementary power inequalities -/

lemma isCompact_unitCube (s : ℕ) : IsCompact (unitCube s) := by
  rw [unitCube_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma measurableSet_unitCube (s : ℕ) : MeasurableSet (unitCube s) :=
  (isCompact_unitCube s).measurableSet

lemma cons_mem_unitCube {s : ℕ} {t : ℝ} {z : Fin s → ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ unitCube s) : Fin.cons t z ∈ unitCube (s + 1) := by
  rw [unitCube_def] at hz ⊢
  intro i _
  refine Fin.cases ?_ ?_ i
  · simpa using ht
  · intro j; simpa using hz j (Set.mem_univ _)

lemma tail_mem_unitCube {s : ℕ} {x : Fin (s + 1) → ℝ} (hx : x ∈ unitCube (s + 1)) :
    Fin.tail x ∈ unitCube s := by
  rw [unitCube_def] at hx ⊢
  intro i _
  exact hx i.succ (Set.mem_univ _)

lemma continuous_finCons {X : Type*} [TopologicalSpace X] {s : ℕ}
    {f : X → ℝ} {g : X → Fin s → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ Fin.cons (f x) (g x) : X → Fin (s + 1) → ℝ) :=
  continuous_pi fun i ↦ Fin.cases hf (fun j ↦ (continuous_apply j).comp hg) i

lemma volume_unitCube (s : ℕ) : (volume : Measure (Fin s → ℝ)) (unitCube s) = 1 := by
  rw [unitCube_def, volume_pi_pi]
  simp

lemma integrableOn_unitCube_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {s : ℕ} {G : (Fin s → ℝ) → E} (hG : ContinuousOn G (unitCube s)) :
    IntegrableOn G (unitCube s) volume :=
  hG.integrableOn_compact (isCompact_unitCube s)

lemma volume_restrict_unitCube (s : ℕ) :
    (volume : Measure (Fin s → ℝ)).restrict (unitCube s) =
      Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
  change (Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ)).restrict (unitCube s) = _
  rw [unitCube_def, Measure.restrict_pi_pi]

lemma measurePreserving_eval_unitCube {s : ℕ} (j : Fin s) :
    MeasurePreserving (fun x : Fin s → ℝ ↦ x j)
      (volume.restrict (unitCube s)) (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [volume_restrict_unitCube]
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact measurePreserving_eval (fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) j

lemma measurePreserving_tail_unitCube (s : ℕ) :
    MeasurePreserving (fun x : Fin (s + 1) → ℝ ↦ Fin.tail x)
      (volume.restrict (unitCube (s + 1))) (volume.restrict (unitCube s)) := by
  rw [volume_restrict_unitCube (s + 1), volume_restrict_unitCube s]
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hproj := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (s + 1) ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) 0
  have hsnd := MeasureTheory.measurePreserving_snd
    (μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
    (ν := Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
  simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_zero] using
    hsnd.comp hproj

/-- Fubini splitting of the `unitCube (s + 1)` integral into `∫_0^1 (∫_{unitCube s} ...) dt`. -/
lemma setIntegral_unitCube_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {G : (Fin (s + 1) → ℝ) → E} (hG : IntegrableOn G (unitCube (s + 1)) volume) :
    ∫ x in unitCube (s + 1), G x =
      ∫ t in (0 : ℝ)..1, ∫ y in unitCube s, G (Fin.cons t y) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0) ⁻¹'
      (Icc (0 : ℝ) 1 ×ˢ unitCube s) = unitCube (s + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero, unitCube_def, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
  have heq : ∫ x in unitCube (s + 1), G x =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ unitCube s, G (Fin.cons p.1 p.2) ∂(volume.prod volume) := by
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0).measurableEmbedding
      (fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ unitCube s)
    rw [← h1]
    refine setIntegral_congr_fun (by rw [hpre]; exact measurableSet_unitCube (s + 1)) fun x _ ↦ ?_
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.cons_self_tail]
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ unitCube s) (volume.prod volume) := by
    rw [← hmp.integrableOn_comp_preimage
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0).measurableEmbedding, hpre]
    refine hG.congr_fun (fun x _ ↦ ?_) (measurableSet_unitCube (s + 1))
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.cons_self_tail]
  rw [heq, setIntegral_prod _ hint_prod, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]

/-- Swapped Fubini splitting of `unitCube (s + 1)` into `∫_{unitCube s} (∫_0^1 ...) dy`. -/
lemma setIntegral_unitCube_succ_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {G : (Fin (s + 1) → ℝ) → E} (hG : IntegrableOn G (unitCube (s + 1)) volume) :
    ∫ x in unitCube (s + 1), G x =
      ∫ y in unitCube s, ∫ t in (0 : ℝ)..1, G (Fin.cons t y) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0) ⁻¹'
      (Icc (0 : ℝ) 1 ×ˢ unitCube s) = unitCube (s + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero, unitCube_def, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
  have heq : ∫ x in unitCube (s + 1), G x =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ unitCube s, G (Fin.cons p.1 p.2) ∂(volume.prod volume) := by
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0).measurableEmbedding
      (fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ unitCube s)
    rw [← h1]
    refine setIntegral_congr_fun (by rw [hpre]; exact measurableSet_unitCube (s + 1)) fun x _ ↦ ?_
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.cons_self_tail]
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ unitCube s) (volume.prod volume) := by
    rw [← hmp.integrableOn_comp_preimage
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0).measurableEmbedding, hpre]
    refine hG.congr_fun (fun x _ ↦ ?_) (measurableSet_unitCube (s + 1))
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.cons_self_tail]
  have hint_swap : IntegrableOn (fun p : (Fin s → ℝ) × ℝ ↦ G (Fin.cons p.2 p.1))
      (unitCube s ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
    have hsw : MeasurePreserving (Prod.swap : (Fin s → ℝ) × ℝ → ℝ × (Fin s → ℝ))
        (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap
    have h1 := (hsw.integrableOn_comp_preimage
      (MeasurableEquiv.prodComm (α := Fin s → ℝ) (β := ℝ)).measurableEmbedding
      (s := Icc (0 : ℝ) 1 ×ˢ unitCube s)
      (f := fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2))).2 hint_prod
    simpa [Set.preimage_swap_prod, Function.comp_def] using h1
  rw [heq, ← setIntegral_prod_swap (s := Icc (0 : ℝ) 1) (t := unitCube s)
    (f := fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2))]
  simpa only [Prod.fst_swap, Prod.snd_swap] using
    (setIntegral_prod _ hint_swap).trans <|
      setIntegral_congr_fun (measurableSet_unitCube s) fun y _ ↦ by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]

lemma setIntegral_unitCube_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : (Fin 0 → ℝ) → E) :
    ∫ x in unitCube 0, G x = G Fin.elim0 := by
  have huniv : unitCube 0 = Set.univ := by ext x; simp [unitCube_def]
  rw [huniv, setIntegral_univ]
  have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ ↦ Set.univ) by ext; simp,
      volume_pi_pi]
    simp
  have hconst : G = fun _ ↦ G Fin.elim0 := funext fun x ↦ by
    congr 1; exact Subsingleton.elim x Fin.elim0
  rw [hconst, integral_const]
  simp [Measure.real, hvol]

/-- Convex power inequality `∑ a_i^q ≤ (∑ a_i)^q` for `a_i ≥ 0` and `q ≥ 1`. -/
lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, f i ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  by_cases hsum : ∑ i ∈ s, f i = 0
  · have hzero : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).1 hsum
    have hq0 : q ≠ 0 := by linarith
    rw [hsum, Real.zero_rpow hq0]
    exact Finset.sum_nonpos fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hq0]
  · have hpos : 0 < ∑ i ∈ s, f i := lt_of_le_of_ne (Finset.sum_nonneg hf) (Ne.symm hsum)
    have h1 : ∀ i ∈ s, (f i / ∑ j ∈ s, f j) ^ q ≤ f i / ∑ j ∈ s, f j := fun i hi ↦
      Real.rpow_le_self_of_le_one (div_nonneg (hf i hi) hpos.le)
        ((div_le_one hpos).2 (Finset.single_le_sum hf hi)) hq
    have h2 : ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ q ≤ 1 := by
      calc ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ q
          ≤ ∑ i ∈ s, f i / ∑ j ∈ s, f j := Finset.sum_le_sum h1
        _ = (∑ i ∈ s, f i) / ∑ j ∈ s, f j := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hpos.ne'
    have h3 : (∑ i ∈ s, f i ^ q) / (∑ j ∈ s, f j) ^ q =
        ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ (Real.div_rpow (hf i hi) hpos.le q).symm
    rw [← h3, div_le_one (Real.rpow_pos_of_pos hpos q)] at h2
    exact h2

/-- Concave power inequality `(∑ a_i)^λ ≤ ∑ a_i^λ` for `a_i ≥ 0` and `0 < λ ≤ 1`. -/
lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (∑ i ∈ s, f i) ^ lam ≤ ∑ i ∈ s, f i ^ lam := by
  have h1 : 1 ≤ 1 / lam := (one_le_div hlam0).2 hlam1
  have hpow := sum_rpow_le_rpow_sum s (f := fun i ↦ f i ^ lam)
    (fun i hi ↦ Real.rpow_nonneg (hf i hi) lam) h1
  have hsimp : ∀ i ∈ s, (f i ^ lam) ^ (1 / lam) = f i := fun i hi ↦ by
    rw [← Real.rpow_mul (hf i hi), mul_one_div_cancel hlam0.ne', Real.rpow_one]
  rw [Finset.sum_congr rfl hsimp] at hpow
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i ^ lam :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) lam
  calc (∑ i ∈ s, f i) ^ lam
      ≤ ((∑ i ∈ s, f i ^ lam) ^ (1 / lam)) ^ lam :=
        Real.rpow_le_rpow (Finset.sum_nonneg hf) hpow hlam0.le
    _ = ∑ i ∈ s, f i ^ lam := by
        rw [← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hlam0.ne', Real.rpow_one]

/-! ### Coordinatewise mixed partial derivatives and partial cube integrals -/

/-- Coordinatewise mixed partial derivative `∂^ν F(x)` defined recursively by peeling coordinates
`0, 1, ..., s - 1` via `iteratedDeriv` along coordinate lines. -/
noncomputable def mixedPartialDeriv :
    ∀ {s : ℕ}, (Fin s → ℕ) → ((Fin s → ℝ) → ℝ) → (Fin s → ℝ) → ℝ
  | 0, _, F, x => F x
  | _ + 1, ν, F, x =>
    iteratedDeriv (ν 0)
      (fun t ↦ mixedPartialDeriv (Fin.tail ν) (fun y ↦ F (Fin.cons t y)) (Fin.tail x)) (x 0)

lemma mixedPartialDeriv_zero_dim (ν : Fin 0 → ℕ) (F : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    mixedPartialDeriv ν F x = F x := rfl

lemma mixedPartialDeriv_succ {s : ℕ} (ν : Fin (s + 1) → ℕ) (F : (Fin (s + 1) → ℝ) → ℝ)
    (x : Fin (s + 1) → ℝ) :
    mixedPartialDeriv ν F x =
      iteratedDeriv (ν 0)
        (fun t ↦ mixedPartialDeriv (Fin.tail ν) (fun y ↦ F (Fin.cons t y)) (Fin.tail x)) (x 0) :=
  rfl

@[simp, grind =]
lemma mixedPartialDeriv_zero_order :
    ∀ {s : ℕ} (F : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ),
      mixedPartialDeriv (0 : Fin s → ℕ) F x = F x
  | 0, _, _ => rfl
  | s + 1, F, x => by
    rw [mixedPartialDeriv_succ]
    have h0 : (0 : Fin (s + 1) → ℕ) 0 = 0 := rfl
    have htail : Fin.tail (0 : Fin (s + 1) → ℕ) = (0 : Fin s → ℕ) := by ext i; rfl
    rw [h0, htail, iteratedDeriv_zero]
    simp only [mixedPartialDeriv_zero_order (s := s), Fin.cons_self_tail]

lemma mixedPartialDeriv_cons {s : ℕ} (j : ℕ) (ν' : Fin s → ℕ) (F : (Fin (s + 1) → ℝ) → ℝ)
    (t : ℝ) (y : Fin s → ℝ) :
    mixedPartialDeriv (Fin.cons j ν') F (Fin.cons t y) =
      iteratedDeriv j (fun u ↦ mixedPartialDeriv ν' (fun z ↦ F (Fin.cons u z)) y) t := by
  rw [mixedPartialDeriv_succ]; simp

/-- Mixed `C^α` smoothness of `F : (Fin s → ℝ) → ℝ` on the unit cube `[0, 1]^s`: every mixed
partial derivative of coordinatewise order `≤ α` is continuous on `[0, 1]^s` and differentiable
along coordinate `0` in `(0, 1)`, and every coordinate-`0` slice is recursively mixed `C^α`. -/
def IsMixedSmooth : ∀ {s : ℕ}, ℕ → ((Fin s → ℝ) → ℝ) → Prop
  | 0, _, _ => True
  | s + 1, α, F =>
    (∀ ν : Fin (s + 1) → ℕ, (∀ i, ν i ≤ α) →
      ContinuousOn (mixedPartialDeriv ν F) (unitCube (s + 1))) ∧
    (∀ (j : ℕ) (ν' : Fin s → ℕ), j < α → (∀ i, ν' i ≤ α) →
      ∀ y ∈ unitCube s, ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt
          (fun u ↦ mixedPartialDeriv (Fin.cons j ν') F (Fin.cons u y))
          (mixedPartialDeriv (Fin.cons (j + 1) ν') F (Fin.cons t y)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsMixedSmooth α (fun y : Fin s → ℝ ↦ F (Fin.cons t y)))

lemma isMixedSmooth_zero_dim (α : ℕ) (F : (Fin 0 → ℝ) → ℝ) : IsMixedSmooth α F ↔ True := Iff.rfl

@[simp]
lemma isMixedSmooth_zero_dim_trivial (α : ℕ) (F : (Fin 0 → ℝ) → ℝ) : IsMixedSmooth α F := trivial

lemma isMixedSmooth_continuousOn {s α : ℕ} {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F) :
    ContinuousOn F (unitCube s) := by
  cases s with
  | zero => exact continuous_of_discreteTopology.continuousOn
  | succ s =>
    have h0 := hF.1 (0 : Fin (s + 1) → ℕ) (fun _ ↦ Nat.zero_le _)
    exact h0.congr fun x _ ↦ (mixedPartialDeriv_zero_order F x).symm

/-- Partial unit-cube integral of `G : (Fin s → ℝ) → ℝ` over coordinates outside `v ⊆ Fin s`,
holding coordinates in `v` fixed at `y`. -/
noncomputable def partialCubeIntegral :
    ∀ {s : ℕ}, Finset (Fin s) → ((Fin s → ℝ) → ℝ) → (Fin s → ℝ) → ℝ
  | 0, _, G, y => G y
  | _ + 1, v, G, y =>
    let v' : Finset (Fin _) := v.preimage Fin.succ (Fin.succ_injective _).injOn
    if (0 : Fin _) ∈ v then
      partialCubeIntegral v' (fun z ↦ G (Fin.cons (y 0) z)) (Fin.tail y)
    else
      ∫ t in (0 : ℝ)..1, partialCubeIntegral v' (fun z ↦ G (Fin.cons t z)) (Fin.tail y)

lemma partialCubeIntegral_zero_dim (v : Finset (Fin 0)) (G : (Fin 0 → ℝ) → ℝ) (y : Fin 0 → ℝ) :
    partialCubeIntegral v G y = G y := rfl

lemma partialCubeIntegral_succ_def {s : ℕ} (v : Finset (Fin (s + 1)))
    (G : (Fin (s + 1) → ℝ) → ℝ) (y : Fin (s + 1) → ℝ) :
    partialCubeIntegral v G y =
      if (0 : Fin (s + 1)) ∈ v then
        partialCubeIntegral (v.preimage Fin.succ (Fin.succ_injective s).injOn)
          (fun z ↦ G (Fin.cons (y 0) z)) (Fin.tail y)
      else
        ∫ t in (0 : ℝ)..1,
          partialCubeIntegral (v.preimage Fin.succ (Fin.succ_injective s).injOn)
            (fun z ↦ G (Fin.cons t z)) (Fin.tail y) := rfl

@[simp, grind =]
lemma partialCubeIntegral_univ :
    ∀ {s : ℕ} (G : (Fin s → ℝ) → ℝ) (y : Fin s → ℝ),
      partialCubeIntegral Finset.univ G y = G y
  | 0, _, _ => rfl
  | s + 1, G, y => by
    simp only [partialCubeIntegral, Finset.mem_univ, ↓reduceIte]
    have hpre : Finset.univ.preimage (Fin.succ : Fin s → Fin (s + 1))
        (Fin.succ_injective _).injOn = Finset.univ := by ext i; simp
    rw [hpre, partialCubeIntegral_univ (s := s), Fin.cons_self_tail]

lemma partialCubeIntegral_empty :
    ∀ {s : ℕ} {G : (Fin s → ℝ) → ℝ}, ContinuousOn G (unitCube s) →
      ∀ y : Fin s → ℝ, partialCubeIntegral ∅ G y = ∫ x in unitCube s, G x
  | 0, G, _, y => by
    rw [partialCubeIntegral_zero_dim, setIntegral_unitCube_zero]
    congr 1; exact Subsingleton.elim y Fin.elim0
  | s + 1, G, hG, y => by
    simp only [partialCubeIntegral, Finset.notMem_empty, ↓reduceIte]
    have hpre : (∅ : Finset (Fin (s + 1))).preimage (Fin.succ : Fin s → Fin (s + 1))
        (Fin.succ_injective _).injOn = ∅ := by ext i; simp
    rw [hpre, setIntegral_unitCube_succ (integrableOn_unitCube_of_continuousOn hG)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (zero_le_one' ℝ)] at ht
    have hslice : ContinuousOn (fun z : Fin s → ℝ ↦ G (Fin.cons t z)) (unitCube s) :=
      hG.comp (continuous_finCons continuous_const continuous_id).continuousOn
        (fun z hz ↦ cons_mem_unitCube ht hz)
    exact partialCubeIntegral_empty hslice (Fin.tail y)

lemma abs_partialCubeIntegral_le {s : ℕ} (v : Finset (Fin s)) {G : (Fin s → ℝ) → ℝ} {M : ℝ}
    (hbd : ∀ x ∈ unitCube s, |G x| ≤ M) :
    ∀ y ∈ unitCube s, |partialCubeIntegral v G y| ≤ M := by
  induction s with
  | zero => intro y hy; exact hbd y hy
  | succ s ih =>
    intro y hy
    have hy0 : y 0 ∈ Icc (0 : ℝ) 1 := by rw [unitCube_def] at hy; exact hy 0 (Set.mem_univ _)
    have hytail : Fin.tail y ∈ unitCube s := tail_mem_unitCube hy
    simp only [partialCubeIntegral]
    split_ifs with h0
    · exact ih _ (fun z hz ↦ hbd _ (cons_mem_unitCube hy0 hz)) (Fin.tail y) hytail
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := 0) (b := 1)
        (f := fun t ↦ partialCubeIntegral (v.preimage Fin.succ (Fin.succ_injective _).injOn)
          (fun z ↦ G (Fin.cons t z)) (Fin.tail y))
        (fun t ht ↦ by
          rw [uIoc_of_le (zero_le_one' ℝ)] at ht
          simpa [Real.norm_eq_abs] using
            ih _ (fun z hz ↦ hbd _ (cons_mem_unitCube (Set.Ioc_subset_Icc_self ht) hz))
              (Fin.tail y) hytail)
      simpa [Real.norm_eq_abs] using this

/-- Parametric continuity of `partialCubeIntegral` with respect to an external parameter `a ∈ K`. -/
lemma continuousOn_partialCubeIntegral_param :
    ∀ {s : ℕ} {X : Type*} [PseudoMetricSpace X] {K : Set X}, IsCompact K →
      ∀ (v : Finset (Fin s)) {G : X → (Fin s → ℝ) → ℝ},
      ContinuousOn (Function.uncurry G) (K ×ˢ unitCube s) →
      ContinuousOn (fun p : X × (Fin s → ℝ) ↦ partialCubeIntegral v (G p.1) p.2) (K ×ˢ unitCube s)
  | 0, _, _, _, _, _, _, hG => hG
  | s + 1, X, _, K, hK, v, G, hG => by
    let v' : Finset (Fin s) := v.preimage Fin.succ (Fin.succ_injective _).injOn
    have hK' : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
    let G' : (X × ℝ) → (Fin s → ℝ) → ℝ := fun p z ↦ G p.1 (Fin.cons p.2 z)
    have hG' : ContinuousOn (Function.uncurry G') ((K ×ˢ Icc (0 : ℝ) 1) ×ˢ unitCube s) := by
      have hmap : Continuous
          (fun q : (X × ℝ) × (Fin s → ℝ) ↦ (q.1.1, (Fin.cons q.1.2 q.2 : Fin (s + 1) → ℝ))) := by
        refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦ ?_)
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [Function.comp_def] using continuous_snd.comp continuous_fst
        · simpa [Function.comp_def] using (continuous_apply j).comp continuous_snd
      exact hG.comp hmap.continuousOn fun q hq ↦ ⟨hq.1.1, cons_mem_unitCube hq.1.2 hq.2⟩
    have hih := continuousOn_partialCubeIntegral_param (s := s) hK' v' hG'
    by_cases h0 : (0 : Fin (s + 1)) ∈ v
    · have hmap : Continuous (fun p : X × (Fin (s + 1) → ℝ) ↦ ((p.1, p.2 0), Fin.tail p.2)) :=
        (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)).prodMk
          (continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_snd)
      refine (hih.comp hmap.continuousOn fun p hp ↦ ?_).congr fun p _ ↦ by
        simp only [partialCubeIntegral, h0, ↓reduceIte, v', G', Function.comp_apply]
      have hp0 : p.2 0 ∈ Icc (0 : ℝ) 1 := by
        rw [unitCube_def] at hp; exact hp.2 0 (Set.mem_univ _)
      exact ⟨⟨hp.1, hp0⟩, tail_mem_unitCube hp.2⟩
    · have hcompact : IsCompact ((K ×ˢ Icc (0 : ℝ) 1) ×ˢ unitCube s) :=
        hK'.prod (isCompact_unitCube s)
      have huc := hcompact.uniformContinuousOn_of_continuous hih
      rw [Metric.continuousOn_iff]
      intro p hp ε hε
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδ_spec⟩ := huc ε hε
      refine ⟨δ, hδ, fun q hq hpq ↦ ?_⟩
      simp only [partialCubeIntegral, h0, ↓reduceIte]
      have hInt : ∀ r ∈ K ×ˢ unitCube (s + 1),
          IntervalIntegrable (fun t ↦ partialCubeIntegral v' (G' (r.1, t)) (Fin.tail r.2))
            volume 0 1 := fun r hr ↦ by
        have hct : ContinuousOn (fun t ↦ partialCubeIntegral v' (G' (r.1, t)) (Fin.tail r.2))
            (uIcc 0 1) := by
          rw [uIcc_of_le (zero_le_one' ℝ)]
          have hm : Continuous (fun t : ℝ ↦ ((r.1, t), Fin.tail r.2)) :=
            (continuous_const.prodMk continuous_id).prodMk continuous_const
          exact hih.comp hm.continuousOn fun t ht ↦ ⟨⟨hr.1, ht⟩, tail_mem_unitCube hr.2⟩
        exact hct.intervalIntegrable
      have hsub := intervalIntegral.integral_sub (hInt q hq) (hInt p hp)
      rw [Real.dist_eq, ← hsub]
      have hstrict : ∀ t ∈ Icc (0 : ℝ) 1,
          dist (partialCubeIntegral v' (G' (q.1, t)) (Fin.tail q.2))
               (partialCubeIntegral v' (G' (p.1, t)) (Fin.tail p.2)) < ε := by
        intro t ht
        refine hδ_spec ((q.1, t), Fin.tail q.2) ⟨⟨hq.1, ht⟩, tail_mem_unitCube hq.2⟩
          ((p.1, t), Fin.tail p.2) ⟨⟨hp.1, ht⟩, tail_mem_unitCube hp.2⟩ ?_
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        refine max_lt (lt_of_le_of_lt (le_max_left _ _) hpq) ?_
        have htail_dist : dist (Fin.tail q.2) (Fin.tail p.2) ≤ dist q.2 p.2 := by
          rw [dist_pi_le_iff dist_nonneg]
          intro i; exact dist_le_pi_dist q.2 p.2 i.succ
        exact lt_of_le_of_lt htail_dist (lt_of_le_of_lt (le_max_right _ _) hpq)
      have hcont_diff : ContinuousOn
          (fun t ↦ |partialCubeIntegral v' (G' (q.1, t)) (Fin.tail q.2) -
            partialCubeIntegral v' (G' (p.1, t)) (Fin.tail p.2)|) (Icc (0 : ℝ) 1) := by
        have hm1 : Continuous (fun t : ℝ ↦ ((q.1, t), Fin.tail q.2)) :=
          (continuous_const.prodMk continuous_id).prodMk continuous_const
        have hm2 : Continuous (fun t : ℝ ↦ ((p.1, t), Fin.tail p.2)) :=
          (continuous_const.prodMk continuous_id).prodMk continuous_const
        exact continuous_abs.comp_continuousOn
          ((hih.comp hm1.continuousOn fun t ht ↦ ⟨⟨hq.1, ht⟩, tail_mem_unitCube hq.2⟩).sub
           (hih.comp hm2.continuousOn fun t ht ↦ ⟨⟨hp.1, ht⟩, tail_mem_unitCube hp.2⟩))
      obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.2 zero_le_one) hcont_diff
      set M := |partialCubeIntegral v' (G' (q.1, t₀)) (Fin.tail q.2) -
        partialCubeIntegral v' (G' (p.1, t₀)) (Fin.tail p.2)|
      have hM_lt : M < ε := by simpa [M, Real.dist_eq] using hstrict t₀ ht₀
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := 0) (b := 1)
        (f := fun t ↦ partialCubeIntegral v' (G' (q.1, t)) (Fin.tail q.2) -
          partialCubeIntegral v' (G' (p.1, t)) (Fin.tail p.2))
        (fun t ht ↦ by
          rw [uIoc_of_le (zero_le_one' ℝ)] at ht
          simpa [Real.norm_eq_abs] using hmax (Set.Ioc_subset_Icc_self ht))
      calc |∫ t in (0 : ℝ)..1, (partialCubeIntegral v' (G' (q.1, t)) (Fin.tail q.2) -
              partialCubeIntegral v' (G' (p.1, t)) (Fin.tail p.2))|
          ≤ M * |(1 : ℝ) - 0| := by simpa [Real.norm_eq_abs] using hle
        _ = M := by simp
        _ < ε := hM_lt

lemma continuousOn_partialCubeIntegral {s : ℕ} (v : Finset (Fin s)) {G : (Fin s → ℝ) → ℝ}
    (hG : ContinuousOn G (unitCube s)) : ContinuousOn (partialCubeIntegral v G) (unitCube s) := by
  have h := continuousOn_partialCubeIntegral_param (s := s) (X := Unit) isCompact_univ v
    (G := fun _ x ↦ G x) (hG.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
  have hm : Continuous (fun x : Fin s → ℝ ↦ ((), x)) := continuous_const.prodMk continuous_id
  exact h.comp hm.continuousOn fun x hx ↦ ⟨Set.mem_univ (), hx⟩

/-- Differentiation under `partialCubeIntegral` along an external parameter `t ∈ (0, 1)`. -/
lemma hasDerivAt_partialCubeIntegral_param :
    ∀ {s : ℕ} (v : Finset (Fin s)) {G G' : ℝ → (Fin s → ℝ) → ℝ},
      ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ unitCube s) →
      ContinuousOn (Function.uncurry G') (Icc (0 : ℝ) 1 ×ˢ unitCube s) →
      (∀ z ∈ unitCube s, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u ↦ G u z) (G' t z) t) →
      ∀ y ∈ unitCube s, ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun u ↦ partialCubeIntegral v (G u) y)
          (partialCubeIntegral v (G' t) y) t
  | 0, _, _, _, _, _, hderiv, y, hy, t, ht => hderiv y hy t ht
  | s + 1, v, G, G', hG, hG', hderiv, y, hy, t, ht => by
    let v' : Finset (Fin s) := v.preimage Fin.succ (Fin.succ_injective _).injOn
    have hy0 : y 0 ∈ Icc (0 : ℝ) 1 := by rw [unitCube_def] at hy; exact hy 0 (Set.mem_univ _)
    have hytail : Fin.tail y ∈ unitCube s := tail_mem_unitCube hy
    have hslice_cont : ∀ (H : ℝ → (Fin (s + 1) → ℝ) → ℝ),
        ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ unitCube (s + 1)) →
        ∀ a ∈ Icc (0 : ℝ) 1,
          ContinuousOn (Function.uncurry fun u z ↦ H u (Fin.cons a z))
            (Icc (0 : ℝ) 1 ×ˢ unitCube s) := fun H hH a ha ↦ by
      have hm : Continuous
          (fun p : ℝ × (Fin s → ℝ) ↦ (p.1, (Fin.cons a p.2 : Fin (s + 1) → ℝ))) := by
        refine continuous_fst.prodMk (continuous_pi fun i ↦ ?_)
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using continuous_const
        · simpa [Function.comp_def] using (continuous_apply j).comp continuous_snd
      exact hH.comp hm.continuousOn fun p hp ↦ ⟨hp.1, cons_mem_unitCube ha hp.2⟩
    by_cases h0 : (0 : Fin (s + 1)) ∈ v
    · simp only [partialCubeIntegral, h0, ↓reduceIte]
      exact hasDerivAt_partialCubeIntegral_param v'
        (hslice_cont G hG (y 0) hy0) (hslice_cont G' hG' (y 0) hy0)
        (fun z hz u hu ↦ hderiv (Fin.cons (y 0) z) (cons_mem_unitCube hy0 hz) u hu)
        (Fin.tail y) hytail t ht
    · simp only [partialCubeIntegral, h0, ↓reduceIte]
      have hmap_joint : Continuous
          (fun p : (ℝ × ℝ) × (Fin s → ℝ) ↦ (p.1.1, (Fin.cons p.1.2 p.2 : Fin (s + 1) → ℝ))) := by
        refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦ ?_)
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [Function.comp_def] using continuous_snd.comp continuous_fst
        · simpa [Function.comp_def] using (continuous_apply j).comp continuous_snd
      have hG_joint : ContinuousOn
          (fun p : (ℝ × ℝ) × (Fin s → ℝ) ↦ G p.1.1 (Fin.cons p.1.2 p.2))
          ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ unitCube s) :=
        hG.comp hmap_joint.continuousOn fun p hp ↦ ⟨hp.1.1, cons_mem_unitCube hp.1.2 hp.2⟩
      have hG'_joint : ContinuousOn
          (fun p : (ℝ × ℝ) × (Fin s → ℝ) ↦ G' p.1.1 (Fin.cons p.1.2 p.2))
          ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ unitCube s) :=
        hG'.comp hmap_joint.continuousOn fun p hp ↦ ⟨hp.1.1, cons_mem_unitCube hp.1.2 hp.2⟩
      have hpcG := continuousOn_partialCubeIntegral_param (s := s)
        (isCompact_Icc.prod isCompact_Icc) v' (G := fun (p : ℝ × ℝ) z ↦ G p.1 (Fin.cons p.2 z))
        hG_joint
      have hpcG' := continuousOn_partialCubeIntegral_param (s := s)
        (isCompact_Icc.prod isCompact_Icc) v' (G := fun (p : ℝ × ℝ) z ↦ G' p.1 (Fin.cons p.2 z))
        hG'_joint
      obtain ⟨M, hM⟩ := ((isCompact_Icc.prod (isCompact_unitCube (s + 1))).image_of_continuousOn
        (continuous_abs.comp_continuousOn hG')).bddAbove
      have hF_int : ∀ u ∈ Icc (0 : ℝ) 1,
          IntegrableOn (fun a ↦ partialCubeIntegral v' (fun z ↦ G u (Fin.cons a z)) (Fin.tail y))
            (Ioc (0 : ℝ) 1) volume := fun u hu ↦ by
        have hc : ContinuousOn
            (fun a ↦ partialCubeIntegral v' (fun z ↦ G u (Fin.cons a z)) (Fin.tail y))
            (Icc (0 : ℝ) 1) := by
          have hm : Continuous (fun a : ℝ ↦ ((u, a), Fin.tail y)) :=
            (continuous_const.prodMk continuous_id).prodMk continuous_const
          exact hpcG.comp hm.continuousOn fun a ha ↦ ⟨⟨hu, ha⟩, hytail⟩
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hF'_int : IntegrableOn
          (fun a ↦ partialCubeIntegral v' (fun z ↦ G' t (Fin.cons a z)) (Fin.tail y))
          (Ioc (0 : ℝ) 1) volume := by
        have hc : ContinuousOn
            (fun a ↦ partialCubeIntegral v' (fun z ↦ G' t (Fin.cons a z)) (Fin.tail y))
            (Icc (0 : ℝ) 1) := by
          have hm : Continuous (fun a : ℝ ↦ ((t, a), Fin.tail y)) :=
            (continuous_const.prodMk continuous_id).prodMk continuous_const
          exact hpcG'.comp hm.continuousOn fun a ha ↦ ⟨⟨Set.Ioo_subset_Icc_self ht, ha⟩, hytail⟩
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))
        (F := fun u a ↦ partialCubeIntegral v' (fun z ↦ G u (Fin.cons a z)) (Fin.tail y))
        (F' := fun u a ↦ partialCubeIntegral v' (fun z ↦ G' u (Fin.cons a z)) (Fin.tail y))
        (s := Ioo (0 : ℝ) 1) (x₀ := t) (bound := fun _ ↦ M)
        (Ioo_mem_nhds ht.1 ht.2)
        (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦
          (hF_int u (Set.Ioo_subset_Icc_self hu)).aestronglyMeasurable)
        (hF_int t (Set.Ioo_subset_Icc_self ht))
        hF'_int.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun a ha u hu ↦ by
          rw [Real.norm_eq_abs]
          exact abs_partialCubeIntegral_le v' (fun z hz ↦
            hM ⟨(u, Fin.cons a z), ⟨Set.Ioo_subset_Icc_self hu,
              cons_mem_unitCube (Set.Ioc_subset_Icc_self ha) hz⟩, rfl⟩) (Fin.tail y) hytail)
        (integrableOn_const (by simp))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun a ha u hu ↦
          hasDerivAt_partialCubeIntegral_param v'
            (hslice_cont G hG a (Set.Ioc_subset_Icc_self ha))
            (hslice_cont G' hG' a (Set.Ioc_subset_Icc_self ha))
            (fun z hz w hw ↦ hderiv (Fin.cons a z)
              (cons_mem_unitCube (Set.Ioc_subset_Icc_self ha) hz) w hw)
            (Fin.tail y) hytail u hu)
      simpa only [intervalIntegral.integral_of_le (zero_le_one' ℝ)] using hres.2

lemma partialCubeIntegral_l1_le_lq {s : ℕ} (v : Finset (Fin s)) {G : (Fin s → ℝ) → ℝ}
    (hG : ContinuousOn G (unitCube s)) {q : ℝ} (hq : 1 ≤ q) :
    ∫ y in unitCube s, |partialCubeIntegral v G y| ≤
      (∫ y in unitCube s, |partialCubeIntegral v G y| ^ q) ^ (1 / q) := by
  have hcont := continuousOn_partialCubeIntegral v hG
  have habs_cont : ContinuousOn (fun y ↦ |partialCubeIntegral v G y|) (unitCube s) :=
    continuous_abs.comp_continuousOn hcont
  have hpow_cont : ContinuousOn (fun y ↦ |partialCubeIntegral v G y| ^ q) (unitCube s) :=
    habs_cont.rpow_const (fun _ _ ↦ Or.inr (by linarith))
  have hI1 : IntegrableOn (fun y ↦ |partialCubeIntegral v G y|) (unitCube s) volume :=
    integrableOn_unitCube_of_continuousOn habs_cont
  have hIq : IntegrableOn (fun y ↦ |partialCubeIntegral v G y| ^ q) (unitCube s) volume :=
    integrableOn_unitCube_of_continuousOn hpow_cont
  have hprob : IsProbabilityMeasure (volume.restrict (unitCube s)) :=
    ⟨by simp [volume_unitCube]⟩
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := convexOn_rpow hq
  have hcont_rpow : ContinuousOn (fun x : ℝ ↦ x ^ q) (Ici (0 : ℝ)) :=
    continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by linarith))
  have hjensen := hconv.map_integral_le hcont_rpow isClosed_Ici
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hI1 hIq
  have hnonneg : 0 ≤ ∫ y in unitCube s, |partialCubeIntegral v G y| :=
    setIntegral_nonneg (measurableSet_unitCube s) fun _ _ ↦ abs_nonneg _
  have hqpos : 0 < q := by linarith
  calc ∫ y in unitCube s, |partialCubeIntegral v G y|
      = ((∫ y in unitCube s, |partialCubeIntegral v G y|) ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul hnonneg, mul_one_div_cancel hqpos.ne', Real.rpow_one]
    _ ≤ (∫ y in unitCube s, |partialCubeIntegral v G y| ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnonneg q) hjensen (by positivity)

/-! ### Unanchored higher-order Sobolev norm `W_{s, α, γ, q, ∞}` -/

/-- The multi-index `(α_v, τ_{u \ v}, 0)` on `Fin s`: equals `α` on `v`, `τ j` on `u \ v`,
and `0` outside `u`. -/
def sobolevMultiIndex {s : ℕ} (α : ℕ) (u v : Finset (Fin s)) (τ : Fin s → ℕ) (j : Fin s) : ℕ :=
  if j ∈ v then α else if j ∈ u then τ j else 0

lemma sobolevMultiIndex_def {s : ℕ} (α : ℕ) (u v : Finset (Fin s)) (τ : Fin s → ℕ) (j : Fin s) :
    sobolevMultiIndex α u v τ j = if j ∈ v then α else if j ∈ u then τ j else 0 := rfl

@[simp, grind =]
lemma sobolevMultiIndex_empty {s : ℕ} (α : ℕ) (τ : Fin s → ℕ) (j : Fin s) :
    sobolevMultiIndex α ∅ ∅ τ j = 0 := by
  simp [sobolevMultiIndex]

lemma sobolevMultiIndex_le {s : ℕ} {α : ℕ} {u v : Finset (Fin s)} {τ : Fin s → ℕ}
    (hτ : ∀ j ∈ u \ v, τ j ≤ α) (j : Fin s) : sobolevMultiIndex α u v τ j ≤ α := by
  simp only [sobolevMultiIndex]
  split_ifs with hv hu
  · exact le_rfl
  · exact hτ j (Finset.mem_sdiff.2 ⟨hu, hv⟩)
  · exact Nat.zero_le α

/-- Finite index set of tuples `τ : Fin s → ℕ` supported on `u \ v` with values in `{1, ..., α}`. -/
def sobolevTauSet {s : ℕ} (α : ℕ) (u v : Finset (Fin s)) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun j ↦ if j ∈ u \ v then Finset.Icc 1 α else {0}

lemma sobolevTauSet_def {s : ℕ} (α : ℕ) (u v : Finset (Fin s)) :
    sobolevTauSet α u v = Fintype.piFinset fun j ↦ if j ∈ u \ v then Finset.Icc 1 α else {0} :=
  rfl

@[simp, grind =]
lemma mem_sobolevTauSet {s : ℕ} {α : ℕ} {u v : Finset (Fin s)} {τ : Fin s → ℕ} :
    τ ∈ sobolevTauSet α u v ↔
      ∀ j, (j ∈ u \ v → 1 ≤ τ j ∧ τ j ≤ α) ∧ (j ∉ u \ v → τ j = 0) := by
  simp only [sobolevTauSet, Fintype.mem_piFinset]
  constructor
  · intro h j
    have hj := h j
    split_ifs at hj with hmem
    · exact ⟨fun _ ↦ Finset.mem_Icc.1 hj, fun hn ↦ absurd hmem hn⟩
    · exact ⟨fun hm ↦ absurd hm hmem, fun _ ↦ Finset.mem_singleton.1 hj⟩
  · intro h j
    split_ifs with hmem
    · exact Finset.mem_Icc.2 ((h j).1 hmem)
    · exact Finset.mem_singleton.2 ((h j).2 hmem)

/-- Coordinate-subset block seminorm `B_{u, α, q}(F)` in the unanchored higher-order Sobolev norm
`‖F‖_{s, α, γ, q, ∞}` (before dividing by `γ_u`). -/
noncomputable def sobolevBlock {s : ℕ} (α : ℕ) (q : ℝ≥0∞) (u : Finset (Fin s))
    (F : (Fin s → ℝ) → ℝ) : ℝ :=
  if q = ⊤ then
    sSup (⋃ v ∈ u.powerset, ⋃ τ ∈ sobolevTauSet α u v,
      (fun y ↦ |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y|) ''
        unitCube s)
  else
    (∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v,
      ∫ y in unitCube s,
        |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ^ q.toReal) ^
      (1 / q.toReal)

lemma sobolevBlock_def {s : ℕ} (α : ℕ) (q : ℝ≥0∞) (u : Finset (Fin s)) (F : (Fin s → ℝ) → ℝ) :
    sobolevBlock α q u F =
      if q = ⊤ then
        sSup (⋃ v ∈ u.powerset, ⋃ τ ∈ sobolevTauSet α u v,
          (fun y ↦ |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y|) ''
            unitCube s)
      else
        (∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v,
          ∫ y in unitCube s,
            |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ^
              q.toReal) ^ (1 / q.toReal) := rfl

/-- Unanchored higher-order Sobolev norm `‖F‖_{s, α, γ, q, ∞}` (Dick et al. 2014 / 2016)
on `[0, 1]^s` with coordinate-subset weights `γ : Finset (Fin s) → ℝ` and integrability
parameter `q : ℝ≥0∞` (`1 ≤ q ≤ ∞`). -/
noncomputable def sobolevNorm {s : ℕ} (α : ℕ) (γ : Finset (Fin s) → ℝ) (q : ℝ≥0∞)
    (F : (Fin s → ℝ) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u : Finset (Fin s) ↦ (γ u)⁻¹ * sobolevBlock α q u F

lemma sobolevNorm_def {s : ℕ} (α : ℕ) (γ : Finset (Fin s) → ℝ) (q : ℝ≥0∞)
    (F : (Fin s → ℝ) → ℝ) :
    sobolevNorm α γ q F =
      Finset.univ.sup' Finset.univ_nonempty fun u : Finset (Fin s) ↦
        (γ u)⁻¹ * sobolevBlock α q u F := rfl

private lemma bddAbove_biUnion_finset {ι : Type*} {s : Finset ι} {f : ι → Set ℝ}
    (hf : ∀ i ∈ s, BddAbove (f i)) : BddAbove (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i by ext x; simp]
    exact h1.union h2

private lemma bddAbove_sobolevBlock_set {s α : ℕ} (u : Finset (Fin s))
    {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F) :
    BddAbove (⋃ v ∈ u.powerset, ⋃ τ ∈ sobolevTauSet α u v,
      (fun y ↦ |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y|) ''
        unitCube s) := by
  refine bddAbove_biUnion_finset fun v _ ↦ bddAbove_biUnion_finset fun τ hτ ↦ ?_
  have hcont : ContinuousOn (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) (unitCube s) := by
    cases s with
    | zero => exact continuous_of_discreteTopology.continuousOn
    | succ s =>
      exact hF.1 _ (sobolevMultiIndex_le fun j hj ↦ ((mem_sobolevTauSet.1 hτ j).1 hj).2)
  exact ((isCompact_unitCube s).image_of_continuousOn
    (continuous_abs.comp_continuousOn (continuousOn_partialCubeIntegral v hcont))).bddAbove

lemma sobolevBlock_nonneg {s α : ℕ} {q : ℝ≥0∞} (u : Finset (Fin s))
    {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F) : 0 ≤ sobolevBlock α q u F := by
  rw [sobolevBlock_def]
  split_ifs with htop
  · have h0_mem : (0 : Fin s → ℕ) ∈ sobolevTauSet α u u := by
      rw [mem_sobolevTauSet]; intro j; simp
    have hy0 : (0 : Fin s → ℝ) ∈ unitCube s := by
      rw [unitCube_def]; intro i _; exact ⟨le_rfl, zero_le_one⟩
    have hmem :
        |partialCubeIntegral u (mixedPartialDeriv (sobolevMultiIndex α u u 0) F) 0| ∈
          ⋃ v ∈ u.powerset, ⋃ τ ∈ sobolevTauSet α u v,
            (fun y ↦ |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y|) ''
              unitCube s :=
      Set.mem_biUnion (Finset.mem_powerset.2 le_rfl) (Set.mem_biUnion h0_mem ⟨0, hy0, rfl⟩)
    exact (abs_nonneg _).trans (le_csSup (bddAbove_sobolevBlock_set u hF) hmem)
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      setIntegral_nonneg (measurableSet_unitCube s) fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) _

lemma sobolevNorm_nonneg {s α : ℕ} {γ : Finset (Fin s) → ℝ} {q : ℝ≥0∞}
    (hγ : ∀ u, 0 ≤ γ u) {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F) :
    0 ≤ sobolevNorm α γ q F := by
  rw [sobolevNorm_def]
  exact le_trans (mul_nonneg (inv_nonneg.2 (hγ ∅)) (sobolevBlock_nonneg ∅ hF))
    (Finset.le_sup' (f := fun u : Finset (Fin s) ↦ (γ u)⁻¹ * sobolevBlock α q u F)
      (Finset.mem_univ ∅))

lemma partialCubeIntegral_l1_le_sobolevBlock {s α : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u v : Finset (Fin s)} (hv : v ⊆ u) {τ : Fin s → ℕ} (hτ : τ ∈ sobolevTauSet α u v)
    {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F) :
    ∫ y in unitCube s,
        |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ≤
      sobolevBlock α q u F := by
  have hcont : ContinuousOn (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) (unitCube s) := by
    cases s with
    | zero => exact continuous_of_discreteTopology.continuousOn
    | succ s =>
      exact hF.1 _ (sobolevMultiIndex_le fun j hj ↦ ((mem_sobolevTauSet.1 hτ j).1 hj).2)
  rw [sobolevBlock_def]
  split_ifs with htop
  · set S := ⋃ v' ∈ u.powerset, ⋃ τ' ∈ sobolevTauSet α u v',
      (fun y ↦ |partialCubeIntegral v' (mixedPartialDeriv (sobolevMultiIndex α u v' τ') F) y|) ''
        unitCube s
    have hpt : ∀ y ∈ unitCube s,
        |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ≤ sSup S :=
      fun y hy ↦ le_csSup (bddAbove_sobolevBlock_set u hF)
        (Set.mem_biUnion (Finset.mem_powerset.2 hv) (Set.mem_biUnion hτ ⟨y, hy, rfl⟩))
    have hcont_abs : ContinuousOn
        (fun y ↦ |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y|)
        (unitCube s) :=
      continuous_abs.comp_continuousOn (continuousOn_partialCubeIntegral v hcont)
    calc ∫ y in unitCube s,
            |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y|
        ≤ ∫ _ in unitCube s, sSup S :=
          setIntegral_mono_on (integrableOn_unitCube_of_continuousOn hcont_abs)
            (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
            (measurableSet_unitCube s) hpt
      _ = sSup S := by simp [Measure.real, volume_unitCube]
  · have hq1 : (1 : ℝ) ≤ q.toReal := by
      have h1 : (1 : ℝ≥0∞).toReal ≤ q.toReal := ENNReal.toReal_mono htop hq
      simpa using h1
    have hterm_le : ∫ y in unitCube s,
          |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ^ q.toReal ≤
        ∑ v' ∈ u.powerset, ∑ τ' ∈ sobolevTauSet α u v',
          ∫ y in unitCube s,
            |partialCubeIntegral v' (mixedPartialDeriv (sobolevMultiIndex α u v' τ') F) y| ^
              q.toReal := by
      have hnonneg_v : ∀ v' ∈ u.powerset, 0 ≤ ∑ τ' ∈ sobolevTauSet α u v',
          ∫ y in unitCube s,
            |partialCubeIntegral v' (mixedPartialDeriv (sobolevMultiIndex α u v' τ') F) y| ^
              q.toReal := fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg (measurableSet_unitCube s) fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _
      have hnonneg_τ : ∀ τ' ∈ sobolevTauSet α u v, 0 ≤ ∫ y in unitCube s,
          |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ') F) y| ^
            q.toReal := fun _ _ ↦
        setIntegral_nonneg (measurableSet_unitCube s) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      exact (Finset.single_le_sum hnonneg_τ hτ).trans
        (Finset.single_le_sum hnonneg_v (Finset.mem_powerset.2 hv))
    calc ∫ y in unitCube s,
            |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y|
        ≤ (∫ y in unitCube s,
            |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ^
              q.toReal) ^ (1 / q.toReal) :=
          partialCubeIntegral_l1_le_lq v hcont hq1
      _ ≤ (∑ v' ∈ u.powerset, ∑ τ' ∈ sobolevTauSet α u v',
            ∫ y in unitCube s,
              |partialCubeIntegral v' (mixedPartialDeriv (sobolevMultiIndex α u v' τ') F) y| ^
                q.toReal) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow
            (setIntegral_nonneg (measurableSet_unitCube s) fun _ _ ↦
              Real.rpow_nonneg (abs_nonneg _) _)
            hterm_le (by positivity)

/-- Pointwise bound on `sobolevBlock α q u F` from uniform derivative bounds `M ν` on `[0, 1]^s`
(used directly for the Gevrey-to-SPOD norm bound). -/
lemma sobolevBlock_le_of_deriv_bound {s α : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (u : Finset (Fin s))
    {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F) {M : (Fin s → ℕ) → ℝ}
    (hM_nonneg : ∀ ν, 0 ≤ M ν)
    (hM : ∀ ν : Fin s → ℕ, (∀ i, ν i ≤ α) → ∀ y ∈ unitCube s, |mixedPartialDeriv ν F y| ≤ M ν) :
    sobolevBlock α q u F ≤
      ∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v, M (sobolevMultiIndex α u v τ) := by
  have hsingle : ∀ v ∈ u.powerset, ∀ τ ∈ sobolevTauSet α u v, ∀ y ∈ unitCube s,
      |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ≤
        M (sobolevMultiIndex α u v τ) := fun v _ τ hτ y hy ↦
    abs_partialCubeIntegral_le v
      (hM _ (sobolevMultiIndex_le fun j hj ↦ ((mem_sobolevTauSet.1 hτ j).1 hj).2)) y hy
  rw [sobolevBlock_def]
  split_ifs with htop
  · set S := ⋃ v ∈ u.powerset, ⋃ τ ∈ sobolevTauSet α u v,
      (fun y ↦ |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y|) ''
        unitCube s
    have h0_mem : (0 : Fin s → ℕ) ∈ sobolevTauSet α u u := by
      rw [mem_sobolevTauSet]; intro j; simp
    have hne : S.Nonempty :=
      ⟨|partialCubeIntegral u (mixedPartialDeriv (sobolevMultiIndex α u u 0) F) 0|,
        Set.mem_biUnion (Finset.mem_powerset.2 le_rfl)
          (Set.mem_biUnion h0_mem ⟨0, by rw [unitCube_def]; intro i _; exact ⟨le_rfl, zero_le_one⟩,
            rfl⟩)⟩
    refine csSup_le hne fun r hr ↦ ?_
    simp only [S, Set.mem_iUnion, Set.mem_image] at hr
    rcases hr with ⟨v, hv, τ, hτ, y, hy, rfl⟩
    exact (hsingle v hv τ hτ y hy).trans <|
      (Finset.single_le_sum (fun _ _ ↦ hM_nonneg _) hτ).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM_nonneg _) hv)
  · have hq1 : (1 : ℝ) ≤ q.toReal := by
      have h1 : (1 : ℝ≥0∞).toReal ≤ q.toReal := ENNReal.toReal_mono htop hq
      simpa using h1
    have hqpos : 0 < q.toReal := by linarith
    have hint_le : ∀ v ∈ u.powerset, ∀ τ ∈ sobolevTauSet α u v,
        ∫ y in unitCube s,
          |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ^ q.toReal ≤
        M (sobolevMultiIndex α u v τ) ^ q.toReal := by
      intro v hv τ hτ
      have hcont : ContinuousOn (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) (unitCube s) := by
        cases s with
        | zero => exact continuous_of_discreteTopology.continuousOn
        | succ s =>
          exact hF.1 _ (sobolevMultiIndex_le fun j hj ↦ ((mem_sobolevTauSet.1 hτ j).1 hj).2)
      have hpow_cont : ContinuousOn
          (fun y ↦ |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ^
            q.toReal) (unitCube s) :=
        (continuous_abs.comp_continuousOn (continuousOn_partialCubeIntegral v hcont)).rpow_const
          (fun _ _ ↦ Or.inr (by linarith))
      calc ∫ y in unitCube s,
              |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ^
                q.toReal
          ≤ ∫ _ in unitCube s, M (sobolevMultiIndex α u v τ) ^ q.toReal :=
            setIntegral_mono_on (integrableOn_unitCube_of_continuousOn hpow_cont)
              (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
              (measurableSet_unitCube s) fun y hy ↦
                Real.rpow_le_rpow (abs_nonneg _) (hsingle v hv τ hτ y hy) hqpos.le
        _ = M (sobolevMultiIndex α u v τ) ^ q.toReal := by simp [Measure.real, volume_unitCube]
    have hsum_le :
        (∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v,
          ∫ y in unitCube s,
            |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ^
              q.toReal) ≤
        (∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v,
          M (sobolevMultiIndex α u v τ)) ^ q.toReal := by
      have h1 : (∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v,
          ∫ y in unitCube s,
            |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ^
              q.toReal) ≤
          ∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v, M (sobolevMultiIndex α u v τ) ^ q.toReal :=
        Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun τ hτ ↦ hint_le v hv τ hτ
      have hsigma := sum_rpow_le_rpow_sum (u.powerset.sigma (sobolevTauSet α u))
        (f := fun p ↦ M (sobolevMultiIndex α u p.1 p.2))
        (fun _ _ ↦ hM_nonneg _) hq1
      exact h1.trans (by simpa [Finset.sum_sigma] using hsigma)
    have hMsum_nonneg : 0 ≤ ∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v,
        M (sobolevMultiIndex α u v τ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM_nonneg _
    calc (∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v,
            ∫ y in unitCube s,
              |partialCubeIntegral v (mixedPartialDeriv (sobolevMultiIndex α u v τ) F) y| ^
                q.toReal) ^ (1 / q.toReal)
        ≤ ((∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v,
            M (sobolevMultiIndex α u v τ)) ^ q.toReal) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              setIntegral_nonneg (measurableSet_unitCube s) fun _ _ ↦
                Real.rpow_nonneg (abs_nonneg _) _)
            hsum_le (by positivity)
      _ = ∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v, M (sobolevMultiIndex α u v τ) := by
          rw [← Real.rpow_mul hMsum_nonneg, mul_one_div_cancel hqpos.ne', Real.rpow_one]

lemma mixedPartialDeriv_const (c : ℝ) :
    ∀ {s : ℕ} (ν : Fin s → ℕ) (x : Fin s → ℝ),
      mixedPartialDeriv ν (fun _ ↦ c) x = if ν = 0 then c else 0
  | 0, ν, x => by
    have h0 : ν = 0 := Subsingleton.elim ν 0
    simp [h0, mixedPartialDeriv_zero_dim]
  | s + 1, ν, x => by
    rw [mixedPartialDeriv_succ]
    have hfun : (fun _ : ℝ ↦ mixedPartialDeriv (Fin.tail ν) (fun _ ↦ c) (Fin.tail x)) =
        fun _ ↦ if Fin.tail ν = 0 then c else 0 :=
      funext fun _ ↦ mixedPartialDeriv_const c (Fin.tail ν) (Fin.tail x)
    rw [hfun]
    cases hν0 : ν 0 with
    | zero =>
      rw [iteratedDeriv_zero]
      by_cases ht : Fin.tail ν = 0
      · have hν : ν = 0 := by ext i; refine Fin.cases hν0 (fun j ↦ congr_fun ht j) i
        rw [ht]
        simp only [hν, ↓reduceIte]
      · have hν : ν ≠ 0 := fun h ↦ ht (by rw [h]; ext j; rfl)
        simp only [ht, hν, ↓reduceIte]
    | succ n =>
      have hν : ν ≠ 0 := fun h ↦ by rw [h] at hν0; simp at hν0
      simp only [hν, ↓reduceIte, iteratedDeriv_const, Nat.succ_ne_zero]

/-- Witness: a constant function `c` on `[0, 1]^s` is mixed `C^α` smooth for every `α`. -/
lemma isMixedSmooth_const (α : ℕ) (c : ℝ) : ∀ {s : ℕ}, IsMixedSmooth α (fun _ : Fin s → ℝ ↦ c)
  | 0 => trivial
  | s + 1 => by
    refine ⟨fun ν _ ↦ ?_, fun j ν' _ _ y _ t _ ↦ ?_, fun _ _ ↦ isMixedSmooth_const α c⟩
    · refine continuousOn_const.congr fun x _ ↦ mixedPartialDeriv_const c ν x
    · have h1 : (fun u ↦ mixedPartialDeriv (Fin.cons j ν') (fun _ ↦ c) (Fin.cons u y)) =
          fun _ ↦ if Fin.cons j ν' = (0 : Fin (s + 1) → ℕ) then c else 0 :=
        funext fun u ↦ mixedPartialDeriv_const c (Fin.cons j ν') (Fin.cons u y)
      have h2 : mixedPartialDeriv (Fin.cons (j + 1) ν') (fun _ ↦ c) (Fin.cons t y) = 0 := by
        rw [mixedPartialDeriv_const]
        split_ifs with h
        · exfalso; exact Nat.succ_ne_zero j (by simpa using congr_fun h 0)
        · rfl
      rw [h1, h2]
      exact hasDerivAt_const t _

end QMC
