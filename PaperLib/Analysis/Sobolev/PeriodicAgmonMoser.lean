module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox
public import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Sobolev.PeriodicDerivativeInterp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tame Periodic Moser Product, Cubic, and Convective Derivative Estimates

This module establishes general-dimension tame periodic Moser `H^n` estimates on `unitPeriodicBox d`
for scalar-vector products `f • g`, cubic vector nonlinearities `‖u‖² • u`, and directional
convection `(u · ∇) u`, combining the multi-index Boolean Leibniz expansion with periodic
`L^{2n/k}` Gagliardo–Nirenberg derivative interpolation.

## Main declarations

* `PeriodicBox.exists_moser_product_bound`.
* `PeriodicBox.exists_moser_cubic_bound`.
* `PeriodicBox.exists_convective_iteratedGrad_l2_bound`.

## References

* John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and
  computational study of the incompressible Toner-Tu Equations*, arXiv:2206.00414 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicBox

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise Real

/-! ### 1. Compact-Set Hölder, Norm Summation, and Masked Leibniz Helpers -/

section Helpers

private lemma setIntegral_rpow_mul_rpow_le_of_isCompact {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] {K : Set α} (hK : IsCompact K)
    {f g : α → ℝ} (hf_c : ContinuousOn f K) (hg_c : ContinuousOn g K)
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hg_nn : ∀ x ∈ K, 0 ≤ g x)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    ∫ x in K, f x ^ p * g x ^ q ∂μ ≤
      (∫ x in K, f x ∂μ) ^ p * (∫ x in K, g x ∂μ) ^ q := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hf_int : IntegrableOn f K μ := hf_c.integrableOn_compact hK
  have hg_int : IntegrableOn g K μ := hg_c.integrableOn_compact hK
  have hfg_int : IntegrableOn (fun x ↦ f x ^ p * g x ^ q) K μ :=
    ((hf_c.rpow_const fun _ _ ↦ Or.inr hp).mul
      (hg_c.rpow_const fun _ _ ↦ Or.inr hq)).integrableOn_compact hK
  have hI_f_nn : 0 ≤ ∫ x in K, f x ∂μ := setIntegral_nonneg hKm hf_nn
  have hI_g_nn : 0 ≤ ∫ x in K, g x ∂μ := setIntegral_nonneg hKm hg_nn
  have hlhs : ENNReal.ofReal (∫ x in K, f x ^ p * g x ^ q ∂μ) =
      ∫⁻ x in K, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (g x) ^ q ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hfg_int (ae_restrict_of_forall_mem hKm fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (hf_nn x hx) p) (Real.rpow_nonneg (hg_nn x hx) q))]
    exact setLIntegral_congr_fun hKm fun x hx ↦ by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nn x hx) p),
        ENNReal.ofReal_rpow_of_nonneg (hf_nn x hx) hp,
        ENNReal.ofReal_rpow_of_nonneg (hg_nn x hx) hq]
  have hrhs : (∫⁻ x in K, ENNReal.ofReal (f x) ∂μ) ^ p *
        (∫⁻ x in K, ENNReal.ofReal (g x) ∂μ) ^ q =
      ENNReal.ofReal ((∫ x in K, f x ∂μ) ^ p * (∫ x in K, g x ∂μ) ^ q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_forall_mem hKm hf_nn),
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_restrict_of_forall_mem hKm hg_nn),
      ENNReal.ofReal_mul (Real.rpow_nonneg hI_f_nn p),
      ENNReal.ofReal_rpow_of_nonneg hI_f_nn hp, ENNReal.ofReal_rpow_of_nonneg hI_g_nn hq]
  have hle := ENNReal.lintegral_mul_norm_pow_le (μ := μ.restrict K)
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal hp hq hpq
  rw [← hlhs, hrhs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

private lemma sum_rpow_le_card_rpow_mul_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, a i) ^ p ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, a i ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Real.zero_rpow hp.ne']
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image a hs
  calc (∑ i ∈ s, a i) ^ p
      ≤ ((s.card : ℝ) * a j) ^ p :=
        Real.rpow_le_rpow (Finset.sum_nonneg ha) ((Finset.sum_le_sum hmax).trans_eq (by simp)) hp.le
    _ = (s.card : ℝ) ^ p * a j ^ p := Real.mul_rpow (Nat.cast_nonneg _) (ha j hj)
    _ ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, a i ^ p :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i hi ↦ Real.rpow_nonneg (ha i hi) p) hj) (by positivity)

private lemma sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ s, a i ^ 2) ≤ ∑ i ∈ s, a i := by
  classical
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg ha, ?_⟩
  induction s using Finset.induction with
  | empty => simp
  | insert j t hjt ih =>
    have hat : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have haj : 0 ≤ a j := ha j (Finset.mem_insert_self j t)
    simp only [Finset.sum_insert hjt]
    nlinarith [ih hat, Finset.sum_nonneg hat]

private lemma sqrt_unitSobolevEnergy_le_sum_unitLpNorm {d n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : ContDiff ℝ n u) :
    Real.sqrt (unitSobolevEnergy n u) ≤
      ∑ α : Fin n → Fin d, unitLpNorm 2 (multiPartialDeriv α u) := by
  have hu0 : ContDiff ℝ ((0 : WithTop ℕ∞) + n) u := by rwa [zero_add]
  have heq : unitSobolevEnergy n u =
      ∑ α : Fin n → Fin d, unitLpNorm 2 (multiPartialDeriv α u) ^ 2 := by
    rw [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
    simp_rw [iteratedGradHSNormSq_def]
    have hint : ∀ α ∈ (Finset.univ : Finset (Fin n → Fin d)),
        IntegrableOn (fun x ↦ ‖multiPartialDeriv α u x‖ ^ 2) (unitPeriodicBox d) volume :=
      fun α _ ↦ (((hu0.boxMultiPartialDeriv α).continuous.norm.pow 2).continuousOn
        |>.integrableOn_compact (isCompact_unitPeriodicBox d))
    rw [integral_finsetSum Finset.univ hint]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Real.rpow_two (unitLpNorm 2 _), unitLpNorm_rpow zero_lt_two]
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦
      (Real.rpow_two ‖multiPartialDeriv α u x‖).symm
  rw [heq]
  exact sqrt_sum_sq_le_sum Finset.univ fun _ _ ↦ unitLpNorm_nonneg _ _

private lemma unitLpNorm_le_card_sq_mul_sum {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {ι : Type*} (s : Finset ι)
    {p : ℝ} (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin d) → E} (hu : Continuous u)
    {g : ι → EuclideanSpace ℝ (Fin d) → F} (hg : ∀ i ∈ s, Continuous (g i))
    (hpt : ∀ x ∈ unitPeriodicBox d, ‖u x‖ ≤ ∑ i ∈ s, ‖g i x‖) :
    unitLpNorm p u ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, unitLpNorm p (g i) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hx0 : ‖u x‖ = 0 := le_antisymm (by simpa using hpt x hx) (norm_nonneg _)
        rw [hx0, Real.zero_rpow hp0.ne']
    rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one, h0,
      Real.zero_rpow (one_div_pos.mpr hp0).ne']
    simp
  · have hcard1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    set S := ∑ i ∈ s, unitLpNorm p (g i)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ unitLpNorm_nonneg _ _
    have hint_le : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p ≤
        (s.card : ℝ) ^ p * ∑ i ∈ s, unitLpNorm p (g i) ^ p := by
      have hdom : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p ≤
          ∫ x in unitPeriodicBox d, (s.card : ℝ) ^ p * ∑ i ∈ s, ‖g i x‖ ^ p :=
        setIntegral_mono_on
          ((hu.norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
            (isCompact_unitPeriodicBox d))
          ((continuous_const.mul (continuous_finsetSum s fun i hi ↦
            (hg i hi).norm.rpow_const fun _ ↦ Or.inr hp0.le)).continuousOn.integrableOn_compact
              (isCompact_unitPeriodicBox d))
          (measurableSet_unitPeriodicBox d) fun x hx ↦
            (Real.rpow_le_rpow (norm_nonneg _) (hpt x hx) hp0.le).trans
              (sum_rpow_le_card_rpow_mul_sum s (fun _ _ ↦ norm_nonneg _) hp0)
      refine hdom.trans_eq ?_
      rw [integral_const_mul, integral_finsetSum s fun i hi ↦
        ((hg i hi).norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
          (isCompact_unitPeriodicBox d)]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (unitLpNorm_rpow hp0 (g i)).symm
    have hsum_S : ∑ i ∈ s, unitLpNorm p (g i) ^ p ≤ (s.card : ℝ) ^ p * S ^ p := by
      calc ∑ i ∈ s, unitLpNorm p (g i) ^ p
          ≤ ∑ _i ∈ s, S ^ p := Finset.sum_le_sum fun i hi ↦
            Real.rpow_le_rpow (unitLpNorm_nonneg _ _)
              (Finset.single_le_sum (fun _ _ ↦ unitLpNorm_nonneg _ _) hi) hp0.le
        _ = (s.card : ℝ) * S ^ p := by simp
        _ ≤ (s.card : ℝ) ^ p * S ^ p := mul_le_mul_of_nonneg_right
            (by simpa using Real.rpow_le_rpow_of_exponent_le hcard1 hp) (by positivity)
    have hall : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p ≤ ((s.card : ℝ) ^ 2 * S) ^ p := by
      refine (hint_le.trans (mul_le_mul_of_nonneg_left hsum_S (by positivity))).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hS_nn, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat, show (2 : ℝ) * p = p + p by ring,
        Real.rpow_add (by positivity), mul_assoc]
    rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hall
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

private def maskedDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {n : ℕ}, (Fin n → Fin d) → (Fin n → Bool) →
      (EuclideanSpace ℝ (Fin d) → E) → EuclideanSpace ℝ (Fin d) → E
  | 0, _, _, h => h
  | _ + 1, α, b, h =>
    if b 0 then coordPartial (α 0) (maskedDeriv (Fin.tail α) (Fin.tail b) h)
    else maskedDeriv (Fin.tail α) (Fin.tail b) h

private def maskWeight : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + maskWeight (Fin.tail b)

private lemma maskWeight_le : ∀ {n : ℕ} (b : Fin n → Bool), maskWeight b ≤ n
  | 0, _ => le_rfl
  | _ + 1, b => by
    have ih := maskWeight_le (Fin.tail b)
    dsimp [maskWeight]; split_ifs <;> omega

private lemma maskWeight_not_add :
    ∀ {n : ℕ} (b : Fin n → Bool), maskWeight b + maskWeight (fun i ↦ !(b i)) = n
  | 0, _ => rfl
  | _ + 1, b => by
    have ih := maskWeight_not_add (Fin.tail b)
    change (if b 0 then 1 else 0) + maskWeight (Fin.tail b) +
      ((if !(b 0) then 1 else 0) + maskWeight (fun i ↦ !(Fin.tail b i))) = _
    cases b 0 <;> simp <;> omega

private lemma maskedDeriv_eq_multiPartialDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∀ {n : ℕ} (α : Fin n → Fin d) (b : Fin n → Bool) (h : EuclideanSpace ℝ (Fin d) → E),
      ∃ γ : Fin (maskWeight b) → Fin d, maskedDeriv α b h = multiPartialDeriv γ h
  | 0, _, _, h => ⟨Fin.elim0, funext fun x ↦ (multiPartialDeriv_zero Fin.elim0 h x).symm⟩
  | _ + 1, α, b, h => by
    obtain ⟨γ, hγ⟩ := maskedDeriv_eq_multiPartialDeriv (Fin.tail α) (Fin.tail b) h
    let t := maskedDeriv (Fin.tail α) (Fin.tail b) h
    let w := maskWeight (Fin.tail b)
    suffices ∀ b₀ : Bool, ∃ γ' : Fin ((if b₀ = true then 1 else 0) + w) → Fin d,
        (if b₀ = true then coordPartial (α 0) t else t) = multiPartialDeriv γ' h from
      this (b 0)
    rintro (_ | _)
    · change ∃ γ' : Fin (0 + w) → Fin d, t = multiPartialDeriv γ' h
      rw [zero_add]
      exact ⟨γ, hγ⟩
    · simp only [↓reduceIte]
      let e : Fin (1 + w) ≃ Fin (w + 1) := finCongr (Nat.add_comm 1 w)
      refine ⟨Fin.cons (α 0) γ ∘ e, ?_⟩
      ext x
      have hcast : ∀ {k l : ℕ} (hk : k = l) (δ : Fin l → Fin d),
          multiPartialDeriv (δ ∘ finCongr hk) h x = multiPartialDeriv δ h x := by
        rintro k _ rfl δ; rfl
      rw [hcast (Nat.add_comm 1 w) (Fin.cons (α 0) γ), multiPartialDeriv_succ,
        Fin.cons_zero, Fin.tail_cons, ← hγ]

private lemma continuous_maskedDeriv {d n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : Fin n → Fin d) (b : Fin n → Bool)
    {h : EuclideanSpace ℝ (Fin d) → E} (hh : ContDiff ℝ n h) :
    Continuous (maskedDeriv α b h) := by
  obtain ⟨γ, hγ⟩ := maskedDeriv_eq_multiPartialDeriv α b h
  rw [hγ]
  have hcd : ContDiff ℝ ((0 : WithTop ℕ∞) + maskWeight b) h := by
    rw [zero_add]; exact hh.of_le (Nat.cast_le.mpr (maskWeight_le b))
  exact (hcd.boxMultiPartialDeriv γ).continuous

private lemma maskedDeriv_smul_leibniz {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∀ {n : ℕ} (α : Fin n → Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
      {g : EuclideanSpace ℝ (Fin d) → E}, ContDiff ℝ n f → ContDiff ℝ n g →
      ∀ x, multiPartialDeriv α (fun y ↦ f y • g y) x =
        ∑ b : Fin n → Bool, maskedDeriv α b f x • maskedDeriv α (fun i ↦ !(b i)) g x
  | 0, α, f, g, _, _, x => by
    have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i ↦ Fin.elim0 i
    rw [multiPartialDeriv_zero, hu, Finset.sum_singleton]
    rfl
  | n + 1, α, f, g, hf, hg, x => by
    have hf' : ContDiff ℝ n f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have hg' : ContDiff ℝ n g := hg.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have htail : multiPartialDeriv (Fin.tail α) (fun y ↦ f y • g y) =
        fun y ↦ ∑ b : Fin n → Bool,
          maskedDeriv (Fin.tail α) b f y • maskedDeriv (Fin.tail α) (fun i ↦ !(b i)) g y :=
      funext (maskedDeriv_smul_leibniz (Fin.tail α) hf' hg')
    have hdiff_f : ∀ b : Fin n → Bool,
        DifferentiableAt ℝ (maskedDeriv (Fin.tail α) b f) x := fun b ↦ by
      obtain ⟨γ, hγ⟩ := maskedDeriv_eq_multiPartialDeriv (Fin.tail α) b f
      rw [hγ]
      have hle : ((1 : WithTop ℕ∞) + (maskWeight b : WithTop ℕ∞)) ≤
          ((n + 1 : ℕ) : WithTop ℕ∞) := by
        have hw := maskWeight_le b
        have hnat : ((1 + maskWeight b : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) :=
          Nat.cast_le.mpr (by omega)
        simpa only [Nat.cast_add, Nat.cast_one] using hnat
      exact ((hf.of_le hle).boxMultiPartialDeriv γ).differentiable one_ne_zero x
    have hdiff_g : ∀ b : Fin n → Bool,
        DifferentiableAt ℝ (maskedDeriv (Fin.tail α) (fun i ↦ !(b i)) g) x := fun b ↦ by
      obtain ⟨γ, hγ⟩ := maskedDeriv_eq_multiPartialDeriv (Fin.tail α) (fun i ↦ !(b i)) g
      rw [hγ]
      have hle : ((1 : WithTop ℕ∞) + (maskWeight (fun i ↦ !(b i)) : WithTop ℕ∞)) ≤
          ((n + 1 : ℕ) : WithTop ℕ∞) := by
        have hw := maskWeight_le (fun i ↦ !(b i))
        have hnat : ((1 + maskWeight (fun i ↦ !(b i)) : ℕ) : WithTop ℕ∞) ≤
            ((n + 1 : ℕ) : WithTop ℕ∞) := Nat.cast_le.mpr (by omega)
        simpa only [Nat.cast_add, Nat.cast_one] using hnat
      exact ((hg.of_le hle).boxMultiPartialDeriv γ).differentiable one_ne_zero x
    have hcp_sum : coordPartial (α 0) (fun y ↦ ∑ b : Fin n → Bool,
          maskedDeriv (Fin.tail α) b f y • maskedDeriv (Fin.tail α) (fun i ↦ !(b i)) g y) x =
        ∑ b : Fin n → Bool,
          (coordPartial (α 0) (maskedDeriv (Fin.tail α) b f) x •
            maskedDeriv (Fin.tail α) (fun i ↦ !(b i)) g x +
          maskedDeriv (Fin.tail α) b f x •
            coordPartial (α 0) (maskedDeriv (Fin.tail α) (fun i ↦ !(b i)) g) x) := by
      have hfd : HasFDerivAt (fun y ↦ ∑ b : Fin n → Bool,
            maskedDeriv (Fin.tail α) b f y • maskedDeriv (Fin.tail α) (fun i ↦ !(b i)) g y)
          (∑ b : Fin n → Bool, fderiv ℝ (fun y ↦
            maskedDeriv (Fin.tail α) b f y •
              maskedDeriv (Fin.tail α) (fun i ↦ !(b i)) g y) x) x :=
        HasFDerivAt.fun_sum fun b _ ↦ ((hdiff_f b).smul (hdiff_g b)).hasFDerivAt
      rw [coordPartial_apply, hfd.fderiv, sum_apply]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [← coordPartial_apply, coordPartial_smul (hdiff_f b) (hdiff_g b)]
    rw [multiPartialDeriv_succ, htail, hcp_sum, Finset.sum_add_distrib]
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Bool) p.1 p.2
        invFun := fun b ↦ (b 0, Fin.tail b)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun b ↦ Fin.cons_self_tail b }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1

private lemma norm_maskedDeriv_le {d n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : Fin n → Fin d) (b : Fin n → Bool) (h : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖maskedDeriv α b h x‖ ≤ iteratedGradHSNorm (maskWeight b) h x := by
  obtain ⟨γ, hγ⟩ := maskedDeriv_eq_multiPartialDeriv α b h
  rw [hγ, iteratedGradHSNorm_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [iteratedGradHSNormSq_def]
  exact Finset.single_le_sum
    (f := fun δ : Fin (maskWeight b) → Fin d ↦ ‖multiPartialDeriv δ h x‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ γ)

private lemma unitLpNorm_two_mul_le_of_iteratedGrad_gn {d m n : ℕ} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hf_cd : ContDiff ℝ n f) (hg_cd : ContDiff ℝ n g)
    (hgn_f : unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f) ≤
      C₁ * (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / (n : ℝ)) *
        unitSupNorm f ^ (1 - (k : ℝ) / (n : ℝ)))
    (hgn_g : unitLpNorm (2 * (n : ℝ) / ((n - k : ℕ) : ℝ)) (iteratedGradHSNorm (n - k) g) ≤
      C₂ * (unitSobolevEnergy n g ^ (1 / 2 : ℝ)) ^ (((n - k : ℕ) : ℝ) / (n : ℝ)) *
        unitSupNorm g ^ (1 - ((n - k : ℕ) : ℝ) / (n : ℝ)))
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hw : Continuous w)
    (hpt : ∀ x ∈ unitPeriodicBox d,
      ‖w x‖ ≤ iteratedGradHSNorm k f x * iteratedGradHSNorm (n - k) g x) :
    unitLpNorm 2 w ≤
      C₁ * C₂ * ((unitSobolevEnergy n f ^ (1 / 2 : ℝ)) * unitSupNorm g) ^ ((k : ℝ) / (n : ℝ)) *
        (unitSupNorm f * (unitSobolevEnergy n g ^ (1 / 2 : ℝ))) ^ (1 - (k : ℝ) / (n : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk1)
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast (show 0 < n - k by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set θ : ℝ := (k : ℝ) / (n : ℝ)
  have hθ_nn : 0 ≤ θ := by positivity
  have h1θ_eq : ((n - k : ℕ) : ℝ) / (n : ℝ) = 1 - θ := by
    rw [Nat.cast_sub hkn.le]; dsimp [θ]; field_simp
  have h1θ_nn : 0 ≤ 1 - θ := h1θ_eq ▸ by positivity
  have hpf_pos : 0 < 2 * (n : ℝ) / (k : ℝ) := by positivity
  have hpg_pos : 0 < 2 * (n : ℝ) / ((n - k : ℕ) : ℝ) := by positivity
  have hc1 : Continuous (fun x ↦
      (iteratedGradHSNorm k f x ^ (2 * (n : ℝ) / (k : ℝ))) ^ θ) :=
    (((hf_cd.of_le (Nat.cast_le.mpr hkn.le)).continuous_iteratedGradHSNorm).rpow_const
      fun _ ↦ Or.inr hpf_pos.le).rpow_const fun _ ↦ Or.inr hθ_nn
  have hc2 : Continuous (fun x ↦
      (iteratedGradHSNorm (n - k) g x ^ (2 * (n : ℝ) / ((n - k : ℕ) : ℝ))) ^ (1 - θ)) :=
    (((hg_cd.of_le (Nat.cast_le.mpr (Nat.sub_le n k))).continuous_iteratedGradHSNorm).rpow_const
      fun _ ↦ Or.inr hpg_pos.le).rpow_const fun _ ↦ Or.inr h1θ_nn
  have hdom : ∫ x in unitPeriodicBox d, ‖w x‖ ^ (2 : ℝ) ≤
      ∫ x in unitPeriodicBox d,
        (iteratedGradHSNorm k f x ^ (2 * (n : ℝ) / (k : ℝ))) ^ θ *
          (iteratedGradHSNorm (n - k) g x ^ (2 * (n : ℝ) / ((n - k : ℕ) : ℝ))) ^ (1 - θ) :=
    setIntegral_mono_on
      ((hw.norm.rpow_const fun _ ↦ Or.inr zero_le_two).continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox d))
      ((hc1.mul hc2).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d))
      (measurableSet_unitPeriodicBox d) fun x hx ↦ by
        rw [← Real.rpow_mul (iteratedGradHSNorm_nonneg k f x),
          ← Real.rpow_mul (iteratedGradHSNorm_nonneg (n - k) g x),
          show 2 * (n : ℝ) / (k : ℝ) * θ = 2 by dsimp [θ]; field_simp,
          show 2 * (n : ℝ) / ((n - k : ℕ) : ℝ) * (1 - θ) = 2 by rw [← h1θ_eq]; field_simp,
          ← Real.mul_rpow (iteratedGradHSNorm_nonneg k f x)
            (iteratedGradHSNorm_nonneg (n - k) g x)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hpt x hx) zero_le_two
  have hhol := setIntegral_rpow_mul_rpow_le_of_isCompact volume (isCompact_unitPeriodicBox d)
    (f := fun x ↦ iteratedGradHSNorm k f x ^ (2 * (n : ℝ) / (k : ℝ)))
    (g := fun x ↦ iteratedGradHSNorm (n - k) g x ^ (2 * (n : ℝ) / ((n - k : ℕ) : ℝ)))
    (((hf_cd.of_le (Nat.cast_le.mpr hkn.le)).continuous_iteratedGradHSNorm.rpow_const
      fun _ ↦ Or.inr hpf_pos.le).continuousOn)
    (((hg_cd.of_le (Nat.cast_le.mpr (Nat.sub_le n k))).continuous_iteratedGradHSNorm.rpow_const
      fun _ ↦ Or.inr hpg_pos.le).continuousOn)
    (fun x _ ↦ Real.rpow_nonneg (iteratedGradHSNorm_nonneg k f x) _)
    (fun x _ ↦ Real.rpow_nonneg (iteratedGradHSNorm_nonneg (n - k) g x) _)
    (p := θ) (q := 1 - θ) hθ_nn h1θ_nn (by ring)
  have hint_f_nn : 0 ≤ ∫ x in unitPeriodicBox d,
      iteratedGradHSNorm k f x ^ (2 * (n : ℝ) / (k : ℝ)) :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (iteratedGradHSNorm_nonneg k f x) _
  have hint_g_nn : 0 ≤ ∫ x in unitPeriodicBox d,
      iteratedGradHSNorm (n - k) g x ^ (2 * (n : ℝ) / ((n - k : ℕ) : ℝ)) :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (iteratedGradHSNorm_nonneg (n - k) g x) _
  have hl2_le : unitLpNorm 2 w ≤
      unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f) *
        unitLpNorm (2 * (n : ℝ) / ((n - k : ℕ) : ℝ)) (iteratedGradHSNorm (n - k) g) := by
    rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (hdom.trans hhol)
      (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hint_f_nn _) (Real.rpow_nonneg hint_g_nn _),
      ← Real.rpow_mul hint_f_nn, ← Real.rpow_mul hint_g_nn,
      show θ * (1 / 2) = 1 / (2 * (n : ℝ) / (k : ℝ)) by dsimp [θ]; field_simp,
      show (1 - θ) * (1 / 2) = 1 / (2 * (n : ℝ) / ((n - k : ℕ) : ℝ)) by
        rw [← h1θ_eq]; field_simp]
    have hnorm_f : unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f) =
        (∫ x in unitPeriodicBox d,
          iteratedGradHSNorm k f x ^ (2 * (n : ℝ) / (k : ℝ))) ^
            (1 / (2 * (n : ℝ) / (k : ℝ))) := by
      rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
      congr 1
      exact setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ by
        rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg _ _ x)]
    have hnorm_g : unitLpNorm (2 * (n : ℝ) / ((n - k : ℕ) : ℝ)) (iteratedGradHSNorm (n - k) g) =
        (∫ x in unitPeriodicBox d,
          iteratedGradHSNorm (n - k) g x ^ (2 * (n : ℝ) / ((n - k : ℕ) : ℝ))) ^
            (1 / (2 * (n : ℝ) / ((n - k : ℕ) : ℝ))) := by
      rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
      congr 1
      exact setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ by
        rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg _ _ x)]
    rw [← hnorm_f, ← hnorm_g]
  rw [h1θ_eq, show 1 - (1 - θ) = θ by ring] at hgn_g
  refine hl2_le.trans ((mul_le_mul hgn_f hgn_g (unitLpNorm_nonneg _ _) (by
    exact mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg
      (Real.rpow_nonneg (unitSobolevEnergy_nonneg n f) _) _))
      (Real.rpow_nonneg (unitSupNorm_nonneg f) _))).trans_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg (unitSobolevEnergy_nonneg n f) _) (unitSupNorm_nonneg g),
    Real.mul_rpow (unitSupNorm_nonneg f) (Real.rpow_nonneg (unitSobolevEnergy_nonneg n g) _)]
  ring

private lemma multiPartialDeriv_finset_sum {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) :
    ∀ {n : ℕ} (α : Fin n → Fin d) {f : ι → EuclideanSpace ℝ (Fin d) → E},
      (∀ i ∈ s, ContDiff ℝ n (f i)) →
      ∀ x, multiPartialDeriv α (fun y ↦ ∑ i ∈ s, f i y) x =
        ∑ i ∈ s, multiPartialDeriv α (f i) x
  | 0, α, _, _, x => by simp [multiPartialDeriv_zero]
  | n + 1, α, f, hf, x => by
    have htail : multiPartialDeriv (Fin.tail α) (fun y ↦ ∑ i ∈ s, f i y) =
        fun y ↦ ∑ i ∈ s, multiPartialDeriv (Fin.tail α) (f i) y :=
      funext (multiPartialDeriv_finset_sum s (Fin.tail α)
        (fun i hi ↦ (hf i hi).of_le (Nat.cast_le.mpr (Nat.le_succ n))))
    have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (multiPartialDeriv (Fin.tail α) (f i)) x :=
      fun i hi ↦ (((hf i hi).of_le (by push_cast; rw [add_comm])).boxMultiPartialDeriv
        (Fin.tail α)).differentiable one_ne_zero x
    have hfd : HasFDerivAt (fun y ↦ ∑ i ∈ s, multiPartialDeriv (Fin.tail α) (f i) y)
        (∑ i ∈ s, fderiv ℝ (multiPartialDeriv (Fin.tail α) (f i)) x) x :=
      HasFDerivAt.fun_sum fun i hi ↦ (hdiff i hi).hasFDerivAt
    rw [multiPartialDeriv_succ, htail, coordPartial_apply, hfd.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← coordPartial_apply, ← multiPartialDeriv_succ]

private lemma sqrt_unitSobolevEnergy_finset_sum_le {d n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → E}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    Real.sqrt (unitSobolevEnergy n (fun y ↦ ∑ i ∈ s, f i y)) ≤
      (s.card : ℝ) ^ 2 * ∑ i ∈ s, Real.sqrt (unitSobolevEnergy n (f i)) := by
  have hsum_cd : ContDiff ℝ n (fun y ↦ ∑ i ∈ s, f i y) := ContDiff.sum hf
  have hsq : ∀ u : EuclideanSpace ℝ (Fin d) → E,
      Real.sqrt (unitSobolevEnergy n u) = unitLpNorm 2 (iteratedGradHSNorm n u) := fun u ↦ by
    rw [← unitLpNorm_two_iteratedGradHSNorm_sq, Real.sqrt_sq (unitLpNorm_nonneg _ _)]
  rw [hsq]
  simp_rw [hsq]
  refine unitLpNorm_le_card_sq_mul_sum s one_le_two hsum_cd.continuous_iteratedGradHSNorm
    (fun i hi ↦ (hf i hi).continuous_iteratedGradHSNorm) fun x _ ↦ ?_
  rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg n _ x)]
  simp_rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg n _ x)]
  rw [iteratedGradHSNorm_def, iteratedGradHSNormSq_def]
  have hpt : ∑ α : Fin n → Fin d, ‖multiPartialDeriv α (fun y ↦ ∑ i ∈ s, f i y) x‖ ^ 2 ≤
      (∑ i ∈ s, iteratedGradHSNorm n (f i) x) ^ 2 := by
    have htri : ∀ α : Fin n → Fin d,
        ‖multiPartialDeriv α (fun y ↦ ∑ i ∈ s, f i y) x‖ ≤
          ∑ i ∈ s, ‖multiPartialDeriv α (f i) x‖ := fun α ↦ by
      rw [multiPartialDeriv_finset_sum s α hf x]; exact norm_sum_le _ _
    have h1 : ∑ α : Fin n → Fin d, ‖multiPartialDeriv α (fun y ↦ ∑ i ∈ s, f i y) x‖ ^ 2 ≤
        ∑ α : Fin n → Fin d, (∑ i ∈ s, ‖multiPartialDeriv α (f i) x‖) ^ 2 :=
      Finset.sum_le_sum fun α _ ↦ pow_le_pow_left₀ (norm_nonneg _) (htri α) 2
    have h2 : ∑ α : Fin n → Fin d, (∑ i ∈ s, ‖multiPartialDeriv α (f i) x‖) ^ 2 ≤
        (∑ i ∈ s, iteratedGradHSNorm n (f i) x) ^ 2 := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq rfl
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Fin d))
        (fun α ↦ ‖multiPartialDeriv α (f i) x‖) (fun α ↦ ‖multiPartialDeriv α (f j) x‖)
      have hnn : 0 ≤ ∑ α : Fin n → Fin d,
          ‖multiPartialDeriv α (f i) x‖ * ‖multiPartialDeriv α (f j) x‖ :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [← iteratedGradHSNormSq_def, ← iteratedGradHSNormSq_def,
        ← sq_iteratedGradHSNorm, ← sq_iteratedGradHSNorm, ← mul_pow] at hcs
      have hsqrt := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq hnn, Real.sqrt_sq (mul_nonneg (iteratedGradHSNorm_nonneg n (f i) x)
        (iteratedGradHSNorm_nonneg n (f j) x))] at hsqrt
    exact h1.trans h2
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ iteratedGradHSNorm_nonneg n (f i) x, hpt⟩

end Helpers

/-! ### 2. Tame Periodic Moser Product, Cubic, and Convective Derivative Bounds -/

section TameMoser

/-- Tame periodic Moser product estimate on `unitPeriodicBox d`:
for `n ≥ 1`, spatially `1`-periodic `f ∈ C^n(ℝ^d, ℝ)` and `g ∈ C^n(ℝ^d, ℝ^m)`,
`√(H_n(f • g)) ≤ C * (‖f‖_∞ √(H_n(g)) + √(H_n(f)) ‖g‖_∞)`. -/
theorem exists_moser_product_bound {d m n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)),
      IsSpatiallyPeriodic 1 f → IsSpatiallyPeriodic 1 g → ContDiff ℝ n f → ContDiff ℝ n g →
        Real.sqrt (unitSobolevEnergy n (fun x ↦ f x • g x)) ≤
          C * (unitSupNorm f * Real.sqrt (unitSobolevEnergy n g) +
            Real.sqrt (unitSobolevEnergy n f) * unitSupNorm g) := by
  have hgn_f : ∀ k : ℕ, ∃ C > 0, 1 ≤ k → k < n → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsSpatiallyPeriodic 1 f → ContDiff ℝ n f →
        unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f) ≤
          C * (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / (n : ℝ)) *
            unitSupNorm f ^ (1 - (k : ℝ) / (n : ℝ)) := fun k ↦ by
    by_cases h : 1 ≤ k ∧ k < n
    · obtain ⟨C, hC, h⟩ := exists_unitLpNorm_iteratedGrad_scalar_le_gn (d := d) h.1 h.2
      exact ⟨C, hC, fun _ _ ↦ h⟩
    · exact ⟨1, zero_lt_one, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  have hgn_g : ∀ k : ℕ, ∃ C > 0, 1 ≤ k → k < n →
      ∀ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m),
        IsSpatiallyPeriodic 1 g → ContDiff ℝ n g →
          unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k g) ≤
            C * (unitSobolevEnergy n g ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / (n : ℝ)) *
              unitSupNorm g ^ (1 - (k : ℝ) / (n : ℝ)) := fun k ↦ by
    by_cases h : 1 ≤ k ∧ k < n
    · obtain ⟨C, hC, h⟩ := exists_unitLpNorm_iteratedGrad_le_gn (d := d) (m := m) h.1 h.2
      exact ⟨C, hC, fun _ _ ↦ h⟩
    · exact ⟨1, zero_lt_one, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose Cf hCf_pos hCf using hgn_f
  choose Cg hCg_pos hCg using hgn_g
  let M : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), Cf k * Cg (n - k)
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s := Finset.range (n + 1))
      fun j _ ↦ mul_nonneg (hCf_pos j).le (hCg_pos (n - j)).le]
  have hM_pos : 0 < M := by linarith
  let C : ℝ := (Fintype.card (Fin n → Fin d) : ℝ) * (2 ^ n : ℝ) ^ 3 * M + 1
  refine ⟨C, by positivity, fun f g hf_per hg_per hf_cd hg_cd ↦ ?_⟩
  set R := unitSupNorm f * Real.sqrt (unitSobolevEnergy n g) +
    Real.sqrt (unitSobolevEnergy n f) * unitSupNorm g
  have hR_nn : 0 ≤ R := add_nonneg (mul_nonneg (unitSupNorm_nonneg f) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (unitSupNorm_nonneg g))
  have hterm : ∀ (α : Fin n → Fin d) (b : Fin n → Bool),
      unitLpNorm 2 (fun x ↦ maskedDeriv α b f x • maskedDeriv α (fun i ↦ !(b i)) g x) ≤
        M * R := by
    intro α b
    set k := maskWeight b
    have hk_le : k ≤ n := maskWeight_le b
    have hnk_eq : maskWeight (fun i ↦ !(b i)) = n - k := by
      have := maskWeight_not_add b; omega
    have hw_cont : Continuous (fun x ↦
        maskedDeriv α b f x • maskedDeriv α (fun i ↦ !(b i)) g x) :=
      (continuous_maskedDeriv α b hf_cd).smul
        (continuous_maskedDeriv α (fun i ↦ !(b i)) hg_cd)
    have hpt : ∀ x, ‖maskedDeriv α b f x • maskedDeriv α (fun i ↦ !(b i)) g x‖ ≤
        iteratedGradHSNorm k f x * iteratedGradHSNorm (n - k) g x := fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul (norm_maskedDeriv_le α b f x)
        (hnk_eq ▸ norm_maskedDeriv_le α (fun i ↦ !(b i)) g x) (norm_nonneg _)
        (iteratedGradHSNorm_nonneg k f x)
    by_cases hk0 : k = 0
    · have h0 : unitLpNorm 2 (fun x ↦ maskedDeriv α b f x • maskedDeriv α (fun i ↦ !(b i)) g x) ≤
          unitSupNorm f * Real.sqrt (unitSobolevEnergy n g) := by
        rw [← Real.sqrt_sq (unitLpNorm_nonneg 2 _)]
        refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (unitSupNorm_nonneg f) (Real.sqrt_nonneg _), ?_⟩
        rw [mul_pow, Real.sq_sqrt (unitSobolevEnergy_nonneg n g), ← Real.rpow_two,
          unitLpNorm_rpow zero_lt_two, unitSobolevEnergy_def, periodicSobolevEnergy_def,
          periodicBox_one, ← integral_const_mul]
        refine setIntegral_mono_on
          ((hw_cont.norm.rpow_const fun _ ↦ Or.inr zero_le_two).continuousOn.integrableOn_compact
            (isCompact_unitPeriodicBox d))
          ((continuous_const.mul hg_cd.continuous_iteratedGradHSNormSq).continuousOn
            |>.integrableOn_compact (isCompact_unitPeriodicBox d))
          (measurableSet_unitPeriodicBox d) fun x hx ↦ ?_
        have hpx := hpt x
        rw [hk0, Nat.sub_zero, iteratedGradHSNorm_zero] at hpx
        rw [Real.rpow_two, ← sq_iteratedGradHSNorm, ← mul_pow]
        have hf_sup : ‖f x‖ ≤ unitSupNorm f := by
          simpa [periodicSupNorm_one, periodicBox_one] using
            norm_le_periodicSupNorm_of_mem hf_cd.continuous hx
        exact pow_le_pow_left₀ (norm_nonneg _)
          (hpx.trans (mul_le_mul_of_nonneg_right hf_sup (iteratedGradHSNorm_nonneg n g x))) 2
      have hle_R : unitSupNorm f * Real.sqrt (unitSobolevEnergy n g) ≤ R := by
        dsimp [R]; linarith [mul_nonneg (Real.sqrt_nonneg (unitSobolevEnergy n f))
          (unitSupNorm_nonneg g)]
      exact h0.trans (hle_R.trans (by nlinarith))
    · by_cases hkn : k = n
      · have hn_bd : unitLpNorm 2
            (fun x ↦ maskedDeriv α b f x • maskedDeriv α (fun i ↦ !(b i)) g x) ≤
            Real.sqrt (unitSobolevEnergy n f) * unitSupNorm g := by
          rw [← Real.sqrt_sq (unitLpNorm_nonneg 2 _)]
          refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (unitSupNorm_nonneg g), ?_⟩
          rw [mul_pow, Real.sq_sqrt (unitSobolevEnergy_nonneg n f), ← Real.rpow_two,
            unitLpNorm_rpow zero_lt_two, unitSobolevEnergy_def, periodicSobolevEnergy_def,
            periodicBox_one, ← integral_mul_const]
          refine setIntegral_mono_on
            ((hw_cont.norm.rpow_const fun _ ↦ Or.inr zero_le_two).continuousOn.integrableOn_compact
              (isCompact_unitPeriodicBox d))
            ((hf_cd.continuous_iteratedGradHSNormSq.mul continuous_const).continuousOn
              |>.integrableOn_compact (isCompact_unitPeriodicBox d))
            (measurableSet_unitPeriodicBox d) fun x hx ↦ ?_
          have hpx := hpt x
          rw [hkn, Nat.sub_self, iteratedGradHSNorm_zero] at hpx
          rw [Real.rpow_two, ← sq_iteratedGradHSNorm, ← mul_pow]
          have hg_sup : ‖g x‖ ≤ unitSupNorm g := by
            simpa [periodicSupNorm_one, periodicBox_one] using
              norm_le_periodicSupNorm_of_mem hg_cd.continuous hx
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hpx.trans (mul_le_mul_of_nonneg_left hg_sup (iteratedGradHSNorm_nonneg n f x))) 2
        have hle_R : Real.sqrt (unitSobolevEnergy n f) * unitSupNorm g ≤ R := by
          dsimp [R]; linarith [mul_nonneg (unitSupNorm_nonneg f)
            (Real.sqrt_nonneg (unitSobolevEnergy n g))]
        exact hn_bd.trans (hle_R.trans (by nlinarith))
      · have hk1 : 1 ≤ k := by omega
        have hk_lt : k < n := by omega
        have hgn := unitLpNorm_two_mul_le_of_iteratedGrad_gn hk1 hk_lt
          (hCf_pos k) hf_cd hg_cd
          (hCf k hk1 hk_lt f hf_per hf_cd) (hCg (n - k) (by omega) (by omega) g hg_per hg_cd)
          hw_cont (fun x _ ↦ hpt x)
        rw [← Real.sqrt_eq_rpow (unitSobolevEnergy n f),
          ← Real.sqrt_eq_rpow (unitSobolevEnergy n g)] at hgn
        have hyoung := Real.geom_mean_le_arith_mean2_weighted
          (w₁ := (k : ℝ) / (n : ℝ)) (w₂ := 1 - (k : ℝ) / (n : ℝ))
          (p₁ := Real.sqrt (unitSobolevEnergy n f) * unitSupNorm g)
          (p₂ := unitSupNorm f * Real.sqrt (unitSobolevEnergy n g))
          (by positivity)
          (by rw [sub_nonneg, div_le_one (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn))]
              exact_mod_cast hk_lt.le)
          (mul_nonneg (Real.sqrt_nonneg _) (unitSupNorm_nonneg g))
          (mul_nonneg (unitSupNorm_nonneg f) (Real.sqrt_nonneg _)) (by ring)
        have hyoung_R : ((Real.sqrt (unitSobolevEnergy n f) * unitSupNorm g) ^
              ((k : ℝ) / (n : ℝ)) *
            (unitSupNorm f * Real.sqrt (unitSobolevEnergy n g)) ^
              (1 - (k : ℝ) / (n : ℝ))) ≤ R := by
          have hk_le1 : (k : ℝ) / (n : ℝ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn))]
            exact_mod_cast hk_lt.le
          have h1k_le1 : 1 - (k : ℝ) / (n : ℝ) ≤ 1 := by
            linarith [show (0 : ℝ) ≤ (k : ℝ) / n by positivity]
          have hp1_nn : 0 ≤ Real.sqrt (unitSobolevEnergy n f) * unitSupNorm g :=
            mul_nonneg (Real.sqrt_nonneg _) (unitSupNorm_nonneg g)
          have hp2_nn : 0 ≤ unitSupNorm f * Real.sqrt (unitSobolevEnergy n g) :=
            mul_nonneg (unitSupNorm_nonneg f) (Real.sqrt_nonneg _)
          dsimp [R]; nlinarith
        have hcc_le : Cf k * Cg (n - k) ≤ M := by
          have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          have hsing := Finset.single_le_sum (f := fun j ↦ Cf j * Cg (n - j))
            (fun j _ ↦ mul_nonneg (hCf_pos j).le (hCg_pos (n - j)).le) hmem
          dsimp [M]; linarith
        calc unitLpNorm 2 (fun x ↦ maskedDeriv α b f x • maskedDeriv α (fun i ↦ !(b i)) g x)
            ≤ Cf k * Cg (n - k) * (((Real.sqrt (unitSobolevEnergy n f) * unitSupNorm g) ^
                ((k : ℝ) / (n : ℝ))) *
                ((unitSupNorm f * Real.sqrt (unitSobolevEnergy n g)) ^
                  (1 - (k : ℝ) / (n : ℝ)))) := by simpa only [mul_assoc] using hgn
          _ ≤ Cf k * Cg (n - k) * R := mul_le_mul_of_nonneg_left hyoung_R
              (mul_nonneg (hCf_pos k).le (hCg_pos (n - k)).le)
          _ ≤ M * R := mul_le_mul_of_nonneg_right hcc_le hR_nn
  have hα_bd : ∀ α : Fin n → Fin d,
      unitLpNorm 2 (multiPartialDeriv α (fun x ↦ f x • g x)) ≤ (2 ^ n : ℝ) ^ 3 * M * R := by
    intro α
    have hfg0 : ContDiff ℝ ((0 : WithTop ℕ∞) + n) (fun x ↦ f x • g x) := by
      rw [zero_add]; exact hf_cd.smul hg_cd
    have hcont_α : Continuous (multiPartialDeriv α (fun x ↦ f x • g x)) :=
      (hfg0.boxMultiPartialDeriv α).continuous
    have hsum := unitLpNorm_le_card_sq_mul_sum (Finset.univ : Finset (Fin n → Bool)) one_le_two
      hcont_α (fun b _ ↦ (continuous_maskedDeriv α b hf_cd).smul
        (continuous_maskedDeriv α (fun i ↦ !(b i)) hg_cd))
      fun x _ ↦ by
        rw [maskedDeriv_smul_leibniz α hf_cd hg_cd x]
        exact norm_sum_le _ _
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by simp
    calc unitLpNorm 2 (multiPartialDeriv α (fun x ↦ f x • g x))
        ≤ (2 ^ n : ℝ) ^ 2 * ∑ _b : Fin n → Bool, M * R := by
          simpa only [Finset.card_univ, hcard] using
            hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hterm α b)
              (by positivity))
      _ = (2 ^ n : ℝ) ^ 3 * M * R := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  calc Real.sqrt (unitSobolevEnergy n (fun x ↦ f x • g x))
      ≤ ∑ α : Fin n → Fin d, unitLpNorm 2 (multiPartialDeriv α (fun x ↦ f x • g x)) :=
        sqrt_unitSobolevEnergy_le_sum_unitLpNorm (hf_cd.smul hg_cd)
    _ ≤ ∑ _α : Fin n → Fin d, (2 ^ n : ℝ) ^ 3 * M * R := Finset.sum_le_sum fun α _ ↦ hα_bd α
    _ = (Fintype.card (Fin n → Fin d) : ℝ) * (2 ^ n : ℝ) ^ 3 * M * R := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ C * R := by dsimp [C]; nlinarith

/-- Tame periodic Moser cubic derivative estimate on `unitPeriodicBox d`:
for `n ≥ 1` and spatially `1`-periodic `u ∈ C^n(ℝ^d, ℝ^m)`,
`√(H_n(‖u‖² • u)) ≤ C * ‖u‖_∞² * √(H_n(u))`. -/
theorem exists_moser_cubic_bound {d m n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ n u →
        Real.sqrt (unitSobolevEnergy n (fun x ↦ ‖u x‖ ^ 2 • u x)) ≤
          C * unitSupNorm u ^ 2 * Real.sqrt (unitSobolevEnergy n u) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_moser_product_bound (d := d) (m := 1) hn
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_moser_product_bound (d := d) (m := m) hn
  let C : ℝ := C₂ * (1 + 2 * (m : ℝ) ^ 3 * C₁) + 1
  refine ⟨C, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  let sqU : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖u x‖ ^ 2
  have hsqU_eq : sqU = fun x ↦ ∑ i : Fin m, (u x i) * (u x i) := by
    ext x; dsimp [sqU]; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hsqU_per : IsSpatiallyPeriodic 1 sqU := fun x j ↦ by dsimp [sqU]; rw [hu_per x j]
  have hsqU_cd : ContDiff ℝ n sqU := by
    rw [hsqU_eq]
    exact ContDiff.sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_cd).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_cd)
  have hsqU_sup : unitSupNorm sqU ≤ unitSupNorm u ^ 2 :=
    unitSupNorm_le fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (by
        simpa [periodicSupNorm_one, periodicBox_one] using
          norm_le_periodicSupNorm_of_mem hu_cd.continuous hx) 2
  have hsqU_en : Real.sqrt (unitSobolevEnergy n sqU) ≤
      2 * (m : ℝ) ^ 3 * C₁ * unitSupNorm u * Real.sqrt (unitSobolevEnergy n u) := by
    have hcomp_sq : ∀ i : Fin m,
        Real.sqrt (unitSobolevEnergy n (fun x ↦ (u x i) * (u x i))) ≤
          2 * C₁ * unitSupNorm u * Real.sqrt (unitSobolevEnergy n u) := by
      intro i
      let ui : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x i
      let vi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1) :=
        fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u x i)
      have hui_per : IsSpatiallyPeriodic 1 ui := fun x j ↦ by dsimp [ui]; rw [hu_per x j]
      have hvi_per : IsSpatiallyPeriodic 1 vi := fun x j ↦ by ext _; dsimp [vi]; rw [hu_per x j]
      have hui_cd : ContDiff ℝ n ui := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_cd
      have hvi_cd : ContDiff ℝ n vi :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ ↦ hui_cd)
      have hprod_en : unitSobolevEnergy n (fun x ↦ ui x • vi x) =
          unitSobolevEnergy n (fun x ↦ ui x * ui x) := by
        simp only [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
        refine setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ ?_
        simp only [iteratedGradHSNormSq_def]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          multiPartialDeriv_euclidean_apply (u := fun y ↦ ui y • vi y) α (hui_cd.smul hvi_cd) x 0]
        rfl
      have hvi_en : unitSobolevEnergy n vi = unitSobolevEnergy n ui := by
        simp only [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
        refine setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ ?_
        simp only [iteratedGradHSNormSq_def]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          multiPartialDeriv_euclidean_apply α hvi_cd x 0]
      have hui_en : unitSobolevEnergy n ui ≤ unitSobolevEnergy n u := by
        rw [unitSobolevEnergy_def, unitSobolevEnergy_def, periodicSobolevEnergy_def,
          periodicSobolevEnergy_def, periodicBox_one]
        refine setIntegral_mono_on
          (hui_cd.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
            (isCompact_unitPeriodicBox d))
          (hu_cd.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
            (isCompact_unitPeriodicBox d))
          (measurableSet_unitPeriodicBox d) fun x _ ↦ by
            simp only [iteratedGradHSNormSq_def]
            refine Finset.sum_le_sum fun α _ ↦ ?_
            rw [← multiPartialDeriv_euclidean_apply α hu_cd x i, EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (f := fun j : Fin m ↦ ‖multiPartialDeriv α u x j‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hui_sup : unitSupNorm ui ≤ unitSupNorm u :=
        unitSupNorm_le fun x hx ↦ by
          have h1 : ‖ui x‖ ≤ ‖u x‖ := by simpa [ui] using PiLp.norm_apply_le (u x) i
          exact h1.trans (by
            simpa [periodicSupNorm_one, periodicBox_one] using
              norm_le_periodicSupNorm_of_mem hu_cd.continuous hx)
      have hvi_sup : unitSupNorm vi = unitSupNorm ui := by
        simp only [unitSupNorm_def, periodicSupNorm_def]
        congr 1; ext r; simp only [Set.mem_image]
        have hnorm : ∀ x, ‖vi x‖ = ‖ui x‖ := fun x ↦ by
          simp [vi, ui, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
        simp_rw [hnorm]
      have hm1 := hC₁ ui vi hui_per hvi_per hui_cd hvi_cd
      rw [hprod_en, hvi_en, hvi_sup] at hm1
      have h1 : Real.sqrt (unitSobolevEnergy n ui) ≤ Real.sqrt (unitSobolevEnergy n u) :=
        Real.sqrt_le_sqrt hui_en
      have h2 : unitSupNorm ui * Real.sqrt (unitSobolevEnergy n ui) ≤
          unitSupNorm u * Real.sqrt (unitSobolevEnergy n u) :=
        mul_le_mul hui_sup h1 (Real.sqrt_nonneg _) (unitSupNorm_nonneg u)
      nlinarith [hC₁_pos]
    have hsum := sqrt_unitSobolevEnergy_finset_sum_le (Finset.univ : Finset (Fin m))
      (f := fun i x ↦ (u x i) * (u x i)) fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_cd).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_cd)
    rw [hsqU_eq]
    calc Real.sqrt (unitSobolevEnergy n fun y ↦ ∑ i : Fin m, u y i * u y i)
        ≤ (m : ℝ) ^ 2 * ∑ i : Fin m, Real.sqrt (unitSobolevEnergy n fun x ↦ u x i * u x i) := by
          simpa only [Finset.card_univ, Fintype.card_fin] using hsum
      _ ≤ (m : ℝ) ^ 2 * ∑ _i : Fin m,
            (2 * C₁ * unitSupNorm u * Real.sqrt (unitSobolevEnergy n u)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcomp_sq i) (by positivity)
      _ = 2 * (m : ℝ) ^ 3 * C₁ * unitSupNorm u * Real.sqrt (unitSobolevEnergy n u) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hfinal := hC₂ sqU u hsqU_per hu_per hsqU_cd hu_cd
  have h1 : unitSupNorm sqU * Real.sqrt (unitSobolevEnergy n u) ≤
      unitSupNorm u ^ 2 * Real.sqrt (unitSobolevEnergy n u) :=
    mul_le_mul_of_nonneg_right hsqU_sup (Real.sqrt_nonneg _)
  have h2 : Real.sqrt (unitSobolevEnergy n sqU) * unitSupNorm u ≤
      2 * (m : ℝ) ^ 3 * C₁ * unitSupNorm u ^ 2 * Real.sqrt (unitSobolevEnergy n u) := by
    have := mul_le_mul_of_nonneg_right hsqU_en (unitSupNorm_nonneg u)
    linarith
  have hbase_nn : 0 ≤ unitSupNorm u ^ 2 * Real.sqrt (unitSobolevEnergy n u) :=
    mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  dsimp [C]; nlinarith [hfinal, hC₂_pos]

/-- Tame periodic convective derivative estimate on `unitPeriodicBox d`:
for every `n : ℕ` and spatially `1`-periodic `u ∈ C^{n+1}(ℝ^d, ℝ^d)`,
`√(H_n((u · ∇) u)) ≤ C * ‖u‖_∞ * √(H_{n+1}(u))`. -/
theorem exists_convective_iteratedGrad_l2_bound {d n : ℕ} :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ (n + 1 : ℕ) u →
        Real.sqrt (unitSobolevEnergy n (TauCeti.PDE.directionalConvection u u)) ≤
          C * unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u) := by
  have hgn_s : ∀ k : ℕ, ∃ C > 0, 1 ≤ k → k < n + 1 → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsSpatiallyPeriodic 1 f → ContDiff ℝ (n + 1 : ℕ) f →
        unitLpNorm (2 * ((n + 1 : ℕ) : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f) ≤
          C * (unitSobolevEnergy (n + 1) f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            unitSupNorm f ^ (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) := fun k ↦ by
    by_cases h : 1 ≤ k ∧ k < n + 1
    · obtain ⟨C, hC, h⟩ := exists_unitLpNorm_iteratedGrad_scalar_le_gn (d := d) h.1 h.2
      exact ⟨C, hC, fun _ _ ↦ h⟩
    · exact ⟨1, zero_lt_one, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  have hgn_v : ∀ k : ℕ, ∃ C > 0, 1 ≤ k → k < n + 1 →
      ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsSpatiallyPeriodic 1 f → ContDiff ℝ (n + 1 : ℕ) f →
          unitLpNorm (2 * ((n + 1 : ℕ) : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f) ≤
            C * (unitSobolevEnergy (n + 1) f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              unitSupNorm f ^ (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) := fun k ↦ by
    by_cases h : 1 ≤ k ∧ k < n + 1
    · obtain ⟨C, hC, h⟩ := exists_unitLpNorm_iteratedGrad_le_gn (d := d) (m := d) h.1 h.2
      exact ⟨C, hC, fun _ _ ↦ h⟩
    · exact ⟨1, zero_lt_one, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose Cs hCs_pos hCs using hgn_s
  choose Cv hCv_pos hCv using hgn_v
  let M : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), Cs k * Cv (n + 1 - k)
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s := Finset.range (n + 1))
      fun k _ ↦ mul_nonneg (hCs_pos k).le (hCv_pos (n + 1 - k)).le]
  have hM_pos : 0 < M := by linarith
  let C : ℝ := (d : ℝ) ^ 3 * (Fintype.card (Fin n → Fin d) : ℝ) * (2 ^ n : ℝ) ^ 3 * M + 1
  refine ⟨C, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  have hconv_eq : TauCeti.PDE.directionalConvection u u =
      fun x ↦ ∑ j : Fin d, (u x j) • coordPartial j u x := by
    ext x i
    rw [TauCeti.PDE.directionalConvection_apply]
    have hux : u x = ∑ j : Fin d, (u x j) • EuclideanSpace.single j (1 : ℝ) := by
      ext l; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hux]
    rw [map_sum]
    simp only [map_smul, ← coordPartial_apply]
  have hbase_nn : 0 ≤ unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u) :=
    mul_nonneg (unitSupNorm_nonneg u) (Real.sqrt_nonneg _)
  have hcoord_bd : ∀ j : Fin d,
      Real.sqrt (unitSobolevEnergy n (fun x ↦ (u x j) • coordPartial j u x)) ≤
        (Fintype.card (Fin n → Fin d) : ℝ) * (2 ^ n : ℝ) ^ 3 * M *
          unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u) := by
    intro j
    let uj : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x j
    let vj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := coordPartial j u
    have huj_per : IsSpatiallyPeriodic 1 uj := fun x l ↦ by dsimp [uj]; rw [hu_per x l]
    have huj_cd : ContDiff ℝ (n + 1 : ℕ) uj := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu_cd
    have huj_n : ContDiff ℝ n uj := huj_cd.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have hvj_cd : ContDiff ℝ n vj := hu_cd.coordPartial (m := n) (by push_cast; rfl) j
    have huj_sup : unitSupNorm uj ≤ unitSupNorm u :=
      unitSupNorm_le fun x hx ↦ by
        have h1 : ‖uj x‖ ≤ ‖u x‖ := by simpa [uj] using PiLp.norm_apply_le (u x) j
        exact h1.trans (by
          simpa [periodicSupNorm_one, periodicBox_one] using
            norm_le_periodicSupNorm_of_mem hu_cd.continuous hx)
    have huj_en : unitSobolevEnergy (n + 1) uj ≤ unitSobolevEnergy (n + 1) u := by
      rw [unitSobolevEnergy_def, unitSobolevEnergy_def, periodicSobolevEnergy_def,
        periodicSobolevEnergy_def, periodicBox_one]
      refine setIntegral_mono_on
        (huj_cd.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
          (isCompact_unitPeriodicBox d))
        (hu_cd.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
          (isCompact_unitPeriodicBox d))
        (measurableSet_unitPeriodicBox d) fun x _ ↦ by
          simp only [iteratedGradHSNormSq_def]
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [← multiPartialDeriv_euclidean_apply α hu_cd x j, EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun l : Fin d ↦ ‖multiPartialDeriv α u x l‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hnorm_vj : ∀ (r : ℕ) (γ : Fin r → Fin d) (x : EuclideanSpace ℝ (Fin d)),
        ‖multiPartialDeriv γ vj x‖ ≤ iteratedGradHSNorm (r + 1) u x := fun r γ x ↦ by
      rw [show multiPartialDeriv γ vj x =
        multiPartialDeriv (Fin.snoc (α := fun _ ↦ Fin d) γ j) u x from
          (multiPartialDeriv_snoc γ j u x).symm, iteratedGradHSNorm_def]
      refine Real.le_sqrt_of_sq_le ?_
      rw [iteratedGradHSNormSq_def]
      exact Finset.single_le_sum
        (f := fun δ : Fin (r + 1) → Fin d ↦ ‖multiPartialDeriv δ u x‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Fin.snoc (α := fun _ ↦ Fin d) γ j))
    have hterm : ∀ (α : Fin n → Fin d) (b : Fin n → Bool),
        unitLpNorm 2 (fun x ↦ maskedDeriv α b uj x • maskedDeriv α (fun i ↦ !(b i)) vj x) ≤
          M * (unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u)) := by
      intro α b
      set k := maskWeight b
      have hk_le : k ≤ n := maskWeight_le b
      have hnk_eq : maskWeight (fun i ↦ !(b i)) = n - k := by
        have := maskWeight_not_add b; omega
      have hw_cont : Continuous (fun x ↦
          maskedDeriv α b uj x • maskedDeriv α (fun i ↦ !(b i)) vj x) :=
        (continuous_maskedDeriv α b huj_n).smul
          (continuous_maskedDeriv α (fun i ↦ !(b i)) hvj_cd)
      have hpt : ∀ x, ‖maskedDeriv α b uj x • maskedDeriv α (fun i ↦ !(b i)) vj x‖ ≤
          iteratedGradHSNorm k uj x * iteratedGradHSNorm (n + 1 - k) u x := fun x ↦ by
        rw [norm_smul]
        obtain ⟨γ2, hγ2⟩ := maskedDeriv_eq_multiPartialDeriv α (fun i ↦ !(b i)) vj
        have h2 : ‖maskedDeriv α (fun i ↦ !(b i)) vj x‖ ≤ iteratedGradHSNorm (n + 1 - k) u x := by
          rw [hγ2]
          have hord : maskWeight (fun i ↦ !(b i)) + 1 = n + 1 - k := by omega
          exact hord ▸ hnorm_vj _ γ2 x
        exact mul_le_mul (norm_maskedDeriv_le α b uj x) h2 (norm_nonneg _)
          (iteratedGradHSNorm_nonneg k uj x)
      by_cases hk0 : k = 0
      · have h0 : unitLpNorm 2
            (fun x ↦ maskedDeriv α b uj x • maskedDeriv α (fun i ↦ !(b i)) vj x) ≤
            unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u) := by
          rw [← Real.sqrt_sq (unitLpNorm_nonneg 2 _)]
          refine Real.sqrt_le_iff.mpr ⟨hbase_nn, ?_⟩
          rw [mul_pow, Real.sq_sqrt (unitSobolevEnergy_nonneg (n + 1) u), ← Real.rpow_two,
            unitLpNorm_rpow zero_lt_two, unitSobolevEnergy_def, periodicSobolevEnergy_def,
            periodicBox_one, ← integral_const_mul]
          refine setIntegral_mono_on
            ((hw_cont.norm.rpow_const fun _ ↦ Or.inr zero_le_two).continuousOn.integrableOn_compact
              (isCompact_unitPeriodicBox d))
            ((continuous_const.mul hu_cd.continuous_iteratedGradHSNormSq).continuousOn
              |>.integrableOn_compact (isCompact_unitPeriodicBox d))
            (measurableSet_unitPeriodicBox d) fun x hx ↦ ?_
          have hpx := hpt x
          rw [hk0, Nat.sub_zero, iteratedGradHSNorm_zero] at hpx
          rw [Real.rpow_two, ← sq_iteratedGradHSNorm, ← mul_pow]
          have huj_pt : ‖uj x‖ ≤ unitSupNorm u := by
            have h1 : ‖uj x‖ ≤ ‖u x‖ := by simpa [uj] using PiLp.norm_apply_le (u x) j
            exact h1.trans (by
              simpa [periodicSupNorm_one, periodicBox_one] using
                norm_le_periodicSupNorm_of_mem hu_cd.continuous hx)
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hpx.trans (mul_le_mul_of_nonneg_right huj_pt
              (iteratedGradHSNorm_nonneg (n + 1) u x))) 2
        exact h0.trans (by nlinarith)
      · have hk1 : 1 ≤ k := by omega
        have hk_lt : k < n + 1 := by omega
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have h1θ_nn : 0 ≤ 1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          rw [sub_nonneg, div_le_one hn1_pos]; exact_mod_cast hk_lt.le
        have hgn := unitLpNorm_two_mul_le_of_iteratedGrad_gn (n := n + 1) hk1 hk_lt
          (hCs_pos k) huj_cd hu_cd
          (hCs k hk1 hk_lt uj huj_per huj_cd)
          (hCv (n + 1 - k) (by omega) (by omega) u hu_per hu_cd)
          hw_cont (fun x _ ↦ hpt x)
        rw [← Real.sqrt_eq_rpow (unitSobolevEnergy (n + 1) uj),
          ← Real.sqrt_eq_rpow (unitSobolevEnergy (n + 1) u)] at hgn
        have h1_base : Real.sqrt (unitSobolevEnergy (n + 1) uj) * unitSupNorm u ≤
            unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huj_en) (unitSupNorm_nonneg u)
        have h1_le : (Real.sqrt (unitSobolevEnergy (n + 1) uj) * unitSupNorm u) ^
            ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
            (unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u)) ^
            ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg _) (unitSupNorm_nonneg u))
            h1_base (by positivity)
        have h2_le : (unitSupNorm uj * Real.sqrt (unitSobolevEnergy (n + 1) u)) ^
            (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
            (unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u)) ^
            (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg (unitSupNorm_nonneg uj) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right huj_sup (Real.sqrt_nonneg _)) h1θ_nn
        have hcomb : (Real.sqrt (unitSobolevEnergy (n + 1) uj) * unitSupNorm u) ^
              ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (unitSupNorm uj * Real.sqrt (unitSobolevEnergy (n + 1) u)) ^
              (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
            unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u) :=
          (mul_le_mul h1_le h2_le
            (Real.rpow_nonneg (mul_nonneg (unitSupNorm_nonneg uj) (Real.sqrt_nonneg _)) _)
            (Real.rpow_nonneg hbase_nn _)).trans_eq (by
            rw [← Real.rpow_add_of_nonneg hbase_nn (by positivity) h1θ_nn,
              add_sub_cancel, Real.rpow_one])
        have hcc_le : Cs k * Cv (n + 1 - k) ≤ M := by
          have hsing := Finset.single_le_sum (f := fun r ↦ Cs r * Cv (n + 1 - r))
            (fun r _ ↦ mul_nonneg (hCs_pos r).le (hCv_pos (n + 1 - r)).le)
            (Finset.mem_range.mpr hk_lt)
          dsimp [M]; linarith
        calc unitLpNorm 2 (fun x ↦ maskedDeriv α b uj x • maskedDeriv α (fun i ↦ !(b i)) vj x)
            ≤ Cs k * Cv (n + 1 - k) * ((Real.sqrt (unitSobolevEnergy (n + 1) uj) * unitSupNorm u) ^
                ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                (unitSupNorm uj * Real.sqrt (unitSobolevEnergy (n + 1) u)) ^
                (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ))) := by simpa only [mul_assoc] using hgn
          _ ≤ Cs k * Cv (n + 1 - k) * (unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u)) :=
              mul_le_mul_of_nonneg_left hcomb
                (mul_nonneg (hCs_pos k).le (hCv_pos (n + 1 - k)).le)
          _ ≤ M * (unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u)) :=
              mul_le_mul_of_nonneg_right hcc_le hbase_nn
    have hα_bd : ∀ α : Fin n → Fin d,
        unitLpNorm 2 (multiPartialDeriv α (fun x ↦ uj x • vj x)) ≤
          (2 ^ n : ℝ) ^ 3 * M * (unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u)) := by
      intro α
      have huv0 : ContDiff ℝ ((0 : WithTop ℕ∞) + n) (fun x ↦ uj x • vj x) := by
        rw [zero_add]; exact huj_n.smul hvj_cd
      have hsum := unitLpNorm_le_card_sq_mul_sum (Finset.univ : Finset (Fin n → Bool)) one_le_two
        (huv0.boxMultiPartialDeriv α).continuous
        (fun b _ ↦ (continuous_maskedDeriv α b huj_n).smul
          (continuous_maskedDeriv α (fun i ↦ !(b i)) hvj_cd))
        fun x _ ↦ by
          rw [maskedDeriv_smul_leibniz α huj_n hvj_cd x]
          exact norm_sum_le _ _
      have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by simp
      calc unitLpNorm 2 (multiPartialDeriv α (fun x ↦ uj x • vj x))
          ≤ (2 ^ n : ℝ) ^ 2 * ∑ _b : Fin n → Bool,
              M * (unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u)) := by
            simpa only [Finset.card_univ, hcard] using
              hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hterm α b)
                (by positivity))
        _ = (2 ^ n : ℝ) ^ 3 * M * (unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    calc Real.sqrt (unitSobolevEnergy n (fun x ↦ uj x • vj x))
        ≤ ∑ α : Fin n → Fin d, unitLpNorm 2 (multiPartialDeriv α (fun x ↦ uj x • vj x)) :=
          sqrt_unitSobolevEnergy_le_sum_unitLpNorm (huj_n.smul hvj_cd)
      _ ≤ ∑ _α : Fin n → Fin d,
            (2 ^ n : ℝ) ^ 3 * M * (unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u)) :=
          Finset.sum_le_sum fun α _ ↦ hα_bd α
      _ = (Fintype.card (Fin n → Fin d) : ℝ) * (2 ^ n : ℝ) ^ 3 * M *
            unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hconv_eq]
  have hsum := sqrt_unitSobolevEnergy_finset_sum_le (Finset.univ : Finset (Fin d))
    (f := fun j x ↦ (u x j) • coordPartial j u x) fun j _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu_cd).of_le
        (Nat.cast_le.mpr (Nat.le_succ n))).smul (hu_cd.coordPartial (m := n) (by push_cast; rfl) j)
  calc Real.sqrt (unitSobolevEnergy n fun y ↦ ∑ j : Fin d, (u y j) • coordPartial j u y)
      ≤ (d : ℝ) ^ 2 * ∑ j : Fin d,
          Real.sqrt (unitSobolevEnergy n fun x ↦ (u x j) • coordPartial j u x) := by
        simpa only [Finset.card_univ, Fintype.card_fin] using hsum
    _ ≤ (d : ℝ) ^ 2 * ∑ _j : Fin d,
          ((Fintype.card (Fin n → Fin d) : ℝ) * (2 ^ n : ℝ) ^ 3 * M *
            unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcoord_bd j) (by positivity)
    _ = (d : ℝ) ^ 3 * (Fintype.card (Fin n → Fin d) : ℝ) * (2 ^ n : ℝ) ^ 3 * M *
          unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ C * unitSupNorm u * Real.sqrt (unitSobolevEnergy (n + 1) u) := by dsimp [C]; nlinarith

end TameMoser

end PeriodicBox
