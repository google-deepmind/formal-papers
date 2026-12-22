module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy

import PaperLib.Analysis.Sobolev.Compactness
import PaperLib.MeasureTheory.Function.BrezisLieb
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Localized Lions Non-Vanishing Estimate and Gagliardo--Nirenberg Inequality

Localized Sobolev--Lions concentration estimates, global $H^1(\mathbb{R}^N) \hookrightarrow
L^p(\mathbb{R}^N)$ embeddings, and the mass-subcritical Gagliardo--Nirenberg inequality on
$\mathbb{R}^N$ for $N \ge 1$ and $2 < p < 2 + 4 / N$.

## Main declarations

* `TauCeti.memLp_value_of_isMassSubcritical`,
  `TauCeti.integrable_abs_rpow_value_of_isMassSubcritical`: global $L^p(\mathbb{R}^N)$ membership
  and $|u|^p$-integrability for every $u \in H^1(\mathbb{R}^N)$ in the mass-subcritical regime.
* `TauCeti.exists_lions_nonvanishing_estimate`: Lions localized $L^2$-supremum bound controlling
  $\int_{\mathbb{R}^N} |u|^p \, dx$ by $\sup_{y \in \mathbb{R}^N} \int_{B(y, R)} |u|^2 \, dx$
  and $\|u\|_{H^1(\mathbb{R}^N)}^2$.
* `TauCeti.exists_gagliardoNirenberg_massSubcritical`: mass-subcritical Gagliardo--Nirenberg
  inequality on $\mathbb{R}^N$.
-/

public section
noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section LocalizedSobolev

private lemma ofReal_rpow_two {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.ofReal r) ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hr (by norm_num : (0 : ℝ) ≤ 2),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma lintegral_abs_sq_lp_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) :
    ∫⁻ x, (ENNReal.ofReal |f x|) ^ (2 : ℝ) ∂μ = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  have hmeas := Lp.aestronglyMeasurable f
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne0 h2top hmeas]
  simp only [ENNReal.toReal_ofNat, one_div, Real.eNorm_eq_ofReal_abs]
  have hfin : (∫⁻ x, (ENNReal.ofReal |f x|) ^ (2 : ℝ) ∂μ) ≠ (∞ : ℝ≥0∞) := by
    have hm := (Lp.memLp f).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne0 h2top hmeas] at hm
    simp only [ENNReal.toReal_ofNat, one_div, Real.eNorm_eq_ofReal_abs] at hm
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).mp hm |>.ne
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  exact (ENNReal.ofReal_toReal hfin).symm

private lemma lintegral_norm_sq_lp_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (g : Lp E 2 μ) :
    ∫⁻ x, (ENNReal.ofReal ‖g x‖) ^ (2 : ℝ) ∂μ = ENNReal.ofReal (‖g‖ ^ 2) := by
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  have hmeas := Lp.aestronglyMeasurable g
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne0 h2top hmeas]
  simp only [ENNReal.toReal_ofNat, one_div, ← ofReal_norm]
  have hfin : (∫⁻ x, (ENNReal.ofReal ‖g x‖) ^ (2 : ℝ) ∂μ) ≠ (∞ : ℝ≥0∞) := by
    have hm := (Lp.memLp g).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne0 h2top hmeas] at hm
    simp only [ENNReal.toReal_ofNat, one_div, ← ofReal_norm] at hm
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).mp hm |>.ne
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  exact (ENNReal.ofReal_toReal hfin).symm

private lemma lintegral_finset_sum_aemeasurable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (F : Finset ι) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i ∈ F, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ F, f i x ∂μ = ∑ i ∈ F, ∫⁻ x, f i x ∂μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : AEMeasurable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEMeasurable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left' hfa, ih hfs]

private lemma cutoff_pointwise_sq_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M c a : ℝ} {g v : E} (hc : |c| ≤ M) (hv : ‖v‖ ≤ M) :
    |c • a| ^ 2 + ‖c • g + a • v‖ ^ 2 ≤ (3 * M ^ 2 + 1) * (|a| ^ 2 + ‖g‖ ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg c).trans hc
  have h1 : |c • a| ≤ M * |a| := by
    rw [smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg a)
  have h2 : ‖c • g + a • v‖ ≤ M * ‖g‖ + M * |a| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg g),
      mul_le_mul_of_nonneg_left hv (abs_nonneg a)]
  have h1sq : |c • a| ^ 2 ≤ M ^ 2 * |a| ^ 2 := by
    nlinarith [abs_nonneg (c • a), mul_nonneg hM (abs_nonneg a)]
  have h2sq : ‖c • g + a • v‖ ^ 2 ≤ 2 * M ^ 2 * ‖g‖ ^ 2 + 2 * M ^ 2 * |a| ^ 2 := by
    nlinarith [sq_nonneg (M * ‖g‖ - M * |a|), norm_nonneg (c • g + a • v),
      mul_nonneg hM (norm_nonneg g), mul_nonneg hM (abs_nonneg a)]
  nlinarith [sq_nonneg |a|, sq_nonneg ‖g‖]

private lemma ofReal_abs_smul_rpow_two_le {M c a : ℝ} (hc : |c| ≤ M) :
    (ENNReal.ofReal |c • a|) ^ (2 : ℝ) ≤
      ENNReal.ofReal (M ^ 2 + 1) * (ENNReal.ofReal |a|) ^ (2 : ℝ) := by
  rw [smul_eq_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  gcongr
  rw [ofReal_rpow_two (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg c])

private lemma cutoff_pointwise_ennreal_sq_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M c a : ℝ} {g v : E} (hc : |c| ≤ M) (hv : ‖v‖ ≤ M) :
    (ENNReal.ofReal |c • a|) ^ (2 : ℝ) + (ENNReal.ofReal ‖c • g + a • v‖) ^ (2 : ℝ) ≤
      ENNReal.ofReal (3 * M ^ 2 + 1) *
        ((ENNReal.ofReal |a|) ^ (2 : ℝ) + (ENNReal.ofReal ‖g‖) ^ (2 : ℝ)) := by
  rw [ofReal_rpow_two (abs_nonneg _), ofReal_rpow_two (norm_nonneg _),
    ofReal_rpow_two (abs_nonneg _), ofReal_rpow_two (norm_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * M ^ 2 + 1)]
  exact ENNReal.ofReal_le_ofReal (cutoff_pointwise_sq_bound hc hv)

private lemma cutoff_pointwise_ennreal_sq_bound_of_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M c a a' : ℝ} {g g' v : E}
    (ha : a' = c • a) (hg : g' = c • g + a • v) (hc : |c| ≤ M) (hv : ‖v‖ ≤ M) :
    (ENNReal.ofReal |a'|) ^ (2 : ℝ) + (ENNReal.ofReal ‖g'‖) ^ (2 : ℝ) ≤
      ENNReal.ofReal (3 * M ^ 2 + 1) *
        ((ENNReal.ofReal |a|) ^ (2 : ℝ) + (ENNReal.ofReal ‖g‖) ^ (2 : ℝ)) := by
  rw [ha, hg]
  exact cutoff_pointwise_ennreal_sq_bound hc hv

private lemma eq_of_eq_smul_one {a b c : ℝ} (h : b = c • a) (hc : c = 1) : a = b := by
  rw [h, hc, one_smul]

private lemma ennreal_rpow_sobolev_aux {I : ℝ≥0∞} {C_S : ℝ≥0} {nv q r : ℝ}
    (hr : 0 ≤ r) (hnv : 0 ≤ nv)
    (hCS : I ^ q⁻¹ ≤ (C_S : ℝ≥0∞) * ENNReal.ofReal nv) :
    I ^ (r / q) ≤ ENNReal.ofReal (((C_S : ℝ) + 1) ^ r) * (ENNReal.ofReal (nv ^ 2)) ^ (r / 2) := by
  have hpow := ENNReal.rpow_le_rpow hCS hr
  rw [← ENNReal.rpow_mul, inv_mul_eq_div, ENNReal.mul_rpow_of_nonneg _ _ hr] at hpow
  refine hpow.trans ?_
  gcongr
  · rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr]
    refine ENNReal.rpow_le_rpow ?_ hr
    rw [ENNReal.ofReal_add (NNReal.coe_nonneg _) zero_le_one, ENNReal.ofReal_coe_nnreal]
    exact le_self_add
  · rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg nv) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hnv hr]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_natCast nv 2, ← Real.rpow_mul hnv, Nat.cast_ofNat,
      show (2 : ℝ) * (r / 2) = r by ring]

private lemma ofReal_w1p0_norm_sq_eq {N : ℕ} (Ω : Opens ℝ^[N]) (v : H₀¹(Ω)) :
    ENNReal.ofReal (‖v‖ ^ 2) =
      ∫⁻ y in (Ω : Set ℝ^[N]),
        ((ENNReal.ofReal |W1p.value (v : H¹(Ω)) y|) ^ (2 : ℝ) +
          (ENNReal.ofReal ‖W1p.gradient (v : H¹(Ω)) y‖) ^ (2 : ℝ)) := by
  have hmeas : AEMeasurable (fun y : ℝ^[N] ↦
      (ENNReal.ofReal |W1p.value (v : H¹(Ω)) y|) ^ (2 : ℝ))
      (volume.restrict (Ω : Set ℝ^[N])) :=
    ((Lp.aestronglyMeasurable (W1p.value (v : H¹(Ω)))).aemeasurable.norm.ennreal_ofReal).pow_const
      _
  rw [W1p0.norm_sq_eq, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← lintegral_abs_sq_lp_eq (W1p.value (v : H¹(Ω))),
    ← lintegral_norm_sq_lp_eq (W1p.gradient (v : H¹(Ω))),
    ← lintegral_add_left' hmeas]

private lemma lintegral_ball_add_right {N : ℕ} (R : ℝ) (c : ℝ^[N]) (h : ℝ^[N] → ℝ≥0∞) :
    ∫⁻ y in ball (0 : ℝ^[N]) R, h (y + c) = ∫⁻ x in ball c R, h x := by
  have hpre : (fun y : ℝ^[N] ↦ y + c) ⁻¹' ball c R = ball (0 : ℝ^[N]) R := by
    ext y; simp [mem_ball, dist_eq_norm]
  rw [← hpre]
  exact (measurePreserving_add_right (volume : Measure ℝ^[N]) c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _) h (ball c R)

private lemma real_le_of_ennreal_lions {I M S C a b : ℝ} {Mloc : ℝ≥0∞}
    (hC : 0 < C) (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hMle : Mloc ≤ ENNReal.ofReal M)
    (hI : ENNReal.ofReal I ≤ ENNReal.ofReal C * Mloc ^ a * (ENNReal.ofReal (S ^ 2)) ^ b) :
    I ≤ C * M ^ a * (S ^ 2) ^ b := by
  have hle : ENNReal.ofReal I ≤ ENNReal.ofReal (C * M ^ a * (S ^ 2) ^ b) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hM a)),
      ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg hM ha,
      ← ENNReal.ofReal_rpow_of_nonneg (sq_nonneg S) hb]
    exact hI.trans (by gcongr)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

private lemma gagliardoNirenberg_fiber_rewrite {I I' a a' n' t α C p θ b : ℝ}
    (hI : I' = t ^ α * I) (ha : a' = a) (hn : n' ^ 2 = a ^ 2 + t ^ 2 * b ^ 2)
    (h : I' ≤ C * (a' ^ 2) ^ (p * (1 - θ) / 2) * (n' ^ 2) ^ (p * θ / 2)) :
    t ^ α * I ≤ C * (a ^ 2) ^ (p * (1 - θ) / 2) * (a ^ 2 + t ^ 2 * b ^ 2) ^ (p * θ / 2) := by
  rwa [hI, ha, hn] at h

private def auxSubcritExp (p : ℝ) : ℝ :=
  if p < 4 then 4 / (4 - p) else p + 1

private lemma auxSubcritExp_props {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    p < auxSubcritExp p ∧
      (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal (auxSubcritExp p))⁻¹ + (N : ℝ≥0∞)⁻¹ ∧
      2 ≤ auxSubcritExp p * (p - 2) / (auxSubcritExp p - 2) := by
  obtain ⟨hN, hp2, hpmax⟩ := isMassSubcritical_iff.mp hp
  rw [massCriticalExponent_def] at hpmax
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases h4 : p < 4
  · have hqdef : auxSubcritExp p = 4 / (4 - p) := by simp only [auxSubcritExp, h4, ↓reduceIte]
    have h4p : 0 < 4 - p := sub_pos.mpr h4
    have hq_pos : 0 < auxSubcritExp p := by rw [hqdef]; positivity
    have hq_gt_p : p < auxSubcritExp p := by rw [hqdef, lt_div_iff₀ h4p]; nlinarith
    have hsub : (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal (auxSubcritExp p))⁻¹ + (N : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hq_pos]
      have h2eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      have hNeq : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (N : ℝ)) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
      rw [h2eq, hNeq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      rw [hqdef, inv_div]
      have h4N : 4 / (N : ℝ) = 4 * (1 / (N : ℝ)) := by ring
      linarith
    have hptheta : auxSubcritExp p * (p - 2) / (auxSubcritExp p - 2) = 2 := by
      rw [hqdef]
      have hq_sub : 4 / (4 - p) - 2 = (2 * (p - 2)) / (4 - p) := by
        field_simp [h4p.ne']; ring
      have hp_sub : p - 2 ≠ 0 := (sub_pos.mpr hp2).ne'
      rw [hq_sub, div_mul_eq_mul_div, div_div_div_cancel_right₀ h4p.ne']
      field_simp [hp_sub]
      ring
    exact ⟨hq_gt_p, hsub, hptheta.ge⟩
  · push Not at h4
    have hqdef : auxSubcritExp p = p + 1 := by
      simp only [auxSubcritExp, not_lt.mpr h4, ↓reduceIte]
    have hN1 : N = 1 := by
      by_contra hne
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
      have h4N : 4 / (N : ℝ) ≤ 2 := (div_le_iff₀ hNpos).mpr (by linarith)
      linarith
    have hq_gt_p : p < auxSubcritExp p := by rw [hqdef]; linarith
    have hsub : (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal (auxSubcritExp p))⁻¹ + (N : ℝ≥0∞)⁻¹ := by
      subst hN1
      simp only [Nat.cast_one, inv_one]
      have h1 : (2 : ℝ≥0∞)⁻¹ < 1 := by
        rw [show (1 : ℝ≥0∞) = (1 : ℝ≥0∞)⁻¹ by simp]
        exact ENNReal.inv_strictAnti (by norm_num)
      exact lt_of_lt_of_le h1 le_add_self
    have hptheta : 2 ≤ auxSubcritExp p * (p - 2) / (auxSubcritExp p - 2) := by
      rw [hqdef, le_div_iff₀ (show 0 < p + 1 - 2 by linarith)]
      nlinarith
    exact ⟨hq_gt_p, hsub, hptheta⟩

private def latticePoint {N : ℕ} (z : Fin N → ℤ) : ℝ^[N] :=
  WithLp.toLp 2 (fun i : Fin N ↦ (z i : ℝ))

private def latticeCube {N : ℕ} (z : Fin N → ℤ) : Set ℝ^[N] :=
  {x : ℝ^[N] | ∀ i : Fin N, (z i : ℝ) ≤ x i ∧ x i < (z i : ℝ) + 1}

private lemma measurableSet_latticeCube {N : ℕ} (z : Fin N → ℤ) :
    MeasurableSet (latticeCube z) := by
  have heq : latticeCube z =
      ⋂ i : Fin N, (fun x : ℝ^[N] ↦ x i) ⁻¹' Ico (z i : ℝ) ((z i : ℝ) + 1) := by
    ext x; simp [latticeCube, mem_Ico]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma iUnion_latticeCube (N : ℕ) : (⋃ z : Fin N → ℤ, latticeCube z) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨fun i ↦ ⌊x i⌋, fun i ↦ ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩⟩

private lemma pairwise_disjoint_latticeCube (N : ℕ) :
    Pairwise (Function.onFun Disjoint (latticeCube (N := N))) := by
  intro z₁ z₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hlt1 : z₁ i < z₂ i + 1 := by exact_mod_cast (h1.1.trans_lt h2.2)
  have hlt2 : z₂ i < z₁ i + 1 := by exact_mod_cast (h2.1.trans_lt h1.2)
  omega

private lemma latticeCube_subset_ball {N : ℕ} (z : Fin N → ℤ) :
    latticeCube z ⊆ ball (latticePoint z) (√(N : ℝ) + 1) := by
  intro x hx
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin N, ‖(x - latticePoint z) i‖ ^ 2 ≤ (N : ℝ) := by
    calc ∑ i : Fin N, ‖(x - latticePoint z) i‖ ^ 2
        ≤ ∑ _i : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi := hx i
          have hsub : (x - latticePoint z) i = x i - (z i : ℝ) := rfl
          rw [hsub, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi.1)]
          have hlt : x i - (z i : ℝ) ≤ 1 := by linarith [hi.2]
          nlinarith [sub_nonneg.mpr hi.1]
      _ = (N : ℝ) := by simp
  have hsqrt : √(∑ i : Fin N, ‖(x - latticePoint z) i‖ ^ 2) ≤ √(N : ℝ) :=
    Real.sqrt_le_sqrt hsum
  linarith

private lemma mem_ball_latticePoint_mem_box {N : ℕ} {R : ℝ} (x : ℝ^[N]) (z : Fin N → ℤ)
    (hx : x ∈ ball (latticePoint z) R) :
    z ∈ Fintype.piFinset fun i : Fin N ↦
      Finset.Icc (⌊x i⌋ - ((⌈R⌉₊ + 1 : ℕ) : ℤ)) (⌊x i⌋ + ((⌈R⌉₊ + 1 : ℕ) : ℤ)) := by
  let K : ℤ := (⌈R⌉₊ + 1 : ℕ)
  have hdist : ‖x - latticePoint z‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hcoord : |x i - (z i : ℝ)| ≤ ‖x - latticePoint z‖ := by
    simpa [Real.norm_eq_abs, latticePoint] using PiLp.norm_apply_le (x - latticePoint z) i
  have hRK : R < (K : ℝ) := by
    have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have hKcast : (K : ℝ) = (⌈R⌉₊ : ℝ) + 1 := by push_cast [K]; rfl
    linarith
  have habs : |x i - (z i : ℝ)| < (K : ℝ) := hcoord.trans_lt (hdist.trans hRK)
  rw [abs_lt] at habs
  have hfl1 : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le (x i)
  have hfl2 : x i < (⌊x i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i)
  have hlo : ⌊x i⌋ - K ≤ z i := by
    have hlt : ((⌊x i⌋ - K : ℤ) : ℝ) - 1 < (z i : ℝ) := by push_cast; linarith
    have hlt' : ⌊x i⌋ - K - 1 < z i := by exact_mod_cast hlt
    omega
  have hhi : z i ≤ ⌊x i⌋ + K := by
    have hlt : (z i : ℝ) < ((⌊x i⌋ + K : ℤ) : ℝ) + 1 := by push_cast; linarith
    have hlt' : z i < ⌊x i⌋ + K + 1 := by exact_mod_cast hlt
    omega
  exact ⟨hlo, hhi⟩

private lemma sum_lintegral_ball_le {N : ℕ} {R : ℝ} (F : Finset (Fin N → ℤ))
    {f : ℝ^[N] → ℝ≥0∞} (hf : AEMeasurable f volume) :
    (∑ z ∈ F, ∫⁻ x in ball (latticePoint z) R, f x) ≤
      (((2 * (⌈R⌉₊ + 1) + 1) ^ N : ℕ) : ℝ≥0∞) * ∫⁻ x, f x := by
  have h1 : (∑ z ∈ F, ∫⁻ x in ball (latticePoint z) R, f x) =
      ∫⁻ x, ∑ z ∈ F, (ball (latticePoint z) R).indicator f x := by
    rw [lintegral_finset_sum_aemeasurable F _ fun z _ ↦
      hf.indicator isOpen_ball.measurableSet]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [lintegral_indicator isOpen_ball.measurableSet]
  rw [h1, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun x ↦ ?_
  let K : ℤ := (⌈R⌉₊ + 1 : ℕ)
  let box : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun i : Fin N ↦ Finset.Icc (⌊x i⌋ - K) (⌊x i⌋ + K)
  have hcard_box : box.card = (2 * (⌈R⌉₊ + 1) + 1) ^ N := by
    rw [Fintype.card_piFinset]
    have hcard_i : ∀ i : Fin N, (Finset.Icc (⌊x i⌋ - K) (⌊x i⌋ + K)).card =
        2 * (⌈R⌉₊ + 1) + 1 := by
      intro i
      rw [Int.card_Icc]
      have hsubK : ⌊x i⌋ + K + 1 - (⌊x i⌋ - K) = (2 * (⌈R⌉₊ + 1) + 1 : ℕ) := by
        dsimp [K]; omega
      rw [hsubK, Int.toNat_natCast]
    simp [hcard_i]
  have hsum_inter : (∑ z ∈ F, (ball (latticePoint z) R).indicator f x) =
      ∑ z ∈ F ∩ box, (ball (latticePoint z) R).indicator f x := by
    refine (Finset.sum_subset Finset.inter_subset_left fun z hzF hznot ↦ ?_).symm
    have hxnot : x ∉ ball (latticePoint z) R := fun hxb ↦
      hznot (Finset.mem_inter.mpr ⟨hzF, mem_ball_latticePoint_mem_box x z hxb⟩)
    exact indicator_of_notMem hxnot f
  calc ∑ z ∈ F, (ball (latticePoint z) R).indicator f x
      = ∑ z ∈ F ∩ box, (ball (latticePoint z) R).indicator f x := hsum_inter
    _ ≤ ∑ _z ∈ F ∩ box, f x := Finset.sum_le_sum fun z _ ↦ indicator_le_self' (fun _ _ ↦ bot_le) x
    _ ≤ ∑ _z ∈ box, f x := Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = (box.card : ℝ≥0∞) * f x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((2 * (⌈R⌉₊ + 1) + 1) ^ N : ℕ) : ℝ≥0∞) * f x := by rw [hcard_box]

private lemma sum_rpow_le_sum_rpow_of_one_le {ι : Type*} (F : Finset ι) (a : ι → ℝ≥0∞)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    ∑ i ∈ F, a i ^ γ ≤ (∑ i ∈ F, a i) ^ γ := by
  have hγ1 : 0 ≤ γ - 1 := sub_nonneg.mpr hγ
  set S : ℝ≥0∞ := ∑ i ∈ F, a i
  have hterm : ∀ i ∈ F, a i ^ γ ≤ S ^ (γ - 1) * a i := by
    intro i hi
    have hle : a i ≤ S := Finset.single_le_sum (fun _ _ ↦ bot_le) hi
    calc a i ^ γ = a i ^ (γ - 1 + 1) := by ring_nf
      _ = a i ^ (γ - 1) * a i ^ (1 : ℝ) := ENNReal.rpow_add_of_nonneg (γ - 1) 1 hγ1 zero_le_one
      _ = a i ^ (γ - 1) * a i := by rw [ENNReal.rpow_one]
      _ ≤ S ^ (γ - 1) * a i := by gcongr
  calc ∑ i ∈ F, a i ^ γ
      ≤ ∑ i ∈ F, S ^ (γ - 1) * a i := Finset.sum_le_sum hterm
    _ = S ^ (γ - 1) * S := by rw [← Finset.mul_sum]
    _ = S ^ (γ - 1) * S ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
    _ = S ^ (γ - 1 + 1) := (ENNReal.rpow_add_of_nonneg (γ - 1) 1 hγ1 zero_le_one).symm
    _ = S ^ γ := by ring_nf

private lemma lintegral_abs_rpow_le_holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEMeasurable f μ) {p q : ℝ} (hp2 : 2 < p) (hpq : p < q) :
    let θ : ℝ := q * (p - 2) / (p * (q - 2))
    ∫⁻ x, (ENNReal.ofReal |f x|) ^ p ∂μ ≤
      (∫⁻ x, (ENNReal.ofReal |f x|) ^ (2 : ℝ) ∂μ) ^ (p * (1 - θ) / 2) *
        (∫⁻ x, (ENNReal.ofReal |f x|) ^ q ∂μ) ^ (p * θ / q) := by
  intro θ
  have hp0 : 0 < p := zero_lt_two.trans hp2
  have hq2 : 0 < q - 2 := by linarith
  have hq0 : 0 < q := by linarith
  have h1sub : 1 - θ = 2 * (q - p) / (p * (q - 2)) := by
    dsimp [θ]; field_simp [hp0.ne', hq2.ne']; ring
  have hθ_pos : 0 < θ := by dsimp [θ]; have : 0 < p - 2 := sub_pos.mpr hp2; positivity
  have h1θ_pos : 0 < 1 - θ := by
    rw [h1sub]; have : 0 < q - p := sub_pos.mpr hpq; positivity
  set r₁ : ℝ := 2 / (p * (1 - θ))
  set r₂ : ℝ := q / (p * θ)
  have hr₁_inv : r₁⁻¹ = p * (1 - θ) / 2 := by simp [r₁]
  have hr₂_inv : r₂⁻¹ = p * θ / q := by simp [r₂]
  have hconj : r₁.HolderConjugate r₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [show r₁ = (q - 2) / (q - p) by
        dsimp [r₁]; rw [h1sub]; field_simp [hp0.ne', hq2.ne', (sub_pos.mpr hpq).ne']]
      exact (one_lt_div (sub_pos.mpr hpq)).mpr (by linarith)
    · rw [hr₁_inv, hr₂_inv, h1sub]; dsimp [θ]
      field_simp [hp0.ne', hq0.ne', hq2.ne']; ring
  have hsplit : ∀ x, (ENNReal.ofReal |f x|) ^ p =
      (ENNReal.ofReal |f x|) ^ (p * (1 - θ)) * (ENNReal.ofReal |f x|) ^ (p * θ) := fun x ↦ by
    rw [← ENNReal.rpow_add_of_nonneg (p * (1 - θ)) (p * θ) (by positivity) (by positivity)]
    congr 1; ring
  simp_rw [hsplit]
  have hf1 : AEMeasurable (fun x ↦ (ENNReal.ofReal |f x|) ^ (p * (1 - θ))) μ :=
    ((continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal).pow_const _
  have hf2 : AEMeasurable (fun x ↦ (ENNReal.ofReal |f x|) ^ (p * θ)) μ :=
    ((continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal).pow_const _
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf1 hf2
  have hexp1 : ∀ x, ((ENNReal.ofReal |f x|) ^ (p * (1 - θ))) ^ r₁ =
      (ENNReal.ofReal |f x|) ^ (2 : ℝ) := fun x ↦ by
    rw [← ENNReal.rpow_mul]; congr 1; dsimp [r₁]; field_simp [(mul_pos hp0 h1θ_pos).ne']
  have hexp2 : ∀ x, ((ENNReal.ofReal |f x|) ^ (p * θ)) ^ r₂ =
      (ENNReal.ofReal |f x|) ^ q := fun x ↦ by
    rw [← ENNReal.rpow_mul]; congr 1; dsimp [r₂]; field_simp [(mul_pos hp0 hθ_pos).ne']
  simp_rw [hexp1, hexp2, one_div, hr₁_inv, hr₂_inv] at hhold
  exact hhold

private def ballOpen (N : ℕ) (R : ℝ) : Opens ℝ^[N] :=
  ⟨ball (0 : ℝ^[N]) R, isOpen_ball⟩

private def cutoffLocal {N : ℕ} {R M : ℝ} (χ : ℝ^[N] → ℝ)
    (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hM : 0 ≤ M)
    (hχM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), |χ x| ≤ M)
    (hgradM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), ‖∇ χ x‖ ≤ M)
    (hχ_tsupp : tsupport χ ⊆ ball (0 : ℝ^[N]) R)
    (u : H₀¹(⊤Ω[N])) (z : Fin N → ℤ) : H₀¹(ballOpen N R) :=
  ⟨W1p.restrictL le_top
    (W1p.contDiffSMul χ hχ hM hχM hgradM ((W1p0.translateUniv (-latticePoint z) u : H₀¹(⊤Ω[N])) :
      H¹(⊤Ω[N]))),
    W1p.restrictL_contDiffSMul_mem_w1p0Submodule ENNReal.ofNat_ne_top hχ hM hχM hgradM hχ_tsupp
      ((W1p0.translateUniv (-latticePoint z) u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))⟩

private lemma value_cutoffLocal_ae {N : ℕ} {R M : ℝ} {χ : ℝ^[N] → ℝ}
    (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hM : 0 ≤ M)
    (hχM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), |χ x| ≤ M)
    (hgradM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), ‖∇ χ x‖ ≤ M)
    (hχ_tsupp : tsupport χ ⊆ ball (0 : ℝ^[N]) R) (u : H₀¹(⊤Ω[N])) (z : Fin N → ℤ) :
    ∀ᵐ y ∂volume.restrict (ball (0 : ℝ^[N]) R),
      W1p.value (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) y =
        χ y • W1p.value (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y := by
  let uz : H₀¹(⊤Ω[N]) := W1p0.translateUniv (-latticePoint z) u
  let w : H¹(⊤Ω[N]) := W1p.contDiffSMul χ hχ hM hχM hgradM (uz : H¹(⊤Ω[N]))
  have h1 := W1p.value_restrictL_ae (le_top : ballOpen N R ≤ ⊤Ω[N]) w
  have h2 := W1p.value_contDiffSMul_ae hχ hM hχM hgradM (uz : H¹(⊤Ω[N]))
  have hmono : ae (volume.restrict (ball (0 : ℝ^[N]) R)) ≤
      ae (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    ae_mono (Measure.restrict_mono (subset_univ _) le_rfl)
  filter_upwards [h1, h2.filter_mono hmono] with y hy1 hy2
  exact hy1.trans hy2

private lemma gradient_cutoffLocal_ae {N : ℕ} {R M : ℝ} {χ : ℝ^[N] → ℝ}
    (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hM : 0 ≤ M)
    (hχM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), |χ x| ≤ M)
    (hgradM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), ‖∇ χ x‖ ≤ M)
    (hχ_tsupp : tsupport χ ⊆ ball (0 : ℝ^[N]) R) (u : H₀¹(⊤Ω[N])) (z : Fin N → ℤ) :
    ∀ᵐ y ∂volume.restrict (ball (0 : ℝ^[N]) R),
      W1p.gradient (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) y =
        χ y • W1p.gradient (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y +
          W1p.value (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y • ∇ χ y := by
  let uz : H₀¹(⊤Ω[N]) := W1p0.translateUniv (-latticePoint z) u
  let w : H¹(⊤Ω[N]) := W1p.contDiffSMul χ hχ hM hχM hgradM (uz : H¹(⊤Ω[N]))
  have h1 := W1p.gradient_restrictL_ae (le_top : ballOpen N R ≤ ⊤Ω[N]) w
  have h2 := W1p.gradient_contDiffSMul_ae hχ hM hχM hgradM (uz : H¹(⊤Ω[N]))
  have hmono : ae (volume.restrict (ball (0 : ℝ^[N]) R)) ≤
      ae (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    ae_mono (Measure.restrict_mono (subset_univ _) le_rfl)
  filter_upwards [h1, h2.filter_mono hmono] with y hy1 hy2
  exact hy1.trans hy2

private lemma exists_cutoff_ball (N : ℕ) :
    ∃ (χ : ℝ^[N] → ℝ) (M : ℝ),
      ContDiff ℝ (∞ : WithTop ℕ∞) χ ∧ 0 ≤ M ∧
      (∀ x ∈ closedBall (0 : ℝ^[N]) (√(N : ℝ) + 1), χ x = 1) ∧
      tsupport χ ⊆ ball (0 : ℝ^[N]) (2 * (√(N : ℝ) + 1)) ∧
      (∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), |χ x| ≤ M) ∧
      (∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), ‖∇ χ x‖ ≤ M) := by
  have hsub : closedBall (0 : ℝ^[N]) (√(N : ℝ) + 1) ⊆
      ball (0 : ℝ^[N]) (2 * (√(N : ℝ) + 1)) :=
    closedBall_subset_ball (by linarith [Real.sqrt_nonneg (N : ℝ)])
  obtain ⟨χ, M, hχ, _, hχ_one, _, hχ_tsupp, hM, hχM, hgradM⟩ :=
    (isCompact_closedBall (0 : ℝ^[N]) (√(N : ℝ) + 1)).exists_contDiff_cutoff_with_bounds
      isOpen_ball hsub
  exact ⟨χ, M, hχ, hM, fun x hx ↦ interior_subset (hχ_one hx), hχ_tsupp,
    fun x _ ↦ hχM x, fun x _ ↦ hgradM x⟩

private lemma lintegral_translateUniv_ball {N : ℕ} (R : ℝ) (z : Fin N → ℤ) (u : H₀¹(⊤Ω[N])) :
    ∫⁻ y in ball (0 : ℝ^[N]) R,
        (ENNReal.ofReal |W1p.value (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y|) ^
          (2 : ℝ) =
      ∫⁻ x in ball (latticePoint z) R,
        (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) := by
  refine (lintegral_congr_ae ?_).trans (lintegral_ball_add_right R (latticePoint z) _)
  filter_upwards [ae_restrict_of_ae (W1p0.value_translateUniv_ae (-latticePoint z) u)] with y hy
  rw [hy, sub_neg_eq_add]

private lemma lintegral_translateUniv_ball_h1 {N : ℕ} (R : ℝ) (z : Fin N → ℤ) (u : H₀¹(⊤Ω[N])) :
    ∫⁻ y in ball (0 : ℝ^[N]) R,
        ((ENNReal.ofReal |W1p.value (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y|) ^
            (2 : ℝ) +
          (ENNReal.ofReal ‖W1p.gradient (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y‖) ^
            (2 : ℝ)) =
      ∫⁻ x in ball (latticePoint z) R,
        ((ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) +
          (ENNReal.ofReal ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖) ^ (2 : ℝ)) := by
  refine (lintegral_congr_ae ?_).trans (lintegral_ball_add_right R (latticePoint z) _)
  filter_upwards [ae_restrict_of_ae (W1p0.value_translateUniv_ae (-latticePoint z) u),
    ae_restrict_of_ae (W1p0.gradient_translateUniv_ae (-latticePoint z) u)] with y hyv hyg
  rw [hyv, hyg, sub_neg_eq_add]

private lemma cutoff_l2_bound {N : ℕ} {R M : ℝ} {χ : ℝ^[N] → ℝ}
    (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hM : 0 ≤ M)
    (hχM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), |χ x| ≤ M)
    (hgradM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), ‖∇ χ x‖ ≤ M)
    (hχ_tsupp : tsupport χ ⊆ ball (0 : ℝ^[N]) R) (u : H₀¹(⊤Ω[N])) (z : Fin N → ℤ) :
    ∫⁻ x in ball (0 : ℝ^[N]) R,
        (ENNReal.ofReal
          |W1p.value (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) x|) ^
          (2 : ℝ) ≤
      ENNReal.ofReal (M ^ 2 + 1) *
        ∫⁻ x in ball (latticePoint z) R,
          (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) := by
  have hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℝ^[N]) R),
      (ENNReal.ofReal
          |W1p.value (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) y|) ^
          (2 : ℝ) ≤
        ENNReal.ofReal (M ^ 2 + 1) *
          (ENNReal.ofReal |W1p.value (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y|) ^
            (2 : ℝ) := by
    filter_upwards [value_cutoffLocal_ae hχ hM hχM hgradM hχ_tsupp u z] with y hy
    rw [hy]
    exact ofReal_abs_smul_rpow_two_le (hχM y trivial)
  calc ∫⁻ y in ball (0 : ℝ^[N]) R,
          (ENNReal.ofReal
            |W1p.value (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) y|) ^
            (2 : ℝ)
      ≤ ∫⁻ y in ball (0 : ℝ^[N]) R,
          ENNReal.ofReal (M ^ 2 + 1) *
            (ENNReal.ofReal |W1p.value (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y|) ^
              (2 : ℝ) := lintegral_mono_ae hae
    _ = ENNReal.ofReal (M ^ 2 + 1) *
          ∫⁻ y in ball (0 : ℝ^[N]) R,
            (ENNReal.ofReal |W1p.value (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y|) ^
              (2 : ℝ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (M ^ 2 + 1) *
          ∫⁻ x in ball (latticePoint z) R,
            (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) := by
        rw [lintegral_translateUniv_ball R z u]

private lemma cutoff_h1_bound {N : ℕ} {R M : ℝ} {χ : ℝ^[N] → ℝ}
    (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hM : 0 ≤ M)
    (hχM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), |χ x| ≤ M)
    (hgradM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), ‖∇ χ x‖ ≤ M)
    (hχ_tsupp : tsupport χ ⊆ ball (0 : ℝ^[N]) R) (u : H₀¹(⊤Ω[N])) (z : Fin N → ℤ) :
    ENNReal.ofReal (‖cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z‖ ^ 2) ≤
      ENNReal.ofReal (3 * M ^ 2 + 1) *
        ∫⁻ x in ball (latticePoint z) R,
          ((ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) +
            (ENNReal.ofReal ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖) ^ (2 : ℝ)) := by
  have hnorm_sq : ENNReal.ofReal (‖cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z‖ ^ 2) =
      ∫⁻ y in ball (0 : ℝ^[N]) R,
        ((ENNReal.ofReal
            |W1p.value (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) y|) ^
            (2 : ℝ) +
          (ENNReal.ofReal
            ‖W1p.gradient (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) y‖) ^
            (2 : ℝ)) :=
    ofReal_w1p0_norm_sq_eq (ballOpen N R) (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z)
  have hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℝ^[N]) R),
      (ENNReal.ofReal
          |W1p.value (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) y|) ^
          (2 : ℝ) +
        (ENNReal.ofReal
          ‖W1p.gradient (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) y‖) ^
          (2 : ℝ) ≤
        ENNReal.ofReal (3 * M ^ 2 + 1) *
          ((ENNReal.ofReal |W1p.value (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y|) ^
              (2 : ℝ) +
            (ENNReal.ofReal ‖W1p.gradient (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y‖) ^
              (2 : ℝ)) := by
    filter_upwards [value_cutoffLocal_ae hχ hM hχM hgradM hχ_tsupp u z,
      gradient_cutoffLocal_ae hχ hM hχM hgradM hχ_tsupp u z] with y hyv hyg
    exact cutoff_pointwise_ennreal_sq_bound_of_eq hyv hyg (hχM y trivial) (hgradM y trivial)
  refine hnorm_sq.le.trans ?_
  calc ∫⁻ y in ball (0 : ℝ^[N]) R,
          ((ENNReal.ofReal
              |W1p.value (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) y|) ^
              (2 : ℝ) +
            (ENNReal.ofReal
              ‖W1p.gradient (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z : H¹(ballOpen N R)) y‖) ^
              (2 : ℝ))
      ≤ ∫⁻ y in ball (0 : ℝ^[N]) R,
          ENNReal.ofReal (3 * M ^ 2 + 1) *
            ((ENNReal.ofReal |W1p.value (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y|) ^
                (2 : ℝ) +
              (ENNReal.ofReal
                ‖W1p.gradient (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y‖) ^
                (2 : ℝ)) := lintegral_mono_ae hae
    _ = ENNReal.ofReal (3 * M ^ 2 + 1) *
          ∫⁻ y in ball (0 : ℝ^[N]) R,
            ((ENNReal.ofReal |W1p.value (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y|) ^
                (2 : ℝ) +
              (ENNReal.ofReal
                ‖W1p.gradient (W1p0.translateUniv (-latticePoint z) u : H¹(⊤Ω[N])) y‖) ^
                (2 : ℝ)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (3 * M ^ 2 + 1) *
          ∫⁻ x in ball (latticePoint z) R,
            ((ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) +
              (ENNReal.ofReal ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖) ^ (2 : ℝ)) := by
        rw [lintegral_translateUniv_ball_h1 R z u]

private lemma cube_le_cutoff_lintegral {N : ℕ} {p M : ℝ} {χ : ℝ^[N] → ℝ}
    (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hM : 0 ≤ M)
    (hχ_one : ∀ x ∈ closedBall (0 : ℝ^[N]) (√(N : ℝ) + 1), χ x = 1)
    (hχM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), |χ x| ≤ M)
    (hgradM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), ‖∇ χ x‖ ≤ M)
    (hχ_tsupp : tsupport χ ⊆ ball (0 : ℝ^[N]) (2 * (√(N : ℝ) + 1)))
    (u : H₀¹(⊤Ω[N])) (z : Fin N → ℤ) :
    ∫⁻ x in latticeCube z, (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ p ≤
      ∫⁻ x in ball (0 : ℝ^[N]) (2 * (√(N : ℝ) + 1)),
        (ENNReal.ofReal
          |W1p.value (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z :
            H¹(ballOpen N (2 * (√(N : ℝ) + 1)))) x|) ^ p := by
  let R := 2 * (√(N : ℝ) + 1)
  let uz : H₀¹(⊤Ω[N]) := W1p0.translateUniv (-latticePoint z) u
  let vz := cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z
  have hshift : ∫⁻ x in latticeCube z, (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ p =
      ∫⁻ y in latticeCube (0 : Fin N → ℤ),
        (ENNReal.ofReal |W1p.value (uz : H¹(⊤Ω[N])) y|) ^ p := by
    have hpre : (fun y : ℝ^[N] ↦ y + latticePoint z) ⁻¹' latticeCube z =
        latticeCube (0 : Fin N → ℤ) := by
      ext y
      simp only [mem_preimage, latticeCube, Pi.zero_apply, Int.cast_zero, zero_add, latticePoint]
      constructor <;> intro h i <;> have hi := h i <;>
        simp only [WithLp.ofLp_add, Pi.add_apply] at hi ⊢ <;> constructor <;> linarith
    have hmp := measurePreserving_add_right (volume : Measure ℝ^[N]) (latticePoint z)
    rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)
        (fun x ↦ (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ p) (latticeCube z), hpre]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (W1p0.value_translateUniv_ae (-latticePoint z) u)] with y hy
    rw [hy, sub_neg_eq_add]
  rw [hshift]
  have hz0 : latticePoint (0 : Fin N → ℤ) = 0 := by ext i; simp [latticePoint]
  have hsubB : latticeCube (0 : Fin N → ℤ) ⊆ ball (0 : ℝ^[N]) R := fun y hy ↦ by
    have h1 : y ∈ ball (0 : ℝ^[N]) (√(N : ℝ) + 1) := by
      simpa [hz0] using latticeCube_subset_ball (0 : Fin N → ℤ) hy
    exact ball_subset_ball (by dsimp [R]; linarith [Real.sqrt_nonneg (N : ℝ)]) h1
  have hmono : ae (volume.restrict (latticeCube (0 : Fin N → ℤ))) ≤
      ae (volume.restrict (ball (0 : ℝ^[N]) R)) := ae_mono (Measure.restrict_mono hsubB le_rfl)
  have hae : ∀ᵐ y ∂volume.restrict (latticeCube (0 : Fin N → ℤ)),
      W1p.value (uz : H¹(⊤Ω[N])) y = W1p.value (vz : H¹(ballOpen N R)) y := by
    filter_upwards [(value_cutoffLocal_ae hχ hM hχM hgradM hχ_tsupp u z).filter_mono hmono,
      ae_restrict_mem (measurableSet_latticeCube 0)] with y hy hyc
    have hyr : y ∈ closedBall (0 : ℝ^[N]) (√(N : ℝ) + 1) :=
      ball_subset_closedBall (by simpa [hz0] using latticeCube_subset_ball 0 hyc)
    exact eq_of_eq_smul_one hy (hχ_one y hyr)
  calc ∫⁻ y in latticeCube (0 : Fin N → ℤ), (ENNReal.ofReal |W1p.value (uz : H¹(⊤Ω[N])) y|) ^ p
      = ∫⁻ y in latticeCube (0 : Fin N → ℤ),
          (ENNReal.ofReal |W1p.value (vz : H¹(ballOpen N R)) y|) ^ p :=
        lintegral_congr_ae (hae.mono fun y hy ↦ by dsimp only; rw [hy])
    _ ≤ ∫⁻ y in ball (0 : ℝ^[N]) R, (ENNReal.ofReal |W1p.value (vz : H¹(ballOpen N R)) y|) ^ p :=
        lintegral_mono_set hsubB

private lemma lq_rpow_bound_from_sobolev {N : ℕ} {R p q θ : ℝ} {C_S : ℝ≥0}
    (hq0 : 0 < q) (hpθ : 0 ≤ p * θ) (v : H₀¹(ballOpen N R))
    (hCS : eLpNorm (W1p.value (v : H¹(ballOpen N R))) (ENNReal.ofReal q)
        (volume.restrict (ballOpen N R : Set ℝ^[N])) ≤ (C_S : ℝ≥0∞) * ‖v‖ₑ) :
    (∫⁻ x in ball (0 : ℝ^[N]) R, (ENNReal.ofReal |W1p.value (v : H¹(ballOpen N R)) x|) ^ q) ^
        (p * θ / q) ≤
      ENNReal.ofReal (((C_S : ℝ) + 1) ^ (p * θ)) * (ENNReal.ofReal (‖v‖ ^ 2)) ^ (p * θ / 2) := by
  have hmeas := Lp.aestronglyMeasurable (W1p.value (v : H¹(ballOpen N R)))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top hmeas, ← ofReal_norm] at hCS
  simp only [ENNReal.toReal_ofReal hq0.le, one_div, Real.eNorm_eq_ofReal_abs] at hCS
  exact ennreal_rpow_sobolev_aux hpθ (norm_nonneg v) hCS

private lemma cube_lions_combine {M C_S p θ : ℝ} {Mloc I : ℝ≥0∞}
    (hCS : 0 ≤ C_S) (h1θ : 0 ≤ p * (1 - θ) / 2) (hθ : 0 ≤ p * θ / 2) :
    (ENNReal.ofReal (M ^ 2 + 1) * Mloc) ^ (p * (1 - θ) / 2) *
        (ENNReal.ofReal ((C_S + 1) ^ (p * θ)) *
          (ENNReal.ofReal (3 * M ^ 2 + 1) * I) ^ (p * θ / 2)) =
      ENNReal.ofReal ((M ^ 2 + 1) ^ (p * (1 - θ) / 2) *
          ((C_S + 1) ^ 2 * (3 * M ^ 2 + 1)) ^ (p * θ / 2)) *
        Mloc ^ (p * (1 - θ) / 2) * I ^ (p * θ / 2) := by
  have hA : 0 ≤ 3 * M ^ 2 + 1 := by positivity
  have hCS_pow : ((C_S + 1) ^ 2) ^ (p * θ / 2) = (C_S + 1) ^ (p * θ) := by
    rw [← Real.rpow_natCast (C_S + 1) 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ hθ,
    ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) h1θ,
    Real.mul_rpow (by positivity) hA, hCS_pow,
    ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg hA hθ]
  ring

private lemma cube_lions_combine_step {A B C D E F Mloc : ℝ≥0∞} {M C_S p θ q : ℝ}
    (hCS : 0 ≤ C_S) (h1θ : 0 ≤ p * (1 - θ) / 2) (hθ : 0 ≤ p * θ / 2)
    (hAB : A ≤ B) (hBCD : B ≤ C ^ (p * (1 - θ) / 2) * D ^ (p * θ / q))
    (hL2 : C ≤ ENNReal.ofReal (M ^ 2 + 1) * Mloc)
    (hLq : D ^ (p * θ / q) ≤ ENNReal.ofReal ((C_S + 1) ^ (p * θ)) * E ^ (p * θ / 2))
    (hH1 : E ≤ ENNReal.ofReal (3 * M ^ 2 + 1) * F) :
    A ≤ ENNReal.ofReal ((M ^ 2 + 1) ^ (p * (1 - θ) / 2) *
        ((C_S + 1) ^ 2 * (3 * M ^ 2 + 1)) ^ (p * θ / 2)) * Mloc ^ (p * (1 - θ) / 2) *
      F ^ (p * θ / 2) := by
  calc A ≤ B := hAB
    _ ≤ C ^ (p * (1 - θ) / 2) * D ^ (p * θ / q) := hBCD
    _ ≤ (ENNReal.ofReal (M ^ 2 + 1) * Mloc) ^ (p * (1 - θ) / 2) *
        (ENNReal.ofReal ((C_S + 1) ^ (p * θ)) *
          (ENNReal.ofReal (3 * M ^ 2 + 1) * F) ^ (p * θ / 2)) := by
      refine mul_le_mul' (ENNReal.rpow_le_rpow hL2 h1θ) ?_
      exact hLq.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hH1 hθ) _)
    _ = ENNReal.ofReal ((M ^ 2 + 1) ^ (p * (1 - θ) / 2) *
          ((C_S + 1) ^ 2 * (3 * M ^ 2 + 1)) ^ (p * θ / 2)) * Mloc ^ (p * (1 - θ) / 2) *
        F ^ (p * θ / 2) :=
      cube_lions_combine hCS h1θ hθ

private lemma lintegral_eq_tsum_latticeCube {N : ℕ} (h : ℝ^[N] → ℝ≥0∞) :
    ∫⁻ x, h x = ∑' z : Fin N → ℤ, ∫⁻ x in latticeCube z, h x := by
  rw [← lintegral_iUnion measurableSet_latticeCube (pairwise_disjoint_latticeCube N),
    iUnion_latticeCube, Measure.restrict_univ]

private lemma exists_sobolev_ball_rpow_const {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    ∃ C_S : ℝ≥0, ∀ v : H₀¹(ballOpen N (2 * (√(N : ℝ) + 1))),
      (∫⁻ x in ball (0 : ℝ^[N]) (2 * (√(N : ℝ) + 1)),
          (ENNReal.ofReal |W1p.value (v : H¹(ballOpen N (2 * (√(N : ℝ) + 1)))) x|) ^
            auxSubcritExp p) ^
          (p * (auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) / auxSubcritExp p) ≤
        ENNReal.ofReal (((C_S : ℝ) + 1) ^
            (p * (auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))))) *
          (ENNReal.ofReal (‖v‖ ^ 2)) ^
            (p * (auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) / 2) := by
  obtain ⟨hN, hp2, _⟩ := isMassSubcritical_iff.mp hp
  obtain ⟨hpq, hsub, _⟩ := auxSubcritExp_props hp
  have hq2 : 2 < auxSubcritExp p := hp2.trans hpq
  have hq0 : 0 < auxSubcritExp p := zero_lt_two.trans hq2
  have hpθ : 0 ≤ p * (auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) := by
    have : 0 < p := zero_lt_two.trans hp2
    have : 0 < p - 2 := sub_pos.mpr hp2
    have : 0 < auxSubcritExp p - 2 := sub_pos.mpr hq2
    positivity
  have hNontriv : Nontrivial ℝ^[N] := by
    refine ⟨0, PiLp.single 2 ⟨0, hN⟩ 1, fun h0 ↦ ?_⟩
    have := congrArg (fun v : ℝ^[N] ↦ v ⟨0, hN⟩) h0
    simp at this
  have hsub' : (2 : ℝ≥0∞)⁻¹ <
      (ENNReal.ofReal (auxSubcritExp p))⁻¹ + (Module.finrank ℝ ℝ^[N] : ℝ≥0∞)⁻¹ := by
    rwa [finrank_euclideanSpace_fin]
  obtain ⟨C_S, hC_S⟩ :=
    W1p0.exists_eLpNorm_value_le_of_subcritical (E := ℝ^[N]) (mu := volume)
      (Omega := ballOpen N (2 * (√(N : ℝ) + 1))) (p := 2)
      ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top hsub' isBounded_ball
  exact ⟨C_S, fun v ↦ lq_rpow_bound_from_sobolev hq0 hpθ v (hC_S v)⟩

private lemma cube_lions_estimate {N : ℕ} {p q M : ℝ} {C_S : ℝ≥0} {χ : ℝ^[N] → ℝ}
    (hp2 : 2 < p) (hpq : p < q) (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hM : 0 ≤ M)
    (hχ_one : ∀ x ∈ closedBall (0 : ℝ^[N]) (√(N : ℝ) + 1), χ x = 1)
    (hχM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), |χ x| ≤ M)
    (hgradM : ∀ x ∈ (⊤Ω[N] : Opens ℝ^[N]), ‖∇ χ x‖ ≤ M)
    (hχ_tsupp : tsupport χ ⊆ ball (0 : ℝ^[N]) (2 * (√(N : ℝ) + 1)))
    (u : H₀¹(⊤Ω[N])) (z : Fin N → ℤ)
    (hLq : (∫⁻ x in ball (0 : ℝ^[N]) (2 * (√(N : ℝ) + 1)),
          (ENNReal.ofReal
            |W1p.value (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z :
              H¹(ballOpen N (2 * (√(N : ℝ) + 1)))) x|) ^ q) ^
          (p * (q * (p - 2) / (p * (q - 2))) / q) ≤
        ENNReal.ofReal (((C_S : ℝ) + 1) ^ (p * (q * (p - 2) / (p * (q - 2))))) *
          (ENNReal.ofReal (‖cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z‖ ^ 2)) ^
            (p * (q * (p - 2) / (p * (q - 2))) / 2)) :
    ∫⁻ x in latticeCube z, (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ p ≤
      ENNReal.ofReal ((M ^ 2 + 1) ^ (p * (1 - q * (p - 2) / (p * (q - 2))) / 2) *
          (((C_S : ℝ) + 1) ^ 2 * (3 * M ^ 2 + 1)) ^ (p * (q * (p - 2) / (p * (q - 2))) / 2)) *
        (⨆ z' : Fin N → ℤ,
          ∫⁻ x in ball (latticePoint z') (2 * (√(N : ℝ) + 1)),
            (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ)) ^
          (p * (1 - q * (p - 2) / (p * (q - 2))) / 2) *
        (∫⁻ x in ball (latticePoint z) (2 * (√(N : ℝ) + 1)),
          ((ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) +
            (ENNReal.ofReal ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖) ^ (2 : ℝ))) ^
          (p * (q * (p - 2) / (p * (q - 2))) / 2) := by
  have hp0 : 0 < p := zero_lt_two.trans hp2
  have hq2 : 2 < q := hp2.trans hpq
  have hθ_nn : 0 ≤ p * (q * (p - 2) / (p * (q - 2))) / 2 := by
    have : 0 < p - 2 := sub_pos.mpr hp2; have : 0 < q - 2 := sub_pos.mpr hq2; positivity
  have h1θ_nn : 0 ≤ p * (1 - q * (p - 2) / (p * (q - 2))) / 2 := by
    have h1 : 1 - q * (p - 2) / (p * (q - 2)) = 2 * (q - p) / (p * (q - 2)) := by
      field_simp [hp0.ne', (sub_pos.mpr hq2).ne']; ring
    rw [h1]; have : 0 < q - p := sub_pos.mpr hpq; have : 0 < q - 2 := sub_pos.mpr hq2; positivity
  have hL2 := (cutoff_l2_bound hχ hM hχM hgradM hχ_tsupp u z).trans <|
    mul_le_mul_right (le_iSup (fun z' : Fin N → ℤ ↦
      ∫⁻ x in ball (latticePoint z') (2 * (√(N : ℝ) + 1)),
        (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ)) z) _
  have hholder := lintegral_abs_rpow_le_holder
    (Lp.aestronglyMeasurable
      (W1p.value (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z :
        H¹(ballOpen N (2 * (√(N : ℝ) + 1)))))).aemeasurable
    hp2 hpq
  exact cube_lions_combine_step (NNReal.coe_nonneg C_S) h1θ_nn hθ_nn
    (cube_le_cutoff_lintegral hχ hM hχ_one hχM hgradM hχ_tsupp u z) hholder hL2 hLq
    (cutoff_h1_bound hχ hM hχM hgradM hχ_tsupp u z)

private lemma lions_finset_sum_step {ι : Type*} (F : Finset ι)
    {a b : ι → ℝ≥0∞} {Mloc E : ℝ≥0∞} {C_cube C_fin α β : ℝ} {K_ov : ℕ}
    (hC_cube : 0 ≤ C_cube) (hβ1 : 1 ≤ β)
    (hC_fin : C_cube * (K_ov : ℝ) ^ β ≤ C_fin)
    (hcube : ∀ z ∈ F, a z ≤ ENNReal.ofReal C_cube * Mloc ^ α * (b z) ^ β)
    (hsum : ∑ z ∈ F, b z ≤ (K_ov : ℝ≥0∞) * E) :
    ∑ z ∈ F, a z ≤ ENNReal.ofReal C_fin * Mloc ^ α * E ^ β := by
  have hβ : 0 ≤ β := zero_le_one.trans hβ1
  calc ∑ z ∈ F, a z
      ≤ ∑ z ∈ F, (ENNReal.ofReal C_cube * Mloc ^ α) * (b z) ^ β :=
        Finset.sum_le_sum hcube
    _ = (ENNReal.ofReal C_cube * Mloc ^ α) * ∑ z ∈ F, (b z) ^ β := by
        rw [← Finset.mul_sum]
    _ ≤ (ENNReal.ofReal C_cube * Mloc ^ α) * (∑ z ∈ F, b z) ^ β := by
        gcongr; exact sum_rpow_le_sum_rpow_of_one_le F b hβ1
    _ ≤ (ENNReal.ofReal C_cube * Mloc ^ α) * ((K_ov : ℝ≥0∞) * E) ^ β := by
        gcongr
    _ ≤ ENNReal.ofReal C_fin * Mloc ^ α * E ^ β := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hβ]
        have hK_eq : (K_ov : ℝ≥0∞) ^ β = ENNReal.ofReal ((K_ov : ℝ) ^ β) := by
          rw [← ENNReal.ofReal_natCast K_ov, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hβ]
        rw [hK_eq,
          show ENNReal.ofReal C_cube * Mloc ^ α * (ENNReal.ofReal ((K_ov : ℝ) ^ β) * E ^ β) =
            (ENNReal.ofReal C_cube * ENNReal.ofReal ((K_ov : ℝ) ^ β)) * Mloc ^ α * E ^ β by ring]
        gcongr
        rw [← ENNReal.ofReal_mul hC_cube]
        exact ENNReal.ofReal_le_ofReal hC_fin

private lemma localized_lions_from_cubes {N : ℕ} {R C_cube C_fin α β : ℝ}
    {f g : ℝ^[N] → ℝ≥0∞} {Mloc E : ℝ≥0∞}
    (hg : AEMeasurable g volume) (hC_cube : 0 ≤ C_cube) (hβ1 : 1 ≤ β)
    (hC_fin : C_cube * (((2 * (⌈R⌉₊ + 1) + 1) ^ N : ℕ) : ℝ) ^ β ≤ C_fin)
    (hcube : ∀ z : Fin N → ℤ,
      ∫⁻ x in latticeCube z, f x ≤ ENNReal.ofReal C_cube * Mloc ^ α *
        (∫⁻ x in ball (latticePoint z) R, g x) ^ β)
    (hE : ∫⁻ x, g x = E) :
    ∫⁻ x, f x ≤ ENNReal.ofReal C_fin * Mloc ^ α * E ^ β := by
  rw [lintegral_eq_tsum_latticeCube, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ lions_finset_sum_step F hC_cube hβ1 hC_fin (fun z _ ↦ hcube z) ?_
  rw [← hE]
  exact sum_lintegral_ball_le F hg

private lemma w1p0_h1_density_props {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    AEMeasurable (fun x : ℝ^[N] ↦
      (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) +
        (ENNReal.ofReal ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖) ^ (2 : ℝ)) volume ∧
    ∫⁻ x : ℝ^[N],
      ((ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) +
        (ENNReal.ofReal ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖) ^ (2 : ℝ)) =
      ENNReal.ofReal (‖u‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · have hv : AEMeasurable (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.aestronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])))).aemeasurable
    have hg : AEMeasurable (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.aestronglyMeasurable (W1p.gradient (u : H¹(⊤Ω[N])))).aemeasurable
    exact (hv.norm.ennreal_ofReal.pow_const _).add (hg.norm.ennreal_ofReal.pow_const _)
  · have h := (ofReal_w1p0_norm_sq_eq ⊤Ω[N] u).symm
    simpa only [Opens.coe_top, Measure.restrict_univ] using h

private lemma exists_cube_lions_for_hp {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    ∃ C_cube : ℝ, 0 ≤ C_cube ∧ ∀ (u : H₀¹(⊤Ω[N])) (z : Fin N → ℤ),
      ∫⁻ x in latticeCube z, (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ p ≤
        ENNReal.ofReal C_cube *
          (⨆ z' : Fin N → ℤ,
            ∫⁻ x in ball (latticePoint z') (2 * (√(N : ℝ) + 1)),
              (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ)) ^
            (p * (1 - auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) / 2) *
          (∫⁻ x in ball (latticePoint z) (2 * (√(N : ℝ) + 1)),
            ((ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) +
              (ENNReal.ofReal ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖) ^ (2 : ℝ))) ^
            (p * (auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) / 2) := by
  obtain ⟨_, hp2, _⟩ := isMassSubcritical_iff.mp hp
  obtain ⟨hpq, _, _⟩ := auxSubcritExp_props hp
  obtain ⟨χ, M, hχ, hM, hχ_one, hχ_tsupp, hχM, hgradM⟩ := exists_cutoff_ball N
  obtain ⟨C_S, hLq_all⟩ := exists_sobolev_ball_rpow_const hp
  exact ⟨_, by positivity, fun u z ↦
    cube_lions_estimate hp2 hpq hχ hM hχ_one hχM hgradM hχ_tsupp u z
      (hLq_all (cutoffLocal χ hχ hM hχM hgradM hχ_tsupp u z))⟩

private lemma exists_localized_lions_estimate {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H₀¹(⊤Ω[N]),
      ∫⁻ x, (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ p ≤
        ENNReal.ofReal C *
          (⨆ z : Fin N → ℤ,
            ∫⁻ x in ball (latticePoint z) (2 * (√(N : ℝ) + 1)),
              (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ)) ^
            (p * (1 - auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) / 2) *
          (ENNReal.ofReal (‖u‖ ^ 2)) ^
            (p * (auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) / 2) := by
  obtain ⟨_, hp2, _⟩ := isMassSubcritical_iff.mp hp
  obtain ⟨hpq, _, hptheta_ge⟩ := auxSubcritExp_props hp
  have hp0 : 0 < p := zero_lt_two.trans hp2
  have hq2 : 2 < auxSubcritExp p := hp2.trans hpq
  obtain ⟨C_cube, hC_cube, hcube⟩ := exists_cube_lions_for_hp hp
  have hγ : 1 ≤ p * (auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) / 2 := by
    have hpt : p * (auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) =
        auxSubcritExp p * (p - 2) / (auxSubcritExp p - 2) := by
      field_simp [hp0.ne', (sub_pos.mpr hq2).ne']
    rw [hpt]; linarith
  refine ⟨C_cube * (((2 * (⌈2 * (√(N : ℝ) + 1)⌉₊ + 1) + 1) ^ N : ℕ) : ℝ) ^
      (p * (auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) / 2) + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hC_cube (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      zero_lt_one,
    fun u ↦ ?_⟩
  obtain ⟨hmeas, hnorm⟩ := w1p0_h1_density_props u
  exact localized_lions_from_cubes hmeas hC_cube hγ (le_add_of_nonneg_right zero_le_one)
    (hcube u) hnorm

/-- Global $L^p(\mathbb{R}^N)$ membership for every $u \in H^1(\mathbb{R}^N)$ in the
mass-subcritical regime. -/
theorem memLp_value_of_isMassSubcritical {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p)
    (u : H₀¹(⊤Ω[N])) :
    MemLp (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) (ENNReal.ofReal p) volume := by
  have hp2 : 2 < p := (isMassSubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := zero_lt_two.trans hp2
  obtain ⟨C, _, hest⟩ := exists_localized_lions_estimate hp
  have hmeas : AEStronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])))
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp0),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hmeas]
  simp only [ENNReal.toReal_ofReal hp0.le, one_div, Real.eNorm_eq_ofReal_abs]
  refine ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp0.le) ?_
  have hMloc_le : (⨆ z : Fin N → ℤ,
      ∫⁻ x in ball (latticePoint z) (2 * (√(N : ℝ) + 1)),
        (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ)) ≤
      ENNReal.ofReal (‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2) := by
    refine iSup_le fun z ↦ (lintegral_mono_set (subset_univ _)).trans_eq ?_
    have h1 := lintegral_abs_sq_lp_eq (W1p.value (u : H¹(⊤Ω[N])))
    simpa only [Opens.coe_top, Measure.restrict_univ] using h1
  obtain ⟨hpq, _, _⟩ := auxSubcritExp_props hp
  have hq2 : 0 < auxSubcritExp p - 2 := by linarith
  have h1θ : 0 ≤ p * (1 - auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) / 2 := by
    have : 1 - auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2)) =
        2 * (auxSubcritExp p - p) / (p * (auxSubcritExp p - 2)) := by
      field_simp [hp0.ne', hq2.ne']; ring
    rw [this]; have : 0 < auxSubcritExp p - p := sub_pos.mpr hpq; positivity
  have hθ : 0 ≤ p * (auxSubcritExp p * (p - 2) / (p * (auxSubcritExp p - 2))) / 2 := by
    have : 0 < p - 2 := sub_pos.mpr hp2
    have : 0 < auxSubcritExp p := by linarith
    positivity
  have hlt : ∫⁻ x, (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ p < (∞ : ℝ≥0∞) := by
    refine lt_of_le_of_lt (hest u) ?_
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) ?_
    · exact (ENNReal.rpow_le_rpow hMloc_le h1θ).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg h1θ ENNReal.ofReal_ne_top)
    · exact ENNReal.rpow_lt_top_of_nonneg hθ ENNReal.ofReal_ne_top
  exact hlt.ne

/-- Integrability of $|u|^p$ on $\mathbb{R}^N$ for every $u \in H^1(\mathbb{R}^N)$ in the
mass-subcritical regime. -/
theorem integrable_abs_rpow_value_of_isMassSubcritical {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p)
    (u : H₀¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) volume := by
  have hp0 : 0 < p := zero_lt_two.trans (isMassSubcritical_iff.mp hp).2.1
  have hmem := memLp_value_of_isMassSubcritical hp u
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
    integrable_norm_rpow_of_memLp hmem (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top

private lemma integrable_sq_value (N : ℕ) (u : H₀¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2) volume := by
  have hm : MemLp (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value (u : H¹(⊤Ω[N])))
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
    integrable_norm_rpow_of_memLp hm two_ne_zero ENNReal.ofNat_ne_top

private lemma integral_sq_value_eq (N : ℕ) (u : H₀¹(⊤Ω[N])) :
    (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2) = ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 := by
  have h : ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (u : H¹(⊤Ω[N]))⟫_ℝ =
      ∫ x in (⊤Ω[N] : Set ℝ^[N]), ⟪W1p.value (u : H¹(⊤Ω[N])) x, W1p.value (u : H¹(⊤Ω[N])) x⟫_ℝ :=
    MeasureTheory.L2.inner_def _ _
  rw [real_inner_self_eq_norm_sq] at h
  simp only [Opens.coe_top, setIntegral_univ, real_inner_self_eq_norm_sq, Real.norm_eq_abs] at h
  exact h.symm

/-- **Lions localized non-vanishing estimate** in the mass-subcritical regime: there exist
$R, C > 0$ and $\theta \in (0, 1)$ such that every $u \in H^1(\mathbb{R}^N)$ satisfies
$\int_{\mathbb{R}^N} |u|^p \, dx \le C (\sup_{y \in \mathbb{R}^N} \int_{B(y, R)} |u|^2 \,
dx)^{p(1-\theta)/2} \|u\|_{H^1(\mathbb{R}^N)}^{p\theta}$. -/
theorem exists_lions_nonvanishing_estimate {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    ∃ (R C θ : ℝ), 0 < R ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧ ∀ u : H₀¹(⊤Ω[N]),
      (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤
        C * (⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2) ^
            (p * (1 - θ) / 2) * (‖u‖ ^ 2) ^ (p * θ / 2) := by
  obtain ⟨_, hp2, _⟩ := isMassSubcritical_iff.mp hp
  obtain ⟨hpq, _, _⟩ := auxSubcritExp_props hp
  let q := auxSubcritExp p
  let θ := q * (p - 2) / (p * (q - 2))
  let R := 2 * (√(N : ℝ) + 1)
  have hp0 : 0 < p := zero_lt_two.trans hp2
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hθ_pos : 0 < θ := by dsimp [θ]; have : 0 < p - 2 := sub_pos.mpr hp2; positivity
  have h1θ_pos : 0 < 1 - θ := by
    have : 1 - θ = 2 * (q - p) / (p * (q - 2)) := by dsimp [θ]; field_simp [hp0.ne', hq2.ne']; ring
    rw [this]; have : 0 < q - p := sub_pos.mpr hpq; positivity
  have h1θ_nn : 0 ≤ p * (1 - θ) / 2 := by positivity
  have hθ_nn : 0 ≤ p * θ / 2 := by positivity
  obtain ⟨C, hC, hest⟩ := exists_localized_lions_estimate hp
  refine ⟨R, C, θ, by dsimp [R]; positivity, hC, hθ_pos, by linarith, fun u ↦ ?_⟩
  have hint_p := integrable_abs_rpow_value_of_isMassSubcritical hp u
  have hsq_int := integrable_sq_value N u
  have hlhs : ∫⁻ x : ℝ^[N], (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ p =
      ENNReal.ofReal (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_p
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le
  have hbdd_y : BddAbove (range fun y : ℝ^[N] ↦
      ∫ x in ball y R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2) :=
    ⟨∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2, by
      rintro _ ⟨y, rfl⟩
      exact setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)⟩
  have hsup_nn : 0 ≤ ⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2 :=
    le_ciSup_of_le hbdd_y 0 (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
  have hsup_le : (⨆ z : Fin N → ℤ,
      ∫⁻ x in ball (latticePoint z) R,
        (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ)) ≤
      ENNReal.ofReal (⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2) := by
    refine iSup_le fun z ↦ ?_
    have hball : ∫⁻ x in ball (latticePoint z) R,
        (ENNReal.ofReal |W1p.value (u : H¹(⊤Ω[N])) x|) ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x in ball (latticePoint z) R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsq_int.integrableOn
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun _ ↦ ofReal_rpow_two (abs_nonneg _)
    rw [hball]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd_y (latticePoint z))
  exact real_le_of_ennreal_lions hC hsup_nn h1θ_nn hθ_nn hsup_le (hlhs ▸ hest u)

private lemma global_sobolev_bound_from_lions {N : ℕ} {p R C θ : ℝ} (hp : IsMassSubcritical N p)
    (hC : 0 < C) (hθ1 : θ < 1)
    (hlions : ∀ u : H₀¹(⊤Ω[N]),
      (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤
        C * (⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2) ^
            (p * (1 - θ) / 2) * (‖u‖ ^ 2) ^ (p * θ / 2))
    (u : H₀¹(⊤Ω[N])) :
    (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤
      C * (‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2) ^ (p * (1 - θ) / 2) * (‖u‖ ^ 2) ^ (p * θ / 2) := by
  have hp0 : 0 < p := zero_lt_two.trans (isMassSubcritical_iff.mp hp).2.1
  have h1θ_nn : 0 ≤ p * (1 - θ) / 2 := by have : 0 < 1 - θ := sub_pos.mpr hθ1; positivity
  have hsq_int := integrable_sq_value N u
  have hbdd : BddAbove (range fun y : ℝ^[N] ↦
      ∫ x in ball y R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2) :=
    ⟨∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2, by
      rintro _ ⟨y, rfl⟩
      exact setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)⟩
  have hsup_nn : 0 ≤ ⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2 :=
    le_ciSup_of_le hbdd 0 (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
  have hsup_le : (⨆ y : ℝ^[N], ∫ x in ball y R, |W1p.value (u : H¹(⊤Ω[N])) x| ^ 2) ≤
      ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 := by
    rw [← integral_sq_value_eq N u]
    exact ciSup_le fun y ↦
      setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact (hlions u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsup_nn hsup_le h1θ_nn) hC.le)
    (Real.rpow_nonneg (sq_nonneg _) _))

private lemma gagliardoNirenberg_real_step {C p θ α a b I : ℝ}
    (hC : 0 < C) (hα : 0 < α) (ha : 0 < a) (hb : 0 ≤ b) (hI : 0 ≤ I)
    (hfiber : ∀ t : ℝ, 0 < t →
      t ^ α * I ≤ C * (a ^ 2) ^ (p * (1 - θ) / 2) * (a ^ 2 + t ^ 2 * b ^ 2) ^ (p * θ / 2)) :
    I ≤ C * (2 : ℝ) ^ (p * θ / 2) * b ^ α * a ^ (p - α) := by
  by_cases hb0 : b = 0
  · have hI0 : I ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set K := C * (a ^ 2) ^ (p * (1 - θ) / 2) * (a ^ 2) ^ (p * θ / 2)
      have hK_nn : 0 ≤ K := by positivity
      set t : ℝ := ((K + 1) / I) ^ (1 / α)
      have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
      have htα : t ^ α = (K + 1) / I := by
        dsimp [t]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
      have hbad : t ^ α * I ≤ K := by simpa [hb0, K] using hfiber t ht
      rw [htα, div_mul_cancel₀ _ hpos.ne'] at hbad
      linarith
    rw [le_antisymm hI0 hI]
    positivity
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    set t : ℝ := a / b
    have ht : 0 < t := div_pos ha hb_pos
    have hfb := hfiber t ht
    have hsum : a ^ 2 + t ^ 2 * b ^ 2 = 2 * a ^ 2 := by
      dsimp [t]; field_simp [hb_pos.ne']; ring
    rw [hsum, Real.mul_rpow zero_le_two (sq_nonneg a)] at hfb
    have hpow_a : (a ^ 2) ^ (p * (1 - θ) / 2) * (a ^ 2) ^ (p * θ / 2) = a ^ p := by
      rw [← Real.rpow_add (pow_pos ha 2), show p * (1 - θ) / 2 + p * θ / 2 = p / 2 by ring,
        ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
      congr 1; push_cast; ring
    have hrhs : C * (a ^ 2) ^ (p * (1 - θ) / 2) *
        ((2 : ℝ) ^ (p * θ / 2) * (a ^ 2) ^ (p * θ / 2)) = C * (2 : ℝ) ^ (p * θ / 2) * a ^ p := by
      calc C * (a ^ 2) ^ (p * (1 - θ) / 2) * ((2 : ℝ) ^ (p * θ / 2) * (a ^ 2) ^ (p * θ / 2))
          = C * (2 : ℝ) ^ (p * θ / 2) *
              ((a ^ 2) ^ (p * (1 - θ) / 2) * (a ^ 2) ^ (p * θ / 2)) := by ring
        _ = C * (2 : ℝ) ^ (p * θ / 2) * a ^ p := by rw [hpow_a]
    rw [hrhs] at hfb
    refine ((le_div_iff₀' (Real.rpow_pos_of_pos ht α)).mpr hfb).trans_eq ?_
    dsimp [t]
    have hdiv_eq : C * (2 : ℝ) ^ (p * θ / 2) * a ^ p / (a ^ α / b ^ α) =
        C * (2 : ℝ) ^ (p * θ / 2) * b ^ α * (a ^ p / a ^ α) := by
      have haα : a ^ α ≠ 0 := (Real.rpow_pos_of_pos ha α).ne'
      have hbα : b ^ α ≠ 0 := (Real.rpow_pos_of_pos hb_pos α).ne'
      field_simp [haα, hbα]
    rw [Real.div_rpow ha.le hb_pos.le α, hdiv_eq, ← Real.rpow_sub ha]

private lemma energy_fiber_extract {e g g' I I' t α p : ℝ} (hp0 : 0 < p)
    (he : e = (1 / 2 : ℝ) * t ^ 2 * g ^ 2 - (1 / p) * t ^ α * I)
    (he' : e = (1 / 2 : ℝ) * g' ^ 2 - (1 / p) * I')
    (hg : g' = t * g) : I' = t ^ α * I := by
  rw [hg, mul_pow] at he'
  exact mul_left_cancel₀ (one_div_ne_zero hp0.ne') (by linarith)

/-- **Mass-subcritical Gagliardo--Nirenberg inequality** on $\mathbb{R}^N$: for every
mass-subcritical pair $(N, p)$, there exists $C > 0$ such that every $u \in H^1(\mathbb{R}^N)$
satisfies $\int_{\mathbb{R}^N} |u|^p \, dx \le C \|\nabla u\|_{L^2}^{N(p-2)/2}
\|u\|_{L^2}^{p - N(p-2)/2}$. -/
theorem exists_gagliardoNirenberg_massSubcritical {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H₀¹(⊤Ω[N]),
      (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤
        C * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ ((N : ℝ) * (p - 2) / 2) *
          ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ (p - (N : ℝ) * (p - 2) / 2) := by
  obtain ⟨hN, hp2, _⟩ := isMassSubcritical_iff.mp hp
  have hp0 : 0 < p := zero_lt_two.trans hp2
  obtain ⟨R, C, θ, _, hC, _, hθ1, hlions⟩ := exists_lions_nonvanishing_estimate hp
  have hglob := global_sobolev_bound_from_lions hp hC hθ1 hlions
  refine ⟨C * (2 : ℝ) ^ (p * θ / 2), by positivity, fun u ↦ ?_⟩
  have hα_pos : 0 < (N : ℝ) * (p - 2) / 2 := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have : 0 < p - 2 := sub_pos.mpr hp2
    positivity
  by_cases ha0 : ‖W1p.value (u : H¹(⊤Ω[N]))‖ = 0
  · have hu0 : W1p.value (u : H¹(⊤Ω[N])) = 0 := norm_eq_zero.mp ha0
    have hae0 : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
      rw [hu0]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    have hint0 : (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) = 0 := by
      rw [integral_congr_ae (hae0.mono fun x hx ↦ by
        rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp0.ne'])]
      simp
    rw [hint0]; positivity
  · refine gagliardoNirenberg_real_step hC hα_pos
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)) (norm_nonneg _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) fun t ht ↦ ?_
    have hval_ut := W1p0.norm_value_fiberDilateUniv t ht u
    have hgrad_ut := W1p0.norm_gradient_fiberDilateUniv t ht u
    have hnorm_ut : ‖W1p0.fiberDilateUniv t ht u‖ ^ 2 =
        ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 + t ^ 2 * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
      rw [W1p0.norm_sq_eq, hval_ut, hgrad_ut]; ring
    have he' : autonomousEnergy ⊤Ω[N] p (W1p0.fiberDilateUniv t ht u) =
        (1 / 2 : ℝ) * ‖W1p.gradient (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[N]))‖ ^ 2 -
          (1 / p) * ∫ x : ℝ^[N], |W1p.value (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[N])) x| ^ p := by
      simpa only [Opens.coe_top, setIntegral_univ] using
        autonomousEnergy_def ⊤Ω[N] p (W1p0.fiberDilateUniv t ht u)
    have hint_ut := energy_fiber_extract hp0
      (autonomousEnergy_fiberDilateUniv t ht p u) he' hgrad_ut
    exact gagliardoNirenberg_fiber_rewrite hint_ut hval_ut hnorm_ut
      (hglob (W1p0.fiberDilateUniv t ht u))

end LocalizedSobolev

end TauCeti
