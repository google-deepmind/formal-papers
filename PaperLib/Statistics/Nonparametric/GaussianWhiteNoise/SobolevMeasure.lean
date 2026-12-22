module

public import PaperLib.Statistics.Nonparametric.GaussianWhiteNoise.Concentration
public import PaperLib.Statistics.Nonparametric.GaussianWhiteNoise.SequenceModel
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Sobolev Ellipsoid Zero–One Measure Dichotomy and Tail Concentration

Zero–one measure dichotomy and sub-gamma tail concentration for Karhunen–Loève Gaussian process
series on real Hilbert spaces with respect to Sobolev ellipsoids under standard Lean axioms:

1. `ProbabilityTheory.measureReal_karhunenLoeve_mem_sobolevEllipsoid_eq_zero`: if
   `∑' k, (k + 1)^(2β) λ_k = ∞`, then a centered Karhunen–Loève Gaussian process assigns
   probability `0` to every Sobolev ellipsoid `ψ.sobolevEllipsoid β R` of finite radius `R`.
2. `ProbabilityTheory.measureReal_karhunenLoeve_mem_sobolevEllipsoid_eq_zero_of_isPolyDecay`: for
   polynomial spectral decay `λ_k ≍ (k + 1)^(-1 - 2α)`, every Sobolev ellipsoid of order `β ≥ α`
   (including the matching regularity `β = α`) has probability `0`.
3. `ProbabilityTheory.measureReal_karhunenLoeve_sobolevNormSq_gt_le`: exponential tail bound for
   exiting `ψ.sobolevEllipsoid β √(S + t)` in the sub-critical regime
   `∑' k, (k + 1)^(2β) λ_k < ∞` (in particular `0 ≤ β < α`).
4. `ProbabilityTheory.measureReal_karhunenLoevePartial_notMem_sobolevEllipsoid_le`: exponential
   tail bound for a `K`-mode Karhunen–Loève partial sum exiting `ψ.sobolevEllipsoid β √(S_K + t)`.

## Main declarations

- `ProbabilityTheory.measureReal_karhunenLoeve_mem_sobolevEllipsoid_eq_zero`
- `ProbabilityTheory.measureReal_karhunenLoeve_mem_sobolevEllipsoid_eq_zero_of_isPolyDecay`
- `ProbabilityTheory.measureReal_karhunenLoeve_sobolevNormSq_gt_le`
- `ProbabilityTheory.measureReal_karhunenLoevePartial_notMem_sobolevEllipsoid_le`

## References

* Akira Horiguchi, Li Ma, Botond T. Szabó, *Sampling depth trade-off in function estimation
  under a two-level design*, arXiv:2310.02968 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace ProbabilityTheory

section SobolevMeasureDichotomy

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma one_add_two_mul_sum_le_prod {N : ℕ} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    1 + 2 * (∑ k ∈ Finset.range N, w k) ≤ ∏ k ∈ Finset.range N, (1 + 2 * w k) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have h1 : 0 ≤ ∑ k ∈ Finset.range N, w k := Finset.sum_nonneg fun k _ ↦ hw k
      have h2 : 0 ≤ 2 * w N := mul_nonneg zero_le_two (hw N)
      nlinarith

private lemma prod_rpow_eq_rpow_prod {N : ℕ} {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (p : ℝ) :
    (∏ k ∈ Finset.range N, f k ^ p) = (∏ k ∈ Finset.range N, f k) ^ p := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Real.mul_rpow (Finset.prod_nonneg fun k _ ↦ hf k) (hf N)]

/-- **Sobolev Ellipsoid Null-Measure Theorem**: if `∑' k, (k + 1)^(2β) λ_k = ∞`, then the
centered Karhunen–Loève Gaussian process `karhunenLoeve ψ 0 lam Z` assigns measure zero to every
Sobolev ellipsoid `ψ.sobolevEllipsoid β R` of finite radius `R`. -/
theorem measureReal_karhunenLoeve_mem_sobolevEllipsoid_eq_zero {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ≥0}
    (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ)))
    {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P)
    (β R : ℝ) (hdiv : ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (2 * β)) * (lam k : ℝ))) :
    P.real {ω | karhunenLoeve ψ 0 lam Z ω ∈ ψ.sobolevEllipsoid β R} = 0 := by
  have := hind.isProbabilityMeasure
  let Z' : ℕ → Ω → ℝ := fun k ↦ (hZ k).aemeasurable.mk (Z k)
  have hZ'_meas : ∀ k, Measurable (Z' k) := fun k ↦ (hZ k).aemeasurable.measurable_mk
  have hZ'_ae : ∀ k, Z k =ᵐ[P] Z' k := fun k ↦ (hZ k).aemeasurable.ae_eq_mk
  have hind' : iIndepFun Z' P := hind.congr hZ'_ae
  have hZ'_law : ∀ k, HasLaw (Z' k) (gaussianReal 0 1) P :=
    fun k ↦ (hZ k).congr (hZ'_ae k).symm
  let w : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) ^ (2 * β)) * (lam k : ℝ)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg (by positivity) (lam k).coe_nonneg
  let E : Set Ω := {ω | karhunenLoeve ψ 0 lam Z ω ∈ ψ.sobolevEllipsoid β R}
  have hae_coord : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ⟪ψ k, karhunenLoeve ψ 0 lam Z ω⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * β)) = w k * Z' k ω ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun k ↦ karhunenLoeve_inner_basis_ae ψ 0 hlam hZ k,
      ae_all_iff.mpr hZ'_ae] with ω hω hZω k
    rw [real_inner_comm _ (ψ k), hω k, inner_zero_left, zero_add, hZω k, mul_pow,
      Real.sq_sqrt (lam k).coe_nonneg]
    dsimp [w]
    ring
  have hbound_N : ∀ N : ℕ,
      P.real E ≤ Real.exp (R ^ 2) * (1 + 2 * ∑ k ∈ Finset.range N, w k) ^ (-(1 / 2 : ℝ)) := by
    intro N
    let F : Set Ω := {ω | (∑ k ∈ Finset.range N, w k * Z' k ω ^ 2) ≤ R ^ 2}
    have hF_meas : MeasurableSet F := by
      refine measurableSet_le (Finset.measurable_sum (Finset.range N) fun k _ ↦ ?_)
        measurable_const
      exact measurable_const.mul ((hZ'_meas k).pow_const 2)
    have hEF_ae : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ F := by
      filter_upwards [hae_coord] with ω hω hmem
      simp only [F, mem_ofPred_eq]
      have h1 : (∑ k ∈ Finset.range N, w k * Z' k ω ^ 2) =
          ∑ k ∈ Finset.range N,
            ⟪ψ k, karhunenLoeve ψ 0 lam Z ω⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * β)) :=
        Finset.sum_congr rfl fun k _ ↦ (hω k).symm
      rw [h1]
      rcases (HilbertBasis.mem_sobolevEllipsoid_iff ψ β R _).mp hmem with ⟨hs, hts⟩
      exact (hs.sum_le_tsum (Finset.range N) fun k _ ↦
        mul_nonneg (sq_nonneg _) (by positivity)).trans hts
    have hPE_le_PF : P.real E ≤ P.real F := by
      simp only [measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hEF_ae)
    let X : Ω → ℝ := fun ω ↦ Real.exp (- ∑ k ∈ Finset.range N, w k * Z' k ω ^ 2)
    have hX_meas : Measurable X := by
      dsimp [X]
      fun_prop
    have hX_int : Integrable X P := by
      refine Integrable.of_bound hX_meas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_one_iff.mpr ?_
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, w k * Z' k ω ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn k) (sq_nonneg _)
      linarith
    have hX_eq : ∫ ω, X ω ∂P = ∏ k ∈ Finset.range N, (1 + 2 * w k) ^ (-(1 / 2 : ℝ)) := by
      have hprod_eq : X = fun ω ↦ ∏ i : Fin N, Real.exp (-w i.val * Z' i.val ω ^ 2) := by
        ext ω
        dsimp [X]
        rw [Fin.prod_univ_eq_prod_range (fun k ↦ Real.exp (-w k * Z' k ω ^ 2)),
          ← Real.exp_sum, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hprod_eq]
      have hind_fin : iIndepFun (fun i : Fin N ↦ Z' i.val) P :=
        hind'.precomp Fin.val_injective
      have hind_exp : iIndepFun (fun (i : Fin N) ω ↦ Real.exp (-w i.val * Z' i.val ω ^ 2)) P := by
        simpa only [Function.comp_def] using
          hind_fin.comp (fun (i : Fin N) (x : ℝ) ↦ Real.exp (-w i.val * x ^ 2)) fun i ↦ by fun_prop
      have haesm_fac : ∀ i : Fin N,
          AEStronglyMeasurable (fun ω ↦ Real.exp (-w i.val * Z' i.val ω ^ 2)) P := fun i ↦ by
        have hm := hZ'_meas i.val
        fun_prop
      have hprod_int : (∫ ω, ∏ i : Fin N, Real.exp (-w i.val * Z' i.val ω ^ 2) ∂P) =
          ∏ i : Fin N, ∫ ω, Real.exp (-w i.val * Z' i.val ω ^ 2) ∂P := by
        simpa only [Finset.prod_apply] using hind_exp.integral_prod_eq_prod_integral haesm_fac
      rw [hprod_int, Fin.prod_univ_eq_prod_range
        (fun k ↦ ∫ ω, Real.exp (-w k * Z' k ω ^ 2) ∂P)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hmgf := mgf_mul_sq_gaussianReal (w := (1 : ℝ)) (t := -w k) (by linarith [hw_nn k])
      have hid : (fun ω ↦ Real.exp (-w k * Z' k ω ^ 2)) =
          (fun x : ℝ ↦ Real.exp ((-w k) * (1 * x ^ 2))) ∘ Z' k := by
        ext ω; simp
      have hcont : Continuous (fun x : ℝ ↦ Real.exp ((-w k) * (1 * x ^ 2))) := by fun_prop
      rw [hid, (hZ'_law k).integral_comp hcont.aestronglyMeasurable]
      change mgf (fun x : ℝ ↦ 1 * x ^ 2) (gaussianReal 0 1) (-w k) =
        (1 + 2 * w k) ^ (-(1 / 2 : ℝ))
      rw [hmgf]
      congr 1 <;> ring
    have hind_le : ∀ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω ≤ Real.exp (R ^ 2) * X ω := by
      intro ω
      by_cases hmem : ω ∈ F
      · rw [indicator_of_mem hmem]
        have hsum_le : (∑ k ∈ Finset.range N, w k * Z' k ω ^ 2) ≤ R ^ 2 := hmem
        have hexp_le : Real.exp (- R ^ 2) ≤ X ω := by
          dsimp [X]
          exact Real.exp_le_exp.mpr (by linarith)
        calc (1 : ℝ) = Real.exp (R ^ 2) * Real.exp (- R ^ 2) := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ Real.exp (R ^ 2) * X ω :=
                mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      · rw [indicator_of_notMem hmem]
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hPF_le_int : P.real F ≤ Real.exp (R ^ 2) * ∫ ω, X ω ∂P := by
      rw [← integral_indicator_one hF_meas]
      exact (integral_mono ((integrable_const (1 : ℝ)).indicator hF_meas) (hX_int.const_mul _)
        hind_le).trans_eq (integral_const_mul _ _)
    have hprod_rpow : (∏ k ∈ Finset.range N, (1 + 2 * w k) ^ (-(1 / 2 : ℝ))) ≤
        (1 + 2 * ∑ k ∈ Finset.range N, w k) ^ (-(1 / 2 : ℝ)) := by
      rw [prod_rpow_eq_rpow_prod (fun k ↦ by linarith [hw_nn k])]
      refine Real.rpow_le_rpow_of_nonpos ?_ (one_add_two_mul_sum_le_prod hw_nn) (by norm_num)
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, w k := Finset.sum_nonneg fun k _ ↦ hw_nn k
      linarith
    calc P.real E ≤ P.real F := hPE_le_PF
      _ ≤ Real.exp (R ^ 2) * ∫ ω, X ω ∂P := hPF_le_int
      _ = Real.exp (R ^ 2) * ∏ k ∈ Finset.range N, (1 + 2 * w k) ^ (-(1 / 2 : ℝ)) := by rw [hX_eq]
      _ ≤ Real.exp (R ^ 2) * (1 + 2 * ∑ k ∈ Finset.range N, w k) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_rpow (Real.exp_pos _).le
  have htend_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, w k) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    by_contra! h
    refine hdiv (summable_of_sum_range_le (c := B) hw_nn fun n ↦ ?_)
    obtain ⟨a, hna, haB⟩ := h n
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hna)
      fun k _ _ ↦ hw_nn k).trans haB.le
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ Real.exp (R ^ 2) * (1 + 2 * ∑ k ∈ Finset.range N, w k) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + 2 * ∑ k ∈ Finset.range N, w k) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_const_nhds.pos_mul_atTop zero_lt_two htend_sum)
    have h2 : Tendsto (fun N : ℕ ↦ (1 + 2 * ∑ k ∈ Finset.range N, w k) ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1
    simpa using tendsto_const_nhds.mul h2
  have hle0 : P.real E ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend_rhs hbound_N
  exact le_antisymm hle0 measureReal_nonneg

/-- **Sobolev Ellipsoid Null-Measure Theorem (Polynomial Spectral Decay Specialization)**:
if `lam` has polynomial decay `IsPolyDecay lam α c₁ c₂` with `0 < α` and `α ≤ β`, then for any
`R : ℝ`, `karhunenLoeve ψ 0 lam Z` assigns probability `0` to `ψ.sobolevEllipsoid β R`. -/
theorem measureReal_karhunenLoeve_mem_sobolevEllipsoid_eq_zero_of_isPolyDecay {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ≥0} {α c₁ c₂ : ℝ}
    (hα : 0 < α) (hlam : IsPolyDecay lam α c₁ c₂)
    {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P)
    {β : ℝ} (hβ : α ≤ β) (R : ℝ) :
    P.real {ω | karhunenLoeve ψ 0 lam Z ω ∈ ψ.sobolevEllipsoid β R} = 0 := by
  have hlam_sum : Summable (fun k : ℕ ↦ (lam k : ℝ)) :=
    NNReal.summable_coe.mpr (hlam.summable hα)
  rcases (isPolyDecay_iff lam α c₁ c₂).mp hlam with ⟨hc₁, _, hlam_bd⟩
  refine measureReal_karhunenLoeve_mem_sobolevEllipsoid_eq_zero ψ hlam_sum hind hZ β R ?_
  intro hsum
  have hnot : ¬ Summable (fun k : ℕ ↦ c₁ * ((k + 1 : ℝ) ^ (-1 : ℝ))) := by
    intro h1
    have h2 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-1 : ℝ))) := by
      have hmul := h1.mul_left c₁⁻¹
      refine hmul.congr fun k ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
    have hnat : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℝ)) :=
      (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using h2)
    rw [Real.summable_nat_rpow] at hnat
    exact lt_irrefl (-1 : ℝ) hnat
  refine hnot (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hc₁.le (by positivity))
    (fun k ↦ ?_) hsum)
  have hk_pos : (0 : ℝ) < k + 1 := by positivity
  have hk_ge : (1 : ℝ) ≤ k + 1 := by linarith
  calc c₁ * ((k + 1 : ℝ) ^ (-1 : ℝ))
      = c₁ * ((k + 1 : ℝ) ^ (2 * β) * ((k + 1 : ℝ) ^ (-1 - 2 * β))) := by
          rw [← Real.rpow_add hk_pos]
          congr 2
          ring
    _ ≤ c₁ * ((k + 1 : ℝ) ^ (2 * β) * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by
          gcongr
    _ = ((k + 1 : ℝ) ^ (2 * β)) * (c₁ * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by ring
    _ ≤ ((k + 1 : ℝ) ^ (2 * β)) * (lam k : ℝ) :=
          mul_le_mul_of_nonneg_left (hlam_bd k).1 (by positivity)

/-- Sub-critical tail concentration for the weighted Sobolev norm of a centered Karhunen–Loève
series when `∑' k, (k + 1)^(2β) λ_k < ∞`. -/
theorem measureReal_karhunenLoeve_sobolevNormSq_gt_le {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ≥0}
    (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ)))
    {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P)
    {β M t : ℝ} (hw_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (2 * β)) * (lam k : ℝ)))
    (hM0 : 0 ≤ M) (hM : ∀ k : ℕ, ((k + 1 : ℝ) ^ (2 * β)) * (lam k : ℝ) ≤ M) (ht : 0 < t) :
    let w : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) ^ (2 * β)) * (lam k : ℝ)
    let S : ℝ := ∑' k : ℕ, w k
    let S₂ : ℝ := ∑' k : ℕ, w k ^ 2
    P.real {ω | karhunenLoeve ψ 0 lam Z ω ∉ ψ.sobolevEllipsoid β √(S + t)} ≤
      Real.exp (-t ^ 2 / (4 * (S₂ + t * M))) := by
  intro w S S₂
  have := hind.isProbabilityMeasure
  let G : Ω → H := karhunenLoeve ψ 0 lam Z
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg (by positivity) (lam k).coe_nonneg
  have hS_nn : 0 ≤ S := tsum_nonneg hw_nn
  have hS₂_sum : Summable (fun k : ℕ ↦ w k ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg (w k)) (fun k ↦ ?_) (hw_sum.mul_left M)
    nlinarith [hw_nn k, hM k]
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun k ↦ sq_nonneg (w k)
  by_cases hzero : ∀ k : ℕ, w k = 0
  · have hlam0 : ∀ k : ℕ, (lam k : ℝ) = 0 := fun k ↦ by
      have hk := hzero k
      have hpos : (0 : ℝ) < (k + 1 : ℝ) ^ (2 * β) := by positivity
      exact (mul_eq_zero.mp hk).resolve_left hpos.ne'
    have hG0 : ∀ ω : Ω, G ω ∈ ψ.sobolevEllipsoid β √(S + t) := by
      intro ω
      have hG_eq : G ω = 0 := by
        dsimp only [G]
        rw [karhunenLoeve_def, zero_add]
        have hzero_seq : (fun k : ℕ ↦ √(lam k : ℝ) * Z k ω) = 0 := by
          ext k
          simp [hlam0 k]
        rw [hzero_seq, hilbertSeries_zero]
      exact hG_eq.symm ▸ ψ.zero_mem_sobolevEllipsoid β √(S + t)
    have hsub : {ω | G ω ∉ ψ.sobolevEllipsoid β √(S + t)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hω (hG0 ω)
    rw [hsub, measureReal_empty]
    exact (Real.exp_pos _).le
  · push Not at hzero
    obtain ⟨k₀, hk₀_ne⟩ := hzero
    have hk₀_pos : 0 < w k₀ := lt_of_le_of_ne (hw_nn k₀) hk₀_ne.symm
    have hR_sq : √(S + t) ^ 2 = S + t := Real.sq_sqrt (by linarith)
    let E : ℕ → Set Ω := fun N ↦
      {ω | S + t < ∑ k ∈ Finset.range (N + (k₀ + 1)), w k * Z k ω ^ 2}
    have hE_mono : Monotone E := by
      intro N₁ N₂ hN ω hω
      simp only [E, mem_ofPred_eq] at hω ⊢
      have hsub : Finset.range (N₁ + (k₀ + 1)) ⊆ Finset.range (N₂ + (k₀ + 1)) :=
        Finset.range_mono (by omega)
      exact hω.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        mul_nonneg (hw_nn k) (sq_nonneg _))
    have hae_coord : ∀ᵐ ω ∂P, ∀ k : ℕ,
        ⟪ψ k, G ω⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * β)) = w k * Z k ω ^ 2 := by
      filter_upwards [ae_all_iff.mpr fun k ↦ karhunenLoeve_inner_basis_ae ψ 0 hlam hZ k]
        with ω hω k
      dsimp only [G]
      rw [real_inner_comm _ (ψ k), hω k, inner_zero_left, zero_add, mul_pow,
        Real.sq_sqrt (lam k).coe_nonneg]
      dsimp [w]
      ring
    have hae_sub : ∀ᵐ ω ∂P,
        ω ∈ {ω | G ω ∉ ψ.sobolevEllipsoid β √(S + t)} → ω ∈ ⋃ N : ℕ, E N := by
      filter_upwards [hae_coord] with ω hω hnot
      rw [HilbertBasis.mem_sobolevEllipsoid_iff] at hnot
      push Not at hnot
      have hf_nn : ∀ k : ℕ, 0 ≤ w k * Z k ω ^ 2 := fun k ↦ mul_nonneg (hw_nn k) (sq_nonneg _)
      have hnot_all : ¬ ∀ n : ℕ, (∑ k ∈ Finset.range n, w k * Z k ω ^ 2) ≤ S + t := by
        intro hall
        have hs : Summable (fun k : ℕ ↦ ⟪ψ k, G ω⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * β))) :=
          summable_of_sum_range_le (fun k ↦ by rw [hω k]; exact hf_nn k) fun n ↦ by
            simpa only [hω] using hall n
        have hts : (∑' k : ℕ, ⟪ψ k, G ω⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * β))) ≤ √(S + t) ^ 2 := by
          rw [hR_sq]
          exact le_of_tendsto hs.hasSum.tendsto_sum_nat
            (Filter.Eventually.of_forall fun n ↦ by simpa only [hω] using hall n)
        exact (not_le_of_gt (hnot hs)) hts
      push Not at hnot_all
      obtain ⟨n, hn⟩ := hnot_all
      refine mem_iUnion.mpr ⟨n, ?_⟩
      simp only [E, mem_ofPred_eq]
      have hsub : Finset.range n ⊆ Finset.range (n + (k₀ + 1)) := Finset.range_mono (by omega)
      exact hn.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hf_nn k)
    have hE_bound : ∀ N : ℕ, P.real (E N) ≤ Real.exp (-t ^ 2 / (4 * (S₂ + t * M))) := by
      intro N
      let K : ℕ := N + (k₀ + 1)
      let γ : Fin K → ℝ := fun i ↦ w i.val
      have hγ_nn : ∀ i : Fin K, 0 ≤ γ i := fun i ↦ hw_nn i.val
      have hγ_norm_pos : 0 < ‖γ‖ := by
        let i₀ : Fin K := ⟨k₀, by omega⟩
        have h1 : ‖γ i₀‖ ≤ ‖γ‖ := norm_le_pi_norm γ i₀
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn k₀)] at h1
        exact hk₀_pos.trans_le h1
      have hγ_norm_le : ‖γ‖ ≤ M := by
        have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
        rw [pi_norm_le_iff_of_nonneg hM0]
        intro i
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn i.val)]
        exact hM i.val
      have hind_fin : iIndepFun (fun i : Fin K ↦ Z i.val) P :=
        hind.precomp Fin.val_injective
      have hZ_fin : ∀ i : Fin K, HasLaw (Z i.val) (gaussianReal 0 1) P := fun i ↦ hZ i.val
      have hsub_EN : E N ⊆ {ω | ∑ i : Fin K, γ i * (Z i.val ω ^ 2 - 1) ≥ t} := by
        intro ω hω
        simp only [E, mem_ofPred_eq, ge_iff_le] at hω ⊢
        have hsum_eq : (∑ i : Fin K, γ i * (Z i.val ω ^ 2 - 1)) =
            (∑ k ∈ Finset.range K, w k * Z k ω ^ 2) - ∑ k ∈ Finset.range K, w k := by
          rw [← Fin.sum_univ_eq_sum_range (fun k ↦ w k * Z k ω ^ 2),
            ← Fin.sum_univ_eq_sum_range w, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [γ]; ring
        rw [hsum_eq]
        have hhead_le : ∑ k ∈ Finset.range K, w k ≤ S :=
          hw_sum.sum_le_tsum (Finset.range K) fun k _ ↦ hw_nn k
        linarith
      have htail_fin := hind_fin.measureReal_sum_mul_gaussianReal_sq_sub_one_ge_le hZ_fin hγ_nn ht
        hγ_norm_pos
      refine (measureReal_mono hsub_EN).trans (htail_fin.trans ?_)
      refine Real.exp_le_exp.mpr ?_
      have hsum_sq_le : ∑ i : Fin K, γ i ^ 2 ≤ S₂ := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ w k ^ 2)]
        exact hS₂_sum.sum_le_tsum (Finset.range K) fun k _ ↦ sq_nonneg (w k)
      have hden_pos : 0 < 4 * (∑ i : Fin K, γ i ^ 2 + t * ‖γ‖) := by positivity
      have hden_le : 4 * (∑ i : Fin K, γ i ^ 2 + t * ‖γ‖) ≤ 4 * (S₂ + t * M) := by gcongr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le
    have htend_union : Tendsto (fun N : ℕ ↦ P.real (E N)) atTop (𝓝 (P.real (⋃ N : ℕ, E N))) := by
      have h1 := tendsto_measure_iUnion_atTop (μ := P) hE_mono
      have h2 := (ENNReal.continuousAt_toReal (measure_ne_top P (⋃ N : ℕ, E N))).tendsto.comp h1
      simpa only [measureReal_def, Function.comp_def] using h2
    have hunion_le : P.real (⋃ N : ℕ, E N) ≤ Real.exp (-t ^ 2 / (4 * (S₂ + t * M))) :=
      le_of_tendsto htend_union (Filter.Eventually.of_forall hE_bound)
    have hmono_ae : P.real {ω | G ω ∉ ψ.sobolevEllipsoid β √(S + t)} ≤ P.real (⋃ N : ℕ, E N) := by
      simp only [measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
    exact hmono_ae.trans hunion_le

/-- Finite-mode tail concentration for a `K`-mode Karhunen–Loève partial sum exiting a Sobolev
ellipsoid of radius `√(S_K + t)`. -/
theorem measureReal_karhunenLoevePartial_notMem_sobolevEllipsoid_le {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ≥0)
    {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P)
    (K : ℕ) {β M t : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k < K, ((k + 1 : ℝ) ^ (2 * β)) * (lam k : ℝ) ≤ M) (ht : 0 < t) :
    let w : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) ^ (2 * β)) * (lam k : ℝ)
    let SK : ℝ := ∑ k ∈ Finset.range K, w k
    let SK₂ : ℝ := ∑ k ∈ Finset.range K, w k ^ 2
    P.real {ω | karhunenLoevePartial ψ 0 lam Z K ω ∉ ψ.sobolevEllipsoid β √(SK + t)} ≤
      Real.exp (-t ^ 2 / (4 * (SK₂ + t * M))) := by
  intro w SK SK₂
  have := hind.isProbabilityMeasure
  let GK : Ω → H := karhunenLoevePartial ψ 0 lam Z K
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg (by positivity) (lam k).coe_nonneg
  have hSK_nn : 0 ≤ SK := Finset.sum_nonneg fun k _ ↦ hw_nn k
  have hR_sq : √(SK + t) ^ 2 = SK + t := Real.sq_sqrt (by linarith)
  have hmem_iff : ∀ ω : Ω,
      GK ω ∈ ψ.sobolevEllipsoid β √(SK + t) ↔
        (∑ k ∈ Finset.range K, w k * Z k ω ^ 2) ≤ SK + t := by
    intro ω
    rw [HilbertBasis.mem_sobolevEllipsoid_iff, hR_sq]
    have hterm : (fun k : ℕ ↦ ⟪ψ k, GK ω⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * β))) =
        fun k : ℕ ↦ if k < K then w k * Z k ω ^ 2 else 0 := by
      ext k
      rw [real_inner_comm (GK ω) (ψ k), inner_karhunenLoevePartial_basis ψ 0 lam Z K ω k,
        inner_zero_left, zero_add]
      split_ifs
      · rw [mul_pow, Real.sq_sqrt (lam k).coe_nonneg]
        dsimp [w]
        ring
      · simp
    rw [hterm]
    have hsum : Summable (fun k : ℕ ↦ if k < K then w k * Z k ω ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hk
    have htsum : (∑' k : ℕ, if k < K then w k * Z k ω ^ 2 else 0) =
        ∑ k ∈ Finset.range K, w k * Z k ω ^ 2 := by
      rw [tsum_eq_sum (s := Finset.range K) fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hk]
      exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_range.mp hk) h
    rw [htsum]
    exact and_iff_right hsum
  by_cases hzero : ∀ k < K, w k = 0
  · have hsub : {ω | GK ω ∉ ψ.sobolevEllipsoid β √(SK + t)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, hmem_iff, not_le, mem_empty_iff_false, iff_false, not_lt]
      have h0 : ∑ k ∈ Finset.range K, w k * Z k ω ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hzero k (Finset.mem_range.mp hk), zero_mul]
      linarith
    rw [hsub, measureReal_empty]
    exact (Real.exp_pos _).le
  · push Not at hzero
    obtain ⟨k₀, hk₀_lt, hk₀_ne⟩ := hzero
    have hk₀_pos : 0 < w k₀ := lt_of_le_of_ne (hw_nn k₀) hk₀_ne.symm
    let γ : Fin K → ℝ := fun i ↦ w i.val
    have hγ_nn : ∀ i : Fin K, 0 ≤ γ i := fun i ↦ hw_nn i.val
    have hγ_norm_pos : 0 < ‖γ‖ := by
      let i₀ : Fin K := ⟨k₀, hk₀_lt⟩
      have h1 : ‖γ i₀‖ ≤ ‖γ‖ := norm_le_pi_norm γ i₀
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn k₀)] at h1
      exact hk₀_pos.trans_le h1
    have hγ_norm_le : ‖γ‖ ≤ M := by
      have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
      rw [pi_norm_le_iff_of_nonneg hM0]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn i.val)]
      exact hM i.val i.isLt
    have hind_fin : iIndepFun (fun i : Fin K ↦ Z i.val) P :=
      hind.precomp Fin.val_injective
    have hZ_fin : ∀ i : Fin K, HasLaw (Z i.val) (gaussianReal 0 1) P := fun i ↦ hZ i.val
    have hsub : {ω | GK ω ∉ ψ.sobolevEllipsoid β √(SK + t)} ⊆
        {ω | ∑ i : Fin K, γ i * (Z i.val ω ^ 2 - 1) > t} := by
      intro ω hω
      simp only [mem_ofPred_eq, hmem_iff, not_le, gt_iff_lt] at hω ⊢
      have hsum_eq : (∑ i : Fin K, γ i * (Z i.val ω ^ 2 - 1)) =
          (∑ k ∈ Finset.range K, w k * Z k ω ^ 2) - SK := by
        dsimp only [SK]
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ w k * Z k ω ^ 2) K,
          ← Fin.sum_univ_eq_sum_range w K, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [γ]; ring
      linarith
    have htail_fin := hind_fin.measureReal_sum_mul_gaussianReal_sq_sub_one_gt_le hZ_fin hγ_nn ht
      hγ_norm_pos
    refine (measureReal_mono hsub).trans (htail_fin.trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have hsum_sq_eq : ∑ i : Fin K, γ i ^ 2 = SK₂ :=
      Fin.sum_univ_eq_sum_range (fun k ↦ w k ^ 2) K
    rw [hsum_sq_eq]
    have hden_pos : 0 < 4 * (SK₂ + t * ‖γ‖) := by positivity
    have hden_le : 4 * (SK₂ + t * ‖γ‖) ≤ 4 * (SK₂ + t * M) := by gcongr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le

end SobolevMeasureDichotomy

end ProbabilityTheory
