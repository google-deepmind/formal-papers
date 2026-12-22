module

public import PaperLib.Combinatorics.BohrRank.CompactSumsets

import Mathlib.Combinatorics.HalesJewett
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier Stability and Combinatorial Brauer Lemma for Commuting Endomorphisms

This module provides two core ingredients for the compact partition Brauer theorem:

1. **Fourier stability of the Brauer correlation integral**: for a compact Hausdorff Borel
   additive abelian group `K`, finite-index continuous endomorphisms `φ₁, φ₂ : K →ₜ+ K` with
   `φ₁.range.index ≤ m₁`, and an a.e. strongly measurable `[0, 1]`-valued function `g : K → ℝ`,
   strict positivity of the zero-shift correlation integral
   `c ≤ ∫ v, ∫ u, g (φ₂ v) * g u * g (u + φ₁ v) ∂μ_K ∂μ_K` forces the positivity locus
   `{w : K | 0 < ∫ v, ∫ u, g (φ₂ v) * g (w + u) * g (u + φ₁ v) ∂μ_K ∂μ_K}` to contain a
   Bohr-`(⌊36 * m₁ / c ^ 2⌋₊, c / 3)` set.
2. **Algebraic combinatorial Brauer lemma**: for any additive abelian group `K`, commuting
   endomorphisms `φ₁, φ₂ : K →+ K`, and `r`-coloring `c : K → Fin r` (`r > 0`), repeated
   application of the multidimensional Hales--Jewett theorem produces a uniform dimension
   `brauerDim r > 0` such that every offset-tuple pair `(u₀, y) ∈ K × (Fin (brauerDim r) → K)`
   admits a disjoint-support pattern evaluating to a monochromatic triple
   `φ₂ v`, `u`, `u + φ₁ v`.

## Main declarations

- `TopologicalAddGroup.containsBohrSetOfRank_brauer_integral_of_zero_pos`:
  Fourier stability of the Brauer correlation integral from positivity at `0`.
- `AddCommGroup.iterAddHom`, `AddCommGroup.iterAddHom_zero`, `AddCommGroup.iterAddHom_succ`,
  `AddCommGroup.iterAddHom_comp_comm`: iterated additive endomorphisms and commutativity.
- `AddCommGroup.brauerDim`, `AddCommGroup.brauerDim_pos`:
  uniform Hales--Jewett dimension threshold for the algebraic combinatorial Brauer lemma.
- `AddCommGroup.exists_brauer_triple_at_dim`, `AddCommGroup.exists_brauer_triple_of_comm`:
  algebraic combinatorial Brauer lemma for commuting endomorphisms.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

/-! ### 1. Fourier Stability of the Brauer Correlation Integral -/

namespace TopologicalAddGroup

section FourierStability

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma brauerInner_eq_haarRealConv {g : K → ℝ} (φ₁ φ₂ : K →ₜ+ K) (w v : K) :
    (∫ u, g (φ₂ v) * g (w + u) * g (u + φ₁ v) ∂(addHaarProb K)) =
      g (φ₂ v) * haarRealConv g (fun x ↦ g (-x)) (w - φ₁ v) := by
  simp_rw [mul_assoc, integral_const_mul]; congr 1; rw [haarRealConv_def]
  conv_rhs => rw [← integral_addHaarProb_add_left w]
  exact integral_congr_ae <| Eventually.of_forall fun u ↦ by
    dsimp only; rw [show -(w - φ₁ v - (w + u)) = u + φ₁ v by abel]

private lemma integral_norm_sq_le_one_of_ae_norm_le_one {f : K → ℂ}
    (hf : MemLp f 2 (addHaarProb K)) (hb : ∀ᵐ x ∂(addHaarProb K), ‖f x‖ ≤ 1) :
    (∫ x, ‖f x‖ ^ 2 ∂(addHaarProb K)) ≤ 1 :=
  (integral_mono_ae (hf.integrable_norm_pow (by norm_num)) (integrable_const 1)
    (hb.mono fun _ hx ↦ by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2)).trans (by simp)

private lemma integrable_comp_finiteIndex_of_Icc [T2Space K] {g : K → ℝ}
    (hg_meas : AEStronglyMeasurable g (addHaarProb K))
    (hg_Icc : ∀ᵐ x ∂(addHaarProb K), g x ∈ Set.Icc (0 : ℝ) 1) (φ : K →ₜ+ K)
    [φ.toAddMonoidHom.range.FiniteIndex] :
    MemLp (fun v ↦ (g (φ v) : ℂ)) 2 (addHaarProb K) ∧
      (∀ᵐ v ∂(addHaarProb K), ‖(g (φ v) : ℂ)‖ ≤ 1) := by
  have hqmp := quasiMeasurePreserving_of_finiteIndex φ
  have hIcc : ∀ᵐ v ∂(addHaarProb K), g (φ v) ∈ Set.Icc (0 : ℝ) 1 := hqmp.ae hg_Icc
  refine ⟨Complex.ofRealCLM.comp_memLp'
    (memLp_of_bounded hIcc (hg_meas.comp_quasiMeasurePreserving hqmp) 2),
    hIcc.mono fun _ hv ↦ by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1] using hv.2⟩

private lemma hasSum_brauer_integral [T2Space K] {g : K → ℝ}
    (hg_meas : AEStronglyMeasurable g (addHaarProb K))
    (hg_Icc : ∀ᵐ x ∂(addHaarProb K), g x ∈ Set.Icc (0 : ℝ) 1)
    (φ₁ φ₂ : K →ₜ+ K) [φ₂.toAddMonoidHom.range.FiniteIndex] (w : K) :
    HasSum (fun χ : PontryaginDual (Multiplicative K) ↦
        ((‖haarFourierCoeff (fun x ↦ (g x : ℂ)) χ‖ ^ 2 : ℝ) : ℂ) *
          haarFourierCoeff (fun v ↦ (g (φ₂ v) : ℂ))
            (compChar φ₁.toAddMonoidHom φ₁.continuous χ) *
          (χ (Multiplicative.ofAdd w) : ℂ))
      ((∫ v, ∫ u, g (φ₂ v) * g (w + u) * g (u + φ₁ v) ∂(addHaarProb K) ∂(addHaarProb K) : ℝ) :
        ℂ) := by
  classical
  let gC : K → ℂ := fun x ↦ (g x : ℂ); let gNegC : K → ℂ := fun x ↦ (g (-x) : ℂ)
  let F : K → ℂ := fun v ↦ (g (φ₂ v) : ℂ); let ψ := compChar φ₁.toAddMonoidHom φ₁.continuous
  have hg_lp := memLp_of_bounded hg_Icc hg_meas 2
  have hgC_lp : MemLp gC 2 (addHaarProb K) := Complex.ofRealCLM.comp_memLp' hg_lp
  have hgNegC_lp : MemLp gNegC 2 (addHaarProb K) := Complex.ofRealCLM.comp_memLp'
    (hg_lp.comp_measurePreserving (Measure.measurePreserving_neg (addHaarProb K)))
  obtain ⟨hF_lp, hF_bound⟩ := integrable_comp_finiteIndex_of_Icc hg_meas hg_Icc φ₂
  have hF_int : Integrable F (addHaarProb K) := hF_lp.integrable one_le_two
  have hcoeff_prod : ∀ χ, haarFourierCoeff gC χ * haarFourierCoeff gNegC χ =
      ((‖haarFourierCoeff gC χ‖ ^ 2 : ℝ) : ℂ) := fun χ ↦ by
    have hstar : haarFourierCoeff (fun x ↦ star (gC x)) χ⁻¹ = haarFourierCoeff gC χ⁻¹ :=
      haarFourierCoeff_congr_ae (Eventually.of_forall fun _ ↦ by simp [gC]) χ⁻¹
    rw [show haarFourierCoeff gNegC χ = star (haarFourierCoeff gC χ) by
        rw [haarFourierCoeff_neg gC χ, ← hstar, haarFourierCoeff_star, inv_inv],
      RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  let T : Set (PontryaginDual (Multiplicative K)) :=
    Function.support fun χ ↦ ‖haarFourierCoeff gC χ‖ ^ 2
  have : Countable T := (summable_norm_haarFourierCoeff_sq hgC_lp).countable_support.to_subtype
  let H : T → K → ℂ := fun χ v ↦ ((‖haarFourierCoeff gC χ.val‖ ^ 2 : ℝ) : ℂ) *
    (χ.val (Multiplicative.ofAdd w) : ℂ) * (F v * star ((ψ χ.val (Multiplicative.ofAdd v) : ℂ)))
  have hH_int : ∀ χ : T, Integrable (H χ) (addHaarProb K) := fun χ ↦ by
    have hmul : Integrable (fun v ↦ F v * star (haarCharacterCMap (ψ χ.val) v)) (addHaarProb K) :=
      hF_int.norm.mono' (hF_int.aestronglyMeasurable.mul
        (continuous_star.comp (haarCharacterCMap (ψ χ.val)).continuous).aestronglyMeasurable)
        (Eventually.of_forall fun v ↦ by
          rw [norm_mul, norm_star, haarCharacterCMap_apply, Circle.norm_coe, mul_one])
    simpa only [H, haarCharacterCMap_apply] using hmul.const_mul _
  have hF_norm_le : (∫ v, ‖F v‖ ∂(addHaarProb K)) ≤ 1 :=
    (integral_mono_ae hF_int.norm (integrable_const 1) hF_bound).trans (by simp)
  have hsum_int := hasSum_integral_of_summable_integral_norm hH_int <|
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun χ ↦ by
      have hnorm : (fun v ↦ ‖H χ v‖) = fun v ↦ ‖haarFourierCoeff gC χ.val‖ ^ 2 * ‖F v‖ := by
        ext v; simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq,
          Circle.norm_coe, mul_one, norm_star]
      rw [hnorm, integral_const_mul]; exact mul_le_of_le_one_right (sq_nonneg _) hF_norm_le)
      ((summable_norm_haarFourierCoeff_sq hgC_lp).subtype (· ∈ T))
  let Hfull : PontryaginDual (Multiplicative K) → K → ℂ := fun χ v ↦
    ((‖haarFourierCoeff gC χ‖ ^ 2 : ℝ) : ℂ) * (χ (Multiplicative.ofAdd w) : ℂ) *
      (F v * star ((ψ χ (Multiplicative.ofAdd v) : ℂ)))
  have htsum_eq : (fun v : K ↦ ∑' χ : T, H χ v) = fun v ↦
      ((g (φ₂ v) * haarRealConv g (fun x ↦ g (-x)) (w - φ₁ v) : ℝ) : ℂ) := by
    ext v
    have hsub : (∑' χ : T, H χ v) = ∑' χ, Hfull χ v :=
      tsum_subtype_eq_of_support_subset (s := T) (f := fun χ ↦ Hfull χ v) fun χ hχ ↦ by
        by_contra hnot; apply hχ
        have h0 : haarFourierCoeff gC χ = 0 := by
          simpa only [T, Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero, not_not]
            using hnot
        simp only [Hfull, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Complex.ofReal_zero, zero_mul]
    have hs_v : HasSum (fun χ ↦ Hfull χ v) (F v * haarConv gC gNegC (w - φ₁ v)) :=
      ((hasSum_haarConv hgC_lp hgNegC_lp (w - φ₁ v)).mul_left (F v)).congr_fun fun χ ↦ by
        have hchar : (χ (Multiplicative.ofAdd (w - φ₁ v)) : ℂ) =
            (χ (Multiplicative.ofAdd w) : ℂ) * star ((ψ χ (Multiplicative.ofAdd v) : ℂ)) := by
          rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, Circle.coe_mul,
            Circle.coe_inv_eq_conj, ← RCLike.star_def, compChar_apply]; rfl
        dsimp only [Hfull]; rw [hcoeff_prod χ, hchar]; ring
    rw [hsub, hs_v.tsum_eq, Complex.ofReal_mul, ofReal_haarRealConv]
  have hrhs_eq : (∫ v, ∑' χ : T, H χ v ∂(addHaarProb K)) =
      ((∫ v, ∫ u, g (φ₂ v) * g (w + u) * g (u + φ₁ v) ∂(addHaarProb K) ∂(addHaarProb K) : ℝ) :
        ℂ) := by
    rw [htsum_eq]
    have hint : (∫ v, ((g (φ₂ v) * haarRealConv g (fun x ↦ g (-x)) (w - φ₁ v) : ℝ) : ℂ)
        ∂(addHaarProb K)) =
        ((∫ v, g (φ₂ v) * haarRealConv g (fun x ↦ g (-x)) (w - φ₁ v) ∂(addHaarProb K) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hint]; congr 1
    exact integral_congr_ae <| Eventually.of_forall fun v ↦
      (brauerInner_eq_haarRealConv φ₁ φ₂ w v).symm
  have hH_eval : ∀ χ : T, (∫ v, H χ v ∂(addHaarProb K)) =
      ((‖haarFourierCoeff gC χ.val‖ ^ 2 : ℝ) : ℂ) * haarFourierCoeff F (ψ χ.val) *
        (χ.val (Multiplicative.ofAdd w) : ℂ) := fun χ ↦ by
    simp only [H, integral_const_mul]
    change _ * (∫ v, F v * star ((ψ χ.val (Multiplicative.ofAdd v) : ℂ)) ∂(addHaarProb K)) = _
    rw [← haarFourierCoeff_def F (ψ χ.val)]; ring
  rw [hrhs_eq] at hsum_int
  have hsum_sub : HasSum (fun χ : T ↦
      ((‖haarFourierCoeff gC χ.val‖ ^ 2 : ℝ) : ℂ) * haarFourierCoeff F (ψ χ.val) *
        (χ.val (Multiplicative.ofAdd w) : ℂ))
      ((∫ v, ∫ u, g (φ₂ v) * g (w + u) * g (u + φ₁ v) ∂(addHaarProb K) ∂(addHaarProb K) : ℝ) :
        ℂ) := by
    simpa only [hH_eval] using hsum_int
  refine (hasSum_subtype_iff_of_support_subset (s := T) (f := fun χ ↦
      ((‖haarFourierCoeff gC χ‖ ^ 2 : ℝ) : ℂ) * haarFourierCoeff F (ψ χ) *
        (χ (Multiplicative.ofAdd w) : ℂ)) ?_).mp hsum_sub
  intro χ hχ; by_contra hnot; apply hχ
  simp only [T, Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero, not_not] at hnot
  simp [hnot]

private lemma tsum_compl_fourier_tail_le {α : Type*} {f g b : α → ℝ}
    (hf_sum : Summable fun x ↦ f x ^ 2) (hg_sum : Summable fun x ↦ g x ^ 2)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_le : (∑' x, f x ^ 2) ≤ 1) {m₁ : ℕ} (hm₁ : 0 < m₁) (hg_le : (∑' x, g x ^ 2) ≤ m₁)
    (Λ : Finset α) {c : ℝ} (hc : 0 < c) (hΛ : ∀ x ∉ Λ, f x ≤ c / (6 * Real.sqrt m₁))
    (hb_nonneg : ∀ x, 0 ≤ b x) (hb_le : ∀ x, b x ≤ 2) :
    (∑' x : ↑(Λ : Set α)ᶜ, f x.val ^ 2 * g x.val * b x.val) ≤ c / 3 := by
  have hm₁R : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hsqrt : 0 < Real.sqrt (m₁ : ℝ) := Real.sqrt_pos.mpr hm₁R
  have hdom : Summable fun x ↦ (c / (6 * (m₁ : ℝ))) * ((m₁ : ℝ) * f x ^ 2 + g x ^ 2) :=
    ((hf_sum.mul_left (m₁ : ℝ)).add hg_sum).mul_left _
  have hpt : ∀ x : ↑(Λ : Set α)ᶜ,
      f x.val ^ 2 * g x.val * b x.val ≤
          (c / (6 * (m₁ : ℝ))) * ((m₁ : ℝ) * f x.val ^ 2 + g x.val ^ 2) :=
    fun x ↦ by
      have ham : f x.val * g x.val ≤
          ((m₁ : ℝ) * f x.val ^ 2 + g x.val ^ 2) / (2 * Real.sqrt (m₁ : ℝ)) := by
        rw [le_div_iff₀ (mul_pos two_pos hsqrt)]
        have hsq := two_mul_le_add_sq (Real.sqrt (m₁ : ℝ) * f x.val) (g x.val)
        rw [mul_pow, Real.sq_sqrt hm₁R.le] at hsq
        exact (by ring : f x.val * g x.val * (2 * Real.sqrt (m₁ : ℝ)) =
          2 * (Real.sqrt (m₁ : ℝ) * f x.val) * g x.val).le.trans hsq
      rw [show f x.val ^ 2 * g x.val * b x.val = f x.val * b x.val * (f x.val * g x.val) by ring]
      refine (mul_le_mul (mul_le_mul (hΛ x.val x.property) (hb_le x.val) (hb_nonneg x.val)
          (by positivity)) ham
        (mul_nonneg (hf_nonneg x.val) (hg_nonneg x.val)) (by positivity)).trans_eq ?_
      have hsq : Real.sqrt (m₁ : ℝ) ^ 2 = (m₁ : ℝ) := Real.sq_sqrt hm₁R.le
      calc (c / (6 * Real.sqrt (m₁ : ℝ))) * 2 *
            (((m₁ : ℝ) * f x.val ^ 2 + g x.val ^ 2) / (2 * Real.sqrt (m₁ : ℝ)))
          = (c / (6 * (Real.sqrt (m₁ : ℝ) ^ 2))) * ((m₁ : ℝ) * f x.val ^ 2 + g x.val ^ 2) := by
            field_simp [hsqrt.ne']
        _ = (c / (6 * (m₁ : ℝ))) * ((m₁ : ℝ) * f x.val ^ 2 + g x.val ^ 2) := by rw [hsq]
  have hsub : Summable fun x : ↑(Λ : Set α)ᶜ ↦ f x.val ^ 2 * g x.val * b x.val :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hg_nonneg _))
      (hb_nonneg _)) hpt (hdom.subtype _)
  have hpos : 0 ≤ ∑ x ∈ Λ, (c / (6 * (m₁ : ℝ))) * ((m₁ : ℝ) * f x ^ 2 + g x ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg hc.le (by positivity)) (by positivity)
  calc (∑' x : ↑(Λ : Set α)ᶜ, f x.val ^ 2 * g x.val * b x.val)
      ≤ ∑' x : ↑(Λ : Set α)ᶜ, (c / (6 * (m₁ : ℝ))) * ((m₁ : ℝ) * f x.val ^ 2 + g x.val ^ 2) :=
          hsub.tsum_le_tsum hpt (hdom.subtype _)
    _ ≤ ∑' x, (c / (6 * (m₁ : ℝ))) * ((m₁ : ℝ) * f x ^ 2 + g x ^ 2) :=
          (le_add_of_nonneg_left hpos).trans_eq (hdom.sum_add_tsum_compl (s := Λ))
    _ = (c / (6 * (m₁ : ℝ))) * ((m₁ : ℝ) * (∑' x, f x ^ 2) + ∑' x, g x ^ 2) := by
          rw [tsum_mul_left, (hf_sum.mul_left (m₁ : ℝ)).tsum_add hg_sum, tsum_mul_left]
    _ ≤ (c / (6 * (m₁ : ℝ))) * ((m₁ : ℝ) * 1 + (m₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hf_le hm₁R.le) hg_le)
            (div_nonneg hc.le (by positivity))
    _ = c / 3 := by field_simp [hm₁R.ne']; norm_num

/-- **Fourier stability of the Brauer correlation integral**: if `g : K → ℝ` takes values in
`[0, 1]` a.e., `φ₁, φ₂ : K →ₜ+ K` have finite-index ranges with `φ₁.range.index ≤ m₁`, and the
Brauer correlation integral at `0` is at least `c > 0`, then `{w : K | 0 < ∫ v, ∫ u, ...}`
contains a Bohr-`(⌊36 * m₁ / c ^ 2⌋₊, c / 3)` set. -/
theorem containsBohrSetOfRank_brauer_integral_of_zero_pos [T2Space K]
    {m₁ : ℕ} (φ₁ φ₂ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
    [φ₂.toAddMonoidHom.range.FiniteIndex] (hm₁ : φ₁.toAddMonoidHom.range.index ≤ m₁)
    {g : K → ℝ} (hg_meas : AEStronglyMeasurable g (addHaarProb K))
    (hg_Icc : ∀ᵐ x ∂(addHaarProb K), g x ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    (hzero : c ≤ ∫ v, ∫ u, g (φ₂ v) * g u * g (u + φ₁ v) ∂(addHaarProb K) ∂(addHaarProb K)) :
    ContainsBohrSetOfRank ⌊36 * (m₁ : ℝ) / c ^ 2⌋₊ (c / 3)
      {w : K |
        0 < ∫ v, ∫ u, g (φ₂ v) * g (w + u) * g (u + φ₁ v) ∂(addHaarProb K) ∂(addHaarProb K)} := by
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le φ₁.toAddMonoidHom.range.index_pos hm₁
  have hm₁R : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁_pos
  let gC : K → ℂ := fun x ↦ (g x : ℂ); let F : K → ℂ := fun v ↦ (g (φ₂ v) : ℂ)
  let ψ := compChar φ₁.toAddMonoidHom φ₁.continuous
  let a : PontryaginDual (Multiplicative K) → ℂ := fun χ ↦ haarFourierCoeff F (ψ χ)
  have hgC_lp : MemLp gC 2 (addHaarProb K) :=
    Complex.ofRealCLM.comp_memLp' (memLp_of_bounded hg_Icc hg_meas 2)
  have hgC_bound : ∀ᵐ x ∂(addHaarProb K), ‖gC x‖ ≤ 1 := hg_Icc.mono fun _ hx ↦ by
    simpa [gC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hgC_L2_le := integral_norm_sq_le_one_of_ae_norm_le_one hgC_lp hgC_bound
  obtain ⟨hF_lp, hF_bound⟩ := integrable_comp_finiteIndex_of_Icc hg_meas hg_Icc φ₂
  have hF_L2_le := integral_norm_sq_le_one_of_ae_norm_le_one hF_lp hF_bound
  have ha_le_one : ∀ χ, ‖a χ‖ ≤ 1 := fun χ ↦ (norm_haarFourierCoeff_le_integral_norm F (ψ χ)).trans
    ((integral_mono_ae (hF_lp.integrable one_le_two).norm (integrable_const 1) hF_bound).trans
      (by simp))
  let θ : ℝ := c / (6 * Real.sqrt (m₁ : ℝ))
  have hθ : 0 < θ := div_pos hc (mul_pos (by norm_num) (Real.sqrt_pos.mpr hm₁R))
  let Λ := largeSpectrumFinset gC hgC_lp θ hθ
  have hΛ_card : Λ.card ≤ ⌊36 * (m₁ : ℝ) / c ^ 2⌋₊ := by
    have hc_le := card_largeSpectrumFinset_le_natFloor hgC_lp hθ hgC_bound
    have hdiv : 1 / θ ^ 2 = 36 * (m₁ : ℝ) / c ^ 2 := by
      simp only [θ, div_pow, mul_pow, Real.sq_sqrt hm₁R.le]
      field_simp [hc.ne', hm₁R.ne']; norm_num
    rwa [hdiv] at hc_le
  refine (containsBohrSetOfRank_def _ _ _).mpr ⟨div_pos hc (by norm_num), Λ, hΛ_card, ?_⟩
  intro w hw
  let R : K → ℝ := fun z ↦
    ∫ v, ∫ u, g (φ₂ v) * g (z + u) * g (u + φ₁ v) ∂(addHaarProb K) ∂(addHaarProb K)
  let term : PontryaginDual (Multiplicative K) → ℂ := fun χ ↦
    ((‖haarFourierCoeff gC χ‖ ^ 2 : ℝ) : ℂ) * a χ * ((χ (Multiplicative.ofAdd w) : ℂ) - 1)
  have hdiff_sum : HasSum term ((R w - R 0 : ℝ) : ℂ) := by
    have hsub := (hasSum_brauer_integral hg_meas hg_Icc φ₁ φ₂ w).sub
      (hasSum_brauer_integral hg_meas hg_Icc φ₁ φ₂ 0)
    simp only [← Complex.ofReal_sub] at hsub
    exact hsub.congr_fun fun χ ↦ by
      simp only [term, ofAdd_zero, map_one, Circle.coe_one, mul_one]; ring
  have hnorm_sum : Summable fun χ ↦ ‖term χ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun χ ↦ by
      have hcirc : ‖(χ (Multiplicative.ofAdd w) : ℂ) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [Circle.norm_coe, norm_one]; norm_num)
      simp only [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (ha_le_one χ) (sq_nonneg _)) hcirc
        (norm_nonneg _) (mul_nonneg (sq_nonneg _) zero_le_one)).trans_eq (by ring))
      ((summable_norm_haarFourierCoeff_sq hgC_lp).mul_left 2)
  have hmain_le : (∑ χ ∈ Λ, ‖term χ‖) ≤ c / 3 := by
    have hsum_le : (∑ χ ∈ Λ, ‖term χ‖) ≤ ∑ χ ∈ Λ, (c / 3) * ‖haarFourierCoeff gC χ‖ ^ 2 :=
      Finset.sum_le_sum fun χ hχ ↦ by
        simp only [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq]
        have hw_lt := (mem_bohrSet.mp hw) χ hχ
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (ha_le_one χ) (sq_nonneg _))
          hw_lt.le (norm_nonneg _) (mul_nonneg (sq_nonneg _) zero_le_one)).trans_eq (by ring)
    refine hsum_le.trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (((summable_norm_haarFourierCoeff_sq hgC_lp).sum_le_tsum _
      fun _ _ ↦ sq_nonneg _).trans ((tsum_norm_haarFourierCoeff_sq hgC_lp).trans_le hgC_L2_le))
      (div_nonneg hc.le (by norm_num))).trans_eq (mul_one _)
  have ha_sq_tsum : (∑' χ, ‖a χ‖ ^ 2) ≤ (m₁ : ℝ) := by
    refine (tsum_compChar_le_index_mul φ₁ (fun _ ↦ sq_nonneg _)
      (summable_norm_haarFourierCoeff_sq hF_lp)).trans ?_
    rw [tsum_norm_haarFourierCoeff_sq hF_lp]
    exact (mul_le_mul_of_nonneg_left hF_L2_le (Nat.cast_nonneg _)).trans
      (by rw [mul_one]; exact Nat.cast_le.mpr hm₁)
  have htail_le : (∑' χ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ, ‖term χ.val‖) ≤
      c / 3 := by
    have hnorm_eq : (fun χ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ ↦ ‖term χ.val‖) =
        fun χ ↦ ‖haarFourierCoeff gC χ.val‖ ^ 2 * ‖a χ.val‖ *
          ‖(χ.val (Multiplicative.ofAdd w) : ℂ) - 1‖ := by
      ext χ; simp only [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq]
    rw [hnorm_eq]
    have hb_le : ∀ χ : PontryaginDual (Multiplicative K),
        ‖(χ (Multiplicative.ofAdd w) : ℂ) - 1‖ ≤ 2 := fun χ ↦
      (norm_sub_le _ _).trans (by rw [Circle.norm_coe, norm_one]; norm_num)
    exact tsum_compl_fourier_tail_le (summable_norm_haarFourierCoeff_sq hgC_lp)
      (summable_compChar_of_finiteIndex φ₁ (fun _ ↦ sq_nonneg _)
        (summable_norm_haarFourierCoeff_sq hF_lp))
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      ((tsum_norm_haarFourierCoeff_sq hgC_lp).trans_le hgC_L2_le) hm₁_pos ha_sq_tsum Λ hc
      (fun χ hχ ↦ (not_le.mp ((mem_largeSpectrumFinset hgC_lp hθ).not.mp hχ)).le)
      (fun _ ↦ norm_nonneg _) hb_le
  have hdiff_le : |R w - R 0| ≤ 2 * c / 3 := calc
    |R w - R 0| = ‖∑' χ, term χ‖ := by rw [hdiff_sum.tsum_eq, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑' χ, ‖term χ‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = (∑ χ ∈ Λ, ‖term χ‖) +
          ∑' χ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ, ‖term χ.val‖ :=
        (hnorm_sum.sum_add_tsum_compl (s := Λ)).symm
    _ ≤ c / 3 + c / 3 := add_le_add hmain_le htail_le
    _ = 2 * c / 3 := by ring
  have hR0 : c ≤ R 0 := by simpa only [R, zero_add] using hzero
  change 0 < R w
  linarith [(abs_le.mp hdiff_le).1]

end FourierStability

end TopologicalAddGroup

/-! ### 2. Iterated Commuting Endomorphisms & Combinatorial Brauer Lemma -/

namespace AddCommGroup

section CombinatorialBrauer

/-- Iterated `n`-fold composition `φ^[n]` of an additive endomorphism `φ : K →+ K`. -/
@[expose] def iterAddHom {K : Type*} [AddCommGroup K] (φ : K →+ K) : ℕ → (K →+ K)
  | 0 => AddMonoidHom.id K | n + 1 => φ.comp (iterAddHom φ n)

/-- The `0`-th iterate of an additive endomorphism is the identity homomorphism. -/
@[simp] theorem iterAddHom_zero {K : Type*} [AddCommGroup K] (φ : K →+ K) :
    iterAddHom φ 0 = AddMonoidHom.id K := rfl

/-- The `(n + 1)`-st iterate of an additive endomorphism composes `φ` with the `n`-th iterate. -/
@[simp] theorem iterAddHom_succ {K : Type*} [AddCommGroup K] (φ : K →+ K) (n : ℕ) :
    iterAddHom φ (n + 1) = φ.comp (iterAddHom φ n) := rfl

/-- Commutativity of two additive endomorphisms passes to all iterates of the first. -/
theorem iterAddHom_comp_comm {K : Type*} [AddCommGroup K] {φ₁ φ₂ : K →+ K}
    (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) (n : ℕ) :
    (iterAddHom φ₁ n).comp φ₂ = φ₂.comp (iterAddHom φ₁ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterAddHom_succ, AddMonoidHom.comp_assoc, ih]
    rw [← AddMonoidHom.comp_assoc, hcomm, AddMonoidHom.comp_assoc]

private noncomputable def hjDim (α κ η : ℕ) : ℕ :=
  Classical.choose
    (Combinatorics.Subspace.exists_mono_in_high_dimension_fin (Fin α) (Fin κ) (Fin η))

private lemma hjDim_spec (α κ η : ℕ) (C : (Fin (hjDim α κ η) → Fin α) → Fin κ) :
    ∃ l : Combinatorics.Subspace (Fin η) (Fin α) (Fin (hjDim α κ η)), l.IsMono C :=
  Classical.choose_spec
    (Combinatorics.Subspace.exists_mono_in_high_dimension_fin (Fin α) (Fin κ) (Fin η)) C

/-- Dimension threshold `D(s)` for the `s`-color algebraic combinatorial Brauer lemma, defined
recursively via the multidimensional Hales--Jewett theorem with `D(0) = D(1) = 1` and
`D(s + 1) = HJ(s + 2, s + 1, D(s) + 1)` for `s ≥ 1`. -/
noncomputable def brauerDim : ℕ → ℕ
  | 0 => 1 | 1 => 1 | s + 1 => hjDim (s + 2) (s + 1) (brauerDim s + 1)

/-- The Brauer Hales--Jewett dimension threshold `brauerDim s` is strictly positive for every
`s : ℕ`. -/
theorem brauerDim_pos (s : ℕ) : 0 < brauerDim s := by
  cases s with
  | zero => exact zero_lt_one
  | succ s =>
    cases s with
    | zero => exact zero_lt_one
    | succ s =>
      by_contra h0; have hzero : brauerDim (s + 2) = 0 := Nat.eq_zero_of_not_pos h0
      obtain ⟨l, _⟩ := hjDim_spec (s + 3) (s + 2) (brauerDim (s + 1) + 1) (fun _ ↦ 0)
      obtain ⟨i, _⟩ := l.proper 0; exact Fin.elim0 (Fin.cast hzero i)

private def psiAddHom {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r m : ℕ) : K →+ K :=
  (iterAddHom φ₁ (r - m)).comp (iterAddHom φ₂ m)

private def thetaAddHom {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r m : ℕ) : K →+ K :=
  (iterAddHom φ₁ (r - 1 - m)).comp (iterAddHom φ₂ m)

private lemma comp_thetaAddHom_fst {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K)
    {r m : ℕ} (hm : m < r) : φ₁.comp (thetaAddHom φ₁ φ₂ r m) = psiAddHom φ₁ φ₂ r m := by
  simp only [thetaAddHom, psiAddHom, ← AddMonoidHom.comp_assoc]
  rw [show φ₁.comp (iterAddHom φ₁ (r - 1 - m)) = iterAddHom φ₁ (r - 1 - m + 1) from rfl,
    show r - 1 - m + 1 = r - m by omega]

private lemma comp_thetaAddHom_snd {K : Type*} [AddCommGroup K] {φ₁ φ₂ : K →+ K}
    (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) (r m : ℕ) :
    φ₂.comp (thetaAddHom φ₁ φ₂ r m) = psiAddHom φ₁ φ₂ r (m + 1) := by
  simp only [thetaAddHom, psiAddHom, ← AddMonoidHom.comp_assoc]
  rw [← iterAddHom_comp_comm hcomm (r - 1 - m), AddMonoidHom.comp_assoc,
    show r - 1 - m = r - (m + 1) by omega]; rfl

private def alphaAddHom {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r s ℓ : ℕ) :
    Fin (s + 1) → K →+ K := Fin.cases 0 fun b : Fin s ↦ psiAddHom φ₁ φ₂ r (ℓ + b.val)

private def betaAddHom {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r s ℓ : ℕ) :
    Fin (s + 1) → K →+ K := Fin.cases 0 fun b : Fin s ↦ psiAddHom φ₁ φ₂ r (ℓ + 1 + b.val)

private def gammaAddHom {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r s ℓ : ℕ) :
    Fin (s + 1) → K →+ K := Fin.cases 0 fun b : Fin s ↦ thetaAddHom φ₁ φ₂ r (ℓ + b.val)

private lemma comp_gammaAddHom_fst {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K)
    {r s ℓ : ℕ} (hℓ : ℓ + s ≤ r) (a : Fin (s + 1)) :
    φ₁.comp (gammaAddHom φ₁ φ₂ r s ℓ a) = alphaAddHom φ₁ φ₂ r s ℓ a :=
  Fin.cases (by simp [gammaAddHom, alphaAddHom]) (fun b ↦ by
    simp only [gammaAddHom, alphaAddHom, Fin.cases_succ]
    exact comp_thetaAddHom_fst φ₁ φ₂ (by omega)) a

private lemma comp_gammaAddHom_snd {K : Type*} [AddCommGroup K] {φ₁ φ₂ : K →+ K}
    (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) (r s ℓ : ℕ) (a : Fin (s + 1)) :
    φ₂.comp (gammaAddHom φ₁ φ₂ r s ℓ a) = betaAddHom φ₁ φ₂ r s ℓ a :=
  Fin.cases (by simp [gammaAddHom, betaAddHom]) (fun b ↦ by
    simp only [gammaAddHom, betaAddHom, Fin.cases_succ]
    rw [comp_thetaAddHom_snd hcomm r (ℓ + b.val)]; congr 1; omega) a

private lemma alphaAddHom_succ_eq_beta {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K)
    (r s ℓ : ℕ) (a : Fin (s + 1)) :
    alphaAddHom φ₁ φ₂ r s (ℓ + 1) a = betaAddHom φ₁ φ₂ r (s + 1) ℓ a.castSucc :=
  Fin.cases (by simp [alphaAddHom, betaAddHom]) (fun b ↦ by
    simp [alphaAddHom, betaAddHom, Fin.castSucc_succ, Fin.val_castSucc]) a

private lemma betaAddHom_succ_eq_beta {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K)
    (r s ℓ : ℕ) (a : Fin (s + 1)) :
    betaAddHom φ₁ φ₂ r s (ℓ + 1) a =
      betaAddHom φ₁ φ₂ r (s + 1) ℓ (Fin.cases 0 (fun b : Fin s ↦ b.succ.succ) a) :=
  Fin.cases (by simp [betaAddHom]) (fun b ↦ by
    simp only [betaAddHom, Fin.cases_succ, Fin.val_succ]; congr 1; omega) a

private lemma betaAddHom_one_eq_psi {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K)
    (r s ℓ : ℕ) : betaAddHom φ₁ φ₂ r (s + 1) ℓ 1 = psiAddHom φ₁ φ₂ r (ℓ + 1) := by
  have h1 : (1 : Fin (s + 2)) = (0 : Fin (s + 1)).succ := by ext; simp [Nat.mod_eq_of_lt]
  rw [h1, betaAddHom, Fin.cases_succ]; simp

private abbrev BrauerPattern (N r : ℕ) : Type :=
  Bool × (Fin N → Option (Fin r)) × (Fin N → Option (Fin r))

private def IsAdmissiblePattern (N r : ℕ) (p : BrauerPattern N r) : Prop :=
  (∀ j, ¬ ((p.2.1 j).isSome ∧ (p.2.2 j).isSome)) ∧
    (∃ j, (p.2.2 j).isSome) ∧ (p.1 = true ∨ ∃ j, (p.2.1 j).isSome)

private def evalOptPsi {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r : ℕ) :
    Option (Fin r) → K →+ K | none => 0 | some m => psiAddHom φ₁ φ₂ r m.val

private def evalOptTheta {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r : ℕ) :
    Option (Fin r) → K →+ K | none => 0 | some m => thetaAddHom φ₁ φ₂ r m.val

private def evalPatternU {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r N : ℕ)
    (p : BrauerPattern N r) (u₀ : K) (y : Fin N → K) : K :=
  (if p.1 then u₀ else 0) + ∑ j : Fin N, evalOptPsi φ₁ φ₂ r (p.2.1 j) (y j)

private def evalPatternV {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r N : ℕ)
    (p : BrauerPattern N r) (y : Fin N → K) : K :=
  ∑ j : Fin N, evalOptTheta φ₁ φ₂ r (p.2.2 j) (y j)

private lemma sum_subspace_eval {M : ℕ} {α η K : Type*} [Fintype η] [DecidableEq α]
    [DecidableEq η] [AddCommGroup K] (idx : Fin M → α ⊕ η) (f : Fin M → K →+ K)
    (h : η → K →+ K) (y : Fin M → K) (y' : η → K)
    (hy' : ∀ t, y' t = ∑ i : Fin M, if idx i = .inr t then y i else 0)
    (hleft0 : ∀ i a, idx i = .inl a → f i (y i) = 0)
    (hright : ∀ i t, idx i = .inr t → f i = h t) :
    (∑ i : Fin M, f i (y i)) = ∑ t : η, h t (y' t) := by
  have hsplit : (∑ i : Fin M, f i (y i)) =
      (∑ i : Fin M, match idx i with | .inl _ => f i (y i) | .inr _ => 0) +
        ∑ t : η, ∑ i : Fin M, if idx i = .inr t then f i (y i) else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by cases hi : idx i <;> simp
  have hl0 : (∑ i : Fin M, match idx i with | .inl _ => f i (y i) | .inr _ => 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      cases hi : idx i with | inl a => exact hleft0 i a hi | inr _ => rfl
  rw [hsplit, hl0, zero_add]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hy' t, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : idx i = .inr t <;> simp [hi, hright i t]

private lemma exists_admissiblePattern_base {K : Type*} [AddCommGroup K]
    (φ₁ φ₂ : K →+ K) (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) {r : ℕ} (hr : 1 ≤ r) (c : K → Fin r)
    (C : Finset (Fin r)) (hC : C.card ≤ 1) (u₀ : K) (y : Fin (brauerDim 1) → K)
    (h1 : ∀ w : Fin (brauerDim 1) → Fin 2,
      c (u₀ + ∑ j, alphaAddHom φ₁ φ₂ r 1 (r - 1) (w j) (y j)) ∈ C)
    (h2 : ∀ w : Fin (brauerDim 1) → Fin 2, (∃ j, w j ≠ 0) →
      c (∑ j, betaAddHom φ₁ φ₂ r 1 (r - 1) (w j) (y j)) ∈ C) :
    ∃ p : BrauerPattern (brauerDim 1) r, IsAdmissiblePattern (brauerDim 1) r p ∧
      c (φ₂ (evalPatternV φ₁ φ₂ r (brauerDim 1) p y)) =
        c (evalPatternU φ₁ φ₂ r (brauerDim 1) p u₀ y) ∧
      c (evalPatternU φ₁ φ₂ r (brauerDim 1) p u₀ y +
          φ₁ (evalPatternV φ₁ φ₂ r (brauerDim 1) p y)) =
        c (evalPatternU φ₁ φ₂ r (brauerDim 1) p u₀ y) := by
  let i0 : Fin (brauerDim 1) := ⟨0, brauerDim_pos 1⟩
  have huniv : (Finset.univ : Finset (Fin (brauerDim 1))) = {i0} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, i0]
    exact Nat.lt_one_iff.mp j.isLt
  let p : BrauerPattern (brauerDim 1) r :=
    (true, fun _ ↦ none, fun _ ↦ some ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)
  have hu_eq : evalPatternU φ₁ φ₂ r (brauerDim 1) p u₀ y = u₀ := by
    simp [evalPatternU, p, evalOptPsi]
  have hv_eq : evalPatternV φ₁ φ₂ r (brauerDim 1) p y = thetaAddHom φ₁ φ₂ r (r - 1) (y i0) := by
    simp only [evalPatternV, p, evalOptTheta, huniv, Finset.sum_singleton]
  have h10 : c u₀ ∈ C := by simpa [alphaAddHom] using h1 (fun _ ↦ 0)
  have h11 : c (u₀ + psiAddHom φ₁ φ₂ r (r - 1) (y i0)) ∈ C := by
    have hw := h1 (fun _ ↦ 1)
    rwa [show (∑ j : Fin (brauerDim 1), alphaAddHom φ₁ φ₂ r 1 (r - 1) 1 (y j)) =
        psiAddHom φ₁ φ₂ r (r - 1) (y i0) by
      rw [huniv, Finset.sum_singleton, show (1 : Fin 2) = (0 : Fin 1).succ by decide,
        alphaAddHom, Fin.cases_succ]; simp] at hw
  have h21 : c (psiAddHom φ₁ φ₂ r r (y i0)) ∈ C := by
    have hw := h2 (fun _ ↦ 1) ⟨i0, by decide⟩
    rwa [show (∑ j : Fin (brauerDim 1), betaAddHom φ₁ φ₂ r 1 (r - 1) 1 (y j)) =
        psiAddHom φ₁ φ₂ r r (y i0) by
      rw [huniv, Finset.sum_singleton, show (1 : Fin 2) = (0 : Fin 1).succ by decide,
        betaAddHom, Fin.cases_succ]; simp [show r - 1 + 1 + 0 = r by omega]] at hw
  have hc_eq : ∀ a ∈ C, ∀ b ∈ C, a = b := fun a ha b hb ↦ Finset.card_le_one.mp hC a ha b hb
  refine ⟨p, ⟨fun _ h ↦ by simp [p] at h, ⟨i0, by simp [p]⟩, Or.inl rfl⟩, ?_, ?_⟩
  · rw [hu_eq, hv_eq, ← AddMonoidHom.comp_apply, comp_thetaAddHom_snd hcomm r (r - 1),
      show r - 1 + 1 = r by omega]; exact hc_eq _ h21 _ h10
  · rw [hu_eq, hv_eq, ← AddMonoidHom.comp_apply,
      comp_thetaAddHom_fst φ₁ φ₂ (Nat.sub_lt hr zero_lt_one)]; exact hc_eq _ h11 _ h10

private lemma exists_admissiblePattern_aux {K : Type*} [AddCommGroup K]
    (φ₁ φ₂ : K →+ K) (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) {r : ℕ} (c : K → Fin r) :
    ∀ s : ℕ, 1 ≤ s → s ≤ r →
      ∀ (C : Finset (Fin r)) (_hC : C.card ≤ s) (u₀ : K) (y : Fin (brauerDim s) → K),
        (∀ w : Fin (brauerDim s) → Fin (s + 1),
          c (u₀ + ∑ j, alphaAddHom φ₁ φ₂ r s (r - s) (w j) (y j)) ∈ C) →
        (∀ w : Fin (brauerDim s) → Fin (s + 1), (∃ j, w j ≠ 0) →
          c (∑ j, betaAddHom φ₁ φ₂ r s (r - s) (w j) (y j)) ∈ C) →
        ∃ p : BrauerPattern (brauerDim s) r, IsAdmissiblePattern (brauerDim s) r p ∧
          c (φ₂ (evalPatternV φ₁ φ₂ r (brauerDim s) p y)) =
            c (evalPatternU φ₁ φ₂ r (brauerDim s) p u₀ y) ∧
          c (evalPatternU φ₁ φ₂ r (brauerDim s) p u₀ y +
              φ₁ (evalPatternV φ₁ φ₂ r (brauerDim s) p y)) =
            c (evalPatternU φ₁ φ₂ r (brauerDim s) p u₀ y) := by
  classical
  intro s
  induction s with
  | zero => intro h; exact absurd h (by omega)
  | succ s ih =>
    intro _ hsr C hC u₀ y h1 h2
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact exists_admissiblePattern_base φ₁ φ₂ hcomm hsr c C hC u₀ y h1 h2
    · let ℓ : ℕ := r - (s + 1)
      have hdim_eq : brauerDim (s + 1) = hjDim (s + 2) (s + 1) (brauerDim s + 1) := by
        cases s with | zero => exact absurd hs_pos (Nat.lt_irrefl 0) | succ _ => rfl
      let e := finCongr hdim_eq.symm
      let fcol : (Fin (brauerDim (s + 1)) → Fin (s + 2)) → Fin (s + 1) := fun w ↦
        Fin.castLE hC (C.equivFin ⟨c (u₀ + ∑ j, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (w j) (y j)), h1 w⟩)
      obtain ⟨l0, _, hl0⟩ := hjDim_spec (s + 2) (s + 1) (brauerDim s + 1)
        (fun v ↦ fcol (v ∘ e.symm))
      let l := l0.reindex (Equiv.refl _) (Equiv.refl _) e
      have hl_mono : ∀ w' : Fin (brauerDim s + 1) → Fin (s + 2),
          c (u₀ + ∑ j, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (l w' j) (y j)) =
            c (u₀ + ∑ j, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (l (fun _ ↦ 0) j) (y j)) := fun w' ↦
        Subtype.ext_iff.mp <| C.equivFin.injective <| Fin.castLE_injective hC <| by
          have hl_app : ∀ w, l w = l0 w ∘ e.symm := fun w ↦ by
            ext j; simp [l, Combinatorics.Subspace.reindex_apply]
          change fcol (l w') = fcol (l (fun _ ↦ 0))
          rw [hl_app w', hl_app (fun _ ↦ 0)]; exact (hl0 w').trans (hl0 (fun _ ↦ 0)).symm
      let fixedVal : Fin (brauerDim (s + 1)) → Fin (s + 2) := fun i ↦
        match l.idxFun i with | .inl a => a | .inr _ => 0
      let uStar : K := u₀ + ∑ i, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (fixedVal i) (y i)
      let y' : Fin (brauerDim s + 1) → K := fun t ↦
        ∑ i : Fin (brauerDim (s + 1)), if l.idxFun i = .inr t then y i else 0
      have hl_eval : ∀ w' : Fin (brauerDim s + 1) → Fin (s + 2),
          u₀ + ∑ i, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (l w' i) (y i) =
            uStar + ∑ t, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t) (y' t) := fun w' ↦ by
        have hsub : (∑ i, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (l w' i) (y i)) -
            (∑ i, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (fixedVal i) (y i)) =
            ∑ t, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t) (y' t) := by
          rw [← Finset.sum_sub_distrib]
          refine sum_subspace_eval l.idxFun
            (fun i ↦ alphaAddHom φ₁ φ₂ r (s + 1) ℓ (l w' i) -
              alphaAddHom φ₁ φ₂ r (s + 1) ℓ (fixedVal i))
            (fun t ↦ alphaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t)) y y' (fun _ ↦ rfl)
            (fun i a hi ↦ by simp [fixedVal, hi, Combinatorics.Subspace.apply_inl hi])
            (fun i t hi ↦ by simp [fixedVal, hi, Combinatorics.Subspace.apply_inr hi, alphaAddHom])
        rw [← hsub]; dsimp only [uStar]; abel
      let c₀ : Fin r := c uStar
      have hc₀_eq : ∀ w' : Fin (brauerDim s + 1) → Fin (s + 2),
          c (uStar + ∑ t, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t) (y' t)) = c₀ := fun w' ↦ by
        rw [← hl_eval w', hl_mono w', hl_eval (fun _ ↦ 0)]; simp [c₀, alphaAddHom]
      have hc₀_mem : c₀ ∈ C := by
        have hmem := h1 (l (fun _ ↦ 0))
        rwa [hl_eval (fun _ ↦ 0), show (∑ t, alphaAddHom φ₁ φ₂ r (s + 1) ℓ 0 (y' t)) = 0 by
          simp [alphaAddHom], add_zero] at hmem
      by_cases hcase : ∃ w' : Fin (brauerDim s + 1) → Fin (s + 2),
          (∃ t, w' t ≠ 0) ∧ c (∑ t, betaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t) (y' t)) = c₀
      · rcases hcase with ⟨w', ⟨t₀, ht₀⟩, hc_beta⟩
        let uMap : Fin (brauerDim (s + 1)) → Option (Fin r) := fun i ↦ match l.idxFun i with
          | .inl a => Fin.cases none (fun b : Fin (s + 1) ↦ some ⟨ℓ + b.val, by omega⟩) a
          | .inr _ => none
        let vMap : Fin (brauerDim (s + 1)) → Option (Fin r) := fun i ↦ match l.idxFun i with
          | .inl _ => none
          | .inr t => Fin.cases none (fun b : Fin (s + 1) ↦ some ⟨ℓ + b.val, by omega⟩) (w' t)
        let p : BrauerPattern (brauerDim (s + 1)) r := (true, uMap, vMap)
        have hvalid : IsAdmissiblePattern (brauerDim (s + 1)) r p := by
          refine ⟨fun i ⟨hu, hv⟩ ↦ ?_, ?_, Or.inl rfl⟩
          · cases hi : l.idxFun i <;> simp [p, uMap, vMap, hi] at hu hv
          · obtain ⟨i₀, hi₀⟩ := l.proper t₀; obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr ht₀
            refine ⟨i₀, ?_⟩; dsimp only [p, vMap]; rw [hi₀]; dsimp only
            rw [← hb, Fin.cases_succ]; rfl
        have hu_eq : evalPatternU φ₁ φ₂ r (brauerDim (s + 1)) p u₀ y = uStar :=
          congrArg (u₀ + ·) (Finset.sum_congr rfl fun i _ ↦ by
            cases hi : l.idxFun i with
            | inl a =>
              dsimp only [p, uMap, fixedVal]; rw [hi]; dsimp only
              cases a using Fin.cases with
              | zero => simp [evalOptPsi, alphaAddHom]
              | succ b => simp [evalOptPsi, alphaAddHom]
            | inr _ =>
              dsimp only [p, uMap, fixedVal]; rw [hi]; simp [evalOptPsi, alphaAddHom])
        have hv_eq : evalPatternV φ₁ φ₂ r (brauerDim (s + 1)) p y =
            ∑ t, gammaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t) (y' t) :=
          sum_subspace_eval l.idxFun (fun i ↦ evalOptTheta φ₁ φ₂ r (vMap i))
            (fun t ↦ gammaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t)) y y' (fun _ ↦ rfl)
            (fun i a hi ↦ by simp [vMap, hi, evalOptTheta])
            (fun i t hi ↦ by
              dsimp only [vMap]; rw [hi]; dsimp only
              cases hwt : w' t using Fin.cases with
              | zero => simp [evalOptTheta, gammaAddHom]
              | succ b => simp [evalOptTheta, gammaAddHom])
        have hφ₁v : φ₁ (evalPatternV φ₁ φ₂ r (brauerDim (s + 1)) p y) =
            ∑ t, alphaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t) (y' t) := by
          rw [hv_eq, map_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by
            rw [← AddMonoidHom.comp_apply, comp_gammaAddHom_fst φ₁ φ₂ (by omega)]
        have hφ₂v : φ₂ (evalPatternV φ₁ φ₂ r (brauerDim (s + 1)) p y) =
            ∑ t, betaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t) (y' t) := by
          rw [hv_eq, map_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by
            rw [← AddMonoidHom.comp_apply, comp_gammaAddHom_snd hcomm r (s + 1) ℓ]
        exact ⟨p, hvalid, by rw [hu_eq, hφ₂v, hc_beta], by rw [hu_eq, hφ₁v, hc₀_eq w']⟩
      · push Not at hcase
        let C' := C.erase c₀
        have hC' : C'.card ≤ s :=
          Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hc₀_mem).trans_le hC)
        let u'₀ : K := psiAddHom φ₁ φ₂ r (ℓ + 1) (y' 0)
        let y'' : Fin (brauerDim s) → K := fun t ↦ y' t.succ
        have hlift_beta : ∀ (w' : Fin (brauerDim s + 1) → Fin (s + 2)), (∃ t, w' t ≠ 0) →
            c (∑ t, betaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t) (y' t)) ∈ C' := fun w' hw' ↦ by
          refine Finset.mem_erase.mpr ⟨hcase w' hw', ?_⟩
          let W : Fin (brauerDim (s + 1)) → Fin (s + 2) := fun i ↦
            match l.idxFun i with | .inl _ => 0 | .inr t => w' t
          have hW_ne : ∃ i, W i ≠ 0 := by
            rcases hw' with ⟨t, ht⟩; obtain ⟨i, hi⟩ := l.proper t; exact ⟨i, by simp [W, hi, ht]⟩
          rw [← sum_subspace_eval l.idxFun (fun i ↦ betaAddHom φ₁ φ₂ r (s + 1) ℓ (W i))
            (fun t ↦ betaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t)) y y' (fun _ ↦ rfl)
            (fun i a hi ↦ by simp [W, hi, betaAddHom]) (fun i t hi ↦ by simp [W, hi])]
          exact h2 W hW_ne
        have h1' : ∀ w'' : Fin (brauerDim s) → Fin (s + 1),
            c (u'₀ + ∑ t, alphaAddHom φ₁ φ₂ r s (r - s) (w'' t) (y'' t)) ∈ C' := fun w'' ↦ by
          rw [show r - s = ℓ + 1 by omega]
          let w' : Fin (brauerDim s + 1) → Fin (s + 2) := Fin.cases 1 fun t ↦ (w'' t).castSucc
          have hsum_eq : u'₀ + ∑ t, alphaAddHom φ₁ φ₂ r s (ℓ + 1) (w'' t) (y'' t) =
              ∑ t, betaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t) (y' t) := by
            rw [Fin.sum_univ_succ]
            refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t _ ↦ ?_)
            · rw [show w' 0 = 1 from rfl, betaAddHom_one_eq_psi]
            · have hwt : w' t.succ = (w'' t).castSucc := by simp [w']
              rw [hwt, alphaAddHom_succ_eq_beta]
          rw [hsum_eq]; exact hlift_beta w' ⟨0, by simp [w']⟩
        have h2' : ∀ w'' : Fin (brauerDim s) → Fin (s + 1), (∃ t, w'' t ≠ 0) →
            c (∑ t, betaAddHom φ₁ φ₂ r s (r - s) (w'' t) (y'' t)) ∈ C' := fun w'' hw'' ↦ by
          rw [show r - s = ℓ + 1 by omega]
          let w' : Fin (brauerDim s + 1) → Fin (s + 2) :=
            Fin.cases 0 fun t ↦ Fin.cases 0 (fun b : Fin s ↦ b.succ.succ) (w'' t)
          have hw'_ne : ∃ t, w' t ≠ 0 := by
            rcases hw'' with ⟨t, ht⟩; obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr ht
            exact ⟨t.succ, by simp [w', ← hb]⟩
          have hsum_eq : (∑ t, betaAddHom φ₁ φ₂ r s (ℓ + 1) (w'' t) (y'' t)) =
              ∑ t, betaAddHom φ₁ φ₂ r (s + 1) ℓ (w' t) (y' t) := by
            rw [Fin.sum_univ_succ, show betaAddHom φ₁ φ₂ r (s + 1) ℓ (w' 0) (y' 0) = 0 by
              simp [w', betaAddHom], zero_add]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hwt : w' t.succ = Fin.cases 0 (fun b : Fin s ↦ b.succ.succ) (w'' t) := by
              simp [w']
            rw [hwt, betaAddHom_succ_eq_beta]
          rw [hsum_eq]; exact hlift_beta w' hw'_ne
        obtain ⟨p', hp'_valid, hp'_fst, hp'_snd⟩ := ih hs_pos (by omega) C' hC' u'₀ y'' h1' h2'
        let uMap : Fin (brauerDim (s + 1)) → Option (Fin r) := fun i ↦ match l.idxFun i with
          | .inl _ => none
          | .inr t => Fin.cases (if p'.1 then some ⟨ℓ + 1, by omega⟩ else none) p'.2.1 t
        let vMap : Fin (brauerDim (s + 1)) → Option (Fin r) := fun i ↦ match l.idxFun i with
          | .inl _ => none | .inr t => Fin.cases none p'.2.2 t
        let p : BrauerPattern (brauerDim (s + 1)) r := (false, uMap, vMap)
        have hvalid : IsAdmissiblePattern (brauerDim (s + 1)) r p := by
          refine ⟨fun i ⟨hu, hv⟩ ↦ ?_, ?_, Or.inr ?_⟩
          · cases hi : l.idxFun i with
            | inl _ => simp [p, uMap, hi] at hu
            | inr t =>
              cases t using Fin.cases with
              | zero => simp [p, vMap, hi] at hv
              | succ t' =>
                dsimp only [p, uMap, vMap] at hu hv; rw [hi] at hu hv; dsimp only at hu hv
                rw [Fin.cases_succ] at hu hv; exact hp'_valid.1 t' ⟨hu, hv⟩
          · rcases hp'_valid.2.1 with ⟨t', ht'⟩; obtain ⟨i, hi⟩ := l.proper t'.succ
            exact ⟨i, by simpa [p, vMap, hi] using ht'⟩
          · rcases hp'_valid.2.2 with htrue | ⟨t', ht'⟩
            · obtain ⟨i, hi⟩ := l.proper 0; exact ⟨i, by simp [p, uMap, hi, htrue]⟩
            · obtain ⟨i, hi⟩ := l.proper t'.succ; exact ⟨i, by simpa [p, uMap, hi] using ht'⟩
        have hu_eq : evalPatternU φ₁ φ₂ r (brauerDim (s + 1)) p u₀ y =
            evalPatternU φ₁ φ₂ r (brauerDim s) p' u'₀ y'' := by
          simp only [evalPatternU, p, Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [sum_subspace_eval l.idxFun (fun i ↦ evalOptPsi φ₁ φ₂ r (uMap i))
            (Fin.cases (if p'.1 then psiAddHom φ₁ φ₂ r (ℓ + 1) else 0)
              (fun t ↦ evalOptPsi φ₁ φ₂ r (p'.2.1 t))) y y' (fun _ ↦ rfl)
            (fun i a hi ↦ by simp [uMap, hi, evalOptPsi])
            (fun i t hi ↦ by
              dsimp only [uMap]; rw [hi]
              cases t using Fin.cases with
              | zero => by_cases hp1 : p'.1 = true <;> simp [hp1, evalOptPsi]
              | succ t' => rfl)]
          rw [Fin.sum_univ_succ]; congr 1
          by_cases hp1 : p'.1 = true <;> simp [hp1, u'₀]
        have hv_eq : evalPatternV φ₁ φ₂ r (brauerDim (s + 1)) p y =
            evalPatternV φ₁ φ₂ r (brauerDim s) p' y'' := by
          simp only [evalPatternV, p]
          rw [sum_subspace_eval l.idxFun (fun i ↦ evalOptTheta φ₁ φ₂ r (vMap i))
            (Fin.cases 0 (fun t ↦ evalOptTheta φ₁ φ₂ r (p'.2.2 t))) y y' (fun _ ↦ rfl)
            (fun i a hi ↦ by simp [vMap, hi, evalOptTheta])
            (fun i t hi ↦ by
              dsimp only [vMap]; rw [hi]
              cases t using Fin.cases with | zero => simp [evalOptTheta] | succ t' => rfl)]
          rw [Fin.sum_univ_succ, Fin.cases_zero, AddMonoidHom.zero_apply, zero_add]; rfl
        exact ⟨p, hvalid, by rwa [hu_eq, hv_eq], by rwa [hu_eq, hv_eq]⟩

/-- **Algebraic combinatorial Brauer lemma at dimension `brauerDim r`**: for any additive abelian
group `K`, `r > 0`, commuting additive endomorphisms `φ₁, φ₂ : K →+ K`, coloring `c : K → Fin r`,
offset `u₀ : K`, and tuple `y : Fin (brauerDim r) → K`, there exists a pattern `(useU0, uIdx, vIdx)`
with disjoint `uIdx`/`vIdx` supports, nonempty `vIdx` support, and nonempty `(useU0, uIdx)` data
whose evaluations `u, v` satisfy `c (φ₂ v) = c u` and `c (u + φ₁ v) = c u`. -/
theorem exists_brauer_triple_at_dim {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K)
    (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) {r : ℕ} (hr : 0 < r) (c : K → Fin r)
    (u₀ : K) (y : Fin (brauerDim r) → K) :
    ∃ (useU0 : Bool) (uIdx vIdx : Fin (brauerDim r) → Option (Fin r)),
      (∀ j, ¬ ((uIdx j).isSome ∧ (vIdx j).isSome)) ∧
      (∃ j, (vIdx j).isSome) ∧ (useU0 = true ∨ ∃ j, (uIdx j).isSome) ∧
      (let u := (if useU0 then u₀ else 0) + ∑ j, (uIdx j).elim 0
        (fun m ↦ (iterAddHom φ₁ (r - m.val)).comp (iterAddHom φ₂ m.val)) (y j)
       let v := ∑ j, (vIdx j).elim 0
        (fun m ↦ (iterAddHom φ₁ (r - 1 - m.val)).comp (iterAddHom φ₂ m.val)) (y j)
       c (φ₂ v) = c u ∧ c (u + φ₁ v) = c u) := by
  obtain ⟨p, hp_valid, hp1, hp2⟩ := exists_admissiblePattern_aux φ₁ φ₂ hcomm c r hr le_rfl
    Finset.univ (by simp) u₀ y (fun _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
  have hu : (if p.1 then u₀ else 0) + ∑ j, (p.2.1 j).elim 0
      (fun m ↦ (iterAddHom φ₁ (r - m.val)).comp (iterAddHom φ₂ m.val)) (y j) =
      evalPatternU φ₁ φ₂ r (brauerDim r) p u₀ y :=
    congrArg _ (Finset.sum_congr rfl fun j _ ↦ by cases p.2.1 j <;> rfl)
  have hv : ∑ j, (p.2.2 j).elim 0
      (fun m ↦ (iterAddHom φ₁ (r - 1 - m.val)).comp (iterAddHom φ₂ m.val)) (y j) =
      evalPatternV φ₁ φ₂ r (brauerDim r) p y :=
    Finset.sum_congr rfl fun j _ ↦ by cases p.2.2 j <;> rfl
  exact ⟨p.1, p.2.1, p.2.2, hp_valid.1, hp_valid.2.1, hp_valid.2.2,
    by dsimp only; rw [hu, hv]; exact ⟨hp1, hp2⟩⟩

/-- **Algebraic combinatorial Brauer lemma**: for any additive abelian group `K`, `r > 0`,
commuting additive endomorphisms `φ₁, φ₂ : K →+ K`, and coloring `c : K → Fin r`, there exists
`N > 0` such that every `(u₀, y) ∈ K × (Fin N → K)` admits a pattern `(useU0, uIdx, vIdx)` with
disjoint `uIdx`/`vIdx` supports, nonempty `vIdx` support, and nonempty `(useU0, uIdx)` data whose
evaluations `u, v` satisfy `c (φ₂ v) = c u` and `c (u + φ₁ v) = c u`. -/
theorem exists_brauer_triple_of_comm {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K)
    (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) {r : ℕ} (hr : 0 < r) (c : K → Fin r) :
    ∃ N : ℕ, 0 < N ∧ ∀ (u₀ : K) (y : Fin N → K),
      ∃ (useU0 : Bool) (uIdx vIdx : Fin N → Option (Fin r)),
        (∀ j, ¬ ((uIdx j).isSome ∧ (vIdx j).isSome)) ∧
        (∃ j, (vIdx j).isSome) ∧ (useU0 = true ∨ ∃ j, (uIdx j).isSome) ∧
        (let u := (if useU0 then u₀ else 0) + ∑ j, (uIdx j).elim 0
          (fun m ↦ (iterAddHom φ₁ (r - m.val)).comp (iterAddHom φ₂ m.val)) (y j)
         let v := ∑ j, (vIdx j).elim 0
          (fun m ↦ (iterAddHom φ₁ (r - 1 - m.val)).comp (iterAddHom φ₂ m.val)) (y j)
         c (φ₂ v) = c u ∧ c (u + φ₁ v) = c u) :=
  ⟨brauerDim r, brauerDim_pos r, exists_brauer_triple_at_dim φ₁ φ₂ hcomm hr c⟩

end CombinatorialBrauer

end AddCommGroup

end
