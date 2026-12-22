/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.Hardy.Basic

import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# The Riesz Projection on `Lᵖ` of the Circle

For `1 < p < ∞`, the orthogonal projection `TauCeti.hardySubmodule.starProjection` from
`L²(𝕋)` onto the Hardy subspace `H²(𝕋)` extends uniquely to a bounded complex-linear projection
`AddCircle.rieszProjection p hp1 hp` on `Lp ℂ p (haarAddCircle (T := 1))` whose range is the
closed Hardy subspace `AddCircle.hardyLpSubmodule p`. (Endpoint sharpness at `p = 1` is proved in
`PaperLib.Analysis.Complex.HardySpace.TorusRieszSharpness`.)

The proof follows M. Riesz's 1928 method (see also Rudin, *Real and Complex Analysis*, and
Duren, *Theory of Hᵖ Spaces*):
1. For even integer exponents `2 * (m + 1)`, holomorphic identities for real trigonometric
   polynomials `u + i v` together with Hölder's inequality yield `‖v‖_{2m+2} ≤ R_m ‖u‖_{2m+2}`,
   giving an `L^{2m+2}` bound on trigonometric polynomials that passes by density and Fatou's
   lemma to `L² ∩ L^{2m+2}`.
2. Riesz–Thorin interpolation (`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top`) between
   `2` and `2 * (m + 1)` yields the bound on simple functions, hence on `L² ∩ Lᵖ`, for
   `2 < p < ∞`.
3. Duality (`MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top`) against
   the conjugate exponent `q > 2` yields the bound on `L² ∩ Lᵖ` for `1 < p < 2`.

All results are proved under standard Lean axioms.

## Main declarations

- `AddCircle.hardyLpSubmodule`: the closed `Lᵖ` Hardy subspace for `1 ≤ p`.
- `AddCircle.mem_hardyLpSubmodule_iff`, `AddCircle.isClosed_hardyLpSubmodule`,
  `AddCircle.hardyLpSubmodule_two_eq`.
- `AddCircle.rieszProjection`, `AddCircle.coRieszProjection`: the bounded Riesz projection and
  complementary projection on `Lᵖ(𝕋)` for `1 < p < ∞`.
- `AddCircle.coRieszProjection_def`, `AddCircle.coRieszProjection_apply`,
  `AddCircle.rieszProjection_add_coRieszProjection`, `AddCircle.rieszProjection_fourierLp`,
  `AddCircle.coRieszProjection_fourierLp`, `AddCircle.fourierCoeff_rieszProjection`,
  `AddCircle.fourierCoeff_coRieszProjection`, `AddCircle.rieszProjection_mem_hardyLpSubmodule`,
  `AddCircle.rieszProjection_eq_self_of_mem_hardyLpSubmodule`, `AddCircle.rieszProjection_idem`,
  `AddCircle.rieszProjection_two_eq`.

## References

* Vladan Jaguzović, *On Hollenbeck-Verbitsky conjecture for $4/3 < p < 2$ and reverse Riesz-type
  inequalities for $2<p<4$*, arXiv:2408.17093 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real Topology

namespace AddCircle

private abbrev μT : Measure (AddCircle (1 : ℝ)) := haarAddCircle (T := 1)

private theorem integrable_of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p μT) : Integrable (f : AddCircle (1 : ℝ) → ℂ) μT :=
  (Lp.memLp f).integrable Fact.out

private theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle (1 : ℝ) → E} (hf : Continuous f) : Integrable f μT :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem memLp_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle (1 : ℝ) → E} (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p μT :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem norm_integral_le_eLpNorm_toReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : AddCircle (1 : ℝ) → E} (hw_int : Integrable w μT)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hmem : MemLp w r μT) :
    ‖∫ x : AddCircle (1 : ℝ), w x ∂μT‖ ≤ (eLpNorm w r μT).toReal := by
  have h1 : ‖∫ x : AddCircle (1 : ℝ), w x ∂μT‖ ≤
      ∫ x : AddCircle (1 : ℝ), ‖w x‖ ∂μT := norm_integral_le_integral_norm w
  have h2 : ENNReal.ofReal (∫ x : AddCircle (1 : ℝ), ‖w x‖ ∂μT) ≤ eLpNorm w r μT := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hw_int,
      ← eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le hr
  have h3 := ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne h2
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at h3
  exact h1.trans h3

private theorem eLpNorm_fourierCoeff_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p μT) (n : ℤ) :
    ‖fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n‖ ≤ ‖f‖ := by
  have h1 : ‖fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n‖ ≤
      ∫ t : AddCircle (1 : ℝ), ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ∂μT := by
    rw [fourierCoeff]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    refine ae_of_all _ fun t ↦ ?_
    change ‖fourier (T := (1 : ℝ)) (-n) t • (f : AddCircle (1 : ℝ) → ℂ) t‖ =
      ‖(f : AddCircle (1 : ℝ) → ℂ) t‖
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  have h2 : ENNReal.ofReal (∫ t : AddCircle (1 : ℝ),
      ‖(f : AddCircle (1 : ℝ) → ℂ) t‖ ∂μT) ≤ eLpNorm (f : AddCircle (1 : ℝ) → ℂ) p μT := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm (integrable_of_lp f),
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    exact eLpNorm_le_eLpNorm_of_exponent_le Fact.out
  have h3 := ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne h2
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ← Lp.norm_def] at h3
  exact h1.trans h3

private def fourierCoeffCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    Lp ℂ p μT →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n
      map_add' := fun f g ↦ by
        have hfg := fourierCoeff_congr_ae (T := (1 : ℝ)) (Lp.coeFn_add f g)
        have hadd := fourierCoeff_add (integrable_of_lp f) (integrable_of_lp g)
        exact (congrFun hfg n).trans (congrFun hadd n)
      map_smul' := fun c f ↦ by
        have hcf := fourierCoeff_congr_ae (T := (1 : ℝ)) (Lp.coeFn_smul c f)
        have hsmul := fourierCoeff_const_smul (f : AddCircle (1 : ℝ) → ℂ) c n
        exact (congrFun hcf n).trans hsmul }
    1
    (fun f ↦ by simpa using eLpNorm_fourierCoeff_le p f n)

private theorem fourierCoeffCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ)
    (f : Lp ℂ p μT) :
    fourierCoeffCLM p n f = fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n :=
  rfl

/-! ### The `Lᵖ` Hardy Subspace -/

/-- The Hardy subspace of `Lᵖ(𝕋)` (`1 ≤ p ≤ ∞`), consisting of functions whose strictly negative
Fourier coefficients vanish. -/
def hardyLpSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (Lp ℂ p (haarAddCircle (T := 1))) where
  carrier := {f | ∀ n : ℤ, n < 0 → fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n = 0}
  zero_mem' := fun n _ ↦ by
    have h0 := congrFun (fourierCoeff_congr_ae (T := (1 : ℝ)) (Lp.coeFn_zero ℂ p μT)) n
    simp [fourierCoeff] at h0 ⊢
  add_mem' := fun {f g} hf hg n hn ↦ by
    have hfg := congrFun (fourierCoeff_congr_ae (T := (1 : ℝ)) (Lp.coeFn_add f g)) n
    have hadd := congrFun (fourierCoeff_add (integrable_of_lp f) (integrable_of_lp g)) n
    rw [hfg, hadd, Pi.add_apply, hf n hn, hg n hn, add_zero]
  smul_mem' := fun c {f} hf n hn ↦ by
    have hcf := congrFun (fourierCoeff_congr_ae (T := (1 : ℝ)) (Lp.coeFn_smul c f)) n
    have hsmul := fourierCoeff_const_smul (f : AddCircle (1 : ℝ) → ℂ) c n
    rw [hcf, hsmul, hf n hn, smul_zero]

/-- Membership in `hardyLpSubmodule p` means that all negative Fourier coefficients vanish. -/
@[simp, grind =]
theorem mem_hardyLpSubmodule_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (haarAddCircle (T := 1))) :
    f ∈ hardyLpSubmodule p ↔
      ∀ n : ℤ, n < 0 → fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n = 0 :=
  Iff.rfl

/-- The `Lᵖ` Hardy subspace is closed for every `1 ≤ p ≤ ∞`. -/
theorem isClosed_hardyLpSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (hardyLpSubmodule p : Set (Lp ℂ p (haarAddCircle (T := 1)))) := by
  have hset : (hardyLpSubmodule p : Set (Lp ℂ p μT)) =
      ⋂ n : {n : ℤ // n < 0}, ((fourierCoeffCLM p n.val).ker : Set (Lp ℂ p μT)) := by
    ext f
    simp only [SetLike.mem_coe, mem_hardyLpSubmodule_iff, Set.mem_iInter, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, fourierCoeffCLM_apply, Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun n ↦ (fourierCoeffCLM p n.val).isClosed_ker

/-- At exponent `p = 2`, `hardyLpSubmodule 2` coincides with `TauCeti.hardySubmodule`. -/
theorem hardyLpSubmodule_two_eq :
    hardyLpSubmodule 2 = TauCeti.hardySubmodule := by
  ext f
  rw [mem_hardyLpSubmodule_iff, TauCeti.mem_hardySubmodule_iff]

/-! ### Even Integer Exponents via Trigonometric Polynomials -/

private theorem sum_Icc_neg_nat_eq (f : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n =
      f 0 + ∑ n ∈ Finset.Icc (1 : ℤ) N, f n + ∑ n ∈ Finset.Icc (1 : ℤ) N, f (-n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hne1 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp [Finset.mem_Icc]
    have hne2 : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp [Finset.mem_Icc, Finset.mem_insert]; omega
    have hne3 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (N : ℤ) := by simp [Finset.mem_Icc]
    rw [h1, Finset.sum_insert hne2, Finset.sum_insert hne1, ih, h2, Finset.sum_insert hne3,
      Finset.sum_insert hne3]
    ring

private theorem sum_range_even_add_odd {M : ℕ} (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 * M + 1), f j =
      ∑ k ∈ Finset.range (M + 1), f (2 * k) + ∑ k ∈ Finset.range M, f (2 * k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k ↦ f (2 * k)) (M + 1),
      Finset.sum_range_succ (fun k ↦ f (2 * k + 1)) M]
    simp only [Nat.mul_add, Nat.mul_one]
    ring

private theorem re_ofReal_add_I_mul_pow (a b : ℝ) (M : ℕ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) ^ (2 * M)).re =
      ∑ k ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ k * ((2 * M).choose (2 * k) : ℝ) *
          a ^ (2 * M - 2 * k) * b ^ (2 * k) := by
  have hIpow (k : ℕ) : Complex.I ^ (2 * k) = ((-1 : ℝ) ^ k : ℂ) := by
    rw [pow_mul, Complex.I_sq]; push_cast; rfl
  rw [add_comm (a : ℂ), add_pow, Complex.re_sum, sum_range_even_add_odd]
  have hodd : ∑ k ∈ Finset.range M,
      ((Complex.I * (b : ℂ)) ^ (2 * k + 1) * (a : ℂ) ^ (2 * M - (2 * k + 1)) *
        ((2 * M).choose (2 * k + 1) : ℂ)).re = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [mul_pow, pow_succ, hIpow]
    have heq : (((-1 : ℝ) ^ k : ℂ) * Complex.I) * (b : ℂ) ^ (2 * k + 1) *
        (a : ℂ) ^ (2 * M - (2 * k + 1)) * ((2 * M).choose (2 * k + 1) : ℂ) =
        (((a ^ (2 * M - (2 * k + 1)) * (-1 : ℝ) ^ k * b ^ (2 * k + 1) *
          ((2 * M).choose (2 * k + 1) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hodd, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, hIpow]
  have heq : (((-1 : ℝ) ^ k : ℂ) * (b : ℂ) ^ (2 * k)) * (a : ℂ) ^ (2 * M - 2 * k) *
      ((2 * M).choose (2 * k) : ℂ) =
      ((((-1 : ℝ) ^ k * ((2 * M).choose (2 * k) : ℝ) *
        a ^ (2 * M - 2 * k) * b ^ (2 * k)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, Complex.ofReal_re]

private def posTrigSubmodule : Submodule ℂ (AddCircle (1 : ℝ) → ℂ) :=
  Submodule.span ℂ (Set.range fun k : ℕ ↦ ⇑(fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ)))

private theorem mem_posTrigSubmodule_fourier {n : ℤ} (hn : 1 ≤ n) :
    ⇑(fourier (T := (1 : ℝ)) n) ∈ posTrigSubmodule := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - 1)
  have hnk : n = ((k + 1 : ℕ) : ℤ) := by omega
  rw [hnk]
  exact Submodule.subset_span ⟨k, rfl⟩

private theorem mul_mem_posTrigSubmodule {f g : AddCircle (1 : ℝ) → ℂ}
    (hf : f ∈ posTrigSubmodule) (hg : g ∈ posTrigSubmodule) :
    (fun x ↦ f x * g x) ∈ posTrigSubmodule := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨k₁, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨k₂, rfl⟩ := hy
      have heq : (fun x ↦ fourier (T := (1 : ℝ)) ((k₁ + 1 : ℕ) : ℤ) x *
          fourier (T := (1 : ℝ)) ((k₂ + 1 : ℕ) : ℤ) x) =
          ⇑(fourier (T := (1 : ℝ)) (((k₁ + k₂ + 1) + 1 : ℕ) : ℤ)) := by
        funext x; rw [← fourier_add]; congr 2; omega
      exact heq ▸ Submodule.subset_span ⟨k₁ + k₂ + 1, rfl⟩
    | zero => convert posTrigSubmodule.zero_mem; simp
    | add u v _ _ ha hb =>
      have heq : (fun x ↦ fourier (T := (1 : ℝ)) ((k₁ + 1 : ℕ) : ℤ) x * (u + v) x) =
          (fun x ↦ fourier (T := (1 : ℝ)) ((k₁ + 1 : ℕ) : ℤ) x * u x) +
            (fun x ↦ fourier (T := (1 : ℝ)) ((k₁ + 1 : ℕ) : ℤ) x * v x) := by
        funext x; simp [mul_add]
      exact heq ▸ posTrigSubmodule.add_mem ha hb
    | smul c u _ ha =>
      have heq : (fun x ↦ fourier (T := (1 : ℝ)) ((k₁ + 1 : ℕ) : ℤ) x * (c • u) x) =
          c • fun x ↦ fourier (T := (1 : ℝ)) ((k₁ + 1 : ℕ) : ℤ) x * u x := by
        funext x; simp [smul_eq_mul]; ring
      exact heq ▸ posTrigSubmodule.smul_mem c ha
  | zero => convert posTrigSubmodule.zero_mem; simp
  | add u v _ _ ha hb =>
    have heq : (fun x ↦ (u + v) x * g x) = (fun x ↦ u x * g x) + fun x ↦ v x * g x := by
      funext x; simp [add_mul]
    exact heq ▸ posTrigSubmodule.add_mem ha hb
  | smul c u _ ha =>
    have heq : (fun x ↦ (c • u) x * g x) = c • fun x ↦ u x * g x := by
      funext x; simp [smul_eq_mul]; ring
    exact heq ▸ posTrigSubmodule.smul_mem c ha

private theorem pow_mem_posTrigSubmodule {f : AddCircle (1 : ℝ) → ℂ}
    (hf : f ∈ posTrigSubmodule) :
    ∀ j : ℕ, 1 ≤ j → (fun x ↦ f x ^ j) ∈ posTrigSubmodule
  | 0, hj => by omega
  | 1, _ => by simpa using hf
  | j + 2, _ => by
    have ih := pow_mem_posTrigSubmodule hf (j + 1) (by omega)
    simpa [pow_succ'] using mul_mem_posTrigSubmodule hf ih

private theorem continuous_of_mem_posTrigSubmodule {w : AddCircle (1 : ℝ) → ℂ}
    (hw : w ∈ posTrigSubmodule) : Continuous w := by
  induction hw using Submodule.span_induction with
  | mem _ hx => obtain ⟨k, rfl⟩ := hx; exact (fourier _).continuous
  | zero => exact continuous_zero
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul _ _ _ ha => exact continuous_const.mul ha

private theorem integral_posTrigSubmodule_eq_zero {f : AddCircle (1 : ℝ) → ℂ}
    (hf : f ∈ posTrigSubmodule) :
    ∫ x : AddCircle (1 : ℝ), f x ∂μT = 0 := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨k, rfl⟩ := hx
    have hcoeff : fourierCoeff (T := (1 : ℝ))
        (fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ)) 0 =
        ∫ t : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) t ∂μT := by
      simp [fourierCoeff]
    rw [← hcoeff, fourierCoeff_fourier, Pi.single_apply]
    split_ifs with h
    · omega
    · rfl
  | zero => simp
  | add u v hu hv ihu ihv =>
    exact (integral_add (integrable_of_continuous (continuous_of_mem_posTrigSubmodule hu))
      (integrable_of_continuous (continuous_of_mem_posTrigSubmodule hv))).trans
      (by rw [ihu, ihv, add_zero])
  | smul c u _ ih =>
    change ∫ x : AddCircle (1 : ℝ), c * u x ∂μT = 0
    rw [integral_const_mul, ih, mul_zero]

private theorem integral_const_add_posTrig_pow (c₀ : ℂ) {g : AddCircle (1 : ℝ) → ℂ}
    (hg : g ∈ posTrigSubmodule) (n : ℕ) :
    ∫ x : AddCircle (1 : ℝ), (c₀ + g x) ^ n ∂μT = c₀ ^ n := by
  have hg_cont : Continuous g := continuous_of_mem_posTrigSubmodule hg
  have hsum : (fun x ↦ (c₀ + g x) ^ n) =
      fun x ↦ c₀ ^ n + ∑ j ∈ Finset.range n,
        ((n.choose (j + 1) : ℂ) * c₀ ^ (n - (j + 1))) * g x ^ (j + 1) := by
    funext x
    rw [add_comm c₀ (g x), add_pow, Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htail_mem : (fun x ↦ ∑ j ∈ Finset.range n,
      ((n.choose (j + 1) : ℂ) * c₀ ^ (n - (j + 1))) * g x ^ (j + 1)) ∈ posTrigSubmodule := by
    have hfn : (fun x ↦ ∑ j ∈ Finset.range n,
        ((n.choose (j + 1) : ℂ) * c₀ ^ (n - (j + 1))) * g x ^ (j + 1)) =
        ∑ j ∈ Finset.range n, fun x ↦
          ((n.choose (j + 1) : ℂ) * c₀ ^ (n - (j + 1))) * g x ^ (j + 1) := by
      funext x; simp
    rw [hfn]
    refine posTrigSubmodule.sum_mem fun j _ ↦ ?_
    exact posTrigSubmodule.smul_mem _ (pow_mem_posTrigSubmodule hg (j + 1) (by omega))
  have htail_int : Integrable (fun x ↦ ∑ j ∈ Finset.range n,
      ((n.choose (j + 1) : ℂ) * c₀ ^ (n - (j + 1))) * g x ^ (j + 1)) μT :=
    integrable_of_continuous (by fun_prop)
  rw [hsum, integral_add (integrable_const _) htail_int, integral_const,
    integral_posTrigSubmodule_eq_zero htail_mem, add_zero, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]

private theorem toReal_eLpNorm_pow_eq_integral_abs_pow {w : AddCircle (1 : ℝ) → ℝ}
    (hw : Continuous w) {n : ℕ} (hn : n ≠ 0) :
    (eLpNorm w (n : ℝ≥0∞) μT).toReal ^ n = ∫ x : AddCircle (1 : ℝ), |w x| ^ n ∂μT := by
  have hw_mem : MemLp w n μT := memLp_of_continuous hw n
  have h1 := hw_mem.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ)
    (by positivity) (ENNReal.natCast_ne_top n)
  have h2 := congrArg ENNReal.toReal h1
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_natCast, toReal_eNorm, Real.rpow_natCast] at h2
  have hnorm : ‖∫ x : AddCircle (1 : ℝ), (‖w x‖ ^ (n : ℝ) : ℝ) ∂μT‖ =
      ∫ x : AddCircle (1 : ℝ), |w x| ^ n ∂μT := by
    have hnn : 0 ≤ ∫ x : AddCircle (1 : ℝ), (‖w x‖ ^ (n : ℝ) : ℝ) ∂μT :=
      integral_nonneg fun _ ↦ by positivity
    rw [Real.norm_of_nonneg hnn]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, Real.rpow_natCast]
  exact h2.trans hnorm

private theorem integral_abs_pow_mul_abs_pow_le {u v : AddCircle (1 : ℝ) → ℝ}
    (hu : Continuous u) (hv : Continuous v) (m k : ℕ) (hk : k ≤ m) :
    ∫ x : AddCircle (1 : ℝ),
        |u x| ^ (2 * (m + 1) - 2 * k) * |v x| ^ (2 * k) ∂μT ≤
      (eLpNorm u ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT).toReal ^ (2 * (m + 1) - 2 * k) *
        (eLpNorm v ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT).toReal ^ (2 * k) := by
  set n : ℕ := 2 * (m + 1)
  have hu_mem : MemLp u n μT := memLp_of_continuous hu n
  have hv_mem : MemLp v n μT := memLp_of_continuous hv n
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one]
    exact (toReal_eLpNorm_pow_eq_integral_abs_pow hu (by positivity)).symm.le
  · have hkm : k < m + 1 := by omega
    set a : ℝ := (m + 1 - k : ℕ) / ((m + 1 : ℕ) : ℝ)
    set b : ℝ := (k : ℝ) / ((m + 1 : ℕ) : ℝ)
    have ha0 : 0 < a := div_pos (by exact_mod_cast Nat.sub_pos_of_lt hkm) (by positivity)
    have hb0 : 0 < b := div_pos (by positivity) (by positivity)
    have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, Nat.cast_sub hkm.le]
      push_cast
      field_simp
      ring
    have hab_enn : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
      rw [← ENNReal.ofReal_add ha0.le hb0.le, hab, ENNReal.ofReal_one]
    have hconj : ENNReal.HolderConjugate (ENNReal.ofReal a)⁻¹ (ENNReal.ofReal b)⁻¹ :=
      ENNReal.HolderConjugate.inv_inv hab_enn
    set p := (ENNReal.ofReal a)⁻¹
    set q := (ENNReal.ofReal b)⁻¹
    have hholder := TauCeti.enorm_integral_mul_le (μ := μT) (p := p) (q := q)
      (u := fun x ↦ |u x| ^ (n - 2 * k)) (v := fun x ↦ |v x| ^ (2 * k))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hru : p⁻¹ = ENNReal.ofReal ((n - 2 * k : ℕ) : ℝ) * (n : ℝ≥0∞)⁻¹ := by
      dsimp [p]
      rw [inv_inv, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hn_pos,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp [a, n]
      rw [Nat.cast_sub (by omega : 2 * k ≤ 2 * (m + 1)), Nat.cast_sub hkm.le]
      push_cast
      field_simp
    have hrv : q⁻¹ = ENNReal.ofReal ((2 * k : ℕ) : ℝ) * (n : ℝ≥0∞)⁻¹ := by
      dsimp [q]
      rw [inv_inv, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hn_pos,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp [b, n]
      push_cast
      field_simp
    have heu : eLpNorm (fun x ↦ |u x| ^ (n - 2 * k)) p μT ≤
        eLpNorm u n μT ^ ((n - 2 * k : ℕ) : ℝ) := by
      refine TauCeti.eLpNorm_le_eLpNorm_rpow (Nat.cast_nonneg _)
        ((hu.abs.pow _).aestronglyMeasurable) hru (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow, abs_abs, Real.norm_eq_abs, Real.rpow_natCast]
    have hev : eLpNorm (fun x ↦ |v x| ^ (2 * k)) q μT ≤
        eLpNorm v n μT ^ ((2 * k : ℕ) : ℝ) := by
      refine TauCeti.eLpNorm_le_eLpNorm_rpow (Nat.cast_nonneg _)
        ((hv.abs.pow _).aestronglyMeasurable) hrv (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow, abs_abs, Real.norm_eq_abs, Real.rpow_natCast]
    have hfin : eLpNorm u n μT ^ ((n - 2 * k : ℕ) : ℝ) *
        eLpNorm v n μT ^ ((2 * k : ℕ) : ℝ) ≠ ∞ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) hu_mem.eLpNorm_lt_top.ne)
        (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) hv_mem.eLpNorm_lt_top.ne)
    have hreal := ENNReal.toReal_mono hfin (hholder.trans (mul_le_mul' heu hev))
    rw [toReal_eNorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      Real.rpow_natCast, Real.rpow_natCast] at hreal
    have hnorm : ‖∫ x : AddCircle (1 : ℝ), |u x| ^ (n - 2 * k) * |v x| ^ (2 * k) ∂μT‖ =
        ∫ x : AddCircle (1 : ℝ), |u x| ^ (n - 2 * k) * |v x| ^ (2 * k) ∂μT :=
      Real.norm_of_nonneg (integral_nonneg fun x ↦ by positivity)
    rwa [hnorm] at hreal

private theorem fourierCoeff_sum_Icc (c : ℤ → ℂ) (N : ℕ) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) N) :
    fourierCoeff (T := (1 : ℝ))
      (fun x ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * fourier (T := (1 : ℝ)) j x) k = c k := by
  rw [fourierCoeff]
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum (Finset.Icc (-(N : ℤ)) N)
    (f := fun j t ↦ fourier (T := (1 : ℝ)) (-k) t * (c j * fourier (T := (1 : ℝ)) j t))
    (fun j _ ↦ integrable_of_continuous ((fourier _).continuous.mul
      (continuous_const.mul (fourier _).continuous)))]
  have hterm : ∀ j ∈ Finset.Icc (-(N : ℤ)) N,
      ∫ t : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) (-k) t *
        (c j * fourier (T := (1 : ℝ)) j t) ∂μT =
      if k = j then c k else 0 := by
    intro j _
    have heq : (fun t : AddCircle (1 : ℝ) ↦ fourier (T := (1 : ℝ)) (-k) t *
        (c j * fourier (T := (1 : ℝ)) j t)) =
        fun t ↦ c j * (fourier (T := (1 : ℝ)) (-k) t * fourier (T := (1 : ℝ)) j t) := by
      funext t; ring
    rw [heq, integral_const_mul]
    have hc := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) j) k
    rw [fourierCoeff] at hc
    simp_rw [smul_eq_mul] at hc
    rw [hc, Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro hkn; exact absurd hk hkn

private theorem trig_real_conj_split (N : ℕ) (c : ℤ → ℂ)
    (hreal : ∀ x : AddCircle (1 : ℝ),
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourier (T := (1 : ℝ)) n x).im = 0) :
    (c 0).im = 0 ∧
      ∀ x : AddCircle (1 : ℝ),
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourier (T := (1 : ℝ)) n x) +
            Complex.I * ((2 * (∑ n ∈ Finset.Icc (1 : ℤ) N,
              c n * fourier (T := (1 : ℝ)) n x).im : ℝ) : ℂ) =
          c 0 + 2 * ∑ n ∈ Finset.Icc (1 : ℤ) N, c n * fourier (T := (1 : ℝ)) n x := by
  let u : AddCircle (1 : ℝ) → ℂ :=
    fun x ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourier (T := (1 : ℝ)) n x
  let gplus : AddCircle (1 : ℝ) → ℂ :=
    fun x ↦ ∑ n ∈ Finset.Icc (1 : ℤ) N, c n * fourier (T := (1 : ℝ)) n x
  have hc_conj : ∀ k ∈ Finset.Icc (-(N : ℤ)) N, star (c k) = c (-k) := by
    intro k hk
    have hk_neg : -k ∈ Finset.Icc (-(N : ℤ)) N := by
      simp only [Finset.mem_Icc] at hk ⊢; omega
    have hcoeff_k := fourierCoeff_sum_Icc c N hk
    have hcoeff_nk := fourierCoeff_sum_Icc c N hk_neg
    have hstar : star (fourierCoeff u k) = fourierCoeff u (-k) := by
      rw [fourierCoeff, fourierCoeff, RCLike.star_def, ← integral_conj]
      congr 1; funext x
      rw [smul_eq_mul, smul_eq_mul, map_mul, ← fourier_neg, neg_neg,
        Complex.conj_eq_iff_im.mpr (hreal x)]
    rw [← hcoeff_k, ← hcoeff_nk]
    exact hstar
  refine ⟨?_, fun x ↦ ?_⟩
  · have h0 := hc_conj 0 (by simp)
    rw [neg_zero, RCLike.star_def, Complex.conj_eq_iff_im] at h0
    exact h0
  · have hu_split : u x = c 0 + gplus x + star (gplus x) := by
      rw [show u x = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * fourier (T := (1 : ℝ)) k x from rfl,
        sum_Icc_neg_nat_eq (fun k ↦ c k * fourier (T := (1 : ℝ)) k x) N,
        fourier_zero (T := (1 : ℝ)), mul_one]
      congr 1
      simp only [gplus, star_sum, star_mul']
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ∈ Finset.Icc (-(N : ℤ)) N := by
        simp only [Finset.mem_Icc] at hk ⊢; omega
      rw [hc_conj k hk', RCLike.star_def, ← fourier_neg, mul_comm]
    have hadd : gplus x + star (gplus x) = ((2 * (gplus x).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [RCLike.star_def, two_mul]
    have hg_eq : 2 * gplus x =
        ((2 * (gplus x).re : ℝ) : ℂ) + Complex.I * ((2 * (gplus x).im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [mul_comm]
    change u x + Complex.I * ((2 * (gplus x).im : ℝ) : ℂ) = c 0 + 2 * gplus x
    calc u x + Complex.I * ((2 * (gplus x).im : ℝ) : ℂ)
        = c 0 + (gplus x + star (gplus x)) + Complex.I * ((2 * (gplus x).im : ℝ) : ℂ) := by
            rw [hu_split]; ring
      _ = c 0 + (((2 * (gplus x).re : ℝ) : ℂ) + Complex.I * ((2 * (gplus x).im : ℝ) : ℂ)) := by
          rw [hadd]; ring
      _ = c 0 + 2 * gplus x := by rw [hg_eq]

private theorem trig_real_conjugate_eLpNorm_le (m N : ℕ) (c : ℤ → ℂ)
    (hreal : ∀ x : AddCircle (1 : ℝ),
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourier (T := (1 : ℝ)) n x).im = 0) :
    let u : AddCircle (1 : ℝ) → ℝ :=
      fun x ↦ (∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourier (T := (1 : ℝ)) n x).re
    let gplus : AddCircle (1 : ℝ) → ℂ :=
      fun x ↦ ∑ n ∈ Finset.Icc (1 : ℤ) N, c n * fourier (T := (1 : ℝ)) n x
    let v : AddCircle (1 : ℝ) → ℝ := fun x ↦ 2 * (gplus x).im
    (eLpNorm v ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT).toReal ≤
      (2 * (2 : ℝ) ^ (2 * (m + 1)) + 1) * (eLpNorm u ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT).toReal := by
  intro u gplus v
  set n : ℕ := 2 * (m + 1)
  have hufun_eq : (fun x ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * fourier (T := (1 : ℝ)) k x) =
      fun x ↦ (u x : ℂ) := funext fun x ↦ Complex.ext rfl (hreal x)
  have huc : Continuous u := Complex.continuous_re.comp (by fun_prop)
  have hgc : Continuous gplus := by fun_prop
  have hvc : Continuous v := continuous_const.mul (Complex.continuous_im.comp hgc)
  obtain ⟨hc0_im, huv_raw⟩ := trig_real_conj_split N c hreal
  have hc0_re : ((c 0).re : ℂ) = c 0 := Complex.ext rfl hc0_im.symm
  have huv_eq : ∀ x, (u x : ℂ) + Complex.I * (v x : ℂ) = c 0 + 2 * gplus x := fun x ↦ by
    simpa [← congrFun hufun_eq x, v, gplus] using huv_raw x
  have hint_eq : ∫ x : AddCircle (1 : ℝ), ((u x : ℂ) + Complex.I * (v x : ℂ)) ^ n ∂μT =
      c 0 ^ n := by
    simp_rw [huv_eq]
    have hg2_mem : (fun x ↦ 2 * gplus x) ∈ posTrigSubmodule := by
      have hsum_fn : gplus = ∑ k ∈ Finset.Icc (1 : ℤ) N,
          fun x ↦ c k * fourier (T := (1 : ℝ)) k x := funext fun _ ↦ by simp [gplus]
      rw [show (fun x ↦ 2 * gplus x) = (2 : ℂ) • gplus from funext fun _ ↦ by simp, hsum_fn]
      refine posTrigSubmodule.smul_mem 2 (posTrigSubmodule.sum_mem fun k hk ↦ ?_)
      have hmem := mem_posTrigSubmodule_fourier (Finset.mem_Icc.mp hk).1
      exact posTrigSubmodule.smul_mem (c k) hmem
    exact integral_const_add_posTrig_pow (c 0) hg2_mem n
  have hre_eq : (∫ x : AddCircle (1 : ℝ), ((u x : ℂ) + Complex.I * (v x : ℂ)) ^ n ∂μT).re =
      (c 0).re ^ n := by
    rw [hint_eq, ← hc0_re]; norm_cast
  have hint_re_id := integral_re (integrable_of_continuous (f := fun x ↦
    ((u x : ℂ) + Complex.I * (v x : ℂ)) ^ n) (by fun_prop))
  simp only [RCLike.re_to_complex] at hint_re_id
  rw [← hint_re_id] at hre_eq
  have hre_sum : (fun x : AddCircle (1 : ℝ) ↦ (((u x : ℂ) + Complex.I * (v x : ℂ)) ^ n).re) =
      fun x ↦ ∑ k ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * u x ^ (n - 2 * k) * v x ^ (2 * k) :=
    funext fun x ↦ re_ofReal_add_I_mul_pow (u x) (v x) (m + 1)
  rw [hre_sum, integral_finsetSum _ (fun _ _ ↦ integrable_of_continuous (by fun_prop)),
    Finset.sum_range_succ] at hre_eq
  have hlast : ∫ x : AddCircle (1 : ℝ), (-1 : ℝ) ^ (m + 1) * (n.choose (2 * (m + 1)) : ℝ) *
      u x ^ (n - 2 * (m + 1)) * v x ^ (2 * (m + 1)) ∂μT =
      (-1 : ℝ) ^ (m + 1) * ∫ x : AddCircle (1 : ℝ), v x ^ n ∂μT := by
    rw [show (fun x : AddCircle (1 : ℝ) ↦ (-1 : ℝ) ^ (m + 1) * (n.choose (2 * (m + 1)) : ℝ) *
        u x ^ (n - 2 * (m + 1)) * v x ^ (2 * (m + 1))) = fun x ↦ (-1 : ℝ) ^ (m + 1) * v x ^ n
      from funext fun _ ↦ by simp [n], integral_const_mul]
  rw [hlast] at hre_eq
  have hvn_nn : 0 ≤ ∫ x : AddCircle (1 : ℝ), v x ^ n ∂μT :=
    integral_nonneg fun x ↦ Even.pow_nonneg ⟨m + 1, by omega⟩ (v x)
  have hvn_abs : ∫ x : AddCircle (1 : ℝ), v x ^ n ∂μT =
      |(-1 : ℝ) ^ (m + 1) * ∫ x : AddCircle (1 : ℝ), v x ^ n ∂μT| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hvn_nn]
  have hterm_eq : (-1 : ℝ) ^ (m + 1) * ∫ x : AddCircle (1 : ℝ), v x ^ n ∂μT =
      (c 0).re ^ n - ∑ k ∈ Finset.range (m + 1), ∫ x : AddCircle (1 : ℝ),
        (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * u x ^ (n - 2 * k) * v x ^ (2 * k) ∂μT := by
    linarith
  set U : ℝ := (eLpNorm u n μT).toReal
  set V : ℝ := (eLpNorm v n μT).toReal
  have hU_nn : 0 ≤ U := ENNReal.toReal_nonneg
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hV_pow : V ^ n = ∫ x : AddCircle (1 : ℝ), v x ^ n ∂μT := by
    refine (toReal_eLpNorm_pow_eq_integral_abs_pow hvc (by positivity)).trans
      (integral_congr_ae (ae_of_all _ fun _ ↦ ?_))
    dsimp only [n]; rw [pow_mul, pow_mul, sq_abs]
  have hc0_le_U : |(c 0).re| ≤ U := by
    have hc0_int : (c 0).re = ∫ x : AddCircle (1 : ℝ), u x ∂μT := by
      have hc0_eq : c 0 = ∫ x : AddCircle (1 : ℝ), (u x : ℂ) ∂μT := by
        rw [← hufun_eq, ← fourierCoeff_sum_Icc c N (k := 0) (by simp), fourierCoeff]; simp
      have hre_u := integral_re (integrable_of_continuous (f := fun x ↦ (u x : ℂ))
        (Complex.continuous_ofReal.comp huc))
      simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre_u
      rw [hc0_eq, ← hre_u]
    rw [hc0_int, ← Real.norm_eq_abs]
    exact norm_integral_le_eLpNorm_toReal (integrable_of_continuous huc) (by norm_cast; omega)
      (memLp_of_continuous huc n)
  have hV_bound : V ^ n ≤ U ^ n + ∑ k ∈ Finset.range (m + 1),
      (n.choose (2 * k) : ℝ) * (U ^ (n - 2 * k) * V ^ (2 * k)) := by
    rw [hV_pow, hvn_abs, hterm_eq]
    refine (abs_sub _ _).trans (add_le_add (by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc0_le_U n) ?_)
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := norm_integral_le_integral_norm (μ := μT) (fun x : AddCircle (1 : ℝ) ↦
      (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * u x ^ (n - 2 * k) * v x ^ (2 * k))
    have h2 : (fun x : AddCircle (1 : ℝ) ↦ ‖(-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) *
        u x ^ (n - 2 * k) * v x ^ (2 * k)‖) =
        fun x ↦ (n.choose (2 * k) : ℝ) * (|u x| ^ (n - 2 * k) * |v x| ^ (2 * k)) := by
      funext x
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow, mul_assoc]
    rw [Real.norm_eq_abs, h2, integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (integral_abs_pow_mul_abs_pow_le huc hvc m k hk_le) (Nat.cast_nonneg _))
  set R : ℝ := 2 * (2 : ℝ) ^ n + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  by_contra! hgt
  have hV_pos : 0 < V := lt_of_le_of_lt (mul_nonneg (by positivity) hU_nn) hgt
  have hUV : U ≤ V / R := (le_div_iff₀ hR_pos).mpr (by linarith)
  have hterm_le : ∀ k ∈ Finset.range (m + 1), U ^ (n - 2 * k) * V ^ (2 * k) ≤ V ^ n / R := by
    intro k hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : U ^ (n - 2 * k) ≤ V ^ (n - 2 * k) / R := by
      refine (pow_le_pow_left₀ hU_nn hUV _).trans ?_
      rw [div_pow]
      exact div_le_div_of_nonneg_left (pow_nonneg hV_nn _) hR_pos
        (le_self_pow₀ hR1 (by dsimp [n]; omega))
    calc U ^ (n - 2 * k) * V ^ (2 * k)
        ≤ (V ^ (n - 2 * k) / R) * V ^ (2 * k) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hV_nn _)
      _ = V ^ n / R := by
          rw [div_mul_eq_mul_div, ← pow_add, Nat.sub_add_cancel (by dsimp [n]; omega)]
  have hUn_le : U ^ n ≤ V ^ n / R := by
    refine (pow_le_pow_left₀ hU_nn hUV n).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg hV_nn _) hR_pos
      (le_self_pow₀ hR1 (by dsimp [n]; omega))
  have hsum_choose : ∑ k ∈ Finset.range (m + 1), (n.choose (2 * k) : ℝ) ≤ (2 : ℝ) ^ n := by
    calc ∑ k ∈ Finset.range (m + 1), (n.choose (2 * k) : ℝ)
        ≤ ∑ k ∈ Finset.range (m + 1 + 1), (n.choose (2 * k) : ℝ) +
            ∑ k ∈ Finset.range (m + 1), (n.choose (2 * k + 1) : ℝ) := by
          rw [Finset.sum_range_succ (fun k ↦ (n.choose (2 * k) : ℝ)) (m + 1)]
          have h2 : 0 ≤ ∑ k ∈ Finset.range (m + 1), (n.choose (2 * k + 1) : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          linarith [Nat.cast_nonneg (α := ℝ) (n.choose (2 * (m + 1)))]
      _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) := by
          simpa [n] using (sum_range_even_add_odd (M := m + 1) (fun j ↦ (n.choose j : ℝ))).symm
      _ = (2 : ℝ) ^ n := by exact_mod_cast Nat.sum_range_choose n
  have hcomb : V ^ n ≤ (1 + (2 : ℝ) ^ n) * (V ^ n / R) := by
    calc V ^ n
        ≤ V ^ n / R + ∑ k ∈ Finset.range (m + 1), (n.choose (2 * k) : ℝ) * (V ^ n / R) :=
          hV_bound.trans (add_le_add hUn_le (Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hterm_le k hk) (Nat.cast_nonneg _)))
      _ = (1 + ∑ k ∈ Finset.range (m + 1), (n.choose (2 * k) : ℝ)) * (V ^ n / R) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (1 + (2 : ℝ) ^ n) * (V ^ n / R) := by gcongr
  have hlt : (1 + (2 : ℝ) ^ n) * (V ^ n / R) < V ^ n := by
    have h1 := mul_lt_mul_of_pos_right (show 1 + (2 : ℝ) ^ n < R by
      dsimp [R]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n])
      (div_pos (pow_pos hV_pos n) hR_pos)
    simpa [mul_div_cancel₀ _ hR_pos.ne'] using h1
  linarith

private theorem trig_real_eLpNorm_posPart_le (m N : ℕ) (c : ℤ → ℂ)
    (hreal : ∀ x : AddCircle (1 : ℝ),
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourier (T := (1 : ℝ)) n x).im = 0) :
    let u : AddCircle (1 : ℝ) → ℂ :=
      fun x ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourier (T := (1 : ℝ)) n x
    let p_plus : AddCircle (1 : ℝ) → ℂ :=
      fun x ↦ ∑ n ∈ Finset.Icc (0 : ℤ) N, c n * fourier (T := (1 : ℝ)) n x
    eLpNorm p_plus ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT ≤
      (((2 : ℝ≥0) ^ (2 * (m + 1)) + 2 : ℝ≥0) : ℝ≥0∞) *
        eLpNorm u ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT := by
  intro u p_plus
  set n : ℕ := 2 * (m + 1)
  set u₀ : AddCircle (1 : ℝ) → ℝ := fun x ↦ (u x).re
  set gplus : AddCircle (1 : ℝ) → ℂ :=
    fun x ↦ ∑ k ∈ Finset.Icc (1 : ℤ) N, c k * fourier (T := (1 : ℝ)) k x
  set v₀ : AddCircle (1 : ℝ) → ℝ := fun x ↦ 2 * (gplus x).im
  have hu_eq : u = fun x ↦ (u₀ x : ℂ) := funext fun x ↦ Complex.ext rfl (hreal x)
  have huc : Continuous u := by fun_prop
  have hu₀c : Continuous u₀ := Complex.continuous_re.comp huc
  have hgc : Continuous gplus := by fun_prop
  have hv₀c : Continuous v₀ := continuous_const.mul (Complex.continuous_im.comp hgc)
  have hv_bound := trig_real_conjugate_eLpNorm_le m N c hreal
  dsimp only at hv_bound
  have hc0_eq : c 0 = ∫ x : AddCircle (1 : ℝ), u x ∂μT := by
    have hf0 := fourierCoeff_sum_Icc c N (k := 0) (by simp)
    rw [← hf0, fourierCoeff]; simp [u]
  have hc0_le : ‖c 0‖ ≤ (eLpNorm u n μT).toReal := by
    rw [hc0_eq]
    exact norm_integral_le_eLpNorm_toReal (integrable_of_continuous huc) (by norm_cast; omega)
      (memLp_of_continuous huc n)
  have hp_id : p_plus = fun x ↦ (2⁻¹ : ℂ) * (u x + c 0 + Complex.I * (v₀ x : ℂ)) := by
    have hIcc : Finset.Icc (0 : ℤ) N = insert (0 : ℤ) (Finset.Icc (1 : ℤ) N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0n : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) N := by simp [Finset.mem_Icc]
    have huv := (trig_real_conj_split N c hreal).2
    funext x
    change (∑ k ∈ Finset.Icc (0 : ℤ) N, c k * fourier (T := (1 : ℝ)) k x) =
      (2⁻¹ : ℂ) * (u x + c 0 + Complex.I * (v₀ x : ℂ))
    rw [hIcc, Finset.sum_insert h0n, fourier_zero (T := (1 : ℝ)), mul_one,
      add_right_comm (u x) (c 0), huv x]
    change c 0 + gplus x = (2⁻¹ : ℂ) * (c 0 + 2 * gplus x + c 0)
    ring
  have hnorm_u : eLpNorm u₀ n μT = eLpNorm u n μT :=
    eLpNorm_congr_norm_ae hu₀c.aestronglyMeasurable huc.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [hu_eq]; simp [Real.norm_eq_abs])
  have hn1 : (1 : ℝ≥0∞) ≤ n := by norm_cast; omega
  have hpt : ∀ x, ‖p_plus x‖ ≤ 2⁻¹ * (‖u x‖ + ‖c 0‖ + ‖v₀ x‖) := fun x ↦ by
    rw [hp_id, norm_mul, norm_inv, Complex.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖u x + c 0 + Complex.I * (v₀ x : ℂ)‖
        ≤ ‖u x + c 0‖ + ‖Complex.I * (v₀ x : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖u x‖ + ‖c 0‖) + ‖v₀ x‖ := by
          gcongr
          · exact norm_add_le _ _
          · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  have heLp_le : eLpNorm p_plus n μT ≤
      ENNReal.ofReal (2⁻¹) * (eLpNorm u n μT + ENNReal.ofReal ‖c 0‖ + eLpNorm v₀ n μT) := by
    have h1 : eLpNorm p_plus n μT ≤
        eLpNorm (fun x ↦ (2⁻¹ : ℝ) * (‖u x‖ + ‖c 0‖ + ‖v₀ x‖)) n μT :=
      eLpNorm_mono_ae (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt x)
    have h2 : eLpNorm ((2⁻¹ : ℝ) • fun x ↦ ‖u x‖ + ‖c 0‖ + ‖v₀ x‖) n μT =
        ENNReal.ofReal (2⁻¹) * eLpNorm (fun x ↦ ‖u x‖ + ‖c 0‖ + ‖v₀ x‖) n μT := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    have h3 : eLpNorm (fun x ↦ ‖u x‖ + ‖c 0‖ + ‖v₀ x‖) n μT ≤
        eLpNorm (fun x ↦ ‖u x‖ + ‖c 0‖) n μT + eLpNorm (fun x ↦ ‖v₀ x‖) n μT :=
      eLpNorm_add_le hn1
    have h4 : eLpNorm (fun x ↦ ‖u x‖ + ‖c 0‖) n μT ≤
        eLpNorm (fun x ↦ ‖u x‖) n μT + eLpNorm (fun _ : AddCircle (1 : ℝ) ↦ ‖c 0‖) n μT :=
      eLpNorm_add_le hn1
    have hc_const : eLpNorm (fun _ : AddCircle (1 : ℝ) ↦ ‖c 0‖) n μT = ENNReal.ofReal ‖c 0‖ := by
      rw [eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero μT), measure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_norm]
    refine h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    calc eLpNorm (fun x ↦ ‖u x‖ + ‖c 0‖ + ‖v₀ x‖) n μT
        ≤ (eLpNorm (fun x ↦ ‖u x‖) n μT + eLpNorm (fun _ : AddCircle (1 : ℝ) ↦ ‖c 0‖) n μT) +
            eLpNorm (fun x ↦ ‖v₀ x‖) n μT := h3.trans (add_le_add h4 le_rfl)
      _ = eLpNorm u n μT + ENNReal.ofReal ‖c 0‖ + eLpNorm v₀ n μT := by
          rw [eLpNorm_norm u huc.aestronglyMeasurable,
            eLpNorm_norm v₀ hv₀c.aestronglyMeasurable, hc_const]
  have hc0_enn : ENNReal.ofReal ‖c 0‖ ≤ eLpNorm u n μT := by
    rw [← ENNReal.ofReal_toReal (memLp_of_continuous huc n).eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hc0_le
  have hv_enn : eLpNorm v₀ n μT ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ n + 1) * eLpNorm u n μT := by
    rw [hnorm_u] at hv_bound
    rw [← ENNReal.ofReal_toReal (memLp_of_continuous hv₀c n).eLpNorm_lt_top.ne,
      ← ENNReal.ofReal_toReal (memLp_of_continuous huc n).eLpNorm_lt_top.ne,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hv_bound
  have hconst_le : ENNReal.ofReal (2⁻¹ * (1 + 1 + (2 * (2 : ℝ) ^ n + 1))) ≤
      (((2 : ℝ≥0) ^ n + 2 : ℝ≥0) : ℝ≥0∞) := by
    have hring : (2⁻¹ : ℝ) * (1 + 1 + (2 * (2 : ℝ) ^ n + 1)) ≤ ((2 : ℝ≥0) ^ n + 2 : ℝ≥0) := by
      push_cast; linarith
    exact (ENNReal.ofReal_le_ofReal hring).trans_eq ENNReal.ofReal_coe_nnreal
  calc eLpNorm p_plus n μT
      ≤ ENNReal.ofReal (2⁻¹) * (eLpNorm u n μT + eLpNorm u n μT +
          ENNReal.ofReal (2 * (2 : ℝ) ^ n + 1) * eLpNorm u n μT) :=
        heLp_le.trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add_right hc0_enn _) hv_enn) (by positivity))
    _ = (ENNReal.ofReal (2⁻¹) * (1 + 1 + ENNReal.ofReal (2 * (2 : ℝ) ^ n + 1))) *
          eLpNorm u n μT := by ring
    _ = ENNReal.ofReal (2⁻¹ * (1 + 1 + (2 * (2 : ℝ) ^ n + 1))) * eLpNorm u n μT := by
        congr 1; symm
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ (((2 : ℝ≥0) ^ n + 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm u n μT := by gcongr

private theorem trig_eLpNorm_posPart_le (m : ℕ) (s : Finset ℤ) (a : ℤ → ℂ) :
    let p_full : AddCircle (1 : ℝ) → ℂ :=
      fun x ↦ ∑ j ∈ s, a j * fourier (T := (1 : ℝ)) j x
    let p_plus : AddCircle (1 : ℝ) → ℂ :=
      fun x ↦ ∑ j ∈ s, if 0 ≤ j then a j * fourier (T := (1 : ℝ)) j x else 0
    eLpNorm p_plus ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT ≤
      ((2 * ((2 : ℝ≥0) ^ (2 * (m + 1)) + 2) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm p_full ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT := by
  intro p_full p_plus
  set n : ℕ := 2 * (m + 1)
  set N : ℕ := s.sup Int.natAbs
  set c : ℤ → ℂ := fun j ↦ if j ∈ s then a j else 0
  have hs_sub : s ⊆ Finset.Icc (-(N : ℤ)) N := fun j hj ↦ by
    have hle : j.natAbs ≤ N := Finset.le_sup hj
    rw [Finset.mem_Icc]; omega
  have hp_full_eq : p_full =
      fun x ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * fourier (T := (1 : ℝ)) j x := by
    funext x; dsimp [p_full, c]; symm
    rw [← Finset.sum_subset hs_sub]
    · simp only [ite_mul, zero_mul]; exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    · intro j _ hjs; simp [hjs]
  have hp_plus_eq : p_plus =
      fun x ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N, c j * fourier (T := (1 : ℝ)) j x := by
    funext x; dsimp [p_plus, c]
    have hs0 : s.filter (fun j : ℤ ↦ 0 ≤ j) ⊆ Finset.Icc (0 : ℤ) N := fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      have := hs_sub hj.1; rw [Finset.mem_Icc] at this ⊢; exact ⟨hj.2, this.2⟩
    rw [← Finset.sum_filter]; symm
    rw [← Finset.sum_subset hs0]
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_filter] at hj; simp [hj.1]
    · intro j hj hjn; rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter] at hjn
      simp only [ite_mul, zero_mul]
      exact ite_eq_right_iff.mpr fun hs ↦ absurd ⟨hs, hj.1⟩ hjn
  set c_re : ℤ → ℂ := fun j ↦ (c j + star (c (-j))) / 2
  set c_im : ℤ → ℂ := fun j ↦ (c j - star (c (-j))) / (2 * Complex.I)
  have hstar_sum : ∀ x : AddCircle (1 : ℝ),
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, star (c (-j)) * fourier (T := (1 : ℝ)) j x =
        star (p_full x) := fun x ↦ by
    rw [hp_full_eq]; simp only [star_sum, star_mul']
    refine Finset.sum_bij (fun j _ ↦ -j) (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ⟨-k, by
        simp only [Finset.mem_Icc] at hk ⊢; omega, by simp⟩)
      (fun j _ ↦ by rw [RCLike.star_def, ← fourier_neg, neg_neg])
  have hre_id : ∀ x : AddCircle (1 : ℝ),
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c_re j * fourier (T := (1 : ℝ)) j x =
        ((p_full x).re : ℂ) := fun x ↦ by
    have heq : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c_re j * fourier (T := (1 : ℝ)) j x =
        (∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * fourier (T := (1 : ℝ)) j x +
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N, star (c (-j)) * fourier (T := (1 : ℝ)) j x) / 2 := by
      simp only [c_re, add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div,
        ← Finset.sum_div]
    rw [heq, ← congrFun hp_full_eq x, hstar_sum x]
    apply Complex.ext <;> simp [RCLike.star_def]
  have him_id : ∀ x : AddCircle (1 : ℝ),
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c_im j * fourier (T := (1 : ℝ)) j x =
        ((p_full x).im : ℂ) := fun x ↦ by
    have heq : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c_im j * fourier (T := (1 : ℝ)) j x =
        (∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * fourier (T := (1 : ℝ)) j x -
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N, star (c (-j)) * fourier (T := (1 : ℝ)) j x) /
            (2 * Complex.I) := by
      simp only [c_im, sub_div, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div,
        ← Finset.sum_div]
    rw [heq, ← congrFun hp_full_eq x, hstar_sum x]
    have hsub : p_full x - star (p_full x) = 2 * ((p_full x).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [RCLike.star_def, two_mul]
    rw [hsub]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp
    field_simp
  have hbound_re := trig_real_eLpNorm_posPart_le m N c_re (fun x ↦ by rw [hre_id x]; simp)
  have hbound_im := trig_real_eLpNorm_posPart_le m N c_im (fun x ↦ by rw [him_id x]; simp)
  dsimp only at hbound_re hbound_im
  have hsplit : p_plus =
      (fun x ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N, c_re j * fourier (T := (1 : ℝ)) j x) +
        Complex.I • fun x ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N, c_im j * fourier (T := (1 : ℝ)) j x := by
    funext x
    rw [hp_plus_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc_eq : c_re j + Complex.I * c_im j = c j := by
      dsimp [c_re, c_im]; have hI : Complex.I ≠ 0 := Complex.I_ne_zero; field_simp; ring
    rw [← hc_eq]; ring
  have hp_full_cont : Continuous p_full := by fun_prop
  have hnorm_re : eLpNorm (fun x ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      c_re j * fourier (T := (1 : ℝ)) j x) n μT ≤ eLpNorm p_full n μT :=
    eLpNorm_mono_ae (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [hre_id x, Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
  have hnorm_im : eLpNorm (fun x ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      c_im j * fourier (T := (1 : ℝ)) j x) n μT ≤ eLpNorm p_full n μT :=
    eLpNorm_mono_ae (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [him_id x, Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_im_le_norm _)
  have hn1 : (1 : ℝ≥0∞) ≤ n := by norm_cast; omega
  have hI_smul : eLpNorm (Complex.I • fun x ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N,
      c_im j * fourier (T := (1 : ℝ)) j x) n μT =
      eLpNorm (fun x ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N,
        c_im j * fourier (T := (1 : ℝ)) j x) n μT := by
    rw [eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_I, ENNReal.coe_one, one_mul]
  calc eLpNorm p_plus n μT
      ≤ eLpNorm (fun x ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N, c_re j * fourier (T := (1 : ℝ)) j x) n μT +
          eLpNorm (Complex.I • fun x ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N,
            c_im j * fourier (T := (1 : ℝ)) j x) n μT := by rw [hsplit]; exact eLpNorm_add_le hn1
    _ ≤ (((2 : ℝ≥0) ^ n + 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm p_full n μT +
          (((2 : ℝ≥0) ^ n + 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm p_full n μT := by
        rw [hI_smul]
        exact add_le_add (hbound_re.trans (mul_le_mul_of_nonneg_left hnorm_re (by positivity)))
          (hbound_im.trans (mul_le_mul_of_nonneg_left hnorm_im (by positivity)))
    _ = ((2 * ((2 : ℝ≥0) ^ n + 2) : ℝ≥0) : ℝ≥0∞) * eLpNorm p_full n μT := by push_cast; ring

/-! ### Strong-Type Estimate on `L² ∩ Lᵖ` (`1 < p < ∞`) -/

private theorem starProjection_fourierLp (n : ℤ) :
    TauCeti.hardySubmodule.starProjection (fourierLp (T := 1) 2 n) =
      if 0 ≤ n then fourierLp (T := 1) 2 n else 0 := by
  apply (fourierBasis (T := (1 : ℝ))).repr.injective
  ext k
  rw [fourierBasis_repr, TauCeti.fourierCoeff_hardySubmodule_starProjection,
    TauCeti.fourierCoeff_fourierLp]
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte]
    rw [fourierBasis_repr, TauCeti.fourierCoeff_fourierLp]
    by_cases hkn : k = n
    · simp only [hkn, hn, ↓reduceIte]
    · simp only [hkn, ↓reduceIte, ite_self]
  · simp only [hn, ↓reduceIte, map_zero, FunLike.coe_zero, Pi.zero_apply]
    split_ifs with hk hkn
    · exact absurd hkn (fun h ↦ hn (h ▸ hk))
    · rfl
    · rfl

private theorem mem_span_range_exists_finset {E : Type*} [AddCommGroup E] [Module ℂ E]
    {v : ℤ → E} {x : E} (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ), x = ∑ j ∈ s, a j • v j := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
  obtain ⟨c, rfl⟩ := hx
  exact ⟨c.support, c, by simp [Finsupp.sum]⟩

private theorem coeFn_finset_sum_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Finset ℤ) (a : ℤ → ℂ) :
    ((∑ j ∈ s, a j • fourierLp (T := 1) p j : Lp ℂ p μT) : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT]
      fun x ↦ ∑ j ∈ s, a j * fourier (T := (1 : ℝ)) j x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ p μT
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    have heq : (fun x ↦ ∑ k ∈ insert j s, a k * fourier (T := (1 : ℝ)) k x) =
        fun x ↦ a j * fourier (T := (1 : ℝ)) j x +
          ∑ k ∈ s, a k * fourier (T := (1 : ℝ)) k x := by
      funext x; rw [Finset.sum_insert hjs]
    rw [heq]
    filter_upwards [Lp.coeFn_add (a j • fourierLp (T := 1) p j)
        (∑ k ∈ s, a k • fourierLp (T := 1) p k),
      Lp.coeFn_smul (a j) (fourierLp (T := 1) p j), coeFn_fourierLp (T := 1) p j, ih]
      with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

private theorem eLpNorm_starProjection_even_le (m : ℕ) (f : Lp ℂ 2 μT)
    (hf : MemLp (f : AddCircle (1 : ℝ) → ℂ) ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT) :
    eLpNorm (TauCeti.hardySubmodule.starProjection f : AddCircle (1 : ℝ) → ℂ)
        ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT ≤
      ((2 * ((2 : ℝ≥0) ^ (2 * (m + 1)) + 2) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (f : AddCircle (1 : ℝ) → ℂ) ((2 * (m + 1) : ℕ) : ℝ≥0∞) μT := by
  set n : ℕ := 2 * (m + 1)
  set r : ℝ≥0∞ := (n : ℝ≥0∞)
  set C : ℝ≥0 := 2 * ((2 : ℝ≥0) ^ n + 2)
  have hn_ge : 2 ≤ n := by dsimp [n]; omega
  have hr2 : (2 : ℝ≥0∞) ≤ r := by dsimp [r]; exact_mod_cast hn_ge
  have hrtop : r ≠ ∞ := ENNReal.natCast_ne_top n
  have : Fact (1 ≤ r) := ⟨one_le_two.trans hr2⟩
  set f_r : Lp ℂ r μT := hf.toLp f
  have hf_dense :
      f_r ∈ closure (Submodule.span ℂ (Set.range (fourierLp (T := 1) r)) : Set (Lp ℂ r μT)) := by
    change f_r ∈ ((Submodule.span ℂ (Set.range (fourierLp (T := 1) r))).topologicalClosure :
      Set (Lp ℂ r μT))
    rw [span_fourierLp_closure_eq_top hrtop]; trivial
  have happrox : ∀ k : ℕ, ∃ P : Lp ℂ r μT,
      P ∈ Submodule.span ℂ (Set.range (fourierLp (T := 1) r)) ∧
        dist P f_r < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨y, hy, hd⟩ :=
      Metric.mem_closure_iff.mp hf_dense (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨y, hy, by simpa [dist_comm] using hd⟩
  choose P hP_mem hP_dist using happrox
  have hP_repr : ∀ k : ℕ, ∃ (s : Finset ℤ) (a : ℤ → ℂ),
      P k = ∑ j ∈ s, a j • fourierLp (T := 1) r j :=
    fun k ↦ mem_span_range_exists_finset (hP_mem k)
  choose s a hPa using hP_repr
  let p_fun : ℕ → AddCircle (1 : ℝ) → ℂ :=
    fun k x ↦ ∑ j ∈ s k, a k j * fourier (T := (1 : ℝ)) j x
  let q_fun : ℕ → AddCircle (1 : ℝ) → ℂ :=
    fun k x ↦ ∑ j ∈ s k, if 0 ≤ j then a k j * fourier (T := (1 : ℝ)) j x else 0
  let P2 : ℕ → Lp ℂ 2 μT := fun k ↦ ∑ j ∈ s k, a k j • fourierLp (T := 1) 2 j
  let Q2 : ℕ → Lp ℂ 2 μT :=
    fun k ↦ ∑ j ∈ s k, if 0 ≤ j then a k j • fourierLp (T := 1) 2 j else 0
  have hP_ae : ∀ k, (P k : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT] p_fun k := fun k ↦ by
    rw [hPa k]; exact coeFn_finset_sum_fourierLp r (s k) (a k)
  have hP2_ae : ∀ k, (P2 k : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT] p_fun k :=
    fun k ↦ coeFn_finset_sum_fourierLp 2 (s k) (a k)
  have hQ2_ae : ∀ k, (Q2 k : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT] q_fun k := fun k ↦ by
    have h1 : Q2 k = ∑ j ∈ s k, (if 0 ≤ j then a k j else 0) • fourierLp (T := 1) 2 j :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    have h2 : q_fun k = fun x ↦
        ∑ j ∈ s k, (if 0 ≤ j then a k j else 0) * fourier (T := (1 : ℝ)) j x := by
      funext x; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [h1, h2]
    exact coeFn_finset_sum_fourierLp 2 (s k) (fun j ↦ if 0 ≤ j then a k j else 0)
  have hstar_P2 : ∀ k, TauCeti.hardySubmodule.starProjection (P2 k) = Q2 k := fun k ↦ by
    dsimp [P2, Q2]; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, starProjection_fourierLp]; split_ifs <;> simp
  have hP_tendsto : Tendsto P atTop (𝓝 f_r) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
    refine ⟨K, fun k hk ↦ (hP_dist k).trans ?_⟩
    rw [one_div, inv_lt_comm₀ (by positivity) hε]
    have hK' : ε⁻¹ < (K : ℝ) + 1 := hK.trans (by linarith)
    exact hK'.trans_le (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hP2_tendsto : Tendsto P2 atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop] at hP_tendsto ⊢; intro ε hε
    obtain ⟨K, hK⟩ := hP_tendsto ε hε
    refine ⟨K, fun k hk ↦ (lt_of_le_of_lt ?_ (hK k hk))⟩
    rw [Lp.dist_def, Lp.dist_def]
    refine ENNReal.toReal_mono ((Lp.memLp (P k)).sub (Lp.memLp f_r)).eLpNorm_lt_top.ne ?_
    have he1 : eLpNorm ((P2 k : AddCircle (1 : ℝ) → ℂ) - (f : AddCircle (1 : ℝ) → ℂ)) 2 μT =
        eLpNorm ((P k : AddCircle (1 : ℝ) → ℂ) - (f_r : AddCircle (1 : ℝ) → ℂ)) 2 μT := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hP2_ae k, hP_ae k, hf.coeFn_toLp] with x h3 h4 h5
      rw [Pi.sub_apply, Pi.sub_apply, h3, h4, h5]
    rw [he1]; exact eLpNorm_le_eLpNorm_of_exponent_le hr2
  have hQ2_tendsto : Tendsto Q2 atTop (𝓝 (TauCeti.hardySubmodule.starProjection f)) := by
    have ht := (TauCeti.hardySubmodule.starProjection.continuous.tendsto f).comp hP2_tendsto
    simpa [Function.comp_def, hstar_P2] using ht
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hQ2_tendsto).exists_seq_tendsto_ae
  have hae_q : ∀ᵐ x ∂μT, Tendsto (fun k ↦ q_fun (ns k) x) atTop
      (𝓝 ((TauCeti.hardySubmodule.starProjection f : AddCircle (1 : ℝ) → ℂ) x)) := by
    filter_upwards [hae, ae_all_iff.mpr fun k ↦ hQ2_ae (ns k)] with x hx heqx
    exact hx.congr fun k ↦ heqx k
  have hq_cont : ∀ k, Continuous (q_fun k) := fun k ↦
    continuous_finsetSum (s k) fun j _ ↦ by
      split_ifs
      · exact continuous_const.mul (fourier _).continuous
      · exact continuous_const
  have hfatou : eLpNorm (TauCeti.hardySubmodule.starProjection f : AddCircle (1 : ℝ) → ℂ) r μT ≤
      atTop.liminf fun k ↦ eLpNorm (q_fun (ns k)) r μT :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (hq_cont (ns k)).aestronglyMeasurable)
      _ (Lp.aestronglyMeasurable _) hae_q
  have hp_norm_eq : ∀ k, eLpNorm (p_fun (ns k)) r μT = ENNReal.ofReal ‖P (ns k)‖ := fun k ↦ by
    rw [← eLpNorm_congr_ae (hP_ae (ns k)), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp (P (ns k))).eLpNorm_lt_top.ne]
  have hf_norm_eq : ENNReal.ofReal ‖f_r‖ = eLpNorm (f : AddCircle (1 : ℝ) → ℂ) r μT := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp f_r).eLpNorm_lt_top.ne]
    exact eLpNorm_congr_ae hf.coeFn_toLp
  have hp_norm_tendsto : Tendsto (fun k ↦ (C : ℝ≥0∞) * eLpNorm (p_fun (ns k)) r μT) atTop
      (𝓝 ((C : ℝ≥0∞) * eLpNorm (f : AddCircle (1 : ℝ) → ℂ) r μT)) := by
    have hnorm := ((ENNReal.continuous_ofReal.comp continuous_norm).tendsto f_r).comp
      (hP_tendsto.comp hns.tendsto_atTop)
    dsimp only [Function.comp_def] at hnorm
    rw [hf_norm_eq] at hnorm
    exact ENNReal.Tendsto.const_mul (hnorm.congr fun k ↦ (hp_norm_eq k).symm)
      (Or.inr ENNReal.coe_ne_top)
  calc eLpNorm (TauCeti.hardySubmodule.starProjection f : AddCircle (1 : ℝ) → ℂ) r μT
      ≤ atTop.liminf fun k ↦ eLpNorm (q_fun (ns k)) r μT := hfatou
    _ ≤ atTop.liminf fun k ↦ (C : ℝ≥0∞) * eLpNorm (p_fun (ns k)) r μT :=
        liminf_le_liminf (Eventually.of_forall fun k ↦ trig_eLpNorm_posPart_le m (s _) (a _))
    _ = (C : ℝ≥0∞) * eLpNorm (f : AddCircle (1 : ℝ) → ℂ) r μT :=
        hp_norm_tendsto.liminf_eq

private theorem eLpNorm_starProjection_le_of_two_lt {p : ℝ≥0∞} (hp2 : 2 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 μT, MemLp (f : AddCircle (1 : ℝ) → ℂ) p μT →
      eLpNorm (TauCeti.hardySubmodule.starProjection f : AddCircle (1 : ℝ) → ℂ) p μT ≤
        C * eLpNorm (f : AddCircle (1 : ℝ) → ℂ) p μT := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_two.trans hp2).ne' hp
  have hp2_real : (2 : ℝ) < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp2
  obtain ⟨m, hm⟩ := exists_nat_gt (p.toReal / 2)
  set n : ℕ := 2 * (m + 1)
  set r : ℝ≥0∞ := (n : ℝ≥0∞)
  have hn_real : p.toReal < (n : ℝ) := by dsimp [n]; push_cast; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := hp_pos.trans hn_real
  have hden_pos : 0 < (2 : ℝ)⁻¹ - (n : ℝ)⁻¹ :=
    sub_pos.mpr (inv_strictAnti₀ zero_lt_two (hp2_real.trans hn_real))
  have hnum_pos : 0 < (2 : ℝ)⁻¹ - p.toReal⁻¹ :=
    sub_pos.mpr (inv_strictAnti₀ zero_lt_two hp2_real)
  have hnum_lt : (2 : ℝ)⁻¹ - p.toReal⁻¹ < (2 : ℝ)⁻¹ - (n : ℝ)⁻¹ :=
    sub_lt_sub_left (inv_strictAnti₀ hp_pos hn_real) _
  set θ : ℝ := ((2 : ℝ)⁻¹ - p.toReal⁻¹) / ((2 : ℝ)⁻¹ - (n : ℝ)⁻¹)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hnum_lt⟩
  have hpinv_real : p.toReal⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * (n : ℝ)⁻¹ := by
    have hp0 : p.toReal ≠ 0 := hp_pos.ne'
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    dsimp [θ]
    field_simp
    ring
  have hpinv : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * r⁻¹ := by
    rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_inv_of_pos hp_pos, hpinv_real,
      ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ.2.le) (by positivity))
        (mul_nonneg hθ.1.le (by positivity)),
      ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2.le), ENNReal.ofReal_mul hθ.1.le,
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_inv_of_pos hn_pos,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  let T_sf : SimpleFunc (AddCircle (1 : ℝ)) ℂ →ₗ[ℂ] (AddCircle (1 : ℝ) →ₘ[μT] ℂ) :=
    { toFun := fun g ↦
        (TauCeti.hardySubmodule.starProjection
          ((SimpleFunc.memLp_of_isFiniteMeasure g 2 μT).toLp g) : AddCircle (1 : ℝ) →ₘ[μT] ℂ)
      map_add' := fun g₁ g₂ ↦ by
        have h : TauCeti.hardySubmodule.starProjection
            ((SimpleFunc.memLp_of_isFiniteMeasure (g₁ + g₂) 2 μT).toLp (g₁ + g₂)) =
            TauCeti.hardySubmodule.starProjection
              ((SimpleFunc.memLp_of_isFiniteMeasure g₁ 2 μT).toLp g₁) +
              TauCeti.hardySubmodule.starProjection
                ((SimpleFunc.memLp_of_isFiniteMeasure g₂ 2 μT).toLp g₂) := by
          rw [← map_add]; congr 1
        exact congrArg (fun u : Lp ℂ 2 μT ↦ (u : AddCircle (1 : ℝ) →ₘ[μT] ℂ)) h
      map_smul' := fun c g ↦ by
        have h : TauCeti.hardySubmodule.starProjection
            ((SimpleFunc.memLp_of_isFiniteMeasure (c • g) 2 μT).toLp (c • g)) =
            c • TauCeti.hardySubmodule.starProjection
              ((SimpleFunc.memLp_of_isFiniteMeasure g 2 μT).toLp g) := by
          rw [← map_smul]; congr 1
        exact congrArg (fun u : Lp ℂ 2 μT ↦ (u : AddCircle (1 : ℝ) →ₘ[μT] ℂ)) h }
  set M₁ : ℝ≥0 := 2 * ((2 : ℝ≥0) ^ n + 2)
  set C : ℝ≥0 := M₁ ^ θ
  have h₂ : ∀ g : SimpleFunc (AddCircle (1 : ℝ)) ℂ,
      eLpNorm (T_sf g) 2 μT ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm (g : AddCircle (1 : ℝ) → ℂ) 2 μT :=
    fun g ↦ by
      have hg2 := SimpleFunc.memLp_of_isFiniteMeasure g 2 μT
      have hle := ContinuousLinearMap.eLpNorm_apply_le_of_norm_le
        TauCeti.hardySubmodule.starProjection (M := (1 : ℝ≥0))
        (by simpa using TauCeti.hardySubmodule.starProjection_norm_le) (hg2.toLp g)
      dsimp only [T_sf]
      exact hle.trans_eq (by rw [eLpNorm_congr_ae hg2.coeFn_toLp])
  have hr_bound : ∀ g : SimpleFunc (AddCircle (1 : ℝ)) ℂ,
      eLpNorm (T_sf g) r μT ≤ (M₁ : ℝ≥0∞) * eLpNorm (g : AddCircle (1 : ℝ) → ℂ) r μT :=
    fun g ↦ by
      have hg2 := SimpleFunc.memLp_of_isFiniteMeasure g 2 μT
      have hgr : MemLp (hg2.toLp g : AddCircle (1 : ℝ) → ℂ) r μT :=
        (SimpleFunc.memLp_of_isFiniteMeasure g r μT).ae_eq hg2.coeFn_toLp.symm
      exact (eLpNorm_starProjection_even_le m (hg2.toLp g) hgr).trans_eq
        (by rw [eLpNorm_congr_ae hg2.coeFn_toLp])
  refine ⟨C, fun f _ ↦ Continuous.eLpNorm_apply_le_of_forall_simpleFunc
    TauCeti.hardySubmodule.starProjection.continuous ENNReal.ofNat_ne_top
    (fun g hg ↦ ?_) f⟩
  have hres : eLpNorm (TauCeti.hardySubmodule.starProjection (hg.toLp g) :
      AddCircle (1 : ℝ) → ℂ) p μT ≤
      (((1 : ℝ≥0) ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (g : AddCircle (1 : ℝ) → ℂ) p μT :=
    TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := T_sf)
      one_le_two (by dsimp [r]; norm_cast; omega) hθ hpinv hpinv hp h₂ hr_bound g
  simpa [C] using hres

private theorem eLpNorm_starProjection_le_of_lt_two {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 μT, MemLp (f : AddCircle (1 : ℝ) → ℂ) p μT →
      eLpNorm (TauCeti.hardySubmodule.starProjection f : AddCircle (1 : ℝ) → ℂ) p μT ≤
        C * eLpNorm (f : AddCircle (1 : ℝ) → ℂ) p μT := by
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
  set q : ℝ≥0∞ := p.conjExponent
  have hinv : p⁻¹ + q⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one p q
  have hqtop : q ≠ ∞ := fun hq ↦ by
    rw [hq, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hinv; exact hp1.ne' hinv
  have hq2 : 2 < q := by
    by_contra! hle
    have h3 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ < p⁻¹ + q⁻¹ :=
      ENNReal.add_lt_add_of_lt_of_le (by finiteness)
        (ENNReal.inv_lt_inv.mpr hp2) (ENNReal.inv_le_inv.mpr hle)
    rw [hinv, ENNReal.inv_two_add_inv_two] at h3; exact lt_irrefl 1 h3
  obtain ⟨C, hC⟩ := eLpNorm_starProjection_le_of_two_lt hq2 hqtop
  refine ⟨C, fun f hf ↦ ?_⟩
  set Pf := TauCeti.hardySubmodule.starProjection f
  have hPf_mem : MemLp (Pf : AddCircle (1 : ℝ) → ℂ) p μT := (Lp.memLp Pf).mono_exponent hp2.le
  have hptop : p ≠ ∞ := (hp2.trans (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  refine hPf_mem.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := q) hptop
    fun g hg ↦ ?_
  set g_star : SimpleFunc (AddCircle (1 : ℝ)) ℂ := g.map star
  have hg2 : MemLp (g_star : AddCircle (1 : ℝ) → ℂ) 2 μT :=
    SimpleFunc.memLp_of_isFiniteMeasure g_star 2 μT
  set g₂ : Lp ℂ 2 μT := hg2.toLp g_star
  have hg₂_norm : eLpNorm (g₂ : AddCircle (1 : ℝ) → ℂ) q μT =
      eLpNorm (g : AddCircle (1 : ℝ) → ℂ) q μT := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable g₂) g.aestronglyMeasurable ?_
    filter_upwards [hg2.coeFn_toLp] with x hx
    rw [hx, SimpleFunc.coe_map, Function.comp_apply, norm_star]
  have hg₂_mem_q : MemLp (g₂ : AddCircle (1 : ℝ) → ℂ) q μT := by
    rw [memLp_iff_eLpNorm_of_pos (zero_lt_two.trans hq2), hg₂_norm]; exact hg.eLpNorm_lt_top
  have hint_eq : ∫ x : AddCircle (1 : ℝ), (Pf : AddCircle (1 : ℝ) → ℂ) x * g x ∂μT =
      ∫ x : AddCircle (1 : ℝ),
        star ((TauCeti.hardySubmodule.starProjection g₂ : AddCircle (1 : ℝ) → ℂ) x) *
          (f : AddCircle (1 : ℝ) → ℂ) x ∂μT := by
    have hL : ⟪g₂, Pf⟫_ℂ = ∫ x : AddCircle (1 : ℝ), (Pf : AddCircle (1 : ℝ) → ℂ) x * g x ∂μT := by
      rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hg2.coeFn_toLp] with x hx
      rw [RCLike.inner_apply, hx, SimpleFunc.coe_map, Function.comp_apply]; simp [RCLike.star_def]
    have hR : ⟪TauCeti.hardySubmodule.starProjection g₂, f⟫_ℂ =
        ∫ x : AddCircle (1 : ℝ),
          star ((TauCeti.hardySubmodule.starProjection g₂ : AddCircle (1 : ℝ) → ℂ) x) *
            (f : AddCircle (1 : ℝ) → ℂ) x ∂μT := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
    rw [← hL, ← hR, ← Submodule.inner_starProjection_left_eq_right TauCeti.hardySubmodule g₂ f]
  have hstar_norm :
      eLpNorm (fun x ↦ star ((TauCeti.hardySubmodule.starProjection g₂ :
          AddCircle (1 : ℝ) → ℂ) x)) q μT =
        eLpNorm (TauCeti.hardySubmodule.starProjection g₂ : AddCircle (1 : ℝ) → ℂ) q μT :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _).star (Lp.aestronglyMeasurable _)
      (ae_of_all _ fun _ ↦ norm_star _)
  calc ‖∫ x : AddCircle (1 : ℝ), (Pf : AddCircle (1 : ℝ) → ℂ) x * g x ∂μT‖ₑ
      = ‖∫ x : AddCircle (1 : ℝ),
          star ((TauCeti.hardySubmodule.starProjection g₂ : AddCircle (1 : ℝ) → ℂ) x) *
            (f : AddCircle (1 : ℝ) → ℂ) x ∂μT‖ₑ := by rw [hint_eq]
    _ ≤ eLpNorm (fun x ↦ star ((TauCeti.hardySubmodule.starProjection g₂ :
            AddCircle (1 : ℝ) → ℂ) x)) q μT *
          eLpNorm (f : AddCircle (1 : ℝ) → ℂ) p μT :=
        TauCeti.enorm_integral_mul_le
    _ = eLpNorm (TauCeti.hardySubmodule.starProjection g₂ : AddCircle (1 : ℝ) → ℂ) q μT *
          eLpNorm (f : AddCircle (1 : ℝ) → ℂ) p μT := by rw [hstar_norm]
    _ ≤ ((C : ℝ≥0∞) * eLpNorm (g₂ : AddCircle (1 : ℝ) → ℂ) q μT) *
          eLpNorm (f : AddCircle (1 : ℝ) → ℂ) p μT := by
        gcongr; exact hC g₂ hg₂_mem_q
    _ = ((C : ℝ≥0∞) * eLpNorm (f : AddCircle (1 : ℝ) → ℂ) p μT) *
          eLpNorm (g : AddCircle (1 : ℝ) → ℂ) q μT := by
        rw [hg₂_norm]; ring

private theorem exists_eLpNorm_starProjection_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 μT, MemLp (f : AddCircle (1 : ℝ) → ℂ) p μT →
      eLpNorm (TauCeti.hardySubmodule.starProjection f : AddCircle (1 : ℝ) → ℂ) p μT ≤
        C * eLpNorm (f : AddCircle (1 : ℝ) → ℂ) p μT := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · exact eLpNorm_starProjection_le_of_lt_two hp1 hp2
  · exact ⟨1, fun f _ ↦ by
      simpa using ContinuousLinearMap.eLpNorm_apply_le_of_norm_le
        TauCeti.hardySubmodule.starProjection (M := (1 : ℝ≥0))
        (by simpa using TauCeti.hardySubmodule.starProjection_norm_le) f⟩
  · exact eLpNorm_starProjection_le_of_two_lt hp2 hp

/-! ### The `Lᵖ` Riesz Projection (`1 < p < ∞`) -/

/-- The bounded complex-linear Riesz projection on `Lᵖ(𝕋)` for `1 < p < ∞`, extending the
orthogonal projection `TauCeti.hardySubmodule.starProjection` from `L² ∩ Lᵖ` by density. -/
def rieszProjection (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) :
    Lp ℂ p (haarAddCircle (T := 1)) →L[ℂ] Lp ℂ p (haarAddCircle (T := 1)) :=
  LinearMap.strongTypeExtension
    (TauCeti.hardySubmodule.starProjection : Lp ℂ 2 μT →ₗ[ℂ] Lp ℂ 2 μT)
    (exists_eLpNorm_starProjection_le hp1 hp).choose
    (exists_eLpNorm_starProjection_le hp1 hp).choose_spec

/-- The complementary projection `I - rieszProjection` onto the negative-frequency subspace of
`Lᵖ(𝕋)` for `1 < p < ∞`. -/
def coRieszProjection (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) :
    Lp ℂ p (haarAddCircle (T := 1)) →L[ℂ] Lp ℂ p (haarAddCircle (T := 1)) :=
  ContinuousLinearMap.id ℂ (Lp ℂ p (haarAddCircle (T := 1))) - rieszProjection p hp1 hp

/-- Definitional formula for `coRieszProjection`. -/
theorem coRieszProjection_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) :
    coRieszProjection p hp1 hp =
      ContinuousLinearMap.id ℂ (Lp ℂ p (haarAddCircle (T := 1))) - rieszProjection p hp1 hp :=
  (rfl)

/-- Pointwise evaluation of `coRieszProjection`. -/
@[simp]
theorem coRieszProjection_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (f : Lp ℂ p (haarAddCircle (T := 1))) :
    coRieszProjection p hp1 hp f = f - rieszProjection p hp1 hp f :=
  (rfl)

/-- Decomposition of an `Lᵖ` function into its Hardy and co-Hardy projections. -/
theorem rieszProjection_add_coRieszProjection (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p ≠ ∞) (f : Lp ℂ p (haarAddCircle (T := 1))) :
    rieszProjection p hp1 hp f + coRieszProjection p hp1 hp f = f :=
  add_sub_cancel _ _

/-- Action of the `Lᵖ` Riesz projection on Fourier modes. -/
@[simp]
theorem rieszProjection_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (n : ℤ) :
    rieszProjection p hp1 hp (fourierLp (T := 1) p n) =
      if 0 ≤ n then fourierLp (T := 1) p n else 0 := by
  have hmem : MemLp (fourierLp (T := 1) 2 n : AddCircle (1 : ℝ) → ℂ) p μT :=
    (memLp_of_continuous (fourier (T := (1 : ℝ)) n).continuous p).ae_eq
      (coeFn_fourierLp (T := 1) 2 n).symm
  have htoLp : hmem.toLp (fourierLp (T := 1) 2 n) = fourierLp (T := 1) p n :=
    Lp.ext (hmem.coeFn_toLp.trans
      ((coeFn_fourierLp (T := 1) 2 n).trans (coeFn_fourierLp (T := 1) p n).symm))
  have hae : (rieszProjection p hp1 hp (fourierLp (T := 1) p n) : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT]
      (TauCeti.hardySubmodule.starProjection (fourierLp (T := 1) 2 n) :
        AddCircle (1 : ℝ) → ℂ) := by
    rw [← htoLp]
    exact LinearMap.strongTypeExtension_apply_of_memLp
      (TauCeti.hardySubmodule.starProjection : Lp ℂ 2 μT →ₗ[ℂ] Lp ℂ 2 μT)
      (exists_eLpNorm_starProjection_le hp1 hp).choose
      (exists_eLpNorm_starProjection_le hp1 hp).choose_spec hp (fourierLp (T := 1) 2 n) hmem
  apply Lp.ext; rw [starProjection_fourierLp] at hae; refine hae.trans ?_
  split_ifs with hn
  · exact (coeFn_fourierLp (T := 1) 2 n).trans (coeFn_fourierLp (T := 1) p n).symm
  · exact (Lp.coeFn_zero ℂ 2 μT).trans (Lp.coeFn_zero ℂ p μT).symm

/-- Action of the `Lᵖ` co-Riesz projection on Fourier modes. -/
theorem coRieszProjection_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (n : ℤ) :
    coRieszProjection p hp1 hp (fourierLp (T := 1) p n) =
      if n < 0 then fourierLp (T := 1) p n else 0 := by
  rw [coRieszProjection_apply, rieszProjection_fourierLp]
  split_ifs <;> first | omega | exact sub_self _ | exact sub_zero _

/-- Fourier coefficients of the Riesz projection. -/
@[simp]
theorem fourierCoeff_rieszProjection (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (f : Lp ℂ p (haarAddCircle (T := 1))) (n : ℤ) :
    fourierCoeff (rieszProjection p hp1 hp f : AddCircle (1 : ℝ) → ℂ) n =
      if 0 ≤ n then fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n else 0 := by
  let L : Lp ℂ p μT →L[ℂ] ℂ := (fourierCoeffCLM p n).comp (rieszProjection p hp1 hp)
  let R : Lp ℂ p μT →L[ℂ] ℂ := if 0 ≤ n then fourierCoeffCLM p n else 0
  have hdense :
      Dense (Submodule.span ℂ (Set.range (fourierLp (T := 1) p)) : Set (Lp ℂ p μT)) := by
    intro x
    change x ∈ (Submodule.span ℂ (Set.range (fourierLp (T := 1) p))).topologicalClosure
    rw [span_fourierLp_closure_eq_top hp]; trivial
  have heq : Set.EqOn L R (Submodule.span ℂ (Set.range (fourierLp (T := 1) p)) :
      Set (Lp ℂ p μT)) := by
    intro x hx
    change x ∈ (LinearMap.eqLocus L.toLinearMap R.toLinearMap : Set (Lp ℂ p μT))
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨k, rfl⟩
    change L (fourierLp (T := 1) p k) = R (fourierLp (T := 1) p k)
    dsimp [L, R]
    rw [rieszProjection_fourierLp]
    by_cases hk : 0 ≤ k <;> by_cases hn : 0 ≤ n
    · simp only [hk, hn, ↓reduceIte, fourierCoeffCLM_apply]
    · simp only [hk, hn, ↓reduceIte, zero_apply, fourierCoeffCLM_apply]
      rw [TauCeti.fourierCoeff_fourierLp]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hk) hn
    · simp only [hk, hn, ↓reduceIte, map_zero, fourierCoeffCLM_apply]
      rw [TauCeti.fourierCoeff_fourierLp]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hn) hk).symm
    · simp only [hk, hn, ↓reduceIte, map_zero, zero_apply]
  have hLR := congrFun (Continuous.ext_on hdense L.continuous R.continuous heq) f
  dsimp [L, R] at hLR
  by_cases hn : 0 ≤ n <;>
    simp only [hn, ↓reduceIte, fourierCoeffCLM_apply, zero_apply] at hLR ⊢ <;> exact hLR

/-- Fourier coefficients of the co-Riesz projection. -/
theorem fourierCoeff_coRieszProjection (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (f : Lp ℂ p (haarAddCircle (T := 1))) (n : ℤ) :
    fourierCoeff (coRieszProjection p hp1 hp f : AddCircle (1 : ℝ) → ℂ) n =
      if n < 0 then fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n else 0 := by
  change fourierCoeffCLM p n (coRieszProjection p hp1 hp f) = _
  rw [coRieszProjection_apply, map_sub, fourierCoeffCLM_apply, fourierCoeffCLM_apply,
    fourierCoeff_rieszProjection]
  split_ifs <;> first | omega | exact sub_self _ | exact sub_zero _

/-- Every output of `rieszProjection` lies in `hardyLpSubmodule p`. -/
theorem rieszProjection_mem_hardyLpSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p ≠ ∞) (f : Lp ℂ p (haarAddCircle (T := 1))) :
    rieszProjection p hp1 hp f ∈ hardyLpSubmodule p := by
  rw [mem_hardyLpSubmodule_iff]
  intro n hn
  rw [fourierCoeff_rieszProjection, ite_eq_right_iff.mpr fun h ↦ absurd h hn.not_ge]

/-- `rieszProjection` fixes every element of `hardyLpSubmodule p`. -/
theorem rieszProjection_eq_self_of_mem_hardyLpSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) {f : Lp ℂ p (haarAddCircle (T := 1))}
    (hf : f ∈ hardyLpSubmodule p) :
    rieszProjection p hp1 hp f = f := by
  apply Lp.ext
  refine (integrable_of_lp _).ae_eq_of_forall_fourierCoeff_eq (integrable_of_lp f) fun n ↦ ?_
  rw [fourierCoeff_rieszProjection]
  split_ifs with hn
  · rfl
  · exact ((mem_hardyLpSubmodule_iff f).mp hf n (not_le.mp hn)).symm

/-- `rieszProjection` is idempotent on `Lᵖ(𝕋)`. -/
theorem rieszProjection_idem (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (f : Lp ℂ p (haarAddCircle (T := 1))) :
    rieszProjection p hp1 hp (rieszProjection p hp1 hp f) = rieszProjection p hp1 hp f :=
  rieszProjection_eq_self_of_mem_hardyLpSubmodule p hp1 hp
    (rieszProjection_mem_hardyLpSubmodule p hp1 hp f)

/-- At exponent `p = 2`, `rieszProjection` coincides with
`TauCeti.hardySubmodule.starProjection`. -/
theorem rieszProjection_two_eq :
    rieszProjection 2 (by norm_num) (by norm_num) = TauCeti.hardySubmodule.starProjection := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  refine (integrable_of_lp _).ae_eq_of_forall_fourierCoeff_eq (integrable_of_lp _) fun n ↦ ?_
  rw [fourierCoeff_rieszProjection, TauCeti.fourierCoeff_hardySubmodule_starProjection]

end AddCircle
