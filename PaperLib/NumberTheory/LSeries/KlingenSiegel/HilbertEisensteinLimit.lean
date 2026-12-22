module

public import PaperLib.NumberTheory.LSeries.KlingenSiegel.HilbertEisenstein
public import PaperLib.NumberTheory.LSeries.KlingenSiegel.RationalConstantTerm

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# Poisson Limit of Hilbert Eisenstein Series and the Klingen–Siegel Theorem for `[K : ℚ] ≥ 2`

Combining the orbit splitting of `HilbertEisenstein`, the dominated Poisson summation formula of
`TotallyRealPoisson`, the Hecke kernel Fourier identities of `HeckeFourier`, and the rational
constant-term criterion of `RationalConstantTerm`, this module derives the Poisson decomposition
of `N(I)^(2m) G_{m, I}(τ, s)` for `0 < s ≤ 1`, evaluates the `s → 0⁺` limit of the normalized
ideal-class sum as a weight-`2md` level-one modular form with rational positive-index Fourier
coefficients, and proves the Klingen–Siegel rationality theorem for totally real fields of degree
`[K : ℚ] ≥ 2` under standard Lean axioms.

## Main declarations

* `PaperLib.KlingenSiegel.heckeEisensteinSeries_poisson_decomp`: exact Poisson decomposition of
  `N(I)^(2m) G_{m, I}(τ, s)` for `m ≥ 1` and `0 < s ≤ 1`.
* `PaperLib.KlingenSiegel.tendsto_sum_heckeEisensteinSeries_qSeries`: as `s → 0⁺`, the normalized
  ideal-class sum converges to a `q`-series with constant term `α⁻¹ ζ_K(2m)` and rational higher
  coefficients.
* `PaperLib.KlingenSiegel.exists_rat_pos_dedekindZeta_two_mul_of_two_le_finrank`: the
  Klingen–Siegel rationality theorem `ζ_K(2m) = q · π^(2md) / √|discr K|` (`q ∈ ℚ`, `q > 0`) for
  totally real fields `K` of degree `d ≥ 2` and integers `m ≥ 1`.

## References

* E. Hecke, *Analytische Funktionen und algebraische Zahlen. Zweiter Teil*, Abh. Math. Sem.
  Univ. Hamburg 3 (1924), 213–236. DOI: 10.1007/BF02954625.
* H. Klingen, *Über die Werte der Dedekindschen Zetafunktion*, Math. Ann. 145 (1962), 265–272,
  Satz 1. DOI: 10.1007/BF01451369.
* C. L. Siegel, *Berechnung von Zetafunktionen an ganzzahligen Stellen*, Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II (1969), no. 10, 87–102.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer-Verlag, Berlin, 1999, Chapter VII, §9, Theorem 9.9. ISBN: 978-3-540-65399-8.
* Diksha Rani Bansal, Bibekananda Maji, *A Number Field Analogue of Ramanujan's identity for
  $ζ(2m+1)$*, arXiv:2407.03660 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.KlingenSiegel

open Complex Real Filter MeasureTheory NumberField NumberField.InfinitePlace UpperHalfPlane
open ModularForm
open scoped Topology MatrixGroups UpperHalfPlane nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]

/-! ### Auxiliary lattice-norm and inner Poisson summation lemmas -/

private lemma summable_of_finite_real {α : Type*} [Finite α] (f : α → ℝ) : Summable f :=
  Summable.of_finite

private lemma tsum_fintype_real {α : Type*} [Fintype α] (f : α → ℝ) : ∑' x, f x = ∑ x, f x :=
  tsum_fintype f

private lemma nat_card_le_of_injective_finite {α β : Type*} [Finite β]
    (f : α → β) (hf : Function.Injective f) : Nat.card α ≤ Nat.card β :=
  Nat.card_le_card_of_injective f hf

omit [IsTotallyReal K] in
private lemma absNorm_le_abs_norm_of_mem_ne_zero (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {x : K} (hx : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K)) (hx0 : x ≠ 0) :
    (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ x *
      ((J⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    calc _ ≤ (J : FractionalIdeal (𝓞 K)⁰ K) *
            ((J⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
          gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr hx
      _ = 1 := by exact_mod_cast Units.mul_inv J
  obtain ⟨𝔞, h𝔞⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have h𝔞_ne : 𝔞 ≠ 0 := fun h0 ↦ by
    rw [h0, Ideal.zero_eq_bot, FractionalIdeal.coeIdeal_bot] at h𝔞
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0) J⁻¹.ne_zero h𝔞.symm
  have h1 : (1 : ℝ) ≤ (Ideal.absNorm 𝔞 : ℝ) :=
    ideal_absNorm_ge_one K ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞_ne⟩
  have hq := congr_arg (FractionalIdeal.absNorm (R := 𝓞 K) (K := K)) h𝔞
  rw [FractionalIdeal.coeIdeal_absNorm, map_mul, FractionalIdeal.absNorm_span_singleton] at hq
  have hinv : FractionalIdeal.absNorm ((J⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) *
      FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
    rw [← map_mul, show ((J⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
      (J : FractionalIdeal (𝓞 K)⁰ K) = 1 by exact_mod_cast Units.inv_mul J,
      FractionalIdeal.absNorm_one]
  have hmul : (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) *
      (Ideal.absNorm 𝔞 : ℚ) = |Algebra.norm ℚ x| := by
    rw [hq]; linear_combination |Algebra.norm ℚ x| * hinv
  have hr : (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
      (Ideal.absNorm 𝔞 : ℝ) = |(Algebra.norm ℚ x : ℝ)| := by
    have : ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) *
        ((Ideal.absNorm 𝔞 : ℚ) : ℝ) = ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by exact_mod_cast hmul
    simpa [Rat.cast_abs] using this
  nlinarith [absNorm_fractionalIdeal_pos K J]

private lemma abs_norm_le_sum_abs_pow (x : K) :
    |(Algebra.norm ℚ x : ℝ)| ≤
      (∑ w : InfinitePlace K, |realPlaceHom K w x|) ^ Module.finrank ℚ K := by
  rw [← prod_abs_realPlaceHom_eq_abs_norm]
  calc
    ∏ w : InfinitePlace K, |realPlaceHom K w x|
        ≤ ∏ _w : InfinitePlace K, ∑ u : InfinitePlace K, |realPlaceHom K u x| := by
          gcongr with w
          exact Finset.single_le_sum (fun u _ ↦ abs_nonneg (realPlaceHom K u x)) (Finset.mem_univ w)
    _ = (∑ u : InfinitePlace K, |realPlaceHom K u x|) ^ Module.finrank ℚ K := by
          rw [Finset.prod_const, Finset.card_univ, card_infinitePlace]

private lemma summable_exp_neg_mul_sum_abs_fractionalIdeal (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {α : ℝ} (hα : 0 < α) :
    Summable (fun x : ↥(J : FractionalIdeal (𝓞 K)⁰ K) ↦
      Real.exp (-α * ∑ w : InfinitePlace K, |realPlaceHom K w x.val|)) := by
  classical
  let NJ : ℝ := (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
  have hNJ_pos : 0 < NJ := absNorm_fractionalIdeal_pos K J
  let z0 : ↥(J : FractionalIdeal (𝓞 K)⁰ K) := ⟨0, Submodule.zero_mem _⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun x ↦ ?_)
    (((summable_sum_abs_pow_mul_exp_fractionalIdeal K J hα).mul_left NJ⁻¹).add
      (hasSum_single (f := Pi.single z0 (1 : ℝ)) z0 fun _ h ↦ Pi.single_eq_of_ne h _).summable)
  by_cases hx : x.val = 0
  · obtain rfl : x = z0 := Subtype.ext hx
    simp only [Pi.single_eq_same, z0, map_zero, abs_zero, Finset.sum_const_zero,
      mul_zero, Real.exp_zero]
    linarith [show 0 ≤ NJ⁻¹ * ((0 : ℝ) ^ Module.finrank ℚ K * 1) by positivity]
  · have h1 : 1 ≤ NJ⁻¹ *
        (∑ w : InfinitePlace K, |realPlaceHom K w x.val|) ^ Module.finrank ℚ K := by
      have hNJ_le := le_trans (absNorm_le_abs_norm_of_mem_ne_zero K J x.property hx)
        (abs_norm_le_sum_abs_pow K x.val)
      rw [← inv_mul_cancel₀ hNJ_pos.ne']
      exact mul_le_mul_of_nonneg_left hNJ_le (inv_nonneg.mpr hNJ_pos.le)
    simp only [Pi.single_eq_of_ne (fun h ↦ hx (congrArg Subtype.val h) : x ≠ z0), add_zero]
    rw [← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private lemma inner_poisson_sum (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℍ)
    {c : K} (hc0 : c ≠ 0) :
    Summable (fun μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) ↦
        cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (c * μ.val) : ℝ) : ℂ) * (τ.re : ℂ)) *
          ∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w (c * μ.val) * τ.im)) ∧
      ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), eisensteinTerm K m s τ c d.val =
        (((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
            Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
          ((|(Algebra.norm ℚ c : ℝ)| ^ (1 - 2 * (m : ℝ) - 2 * s) *
            τ.im ^ ((1 - 2 * (m : ℝ) - 2 * s) * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) *
          ∑' μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K),
            cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (c * μ.val) : ℝ) : ℂ) * (τ.re : ℂ)) *
              ∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w (c * μ.val) * τ.im) := by
  let g : InfinitePlace K → ℝ → ℂ := fun w t ↦
    ((realPlaceHom K w c : ℂ) * (τ : ℂ) + (t : ℂ)) ^ (-(2 * (m : ℤ))) *
      ((‖(realPlaceHom K w c : ℂ) * (τ : ℂ) + (t : ℂ)‖ ^ (-2 * s) : ℝ) : ℂ)
  have hcw_ne : ∀ w : InfinitePlace K, realPlaceHom K w c ≠ 0 := fun w ↦
    (map_ne_zero_iff (realPlaceHom K w) (realPlaceHom K w).injective).mpr hc0
  have hbw_ne : ∀ w : InfinitePlace K, realPlaceHom K w c * τ.im ≠ 0 := fun w ↦
    mul_ne_zero (hcw_ne w) τ.im_pos.ne'
  have hz_eq : ∀ (w : InfinitePlace K) (t : ℝ),
      (realPlaceHom K w c : ℂ) * (τ : ℂ) + (t : ℂ) =
        ((realPlaceHom K w c * τ.re + t : ℝ) : ℂ) +
          ((realPlaceHom K w c * τ.im : ℝ) : ℂ) * Complex.I := fun w t ↦ by
    apply Complex.ext <;> simp
  have hz_ne : ∀ (w : InfinitePlace K) (t : ℝ),
      (realPlaceHom K w c : ℂ) * (τ : ℂ) + (t : ℂ) ≠ 0 := fun w t h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at him
    exact hbw_ne w him
  have hg_cont : ∀ w : InfinitePlace K, Continuous (g w) := fun w ↦ by
    have hlin : Continuous (fun t : ℝ ↦ (realPlaceHom K w c : ℂ) * (τ : ℂ) + (t : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    exact (hlin.zpow₀ _ (fun t ↦ Or.inl (hz_ne w t))).mul
      (Complex.continuous_ofReal.comp ((continuous_norm.comp hlin).rpow_const fun t ↦
        Or.inl (norm_ne_zero_iff.mpr (hz_ne w t))))
  have hg_norm : ∀ (w : InfinitePlace K) (t : ℝ),
      ‖g w t‖ = ((realPlaceHom K w c * τ.re + t) ^ 2 +
        (realPlaceHom K w c * τ.im) ^ 2) ^ (-(m : ℝ) - s) := fun w t ↦ by
    dsimp only [g]
    set z : ℂ := (realPlaceHom K w c : ℂ) * (τ : ℂ) + (t : ℂ)
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (hz_ne w t)
    have hsq : (realPlaceHom K w c * τ.re + t) ^ 2 + (realPlaceHom K w c * τ.im) ^ 2 = ‖z‖ ^ 2 := by
      have hre : z.re = realPlaceHom K w c * τ.re + t := by simp [z]
      have him : z.im = realPlaceHom K w c * τ.im := by simp [z]
      rw [← hre, ← him, sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    rw [hsq, norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← Real.rpow_intCast ‖z‖, ← Real.rpow_add hz_pos,
      ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz_pos.le]
    congr 1; push_cast; ring
  have hg_int : ∀ w : InfinitePlace K, Integrable (g w) volume := fun w ↦ by
    set a := realPlaceHom K w c * τ.re
    set b := realPlaceHom K w c * τ.im
    have hb_pos : 0 < |b| := abs_pos.mpr (hbw_ne w)
    have hinv_int : Integrable (fun t : ℝ ↦ ((a + t) ^ 2 + b ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun u : ℝ ↦ (u ^ 2 + 1)⁻¹) volume := by
        simpa [add_comm] using integrable_inv_one_add_sq
      have h2 : Integrable (fun t : ℝ ↦ (((t + a) / b) ^ 2 + 1)⁻¹) volume :=
        (h1.comp_div (hbw_ne w)).comp_add_right a
      refine (h2.const_mul (b ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun t ↦ ?_)
      have hb : b ≠ 0 := hbw_ne w
      have hden : (a + t) ^ 2 + b ^ 2 ≠ 0 := by positivity
      have hden2 : ((t + a) / b) ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hb, hden, hden2]; ring
    refine (hinv_int.const_mul (|b| ^ (2 - 2 * (m : ℝ) - 2 * s))).mono'
      (hg_cont w).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [hg_norm w t]
    have hge : b ^ 2 ≤ (a + t) ^ 2 + b ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    have hq_pos : 0 < (a + t) ^ 2 + b ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero (hbw_ne w)) hge
    have hexp_le : -(m : ℝ) - s + 1 ≤ 0 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    have hrpow_le : ((a + t) ^ 2 + b ^ 2) ^ (-(m : ℝ) - s + 1) ≤ (b ^ 2) ^ (-(m : ℝ) - s + 1) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero (hbw_ne w)) hge hexp_le
    calc
      ((a + t) ^ 2 + b ^ 2) ^ (-(m : ℝ) - s)
          = ((a + t) ^ 2 + b ^ 2) ^ (-(m : ℝ) - s + 1) * ((a + t) ^ 2 + b ^ 2)⁻¹ := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; congr 1; ring
      _ ≤ (b ^ 2) ^ (-(m : ℝ) - s + 1) * ((a + t) ^ 2 + b ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hrpow_le (inv_nonneg.mpr hq_pos.le)
      _ = |b| ^ (2 - 2 * (m : ℝ) - 2 * s) * ((a + t) ^ 2 + b ^ 2)⁻¹ := by
            rw [← sq_abs, ← Real.rpow_natCast |b| 2, ← Real.rpow_mul hb_pos.le]
            congr 2; push_cast; ring
  have hdom : ∀ R : ℝ, ∃ u : ↥(I : FractionalIdeal (𝓞 K)⁰ K) → ℝ, Summable u ∧
      ∀ d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), ∀ v : InfinitePlace K → ℝ,
        (∀ w : InfinitePlace K, |v w| ≤ R) →
        ‖∏ w : InfinitePlace K, g w (v w + realPlaceHom K w d.val)‖ ≤ u d := fun R ↦ by
    obtain ⟨u, hu_sum, hu_le⟩ :=
      exists_summable_bound_ideal_translates K I hm hs0 τ.re τ.im_pos hc0 R
    refine ⟨u, hu_sum, fun d v hv ↦ ?_⟩
    rw [norm_prod]
    simpa only [hg_norm] using hu_le d v hv
  have hfourier : ∀ (μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K)),
      (∏ w : InfinitePlace K, ∫ t : ℝ,
        g w t * cexp (-(2 * π * Complex.I * (realPlaceHom K w μ.val : ℂ) * (t : ℂ)))) =
      ((|(Algebra.norm ℚ c : ℝ)| ^ (1 - 2 * (m : ℝ) - 2 * s) *
        τ.im ^ ((1 - 2 * (m : ℝ) - 2 * s) * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) *
      (cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (c * μ.val) : ℝ) : ℂ) * (τ.re : ℂ)) *
        ∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w (c * μ.val) * τ.im)) := fun μ ↦ by
    have h1d : ∀ w : InfinitePlace K,
        (∫ t : ℝ, g w t * cexp (-(2 * π * Complex.I * (realPlaceHom K w μ.val : ℂ) * (t : ℂ)))) =
        ((|realPlaceHom K w c * τ.im| ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ) *
          (cexp (2 * π * Complex.I * (realPlaceHom K w (c * μ.val) : ℂ) * (τ.re : ℂ)) *
            heckeKernel m s (realPlaceHom K w (c * μ.val) * τ.im)) := fun w ↦ by
      have heq_int : (fun t : ℝ ↦ g w t *
          cexp (-(2 * π * Complex.I * (realPlaceHom K w μ.val : ℂ) * (t : ℂ)))) =
        fun t : ℝ ↦
          ((↑(realPlaceHom K w c * τ.re) + (t : ℂ)) +
            ↑(realPlaceHom K w c * τ.im) * Complex.I) ^ (-(2 * (m : ℤ))) *
          ((((realPlaceHom K w c * τ.re + t) ^ 2 +
            (realPlaceHom K w c * τ.im) ^ 2 : ℝ) ^ (-s) : ℝ) : ℂ) *
          cexp (-(2 * π * Complex.I * (realPlaceHom K w μ.val : ℂ) * (t : ℂ))) := by
        ext t
        dsimp only [g]
        have hre_t : ((realPlaceHom K w c * τ.re : ℝ) : ℂ) + (t : ℂ) +
            ((realPlaceHom K w c * τ.im : ℝ) : ℂ) * Complex.I =
            (realPlaceHom K w c : ℂ) * (τ : ℂ) + (t : ℂ) := by
          rw [hz_eq w t]; push_cast; rfl
        rw [hre_t]
        congr 2
        set z : ℂ := (realPlaceHom K w c : ℂ) * (τ : ℂ) + (t : ℂ)
        have hsq : (realPlaceHom K w c * τ.re + t) ^ 2 +
            (realPlaceHom K w c * τ.im) ^ 2 = ‖z‖ ^ 2 := by
          have hre : z.re = realPlaceHom K w c * τ.re + t := by simp [z]
          have him : z.im = realPlaceHom K w c * τ.im := by simp [z]
          rw [← hre, ← him, sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        rw [hsq, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
        congr 2; push_cast; ring
      rw [heq_int, fourier_shifted_heckeKernel m s (realPlaceHom K w c * τ.re) (hbw_ne w)
        (realPlaceHom K w μ.val)]
      have harg1 : (realPlaceHom K w μ.val : ℂ) * ((realPlaceHom K w c * τ.re : ℝ) : ℂ) =
          (realPlaceHom K w (c * μ.val) : ℂ) * (τ.re : ℂ) := by
        rw [map_mul]; push_cast; ring
      have harg2 : realPlaceHom K w μ.val * (realPlaceHom K w c * τ.im) =
          realPlaceHom K w (c * μ.val) * τ.im := by
        rw [map_mul]; ring
      rw [mul_assoc (2 * π * Complex.I), harg1, ← mul_assoc (2 * π * Complex.I), harg2]
      ring
    simp_rw [h1d]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod]
    congr 1
    · congr 1
      have hpos : ∀ w : InfinitePlace K, 0 < |realPlaceHom K w c * τ.im| := fun w ↦
        abs_pos.mpr (hbw_ne w)
      have hprod_rpow : ∏ w : InfinitePlace K, |realPlaceHom K w c * τ.im| ^
            (1 - 2 * (m : ℝ) - 2 * s) =
          (∏ w : InfinitePlace K, |realPlaceHom K w c * τ.im|) ^ (1 - 2 * (m : ℝ) - 2 * s) := by
        rw [Real.rpow_def_of_pos (Finset.prod_pos fun w _ ↦ hpos w),
          Real.log_prod fun w _ ↦ (hpos w).ne', Finset.sum_mul, Real.exp_sum]
        refine Finset.prod_congr rfl fun w _ ↦ Real.rpow_def_of_pos (hpos w) _
      rw [hprod_rpow]
      have hprod_abs : ∏ w : InfinitePlace K, |realPlaceHom K w c * τ.im| =
          |(Algebra.norm ℚ c : ℝ)| * τ.im ^ Module.finrank ℚ K := by
        simp_rw [abs_mul, abs_of_pos τ.im_pos]
        rw [Finset.prod_mul_distrib, prod_abs_realPlaceHom_eq_abs_norm, Finset.prod_const,
          Finset.card_univ, card_infinitePlace]
      rw [hprod_abs, Real.mul_rpow (abs_nonneg _) (pow_nonneg τ.im_pos.le _),
        ← Real.rpow_natCast τ.im, ← Real.rpow_mul τ.im_pos.le, mul_comm (Module.finrank ℚ K : ℝ)]
    · congr 1
      rw [← sum_realPlaceHom_eq_trace, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  have hdual_inner : Summable (fun μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) ↦
      cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (c * μ.val) : ℝ) : ℂ) * (τ.re : ℂ)) *
        ∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w (c * μ.val) * τ.im)) := by
    let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun w : InfinitePlace K ↦
      |realPlaceHom K w c|)
    have hcmin_pos : 0 < cmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ abs_pos.mpr (hcw_ne w)
    have hα_pos : 0 < π * τ.im * cmin := by positivity
    have hdom_sum := (summable_exp_neg_mul_sum_abs_fractionalIdeal K (dualUnit K I) hα_pos).mul_left
      (((8 * π / 3) * (4 : ℝ) ^ (m - 1)) ^ Module.finrank ℚ K)
    refine Summable.of_norm_bounded hdom_sum fun μ ↦ ?_
    have hexp_norm : ‖cexp (2 * π * Complex.I *
        ((Algebra.trace ℚ K (c * μ.val) : ℝ) : ℂ) * (τ.re : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre0 : (2 * π * Complex.I * ((Algebra.trace ℚ K (c * μ.val) : ℝ) : ℂ) * (τ.re : ℂ)).re =
          0 := by
        simp [mul_assoc]
      rw [hre0, Real.exp_zero]
    rw [norm_mul, hexp_norm, one_mul, norm_prod]
    calc
      ∏ w : InfinitePlace K, ‖heckeKernel m s (realPlaceHom K w (c * μ.val) * τ.im)‖
          ≤ ∏ w : InfinitePlace K, ((8 * π / 3) * (4 : ℝ) ^ (m - 1) *
              Real.exp (-π * |realPlaceHom K w (c * μ.val) * τ.im|)) := by
            gcongr with w
            exact norm_heckeKernel_le_exp hm hs0 hs1 _
      _ = ((8 * π / 3) * (4 : ℝ) ^ (m - 1)) ^ Module.finrank ℚ K *
            Real.exp (∑ w : InfinitePlace K, (-π * |realPlaceHom K w (c * μ.val) * τ.im|)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_infinitePlace,
              Real.exp_sum]
      _ ≤ ((8 * π / 3) * (4 : ℝ) ^ (m - 1)) ^ Module.finrank ℚ K *
            Real.exp (-(π * τ.im * cmin) * ∑ w : InfinitePlace K, |realPlaceHom K w μ.val|) := by
            gcongr
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun w _ ↦ ?_
            have hle : cmin ≤ |realPlaceHom K w c| := Finset.inf'_le _ (Finset.mem_univ w)
            rw [map_mul, abs_mul, abs_mul, abs_of_pos τ.im_pos]
            have hmul := mul_le_mul_of_nonneg_left hle
              (show 0 ≤ π * τ.im * |realPlaceHom K w μ.val| by positivity)
            linarith
  have hdual : Summable fun μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) ↦
      ∏ w : InfinitePlace K, ∫ t : ℝ,
        g w t * cexp (-(2 * π * Complex.I * (realPlaceHom K w μ.val : ℂ) * (t : ℂ))) := by
    simp_rw [hfourier]
    exact hdual_inner.mul_left _
  refine ⟨hdual_inner, ?_⟩
  have hpois := tsum_ideal_prod_eq_tsum_dual K I g hg_cont hg_int hdom hdual
  have hlhs : ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), eisensteinTerm K m s τ c d.val =
      ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K),
        ∏ w : InfinitePlace K, g w (realPlaceHom K w d.val) := by
    refine tsum_congr fun d ↦ eisensteinTerm_eq K m s τ c d.val
  rw [hlhs, hpois]
  simp_rw [hfourier]
  rw [tsum_mul_left, ← mul_assoc]

/-! ### Reindexing and Poisson decomposition for `0 < s ≤ 1` -/

private def nonzeroDualReindexEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (rep : IdealClassSet K (ClassGroup.mk K I)⁻¹ → K)
    (hrep_mem : ∀ 𝔟, rep 𝔟 ∈ (I : FractionalIdeal (𝓞 K)⁰ K))
    (hrep_ne : ∀ 𝔟, rep 𝔟 ≠ 0)
    (hrep_coe : ∀ 𝔟, (𝔟.val.val : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟) *
        ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) :
    (IdealClassSet K (ClassGroup.mk K I)⁻¹ ×
        {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ.val ≠ 0}) ≃
      Σ ν : NonzeroInvDifferent K,
        {𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹ //
          𝔟.val.val ∣ (integralDifferentMul K ν).val} := by
  have hdual_val : (dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) =
      ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
        (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [dualUnit_eq, mul_inv_rev, Units.val_mul, mul_comm]
  let toFun : (IdealClassSet K (ClassGroup.mk K I)⁻¹ ×
        {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ.val ≠ 0}) →
      Σ ν : NonzeroInvDifferent K,
        {𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹ // 𝔟.val.val ∣ (integralDifferentMul K ν).val} :=
    fun ⟨𝔟, μ⟩ ↦
      have hν_mem : rep 𝔟 * μ.val.val ∈
          (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
        apply FractionalIdeal.spanSingleton_le_iff_mem.mp
        rw [map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰)]
        have hc_le := FractionalIdeal.spanSingleton_le_iff_mem.mpr (hrep_mem 𝔟)
        have hμ_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ μ.val.val ≤
            ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
              (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K) :=
          (FractionalIdeal.spanSingleton_le_iff_mem.mpr μ.val.property).trans_eq hdual_val
        calc
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟) *
              FractionalIdeal.spanSingleton (𝓞 K)⁰ μ.val.val
              ≤ (I : FractionalIdeal (𝓞 K)⁰ K) *
                  (((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
                    (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                      FractionalIdeal (𝓞 K)⁰ K)) := by gcongr
          _ = (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K) := by
                rw [← mul_assoc, show (I : FractionalIdeal (𝓞 K)⁰ K) *
                  ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 1 by
                  exact_mod_cast Units.mul_inv I, one_mul]
      let ν : NonzeroInvDifferent K :=
        ⟨⟨rep 𝔟 * μ.val.val, hν_mem⟩, mul_ne_zero (hrep_ne 𝔟) μ.property⟩
      have hdvd : 𝔟.val.val ∣ (integralDifferentMul K ν).val := by
        rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal K,
          coeIdeal_integralDifferentMul, hrep_coe 𝔟]
        have hμ_le := FractionalIdeal.spanSingleton_le_iff_mem.mpr μ.val.property
        have hμ1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ μ.val.val *
            ((I : FractionalIdeal (𝓞 K)⁰ K) * (differentUnit K : FractionalIdeal (𝓞 K)⁰ K)) ≤
            1 := by
          calc
            FractionalIdeal.spanSingleton (𝓞 K)⁰ μ.val.val *
                ((I : FractionalIdeal (𝓞 K)⁰ K) * (differentUnit K : FractionalIdeal (𝓞 K)⁰ K))
                ≤ (dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) *
                    ((I * differentUnit K : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                      FractionalIdeal (𝓞 K)⁰ K) := by
                      rw [Units.val_mul]; gcongr
            _ = 1 := by
                  rw [dualUnit_eq]
                  exact_mod_cast Units.inv_mul (I * differentUnit K)
        have hfac : FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟 * μ.val.val) *
              (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) =
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟) *
              ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) *
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ μ.val.val *
              ((I : FractionalIdeal (𝓞 K)⁰ K) *
                (differentUnit K : FractionalIdeal (𝓞 K)⁰ K))) := by
          rw [map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰)]
          calc
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟) *
                FractionalIdeal.spanSingleton (𝓞 K)⁰ μ.val.val *
                (differentUnit K : FractionalIdeal (𝓞 K)⁰ K)
                = FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟) *
                    (((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
                      (I : FractionalIdeal (𝓞 K)⁰ K)) *
                    FractionalIdeal.spanSingleton (𝓞 K)⁰ μ.val.val *
                    (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) := by
                    rw [show ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
                      (I : FractionalIdeal (𝓞 K)⁰ K) = 1 by exact_mod_cast Units.inv_mul I,
                      mul_one]
            _ = _ := by ring
        rw [hfac]
        calc
          _ ≤ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟) *
                ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) * 1 := by gcongr
          _ = _ := mul_one _
      ⟨ν, ⟨𝔟, hdvd⟩⟩
  let invFun : (Σ ν : NonzeroInvDifferent K,
      {𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹ // 𝔟.val.val ∣ (integralDifferentMul K ν).val}) →
      (IdealClassSet K (ClassGroup.mk K I)⁻¹ ×
        {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ.val ≠ 0}) :=
    fun ⟨ν, 𝔟⟩ ↦
      have hμ_mem : ν.val.val / rep 𝔟.val ∈ (dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) := by
        apply FractionalIdeal.spanSingleton_le_iff_mem.mp
        have hle1 : ((integralDifferentMul K ν).val : FractionalIdeal (𝓞 K)⁰ K) ≤
            (𝔟.val.val.val : FractionalIdeal (𝓞 K)⁰ K) :=
          (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp 𝔟.property)
        rw [coeIdeal_integralDifferentMul, hrep_coe 𝔟.val] at hle1
        have hmul_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟.val)⁻¹ *
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ ν.val.val *
                (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) *
                (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                  FractionalIdeal (𝓞 K)⁰ K)) ≤
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟.val)⁻¹ *
              (FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟.val) *
                ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
                (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                  FractionalIdeal (𝓞 K)⁰ K)) := by gcongr
        have hlhs_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟.val)⁻¹ *
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ ν.val.val *
              (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) *
              (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K)) =
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (ν.val.val / rep 𝔟.val) := by
          rw [mul_assoc (FractionalIdeal.spanSingleton (𝓞 K)⁰ ν.val.val),
            show (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) *
              (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K) = 1 by exact_mod_cast Units.mul_inv (differentUnit K),
            mul_one, ← map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰), div_eq_inv_mul]
        have hrhs_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟.val)⁻¹ *
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ (rep 𝔟.val) *
              ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
              (((differentUnit K)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K)) =
            (dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [hdual_val, ← mul_assoc, ← mul_assoc, ← map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰),
            inv_mul_cancel₀ (hrep_ne 𝔟.val), map_one (FractionalIdeal.spanSingleton (𝓞 K)⁰),
            one_mul]
        rwa [hlhs_eq, hrhs_eq] at hmul_le
      (𝔟.val, ⟨⟨ν.val.val / rep 𝔟.val, hμ_mem⟩, div_ne_zero ν.property (hrep_ne 𝔟.val)⟩)
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨𝔟, μ⟩ ↦ by
        dsimp only [toFun, invFun]
        refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
        exact mul_div_cancel_left₀ _ (hrep_ne 𝔟)
      right_inv := fun ⟨ν, 𝔟⟩ ↦ by
        have hν_eq : (toFun (invFun ⟨ν, 𝔟⟩)).1 = ν := by
          apply Subtype.ext; apply Subtype.ext
          exact mul_div_cancel₀ _ (hrep_ne 𝔟.val)
        refine Sigma.ext hν_eq ?_
        have hheq : ∀ (ν' : NonzeroInvDifferent K) (_ : ν' = ν)
            (x : {𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹ //
              𝔟.val.val ∣ (integralDifferentMul K ν').val}), x.val = 𝔟.val → HEq x 𝔟 := by
          rintro _ rfl x hx
          exact heq_of_eq (Subtype.ext hx)
        exact hheq _ hν_eq _ rfl }

omit [IsTotallyReal K] in
private lemma finite_idealClassSet_dvd (g : ClassGroup (𝓞 K)) (ν : NonzeroInvDifferent K) :
    Finite {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val} := by
  have hfa := (finite_and_card_ideal_dvd_le_absNorm K
    (nonZeroDivisors.ne_zero (integralDifferentMul K ν).property)).1
  exact @Finite.of_injective _ _ hfa
    (fun x ↦ (⟨x.val.val.val, x.property⟩ :
      {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ (integralDifferentMul K ν).val}))
    (fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.ext (by simpa using congr_arg Subtype.val h))))

private lemma summable_of_finite_complex {ι : Type*} [Finite ι] (f : ι → ℂ) : Summable f :=
  Summable.of_finite

private lemma tsum_fintype_rat {α : Type*} [Fintype α] (f : α → ℚ) : ∑' x, f x = ∑ x, f x :=
  tsum_fintype f

private lemma tsum_fintype_complex {α : Type*} [Fintype α] (f : α → ℂ) : ∑' x, f x = ∑ x, f x :=
  tsum_fintype f

private def muneTerm (g : ClassGroup (𝓞 K)) (m : ℕ) (s : ℝ) (τ : ℍ)
    (ν : NonzeroInvDifferent K) : ℂ :=
  cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
    (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w ν.val.val * τ.im)) *
    ((∑' 𝔟 : {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val},
      (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)

private def muneBound (m : ℕ) (τ : ℍ) (ν : NonzeroInvDifferent K) : ℝ :=
  ((FractionalIdeal.absNorm (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
    ((8 * π / 3) * (4 : ℝ) ^ (m - 1)) ^ Module.finrank ℚ K) *
  ((∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val|) ^ Module.finrank ℚ K *
    Real.exp (-(π * τ.im) * ∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val|))

private lemma summable_muneBound (m : ℕ) (τ : ℍ) : Summable (muneBound K m τ) :=
  ((summable_sum_abs_pow_mul_exp_fractionalIdeal K (differentUnit K)⁻¹
    (mul_pos Real.pi_pos τ.im_pos)).comp_injective fun _ _ h ↦ Subtype.ext h).mul_left _

private lemma sum_norm_sigma_fiber_le (g : ClassGroup (𝓞 K)) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℍ) (ν : NonzeroInvDifferent K) :
    ∑' x : {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val},
        ‖cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
          (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w ν.val.val * τ.im)) *
          (((Ideal.absNorm x.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)‖ ≤
      muneBound K m τ ν := by
  classical
  let dK := Module.finrank ℚ K
  let ft : Fintype {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val} :=
    @Fintype.ofFinite _ (finite_idealClassSet_dvd K g ν)
  rw [@tsum_fintype_real _ ft]
  have hterm_le : ∀ x : {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val},
      ‖cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
        (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w ν.val.val * τ.im)) *
        (((Ideal.absNorm x.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)‖ ≤
      ((8 * π / 3) * (4 : ℝ) ^ (m - 1)) ^ dK *
        Real.exp (-(π * τ.im) * ∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val|) := fun x ↦ by
    have hexp1 : ‖cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ))‖ =
        1 := by
      rw [Complex.norm_exp]; simp [mul_assoc]
    have hpow_le : (Ideal.absNorm x.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) ≤ 1 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      exact Real.rpow_le_one_of_one_le_of_nonpos (ideal_absNorm_ge_one K x.val.val) (by linarith)
    rw [norm_mul, norm_mul, hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), norm_prod]
    calc
      (∏ w : InfinitePlace K, ‖heckeKernel m s (realPlaceHom K w ν.val.val * τ.im)‖) *
          (Ideal.absNorm x.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s)
          ≤ (∏ w : InfinitePlace K, ((8 * π / 3) * (4 : ℝ) ^ (m - 1) *
              Real.exp (-π * |realPlaceHom K w ν.val.val * τ.im|))) * 1 := by
            gcongr with w; exact norm_heckeKernel_le_exp hm hs0 hs1 _
      _ = ((8 * π / 3) * (4 : ℝ) ^ (m - 1)) ^ dK *
            Real.exp (-(π * τ.im) * ∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val|) := by
            rw [mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              card_infinitePlace, ← Real.exp_sum, Finset.mul_sum]
            congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [abs_mul, abs_of_pos τ.im_pos]; ring
  have hcard_le : (@Fintype.card _ ft : ℝ) ≤
      |(Algebra.norm ℚ ν.val.val : ℝ)| *
        (FractionalIdeal.absNorm (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    rw [← absNorm_integralDifferentMul]
    have hle_nat : @Fintype.card _ ft ≤ Ideal.absNorm (integralDifferentMul K ν).val := by
      rw [← @Nat.card_eq_fintype_card _ ft]
      have hfa := finite_and_card_ideal_dvd_le_absNorm K
        (nonZeroDivisors.ne_zero (integralDifferentMul K ν).property)
      have h1 := @nat_card_le_of_injective_finite _ _ hfa.1
        (fun x : {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val} ↦
          (⟨x.val.val.val, x.property⟩ : {𝔟 : Ideal (𝓞 K) // 𝔟 ∣ (integralDifferentMul K ν).val}))
        (fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.ext
          (by simpa using congr_arg Subtype.val h))))
      exact le_trans h1 hfa.2
    exact_mod_cast hle_nat
  have hdiff_nn : 0 ≤ (FractionalIdeal.absNorm (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) : ℝ) :=
    (absNorm_fractionalIdeal_pos K _).le
  have hnorm_le := abs_norm_le_sum_abs_pow K ν.val.val
  calc
    ∑ x : {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val},
        ‖cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
          (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w ν.val.val * τ.im)) *
          (((Ideal.absNorm x.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)‖
        ≤ (@Fintype.card _ ft : ℝ) * (((8 * π / 3) * (4 : ℝ) ^ (m - 1)) ^ dK *
            Real.exp (-(π * τ.im) * ∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val|)) := by
          calc
            _ ≤ ∑ _x : {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val},
                (((8 * π / 3) * (4 : ℝ) ^ (m - 1)) ^ dK *
                  Real.exp (-(π * τ.im) * ∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val|)) :=
                Finset.sum_le_sum fun x _ ↦ hterm_le x
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val|) ^ dK *
          (FractionalIdeal.absNorm (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) *
          (((8 * π / 3) * (4 : ℝ) ^ (m - 1)) ^ dK *
            Real.exp (-(π * τ.im) * ∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val|)) := by
          have h1 : (@Fintype.card _ ft : ℝ) ≤
              (∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val|) ^ dK *
                (FractionalIdeal.absNorm (differentUnit K : FractionalIdeal (𝓞 K)⁰ K) : ℝ) :=
            hcard_le.trans (mul_le_mul_of_nonneg_right hnorm_le hdiff_nn)
          gcongr
    _ = muneBound K m τ ν := by dsimp only [muneBound, dK]; ring

private lemma summable_reindex_sigma_norm (g : ClassGroup (𝓞 K))
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℍ) :
    Summable (fun p : (Σ ν : NonzeroInvDifferent K,
        {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val}) ↦
      ‖cexp (2 * π * Complex.I * ((Algebra.trace ℚ K p.1.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
        (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w p.1.val.val * τ.im)) *
        (((Ideal.absNorm p.2.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)‖) := by
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun ν ↦ @summable_of_finite_real _ (finite_idealClassSet_dvd K g ν) _, ?_⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    (sum_norm_sigma_fiber_le K g hm hs0 hs1 τ) (summable_muneBound K m τ)

/-- **Exact Poisson decomposition of `N(I)^(2m) G_{m, I}(τ, s)` for `0 < s ≤ 1`**: splits the
Hecke-regularized Hilbert Eisenstein series into the `c = 0` term, the `(c ≠ 0, μ = 0)` constant
term, and the `(c ≠ 0, μ ≠ 0)` dual-lattice sum reindexed over `ν ∈ 𝔡_K⁻¹ \ {0}` and ideal
divisors `𝔟 ∣ ν 𝔡_K` in the class `[I⁻¹]`. -/
theorem heckeEisensteinSeries_poisson_decomp (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (τ : ℍ) :
    (((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ (2 * m) : ℝ) : ℂ) *
        heckeEisensteinSeries K I m s τ =
      ((τ.im ^ (s * (Module.finrank ℚ K : ℝ)) *
          (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ (-2 * s) : ℝ) : ℂ) *
        ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
          (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ) +
      ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
        ((τ.im ^ ((1 - 2 * (m : ℝ) - s) * (Module.finrank ℚ K : ℝ)) *
          (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ (-2 * s) : ℝ) : ℂ) *
        (heckeKernel m s 0 ^ Module.finrank ℚ K *
          ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
            (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ) +
        ∑' ν : NonzeroInvDifferent K,
          cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
            (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w ν.val.val * τ.im)) *
            ((∑' 𝔟 : {𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹ //
                𝔟.val.val ∣ (integralDifferentMul K ν).val},
              (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)) := by
  classical
  let dK := Module.finrank ℚ K
  let NI : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
  have hNI_pos : 0 < NI := absNorm_fractionalIdeal_pos K I
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  obtain ⟨rep, hrep_mem, hrep_ne, hrep_coe, hrep_norm, hsplit⟩ :=
    heckeEisensteinSeries_split_orbit K I hm hs0 τ
  have hinner_split : ∀ 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
      ∑' d : ↥(I : FractionalIdeal (𝓞 K)⁰ K), eisensteinTerm K m s τ (rep 𝔟) d.val =
        (((NI * Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
          ((NI ^ (1 - 2 * (m : ℝ) - 2 * s) *
            τ.im ^ ((1 - 2 * (m : ℝ) - 2 * s) * (dK : ℝ)) : ℝ) : ℂ)) *
        (heckeKernel m s 0 ^ dK *
          (((Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ) +
        ∑' μ : {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ.val ≠ 0},
          cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (rep 𝔟 * μ.val.val) : ℝ) : ℂ) *
              (τ.re : ℂ)) *
            (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w (rep 𝔟 * μ.val.val) * τ.im)) *
            (((Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)) := fun 𝔟 ↦ by
    obtain ⟨hμ_sum, hpois⟩ := inner_poisson_sum K I hm hs0.le hs1 τ (hrep_ne 𝔟)
    have hsplit0 : ∑' μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K),
        cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (rep 𝔟 * μ.val) : ℝ) : ℂ) * (τ.re : ℂ)) *
          (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w (rep 𝔟 * μ.val) * τ.im)) =
        heckeKernel m s 0 ^ dK +
        ∑' μ : {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ.val ≠ 0},
          cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (rep 𝔟 * μ.val.val) : ℝ) : ℂ) *
              (τ.re : ℂ)) *
            (∏ w : InfinitePlace K,
              heckeKernel m s (realPlaceHom K w (rep 𝔟 * μ.val.val) * τ.im)) := by
      let z0 : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) := ⟨0, Submodule.zero_mem _⟩
      have hts := hμ_sum.tsum_eq_add_tsum_ite z0
      have hz0_val : cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (rep 𝔟 * z0.val) : ℝ) : ℂ) *
            (τ.re : ℂ)) *
          (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w (rep 𝔟 * z0.val) * τ.im)) =
          heckeKernel m s 0 ^ dK := by
        have htr : Algebra.trace ℚ K (rep 𝔟 * z0.val) = 0 := by simp [z0]
        have hhom : ∀ w : InfinitePlace K, realPlaceHom K w (rep 𝔟 * z0.val) * τ.im = 0 :=
            fun w ↦ by
          change realPlaceHom K w (rep 𝔟 * 0) * τ.im = 0
          rw [mul_zero, map_zero, zero_mul]
        simp_rw [htr, hhom]
        simp [dK, card_infinitePlace]
      rw [hts, hz0_val]
      congr 1
      let eNe : {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ.val ≠ 0} ≃
          {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ ≠ z0} :=
        Equiv.subtypeEquivRight fun μ ↦ by simp [z0, Subtype.ext_iff]
      have hbij : ∑' x : {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ.val ≠ 0},
          cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (rep 𝔟 * x.val.val) : ℝ) : ℂ) *
              (τ.re : ℂ)) *
            (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w (rep 𝔟 * x.val.val) * τ.im)) =
          ∑' μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K),
            if μ = z0 then 0 else
              cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (rep 𝔟 * μ.val) : ℝ) : ℂ) *
                  (τ.re : ℂ)) *
                (∏ w : InfinitePlace K,
                  heckeKernel m s (realPlaceHom K w (rep 𝔟 * μ.val) * τ.im)) := by
        let f : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) → ℂ := fun μ ↦
          cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (rep 𝔟 * μ.val) : ℝ) : ℂ) * (τ.re : ℂ)) *
            (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w (rep 𝔟 * μ.val) * τ.im))
        calc
          ∑' x : {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ.val ≠ 0}, f x.val
              = ∑' y : {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ ≠ z0}, f y.val :=
                eNe.tsum_eq (fun y ↦ f y.val)
          _ = ∑' μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K), if μ = z0 then 0 else f μ := by
                refine tsum_eq_tsum_of_ne_zero_bij
                  (i := fun x ↦ ⟨x.val, fun h ↦ x.property (by simp [h])⟩)
                  (fun _ _ h ↦ Subtype.ext (congrArg (fun z : {μ // μ ≠ z0} ↦ z.val) h))
                  (fun y hy ↦ ⟨⟨y.val, by
                    rw [Function.mem_support, ite_eq_right (fun h ↦ (y.property h).elim)]
                    exact hy⟩, Subtype.ext rfl⟩)
                  (fun x ↦ by
                    have hne : x.val ≠ z0 := fun h ↦ x.property (by simp [h])
                    simp [hne])
      exact hbij.symm
    rw [hpois, hsplit0, hrep_norm 𝔟, Real.mul_rpow hNI_pos.le (Nat.cast_nonneg _)]
    have hmul_c : ((NI ^ (1 - 2 * (m : ℝ) - 2 * s) *
          (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s)) *
          τ.im ^ ((1 - 2 * (m : ℝ) - 2 * s) * (dK : ℝ)) : ℝ) =
        (NI ^ (1 - 2 * (m : ℝ) - 2 * s) * τ.im ^ ((1 - 2 * (m : ℝ) - 2 * s) * (dK : ℝ))) *
          (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) := by ring
    rw [hmul_c, Complex.ofReal_mul
      (NI ^ (1 - 2 * (m : ℝ) - 2 * s) * τ.im ^ ((1 - 2 * (m : ℝ) - 2 * s) * (dK : ℝ))),
      tsum_mul_right]
    ring
  have hμ0_sum : Summable (fun 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹ ↦
      heckeKernel m s 0 ^ dK *
        (((Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)) := by
    have hσ : 1 < 2 * (m : ℝ) + 2 * s - 1 := by linarith
    have h1 : Summable (fun 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹ ↦
        (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s)) :=
      (summable_idealClassSet K (g := (ClassGroup.mk K I)⁻¹) hσ).congr fun 𝔟 ↦ by
        congr 1; ring
    exact (Complex.summable_ofReal.mpr h1).mul_left _
  let eRe := nonzeroDualReindexEquiv K I rep hrep_mem hrep_ne hrep_coe
  have hsig_norm := summable_reindex_sigma_norm K (ClassGroup.mk K I)⁻¹ hm hs0.le hs1 τ
  have hsig_sum := hsig_norm.of_norm
  let Fprod : IdealClassSet K (ClassGroup.mk K I)⁻¹ ×
      {μ : ↥(dualUnit K I : FractionalIdeal (𝓞 K)⁰ K) // μ.val ≠ 0} → ℂ := fun x ↦
    cexp (2 * π * Complex.I * ((Algebra.trace ℚ K (rep x.1 * x.2.val.val) : ℝ) : ℂ) * (τ.re : ℂ)) *
      (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w (rep x.1 * x.2.val.val) * τ.im)) *
      (((Ideal.absNorm x.1.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)
  let Fsig : (Σ ν : NonzeroInvDifferent K,
      {𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹ //
        𝔟.val.val ∣ (integralDifferentMul K ν).val}) → ℂ :=
    fun p ↦
      cexp (2 * π * Complex.I * ((Algebra.trace ℚ K p.1.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
        (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w p.1.val.val * τ.im)) *
        (((Ideal.absNorm p.2.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)
  have hF_comp : ∀ x, Fprod x = Fsig (eRe x) := fun ⟨_, _⟩ ↦ rfl
  have hprod_norm : Summable (fun x ↦ ‖Fprod x‖) :=
    (eRe.summable_iff (f := fun p ↦ ‖Fsig p‖)).mpr hsig_norm
  have hprod_sum : Summable Fprod := hprod_norm.of_norm
  have hμne_sum : Summable (fun 𝔟 ↦ ∑' μ, Fprod (𝔟, μ)) := by
    have hsplit_norm := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hprod_norm
    refine Summable.of_norm_bounded hsplit_norm.2 fun 𝔟 ↦ ?_
    exact norm_tsum_le_tsum_norm (hsplit_norm.1 𝔟)
  have htsum_μne : (∑' 𝔟, ∑' μ, Fprod (𝔟, μ)) =
      ∑' ν : NonzeroInvDifferent K,
        cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
          (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w ν.val.val * τ.im)) *
          ((∑' 𝔟 : {𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹ //
              𝔟.val.val ∣ (integralDifferentMul K ν).val},
            (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ) := by
    rw [← hprod_sum.tsum_prod' (fun 𝔟 ↦ hprod_sum.comp_injective (Prod.mk_right_injective 𝔟)),
      show (∑' p, Fprod p) = ∑' p, Fsig (eRe p) from tsum_congr hF_comp, eRe.tsum_eq Fsig,
      hsig_sum.tsum_sigma' (fun ν ↦
        @summable_of_finite_complex _ (finite_idealClassSet_dvd K (ClassGroup.mk K I)⁻¹ ν) _)]
    refine tsum_congr fun ν ↦ ?_
    dsimp only [Fsig]
    rw [tsum_mul_left, ← Complex.ofReal_tsum]
  rw [hsplit]
  simp_rw [hinner_split]
  rw [tsum_mul_left, hμ0_sum.tsum_add hμne_sum, htsum_μne, tsum_mul_left, ← Complex.ofReal_tsum]
  have hNI_c0 : NI ^ (2 * m) * τ.im ^ (s * (dK : ℝ)) * NI ^ (-(2 * (m : ℝ)) - 2 * s) =
      τ.im ^ (s * (dK : ℝ)) * NI ^ (-2 * s) := by
    rw [mul_comm (NI ^ (2 * m)), mul_assoc, ← Real.rpow_natCast NI (2 * m), ← Real.rpow_add hNI_pos]
    congr 2; push_cast; ring
  have hNI_c1 : NI ^ (2 * m) * τ.im ^ (s * (dK : ℝ)) * NI⁻¹ *
      (NI ^ (1 - 2 * (m : ℝ) - 2 * s) * τ.im ^ ((1 - 2 * (m : ℝ) - 2 * s) * (dK : ℝ))) =
      τ.im ^ ((1 - 2 * (m : ℝ) - s) * (dK : ℝ)) * NI ^ (-2 * s) := by
    calc
      NI ^ (2 * m) * τ.im ^ (s * (dK : ℝ)) * NI⁻¹ *
          (NI ^ (1 - 2 * (m : ℝ) - 2 * s) * τ.im ^ ((1 - 2 * (m : ℝ) - 2 * s) * (dK : ℝ)))
          = (τ.im ^ (s * (dK : ℝ)) * τ.im ^ ((1 - 2 * (m : ℝ) - 2 * s) * (dK : ℝ))) *
              (NI ^ (2 * m) * NI⁻¹ * NI ^ (1 - 2 * (m : ℝ) - 2 * s)) := by ring
      _ = τ.im ^ ((1 - 2 * (m : ℝ) - s) * (dK : ℝ)) * NI ^ (-2 * s) := by
            rw [← Real.rpow_add τ.im_pos, ← Real.rpow_natCast NI (2 * m), ← Real.rpow_neg_one NI,
              ← Real.rpow_add hNI_pos, ← Real.rpow_add hNI_pos]
            congr 2 <;> [ring; (push_cast; ring)]
  have hinv_split : (((NI * Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ))⁻¹ =
      ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ * ((NI⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, mul_inv, Complex.ofReal_inv, mul_comm]
  rw [hinv_split]
  have h1 : (((NI ^ (2 * m) : ℝ) : ℂ) * ((τ.im ^ (s * (dK : ℝ)) : ℝ) : ℂ) *
      ((NI ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ)) =
      ((τ.im ^ (s * (dK : ℝ)) * NI ^ (-2 * s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hNI_c0]
  have h2 : (((NI ^ (2 * m) : ℝ) : ℂ) * ((τ.im ^ (s * (dK : ℝ)) : ℝ) : ℂ) *
      ((NI⁻¹ : ℝ) : ℂ) *
      ((NI ^ (1 - 2 * (m : ℝ) - 2 * s) *
        τ.im ^ ((1 - 2 * (m : ℝ) - 2 * s) * (dK : ℝ)) : ℝ) : ℂ)) =
      ((τ.im ^ ((1 - 2 * (m : ℝ) - s) * (dK : ℝ)) * NI ^ (-2 * s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hNI_c1]
  set S1 : ℂ := ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
    (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ)
  set S2 : ℂ := heckeKernel m s 0 ^ dK *
      ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹,
        (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ) +
    ∑' ν : NonzeroInvDifferent K,
      cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
        (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w ν.val.val * τ.im)) *
        ((∑' 𝔟 : {𝔟 : IdealClassSet K (ClassGroup.mk K I)⁻¹ //
            𝔟.val.val ∣ (integralDifferentMul K ν).val},
          (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)
  linear_combination
    congrArg (· * S1) h1 +
    congrArg (fun z : ℂ ↦ ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ * z * S2) h2

/-! ### Limit `s → 0⁺` of the three Poisson pieces -/

omit [IsTotallyReal K] in
private lemma tsum_idealClassSet_congr {g₁ g₂ : ClassGroup (𝓞 K)} (hg : g₁ = g₂) (σ : ℝ) :
    ∑' 𝔟 : IdealClassSet K g₁, (Ideal.absNorm 𝔟.val.val : ℝ) ^ σ =
      ∑' 𝔟 : IdealClassSet K g₂, (Ideal.absNorm 𝔟.val.val : ℝ) ^ σ := by
  subst hg; rfl

omit [IsTotallyReal K] in
private lemma tendsto_c0_part (g : ClassGroup (𝓞 K)) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun s : ℝ ↦ ∑' 𝔟 : IdealClassSet K g,
        (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' 𝔟 : IdealClassSet K g, (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ))))) := by
  have h2m : (1 : ℝ) < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  refine tendsto_tsum_of_dominated_convergence (summable_idealClassSet K (g := g) h2m)
    (fun 𝔟 ↦ ?_) ?_
  · have hpos : (0 : ℝ) < (Ideal.absNorm 𝔟.val.val : ℝ) := by
      linarith [ideal_absNorm_ge_one K 𝔟.val]
    have h0 : Tendsto (fun s : ℝ ↦ -(2 * (m : ℝ)) - 2 * s) (𝓝 (0 : ℝ))
        (𝓝 (-(2 * (m : ℝ)) - 2 * 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
    exact tendsto_const_nhds.rpow (by simpa using h0.mono_left nhdsWithin_le_nhds) (Or.inl hpos.ne')
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) 𝔟
    have h1 : (1 : ℝ) ≤ (Ideal.absNorm 𝔟.val.val : ℝ) := ideal_absNorm_ge_one K 𝔟.val
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

omit [IsTotallyReal K] in
private lemma tendsto_mu0_part (g : ClassGroup (𝓞 K))
    (hd : 2 ≤ Module.finrank ℚ K) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun s : ℝ ↦ heckeKernel m s 0 ^ Module.finrank ℚ K *
        ((∑' 𝔟 : IdealClassSet K g,
          (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let dK : ℕ := Module.finrank ℚ K
  have hmap : Tendsto (fun s : ℝ ↦ 1 + 2 * s) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun s : ℝ ↦ 1 + 2 * s) (𝓝 (0 : ℝ)) (𝓝 (1 + 2 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      change (1 : ℝ) < 1 + 2 * s; linarith
  have hres : Tendsto (fun s : ℝ ↦
      ‖(((1 + 2 * s : ℝ) : ℂ) - 1) * NumberField.dedekindZeta K ((1 + 2 * s : ℝ) : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖(NumberField.dedekindZeta_residue K : ℂ)‖) :=
    ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hmap).norm
  have hpow : Tendsto (fun s : ℝ ↦ ((2 * π) ^ dK / 2) * s ^ (dK - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ ((2 * π) ^ dK / 2) * s ^ (dK - 1)) (𝓝 (0 : ℝ))
        (𝓝 (((2 * π) ^ dK / 2) * (0 : ℝ) ^ (dK - 1))) :=
      tendsto_const_nhds.mul (tendsto_id.pow _)
    rw [zero_pow (by omega : dK - 1 ≠ 0), mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hbound_lim := hpow.mul hres
  rw [zero_mul] at hbound_lim
  refine squeeze_zero_norm' ?_ hbound_lim
  filter_upwards [self_mem_nhdsWithin] with s (hs0 : 0 < s)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hσ1 : (1 : ℝ) < 1 + 2 * s := by linarith
  have hσ2 : (1 : ℝ) < 2 * (m : ℝ) + 2 * s - 1 := by linarith
  have hsum_le : ∑' 𝔟 : IdealClassSet K g,
        (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) ≤
      ‖NumberField.dedekindZeta K ((1 + 2 * s : ℝ) : ℂ)‖ := by
    have hle1 : ∑' 𝔟 : IdealClassSet K g,
          (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) ≤
        ∑' 𝔟 : IdealClassSet K g, (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(1 + 2 * s)) :=
      ((summable_idealClassSet K (g := g) hσ2).congr fun 𝔟 ↦ by congr 1; ring).tsum_le_tsum
        (fun 𝔟 ↦ Real.rpow_le_rpow_of_exponent_le (ideal_absNorm_ge_one K 𝔟.val) (by linarith))
        (summable_idealClassSet K (g := g) hσ1)
    have hle2 := Finset.single_le_sum (f := fun g' : ClassGroup (𝓞 K) ↦
          ∑' 𝔟 : IdealClassSet K g', (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(1 + 2 * s)))
        (fun g' _ ↦ tsum_nonneg fun 𝔟 ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.mem_univ g)
    have hnn : 0 ≤ ∑' 𝔟 : (Ideal (𝓞 K))⁰, (Ideal.absNorm 𝔟.val : ℝ) ^ (-(1 + 2 * s)) :=
      tsum_nonneg fun 𝔟 ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc
      ∑' 𝔟 : IdealClassSet K g, (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s)
          ≤ ∑' 𝔟 : (Ideal (𝓞 K))⁰, (Ideal.absNorm 𝔟.val : ℝ) ^ (-(1 + 2 * s)) := by
            rw [← sum_classGroup_tsum_idealClassSet K hσ1]; exact hle1.trans hle2
      _ = ‖NumberField.dedekindZeta K ((1 + 2 * s : ℝ) : ℂ)‖ := by
            rw [← (summable_and_tsum_ideals_eq_dedekindZeta K hσ1).2, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hnn]
  have hsum_nn : 0 ≤ ∑' 𝔟 : IdealClassSet K g,
      (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) :=
    tsum_nonneg fun 𝔟 ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsub_norm : ‖(((1 + 2 * s : ℝ) : ℂ) - 1)‖ = 2 * s := by
    rw [show (((1 + 2 * s : ℝ) : ℂ) - 1) = ((2 * s : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nn,
    norm_mul, hsub_norm]
  calc
    ‖heckeKernel m s 0‖ ^ dK *
        ∑' 𝔟 : IdealClassSet K g, (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s)
        ≤ (2 * π * s) ^ dK * ‖NumberField.dedekindZeta K ((1 + 2 * s : ℝ) : ℂ)‖ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_heckeKernel_zero_le hm hs0.le) dK)
            hsum_le hsum_nn (by positivity)
    _ = ((2 * π) ^ dK / 2) * s ^ (dK - 1) *
          (2 * s * ‖NumberField.dedekindZeta K ((1 + 2 * s : ℝ) : ℂ)‖) := by
          have hsd : s ^ dK = s ^ (dK - 1) * s := by
            rw [← pow_succ, show dK - 1 + 1 = dK by omega]
          rw [mul_pow, hsd]; ring

private lemma norm_muneTerm_le (g : ClassGroup (𝓞 K)) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ : ℍ) (ν : NonzeroInvDifferent K) :
    ‖muneTerm K g m s τ ν‖ ≤ muneBound K m τ ν := by
  have hsum_nn : 0 ≤ ∑' 𝔟 : {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val},
      (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have heq : ‖muneTerm K g m s τ ν‖ =
      ∑' x : {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val},
        ‖cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
          (∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w ν.val.val * τ.im)) *
          (((Ideal.absNorm x.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ)‖ := by
    dsimp only [muneTerm]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nn, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_; symm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [heq]; exact sum_norm_sigma_fiber_le K g hm hs0 hs1 τ ν

private lemma tendsto_mune_part (g : ClassGroup (𝓞 K)) {m : ℕ} (hm : 1 ≤ m) (τ : ℍ) :
    Tendsto (fun s : ℝ ↦ ∑' ν : NonzeroInvDifferent K, muneTerm K g m s τ ν)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' ν : NonzeroInvDifferent K, muneTerm K g m 0 τ ν)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_muneBound K m τ) (fun ν ↦ ?_) ?_
  · have hprod : Tendsto (fun s : ℝ ↦
        ∏ w : InfinitePlace K, heckeKernel m s (realPlaceHom K w ν.val.val * τ.im))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∏ w : InfinitePlace K, heckeKernel m 0 (realPlaceHom K w ν.val.val * τ.im))) :=
      tendsto_finsetProd _ fun w _ ↦
        (tendsto_heckeKernel_zero hm _).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    let ft : Fintype {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val} :=
      @Fintype.ofFinite _ (finite_idealClassSet_dvd K g ν)
    have hinner : Tendsto (fun s : ℝ ↦
        ∑' 𝔟 : {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val},
          (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' 𝔟 : {𝔟 : IdealClassSet K g // 𝔟.val.val ∣ (integralDifferentMul K ν).val},
          (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ)))) := by
      simp_rw [@tsum_fintype_real _ ft]
      refine tendsto_finsetSum _ fun 𝔟 _ ↦ ?_
      have hpos : (0 : ℝ) < (Ideal.absNorm 𝔟.val.val.val : ℝ) := by
        linarith [ideal_absNorm_ge_one K 𝔟.val.val]
      have h0 : Tendsto (fun s : ℝ ↦ 1 - 2 * (m : ℝ) - 2 * s) (𝓝 (0 : ℝ))
          (𝓝 (1 - 2 * (m : ℝ) - 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
      exact tendsto_const_nhds.rpow (by simpa using h0.mono_left nhdsWithin_le_nhds)
        (Or.inl hpos.ne')
    have hlim := (hprod.const_mul
        (cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hinner)
    change Tendsto (fun s ↦ muneTerm K g m s τ ν) (𝓝[>] 0) (𝓝 (muneTerm K g m 0 τ ν))
    dsimp only [muneTerm]; simp only [mul_zero, sub_zero]
    exact hlim
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs ν
    exact norm_muneTerm_le K g hm hs.1.le hs.2.le τ ν

/-! ### Totally positive elements of `𝔡_K⁻¹`, trace integrality, and `q`-series grouping -/

private abbrev TotPosInvDiff :=
  {ν : NonzeroInvDifferent K // ∀ w : InfinitePlace K, 0 < realPlaceHom K w ν.val.val}

omit [IsTotallyReal K] in
private lemma exists_int_trace_invDifferent (ν : NonzeroInvDifferent K) :
    ∃ k : ℤ, (k : ℚ) = Algebra.trace ℚ K ν.val.val := by
  have hmem : ν.val.val ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have hcoe : ((dualUnit K 1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      simpa only [Units.val_one] using coe_dualUnit K 1
    rw [← hcoe, dualUnit_eq, one_mul]; exact ν.val.property
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual
    (one_ne_zero : (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0)).mp hmem 1
    ((algebraMap (𝓞 K) K).map_one ▸ FractionalIdeal.coe_mem_one (𝓞 K)⁰ 1)
  exact ⟨k, by simpa [Algebra.traceForm_apply] using hk⟩

private def trNat (ν : TotPosInvDiff K) : ℕ :=
  (exists_int_trace_invDifferent K ν.val).choose.toNat

private lemma trace_pos_of_totPos (ν : TotPosInvDiff K) :
    0 < (Algebra.trace ℚ K ν.val.val.val : ℝ) := by
  rw [← sum_realPlaceHom_eq_trace K ν.val.val.val]
  exact Finset.sum_pos (fun w _ ↦ ν.property w) (Finset.univ_nonempty_iff.mpr
    (Fintype.card_pos_iff.mp (by rw [card_infinitePlace]; exact Module.finrank_pos)))

private lemma trNat_cast (ν : TotPosInvDiff K) :
    (trNat K ν : ℝ) = (Algebra.trace ℚ K ν.val.val.val : ℝ) := by
  have hpos := trace_pos_of_totPos K ν
  have hk_real : (((exists_int_trace_invDifferent K ν.val).choose : ℤ) : ℝ) =
      (Algebra.trace ℚ K ν.val.val.val : ℝ) := by
    exact_mod_cast (exists_int_trace_invDifferent K ν.val).choose_spec
  have hk_pos : 0 < (exists_int_trace_invDifferent K ν.val).choose := by
    rw [← hk_real] at hpos; exact_mod_cast hpos
  rw [← hk_real]; exact_mod_cast Int.toNat_of_nonneg hk_pos.le

private lemma trNat_pos (ν : TotPosInvDiff K) : 1 ≤ trNat K ν :=
  Nat.succ_le_of_lt (Nat.cast_pos.mp (by rw [trNat_cast]; exact trace_pos_of_totPos K ν))

private lemma finite_totPosInvDiff_fiber (n : ℕ) :
    Finite {ν : TotPosInvDiff K // trNat K ν = n} := by
  by_cases hn : n = 0
  · subst hn
    have hEmpty : IsEmpty {ν : TotPosInvDiff K // trNat K ν = 0} :=
      ⟨fun ν ↦ by linarith [trNat_pos K ν.val, ν.property]⟩
    exact @Finite.of_subsingleton _ ⟨fun a _ ↦ (hEmpty.false a).elim⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : Summable (fun _ : {ν : TotPosInvDiff K // trNat K ν = n} ↦
        (n : ℝ) ^ Module.finrank ℚ K * Real.exp (-(n : ℝ))) := by
      have hinj : Function.Injective
          (fun ν : {ν : TotPosInvDiff K // trNat K ν = n} ↦ ν.val.val.val) :=
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))
      refine ((summable_sum_abs_pow_mul_exp_fractionalIdeal K (differentUnit K)⁻¹
        one_pos).comp_injective hinj).congr fun ν ↦ ?_
      have htr : ∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val.val.val| = (n : ℝ) := by
        rw [Finset.sum_congr rfl fun w _ ↦ abs_of_pos (ν.val.property w),
          sum_realPlaceHom_eq_trace K _, ← trNat_cast K ν.val, ν.property]
      change (∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val.val.val|) ^ Module.finrank ℚ K *
        Real.exp (-1 * ∑ w : InfinitePlace K, |realPlaceHom K w ν.val.val.val.val|) = _
      rw [htr, neg_one_mul]
    have hc_pos : 0 < (n : ℝ) ^ Module.finrank ℚ K * Real.exp (-(n : ℝ)) := by positivity
    have hev := hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds hc_pos)
    rw [Filter.eventually_cofinite] at hev
    exact Set.finite_univ_iff.mp (hev.subset fun _ _ ↦ lt_irrefl _)

private def qTerm (I : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : ℕ)
    (ν : TotPosInvDiff K) : ℚ :=
  |Algebra.norm ℚ ν.val.val.val| ^ (2 * m - 1) *
    ∑ g : ClassGroup (𝓞 K),
      ∑' 𝔟 : {𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹ //
          𝔟.val.val ∣ (integralDifferentMul K ν.val).val},
        (Ideal.absNorm 𝔟.val.val.val : ℚ) ^ (1 - 2 * (m : ℤ))

private lemma qTerm_cast (I : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : ℕ)
    (ν : TotPosInvDiff K) :
    (qTerm K I m ν : ℂ) =
      ((∏ w : InfinitePlace K, realPlaceHom K w ν.val.val.val : ℝ) : ℂ) ^ (2 * m - 1) *
        ∑ g : ClassGroup (𝓞 K),
          ((∑' 𝔟 : {𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹ //
              𝔟.val.val ∣ (integralDifferentMul K ν.val).val},
            (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ)) : ℝ) : ℂ) := by
  have hnorm : ((|Algebra.norm ℚ ν.val.val.val| : ℚ) : ℝ) =
      ∏ w : InfinitePlace K, realPlaceHom K w ν.val.val.val := by
    rw [Rat.cast_abs, ← prod_abs_realPlaceHom_eq_abs_norm]
    exact Finset.prod_congr rfl fun w _ ↦ abs_of_pos (ν.property w)
  have hsum_cast : ∀ g : ClassGroup (𝓞 K),
      ((∑' 𝔟 : {𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹ //
          𝔟.val.val ∣ (integralDifferentMul K ν.val).val},
        (Ideal.absNorm 𝔟.val.val.val : ℚ) ^ (1 - 2 * (m : ℤ)) : ℚ) : ℂ) =
      ((∑' 𝔟 : {𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹ //
          𝔟.val.val ∣ (integralDifferentMul K ν.val).val},
        (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ)) : ℝ) : ℂ) := fun g ↦ by
    let ft : Fintype {𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹ //
        𝔟.val.val ∣ (integralDifferentMul K ν.val).val} :=
      @Fintype.ofFinite _ (finite_idealClassSet_dvd K (ClassGroup.mk K (I g))⁻¹ ν.val)
    rw [@tsum_fintype_rat _ ft, @tsum_fintype_real _ ft]; push_cast
    refine Finset.sum_congr rfl fun 𝔟 _ ↦ ?_
    rw [show (1 - 2 * (m : ℝ)) = ((1 - 2 * (m : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]; push_cast; rfl
  dsimp only [qTerm]; rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_sum]
  simp_rw [hsum_cast]; congr 2; rw [← Complex.ofReal_ratCast, hnorm]

omit [IsTotallyReal K] in
private lemma alpha_eq_rat_mul (m : ℕ) :
    (((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) ^ Module.finrank ℚ K *
        ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹) =
      ((((-1 : ℚ) ^ m * (2 : ℚ) ^ (2 * m) / ((2 * m - 1).factorial : ℚ)) ^
        Module.finrank ℚ K : ℚ) : ℂ) *
        (π : ℂ) ^ (2 * m * Module.finrank ℚ K) /
        (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ) := by
  have h2piI : (2 * π * Complex.I) ^ (2 * m) =
      (((-1 : ℚ) ^ m * (2 : ℚ) ^ (2 * m) : ℚ) : ℂ) * (π : ℂ) ^ (2 * m) := by
    have hI : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by rw [pow_mul, Complex.I_sq]
    rw [mul_pow, mul_pow, hI]; push_cast; ring
  rw [h2piI, mul_div_right_comm, mul_pow, ← pow_mul, div_eq_mul_inv]; push_cast; rfl

omit [IsTotallyReal K] in
private lemma alpha_ne_zero (m : ℕ) :
    (((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) ^ Module.finrank ℚ K *
        ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹) ≠ 0 := by
  rw [alpha_eq_rat_mul]
  have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  refine div_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD_pos).ne')
  exact Rat.cast_ne_zero.mpr (pow_ne_zero _ (div_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))

/-! ### Main Fourier limit and Klingen–Siegel theorem for `[K : ℚ] ≥ 2` -/

/-- **Fourier expansion as `s → 0⁺`** (Hecke 1924; Klingen 1962; Siegel 1969): for a totally real
number field `K` of degree `d = Module.finrank ℚ K ≥ 2`, integer `m ≥ 1`, and fractional ideal
representatives `I g` with `ClassGroup.mk K (I g) = g⁻¹`, the normalized ideal-class sum of Hecke
Eisenstein series converges as `s → 0⁺` to a convergent `q`-series whose constant term is
`α⁻¹ * dedekindZeta K (2 * m)` and whose positive-index Fourier coefficients are rational. -/
theorem tendsto_sum_heckeEisensteinSeries_qSeries
    (hd : 2 ≤ Module.finrank ℚ K) {m : ℕ} (hm : 1 ≤ m)
    (I : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hI : ∀ g : ClassGroup (𝓞 K), ClassGroup.mk K (I g) = g⁻¹) :
    let α : ℂ :=
      ((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) ^ Module.finrank ℚ K *
        ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹
    ∃ c : ℕ → ℂ,
      c 0 = α⁻¹ * NumberField.dedekindZeta K (2 * (m : ℂ)) ∧
      (∀ n : ℕ, 1 ≤ n → ∃ q : ℚ, c n = (q : ℂ)) ∧
      ∀ τ : ℍ,
        HasSum (fun n : ℕ ↦ c n * cexp (2 * π * Complex.I * (τ : ℂ)) ^ n)
          (∑' n : ℕ, c n * cexp (2 * π * Complex.I * (τ : ℂ)) ^ n) ∧
        Tendsto (fun s : ℝ ↦
            α⁻¹ * ∑ g : ClassGroup (𝓞 K),
              (((FractionalIdeal.absNorm (I g : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ (2 * m) : ℝ) :
                ℂ) * heckeEisensteinSeries K (I g) m s τ)
          (𝓝[>] (0 : ℝ))
          (𝓝 (∑' n : ℕ, c n * cexp (2 * π * Complex.I * (τ : ℂ)) ^ n)) := by
  classical
  dsimp only
  let dK : ℕ := Module.finrank ℚ K
  let α : ℂ := ((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) ^ dK *
    ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹
  have hα_ne : α ≠ 0 := alpha_ne_zero K m
  let cRat : ℕ → ℚ := fun n ↦ ∑' ν : {ν : TotPosInvDiff K // trNat K ν = n}, qTerm K I m ν.val
  let c : ℕ → ℂ := fun n ↦
    if n = 0 then α⁻¹ * NumberField.dedekindZeta K (2 * (m : ℂ)) else (cRat n : ℂ)
  refine ⟨c, by simp only [c, ↓reduceIte]; rfl, fun n hn ↦ ⟨cRat n, by simp [c, Nat.ne_of_gt hn]⟩,
    fun τ ↦ ?_⟩
  have hlim_g : ∀ g : ClassGroup (𝓞 K),
      Tendsto (fun s : ℝ ↦
          (((FractionalIdeal.absNorm (I g : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ (2 * m) : ℝ) : ℂ) *
            heckeEisensteinSeries K (I g) m s τ)
        (𝓝[>] (0 : ℝ))
        (𝓝 (((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹,
              (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ))) : ℝ) : ℂ) +
            ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
              ((τ.im ^ ((1 - 2 * (m : ℝ)) * (dK : ℝ)) : ℝ) : ℂ) *
              ∑' ν : NonzeroInvDifferent K, muneTerm K (ClassGroup.mk K (I g))⁻¹ m 0 τ ν)) :=
    fun g ↦ by
      let NI : ℝ := (FractionalIdeal.absNorm (I g : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
      have hNI_lim : Tendsto (fun s : ℝ ↦ NI ^ (-2 * s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h0 : Tendsto (fun s : ℝ ↦ NI ^ (-2 * s)) (𝓝 (0 : ℝ)) (𝓝 (NI ^ (-2 * (0 : ℝ)))) :=
          tendsto_const_nhds.rpow (tendsto_const_nhds.mul tendsto_id)
            (Or.inl (absNorm_fractionalIdeal_pos K (I g)).ne')
        simpa using h0.mono_left nhdsWithin_le_nhds
      have him1 : Tendsto (fun s : ℝ ↦ τ.im ^ (s * (dK : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h0 : Tendsto (fun s : ℝ ↦ τ.im ^ (s * (dK : ℝ))) (𝓝 (0 : ℝ))
            (𝓝 (τ.im ^ ((0 : ℝ) * (dK : ℝ)))) :=
          tendsto_const_nhds.rpow (tendsto_id.mul tendsto_const_nhds) (Or.inl τ.im_pos.ne')
        simpa using h0.mono_left nhdsWithin_le_nhds
      have him2 : Tendsto (fun s : ℝ ↦ τ.im ^ ((1 - 2 * (m : ℝ) - s) * (dK : ℝ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (τ.im ^ ((1 - 2 * (m : ℝ)) * (dK : ℝ)))) := by
        have h0 : Tendsto (fun s : ℝ ↦ τ.im ^ ((1 - 2 * (m : ℝ) - s) * (dK : ℝ))) (𝓝 (0 : ℝ))
            (𝓝 (τ.im ^ ((1 - 2 * (m : ℝ) - 0) * (dK : ℝ)))) :=
          tendsto_const_nhds.rpow ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds)
            (Or.inl τ.im_pos.ne')
        simpa using h0.mono_left nhdsWithin_le_nhds
      have hpart1 : Tendsto (fun s : ℝ ↦
          ((τ.im ^ (s * (dK : ℝ)) * NI ^ (-2 * s) : ℝ) : ℂ) *
            ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹,
              (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ)) - 2 * s) : ℝ) : ℂ))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹,
            (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ))) : ℝ) : ℂ)) := by
        have hcoef := Complex.continuous_ofReal.continuousAt.tendsto.comp (him1.mul hNI_lim)
        rw [mul_one, Complex.ofReal_one] at hcoef
        have h := hcoef.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_c0_part K (ClassGroup.mk K (I g))⁻¹ hm))
        rw [one_mul] at h; exact h
      have hpart2 : Tendsto (fun s : ℝ ↦
          ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
            ((τ.im ^ ((1 - 2 * (m : ℝ) - s) * (dK : ℝ)) * NI ^ (-2 * s) : ℝ) : ℂ) *
            (heckeKernel m s 0 ^ dK *
              ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹,
                (Ideal.absNorm 𝔟.val.val : ℝ) ^ (1 - 2 * (m : ℝ) - 2 * s) : ℝ) : ℂ) +
            ∑' ν : NonzeroInvDifferent K, muneTerm K (ClassGroup.mk K (I g))⁻¹ m s τ ν))
          (𝓝[>] (0 : ℝ))
          (𝓝 (((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
            ((τ.im ^ ((1 - 2 * (m : ℝ)) * (dK : ℝ)) : ℝ) : ℂ) *
            ∑' ν : NonzeroInvDifferent K, muneTerm K (ClassGroup.mk K (I g))⁻¹ m 0 τ ν)) := by
        have hcoef := Complex.continuous_ofReal.continuousAt.tendsto.comp (him2.mul hNI_lim)
        rw [mul_one] at hcoef
        have hsum := (tendsto_mu0_part K (ClassGroup.mk K (I g))⁻¹ hd hm).add
          (tendsto_mune_part K (ClassGroup.mk K (I g))⁻¹ hm τ)
        rw [zero_add] at hsum; exact (tendsto_const_nhds.mul hcoef).mul hsum
      refine (hpart1.add hpart2).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      exact (heckeEisensteinSeries_poisson_decomp K (I g) hm hs.1 hs.2.le τ).symm
  have hlim_all := (tendsto_finsetSum Finset.univ fun g _ ↦ hlim_g g).const_mul α⁻¹
  let L0 : ℂ := α⁻¹ * ∑ g : ClassGroup (𝓞 K),
    ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹,
        (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ))) : ℝ) : ℂ)
  let L1 : ℂ := α⁻¹ * ∑ g : ClassGroup (𝓞 K),
    ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
      ((τ.im ^ ((1 - 2 * (m : ℝ)) * (dK : ℝ)) : ℝ) : ℂ) *
      ∑' ν : NonzeroInvDifferent K, muneTerm K (ClassGroup.mk K (I g))⁻¹ m 0 τ ν
  have hL_split : α⁻¹ * ∑ g : ClassGroup (𝓞 K), (
      ((∑' 𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹,
          (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ))) : ℝ) : ℂ) +
      ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
        ((τ.im ^ ((1 - 2 * (m : ℝ)) * (dK : ℝ)) : ℝ) : ℂ) *
        ∑' ν : NonzeroInvDifferent K, muneTerm K (ClassGroup.mk K (I g))⁻¹ m 0 τ ν) = L0 + L1 := by
    rw [Finset.sum_add_distrib, mul_add]
  have hL0_eq : L0 = c 0 := by
    have h2m : (1 : ℝ) < 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
    have hsum_g : ∑ g : ClassGroup (𝓞 K),
        ∑' 𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹,
          (Ideal.absNorm 𝔟.val.val : ℝ) ^ (-(2 * (m : ℝ))) =
        ∑' 𝔟 : (Ideal (𝓞 K))⁰, (Ideal.absNorm 𝔟.val : ℝ) ^ (-(2 * (m : ℝ))) := by
      rw [← sum_classGroup_tsum_idealClassSet K h2m]
      exact Finset.sum_congr rfl fun g _ ↦ tsum_idealClassSet_congr K (by rw [hI g, inv_inv]) _
    dsimp only [L0, c]; simp only [↓reduceIte]
    rw [← Complex.ofReal_sum, hsum_g, (summable_and_tsum_ideals_eq_dedekindZeta K h2m).2,
      show ((2 * (m : ℝ) : ℝ) : ℂ) = 2 * (m : ℂ) by push_cast; rfl]
  have hterm_norm_sum : ∀ g : ClassGroup (𝓞 K),
      Summable (fun ν : NonzeroInvDifferent K ↦
        ‖muneTerm K (ClassGroup.mk K (I g))⁻¹ m 0 τ ν‖) := fun g ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun ν ↦ norm_muneTerm_le K (ClassGroup.mk K (I g))⁻¹ hm le_rfl zero_le_one τ ν)
      (summable_muneBound K m τ)
  let Fν : NonzeroInvDifferent K → ℂ := fun ν ↦
    α⁻¹ * ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
      ((τ.im ^ ((1 - 2 * (m : ℝ)) * (dK : ℝ)) : ℝ) : ℂ) *
      ∑ g : ClassGroup (𝓞 K), muneTerm K (ClassGroup.mk K (I g))⁻¹ m 0 τ ν
  have hFν_norm_sum : Summable (fun ν : NonzeroInvDifferent K ↦ ‖Fν ν‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun ν ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _))
      ((summable_sum fun g _ ↦ hterm_norm_sum g).mul_left _)
  have hL1_eq : L1 = ∑' ν : NonzeroInvDifferent K, Fν ν := by
    dsimp only [L1]
    rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc,
      ← Summable.tsum_finsetSum (fun g _ ↦ (hterm_norm_sum g).of_norm), ← tsum_mul_left]
  have hFν_eval : ∀ ν : NonzeroInvDifferent K,
      Fν ν = if h : ∀ w : InfinitePlace K, 0 < realPlaceHom K w ν.val.val then
          (qTerm K I m ⟨ν, h⟩ : ℂ) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ trNat K ⟨ν, h⟩
        else 0 := fun ν ↦ by
    have hFν_factor : Fν ν =
        α⁻¹ * ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
          ((τ.im ^ ((1 - 2 * (m : ℝ)) * (dK : ℝ)) : ℝ) : ℂ) *
          (cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
            (∏ w : InfinitePlace K, heckeKernel m 0 (realPlaceHom K w ν.val.val * τ.im)) *
            ∑ g : ClassGroup (𝓞 K),
              ((∑' 𝔟 : {𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹ //
                  𝔟.val.val ∣ (integralDifferentMul K ν).val},
                (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ)) : ℝ) : ℂ)) := by
      dsimp only [Fν, muneTerm]; simp only [mul_zero, sub_zero]; rw [← Finset.mul_sum]
    rw [hFν_factor]
    by_cases hpos : ∀ w : InfinitePlace K, 0 < realPlaceHom K w ν.val.val
    · rw [dite_eq_left_of_eq_true (eq_true hpos)]
      have hprod_ker :
          ∏ w : InfinitePlace K, heckeKernel m 0 (realPlaceHom K w ν.val.val * τ.im) =
            ((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) ^ dK *
              (((∏ w : InfinitePlace K, realPlaceHom K w ν.val.val : ℝ) : ℂ) ^ (2 * m - 1)) *
              ((τ.im ^ ((2 * (m : ℝ) - 1) * (dK : ℝ)) : ℝ) : ℂ) *
              cexp (-(2 * π * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.im : ℂ))) := by
        have hterm : ∀ w : InfinitePlace K,
            heckeKernel m 0 (realPlaceHom K w ν.val.val * τ.im) =
              ((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) *
                ((realPlaceHom K w ν.val.val : ℂ) ^ (2 * m - 1) * (τ.im : ℂ) ^ (2 * m - 1)) *
                cexp (-(2 * π * (realPlaceHom K w ν.val.val : ℂ) * (τ.im : ℂ))) := fun w ↦ by
          rw [heckeKernel_zero_eq hm, ite_eq_left (mul_pos (hpos w) τ.im_pos), Complex.ofReal_mul,
            mul_pow (realPlaceHom K w ν.val.val : ℂ), ← mul_assoc (2 * (π : ℂ))]
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.prod_const, Finset.card_univ, card_infinitePlace,
          ← Complex.exp_sum]
        have hprod_pow : (∏ w : InfinitePlace K, (realPlaceHom K w ν.val.val : ℂ) ^ (2 * m - 1)) =
            ((∏ w : InfinitePlace K, realPlaceHom K w ν.val.val : ℝ) : ℂ) ^ (2 * m - 1) := by
          simp [Finset.prod_pow]
        have hsum_exp : ∑ w : InfinitePlace K,
              -(2 * π * (realPlaceHom K w ν.val.val : ℂ) * (τ.im : ℂ)) =
            -(2 * π * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.im : ℂ)) := by
          rw [← sum_realPlaceHom_eq_trace K ν.val.val, Complex.ofReal_sum, Finset.mul_sum,
            Finset.sum_mul, ← Finset.sum_neg_distrib]
        have him_pow : ((τ.im : ℂ) ^ (2 * m - 1)) ^ Module.finrank ℚ K =
            ((τ.im ^ ((2 * (m : ℝ) - 1) * (dK : ℝ)) : ℝ) : ℂ) := by
          rw [← pow_mul, ← Complex.ofReal_pow, ← Real.rpow_natCast]
          congr 2; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
        rw [hprod_pow, hsum_exp, him_pow]; dsimp only [dK]; ring
      have him_cancel : ((τ.im ^ ((1 - 2 * (m : ℝ)) * (dK : ℝ)) : ℝ) : ℂ) *
          ((τ.im ^ ((2 * (m : ℝ) - 1) * (dK : ℝ)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add τ.im_pos,
          show (1 - 2 * (m : ℝ)) * (dK : ℝ) + (2 * (m : ℝ) - 1) * (dK : ℝ) = 0 by ring,
          Real.rpow_zero, Complex.ofReal_one]
      have hexp_comb :
          cexp (2 * π * Complex.I * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.re : ℂ)) *
            cexp (-(2 * π * ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) * (τ.im : ℂ))) =
          cexp (2 * π * Complex.I * (τ : ℂ)) ^ trNat K ⟨ν, hpos⟩ := by
        rw [← Complex.exp_add, ← Complex.exp_natCast_mul]; congr 1
        have htr : ((trNat K ⟨ν, hpos⟩ : ℕ) : ℂ) = ((Algebra.trace ℚ K ν.val.val : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, trNat_cast K ⟨ν, hpos⟩]
        have hτc : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I := (Complex.re_add_im τ).symm
        rw [htr, hτc]; ring_nf; rw [Complex.I_sq]; ring
      have hα_cancel : α⁻¹ * ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
          ((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) ^ dK = 1 := by
        rw [show α⁻¹ * ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
            ((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) ^ dK = α⁻¹ * α by
          dsimp only [α]; ring, inv_mul_cancel₀ hα_ne]
      rw [hprod_ker, qTerm_cast]
      set A : ℂ := ((∏ w : InfinitePlace K, realPlaceHom K w ν.val.val : ℝ) : ℂ) ^ (2 * m - 1)
      set B : ℂ := ∑ g : ClassGroup (𝓞 K),
        ((∑' 𝔟 : {𝔟 : IdealClassSet K (ClassGroup.mk K (I g))⁻¹ //
            𝔟.val.val ∣ (integralDifferentMul K ν).val},
          (Ideal.absNorm 𝔟.val.val.val : ℝ) ^ (1 - 2 * (m : ℝ)) : ℝ) : ℂ)
      linear_combination
        (A * B * cexp (2 * π * Complex.I * (τ : ℂ)) ^ trNat K ⟨ν, hpos⟩) * hα_cancel +
        (α⁻¹ * ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
          ((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) ^ dK * A * B *
          cexp (2 * π * Complex.I * (τ : ℂ)) ^ trNat K ⟨ν, hpos⟩) * him_cancel +
        (α⁻¹ * ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹ *
          ((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) ^ dK *
          ((τ.im ^ ((1 - 2 * (m : ℝ)) * (dK : ℝ)) : ℝ) : ℂ) *
          ((τ.im ^ ((2 * (m : ℝ) - 1) * (dK : ℝ)) : ℝ) : ℂ) * A * B) * hexp_comb
    · rw [dite_eq_right_of_eq_false (eq_false hpos)]
      push Not at hpos; obtain ⟨w₀, hw₀⟩ := hpos
      have hker0 : heckeKernel m 0 (realPlaceHom K w₀ ν.val.val * τ.im) = 0 := by
        rw [heckeKernel_zero_eq hm, ite_eq_right fun h ↦ by
          have := mul_nonpos_of_nonpos_of_nonneg hw₀ τ.im_pos.le; linarith]
      rw [Finset.prod_eq_zero (Finset.mem_univ w₀) hker0, mul_zero, zero_mul, mul_zero]
  let Gtp : TotPosInvDiff K → ℂ := fun ν ↦
    (qTerm K I m ν : ℂ) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ trNat K ν
  have hGtp_norm_sum : Summable (fun ν : TotPosInvDiff K ↦ ‖Gtp ν‖) := by
    refine (hFν_norm_sum.comp_injective (Subtype.val_injective (p := fun ν : NonzeroInvDifferent K ↦
      ∀ w : InfinitePlace K, 0 < realPlaceHom K w ν.val.val))).congr fun ν ↦ ?_
    change ‖Fν ν.val‖ = ‖Gtp ν‖; rw [hFν_eval ν.val, dite_eq_left_of_eq_true (eq_true ν.property)]
  have hL1_tp : L1 = ∑' ν : TotPosInvDiff K, Gtp ν := by
    rw [hL1_eq]
    refine tsum_eq_tsum_of_ne_zero_bij (i := fun x ↦ x.val.val)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
      (fun y hy ↦ by
        have hpos : ∀ w : InfinitePlace K, 0 < realPlaceHom K w y.val.val := by
          by_contra hc; exact hy (by rw [hFν_eval y, dite_eq_right_of_eq_false (eq_false hc)])
        refine ⟨⟨⟨y, hpos⟩, ?_⟩, rfl⟩
        rw [Function.mem_support]; rwa [Function.mem_support, hFν_eval y,
          dite_eq_left_of_eq_true (eq_true hpos)] at hy)
      (fun x ↦ by rw [hFν_eval x.val.val, dite_eq_left_of_eq_true (eq_true x.val.property)])
  let eFib : (Σ n : ℕ, {ν : TotPosInvDiff K // trNat K ν = n}) ≃ TotPosInvDiff K :=
    Equiv.sigmaFiberEquiv (trNat K)
  have hsig_norm : Summable (fun p : Σ n : ℕ, {ν : TotPosInvDiff K // trNat K ν = n} ↦
      ‖Gtp (eFib p)‖) := (eFib.summable_iff (f := fun ν ↦ ‖Gtp ν‖)).mpr hGtp_norm_sum
  have hfib_sum : ∀ n : ℕ,
      Summable (fun ν : {ν : TotPosInvDiff K // trNat K ν = n} ↦ Gtp ν.val) := fun n ↦
    @summable_of_finite_complex _ (finite_totPosInvDiff_fiber K n) _
  have hnat_sum : Summable (fun n : ℕ ↦
      ∑' ν : {ν : TotPosInvDiff K // trNat K ν = n}, Gtp ν.val) :=
    Summable.of_norm_bounded (((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hsig_norm).2)
      fun n ↦ norm_tsum_le_tsum_norm (hfib_sum n).norm
  have hfib_val : ∀ n : ℕ,
      (∑' ν : {ν : TotPosInvDiff K // trNat K ν = n}, Gtp ν.val) =
        if n = 0 then 0 else c n * cexp (2 * π * Complex.I * (τ : ℂ)) ^ n := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte]
      have : IsEmpty {ν : TotPosInvDiff K // trNat K ν = 0} :=
        ⟨fun ν ↦ by linarith [trNat_pos K ν.val, ν.property]⟩
      exact tsum_empty
    · rw [ite_eq_right fun h ↦ (hn h).elim]
      let ft : Fintype {ν : TotPosInvDiff K // trNat K ν = n} :=
        @Fintype.ofFinite _ (finite_totPosInvDiff_fiber K n)
      have hcongr : (∑' ν : {ν : TotPosInvDiff K // trNat K ν = n}, Gtp ν.val) =
          ∑' ν : {ν : TotPosInvDiff K // trNat K ν = n},
            (qTerm K I m ν.val : ℂ) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ n :=
        tsum_congr fun ν ↦ by dsimp only [Gtp]; rw [ν.property]
      rw [hcongr, tsum_mul_right, @tsum_fintype_complex _ ft]
      dsimp only [c, cRat]
      rw [ite_eq_right fun h ↦ (hn h).elim, @tsum_fintype_rat _ ft, Rat.cast_sum]
  have hL1_nat : HasSum (fun n : ℕ ↦
      if n = 0 then 0 else c n * cexp (2 * π * Complex.I * (τ : ℂ)) ^ n) L1 := by
    rw [show (fun n : ℕ ↦ if n = 0 then 0 else c n * cexp (2 * π * Complex.I * (τ : ℂ)) ^ n) =
        (fun n : ℕ ↦ ∑' ν : {ν : TotPosInvDiff K // trNat K ν = n}, Gtp ν.val) from
      funext fun n ↦ (hfib_val n).symm, hL1_tp, ← eFib.tsum_eq Gtp,
      hsig_norm.of_norm.tsum_sigma' hfib_sum]
    exact hnat_sum.hasSum
  have hL0_nat : HasSum (fun n : ℕ ↦
      if n = 0 then c 0 * cexp (2 * π * Complex.I * (τ : ℂ)) ^ 0 else 0) L0 := by
    rw [← show c 0 * cexp (2 * π * Complex.I * (τ : ℂ)) ^ 0 = L0 by rw [pow_zero, mul_one, hL0_eq]]
    exact hasSum_ite_eq 0 _
  have hHasSum : HasSum (fun n : ℕ ↦ c n * cexp (2 * π * Complex.I * (τ : ℂ)) ^ n) (L0 + L1) :=
    (hL0_nat.add hL1_nat).congr_fun fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
  refine ⟨by rwa [hHasSum.tsum_eq], ?_⟩
  rw [hHasSum.tsum_eq, ← hL_split]; exact hlim_all

/-- **Klingen–Siegel theorem for totally real fields of degree `[K : ℚ] ≥ 2`** (Klingen 1962,
*Math. Ann.* 145, 265–272, Satz 1; Siegel 1969, *Nachr. Akad. Wiss. Göttingen* no. 10, 87–102;
Neukirch, *Algebraic Number Theory*, Ch. VII, §9, Theorem 9.9): proved unconditionally under
standard Lean axioms by passing the normalized ideal-class sum of Hilbert Eisenstein series to the
limit `s → 0⁺` and applying the rational constant-term criterion for level-one modular forms. -/
theorem exists_rat_pos_dedekindZeta_two_mul_of_two_le_finrank
    (hd : 2 ≤ Module.finrank ℚ K) {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : ℚ, 0 < q ∧
      NumberField.dedekindZeta K (2 * (m : ℂ)) =
        (q : ℂ) * (π : ℂ) ^ (2 * m * Module.finrank ℚ K) /
          (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ) := by
  classical
  have hrep : ∀ g : ClassGroup (𝓞 K),
      ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ClassGroup.mk K J = g⁻¹ := fun g ↦ by
    obtain ⟨𝔞, h𝔞⟩ := ClassGroup.mk0_surjective (R := 𝓞 K) g⁻¹
    exact ⟨FractionalIdeal.mk0 K 𝔞, by rw [ClassGroup.mk_mk0, h𝔞]⟩
  choose I hI using hrep
  let dK : ℕ := Module.finrank ℚ K
  let α : ℂ := ((2 * π * Complex.I) ^ (2 * m) / ((2 * m - 1).factorial : ℂ)) ^ dK *
    ((Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ)⁻¹
  have hα_ne : α ≠ 0 := alpha_ne_zero K m
  obtain ⟨c, hc0, hcrat, hτ⟩ := tendsto_sum_heckeEisensteinSeries_qSeries K hd hm I hI
  let F : ℍ → ℂ := fun τ ↦ ∑' n : ℕ, c n * cexp (2 * π * Complex.I * (τ : ℂ)) ^ n
  let k : ℕ := 2 * m * dK
  have hk_pos : 1 ≤ k :=
    le_trans (by omega : 1 ≤ 2 * m) (Nat.le_mul_of_pos_right _ (by omega))
  have hslash : ∀ γ : SL(2, ℤ), (F ∣[(k : ℤ)] γ) = F := fun γ ↦ by
    ext τ
    let H : ℝ → ℍ → ℂ := fun s τ' ↦
      α⁻¹ * ∑ g : ClassGroup (𝓞 K),
        (((FractionalIdeal.absNorm (I g : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ (2 * m) : ℝ) : ℂ) *
          heckeEisensteinSeries K (I g) m s τ'
    have hH_slash : ∀ s : ℝ, (H s ∣[(k : ℤ)] γ) τ = H s τ := fun s ↦ by
      rw [ModularForm.SL_slash_apply]; dsimp only [H]; rw [mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [mul_assoc]; congr 1
      have hs_eq := congr_fun (heckeEisensteinSeries_slash K (I g) m s γ) τ
      rw [ModularForm.SL_slash_apply] at hs_eq; exact_mod_cast hs_eq
    have h1 : Tendsto (fun s : ℝ ↦ (H s ∣[(k : ℤ)] γ) τ) (𝓝[>] (0 : ℝ))
        (𝓝 ((F ∣[(k : ℤ)] γ) τ)) := by
      simp_rw [ModularForm.SL_slash_apply]; exact (hτ (γ • τ)).2.mul_const _
    have h2 : Tendsto (fun s : ℝ ↦ (H s ∣[(k : ℤ)] γ) τ) (𝓝[>] (0 : ℝ)) (𝓝 (F τ)) := by
      simp_rw [hH_slash]; exact (hτ τ).2
    exact tendsto_nhds_unique h1 h2
  let f : ModularForm 𝒮ℒ (k : ℤ) := modularFormOfQSeries (k : ℤ) F c (fun τ ↦ (hτ τ).1) hslash
  obtain ⟨q₀, hq₀⟩ := exists_rat_qExpansion_coeff_zero hk_pos f fun n hn ↦ by
    rw [qExpansion_modularFormOfQSeries_coeff]; exact hcrat n hn
  rw [qExpansion_modularFormOfQSeries_coeff, hc0] at hq₀
  let r₀ : ℚ := ((-1 : ℚ) ^ m * (2 : ℚ) ^ (2 * m) / ((2 * m - 1).factorial : ℚ)) ^ dK
  have hζ_eq : NumberField.dedekindZeta K (2 * (m : ℂ)) =
      ((q₀ * r₀ : ℚ) : ℂ) * (π : ℂ) ^ (2 * m * dK) /
        (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ) := by
    calc
      NumberField.dedekindZeta K (2 * (m : ℂ))
          = α * (α⁻¹ * NumberField.dedekindZeta K (2 * (m : ℂ))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
      _ = (r₀ : ℂ) * (π : ℂ) ^ (2 * m * dK) /
            (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ) * (q₀ : ℂ) := by
            rw [hq₀]; dsimp only [α, r₀, dK]; rw [alpha_eq_rat_mul K m]
      _ = ((q₀ * r₀ : ℚ) : ℂ) * (π : ℂ) ^ (2 * m * dK) /
            (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ) := by push_cast; ring
  have hq_pos : 0 < q₀ * r₀ := by
    have h2m : (1 : ℝ) < 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
    have hζ_pos : 0 < (NumberField.dedekindZeta K (2 * (m : ℂ))).re := by
      simpa using (dedekindZeta_real_pos K h2m).1
    have hD_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
    have hre_eq : (NumberField.dedekindZeta K (2 * (m : ℂ))).re =
        ((q₀ * r₀ : ℚ) : ℝ) * (π ^ (2 * m * dK) /
          Real.sqrt ((NumberField.discr K).natAbs : ℝ)) := by
      rw [hζ_eq, ← Complex.ofReal_ratCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_div, Complex.ofReal_re, mul_div_assoc]
    rw [hre_eq] at hζ_pos
    have : 0 < π ^ (2 * m * dK) / Real.sqrt ((NumberField.discr K).natAbs : ℝ) :=
      div_pos (pow_pos Real.pi_pos _) (Real.sqrt_pos.mpr hD_pos)
    exact_mod_cast (by nlinarith : (0 : ℝ) < ((q₀ * r₀ : ℚ) : ℝ))
  exact ⟨q₀ * r₀, hq_pos, hζ_eq⟩

end PaperLib.KlingenSiegel
