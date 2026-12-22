module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Analysis.Fourier.WienerNorm
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Cyclic Fourier Uniformity and Four-Term Arithmetic Progressions in `ZMod N`

This module develops normalized Fourier uniformity for subsets of the cyclic group `ZMod N`, the
counting function for four-term arithmetic progressions `(x, x + d, x + 2 * d, x + 3 * d)` in
`ZMod N`, and Ruzsa's problem on polynomial density lower bounds for four-term arithmetic
progressions in Fourier-uniform cyclic subsets:

1. **Normalized subset Fourier transform and `c`-uniformity (`ZMod.IsCyclicFourierUniform`)**:
   evaluation of `AddChar.fourierTransform` on `(A : Set (ZMod N)).indicator 1` along the
   Pontryagin self-duality isomorphism `ZMod.stdAddCharEquiv N`, monotonicity, empty/full-set base
   cases, complement and translation invariance, the Parseval variance bound
   `((#A : ℝ) / N) * (1 - (#A : ℝ) / N) ≤ (N - 1) * c ^ 2`, and the resulting `(N : ℝ)⁻¹ ≤ c`
   uniformity floor for nonempty proper subsets.
2. **Cyclic four-term progression count (`ZMod.ap4Count`)**: cardinality of
   `{(x, d) ∈ ZMod N × ZMod N | x, x + d, x + 2 * d, x + 3 * d ∈ A}`, its indicator-sum
   representation, subset monotonicity, translation invariance, and sharp trivial bounds
   `#A ≤ ap4Count A ≤ #A ^ 2 ≤ N ^ 2`.
3. **Ruzsa's uniform four-term progression problem (`ZMod.RuzsaUniformAP4ProblemAt`,
   `ZMod.RuzsaUniformAP4Problem`)**: the canonical `Prop` predicate at exponent `K : ℕ` together
   with exponent monotonicity, equivalence with the asymptotic `∃ N₀, ∀ N ≥ N₀` formulation via
   the Parseval uniformity floor, open-interval `Set.Ioo 0 1` reduction, and the existential
   formulation `∃ K : ℕ, RuzsaUniformAP4ProblemAt K` (including Ruzsa's `K = 1000` specialization;
   see I. Z. Ruzsa, Problem 3.2 in E. S. Croot and V. F. Lev, *Open problems in additive
   combinatorics*, CRM Proc. Lecture Notes 43, Amer. Math. Soc., 2007, pp. 207–233, and
   W. T. Gowers, *A uniform set with fewer than expected arithmetic progressions of length 4*,
   Acta Math. Hungar. 161 (2020), 756–765).
4. **Concrete witnesses and sharpness**: exact evaluations for `{0, 1} ⊆ ZMod 3` (saturating
   `(N : ℝ)⁻¹ ≤ c`, Parseval's bound, and `#A ≤ ap4Count A`) and `{0, 2} ⊆ ZMod 4` (witnessing
   `(1 / 2)`-uniformity, failure of `(1 / 4)`-uniformity, and saturation of
   `ap4Count A ≤ #A ^ 2`).

## Main declarations

* `ZMod.IsCyclicFourierUniform`, `ZMod.fourierTransform_indicator_zero`,
  `ZMod.fourierTransform_indicator_stdAddCharEquiv_apply`,
  `ZMod.density_mul_one_sub_le_card_sub_one_mul_sq`,
  `ZMod.inv_card_le_of_isCyclicFourierUniform`: cyclic subset Fourier uniformity and Parseval
  bounds.
* `ZMod.ap4Count`, `ZMod.ap4Count_cast_real`, `ZMod.card_le_ap4Count`,
  `ZMod.ap4Count_le_card_sq`, `ZMod.ap4Count_le_sq`, `ZMod.ap4Count_vadd`,
  `ZMod.ap4Count_image_add_right`: cyclic four-term progression counts, bounds, and translation
  invariance.
* `ZMod.RuzsaUniformAP4ProblemAt`, `ZMod.RuzsaUniformAP4ProblemAt.mono`,
  `ZMod.ruzsaUniformAP4ProblemAt_iff_eventually`, `ZMod.ruzsaUniformAP4ProblemAt_iff_Ioo`,
  `ZMod.RuzsaUniformAP4Problem`, `ZMod.ruzsaUniformAP4Problem_of_at_thousand`: Ruzsa's uniform
  four-term progression problem and equivalent formulations.
* `ZMod.isCyclicFourierUniform_pair_zmod_three`,
  `ZMod.not_isCyclicFourierUniform_pair_zmod_three`, `ZMod.ap4Count_pair_zmod_three`,
  `ZMod.isCyclicFourierUniform_even_zmod_four`,
  `ZMod.not_isCyclicFourierUniform_even_zmod_four`, `ZMod.ap4Count_even_zmod_four`: concrete
  saturation and separation witnesses.
-/

public section

open Finset
open scoped BigOperators Pointwise ZMod

namespace ZMod

/-! ### 1. Normalized Cyclic Subset Fourier Transform and `c`-Uniformity -/

section Uniformity

variable {N : ℕ} [NeZero N]

/-- A subset `A : Finset (ZMod N)` is cyclic Fourier `c`-uniform if every non-zero frequency
`r : ZMod N` has normalized subset Fourier coefficient at most `c` in norm. -/
def IsCyclicFourierUniform (A : Finset (ZMod N)) (c : ℝ) : Prop :=
  ∀ r : ZMod N, r ≠ 0 →
    ‖AddChar.fourierTransform ((A : Set (ZMod N)).indicator 1) (stdAddCharEquiv N r)‖ ≤ c

theorem isCyclicFourierUniform_def (A : Finset (ZMod N)) (c : ℝ) :
    IsCyclicFourierUniform A c =
      (∀ r : ZMod N, r ≠ 0 →
        ‖AddChar.fourierTransform ((A : Set (ZMod N)).indicator 1) (stdAddCharEquiv N r)‖ ≤ c) :=
  by rfl

theorem isCyclicFourierUniform_iff (A : Finset (ZMod N)) (c : ℝ) :
    IsCyclicFourierUniform A c ↔
      ∀ r : ZMod N, r ≠ 0 →
        ‖AddChar.fourierTransform ((A : Set (ZMod N)).indicator 1) (stdAddCharEquiv N r)‖ ≤ c :=
  by rfl

/-- Pointwise formula for the normalized Fourier transform of `(A : Set (ZMod N)).indicator 1` at
frequency `r : ZMod N` under `ZMod.stdAddCharEquiv N`. -/
theorem fourierTransform_indicator_stdAddCharEquiv_apply (A : Finset (ZMod N)) (r : ZMod N) :
    AddChar.fourierTransform ((A : Set (ZMod N)).indicator 1) (stdAddCharEquiv N r) =
      (N : ℂ)⁻¹ * ∑ x ∈ A, stdAddChar (-(x * r)) := by
  rw [AddChar.fourierTransform_apply_eq_inv_card_mul_dft, ZMod.card, ← dft_eq_addCharDft,
    dft_apply]
  congr 1
  have hfun : (fun x : ZMod N ↦
      stdAddChar (-(x * r)) • ((A : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) x) =
      (A : Set (ZMod N)).indicator (fun x : ZMod N ↦ stdAddChar (-(x * r))) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hfun, ← Finset.sum_indicator_subset _ (Finset.subset_univ A)]

/-- At the trivial character `0`, the normalized Fourier transform of
`(A : Set (ZMod N)).indicator 1` equals the subset density `(#A : ℂ) / (N : ℂ)`. -/
theorem fourierTransform_indicator_zero (A : Finset (ZMod N)) :
    AddChar.fourierTransform ((A : Set (ZMod N)).indicator 1) 0 = (#A : ℂ) / (N : ℂ) := by
  rw [← map_zero (stdAddCharEquiv N), fourierTransform_indicator_stdAddCharEquiv_apply,
    div_eq_inv_mul]
  congr 1
  simp

/-- Monotonicity of `ZMod.IsCyclicFourierUniform` in the threshold `c`. -/
theorem IsCyclicFourierUniform.mono {A : Finset (ZMod N)} {c₁ c₂ : ℝ}
    (h : IsCyclicFourierUniform A c₁) (hc : c₁ ≤ c₂) : IsCyclicFourierUniform A c₂ :=
  fun r hr ↦ (h r hr).trans hc

/-- The empty subset of `ZMod N` is `c`-uniform for every `c ≥ 0`. -/
theorem isCyclicFourierUniform_empty {c : ℝ} (hc : 0 ≤ c) :
    IsCyclicFourierUniform (∅ : Finset (ZMod N)) c := by
  intro r _
  simpa [AddChar.fourierTransform_zero] using hc

/-- The full group `Finset.univ : Finset (ZMod N)` is `c`-uniform for every `c ≥ 0`. -/
theorem isCyclicFourierUniform_univ {c : ℝ} (hc : 0 ≤ c) :
    IsCyclicFourierUniform (Finset.univ : Finset (ZMod N)) c := by
  intro r hr
  have hchar : stdAddCharEquiv N r ≠ 0 :=
    (map_ne_zero_iff (stdAddCharEquiv N) (stdAddCharEquiv N).injective).mpr hr
  have hind : ((Finset.univ : Finset (ZMod N)) : Set (ZMod N)).indicator (1 : ZMod N → ℂ) =
      fun _ ↦ (1 : ℂ) := by ext x; simp
  classical
  rw [hind, AddChar.fourierTransform_const 1 (stdAddCharEquiv N r),
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hchar, norm_zero]
  exact hc

/-- When `1 < N`, any uniformity bound `c` for `A : Finset (ZMod N)` satisfies `0 ≤ c`. -/
theorem IsCyclicFourierUniform.nonneg_of_one_lt {A : Finset (ZMod N)} {c : ℝ}
    (hN : 1 < N) (h : IsCyclicFourierUniform A c) : 0 ≤ c := by
  have : Fact (1 < N) := ⟨hN⟩
  exact (norm_nonneg _).trans (h 1 one_ne_zero)

/-- Complement invariance of `ZMod.IsCyclicFourierUniform`. -/
theorem isCyclicFourierUniform_compl_iff (A : Finset (ZMod N)) (c : ℝ) :
    IsCyclicFourierUniform Aᶜ c ↔ IsCyclicFourierUniform A c := by
  have hnorm : ∀ r : ZMod N, r ≠ 0 →
      ‖AddChar.fourierTransform (((Aᶜ : Finset (ZMod N)) : Set (ZMod N)).indicator 1)
          (stdAddCharEquiv N r)‖ =
        ‖AddChar.fourierTransform ((A : Set (ZMod N)).indicator 1) (stdAddCharEquiv N r)‖ := by
    intro r hr
    have hchar : stdAddCharEquiv N r ≠ 0 :=
      (map_ne_zero_iff (stdAddCharEquiv N) (stdAddCharEquiv N).injective).mpr hr
    have hind : ((Aᶜ : Finset (ZMod N)) : Set (ZMod N)).indicator (1 : ZMod N → ℂ) =
        (fun _ ↦ (1 : ℂ)) - (A : Set (ZMod N)).indicator 1 := by
      ext x; by_cases hx : x ∈ A <;> simp [hx]
    classical
    rw [hind, AddChar.fourierTransform_sub, Pi.sub_apply,
      AddChar.fourierTransform_const 1 (stdAddCharEquiv N r),
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hchar, zero_sub, norm_neg]
  exact ⟨fun h r hr ↦ hnorm r hr ▸ h r hr, fun h r hr ↦ (hnorm r hr).symm ▸ h r hr⟩

/-- Right-translation invariance of `ZMod.IsCyclicFourierUniform`. -/
theorem isCyclicFourierUniform_image_add_right (A : Finset (ZMod N)) (t : ZMod N) (c : ℝ) :
    IsCyclicFourierUniform (A.image (· + t)) c ↔ IsCyclicFourierUniform A c := by
  have hnorm : ∀ r : ZMod N,
      ‖AddChar.fourierTransform (((A.image (· + t)) : Set (ZMod N)).indicator 1)
          (stdAddCharEquiv N r)‖ =
        ‖AddChar.fourierTransform ((A : Set (ZMod N)).indicator 1) (stdAddCharEquiv N r)‖ := by
    intro r
    have hind : ((A.image (· + t)) : Set (ZMod N)).indicator (1 : ZMod N → ℂ) =
        fun x ↦ ((A : Set (ZMod N)).indicator 1) (x - t) := by
      ext x
      have hmem : (x : ZMod N) ∈ (A.image (· + t) : Set (ZMod N)) ↔
          x - t ∈ (A : Set (ZMod N)) := by
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨fun ⟨y, hy, hxy⟩ ↦ by subst hxy; simpa using hy,
          fun hx ↦ ⟨x - t, hx, sub_add_cancel x t⟩⟩
      by_cases hx : x - t ∈ (A : Set (ZMod N))
      · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]; rfl
      · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
    rw [hind, AddChar.fourierTransform_translate, norm_mul, AddChar.norm_apply, one_mul]
  exact ⟨fun h r hr ↦ hnorm r ▸ h r hr, fun h r hr ↦ (hnorm r).symm ▸ h r hr⟩

/-- **Parseval variance inequality for Fourier-uniform cyclic subsets**: if `A : Finset (ZMod N)`
is `c`-uniform of density `δ = #A / N`, then `δ * (1 - δ) ≤ (N - 1) * c ^ 2`. -/
theorem density_mul_one_sub_le_card_sub_one_mul_sq {A : Finset (ZMod N)} {c : ℝ}
    (h : IsCyclicFourierUniform A c) :
    ((#A : ℝ) / (N : ℝ)) * (1 - (#A : ℝ) / (N : ℝ)) ≤ ((N : ℝ) - 1) * c ^ 2 := by
  let f : ZMod N → ℂ := (A : Set (ZMod N)).indicator 1
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum_f : ∑ x : ZMod N, ‖f x‖ ^ 2 = (#A : ℝ) := by
    have hfun : (fun x : ZMod N ↦ ‖f x‖ ^ 2) =
        (A : Set (ZMod N)).indicator (fun _ : ZMod N ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ A <;> simp [f, hx]
    rw [hfun, Finset.sum_indicator_subset _ (Finset.subset_univ A), Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hparseval : ∑ r : ZMod N,
      ‖AddChar.fourierTransform f (stdAddCharEquiv N r)‖ ^ 2 = (#A : ℝ) / (N : ℝ) := by
    have hterm : ∀ r : ZMod N, ‖AddChar.fourierTransform f (stdAddCharEquiv N r)‖ ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * ‖𝓕 f r‖ ^ 2 := fun r ↦ by
      rw [AddChar.fourierTransform_apply_eq_inv_card_mul_dft, ZMod.card, ← dft_eq_addCharDft,
        norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, sum_norm_dft_sq_eq, hsum_f]
    field_simp
  have hzero : ‖AddChar.fourierTransform f (stdAddCharEquiv N 0)‖ ^ 2 =
      ((#A : ℝ) / (N : ℝ)) ^ 2 := by
    rw [map_zero, fourierTransform_indicator_zero, norm_div, Complex.norm_natCast,
      Complex.norm_natCast]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N)), hzero] at hparseval
  have htail : ∑ r ∈ Finset.univ.erase (0 : ZMod N),
      ‖AddChar.fourierTransform f (stdAddCharEquiv N r)‖ ^ 2 ≤ ((N : ℝ) - 1) * c ^ 2 := by
    calc
      ∑ r ∈ Finset.univ.erase (0 : ZMod N),
          ‖AddChar.fourierTransform f (stdAddCharEquiv N r)‖ ^ 2
        ≤ ∑ _r ∈ Finset.univ.erase (0 : ZMod N), c ^ 2 :=
          Finset.sum_le_sum fun r hr ↦
            pow_le_pow_left₀ (norm_nonneg _) (h r (Finset.ne_of_mem_erase hr)) 2
      _ = ((N : ℝ) - 1) * c ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, ZMod.card, Nat.cast_sub NeZero.one_le, Nat.cast_one]
  linarith [show ((#A : ℝ) / (N : ℝ)) * (1 - (#A : ℝ) / (N : ℝ)) =
    (#A : ℝ) / (N : ℝ) - ((#A : ℝ) / (N : ℝ)) ^ 2 by ring]

/-- **Uniformity floor for nonempty proper subsets**: every nonempty proper subset
`A : Finset (ZMod N)` that is `c`-uniform satisfies `(N : ℝ)⁻¹ ≤ c`. -/
theorem inv_card_le_of_isCyclicFourierUniform {A : Finset (ZMod N)} {c : ℝ}
    (hne : A.Nonempty) (hproper : A ≠ Finset.univ) (h : IsCyclicFourierUniform A c) :
    (N : ℝ)⁻¹ ≤ c := by
  have hcard_pos : 1 ≤ #A := Finset.card_pos.mpr hne
  have hcard_lt : #A < N := by
    simpa [ZMod.card] using
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ A, hproper⟩)
  have hN_gt : 1 < N := by omega
  have hc_nonneg : 0 ≤ c := h.nonneg_of_one_lt hN_gt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN_gt)
  let δ : ℝ := (#A : ℝ) / (N : ℝ)
  have hδ_lb : (N : ℝ)⁻¹ ≤ δ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_pos) hN_pos.le
  have hδ_ub : δ ≤ 1 - (N : ℝ)⁻¹ := by
    have hle : (#A : ℝ) ≤ (N : ℝ) - 1 := by
      have : #A ≤ N - 1 := by omega
      rw [← Nat.cast_one, ← Nat.cast_sub NeZero.one_le]
      exact_mod_cast this
    calc
      δ ≤ ((N : ℝ) - 1) / (N : ℝ) := div_le_div_of_nonneg_right hle hN_pos.le
      _ = 1 - (N : ℝ)⁻¹ := by field_simp
  have hquad : ((N : ℝ) - 1) * ((N : ℝ)⁻¹) ^ 2 ≤ δ * (1 - δ) := by
    have hprod : 0 ≤ (δ - (N : ℝ)⁻¹) * (1 - (N : ℝ)⁻¹ - δ) :=
      mul_nonneg (sub_nonneg.mpr hδ_lb) (sub_nonneg.mpr hδ_ub)
    have hid : (N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) = ((N : ℝ) - 1) * ((N : ℝ)⁻¹) ^ 2 := by
      field_simp
    linarith [show δ * (1 - δ) - (N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) =
      (δ - (N : ℝ)⁻¹) * (1 - (N : ℝ)⁻¹ - δ) by ring]
  have hsq : ((N : ℝ)⁻¹) ^ 2 ≤ c ^ 2 :=
    le_of_mul_le_mul_left (hquad.trans (density_mul_one_sub_le_card_sub_one_mul_sq h)) hN1_pos
  nlinarith [inv_nonneg.mpr hN_pos.le]

end Uniformity

/-! ### 2. Cyclic Four-Term Arithmetic Progression Count (`ZMod.ap4Count`) -/

section AP4Count

variable {N : ℕ} [NeZero N]

/-- Number of ordered pairs `(x, d) ∈ ZMod N × ZMod N` (including `d = 0`) such that the four-term
arithmetic progression `(x, x + d, x + 2 * d, x + 3 * d)` lies in `A`. -/
def ap4Count (A : Finset (ZMod N)) : ℕ :=
  #((Finset.univ : Finset (ZMod N × ZMod N)).filter fun p ↦
    p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.1 + 3 * p.2 ∈ A)

theorem ap4Count_def (A : Finset (ZMod N)) :
    ap4Count A =
      #((Finset.univ : Finset (ZMod N × ZMod N)).filter fun p ↦
        p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.1 + 3 * p.2 ∈ A) :=
  by rfl

/-- Real indicator-sum representation of `ZMod.ap4Count`. -/
theorem ap4Count_cast_real (A : Finset (ZMod N)) :
    (ap4Count A : ℝ) =
      ∑ x : ZMod N, ∑ d : ZMod N,
        (A : Set (ZMod N)).indicator (1 : ZMod N → ℝ) x *
          (A : Set (ZMod N)).indicator 1 (x + d) *
          (A : Set (ZMod N)).indicator 1 (x + 2 * d) *
          (A : Set (ZMod N)).indicator 1 (x + 3 * d) := by
  rw [ap4Count_def, Finset.card_filter, Nat.cast_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.1 + p.2 ∈ A <;>
    by_cases h3 : p.1 + 2 * p.2 ∈ A <;> by_cases h4 : p.1 + 3 * p.2 ∈ A <;>
    simp [h1, h2, h3, h4]

@[simp, grind =]
theorem ap4Count_empty : ap4Count (∅ : Finset (ZMod N)) = 0 := by
  simp [ap4Count_def]

@[simp, grind =]
theorem ap4Count_univ : ap4Count (Finset.univ : Finset (ZMod N)) = N ^ 2 := by
  simp [ap4Count_def, ZMod.card, sq]

/-- Subset monotonicity of `ZMod.ap4Count`. -/
theorem ap4Count_mono {A B : Finset (ZMod N)} (hAB : A ⊆ B) :
    ap4Count A ≤ ap4Count B := by
  refine Finset.card_le_card fun p hp ↦ ?_
  have hp' := (Finset.mem_filter.mp hp).2
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hAB hp'.1, hAB hp'.2.1, hAB hp'.2.2.1, hAB hp'.2.2.2⟩

/-- Trivial progressions `(x, 0)` yield `#A ≤ ap4Count A`. -/
theorem card_le_ap4Count (A : Finset (ZMod N)) : #A ≤ ap4Count A := by
  refine Finset.card_le_card_of_injOn (fun x : ZMod N ↦ (x, (0 : ZMod N)))
    (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
  have hx' : x ∈ A := Finset.mem_coe.mp hx
  simpa [ap4Count_def] using hx'

/-- Every four-term progression `(x, d)` is uniquely determined by its first two terms
`(x, x + d) ∈ A ×ˢ A`, yielding `ap4Count A ≤ #A ^ 2`. -/
theorem ap4Count_le_card_sq (A : Finset (ZMod N)) : ap4Count A ≤ #A ^ 2 := by
  rw [ap4Count_def, sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p : ZMod N × ZMod N ↦ (p.1, p.1 + p.2))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
  · have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp'.1, hp'.2.1⟩)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (add_left_cancel (h1 ▸ h2))

/-- Absolute upper bound `ap4Count A ≤ N ^ 2`. -/
theorem ap4Count_le_sq (A : Finset (ZMod N)) : ap4Count A ≤ N ^ 2 :=
  (ap4Count_mono (subset_univ A)).trans_eq ap4Count_univ

@[simp]
theorem ap4Count_singleton (a : ZMod N) : ap4Count ({a} : Finset (ZMod N)) = 1 :=
  le_antisymm (by simpa using ap4Count_le_card_sq ({a} : Finset (ZMod N)))
    (by simpa using card_le_ap4Count ({a} : Finset (ZMod N)))

/-- Right-translation invariance of `ZMod.ap4Count`. -/
theorem ap4Count_image_add_right (A : Finset (ZMod N)) (t : ZMod N) :
    ap4Count (A.image (· + t)) = ap4Count A := by
  rw [ap4Count_def, ap4Count_def]
  have hmem : ∀ z : ZMod N, z ∈ A.image (· + t) ↔ z - t ∈ A := fun z ↦
    ⟨fun hz ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; simpa using hy,
      fun hz ↦ Finset.mem_image.mpr ⟨z - t, hz, sub_add_cancel z t⟩⟩
  refine Finset.card_bij (fun p _ ↦ (p.1 - t, p.2)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ⟨(q.1 + t, q.2), ?_, by simp⟩)
  · have hp' := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _).mp hp'.1, ?_, ?_, ?_⟩
    · simpa [sub_add_eq_add_sub] using (hmem _).mp hp'.2.1
    · simpa [sub_add_eq_add_sub] using (hmem _).mp hp'.2.2.1
    · simpa [sub_add_eq_add_sub] using (hmem _).mp hp'.2.2.2
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (sub_left_inj.mp h1) h2
  · have hq' := (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · exact (hmem _).mpr (by simpa using hq'.1)
    · exact (hmem _).mpr (by convert hq'.2.1 using 1; ring)
    · exact (hmem _).mpr (by convert hq'.2.2.1 using 1; ring)
    · exact (hmem _).mpr (by convert hq'.2.2.2 using 1; ring)

/-- Left-translation invariance of `ZMod.ap4Count`. -/
theorem ap4Count_image_add_left (A : Finset (ZMod N)) (t : ZMod N) :
    ap4Count (A.image (t + ·)) = ap4Count A := by
  have heq : A.image (t + ·) = A.image (· + t) :=
    Finset.image_congr fun x _ ↦ add_comm t x
  rw [heq, ap4Count_image_add_right]

/-- Pointwise translation invariance `ap4Count (t +ᵥ A) = ap4Count A`. -/
@[simp]
theorem ap4Count_vadd (t : ZMod N) (A : Finset (ZMod N)) :
    ap4Count (t +ᵥ A) = ap4Count A := by
  rw [← Finset.image_vadd]
  simp_rw [vadd_eq_add]
  exact ap4Count_image_add_left A t

end AP4Count

/-! ### 3. Ruzsa's Uniform Four-Term Progression Problem -/

section RuzsaProblem

/-- **Ruzsa's uniform four-term progression problem at exponent `K`**: for every density threshold
`α ∈ (0, 1]`, there exists a uniformity parameter `c > 0` such that every `c`-uniform subset
`A ⊆ ZMod N` of density at least `α` satisfies `α ^ K * N ^ 2 ≤ ap4Count A`. -/
def RuzsaUniformAP4ProblemAt (K : ℕ) : Prop :=
  ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∃ c > 0, ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
    α ≤ (#A : ℝ) / (N : ℝ) → IsCyclicFourierUniform A c →
      α ^ K * (N : ℝ) ^ 2 ≤ (ap4Count A : ℝ)

theorem ruzsaUniformAP4ProblemAt_def (K : ℕ) :
    RuzsaUniformAP4ProblemAt K =
      (∀ α ∈ Set.Ioc (0 : ℝ) 1, ∃ c > 0, ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
        α ≤ (#A : ℝ) / (N : ℝ) → IsCyclicFourierUniform A c →
          α ^ K * (N : ℝ) ^ 2 ≤ (ap4Count A : ℝ)) :=
  by rfl

theorem ruzsaUniformAP4ProblemAt_iff (K : ℕ) :
    RuzsaUniformAP4ProblemAt K ↔
      ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∃ c > 0, ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
        α ≤ (#A : ℝ) / (N : ℝ) → IsCyclicFourierUniform A c →
          α ^ K * (N : ℝ) ^ 2 ≤ (ap4Count A : ℝ) :=
  by rfl

/-- Increasing the exponent `K` weakens `ZMod.RuzsaUniformAP4ProblemAt K` since `α ∈ (0, 1]`. -/
theorem RuzsaUniformAP4ProblemAt.mono {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    RuzsaUniformAP4ProblemAt K₁ → RuzsaUniformAP4ProblemAt K₂ := by
  intro h α hα
  obtain ⟨c, hc, hbound⟩ := h α hα
  refine ⟨c, hc, fun N _ A hdens hunif ↦ ?_⟩
  have hpow : α ^ K₂ ≤ α ^ K₁ := pow_le_pow_of_le_one hα.1.le hα.2 hK
  exact (mul_le_mul_of_nonneg_right hpow (sq_nonneg (N : ℝ))).trans (hbound N A hdens hunif)

/-- Equivalence between `ZMod.RuzsaUniformAP4ProblemAt K` and the asymptotic `∃ N₀, ∀ N ≥ N₀`
formulation: shrinking `c` below `(N₀ + 1)⁻¹` eliminates all nonempty proper `c`-uniform subsets
for `N < N₀` via `ZMod.inv_card_le_of_isCyclicFourierUniform`. -/
theorem ruzsaUniformAP4ProblemAt_iff_eventually (K : ℕ) :
    RuzsaUniformAP4ProblemAt K ↔
      ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∃ c > 0, ∃ N₀ : ℕ,
        ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ A : Finset (ZMod N),
          α ≤ (#A : ℝ) / (N : ℝ) → IsCyclicFourierUniform A c →
            α ^ K * (N : ℝ) ^ 2 ≤ (ap4Count A : ℝ) := by
  refine ⟨fun h α hα ↦ ?_, fun h α hα ↦ ?_⟩
  · obtain ⟨c, hc, hbound⟩ := h α hα
    exact ⟨c, hc, 0, fun N _ _ A hdens hunif ↦ hbound N A hdens hunif⟩
  · obtain ⟨c₀, hc₀, N₀, hN₀⟩ := h α hα
    let c : ℝ := min c₀ (((N₀ : ℝ) + 1)⁻¹)
    have hc_pos : 0 < c := lt_min hc₀ (inv_pos.mpr (by positivity))
    refine ⟨c, hc_pos, fun N _ A hdens hunif ↦ ?_⟩
    by_cases hN : N₀ ≤ N
    · exact hN₀ N hN A hdens (hunif.mono (min_le_left _ _))
    · by_cases hA : A = Finset.univ
      · subst hA
        rw [ap4Count_univ, Nat.cast_pow]
        have hpow : α ^ K ≤ 1 := pow_le_one₀ hα.1.le hα.2
        exact (mul_le_mul_of_nonneg_right hpow (sq_nonneg (N : ℝ))).trans_eq (one_mul _)
      · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
        have hA_ne : A.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro hempty
          subst hempty
          simp only [Finset.card_empty, Nat.cast_zero, zero_div] at hdens
          linarith [hα.1]
        have hle_inv : (N : ℝ)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ :=
          (inv_card_le_of_isCyclicFourierUniform hA_ne hA hunif).trans (min_le_right _ _)
        have hN_ge : (N₀ : ℝ) + 1 ≤ (N : ℝ) := (inv_le_inv₀ hN_pos (by positivity)).mp hle_inv
        have hN_lt : (N : ℝ) < (N₀ : ℝ) := by exact_mod_cast lt_of_not_ge hN
        linarith

/-- Equivalence restricting `α` in `ZMod.RuzsaUniformAP4ProblemAt K` to the open interval
`Set.Ioo (0 : ℝ) 1`. -/
theorem ruzsaUniformAP4ProblemAt_iff_Ioo (K : ℕ) :
    RuzsaUniformAP4ProblemAt K ↔
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
        α ≤ (#A : ℝ) / (N : ℝ) → IsCyclicFourierUniform A c →
          α ^ K * (N : ℝ) ^ 2 ≤ (ap4Count A : ℝ) := by
  refine ⟨fun h α hα ↦ h α ⟨hα.1, hα.2.le⟩, fun h α hα ↦ ?_⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · refine ⟨1, zero_lt_one, fun N _ A hdens _ ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hcard_ge : N ≤ #A := by
      have : (N : ℝ) ≤ (#A : ℝ) := by simpa using (le_div_iff₀ hN_pos).mp hdens
      exact_mod_cast this
    have hA_univ : A = Finset.univ :=
      Finset.eq_of_subset_of_card_le (subset_univ A) (by simpa [ZMod.card] using hcard_ge)
    subst hA_univ
    simp
  · exact h α ⟨hα.1, hlt⟩

/-- **Ruzsa's uniform four-term progression problem**: there exists a polynomial density exponent
`K : ℕ` for which `ZMod.RuzsaUniformAP4ProblemAt K` holds. -/
def RuzsaUniformAP4Problem : Prop :=
  ∃ K : ℕ, RuzsaUniformAP4ProblemAt K

theorem ruzsaUniformAP4Problem_def :
    RuzsaUniformAP4Problem = ∃ K : ℕ, RuzsaUniformAP4ProblemAt K :=
  by rfl

theorem ruzsaUniformAP4Problem_iff :
    RuzsaUniformAP4Problem ↔ ∃ K : ℕ, RuzsaUniformAP4ProblemAt K :=
  by rfl

/-- Any fixed exponent witness `ZMod.RuzsaUniformAP4ProblemAt K` implies
`ZMod.RuzsaUniformAP4Problem`. -/
theorem RuzsaUniformAP4ProblemAt.ruzsaUniformAP4Problem {K : ℕ}
    (h : RuzsaUniformAP4ProblemAt K) : RuzsaUniformAP4Problem :=
  ⟨K, h⟩

/-- Specialization of `ZMod.RuzsaUniformAP4ProblemAt.ruzsaUniformAP4Problem` at `K = 1000`,
matching Ruzsa's concrete Problem 3.2 formulation. -/
theorem ruzsaUniformAP4Problem_of_at_thousand (h : RuzsaUniformAP4ProblemAt 1000) :
    RuzsaUniformAP4Problem :=
  h.ruzsaUniformAP4Problem

end RuzsaProblem

/-! ### 4. Concrete Witnesses and Sharpness on `ZMod 3` and `ZMod 4` -/

section Witnesses

/-- The two-element subset `{0, 1} ⊆ ZMod 3` is `(1 / 3)`-Fourier-uniform. -/
theorem isCyclicFourierUniform_pair_zmod_three :
    IsCyclicFourierUniform ({0, 1} : Finset (ZMod 3)) (1 / 3) := by
  intro r hr
  rw [fourierTransform_indicator_stdAddCharEquiv_apply]
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  rw [Finset.sum_pair h01, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, norm_mul,
    norm_inv, Complex.norm_natCast]
  have hsum_norm : ‖(1 : ℂ) + stdAddChar (-r)‖ = 1 := by
    have hcube : (stdAddChar (-r)) ^ 3 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      have : 3 • (-r) = (0 : ZMod 3) := by fin_cases r <;> decide
      rw [this, AddChar.map_zero_eq_one]
    have hne1 : stdAddChar (-r) ≠ 1 := by
      intro heq
      rw [← AddChar.map_zero_eq_one (stdAddChar (N := 3))] at heq
      exact hr (neg_eq_zero.mp (injective_stdAddChar heq))
    have hquad : (stdAddChar (-r)) ^ 2 + stdAddChar (-r) + 1 = 0 := by
      have hfac : (stdAddChar (-r) - 1) * ((stdAddChar (-r)) ^ 2 + stdAddChar (-r) + 1) = 0 := by
        linear_combination hcube
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    have hval : (1 : ℂ) + stdAddChar (-r) = -(stdAddChar (-r)) ^ 2 := by
      linear_combination hquad
    rw [hval, norm_neg, norm_pow, AddChar.norm_apply, one_pow]
  rw [hsum_norm]
  norm_num

/-- Sharpness of `(1 / 3)`-uniformity for `{0, 1} ⊆ ZMod 3`: no `c < 1 / 3` suffices. -/
theorem not_isCyclicFourierUniform_pair_zmod_three {c : ℝ} (hc : c < 1 / 3) :
    ¬ IsCyclicFourierUniform ({0, 1} : Finset (ZMod 3)) c := by
  intro h
  have hne : ({0, 1} : Finset (ZMod 3)).Nonempty := by simp
  have hproper : ({0, 1} : Finset (ZMod 3)) ≠ Finset.univ := by decide
  have hle : (3 : ℝ)⁻¹ ≤ c := inv_card_le_of_isCyclicFourierUniform hne hproper h
  linarith

/-- Exact four-term progression count `ap4Count ({0, 1} : Finset (ZMod 3)) = 2`, saturating the
lower bound `#A ≤ ap4Count A`. -/
theorem ap4Count_pair_zmod_three :
    ap4Count ({0, 1} : Finset (ZMod 3)) = 2 := by
  decide

/-- The even subgroup `{0, 2} ⊆ ZMod 4` is `(1 / 2)`-Fourier-uniform. -/
theorem isCyclicFourierUniform_even_zmod_four :
    IsCyclicFourierUniform ({0, 2} : Finset (ZMod 4)) (1 / 2) := by
  intro r _
  rw [fourierTransform_indicator_stdAddCharEquiv_apply]
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  rw [Finset.sum_pair h02, zero_mul, neg_zero, AddChar.map_zero_eq_one, norm_mul, norm_inv,
    Complex.norm_natCast]
  have hbound : ‖(1 : ℂ) + stdAddChar (-(2 * r))‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_one, AddChar.norm_apply]; norm_num)
  linarith

/-- Negative witness on `ZMod 4`: the subgroup `{0, 2}` fails to be `(1 / 4)`-Fourier-uniform
because its `r = 2` Fourier mode has norm `1 / 2`. -/
theorem not_isCyclicFourierUniform_even_zmod_four :
    ¬ IsCyclicFourierUniform ({0, 2} : Finset (ZMod 4)) (1 / 4) := by
  intro h
  have h2 : ‖AddChar.fourierTransform ((({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)).indicator 1)
      (stdAddCharEquiv 4 2)‖ ≤ 1 / 4 := h 2 (by decide)
  rw [fourierTransform_indicator_stdAddCharEquiv_apply] at h2
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have hprod : -((2 : ZMod 4) * 2) = 0 := by decide
  rw [Finset.sum_pair h02, zero_mul, neg_zero, hprod, AddChar.map_zero_eq_one] at h2
  norm_num at h2

/-- Exact four-term progression count `ap4Count ({0, 2} : Finset (ZMod 4)) = 4`, saturating the
upper bound `ap4Count A ≤ #A ^ 2`. -/
theorem ap4Count_even_zmod_four :
    ap4Count ({0, 2} : Finset (ZMod 4)) = 4 := by
  decide

end Witnesses

end ZMod
