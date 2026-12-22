module

public import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Biquadratic
public import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Defs
public import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Regulator
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

import PaperLib.NumberTheory.Multiquadratic.CompositumDiscriminant
import PaperLib.NumberTheory.Multiquadratic.DedekindZeta.DirichletConvolution
import PaperLib.NumberTheory.Multiquadratic.DedekindZeta.Factorization
import PaperLib.NumberTheory.Multiquadratic.DedekindZeta.LocalCounts
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Kuroda's Multiquadratic Class Number Formulas and Herglotz's Biquadratic Specializations

Combining Dirichlet's analytic class number formula for $K$ and for every quadratic subfield
$F \in \mathcal{Q}(K)$ (`TauCeti.Multiquadratic.quadraticSubfields ℚ K`) with the Brauer–Kuroda
Dedekind zeta residue factorization, the subfield-product discriminant formula, the archimedean
signature and imaginary-subfield counts, and the Walsh–Hadamard regulator identities yields
Kuroda's exact integer class number formulas for totally real and totally complex multiquadratic
number fields, together with Herglotz's biquadratic specializations.

## Main declarations

- `dedekindZeta_residue_eq_prod_quadraticSubfields`, `sqrt_abs_discr_eq_prod_quadraticSubfields`,
  `torsionOrder_dvd_of_intermediateField`, `torsionOrder_subfield_eq_two_of_torsionOrder_eq_two`,
  `torsionOrder_eq_two_iff_forall_sq_ne`, `torsionOrder_eq_two_iff_forall_quadraticSubfields`.
- `regulator_mul_classNumber_of_isTotallyReal`, `kuroda_classNumber_of_isTotallyReal`.
- `kuroda_classNumber_of_isTotallyComplex`,
  `kuroda_classNumber_of_isTotallyComplex_of_torsionOrder_eq_two`,
  `kuroda_classNumber_of_isTotallyComplex_of_forall_sq_ne`.
- `herglotz_classNumber_of_isTotallyReal`, `mem_quadraticSubfields_iff_of_adjoin_pair_eq_top`,
  `herglotz_classNumber_biquadratic_of_isTotallyReal`, `herglotz_classNumber_of_isTotallyComplex`,
  `herglotz_classNumber_biquadratic_of_isTotallyComplex`,
  `herglotz_classNumber_of_isTotallyComplex_of_torsionOrder_eq_two`,
  `herglotz_classNumber_of_isTotallyComplex_of_forall_sq_ne`.
-/

public section

open IntermediateField Module NumberField NumberField.InfinitePlace NumberField.Units

namespace TauCeti.Multiquadratic

/-! ### 1. Residue factorization on `quadraticSubfields` and torsion minimalism -/

section ResidueAndTorsionPreliminaries

/-- **`Finset` form of the Brauer–Kuroda Dedekind zeta residue factorization.** -/
theorem dedekindZeta_residue_eq_prod_quadraticSubfields {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    dedekindZeta_residue K = ∏ F ∈ quadraticSubfields ℚ K, dedekindZeta_residue F := by
  rw [dedekindZeta_residue_eq_prod_dedekindZeta_residue hexp,
    ← Finset.prod_coe_sort (quadraticSubfields ℚ K)]
  exact (Fintype.prod_equiv (quadraticSubfieldsEquivSubtype ℚ K) _ _ fun _ ↦ rfl).symm

/-- **Real square-root discriminant factorization** over `quadraticSubfields ℚ K`. -/
theorem sqrt_abs_discr_eq_prod_quadraticSubfields {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    Real.sqrt |(NumberField.discr K : ℝ)| =
      ∏ F ∈ quadraticSubfields ℚ K, Real.sqrt |(NumberField.discr F : ℝ)| := by
  simp_rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [natAbs_discr_eq_prod_quadraticSubfields hexp, Nat.cast_prod,
    Real.sqrt_prod _ fun _ _ ↦ Nat.cast_nonneg _]

/-- The torsion unit order of any intermediate field $F$ of $K / \mathbb{Q}$ divides $w(K)$. -/
theorem torsionOrder_dvd_of_intermediateField {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) : torsionOrder F ∣ torsionOrder K := by
  let f : torsion F →* torsion K :=
    { toFun := fun u ↦ ⟨subfieldUnitHom F u.val, MonoidHom.isOfFinOrder
        (subfieldUnitHom F) u.property⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun u v ↦ Subtype.ext (map_mul _ u.val v.val) }
  exact Subgroup.card_dvd_of_injective f fun _ _ huv ↦
    Subtype.ext <| subfieldUnitHom_injective F (congrArg Subtype.val huv)

/-- If $w(K) = 2$, then every intermediate field $F$ of $K / \mathbb{Q}$ also has $w(F) = 2$. -/
theorem torsionOrder_subfield_eq_two_of_torsionOrder_eq_two {K : Type*} [Field K] [NumberField K]
    (hw : torsionOrder K = 2) (F : IntermediateField ℚ K) : torsionOrder F = 2 :=
  Nat.dvd_antisymm (hw ▸ torsionOrder_dvd_of_intermediateField F)
    (even_iff_two_dvd.mp (even_torsionOrder F))

private lemma torsionOrder_ne_two_of_sq_eq_neg_one {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ^ 2 = -1) : torsionOrder K ≠ 2 := fun hw ↦ by
  have := dvd_torsionOrder_of_isPrimitiveRoot (TauCeti.isPrimitiveRoot_four_of_sq_eq_neg_one hx)
  omega

private lemma torsionOrder_ne_two_of_sq_eq_neg_three {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ^ 2 = -3) : torsionOrder K ≠ 2 := fun hw ↦ by
  have := dvd_torsionOrder_of_isPrimitiveRoot
    (TauCeti.isPrimitiveRoot_one_add_div_two_of_sq_eq_neg_three hx)
  omega

/-- **Characterization of torsion minimalism ($w(K) = 2$) in multiquadratic fields:** $w(K) = 2$
if and only if $K$ contains neither a square root of $-1$ nor a square root of $-3$. -/
theorem torsionOrder_eq_two_iff_forall_sq_ne {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    torsionOrder K = 2 ↔ (∀ x : K, x ^ 2 ≠ -1) ∧ (∀ x : K, x ^ 2 ≠ -3) := by
  refine ⟨fun hw ↦ ⟨fun _ hx ↦ torsionOrder_ne_two_of_sq_eq_neg_one hx hw,
      fun _ hx ↦ torsionOrder_ne_two_of_sq_eq_neg_three hx hw⟩, fun ⟨hno1, hno3⟩ ↦ ?_⟩
  obtain ⟨ζ, hζ⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := K)
  have hmem := torsionOrder_mem_finset hexp
  have hnot4 : ¬ 4 ∣ torsionOrder K := fun ⟨k, hk⟩ ↦ by
    have hμ4 := hζ.pow (torsionOrder_pos K) (a := k) (b := 4) (by rw [hk, mul_comm])
    exact hno1 (ζ ^ k) (hμ4.pow (by norm_num) (a := 2) (b := 2) rfl).eq_neg_one_of_two_right
  have hnot6 : ¬ 6 ∣ torsionOrder K := fun ⟨k, hk⟩ ↦ by
    have hcyc := (hζ.pow (torsionOrder_pos K) (a := k) (b := 6)
      (by rw [hk, mul_comm])).isRoot_cyclotomic (by norm_num)
    rw [Polynomial.IsRoot, Polynomial.cyclotomic_six] at hcyc
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hcyc
    exact hno3 (2 * ζ ^ k - 1) (by linear_combination 4 * hcyc)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h <;> omega

/-- **Subfield characterization of torsion minimalism ($w(K) = 2$):** in a multiquadratic number
field $K / \mathbb{Q}$, $w(K) = 2$ iff $w(F) = 2$ for every $F \in \mathcal{Q}(K)$. -/
theorem torsionOrder_eq_two_iff_forall_quadraticSubfields {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    torsionOrder K = 2 ↔ ∀ F ∈ quadraticSubfields ℚ K, torsionOrder F = 2 := by
  refine ⟨fun hw F _ ↦ torsionOrder_subfield_eq_two_of_torsionOrder_eq_two hw F, fun hall ↦ ?_⟩
  rw [torsionOrder_eq_two_iff_forall_sq_ne hexp]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxQ : x ^ 2 = algebraMap ℚ K (-1 : ℚ) := by simpa using hx
    have hF : ℚ⟮x⟯ ∈ quadraticSubfields ℚ K := (mem_quadraticSubfields_iff _).mpr <|
      TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hxQ
        (not_isSquare_of_neg (by norm_num))
    exact torsionOrder_ne_two_of_sq_eq_neg_one
      (x := (⟨x, mem_adjoin_simple_self ℚ x⟩ : ℚ⟮x⟯)) (Subtype.ext hx) (hall ℚ⟮x⟯ hF)
  · have hxQ : x ^ 2 = algebraMap ℚ K (-3 : ℚ) := by simpa using hx
    have hF : ℚ⟮x⟯ ∈ quadraticSubfields ℚ K := (mem_quadraticSubfields_iff _).mpr <|
      TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hxQ
        (not_isSquare_of_neg (by norm_num))
    exact torsionOrder_ne_two_of_sq_eq_neg_three
      (x := (⟨x, mem_adjoin_simple_self ℚ x⟩ : ℚ⟮x⟯)) (Subtype.ext hx) (hall ℚ⟮x⟯ hF)

end ResidueAndTorsionPreliminaries

/-! ### 2. Kuroda's class number formula for totally real multiquadratic fields
-/

section KurodaTotallyReal

private lemma dedekindZeta_residue_mul_sqrt_of_isTotallyReal (L : Type*) [Field L]
    [NumberField L] [IsTotallyReal L] :
    dedekindZeta_residue L * Real.sqrt |(NumberField.discr L : ℝ)| =
      (2 : ℝ) ^ (finrank ℚ L - 1) * regulator L * (classNumber L : ℝ) := by
  have hsqrt_ne : Real.sqrt |(NumberField.discr L : ℝ)| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero L)))).ne'
  have hpow : (2 : ℝ) ^ finrank ℚ L = (2 : ℝ) ^ (finrank ℚ L - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel Module.finrank_pos]
  rw [dedekindZeta_residue_def, ← IsTotallyReal.finrank L, IsTotallyReal.nrComplexPlaces_eq_zero,
    torsionOrder_eq_two_of_isTotallyReal L, pow_zero, mul_one, Nat.cast_ofNat, hpow]
  field_simp [hsqrt_ne]

/-- **Regulator–class-number product identity for totally real multiquadratic fields:** $R(K) h(K)
= \bigl(\prod_{F \in \mathcal{Q}(K)} R(F)\bigr) \bigl(\prod_{F \in \mathcal{Q}(K)} h(F)\bigr)$. -/
theorem regulator_mul_classNumber_of_isTotallyReal {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyReal K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    regulator K * (classNumber K : ℝ) = (∏ F ∈ quadraticSubfields ℚ K, regulator F) *
        ∏ F ∈ quadraticSubfields ℚ K, (classNumber F : ℝ) := by
  have hK := dedekindZeta_residue_mul_sqrt_of_isTotallyReal K
  rw [dedekindZeta_residue_eq_prod_quadraticSubfields hexp,
    sqrt_abs_discr_eq_prod_quadraticSubfields hexp, ← Finset.prod_mul_distrib] at hK
  have hprod : (∏ F ∈ quadraticSubfields ℚ K,
      dedekindZeta_residue F * Real.sqrt |(NumberField.discr F : ℝ)|) =
      (2 : ℝ) ^ (finrank ℚ K - 1) * (∏ F ∈ quadraticSubfields ℚ K, regulator F) *
        ∏ F ∈ quadraticSubfields ℚ K, (classNumber F : ℝ) := by
    have hterm : ∀ F ∈ quadraticSubfields ℚ K,
        dedekindZeta_residue F * Real.sqrt |(NumberField.discr F : ℝ)| =
          2 * regulator F * (classNumber F : ℝ) := fun F hF ↦ by
      let _ : IsTotallyReal F := IsTotallyReal.of_algebra F K
      simpa [(mem_quadraticSubfields_iff F).mp hF] using
        dedekindZeta_residue_mul_sqrt_of_isTotallyReal F
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, card_quadraticSubfields hexp]
  rw [hprod] at hK
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ (finrank ℚ K - 1) ≠ 0)
    (by linear_combination -hK)

/-- **Kuroda's Class Number Formula for Totally Real Multiquadratic Fields**
: for $[K: \mathbb{Q}] = 2^n$ ($n \ge 1$), $2^{n(2^{n-1} -
1)} h(K) = Q(K) \prod_{F \in \mathcal{Q}(K)} h(F)$. -/
theorem kuroda_classNumber_of_isTotallyReal {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyReal K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : finrank ℚ K = 2 ^ n) :
    2 ^ (n * (2 ^ (n - 1) - 1)) * classNumber K =
      unitIndex K * ∏ F ∈ quadraticSubfields ℚ K, classNumber F := by
  have hrc := regulator_mul_classNumber_of_isTotallyReal hexp
  have hreg := unitIndex_mul_regulator_of_isTotallyReal hexp hn hdeg
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_prod]
  refine mul_right_cancel₀
    (Finset.prod_pos (s := quadraticSubfields ℚ K) fun F _ ↦ regulator_pos F).ne' ?_
  linear_combination (unitIndex K : ℝ) * hrc - (classNumber K : ℝ) * hreg

end KurodaTotallyReal

/-! ### 3. Kuroda's class number formula for imaginary multiquadratic fields
-/

section KurodaTotallyComplex

private lemma dedekindZeta_residue_mul_torsion_mul_sqrt_of_isTotallyComplex (L : Type*) [Field L]
    [NumberField L] [IsTotallyComplex L] :
    dedekindZeta_residue L * (torsionOrder L : ℝ) * Real.sqrt |(NumberField.discr L : ℝ)| =
      (2 * Real.pi) ^ nrComplexPlaces L * regulator L * (classNumber L : ℝ) := by
  have hden_ne : (torsionOrder L : ℝ) * Real.sqrt |(NumberField.discr L : ℝ)| ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (torsionOrder_pos L).ne')
      (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero L)))).ne'
  rw [mul_assoc (dedekindZeta_residue L), dedekindZeta_residue_def,
    IsTotallyComplex.nrRealPlaces_eq_zero, pow_zero, one_mul, div_mul_cancel₀ _ hden_ne]

private lemma complex_regulator_exponent_split {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) + (n - 1) * 2 ^ (n - 2) - n = (2 ^ (n - 1) - 1) + (n - 1) * (2 ^ (n - 2) - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    set m := 2 ^ (n - 2)
    have hm : 1 ≤ m := Nat.one_le_pow (n - 2) 2 (by omega)
    have hnm : n - 1 ≤ (n - 1) * m := Nat.le_mul_of_pos_right (n - 1) hm
    rw [hpow, Nat.mul_sub_left_distrib, mul_one]; omega

/-- **Kuroda's Class Number Formula for Imaginary Multiquadratic Fields, universal
torsion-weighted form** ( (a)): for $[K: \mathbb{Q}] = 2^n$
($n \ge 1$), $2^{(n - 1)(2^{n - 2} - 1)} \bigl(\prod_{F \in \mathcal{Q}_{\mathrm{imag}}(K)}
w(F)\bigr) h(K) = w(K)\, Q(K) \prod_{F \in \mathcal{Q}(K)} h(F)$. -/
theorem kuroda_classNumber_of_isTotallyComplex {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : finrank ℚ K = 2 ^ n) :
    2 ^ ((n - 1) * (2 ^ (n - 2) - 1)) * (∏ F ∈ (quadraticSubfields ℚ K).filter
          (fun F : IntermediateField ℚ K ↦ NumberField.discr F < 0), torsionOrder F) *
        classNumber K =
      torsionOrder K * unitIndex K * ∏ F ∈ quadraticSubfields ℚ K, classNumber F := by
  classical
  set S_neg := (quadraticSubfields ℚ K).filter
    (fun F : IntermediateField ℚ K ↦ NumberField.discr F < 0)
  set S_pos := (quadraticSubfields ℚ K).filter
    (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hr2K : nrComplexPlaces K = 2 ^ (n - 1) := by have := IsTotallyComplex.finrank K; omega
  have hcard_neg : S_neg.card = 2 ^ (n - 1) := by
    have h := two_mul_card_filter_discr_neg_eq_finrank hexp
    change 2 * S_neg.card = finrank ℚ K at h; omega
  have hcard_pos : S_pos.card = 2 ^ (n - 1) - 1 := by
    have h := two_mul_card_filter_discr_pos_add_two_eq_finrank hexp
    change 2 * S_pos.card + 2 = finrank ℚ K at h; omega
  have hcompl : S_neg = (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ ¬ 0 < NumberField.discr F) :=
    Finset.filter_congr fun F _ ↦ by have := NumberField.discr_ne_zero F; omega
  have hsplit_prod : ∀ g : IntermediateField ℚ K → ℝ,
      ∏ F ∈ quadraticSubfields ℚ K, g F = (∏ F ∈ S_pos, g F) * ∏ F ∈ S_neg, g F := fun g ↦ by
    rw [hcompl, ← Finset.prod_filter_mul_prod_filter_not (quadraticSubfields ℚ K)
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)]
  have hpos_prod : (∏ F ∈ S_pos, dedekindZeta_residue F * Real.sqrt |(NumberField.discr F : ℝ)|) =
      (2 : ℝ) ^ (2 ^ (n - 1) - 1) * (∏ F ∈ S_pos, regulator F) *
        ∏ F ∈ S_pos, (classNumber F : ℝ) := by
    have hterm : ∀ F ∈ S_pos, dedekindZeta_residue F * Real.sqrt |(NumberField.discr F : ℝ)| =
        2 * regulator F * (classNumber F : ℝ) := fun F hF ↦ by
      rw [Finset.mem_filter] at hF
      have hF_deg := (mem_quadraticSubfields_iff F).mp hF.1
      let _ : IsTotallyReal F := (discr_pos_iff_isTotallyReal_of_finrank_eq_two hF_deg).mp hF.2
      simpa [hF_deg] using dedekindZeta_residue_mul_sqrt_of_isTotallyReal F
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, hcard_pos]
  have hneg_prod : (∏ F ∈ S_neg,
      dedekindZeta_residue F * (torsionOrder F : ℝ) * Real.sqrt |(NumberField.discr F : ℝ)|) =
      (2 * Real.pi) ^ (2 ^ (n - 1)) * (∏ F ∈ S_neg, regulator F) *
        ∏ F ∈ S_neg, (classNumber F : ℝ) := by
    have hterm : ∀ F ∈ S_neg,
        dedekindZeta_residue F * (torsionOrder F : ℝ) * Real.sqrt |(NumberField.discr F : ℝ)| =
          (2 * Real.pi) * regulator F * (classNumber F : ℝ) := fun F hF ↦ by
      rw [Finset.mem_filter] at hF
      have hF_deg := (mem_quadraticSubfields_iff F).mp hF.1
      let _ : IsTotallyComplex F :=
        (discr_neg_iff_isTotallyComplex_of_finrank_eq_two hF_deg).mp hF.2
      simpa [nrComplexPlaces_eq_one_of_finrank_eq_two hF_deg] using
        dedekindZeta_residue_mul_torsion_mul_sqrt_of_isTotallyComplex F
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, hcard_neg]
  have hK := dedekindZeta_residue_mul_torsion_mul_sqrt_of_isTotallyComplex K; rw [hr2K] at hK
  have hcomb : (∏ F ∈ S_neg, (torsionOrder F : ℝ)) *
      (dedekindZeta_residue K * (torsionOrder K : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) =
      (torsionOrder K : ℝ) * (2 : ℝ) ^ (2 ^ (n - 1) - 1) * (2 * Real.pi) ^ (2 ^ (n - 1)) *
        (∏ F ∈ quadraticSubfields ℚ K, regulator F) *
        ∏ F ∈ quadraticSubfields ℚ K, (classNumber F : ℝ) := by
    calc (∏ F ∈ S_neg, (torsionOrder F : ℝ)) *
          (dedekindZeta_residue K * (torsionOrder K : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|)
        = (torsionOrder K : ℝ) *
            ((∏ F ∈ S_pos, dedekindZeta_residue F * Real.sqrt |(NumberField.discr F : ℝ)|) *
             (∏ F ∈ S_neg, dedekindZeta_residue F * (torsionOrder F : ℝ) *
               Real.sqrt |(NumberField.discr F : ℝ)|)) := by
          rw [dedekindZeta_residue_eq_prod_quadraticSubfields hexp,
            sqrt_abs_discr_eq_prod_quadraticSubfields hexp, hsplit_prod, hsplit_prod,
            Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
      _ = (torsionOrder K : ℝ) * (2 : ℝ) ^ (2 ^ (n - 1) - 1) * (2 * Real.pi) ^ (2 ^ (n - 1)) *
            ((∏ F ∈ S_pos, regulator F) * ∏ F ∈ S_neg, regulator F) *
            ((∏ F ∈ S_pos, (classNumber F : ℝ)) * ∏ F ∈ S_neg, (classNumber F : ℝ)) := by
          rw [hpos_prod, hneg_prod]; ring
      _ = _ := by rw [← hsplit_prod, ← hsplit_prod]
  rw [hK] at hcomb
  have hrc : (∏ F ∈ S_neg, (torsionOrder F : ℝ)) * regulator K * (classNumber K : ℝ) =
      (torsionOrder K : ℝ) * (2 : ℝ) ^ (2 ^ (n - 1) - 1) *
        (∏ F ∈ quadraticSubfields ℚ K, regulator F) *
        ∏ F ∈ quadraticSubfields ℚ K, (classNumber F : ℝ) :=
    mul_left_cancel₀ (pow_ne_zero (2 ^ (n - 1)) (mul_pos two_pos Real.pi_pos).ne')
      (by linear_combination hcomb)
  have hreg := unitIndex_mul_regulator_of_isTotallyComplex hexp hn hdeg
  rw [complex_regulator_exponent_split hn, pow_add] at hreg
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_prod]
  refine mul_right_cancel₀ (mul_ne_zero (by positivity : (2 : ℝ) ^ (2 ^ (n - 1) - 1) ≠ 0)
    (Finset.prod_pos (s := quadraticSubfields ℚ K) fun F _ ↦ regulator_pos F).ne') ?_
  linear_combination (unitIndex K : ℝ) * hrc -
    (∏ F ∈ S_neg, (torsionOrder F : ℝ)) * (classNumber K : ℝ) * hreg

/-- **Kuroda's Class Number Formula for Imaginary Multiquadratic Fields, generic torsion-minimal
specialization** ( (b)): if $[K: \mathbb{Q}] = 2^n$ ($n \ge
2$) and $w(K) = 2$, then $2^{(n - 1)(2^{n - 2} - 1) + 2^{n - 1} - 1} h(K) = Q(K) \prod_{F \in
\mathcal{Q}(K)} h(F)$. -/
theorem kuroda_classNumber_of_isTotallyComplex_of_torsionOrder_eq_two {K : Type*} [Field K]
    [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) {n : ℕ} (hn : 2 ≤ n)
    (hdeg : finrank ℚ K = 2 ^ n) (hw : torsionOrder K = 2) :
    2 ^ ((n - 1) * (2 ^ (n - 2) - 1) + 2 ^ (n - 1) - 1) * classNumber K =
      unitIndex K * ∏ F ∈ quadraticSubfields ℚ K, classNumber F := by
  classical
  have hmain := kuroda_classNumber_of_isTotallyComplex hexp (by omega : 1 ≤ n) hdeg
  set S_neg := (quadraticSubfields ℚ K).filter
    (fun F : IntermediateField ℚ K ↦ NumberField.discr F < 0)
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  have hcard_neg : S_neg.card = 2 ^ (n - 1) := by
    have h := two_mul_card_filter_discr_neg_eq_finrank hexp
    change 2 * S_neg.card = finrank ℚ K at h; omega
  have hprod_w : (∏ F ∈ S_neg, torsionOrder F) = 2 ^ (2 ^ (n - 1)) := by
    rw [Finset.prod_congr rfl fun F _ ↦ torsionOrder_subfield_eq_two_of_torsionOrder_eq_two hw F,
      Finset.prod_const, hcard_neg]
  have hexp_eq : (n - 1) * (2 ^ (n - 2) - 1) + 2 ^ (n - 1) =
      ((n - 1) * (2 ^ (n - 2) - 1) + 2 ^ (n - 1) - 1) + 1 := by
    have := Nat.one_le_pow (n - 1) 2 (by omega); omega
  change 2 ^ ((n - 1) * (2 ^ (n - 2) - 1)) * (∏ F ∈ S_neg, torsionOrder F) * classNumber K = _
    at hmain
  rw [hprod_w, hw, ← pow_add, hexp_eq, pow_succ'] at hmain
  exact Nat.eq_of_mul_eq_mul_left two_pos (by linear_combination hmain)

/-- **Radical-free form of Kuroda's torsion-minimal imaginary class number formula**
( (b)) when $i \notin K$ and $\sqrt{-3} \notin K$. -/
theorem kuroda_classNumber_of_isTotallyComplex_of_forall_sq_ne {K : Type*} [Field K]
    [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) {n : ℕ} (hn : 2 ≤ n)
    (hdeg : finrank ℚ K = 2 ^ n) (hno1 : ∀ x : K, x ^ 2 ≠ -1) (hno3 : ∀ x : K, x ^ 2 ≠ -3) :
    2 ^ ((n - 1) * (2 ^ (n - 2) - 1) + 2 ^ (n - 1) - 1) * classNumber K =
      unitIndex K * ∏ F ∈ quadraticSubfields ℚ K, classNumber F :=
  kuroda_classNumber_of_isTotallyComplex_of_torsionOrder_eq_two hexp hn hdeg
    ((torsionOrder_eq_two_iff_forall_sq_ne hexp).mpr ⟨hno1, hno3⟩)

end KurodaTotallyComplex

/-! ### 4. Herglotz's biquadratic class number formulas
( (a)–(b)) -/

section HerglotzBiquadratic

/-- **Herglotz's class number formula for totally real biquadratic fields**
( (a)): $4\, h(K) = Q(K) \prod_{F \in \mathcal{Q}(K)} h(F)$. -/
theorem herglotz_classNumber_of_isTotallyReal {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyReal K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (hdeg : finrank ℚ K = 4) :
    4 * classNumber K = unitIndex K * ∏ F ∈ quadraticSubfields ℚ K, classNumber F :=
  kuroda_classNumber_of_isTotallyReal hexp (n := 2) (by omega) (by rw [hdeg]; norm_num)

/-- **Explicit three-subfield classification of `quadraticSubfields ℚ K` for a biquadratic radical
presentation** $K = \mathbb{Q}(x, y)$ with $x^2 = a$, $y^2 = b$, and $a, b, a b$ non-squares. -/
theorem mem_quadraticSubfields_iff_of_adjoin_pair_eq_top {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {a b : ℚ} {x y : K}
    (hx : x ^ 2 = algebraMap ℚ K a) (hy : y ^ 2 = algebraMap ℚ K b)
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) (htop : ℚ⟮x, y⟯ = ⊤) :
    finrank ℚ K = 4 ∧ Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 ∧
      (∀ F, F ∈ quadraticSubfields ℚ K ↔ F = ℚ⟮x⟯ ∨ F = ℚ⟮y⟯ ∨ F = ℚ⟮x * y⟯) ∧
      ℚ⟮x⟯ ≠ ℚ⟮y⟯ ∧ ℚ⟮x⟯ ≠ ℚ⟮x * y⟯ ∧ ℚ⟮y⟯ ≠ ℚ⟮x * y⟯ := by
  classical
  set d : Fin 2 → ℚ := ![a, b]; set root : Fin 2 → K := ![x, y]
  have hroot : ∀ i, root i ^ 2 = algebraMap ℚ K (d i) := fun i ↦ by fin_cases i <;> assumption
  have hindep : ∀ S : Finset (Fin 2), S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i) := fun S hS ↦ by
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · rw [show S = {0, 1} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_pair (by decide)]
      exact hab
    · rw [show S = {0} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_singleton]; exact ha
    · rw [show S = {1} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_singleton]; exact hb
    · obtain ⟨i, hi⟩ := hS; fin_cases i <;> contradiction
  have hrange : Set.range root = ({x, y} : Set K) := by
    ext z; simp only [Set.mem_range, Fin.exists_fin_two, root, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have htop_range : adjoin ℚ (Set.range root) = ⊤ := hrange ▸ htop
  let eTop := (IntermediateField.equivOfEq htop_range).trans IntermediateField.topEquiv
  have hdeg : finrank ℚ K = 4 := by
    rw [← LinearEquiv.finrank_eq eTop.toLinearEquiv, finrank_adjoin_range hroot hindep,
      Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  have hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 := by
    rw [← Monoid.exponent_eq_of_mulEquiv (AlgEquiv.autCongr eTop)]
    exact aut_exponent_dvd_two hroot
  have hxy : (x * y) ^ 2 = algebraMap ℚ K (a * b) := by rw [mul_pow, hx, hy, map_mul]
  have hx_mem : ℚ⟮x⟯ ∈ quadraticSubfields ℚ K := (mem_quadraticSubfields_iff _).mpr
    (TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hx ha)
  have hy_mem : ℚ⟮y⟯ ∈ quadraticSubfields ℚ K := (mem_quadraticSubfields_iff _).mpr
    (TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hy hb)
  have hxy_mem : ℚ⟮x * y⟯ ∈ quadraticSubfields ℚ K := (mem_quadraticSubfields_iff _).mpr
    (TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hxy hab)
  have hmem_iff : ∀ F, F ∈ quadraticSubfields ℚ K ↔ F = ℚ⟮x⟯ ∨ F = ℚ⟮y⟯ ∨ F = ℚ⟮x * y⟯ := fun F ↦ by
    refine ⟨fun hF ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
    obtain ⟨S, hS, hFS⟩ := exists_finset_of_finrank_two_of_adjoin_eq_top hroot hindep htop_range
      F ((mem_quadraticSubfields_iff F).mp hF)
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · right; right; rwa [show S = {0, 1} by ext i; fin_cases i <;> simp [h0, h1],
        Finset.prod_pair (by decide)] at hFS
    · left; rwa [show S = {0} by ext i; fin_cases i <;> simp [h0, h1],
        Finset.prod_singleton] at hFS
    · right; left; rwa [show S = {1} by ext i; fin_cases i <;> simp [h0, h1],
        Finset.prod_singleton] at hFS
    · obtain ⟨i, hi⟩ := hS; fin_cases i <;> contradiction
  have hset_eq : quadraticSubfields ℚ K = {ℚ⟮x⟯, ℚ⟮y⟯, ℚ⟮x * y⟯} := by ext F; simp [hmem_iff]
  have hcard3 : ({ℚ⟮x⟯, ℚ⟮y⟯, ℚ⟮x * y⟯} : Finset (IntermediateField ℚ K)).card = 3 := by
    rw [← hset_eq, card_quadraticSubfields hexp, hdeg]
  refine ⟨hdeg, hexp, hmem_iff, fun h12 ↦ ?_, fun h13 ↦ ?_, fun h23 ↦ ?_⟩
  · rw [h12, Finset.insert_eq_of_mem (by simp)] at hcard3
    have := Finset.card_le_two (a := ℚ⟮y⟯) (b := ℚ⟮x * y⟯); omega
  · rw [h13, show ({ℚ⟮x * y⟯, ℚ⟮y⟯, ℚ⟮x * y⟯} : Finset _) = {ℚ⟮y⟯, ℚ⟮x * y⟯} by
      ext z; simp [or_comm]] at hcard3
    have := Finset.card_le_two (a := ℚ⟮y⟯) (b := ℚ⟮x * y⟯); omega
  · rw [h23, show ({ℚ⟮x⟯, ℚ⟮x * y⟯, ℚ⟮x * y⟯} : Finset _) = {ℚ⟮x⟯, ℚ⟮x * y⟯} by
      ext z; simp] at hcard3
    have := Finset.card_le_two (a := ℚ⟮x⟯) (b := ℚ⟮x * y⟯); omega

/-- **Herglotz's totally real biquadratic class number formula in explicit three-subfield form**
( (a)): $Q(K) \in \{1, 2, 4\}$ and $4\, h(K) = Q(K)\,
h(\mathbb{Q}(x))\, h(\mathbb{Q}(y))\, h(\mathbb{Q}(x y))$. -/
theorem herglotz_classNumber_biquadratic_of_isTotallyReal {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyReal K] {a b : ℚ} {x y : K}
    (hx : x ^ 2 = algebraMap ℚ K a) (hy : y ^ 2 = algebraMap ℚ K b)
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) (htop : ℚ⟮x, y⟯ = ⊤) :
    unitIndex K ∈ ({1, 2, 4} : Finset ℕ) ∧ 4 * classNumber K =
        unitIndex K * (classNumber ℚ⟮x⟯ * classNumber ℚ⟮y⟯ * classNumber ℚ⟮x * y⟯) := by
  classical
  obtain ⟨hdeg, hexp, hmem_iff, h12, h13, h23⟩ :=
    mem_quadraticSubfields_iff_of_adjoin_pair_eq_top hx hy ha hb hab htop
  have hset : quadraticSubfields ℚ K = {ℚ⟮x⟯, ℚ⟮y⟯, ℚ⟮x * y⟯} := by ext F; simp [hmem_iff]
  refine ⟨unitIndex_mem_finset_of_isTotallyReal_of_finrank_eq_four hexp hdeg, ?_⟩
  have hmain := herglotz_classNumber_of_isTotallyReal hexp hdeg
  rw [hset, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
    Finset.prod_singleton] at hmain
  exact hmain.trans (by ring)

/-- **Herglotz's class number formula for imaginary biquadratic fields**
( (b)). -/
theorem herglotz_classNumber_of_isTotallyComplex {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (hdeg : finrank ℚ K = 4) :
    (∏ F ∈ (quadraticSubfields ℚ K).filter
        (fun F : IntermediateField ℚ K ↦ NumberField.discr F < 0), torsionOrder F) *
      classNumber K =
      torsionOrder K * unitIndex K * ∏ F ∈ quadraticSubfields ℚ K, classNumber F := by
  simpa using kuroda_classNumber_of_isTotallyComplex hexp (n := 2) (by omega)
    (by rw [hdeg]; norm_num)

/-- **Herglotz's imaginary biquadratic class number formula in ordered three-subfield form**
( (b)): for $K = \mathbb{Q}(x, y)$ with $x^2 = a > 0$ and $y^2
= b < 0$, $Q(K) \in \{1, 2\}$ and $w(\mathbb{Q}(y))\, w(\mathbb{Q}(x y))\, h(K) = w(K)\, Q(K)\,
h(\mathbb{Q}(x))\, h(\mathbb{Q}(y))\, h(\mathbb{Q}(x y))$. -/
theorem herglotz_classNumber_biquadratic_of_isTotallyComplex {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {a b : ℚ} {x y : K}
    (hx : x ^ 2 = algebraMap ℚ K a) (hy : y ^ 2 = algebraMap ℚ K b)
    (ha_pos : 0 < a) (hb_neg : b < 0) (ha : ¬ IsSquare a) (htop : ℚ⟮x, y⟯ = ⊤) :
    unitIndex K ∈ ({1, 2} : Finset ℕ) ∧ torsionOrder ℚ⟮y⟯ * torsionOrder ℚ⟮x * y⟯ * classNumber K =
        torsionOrder K * unitIndex K *
          (classNumber ℚ⟮x⟯ * classNumber ℚ⟮y⟯ * classNumber ℚ⟮x * y⟯) := by
  let _ : DecidableEq (IntermediateField ℚ K) := Classical.decEq _
  have hb := not_isSquare_of_neg hb_neg
  have hab_neg := mul_neg_of_pos_of_neg ha_pos hb_neg
  have hab := not_isSquare_of_neg hab_neg
  obtain ⟨hdeg, hexp, hmem_iff, h12, h13, h23⟩ :=
    mem_quadraticSubfields_iff_of_adjoin_pair_eq_top hx hy ha hb hab htop
  have hset : quadraticSubfields ℚ K = {ℚ⟮x⟯, ℚ⟮y⟯, ℚ⟮x * y⟯} := by ext F; simp [hmem_iff]
  have hxy : (x * y) ^ 2 = algebraMap ℚ K (a * b) := by rw [mul_pow, hx, hy, map_mul]
  have his_comp : ∀ {z : K} {r : ℚ}, z ^ 2 = algebraMap ℚ K r → r < 0 → IsTotallyComplex ℚ⟮z⟯ :=
    fun {z r} hz hr ↦ NumberField.isTotallyComplex_of_sq_ratCast_of_neg
      (x := (⟨z, mem_adjoin_simple_self ℚ z⟩ : ℚ⟮z⟯)) (r := r)
      (Subtype.ext (by rw [IntermediateField.coe_pow, hz]; simp)) hr
  have hy_comp : IsTotallyComplex ℚ⟮y⟯ := his_comp hy hb_neg
  have hxy_comp : IsTotallyComplex ℚ⟮x * y⟯ := his_comp hxy hab_neg
  let _ : IsTotallyComplex K := isTotallyComplex_of_algebra ℚ⟮y⟯ K
  have hd2_neg := (discr_neg_iff_isTotallyComplex_of_finrank_eq_two
    ((mem_quadraticSubfields_iff ℚ⟮y⟯).mp ((hmem_iff ℚ⟮y⟯).mpr (.inr (.inl rfl))))).mpr hy_comp
  have hd3_neg := (discr_neg_iff_isTotallyComplex_of_finrank_eq_two
    ((mem_quadraticSubfields_iff ℚ⟮x * y⟯).mp ((hmem_iff ℚ⟮x * y⟯).mpr (.inr (.inr rfl))))).mpr
    hxy_comp
  have hd1_pos : 0 < NumberField.discr ℚ⟮x⟯ := by
    have hpos_card := two_mul_card_filter_discr_pos_add_two_eq_finrank hexp; rw [hdeg] at hpos_card
    obtain ⟨F, hF⟩ := Finset.card_pos.mp (by omega : 0 < ((quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)).card)
    rw [Finset.mem_filter, hmem_iff] at hF; rcases hF.1 with rfl | rfl | rfl <;> omega
  have hfilter : (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ NumberField.discr F < 0) = {ℚ⟮y⟯, ℚ⟮x * y⟯} := by
    ext F; simp only [Finset.mem_filter, hmem_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hmem, hneg⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · rcases hmem with rfl | rfl | rfl; · omega
      exacts [.inl rfl, .inr rfl]
    · rcases hmem with rfl | rfl; exacts [⟨.inr (.inl rfl), hd2_neg⟩, ⟨.inr (.inr rfl), hd3_neg⟩]
  refine ⟨unitIndex_mem_finset_of_isTotallyComplex_of_finrank_eq_four hexp hdeg, ?_⟩
  have hmain := herglotz_classNumber_of_isTotallyComplex hexp hdeg
  rw [hfilter, Finset.prod_pair h23, hset, Finset.prod_insert (by simp [h12, h13]),
    Finset.prod_insert (by simp [h23]), Finset.prod_singleton] at hmain
  exact hmain.trans (by ring)

/-- **Herglotz's torsion-minimal imaginary biquadratic class number formula**
( (b)): $2\, h(K) = Q(K) \prod_{F \in \mathcal{Q}(K)} h(F)$
when $w(K) = 2$. -/
theorem herglotz_classNumber_of_isTotallyComplex_of_torsionOrder_eq_two {K : Type*} [Field K]
    [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : finrank ℚ K = 4) (hw : torsionOrder K = 2) :
    2 * classNumber K = unitIndex K * ∏ F ∈ quadraticSubfields ℚ K, classNumber F :=
  kuroda_classNumber_of_isTotallyComplex_of_torsionOrder_eq_two hexp (n := 2) (by omega)
    (by rw [hdeg]; norm_num) hw

/-- **Radical-free form of Herglotz's torsion-minimal imaginary biquadratic class number formula**
( (b)): when $i \notin K$ and $\sqrt{-3} \notin K$, $2\, h(K)
= Q(K) \prod_{F \in \mathcal{Q}(K)} h(F)$. -/
theorem herglotz_classNumber_of_isTotallyComplex_of_forall_sq_ne {K : Type*} [Field K]
    [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) (hdeg : finrank ℚ K = 4)
    (hno1 : ∀ x : K, x ^ 2 ≠ -1) (hno3 : ∀ x : K, x ^ 2 ≠ -3) :
    2 * classNumber K = unitIndex K * ∏ F ∈ quadraticSubfields ℚ K, classNumber F :=
  herglotz_classNumber_of_isTotallyComplex_of_torsionOrder_eq_two hexp hdeg
    ((torsionOrder_eq_two_iff_forall_sq_ne hexp).mpr ⟨hno1, hno3⟩)

end HerglotzBiquadratic

end TauCeti.Multiquadratic

end
