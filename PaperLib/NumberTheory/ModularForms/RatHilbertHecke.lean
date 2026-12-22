module

public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import PaperLib.NumberTheory.ModularForms.HilbertCuspForm

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.Langlands.NewformConductorInterop.AtkinLehnerNewform
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Rational Fractional Ideal Generators, Hecke Cosets, and $\Gamma_0(N)$ Fourier Integrals

This module provides four standalone rational arithmetic and modular-form ingredients under
standard Lean axioms:

1. **Positive generators of nonzero fractional ideals of $\mathcal{O}_{\mathbb{Q}}$**
   (`PaperLib.HilbertModular.ratFractionalIdealPosGen` and its uniqueness/unit lemmas).
2. **Bézout factorization of $\mathrm{GL}_2^+(\mathbb{Q})$ over $\mathrm{SL}_2(\mathbb{Z})$**
   (`PaperLib.HilbertModular.gl2_rat_factor_sl2z`): every $h \in \mathrm{GL}_2(\mathbb{Q})$ with
   $\det h > 0$ factors as $\gamma \begin{pmatrix} \alpha & \beta \\ 0 & \delta \end{pmatrix}$
   with $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ and $\alpha, \delta > 0$.
3. **Explicit rational Hilbert Hecke cosets** (`PaperLib.HilbertModular.ratHeckeRep`,
   `PaperLib.HilbertModular.ratHeckeCosetEquiv`): constructs the $p + 1$ explicit coset
   representatives indexed by `Option (Fin p)` and proves bijection onto
   `HilbertModular.HeckeCoset ℚ (Ideal.span {(N)}) 𝔞 v` for every prime $v \nmid (N)$.
4. **Different ideal of $\mathbb{Q}$ and height-$1$ Fourier integral**
   (`PaperLib.HilbertModular.differentIdeal_rat_eq_top`,
   `PaperLib.HilbertModular.gamma0_periodic_one`,
   `PaperLib.HilbertModular.gamma0_fourierIntegral_eq_qExpansion_coeff_one`).

## Main declarations

- `PaperLib.HilbertModular.ratFractionalIdealPosGen`
- `PaperLib.HilbertModular.ratFractionalIdealPosGen_pos`
- `PaperLib.HilbertModular.ratFractionalIdealPosGen_span`
- `PaperLib.HilbertModular.ratFractionalIdealPosGen_eq_of_span`
- `PaperLib.HilbertModular.ratFractionalIdealPosGen_one`
- `PaperLib.HilbertModular.gl2_rat_factor_sl2z`
- `PaperLib.HilbertModular.ratHeckeRep`
- `PaperLib.HilbertModular.ratHeckeRep_none_val`
- `PaperLib.HilbertModular.ratHeckeRep_some_val`
- `PaperLib.HilbertModular.ratHeckeCosetEquiv`
- `PaperLib.HilbertModular.ratHeckeCosetEquiv_apply`
- `PaperLib.HilbertModular.differentIdeal_rat_eq_top`
- `PaperLib.HilbertModular.gamma0_periodic_one`
- `PaperLib.HilbertModular.gamma0_fourierIntegral_eq_qExpansion_coeff_one`

## References

- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005. DOI: `10.1007/b138781`.
- E. Freitag, *Hilbert Modular Forms*, Springer-Verlag, Berlin, 1990.
  DOI: `10.1007/978-3-662-02638-0`.
- T. Miyake, *Modular Forms*, Springer-Verlag, Berlin, 1989. DOI: `10.1007/3-540-29593-3`.
-/

public section

open scoped NumberField nonZeroDivisors MatrixGroups ModularForm

namespace PaperLib.HilbertModular

section PosGenAndFactorization

private lemma rat_ringOfIntegers_coe (r : 𝓞 ℚ) : (r : ℚ) = (Rat.ringOfIntegersEquiv r : ℚ) := by
  have hr : r = (Rat.ringOfIntegersEquiv r : 𝓞 ℚ) :=
    Rat.ringOfIntegersEquiv.injective (map_intCast Rat.ringOfIntegersEquiv _).symm
  conv_lhs => rw [hr]
  exact map_intCast (algebraMap (𝓞 ℚ) ℚ) (Rat.ringOfIntegersEquiv r)

private lemma rat_mem_one_iff (x : ℚ) :
    x ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ ∃ k : ℤ, (k : ℚ) = x := by
  rw [FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨Rat.ringOfIntegersEquiv r, (rat_ringOfIntegers_coe r).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 ℚ), map_intCast (algebraMap (𝓞 ℚ) ℚ) k⟩

private lemma rat_mem_spanSingleton_iff {q x : ℚ} (_hq : q ≠ 0) :
    x ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q ↔ ∃ k : ℤ, (k : ℚ) * q = x := by
  rw [FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨Rat.ringOfIntegersEquiv r, ?_⟩
    rw [Algebra.smul_def] at hr
    rwa [← rat_ringOfIntegers_coe r]
  · rintro ⟨k, hk⟩
    refine ⟨(k : 𝓞 ℚ), ?_⟩
    rw [Algebra.smul_def, map_intCast]
    exact hk

private lemma rat_fractionalIdeal_exists_pos_generator
    (𝔞 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) (h𝔞 : 𝔞 ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞 := by
  let e := Rat.ringOfIntegersEquiv
  let J : Ideal ℤ := 𝔞.num.map e.toRingHom
  obtain ⟨k, hk⟩ := IsPrincipalIdealRing.principal J
  have hnum : 𝔞.num = Ideal.span {e.symm k} := by
    have hmap : 𝔞.num = J.map e.symm.toRingHom := by
      dsimp only [J]
      rw [Ideal.map_map]
      convert (Ideal.map_id 𝔞.num).symm
      ext x; simp
    rw [hmap, hk, Ideal.map_span, Set.image_singleton]; rfl
  let d : ℚ := ((𝔞.den : 𝓞 ℚ) : ℚ)
  have hd_ne : d ≠ 0 := by
    change algebraMap (𝓞 ℚ) ℚ (𝔞.den : 𝓞 ℚ) ≠ 0
    rw [NumberField.RingOfIntegers.coe_ne_zero_iff]
    exact nonZeroDivisors.coe_ne_zero 𝔞.den
  have hspan_den : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d * 𝔞 =
      (𝔞.num : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
    FractionalIdeal.den_mul_self_eq_num' (𝓞 ℚ)⁰ ℚ 𝔞
  let q₀ : ℚ := ((e.symm k : 𝓞 ℚ) : ℚ) / d
  have hspan_num : (𝔞.num : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((e.symm k : 𝓞 ℚ) : ℚ) := by
    rw [hnum, FractionalIdeal.coeIdeal_span_singleton]
  have hspan_q0 : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₀ = 𝔞 := by
    have hmul : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d *
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₀ =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d * 𝔞 := by
      rw [← map_mul, mul_div_cancel₀ _ hd_ne, ← hspan_num, hspan_den]
    exact mul_left_cancel₀ ((FractionalIdeal.spanSingleton_eq_zero_iff).not.mpr hd_ne) hmul
  have hq0_ne : q₀ ≠ 0 := fun h0 ↦ h𝔞 (by rw [h0, map_zero] at hspan_q0; exact hspan_q0.symm)
  rcases lt_or_gt_of_ne hq0_ne with hlt | hgt
  · refine ⟨-q₀, neg_pos.mpr hlt, ?_⟩
    have hneg : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (-q₀) =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₀ :=
      FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨-1, by simp⟩
    exact hneg.trans hspan_q0
  · exact ⟨q₀, hgt, hspan_q0⟩

private lemma rat_spanSingleton_pos_unique {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₁ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₂) :
    q₁ = q₂ := by
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp h
  have huZ : Rat.ringOfIntegersEquiv (u : 𝓞 ℚ) = 1 ∨
      Rat.ringOfIntegersEquiv (u : 𝓞 ℚ) = -1 := by
    have hunit : IsUnit (Rat.ringOfIntegersEquiv (u : 𝓞 ℚ)) :=
      (u.isUnit).map Rat.ringOfIntegersEquiv.toRingHom
    exact Int.isUnit_iff.mp hunit
  have hmul : ((u : 𝓞 ℚ) : ℚ) * q₁ = q₂ := by
    have hu' : (u : 𝓞 ℚ) • q₁ = q₂ := hu
    simpa [Algebra.smul_def] using hu'
  rcases huZ with h1 | hm1
  · have hu1 : ((u : 𝓞 ℚ) : ℚ) = 1 := by rw [rat_ringOfIntegers_coe, h1]; simp
    simpa [hu1] using hmul
  · have hum1 : ((u : 𝓞 ℚ) : ℚ) = -1 := by rw [rat_ringOfIntegers_coe, hm1]; simp
    rw [hum1, neg_one_mul] at hmul
    linarith

/-- The unique positive rational generator $q_{\mathfrak{a}} \in \mathbb{Q}_{>0}$ of a nonzero
fractional ideal $\mathfrak{a}$ of $\mathcal{O}_{\mathbb{Q}}$. -/
noncomputable def ratFractionalIdealPosGen
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) : ℚ :=
  (rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property).choose

/-- Positivity of `PaperLib.HilbertModular.ratFractionalIdealPosGen`. -/
theorem ratFractionalIdealPosGen_pos (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) :
    0 < ratFractionalIdealPosGen 𝔞 :=
  (rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property).choose_spec.1

/-- Generating identity for `PaperLib.HilbertModular.ratFractionalIdealPosGen`. -/
theorem ratFractionalIdealPosGen_span (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) :
    FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (ratFractionalIdealPosGen 𝔞) = 𝔞.val :=
  (rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property).choose_spec.2

/-- Uniqueness characterization of `PaperLib.HilbertModular.ratFractionalIdealPosGen`. -/
theorem ratFractionalIdealPosGen_eq_of_span {𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}}
    {q : ℚ} (hq : 0 < q) (hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞.val) :
    ratFractionalIdealPosGen 𝔞 = q :=
  rat_spanSingleton_pos_unique (ratFractionalIdealPosGen_pos 𝔞) hq
    ((ratFractionalIdealPosGen_span 𝔞).trans hspan.symm)

/-- The positive rational generator of the unit fractional ideal $(1)$ is $1$. -/
theorem ratFractionalIdealPosGen_one :
    ratFractionalIdealPosGen ⟨1, one_ne_zero⟩ = 1 :=
  ratFractionalIdealPosGen_eq_of_span zero_lt_one (by simp)

/-- Every matrix $h \in \mathrm{GL}_2^+(\mathbb{Q})$ factors as
$h = \gamma \begin{pmatrix} \alpha & \beta \\ 0 & \delta \end{pmatrix}$ with
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$ and $\alpha, \delta > 0$. -/
theorem gl2_rat_factor_sl2z (h : GL (Fin 2) ℚ) (hh : 0 < Matrix.det h.val) :
    ∃ (γ : SL(2, ℤ)) (α β δ : ℚ), 0 < α ∧ 0 < δ ∧
      h.val = (Matrix.SpecialLinearGroup.mapGL ℚ γ).val *
        Matrix.of fun i j : Fin 2 ↦
          match i, j with | 0, 0 => α | 0, 1 => β | 1, 0 => 0 | 1, 1 => δ := by
  have hac_ne : h.val 0 0 ≠ 0 ∨ h.val 1 0 ≠ 0 := by
    by_contra h0
    push Not at h0
    have hdet0 : Matrix.det h.val = 0 := by rw [Matrix.det_fin_two, h0.1, h0.2]; ring
    linarith
  let an : ℤ := (h.val 0 0).num
  let ad : ℕ := (h.val 0 0).den
  let cn : ℤ := (h.val 1 0).num
  let cd : ℕ := (h.val 1 0).den
  let D : ℕ := ad * cd
  let u₀ : ℤ := an * (cd : ℤ)
  let w₀ : ℤ := cn * (ad : ℤ)
  have had_ne : (ad : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h.val 0 0).pos.ne'
  have hcd_ne : (cd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h.val 1 0).pos.ne'
  have ha_eq : h.val 0 0 = (u₀ : ℚ) / (D : ℚ) := by
    calc
      h.val 0 0 = (an : ℚ) / (ad : ℚ) := (Rat.num_div_den (h.val 0 0)).symm
      _ = ((an : ℚ) * (cd : ℚ)) / ((ad : ℚ) * (cd : ℚ)) := by field_simp
      _ = (u₀ : ℚ) / (D : ℚ) := by dsimp only [u₀, D]; push_cast; rfl
  have hc_eq : h.val 1 0 = (w₀ : ℚ) / (D : ℚ) := by
    calc
      h.val 1 0 = (cn : ℚ) / (cd : ℚ) := (Rat.num_div_den (h.val 1 0)).symm
      _ = ((cn : ℚ) * (ad : ℚ)) / ((ad : ℚ) * (cd : ℚ)) := by field_simp
      _ = (w₀ : ℚ) / (D : ℚ) := by dsimp only [w₀, D]; push_cast; rfl
  let g : ℕ := Int.gcd u₀ w₀
  have hg_pos : 0 < g := by
    refine Int.gcd_pos_iff.mpr ?_
    rcases hac_ne with ha0 | hc0
    · left; intro hu; apply ha0; rw [ha_eq, hu]; simp
    · right; intro hw; apply hc0; rw [hc_eq, hw]; simp
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left u₀ w₀
  obtain ⟨w, hw⟩ := Int.gcd_dvd_right u₀ w₀
  have hcop : IsCoprime u w := by
    have hg1 : Int.gcd u w = 1 := by
      have hmul : g * Int.gcd u w = g := by
        calc
          g * Int.gcd u w = Int.gcd (g * u) (g * w) := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
          _ = Int.gcd u₀ w₀ := by rw [← hu, ← hw]
          _ = g := rfl
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
    exact Int.isCoprime_iff_gcd_eq_one.mpr hg1
  obtain ⟨y, x', hbez⟩ := hcop
  let x : ℤ := -x'
  have hdetγ₀ : u * y - x * w = 1 := by dsimp only [x]; linarith
  let γ₀ : SL(2, ℤ) :=
    ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => u | 0, 1 => x | 1, 0 => w | 1, 1 => y,
      by rw [Matrix.det_fin_two]; exact hdetγ₀⟩
  let M₀ : Matrix (Fin 2) (Fin 2) ℚ := (Matrix.SpecialLinearGroup.mapGL ℚ γ₀⁻¹).val * h.val
  have hγinv : (Matrix.SpecialLinearGroup.mapGL ℚ γ₀⁻¹).val =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (y : ℚ) | 0, 1 => (-x : ℚ) | 1, 0 => (-w : ℚ) | 1, 1 => (u : ℚ) := by
    have hZ : (γ₀⁻¹).val =
        Matrix.of fun i j : Fin 2 ↦
          match i, j with | 0, 0 => y | 0, 1 => -x | 1, 0 => -w | 1, 1 => u := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [γ₀]
    ext i j
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    change (Int.castRingHom ℚ) ((γ₀⁻¹).val i j) = _
    rw [hZ]
    fin_cases i <;> fin_cases j <;> simp
  have hM0_10 : M₀ 1 0 = 0 := by
    rw [show M₀ = (Matrix.SpecialLinearGroup.mapGL ℚ γ₀⁻¹).val * h.val from rfl,
      hγinv, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply]
    have hu' : (u₀ : ℚ) = (g : ℚ) * (u : ℚ) := by exact_mod_cast hu
    have hw' : (w₀ : ℚ) = (g : ℚ) * (w : ℚ) := by exact_mod_cast hw
    rw [ha_eq, hc_eq, hu', hw']; ring
  have hM0_det : Matrix.det M₀ = Matrix.det h.val := by
    dsimp only [M₀]
    rw [Matrix.det_mul, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    have h1 : ((Int.castRingHom ℚ).mapMatrix (γ₀⁻¹).val).det = 1 := by
      rw [← RingHom.map_det, (γ₀⁻¹).det_coe, map_one]
    change ((Int.castRingHom ℚ).mapMatrix (γ₀⁻¹).val).det * Matrix.det h.val = Matrix.det h.val
    rw [h1, one_mul]
  have hprod_pos : 0 < M₀ 0 0 * M₀ 1 1 := by
    have hdet : Matrix.det M₀ = M₀ 0 0 * M₀ 1 1 := by
      rw [Matrix.det_fin_two, hM0_10, mul_zero, sub_zero]
    linarith
  have h00_ne : M₀ 0 0 ≠ 0 := left_ne_zero_of_mul hprod_pos.ne'
  rcases lt_or_gt_of_ne h00_ne with hneg | hpos
  · have h11_neg : M₀ 1 1 < 0 := by nlinarith
    refine ⟨-γ₀, -M₀ 0 0, -M₀ 0 1, -M₀ 1 1, neg_pos.mpr hneg, neg_pos.mpr h11_neg, ?_⟩
    have hfactor : h.val = (Matrix.SpecialLinearGroup.mapGL ℚ γ₀).val * M₀ := by
      dsimp only [M₀]
      rw [← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.one_mul]
    rw [hfactor]
    have hneg_gl : (Matrix.SpecialLinearGroup.mapGL ℚ (-γ₀)).val =
        -(Matrix.SpecialLinearGroup.mapGL ℚ γ₀).val := by
      ext i j; simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [hneg_gl, Matrix.neg_mul, ← Matrix.mul_neg]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [hM0_10]
  · have h11_pos : 0 < M₀ 1 1 := by nlinarith
    refine ⟨γ₀, M₀ 0 0, M₀ 0 1, M₀ 1 1, hpos, h11_pos, ?_⟩
    have hfactor : h.val = (Matrix.SpecialLinearGroup.mapGL ℚ γ₀).val * M₀ := by
      dsimp only [M₀]
      rw [← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.one_mul]
    rw [hfactor]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [hM0_10]

end PosGenAndFactorization

section RatHeckeCosets

private lemma gl_inv_val_eq {g : GL (Fin 2) ℚ} {B : Matrix (Fin 2) (Fin 2) ℚ}
    (hB : B * g.val = 1) : (g⁻¹).val = B := by
  calc
    (g⁻¹).val = 1 * (g⁻¹).val := (Matrix.one_mul _).symm
    _ = (B * g.val) * (g⁻¹).val := by rw [hB]
    _ = B * (g.val * (g⁻¹).val) := Matrix.mul_assoc _ _ _
    _ = B * 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    _ = B := Matrix.mul_one _

/-- Explicit $p + 1$ rational Hilbert Hecke coset representatives indexed by
`Option (Fin (Ideal.absNorm v.asIdeal))`: `none` gives $\mathrm{diag}(p, p^{-1})$ and `some j`
gives $\begin{pmatrix} 1 & j / (p q_{\mathfrak{a}}) \\ 0 & 1 \end{pmatrix}$. -/
noncomputable def ratHeckeRep {N : ℕ} (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Option (Fin (Ideal.absNorm v.asIdeal)) →
      _root_.HilbertModular.HeckeMatrix ℚ (Ideal.span {(N : 𝓞 ℚ)}) 𝔞 v
  | none =>
      let p : ℚ := Ideal.absNorm v.asIdeal
      have hp : p ≠ 0 := Nat.cast_ne_zero.mpr
        (NumberTheory.ArtinNewformInterop.ratHeightOne_absNorm_prime v).ne_zero
      let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => p | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => p⁻¹
      { toGL := Matrix.GeneralLinearGroup.mkOfDetNeZero M (by
          rw [Matrix.det_fin_two]; simp [M, mul_inv_cancel₀ hp])
        det_pos := fun σ ↦ by
          have hdet : Matrix.det M = 1 := by rw [Matrix.det_fin_two]; simp [M, mul_inv_cancel₀ hp]
          change 0 < σ (Matrix.det M); rw [hdet, map_one]; exact zero_lt_one
        entry00_mem := (rat_mem_one_iff p).mpr ⟨Ideal.absNorm v.asIdeal, by simp [p]⟩
        entry01_mem := FractionalIdeal.zero_mem _
        entry10_mem := FractionalIdeal.zero_mem _
        entry11_mem := by
          have hv_span : (v.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
              FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ p := by
            rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
              FractionalIdeal.coeIdeal_span_singleton]; simp [p]
          change p⁻¹ ∈ _
          rw [hv_span, ← map_inv₀]
          exact FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ p⁻¹
        spanSingleton_det_eq := by
          have hdet : Matrix.det M = 1 := by rw [Matrix.det_fin_two]; simp [M, mul_inv_cancel₀ hp]
          change FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det M) = 1
          rw [hdet, map_one] }
  | some j =>
      let p : ℚ := Ideal.absNorm v.asIdeal
      let q : ℚ := ratFractionalIdealPosGen 𝔞
      let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j' : Fin 2 ↦
        match i, j' with | 0, 0 => 1 | 0, 1 => (j.val : ℚ) / (p * q) | 1, 0 => 0 | 1, 1 => 1
      { toGL := Matrix.GeneralLinearGroup.mkOfDetNeZero M (by
          rw [Matrix.det_fin_two]; simp [M])
        det_pos := fun σ ↦ by
          have hdet : Matrix.det M = 1 := by rw [Matrix.det_fin_two]; simp [M]
          change 0 < σ (Matrix.det M); rw [hdet, map_one]; exact zero_lt_one
        entry00_mem := FractionalIdeal.one_mem_one _
        entry01_mem := by
          have hp : p ≠ 0 := Nat.cast_ne_zero.mpr
            (NumberTheory.ArtinNewformInterop.ratHeightOne_absNorm_prime v).ne_zero
          have hv_span : (v.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
              FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ p := by
            rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
              FractionalIdeal.coeIdeal_span_singleton]; simp [p]
          change (j.val : ℚ) / (p * q) ∈ _
          rw [hv_span, ← ratFractionalIdealPosGen_span 𝔞, ← map_mul, ← map_inv₀,
            rat_mem_spanSingleton_iff
              (inv_ne_zero (mul_ne_zero hp (ratFractionalIdealPosGen_pos 𝔞).ne'))]
          exact ⟨j.val, by simp [q, div_eq_mul_inv]⟩
        entry10_mem := FractionalIdeal.zero_mem _
        entry11_mem := by
          have hp : p ≠ 0 := Nat.cast_ne_zero.mpr
            (NumberTheory.ArtinNewformInterop.ratHeightOne_absNorm_prime v).ne_zero
          have hv_span : (v.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
              FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ p := by
            rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
              FractionalIdeal.coeIdeal_span_singleton]; simp [p]
          change (1 : ℚ) ∈ _
          rw [hv_span, ← map_inv₀, rat_mem_spanSingleton_iff (inv_ne_zero hp)]
          exact ⟨Ideal.absNorm v.asIdeal, by
            change p * p⁻¹ = 1; exact mul_inv_cancel₀ hp⟩
        spanSingleton_det_eq := by
          have hdet : Matrix.det M = 1 := by rw [Matrix.det_fin_two]; simp [M]
          change FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det M) = 1
          rw [hdet, map_one] }

/-- Explicit matrix entries of `PaperLib.HilbertModular.ratHeckeRep 𝔞 v none`. -/
theorem ratHeckeRep_none_val {N : ℕ} (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    (ratHeckeRep (N := N) 𝔞 v none).toGL.val =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (Ideal.absNorm v.asIdeal : ℚ)
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => (Ideal.absNorm v.asIdeal : ℚ)⁻¹ := by
  rfl

/-- Explicit matrix entries of `PaperLib.HilbertModular.ratHeckeRep 𝔞 v (some j)`. -/
theorem ratHeckeRep_some_val {N : ℕ} (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (j : Fin (Ideal.absNorm v.asIdeal)) :
    (ratHeckeRep (N := N) 𝔞 v (some j)).toGL.val =
      Matrix.of fun i j' : Fin 2 ↦
        match i, j' with
        | 0, 0 => 1
        | 0, 1 => (j.val : ℚ) / ((Ideal.absNorm v.asIdeal : ℚ) * ratFractionalIdealPosGen 𝔞)
        | 1, 0 => 0
        | 1, 1 => 1 := by
  rfl

private lemma ratHeckeCoset_bijective {N : ℕ} [NeZero N]
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hvn : ¬ v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)}) :
    Function.Bijective (fun o : Option (Fin (Ideal.absNorm v.asIdeal)) ↦
      _root_.HilbertModular.HeckeCoset.mk (ratHeckeRep (N := N) 𝔞 v o)) := by
  let pN : ℕ := Ideal.absNorm v.asIdeal
  have hp : pN.Prime := NumberTheory.ArtinNewformInterop.ratHeightOne_absNorm_prime v
  have : Fact pN.Prime := ⟨hp⟩
  have hpQ : (pN : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpN_cop : Nat.Coprime pN N := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    hvn ((NumberTheory.ArtinNewformInterop.ratHeightOne_dvd_span_iff v N).mpr hdvd)
  let q : ℚ := ratFractionalIdealPosGen 𝔞
  have hq_pos : 0 < q := ratFractionalIdealPosGen_pos 𝔞
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hv_span : (v.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (pN : ℚ) := by
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
      FractionalIdeal.coeIdeal_span_singleton]; simp [pN]
  have hN_span : ((Ideal.span {(N : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (N : ℚ) := by
    rw [FractionalIdeal.coeIdeal_span_singleton]; simp
  have hinv_none : ((ratHeckeRep (N := N) 𝔞 v none).toGL⁻¹).val =
      Matrix.of fun i j' : Fin 2 ↦
        match i, j' with | 0, 0 => (pN : ℚ)⁻¹ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (pN : ℚ) := by
    refine gl_inv_val_eq ?_
    ext i j'; fin_cases i <;> fin_cases j' <;>
      · dsimp only [ratHeckeRep, Matrix.GeneralLinearGroup.mkOfDetNeZero, pN]
        have hgen_ne : (Rat.HeightOneSpectrum.natGenerator v : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.prime_natGenerator v).ne_zero
        simp [Matrix.mul_apply, Fin.sum_univ_two, hgen_ne]
  have hinv_some : ∀ j : Fin (Ideal.absNorm v.asIdeal),
      ((ratHeckeRep (N := N) 𝔞 v (some j)).toGL⁻¹).val =
      Matrix.of fun i j' : Fin 2 ↦
        match i, j' with
        | 0, 0 => 1 | 0, 1 => -((j.val : ℚ) / ((pN : ℚ) * q)) | 1, 0 => 0 | 1, 1 => 1 := fun j ↦ by
    refine gl_inv_val_eq ?_
    ext i j'; fin_cases i <;> fin_cases j' <;>
      · dsimp only [ratHeckeRep, Matrix.GeneralLinearGroup.mkOfDetNeZero, pN, q]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hrel_iff : ∀ g₁ g₂ : _root_.HilbertModular.HeckeMatrix ℚ (Ideal.span {(N : 𝓞 ℚ)}) 𝔞 v,
      _root_.HilbertModular.HeckeCoset.mk g₁ = _root_.HilbertModular.HeckeCoset.mk g₂ ↔
        let h := g₁.toGL * g₂.toGL⁻¹
        (∃ k : ℤ, (k : ℚ) = h.val 0 0) ∧
        (∃ k : ℤ, (k : ℚ) = q * h.val 0 1) ∧
        (∃ k : ℤ, (k : ℚ) * (N : ℚ) = q⁻¹ * h.val 1 0) ∧
        (∃ k : ℤ, (k : ℚ) = h.val 1 1) := fun g₁ g₂ ↦ by
    have hdet_one : ∀ g : _root_.HilbertModular.HeckeMatrix ℚ (Ideal.span {(N : 𝓞 ℚ)}) 𝔞 v,
        Matrix.det g.toGL.val = 1 := fun g ↦ by
      have hg_pos : 0 < Matrix.det g.toGL.val := by
        have h1 : (0 : ℝ) < ((Matrix.det g.toGL.val : ℚ) : ℝ) := g.det_pos (Rat.castHom ℝ)
        exact_mod_cast h1
      exact rat_spanSingleton_pos_unique hg_pos zero_lt_one (by simpa using g.spanSingleton_det_eq)
    rw [_root_.HilbertModular.HeckeCoset.mk_eq_mk_iff]
    have hdet_h : Matrix.det (g₁.toGL * g₂.toGL⁻¹).val = 1 := by
      have hdet_inv : Matrix.det (g₂.toGL⁻¹).val = 1 := by
        have hmul : Matrix.det g₂.toGL.val * Matrix.det (g₂.toGL⁻¹).val = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
        rw [hdet_one g₂, one_mul] at hmul; exact hmul
      rw [Units.val_mul, Matrix.det_mul, hdet_one g₁, hdet_inv, one_mul]
    rw [hdet_h, map_one, eq_self_iff_true, and_true, rat_mem_one_iff, rat_mem_one_iff,
      ← ratFractionalIdealPosGen_span 𝔞, ← map_inv₀, rat_mem_spanSingleton_iff (inv_ne_zero hq_ne),
      hN_span, ← map_mul,
      rat_mem_spanSingleton_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) hq_ne)]
    refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl))
    · constructor
      · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; field_simp⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; field_simp⟩
    · constructor
      · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; field_simp⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by
          have : (k : ℚ) * (N : ℚ) * q = q * (q⁻¹ * (g₁.toGL * g₂.toGL⁻¹).val 1 0) := by
            rw [hk]; ring
          rw [mul_inv_cancel_left₀ hq_ne] at this
          linarith⟩
  constructor
  · intro o₁ o₂ heq
    rw [hrel_iff] at heq
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some j =>
        obtain ⟨k, hk⟩ := heq.2.2.2
        have h11 : ((ratHeckeRep (N := N) 𝔞 v none).toGL *
            (ratHeckeRep (N := N) 𝔞 v (some j)).toGL⁻¹).val 1 1 = (pN : ℚ)⁻¹ := by
          rw [Units.val_mul, hinv_some j, Matrix.mul_apply, Fin.sum_univ_two]
          dsimp only [ratHeckeRep, Matrix.GeneralLinearGroup.mkOfDetNeZero, pN]
          simp
        rw [h11] at hk
        have h1 : (k : ℤ) * (pN : ℤ) = 1 := by
          have : ((k : ℤ) : ℚ) * (pN : ℚ) = 1 := by rw [hk]; exact inv_mul_cancel₀ hpQ
          exact_mod_cast this
        have hge : 2 ≤ pN := hp.two_le
        have hdiv1 : (pN : ℤ) ∣ 1 := ⟨k, by linarith⟩
        have hle := Int.le_of_dvd zero_lt_one hdiv1
        omega
    | some j₁ =>
      cases o₂ with
      | none =>
        obtain ⟨k, hk⟩ := heq.1
        have h00 : ((ratHeckeRep (N := N) 𝔞 v (some j₁)).toGL *
            (ratHeckeRep (N := N) 𝔞 v none).toGL⁻¹).val 0 0 = (pN : ℚ)⁻¹ := by
          rw [Units.val_mul, hinv_none, Matrix.mul_apply, Fin.sum_univ_two]
          dsimp only [ratHeckeRep, Matrix.GeneralLinearGroup.mkOfDetNeZero, pN]
          simp
        rw [h00] at hk
        have h1 : (k : ℤ) * (pN : ℤ) = 1 := by
          have : ((k : ℤ) : ℚ) * (pN : ℚ) = 1 := by rw [hk]; exact inv_mul_cancel₀ hpQ
          exact_mod_cast this
        have hge : 2 ≤ pN := hp.two_le
        have hdiv1 : (pN : ℤ) ∣ 1 := ⟨k, by linarith⟩
        have hle := Int.le_of_dvd zero_lt_one hdiv1
        omega
      | some j₂ =>
        obtain ⟨k, hk⟩ := heq.2.1
        have h01 : ((ratHeckeRep (N := N) 𝔞 v (some j₁)).toGL *
            (ratHeckeRep (N := N) 𝔞 v (some j₂)).toGL⁻¹).val 0 1 =
            ((j₁.val : ℚ) - (j₂.val : ℚ)) / ((pN : ℚ) * q) := by
          rw [Units.val_mul, hinv_some j₂, Matrix.mul_apply, Fin.sum_univ_two]
          dsimp only [ratHeckeRep, Matrix.GeneralLinearGroup.mkOfDetNeZero, pN, q]
          simp; ring
        rw [h01] at hk
        have hZ : (k : ℤ) * (pN : ℤ) = (j₁.val : ℤ) - (j₂.val : ℤ) := by
          have : ((k : ℤ) : ℚ) * (pN : ℚ) = (j₁.val : ℚ) - (j₂.val : ℚ) := by
            rw [hk]; field_simp
          exact_mod_cast this
        congr 1; apply Fin.ext
        have hj1 := j₁.isLt; have hj2 := j₂.isLt
        have hdiv : (pN : ℤ) ∣ (j₁.val : ℤ) - (j₂.val : ℤ) := ⟨k, by linarith⟩
        have heq_mod : (j₁.val : ℤ) % (pN : ℤ) = (j₂.val : ℤ) % (pN : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
        rw [Int.emod_eq_of_lt (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)] at heq_mod
        omega
  · intro c
    rw [← _root_.HilbertModular.HeckeCoset.mk_rep c]
    let g := c.rep
    have hg_det : Matrix.det g.toGL.val = 1 := by
      have hg_pos : 0 < Matrix.det g.toGL.val := by
        have h1 : (0 : ℝ) < ((Matrix.det g.toGL.val : ℚ) : ℝ) := g.det_pos (Rat.castHom ℝ)
        exact_mod_cast h1
      exact rat_spanSingleton_pos_unique hg_pos zero_lt_one (by simpa using g.spanSingleton_det_eq)
    obtain ⟨α, hα⟩ := (rat_mem_one_iff _).mp g.entry00_mem
    obtain ⟨β, hβ⟩ : ∃ β : ℤ, (β : ℚ) = (pN : ℚ) * q * g.toGL.val 0 1 := by
      have hmem := g.entry01_mem
      rw [hv_span, ← ratFractionalIdealPosGen_span 𝔞, ← map_mul, ← map_inv₀,
        rat_mem_spanSingleton_iff (inv_ne_zero (mul_ne_zero hpQ hq_ne))] at hmem
      obtain ⟨β, hβ⟩ := hmem
      exact ⟨β, by rw [← hβ]; field_simp⟩
    obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : ℤ, (γ₀ : ℚ) * (N : ℚ) = q⁻¹ * g.toGL.val 1 0 := by
      have hmem := g.entry10_mem
      rw [hN_span, ← ratFractionalIdealPosGen_span 𝔞, ← map_mul,
        rat_mem_spanSingleton_iff
          (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) hq_ne)] at hmem
      obtain ⟨γ₀, hγ₀⟩ := hmem
      exact ⟨γ₀, by rw [← hγ₀]; field_simp⟩
    let γ : ℤ := γ₀ * (N : ℤ)
    have hγ : (γ : ℚ) = q⁻¹ * g.toGL.val 1 0 := by dsimp only [γ]; push_cast; exact hγ₀
    obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, (δ : ℚ) = (pN : ℚ) * g.toGL.val 1 1 := by
      have hmem := g.entry11_mem
      rw [hv_span, ← map_inv₀, rat_mem_spanSingleton_iff (inv_ne_zero hpQ)] at hmem
      obtain ⟨δ, hδ⟩ := hmem
      exact ⟨δ, by rw [← hδ]; field_simp⟩
    have hdet_A : α * δ - β * γ = (pN : ℤ) := by
      have hQ : ((α * δ - β * γ : ℤ) : ℚ) = (pN : ℚ) := by
        push_cast; rw [hα, hβ, hγ, hδ]
        have h1 : g.toGL.val 0 0 * g.toGL.val 1 1 - g.toGL.val 0 1 * g.toGL.val 1 0 = 1 := by
          rw [← Matrix.det_fin_two, hg_det]
        calc
          g.toGL.val 0 0 * ((pN : ℚ) * g.toGL.val 1 1) -
              (pN : ℚ) * q * g.toGL.val 0 1 * (q⁻¹ * g.toGL.val 1 0) =
              (pN : ℚ) * (g.toGL.val 0 0 * g.toGL.val 1 1 -
                (q * q⁻¹) * (g.toGL.val 0 1 * g.toGL.val 1 0)) := by ring
          _ = (pN : ℚ) := by rw [mul_inv_cancel₀ hq_ne, one_mul, h1, mul_one]
      exact_mod_cast hQ
    have hshow_some : ∀ j : Fin (Ideal.absNorm v.asIdeal), (pN : ℤ) ∣ (β - α * (j.val : ℤ)) →
        (pN : ℤ) ∣ (δ - γ * (j.val : ℤ)) →
        _root_.HilbertModular.HeckeCoset.mk (ratHeckeRep (N := N) 𝔞 v (some j)) =
          _root_.HilbertModular.HeckeCoset.mk g := fun j hd1 hd2 ↦ by
      symm; rw [hrel_iff]
      obtain ⟨k₁, hk₁⟩ := hd1
      obtain ⟨k₂, hk₂⟩ := hd2
      refine ⟨⟨α, ?_⟩, ⟨k₁, ?_⟩, ⟨γ₀, ?_⟩, ⟨k₂, ?_⟩⟩
      · rw [Units.val_mul, hinv_some j, Matrix.mul_apply, Fin.sum_univ_two]; simp [hα]
      · rw [Units.val_mul, hinv_some j, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.of_apply]
        have hk1Q : ((β : ℚ) - (α : ℚ) * (j.val : ℚ)) = (pN : ℚ) * (k₁ : ℚ) := by
          exact_mod_cast hk₁
        rw [hα] at hk1Q
        have hg01 : g.toGL.val 0 1 = (β : ℚ) / ((pN : ℚ) * q) := by rw [hβ]; field_simp
        rw [hg01]; field_simp; linarith
      · rw [Units.val_mul, hinv_some j, Matrix.mul_apply, Fin.sum_univ_two]; simp [hγ₀]
      · rw [Units.val_mul, hinv_some j, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.of_apply]
        have hk2Q : ((δ : ℚ) - (γ : ℚ) * (j.val : ℚ)) = (pN : ℚ) * (k₂ : ℚ) := by
          exact_mod_cast hk₂
        have hg10 : g.toGL.val 1 0 = q * (γ : ℚ) := by rw [hγ]; field_simp
        have hg11 : g.toGL.val 1 1 = (δ : ℚ) / (pN : ℚ) := by rw [hδ]; field_simp
        rw [hg10, hg11]; field_simp; linarith
    by_cases hαp : (pN : ℤ) ∣ α
    · by_cases hγp : (pN : ℤ) ∣ γ
      · refine ⟨none, ?_⟩
        symm; rw [hrel_iff]
        obtain ⟨α', hα'⟩ := hαp
        have hpγ₀ : (pN : ℤ) ∣ γ₀ := by
          have hcopZ : IsCoprime (pN : ℤ) (N : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by
            simpa [Int.gcd_natCast_natCast] using hpN_cop)
          exact hcopZ.dvd_of_dvd_mul_right hγp
        obtain ⟨γ₁, hγ₁⟩ := hpγ₀
        refine ⟨⟨α', ?_⟩, ⟨β, ?_⟩, ⟨γ₁, ?_⟩, ⟨δ, ?_⟩⟩
        · rw [Units.val_mul, hinv_none, Matrix.mul_apply, Fin.sum_univ_two]
          simp only [Matrix.of_apply, mul_zero, add_zero]
          have hαQ : g.toGL.val 0 0 = (pN : ℚ) * (α' : ℚ) := by rw [← hα]; exact_mod_cast hα'
          rw [hαQ]; field_simp
        · rw [Units.val_mul, hinv_none, Matrix.mul_apply, Fin.sum_univ_two]
          simp only [Matrix.of_apply, mul_zero, zero_add]; rw [hβ]; ring
        · rw [Units.val_mul, hinv_none, Matrix.mul_apply, Fin.sum_univ_two]
          simp only [Matrix.of_apply, mul_zero, add_zero]
          have h1 : (γ₀ : ℚ) = (pN : ℚ) * (γ₁ : ℚ) := by exact_mod_cast hγ₁
          have hg10 : g.toGL.val 1 0 = q * ((γ₀ : ℚ) * (N : ℚ)) := by rw [hγ₀]; field_simp
          rw [hg10, h1]; field_simp
        · rw [Units.val_mul, hinv_none, Matrix.mul_apply, Fin.sum_univ_two]
          simp only [Matrix.of_apply, mul_zero, zero_add]; rw [hδ]; ring
      · have hβp : (pN : ℤ) ∣ β := by
          have hmul : (pN : ℤ) ∣ β * γ := by
            obtain ⟨k, hk⟩ := hαp; exact ⟨k * δ - 1, by rw [hk] at hdet_A; linarith⟩
          exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hmul).resolve_right
            hγp
        have hγ_ne : (γ : ZMod pN) ≠ 0 := fun h0 ↦
          hγp ((ZMod.intCast_zmod_eq_zero_iff_dvd γ pN).mp h0)
        let j : Fin (Ideal.absNorm v.asIdeal) :=
          ⟨((δ : ZMod pN) * (γ : ZMod pN)⁻¹).val, ZMod.val_lt _⟩
        refine ⟨some j, hshow_some j (dvd_sub hβp (dvd_mul_of_dvd_left hαp _)) ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hj_cast : (j.val : ZMod pN) = (δ : ZMod pN) * (γ : ZMod pN)⁻¹ := by simp [j]
        push_cast; rw [hj_cast, mul_left_comm, mul_inv_cancel₀ hγ_ne, mul_one, sub_self]
    · have hα_ne : (α : ZMod pN) ≠ 0 := fun h0 ↦
        hαp ((ZMod.intCast_zmod_eq_zero_iff_dvd α pN).mp h0)
      let j : Fin (Ideal.absNorm v.asIdeal) :=
        ⟨((β : ZMod pN) * (α : ZMod pN)⁻¹).val, ZMod.val_lt _⟩
      have hd1 : (pN : ℤ) ∣ (β - α * (j.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hj_cast : (j.val : ZMod pN) = (β : ZMod pN) * (α : ZMod pN)⁻¹ := by simp [j]
        push_cast; rw [hj_cast, mul_left_comm, mul_inv_cancel₀ hα_ne, mul_one, sub_self]
      have hd2 : (pN : ℤ) ∣ (δ - γ * (j.val : ℤ)) := by
        have hmul : (pN : ℤ) ∣ α * (δ - γ * (j.val : ℤ)) := by
          have heq : α * (δ - γ * (j.val : ℤ)) = (pN : ℤ) + γ * (β - α * (j.val : ℤ)) := by linarith
          rw [heq]; exact dvd_add dvd_rfl (dvd_mul_of_dvd_right hd1 _)
        exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hmul).resolve_left
          hαp
      exact ⟨some j, hshow_some j hd1 hd2⟩

/-- Explicit equivalence between `Option (Fin (Ideal.absNorm v.asIdeal))` and the rational Hilbert
Hecke coset space `HilbertModular.HeckeCoset ℚ (Ideal.span {(N)}) 𝔞 v` for any prime $v \nmid (N)$
(proved under standard Lean axioms). -/
noncomputable def ratHeckeCosetEquiv {N : ℕ} [NeZero N]
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hvn : ¬ v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)}) :
    Option (Fin (Ideal.absNorm v.asIdeal)) ≃
      _root_.HilbertModular.HeckeCoset ℚ (Ideal.span {(N : 𝓞 ℚ)}) 𝔞 v :=
  Equiv.ofBijective _ (ratHeckeCoset_bijective (N := N) 𝔞 v hvn)

/-- Evaluation formula for `PaperLib.HilbertModular.ratHeckeCosetEquiv`. -/
@[simp]
theorem ratHeckeCosetEquiv_apply {N : ℕ} [NeZero N]
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hvn : ¬ v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)}) (o : Option (Fin (Ideal.absNorm v.asIdeal))) :
    ratHeckeCosetEquiv 𝔞 v hvn o =
      _root_.HilbertModular.HeckeCoset.mk (ratHeckeRep (N := N) 𝔞 v o) := by
  rw [ratHeckeCosetEquiv]; rfl

end RatHeckeCosets

section DifferentAndFourierIntegral

/-- The different ideal of $\mathcal{O}_{\mathbb{Q}}$ over $\mathbb{Z}$ is $\top$. -/
theorem differentIdeal_rat_eq_top : differentIdeal ℤ (𝓞 ℚ) = ⊤ := by
  have h1 : (differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := by
    rw [coeIdeal_differentIdeal ℤ ℚ ℚ (𝓞 ℚ)]
    have hdual : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := by
      ext x
      rw [FractionalIdeal.mem_dual (by simp), rat_mem_one_iff]
      constructor
      · intro hx
        have h1x := hx 1 (FractionalIdeal.one_mem_one _)
        rw [Algebra.traceForm_apply, Algebra.trace_self, LinearMap.id_apply, mul_one] at h1x
        obtain ⟨k, hk⟩ := h1x
        exact ⟨k, by simpa using hk⟩
      · rintro ⟨k, rfl⟩ a ha
        obtain ⟨m, rfl⟩ := (rat_mem_one_iff a).mp ha
        rw [Algebra.traceForm_apply, Algebra.trace_self, LinearMap.id_apply]
        exact ⟨k * m, by push_cast; rfl⟩
    rw [hdual, inv_one]
  simpa using h1

/-- Every weight-two cusp form on $\Gamma_0(N)$ is $1$-periodic: $F(\tau + 1) = F(\tau)$. -/
theorem gamma0_periodic_one {N : ℕ}
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (τ : UpperHalfPlane) : F ((1 : ℝ) +ᵥ τ) = F τ := by
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T]
  have h := congrFun (F.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T)
    ⟨ModularGroup.T, hT, rfl⟩) τ
  rw [ModularForm.slash_apply] at h
  have hσ : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left_iff]
    intro hnot
    exact absurd (by simp : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T).det.val) hnot
  have hpt : Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T • τ = (1 : ℝ) +ᵥ τ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, ModularGroup.T,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix, add_comm]
  have hden :
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) τ : ℂ) = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.T, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rw [hσ, ContinuousAlgEquiv.refl_apply,
    show (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T).det.val = 1 by simp,
    abs_one, Complex.ofReal_one, one_zpow, mul_one, hpt, hden, one_zpow, mul_one] at h
  exact h

private lemma integral_cexp_int_mul (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using h1.cexp.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hexp1 : Complex.exp c = 1 := by
      have : c = (m : ℂ) * (2 * Real.pi * Complex.I) := by dsimp only [c]; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp1]

/-- Height-$1$ Fourier integral formula recovering the first $q$-expansion coefficient of a
weight-two cusp form $F \in S_2(\Gamma_0(N))$ (proved under standard Lean axioms). -/
theorem gamma0_fourierIntegral_eq_qExpansion_coeff_one {N : ℕ} [NeZero N]
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    (Real.exp (2 * Real.pi) : ℂ) *
        ∫ x in Set.Icc (0 : ℝ) 1, Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
          F ⟨(x : ℂ) + Complex.I, by simp⟩ =
      (UpperHalfPlane.qExpansion 1 F).coeff 1 := by
  have hF_per : Function.Periodic (⇑F ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    UpperHalfPlane.periodic_comp_ofComplex (gamma0_periodic_one F)
  have hF_bdd : UpperHalfPlane.IsBoundedAtImInfty (⇑F) := by
    have hcusp : IsCusp (OnePoint.infty : OnePoint ℝ)
        ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (𝒢 := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))).mpr
        (isCusp_SL2Z_iff'.mpr ⟨1, by simp⟩)
    have hz := F.zero_at_cusps' hcusp
    rw [OnePoint.isZeroAt_infty_iff] at hz
    exact hz.isBoundedAtImInfty
  have hhasSum : ∀ τ : UpperHalfPlane,
      HasSum (fun m : ℕ ↦ (UpperHalfPlane.qExpansion 1 F).coeff m *
        Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ m) (F τ) := fun τ ↦ by
    simpa [smul_eq_mul] using UpperHalfPlane.hasSum_qExpansion one_pos hF_per F.holo' hF_bdd τ
  let τhalf : UpperHalfPlane := ⟨Complex.I / 2, by simp⟩
  have htend_half : Filter.Tendsto (fun m : ℕ ↦
      ‖(UpperHalfPlane.qExpansion 1 F).coeff m *
        Function.Periodic.qParam (1 : ℝ) (τhalf : ℂ) ^ m‖) Filter.atTop (nhds 0) := by
    simpa [Nat.cofinite_eq_atTop] using (hhasSum τhalf).summable.tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ m : ℕ,
      ‖(UpperHalfPlane.qExpansion 1 F).coeff m *
        Function.Periodic.qParam (1 : ℝ) (τhalf : ℂ) ^ m‖ ≤ C := by
    obtain ⟨B, hB⟩ := htend_half.isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hB
    obtain ⟨M, hM⟩ := hB
    refine ⟨max B (Finset.sup' (Finset.range (M + 1)) ⟨0, by simp⟩ fun m ↦
      ‖(UpperHalfPlane.qExpansion 1 F).coeff m *
        Function.Periodic.qParam (1 : ℝ) (τhalf : ℂ) ^ m‖), fun m ↦ ?_⟩
    by_cases hm : M ≤ m
    · exact (hM m hm).trans (le_max_left _ _)
    · exact (Finset.le_sup' (f := fun m ↦ ‖(UpperHalfPlane.qExpansion 1 F).coeff m *
        Function.Periodic.qParam (1 : ℝ) (τhalf : ℂ) ^ m‖)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hC_nonneg : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hq_norm_half : ‖Function.Periodic.qParam (1 : ℝ) (τhalf : ℂ)‖ = Real.exp (-Real.pi) := by
    rw [Function.Periodic.qParam, Complex.norm_exp]
    congr 1; simp [τhalf, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
  let term : ℕ → ℝ → ℂ := fun m x ↦
    (UpperHalfPlane.qExpansion 1 F).coeff m *
      (Real.exp (2 * Real.pi * (1 - (m : ℝ))) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 1 : ℤ) : ℂ) * (x : ℂ))
  have hpt : ∀ x : ℝ,
      (Real.exp (2 * Real.pi) : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) * F ⟨(x : ℂ) + Complex.I, by simp⟩) =
      ∑' m : ℕ, term m x := fun x ↦ by
    have hs := ((hhasSum ⟨(x : ℂ) + Complex.I, by simp⟩).mul_left
      ((Real.exp (2 * Real.pi) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)))).tsum_eq
    rw [← mul_assoc, ← hs]
    refine tsum_congr fun m ↦ ?_
    dsimp only [term]
    rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul, Complex.ofReal_exp, Complex.ofReal_exp]
    have harg : ((2 * Real.pi : ℝ) : ℂ) + (-2 * Real.pi * Complex.I * (x : ℂ)) +
        (m : ℂ) * (2 * Real.pi * Complex.I * ((x : ℂ) + Complex.I) / (1 : ℝ)) =
        ((2 * Real.pi * (1 - (m : ℝ)) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (((m : ℤ) - 1 : ℤ) : ℂ) * (x : ℂ) := by
      push_cast; linear_combination (2 * Real.pi * (m : ℂ)) * Complex.I_mul_I
    calc
      Complex.exp ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) *
          ((UpperHalfPlane.qExpansion 1 F).coeff m *
            Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I * ((x : ℂ) + Complex.I) / (1 : ℝ))))
        = (UpperHalfPlane.qExpansion 1 F).coeff m *
            Complex.exp (((2 * Real.pi : ℝ) : ℂ) + (-2 * Real.pi * Complex.I * (x : ℂ)) +
              (m : ℂ) * (2 * Real.pi * Complex.I * ((x : ℂ) + Complex.I) / (1 : ℝ))) := by
            rw [Complex.exp_add, Complex.exp_add]; ring
      _ = (UpperHalfPlane.qExpansion 1 F).coeff m *
            (Complex.exp ((2 * Real.pi * (1 - (m : ℝ)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 1 : ℤ) : ℂ) * (x : ℂ))) := by
            rw [harg, Complex.exp_add]
      _ = _ := by ring
  have hnorm_term : ∀ m : ℕ, ∀ x : ℝ, ‖term m x‖ ≤
      Real.exp (2 * Real.pi) * C * (Real.exp (-Real.pi)) ^ m := fun m x ↦ by
    have hnorm1 :
        ‖Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 1 : ℤ) : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (((m : ℤ) - 1 : ℤ) : ℂ) * (x : ℂ)).re = 0 := by
        have : 2 * Real.pi * Complex.I * (((m : ℤ) - 1 : ℤ) : ℂ) * (x : ℂ) =
            (((2 * Real.pi * ((m : ℝ) - 1) * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [hre, Real.exp_zero]
    have hsplit : Real.exp (2 * Real.pi * (1 - (m : ℝ))) =
        Real.exp (2 * Real.pi) * (Real.exp (-Real.pi)) ^ m * (Real.exp (-Real.pi)) ^ m := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp only [term]
    rw [norm_mul, norm_mul, hnorm1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, hsplit]
    have hm_bound := hC m
    rw [norm_mul, norm_pow, hq_norm_half] at hm_bound
    calc
      ‖(UpperHalfPlane.qExpansion 1 F).coeff m‖ *
          (Real.exp (2 * Real.pi) * Real.exp (-Real.pi) ^ m * Real.exp (-Real.pi) ^ m)
        = Real.exp (2 * Real.pi) *
            (‖(UpperHalfPlane.qExpansion 1 F).coeff m‖ * Real.exp (-Real.pi) ^ m) *
            Real.exp (-Real.pi) ^ m := by ring
      _ ≤ Real.exp (2 * Real.pi) * C * Real.exp (-Real.pi) ^ m := by gcongr
  have htsum_ne_top : (∑' m : ℕ, ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖term m x‖ₑ) ≠ ⊤ := by
    have hle_sum : (∑' m : ℕ, ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖term m x‖ₑ) ≤
        ∑' m : ℕ, ENNReal.ofReal (Real.exp (2 * Real.pi) * C * (Real.exp (-Real.pi)) ^ m) := by
      refine Summable.tsum_le_tsum (fun m ↦ ?_) CompleteLattice.summable CompleteLattice.summable
      calc
        ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖term m x‖ₑ
          ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1,
              ENNReal.ofReal (Real.exp (2 * Real.pi) * C * (Real.exp (-Real.pi)) ^ m) := by
            refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun x _ ↦ ?_
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hnorm_term m x)
        _ = ENNReal.ofReal (Real.exp (2 * Real.pi) * C * (Real.exp (-Real.pi)) ^ m) *
              MeasureTheory.volume (Set.Icc (0 : ℝ) 1) := MeasureTheory.setLIntegral_const _ _
        _ = ENNReal.ofReal (Real.exp (2 * Real.pi) * C * (Real.exp (-Real.pi)) ^ m) := by
            rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    refine ne_top_of_le_ne_top ?_ hle_sum
    have hsumm : Summable (fun m : ℕ ↦
        Real.exp (2 * Real.pi) * C * (Real.exp (-Real.pi)) ^ m) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  rw [← MeasureTheory.integral_const_mul]
  simp_rw [hpt]
  rw [MeasureTheory.integral_tsum (fun m ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
    htsum_ne_top]
  have hterm_int : ∀ m : ℕ,
      ∫ x in Set.Icc (0 : ℝ) 1, term m x =
        if m = 1 then (UpperHalfPlane.qExpansion 1 F).coeff 1 else 0 := fun m ↦ by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul ((m : ℤ) - 1)]
    by_cases hm : m = 1
    · subst hm; simp
    · have hm0 : (m : ℤ) - 1 ≠ 0 := by omega
      simp [hm, hm0]
  simp_rw [hterm_int]
  rw [tsum_ite_eq]

end DifferentAndFourierIntegral

end PaperLib.HilbertModular
