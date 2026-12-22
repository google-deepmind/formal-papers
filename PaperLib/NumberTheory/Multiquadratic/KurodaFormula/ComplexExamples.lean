module

public import PaperLib.NumberTheory.Multiquadratic.CompositumDiscriminant
public import PaperLib.NumberTheory.Multiquadratic.DedekindZeta.Factorization
public import PaperLib.NumberTheory.Multiquadratic.Monogenicity
public import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Defs
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Embedding
public import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands

import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.Basic
import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.NumberTheory.Multiquadratic.CMField.Basic
import TauCeti.NumberTheory.Multiquadratic.MinusFive.ClassNumber
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Units
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Worked Imaginary and CM Biquadratic Evaluations of Kuroda's and Herglotz's Formulas

Complete worked evaluations of Herglotz's imaginary biquadratic class number formula on the three
CM biquadratic fields $\mathbb{Q}(i, \sqrt{5})$, $\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$,
and $\mathbb{Q}(i, \sqrt{3}) = \mathbb{Q}(\zeta_{12})$ (including the explicit unit
$\eta = \frac{(1 + \sqrt{3})(1 + i)}{2}$ realizing $Q(\mathbb{Q}(i, \sqrt{3})) = 2$), together
with the torsion-minimal witness $\mathbb{Q}(\sqrt{-2}, \sqrt{3})$ ($w(K) = 2$).

## Main declarations

- `classNumber_adjoin_sqrt_five`, `classNumber_adjoin_I`, `classNumber_adjoin_I_mul_sqrt_five`,
  `torsionOrder_adjoin_I_sqrt_five`, `unitIndex_adjoin_I_sqrt_five`,
  `classNumber_adjoin_I_sqrt_five`, `isPrincipalIdealRing_adjoin_I_sqrt_five`.
- `classNumber_adjoin_I_mul_sqrt_two`, `torsionOrder_adjoin_I_sqrt_two`,
  `isPrincipalIdealRing_adjoin_I_sqrt_two`, `classNumber_adjoin_I_sqrt_two`,
  `unitIndex_adjoin_I_sqrt_two`.
- `adjoin_I_sqrt_three_eq_adjoin_exp_twelve`, `isCyclotomicExtension_adjoin_I_sqrt_three`,
  `numberField_adjoin_I_sqrt_three`, `isGalois_adjoin_I_sqrt_three`,
  `aut_exponent_dvd_two_adjoin_I_sqrt_three`, `classNumber_adjoin_I_mul_sqrt_three`,
  `torsionOrder_adjoin_I_sqrt_three`, `unitIndex_adjoin_I_sqrt_three`,
  `classNumber_adjoin_I_sqrt_three`, `isPrincipalIdealRing_adjoin_I_sqrt_three`,
  `unitAdjoinISqrtThree`, `coe_unitAdjoinISqrtThree`, `sq_coe_unitAdjoinISqrtThree`.
- `exists_torsionMinimal_imaginary_biquadratic_witness`.
-/

public section

open IntermediateField Ideal Module NumberField NumberField.InfinitePlace NumberField.Units
  Polynomial
open scoped NumberField TauCeti.Multiquadratic

namespace TauCeti.Multiquadratic

/-! ### 1. CM biquadratic Herglotz specialization -/

section CMBiquadraticExamples

private lemma discr_subfield_sq_int {K : Type*} [Field K] [NumberField K] {d : ℤ} {z : K}
    (hsf : Squarefree d) (hz : z ^ 2 = algebraMap ℚ K (d : ℚ))
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    NumberField.discr ℚ⟮z⟯ = fundamentalDiscriminant d :=
  (congrArg (@NumberField.discr _ _) (Subsingleton.elim _ _)).trans
    (discr_adjoin_sq_eq hsf hz hnsq)

private lemma cmBiquadratic_herglotz {d : ℤ} {r : ℝ} (hsf : Squarefree d)
    (hd_pos : 0 < d) (hr : r ^ 2 = d) (hnsq : ¬ IsSquare ((d : ℤ) : ℚ))
    (hd15 : (fundamentalDiscriminant d).natAbs ≤ 15)
    [NumberField (adjoin ℚ ({Complex.I, (r : ℂ)} : Set ℂ))]
    [IsGalois ℚ (adjoin ℚ ({Complex.I, (r : ℂ)} : Set ℂ))] :
    let K := adjoin ℚ ({Complex.I, (r : ℂ)} : Set ℂ)
    let x : K := ⟨(r : ℂ), subset_adjoin ℚ _ (by simp)⟩
    let y : K := ⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩
    let _ : NumberField ℚ⟮Complex.I * (r : ℂ)⟯ := numberField_adjoin_of_sq_eq
      (r := ((-d : ℤ) : ℚ)) (by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr, map_intCast]; push_cast; ring)
    finrank ℚ K = 4 ∧ Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 ∧
      (∀ F, F ∈ quadraticSubfields ℚ K ↔ F = ℚ⟮x⟯ ∨ F = ℚ⟮y⟯ ∨ F = ℚ⟮x * y⟯) ∧
      NumberField.discr ℚ⟮x⟯ = fundamentalDiscriminant d ∧
      NumberField.discr ℚ⟮y⟯ = -4 ∧
      NumberField.discr ℚ⟮x * y⟯ = fundamentalDiscriminant (-d) ∧
      unitIndex K ∈ ({1, 2} : Finset ℕ) ∧
      4 * (if fundamentalDiscriminant (-d) = -3 then 6 else 2) * classNumber K =
        torsionOrder K * unitIndex K * classNumber ℚ⟮Complex.I * (r : ℂ)⟯ := by
  intro K x y nf3
  have hx : x ^ 2 = algebraMap ℚ K (d : ℚ) := Subtype.ext <| by
    change (r : ℂ) ^ 2 = d; rw [← Complex.ofReal_pow, hr]; norm_cast
  have hy : y ^ 2 = algebraMap ℚ K ((-1 : ℤ) : ℚ) := Subtype.ext (by simp [y, Complex.I_sq])
  have hdQ_pos : (0 : ℚ) < d := by exact_mod_cast hd_pos
  have htop : ℚ⟮x, y⟯ = ⊤ := eq_top_iff.mpr fun ⟨z, hz⟩ _ ↦ by
    obtain ⟨u, hu_mem, hu_eq⟩ := (IntermediateField.mem_map _).mp (show z ∈ (ℚ⟮x, y⟯).map K.val by
        rw [adjoin_map, show K.val '' ({x, y} : Set _) = {Complex.I, (r : ℂ)} by
          ext w; simp [x, y, or_comm]]; exact hz)
    exact (Subtype.ext hu_eq : u = ⟨z, hz⟩) ▸ hu_mem
  have hxy : (x * y) ^ 2 = algebraMap ℚ K ((-d : ℤ) : ℚ) := by
    rw [mul_pow, hx, hy, ← map_mul]; push_cast; ring_nf
  have hnsq_neg : ¬ IsSquare ((-d : ℤ) : ℚ) := by
    push_cast; exact not_isSquare_of_neg (neg_lt_zero.mpr hdQ_pos)
  obtain ⟨hdeg, hexp, hmem_iff, _, _, _⟩ := mem_quadraticSubfields_iff_of_adjoin_pair_eq_top
    hx hy hnsq (not_isSquare_of_neg (by norm_num))
    (by simpa using not_isSquare_of_neg (neg_lt_zero.mpr hdQ_pos)) htop
  obtain ⟨hQ_mem, hherg⟩ := herglotz_classNumber_biquadratic_of_isTotallyComplex hx hy hdQ_pos
    (by norm_num) hnsq htop
  have hd_x := discr_subfield_sq_int hsf hx hnsq
  have hd_y := (discr_subfield_sq_int squarefree_one.neg hy
    (not_isSquare_of_neg (by norm_num))).trans
    (fundamentalDiscriminant_of_mod_four_ne_one (by omega))
  have hd_xy := discr_subfield_sq_int hsf.neg hxy hnsq_neg
  have hfin1 := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hx hnsq
  have hfin2 := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hy
    (not_isSquare_of_neg (by norm_num))
  have hfin3 := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hxy hnsq_neg
  have hw2 : torsionOrder ℚ⟮y⟯ = 4 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hfin2, hd_y]; simp
  have hw3 : torsionOrder ℚ⟮x * y⟯ = if fundamentalDiscriminant (-d) = -3 then 6 else 2 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hfin3, hd_xy]
    have hd_ne1 : d ≠ 1 := fun h1 ↦ hnsq ⟨1, by rw [h1]; norm_num⟩
    have hne4 : fundamentalDiscriminant (-d) ≠ -4 := by
      rw [fundamentalDiscriminant_def]; split_ifs <;> omega
    simp [hne4]
  have hfd_pos : 0 < fundamentalDiscriminant d := by
    rw [fundamentalDiscriminant_def]; split_ifs <;> omega
  let _ : IsTotallyReal ℚ⟮x⟯ :=
    (discr_pos_iff_isTotallyReal_of_finrank_eq_two hfin1).mp (hd_x.symm ▸ hfd_pos)
  have hh1 : classNumber ℚ⟮x⟯ = 1 := by
    open TauCeti.NumberField in
    exact classNumber_eq_one_iff.mpr <|
      isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen
        hfin1 (IsTotallyReal.nrComplexPlaces_eq_zero ℚ⟮x⟯) (by rwa [hd_x])
  have hh2 : classNumber ℚ⟮y⟯ = 1 := classNumber_eq_one_iff.mpr <|
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine hfin2
      (by rw [hd_y]; omega)
  have hh3_eq : classNumber ℚ⟮x * y⟯ = classNumber ℚ⟮Complex.I * (r : ℂ)⟯ := by
    rw [classNumber_adjoin_lift_eq hxy]
    have hxyC : ((r : ℂ) * Complex.I) ^ 2 = algebraMap ℚ ℂ ((-d : ℤ) : ℚ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr, map_intCast]; push_cast; ring
    let _ : NumberField ℚ⟮(r : ℂ) * Complex.I⟯ := numberField_adjoin_of_sq_eq hxyC
    exact @RingEquiv.classNumber_eq _ _ _ _ _ nf3
      (equivOfEq (congrArg (adjoin ℚ ∘ Set.singleton) (mul_comm _ _))).toRingEquiv
  rw [hw2, hw3, hh1, hh2, hh3_eq, one_mul, one_mul] at hherg
  exact ⟨hdeg, hexp, hmem_iff, hd_x, hd_y, hd_xy, hQ_mem, hherg⟩

/-! ### 2. Worked evaluation on $\mathbb{Q}(i, \sqrt{5})$
( (c)(ii)) -/

/-- The real quadratic field $\mathbb{Q}(\sqrt{5}) \subseteq \mathbb{R}$ has class number $1$. -/
theorem classNumber_adjoin_sqrt_five :
    let _ : NumberField ℚ⟮Real.sqrt 5⟯ := numberField_adjoin_of_sq_eq (sq_sqrt_natCast 5)
    classNumber ℚ⟮Real.sqrt 5⟯ = 1 :=
  classNumber_adjoin_sq_eq_one_of_le_nine (Nat.prime_iff_prime_int.mp Nat.prime_five).squarefree
    (sq_sqrt_natCast 5)
    (Rat.isSquare_intCast_iff.not.mpr (Nat.prime_iff_prime_int.mp Nat.prime_five).not_isSquare)
    (by rw [fundamentalDiscriminant_of_mod_four_eq_one (by omega)]; omega)

/-- The Gaussian rational field $\mathbb{Q}(i) \subseteq \mathbb{C}$ has class number $1$. -/
theorem classNumber_adjoin_I :
    let _ : NumberField ℚ⟮Complex.I⟯ :=
      numberField_adjoin_of_sq_eq (r := -1) (by simp [Complex.I_sq])
    classNumber ℚ⟮Complex.I⟯ = 1 :=
  classNumber_adjoin_sq_eq_one_of_le_nine squarefree_one.neg
    (by simp [Complex.I_sq] : Complex.I ^ 2 = algebraMap ℚ ℂ ((-1 : ℤ) : ℚ))
    (not_isSquare_of_neg (by norm_num))
    (by rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; omega)

/-- The imaginary quadratic field $\mathbb{Q}(i\sqrt{5}) \subseteq \mathbb{C}$ has class number
$2$. -/
theorem classNumber_adjoin_I_mul_sqrt_five :
    let _ : NumberField ℚ⟮Complex.I * (Real.sqrt 5 : ℂ)⟯ :=
      numberField_adjoin_of_sq_eq (r := -5) (by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    classNumber ℚ⟮Complex.I * (Real.sqrt 5 : ℂ)⟯ = 2 := by
  have hx : (Complex.I * (Real.sqrt 5 : ℂ)) ^ 2 = algebraMap ℚ ℂ ((-5 : ℤ) : ℚ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnsq : ¬ IsSquare ((-5 : ℤ) : ℚ) := not_isSquare_of_neg (by norm_num)
  let _ : NumberField ℚ⟮Complex.I * (Real.sqrt 5 : ℂ)⟯ := numberField_adjoin_of_sq_eq hx
  have hfin := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hx hnsq
  let r : ℚ⟮Complex.I * (Real.sqrt 5 : ℂ)⟯ :=
    ⟨Complex.I * (Real.sqrt 5 : ℂ), mem_adjoin_simple_self ℚ _⟩
  have hrZ : r ^ 2 = algebraMap ℤ _ (-5) := Subtype.ext (by
    rw [IntermediateField.coe_pow, eq_intCast]; push_cast
    have hx' : (Complex.I * (Real.sqrt 5 : ℂ)) ^ 2 = -5 := by simpa using hx
    exact hx')
  exact TauCeti.NumberField.classNumber_eq_two_of_minpoly_eq_X_sq_add_five
    (NumberField.minpoly_integralSqrt hrZ hnsq) (adjoin_integralSqrt_eq_top hfin hrZ hnsq)

private def reImIntermediateField (E : IntermediateField ℚ ℝ) : IntermediateField ℚ ℂ where
  carrier := {z : ℂ | z.re ∈ E ∧ z.im ∈ E}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  mul_mem' ha hb := ⟨by rw [Complex.mul_re]; exact sub_mem (mul_mem ha.1 hb.1) (mul_mem ha.2 hb.2),
     by rw [Complex.mul_im]; exact add_mem (mul_mem ha.1 hb.2) (mul_mem ha.2 hb.1)⟩
  inv_mem' {z} hz := by
    have hn : Complex.normSq z ∈ E := by
      rw [Complex.normSq_apply]; exact add_mem (mul_mem hz.1 hz.1) (mul_mem hz.2 hz.2)
    exact ⟨by rw [Complex.inv_re]; exact div_mem hz.1 hn,
           by rw [Complex.inv_im]; exact div_mem (neg_mem hz.2) hn⟩
  algebraMap_mem' q := ⟨by simp, by simp⟩

private lemma no_sq_zeta_mul_goldenRatio :
    let K := adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)
    ∀ (v ζ : K), ζ ^ 4 = 1 →
      v ^ 2 ≠ ζ * ((1 + (⟨(Real.sqrt 5 : ℂ), subset_adjoin ℚ _ (by simp)⟩ : K)) / 2) := by
  intro K v ζ hζ4 hv2
  set F₁ : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 5⟯
  have hK_le : K ≤ reImIntermediateField F₁ := by
    rw [adjoin_le_iff]; rintro z (rfl | rfl)
    · exact ⟨zero_mem F₁, one_mem F₁⟩
    · exact ⟨mem_adjoin_simple_self ℚ (Real.sqrt 5), zero_mem F₁⟩
  let iK : K := ⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩
  have hζ_cases : (ζ = 1 ∨ ζ = -1) ∨ (ζ = iK ∨ ζ = -iK) := by
    have hi2 : iK ^ 2 = -1 := Subtype.ext (by simp [iK, Complex.I_sq])
    rcases mul_eq_zero.mp (by linear_combination hζ4 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0) with h1 | h2
    · exact .inl ((mul_eq_zero.mp
        (by linear_combination sub_eq_zero.mp h1 : (ζ - 1) * (ζ + 1) = 0)).imp
        sub_eq_zero.mp eq_neg_of_add_eq_zero_left)
    · exact .inr ((mul_eq_zero.mp
        (by linear_combination eq_neg_of_add_eq_zero_left h2 - hi2 : (ζ - iK) * (ζ + iK) = 0)).imp
        sub_eq_zero.mp eq_neg_of_add_eq_zero_left)
  let a : F₁ := ⟨(v : ℂ).re, (hK_le v.property).1⟩
  let b : F₁ := ⟨(v : ℂ).im, (hK_le v.property).2⟩
  let r5 : F₁ := ⟨Real.sqrt 5, mem_adjoin_simple_self ℚ (Real.sqrt 5)⟩
  let ε₁ : F₁ := (1 + r5) / 2
  have hnsq5 : ¬ IsSquare ((5 : ℤ) : ℚ) :=
    Rat.isSquare_intCast_iff.not.mpr (Nat.prime_iff_prime_int.mp Nat.prime_five).not_isSquare
  have hr5_sqR : Real.sqrt 5 ^ 2 = algebraMap ℚ ℝ ((5 : ℤ) : ℚ) := sq_sqrt_natCast 5
  have hr5Q : r5 ^ 2 = algebraMap ℚ F₁ (5 : ℚ) := Subtype.ext (Real.sq_sqrt (by norm_num))
  have hfinF₁ :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr5_sqR hnsq5
  let _ : Algebra.IsQuadraticExtension ℚ F₁ := ⟨hfinF₁⟩
  have hr5_notMem : r5 ∉ Set.range (algebraMap ℚ F₁) := fun ⟨q, hq⟩ ↦
    hnsq5 ⟨q, FaithfulSMul.algebraMap_injective ℚ F₁ (by rw [map_mul, hq, ← sq, hr5Q]; simp)⟩
  have hnorm_ε : Algebra.norm ℚ ε₁ = -1 := by
    rw [show ε₁ = algebraMap ℚ F₁ (1 / 2) + algebraMap ℚ F₁ (1 / 2) * r5 from
      Subtype.ext (by simp [ε₁, r5]; ring),
      Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq
        hr5_notMem hr5Q (1 / 2) (1 / 2)]
    norm_num
  have hnot_sq : ∀ c : F₁, c ^ 2 ≠ ε₁ := fun c hc ↦ by
    have hn := congrArg (Algebra.norm ℚ) hc; rw [map_pow, hnorm_ε] at hn
    nlinarith [sq_nonneg (Algebra.norm ℚ c)]
  have hv2_re : ((v : ℂ) ^ 2).re = a.val ^ 2 - b.val ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hv2_im : ((v : ℂ) ^ 2).im = 2 * a.val * b.val := by rw [sq, Complex.mul_im]; ring
  have hvC := congrArg (fun w : K ↦ (w : ℂ)) hv2
  rw [IntermediateField.coe_pow, IntermediateField.coe_mul,
    show (((1 + (⟨(Real.sqrt 5 : ℂ), subset_adjoin ℚ _ (by simp)⟩ : K)) / 2 : K) : ℂ) =
      ((ε₁ : ℝ) : ℂ) by
      change (1 + (Real.sqrt 5 : ℂ)) / 2 = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)
      push_cast; ring] at hvC
  have hε_pos : (0 : ℝ) < (ε₁ : ℝ) := by change (0 : ℝ) < (1 + Real.sqrt 5) / 2; positivity
  rcases hζ_cases with (rfl | rfl) | hpm
  · have hre : a.val ^ 2 - b.val ^ 2 = ε₁.val := by simpa [hv2_re] using congrArg Complex.re hvC
    have him : 2 * a.val * b.val = 0 := by simpa [hv2_im] using congrArg Complex.im hvC
    have hb0 : b.val = 0 :=
      (mul_eq_zero.mp him).elim (fun _ ↦ by nlinarith [sq_nonneg b.val]) id
    exact hnot_sq a (Subtype.ext (by change a.val ^ 2 = ε₁.val; nlinarith))
  · have hre : a.val ^ 2 - b.val ^ 2 = -ε₁.val := by simpa [hv2_re] using congrArg Complex.re hvC
    have him : 2 * a.val * b.val = 0 := by simpa [hv2_im] using congrArg Complex.im hvC
    have ha0 : a.val = 0 :=
      (mul_eq_zero.mp him).elim (by intro; linarith) (by intro; nlinarith)
    exact hnot_sq b (Subtype.ext (by change b.val ^ 2 = ε₁.val; nlinarith))
  · have hre : a.val ^ 2 - b.val ^ 2 = 0 := by
      have h := congrArg Complex.re hvC; rw [hv2_re] at h
      rcases hpm with rfl | rfl <;> simpa [iK] using h
    have him_sq : (2 * a.val * b.val) ^ 2 = ε₁.val ^ 2 := by
      have h := congrArg Complex.im hvC; rw [hv2_im] at h
      rcases hpm with rfl | rfl
      · rw [show 2 * a.val * b.val = ε₁.val by simpa [iK] using h]
      · rw [show 2 * a.val * b.val = -ε₁.val by simpa [iK] using h]; ring
    have h2a : 2 * a ^ 2 = ε₁ := Subtype.ext <| by
      change 2 * a.val ^ 2 = ε₁.val
      have hsq : (2 * a.val ^ 2) ^ 2 = ε₁.val ^ 2 := by
        linear_combination 4 * a.val ^ 2 * hre + him_sq
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun h ↦ by
        nlinarith [sq_nonneg a.val]
    have hn := congrArg (Algebra.norm ℚ) h2a
    rw [map_mul, show Algebra.norm ℚ (2 : F₁) = 4 by
      rw [show (2 : F₁) = algebraMap ℚ F₁ 2 by simp, Algebra.norm_algebraMap, hfinF₁]; norm_num,
      map_pow, hnorm_ε] at hn
    nlinarith [sq_nonneg (Algebra.norm ℚ a)]

private lemma adjoin_I_sqrt_five_full_eval :
    let K := adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)
    torsionOrder K = 4 ∧ unitIndex K = 1 ∧ classNumber K = 1 := by
  classical
  set K := adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)
  have hnsq5 : ¬ IsSquare ((5 : ℤ) : ℚ) :=
    Rat.isSquare_intCast_iff.not.mpr (Nat.prime_iff_prime_int.mp Nat.prime_five).not_isSquare
  obtain ⟨hdeg, hexp, hmem_iff, hd_x, hd_y, hd_xy, _, hherg⟩ :=
    cmBiquadratic_herglotz (d := 5) (r := Real.sqrt 5)
      (Nat.prime_iff_prime_int.mp Nat.prime_five).squarefree (by omega)
      (Real.sq_sqrt (by norm_num)) hnsq5
      (by rw [fundamentalDiscriminant_of_mod_four_eq_one (by omega)]; omega)
  let x : K := ⟨(Real.sqrt 5 : ℂ), subset_adjoin ℚ _ (by simp)⟩
  let y : K := ⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩
  have hd_x' : NumberField.discr ℚ⟮x⟯ = 5 := by
    rw [fundamentalDiscriminant_of_mod_four_eq_one (by omega)] at hd_x; exact hd_x
  have hd_y' : NumberField.discr ℚ⟮y⟯ = -4 := hd_y
  have hd_xy' : NumberField.discr ℚ⟮x * y⟯ = -20 := by
    rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)] at hd_xy
    norm_num at hd_xy; exact hd_xy
  rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)] at hherg
  have hx : x ^ 2 = algebraMap ℚ K 5 := Subtype.ext <| by
    change (Real.sqrt 5 : ℂ) ^ 2 = 5
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hy : y ^ 2 = algebraMap ℚ K (-1) := Subtype.ext (by simp [y, Complex.I_sq])
  have hwK : torsionOrder K = 4 := by
    have hdvd4 : 4 ∣ torsionOrder K := dvd_torsionOrder_of_isPrimitiveRoot
      (TauCeti.isPrimitiveRoot_four_of_sq_eq_neg_one
        (Subtype.ext (by simp [y, Complex.I_sq]) : y ^ 2 = -1))
    obtain ⟨ζ, hζ⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := K)
    have hno_sub : ∀ {d : ℤ} {z : K}, Squarefree d → z ^ 2 = algebraMap ℚ K (d : ℚ) →
        ¬ IsSquare ((d : ℤ) : ℚ) → fundamentalDiscriminant d ≠ 5 →
        fundamentalDiscriminant d ≠ -4 → fundamentalDiscriminant d ≠ -20 → False :=
      fun {d z} hsfd hz hnsqd h5 h4 h20 ↦ by
        have hz_mem := (hmem_iff ℚ⟮z⟯).mp <| (mem_quadraticSubfields_iff _).mpr <|
          TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hz hnsqd
        have hd_z := discr_subfield_sq_int hsfd hz hnsqd
        rcases hz_mem with h | h | h <;> rw [h] at hd_z
        · exact h5 (hd_z.symm.trans hd_x')
        · exact h4 (hd_z.symm.trans hd_y')
        · exact h20 (hd_z.symm.trans hd_xy')
    have hnot6 : ¬ 6 ∣ torsionOrder K := fun ⟨k, hk⟩ ↦ by
      have hcyc := (hζ.pow (torsionOrder_pos K) (a := k) (b := 6)
        (by rw [hk, mul_comm])).isRoot_cyclotomic (by norm_num)
      rw [Polynomial.IsRoot, Polynomial.cyclotomic_six] at hcyc
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hcyc
      have hfd3 : fundamentalDiscriminant (-3 : ℤ) = -3 :=
        fundamentalDiscriminant_of_mod_four_eq_one (by omega)
      exact hno_sub (d := -3) (z := 2 * ζ ^ k - 1) Int.prime_three.squarefree.neg
        (by rw [map_intCast]; push_cast; linear_combination 4 * hcyc)
        (not_isSquare_of_neg (by norm_num)) (by omega) (by omega) (by omega)
    have hnot8 : ¬ 8 ∣ torsionOrder K := fun ⟨k, hk⟩ ↦ by
      obtain ⟨z, -, hz2⟩ := exists_mem_sq_eq_two
        (hζ.pow (torsionOrder_pos K) (a := k) (b := 8) (by rw [hk, mul_comm]))
        (IntermediateField.mem_top (x := ζ ^ k))
      have hfd2 : fundamentalDiscriminant (2 : ℤ) = 8 :=
        fundamentalDiscriminant_of_mod_four_ne_one (by omega)
      exact hno_sub (d := 2) (z := z) Int.prime_two.squarefree (by simpa using hz2)
        (Rat.isSquare_intCast_iff.not.mpr Int.prime_two.not_isSquare)
        (by omega) (by omega) (by omega)
    have hmem := torsionOrder_mem_finset hexp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h; · exfalso; rw [h] at hdvd4; norm_num at hdvd4
    exacts [h, (hnot6 (by rw [h])).elim, (hnot8 (by rw [h])).elim,
      (hnot6 (by rw [h]; norm_num)).elim, (hnot6 (by rw [h]; norm_num)).elim]
  let r5 : ℚ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℚ x⟩
  have hr5Z : r5 ^ 2 = algebraMap ℤ ℚ⟮x⟯ 5 := Subtype.ext (by
    rw [IntermediateField.coe_pow, eq_intCast]; push_cast
    have hx' : x ^ 2 = 5 := by simpa using hx
    exact hx')
  have hfin1 := (mem_quadraticSubfields_iff ℚ⟮x⟯).mp ((hmem_iff ℚ⟮x⟯).mpr (.inl rfl))
  have hmin_r5 := NumberField.minpoly_integralSqrt hr5Z hnsq5
  let θ5 : 𝓞 ℚ⟮x⟯ := NumberField.halfGen hmin_r5 (by omega)
  have hmin5 : minpoly ℤ θ5 = X ^ 2 - X - 1 := by
    rw [NumberField.minpoly_halfGen hmin_r5 (by omega)]; norm_num [sub_eq_add_neg]
  have hgen5 := NumberField.adjoin_rat_halfGen_eq_top hmin_r5
    (adjoin_integralSqrt_eq_top hfin1 hr5Z hnsq5) (by omega)
  let u₁ : (𝓞 ℚ⟮x⟯)ˣ :=
    Units.mkOfMulEqOne θ5 (θ5 - 1) (TauCeti.NumberField.Sqrt5.mul_sub_one_eq_one hmin5)
  have hu₁_top := TauCeti.NumberField.Sqrt5.closure_sup_torsion_eq_top hmin5 hgen5
    (u := u₁) (Units.val_mkOfMulEqOne _)
  let ε : (𝓞 K)ˣ := subfieldUnitHom ℚ⟮x⟯ u₁
  have hsub_le : subfieldUnitSubgroup K ≤ Subgroup.closure {ε} ⊔ torsion K := by
    rw [subfieldUnitSubgroup_def]; refine iSup₂_le fun F hF ↦ ?_
    have hfinF := (mem_quadraticSubfields_iff F).mp hF
    have htors_map : Subgroup.map (subfieldUnitHom F) (torsion F) ≤ torsion K :=
      fun _ ⟨_, hζ, h⟩ ↦ h ▸ MonoidHom.isOfFinOrder _ hζ
    rcases (hmem_iff F).mp hF with rfl | hFi
    · rw [MonoidHom.range_eq_map, ← hu₁_top, Subgroup.map_sup, MonoidHom.map_closure,
        Set.image_singleton]
      exact sup_le le_sup_left (htors_map.trans le_sup_right)
    · have hneg : NumberField.discr F < 0 := by
        rcases hFi with rfl | rfl <;> linarith [hd_y', hd_xy']
      let _ : IsTotallyComplex F := (discr_neg_iff_isTotallyComplex_of_finrank_eq_two hfinF).mp hneg
      rw [MonoidHom.range_eq_map,
        ← TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex hfinF]
      exact htors_map.trans le_sup_right
  have hsup_top : subfieldUnitSubgroup K ⊔ torsion K = ⊤ := by
    rw [eq_top_iff]; intro u _
    obtain ⟨w, hw, ζ, hζ, hwζ⟩ := Subgroup.mem_sup.mp
      (hsub_le (pow_mem_subfieldUnitSubgroup hexp (n := 2) (by omega) (by rw [hdeg]; norm_num) u))
    obtain ⟨m, rfl⟩ := Subgroup.mem_closure_singleton.mp hw
    have hu2 : u ^ 2 = ε ^ m * ζ := by simpa using hwζ.symm
    have hζ4 : ζ ^ 4 = 1 := hwK ▸ pow_torsionOrder_eq_one K hζ
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · set v : (𝓞 K)ˣ := u * (ε ^ k)⁻¹
      have h2k : (ε ^ k) ^ 2 = ε ^ (k + k) := by rw [sq, ← zpow_add]
      have hv2 : v ^ 2 = ζ := by
        rw [mul_pow, inv_pow, h2k, hu2, mul_right_comm, mul_inv_cancel, one_mul]
      have hv_tors : v ∈ torsion K := isOfFinOrder_iff_pow_eq_one.mpr ⟨8, by omega, by
        rw [show 8 = 2 * 4 by norm_num, pow_mul, hv2, hζ4]⟩
      rw [show u = ε ^ k * v by
        dsimp only [v]; rw [← mul_assoc, mul_right_comm (ε ^ k) u, mul_inv_cancel, one_mul]]
      have hεk : ε ^ k ∈ subfieldUnitSubgroup K := by
        simpa [ε, map_zpow] using
          subfieldUnitHom_mem_subfieldUnitSubgroup ((hmem_iff ℚ⟮x⟯).mpr (.inl rfl)) (u₁ ^ k)
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hεk) (Subgroup.mem_sup_right hv_tors)
    · exfalso
      have hv2 : (u * (ε ^ k)⁻¹) ^ 2 = ζ * ε := by
        have h2k : (ε ^ k) ^ 2 = ε ^ (2 * k) := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm]; norm_num
        rw [mul_pow, inv_pow, h2k, hu2, zpow_add, zpow_one, mul_assoc (ε ^ (2 * k)) ε ζ,
          mul_right_comm (ε ^ (2 * k)) (ε * ζ), mul_inv_cancel, one_mul, mul_comm]
      have hζ4K : ((ζ : K)) ^ 4 = 1 := by
        simpa [NumberField.Units.coe_pow] using congrArg (fun t : (𝓞 K)ˣ ↦ (t : K)) hζ4
      have hεK : ((ε : (𝓞 K)ˣ) : K) = (1 + x) / 2 := by
        rw [show ε = subfieldUnitHom ℚ⟮x⟯ u₁ from rfl, coe_subfieldUnitHom,
          show ((u₁ : (𝓞 ℚ⟮x⟯)ˣ) : ℚ⟮x⟯) = (1 + r5) / 2 by
            simp [u₁, θ5, RingOfIntegers.coe_eq_algebraMap],
          map_div₀, map_add, map_one, map_ofNat]; rfl
      have hv2K : (((u * (ε ^ k)⁻¹ : (𝓞 K)ˣ) : K)) ^ 2 = (ζ : K) * ((1 + x) / 2) := by
        rw [← NumberField.Units.coe_pow, hv2, NumberField.Units.coe_mul, hεK]
      exact no_sq_zeta_mul_goldenRatio _ _ hζ4K hv2K
  have hQ1 : unitIndex K = 1 := by rw [unitIndex_def, hsup_top, Subgroup.index_top]
  change _ = torsionOrder K * unitIndex K * _ at hherg
  rw [hwK, hQ1, classNumber_adjoin_I_mul_sqrt_five] at hherg; norm_num at hherg
  exact ⟨hwK, hQ1, by omega⟩

/-- **Worked example ( (c)(ii)): $w(\mathbb{Q}(i, \sqrt{5})) =
4$.** -/
theorem torsionOrder_adjoin_I_sqrt_five :
    torsionOrder (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) = 4 :=
  adjoin_I_sqrt_five_full_eval.1

/-- **Worked example ( (c)(ii)): $Q(\mathbb{Q}(i, \sqrt{5})) =
1$.** -/
theorem unitIndex_adjoin_I_sqrt_five :
    unitIndex (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) = 1 :=
  adjoin_I_sqrt_five_full_eval.2.1

/-- **Worked example ( (c)(ii)): $h(\mathbb{Q}(i, \sqrt{5})) =
1$.** -/
theorem classNumber_adjoin_I_sqrt_five :
    classNumber (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ)) = 1 :=
  adjoin_I_sqrt_five_full_eval.2.2

/-- $\mathcal{O}_{\mathbb{Q}(i, \sqrt{5})}$ is a principal ideal domain. -/
theorem isPrincipalIdealRing_adjoin_I_sqrt_five :
    IsPrincipalIdealRing (𝓞 (adjoin ℚ ({Complex.I, (Real.sqrt 5 : ℂ)} : Set ℂ))) :=
  classNumber_eq_one_iff.mp classNumber_adjoin_I_sqrt_five

/-! ### 3. Worked evaluation on $\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$
( (c)(iii)) -/

/-- The imaginary quadratic field $\mathbb{Q}(i\sqrt{2}) \subseteq \mathbb{C}$ has class number
$1$. -/
theorem classNumber_adjoin_I_mul_sqrt_two :
    let _ : NumberField ℚ⟮Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⟯ :=
      numberField_adjoin_of_sq_eq (r := -2) (by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    classNumber ℚ⟮Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⟯ = 1 :=
  classNumber_adjoin_sq_eq_one_of_le_nine Int.prime_two.squarefree.neg
    (by rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num :
      (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = algebraMap ℚ ℂ ((-2 : ℤ) : ℚ))
    (not_isSquare_of_neg (by norm_num))
    (by rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; omega)

/-- **Worked example ( (c)(iii)): $w(\mathbb{Q}(i, \sqrt{2}))
= 8$.** -/
theorem torsionOrder_adjoin_I_sqrt_two :
    torsionOrder (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)) = 8 := by
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 8)]; decide

/-- **Worked example ( (c)(iii)): $\mathcal{O}_{\mathbb{Q}(i,
\sqrt{2})}$ is a principal ideal domain.** -/
theorem isPrincipalIdealRing_adjoin_I_sqrt_two :
    IsPrincipalIdealRing (𝓞 (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ))) := by
  classical
  set K := adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)
  have hr2 : nrComplexPlaces K = 2 := by
    rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 8]; decide
  have hM_lt : minkowskiNormBound K < 3 := by
    rw [minkowskiNormBound, hr2, finrank_adjoin_I_sqrt_two, discr_adjoin_I_sqrt_two]
    norm_num [Nat.factorial]
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), div_pow,
      show (4 ^ 2 / Real.pi ^ 2) * (3 / 32 * 16 : ℝ) = 24 / Real.pi ^ 2 by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hM_nonneg : 0 ≤ minkowskiNormBound K := by unfold minkowskiNormBound; positivity
  have hfloor : ⌊minkowskiNormBound K⌋₊ ≤ 2 :=
    Nat.lt_succ_iff.mp ((Nat.floor_lt hM_nonneg).mpr hM_lt)
  refine NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
    fun I hIp hIn ↦ ?_
  have hle2 : I.val.absNorm ≤ 2 :=
    Nat.le_trans ((Nat.le_floor_iff hM_nonneg).mpr hIn) hfloor
  have hpos := Ideal.absNorm_pos_of_nonZeroDivisors I
  have hne1 : I.val.absNorm ≠ 1 := fun h1 ↦ hIp.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hnorm2 : I.val.absNorm = 2 := by omega
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclotomicExtension {2 ^ (2 + 1)} ℚ K := by
    simpa using isCyclotomicExtension_adjoin_I_sqrt_two
  have hζ := hcyc.zeta_spec
  have h2_mem : (2 : ℤ) ∈ I.val.comap (algebraMap ℤ (𝓞 K)) := by
    rw [Ideal.mem_comap, map_ofNat]; simpa [hnorm2] using Ideal.absNorm_mem I.val
  have _ : I.val.LiesOver (span {(2 : ℤ)}) := ⟨(Int.ideal_span_isMaximal_of_prime 2).eq_of_le
    (hIp.comap _).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h2_mem)⟩
  rw [IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver 2 2 K hζ I.val]
  exact ⟨hζ.toInteger - 1, rfl⟩

/-- **Worked example ( (c)(iii)): $h(\mathbb{Q}(i, \sqrt{2}))
= 1$.** -/
theorem classNumber_adjoin_I_sqrt_two :
    classNumber (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)) = 1 :=
  classNumber_eq_one_iff.mpr isPrincipalIdealRing_adjoin_I_sqrt_two

/-- **Worked example ( (c)(iii)): $Q(\mathbb{Q}(i, \sqrt{2}))
= 1$.** -/
theorem unitIndex_adjoin_I_sqrt_two :
    unitIndex (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)) = 1 := by
  obtain ⟨_, _, _, _, _, _, _, hherg⟩ := cmBiquadratic_herglotz (d := 2) (r := Real.sqrt 2)
    Int.prime_two.squarefree (by omega) (Real.sq_sqrt (by norm_num))
    (Rat.isSquare_intCast_iff.not.mpr Int.prime_two.not_isSquare)
    (by rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; omega)
  rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega), torsionOrder_adjoin_I_sqrt_two,
    classNumber_adjoin_I_sqrt_two, classNumber_adjoin_I_mul_sqrt_two] at hherg
  norm_num at hherg; omega

/-! ### 4. Worked evaluation on $\mathbb{Q}(i, \sqrt{3}) = \mathbb{Q}(\zeta_{12})$ and
torsion-minimal witness ( (c)(iv)) -/

private lemma finrank_adjoin_I_sqrt_three :
    finrank ℚ (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) = 4 := by
  simpa using finrank_adjoin_I_sqrt_prime 3 Nat.prime_three

/-- **Identification $\mathbb{Q}(i, \sqrt{3}) = \mathbb{Q}(\zeta_{12})$ inside $\mathbb{C}$.** -/
theorem adjoin_I_sqrt_three_eq_adjoin_exp_twelve :
    adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ) =
      adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 12)} := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12)
  have hζ : IsPrimitiveRoot ζ 12 := by simpa using Complex.isPrimitiveRoot_exp 12 (by norm_num)
  have : IsCyclotomicExtension {12} ℚ (adjoin ℚ {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ (adjoin ℚ {ζ}) :=
    IsCyclotomicExtension.finiteDimensional {12} ℚ (adjoin ℚ {ζ})
  apply IntermediateField.eq_of_le_of_finrank_eq
  · rw [adjoin_le_iff]; rintro z (rfl | rfl)
    · exact mem_of_sq_eq_intCast (m := -1) (by norm_num) hζ
        (mem_adjoin_simple_self ℚ ζ) (by norm_num) (by simp [Complex.I_sq])
    · refine mem_of_sq_eq_intCast (m := 3) (by norm_num) hζ
        (mem_adjoin_simple_self ℚ ζ) (by norm_num) ?_
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [finrank_adjoin_I_sqrt_three, hζ.finrank_adjoin_eq_totient]; decide

/-- $\mathbb{Q}(i, \sqrt{3})$ is an `IsCyclotomicExtension {12}` of $\mathbb{Q}$. -/
noncomputable scoped instance isCyclotomicExtension_adjoin_I_sqrt_three :
    IsCyclotomicExtension {12} ℚ (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 12)) 12 := by
    simpa using Complex.isPrimitiveRoot_exp 12 (by norm_num)
  rw [adjoin_I_sqrt_three_eq_adjoin_exp_twelve]
  exact hζ.intermediateField_adjoin_isCyclotomicExtension ℚ

/-- $\mathbb{Q}(i, \sqrt{3})$ is a `NumberField`. -/
noncomputable scoped instance numberField_adjoin_I_sqrt_three :
    NumberField (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) :=
  IsCyclotomicExtension.numberField {12} ℚ _

/-- $\mathbb{Q}(i, \sqrt{3})$ is Galois over $\mathbb{Q}$. -/
scoped instance isGalois_adjoin_I_sqrt_three :
    IsGalois ℚ (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) :=
  IsCyclotomicExtension.isGalois {12} ℚ _

/-- $\mathrm{Gal}(\mathbb{Q}(i, \sqrt{3}) / \mathbb{Q})$ has exponent dividing $2$. -/
theorem aut_exponent_dvd_two_adjoin_I_sqrt_three :
    Monoid.exponent (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ) ≃ₐ[ℚ]
      adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) ∣ 2 := by
  have hrange : ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ) = Set.range (cmRoot ![3]) := by
    ext z; simp [range_cmRoot]
  rw [Monoid.exponent_eq_of_mulEquiv
    (AlgEquiv.autCongr (IntermediateField.equivOfEq (congrArg (adjoin ℚ) hrange)))]
  exact aut_exponent_dvd_two (cmRoot_sq ![3])

/-- The Eisenstein quadratic field $\mathbb{Q}(i\sqrt{3}) \subseteq \mathbb{C}$ has class number
$1$. -/
theorem classNumber_adjoin_I_mul_sqrt_three :
    let _ : NumberField ℚ⟮Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)⟯ :=
      numberField_adjoin_of_sq_eq (r := -3) (by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    classNumber ℚ⟮Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)⟯ = 1 :=
  classNumber_adjoin_sq_eq_one_of_le_nine Int.prime_three.squarefree.neg
    (by rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num :
      (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = algebraMap ℚ ℂ ((-3 : ℤ) : ℚ))
    (not_isSquare_of_neg (by norm_num))
    (by rw [fundamentalDiscriminant_of_mod_four_eq_one (by omega)]; omega)

/-- **Worked example ( (c)(iv)): $w(\mathbb{Q}(i, \sqrt{3})) =
12$.** -/
theorem torsionOrder_adjoin_I_sqrt_three :
    torsionOrder (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) = 12 := by
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 12)]; decide

private lemma adjoin_I_sqrt_three_herglotz_eval :
    unitIndex (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) = 2 ∧
      classNumber (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) = 1 := by
  obtain ⟨_, _, _, _, _, _, hQ_mem, hherg⟩ := cmBiquadratic_herglotz (d := 3) (r := Real.sqrt 3)
    Int.prime_three.squarefree (by omega) (Real.sq_sqrt (by norm_num))
    (Rat.isSquare_intCast_iff.not.mpr Int.prime_three.not_isSquare)
    (by rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; omega)
  rw [fundamentalDiscriminant_of_mod_four_eq_one (by omega), torsionOrder_adjoin_I_sqrt_three,
    classNumber_adjoin_I_mul_sqrt_three] at hherg; norm_num at hherg
  have hpos := classNumber_pos (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hQ_mem; omega

/-- **Worked example ( (c)(iv)): $Q(\mathbb{Q}(i, \sqrt{3})) =
2$.** -/
theorem unitIndex_adjoin_I_sqrt_three :
    unitIndex (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) = 2 :=
  adjoin_I_sqrt_three_herglotz_eval.1

/-- **Worked example ( (c)(iv)): $h(\mathbb{Q}(i, \sqrt{3})) =
1$.** -/
theorem classNumber_adjoin_I_sqrt_three :
    classNumber (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) = 1 :=
  adjoin_I_sqrt_three_herglotz_eval.2

/-- $\mathcal{O}_{\mathbb{Q}(i, \sqrt{3})}$ is a principal ideal domain. -/
theorem isPrincipalIdealRing_adjoin_I_sqrt_three :
    IsPrincipalIdealRing (𝓞 (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ))) :=
  classNumber_eq_one_iff.mp classNumber_adjoin_I_sqrt_three

/-- The explicit unit $\eta = \frac{(1 + \sqrt{3})(1 + i)}{2} \in \mathcal{O}_{\mathbb{Q}(i,
\sqrt{3})}^\times$, realizing $Q(\mathbb{Q}(i, \sqrt{3})) = 2$ via $\eta^2 = i(2 + \sqrt{3})$. -/
@[expose] noncomputable def unitAdjoinISqrtThree :
    (𝓞 (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)))ˣ :=
  let K := adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)
  let r3 : K := ⟨((Real.sqrt 3 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩
  let iK : K := ⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩
  let ζ : K := (r3 + iK) / 2
  have hr3_sq : r3 ^ 2 = 3 := Subtype.ext <| by
    change ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hiK_sq : iK ^ 2 = -1 := Subtype.ext (by simp [iK, Complex.I_sq])
  have hζ2 : ζ ^ 2 = (1 + r3 * iK) / 2 := by
    dsimp only [ζ]; linear_combination (1 / 4 : K) * hr3_sq + (1 / 4 : K) * hiK_sq
  have hζ_poly : ζ ^ 4 - ζ ^ 2 + 1 = 0 := by
    rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, hζ2]
    linear_combination (1 / 4 : K) * iK ^ 2 * hr3_sq + (3 / 4 : K) * hiK_sq
  let ζO : 𝓞 K := ⟨ζ, ⟨X ^ 4 - X ^ 2 + 1,
    by simpa using (by monicity! : ((X ^ 4 - X ^ 2) + C 1 : ℤ[X]).Monic),
    by simpa only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] using hζ_poly⟩⟩
  Units.mkOfMulEqOne (ζO + ζO ^ 2) (ζO - ζO ^ 2) <| by
    have hζO : ζO ^ 4 - ζO ^ 2 + 1 = 0 := RingOfIntegers.ext hζ_poly
    linear_combination -hζO

/-- Complex coercion formula for `unitAdjoinISqrtThree`. -/
@[simp, grind =] theorem coe_unitAdjoinISqrtThree :
    ((unitAdjoinISqrtThree : adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) : ℂ) =
      (1 + ((Real.sqrt 3 : ℝ) : ℂ)) * (1 + Complex.I) / 2 := by
  change (((unitAdjoinISqrtThree : 𝓞 (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ))) :
    adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) : ℂ) = _
  simp only [unitAdjoinISqrtThree, Units.val_mkOfMulEqOne]
  change (((Real.sqrt 3 : ℝ) : ℂ) + Complex.I) / 2 +
    ((((Real.sqrt 3 : ℝ) : ℂ) + Complex.I) / 2) ^ 2 = _
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linear_combination (1 / 4 : ℂ) * h3 + (1 / 4 : ℂ) * Complex.I_sq

/-- The square of $\eta = \frac{(1 + \sqrt{3})(1 + i)}{2}$ equals $i(2 + \sqrt{3})$. -/
theorem sq_coe_unitAdjoinISqrtThree : (((unitAdjoinISqrtThree ^ 2 :
      (𝓞 (adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)))ˣ) :
      adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) : ℂ) =
      Complex.I * (2 + ((Real.sqrt 3 : ℝ) : ℂ)) := by
  change ((unitAdjoinISqrtThree :
    adjoin ℚ ({Complex.I, ((Real.sqrt 3 : ℝ) : ℂ)} : Set ℂ)) : ℂ) ^ 2 = _
  rw [coe_unitAdjoinISqrtThree, div_pow, mul_pow,
    show (1 + Complex.I) ^ 2 = 2 * Complex.I by linear_combination Complex.I_sq]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linear_combination (1 / 2 : ℂ) * Complex.I * h3

/-- **Active `[Nontrivial]` witness (`K = \mathbb{Q}(\sqrt{-2}, \sqrt{3}) \subseteq \mathbb{C}`)**
for the torsion-minimal imaginary multiquadratic and Herglotz formulas. -/
theorem exists_torsionMinimal_imaginary_biquadratic_witness :
    ∃ (K : IntermediateField ℚ ℂ) (hfd : FiniteDimensional ℚ K) (hgal : IsGalois ℚ K),
      let _ : NumberField K := { to_finiteDimensional := hfd }
      have := hgal
      Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 ∧ finrank ℚ K = 4 ∧ IsTotallyComplex K ∧
      torsionOrder K = 2 ∧ (∀ x : K, x ^ 2 ≠ -1) ∧ (∀ x : K, x ^ 2 ≠ -3) ∧
      2 * classNumber K = unitIndex K * ∏ F ∈ quadraticSubfields ℚ K, classNumber F := by
  classical
  set r0 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ); set r1 : ℂ := Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)
  have hroot : ∀ i, (![r0, r1] : Fin 2 → ℂ) i ^ 2 = algebraMap ℚ ℂ ((![3, -2] : Fin 2 → ℚ) i) :=
    fun i ↦ by
      fin_cases i <;> simp [r0, r1, mul_pow, Complex.I_sq, ← Complex.ofReal_pow]
  let K : IntermediateField ℚ ℂ := adjoin ℚ (Set.range (![r0, r1] : Fin 2 → ℂ))
  have hfd : FiniteDimensional ℚ K := finiteDimensional_adjoin_range hroot
  have hgal : IsGalois ℚ K := isGalois hroot
  let _ : NumberField K := { to_finiteDimensional := hfd }
  let x : K := ⟨r0, subset_adjoin ℚ _ ⟨0, rfl⟩⟩; let y : K := ⟨r1, subset_adjoin ℚ _ ⟨1, rfl⟩⟩
  have hx : x ^ 2 = algebraMap ℚ K ((3 : ℤ) : ℚ) := Subtype.ext (hroot 0)
  have hy : y ^ 2 = algebraMap ℚ K ((-2 : ℤ) : ℚ) := Subtype.ext (hroot 1)
  have hxy : (x * y) ^ 2 = algebraMap ℚ K ((-6 : ℤ) : ℚ) := by
    rw [mul_pow, hx, hy, ← map_mul]; norm_num
  have hcomp : IsTotallyComplex K :=
    NumberField.isTotallyComplex_of_sq_ratCast_of_neg hy (by norm_num)
  let _ := hcomp
  have htop : ℚ⟮x, y⟯ = ⊤ := eq_top_iff.mpr fun ⟨z, hz⟩ _ ↦ by
    obtain ⟨u, hu_mem, hu_eq⟩ := (IntermediateField.mem_map _).mp
      (show z ∈ (ℚ⟮x, y⟯).map K.val by
        rw [adjoin_map, show K.val '' ({x, y} : Set K) = Set.range (![r0, r1] : Fin 2 → ℂ) by
          ext t; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by rintro ⟨_, rfl | rfl, rfl⟩ <;> simp [x, y],
            by rintro (rfl | rfl); exacts [⟨x, .inl rfl, rfl⟩, ⟨y, .inr rfl, rfl⟩]⟩]; exact hz)
    exact (Subtype.ext hu_eq : u = ⟨z, hz⟩) ▸ hu_mem
  have ha : ¬ IsSquare ((3 : ℤ) : ℚ) :=
    Rat.isSquare_intCast_iff.not.mpr Int.prime_three.not_isSquare
  obtain ⟨hdeg, hexp, hmem_iff, _, _, _⟩ := mem_quadraticSubfields_iff_of_adjoin_pair_eq_top
    hx hy ha (not_isSquare_of_neg (by norm_num)) (not_isSquare_of_neg (by norm_num)) htop
  have hsf6 : Squarefree (-6 : ℤ) :=
    (show (-6 : ℤ) = -(2 * 3) by norm_num) ▸ (squarefree_mul_iff.mpr
      ⟨(Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).isRelPrime,
        Int.prime_two.squarefree, Int.prime_three.squarefree⟩).neg
  have hwK : torsionOrder K = 2 := by
    rw [torsionOrder_eq_two_iff_forall_quadraticSubfields hexp]; intro F hF
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      ((mem_quadraticSubfields_iff F).mp hF)]
    rcases (hmem_iff F).mp hF with rfl | rfl | rfl
    · rw [discr_subfield_sq_int Int.prime_three.squarefree hx ha,
        fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; simp
    · rw [discr_subfield_sq_int Int.prime_two.squarefree.neg hy (not_isSquare_of_neg (by norm_num)),
        fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; simp
    · rw [discr_subfield_sq_int hsf6 hxy (not_isSquare_of_neg (by norm_num)),
        fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; simp
  obtain ⟨hno1, hno3⟩ := (torsionOrder_eq_two_iff_forall_sq_ne hexp).mp hwK
  exact ⟨K, hfd, hgal, hexp, hdeg, hcomp, hwK, hno1, hno3,
    herglotz_classNumber_of_isTotallyComplex_of_torsionOrder_eq_two hexp hdeg hwK⟩

end CMBiquadraticExamples

end TauCeti.Multiquadratic

end
