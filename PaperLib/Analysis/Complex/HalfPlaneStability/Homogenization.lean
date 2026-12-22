module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Polarization

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Borcea--Brändén--Liggett Nonnegative Homogenization

This module develops the Borcea--Brändén--Liggett homogenization theory for multivariate
upper-half-plane stable polynomials (`MvPolynomial.IsHalfPlaneStable`) and combines it with Walsh
multi-affine polarization (`PaperLib.Analysis.Complex.HalfPlaneStability.Polarization`):

1. **Single-variable homogenization (`MvPolynomial.optionHomogenize`)**: degree-`d` homogenization
   using `none : Option ι`, exact coefficient formula, projective scaling and boundary evaluation
   identities, and stability of the top homogeneous component
   (`MvPolynomial.IsHalfPlaneStable.homogeneousComponent_totalDegree`).
2. **Nonnegative homogenization**
   (`MvPolynomial.IsHalfPlaneStable.optionHomogenize_of_nonneg_coeff`):
   if `f : MvPolynomial ι ℝ` has nonnegative coefficients, half-plane stable complexification, and
   `f.totalDegree ≤ d`, then `(optionHomogenize d f).map (algebraMap ℝ ℂ)` is half-plane stable,
   proved via diagonal real-part positivity, root-free homotopy on `[0, 1]`, and Hurwitz closure.
3. **Combined multi-affine homogeneous lift**:
   `MvPolynomial.IsHalfPlaneStable.symmPolarize_optionHomogenize` and
   `MvPolynomial.IsHalfPlaneStable.map_symmPolarizeReal_optionHomogenize`, lifting any nonnegative
   real-coefficient half-plane stable polynomial of degree `≤ d` to a degree-`d` homogeneous
   polynomial multi-affine in `Fin d` with diagonal restitution.

## Main declarations

* Homogenization infrastructure: `optionHomogenize`, `coeff_optionHomogenize`,
  `map_optionHomogenize`, `rename_optionHomogenize`, `isHomogeneous_optionHomogenize`,
  `degreeOf_optionHomogenize_none_le`, `degreeOf_optionHomogenize_some_le`,
  `optionHomogenize_eq_mul_X_none_pow`, `eval_optionHomogenize_one`,
  `eval_optionHomogenize_of_ne_zero`, `eval_optionHomogenize_zero`.
* Stability theorems: `IsHalfPlaneStable.homogeneousComponent_totalDegree`,
  `IsHalfPlaneStable.optionHomogenize_of_nonneg_coeff`,
  `IsHalfPlaneStable.symmPolarize_optionHomogenize`,
  `IsHalfPlaneStable.map_symmPolarizeReal_optionHomogenize`.
* Witnesses and sharpness counterexamples:
  `not_isHalfPlaneStable_optionHomogenize_signed_witness`,
  `isHalfPlaneStable_symmPolarize_optionHomogenize_witness`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace MvPolynomial

/-! ### Borcea--Brändén--Liggett Nonnegative Homogenization -/

section OptionHomogenize

variable {ι : Type*}

private lemma option_none_notMem_range_some :
    (none : Option ι) ∉ Set.range (Option.some : ι → Option ι) := by
  rintro ⟨j, hj⟩; exact Option.some_ne_none j hj

private lemma optionFinsupp_decomp (s : Option ι →₀ ℕ) :
    s = (s.comapDomain Option.some (Option.some_injective ι).injOn).mapDomain Option.some +
      Finsupp.single none (s none) := by
  have h0 : ((s.comapDomain Option.some (Option.some_injective ι).injOn).mapDomain Option.some)
      none = 0 :=
    Finsupp.mapDomain_of_notMem_range _ none option_none_notMem_range_some
  ext (_ | i)
  · simp [h0]
  · simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)]

private lemma finsupp_degree_eq_weight_one {σ : Type*} (m : σ →₀ ℕ) :
    m.degree = Finsupp.weight 1 m :=
  DFunLike.congr_fun Finsupp.degree_eq_weight_one m

/-- Degree-`d` homogenization of `f : MvPolynomial ι R` using `none : Option ι` as the homogenizing
indeterminate. -/
noncomputable def optionHomogenize {R : Type*} [CommSemiring R] (d : ℕ)
    (f : MvPolynomial ι R) : MvPolynomial (Option ι) R :=
  ∑ j ∈ Finset.range (d + 1), homogeneousComponent j (rename Option.some f) * X none ^ (d - j)

theorem optionHomogenize_def {R : Type*} [CommSemiring R] (d : ℕ) (f : MvPolynomial ι R) :
    optionHomogenize d f =
      ∑ j ∈ Finset.range (d + 1),
        homogeneousComponent j (rename Option.some f) * X none ^ (d - j) := rfl

@[simp, grind =] theorem optionHomogenize_zero {R : Type*} [CommSemiring R] (d : ℕ) :
    optionHomogenize d (0 : MvPolynomial ι R) = 0 := by simp [optionHomogenize_def]

@[simp, grind =] theorem optionHomogenize_add {R : Type*} [CommSemiring R] (d : ℕ)
    (f g : MvPolynomial ι R) :
    optionHomogenize d (f + g) = optionHomogenize d f + optionHomogenize d g := by
  simp [optionHomogenize_def, add_mul, Finset.sum_add_distrib]

/-- Exact coefficient formula for `optionHomogenize`. -/
theorem coeff_optionHomogenize {R : Type*} [CommSemiring R] (d : ℕ) (f : MvPolynomial ι R)
    (s : Option ι →₀ ℕ) :
    (optionHomogenize d f).coeff s =
      if s.degree = d then
        f.coeff (s.comapDomain Option.some (Option.some_injective ι).injOn)
      else 0 := by
  classical
  rw [optionHomogenize_def, coeff_sum]
  set m := s.comapDomain Option.some (Option.some_injective ι).injOn
  have hs_deg : s.degree = m.degree + s none := by
    have hd := congrArg Finsupp.degree (optionFinsupp_decomp s)
    rwa [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single] at hd
  have hterm : ∀ j : ℕ,
      (homogeneousComponent j (rename Option.some f) * X none ^ (d - j)).coeff s =
        if m.degree = j ∧ s none = d - j then f.coeff m else 0 := fun j ↦ by
    rw [← rename_homogeneousComponent]
    set g := homogeneousComponent j f
    conv_lhs => rw [← g.support_sum_monomial_coeff, map_sum, Finset.sum_mul]
    simp_rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    rw [coeff_sum]
    have hmon_eq : ∀ u : ι →₀ ℕ,
        s = u.mapDomain Option.some + Finsupp.single none (d - j) ↔
          u = m ∧ s none = d - j := fun u ↦
      ⟨fun h ↦ ⟨by ext i; simpa [Finsupp.mapDomain_apply_of_injective (Option.some_injective ι),
          Finsupp.single_eq_of_ne (Option.some_ne_none i), m] using congrArg (· (some i)) h.symm,
        by have h0 := Finsupp.mapDomain_of_notMem_range u none option_none_notMem_range_some
           simpa [h0] using congrArg (· none) h⟩,
       fun ⟨hu_eq, hsn⟩ ↦ by rw [hu_eq, ← hsn]; exact optionFinsupp_decomp s⟩
    have hsum_u : ∀ u ∈ g.support,
        (monomial (u.mapDomain Option.some + Finsupp.single none (d - j)) (g.coeff u)).coeff s =
          if u = m then (if s none = d - j then g.coeff m else 0) else 0 := fun u _ ↦ by
      rw [coeff_monomial]
      by_cases hu : u = m
      · subst hu
        by_cases hsn : s none = d - j
        · rw [ite_eq_left (hmon_eq m |>.mpr ⟨rfl, hsn⟩), ite_eq_left rfl, ite_eq_left hsn]
        · rw [ite_eq_right (fun h ↦ hsn (hmon_eq m |>.mp h).2), ite_eq_left rfl, ite_eq_right hsn]
      · rw [ite_eq_right (fun h ↦ hu (hmon_eq u |>.mp h).1), ite_eq_right hu]
    rw [Finset.sum_congr rfl hsum_u, Finset.sum_ite_eq']
    have hgm : g.coeff m = if m.degree = j then f.coeff m else 0 :=
      coeff_homogeneousComponent j f m
    by_cases hmem : m ∈ g.support
    · rw [ite_eq_left hmem, hgm]
      by_cases hsn : s none = d - j <;> by_cases hmj : m.degree = j <;> simp [hsn, hmj]
    · rw [ite_eq_right hmem]
      have hg0 : g.coeff m = 0 := notMem_support_iff.mp hmem
      rw [hgm] at hg0
      by_cases hmj : m.degree = j <;> [rw [ite_eq_left hmj] at hg0; skip] <;> simp [*]
  simp_rw [hterm]
  split_ifs with hsd
  · have hmem_range : m.degree ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hcongr : ∀ j ∈ Finset.range (d + 1),
        (if m.degree = j ∧ s none = d - j then f.coeff m else 0) =
          if j = m.degree then f.coeff m else 0 := fun j _ ↦ by
      have : s none = d - m.degree := by omega
      by_cases hj : j = m.degree <;> [subst hj; skip] <;> simp [*, Ne.symm]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq', ite_eq_left hmem_range]
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun ⟨hmj, hsn⟩ ↦ hsd ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega

/-- `optionHomogenize` commutes with ring homomorphisms on coefficients. -/
@[simp, grind =] theorem map_optionHomogenize {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (d : ℕ) (f : MvPolynomial ι R) :
    (optionHomogenize d f).map φ = optionHomogenize d (f.map φ) := by
  ext s; simp only [coeff_map, coeff_optionHomogenize]; split_ifs <;> simp

/-- `optionHomogenize` commutes with `rename` on variables. -/
theorem rename_optionHomogenize {κ R : Type*} [CommSemiring R] (φ : ι → κ) (d : ℕ)
    (f : MvPolynomial ι R) :
    rename (Option.map φ) (optionHomogenize d f) = optionHomogenize d (rename φ f) := by
  rw [optionHomogenize_def, optionHomogenize_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, rename_X, Option.map_none, rename_homogeneousComponent, rename_rename,
    rename_rename]
  rfl

/-- `optionHomogenize d f` is always homogeneous of total degree `d`. -/
theorem isHomogeneous_optionHomogenize {R : Type*} [CommSemiring R] (d : ℕ)
    (f : MvPolynomial ι R) : (optionHomogenize d f).IsHomogeneous d := by
  intro s hs
  rw [coeff_optionHomogenize] at hs
  split_ifs at hs with hsd
  · exact (finsupp_degree_eq_weight_one s).symm.trans hsd
  · exact absurd rfl hs

/-- Coordinate degree of `optionHomogenize d f` in `none` is at most `d`. -/
theorem degreeOf_optionHomogenize_none_le {R : Type*} [CommSemiring R] (d : ℕ)
    (f : MvPolynomial ι R) : (optionHomogenize d f).degreeOf none ≤ d :=
  (degreeOf_le_totalDegree _ none).trans (isHomogeneous_optionHomogenize d f).totalDegree_le

/-- Coordinate degree of `optionHomogenize d f` in `some i` is at most `f.degreeOf i`. -/
theorem degreeOf_optionHomogenize_some_le {R : Type*} [CommSemiring R] (d : ℕ)
    (f : MvPolynomial ι R) (i : ι) :
    (optionHomogenize d f).degreeOf (some i) ≤ f.degreeOf i := by
  classical
  refine degreeOf_le_iff.mpr fun s hs ↦ ?_
  rw [mem_support_iff, coeff_optionHomogenize] at hs
  split_ifs at hs with hsd
  · exact monomial_le_degreeOf i (mem_support_iff.mpr hs)
  · exact absurd rfl hs

/-- Increasing the target degree from `d'` to `d` (when `f.totalDegree ≤ d' ≤ d`) multiplies
`optionHomogenize` by `X none ^ (d - d')`. -/
theorem optionHomogenize_eq_mul_X_none_pow {R : Type*} [CommSemiring R] {d' d : ℕ}
    {f : MvPolynomial ι R} (hf : f.totalDegree ≤ d') (hd : d' ≤ d) :
    optionHomogenize d f = optionHomogenize d' f * X none ^ (d - d') := by
  classical
  ext s
  set m := s.comapDomain Option.some (Option.some_injective ι).injOn
  have hs_deg : s.degree = m.degree + s none := by
    have h := congrArg Finsupp.degree (optionFinsupp_decomp s)
    rwa [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single] at h
  rw [coeff_optionHomogenize]
  set H' := optionHomogenize d' f
  conv_rhs => rw [← H'.support_sum_monomial_coeff, Finset.sum_mul]
  simp_rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [coeff_sum]
  by_cases hsn : d - d' ≤ s none
  · set s' : Option ι →₀ ℕ := m.mapDomain Option.some + Finsupp.single none (s none - (d - d'))
    have hs'_some : ∀ i, s' (some i) = s (some i) := fun i ↦ by
      simp [s', Finsupp.mapDomain_apply_of_injective (Option.some_injective ι),
        Finsupp.single_eq_of_ne (Option.some_ne_none i), m]
    have hs'_none : s' none = s none - (d - d') := by
      simp [s', Finsupp.mapDomain_of_notMem_range m none option_none_notMem_range_some]
    have hs'_comap : s'.comapDomain Option.some (Option.some_injective ι).injOn = m := by
      ext i; exact hs'_some i
    have hs'_deg : s'.degree = m.degree + (s none - (d - d')) := by
      change (m.mapDomain Option.some + Finsupp.single none (s none - (d - d'))).degree = _
      rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    have heq_u : ∀ u : Option ι →₀ ℕ, u + Finsupp.single none (d - d') = s ↔ u = s' := fun u ↦
      ⟨fun hu ↦ by
        ext (_ | i)
        · have hn := congrArg (· none) hu
          simp only [add_apply, Finsupp.single_eq_same] at hn; rw [hs'_none]; omega
        · simpa [Finsupp.single_eq_of_ne (Option.some_ne_none i), hs'_some] using
            congrArg (· (some i)) hu,
       fun hu_eq ↦ by
        rw [hu_eq]; ext (_ | i)
        · rw [add_apply, hs'_none, Finsupp.single_eq_same]; omega
        · rw [add_apply, hs'_some, Finsupp.single_eq_of_ne (Option.some_ne_none i),
            add_zero]⟩
    have hcongr : ∀ u ∈ H'.support,
        (monomial (u + Finsupp.single none (d - d')) (H'.coeff u)).coeff s =
          if u = s' then H'.coeff s' else 0 := fun u _ ↦ by
      rw [coeff_monomial]
      by_cases hu : u = s'
      · subst hu; rw [ite_eq_left (heq_u s' |>.mpr rfl).symm, ite_eq_left rfl]
      · rw [ite_eq_right (fun h ↦ hu ((heq_u u).mp h.symm)), ite_eq_right hu]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    have hH'_coeff : H'.coeff s' = if s'.degree = d' then f.coeff m else 0 := by
      rw [coeff_optionHomogenize, hs'_comap]
    have hdeg_iff : s'.degree = d' ↔ s.degree = d := by omega
    by_cases hsd : s.degree = d
    · rw [ite_eq_left hsd]
      by_cases hmem : s' ∈ H'.support
      · rw [ite_eq_left hmem, hH'_coeff, ite_eq_left (hdeg_iff.mpr hsd)]
      · rw [ite_eq_right hmem]
        have h0 := notMem_support_iff.mp hmem
        rwa [hH'_coeff, ite_eq_left (hdeg_iff.mpr hsd)] at h0
    · rw [ite_eq_right hsd]
      by_cases hmem : s' ∈ H'.support <;> [rw [ite_eq_left hmem, hH'_coeff,
        ite_eq_right (mt hdeg_iff.mp hsd)]; rw [ite_eq_right hmem]]
  · have hsum0 : ∑ u ∈ H'.support,
        (monomial (u + Finsupp.single none (d - d')) (H'.coeff u)).coeff s = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        rw [coeff_monomial]; refine ite_eq_right fun hu ↦ hsn ?_
        have hn := congrArg (· none) hu
        simp only [add_apply, Finsupp.single_eq_same] at hn; omega
    rw [hsum0]
    split_ifs with hsd
    · have hm_gt : f.totalDegree < ∑ i ∈ m.support, m i := by
        have : f.totalDegree < m.degree := by omega
        rwa [Finsupp.degree_apply] at this
      exact coeff_eq_zero_of_totalDegree_lt hm_gt
    · rfl

/-- Dehomogenization at `X none = 1` restores `f` when `f.totalDegree ≤ d`. -/
@[simp] theorem eval_optionHomogenize_one {R : Type*} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial ι R} (hdeg : f.totalDegree ≤ d) (x : ι → R) :
    eval (Option.elim' 1 x) (optionHomogenize d f) = eval x f := by
  have hsum_comp : ∑ j ∈ Finset.range (d + 1), homogeneousComponent j f = f := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg))]
    · exact sum_homogeneousComponent f
    · intro j _ hj; exact homogeneousComponent_eq_zero j f (by simp at hj; omega)
  have hopt_some : Option.elim' 1 x ∘ Option.some = x := by ext i; rfl
  rw [optionHomogenize_def, map_sum]
  have hcongr : ∀ j ∈ Finset.range (d + 1),
      eval (Option.elim' 1 x) (homogeneousComponent j (rename Option.some f) * X none ^ (d - j)) =
        eval x (homogeneousComponent j f) := fun j _ ↦ by
    rw [← rename_homogeneousComponent, map_mul, eval_rename, hopt_some, map_pow, eval_X,
      Option.elim'_none, one_pow, mul_one]
  rw [Finset.sum_congr rfl hcongr, ← map_sum, hsum_comp]

/-- Projective scaling identity `optionHomogenize d f (w, x) = w ^ d * f(w⁻¹ • x)` over any field
when `f.totalDegree ≤ d` and `w ≠ 0`. -/
theorem eval_optionHomogenize_of_ne_zero {K : Type*} [Field K] {d : ℕ} {f : MvPolynomial ι K}
    (hdeg : f.totalDegree ≤ d) (x : ι → K) {w : K} (hw : w ≠ 0) :
    eval (Option.elim' w x) (optionHomogenize d f) = w ^ d * eval (fun i ↦ x i / w) f := by
  have hsum_comp : ∑ j ∈ Finset.range (d + 1), homogeneousComponent j f = f := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg))]
    · exact sum_homogeneousComponent f
    · intro j _ hj; exact homogeneousComponent_eq_zero j f (by simp at hj; omega)
  have hopt_some : Option.elim' w x ∘ Option.some = x := by ext i; rfl
  have hhom_scale : ∀ (j : ℕ) (g : MvPolynomial ι K), g.IsHomogeneous j →
      w ^ j * eval (fun i ↦ x i / w) g = eval x g := fun j g hg ↦ by
    rw [← g.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : ∑ i ∈ m.support, m i = j := by
      simpa [Finsupp.degree_apply] using
        (finsupp_degree_eq_weight_one m).trans (hg (mem_support_iff.mp hm))
    rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
    have hprod_div : (∏ i ∈ m.support, (x i / w) ^ m i) =
        (∏ i ∈ m.support, x i ^ m i) * (w⁻¹) ^ j := by
      simp_rw [div_eq_mul_inv, mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hmj]
    rw [hprod_div, show w ^ j * (g.coeff m * ((∏ i ∈ m.support, x i ^ m i) * (w⁻¹) ^ j)) =
      g.coeff m * (∏ i ∈ m.support, x i ^ m i) * ((w * w⁻¹) ^ j) by rw [mul_pow]; ring,
      mul_inv_cancel₀ hw, one_pow, mul_one]
  rw [optionHomogenize_def, map_sum]
  conv_rhs => rw [← hsum_comp, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← rename_homogeneousComponent, map_mul, eval_rename, hopt_some, map_pow, eval_X,
    Option.elim'_none, ← hhom_scale j _ (homogeneousComponent_isHomogeneous j f),
    show w ^ d = w ^ (d - j) * w ^ j by rw [← pow_add, Nat.sub_add_cancel hj_le]]
  ring

/-- Boundary evaluation at `X none = 0` extracts the degree-`d` homogeneous component. -/
@[simp] theorem eval_optionHomogenize_zero {R : Type*} [CommSemiring R] (d : ℕ)
    (f : MvPolynomial ι R) (x : ι → R) :
    eval (Option.elim' 0 x) (optionHomogenize d f) = eval x (homogeneousComponent d f) := by
  have hopt_some : Option.elim' 0 x ∘ Option.some = x := by ext i; rfl
  rw [optionHomogenize_def, Finset.sum_range_succ, map_add]
  have hzero_part : eval (Option.elim' 0 x)
      (∑ j ∈ Finset.range d, homogeneousComponent j (rename Option.some f) * X none ^ (d - j)) =
      0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < d := Finset.mem_range.mp hj
    rw [map_mul, map_pow, eval_X, Option.elim'_none, zero_pow (by omega), mul_zero]
  rw [hzero_part, zero_add, Nat.sub_self, pow_zero, mul_one, ← rename_homogeneousComponent,
    eval_rename, hopt_some]

/-- **Top homogeneous component stability.**
If `F : MvPolynomial ι ℂ` is half-plane stable, then its top homogeneous component
`homogeneousComponent F.totalDegree F` is half-plane stable. -/
theorem IsHalfPlaneStable.homogeneousComponent_totalDegree {F : MvPolynomial ι ℂ}
    (hF : F.IsHalfPlaneStable) : (homogeneousComponent F.totalDegree F).IsHalfPlaneStable := by
  have heq : MvPolynomial.realWeightInitialForm (fun _ : ι ↦ (1 : ℝ)) F =
      homogeneousComponent F.totalDegree F := by
    have hnat := realWeightInitialForm_natCast (1 : ι → ℕ) F
    simp only [Pi.one_apply, Nat.cast_one] at hnat
    rw [hnat]
    ext m
    rw [coeff_weightInitialForm, coeff_homogeneousComponent, weightedTotalDegree_one,
      ← finsupp_degree_eq_weight_one]
  rw [← heq]
  exact hF.realWeightInitialForm (fun _ ↦ 1)

private lemma totalDegree_map_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree = p.totalDegree := by
  simp [totalDegree, support_map_of_injective p hφ]

private lemma totalDegree_rename_of_injective {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (rename f p).totalDegree = p.totalDegree := by
  simpa [weightedTotalDegree_one] using
    weightedTotalDegree_rename_of_injective (w := (1 : τ → ℕ)) (P := p) hf

private lemma conj_eval_map_real {σ : Type*} (P : MvPolynomial σ ℝ) (z : σ → ℂ) :
    starRingEnd ℂ (eval z (P.map (algebraMap ℝ ℂ))) =
      eval (fun u ↦ starRingEnd ℂ (z u)) (P.map (algebraMap ℝ ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]
  | mul_X p u hp => rw [map_mul, map_X, map_mul, eval_X, map_mul, hp, map_mul, eval_X]

private lemma eval_aeval_const_X_real {σ : Type*} (q : MvPolynomial σ ℝ) (x : ℝ) :
    (aeval (fun _ : σ ↦ (Polynomial.X : Polynomial ℝ)) q).eval x = eval (fun _ : σ ↦ x) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q₁ q₂ h1 h2 => rw [map_add, Polynomial.eval_add, h1, h2, map_add]
  | mul_X q u h =>
    rw [map_mul, aeval_X, Polynomial.eval_mul, h, Polynomial.eval_X, map_mul, eval_X]

private lemma eval_map_aeval_const_X {σ : Type*} (q : MvPolynomial σ ℝ) (ζ : ℂ) :
    ((aeval (fun _ : σ ↦ (Polynomial.X : Polynomial ℝ)) q).map (algebraMap ℝ ℂ)).eval ζ =
      eval (fun _ : σ ↦ ζ) (q.map (algebraMap ℝ ℂ)) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q₁ q₂ h1 h2 =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, h1, h2, map_add, map_add]
  | mul_X q u h =>
    rw [map_mul, aeval_X, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, h,
      Polynomial.eval_X, map_mul, map_X, map_mul, eval_X]

private lemma cauchy_root_bound {p : Polynomial ℂ} {d : ℕ} {a : ℝ} (hd : 1 ≤ d) (ha : 0 < a)
    (hdeg : p.natDegree = d) (hlead : p.coeff d = (a : ℂ)) {w : ℂ} (hw : p.eval w = 0) :
    ‖w‖ ≤ 1 + (∑ k ∈ Finset.range d, ‖p.coeff k‖) / a := by
  have hsum_nonneg : 0 ≤ (∑ k ∈ Finset.range d, ‖p.coeff k‖) / a :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ha.le
  by_cases hw1 : ‖w‖ ≤ 1
  · linarith
  · push Not at hw1
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead] at hw
    have heq : (a : ℂ) * w ^ d = -(∑ k ∈ Finset.range d, p.coeff k * w ^ k) :=
      eq_neg_of_add_eq_zero_right hw
    have hnorm_lhs : ‖(a : ℂ) * w ^ d‖ = (a * ‖w‖) * ‖w‖ ^ (d - 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, norm_pow]
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one, ← mul_assoc]
    have hnorm_rhs : ‖-(∑ k ∈ Finset.range d, p.coeff k * w ^ k)‖ ≤
        (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖w‖ ^ (d - 1) := by
      rw [norm_neg, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hw1.le (by have := Finset.mem_range.mp hk; omega)) (norm_nonneg _)
    have haw : a * ‖w‖ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ :=
      le_of_mul_le_mul_right (hnorm_lhs ▸ heq ▸ hnorm_rhs) (pow_pos (by linarith) _)
    linarith [(le_div_iff₀' ha).mpr haw]

private lemma isHalfPlaneStable_optionHomogenize_of_pos_const {f : MvPolynomial ι ℝ}
    (hf : (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable) (hnn : ∀ m, 0 ≤ f.coeff m)
    (hd_pos : 1 ≤ f.totalDegree) (hc0 : 0 < f.coeff 0) :
    ((optionHomogenize f.totalDegree f).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  classical
  set d := f.totalDegree
  set F : MvPolynomial ι ℂ := f.map (algebraMap ℝ ℂ)
  have hF_deg : F.totalDegree = d := totalDegree_map_of_injective Complex.ofReal_injective f
  set H : MvPolynomial (Option ι) ℂ := (optionHomogenize d f).map (algebraMap ℝ ℂ)
  have hH_eq : H = optionHomogenize d F := map_optionHomogenize (algebraMap ℝ ℂ) d f
  refine isHalfPlaneStable_iff_forall.mpr fun w₀ hw₀ ↦ ?_
  set w_pt : ℂ := w₀ none
  set z : ι → ℂ := w₀ ∘ Option.some
  have hw_im : 0 < w_pt.im := hw₀ none
  have hz_im : ∀ i : ι, 0 < (z i).im := fun i ↦ hw₀ (some i)
  rw [show w₀ = Option.elim' w_pt z by ext (_ | _) <;> rfl]
  let z_path (s : ℝ) (i : ι) : ℂ := ((1 - s : ℝ) : ℂ) * Complex.I + (s : ℂ) * z i
  have hz_path_cont : Continuous z_path := continuous_pi fun i ↦ by fun_prop
  have hz_path_im : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ i : ι, 0 < (z_path s i).im := by
    intro s ⟨hs0, hs1⟩ i
    simp only [z_path, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · linarith
    · nlinarith [mul_pos hs_pos (hz_im i)]
  let R_poly (s : ℝ) : Polynomial ℂ :=
    ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (eval (z_path s) (homogeneousComponent j F)) * Polynomial.X ^ (d - j)
  have hR_eval : ∀ (s : ℝ) (ζ : ℂ),
      (R_poly s).eval ζ = eval (Option.elim' ζ (z_path s)) H := fun s ζ ↦ by
    have hopt_some : Option.elim' ζ (z_path s) ∘ Option.some = z_path s := by ext i; rfl
    rw [hH_eq, optionHomogenize_def, map_sum, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [← rename_homogeneousComponent, eval_rename, hopt_some]
  have hR_coeff : ∀ (s : ℝ) (k : ℕ),
      (R_poly s).coeff k =
        if k ≤ d then eval (z_path s) (homogeneousComponent (d - k) F) else 0 := fun s k ↦ by
    dsimp [R_poly]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkd : k ≤ d
    · rw [ite_eq_left hkd]
      have hmem : d - k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      have hcongr : ∀ j ∈ Finset.range (d + 1),
          eval (z_path s) (homogeneousComponent j F) * (if k = d - j then (1 : ℂ) else 0) =
            if j = d - k then eval (z_path s) (homogeneousComponent (d - k) F) else 0 := by
        intro j hj
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjk : j = d - k
        · subst hjk; rw [show d - (d - k) = k by omega]; simp
        · rw [ite_eq_right (by omega : k ≠ d - j), mul_zero, ite_eq_right hjk]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq', ite_eq_left hmem]
    · rw [ite_eq_right hkd]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [ite_eq_right (by omega : k ≠ d - j), mul_zero]
  have hR_coeff_cont : ∀ k : ℕ, Continuous fun s : ℝ ↦ (R_poly s).coeff k := fun k ↦ by
    simp_rw [hR_coeff]
    by_cases hkd : k ≤ d <;> simp only [hkd, ↓reduceIte]
    · exact (MvPolynomial.continuous_eval (homogeneousComponent (d - k) F)).comp hz_path_cont
    · exact continuous_const
  have hR_lead : ∀ s : ℝ, (R_poly s).coeff d = (f.coeff 0 : ℂ) := fun s ↦ by
    rw [hR_coeff, ite_eq_left le_rfl, Nat.sub_self, homogeneousComponent_zero, eval_C]
    simp [F, coeff_map]
  have hR_deg : ∀ s : ℝ, (R_poly s).natDegree = d := fun s ↦
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hR_coeff, ite_eq_right (by omega)])
      (by rw [hR_lead]; exact Complex.ofReal_ne_zero.mpr hc0.ne')
  have hR_real_ne : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ r : ℝ, (R_poly s).eval (r : ℂ) ≠ 0 := by
    intro s hs r
    rw [hR_eval]
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · intro h0
      have hconj := conj_eval_map_real (optionHomogenize d f) (Option.elim' (r : ℂ) (z_path s))
      change starRingEnd ℂ (eval (Option.elim' (r : ℂ) (z_path s)) H) =
        eval (fun u ↦ starRingEnd ℂ (Option.elim' (r : ℂ) (z_path s) u)) H at hconj
      have hfun_eq : (fun u : Option ι ↦ starRingEnd ℂ (Option.elim' (r : ℂ) (z_path s) u)) =
          Option.elim' (r : ℂ) (fun i ↦ starRingEnd ℂ (z_path s i)) := by
        ext (_ | _) <;> simp
      rw [h0, map_zero, hfun_eq, hH_eq, eval_optionHomogenize_of_ne_zero hF_deg.le _
        (Complex.ofReal_ne_zero.mpr hr_neg.ne)] at hconj
      refine mul_ne_zero (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hr_neg.ne))
        (hf.eval_ne_zero fun i ↦ ?_) hconj.symm
      rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im,
        zero_mul, add_zero]
      nlinarith [inv_lt_zero.mpr hr_neg, hz_path_im hs i]
    · rw [Complex.ofReal_zero, hH_eq, eval_optionHomogenize_zero, ← hF_deg]
      exact hf.homogeneousComponent_totalDegree.eval_ne_zero (hz_path_im hs)
    · rw [hH_eq, eval_optionHomogenize_of_ne_zero hF_deg.le _
        (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
      refine mul_ne_zero (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
        (hf.eval_ne_zero fun i ↦ ?_)
      rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (inv_pos.mpr hr_pos) (hz_path_im hs i)
  have hR0_stable : (R_poly 0).IsHalfPlaneStable := by
    let p_diag : Polynomial ℝ := aeval (fun _ : ι ↦ (Polynomial.X : Polynomial ℝ)) f
    let p_C : Polynomial ℂ := p_diag.map (algebraMap ℝ ℂ)
    have hp_eval_C : ∀ ζ : ℂ, p_C.eval ζ = eval (fun _ : ι ↦ ζ) F := eval_map_aeval_const_X f
    have hp_C_stable : p_C.IsHalfPlaneStable :=
      Polynomial.isHalfPlaneStable_iff_forall.mpr fun ζ hζ ↦ by
        rw [hp_eval_C]; exact hf.eval_ne_zero fun _ ↦ hζ
    have hp_real_pos : ∀ x : ℝ, 0 ≤ x → 0 < p_diag.eval x := fun x hx ↦ by
      rw [show p_diag.eval x = eval (fun _ : ι ↦ x) f from eval_aeval_const_X_real f x, eval_eq]
      have h0_mem : (0 : ι →₀ ℕ) ∈ f.support := mem_support_iff.mpr hc0.ne'
      exact lt_of_lt_of_le (by simpa using hc0) (Finset.single_le_sum
        (f := fun m : ι →₀ ℕ ↦ f.coeff m * ∏ i ∈ m.support, x ^ m i)
        (fun m _ ↦ mul_nonneg (hnn m) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hx _)) h0_mem)
    have hp_C_re_pos : ∀ ζ : ℂ, 0 < ζ.re → p_C.eval ζ ≠ 0 := fun ζ hζ hp0 ↦ by
      have him0 : ζ.im = 0 := hp_C_stable.roots_im_eq_zero_of_real ζ
        ((Polynomial.mem_roots hp_C_stable.ne_zero).mpr hp0)
      have hreal_ev : p_C.eval (ζ.re : ℂ) = ((p_diag.eval ζ.re : ℝ) : ℂ) := by
        dsimp [p_C]
        induction p_diag using Polynomial.induction_on' with
        | add p q hp hq => simp [Polynomial.map_add, hp, hq]
        | monomial n a => simp
      rw [show ζ = (ζ.re : ℂ) from Complex.ext rfl (by simp [him0]), hreal_ev] at hp0
      exact (hp_real_pos ζ.re hζ.le).ne' (Complex.ofReal_eq_zero.mp hp0)
    refine Polynomial.isHalfPlaneStable_iff_forall.mpr fun ζ hζ ↦ ?_
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; simp at hζ
    rw [hR_eval, show z_path 0 = fun _ : ι ↦ Complex.I by ext i; simp [z_path], hH_eq,
      eval_optionHomogenize_of_ne_zero hF_deg.le _ hζ_ne, ← hp_eval_C]
    refine mul_ne_zero (pow_ne_zero d hζ_ne) (hp_C_re_pos _ ?_)
    rw [div_eq_mul_inv]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im,
      zero_mul, one_mul, zero_sub, neg_div, neg_neg]
    exact div_pos hζ (Complex.normSq_pos.mpr hζ_ne)
  set A : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | (R_poly s).IsHalfPlaneStable}
  set B : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ¬ (R_poly s).IsHalfPlaneStable}
  have hA_closed : IsClosed A := by
    refine IsSeqClosed.isClosed fun u s hu hus ↦ ⟨isClosed_Icc.mem_of_tendsto hus
      (Eventually.of_forall fun n ↦ (hu n).1), ?_⟩
    let M (t : ℝ) : MvPolynomial (Fin 1) ℂ := (uniqueAlgEquiv ℂ (Fin 1)).symm (R_poly t)
    have hM_deg : ∀ᶠ n in atTop, (M (u n)).totalDegree ≤ d := Eventually.of_forall fun n ↦ by
      rw [totalDegree]; refine Finset.sup_le fun m hm ↦ ?_
      rw [mem_support_iff, coeff_uniqueAlgEquiv_symm] at hm
      have hm_sum : (m.sum fun _ e ↦ e) = m default := by
        rw [Finsupp.unique_single m, Finsupp.sum_single_index rfl, Finsupp.single_eq_same]
      exact hm_sum ▸ (Polynomial.le_natDegree_of_ne_zero hm).trans (hR_deg (u n)).le
    have hM_coeff : ∀ m : Fin 1 →₀ ℕ,
        Tendsto (fun n ↦ (M (u n)).coeff m) atTop (𝓝 ((M s).coeff m)) := fun m ↦ by
      simp_rw [M, coeff_uniqueAlgEquiv_symm]
      exact (hR_coeff_cont (m default)).tendsto s |>.comp hus
    have hM_stab : ∃ᶠ n in atTop, (M (u n)).IsHalfPlaneStable :=
      (Eventually.of_forall fun n ↦ (isHalfPlaneStable_unique_symm_iff (R_poly (u n))).mpr
        (hu n).2).frequently
    rcases eq_zero_or_isHalfPlaneStable_of_totalDegree_le hM_deg hM_coeff hM_stab with h0 | hstab
    · exfalso
      have hcoeff0 :=
        congrArg (fun P : MvPolynomial (Fin 1) ℂ ↦ P.coeff (Finsupp.single default d)) h0
      rw [coeff_uniqueAlgEquiv_symm, Finsupp.single_eq_same, hR_lead] at hcoeff0
      exact hc0.ne' (Complex.ofReal_eq_zero.mp (by simpa using hcoeff0))
    · exact (isHalfPlaneStable_unique_symm_iff (R_poly s)).mp hstab
  have hB_closed : IsClosed B := by
    refine IsSeqClosed.isClosed fun u s hu hus ↦ ?_
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hus
      (Eventually.of_forall fun n ↦ (hu n).1)
    refine ⟨hs_mem, fun hs_stab ↦ ?_⟩
    have hroot : ∀ n : ℕ, ∃ ζ : ℂ, 0 < ζ.im ∧ (R_poly (u n)).eval ζ = 0 := fun n ↦ by
      by_contra hall; push Not at hall
      exact (hu n).2 (Polynomial.isHalfPlaneStable_iff_forall.mpr hall)
    choose ζ hζ_im hζ_eval using hroot
    set C_fun : ℝ → ℝ := fun t ↦ 1 + (∑ k ∈ Finset.range d, ‖(R_poly t).coeff k‖) / f.coeff 0
    have hC_cont : Continuous C_fun :=
      continuous_const.add ((continuous_finsetSum _ fun k _ ↦ (hR_coeff_cont k).norm).div_const _)
    obtain ⟨B_max, hB_max⟩ := isCompact_Icc.exists_bound_of_continuousOn hC_cont.continuousOn
    have hζ_mem : ∀ n : ℕ, ζ n ∈ Metric.closedBall (0 : ℂ) B_max := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (cauchy_root_bound hd_pos hc0 (hR_deg (u n)) (hR_lead (u n)) (hζ_eval n)).trans
        ((le_abs_self (C_fun (u n))).trans
          (by simpa [Real.norm_eq_abs] using hB_max (u n) (hu n).1))
    obtain ⟨ζ₀, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) B_max).tendsto_subseq hζ_mem
    have hζ₀_im : 0 ≤ ζ₀.im := ge_of_tendsto (Complex.continuous_im.tendsto ζ₀ |>.comp hφ_lim)
      (Eventually.of_forall fun n ↦ (hζ_im (φ n)).le)
    have hζ₀_eval : (R_poly s).eval ζ₀ = 0 := by
      have heval_eq : ∀ n : ℕ, (R_poly (u (φ n))).eval (ζ (φ n)) =
          ∑ k ∈ Finset.range (d + 1), (R_poly (u (φ n))).coeff k * (ζ (φ n)) ^ k := fun n ↦ by
        rw [Polynomial.eval_eq_sum_range, hR_deg]
      have hlim_sum : Tendsto
          (fun n : ℕ ↦ ∑ k ∈ Finset.range (d + 1), (R_poly (u (φ n))).coeff k * (ζ (φ n)) ^ k)
          atTop (𝓝 (∑ k ∈ Finset.range (d + 1), (R_poly s).coeff k * ζ₀ ^ k)) :=
        tendsto_finsetSum _ fun k _ ↦
          (((hR_coeff_cont k).tendsto s).comp (hus.comp hφ_mono.tendsto_atTop)).mul (hφ_lim.pow k)
      have hlim0 : Tendsto (fun n : ℕ ↦ (R_poly (u (φ n))).eval (ζ (φ n))) atTop (𝓝 (0 : ℂ)) := by
        simp_rw [hζ_eval]; exact tendsto_const_nhds
      rw [Polynomial.eval_eq_sum_range, hR_deg]
      exact tendsto_nhds_unique hlim_sum (hlim0.congr heval_eq)
    rcases eq_or_lt_of_le hζ₀_im with him0 | him_pos
    · rw [show ζ₀ = (ζ₀.re : ℂ) from Complex.ext rfl (by simp [← him0])] at hζ₀_eval
      exact hR_real_ne hs_mem ζ₀.re hζ₀_eval
    · exact hs_stab.eval_ne_zero him_pos hζ₀_eval
  have h1_in_A : (1 : ℝ) ∈ A := by
    by_contra h1_not_A
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := fun t ht ↦
      if h : (R_poly t).IsHalfPlaneStable then .inl ⟨ht, h⟩ else .inr ⟨ht, h⟩
    obtain ⟨t, -, ⟨-, htA⟩, ⟨-, htB⟩⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc A B
      hA_closed hB_closed hsub ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, hR0_stable⟩
      ⟨1, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, fun h1s ↦
        h1_not_A ⟨⟨zero_le_one, le_rfl⟩, h1s⟩⟩
    exact htB htA
  have h1_eval := h1_in_A.2.eval_ne_zero hw_im
  rwa [hR_eval, show z_path 1 = z by ext i; simp [z_path]] at h1_eval

private lemma eval_aeval_shift_real {σ : Type*} (q : MvPolynomial σ ℝ) (a x : σ → ℝ) :
    eval x (aeval (fun u : σ ↦ X u + C (a u)) q) = eval (fun u ↦ x u + a u) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ h1 h2 => rw [map_add, map_add, h1, h2, map_add]
  | mul_X p u h => rw [map_mul, aeval_X, map_mul, h, map_add, eval_X, eval_C, map_mul, eval_X]

private lemma map_aeval_shift_real {σ : Type*} (q : MvPolynomial σ ℝ) (a : σ → ℝ) :
    (aeval (fun u : σ ↦ X u + C (a u)) q).map (algebraMap ℝ ℂ) =
      aeval (fun u : σ ↦ X u + C (a u : ℂ)) (q.map (algebraMap ℝ ℂ)) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ h1 h2 => rw [map_add, map_add, h1, h2, map_add, map_add]
  | mul_X p u h =>
    rw [map_mul, aeval_X, map_mul, h, map_add, map_X, map_C, map_mul, map_X, map_mul, aeval_X]
    rfl

private lemma eval_aeval_shift_complex {σ : Type*} (Q : MvPolynomial σ ℂ) (a z : σ → ℂ) :
    eval z (aeval (fun u : σ ↦ X u + C (a u)) Q) = eval (fun u ↦ z u + a u) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ h1 h2 => rw [map_add, map_add, h1, h2, map_add]
  | mul_X p u h => rw [map_mul, aeval_X, map_mul, h, map_add, eval_X, eval_C, map_mul, eval_X]

private lemma continuous_coeff_aeval_shift {σ : Type*} (Q : MvPolynomial σ ℂ) :
    ∀ m : σ →₀ ℕ, Continuous (fun t : ℂ ↦ (aeval (fun u : σ ↦ X u + C t) Q).coeff m) := by
  induction Q using MvPolynomial.induction_on with
  | C c => intro m; simp_rw [aeval_C, algebraMap_eq]; exact continuous_const
  | add p₁ p₂ h1 h2 =>
    intro m
    have hadd : ∀ t : ℂ, (aeval (fun u : σ ↦ X u + C t) (p₁ + p₂)).coeff m =
        (aeval (fun u : σ ↦ X u + C t) p₁).coeff m +
          (aeval (fun u : σ ↦ X u + C t) p₂).coeff m := fun t ↦ by rw [map_add]; rfl
    simp_rw [hadd]; exact (h1 m).add (h2 m)
  | mul_X p u hp =>
    intro m
    have heq : ∀ t : ℂ, (aeval (fun v : σ ↦ X v + C t) (p * X u)).coeff m =
        (if Finsupp.single u 1 ≤ m then
          (aeval (fun v : σ ↦ X v + C t) p).coeff (m - Finsupp.single u 1) else 0) +
          t * (aeval (fun v : σ ↦ X v + C t) p).coeff m := fun t ↦ by
      rw [map_mul, aeval_X, mul_add]
      have hadd2 : ∀ A B : MvPolynomial σ ℂ, (A + B).coeff m = A.coeff m + B.coeff m :=
        fun _ _ ↦ rfl
      rw [hadd2, mul_comm _ (C t), coeff_C_mul]
      congr 1; rw [X, coeff_mul_monomial', mul_one]
    simp_rw [heq]
    refine Continuous.add ?_ (continuous_id.mul (hp m))
    by_cases hle : Finsupp.single u 1 ≤ m <;> simp only [hle, ↓reduceIte]
    · exact hp _
    · exact continuous_const

/-- **Borcea--Brändén--Liggett nonnegative homogenization theorem.**
If `f : MvPolynomial ι ℝ` has nonnegative coefficients, its complexification is half-plane stable,
and `f.totalDegree ≤ d`, then `(optionHomogenize d f).map (algebraMap ℝ ℂ)` is half-plane
stable. -/
theorem IsHalfPlaneStable.optionHomogenize_of_nonneg_coeff {d : ℕ} {f : MvPolynomial ι ℝ}
    (hf : (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable)
    (hnn : ∀ m, 0 ≤ f.coeff m) (hdeg : f.totalDegree ≤ d) :
    ((optionHomogenize d f).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  classical
  suffices htop : ((optionHomogenize f.totalDegree f).map (algebraMap ℝ ℂ)).IsHalfPlaneStable by
    rw [optionHomogenize_eq_mul_X_none_pow le_rfl hdeg, map_mul, map_pow, map_X]
    exact isHalfPlaneStable_mul_iff.mpr ⟨htop, (isHalfPlaneStable_X none).pow _⟩
  rcases Nat.eq_zero_or_pos f.totalDegree with hd0 | hd_pos
  · have hf_eq : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hd0
    have hc_ne : f.coeff 0 ≠ 0 := fun hc0 ↦ hf.ne_zero (by rw [hf_eq, hc0, map_zero, map_zero])
    rw [hd0]
    refine isHalfPlaneStable_iff_forall.mpr fun z _ ↦ ?_
    have h0_map : (0 : ι →₀ ℕ).mapDomain Option.some = (0 : Option ι →₀ ℕ) :=
      Finsupp.mapDomain_zero
    rw [map_optionHomogenize, optionHomogenize_def, Finset.sum_range_one, Nat.sub_zero, pow_zero,
      mul_one, homogeneousComponent_zero, eval_C, ← h0_map,
      coeff_rename_mapDomain _ (Option.some_injective ι), coeff_map]
    exact Complex.ofReal_ne_zero.mpr hc_ne
  obtain ⟨S, q, hfq⟩ := exists_finset_rename f
  have hq_nn : ∀ m : S →₀ ℕ, 0 ≤ q.coeff m := fun m ↦ by
    have := hnn (m.mapDomain Subtype.val)
    rwa [hfq, coeff_rename_mapDomain Subtype.val Subtype.val_injective] at this
  have hq_deg : q.totalDegree = f.totalDegree := by
    rw [hfq, totalDegree_rename_of_injective Subtype.val_injective]
  have hq_stab : (q.map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
    have hmap_ren : f.map (algebraMap ℝ ℂ) =
        MvPolynomial.rename Subtype.val (q.map (algebraMap ℝ ℂ)) := by rw [hfq, map_rename]
    exact (isHalfPlaneStable_rename_iff_of_injective Subtype.val_injective _).mp (hmap_ren ▸ hf)
  suffices hq_hom : ((optionHomogenize q.totalDegree q).map (algebraMap ℝ ℂ)).IsHalfPlaneStable by
    have hren := hq_hom.rename (Option.map (Subtype.val : S → ι))
    rwa [← map_rename, rename_optionHomogenize, ← hfq, hq_deg] at hren
  have hq_deg_pos : 1 ≤ q.totalDegree := hq_deg.symm ▸ hd_pos
  have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hq_deg_pos; omega
  set d₀ := q.totalDegree
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_lim : Tendsto (fun n : ℕ ↦ (ε n : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [ε])
  let q_shift (n : ℕ) : MvPolynomial S ℝ := aeval (fun u : S ↦ X u + C (ε n)) q
  have hq_shift_stab : ∀ n : ℕ, ((q_shift n).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := fun n ↦ by
    rw [map_aeval_shift_real]
    exact isHalfPlaneStable_iff_forall.mpr fun z hz ↦ by
      rw [eval_aeval_shift_complex]
      exact hq_stab.eval_ne_zero fun u ↦ by simpa [hε_pos n] using hz u
  have hq_shift_nn : ∀ (n : ℕ) (m : S →₀ ℕ), 0 ≤ (q_shift n).coeff m := fun n m ↦ by
    have hsum : q_shift n =
        ∑ s ∈ q.support, aeval (fun u : S ↦ X u + C (ε n)) (monomial s (q.coeff s)) := by
      dsimp [q_shift]; conv_lhs => rw [← q.support_sum_monomial_coeff, map_sum]
    rw [hsum, coeff_sum]
    refine Finset.sum_nonneg fun s _ ↦ ?_
    rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
    refine mul_nonneg (hq_nn s) ?_
    have hprod_nn : ∀ T : Finset S, ∀ p : MvPolynomial S ℝ, (∀ w, 0 ≤ p.coeff w) →
        ∀ w, 0 ≤ (p * ∏ u ∈ T, (X u + C (ε n)) ^ s u).coeff w := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro p hp w; simpa using hp w
      | insert u T hu ih =>
        intro p hp w; rw [Finset.prod_insert hu, ← mul_assoc]
        refine ih _ (fun w' ↦ ?_) w
        clear ih w
        induction s u generalizing p w' with
        | zero => simpa using hp w'
        | succ r ihr =>
          rw [pow_succ', ← mul_assoc]
          refine ihr (p * (X u + C (ε n))) (fun y ↦ ?_) w'
          have hadd_c : ∀ A B : MvPolynomial S ℝ, (A + B).coeff y = A.coeff y + B.coeff y :=
            fun _ _ ↦ rfl
          rw [mul_add, hadd_c, mul_comm p (C (ε n)), coeff_C_mul, X, coeff_mul_monomial']
          refine add_nonneg ?_ (mul_nonneg (hε_pos n).le (hp y))
          split_ifs <;> [simpa using hp _; exact le_rfl]
    simpa [Finsupp.prod] using hprod_nn s.support 1
      (fun w ↦ by rw [← C_1, coeff_C]; split_ifs <;> positivity) m
  have hq_shift_c0 : ∀ n : ℕ, 0 < (q_shift n).coeff 0 := fun n ↦ by
    have hev0 : (q_shift n).coeff 0 = eval (fun _ : S ↦ ε n) q := by
      have h1 : (q_shift n).coeff 0 = eval (fun _ : S ↦ (0 : ℝ)) (q_shift n) := by
        rw [eval_zero']; rfl
      rw [h1, eval_aeval_shift_real, show (fun u : S ↦ (0 : ℝ) + ε n) = fun _ ↦ ε n by
        ext; simp]
    rw [hev0, eval_eq]
    obtain ⟨m₀, hm₀⟩ : q.support.Nonempty := support_nonempty.mpr hq_ne
    exact lt_of_lt_of_le
      (mul_pos (lt_of_le_of_ne (hq_nn m₀) (mem_support_iff.mp hm₀).symm)
        (Finset.prod_pos fun _ _ ↦ pow_pos (hε_pos n) _))
      (Finset.single_le_sum (f := fun m : S →₀ ℕ ↦ q.coeff m * ∏ u ∈ m.support, (ε n) ^ m u)
        (fun m _ ↦ mul_nonneg (hq_nn m) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hε_pos n).le _))
        hm₀)
  have hq_shift_deg_le : ∀ n : ℕ, (q_shift n).totalDegree ≤ d₀ := fun n ↦ by
    have hsum : q_shift n =
        ∑ m ∈ q.support, aeval (fun u : S ↦ X u + C (ε n)) (monomial m (q.coeff m)) := by
      dsimp [q_shift]; conv_lhs => rw [← q.support_sum_monomial_coeff, map_sum]
    rw [hsum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [aeval_monomial, algebraMap_eq]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finsupp.prod]
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun u _ ↦ (totalDegree_pow _ _).trans ?_).trans
        (Finset.le_sup (f := fun s : S →₀ ℕ ↦ s.sum fun _ e ↦ e) hm))
    have hlin : (X u + C (ε n) : MvPolynomial S ℝ).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X])
        (by rw [totalDegree_C]; exact Nat.zero_le 1))
    simpa using Nat.mul_le_mul_left (m u) hlin
  let H_seq (n : ℕ) : MvPolynomial (Option S) ℂ :=
    (optionHomogenize d₀ (q_shift n)).map (algebraMap ℝ ℂ)
  have hH_seq_stab : ∀ n : ℕ, (H_seq n).IsHalfPlaneStable := fun n ↦ by
    dsimp [H_seq]
    rw [optionHomogenize_eq_mul_X_none_pow le_rfl (hq_shift_deg_le n), map_mul, map_pow, map_X]
    refine isHalfPlaneStable_mul_iff.mpr ⟨?_, (isHalfPlaneStable_X none).pow _⟩
    rcases Nat.eq_zero_or_pos (q_shift n).totalDegree with h0 | hpos
    · rw [h0]; refine isHalfPlaneStable_iff_forall.mpr fun z _ ↦ ?_
      have h0_map : (0 : S →₀ ℕ).mapDomain Option.some = (0 : Option S →₀ ℕ) :=
        Finsupp.mapDomain_zero
      rw [map_optionHomogenize, optionHomogenize_def, Finset.sum_range_one, Nat.sub_zero,
        pow_zero, mul_one, homogeneousComponent_zero, eval_C, ← h0_map,
        coeff_rename_mapDomain _ (Option.some_injective S), coeff_map]
      exact Complex.ofReal_ne_zero.mpr (hq_shift_c0 n).ne'
    · exact isHalfPlaneStable_optionHomogenize_of_pos_const (hq_shift_stab n) (hq_shift_nn n)
        hpos (hq_shift_c0 n)
  have hH_seq_deg : ∀ᶠ n in atTop, (H_seq n).totalDegree ≤ d₀ := Eventually.of_forall fun n ↦ by
    dsimp [H_seq]; rw [map_optionHomogenize]
    exact (isHomogeneous_optionHomogenize d₀ _).totalDegree_le
  set H_lim : MvPolynomial (Option S) ℂ := (optionHomogenize d₀ q).map (algebraMap ℝ ℂ)
  have hH_coeff_lim : ∀ s : Option S →₀ ℕ,
      Tendsto (fun n ↦ (H_seq n).coeff s) atTop (𝓝 (H_lim.coeff s)) := fun s ↦ by
    simp_rw [H_seq, H_lim, map_optionHomogenize, coeff_optionHomogenize]
    by_cases hsd : s.degree = d₀
    · simp only [hsd, ↓reduceIte]
      set m := s.comapDomain Option.some (Option.some_injective S).injOn
      have h0_id : aeval (fun u : S ↦ X u + C (0 : ℂ)) (q.map (algebraMap ℝ ℂ)) =
          q.map (algebraMap ℝ ℂ) := by
        induction q.map (algebraMap ℝ ℂ) using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ h1 h2 => rw [map_add, h1, h2]
        | mul_X p u h => rw [map_mul, h, aeval_X, map_zero, add_zero]
      have hlim := ((continuous_coeff_aeval_shift (q.map (algebraMap ℝ ℂ)) m).tendsto 0).comp
        hε_lim
      rw [h0_id] at hlim
      exact hlim.congr fun n ↦ by rw [Function.comp_apply, ← map_aeval_shift_real]
    · simp only [hsd, ↓reduceIte]; exact tendsto_const_nhds
  rcases eq_zero_or_isHalfPlaneStable_of_totalDegree_le hH_seq_deg hH_coeff_lim
      (Eventually.of_forall hH_seq_stab).frequently with hH0 | hH_stab
  · exfalso
    obtain ⟨m₀, hm₀⟩ := support_nonempty.mpr hq_ne
    have hm₀_deg : m₀.degree ≤ d₀ :=
      Finset.le_sup (f := fun m : S →₀ ℕ ↦ m.sum fun _ e ↦ e) hm₀
    let s₀ : Option S →₀ ℕ := m₀.mapDomain Option.some + Finsupp.single none (d₀ - m₀.degree)
    have hs₀_deg : s₀.degree = d₀ := by
      have : s₀.degree = m₀.degree + (d₀ - m₀.degree) := by
        change (m₀.mapDomain Option.some + Finsupp.single none (d₀ - m₀.degree)).degree = _
        rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
      omega
    have hs₀_comap : s₀.comapDomain Option.some (Option.some_injective S).injOn = m₀ := by
      ext u; simp [s₀, Finsupp.mapDomain_apply_of_injective (Option.some_injective S),
        Finsupp.single_eq_of_ne (Option.some_ne_none u)]
    have hc := congrArg (fun P : MvPolynomial (Option S) ℂ ↦ P.coeff s₀) hH0
    simp only [H_lim, coeff_map, coeff_optionHomogenize, hs₀_deg, ↓reduceIte, hs₀_comap] at hc
    exact mem_support_iff.mp hm₀ (Complex.ofReal_eq_zero.mp (by simpa using hc))
  · exact hH_stab

/-- **Combined Walsh-polarized homogeneous lift (`ℂ`-form).**
If `f : MvPolynomial ι ℝ` has nonnegative coefficients, its complexification is half-plane stable,
and `f.totalDegree ≤ d`, then `symmPolarize d ((optionHomogenize d f).map (algebraMap ℝ ℂ))` is
half-plane stable. -/
theorem IsHalfPlaneStable.symmPolarize_optionHomogenize {d : ℕ} {f : MvPolynomial ι ℝ}
    (hf : (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable)
    (hnn : ∀ m, 0 ≤ f.coeff m) (hdeg : f.totalDegree ≤ d) :
    (MvPolynomial.symmPolarize d
      ((optionHomogenize d f).map (algebraMap ℝ ℂ))).IsHalfPlaneStable :=
  (hf.optionHomogenize_of_nonneg_coeff hnn hdeg).symmPolarize (by
    rw [map_optionHomogenize]; exact degreeOf_optionHomogenize_none_le d _)

/-- **Combined Walsh-polarized homogeneous lift (`ℝ`-form).**
Under the hypotheses of `IsHalfPlaneStable.symmPolarize_optionHomogenize`, the real polynomial
`symmPolarizeReal d (optionHomogenize d f)` has half-plane stable complexification, nonnegative
coefficients, total-degree homogeneity `d`, multi-affinity in `Fin d`, coordinate degree bounds in
`ι`, and diagonal restitution `eval (Sum.elim x (fun _ ↦ 1)) ... = eval x f`. -/
theorem IsHalfPlaneStable.map_symmPolarizeReal_optionHomogenize {d : ℕ} {f : MvPolynomial ι ℝ}
    (hf : (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable)
    (hnn : ∀ m, 0 ≤ f.coeff m) (hdeg : f.totalDegree ≤ d) :
    ((symmPolarizeReal d (optionHomogenize d f)).map (algebraMap ℝ ℂ)).IsHalfPlaneStable ∧
      (∀ m, 0 ≤ (symmPolarizeReal d (optionHomogenize d f)).coeff m) ∧
      (symmPolarizeReal d (optionHomogenize d f)).IsHomogeneous d ∧
      (∀ j : Fin d, (symmPolarizeReal d (optionHomogenize d f)).degreeOf (Sum.inr j) ≤ 1) ∧
      (∀ i : ι, (symmPolarizeReal d (optionHomogenize d f)).degreeOf (Sum.inl i) ≤
        f.degreeOf i) ∧
      (∀ x : ι → ℝ,
        eval (Sum.elim x (fun _ ↦ 1)) (symmPolarizeReal d (optionHomogenize d f)) = eval x f) := by
  refine ⟨by rw [map_symmPolarizeReal]; exact hf.symmPolarize_optionHomogenize hnn hdeg,
    coeff_symmPolarizeReal_nonneg d fun s ↦ by
      rw [coeff_optionHomogenize]; split_ifs <;> [exact hnn _; exact le_rfl],
    isHomogeneous_symmPolarizeReal (isHomogeneous_optionHomogenize d f),
    degreeOf_symmPolarizeReal_inr_le d _,
    fun i ↦ (degreeOf_symmPolarizeReal_inl_le d _ i).trans
      (degreeOf_optionHomogenize_some_le d f i),
    fun x ↦ by
      rw [eval_symmPolarizeReal_diag (degreeOf_optionHomogenize_none_le d f),
        eval_optionHomogenize_one hdeg]⟩

end OptionHomogenize

/-! ### Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Signed homogenization counterexample:** `f = X 0 * X 1 - 1 ∈ ℝ[X₀, X₁]` has half-plane stable
complexification and `f.totalDegree ≤ 2`, yet its degree-`2` homogenization
`optionHomogenize 2 f` is NOT half-plane stable over `ℂ` (it vanishes at `(I, I, I)`), showing
that coefficient nonnegativity is essential in
`IsHalfPlaneStable.optionHomogenize_of_nonneg_coeff`. -/
theorem not_isHalfPlaneStable_optionHomogenize_signed_witness :
    let f : MvPolynomial (Fin 2) ℝ := X 0 * X 1 - 1
    (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable ∧
      f.totalDegree ≤ 2 ∧
      ¬ ((optionHomogenize 2 f).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  refine ⟨by simpa using isHalfPlaneStable_X_mul_X_sub_one_finTwo, ?_, ?_⟩
  · exact (totalDegree_sub _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])) (by simp))
  · intro hstab
    set f : MvPolynomial (Fin 2) ℝ := X 0 * X 1 - 1
    have hf_deg : (f.map (algebraMap ℝ ℂ)).totalDegree ≤ 2 := by
      rw [totalDegree_map_of_injective Complex.ofReal_injective]
      exact (totalDegree_sub _ _).trans
        (max_le ((totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])) (by simp))
    have hne := hstab.eval_ne_zero (z := Option.elim' Complex.I (fun _ ↦ Complex.I))
      fun o ↦ by rcases o with _ | _ <;> simp
    rw [map_optionHomogenize, eval_optionHomogenize_of_ne_zero hf_deg _ Complex.I_ne_zero] at hne
    simp [f] at hne

/-- **Positive polarized homogenization witness:** on `ℝ[X₀]`, `f = 1 + X 0` has nonnegative
coefficients, half-plane stable complexification, and `f.totalDegree = 1 ≤ 2`, so its degree-`2`
multi-affine homogeneous lift `symmPolarizeReal 2 (optionHomogenize 2 f)` is homogeneous of total
degree `2`, multi-affine in `Fin 2`, nonnegative-coefficient, and half-plane stable over `ℂ`. -/
theorem isHalfPlaneStable_symmPolarize_optionHomogenize_witness :
    let f : MvPolynomial (Fin 1) ℝ := 1 + X 0
    ((symmPolarizeReal 2 (optionHomogenize 2 f)).map (algebraMap ℝ ℂ)).IsHalfPlaneStable ∧
      (symmPolarizeReal 2 (optionHomogenize 2 f)).IsHomogeneous 2 ∧
      (∀ m, 0 ≤ (symmPolarizeReal 2 (optionHomogenize 2 f)).coeff m) := by
  set f : MvPolynomial (Fin 1) ℝ := 1 + X 0
  have hf_stab : (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable :=
    isHalfPlaneStable_iff_forall.mpr fun z hz h0 ↦ by
      simp only [f, map_add, map_one, map_X, eval_X] at h0
      have := congrArg Complex.im h0; simp at this; linarith [hz 0]
  have hf_nn : ∀ m : Fin 1 →₀ ℕ, 0 ≤ f.coeff m := fun m ↦ by
    change 0 ≤ (C (1 : ℝ) : MvPolynomial (Fin 1) ℝ).coeff m +
      (X 0 : MvPolynomial (Fin 1) ℝ).coeff m
    rw [coeff_C, coeff_X]; split_ifs <;> positivity
  have hf_deg : f.totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (by simp) (by rw [totalDegree_X]; omega))
  obtain ⟨h1, h2, h3, -⟩ := hf_stab.map_symmPolarizeReal_optionHomogenize hf_nn hf_deg
  exact ⟨h1, h3, h2⟩

end Witnesses

end MvPolynomial
