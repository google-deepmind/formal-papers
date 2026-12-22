module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Walsh One-Step and Symmetric Multi-Affine Polarization

This module develops Walsh's multi-affine polarization theory for multivariate upper-half-plane
stable polynomials (`MvPolynomial.IsHalfPlaneStable`) via an elementary shifted Cauchy-kernel disc
identity on the open upper half-plane, without invoking Grace's apolarity theorem:

1. **One-step Walsh polarization**: `MvPolynomial.oneStepPolarize`, coordinate degree bounds,
   total-degree homogeneity preservation, diagonal restitution, and stability preservation
   (`MvPolynomial.IsHalfPlaneStable.oneStepPolarize`).
2. **Symmetric multi-affine polarization**: `MvPolynomial.elemSymmInr`,
   `MvPolynomial.elemSymmInrReal`, `MvPolynomial.symmPolarize` (over `ℂ`), and
   `MvPolynomial.symmPolarizeReal` (over `ℝ`), closed-form coefficient formulas, multi-affinity in
   the `Fin d` polarization coordinates, diagonal restitution, and stability preservation
   (`MvPolynomial.IsHalfPlaneStable.symmPolarize`).

## Main declarations

* Walsh one-step polarization: `oneStepPolarize`, `eval_oneStepPolarize`,
  `eval_oneStepPolarize_diag`, `degreeOf_oneStepPolarize_none_le`,
  `degreeOf_oneStepPolarize_some_none_le`, `degreeOf_oneStepPolarize_some_some_le`,
  `isHomogeneous_oneStepPolarize`, `IsHalfPlaneStable.oneStepPolarize`.
* Walsh symmetric multi-affine polarization: `elemSymmInr`, `elemSymmInrReal`, `symmPolarize`,
  `symmPolarizeReal`, `map_symmPolarizeReal`, `coeff_symmPolarize`, `coeff_symmPolarizeReal`,
  `coeff_symmPolarizeReal_nonneg`, `degreeOf_symmPolarize_inr_le`, `degreeOf_symmPolarize_inl_le`,
  `isHomogeneous_symmPolarize`, `degreeOf_symmPolarizeReal_inr_le`,
  `degreeOf_symmPolarizeReal_inl_le`, `isHomogeneous_symmPolarizeReal`, `eval_symmPolarize_diag`,
  `eval_symmPolarizeReal_diag`, `IsHalfPlaneStable.symmPolarize`.
* Witnesses and sharpness counterexamples:
  `isHalfPlaneStable_symmPolarize_witness`,
  `not_isHalfPlaneStable_oneStepPolarize_degree_lt_witness`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### Walsh One-Step Polarization -/

section OneStepPolarize

variable {ι : Type*}

/-- Degree-`d` one-step Walsh polarization operator on `MvPolynomial (Option ι) ℂ`, introducing a
fresh degree-`≤ 1` variable `none : Option (Option ι)` while keeping the original distinguished
variable at `some none : Option (Option ι)`. -/
noncomputable def oneStepPolarize (d : ℕ) (P : MvPolynomial (Option ι) ℂ) :
    MvPolynomial (Option (Option ι)) ℂ :=
  rename Option.some P +
    C ((d : ℂ)⁻¹) * (X none - X (some none)) * rename Option.some (pderiv none P)

theorem oneStepPolarize_def (d : ℕ) (P : MvPolynomial (Option ι) ℂ) :
    oneStepPolarize d P = rename Option.some P +
      C ((d : ℂ)⁻¹) * (X none - X (some none)) * rename Option.some (pderiv none P) := rfl

@[simp, grind =] theorem oneStepPolarize_zero (d : ℕ) :
    oneStepPolarize d (0 : MvPolynomial (Option ι) ℂ) = 0 := by simp [oneStepPolarize_def]

@[simp, grind =] theorem oneStepPolarize_add (d : ℕ) (P Q : MvPolynomial (Option ι) ℂ) :
    oneStepPolarize d (P + Q) = oneStepPolarize d P + oneStepPolarize d Q := by
  simp only [oneStepPolarize_def, map_add]; ring

@[simp, grind =] theorem oneStepPolarize_C_mul (d : ℕ) (c : ℂ) (P : MvPolynomial (Option ι) ℂ) :
    oneStepPolarize d (C c * P) = C c * oneStepPolarize d P := by
  simp only [oneStepPolarize_def, map_mul, rename_C, pderiv_C_mul]; ring

/-- Pointwise evaluation formula for `oneStepPolarize`. -/
@[simp, grind =] theorem eval_oneStepPolarize (d : ℕ) (P : MvPolynomial (Option ι) ℂ)
    (z : Option (Option ι) → ℂ) :
    eval z (oneStepPolarize d P) =
      eval (z ∘ Option.some) P +
        (d : ℂ)⁻¹ * (z none - z (some none)) * eval (z ∘ Option.some) (pderiv none P) := by
  simp [oneStepPolarize_def, eval_rename]

/-- Diagonal evaluation of `oneStepPolarize` at `z none = z (some none)` restores `P`. -/
theorem eval_oneStepPolarize_diag (d : ℕ) (P : MvPolynomial (Option ι) ℂ)
    (z : Option (Option ι) → ℂ) (hz : z none = z (some none)) :
    eval z (oneStepPolarize d P) = eval (z ∘ Option.some) P := by
  simp [eval_oneStepPolarize, hz]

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

private lemma monomial_option_decomp {R : Type*} [CommSemiring R] (s : Option ι →₀ ℕ) (c : R) :
    monomial s c = C c * (X none ^ s none *
      rename Option.some
        (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1)) := by
  conv_lhs => rw [optionFinsupp_decomp s]
  rw [C_apply, rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial]
  simp [add_comm]

private lemma pderiv_none_rename_some {R : Type*} [CommSemiring R] (Q : MvPolynomial ι R) :
    pderiv (none : Option ι) (rename Option.some Q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename Option.some Q hmem)
  exact Option.some_ne_none i hi

private lemma oneStepPolarize_X_none_pow_mul_rename (d k : ℕ) (Q : MvPolynomial ι ℂ) :
    oneStepPolarize d (X none ^ k * rename Option.some Q) =
      if k = 0 then rename (Option.some ∘ Option.some) Q
      else
        (C (1 - (k : ℂ) * (d : ℂ)⁻¹) * X (some none) ^ k +
          C ((k : ℂ) * (d : ℂ)⁻¹) * X none * X (some none) ^ (k - 1)) *
          rename (Option.some ∘ Option.some) Q := by
  rcases k with _ | k
  · simp [oneStepPolarize_def, pderiv_none_rename_some, rename_rename]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpd : pderiv none (X none ^ (k + 1) * rename Option.some Q) =
        C ((k + 1 : ℕ) : ℂ) * X none ^ k * rename Option.some Q := by
      rw [pderiv_mul, pderiv_none_rename_some, mul_zero, add_zero, pderiv_pow, pderiv_X_self,
        mul_one, Nat.add_sub_cancel, ← C_eq_natCast]
    rw [oneStepPolarize_def, hpd]
    simp only [map_mul, map_pow, rename_X, rename_C, rename_rename, map_sub, map_one,
      Nat.cast_add, Nat.cast_one]
    ring

private lemma degreeOf_rename_eq_zero_of_forall_ne {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) {u : τ} (hu : ∀ i, f i ≠ u) (Q : MvPolynomial σ R) :
    (rename f Q).degreeOf u = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm ↦ ?_)
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (by rwa [support_rename_of_injective hf] at hm)
  have hnot : u ∉ Set.range f := by rintro ⟨i, rfl⟩; exact hu i rfl
  simp [Finsupp.mapDomain_of_notMem_range s u hnot]

/-- The fresh variable `none` has coordinate degree at most `1` in `oneStepPolarize d P`. -/
theorem degreeOf_oneStepPolarize_none_le (d : ℕ) (P : MvPolynomial (Option ι) ℂ) :
    (oneStepPolarize d P).degreeOf none ≤ 1 := by
  rw [oneStepPolarize_def]
  refine (degreeOf_add_le none _ _).trans (max_le ?_ ?_)
  · rw [degreeOf_rename_eq_zero_of_forall_ne (Option.some_injective _) Option.some_ne_none]
    exact Nat.zero_le 1
  · refine (degreeOf_mul_le none _ _).trans ?_
    rw [degreeOf_rename_eq_zero_of_forall_ne (Option.some_injective _) Option.some_ne_none,
      add_zero]
    refine (degreeOf_mul_le none _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_sub_le none _ _).trans (max_le (by rw [degreeOf_X_self]) ?_)
    rw [degreeOf_X_of_ne (Option.some_ne_none none).symm]; exact Nat.zero_le 1

/-- When `1 ≤ d` and `P.degreeOf none ≤ d`, `oneStepPolarize d P` lowers the coordinate degree in
`some none` to at most `d - 1`. -/
theorem degreeOf_oneStepPolarize_some_none_le {d : ℕ} {P : MvPolynomial (Option ι) ℂ}
    (hd : 1 ≤ d) (hdeg : P.degreeOf none ≤ d) :
    (oneStepPolarize d P).degreeOf (some none) ≤ d - 1 := by
  classical
  have hsum : oneStepPolarize d P =
      ∑ s ∈ P.support, oneStepPolarize d (monomial s (P.coeff s)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    induction P.support using Finset.induction_on with
    | empty => simp
    | insert _ _ hni ih =>
      rw [Finset.sum_insert hni, oneStepPolarize_add, ih, Finset.sum_insert hni]
  rw [hsum, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  obtain ⟨s, hs, hms⟩ := Finset.mem_biUnion.mp (support_sum hm)
  refine (monomial_le_degreeOf (some none) hms).trans ?_
  rw [monomial_option_decomp s (P.coeff s), oneStepPolarize_C_mul]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [oneStepPolarize_X_none_pow_mul_rename]
  have hks : s none ≤ d := (monomial_le_degreeOf none hs).trans hdeg
  have hinj2 : Function.Injective (Option.some ∘ (Option.some : ι → Option ι)) :=
    (Option.some_injective _).comp (Option.some_injective ι)
  have hQ0 : (rename (Option.some ∘ Option.some)
      (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) (1 : ℂ))).degreeOf
      (some none) = 0 :=
    degreeOf_rename_eq_zero_of_forall_ne hinj2
      (fun i h ↦ Option.some_ne_none i (Option.some.inj h)) _
  split_ifs with hk0
  · rw [hQ0]; exact Nat.zero_le _
  · refine (degreeOf_mul_le _ _ _).trans ?_
    rw [hQ0, add_zero]
    rcases lt_or_eq_of_le hks with hlt | rfl
    · refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_C_mul_le _ _ _).trans ?_
        rw [degreeOf_X_self_pow]; omega
      · refine (degreeOf_mul_le _ _ _).trans ?_
        have h1 : (C ((s none : ℂ) * (d : ℂ)⁻¹) * X none :
            MvPolynomial (Option (Option ι)) ℂ).degreeOf (some none) = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans ?_)
          rw [degreeOf_X_of_ne (Option.some_ne_none none)]
        rw [h1, zero_add, degreeOf_X_self_pow]; omega
    · have hd0 : (s none : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_inv_cancel₀ hd0, sub_self, map_zero, zero_mul, zero_add, C_1, one_mul]
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_X_of_ne (Option.some_ne_none none), zero_add, degreeOf_X_self_pow]

/-- Coordinate degree in every passive variable `some (some i)` is preserved by
`oneStepPolarize`. -/
theorem degreeOf_oneStepPolarize_some_some_le (d : ℕ) (P : MvPolynomial (Option ι) ℂ) (i : ι) :
    (oneStepPolarize d P).degreeOf (some (some i)) ≤ P.degreeOf (some i) := by
  classical
  rw [oneStepPolarize_def]
  have hren : ∀ Q : MvPolynomial (Option ι) ℂ,
      (rename Option.some Q).degreeOf (some (some i)) ≤ Q.degreeOf (some i) := fun Q ↦ by
    refine degreeOf_le_iff.mpr fun m hm ↦ ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp
      (by rwa [support_rename_of_injective (Option.some_injective _)] at hm)
    rw [Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]
    exact monomial_le_degreeOf (some i) hs
  have hpd_le : (pderiv none P).degreeOf (some i) ≤ P.degreeOf (some i) := by
    refine degreeOf_le_iff.mpr fun m hm ↦ ?_
    rw [mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single none 1 ∈ P.support := by
      rw [mem_support_iff]; intro h0; simp [h0] at hm
    have hle := monomial_le_degreeOf (some i) hm'
    rwa [add_apply, Finsupp.single_eq_of_ne (Option.some_ne_none i), add_zero] at hle
  refine (degreeOf_add_le _ _ _).trans (max_le (hren P) ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  have hlin : (C ((d : ℂ)⁻¹) * (X none - X (some none)) :
      MvPolynomial (Option (Option ι)) ℂ).degreeOf (some (some i)) = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans ?_)
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_X_of_ne (Option.some_ne_none _)]
    · rw [degreeOf_X_of_ne fun h ↦ Option.some_ne_none i (Option.some.inj h)]
  rw [hlin, zero_add]
  exact (hren (pderiv none P)).trans hpd_le

private lemma finsupp_degree_eq_weight_one {σ : Type*} (m : σ →₀ ℕ) :
    m.degree = Finsupp.weight 1 m :=
  DFunLike.congr_fun Finsupp.degree_eq_weight_one m

/-- `oneStepPolarize d` preserves total-degree homogeneity. -/
theorem isHomogeneous_oneStepPolarize {d n : ℕ} {P : MvPolynomial (Option ι) ℂ}
    (hP : P.IsHomogeneous n) : (oneStepPolarize d P).IsHomogeneous n := by
  classical
  have hsum : oneStepPolarize d P =
      ∑ s ∈ P.support, oneStepPolarize d (monomial s (P.coeff s)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    induction P.support using Finset.induction_on with
    | empty => simp
    | insert _ _ hni ih =>
      rw [Finset.sum_insert hni, oneStepPolarize_add, ih, Finset.sum_insert hni]
  rw [hsum]
  refine IsHomogeneous.sum _ _ n fun s hs ↦ ?_
  have hsn : s.degree = n := (finsupp_degree_eq_weight_one s).trans (hP (mem_support_iff.mp hs))
  set m := s.comapDomain Option.some (Option.some_injective ι).injOn
  have hdeg_eq : m.degree + s none = n := by
    have hd := congrArg Finsupp.degree (optionFinsupp_decomp s)
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single, hsn] at hd
    exact hd.symm
  have hm_hom :
      (rename (Option.some ∘ Option.some) (monomial m (1 : ℂ))).IsHomogeneous m.degree :=
    (isHomogeneous_monomial (1 : ℂ) rfl).rename_isHomogeneous
  rw [monomial_option_decomp s (P.coeff s), oneStepPolarize_C_mul,
    oneStepPolarize_X_none_pow_mul_rename]
  refine IsHomogeneous.C_mul ?_ _
  split_ifs with hk0
  · rw [hk0, add_zero] at hdeg_eq; rwa [← hdeg_eq]
  · rw [← hdeg_eq, add_comm m.degree (s none)]
    refine IsHomogeneous.mul ?_ hm_hom
    refine IsHomogeneous.add ((isHomogeneous_X_pow _ _).C_mul _) ?_
    have h1 : (C ((s none : ℂ) * (d : ℂ)⁻¹) * X none :
        MvPolynomial (Option (Option ι)) ℂ).IsHomogeneous 1 := isHomogeneous_C_mul_X _ _
    have h2 : (X (some none) ^ (s none - 1) :
        MvPolynomial (Option (Option ι)) ℂ).IsHomogeneous (s none - 1) := isHomogeneous_X_pow _ _
    convert h1.mul h2 using 1; omega

private lemma natDegree_coordSlice_le [DecidableEq ι] (i : ι) (z : ι → ℂ) (f : MvPolynomial ι ℂ) :
    (coordSlice i z f).natDegree ≤ f.degreeOf i := by
  classical
  conv_lhs => rw [coordSlice_def, ← f.support_sum_monomial_coeff, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [Function.comp_apply, aeval_monomial, ← Polynomial.C_eq_algebraMap]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∑ j ∈ m.support, ((Function.update (fun k ↦ Polynomial.C (z k)) i Polynomial.X j) ^
      m j).natDegree ≤ ∑ j ∈ m.support, if j = i then m i else 0 :=
    Finset.sum_le_sum fun j _ ↦ by by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
  refine hle.trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs <;> [exact monomial_le_degreeOf i hm; exact Nat.zero_le _]

private lemma normSq_inv_sub_add_center {w ζ : ℂ} {v : ℝ} (hv : v = w.im) (hv_pos : 0 < v)
    (hu : w - ζ ≠ 0) :
    Complex.normSq ((w - ζ)⁻¹ + (((1 / (2 * v) : ℝ) : ℂ) * Complex.I)) =
      1 / (4 * v ^ 2) + ζ.im / (v * Complex.normSq (w - ζ)) := by
  set u : ℂ := w - ζ
  have hN_pos : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  have him_u : u.im = v - ζ.im := by simp [u, hv]
  have hN_eq : Complex.normSq u = u.re * u.re + (v - ζ.im) * (v - ζ.im) := by
    rw [← him_u, Complex.normSq_apply]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, him_u]
  field_simp [hv_pos.ne', hN_pos.ne']
  rw [hN_eq]; ring

/-- **Walsh one-step polarization theorem.**
If `P : MvPolynomial (Option ι) ℂ` is half-plane stable, `1 ≤ d`, and `P.degreeOf none ≤ d`, then
`oneStepPolarize d P` is half-plane stable. -/
theorem IsHalfPlaneStable.oneStepPolarize {d : ℕ} {P : MvPolynomial (Option ι) ℂ}
    (hP : P.IsHalfPlaneStable) (hd : 1 ≤ d) (hdeg : P.degreeOf none ≤ d) :
    (MvPolynomial.oneStepPolarize d P).IsHalfPlaneStable := by
  classical
  refine isHalfPlaneStable_iff_forall.mpr fun z hz hzero ↦ ?_
  rw [eval_oneStepPolarize] at hzero
  set w₁ : ℂ := z none
  set w : ℂ := z (some none)
  set u : Option ι → ℂ := z ∘ Option.some
  have hu : ∀ o : Option ι, 0 < (u o).im := fun o ↦ hz (some o)
  set p : Polynomial ℂ := MvPolynomial.coordSlice none u P
  have hp : p.IsHalfPlaneStable := hP.coordSlice none fun o _ ↦ hu o
  have hpw_eq : p.eval w = eval u P := by
    rw [eval_coordSlice]
    have hfun : Function.update u none w = u := by
      ext o; rcases o with _ | _ <;> simp [w, u]
    rw [hfun]
  have hp'_eq : p.derivative.eval w = eval u (pderiv none P) :=
    eval_derivative_coordSlice_self none u P
  rw [← hpw_eq, ← hp'_eq] at hzero
  have hpw_ne : p.eval w ≠ 0 := hp.eval_ne_zero (hz (some none))
  have hw_sub_ne : w - w₁ ≠ 0 := fun hsub ↦ by
    rw [(sub_eq_zero.mp hsub).symm, sub_self, mul_zero, zero_mul, add_zero] at hzero
    exact hpw_ne hzero
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratio : (d : ℂ) * (w - w₁)⁻¹ = p.derivative.eval w / p.eval w := by
    field_simp [hw_sub_ne, hpw_ne, hd_ne] at hzero ⊢; linear_combination hzero
  rw [hp.eval_derivative_div_eval_eq_sum_roots (hz (some none))] at hratio
  set v : ℝ := w.im
  have hv : 0 < v := hz (some none)
  set c : ℂ := ((1 / (2 * v) : ℝ) : ℂ) * Complex.I
  have hc_norm : ‖c‖ = 1 / (2 * v) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
  have hroot_norm : ∀ r ∈ p.roots, ‖(w - r)⁻¹ + c‖ ≤ 1 / (2 * v) := fun r hr ↦ by
    have hrim : r.im ≤ 0 := hp.im_le_zero_of_mem_roots hr
    have hwr_ne : w - r ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
    have hsq := normSq_inv_sub_add_center rfl hv hwr_ne
    have hle : Complex.normSq ((w - r)⁻¹ + c) ≤ (1 / (2 * v)) ^ 2 := by
      have hterm : r.im / (v * Complex.normSq (w - r)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hrim (mul_nonneg hv.le (Complex.normSq_nonneg _))
      have h4 : (1 / (2 * v)) ^ 2 = 1 / (4 * v ^ 2) := by ring
      linarith
    rw [Complex.normSq_eq_norm_sq] at hle
    exact le_of_sq_le_sq hle (by positivity)
  set k : ℕ := Multiset.card p.roots
  have hkd : k ≤ d := by
    have hcard : k = p.natDegree := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
    exact hcard.le.trans ((natDegree_coordSlice_le none u P).trans hdeg)
  have hsum_c : (p.roots.map fun r ↦ (w - r)⁻¹ + c).sum =
      (p.roots.map fun r ↦ (w - r)⁻¹).sum + (k : ℂ) * c := by
    dsimp [k]
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]; ring
  have hident : (d : ℂ) * ((w - w₁)⁻¹ + c) =
      (p.roots.map fun r ↦ (w - r)⁻¹ + c).sum + ((d - k : ℕ) : ℂ) * c := by
    have hcast : (k : ℂ) + ((d - k : ℕ) : ℂ) = (d : ℂ) := by
      exact_mod_cast Nat.add_sub_cancel' hkd
    rw [mul_add, hratio, hsum_c, add_assoc, ← add_mul, hcast]
  have hnorm_sum : ‖(p.roots.map fun r ↦ (w - r)⁻¹ + c).sum‖ ≤ (k : ℝ) * (1 / (2 * v)) := by
    have hgen : ∀ s : Multiset ℂ, (∀ r ∈ s, ‖(w - r)⁻¹ + c‖ ≤ 1 / (2 * v)) →
        ‖(s.map fun r ↦ (w - r)⁻¹ + c).sum‖ ≤ (Multiset.card s : ℝ) * (1 / (2 * v)) := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        have ha : ‖(w - a)⁻¹ + c‖ ≤ 1 / (2 * v) := hs a (Multiset.mem_cons_self a s)
        have hs' : ‖(s.map fun r ↦ (w - r)⁻¹ + c).sum‖ ≤ (Multiset.card s : ℝ) * (1 / (2 * v)) :=
          ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
        refine (norm_add_le _ _).trans ?_
        linarith
    exact hgen p.roots hroot_norm
  have hnorm_le : (d : ℝ) * ‖(w - w₁)⁻¹ + c‖ ≤ (d : ℝ) * (1 / (2 * v)) := by
    have h1 : ‖(d : ℂ) * ((w - w₁)⁻¹ + c)‖ = (d : ℝ) * ‖(w - w₁)⁻¹ + c‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [← h1, hident]
    have h2 : ‖((d - k : ℕ) : ℂ) * c‖ = ((d - k : ℕ) : ℝ) * (1 / (2 * v)) := by
      rw [norm_mul, Complex.norm_natCast, hc_norm]
    have hcast : (k : ℝ) + ((d - k : ℕ) : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hkd
    calc ‖(p.roots.map fun r ↦ (w - r)⁻¹ + c).sum + ((d - k : ℕ) : ℂ) * c‖
        ≤ ‖(p.roots.map fun r ↦ (w - r)⁻¹ + c).sum‖ + ‖((d - k : ℕ) : ℂ) * c‖ :=
          norm_add_le _ _
      _ ≤ (k : ℝ) * (1 / (2 * v)) + ((d - k : ℕ) : ℝ) * (1 / (2 * v)) := by
          rw [h2]; exact add_le_add hnorm_sum le_rfl
      _ = (d : ℝ) * (1 / (2 * v)) := by rw [← add_mul, hcast]
  have hnorm_le' : ‖(w - w₁)⁻¹ + c‖ ≤ 1 / (2 * v) :=
    le_of_mul_le_mul_left hnorm_le (by exact_mod_cast hd)
  have hsq_le : Complex.normSq ((w - w₁)⁻¹ + c) ≤ 1 / (4 * v ^ 2) := by
    rw [Complex.normSq_eq_norm_sq]
    calc ‖(w - w₁)⁻¹ + c‖ ^ 2 = ‖(w - w₁)⁻¹ + c‖ * ‖(w - w₁)⁻¹ + c‖ := sq _
      _ ≤ (1 / (2 * v)) * (1 / (2 * v)) := mul_self_le_mul_self (norm_nonneg _) hnorm_le'
      _ = 1 / (4 * v ^ 2) := by ring
  have hsq_gt : 1 / (4 * v ^ 2) < Complex.normSq ((w - w₁)⁻¹ + c) := by
    rw [normSq_inv_sub_add_center rfl hv hw_sub_ne]
    have hpos : 0 < w₁.im / (v * Complex.normSq (w - w₁)) :=
      div_pos (hz none) (mul_pos hv (Complex.normSq_pos.mpr hw_sub_ne))
    linarith
  linarith

end OneStepPolarize

/-! ### Walsh Symmetric Multi-Affine Polarization -/

section SymmPolarize

variable {ι : Type*}

/-- Elementary symmetric polynomial of degree `k` in the `Fin d` variables `Sum.inr j` over `ℂ`. -/
noncomputable def elemSymmInr (ι : Type*) (d k : ℕ) : MvPolynomial (ι ⊕ Fin d) ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ j ∈ S, X (Sum.inr j)

theorem elemSymmInr_def (ι : Type*) (d k : ℕ) :
    elemSymmInr ι d k =
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ j ∈ S, X (Sum.inr j) := rfl

/-- Elementary symmetric polynomial of degree `k` in the `Fin d` variables `Sum.inr j` over `ℝ`. -/
noncomputable def elemSymmInrReal (ι : Type*) (d k : ℕ) : MvPolynomial (ι ⊕ Fin d) ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ j ∈ S, X (Sum.inr j)

theorem elemSymmInrReal_def (ι : Type*) (d k : ℕ) :
    elemSymmInrReal ι d k =
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ j ∈ S, X (Sum.inr j) := rfl

@[simp, grind =] theorem map_elemSymmInrReal (ι : Type*) (d k : ℕ) :
    (elemSymmInrReal ι d k).map (algebraMap ℝ ℂ) = elemSymmInr ι d k := by
  simp [elemSymmInrReal_def, elemSymmInr_def, map_sum, map_prod]

/-- Walsh symmetric multi-affine polarization operator over `ℂ`, replacing `X none ^ k` by
`(d.choose k)⁻¹ • elemSymmInr ι d k`. -/
noncomputable def symmPolarize (d : ℕ) (P : MvPolynomial (Option ι) ℂ) :
    MvPolynomial (ι ⊕ Fin d) ℂ :=
  ∑ s ∈ P.support,
    C (P.coeff s * ((d.choose (s none) : ℂ))⁻¹) *
      rename Sum.inl (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1) *
      elemSymmInr ι d (s none)

theorem symmPolarize_def (d : ℕ) (P : MvPolynomial (Option ι) ℂ) :
    symmPolarize d P =
      ∑ s ∈ P.support,
        C (P.coeff s * ((d.choose (s none) : ℂ))⁻¹) *
          rename Sum.inl (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1) *
          elemSymmInr ι d (s none) := rfl

/-- Walsh symmetric multi-affine polarization operator over `ℝ`, replacing `X none ^ k` by
`(d.choose k)⁻¹ • elemSymmInrReal ι d k`. -/
noncomputable def symmPolarizeReal (d : ℕ) (P : MvPolynomial (Option ι) ℝ) :
    MvPolynomial (ι ⊕ Fin d) ℝ :=
  ∑ s ∈ P.support,
    C (P.coeff s * ((d.choose (s none) : ℝ))⁻¹) *
      rename Sum.inl (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1) *
      elemSymmInrReal ι d (s none)

theorem symmPolarizeReal_def (d : ℕ) (P : MvPolynomial (Option ι) ℝ) :
    symmPolarizeReal d P =
      ∑ s ∈ P.support,
        C (P.coeff s * ((d.choose (s none) : ℝ))⁻¹) *
          rename Sum.inl (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1) *
          elemSymmInrReal ι d (s none) := rfl

/-- Complexification commutes with symmetric multi-affine polarization. -/
@[simp, grind =] theorem map_symmPolarizeReal (d : ℕ) (P : MvPolynomial (Option ι) ℝ) :
    (symmPolarizeReal d P).map (algebraMap ℝ ℂ) = symmPolarize d (P.map (algebraMap ℝ ℂ)) := by
  have hsupp : (P.map (algebraMap ℝ ℂ)).support = P.support :=
    support_map_of_injective P Complex.ofReal_injective
  rw [symmPolarizeReal_def, symmPolarize_def, hsupp, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [coeff_map, map_rename]

private noncomputable def inrIndicator (ι : Type*) (d : ℕ) (S : Finset (Fin d)) :
    (ι ⊕ Fin d) →₀ ℕ :=
  ∑ j ∈ S, Finsupp.single (Sum.inr j) 1

private lemma inrIndicator_inl (d : ℕ) (S : Finset (Fin d)) (i : ι) :
    inrIndicator ι d S (Sum.inl i) = 0 := by
  unfold inrIndicator
  induction S using Finset.induction_on with
  | empty => rfl
  | insert j S hj ih => rw [Finset.sum_insert hj, add_apply, ih]; simp

private lemma inrIndicator_inr (d : ℕ) (S : Finset (Fin d)) (j : Fin d) :
    inrIndicator ι d S (Sum.inr j) = if j ∈ S then 1 else 0 := by
  classical
  unfold inrIndicator
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, add_apply, ih]
    by_cases hjk : j = k
    · subst hjk; simp [hk]
    · have hne : (Sum.inr k : ι ⊕ Fin d) ≠ Sum.inr j := fun h ↦ hjk (Sum.inr.inj h).symm
      rw [Finsupp.single_eq_of_ne hne.symm]; simp [hjk]

private lemma prod_X_inr_eq_monomial {K : Type*} [CommSemiring K] (d : ℕ) (S : Finset (Fin d)) :
    (∏ j ∈ S, X (Sum.inr j) : MvPolynomial (ι ⊕ Fin d) K) = monomial (inrIndicator ι d S) 1 := by
  classical
  unfold inrIndicator
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, X, monomial_mul_monomial, one_mul]

private lemma mapDomain_collapse_some (d : ℕ) (m : (ι ⊕ Fin d) →₀ ℕ) (i : ι) :
    (m.mapDomain (Sum.elim Option.some (fun _ : Fin d ↦ none))) (some i) = m (Sum.inl i) := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  have hcongr : ∀ a ∈ m.support,
      (Finsupp.single (Sum.elim Option.some (fun _ : Fin d ↦ none) a) (m a)) (some i) =
        if a = Sum.inl i then m (Sum.inl i) else 0 := by
    intro a _
    rcases a with i' | j
    · by_cases h : i' = i
      · subst h; simp
      · have hne : (some i : Option ι) ≠ some i' := fun heq ↦ h (Option.some.inj heq.symm)
        simp [h, Finsupp.single_eq_of_ne hne]
    · simp [Finsupp.single_eq_of_ne (Option.some_ne_none i)]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  split_ifs with h <;> [rfl; exact (Finsupp.notMem_support_iff.mp h).symm]

private lemma mapDomain_collapse_none (d : ℕ) (m : (ι ⊕ Fin d) →₀ ℕ) :
    (m.mapDomain (Sum.elim Option.some (fun _ : Fin d ↦ none))) none =
      ∑ j : Fin d, m (Sum.inr j) := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  have hsub : ∑ a ∈ m.support,
      (Finsupp.single (Sum.elim Option.some (fun _ : Fin d ↦ none) a) (m a)) none =
      ∑ a ∈ (Finset.univ : Finset (Fin d)).image (Sum.inr : Fin d → ι ⊕ Fin d),
        (Finsupp.single (Sum.elim Option.some (fun _ : Fin d ↦ none) a) (m a)) none := by
    rw [← Finset.sum_filter_ne_zero (s := m.support),
      ← Finset.sum_filter_ne_zero (s := (Finset.univ : Finset (Fin d)).image Sum.inr)]
    congr 1
    ext a
    rcases a with i | j
    · simp
    · simp [Finsupp.mem_support_iff]
  rw [hsub, Finset.sum_image fun _ _ _ _ h ↦ Sum.inr.inj h]
  simp

private lemma coeff_symmPolarize_aux {K : Type*} [Field K] (d : ℕ) (P : MvPolynomial (Option ι) K)
    (m : (ι ⊕ Fin d) →₀ ℕ) :
    (∑ s ∈ P.support,
      C (P.coeff s * ((d.choose (s none) : K))⁻¹) *
        rename Sum.inl (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1) *
        (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard (s none),
          ∏ j ∈ S, X (Sum.inr j))).coeff m =
      if ∀ j : Fin d, m (Sum.inr j) ≤ 1 then
        ((d.choose (∑ j : Fin d, m (Sum.inr j)) : K))⁻¹ *
          P.coeff (m.mapDomain (Sum.elim Option.some (fun _ ↦ none)))
      else 0 := by
  classical
  have hterm : ∀ s : Option ι →₀ ℕ, ∀ S : Finset (Fin d),
      C (P.coeff s * ((d.choose (s none) : K))⁻¹) *
        rename Sum.inl (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1) *
        (∏ j ∈ S, X (Sum.inr j)) =
      monomial ((s.comapDomain Option.some (Option.some_injective ι).injOn).mapDomain Sum.inl +
        inrIndicator ι d S) (P.coeff s * ((d.choose (s none) : K))⁻¹) := fun s S ↦ by
    rw [C_apply, rename_monomial, prod_X_inr_eq_monomial, monomial_mul_monomial,
      monomial_mul_monomial]
    simp
  simp_rw [Finset.mul_sum, hterm, coeff_sum, coeff_monomial, eq_comm (a := m)]
  have hnr_inr : ∀ j : Fin d, (Sum.inr j : ι ⊕ Fin d) ∉ Set.range Sum.inl := by
    rintro j ⟨i, hi⟩; exact Sum.inl_ne_inr hi
  split_ifs with hle
  · set s₀ : Option ι →₀ ℕ := m.mapDomain (Sum.elim Option.some (fun _ ↦ none))
    set S₀ : Finset (Fin d) := Finset.univ.filter fun j ↦ m (Sum.inr j) = 1
    have hcard : S₀.card = ∑ j : Fin d, m (Sum.inr j) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by have := hle j; split_ifs <;> omega
    have hs₀_none : s₀ none = ∑ j : Fin d, m (Sum.inr j) := mapDomain_collapse_none d m
    have hS₀_mem : S₀ ∈ (Finset.univ : Finset (Fin d)).powersetCard (s₀ none) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard.trans hs₀_none.symm⟩
    have heq_iff : ∀ s : Option ι →₀ ℕ, ∀ S ∈ (Finset.univ : Finset (Fin d)).powersetCard (s none),
        (s.comapDomain Option.some (Option.some_injective ι).injOn).mapDomain Sum.inl +
          inrIndicator ι d S = m ↔ s = s₀ ∧ S = S₀ := by
      intro s S hS
      refine ⟨fun heq ↦ ?_, fun ⟨hs_eq, hS_eq⟩ ↦ ?_⟩
      · have hS_eq : S = S₀ := by
          ext j
          have hj := congrArg (fun f : (ι ⊕ Fin d) →₀ ℕ ↦ f (Sum.inr j)) heq
          have h0 : ((s.comapDomain Option.some
              (Option.some_injective ι).injOn).mapDomain Sum.inl) (Sum.inr j) = 0 :=
            Finsupp.mapDomain_of_notMem_range _ _ (hnr_inr j)
          rw [add_apply, h0, zero_add, inrIndicator_inr] at hj
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, ← hj]
          split_ifs with h <;> simp [h]
        refine ⟨?_, hS_eq⟩
        ext (_ | i)
        · rw [← (Finset.mem_powersetCard.mp hS).2, hS_eq, hcard, hs₀_none]
        · have hi := congrArg (fun f : (ι ⊕ Fin d) →₀ ℕ ↦ f (Sum.inl i)) heq
          rw [add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
            Finsupp.comapDomain_apply, inrIndicator_inl, add_zero] at hi
          rw [hi, ← mapDomain_collapse_some d m i]
      · rw [hs_eq, hS_eq]
        ext (i | j)
        · rw [add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
            Finsupp.comapDomain_apply, inrIndicator_inl, add_zero]
          exact mapDomain_collapse_some d m i
        · have h0 : ((s₀.comapDomain Option.some
              (Option.some_injective ι).injOn).mapDomain Sum.inl) (Sum.inr j) = 0 :=
            Finsupp.mapDomain_of_notMem_range _ _ (hnr_inr j)
          rw [add_apply, h0, zero_add, inrIndicator_inr]
          have hj := hle j
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> omega
    have hinner : ∀ s ∈ P.support,
        (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard (s none),
          if (s.comapDomain Option.some (Option.some_injective ι).injOn).mapDomain Sum.inl +
              inrIndicator ι d S = m
          then P.coeff s * ((d.choose (s none) : K))⁻¹ else 0) =
        if s = s₀ then P.coeff s₀ * ((d.choose (s₀ none) : K))⁻¹ else 0 := by
      intro s _
      by_cases hs : s = s₀
      · subst hs; rw [ite_eq_left rfl]
        have hcongr : ∀ S ∈ (Finset.univ : Finset (Fin d)).powersetCard (s₀ none),
            (if (s₀.comapDomain Option.some (Option.some_injective ι).injOn).mapDomain Sum.inl +
                inrIndicator ι d S = m
              then P.coeff s₀ * ((d.choose (s₀ none) : K))⁻¹ else 0) =
            if S = S₀ then P.coeff s₀ * ((d.choose (s₀ none) : K))⁻¹ else 0 :=
          fun S hS ↦ by simp [(heq_iff s₀ S hS)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ S₀, ite_eq_left hS₀_mem]
      · rw [ite_eq_right hs]
        exact Finset.sum_eq_zero fun S hS ↦ ite_eq_right fun heq ↦ hs ((heq_iff s S hS).mp heq).1
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    split_ifs with hmem <;> [rw [hs₀_none, mul_comm]; rw [notMem_support_iff.mp hmem, mul_zero]]
  · push Not at hle
    obtain ⟨j₀, hj₀⟩ := hle
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun S _ ↦ ite_eq_right fun heq ↦ ?_
    have hj := congrArg (fun f : (ι ⊕ Fin d) →₀ ℕ ↦ f (Sum.inr j₀)) heq
    have h0 : ((s.comapDomain Option.some
        (Option.some_injective ι).injOn).mapDomain Sum.inl) (Sum.inr j₀) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (hnr_inr j₀)
    rw [add_apply, h0, zero_add, inrIndicator_inr] at hj
    split_ifs at hj <;> omega

/-- Exact closed-form coefficient formula for `symmPolarize`. -/
theorem coeff_symmPolarize (d : ℕ) (P : MvPolynomial (Option ι) ℂ) (m : (ι ⊕ Fin d) →₀ ℕ) :
    (symmPolarize d P).coeff m =
      if ∀ j : Fin d, m (Sum.inr j) ≤ 1 then
        ((d.choose (∑ j : Fin d, m (Sum.inr j)) : ℂ))⁻¹ *
          P.coeff (m.mapDomain (Sum.elim Option.some (fun _ ↦ none)))
      else 0 :=
  coeff_symmPolarize_aux d P m

/-- Exact closed-form coefficient formula for `symmPolarizeReal`. -/
theorem coeff_symmPolarizeReal (d : ℕ) (P : MvPolynomial (Option ι) ℝ) (m : (ι ⊕ Fin d) →₀ ℕ) :
    (symmPolarizeReal d P).coeff m =
      if ∀ j : Fin d, m (Sum.inr j) ≤ 1 then
        ((d.choose (∑ j : Fin d, m (Sum.inr j)) : ℝ))⁻¹ *
          P.coeff (m.mapDomain (Sum.elim Option.some (fun _ ↦ none)))
      else 0 :=
  coeff_symmPolarize_aux d P m

@[simp, grind =] theorem symmPolarize_zero (d : ℕ) :
    symmPolarize d (0 : MvPolynomial (Option ι) ℂ) = 0 := by ext m; simp [coeff_symmPolarize]

@[simp, grind =] theorem symmPolarize_add (d : ℕ) (P Q : MvPolynomial (Option ι) ℂ) :
    symmPolarize d (P + Q) = symmPolarize d P + symmPolarize d Q := by
  ext m
  change (symmPolarize d (P + Q)).coeff m = (symmPolarize d P).coeff m + (symmPolarize d Q).coeff m
  simp only [coeff_symmPolarize]
  have hadd : (P + Q).coeff (m.mapDomain (Sum.elim Option.some (fun _ ↦ none))) =
      P.coeff (m.mapDomain (Sum.elim Option.some (fun _ ↦ none))) +
      Q.coeff (m.mapDomain (Sum.elim Option.some (fun _ ↦ none))) := rfl
  rw [hadd]; split_ifs <;> ring

@[simp, grind =] theorem symmPolarize_C_mul (d : ℕ) (c : ℂ) (P : MvPolynomial (Option ι) ℂ) :
    symmPolarize d (C c * P) = C c * symmPolarize d P := by
  ext m; simp only [coeff_symmPolarize, coeff_C_mul]; split_ifs <;> ring

/-- Action of `symmPolarize` on a single monomial. -/
theorem symmPolarize_monomial (d : ℕ) (s : Option ι →₀ ℕ) (c : ℂ) :
    symmPolarize d (monomial s c) =
      C (c * ((d.choose (s none) : ℂ))⁻¹) *
        rename Sum.inl (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1) *
        elemSymmInr ι d (s none) := by
  classical rw [symmPolarize_def, support_monomial]; split_ifs with hc <;> simp [hc, coeff_monomial]

@[simp, grind =] theorem symmPolarizeReal_zero (d : ℕ) :
    symmPolarizeReal d (0 : MvPolynomial (Option ι) ℝ) = 0 := by
  ext m; simp [coeff_symmPolarizeReal]

@[simp, grind =] theorem symmPolarizeReal_add (d : ℕ) (P Q : MvPolynomial (Option ι) ℝ) :
    symmPolarizeReal d (P + Q) = symmPolarizeReal d P + symmPolarizeReal d Q := by
  ext m
  change (symmPolarizeReal d (P + Q)).coeff m =
    (symmPolarizeReal d P).coeff m + (symmPolarizeReal d Q).coeff m
  simp only [coeff_symmPolarizeReal]
  have hadd : (P + Q).coeff (m.mapDomain (Sum.elim Option.some (fun _ ↦ none))) =
      P.coeff (m.mapDomain (Sum.elim Option.some (fun _ ↦ none))) +
      Q.coeff (m.mapDomain (Sum.elim Option.some (fun _ ↦ none))) := rfl
  rw [hadd]; split_ifs <;> ring

@[simp, grind =] theorem symmPolarizeReal_C_mul (d : ℕ) (c : ℝ) (P : MvPolynomial (Option ι) ℝ) :
    symmPolarizeReal d (C c * P) = C c * symmPolarizeReal d P := by
  ext m; simp only [coeff_symmPolarizeReal, coeff_C_mul]; split_ifs <;> ring

/-- `symmPolarizeReal` preserves coefficient nonnegativity. -/
theorem coeff_symmPolarizeReal_nonneg (d : ℕ) {P : MvPolynomial (Option ι) ℝ}
    (hnn : ∀ s, 0 ≤ P.coeff s) (m : (ι ⊕ Fin d) →₀ ℕ) :
    0 ≤ (symmPolarizeReal d P).coeff m := by
  rw [coeff_symmPolarizeReal]
  split_ifs <;> [exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hnn _); exact le_rfl]

/-- `symmPolarize d P` is multi-affine in all `Fin d` variables `Sum.inr j`. -/
theorem degreeOf_symmPolarize_inr_le (d : ℕ) (P : MvPolynomial (Option ι) ℂ) (j : Fin d) :
    (symmPolarize d P).degreeOf (Sum.inr j) ≤ 1 := by
  classical
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [mem_support_iff, coeff_symmPolarize] at hm
  split_ifs at hm with hle <;> [exact hle j; exact absurd rfl hm]

/-- `symmPolarize d P` preserves coordinate degree bounds on `ι`. -/
theorem degreeOf_symmPolarize_inl_le (d : ℕ) (P : MvPolynomial (Option ι) ℂ) (i : ι) :
    (symmPolarize d P).degreeOf (Sum.inl i) ≤ P.degreeOf (some i) := by
  classical
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [mem_support_iff, coeff_symmPolarize] at hm
  split_ifs at hm with hle
  · rw [← mapDomain_collapse_some d m i]
    exact monomial_le_degreeOf (some i) (mem_support_iff.mpr (right_ne_zero_of_mul hm))
  · exact absurd rfl hm

/-- `symmPolarize d` preserves total-degree homogeneity. -/
theorem isHomogeneous_symmPolarize {d n : ℕ} {P : MvPolynomial (Option ι) ℂ}
    (hP : P.IsHomogeneous n) : (symmPolarize d P).IsHomogeneous n := by
  intro m hm
  rw [coeff_symmPolarize] at hm
  split_ifs at hm with hle
  · have hdeg := (finsupp_degree_eq_weight_one _).trans (hP (right_ne_zero_of_mul hm))
    rw [Finsupp.degree_mapDomain] at hdeg
    exact (finsupp_degree_eq_weight_one m).symm.trans hdeg
  · exact absurd rfl hm

/-- `symmPolarizeReal d P` is multi-affine in all `Fin d` variables `Sum.inr j`. -/
theorem degreeOf_symmPolarizeReal_inr_le (d : ℕ) (P : MvPolynomial (Option ι) ℝ) (j : Fin d) :
    (symmPolarizeReal d P).degreeOf (Sum.inr j) ≤ 1 := by
  classical
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [mem_support_iff, coeff_symmPolarizeReal] at hm
  split_ifs at hm with hle <;> [exact hle j; exact absurd rfl hm]

/-- `symmPolarizeReal d P` preserves coordinate degree bounds on `ι`. -/
theorem degreeOf_symmPolarizeReal_inl_le (d : ℕ) (P : MvPolynomial (Option ι) ℝ) (i : ι) :
    (symmPolarizeReal d P).degreeOf (Sum.inl i) ≤ P.degreeOf (some i) := by
  classical
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [mem_support_iff, coeff_symmPolarizeReal] at hm
  split_ifs at hm with hle
  · rw [← mapDomain_collapse_some d m i]
    exact monomial_le_degreeOf (some i) (mem_support_iff.mpr (right_ne_zero_of_mul hm))
  · exact absurd rfl hm

/-- `symmPolarizeReal d` preserves total-degree homogeneity. -/
theorem isHomogeneous_symmPolarizeReal {d n : ℕ} {P : MvPolynomial (Option ι) ℝ}
    (hP : P.IsHomogeneous n) : (symmPolarizeReal d P).IsHomogeneous n := by
  intro m hm
  rw [coeff_symmPolarizeReal] at hm
  split_ifs at hm with hle
  · have hdeg := (finsupp_degree_eq_weight_one _).trans (hP (right_ne_zero_of_mul hm))
    rw [Finsupp.degree_mapDomain] at hdeg
    exact (finsupp_degree_eq_weight_one m).symm.trans hdeg
  · exact absurd rfl hm

private lemma eval_diag_aux {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {P : MvPolynomial (Option ι) K} (hdeg : P.degreeOf none ≤ d) (z : ι → K) (w : K) :
    eval (Sum.elim z (fun _ ↦ w))
      (∑ s ∈ P.support,
        C (P.coeff s * ((d.choose (s none) : K))⁻¹) *
          rename Sum.inl (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1) *
          (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard (s none),
            ∏ j ∈ S, X (Sum.inr j))) =
      eval (Option.elim' w z) P := by
  rw [map_sum]
  conv_rhs => rw [← P.support_sum_monomial_coeff, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hchoose_ne : (d.choose (s none) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos ((monomial_le_degreeOf none hs).trans hdeg)).ne'
  have helem : eval (Sum.elim z (fun _ ↦ w))
      (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard (s none),
        ∏ j ∈ S, X (Sum.inr j : ι ⊕ Fin d)) =
      (d.choose (s none) : K) * w ^ s none := by
    rw [map_sum]
    have hprod : ∀ S ∈ (Finset.univ : Finset (Fin d)).powersetCard (s none),
        eval (Sum.elim z (fun _ ↦ w)) (∏ j ∈ S, X (Sum.inr j : ι ⊕ Fin d)) =
          w ^ s none := fun S hS ↦ by rw [map_prod]; simp [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hopt_some : Option.elim' w z ∘ Option.some = z := by ext i; rfl
  rw [map_mul, map_mul, eval_C, eval_rename, helem, monomial_option_decomp s (P.coeff s),
    map_mul, map_mul, eval_C, map_pow, eval_X, eval_rename, Sum.elim_comp_inl, hopt_some]
  simp only [Option.elim'_none]
  calc P.coeff s * (d.choose (s none) : K)⁻¹ *
        eval z (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1) *
        ((d.choose (s none) : K) * w ^ s none)
      = P.coeff s * ((d.choose (s none) : K)⁻¹ * (d.choose (s none) : K)) *
          (w ^ s none *
            eval z (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1)) := by
        ring
    _ = P.coeff s * (w ^ s none *
          eval z (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) 1)) := by
        rw [inv_mul_cancel₀ hchoose_ne, mul_one]

/-- Diagonal evaluation of `symmPolarize d P` at `Sum.elim z (fun _ ↦ w)` restores `P` when
`P.degreeOf none ≤ d`. -/
@[simp] theorem eval_symmPolarize_diag {d : ℕ} {P : MvPolynomial (Option ι) ℂ}
    (hdeg : P.degreeOf none ≤ d) (z : ι → ℂ) (w : ℂ) :
    eval (Sum.elim z (fun _ ↦ w)) (symmPolarize d P) = eval (Option.elim' w z) P :=
  eval_diag_aux hdeg z w

/-- Diagonal evaluation of `symmPolarizeReal d P` at `Sum.elim z (fun _ ↦ w)` restores `P` when
`P.degreeOf none ≤ d`. -/
@[simp] theorem eval_symmPolarizeReal_diag {d : ℕ} {P : MvPolynomial (Option ι) ℝ}
    (hdeg : P.degreeOf none ≤ d) (z : ι → ℝ) (w : ℝ) :
    eval (Sum.elim z (fun _ ↦ w)) (symmPolarizeReal d P) = eval (Option.elim' w z) P :=
  eval_diag_aux hdeg z w

private def optionSwap (ι : Type*) : Option (Option ι) ≃ Option (Option ι) where
  toFun | none => some none | some none => none | some (some i) => some (some i)
  invFun | none => some none | some none => none | some (some i) => some (some i)
  left_inv o := by rcases o with _ | (_ | i) <;> rfl
  right_inv o := by rcases o with _ | (_ | i) <;> rfl

private def optionSumSuccEquiv (ι : Type*) (d : ℕ) : Option ι ⊕ Fin d ≃ ι ⊕ Fin (d + 1) where
  toFun | Sum.inl none => Sum.inr 0 | Sum.inl (some i) => Sum.inl i | Sum.inr j => Sum.inr j.succ
  invFun
    | Sum.inl i => Sum.inl (some i)
    | Sum.inr j => Fin.cases (Sum.inl none) (fun j' ↦ Sum.inr j') j
  left_inv u := by rcases u with (_ | i) | j <;> simp
  right_inv u := by
    rcases u with i | j
    · rfl
    · refine Fin.cases ?_ (fun _ ↦ ?_) j
      · rfl
      · simp

private lemma rename_symmPolarize_oneStepPolarize (d : ℕ) (P : MvPolynomial (Option ι) ℂ) :
    rename (optionSumSuccEquiv ι d)
      (symmPolarize d (rename (optionSwap ι) (oneStepPolarize (d + 1) P))) =
    symmPolarize (d + 1) P := by
  classical
  have hsum : P = ∑ s ∈ P.support, monomial s (P.coeff s) := P.support_sum_monomial_coeff.symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  induction P.support using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, oneStepPolarize_add, map_add, symmPolarize_add, map_add, ih,
      symmPolarize_add]
    congr 1
    rw [monomial_option_decomp s (P.coeff s), oneStepPolarize_C_mul, map_mul, rename_C,
      symmPolarize_C_mul, map_mul, rename_C, symmPolarize_C_mul]
    congr 1
    set m_ι := s.comapDomain Option.some (Option.some_injective ι).injOn
    set Q : MvPolynomial ι ℂ := monomial m_ι 1
    set k : ℕ := s none
    ext m
    have hcoeff_ren : ∀ X : MvPolynomial (Option ι ⊕ Fin d) ℂ,
        (rename (optionSumSuccEquiv ι d) X).coeff m =
          X.coeff (m.mapDomain (optionSumSuccEquiv ι d).symm) := fun X ↦ by
      have hid : rename (optionSumSuccEquiv ι d).symm (rename (optionSumSuccEquiv ι d) X) = X := by
        simp [rename_rename]
      rw [← hid, coeff_rename_mapDomain _ (optionSumSuccEquiv ι d).symm.injective, hid]
    rw [hcoeff_ren, coeff_symmPolarize, coeff_symmPolarize]
    set m' := m.mapDomain (optionSumSuccEquiv ι d).symm
    have hm'_inr : ∀ j : Fin d, m' (Sum.inr j) = m (Sum.inr j.succ) := fun j ↦ by
      have : (optionSumSuccEquiv ι d).symm.symm (Sum.inr j) = Sum.inr j.succ := rfl
      rw [Finsupp.mapDomain_equiv_apply, this]
    have hm'_inl_none : m' (Sum.inl none) = m (Sum.inr 0) := by
      have : (optionSumSuccEquiv ι d).symm.symm (Sum.inl none) = Sum.inr 0 := rfl
      rw [Finsupp.mapDomain_equiv_apply, this]
    have hm'_inl_some : ∀ i : ι, m' (Sum.inl (some i)) = m (Sum.inl i) := fun i ↦ by
      have : (optionSumSuccEquiv ι d).symm.symm (Sum.inl (some i)) = Sum.inl i := rfl
      rw [Finsupp.mapDomain_equiv_apply, this]
    set q := m'.mapDomain (Sum.elim Option.some (fun _ ↦ none))
    have hq_none : q none = ∑ j : Fin d, m (Sum.inr j.succ) := by
      simp [q, mapDomain_collapse_none, hm'_inr]
    have hq_some_none : q (some none) = m (Sum.inr 0) := by
      simp [q, mapDomain_collapse_some, hm'_inl_none]
    have hq_some_some : ∀ i : ι, q (some (some i)) = m (Sum.inl i) := fun i ↦ by
      simp [q, mapDomain_collapse_some, hm'_inl_some]
    set R := oneStepPolarize (d + 1) (X none ^ k * rename Option.some Q)
    have hswap_coeff :
        (rename (optionSwap ι) R).coeff q = R.coeff (q.mapDomain (optionSwap ι)) := by
      have hid : rename (optionSwap ι) (rename (optionSwap ι) R) = R := by
        simp [rename_rename, show (optionSwap ι) ∘ (optionSwap ι) = id from
          funext (optionSwap ι).left_inv]
      rw [← hid, coeff_rename_mapDomain _ (optionSwap ι).injective, hid]
    rw [hswap_coeff]
    set q' := q.mapDomain (optionSwap ι)
    have hq'_none : q' none = m (Sum.inr 0) := by
      have : (optionSwap ι).symm none = some none := rfl
      simp [q', Finsupp.mapDomain_equiv_apply, this, hq_some_none]
    have hq'_some_none : q' (some none) = ∑ j : Fin d, m (Sum.inr j.succ) := by
      have : (optionSwap ι).symm (some none) = none := rfl
      simp [q', Finsupp.mapDomain_equiv_apply, this, hq_none]
    have hq'_some_some : ∀ i : ι, q' (some (some i)) = m (Sum.inl i) := fun i ↦ by
      have : (optionSwap ι).symm (some (some i)) = some (some i) := rfl
      simp [q', Finsupp.mapDomain_equiv_apply, this, hq_some_some]
    by_cases hall : ∀ j : Fin (d + 1), m (Sum.inr j) ≤ 1
    · have hall' : ∀ j : Fin d, m' (Sum.inr j) ≤ 1 := fun j ↦ hm'_inr j ▸ hall j.succ
      rw [ite_eq_left hall', ite_eq_left hall]
      set k' : ℕ := ∑ j : Fin d, m (Sum.inr j.succ)
      have hk'_le : k' ≤ d := (Finset.sum_le_sum fun j _ ↦ hall j.succ).trans (by simp)
      have hsum_inr : ∑ j : Fin (d + 1), m (Sum.inr j) = m (Sum.inr 0) + k' :=
        Fin.sum_univ_succ fun j ↦ m (Sum.inr j)
      have hsum_m' : ∑ j : Fin d, m' (Sum.inr j) = k' := by simp [k', hm'_inr]
      rw [hsum_m', hsum_inr]
      set s₀ := m.mapDomain (Sum.elim Option.some (fun _ ↦ none))
      have hs₀_none : s₀ none = m (Sum.inr 0) + k' := by rw [mapDomain_collapse_none, hsum_inr]
      have hs₀_some : ∀ i : ι, s₀ (some i) = m (Sum.inl i) := mapDomain_collapse_some (d + 1) m
      have hPQ_coeff : (X none ^ k * rename Option.some Q).coeff s₀ =
          if k = m (Sum.inr 0) + k' ∧ ∀ i, m_ι i = m (Sum.inl i) then 1 else 0 := by
        have hmon : X none ^ k * rename Option.some Q =
            monomial (m_ι.mapDomain Option.some + Finsupp.single none k) 1 := by
          dsimp [Q]; rw [X_pow_eq_monomial, rename_monomial, monomial_mul_monomial]; simp [add_comm]
        simp_rw [hmon, coeff_monomial, eq_comm (a := s₀)]
        have heq_s : m_ι.mapDomain Option.some + Finsupp.single none k = s₀ ↔
            k = m (Sum.inr 0) + k' ∧ ∀ i, m_ι i = m (Sum.inl i) := by
          have h0 : (m_ι.mapDomain Option.some) none = 0 :=
            Finsupp.mapDomain_of_notMem_range m_ι none option_none_notMem_range_some
          refine ⟨fun h ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨hk_eq, hi_eq⟩ ↦ ?_⟩
          · have hn := congrArg (fun f : Option ι →₀ ℕ ↦ f none) h
            simpa [h0, hs₀_none] using hn
          · have hi := congrArg (fun f : Option ι →₀ ℕ ↦ f (some i)) h
            simpa [Finsupp.mapDomain_apply_of_injective (Option.some_injective ι),
              Finsupp.single_eq_of_ne (Option.some_ne_none i), hs₀_some] using hi
          · ext (_ | i)
            · simp [h0, hs₀_none, hk_eq]
            · simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective ι),
                Finsupp.single_eq_of_ne (Option.some_ne_none i), hs₀_some, hi_eq]
        by_cases h1 : m_ι.mapDomain Option.some + Finsupp.single none k = s₀
        · rw [ite_eq_left h1, ite_eq_left (heq_s.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt heq_s.mpr h1)]
      have hmon_a : ∀ (a b : ℕ) (c : ℂ),
          (C c * X none ^ a * X (some none) ^ b *
            rename (Option.some ∘ Option.some) Q).coeff q' =
          if a = m (Sum.inr 0) ∧ b = k' ∧ ∀ i, m_ι i = m (Sum.inl i) then c else 0 := by
        intro a b c
        let φ₂ : ι → Option (Option ι) := fun i ↦ some (some i)
        have hm1 : C c * X none ^ a * X (some none) ^ b * rename (Option.some ∘ Option.some) Q =
            monomial
              (m_ι.mapDomain φ₂ + Finsupp.single none a + Finsupp.single (some none) b) c := by
          dsimp [Q, φ₂]
          rw [C_apply, X_pow_eq_monomial, X_pow_eq_monomial, rename_monomial,
            monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial]
          simp [add_comm, add_left_comm, add_assoc]
        simp_rw [hm1, coeff_monomial, eq_comm (a := q')]
        have hinj2 : Function.Injective φ₂ :=
          (Option.some_injective _).comp (Option.some_injective ι)
        have hnr1 : (none : Option (Option ι)) ∉ Set.range φ₂ := by
          rintro ⟨i, hi'⟩; exact Option.some_ne_none _ hi'
        have hnr2 : (some none : Option (Option ι)) ∉ Set.range φ₂ := by
          rintro ⟨i, hi'⟩; exact Option.some_ne_none i (Option.some.inj hi')
        have h0_1 : (m_ι.mapDomain φ₂) none = 0 := Finsupp.mapDomain_of_notMem_range m_ι none hnr1
        have h0_2 : (m_ι.mapDomain φ₂) (some none) = 0 :=
          Finsupp.mapDomain_of_notMem_range m_ι (some none) hnr2
        have hiff : m_ι.mapDomain φ₂ + Finsupp.single none a + Finsupp.single (some none) b = q' ↔
            a = m (Sum.inr 0) ∧ b = k' ∧ ∀ i, m_ι i = m (Sum.inl i) := by
          refine ⟨fun h ↦ ⟨?_, ?_, fun i ↦ ?_⟩, fun ⟨ha, hb, hi⟩ ↦ ?_⟩
          · have hn := congrArg (fun f : Option (Option ι) →₀ ℕ ↦ f none) h
            simpa [h0_1, Finsupp.single_eq_of_ne (Option.some_ne_none none).symm, hq'_none] using hn
          · have hsn := congrArg (fun f : Option (Option ι) →₀ ℕ ↦ f (some none)) h
            simpa [h0_2, Finsupp.single_eq_of_ne (Option.some_ne_none none), hq'_some_none]
              using hsn
          · have hss := congrArg (fun f : Option (Option ι) →₀ ℕ ↦ f (φ₂ i)) h
            have hne1 : φ₂ i ≠ none := Option.some_ne_none _
            have hne2 : φ₂ i ≠ some none := fun h0 ↦ Option.some_ne_none i (Option.some.inj h0)
            simpa [Finsupp.mapDomain_apply_of_injective hinj2, Finsupp.single_eq_of_ne hne1,
              Finsupp.single_eq_of_ne hne2, φ₂, hq'_some_some] using hss
          · ext (_ | _ | i)
            · simp [h0_1, Finsupp.single_eq_of_ne (Option.some_ne_none none).symm, hq'_none, ha]
            · simp [h0_2, Finsupp.single_eq_of_ne (Option.some_ne_none none), hq'_some_none, hb]
            · have hmap : (m_ι.mapDomain φ₂) (some (some i)) = m_ι i :=
                Finsupp.mapDomain_apply_of_injective hinj2 m_ι i
              simp [hmap, hq'_some_some, hi]
        by_cases h1 : m_ι.mapDomain φ₂ + Finsupp.single none a + Finsupp.single (some none) b = q'
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
      have hR_coeff : R.coeff q' =
          if m (Sum.inr 0) = 0 then
            if k = k' ∧ ∀ i, m_ι i = m (Sum.inl i) then
              1 - (k' : ℂ) * (((d + 1 : ℕ) : ℂ))⁻¹
            else 0
          else
            if k = k' + 1 ∧ ∀ i, m_ι i = m (Sum.inl i) then
              ((k' + 1 : ℕ) : ℂ) * (((d + 1 : ℕ) : ℂ))⁻¹
            else 0 := by
        change (oneStepPolarize (d + 1) (X none ^ k * rename Option.some Q)).coeff q' = _
        rw [oneStepPolarize_X_none_pow_mul_rename]
        have hb0 : m (Sum.inr 0) = 0 ∨ m (Sum.inr 0) = 1 := by have := hall 0; omega
        by_cases hk0 : k = 0
        · rw [ite_eq_left hk0]
          have h1 := hmon_a 0 0 1
          simp only [map_one, pow_zero, mul_one, one_mul] at h1
          rw [h1, hk0]
          rcases hb0 with hm0 | hm1
          · rw [hm0, ite_eq_left rfl]
            by_cases hk'0 : k' = 0
            · rw [hk'0]; simp
            · have h0ne : ¬ (0 = k') := Ne.symm hk'0; simp [h0ne]
          · rw [hm1]; simp
        · rw [ite_eq_right hk0, add_mul]
          have hadd_c : ∀ A B : MvPolynomial (Option (Option ι)) ℂ,
              (A + B).coeff q' = A.coeff q' + B.coeff q' := fun _ _ ↦ rfl
          rw [hadd_c]
          have h1 := hmon_a 0 k (1 - (k : ℂ) * (((d + 1 : ℕ) : ℂ))⁻¹)
          have h2 := hmon_a 1 (k - 1) ((k : ℂ) * (((d + 1 : ℕ) : ℂ))⁻¹)
          simp only [pow_zero, pow_one, mul_one] at h1 h2
          rw [h1, h2]
          rcases hb0 with hm0 | hm1
          · rw [hm0, ite_eq_left rfl]
            simp only [true_and, one_ne_zero, false_and, ↓reduceIte, add_zero]
            by_cases hkk' : k = k' <;> simp [hkk']
          · rw [hm1, ite_eq_right one_ne_zero]
            simp only [zero_ne_one, false_and, ↓reduceIte, zero_add, true_and]
            by_cases hkk' : k = k' + 1
            · simp [hkk']
            · have hsub_ne : k - 1 ≠ k' := by omega
              simp [hkk', hsub_ne]
      rw [hR_coeff, hPQ_coeff]
      have hb0 : m (Sum.inr 0) = 0 ∨ m (Sum.inr 0) = 1 := by have := hall 0; omega
      have hd1_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      have hdc_ne : (d.choose k' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk'_le).ne'
      rcases hb0 with hm0 | hm1
      · rw [hm0, zero_add, ite_eq_left rfl]
        split_ifs with hcond
        · rw [mul_one]
          have hchoose_ne : ((d + 1).choose k' : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
          have hid : ((d + 1 : ℕ) : ℂ) - (k' : ℂ) = ((d + 1 - k' : ℕ) : ℂ) :=
            (Nat.cast_sub (by omega)).symm
          have hid_c : (d.choose k' : ℂ) * ((d + 1 : ℕ) : ℂ) =
              ((d + 1).choose k' : ℂ) * (((d + 1 : ℕ) : ℂ) - (k' : ℂ)) := by
            rw [hid]; exact_mod_cast Nat.choose_mul_succ_eq d k'
          field_simp [hd1_ne, hdc_ne, hchoose_ne]
          linear_combination -hid_c
        · simp
      · rw [hm1, add_comm 1 k', ite_eq_right one_ne_zero]
        split_ifs with hcond
        · rw [mul_one]
          have hchoose_ne : ((d + 1).choose (k' + 1) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
          have hid_c : ((d + 1 : ℕ) : ℂ) * (d.choose k' : ℂ) =
              ((d + 1).choose (k' + 1) : ℂ) * ((k' + 1 : ℕ) : ℂ) := by
            exact_mod_cast Nat.add_one_mul_choose_eq d k'
          field_simp [hd1_ne, hdc_ne, hchoose_ne]
          linear_combination -hid_c
        · simp
    · rw [ite_eq_right hall]
      by_cases hall' : ∀ j : Fin d, m' (Sum.inr j) ≤ 1
      · rw [ite_eq_left hall']
        have hm0_gt : 1 < m (Sum.inr 0) := by
          by_contra hle0
          exact hall fun j ↦ Fin.cases (by omega) (fun j' ↦ hm'_inr j' ▸ hall' j') j
        have hR0 : R.coeff q' = 0 := by
          by_contra hne
          have := (monomial_le_degreeOf none (mem_support_iff.mpr hne)).trans
            (degreeOf_oneStepPolarize_none_le (d + 1) _)
          rw [hq'_none] at this; omega
        rw [hR0, mul_zero]
      · rw [ite_eq_right hall']

/-- **Walsh symmetric multi-affine polarization theorem.**
If `P : MvPolynomial (Option ι) ℂ` is half-plane stable and `P.degreeOf none ≤ d`, then
`symmPolarize d P` is half-plane stable. -/
theorem IsHalfPlaneStable.symmPolarize {d : ℕ} {P : MvPolynomial (Option ι) ℂ}
    (hP : P.IsHalfPlaneStable) (hdeg : P.degreeOf none ≤ d) :
    (MvPolynomial.symmPolarize d P).IsHalfPlaneStable := by
  induction d generalizing ι with
  | zero =>
    refine isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_
    have hz_eq : z = Sum.elim (z ∘ Sum.inl) (fun _ : Fin 0 ↦ Complex.I) := by
      ext u
      rcases u with i | j
      · rfl
      · exact Fin.elim0 j
    rw [hz_eq, eval_symmPolarize_diag hdeg]
    refine hP.eval_ne_zero fun o ↦ ?_
    rcases o with _ | i <;> [simp; exact hz (Sum.inl i)]
  | succ d ih =>
    have hswap : (MvPolynomial.rename (optionSwap ι)
        (MvPolynomial.oneStepPolarize (d + 1) P)).IsHalfPlaneStable :=
      (IsHalfPlaneStable.oneStepPolarize hP (Nat.succ_pos d) hdeg).rename (optionSwap ι)
    have hdeg_swap : (MvPolynomial.rename (optionSwap ι)
        (MvPolynomial.oneStepPolarize (d + 1) P)).degreeOf none ≤ d := by
      classical
      refine degreeOf_le_iff.mpr fun s hs ↦ ?_
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp
        (by rwa [support_rename_of_injective (optionSwap ι).injective] at hs)
      have htn : (t.mapDomain (optionSwap ι)) none = t (some none) := by
        have : (optionSwap ι).symm none = some none := rfl
        simp [Finsupp.mapDomain_equiv_apply, this]
      rw [htn]
      exact (monomial_le_degreeOf (some none) ht).trans
        (degreeOf_oneStepPolarize_some_none_le (Nat.succ_pos d) hdeg)
    have hpol := (ih hswap hdeg_swap).rename (optionSumSuccEquiv ι d)
    rwa [rename_symmPolarize_oneStepPolarize] at hpol

end SymmPolarize

/-! ### Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Positive Walsh polarization witness:** `P = (X none + 1) ^ 2` on `Option Empty` is half-plane
stable of coordinate degree `2`, so `symmPolarize 2 P` is multi-affine in both `Fin 2` variables and
half-plane stable. -/
theorem isHalfPlaneStable_symmPolarize_witness :
    let P : MvPolynomial (Option Empty) ℂ := (X none + 1) ^ 2
    (symmPolarize 2 P).IsHalfPlaneStable ∧
      ∀ j : Fin 2, (symmPolarize 2 P).degreeOf (Sum.inr j) ≤ 1 := by
  set P : MvPolynomial (Option Empty) ℂ := (X none + 1) ^ 2
  have hP : P.IsHalfPlaneStable :=
    IsHalfPlaneStable.pow (isHalfPlaneStable_iff_forall.mpr fun z hz h0 ↦ by
      simp only [map_add, eval_X, map_one] at h0
      have := congrArg Complex.im h0; simp at this; linarith [hz none]) 2
  have hdeg : P.degreeOf none ≤ 2 := by
    dsimp [P]
    refine (degreeOf_pow_le none _ 2).trans ?_
    have h1 : (X none + 1 : MvPolynomial (Option Empty) ℂ).degreeOf none ≤ 1 :=
      (degreeOf_add_le none _ _).trans (max_le (by rw [degreeOf_X_self]) (by simp))
    omega
  exact ⟨hP.symmPolarize hdeg, degreeOf_symmPolarize_inr_le 2 P⟩

/-- **Degree-bound sharpness for one-step polarization:** `P = (X none + 1) ^ 2 ∈ ℂ[W]` is
half-plane stable of coordinate degree `2 > 1`, while `oneStepPolarize 1 P` vanishes at
`(I, 1 + 2*I) ∈ ℋ²`, showing `P.degreeOf none ≤ d` is indispensable in
`IsHalfPlaneStable.oneStepPolarize`. -/
theorem not_isHalfPlaneStable_oneStepPolarize_degree_lt_witness :
    let P : MvPolynomial (Option Empty) ℂ := (X none + 1) ^ 2
    P.IsHalfPlaneStable ∧
      ¬ (oneStepPolarize 1 P).IsHalfPlaneStable := by
  refine ⟨IsHalfPlaneStable.pow (isHalfPlaneStable_iff_forall.mpr fun z hz h0 ↦ ?_) 2, ?_⟩
  · simp only [map_add, eval_X, map_one] at h0
    have := congrArg Complex.im h0; simp at this; linarith [hz none]
  · intro hstab
    let z : Option (Option Empty) → ℂ := fun o ↦
      match o with
      | none => Complex.I
      | some none => 1 + 2 * Complex.I
      | some (some e) => Empty.elim e
    have hz : ∀ o : Option (Option Empty), 0 < (z o).im := fun o ↦ by
      rcases o with _ | _ | e <;> [simp [z]; simp [z]; exact Empty.elim e]
    have hne := hstab.eval_ne_zero hz
    have hpd : pderiv (none : Option Empty) ((X none + 1 : MvPolynomial (Option Empty) ℂ) ^ 2) =
        2 * (X none + 1) := by rw [pderiv_pow]; simp
    rw [eval_oneStepPolarize, hpd] at hne
    simp only [Function.comp_apply, z, map_pow, map_add, map_mul, eval_X, map_one, map_ofNat,
      Nat.cast_one, inv_one, one_mul] at hne
    exact hne (by ring)

end Witnesses

end MvPolynomial
