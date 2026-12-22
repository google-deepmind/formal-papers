module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.Complex.HalfPlaneStability.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Real Hyperbolic Polynomials, Bivariate Real Stability, and Hyperbolicity Preservers

Foundational definitions and results (under standard Lean axioms) for Pólya–Schur theory on `ℝ[X]`:
univariate real
hyperbolic polynomials (`Polynomial.IsRealHyperbolic`), bivariate real-stable polynomials and their
locally uniform closure (`Polynomial.IsRealStableBivariate`,
`Polynomial.realStableBivariateClosure`), and hyperbolicity-preserving linear operators
(`Polynomial.IsHyperbolicityPreserver`).

## Main declarations

* `Polynomial.IsRealHyperbolic`, `Polynomial.realHyperbolicPolynomials`: univariate real hyperbolic
  polynomials (`p.Splits` over `ℝ`, including `0` by convention), bridged to
  `Polynomial.IsHalfPlaneStable` on `ℂ[X]` via `isRealHyperbolic_iff_eq_zero_or_isHalfPlaneStable`.
* `Polynomial.IsRealHyperbolic.derivative`,
  `Polynomial.IsRealHyperbolic.add_C_mul_derivative`,
  `Polynomial.IsRealHyperbolic.X_mul_sub_C_mul_derivative`,
  `Polynomial.IsRealHyperbolic.C_mul_X_mul_sub_C_mul_derivative`,
  `Polynomial.isRealHyperbolic_of_tendsto_coeff`: differentiation, constant-coefficient and
  Hermite–Laguerre differential perturbations, and closure under bounded-degree coefficientwise
  limits.
* `Polynomial.IsRealStableBivariate`, `Polynomial.realStableBivariateClosure`,
  `Polynomial.isRealStableBivariate_iff_isHalfPlaneStable`,
  `Polynomial.norm_diag_I_mul_le_of_mem_realStableBivariateClosure`,
  `Polynomial.neg_add_mul_exp_neg_mul_mem_realStableBivariateClosure`: bivariate real stability,
  its locally uniform closure on compact subsets of `ℂ × ℂ`, diagonal imaginary-axis modulus
  monotonicity, and exponential bivariate stability witnesses.
* `Polynomial.IsHyperbolicityPreserver`: linear endomorphisms of `ℝ[X]` preserving
  `IsRealHyperbolic`, with closure under identity, zero, differentiation, composition, scalar
  multiplication, and negation.
-/

public section

open Filter Topology

namespace Polynomial

/-! ### Real hyperbolic univariate polynomials -/

/-- A univariate real polynomial is real hyperbolic if it splits completely into linear factors
over `ℝ` (with the zero polynomial real hyperbolic by convention). -/
@[expose] def IsRealHyperbolic (p : ℝ[X]) : Prop :=
  p.Splits

theorem isRealHyperbolic_def (p : ℝ[X]) : IsRealHyperbolic p = p.Splits := rfl

@[grind =] theorem isRealHyperbolic_iff_splits {p : ℝ[X]} :
    IsRealHyperbolic p ↔ p.Splits := Iff.rfl

/-- The set of real hyperbolic univariate polynomials over `ℝ`. -/
@[expose] def realHyperbolicPolynomials : Set ℝ[X] :=
  {p | IsRealHyperbolic p}

theorem realHyperbolicPolynomials_def :
    realHyperbolicPolynomials = {p | IsRealHyperbolic p} := rfl

@[simp, grind =] theorem mem_realHyperbolicPolynomials {p : ℝ[X]} :
    p ∈ realHyperbolicPolynomials ↔ IsRealHyperbolic p := Iff.rfl

@[simp] theorem isRealHyperbolic_zero : IsRealHyperbolic 0 := Splits.zero

@[simp] theorem isRealHyperbolic_one : IsRealHyperbolic 1 := Splits.one

@[simp] theorem isRealHyperbolic_C (a : ℝ) : IsRealHyperbolic (C a) := Splits.C a

@[simp] theorem isRealHyperbolic_X : IsRealHyperbolic X := Splits.X

@[simp] theorem isRealHyperbolic_X_add_C (a : ℝ) : IsRealHyperbolic (X + C a) := Splits.X_add_C a

@[simp] theorem isRealHyperbolic_X_sub_C (a : ℝ) : IsRealHyperbolic (X - C a) := Splits.X_sub_C a

@[simp] theorem isRealHyperbolic_mul {p q : ℝ[X]} (hp : IsRealHyperbolic p)
    (hq : IsRealHyperbolic q) : IsRealHyperbolic (p * q) := hp.mul hq

@[simp] theorem isRealHyperbolic_pow {p : ℝ[X]} (hp : IsRealHyperbolic p) (n : ℕ) :
    IsRealHyperbolic (p ^ n) := hp.pow n

theorem isRealHyperbolic_C_mul (a : ℝ) {p : ℝ[X]} (hp : IsRealHyperbolic p) :
    IsRealHyperbolic (C a * p) := hp.C_mul a

theorem isRealHyperbolic_of_natDegree_le_one {p : ℝ[X]} (hp : p.natDegree ≤ 1) :
    IsRealHyperbolic p := Splits.of_natDegree_le_one hp

@[simp] theorem isRealHyperbolic_neg_iff {p : ℝ[X]} :
    IsRealHyperbolic (-p) ↔ IsRealHyperbolic p := splits_neg_iff

/-- `X ^ 2 + 1` is not real hyperbolic (non-tautology witness). -/
theorem not_isRealHyperbolic_X_sq_add_one : ¬ IsRealHyperbolic (X ^ 2 + 1) := by
  intro h
  have hnd : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hdeg : (X ^ 2 + 1 : ℝ[X]).degree ≠ 0 := degree_ne_of_natDegree_ne (by rw [hnd]; decide)
  obtain ⟨r, hr⟩ := h.exists_eval_eq_zero hdeg
  simp only [eval_add, eval_pow, eval_X, eval_one] at hr
  nlinarith [sq_nonneg r]

/-! ### Upper half-plane criterion, `IsHalfPlaneStable` bridge, and differential operators -/

/-- A real polynomial with no roots in the open upper half-plane is real hyperbolic. -/
theorem isRealHyperbolic_of_aeval_ne_zero_of_im_pos {p : ℝ[X]}
    (hp : ∀ z : ℂ, 0 < z.im → aeval z p ≠ 0) : IsRealHyperbolic p := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · refine Splits.of_splits_algebraMap (A := ℂ) (IsAlgClosed.splits _) fun z hz ↦ ?_
    have hzeval : aeval z p = 0 := (mem_rootSet_of_ne hp0).mp hz
    have him : z.im = 0 := by
      rcases lt_trichotomy z.im 0 with hlt | heq | hgt
      · exfalso
        have hconj_eval : aeval (starRingEnd ℂ z) p = 0 := by
          simpa [aeval_conj] using congrArg (starRingEnd ℂ) hzeval
        exact hp (starRingEnd ℂ z) (by simp [hlt]) hconj_eval
      · exact heq
      · exact (hp z hgt hzeval).elim
    exact ⟨z.re, Complex.ext rfl (by simp [him])⟩

/-- A nonzero real hyperbolic polynomial has no roots in the open upper half-plane. -/
theorem IsRealHyperbolic.aeval_ne_zero_of_im_pos {p : ℝ[X]} (hp : IsRealHyperbolic p)
    (hp0 : p ≠ 0) {z : ℂ} (hz : 0 < z.im) : aeval z p ≠ 0 := by
  intro hzero
  have hmem : z ∈ (p.map (algebraMap ℝ ℂ)).roots := by
    rw [mem_roots (map_ne_zero hp0), IsRoot.def, eval_map_algebraMap]; exact hzero
  rw [hp.roots_map (algebraMap ℝ ℂ), Multiset.mem_map] at hmem
  obtain ⟨r, -, rfl⟩ := hmem
  simp at hz

/-- Exact bridge between `IsRealHyperbolic` on `ℝ[X]` and `IsHalfPlaneStable` on `ℂ[X]`:
`p` is real hyperbolic if and only if `p = 0` or its complexification is half-plane stable. -/
theorem isRealHyperbolic_iff_eq_zero_or_isHalfPlaneStable {p : ℝ[X]} :
    IsRealHyperbolic p ↔ p = 0 ∨ (p.map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [hp0, false_or, isHalfPlaneStable_iff_forall]
    refine ⟨fun hp z hz ↦ ?_, fun hst ↦ ?_⟩
    · rw [eval_map_algebraMap]
      exact hp.aeval_ne_zero_of_im_pos hp0 hz
    · refine isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz ↦ ?_
      rw [← eval_map_algebraMap]
      exact hst z hz

/-- Rolle's theorem for real hyperbolic polynomials: the derivative of a real hyperbolic
polynomial is real hyperbolic. -/
theorem IsRealHyperbolic.derivative {p : ℝ[X]} (hp : IsRealHyperbolic p) :
    IsRealHyperbolic p.derivative := by
  rw [isRealHyperbolic_iff_eq_zero_or_isHalfPlaneStable] at hp ⊢
  rcases hp with rfl | hpst
  · simp
  · by_cases hp' : p.derivative = 0
    · exact Or.inl hp'
    · refine Or.inr ?_
      have hmap' : (p.derivative).map (algebraMap ℝ ℂ) =
          (p.map (algebraMap ℝ ℂ)).derivative := by
        simp [derivative_map]
      have hne : (p.map (algebraMap ℝ ℂ)).derivative ≠ 0 := by
        rw [← hmap']
        exact map_ne_zero hp'
      rw [hmap']
      exact hpst.derivative hne

/-- For every real constant `c ∈ ℝ`, the operator `p ↦ p + c * p'` preserves real
hyperbolicity. -/
theorem IsRealHyperbolic.add_C_mul_derivative {p : ℝ[X]} (hp : IsRealHyperbolic p) (c : ℝ) :
    IsRealHyperbolic (p + C c * p.derivative) := by
  rw [isRealHyperbolic_iff_eq_zero_or_isHalfPlaneStable] at hp ⊢
  rcases hp with rfl | hpst
  · simp
  · refine Or.inr ?_
    have hmap : (p + C c * p.derivative).map (algebraMap ℝ ℂ) =
        p.map (algebraMap ℝ ℂ) + C (c : ℂ) * (p.map (algebraMap ℝ ℂ)).derivative := by
      simp [Polynomial.map_add, Polynomial.map_mul, derivative_map]
    rw [hmap]
    exact hpst.add_C_mul_derivative (by simp)

/-- For `α > 0`, the operator `p ↦ X * p - α * p'` preserves real hyperbolicity. -/
theorem IsRealHyperbolic.X_mul_sub_C_mul_derivative {p : ℝ[X]} {α : ℝ} (hα : 0 < α)
    (hp : IsRealHyperbolic p) : IsRealHyperbolic (X * p - C α * p.derivative) := by
  rw [isRealHyperbolic_iff_eq_zero_or_isHalfPlaneStable] at hp ⊢
  rcases hp with rfl | hpst
  · simp
  · refine Or.inr (isHalfPlaneStable_iff_forall.mpr fun z hz hzero ↦ ?_)
    have hmap : (X * p - C α * p.derivative).map (algebraMap ℝ ℂ) =
        X * p.map (algebraMap ℝ ℂ) - C (α : ℂ) * (p.map (algebraMap ℝ ℂ)).derivative := by
      simp [derivative_map]
    rw [hmap, eval_sub, eval_mul, eval_X, eval_mul, eval_C] at hzero
    have hpeval : (p.map (algebraMap ℝ ℂ)).eval z ≠ 0 := hpst.eval_ne_zero hz
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hratio : (p.map (algebraMap ℝ ℂ)).derivative.eval z /
        (p.map (algebraMap ℝ ℂ)).eval z = z / (α : ℂ) := by
      have h1 : (α : ℂ) * (p.map (algebraMap ℝ ℂ)).derivative.eval z =
          z * (p.map (algebraMap ℝ ℂ)).eval z := (sub_eq_zero.mp hzero).symm
      field_simp [hαc, hpeval]
      linear_combination h1
    have him_nonpos := hpst.im_eval_derivative_div_eval_nonpos hz
    rw [hratio, Complex.div_ofReal_im] at him_nonpos
    linarith [div_pos hz hα]

/-- For `c > 0` and `α > 0`, the operator `p ↦ c * X * p - α * p'` preserves real hyperbolicity. -/
theorem IsRealHyperbolic.C_mul_X_mul_sub_C_mul_derivative {p : ℝ[X]} {c α : ℝ} (hc : 0 < c)
    (hα : 0 < α) (hp : IsRealHyperbolic p) :
    IsRealHyperbolic (C c * X * p - C α * p.derivative) := by
  have hrewrite : C c * X * p - C α * p.derivative = C c * (X * p - C (α / c) * p.derivative) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hc.ne']
  rw [hrewrite]
  exact isRealHyperbolic_C_mul c (hp.X_mul_sub_C_mul_derivative (div_pos hα hc))

/-! ### Closure under bounded-degree coefficientwise limits -/

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_coeff_finset_prod {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ[X]) (hf : ∀ i ∈ s, ∀ k, Continuous fun x ↦ (f i x).coeff k) :
    ∀ k, Continuous fun x ↦ (∏ i ∈ s, f i x).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => intro k; simpa using continuous_const
  | insert a s ha ih =>
    intro k
    have h_eq : (fun x ↦ (∏ i ∈ insert a s, f i x).coeff k) =
        fun x ↦ ∑ p ∈ Finset.antidiagonal k,
          (f a x).coeff p.1 * (∏ i ∈ s, f i x).coeff p.2 := by
      ext x; rw [Finset.prod_insert ha, coeff_mul]
    rw [h_eq]
    exact continuous_sum_finset _ _ fun p _ ↦
      (hf a (Finset.mem_insert_self a s) p.1).mul
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) p.2)

private lemma exists_unit_sphere_factorization {d : ℕ} {p : ℝ[X]} (hp : IsRealHyperbolic p)
    (hdeg : p.natDegree ≤ d) :
    ∃ (c : ℝ) (v : Fin d → Metric.sphere (0 : ℝ × ℝ) 1),
      p = C c * ∏ i : Fin d, (C (v i).val.1 * X - C (v i).val.2) := by
  set l : List ℝ := p.roots.toList
  have hlen : l.length ≤ d := by
    rw [Multiset.length_toList, ← hp.natDegree_eq_card_roots]; exact hdeg
  let nrm : Fin d → ℝ := fun i ↦ if h : i.val < l.length then ‖((1 : ℝ), l[i.val])‖ else 1
  have hnrm_pos : ∀ i : Fin d, 0 < nrm i := fun i ↦ by
    dsimp only [nrm]; split_ifs with h
    · exact norm_pos_iff.mpr (by simp)
    · exact zero_lt_one
  let v : Fin d → Metric.sphere (0 : ℝ × ℝ) 1 := fun i ↦
    if h : i.val < l.length then
      ⟨(nrm i)⁻¹ • ((1 : ℝ), l[i.val]), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hnrm_pos i))]
        have hdef : nrm i = ‖((1 : ℝ), l[i.val])‖ := by simp [nrm, h]
        rw [← hdef, inv_mul_cancel₀ (hnrm_pos i).ne']⟩
    else ⟨((0 : ℝ), (-1 : ℝ)), by rw [mem_sphere_zero_iff_norm, Prod.norm_def]; norm_num⟩
  refine ⟨p.leadingCoeff * ∏ i : Fin d, nrm i, v, ?_⟩
  rw [map_mul, mul_assoc, map_prod, ← Finset.prod_mul_distrib]
  have hfactor : ∀ i : Fin d, C (nrm i) * (C (v i).val.1 * X - C (v i).val.2) =
      if h : i.val < l.length then X - C l[i.val] else 1 := fun i ↦ by
    by_cases h : i.val < l.length
    · simp only [v, h, ↓reduceDIte, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel₀ (hnrm_pos i).ne',
        ← mul_assoc, mul_inv_cancel₀ (hnrm_pos i).ne', one_mul, C_1, one_mul]
    · simp [v, nrm, h]
  simp_rw [hfactor]
  have hprod_eq : (∏ i : Fin d, if h : i.val < l.length then (X - C l[i.val] : ℝ[X]) else 1) =
      (l.map (X - C ·)).prod := by
    rw [Finset.prod_dite, Finset.prod_const_one, mul_one]
    trans ∏ j : Fin l.length, (X - C l[j.val] : ℝ[X])
    · refine Finset.prod_bij (fun x _ ↦ ⟨x.val.val, (Finset.mem_filter.mp x.property).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h)))
        (fun j _ ↦ ⟨⟨⟨j.val, lt_of_lt_of_le j.isLt hlen⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩, by simp, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · rw [← List.prod_ofFn]
      exact congrArg List.prod (List.ext_getElem (by simp) (by simp))
  rw [hprod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, ← hp.eq_prod_roots]

private lemma linear_ne_zero_of_mem_sphere {u : Metric.sphere (0 : ℝ × ℝ) 1} :
    (C u.val.1 * X - C u.val.2 : ℝ[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun q : ℝ[X] ↦ q.coeff 1) h
  have h0 := congrArg (fun q : ℝ[X] ↦ q.coeff 0) h
  simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, sub_zero,
    coeff_zero, coeff_X_zero, mul_zero, coeff_C_zero, zero_sub, neg_eq_zero] at h1 h0
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hzero : u.val = (0 : ℝ × ℝ) := Prod.ext h1 h0
  rw [hzero, norm_zero] at hu
  norm_num at hu

private lemma natDegree_linear_le_one (a b : ℝ) : (C a * X - C b : ℝ[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))

/-- The set of real hyperbolic polynomials of degree at most `d` is closed under
coefficientwise limits. -/
theorem isRealHyperbolic_of_tendsto_coeff {d : ℕ} {P : ℕ → ℝ[X]} {p : ℝ[X]}
    (hP : ∀ m, IsRealHyperbolic (P m)) (hdegP : ∀ m, (P m).natDegree ≤ d)
    (hdegp : p.natDegree ≤ d)
    (hlim : ∀ k, Filter.Tendsto (fun m ↦ (P m).coeff k) Filter.atTop (nhds (p.coeff k))) :
    IsRealHyperbolic p := by
  choose c v hv using fun m ↦ exists_unit_sphere_factorization (hP m) (hdegP m)
  obtain ⟨v₀, -, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_univ (X := Fin d → Metric.sphere (0 : ℝ × ℝ) 1)).isSeqCompact
      (fun m ↦ Set.mem_univ (v m))
  let Q : (Fin d → Metric.sphere (0 : ℝ × ℝ) 1) → ℝ[X] :=
    fun w ↦ ∏ i : Fin d, (C (w i).val.1 * X - C (w i).val.2)
  have hQ_cont : ∀ k, Continuous fun w ↦ (Q w).coeff k := by
    refine continuous_coeff_finset_prod Finset.univ
      (fun i (w : Fin d → Metric.sphere (0 : ℝ × ℝ) 1) ↦ C (w i).val.1 * X - C (w i).val.2)
      fun i _ k ↦ ?_
    have hfst : Continuous fun w : Fin d → Metric.sphere (0 : ℝ × ℝ) 1 ↦ (w i).val.1 :=
      continuous_fst.comp (continuous_subtypeVal.comp (continuous_apply i))
    have hsnd : Continuous fun w : Fin d → Metric.sphere (0 : ℝ × ℝ) 1 ↦ (w i).val.2 :=
      continuous_snd.comp (continuous_subtypeVal.comp (continuous_apply i))
    rcases k with _ | _ | k
    · simpa [coeff_sub, coeff_C_mul, coeff_X_zero, coeff_C_zero] using hsnd.neg
    · simpa [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_succ] using hfst
    · have hzero : (fun w : Fin d → Metric.sphere (0 : ℝ × ℝ) 1 ↦
          (C (w i).val.1 * X - C (w i).val.2 : ℝ[X]).coeff (k + 2)) = fun _ ↦ 0 := by
        ext w
        simp [coeff_C_succ]
      rw [hzero]; exact continuous_const
  have hQ_lim : ∀ k, Tendsto (fun m ↦ (Q (v (φ m))).coeff k) atTop (𝓝 ((Q v₀).coeff k)) :=
    fun k ↦ (hQ_cont k).continuousAt.tendsto.comp hφ_tendsto
  have hQ0_ne : Q v₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ linear_ne_zero_of_mem_sphere
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, (Q v₀).coeff k₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hQ0_ne (by
      ext k
      simpa using hall k)
  have hP_sub : ∀ k, Tendsto (fun m ↦ (P (φ m)).coeff k) atTop (𝓝 (p.coeff k)) :=
    fun k ↦ (hlim k).comp hφ_mono.tendsto_atTop
  have hc_lim : Tendsto (fun m ↦ c (φ m)) atTop (𝓝 (p.coeff k₀ / (Q v₀).coeff k₀)) := by
    refine ((hP_sub k₀).div (hQ_lim k₀) hk₀).congr' ?_
    filter_upwards [(hQ_lim k₀).eventually_ne hk₀] with m hm
    dsimp only [Pi.div_apply]; rw [hv (φ m), coeff_C_mul]
    exact mul_div_cancel_right₀ (c (φ m)) hm
  set c₀ : ℝ := p.coeff k₀ / (Q v₀).coeff k₀
  have hp_eq : p = C c₀ * Q v₀ := by
    ext k
    by_cases hk : k ≤ d
    · exact tendsto_nhds_unique (hP_sub k)
        (by simpa only [coeff_C_mul, hv (φ _)] using hc_lim.mul (hQ_lim k))
    · have hlt : d < k := not_le.mp hk
      have hdegQ : (C c₀ * Q v₀).natDegree ≤ d :=
        (natDegree_C_mul_le c₀ (Q v₀)).trans <| (natDegree_prod_le Finset.univ _).trans <| by
          calc ∑ i : Fin d, (C (v₀ i).val.1 * X - C (v₀ i).val.2 : ℝ[X]).natDegree
              ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ ↦ natDegree_linear_le_one _ _
            _ = d := by simp
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegp hlt),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegQ hlt)]
  rw [hp_eq]
  exact isRealHyperbolic_C_mul c₀ (Splits.prod fun i _ ↦
    isRealHyperbolic_of_natDegree_le_one (natDegree_linear_le_one _ _))

/-! ### Vieta sign constraint and imaginary-axis modulus monotonicity -/

private lemma multiset_esymm_one (s : Multiset ℝ) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

private lemma multiset_sum_sq_eq_sum_map_sq_add_two_mul_esymm (s : Multiset ℝ) :
    s.sum ^ 2 = (s.map (· ^ 2)).sum + 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty =>
    have h0 : Multiset.powersetCard 2 (0 : Multiset ℝ) = 0 := rfl
    simp [Multiset.esymm, h0]
  | cons a s ih =>
    have hesymm : (a ::ₘ s).esymm 2 = a * s.sum + s.esymm 2 := by
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
        Multiset.sum_add, Multiset.map_map, Function.comp_def, Multiset.prod_cons,
        Multiset.sum_map_mul_left, add_comm]
      have h1 : ((s.powersetCard 1).map Multiset.prod).sum = s.sum := multiset_esymm_one s
      rw [h1]
    simp only [Multiset.sum_cons, Multiset.map_cons, hesymm]
    linarith [ih]

/-- If a real hyperbolic polynomial `p` of degree `m ≥ 2` has positive leading coefficient and
vanishing `(m - 1)`-st coefficient, then its `(m - 2)`-nd coefficient is nonpositive. -/
theorem IsRealHyperbolic.coeff_sub_two_le_zero_of_coeff_sub_one_eq_zero {p : ℝ[X]} {m : ℕ}
    (hp : IsRealHyperbolic p) (hm : 2 ≤ m) (hdeg : p.natDegree = m)
    (hlc : 0 < p.leadingCoeff) (h1 : p.coeff (m - 1) = 0) :
    p.coeff (m - 2) ≤ 0 := by
  have hv1 := coeff_eq_esymm_roots_of_splits hp (k := m - 1) (by omega)
  have hv2 := coeff_eq_esymm_roots_of_splits hp (k := m - 2) (by omega)
  rw [hdeg, show m - (m - 1) = 1 by omega, pow_one, multiset_esymm_one] at hv1
  rw [hdeg, show m - (m - 2) = 2 by omega] at hv2
  have hsum : p.roots.sum = 0 := by
    rw [h1] at hv1
    exact (mul_eq_zero.mp (by linarith : p.leadingCoeff * p.roots.sum = 0)).resolve_left hlc.ne'
  have hsq := multiset_sum_sq_eq_sum_map_sq_add_two_mul_esymm p.roots
  rw [hsum, zero_pow two_ne_zero] at hsq
  have hsq_nonneg : 0 ≤ (p.roots.map (· ^ 2)).sum :=
    Multiset.sum_nonneg fun x hx ↦ by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg r
  have hcoeff : p.coeff (m - 2) = p.leadingCoeff * p.roots.esymm 2 := by simpa using hv2
  rw [hcoeff]
  exact mul_nonpos_of_nonneg_of_nonpos hlc.le (by linarith)

private lemma norm_multiset_prod_complex (s : Multiset ℂ) : ‖s.prod‖ = (s.map (‖·‖)).prod :=
  Multiset.induction_on s (by simp) fun a s ih ↦ by simp [ih]

private lemma multiset_prod_le_prod_of_le {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) : (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine mul_le_mul (hfg a (Multiset.mem_cons_self a s))
      (ih (fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))
        (fun b hb ↦ hfg b (Multiset.mem_cons_of_mem hb)))
      (Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx; exact hf b (Multiset.mem_cons_of_mem hb))
      ((hf a (Multiset.mem_cons_self a s)).trans (hfg a (Multiset.mem_cons_self a s)))

/-- Along the nonnegative imaginary axis `y ↦ y * I`, the modulus of any real hyperbolic
polynomial is nondecreasing. -/
theorem IsRealHyperbolic.norm_aeval_I_mul_mono {p : ℝ[X]} (hp : IsRealHyperbolic p)
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    ‖aeval ((y₁ : ℂ) * Complex.I) p‖ ≤ ‖aeval ((y₂ : ℂ) * Complex.I) p‖ := by
  have hnorm : ∀ y : ℝ, ‖aeval ((y : ℂ) * Complex.I) p‖ =
      ‖(p.leadingCoeff : ℂ)‖ *
        (p.roots.map fun r : ℝ ↦ ‖(y : ℂ) * Complex.I - (r : ℂ)‖).prod := fun y ↦ by
    conv_lhs => rw [hp.eq_prod_roots]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map, norm_mul,
      norm_multiset_prod_complex, Multiset.map_map]
    simp [Function.comp_def, aeval_X, aeval_C]
  rw [hnorm y₁, hnorm y₂]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine multiset_prod_le_prod_of_le p.roots _ _ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
  have hsq : ∀ y : ℝ, ‖(y : ℂ) * Complex.I - (r : ℂ)‖ ^ 2 = r ^ 2 + y ^ 2 := fun y ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  nlinarith [hsq y₁, hsq y₂, norm_nonneg ((y₁ : ℂ) * Complex.I - (r : ℂ)),
    norm_nonneg ((y₂ : ℂ) * Complex.I - (r : ℂ))]

/-! ### Bivariate real stability and locally uniform closure -/

/-- A bivariate real polynomial is real stable if it does not vanish whenever both complex
arguments lie in the open upper half-plane, i.e. its complexification is half-plane stable on
`MvPolynomial (Fin 2) ℂ`. -/
@[expose] def IsRealStableBivariate (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  (MvPolynomial.map (algebraMap ℝ ℂ) p).IsHalfPlaneStable

/-- Exact bridge between `IsRealStableBivariate` and `MvPolynomial.IsHalfPlaneStable` on
`MvPolynomial (Fin 2) ℂ`. -/
theorem isRealStableBivariate_iff_isHalfPlaneStable {p : MvPolynomial (Fin 2) ℝ} :
    IsRealStableBivariate p ↔ (MvPolynomial.map (algebraMap ℝ ℂ) p).IsHalfPlaneStable :=
  Iff.rfl

@[simp, grind =] theorem isRealStableBivariate_iff {p : MvPolynomial (Fin 2) ℝ} :
    IsRealStableBivariate p ↔
      ∀ z w : ℂ, 0 < z.im → 0 < w.im → MvPolynomial.aeval ![z, w] p ≠ 0 := by
  rw [isRealStableBivariate_iff_isHalfPlaneStable, MvPolynomial.isHalfPlaneStable_iff_forall]
  refine ⟨fun hst z w hz hw ↦ ?_, fun hp v hv ↦ ?_⟩
  · rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    refine hst ![z, w] fun i ↦ ?_
    fin_cases i <;> assumption
  · have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv_eq, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact hp (v 0) (v 1) (hv 0) (hv 1)

theorem isRealStableBivariate_def (p : MvPolynomial (Fin 2) ℝ) :
    IsRealStableBivariate p =
      (∀ z w : ℂ, 0 < z.im → 0 < w.im → MvPolynomial.aeval ![z, w] p ≠ 0) :=
  propext isRealStableBivariate_iff

/-- The closure of the set of real-stable bivariate polynomials under locally uniform convergence
(uniform convergence on every compact subset of `ℂ × ℂ`). -/
@[expose] def realStableBivariateClosure : Set (ℂ → ℂ → ℂ) :=
  {F | ∃ P : ℕ → MvPolynomial (Fin 2) ℝ, (∀ n, IsRealStableBivariate (P n)) ∧
    ∀ K : Set (ℂ × ℂ), IsCompact K →
      TendstoUniformlyOn (fun n (zw : ℂ × ℂ) ↦ MvPolynomial.aeval ![zw.1, zw.2] (P n))
        (fun zw : ℂ × ℂ ↦ F zw.1 zw.2) Filter.atTop K}

theorem realStableBivariateClosure_def :
    realStableBivariateClosure =
      {F | ∃ P : ℕ → MvPolynomial (Fin 2) ℝ, (∀ n, IsRealStableBivariate (P n)) ∧
        ∀ K : Set (ℂ × ℂ), IsCompact K →
          TendstoUniformlyOn (fun n (zw : ℂ × ℂ) ↦ MvPolynomial.aeval ![zw.1, zw.2] (P n))
            (fun zw : ℂ × ℂ ↦ F zw.1 zw.2) Filter.atTop K} := rfl

@[simp, grind =] theorem mem_realStableBivariateClosure {F : ℂ → ℂ → ℂ} :
    F ∈ realStableBivariateClosure ↔
      ∃ P : ℕ → MvPolynomial (Fin 2) ℝ, (∀ n, IsRealStableBivariate (P n)) ∧
        ∀ K : Set (ℂ × ℂ), IsCompact K →
          TendstoUniformlyOn (fun n (zw : ℂ × ℂ) ↦ MvPolynomial.aeval ![zw.1, zw.2] (P n))
            (fun zw : ℂ × ℂ ↦ F zw.1 zw.2) Filter.atTop K :=
  Iff.rfl

/-- `X 0 + X 1` is real stable (non-vacuity witness). -/
theorem isRealStableBivariate_X_add_X :
    IsRealStableBivariate (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  rw [isRealStableBivariate_iff_isHalfPlaneStable, map_add, MvPolynomial.map_X,
    MvPolynomial.map_X]
  exact MvPolynomial.isHalfPlaneStable_X_add_X_finTwo

/-- `X 0 * X 1 + 1` is not real stable (non-tautology witness). -/
theorem not_isRealStableBivariate_X_mul_X_add_one :
    ¬ IsRealStableBivariate (MvPolynomial.X 0 * MvPolynomial.X 1 + 1) := by
  rw [isRealStableBivariate_iff]
  exact fun h ↦ h Complex.I Complex.I (by simp) (by simp) (by simp)

private lemma aeval_diag_mvPolynomial (q : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    aeval z (MvPolynomial.eval₂ C (fun _ : Fin 2 ↦ (X : ℝ[X])) q) =
      MvPolynomial.aeval ![z, z] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, MvPolynomial.aeval_C, aeval_C]
  | add p q hp hq => simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.aeval_X,
      aeval_X, hp]
    fin_cases i <;> rfl

/-- Diagonal evaluation of a function in `realStableBivariateClosure` along `y ↦ (y * I, y * I)`
has nondecreasing modulus for `y ≥ 0`. -/
theorem norm_diag_I_mul_le_of_mem_realStableBivariateClosure {F : ℂ → ℂ → ℂ}
    (hF : F ∈ realStableBivariateClosure) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    ‖F ((y₁ : ℂ) * Complex.I) ((y₁ : ℂ) * Complex.I)‖ ≤
      ‖F ((y₂ : ℂ) * Complex.I) ((y₂ : ℂ) * Complex.I)‖ := by
  obtain ⟨P, hP, hconv⟩ := mem_realStableBivariateClosure.mp hF
  have hmono : ∀ n,
      ‖MvPolynomial.aeval ![(y₁ : ℂ) * Complex.I, (y₁ : ℂ) * Complex.I] (P n)‖ ≤
        ‖MvPolynomial.aeval ![(y₂ : ℂ) * Complex.I, (y₂ : ℂ) * Complex.I] (P n)‖ := by
    intro n
    have hhyp : IsRealHyperbolic (MvPolynomial.eval₂ C (fun _ : Fin 2 ↦ (X : ℝ[X])) (P n)) :=
      isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz ↦ by
        rw [aeval_diag_mvPolynomial]; exact (isRealStableBivariate_iff.mp (hP n)) z z hz hz
    rw [← aeval_diag_mvPolynomial (P n) ((y₁ : ℂ) * Complex.I),
      ← aeval_diag_mvPolynomial (P n) ((y₂ : ℂ) * Complex.I)]
    exact hhyp.norm_aeval_I_mul_mono hy₁ hy
  have hpt : ∀ y : ℝ,
      Tendsto (fun n ↦ ‖MvPolynomial.aeval ![(y : ℂ) * Complex.I, (y : ℂ) * Complex.I] (P n)‖)
        atTop (𝓝 ‖F ((y : ℂ) * Complex.I) ((y : ℂ) * Complex.I)‖) := fun y ↦
    ((hconv {((y : ℂ) * Complex.I, (y : ℂ) * Complex.I)} isCompact_singleton).tendsto_at
      (Set.mem_singleton _)).norm
  exact le_of_tendsto_of_tendsto (hpt y₁) (hpt y₂) (Eventually.of_forall hmono)

private lemma norm_pow_sub_pow_le {a b : ℂ} {C : ℝ} (hC : 0 ≤ C) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ∀ m : ℕ, ‖a ^ m - b ^ m‖ ≤ (m : ℝ) * C ^ (m - 1) * ‖a - b‖
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := norm_pow_sub_pow_le hC ha hb (m + 1)
    have h1 : ‖a * (a ^ (m + 1) - b ^ (m + 1))‖ ≤ C * (((m + 1 : ℕ) : ℝ) * C ^ m * ‖a - b‖) := by
      rw [norm_mul]; exact mul_le_mul ha ih (norm_nonneg _) hC
    have h2 : ‖(a - b) * b ^ (m + 1)‖ ≤ ‖a - b‖ * C ^ (m + 1) := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _)
    calc ‖a ^ (m + 2) - b ^ (m + 2)‖
        = ‖a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1)‖ := by ring_nf
      _ ≤ ‖a * (a ^ (m + 1) - b ^ (m + 1))‖ + ‖(a - b) * b ^ (m + 1)‖ := norm_add_le _ _
      _ ≤ C * (((m + 1 : ℕ) : ℝ) * C ^ m * ‖a - b‖) + ‖a - b‖ * C ^ (m + 1) := add_le_add h1 h2
      _ = ((m + 2 : ℕ) : ℝ) * C ^ (m + 1) * ‖a - b‖ := by push_cast; ring

private lemma norm_one_add_div_pow_sub_exp_le {u : ℂ} {R : ℝ} (hR : 0 ≤ R) (hu : ‖u‖ ≤ R)
    {m : ℕ} (hm : 0 < m) (hRm : R ≤ m) :
    ‖(1 + u / (m : ℂ)) ^ m - Complex.exp u‖ ≤ R ^ 2 * Real.exp R / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set a : ℂ := 1 + u / (m : ℂ)
  set b : ℂ := Complex.exp (u / (m : ℂ))
  have hb_pow : b ^ m = Complex.exp u := by rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hm_ne]
  have hdiv_le : ‖u / (m : ℂ)‖ ≤ R / m := by
    rw [norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_right hu hm_pos.le
  have hdiff : ‖a - b‖ ≤ (R / m) ^ 2 := by
    have hdiv1 : ‖u / (m : ℂ)‖ ≤ 1 := hdiv_le.trans ((div_le_one hm_pos).mpr hRm)
    have hsub : ‖b - a‖ ≤ ‖u / (m : ℂ)‖ ^ 2 := by
      simpa [a, b, sub_sub] using Complex.norm_exp_sub_one_sub_id_le hdiv1
    rw [norm_sub_rev]
    exact hsub.trans (pow_le_pow_left₀ (norm_nonneg _) hdiv_le 2)
  set C : ℝ := Real.exp (R / m)
  have hC1 : 1 ≤ C := Real.one_le_exp (div_nonneg hR hm_pos.le)
  have ha_le : ‖a‖ ≤ C :=
    (norm_add_le _ _).trans <| by rw [norm_one]; linarith [Real.add_one_le_exp (R / m)]
  have hb_le : ‖b‖ ≤ C := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hdiv_le)
  have hC_pow : C ^ (m - 1) ≤ Real.exp R :=
    (pow_le_pow_right₀ hC1 (Nat.sub_le m 1)).trans <| by
      rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hm_pos.ne']
  rw [← hb_pow]
  calc ‖a ^ m - b ^ m‖
      ≤ (m : ℝ) * C ^ (m - 1) * ‖a - b‖ :=
        norm_pow_sub_pow_le (zero_le_one.trans hC1) ha_le hb_le m
    _ ≤ (m : ℝ) * Real.exp R * (R / m) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hC_pow hm_pos.le) hdiff
          (norm_nonneg _) (by positivity)
    _ = R ^ 2 * Real.exp R / m := by field_simp [hm_pos.ne']

/-- For every `α > 0`, the entire function `(z, w) ↦ -((z + α • w) * w) * exp(-zw)` belongs to
`realStableBivariateClosure`. -/
theorem neg_add_smul_mul_exp_neg_mul_mem_realStableBivariateClosure {α : ℝ} (hα : 0 < α) :
    (fun z w : ℂ ↦ -((z + (α : ℂ) * w) * w) * Complex.exp (-(z * w))) ∈
      realStableBivariateClosure := by
  let P : ℕ → MvPolynomial (Fin 2) ℝ := fun n ↦
    -((MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1) * MvPolynomial.X 1) *
      (1 - MvPolynomial.C (((n + 1 : ℕ) : ℝ)⁻¹) * (MvPolynomial.X 0 * MvPolynomial.X 1)) ^ (n + 1)
  have hPeval : ∀ (n : ℕ) (z w : ℂ), MvPolynomial.aeval ![z, w] (P n) =
      -((z + (α : ℂ) * w) * w) * (1 + (-(z * w)) / ((n + 1 : ℕ) : ℂ)) ^ (n + 1) := fun n z w ↦ by
    simp only [P, map_mul, map_neg, map_add, map_sub, map_pow, map_one, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.coe_algebraMap,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  rw [mem_realStableBivariateClosure]
  refine ⟨P, ?_, ?_⟩
  · intro n
    rw [isRealStableBivariate_iff]
    intro z w hz hw
    rw [hPeval n z w]
    refine mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ?_ ?_)) (pow_ne_zero _ ?_)
    · intro h
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at him
      nlinarith
    · intro h; rw [h] at hw; simp at hw
    · intro h
      have hm_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hm_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hzw : z * w = ((n + 1 : ℕ) : ℂ) := by
        have h1 : (-(z * w)) / ((n + 1 : ℕ) : ℂ) = -1 := eq_neg_of_add_eq_zero_right h
        rw [div_eq_iff hm_ne] at h1
        exact neg_inj.mp (by simpa using h1)
      have hre := congrArg Complex.re hzw
      have him := congrArg Complex.im hzw
      simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im] at hre him
      have hid : w.im * (z.re * w.re - z.im * w.im) =
          w.re * (z.re * w.im + z.im * w.re) - z.im * (w.re ^ 2 + w.im ^ 2) := by ring
      rw [hre, him, mul_zero, zero_sub] at hid
      linarith [mul_pos hw hm_pos, mul_nonneg hz.le (add_nonneg (sq_nonneg w.re) (sq_nonneg w.im))]
  · intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R, hR_b⟩ := hK.exists_bound_of_continuousOn
      (continuous_norm.comp (continuous_fst.mul continuous_snd).neg).continuousOn
    obtain ⟨M, hM_b⟩ := hK.exists_bound_of_continuousOn
      (continuous_norm.comp
        ((continuous_fst.add (continuous_const.mul continuous_snd)).mul
          continuous_snd).neg).continuousOn
    set R' : ℝ := max R 0
    set M' : ℝ := max M 0
    have hbound_u : ∀ zw ∈ K, ‖-(zw.1 * zw.2)‖ ≤ R' := fun zw hzw ↦
      (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm |>.trans (hR_b zw hzw)).trans
        (le_max_left R 0)
    have hbound_g : ∀ zw ∈ K, ‖-((zw.1 + (α : ℂ) * zw.2) * zw.2)‖ ≤ M' := fun zw hzw ↦
      (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm |>.trans (hM_b zw hzw)).trans
        (le_max_left M 0)
    have htend : Tendsto (fun n : ℕ ↦ M' * (R' ^ 2 * Real.exp R' / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hmul := hinv.const_mul (M' * R' ^ 2 * Real.exp R')
      rw [mul_zero] at hmul
      exact hmul.congr fun n ↦ by ring
    have hev1 : ∀ᶠ n : ℕ in atTop, R' ≤ ((n + 1 : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil R')] with n hn
      exact (Nat.le_ceil R').trans (Nat.cast_le.mpr (hn.trans (Nat.le_succ n)))
    filter_upwards [hev1, (tendsto_order.mp htend).2 ε hε] with n hnR hnε zw hzw
    rw [dist_eq_norm, hPeval n zw.1 zw.2, norm_sub_rev, ← mul_sub, norm_mul]
    calc ‖-((zw.1 + (α : ℂ) * zw.2) * zw.2)‖ *
          ‖(1 + -(zw.1 * zw.2) / ((n + 1 : ℕ) : ℂ)) ^ (n + 1) - Complex.exp (-(zw.1 * zw.2))‖
        ≤ M' * (R' ^ 2 * Real.exp R' / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul (hbound_g zw hzw)
            (norm_one_add_div_pow_sub_exp_le (le_max_right R 0) (hbound_u zw hzw)
              (Nat.succ_pos n) hnR)
            (norm_nonneg _) (le_max_right M 0)
      _ < ε := hnε

/-- The function `(z, w) ↦ -(z + w) w exp(-zw)` belongs to `realStableBivariateClosure`. -/
theorem neg_add_mul_exp_neg_mul_mem_realStableBivariateClosure :
    (fun z w : ℂ ↦ -((z + w) * w) * Complex.exp (-(z * w))) ∈ realStableBivariateClosure := by
  simpa using neg_add_smul_mul_exp_neg_mul_mem_realStableBivariateClosure zero_lt_one

/-- Sharpness witness: `(z, w) ↦ (z + w) w exp(zw)` does NOT belong to
`realStableBivariateClosure`, violating imaginary-diagonal modulus monotonicity between `y = 1`
and `y = 2`. -/
theorem not_mem_realStableBivariateClosure_add_mul_exp_mul :
    (fun z w : ℂ ↦ (z + w) * w * Complex.exp (z * w)) ∉ realStableBivariateClosure := by
  intro hmem
  have hmono := norm_diag_I_mul_le_of_mem_realStableBivariateClosure hmem
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
  have hnorm : ∀ y : ℝ, 0 ≤ y →
      ‖(((y : ℂ) * Complex.I + (y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I) *
          Complex.exp (((y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I)))‖ =
        2 * y ^ 2 * Real.exp (-(y ^ 2)) := fun y _ ↦ by
    have hprod : ((y : ℂ) * Complex.I + (y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I) =
        ((-2 * y ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination (2 * (y : ℂ) ^ 2) * Complex.I_sq
    have hexp_arg : ((y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I) = ((-(y ^ 2) : ℝ) : ℂ) := by
      push_cast; linear_combination ((y : ℂ) ^ 2) * Complex.I_sq
    rw [hprod, hexp_arg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by nlinarith [sq_nonneg y]), Complex.norm_exp_ofReal]
    ring
  rw [hnorm 1 (by norm_num), hnorm 2 (by norm_num)] at hmono
  have hexp3 : 2 * Real.exp 3 ≤ 8 := by
    have hmul := mul_le_mul_of_nonneg_right hmono (Real.exp_pos 4).le
    have h1 : Real.exp (-(1 ^ 2 : ℝ)) * Real.exp 4 = Real.exp 3 := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (-(2 ^ 2 : ℝ)) * Real.exp 4 = 1 := by
      rw [← Real.exp_add]; norm_num
    calc
      2 * Real.exp 3 = 2 * 1 ^ 2 * Real.exp (-(1 ^ 2 : ℝ)) * Real.exp 4 := by
        rw [mul_assoc, h1]; ring
      _ ≤ 2 * 2 ^ 2 * Real.exp (-(2 ^ 2 : ℝ)) * Real.exp 4 := hmul
      _ = 8 := by rw [mul_assoc, h2]; norm_num
  have hgt : (4 : ℝ) < Real.exp 3 := by
    linarith [Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)]
  linarith

/-! ### Hyperbolicity preservers -/

/-- A linear operator `T : ℝ[X] →ₗ[ℝ] ℝ[X]` is a hyperbolicity preserver if `T p` is real
hyperbolic whenever `p` is real hyperbolic. -/
@[expose] def IsHyperbolicityPreserver (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : Prop :=
  ∀ p : ℝ[X], IsRealHyperbolic p → IsRealHyperbolic (T p)

theorem isHyperbolicityPreserver_def (T : ℝ[X] →ₗ[ℝ] ℝ[X]) :
    IsHyperbolicityPreserver T = (∀ p : ℝ[X], IsRealHyperbolic p → IsRealHyperbolic (T p)) := rfl

@[simp, grind =] theorem isHyperbolicityPreserver_iff {T : ℝ[X] →ₗ[ℝ] ℝ[X]} :
    IsHyperbolicityPreserver T ↔ ∀ p : ℝ[X], IsRealHyperbolic p → IsRealHyperbolic (T p) :=
  Iff.rfl

/-- The identity operator on `ℝ[X]` preserves hyperbolicity. -/
theorem isHyperbolicityPreserver_id :
    IsHyperbolicityPreserver (LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X]) :=
  fun _ hp ↦ hp

/-- The zero operator on `ℝ[X]` preserves hyperbolicity. -/
theorem isHyperbolicityPreserver_zero :
    IsHyperbolicityPreserver (0 : ℝ[X] →ₗ[ℝ] ℝ[X]) :=
  fun _ _ ↦ isRealHyperbolic_zero

/-- The differentiation operator on `ℝ[X]` preserves hyperbolicity. -/
theorem isHyperbolicityPreserver_derivative :
    IsHyperbolicityPreserver (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) :=
  fun _ hp ↦ hp.derivative

/-- The composition of two hyperbolicity preservers is a hyperbolicity preserver. -/
theorem IsHyperbolicityPreserver.comp {S T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : IsHyperbolicityPreserver S) (hT : IsHyperbolicityPreserver T) :
    IsHyperbolicityPreserver (S ∘ₗ T) :=
  fun p hp ↦ hS (T p) (hT p hp)

/-- Any real scalar multiple of a hyperbolicity preserver is a hyperbolicity preserver. -/
theorem IsHyperbolicityPreserver.smul {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : IsHyperbolicityPreserver T) (c : ℝ) :
    IsHyperbolicityPreserver (c • T) := fun p hp ↦ by
  simpa only [LinearMap.smul_apply, smul_eq_C_mul] using isRealHyperbolic_C_mul c (hT p hp)

/-- The negation of a hyperbolicity preserver is a hyperbolicity preserver. -/
theorem IsHyperbolicityPreserver.neg {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : IsHyperbolicityPreserver T) :
    IsHyperbolicityPreserver (-T) := fun p hp ↦ by
  simpa only [LinearMap.neg_apply, isRealHyperbolic_neg_iff] using hT p hp

end Polynomial
