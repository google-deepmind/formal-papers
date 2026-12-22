/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Analysis.Fredholm.ToeplitzIndex

/-!
# Winding-Number Near-Optimality for Complex Disk Rational Approximation

This module develops the boundary-value and winding-number approximation theory of the complex disc
algebra $A(\mathbb{D})$ (`Complex.DiskAlgebra`) on the unit circle `UnitAddCircle`
($\mathbb{T} = \mathbb{R}/\mathbb{Z}$), establishing the negative-winding uniform approximation
barrier against $A(\mathbb{D})$ and Trefethen's complex rational de la Vallée Poussin lower bound
and near-circularity optimality certificates for rational Chebyshev approximation of type
$(\mu, \nu)$ on the closed unit disc (Trefethen 1981, Propositions 2.1–2.2). All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `Complex.diskBoundary`: isometric $\mathbb{C}$-algebra boundary restriction
  $A(\mathbb{D}) \hookrightarrow C(\mathbb{T}, \mathbb{C})$ along `fourier 1`.
* `Complex.diskRational`: disk-analytic rational element $p(z) q(z)^{-1} \in A(\mathbb{D})$ for
  $q$ zero-free on `Metric.closedBall (0 : ℂ) 1`.
* `Complex.IsDiskAnalyticRational`: predicate characterizing disk-analytic rational functions of
  type $(\mu, \nu)$ in $A(\mathbb{D})$.
* `Complex.bestDiskRationalError`: best uniform rational Chebyshev error $E_{\mu,\nu}(f)$ on
  `UnitAddCircle`.

## Main results

* `Complex.exists_fourier_one_eq_of_mem_sphere`, `Complex.range_fourier_one`,
  `Complex.norm_diskBoundary`, `Complex.isometry_diskBoundary`, `Complex.diskBoundary_injective`:
  surjectivity of `fourier 1` onto `Metric.sphere (0 : ℂ) 1` and isometricity of `diskBoundary`.
* `Complex.circleWindingNumber_linear_of_norm_lt_one`,
  `Complex.circleWindingNumber_linear_of_one_lt_norm`, `Complex.circleWindingNumber_polynomial`,
  `Complex.circleWindingNumber_polynomial_nonneg`,
  `Complex.circleWindingNumber_polynomial_le_natDegree`,
  `Complex.circleWindingNumber_diskBoundary_nonneg`,
  `Complex.circleWindingNumber_diskBoundary_eq_zero_of_isUnit`,
  `Complex.circleWindingNumber_diskBoundary_eq_zero_of_forall_closedBall_ne_zero`: discrete argument
  principle for complex polynomials, nonnegativity of boundary winding numbers across
  $A(\mathbb{D})$, and vanishing winding number of units in $A(\mathbb{D})$.
* `Complex.forall_ne_zero_of_circleWindingNumber_ne_zero`,
  `Complex.sInf_range_norm_le_norm_sub_diskBoundary`,
  `Complex.sInf_range_norm_le_sInf_norm_sub_diskBoundary`: uniform approximation barrier on
  $\mathbb{T}$ for continuous functions of negative winding number against $A(\mathbb{D})$.
* `Complex.circleWindingNumber_diskBoundary_sub_le_max`,
  `Complex.circleWindingNumber_diskBoundary_sub_le`: winding-number upper bounds for differences
  of disk-analytic rational functions.
* `Complex.sInf_norm_sub_le_of_circleWindingNumber_ge`,
  `Complex.sInf_norm_sub_le_bestDiskRationalError`,
  `Complex.sInf_norm_sub_le_of_diagonal_circleWindingNumber_ge`,
  `Complex.sInf_norm_sub_le_bestDiskRationalError_diagonal`,
  `Complex.bestDiskRationalError_eq_of_forall_norm_sub_eq`,
  `Complex.div_bestDiskRationalError_le_of_norm_sub_bounds`: Trefethen's complex rational de la
  Vallée Poussin lower bound, diagonal type $(m - 1, m - 1)$ specialization, circular-error global
  optimality, and near-circularity suboptimality ratio bound.
* `Complex.exists_not_isDiskAnalyticRational`, `Complex.bestDiskRationalError_fourier_succ`,
  `Complex.exists_nonpolynomial_diskRational_optimal`,
  `Complex.exists_winding_two_not_near_optimal_type_one_one`: non-tautology, circular-error
  optimality, non-polynomial Blaschke, and winding-threshold sharpness witnesses.

## References

* L. N. Trefethen, *Rational Chebyshev approximation on the unit disk*, Numer. Math. 37 (1981),
  Propositions 2.1–2.2.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 2013, ISBN 978-1-61197-239-9.
* Toby Driscoll, Yuji Nakatsukasa, Lloyd N. Trefethen, *AAA Rational Approximation on a
  Continuum*, arXiv:2305.03677 (2023) (source licensed under CC BY 4.0).

## Tags

disk algebra, rational Chebyshev approximation, winding number, de la Vallee Poussin bound,
near-circularity, Blaschke product
-/

public section

open Metric Set
open scoped Topology ComplexConjugate

namespace Complex

/-! ### Isometric circle boundary restriction of $A(\mathbb{D})$ -/

section BoundaryRestriction

/-- Every Fourier harmonic $e_k(t)$ on `UnitAddCircle` has Euclidean norm $1$. -/
private lemma norm_fourier_unitAddCircle_apply (k : ℤ) (t : UnitAddCircle) :
    ‖(AddCircle.fourier (T := 1) k t : ℂ)‖ = 1 := by
  rw [AddCircle.fourier_apply, Circle.norm_coe]

/-- Every Fourier harmonic $e_k(t)$ on `UnitAddCircle` lies on `Metric.sphere (0 : ℂ) 1`. -/
private lemma fourier_mem_sphere (k : ℤ) (t : UnitAddCircle) :
    (AddCircle.fourier (T := 1) k t : ℂ) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_fourier_unitAddCircle_apply k t

/-- Every Fourier harmonic $e_k(t)$ on `UnitAddCircle` lies in `Metric.closedBall (0 : ℂ) 1`. -/
private lemma fourier_mem_closedBall (k : ℤ) (t : UnitAddCircle) :
    (AddCircle.fourier (T := 1) k t : ℂ) ∈ closedBall (0 : ℂ) 1 :=
  sphere_subset_closedBall (fourier_mem_sphere k t)

/-- Every point of the Euclidean unit circle `Metric.sphere (0 : ℂ) 1` lies in the image of the
fundamental harmonic `fourier (T := 1) 1`. -/
theorem exists_fourier_one_eq_of_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ t : UnitAddCircle, (AddCircle.fourier (T := 1) 1 t : ℂ) = z := by
  let u : Circle := ⟨z, hz⟩
  refine ⟨(AddCircle.homeomorphCircle one_ne_zero).symm u, ?_⟩
  rw [AddCircle.fourier_one, ← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact congrArg Subtype.val ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply u)

/-- The range of `t ↦ fourier (T := 1) 1 t` on `UnitAddCircle` is `Metric.sphere (0 : ℂ) 1`. -/
theorem range_fourier_one :
    Set.range (fun t : UnitAddCircle ↦ (AddCircle.fourier (T :=
        1) 1 t : ℂ)) = sphere (0 : ℂ) 1 := by
  ext z
  exact ⟨by rintro ⟨t, rfl⟩; exact fourier_mem_sphere 1 t, exists_fourier_one_eq_of_mem_sphere⟩

/-- **Unit-circle boundary restriction** $\Gamma \colon A(\mathbb{D}) \to C(\mathbb{T}, \mathbb{C})$
sending $f \in A(\mathbb{D})$ to $t \mapsto f(e_1(t))$, bundled as a unital $\mathbb{C}$-algebra
homomorphism. -/
@[expose]
noncomputable def diskBoundary : DiskAlgebra →ₐ[ℂ] C(UnitAddCircle, ℂ) where
  toFun f :=
    ⟨fun t ↦ f.val ⟨AddCircle.fourier (T := 1) 1 t,
        mem_closedBall_zero_iff.mpr (by rw [AddCircle.fourier_apply, Circle.norm_coe])⟩,
      f.val.continuous.comp
        ((AddCircle.fourier (T := 1) 1).continuous.subtype_mk fun t ↦
          mem_closedBall_zero_iff.mpr (by rw [AddCircle.fourier_apply, Circle.norm_coe]))⟩
  map_one' := by ext t; rfl
  map_mul' _ _ := by ext t; rfl
  map_zero' := by ext t; rfl
  map_add' _ _ := by ext t; rfl
  commutes' c := by ext t; simp [Algebra.algebraMap_eq_smul_one]

/-- Explicit pointwise formula for `Complex.diskBoundary`. -/
lemma diskBoundary_def (f : DiskAlgebra) (t : UnitAddCircle) :
    diskBoundary f t =
      f.val ⟨AddCircle.fourier (T := 1) 1 t,
        mem_closedBall_zero_iff.mpr (by rw [AddCircle.fourier_apply, Circle.norm_coe])⟩ := rfl

@[simp, grind =]
lemma diskBoundary_apply (f : DiskAlgebra) (t : UnitAddCircle) :
    diskBoundary f t =
      f.val ⟨AddCircle.fourier (T := 1) 1 t,
        mem_closedBall_zero_iff.mpr (by rw [AddCircle.fourier_apply, Circle.norm_coe])⟩ := rfl

/-- Restricting the coordinate generator `Complex.diskCoord` to `UnitAddCircle` yields
`fourier 1`. -/
@[simp, grind =]
theorem diskBoundary_diskCoord : diskBoundary diskCoord = AddCircle.fourier (T := 1) 1 := by
    ext t; simp

/-- Restricting `Complex.polynomialToDiskAlgebra p` to `UnitAddCircle` evaluates `p` along
`fourier 1`. -/
@[grind =]
theorem diskBoundary_polynomialToDiskAlgebra_apply (p : Polynomial ℂ) (t : UnitAddCircle) :
    diskBoundary (polynomialToDiskAlgebra p) t = p.eval (AddCircle.fourier (T := 1) 1 t) := by simp

/-- **Maximum modulus norm equality**: unit-circle boundary restriction preserves the uniform norm
on $A(\mathbb{D})$. -/
@[simp]
theorem norm_diskBoundary (f : DiskAlgebra) : ‖diskBoundary f‖ = ‖f‖ := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t ↦ ?_
    rw [diskBoundary_apply]
    exact norm_diskAlgebra_apply_le f _
  · refine norm_le_of_forall_sphere_norm_le_diskAlgebra (norm_nonneg (diskBoundary f))
      fun z hz ↦ ?_
    obtain ⟨t, ht⟩ := exists_fourier_one_eq_of_mem_sphere (mem_sphere_zero_iff_norm.mpr hz)
    have hzeq : z = ⟨AddCircle.fourier (T := 1) 1 t, fourier_mem_closedBall 1 t⟩ :=
      Subtype.ext ht.symm
    rw [hzeq, ← diskBoundary_apply]
    exact ContinuousMap.norm_coe_le_norm (diskBoundary f) t

/-- Unit-circle boundary restriction $A(\mathbb{D}) \to C(\mathbb{T}, \mathbb{C})$ is an isometry.
-/
theorem isometry_diskBoundary : Isometry diskBoundary :=
  AddMonoidHomClass.isometry_of_norm diskBoundary.toAddMonoidHom norm_diskBoundary

/-- Unit-circle boundary restriction $A(\mathbb{D}) \to C(\mathbb{T}, \mathbb{C})$ is injective. -/
theorem diskBoundary_injective : Function.Injective diskBoundary :=
  isometry_diskBoundary.injective

end BoundaryRestriction

/-! ### Winding number of polynomials, disc-algebra elements, and units -/

section ArgumentPrincipleOnDiskAlgebra

private lemma sInf_range_norm_pos_of_forall_ne_zero {g : C(UnitAddCircle, ℂ)}
    (hg : ∀ t : UnitAddCircle, g t ≠ 0) :
    0 < sInf (Set.range fun t : UnitAddCircle ↦ ‖g t‖) := by
  have hcomp : IsCompact (Set.range fun t : UnitAddCircle ↦ ‖g t‖) :=
    isCompact_range g.continuous.norm
  obtain ⟨t₀, ht₀⟩ := hcomp.sInf_mem ⟨‖g 0‖, 0, rfl⟩
  rw [← ht₀]
  exact norm_pos_iff.mpr (hg t₀)

private lemma circleWindingNumber_eq_of_norm_sub_lt_sInf_range {a b : C(UnitAddCircle, ℂ)}
    (hlt : ‖b - a‖ < sInf (Set.range fun t : UnitAddCircle ↦ ‖a t‖)) :
    (∀ t : UnitAddCircle, b t ≠ 0) ∧
      TauCeti.circleWindingNumber b = TauCeti.circleWindingNumber a := by
  apply TauCeti.circleWindingNumber_eq_of_norm_sub_lt_sInf
  rwa [Set.image_univ]

/-- A linear factor $z - \alpha$ with $\|\alpha\| < 1$ vanishes nowhere on `UnitAddCircle` and has
winding number $1$. -/
theorem circleWindingNumber_linear_of_norm_lt_one {α : ℂ} (hα : ‖α‖ < 1) :
    (∀ t : UnitAddCircle,
      diskBoundary (polynomialToDiskAlgebra (Polynomial.X - Polynomial.C α)) t ≠ 0) ∧
    TauCeti.circleWindingNumber
      (diskBoundary (polynomialToDiskAlgebra (Polynomial.X - Polynomial.C α))) = 1 := by
  have hpert := TauCeti.circleWindingNumber_eq_of_norm_sub_lt
    (a := AddCircle.fourier (T := 1) 1)
    (b := diskBoundary (polynomialToDiskAlgebra (Polynomial.X - Polynomial.C α)))
    fun t ↦ by
      simp only [diskBoundary_polynomialToDiskAlgebra_apply, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_sub_cancel_left, norm_neg,
        norm_fourier_unitAddCircle_apply]
      exact hα
  rw [TauCeti.circleWindingNumber_fourier] at hpert
  exact hpert

/-- A linear factor $z - \alpha$ with $1 < \|\alpha\|$ vanishes nowhere on `UnitAddCircle` and has
winding number $0$. -/
theorem circleWindingNumber_linear_of_one_lt_norm {α : ℂ} (hα : 1 < ‖α‖) :
    (∀ t : UnitAddCircle,
      diskBoundary (polynomialToDiskAlgebra (Polynomial.X - Polynomial.C α)) t ≠ 0) ∧
    TauCeti.circleWindingNumber
      (diskBoundary (polynomialToDiskAlgebra (Polynomial.X - Polynomial.C α))) = 0 := by
  have hne : -α ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp (zero_lt_one.trans hα))
  have hpert := TauCeti.circleWindingNumber_eq_of_norm_sub_lt
    (a := ContinuousMap.const UnitAddCircle (-α))
    (b := diskBoundary (polynomialToDiskAlgebra (Polynomial.X - Polynomial.C α)))
    fun t ↦ by
      simp only [diskBoundary_polynomialToDiskAlgebra_apply, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, ContinuousMap.const_apply, sub_neg_eq_add,
        sub_add_cancel, norm_fourier_unitAddCircle_apply, norm_neg]
      exact hα
  rw [TauCeti.circleWindingNumber_const hne] at hpert
  exact hpert

private lemma circleWindingNumber_multiset_prod_linear (M : Multiset ℂ)
    (hM : ∀ α ∈ M, ‖α‖ ≠ 1) :
    (∀ t : UnitAddCircle,
      diskBoundary
        (polynomialToDiskAlgebra (M.map fun α ↦ Polynomial.X - Polynomial.C α).prod) t ≠ 0) ∧
    TauCeti.circleWindingNumber
      (diskBoundary
        (polynomialToDiskAlgebra (M.map fun α ↦ Polynomial.X - Polynomial.C α).prod)) =
      ((M.filter fun α ↦ ‖α‖ < 1).card : ℤ) := by
  induction M using Multiset.induction_on with
  | empty =>
    simp [map_one, TauCeti.circleWindingNumber_one]
  | @cons α s ih =>
    have hα_ne : ‖α‖ ≠ 1 := hM α (Multiset.mem_cons_self α s)
    obtain ⟨hs_ne, hs_wind⟩ := ih fun β hβ ↦ hM β (Multiset.mem_cons_of_mem hβ)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul]
    rcases lt_or_gt_of_ne hα_ne with hlt | hgt
    · obtain ⟨hα_nz, hα_wind⟩ := circleWindingNumber_linear_of_norm_lt_one hlt
      refine ⟨fun t ↦ mul_ne_zero (hα_nz t) (hs_ne t), ?_⟩
      rw [TauCeti.circleWindingNumber_mul hα_nz hs_ne, hα_wind, hs_wind,
        Multiset.filter_cons_of_pos s hlt, Multiset.card_cons]
      omega
    · obtain ⟨hα_nz, hα_wind⟩ := circleWindingNumber_linear_of_one_lt_norm hgt
      have hnlt : ¬ ‖α‖ < 1 := not_lt.mpr hgt.le
      refine ⟨fun t ↦ mul_ne_zero (hα_nz t) (hs_ne t), ?_⟩
      rw [TauCeti.circleWindingNumber_mul hα_nz hs_ne, hα_wind, hs_wind, zero_add,
        Multiset.filter_cons_of_neg s hnlt]

/-- **Discrete argument principle for complex polynomials**: for every $P \in \mathbb{C}[X]$
nowhere-vanishing on `UnitAddCircle`, the winding number of $\Gamma(P)$ equals the number of roots
of $P$ in the open unit disc `Metric.ball (0 : ℂ) 1` counted with algebraic multiplicity. -/
theorem circleWindingNumber_polynomial (P : Polynomial ℂ)
    (hP : ∀ t : UnitAddCircle, diskBoundary (polynomialToDiskAlgebra P) t ≠ 0) :
    TauCeti.circleWindingNumber (diskBoundary (polynomialToDiskAlgebra P)) =
      ((P.roots.filter fun α ↦ ‖α‖ < 1).card : ℤ) := by
  have hP0 : P ≠ 0 := by rintro rfl; exact hP 0 (by simp)
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hroots_ne_one : ∀ α ∈ P.roots, ‖α‖ ≠ 1 := fun α hα hnorm ↦ by
    obtain ⟨t, ht⟩ := exists_fourier_one_eq_of_mem_sphere (mem_sphere_zero_iff_norm.mpr hnorm)
    exact hP t (by rw [diskBoundary_polynomialToDiskAlgebra_apply, ht]
                   exact (Polynomial.mem_roots hP0).mp hα)
  obtain ⟨hprod_ne, hprod_wind⟩ := circleWindingNumber_multiset_prod_linear P.roots hroots_ne_one
  have hsplit := (IsAlgClosed.splits P).eq_prod_roots
  have hC_eq : diskBoundary (polynomialToDiskAlgebra (Polynomial.C P.leadingCoeff)) =
      ContinuousMap.const UnitAddCircle P.leadingCoeff := by ext t; simp
  conv_lhs => rw [hsplit, map_mul, map_mul, hC_eq]
  rw [TauCeti.circleWindingNumber_mul (fun _ ↦ hlc) hprod_ne,
    TauCeti.circleWindingNumber_const hlc, zero_add, hprod_wind]

/-- Every polynomial nowhere-vanishing on `UnitAddCircle` has nonnegative winding number. -/
theorem circleWindingNumber_polynomial_nonneg {P : Polynomial ℂ}
    (hP : ∀ t : UnitAddCircle, diskBoundary (polynomialToDiskAlgebra P) t ≠ 0) :
    0 ≤ TauCeti.circleWindingNumber (diskBoundary (polynomialToDiskAlgebra P)) := by
  rw [circleWindingNumber_polynomial P hP]; exact Int.natCast_nonneg _

/-- The winding number on `UnitAddCircle` of any nowhere-vanishing polynomial $P \in \mathbb{C}[X]$
is at most `P.natDegree`. -/
theorem circleWindingNumber_polynomial_le_natDegree {P : Polynomial ℂ}
    (hP : ∀ t : UnitAddCircle, diskBoundary (polynomialToDiskAlgebra P) t ≠ 0) :
    TauCeti.circleWindingNumber (diskBoundary (polynomialToDiskAlgebra P)) ≤ P.natDegree := by
  rw [circleWindingNumber_polynomial P hP, (IsAlgClosed.splits P).natDegree_eq_card_roots]
  exact Int.ofNat_le.mpr (Multiset.card_le_card (Multiset.filter_le _ _))

/-- **Nonnegativity of disc-algebra winding numbers**: every $h \in A(\mathbb{D})$ whose boundary
restriction vanishes nowhere on `UnitAddCircle` satisfies $\mathrm{wind}(\Gamma h) \ge 0$. -/
theorem circleWindingNumber_diskBoundary_nonneg {h : DiskAlgebra}
    (hh : ∀ t : UnitAddCircle, diskBoundary h t ≠ 0) :
    0 ≤ TauCeti.circleWindingNumber (diskBoundary h) := by
  have hδ : 0 < sInf (Set.range fun t : UnitAddCircle ↦ ‖diskBoundary h t‖) :=
    sInf_range_norm_pos_of_forall_ne_zero hh
  obtain ⟨P, hPdist⟩ := Metric.denseRange_iff.mp denseRange_polynomialToDiskAlgebra h _ hδ
  rw [dist_eq_norm, ← norm_diskBoundary, map_sub, norm_sub_rev] at hPdist
  obtain ⟨hP_ne, hwind_eq⟩ := circleWindingNumber_eq_of_norm_sub_lt_sInf_range hPdist
  rw [← hwind_eq]
  exact circleWindingNumber_polynomial_nonneg hP_ne

private lemma forall_ne_zero_of_mul_eq_one {a b : C(UnitAddCircle, ℂ)} (h : a * b = 1) :
    ∀ t : UnitAddCircle, a t ≠ 0 := fun t ht ↦ by
  have h1 : (a * b) t = 1 := congrArg (fun g : C(UnitAddCircle, ℂ) ↦ g t) h
  simp [ht] at h1

private lemma diskBoundary_ne_zero_of_isUnit {u : DiskAlgebra} (hu : IsUnit u) :
    ∀ t : UnitAddCircle, diskBoundary u t ≠ 0 := by
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  exact forall_ne_zero_of_mul_eq_one (by rw [← map_mul, huv, map_one])

/-- Every unit $u \in A(\mathbb{D})^\times$ has boundary winding number $0$ on `UnitAddCircle`. -/
theorem circleWindingNumber_diskBoundary_eq_zero_of_isUnit {u : DiskAlgebra} (hu : IsUnit u) :
    TauCeti.circleWindingNumber (diskBoundary u) = 0 := by
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  have hmul : diskBoundary u * diskBoundary v = 1 := by rw [← map_mul, huv, map_one]
  have hu_ne : ∀ t : UnitAddCircle, diskBoundary u t ≠ 0 := forall_ne_zero_of_mul_eq_one hmul
  have hv_ne : ∀ t : UnitAddCircle, diskBoundary v t ≠ 0 :=
    forall_ne_zero_of_mul_eq_one (mul_comm (diskBoundary u) (diskBoundary v) ▸ hmul)
  have hsum : TauCeti.circleWindingNumber (diskBoundary u) +
      TauCeti.circleWindingNumber (diskBoundary v) = 0 := by
    rw [← TauCeti.circleWindingNumber_mul hu_ne hv_ne, hmul, TauCeti.circleWindingNumber_one]
  have hu_nn := circleWindingNumber_diskBoundary_nonneg hu_ne
  have hv_nn := circleWindingNumber_diskBoundary_nonneg hv_ne
  omega

/-- Every $u \in A(\mathbb{D})$ vanishing nowhere on `Metric.closedBall (0 : ℂ) 1` has boundary
winding number $0$ on `UnitAddCircle`. -/
theorem circleWindingNumber_diskBoundary_eq_zero_of_forall_closedBall_ne_zero {u : DiskAlgebra}
    (hu : ∀ z : closedBall (0 : ℂ) 1, u.val z ≠ 0) :
    TauCeti.circleWindingNumber (diskBoundary u) = 0 :=
  circleWindingNumber_diskBoundary_eq_zero_of_isUnit (isUnit_diskAlgebra_iff.mpr hu)

end ArgumentPrincipleOnDiskAlgebra

/-! ### Negative-winding analytic approximation barrier on the unit circle -/

section NegativeWindingBarrier

/-- Any continuous circle symbol with nonzero `TauCeti.circleWindingNumber` vanishes nowhere on
`UnitAddCircle` and has strictly positive minimum modulus. -/
theorem forall_ne_zero_of_circleWindingNumber_ne_zero {a : C(UnitAddCircle, ℂ)}
    (hw : TauCeti.circleWindingNumber a ≠ 0) :
    (∀ t : UnitAddCircle, a t ≠ 0) ∧ 0 < sInf (Set.range fun t : UnitAddCircle ↦ ‖a t‖) := by
  have ha : ∀ t : UnitAddCircle, a t ≠ 0 := by
    by_contra hnot
    classical
    rw [TauCeti.circleWindingNumber_def, dite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at hw
    exact hw rfl
  exact ⟨ha, sInf_range_norm_pos_of_forall_ne_zero ha⟩

/-- **Negative-winding analytic approximation barrier**: if $f \in C(\mathbb{T}, \mathbb{C})$ has
strictly negative winding number (which in particular forces $f$ to vanish nowhere on
`UnitAddCircle`), then $\inf_{t \in \mathbb{T}} |f(t)| > 0$ and for every $h \in A(\mathbb{D})$,
$\|f - \Gamma h\|_\infty \ge \inf_{t \in \mathbb{T}} |f(t)|$. -/
theorem sInf_range_norm_le_norm_sub_diskBoundary {f : C(UnitAddCircle, ℂ)}
    (hw : TauCeti.circleWindingNumber f < 0) (h : DiskAlgebra) :
    sInf (Set.range fun t : UnitAddCircle ↦ ‖f t‖) ≤ ‖f - diskBoundary h‖ := by
  by_contra! hlt
  rw [norm_sub_rev] at hlt
  obtain ⟨hh_ne, hwind⟩ := circleWindingNumber_eq_of_norm_sub_lt_sInf_range hlt
  have hnn := circleWindingNumber_diskBoundary_nonneg hh_ne
  omega

/-- Infimum-error formulation of the negative-winding analytic approximation barrier across all of
$A(\mathbb{D})$. -/
theorem sInf_range_norm_le_sInf_norm_sub_diskBoundary {f : C(UnitAddCircle, ℂ)}
    (hw : TauCeti.circleWindingNumber f < 0) :
    sInf (Set.range fun t : UnitAddCircle ↦ ‖f t‖) ≤
      sInf (Set.range fun h : DiskAlgebra ↦ ‖f - diskBoundary h‖) :=
  le_csInf ⟨‖f - diskBoundary 0‖, 0, rfl⟩ <| by
    rintro _ ⟨h, rfl⟩
    exact sInf_range_norm_le_norm_sub_diskBoundary hw h

end NegativeWindingBarrier

/-! ### Disk-analytic rational functions and Trefethen's winding near-optimality bounds -/

section DiskAnalyticRationalAndTrefethenBounds

/-- A polynomial $q \in \mathbb{C}[X]$ vanishing nowhere on `Metric.closedBall (0 : ℂ) 1` defines a
unit in $A(\mathbb{D})$. -/
theorem isUnit_polynomialToDiskAlgebra_of_forall_closedBall_ne_zero {q : Polynomial ℂ}
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0) :
    IsUnit (polynomialToDiskAlgebra q) :=
  isUnit_diskAlgebra_iff.mpr fun z ↦ by
    rw [coe_polynomialToDiskAlgebra_apply]
    exact hq z.val z.property

/-- The **disk-analytic rational element** $r_{p,q} = p(z) q(z)^{-1} \in A(\mathbb{D})$ associated
with polynomials $p, q \in \mathbb{C}[X]$ such that $q$ vanishes nowhere on
`Metric.closedBall (0 : ℂ) 1`. -/
@[expose]
noncomputable def diskRational (p q : Polynomial ℂ)
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0) : DiskAlgebra :=
  polynomialToDiskAlgebra p *
    ↑(isUnit_polynomialToDiskAlgebra_of_forall_closedBall_ne_zero hq).unit⁻¹

/-- Explicit definition of `Complex.diskRational`. -/
lemma diskRational_def (p q : Polynomial ℂ)
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0) :
    diskRational p q hq =
      polynomialToDiskAlgebra p *
        ↑(isUnit_polynomialToDiskAlgebra_of_forall_closedBall_ne_zero hq).unit⁻¹ :=
  rfl

/-- Clearing the denominator of `Complex.diskRational p q hq` in $A(\mathbb{D})$ recovers
`polynomialToDiskAlgebra p`. -/
theorem diskRational_mul_polynomialToDiskAlgebra (p q : Polynomial ℂ)
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0) :
    diskRational p q hq * polynomialToDiskAlgebra q = polynomialToDiskAlgebra p := by
  let u := (isUnit_polynomialToDiskAlgebra_of_forall_closedBall_ne_zero hq).unit
  have hu : (u : DiskAlgebra) = polynomialToDiskAlgebra q := IsUnit.unit_spec _
  have hinv : (↑u⁻¹ : DiskAlgebra) * polynomialToDiskAlgebra q = 1 := hu ▸ u.inv_val
  rw [diskRational_def, mul_assoc, hinv, mul_one]

private lemma diskRational_sub_mul_polynomialToDiskAlgebra (p₁ q₁ p₂ q₂ : Polynomial ℂ)
    (hq₁ : ∀ z ∈ closedBall (0 : ℂ) 1, q₁.eval z ≠ 0)
    (hq₂ : ∀ z ∈ closedBall (0 : ℂ) 1, q₂.eval z ≠ 0) :
    (diskRational p₁ q₁ hq₁ - diskRational p₂ q₂ hq₂) *
      polynomialToDiskAlgebra (q₁ * q₂) = polynomialToDiskAlgebra (p₁ * q₂ - p₂ * q₁) := by
  rw [map_mul, map_sub, map_mul, map_mul]
  calc (diskRational p₁ q₁ hq₁ - diskRational p₂ q₂ hq₂) *
        (polynomialToDiskAlgebra q₁ * polynomialToDiskAlgebra q₂)
      = (diskRational p₁ q₁ hq₁ * polynomialToDiskAlgebra q₁) * polynomialToDiskAlgebra q₂ -
          (diskRational p₂ q₂ hq₂ * polynomialToDiskAlgebra q₂) * polynomialToDiskAlgebra q₁ := by
        ring
    _ = polynomialToDiskAlgebra p₁ * polynomialToDiskAlgebra q₂ -
          polynomialToDiskAlgebra p₂ * polynomialToDiskAlgebra q₁ := by
        rw [diskRational_mul_polynomialToDiskAlgebra, diskRational_mul_polynomialToDiskAlgebra]

/-- Pointwise evaluation of `Complex.diskRational p q hq` on `Metric.closedBall (0 : ℂ) 1`. -/
@[simp, grind =]
lemma coe_diskRational_apply (p q : Polynomial ℂ)
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0) (z : closedBall (0 : ℂ) 1) :
    (diskRational p q hq).val z = p.eval z.val / q.eval z.val := by
  have hmul := congrArg (fun f : DiskAlgebra ↦ f.val z)
    (diskRational_mul_polynomialToDiskAlgebra p q hq)
  change (diskRational p q hq).val z * (polynomialToDiskAlgebra q).val z =
    (polynomialToDiskAlgebra p).val z at hmul
  rw [coe_polynomialToDiskAlgebra_apply, coe_polynomialToDiskAlgebra_apply] at hmul
  exact eq_div_of_mul_eq (hq z.val z.property) hmul

/-- Boundary evaluation of `Complex.diskRational p q hq` along `fourier 1` on `UnitAddCircle`. -/
@[grind =]
lemma diskBoundary_diskRational_apply (p q : Polynomial ℂ)
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0) (t : UnitAddCircle) :
    diskBoundary (diskRational p q hq) t =
      p.eval (AddCircle.fourier (T := 1) 1 t) / q.eval (AddCircle.fourier (T := 1) 1 t) := by simp

/-- Predicate characterizing **disk-analytic rational functions of type $(\mu, \nu)$** in
$A(\mathbb{D})$: elements representable as $p(z)/q(z)$ with $q$ zero-free on
`Metric.closedBall (0 : ℂ) 1`, $\deg(p) \le \mu$, and $\deg(q) \le \nu$. -/
@[expose]
def IsDiskAnalyticRational (μ ν : ℕ) (r : DiskAlgebra) : Prop :=
  ∃ (p q : Polynomial ℂ) (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0),
    p.natDegree ≤ μ ∧ q.natDegree ≤ ν ∧ r = diskRational p q hq

/-- Explicit existential characterization of `Complex.IsDiskAnalyticRational`. -/
lemma isDiskAnalyticRational_def (μ ν : ℕ) (r : DiskAlgebra) :
    IsDiskAnalyticRational μ ν r =
      ∃ (p q : Polynomial ℂ) (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0),
        p.natDegree ≤ μ ∧ q.natDegree ≤ ν ∧ r = diskRational p q hq := rfl

@[simp, grind =]
lemma isDiskAnalyticRational_iff {μ ν : ℕ} {r : DiskAlgebra} :
    IsDiskAnalyticRational μ ν r ↔
      ∃ (p q : Polynomial ℂ) (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0),
        p.natDegree ≤ μ ∧ q.natDegree ≤ ν ∧ r = diskRational p q hq := Iff.rfl

/-- Every polynomial $p \in \mathbb{C}[X]$ of degree at most $\mu$ defines an element of
$\mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$. -/
theorem isDiskAnalyticRational_polynomial {μ ν : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ μ) :
    IsDiskAnalyticRational μ ν (polynomialToDiskAlgebra p) := by
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, (1 : Polynomial ℂ).eval z ≠ 0 := fun _ _ ↦ by simp
  refine ⟨p, 1, h1, hp, by simp, ?_⟩
  simpa only [map_one, mul_one] using (diskRational_mul_polynomialToDiskAlgebra p 1 h1).symm

/-- The zero element $0 \in A(\mathbb{D})$ belongs to $\mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$
for all $\mu, \nu \in \mathbb{N}$. -/
theorem isDiskAnalyticRational_zero (μ ν : ℕ) : IsDiskAnalyticRational μ ν 0 := by
  simpa only [map_zero] using isDiskAnalyticRational_polynomial (μ := μ) (ν := ν) (p := 0) (by simp)

/-- Monotonicity of `Complex.IsDiskAnalyticRational` in the degree bounds $(\mu, \nu)$. -/
theorem IsDiskAnalyticRational.mono {μ₁ ν₁ μ₂ ν₂ : ℕ} {r : DiskAlgebra} (hμ : μ₁ ≤ μ₂)
    (hν : ν₁ ≤ ν₂) (hr : IsDiskAnalyticRational μ₁ ν₁ r) : IsDiskAnalyticRational μ₂ ν₂ r := by
  rcases hr with ⟨p, q, hq, hp, hqd, rfl⟩; exact ⟨p, q, hq, hp.trans hμ, hqd.trans hν, rfl⟩

/-- The **best disk-analytic rational Chebyshev approximation error**
$E_{\mu,\nu}(f) = \inf_{r \in \mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})} \|f - \Gamma r\|_\infty$
on `UnitAddCircle`. -/
@[expose]
noncomputable def bestDiskRationalError (μ ν : ℕ) (f : C(UnitAddCircle, ℂ)) : ℝ :=
  sInf {E : ℝ | ∃ r : DiskAlgebra, IsDiskAnalyticRational μ ν r ∧ E = ‖f - diskBoundary r‖}

/-- Explicit formula for `Complex.bestDiskRationalError`. -/
lemma bestDiskRationalError_def (μ ν : ℕ) (f : C(UnitAddCircle, ℂ)) :
    bestDiskRationalError μ ν f =
      sInf {E : ℝ | ∃ r : DiskAlgebra, IsDiskAnalyticRational μ ν r ∧ E = ‖f - diskBoundary r‖} :=
  rfl

private lemma bddBelow_diskRationalErrorSet (μ ν : ℕ) (f : C(UnitAddCircle, ℂ)) :
    BddBelow {E : ℝ | ∃ r : DiskAlgebra, IsDiskAnalyticRational μ ν r ∧ E = ‖f - diskBoundary r‖} :=
  ⟨0, by rintro _ ⟨r, -, rfl⟩; exact norm_nonneg _⟩

private lemma nonempty_diskRationalErrorSet (μ ν : ℕ) (f : C(UnitAddCircle, ℂ)) :
    {E : ℝ | ∃ r : DiskAlgebra, IsDiskAnalyticRational μ ν r ∧ E = ‖f - diskBoundary r‖}.Nonempty :=
  ⟨‖f - diskBoundary 0‖, 0, isDiskAnalyticRational_zero μ ν, rfl⟩

/-- The best disk-analytic rational Chebyshev error is always nonnegative. -/
theorem bestDiskRationalError_nonneg (μ ν : ℕ) (f : C(UnitAddCircle, ℂ)) :
    0 ≤ bestDiskRationalError μ ν f :=
  le_csInf (nonempty_diskRationalErrorSet μ ν f) (by rintro _ ⟨r, -, rfl⟩; exact norm_nonneg _)

/-- Any admissible approximant $r \in \mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$ upper-bounds
`Complex.bestDiskRationalError μ ν f`. -/
theorem bestDiskRationalError_le_of_isDiskAnalyticRational {μ ν : ℕ} {r : DiskAlgebra}
    (hr : IsDiskAnalyticRational μ ν r) (f : C(UnitAddCircle, ℂ)) :
    bestDiskRationalError μ ν f ≤ ‖f - diskBoundary r‖ :=
  csInf_le (bddBelow_diskRationalErrorSet μ ν f) ⟨r, hr, rfl⟩

/-- Testing against $r = 0$ yields $E_{\mu,\nu}(f) \le \|f\|_\infty$. -/
theorem bestDiskRationalError_le_norm (μ ν : ℕ) (f : C(UnitAddCircle, ℂ)) :
    bestDiskRationalError μ ν f ≤ ‖f‖ := by
  simpa only [map_zero, sub_zero] using
    bestDiskRationalError_le_of_isDiskAnalyticRational (isDiskAnalyticRational_zero μ ν) f

/-- Enlarging the degree bounds $(\mu, \nu)$ can only decrease `Complex.bestDiskRationalError`. -/
theorem bestDiskRationalError_anti {μ₁ ν₁ μ₂ ν₂ : ℕ} (hμ : μ₁ ≤ μ₂) (hν : ν₁ ≤ ν₂)
    (f : C(UnitAddCircle, ℂ)) :
    bestDiskRationalError μ₂ ν₂ f ≤ bestDiskRationalError μ₁ ν₁ f :=
  le_csInf (nonempty_diskRationalErrorSet μ₁ ν₁ f) fun _ ⟨_, hr, hE⟩ ↦
    hE ▸ bestDiskRationalError_le_of_isDiskAnalyticRational (hr.mono hμ hν) f

private lemma circleWindingNumber_eq_of_mul_diskBoundary_unit {a target : C(UnitAddCircle, ℂ)}
    {Q : DiskAlgebra} (hQ : IsUnit Q) (ha : ∀ t : UnitAddCircle, a t ≠ 0)
    (hmul : a * diskBoundary Q = target) :
    TauCeti.circleWindingNumber a = TauCeti.circleWindingNumber target := by
  have hQ_ne := diskBoundary_ne_zero_of_isUnit hQ
  have hQ_wind := circleWindingNumber_diskBoundary_eq_zero_of_isUnit hQ
  have hsum := TauCeti.circleWindingNumber_mul ha hQ_ne
  rw [hmul, hQ_wind, add_zero] at hsum
  exact hsum.symm

/-- **Winding-number bound for differences of disk-analytic rational functions**: if
$r_1 \in \mathcal{R}_{\mu_1,\nu_1}(\overline{\mathbb{D}})$,
$r_2 \in \mathcal{R}_{\mu_2,\nu_2}(\overline{\mathbb{D}})$, and $\Gamma r_1 - \Gamma r_2$ vanishes
nowhere on `UnitAddCircle`, then
$\mathrm{wind}(\Gamma r_1 - \Gamma r_2) \le \max(\mu_1 + \nu_2, \mu_2 + \nu_1)$. -/
theorem circleWindingNumber_diskBoundary_sub_le_max {μ₁ ν₁ μ₂ ν₂ : ℕ} {r₁ r₂ : DiskAlgebra}
    (hr₁ : IsDiskAnalyticRational μ₁ ν₁ r₁) (hr₂ : IsDiskAnalyticRational μ₂ ν₂ r₂)
    (hne : ∀ t : UnitAddCircle, (diskBoundary r₁ - diskBoundary r₂) t ≠ 0) :
    TauCeti.circleWindingNumber (diskBoundary r₁ - diskBoundary r₂) ≤
      ((μ₁ + ν₂ : ℤ) ⊔ (μ₂ + ν₁ : ℤ)) := by
  rcases hr₁ with ⟨p₁, q₁, hq₁, hp₁, hqd₁, rfl⟩
  rcases hr₂ with ⟨p₂, q₂, hq₂, hp₂, hqd₂, rfl⟩
  have hQ_unit : IsUnit (polynomialToDiskAlgebra (q₁ * q₂)) := by
    rw [map_mul]
    exact (isUnit_polynomialToDiskAlgebra_of_forall_closedBall_ne_zero hq₁).mul
      (isUnit_polynomialToDiskAlgebra_of_forall_closedBall_ne_zero hq₂)
  have hQ_ne := diskBoundary_ne_zero_of_isUnit hQ_unit
  have hbnd : (diskBoundary (diskRational p₁ q₁ hq₁) - diskBoundary (diskRational p₂ q₂ hq₂)) *
      diskBoundary (polynomialToDiskAlgebra (q₁ * q₂)) =
      diskBoundary (polynomialToDiskAlgebra (p₁ * q₂ - p₂ * q₁)) := by
    rw [← map_sub, ← map_mul, diskRational_sub_mul_polynomialToDiskAlgebra]
  have hP_ne : ∀ t : UnitAddCircle,
      diskBoundary (polynomialToDiskAlgebra (p₁ * q₂ - p₂ * q₁)) t ≠ 0 := fun t ↦ by
    rw [← hbnd]; exact mul_ne_zero (hne t) (hQ_ne t)
  have hwind_eq := circleWindingNumber_eq_of_mul_diskBoundary_unit hQ_unit hne hbnd
  have hdeg1 : (p₁ * q₂).natDegree ≤ μ₁ + ν₂ :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp₁ hqd₂)
  have hdeg2 : (p₂ * q₁).natDegree ≤ μ₂ + ν₁ :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp₂ hqd₁)
  have hdeg : (p₁ * q₂ - p₂ * q₁).natDegree ≤ max (μ₁ + ν₂) (μ₂ + ν₁) :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le_max hdeg1 hdeg2)
  have hle := (circleWindingNumber_polynomial_le_natDegree hP_ne).trans (Int.ofNat_le.mpr hdeg)
  rw [hwind_eq]
  exact hle.trans_eq (by push_cast; rfl)

/-- Symmetric winding-number bound for differences in
$\mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$: if
$r_1, r_2 \in \mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$ and $\Gamma r_1 - \Gamma r_2$ vanishes
nowhere on `UnitAddCircle`, then $\mathrm{wind}(\Gamma r_1 - \Gamma r_2) \le \mu + \nu$. -/
theorem circleWindingNumber_diskBoundary_sub_le {μ ν : ℕ} {r₁ r₂ : DiskAlgebra}
    (hr₁ : IsDiskAnalyticRational μ ν r₁) (hr₂ : IsDiskAnalyticRational μ ν r₂)
    (hne : ∀ t : UnitAddCircle, (diskBoundary r₁ - diskBoundary r₂) t ≠ 0) :
    TauCeti.circleWindingNumber (diskBoundary r₁ - diskBoundary r₂) ≤ (μ + ν : ℤ) := by
  simpa using circleWindingNumber_diskBoundary_sub_le_max hr₁ hr₂ hne

/-- **Complex rational de la Vallée Poussin lower bound**: if
$r \in \mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$ and $\mathrm{wind}(f - \Gamma r) \ge
\mu + \nu + 1$ (which automatically implies $(f - \Gamma r)(t) \ne 0$ for all $t \in \mathbb{T}$),
then every $\tilde{r} \in \mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$ satisfies
$\inf_{t \in \mathbb{T}} |f(t) - (\Gamma r)(t)| \le \|f - \Gamma \tilde{r}\|_\infty$. -/
theorem sInf_norm_sub_le_of_circleWindingNumber_ge {μ ν : ℕ} {f : C(UnitAddCircle, ℂ)}
    {r rTilde : DiskAlgebra} (hr : IsDiskAnalyticRational μ ν r)
    (hrTilde : IsDiskAnalyticRational μ ν rTilde)
    (hw : (μ + ν + 1 : ℤ) ≤ TauCeti.circleWindingNumber (f - diskBoundary r)) :
    sInf (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) ≤
      ‖f - diskBoundary rTilde‖ := by
  by_contra! hlt
  have hsub_eq : (diskBoundary rTilde - diskBoundary r) - (f - diskBoundary r) =
      -(f - diskBoundary rTilde) := by abel
  have hpert_lt : ‖(diskBoundary rTilde - diskBoundary r) - (f - diskBoundary r)‖ <
      sInf (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) := by
    rwa [hsub_eq, norm_neg]
  obtain ⟨hdiff_ne, hwind_eq⟩ := circleWindingNumber_eq_of_norm_sub_lt_sInf_range hpert_lt
  have hwind_le := circleWindingNumber_diskBoundary_sub_le hrTilde hr hdiff_ne
  omega

/-- Two-sided sandwich for `Complex.bestDiskRationalError` under Trefethen's winding condition
$\mathrm{wind}(f - \Gamma r) \ge \mu + \nu + 1$. -/
theorem sInf_norm_sub_le_bestDiskRationalError {μ ν : ℕ} {f : C(UnitAddCircle, ℂ)}
    {r : DiskAlgebra} (hr : IsDiskAnalyticRational μ ν r)
    (hw : (μ + ν + 1 : ℤ) ≤ TauCeti.circleWindingNumber (f - diskBoundary r)) :
    0 < sInf (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) ∧
      sInf (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) ≤
        bestDiskRationalError μ ν f ∧
      bestDiskRationalError μ ν f ≤ ‖f - diskBoundary r‖ := by
  have hw_ne : TauCeti.circleWindingNumber (f - diskBoundary r) ≠ 0 := by omega
  refine ⟨(forall_ne_zero_of_circleWindingNumber_ne_zero hw_ne).2, ?_,
    bestDiskRationalError_le_of_isDiskAnalyticRational hr f⟩
  refine le_csInf (nonempty_diskRationalErrorSet μ ν f) ?_
  rintro _ ⟨rTilde, hrTilde, rfl⟩
  exact sInf_norm_sub_le_of_circleWindingNumber_ge hr hrTilde hw

/-- **Diagonal type $(m - 1, m - 1)$ near-optimality bound**: for $m \ge 1$ and
$r, \tilde{r} \in \mathcal{R}_{m-1,m-1}(\overline{\mathbb{D}})$, if
$\mathrm{wind}(f - \Gamma r) \ge 2m - 1$, then
$\inf_{t \in \mathbb{T}} |f(t) - (\Gamma r)(t)| \le \|f - \Gamma \tilde{r}\|_\infty$. -/
theorem sInf_norm_sub_le_of_diagonal_circleWindingNumber_ge {m : ℕ} (hm : 1 ≤ m)
    {f : C(UnitAddCircle, ℂ)} {r rTilde : DiskAlgebra}
    (hr : IsDiskAnalyticRational (m - 1) (m - 1) r)
    (hrTilde : IsDiskAnalyticRational (m - 1) (m - 1) rTilde)
    (hw : 2 * (m : ℤ) - 1 ≤ TauCeti.circleWindingNumber (f - diskBoundary r)) :
    sInf (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) ≤
      ‖f - diskBoundary rTilde‖ := by
  apply sInf_norm_sub_le_of_circleWindingNumber_ge hr hrTilde
  omega

/-- Two-sided sandwich for `bestDiskRationalError (m - 1) (m - 1) f` when $m \ge 1$ and
$\mathrm{wind}(f - \Gamma r) \ge 2m - 1$. -/
theorem sInf_norm_sub_le_bestDiskRationalError_diagonal {m : ℕ} (hm : 1 ≤ m)
    {f : C(UnitAddCircle, ℂ)} {r : DiskAlgebra}
    (hr : IsDiskAnalyticRational (m - 1) (m - 1) r)
    (hw : 2 * (m : ℤ) - 1 ≤ TauCeti.circleWindingNumber (f - diskBoundary r)) :
    0 < sInf (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) ∧
      sInf (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) ≤
        bestDiskRationalError (m - 1) (m - 1) f ∧
      bestDiskRationalError (m - 1) (m - 1) f ≤ ‖f - diskBoundary r‖ := by
  apply sInf_norm_sub_le_bestDiskRationalError hr
  omega

/-- **Circular-error global optimality certificate**: if
$r \in \mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$ satisfies $\mathrm{wind}(f - \Gamma r) \ge
\mu + \nu + 1$ and constant error modulus $|(f - \Gamma r)(t)| = E$ across `UnitAddCircle`, then
$r$ is a globally optimal Chebyshev approximant with $E_{\mu,\nu}(f) = E = \|f - \Gamma r\|_\infty$.
-/
theorem bestDiskRationalError_eq_of_forall_norm_sub_eq {μ ν : ℕ} {f : C(UnitAddCircle, ℂ)}
    {r : DiskAlgebra} {E : ℝ} (hr : IsDiskAnalyticRational μ ν r)
    (hw : (μ + ν + 1 : ℤ) ≤ TauCeti.circleWindingNumber (f - diskBoundary r))
    (hcirc : ∀ t : UnitAddCircle, ‖(f - diskBoundary r) t‖ = E) :
    bestDiskRationalError μ ν f = E ∧ ‖f - diskBoundary r‖ = bestDiskRationalError μ ν f := by
  have hE_nn : 0 ≤ E := hcirc 0 ▸ norm_nonneg _
  have hnorm_eq : ‖f - diskBoundary r‖ = E := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ hE_nn).mpr fun t ↦ (hcirc t).le
    · calc E = ‖(f - diskBoundary r) 0‖ := (hcirc 0).symm
        _ ≤ ‖f - diskBoundary r‖ := ContinuousMap.norm_coe_le_norm _ 0
  have hsInf_eq : sInf (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) = E := by
    have hrange : (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) = {E} := by
      ext x
      exact ⟨by rintro ⟨t, rfl⟩; exact hcirc t, fun hx ↦ ⟨0, (hcirc 0).trans hx.symm⟩⟩
    rw [hrange, csInf_singleton]
  obtain ⟨-, hlo, hhi⟩ := sInf_norm_sub_le_bestDiskRationalError hr hw
  rw [hsInf_eq] at hlo
  rw [hnorm_eq] at hhi
  have hbest : bestDiskRationalError μ ν f = E := le_antisymm hhi hlo
  exact ⟨hbest, hnorm_eq.trans hbest.symm⟩

/-- **Near-circularity suboptimality ratio bound**: if
$r \in \mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$ satisfies $\mathrm{wind}(f - \Gamma r) \ge
\mu + \nu + 1$, $0 < E_{\min} \le |(f - \Gamma r)(t)|$ for all $t \in \mathbb{T}$, and
$\|f - \Gamma r\|_\infty \le E_{\max}$, then $E_{\mu,\nu}(f) \ge E_{\min} > 0$ and
$\|f - \Gamma r\|_\infty / E_{\mu,\nu}(f) \le E_{\max} / E_{\min}$. -/
theorem div_bestDiskRationalError_le_of_norm_sub_bounds {μ ν : ℕ} {f : C(UnitAddCircle, ℂ)}
    {r : DiskAlgebra} {E_min E_max : ℝ} (hr : IsDiskAnalyticRational μ ν r)
    (hw : (μ + ν + 1 : ℤ) ≤ TauCeti.circleWindingNumber (f - diskBoundary r))
    (hmin_pos : 0 < E_min) (hmin : ∀ t : UnitAddCircle, E_min ≤ ‖(f - diskBoundary r) t‖)
    (hmax : ‖f - diskBoundary r‖ ≤ E_max) :
    0 < bestDiskRationalError μ ν f ∧
      ‖f - diskBoundary r‖ / bestDiskRationalError μ ν f ≤ E_max / E_min := by
  obtain ⟨-, hlo, -⟩ := sInf_norm_sub_le_bestDiskRationalError hr hw
  have hE_ge : E_min ≤ bestDiskRationalError μ ν f := by
    refine le_trans ?_ hlo
    refine le_csInf ⟨‖(f - diskBoundary r) 0‖, 0, rfl⟩ ?_
    rintro _ ⟨t, rfl⟩
    exact hmin t
  have hbest_pos : 0 < bestDiskRationalError μ ν f := hmin_pos.trans_le hE_ge
  have hEmax_nn : 0 ≤ E_max := (norm_nonneg _).trans hmax
  refine ⟨hbest_pos, ?_⟩
  calc ‖f - diskBoundary r‖ / bestDiskRationalError μ ν f
      ≤ E_max / bestDiskRationalError μ ν f :=
        div_le_div_of_nonneg_right hmax hbest_pos.le
    _ ≤ E_max / E_min :=
        div_le_div_of_nonneg_left hEmax_nn hmin_pos hE_ge

end DiskAnalyticRationalAndTrefethenBounds

/-! ### Non-vacuity witnesses and sharpness of the $\mu + \nu + 1$ winding threshold -/

section WitnessesAndSharpness

private lemma diskBoundary_polynomialToDiskAlgebra_X_pow (n : ℕ) :
    diskBoundary (polynomialToDiskAlgebra (Polynomial.X ^ n)) = AddCircle.fourier (T :=
        1) (n : ℤ) := by
  induction n with
  | zero => ext t; simp
  | succ k ih =>
    rw [pow_succ, map_mul, map_mul, ih, polynomialToDiskAlgebra_def, Polynomial.aeval_X,
      diskBoundary_diskCoord]
    ext t; simp [Nat.cast_succ]

/-- Non-tautology witness for `Complex.IsDiskAnalyticRational`: for every $(\mu, \nu)$, the
monomial $z^{\mu + \nu + 1} \in A(\mathbb{D})$ does not belong to
$\mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$. -/
theorem exists_not_isDiskAnalyticRational (μ ν : ℕ) :
    ∃ r : DiskAlgebra, ¬ IsDiskAnalyticRational μ ν r := by
  refine ⟨polynomialToDiskAlgebra (Polynomial.X ^ (μ + ν + 1)), fun hr ↦ ?_⟩
  have hdiff : diskBoundary (polynomialToDiskAlgebra (Polynomial.X ^ (μ + ν + 1))) -
      diskBoundary 0 = AddCircle.fourier (T := 1) (μ + ν + 1 : ℤ) := by
    rw [map_zero, sub_zero, ← Nat.cast_add, ← Nat.cast_add_one,
      diskBoundary_polynomialToDiskAlgebra_X_pow]
  have hne : ∀ t : UnitAddCircle,
      (diskBoundary (polynomialToDiskAlgebra (Polynomial.X ^ (μ + ν + 1))) -
        diskBoundary 0) t ≠ 0 := by
    rw [hdiff]
    exact TauCeti.fourier_apply_ne_zero _
  have hle := circleWindingNumber_diskBoundary_sub_le hr (isDiskAnalyticRational_zero μ ν) hne
  rw [hdiff, TauCeti.circleWindingNumber_fourier] at hle
  omega

/-- Exact Chebyshev error of the harmonic $e_{\mu + \nu + 1}$ against
$\mathcal{R}_{\mu,\nu}(\overline{\mathbb{D}})$: $E_{\mu,\nu}(e_{\mu + \nu + 1}) = 1$, achieved by
$r = 0$. -/
theorem bestDiskRationalError_fourier_succ (μ ν : ℕ) :
    bestDiskRationalError μ ν (AddCircle.fourier (T := 1) (μ + ν + 1 : ℤ)) = 1 := by
  refine (bestDiskRationalError_eq_of_forall_norm_sub_eq (r := 0) (E := 1)
    (isDiskAnalyticRational_zero μ ν) ?_ fun t ↦ ?_).1
  · simp
  · simp

private lemma eval_nat_sub_X_ne_zero_of_one_lt {c : ℝ} (hc : 1 < c) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    (Polynomial.C (c : ℂ) - Polynomial.X).eval z ≠ 0 := by
  rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_ne_zero]
  intro hzeq
  have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  rw [← hzeq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hc)] at hz_le
  linarith

private lemma natDegree_C_sub_X_le_one (c : ℂ) :
    (Polynomial.C c - Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)

private lemma norm_sub_fourier_one_le {c : ℝ} (hc : 0 ≤ c) (t : UnitAddCircle) :
    ‖(c : ℂ) - AddCircle.fourier (T := 1) 1 t‖ ≤ c + 1 := by
  calc ‖(c : ℂ) - AddCircle.fourier (T := 1) 1 t‖
      ≤ ‖(c : ℂ)‖ + ‖(AddCircle.fourier (T := 1) 1 t : ℂ)‖ := norm_sub_le _ _
    _ = c + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, norm_fourier_unitAddCircle_apply]

private lemma blaschke_two_not_mem_range_polynomialToDiskAlgebra
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, (Polynomial.C (2 : ℂ) - Polynomial.X).eval z ≠ 0) :
    diskRational (Polynomial.C 2 * Polynomial.X - 1) (Polynomial.C 2 - Polynomial.X) hq ∉
      Set.range polynomialToDiskAlgebra := by
  rintro ⟨P, hP⟩
  let p : Polynomial ℂ := Polynomial.C 2 * Polynomial.X - 1
  let q : Polynomial ℂ := Polynomial.C 2 - Polynomial.X
  let Q : Polynomial ℂ := p - P * q
  let x : ℕ → ℂ := fun n ↦ (((n : ℝ) + 2 : ℝ) : ℂ)⁻¹
  have hx_inj : Function.Injective x := fun m n hmn ↦ by
    have h2 : (m : ℝ) + 2 = (n : ℝ) + 2 := Complex.ofReal_inj.mp (inv_inj.mp hmn)
    exact Nat.cast_injective (R := ℝ) (add_right_cancel h2)
  have hx_root : ∀ n : ℕ, Q.IsRoot (x n) := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx_mem : x n ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact inv_le_one_of_one_le₀ hge1
    have hev := congrArg (fun g : DiskAlgebra ↦ g.val ⟨x n, hx_mem⟩) hP
    rw [coe_polynomialToDiskAlgebra_apply, coe_diskRational_apply] at hev
    have hmul := (eq_div_iff (hq (x n) hx_mem)).mp hev
    simp only [Q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul]
    linear_combination -hmul
  have hinf : Set.Infinite {w : ℂ | Q.IsRoot w} :=
    (Set.infinite_range_of_injective hx_inj).mono (by rintro _ ⟨n, rfl⟩; exact hx_root n)
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q hinf
  have hev2 : Q.eval 2 = 0 := by rw [hQ0, Polynomial.eval_zero]
  simp only [Q, p, q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, sub_self, mul_zero, sub_zero] at hev2
  norm_num at hev2

private lemma blaschke_two_norm_one
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, (Polynomial.C (2 : ℂ) - Polynomial.X).eval z ≠ 0) :
    ∀ t : UnitAddCircle,
      ‖diskBoundary
        (diskRational (Polynomial.C 2 * Polynomial.X - 1)
          (Polynomial.C 2 - Polynomial.X) hq) t‖ = 1 := by
  intro t
  set ζ : ℂ := AddCircle.fourier (T := 1) 1 t
  have hζ_norm : ‖ζ‖ = 1 := norm_fourier_unitAddCircle_apply 1 t
  have hζ_conj : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj', hζ_norm, Complex.ofReal_one, one_pow]
  have hnum_eq : 2 * ζ - 1 = ζ * conj (2 - ζ) := by
    calc 2 * ζ - 1 = 2 * ζ - ζ * conj ζ := by rw [hζ_conj]
      _ = ζ * conj (2 - ζ) := by rw [map_sub, map_ofNat]; ring
  have hnorm_eq : ‖2 * ζ - 1‖ = ‖2 - ζ‖ := by
    rw [hnum_eq, norm_mul, hζ_norm, one_mul, norm_conj]
  have hden_ne : 2 - ζ ≠ 0 := by simpa [ζ] using hq ζ (fourier_mem_closedBall 1 t)
  rw [diskBoundary_diskRational_apply]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hden_ne)]

private lemma blaschke_two_winding_one
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, (Polynomial.C (2 : ℂ) - Polynomial.X).eval z ≠ 0)
    (hb_ne : ∀ t : UnitAddCircle,
      diskBoundary
        (diskRational (Polynomial.C 2 * Polynomial.X - 1)
          (Polynomial.C 2 - Polynomial.X) hq) t ≠ 0) :
    TauCeti.circleWindingNumber
      (diskBoundary
        (diskRational (Polynomial.C 2 * Polynomial.X - 1) (Polynomial.C 2 - Polynomial.X) hq)) =
      1 := by
  let p : Polynomial ℂ := Polynomial.C 2 * Polynomial.X - 1
  let q : Polynomial ℂ := Polynomial.C 2 - Polynomial.X
  have hmul_b : diskBoundary (diskRational p q hq) * diskBoundary (polynomialToDiskAlgebra q) =
      diskBoundary (polynomialToDiskAlgebra p) := by
    rw [← map_mul, diskRational_mul_polynomialToDiskAlgebra]
  have hwind_eq := circleWindingNumber_eq_of_mul_diskBoundary_unit
    (isUnit_polynomialToDiskAlgebra_of_forall_closedBall_ne_zero hq) hb_ne hmul_b
  have hp_fac : p = Polynomial.C 2 * (Polynomial.X - Polynomial.C (2⁻¹ : ℂ)) := by
    dsimp only [p]; ext k
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_one, Polynomial.coeff_C]
    rcases k with _ | _ | k <;> norm_num
  obtain ⟨hlin_ne, hlin_wind⟩ := circleWindingNumber_linear_of_norm_lt_one (α := (2⁻¹ : ℂ))
    (by norm_num)
  have hC2 : diskBoundary (polynomialToDiskAlgebra (Polynomial.C (2 : ℂ))) =
      ContinuousMap.const UnitAddCircle 2 := by ext t; simp
  rw [hwind_eq, hp_fac, map_mul, map_mul, hC2,
    TauCeti.circleWindingNumber_mul (fun _ ↦ two_ne_zero) hlin_ne,
    TauCeti.circleWindingNumber_const two_ne_zero, zero_add, hlin_wind]

/-- **Non-polynomial rational optimality witness**: there exist $f \in C(\mathbb{T}, \mathbb{C})$
and $r \in \mathcal{R}_{1,1}(\overline{\mathbb{D}})$ such that $r$ is not in the image of
$\mathbb{C}[X] \to A(\mathbb{D})$ (specifically $r(z) = (2z - 1)/(2 - z)$), the error curve
$f - \Gamma r$ has constant modulus $1$ and winding number $3$ on `UnitAddCircle`, and $r$ achieves
the global minimum error $E_{1,1}(f) = \|f - \Gamma r\|_\infty = 1$. -/
theorem exists_nonpolynomial_diskRational_optimal :
    ∃ (f : C(UnitAddCircle, ℂ)) (r : DiskAlgebra),
      IsDiskAnalyticRational 1 1 r ∧
      r ∉ Set.range polynomialToDiskAlgebra ∧
      (∀ t : UnitAddCircle, ‖(f - diskBoundary r) t‖ = 1) ∧
      TauCeti.circleWindingNumber (f - diskBoundary r) = 3 ∧
      bestDiskRationalError 1 1 f = 1 ∧
      ‖f - diskBoundary r‖ = 1 := by
  -- Step 1: construct the Blaschke factor `b(z) = (2z - 1)/(2 - z) ∈ R_{1,1}` and show `b` is
  -- non-polynomial.
  have hq : ∀ z ∈ closedBall (0 : ℂ) 1, (Polynomial.C (2 : ℂ) - Polynomial.X).eval z ≠ 0 :=
    fun z hz ↦ eval_nat_sub_X_ne_zero_of_one_lt one_lt_two hz
  let p : Polynomial ℂ := Polynomial.C 2 * Polynomial.X - 1
  let q : Polynomial ℂ := Polynomial.C 2 - Polynomial.X
  let b : DiskAlgebra := diskRational p q hq
  have hp_deg : p.natDegree ≤ 1 := by
    dsimp only [p]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  have hb_rat : IsDiskAnalyticRational 1 1 b :=
    ⟨p, q, hq, hp_deg, natDegree_C_sub_X_le_one 2, rfl⟩
  have hb_not_poly : b ∉ Set.range polynomialToDiskAlgebra :=
    blaschke_two_not_mem_range_polynomialToDiskAlgebra hq
  -- Step 2: establish unit modulus and winding number `1` for `Γ b`.
  have hb_norm : ∀ t : UnitAddCircle, ‖diskBoundary b t‖ = 1 := blaschke_two_norm_one hq
  have hb_ne : ∀ t : UnitAddCircle, diskBoundary b t ≠ 0 := fun t ht ↦ by
    have h := hb_norm t; rw [ht, norm_zero] at h; exact zero_ne_one h
  have hb_wind : TauCeti.circleWindingNumber (diskBoundary b) = 1 :=
    blaschke_two_winding_one hq hb_ne
  -- Step 3: set `f = (Γ b) ^ 3 + Γ b`, so `f - Γ b = (Γ b) ^ 3` has modulus `1` and winding `3`.
  let f : C(UnitAddCircle, ℂ) := diskBoundary b ^ 3 + diskBoundary b
  have hdiff : f - diskBoundary b = diskBoundary b ^ 3 := add_sub_cancel_right _ _
  have hpow_norm : ∀ t : UnitAddCircle, ‖(f - diskBoundary b) t‖ = 1 := fun t ↦ by
    rw [hdiff, pow_apply, norm_pow, hb_norm t, one_pow]
  have hpow2_ne : ∀ t : UnitAddCircle, (diskBoundary b ^ 2) t ≠ 0 := fun t ↦
    pow_ne_zero 2 (hb_ne t)
  have hpow_wind : TauCeti.circleWindingNumber (f - diskBoundary b) = 3 := by
    rw [hdiff, show diskBoundary b ^ 3 = diskBoundary b ^ 2 * diskBoundary b by ring,
      TauCeti.circleWindingNumber_mul hpow2_ne hb_ne, sq,
      TauCeti.circleWindingNumber_mul hb_ne hb_ne, hb_wind]
    norm_num
  have hopt := bestDiskRationalError_eq_of_forall_norm_sub_eq hb_rat
    (by omega : (1 + 1 + 1 : ℤ) ≤ TauCeti.circleWindingNumber (f - diskBoundary b)) hpow_norm
  exact ⟨f, b, hb_rat, hb_not_poly, hpow_norm, hpow_wind, hopt.1, hopt.2.trans hopt.1⟩

/-- **Sharpness of the winding threshold $\mu + \nu + 1$** at $\mu = \nu = 1$ ($m = 2$): for
$\tilde{r}(z) = (2 + z)/(2 - z)$, $r(z) = (3 + 2z)/(3 - z)$, and $f = \Gamma \tilde{r}$, both $r$
and $\tilde{r}$ lie in $\mathcal{R}_{1,1}(\overline{\mathbb{D}})$, $f - \Gamma r$ vanishes nowhere
on `UnitAddCircle` with winding number $2 = \mu + \nu$ (one below $\mu + \nu + 1 = 3$) and minimum
modulus $\ge 1/12$, yet $\|f - \Gamma \tilde{r}\|_\infty = 0$ and $E_{1,1}(f) = 0$. -/
theorem exists_winding_two_not_near_optimal_type_one_one :
    ∃ (f : C(UnitAddCircle, ℂ)) (r rTilde : DiskAlgebra),
      IsDiskAnalyticRational 1 1 r ∧
      IsDiskAnalyticRational 1 1 rTilde ∧
      (∀ t : UnitAddCircle, (f - diskBoundary r) t ≠ 0) ∧
      TauCeti.circleWindingNumber (f - diskBoundary r) = 2 ∧
      (1 / 12 : ℝ) ≤ sInf (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) ∧
      ‖f - diskBoundary rTilde‖ = 0 ∧
      bestDiskRationalError 1 1 f = 0 := by
  -- Step 1: verify `rTilde(z) = (2 + z)/(2 - z)` and `r(z) = (3 + 2z)/(3 - z)` belong to `R_{1,1}`.
  have hqTilde : ∀ z ∈ closedBall (0 : ℂ) 1, (2 - Polynomial.X : Polynomial ℂ).eval z ≠ 0 :=
    fun z hz ↦ by simpa using eval_nat_sub_X_ne_zero_of_one_lt (c := 2) one_lt_two hz
  have hq : ∀ z ∈ closedBall (0 : ℂ) 1, (3 - Polynomial.X : Polynomial ℂ).eval z ≠ 0 :=
    fun z hz ↦ by simpa using eval_nat_sub_X_ne_zero_of_one_lt (c := 3) (by norm_num) hz
  let pTilde : Polynomial ℂ := 2 + Polynomial.X
  let qTilde : Polynomial ℂ := 2 - Polynomial.X
  let p : Polynomial ℂ := 3 + 2 * Polynomial.X
  let q : Polynomial ℂ := 3 - Polynomial.X
  let rTilde : DiskAlgebra := diskRational pTilde qTilde hqTilde
  let r : DiskAlgebra := diskRational p q hq
  have hpTilde_deg : pTilde.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  have hqTilde_deg : qTilde.natDegree ≤ 1 := by
    simpa [qTilde, map_ofNat] using natDegree_C_sub_X_le_one 2
  have hp_deg : p.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hq_deg : q.natDegree ≤ 1 := by
    simpa [q, map_ofNat] using natDegree_C_sub_X_le_one 3
  have hrTilde : IsDiskAnalyticRational 1 1 rTilde :=
    ⟨pTilde, qTilde, hqTilde, hpTilde_deg, hqTilde_deg, rfl⟩
  have hr : IsDiskAnalyticRational 1 1 r := ⟨p, q, hq, hp_deg, hq_deg, rfl⟩
  -- Step 2: clear denominators in `(Γ rTilde - Γ r) * Γ(qTilde * q) = e₂` and lower-bound
  -- the pointwise error.
  let f : C(UnitAddCircle, ℂ) := diskBoundary rTilde
  have hid : pTilde * q - p * qTilde = Polynomial.X ^ 2 := by
    dsimp only [pTilde, qTilde, p, q]; ring
  have hclear : (rTilde - r) * polynomialToDiskAlgebra (qTilde * q) =
      polynomialToDiskAlgebra (Polynomial.X ^ 2) := by
    rw [← hid]
    exact diskRational_sub_mul_polynomialToDiskAlgebra pTilde qTilde p q hqTilde hq
  have hbnd : (f - diskBoundary r) * diskBoundary (polynomialToDiskAlgebra (qTilde * q)) =
      AddCircle.fourier (T := 1) 2 := by
    have h1 := congrArg diskBoundary hclear
    rw [map_mul, map_sub] at h1
    exact h1.trans (diskBoundary_polynomialToDiskAlgebra_X_pow 2)
  have hQ_unit : IsUnit (polynomialToDiskAlgebra (qTilde * q)) := by
    rw [map_mul]
    exact (isUnit_polynomialToDiskAlgebra_of_forall_closedBall_ne_zero hqTilde).mul
      (isUnit_polynomialToDiskAlgebra_of_forall_closedBall_ne_zero hq)
  have hlo : ∀ t : UnitAddCircle, (1 / 12 : ℝ) ≤ ‖(f - diskBoundary r) t‖ := fun t ↦ by
    have hev := congrArg (fun g : C(UnitAddCircle, ℂ) ↦ ‖g t‖) hbnd
    simp only [mul_apply, norm_mul, norm_fourier_unitAddCircle_apply,
      diskBoundary_polynomialToDiskAlgebra_apply, Polynomial.eval_mul] at hev
    have h2 : ‖qTilde.eval (AddCircle.fourier (T := 1) 1 t)‖ ≤ 3 := by
      simpa [qTilde] using (norm_sub_fourier_one_le (c := 2) (by norm_num) t).trans_eq (by norm_num)
    have h3 : ‖q.eval (AddCircle.fourier (T := 1) 1 t)‖ ≤ 4 := by
      simpa [q] using (norm_sub_fourier_one_le (c := 3) (by norm_num) t).trans_eq (by norm_num)
    have hprod_le :
        ‖qTilde.eval (AddCircle.fourier (T := 1) 1 t)‖ * ‖q.eval (AddCircle.fourier (T :=
            1) 1 t)‖ ≤ 12 := by
      nlinarith [norm_nonneg (qTilde.eval (AddCircle.fourier (T := 1) 1 t)),
        norm_nonneg (q.eval (AddCircle.fourier (T := 1) 1 t))]
    nlinarith [norm_nonneg ((f - diskBoundary r) t)]
  -- Step 3: deduce winding number `2`, minimum modulus `≥ 1/12`, and `E_{1,1}(f) = 0`.
  have hne : ∀ t : UnitAddCircle, (f - diskBoundary r) t ≠ 0 := fun t ht ↦ by
    have h := hlo t; rw [ht, norm_zero] at h; linarith
  have hwind : TauCeti.circleWindingNumber (f - diskBoundary r) = 2 := by
    have hwind_eq := circleWindingNumber_eq_of_mul_diskBoundary_unit hQ_unit hne hbnd
    rw [hwind_eq, TauCeti.circleWindingNumber_fourier]
  have hsInf_ge :
      (1 / 12 : ℝ) ≤ sInf (Set.range fun t : UnitAddCircle ↦ ‖(f - diskBoundary r) t‖) :=
    le_csInf ⟨‖(f - diskBoundary r) 0‖, 0, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact hlo t)
  have herr0 : ‖f - diskBoundary rTilde‖ = 0 := by simp [f]
  have hbest0 : bestDiskRationalError 1 1 f = 0 :=
    le_antisymm
      ((bestDiskRationalError_le_of_isDiskAnalyticRational hrTilde f).trans_eq herr0)
      (bestDiskRationalError_nonneg 1 1 f)
  exact ⟨f, r, rTilde, hr, hrTilde, hne, hwind, hsInf_ge, herr0, hbest0⟩

end WitnessesAndSharpness

end Complex
