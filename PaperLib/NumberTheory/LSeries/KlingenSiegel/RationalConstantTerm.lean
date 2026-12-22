/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Siegel's Rational Constant-Term Relation for Level-One Modular Forms

This module establishes two tools used in Siegel's proof of the Klingen–Siegel theorem:

1. A constructor `PaperLib.KlingenSiegel.modularFormOfQSeries` turning a weight-`k`
   `SL(2, ℤ)`-slash-invariant function on the upper half-plane given by a convergent
   `q`-expansion into a holomorphic level-one modular form `ModularForm 𝒮ℒ k` with those
   exact `q`-expansion coefficients.
2. Siegel's finite rational linear relation
   `PaperLib.KlingenSiegel.exists_linear_relation_qExpansion_coeff_zero`: for every positive
   weight `k ≥ 1`, there exist a finite set `S` of positive integers and rational weights
   `α : ℕ → ℚ` such that `a₀(f) = ∑ n ∈ S, α n * aₙ(f)` for every `f : ModularForm 𝒮ℒ k`.
   In particular (`PaperLib.KlingenSiegel.exists_rat_qExpansion_coeff_zero`), if all
   positive-index Fourier coefficients of `f` are rational, then its constant term `a₀(f)` is
   rational.

All theorems in this file are proved directly under standard Lean axioms.

## References

* C. L. Siegel, *Berechnung von Zetafunktionen an ganzzahligen Stellen*,
  Nachr. Akad. Wiss. Göttingen, II. Math.-Phys. Kl. (1969), no. 10, 87–102;
  reprinted in *Gesammelte Abhandlungen*, Vol. IV, Springer, 1979, pp. 82–97.
  DOI: `10.1007/978-3-642-61867-3_7`.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer, 1999, Chapter VII, §9. DOI: `10.1007/978-3-662-03983-0`.
* Diksha Rani Bansal, Bibekananda Maji, *A Number Field Analogue of Ramanujan's identity for
  $ζ(2m+1)$*, arXiv:2407.03660 (2024) (source licensed under CC BY 4.0).
-/

open Complex Filter Function Matrix.SpecialLinearGroup Metric ModularForm ModularFormClass
  ModularGroup OnePoint Set SlashInvariantForm SlashInvariantFormClass
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

public section

namespace PaperLib.KlingenSiegel

/-! ### Modular forms from convergent `q`-expansions -/

private lemma qParam_one_eq (τ : ℍ) :
    Periodic.qParam (1 : ℝ) τ = cexp (2 * π * I * τ) := by
  simp [Periodic.qParam]

private lemma norm_ofScalars_apply (c : ℕ → ℂ) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ c n‖ = ‖c n‖ := by
  rw [FormalMultilinearSeries.ofScalars,
    ← (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin n) ℂ).symm.norm_map]
  simp

private lemma radius_ofScalars_ge_one_of_hasSum_qSeries {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * cexp (2 * π * I * τ) ^ n) (f τ)) :
    (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · exact zero_le
  · lift r to NNReal using hr.ne_top
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast pos_iff_ne_zero.mpr (by simpa using hr0)
    have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr
    have hlog_neg : Real.log (r : ℝ) < 0 := Real.log_neg hr_pos hr_lt
    let y : ℝ := -Real.log (r : ℝ) / (2 * π)
    have hy_pos : 0 < y := div_pos (neg_pos.mpr hlog_neg) Real.two_pi_pos
    let τ : ℍ := ⟨I * (y : ℂ), by simp [hy_pos]⟩
    have hq : cexp (2 * π * I * τ) = (r : ℂ) := by
      have harg : (2 * π * I * (τ : ℂ)) = ((Real.log (r : ℝ) : ℝ) : ℂ) := by
        have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        have hτ : (τ : ℂ) = I * (-((Real.log (r : ℝ) : ℂ)) / (2 * π)) := by
          simp [τ, y]
        rw [hτ]
        field_simp [hpi]
        ring_nf
        simp
      rw [harg, ← Complex.ofReal_exp, Real.exp_log hr_pos]
    have hs : Summable (fun n : ℕ ↦ ‖c n‖ * (r : ℝ) ^ n) := by
      have hnorm := (hsum τ).summable.norm
      refine hnorm.congr fun n ↦ ?_
      rw [hq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    refine hs.congr fun n ↦ ?_
    rw [norm_ofScalars_apply]

private lemma mdifferentiable_of_hasSum_qSeries {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * cexp (2 * π * I * τ) ^ n) (f τ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ENNReal) ≤ p.radius := radius_ofScalars_ge_one_of_hasSum_qSeries hsum
  have hfp : HasFPowerSeriesOnBall p.sum p 0 1 := by
    refine ⟨hrad, zero_lt_one, fun {w} hw ↦ ?_⟩
    rw [zero_add]
    have hw_lt : ‖w‖ₑ < 1 := by
      simpa [Metric.mem_eball, edist_zero_right] using hw
    exact p.hasSum (by simpa [Metric.mem_eball, edist_zero_right] using lt_of_lt_of_le hw_lt hrad)
  have hdiff : DifferentiableOn ℂ p.sum (Metric.ball 0 1) := by
    intro w hw
    have hw' : w ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hw)
    exact (hfp.analyticAt_of_mem hw').differentiableAt.differentiableWithinAt
  have hfeq : ∀ τ : ℍ, f τ = p.sum (cexp (2 * π * I * τ)) := by
    intro τ
    have hlt : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    have hps : HasSum (fun n : ℕ ↦ c n * cexp (2 * π * I * τ) ^ n)
        (p.sum (cexp (2 * π * I * τ))) := by
      have h1 := hfp.hasSum (y := cexp (2 * π * I * τ))
        (by simpa [Metric.mem_eball, edist_zero_right] using ENNReal.ofReal_lt_one.mpr hlt)
      simpa [p, FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm] using h1
    exact (hsum τ).unique hps
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  let τ : ℍ := ⟨z, hz⟩
  have hmem : cexp (2 * π * I * z) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hp_diff : DifferentiableAt ℂ p.sum (cexp (2 * π * I * z)) :=
    (hdiff _ hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
  have hexp_diff : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * w)) z := by
    fun_prop
  have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ p.sum (cexp (2 * π * I * w))) z := by
    exact DifferentiableAt.comp (g := p.sum) (f := fun w : ℂ ↦ cexp (2 * π * I * w)) z
      hp_diff hexp_diff
  have hev : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 z] (fun w : ℂ ↦ p.sum (cexp (2 * π * I * w))) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hw, hfeq ⟨w, hw⟩]
  exact (hcomp.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Construct a level-one modular form `ModularForm 𝒮ℒ k` from a weight-`k`
`SL(2, ℤ)`-slash-invariant function given everywhere on `ℍ` by an unconditionally convergent
`q`-expansion `∑' n, c n * exp (2πiτ) ^ n`. -/
noncomputable def modularFormOfQSeries (k : ℤ) (f : ℍ → ℂ) (c : ℕ → ℂ)
    (hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * cexp (2 * π * I * τ) ^ n) (f τ))
    (hslash : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hslash γ
  holo' := mdifferentiable_of_hasSum_qSeries hsum
  bdd_at_cusps' {c₀} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [hslash γ]
    refine isBoundedAtImInfty_of_hasSum_qExpansion one_pos (c := c) fun τ ↦ ?_
    simpa [qParam_one_eq, smul_eq_mul] using hsum τ

/-- Pointwise evaluation of `modularFormOfQSeries`. -/
@[simp]
theorem modularFormOfQSeries_apply (k : ℤ) (f : ℍ → ℂ) (c : ℕ → ℂ)
    (hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * cexp (2 * π * I * τ) ^ n) (f τ))
    (hslash : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (τ : ℍ) :
    modularFormOfQSeries k f c hsum hslash τ = f τ := by
  rfl

/-- The `n`-th `q`-expansion coefficient of `modularFormOfQSeries k f c hsum hslash` is `c n`. -/
theorem qExpansion_modularFormOfQSeries_coeff (k : ℤ) (f : ℍ → ℂ) (c : ℕ → ℂ)
    (hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * cexp (2 * π * I * τ) ^ n) (f τ))
    (hslash : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (n : ℕ) :
    (qExpansion 1 (modularFormOfQSeries k f c hsum hslash)).coeff n = c n := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (f := modularFormOfQSeries k f c hsum hslash) (fun τ ↦ ?_) n
  simpa [qParam_one_eq, smul_eq_mul] using hsum τ

/-! ### Spanning `ModularForm 𝒮ℒ k` by `E₄^a E₆^b` with rational `q`-expansions -/

private noncomputable def eisensteinQSeriesRat (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 1 else -(2 * (j : ℚ) / bernoulli j) * (ArithmeticFunction.sigma (j - 1) n : ℚ)

private lemma eisensteinQSeriesRat_map_eq {j : ℕ} (hj : 3 ≤ j) (hje : Even j) :
    (eisensteinQSeriesRat j).map (algebraMap ℚ ℂ) = qExpansion 1 (ModularForm.E hj) := by
  ext n
  rw [PowerSeries.coeff_map, eisensteinQSeriesRat, PowerSeries.coeff_mk,
    EisensteinSeries.E_qExpansion_coeff hj hje n]
  split_ifs with hn
  · simp
  · simp [map_neg, map_mul, map_div₀]

private def monomialIndex (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun ab ↦ 4 * ab.1 + 6 * ab.2 = k)

private lemma mem_monomialIndex {k : ℕ} {ab : ℕ × ℕ} :
    ab ∈ monomialIndex k ↔ 4 * ab.1 + 6 * ab.2 = k := by
  simp only [monomialIndex, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨⟨by omega, by omega⟩, h⟩

private noncomputable def monomialForm {k : ℕ} (ab : {x : ℕ × ℕ // x ∈ monomialIndex k}) :
    ModularForm 𝒮ℒ (k : ℤ) :=
  ModularForm.mcast (by
    have h := mem_monomialIndex.mp ab.property
    omega) ((E₄.pow ab.val.1).mul (E₆.pow ab.val.2))

private noncomputable def monomialQSeriesRat {k : ℕ} (ab : {x : ℕ × ℕ // x ∈ monomialIndex k}) :
    PowerSeries ℚ :=
  eisensteinQSeriesRat 4 ^ ab.val.1 * eisensteinQSeriesRat 6 ^ ab.val.2

private lemma qExpansion_monomialForm_eq {k : ℕ} (ab : {x : ℕ × ℕ // x ∈ monomialIndex k}) :
    qExpansion 1 (monomialForm ab) = (monomialQSeriesRat ab).map (algebraMap ℚ ℂ) := by
  rw [monomialForm, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    monomialQSeriesRat, map_mul, map_pow, map_pow,
    eisensteinQSeriesRat_map_eq (j := 4) (by norm_num) ⟨2, rfl⟩,
    eisensteinQSeriesRat_map_eq (j := 6) (by norm_num) ⟨3, rfl⟩]

private lemma directSum_of_apply_eq_mcast {a b : ℤ} (hab : a = b) (f : ModularForm 𝒮ℒ a) :
    DirectSum.of (ModularForm 𝒮ℒ) a f b = ModularForm.mcast hab f := by
  subst hab
  ext z
  simp

private lemma evalE₄E₆_monomial_apply {k : ℕ} (d : Fin 2 →₀ ℕ) (c : ℂ) :
    evalE₄E₆ (MvPolynomial.monomial d c) (k : ℤ) =
      if h : (d 0, d 1) ∈ monomialIndex k then
        c • monomialForm ⟨(d 0, d 1), h⟩
      else 0 := by
  have hmon : evalE₄E₆ (MvPolynomial.monomial d c) =
      c • DirectSum.of (ModularForm 𝒮ℒ) (d 0 • (4 : ℤ) + d 1 • (6 : ℤ))
        ((E₄.pow (d 0)).mul (E₆.pow (d 1))) := by
    rw [MvPolynomial.monomial_fin_two, map_mul, map_mul, map_pow, map_pow,
      evalE₄E₆_X_zero, evalE₄E₆_X_one, ModularForm.directSum_of_pow,
      ModularForm.directSum_of_pow, mul_assoc, DirectSum.of_mul_of]
    change evalE₄E₆ (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) c) * _ = _
    rw [AlgHom.commutes, ← Algebra.smul_def]
    rfl
  rw [hmon, DirectSum.smul_apply]
  split_ifs with h
  · have hk : d 0 • (4 : ℤ) + d 1 • (6 : ℤ) = (k : ℤ) := by
      have := mem_monomialIndex.mp h
      simp only [nsmul_eq_mul]
      omega
    rw [directSum_of_apply_eq_mcast hk]
    rfl
  · have hne : d 0 • (4 : ℤ) + d 1 • (6 : ℤ) ≠ (k : ℤ) := by
      intro heq
      apply h
      rw [mem_monomialIndex]
      simp only [nsmul_eq_mul] at heq
      omega
    rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]

private lemma exists_linear_combination_monomialForm {k : ℕ} (f : ModularForm 𝒮ℒ (k : ℤ)) :
    ∃ w : {x : ℕ × ℕ // x ∈ monomialIndex k} → ℂ,
      f = ∑ i, w i • monomialForm i := by
  obtain ⟨p, hp⟩ := evalE₄E₆_surjective (DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) f)
  have hf : f = evalE₄E₆ p (k : ℤ) := by
    simpa using (congr_arg (fun x : DirectSum ℤ (ModularForm 𝒮ℒ) ↦ x (k : ℤ)) hp).symm
  rw [hf, p.as_sum, map_sum, DirectSum.sum_apply]
  let w : {x : ℕ × ℕ // x ∈ monomialIndex k} → ℂ := fun i ↦
    ∑ d ∈ p.support.filter (fun d ↦ (d 0, d 1) = i.val), p.coeff d
  refine ⟨w, ?_⟩
  have h1 : ∀ d ∈ p.support,
      evalE₄E₆ (MvPolynomial.monomial d (p.coeff d)) (k : ℤ) =
        if h : (d 0, d 1) ∈ monomialIndex k then
          p.coeff d • monomialForm ⟨(d 0, d 1), h⟩
        else 0 := fun d _ ↦ evalE₄E₆_monomial_apply d (p.coeff d)
  rw [Finset.sum_congr rfl h1]
  have hinner : ∀ d ∈ p.support,
      (if h : (d 0, d 1) ∈ monomialIndex k then p.coeff d • monomialForm ⟨(d 0, d 1), h⟩ else 0) =
        ∑ i : {x : ℕ × ℕ // x ∈ monomialIndex k},
          if (d 0, d 1) = i.val then p.coeff d • monomialForm i else 0 := by
    intro d _
    by_cases h : (d 0, d 1) ∈ monomialIndex k
    · rw [dite_eq_left_of_eq_true (eq_true h), Finset.sum_eq_single ⟨(d 0, d 1), h⟩]
      · simp
      · intro i _ hi
        refine ite_eq_right_iff.mpr fun heq ↦ ?_
        exact absurd (Subtype.ext heq.symm) hi
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      refine ite_eq_right_iff.mpr fun heq ↦ ?_
      exact absurd (heq ▸ i.property) h
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [w, Finset.sum_smul, Finset.sum_filter, ite_smul, zero_smul]

/-! ### Finite rational linear relation for the constant term -/

private lemma coeff_zero_eq_zero_of_forall_pos_eq_zero {k : ℕ} (hk : 1 ≤ k)
    (g : ModularForm 𝒮ℒ (k : ℤ))
    (hpos : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 g).coeff n = 0) :
    (qExpansion 1 g).coeff 0 = 0 := by
  have hconst : (g : ℍ → ℂ) = Function.const ℍ ((qExpansion 1 g).coeff 0) := by
    ext τ
    have hsum := ModularForm.hasSum_qExpansion (f := g) one_pos one_mem_strictPeriods_SL τ
    have hsingle : HasSum (fun n : ℕ ↦ (qExpansion 1 g).coeff n * Periodic.qParam (1 : ℝ) τ ^ n)
        ((qExpansion 1 g).coeff 0) := by
      convert hasSum_ite_eq (0 : ℕ) ((qExpansion 1 g).coeff 0) using 1
      ext n
      rcases n with _ | n
      · simp
      · simp [hpos (n + 1) (Nat.succ_le_succ (Nat.zero_le n))]
    exact hsum.unique hsingle
  have hk0 : (k : ℤ) ≠ 0 := by omega
  rcases SlashInvariantForm.wt_eq_zero_of_eq_const (k : ℤ) hconst with h | h
  · exact absurd h hk0
  · exact h

private lemma qExpansion_sum_smul {ι : Type*} [Fintype ι] {k : ℤ}
    (c : ι → ℂ) (b : ι → ModularForm 𝒮ℒ k) :
    qExpansion 1 (⇑(∑ i : ι, c i • b i : ModularForm 𝒮ℒ k)) =
      ∑ i : ι, c i • qExpansion 1 (b i) := by
  have h1 := map_sum (ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL k)
    (fun i : ι ↦ c i • b i) Finset.univ
  simp only [ModularForm.qExpansionAddHom_apply] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (c i) (b i)

private lemma exists_finset_rat_relation_of_kernel_imp {ι : Type*} [Fintype ι]
    (r : ι → ℕ → ℚ)
    (himp : ∀ x : ι → ℚ, (∀ n : ℕ, 1 ≤ n → ∑ i : ι, x i * r i n = 0) →
      ∑ i : ι, x i * r i 0 = 0) :
    ∃ (S : Finset ℕ) (α : ℕ → ℚ),
      (∀ n ∈ S, 1 ≤ n) ∧ ∀ i : ι, r i 0 = ∑ n ∈ S, α n * r i n := by
  classical
  let T : (S : Finset ℕ) → (ι → ℚ) →ₗ[ℚ] (S → ℚ) := fun S ↦
    { toFun := fun x n ↦ ∑ i : ι, x i * r i n.val
      map_add' := fun x y ↦ by
        ext n
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext n
        simp [Finset.mul_sum, mul_assoc] }
  let e₀ : (ι → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ ∑ i : ι, x i * r i 0
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum, mul_assoc] }
  have hex_dim : ∃ d : ℕ, ∃ S : Finset ℕ,
      (∀ n ∈ S, 1 ≤ n) ∧ Module.finrank ℚ (LinearMap.ker (T S)) = d :=
    ⟨Module.finrank ℚ (LinearMap.ker (T ∅)), ∅, by simp, rfl⟩
  obtain ⟨S, hSpos, hSdim⟩ := Nat.find_spec hex_dim
  have hker : LinearMap.ker (T S) ≤ LinearMap.ker e₀ := by
    intro x hx
    rw [LinearMap.mem_ker]
    refine himp x fun n hn ↦ ?_
    by_contra hne
    let S' : Finset ℕ := insert n S
    have hS'pos : ∀ m ∈ S', 1 ≤ m := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hmS
      · exact hn
      · exact hSpos m hmS
    have hsub : LinearMap.ker (T S') ≤ LinearMap.ker (T S) := by
      intro y hy
      rw [LinearMap.mem_ker] at hy ⊢
      ext m
      have := congr_fun hy ⟨m.val, Finset.mem_insert_of_mem m.property⟩
      simpa [T] using this
    have hlt : LinearMap.ker (T S') < LinearMap.ker (T S) := by
      refine lt_of_le_of_ne hsub ?_
      intro heq
      have hx' : x ∈ LinearMap.ker (T S') := heq.symm ▸ hx
      rw [LinearMap.mem_ker] at hx'
      have := congr_fun hx' ⟨n, Finset.mem_insert_self n S⟩
      exact hne (by simpa [T] using this)
    have hfin_lt :
        Module.finrank ℚ (LinearMap.ker (T S')) < Module.finrank ℚ (LinearMap.ker (T S)) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    rw [hSdim] at hfin_lt
    exact Nat.find_min hex_dim hfin_lt ⟨S', hS'pos, rfl⟩
  let f₁ : ((ι → ℚ) ⧸ LinearMap.ker (T S)) →ₗ[ℚ] ℚ :=
    Submodule.liftQ (LinearMap.ker (T S)) e₀ hker
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.range (T S)).subtype
    (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
  let Λ : (S → ℚ) →ₗ[ℚ] ℚ :=
    f₁.comp ((LinearMap.quotKerEquivRange (T S)).symm.toLinearMap.comp ρ)
  have hΛ : ∀ x : ι → ℚ, Λ (T S x) = e₀ x := by
    intro x
    have hρx : ρ (T S x) = ⟨T S x, LinearMap.mem_range_self (T S) x⟩ := by
      have := congr_arg (fun l ↦ l ⟨T S x, LinearMap.mem_range_self (T S) x⟩) hρ
      simpa using this
    change f₁ ((LinearMap.quotKerEquivRange (T S)).symm (ρ (T S x))) = e₀ x
    rw [hρx]
    have hq : (LinearMap.quotKerEquivRange (T S)).symm
        ⟨T S x, LinearMap.mem_range_self (T S) x⟩ = Submodule.Quotient.mk x := by
      apply (LinearMap.quotKerEquivRange (T S)).injective
      simp
    rw [hq]
    rfl
  let α : ℕ → ℚ := fun n ↦ if h : n ∈ S then Λ (Pi.single ⟨n, h⟩ 1) else 0
  refine ⟨S, α, hSpos, fun i ↦ ?_⟩
  have hxi := hΛ (Pi.single i 1)
  have he0 : e₀ (Pi.single i 1) = r i 0 := by
    simp [e₀, Pi.single_apply]
  have hT : T S (Pi.single i 1) = ∑ m : S, r i m.val • Pi.single m (1 : ℚ) := by
    ext m
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  rw [he0, hT, map_sum] at hxi
  rw [← hxi, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [_root_.map_smul, smul_eq_mul, mul_comm]
  simp only [α, m.property, ↓reduceDIte]

/-- **Siegel's rational constant-term relation**: for every positive integer weight `k ≥ 1`, there
exist a finite set `S` of positive integers and rational weights `α : ℕ → ℚ` such that every
level-one modular form `f : ModularForm 𝒮ℒ k` satisfies
`a₀(f) = ∑ n ∈ S, α n * aₙ(f)`. -/
theorem exists_linear_relation_qExpansion_coeff_zero {k : ℕ} (hk : 1 ≤ k) :
    ∃ (S : Finset ℕ) (α : ℕ → ℚ),
      (∀ n ∈ S, 1 ≤ n) ∧
      ∀ f : ModularForm 𝒮ℒ (k : ℤ),
        (qExpansion 1 f).coeff 0 = ∑ n ∈ S, (α n : ℂ) * (qExpansion 1 f).coeff n := by
  let ι := {x : ℕ × ℕ // x ∈ monomialIndex k}
  let r : ι → ℕ → ℚ := fun i n ↦ (monomialQSeriesRat i).coeff n
  have hr : ∀ (i : ι) (n : ℕ), (qExpansion 1 (monomialForm i)).coeff n = (r i n : ℂ) := by
    intro i n
    rw [qExpansion_monomialForm_eq, PowerSeries.coeff_map]
    rfl
  obtain ⟨S, α, hSpos, hrel_basis⟩ := exists_finset_rat_relation_of_kernel_imp r fun x hpos ↦ by
    let g : ModularForm 𝒮ℒ (k : ℤ) := ∑ i : ι, (x i : ℂ) • monomialForm i
    have hcoeff_g : ∀ n : ℕ, (qExpansion 1 g).coeff n = ((∑ i : ι, x i * r i n : ℚ) : ℂ) := by
      intro n
      rw [show qExpansion 1 (⇑g) = ∑ i : ι, (x i : ℂ) • qExpansion 1 (monomialForm i) from
        qExpansion_sum_smul (fun i : ι ↦ (x i : ℂ)) monomialForm, map_sum]
      simp [hr, Rat.cast_sum, Rat.cast_mul]
    have hg0 : (qExpansion 1 g).coeff 0 = 0 :=
      coeff_zero_eq_zero_of_forall_pos_eq_zero hk g fun n hn ↦ by
        rw [hcoeff_g n, hpos n hn, Rat.cast_zero]
    rw [hcoeff_g 0] at hg0
    exact Rat.cast_eq_zero.mp hg0
  refine ⟨S, α, hSpos, fun f ↦ ?_⟩
  obtain ⟨w, rfl⟩ := exists_linear_combination_monomialForm f
  have hqsum : ∀ n : ℕ,
      (qExpansion 1 (⇑(∑ i : ι, w i • monomialForm i : ModularForm 𝒮ℒ (k : ℤ)))).coeff n =
        ∑ i : ι, w i * (r i n : ℂ) := by
    intro n
    rw [qExpansion_sum_smul w monomialForm, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hr]
  rw [hqsum 0]
  have hrhs : ∑ n ∈ S, (α n : ℂ) *
      (qExpansion 1 (⇑(∑ i : ι, w i • monomialForm i : ModularForm 𝒮ℒ (k : ℤ)))).coeff n =
      ∑ n ∈ S, ∑ i : ι, (α n : ℂ) * (w i * (r i n : ℂ)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hqsum n, Finset.mul_sum]
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrelC : (r i 0 : ℂ) = ∑ n ∈ S, (α n : ℂ) * (r i n : ℂ) := by
    exact_mod_cast hrel_basis i
  rw [hrelC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- If a level-one modular form `f : ModularForm 𝒮ℒ k` of positive weight `k ≥ 1` has rational
positive-index Fourier coefficients, then its constant term `(qExpansion 1 f).coeff 0` is
rational. -/
theorem exists_rat_qExpansion_coeff_zero {k : ℕ} (hk : 1 ≤ k) (f : ModularForm 𝒮ℒ (k : ℤ))
    (hrat : ∀ n : ℕ, 1 ≤ n → ∃ q : ℚ, (qExpansion 1 f).coeff n = (q : ℂ)) :
    ∃ q : ℚ, (qExpansion 1 f).coeff 0 = (q : ℂ) := by
  classical
  obtain ⟨S, α, hSpos, hrel⟩ := exists_linear_relation_qExpansion_coeff_zero hk
  choose qn hqn using hrat
  refine ⟨∑ n ∈ S, if h : 1 ≤ n then α n * qn n h else 0, ?_⟩
  rw [hrel f, Rat.cast_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have h1 : 1 ≤ n := hSpos n hn
  simp only [h1, ↓reduceDIte, Rat.cast_mul, ← hqn n h1]

end PaperLib.KlingenSiegel
