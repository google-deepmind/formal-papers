module

public import PaperLib.Analysis.SeveralComplexVariables.BohrRadius.Defs

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Complex.TorusIntegral

/-!
# Multivariate Carathéodory Slice Estimates, Polydisc Parseval Bounds, and Exact Bohr Radii

This module develops the homogeneous Taylor polynomial decomposition `Complex.homogTaylorPoly` on
complete Reinhardt domains, proves the multivariate Carathéodory slice estimate `‖f_m(z)‖ < 2` and
homogeneous Carathéodory membership `1 + f_m / 2 ∈ 𝒫^m(Ω)`, establishes the distinguished polydisc
Parseval bound `∑_{|α|=m} ‖c_α(f)‖² R^{2α} ≤ 4`, and evaluates the exact one-dimensional classical
and $p$-powered Bohr radii `K¹(𝔻) = 1/3` and `H¹_p(𝔻) = ((2^p - 1)/(2^{p+1} - 1))^{1/p}` as well as
the exact multivariate $p$-powered Bohr radius `H^n_p(B_{\ell^n_q})` for `p ≥ 2`.

## Main declarations

* `Complex.homogTaylorPoly`, `Complex.homogTaylorPoly_def`, `Complex.homogTaylorPoly_zero`,
  `Complex.homogTaylorPoly_smul`, `Complex.differentiable_homogTaylorPoly`,
  `Complex.homogTaylorPoly_eq_mvPolynomial_eval`,
  `Complex.hasSum_homogTaylorPoly_of_isCompleteReinhardt`: $m$-homogeneous Taylor polynomial of a
  multivariate function at `0` and homogeneous degree-grouped convergence on complete Reinhardt
  domains.
* `Complex.norm_homogTaylorPoly_lt_two`,
  `Complex.one_add_half_homogTaylorPoly_mem_homogCaratheodoryClass`: multivariate Carathéodory
  slice bound `‖f_m(z)‖ < 2` and homogeneous polynomial embedding into `homogCaratheodoryClass Ω m`.
* `Complex.norm_holomorphicTaylorCoeff_fin_one_le`,
  `Complex.poweredBohrRadius_lpUnitBall_top_one`, `Complex.poweredBohrRadius_lpUnitBall_fin_one`,
  `Complex.poweredBohrRadius_one_lpUnitBall_top_one`,
  `Complex.classicalBohrRadius_lpUnitBall_top_one`: exact one-dimensional Carathéodory coefficient
  bound and classical / $p$-powered Bohr radii on `lpUnitBall q 1` (`1 ≤ q`) and the unit disc.
* `Complex.sum_norm_sq_holomorphicTaylorCoeff_le_four`,
  `Complex.poweredBohrRadius_lpUnitBall_of_two_le`: distinguished polydisc Parseval estimate and
  exact multivariate $p$-powered Bohr radius `H^n_p(B_{\ell^n_q}) = ((2^p - 1)/(2^{p+1} - 1))^{1/p}`
  for all `2 ≤ p`, `1 ≤ q`, and `1 ≤ n`.

## References

* Vasudevarao Allu, Himadri Halder, Subhadip Pal, *Arithmetic Bohr radius for the Minkowski
  space*, arXiv:2309.15550 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Real

namespace Complex

/-! ### Homogeneous Taylor Polynomials on Complete Reinhardt Domains -/

section HomogTaylor

private lemma antidiagonalTuple_zero (n : ℕ) :
    Finset.Nat.antidiagonalTuple n 0 = {0} := by
  ext α
  simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton, funext_iff, Pi.zero_apply]
  exact ⟨fun h j ↦ (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j),
    fun h ↦ Finset.sum_eq_zero fun j _ ↦ h j⟩

/-- The *$m$-homogeneous Taylor polynomial* `f_m(z) = ∑_{|α|=m} c_α(f) z^α` of
`f : (Fin n → ℂ) → ℂ` at `0`. -/
noncomputable def homogTaylorPoly {n : ℕ} (f : (Fin n → ℂ) → ℂ) (m : ℕ) (z : Fin n → ℂ) : ℂ :=
  ∑ α ∈ Finset.Nat.antidiagonalTuple n m, holomorphicTaylorCoeff f 0 α * ∏ j, z j ^ α j

/-- Definitional unfolding of `Complex.homogTaylorPoly`. -/
theorem homogTaylorPoly_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (m : ℕ) (z : Fin n → ℂ) :
    homogTaylorPoly f m z =
      ∑ α ∈ Finset.Nat.antidiagonalTuple n m,
        holomorphicTaylorCoeff f 0 α * ∏ j, z j ^ α j := by
  rw [homogTaylorPoly]

/-- At degree `m = 0`, `homogTaylorPoly f 0 z` evaluates to `f 0`. -/
@[simp, grind =]
theorem homogTaylorPoly_zero {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    homogTaylorPoly f 0 z = f 0 := by
  rw [homogTaylorPoly_def, antidiagonalTuple_zero, Finset.sum_singleton]
  simp

/-- Scalar homogeneity `homogTaylorPoly f m (c • z) = c ^ m * homogTaylorPoly f m z`. -/
@[simp]
theorem homogTaylorPoly_smul {n : ℕ} (f : (Fin n → ℂ) → ℂ) (m : ℕ) (c : ℂ) (z : Fin n → ℂ) :
    homogTaylorPoly f m (c • z) = c ^ m * homogTaylorPoly f m z := by
  rw [homogTaylorPoly_def, homogTaylorPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hm : ∑ j, α j = m := Finset.Nat.mem_antidiagonalTuple.mp hα
  have hprod : (∏ j : Fin n, (c • z) j ^ α j) = c ^ m * ∏ j : Fin n, z j ^ α j := by
    calc
      (∏ j : Fin n, (c • z) j ^ α j)
          = ∏ j : Fin n, (c ^ α j * z j ^ α j) :=
            Finset.prod_congr rfl fun j _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
      _ = (∏ j : Fin n, c ^ α j) * ∏ j : Fin n, z j ^ α j := Finset.prod_mul_distrib
      _ = c ^ (∑ j, α j) * ∏ j : Fin n, z j ^ α j := by rw [Finset.prod_pow_eq_pow_sum]
      _ = c ^ m * ∏ j : Fin n, z j ^ α j := by rw [hm]
  rw [hprod]; ring

/-- Every `homogTaylorPoly f m` is entire (`Differentiable ℂ`). -/
theorem differentiable_homogTaylorPoly {n : ℕ} (f : (Fin n → ℂ) → ℂ) (m : ℕ) :
    Differentiable ℂ (homogTaylorPoly f m) := by
  classical
  rw [funext fun z ↦ homogTaylorPoly_def f m z]
  suffices ∀ s : Finset (Fin n → ℕ),
      Differentiable ℂ (fun z : Fin n → ℂ ↦
        ∑ α ∈ s, holomorphicTaylorCoeff f 0 α * ∏ j, z j ^ α j) from
    this (Finset.Nat.antidiagonalTuple n m)
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert α s hα ih =>
    simp only [Finset.sum_insert hα]
    have hmon : Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ j, z j ^ α j) := by
      suffices ∀ t : Finset (Fin n), Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ j ∈ t, z j ^ α j) from
        this Finset.univ
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert j t hj iht =>
        simp only [Finset.prod_insert hj]; exact ((differentiable_apply j).pow (α j)).fun_mul iht
    exact (hmon.const_mul (holomorphicTaylorCoeff f 0 α)).fun_add ih

/-- `homogTaylorPoly f m` is represented globally by an `m`-homogeneous `MvPolynomial (Fin n) ℂ`. -/
theorem homogTaylorPoly_eq_mvPolynomial_eval {n : ℕ} (f : (Fin n → ℂ) → ℂ) (m : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m ∧
      ∀ z : Fin n → ℂ, homogTaylorPoly f m z = MvPolynomial.eval z P := by
  classical
  let term (α : Fin n → ℕ) : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (holomorphicTaylorCoeff f 0 α)
  let P : MvPolynomial (Fin n) ℂ := ∑ α ∈ Finset.Nat.antidiagonalTuple n m, term α
  refine ⟨P, ?_, fun z ↦ ?_⟩
  · have hsum_hom : ∀ s : Finset (Fin n → ℕ),
        (∀ α ∈ s, (term α).IsHomogeneous m) → (∑ α ∈ s, term α).IsHomogeneous m := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; exact MvPolynomial.isHomogeneous_zero _ _ m
      | insert α s hα ih =>
        intro hs; rw [Finset.sum_insert hα]
        exact (hs α (Finset.mem_insert_self α s)).add
          (ih fun β hβ ↦ hs β (Finset.mem_insert_of_mem hβ))
    refine hsum_hom _ fun α hα ↦
      MvPolynomial.isHomogeneous_monomial (holomorphicTaylorCoeff f 0 α) ?_
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)]
    · exact Finset.Nat.mem_antidiagonalTuple.mp hα
    · exact fun _ _ h ↦ Finsupp.notMem_support_iff.mp h
  · rw [homogTaylorPoly_def]
    simp only [P, term, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    rw [Finsupp.prod]
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have h0 : α j = 0 := by simpa using Finsupp.notMem_support_iff.mp hj
    simp [h0]

/-- Homogeneous degree-grouped Taylor expansion on any open complete Reinhardt set `Ω`. -/
theorem hasSum_homogTaylorPoly_of_isCompleteReinhardt {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {Ω : Set (Fin n → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_comp : IsCompleteReinhardt Ω)
    (hf : DifferentiableOn ℂ f Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    HasSum (fun m : ℕ ↦ homogTaylorPoly f m z) (f z) := by
  have hsum := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt hΩ_open hΩ_comp hf hz
  have hpart : ∀ m : ℕ,
      (∑ α ∈ Finset.Nat.antidiagonalTuple n m,
        (∏ j, z j ^ α j) • holomorphicTaylorCoeff f 0 α) = homogTaylorPoly f m z := fun m ↦ by
    rw [homogTaylorPoly_def]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [smul_eq_mul, mul_comm]
  simp_rw [← hpart]
  let e : (Σ m : ℕ, {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n m}) ≃ (Fin n → ℕ) :=
    { toFun := fun ⟨_, α, _⟩ ↦ α
      invFun := fun α ↦ ⟨∑ j, α j, α, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩
      left_inv := fun ⟨m, α, hα⟩ ↦ by
        have hm := Finset.Nat.mem_antidiagonalTuple.mp hα; subst hm; rfl
      right_inv := fun _ ↦ rfl }
  have hsum_sigma : HasSum
      (fun p : Σ m : ℕ, {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n m} ↦
        (∏ j, z j ^ p.2.val j) • holomorphicTaylorCoeff f 0 p.2.val) (f z) :=
    (e.hasSum_iff).mpr hsum
  refine hsum_sigma.sigma fun m : ℕ ↦ ?_
  have hf := hasSum_fintype (fun α : {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n m} ↦
    (∏ j, z j ^ α.val j) • holomorphicTaylorCoeff f 0 α.val)
  rwa [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple n m)
    (fun α ↦ (∏ j, z j ^ α j) • holomorphicTaylorCoeff f 0 α)] at hf

end HomogTaylor

/-! ### Multivariate Carathéodory Slice Estimate -/

section CaratheodorySlice

private lemma taylor_coeff_eq_of_hasSum_on_ball {F : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * w ^ n) (F w)) (n : ℕ) :
    iteratedDeriv n F 0 / (n.factorial : ℂ) = a n := by
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num) ?_
    refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable_norm ?_
    have hw : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    convert (hsum _ hw).summable.norm using 1
    ext k; simp
  have hev : F =ᶠ[𝓝 (0 : ℂ)] FormalMultilinearSeries.ofScalarsSum (E := ℂ) a :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun w hw ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hsum w hw).tsum_eq.symm
  rw [hev.iteratedDeriv_eq, FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a hrad n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma exists_radius_gt_one_smul_mem {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_comp : IsCompleteReinhardt Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ ζ ∈ ball (0 : ℂ) ρ, ζ • z ∈ Ω := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ_open z hz
  let M : ℝ := (∑ j : Fin n, ‖z j‖) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := div_pos hε (mul_pos zero_lt_two hM_pos)
  let ρ : ℝ := 1 + δ
  have hρ_gt : 1 < ρ := lt_add_of_pos_right 1 hδ_pos
  have hw_mem : (ρ : ℂ) • z ∈ Ω := by
    refine hball ((ball_pi z hε).symm ▸ fun j _ ↦ ?_)
    rw [mem_ball, dist_eq_norm]
    have hnorm_j : ‖z j‖ ≤ M := by
      have hle : ‖z j‖ ≤ ∑ i : Fin n, ‖z i‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      dsimp [M]; linarith
    have hsub : ((ρ : ℂ) • z) j - z j = ((δ : ℝ) : ℂ) * z j := by
      simp only [Pi.smul_apply, smul_eq_mul, ρ, ofReal_add, ofReal_one]; ring
    rw [hsub, norm_mul, norm_real, Real.norm_of_nonneg hδ_pos.le]
    calc
      δ * ‖z j‖ ≤ δ * M := mul_le_mul_of_nonneg_left hnorm_j hδ_pos.le
      _ = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
      _ < ε := half_lt_self hε
  refine ⟨ρ, hρ_gt, fun ζ hζ ↦ isCompleteReinhardt_iff.mp hΩ_comp hw_mem fun j ↦ ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (zero_lt_one.trans hρ_gt).le]
  exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hζ).le (norm_nonneg _)

/-- **Multivariate Carathéodory slice estimate.** For an open complete Reinhardt set `Ω`, every
`f ∈ caratheodoryClass Ω`, every `z ∈ Ω`, and every `1 ≤ m`, the `m`-homogeneous Taylor polynomial
satisfies `‖homogTaylorPoly f m z‖ < 2`. -/
theorem norm_homogTaylorPoly_lt_two {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_comp : IsCompleteReinhardt Ω) {f : (Fin n → ℂ) → ℂ}
    (hf : f ∈ caratheodoryClass Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) {m : ℕ} (hm : 1 ≤ m) :
    ‖homogTaylorPoly f m z‖ < 2 := by
  rw [mem_caratheodoryClass_iff] at hf
  obtain ⟨ρ, hρ_gt, hball⟩ := exists_radius_gt_one_smul_mem hΩ_open hΩ_comp hz
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt
  let g : ℂ → ℂ := fun ζ ↦ f (((ρ : ℂ) * ζ) • z)
  have hmaps : MapsTo (fun ζ : ℂ ↦ ((ρ : ℂ) * ζ) • z) (ball 0 1) Ω := fun ζ hζ ↦ by
    refine hball _ (mem_ball_zero_iff.mpr ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ_pos.le]
    simpa [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hζ) hρ_pos
  have hg_norm : IsNormalizedCaratheodory g := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    refine ⟨⟨hf.1.comp (by fun_prop) hmaps, fun ζ hζ ↦ (hf.2.1 _ (hmaps hζ)).le⟩, ?_⟩
    simp [g, hf.2.2]
  have hg_sum : ∀ ζ ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((ρ : ℂ) ^ k * homogTaylorPoly f k z) * ζ ^ k) (g ζ) := fun ζ hζ ↦ by
    have h1 := hasSum_homogTaylorPoly_of_isCompleteReinhardt hΩ_open hΩ_comp hf.1 (hmaps hζ)
    refine h1.congr_fun fun k ↦ ?_
    rw [homogTaylorPoly_smul]; ring
  have hcoeff : iteratedDeriv m g 0 / (m.factorial : ℂ) = (ρ : ℂ) ^ m * homogTaylorPoly f m z :=
    taylor_coeff_eq_of_hasSum_on_ball hg_sum m
  have hle : ‖(ρ : ℂ) ^ m * homogTaylorPoly f m z‖ ≤ 2 := by
    rw [← hcoeff]; exact hg_norm.norm_iteratedDeriv_zero_div_factorial_le hm
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ_pos.le] at hle
  have hρm_gt : 1 < ρ ^ m := one_lt_pow₀ hρ_gt (Nat.one_le_iff_ne_zero.mp hm)
  nlinarith [norm_nonneg (homogTaylorPoly f m z)]

/-- For an open complete Reinhardt set `Ω`, `f ∈ caratheodoryClass Ω`, and `1 ≤ m`, the scaled
$m$-homogeneous Taylor polynomial `z ↦ 1 + (1 / 2 : ℂ) * homogTaylorPoly f m z` belongs to
`homogCaratheodoryClass Ω m`. -/
theorem one_add_half_homogTaylorPoly_mem_homogCaratheodoryClass {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_comp : IsCompleteReinhardt Ω) {f : (Fin n → ℂ) → ℂ}
    (hf : f ∈ caratheodoryClass Ω) {m : ℕ} (hm : 1 ≤ m) :
    (fun z ↦ 1 + (1 / 2 : ℂ) * homogTaylorPoly f m z) ∈ homogCaratheodoryClass Ω m := by
  obtain ⟨P, hP_hom, hP_eval⟩ := homogTaylorPoly_eq_mvPolynomial_eval f m
  rw [mem_homogCaratheodoryClass_iff, mem_caratheodoryClass_iff]
  have hsmul_hom : ((1 / 2 : ℂ) • P).IsHomogeneous m := by
    intro d hd
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hd
    exact hP_hom hd.2
  refine ⟨⟨((differentiable_homogTaylorPoly f m).const_mul (1 / 2 : ℂ)).const_add 1
      |>.differentiableOn, fun z hz ↦ ?_, ?_⟩,
    (1 / 2 : ℂ) • P, hsmul_hom, fun z _ ↦ by
      simp [Algebra.smul_def, map_mul, hP_eval]⟩
  · have hlt : ‖homogTaylorPoly f m z‖ < 2 := norm_homogTaylorPoly_lt_two hΩ_open hΩ_comp hf hz hm
    have h1 : -‖(1 / 2 : ℂ) * homogTaylorPoly f m z‖ ≤ ((1 / 2 : ℂ) * homogTaylorPoly f m z).re :=
      neg_le_of_abs_le (abs_re_le_norm _)
    have h2 : ‖(1 / 2 : ℂ) * homogTaylorPoly f m z‖ = (1 / 2 : ℝ) * ‖homogTaylorPoly f m z‖ := by
      rw [norm_mul, norm_div, norm_one, RCLike.norm_ofNat]
    rw [add_re, one_re]; linarith
  · have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
    have h0 : homogTaylorPoly f m (0 : Fin n → ℂ) = 0 := by
      simpa [zero_pow hm0] using homogTaylorPoly_smul f m 0 0
    simp [h0]

end CaratheodorySlice

/-! ### Exact One-Dimensional Bohr Radii on the Unit Disc -/

section OneDimBohr

private lemma iteratedFDeriv_comp_clm_apply_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (L : E →L[ℂ] ℂ)
    (v : E) :
    ∀ (k : ℕ) (x : E), L x ∈ ball (0 : ℂ) 1 →
      iteratedFDeriv ℂ k (g ∘ L) x (fun _ ↦ v) = (L v) ^ k * iteratedDeriv k g (L x)
  | 0, x, _ => by simp
  | k + 1, x, hx => by
    rw [iteratedFDeriv_succ_apply_left]
    have hana : AnalyticAt ℂ g (L x) := hg.analyticAt (isOpen_ball.mem_nhds hx)
    have hdiff_iter : DifferentiableAt ℂ (iteratedFDeriv ℂ k (g ∘ L)) x :=
      ((hana.comp (L.analyticAt x)).contDiffAt (n := k + 1)).differentiableAt_iteratedFDeriv
        (Nat.cast_lt.2 k.lt_succ_self)
    let ev : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) ℂ →L[ℂ] ℂ :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ E) ℂ (fun _ ↦ v)
    have hev_fderiv :
        ((fderiv ℂ (iteratedFDeriv ℂ k (g ∘ L)) x) v) (Fin.tail fun _ : Fin (k + 1) ↦ v) =
          fderiv ℂ (fun y : E ↦ iteratedFDeriv ℂ k (g ∘ L) y (fun _ ↦ v)) x v := by
      have hfd := (ev.hasFDerivAt.comp x hdiff_iter.hasFDerivAt).fderiv
      exact (congrArg (fun φ : E →L[ℂ] ℂ ↦ φ v) hfd).symm
    have hev : (fun y : E ↦ iteratedFDeriv ℂ k (g ∘ L) y (fun _ ↦ v)) =ᶠ[𝓝 x]
        fun y : E ↦ (L v) ^ k * iteratedDeriv k g (L y) := by
      filter_upwards [(L.continuous.isOpen_preimage _ isOpen_ball).mem_nhds hx] with y hy
      exact iteratedFDeriv_comp_clm_apply_const hg L v k y hy
    rw [hev_fderiv, hev.fderiv_eq]
    have hdiff_g : DifferentiableAt ℂ (iteratedDeriv k g) (L x) := by
      let ev1 : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ℂ) ℂ →L[ℂ] ℂ :=
        ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ ℂ) ℂ (fun _ ↦ 1)
      have heq1 : iteratedDeriv k g = fun y ↦ ev1 (iteratedFDeriv ℂ k g y) :=
        funext fun _ ↦ iteratedDeriv_eq_iteratedFDeriv
      rw [heq1]
      exact ev1.differentiableAt.comp (L x)
        (((hana.contDiffAt (n := k + 1)).differentiableAt_iteratedFDeriv
          (Nat.cast_lt.2 k.lt_succ_self)))
    have hcomp : HasFDerivAt (fun y : E ↦ (L v) ^ k * iteratedDeriv k g (L y))
        (((L v) ^ k * deriv (iteratedDeriv k g) (L x)) • L) x := by
      simpa [Function.comp_def, smul_eq_mul, mul_smul] using
        (hdiff_g.hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt).const_mul ((L v) ^ k)
    rw [hcomp.fderiv]
    simp only [smul_apply, smul_eq_mul, congrFun iteratedDeriv_succ' (L x),
      ← congrFun iteratedDeriv_succ (L x)]
    rw [pow_succ]; ring

private lemma holomorphicTaylorCoeff_fin_one_eq_iteratedDeriv {f : (Fin 1 → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (lpUnitBall ⊤ 1)) (m : ℕ) :
    holomorphicTaylorCoeff f 0 (fun _ ↦ m) =
      iteratedDeriv m (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) 0 / (m.factorial : ℂ) := by
  have haux (k : ℕ) (hk : (∑ j : Fin 1, (fun _ : Fin 1 ↦ m) j) = k) :
      holomorphicTaylorCoeff f 0 (fun _ ↦ m) =
        iteratedDeriv k (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) 0 / (k.factorial : ℂ) := by
    rw [holomorphicTaylorCoeff_def]
    subst hk
    have hfilt : Finset.univ.filter (fun a : Fin (∑ j : Fin 1, (fun _ : Fin 1 ↦ m) j) → Fin 1 ↦
        ∀ j : Fin 1,
          Fintype.card {i : Fin (∑ j : Fin 1, (fun _ : Fin 1 ↦ m) j) // a i = j} =
            (fun _ : Fin 1 ↦ m) j) = Finset.univ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun _ ↦ trivial, fun _ j ↦ ?_⟩
      rw [Fin.eq_zero j]
      have hcard_eq : Fintype.card {i : Fin (∑ j : Fin 1, (fun _ : Fin 1 ↦ m) j) // a i = 0} =
          Fintype.card (Fin (∑ i : Fin 1, m)) :=
        Fintype.card_congr
          { toFun := fun i ↦ i.val
            invFun := fun i ↦ ⟨i, Fin.eq_zero (a i)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      simpa using hcard_eq
    rw [hfilt, Finset.sum_eq_single (fun _ ↦ 0)]
    · have ha : (fun _ : Fin (∑ j : Fin 1, (fun _ : Fin 1 ↦ m) j) ↦
          (Pi.single (0 : Fin 1) (1 : ℂ) : Fin 1 → ℂ)) =
          fun _ ↦ (1 : Fin 1 → ℂ) := funext fun _ ↦ by
        ext j; rw [Fin.eq_zero j]; simp
      rw [ha]
      let L : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 1)
      have hmaps : MapsTo (fun ζ : ℂ ↦ (fun _ : Fin 1 ↦ ζ)) (ball 0 1) (lpUnitBall ⊤ 1) := by
        intro ζ hζ; rw [lpUnitBall_top_eq_pi_ball]; intro _ _; exact hζ
      have hg_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) (ball 0 1) :=
        hf.comp (by fun_prop) hmaps
      have hfL : f = (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) ∘ L := by
        ext z; dsimp only [Function.comp_apply, L, ContinuousLinearMap.proj_apply]
        congr 1; ext j; rw [Fin.eq_zero j]
      rw [hfL, iteratedFDeriv_comp_clm_apply_const hg_diff L (1 : Fin 1 → ℂ) _ 0
        (by simp [L])]
      simp [L, div_eq_inv_mul]
    · intro a _ ha; exact absurd (Subsingleton.elim a _) ha
    · intro h; exact absurd (Finset.mem_univ _) h
  exact haux m (by simp)

/-- Carathéodory coefficient bound `‖c_m(f)‖ ≤ 2` (`1 ≤ m`) for
`f ∈ caratheodoryClass (lpUnitBall ⊤ 1)`. -/
theorem norm_holomorphicTaylorCoeff_fin_one_le {f : (Fin 1 → ℂ) → ℂ}
    (hf : f ∈ caratheodoryClass (lpUnitBall ⊤ 1)) {m : ℕ} (hm : 1 ≤ m) :
    ‖holomorphicTaylorCoeff f 0 (fun _ ↦ m)‖ ≤ 2 := by
  rw [mem_caratheodoryClass_iff] at hf
  let g : ℂ → ℂ := fun ζ ↦ f (fun _ ↦ ζ)
  have hmaps : MapsTo (fun ζ : ℂ ↦ (fun _ : Fin 1 ↦ ζ)) (ball 0 1) (lpUnitBall ⊤ 1) := by
    intro ζ hζ; rw [lpUnitBall_top_eq_pi_ball]; intro _ _; exact hζ
  have hg : IsNormalizedCaratheodory g := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    exact ⟨⟨hf.1.comp (by fun_prop) hmaps, fun ζ hζ ↦ (hf.2.1 _ (hmaps hζ)).le⟩, hf.2.2⟩
  rw [holomorphicTaylorCoeff_fin_one_eq_iteratedDeriv hf.1]
  exact hg.norm_iteratedDeriv_zero_div_factorial_le hm

private lemma antdiagonalTuple_fin_one (m : ℕ) :
    Finset.Nat.antidiagonalTuple 1 m = {fun _ : Fin 1 ↦ m} := by
  ext α
  simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton, Fin.sum_univ_one]
  exact ⟨fun h ↦ funext fun j ↦ Fin.eq_zero j ▸ h, fun h ↦ by simp [h]⟩

private lemma hasSum_ofReal_two_pow_rpow_geom {p r : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m : ℕ ↦ ENNReal.ofReal ((2 * r ^ (m + 1)) ^ p))
      (ENNReal.ofReal (2 ^ p * (r ^ p / (1 - r ^ p)))) := by
  have hrp0 : 0 ≤ r ^ p := Real.rpow_nonneg hr0 p
  have hrp1 : r ^ p < 1 := Real.rpow_lt_one hr0 hr1 hp
  have hgeom : HasSum (fun m : ℕ ↦ 2 ^ p * r ^ p * (r ^ p) ^ m)
      ((2 ^ p * r ^ p) / (1 - r ^ p)) :=
    (hasSum_geometric_of_lt_one hrp0 hrp1).mul_left (2 ^ p * r ^ p)
  have hterm : ∀ m : ℕ, (2 * r ^ (m + 1)) ^ p = 2 ^ p * r ^ p * (r ^ p) ^ m := fun m ↦ by
    rw [Real.mul_rpow (by norm_num) (pow_nonneg hr0 _), ← Real.rpow_natCast r (m + 1),
      ← Real.rpow_mul hr0, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Real.rpow_add_of_nonneg hr0 (mul_nonneg (Nat.cast_nonneg m) hp.le) hp.le,
      mul_comm (m : ℝ) p, Real.rpow_mul hr0, Real.rpow_natCast]
    ring
  have hts : (∑' m : ℕ, ENNReal.ofReal (2 ^ p * r ^ p * (r ^ p) ^ m)) =
      ENNReal.ofReal (2 ^ p * (r ^ p / (1 - r ^ p))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hgeom.summable, hgeom.tsum_eq]
    congr 1; ring
  simp_rw [hterm]
  rw [← hts]
  exact CompleteLattice.summable.hasSum

/-- Exact one-dimensional $p$-powered Bohr radius on `lpUnitBall ⊤ 1`:
`H¹_p(𝔻) = ((2^p - 1) / (2^{p+1} - 1))^{1/p}` for every `0 < p`. -/
theorem poweredBohrRadius_lpUnitBall_top_one {p : ℝ} (hp : 0 < p) :
    poweredBohrRadius p (lpUnitBall ⊤ 1) =
      ENNReal.ofReal (((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)) := by
  have h2p_gt : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have h2p1_gt : (2 : ℝ) ^ p < (2 : ℝ) ^ (p + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_one p)
  have hnum_pos : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr h2p_gt
  have hden_pos : 0 < (2 : ℝ) ^ (p + 1) - 1 := by linarith
  have hfrac_pos : 0 < ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1) := div_pos hnum_pos hden_pos
  have hfrac_lt : ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1) < 1 :=
    (div_lt_one hden_pos).mpr (by linarith)
  set rStar : ℝ := (((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1)) ^ (1 / p)
  have hrStar_pos : 0 < rStar := Real.rpow_pos_of_pos hfrac_pos _
  have hrStar_lt : rStar < 1 := Real.rpow_lt_one hfrac_pos.le hfrac_lt (one_div_pos.mpr hp)
  have hrStar_pow : rStar ^ p = ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1) := by
    dsimp [rStar]; rw [← Real.rpow_mul hfrac_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have h2p1_eq : (2 : ℝ) ^ (p + 1) = 2 * (2 : ℝ) ^ p := by
    rw [Real.rpow_add two_pos, Real.rpow_one]; ring
  rw [poweredBohrRadius_def]; apply le_antisymm
  · refine sSup_le ?_; rintro _ ⟨ρ, hρ0, rfl, hadm⟩
    by_contra! hgt
    have hρ_pos : 0 < ρ := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hrStar_pos).trans hgt)
    have hρ_gt : rStar < ρ := (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp hgt
    let t : ℝ := (rStar + min ρ 1) / 2
    have hmin_gt : rStar < min ρ 1 := lt_min hρ_gt hrStar_lt
    have ht_gt : rStar < t := by dsimp [t]; linarith
    have ht_lt_min : t < min ρ 1 := by dsimp [t]; linarith
    have ht_pos : 0 < t := hrStar_pos.trans ht_gt
    have ht_lt_ρ : t < ρ := ht_lt_min.trans_le (min_le_left _ _)
    have ht_lt_one : t < 1 := ht_lt_min.trans_le (min_le_right _ _)
    let f₀ : (Fin 1 → ℂ) → ℂ := fun z ↦ cayleyCaratheodoryKernel (z 0)
    have hf₀_mem : f₀ ∈ caratheodoryClass (lpUnitBall ⊤ 1) := by
      rw [mem_caratheodoryClass_iff]
      refine ⟨?_, fun z hz ↦ ?_, cayleyCaratheodoryKernel_zero⟩
      · have hdiff : DifferentiableOn ℂ cayleyCaratheodoryKernel (ball 0 1) :=
          (isCaratheodoryOnDisc_iff.mp
            (isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_cayleyCaratheodoryKernel).1).1
        exact hdiff.comp (differentiable_apply 0).differentiableOn fun z hz ↦ by
          rw [lpUnitBall_top_eq_pi_ball] at hz; exact hz 0 trivial
      · have hz0 : z 0 ∈ ball (0 : ℂ) 1 := by
          rw [lpUnitBall_top_eq_pi_ball] at hz; exact hz 0 trivial
        exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz0
    let z₀ : Fin 1 → ℂ := fun _ ↦ (t : ℂ)
    have hz₀_mem : z₀ ∈ (ρ : ℂ) • lpUnitBall ⊤ 1 := by
      refine ⟨fun _ ↦ ((t / ρ : ℝ) : ℂ), ?_, ?_⟩
      · rw [lpUnitBall_top_eq_pi_ball]; intro _ _
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (div_nonneg ht_pos.le hρ0),
          div_lt_one hρ_pos]
        exact ht_lt_ρ
      · ext j; simp only [z₀, Pi.smul_apply, smul_eq_mul, ← ofReal_mul]
        congr 1; field_simp [hρ_pos.ne']
    have hsum_le := (poweredBohrSum_le_one_iff hp f₀ (fun j ↦ ‖z₀ j‖)).mp
      (hadm f₀ hf₀_mem z₀ hz₀_mem)
    have hf₀0 : f₀ 0 = 1 := cayleyCaratheodoryKernel_zero
    simp only [holomorphicTaylorCoeff_zero, hf₀0, norm_one, ENNReal.ofReal_one,
      ENNReal.one_rpow, antdiagonalTuple_fin_one, Finset.sum_singleton, Fin.prod_univ_one, z₀,
      norm_real, Real.norm_of_nonneg ht_pos.le, abs_of_pos ht_pos] at hsum_le
    have hcoeff_f₀ (m : ℕ) :
        ‖holomorphicTaylorCoeff f₀ 0 (fun _ ↦ m + 1)‖ = 2 := by
      rw [holomorphicTaylorCoeff_fin_one_eq_iteratedDeriv (mem_caratheodoryClass_iff.mp hf₀_mem).1]
      exact norm_iteratedDeriv_cayleyCaratheodoryKernel_zero_div_factorial (Nat.succ_pos m)
    have hterm_eq (m : ℕ) :
        (ENNReal.ofReal (‖holomorphicTaylorCoeff f₀ 0 (fun _ ↦ m + 1)‖ * t ^ (m + 1))) ^ p =
          ENNReal.ofReal ((2 * t ^ (m + 1)) ^ p) := by
      rw [hcoeff_f₀, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg zero_le_two (pow_nonneg ht_pos.le _))
        hp.le]
    simp_rw [hterm_eq] at hsum_le
    have htp_gt : rStar ^ p < t ^ p := Real.rpow_lt_rpow hrStar_pos.le ht_gt hp
    have htp_lt : t ^ p < 1 := Real.rpow_lt_one ht_pos.le ht_lt_one hp
    rw [(hasSum_ofReal_two_pow_rpow_geom hp ht_pos.le ht_lt_one).tsum_eq,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg (by positivity)
        (div_nonneg (by positivity) (sub_nonneg.mpr htp_lt.le))),
      ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum_le
    have h1 : 2 ^ p * (t ^ p / (1 - t ^ p)) ≤ 2 ^ p - 1 := by linarith
    have h2 : 2 ^ p * t ^ p ≤ (2 ^ p - 1) * (1 - t ^ p) :=
      (div_le_iff₀ (sub_pos.mpr htp_lt)).mp (by rw [mul_div_assoc]; exact h1)
    have h3 : t ^ p * (2 ^ (p + 1) - 1) ≤ 2 ^ p - 1 := by
      rw [h2p1_eq]; ring_nf at h2 ⊢; linarith
    have h4 : t ^ p ≤ rStar ^ p := by rw [hrStar_pow]; exact (le_div_iff₀ hden_pos).mpr h3
    linarith
  · refine le_sSup ⟨rStar, hrStar_pos.le, rfl, fun f hf z hz ↦ ?_⟩
    rw [poweredBohrSum_le_one_iff hp]
    obtain ⟨w, hw, rfl⟩ := hz
    have hw0 : ‖w 0‖ < 1 := by
      rw [lpUnitBall_top_eq_pi_ball] at hw; exact mem_ball_zero_iff.mp (hw 0 trivial)
    have hz0_lt : ‖((rStar : ℂ) • w) 0‖ < rStar := by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_of_nonneg hrStar_pos.le]
      simpa [mul_one] using mul_lt_mul_of_pos_left hw0 hrStar_pos
    have hf0 : f 0 = 1 := (mem_caratheodoryClass_iff.mp hf).2.2
    simp only [holomorphicTaylorCoeff_zero, hf0, norm_one, ENNReal.ofReal_one,
      ENNReal.one_rpow, antdiagonalTuple_fin_one, Finset.sum_singleton, Fin.prod_univ_one,
      abs_norm]
    have hterm_le (m : ℕ) :
        (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 (fun _ ↦ m + 1)‖ *
          ‖((rStar : ℂ) • w) 0‖ ^ (m + 1))) ^ p ≤
          ENNReal.ofReal ((2 * rStar ^ (m + 1)) ^ p) := by
      have hnonneg_m : 0 ≤ ‖holomorphicTaylorCoeff f 0 (fun _ ↦ m + 1)‖ *
          ‖((rStar : ℂ) • w) 0‖ ^ (m + 1) :=
        mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      rw [ENNReal.ofReal_rpow_of_nonneg hnonneg_m hp.le]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hnonneg_m ?_ hp.le)
      exact mul_le_mul (norm_holomorphicTaylorCoeff_fin_one_le hf (Nat.succ_pos m))
        (pow_le_pow_left₀ (norm_nonneg _) hz0_lt.le _) (pow_nonneg (norm_nonneg _) _) zero_le_two
    have hsum_bound :
        (∑' m : ℕ, (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 (fun _ ↦ m + 1)‖ *
          ‖((rStar : ℂ) • w) 0‖ ^ (m + 1))) ^ p) ≤
          ENNReal.ofReal (2 ^ p * (rStar ^ p / (1 - rStar ^ p))) :=
      (tsum_le_tsum hterm_le).trans_eq
        (hasSum_ofReal_two_pow_rpow_geom hp hrStar_pos.le hrStar_lt).tsum_eq
    have hval : 1 + 2 ^ p * (rStar ^ p / (1 - rStar ^ p)) = 2 ^ p := by
      rw [hrStar_pow]
      have hne : (2 : ℝ) ^ (p + 1) - 1 ≠ 0 := hden_pos.ne'
      have hsub_eq : (2 : ℝ) ^ (p + 1) - 1 - (2 ^ p - 1) = 2 ^ p := by linarith [h2p1_eq]
      rw [show 1 - ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1) =
        ((2 : ℝ) ^ (p + 1) - 1 - (2 ^ p - 1)) / ((2 : ℝ) ^ (p + 1) - 1) by field_simp [hne],
        hsub_eq]
      field_simp [hne, (by positivity : (2 : ℝ) ^ p ≠ 0)]
      ring
    have hnonneg : 0 ≤ 2 ^ p * (rStar ^ p / (1 - rStar ^ p)) :=
      mul_nonneg (by positivity) (div_nonneg (by positivity) (sub_nonneg.mpr
        (Real.rpow_le_one hrStar_pos.le hrStar_lt.le hp.le)))
    calc
      1 + (∑' m : ℕ, (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 (fun _ ↦ m + 1)‖ *
            ‖((rStar : ℂ) • w) 0‖ ^ (m + 1))) ^ p)
          ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 ^ p * (rStar ^ p / (1 - rStar ^ p))) := by
            rw [ENNReal.ofReal_one]; exact add_le_add_right hsum_bound 1
      _ = ENNReal.ofReal (1 + 2 ^ p * (rStar ^ p / (1 - rStar ^ p))) :=
            (ENNReal.ofReal_add zero_le_one hnonneg).symm
      _ = (2 : ℝ≥0∞) ^ p := by
            rw [hval, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two]

/-- Exact one-dimensional $p$-powered Bohr radius on `lpUnitBall q 1` (`1 ≤ q`, `0 < p`):
`H¹_p(B_{\ell¹_q}) = ((2^p - 1) / (2^{p+1} - 1))^{1/p}`. -/
theorem poweredBohrRadius_lpUnitBall_fin_one {q : ℝ≥0∞} (hq : 1 ≤ q) {p : ℝ} (hp : 0 < p) :
    poweredBohrRadius p (lpUnitBall q 1) =
      ENNReal.ofReal (((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)) := by
  have h1 : lpUnitBall q 1 = lpUnitBall ⊤ 1 := by
    rw [lpUnitBall_fin_one hq, lpUnitBall_fin_one le_top]
  rw [h1]; exact poweredBohrRadius_lpUnitBall_top_one hp

/-- Exact one-dimensional `p = 1` Bohr radius `H¹_1(𝔻) = 1 / 3`. -/
theorem poweredBohrRadius_one_lpUnitBall_top_one :
    poweredBohrRadius 1 (lpUnitBall ⊤ 1) = 1 / 3 := by
  rw [poweredBohrRadius_lpUnitBall_top_one zero_lt_one]
  norm_num [ENNReal.ofReal_div_of_pos]

/-- **Bohr's classical theorem (1914):** `K¹(𝔻) = 1 / 3`. -/
theorem classicalBohrRadius_lpUnitBall_top_one :
    classicalBohrRadius (lpUnitBall ⊤ 1) = 1 / 3 := by
  rw [classicalBohrRadius_def]; apply le_antisymm
  · refine sSup_le ?_; rintro _ ⟨ρ, hρ0, hρ1, rfl, hadm⟩
    by_contra! hgt
    have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    have hρ_pos : 0 < ρ := ENNReal.ofReal_pos.mp
      ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)).trans (h13 ▸ hgt))
    have hρ_gt : (1 / 3 : ℝ) < ρ := by
      rw [h13] at hgt; exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp hgt
    let r : ℝ := (1 / 3 + ρ) / 2
    have hr_gt : (1 / 3 : ℝ) < r := by dsimp [r]; linarith
    have hr_lt_ρ : r < ρ := by dsimp [r]; linarith
    have hr_lt_one : r < 1 := hr_lt_ρ.trans_le hρ1
    let a : ℝ := max (1 / 2) (1 - (3 * r - 1) / 4)
    have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ha_lt : a < 1 := max_lt (by norm_num) (by linarith)
    let f : (Fin 1 → ℂ) → ℂ := fun z ↦ ((a : ℂ) - z 0) / (1 - (a : ℂ) * z 0)
    have hf_diff : DifferentiableOn ℂ f (lpUnitBall ⊤ 1) := by
      intro z hz
      have hz0 : ‖z 0‖ < 1 := by
        rw [lpUnitBall_top_eq_pi_ball] at hz; exact mem_ball_zero_iff.mp (hz 0 trivial)
      have hden : 1 - (a : ℂ) * z 0 ≠ 0 := by
        intro h0
        have heq : ‖(a : ℂ) * z 0‖ = 1 := by
          have : (a : ℂ) * z 0 = 1 := sub_eq_zero.mp h0 |>.symm
          rw [this, norm_one]
        rw [norm_mul, norm_real, Real.norm_of_nonneg ha_pos.le] at heq
        nlinarith [norm_nonneg (z 0)]
      exact (by fun_prop (disch := exact hden) : DifferentiableAt ℂ
        (fun w : Fin 1 → ℂ ↦ ((a : ℂ) - w 0) / (1 - (a : ℂ) * w 0)) z).differentiableWithinAt
    have hsup_le : sSup ((fun w ↦ ENNReal.ofReal ‖f w‖) '' lpUnitBall ⊤ 1) ≤ 1 := by
      refine sSup_le ?_; rintro _ ⟨w, hw, rfl⟩
      have hw0 : ‖w 0‖ < 1 := by
        rw [lpUnitBall_top_eq_pi_ball] at hw; exact mem_ball_zero_iff.mp (hw 0 trivial)
      rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
      dsimp [f]; rw [norm_div, div_le_one₀]
      · have hsq : ‖(a : ℂ) - w 0‖ ^ 2 ≤ ‖1 - (a : ℂ) * w 0‖ ^ 2 := by
          have h1 : ‖(a : ℂ) - w 0‖ ^ 2 = a ^ 2 - 2 * a * (w 0).re + normSq (w 0) := by
            rw [← normSq_eq_norm_sq, normSq_sub, normSq_ofReal]
            simp only [mul_re, ofReal_re, ofReal_im, conj_re, conj_im, zero_mul, sub_zero]
            ring
          have h2 : ‖1 - (a : ℂ) * w 0‖ ^ 2 = 1 - 2 * a * (w 0).re + a ^ 2 * normSq (w 0) := by
            rw [← normSq_eq_norm_sq, normSq_sub, normSq_one, normSq_mul, normSq_ofReal]
            simp only [one_mul, map_mul, conj_ofReal, mul_re, ofReal_re, ofReal_im, conj_re,
              conj_im, zero_mul, sub_zero]
            ring
          have hw_sq : normSq (w 0) < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (w 0)]
          have hprod : 0 ≤ (1 - a ^ 2) * (1 - normSq (w 0)) :=
            mul_nonneg (by nlinarith) (by linarith)
          linarith
        nlinarith [norm_nonneg ((a : ℂ) - w 0), norm_nonneg (1 - (a : ℂ) * w 0)]
      · rw [norm_pos_iff, sub_ne_zero]; intro h0
        have : ‖(a : ℂ) * w 0‖ = 1 := by rw [← h0, norm_one]
        rw [norm_mul, norm_real, Real.norm_of_nonneg ha_pos.le] at this
        nlinarith [norm_nonneg (w 0)]
    let z₀ : Fin 1 → ℂ := fun _ ↦ (r : ℂ)
    have hz₀_mem : z₀ ∈ (ρ : ℂ) • lpUnitBall ⊤ 1 := by
      refine ⟨fun _ ↦ ((r / ρ : ℝ) : ℂ), ?_, ?_⟩
      · rw [lpUnitBall_top_eq_pi_ball]; intro _ _
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) hρ0),
          div_lt_one hρ_pos]
        exact hr_lt_ρ
      · ext j; simp only [z₀, Pi.smul_apply, smul_eq_mul, ← ofReal_mul]
        congr 1; field_simp [hρ_pos.ne']
    have hcoeff0 : holomorphicTaylorCoeff f 0 0 = (a : ℂ) := by
      rw [holomorphicTaylorCoeff_zero]; simp [f]
    have hcoeff_succ (k : ℕ) :
        holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1) =
          -((1 - (a : ℂ) ^ 2) * (a : ℂ) ^ k) := by
      have hgeom : ∀ ζ ∈ ball (0 : ℂ) 1,
          HasSum (fun m : ℕ ↦
            (if m = 0 then (a : ℂ) else -((1 - (a : ℂ) ^ 2) * (a : ℂ) ^ (m - 1))) *
              ζ ^ m) (f (fun _ ↦ ζ)) := fun ζ hζ ↦ by
        have haζ : ‖(a : ℂ) * ζ‖ < 1 := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg ha_pos.le]
          nlinarith [mem_ball_zero_iff.mp hζ]
        have hden : 1 - (a : ℂ) * ζ ≠ 0 := by
          intro h0; have : ‖(a : ℂ) * ζ‖ = 1 := by
            have : (a : ℂ) * ζ = 1 := sub_eq_zero.mp h0 |>.symm; rw [this, norm_one]
          linarith
        have hsplit : f (fun _ ↦ ζ) = (a : ℂ) + (-(1 - (a : ℂ) ^ 2) * ζ) * (1 - (a : ℂ) * ζ)⁻¹ := by
          dsimp [f]; field_simp [hden]; ring
        have hgs := (hasSum_geometric_of_norm_lt_one haζ).mul_left (-(1 - (a : ℂ) ^ 2) * ζ)
        have hgs_shift : HasSum (fun m : ℕ ↦
            (if m = 0 then (0 : ℂ) else -((1 - (a : ℂ) ^ 2) * (a : ℂ) ^ (m - 1)) * ζ ^ m))
            ((-(1 - (a : ℂ) ^ 2) * ζ) * (1 - (a : ℂ) * ζ)⁻¹) := by
          suffices HasSum (fun m : ℕ ↦
              (if m = 0 then (0 : ℂ) else -((1 - (a : ℂ) ^ 2) * (a : ℂ) ^ (m - 1)) * ζ ^ m))
              (((-(1 - (a : ℂ) ^ 2) * ζ) * (1 - (a : ℂ) * ζ)⁻¹) +
                ∑ i ∈ Finset.range 1,
                  (if i = 0 then (0 : ℂ) else -((1 - (a : ℂ) ^ 2) * (a : ℂ) ^ (i - 1)) * ζ ^ i)) by
            simpa using this
          rw [← hasSum_nat_add_iff 1]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          refine hgs.congr_fun fun m ↦ ?_; rw [pow_succ, mul_pow]; ring
        have htot := (hasSum_ite_eq (0 : ℕ) (a : ℂ)).add hgs_shift
        rw [← hsplit] at htot
        refine htot.congr_fun fun m ↦ ?_
        rcases m with _ | m <;> simp
      rw [holomorphicTaylorCoeff_fin_one_eq_iteratedDeriv hf_diff,
        taylor_coeff_eq_of_hasSum_on_ball hgeom]
      simp
    have hsum_le := (hadm f hf_diff z₀ hz₀_mem).trans hsup_le
    rw [← sum_add_tsum_compl ({0} : Finset (Fin 1 → ℕ)), Finset.sum_singleton] at hsum_le
    let e : ℕ ≃ ↥({0} : Set (Fin 1 → ℕ))ᶜ :=
      { toFun := fun k ↦ ⟨fun _ ↦ k + 1, fun h0 ↦ by
          have := congr_fun (mem_singleton_iff.mp h0) 0; simp at this⟩
        invFun := fun α ↦ α.val 0 - 1
        left_inv := fun k ↦ by simp
        right_inv := fun ⟨α, hα⟩ ↦ by
          ext j; rw [Fin.eq_zero j]
          have hne : α 0 ≠ 0 := fun h0 ↦
            hα (mem_singleton_iff.mpr (funext fun i ↦ Fin.eq_zero i ▸ h0))
          exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne) }
    rw [Finset.coe_singleton 0, ← e.tsum_eq] at hsum_le
    have hr_pos : 0 < r := (by norm_num : (0 : ℝ) < 1 / 3).trans hr_gt
    simp only [e, Equiv.coe_fn_mk, hcoeff0, norm_real, Real.norm_of_nonneg ha_pos.le,
      Real.norm_of_nonneg hr_pos.le, Fin.prod_univ_one, Pi.zero_apply, pow_zero, mul_one, z₀,
      hcoeff_succ, norm_neg, norm_mul, norm_pow] at hsum_le
    have h1a : ‖1 - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
      have : (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, norm_real, Real.norm_of_nonneg (by nlinarith)]
    simp_rw [h1a] at hsum_le
    have hgeom_r_real : HasSum (fun k : ℕ ↦ ((1 - a ^ 2) * r) * (a * r) ^ k)
        (((1 - a ^ 2) * r) / (1 - a * r)) :=
      (hasSum_geometric_of_lt_one (mul_nonneg ha_pos.le hr_pos.le) (by nlinarith)).mul_left
        ((1 - a ^ 2) * r)
    have hterm_r (k : ℕ) :
        ENNReal.ofReal ((1 - a ^ 2) * a ^ k * r ^ (k + 1)) =
          ENNReal.ofReal (((1 - a ^ 2) * r) * (a * r) ^ k) := by
      congr 1; rw [pow_succ, mul_pow]; ring
    have hsum_tail_eq :
        (∑' k : ℕ, ENNReal.ofReal ((1 - a ^ 2) * a ^ k * r ^ (k + 1))) =
          ∑' k : ℕ, ENNReal.ofReal (((1 - a ^ 2) * r) * (a * r) ^ k) :=
      tsum_congr hterm_r
    rw [hsum_tail_eq] at hsum_le
    have hgeom_nonneg : 0 ≤ ((1 - a ^ 2) * r) / (1 - a * r) :=
      div_nonneg (mul_nonneg (by nlinarith) hr_pos.le) (by nlinarith)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (mul_nonneg (by nlinarith) hr_pos.le)
        (pow_nonneg (mul_nonneg ha_pos.le hr_pos.le) k)) hgeom_r_real.summable,
      hgeom_r_real.tsum_eq, ← ENNReal.ofReal_add ha_pos.le hgeom_nonneg, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at hsum_le
    have hsub_pos : 0 < 1 - a * r := by nlinarith
    have hmul := (div_le_iff₀ hsub_pos).mp (by linarith : ((1 - a ^ 2) * r) / (1 - a * r) ≤ 1 - a)
    have hfac : (1 - a) * (3 * r - 1 - 2 * (1 - a) * r) ≤ 0 := by nlinarith
    have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
    have hbr : 2 * (1 - a) * r ≤ (3 * r - 1) / 2 := by
      have hle : 1 - a ≤ (3 * r - 1) / 4 := by
        have := le_max_right (1 / 2 : ℝ) (1 - (3 * r - 1) / 4)
        linarith
      nlinarith
    nlinarith
  · have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [h13]
    refine le_sSup ⟨1 / 3, by norm_num, by norm_num, rfl, fun f hf z hz ↦ ?_⟩
    set M : ℝ≥0∞ := sSup ((fun w ↦ ENNReal.ofReal ‖f w‖) '' lpUnitBall ⊤ 1)
    rcases eq_or_ne M ⊤ with hM | hM
    · rw [hM]; exact le_top
    · let m : ℝ := M.toReal
      have hm_nonneg : 0 ≤ m := ENNReal.toReal_nonneg
      have hM_eq : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hM).symm
      have hf_bound : ∀ w ∈ lpUnitBall ⊤ 1, ‖f w‖ ≤ m := fun w hw ↦ by
        have hle : ENNReal.ofReal ‖f w‖ ≤ ENNReal.ofReal m := hM_eq ▸ le_sSup ⟨w, hw, rfl⟩
        exact (ENNReal.ofReal_le_ofReal_iff hm_nonneg).mp hle
      have hf0_le : ‖f 0‖ ≤ m := hf_bound 0 (zero_mem_lpUnitBall ENNReal.zero_lt_top 1)
      have hz0_lt : ‖z 0‖ < 1 / 3 := by
        obtain ⟨w, hw, rfl⟩ := hz
        have hw0 : ‖w 0‖ < 1 := by
          rw [lpUnitBall_top_eq_pi_ball] at hw; exact mem_ball_zero_iff.mp (hw 0 trivial)
        dsimp only
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
        linarith
      rcases eq_or_lt_of_le hf0_le with hf0_eq | hf0_lt
      · -- Maximum modulus case: `‖f 0‖ = m`, so `f` is constant on `lpUnitBall ⊤ 1`
        let g : ℂ → ℂ := fun ζ ↦ f (fun _ ↦ ζ)
        have hmaps : MapsTo (fun ζ : ℂ ↦ (fun _ : Fin 1 ↦ ζ)) (ball 0 1) (lpUnitBall ⊤ 1) := by
          intro ζ hζ; rw [lpUnitBall_top_eq_pi_ball]; intro _ _; exact hζ
        have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hf.comp (by fun_prop) hmaps
        have hg_const : EqOn g (fun _ ↦ g 0) (ball 0 1) :=
          Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
            isOpen_ball hg_diff (mem_ball_self one_pos) fun ζ hζ ↦ by
              change ‖f (fun _ ↦ ζ)‖ ≤ ‖f (fun _ ↦ 0)‖
              rw [show (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 from rfl, hf0_eq]
              exact hf_bound _ (hmaps hζ)
        have hcoeff_zero (α : Fin 1 → ℕ) (hα : α ≠ 0) : holomorphicTaylorCoeff f 0 α = 0 := by
          have hk : 1 ≤ α 0 := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
            hα (funext fun j ↦ Fin.eq_zero j ▸ h0)
          have hα_eq : α = fun _ ↦ α 0 := funext fun j ↦ Fin.eq_zero j ▸ rfl
          rw [hα_eq, holomorphicTaylorCoeff_fin_one_eq_iteratedDeriv hf]
          have hiter : iteratedDeriv (α 0) g 0 = iteratedDeriv (α 0) (fun _ : ℂ ↦ g 0) 0 :=
            Filter.EventuallyEq.iteratedDeriv_eq (α 0)
              (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hg_const)
          rw [hiter, iteratedDeriv_const,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp hk), zero_div]
        rw [← sum_add_tsum_compl ({0} : Finset (Fin 1 → ℕ)), Finset.sum_singleton]
        have htsum0 : (∑' α : ↥({0} : Set (Fin 1 → ℕ))ᶜ,
            ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α.val‖ * ∏ j, ‖z j‖ ^ α.val j)) = 0 := by
          refine tsum_eq_zero_iff.mpr fun ⟨α, hα⟩ ↦ ?_
          rw [hcoeff_zero α (by simpa using hα)]; simp
        rw [Finset.coe_singleton 0, htsum0, add_zero, hM_eq]
        simp [holomorphicTaylorCoeff_zero, hf0_eq]
      · -- Strict interior case: `‖f 0‖ < m`
        let ω : ℂ := if f 0 = 0 then 1 else starRingEnd ℂ (f 0) / (‖f 0‖ : ℂ)
        have hω_norm : ‖ω‖ = 1 := by
          by_cases hf0 : f 0 = 0
          · simp [ω, hf0]
          · simp only [ω, hf0, ↓reduceIte, norm_div, RCLike.norm_conj, Complex.norm_real,
              norm_norm, div_self (norm_ne_zero_iff.mpr hf0)]
        have hωf0 : ω * f 0 = (‖f 0‖ : ℂ) := by
          by_cases hf0 : f 0 = 0
          · simp [ω, hf0]
          · simp only [ω, hf0, ↓reduceIte, div_mul_eq_mul_div]
            rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq, ofReal_pow, sq,
              mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf0))]
        have hdiff_m : 0 < m - ‖f 0‖ := sub_pos.mpr hf0_lt
        let g : ℂ → ℂ := fun ζ ↦ (((m : ℂ) - ω * f (fun _ ↦ ζ)) / ((m - ‖f 0‖ : ℝ) : ℂ))
        have hmaps : MapsTo (fun ζ : ℂ ↦ (fun _ : Fin 1 ↦ ζ)) (ball 0 1) (lpUnitBall ⊤ 1) := by
          intro ζ hζ; rw [lpUnitBall_top_eq_pi_ball]; intro _ _; exact hζ
        have hg_norm : IsNormalizedCaratheodory g := by
          rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
          refine ⟨⟨((differentiableOn_const _).sub ((differentiableOn_const _).mul
              (hf.comp (by fun_prop) hmaps))).div_const _, fun ζ hζ ↦ ?_⟩, ?_⟩
          · dsimp [g]; rw [div_ofReal_re]
            have hle : (ω * f (fun _ ↦ ζ)).re ≤ m := by
              calc
                (ω * f (fun _ ↦ ζ)).re ≤ ‖ω * f (fun _ ↦ ζ)‖ := re_le_norm _
                _ = ‖f (fun _ ↦ ζ)‖ := by rw [norm_mul, hω_norm, one_mul]
                _ ≤ m := hf_bound _ (hmaps hζ)
            exact div_nonneg (sub_nonneg.mpr hle) hdiff_m.le
          · change ((m : ℂ) - ω * f 0) / ((m - ‖f 0‖ : ℝ) : ℂ) = 1
            rw [hωf0, ← ofReal_sub, div_self (Complex.ofReal_ne_zero.mpr hdiff_m.ne')]
        have hcoeff_bound (k : ℕ) :
            ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ ≤ 2 * (m - ‖f 0‖) := by
          have hg_iter : iteratedDeriv (k + 1) g 0 =
              (-ω / ((m - ‖f 0‖ : ℝ) : ℂ)) *
                iteratedDeriv (k + 1) (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) 0 := by
            have heq : g = fun ζ : ℂ ↦
                ((m : ℂ) / ((m - ‖f 0‖ : ℝ) : ℂ)) +
                  (-ω / ((m - ‖f 0‖ : ℝ) : ℂ)) * f (fun _ ↦ ζ) := by
              ext ζ; dsimp [g]; ring
            have hconst : iteratedDeriv (k + 1)
                (fun _ : ℂ ↦ ((m : ℂ) / ((m - ‖f 0‖ : ℝ) : ℂ))) 0 = 0 := by
              rw [iteratedDeriv_const,
                ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
            have hdiff_on : DifferentiableOn ℂ (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) (ball 0 1) :=
              hf.comp (by fun_prop) hmaps
            have hcont_f : ContDiffAt ℂ ↑(k + 1) (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) 0 := by
              rw [Nat.cast_add_one]
              exact (hdiff_on.contDiffOn_of_finiteDimensional (n := k + 1) isOpen_ball).contDiffAt
                (isOpen_ball.mem_nhds (mem_ball_self one_pos))
            have hcont_c : ContDiffAt ℂ ↑(k + 1)
                (fun _ : ℂ ↦ ((m : ℂ) / ((m - ‖f 0‖ : ℝ) : ℂ))) 0 := by
              rw [Nat.cast_add_one]
              exact ((differentiable_const _).contDiff_of_finiteDimensional (n := k + 1)).contDiffAt
            have hcont_mul : ContDiffAt ℂ ↑(k + 1)
                (fun ζ : ℂ ↦ (-ω / ((m - ‖f 0‖ : ℝ) : ℂ)) * f (fun _ ↦ ζ)) 0 :=
              (contDiffAt_const (c := (-ω / ((m - ‖f 0‖ : ℝ) : ℂ)))).mul hcont_f
            rw [heq, iteratedDeriv_fun_add hcont_c hcont_mul,
              hconst, zero_add, iteratedDeriv_const_mul (-ω / ((m - ‖f 0‖ : ℝ) : ℂ)) hcont_f]
          have hle := hg_norm.norm_iteratedDeriv_zero_div_factorial_le (Nat.succ_pos k)
          rw [hg_iter, mul_div_assoc, norm_mul, norm_div, norm_neg, hω_norm, norm_real,
            Real.norm_of_nonneg hdiff_m.le, ← holomorphicTaylorCoeff_fin_one_eq_iteratedDeriv hf,
            one_div, inv_mul_eq_div] at hle
          exact (div_le_iff₀ hdiff_m).mp hle
        rw [← sum_add_tsum_compl ({0} : Finset (Fin 1 → ℕ)), Finset.sum_singleton]
        let e : ℕ ≃ ↥({0} : Set (Fin 1 → ℕ))ᶜ :=
          { toFun := fun k ↦ ⟨fun _ ↦ k + 1, fun h0 ↦ by
              have := congr_fun (mem_singleton_iff.mp h0) 0; simp at this⟩
            invFun := fun α ↦ α.val 0 - 1
            left_inv := fun k ↦ by simp
            right_inv := fun ⟨α, hα⟩ ↦ by
              ext j; rw [Fin.eq_zero j]
              have hne : α 0 ≠ 0 := fun h0 ↦
                hα (mem_singleton_iff.mpr (funext fun i ↦ Fin.eq_zero i ▸ h0))
              exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne) }
        rw [Finset.coe_singleton 0, ← e.tsum_eq]
        simp only [e, Equiv.coe_fn_mk, holomorphicTaylorCoeff_zero, Fin.prod_univ_one,
          Pi.zero_apply, pow_zero, mul_one]
        have hterm_le (k : ℕ) :
            ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ * ‖z 0‖ ^ (k + 1)) ≤
              ENNReal.ofReal ((2 * (m - ‖f 0‖) / 3) * (1 / 3 : ℝ) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ * ‖z 0‖ ^ (k + 1)
                ≤ (2 * (m - ‖f 0‖)) * (1 / 3 : ℝ) ^ (k + 1) :=
                  mul_le_mul (hcoeff_bound k) (pow_le_pow_left₀ (norm_nonneg _) hz0_lt.le _)
                    (pow_nonneg (norm_nonneg _) _) (by positivity)
            _ = (2 * (m - ‖f 0‖) / 3) * (1 / 3 : ℝ) ^ k := by rw [pow_succ']; ring
        have hgeom_real : HasSum (fun k : ℕ ↦ (2 * (m - ‖f 0‖) / 3) * (1 / 3 : ℝ) ^ k)
            (m - ‖f 0‖) := by
          have hg := (hasSum_geometric_of_lt_one (by norm_num)
            (by norm_num : (1 / 3 : ℝ) < 1)).mul_left (2 * (m - ‖f 0‖) / 3)
          rwa [show (2 * (m - ‖f 0‖) / 3) * (1 - 1 / 3 : ℝ)⁻¹ = m - ‖f 0‖ by ring] at hg
        have hsum_tail :
            (∑' k : ℕ, ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ *
              ‖z 0‖ ^ (k + 1))) ≤ ENNReal.ofReal (m - ‖f 0‖) :=
          (tsum_le_tsum hterm_le).trans_eq
            ((ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom_real.summable).symm.trans
              (congrArg ENNReal.ofReal hgeom_real.tsum_eq))
        calc
          ENNReal.ofReal ‖f 0‖ +
              (∑' k : ℕ, ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ *
                ‖z 0‖ ^ (k + 1)))
              ≤ ENNReal.ofReal ‖f 0‖ + ENNReal.ofReal (m - ‖f 0‖) :=
                add_le_add_right hsum_tail _
          _ = ENNReal.ofReal (‖f 0‖ + (m - ‖f 0‖)) :=
                (ENNReal.ofReal_add (norm_nonneg _) hdiff_m.le).symm
          _ = M := by rw [add_sub_cancel, hM_eq]

end OneDimBohr

/-! ### Distinguished Polydisc Parseval Bound and Multivariate Evaluation for `p ≥ 2` -/

section PolydiscParseval

private lemma integrableOn_finset_sum_Icc {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℂ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi))) :
    IntegrableOn (fun θ ↦ ∑ i ∈ s, f i θ) (Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Icc {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℂ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi))) :
    (∫ θ in Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), ∑ i ∈ s, f i θ) =
      ∑ i ∈ s, ∫ θ in Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrableOn_finset_sum_Icc s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma torusIntegral_prod_pow_div_pow :
    ∀ {n : ℕ} {R : Fin n → ℝ} (_ : ∀ j, 0 < R j) (α β : Fin n → ℕ),
      (∯ ζ in T(0, R), (∏ j, ζ j ^ α j) / (∏ j, ζ j ^ (β j + 1))) =
        if α = β then (2 * Real.pi * Complex.I : ℂ) ^ n else 0
  | 0, _, _, α, β => by
    have h : α = β := Subsingleton.elim α β
    simp [h, torusIntegral_dim0]
  | n + 1, R, hR, α, β => by
    have hcont : Continuous (fun θ : Fin (n + 1) → ℝ ↦
        (∏ j, torusMap 0 R θ j ^ α j) / (∏ j, torusMap 0 R θ j ^ (β j + 1))) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mp ?_)
      have := TauCeti.norm_torusMap_apply_sub_center (c := 0) θ j (hR j).le
      simp only [Pi.zero_apply, sub_zero] at this
      rw [this]; exact (hR j).ne'
    rw [torusIntegral_succ
      (f := fun ζ : Fin (n + 1) → ℂ ↦ (∏ j, ζ j ^ α j) / (∏ j, ζ j ^ (β j + 1)))
      hcont.integrableOn_Icc]
    have hsplit_inner (z : ℂ) :
        (∯ w in T((0 : Fin (n + 1) → ℂ) ∘ Fin.succ, R ∘ Fin.succ),
          (∏ j, (Fin.cons z w : Fin (n + 1) → ℂ) j ^ α j) /
            (∏ j, (Fin.cons z w : Fin (n + 1) → ℂ) j ^ (β j + 1))) =
          (z ^ α 0 / z ^ (β 0 + 1)) *
            ∯ w in T(0, R ∘ Fin.succ),
              (∏ j, w j ^ (α ∘ Fin.succ) j) / (∏ j, w j ^ ((β ∘ Fin.succ) j + 1)) := by
      have heq_f : (fun w : Fin n → ℂ ↦
          (∏ j, (Fin.cons z w : Fin (n + 1) → ℂ) j ^ α j) /
            (∏ j, (Fin.cons z w : Fin (n + 1) → ℂ) j ^ (β j + 1))) =
          fun w : Fin n → ℂ ↦ (z ^ α 0 / z ^ (β 0 + 1)) •
            ((∏ j, w j ^ (α ∘ Fin.succ) j) / (∏ j, w j ^ ((β ∘ Fin.succ) j + 1))) := by
        ext w
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply,
          smul_eq_mul]
        ring
      rw [heq_f, torusIntegral_smul, smul_eq_mul]; rfl
    have hcongr_c :
        (∮ z in C((0 : Fin (n + 1) → ℂ) 0, R 0),
          ∯ w in T((0 : Fin (n + 1) → ℂ) ∘ Fin.succ, R ∘ Fin.succ),
            (∏ j, (Fin.cons z w : Fin (n + 1) → ℂ) j ^ α j) /
              (∏ j, (Fin.cons z w : Fin (n + 1) → ℂ) j ^ (β j + 1))) =
          (∮ z in C(0, R 0), z ^ α 0 / z ^ (β 0 + 1)) *
            ∯ w in T(0, R ∘ Fin.succ),
              (∏ j, w j ^ (α ∘ Fin.succ) j) / (∏ j, w j ^ ((β ∘ Fin.succ) j + 1)) := by
      dsimp only [circleIntegral]
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [hsplit_inner]
      simp only [Pi.zero_apply, smul_eq_mul]
      ring
    rw [hcongr_c]
    have h1d : (∮ z in C(0, R 0), z ^ α 0 / z ^ (β 0 + 1)) =
        if α 0 = β 0 then 2 * Real.pi * Complex.I else 0 := by
      have heq_z : EqOn (fun z : ℂ ↦ z ^ α 0 / z ^ (β 0 + 1))
          (fun z : ℂ ↦ (z - 0) ^ ((α 0 : ℤ) - (β 0 : ℤ) - 1)) (sphere 0 (R 0)) := by
        intro z hz
        have hzne : z ≠ 0 := by
          rw [mem_sphere_zero_iff_norm] at hz
          exact norm_ne_zero_iff.mp (by rw [hz]; exact (hR 0).ne')
        simp only [sub_zero, zpow_sub₀ hzne, zpow_natCast, zpow_one]
        field_simp [hzne]; ring
      rw [circleIntegral.integral_congr (hR 0).le heq_z]
      by_cases h0 : α 0 = β 0
      · simp only [h0, ↓reduceIte, sub_self, zero_sub, zpow_neg_one]
        have hmem0 : (0 : ℂ) ∈ ball 0 (R 0) := mem_ball_self (hR 0)
        simpa using circleIntegral.integral_sub_inv_of_mem_ball hmem0
      · have hne_m1 : ((α 0 : ℤ) - (β 0 : ℤ) - 1) ≠ -1 := by omega
        simp only [h0, ↓reduceIte]
        exact circleIntegral.integral_sub_zpow_of_ne hne_m1 (0 : ℂ) 0 (R 0)
    rw [h1d, torusIntegral_prod_pow_div_pow (R := R ∘ Fin.succ) (fun j ↦ hR (Fin.succ j))]
    by_cases h0 : α 0 = β 0
    · by_cases hs : α ∘ Fin.succ = β ∘ Fin.succ
      · have hab : α = β := funext fun j ↦ Fin.cases h0 (fun i ↦ congr_fun hs i) j
        simp [hab, pow_succ']
      · have hab : α ≠ β := fun h ↦ hs (congrArg (· ∘ Fin.succ) h)
        simp [h0, hs, hab]
    · have hab : α ≠ β := fun h ↦ h0 (congr_fun h 0)
      simp [h0, hab]

private lemma sum_rpow_le_rpow_sum_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, f i ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  have hS_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hzero : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0.symm
    have hq0 : q ≠ 0 := by linarith
    have hsum0 : ∑ i ∈ s, f i ^ q = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi, Real.zero_rpow hq0]
    rw [hsum0, ← hS0, Real.zero_rpow hq0]
  · have hterm : ∀ i ∈ s, f i ^ q ≤ f i * (∑ j ∈ s, f j) ^ (q - 1) := fun i hi ↦ by
      have hdiv_nonneg : 0 ≤ f i / ∑ j ∈ s, f j := div_nonneg (hf i hi) hS_pos.le
      have hdiv_le : f i / ∑ j ∈ s, f j ≤ 1 :=
        (div_le_one hS_pos).mpr (Finset.single_le_sum hf hi)
      have hrp : (f i / ∑ j ∈ s, f j) ^ q ≤ f i / ∑ j ∈ s, f j :=
        Real.rpow_le_self_of_le_one hdiv_nonneg hdiv_le hq
      rw [Real.div_rpow (hf i hi) hS_pos.le] at hrp
      have hmul := (div_le_div_iff₀ (Real.rpow_pos_of_pos hS_pos q) hS_pos).mp hrp
      calc
        f i ^ q = (f i ^ q * ∑ j ∈ s, f j) / ∑ j ∈ s, f j := by
          rw [mul_div_cancel_right₀ _ hS_pos.ne']
        _ ≤ (f i * (∑ j ∈ s, f j) ^ q) / ∑ j ∈ s, f j :=
          div_le_div_of_nonneg_right hmul hS_pos.le
        _ = f i * ((∑ j ∈ s, f j) ^ q / ∑ j ∈ s, f j) := by ring
        _ = f i * (∑ j ∈ s, f j) ^ (q - 1) := by
          rw [← Real.rpow_sub_one hS_pos.ne']
    calc
      ∑ i ∈ s, f i ^ q ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ (q - 1) := Finset.sum_le_sum hterm
      _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) ^ (q - 1) := (Finset.sum_mul _ _ _).symm
      _ = (∑ i ∈ s, f i) ^ (1 + (q - 1)) := by
          rw [Real.rpow_add hS_pos, Real.rpow_one]
      _ = (∑ i ∈ s, f i) ^ q := by ring_nf

/-- **Distinguished polydisc Parseval bound.** For an open complete Reinhardt set `Ω`,
`f ∈ caratheodoryClass Ω`, `R : Fin n → ℝ` with `∀ j, 0 < R j` and
`∏ j, closedBall 0 (R j) ⊆ Ω`, and `1 ≤ m`,
`∑_{|α|=m} ‖c_α(f)‖² R^{2α} ≤ 4`. -/
theorem sum_norm_sq_holomorphicTaylorCoeff_le_four {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_comp : IsCompleteReinhardt Ω) {f : (Fin n → ℂ) → ℂ}
    (hf : f ∈ caratheodoryClass Ω) {R : Fin n → ℝ} (hR : ∀ j, 0 < R j)
    (hsub : (univ.pi fun j ↦ closedBall (0 : ℂ) (R j)) ⊆ Ω) {m : ℕ} (hm : 1 ≤ m) :
    ∑ α ∈ Finset.Nat.antidiagonalTuple n m,
      ‖holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j, R j ^ (2 * α j) ≤ 4 := by
  let S := Finset.Nat.antidiagonalTuple n m
  let a : (Fin n → ℕ) → ℂ := fun α ↦ holomorphicTaylorCoeff f 0 α
  have htorus_int :
      (∯ ζ in T(0, R), (∏ j, (ζ j)⁻¹) * ((‖homogTaylorPoly f m ζ‖ ^ 2 : ℝ) : ℂ)) =
        (2 * Real.pi * Complex.I : ℂ) ^ n *
          ∑ α ∈ S, (((‖a α‖ ^ 2 * ∏ j, R j ^ (2 * α j) : ℝ)) : ℂ) := by
    have hsplit (θ : Fin n → ℝ) :
        (∏ j, (torusMap 0 R θ j)⁻¹) * ((‖homogTaylorPoly f m (torusMap 0 R θ)‖ ^ 2 : ℝ) : ℂ) =
          ∑ α ∈ S, ∑ β ∈ S,
            (a α * starRingEnd ℂ (a β) * ∏ j, (R j : ℂ) ^ (2 * β j)) *
              ((∏ j, (torusMap 0 R θ j) ^ α j) / (∏ j, (torusMap 0 R θ j) ^ (β j + 1))) := by
      have hconj_j (j : Fin n) :
          starRingEnd ℂ (torusMap 0 R θ j) = (R j : ℂ) ^ 2 * (torusMap 0 R θ j)⁻¹ := by
        have hnorm_j : ‖torusMap 0 R θ j‖ = R j := by
          simpa using TauCeti.norm_torusMap_apply_sub_center (c := 0) θ j (hR j).le
        have hne_j : torusMap 0 R θ j ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_j]; exact (hR j).ne')
        have hmc := Complex.mul_conj (torusMap 0 R θ j)
        rw [normSq_eq_norm_sq, hnorm_j] at hmc
        push_cast at hmc
        field_simp [hne_j]; linear_combination hmc
      have hconj_hom :
          starRingEnd ℂ (homogTaylorPoly f m (torusMap 0 R θ)) =
            ∑ β ∈ S, (starRingEnd ℂ (a β) * ∏ j, (R j : ℂ) ^ (2 * β j)) *
              (∏ j, (torusMap 0 R θ j) ^ β j)⁻¹ := by
        rw [homogTaylorPoly_def, map_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_mul, map_prod]
        simp_rw [map_pow, hconj_j, mul_pow]
        rw [Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
        have hr2 : (∏ j : Fin n, ((R j : ℂ) ^ 2) ^ β j) = ∏ j : Fin n, (R j : ℂ) ^ (2 * β j) :=
          Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]
        rw [hr2, mul_assoc]
        simp_rw [inv_pow]
        rw [Finset.prod_inv_distrib]
      rw [← normSq_eq_norm_sq, ← Complex.mul_conj, hconj_hom, homogTaylorPoly_def,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hdiv_prod :
          (∏ j : Fin n, (torusMap 0 R θ j)⁻¹) *
            ((∏ j : Fin n, (torusMap 0 R θ j) ^ α j) *
              (∏ j : Fin n, (torusMap 0 R θ j) ^ β j)⁻¹) =
            (∏ j : Fin n, (torusMap 0 R θ j) ^ α j) /
              (∏ j : Fin n, (torusMap 0 R θ j) ^ (β j + 1)) := by
        simp only [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [pow_succ', mul_inv]; ring
      calc
        (∏ j, (torusMap 0 R θ j)⁻¹) *
            (a α * (∏ j, torusMap 0 R θ j ^ α j) *
              ((starRingEnd ℂ (a β) * ∏ j, (R j : ℂ) ^ (2 * β j)) *
                (∏ j, torusMap 0 R θ j ^ β j)⁻¹))
            = (a α * starRingEnd ℂ (a β) * ∏ j, (R j : ℂ) ^ (2 * β j)) *
                ((∏ j, (torusMap 0 R θ j)⁻¹) *
                  ((∏ j, torusMap 0 R θ j ^ α j) * (∏ j, torusMap 0 R θ j ^ β j)⁻¹)) := by ring
        _ = (a α * starRingEnd ℂ (a β) * ∏ j, (R j : ℂ) ^ (2 * β j)) *
              ((∏ j, torusMap 0 R θ j ^ α j) / (∏ j, torusMap 0 R θ j ^ (β j + 1))) := by
            rw [hdiv_prod]
    dsimp only [torusIntegral]
    have hterm_cont (α β : Fin n → ℕ) :
        Continuous (fun θ : Fin n → ℝ ↦
          (∏ j, (R j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) * Complex.I) •
            ((∏ j, torusMap 0 R θ j ^ α j) / (∏ j, torusMap 0 R θ j ^ (β j + 1)))) := by
      have hjac : Continuous (fun θ : Fin n → ℝ ↦
          ∏ j, (R j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) * Complex.I) := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact Continuous.mul (by fun_prop) ih
      refine hjac.smul (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_)
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mp ?_)
      have := TauCeti.norm_torusMap_apply_sub_center (c := 0) θ j (hR j).le
      simp only [Pi.zero_apply, sub_zero] at this
      rw [this]; exact (hR j).ne'
    have hcongr :
        (∫ θ in Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi),
          (∏ j, (R j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) * Complex.I) •
            ((∏ j, (torusMap 0 R θ j)⁻¹) *
              ((‖homogTaylorPoly f m (torusMap 0 R θ)‖ ^ 2 : ℝ) : ℂ))) =
          ∑ α ∈ S, ∑ β ∈ S,
            (a α * starRingEnd ℂ (a β) * ∏ j, (R j : ℂ) ^ (2 * β j)) *
              ∯ ζ in T(0, R), (∏ j, ζ j ^ α j) / (∏ j, ζ j ^ (β j + 1)) := by
      have hfun : (fun θ : Fin n → ℝ ↦
          (∏ j, (R j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) * Complex.I) •
            ((∏ j, (torusMap 0 R θ j)⁻¹) *
              ((‖homogTaylorPoly f m (torusMap 0 R θ)‖ ^ 2 : ℝ) : ℂ))) =
          fun θ ↦ ∑ α ∈ S, ∑ β ∈ S,
            (a α * starRingEnd ℂ (a β) * ∏ j, (R j : ℂ) ^ (2 * β j)) *
              ((∏ j, (R j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) * Complex.I) •
                ((∏ j, torusMap 0 R θ j ^ α j) / (∏ j, torusMap 0 R θ j ^ (β j + 1)))) := by
        ext θ; rw [hsplit, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        simp only [smul_eq_mul]; ring
      rw [hfun, integral_finset_sum_Icc]
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [integral_finset_sum_Icc]
        · refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [integral_const_mul]; rfl
        · intro β _
          exact (continuous_const.mul (hterm_cont α β)).integrableOn_Icc
      · intro α _
        exact integrableOn_finset_sum_Icc _ _ fun β _ ↦
          (continuous_const.mul (hterm_cont α β)).integrableOn_Icc
    rw [hcongr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    simp_rw [torusIntegral_prod_pow_div_pow hR α]
    rw [Finset.sum_eq_single α]
    · simp only [↓reduceIte, ofReal_mul, ofReal_pow, ofReal_prod]
      have hmc : a α * starRingEnd ℂ (a α) = ((‖a α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, normSq_eq_norm_sq, ofReal_pow]
      rw [hmc]; push_cast; ring
    · intro β _ hβα; simp [Ne.symm hβα]
    · intro h; exact absurd hα h
  have hnorm_bound :
      ‖∯ ζ in T(0, R), (∏ j, (ζ j)⁻¹) * ((‖homogTaylorPoly f m ζ‖ ^ 2 : ℝ) : ℂ)‖ ≤
        (2 * Real.pi) ^ n * (∏ j, R j) * ((∏ j, R j)⁻¹ * 4) := by
    have habs : (∏ j, |R j|) = ∏ j, R j :=
      Finset.prod_congr rfl fun j _ ↦ abs_of_pos (hR j)
    have h0 := norm_torusIntegral_le_of_norm_le_const (c := 0) (R := R)
      (f := fun ζ ↦ (∏ j, (ζ j)⁻¹) * ((‖homogTaylorPoly f m ζ‖ ^ 2 : ℝ) : ℂ))
      (C := (∏ j, R j)⁻¹ * 4) fun θ ↦ ?_
    · rw [habs] at h0; exact h0
    · have hnorm_j (j : Fin n) : ‖torusMap 0 R θ j‖ = R j := by
        simpa using TauCeti.norm_torusMap_apply_sub_center (c := 0) θ j (hR j).le
      have hmem : torusMap 0 R θ ∈ Ω := hsub fun j _ ↦ by
        rw [mem_closedBall, dist_zero_right, hnorm_j]
      have hlt := norm_homogTaylorPoly_lt_two hΩ_open hΩ_comp hf hmem hm
      rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      simp_rw [norm_inv, hnorm_j, ← Finset.prod_inv_distrib]
      have hsq4 : ‖homogTaylorPoly f m (torusMap 0 R θ)‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (homogTaylorPoly f m (torusMap 0 R θ))]
      exact mul_le_mul_of_nonneg_left hsq4
        (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hR j).le)
  have hsum_nonneg : 0 ≤ ∑ α ∈ S, ‖a α‖ ^ 2 * ∏ j, R j ^ (2 * α j) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hR _).le _)
  rw [htorus_int, norm_mul, norm_pow, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one, ← ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg hsum_nonneg] at hnorm_bound
  have hprod_pos : 0 < ∏ j : Fin n, R j := Finset.prod_pos fun j _ ↦ hR j
  have hpi_pos : 0 < (2 * Real.pi) ^ n := pow_pos (by positivity) n
  have hsimp : (2 * Real.pi) ^ n * (∏ j, R j) * ((∏ j, R j)⁻¹ * 4) = (2 * Real.pi) ^ n * 4 := by
    rw [← mul_assoc, mul_assoc ((2 * Real.pi) ^ n), mul_inv_cancel₀ hprod_pos.ne', mul_one]
  rw [hsimp] at hnorm_bound
  exact le_of_mul_le_mul_left hnorm_bound hpi_pos

/-- **Exact multivariate $p$-powered Bohr radius for `p ≥ 2`:**
`H^n_p(B_{\ell^n_q}) = ((2^p - 1) / (2^{p+1} - 1))^{1/p}` for all `1 ≤ n`, `1 ≤ q`, and `2 ≤ p`. -/
theorem poweredBohrRadius_lpUnitBall_of_two_le {n : ℕ} (hn : 1 ≤ n) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {p : ℝ} (hp : 2 ≤ p) :
    poweredBohrRadius p (lpUnitBall q n) =
      ENNReal.ofReal (((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)) := by
  have hp_pos : 0 < p := zero_lt_two.trans_le hp
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  rw [← poweredBohrRadius_lpUnitBall_top_one hp_pos]
  let j₀ : Fin n := ⟨0, hn⟩
  apply le_antisymm
  · -- Upper bound by pulling back 1D Carathéodory functions along coordinate `j₀`
    rw [poweredBohrRadius_def, poweredBohrRadius_def]
    refine sSup_le ?_; rintro _ ⟨ρ, hρ0, rfl, hadm⟩
    refine le_sSup ⟨ρ, hρ0, rfl, fun g hg z hz ↦ ?_⟩
    let f : (Fin n → ℂ) → ℂ := fun w ↦ g (fun _ ↦ w j₀)
    have hmaps : MapsTo (fun w : Fin n → ℂ ↦ (fun _ : Fin 1 ↦ w j₀))
        (lpUnitBall q n) (lpUnitBall ⊤ 1) := fun w hw ↦ by
      rw [lpUnitBall_top_eq_pi_ball]; intro _ _
      exact mem_ball_zero_iff.mpr (norm_apply_lt_one_of_mem_lpUnitBall hq_pos hw j₀)
    have hf_mem : f ∈ caratheodoryClass (lpUnitBall q n) :=
      comp_mem_caratheodoryClass (by fun_prop) hmaps (by ext; simp) hg
    let w₀ : Fin n → ℂ := Pi.single j₀ (z 0)
    have hw₀_mem : w₀ ∈ (ρ : ℂ) • lpUnitBall q n := by
      obtain ⟨u, hu, rfl⟩ := hz
      refine ⟨Pi.single j₀ (u 0), ?_, ?_⟩
      · have hu0 : ‖u 0‖ < 1 := by
          rw [lpUnitBall_top_eq_pi_ball] at hu; exact mem_ball_zero_iff.mp (hu 0 trivial)
        rcases eq_or_ne q ⊤ with rfl | hq_top
        · rw [lpUnitBall_top_eq_pi_ball]; intro j _
          by_cases hj : j = j₀
          · subst hj; simpa [Pi.single_eq_same] using hu0
          · simp [Pi.single_eq_of_ne hj]
        · have hq_r : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
          rw [← ENNReal.ofReal_toReal hq_top, mem_lpUnitBall_ofReal_iff hq_r]
          have hsum_single : (∑ x : Fin n, ‖(Pi.single j₀ (u 0) : Fin n → ℂ) x‖ ^ q.toReal) =
              ‖u 0‖ ^ q.toReal := by
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj, Real.zero_rpow hq_r.ne']
            · intro h; exact absurd (Finset.mem_univ j₀) h
          rw [hsum_single]
          exact Real.rpow_lt_one (norm_nonneg _) hu0 hq_r
      · ext j; by_cases hj : j = j₀
        · subst hj; simp [w₀]
        · simp [w₀, Pi.single_eq_of_ne hj]
    have hbound := hadm f hf_mem w₀ hw₀_mem
    have hcoeff_eq (m : ℕ) :
        holomorphicTaylorCoeff f 0 (Finsupp.single j₀ m) =
          holomorphicTaylorCoeff g 0 (fun _ ↦ m) := by
      have haux (k : ℕ) (hk : (∑ j : Fin n, (Finsupp.single j₀ m : Fin n → ℕ) j) = k) :
          holomorphicTaylorCoeff f 0 (Finsupp.single j₀ m) =
            iteratedDeriv k (fun ζ : ℂ ↦ g (fun _ ↦ ζ)) 0 / (k.factorial : ℂ) := by
        rw [holomorphicTaylorCoeff_def]
        subst hk
        let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j₀
        have hfL : f = (fun ζ : ℂ ↦ g (fun _ ↦ ζ)) ∘ L := rfl
        rw [hfL]
        have hfilt : Finset.univ.filter
            (fun a : Fin (∑ j : Fin n, (Finsupp.single j₀ m : Fin n → ℕ) j) → Fin n ↦
              ∀ j : Fin n,
                Fintype.card
                  {i : Fin (∑ j : Fin n, (Finsupp.single j₀ m : Fin n → ℕ) j) // a i = j} =
                  (Finsupp.single j₀ m : Fin n → ℕ) j) = {fun _ ↦ j₀} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun h ↦ funext fun i ↦ ?_, fun h j ↦ ?_⟩
          · by_contra hne
            have h0 := h (a i)
            have hne' : ¬j₀ = a i := fun h1 ↦ hne h1.symm
            simp [hne'] at h0
          · subst h; by_cases hj : j = j₀
            · subst hj
              have hcard_eq :
                  Fintype.card {l : Fin (∑ i : Fin n, (Finsupp.single j₀ m : Fin n → ℕ) i) //
                    (j₀ : Fin n) = j₀} =
                  Fintype.card (Fin (∑ i : Fin n, (Finsupp.single j₀ m : Fin n → ℕ) i)) :=
                Fintype.card_congr
                  { toFun := fun l ↦ l.val
                    invFun := fun l ↦ ⟨l, rfl⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
              have hsum_single : (∑ i : Fin n, (Finsupp.single j₀ m : Fin n → ℕ) i) = m := by simp
              rw [hcard_eq, Fintype.card_fin, hsum_single]
              simp
            · simp [Ne.symm hj]
        rw [hfilt, Finset.sum_singleton]
        have hmaps1 : MapsTo (fun ζ : ℂ ↦ (fun _ : Fin 1 ↦ ζ)) (ball 0 1) (lpUnitBall ⊤ 1) := by
          intro ζ hζ; rw [lpUnitBall_top_eq_pi_ball]; intro _ _; exact hζ
        have hdiff_on1 : DifferentiableOn ℂ (fun ζ : ℂ ↦ g (fun _ ↦ ζ)) (ball 0 1) :=
          (mem_caratheodoryClass_iff.mp hg).1.comp (by fun_prop) hmaps1
        rw [iteratedFDeriv_comp_clm_apply_const hdiff_on1 L (Pi.single j₀ (1 : ℂ)) _ 0
          (by simp [L])]
        simp [L, div_eq_inv_mul]
      rw [holomorphicTaylorCoeff_fin_one_eq_iteratedDeriv (mem_caratheodoryClass_iff.mp hg).1]
      exact haux m (by simp)
    rw [poweredBohrSum_le_one_iff hp_pos] at hbound ⊢
    refine le_trans ?_ hbound
    have hf0 : f 0 = 1 := (mem_caratheodoryClass_iff.mp hf_mem).2.2
    have hg0 : g 0 = 1 := (mem_caratheodoryClass_iff.mp hg).2.2
    simp only [holomorphicTaylorCoeff_zero, hf0, hg0, norm_one, ENNReal.ofReal_one,
      ENNReal.one_rpow, antdiagonalTuple_fin_one, Finset.sum_singleton, Fin.prod_univ_one]
    gcongr with m _
    have hsum_single : (∑ i : Fin n, (Finsupp.single j₀ (m + 1) : Fin n → ℕ) i) = m + 1 := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hmem_anti : (Finsupp.single j₀ (m + 1) : Fin n → ℕ) ∈
        Finset.Nat.antidiagonalTuple n (m + 1) :=
      Finset.Nat.mem_antidiagonalTuple.mpr hsum_single
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) hmem_anti)
    rw [hcoeff_eq (m + 1)]
    have hprod_w : (∏ j : Fin n, |‖w₀ j‖| ^ (Finsupp.single j₀ (m + 1) : Fin n → ℕ) j) =
        |‖z 0‖| ^ (m + 1) := by
      rw [Finset.prod_eq_single j₀]
      · simp [w₀]
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hprod_w]
  · -- Lower bound via Parseval on `T(0, R)` and `ℓ^p ≤ ℓ^2` (`2 ≤ p`)
    have h2p_gt : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp_pos
    have h2p1_gt : (2 : ℝ) ^ p < (2 : ℝ) ^ (p + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_one p)
    have hnum_pos : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr h2p_gt
    have hden_pos : 0 < (2 : ℝ) ^ (p + 1) - 1 := by linarith
    have hfrac_pos : 0 < ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1) := div_pos hnum_pos hden_pos
    have hfrac_lt : ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1) < 1 :=
      (div_lt_one hden_pos).mpr (by linarith)
    set rStar : ℝ := (((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1)) ^ (1 / p)
    have hrStar_pos : 0 < rStar := Real.rpow_pos_of_pos hfrac_pos _
    have hrStar_lt : rStar < 1 := Real.rpow_lt_one hfrac_pos.le hfrac_lt (one_div_pos.mpr hp_pos)
    have hrStar_pow : rStar ^ p = ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1) := by
      dsimp [rStar]; rw [← Real.rpow_mul hfrac_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have h2p1_eq : (2 : ℝ) ^ (p + 1) = 2 * (2 : ℝ) ^ p := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    rw [poweredBohrRadius_lpUnitBall_top_one hp_pos, poweredBohrRadius_def]
    refine le_sSup ⟨rStar, hrStar_pos.le, rfl, fun f hf z hz ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := hz
    -- Construct a closed polydisc `∏ j, closedBall 0 (R j) ⊆ lpUnitBall q n` with `‖w j‖ < R j`
    have hex_R : ∃ R : Fin n → ℝ, (∀ j, 0 < R j) ∧ (∀ j, ‖w j‖ < R j) ∧
        (univ.pi fun j ↦ closedBall (0 : ℂ) (R j)) ⊆ lpUnitBall q n := by
      let w_abs : Fin n → ℂ := fun j ↦ (‖w j‖ : ℂ)
      have hw_abs : w_abs ∈ lpUnitBall q n :=
        isReinhardt_iff.mp (isCompleteReinhardt_lpUnitBall hq_pos n).isReinhardt hw
          fun j ↦ by simp [w_abs]
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lpUnitBall hq n) w_abs hw_abs
      let R : Fin n → ℝ := fun j ↦ ‖w j‖ + ε / 2
      have hR_pos (j : Fin n) : 0 < R j := add_pos_of_nonneg_of_pos (norm_nonneg _) (half_pos hε)
      have hw_mem : (fun j ↦ (R j : ℂ)) ∈ lpUnitBall q n := by
        refine hball ((ball_pi w_abs hε).symm ▸ fun j _ ↦ ?_)
        rw [mem_ball, dist_eq_norm]
        have hsub : (R j : ℂ) - w_abs j = ((ε / 2 : ℝ) : ℂ) := by dsimp [R, w_abs]; push_cast; ring
        rw [hsub, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
      refine ⟨R, hR_pos, fun j ↦ by dsimp [R]; linarith,
        fun u hu ↦ isCompleteReinhardt_iff.mp (isCompleteReinhardt_lpUnitBall hq_pos n) hw_mem
          fun j ↦ ?_⟩
      rw [norm_real, Real.norm_of_nonneg (hR_pos j).le]
      simpa only [mem_closedBall, dist_zero_right] using hu j trivial
    obtain ⟨R, hR_pos, hwR, hsubR⟩ := hex_R
    rw [poweredBohrSum_le_one_iff hp_pos]
    have hf0 : f 0 = 1 := (mem_caratheodoryClass_iff.mp hf).2.2
    simp only [holomorphicTaylorCoeff_zero, hf0, norm_one, ENNReal.ofReal_one, ENNReal.one_rpow,
      abs_norm]
    have hm_bound (m : ℕ) :
        (∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
            ∏ j, ‖((rStar : ℂ) • w) j‖ ^ α j)) ^ p) ≤
          ENNReal.ofReal ((2 * rStar ^ (m + 1)) ^ p) := by
      let S := Finset.Nat.antidiagonalTuple n (m + 1)
      have hp2 : 1 ≤ p / 2 := by linarith
      have hp2_pos : 0 < p / 2 := by linarith
      have hterm (α : Fin n → ℕ) (hα : α ∈ S) :
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
            ∏ j, ‖((rStar : ℂ) • w) j‖ ^ α j)) ^ p =
            ENNReal.ofReal (rStar ^ (p * ((m : ℝ) + 1)) *
              (‖holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j, ‖w j‖ ^ (2 * α j)) ^ (p / 2)) := by
        have hnonneg_lhs : 0 ≤ ‖holomorphicTaylorCoeff f 0 α‖ *
            ∏ j, ‖((rStar : ℂ) • w) j‖ ^ α j :=
          mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
        rw [ENNReal.ofReal_rpow_of_nonneg hnonneg_lhs hp_pos.le]
        congr 1
        have hhm : ∑ j, α j = m + 1 := Finset.Nat.mem_antidiagonalTuple.mp hα
        have hprod1 : (∏ j : Fin n, ‖((rStar : ℂ) • w) j‖ ^ α j) =
            rStar ^ (m + 1) * ∏ j : Fin n, ‖w j‖ ^ α j := by
          calc
            (∏ j : Fin n, ‖((rStar : ℂ) • w) j‖ ^ α j)
                = ∏ j : Fin n, (rStar ^ α j * ‖w j‖ ^ α j) :=
                  Finset.prod_congr rfl fun j _ ↦ by
                    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real,
                      Real.norm_of_nonneg hrStar_pos.le, mul_pow]
            _ = (∏ j : Fin n, rStar ^ α j) * ∏ j : Fin n, ‖w j‖ ^ α j := Finset.prod_mul_distrib
            _ = rStar ^ (m + 1) * ∏ j : Fin n, ‖w j‖ ^ α j := by
                  rw [Finset.prod_pow_eq_pow_sum, hhm]
        have hprodw_nonneg : 0 ≤ ∏ j : Fin n, ‖w j‖ ^ α j :=
          Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _
        have hprod_sq : (∏ j : Fin n, ‖w j‖ ^ α j) ^ 2 = ∏ j : Fin n, ‖w j‖ ^ (2 * α j) := by
          rw [sq, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, two_mul]
        rw [hprod1, ← mul_assoc,
          Real.mul_rpow (mul_nonneg (norm_nonneg _) (pow_nonneg hrStar_pos.le _)) hprodw_nonneg,
          Real.mul_rpow (norm_nonneg _) (pow_nonneg hrStar_pos.le _),
          ← Real.rpow_natCast rStar (m + 1), ← Real.rpow_mul hrStar_pos.le,
          Nat.cast_add, Nat.cast_one, mul_comm ((m : ℝ) + 1) p,
          Real.mul_rpow (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _),
          ← Real.rpow_natCast (‖holomorphicTaylorCoeff f 0 α‖) 2, ← Real.rpow_mul (norm_nonneg _),
          Nat.cast_ofNat, show (2 : ℝ) * (p / 2) = p by ring, ← hprod_sq,
          ← Real.rpow_natCast (∏ j, ‖w j‖ ^ α j) 2, ← Real.rpow_mul hprodw_nonneg,
          Nat.cast_ofNat, show (2 : ℝ) * (p / 2) = p by ring]
        ring
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum_le_R :
          (∑ α ∈ S, (‖holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j, ‖w j‖ ^ (2 * α j)) ^ (p / 2)) ≤
            ∑ α ∈ S, (‖holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j, R j ^ (2 * α j)) ^ (p / 2) := by
        refine Finset.sum_le_sum fun α _ ↦ Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hp2_pos.le
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hwR a).le _) ih
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
            (pow_nonneg (hR_pos a).le _)
      have hlp_l2 :
          (∑ α ∈ S, (‖holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j, R j ^ (2 * α j)) ^ (p / 2)) ≤
            (∑ α ∈ S, ‖holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j, R j ^ (2 * α j)) ^ (p / 2) :=
        sum_rpow_le_rpow_sum_of_one_le S
          (fun _ _ ↦ mul_nonneg (sq_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hR_pos _).le _))
          hp2
      have hparseval := sum_norm_sq_holomorphicTaylorCoeff_le_four (isOpen_lpUnitBall hq n)
        (isCompleteReinhardt_lpUnitBall hq_pos n) hf hR_pos hsubR (Nat.succ_pos m)
      have h4 : (4 : ℝ) ^ (p / 2) = 2 ^ p := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
          show (2 : ℝ) * (p / 2) = p by ring]
      have hsum_R_nonneg : 0 ≤ ∑ α ∈ S, ‖holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j, R j ^ (2 * α j) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hR_pos _).le _)
      calc
        ∑ α ∈ S, rStar ^ (p * ((m : ℝ) + 1)) *
            (‖holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j, ‖w j‖ ^ (2 * α j)) ^ (p / 2)
            = rStar ^ (p * ((m : ℝ) + 1)) *
                ∑ α ∈ S, (‖holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j, ‖w j‖ ^ (2 * α j)) ^ (p / 2) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ rStar ^ (p * ((m : ℝ) + 1)) * (4 : ℝ) ^ (p / 2) :=
              mul_le_mul_of_nonneg_left
                (hsum_le_R.trans (hlp_l2.trans (Real.rpow_le_rpow
                  hsum_R_nonneg hparseval hp2_pos.le)))
                (Real.rpow_nonneg hrStar_pos.le _)
        _ = (2 * rStar ^ (m + 1)) ^ p := by
              rw [h4, Real.mul_rpow two_pos.le (pow_nonneg hrStar_pos.le _),
                ← Real.rpow_natCast rStar (m + 1), ← Real.rpow_mul hrStar_pos.le,
                Nat.cast_add, Nat.cast_one, mul_comm ((m : ℝ) + 1) p, mul_comm]
    have hval : 1 + 2 ^ p * (rStar ^ p / (1 - rStar ^ p)) = 2 ^ p := by
      rw [hrStar_pow]
      have hne : (2 : ℝ) ^ (p + 1) - 1 ≠ 0 := hden_pos.ne'
      have hsub_eq : (2 : ℝ) ^ (p + 1) - 1 - (2 ^ p - 1) = 2 ^ p := by linarith [h2p1_eq]
      rw [show 1 - ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1) =
        ((2 : ℝ) ^ (p + 1) - 1 - (2 ^ p - 1)) / ((2 : ℝ) ^ (p + 1) - 1) by field_simp [hne],
        hsub_eq]
      field_simp [hne, (by positivity : (2 : ℝ) ^ p ≠ 0)]
      ring
    have hnonneg : 0 ≤ 2 ^ p * (rStar ^ p / (1 - rStar ^ p)) :=
      mul_nonneg (by positivity) (div_nonneg (by positivity) (sub_nonneg.mpr
        (Real.rpow_le_one hrStar_pos.le hrStar_lt.le hp_pos.le)))
    calc
      1 + (∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
            (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ *
              ∏ j, ‖((rStar : ℂ) • w) j‖ ^ α j)) ^ p)
          ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 ^ p * (rStar ^ p / (1 - rStar ^ p))) := by
            rw [ENNReal.ofReal_one]
            exact add_le_add_right ((tsum_le_tsum hm_bound).trans_eq
              (hasSum_ofReal_two_pow_rpow_geom hp_pos hrStar_pos.le hrStar_lt).tsum_eq) _
      _ = (2 : ℝ≥0∞) ^ p := by
            rw [← ENNReal.ofReal_add zero_le_one hnonneg, hval,
              ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two]

end PolydiscParseval

end Complex
