module

public import PaperLib.Analysis.Complex.BlaschkeCritical
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Order.Hom.Basic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Order.Hom.Set
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Finite Blaschke Products: Riesz Factorization and Boundary Phase Lifting

This module establishes the finite Riesz--Blaschke factorization of holomorphic functions on
discs $B(0, R)$ ($R > 1$) and constructs the smooth strictly increasing boundary angular phase
lift $\beta_{u, A} \colon \mathbb{R} \xrightarrow{\sim} \mathbb{R}$ and the $\#A$ smooth
boundary inverse branches $\varphi_{u, A, k}$ on the unit circle $S^1$.

## Main declarations

- `Complex.finite_riesz_blaschke_explicit`, `Complex.finite_riesz_blaschke_factorization`:
  extraction of a finite Blaschke factor from a non-identically-zero holomorphic function on a
  disc $B(0, R)$ ($R > 1$).
- `Complex.blaschkePhaseFactor`, `Complex.blaschkeBoundaryPhase`,
  `Complex.blaschkeBoundaryPhaseOrderIso`, `Complex.blaschkeBoundaryAngle`,
  `Complex.blaschkeBoundaryBranch`: smooth strictly monotone boundary phase lifting,
  $2\pi$-periodic order isomorphism, and the $\#A$ smooth boundary inverse branches on $S^1$.
- `Complex.bijOn_blaschkeBoundaryBranch`, `Complex.blaschkeBoundaryBranch_add_two_pi`,
  `Complex.blaschkeBoundaryBranch_one_replicate_zero`: fiber bijection, cyclic shift under
  $t \mapsto t + 2\pi$, and monomial specialization.

## References

* Tamas Dozsa, Ferenc Schipp, *A generalization of the root function*, arXiv:2108.02042 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Polynomial Set
open scoped ComplexConjugate Topology

namespace Complex

private lemma mul_conj_ofReal_sq_branch (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
  (Complex.mul_conj' z).trans (Complex.ofReal_pow ‖z‖ 2).symm

private lemma conj_mul_ofReal_sq_branch (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_conj_ofReal_sq_branch]

/-! ### Finite Riesz--Blaschke factorization -/

section RieszBlaschkeFactorization

/-- Explicit Riesz--Blaschke factorization when the unit-disc zeros of $f$ have already been
factored out as $f(z) = f_1(z) \prod_{a \in A} (z - a)$. -/
theorem finite_riesz_blaschke_explicit (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {R : ℝ} {f f₁ : ℂ → ℂ}
    (hf₁_diff : DifferentiableOn ℂ f₁ (ball (0 : ℂ) R))
    (hf₁_nz : ∀ z ∈ ball (0 : ℂ) 1, f₁ z ≠ 0)
    (hf_eq : ∀ z ∈ ball (0 : ℂ) R, f z = f₁ z * (A.map fun a ↦ z - a).prod) :
    let S : ℂ → ℂ := fun z ↦
      ((u : ℂ))⁻¹ * f₁ z * (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod
    DifferentiableOn ℂ S (ball (0 : ℂ) R) ∧
      (∀ z ∈ ball (0 : ℂ) 1, S z ≠ 0) ∧
      ∀ z ∈ ball (0 : ℂ) R ∩ blaschkePoleFreeDisc A, f z = blaschkeProduct u A z * S z := by
  intro S
  have hQ_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod)
      (ball (0 : ℂ) R) := by
    have heq : (fun z : ℂ ↦ (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod) =
        fun z ↦ (blaschkeDenom A).eval z := funext fun z ↦ (eval_blaschkeDenom A z).symm
    rw [heq]
    exact Polynomial.differentiableOn (blaschkeDenom A)
  refine ⟨((differentiableOn_const _).mul hf₁_diff).mul hQ_diff, ?_, ?_⟩
  · intro z hz
    dsimp [S]
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (Circle.coe_ne_zero u)) (hf₁_nz z hz)) ?_
    rw [← eval_blaschkeDenom]
    exact eval_blaschkeDenom_ne_zero_iff.mpr
      (closedBall_subset_setOf_conj_mul_ne_one hA (ball_subset_closedBall hz))
  · rintro z ⟨hzR, hz_pole⟩
    have hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1 :=
      blaschkePoleFreeDisc_subset_setOf_conj_mul_ne_one A hz_pole
    have hQ : (blaschkeDenom A).eval z ≠ 0 := eval_blaschkeDenom_ne_zero_iff.mpr hden
    rw [hf_eq z hzR, blaschkeProduct_eq_eval_div_eval, eval_blaschkeNumer]
    dsimp [S]
    rw [← eval_blaschkeDenom]
    field_simp [Circle.coe_ne_zero u, hQ]

private lemma finite_closedBall_zeroSet_of_analyticOnNhd {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (hf_ne : ∃ z₀ ∈ ball (0 : ℂ) R, f z₀ ≠ 0) :
    (closedBall (0 : ℂ) 1 ∩ {z | f z = 0}).Finite := by
  by_contra hinf
  have hinf' : (closedBall (0 : ℂ) 1 ∩ {z | f z = 0}).Infinite := hinf
  obtain ⟨w, hw_closed, hw_acc⟩ :=
    hinf'.exists_accPt_of_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) inter_subset_left
  have hw_ballR : w ∈ ball (0 : ℂ) R := closedBall_subset_ball hR hw_closed
  have hfreq : ∃ᶠ z in 𝓝[≠] w, f z = 0 := by
    rw [accPt_iff_frequently] at hw_acc
    exact frequently_nhdsWithin_iff.mpr (hw_acc.mono fun z hz ↦ ⟨hz.2.2, hz.1⟩)
  have heq0 := hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected hw_ballR hfreq
  obtain ⟨z₀, hz₀R, hfz₀⟩ := hf_ne
  exact hfz₀ (heq0 hz₀R)

private lemma analyticOrderAt_ne_top_of_analyticOnNhd {R : ℝ} {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (hf_ne : ∃ z₀ ∈ ball (0 : ℂ) R, f z₀ ≠ 0)
    {c : ℂ} (hc : c ∈ ball (0 : ℂ) R) :
    analyticOrderAt f c ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have heq0 := hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) R).isPreconnected hc htop
  obtain ⟨z₀, hz₀R, hfz₀⟩ := hf_ne
  exact hfz₀ (heq0 hz₀R)

private lemma exists_factorization_by_order (R : ℝ) (hR : 1 < R) :
    ∀ (N : ℕ) (S : Finset ℂ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (ball (0 : ℂ) R) →
      (∃ z₀ ∈ ball (0 : ℂ) R, f z₀ ≠ 0) →
      (∀ c ∈ S, c ∈ ball (0 : ℂ) R) →
      (∀ z ∈ closedBall (0 : ℂ) 1, f z = 0 → z ∈ S) →
      (∑ c ∈ S, analyticOrderNatAt f c) ≤ N →
      ∃ (A : Multiset ℂ) (f₁ : ℂ → ℂ),
        IsUnitDiscBlaschkeZeros A ∧
        AnalyticOnNhd ℂ f₁ (ball (0 : ℂ) R) ∧
        (∀ z ∈ ball (0 : ℂ) 1, f₁ z ≠ 0) ∧
        ∀ z ∈ ball (0 : ℂ) R, f z = f₁ z * (A.map fun a ↦ z - a).prod := by
  intro N
  induction N with
  | zero =>
    intro S f hf_an hf_ne _ hS_cov hsum0
    refine ⟨0, f, isUnitDiscBlaschkeZeros_zero, hf_an, ?_, fun z _ ↦ by simp⟩
    intro a ha hfa
    have ha_closed : a ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall ha
    have ha_ballR : a ∈ ball (0 : ℂ) R := closedBall_subset_ball hR ha_closed
    have haS : a ∈ S := hS_cov a ha_closed hfa
    have hord_le : analyticOrderNatAt f a ≤ 0 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) haS).trans hsum0
    have hord_ne := analyticOrderAt_ne_top_of_analyticOnNhd hf_an hf_ne ha_ballR
    have hcast : ((analyticOrderNatAt f a : ℕ) : ℕ∞) = analyticOrderAt f a :=
      Nat.cast_analyticOrderNatAt hord_ne
    have hord0 : analyticOrderNatAt f a = 0 := Nat.eq_zero_of_le_zero hord_le
    have hcast0 : analyticOrderAt f a = 0 := by
      rw [← hcast, hord0]
      simp
    exact ((hf_an a ha_ballR).analyticOrderAt_eq_zero.mp hcast0) hfa
  | succ N ih =>
    intro S f hf_an hf_ne hS_sub hS_cov hsum
    by_cases hnz : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0
    · exact ⟨0, f, isUnitDiscBlaschkeZeros_zero, hf_an, hnz, fun z _ ↦ by simp⟩
    · push Not at hnz
      obtain ⟨a, ha_ball, hfa⟩ := hnz
      have ha_closed : a ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall ha_ball
      have ha_ballR : a ∈ ball (0 : ℂ) R := closedBall_subset_ball hR ha_closed
      set g : ℂ → ℂ := dslope f a
      have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := hf_an.dslope a
      have hfg : ∀ z, (z - a) * g z = f z := fun z ↦ by
        simpa [g, hfa, smul_eq_mul] using sub_smul_dslope f a z
      have hg_ne : ∃ z₀ ∈ ball (0 : ℂ) R, g z₀ ≠ 0 := by
        obtain ⟨z₀, hz₀R, hfz₀⟩ := hf_ne
        exact ⟨z₀, hz₀R, fun hgz₀ ↦ hfz₀ (by rw [← hfg z₀, hgz₀, mul_zero])⟩
      have hlin_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z - a) univ :=
        fun _ _ ↦ analyticAt_id.sub analyticAt_const
      have hlin_ord_ne : ∀ c : ℂ, analyticOrderAt (fun z : ℂ ↦ z - a) c ≠ ⊤ := by
        intro c htop
        rw [analyticOrderAt_eq_top] at htop
        have heq0 := hlin_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (mem_univ c) htop
        have h1 := heq0 (mem_univ (a + 1))
        simp at h1
      have hord_rel : ∀ c ∈ ball (0 : ℂ) R,
          analyticOrderNatAt f c = analyticOrderNatAt (fun z : ℂ ↦ z - a) c +
            analyticOrderNatAt g c := by
        intro c hc
        have heq_fun : f = (fun z : ℂ ↦ z - a) * g := funext fun z ↦ (hfg z).symm
        rw [heq_fun]
        exact analyticOrderNatAt_mul (hlin_an c (mem_univ c)) (hg_an c hc)
          (hlin_ord_ne c) (analyticOrderAt_ne_top_of_analyticOnNhd hg_an hg_ne hc)
      have hlin_at_a : analyticOrderNatAt (fun z : ℂ ↦ z - a) a = 1 := by
        rw [(hlin_an a (mem_univ a)).analyticOrderNatAt_eq_iff (hlin_ord_ne a)]
        exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z ↦ by simp⟩
      have hfin_g := finite_closedBall_zeroSet_of_analyticOnNhd hR hg_an hg_ne
      have hsub_fin : hfin_g.toFinset ⊆ S := by
        intro c hc
        rw [hfin_g.mem_toFinset] at hc
        exact hS_cov c hc.1 (by rw [← hfg c, hc.2, mul_zero])
      have ha_in_S : a ∈ S := hS_cov a ha_closed hfa
      have hsum_g : (∑ c ∈ hfin_g.toFinset, analyticOrderNatAt g c) ≤ N := by
        have h1 : (∑ c ∈ hfin_g.toFinset, analyticOrderNatAt g c) ≤
            (∑ c ∈ S, analyticOrderNatAt g c) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin (fun _ _ _ ↦ Nat.zero_le _)
        have h2 : (∑ c ∈ S, analyticOrderNatAt g c) + 1 ≤
            (∑ c ∈ S, analyticOrderNatAt f c) := by
          rw [← Finset.add_sum_erase _ _ ha_in_S, ← Finset.add_sum_erase S _ ha_in_S,
            hord_rel a ha_ballR, hlin_at_a]
          have herase_le :
              (∑ c ∈ S.erase a, analyticOrderNatAt g c) ≤
              (∑ c ∈ S.erase a, analyticOrderNatAt f c) := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            rw [hord_rel c (hS_sub c (Finset.mem_of_mem_erase hc))]
            omega
          omega
        omega
      obtain ⟨A₀, f₁, hA₀, hf₁_an, hf₁_nz, hg_eq⟩ :=
        ih hfin_g.toFinset g hg_an hg_ne
          (fun c hc ↦ closedBall_subset_ball hR (hfin_g.mem_toFinset.mp hc).1)
          (fun z hz hgz ↦ hfin_g.mem_toFinset.mpr ⟨hz, hgz⟩) hsum_g
      refine ⟨a ::ₘ A₀, f₁, isUnitDiscBlaschkeZeros_cons.mpr ⟨mem_ball_zero_iff.mp ha_ball, hA₀⟩,
        hf₁_an, hf₁_nz, fun z hzR ↦ ?_⟩
      rw [← hfg z, hg_eq z hzR, Multiset.map_cons, Multiset.prod_cons]
      ring

/-- Finite Riesz--Blaschke factorization: every holomorphic function $f$ on $B(0, R)$ ($R > 1$)
that is not identically zero factors as $f(z) = B_{1, A}(z) S(z)$ on
$B(0, R) \cap \mathbb{D}^{\mathrm{pole}}_A$ for a finite multiset $A$ of unit-disc zeros and a
holomorphic function $S$ on $B(0, R)$ that is zero-free on $B(0, 1)$. -/
theorem finite_riesz_blaschke_factorization {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hf_ne : ∃ z₀ ∈ ball (0 : ℂ) R, f z₀ ≠ 0) :
    ∃ (A : Multiset ℂ) (S : ℂ → ℂ),
      IsUnitDiscBlaschkeZeros A ∧
      DifferentiableOn ℂ S (ball (0 : ℂ) R) ∧
      (∀ z ∈ ball (0 : ℂ) 1, S z ≠ 0) ∧
      ∀ z ∈ ball (0 : ℂ) R ∩ blaschkePoleFreeDisc A, f z = blaschkeProduct 1 A z * S z := by
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) := hf_diff.analyticOnNhd isOpen_ball
  have hfin := finite_closedBall_zeroSet_of_analyticOnNhd hR hf_an hf_ne
  obtain ⟨A, f₁, hA, hf₁_an, hf₁_nz, hf_eq⟩ :=
    exists_factorization_by_order R hR _ hfin.toFinset f hf_an hf_ne
      (fun c hc ↦ closedBall_subset_ball hR (hfin.mem_toFinset.mp hc).1)
      (fun z hz hfz ↦ hfin.mem_toFinset.mpr ⟨hz, hfz⟩) le_rfl
  obtain ⟨hS_diff, hS_nz, hS_eq⟩ :=
    finite_riesz_blaschke_explicit 1 hA hf₁_an.differentiableOn hf₁_nz hf_eq
  exact ⟨A, _, hA, hS_diff, hS_nz, hS_eq⟩

end RieszBlaschkeFactorization

/-! ### Boundary angular phase lifting and torus inverse branches -/

section BoundaryPhaseLifting

/-- The single-factor boundary phase function
$\beta_a(t) := t - 2\,\mathrm{arg}(1 - \overline{a} e^{it})$. -/
noncomputable def blaschkePhaseFactor (a : ℂ) (t : ℝ) : ℝ :=
  t - 2 * Complex.arg (1 - starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I))

/-- Definitional unfolding of `Complex.blaschkePhaseFactor`. -/
theorem blaschkePhaseFactor_def (a : ℂ) (t : ℝ) :
    blaschkePhaseFactor a t =
      t - 2 * Complex.arg (1 - starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I)) := rfl

/-- At $a = 0$, the single-factor boundary phase is the identity $\beta_0(t) = t$. -/
@[simp]
theorem blaschkePhaseFactor_zero (t : ℝ) :
    blaschkePhaseFactor 0 t = t := by
  simp [blaschkePhaseFactor]

/-- For $\lVert a \rVert < 1$, the quantity $1 - \overline{a} e^{it}$ has strictly positive real
part and hence lies in `Complex.slitPlane`. -/
theorem one_sub_conj_mul_exp_mem_slitPlane {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) :
    1 - starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.sub_re, Complex.one_re]
  have hle : (starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I)).re ≤ ‖a‖ := by
    calc (starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I)).re
        ≤ ‖starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I)‖ := Complex.re_le_norm _
      _ = ‖a‖ := by
        rw [norm_mul, RingHomIsometric.norm_map, Complex.norm_exp_ofReal_mul_I, mul_one]
  linarith

private lemma conj_exp_ofReal_mul_I (t : ℝ) :
    starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) =
      (Complex.exp ((t : ℂ) * Complex.I))⁻¹ := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]

/-- Exponential lifting identity $e^{i \beta_a(t)} = b_a(e^{it})$ for $\lVert a \rVert < 1$. -/
theorem exp_blaschkePhaseFactor_mul_I {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) :
    Complex.exp ((blaschkePhaseFactor a t : ℂ) * Complex.I) =
      blaschkeFactor a (Complex.exp ((t : ℂ) * Complex.I)) := by
  set e : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  set w : ℂ := 1 - starRingEnd ℂ a * e
  have hw_slit : w ∈ Complex.slitPlane := one_sub_conj_mul_exp_mem_slitPlane ha t
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hw_conj : starRingEnd ℂ w = (e - a) * e⁻¹ := by
    dsimp only [w]
    rw [map_sub, map_one, map_mul, starRingEnd_self_apply, conj_exp_ofReal_mul_I]
    change 1 - a * e⁻¹ = (e - a) * e⁻¹
    field_simp [he_ne]
  have harg : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w / (‖w‖ : ℂ) :=
    Complex.exp_arg_mul_I hw_ne
  have harg2 : Complex.exp (-(2 : ℂ) * (Complex.arg w : ℂ) * Complex.I) =
      starRingEnd ℂ w / w := by
    have hpow : Complex.exp (-(2 : ℂ) * (Complex.arg w : ℂ) * Complex.I) =
        (Complex.exp ((Complex.arg w : ℂ) * Complex.I) ^ 2)⁻¹ := by
      rw [← exp_natCast_mul, ← Complex.exp_neg]
      congr 1
      ring
    rw [hpow, harg, div_pow, inv_div, ← Complex.ofReal_pow, ← mul_conj_ofReal_sq_branch w]
    have hwc_ne : starRingEnd ℂ w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw_ne
    field_simp [hw_ne, hwc_ne]
  rw [blaschkePhaseFactor_def]
  push_cast
  have hexp_split : Complex.exp (((t : ℂ) - 2 * (Complex.arg w : ℂ)) * Complex.I) =
      e * Complex.exp (-(2 : ℂ) * (Complex.arg w : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp_split, harg2, hw_conj, blaschkeFactor_def]
  change e * ((e - a) * e⁻¹ / w) = (e - a) / (1 - starRingEnd ℂ a * e)
  have hw_comm : 1 - e * starRingEnd ℂ a = w := by dsimp [w]; ring
  field_simp [he_ne, hw_ne]
  rw [hw_comm, mul_div_cancel_right₀ _ hw_ne]

/-- $2\pi$-equivariance of `Complex.blaschkePhaseFactor`:
$\beta_a(t + 2\pi) = \beta_a(t) + 2\pi$. -/
theorem blaschkePhaseFactor_add_two_pi (a : ℂ) (t : ℝ) :
    blaschkePhaseFactor a (t + 2 * Real.pi) = blaschkePhaseFactor a t + 2 * Real.pi := by
  have hexp : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [blaschkePhaseFactor_def, hexp]
  ring

/-- Smoothness ($C^\infty$) of `Complex.blaschkePhaseFactor a` on $\mathbb{R}$ for
$\lVert a \rVert < 1$. -/
theorem contDiff_blaschkePhaseFactor {a : ℂ} (ha : ‖a‖ < 1) :
    ContDiff ℝ ⊤ (blaschkePhaseFactor a) := by
  have hw_smooth : ContDiff ℝ ⊤
      (fun t : ℝ ↦ 1 - starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I)) :=
    contDiff_const.sub (contDiff_const.mul
      (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))
  have hlog_smooth : ContDiff ℝ ⊤
      (fun t : ℝ ↦ Complex.log (1 - starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I))) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hlog_at : ContDiffAt ℂ ⊤ Complex.log
        (1 - starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I)) :=
      Complex.contDiffAt_log (one_sub_conj_mul_exp_mem_slitPlane ha t)
    exact (hlog_at.analyticAt.restrictScalars).contDiffAt.comp t hw_smooth.contDiffAt
  have harg_eq : (fun t : ℝ ↦
      Complex.arg (1 - starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I))) =
      fun t : ℝ ↦ (Complex.log
        (1 - starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I))).im :=
    funext fun t ↦ (Complex.log_im _).symm
  have harg_smooth : ContDiff ℝ ⊤
      (fun t : ℝ ↦ Complex.arg (1 - starRingEnd ℂ a * Complex.exp ((t : ℂ) * Complex.I))) := by
    rw [harg_eq]
    exact Complex.imCLM.contDiff.comp hlog_smooth
  exact contDiff_id.sub (contDiff_const.mul harg_smooth)

/-- Poisson-kernel derivative formula for `Complex.blaschkePhaseFactor a`:
$\beta_a'(t) = (1 - \lVert a \rVert^2) / \lVert e^{it} - a \rVert^2$. -/
theorem hasDerivAt_blaschkePhaseFactor {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) :
    HasDerivAt (blaschkePhaseFactor a)
      ((1 - ‖a‖ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - a‖ ^ 2) t := by
  set e : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  set w : ℂ := 1 - starRingEnd ℂ a * e
  have hw_slit : w ∈ Complex.slitPlane := one_sub_conj_mul_exp_mem_slitPlane ha t
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hd_ofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
      (e * Complex.I) t := by
    simpa [e] using ((hd_ofReal.mul_const Complex.I).cexp)
  have hd_w : HasDerivAt (fun s : ℝ ↦ 1 - starRingEnd ℂ a * Complex.exp ((s : ℂ) * Complex.I))
      (-starRingEnd ℂ a * (e * Complex.I)) t := by
    simpa using (hd_exp.const_mul (starRingEnd ℂ a)).const_sub (1 : ℂ)
  have hd_log : HasDerivAt
      (Complex.log ∘ fun s : ℝ ↦ 1 - starRingEnd ℂ a * Complex.exp ((s : ℂ) * Complex.I))
      (w⁻¹ * (-starRingEnd ℂ a * (e * Complex.I))) t :=
    (Complex.hasDerivAt_log hw_slit).comp t hd_w
  have hd_arg : HasDerivAt
      (fun s : ℝ ↦ Complex.arg (1 - starRingEnd ℂ a * Complex.exp ((s : ℂ) * Complex.I)))
      ((w⁻¹ * (-starRingEnd ℂ a * (e * Complex.I))).im) t := by
    have hcongr : (fun s : ℝ ↦
        Complex.arg (1 - starRingEnd ℂ a * Complex.exp ((s : ℂ) * Complex.I))) =
        (Complex.imCLM ∘
          (Complex.log ∘ fun s : ℝ ↦ 1 - starRingEnd ℂ a * Complex.exp ((s : ℂ) * Complex.I))) :=
      funext fun s ↦ (Complex.log_im _).symm
    rw [hcongr]
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd_log
  have hd_beta : HasDerivAt (blaschkePhaseFactor a)
      (1 - 2 * (w⁻¹ * (-starRingEnd ℂ a * (e * Complex.I))).im) t :=
    (hasDerivAt_id t).sub (hd_arg.const_mul (2 : ℝ))
  convert hd_beta using 1
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hw_norm_eq : ‖w‖ ^ 2 = ‖e - a‖ ^ 2 := by
    have hid := norm_one_sub_conj_mul_sq_sub_norm_sub_sq a e
    rw [he_norm, one_pow, sub_self, mul_zero, sub_eq_zero] at hid
    exact hid
  have hdiv_conj : w⁻¹ * (-starRingEnd ℂ a * (e * Complex.I)) =
      ((-starRingEnd ℂ a * (e * Complex.I)) * starRingEnd ℂ w) / ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_conj_ofReal_sq_branch w]
    have hwc_ne : starRingEnd ℂ w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw_ne
    field_simp [hw_ne, hwc_ne]
  rw [hdiv_conj, Complex.div_ofReal_im, ← hw_norm_eq]
  have hnum_im : ((-starRingEnd ℂ a * (e * Complex.I)) * starRingEnd ℂ w).im =
      ‖a‖ ^ 2 - (starRingEnd ℂ a * e).re := by
    have hexp : (-starRingEnd ℂ a * (e * Complex.I)) * starRingEnd ℂ w =
        Complex.I * (((‖a‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ a * e) := by
      dsimp only [w]
      rw [map_sub, map_one, map_mul, starRingEnd_self_apply, conj_exp_ofReal_mul_I,
        ← mul_conj_ofReal_sq_branch a]
      calc (-starRingEnd ℂ a * (e * Complex.I)) * (1 - a * e⁻¹)
          = Complex.I * (a * starRingEnd ℂ a * (e * e⁻¹) - starRingEnd ℂ a * e) := by ring
        _ = Complex.I * (a * starRingEnd ℂ a - starRingEnd ℂ a * e) := by
          rw [mul_inv_cancel₀ he_ne, mul_one]
    rw [hexp, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.sub_re, Complex.ofReal_re]
  rw [hnum_im]
  have hw_expand : ‖w‖ ^ 2 = 1 - 2 * (starRingEnd ℂ a * e).re + ‖a‖ ^ 2 := by
    have hre_sq : ((‖w‖ ^ 2 : ℝ) : ℂ).re = (w * starRingEnd ℂ w).re :=
      congr_arg Complex.re (mul_conj_ofReal_sq_branch w).symm
    rw [Complex.ofReal_re] at hre_sq
    rw [hre_sq]
    dsimp only [w]
    simp only [map_sub, map_one, map_mul, starRingEnd_self_apply]
    have hexp2 : (1 - starRingEnd ℂ a * e) * (1 - a * starRingEnd ℂ e) =
        1 - starRingEnd ℂ a * e - a * starRingEnd ℂ e +
          (a * starRingEnd ℂ a) * (e * starRingEnd ℂ e) := by ring
    rw [hexp2, mul_conj_ofReal_sq_branch a, mul_conj_ofReal_sq_branch e, he_norm]
    have hconj_re : (a * starRingEnd ℂ e).re = (starRingEnd ℂ a * e).re := by
      have hc : starRingEnd ℂ (starRingEnd ℂ a * e) = a * starRingEnd ℂ e := by
        simp [mul_comm]
      rw [← hc, Complex.conj_re]
    have hprod_re : (((‖a‖ ^ 2 : ℝ) : ℂ) * ((1 ^ 2 : ℝ) : ℂ)).re = ‖a‖ ^ 2 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hprod_re, hconj_re]
    ring
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  field_simp [hw_pos.ne']
  linarith

/-- The averaged boundary phase function
$\beta_{u, A}(t) := (\mathrm{arg}(u) + \sum_{a \in A} \beta_a(t)) / \lvert A \rvert$. -/
noncomputable def blaschkeBoundaryPhase (u : Circle) (A : Multiset ℂ) (t : ℝ) : ℝ :=
  (Complex.arg (u : ℂ) + (A.map fun a ↦ blaschkePhaseFactor a t).sum) / (A.card : ℝ)

/-- Definitional unfolding of `Complex.blaschkeBoundaryPhase`. -/
theorem blaschkeBoundaryPhase_def (u : Circle) (A : Multiset ℂ) (t : ℝ) :
    blaschkeBoundaryPhase u A t =
      (Complex.arg (u : ℂ) + (A.map fun a ↦ blaschkePhaseFactor a t).sum) / (A.card : ℝ) := rfl

/-- Smoothness ($C^\infty$) of `Complex.blaschkeBoundaryPhase u A` on $\mathbb{R}$. -/
theorem contDiff_blaschkeBoundaryPhase (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    ContDiff ℝ ⊤ (blaschkeBoundaryPhase u A) := by
  have hsum : ContDiff ℝ ⊤ (fun t : ℝ ↦ (A.map fun a ↦ blaschkePhaseFactor a t).sum) := by
    induction A using Multiset.induction_on with
    | empty =>
      simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (0 : ℝ)))
    | cons a s ih =>
      rw [isUnitDiscBlaschkeZeros_cons] at hA
      have heq : (fun t : ℝ ↦ ((a ::ₘ s).map fun b ↦ blaschkePhaseFactor b t).sum) =
          fun t ↦ blaschkePhaseFactor a t + (s.map fun b ↦ blaschkePhaseFactor b t).sum :=
        funext fun t ↦ by simp
      rw [heq]
      exact (contDiff_blaschkePhaseFactor hA.1).add (ih hA.2)
  exact (contDiff_const.add hsum).div_const _

/-- Derivative of `Complex.blaschkeBoundaryPhase u A` on $\mathbb{R}$. -/
theorem hasDerivAt_blaschkeBoundaryPhase (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (t : ℝ) :
    HasDerivAt (blaschkeBoundaryPhase u A)
      ((A.map fun a ↦ (1 - ‖a‖ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - a‖ ^ 2).sum /
        (A.card : ℝ)) t := by
  have hsum : HasDerivAt (fun s : ℝ ↦ (A.map fun a ↦ blaschkePhaseFactor a s).sum)
      (A.map fun a ↦ (1 - ‖a‖ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - a‖ ^ 2).sum t := by
    induction A using Multiset.induction_on with
    | empty =>
      simpa using hasDerivAt_const t (0 : ℝ)
    | cons a s ih =>
      rw [isUnitDiscBlaschkeZeros_cons] at hA
      have heq : (fun x : ℝ ↦ ((a ::ₘ s).map fun b ↦ blaschkePhaseFactor b x).sum) =
          fun x ↦ blaschkePhaseFactor a x + (s.map fun b ↦ blaschkePhaseFactor b x).sum :=
        funext fun x ↦ by simp
      rw [heq]
      simpa using (hasDerivAt_blaschkePhaseFactor hA.1 t).fun_add (ih hA.2)
  exact (hsum.const_add (Complex.arg (u : ℂ))).div_const _

/-- Strict positivity of `deriv (Complex.blaschkeBoundaryPhase u A) t` for nonempty unit-disc
Blaschke zeros $A$. -/
theorem deriv_blaschkeBoundaryPhase_pos (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (t : ℝ) :
    0 < deriv (blaschkeBoundaryPhase u A) t := by
  rw [(hasDerivAt_blaschkeBoundaryPhase u hA t).deriv]
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hne))
  refine div_pos ?_ hcard_pos
  obtain ⟨a₀, ha₀⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha₀
  rw [isUnitDiscBlaschkeZeros_cons] at hA
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have hterm_pos : ∀ b : ℂ, ‖b‖ < 1 →
      0 < (1 - ‖b‖ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - b‖ ^ 2 := by
    intro b hb
    have hne_b : Complex.exp ((t : ℂ) * Complex.I) - b ≠ 0 := by
      intro h0
      have h1 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = ‖b‖ :=
        congr_arg norm (sub_eq_zero.mp h0)
      rw [Complex.norm_exp_ofReal_mul_I] at h1
      linarith
    exact div_pos (by nlinarith [norm_nonneg b]) (sq_pos_of_pos (norm_pos_iff.mpr hne_b))
  have hrest : ∀ r : Multiset ℂ, IsUnitDiscBlaschkeZeros r →
      0 ≤ (r.map fun b ↦ (1 - ‖b‖ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - b‖ ^ 2).sum := by
    intro r hr
    induction r using Multiset.induction_on with
    | empty => simp
    | cons b q ih =>
      rw [isUnitDiscBlaschkeZeros_cons] at hr
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact add_nonneg (hterm_pos b hr.1).le (ih hr.2)
  exact add_pos_of_pos_of_nonneg (hterm_pos a₀ hA.1) (hrest s hA.2)

/-- Strict monotonicity of `Complex.blaschkeBoundaryPhase u A` on $\mathbb{R}$. -/
theorem strictMono_blaschkeBoundaryPhase (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    StrictMono (blaschkeBoundaryPhase u A) :=
  strictMono_of_deriv_pos (deriv_blaschkeBoundaryPhase_pos u hA hne)

/-- $2\pi$-equivariance of `Complex.blaschkeBoundaryPhase`:
$\beta_{u, A}(t + 2\pi m) = \beta_{u, A}(t) + 2\pi m$ for all $m \in \mathbb{Z}$. -/
theorem blaschkeBoundaryPhase_add_two_pi_mul_int (u : Circle) {A : Multiset ℂ} (hne : A ≠ 0)
    (t : ℝ) (m : ℤ) :
    blaschkeBoundaryPhase u A (t + 2 * Real.pi * m) =
      blaschkeBoundaryPhase u A t + 2 * Real.pi * m := by
  have hstep : ∀ s : ℝ,
      blaschkeBoundaryPhase u A (s + 2 * Real.pi) = blaschkeBoundaryPhase u A s + 2 * Real.pi := by
    intro s
    have hsum : ∀ B : Multiset ℂ,
        (B.map fun a ↦ blaschkePhaseFactor a (s + 2 * Real.pi)).sum =
          (B.map fun a ↦ blaschkePhaseFactor a s).sum + (B.card : ℝ) * (2 * Real.pi) := by
      intro B
      induction B using Multiset.induction_on with
      | empty => simp
      | cons a r ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        rw [blaschkePhaseFactor_add_two_pi, ih]
        ring
    have hcard_ne : (A.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne)
    rw [blaschkeBoundaryPhase_def, blaschkeBoundaryPhase_def, hsum A]
    field_simp [hcard_ne]
    ring
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : t + 2 * Real.pi * ((k + 1 : ℤ) : ℝ) =
        (t + 2 * Real.pi * ((k : ℤ) : ℝ)) + 2 * Real.pi := by
      push_cast
      ring
    rw [h1, hstep, ih]
    push_cast
    ring
  | pred k ih =>
    have h1 : t + 2 * Real.pi * ((-k : ℤ) : ℝ) =
        (t + 2 * Real.pi * ((-k - 1 : ℤ) : ℝ)) + 2 * Real.pi := by
      push_cast
      ring
    have h2 := hstep (t + 2 * Real.pi * ((-k - 1 : ℤ) : ℝ))
    rw [← h1, ih] at h2
    linarith

/-- Surjectivity of `Complex.blaschkeBoundaryPhase u A` onto $\mathbb{R}$. -/
theorem surjective_blaschkeBoundaryPhase (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    Surjective (blaschkeBoundaryPhase u A) := by
  intro y
  set f := blaschkeBoundaryPhase u A
  have hf_cont : Continuous f := (contDiff_blaschkeBoundaryPhase u hA).continuous
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  set m : ℤ := ⌊(y - f 0) / (2 * Real.pi)⌋
  have hm_le : (m : ℝ) ≤ (y - f 0) / (2 * Real.pi) := Int.floor_le _
  have hm_lt : (y - f 0) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hfa : f (2 * Real.pi * (m : ℝ)) ≤ y := by
    have h0 := blaschkeBoundaryPhase_add_two_pi_mul_int u hne 0 m
    rw [zero_add] at h0
    dsimp [f]
    rw [h0]
    have := (le_div_iff₀ h2pi).mp hm_le
    linarith
  have hfb : y ≤ f (2 * Real.pi * ((m + 1 : ℤ) : ℝ)) := by
    have h0 := blaschkeBoundaryPhase_add_two_pi_mul_int u hne 0 (m + 1)
    rw [zero_add] at h0
    dsimp [f]
    rw [h0]
    have := (div_lt_iff₀ h2pi).mp hm_lt
    push_cast at *
    linarith
  have hab : 2 * Real.pi * (m : ℝ) ≤ 2 * Real.pi * ((m + 1 : ℤ) : ℝ) := by
    push_cast
    nlinarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hf_cont.continuousOn ⟨hfa, hfb⟩
  exact ⟨t, ht⟩

/-- Exponential boundary identity
$\exp\bigl(i \, \lvert A \rvert \, \beta_{u, A}(t)\bigr) = B_{u, A}(e^{it})$. -/
theorem exp_card_mul_blaschkeBoundaryPhase_mul_I (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (t : ℝ) :
    Complex.exp ((A.card : ℂ) * (blaschkeBoundaryPhase u A t : ℂ) * Complex.I) =
      blaschkeProduct u A (Complex.exp ((t : ℂ) * Complex.I)) := by
  have hcard_ne : (A.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne)
  have hphase : (A.card : ℂ) * (blaschkeBoundaryPhase u A t : ℂ) * Complex.I =
      (Complex.arg (u : ℂ) : ℂ) * Complex.I +
        ((A.map fun a ↦ blaschkePhaseFactor a t).sum : ℝ) * Complex.I := by
    rw [blaschkeBoundaryPhase_def]
    push_cast
    field_simp [hcard_ne]
  rw [hphase, Complex.exp_add]
  have hu : Complex.exp ((Complex.arg (u : ℂ) : ℂ) * Complex.I) = (u : ℂ) := by
    rw [Complex.exp_arg_mul_I (Circle.coe_ne_zero u), Circle.norm_coe]
    simp
  rw [hu, blaschkeProduct_def]
  congr 1
  have hprod : ∀ B : Multiset ℂ, IsUnitDiscBlaschkeZeros B →
      Complex.exp (((B.map fun a ↦ blaschkePhaseFactor a t).sum : ℝ) * Complex.I) =
        (B.map fun a ↦ blaschkeFactor a (Complex.exp ((t : ℂ) * Complex.I))).prod := by
    intro B hB
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [isUnitDiscBlaschkeZeros_cons] at hB
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Complex.ofReal_add,
        add_mul, Complex.exp_add]
      rw [exp_blaschkePhaseFactor_mul_I hB.1 t, ih hB.2]
  exact hprod A hA

/-- The order isomorphism $\beta_{u, A} \colon \mathbb{R} \xrightarrow{\sim} \mathbb{R}$ for
nonempty unit-disc Blaschke zeros $A$. -/
noncomputable def blaschkeBoundaryPhaseOrderIso (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (blaschkeBoundaryPhase u A)
    (strictMono_blaschkeBoundaryPhase u hA hne) (surjective_blaschkeBoundaryPhase u hA hne)

/-- Forward evaluation of `Complex.blaschkeBoundaryPhaseOrderIso`. -/
@[simp]
theorem blaschkeBoundaryPhaseOrderIso_apply (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (t : ℝ) :
    blaschkeBoundaryPhaseOrderIso u hA hne t = blaschkeBoundaryPhase u A t := rfl

/-- Left inverse identity for `Complex.blaschkeBoundaryPhaseOrderIso`. -/
@[simp]
theorem blaschkeBoundaryPhaseOrderIso_symm_apply_self (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (t : ℝ) :
    (blaschkeBoundaryPhaseOrderIso u hA hne).symm (blaschkeBoundaryPhase u A t) = t :=
  (blaschkeBoundaryPhaseOrderIso u hA hne).symm_apply_apply t

/-- Right inverse identity for `Complex.blaschkeBoundaryPhaseOrderIso`. -/
@[simp]
theorem blaschkeBoundaryPhaseOrderIso_self_symm_apply (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (y : ℝ) :
    blaschkeBoundaryPhase u A ((blaschkeBoundaryPhaseOrderIso u hA hne).symm y) = y :=
  (blaschkeBoundaryPhaseOrderIso u hA hne).apply_symm_apply y

/-- Smoothness ($C^\infty$) of the inverse boundary phase $\beta_{u, A}^{-1}$ on $\mathbb{R}$. -/
theorem contDiff_blaschkeBoundaryPhaseOrderIso_symm (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    ContDiff ℝ ⊤ (blaschkeBoundaryPhaseOrderIso u hA hne).symm := by
  set f := blaschkeBoundaryPhase u A
  set e := blaschkeBoundaryPhaseOrderIso u hA hne
  rw [contDiff_iff_contDiffAt]
  intro y
  set x := e.symm y
  have hf_at : ContDiffAt ℝ ⊤ f x := (contDiff_blaschkeBoundaryPhase u hA).contDiffAt
  have hf_deriv : HasDerivAt f (deriv f x) x :=
    (hf_at.differentiableAt (by decide)).hasDerivAt
  have hf_strict : HasStrictDerivAt f (deriv f x) x :=
    hf_at.hasStrictDerivAt hf_deriv (by decide)
  have hderiv_ne : deriv f x ≠ 0 := (deriv_blaschkeBoundaryPhase_pos u hA hne x).ne'
  let φ : OpenPartialHomeomorph ℝ ℝ :=
    (hf_strict.hasStrictFDerivAt_equiv hderiv_ne).toOpenPartialHomeomorph f
  have hφ_coe : (φ : ℝ → ℝ) = f := HasStrictFDerivAt.toOpenPartialHomeomorph_coe _
  have hx_src : x ∈ φ.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hfx : f x = y := e.apply_symm_apply y
  have hy_tgt : y ∈ φ.target := by
    rw [← hfx, ← hφ_coe]
    exact φ.map_source hx_src
  have hy_symm : φ.symm y = x := by
    rw [← hfx, ← hφ_coe]
    exact φ.left_inv hx_src
  have hφ_deriv : HasDerivAt φ (deriv f x) (φ.symm y) := by
    rw [hy_symm, hφ_coe]
    exact hf_deriv
  have hφ_cd : ContDiffAt ℝ ⊤ φ (φ.symm y) := by
    rw [hy_symm, hφ_coe]
    exact hf_at
  have hg_at : ContDiffAt ℝ ⊤ φ.symm y :=
    φ.contDiffAt_symm_deriv hderiv_ne hy_tgt hφ_deriv hφ_cd
  refine hg_at.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_target.mem_nhds hy_tgt] with z hz
  have hfz : f (φ.symm z) = z := by
    rw [← hφ_coe]
    exact φ.right_inv hz
  calc e.symm z = e.symm (f (φ.symm z)) := by rw [hfz]
    _ = φ.symm z := e.symm_apply_apply (φ.symm z)

/-- The $k$-th boundary inverse angle $\tau_{u, A, k}(t) := \beta_{u, A}^{-1}((t + 2\pi k)/n)$. -/
noncomputable def blaschkeBoundaryAngle (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) : ℝ :=
  (blaschkeBoundaryPhaseOrderIso u hA hne).symm ((t + 2 * Real.pi * (k : ℝ)) / (A.card : ℝ))

/-- Definitional unfolding of `Complex.blaschkeBoundaryAngle`. -/
theorem blaschkeBoundaryAngle_def (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) :
    blaschkeBoundaryAngle u hA hne k t =
      (blaschkeBoundaryPhaseOrderIso u hA hne).symm
        ((t + 2 * Real.pi * (k : ℝ)) / (A.card : ℝ)) := rfl

/-- The $k$-th smooth boundary inverse branch $\varphi_{u, A, k}(t) := \exp(i \tau_{u, A, k}(t))$
on $S^1$. -/
noncomputable def blaschkeBoundaryBranch (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) : ℂ :=
  Complex.exp ((blaschkeBoundaryAngle u hA hne k t : ℂ) * Complex.I)

/-- Definitional unfolding of `Complex.blaschkeBoundaryBranch`. -/
theorem blaschkeBoundaryBranch_def (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) :
    blaschkeBoundaryBranch u hA hne k t =
      Complex.exp ((blaschkeBoundaryAngle u hA hne k t : ℂ) * Complex.I) := rfl

/-- Smoothness ($C^\infty$) of `Complex.blaschkeBoundaryAngle u hA hne k` on $\mathbb{R}$. -/
theorem contDiff_blaschkeBoundaryAngle (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) :
    ContDiff ℝ ⊤ (blaschkeBoundaryAngle u hA hne k) :=
  (contDiff_blaschkeBoundaryPhaseOrderIso_symm u hA hne).comp
    ((contDiff_id.add contDiff_const).div_const _)

/-- Smoothness ($C^\infty$) of `Complex.blaschkeBoundaryBranch u hA hne k` on $\mathbb{R}$. -/
theorem contDiff_blaschkeBoundaryBranch (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) :
    ContDiff ℝ ⊤ (blaschkeBoundaryBranch u hA hne k) :=
  Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_blaschkeBoundaryAngle u hA hne k)).mul
      contDiff_const)

/-- Every boundary inverse branch takes values on the unit circle $S^1$. -/
theorem norm_blaschkeBoundaryBranch_eq_one (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) :
    ‖blaschkeBoundaryBranch u hA hne k t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Right-inverse identity $B_{u, A}(\varphi_{u, A, k}(t)) = e^{it}$ for every branch index $k$. -/
theorem blaschkeProduct_blaschkeBoundaryBranch (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) :
    blaschkeProduct u A (blaschkeBoundaryBranch u hA hne k t) =
      Complex.exp ((t : ℂ) * Complex.I) := by
  rw [blaschkeBoundaryBranch_def, ← exp_card_mul_blaschkeBoundaryPhase_mul_I u hA hne,
    blaschkeBoundaryAngle_def, blaschkeBoundaryPhaseOrderIso_self_symm_apply]
  have hcard_ne : (A.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne)
  have hexp : (A.card : ℂ) * (((t + 2 * Real.pi * (k : ℝ)) / (A.card : ℝ) : ℝ) : ℂ) * Complex.I =
      (t : ℂ) * Complex.I + (k : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hcard_ne]
  rw [hexp, Complex.exp_add, exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- Ordering of boundary inverse angles within a single $2\pi$-fundamental period:
$0 \le \tau_{u, A, k}(t) - \tau_{u, A, 0}(t) < 2\pi$. -/
theorem blaschkeBoundaryAngle_sub_zero_mem_Ico (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) :
    blaschkeBoundaryAngle u hA hne k t -
        blaschkeBoundaryAngle u hA hne ⟨0, Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hne)⟩ t ∈
      Ico (0 : ℝ) (2 * Real.pi) := by
  set e := blaschkeBoundaryPhaseOrderIso u hA hne
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hne))
  have hcard_ne : (A.card : ℝ) ≠ 0 := hcard_pos.ne'
  refine ⟨sub_nonneg.mpr (e.symm.monotone ?_), ?_⟩
  · gcongr
    exact Nat.cast_nonneg _
  · have hshift : e.symm (t / (A.card : ℝ)) + 2 * Real.pi =
        e.symm ((t + 2 * Real.pi * (A.card : ℝ)) / (A.card : ℝ)) := by
      apply e.injective
      change blaschkeBoundaryPhase u A (e.symm (t / (A.card : ℝ)) + 2 * Real.pi) =
        blaschkeBoundaryPhase u A (e.symm ((t + 2 * Real.pi * (A.card : ℝ)) / (A.card : ℝ)))
      have h1 := blaschkeBoundaryPhase_add_two_pi_mul_int u hne (e.symm (t / (A.card : ℝ))) 1
      simp only [Int.cast_one, mul_one] at h1
      rw [h1, blaschkeBoundaryPhaseOrderIso_self_symm_apply,
        blaschkeBoundaryPhaseOrderIso_self_symm_apply]
      field_simp [hcard_ne]
    rw [sub_lt_iff_lt_add']
    dsimp [blaschkeBoundaryAngle]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [hshift]
    refine e.symm.strictMono (div_lt_div_of_pos_right ?_ hcard_pos)
    have hk : ((k : ℕ) : ℝ) < (A.card : ℝ) := Nat.cast_lt.mpr k.isLt
    nlinarith [Real.two_pi_pos]

/-- Bijection of the $\lvert A \rvert$ boundary inverse branches $k \mapsto \varphi_{u, A, k}(t)$
onto the boundary fiber $\{z \in \mathbb{C} \mid B_{u, A}(z) = e^{it}\}$. -/
theorem bijOn_blaschkeBoundaryBranch (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (t : ℝ) :
    BijOn (fun k : Fin A.card ↦ blaschkeBoundaryBranch u hA hne k t) univ
      {z : ℂ | blaschkeProduct u A z = Complex.exp ((t : ℂ) * Complex.I)} := by
  refine ⟨fun k _ ↦ blaschkeProduct_blaschkeBoundaryBranch u hA hne k t, ?_, ?_⟩
  · intro k₁ _ k₂ _ heq
    dsimp only at heq
    have hdiff_int : ∃ m : ℤ,
        blaschkeBoundaryAngle u hA hne k₁ t - blaschkeBoundaryAngle u hA hne k₂ t =
          m * (2 * Real.pi) := by
      rw [blaschkeBoundaryBranch_def, blaschkeBoundaryBranch_def, Complex.exp_eq_exp_iff_exists_int]
        at heq
      obtain ⟨m, hm⟩ := heq
      refine ⟨m, ?_⟩
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hm' : ((blaschkeBoundaryAngle u hA hne k₁ t : ℂ) -
          (blaschkeBoundaryAngle u hA hne k₂ t : ℂ)) * Complex.I =
          ((m : ℂ) * (2 * Real.pi)) * Complex.I := by
        calc ((blaschkeBoundaryAngle u hA hne k₁ t : ℂ) -
              (blaschkeBoundaryAngle u hA hne k₂ t : ℂ)) * Complex.I
            = (blaschkeBoundaryAngle u hA hne k₁ t : ℂ) * Complex.I -
              (blaschkeBoundaryAngle u hA hne k₂ t : ℂ) * Complex.I := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) :=
            sub_eq_iff_eq_add.mpr (hm.trans (add_comm _ _))
          _ = ((m : ℂ) * (2 * Real.pi)) * Complex.I := by ring
      have hreal := mul_right_cancel₀ hI hm'
      exact_mod_cast hreal
    obtain ⟨m, hm⟩ := hdiff_int
    have h0₁ := blaschkeBoundaryAngle_sub_zero_mem_Ico u hA hne k₁ t
    have h0₂ := blaschkeBoundaryAngle_sub_zero_mem_Ico u hA hne k₂ t
    have hlt1 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [h0₁.2, h0₂.1]
    have hgt1 : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith [h0₁.1, h0₂.2]
    have hm_lt : m < 1 := by exact_mod_cast (mul_lt_mul_iff_of_pos_right Real.two_pi_pos).mp hlt1
    have hm_gt : -1 < m := by exact_mod_cast (mul_lt_mul_iff_of_pos_right Real.two_pi_pos).mp hgt1
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hm
    have he_inj := (blaschkeBoundaryPhaseOrderIso u hA hne).symm.injective hm
    have hcard_ne : (A.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne)
    have hk_eq : ((k₁ : ℕ) : ℝ) = ((k₂ : ℕ) : ℝ) := by
      have hmul := congr_arg (fun x : ℝ ↦ x * (A.card : ℝ)) he_inj
      change (t + 2 * Real.pi * (k₁ : ℝ)) / (A.card : ℝ) * (A.card : ℝ) =
        (t + 2 * Real.pi * (k₂ : ℝ)) / (A.card : ℝ) * (A.card : ℝ) at hmul
      rw [div_mul_cancel₀ _ hcard_ne, div_mul_cancel₀ _ hcard_ne] at hmul
      exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    exact Fin.ext (Nat.cast_injective hk_eq)
  · intro z hz
    rw [mem_ofPred_eq] at hz
    have hnorm_z : ‖z‖ = 1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have h1 := norm_blaschkeProduct_lt_one u hA hne (mem_ball_zero_iff.mpr hlt)
        rw [hz, Complex.norm_exp_ofReal_mul_I] at h1
        exact lt_irrefl 1 h1
      · have hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1 := by
          intro a ha hmul
          have hQ0 : (blaschkeDenom A).eval z = 0 := by
            by_contra hQne
            exact eval_blaschkeDenom_ne_zero_iff.mp hQne a ha hmul
          rw [blaschkeProduct_eq_eval_div_eval, hQ0, div_zero] at hz
          exact Complex.exp_ne_zero _ hz.symm
        have h1 := one_lt_norm_blaschkeProduct u hA hne hgt hden
        rw [hz, Complex.norm_exp_ofReal_mul_I] at h1
        exact lt_irrefl 1 h1
    set θ : ℝ := Complex.arg z
    have hz_exp : Complex.exp ((θ : ℂ) * Complex.I) = z := by
      rw [Complex.exp_arg_mul_I (norm_ne_zero_iff.mp (hnorm_z ▸ one_ne_zero)), hnorm_z]
      simp
    have hexp_eq : Complex.exp ((A.card : ℂ) * (blaschkeBoundaryPhase u A θ : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      rw [exp_card_mul_blaschkeBoundaryPhase_mul_I u hA hne θ, hz_exp, hz]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨m, hm⟩ := hexp_eq
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hm_real : (A.card : ℝ) * blaschkeBoundaryPhase u A θ = t + m * (2 * Real.pi) := by
      have hm' : ((A.card : ℂ) * (blaschkeBoundaryPhase u A θ : ℂ)) * Complex.I =
          ((t : ℂ) + (m : ℂ) * (2 * Real.pi)) * Complex.I := by
        calc ((A.card : ℂ) * (blaschkeBoundaryPhase u A θ : ℂ)) * Complex.I
            = (A.card : ℂ) * (blaschkeBoundaryPhase u A θ : ℂ) * Complex.I := by ring
          _ = (t : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = ((t : ℂ) + (m : ℂ) * (2 * Real.pi)) * Complex.I := by ring
      have hrc := mul_right_cancel₀ hI hm'
      exact_mod_cast hrc
    have hcard_pos : 0 < A.card := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hne)
    set q : ℤ := m / (A.card : ℤ)
    set r : ℤ := m % (A.card : ℤ)
    have hr_nonneg : 0 ≤ r :=
      Int.emod_nonneg m (Int.natCast_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne))
    have hr_lt : r < (A.card : ℤ) := Int.emod_lt_of_pos m (Int.ofNat_lt.mpr hcard_pos)
    refine ⟨⟨r.toNat, by omega⟩, mem_univ _, ?_⟩
    dsimp only
    have hangle :
        blaschkeBoundaryAngle u hA hne ⟨r.toNat, by omega⟩ t = θ - 2 * Real.pi * (q : ℝ) := by
      apply (blaschkeBoundaryPhaseOrderIso u hA hne).injective
      change blaschkeBoundaryPhase u A (blaschkeBoundaryAngle u hA hne ⟨r.toNat, by omega⟩ t) =
        blaschkeBoundaryPhase u A (θ - 2 * Real.pi * (q : ℝ))
      rw [blaschkeBoundaryAngle_def, blaschkeBoundaryPhaseOrderIso_self_symm_apply]
      have hshift := blaschkeBoundaryPhase_add_two_pi_mul_int u hne θ (-q)
      have hsub_eq : θ + 2 * Real.pi * ((-q : ℤ) : ℝ) = θ - 2 * Real.pi * (q : ℝ) := by
        push_cast
        ring
      rw [hsub_eq] at hshift
      rw [hshift]
      have hcard_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne)
      have hm_decomp : (m : ℝ) = (A.card : ℝ) * (q : ℝ) + (r.toNat : ℝ) := by
        have hdiv : (A.card : ℤ) * q + r = m := Int.mul_ediv_add_emod m (A.card : ℤ)
        have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
        have hdiv' : (A.card : ℤ) * q + (r.toNat : ℤ) = m := by omega
        exact_mod_cast hdiv'.symm
      rw [div_eq_iff hcard_ne, add_mul, mul_comm (blaschkeBoundaryPhase u A θ), hm_real,
        hm_decomp]
      push_cast
      ring
    rw [blaschkeBoundaryBranch_def, hangle, ← hz_exp]
    have hexp_per : Complex.exp (((θ - 2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I + (-q : ℤ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      push_cast
      congr 1
      ring
    rw [hexp_per, Complex.exp_add, exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- Cyclic shift of boundary inverse branches under $t \mapsto t + 2\pi$. -/
theorem blaschkeBoundaryBranch_add_two_pi (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) (k : Fin A.card) (t : ℝ) :
    blaschkeBoundaryBranch u hA hne k (t + 2 * Real.pi) =
      if hk : (k : ℕ) + 1 < A.card then
        blaschkeBoundaryBranch u hA hne ⟨(k : ℕ) + 1, hk⟩ t
      else
        blaschkeBoundaryBranch u hA hne
          ⟨0, Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hne)⟩ t := by
  split_ifs with hk
  · dsimp [blaschkeBoundaryBranch, blaschkeBoundaryAngle]
    congr 3
    push_cast
    ring_nf
  · have hlast : (k : ℕ) + 1 = A.card := by omega
    have hangle : blaschkeBoundaryAngle u hA hne k (t + 2 * Real.pi) =
        blaschkeBoundaryAngle u hA hne
          ⟨0, Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hne)⟩ t + 2 * Real.pi := by
      apply (blaschkeBoundaryPhaseOrderIso u hA hne).injective
      change blaschkeBoundaryPhase u A (blaschkeBoundaryAngle u hA hne k (t + 2 * Real.pi)) =
        blaschkeBoundaryPhase u A
          (blaschkeBoundaryAngle u hA hne
            ⟨0, Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hne)⟩ t + 2 * Real.pi)
      rw [blaschkeBoundaryAngle_def, blaschkeBoundaryPhaseOrderIso_self_symm_apply]
      have h1 := blaschkeBoundaryPhase_add_two_pi_mul_int u hne
        (blaschkeBoundaryAngle u hA hne
          ⟨0, Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hne)⟩ t) 1
      simp only [Int.cast_one, mul_one] at h1
      rw [h1, blaschkeBoundaryAngle_def, blaschkeBoundaryPhaseOrderIso_self_symm_apply]
      have hcard_ne : (A.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mt Multiset.card_eq_zero.mp hne)
      have hlast_real : ((k : ℕ) : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hlast
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [div_eq_iff hcard_ne, add_mul, div_mul_cancel₀ _ hcard_ne]
      nlinarith [Real.pi_pos]
    rw [blaschkeBoundaryBranch_def, hangle, blaschkeBoundaryBranch_def]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Monomial specialization: for $u = 1$ and $A = \mathrm{replicate}(d, 0)$ ($d \ne 0$),
$\beta_{1, A}(t) = t$ and $\varphi_{1, A, k}(t) = e^{i(t + 2\pi k)/d}$. -/
theorem blaschkeBoundaryPhase_one_replicate_zero {d : ℕ} (hd : d ≠ 0) (t : ℝ) :
    blaschkeBoundaryPhase 1 (Multiset.replicate d 0) t = t := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [blaschkeBoundaryPhase_def, Circle.coe_one, Complex.arg_one, zero_add,
    Multiset.map_replicate, blaschkePhaseFactor_zero, Multiset.sum_replicate,
    Multiset.card_replicate, nsmul_eq_mul, mul_div_cancel_left₀ _ hd_ne]

/-- Monomial specialization of the boundary inverse branches for
$B_{1, \{0, \dots, 0\}}(z) = z^d$. -/
theorem blaschkeBoundaryBranch_one_replicate_zero {d : ℕ} (hd : d ≠ 0)
    (hA : IsUnitDiscBlaschkeZeros (Multiset.replicate d 0))
    (hne : (Multiset.replicate d (0 : ℂ)) ≠ 0) (k : Fin (Multiset.replicate d (0 : ℂ)).card)
    (t : ℝ) :
    blaschkeBoundaryBranch 1 hA hne k t =
      Complex.exp (((t + 2 * Real.pi * (k : ℝ)) / (d : ℝ) : ℂ) * Complex.I) := by
  have hangle : blaschkeBoundaryAngle 1 hA hne k t = (t + 2 * Real.pi * (k : ℝ)) / (d : ℝ) := by
    apply (blaschkeBoundaryPhaseOrderIso 1 hA hne).injective
    change blaschkeBoundaryPhase 1 (Multiset.replicate d 0) (blaschkeBoundaryAngle 1 hA hne k t) =
      blaschkeBoundaryPhase 1 (Multiset.replicate d 0) ((t + 2 * Real.pi * (k : ℝ)) / (d : ℝ))
    rw [blaschkeBoundaryAngle_def, blaschkeBoundaryPhaseOrderIso_self_symm_apply,
      blaschkeBoundaryPhase_one_replicate_zero hd]
    simp
  rw [blaschkeBoundaryBranch_def, hangle]
  push_cast
  rfl

end BoundaryPhaseLifting

end Complex

end
