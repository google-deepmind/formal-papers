module

public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.AnalyticOrder

import PaperLib.Analysis.Analytic.Complexification
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Analytic.ConstantOrder.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import TauCeti.Analysis.Polynomial.Puiseux.Multiplicity
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Local Real Analytic Branch Continuation for Two-Variable Polynomial Systems

Local real analytic branch continuation at regular real common zeros `(x₀, y₀) ∈ S × ℝ²` of a
two-variable polynomial system `(f, g)` admitting a nonzero generalized discriminant `D` of
constant ambient order along a `dim`-dimensional real analytic submanifold `S ⊆ ℝ^d`.

## Main declarations

- `exists_analyticAt_complex_add_smul_eq_pow_mul_of_analyticAmbientOrderAt_eq`
  (in `PaperLib.AlgebraicGeometry`): a real analytic function with constant finite ambient order
  along a real analytic parametrization `φ` admits a real transverse direction along which its
  complexification factors as `t ^ m * u(w, t)` with `u` holomorphic and nonvanishing.
- `PaperLib.AlgebraicGeometry.exists_local_analytic_real_branch_of_pderiv_ne_zero`:
  at any regular real common zero `(x₀, y₀)` of `(f, g)` over an order-invariant real analytic
  submanifold `S` for a nonzero generalized discriminant `D`, there is a unique real analytic
  branch `θ` through `(x₀, y₀)` capturing all complex common zeros in a neighborhood of `y₀`
  above `S` with constant local complex intersection multiplicity.

## References

* James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu, *Iterated Resultants and
  Rational Functions in Real Quantifier Elimination*, arXiv:2312.16210 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open AlgebraicGeometry Filter Function Metric Polynomial Set Topology

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Transverse Complex Power-Times-Unit Factorization from Constant Ambient Order -/

section TransverseFactorization

private lemma iteratedDeriv_curry_right_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {G : E × ℂ → ℂ} {w : E} (hG : AnalyticAt ℂ G (w, 0)) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ G (w, t)) 0 =
      iteratedFDeriv ℂ k G (w, 0) (fun _ ↦ ((0 : E), (1 : ℂ))) := by
  obtain ⟨p, r, hp⟩ := hG
  let L : ℂ →L[ℂ] E × ℂ := ContinuousLinearMap.inr ℂ E ℂ
  have h0 : HasFPowerSeriesAt (fun z ↦ G ((w, 0) + z)) p (L 0) := by
    rw [map_zero]
    convert hp.hasFPowerSeriesAt.comp_sub (-(w, (0 : ℂ))) using 1
    · ext z; rw [sub_neg_eq_add, add_comm]
    · rw [add_neg_cancel]
  obtain ⟨r', hline⟩ := h0.compContinuousLinearMap
  have hfn : ((fun z ↦ G ((w, 0) + z)) ∘ ⇑L) = fun t : ℂ ↦ G (w, t) := by
    funext t; simp [L]
  rw [hfn] at hline
  have hq : (p.compContinuousLinearMap L) k (fun _ ↦ 1) = p k (fun _ ↦ ((0 : E), (1 : ℂ))) := by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]; congr 1
  have h1 := hline.factorial_smul (1 : ℂ) k
  have h2 := hp.factorial_smul ((0 : E), (1 : ℂ)) k
  rw [hq, h2, ← iteratedDeriv_eq_iteratedFDeriv] at h1
  exact h1.symm

private lemma analyticAt_ofReal_pi {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    AnalyticAt ℝ (fun u : ι → ℝ ↦ fun j ↦ (u j : ℂ)) a :=
  analyticAt_pi_iff.2 fun j ↦
    (Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).analyticAt a)

private lemma analyticOrderAt_ofReal_comp {f : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a) :
    analyticOrderAt (fun t : ℝ ↦ (f t : ℂ)) a = analyticOrderAt f a :=
  ((Complex.ofRealCLM.analyticAt _).comp hf).analyticOrderAt_eq_of_isTheta hf <|
    Asymptotics.IsTheta.of_norm_eventuallyEq_norm (.of_forall fun t ↦ by simp)

/-- If a real analytic function `Δ` has constant finite ambient analytic order `m` along a real
analytic parametrization `φ` near `a`, then for any holomorphic extensions `Δc` and `Φ` of `Δ`
and `φ` there exists a real direction `v` along which `Δc (Φ w + t • v)` factors as
`t ^ m * u (w, t)` with `u` holomorphic and nonvanishing at `(a, 0)`. -/
theorem exists_analyticAt_complex_add_smul_eq_pow_mul_of_analyticAmbientOrderAt_eq
    {d dim : ℕ} {Δ : (Fin d → ℝ) → ℝ} {Δc : (Fin d → ℂ) → ℂ}
    {φ : (Fin dim → ℝ) → Fin d → ℝ} {Φ : (Fin dim → ℂ) → Fin d → ℂ}
    {a : Fin dim → ℝ} {m : ℕ}
    (hΔ : AnalyticAt ℝ Δ (φ a))
    (hΔc : AnalyticAt ℂ Δc (fun i ↦ (φ a i : ℂ)))
    (hΔ_real : ∀ᶠ x in 𝓝 (φ a), Δc (fun i ↦ (x i : ℂ)) = (Δ x : ℂ))
    (hφ : AnalyticAt ℝ φ a)
    (hΦ : AnalyticAt ℂ Φ (fun j ↦ (a j : ℂ)))
    (hΦ_real : ∀ᶠ u in 𝓝 a, Φ (fun j ↦ (u j : ℂ)) = fun i ↦ (φ u i : ℂ))
    (hm : ∀ᶠ u in 𝓝 a, analyticAmbientOrderAt Δ (φ u) = (m : ℕ∞)) :
    ∃ (v : Fin d → ℝ) (u : (Fin dim → ℂ) × ℂ → ℂ),
      AnalyticAt ℂ u ((fun j ↦ (a j : ℂ)), 0) ∧
      u ((fun j ↦ (a j : ℂ)), 0) ≠ 0 ∧
      ∀ᶠ z in 𝓝 ((fun j ↦ (a j : ℂ)), (0 : ℂ)),
        Δc (Φ z.1 + z.2 • (fun i ↦ (v i : ℂ))) = z.2 ^ m * u z := by
  have hma : analyticAmbientOrderAt Δ (φ a) = (m : ℕ∞) := hm.self_of_nhds
  obtain ⟨v, hv⟩ : ∃ v : Fin d → ℝ, analyticOrderAt (fun t : ℝ ↦ Δ (φ a + t • v)) 0 = (m : ℕ∞) := by
    have hiInf : ⨅ v : Fin d → ℝ, analyticOrderAt (fun t : ℝ ↦ Δ (φ a + t • v)) 0 = (m : ℕ∞) :=
      (analyticAmbientOrderAt_eq_iInf_analyticOrderAt hΔ).symm.trans hma
    by_contra! hne
    have hle := (le_iInf fun v ↦ Order.add_one_le_of_lt (lt_of_le_of_ne
      (hiInf ▸ iInf_le _ v) (hne v).symm)).trans_eq hiInf
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at hle; omega
  let ac : Fin dim → ℂ := fun j ↦ (a j : ℂ); let vc : Fin d → ℂ := fun i ↦ (v i : ℂ)
  let G : (Fin dim → ℂ) × ℂ → ℂ := fun z ↦ Δc (Φ z.1 + z.2 • vc)
  have hG : AnalyticAt ℂ G (ac, 0) :=
    hΔc.comp_of_eq ((hΦ.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const))
      (by simp [ac, hΦ_real.self_of_nhds])
  let ck : ℕ → (Fin dim → ℂ) → ℂ := fun k w ↦ iteratedDeriv k (fun t : ℂ ↦ G (w, t)) 0
  have hck_an (k : ℕ) : AnalyticAt ℂ (ck k) ac := by
    obtain ⟨r, hr, hball⟩ := hG.exists_ball_analyticOnNhd
    let ev : (((Fin dim → ℂ) × ℂ) [×k]→L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ (Fin dim → ℂ) × ℂ) ℂ
        (fun _ ↦ ((0 : Fin dim → ℂ), (1 : ℂ)))
    refine ((ev.analyticAt _).comp
      (((hball.iteratedFDeriv k) (ac, 0) (Metric.mem_ball_self hr)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl)).congr ?_
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      hG.eventually_analyticAt] with w hw
    exact (iteratedDeriv_curry_right_eq_iteratedFDeriv hw k).symm
  have hG_real_pt : Tendsto (fun u : Fin dim → ℝ ↦ ((fun j ↦ (u j : ℂ)), (0 : ℂ)))
      (𝓝 a) (𝓝 (ac, 0)) :=
    ((analyticAt_ofReal_pi a).continuousAt.prodMk continuousAt_const).tendsto
  have hline_ord : ∀ᶠ u in 𝓝 a,
      analyticOrderAt (fun t : ℂ ↦ G ((fun j ↦ (u j : ℂ)), t)) 0 =
        analyticOrderAt (fun t : ℝ ↦ Δ (φ u + t • v)) 0 := by
    filter_upwards [hΦ_real, hφ.continuousAt.eventually (eventually_eventually_nhds.2 hΔ_real),
      hφ.continuousAt.eventually hΔ.eventually_analyticAt,
      hG_real_pt.eventually hG.eventually_analyticAt] with u huΦ huΔreal huΔan huGan
    have hΔu : AnalyticAt ℝ (fun t : ℝ ↦ Δ (φ u + t • v)) 0 :=
      huΔan.comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)
    have hline_eq : (fun t : ℝ ↦ G ((fun j ↦ (u j : ℂ)), (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ (Δ (φ u + t • v) : ℂ) := by
      have hT : Tendsto (fun t : ℝ ↦ φ u + t • v) (𝓝 0) (𝓝 (φ u)) := by
        have hcont : Continuous (fun t : ℝ ↦ φ u + t • v) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using hcont.tendsto (0 : ℝ)
      filter_upwards [hT.eventually huΔreal] with t ht
      dsimp only [G]
      rw [show Φ (fun j ↦ (u j : ℂ)) + (t : ℂ) • vc = fun i ↦ ((φ u + t • v) i : ℂ) by
        ext i; simp [huΦ, vc], ht]
    have hGu0 : AnalyticAt ℂ (fun t : ℂ ↦ G ((fun j ↦ (u j : ℂ)), t)) ((0 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_zero] using huGan.curry_right
    rw [← Complex.ofReal_zero, ← hGu0.analyticOrderAt_comp_ofReal, analyticOrderAt_congr hline_eq,
      analyticOrderAt_ofReal_comp hΔu]
  have hck_zero (k : Fin m) : ∀ᶠ w in 𝓝 ac, ck k w = 0 := by
    refine (hck_an k).eventually_eq_zero_of_eventually_real ?_
    filter_upwards [hm, hline_ord, hφ.continuousAt.eventually hΔ.eventually_analyticAt,
      hG_real_pt.eventually hG.eventually_analyticAt] with u hmu hord huΔan huGan
    have hle : (m : ℕ∞) ≤ analyticOrderAt (fun t : ℂ ↦ G ((fun j ↦ (u j : ℂ)), t)) 0 := by
      rw [hord, ← hmu, analyticAmbientOrderAt_eq_iInf_analyticOrderAt huΔan]; exact iInf_le _ v
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero huGan.curry_right).1 hle k k.isLt
  have hcm_ne : ck m ac ≠ 0 :=
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hG.curry_right).1
      (hline_ord.self_of_nhds.trans hv)).2
  have horder : ∀ᶠ w in 𝓝 ac, analyticOrderAt (fun t : ℂ ↦ G (w, t)) 0 = (m : ℕ∞) := by
    filter_upwards [(hck_an m).continuousAt.eventually_ne hcm_ne,
      Filter.eventually_all.2 hck_zero, hG.eventually_analyticAt_curry_right] with w hwm hw0 hwG
    exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hwG).2 ⟨fun k hk ↦ hw0 ⟨k, hk⟩, hwm⟩
  obtain ⟨u, hu, hu0, heq⟩ := hG.eventually_analyticOrderAt_eq_natCast_iff.1 horder
  exact ⟨v, u, hu, hu0, by simpa only [G, vc, sub_zero, smul_eq_mul] using heq⟩

end TransverseFactorization

/-! ### 2. Converse of Walker's Plane-Curve Multiplicity Theorem -/

section ConverseWalker

private lemma eval_mvPoly_zero_eq_zero_of_isRelPrime_poly {F₁ G₁ : MvPolynomial (Fin 2) ℂ}
    (hrel : IsRelPrime F₁ G₁) (hF₁ : F₁ ≠ 0) (j : Fin 2) :
    ∃ (A B : MvPolynomial (Fin 2) ℂ) (p : ℂ[X]), p ≠ 0 ∧
      A * F₁ + B * G₁ = Polynomial.aeval (MvPolynomial.X j) p := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap (1 : Fin 2) j
  let e₁ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 1) ℂ) :=
    (MvPolynomial.renameEquiv ℂ σ).trans (MvPolynomial.finSuccEquiv ℂ 1)
  let e₀ : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] ℂ[X] :=
    (MvPolynomial.finSuccEquiv ℂ 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)))
  let e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (ℂ[X]) := e₁.trans (Polynomial.mapAlgEquiv e₀)
  have he_Xj : e (MvPolynomial.X j) = Polynomial.C Polynomial.X := by
    have hσj : σ j = 1 := Equiv.swap_apply_right 1 j
    simp only [e, e₁, e₀, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X, hσj]
    rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, MvPolynomial.finSuccEquiv_X_succ]
    change (Polynomial.C (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ)).map e₀.toRingHom = _
    rw [Polynomial.map_C]; congr 1; simp [e₀, MvPolynomial.finSuccEquiv_X_zero]
  have hrel_e : IsRelPrime (e F₁) (e G₁) := fun d hd₁ hd₂ ↦ by
    have h1 : e.symm d ∣ F₁ := by simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm hd₁
    have h2 : e.symm d ∣ G₁ := by simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm hd₂
    simpa only [AlgEquiv.apply_symm_apply] using (hrel h1 h2).map e
  let K := FractionRing ℂ[X]; let ι : ℂ[X] →+* K := algebraMap ℂ[X] K
  have hsmul_C (r : ℂ[X]) (P : K[X]) : r • P = Polynomial.C (ι r) * P := by
    ext n; simp [Algebra.smul_def, ι]
  have hcop : IsCoprime ((e F₁).map ι) ((e G₁).map ι) := by
    rw [← isRelPrime_iff_isCoprime]
    intro d hd₁ hd₂; by_contra hnu
    have hd_ne : d ≠ 0 := fun h0 ↦ by
      rw [h0, zero_dvd_iff, Polynomial.map_eq_zero_iff (IsFractionRing.injective ℂ[X] K)] at hd₁
      exact hF₁ (e.injective (hd₁.trans (map_zero e).symm))
    let d_int : Polynomial (ℂ[X]) := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) d
    let c : Polynomial (ℂ[X]) := d_int.primPart
    obtain ⟨b, hb_mem, hb_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) d
    have hb_ne : ι b ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb_mem
      (IsFractionRing.injective ℂ[X] K (h0.trans (map_zero ι).symm))
    have hc_dvd_d : c.map ι ∣ d := by
      have h1 : c.map ι ∣ d_int.map ι := Polynomial.map_dvd ι (Polynomial.primPart_dvd d_int)
      rw [hb_eq, hsmul_C] at h1; obtain ⟨q, hq⟩ := h1
      refine ⟨Polynomial.C (ι b)⁻¹ * q, ?_⟩
      have hinv := congrArg (Polynomial.C (ι b)⁻¹ * ·) hq
      simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hb_ne, map_one, one_mul] at hinv
      calc d = Polynomial.C (ι b)⁻¹ * c.map ι * q := hinv
        _ = c.map ι * (Polynomial.C (ι b)⁻¹ * q) := by ring
    have hc_prim : c.IsPrimitive := Polynomial.isPrimitive_primPart d_int
    exact hnu (Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd_ne
      (hrel_e ((Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := K) hc_prim).2
          (hc_dvd_d.trans hd₁))
        ((Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := K) hc_prim).2
          (hc_dvd_d.trans hd₂))))
  obtain ⟨U, V, hUV⟩ := hcop
  let AU := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) U
  let BV := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) V
  obtain ⟨bU, hbU_mem, hbU_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) U
  obtain ⟨bV, hbV_mem, hbV_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) V
  let A : Polynomial (ℂ[X]) := Polynomial.C bV * AU
  let B : Polynomial (ℂ[X]) := Polynomial.C bU * BV
  let d_den : ℂ[X] := bU * bV
  have hAB : A * e F₁ + B * e G₁ = Polynomial.C d_den := by
    apply Polynomial.map_injective ι (IsFractionRing.injective ℂ[X] K)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      hbU_eq.trans (hsmul_C bU U), hbV_eq.trans (hsmul_C bV V), map_mul]
    calc Polynomial.C (ι bV) * (Polynomial.C (ι bU) * U) * (e F₁).map ι +
          Polynomial.C (ι bU) * (Polynomial.C (ι bV) * V) * (e G₁).map ι
        = Polynomial.C (ι bU * ι bV) * (U * (e F₁).map ι + V * (e G₁).map ι) := by
            rw [Polynomial.C_mul]; ring
      _ = Polynomial.C (ι bU * ι bV) := by rw [hUV, mul_one]
  have hC_aeval (p : ℂ[X]) : e.symm (Polynomial.C p) = Polynomial.aeval (MvPolynomial.X j) p := by
    apply e.injective; rw [AlgEquiv.apply_symm_apply]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, AlgEquiv.commutes, he_Xj]
      congr 1
  refine ⟨e.symm A, e.symm B, d_den,
    mul_ne_zero (nonZeroDivisors.ne_zero hbU_mem) (nonZeroDivisors.ne_zero hbV_mem), ?_⟩
  simpa only [map_add, map_mul, AlgEquiv.symm_apply_apply, hC_aeval] using congrArg e.symm hAB

private lemma length_loc_quotient_ne_top_of_pow_mem
    {I : Ideal (Localization.AtPrime (maximalIdealAt (0 : Fin 2 → ℂ)))} {k₀ k₁ : ℕ}
    (hk₀ : algebraMap (MvPolynomial (Fin 2) ℂ) _ (MvPolynomial.X 0 ^ k₀) ∈ I)
    (hk₁ : algebraMap (MvPolynomial (Fin 2) ℂ) _ (MvPolynomial.X 1 ^ k₁) ∈ I) :
    Module.length (Localization.AtPrime (maximalIdealAt (0 : Fin 2 → ℂ)))
      (Localization.AtPrime (maximalIdealAt (0 : Fin 2 → ℂ)) ⧸ I) ≠ ⊤ := by
  let Rloc := Localization.AtPrime (maximalIdealAt (0 : Fin 2 → ℂ))
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) Rloc
  let M := Rloc ⧸ I
  let mk : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] M :=
    (Ideal.Quotient.mkₐ ℂ I).comp (IsScalarTower.toAlgHom ℂ _ Rloc)
  have hmk_X0 : mk (MvPolynomial.X 0 ^ k₀) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hk₀
  have hmk_X1 : mk (MvPolynomial.X 1 ^ k₁) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hk₁
  have hker (t : MvPolynomial (Fin 2) ℂ) :
      t - MvPolynomial.C (MvPolynomial.eval 0 t) ∈
        Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ)) := by
    induction t using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb =>
      rw [map_add, map_add, show a + b - (MvPolynomial.C (MvPolynomial.eval 0 a) +
        MvPolynomial.C (MvPolynomial.eval 0 b)) = (a - MvPolynomial.C (MvPolynomial.eval 0 a)) +
        (b - MvPolynomial.C (MvPolynomial.eval 0 b)) by ring]
      exact Ideal.add_mem _ ha hb
    | mul_X a j _ =>
      simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ a (Ideal.subset_span (by fin_cases j <;> simp))
  have hmk_surj : Function.Surjective mk := by
    intro q; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine Localization.induction_on r fun ⟨p, s⟩ ↦ ?_
    have hs0 : MvPolynomial.eval (0 : Fin 2 → ℂ) s.val ≠ 0 :=
        mem_maximalIdealAt_iff.not.1 s.property
    let c : ℂ := MvPolynomial.eval (0 : Fin 2 → ℂ) s.val
    let s₁ : MvPolynomial (Fin 2) ℂ := s.val - MvPolynomial.C c
    obtain ⟨p₀, p₁, hp₀₁⟩ := Ideal.mem_span_pair.1 (hker s.val)
    have hs₁_nilp : mk s₁ ^ (k₀ + k₁) = 0 := by
      dsimp only [s₁, c]; rw [← hp₀₁, map_add, map_mul, map_mul, add_pow]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : k₀ ≤ i
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [mul_pow, show mk (MvPolynomial.X 0) ^ (k₀ + t) = 0 by
          rw [pow_add, ← map_pow, hmk_X0, zero_mul], mul_zero, zero_mul, zero_mul]
      · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show k₁ ≤ k₀ + k₁ - i by omega)
        rw [mul_pow, mul_pow, show mk (MvPolynomial.X 1) ^ (k₀ + k₁ - i) = 0 by
          rw [ht, pow_add, ← map_pow, hmk_X1, zero_mul], mul_zero, mul_zero, zero_mul]
    let u_poly : MvPolynomial (Fin 2) ℂ := -(MvPolynomial.C c⁻¹ * s₁)
    have hu_nilp : mk u_poly ^ (k₀ + k₁) = 0 := by
      dsimp only [u_poly]; rw [map_neg, map_mul, neg_pow, mul_pow, hs₁_nilp, mul_zero, mul_zero]
    let inv_s : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C c⁻¹ * ∑ i ∈ Finset.range (k₀ + k₁), u_poly ^ i
    have hs_inv : mk s.val * mk inv_s = 1 := by
      have hs_eq : s.val = MvPolynomial.C c * (1 - u_poly) := by
        dsimp only [u_poly, s₁]
        rw [mul_sub, mul_one, mul_neg, sub_neg_eq_add, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hs0, map_one, one_mul, add_sub_cancel]
      have hgeom : (1 - mk u_poly) * ∑ i ∈ Finset.range (k₀ + k₁), mk u_poly ^ i =
          1 - mk u_poly ^ (k₀ + k₁) := by rw [mul_comm]; exact geom_sum_mul_neg (mk u_poly) _
      have hc_inv : mk (MvPolynomial.C c) * mk (MvPolynomial.C c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hs0, map_one, map_one]
      have hinv_eq : mk inv_s =
          mk (MvPolynomial.C c⁻¹) * ∑ i ∈ Finset.range (k₀ + k₁), mk u_poly ^ i := by
        dsimp only [inv_s]; rw [map_mul, map_sum]; simp_rw [map_pow]
      rw [hs_eq, map_mul, map_sub, map_one, hinv_eq]
      calc mk (MvPolynomial.C c) * (1 - mk u_poly) *
            (mk (MvPolynomial.C c⁻¹) * ∑ i ∈ Finset.range (k₀ + k₁), mk u_poly ^ i)
          = (mk (MvPolynomial.C c) * mk (MvPolynomial.C c⁻¹)) *
            ((1 - mk u_poly) * ∑ i ∈ Finset.range (k₀ + k₁), mk u_poly ^ i) := by ring
        _ = 1 := by rw [hc_inv, hgeom, hu_nilp, sub_zero, one_mul]
    refine ⟨p * inv_s, ((IsLocalization.map_units Rloc s).map (Ideal.Quotient.mk I)).mul_left_cancel
      ?_⟩
    have hloc : φ s.val * Localization.mk p s = φ p := by
      rw [Localization.mk_eq_mk']; exact IsLocalization.mk'_spec' Rloc p s
    rw [← map_mul (Ideal.Quotient.mk I), hloc]
    change mk s.val * mk (p * inv_s) = mk p
    rw [map_mul, ← mul_assoc, mul_comm (mk s.val), mul_assoc, hs_inv, mul_one]
  classical
  have hfin_C : Module.Finite ℂ M := by
    let S_gen : Finset M :=
      (Finset.range k₀ ×ˢ Finset.range k₁).image fun ab ↦
        mk (MvPolynomial.X 0 ^ ab.1 * MvPolynomial.X 1 ^ ab.2)
    refine Module.finite_def.2 ⟨S_gen, eq_top_iff.2 fun x hx ↦ ?_⟩
    clear hx; obtain ⟨p, rfl⟩ := hmk_surj x
    induction p using MvPolynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | monomial d c =>
      rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        ← Algebra.smul_def]
      refine Submodule.smul_mem _ c ?_
      rw [show (d.prod fun j e ↦ MvPolynomial.X j ^ e : MvPolynomial (Fin 2) ℂ) =
        MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 by
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
            Fin.prod_univ_two]]
      by_cases h0 : d 0 < k₀
      · by_cases h1 : d 1 < k₁
        · exact Submodule.subset_span (Finset.mem_image.2 ⟨(d 0, d 1),
            Finset.mem_product.2 ⟨Finset.mem_range.2 h0, Finset.mem_range.2 h1⟩, rfl⟩)
        · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
          rw [ht, pow_add, map_mul, map_mul, hmk_X1, zero_mul, mul_zero]; exact Submodule.zero_mem _
      · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (not_lt.1 h0)
        rw [ht, pow_add, map_mul, map_mul, hmk_X0, zero_mul, zero_mul]; exact Submodule.zero_mem _
  have : Module.Finite ℂ M := hfin_C
  have : IsNoetherian ℂ M := inferInstance; have : IsArtinian ℂ M := inferInstance
  let emb : Submodule Rloc M ↪o Submodule ℂ M :=
    ⟨⟨Submodule.restrictScalars ℂ, Submodule.restrictScalars_injective ℂ Rloc M⟩, Iff.rfl⟩
  have hnoeth : IsNoetherian Rloc M := by
    rw [isNoetherian_iff]
    have : WellFoundedGT (Submodule ℂ M) := isNoetherian_iff.1 inferInstance
    exact emb.dual.wellFoundedLT
  exact Module.length_ne_top_iff.2
    (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨hnoeth, emb.wellFoundedLT⟩)

private lemma complexIntersectionMult_ne_top_of_analyticOrderAt_eq {F G : MvPolynomial (Fin 2) ℂ}
    {w : Fin 2 → ℂ} {m : ℕ}
    (hFz : MvPolynomial.eval w (MvPolynomial.pderiv 1 F) ≠ 0)
    {ξ : ℂ → ℂ} (hξ_an : AnalyticAt ℂ ξ (w 0)) (hξ_val : ξ (w 0) = w 1)
    (hFξ : ∀ᶠ y in 𝓝 (w 0), MvPolynomial.eval ![y, ξ y] F = 0)
    (hord : analyticOrderAt (fun y ↦ MvPolynomial.eval ![y, ξ y] G) (w 0) = (m : ℕ∞)) :
    complexIntersectionMult ![F, G] w ≠ ⊤ := by
  let τ : Fin 2 → MvPolynomial (Fin 2) ℂ := fun j ↦ MvPolynomial.X j + MvPolynomial.C (w j)
  let F₀ := MvPolynomial.aeval τ F; let G₀ := MvPolynomial.aeval τ G
  let ξ₀ : ℂ → ℂ := fun y ↦ ξ (y + w 0) - w 1
  have htr_mult : complexIntersectionMult ![F₀, G₀] 0 = complexIntersectionMult ![F, G] w := by
    rw [show ![F₀, G₀] = fun i : Fin 2 ↦ MvPolynomial.aeval τ (![F, G] i) from
      funext fun i ↦ by fin_cases i <;> rfl, complexIntersectionMult_translate, zero_add]
  rw [← htr_mult]
  have heval_shift (y z : ℂ) (Q : MvPolynomial (Fin 2) ℂ) :
      MvPolynomial.eval ![y, z] (MvPolynomial.aeval τ Q) =
        MvPolynomial.eval ![y + w 0, z + w 1] Q := by
    change MvPolynomial.aeval ![y, z] (MvPolynomial.aeval τ Q) =
      MvPolynomial.aeval ![y + w 0, z + w 1] Q
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun u ↦ MvPolynomial.aeval u Q) (funext fun j ↦ by fin_cases j <;> simp [τ])
  have hpderiv_shift (Q : MvPolynomial (Fin 2) ℂ) :
      MvPolynomial.pderiv 1 (MvPolynomial.aeval τ Q) =
        MvPolynomial.aeval τ (MvPolynomial.pderiv 1 Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ha]
      congr 1; fin_cases j <;> simp [τ]
  have hF₀z : MvPolynomial.eval 0 (MvPolynomial.pderiv 1 F₀) ≠ 0 := by
    change MvPolynomial.eval 0 (MvPolynomial.pderiv 1 (MvPolynomial.aeval τ F)) ≠ 0
    rw [hpderiv_shift, show (0 : Fin 2 →
      ℂ) = ![(0 : ℂ), 0] from funext fun j ↦ by fin_cases j <;> rfl,
      heval_shift, zero_add, zero_add, show ![w 0, w 1] =
        w from funext fun j ↦ by fin_cases j <;> rfl]
    exact hFz
  have hF₀_ne : F₀ ≠ 0 := fun h0 ↦ hF₀z (by simp [h0])
  have hξ₀_cont : ContinuousAt ξ₀ 0 :=
    (hξ_an.continuousAt.comp_of_eq (continuous_add_const (w 0)).continuousAt (zero_add _)).sub
      continuousAt_const
  have hξ₀_val : ξ₀ 0 = 0 := by simp [ξ₀, hξ_val]
  have hF₀ξ₀ : ∀ᶠ y in 𝓝 (0 : ℂ), MvPolynomial.eval ![y, ξ₀ y] F₀ = 0 := by
    have htr : Tendsto (fun y : ℂ ↦ y + w 0) (𝓝 0) (𝓝 (w 0)) := by
      simpa using (continuous_add_const (w 0)).continuousAt (x := (0 : ℂ)).tendsto
    filter_upwards [htr.eventually hFξ] with y hy
    change MvPolynomial.eval ![y, ξ (y + w 0) - w 1] (MvPolynomial.aeval τ F) = 0
    rwa [heval_shift, sub_add_cancel]
  have hG₀_ord : analyticOrderAt (fun y ↦ MvPolynomial.eval ![y, ξ₀ y] G₀) 0 = (m : ℕ∞) := by
    have htr : AnalyticAt ℂ (fun y : ℂ ↦ y + w 0) 0 := analyticAt_id.fun_add analyticAt_const
    have hfn : (fun y ↦ MvPolynomial.eval ![y, ξ₀ y] G₀) =
        (fun y ↦ MvPolynomial.eval ![y, ξ y] G) ∘ (fun y ↦ y + w 0) := funext fun y ↦ by
      change MvPolynomial.eval ![y, ξ (y + w 0) - w 1] (MvPolynomial.aeval τ G) = _
      rw [heval_shift, sub_add_cancel]; rfl
    rw [hfn, analyticOrderAt_comp_of_deriv_ne_zero htr
      (by rw [deriv_add_const, deriv_id'']; exact one_ne_zero), zero_add, hord]
  classical
  let _ : GCDMonoid (MvPolynomial (Fin 2) ℂ) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) ℂ)
  obtain ⟨F₁, hF₁⟩ := gcd_dvd_left F₀ G₀
  obtain ⟨G₁, hG₁⟩ := gcd_dvd_right F₀ G₀
  set d := gcd F₀ G₀
  have hd_ne : d ≠ 0 := fun h0 ↦ hF₀_ne (by rw [hF₁, h0, zero_mul])
  have hF₁_ne : F₁ ≠ 0 := fun h0 ↦ hF₀_ne (by rw [hF₁, h0, mul_zero])
  have hrel : IsRelPrime F₁ G₁ := fun q hq₁ hq₂ ↦ by
    obtain ⟨r, hr⟩ := dvd_gcd (hF₁ ▸ mul_dvd_mul_left d hq₁) (hG₁ ▸ mul_dvd_mul_left d hq₂)
    exact IsUnit.of_mul_eq_one r (mul_left_cancel₀ hd_ne (by linear_combination -hr))
  have hd0 : MvPolynomial.eval 0 d ≠ 0 := by
    intro hd_zero
    have hF₁0 : MvPolynomial.eval 0 F₁ ≠ 0 := by
      have hp := congrArg (MvPolynomial.eval 0 ∘ MvPolynomial.pderiv 1) hF₁
      simp only [Function.comp_apply, MvPolynomial.pderiv_mul, map_add, map_mul] at hp
      rw [hd_zero, zero_mul, add_zero] at hp
      exact fun h0 ↦ hF₀z (by rw [hp, h0, mul_zero])
    have hcont : ContinuousAt (fun y : ℂ ↦ MvPolynomial.eval ![y, ξ₀ y] F₁) 0 :=
      (MvPolynomial.continuous_eval F₁).continuousAt.comp
        (continuousAt_pi.2 fun j ↦ by fin_cases j <;> [exact continuousAt_id; exact hξ₀_cont])
    have hF₁_ev : ∀ᶠ y in 𝓝 (0 : ℂ), MvPolynomial.eval ![y, ξ₀ y] F₁ ≠ 0 := by
      refine hcont.eventually_ne ?_
      rwa [show (![(0 : ℂ), ξ₀ 0] : Fin 2 → ℂ) = 0 from funext fun j ↦ by
        fin_cases j <;> [rfl; exact hξ₀_val]]
    have hG₀_ev : (fun y : ℂ ↦ MvPolynomial.eval ![y, ξ₀ y] G₀) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [hF₀ξ₀, hF₁_ev] with y hyF hyF₁
      have hdy : MvPolynomial.eval ![y, ξ₀ y] d = 0 := by
        rw [hF₁, map_mul] at hyF; exact (mul_eq_zero.1 hyF).resolve_right hyF₁
      change MvPolynomial.eval ![y, ξ₀ y] G₀ = 0; rw [hG₁, map_mul, hdy, zero_mul]
    exact ENat.natCast_ne_top m (hG₀_ord.symm.trans (analyticOrderAt_eq_top.2 hG₀_ev))
  let Rloc := Localization.AtPrime (maximalIdealAt (0 : Fin 2 → ℂ))
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) Rloc
  let I_FG := Ideal.span (Set.range fun i : Fin 2 ↦ φ (![F₀, G₀] i))
  have hd_unit : IsUnit (φ d) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff Rloc (maximalIdealAt (0 : Fin 2 → ℂ)) d).2
      (Ideal.mem_primeCompl_iff.2 (mem_maximalIdealAt_iff.not.2 hd0))
  obtain ⟨ud, hud⟩ := hd_unit.exists_left_inv
  have hF₁_mem : φ F₁ ∈ I_FG := by
    have hmul := I_FG.mul_mem_left ud (show φ F₀ ∈ I_FG from Ideal.subset_span ⟨0, rfl⟩)
    rwa [hF₁, map_mul, ← mul_assoc, hud, one_mul] at hmul
  have hG₁_mem : φ G₁ ∈ I_FG := by
    have hmul := I_FG.mul_mem_left ud (show φ G₀ ∈ I_FG from Ideal.subset_span ⟨1, rfl⟩)
    rwa [hG₁, map_mul, ← mul_assoc, hud, one_mul] at hmul
  have hex_pow (j : Fin 2) : ∃ k : ℕ, φ (MvPolynomial.X j ^ k) ∈ I_FG := by
    obtain ⟨A, B, p, hp_ne, hAB⟩ := eval_mvPoly_zero_eq_zero_of_isRelPrime_poly hrel hF₁_ne j
    obtain ⟨q, hq_eq, hq_ndvd⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp_ne 0
    simp only [C_0, sub_zero] at hq_eq
    have hp_mem : φ (Polynomial.aeval (MvPolynomial.X j) p) ∈ I_FG := by
      rw [← hAB, map_add, map_mul, map_mul]
      exact I_FG.add_mem (I_FG.mul_mem_left _ hF₁_mem) (I_FG.mul_mem_left _ hG₁_mem)
    have hq_unit : IsUnit (φ (Polynomial.aeval (MvPolynomial.X j) q)) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff Rloc (maximalIdealAt (0 : Fin 2 → ℂ)),
        Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff]
      have hev : MvPolynomial.eval (0 : Fin 2 → ℂ) (Polynomial.aeval (MvPolynomial.X j) q) =
          q.eval 0 := by
        change (MvPolynomial.aeval (0 : Fin 2 → ℂ)) (Polynomial.aeval (MvPolynomial.X j) q) =
          Polynomial.aeval 0 q
        rw [← Polynomial.aeval_algHom_apply]; simp
      exact hev ▸ fun h0 ↦ hq_ndvd (Polynomial.dvd_iff_isRoot.2 h0)
    obtain ⟨u, hu⟩ := hq_unit.exists_right_inv
    have hmul := I_FG.mul_mem_right u hp_mem
    rw [hq_eq, map_mul, map_pow, Polynomial.aeval_X, map_mul, mul_assoc, hu, mul_one] at hmul
    exact ⟨p.rootMultiplicity 0, hmul⟩
  obtain ⟨k₀, hk₀⟩ := hex_pow 0; obtain ⟨k₁, hk₁⟩ := hex_pow 1
  rw [complexIntersectionMult_def]; exact length_loc_quotient_ne_top_of_pow_mem hk₀ hk₁

private lemma complexIntersectionMult_pair_eq_of_analyticOrderAt {F G : MvPolynomial (Fin 2) ℂ}
    {w : Fin 2 → ℂ} {m : ℕ}
    (hFw : MvPolynomial.eval w F = 0) (hGw : MvPolynomial.eval w G = 0)
    (hFz : MvPolynomial.eval w (MvPolynomial.pderiv 1 F) ≠ 0)
    {ξ : ℂ → ℂ} (hξ_an : AnalyticAt ℂ ξ (w 0)) (hξ_val : ξ (w 0) = w 1)
    (hFξ : ∀ᶠ y in 𝓝 (w 0), MvPolynomial.eval ![y, ξ y] F = 0)
    (hord : analyticOrderAt (fun y ↦ MvPolynomial.eval ![y, ξ y] G) (w 0) = (m : ℕ∞)) :
    complexIntersectionMult ![F, G] w = (m : ℕ∞) := by
  have hne_top : complexIntersectionMult ![F, G] w ≠ ⊤ :=
    complexIntersectionMult_ne_top_of_analyticOrderAt_eq hFz hξ_an hξ_val hFξ hord
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne_top
  have hk_pos : 0 < k := by
    have hpos : 0 < complexIntersectionMult ![F, G] w :=
      complexIntersectionMult_pos_iff.2 fun i ↦ by fin_cases i <;> assumption
    rw [← hk] at hpos; exact Nat.cast_pos.1 hpos
  have hord_k := complexIntersectionMult_pair_eq_analyticOrderAt hk_pos hk.symm hFz hξ_an hξ_val hFξ
  rw [← hk, hord_k.symm.trans hord]

end ConverseWalker

/-! ### 3. Polynomial Calculus, Symmetry, and Local Real Analytic Branch Continuation -/

section LocalRealBranch

private lemma star_eval₂_ofReal {σ : Type*} (v : σ → ℂ) (p : MvPolynomial σ ℝ) :
    star (MvPolynomial.eval₂ (algebraMap ℝ ℂ) v p) =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (star v) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a k ha => simp [ha, star_mul']

private lemma pderiv_specializeBase {d t : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : Fin d → S) (j : Fin t) (f : MvPolynomial (Fin d ⊕ Fin t) R) :
    MvPolynomial.pderiv j (specializeBase φ x f) =
      specializeBase φ x (MvPolynomial.pderiv (Sum.inr j) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a k ha =>
    cases k with
    | inl i => simp [ha]
    | inr l =>
      by_cases hlj : l = j
      · subst hlj; simp [ha]
      · simp [ha, MvPolynomial.pderiv_X_of_ne hlj,
          MvPolynomial.pderiv_X_of_ne (show (Sum.inr l : Fin d ⊕ Fin t) ≠ Sum.inr j by
            exact fun h ↦ hlj (Sum.inr.inj h))]

private lemma hasDerivAt_eval₂_pair_comp {d : ℕ} (z : Fin d → ℂ) {ξ : ℂ → ℂ} {w₀ ξ' : ℂ}
    (hξ : HasDerivAt ξ ξ' w₀) (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ) :
    HasDerivAt (fun t : ℂ ↦ MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![t, ξ t]) p)
      (MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, ξ w₀])
          (MvPolynomial.pderiv (Sum.inr 0) p) +
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, ξ w₀])
          (MvPolynomial.pderiv (Sum.inr 1) p) * ξ') w₀ := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero, zero_mul,
      add_zero] using hasDerivAt_const w₀ ((algebraMap ℝ ℂ) r)
  | add a b ha hb =>
    simp only [MvPolynomial.eval₂_add, map_add]
    convert ha.add hb using 1; ring
  | mul_X a k ha =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add]
    cases k with
    | inl i =>
      simp only [Sum.elim_inl, MvPolynomial.pderiv_X_of_ne (Sum.inl_ne_inr),
        MvPolynomial.eval₂_zero, mul_zero]
      convert ha.mul (hasDerivAt_const w₀ (z i)) using 1; ring
    | inr j =>
      have h01 : (Sum.inr 0 : Fin d ⊕ Fin 2) ≠ Sum.inr 1 := fun h ↦ by cases Sum.inr.inj h
      fin_cases j
      · simp only [Fin.zero_eta, Sum.elim_inr, Matrix.cons_val_zero, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne h01, MvPolynomial.eval₂_one, MvPolynomial.eval₂_zero,
          mul_one, mul_zero, add_zero]
        convert ha.mul (hasDerivAt_id' w₀) using 1; ring
      · simp only [Fin.mk_one, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero,
          MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h01.symm, MvPolynomial.eval₂_one,
          MvPolynomial.eval₂_zero, mul_one, mul_zero, add_zero]
        convert ha.mul hξ using 1; ring

private lemma hasDerivAt_eval₂_pair_right {d : ℕ} (z : Fin d → ℂ) (w₀ w₁ : ℂ)
    (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ) :
    HasDerivAt (fun t : ℂ ↦ MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, t]) p)
      (MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, w₁])
        (MvPolynomial.pderiv (Sum.inr 1) p)) w₁ := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero] using
      hasDerivAt_const w₁ ((algebraMap ℝ ℂ) r)
  | add a b ha hb => simp only [MvPolynomial.eval₂_add, map_add]; exact ha.add hb
  | mul_X a k ha =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add]
    cases k with
    | inl i =>
      simp only [Sum.elim_inl, MvPolynomial.pderiv_X_of_ne (Sum.inl_ne_inr),
        MvPolynomial.eval₂_zero, mul_zero]
      convert ha.mul (hasDerivAt_const w₁ (z i)) using 1; ring
    | inr j =>
      have h01 : (Sum.inr 0 : Fin d ⊕ Fin 2) ≠ Sum.inr 1 := fun h ↦ by cases Sum.inr.inj h
      fin_cases j
      · simp only [Fin.zero_eta, Sum.elim_inr, Matrix.cons_val_zero,
          MvPolynomial.pderiv_X_of_ne h01, MvPolynomial.eval₂_zero, mul_zero, add_zero]
        convert ha.mul (hasDerivAt_const w₁ w₀) using 1; ring
      · simp only [Fin.mk_one, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero,
          MvPolynomial.pderiv_X_self, MvPolynomial.eval₂_one, mul_one]
        convert ha.mul (hasDerivAt_id' w₁) using 1; ring

private lemma analyticAt_eval₂_pair {d : ℕ} (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ)
    (q : ((Fin d → ℂ) × ℂ) × ℂ) :
    AnalyticAt ℂ (fun r : ((Fin d → ℂ) × ℂ) × ℂ ↦
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim r.1.1 ![r.1.2, r.2]) p) q := by
  have heq : (fun r : ((Fin d → ℂ) × ℂ) × ℂ ↦
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim r.1.1 ![r.1.2, r.2]) p) =
      fun r ↦ MvPolynomial.aeval (Sum.elim r.1.1 ![r.1.2, r.2]) (p.map (algebraMap ℝ ℂ)) := by
    funext r; rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_map]
  rw [heq]
  refine AnalyticAt.aeval_mvPolynomial (fun k ↦ ?_) (p.map (algebraMap ℝ ℂ))
  cases k with
  | inl i =>
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_fst)
  | inr j =>
    fin_cases j
    · exact analyticAt_snd.comp analyticAt_fst
    · exact analyticAt_snd

private lemma coeff_X_sub_C_pow_pred {m : ℕ} (hm : 0 < m) (ζ : ℂ) :
    ((Polynomial.X - Polynomial.C ζ) ^ m).coeff (m - 1) = -(m : ℂ) * ζ := by
  have hsub : (Polynomial.X - Polynomial.C ζ : ℂ[X]) = Polynomial.X + Polynomial.C (-ζ) := by
    rw [map_neg, sub_eq_add_neg]
  change (Polynomial.lcoeff ℂ (m - 1)) ((Polynomial.X - Polynomial.C ζ) ^ m) = -(m : ℂ) * ζ
  rw [hsub, add_pow, map_sum, Finset.sum_eq_single (m - 1)]
  · have h1 : m - (m - 1) = 1 := by omega
    rw [Polynomial.lcoeff_apply, h1, pow_one, mul_comm (Polynomial.X ^ (m - 1)), mul_assoc,
      mul_comm (Polynomial.X ^ (m - 1)), ← mul_assoc, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Nat.choose_symm_of_eq_add (by omega : m = (m - 1) + 1), Nat.choose_one_right]
    ring
  · intro i _ hne
    rw [Polynomial.lcoeff_apply, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
      mul_comm (Polynomial.X ^ i), mul_assoc, mul_comm (Polynomial.X ^ i), ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
  · intro hm1; exact absurd (Finset.mem_range.2 (by omega)) hm1

private lemma exists_multiple_root_of_not_separable {P : ℂ[X]} (hP : P.Monic)
    (hns : ¬ P.Separable) :
    ∃ ζ : ℂ, P.IsRoot ζ ∧ P.derivative.IsRoot ζ := by
  have hncop : ¬ IsCoprime P P.derivative := hns
  let g := EuclideanDomain.gcd P P.derivative
  have hnu : ¬ IsUnit g := fun hu ↦ hncop <| by
    obtain ⟨u, hu_eq⟩ := hu.exists_right_inv
    refine ⟨EuclideanDomain.gcdA P P.derivative * u, EuclideanDomain.gcdB P P.derivative * u, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab P P.derivative
    calc EuclideanDomain.gcdA P P.derivative * u * P +
          EuclideanDomain.gcdB P P.derivative * u * P.derivative
        = (P * EuclideanDomain.gcdA P P.derivative +
          P.derivative * EuclideanDomain.gcdB P P.derivative) * u := by ring
      _ = g * u := by rw [← hbez]
      _ = 1 := hu_eq
  have hg_ne : g ≠ 0 := fun h0 ↦ hP.ne_zero (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hg_deg : g.degree ≠ 0 := fun h0 ↦ hnu (Polynomial.isUnit_iff_degree_eq_zero.2 h0)
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root g hg_deg
  exact ⟨ζ, (Polynomial.dvd_iff_isRoot.1
      ((Polynomial.dvd_iff_isRoot.2 hζ).trans (EuclideanDomain.gcd_dvd_left _ _))),
    (Polynomial.dvd_iff_isRoot.1
      ((Polynomial.dvd_iff_isRoot.2 hζ).trans (EuclideanDomain.gcd_dvd_right _ _)))⟩

private lemma weierstrass_poly_eq_pow_on_submanifold {d dim m : ℕ}
    {f g : MvPolynomial (Fin d ⊕ Fin 2) ℝ} {D : MvPolynomial (Fin d) ℝ}
    (hD : IsGeneralizedDiscriminant ![f, g] D) (hD_ne : D ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold dim S)
    (hD_ord : ∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ S) {y₀ : Fin 2 → ℝ} (hm_pos : 0 < m)
    {ξ : (Fin d → ℂ) × ℂ → ℂ} (hξ_an : AnalyticAt ℂ ξ ((fun i ↦ (x₀ i : ℂ)), (y₀ 0 : ℂ)))
    (hξ_eq0 : ∀ᶠ q in 𝓝 ((fun i ↦ (x₀ i : ℂ)), (y₀ 0 : ℂ)),
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1 ![q.2, ξ q]) f = 0)
    {c : Fin m → (Fin d → ℂ) → ℂ} {u : (Fin d → ℂ) × ℂ → ℂ}
    (hc : ∀ j, AnalyticAt ℂ (c j) (fun i ↦ (x₀ i : ℂ)))
    (hc0 : ∀ j, c j (fun i ↦ (x₀ i : ℂ)) = 0)
    (hc_star : ∀ j, ∀ᶠ z in 𝓝 (fun i ↦ (x₀ i : ℂ)), c j (star z) = star (c j z))
    (hu : AnalyticAt ℂ u ((fun i ↦ (x₀ i : ℂ)), (y₀ 0 : ℂ)))
    (hfac : (fun q : (Fin d → ℂ) × ℂ ↦
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1 ![q.2, ξ q]) g) =ᶠ[𝓝
          ((fun i ↦ (x₀ i : ℂ)), (y₀ 0 : ℂ))]
      fun q ↦ (TauCeti.Polynomial.monicOfCoeff (fun j ↦ c j q.1)).eval (q.2 - (y₀ 0 : ℂ)) * u q) :
    ∃ α : (Fin d → ℝ) → ℝ, AnalyticAt ℝ α x₀ ∧ α x₀ = y₀ 0 ∧
      ∀ᶠ x in 𝓝[S] x₀, TauCeti.Polynomial.monicOfCoeff (fun j ↦ c j (fun i ↦ (x i : ℂ))) =
        (Polynomial.X - Polynomial.C ((α x - y₀ 0 : ℝ) : ℂ)) ^ m := by
  let x₀c : Fin d → ℂ := fun i ↦ (x₀ i : ℂ)
  let P_poly : (Fin d → ℂ) → ℂ[X] := fun z ↦ TauCeti.Polynomial.monicOfCoeff (fun j ↦ c j z)
  let im1 : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  let α : (Fin d → ℝ) → ℝ := fun x ↦ y₀ 0 - (c im1 (fun i ↦ (x i : ℂ))).re / (m : ℝ)
  have hα_an : AnalyticAt ℝ α x₀ :=
    analyticAt_const.sub ((PaperLib.AnalyticGerms.analyticAt_re_comp (hc im1)).div
      analyticAt_const (Nat.cast_ne_zero.2 hm_pos.ne'))
  have hα0 : α x₀ = y₀ 0 := by simp [α, show c im1 (fun i ↦ (x₀ i : ℂ)) = 0 from hc0 im1]
  have hcm1_real : ∀ᶠ x in 𝓝 x₀,
      ((c im1 (fun i ↦ (x i : ℂ))).re : ℂ) = c im1 (fun i ↦ (x i : ℂ)) :=
    TauCeti.eventually_ofReal_re_eq (analyticAt_ofReal_pi x₀).continuousAt
      (fun x ↦ by ext i; simp) (hc_star im1)
  refine ⟨α, hα_an, hα0, ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with rfl | _hm2
  · filter_upwards [nhdsWithin_le_nhds hcm1_real] with x hx
    have hsub_c : ((α x - y₀ 0 : ℝ) : ℂ) = -c 0 (fun i ↦ (x i : ℂ)) := by
      have him1 : im1 = 0 := Fin.ext rfl
      simp only [α, him1, sub_sub_cancel_left, Complex.ofReal_neg, Nat.cast_one, div_one]
      rw [← him1, hx, him1]
    rw [pow_one, hsub_c, map_neg, sub_neg_eq_add]
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases k with _ | _ | k
    · simpa using TauCeti.Polynomial.coeff_monicOfCoeff (fun j ↦ c j (fun i ↦ (x i : ℂ)))
        ⟨0, Nat.one_pos⟩
    · simp [TauCeti.Polynomial.coeff_monicOfCoeff_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
      · simp
      · rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; omega
  · let freeW : (MvPolynomial (Fin m) ℂ)[X] :=
      TauCeti.Polynomial.monicOfCoeff (fun j : Fin m ↦ MvPolynomial.X j)
    let δ_poly : MvPolynomial (Fin m) ℂ := freeW.discr
    let Δc : (Fin d → ℂ) → ℂ := fun z ↦ (P_poly z).discr
    let Dc : (Fin d → ℂ) → ℂ := fun z ↦ MvPolynomial.eval₂ (algebraMap ℝ ℂ) z D
    have hΔc_eval (z : Fin d → ℂ) : Δc z = MvPolynomial.eval (fun j ↦ c j z) δ_poly := by
      dsimp only [Δc, δ_poly]
      rw [← (TauCeti.Polynomial.monic_monicOfCoeff (fun j : Fin m ↦ MvPolynomial.X j)).discr_map
        (MvPolynomial.eval (fun j ↦ c j z)), TauCeti.Polynomial.map_monicOfCoeff]
      simp [P_poly]
    have hΔc_an : AnalyticAt ℂ Δc x₀c :=
      (AnalyticAt.aeval_mvPolynomial hc δ_poly).congr
        (.of_forall fun z ↦ by dsimp only; rw [MvPolynomial.aeval_eq_eval, hΔc_eval])
    have hΔc_star : ∀ᶠ z in 𝓝 x₀c, Δc (star z) = star (Δc z) := by
      filter_upwards [Filter.eventually_all.2 hc_star] with z hz
      have hmap : (P_poly z).map (starRingEnd ℂ) = P_poly (star z) := by
        simp only [P_poly, TauCeti.Polynomial.map_monicOfCoeff]
        congr 1; ext j; exact (hz j).symm
      dsimp only [Δc]
      rw [← hmap, (TauCeti.Polynomial.monic_monicOfCoeff _).discr_map (starRingEnd ℂ)]; rfl
    let Δr : (Fin d → ℝ) → ℝ := fun x ↦ (Δc (fun i ↦ (x i : ℂ))).re
    have hΔr_an : AnalyticAt ℝ Δr x₀ := PaperLib.AnalyticGerms.analyticAt_re_comp hΔc_an
    have hΔ_real : ∀ᶠ x in 𝓝 x₀, Δc (fun i ↦ (x i : ℂ)) = (Δr x : ℂ) :=
      (TauCeti.eventually_ofReal_re_eq (analyticAt_ofReal_pi x₀).continuousAt
        (fun x ↦ by ext i; simp) hΔc_star).mono fun x hx ↦ hx.symm
    have hsub : ∀ᶠ z in 𝓝 x₀c, Δc z = 0 → Dc z = 0 := by
      have hgood : ∀ᶠ q in 𝓝 (x₀c, (y₀ 0 : ℂ)),
          (MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1 ![q.2, ξ q]) g =
            (P_poly q.1).eval (q.2 - (y₀ 0 : ℂ)) * u q) ∧
          AnalyticAt ℂ u q ∧ AnalyticAt ℂ ξ q ∧
          MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1 ![q.2, ξ q]) f = 0 :=
        hfac.and (hu.eventually_analyticAt.and (hξ_an.eventually_analyticAt.and hξ_eq0))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hgood
      let C₀ : ℝ := min (δ / 4) 1
      have hC₀_pos : 0 < C₀ := lt_min (by linarith) one_pos
      have hC₀_le : C₀ ≤ 1 := min_le_right _ _
      have hC₀_lt : 2 * C₀ < δ := by have : C₀ ≤ δ / 4 := min_le_left _ _; linarith
      have hci_le (j : Fin m) : ∀ᶠ z in 𝓝 x₀c, ‖c j z‖ ≤ C₀ ^ m := by
        have hmem : closedBall (0 : ℂ) (C₀ ^ m) ∈ 𝓝 (c j x₀c) := by
          rw [hc0 j]; exact closedBall_mem_nhds 0 (pow_pos hC₀_pos m)
        exact ((hc j).continuousAt.eventually hmem).mono fun _ hz ↦ mem_closedBall_zero_iff.1 hz
      filter_upwards [Metric.ball_mem_nhds x₀c hδ_pos,
        Filter.eventually_all.2 hci_le] with z hz_ball hz_c hΔz
      have hPz_monic : (P_poly z).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
      have hPz_deg : (P_poly z).natDegree = m := TauCeti.Polynomial.natDegree_monicOfCoeff _
      have hPz_ns : ¬ (P_poly z).Separable := fun hsep ↦ (hPz_monic.discr_ne_zero_iff.2 hsep) hΔz
      obtain ⟨ζ, hζ_root, hζ_der⟩ := exists_multiple_root_of_not_separable hPz_monic hPz_ns
      have hζ_bound : ‖ζ‖ ≤ 2 * C₀ := by
        refine Polynomial.IsRoot.norm_le_two_mul hPz_monic (fun k hk ↦ ?_) hζ_root
        rw [hPz_deg] at hk ⊢; rw [TauCeti.Polynomial.coeff_monicOfCoeff _ ⟨k, hk⟩]
        exact (hz_c ⟨k, hk⟩).trans (pow_le_pow_of_le_one hC₀_pos.le hC₀_le (Nat.sub_le m k))
      set w₀ : ℂ := (y₀ 0 : ℂ) + ζ
      have hzw_ball : (z, w₀) ∈ ball (x₀c, (y₀ 0 : ℂ)) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hz_ball, (show dist w₀ (y₀ 0 : ℂ) = ‖ζ‖ by simp [w₀, dist_eq_norm]).symm ▸
          hζ_bound.trans_lt hC₀_lt⟩
      have hgood_zw := hδ hzw_ball
      have hball_w : ∀ᶠ w in 𝓝 w₀, (z, w) ∈ ball (x₀c, (y₀ 0 : ℂ)) δ :=
        (continuousAt_const.prodMk continuousAt_id).eventually (isOpen_ball.mem_nhds hzw_ball)
      have hf_ev0 : (fun w : ℂ ↦
          MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w, ξ (z, w)]) f) =ᶠ[𝓝 w₀] fun _ ↦ 0 :=
        hball_w.mono fun w hw ↦ (hδ hw).2.2.2
      have hh_ev : (fun w : ℂ ↦
          MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w, ξ (z, w)]) g) =ᶠ[𝓝 w₀]
          fun w ↦ (P_poly z).eval (w - (y₀ 0 : ℂ)) * u (z, w) :=
        hball_w.mono fun w hw ↦ (hδ hw).1
      have hξ_d : HasDerivAt (fun w : ℂ ↦ ξ (z, w)) (deriv (fun w ↦ ξ (z, w)) w₀) w₀ :=
        hgood_zw.2.2.1.curry_right.differentiableAt.hasDerivAt
      have hf_deriv0 :
          MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, ξ (z, w₀)])
              (MvPolynomial.pderiv (Sum.inr 0) f) +
            MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, ξ (z, w₀)])
              (MvPolynomial.pderiv (Sum.inr 1) f) * deriv (fun w ↦ ξ (z, w)) w₀ = 0 := by
        rw [← (hasDerivAt_eval₂_pair_comp z hξ_d f).deriv, Filter.EventuallyEq.deriv_eq hf_ev0,
          deriv_const]
      have hu_d : HasDerivAt (fun w : ℂ ↦ u (z, w)) (deriv (fun w ↦ u (z, w)) w₀) w₀ :=
        hgood_zw.2.1.curry_right.differentiableAt.hasDerivAt
      have hP_d : HasDerivAt (fun w : ℂ ↦ (P_poly z).eval (w - (y₀ 0 : ℂ)))
          ((P_poly z).derivative.eval ζ) w₀ := by
        have h1 : HasDerivAt (fun w : ℂ ↦ w - (y₀ 0 : ℂ)) 1 w₀ :=
          (hasDerivAt_id' w₀).sub_const (y₀ 0 : ℂ)
        have h2 : HasDerivAt (fun s : ℂ ↦ (P_poly z).eval s)
            ((P_poly z).derivative.eval (w₀ - (y₀ 0 : ℂ))) (w₀ - (y₀ 0 : ℂ)) :=
          Polynomial.hasDerivAt (P_poly z) (w₀ - (y₀ 0 : ℂ))
        simpa [w₀, Function.comp_def] using h2.comp w₀ h1
      have hmul_d : HasDerivAt (fun w : ℂ ↦ (P_poly z).eval (w - (y₀ 0 : ℂ)) * u (z, w)) 0 w₀ := by
        convert hP_d.mul hu_d using 1
        rw [show w₀ - (y₀ 0 : ℂ) = ζ by simp [w₀], hζ_der.eq_zero, hζ_root.eq_zero,
          zero_mul, zero_mul, add_zero]
      have hg_deriv0 :
          MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, ξ (z, w₀)])
              (MvPolynomial.pderiv (Sum.inr 0) g) +
            MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, ξ (z, w₀)])
              (MvPolynomial.pderiv (Sum.inr 1) g) * deriv (fun w ↦ ξ (z, w)) w₀ = 0 := by
        rw [← (hasDerivAt_eval₂_pair_comp z hξ_d g).deriv, Filter.EventuallyEq.deriv_eq hh_ev,
          hmul_d.deriv]
      have hJ0 : MvPolynomial.aeval (Sum.elim z ![w₀, ξ (z, w₀)])
          (fiberJacobianDet ![f, g]) = 0 := by
        rw [fiberJacobianDet_two, map_sub, map_mul, map_mul]
        simp only [MvPolynomial.aeval_def]
        linear_combination
          MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, ξ (z, w₀)])
              (MvPolynomial.pderiv (Sum.inr 1) g) * hf_deriv0 -
            MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, ξ (z, w₀)])
              (MvPolynomial.pderiv (Sum.inr 1) f) * hg_deriv0
      have hg_z0 : MvPolynomial.aeval (Sum.elim z ![w₀, ξ (z, w₀)]) g = 0 := by
        change MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim z ![w₀, ξ (z, w₀)]) g = 0
        rw [hgood_zw.1, show w₀ - (y₀ 0 : ℂ) = ζ by simp [w₀], hζ_root.eq_zero, zero_mul]
      refine aeval_eq_zero_of_isGeneralizedDiscriminant hD (fun i ↦ ?_) hJ0
      fin_cases i
      · exact hgood_zw.2.2.2
      · exact hg_z0
    let Dr : (Fin d → ℝ) → ℝ := fun x ↦ MvPolynomial.eval x D
    have hDr_an : AnalyticAt ℝ Dr x₀ := (AnalyticOnNhd.eval_mvPolynomial D) x₀ (Set.mem_univ x₀)
    have hDc_an : AnalyticAt ℂ Dc x₀c :=
      (AnalyticAt.aeval_mvPolynomial
        (fun i ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).analyticAt x₀c)
        (D.map (algebraMap ℝ ℂ))).congr (.of_forall fun z ↦ by
          dsimp only [Dc]; rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_map]; rfl)
    have hDr_real : ∀ᶠ x in 𝓝 x₀, Dc (fun i ↦ (x i : ℂ)) = (Dr x : ℂ) := .of_forall fun x ↦ by
      change MvPolynomial.eval₂ ((algebraMap ℝ ℂ).comp (RingHom.id ℝ)) ((algebraMap ℝ ℂ) ∘ x) D = _
      rw [← MvPolynomial.eval₂_comp_left]; rfl
    obtain ⟨n, q_fn, hn_pos, hq_an, hpow⟩ :=
      exists_pow_eq_mul_of_zero_subset_real hDr_an hΔr_an hDc_an hΔc_an hDr_real hΔ_real hsub
    have hDr_ne_top : analyticAmbientOrderAt Dr x₀ ≠ ⊤ := by
      rw [analyticAmbientOrderAt_eval_mvPolynomial]
      exact MvPolynomial.orderAt_eq_top_iff.not.2 hD_ne
    have hDr_ord : ∀ᶠ x in 𝓝[S] x₀, analyticAmbientOrderAt Dr x = analyticAmbientOrderAt Dr x₀ := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [analyticAmbientOrderAt_eval_mvPolynomial, analyticAmbientOrderAt_eval_mvPolynomial,
        hD_ord x hx x₀ hx₀]
    have hΔr_ord_eq : ∀ᶠ x in 𝓝[S] x₀,
        analyticAmbientOrderAt Δr x = analyticAmbientOrderAt Δr x₀ :=
      eventually_analyticAmbientOrderAt_eq_of_pow_eq_mul hn_pos hDr_an hΔr_an hq_an
        hpow hDr_ne_top hDr_ord
    have hΔr_ne_top : analyticAmbientOrderAt Δr x₀ ≠ ⊤ := by
      have heq : n • analyticAmbientOrderAt Dr x₀ =
          analyticAmbientOrderAt Δr x₀ + analyticAmbientOrderAt q_fn x₀ := by
        rw [← analyticAmbientOrderAt_pow hDr_an n, ← analyticAmbientOrderAt_mul hΔr_an hq_an]
        exact analyticAmbientOrderAt_congr hpow
      intro htop; rw [htop, top_add] at heq
      obtain ⟨kD, hkD⟩ := ENat.ne_top_iff_exists.1 hDr_ne_top
      rw [← hkD, ← Nat.cast_smul_eq_nsmul ENat, smul_eq_mul, ← Nat.cast_mul] at heq
      exact ENat.natCast_ne_top _ heq
    obtain ⟨a_ord, ha_ord⟩ := ENat.ne_top_iff_exists.1 hΔr_ne_top
    obtain ⟨e, hx₀e, he⟩ := hS.exists_isAnalyticChart x₀ hx₀
    let u₀ : Fin dim → ℝ := TauCeti.firstCoords ℝ d dim (e x₀)
    let u₀c : Fin dim → ℂ := fun j ↦ (u₀ j : ℂ)
    let φ : (Fin dim → ℝ) → Fin d → ℝ := fun u ↦ e.symm (TauCeti.firstCoords ℝ dim d u)
    have hφ_u0 : φ u₀ = x₀ := he.symm_firstCoords_firstCoords_apply hx₀e hx₀
    have hφ_an : AnalyticAt ℝ φ u₀ := he.analyticAt_symm_firstCoords hx₀e hx₀
    have hφ_tend : Tendsto φ (𝓝 u₀) (𝓝[S] x₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within φ
        (hφ_u0 ▸ hφ_an.continuousAt.tendsto)
        ((he.eventually_symm_firstCoords_mem hx₀e hx₀).mono fun _ h ↦ h.2)
    have hΔr_ord_u : ∀ᶠ u in 𝓝 u₀, analyticAmbientOrderAt Δr (φ u) = (a_ord : ℕ∞) :=
      (hφ_tend.eventually hΔr_ord_eq).mono fun u hu ↦ hu.trans ha_ord.symm
    obtain ⟨ρ₀, hρ₀, Φ, hΦ_on, hΦ_real_ball, _⟩ := hφ_an.exists_complexification_pi
    have hΦ_an : AnalyticAt ℂ Φ u₀c := hΦ_on u₀c (Metric.mem_ball_self hρ₀)
    have hΦ_real : ∀ᶠ u in 𝓝 u₀, Φ (fun j ↦ (u j : ℂ)) = fun i ↦ (φ u i : ℂ) :=
      Filter.mem_of_superset (Metric.ball_mem_nhds u₀ hρ₀) hΦ_real_ball
    obtain ⟨v, u_discr, hu_discr_an, hu_discr_0, hdiscr_fac⟩ :=
      exists_analyticAt_complex_add_smul_eq_pow_mul_of_analyticAmbientOrderAt_eq
        (hφ_u0.symm ▸ hΔr_an) (by simpa [hφ_u0] using hΔc_an)
        (by simpa [hφ_u0] using hΔ_real) hφ_an hΦ_an hΦ_real hΔr_ord_u
    let vc : Fin d → ℂ := fun i ↦ (v i : ℂ)
    let ψ : (Fin dim → ℂ) × ℂ → Fin d → ℂ := fun z ↦ Φ z.1 + z.2 • vc
    have hΦ_u0c : Φ u₀c = x₀c := (hΦ_real.self_of_nhds).trans (by ext i; simp [hφ_u0, x₀c])
    have hψ_u0c : ψ (u₀c, 0) = x₀c := by simp [ψ, hΦ_u0c]
    have hψ_an : AnalyticAt ℂ ψ (u₀c, 0) :=
      (hΦ_an.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)
    have hball_cond : ∀ᶠ z in 𝓝 (u₀c, (0 : ℂ)),
        AnalyticAt ℂ u_discr z ∧ u_discr z ≠ 0 ∧ Δc (ψ z) = z.2 ^ a_ord * u_discr z ∧
        AnalyticAt ℂ Φ z.1 ∧ (∀ j : Fin m, AnalyticAt ℂ (c j) (ψ z)) :=
      hu_discr_an.eventually_analyticAt.and
        ((hu_discr_an.continuousAt.eventually_ne hu_discr_0).and
          (hdiscr_fac.and
            (((continuous_fst.tendsto (u₀c, (0 : ℂ))).eventually hΦ_an.eventually_analyticAt).and
              (Filter.eventually_all.2 fun j ↦
                (hψ_u0c ▸ hψ_an.continuousAt.tendsto).eventually (hc j).eventually_analyticAt))))
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.1 hball_cond
    let B : Set (Fin dim → ℂ) := ball u₀c ρ
    have hu₀c_B : u₀c ∈ B := mem_ball_self hρ_pos
    let : ContractibleSpace B := (convex_ball u₀c ρ).contractibleSpace ⟨u₀c, hu₀c_B⟩
    let : SimplyConnectedSpace B := SimplyConnectedSpace.ofContractible B
    have hprod_sub : B ×ˢ ball (0 : ℂ) ρ ⊆ ball (u₀c, (0 : ℂ)) ρ := fun z hz ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hz.1, hz.2⟩
    let F : (Fin dim → ℂ) × ℂ → ℂ[X] := fun z ↦ P_poly (ψ z)
    have hF_coeff : ∀ i < m, AnalyticOnNhd ℂ (fun z ↦ (F z).coeff i) (B ×ˢ ball 0 ρ) := by
      intro i hi z hz
      have hcz := hρ (hprod_sub hz)
      have hψz : AnalyticAt ℂ ψ z :=
        (hcz.2.2.2.1.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)
      have heq_c : (fun b ↦ (F b).coeff i) = fun b ↦ c ⟨i, hi⟩ (ψ b) := funext fun b ↦
        TauCeti.Polynomial.coeff_monicOfCoeff (fun j ↦ c j (ψ b)) ⟨i, hi⟩
      rw [heq_c]; exact (hcz.2.2.2.2 ⟨i, hi⟩).comp hψz
    obtain ⟨R', hR'_pos, hR'_fit, r, hr_an, hsplit, -, -⟩ :=
      TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_of_discr_eq_pow_mul
        isOpen_ball hρ_pos hF_coeff
        (fun z _ ↦ TauCeti.Polynomial.monic_monicOfCoeff _)
        (fun z _ ↦ TauCeti.Polynomial.natDegree_monicOfCoeff _)
        (fun z hz ↦ (hρ (hprod_sub hz)).1) (fun z hz ↦ (hρ (hprod_sub hz)).2.1)
        (fun z hz ↦ (hρ (hprod_sub hz)).2.2.1)
    let Q : (Fin dim → ℂ) × ℂ → (Fin dim → ℂ) × ℂ := fun b ↦ (b.1, b.2 ^ m.factorial)
    let P_ram : (Fin dim → ℂ) × ℂ → ℂ[X] := fun b ↦ F (Q b)
    let u_ram : (Fin dim → ℂ) × ℂ → ℂ := fun b ↦ u_discr (Q b)
    have hQ_an : AnalyticAt ℂ Q (u₀c, 0) := analyticAt_fst.prod (analyticAt_snd.pow _)
    have hQ0 : Q (u₀c, 0) = (u₀c, 0) := by simp [Q, m.factorial_ne_zero]
    have hQ_mem (b : (Fin dim → ℂ) × ℂ) (hb : b ∈ B ×ˢ ball (0 : ℂ) R') :
        Q b ∈ B ×ˢ ball (0 : ℂ) ρ :=
      ⟨hb.1, by
        rw [mem_ball_zero_iff, norm_pow]
        exact (pow_lt_pow_left₀ (mem_ball_zero_iff.1 hb.2) (norm_nonneg _)
          m.factorial_ne_zero).trans_le hR'_fit⟩
    have hP_split_ev : ∀ᶠ b in 𝓝 (u₀c, (0 : ℂ)),
        P_ram b = ∏ i : Fin m, (Polynomial.X - Polynomial.C (r i b)) :=
      Filter.mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hu₀c_B,
        mem_ball_self hR'_pos⟩)
        hsplit
    have hP_discr_ev : ∀ᶠ b in 𝓝 (u₀c, (0 : ℂ)),
        (P_ram b).discr = (b.2 - 0) ^ (m.factorial * a_ord) * u_ram b := by
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨hu₀c_B,
        mem_ball_self hR'_pos⟩] with b hb
      simp only [P_ram, u_ram, sub_zero]
      simpa only [F, Q, ← pow_mul] using (hρ (hprod_sub (hQ_mem b hb))).2.2.1
    have hr0_zero (i : Fin m) : r i (u₀c, 0) = 0 := by
      have hP0 : P_ram (u₀c, 0) = Polynomial.X ^ m := by
        simp only [P_ram, Q, zero_pow m.factorial_ne_zero, F, hψ_u0c, P_poly]
        ext k; simp only [Polynomial.coeff_X_pow]
        rcases lt_or_ge k m with hk | hk
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne]
          exact (TauCeti.Polynomial.coeff_monicOfCoeff (fun j ↦ c j x₀c) ⟨k, hk⟩).trans (hc0 ⟨k,
            hk⟩)
        · rcases eq_or_lt_of_le hk with rfl | hgt
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            exact TauCeti.Polynomial.coeff_monicOfCoeff_self _
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne',
              Polynomial.coeff_eq_zero_of_natDegree_lt]
            rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; exact hgt
      have hsp0 := hP_split_ev.self_of_nhds; rw [hP0] at hsp0
      have hev := congrArg (Polynomial.eval (r i (u₀c, 0))) hsp0
      rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at hev
      exact eq_zero_of_pow_eq_zero hev
    have hcoll : ∀ᶠ w in 𝓝 u₀c, ∀ i : Fin m, r i (w, 0) = r ⟨0, hm_pos⟩ (w, 0) :=
      Filter.eventually_all.2 fun i ↦
        (TauCeti.eventually_root_eq_iff_on_hyperplane
          (fun j ↦ hr_an j (u₀c, 0) ⟨hu₀c_B, mem_ball_self hR'_pos⟩)
          hP_split_ev (hu_discr_an.comp_of_eq hQ_an hQ0)
          (by simpa only [Function.comp_def, hQ0] using hu_discr_0) hP_discr_ev i ⟨0, hm_pos⟩).mono
          fun w hw ↦ hw.2 ((hr0_zero i).trans (hr0_zero ⟨0, hm_pos⟩).symm)
    have hsplit_u : ∀ᶠ u in 𝓝 u₀,
        ∃ ζ : ℂ, P_poly (fun i ↦ (φ u i : ℂ)) = (Polynomial.X - Polynomial.C ζ) ^ m := by
      have hT_u : Tendsto (fun u : Fin dim → ℝ ↦ ((fun j ↦ (u j : ℂ)), (0 : ℂ)))
          (𝓝 u₀) (𝓝 (u₀c, 0)) :=
        ((analyticAt_ofReal_pi u₀).continuousAt.prodMk continuousAt_const).tendsto
      filter_upwards [hΦ_real, (analyticAt_ofReal_pi u₀).continuousAt.tendsto.eventually hcoll,
        hT_u.eventually hP_split_ev] with u huΦ hu_coll hu_sp
      refine ⟨r ⟨0, hm_pos⟩ ((fun j ↦ (u j : ℂ)), 0), ?_⟩
      have hP_eq : P_ram ((fun j ↦ (u j : ℂ)), 0) = P_poly (fun i ↦ (φ u i : ℂ)) := by
        simp [P_ram, Q, zero_pow m.factorial_ne_zero, F, ψ, huΦ]
      rw [← hP_eq, hu_sp]
      calc ∏ i : Fin m, (Polynomial.X - Polynomial.C (r i ((fun j ↦ (u j : ℂ)), 0)))
          = ∏ _i : Fin m, (Polynomial.X - Polynomial.C (r ⟨0, hm_pos⟩ ((fun j ↦ (u j : ℂ)), 0))) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hu_coll i]
        _ = (Polynomial.X - Polynomial.C (r ⟨0, hm_pos⟩ ((fun j ↦ (u j : ℂ)), 0))) ^ m := by
            simp [Finset.prod_const]
    have hT_e : Tendsto (fun x : Fin d → ℝ ↦ TauCeti.firstCoords ℝ d dim (e x)) (𝓝 x₀) (𝓝 u₀) :=
      ((TauCeti.firstCoords ℝ d dim).continuous.continuousAt.comp
        (he.analyticOnNhd x₀ hx₀e).continuousAt).tendsto
    filter_upwards [nhdsWithin_le_nhds (hT_e.eventually hsplit_u),
      nhdsWithin_le_nhds (e.open_source.mem_nhds hx₀e),
      nhdsWithin_le_nhds hcm1_real, self_mem_nhdsWithin] with x hx_sp hxe hxm1 hxS
    dsimp only [φ] at hx_sp
    rw [he.symm_firstCoords_firstCoords_apply hxe hxS] at hx_sp
    obtain ⟨ζ, hζ⟩ := hx_sp
    have hcoeff := congrArg (fun q : ℂ[X] ↦ q.coeff (m - 1)) hζ
    have hlhs : (P_poly (fun i ↦ (x i : ℂ))).coeff (m - 1) = c im1 (fun i ↦ (x i : ℂ)) :=
      TauCeti.Polynomial.coeff_monicOfCoeff (fun j ↦ c j (fun i ↦ (x i : ℂ))) im1
    rw [hlhs, coeff_X_sub_C_pow_pred hm_pos] at hcoeff
    have hζ_eq : ζ = ((α x - y₀ 0 : ℝ) : ℂ) := by
      have h1 : ζ = -c im1 (fun i ↦ (x i : ℂ)) / (m : ℂ) :=
        eq_div_of_mul_eq (Nat.cast_ne_zero.2 hm_pos.ne') (by linear_combination hcoeff)
      rw [h1, ← hxm1]
      simp only [α, sub_sub_cancel_left, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_natCast, neg_div]
    rwa [← hζ_eq]

private lemma exists_local_analytic_real_branch_of_pderiv_one_ne_zero {d dim : ℕ}
    {f g : MvPolynomial (Fin d ⊕ Fin 2) ℝ} {D : MvPolynomial (Fin d) ℝ}
    (hD : IsGeneralizedDiscriminant ![f, g] D) (hD_ne : D ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold dim S)
    (hD_ord : ∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ S) {y₀ : Fin 2 → ℝ} {m : ℕ} (hm_pos : 0 < m)
    (hf0 : MvPolynomial.eval (Sum.elim x₀ y₀) f = 0)
    (hm : complexIntersectionMult
      ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) f,
        specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) g]
      (fun j ↦ (y₀ j : ℂ)) = (m : ℕ∞))
    (hf1 : MvPolynomial.eval (Sum.elim x₀ y₀) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0) :
    ∃ (U : Set (Fin d → ℝ)) (V : Set (Fin 2 → ℂ)) (θ : (Fin d → ℝ) → Fin 2 → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ (fun j ↦ (y₀ j : ℂ)) ∈ V ∧
      AnalyticOnNhd ℝ θ U ∧ θ x₀ = y₀ ∧
      (∀ x ∈ S ∩ U, ∀ w ∈ V,
        (MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f) = 0 ∧
         MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g) = 0) ↔
        w = fun j ↦ (θ x j : ℂ)) ∧
      (∀ x ∈ S ∩ U,
        complexIntersectionMult
          ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f,
            specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g]
          (fun j ↦ (θ x j : ℂ)) = (m : ℕ∞)) := by
  let x₀c : Fin d → ℂ := fun i ↦ (x₀ i : ℂ)
  let y₀c : Fin 2 → ℂ := fun j ↦ (y₀ j : ℂ)
  let fc : ((Fin d → ℂ) × ℂ) × ℂ → ℂ := fun p ↦
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim p.1.1 ![p.1.2, p.2]) f
  let gc : ((Fin d → ℂ) × ℂ) × ℂ → ℂ := fun p ↦
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim p.1.1 ![p.1.2, p.2]) g
  have hy₀c_eta : ![y₀c 0, y₀c 1] = y₀c := by ext j; fin_cases j <;> rfl
  have hfc_star (p : ((Fin d → ℂ) × ℂ) × ℂ) : fc (star p) = star (fc p) := by
    dsimp only [fc]; rw [star_eval₂_ofReal]
    congr 1; ext k; cases k with | inl i => rfl | inr j => fin_cases j <;> rfl
  have hgc_star (p : ((Fin d → ℂ) × ℂ) × ℂ) : gc (star p) = star (gc p) := by
    dsimp only [gc]; rw [star_eval₂_ofReal]
    congr 1; ext k; cases k with | inl i => rfl | inr j => fin_cases j <;> rfl
  have heval_real (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ) :
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim x₀c ![y₀c 0, y₀c 1]) p =
        (MvPolynomial.eval (Sum.elim x₀ y₀) p : ℂ) := by
    have hvec : Sum.elim x₀c ![y₀c 0, y₀c 1] = fun k ↦ ((Sum.elim x₀ y₀ k : ℝ) : ℂ) := by
      ext k; cases k with | inl i => rfl | inr j => fin_cases j <;> rfl
    rw [hvec]
    change MvPolynomial.eval₂ ((algebraMap ℝ ℂ).comp (RingHom.id ℝ))
      ((algebraMap ℝ ℂ) ∘ Sum.elim x₀ y₀) p = _
    rw [← MvPolynomial.eval₂_comp_left]; rfl
  have hfc0 : fc ((x₀c, y₀c 0), y₀c 1) = 0 := by
    dsimp only [fc]; rw [heval_real, hf0, Complex.ofReal_zero]
  have hfc_deriv : deriv (fun w₁ : ℂ ↦ fc ((x₀c, y₀c 0), w₁)) (y₀c 1) ≠ 0 := by
    rw [(hasDerivAt_eval₂_pair_right x₀c (y₀c 0) (y₀c 1) f).deriv, heval_real]
    exact Complex.ofReal_ne_zero.2 hf1
  obtain ⟨ξ, hξ_an, hξ_val, hξ_eq0, hξ_iff⟩ :=
    (analyticAt_eval₂_pair f ((x₀c, y₀c 0), y₀c 1)).exists_analyticAt_eventually_eq_zero_iff
      hfc0 hfc_deriv
  have hstar_q0 : star (x₀c, y₀c 0) = (x₀c, y₀c 0) :=
    Prod.ext (by ext i; simp [x₀c]) (by simp [y₀c])
  have hstar_y1 : star (y₀c 1) = y₀c 1 := by simp [y₀c]
  have hξ_star : ∀ᶠ q in 𝓝 (x₀c, y₀c 0), ξ (star q) = star (ξ q) := by
    have h1 : Tendsto (star : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ)
        (𝓝 (x₀c, y₀c 0)) (𝓝 (x₀c, y₀c 0)) := by
      simpa only [hstar_q0] using continuous_star.tendsto (x₀c, y₀c 0)
    have h2 : Tendsto (fun q ↦ star (ξ q)) (𝓝 (x₀c, y₀c 0)) (𝓝 (y₀c 1)) := by
      simpa only [Function.comp_def, hξ_val, hstar_y1] using
        (continuous_star.continuousAt.comp hξ_an.continuousAt).tendsto
    filter_upwards [hξ_eq0, (h1.prodMk_nhds h2).eventually hξ_iff] with q hq0 hqiff
    refine hqiff.1 ?_
    change fc (star (q, ξ q)) = 0
    rw [hfc_star]; dsimp only [fc]; rw [hq0, star_zero]
  let ξ_r : (Fin d → ℝ) → ℝ → ℝ := fun x t ↦ (ξ ((fun i ↦ (x i : ℂ)), (t : ℂ))).re
  have hinc : AnalyticAt ℝ (fun p : (Fin d → ℝ) × ℝ ↦
      ((fun i ↦ (p.1 i : ℂ)), (p.2 : ℂ))) (x₀, y₀ 0) :=
    ((analyticAt_ofReal_pi x₀).comp analyticAt_fst).prod <| by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.analyticAt _).comp (analyticAt_snd (𝕜 := ℝ) (p := (x₀, y₀ 0)))
  have hξ_r_an : AnalyticAt ℝ (fun p : (Fin d → ℝ) × ℝ ↦ ξ_r p.1 p.2) (x₀, y₀ 0) :=
    (Complex.reCLM.analyticAt _).comp ((hξ_an.restrictScalars (𝕜 := ℝ)).comp_of_eq hinc rfl)
  have hξ_r_real : ∀ᶠ p : (Fin d → ℝ) × ℝ in 𝓝 (x₀, y₀ 0),
      (ξ_r p.1 p.2 : ℂ) = ξ ((fun i ↦ (p.1 i : ℂ)), (p.2 : ℂ)) :=
    TauCeti.eventually_ofReal_re_eq hinc.continuousAt
      (fun p ↦ Prod.ext (by ext i; simp) (by simp)) hξ_star
  let h : (Fin d → ℂ) × ℂ → ℂ := fun q ↦ gc (q, ξ q)
  have hh_an : AnalyticAt ℂ h (x₀c, y₀c 0) :=
    (analyticAt_eval₂_pair g ((x₀c, y₀c 0), y₀c 1)).comp_of_eq
      (analyticAt_id.prod hξ_an) (by simp [hξ_val])
  have hh_star : ∀ᶠ q in 𝓝 (x₀c, y₀c 0), h (star q) = star (h q) := by
    filter_upwards [hξ_star] with q hq; dsimp only [h]; rw [hq]; exact hgc_star (q, ξ q)
  have hh_ord : analyticOrderAt (fun w₀ ↦ h (x₀c, w₀)) (y₀c 0) = (m : ℕ∞) := by
    have hFz : MvPolynomial.eval y₀c
        (MvPolynomial.pderiv 1 (specializeBase (algebraMap ℝ ℂ) x₀c f)) ≠ 0 := by
      rw [pderiv_specializeBase, eval_specializeBase, ← hy₀c_eta, heval_real]
      exact Complex.ofReal_ne_zero.2 hf1
    have hFξ : ∀ᶠ w₀ in 𝓝 (y₀c 0),
        MvPolynomial.eval ![w₀, ξ (x₀c, w₀)] (specializeBase (algebraMap ℝ ℂ) x₀c f) = 0 :=
      ((continuousAt_const.prodMk continuousAt_id).eventually hξ_eq0).mono fun w₀ hw₀ ↦ by
        rw [eval_specializeBase]; exact hw₀
    have heq_h : (fun w₀ ↦ h (x₀c, w₀)) = fun w₀ ↦
        MvPolynomial.eval ![w₀, ξ (x₀c, w₀)] (specializeBase (algebraMap ℝ ℂ) x₀c g) :=
      funext fun w₀ ↦ by rw [eval_specializeBase]
    rw [heq_h]
    exact complexIntersectionMult_pair_eq_analyticOrderAt hm_pos hm hFz hξ_an.curry_right hξ_val hFξ
  obtain ⟨c, u, hc, hc0, hu, hu0, hfac⟩ := hh_an.exists_weierstrassPreparation hh_ord
  obtain ⟨hc_star, _⟩ := TauCeti.eventually_apply_star_of_weierstrassPreparation
    (by ext i; simp [x₀c]) (by simp [y₀c]) hh_star hc hc0 hu hu0 hfac
  let P_poly : (Fin d → ℂ) → ℂ[X] := fun z ↦ TauCeti.Polynomial.monicOfCoeff (fun j ↦ c j z)
  obtain ⟨α, hα_an, hα0, hα_S⟩ := weierstrass_poly_eq_pow_on_submanifold hD hD_ne hS hD_ord hx₀
    hm_pos hξ_an hξ_eq0 hc hc0 hc_star hu hfac
  let θ : (Fin d → ℝ) → Fin 2 → ℝ := fun x ↦ ![α x, ξ_r x (α x)]
  have hθ_an : AnalyticAt ℝ θ x₀ := analyticAt_pi_iff.2 fun j ↦ by
    fin_cases j
    · exact hα_an
    · exact hξ_r_an.comp_of_eq (analyticAt_id.prod hα_an) (by simp [hα0])
  have hθ0 : θ x₀ = y₀ := by
    have hξ0 : ξ (x₀c, y₀c 0) = y₀c 1 := hξ_val
    ext j; fin_cases j
    · exact hα0
    · dsimp only [θ, ξ_r]; rw [hα0]; exact (congrArg Complex.re hξ0).trans rfl
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 hξ_iff
  have hgood₂ : ∀ᶠ q in 𝓝 (x₀c, y₀c 0),
      fc (q, ξ q) = 0 ∧ h q = (P_poly q.1).eval (q.2 - y₀c 0) * u q ∧
      u q ≠ 0 ∧ AnalyticAt ℂ u q ∧ AnalyticAt ℂ ξ q ∧
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1 ![q.2, ξ q])
        (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 := by
    have hp1_cont : ContinuousAt (fun q : (Fin d → ℂ) × ℂ ↦
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1 ![q.2, ξ q])
          (MvPolynomial.pderiv (Sum.inr 1) f)) (x₀c, y₀c 0) :=
      ((analyticAt_eval₂_pair (MvPolynomial.pderiv (Sum.inr 1) f)
        ((x₀c, y₀c 0), y₀c 1)).comp_of_eq (analyticAt_id.prod hξ_an)
          (by simp [hξ_val])).continuousAt
    have hp1_ne : MvPolynomial.eval₂ (algebraMap ℝ ℂ)
        (Sum.elim x₀c ![y₀c 0, ξ (x₀c, y₀c 0)]) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 := by
      rw [hξ_val, heval_real]; exact Complex.ofReal_ne_zero.2 hf1
    exact hξ_eq0.and (hfac.and ((hu.continuousAt.eventually_ne hu0).and
      (hu.eventually_analyticAt.and (hξ_an.eventually_analyticAt.and
        (hp1_cont.eventually_ne hp1_ne)))))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.1 hgood₂
  let r₀ : ℝ := min δ₁ δ₂
  have hr₀_pos : 0 < r₀ := lt_min hδ₁_pos hδ₂_pos
  let V : Set (Fin 2 → ℂ) := {w : Fin 2 → ℂ | w 0 ∈ ball (y₀c 0) r₀ ∧ w 1 ∈ ball (y₀c 1) δ₁}
  have hV_open : IsOpen V :=
    IsOpen.inter (s := {w : Fin 2 → ℂ | w 0 ∈ ball (y₀c 0) r₀})
      (t := {w : Fin 2 → ℂ | w 1 ∈ ball (y₀c 1) δ₁})
      (isOpen_ball.preimage (continuous_apply 0)) (isOpen_ball.preimage (continuous_apply 1))
  have hU_ev : ∀ᶠ x in 𝓝 x₀, AnalyticAt ℝ θ x ∧ (fun i ↦ (x i : ℂ)) ∈ ball x₀c r₀ ∧
      ((α x : ℂ) ∈ ball (y₀c 0) r₀) ∧
      (ξ_r x (α x) : ℂ) = ξ ((fun i ↦ (x i : ℂ)), (α x : ℂ)) :=
    hθ_an.eventually_analyticAt.and
      (((analyticAt_ofReal_pi x₀).continuousAt.tendsto.eventually
        (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos))).and
        (((Complex.continuous_ofReal.continuousAt.comp hα_an.continuousAt).tendsto.eventually
          (isOpen_ball.mem_nhds (by
            simpa [hα0, y₀c] using (mem_ball_self hr₀_pos : y₀c 0 ∈ ball (y₀c 0) r₀)))).and
          ((hα0 ▸ (continuousAt_id.prodMk hα_an.continuousAt).tendsto).eventually hξ_r_real)))
  obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀_U₀⟩ := _root_.mem_nhds_iff.1 hU_ev
  obtain ⟨U₁, hU₁_nhds, hU₁_S⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hα_S
  obtain ⟨U₂, hU₂_sub, hU₂_open, hx₀_U₂⟩ := _root_.mem_nhds_iff.1 hU₁_nhds
  refine ⟨U₀ ∩ U₂, V, θ, hU₀_open.inter hU₂_open, ⟨hx₀_U₀, hx₀_U₂⟩, hV_open,
    ⟨mem_ball_self hr₀_pos, mem_ball_self hδ₁_pos⟩, fun x hx ↦ (hU₀_sub hx.1).1, hθ0, ?_, ?_⟩
  · intro x hx w hw
    have hxU := hU₀_sub hx.2.1
    have hxP : P_poly (fun i ↦ (x i : ℂ)) =
        (Polynomial.X - Polynomial.C ((α x - y₀ 0 : ℝ) : ℂ)) ^ m := hU₁_S ⟨hU₂_sub hx.2.2, hx.1⟩
    have hw_eta : ![w 0, w 1] = w := by ext j; fin_cases j <;> rfl
    have hball1 : (((fun i ↦ (x i : ℂ)), w 0), w 1) ∈ ball ((x₀c, y₀c 0), y₀c 1) δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      exact ⟨⟨(Metric.mem_ball.1 hxU.2.1).trans_le (min_le_left _ _),
        (Metric.mem_ball.1 hw.1).trans_le (min_le_left _ _)⟩, Metric.mem_ball.1 hw.2⟩
    have hball2 : ((fun i ↦ (x i : ℂ)), w 0) ∈ ball (x₀c, y₀c 0) δ₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.1 hxU.2.1).trans_le (min_le_right _ _),
        (Metric.mem_ball.1 hw.1).trans_le (min_le_right _ _)⟩
    have h2 := hδ₂ hball2
    have hf_iff : MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f) = 0 ↔
        ξ ((fun i ↦ (x i : ℂ)), w 0) = w 1 := by
          rw [← hw_eta, eval_specializeBase]; exact hδ₁ hball1
    constructor
    · rintro ⟨hfw, hgw⟩
      have hw1 : ξ ((fun i ↦ (x i : ℂ)), w 0) = w 1 := hf_iff.1 hfw
      have hhw : h ((fun i ↦ (x i : ℂ)), w 0) = 0 := by
        dsimp only [h]; rw [hw1]; rw [← hw_eta, eval_specializeBase] at hgw; exact hgw
      rw [h2.2.1, mul_eq_zero, or_iff_left h2.2.2.1, hxP, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hhw
      have hw0 : w 0 = (α x : ℂ) := by
        have h0 := eq_zero_of_pow_eq_zero hhw
        simp only [Complex.ofReal_sub, y₀c] at h0; linear_combination h0
      ext j; fin_cases j
      · exact hw0
      · change w 1 = (θ x 1 : ℂ); rw [← hw1, hw0]; exact hxU.2.2.2.symm
    · rintro rfl
      have hθ1_eq : (θ x 1 : ℂ) = ξ ((fun i ↦ (x i : ℂ)), (α x : ℂ)) := hxU.2.2.2
      refine ⟨hf_iff.2 hθ1_eq.symm, ?_⟩
      rw [← hw_eta, eval_specializeBase]
      change gc (((fun i ↦ (x i : ℂ)), (α x : ℂ)), (θ x 1 : ℂ)) = 0
      rw [hθ1_eq]
      change h ((fun i ↦ (x i : ℂ)), (fun j ↦ (θ x j : ℂ)) 0) = 0
      rw [h2.2.1, hxP, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      simp [θ, y₀c, zero_pow hm_pos.ne']
  · intro x hx
    have hxU := hU₀_sub hx.2.1
    have hxP : P_poly (fun i ↦ (x i : ℂ)) =
        (Polynomial.X - Polynomial.C ((α x - y₀ 0 : ℝ) : ℂ)) ^ m := hU₁_S ⟨hU₂_sub hx.2.2, hx.1⟩
    let xc : Fin d → ℂ := fun i ↦ (x i : ℂ)
    let wx : Fin 2 → ℂ := fun j ↦ (θ x j : ℂ)
    have hball2 : (xc, wx 0) ∈ ball (x₀c, y₀c 0) δ₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.1 hxU.2.1).trans_le (min_le_right _ _),
        (Metric.mem_ball.1 hxU.2.2.1).trans_le (min_le_right _ _)⟩
    have h2 := hδ₂ hball2
    have hwx_val : ξ (xc, wx 0) = wx 1 := hxU.2.2.2.symm
    have hwx_eta : ![wx 0, wx 1] = wx := by ext j; fin_cases j <;> rfl
    have hball_w : ∀ᶠ w in 𝓝 (wx 0), (xc, w) ∈ ball (x₀c, y₀c 0) δ₂ :=
      (continuousAt_const.prodMk continuousAt_id).eventually (isOpen_ball.mem_nhds hball2)
    have hFξ : ∀ᶠ w in 𝓝 (wx 0),
        MvPolynomial.eval ![w, ξ (xc, w)] (specializeBase (algebraMap ℝ ℂ) xc f) = 0 :=
      hball_w.mono fun w hw ↦ by rw [eval_specializeBase]; exact (hδ₂ hw).1
    have hFw : MvPolynomial.eval wx (specializeBase (algebraMap ℝ ℂ) xc f) = 0 := by
      rw [← hwx_eta, ← hwx_val]; exact hFξ.self_of_nhds
    have hG_ev : (fun w : ℂ ↦ MvPolynomial.eval ![w, ξ (xc, w)]
        (specializeBase (algebraMap ℝ ℂ) xc g)) =ᶠ[𝓝 (wx 0)]
        fun w ↦ (w - wx 0) ^ m * u (xc, w) := by
      filter_upwards [hball_w] with w hw
      rw [eval_specializeBase]; change h (xc, w) = _
      rw [(hδ₂ hw).2.1, hxP, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, show w - y₀c 0 - ((α x - y₀ 0 : ℝ) : ℂ) = w - wx 0 by
          simp only [wx, θ, y₀c, Matrix.cons_val_zero, Complex.ofReal_sub]; ring]
    have hGw : MvPolynomial.eval wx (specializeBase (algebraMap ℝ ℂ) xc g) = 0 := by
      have hGw0 : MvPolynomial.eval ![wx 0, ξ (xc, wx 0)] (specializeBase (algebraMap ℝ ℂ) xc g) =
          (wx 0 - wx 0) ^ m * u (xc, wx 0) := hG_ev.self_of_nhds
      rw [← hwx_eta, ← hwx_val, hGw0, sub_self, zero_pow hm_pos.ne', zero_mul]
    have hFz : MvPolynomial.eval wx
        (MvPolynomial.pderiv 1 (specializeBase (algebraMap ℝ ℂ) xc f)) ≠ 0 := by
      rw [pderiv_specializeBase, eval_specializeBase, ← hwx_eta, ← hwx_val]; exact h2.2.2.2.2.2
    have hG_ord : analyticOrderAt (fun w : ℂ ↦ MvPolynomial.eval ![w, ξ (xc, w)]
        (specializeBase (algebraMap ℝ ℂ) xc g)) (wx 0) = (m : ℕ∞) := by
      rw [analyticOrderAt_congr hG_ev]
      have hpow_an : AnalyticAt ℂ ((fun w : ℂ ↦ w - wx 0) ^ m) (wx 0) :=
        (analyticAt_id.sub analyticAt_const).pow m
      have hu_w : AnalyticAt ℂ (fun w : ℂ ↦ u (xc, w)) (wx 0) := h2.2.2.2.1.curry_right
      change analyticOrderAt (((fun w : ℂ ↦ w - wx 0) ^ m) * (fun w : ℂ ↦ u (xc, w))) (wx 0) = _
      rw [analyticOrderAt_mul hpow_an hu_w, analyticOrderAt_centeredMonomial,
        hu_w.analyticOrderAt_eq_zero.2 h2.2.2.1, add_zero]
    exact complexIntersectionMult_pair_eq_of_analyticOrderAt hFw hGw hFz
      h2.2.2.2.2.1.curry_right hwx_val hFξ hG_ord

private lemma isGeneralizedDiscriminant_swap_eqs {d : ℕ} {R : Type*} [CommRing R]
    {f g : MvPolynomial (Fin d ⊕ Fin 2) R} {D : MvPolynomial (Fin d) R}
    (hD : IsGeneralizedDiscriminant ![f, g] D) : IsGeneralizedDiscriminant ![g, f] D := by
  rw [isGeneralizedDiscriminant_iff] at hD ⊢
  refine Ideal.span_le.2 (fun p hp ↦ ?_) hD
  rcases hp with ⟨i, rfl⟩ | rfl
  · fin_cases i
    · exact Ideal.subset_span (Or.inl ⟨1, rfl⟩)
    · exact Ideal.subset_span (Or.inl ⟨0, rfl⟩)
  · have hneg : fiberJacobianDet ![f, g] = -fiberJacobianDet ![g, f] := by
      rw [fiberJacobianDet_two, fiberJacobianDet_two]; ring
    rw [hneg]; exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span (Or.inr rfl))

private lemma pderiv_rename_equiv {σ τ : Type*} {R : Type*} [CommRing R] (e : σ ≃ τ) (k : τ)
    (f : MvPolynomial σ R) :
    MvPolynomial.pderiv k (MvPolynomial.rename e f) =
      MvPolynomial.rename e (MvPolynomial.pderiv (e.symm k) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a j ha =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add,
      map_mul, map_mul, MvPolynomial.rename_X, ha]
    congr 1
    by_cases hjk : e j = k
    · have hj : j = e.symm k := by rw [← hjk, e.symm_apply_apply]
      subst hj; simp
    · simp [MvPolynomial.pderiv_X_of_ne hjk,
        MvPolynomial.pderiv_X_of_ne (show j ≠ e.symm k from
          fun h ↦ hjk (by rw [h, e.apply_symm_apply]))]

private lemma isGeneralizedDiscriminant_swap_vars {d : ℕ} {R : Type*} [CommRing R]
    {f g : MvPolynomial (Fin d ⊕ Fin 2) R} {D : MvPolynomial (Fin d) R}
    (hD : IsGeneralizedDiscriminant ![f, g] D) :
    let e : Fin d ⊕ Fin 2 ≃ Fin d ⊕ Fin 2 := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1)
    IsGeneralizedDiscriminant ![MvPolynomial.rename e f, MvPolynomial.rename e g] D := by
  intro e
  rw [isGeneralizedDiscriminant_iff] at hD ⊢
  let φ := (MvPolynomial.renameEquiv R e).toRingHom
  have hD_map : φ (MvPolynomial.rename Sum.inl D) = MvPolynomial.rename Sum.inl D := by
    change MvPolynomial.rename e (MvPolynomial.rename Sum.inl D) = MvPolynomial.rename Sum.inl D
    rw [MvPolynomial.rename_rename]; congr 1
  rw [← hD_map]
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun p hp ↦ ?_) (Ideal.mem_map_of_mem φ hD)
  rcases hp with ⟨i, rfl⟩ | rfl
  · fin_cases i
    · exact Ideal.subset_span (Or.inl ⟨0, rfl⟩)
    · exact Ideal.subset_span (Or.inl ⟨1, rfl⟩)
  · rw [SetLike.mem_coe, Ideal.mem_comap]
    change MvPolynomial.rename e (fiberJacobianDet ![f, g]) ∈ _
    have hneg : MvPolynomial.rename e (fiberJacobianDet ![f, g]) =
        -fiberJacobianDet ![MvPolynomial.rename e f, MvPolynomial.rename e g] := by
      rw [fiberJacobianDet_two, fiberJacobianDet_two, map_sub, map_mul, map_mul,
        pderiv_rename_equiv, pderiv_rename_equiv, pderiv_rename_equiv, pderiv_rename_equiv]
      rw [show e.symm (Sum.inr 0) = Sum.inr 1 from rfl,
        show e.symm (Sum.inr 1) = Sum.inr 0 from rfl]; ring
    rw [hneg]; exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span (Or.inr rfl))

private lemma specializeBase_rename_swap {d : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : Fin d → S) (f : MvPolynomial (Fin d ⊕ Fin 2) R) :
    let e : Fin d ⊕ Fin 2 ≃ Fin d ⊕ Fin 2 := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1)
    specializeBase φ x (MvPolynomial.rename e f) =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (specializeBase φ x f) := by
  intro e
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a k ha =>
    rw [map_mul, MvPolynomial.rename_X, specializeBase_mul, specializeBase_mul, map_mul, ha]
    congr 1
    cases k with
    | inl i =>
      rw [show e (Sum.inl i) = Sum.inl i from rfl, specializeBase_X_inl, MvPolynomial.rename_C]
    | inr j =>
      rw [show e (Sum.inr j) = Sum.inr (Equiv.swap (0 : Fin 2) 1 j) from rfl,
        specializeBase_X_inr, specializeBase_X_inr, MvPolynomial.rename_X]

private lemma exists_local_analytic_real_branch_of_pderiv_zero_ne_zero {d dim : ℕ}
    {f g : MvPolynomial (Fin d ⊕ Fin 2) ℝ} {D : MvPolynomial (Fin d) ℝ}
    (hD : IsGeneralizedDiscriminant ![f, g] D) (hD_ne : D ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold dim S)
    (hD_ord : ∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ S) {y₀ : Fin 2 → ℝ} {m : ℕ} (hm_pos : 0 < m)
    (hf0 : MvPolynomial.eval (Sum.elim x₀ y₀) f = 0)
    (hm : complexIntersectionMult
      ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) f,
        specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) g]
      (fun j ↦ (y₀ j : ℂ)) = (m : ℕ∞))
    (hf0_der : MvPolynomial.eval (Sum.elim x₀ y₀) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0) :
    ∃ (U : Set (Fin d → ℝ)) (V : Set (Fin 2 → ℂ)) (θ : (Fin d → ℝ) → Fin 2 → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ (fun j ↦ (y₀ j : ℂ)) ∈ V ∧
      AnalyticOnNhd ℝ θ U ∧ θ x₀ = y₀ ∧
      (∀ x ∈ S ∩ U, ∀ w ∈ V,
        (MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f) = 0 ∧
         MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g) = 0) ↔
        w = fun j ↦ (θ x j : ℂ)) ∧
      (∀ x ∈ S ∩ U,
        complexIntersectionMult
          ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f,
            specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g]
          (fun j ↦ (θ x j : ℂ)) = (m : ℕ∞)) := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let e : Fin d ⊕ Fin 2 ≃ Fin d ⊕ Fin 2 := Equiv.sumCongr (Equiv.refl _) σ
  let f' := MvPolynomial.rename e f; let g' := MvPolynomial.rename e g
  let y₀' : Fin 2 → ℝ := y₀ ∘ σ
  have hcomp (y : Fin 2 → ℝ) : Sum.elim x₀ (y ∘ σ) ∘ e = Sum.elim x₀ y :=
    funext fun k ↦ by cases k with | inl _ => rfl | inr j => fin_cases j <;> rfl
  have hf0' : MvPolynomial.eval (Sum.elim x₀ y₀') f' = 0 := by
    dsimp only [f', y₀']; rw [MvPolynomial.eval_rename, hcomp]; exact hf0
  have hf1' : MvPolynomial.eval (Sum.elim x₀ y₀') (MvPolynomial.pderiv (Sum.inr 1) f') ≠ 0 := by
    dsimp only [f', y₀']; rw [pderiv_rename_equiv, MvPolynomial.eval_rename, hcomp]; exact hf0_der
  have hsys_eq (x : Fin d → ℝ) :
      ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f',
        specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g'] =
      fun i ↦ MvPolynomial.rename σ
        (![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f,
          specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g] i) :=
    funext fun i ↦ by fin_cases i <;> exact specializeBase_rename_swap _ _ _
  have hm' : complexIntersectionMult
      ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) f',
        specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) g']
      (fun j ↦ (y₀' j : ℂ)) = (m : ℕ∞) := by
    rw [hsys_eq x₀, show (fun j ↦ (y₀' j : ℂ)) = (fun j ↦ (y₀ j : ℂ)) ∘ σ.symm from
      funext fun j ↦ by fin_cases j <;> rfl, complexIntersectionMult_rename_equiv, hm]
  obtain ⟨U, V', θ', hU, hx₀U, hV', hy₀'V', hθ'_an, hθ'0, hiff', hmult'⟩ :=
    exists_local_analytic_real_branch_of_pderiv_one_ne_zero
      (isGeneralizedDiscriminant_swap_vars hD) hD_ne hS hD_ord hx₀ hm_pos hf0' hm' hf1'
  let V : Set (Fin 2 → ℂ) := (fun w : Fin 2 → ℂ ↦ w ∘ σ) ⁻¹' V'
  let θ : (Fin d → ℝ) → Fin 2 → ℝ := fun x ↦ θ' x ∘ σ
  refine ⟨U, V, θ, hU, hx₀U, hV'.preimage (continuous_pi fun j ↦ continuous_apply (σ j)), hy₀'V',
    fun x hx ↦ analyticAt_pi_iff.2 fun j ↦ analyticAt_pi_iff.1 (hθ'_an x hx) (σ j),
    funext fun j ↦ by simp [θ, hθ'0, y₀', σ], fun x hx w hw ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 := hiff' x hx (w ∘ σ) hw
    have hev (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ) :
        MvPolynomial.eval (w ∘ σ) (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ))
          (MvPolynomial.rename e p)) =
          MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) p) := by
      rw [specializeBase_rename_swap, MvPolynomial.eval_rename]
      exact congrArg (fun u ↦ MvPolynomial.eval u _) (funext fun j ↦ by fin_cases j <;> rfl)
    rw [hev f, hev g] at h1
    exact h1.trans ⟨fun h ↦ funext fun j ↦ by simpa [θ, σ] using congrFun h (σ j),
      fun h ↦ funext fun j ↦ by simpa [θ, σ] using congrFun h (σ j)⟩
  · have hm_x := hmult' x hx
    rwa [hsys_eq x, show (fun j ↦ (θ' x j : ℂ)) = (fun j ↦ (θ x j : ℂ)) ∘ σ.symm from
      funext fun j ↦ by fin_cases j <;> rfl, complexIntersectionMult_rename_equiv] at hm_x

/-- **Local real analytic branch continuation** for a regular real common zero `(x₀, y₀)` of a
two-variable real polynomial system `(f, g)` above a `dim`-dimensional real analytic submanifold
`S ⊆ ℝ^d` along which a nonzero generalized discriminant `D` has constant ambient order.

Near `(x₀, y₀)`, there exist open neighborhoods `U ∋ x₀` in `ℝ^d` and `V ∋ y₀` in `ℂ²` together
with a real analytic map `θ : U → ℝ²` with `θ x₀ = y₀` such that for every `x ∈ S ∩ U`,
`(θ x)_ℂ` is the unique complex common zero of `(f(x, ·), g(x, ·))` in `V` and has constant local
complex intersection multiplicity `m`. -/
theorem exists_local_analytic_real_branch_of_pderiv_ne_zero {d dim : ℕ}
    {f g : MvPolynomial (Fin d ⊕ Fin 2) ℝ} {D : MvPolynomial (Fin d) ℝ}
    (hD : IsGeneralizedDiscriminant ![f, g] D) (hD_ne : D ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold dim S)
    (hD_ord : ∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ S) {y₀ : Fin 2 → ℝ} {m : ℕ} (hm_pos : 0 < m)
    (hf0 : MvPolynomial.eval (Sum.elim x₀ y₀) f = 0)
    (hg0 : MvPolynomial.eval (Sum.elim x₀ y₀) g = 0)
    (hm : complexIntersectionMult
      ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) f,
        specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) g]
      (fun j ↦ (y₀ j : ℂ)) = (m : ℕ∞))
    (hreg :
      MvPolynomial.eval (Sum.elim x₀ y₀) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x₀ y₀) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x₀ y₀) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x₀ y₀) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0) :
    ∃ (U : Set (Fin d → ℝ)) (V : Set (Fin 2 → ℂ)) (θ : (Fin d → ℝ) → Fin 2 → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ (fun j ↦ (y₀ j : ℂ)) ∈ V ∧
      AnalyticOnNhd ℝ θ U ∧ θ x₀ = y₀ ∧
      (∀ x ∈ S ∩ U, ∀ w ∈ V,
        (MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f) = 0 ∧
         MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g) = 0) ↔
        w = fun j ↦ (θ x j : ℂ)) ∧
      (∀ x ∈ S ∩ U,
        complexIntersectionMult
          ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f,
            specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g]
          (fun j ↦ (θ x j : ℂ)) = (m : ℕ∞)) := by
  have hswap_mult (x : Fin d → ℝ) (w : Fin 2 → ℂ) :
      complexIntersectionMult
        ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g,
          specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f] w =
        complexIntersectionMult
          ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f,
            specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g] w := by
    have hcomp : ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g,
        specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f] =
        ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f,
          specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g] ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, complexIntersectionMult_comp_equiv]
  rcases hreg with hf0' | hf1' | hg0' | hg1'
  · exact exists_local_analytic_real_branch_of_pderiv_zero_ne_zero
      hD hD_ne hS hD_ord hx₀ hm_pos hf0 hm hf0'
  · exact exists_local_analytic_real_branch_of_pderiv_one_ne_zero
      hD hD_ne hS hD_ord hx₀ hm_pos hf0 hm hf1'
  · obtain ⟨U, V, θ, hU, hx₀U, hV, hy₀V, hθ_an, hθ0, hiff, hmult⟩ :=
      exists_local_analytic_real_branch_of_pderiv_zero_ne_zero
        (isGeneralizedDiscriminant_swap_eqs hD) hD_ne hS hD_ord hx₀ hm_pos hg0
        ((hswap_mult x₀ _).trans hm) hg0'
    exact ⟨U, V, θ, hU, hx₀U, hV, hy₀V, hθ_an, hθ0,
      fun x hx w hw ↦ and_comm.trans (hiff x hx w hw),
      fun x hx ↦ (hswap_mult x _).symm.trans (hmult x hx)⟩
  · obtain ⟨U, V, θ, hU, hx₀U, hV, hy₀V, hθ_an, hθ0, hiff, hmult⟩ :=
      exists_local_analytic_real_branch_of_pderiv_one_ne_zero
        (isGeneralizedDiscriminant_swap_eqs hD) hD_ne hS hD_ord hx₀ hm_pos hg0
        ((hswap_mult x₀ _).trans hm) hg1'
    exact ⟨U, V, θ, hU, hx₀U, hV, hy₀V, hθ_an, hθ0,
      fun x hx w hw ↦ and_comm.trans (hiff x hx w hw),
      fun x hx ↦ (hswap_mult x _).symm.trans (hmult x hx)⟩

end LocalRealBranch

end PaperLib.AlgebraicGeometry
