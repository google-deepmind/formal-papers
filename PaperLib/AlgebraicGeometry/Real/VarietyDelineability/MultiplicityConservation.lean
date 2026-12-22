module

public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.Basic

import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.WeierstrassResultant
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.Order
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod

/-!
# Local Multiplicity Conservation for Plane Polynomial Systems

Local lower semicontinuity and conservation of complex intersection multiplicity for two-variable
polynomial systems at isolated complex common zeros, established via linear shear invariance,
Weierstrass preparation in the fiber variable, and the Weierstrass resultant-order bridge.

## Main declarations

- `PaperLib.AlgebraicGeometry.complexIntersectionMult_shear`: invariance of complex intersection
  multiplicity under a linear shear `(y_0, y_1) ↦ (y_0 + c y_1, y_1)`.
- `PaperLib.AlgebraicGeometry.exists_lower_bound_sum_complexIntersectionMult_in_nhds`: local lower
  semicontinuity of total complex intersection multiplicity in a neighborhood of an isolated
  complex common zero of a two-variable real polynomial system.

## References

* James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu, *Iterated Resultants and
  Rational Functions in Real Quantifier Elimination*, arXiv:2312.16210 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open AlgebraicGeometry Filter Function Metric Polynomial Set Topology TauCeti.Polynomial

namespace PaperLib.AlgebraicGeometry

private abbrev MP2 := MvPolynomial (Fin 2) ℂ

private noncomputable abbrev X₂ (i : Fin 2) : MP2 := MvPolynomial.X i

private noncomputable abbrev C₂ (a : ℂ) : MP2 := MvPolynomial.C a

/-! ### 1. Shear Invariance of Complex Intersection Multiplicity -/

section ShearInvariance

private def ringEquivOfHomInv {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (g : B →+* A) (hfg : ∀ b, f (g b) = b) (hgf : ∀ a, g (f a) = a) : A ≃+* B where
  toFun := f; invFun := g; left_inv := hgf; right_inv := hfg
  map_mul' := f.map_mul; map_add' := f.map_add

private theorem length_quotient_eq_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {I₁ : Ideal R₁} {I₂ : Ideal R₂} (e : (R₁ ⧸ I₁) ≃+* (R₂ ⧸ I₂)) :
    Module.length R₁ (R₁ ⧸ I₁) = Module.length R₂ (R₂ ⧸ I₂) := by
  rw [Module.length_eq_of_surjective (R := R₁ ⧸ I₁) Ideal.Quotient.mk_surjective,
    Module.length_eq_of_surjective (R := R₂ ⧸ I₂) Ideal.Quotient.mk_surjective]
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : (R₁ ⧸ I₁) →ₛₗ[e.toRingHom] (R₂ ⧸ I₂) := ⟨e.toAddHom, e.map_mul⟩
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f e.bijective)]

private theorem complexIntersectionMult_eq_of_algEquiv {t : ℕ}
    {G H : Fin t → MvPolynomial (Fin t) ℂ} {w v : Fin t → ℂ}
    (e : MvPolynomial (Fin t) ℂ ≃ₐ[ℂ] MvPolynomial (Fin t) ℂ)
    (heval : ∀ p, MvPolynomial.eval v (e p) = MvPolynomial.eval w p)
    (hGH : ∀ i, H i = e (G i)) : complexIntersectionMult H v = complexIntersectionMult G w := by
  have hmap : (maximalIdealAt w).primeCompl.map e.toRingEquiv.toRingHom.toMonoidHom =
      (maximalIdealAt v).primeCompl := by
    ext q; simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff]
    exact ⟨fun ⟨p, hp, hpq⟩ h0 ↦ hp (by have : e p = q := hpq; rw [← heval p, this, h0]),
      fun hq ↦ ⟨e.symm q, fun h0 ↦ hq (by rw [← e.apply_symm_apply q, heval, h0]),
        e.apply_symm_apply q⟩⟩
  let Rw := Localization.AtPrime (maximalIdealAt w)
  let Rv := Localization.AtPrime (maximalIdealAt v)
  let eloc : Rw ≃+* Rv := IsLocalization.ringEquivOfRingEquiv Rw Rv e.toRingEquiv hmap
  let I₁ := Ideal.span (range fun i ↦ algebraMap (MvPolynomial (Fin t) ℂ) Rw (G i))
  let I₂ := Ideal.span (range fun i ↦ algebraMap (MvPolynomial (Fin t) ℂ) Rv (H i))
  have heloc_G (i : Fin t) : eloc (algebraMap _ Rw (G i)) = algebraMap _ Rv (H i) := by
    rw [IsLocalization.ringEquivOfRingEquiv_eq, AlgEquiv.coe_toRingEquiv, ← hGH i]
  have hI₁ : ∀ a ∈ I₁, ((Ideal.Quotient.mk I₂).comp eloc.toRingHom) a = 0 := fun a ha ↦
    RingHom.mem_ker.1 <| (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, heloc_G i, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (mem_range_self i))) ha
  have hI₂ : ∀ a ∈ I₂, ((Ideal.Quotient.mk I₁).comp eloc.symm.toRingHom) a = 0 := fun a ha ↦
    RingHom.mem_ker.1 <| (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe]; dsimp only
      rw [← heloc_G i, eloc.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (mem_range_self i))) ha
  let f := Ideal.Quotient.lift I₁ ((Ideal.Quotient.mk I₂).comp eloc.toRingHom) hI₁
  let g := Ideal.Quotient.lift I₂ ((Ideal.Quotient.mk I₁).comp eloc.symm.toRingHom) hI₂
  rw [complexIntersectionMult_def, complexIntersectionMult_def]
  refine (length_quotient_eq_of_ringEquiv (ringEquivOfHomInv f g (fun y ↦ ?_) (fun x ↦ ?_))).symm
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y; simp [f, g]
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; simp [f, g]

/-- Invariance of complex intersection multiplicity under a linear shear
`X 0 ↦ X 0 + c * X 1`, `X 1 ↦ X 1`. -/
theorem complexIntersectionMult_shear (G : Fin 2 → MvPolynomial (Fin 2) ℂ) (c : ℂ)
    (w : Fin 2 → ℂ) :
    complexIntersectionMult
      (fun i ↦ MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1,
        MvPolynomial.X 1] (G i))
      ![w 0 - c * w 1, w 1] = complexIntersectionMult G w := by
  let e : MP2 ≃ₐ[ℂ] MP2 := AlgEquiv.ofAlgHom (MvPolynomial.aeval ![X₂ 0 + C₂ c * X₂ 1, X₂ 1])
    (MvPolynomial.aeval ![X₂ 0 - C₂ c * X₂ 1, X₂ 1])
    (by ext j; fin_cases j <;> simp) (by ext j; fin_cases j <;> simp)
  refine complexIntersectionMult_eq_of_algEquiv e (fun p ↦ ?_) (fun _ ↦ rfl)
  change (MvPolynomial.aeval ![w 0 - c * w 1, w 1])
    ((MvPolynomial.aeval ![X₂ 0 + C₂ c * X₂ 1, X₂ 1]) p) = (MvPolynomial.aeval w) p
  rw [MvPolynomial.comp_aeval_apply]
  exact congrArg (fun u ↦ MvPolynomial.aeval u p) (_root_.funext fun j ↦ by fin_cases j <;> simp)

end ShearInvariance

/-! ### 5. Shear Selection, Weierstrass Preparation, and Local Multiplicity Conservation -/

section MultiplicityConservation

private theorem ne_zero_of_finite_common_zeros {F G : MP2} {w₀ : Fin 2 → ℂ}
    (hfin : {w : Fin 2 → ℂ | MvPolynomial.eval w F = 0 ∧ MvPolynomial.eval w G = 0}.Finite)
    (hF0 : MvPolynomial.eval w₀ F = 0) (hG0 : MvPolynomial.eval w₀ G = 0) : F ≠ 0 ∧ G ≠ 0 := by
  have hsingle : ∀ H : MP2, MvPolynomial.eval w₀ H = 0 →
      ¬ {w : Fin 2 → ℂ | MvPolynomial.eval w H = 0}.Finite := by
    intro H hH0 hHfin
    let slice (y₀ : ℂ) : ℂ[X] := MvPolynomial.aeval ![C y₀, X] H
    have hslice_eval (y₀ y₁ : ℂ) : (slice y₀).eval y₁ = MvPolynomial.eval ![y₀, y₁] H := by
      change aeval y₁ (MvPolynomial.aeval ![C y₀, X] H) = MvPolynomial.aeval ![y₀, y₁] H
      rw [MvPolynomial.comp_aeval_apply]
      exact congrArg (fun u ↦ MvPolynomial.aeval u H)
        (_root_.funext fun j ↦ by fin_cases j <;> simp)
    by_cases h0 : ∃ y₀ : ℂ, slice y₀ = 0
    · obtain ⟨y₀, hy₀⟩ := h0
      have hinj : Injective (fun y₁ : ℂ ↦ (![y₀, y₁] : Fin 2 → ℂ)) := fun _ _ h ↦ by
        simpa using congrFun h 1
      have hsub : (fun y₁ : ℂ ↦ (![y₀, y₁] : Fin 2 → ℂ)) '' univ ⊆
          {w | MvPolynomial.eval w H = 0} := by
        rintro _ ⟨y₁, _, rfl⟩; change MvPolynomial.eval ![y₀, y₁] H = 0
        rw [← hslice_eval, hy₀, eval_zero]
      exact infinite_univ (Finite.of_finite_image (hHfin.subset hsub) hinj.injOn)
    · push Not at h0
      have hpos : ∃ y₀ : ℂ, 0 < (slice y₀).natDegree := by
        by_contra! hall
        have hC := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hall (w₀ 0)))
        have hev : (slice (w₀ 0)).eval (w₀ 1) = 0 := by
          rw [hslice_eval, show ![w₀ 0, w₀ 1] =
            w₀ from _root_.funext fun j ↦ by fin_cases j <;> rfl]
          exact hH0
        rw [hC, eval_C] at hev; exact h0 (w₀ 0) (by rw [hC, hev, map_zero])
      obtain ⟨y₀, hy₀_pos⟩ := hpos; set k := (slice y₀).natDegree
      let H_poly : ℂ[X][X] := MvPolynomial.aeval (![C (X : ℂ[X]), (X : ℂ[X][X])]) H
      let q : ℂ[X] := H_poly.coeff k
      have hq_eval (y : ℂ) : q.eval y = (slice y).coeff k := by
        have hmap : H_poly.map (evalRingHom y) = slice y := by
          change (mapRingHom (evalRingHom y)).comp
            (MvPolynomial.aeval (![C (X : ℂ[X]), (X : ℂ[X][X])])).toRingHom H =
            (MvPolynomial.aeval ![C y, X]).toRingHom H
          congr 1; apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro j; fin_cases j <;> simp
        rw [← hmap, coeff_map]; rfl
      have hq_ne : q ≠ 0 := fun hq0 ↦ by
        have := hq_eval y₀; rw [hq0, eval_zero] at this
        exact (leadingCoeff_ne_zero.2 (h0 y₀)) this.symm
      have hinf : {y : ℂ | q.eval y ≠ 0}.Infinite :=
        (infinite_univ.sdiff <| (q.roots.toFinset.finite_toSet).subset fun y hy ↦ by
          simpa [mem_roots hq_ne] using hy).mono fun y (hy : y ∈ univ \ {y | q.eval y = 0}) ↦ hy.2
      have hex (y : ℂ) (hy : q.eval y ≠ 0) : ∃ y₁ : ℂ, MvPolynomial.eval ![y, y₁] H = 0 := by
        have hk_le : k ≤ (slice y).natDegree := le_natDegree_of_ne_zero (hq_eval y ▸ hy)
        have hne0 : (slice y).natDegree ≠ 0 := by omega
        obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_root (slice y) (by
          rw [degree_eq_natDegree (h0 y)]; intro hd; exact hne0 (WithBot.coe_injective hd))
        exact ⟨y₁, hslice_eval y y₁ ▸ hy₁⟩
      choose y₁ hy₁ using hex
      have hinj : InjOn (fun y : ℂ ↦ if h : q.eval y ≠ 0 then (![y, y₁ y h] : Fin 2 → ℂ) else 0)
          {y : ℂ | q.eval y ≠ 0} := fun a ha b hb hab ↦ by
        change q.eval a ≠ 0 at ha; change q.eval b ≠ 0 at hb; dsimp only at hab
        split_ifs at hab; simpa using congrFun hab 0
      have hsub : (fun y : ℂ ↦ if h : q.eval y ≠ 0 then (![y, y₁ y h] : Fin 2 → ℂ) else 0) ''
          {y : ℂ | q.eval y ≠ 0} ⊆ {w | MvPolynomial.eval w H = 0} := by
        rintro _ ⟨y, hy, rfl⟩; change q.eval y ≠ 0 at hy; change MvPolynomial.eval _ H = 0
        dsimp only; split_ifs; exact hy₁ y hy
      exact hinf (Finite.of_finite_image (hHfin.subset hsub) hinj)
  exact ⟨fun hF ↦ hsingle G hG0 (by simpa [hF] using hfin),
    fun hG ↦ hsingle F hF0 (by simpa [hG] using hfin)⟩

private theorem exists_good_shear {F G : MP2} (hF : F ≠ 0) (hG : G ≠ 0) :
    ∃ c : ℂ, (∃ y : ℂ, MvPolynomial.eval ![c * y, y] F ≠ 0) ∧
      (∃ y : ℂ, MvPolynomial.eval ![c * y, y] G ≠ 0) := by
  have hprod_ne : X₂ 1 * F * G ≠ 0 := mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 1) hF) hG
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → ℂ, MvPolynomial.eval v (X₂ 1 * F * G) ≠ 0 := by
    by_contra! hall; exact hprod_ne (MvPolynomial.funext_iff.2 fun v ↦ by simp [hall v])
  simp only [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hv
  refine ⟨v 0 / v 1, ⟨v 1, ?_⟩, ⟨v 1, ?_⟩⟩ <;>
    · rw [show ![v 0 / v 1 * v 1, v 1] = v from _root_.funext fun j ↦ by
        fin_cases j <;> simp [div_mul_cancel₀ _ hv.1.1]]
      first | exact hv.1.2 | exact hv.2

private theorem exists_common_root_of_resultant_eq_zero {P Q : ℂ[X]} (hP : P.Monic)
    (hres : P.resultant Q = 0) : ∃ y : ℂ, P.eval y = 0 ∧ Q.eval y = 0 := by
  have hncop : ¬ IsCoprime P Q := (resultant_eq_zero_iff.1 hres).2
  let D := EuclideanDomain.gcd P Q
  have hD_ne : D ≠ 0 := fun h0 ↦ hP.ne_zero (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_left P Q))
  have hD_nu : ¬ IsUnit D := fun hu ↦ hncop <| by
    obtain ⟨u, hu_eq⟩ := hu.exists_right_inv
    refine ⟨EuclideanDomain.gcdA P Q * u, EuclideanDomain.gcdB P Q * u, ?_⟩
    have hg := EuclideanDomain.gcd_eq_gcd_ab P Q
    calc EuclideanDomain.gcdA P Q * u * P + EuclideanDomain.gcdB P Q * u * Q
        = (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) * u := by ring
      _ = D * u := by rw [← hg]
      _ = 1 := hu_eq
  have hD_deg : D.degree ≠ 0 := fun h0 ↦ hD_nu <| by
    rw [eq_C_of_degree_eq_zero h0]; exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc0 ↦
      hD_ne (by rw [eq_C_of_degree_eq_zero h0, hc0, map_zero]))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root D hD_deg
  exact ⟨y, eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left P Q) hy,
    eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right P Q) hy⟩

private theorem analyticAt_resultant_monicOfCoeff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a b : ℕ} {c₁ : Fin a → E → ℂ} {c₂ : Fin b → E → ℂ} {p₀ : E}
    (hc₁ : ∀ i, AnalyticAt ℂ (c₁ i) p₀) (hc₂ : ∀ j, AnalyticAt ℂ (c₂ j) p₀) :
    AnalyticAt ℂ (fun p ↦ (monicOfCoeff fun i ↦ c₁ i p).resultant
      (monicOfCoeff fun j ↦ c₂ j p)) p₀ := by
  have hcoeff {k : ℕ} {cf : Fin k → E → ℂ} (hcf : ∀ i, AnalyticAt ℂ (cf i) p₀) (m : ℕ) :
      AnalyticAt ℂ (fun p ↦ (monicOfCoeff fun i ↦ cf i p).coeff m) p₀ := by
    by_cases hm : m < k
    · rw [show (fun p ↦ (monicOfCoeff fun i ↦ cf i p).coeff m) = cf ⟨m, hm⟩ from
        _root_.funext fun p ↦ coeff_monicOfCoeff _ ⟨m, hm⟩]; exact hcf ⟨m, hm⟩
    · rcases eq_or_lt_of_le (not_lt.1 hm) with rfl | hgt
      · rw [show (fun p ↦ (monicOfCoeff fun i ↦ cf i p).coeff k) = fun _ ↦ 1 from
          _root_.funext fun p ↦ coeff_monicOfCoeff_self _]; exact analyticAt_const
      · rw [show (fun p ↦ (monicOfCoeff fun i ↦ cf i p).coeff m) = fun _ ↦ 0 from
          _root_.funext fun p ↦ coeff_eq_zero_of_natDegree_lt
            ((natDegree_monicOfCoeff (R := ℂ) _).symm ▸ hgt)]; exact analyticAt_const
  have hfn : (fun p ↦ (monicOfCoeff fun i ↦ c₁ i p).resultant (monicOfCoeff fun j ↦ c₂ j p)) =
      fun p ↦ ((monicOfCoeff fun i ↦ c₁ i p).sylvester (monicOfCoeff fun j ↦ c₂ j p) a b).det :=
    _root_.funext fun p ↦ by
      simp only [resultant]; rw [natDegree_monicOfCoeff, natDegree_monicOfCoeff]
  rw [hfn]; simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ analyticAt_const.fun_mul <|
    Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_
  simp only [sylvester, Matrix.of_apply]
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₁ ↦ ?_) i
  · by_cases h : (j₁ : ℕ) ≤ (σ (Fin.castAdd b j₁) : ℕ) ∧ (σ (Fin.castAdd b j₁) : ℕ) ≤ (j₁ : ℕ) + b
    · simpa [h] using hcoeff hc₂ ((σ (Fin.castAdd b j₁) : ℕ) - (j₁ : ℕ))
    · simpa [h] using analyticAt_const
  · by_cases h : (j₁ : ℕ) ≤ (σ (Fin.natAdd a j₁) : ℕ) ∧ (σ (Fin.natAdd a j₁) : ℕ) ≤ (j₁ : ℕ) + a
    · simpa [h] using hcoeff hc₁ ((σ (Fin.natAdd a j₁) : ℕ) - (j₁ : ℕ))
    · simpa [h] using analyticAt_const

private theorem eventually_roots_norm_lt_of_coeff_tendsto_zero {E : Type*} [TopologicalSpace E]
    {a : ℕ} {c : Fin a → E → ℂ} {p₀ : E}
    (hc : ∀ i, ContinuousAt (c i) p₀) (hc0 : ∀ i, c i p₀ = 0) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ p in 𝓝 p₀, ∀ y : ℂ, (monicOfCoeff fun i ↦ c i p).IsRoot y → ‖y‖ < R := by
  have hbound : ∀ i : Fin a, ∀ᶠ p in 𝓝 p₀, ‖c i p‖ ≤ (R / 4) ^ (a - (i : ℕ)) := fun i ↦ by
    filter_upwards [(hc i).norm.eventually (gt_mem_nhds
      (by simpa [hc0 i] using pow_pos (by linarith : 0 < R / 4) (a - (i : ℕ))))] with p hp
    exact hp.le
  filter_upwards [eventually_all.2 hbound] with p hp y hy
  have hnorm : ‖y‖ ≤ 2 * (R / 4) := IsRoot.norm_le_two_mul (monic_monicOfCoeff _) (fun k hk ↦ by
    rw [natDegree_monicOfCoeff] at hk ⊢; simpa [coeff_monicOfCoeff _ ⟨k, hk⟩] using hp ⟨k, hk⟩) hy
  linarith

/-- Local lower semicontinuity (conservation) of complex intersection multiplicity for a
two-variable real polynomial system `(f, g)` near an isolated complex common zero `w₀`. -/
theorem exists_lower_bound_sum_complexIntersectionMult_in_nhds {d : ℕ}
    (f g : MvPolynomial (Fin d ⊕ Fin 2) ℝ) {x₀ : Fin d → ℝ} {w₀ : Fin 2 → ℂ} {m₀ : ℕ}
    (hfin : {w : Fin 2 → ℂ |
      MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) f) = 0 ∧
      MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) g) = 0}.Finite)
    (hm₀ : complexIntersectionMult
      ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) f,
        specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x₀ i : ℂ)) g] w₀ = (m₀ : ℕ∞))
    (hm₀_pos : 0 < m₀) {V : Set (Fin 2 → ℂ)} (hV : IsOpen V) (hw₀ : w₀ ∈ V) :
    ∀ᶠ x in 𝓝 x₀, ∀ (W WV : Finset (Fin 2 → ℂ)),
      (↑W : Set (Fin 2 → ℂ)) = {w : Fin 2 → ℂ |
        MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f) = 0 ∧
        MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g) = 0} →
      (∀ w, w ∈ WV ↔ w ∈ W ∧ w ∈ V) →
      (m₀ : ℕ∞) ≤ ∑ w ∈ WV,
        complexIntersectionMult
          ![specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f,
            specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) g] w := by
  classical
  let x₀_c : Fin d → ℂ := fun i ↦ (x₀ i : ℂ)
  let spec (z : Fin d → ℂ) (h : MvPolynomial (Fin d ⊕ Fin 2) ℝ) : MP2 :=
    specializeBase (algebraMap ℝ ℂ) z h
  have hw₀_zero : MvPolynomial.eval w₀ (spec x₀_c f) = 0 ∧ MvPolynomial.eval w₀ (spec x₀_c g) = 0 :=
    let h := complexIntersectionMult_pos_iff.1 (by rw [hm₀]; exact_mod_cast hm₀_pos); ⟨h 0, h 1⟩
  have htr_f0 : MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j)) (spec x₀_c f) ≠ 0 ∧
      MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j)) (spec x₀_c g) ≠ 0 := by
    refine ne_zero_of_finite_common_zeros ?_
      (by change MvPolynomial.aeval 0 _ =
        0; rw [MvPolynomial.comp_aeval_apply]; simpa using hw₀_zero.1)
      (by change MvPolynomial.aeval 0 _ =
        0; rw [MvPolynomial.comp_aeval_apply]; simpa using hw₀_zero.2)
    refine (hfin.preimage (f := fun u : Fin 2 → ℂ ↦ u + w₀)
      (fun _ _ _ _ h ↦ add_right_cancel h)).subset fun u hu ↦ ?_
    change MvPolynomial.eval (u + w₀) (spec x₀_c f) = 0 ∧
      MvPolynomial.eval (u + w₀) (spec x₀_c g) = 0
    have hev (H : MP2) : MvPolynomial.eval u (MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j)) H) =
        MvPolynomial.eval (u + w₀) H := by
      change MvPolynomial.aeval u _ = MvPolynomial.aeval (u + w₀) H
      rw [MvPolynomial.comp_aeval_apply]
      exact congrArg (fun v ↦ MvPolynomial.aeval v H) (_root_.funext fun j ↦ by simp)
    rw [← hev, ← hev]; exact hu
  obtain ⟨c, ⟨yF, hyF⟩, ⟨yG, hyG⟩⟩ := exists_good_shear htr_f0.1 htr_f0.2
  let Φ (u : Fin 2 → ℂ) : Fin 2 → ℂ := ![u 0 + c * u 1 + w₀ 0, u 1 + w₀ 1]
  have hΦ_0 : Φ ![0, 0] = w₀ := _root_.funext fun j ↦ by fin_cases j <;> simp [Φ]
  have hΦ_inj : Injective Φ := fun u v huv ↦ by
    have h0 := congrFun huv 0; have h1 := congrFun huv 1
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hu1 : u 1 = v 1 := by linear_combination h1
    ext j; fin_cases j
    · change u 0 = v 0; linear_combination h0 - c * hu1
    · exact hu1
  let transform (H : MP2) : MP2 := MvPolynomial.aeval ![X₂ 0 + C₂ c * X₂ 1, X₂ 1]
    (MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j)) H)
  have htr_eval (H : MP2) (u : Fin 2 → ℂ) :
      MvPolynomial.eval u (transform H) = MvPolynomial.eval (Φ u) H := by
    change MvPolynomial.aeval u _ = MvPolynomial.aeval (Φ u) H
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    exact congrArg (fun v ↦ MvPolynomial.aeval v H)
      (_root_.funext fun j ↦ by fin_cases j <;> simp [Φ])
  have htr_mult (z : Fin d → ℂ) (u : Fin 2 → ℂ) :
      complexIntersectionMult ![transform (spec z f), transform (spec z g)] u =
        complexIntersectionMult ![spec z f, spec z g] (Φ u) := by
    have h1 := complexIntersectionMult_shear
      ![MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j)) (spec z f),
        MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j)) (spec z g)] c ![u 0 + c * u 1, u 1]
    have hu_eq : ![(![u 0 + c * u 1, u 1] : Fin 2 → ℂ) 0 - c * (![u 0 + c * u 1, u 1] : Fin 2 →
      ℂ) 1,
        (![u 0 + c * u 1, u 1] : Fin 2 → ℂ) 1] = u := _root_.funext fun j ↦ by fin_cases j <;> simp
    have hsys1 : (fun i : Fin 2 ↦ MvPolynomial.aeval ![X₂ 0 + C₂ c * X₂ 1, X₂ 1]
        (![MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j)) (spec z f),
          MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j)) (spec z g)] i)) =
        ![transform (spec z f), transform (spec z g)] :=
          _root_.funext fun i ↦ by fin_cases i <;> rfl
    rw [hu_eq, hsys1] at h1
    have h2 := complexIntersectionMult_translate ![spec z f, spec z g] ![u 0 + c * u 1, u 1] w₀
    have hsys2 : (fun i : Fin 2 ↦ MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j))
        (![spec z f, spec z g] i)) =
        ![MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j)) (spec z f),
          MvPolynomial.aeval (fun j ↦ X₂ j + C₂ (w₀ j)) (spec z g)] :=
      _root_.funext fun i ↦ by fin_cases i <;> rfl
    have hΦ_eq : (![u 0 + c * u 1, u 1] : Fin 2 → ℂ) + w₀ = Φ u :=
      _root_.funext fun j ↦ by fin_cases j <;> simp [Φ]
    rw [hsys2, hΦ_eq] at h2; exact h1.trans h2
  have hΦ_cont : Continuous fun p : ℂ × ℂ ↦ Φ ![p.1, p.2] := continuous_pi fun j ↦ by
    fin_cases j
    · exact ((continuous_fst.add (continuous_const.mul continuous_snd)).add continuous_const)
    · exact continuous_snd.add continuous_const
  obtain ⟨r_V, hr_V, hball_V⟩ := isOpen_iff.1 (hV.preimage hΦ_cont) (0, 0)
    (by change Φ ![0, 0] ∈ V; rwa [hΦ_0])
  let F_an : ((Fin d → ℂ) × ℂ) × ℂ → ℂ :=
    fun q ↦ MvPolynomial.eval ![q.1.2, q.2] (transform (spec q.1.1 f))
  let G_an : ((Fin d → ℂ) × ℂ) × ℂ → ℂ :=
    fun q ↦ MvPolynomial.eval ![q.1.2, q.2] (transform (spec q.1.1 g))
  have han_poly (h : MvPolynomial (Fin d ⊕ Fin 2) ℝ) :
      AnalyticAt ℂ (fun q : ((Fin d → ℂ) × ℂ) × ℂ ↦
        MvPolynomial.eval ![q.1.2, q.2] (transform (spec q.1.1 h))) ((x₀_c, 0), 0) := by
    rw [show (fun q : ((Fin d → ℂ) × ℂ) × ℂ ↦
        MvPolynomial.eval ![q.1.2, q.2] (transform (spec q.1.1 h))) =
        fun q ↦ MvPolynomial.aeval (Sum.elim q.1.1 (Φ ![q.1.2, q.2]))
          (MvPolynomial.map (algebraMap ℝ ℂ) h) from _root_.funext fun q ↦ by
      rw [htr_eval, eval_specializeBase, MvPolynomial.aeval_map_algebraMap]; rfl]
    refine AnalyticAt.aeval_mvPolynomial (fun k ↦ ?_) _
    cases k with
    | inl i => exact ((analyticAt_pi_iff.1 analyticAt_fst) i).comp_of_eq analyticAt_fst rfl
    | inr j =>
      fin_cases j
      · exact (((analyticAt_snd.comp_of_eq analyticAt_fst rfl).fun_add
          (analyticAt_const.fun_mul analyticAt_snd)).fun_add analyticAt_const)
      · exact analyticAt_snd.fun_add analyticAt_const
  have hord_ne_top (H : MP2) (y₁ : ℂ) (hy₁ : MvPolynomial.eval ![c * y₁, y₁] H ≠ 0) :
      analyticOrderAt (fun y : ℂ ↦ MvPolynomial.eval ![0, y]
        (MvPolynomial.aeval ![X₂ 0 + C₂ c * X₂ 1, X₂ 1] H)) 0 ≠ ⊤ := by
    let p : ℂ[X] := MvPolynomial.aeval ![C c * X, X] H
    have hp_eq : (fun y : ℂ ↦ MvPolynomial.eval ![0, y]
        (MvPolynomial.aeval ![X₂ 0 + C₂ c * X₂ 1, X₂ 1] H)) = fun y ↦ p.eval y :=
      _root_.funext fun y ↦ by
        change MvPolynomial.aeval ![0, y] _ = aeval y _
        rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
        exact congrArg (fun u ↦ MvPolynomial.aeval u H)
          (_root_.funext fun j ↦ by fin_cases j <;> simp)
    have hp_ne : p ≠ 0 := fun h0 ↦ hy₁ <| by
      have : p.eval y₁ = MvPolynomial.eval ![c * y₁, y₁] H := by
        change aeval y₁ _ = MvPolynomial.aeval ![c * y₁, y₁] H; rw [MvPolynomial.comp_aeval_apply]
        exact congrArg (fun u ↦ MvPolynomial.aeval u H)
          (_root_.funext fun j ↦ by fin_cases j <;> simp)
      rw [← this, h0, eval_zero]
    rw [hp_eq, analyticOrderAt_eval hp_ne 0]; exact ENat.natCast_ne_top _
  set a := analyticOrderNatAt (fun y ↦ F_an ((x₀_c, 0), y)) 0
  set b := analyticOrderNatAt (fun y ↦ G_an ((x₀_c, 0), y)) 0
  have ha_eq : analyticOrderAt (fun y ↦ F_an ((x₀_c, 0), y)) 0 = (a : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (hord_ne_top _ yF hyF)).symm
  have hb_eq : analyticOrderAt (fun y ↦ G_an ((x₀_c, 0), y)) 0 = (b : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (hord_ne_top _ yG hyG)).symm
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 ↦ by
    have h0 : F_an ((x₀_c, 0), 0) = 0 := by dsimp only [F_an]; rw [htr_eval, hΦ_0]; exact hw₀_zero.1
    have hF_an : AnalyticAt ℂ (fun y ↦ F_an ((x₀_c, 0), y)) 0 :=
      (han_poly f).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    exact (hF_an.analyticOrderAt_eq_zero.1 (by rw [ha_eq, ha0]; rfl)) h0
  obtain ⟨c₁, u₁, hc₁, hc₁0, hu₁, hu₁0, hprep₁⟩ := (han_poly f).exists_weierstrassPreparation ha_eq
  obtain ⟨c₂, u₂, hc₂, hc₂0, hu₂, hu₂0, hprep₂⟩ := (han_poly g).exists_weierstrassPreparation hb_eq
  obtain ⟨r_p, hr_p, hball_p⟩ := Metric.eventually_nhds_iff.1 (by
    filter_upwards [hprep₁, hprep₂, hu₁.eventually_analyticAt, hu₁.continuousAt.eventually_ne hu₁0,
      hu₂.eventually_analyticAt, hu₂.continuousAt.eventually_ne hu₂0] with q h1 h2 h3 h4 h5 h6
    exact ⟨by simpa only [sub_zero] using h1, by simpa only [sub_zero] using h2, h3, h4, h5, h6⟩ :
      ∀ᶠ q in 𝓝 (((x₀_c, (0 : ℂ)), (0 : ℂ))),
        F_an q = (monicOfCoeff fun i ↦ c₁ i q.1).eval q.2 * u₁ q ∧
        G_an q = (monicOfCoeff fun j ↦ c₂ j q.1).eval q.2 * u₂ q ∧
        AnalyticAt ℂ u₁ q ∧ u₁ q ≠ 0 ∧ AnalyticAt ℂ u₂ q ∧ u₂ q ≠ 0)
  obtain ⟨r_c, hr_c, hball_c⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 fun i ↦ (hc₁ i).eventually_analyticAt).and
      (eventually_all.2 fun j ↦ (hc₂ j).eventually_analyticAt))
  let r₁ : ℝ := min r_V r_p; have hr₁ : 0 < r₁ := lt_min hr_V hr_p
  obtain ⟨r_rt, hr_rt, hball_rt⟩ := Metric.eventually_nhds_iff.1
    (eventually_roots_norm_lt_of_coeff_tendsto_zero (fun i ↦ (hc₁ i).continuousAt) hc₁0 hr₁)
  let r_base : ℝ := min (min r₁ r_c) r_rt; have hr_base : 0 < r_base :=
    lt_min (lt_min hr₁ hr_c) hr_rt
  let R_an : (Fin d → ℂ) × ℂ → ℂ := fun p ↦
    (monicOfCoeff fun i ↦ c₁ i p).resultant (monicOfCoeff fun j ↦ c₂ j p)
  have hR_an : AnalyticAt ℂ R_an (x₀_c, 0) := analyticAt_resultant_monicOfCoeff hc₁ hc₂
  have hbridge_pt (z : Fin d → ℂ) (t₀ : ℂ) (hz : dist z x₀_c < r_base) (ht₀ : dist t₀ 0 < r_base) :
      (∀ i, AnalyticAt ℂ (fun t ↦ c₁ i (z, t)) t₀) ∧ (∀ j, AnalyticAt ℂ (fun t ↦ c₂ j (z, t)) t₀) ∧
      (∀ y ∈ (monicOfCoeff fun i ↦ c₁ i (z, t₀)).roots.toFinset, dist y 0 < r₁ ∧
        ∃ v₁ v₂ : ℂ × ℂ → ℂ, AnalyticAt ℂ v₁ (t₀, y) ∧ v₁ (t₀, y) ≠ 0 ∧
          AnalyticAt ℂ v₂ (t₀, y) ∧ v₂ (t₀, y) ≠ 0 ∧
          (∀ᶠ p in 𝓝 (t₀, y), MvPolynomial.eval ![p.1, p.2] (transform (spec z f)) =
            (monicOfCoeff fun i ↦ c₁ i (z, p.1)).eval p.2 * v₁ p) ∧
          (∀ᶠ p in 𝓝 (t₀, y), MvPolynomial.eval ![p.1, p.2] (transform (spec z g)) =
            (monicOfCoeff fun j ↦ c₂ j (z, p.1)).eval p.2 * v₂ p)) := by
    have hzt_rc : dist (z, t₀) (x₀_c, 0) < r_c := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _)))
        (lt_of_lt_of_le ht₀ ((min_le_left _ _).trans (min_le_right _ _)))
    have hzt_rt : dist (z, t₀) (x₀_c, 0) < r_rt := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le hz (min_le_right _ _)) (lt_of_lt_of_le ht₀ (min_le_right _ _))
    have ⟨hc₁_p, hc₂_p⟩ := hball_c hzt_rc
    refine ⟨fun i ↦ (hc₁_p i).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
      fun j ↦ (hc₂_p j).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl, fun y hy ↦ ?_⟩
    have hy_d : dist y 0 < r₁ := by
      simpa [dist_zero_right] using
        hball_rt hzt_rt y (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy))
    have hq_rp : dist ((z, t₀), y) ((x₀_c, 0), 0) < r_p := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt (max_lt
        (lt_of_lt_of_le hz (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
        (lt_of_lt_of_le ht₀ (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))))
        (lt_of_lt_of_le hy_d (min_le_right _ _))
    have ⟨_, _, hu₁_q, hu₁_ne, hu₂_q, hu₂_ne⟩ := hball_p hq_rp
    have hmap_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ ((z, p.1), p.2)) (t₀, y) :=
      (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
    have hmap_nhds : ∀ᶠ p in 𝓝 (t₀, y), dist ((z, p.1), p.2) ((x₀_c, 0), 0) < r_p :=
      (hmap_an.continuousAt.tendsto.eventually
        (isOpen_ball.mem_nhds (mem_ball.2 hq_rp))).mono fun _ hp ↦ mem_ball.1 hp
    refine ⟨hy_d, fun p ↦ u₁ ((z, p.1), p.2), fun p ↦ u₂ ((z, p.1), p.2),
      hu₁_q.comp_of_eq hmap_an rfl, hu₁_ne, hu₂_q.comp_of_eq hmap_an rfl, hu₂_ne,
      hmap_nhds.mono fun p hp ↦ (hball_p hp).1, hmap_nhds.mono fun p hp ↦ (hball_p hp).2.1⟩
  have hR_x0_ne_top : analyticOrderAt (fun t ↦ R_an (x₀_c, t)) 0 ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]; intro hzero
    obtain ⟨r_z, hr_z, hball_z⟩ := Metric.eventually_nhds_iff.1 hzero
    let r_inf := min r_base r_z; have hr_inf : 0 < r_inf := lt_min hr_base hr_z
    have hex_y (t : ℂ) (ht : dist t 0 < r_inf) : ∃ y : ℂ,
        MvPolynomial.eval (Φ ![t, y]) (spec x₀_c f) = 0 ∧
        MvPolynomial.eval (Φ ![t, y]) (spec x₀_c g) = 0 := by
      obtain ⟨y, hyP, hyQ⟩ := exists_common_root_of_resultant_eq_zero
        (monic_monicOfCoeff _) (hball_z (lt_of_lt_of_le ht (min_le_right _ _)))
      have hy_rt : ‖y‖ < r₁ := hball_rt (by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hr_rt (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _)))) y hyP
      have ⟨hFeq, hGeq, _⟩ := hball_p (y := ((x₀_c, t), y)) (by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self]
        exact max_lt (max_lt hr_p (lt_of_lt_of_le ht (((min_le_left _ _).trans
          ((min_le_left _ _).trans (min_le_left _ _))).trans (min_le_right _ _))))
          (by simpa [dist_zero_right] using lt_of_lt_of_le hy_rt (min_le_right _ _)))
      refine ⟨y, ?_, ?_⟩
      · rw [← htr_eval]; change F_an ((x₀_c, t), y) = 0; rw [hFeq, hyP, zero_mul]
      · rw [← htr_eval]; change G_an ((x₀_c, t), y) = 0; rw [hGeq, hyQ, zero_mul]
    choose y_fn hy_fn using hex_y
    have hinf_ball : (ball (0 : ℂ) r_inf).Infinite := by
      refine infinite_of_injective_forall_mem (fun m n h ↦ by
        have h1 : r_inf / (m + 2 : ℝ) = r_inf / (n + 2 : ℝ) := Complex.ofReal_injective h
        have hm : (0 : ℝ) < m + 2 := by positivity
        have hn : (0 : ℝ) < n + 2 := by positivity
        rw [div_eq_div_iff hm.ne' hn.ne'] at h1; exact_mod_cast (by nlinarith : (m : ℝ) = n) :
          Injective fun n : ℕ ↦ ((r_inf / (n + 2 : ℝ) : ℝ) : ℂ)) fun n ↦ by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_lt_self hr_inf (by linarith)
    have hinj_Φ : InjOn (fun t : ℂ ↦ if h : dist t 0 < r_inf then Φ ![t, y_fn t h] else 0)
        (ball 0 r_inf) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      rw [mem_ball] at ht₁ ht₂; simp only [ht₁, ht₂, ↓reduceDIte] at heq
      simpa using congrFun (hΦ_inj heq) 0
    have hsub : (fun t : ℂ ↦ if h : dist t 0 < r_inf then Φ ![t, y_fn t h] else 0) ''
        ball 0 r_inf ⊆ {w | MvPolynomial.eval w (spec x₀_c f) = 0 ∧
          MvPolynomial.eval w (spec x₀_c g) = 0} := by
      rintro _ ⟨t, ht, rfl⟩; rw [mem_ball] at ht; simp only [ht, ↓reduceDIte]; exact hy_fn t ht
    exact hinf_ball (Finite.of_finite_image (hfin.subset hsub) hinj_Φ)
  set r₀ := analyticOrderNatAt (fun t ↦ R_an (x₀_c, t)) 0
  have hr₀_eq : analyticOrderAt (fun t ↦ R_an (x₀_c, t)) 0 = (r₀ : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hR_x0_ne_top).symm
  have hr₀_eq_m₀ : r₀ = m₀ := by
    have ⟨hc₁_0, hc₂_0, hu_0⟩ := hbridge_pt x₀_c 0 (by simp [hr_base]) (by simp [hr_base])
    have hP₀_X : (monicOfCoeff fun i ↦ c₁ i (x₀_c, 0)) = X ^ a := by
      ext k; by_cases hk : k < a
      · rw [coeff_monicOfCoeff _ ⟨k, hk⟩, hc₁0 ⟨k, hk⟩, coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne]
      · rcases eq_or_lt_of_le (not_lt.1 hk) with rfl | hgt
        · rw [coeff_monicOfCoeff_self, coeff_X_pow_self]
        · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_monicOfCoeff (R := ℂ) _).symm ▸ hgt),
            coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']
    have hroots0 : ∀ y ∈ (monicOfCoeff fun i ↦ c₁ i (x₀_c, 0)).roots.toFinset, y = 0 :=
      fun y hy ↦ by
      have hr := isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy)
      rw [hP₀_X, IsRoot.def, eval_pow, eval_X] at hr; exact eq_zero_of_pow_eq_zero hr
    exact (analyticOrderAt_resultant_bridge hc₁_0 hc₂_0 (fun y hy ↦ (hu_0 y hy).2) hr₀_eq).2
      m₀ ha_pos hroots0 (by rw [htr_mult, hΦ_0]; exact hm₀)
  have hord_R : analyticOrderAt (fun t ↦ R_an (x₀_c, t)) 0 = (m₀ : ℕ∞) := hr₀_eq_m₀ ▸ hr₀_eq
  obtain ⟨c_R, u_R, hc_R, hc_R0, hu_R, hu_R0, hprep_R⟩ := hR_an.exists_weierstrassPreparation hord_R
  obtain ⟨r_W, hr_W, hball_W⟩ := Metric.eventually_nhds_iff.1 (by
    filter_upwards [hprep_R, hu_R.eventually_analyticAt, hu_R.continuousAt.eventually_ne hu_R0] with
      p h1 h2 h3
    exact ⟨by simpa only [sub_zero] using h1, h2, h3⟩ :
      ∀ᶠ p in 𝓝 (x₀_c, (0 : ℂ)), R_an p = (monicOfCoeff fun i ↦ c_R i p.1).eval p.2 * u_R p ∧
        AnalyticAt ℂ u_R p ∧ u_R p ≠ 0)
  let r₀' : ℝ := min r_base r_W; have hr₀' : 0 < r₀' := lt_min hr_base hr_W
  obtain ⟨δ_R, hδ_R, hball_δR⟩ := Metric.eventually_nhds_iff.1
    (eventually_roots_norm_lt_of_coeff_tendsto_zero (fun i ↦ (hc_R i).continuousAt) hc_R0 hr₀')
  let δ : ℝ := min r₀' δ_R; have hδ : 0 < δ := lt_min hr₀' hδ_R
  filter_upwards [ball_mem_nhds x₀ hδ] with x hx W WV hW hWV
  let z : Fin d → ℂ := fun i ↦ (x i : ℂ)
  have hz_dist : dist z x₀_c < δ := lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).2 fun i ↦ by
    have hi : dist (z i) (x₀_c i) = dist (x i) (x₀ i) := by
      simp only [z, x₀_c, Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    exact hi.symm ▸ dist_le_pi_dist x x₀ i) (mem_ball.1 hx)
  let W_R : ℂ[X] := monicOfCoeff fun i ↦ c_R i z
  have hWR_deg : m₀ = ∑ t₀ ∈ W_R.roots.toFinset, W_R.rootMultiplicity t₀ := by
    rw [← natDegree_monicOfCoeff (fun i ↦ c_R i z),
      (IsAlgClosed.splits W_R).natDegree_eq_card_roots]
    simp_rw [← count_roots]; exact W_R.roots.toFinset_sum_count_eq.symm
  have hsum_t₀ : (m₀ : ℕ∞) ≤ ∑ t₀ ∈ W_R.roots.toFinset,
      ∑ y ∈ (monicOfCoeff fun i ↦ c₁ i (z, t₀)).roots.toFinset with
        (monicOfCoeff fun j ↦ c₂ j (z, t₀)).eval y = 0,
      complexIntersectionMult ![spec z f, spec z g] (Φ ![t₀, y]) := by
    rw [hWR_deg, Nat.cast_sum]
    refine Finset.sum_le_sum fun t₀ ht₀ ↦ ?_
    have ht₀_d : dist t₀ 0 < r₀' := by
      simpa [dist_zero_right] using hball_δR (lt_of_lt_of_le hz_dist (min_le_right _ _)) t₀
        (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ht₀))
    have ⟨hc₁_t, hc₂_t, hu_t⟩ := hbridge_pt z t₀
      (lt_of_lt_of_le hz_dist ((min_le_left _ _).trans (min_le_left _ _)))
      (lt_of_lt_of_le ht₀_d (min_le_left _ _))
    have hord_t₀ : analyticOrderAt (fun t ↦ R_an (z, t)) t₀ = (W_R.rootMultiplicity t₀ : ℕ∞) := by
      have hzt_rW : dist (z, t₀) (x₀_c, 0) < r_W := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le hz_dist ((min_le_left _ _).trans (min_le_right _ _)))
          (lt_of_lt_of_le ht₀_d (min_le_right _ _))
      have hev_R : (fun t ↦ R_an (z, t)) =ᶠ[𝓝 t₀] fun t ↦ W_R.eval t * u_R (z, t) := by
        filter_upwards [(continuousAt_const.prodMk continuousAt_id).tendsto.eventually
          (isOpen_ball.mem_nhds (mem_ball.2 hzt_rW))] with t ht
        exact (hball_W (mem_ball.1 ht)).1
      have ⟨_, huR_an, huR_ne⟩ := hball_W hzt_rW
      have huR_t : AnalyticAt ℂ (fun t ↦ u_R (z, t)) t₀ :=
        huR_an.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      rw [analyticOrderAt_congr hev_R]
      change analyticOrderAt ((fun t ↦ W_R.eval t) * (fun t ↦ u_R (z, t))) t₀ = _
      rw [analyticOrderAt_mul ((AnalyticOnNhd.eval_polynomial W_R) t₀ trivial) huR_t,
        analyticOrderAt_eval (monic_monicOfCoeff _).ne_zero t₀,
        huR_t.analyticOrderAt_eq_zero.2 huR_ne, add_zero]
    have hbr := (analyticOrderAt_resultant_bridge hc₁_t hc₂_t (fun y hy ↦ (hu_t y hy).2) hord_t₀).1
    exact hbr.trans_eq (Finset.sum_congr rfl fun y _ ↦ htr_mult z ![t₀, y])
  let P_fib (t₀ : ℂ) : Finset ℂ :=
    ((monicOfCoeff fun i ↦ c₁ i (z, t₀)).roots.toFinset).filter fun y ↦
      (monicOfCoeff fun j ↦ c₂ j (z, t₀)).eval y = 0
  let pairs : Finset (ℂ × ℂ) := W_R.roots.toFinset.sigma P_fib |>.map
    ⟨fun s ↦ (s.1, s.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all⟩
  have hsum_pairs : (∑ t₀ ∈ W_R.roots.toFinset, ∑ y ∈ P_fib t₀,
      complexIntersectionMult ![spec z f, spec z g] (Φ ![t₀, y])) =
      ∑ p ∈ pairs, complexIntersectionMult ![spec z f, spec z g] (Φ ![p.1, p.2]) := by
    rw [Finset.sum_map, Finset.sum_sigma]; rfl
  let img : Finset (Fin 2 → ℂ) := pairs.image fun p ↦ Φ ![p.1, p.2]
  have hinj_p : InjOn (fun p : ℂ × ℂ ↦ Φ ![p.1, p.2]) (↑pairs : Set (ℂ × ℂ)) :=
    fun _ _ _ _ h ↦ Prod.ext (by simpa using congrFun (hΦ_inj h) 0)
      (by simpa using congrFun (hΦ_inj h) 1)
  have hsub_W : img ⊆ WV := by
    intro w hw; obtain ⟨⟨t₀, y⟩, hp, rfl⟩ := Finset.mem_image.1 hw
    simp only [pairs, Finset.mem_map, Finset.mem_sigma, P_fib, Finset.mem_filter] at hp
    obtain ⟨⟨t₀', y'⟩, ⟨ht₀, hyP, hyQ⟩, hEq⟩ := hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
    have ht₀_d : dist t₀ 0 < r₀' := by
      simpa [dist_zero_right] using hball_δR (lt_of_lt_of_le hz_dist (min_le_right _ _)) t₀
        (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ht₀))
    have ⟨_, _, hu_t⟩ := hbridge_pt z t₀
      (lt_of_lt_of_le hz_dist ((min_le_left _ _).trans (min_le_left _ _)))
      (lt_of_lt_of_le ht₀_d (min_le_left _ _))
    have ⟨hy_d, _, _, _, _, _, _, hF_ev, hG_ev⟩ := hu_t y hyP
    refine (hWV _).2 ⟨by
      rw [← Finset.mem_coe, hW]; refine ⟨?_, ?_⟩
      · rw [← htr_eval, hF_ev.self_of_nhds, isRoot_of_mem_roots (Multiset.mem_toFinset.1 hyP),
        zero_mul]
      · rw [← htr_eval, hG_ev.self_of_nhds, hyQ, zero_mul], hball_V (by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le ht₀_d (((min_le_left _ _).trans
          ((min_le_left _ _).trans (min_le_left _ _))).trans (min_le_left _ _)))
          (lt_of_lt_of_le hy_d (min_le_left _ _)))⟩
  calc (m₀ : ℕ∞)
      ≤ ∑ p ∈ pairs, complexIntersectionMult ![spec z f, spec z g] (Φ ![p.1, p.2]) :=
        hsum_pairs ▸ hsum_t₀
    _ = ∑ w ∈ img, complexIntersectionMult ![spec z f, spec z g] w :=
        (Finset.sum_image fun _ ha _ hb h ↦ hinj_p ha hb h).symm
    _ ≤ ∑ w ∈ WV, complexIntersectionMult ![spec z f, spec z g] w :=
        Finset.sum_le_sum_of_subset hsub_W

end MultiplicityConservation

end PaperLib.AlgebraicGeometry
