/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Analysis.Analytic.Germ

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Germ
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.SingularDirection
import TauCeti.RingTheory.Ideal.Quotient.Finite

/-!
# Local Noetherian Structure and Multi-Index Factorization for Real-Analytic Germs

This module develops the commutative algebra of real-analytic function germs
`TauCeti.analyticGerms ℝ a` needed for Denef–van den Dries quantifier elimination of `ℝ_an^D`:

- `Real.analyticGermEval`: evaluation homomorphism `analyticGerms ℝ a →+* ℝ`.
- `Real.isLocalRing_analyticGerms`: `TauCeti.analyticGerms ℝ a` is a local ring whose maximal
  ideal consists of germs vanishing at `a`.
- `Real.isDomain_analyticGerms`: `TauCeti.analyticGerms ℝ a` is an integral domain.
- `Real.isNoetherianRing_analyticGerms`: **Real Rückert Basis Theorem** —
  `TauCeti.analyticGerms ℝ a` is a Noetherian ring on every finite-dimensional real normed space.
- `Real.exists_multiIndex_noetherian_factorization`: **Krull-Intersection Multi-Index
  Factorization** — any real-analytic `f(x, y)` at `(x₀, y₀)` admits a finite expansion
  `f(x, y) = ∑_{|α|≤D} a_α(x) ((y - y₀)^α + ∑_{|β|=D+1} (y - y₀)^β w_{β, α}(x, y))`
  such that for any nonzero coefficient tuple `b`, the fiber function `y ↦ ∑ b_α P_α(x, y)` is
  never identically zero near `y₀`.
-/

public section

open Filter Module Topology
open scoped BigOperators

namespace Real

/-! ### Section 1: Evaluation and Local Ring Structure -/

section LocalRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of a real-analytic germ at its base point `a`. -/
noncomputable def analyticGermEval (a : E) : TauCeti.analyticGerms ℝ a →+* ℝ :=
  Filter.Germ.valueRingHom.comp (TauCeti.analyticGerms ℝ a).subtype

/-- Evaluation of the germ of an analytic function `f` at `a` equals `f a`. -/
@[simp]
lemma analyticGermEval_ofAnalyticAt {a : E} {f : E → ℝ} (hf : AnalyticAt ℝ f a) :
    analyticGermEval a (TauCeti.analyticGerms.ofAnalyticAt f hf) = f a := by
  rw [analyticGermEval, RingHom.comp_apply, Subring.coe_subtype,
    TauCeti.analyticGerms.coe_ofAnalyticAt]
  rfl

/-- A real-analytic germ at `a` is a unit if and only if its value at `a` is nonzero. -/
lemma isUnit_analyticGerm_iff {a : E} {φ : TauCeti.analyticGerms ℝ a} :
    IsUnit φ ↔ analyticGermEval a φ ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : analyticGermEval a (u * u⁻¹ : TauCeti.analyticGerms ℝ a) = 1 := by
      rw [Units.mul_inv, map_one]
    rw [map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro hne
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    have hfa : f a ≠ 0 := by simpa using hne
    refine isUnit_iff_exists_inv.2 ⟨TauCeti.analyticGerms.ofAnalyticAt _ (hf.inv hfa), ?_⟩
    rw [← TauCeti.analyticGerms.ofAnalyticAt_mul, ← TauCeti.analyticGerms.ofAnalyticAt_one]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr
      ((hf.continuousAt.eventually_ne hfa).mono fun _ hx ↦ mul_inv_cancel₀ hx)

/-- The ring `TauCeti.analyticGerms ℝ a` of real-analytic germs at `a` is a local ring. -/
theorem isLocalRing_analyticGerms (a : E) : IsLocalRing (TauCeti.analyticGerms ℝ a) := by
  have _ : Nontrivial (TauCeti.analyticGerms ℝ a) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congrArg (analyticGermEval a) h)⟩⟩
  refine IsLocalRing.of_nonunits_add fun φ ψ hφ hψ hu ↦ ?_
  have hφ0 : analyticGermEval a φ = 0 := by
    by_contra h; exact hφ (isUnit_analyticGerm_iff.2 h)
  have hψ0 : analyticGermEval a ψ = 0 := by
    by_contra h; exact hψ (isUnit_analyticGerm_iff.2 h)
  have hne : analyticGermEval a (φ + ψ) ≠ 0 := isUnit_analyticGerm_iff.1 hu
  rw [map_add, hφ0, hψ0, add_zero] at hne
  exact hne rfl

/-- The maximal ideal of `TauCeti.analyticGerms ℝ a` is the kernel of evaluation at `a`. -/
lemma mem_maximalIdeal_analyticGerms_iff {a : E} [IsLocalRing (TauCeti.analyticGerms ℝ a)]
    {φ : TauCeti.analyticGerms ℝ a} :
    φ ∈ IsLocalRing.maximalIdeal (TauCeti.analyticGerms ℝ a) ↔
      analyticGermEval a φ = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_analyticGerm_iff, not_not]

/-- The ring `TauCeti.analyticGerms ℝ a` of real-analytic germs at `a` is an integral domain. -/
theorem isDomain_analyticGerms (a : E) : IsDomain (TauCeti.analyticGerms ℝ a) :=
  inferInstance

end LocalRing

/-! ### Section 2: Real Rückert Basis Theorem -/

section Noetherian

private theorem isNoetherianRing_analyticGerms_of_finrank_eq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : finrank ℝ V = 0) (a : V) :
    IsNoetherianRing (TauCeti.analyticGerms ℝ a) := by
  have hV' : ∀ y : V, y = a := fun y ↦
    (finrank_zero_iff_forall_zero.1 hV y).trans (finrank_zero_iff_forall_zero.1 hV a).symm
  have hbij : Function.Bijective (analyticGermEval a) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun φ hφ ↦ ?_, fun r ↦
      ⟨TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ r) analyticAt_const,
        analyticGermEval_ofAnalyticAt _⟩⟩
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    rw [← TauCeti.analyticGerms.ofAnalyticAt_zero]
    refine TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun y ↦ ?_)
    rw [hV' y]
    simpa using hφ
  exact isNoetherianRing_of_ringEquiv ℝ (RingEquiv.ofBijective (analyticGermEval a) hbij).symm

/-- Inductive step for the real Rückert Basis Theorem on `(Fin n → ℝ) × ℝ`. -/
private theorem isNoetherianRing_analyticGerms_prod {n : ℕ}
    (hBase : ∀ x : Fin n → ℝ, IsNoetherianRing (TauCeti.analyticGerms ℝ x))
    (p : (Fin n → ℝ) × ℝ) :
    IsNoetherianRing (TauCeti.analyticGerms ℝ p) := by
  refine (isNoetherianRing_iff_ideal_fg _).2 fun I ↦ ?_
  rcases eq_or_ne I ⊥ with rfl | hI₀
  · exact Submodule.fg_bot
  obtain ⟨φ, hφI, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₀
  obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
  have hf0 : ¬ f =ᶠ[𝓝 p] 0 := fun h ↦ hφ0 (by
    rw [← TauCeti.analyticGerms.ofAnalyticAt_zero]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr h)
  -- Put `f` in general position in the last variable via a linear automorphism `L`.
  obtain ⟨L, ⟨x₁, t₁⟩, hLq, hslice⟩ :=
    hf.exists_continuousLinearEquiv_analyticOrderAt_ne_top hf0
  let d : ℕ := WithTop.untop (analyticOrderAt (fun t ↦ f (L (x₁, t))) t₁) hslice
  have hd : analyticOrderAt (fun t ↦ (f ∘ L) (x₁, t)) t₁ = d := by
    exact (WithTop.coe_untop _ hslice).symm
  have hfL : AnalyticAt ℝ (f ∘ L) (x₁, t₁) := hf.comp_of_eq (L.analyticAt (x₁, t₁)) hLq
  obtain ⟨c, u, hc, hc0, hu, hu0, hfac⟩ := hfL.exists_weierstrassPreparation_real hd
  let σ : TauCeti.analyticGerms ℝ p ≃+* TauCeti.analyticGerms ℝ (x₁, t₁) :=
    TauCeti.analyticGerms.equivOfInverse L L.symm (L.analyticAt (x₁, t₁))
      (L.symm.analyticAt p) hLq
      (Filter.EventuallyEq.of_eq (funext L.symm_apply_apply))
      (Filter.EventuallyEq.of_eq (funext L.apply_symm_apply))
  have hσφ : σ (TauCeti.analyticGerms.ofAnalyticAt f hf) =
      TauCeti.analyticGerms.ofAnalyticAt (f ∘ L) hfL := by
    dsimp only [σ]
    rw [TauCeti.analyticGerms.equivOfInverse_apply,
      TauCeti.analyticGerms.pullback_ofAnalyticAt]
  -- Define the Weierstrass polynomial germ `P` and verify `Pgerm ∈ J`.
  let Pfun : (Fin n → ℝ) × ℝ → ℝ := fun q ↦
    (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i q.1)).eval (q.2 - t₁)
  have hPfun : AnalyticAt ℝ Pfun (x₁, t₁) := by
    have heq : Pfun = fun q ↦ (q.2 - t₁) ^ d +
        ∑ i : Fin d, c i q.1 * (q.2 - t₁) ^ (i : ℕ) := by
      ext q; simp [Pfun, TauCeti.Polynomial.eval_monicOfCoeff]
    rw [heq]
    refine ((analyticAt_snd.sub analyticAt_const).pow d).add ?_
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
      ((hc i).comp analyticAt_fst).mul ((analyticAt_snd.sub analyticAt_const).pow (i : ℕ))
  let Pgerm : TauCeti.analyticGerms ℝ (x₁, t₁) :=
    TauCeti.analyticGerms.ofAnalyticAt Pfun hPfun
  let ugerm : TauCeti.analyticGerms ℝ (x₁, t₁) := TauCeti.analyticGerms.ofAnalyticAt u hu
  have hfac_germ : σ (TauCeti.analyticGerms.ofAnalyticAt f hf) = Pgerm * ugerm := by
    rw [hσφ, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr hfac
  have hu_unit : IsUnit ugerm := isUnit_analyticGerm_iff.2 (by simpa [ugerm] using hu0)
  let J : Ideal (TauCeti.analyticGerms ℝ (x₁, t₁)) :=
    Ideal.span {σ.toRingHom (TauCeti.analyticGerms.ofAnalyticAt f hf)}
  have hP_mem_span : Pgerm ∈ J := by
    obtain ⟨uinv, huinv⟩ := isUnit_iff_exists_inv.1 hu_unit
    have hEq : Pgerm = σ.toRingHom (TauCeti.analyticGerms.ofAnalyticAt f hf) * uinv := by
      change Pgerm = σ (TauCeti.analyticGerms.ofAnalyticAt f hf) * uinv
      rw [hfac_germ, mul_assoc, huinv, mul_one]
    rw [hEq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  -- Make `analyticGerms ℝ (x₁, t₁)` an algebra over `analyticGerms ℝ x₁` via `Prod.fst`.
  let pb : TauCeti.analyticGerms ℝ x₁ →+* TauCeti.analyticGerms ℝ (x₁, t₁) :=
    TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl
  let _ : Algebra (TauCeti.analyticGerms ℝ x₁) (TauCeti.analyticGerms ℝ (x₁, t₁)) :=
    pb.toAlgebra
  have _ : IsNoetherianRing (TauCeti.analyticGerms ℝ x₁) := hBase x₁
  -- By Weierstrass division, the quotient by `J` is spanned by `1, ..., (t - t₁)^(d-1)`.
  have hfin : Module.Finite (TauCeti.analyticGerms ℝ x₁)
      (TauCeti.analyticGerms ℝ (x₁, t₁) ⧸ J) := by
    let gen : Fin d → TauCeti.analyticGerms ℝ (x₁, t₁) ⧸ J := fun i ↦
      Ideal.Quotient.mk J (TauCeti.analyticGerms.ofAnalyticAt
        (fun q : (Fin n → ℝ) × ℝ ↦ (q.2 - t₁) ^ (i : ℕ))
        ((analyticAt_snd.sub analyticAt_const).pow (i : ℕ)))
    refine Module.finite_def.2 (Submodule.fg_def.2 ⟨Set.range gen, Set.finite_range gen, ?_⟩)
    rw [eq_top_iff]
    intro z _
    obtain ⟨ψ, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨g, hg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
    obtain ⟨q, r, hq, hr, hdiv⟩ := hg.exists_weierstrassDivision_monicOfCoeff_real hc hc0
    let qgerm := TauCeti.analyticGerms.ofAnalyticAt q hq
    let rfun : Fin d → TauCeti.analyticGerms ℝ x₁ :=
      fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (r i) (hr i)
    have hsum_eq : TauCeti.analyticGerms.ofAnalyticAt g hg =
        Pgerm * qgerm + ∑ i : Fin d, pb (rfun i) *
          TauCeti.analyticGerms.ofAnalyticAt
            (fun q : (Fin n → ℝ) × ℝ ↦ (q.2 - t₁) ^ (i : ℕ))
            ((analyticAt_snd.sub analyticAt_const).pow (i : ℕ)) := by
      have hterm : ∀ i : Fin d, pb (rfun i) *
          TauCeti.analyticGerms.ofAnalyticAt
            (fun q : (Fin n → ℝ) × ℝ ↦ (q.2 - t₁) ^ (i : ℕ))
            ((analyticAt_snd.sub analyticAt_const).pow (i : ℕ)) =
          TauCeti.analyticGerms.ofAnalyticAt
            (fun q : (Fin n → ℝ) × ℝ ↦ r i q.1 * (q.2 - t₁) ^ (i : ℕ))
            (((hr i).comp (analyticAt_fst (p := (x₁, t₁)))).mul
              ((analyticAt_snd.sub analyticAt_const).pow (i : ℕ))) := fun i ↦ by
        simp only [pb, rfun, TauCeti.analyticGerms.pullback_ofAnalyticAt]
        rw [← TauCeti.analyticGerms.ofAnalyticAt_mul]
        rfl
      have hfin_sum : (∑ i : Fin d,
          TauCeti.analyticGerms.ofAnalyticAt
            (fun q : (Fin n → ℝ) × ℝ ↦ r i q.1 * (q.2 - t₁) ^ (i : ℕ))
            (((hr i).comp (analyticAt_fst (p := (x₁, t₁)))).mul
              ((analyticAt_snd.sub analyticAt_const).pow (i : ℕ)))) =
          TauCeti.analyticGerms.ofAnalyticAt
            (fun q : (Fin n → ℝ) × ℝ ↦ ∑ i : Fin d, r i q.1 * (q.2 - t₁) ^ (i : ℕ))
            (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
              ((hr i).comp (analyticAt_fst (p := (x₁, t₁)))).mul
                ((analyticAt_snd.sub analyticAt_const).pow (i : ℕ))) := by
        apply Subtype.ext
        rw [← Subring.subtype_apply, ← Subring.subtype_apply]
        simp only [map_sum, Subring.subtype_apply, TauCeti.analyticGerms.coe_ofAnalyticAt]
        change (∑ i : Fin d,
          Germ.coeRingHom (𝓝 (x₁, t₁))
            (fun q : (Fin n → ℝ) × ℝ ↦ r i q.1 * (q.2 - t₁) ^ (i : ℕ))) =
          Germ.coeRingHom (𝓝 (x₁, t₁))
            (fun q : (Fin n → ℝ) × ℝ ↦ ∑ i : Fin d, r i q.1 * (q.2 - t₁) ^ (i : ℕ))
        rw [← map_sum]
        exact Germ.coe_eq.2 (Eventually.of_forall fun q ↦ by simp [Finset.sum_apply])
      simp_rw [hterm]
      rw [hfin_sum, ← TauCeti.analyticGerms.ofAnalyticAt_mul,
        ← TauCeti.analyticGerms.ofAnalyticAt_add]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr hdiv
    rw [hsum_eq, map_add, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ hP_mem_span),
      zero_add, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hsmul : Ideal.Quotient.mk J (pb (rfun i) *
        TauCeti.analyticGerms.ofAnalyticAt
          (fun q : (Fin n → ℝ) × ℝ ↦ (q.2 - t₁) ^ (i : ℕ))
          ((analyticAt_snd.sub analyticAt_const).pow (i : ℕ))) =
        rfun i • gen i := by
      rw [map_mul]
      rfl
    rw [hsmul]
    exact Submodule.smul_mem _ (rfun i) (Submodule.subset_span ⟨i, rfl⟩)
  have _ : Module.Finite (TauCeti.analyticGerms ℝ x₁)
      (TauCeti.analyticGerms ℝ (x₁, t₁) ⧸ J) := hfin
  have hσI : (I.map σ.toRingHom).FG :=
    Ideal.fg_of_le_of_finite_quotient (A := TauCeti.analyticGerms ℝ x₁)
      (I := I.map σ.toRingHom) (J := J)
      (Submodule.fg_span_singleton _)
      ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem σ.toRingHom hφI))
  simpa only [RingEquiv.toRingHom_eq_coe, Ideal.map_of_equiv] using hσI.map σ.symm.toRingHom

private theorem isNoetherianRing_analyticGerms_fin :
    ∀ (n : ℕ) (x : Fin n → ℝ), IsNoetherianRing (TauCeti.analyticGerms ℝ x)
  | 0, x => isNoetherianRing_analyticGerms_of_finrank_eq_zero (by simp) x
  | n + 1, x => by
    let e : (Fin (n + 1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
    have hbase : IsNoetherianRing (TauCeti.analyticGerms ℝ (e x)) :=
      isNoetherianRing_analyticGerms_prod (isNoetherianRing_analyticGerms_fin n) (e x)
    let σ := TauCeti.analyticGerms.equivOfInverse e e.symm (e.analyticAt x)
      (e.symm.analyticAt (e x)) rfl (Eventually.of_forall e.symm_apply_apply)
      (Eventually.of_forall e.apply_symm_apply)
    exact isNoetherianRing_of_ringEquiv (TauCeti.analyticGerms ℝ (e x)) σ

/-- **Real Rückert Basis Theorem**: The ring of real-analytic function germs at any point of a
finite-dimensional real normed space is Noetherian. -/
theorem isNoetherianRing_analyticGerms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : E) :
    IsNoetherianRing (TauCeti.analyticGerms ℝ a) := by
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hbase : IsNoetherianRing (TauCeti.analyticGerms ℝ (e a)) :=
    isNoetherianRing_analyticGerms_fin (finrank ℝ E) (e a)
  let σ := TauCeti.analyticGerms.equivOfInverse e e.symm (e.analyticAt a)
    (e.symm.analyticAt (e a)) rfl (Eventually.of_forall e.symm_apply_apply)
    (Eventually.of_forall e.apply_symm_apply)
  exact isNoetherianRing_of_ringEquiv (TauCeti.analyticGerms ℝ (e a)) σ

end Noetherian

/-! ### Section 3: Multi-Indices, Vertical Hadamard Expansion, and Krull Factorization -/

section MultiIndexFactorization

/-- Total degree `|α| = ∑_j α_j` of a multi-index `α : Fin m → ℕ`. -/
@[expose] def multiIndexDeg {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, α j

lemma multiIndexDeg_def {m : ℕ} (α : Fin m → ℕ) :
    multiIndexDeg α = ∑ j : Fin m, α j := rfl

/-- Shifted monomial `(y - y₀)^α = ∏_j (y_j - y₀_j)^{α_j}`. -/
@[expose] def monomialEval {m : ℕ} (y₀ : Fin m → ℝ) (α : Fin m → ℕ) (y : Fin m → ℝ) : ℝ :=
  ∏ j : Fin m, (y j - y₀ j) ^ α j

lemma monomialEval_def {m : ℕ} (y₀ : Fin m → ℝ) (α : Fin m → ℕ) (y : Fin m → ℝ) :
    monomialEval y₀ α y = ∏ j : Fin m, (y j - y₀ j) ^ α j := rfl

lemma monomialEval_zero {m : ℕ} (y₀ y : Fin m → ℝ) :
    monomialEval y₀ (0 : Fin m → ℕ) y = 1 := by
  simp [monomialEval]

lemma analyticAt_monomialEval {n m : ℕ} (y₀ : Fin m → ℝ) (α : Fin m → ℕ)
    (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    AnalyticAt ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ monomialEval y₀ α q.2) p := by
  simp only [monomialEval_def]
  exact Finset.analyticAt_fun_prod Finset.univ fun j _ ↦
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).analyticAt p.2).comp
      analyticAt_snd).sub analyticAt_const).pow (α j)

lemma multiIndexDeg_add_single {m : ℕ} (α : Fin m → ℕ) (j : Fin m) :
    multiIndexDeg (α + Pi.single j 1) = multiIndexDeg α + 1 := by
  simp [multiIndexDeg, Finset.sum_add_distrib]

lemma monomialEval_add_single {m : ℕ} (y₀ : Fin m → ℝ) (α : Fin m → ℕ) (j : Fin m)
    (y : Fin m → ℝ) :
    monomialEval y₀ (α + Pi.single j 1) y = (y j - y₀ j) * monomialEval y₀ α y := by
  simp only [monomialEval_def, Pi.add_apply]
  have h1 : ∀ i : Fin m,
      (y i - y₀ i) ^ (α i + (Pi.single j (1 : ℕ) : Fin m → ℕ) i) =
        (y i - y₀ i) ^ ((Pi.single j (1 : ℕ) : Fin m → ℕ) i) *
          (y i - y₀ i) ^ α i := fun i ↦ by
    rw [pow_add, mul_comm]
  simp_rw [h1, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Finite set of all multi-indices `α : Fin m → ℕ` of total degree `≤ D`. -/
def multiIndicesLe (m D : ℕ) : Finset (Fin m → ℕ) :=
  ((Finset.univ : Finset (Fin m → Fin (D + 1))).image (fun f j ↦ (f j : ℕ))).filter
    (fun α ↦ multiIndexDeg α ≤ D)

lemma mem_multiIndicesLe_iff {m D : ℕ} {α : Fin m → ℕ} :
    α ∈ multiIndicesLe m D ↔ multiIndexDeg α ≤ D := by
  simp only [multiIndicesLe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hle
  refine ⟨fun j ↦ ⟨α j, Nat.lt_succ_of_le ?_⟩, rfl⟩
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hle

/-- Finite set of all multi-indices `α : Fin m → ℕ` of total degree equal to `k`. -/
def multiIndicesEq (m k : ℕ) : Finset (Fin m → ℕ) :=
  (multiIndicesLe m k).filter (fun α ↦ multiIndexDeg α = k)

lemma mem_multiIndicesEq_iff {m k : ℕ} {α : Fin m → ℕ} :
    α ∈ multiIndicesEq m k ↔ multiIndexDeg α = k := by
  simp only [multiIndicesEq, Finset.mem_filter, mem_multiIndicesLe_iff, and_iff_right_iff_imp]
  intro h; exact h.le

/-- **One-step vertical Hadamard lemma**: for `f(x, y)` analytic at `(x₀, y₀)`,
`f(x, y) = f(x, y₀) + ∑_j (y_j - y₀_j) h_j(x, y)` near `(x₀, y₀)` with `h_j` analytic. -/
lemma exists_vertical_hadamard {n m : ℕ} {f : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    {x₀ : Fin n → ℝ} {y₀ : Fin m → ℝ} (hf : AnalyticAt ℝ f (x₀, y₀)) :
    ∃ h : Fin m → (Fin n → ℝ) × (Fin m → ℝ) → ℝ,
      (∀ j, AnalyticAt ℝ (h j) (x₀, y₀)) ∧
      ∀ᶠ p in 𝓝 (x₀, y₀),
        f p = f (p.1, y₀) + ∑ j : Fin m, (p.2 j - y₀ j) * h j p := by
  let E := (Fin n → ℝ) × (Fin m → ℝ)
  let L0 : E →L[ℝ] E := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).prod 0
  let L1 : E →L[ℝ] E := (0 : E →L[ℝ] (Fin n → ℝ)).prod
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))
  let L : ℝ → E →L[ℝ] E := fun t ↦ L0 + t • L1
  have hLapply : ∀ (t : ℝ) (v : E), L t v = (v.1, t • v.2) := fun t v ↦ by
    have hL0 : L0 v = (v.1, 0) := rfl
    have hL1v : L1 v = (0, v.2) := rfl
    change L0 v + t • L1 v = (v.1, t • v.2)
    rw [hL0, hL1v]
    refine Prod.ext ?_ ?_
    · change (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) ((v.1, 0) + t • (0, v.2)) = v.1
      simp
    · change (LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))
        ((v.1, 0) + t • (0, v.2)) = t • v.2
      simp
  have hLc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hL1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖L t‖ ≤ 1 := fun t ht ↦ by
    refine (L t).opNorm_le_bound zero_le_one fun v ↦ ?_
    rw [one_mul, hLapply, Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact max_le_max_left _ (mul_le_of_le_one_left (norm_nonneg _) ht.2)
  let G : E → E →L[ℝ] ℝ := fun p ↦
    ∫ t in (0 : ℝ)..1, fderiv ℝ f ((x₀, y₀) + L t (p - (x₀, y₀)))
  have hG_an : AnalyticAt ℝ G (x₀, y₀) :=
    hf.fderiv.intervalIntegral_comp hLc.aestronglyMeasurable (.of_forall fun t ht ↦
      hL1 t <| Set.Ioc_subset_Icc_self <| by rwa [Set.uIoc_of_le zero_le_one] at ht)
  let e_j : Fin m → E := fun j ↦ (0, Pi.single j (1 : ℝ))
  refine ⟨fun j p ↦ G p (e_j j), fun j ↦
    ((ContinuousLinearMap.apply ℝ ℝ (e_j j)).analyticAt _).comp hG_an, ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (x₀, y₀) hρ] with p hp
  have hpt : ∀ t : ℝ,
      (x₀, y₀) + L t (p - (x₀, y₀)) = (p.1, y₀ + t • (p.2 - y₀)) := fun t ↦ by
    rw [hLapply]
    refine Prod.ext ?_ ?_
    · change (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
        ((x₀, y₀) + (p.1 - x₀, t • (p.2 - y₀))) = p.1
      simp
    · change (LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))
        ((x₀, y₀) + (p.1 - x₀, t • (p.2 - y₀))) = y₀ + t • (p.2 - y₀)
      simp
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (p.1, y₀ + t • (p.2 - y₀)) ∈ Metric.ball (x₀, y₀) ρ := by
    intro t ht
    rw [← hpt t, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [Metric.mem_ball, dist_eq_norm] at hp
    exact ((L t).le_opNorm _).trans_lt (by
      calc ‖L t‖ * ‖p - (x₀, y₀)‖ ≤ 1 * ‖p - (x₀, y₀)‖ :=
            mul_le_mul_of_nonneg_right (hL1 t ht) (norm_nonneg _)
        _ < ρ := by simpa using hp)
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ f ((x₀, y₀) + L t (p - (x₀, y₀))))
      (Set.Icc 0 1) := by
    have hfun : (fun s : ℝ ↦ fderiv ℝ f ((x₀, y₀) + L s (p - (x₀, y₀)))) =
        fun s : ℝ ↦ fderiv ℝ f (p.1, y₀ + s • (p.2 - y₀)) :=
      funext fun s ↦ by rw [hpt s]
    rw [hfun]
    intro t ht
    have h1 : AnalyticAt ℝ (fderiv ℝ f) (p.1, y₀ + t • (p.2 - y₀)) :=
      (hball _ (hmem t ht)).fderiv
    have h2 : Continuous (fun s : ℝ ↦ (p.1, y₀ + s • (p.2 - y₀))) := by fun_prop
    exact (ContinuousAt.comp (g := fderiv ℝ f)
      (f := fun s : ℝ ↦ (p.1, y₀ + s • (p.2 - y₀)))
      h1.continuousAt h2.continuousAt).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (p.1, y₀ + s • (p.2 - y₀)))
        (fderiv ℝ f ((x₀, y₀) + L t (p - (x₀, y₀))) (0, p.2 - y₀)) t := fun t ht ↦ by
    have h1 : HasFDerivAt f (fderiv ℝ f (p.1, y₀ + t • (p.2 - y₀)))
        (p.1, y₀ + t • (p.2 - y₀)) :=
      (hball _ (hmem t ht)).differentiableAt.hasFDerivAt
    have h2s : HasDerivAt (fun s : ℝ ↦ y₀ + s • (p.2 - y₀)) (p.2 - y₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (p.2 - y₀)).const_add y₀
    have h2 : HasDerivAt (fun s : ℝ ↦ (p.1, y₀ + s • (p.2 - y₀))) (0, p.2 - y₀) t :=
      HasDerivAt.prodMk (hasDerivAt_const t p.1) h2s
    have h3 := h1.comp_hasDerivAt t h2
    rw [← hpt t] at h3
    exact h3
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ ↦ f (p.1, y₀ + s • (p.2 - y₀)))
    (f' := fun s ↦ fderiv ℝ f ((x₀, y₀) + L s (p - (x₀, y₀))) (0, p.2 - y₀))
    (fun t ht ↦ hderiv t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    ((hcont.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
  have hsub : f p - f (p.1, y₀) = G p (0, p.2 - y₀) := by
    have h0 : (p.1, y₀ + (0 : ℝ) • (p.2 - y₀)) = (p.1, y₀) := by simp
    have h1 : (p.1, y₀ + (1 : ℝ) • (p.2 - y₀)) = p := by ext i <;> simp
    have hlin := ContinuousLinearMap.intervalIntegral_apply
      (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one) (0, p.2 - y₀)
    dsimp only [G]
    rw [hlin, hFTC, h0, h1]
  have hdecomp : ((0 : Fin n → ℝ), p.2 - y₀) = ∑ j : Fin m, (p.2 j - y₀ j) • e_j j := by
    let S : E := ∑ j : Fin m, (p.2 j - y₀ j) • e_j j
    refine Prod.ext ?_ ?_
    · change (0 : Fin n → ℝ) = (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) S
      dsimp only [S]; rw [map_sum]; simp [e_j]
    · change p.2 - y₀ = (LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)) S
      dsimp only [S]; rw [map_sum]; ext i
      simp [e_j, Finset.sum_apply, Pi.single_apply]
  have hsum : G p (0, p.2 - y₀) = ∑ j : Fin m, (p.2 j - y₀ j) * G p (e_j j) := by
    rw [hdecomp, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  linarith

/-- **Iterated vertical Hadamard expansion** to any order `k : ℕ`:
`f(x, y) = ∑_{|α| < k} a_α(x) (y - y₀)^α + ∑_{|β| = k} (y - y₀)^β r_β(x, y)`. -/
lemma exists_vertical_taylor_expansion {n m : ℕ} {f : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    {x₀ : Fin n → ℝ} {y₀ : Fin m → ℝ} (hf : AnalyticAt ℝ f (x₀, y₀)) :
    ∀ k : ℕ, ∃ (a : (Fin m → ℕ) → (Fin n → ℝ) → ℝ)
      (r : (Fin m → ℕ) → (Fin n → ℝ) × (Fin m → ℝ) → ℝ),
      (∀ α, AnalyticAt ℝ (a α) x₀) ∧
      (∀ β, AnalyticAt ℝ (r β) (x₀, y₀)) ∧
      ∀ᶠ p in 𝓝 (x₀, y₀),
        f p = (∑ α ∈ (multiIndicesLe m k).filter (fun α ↦ multiIndexDeg α < k),
            a α p.1 * monomialEval y₀ α p.2) +
          ∑ β ∈ multiIndicesEq m k, monomialEval y₀ β p.2 * r β p := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ _ ↦ 0, fun _ ↦ f, fun _ ↦ analyticAt_const, fun _ ↦ hf,
      Eventually.of_forall fun p ↦ ?_⟩
    have hlt : (multiIndicesLe m 0).filter (fun α ↦ multiIndexDeg α < 0) = ∅ := by
      ext α; simp
    have heq0 : multiIndicesEq m 0 = {0} := by
      ext α
      simp only [mem_multiIndicesEq_iff, Finset.mem_singleton, multiIndexDeg_def]
      constructor
      · intro h; ext j; exact Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h.le)
      · rintro rfl; simp
    rw [hlt, heq0, Finset.sum_empty, zero_add, Finset.sum_singleton, monomialEval_zero, one_mul]
  | succ k ih =>
    obtain ⟨a, r, ha, hr, hexp⟩ := ih
    -- Apply one-step vertical Hadamard to each remainder `r β` (`|β| = k`).
    have hstep : ∀ β, ∃ h : Fin m → (Fin n → ℝ) × (Fin m → ℝ) → ℝ,
        (∀ j, AnalyticAt ℝ (h j) (x₀, y₀)) ∧
        ∀ᶠ p in 𝓝 (x₀, y₀),
          r β p = r β (p.1, y₀) + ∑ j : Fin m, (p.2 j - y₀ j) * h j p :=
      fun β ↦ exists_vertical_hadamard (hr β)
    choose h hh_an hh_eq using hstep
    let a' : (Fin m → ℕ) → (Fin n → ℝ) → ℝ := fun α x ↦
      if multiIndexDeg α < k then a α x else if multiIndexDeg α = k then r α (x, y₀) else 0
    have ha' : ∀ α, AnalyticAt ℝ (a' α) x₀ := fun α ↦ by
      dsimp only [a']
      split_ifs
      · exact ha α
      · exact (hr α).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      · exact analyticAt_const
    let r' : (Fin m → ℕ) → (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun γ p ↦
      ∑ β ∈ multiIndicesEq m k, ∑ j : Fin m, if β + Pi.single j 1 = γ then h β j p else 0
    have hr' : ∀ γ, AnalyticAt ℝ (r' γ) (x₀, y₀) := fun γ ↦
      Finset.analyticAt_fun_sum _ fun β _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ by
        split_ifs
        · exact hh_an β j
        · exact analyticAt_const
    refine ⟨a', r', ha', hr', ?_⟩
    have hall_h : ∀ᶠ p in 𝓝 (x₀, y₀), ∀ β ∈ multiIndicesEq m k,
        r β p = r β (p.1, y₀) + ∑ j : Fin m, (p.2 j - y₀ j) * h β j p :=
      (Finset.eventually_all (multiIndicesEq m k)).2 fun β _ ↦ hh_eq β
    filter_upwards [hexp, hall_h] with p hp hhp
    rw [hp]
    have hr_split : ∑ β ∈ multiIndicesEq m k, monomialEval y₀ β p.2 * r β p =
        (∑ β ∈ multiIndicesEq m k, r β (p.1, y₀) * monomialEval y₀ β p.2) +
        ∑ β ∈ multiIndicesEq m k, ∑ j : Fin m,
          monomialEval y₀ (β + Pi.single j 1) p.2 * h β j p := by
      calc ∑ β ∈ multiIndicesEq m k, monomialEval y₀ β p.2 * r β p
          = ∑ β ∈ multiIndicesEq m k, monomialEval y₀ β p.2 *
              (r β (p.1, y₀) + ∑ j : Fin m, (p.2 j - y₀ j) * h β j p) :=
            Finset.sum_congr rfl fun β hβ ↦ by rw [hhp β hβ]
        _ = (∑ β ∈ multiIndicesEq m k, r β (p.1, y₀) * monomialEval y₀ β p.2) +
              ∑ β ∈ multiIndicesEq m k, ∑ j : Fin m,
                monomialEval y₀ (β + Pi.single j 1) p.2 * h β j p := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
            · refine Finset.sum_congr rfl fun β _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [monomialEval_add_single]; ring
    rw [hr_split, ← add_assoc]
    congr 1
    · -- Combine `|α| < k` and `|α| = k` into `|α| < k + 1`.
      have hdisj : Disjoint ((multiIndicesLe m k).filter (fun α ↦ multiIndexDeg α < k))
          (multiIndicesEq m k) := by
        rw [Finset.disjoint_left]
        intro α h1 h2
        rw [Finset.mem_filter] at h1
        rw [mem_multiIndicesEq_iff] at h2
        omega
      have hunion : ((multiIndicesLe m k).filter (fun α ↦ multiIndexDeg α < k)) ∪
          multiIndicesEq m k =
          (multiIndicesLe m (k + 1)).filter (fun α ↦ multiIndexDeg α < k + 1) := by
        ext α
        simp only [Finset.mem_union, Finset.mem_filter, mem_multiIndicesLe_iff,
          mem_multiIndicesEq_iff]
        omega
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hlt : multiIndexDeg α < k := (Finset.mem_filter.1 hα).2
        simp [a', hlt]
      · refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have heq : multiIndexDeg β = k := mem_multiIndicesEq_iff.1 hβ
        simp [a', heq]
    · -- Re-index `∑_{|β|=k} ∑_j (y-y₀)^{β+e_j} h β j` by `γ = β + e_j`.
      calc ∑ β ∈ multiIndicesEq m k, ∑ j : Fin m,
            monomialEval y₀ (β + Pi.single j 1) p.2 * h β j p
          = ∑ β ∈ multiIndicesEq m k, ∑ j : Fin m, ∑ γ ∈ multiIndicesEq m (k + 1),
              if β + Pi.single j 1 = γ then monomialEval y₀ γ p.2 * h β j p else 0 := by
            refine Finset.sum_congr rfl fun β hβ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hmem : β + Pi.single j 1 ∈ multiIndicesEq m (k + 1) := by
              rw [mem_multiIndicesEq_iff, multiIndexDeg_add_single, mem_multiIndicesEq_iff.1 hβ]
            simp only [Finset.sum_ite_eq, hmem, ↓reduceIte]
        _ = ∑ γ ∈ multiIndicesEq m (k + 1), monomialEval y₀ γ p.2 * r' γ p := by
            have hswap : ∀ β ∈ multiIndicesEq m k,
                ∑ j : Fin m, ∑ γ ∈ multiIndicesEq m (k + 1),
                  (if β + Pi.single j 1 = γ then monomialEval y₀ γ p.2 * h β j p else 0) =
                ∑ γ ∈ multiIndicesEq m (k + 1), ∑ j : Fin m,
                  (if β + Pi.single j 1 = γ then monomialEval y₀ γ p.2 * h β j p else 0) :=
              fun _ _ ↦ Finset.sum_comm
            rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            dsimp only [r']
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring

/-- If a polynomial `∑_{|α| ≤ D} c_α (y - y₀)^α` agrees with
`-∑_{|β| = D + 1} (y - y₀)^β u_β(y)` near `y₀` (with each `u_β` continuous at `y₀`),
then every coefficient `c_α` vanishes. -/
lemma eq_zero_of_monomialEval_add_higher_eventuallyEq_zero {m D : ℕ} {y₀ : Fin m → ℝ}
    {c : (Fin m → ℕ) → ℝ} {u : (Fin m → ℕ) → (Fin m → ℝ) → ℝ}
    (hu : ∀ β ∈ multiIndicesEq m (D + 1), ContinuousAt (u β) y₀)
    (heq : (fun y ↦ (∑ α ∈ multiIndicesLe m D, c α * monomialEval y₀ α y) +
        ∑ β ∈ multiIndicesEq m (D + 1), monomialEval y₀ β y * u β y) =ᶠ[𝓝 y₀] 0) :
    ∀ α ∈ multiIndicesLe m D, c α = 0 := by
  by_contra hne
  push Not at hne
  let nonz : Finset (Fin m → ℕ) := (multiIndicesLe m D).filter (fun α ↦ c α ≠ 0)
  have hnonz_ne : nonz.Nonempty := by
    obtain ⟨α, hα, hcα⟩ := hne
    exact ⟨α, Finset.mem_filter.2 ⟨hα, hcα⟩⟩
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := nonz.exists_min_image multiIndexDeg hnonz_ne
  let d₀ : ℕ := multiIndexDeg α₀
  have hd₀_le : d₀ ≤ D := mem_multiIndicesLe_iff.1 (Finset.mem_filter.1 hα₀_mem).1
  -- Build the lowest-degree homogeneous part as an `MvPolynomial (Fin m) ℝ`.
  let Q : MvPolynomial (Fin m) ℝ :=
    ∑ α ∈ nonz.filter (fun α ↦ multiIndexDeg α = d₀),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (c α)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hcoeff : Q.coeff (Finsupp.equivFunOnFinite.symm α₀) = 0 := by
      rw [hQ0]; rfl
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hmem0 : α₀ ∈ nonz.filter (fun α ↦ multiIndexDeg α = d₀) :=
      Finset.mem_filter.2 ⟨hα₀_mem, rfl⟩
    rw [Finset.sum_eq_single α₀] at hcoeff
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
      exact (Finset.mem_filter.1 hα₀_mem).2 hcoeff
    · intro α _ hα0
      simp [MvPolynomial.coeff_monomial, hα0.symm]
    · intro h; exact absurd hmem0 h
  -- Since `ℝ` is infinite, there exists `v : Fin m → ℝ` with `MvPolynomial.eval v Q ≠ 0`.
  obtain ⟨v, hv⟩ : ∃ v : Fin m → ℝ, MvPolynomial.eval v Q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ_ne (MvPolynomial.funext fun v ↦ by simpa using hall v)
  -- Evaluate the scaling identity along the line `t ↦ y₀ + t • v`.
  have hmon_scale : ∀ (α : Fin m → ℕ) (t : ℝ),
      monomialEval y₀ α (y₀ + t • v) = t ^ multiIndexDeg α * monomialEval 0 α v := by
    intro α t
    simp only [monomialEval_def, multiIndexDeg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_sub_cancel_left, Pi.zero_apply, sub_zero, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have hQ_eval : MvPolynomial.eval v Q =
      ∑ α ∈ nonz.filter (fun α ↦ multiIndexDeg α = d₀), c α * monomialEval 0 α v := by
    simp only [Q, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    simp only [monomialEval_def, Pi.zero_apply, sub_zero, Finsupp.prod]
    rw [Finset.prod_subset (Finset.subset_univ _)]
    · rfl
    · intro j _ hj
      have h0 : (Finsupp.equivFunOnFinite.symm α) j = 0 := by
        simpa [Finsupp.mem_support_iff] using hj
      simp [h0]
  -- Define `G t := (expression at y₀ + t • v) / t ^ d₀`; its limit at `0` is `eval v Q`.
  have hline : Tendsto (fun t : ℝ ↦ y₀ + t • v) (𝓝 (0 : ℝ)) (𝓝 y₀) := by
    have hcont : Continuous (fun t : ℝ ↦ y₀ + t • v) := by fun_prop
    simpa using hcont.tendsto (0 : ℝ)
  have hlim_rem : ∀ β ∈ multiIndicesEq m (D + 1),
      Tendsto (fun t : ℝ ↦ t ^ (D + 1 - d₀) * monomialEval 0 β v * u β (y₀ + t • v))
        (𝓝 (0 : ℝ)) (𝓝 0) := fun β hβ ↦ by
    have hpos : 0 < D + 1 - d₀ := by omega
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (D + 1 - d₀)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [zero_pow hpos.ne'] using (continuous_pow (D + 1 - d₀)).tendsto (0 : ℝ)
    have h2 : Tendsto (fun t : ℝ ↦ u β (y₀ + t • v)) (𝓝 (0 : ℝ)) (𝓝 (u β y₀)) :=
      (hu β hβ).tendsto.comp hline
    simpa using (h1.mul_const (monomialEval 0 β v)).mul h2
  have hlim_hi : ∀ α ∈ nonz.filter (fun α ↦ d₀ < multiIndexDeg α),
      Tendsto (fun t : ℝ ↦ c α * (t ^ (multiIndexDeg α - d₀) * monomialEval 0 α v))
        (𝓝 (0 : ℝ)) (𝓝 0) := fun α hα ↦ by
    have hgt : d₀ < multiIndexDeg α := (Finset.mem_filter.1 hα).2
    have hpos : 0 < multiIndexDeg α - d₀ := by omega
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (multiIndexDeg α - d₀))
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [zero_pow hpos.ne'] using (continuous_pow (multiIndexDeg α - d₀)).tendsto (0 : ℝ)
    simpa using (h1.mul_const (monomialEval 0 α v)).const_mul (c α)
  let G : ℝ → ℝ := fun t ↦
    (∑ α ∈ nonz.filter (fun α ↦ multiIndexDeg α = d₀), c α * monomialEval 0 α v) +
    (∑ α ∈ nonz.filter (fun α ↦ d₀ < multiIndexDeg α),
      c α * (t ^ (multiIndexDeg α - d₀) * monomialEval 0 α v)) +
    (∑ β ∈ multiIndicesEq m (D + 1),
      t ^ (D + 1 - d₀) * monomialEval 0 β v * u β (y₀ + t • v))
  have hG_lim : Tendsto G (𝓝 (0 : ℝ)) (𝓝 (MvPolynomial.eval v Q)) := by
    have h1 : Tendsto (fun _ : ℝ ↦
        ∑ α ∈ nonz.filter (fun α ↦ multiIndexDeg α = d₀), c α * monomialEval 0 α v)
        (𝓝 (0 : ℝ)) (𝓝 (MvPolynomial.eval v Q)) := by
      rw [← hQ_eval]; exact tendsto_const_nhds
    have h2 : Tendsto (fun t : ℝ ↦
        ∑ α ∈ nonz.filter (fun α ↦ d₀ < multiIndexDeg α),
          c α * (t ^ (multiIndexDeg α - d₀) * monomialEval 0 α v))
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_finsetSum _ hlim_hi
    have h3 : Tendsto (fun t : ℝ ↦
        ∑ β ∈ multiIndicesEq m (D + 1),
          t ^ (D + 1 - d₀) * monomialEval 0 β v * u β (y₀ + t • v))
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_finsetSum _ hlim_rem
    simpa [G] using (h1.add h2).add h3
  have hG_zero_punct : ∀ᶠ t in 𝓝[≠] (0 : ℝ), G t = 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        (∑ α ∈ multiIndicesLe m D, c α * monomialEval y₀ α (y₀ + t • v)) +
        (∑ β ∈ multiIndicesEq m (D + 1),
          monomialEval y₀ β (y₀ + t • v) * u β (y₀ + t • v)) = 0 :=
      hline.eventually heq
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    have hmul : t ^ d₀ * G t = 0 := by
      have hpart : (∑ α ∈ multiIndicesLe m D, c α * monomialEval y₀ α (y₀ + t • v)) =
          ∑ α ∈ nonz, c α * monomialEval y₀ α (y₀ + t • v) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot ↦ ?_
        have hc0 : c α = 0 := by
          by_contra h; exact hnot (Finset.mem_filter.2 ⟨hα, h⟩)
        simp [hc0]
      have hsplit : nonz = nonz.filter (fun α ↦ multiIndexDeg α = d₀) ∪
          nonz.filter (fun α ↦ d₀ < multiIndexDeg α) := by
        ext α
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          have hge : d₀ ≤ multiIndexDeg α := hα₀_min α h
          rcases eq_or_lt_of_le hge with he | hlt
          · exact Or.inl ⟨h, he.symm⟩
          · exact Or.inr ⟨h, hlt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint (nonz.filter (fun α ↦ multiIndexDeg α = d₀))
          (nonz.filter (fun α ↦ d₀ < multiIndexDeg α)) := by
        rw [Finset.disjoint_left]
        intro α h1 h2
        have e1 := (Finset.mem_filter.1 h1).2
        have e2 := (Finset.mem_filter.1 h2).2
        omega
      rw [hpart, hsplit, Finset.sum_union hdisj] at ht
      rw [← ht]
      dsimp only [G]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun α hα ↦ ?_
          have hdeg : multiIndexDeg α = d₀ := (Finset.mem_filter.1 hα).2
          rw [hmon_scale, hdeg]; ring
        · refine Finset.sum_congr rfl fun α hα ↦ ?_
          have hgt : d₀ < multiIndexDeg α := (Finset.mem_filter.1 hα).2
          rw [hmon_scale]
          have hpow : t ^ d₀ * t ^ (multiIndexDeg α - d₀) = t ^ multiIndexDeg α := by
            rw [← pow_add, Nat.add_sub_of_le hgt.le]
          calc t ^ d₀ * (c α * (t ^ (multiIndexDeg α - d₀) * monomialEval 0 α v))
              = c α * ((t ^ d₀ * t ^ (multiIndexDeg α - d₀)) * monomialEval 0 α v) := by ring
            _ = c α * (t ^ multiIndexDeg α * monomialEval 0 α v) := by rw [hpow]
      · refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hdeg : multiIndexDeg β = D + 1 := mem_multiIndicesEq_iff.1 hβ
        rw [hmon_scale, hdeg]
        have hpow : t ^ d₀ * t ^ (D + 1 - d₀) = t ^ (D + 1) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc t ^ d₀ * (t ^ (D + 1 - d₀) * monomialEval 0 β v * u β (y₀ + t • v))
            = (t ^ d₀ * t ^ (D + 1 - d₀)) *
                monomialEval 0 β v * u β (y₀ + t • v) := by ring
          _ = t ^ (D + 1) * monomialEval 0 β v * u β (y₀ + t • v) := by rw [hpow]
    exact (mul_eq_zero.1 hmul).resolve_left (pow_ne_zero d₀ ht0')
  have hlim_zero : Tendsto G (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hG_zero_punct.mono fun _ h ↦ h.symm)
  exact hv (tendsto_nhds_unique (hG_lim.mono_left nhdsWithin_le_nhds) hlim_zero)

/-- Uniqueness of vertical Taylor coefficients as germs in `TauCeti.analyticGerms ℝ x₀`. -/
private lemma vertical_taylor_coeff_germ_eq {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {x₀ : Fin n → ℝ} {y₀ : Fin m → ℝ}
    {k₁ k₂ : ℕ} {a₁ a₂ : (Fin m → ℕ) → (Fin n → ℝ) → ℝ}
    {r₁ r₂ : (Fin m → ℕ) → (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    (hr₁ : ∀ β, AnalyticAt ℝ (r₁ β) (x₀, y₀))
    (hr₂ : ∀ β, AnalyticAt ℝ (r₂ β) (x₀, y₀))
    (h₁ : ∀ᶠ p in 𝓝 (x₀, y₀),
      f p = (∑ α ∈ (multiIndicesLe m k₁).filter (fun α ↦ multiIndexDeg α < k₁),
          a₁ α p.1 * monomialEval y₀ α p.2) +
        ∑ β ∈ multiIndicesEq m k₁, monomialEval y₀ β p.2 * r₁ β p)
    (h₂ : ∀ᶠ p in 𝓝 (x₀, y₀),
      f p = (∑ α ∈ (multiIndicesLe m k₂).filter (fun α ↦ multiIndexDeg α < k₂),
          a₂ α p.1 * monomialEval y₀ α p.2) +
        ∑ β ∈ multiIndicesEq m k₂, monomialEval y₀ β p.2 * r₂ β p)
    {D : ℕ} (hD₁ : D < k₁) (hD₂ : D < k₂) :
    ∀ α ∈ multiIndicesLe m D, a₁ α =ᶠ[𝓝 x₀] a₂ α := by
  -- Expand both sides at order `D + 1` and subtract.
  have hball : ∃ ρ > 0, ∀ x ∈ Metric.ball x₀ ρ, ∀ y ∈ Metric.ball y₀ ρ,
      (f (x, y) = (∑ α ∈ (multiIndicesLe m k₁).filter (fun α ↦ multiIndexDeg α < k₁),
          a₁ α x * monomialEval y₀ α y) +
        ∑ β ∈ multiIndicesEq m k₁, monomialEval y₀ β y * r₁ β (x, y)) ∧
      (f (x, y) = (∑ α ∈ (multiIndicesLe m k₂).filter (fun α ↦ multiIndexDeg α < k₂),
          a₂ α x * monomialEval y₀ α y) +
        ∑ β ∈ multiIndicesEq m k₂, monomialEval y₀ β y * r₂ β (x, y)) ∧
      (∀ β ∈ multiIndicesEq m k₁, ContinuousAt (fun y' ↦ r₁ β (x, y')) y₀) ∧
      (∀ β ∈ multiIndicesEq m k₂, ContinuousAt (fun y' ↦ r₂ β (x, y')) y₀) := by
    have hr₁_cont :
        ∀ᶠ p in 𝓝 (x₀, y₀), ∀ β ∈ multiIndicesEq m k₁, ContinuousAt (r₁ β) p :=
      (Finset.eventually_all _).2 fun β _ ↦
        (hr₁ β).eventually_analyticAt.mono fun _ h ↦ h.continuousAt
    have hr₂_cont :
        ∀ᶠ p in 𝓝 (x₀, y₀), ∀ β ∈ multiIndicesEq m k₂, ContinuousAt (r₂ β) p :=
      (Finset.eventually_all _).2 fun β _ ↦
        (hr₂ β).eventually_analyticAt.mono fun _ h ↦ h.continuousAt
    have hall := h₁.and (h₂.and (hr₁_cont.and hr₂_cont))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
    refine ⟨ρ, hρ, fun x hx y hy ↦ ?_⟩
    have hxy : (x, y) ∈ Metric.ball (x₀, y₀) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hx, hy⟩
    have hxy0 : (x, y₀) ∈ Metric.ball (x₀, y₀) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hx, Metric.mem_ball_self hρ⟩
    obtain ⟨e1, e2, _, _⟩ := hball _ hxy
    obtain ⟨_, _, c1, c2⟩ := hball _ hxy0
    refine ⟨e1, e2, fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
    · exact (c1 β hβ).comp (continuousAt_const.prodMk continuousAt_id)
    · exact (c2 β hβ).comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨ρ, hρ, hxy⟩ := hball
  -- Helper: any monomial of degree `d ≥ D + 1` factors as `β + γ` with `|β| = D + 1`.
  have hfactor : ∀ (α : Fin m → ℕ), D + 1 ≤ multiIndexDeg α →
      ∃ β ∈ multiIndicesEq m (D + 1), ∃ γ : Fin m → ℕ, α = β + γ := by
    intro α hα
    have hrec : ∀ (s : ℕ) (α' : Fin m → ℕ), s ≤ multiIndexDeg α' →
        ∃ β' ∈ multiIndicesEq m s, ∃ γ' : Fin m → ℕ, α' = β' + γ' := by
      intro s
      induction s with
      | zero =>
        intro α' _
        refine ⟨0, ?_, α', (zero_add _).symm⟩
        rw [mem_multiIndicesEq_iff]; simp [multiIndexDeg]
      | succ s ihs =>
        intro α' hle
        have hpos : 0 < ∑ j : Fin m, α' j := by
          simpa [multiIndexDeg] using Nat.lt_of_lt_of_le (Nat.succ_pos s) hle
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
        let α'' : Fin m → ℕ := Function.update α' j (α' j - 1)
        have hα'_eq : α' = α'' + Pi.single j 1 := by
          ext i
          by_cases hi : i = j
          · subst hi; simp [α'', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
          · simp [α'', hi]
        have hdeg'' : multiIndexDeg α'' = multiIndexDeg α' - 1 := by
          have := multiIndexDeg_add_single α'' j
          rw [← hα'_eq] at this
          omega
        obtain ⟨β'', hβ'', γ'', hγ''⟩ := ihs α'' (by omega)
        refine ⟨β'' + Pi.single j 1, ?_, γ'', ?_⟩
        · rw [mem_multiIndicesEq_iff, multiIndexDeg_add_single, mem_multiIndicesEq_iff.1 hβ'']
        · rw [hα'_eq, hγ'']; ext i; simp; ring
    exact hrec (D + 1) α hα
  choose βf hβf_mem γf hγf_eq using
    fun (α : {α : Fin m → ℕ // D + 1 ≤ multiIndexDeg α}) ↦ hfactor α.val α.property
  have hmon_fac : ∀ (α : {α : Fin m → ℕ // D + 1 ≤ multiIndexDeg α}) (y : Fin m → ℝ),
      monomialEval y₀ α.val y = monomialEval y₀ (βf α) y * monomialEval y₀ (γf α) y := by
    intro α y
    simp only [monomialEval_def, hγf_eq α, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  intro α₀ hα₀
  filter_upwards [Metric.ball_mem_nhds x₀ hρ] with x hx
  -- For fixed `x ∈ ball x₀ ρ`, collect all terms of degree `≥ D + 1` into `u β y`.
  let S₁_hi := ((multiIndicesLe m k₁).filter (fun α ↦ multiIndexDeg α < k₁)).filter
    (fun α ↦ D + 1 ≤ multiIndexDeg α)
  let S₂_hi := ((multiIndicesLe m k₂).filter (fun α ↦ multiIndexDeg α < k₂)).filter
    (fun α ↦ D + 1 ≤ multiIndexDeg α)
  let u : (Fin m → ℕ) → (Fin m → ℝ) → ℝ := fun β y ↦
    (∑ α ∈ S₁_hi.attach, if βf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩ = β then
        a₁ α.val x * monomialEval y₀ (γf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩) y else 0) +
    (∑ α ∈ (multiIndicesEq m k₁).attach,
      if βf ⟨α.val, by rw [mem_multiIndicesEq_iff.1 α.property]; omega⟩ = β then
        monomialEval y₀ (γf ⟨α.val, by rw [mem_multiIndicesEq_iff.1 α.property]; omega⟩) y *
          r₁ α.val (x, y)
      else 0) -
    (∑ α ∈ S₂_hi.attach, if βf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩ = β then
        a₂ α.val x * monomialEval y₀ (γf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩) y else 0) -
    (∑ α ∈ (multiIndicesEq m k₂).attach,
      if βf ⟨α.val, by rw [mem_multiIndicesEq_iff.1 α.property]; omega⟩ = β then
        monomialEval y₀ (γf ⟨α.val, by rw [mem_multiIndicesEq_iff.1 α.property]; omega⟩) y *
          r₂ α.val (x, y)
      else 0)
  have hu_cont : ∀ β ∈ multiIndicesEq m (D + 1), ContinuousAt (u β) y₀ := by
    intro β _
    have hmon_c : ∀ γ, ContinuousAt (monomialEval y₀ γ) y₀ := fun γ ↦
      (analyticAt_monomialEval (n := 0) y₀ γ (Fin.elim0, y₀)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    have hr1c : ∀ α ∈ multiIndicesEq m k₁, ContinuousAt (fun y' ↦ r₁ α (x, y')) y₀ :=
      (hxy x hx y₀ (Metric.mem_ball_self hρ)).2.2.1
    have hr2c : ∀ α ∈ multiIndicesEq m k₂, ContinuousAt (fun y' ↦ r₂ α (x, y')) y₀ :=
      (hxy x hx y₀ (Metric.mem_ball_self hρ)).2.2.2
    have h1 : ContinuousAt (fun y ↦ ∑ α ∈ S₁_hi.attach,
        if βf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩ = β then
          a₁ α.val x * monomialEval y₀ (γf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩) y
        else 0) y₀ :=
      tendsto_finsetSum _ fun α _ ↦ by
        split_ifs
        · exact continuousAt_const.mul (hmon_c _)
        · exact continuousAt_const
    have h2 : ContinuousAt (fun y ↦ ∑ α ∈ (multiIndicesEq m k₁).attach,
        if βf ⟨α.val, by rw [mem_multiIndicesEq_iff.1 α.property]; omega⟩ = β then
          monomialEval y₀ (γf ⟨α.val, by rw [mem_multiIndicesEq_iff.1 α.property]; omega⟩) y *
            r₁ α.val (x, y)
        else 0) y₀ :=
      tendsto_finsetSum _ fun α _ ↦ by
        split_ifs
        · exact (hmon_c _).mul (hr1c α.val α.property)
        · exact continuousAt_const
    have h3 : ContinuousAt (fun y ↦ ∑ α ∈ S₂_hi.attach,
        if βf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩ = β then
          a₂ α.val x * monomialEval y₀ (γf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩) y
        else 0) y₀ :=
      tendsto_finsetSum _ fun α _ ↦ by
        split_ifs
        · exact continuousAt_const.mul (hmon_c _)
        · exact continuousAt_const
    have h4 : ContinuousAt (fun y ↦ ∑ α ∈ (multiIndicesEq m k₂).attach,
        if βf ⟨α.val, by rw [mem_multiIndicesEq_iff.1 α.property]; omega⟩ = β then
          monomialEval y₀ (γf ⟨α.val, by rw [mem_multiIndicesEq_iff.1 α.property]; omega⟩) y *
            r₂ α.val (x, y)
        else 0) y₀ :=
      tendsto_finsetSum _ fun α _ ↦ by
        split_ifs
        · exact (hmon_c _).mul (hr2c α.val α.property)
        · exact continuousAt_const
    exact ((h1.add h2).sub h3).sub h4
  have hzero_ev : (fun y ↦
      (∑ α ∈ multiIndicesLe m D, (a₁ α x - a₂ α x) * monomialEval y₀ α y) +
      ∑ β ∈ multiIndicesEq m (D + 1), monomialEval y₀ β y * u β y) =ᶠ[𝓝 y₀] 0 := by
    filter_upwards [Metric.ball_mem_nhds y₀ hρ] with y hy
    obtain ⟨e1, e2, _, _⟩ := hxy x hx y hy
    have hdiff : ((∑ α ∈ (multiIndicesLe m k₁).filter (fun α ↦ multiIndexDeg α < k₁),
          a₁ α x * monomialEval y₀ α y) +
        ∑ β ∈ multiIndicesEq m k₁, monomialEval y₀ β y * r₁ β (x, y)) -
      ((∑ α ∈ (multiIndicesLe m k₂).filter (fun α ↦ multiIndexDeg α < k₂),
          a₂ α x * monomialEval y₀ α y) +
        ∑ β ∈ multiIndicesEq m k₂, monomialEval y₀ β y * r₂ β (x, y)) = 0 := by
      rw [← e1, ← e2, sub_self]
    have hsplit_sum : ∀ (k : ℕ) (hDk : D < k) (a : (Fin m → ℕ) → (Fin n → ℝ) → ℝ),
        (∑ α ∈ (multiIndicesLe m k).filter (fun α ↦ multiIndexDeg α < k),
          a α x * monomialEval y₀ α y) =
        (∑ α ∈ multiIndicesLe m D, a α x * monomialEval y₀ α y) +
        (∑ α ∈ ((multiIndicesLe m k).filter (fun α ↦ multiIndexDeg α < k)).filter
            (fun α ↦ D + 1 ≤ multiIndexDeg α), a α x * monomialEval y₀ α y) := by
      intro k hDk a
      have hun : (multiIndicesLe m k).filter (fun α ↦ multiIndexDeg α < k) =
          multiIndicesLe m D ∪
            ((multiIndicesLe m k).filter (fun α ↦ multiIndexDeg α < k)).filter
              (fun α ↦ D + 1 ≤ multiIndexDeg α) := by
        ext α
        simp only [Finset.mem_union, Finset.mem_filter, mem_multiIndicesLe_iff]
        omega
      have hd : Disjoint (multiIndicesLe m D)
          (((multiIndicesLe m k).filter (fun α ↦ multiIndexDeg α < k)).filter
            (fun α ↦ D + 1 ≤ multiIndexDeg α)) := by
        rw [Finset.disjoint_left]
        intro α h1 h2
        rw [mem_multiIndicesLe_iff] at h1
        rw [Finset.mem_filter] at h2
        omega
      conv_lhs => rw [hun, Finset.sum_union hd]
    have hregroup : ∀ (S : Finset (Fin m → ℕ)) (hS : ∀ α ∈ S, D + 1 ≤ multiIndexDeg α)
        (g : (Fin m → ℕ) → ℝ),
        ∑ β ∈ multiIndicesEq m (D + 1), monomialEval y₀ β y *
          (∑ α ∈ S.attach, if βf ⟨α.val, hS α.val α.property⟩ = β then
            monomialEval y₀ (γf ⟨α.val, hS α.val α.property⟩) y * g α.val else 0) =
        ∑ α ∈ S, monomialEval y₀ α y * g α := by
      intro S hS g
      calc ∑ β ∈ multiIndicesEq m (D + 1), monomialEval y₀ β y *
            (∑ α ∈ S.attach, if βf ⟨α.val, hS α.val α.property⟩ = β then
              monomialEval y₀ (γf ⟨α.val, hS α.val α.property⟩) y * g α.val else 0)
          = ∑ β ∈ multiIndicesEq m (D + 1), ∑ α ∈ S.attach,
              if βf ⟨α.val, hS α.val α.property⟩ = β then
                monomialEval y₀ β y *
                  (monomialEval y₀ (γf ⟨α.val, hS α.val α.property⟩) y * g α.val)
              else 0 := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> ring
        _ = ∑ α ∈ S.attach, ∑ β ∈ multiIndicesEq m (D + 1),
              if βf ⟨α.val, hS α.val α.property⟩ = β then
                monomialEval y₀ β y *
                  (monomialEval y₀ (γf ⟨α.val, hS α.val α.property⟩) y * g α.val)
              else 0 := Finset.sum_comm
        _ = ∑ α ∈ S.attach, monomialEval y₀ α.val y * g α.val := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have hmem := hβf_mem ⟨α.val, hS α.val α.property⟩
            simp only [Finset.sum_ite_eq, hmem, ↓reduceIte]
            rw [← mul_assoc, ← hmon_fac ⟨α.val, hS α.val α.property⟩ y]
        _ = ∑ α ∈ S, monomialEval y₀ α y * g α :=
            Finset.sum_attach S (fun α ↦ monomialEval y₀ α y * g α)
    have hu_sum : ∑ β ∈ multiIndicesEq m (D + 1), monomialEval y₀ β y * u β y =
        (∑ α ∈ S₁_hi, a₁ α x * monomialEval y₀ α y) +
        (∑ α ∈ multiIndicesEq m k₁, monomialEval y₀ α y * r₁ α (x, y)) -
        (∑ α ∈ S₂_hi, a₂ α x * monomialEval y₀ α y) -
        (∑ α ∈ multiIndicesEq m k₂, monomialEval y₀ α y * r₂ α (x, y)) := by
      dsimp only [u]
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 :=
        hregroup S₁_hi (fun α hα ↦ (Finset.mem_filter.1 hα).2) (fun α ↦ a₁ α x)
      have h2 := hregroup (multiIndicesEq m k₁)
        (fun α hα ↦ by rw [mem_multiIndicesEq_iff.1 hα]; omega) (fun α ↦ r₁ α (x, y))
      have h3 :=
        hregroup S₂_hi (fun α hα ↦ (Finset.mem_filter.1 hα).2) (fun α ↦ a₂ α x)
      have h4 := hregroup (multiIndicesEq m k₂)
        (fun α hα ↦ by rw [mem_multiIndicesEq_iff.1 hα]; omega) (fun α ↦ r₂ α (x, y))
      have h1'' : ∑ α ∈ S₁_hi, monomialEval y₀ α y * a₁ α x =
          ∑ α ∈ S₁_hi, a₁ α x * monomialEval y₀ α y :=
        Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      have h3'' : ∑ α ∈ S₂_hi, monomialEval y₀ α y * a₂ α x =
          ∑ α ∈ S₂_hi, a₂ α x * monomialEval y₀ α y :=
        Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      rw [h1''] at h1
      rw [h3''] at h3
      have h1' : ∑ β ∈ multiIndicesEq m (D + 1), monomialEval y₀ β y *
            (∑ α ∈ S₁_hi.attach, if βf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩ = β then
              a₁ α.val x * monomialEval y₀ (γf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩) y
            else 0) =
          ∑ α ∈ S₁_hi, a₁ α x * monomialEval y₀ α y := by
        rw [← h1]
        refine Finset.sum_congr rfl fun β _ ↦
          congrArg _ (Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> ring)
      have h3' : ∑ β ∈ multiIndicesEq m (D + 1), monomialEval y₀ β y *
            (∑ α ∈ S₂_hi.attach, if βf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩ = β then
              a₂ α.val x * monomialEval y₀ (γf ⟨α.val, (Finset.mem_filter.1 α.property).2⟩) y
            else 0) =
          ∑ α ∈ S₂_hi, a₂ α x * monomialEval y₀ α y := by
        rw [← h3]
        refine Finset.sum_congr rfl fun β _ ↦
          congrArg _ (Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> ring)
      rw [h1', h2, h3', h4]
    rw [hsplit_sum k₁ hD₁ a₁, hsplit_sum k₂ hD₂ a₂] at hdiff
    dsimp only [S₁_hi, S₂_hi] at hu_sum
    rw [hu_sum]
    have hsub_sum :
        ∑ α ∈ multiIndicesLe m D, (a₁ α x - a₂ α x) * monomialEval y₀ α y =
        (∑ α ∈ multiIndicesLe m D, a₁ α x * monomialEval y₀ α y) -
        (∑ α ∈ multiIndicesLe m D, a₂ α x * monomialEval y₀ α y) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ sub_mul _ _ _
    change _ = (0 : ℝ)
    rw [hsub_sum]
    linarith
  have h0 := eq_zero_of_monomialEval_add_higher_eventuallyEq_zero hu_cont hzero_ev α₀ hα₀
  exact sub_eq_zero.1 h0

/-- **Krull-Intersection Multi-Index Noetherian Factorization**:
Every real-analytic function `f(x, y)` at `(x₀, y₀)` admits a finite expansion
`f(x, y) = ∑_{|α|≤D} a_α(x) ((y - y₀)^α + ∑_{|β|=D+1} (y - y₀)^β w_{β, α}(x, y))`
near `(x₀, y₀)`, with `a_α` analytic at `x₀` and `w_{β, α}` analytic at `(x₀, y₀)`.
Moreover, for any nonzero coefficient tuple `b` (`∃ α₀, b α₀ ≠ 0`) and any `x` where all
`w_{β, α}(x, ·)` are continuous at `y₀`, the fiber function
`y ↦ ∑_{|α| ≤ D} b_α * ((y - y₀)^α + ∑_{|β| = D+1} (y - y₀)^β * w_{β, α}(x, y))`
is NOT eventually zero at `y₀`. -/
theorem exists_multiIndex_noetherian_factorization {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {x₀ : Fin n → ℝ} {y₀ : Fin m → ℝ}
    (hf : AnalyticAt ℝ f (x₀, y₀)) :
    ∃ (D : ℕ) (a : (Fin m → ℕ) → (Fin n → ℝ) → ℝ)
      (w : (Fin m → ℕ) → (Fin m → ℕ) → (Fin n → ℝ) × (Fin m → ℝ) → ℝ),
      (∀ α, AnalyticAt ℝ (a α) x₀) ∧
      (∀ β α, AnalyticAt ℝ (w β α) (x₀, y₀)) ∧
      (∀ᶠ p in 𝓝 (x₀, y₀),
        f p = ∑ α ∈ multiIndicesLe m D, a α p.1 *
          (monomialEval y₀ α p.2 +
            ∑ β ∈ multiIndicesEq m (D + 1), monomialEval y₀ β p.2 * w β α p)) ∧
      (∀ (x : Fin n → ℝ) (b : (Fin m → ℕ) → ℝ),
        (∀ β ∈ multiIndicesEq m (D + 1), ∀ α ∈ multiIndicesLe m D,
          ContinuousAt (fun y ↦ w β α (x, y)) y₀) →
        (∃ α₀ ∈ multiIndicesLe m D, b α₀ ≠ 0) →
        ¬ (fun y ↦ ∑ α ∈ multiIndicesLe m D, b α *
            (monomialEval y₀ α y +
              ∑ β ∈ multiIndicesEq m (D + 1),
                monomialEval y₀ β y * w β α (x, y))) =ᶠ[𝓝 y₀] 0) := by
  -- Step 1: Extract the canonical Taylor coefficient germs `a_α ∈ analyticGerms ℝ x₀`.
  choose A R hA_an hR_an hAR_eq using exists_vertical_taylor_expansion hf
  let aFun : (Fin m → ℕ) → (Fin n → ℝ) → ℝ := fun α ↦ A (multiIndexDeg α + 1) α
  have haFun_an : ∀ α, AnalyticAt ℝ (aFun α) x₀ :=
    fun α ↦ hA_an (multiIndexDeg α + 1) α
  let aGerm : (Fin m → ℕ) → TauCeti.analyticGerms ℝ x₀ :=
    fun α ↦ TauCeti.analyticGerms.ofAnalyticAt (aFun α) (haFun_an α)
  have hA_eq_aFun : ∀ (k : ℕ) (α : Fin m → ℕ), multiIndexDeg α < k →
      A k α =ᶠ[𝓝 x₀] aFun α := fun k α hα ↦
    vertical_taylor_coeff_germ_eq
      (hR_an k) (hR_an (multiIndexDeg α + 1)) (hAR_eq k) (hAR_eq (multiIndexDeg α + 1))
      hα (Nat.lt_succ_self _) α (mem_multiIndicesLe_iff.2 le_rfl)
  -- Step 2: By Rückert Basis Theorem, the ideal generated by `{aGerm α}` is finitely generated,
  -- hence generated by `{aGerm α | multiIndexDeg α ≤ D}` for some `D : ℕ`.
  have _ : IsNoetherianRing (TauCeti.analyticGerms ℝ x₀) := isNoetherianRing_analyticGerms x₀
  let I : Ideal (TauCeti.analyticGerms ℝ x₀) := Ideal.span (Set.range aGerm)
  have hI_fg : I.FG := IsNoetherian.noetherian I
  obtain ⟨S, hS⟩ := hI_fg
  have hS_in : ∀ g ∈ S, ∃ T : Finset (Fin m → ℕ),
      g ∈ Ideal.span (aGerm '' (T : Set (Fin m → ℕ))) := by
    intro g hg
    have hgI : g ∈ I := by rw [← hS]; exact Ideal.subset_span hg
    rw [Submodule.mem_span_iff_exists_finset_subset] at hgI
    obtain ⟨c, F, hFsub, _, hg_eq⟩ := hgI
    choose idx hidx using fun (x : F) ↦ hFsub x.property
    let T : Finset (Fin m → ℕ) := F.attach.image idx
    refine ⟨T, ?_⟩
    rw [← hg_eq]
    refine Submodule.sum_mem _ fun x hx ↦ ?_
    refine Submodule.smul_mem _ (c x) (Ideal.subset_span ?_)
    exact ⟨idx ⟨x, hx⟩,
      Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, hidx ⟨x, hx⟩⟩
  choose Tf hTf using fun (g : S) ↦ hS_in g.val g.property
  let Tall : Finset (Fin m → ℕ) := S.attach.biUnion Tf
  let D : ℕ := Tall.sup multiIndexDeg
  have hI_eq_D : I = Ideal.span (aGerm '' (multiIndicesLe m D : Set (Fin m → ℕ))) := by
    refine le_antisymm ?_ (Ideal.span_mono (by rintro _ ⟨α, _, rfl⟩; exact ⟨α, rfl⟩))
    rw [← hS, Ideal.span_le]
    intro g hg
    have hmem := hTf ⟨g, hg⟩
    refine Ideal.span_mono ?_ hmem
    rintro _ ⟨α, hα, rfl⟩
    refine ⟨α, ?_, rfl⟩
    rw [Finset.mem_coe, mem_multiIndicesLe_iff]
    exact Finset.le_sup (f := multiIndexDeg)
      (Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, hα⟩)
  -- Step 3: Push forward `I` to `Rxy` and set `K := J * 𝔶^(D+1)`.
  let Rxy := TauCeti.analyticGerms ℝ (x₀, y₀)
  have _ : IsNoetherianRing Rxy := isNoetherianRing_analyticGerms (x₀, y₀)
  have _ : IsLocalRing Rxy := isLocalRing_analyticGerms (x₀, y₀)
  let pb : TauCeti.analyticGerms ℝ x₀ →+* Rxy :=
    TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl
  let J : Ideal Rxy := Ideal.map pb I
  let monGerm : (Fin m → ℕ) → Rxy := fun α ↦
    TauCeti.analyticGerms.ofAnalyticAt (fun p ↦ monomialEval y₀ α p.2)
      (analyticAt_monomialEval y₀ α (x₀, y₀))
  have hyGen_an : ∀ j : Fin m,
      AnalyticAt ℝ (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 j - y₀ j) (x₀, y₀) :=
    fun j ↦ by
      have hproj : AnalyticAt ℝ (fun y : Fin m → ℝ ↦ y j) y₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).analyticAt y₀
      exact (hproj.comp (analyticAt_snd (p := (x₀, y₀)))).sub analyticAt_const
  let yGen : Fin m → Rxy := fun j ↦
    TauCeti.analyticGerms.ofAnalyticAt
      (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 j - y₀ j) (hyGen_an j)
  let 𝔶 : Ideal Rxy := Ideal.span (Set.range yGen)
  have h𝔶_le_max : 𝔶 ≤ IsLocalRing.maximalIdeal Rxy := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal_analyticGerms_iff]
    simp [yGen]
  have hmon_mem_pow : ∀ (α : Fin m → ℕ), monGerm α ∈ 𝔶 ^ multiIndexDeg α := by
    intro α
    have hprod : monGerm α = ∏ j : Fin m, (yGen j) ^ α j := by
      apply Subtype.ext
      change Rxy.subtype (monGerm α) = Rxy.subtype (∏ j : Fin m, (yGen j) ^ α j)
      rw [map_prod]
      simp only [map_pow, Subring.subtype_apply, monGerm, yGen,
        TauCeti.analyticGerms.coe_ofAnalyticAt]
      change Germ.coeRingHom (𝓝 (x₀, y₀)) (fun p ↦ monomialEval y₀ α p.2) =
        ∏ j : Fin m, (Germ.coeRingHom (𝓝 (x₀, y₀)) (fun p ↦ p.2 j - y₀ j)) ^ α j
      simp only [← map_pow, ← map_prod]
      exact Germ.coe_eq.2 (Eventually.of_forall fun p ↦ by
        simp [monomialEval_def, Finset.prod_apply])
    rw [hprod, multiIndexDeg_def]
    have hpow_j : ∀ j : Fin m, (yGen j) ^ α j ∈ 𝔶 ^ α j := fun j ↦
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) (α j)
    have hfin : (∏ j : Fin m, (yGen j) ^ α j) ∈ ∏ j : Fin m, 𝔶 ^ α j :=
      Ideal.prod_mem_prod fun j _ ↦ hpow_j j
    rwa [Finset.prod_pow_eq_pow_sum] at hfin
  -- Show `𝔶 ^ (D + 1) = Ideal.span (monGerm '' multiIndicesEq m (D + 1))`.
  have h𝔶_pow_eq : 𝔶 ^ (D + 1) =
      Ideal.span (monGerm '' (multiIndicesEq m (D + 1) : Set (Fin m → ℕ))) := by
    refine le_antisymm ?_ ?_
    · have hrec : ∀ s : ℕ,
          𝔶 ^ s ≤ Ideal.span (monGerm '' (multiIndicesEq m s : Set (Fin m → ℕ))) := by
        intro s
        induction s with
        | zero =>
          rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
          refine Ideal.subset_span ⟨0, ?_, ?_⟩
          · rw [Finset.mem_coe, mem_multiIndicesEq_iff]; simp [multiIndexDeg]
          · dsimp only [monGerm]
            rw [← TauCeti.analyticGerms.ofAnalyticAt_one]
            exact TauCeti.analyticGerms.ofAnalyticAt_congr
              (Eventually.of_forall fun p ↦ monomialEval_zero y₀ p.2)
        | succ s ihs =>
          rw [pow_succ, Ideal.mul_le]
          intro x hx y hy
          have hx' :
              x ∈ Ideal.span (monGerm '' (multiIndicesEq m s : Set (Fin m → ℕ))) := ihs hx
          refine Submodule.span_induction (p := fun y' _ ↦
              x * y' ∈ Ideal.span (monGerm '' (multiIndicesEq m (s + 1) : Set (Fin m → ℕ))))
            ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨j, rfl⟩
            refine Submodule.span_induction (p := fun x' _ ↦
                x' * yGen j ∈
                  Ideal.span (monGerm '' (multiIndicesEq m (s + 1) : Set (Fin m → ℕ))))
              ?_ ?_ ?_ ?_ hx'
            · rintro _ ⟨α, hα, rfl⟩
              have hmul : monGerm α * yGen j = monGerm (α + Pi.single j 1) := by
                rw [← TauCeti.analyticGerms.ofAnalyticAt_mul]
                exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun p ↦ by
                  simp [monomialEval_add_single, mul_comm])
              rw [hmul]
              refine Ideal.subset_span ⟨α + Pi.single j 1, ?_, rfl⟩
              rw [Finset.mem_coe, mem_multiIndicesEq_iff, multiIndexDeg_add_single,
                mem_multiIndicesEq_iff.1 hα]
            · simp
            · intro a b _ _ ha hb; rw [add_mul]; exact Ideal.add_mem _ ha hb
            · intro r a _ ha; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r ha
          · simp
          · intro a b _ _ ha hb; rw [mul_add]; exact Ideal.add_mem _ ha hb
          · intro r a _ ha
            rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r ha
      exact hrec (D + 1)
    · rw [Ideal.span_le]
      rintro _ ⟨β, hβ, rfl⟩
      have hdeg : multiIndexDeg β = D + 1 := mem_multiIndicesEq_iff.1 hβ
      rw [← hdeg]; exact hmon_mem_pow β
  -- Step 4: Set `remGerm := fGerm - ∑_{|α| ≤ D} pb(aGerm α) * monGerm α`.
  let fGerm : Rxy := TauCeti.analyticGerms.ofAnalyticAt f hf
  let remGerm : Rxy := fGerm - ∑ α ∈ multiIndicesLe m D, pb (aGerm α) * monGerm α
  let K : Ideal Rxy := J * 𝔶 ^ (D + 1)
  have hrem_in_K_add_pow : ∀ k : ℕ, remGerm ∈ K + (IsLocalRing.maximalIdeal Rxy) ^ k := by
    intro k
    let k' : ℕ := max k (D + 1)
    have hrem_k' : remGerm =
        (∑ α ∈ ((multiIndicesLe m k').filter (fun α ↦ multiIndexDeg α < k')).filter
            (fun α ↦ D + 1 ≤ multiIndexDeg α), pb (aGerm α) * monGerm α) +
        ∑ β ∈ multiIndicesEq m k', monGerm β *
          TauCeti.analyticGerms.ofAnalyticAt (R k' β) (hR_an k' β) := by
      have hall_a : ∀ᶠ p in 𝓝 (x₀, y₀),
          ∀ α ∈ (multiIndicesLe m k').filter (fun α ↦ multiIndexDeg α < k'),
            A k' α p.1 = aFun α p.1 := by
        refine (Finset.eventually_all _).2 fun α hα ↦ ?_
        have hlt : multiIndexDeg α < k' := (Finset.mem_filter.1 hα).2
        exact (continuous_fst.continuousAt (x := (x₀, y₀))).tendsto.eventually
          (hA_eq_aFun k' α hlt)
      have hEq : fGerm =
          (∑ α ∈ (multiIndicesLe m k').filter (fun α ↦ multiIndexDeg α < k'),
            pb (aGerm α) * monGerm α) +
          ∑ β ∈ multiIndicesEq m k', monGerm β *
            TauCeti.analyticGerms.ofAnalyticAt (R k' β) (hR_an k' β) := by
        apply Subtype.ext
        rw [← Subring.subtype_apply, ← Subring.subtype_apply]
        have hpba : ∀ α, pb (aGerm α) =
            TauCeti.analyticGerms.ofAnalyticAt (aFun α ∘ Prod.fst)
              ((haFun_an α).comp analyticAt_fst) := fun α ↦
          TauCeti.analyticGerms.pullback_ofAnalyticAt Prod.fst analyticAt_fst rfl
            (aFun α) (haFun_an α)
        simp_rw [hpba]
        simp only [map_add, map_sum, map_mul, Subring.subtype_apply, fGerm, monGerm,
          TauCeti.analyticGerms.coe_ofAnalyticAt]
        change Germ.coeRingHom (𝓝 (x₀, y₀)) f =
          (∑ α ∈ (multiIndicesLe m k').filter (fun α ↦ multiIndexDeg α < k'),
            Germ.coeRingHom (𝓝 (x₀, y₀)) (aFun α ∘ Prod.fst) *
              Germ.coeRingHom (𝓝 (x₀, y₀)) (fun p ↦ monomialEval y₀ α p.2)) +
          ∑ β ∈ multiIndicesEq m k',
            Germ.coeRingHom (𝓝 (x₀, y₀)) (fun p ↦ monomialEval y₀ β p.2) *
              Germ.coeRingHom (𝓝 (x₀, y₀)) (R k' β)
        simp only [← map_mul, ← map_sum, ← map_add]
        exact Germ.coe_eq.2 (by
          filter_upwards [hAR_eq k', hall_a] with p hp hpa
          simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Function.comp_apply]
          rw [hp]
          congr 1
          refine Finset.sum_congr rfl fun α hα ↦ by rw [hpa α hα])
      have hun : (multiIndicesLe m k').filter (fun α ↦ multiIndexDeg α < k') =
          multiIndicesLe m D ∪
            ((multiIndicesLe m k').filter (fun α ↦ multiIndexDeg α < k')).filter
              (fun α ↦ D + 1 ≤ multiIndexDeg α) := by
        ext α
        simp only [Finset.mem_union, Finset.mem_filter, mem_multiIndicesLe_iff]
        omega
      have hd : Disjoint (multiIndicesLe m D)
          (((multiIndicesLe m k').filter (fun α ↦ multiIndexDeg α < k')).filter
            (fun α ↦ D + 1 ≤ multiIndexDeg α)) := by
        rw [Finset.disjoint_left]
        intro α h1 h2
        rw [mem_multiIndicesLe_iff] at h1
        rw [Finset.mem_filter] at h2
        omega
      dsimp only [remGerm]
      rw [hEq]
      conv_lhs => rw [hun, Finset.sum_union hd]
      ring
    rw [hrem_k']
    refine Submodule.add_mem_sup ?_ ?_
    · refine Ideal.sum_mem K fun α hα ↦ ?_
      have hge : D + 1 ≤ multiIndexDeg α := (Finset.mem_filter.1 hα).2
      have h1 : pb (aGerm α) ∈ J := Ideal.mem_map_of_mem pb (Ideal.subset_span ⟨α, rfl⟩)
      have h2 : monGerm α ∈ 𝔶 ^ (D + 1) :=
        Ideal.pow_le_pow_right hge (hmon_mem_pow α)
      exact Ideal.mul_mem_mul h1 h2
    · refine Ideal.sum_mem _ fun β hβ ↦ ?_
      have hdeg : multiIndexDeg β = k' := mem_multiIndicesEq_iff.1 hβ
      have h1 : monGerm β ∈ (IsLocalRing.maximalIdeal Rxy) ^ k :=
        Ideal.pow_le_pow_right (le_max_left k (D + 1))
          (Ideal.pow_right_mono h𝔶_le_max k' (hdeg ▸ hmon_mem_pow β))
      exact Ideal.mul_mem_right _ _ h1
  -- Step 5: Apply Krull's Intersection Theorem in `Rxy ⧸ K` to conclude `remGerm ∈ K`.
  have hrem_in_K : remGerm ∈ K := by
    by_cases hK : K = ⊤
    · rw [hK]; trivial
    · have _ : Nontrivial (Rxy ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr hK
      have _ : IsNoetherianRing (Rxy ⧸ K) :=
        isNoetherianRing_of_surjective Rxy (Rxy ⧸ K) (Ideal.Quotient.mk K)
          Ideal.Quotient.mk_surjective
      have _ : IsLocalRing (Rxy ⧸ K) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
      let mQ : Ideal (Rxy ⧸ K) := (IsLocalRing.maximalIdeal Rxy).map (Ideal.Quotient.mk K)
      have hmQ_ne : mQ ≠ ⊤ := by
        intro htop
        rw [Ideal.eq_top_iff_one] at htop
        have h1 : (1 : Rxy) ∈ IsLocalRing.maximalIdeal Rxy ⊔ K := by
          have : Ideal.Quotient.mk K 1 ∈ mQ := by simpa using htop
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at this
          obtain ⟨r, hr, hr1⟩ := this
          have hsub : 1 - r ∈ K := Ideal.Quotient.eq.1 hr1.symm
          have heq : (1 : Rxy) = r + (1 - r) := by ring
          rw [heq]
          exact Submodule.add_mem_sup hr hsub
        have hKle : K ≤ IsLocalRing.maximalIdeal Rxy := IsLocalRing.le_maximalIdeal hK
        rw [sup_eq_left.2 hKle] at h1
        exact (IsLocalRing.maximalIdeal.isMaximal Rxy).ne_top ((Ideal.eq_top_iff_one _).2 h1)
      have hkrull : (⨅ k : ℕ, mQ ^ k) = ⊥ :=
        Ideal.iInf_pow_eq_bot_of_isLocalRing mQ hmQ_ne
      have hmem_inf : Ideal.Quotient.mk K remGerm ∈ ⨅ k : ℕ, mQ ^ k := by
        rw [Ideal.mem_iInf]
        intro k
        obtain ⟨u, huK, v, hvM, huv⟩ := Submodule.mem_sup.1 (hrem_in_K_add_pow k)
        have hmk : Ideal.Quotient.mk K remGerm = Ideal.Quotient.mk K v := by
          rw [← huv, map_add, Ideal.Quotient.eq_zero_iff_mem.2 huK, zero_add]
        rw [hmk, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hvM
      rw [hkrull, Ideal.mem_bot] at hmem_inf
      exact Ideal.Quotient.eq_zero_iff_mem.1 hmem_inf
  -- Step 6: Express `remGerm ∈ J * 𝔶^(D+1)` via generators `pb(aGerm α) * monGerm β`.
  have hK_eq : K = Ideal.span ((fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦
      pb (aGerm p.1) * monGerm p.2) ''
      ((multiIndicesLe m D ×ˢ multiIndicesEq m (D + 1) : Finset _) : Set _)) := by
    have hJ_span : J = Ideal.span ((fun α ↦ pb (aGerm α)) ''
        (multiIndicesLe m D : Set (Fin m → ℕ))) := by
      dsimp only [J]
      rw [hI_eq_D, Ideal.map_span, Set.image_image]
    rw [show K = J * 𝔶 ^ (D + 1) from rfl, hJ_span, h𝔶_pow_eq, Ideal.span_mul_span]
    congr 1
    ext z
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩
      exact ⟨α, β, ⟨hα, hβ⟩, rfl⟩
    · rintro ⟨α, β, ⟨hα, hβ⟩, rfl⟩
      exact ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩
  rw [hK_eq, Set.image_eq_range, Ideal.mem_span_range_iff_exists_fun] at hrem_in_K
  obtain ⟨cGerm, hcGerm⟩ := hrem_in_K
  have hchoose_w : ∀ β α, ∃ (w : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
      (hw : AnalyticAt ℝ w (x₀, y₀)),
      TauCeti.analyticGerms.ofAnalyticAt w hw =
        if h : (α, β) ∈ multiIndicesLe m D ×ˢ multiIndicesEq m (D + 1) then
          cGerm ⟨(α, β), h⟩
        else 0 := by
    intro β α
    by_cases h : (α, β) ∈ multiIndicesLe m D ×ˢ multiIndicesEq m (D + 1)
    · obtain ⟨w, hw, hweq⟩ :=
        TauCeti.analyticGerms.exists_ofAnalyticAt (cGerm ⟨(α, β), h⟩)
      exact ⟨w, hw, by simp [h, hweq]⟩
    · exact ⟨0, analyticAt_const, by simp [h]⟩
  choose w hw_an hw_germ using hchoose_w
  refine ⟨D, aFun, w, haFun_an, hw_an, ?_, ?_⟩
  · -- Translate the germ identity back to `∀ᶠ p in 𝓝 (x₀, y₀)`.
    have hgerm_eq : fGerm = ∑ α ∈ multiIndicesLe m D, pb (aGerm α) *
        (monGerm α + ∑ β ∈ multiIndicesEq m (D + 1),
          monGerm β * TauCeti.analyticGerms.ofAnalyticAt (w β α) (hw_an β α)) := by
      have hf_eq :
          fGerm = (∑ α ∈ multiIndicesLe m D, pb (aGerm α) * monGerm α) + remGerm := by
        dsimp only [remGerm]; ring
      have hprod_sum : remGerm = ∑ α ∈ multiIndicesLe m D, pb (aGerm α) *
          ∑ β ∈ multiIndicesEq m (D + 1),
            monGerm β * TauCeti.analyticGerms.ofAnalyticAt (w β α) (hw_an β α) := by
        rw [← hcGerm]
        let Pset := multiIndicesLe m D ×ˢ multiIndicesEq m (D + 1)
        let term : (Fin m → ℕ) × (Fin m → ℕ) → Rxy := fun p ↦
          (if h : p ∈ Pset then cGerm ⟨p, h⟩ else 0) * (pb (aGerm p.1) * monGerm p.2)
        calc ∑ p : ↥Pset, cGerm p • (pb (aGerm p.val.1) * monGerm p.val.2)
            = ∑ p ∈ Pset.attach, term p.val := by
              rw [Finset.univ_eq_attach]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              simp [term, p.property, smul_eq_mul]
          _ = ∑ p ∈ Pset, term p := Finset.sum_attach Pset term
          _ = ∑ α ∈ multiIndicesLe m D, pb (aGerm α) *
                ∑ β ∈ multiIndicesEq m (D + 1),
                  monGerm β * TauCeti.analyticGerms.ofAnalyticAt (w β α) (hw_an β α) := by
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun α hα ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun β hβ ↦ ?_
              have hpair : (α, β) ∈ multiIndicesLe m D ×ˢ multiIndicesEq m (D + 1) :=
                Finset.mem_product.2 ⟨hα, hβ⟩
              dsimp only [term, Pset]
              rw [hw_germ β α]
              simp only [hpair, ↓reduceDIte]
              ring
      rw [hf_eq, hprod_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    have hcoe := congrArg Rxy.subtype hgerm_eq
    have hpba : ∀ α, pb (aGerm α) =
        TauCeti.analyticGerms.ofAnalyticAt (aFun α ∘ Prod.fst)
          ((haFun_an α).comp analyticAt_fst) := fun α ↦
      TauCeti.analyticGerms.pullback_ofAnalyticAt Prod.fst analyticAt_fst rfl
        (aFun α) (haFun_an α)
    simp_rw [hpba] at hcoe
    simp only [map_sum, map_mul, map_add, Subring.subtype_apply, fGerm, monGerm,
      TauCeti.analyticGerms.coe_ofAnalyticAt] at hcoe
    change Germ.coeRingHom (𝓝 (x₀, y₀)) f =
      ∑ α ∈ multiIndicesLe m D,
        Germ.coeRingHom (𝓝 (x₀, y₀)) (aFun α ∘ Prod.fst) *
          (Germ.coeRingHom (𝓝 (x₀, y₀)) (fun p ↦ monomialEval y₀ α p.2) +
            ∑ β ∈ multiIndicesEq m (D + 1),
              Germ.coeRingHom (𝓝 (x₀, y₀)) (fun p ↦ monomialEval y₀ β p.2) *
                Germ.coeRingHom (𝓝 (x₀, y₀)) (w β α)) at hcoe
    simp only [← map_mul, ← map_sum, ← map_add] at hcoe
    filter_upwards [Germ.coe_eq.1 hcoe] with p hp
    simpa only [Finset.sum_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply] using hp
  · -- Nonvanishing of fiber linear combinations `∑_α b_α P_α(x, y)`.
    intro x b hw_cont ⟨α₀, hα₀, hb₀⟩ hzero
    let u : (Fin m → ℕ) → (Fin m → ℝ) → ℝ :=
      fun β y ↦ ∑ α ∈ multiIndicesLe m D, b α * w β α (x, y)
    have hu_cont : ∀ β ∈ multiIndicesEq m (D + 1), ContinuousAt (u β) y₀ := fun β hβ ↦
      tendsto_finsetSum _ fun α hα ↦ continuousAt_const.mul (hw_cont β hβ α hα)
    have hrearr : (fun y ↦
        (∑ α ∈ multiIndicesLe m D, b α * monomialEval y₀ α y) +
        ∑ β ∈ multiIndicesEq m (D + 1),
          monomialEval y₀ β y * u β y) =ᶠ[𝓝 y₀] 0 := by
      filter_upwards [hzero] with y hy
      change _ = (0 : ℝ) at hy ⊢
      rw [← hy]
      dsimp only [u]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      calc ∑ β ∈ multiIndicesEq m (D + 1),
            monomialEval y₀ β y * ∑ α ∈ multiIndicesLe m D, b α * w β α (x, y)
          = ∑ β ∈ multiIndicesEq m (D + 1), ∑ α ∈ multiIndicesLe m D,
              b α * (monomialEval y₀ β y * w β α (x, y)) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ ↦ by ring
        _ = ∑ α ∈ multiIndicesLe m D, ∑ β ∈ multiIndicesEq m (D + 1),
              b α * (monomialEval y₀ β y * w β α (x, y)) := Finset.sum_comm
        _ = ∑ α ∈ multiIndicesLe m D, b α *
              ∑ β ∈ multiIndicesEq m (D + 1), monomialEval y₀ β y * w β α (x, y) :=
            Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum _ _ _).symm
    exact hb₀ (eq_zero_of_monomialEval_add_higher_eventuallyEq_zero hu_cont hrearr α₀ hα₀)

end MultiIndexFactorization

end Real
