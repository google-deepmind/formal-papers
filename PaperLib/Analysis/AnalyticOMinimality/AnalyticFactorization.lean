/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic
import PaperLib.Analysis.Analytic.GermRing
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Hadamard
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Germ
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian

/-!
# Denef–van den Dries Factorization of Real Analytic Functions

This module proves the multivariable Denef–van den Dries factorization theorem
(`Real.exists_dvd_factorization`) for real analytic functions `f : (Fin m → ℝ) × (Fin k → ℝ) → ℝ`:
locally near `(x₀, y₀)`, `f (x, y) = ∑ l : Fin s, a l x * u l (x, y)` where each `a l` is
analytic at `x₀`, each `u l` is analytic at `(x₀, y₀)`, and no non-trivial linear combination of
the fiber slices `y ↦ u l (x₀, y)` vanishes identically near `y₀`.
-/

public section

noncomputable section

open Filter Topology Set

namespace Real

section GermRingHelpers

private lemma ofAnalyticAt_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {f : E → ℝ} (hf : AnalyticAt ℝ f a) (n : ℕ) :
    (TauCeti.analyticGerms.ofAnalyticAt f hf) ^ n =
      TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ f x ^ n) (hf.pow n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← TauCeti.analyticGerms.ofAnalyticAt_one]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ (pow_zero _).symm)
  | succ n ih =>
    rw [pow_succ, ih, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr
      (Eventually.of_forall fun _ ↦ by simp [pow_succ])

private lemma ofAnalyticAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) a) :
    ∑ i ∈ s, TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i) =
      TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ ∑ i ∈ s, f i x)
        (Finset.analyticAt_fun_sum s fun i _ ↦ hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← TauCeti.analyticGerms.ofAnalyticAt_zero]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr
      (Eventually.of_forall fun _ ↦ (Finset.sum_empty).symm)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← TauCeti.analyticGerms.ofAnalyticAt_add]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr
      (Eventually.of_forall fun _ ↦ by simp [Finset.sum_insert hi])

private lemma ofAnalyticAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) a) :
    ∏ i ∈ s, TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i) =
      TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ ∏ i ∈ s, f i x)
        (Finset.analyticAt_fun_prod s fun i _ ↦ hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← TauCeti.analyticGerms.ofAnalyticAt_one]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr
      (Eventually.of_forall fun _ ↦ (Finset.prod_empty).symm)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr
      (Eventually.of_forall fun _ ↦ by simp [Finset.prod_insert hi])

private lemma isNoetherianRing_analyticGerms_complex_pi (ι : Type) [Fintype ι] :
    IsNoetherianRing (TauCeti.analyticGerms ℂ (0 : ι → ℂ)) := by
  let V := ι → ℂ
  have : IsNoetherianRing
      ↑((TauCeti.holomorphicStructureSheaf (modelWithCornersSelf ℂ V) V).presheaf.stalk (0 : V)) :=
    TauCeti.holomorphicStructureSheaf.stalkIsNoetherianRing (0 : V)
  let toGerm :=
    TauCeti.holomorphicStructureSheaf.toFilterGerm (modelWithCornersSelf ℂ V) V (0 : V) (𝓝 0) le_rfl
  have hmem : ∀ s, toGerm s ∈ TauCeti.analyticGerms ℂ (0 : V) := fun s ↦ by
    obtain ⟨φ, hφ, hφ_eq⟩ :=
      TauCeti.holomorphicStructureSheaf.exists_analyticAt_toFilterGerm_eq (0 : V) s
    rw [hφ_eq (𝓝 0) le_rfl]
    exact TauCeti.mem_analyticGerms_iff.2 ⟨φ, hφ, rfl⟩
  let toAnalytic :
      ↑((TauCeti.holomorphicStructureSheaf (modelWithCornersSelf ℂ V) V).presheaf.stalk (0 : V)) →+*
        TauCeti.analyticGerms ℂ (0 : V) :=
    toGerm.codRestrict (TauCeti.analyticGerms ℂ (0 : V)) hmem
  have hsurj : Function.Surjective toAnalytic := fun g ↦ by
    obtain ⟨φ, hφ, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt g
    obtain ⟨s, hs⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq_of_analyticAt hφ
    refine ⟨s, Subtype.ext ?_⟩
    simpa [toAnalytic, toGerm, TauCeti.analyticGerms.coe_ofAnalyticAt] using hs (𝓝 0) le_rfl
  exact isNoetherianRing_of_surjective _ _ toAnalytic hsurj

private lemma isNoetherianRing_analyticGerms_real_pi (ι : Type) [Fintype ι] :
    IsNoetherianRing (TauCeti.analyticGerms ℝ (0 : ι → ℝ)) := by
  have : IsNoetherianRing (TauCeti.analyticGerms ℂ (0 : ι → ℂ)) :=
    isNoetherianRing_analyticGerms_complex_pi ι
  let A := TauCeti.analyticGerms ℝ (0 : ι → ℝ)
  let B := TauCeti.analyticGerms ℂ (0 : ι → ℂ)
  have hzero_eq : (fun i : ι ↦ (((0 : ι → ℝ) i : ℝ) : ℂ)) = (0 : ι → ℂ) := by ext i; simp
  let ofRealPi : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have hofRealPi_zero : ofRealPi 0 = 0 := map_zero ofRealPi
  have hex_cplx (φ : A) :
      ∃ (F : (ι → ℂ) → ℂ) (hF : AnalyticAt ℂ F 0),
        ∀ (f : (ι → ℝ) → ℝ) (hf : AnalyticAt ℝ f 0),
          TauCeti.analyticGerms.ofAnalyticAt f hf = φ →
          ∀ᶠ x : ι → ℝ in 𝓝 0, F (fun i ↦ (x i : ℂ)) = (f x : ℂ) := by
    obtain ⟨f₀, hf₀, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    obtain ⟨r, hr, F, hFon, hFeq, -⟩ := hf₀.exists_complexification
    have h0 : (0 : ι → ℂ) ∈ Metric.ball (fun i : ι ↦ (((0 : ι → ℝ) i : ℝ) : ℂ)) r := by
      rw [hzero_eq]
      exact Metric.mem_ball_self hr
    have hF : AnalyticAt ℂ F 0 := hFon 0 h0
    refine ⟨F, hF, fun f hf heq ↦ ?_⟩
    have hff₀ : f =ᶠ[𝓝 (0 : ι → ℝ)] f₀ :=
      TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.1 heq
    filter_upwards [Metric.ball_mem_nhds (0 : ι → ℝ) hr, hff₀] with x hx hfx
    rw [hFeq x hx, hfx]
  let cFun : A → B := fun φ ↦
    TauCeti.analyticGerms.ofAnalyticAt (hex_cplx φ).choose (hex_cplx φ).choose_spec.choose
  have hcFun_eq {f : (ι → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) {F : (ι → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0)
      (hreal : ∀ᶠ x : ι → ℝ in 𝓝 0, F (fun i ↦ (x i : ℂ)) = (f x : ℂ)) :
      cFun (TauCeti.analyticGerms.ofAnalyticAt f hf) = TauCeti.analyticGerms.ofAnalyticAt F hF := by
    apply TauCeti.analyticGerms.ofAnalyticAt_congr
    have hspec := (hex_cplx (TauCeti.analyticGerms.ofAnalyticAt f hf)).choose_spec.choose_spec
      f hf rfl
    have hF0 : AnalyticAt ℂ (hex_cplx (TauCeti.analyticGerms.ofAnalyticAt f hf)).choose
        (fun i : ι ↦ (((0 : ι → ℝ) i : ℝ) : ℂ)) := by
      rw [hzero_eq]
      exact (hex_cplx (TauCeti.analyticGerms.ofAnalyticAt f hf)).choose_spec.choose
    have hF' : AnalyticAt ℂ F (fun i : ι ↦ (((0 : ι → ℝ) i : ℝ) : ℂ)) := by
      rw [hzero_eq]
      exact hF
    have hev := AnalyticAt.eventuallyEq_of_eventually_real hF0 hF' (by
      filter_upwards [hspec, hreal] with x hx1 hx2
      rw [hx1, hx2])
    rwa [hzero_eq] at hev
  let c : A →+* B :=
    { toFun := cFun
      map_one' := by
        rw [← TauCeti.analyticGerms.ofAnalyticAt_one]
        exact (hcFun_eq analyticAt_const analyticAt_const
          (Eventually.of_forall fun _ ↦ Complex.ofReal_one.symm)).trans
          TauCeti.analyticGerms.ofAnalyticAt_one
      map_zero' := by
        rw [← TauCeti.analyticGerms.ofAnalyticAt_zero]
        exact (hcFun_eq analyticAt_const analyticAt_const
          (Eventually.of_forall fun _ ↦ Complex.ofReal_zero.symm)).trans
          TauCeti.analyticGerms.ofAnalyticAt_zero
      map_add' := fun φ₁ φ₂ ↦ by
        obtain ⟨f₁, hf₁, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ₁
        obtain ⟨f₂, hf₂, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ₂
        obtain ⟨F₁, hF₁, h1⟩ := hex_cplx (TauCeti.analyticGerms.ofAnalyticAt f₁ hf₁)
        obtain ⟨F₂, hF₂, h2⟩ := hex_cplx (TauCeti.analyticGerms.ofAnalyticAt f₂ hf₂)
        rw [← TauCeti.analyticGerms.ofAnalyticAt_add, hcFun_eq hf₁ hF₁ (h1 f₁ hf₁ rfl),
          hcFun_eq hf₂ hF₂ (h2 f₂ hf₂ rfl), ← TauCeti.analyticGerms.ofAnalyticAt_add]
        refine hcFun_eq (hf₁.add hf₂) (hF₁.add hF₂) ?_
        filter_upwards [h1 f₁ hf₁ rfl, h2 f₂ hf₂ rfl] with x hx1 hx2
        simp [hx1, hx2]
      map_mul' := fun φ₁ φ₂ ↦ by
        obtain ⟨f₁, hf₁, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ₁
        obtain ⟨f₂, hf₂, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ₂
        obtain ⟨F₁, hF₁, h1⟩ := hex_cplx (TauCeti.analyticGerms.ofAnalyticAt f₁ hf₁)
        obtain ⟨F₂, hF₂, h2⟩ := hex_cplx (TauCeti.analyticGerms.ofAnalyticAt f₂ hf₂)
        rw [← TauCeti.analyticGerms.ofAnalyticAt_mul, hcFun_eq hf₁ hF₁ (h1 f₁ hf₁ rfl),
          hcFun_eq hf₂ hF₂ (h2 f₂ hf₂ rfl), ← TauCeti.analyticGerms.ofAnalyticAt_mul]
        refine hcFun_eq (hf₁.mul hf₂) (hF₁.mul hF₂) ?_
        filter_upwards [h1 f₁ hf₁ rfl, h2 f₂ hf₂ rfl] with x hx1 hx2
        simp [hx1, hx2] }
  have hr_an {F : (ι → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) :
      AnalyticAt ℝ (fun x : ι → ℝ ↦ (F (fun i ↦ (x i : ℂ))).re) 0 :=
    (Complex.reCLM.analyticAt (F 0)).comp_of_eq
      ((hF.restrictScalars (𝕜 := ℝ)).comp_of_eq (ofRealPi.analyticAt 0) hofRealPi_zero) rfl
  let rePartFun : B → A := fun ψ ↦
    let h := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
    TauCeti.analyticGerms.ofAnalyticAt (fun x : ι → ℝ ↦ (h.choose (fun i ↦ (x i : ℂ))).re)
      (hr_an h.choose_spec.choose)
  have hrePart_ofAnalyticAt {F : (ι → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) :
      rePartFun (TauCeti.analyticGerms.ofAnalyticAt F hF) =
        TauCeti.analyticGerms.ofAnalyticAt (fun x : ι → ℝ ↦ (F (fun i ↦ (x i : ℂ))).re)
          (hr_an hF) := by
    apply TauCeti.analyticGerms.ofAnalyticAt_congr
    have heq := TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.1
      (TauCeti.analyticGerms.exists_ofAnalyticAt
        (TauCeti.analyticGerms.ofAnalyticAt F hF)).choose_spec.choose_spec
    have hT : Tendsto ofRealPi (𝓝 (0 : ι → ℝ)) (𝓝 (0 : ι → ℂ)) := by
      simpa [hofRealPi_zero] using ofRealPi.continuous.tendsto (0 : ι → ℝ)
    filter_upwards [hT.eventually heq] with x hx
    exact congrArg Complex.re hx
  let rePart : B →+ A :=
    { toFun := rePartFun
      map_zero' := by
        rw [← TauCeti.analyticGerms.ofAnalyticAt_zero, hrePart_ofAnalyticAt]
        exact (TauCeti.analyticGerms.ofAnalyticAt_congr
          (Eventually.of_forall fun _ ↦ by simp)).trans
          TauCeti.analyticGerms.ofAnalyticAt_zero
      map_add' := fun ψ₁ ψ₂ ↦ by
        obtain ⟨F₁, hF₁, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ₁
        obtain ⟨F₂, hF₂, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ₂
        rw [← TauCeti.analyticGerms.ofAnalyticAt_add, hrePart_ofAnalyticAt, hrePart_ofAnalyticAt,
          hrePart_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_add]
        exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ by simp) }
  have hrePart_c (a : A) : rePart (c a) = a := by
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt a
    obtain ⟨F, hF, hreal⟩ := hex_cplx (TauCeti.analyticGerms.ofAnalyticAt f hf)
    change rePartFun (cFun (TauCeti.analyticGerms.ofAnalyticAt f hf)) = _
    rw [hcFun_eq hf hF (hreal f hf rfl), hrePart_ofAnalyticAt]
    apply TauCeti.analyticGerms.ofAnalyticAt_congr
    filter_upwards [hreal f hf rfl] with x hx
    simp [hx]
  have hrePart_mul_c (b : B) (a : A) : rePart (b * c a) = a * rePart b := by
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt a
    obtain ⟨G, hG, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt b
    obtain ⟨F, hF, hreal⟩ := hex_cplx (TauCeti.analyticGerms.ofAnalyticAt f hf)
    change rePartFun (TauCeti.analyticGerms.ofAnalyticAt G hG *
        cFun (TauCeti.analyticGerms.ofAnalyticAt f hf)) =
      TauCeti.analyticGerms.ofAnalyticAt f hf * rePartFun (TauCeti.analyticGerms.ofAnalyticAt G hG)
    rw [hcFun_eq hf hF (hreal f hf rfl), ← TauCeti.analyticGerms.ofAnalyticAt_mul,
      hrePart_ofAnalyticAt, hrePart_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
    apply TauCeti.analyticGerms.ofAnalyticAt_congr
    filter_upwards [hreal f hf rfl] with x hx
    simp only [Pi.mul_apply]
    rw [hx, mul_comm, Complex.re_ofReal_mul]
  have hcomap_map (I : Ideal A) : (I.map c).comap c = I := by
    apply le_antisymm _ Ideal.le_comap_map
    intro a ha
    have hmem : c a ∈ Submodule.span B (c '' (I : Set A)) := ha
    obtain ⟨l, hl_supp, hl_eq⟩ := (Finsupp.mem_span_image_iff_linearCombination B).1 hmem
    have hsum : a = ∑ x ∈ l.support, x * rePart (l x) := by
      have h1 := congrArg rePart hl_eq
      rw [hrePart_c] at h1
      rw [← h1, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_eq_mul, hrePart_mul_c]
    rw [hsum]
    refine Ideal.sum_mem I fun x hx ↦ ?_
    have hxI : x ∈ I := (Finsupp.mem_supported B l).1 hl_supp hx
    rw [mul_comm]
    exact I.mul_mem_left (rePart (l x)) hxI
  let emb : Ideal A ↪o Ideal B :=
    OrderEmbedding.ofMapLEIff (Ideal.map c) fun I J ↦ by
      constructor
      · intro h
        rw [← hcomap_map I, ← hcomap_map J]
        exact Ideal.comap_mono h
      · exact Ideal.map_mono
  exact isNoetherianRing_iff.2 (isNoetherian_iff.2 emb.wellFoundedGT)

private lemma isNoetherianRing_analyticGerms_prodFin (m k : ℕ) :
    IsNoetherianRing (TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ))) := by
  have : IsNoetherianRing (TauCeti.analyticGerms ℝ (0 : Fin m ⊕ Fin k → ℝ)) :=
    isNoetherianRing_analyticGerms_real_pi (Fin m ⊕ Fin k)
  let e : (Fin m ⊕ Fin k → ℝ) ≃L[ℝ] ((Fin m → ℝ) × (Fin k → ℝ)) :=
    { toFun := fun f ↦ (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun f ↦ by ext x; cases x <;> rfl
      right_inv := fun p ↦ Prod.ext rfl rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine continuous_pi fun x ↦ ?_
        cases x with
        | inl i => exact (continuous_apply i).comp continuous_fst
        | inr j => exact (continuous_apply j).comp continuous_snd }
  have he0 : e 0 = (0, 0) := map_zero e
  let req :
      TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) ≃+*
        TauCeti.analyticGerms ℝ (0 : Fin m ⊕ Fin k → ℝ) :=
    TauCeti.analyticGerms.equivOfInverse e e.symm (e.analyticAt 0) (e.symm.analyticAt (0, 0)) he0
      (Eventually.of_forall fun f ↦ e.symm_apply_apply f)
      (Eventually.of_forall fun p ↦ e.apply_symm_apply p)
  exact isNoetherianRing_of_ringEquiv _ req.symm

end GermRingHelpers

attribute [local instance] isNoetherianRing_analyticGerms_real_pi
  isNoetherianRing_analyticGerms_prodFin

/-! ### Section 4: Parametric Hadamard Factorization and Multivariable Fiber Taylor Expansion -/

section ParametricTaylor

/-- One-variable Hadamard factorization with parameter space `E`: for `g : E × ℝ → ℝ` analytic at
`(x₀, 0)`, there exists `q : E × ℝ → ℝ` analytic at `(x₀, 0)` such that
`g (x, t) = g (x, 0) + t * q (x, t)` near `(x₀, 0)`. -/
private lemma exists_hadamard_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {g : E × ℝ → ℝ} (hg : AnalyticAt ℝ g (x₀, 0)) :
    ∃ q : E × ℝ → ℝ, AnalyticAt ℝ q (x₀, 0) ∧
      ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), g p = g (p.1, 0) + p.2 * q p := by
  let L : ℝ → (E × ℝ) →L[ℝ] (E × ℝ) := fun s ↦
    (ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      s • ((ContinuousLinearMap.inr ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ))
  have hLapply (s : ℝ) (p : E × ℝ) : L s p = (p.1, s * p.2) := by
    apply Prod.ext <;> simp [L]
  have hLc : Continuous L := by
    unfold L
    fun_prop
  have hL1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖L s‖ ≤ 1 := fun s hs ↦
    (L s).opNorm_le_bound zero_le_one fun p ↦ by
      rw [hLapply, one_mul, Prod.norm_def, Prod.norm_def]
      refine max_le (le_max_left _ _) ?_
      refine le_trans ?_ (le_max_right ‖p.1‖ ‖p.2‖)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hs.2
  let dg : E × ℝ → ℝ := fun p ↦ fderiv ℝ g p ((0 : E), (1 : ℝ))
  have hdg : AnalyticAt ℝ dg (x₀, 0) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).analyticAt (fderiv ℝ g (x₀, 0))).comp
      hg.fderiv
  let q : E × ℝ → ℝ := fun p ↦ ∫ s in (0 : ℝ)..1, dg ((x₀, 0) + L s (p - (x₀, 0)))
  have hq : AnalyticAt ℝ q (x₀, 0) :=
    hdg.intervalIntegral_comp hLc.aestronglyMeasurable
      (.of_forall fun s hs ↦
        hL1 s (Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le zero_le_one] at hs)))
  refine ⟨q, hq, ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hg.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (x₀, (0 : ℝ)) hρ] with p hp
  have hshift (s : ℝ) : (x₀, (0 : ℝ)) + L s (p - (x₀, 0)) = (p.1, s * p.2) := by
    apply Prod.ext <;> simp [hLapply]
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (p.1, s * p.2) ∈ Metric.ball (x₀, (0 : ℝ)) ρ := by
    rw [Metric.mem_ball, Prod.dist_eq] at hp ⊢
    refine max_lt (lt_of_le_of_lt (le_max_left _ _) hp) ?_
    have hp2 : |p.2| < ρ := by
      simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hp
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt hp2
  have hcont : ContinuousOn (fun s : ℝ ↦ dg (p.1, s * p.2) * p.2) (Icc 0 1) := by
    intro s hs
    have hdg_s : ContinuousAt dg (p.1, s * p.2) :=
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).analyticAt _).comp
        (hball _ (hmem s hs)).fderiv).continuousAt
    have hcomp : ContinuousAt (fun t : ℝ ↦ dg (p.1, t * p.2)) s := by
      have hmap : ContinuousAt (fun t : ℝ ↦ (p.1, t * p.2)) s := by fun_prop
      exact ContinuousAt.comp_of_eq (g := dg) (f := fun t : ℝ ↦ (p.1, t * p.2)) hdg_s hmap rfl
    exact (hcomp.mul continuousAt_const).continuousWithinAt
  have hderiv :
      ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ g (p.1, t * p.2)) (dg (p.1, s * p.2) * p.2) s := by
    intro s hs
    have hmul : HasDerivAt (fun t : ℝ ↦ t * p.2) p.2 s := by
      simpa using (hasDerivAt_id s).mul_const p.2
    have hmap : HasDerivAt (fun t : ℝ ↦ (p.1, t * p.2)) ((0 : E), p.2) s :=
      (hasDerivAt_const s p.1).prodMk hmul
    have hcomp := (hball _ (hmem s hs)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hmap
    have hval : fderiv ℝ g (p.1, s * p.2) ((0 : E), p.2) = dg (p.1, s * p.2) * p.2 := by
      have hvec : ((0 : E), p.2) = p.2 • ((0 : E), (1 : ℝ)) := by simp
      rw [hvec, map_smul, smul_eq_mul, mul_comm]
    rwa [hval] at hcomp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ g (p.1, t * p.2))
    (f' := fun s : ℝ ↦ dg (p.1, s * p.2) * p.2)
    (fun s hs ↦ hderiv s (by rwa [Set.uIcc_of_le zero_le_one] at hs))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hqeq : q p * p.2 = ∫ s in (0 : ℝ)..1, dg (p.1, s * p.2) * p.2 := by
    simp only [q, hshift, intervalIntegral.integral_mul_const]
  simp only [one_mul, zero_mul] at hFTC
  linarith

/-- One-variable Hadamard factorization stated on analytic germs. -/
private lemma exists_hadamard_snd_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (φ : TauCeti.analyticGerms ℝ (x₀, (0 : ℝ))) :
    ∃ (c : TauCeti.analyticGerms ℝ x₀) (ψ : TauCeti.analyticGerms ℝ (x₀, (0 : ℝ))),
      φ =
        TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl c +
          TauCeti.analyticGerms.ofAnalyticAt (fun p : E × ℝ ↦ p.2) analyticAt_snd * ψ := by
  obtain ⟨g, hg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
  obtain ⟨q, hq, hfac⟩ := exists_hadamard_snd hg
  have hg0 : AnalyticAt ℝ (fun x : E ↦ g (x, 0)) x₀ :=
    hg.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  refine ⟨TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ g (x, 0)) hg0,
    TauCeti.analyticGerms.ofAnalyticAt q hq, ?_⟩
  rw [TauCeti.analyticGerms.pullback_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_mul,
    ← TauCeti.analyticGerms.ofAnalyticAt_add]
  exact TauCeti.analyticGerms.ofAnalyticAt_congr hfac

/-- Iterated one-variable Taylor expansion in the second factor `ℝ` of `E × ℝ`. -/
private lemma exists_iterated_hadamard_snd_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (φ : TauCeti.analyticGerms ℝ (x₀, (0 : ℝ))) :
    ∃ (c : ℕ → TauCeti.analyticGerms ℝ x₀)
      (r : ℕ → TauCeti.analyticGerms ℝ (x₀, (0 : ℝ))),
      ∀ N : ℕ,
        φ =
          (∑ j ∈ Finset.range N,
            TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl (c j) *
              (TauCeti.analyticGerms.ofAnalyticAt (fun p : E × ℝ ↦ p.2) analyticAt_snd) ^ j) +
          (TauCeti.analyticGerms.ofAnalyticAt (fun p : E × ℝ ↦ p.2) analyticAt_snd) ^ N *
            r N := by
  let t : TauCeti.analyticGerms ℝ (x₀, (0 : ℝ)) :=
    TauCeti.analyticGerms.ofAnalyticAt (fun p : E × ℝ ↦ p.2) analyticAt_snd
  let step : TauCeti.analyticGerms ℝ (x₀, (0 : ℝ)) →
      TauCeti.analyticGerms ℝ x₀ × TauCeti.analyticGerms ℝ (x₀, (0 : ℝ)) := fun ψ ↦
    ((exists_hadamard_snd_germ x₀ ψ).choose,
      (exists_hadamard_snd_germ x₀ ψ).choose_spec.choose)
  have hstep (ψ : TauCeti.analyticGerms ℝ (x₀, (0 : ℝ))) :
      ψ = TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl (step ψ).1 +
        t * (step ψ).2 :=
    (exists_hadamard_snd_germ x₀ ψ).choose_spec.choose_spec
  let r : ℕ → TauCeti.analyticGerms ℝ (x₀, (0 : ℝ)) :=
    Nat.rec φ (fun _ prev ↦ (step prev).2)
  let c : ℕ → TauCeti.analyticGerms ℝ x₀ := fun j ↦ (step (r j)).1
  refine ⟨c, r, fun N ↦ ?_⟩
  induction N with
  | zero => simp [r]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hr : r N = TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl (c N) +
        t * r (N + 1) := hstep (r N)
    calc φ
        = (∑ j ∈ Finset.range N,
            TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl (c j) * t ^ j) +
          t ^ N * r N := ih
      _ = (∑ j ∈ Finset.range N,
            TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl (c j) * t ^ j) +
          t ^ N * (TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl (c N) +
            t * r (N + 1)) := by rw [hr]
      _ = (∑ j ∈ Finset.range N,
            TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl (c j) * t ^ j) +
          (TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl (c N) * t ^ N +
            t ^ (N + 1) * r (N + 1)) := by ring

/-- The finite simplex of multi-indices `α : Fin k → ℕ` of total degree `< N`. -/
private def multiIndexSimplex (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range N).filter fun α ↦ ∑ j : Fin k, α j < N

private lemma mem_multiIndexSimplex {k N : ℕ} {α : Fin k → ℕ} :
    α ∈ multiIndexSimplex k N ↔ ∑ j : Fin k, α j < N := by
  simp only [multiIndexSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) h

/-- Pullback of base germs `(0 : Fin m → ℝ)` into product germs `((0, 0))`. -/
private def basePullback (m k : ℕ) :
    TauCeti.analyticGerms ℝ (0 : Fin m → ℝ) →+*
      TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) :=
  TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl

private lemma analyticAt_fiberCoord (m k : ℕ) (j : Fin k) :
    AnalyticAt ℝ (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ p.2 j) (0, 0) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).analyticAt
    (0 : Fin k → ℝ)).comp_of_eq analyticAt_snd rfl

/-- The `j`-th fiber coordinate germ `(x, y) ↦ y j` at `(0, 0)`. -/
private def fiberCoordGerm (m k : ℕ) (j : Fin k) :
    TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) :=
  TauCeti.analyticGerms.ofAnalyticAt (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ p.2 j)
    (analyticAt_fiberCoord m k j)

/-- The ideal generated by the fiber coordinates `y j` in the product germ ring. -/
private def fiberIdeal (m k : ℕ) :
    Ideal (TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ))) :=
  Ideal.span (Set.range (fiberCoordGerm m k))

private lemma fiberCoordGerm_mem_fiberIdeal (m k : ℕ) (j : Fin k) :
    fiberCoordGerm m k j ∈ fiberIdeal m k :=
  Ideal.subset_span ⟨j, rfl⟩

/-- The fiber monomial germ `y ^ α = ∏ j, (y j) ^ (α j)` at `(0, 0)`. -/
private def fiberMonomial (m k : ℕ) (α : Fin k → ℕ) :
    TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) :=
  ∏ j : Fin k, (fiberCoordGerm m k j) ^ (α j)

private lemma fiberMonomial_mem_fiberIdeal_pow (m k : ℕ) (α : Fin k → ℕ) :
    fiberMonomial m k α ∈ (fiberIdeal m k) ^ (∑ j : Fin k, α j) := by
  classical
  have hsub : ∀ s : Finset (Fin k),
      ∏ j ∈ s, (fiberCoordGerm m k j) ^ (α j) ∈ (fiberIdeal m k) ^ (∑ j ∈ s, α j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (fiberCoordGerm_mem_fiberIdeal m k a) (α a)) ih
  exact hsub Finset.univ

private lemma fiberIdeal_le_maximalIdeal (m k : ℕ) :
    fiberIdeal m k ≤
      IsLocalRing.maximalIdeal
        (TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ))) := by
  rw [fiberIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, TauCeti.analyticGerms.mem_maximalIdeal_iff, fiberCoordGerm,
    TauCeti.analyticGerms.eval_ofAnalyticAt]
  rfl

/-- Continuous linear equivalence splitting `(Fin m → ℝ) × (Fin (k + 1) → ℝ)` into
`((Fin m → ℝ) × (Fin k → ℝ)) × ℝ` by separating `y 0`. -/
private def splitFiberHeadEquiv (m k : ℕ) :
    ((Fin m → ℝ) × (Fin (k + 1) → ℝ)) ≃L[ℝ]
      (((Fin m → ℝ) × (Fin k → ℝ)) × ℝ) :=
  { toFun := fun p ↦ ((p.1, Fin.tail p.2), p.2 0)
    invFun := fun q ↦ (q.1.1, Fin.cons q.2 q.1.2)
    left_inv := fun p ↦ Prod.ext rfl (Fin.cons_self_tail p.2)
    right_inv := fun q ↦ by
      apply Prod.ext
      · apply Prod.ext rfl
        ext i; simp
      · simp
    map_add' := fun p q ↦ by
      apply Prod.ext
      · apply Prod.ext rfl
        ext i; simp [Fin.tail]
      · simp
    map_smul' := fun c p ↦ by
      apply Prod.ext
      · apply Prod.ext rfl
        ext i; simp [Fin.tail]
      · simp
    continuous_toFun := by fun_prop
    continuous_invFun := by
      refine (continuous_fst.comp continuous_fst).prodMk ?_
      refine continuous_pi fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cons_zero]; fun_prop
      · simp only [Fin.cons_succ]; fun_prop }

/-- Multivariable fiber Taylor expansion: every germ `φ` at `(0, 0)` in
`(Fin m → ℝ) × (Fin k → ℝ)` admits base-germ coefficients `a : (Fin k → ℕ) → O_m` such
that for every `N : ℕ`, `φ - ∑_{|α| < N} a α * y ^ α ∈ fiberIdeal m k ^ N`. -/
private lemma exists_fiber_taylor (m : ℕ) :
    ∀ (k : ℕ) (φ : TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ))),
      ∃ a : (Fin k → ℕ) → TauCeti.analyticGerms ℝ (0 : Fin m → ℝ),
        ∀ N : ℕ,
          φ - ∑ α ∈ multiIndexSimplex k N, basePullback m k (a α) * fiberMonomial m k α ∈
            (fiberIdeal m k) ^ N
  | 0, φ => by
    let incl : (Fin m → ℝ) → (Fin m → ℝ) × (Fin 0 → ℝ) := fun x ↦ (x, 0)
    have hincl : AnalyticAt ℝ incl 0 := analyticAt_id.prod analyticAt_const
    let a0 : TauCeti.analyticGerms ℝ (0 : Fin m → ℝ) :=
      TauCeti.analyticGerms.pullback incl hincl rfl φ
    refine ⟨fun _ ↦ a0, fun N ↦ ?_⟩
    cases N with
    | zero =>
      simp
    | succ N =>
      have hsimp : multiIndexSimplex 0 (N + 1) = {Fin.elim0} := by
        ext α
        simp only [mem_multiIndexSimplex, Finset.univ_eq_empty, Finset.sum_empty,
          Nat.succ_pos, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim α Fin.elim0
      rw [hsimp, Finset.sum_singleton]
      have hmon : fiberMonomial m 0 Fin.elim0 = 1 := by
        simp [fiberMonomial]
      have hpb : basePullback m 0 a0 = φ := by
        obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
        simp only [basePullback, a0, TauCeti.analyticGerms.pullback_ofAnalyticAt]
        apply TauCeti.analyticGerms.ofAnalyticAt_congr
        refine Eventually.of_forall fun p ↦ ?_
        have hp : (p.1, (0 : Fin 0 → ℝ)) = p := Prod.ext rfl (Subsingleton.elim _ _)
        exact congrArg f hp
      rw [hmon, mul_one, hpb, sub_self]
      exact Ideal.zero_mem _
  | k + 1, φ => by
    classical
    let e := splitFiberHeadEquiv m k
    have he0 : e (0, 0) = ((0, 0), 0) := by
      apply Prod.ext
      · apply Prod.ext rfl
        ext i; rfl
      · rfl
    have he0' : e.symm ((0, 0), 0) = (0, 0) := by
      rw [← he0, e.symm_apply_apply]
    let φ' : TauCeti.analyticGerms ℝ (((0 : Fin m → ℝ), (0 : Fin k → ℝ)), (0 : ℝ)) :=
      TauCeti.analyticGerms.pullback e.symm (e.symm.analyticAt _) he0' φ
    obtain ⟨c, r, hcr⟩ :=
      exists_iterated_hadamard_snd_germ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) φ'
    have hih := fun j ↦ exists_fiber_taylor m k (c j)
    choose b hb using hih
    let a : (Fin (k + 1) → ℕ) → TauCeti.analyticGerms ℝ (0 : Fin m → ℝ) := fun α ↦
      b (α 0) (Fin.tail α)
    refine ⟨a, fun N ↦ ?_⟩
    -- Pull the 1-variable expansion back along `e` to `(Fin m → ℝ) × (Fin (k + 1) → ℝ)`.
    let pbE :
        TauCeti.analyticGerms ℝ (((0 : Fin m → ℝ), (0 : Fin k → ℝ)), (0 : ℝ)) →+*
          TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin (k + 1) → ℝ)) :=
      TauCeti.analyticGerms.pullback e (e.analyticAt _) he0
    let tailMap : (Fin m → ℝ) × (Fin (k + 1) → ℝ) → (Fin m → ℝ) × (Fin k → ℝ) :=
      fun p ↦ (p.1, Fin.tail p.2)
    have htail_an : AnalyticAt ℝ tailMap (0, 0) :=
      analyticAt_fst.prod (analyticAt_pi_iff.2 fun i ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) i.succ).analyticAt
          (0 : Fin (k + 1) → ℝ)).comp_of_eq analyticAt_snd rfl)
    have htail0 : tailMap (0, 0) = (0, 0) := by
      apply Prod.ext rfl; ext i; rfl
    let pbTail :
        TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) →+*
          TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin (k + 1) → ℝ)) :=
      TauCeti.analyticGerms.pullback tailMap htail_an htail0
    have hpbE_φ' : pbE φ' = φ := by
      simp only [pbE, φ', TauCeti.analyticGerms.pullback_pullback]
      have hid : e.symm ∘ e = id := funext fun p ↦ e.symm_apply_apply p
      obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
      rw [TauCeti.analyticGerms.pullback_ofAnalyticAt]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun p ↦ by
        simp [Function.comp_apply])
    have hpbE_fst (ψ : TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ))) :
        pbE (TauCeti.analyticGerms.pullback Prod.fst analyticAt_fst rfl ψ) = pbTail ψ := by
      obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
      simp only [pbE, pbTail, TauCeti.analyticGerms.pullback_ofAnalyticAt]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun p ↦ rfl)
    have hpbE_t :
        pbE (TauCeti.analyticGerms.ofAnalyticAt
          (fun q : ((Fin m → ℝ) × (Fin k → ℝ)) × ℝ ↦ q.2) analyticAt_snd) =
          fiberCoordGerm m (k + 1) 0 := by
      simp only [pbE, fiberCoordGerm, TauCeti.analyticGerms.pullback_ofAnalyticAt]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun p ↦ rfl)
    have hpbTail_base (ψ : TauCeti.analyticGerms ℝ (0 : Fin m → ℝ)) :
        pbTail (basePullback m k ψ) = basePullback m (k + 1) ψ := by
      obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
      simp only [pbTail, basePullback, TauCeti.analyticGerms.pullback_ofAnalyticAt]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun p ↦ rfl)
    have hpbTail_coord (i : Fin k) :
        pbTail (fiberCoordGerm m k i) = fiberCoordGerm m (k + 1) i.succ := by
      simp only [pbTail, fiberCoordGerm, TauCeti.analyticGerms.pullback_ofAnalyticAt]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun p ↦ rfl)
    have hpbTail_ideal : Ideal.map pbTail (fiberIdeal m k) ≤ fiberIdeal m (k + 1) := by
      rw [fiberIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hpbTail_coord i]
      exact fiberCoordGerm_mem_fiberIdeal m (k + 1) i.succ
    have hpbTail_pow (M : ℕ) {ψ} (hψ : ψ ∈ (fiberIdeal m k) ^ M) :
        pbTail ψ ∈ (fiberIdeal m (k + 1)) ^ M := by
      have hmem : pbTail ψ ∈ Ideal.map pbTail ((fiberIdeal m k) ^ M) :=
        Ideal.mem_map_of_mem pbTail hψ
      rw [Ideal.map_pow] at hmem
      exact Ideal.pow_right_mono hpbTail_ideal M hmem
    have hpbTail_mon (α' : Fin k → ℕ) :
        pbTail (fiberMonomial m k α') =
          ∏ i : Fin k, (fiberCoordGerm m (k + 1) i.succ) ^ (α' i) := by
      simp only [fiberMonomial, map_prod, map_pow, hpbTail_coord]
    have hφ_exp :
        φ = (∑ j ∈ Finset.range N, pbTail (c j) * (fiberCoordGerm m (k + 1) 0) ^ j) +
          (fiberCoordGerm m (k + 1) 0) ^ N * pbE (r N) := by
      have h := congrArg pbE (hcr N)
      rw [hpbE_φ', map_add, map_sum, map_mul, map_pow, hpbE_t] at h
      rw [h]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, hpbE_fst, hpbE_t]
    -- Relate the double sum over `(j, α')` to the simplex sum over `Fin (k + 1) → ℕ`.
    have hsum_reindex :
        (∑ j ∈ Finset.range N,
          ∑ α' ∈ multiIndexSimplex k (N - j),
            basePullback m (k + 1) (b j α') *
              (fiberMonomial m (k + 1) (Fin.cons j α'))) =
        ∑ α ∈ multiIndexSimplex (k + 1) N,
          basePullback m (k + 1) (a α) * fiberMonomial m (k + 1) α := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun (p : Σ _ : ℕ, Fin k → ℕ) _ ↦ Fin.cons p.1 p.2)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun α hα ↦ ?_) (fun p _ ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range, mem_multiIndexSimplex] at hp ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · have h0 : p₁.1 = p₂.1 := by
          simpa using congrFun heq 0
        have ht : p₁.2 = p₂.2 := by
          ext i
          simpa using congrFun heq i.succ
        cases p₁; cases p₂; simp only at h0 ht; subst h0; subst ht; rfl
      · refine ⟨⟨α 0, Fin.tail α⟩, ?_, Fin.cons_self_tail α⟩
        simp only [Finset.mem_sigma, Finset.mem_range, mem_multiIndexSimplex] at hα ⊢
        rw [Fin.sum_univ_succ] at hα
        exact ⟨by omega, by change ∑ i : Fin k, α i.succ < N - α 0; omega⟩
      · simp [a]
    -- Compute the difference as a sum of pieces in `(fiberIdeal m (k + 1)) ^ N`.
    have hdiff_eq :
        φ - ∑ α ∈ multiIndexSimplex (k + 1) N,
            basePullback m (k + 1) (a α) * fiberMonomial m (k + 1) α =
          (∑ j ∈ Finset.range N,
            (pbTail (c j - ∑ α' ∈ multiIndexSimplex k (N - j),
              basePullback m k (b j α') * fiberMonomial m k α')) *
              (fiberCoordGerm m (k + 1) 0) ^ j) +
          (fiberCoordGerm m (k + 1) 0) ^ N * pbE (r N) := by
      rw [hφ_exp, ← hsum_reindex]
      have hterm (j : ℕ) :
          pbTail (c j - ∑ α' ∈ multiIndexSimplex k (N - j),
              basePullback m k (b j α') * fiberMonomial m k α') *
              (fiberCoordGerm m (k + 1) 0) ^ j =
            pbTail (c j) * (fiberCoordGerm m (k + 1) 0) ^ j -
              ∑ α' ∈ multiIndexSimplex k (N - j),
                basePullback m (k + 1) (b j α') * fiberMonomial m (k + 1) (Fin.cons j α') := by
        rw [map_sub, sub_mul, map_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun α' _ ↦ ?_
        rw [map_mul, hpbTail_base, hpbTail_mon, mul_assoc]
        congr 1
        rw [fiberMonomial, Fin.prod_univ_succ, mul_comm]
        simp
      simp_rw [hterm, Finset.sum_sub_distrib]
      ring
    rw [hdiff_eq]
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.sum_mem _ fun j hj ↦ ?_
      have hjlt : j < N := Finset.mem_range.1 hj
      have hpow_eq : (N - j) + j = N := Nat.sub_add_cancel (le_of_lt hjlt)
      have hmem1 :
          pbTail (c j - ∑ α' ∈ multiIndexSimplex k (N - j),
              basePullback m k (b j α') * fiberMonomial m k α') ∈
            (fiberIdeal m (k + 1)) ^ (N - j) :=
        hpbTail_pow (N - j) (hb j (N - j))
      have hmem2 : (fiberCoordGerm m (k + 1) 0) ^ j ∈ (fiberIdeal m (k + 1)) ^ j :=
        Ideal.pow_mem_pow (fiberCoordGerm_mem_fiberIdeal m (k + 1) 0) j
      have hmul := Ideal.mul_mem_mul hmem1 hmem2
      rwa [← pow_add, hpow_eq] at hmul
    · exact Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (fiberCoordGerm_mem_fiberIdeal m (k + 1) 0) N)

end ParametricTaylor

/-! ### Section 5: Ray-Test Polynomial Coefficient Uniqueness and DvD Factorization -/

section DvDFactorization

/-- Pullback of a germ in `Fin k → ℝ` at `0` along `t ↦ t • v` sends `(maximalIdeal)^N`
into the ideal generated by `t ^ N` in `TauCeti.analyticGerms ℝ (0 : ℝ)`. -/
private lemma mem_maximalIdeal_pow_ray_divisible {k N : ℕ} (v : Fin k → ℝ)
    {φ : TauCeti.analyticGerms ℝ (0 : Fin k → ℝ)}
    (hφ : φ ∈ (IsLocalRing.maximalIdeal (TauCeti.analyticGerms ℝ (0 : Fin k → ℝ))) ^ N) :
    ∃ (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0),
      TauCeti.analyticGerms.pullback (fun t : ℝ ↦ t • v)
        (analyticAt_id.smul analyticAt_const) (zero_smul ℝ v) φ =
        TauCeti.analyticGerms.ofAnalyticAt (fun t : ℝ ↦ t ^ N * g t)
          ((analyticAt_id.pow N).mul hg) := by
  let ray : ℝ → Fin k → ℝ := fun t ↦ t • v
  have hray : AnalyticAt ℝ ray 0 := analyticAt_id.smul analyticAt_const
  let pb : TauCeti.analyticGerms ℝ (0 : Fin k → ℝ) →+*
      TauCeti.analyticGerms ℝ (0 : ℝ) :=
    TauCeti.analyticGerms.pullback ray hray (zero_smul ℝ v)
  have hle :
      Ideal.map pb (IsLocalRing.maximalIdeal (TauCeti.analyticGerms ℝ (0 : Fin k → ℝ))) ≤
        Ideal.span {TauCeti.analyticGerms.ofAnalyticAt (id : ℝ → ℝ) analyticAt_id} := by
    rw [Ideal.map_le_iff_le_comap]
    intro ψ hψ
    rw [Ideal.mem_comap]
    have hval : TauCeti.analyticGerms.eval (0 : ℝ) (pb ψ) = 0 := by
      rw [TauCeti.analyticGerms.eval_pullback]
      exact TauCeti.analyticGerms.mem_maximalIdeal_iff.1 hψ
    obtain ⟨f, hf, hpb⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt (pb ψ)
    rw [← hpb] at hval ⊢
    simp only [TauCeti.analyticGerms.eval_ofAnalyticAt] at hval
    obtain ⟨G, hG, -, hsub⟩ := hf.exists_analyticAt_eventually_sub_eq
    have hg : AnalyticAt ℝ (fun t : ℝ ↦ G t 1) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).analyticAt (G 0)).comp hG
    have heq :
        TauCeti.analyticGerms.ofAnalyticAt f hf =
          TauCeti.analyticGerms.ofAnalyticAt (id : ℝ → ℝ) analyticAt_id *
            TauCeti.analyticGerms.ofAnalyticAt (fun t : ℝ ↦ G t 1) hg := by
      rw [← TauCeti.analyticGerms.ofAnalyticAt_mul]
      apply TauCeti.analyticGerms.ofAnalyticAt_congr
      filter_upwards [hsub] with t ht
      rw [hval, sub_zero, sub_zero] at ht
      rw [ht]
      have hGt : G t t = t * G t 1 := by
        conv_lhs => arg 2; rw [show t = t • (1 : ℝ) by simp]
        rw [map_smul, smul_eq_mul]
      exact hGt
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hmem :
      pb φ ∈ Ideal.span
        {TauCeti.analyticGerms.ofAnalyticAt (id : ℝ → ℝ) analyticAt_id} ^ N := by
    have h1 : pb φ ∈ Ideal.map pb
        ((IsLocalRing.maximalIdeal (TauCeti.analyticGerms ℝ (0 : Fin k → ℝ))) ^ N) :=
      Ideal.mem_map_of_mem pb hφ
    rw [Ideal.map_pow] at h1
    exact Ideal.pow_right_mono hle N h1
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  obtain ⟨g, hg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
  refine ⟨g, hg, ?_⟩
  rw [hψ, ofAnalyticAt_pow, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
  exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)

/-- If a 1-variable polynomial `∑ d < N, c d * t ^ d` agrees near `0` with `t ^ N * g t` for a
function `g` continuous at `0`, then every coefficient `c d` (`d < N`) vanishes. -/
private lemma poly_coeffs_zero_of_eventually_pow_mul {N : ℕ} {c : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ContinuousAt g 0)
    (heq : ∀ᶠ t : ℝ in 𝓝 0, ∑ d ∈ Finset.range N, c d * t ^ d = t ^ N * g t) :
    ∀ d < N, c d = 0 := by
  intro d hd
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have hprev : ∀ j < d, c j = 0 := fun j hj ↦ ih j hj (lt_trans hj hd)
    let tail (t : ℝ) : ℝ :=
      c d + ∑ j ∈ (Finset.range N).filter (fun j ↦ d < j), c j * t ^ (j - d)
    have hdiv : ∀ᶠ t : ℝ in 𝓝[≠] 0, tail t = t ^ (N - d) * g t := by
      have hnhds :
          ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑ j ∈ Finset.range N, c j * t ^ j = t ^ N * g t :=
        heq.filter_mono nhdsWithin_le_nhds
      filter_upwards [hnhds, self_mem_nhdsWithin] with t ht ht0
      have ht0' : t ≠ 0 := ht0
      have hpow0 : t ^ d ≠ 0 := pow_ne_zero d ht0'
      have hsplit : ∑ j ∈ Finset.range N, c j * t ^ j = t ^ d * tail t := by
        dsimp only [tail]
        rw [mul_add, Finset.mul_sum]
        have hsum_eq :
            ∑ j ∈ Finset.range N, c j * t ^ j =
              ∑ j ∈ (Finset.range N).filter (fun j ↦ d ≤ j), c j * t ^ j := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
          have hlt : j < d := Nat.lt_of_not_ge (by simpa [hj] using hnot)
          rw [hprev j hlt, zero_mul]
        rw [hsum_eq]
        have hpart :
            (Finset.range N).filter (fun j ↦ d ≤ j) =
              insert d ((Finset.range N).filter (fun j ↦ d < j)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          omega
        have hd_not : d ∉ (Finset.range N).filter (fun j ↦ d < j) := by simp
        rw [hpart, Finset.sum_insert hd_not, mul_comm (t ^ d) (c d)]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hdj : d ≤ j := le_of_lt (Finset.mem_filter.1 hj).2
        rw [← mul_assoc, mul_comm (t ^ d) (c j), mul_assoc, ← pow_add,
          Nat.add_sub_of_le hdj]
      have hrhs : t ^ N * g t = t ^ d * (t ^ (N - d) * g t) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hd)]
      rw [hsplit, hrhs] at ht
      exact mul_left_cancel₀ hpow0 ht
    have hlimL : Tendsto tail (𝓝[≠] 0) (𝓝 (c d)) := by
      have hcont : ContinuousAt tail 0 := by
        unfold tail
        fun_prop
      have h0 : tail 0 = c d := by
        dsimp only [tail]
        have hsum0 :
            ∑ j ∈ (Finset.range N).filter (fun j ↦ d < j), c j * (0 : ℝ) ^ (j - d) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hpos : j - d ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_filter.1 hj).2
          simp [zero_pow hpos]
        rw [hsum0, add_zero]
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlimR : Tendsto (fun t : ℝ ↦ t ^ (N - d) * g t) (𝓝[≠] 0) (𝓝 0) := by
      have hpos : N - d ≠ 0 := Nat.sub_ne_zero_of_lt hd
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (N - d) * g t) 0 :=
        (continuousAt_id.pow (N - d)).mul hg
      have h0 : (0 : ℝ) ^ (N - d) * g 0 = 0 := by simp [zero_pow hpos]
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlimR' : Tendsto tail (𝓝[≠] 0) (𝓝 0) :=
      hlimR.congr' (hdiv.mono fun t ht ↦ ht.symm)
    exact tendsto_nhds_unique hlimL hlimR'

/-- Uniqueness of polynomial coefficients modulo `(maximalIdeal)^N`: if a real polynomial of total
degree `< N` on `Fin k → ℝ` represents a germ in `(maximalIdeal O_k)^N`, then all of its
coefficients vanish. -/
private lemma poly_coeffs_zero_of_mem_maximalIdeal_pow {k N : ℕ} (c : (Fin k → ℕ) → ℝ)
    (hmem :
      TauCeti.analyticGerms.ofAnalyticAt
          (fun y : Fin k → ℝ ↦
            ∑ α ∈ multiIndexSimplex k N, c α * ∏ j : Fin k, (y j) ^ (α j))
          (Finset.analyticAt_fun_sum _ fun α _ ↦
            analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ ↦
              ((ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin k ↦ ℝ) j).analyticAt 0).pow (α j))) ∈
        (IsLocalRing.maximalIdeal (TauCeti.analyticGerms ℝ (0 : Fin k → ℝ))) ^ N) :
    ∀ α ∈ multiIndexSimplex k N, c α = 0 := by
  classical
  have hhom (d : ℕ) (hd : d < N) (v : Fin k → ℝ) :
      ∑ α ∈ (multiIndexSimplex k N).filter (fun α ↦ ∑ j : Fin k, α j = d),
          c α * ∏ j : Fin k, (v j) ^ (α j) = 0 := by
    obtain ⟨g, hg, hray⟩ := mem_maximalIdeal_pow_ray_divisible v hmem
    rw [TauCeti.analyticGerms.pullback_ofAnalyticAt,
      TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff] at hray
    refine poly_coeffs_zero_of_eventually_pow_mul
      (c := fun e ↦
        ∑ α ∈ (multiIndexSimplex k N).filter (fun α ↦ ∑ j : Fin k, α j = e),
          c α * ∏ j : Fin k, (v j) ^ (α j))
      hg.continuousAt ?_ d hd
    filter_upwards [hray] with t ht
    rw [← ht]
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    have hmon (α : Fin k → ℕ) :
        ∏ j : Fin k, (t * v j) ^ (α j) =
          (∏ j : Fin k, (v j) ^ (α j)) * t ^ (∑ j : Fin k, α j) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    simp_rw [hmon, ← mul_assoc]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := multiIndexSimplex k N) (t := Finset.range N)
      (g := fun α : Fin k → ℕ ↦ ∑ j : Fin k, α j)
      (fun α hα ↦ Finset.mem_range.2 (mem_multiIndexSimplex.1 hα))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [(Finset.mem_filter.1 hα).2]
  intro α hα
  set d := ∑ j : Fin k, α j
  have hd : d < N := mem_multiIndexSimplex.1 hα
  let S := (multiIndexSimplex k N).filter (fun β ↦ ∑ j : Fin k, β j = d)
  let Q : MvPolynomial (Fin k) ℝ :=
    ∑ β ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (c β)
  have hQ0 : Q = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero, map_sum]
    have hev :
        ∑ β ∈ S, MvPolynomial.eval v
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (c β)) =
          ∑ β ∈ S, c β * ∏ j : Fin k, (v j) ^ (β j) := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rfl
    rw [hev]
    exact hhom d hd v
  have hcoeff :=
    congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.equivFunOnFinite.symm α)) hQ0
  rw [map_zero, map_sum] at hcoeff
  have hαS : α ∈ S := Finset.mem_filter.2 ⟨hα, rfl⟩
  have hpick :
      ∑ β ∈ S, MvPolynomial.coeffAddMonoidHom (Finsupp.equivFunOnFinite.symm α)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (c β)) = c α := by
    rw [Finset.sum_eq_single α]
    · simp [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial]
    · intro β _ hβα
      simp [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial, hβα.symm]
    · intro h; exact (h hαS).elim
  rwa [hpick] at hcoeff

/-- Characterization of elements in `Ideal.span (Set.range g) * I` for a finite family `g`. -/
private lemma mem_span_range_mul_iff {R : Type*} [CommRing R] {s : ℕ} (g : Fin s → R)
    (I : Ideal R) {x : R} :
    x ∈ Ideal.span (Set.range g) * I ↔
      ∃ r : Fin s → R, (∀ l, r l ∈ I) ∧ x = ∑ l : Fin s, g l * r l := by
  classical
  constructor
  · intro hx
    let K : Ideal R :=
      { carrier := {y | ∃ r : Fin s → R, (∀ l, r l ∈ I) ∧ y = ∑ l : Fin s, g l * r l}
        zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ I.zero_mem, by simp⟩
        add_mem' := by
          rintro a b ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
          refine ⟨fun l ↦ r₁ l + r₂ l, fun l ↦ I.add_mem (hr₁ l) (hr₂ l), ?_⟩
          simp [mul_add, Finset.sum_add_distrib]
        smul_mem' := by
          rintro c a ⟨r, hr, rfl⟩
          refine ⟨fun l ↦ c * r l, fun l ↦ I.mul_mem_left c (hr l), ?_⟩
          rw [smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring }
    have hle : Ideal.span (Set.range g) * I ≤ K := by
      rw [Ideal.mul_le]
      intro a ha b hb
      have hspan : ∀ y ∈ Ideal.span (Set.range g), y * b ∈ K := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨l, rfl⟩
          refine ⟨Pi.single l b, fun i ↦ ?_, ?_⟩
          · by_cases hi : i = l
            · subst hi; simpa using hb
            · simp [Pi.single_eq_of_ne hi, I.zero_mem]
          · rw [Finset.sum_eq_single l]
            · simp
            · intro i _ hil; simp [Pi.single_eq_of_ne hil]
            · intro h; exact (h (Finset.mem_univ l)).elim
        | zero => simp [K.zero_mem]
        | add u v _ _ ihu ihv =>
          rw [add_mul]
          exact K.add_mem ihu ihv
        | smul c u _ ihu =>
          rw [smul_eq_mul, mul_assoc]
          exact K.mul_mem_left c ihu
      exact hspan a ha
    exact hle hx
  · rintro ⟨r, hr, rfl⟩
    refine Ideal.sum_mem _ fun l _ ↦ ?_
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨l, rfl⟩) (hr l)

/-- Multivariable Denef–van den Dries factorization at the origin `(0, 0)`. -/
private lemma exists_dvd_factorization_zero {m k : ℕ}
    {f : (Fin m → ℝ) × (Fin k → ℝ) → ℝ} (hf : AnalyticAt ℝ f (0, 0)) :
    ∃ (s : ℕ) (a : Fin s → (Fin m → ℝ) → ℝ)
      (u : Fin s → (Fin m → ℝ) × (Fin k → ℝ) → ℝ),
      (∀ l, AnalyticAt ℝ (a l) 0) ∧
      (∀ l, AnalyticAt ℝ (u l) (0, 0)) ∧
      (∀ᶠ p in 𝓝 ((0 : Fin m → ℝ), (0 : Fin k → ℝ)),
        f p = ∑ l : Fin s, a l p.1 * u l p) ∧
      (∀ (l₀ : Fin s) (z : Fin s → ℝ), z l₀ = 1 →
        ¬ (fun y ↦ ∑ l : Fin s, z l * u l (0, y)) =ᶠ[𝓝 (0 : Fin k → ℝ)] 0) := by
  classical
  let φ : TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) :=
    TauCeti.analyticGerms.ofAnalyticAt f hf
  obtain ⟨a, ha⟩ := exists_fiber_taylor m k φ
  let J : Ideal (TauCeti.analyticGerms ℝ (0 : Fin m → ℝ)) := Ideal.span (Set.range a)
  -- Since `O_m` is Noetherian, `J` is generated by `a '' B` for a finite set `B` of multi-indices.
  have hJfg : J.FG := IsNoetherian.noetherian J
  obtain ⟨T, hTJ⟩ := hJfg
  have hTmem : ∀ t : T, ∃ F : Finset (Fin k → ℕ),
      (t : TauCeti.analyticGerms ℝ (0 : Fin m → ℝ)) ∈
        Ideal.span (a '' (F : Set (Fin k → ℕ))) := by
    intro t
    have htJ :
        (t : TauCeti.analyticGerms ℝ (0 : Fin m → ℝ)) ∈ Ideal.span (Set.range a) := by
      change (t : TauCeti.analyticGerms ℝ (0 : Fin m → ℝ)) ∈ J
      rw [← hTJ]
      exact Ideal.subset_span t.property
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 htJ
    refine ⟨c.support, ?_⟩
    rw [← hc, Finsupp.sum]
    refine Ideal.sum_mem _ fun α hα ↦ ?_
    rw [smul_eq_mul]
    exact Ideal.mul_mem_left _ (c α) (Ideal.subset_span ⟨α, hα, rfl⟩)
  choose F hF using hTmem
  let B : Finset (Fin k → ℕ) := Finset.univ.biUnion F
  have hJB : J = Ideal.span (a '' (B : Set (Fin k → ℕ))) := by
    apply le_antisymm
    · rw [← hTJ, Ideal.span_le]
      intro t ht
      have hsub : a '' (F ⟨t, ht⟩ : Set (Fin k → ℕ)) ⊆ a '' (B : Set (Fin k → ℕ)) :=
        Set.image_mono fun α hα ↦ Finset.mem_biUnion.2 ⟨⟨t, ht⟩, Finset.mem_univ _, hα⟩
      exact Ideal.span_mono hsub (hF ⟨t, ht⟩)
    · exact Ideal.span_mono (Set.image_subset_range a _)
  -- Enumerate `B` injectively by `β : Fin s → (Fin k → ℕ)`.
  let s : ℕ := B.card
  let eB : Fin s ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let β : Fin s → (Fin k → ℕ) := fun l ↦ (eB l).val
  have hβ_inj : Function.Injective β := fun l₁ l₂ h ↦ eB.injective (Subtype.ext h)
  have hβ_range : Set.range β = (B : Set (Fin k → ℕ)) := by
    ext α
    constructor
    · rintro ⟨l, rfl⟩; exact (eB l).property
    · intro hα; exact ⟨eB.symm ⟨α, hα⟩, by simp [β]⟩
  have hJspan : J = Ideal.span (Set.range fun l : Fin s ↦ a (β l)) := by
    rw [hJB, ← hβ_range, ← Set.range_comp']
  -- Let `D₀` be the maximum total degree of multi-indices in `B`.
  let D₀ : ℕ := Finset.univ.sup fun l : Fin s ↦ ∑ j : Fin k, β l j
  have hβ_le (l : Fin s) : ∑ j : Fin k, β l j ≤ D₀ :=
    Finset.le_sup (f := fun l : Fin s ↦ ∑ j : Fin k, β l j) (Finset.mem_univ l)
  -- Apply Krull's intersection theorem to show the remainder beyond degree `D₀` lies in `K`.
  let Jtilde : Ideal (TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ))) :=
    J.map (basePullback m k)
  let K : Ideal (TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ))) :=
    Jtilde * (fiberIdeal m k) ^ (D₀ + 1)
  let R : TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) :=
    φ - ∑ α ∈ multiIndexSimplex k (D₀ + 1), basePullback m k (a α) * fiberMonomial m k α
  have hR_mem_K : R ∈ K := by
    have hmk_zero : Ideal.Quotient.mk K R = 0 := by
      have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
        (R := TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)))
        (M := TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) ⧸ K)
        (I := IsLocalRing.maximalIdeal
          (TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ))))
        (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      let R₀ := TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ))
      have hmem_inf :
          Ideal.Quotient.mk K R ∈
            (⨅ N : ℕ,
              (IsLocalRing.maximalIdeal R₀) ^ N • (⊤ : Submodule R₀ (R₀ ⧸ K))) := by
        rw [Submodule.mem_iInf]
        intro N
        let M : ℕ := max N (D₀ + 1)
        have hsub_simp : multiIndexSimplex k (D₀ + 1) ⊆ multiIndexSimplex k M := by
          intro α hα
          rw [mem_multiIndexSimplex] at hα ⊢
          exact lt_of_lt_of_le hα (le_max_right N (D₀ + 1))
        let tailSum :=
          ∑ α ∈ multiIndexSimplex k M \ multiIndexSimplex k (D₀ + 1),
            basePullback m k (a α) * fiberMonomial m k α
        let remM :=
          φ - ∑ α ∈ multiIndexSimplex k M, basePullback m k (a α) * fiberMonomial m k α
        have hR_split : R = tailSum + remM := by
          have hsum_part :
              ∑ α ∈ multiIndexSimplex k M, basePullback m k (a α) * fiberMonomial m k α =
                (∑ α ∈ multiIndexSimplex k (D₀ + 1),
                  basePullback m k (a α) * fiberMonomial m k α) + tailSum := by
            rw [← Finset.sum_sdiff hsub_simp, add_comm]
          dsimp only [R, remM]
          rw [hsum_part]
          ring
        have htail_K : tailSum ∈ K := by
          refine Ideal.sum_mem _ fun α hα ↦ ?_
          have hnot : ¬ ∑ j : Fin k, α j < D₀ + 1 := by
            simpa [mem_multiIndexSimplex] using (Finset.mem_sdiff.1 hα).2
          have hge : D₀ + 1 ≤ ∑ j : Fin k, α j := Nat.le_of_not_lt hnot
          have haJ : basePullback m k (a α) ∈ Jtilde :=
            Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨α, rfl⟩)
          have hmon : fiberMonomial m k α ∈ (fiberIdeal m k) ^ (D₀ + 1) :=
            Ideal.pow_le_pow_right hge (fiberMonomial_mem_fiberIdeal_pow m k α)
          exact Ideal.mul_mem_mul haJ hmon
        have hrem_max :
            remM ∈ (IsLocalRing.maximalIdeal
              (TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)))) ^ N := by
          have h1 : remM ∈ (fiberIdeal m k) ^ M := ha M
          have h2 : remM ∈ (fiberIdeal m k) ^ N :=
            Ideal.pow_le_pow_right (le_max_left N (D₀ + 1)) h1
          exact Ideal.pow_right_mono (fiberIdeal_le_maximalIdeal m k) N h2
        have hmk_eq : Ideal.Quotient.mk K R = remM • (1 : _ ⧸ K) := by
          rw [hR_split, map_add, Ideal.Quotient.eq_zero_iff_mem.2 htail_K, zero_add]
          change Ideal.Quotient.mk K remM = Ideal.Quotient.mk K (remM * 1)
          rw [mul_one]
        rw [hmk_eq]
        exact Submodule.smul_mem_smul hrem_max Submodule.mem_top
      rw [hbot] at hmem_inf
      exact hmem_inf
    exact Ideal.Quotient.eq_zero_iff_mem.1 hmk_zero
  -- Express `R ∈ K` as `∑ l, a (β l) * r l` with `r l ∈ fiberIdeal m k ^ (D₀ + 1)`.
  have hJtilde_span :
      Jtilde = Ideal.span (Set.range fun l : Fin s ↦ basePullback m k (a (β l))) := by
    rw [show Jtilde = J.map (basePullback m k) from rfl, hJspan, Ideal.map_span,
      ← Set.range_comp']
  rw [show K = Jtilde * (fiberIdeal m k) ^ (D₀ + 1) from rfl, hJtilde_span,
    mem_span_range_mul_iff] at hR_mem_K
  obtain ⟨r, hr_mem, hR_eq⟩ := hR_mem_K
  -- Express each remaining `a α` (`α ∈ multiIndexSimplex k (D₀ + 1) \ B`) using `a (β l)`.
  have hrem_coeffs :
      ∀ α : Fin k → ℕ, ∃ c : Fin s → TauCeti.analyticGerms ℝ (0 : Fin m → ℝ),
        a α = ∑ l : Fin s, a (β l) * c l := by
    intro α
    have hmemJ : a α ∈ Ideal.span (Set.range fun l : Fin s ↦ a (β l)) := by
      rw [← hJspan]
      exact Ideal.subset_span ⟨α, rfl⟩
    obtain ⟨f0, hf0⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmemJ
    refine ⟨fun l ↦ f0 l, ?_⟩
    rw [← hf0, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  choose c hc using hrem_coeffs
  -- Assemble the factor germs `u_germ l`.
  let S_rest : Finset (Fin k → ℕ) := multiIndexSimplex k (D₀ + 1) \ B
  let u_germ : Fin s → TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) :=
    fun l ↦
      fiberMonomial m k (β l) +
        (∑ α ∈ S_rest, basePullback m k (c α l) * fiberMonomial m k α) + r l
  have hB_sub : B ⊆ multiIndexSimplex k (D₀ + 1) := by
    intro α hα
    rw [mem_multiIndexSimplex]
    have hα_range : α ∈ Set.range β := by rw [hβ_range]; exact hα
    obtain ⟨l, rfl⟩ := hα_range
    exact Nat.lt_succ_of_le (hβ_le l)
  have hφ_decomp : φ = ∑ l : Fin s, basePullback m k (a (β l)) * u_germ l := by
    have h1 :
        ∑ α ∈ multiIndexSimplex k (D₀ + 1), basePullback m k (a α) * fiberMonomial m k α =
          (∑ α ∈ B, basePullback m k (a α) * fiberMonomial m k α) +
            ∑ α ∈ S_rest, basePullback m k (a α) * fiberMonomial m k α := by
      rw [← Finset.sum_sdiff hB_sub, add_comm]
    have h2 :
        ∑ α ∈ B, basePullback m k (a α) * fiberMonomial m k α =
          ∑ l : Fin s, basePullback m k (a (β l)) * fiberMonomial m k (β l) := by
      symm
      refine Finset.sum_bij (fun l _ ↦ β l) (fun l _ ↦ (eB l).property)
        (fun l₁ _ l₂ _ h ↦ hβ_inj h)
        (fun α hα ↦ ⟨eB.symm ⟨α, hα⟩, Finset.mem_univ _, by simp [β]⟩)
        (fun _ _ ↦ rfl)
    have h3 :
        ∑ α ∈ S_rest, basePullback m k (a α) * fiberMonomial m k α =
          ∑ l : Fin s, basePullback m k (a (β l)) *
            ∑ α ∈ S_rest, basePullback m k (c α l) * fiberMonomial m k α := by
      have hexp :
          ∑ α ∈ S_rest, basePullback m k (a α) * fiberMonomial m k α =
            ∑ α ∈ S_rest, ∑ l : Fin s,
              basePullback m k (a (β l)) * (basePullback m k (c α l) * fiberMonomial m k α) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hc α, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul, mul_assoc]
      rw [hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.mul_sum]
    have hφ_eq : φ = (∑ α ∈ multiIndexSimplex k (D₀ + 1),
        basePullback m k (a α) * fiberMonomial m k α) + R := by
      dsimp only [R]; ring
    rw [hφ_eq, h1, h2, h3, hR_eq]
    simp only [u_germ, mul_add, Finset.sum_add_distrib]
  -- Extract analytic representatives for `a (β l)` and `u_germ l`.
  choose af haf ha_eq using fun l : Fin s ↦ TauCeti.analyticGerms.exists_ofAnalyticAt (a (β l))
  choose uf huf hu_eq using fun l : Fin s ↦ TauCeti.analyticGerms.exists_ofAnalyticAt (u_germ l)
  refine ⟨s, af, uf, haf, huf, ?_, ?_⟩
  · -- Verify local factorization equality `f p = ∑ l, af l p.1 * uf l p`.
    have hterm_an (l : Fin s) :
        AnalyticAt ℝ (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ af l p.1 * uf l p) (0, 0) :=
      ((haf l).comp_of_eq analyticAt_fst rfl).mul (huf l)
    have hsum_germ :
        φ = TauCeti.analyticGerms.ofAnalyticAt
          (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ ∑ l : Fin s, af l p.1 * uf l p)
          (Finset.analyticAt_fun_sum Finset.univ fun l _ ↦ hterm_an l) := by
      rw [hφ_decomp]
      have hterm_eq (l : Fin s) :
          basePullback m k (a (β l)) * u_germ l =
            TauCeti.analyticGerms.ofAnalyticAt
              (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ af l p.1 * uf l p) (hterm_an l) := by
        rw [← ha_eq l, ← hu_eq l, basePullback, TauCeti.analyticGerms.pullback_ofAnalyticAt,
          ← TauCeti.analyticGerms.ofAnalyticAt_mul]
        exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
      simp_rw [hterm_eq]
      exact ofAnalyticAt_finset_sum Finset.univ _ hterm_an
    exact TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.1 hsum_germ
  · -- Verify nonvanishing of `y ↦ ∑ l, z l * uf l (0, y)` whenever `z l₀ = 1`.
    intro l₀ z hz0 hzero
    let sliceMap : (Fin k → ℝ) → (Fin m → ℝ) × (Fin k → ℝ) := fun y ↦ (0, y)
    have hslice_an : AnalyticAt ℝ sliceMap 0 := analyticAt_const.prod analyticAt_id
    let pbSlice :
        TauCeti.analyticGerms ℝ ((0 : Fin m → ℝ), (0 : Fin k → ℝ)) →+*
          TauCeti.analyticGerms ℝ (0 : Fin k → ℝ) :=
      TauCeti.analyticGerms.pullback sliceMap hslice_an rfl
    have hpbSlice_const (ψ : TauCeti.analyticGerms ℝ (0 : Fin m → ℝ)) :
        pbSlice (basePullback m k ψ) =
          TauCeti.analyticGerms.ofAnalyticAt
            (fun _ : Fin k → ℝ ↦ TauCeti.analyticGerms.eval 0 ψ)
            analyticAt_const := by
      obtain ⟨g, hg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
      simp only [pbSlice, basePullback, TauCeti.analyticGerms.pullback_ofAnalyticAt,
        TauCeti.analyticGerms.eval_ofAnalyticAt]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
    have hpbSlice_ideal :
        Ideal.map pbSlice (fiberIdeal m k) ≤
          IsLocalRing.maximalIdeal (TauCeti.analyticGerms ℝ (0 : Fin k → ℝ)) := by
      rw [fiberIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, TauCeti.analyticGerms.mem_maximalIdeal_iff,
        TauCeti.analyticGerms.eval_pullback, fiberCoordGerm,
        TauCeti.analyticGerms.eval_ofAnalyticAt]
      rfl
    have hpbSlice_pow {ψ} (hψ : ψ ∈ (fiberIdeal m k) ^ (D₀ + 1)) :
        pbSlice ψ ∈ (IsLocalRing.maximalIdeal (TauCeti.analyticGerms ℝ (0 : Fin k → ℝ))) ^
          (D₀ + 1) := by
      have h1 : pbSlice ψ ∈ Ideal.map pbSlice ((fiberIdeal m k) ^ (D₀ + 1)) :=
        Ideal.mem_map_of_mem pbSlice hψ
      rw [Ideal.map_pow] at h1
      exact Ideal.pow_right_mono hpbSlice_ideal (D₀ + 1) h1
    -- Define the real polynomial coefficients of degree ≤ D₀ in `∑ l, z l * u_germ l (0, y)`.
    let coeff : (Fin k → ℕ) → ℝ := fun α ↦
      if h : α ∈ B then z (eB.symm ⟨α, h⟩)
      else if α ∈ S_rest then ∑ l : Fin s, z l * TauCeti.analyticGerms.eval 0 (c α l)
      else 0
    have hproj (j : Fin k) : AnalyticAt ℝ (fun y : Fin k → ℝ ↦ y j) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).analyticAt 0
    have hP_an : AnalyticAt ℝ
        (fun y : Fin k → ℝ ↦
          ∑ α ∈ multiIndexSimplex k (D₀ + 1), coeff α * ∏ j : Fin k, (y j) ^ (α j)) 0 :=
      Finset.analyticAt_fun_sum _ fun α _ ↦
        analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ ↦ (hproj j).pow (α j))
    let P_germ : TauCeti.analyticGerms ℝ (0 : Fin k → ℝ) :=
      TauCeti.analyticGerms.ofAnalyticAt _ hP_an
    let zGerm : Fin s → TauCeti.analyticGerms ℝ (0 : Fin k → ℝ) := fun l ↦
      TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ z l) analyticAt_const
    -- Compare `∑ l, zGerm l * pbSlice (u_germ l)` with `P_germ + ∑ l, zGerm l * pbSlice (r l)`.
    have hslice_zero : ∑ l : Fin s, zGerm l * pbSlice (u_germ l) = 0 := by
      have hterm_an (l : Fin s) : AnalyticAt ℝ (fun y : Fin k → ℝ ↦ z l * uf l (0, y)) 0 :=
        analyticAt_const.mul ((huf l).comp_of_eq hslice_an rfl)
      have hterm_eq (l : Fin s) :
          zGerm l * pbSlice (u_germ l) =
            TauCeti.analyticGerms.ofAnalyticAt (fun y : Fin k → ℝ ↦ z l * uf l (0, y))
              (hterm_an l) := by
        dsimp only [zGerm, pbSlice]
        rw [← hu_eq l, TauCeti.analyticGerms.pullback_ofAnalyticAt,
          ← TauCeti.analyticGerms.ofAnalyticAt_mul]
        exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
      simp_rw [hterm_eq]
      rw [ofAnalyticAt_finset_sum, ← TauCeti.analyticGerms.ofAnalyticAt_zero]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr hzero
    have hmon_slice (α : Fin k → ℕ) :
        pbSlice (fiberMonomial m k α) =
          TauCeti.analyticGerms.ofAnalyticAt
            (fun y : Fin k → ℝ ↦ ∏ j : Fin k, (y j) ^ (α j))
            (Finset.analyticAt_fun_prod _ fun j _ ↦ (hproj j).pow (α j)) := by
      have hcoord (j : Fin k) :
          pbSlice (fiberCoordGerm m k j) ^ (α j) =
            TauCeti.analyticGerms.ofAnalyticAt (fun y : Fin k → ℝ ↦ (y j) ^ (α j))
              ((hproj j).pow (α j)) := by
        dsimp only [pbSlice]
        rw [fiberCoordGerm, TauCeti.analyticGerms.pullback_ofAnalyticAt, ofAnalyticAt_pow]
        exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
      simp only [fiberMonomial, map_prod, map_pow, hcoord]
      rw [ofAnalyticAt_finset_prod]
    have hP_eq :
        ∑ l : Fin s, zGerm l * pbSlice (u_germ l) =
          P_germ + ∑ l : Fin s, zGerm l * pbSlice (r l) := by
      have hterm (l : Fin s) :
          zGerm l * pbSlice (u_germ l) =
            (zGerm l * pbSlice (fiberMonomial m k (β l)) +
              ∑ α ∈ S_rest, (zGerm l * pbSlice (basePullback m k (c α l))) *
                pbSlice (fiberMonomial m k α)) +
            zGerm l * pbSlice (r l) := by
        simp only [u_germ, map_add, map_sum, map_mul, mul_add, Finset.mul_sum, mul_assoc]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      -- Match the polynomial part with `P_germ`.
      have hB_part :
          ∑ l : Fin s, zGerm l * pbSlice (fiberMonomial m k (β l)) =
            ∑ α ∈ B,
              TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ coeff α) analyticAt_const *
                pbSlice (fiberMonomial m k α) := by
        refine Finset.sum_bij (fun l _ ↦ β l) (fun l _ ↦ (eB l).property)
          (fun l₁ _ l₂ _ h ↦ hβ_inj h)
          (fun α hα ↦ ⟨eB.symm ⟨α, hα⟩, Finset.mem_univ _, by simp [β]⟩)
          fun l _ ↦ ?_
        have hmemB : β l ∈ B := (eB l).property
        have hcoeff_eq : coeff (β l) = z l := by
          simp only [coeff, hmemB, ↓reduceDIte]
          have hsub : (⟨β l, hmemB⟩ : B) = eB l := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
        simp [zGerm, hcoeff_eq]
      have hRest_part :
          ∑ l : Fin s, ∑ α ∈ S_rest,
              (zGerm l * pbSlice (basePullback m k (c α l))) * pbSlice (fiberMonomial m k α) =
            ∑ α ∈ S_rest,
              TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ coeff α) analyticAt_const *
                pbSlice (fiberMonomial m k α) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [← Finset.sum_mul]
        congr 1
        have hnotB : α ∉ B := (Finset.mem_sdiff.1 hα).2
        have hcoeff_eq :
            coeff α = ∑ l : Fin s, z l * TauCeti.analyticGerms.eval 0 (c α l) := by
          simp [coeff, hnotB, hα]
        rw [hcoeff_eq]
        have hmul_eq (l : Fin s) :
            zGerm l * pbSlice (basePullback m k (c α l)) =
              TauCeti.analyticGerms.ofAnalyticAt
                (fun _ : Fin k → ℝ ↦ z l * TauCeti.analyticGerms.eval 0 (c α l))
                analyticAt_const := by
          rw [hpbSlice_const, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
          exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
        simp_rw [hmul_eq]
        rw [ofAnalyticAt_finset_sum]
      rw [hB_part, hRest_part, add_comm, Finset.sum_sdiff hB_sub]
      have hterm_an (α : Fin k → ℕ) :
          AnalyticAt ℝ (fun y : Fin k → ℝ ↦ coeff α * ∏ j : Fin k, (y j) ^ (α j)) 0 :=
        analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ ↦ (hproj j).pow (α j))
      have hterm_eq (α : Fin k → ℕ) :
          TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ coeff α) analyticAt_const *
              pbSlice (fiberMonomial m k α) =
            TauCeti.analyticGerms.ofAnalyticAt
              (fun y : Fin k → ℝ ↦ coeff α * ∏ j : Fin k, (y j) ^ (α j))
              (hterm_an α) := by
        rw [hmon_slice, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
        exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
      simp_rw [hterm_eq]
      rw [ofAnalyticAt_finset_sum]
    have hP_mem :
        P_germ ∈ (IsLocalRing.maximalIdeal (TauCeti.analyticGerms ℝ (0 : Fin k → ℝ))) ^
          (D₀ + 1) := by
      have hP_neg : P_germ = -(∑ l : Fin s, zGerm l * pbSlice (r l)) := by
        rw [hP_eq] at hslice_zero
        exact eq_neg_of_add_eq_zero_left hslice_zero
      rw [hP_neg]
      refine Submodule.neg_mem _ (Ideal.sum_mem _ fun l _ ↦ ?_)
      exact Ideal.mul_mem_left _ (zGerm l) (hpbSlice_pow (hr_mem l))
    have hzero_coeff := poly_coeffs_zero_of_mem_maximalIdeal_pow coeff hP_mem
      (β l₀) (hB_sub (eB l₀).property)
    have hcoeff_l0 : coeff (β l₀) = z l₀ := by
      have hmemB : β l₀ ∈ B := (eB l₀).property
      simp only [coeff, hmemB, ↓reduceDIte]
      have hsub : (⟨β l₀, hmemB⟩ : B) = eB l₀ := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    rw [hcoeff_l0, hz0] at hzero_coeff
    exact one_ne_zero hzero_coeff

/-- **Multivariable Denef–van den Dries Factorization Theorem**: every function
`f : (Fin m → ℝ) × (Fin k → ℝ) → ℝ` analytic at `(x₀, y₀)` admits a local
factorization `f (x, y) = ∑ l : Fin s, a l x * u l (x, y)` where each `a l` is
analytic at `x₀`, each `u l` is analytic at `(x₀, y₀)`, and for every `l₀ : Fin s`
and `z : Fin s → ℝ` with `z l₀ = 1`, the fiber slice
`y ↦ ∑ l, z l * u l (x₀, y)` does not vanish identically near `y₀`. -/
theorem exists_dvd_factorization {m k : ℕ} {x₀ : Fin m → ℝ} {y₀ : Fin k → ℝ}
    {f : (Fin m → ℝ) × (Fin k → ℝ) → ℝ} (hf : AnalyticAt ℝ f (x₀, y₀)) :
    ∃ (s : ℕ) (a : Fin s → (Fin m → ℝ) → ℝ)
      (u : Fin s → (Fin m → ℝ) × (Fin k → ℝ) → ℝ),
      (∀ l, AnalyticAt ℝ (a l) x₀) ∧
      (∀ l, AnalyticAt ℝ (u l) (x₀, y₀)) ∧
      (∀ᶠ p in 𝓝 (x₀, y₀), f p = ∑ l : Fin s, a l p.1 * u l p) ∧
      (∀ (l₀ : Fin s) (z : Fin s → ℝ), z l₀ = 1 →
        ¬ (fun y ↦ ∑ l : Fin s, z l * u l (x₀, y)) =ᶠ[𝓝 y₀] 0) := by
  let shift : (Fin m → ℝ) × (Fin k → ℝ) → (Fin m → ℝ) × (Fin k → ℝ) :=
    fun p ↦ (x₀ + p.1, y₀ + p.2)
  have hshift : AnalyticAt ℝ shift (0, 0) :=
    (analyticAt_const.add analyticAt_fst).prod (analyticAt_const.add analyticAt_snd)
  have hshift0 : shift (0, 0) = (x₀, y₀) := by simp [shift]
  have hf0 : AnalyticAt ℝ (f ∘ shift) (0, 0) := hf.comp_of_eq hshift hshift0
  obtain ⟨s, a₀, u₀, ha₀, hu₀, hfac₀, hnonvan₀⟩ := exists_dvd_factorization_zero hf0
  let a : Fin s → (Fin m → ℝ) → ℝ := fun l x ↦ a₀ l (x - x₀)
  let u : Fin s → (Fin m → ℝ) × (Fin k → ℝ) → ℝ :=
    fun l p ↦ u₀ l (p.1 - x₀, p.2 - y₀)
  refine ⟨s, a, u, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (ha₀ l).comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self x₀)
  · intro l
    exact (hu₀ l).comp_of_eq
      ((analyticAt_fst.sub analyticAt_const).prod (analyticAt_snd.sub analyticAt_const))
      (Prod.ext (sub_self x₀) (sub_self y₀))
  · have hT : Tendsto (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ (p.1 - x₀, p.2 - y₀))
        (𝓝 (x₀, y₀)) (𝓝 (0, 0)) := by
      have hc :
          Continuous (fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ (p.1 - x₀, p.2 - y₀)) := by
        fun_prop
      simpa [sub_self] using hc.tendsto (x₀, y₀)
    filter_upwards [hT.eventually hfac₀] with p hp
    simpa [shift, a, u] using hp
  · intro l₀ z hz0 hzero
    apply hnonvan₀ l₀ z hz0
    have hT : Tendsto (fun y : Fin k → ℝ ↦ y₀ + y) (𝓝 0) (𝓝 y₀) := by
      have hc : Continuous (fun y : Fin k → ℝ ↦ y₀ + y) := by fun_prop
      simpa using hc.tendsto 0
    filter_upwards [hT.eventually hzero] with y hy
    simpa [u, sub_self, add_sub_cancel_left] using hy

end DvDFactorization

end Real
