/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import TauCeti.Analysis.Analytic.Complexification.Germ
public import TauCeti.Analysis.Analytic.Inverse
public import TauCeti.Analysis.Analytic.Uniqueness
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Germ
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian

/-!
# Noetherianity of Real-Analytic Germs and Regular-Locus Extraction

This module proves:
1. `isNoetherianRing_analyticGerms_complex` and `isNoetherianRing_analyticGerms_real`:
   rings of complex and real analytic germs at any point of a finite-dimensional normed space
   are Noetherian.
2. `vanishingIdealOn` and `exists_fin_generators_vanishingIdealOn`: finite generation of the
   vanishing ideal of `{G = 0} ∩ W` in `TauCeti.analyticGerms ℝ 0`.
3. `exists_regular_submanifold_of_vanishingIdealOn`: any finite generating set of
   `vanishingIdealOn G W` cuts out an embedded real-analytic graph submanifold inside
   `{G = 0} ∩ W ∩ ball 0 r` whose tangent space equals the joint kernel of the generator
   differentials.
-/

public section

open Filter Metric Set Topology
open scoped Matrix Manifold

namespace Complex

/-! ### Section 4: Noetherianity of Real-Analytic Germs -/

/-- Ring equivalence identifying `TauCeti.analyticGerms ℂ a` with the holomorphic stalk at `a`. -/
private noncomputable def stalkEquivAnalyticGerms (n : ℕ) (a : Fin n → ℂ) :
    ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk a) ≃+*
      TauCeti.analyticGerms ℂ a :=
  RingEquiv.ofBijective
    ({ toFun := fun s ↦ ⟨TauCeti.holomorphicStructureSheaf.toFilterGerm
          𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) a (𝓝 a) le_rfl s, by
        obtain ⟨φ, hφ, hs⟩ :=
          TauCeti.holomorphicStructureSheaf.exists_analyticAt_toFilterGerm_eq a s
        exact TauCeti.mem_analyticGerms_iff.mpr ⟨φ, hφ, (hs _ le_rfl).symm⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun s t ↦ Subtype.ext (map_mul _ s t)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun s t ↦ Subtype.ext (map_add _ s t) } :
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk a) →+*
        TauCeti.analyticGerms ℂ a)
    ⟨fun s t h ↦ TauCeti.holomorphicStructureSheaf.toFilterGerm_nhds_injective a
        (congrArg Subtype.val h),
     fun φ ↦ by
       obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
       obtain ⟨s, hs⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq_of_analyticAt hf
       refine ⟨s, Subtype.ext ?_⟩
       rw [TauCeti.analyticGerms.coe_ofAnalyticAt]
       exact hs _ le_rfl⟩

/-- Complex analytic germs at a point of `Fin n → ℂ` form a Noetherian ring. -/
theorem isNoetherianRing_analyticGerms_complex (n : ℕ) (a : Fin n → ℂ) :
    IsNoetherianRing (TauCeti.analyticGerms ℂ a) :=
  isNoetherianRing_of_ringEquiv _ (stalkEquivAnalyticGerms n a)

/-- Real-part retraction `TauCeti.analyticGerms ℂ (ofReal a) →+ TauCeti.analyticGerms ℝ a`,
restricting a holomorphic germ to real points and taking the real part. -/
private noncomputable def rePartGerm {n : ℕ} (a : Fin n → ℝ) :
    TauCeti.analyticGerms ℂ (fun i ↦ (a i : ℂ)) →+ TauCeti.analyticGerms ℝ a where
  toFun ψ :=
    ⟨Germ.map Complex.re (TauCeti.analyticGerms.realRestriction a ψ), by
      obtain ⟨F, hF, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
      let u : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
        ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
      have hre : AnalyticAt ℝ (fun x : Fin n → ℝ ↦ (F (fun i ↦ (x i : ℂ))).re) a :=
        (Complex.reCLM.analyticAt _).comp
          ((hF.restrictScalars (𝕜 := ℝ)).compContinuousLinearMap (u := u))
      exact TauCeti.mem_analyticGerms_iff.mpr ⟨_, hre, by
        rw [TauCeti.analyticGerms.realRestriction_ofAnalyticAt, Germ.map_coe]; rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    change Germ.map Complex.re (TauCeti.analyticGerms.realRestriction a 0) = 0
    rw [map_zero, ← Germ.coe_zero, Germ.map_coe]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ Complex.zero_re)
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext
    obtain ⟨F₁, hF₁, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ₁
    obtain ⟨F₂, hF₂, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ₂
    change Germ.map Complex.re (TauCeti.analyticGerms.realRestriction a
      (TauCeti.analyticGerms.ofAnalyticAt F₁ hF₁ + TauCeti.analyticGerms.ofAnalyticAt F₂ hF₂)) =
      Germ.map Complex.re (TauCeti.analyticGerms.realRestriction a
        (TauCeti.analyticGerms.ofAnalyticAt F₁ hF₁)) +
      Germ.map Complex.re (TauCeti.analyticGerms.realRestriction a
        (TauCeti.analyticGerms.ofAnalyticAt F₂ hF₂))
    rw [← TauCeti.analyticGerms.ofAnalyticAt_add,
      TauCeti.analyticGerms.realRestriction_ofAnalyticAt,
      TauCeti.analyticGerms.realRestriction_ofAnalyticAt,
      TauCeti.analyticGerms.realRestriction_ofAnalyticAt,
      Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
    exact Germ.coe_eq.2 (.of_forall fun _ ↦ Complex.add_re _ _)

private theorem rePartGerm_complexify {n : ℕ} (a : Fin n → ℝ)
    (φ : TauCeti.analyticGerms ℝ a) :
    rePartGerm a (TauCeti.analyticGerms.complexify a φ) = φ := by
  apply Subtype.ext
  obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
  change Germ.map Complex.re (TauCeti.analyticGerms.realRestriction a
    (TauCeti.analyticGerms.complexify a (TauCeti.analyticGerms.ofAnalyticAt f hf))) = _
  rw [TauCeti.analyticGerms.realRestriction_complexify, TauCeti.analyticGerms.coe_ofAnalyticAt,
    Germ.map_coe, Germ.map_coe]
  exact Germ.coe_eq.2 (.of_forall fun x ↦ Complex.ofReal_re (f x))

private theorem rePartGerm_mul_complexify {n : ℕ} (a : Fin n → ℝ)
    (ψ : TauCeti.analyticGerms ℂ (fun i ↦ (a i : ℂ))) (φ : TauCeti.analyticGerms ℝ a) :
    rePartGerm a (ψ * TauCeti.analyticGerms.complexify a φ) = rePartGerm a ψ * φ := by
  apply Subtype.ext
  obtain ⟨F, hF, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
  obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
  rw [Subring.coe_mul, TauCeti.analyticGerms.coe_ofAnalyticAt]
  change Germ.map Complex.re (TauCeti.analyticGerms.realRestriction a
    (TauCeti.analyticGerms.ofAnalyticAt F hF *
      TauCeti.analyticGerms.complexify a (TauCeti.analyticGerms.ofAnalyticAt f hf))) =
    Germ.map Complex.re (TauCeti.analyticGerms.realRestriction a
      (TauCeti.analyticGerms.ofAnalyticAt F hF)) * (f : Germ (𝓝 a) ℝ)
  rw [map_mul, TauCeti.analyticGerms.realRestriction_ofAnalyticAt,
    TauCeti.analyticGerms.realRestriction_complexify, TauCeti.analyticGerms.coe_ofAnalyticAt,
    Germ.map_coe, ← Germ.coe_mul, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]
  exact Germ.coe_eq.2 (.of_forall fun x ↦ by simp)

/-- Real-analytic germs at any point of a finite-dimensional real normed space form a
Noetherian ring. -/
theorem isNoetherianRing_analyticGerms_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : E) :
    IsNoetherianRing (TauCeti.analyticGerms ℝ a) := by
  let n := Module.finrank ℝ E
  let e : (Fin n → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let a' : Fin n → ℝ := e.symm a
  have hpi : IsNoetherianRing (TauCeti.analyticGerms ℝ a') := by
    have : IsNoetherianRing (TauCeti.analyticGerms ℂ (fun i ↦ (a' i : ℂ))) :=
      isNoetherianRing_analyticGerms_complex n (fun i ↦ (a' i : ℂ))
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    let ι := TauCeti.analyticGerms.complexify a'
    have hfg : (Ideal.map ι I).FG := IsNoetherian.noetherian (Ideal.map ι I)
    obtain ⟨S, hS⟩ := hfg
    -- Express each `s ∈ S` as a finite linear combination of elements of `ι '' I`.
    have hex : ∀ s ∈ S, ∃ T : Finset (TauCeti.analyticGerms ℝ a'),
        (↑T : Set (TauCeti.analyticGerms ℝ a')) ⊆ (I : Set (TauCeti.analyticGerms ℝ a')) ∧
          s ∈ Ideal.map ι (Ideal.span (T : Set (TauCeti.analyticGerms ℝ a'))) := by
      intro s hs
      have hsI : s ∈ Ideal.map ι I := hS ▸ Ideal.subset_span hs
      rw [Ideal.map, Ideal.span, Finsupp.mem_span_image_iff_linearCombination] at hsI
      obtain ⟨l, hl, rfl⟩ := hsI
      refine ⟨l.support, fun g hg ↦ hl (Finset.mem_coe.mp hg), ?_⟩
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun u hu ↦ ?_
      change l u * ι u ∈ Ideal.map ι (Ideal.span (l.support : Set _))
      exact Ideal.mul_mem_left _ (l u)
        (Ideal.mem_map_of_mem ι (Ideal.subset_span (Finset.mem_coe.mpr hu)))
    classical
    choose T hT_sub hT_mem using fun s : S ↦ hex s.val s.property
    let U : Finset (TauCeti.analyticGerms ℝ a') := Finset.univ.biUnion T
    have hU_sub : (↑U : Set (TauCeti.analyticGerms ℝ a')) ⊆
        (I : Set (TauCeti.analyticGerms ℝ a')) := by
      intro g hg
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hg) with ⟨s, -, hgs⟩
      exact hT_sub s (Finset.mem_coe.mpr hgs)
    refine ⟨U, le_antisymm (Ideal.span_le.mpr hU_sub) fun g hg ↦ ?_⟩
    have hιg : ι g ∈ Ideal.map ι (Ideal.span (U : Set _)) := by
      have h1 : ι g ∈ Ideal.map ι I := Ideal.mem_map_of_mem ι hg
      rw [← hS] at h1
      refine Ideal.span_le.mpr (fun s hs ↦ ?_) h1
      exact Ideal.map_mono
        (Ideal.span_mono fun x hx ↦
          Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨s, hs⟩, Finset.mem_univ _,
            Finset.mem_coe.mp hx⟩))
        (hT_mem ⟨s, hs⟩)
    -- Retract via `rePartGerm a'`.
    have hre' : ∀ x ∈ Ideal.map ι (Ideal.span (U : Set _)),
        rePartGerm a' x ∈ Ideal.span (U : Set _) := by
      intro x hx
      rw [Ideal.map, Ideal.span, Finsupp.mem_span_image_iff_linearCombination] at hx
      obtain ⟨l, hl, rfl⟩ := hx
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun u hu ↦ ?_
      have huK : u ∈ Ideal.span (U : Set _) := hl (Finset.mem_coe.mpr hu)
      change rePartGerm a' (l u * ι u) ∈ Ideal.span (U : Set _)
      rw [rePartGerm_mul_complexify]
      exact Ideal.mul_mem_left _ _ huK
    have := hre' (ι g) hιg
    rwa [rePartGerm_complexify] at this
  let eqv := TauCeti.analyticGerms.equivOfInverse (a := a') (b := a)
    e e.symm (e.toContinuousLinearMap.analyticAt a') (e.symm.toContinuousLinearMap.analyticAt a)
    (e.apply_symm_apply a)
    (.of_forall fun x ↦ e.symm_apply_apply x)
    (.of_forall fun x ↦ e.apply_symm_apply x)
  exact isNoetherianRing_of_ringEquiv _ eqv.symm

/-- The ideal in `TauCeti.analyticGerms ℝ 0` of real-analytic germs vanishing near `0` on
`{x | G x = 0} ∩ W`. -/
noncomputable def vanishingIdealOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → ℝ) (W : Set E) : Ideal (TauCeti.analyticGerms ℝ (0 : E)) where
  carrier := {φ | ∃ (f : E → ℝ) (hf : AnalyticAt ℝ f 0),
    TauCeti.analyticGerms.ofAnalyticAt f hf = φ ∧
    ∀ᶠ x in 𝓝 (0 : E), G x = 0 → x ∈ W → f x = 0}
  zero_mem' := ⟨0, analyticAt_const, TauCeti.analyticGerms.ofAnalyticAt_zero,
    .of_forall fun _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl, hfv⟩ ⟨g, hg, rfl, hgv⟩
    refine ⟨f + g, hf.add hg, TauCeti.analyticGerms.ofAnalyticAt_add f g hf hg, ?_⟩
    filter_upwards [hfv, hgv] with x hx1 hx2 hG hW
    simp [hx1 hG hW, hx2 hG hW]
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl, hfv⟩
    obtain ⟨a, ha, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt c
    refine ⟨a * f, ha.mul hf, TauCeti.analyticGerms.ofAnalyticAt_mul a f ha hf, ?_⟩
    filter_upwards [hfv] with x hx hG hW
    simp [hx hG hW]

/-- Every germ in `vanishingIdealOn G W` has all of its analytic representatives vanishing
eventually on `{G = 0} ∩ W`. -/
theorem mem_vanishingIdealOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {W : Set E} {f : E → ℝ} (hf : AnalyticAt ℝ f 0) :
    TauCeti.analyticGerms.ofAnalyticAt f hf ∈ vanishingIdealOn G W ↔
      ∀ᶠ x in 𝓝 (0 : E), G x = 0 → x ∈ W → f x = 0 := by
  constructor
  · rintro ⟨g, hg, hEq, hgv⟩
    have hfg : g =ᶠ[𝓝 0] f := TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.mp hEq
    filter_upwards [hfg, hgv] with x hx1 hx2 hG hW
    rw [← hx1]; exact hx2 hG hW
  · intro hfv
    exact ⟨f, hf, rfl, hfv⟩

/-- Finite generation of `vanishingIdealOn G W`: there exist finitely many real-analytic
generators `F : Fin s → E → ℝ` near `0`. -/
theorem exists_fin_generators_vanishingIdealOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : E → ℝ) (W : Set E) :
    ∃ (s : ℕ) (F : Fin s → E → ℝ) (hF : ∀ ℓ, AnalyticAt ℝ (F ℓ) 0),
      Ideal.span (Set.range fun ℓ ↦ TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ)) =
        vanishingIdealOn G W := by
  have : IsNoetherianRing (TauCeti.analyticGerms ℝ (0 : E)) :=
    isNoetherianRing_analyticGerms_real (0 : E)
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (vanishingIdealOn G W)
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  choose F hF hFeq using fun ℓ : Fin S.card ↦ TauCeti.analyticGerms.exists_ofAnalyticAt (e ℓ).val
  refine ⟨S.card, F, hF, ?_⟩
  rw [← hS]
  congr 1
  ext φ
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨ℓ, rfl⟩
    rw [hFeq ℓ]; exact (e ℓ).property
  · intro hφ
    refine ⟨e.symm ⟨φ, hφ⟩, ?_⟩
    rw [hFeq]; simp

/-! ### Section 5: Regular-Locus Extraction via Bordered Jacobians and Analytic ODE Uniqueness -/

/-- Uniqueness for 1D linear homogeneous analytic ODEs `w_ℓ' = ∑ B_{ℓ,ℓ'} w_{ℓ'}` with
`w_ℓ(0) = 0`, proved via `analyticOrderAt_deriv_add_one`. -/
private theorem analyticAt_eq_zero_of_linear_ode {s : ℕ} {w : Fin s → ℝ → ℝ}
    {B : Fin s → Fin s → ℝ → ℝ}
    (hw : ∀ ℓ, AnalyticAt ℝ (w ℓ) 0) (hw0 : ∀ ℓ, w ℓ 0 = 0)
    (hB : ∀ ℓ ℓ', AnalyticAt ℝ (B ℓ ℓ') 0)
    (hode : ∀ ℓ, deriv (w ℓ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ ∑ ℓ' : Fin s, B ℓ ℓ' t * w ℓ' t) :
    ∀ ℓ, w ℓ =ᶠ[𝓝 (0 : ℝ)] 0 := by
  by_contra hnot
  push Not at hnot
  have hne_set : (Finset.univ.filter fun ℓ : Fin s ↦ analyticOrderAt (w ℓ) 0 ≠ ⊤).Nonempty := by
    obtain ⟨ℓ, hℓ⟩ := hnot
    refine ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, ?_⟩⟩
    rwa [Ne, analyticOrderAt_eq_top]
  obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_min⟩ :=
    Finset.exists_min_image _ (fun ℓ ↦ analyticOrderAt (w ℓ) 0) hne_set
  have hℓ₀_ne_top : analyticOrderAt (w ℓ₀) 0 ≠ ⊤ := (Finset.mem_filter.mp hℓ₀_mem).2
  -- Every `ℓ'` satisfies `analyticOrderAt (w ℓ₀) 0 ≤ analyticOrderAt (w ℓ') 0`.
  have hall_le : ∀ ℓ' : Fin s, analyticOrderAt (w ℓ₀) 0 ≤ analyticOrderAt (w ℓ') 0 := fun ℓ' ↦ by
    by_cases ht : analyticOrderAt (w ℓ') 0 = ⊤
    · rw [ht]; exact le_top
    · exact hℓ₀_min ℓ' (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ', ht⟩)
  -- Compute LHS order: `analyticOrderAt (deriv (w ℓ₀)) 0 + 1 = analyticOrderAt (w ℓ₀) 0`.
  have hlhs : analyticOrderAt (deriv (w ℓ₀)) 0 + 1 = analyticOrderAt (w ℓ₀) 0 := by
    have h1 := (hw ℓ₀).analyticOrderAt_deriv_add_one
    simpa [hw0 ℓ₀] using h1
  -- Compute RHS order: `analyticOrderAt (w ℓ₀) 0 ≤ analyticOrderAt (deriv (w ℓ₀)) 0`.
  have hrhs : analyticOrderAt (w ℓ₀) 0 ≤ analyticOrderAt (deriv (w ℓ₀)) 0 := by
    rw [analyticOrderAt_congr (hode ℓ₀)]
    have hsum_le : ∀ S : Finset (Fin s),
        analyticOrderAt (w ℓ₀) 0 ≤ analyticOrderAt (fun t ↦ ∑ ℓ' ∈ S, B ℓ₀ ℓ' t * w ℓ' t) 0 := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        have h0 : (fun t : ℝ ↦ ∑ ℓ' ∈ (∅ : Finset (Fin s)), B ℓ₀ ℓ' t * w ℓ' t) =
            (0 : ℝ → ℝ) := by
          funext _; simp
        rw [h0, analyticOrderAt_zero]
        exact le_top
      | @insert a T ha ih =>
        have heq : (fun t ↦ ∑ ℓ' ∈ insert a T, B ℓ₀ ℓ' t * w ℓ' t) =
            (B ℓ₀ a * w a) + (fun t ↦ ∑ ℓ' ∈ T, B ℓ₀ ℓ' t * w ℓ' t) := by
          funext t; simp [Finset.sum_insert ha]
        rw [heq]
        refine le_trans (le_min ?_ ih) le_analyticOrderAt_add
        rw [analyticOrderAt_mul (hB ℓ₀ a) (hw a)]
        exact (hall_le a).trans le_add_self
    exact hsum_le Finset.univ
  -- Contradiction: `m + 1 ≤ m` with `m ≠ ⊤`.
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hℓ₀_ne_top
  rw [← hm] at hlhs hrhs
  have h1 : (m : ℕ∞) + 1 ≤ (m : ℕ∞) := by
    calc (m : ℕ∞) + 1 ≤ analyticOrderAt (deriv (w ℓ₀)) 0 + 1 := add_le_add hrhs le_rfl
      _ = (m : ℕ∞) := hlhs
  have h2 : m + 1 ≤ m := by exact_mod_cast h1
  omega

/-- For a matrix `M : Matrix (Fin s) (Fin n) ℝ` and `k : ℕ`, `hasRankAtMost M k` holds when
every `(k + 1) × (k + 1)` minor of `M` vanishes (equivalently `M.rank ≤ k`). -/
private def hasSubmatrixDetNeZero {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℝ) (k : ℕ) : Prop :=
  ∃ (row : Fin k ↪ Fin s) (col : Fin k ↪ Fin n), (M.submatrix row col).det ≠ 0

/-- If `v : Fin n → ℝ` is a linear combination of the rows of `M` and every `(k + 1) × (k + 1)`
minor of `M` vanishes, then any `(k + 1) × (k + 1)` matrix formed by bordering `k` rows of `M`
with `v` has determinant `0`. -/
private theorem det_bordered_eq_zero_of_row_comb {s n k : ℕ}
    {M : Matrix (Fin s) (Fin n) ℝ}
    (hmax : ¬ hasSubmatrixDetNeZero M (k + 1))
    (row : Fin k ↪ Fin s) (col : Fin k ↪ Fin n) (j : Fin n)
    (a : Fin s → ℝ) :
    (Matrix.of fun (p q : Fin (k + 1)) ↦
      let c : Fin n := if hq : q.val < k then col ⟨q.val, hq⟩ else j
      if hp : p.val < k then M (row ⟨p.val, hp⟩) c else ∑ ℓ : Fin s, a ℓ * M ℓ c).det = 0 := by
  -- Expand determinant linearly in the last row `Fin.last k`.
  let rowFun : (Fin (k + 1) → ℝ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun r ↦
    Matrix.of fun p q ↦
      let c : Fin n := if hq : q.val < k then col ⟨q.val, hq⟩ else j
      if hp : p.val < k then M (row ⟨p.val, hp⟩) c else r q
  let baseMat : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun p q ↦
      let c : Fin n := if hq : q.val < k then col ⟨q.val, hq⟩ else j
      if hp : p.val < k then M (row ⟨p.val, hp⟩) c else 0
  have hrow_eq : ∀ r, rowFun r = baseMat.updateRow (Fin.last k) r := by
    intro r; ext p q
    by_cases hp : p = Fin.last k
    · subst hp; simp [rowFun, baseMat]
    · have hlt : p.val < k :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) (fun h ↦ hp (Fin.ext h))
      simp [rowFun, baseMat, hp, hlt]
  let rowVec : Fin s → Fin (k + 1) → ℝ := fun ℓ q ↦
    M ℓ (if hq : q.val < k then col ⟨q.val, hq⟩ else j)
  have hlast : (fun q : Fin (k + 1) ↦
      ∑ ℓ : Fin s, a ℓ * M ℓ (if hq : q.val < k then col ⟨q.val, hq⟩ else j)) =
      ∑ ℓ : Fin s, a ℓ • rowVec ℓ := by
    ext q; simp [rowVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  -- Each single-row bordered determinant vanishes.
  have hsingle : ∀ ℓ : Fin s, (rowFun (rowVec ℓ)).det = 0 := by
    intro ℓ
    by_cases hℓ : ∃ a₀ : Fin k, row a₀ = ℓ
    · obtain ⟨a₀, ha₀⟩ := hℓ
      refine Matrix.det_zero_of_row_eq (i := a₀.castSucc) (j := Fin.last k)
        (Fin.castSucc_lt_last a₀).ne ?_
      ext q; simp [rowFun, rowVec, a₀.isLt, ha₀]
    · by_cases hj : ∃ b₀ : Fin k, col b₀ = j
      · obtain ⟨b₀, hb₀⟩ := hj
        refine Matrix.det_zero_of_column_eq (i := b₀.castSucc) (j := Fin.last k)
          (Fin.castSucc_lt_last b₀).ne ?_
        intro p
        by_cases hp : p.val < k <;> simp [rowFun, rowVec, hp, b₀.isLt, hb₀]
      · push Not at hℓ hj
        let row' : Fin (k + 1) ↪ Fin s :=
          ⟨fun p ↦ if hp : p.val < k then row ⟨p.val, hp⟩ else ℓ, fun p₁ p₂ heq ↦ by
            by_cases h1 : p₁.val < k <;> by_cases h2 : p₂.val < k
            · simp only [h1, h2, ↓reduceDIte] at heq
              have := row.injective heq
              exact Fin.ext (by simpa using congrArg Fin.val this)
            · simp only [h1, h2, ↓reduceDIte] at heq; exact (hℓ _ heq).elim
            · simp only [h1, h2, ↓reduceDIte] at heq; exact (hℓ _ heq.symm).elim
            · exact Fin.ext (by omega)⟩
        let col' : Fin (k + 1) ↪ Fin n :=
          ⟨fun q ↦ if hq : q.val < k then col ⟨q.val, hq⟩ else j, fun q₁ q₂ heq ↦ by
            by_cases h1 : q₁.val < k <;> by_cases h2 : q₂.val < k
            · simp only [h1, h2, ↓reduceDIte] at heq
              have := col.injective heq
              exact Fin.ext (by simpa using congrArg Fin.val this)
            · simp only [h1, h2, ↓reduceDIte] at heq; exact (hj _ heq).elim
            · simp only [h1, h2, ↓reduceDIte] at heq; exact (hj _ heq.symm).elim
            · exact Fin.ext (by omega)⟩
        have hmat : rowFun (rowVec ℓ) = M.submatrix row' col' := by
          ext p q
          change (if hp : p.val < k then M (row ⟨p.val, hp⟩) _ else M ℓ _) =
            M (if hp : p.val < k then row ⟨p.val, hp⟩ else ℓ)
              (if hq : q.val < k then col ⟨q.val, hq⟩ else j)
          by_cases hp : p.val < k <;> by_cases hq : q.val < k <;> simp [hp, hq]
        rw [hmat]
        by_contra hne
        exact hmax ⟨row', col', hne⟩
  -- Induct over `S : Finset (Fin s)` for multilinearity in the last row.
  have hsum : ∀ S : Finset (Fin s),
      (baseMat.updateRow (Fin.last k) (∑ ℓ ∈ S, a ℓ • rowVec ℓ)).det = 0 := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last k) fun q ↦ by simp
    | @insert ℓ T hℓ ih =>
      rw [Finset.sum_insert hℓ, Matrix.det_updateRow_add, ih, add_zero,
        Matrix.det_updateRow_smul, ← hrow_eq, hsingle ℓ, mul_zero]
  change (rowFun _).det = 0
  rw [hlast, hrow_eq]
  exact hsum Finset.univ

/-- Bordered-determinant elimination identity: if `v : Fin k → ℝ` eliminates column `j` against
the `col`-columns on the `k` selected rows `row`, then the `(k + 1) × (k + 1)` bordered
determinant factors as `(M₀.submatrix row col).det * (M₀ ℓ j + ∑ b, M₀ ℓ (col b) * v b)`. -/
private theorem bDet_eq_det_mul_partial {s n k : ℕ} (M₀ : Matrix (Fin s) (Fin n) ℝ)
    (row : Fin k ↪ Fin s) (col : Fin k ↪ Fin n) (j : Fin n) (ℓ : Fin s) (v : Fin k → ℝ)
    (hrow : ∀ a : Fin k, M₀ (row a) j + ∑ b : Fin k, M₀ (row a) (col b) * v b = 0) :
    (Matrix.of fun (p q : Fin (k + 1)) ↦
      let c : Fin n := if hq : q.val < k then col ⟨q.val, hq⟩ else j
      if hp : p.val < k then M₀ (row ⟨p.val, hp⟩) c else M₀ ℓ c).det =
      (M₀.submatrix row col).det * (M₀ ℓ j + ∑ b : Fin k, M₀ ℓ (col b) * v b) := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun p q ↦
      let c : Fin n := if hq : q.val < k then col ⟨q.val, hq⟩ else j
      if hp : p.val < k then M₀ (row ⟨p.val, hp⟩) c else M₀ ℓ c
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun p q ↦
      if p = q then 1 else if hp : p.val < k then if q = Fin.last k then v ⟨p.val, hp⟩ else 0 else 0
  have hU_tri : U.BlockTriangular id := by
    intro p q hlt
    have hne : p ≠ q := ne_of_gt hlt
    have hq_not_last : q ≠ Fin.last k := fun hq ↦ by
      rw [hq] at hlt; exact not_lt_of_ge (Fin.le_last p) hlt
    by_cases hp : p.val < k <;> simp [U, hne, hp, hq_not_last]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    exact Finset.prod_eq_one fun p _ ↦ by simp [U]
  have hMU_det : M.det = (M * U).det := by rw [Matrix.det_mul, hU_det, mul_one]
  let eFin : Fin (k + 1) ≃ Fin k ⊕ Unit :=
    { toFun := fun p ↦ if hp : p.val < k then Sum.inl ⟨p.val, hp⟩ else Sum.inr ()
      invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last k)
      left_inv := fun p ↦ by
        by_cases hp : p.val < k
        · simp [hp]
        · have hpv : p.val = k := by have := p.isLt; omega
          simp only [hp, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by simp [hpv])
      right_inv := fun x ↦ by
        rcases x with a | ⟨⟩
        · simp [a.isLt]
        · simp }
  have hMU_reidx : (M * U).det = ((M * U).submatrix eFin.symm eFin.symm).det :=
    (Matrix.det_reindex_self eFin (M * U)).symm
  have hblock : (M * U).submatrix eFin.symm eFin.symm =
      Matrix.fromBlocks
        (M₀.submatrix row col)
        (0 : Matrix (Fin k) Unit ℝ)
        (Matrix.of fun (_ : Unit) (b : Fin k) ↦ M₀ ℓ (col b))
        (Matrix.of fun (_ _ : Unit) ↦ M₀ ℓ j + ∑ b : Fin k, M₀ ℓ (col b) * v b) := by
    ext x y
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.fromBlocks_apply₁₁, eFin,
        Equiv.coe_fn_symm_mk, Sum.elim_inl]
      rw [Finset.sum_eq_single b.castSucc]
      · simp [M, U, a.isLt, b.isLt]
      · intro r _ hr
        have hb_not_last : b.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last b).ne
        by_cases hrlt : r.val < k <;> simp [U, hr, hrlt, hb_not_last]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, eFin, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
      rw [Fin.sum_univ_castSucc]
      have h1 : ∀ b : Fin k, M a.castSucc b.castSucc * U b.castSucc (Fin.last k) =
          M₀ (row a) (col b) * v b := fun b ↦ by
        simp [M, U, a.isLt, b.isLt, (Fin.castSucc_lt_last b).ne]
      have h2 : M a.castSucc (Fin.last k) * U (Fin.last k) (Fin.last k) = M₀ (row a) j := by
        simp [M, U, a.isLt]
      simp_rw [h1, h2]
      rw [add_comm]
      exact hrow a
    · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.of_apply, eFin, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_eq_single b.castSucc]
      · simp [M, U, b.isLt]
      · intro r _ hr
        have hb_not_last : b.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last b).ne
        by_cases hrlt : r.val < k <;> simp [U, hr, hrlt, hb_not_last]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, eFin, Equiv.coe_fn_symm_mk, Sum.elim_inr]
      rw [Fin.sum_univ_castSucc]
      have h1 : ∀ b : Fin k, M (Fin.last k) b.castSucc * U b.castSucc (Fin.last k) =
          M₀ ℓ (col b) * v b := fun b ↦ by
        simp [M, U, b.isLt, (Fin.castSucc_lt_last b).ne]
      have h2 : M (Fin.last k) (Fin.last k) * U (Fin.last k) (Fin.last k) = M₀ ℓ j := by
        simp [M, U]
      simp_rw [h1, h2]
      rw [add_comm]
  change M.det = _
  rw [hMU_det, hMU_reidx, hblock, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun (_ _ : Unit) ↦ M₀ ℓ j + ∑ b : Fin k, M₀ ℓ (col b) * v b)]
  rfl

/-- Any real-analytic function at `0` vanishing near `0` on `{G = 0} ∩ W` is an analytic
combination of generators `F` of `vanishingIdealOn G W`. -/
private theorem exists_fcomb_of_mem_vanishingIdealOn {n s : ℕ}
    {G : (Fin n → ℝ) → ℝ} {W : Set (Fin n → ℝ)}
    {F : Fin s → (Fin n → ℝ) → ℝ} (hF : ∀ ℓ, AnalyticAt ℝ (F ℓ) 0)
    (hgen : Ideal.span (Set.range fun ℓ ↦ TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ)) =
      vanishingIdealOn G W)
    {h : (Fin n → ℝ) → ℝ} (hh : AnalyticAt ℝ h 0)
    (hvan : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), G x = 0 → x ∈ W → h x = 0) :
    ∃ (a : Fin s → (Fin n → ℝ) → ℝ), (∀ ℓ, AnalyticAt ℝ (a ℓ) 0) ∧
      h =ᶠ[𝓝 (0 : Fin n → ℝ)] fun x ↦ ∑ ℓ : Fin s, a ℓ x * F ℓ x := by
  have hmem : TauCeti.analyticGerms.ofAnalyticAt h hh ∈
      Ideal.span (Set.range fun ℓ ↦ TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ)) := by
    rw [hgen]; exact (mem_vanishingIdealOn_iff hh).mpr hvan
  rw [Ideal.span, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, hc⟩ := hmem
  choose a ha ha_eq using fun ℓ : Fin s ↦ TauCeti.analyticGerms.exists_ofAnalyticAt (c ℓ)
  refine ⟨a, ha, ?_⟩
  have hgerm : TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ ∑ ℓ : Fin s, a ℓ x * F ℓ x)
      (Finset.analyticAt_fun_sum _ fun ℓ _ ↦ (ha ℓ).mul (hF ℓ)) =
      TauCeti.analyticGerms.ofAnalyticAt h hh := by
    rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    apply Subtype.ext
    simp only [TauCeti.analyticGerms.coe_ofAnalyticAt]
    have hsum_germ : ((∑ ℓ : Fin s, c ℓ • TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ) :
        TauCeti.analyticGerms ℝ (0 : Fin n → ℝ)) : Germ (𝓝 (0 : Fin n → ℝ)) ℝ) =
        ∑ ℓ : Fin s, ((c ℓ • TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ) :
          TauCeti.analyticGerms ℝ (0 : Fin n → ℝ)) : Germ (𝓝 (0 : Fin n → ℝ)) ℝ) :=
      map_sum (TauCeti.analyticGerms ℝ (0 : Fin n → ℝ)).subtype _ _
    rw [hsum_germ]
    have hterm : ∀ ℓ : Fin s,
        ((c ℓ • TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ) :
          TauCeti.analyticGerms ℝ (0 : Fin n → ℝ)) : Germ (𝓝 (0 : Fin n → ℝ)) ℝ) =
        ((fun x ↦ a ℓ x * F ℓ x) : Germ (𝓝 (0 : Fin n → ℝ)) ℝ) := fun ℓ ↦ by
      rw [smul_eq_mul, ← ha_eq ℓ, ← TauCeti.analyticGerms.ofAnalyticAt_mul,
        TauCeti.analyticGerms.coe_ofAnalyticAt]
      rfl
    simp_rw [hterm]
    clear hterm hsum_germ hc
    induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
    | empty => simp; rfl
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, ← ih, ← Germ.coe_add]
      exact Germ.coe_eq.2 (.of_forall fun x ↦ by simp [Finset.sum_insert hi])
  exact (TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.mp hgerm).symm

/-- Coordinate-space version (`Fin n → ℝ`) of the regular-locus extraction theorem. -/
private theorem exists_regular_submanifold_pi {n s : ℕ}
    {G' : (Fin n → ℝ) → ℝ} {W' : Set (Fin n → ℝ)}
    (hG' : AnalyticAt ℝ G' 0) (hW' : IsOpen W')
    (hacc' : (0 : Fin n → ℝ) ∈ closure ({x | G' x = 0} ∩ W'))
    {F' : Fin s → (Fin n → ℝ) → ℝ} (hF' : ∀ ℓ, AnalyticAt ℝ (F' ℓ) 0)
    (hgen' : Ideal.span (Set.range fun ℓ ↦ TauCeti.analyticGerms.ofAnalyticAt (F' ℓ) (hF' ℓ)) =
      vanishingIdealOn G' W')
    {r_pi : ℝ} (hr_pi_pos : 0 < r_pi) :
    ∃ (d : ℕ) (η : ℝ) (γ₀ : (Fin d → ℝ) → (Fin n → ℝ)) (π₀ : (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)),
      d ≤ n ∧ 0 < η ∧ AnalyticOnNhd ℝ γ₀ (ball 0 η) ∧
      (∀ u ∈ ball (0 : Fin d → ℝ) η, γ₀ u ∈ {x | G' x = 0} ∩ W' ∩ ball 0 r_pi) ∧
      (∀ u ∈ ball (0 : Fin d → ℝ) η, ∀ ℓ : Fin s, AnalyticAt ℝ (F' ℓ) (γ₀ u)) ∧
      (∀ u ∈ ball (0 : Fin d → ℝ) η, ∀ ℓ : Fin s, F' ℓ (γ₀ u) = 0) ∧
      (∀ u ∈ ball (0 : Fin d → ℝ) η, π₀ (γ₀ u - γ₀ 0) = u) ∧
      (∀ u ∈ ball (0 : Fin d → ℝ) η, ∀ v : Fin n → ℝ,
        (∃ w : Fin d → ℝ, fderiv ℝ γ₀ u w = v) ↔
          ∀ ℓ : Fin s, fderiv ℝ (F' ℓ) (γ₀ u) v = 0) := by
  let J : (Fin n → ℝ) → Matrix (Fin s) (Fin n) ℝ := fun x ↦
    Matrix.of fun ℓ j ↦ fderiv ℝ (F' ℓ) x (Pi.single j 1)
  -- Eventual maximal rank `k ≤ n`: largest `k` attained arbitrarily close to `0` on `Z' ∩ W'`.
  let P_rk : ℕ → Prop := fun k ↦
    ∀ ρ > 0, ∃ x ∈ ({y | G' y = 0} ∩ W') ∩ ball (0 : Fin n → ℝ) ρ,
      hasSubmatrixDetNeZero (J x) k
  have hP0 : P_rk 0 := by
    intro ρ hρ
    obtain ⟨x, hxZ, hxB⟩ := Metric.mem_closure_iff.mp hacc' ρ hρ
    refine ⟨x, ⟨hxZ, by simpa [mem_ball, dist_comm] using hxB⟩,
      ⟨Fin.elim0, fun a b _ ↦ Fin.elim0 a⟩, ⟨Fin.elim0, fun a b _ ↦ Fin.elim0 a⟩, by simp⟩
  have hP_bdd : ∀ k, P_rk k → k ≤ n := by
    intro k hk
    obtain ⟨_, _, _, col, _⟩ := hk 1 zero_lt_one
    have := Fintype.card_le_of_injective col col.injective
    simpa using this
  classical
  let S_rk : Finset ℕ := (Finset.range (n + 1)).filter P_rk
  have hS_ne : S_rk.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
  set k : ℕ := S_rk.max' hS_ne
  have hk_mem : k ∈ S_rk := Finset.max'_mem S_rk hS_ne
  have hk_P : P_rk k := (Finset.mem_filter.mp hk_mem).2
  have hk_le : k ≤ n := hP_bdd k hk_P
  have hk1_not : ¬ P_rk (k + 1) := by
    intro h
    have hle : k + 1 ≤ n := hP_bdd (k + 1) h
    have hmem : k + 1 ∈ S_rk := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
    have := Finset.le_max' S_rk (k + 1) hmem
    omega
  simp only [P_rk, not_forall, not_exists, not_and] at hk1_not
  obtain ⟨r₀, hr₀_pos, hr₀_max⟩ := hk1_not
  -- Express `G'` as `∑ b_ℓ F'_ℓ` near `0`.
  obtain ⟨bG, hbG_an, hbG_eq⟩ :=
    exists_fcomb_of_mem_vanishingIdealOn hF' hgen' hG' (.of_forall fun _ hGx _ ↦ hGx)
  -- Express every `(k + 1) × (k + 1)` bordered determinant as `∑ c_{ℓ'} F'_{ℓ'}` near `0`.
  let bDet (row : Fin k ↪ Fin s) (col : Fin k ↪ Fin n) (j : Fin n) (ℓ : Fin s)
      (x : Fin n → ℝ) : ℝ :=
    (Matrix.of fun (p q : Fin (k + 1)) ↦
      let c : Fin n := if hq : q.val < k then col ⟨q.val, hq⟩ else j
      if hp : p.val < k then J x (row ⟨p.val, hp⟩) c else J x ℓ c).det
  have hbDet_an : ∀ row col j ℓ, AnalyticAt ℝ (bDet row col j ℓ) 0 := by
    intro row col j ℓ
    have hJ_an : ∀ i j', AnalyticAt ℝ (fun x ↦ J x i j') 0 := fun i j' ↦ by
      have hfd : AnalyticAt ℝ (fderiv ℝ (F' i)) 0 := (hF' i).fderiv
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j' 1)).analyticAt _).comp hfd
    have heq : bDet row col j ℓ = fun x ↦ ∑ σ : Equiv.Perm (Fin (k + 1)),
        (Equiv.Perm.sign σ : ℝ) * ∏ p : Fin (k + 1),
          (let c : Fin n := if hq : p.val < k then col ⟨p.val, hq⟩ else j
           if hp : (σ p).val < k then J x (row ⟨(σ p).val, hp⟩) c else J x ℓ c) := by
      funext x
      simp [bDet, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul ?_
    refine Finset.analyticAt_fun_prod _ fun p _ ↦ ?_
    dsimp only
    split_ifs <;> exact hJ_an _ _
  have hbDet_van : ∀ row col j ℓ,
      ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), G' x = 0 → x ∈ W' → bDet row col j ℓ x = 0 := by
    intro row col j ℓ
    filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) hr₀_pos] with x hx hGx hWx
    have hmax : ¬ hasSubmatrixDetNeZero (J x) (k + 1) := hr₀_max x ⟨⟨hGx, hWx⟩, hx⟩
    have hcomb := det_bordered_eq_zero_of_row_comb hmax row col j (Pi.single ℓ 1)
    convert hcomb using 2
    ext p q
    by_cases hp : p.val < k
    · simp [hp]
    · simp [hp, Pi.single_apply]
  choose cB hcB_an hcB_eq using fun (t : (Fin k ↪ Fin s) × (Fin k ↪ Fin n) × Fin n × Fin s) ↦
    exists_fcomb_of_mem_vanishingIdealOn hF' hgen'
      (hbDet_an t.1 t.2.1 t.2.2.1 t.2.2.2) (hbDet_van t.1 t.2.1 t.2.2.1 t.2.2.2)
  -- Collect one uniform radius `r₁ > 0` where all `F'`, `bG`, `cB` are analytic and valid.
  have hF'_van : ∀ ℓ : Fin s, ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), G' x = 0 → x ∈ W' → F' ℓ x = 0 :=
    fun ℓ ↦ (mem_vanishingIdealOn_iff (hF' ℓ)).mp
      (hgen' ▸ Ideal.subset_span ⟨ℓ, rfl⟩)
  have hev_all : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ),
      x ∈ ball (0 : Fin n → ℝ) (min r_pi r₀) ∧
      (∀ ℓ : Fin s, AnalyticAt ℝ (F' ℓ) x) ∧
      (∀ ℓ : Fin s, G' x = 0 → x ∈ W' → F' ℓ x = 0) ∧
      (G' x = ∑ ℓ : Fin s, bG ℓ x * F' ℓ x) ∧
      (∀ t : (Fin k ↪ Fin s) × (Fin k ↪ Fin n) × Fin n × Fin s,
        (∀ ℓ' : Fin s, AnalyticAt ℝ (cB t ℓ') x) ∧
        bDet t.1 t.2.1 t.2.2.1 t.2.2.2 x = ∑ ℓ' : Fin s, cB t ℓ' x * F' ℓ' x) := by
    refine Filter.Eventually.and (Metric.ball_mem_nhds 0 (lt_min hr_pi_pos hr₀_pos)) ?_
    refine (Filter.eventually_all.mpr fun ℓ ↦ (hF' ℓ).eventually_analyticAt).and ?_
    refine (Filter.eventually_all.mpr hF'_van).and ?_
    refine hbG_eq.and ?_
    refine Filter.eventually_all.mpr fun t ↦ ?_
    exact (Filter.eventually_all.mpr fun ℓ' ↦ (hcB_an t ℓ').eventually_analyticAt).and (hcB_eq t)
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  -- Pick `q₀ ∈ Z' ∩ W' ∩ ball 0 r₁` attaining rank `k`, with invertible `k × k` minor `(row, col)`.
  obtain ⟨q₀, ⟨⟨hq₀G, hq₀W⟩, hq₀B⟩, row, col, hΔ₀⟩ := hk_P r₁ hr₁_pos
  -- Build complementary free coordinates `free : Fin (n - k) ↪ Fin n` and splitting `σ`.
  set d : ℕ := n - k
  have hd_le : d ≤ n := Nat.sub_le n k
  let colSet : Finset (Fin n) := Finset.univ.image col
  have hcol_card : colSet.card = k := by
    rw [Finset.card_image_of_injective _ col.injective, Finset.card_fin]
  have hcompl_card : colSetᶜ.card = d := by
    rw [Finset.card_compl, Fintype.card_fin, hcol_card]
  let freeEquiv : Fin d ≃ ↥(colSetᶜ) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
  let free : Fin d ↪ Fin n :=
    ⟨fun i ↦ (freeEquiv i : Fin n), fun i₁ i₂ h ↦ freeEquiv.injective (Subtype.ext h)⟩
  have hdisj : ∀ (i : Fin d) (b : Fin k), free i ≠ col b := fun i b h ↦ by
    have hmem : (freeEquiv i : Fin n) ∈ colSetᶜ := (freeEquiv i).property
    rw [Finset.mem_compl] at hmem
    exact hmem (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, h.symm⟩)
  let idxEquiv : Fin d ⊕ Fin k ≃ Fin n :=
    Equiv.ofBijective (Sum.elim free col)
      ⟨fun x y h ↦ by
        rcases x with i | b <;> rcases y with i' | b'
        · exact congrArg Sum.inl (free.injective h)
        · exact (hdisj i b' h).elim
        · exact (hdisj i' b h.symm).elim
        · exact congrArg Sum.inr (col.injective h),
       fun j ↦ by
        by_cases hj : j ∈ colSet
        · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hj
          exact ⟨Sum.inr b, rfl⟩
        · refine ⟨Sum.inl (freeEquiv.symm ⟨j, Finset.mem_compl.mpr hj⟩), ?_⟩
          change (freeEquiv (freeEquiv.symm ⟨j, Finset.mem_compl.mpr hj⟩) : Fin n) = j
          simp⟩
  let σLin : ((Fin d → ℝ) × (Fin k → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun p j ↦ Sum.elim p.1 p.2 (idxEquiv.symm j)
      invFun := fun x ↦ (fun i ↦ x (free i), fun b ↦ x (col b))
      map_add' := fun p q ↦ funext fun j ↦ by
        rcases h : idxEquiv.symm j with i | b <;> simp [h]
      map_smul' := fun c p ↦ funext fun j ↦ by
        rcases h : idxEquiv.symm j with i | b <;> simp [h]
      left_inv := fun ⟨u, v⟩ ↦ by
        apply Prod.ext
        · funext i
          have hi : idxEquiv.symm (free i) = Sum.inl i := idxEquiv.symm_apply_eq.mpr rfl
          simp [hi]
        · funext b
          have hb : idxEquiv.symm (col b) = Sum.inr b := idxEquiv.symm_apply_eq.mpr rfl
          simp [hb]
      right_inv := fun x ↦ funext fun j ↦ by
        rcases h : idxEquiv.symm j with i | b
        · dsimp only; rw [h]; exact congrArg x (idxEquiv.symm_apply_eq.mp h).symm
        · dsimp only; rw [h]; exact congrArg x (idxEquiv.symm_apply_eq.mp h).symm }
  let σ : ((Fin d → ℝ) × (Fin k → ℝ)) ≃L[ℝ] (Fin n → ℝ) := σLin.toContinuousLinearEquiv
  have hσ_free : ∀ (u : Fin d → ℝ) (v : Fin k → ℝ) (i : Fin d), σ (u, v) (free i) = u i := by
    intro u v i
    have hi : idxEquiv.symm (free i) = Sum.inl i := idxEquiv.symm_apply_eq.mpr rfl
    change Sum.elim u v (idxEquiv.symm (free i)) = u i
    rw [hi]; rfl
  have hσ_col : ∀ (u : Fin d → ℝ) (v : Fin k → ℝ) (b : Fin k), σ (u, v) (col b) = v b := by
    intro u v b
    have hb : idxEquiv.symm (col b) = Sum.inr b := idxEquiv.symm_apply_eq.mpr rfl
    change Sum.elim u v (idxEquiv.symm (col b)) = v b
    rw [hb]; rfl
  have hσ_inr : ∀ (b : Fin k), σ (0, Pi.single b 1) = Pi.single (col b) 1 := by
    intro b; ext j
    by_cases hj : j = col b
    · subst hj; rw [hσ_col]; simp
    · rw [Pi.single_eq_of_ne hj]
      rcases idxEquiv.surjective j with ⟨i | b', rfl⟩
      · change σ (0, Pi.single b 1) (free i) = 0; rw [hσ_free]; rfl
      · change σ (0, Pi.single b 1) (col b') = 0
        rw [hσ_col, Pi.single_eq_of_ne (fun h ↦ hj (congrArg col h))]
  have hσ_inl : ∀ (i : Fin d), σ (Pi.single i 1, 0) = Pi.single (free i) 1 := by
    intro i; ext j
    by_cases hj : j = free i
    · subst hj; rw [hσ_free]; simp
    · rw [Pi.single_eq_of_ne hj]
      rcases idxEquiv.surjective j with ⟨i' | b, rfl⟩
      · change σ (Pi.single i 1, 0) (free i') = 0
        rw [hσ_free, Pi.single_eq_of_ne (fun h ↦ hj (congrArg free h))]
      · change σ (Pi.single i 1, 0) (col b) = 0; rw [hσ_col]; rfl
  -- Apply the real-analytic implicit function theorem to `H(u, v) = (F'_{row a}(σ(u, v)))_a`.
  let H : (Fin d → ℝ) × (Fin k → ℝ) → (Fin k → ℝ) := fun p a ↦ F' (row a) (σ p)
  set p₀ : (Fin d → ℝ) × (Fin k → ℝ) := σ.symm q₀
  have hσp₀ : σ p₀ = q₀ := σ.apply_symm_apply q₀
  have hH_an : AnalyticAt ℝ H p₀ :=
    analyticAt_pi_iff.mpr fun a ↦
      ((hr₁_prop q₀ hq₀B).2.1 (row a)).comp_of_eq (σ.toContinuousLinearMap.analyticAt p₀) hσp₀
  have hH_fd : HasStrictFDerivAt H (fderiv ℝ H p₀) p₀ := hH_an.hasStrictFDerivAt
  -- Partial derivative of `H` in `v` has matrix `(J q₀).submatrix row col`, hence is invertible.
  have hpart_mat : ∀ (v : Fin k → ℝ) (a : Fin k),
      (fderiv ℝ H p₀ ∘L ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin k → ℝ)) v a =
      (((J q₀).submatrix row col) *ᵥ v) a := by
    intro v a
    have hF_fd : HasFDerivAt (F' (row a)) (fderiv ℝ (F' (row a)) (σ p₀)) (σ p₀) := by
      rw [hσp₀]
      exact ((hr₁_prop q₀ hq₀B).2.1 (row a)).differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt (fun p ↦ H p a)
        ((fderiv ℝ (F' (row a)) q₀).comp σ.toContinuousLinearMap) p₀ := by
      rw [← hσp₀]
      exact hF_fd.comp p₀ σ.hasFDerivAt
    have hproj : HasFDerivAt (fun p ↦ H p a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) a).comp
          (fderiv ℝ H p₀)) p₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) a).hasFDerivAt.comp
        p₀ hH_fd.hasFDerivAt
    have heq := hproj.unique hcomp
    have happ := congrArg (fun L : ((Fin d → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ ↦ L (0, v)) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.inr_apply] at happ ⊢
    rw [happ]
    have hv_sum : (0, v) = ∑ b : Fin k, v b • ((0 : Fin d → ℝ), Pi.single b 1) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · ext b'; simp [Prod.snd_sum, Pi.single_apply]
    rw [hv_sum, map_sum, map_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_smul, ContinuousLinearEquiv.coe_coe, hσ_inr b, smul_eq_mul, mul_comm]
    rfl
  have hpart_inv :
      (fderiv ℝ H p₀ ∘L ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin k → ℝ)).IsInvertible := by
    have hinj : Function.Injective
        (fderiv ℝ H p₀ ∘L ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin k → ℝ)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hmv : ((J q₀).submatrix row col) *ᵥ v = 0 := funext fun a ↦ by
        rw [← hpart_mat v a, hv]
      by_contra hvne
      exact hΔ₀ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hmv⟩)
    let Llin := (fderiv ℝ H p₀ ∘L ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin k → ℝ)).toLinearMap
    have hsurj : Function.Surjective Llin :=
      LinearMap.surjective_of_injective (show Function.Injective Llin from hinj)
    let eL : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) :=
      (LinearEquiv.ofBijective Llin ⟨hinj, hsurj⟩).toContinuousLinearEquiv
    exact ⟨eL, by ext v; rfl⟩
  -- Implicit function `ψ` near `p₀.1`.
  let ψ : (Fin d → ℝ) → (Fin k → ℝ) := hH_fd.implicitFunctionOfProdDomain hpart_inv
  have hψ_an : AnalyticAt ℝ ψ p₀.1 := hH_fd.analyticAt_implicitFunctionOfProdDomain hpart_inv hH_an
  have hψ0 : ψ p₀.1 = p₀.2 :=
    eq_of_tendsto_nhds (hH_fd.tendsto_implicitFunctionOfProdDomain hpart_inv)
  have hH_p0 : H p₀ = 0 := funext fun a ↦ by
    change F' (row a) (σ p₀) = 0
    rw [hσp₀]
    exact (hr₁_prop q₀ hq₀B).2.2.1 (row a) hq₀G hq₀W
  have hH_ψ : ∀ᶠ u in 𝓝 p₀.1, H (u, ψ u) = 0 := by
    simpa [hH_p0] using hH_fd.eventually_apply_implicitFunctionOfProdDomain hpart_inv
  -- Local graph parametrization `γ₀(u) = σ(p₀.1 + u, ψ(p₀.1 + u))`.
  let γ₀ : (Fin d → ℝ) → (Fin n → ℝ) := fun u ↦ σ (p₀.1 + u, ψ (p₀.1 + u))
  have hγ₀_an : AnalyticAt ℝ γ₀ 0 :=
    (σ.toContinuousLinearMap.analyticAt _).comp
      ((analyticAt_const.add analyticAt_id).prod
        (hψ_an.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)))
  have hγ₀0 : γ₀ 0 = q₀ := by simp [γ₀, hψ0, hσp₀]
  have hshift : Tendsto (fun u : Fin d → ℝ ↦ p₀.1 + u) (𝓝 0) (𝓝 p₀.1) := by
    simpa using (continuous_const_add p₀.1).tendsto 0
  have hF_row_γ₀ : ∀ a : Fin k, (fun u ↦ F' (row a) (γ₀ u)) =ᶠ[𝓝 (0 : Fin d → ℝ)] 0 := by
    intro a
    filter_upwards [hshift.eventually hH_ψ] with u hu
    exact congrFun hu a
  -- Bordered-determinant identity along `γ₀`.
  let Δ : (Fin n → ℝ) → ℝ := fun x ↦ ((J x).submatrix row col).det
  have hΔ_an : AnalyticAt ℝ (fun u ↦ Δ (γ₀ u)) 0 := by
    have hJ_an : ∀ a b, AnalyticAt ℝ (fun x ↦ J x (row a) (col b)) q₀ := fun a b ↦ by
      change AnalyticAt ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (col b) 1)) ∘
        fderiv ℝ (F' (row a))) q₀
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (col b) 1)).analyticAt _).comp
        ((hr₁_prop q₀ hq₀B).2.1 (row a)).fderiv
    have hΔq : AnalyticAt ℝ Δ q₀ := by
      have heq : Δ = fun x ↦ ∑ τ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign τ : ℝ) * ∏ a : Fin k, J x (row (τ a)) (col a) := by
        funext x; simp [Δ, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine Finset.analyticAt_fun_sum _ fun τ _ ↦ analyticAt_const.mul
        (Finset.analyticAt_fun_prod _ fun a _ ↦ hJ_an (τ a) a)
    exact hΔq.comp_of_eq hγ₀_an hγ₀0
  have hΔ_ne0 : Δ (γ₀ 0) ≠ 0 := by rw [hγ₀0]; exact hΔ₀
  have hγ₀_ball : ∀ᶠ u in 𝓝 (0 : Fin d → ℝ), γ₀ u ∈ ball (0 : Fin n → ℝ) r₁ :=
    hγ₀_an.continuousAt.eventually (by rw [hγ₀0]; exact isOpen_ball.mem_nhds hq₀B)
  have hψ_an_ev : ∀ᶠ u in 𝓝 (0 : Fin d → ℝ), AnalyticAt ℝ ψ (p₀.1 + u) :=
    hshift.eventually hψ_an.eventually_analyticAt
  have hF_row_ev : ∀ᶠ u in 𝓝 (0 : Fin d → ℝ), ∀ a : Fin k,
      fderiv ℝ (fun y ↦ F' (row a) (γ₀ y)) u = 0 := by
    refine Filter.eventually_all.mpr fun a ↦ ?_
    filter_upwards [(hF_row_γ₀ a).eventuallyEq_nhds] with u hu
    rw [hu.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  have hborder_eq : ∀ (i : Fin d) (ℓ : Fin s), ∀ᶠ u in 𝓝 (0 : Fin d → ℝ),
      bDet row col (free i) ℓ (γ₀ u) =
        Δ (γ₀ u) * fderiv ℝ (F' ℓ ∘ γ₀) u (Pi.single i 1) := by
    intro i ℓ
    filter_upwards [hγ₀_ball, hψ_an_ev, hF_row_ev] with u hu_ball hu_ψ hu_row0
    have hγ₀_fd : HasFDerivAt γ₀
        (σ.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod
          (fderiv ℝ ψ (p₀.1 + u)))) u := by
      have h1 : HasFDerivAt (fun y : Fin d → ℝ ↦ p₀.1 + y)
          (ContinuousLinearMap.id ℝ (Fin d → ℝ)) u :=
        (hasFDerivAt_id u).const_add p₀.1
      have h2 : HasFDerivAt (fun y ↦ ψ (p₀.1 + y)) (fderiv ℝ ψ (p₀.1 + u)) u := by
        simpa using hu_ψ.differentiableAt.hasFDerivAt.comp u h1
      exact σ.hasFDerivAt.comp u (h1.prodMk h2)
    have hchain : ∀ m : Fin s,
        fderiv ℝ (F' m ∘ γ₀) u (Pi.single i 1) =
        J (γ₀ u) m (free i) +
          ∑ b : Fin k, J (γ₀ u) m (col b) * (fderiv ℝ ψ (p₀.1 + u) (Pi.single i 1)) b := by
      intro m
      have hm_fd : HasFDerivAt (F' m ∘ γ₀)
          ((fderiv ℝ (F' m) (γ₀ u)).comp
            (σ.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod
              (fderiv ℝ ψ (p₀.1 + u))))) u :=
        ((hr₁_prop (γ₀ u) hu_ball).2.1 m).differentiableAt.hasFDerivAt.comp u hγ₀_fd
      rw [hm_fd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply]
      set v := fderiv ℝ ψ (p₀.1 + u) (Pi.single i 1)
      have hsplit : (Pi.single i (1 : ℝ), v) =
          (Pi.single i 1, (0 : Fin k → ℝ)) +
            ∑ b : Fin k, v b • ((0 : Fin d → ℝ), Pi.single b 1) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · ext b'; simp [Prod.snd_sum, Pi.single_apply]
      rw [hsplit, map_add, map_add, map_sum, map_sum, ContinuousLinearEquiv.coe_coe, hσ_inl i]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, map_smul, hσ_inr b, smul_eq_mul, mul_comm]; rfl
    have hrow0 : ∀ a : Fin k,
        J (γ₀ u) (row a) (free i) +
          ∑ b : Fin k, J (γ₀ u) (row a) (col b) * (fderiv ℝ ψ (p₀.1 + u) (Pi.single i 1)) b = 0 :=
      fun a ↦ by
        rw [← hchain (row a)]
        change fderiv ℝ (fun y ↦ F' (row a) (γ₀ y)) u (Pi.single i 1) = 0
        rw [hu_row0 a]; rfl
    rw [hchain ℓ]
    exact bDet_eq_det_mul_partial (J (γ₀ u)) row col (free i) ℓ
      (fderiv ℝ ψ (p₀.1 + u) (Pi.single i 1)) hrow0
  -- Prove `F' ℓ ∘ γ₀ =ᶠ[𝓝 0] 0` for all `ℓ` via line restrictions and linear ODE uniqueness.
  have hF_γ₀_zero : ∀ ℓ : Fin s, (F' ℓ ∘ γ₀) =ᶠ[𝓝 (0 : Fin d → ℝ)] 0 := by
    have hF_γ₀_an : ∀ ℓ : Fin s, AnalyticAt ℝ (F' ℓ ∘ γ₀) 0 := fun ℓ ↦
      ((hr₁_prop q₀ hq₀B).2.1 ℓ).comp_of_eq hγ₀_an hγ₀0
    have hF_γ₀_0 : ∀ ℓ : Fin s, (F' ℓ ∘ γ₀) 0 = 0 := fun ℓ ↦ by
      simp [hγ₀0, (hr₁_prop q₀ hq₀B).2.2.1 ℓ hq₀G hq₀W]
    -- Along every direction `w`, `t ↦ (F' ℓ (γ₀ (t • w)))` solves a linear analytic ODE.
    have hlines : ∀ w : Fin d → ℝ, ∀ ℓ : Fin s,
        (fun t : ℝ ↦ (F' ℓ ∘ γ₀) (t • w)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      intro w
      let uLine : ℝ → (Fin d → ℝ) := fun t ↦ t • w
      have huLine_an : AnalyticAt ℝ uLine 0 := analyticAt_id.smul analyticAt_const
      let wFun : Fin s → ℝ → ℝ := fun ℓ t ↦ (F' ℓ ∘ γ₀) (uLine t)
      let B : Fin s → Fin s → ℝ → ℝ := fun ℓ ℓ' t ↦
        (Δ (γ₀ (uLine t)))⁻¹ *
          ∑ i : Fin d, w i * cB (row, col, free i, ℓ) ℓ' (γ₀ (uLine t))
      have hw_an : ∀ ℓ, AnalyticAt ℝ (wFun ℓ) 0 := fun ℓ ↦
        (hF_γ₀_an ℓ).comp_of_eq huLine_an (by simp [uLine])
      have hw0 : ∀ ℓ, wFun ℓ 0 = 0 := fun ℓ ↦ by
        dsimp only [wFun, uLine]
        rw [zero_smul]
        exact hF_γ₀_0 ℓ
      have hB_an : ∀ ℓ ℓ', AnalyticAt ℝ (B ℓ ℓ') 0 := fun ℓ ℓ' ↦ by
        refine (hΔ_an.comp_of_eq huLine_an (by simp [uLine])).inv
          (by simpa [uLine] using hΔ_ne0) |>.mul ?_
        refine Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul ?_
        exact ((hr₁_prop q₀ hq₀B).2.2.2.2 (row, col, free i, ℓ)).1 ℓ' |>.comp_of_eq
          (hγ₀_an.comp_of_eq huLine_an (by simp [uLine])) (by simp [uLine, hγ₀0])
      have hode : ∀ ℓ, deriv (wFun ℓ) =ᶠ[𝓝 (0 : ℝ)]
          fun t ↦ ∑ ℓ' : Fin s, B ℓ ℓ' t * wFun ℓ' t := by
        intro ℓ
        have hu_t : Tendsto uLine (𝓝 (0 : ℝ)) (𝓝 (0 : Fin d → ℝ)) := by
          simpa [uLine] using huLine_an.continuousAt.tendsto
        have hΔ_ev : ∀ᶠ u in 𝓝 (0 : Fin d → ℝ), Δ (γ₀ u) ≠ 0 :=
          hΔ_an.continuousAt.eventually (isOpen_ne.mem_nhds hΔ_ne0)
        filter_upwards [hu_t.eventually hγ₀_ball, hu_t.eventually hΔ_ev,
          hu_t.eventually (hF_γ₀_an ℓ).eventually_analyticAt,
          hu_t.eventually (Filter.eventually_all.mpr fun i ↦ hborder_eq i ℓ)]
          with t ht_ball ht_Δ ht_an ht_bord
        have hdw : HasDerivAt (wFun ℓ) (fderiv ℝ (F' ℓ ∘ γ₀) (uLine t) w) t := by
          have h1 : HasDerivAt uLine w t := by
            simpa [uLine] using (hasDerivAt_id t).smul_const w
          exact ht_an.differentiableAt.hasFDerivAt.comp_hasDerivAt t h1
        rw [hdw.deriv]
        have hw_sum : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
          ext i'; simp [Finset.sum_apply, Pi.single_apply]
        have hfd_w : fderiv ℝ (F' ℓ ∘ γ₀) (uLine t) w =
            ∑ i : Fin d, w i * fderiv ℝ (F' ℓ ∘ γ₀) (uLine t) (Pi.single i 1) := by
          conv_lhs => rw [hw_sum]
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
        rw [hfd_w]
        have hstep : ∀ i : Fin d,
            fderiv ℝ (F' ℓ ∘ γ₀) (uLine t) (Pi.single i 1) =
            (Δ (γ₀ (uLine t)))⁻¹ *
              ∑ ℓ' : Fin s, cB (row, col, free i, ℓ) ℓ' (γ₀ (uLine t)) *
                F' ℓ' (γ₀ (uLine t)) := fun i ↦ by
          have hb1 := ht_bord i
          have hb2 := ((hr₁_prop (γ₀ (uLine t)) ht_ball).2.2.2.2 (row, col, free i, ℓ)).2
          rw [hb2] at hb1
          rw [hb1, inv_mul_cancel_left₀ ht_Δ]
        simp_rw [hstep, B, wFun, Function.comp_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ by ring
      exact analyticAt_eq_zero_of_linear_ode hw_an hw0 hB_an hode
    intro ℓ
    exact (hF_γ₀_an ℓ).eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul.mpr fun w ↦ by
      simpa using hlines w ℓ
  -- Choose `η > 0` where all properties hold on `ball (0 : Fin d → ℝ) η`.
  have hγ₀_ev : ∀ᶠ u in 𝓝 (0 : Fin d → ℝ),
      AnalyticAt ℝ γ₀ u ∧
      γ₀ u ∈ ball (0 : Fin n → ℝ) r₁ ∧
      γ₀ u ∈ W' ∧
      Δ (γ₀ u) ≠ 0 ∧
      (∀ ℓ : Fin s, F' ℓ (γ₀ u) = 0) := by
    refine hγ₀_an.eventually_analyticAt.and ?_
    refine hγ₀_ball.and ?_
    refine (hγ₀_an.continuousAt.eventually (by rw [hγ₀0]; exact hW'.mem_nhds hq₀W)).and ?_
    refine (hΔ_an.continuousAt.eventually (isOpen_ne.mem_nhds hΔ_ne0)).and ?_
    exact Filter.eventually_all.mpr hF_γ₀_zero
  obtain ⟨η, hη_pos, hη_prop⟩ := Metric.eventually_nhds_iff_ball.mp hγ₀_ev
  let π₀ : (Fin n → ℝ) →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin k → ℝ)).comp σ.symm.toContinuousLinearMap
  have hπ₀_γ : ∀ u : Fin d → ℝ, π₀ (γ₀ u - γ₀ 0) = u := fun u ↦ by
    change (σ.symm (γ₀ u - γ₀ 0)).1 = u
    rw [map_sub]
    simp [γ₀]
  refine ⟨d, η, γ₀, π₀, hd_le, hη_pos, ?_, ?_, ?_, ?_, fun u _ ↦ hπ₀_γ u, ?_⟩
  · intro u hu; exact (hη_prop u hu).1
  · intro u hu
    have hpu := hη_prop u hu
    have hball_r1 := hr₁_prop (γ₀ u) hpu.2.1
    have hG_zero : G' (γ₀ u) = 0 := by
      rw [hball_r1.2.2.2.1]
      exact Finset.sum_eq_zero fun ℓ _ ↦ by rw [hpu.2.2.2.2 ℓ, mul_zero]
    exact ⟨⟨hG_zero, hpu.2.2.1⟩, Metric.ball_subset_ball (min_le_left _ _) hball_r1.1⟩
  · intro u hu ℓ; exact (hr₁_prop (γ₀ u) (hη_prop u hu).2.1).2.1 ℓ
  · intro u hu ℓ; exact (hη_prop u hu).2.2.2.2 ℓ
  · intro u hu v
    have hpu := hη_prop u hu
    have hball_r1 := hr₁_prop (γ₀ u) hpu.2.1
    have hdir : ∀ w : Fin d → ℝ, ∀ ℓ : Fin s, fderiv ℝ (F' ℓ) (γ₀ u) (fderiv ℝ γ₀ u w) = 0 := by
      intro w ℓ
      have hcomp_zero : (F' ℓ ∘ γ₀) =ᶠ[𝓝 u] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hu] with y hy
        exact (hη_prop y hy).2.2.2.2 ℓ
      have hfd0 : fderiv ℝ (F' ℓ ∘ γ₀) u = 0 := by
        rw [hcomp_zero.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      have hchain : HasFDerivAt (F' ℓ ∘ γ₀)
          ((fderiv ℝ (F' ℓ) (γ₀ u)).comp (fderiv ℝ γ₀ u)) u :=
        (hball_r1.2.1 ℓ).differentiableAt.hasFDerivAt.comp u hpu.1.differentiableAt.hasFDerivAt
      have hcomp_eq : (fderiv ℝ (F' ℓ) (γ₀ u)).comp (fderiv ℝ γ₀ u) = 0 := hchain.fderiv ▸ hfd0
      simpa using congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L w) hcomp_eq
    constructor
    · rintro ⟨w, rfl⟩ ℓ; exact hdir w ℓ
    · intro hv_ker
      refine ⟨π₀ v, ?_⟩
      set z : Fin n → ℝ := v - fderiv ℝ γ₀ u (π₀ v)
      have hπ₀_fd : π₀ (fderiv ℝ γ₀ u (π₀ v)) = π₀ v := by
        have hcomp_id : (fun y : Fin d → ℝ ↦ π₀ (γ₀ y - γ₀ 0)) = id := funext hπ₀_γ
        have hfd_sub : HasFDerivAt (fun y ↦ γ₀ y - γ₀ 0) (fderiv ℝ γ₀ u) u :=
          hpu.1.differentiableAt.hasFDerivAt.sub_const (γ₀ 0)
        have hfd_comp : HasFDerivAt (fun y ↦ π₀ (γ₀ y - γ₀ 0)) (π₀.comp (fderiv ℝ γ₀ u)) u :=
          π₀.hasFDerivAt.comp u hfd_sub
        rw [hcomp_id] at hfd_comp
        have heq := hfd_comp.unique (hasFDerivAt_id u)
        simpa using congrArg (fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦ L (π₀ v)) heq
      have hz₁ : (σ.symm z).1 = 0 := by
        change π₀ z = 0; simp [z, map_sub, hπ₀_fd]
      have hz_ker : ∀ ℓ : Fin s, fderiv ℝ (F' ℓ) (γ₀ u) z = 0 := fun ℓ ↦ by
        simp [z, map_sub, hv_ker ℓ, hdir (π₀ v) ℓ]
      set z₂ : Fin k → ℝ := (σ.symm z).2
      have hz_eq : z = σ (0, z₂) := by
        have hpair : σ.symm z = (0, z₂) := Prod.ext hz₁ rfl
        rw [← hpair, σ.apply_symm_apply]
      have hmv : ((J (γ₀ u)).submatrix row col) *ᵥ z₂ = 0 := by
        ext a
        have hz_sum : z = ∑ b : Fin k, z₂ b • Pi.single (col b) 1 := by
          have h0 : (0, z₂) = ∑ b : Fin k, z₂ b • ((0 : Fin d → ℝ), Pi.single b 1) := by
            apply Prod.ext
            · simp [Prod.fst_sum]
            · ext b'; simp [Prod.snd_sum, Pi.single_apply]
          rw [hz_eq, h0, map_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_smul, hσ_inr b]
        rw [Matrix.mulVec, dotProduct]
        have hsum_eq : ∑ b : Fin k, J (γ₀ u) (row a) (col b) * z₂ b =
            fderiv ℝ (F' (row a)) (γ₀ u) z := by
          rw [hz_sum, map_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rw [show (∑ b : Fin k, ((J (γ₀ u)).submatrix row col) a b * z₂ b) =
            ∑ b : Fin k, J (γ₀ u) (row a) (col b) * z₂ b from rfl,
          hsum_eq, hz_ker (row a)]
        rfl
      have hz₂0 : z₂ = 0 := by
        by_contra hne
        exact hpu.2.2.2.1 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z₂, hne, hmv⟩)
      have hz0 : z = 0 := by rw [hz_eq, hz₂0]; exact map_zero σ
      exact (sub_eq_zero.mp hz0).symm

/-- **Regular-Locus Extraction Theorem**: Let `G : E → ℝ` be real-analytic at `0`, `W ⊆ E` open,
`0 ∈ closure ({G = 0} ∩ W)`, and `F : Fin s → E → ℝ` real-analytic generators of
`vanishingIdealOn G W`. Then inside every ball `ball 0 r` (`r > 0`), there is a real-analytic
embedded graph submanifold `γ : ball 0 η → {G = 0} ∩ W ∩ ball 0 r` of some dimension
`d ≤ finrank ℝ E` with continuous linear left inverse `π` (`π (γ u - γ 0) = u`) such that at every
`u ∈ ball 0 η`, `range (fderiv ℝ γ u) = ⋂ ℓ, ker (fderiv ℝ (F ℓ) (γ u))`. -/
theorem exists_regular_submanifold_of_vanishingIdealOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : E → ℝ} {W : Set E}
    (hG : AnalyticAt ℝ G 0) (hW : IsOpen W)
    (hacc : (0 : E) ∈ closure ({x | G x = 0} ∩ W))
    {s : ℕ} {F : Fin s → E → ℝ} (hF : ∀ ℓ, AnalyticAt ℝ (F ℓ) 0)
    (hgen : Ideal.span (Set.range fun ℓ ↦ TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ)) =
      vanishingIdealOn G W)
    {r : ℝ} (hr : 0 < r) :
    ∃ (d : ℕ) (η : ℝ) (γ : (Fin d → ℝ) → E) (π : E →L[ℝ] (Fin d → ℝ)),
      d ≤ Module.finrank ℝ E ∧ 0 < η ∧ AnalyticOnNhd ℝ γ (ball 0 η) ∧
      (∀ u ∈ ball (0 : Fin d → ℝ) η, γ u ∈ {x | G x = 0} ∩ W ∩ ball 0 r) ∧
      (∀ u ∈ ball (0 : Fin d → ℝ) η, ∀ ℓ : Fin s, F ℓ (γ u) = 0) ∧
      (∀ u ∈ ball (0 : Fin d → ℝ) η, π (γ u - γ 0) = u) ∧
      (∀ u ∈ ball (0 : Fin d → ℝ) η, ∀ v : E,
        (∃ w : Fin d → ℝ, fderiv ℝ γ u w = v) ↔
          ∀ ℓ : Fin s, fderiv ℝ (F ℓ) (γ u) v = 0) := by
  set n := Module.finrank ℝ E
  let e : (Fin n → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let G' : (Fin n → ℝ) → ℝ := G ∘ e
  let W' : Set (Fin n → ℝ) := e ⁻¹' W
  let F' : Fin s → (Fin n → ℝ) → ℝ := fun ℓ ↦ F ℓ ∘ e
  have hG' : AnalyticAt ℝ G' 0 := hG.comp_of_eq (e.toContinuousLinearMap.analyticAt 0) (map_zero e)
  have hW' : IsOpen W' := hW.preimage e.continuous
  have hF' : ∀ ℓ, AnalyticAt ℝ (F' ℓ) 0 := fun ℓ ↦
    (hF ℓ).comp_of_eq (e.toContinuousLinearMap.analyticAt 0) (map_zero e)
  have hacc' : (0 : Fin n → ℝ) ∈ closure ({x | G' x = 0} ∩ W') := by
    have heq : {x | G' x = 0} ∩ W' = e.toHomeomorph ⁻¹' ({y | G y = 0} ∩ W) := rfl
    rw [heq, ← e.toHomeomorph.preimage_closure]
    simpa using hacc
  have hgen' : Ideal.span (Set.range fun ℓ ↦ TauCeti.analyticGerms.ofAnalyticAt (F' ℓ) (hF' ℓ)) =
      vanishingIdealOn G' W' := by
    let he_an : AnalyticAt ℝ e 0 := e.toContinuousLinearMap.analyticAt 0
    let hes_an : AnalyticAt ℝ e.symm 0 := e.symm.toContinuousLinearMap.analyticAt 0
    have hleft : (e.symm ∘ e) =ᶠ[𝓝 (0 : Fin n → ℝ)] id :=
      Filter.Eventually.of_forall fun x ↦ e.symm_apply_apply x
    have hright : (e ∘ e.symm) =ᶠ[𝓝 (0 : E)] id :=
      Filter.Eventually.of_forall fun x ↦ e.apply_symm_apply x
    let eqv := TauCeti.analyticGerms.equivOfInverse (a := (0 : Fin n → ℝ)) (b := (0 : E))
      e e.symm he_an hes_an (map_zero e) hleft hright
    have heqv_of : ∀ (g : E → ℝ) (hg : AnalyticAt ℝ g 0),
        eqv (TauCeti.analyticGerms.ofAnalyticAt g hg) =
          TauCeti.analyticGerms.ofAnalyticAt (g ∘ e)
            (hg.comp_of_eq he_an (map_zero e)) := fun g hg ↦ by
      dsimp only [eqv]
      rw [TauCeti.analyticGerms.equivOfInverse_apply,
        TauCeti.analyticGerms.pullback_ofAnalyticAt]
    have heqv_symm_of : ∀ (f : (Fin n → ℝ) → ℝ) (hf : AnalyticAt ℝ f 0),
        eqv.symm (TauCeti.analyticGerms.ofAnalyticAt f hf) =
          TauCeti.analyticGerms.ofAnalyticAt (f ∘ e.symm)
            (hf.comp_of_eq hes_an (map_zero e.symm)) :=
      fun f hf ↦ by
        dsimp only [eqv]
        rw [TauCeti.analyticGerms.equivOfInverse_symm_apply,
          TauCeti.analyticGerms.pullback_ofAnalyticAt]
    have hmap : Ideal.map eqv.toRingHom (vanishingIdealOn G W) = vanishingIdealOn G' W' := by
      ext φ
      obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
      rw [mem_vanishingIdealOn_iff hf,
        Ideal.mem_map_iff_of_surjective eqv.toRingHom eqv.surjective]
      constructor
      · rintro ⟨ψ, hψ, hψeq⟩
        have hsymm : eqv.symm (TauCeti.analyticGerms.ofAnalyticAt f hf) ∈ vanishingIdealOn G W := by
          have : eqv.symm (TauCeti.analyticGerms.ofAnalyticAt f hf) = ψ :=
            (eqv.symm_apply_eq).mpr hψeq.symm
          rwa [this]
        rw [heqv_symm_of] at hsymm
        have hcomp := (mem_vanishingIdealOn_iff _).mp hsymm
        filter_upwards [e.continuous.continuousAt.eventually
          (by simpa [map_zero] using hcomp)] with x hx hG hW
        simpa [G', W'] using hx hG hW
      · intro hvan
        refine ⟨TauCeti.analyticGerms.ofAnalyticAt (f ∘ e.symm)
            (hf.comp_of_eq hes_an (map_zero e.symm)), ?_, ?_⟩
        · rw [mem_vanishingIdealOn_iff]
          filter_upwards [e.symm.continuous.continuousAt.eventually
            (by simpa [map_zero] using hvan)] with y hy hGy hWy
          exact hy (by simpa [G'] using hGy) (by simpa [W'] using hWy)
        · change eqv _ = _
          rw [heqv_of]
          exact TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun x ↦ by simp)
    rw [← hmap, ← hgen, Ideal.map_span]
    congr 1; ext ψ
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨ℓ, rfl⟩
      exact ⟨_, ⟨ℓ, rfl⟩, heqv_of (F ℓ) (hF ℓ)⟩
    · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩
      exact ⟨ℓ, (heqv_of (F ℓ) (hF ℓ)).symm⟩
  set r_pi : ℝ := r / (‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1)
  have hr_pi_pos : 0 < r_pi := div_pos hr (by positivity)
  have he_maps : ∀ x ∈ ball (0 : Fin n → ℝ) r_pi, e x ∈ ball (0 : E) r := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    calc ‖e x‖ ≤ ‖(e : (Fin n → ℝ) →L[ℝ] E)‖ * ‖x‖ := e.toContinuousLinearMap.le_opNorm x
      _ ≤ (‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1) * r_pi :=
          mul_lt_mul_of_pos_left hx (by positivity)
      _ = r := mul_div_cancel₀ _ (by positivity)
  obtain ⟨d, η, γ₀, π₀, hd_le, hη_pos, hγ₀_an, hγ₀_mem, hF'_an, hγ₀_F, hπ₀_γ, htan₀⟩ :=
    exists_regular_submanifold_pi hG' hW' hacc' hF' hgen' hr_pi_pos
  let γ : (Fin d → ℝ) → E := fun u ↦ e (γ₀ u)
  let π : E →L[ℝ] (Fin d → ℝ) := π₀.comp e.symm.toContinuousLinearMap
  refine ⟨d, η, γ, π, hd_le, hη_pos, ?_, ?_, hγ₀_F, ?_, ?_⟩
  · intro u hu; exact (e.toContinuousLinearMap.analyticAt _).comp (hγ₀_an u hu)
  · intro u hu
    obtain ⟨⟨hG_u, hW_u⟩, hB_u⟩ := hγ₀_mem u hu
    exact ⟨⟨hG_u, hW_u⟩, he_maps (γ₀ u) hB_u⟩
  · intro u hu
    change π₀ (e.symm (e (γ₀ u) - e (γ₀ 0))) = u
    rw [← map_sub e, e.symm_apply_apply]
    exact hπ₀_γ u hu
  · intro u hu v
    have hγ_fd : fderiv ℝ γ u = e.toContinuousLinearMap.comp (fderiv ℝ γ₀ u) :=
      (e.hasFDerivAt.comp u (hγ₀_an u hu).differentiableAt.hasFDerivAt).fderiv
    have hF_fd : ∀ ℓ : Fin s,
        fderiv ℝ (F' ℓ) (γ₀ u) = (fderiv ℝ (F ℓ) (γ u)).comp e.toContinuousLinearMap := by
      intro ℓ
      have hF_u : AnalyticAt ℝ (F ℓ) (γ u) := by
        have h1 : F ℓ = F' ℓ ∘ e.symm := funext fun y ↦ by simp [F']
        rw [h1]
        exact (hF'_an u hu ℓ).comp_of_eq (e.symm.toContinuousLinearMap.analyticAt _)
          (e.symm_apply_apply _)
      exact (hF_u.differentiableAt.hasFDerivAt.comp (γ₀ u) e.hasFDerivAt).fderiv
    have h1 := htan₀ u hu (e.symm v)
    constructor
    · rintro ⟨w, hw⟩ ℓ
      have hw' : fderiv ℝ γ₀ u w = e.symm v := by
        have := congrArg e.symm hw
        rw [hγ_fd] at this
        simpa using this
      have hker := h1.mp ⟨w, hw'⟩ ℓ
      rw [hF_fd ℓ] at hker
      simpa using hker
    · intro hv
      have hker : ∀ ℓ : Fin s, fderiv ℝ (F' ℓ) (γ₀ u) (e.symm v) = 0 := fun ℓ ↦ by
        rw [hF_fd ℓ]; simpa using hv ℓ
      obtain ⟨w, hw⟩ := h1.mpr hker
      exact ⟨w, by rw [hγ_fd]; simp [hw]⟩

end Complex
