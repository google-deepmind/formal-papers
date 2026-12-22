module

public import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
public import PaperLib.Analysis.VonNeumannAlgebra.LogmodularFactorization

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Normal Traces, Spatial Ampliation Intertwining, and Tracial Tomita Commutation

This module formalizes faithful $C^*$-conditional expectations, the induced ultraweak
($\sigma$-weak) topology `VonNeumannAlgebra.Ultraweak M` on concrete von Neumann algebras, normal
linear functionals and normal conditional expectations, existence of standard GNS representations
(`exists_standardRep_of_isTracialState`), spatial ampliation intertwining for cyclic GNS
representations of ultraweakly continuous positive functionals (`exists_ampliation_intertwining`),
ultraweak continuity of GNS matrix coefficients (`continuous_ultraweak_inner_rep`), and Tomita's
bounded commutation theorem $R(M)' = L(M)$
(`mem_range_of_commute_rightRep_of_isUltraweakContinuousFunctional`) for arbitrary ultraweakly
continuous faithful tracial states.

## Main declarations

* `TauCeti.CStarConditionalExpectation.IsFaithful`: faithfulness of a $C^*$-conditional
  expectation.
* `VonNeumannAlgebra.Ultraweak`, `VonNeumannAlgebra.IsUltraweakContinuousFunctional`,
  `VonNeumannAlgebra.IsUltraweakContinuousExpectation`, `VonNeumannAlgebra.IsUltraweakClosed`,
  `VonNeumannAlgebra.IsUltraweakDense`: ultraweak topology copy and normality predicates on `M`.
* `VonNeumannAlgebra.exists_standardRep_of_isTracialState`: existence of a complete standard GNS
  representation `(K, L, J, R, Ω)` for any tracial state on `M`.
* `VonNeumannAlgebra.exists_ampliation_intertwining`,
  `VonNeumannAlgebra.continuous_ultraweak_inner_rep`: spatial ampliation intertwining and ultraweak
  continuity of all GNS matrix coefficients of a normal positive functional.
* `VonNeumannAlgebra.leftRep_double_commutant_of_isUltraweakContinuousFunctional`,
  `VonNeumannAlgebra.mem_range_of_commute_rightRep_of_isUltraweakContinuousFunctional`: bicommutant
  identity $L(M)'' = L(M)$ and Tomita's bounded commutation theorem $R(M)' = L(M)$ (`∃! a : M,
  L a = T`) for any standard representation `(K, L, J, R, Ω)` of an ultraweakly continuous faithful
  tracial state `τ`.
* `PositiveLinearMap.map_star_cstar`, `VonNeumannAlgebra.IsFaithfulNormalProjection`,
  `VonNeumannAlgebra.IsFaithfulNormalProjection.of_isUltraweakContinuousExpectation`,
  `VonNeumannAlgebra.IsFaithfulNormalProjection.of_ambientUltraweak`,
  `VonNeumannAlgebra.IsUltraweakContinuousFunctional.of_ambientUltraweak`: faithful normal
  projections and conditional-expectation / ambient-ultraweak bridges.
* `VonNeumannAlgebra.IsSubdiagonalAlgebra`, `VonNeumannAlgebra.IsFiniteSubdiagonalAlgebra`,
  `VonNeumannAlgebra.IsMaximalSubdiagonalAlgebra`, and the bimodule lemmas
  `VonNeumannAlgebra.IsSubdiagonalAlgebra.apply_eq_self_of_mem_diag`,
  `VonNeumannAlgebra.IsSubdiagonalAlgebra.map_mul_of_mem_diag_left`,
  `VonNeumannAlgebra.IsSubdiagonalAlgebra.map_mul_of_mem_diag_right`,
  `VonNeumannAlgebra.IsSubdiagonalAlgebra.map_mul_apply_right`,
  `VonNeumannAlgebra.IsSubdiagonalAlgebra.map_mul_apply_left`.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped InnerProductSpace InnerProduct ComplexOrder ENNReal NNReal Pointwise Ring

namespace TauCeti.CStarConditionalExpectation

section FaithfulExpectation

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ι : B →⋆ₐ[ℂ] A}

/-- A $C^*$-conditional expectation `Φ` along `ι` is **faithful** if `Φ (star x * x) = 0` implies
`x = 0` for every `x : A`. -/
def IsFaithful (Φ : CStarConditionalExpectation ι) : Prop :=
  ∀ x : A, Φ (star x * x) = 0 → x = 0

theorem isFaithful_def (Φ : CStarConditionalExpectation ι) :
    Φ.IsFaithful = ∀ x : A, Φ (star x * x) = 0 → x = 0 := rfl

@[simp, grind =]
theorem isFaithful_iff (Φ : CStarConditionalExpectation ι) :
    Φ.IsFaithful ↔ ∀ x : A, Φ (star x * x) = 0 → x = 0 := Iff.rfl

end FaithfulExpectation

end TauCeti.CStarConditionalExpectation

namespace VonNeumannAlgebra

section UltraweakAndTomita

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Type copy of a concrete von Neumann algebra `M : VonNeumannAlgebra H` carrying the subspace
ultraweak ($\sigma$-weak) topology inherited from `ContinuousLinearMapUltraweak ℂ H H`. -/
@[ext]
structure Ultraweak (M : VonNeumannAlgebra H) where
  /-- Regard an element of `M` as an element of the ultraweak copy. -/
  ofElem ::
  /-- The underlying element of `M`. -/
  toElem : M

namespace Ultraweak

variable {M : VonNeumannAlgebra H}

/-- Canonical equivalence between `Ultraweak M` and `M`. -/
def equiv : Ultraweak M ≃ M := ⟨toElem, ofElem, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : AddCommGroup (Ultraweak M) := equiv.addCommGroup

noncomputable instance : Module ℂ (Ultraweak M) := equiv.addEquiv.module ℂ

noncomputable instance : Ring (Ultraweak M) := equiv.ring

noncomputable instance : StarRing (Ultraweak M) := equiv.starRing

@[simp] theorem toElem_zero : (0 : Ultraweak M).toElem = 0 := rfl

@[simp] theorem toElem_one : (1 : Ultraweak M).toElem = 1 := rfl

@[simp] theorem toElem_add (x y : Ultraweak M) : (x + y).toElem = x.toElem + y.toElem := rfl

@[simp] theorem toElem_neg (x : Ultraweak M) : (-x).toElem = -x.toElem := rfl

@[simp] theorem toElem_sub (x y : Ultraweak M) : (x - y).toElem = x.toElem - y.toElem := rfl

@[simp] theorem toElem_mul (x y : Ultraweak M) : (x * y).toElem = x.toElem * y.toElem := rfl

@[simp] theorem toElem_star (x : Ultraweak M) : (star x).toElem = star x.toElem := rfl

@[simp] theorem toElem_smul (c : ℂ) (x : Ultraweak M) : (c • x).toElem = c • x.toElem := rfl

/-- Linear inclusion of `Ultraweak M` into `ContinuousLinearMapUltraweak ℂ H H`. -/
def toUltraweakCLM (M : VonNeumannAlgebra H) :
    Ultraweak M →ₗ[ℂ] ContinuousLinearMapUltraweak ℂ H H where
  toFun x := .ofCLM (x.toElem : H →L[ℂ] H)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toUltraweakCLM_apply (x : Ultraweak M) :
    toUltraweakCLM M x = .ofCLM (x.toElem : H →L[ℂ] H) := rfl

noncomputable instance : TopologicalSpace (Ultraweak M) :=
  .induced (toUltraweakCLM M) inferInstance

theorem isInducing_toUltraweakCLM : IsInducing (toUltraweakCLM M) := ⟨rfl⟩

theorem isEmbedding_toUltraweakCLM : IsEmbedding (toUltraweakCLM M) :=
  Function.Injective.isEmbedding_induced fun x y h ↦ by
    have hclm : (x.toElem : H →L[ℂ] H) = (y.toElem : H →L[ℂ] H) :=
      congrArg ContinuousLinearMapUltraweak.toCLM h
    exact Ultraweak.ext (Subtype.ext hclm)

instance : T2Space (Ultraweak M) := isEmbedding_toUltraweakCLM.t2Space

instance : IsTopologicalAddGroup (Ultraweak M) where
  toContinuousAdd := .induced (toUltraweakCLM M)
  toContinuousNeg := .induced (toUltraweakCLM M)

instance : ContinuousSMul ℂ (Ultraweak M) := .induced (toUltraweakCLM M)

instance : ContinuousStar (Ultraweak M) where
  continuous_star := isInducing_toUltraweakCLM.continuous_iff.mpr
    (continuous_star.comp isInducing_toUltraweakCLM.continuous)

instance : IsSemitopologicalRing (Ultraweak M) where
  continuous_const_mul {a} := isInducing_toUltraweakCLM.continuous_iff.mpr
    ((continuous_const_mul (toUltraweakCLM M a)).comp isInducing_toUltraweakCLM.continuous)
  continuous_mul_const {a} := isInducing_toUltraweakCLM.continuous_iff.mpr
    ((continuous_mul_const (toUltraweakCLM M a)).comp isInducing_toUltraweakCLM.continuous)

end Ultraweak

/-- A scalar map `f : M → ℂ` on `M : VonNeumannAlgebra H` is **ultraweakly continuous** (normal) if
`f ∘ Ultraweak.toElem` is continuous on `Ultraweak M`. -/
def IsUltraweakContinuousFunctional (M : VonNeumannAlgebra H) (f : M → ℂ) : Prop :=
  Continuous (fun x : Ultraweak M ↦ f x.toElem)

theorem isUltraweakContinuousFunctional_def (M : VonNeumannAlgebra H) (f : M → ℂ) :
    M.IsUltraweakContinuousFunctional f = Continuous (fun x : Ultraweak M ↦ f x.toElem) := rfl

@[simp, grind =]
theorem isUltraweakContinuousFunctional_iff {M : VonNeumannAlgebra H} {f : M → ℂ} :
    M.IsUltraweakContinuousFunctional f ↔ Continuous (fun x : Ultraweak M ↦ f x.toElem) := Iff.rfl

/-- A $C^*$-conditional expectation `Φ : M → D` along `inclusion hD` is **ultraweakly continuous**
(normal) if `x ↦ inclusion hD (Φ x)` is continuous on `Ultraweak M`. -/
def IsUltraweakContinuousExpectation {M D : VonNeumannAlgebra H} (hD : D ≤ M)
    (Φ : CStarConditionalExpectation (inclusion hD)) : Prop :=
  Continuous (fun x : Ultraweak M ↦ Ultraweak.ofElem (inclusion hD (Φ x.toElem)))

theorem isUltraweakContinuousExpectation_def {M D : VonNeumannAlgebra H} (hD : D ≤ M)
    (Φ : CStarConditionalExpectation (inclusion hD)) :
    IsUltraweakContinuousExpectation hD Φ =
      Continuous (fun x : Ultraweak M ↦ Ultraweak.ofElem (inclusion hD (Φ x.toElem))) := rfl

@[simp, grind =]
theorem isUltraweakContinuousExpectation_iff {M D : VonNeumannAlgebra H} {hD : D ≤ M}
    {Φ : CStarConditionalExpectation (inclusion hD)} :
    IsUltraweakContinuousExpectation hD Φ ↔
      Continuous (fun x : Ultraweak M ↦ Ultraweak.ofElem (inclusion hD (Φ x.toElem))) := Iff.rfl

/-- A subset `S ⊆ M` is **ultraweakly closed** in `M` if its preimage in `Ultraweak M` is closed. -/
def IsUltraweakClosed (M : VonNeumannAlgebra H) (S : Set M) : Prop :=
  IsClosed (Ultraweak.toElem ⁻¹' S : Set (Ultraweak M))

@[simp, grind =]
theorem isUltraweakClosed_iff {M : VonNeumannAlgebra H} {S : Set M} :
    M.IsUltraweakClosed S ↔ IsClosed (Ultraweak.toElem ⁻¹' S : Set (Ultraweak M)) := Iff.rfl

/-- A subset `S ⊆ M` is **ultraweakly dense** in `M` if its preimage in `Ultraweak M` is dense. -/
def IsUltraweakDense (M : VonNeumannAlgebra H) (S : Set M) : Prop :=
  Dense (Ultraweak.toElem ⁻¹' S : Set (Ultraweak M))

@[simp, grind =]
theorem isUltraweakDense_iff {M : VonNeumannAlgebra H} {S : Set M} :
    M.IsUltraweakDense S ↔ Dense (Ultraweak.toElem ⁻¹' S : Set (Ultraweak M)) := Iff.rfl

private lemma exists_standardRep_cstar {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {σ : A →ₚ[ℂ] ℂ} (hσ : σ.IsTracialState) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (L : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : A → (K →L[ℂ] K)) (Ω : K),
      (∀ a b : A, ⟪L a Ω, L b Ω⟫_ℂ = σ (star a * b)) ∧
      DenseRange (fun a : A ↦ L a Ω) ∧
      (∀ a : A, J (L a Ω) = L (star a) Ω) ∧
      (∀ a : A, ∀ ξ : K, R a ξ = J (L (star a) (J ξ))) := by
  have hnorm_star : ∀ a : A, ‖σ.toGNS (star a)‖ = ‖σ.toGNS a‖ := fun a ↦ by
    have hsq : (‖σ.toGNS (star a)‖ ^ 2 : ℂ) = (‖σ.toGNS a‖ ^ 2 : ℂ) := by
      simp only [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe,
        PositiveLinearMap.preGNS_norm_sq, PositiveLinearMap.ofPreGNS_toPreGNS, star_star]
      exact hσ.map_mul_comm a (star a)
    have hsq_r : ‖σ.toGNS (star a)‖ ^ 2 = ‖σ.toGNS a‖ ^ 2 := by exact_mod_cast hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_r
  let J : σ.GNS →ₗᵢ⋆[ℂ] σ.GNS :=
    LinearMap.extendOfIsometry
      { toFun := fun a ↦ σ.toGNS (star a)
        map_add' := fun a b ↦ by rw [star_add, map_add]
        map_smul' := fun c a ↦ by rw [star_smul, map_smul]; rfl }
      (e := σ.toGNS.toLinearMap)
      σ.denseRange_toGNS
      hnorm_star
  let R : A → (σ.GNS →L[ℂ] σ.GNS) := fun a ↦
    J.toContinuousLinearMap.comp ((σ.gnsStarAlgHom (star a)).comp J.toContinuousLinearMap)
  have hL_Ω : ∀ a : A, σ.gnsStarAlgHom a σ.gnsVector = σ.toGNS a := fun a ↦ by
    rw [PositiveLinearMap.toGNS_apply]
    exact σ.gnsNonUnitalStarAlgHom_apply_gnsVector a
  refine ⟨σ.GNS, inferInstance, inferInstance, inferInstance, σ.gnsStarAlgHom, J, R, σ.gnsVector,
    fun a b ↦ σ.inner_gnsStarAlgHom_gnsVector a b,
    σ.denseRange_gnsStarAlgHom_gnsVector,
    fun a ↦ ?_,
    fun _ _ ↦ rfl⟩
  rw [hL_Ω a, hL_Ω (star a)]
  exact LinearMap.extendOfIsometry_eq _ _ _ a

/-- Existence of a complete GNS standard representation `(K, L, J, R, Ω)` for any tracial state
`τ` on a concrete von Neumann algebra `M`. -/
theorem exists_standardRep_of_isTracialState {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K)) (Ω : K),
      (∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b)) ∧
      DenseRange (fun a : M ↦ L a Ω) ∧
      (∀ a : M, J (L a Ω) = L (star a) Ω) ∧
      (∀ a : M, ∀ ξ : K, R a ξ = J (L (star a) (J ξ))) :=
  exists_standardRep_cstar hτ

private lemma exists_single_ampliation_bound_rep {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    (hτ : M.IsUltraweakContinuousFunctional τ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b)) :
    ∃ ψ : lp (fun _ : ℕ ↦ H) 2, ∀ x : M,
      ‖L x Ω‖ ≤ ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) ψ‖ := by
  let pτ : Seminorm ℂ (Ultraweak M) :=
    { toFun := fun x ↦ ‖τ x.toElem‖
      map_zero' := by change ‖τ 0‖ = 0; simp
      add_le' := fun x y ↦ by
        change ‖τ (x.toElem + y.toElem)‖ ≤ ‖τ x.toElem‖ + ‖τ y.toElem‖
        rw [map_add]; exact norm_add_le _ _
      neg' := fun x ↦ by change ‖τ (-x.toElem)‖ = ‖τ x.toElem‖; rw [map_neg, norm_neg]
      smul' := fun c x ↦ by
        change ‖τ (c • x.toElem)‖ = ‖c‖ * ‖τ x.toElem‖
        rw [map_smul, norm_smul] }
  have hws : WithSeminorms (ContinuousLinearMapUltraweak.seminormFamily ℂ H H |>.comp
      (Ultraweak.toUltraweakCLM M)) :=
    Ultraweak.isInducing_toUltraweakCLM.withSeminorms ContinuousLinearMapUltraweak.withSeminorms
  have hpτ_cont : Continuous pτ := continuous_norm.comp hτ
  obtain ⟨s, C, _, hbound⟩ := Seminorm.bound_of_continuous hws pτ hpτ_cont
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let m := 2 * s.card
  let sc : ℂ := (√(C : ℝ) : ℂ)
  let v : Fin m → lp (fun _ : ℕ ↦ H) 2 := fun j ↦
    let idx : Fin s.card := ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    sc • (if j.val % 2 = 0 then (e idx).val.1 else (e idx).val.2)
  have hsum_bound : ∀ x : M, ‖L x Ω‖ ^ 2 ≤
      ∑ j : Fin m, ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) (v j)‖ ^ 2 := fun x ↦ by
    have hx_norm : ‖L x Ω‖ ^ 2 ≤ ‖τ (star x * x)‖ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
      exact RCLike.re_le_norm _
    have hsup : ‖τ (star x * x)‖ ≤ (C : ℝ) *
        (s.sup (ContinuousLinearMapUltraweak.seminormFamily ℂ H H |>.comp
          (Ultraweak.toUltraweakCLM M))) (.ofElem (star x * x)) :=
      hbound (.ofElem (star x * x))
    have hsup_le_sum : (s.sup (ContinuousLinearMapUltraweak.seminormFamily ℂ H H |>.comp
        (Ultraweak.toUltraweakCLM M))) (.ofElem (star x * x)) ≤
        ∑ p ∈ s, ‖⟪p.2, lp.ampliation ℕ 2 ((star x * x : M) : H →L[ℂ] H) p.1⟫_ℂ‖ := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
      simp only [SeminormFamily.comp_apply, Seminorm.comp_apply,
        ContinuousLinearMapUltraweak.seminormFamily_apply,
        ContinuousLinearMapUltraweak.seminorm_apply, Ultraweak.toUltraweakCLM_apply]
      exact Finset.single_le_sum (f := fun q : lp (fun _ : ℕ ↦ H) 2 × lp (fun _ : ℕ ↦ H) 2 ↦
        ‖⟪q.2, lp.ampliation ℕ 2 ((star x * x : M) : H →L[ℂ] H) q.1⟫_ℂ‖)
        (fun _ _ ↦ norm_nonneg _) hp
    have hstep1 : ‖L x Ω‖ ^ 2 ≤ (C : ℝ) *
        ∑ p ∈ s, ‖⟪p.2, lp.ampliation ℕ 2 ((star x * x : M) : H →L[ℂ] H) p.1⟫_ℂ‖ :=
      hx_norm.trans (hsup.trans (mul_le_mul_of_nonneg_left hsup_le_sum C.coe_nonneg))
    have hsc_norm : ‖sc‖ ^ 2 = (C : ℝ) := by
      dsimp [sc]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt C.coe_nonneg]
    have h_each : ∀ p : lp (fun _ : ℕ ↦ H) 2 × lp (fun _ : ℕ ↦ H) 2,
        (C : ℝ) * ‖⟪p.2, lp.ampliation ℕ 2 ((star x * x : M) : H →L[ℂ] H) p.1⟫_ℂ‖ ≤
          ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) (sc • p.1)‖ ^ 2 +
            ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) (sc • p.2)‖ ^ 2 := fun p ↦ by
      have hampl : lp.ampliation ℕ 2 ((star x * x : M) : H →L[ℂ] H) p.1 =
          ContinuousLinearMap.adjoint (lp.ampliation ℕ 2 (x : H →L[ℂ] H))
            (lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.1) := by
        rw [lp.adjoint_ampliation, ← ContinuousLinearMap.star_eq_adjoint]
        change lp.ampliation ℕ 2 (star (x : H →L[ℂ] H) * (x : H →L[ℂ] H)) p.1 = _
        rw [lp.ampliation_mul]; rfl
      rw [hampl, ContinuousLinearMap.adjoint_inner_right, map_smul, map_smul, norm_smul, norm_smul,
        mul_pow, mul_pow, hsc_norm]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.2)
        (lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.1)
      have hab : ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.2‖ *
          ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.1‖ ≤
          ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.1‖ ^ 2 +
            ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.2‖ ^ 2 := by
        nlinarith [sq_nonneg (‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.1‖ -
          ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.2‖),
          norm_nonneg (lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.1),
          norm_nonneg (lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.2)]
      linarith [mul_le_mul_of_nonneg_left (hcs.trans hab) C.coe_nonneg]
    let f2 : Fin s.card × Fin 2 ≃ Fin m :=
      { toFun := fun q ↦ ⟨2 * q.1.val + q.2.val, by omega⟩
        invFun := fun j ↦ (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun ⟨_, _⟩ ↦ by ext; dsimp; omega }
    calc ‖L x Ω‖ ^ 2 ≤ ∑ p ∈ s, (C : ℝ) *
            ‖⟪p.2, lp.ampliation ℕ 2 ((star x * x : M) : H →L[ℂ] H) p.1⟫_ℂ‖ := by
          rw [← Finset.mul_sum]; exact hstep1
      _ = ∑ i : Fin s.card, (C : ℝ) *
            ‖⟪(e i).val.2, lp.ampliation ℕ 2 ((star x * x : M) : H →L[ℂ] H) (e i).val.1⟫_ℂ‖ := by
          rw [← Finset.sum_coe_sort s]; exact (Equiv.sum_comp e _).symm
      _ ≤ ∑ i : Fin s.card,
            (‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) (sc • (e i).val.1)‖ ^ 2 +
              ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) (sc • (e i).val.2)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ h_each (e i).val
      _ = ∑ j : Fin m, ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) (v j)‖ ^ 2 := by
          rw [← Equiv.sum_comp f2, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.sum_univ_two]
          have hf0_val : (f2 (i, 0)).val = 2 * i.val := by simp [f2]
          have hf1_val : (f2 (i, 1)).val = 2 * i.val + 1 := by simp [f2]
          have hidx0 : (⟨(f2 (i, 0)).val / 2, Nat.div_lt_of_lt_mul (f2
              (i, 0)).isLt⟩ : Fin s.card) = i :=
            Fin.ext (by dsimp; rw [hf0_val]; omega)
          have hidx1 : (⟨(f2 (i, 1)).val / 2, Nat.div_lt_of_lt_mul (f2
              (i, 1)).isLt⟩ : Fin s.card) = i :=
            Fin.ext (by dsimp; rw [hf1_val]; omega)
          have hmod1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
          have h0 : v (f2 (i, 0)) = sc • (e i).val.1 := by
            dsimp only [v]; rw [hidx0]; simp only [hf0_val, Nat.mul_mod_right, ↓reduceIte]
          have h1 : v (f2 (i, 1)) = sc • (e i).val.2 := by
            dsimp only [v]; rw [hidx1]; simp only [hf1_val, hmod1, ↓reduceIte]
          rw [h0, h1]
  by_cases hm : 0 < m
  · have : NeZero m := ⟨hm.ne'⟩
    let eqv : ℕ ≃ Fin m × ℕ := (Nat.divModEquiv m).trans (Equiv.prodComm ℕ (Fin m))
    have hmem : Memℓp (fun n : ℕ ↦ v (eqv n).1 (eqv n).2) 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      refine (eqv.summable_iff (f := fun p : Fin m × ℕ ↦ ‖v p.1 p.2‖ ^ (2 : ℝ≥0∞).toReal)).mpr ?_
      rw [summable_prod_of_nonneg fun _ ↦ by positivity]
      exact ⟨fun j ↦ (lp.memℓp (v j)).summable (by norm_num), (hasSum_fintype _).summable⟩
    let ψ : lp (fun _ : ℕ ↦ H) 2 := ⟨fun n ↦ v (eqv n).1 (eqv n).2, hmem⟩
    refine ⟨ψ, fun x ↦ ?_⟩
    have hψ_sq : ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) ψ‖ ^ 2 =
        ∑ j : Fin m, ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) (v j)‖ ^ 2 := by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hlhs := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (lp.ampliation ℕ 2 (x : H →L[ℂ] H) ψ)
      rw [h2] at hlhs; simp only [Real.rpow_two] at hlhs
      have hlhs' : ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) ψ‖ ^ 2 =
          ∑' n : ℕ, ‖(x : H →L[ℂ] H) (v (eqv n).1 (eqv n).2)‖ ^ 2 := by
        rw [hlhs]
        exact tsum_congr fun n ↦ by rw [lp.ampliation_apply_apply]; rfl
      rw [hlhs', eqv.tsum_eq (fun p : Fin m × ℕ ↦ ‖(x : H →L[ℂ] H) (v p.1 p.2)‖ ^ 2)]
      have hprod : Summable (fun p : Fin m × ℕ ↦ ‖(x : H →L[ℂ] H) (v p.1 p.2)‖ ^ 2) := by
        rw [summable_prod_of_nonneg fun _ ↦ sq_nonneg _]
        refine ⟨fun j ↦ ?_, (hasSum_fintype _).summable⟩
        have hj := (lp.memℓp (lp.ampliation ℕ 2 (x : H →L[ℂ] H) (v j))).summable
          (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        rw [h2] at hj; simpa [Real.rpow_two] using hj
      rw [hprod.tsum_prod' fun j ↦ hprod.prod_factor j, tsum_fintype]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrhs := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (lp.ampliation ℕ 2 (x : H →L[ℂ] H) (v j))
      rw [h2] at hrhs; simpa [Real.rpow_two] using hrhs.symm
    exact le_of_sq_le_sq (by rw [hψ_sq]; exact hsum_bound x) (norm_nonneg _)
  · refine ⟨0, fun x ↦ ?_⟩
    have hm0 : m = 0 := by omega
    have h0 : ‖L x Ω‖ ^ 2 ≤ 0 := (hsum_bound x).trans (by
      have : IsEmpty (Fin m) := hm0 ▸ Fin.isEmpty; simp)
    have h0' : ‖L x Ω‖ = 0 := sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
    rw [h0', map_zero, norm_zero]

/-- **Spatial ampliation intertwining for normal positive linear functionals**: if `τ : M →ₚ[ℂ] ℂ`
is ultraweakly continuous on `M` and `(K, L, Ω)` is any cyclic representation with
`⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b)`, there exists a bounded linear isometry
`V : K →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H) 2` intertwining `L x` with `lp.ampliation ℕ 2 x.1` for every
`x : M` (`(⊕ₙ x) (V χ) = V (L x χ)`). -/
theorem exists_ampliation_intertwining {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    (hτ : M.IsUltraweakContinuousFunctional τ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) :
    ∃ V : K →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H) 2,
      ∀ x : M, ∀ χ : K,
        lp.ampliation ℕ 2 (x : H →L[ℂ] H) (V χ) = V (L x χ) := by
  obtain ⟨ψ, hψ⟩ := exists_single_ampliation_bound_rep τ hτ L Ω hinner
  let T_lin : M →ₗ[ℂ] K :=
    { toFun := fun z ↦ L z Ω
      map_add' := fun z₁ z₂ ↦ by rw [map_add, add_apply]
      map_smul' := fun c z ↦ by rw [map_smul, smul_apply, RingHom.id_apply] }
  let T_L : M →L[ℂ] K := T_lin.mkContinuous ‖Ω‖ fun z ↦ by
    calc ‖L z Ω‖ ≤ ‖L z‖ * ‖Ω‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖z‖ * ‖Ω‖ := by gcongr; exact NonUnitalStarAlgHom.norm_apply_le L z
      _ = ‖Ω‖ * ‖z‖ := mul_comm _ _
  let A_lin : M →ₗ[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
    { toFun := fun z ↦ lp.ampliation ℕ 2 (z : H →L[ℂ] H) ψ
      map_add' := fun z₁ z₂ ↦ by
        change lp.ampliation ℕ 2 ((z₁ : H →L[ℂ] H) + (z₂ : H →L[ℂ] H)) ψ = _
        rw [map_add, add_apply]
      map_smul' := fun c z ↦ by
        change lp.ampliation ℕ 2 (c • (z : H →L[ℂ] H)) ψ = _
        rw [map_smul, smul_apply, RingHom.id_apply] }
  let A : M →L[ℂ] lp (fun _ : ℕ ↦ H) 2 := A_lin.mkContinuous ‖ψ‖ fun z ↦ by
    calc ‖lp.ampliation ℕ 2 (z : H →L[ℂ] H) ψ‖
        ≤ ‖lp.ampliation ℕ 2 (z : H →L[ℂ] H)‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(z : H →L[ℂ] H)‖ * ‖ψ‖ := by gcongr; exact lp.norm_ampliation_le _
      _ = ‖ψ‖ * ‖z‖ := mul_comm _ _
  have hA_apply : ∀ z : M, A z = lp.ampliation ℕ 2 (z : H →L[ℂ] H) ψ := fun _ ↦ rfl
  have hTA : ∃ C, ∀ z : M, ‖T_L z‖ ≤ C * ‖A z‖ := ⟨1, fun z ↦ by rw [one_mul]; exact hψ z⟩
  let W : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] K := T_L.factorThru A
  have hWA : ∀ z : M, W (A z) = L z Ω := ContinuousLinearMap.factorThru_apply_apply hTA
  have hinter_W : ∀ x : M, W ∘L lp.ampliation ℕ 2 (x : H →L[ℂ] H) = L x ∘L W := fun x ↦ by
    have h_range : ∀ z : M, (W ∘L lp.ampliation ℕ 2 (x : H →L[ℂ] H)) (A z) =
        (L x ∘L W) (A z) := fun z ↦ by
      have hAz : lp.ampliation ℕ 2 (x : H →L[ℂ] H) (A z) = A (x * z) := by
        rw [hA_apply, hA_apply, ← mul_apply_eq_comp, ← lp.ampliation_mul]; rfl
      simp only [ContinuousLinearMap.comp_apply, hAz, hWA, map_mul, mul_apply_eq_comp]
    have h_clos : ∀ y ∈ A.range.topologicalClosure,
        (W ∘L lp.ampliation ℕ 2 (x : H →L[ℂ] H)) y = (L x ∘L W) y := fun y hy ↦
      closure_minimal (s := (A.range : Set _)) (by rintro _ ⟨z, rfl⟩; exact h_range z)
        (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
        (show y ∈ closure (A.range : Set _) from hy)
    have h_orth : ∀ y ∈ A.rangeᗮ,
        (W ∘L lp.ampliation ℕ 2 (x : H →L[ℂ] H)) y = (L x ∘L W) y := fun y hy ↦ by
      have hxy : lp.ampliation ℕ 2 (x : H →L[ℂ] H) y ∈ A.rangeᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨z, rfl⟩
        change ⟪A z, lp.ampliation ℕ 2 (x : H →L[ℂ] H) y⟫_ℂ = 0
        rw [← ContinuousLinearMap.adjoint_inner_left, lp.adjoint_ampliation,
          ← ContinuousLinearMap.star_eq_adjoint]
        have hAz : lp.ampliation ℕ 2 (star (x : H →L[ℂ] H)) (A z) = A (star x * z) := by
          rw [hA_apply, hA_apply, ← mul_apply_eq_comp, ← lp.ampliation_mul]; rfl
        rw [hAz]
        have hy' := hy
        rw [Submodule.mem_orthogonal] at hy'
        exact hy' _ ⟨star x * z, rfl⟩
      calc (W ∘L lp.ampliation ℕ 2 (x : H →L[ℂ] H)) y
          = W (lp.ampliation ℕ 2 (x : H →L[ℂ] H) y) := rfl
        _ = 0 := ContinuousLinearMap.factorThru_apply_of_mem_orthogonal hxy
        _ = L x (W y) := by
            rw [ContinuousLinearMap.factorThru_apply_of_mem_orthogonal hy, map_zero]
        _ = (L x ∘L W) y := rfl
    ext v
    let S₀ := A.range.topologicalClosure
    have hv : v = S₀.starProjection v + (v - S₀.starProjection v) := by abel
    have hv2 : v - S₀.starProjection v ∈ A.rangeᗮ := by
      rw [← Submodule.orthogonal_closure]; exact Submodule.sub_starProjection_mem_orthogonal v
    rw [hv, map_add, map_add, h_clos _ (S₀.starProjection_apply_mem v), h_orth _ hv2]
  have hW_adj_inj : Function.Injective (W†) := fun χ₁ χ₂ h ↦ by
    refine sub_eq_zero.mp (ext_inner_left ℂ fun ξ ↦ ?_)
    rw [inner_zero_right]
    refine hdense.induction ?_
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ξ
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [← hWA z, ← ContinuousLinearMap.adjoint_inner_right, map_sub, h, sub_self,
      inner_zero_right]
  let Vclm := (W†).polarFactor
  have hinter_Wadj : ∀ x : M, lp.ampliation ℕ 2 (x : H →L[ℂ] H) ∘L (W†) =
      (W†) ∘L L x := fun x ↦ by
    ext χ : 1
    refine ext_inner_left ℂ fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left (lp.ampliation ℕ 2 (x : H →L[ℂ] H)),
      lp.adjoint_ampliation, ← ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right W]
    have hw_star := DFunLike.congr_fun (hinter_W (star x)) v
    change W (lp.ampliation ℕ 2 (star (x : H →L[ℂ] H)) v) = L (star x) (W v) at hw_star
    rw [hw_star, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hinter_unitary : ∀ u : unitary M,
      lp.ampliation ℕ 2 ((u : M) : H →L[ℂ] H) ∘L Vclm = Vclm ∘L L (u : M) := fun u ↦ by
    obtain ⟨hl, hr⟩ := Unitary.mem_iff.mp u.property
    let H_amp := lp (fun _ : ℕ ↦ H) 2
    have hu1 : lp.ampliation ℕ 2 ((u : M) : H →L[ℂ] H) ∈ unitary (H_amp →L[ℂ] H_amp) :=
      Unitary.mem_iff.mpr
        ⟨by rw [lp.star_ampliation, ← lp.ampliation_mul]
            change lp.ampliation ℕ 2 ((star (u : M) * u : M) : H →L[ℂ] H) = 1
            rw [hl]; exact lp.ampliation_one,
         by rw [lp.star_ampliation, ← lp.ampliation_mul]
            change lp.ampliation ℕ 2 (((u : M) * star (u : M) : M) : H →L[ℂ] H) = 1
            rw [hr]; exact lp.ampliation_one⟩
    have hu2 : L (u : M) ∈ unitary (K →L[ℂ] K) :=
      Unitary.mem_iff.mpr ⟨by rw [← map_star, ← map_mul, hl, map_one],
                           by rw [← map_star, ← map_mul, hr, map_one]⟩
    let e₁ : H_amp ≃ₗᵢ[ℂ] H_amp := Unitary.linearIsometryEquiv ⟨_, hu1⟩
    let e₂ : K ≃ₗᵢ[ℂ] K := Unitary.linearIsometryEquiv ⟨_, hu2⟩
    have hconj_W : (e₁ : H_amp →L[ℂ] H_amp) ∘L (W†) ∘L (e₂.symm : K →L[ℂ] K) = W† := by
      have he1 : (e₁ : H_amp →L[ℂ] H_amp) = lp.ampliation ℕ 2 ((u : M) : H →L[ℂ] H) := rfl
      have he2 : (e₂.symm : K →L[ℂ] K) = L (star (u : M)) := by rw [map_star]; rfl
      rw [he1, he2, ← ContinuousLinearMap.comp_assoc, hinter_Wadj (u : M),
        ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def (L (u : M)), ← map_mul, hr,
        map_one]
      ext χ : 1; simp
    have hp := ContinuousLinearMap.polarFactor_conj e₁ e₂ (W†)
    rw [hconj_W] at hp
    calc lp.ampliation ℕ 2 ((u : M) : H →L[ℂ] H) ∘L Vclm
        = ((e₁ : H_amp →L[ℂ] H_amp) ∘L Vclm ∘L (e₂.symm : K →L[ℂ] K)) ∘L
            (e₂ : K →L[ℂ] K) := by
          ext χ : 1; simp [ContinuousLinearMap.comp_apply]; rfl
      _ = Vclm ∘L L (u : M) := by rw [← hp]; rfl
  refine ⟨{ toLinearMap := Vclm.toLinearMap
            norm_map' := (W†).norm_polarFactor_apply_of_injective hW_adj_inj }, fun x χ ↦ ?_⟩
  obtain ⟨u, c, hx_eq, -⟩ := CStarAlgebra.exists_sum_four_unitary x
  have hx_coe : (x : H →L[ℂ] H) = ∑ i, c i • ((u i : M) : H →L[ℂ] H) := by
    simpa using congrArg Subtype.val hx_eq
  have hinter_u : ∀ i,
      lp.ampliation ℕ 2 ((u i : M) : H →L[ℂ] H) (Vclm χ) = Vclm (L (u i : M) χ) :=
    fun i ↦ DFunLike.congr_fun (hinter_unitary (u i)) χ
  change lp.ampliation ℕ 2 (x : H →L[ℂ] H) (Vclm χ) = Vclm (L x χ)
  rw [hx_coe, hx_eq]
  simp only [map_sum, map_smul, sum_apply, smul_apply, hinter_u]

/-- Every matrix-coefficient functional `x ↦ ⟪χ₁, L x χ₂⟫_ℂ` of a cyclic GNS representation
`(K, L, Ω)` of an ultraweakly continuous positive linear functional `τ : M →ₚ[ℂ] ℂ` is ultraweakly
continuous on all of `M`. -/
theorem continuous_ultraweak_inner_rep {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    (hτ : M.IsUltraweakContinuousFunctional τ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (χ₁ χ₂ : K) :
    M.IsUltraweakContinuousFunctional (fun x ↦ ⟪χ₁, L x χ₂⟫_ℂ) := by
  obtain ⟨V, hV⟩ := exists_ampliation_intertwining τ hτ L Ω hinner hdense
  have hcont : Continuous (fun x : Ultraweak M ↦
      ⟪V χ₁, lp.ampliation ℕ 2 (x.toElem : H →L[ℂ] H) (V χ₂)⟫_ℂ) :=
    (ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply (V χ₂) (V χ₁)).comp
      Ultraweak.isInducing_toUltraweakCLM.continuous
  exact hcont.congr fun x ↦ by rw [hV x.toElem χ₂, V.inner_map_map]

/-- Bicommutant identity `L(M)'' = L(M)` for any cyclic GNS representation `(K, L, Ω)` of an
ultraweakly continuous faithful positive linear functional `τ : M →ₚ[ℂ] ℂ`. -/
theorem leftRep_double_commutant_of_isUltraweakContinuousFunctional
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hfaith : τ.IsFaithful) (hτ : M.IsUltraweakContinuousFunctional τ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) :
    (L.range : Set (K →L[ℂ] K)).centralizer.centralizer = (L.range : Set (K →L[ℂ] K)) := by
  have hL_inj : Function.Injective L := fun x y hxy ↦ by
    have hsub : L (x - y) Ω = 0 := by rw [map_sub, hxy, sub_self, zero_apply]
    have h0 : τ (star (x - y) * (x - y)) = 0 := by
      rw [← hinner (x - y) (x - y), hsub, inner_zero_left]
    exact sub_eq_zero.mp (hfaith (x - y) h0)
  have hL_norm : ∀ a : M, ‖L a‖ = ‖a‖ := NonUnitalStarAlgHom.norm_map L hL_inj
  let S : StarSubalgebra ℂ (K →L[ℂ] K) := L.range
  let B_wot : Set (H →WOT[ℂ] H) :=
    ContinuousLinearMapWOT.ofCLM '' ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)
  have hB_cpt : IsCompact B_wot := M.isCompact_image_ofCLM_inter_closedBall 0 1
  let B_uw : Set (ContinuousLinearMapUltraweak ℂ H H) :=
    ContinuousLinearMapUltraweak.ofCLM '' ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)
  have hB_norm : ∀ A ∈ B_uw, ‖A.toCLM‖ ≤ 1 := by
    rintro _ ⟨_, ⟨_, hb⟩, rfl⟩
    rwa [Metric.mem_closedBall, dist_zero_right] at hb
  have hind_wot := ContinuousLinearMapUltraweak.isInducing_restrict_toWOT hB_norm
  let f_uw : B_uw → (K →WOT[ℂ] K) := fun A ↦
    have hmemM : A.val.toCLM ∈ M := by
        rcases A.property with ⟨T₀, ⟨hM, _⟩, hA⟩; simpa [← hA] using hM
    ContinuousLinearMapWOT.ofCLM (L ⟨A.val.toCLM, hmemM⟩)
  have hf_cont : Continuous f_uw := by
    refine ContinuousLinearMapWOT.continuous_iff.mpr fun χ₂ χ₁ ↦ ?_
    have hsub : Continuous (fun A : B_uw ↦ Ultraweak.ofElem
        (⟨A.val.toCLM, by rcases A.property with ⟨T₀, ⟨hM, _⟩, hA⟩; simpa [← hA] using hM⟩ : M)) :=
      Ultraweak.isInducing_toUltraweakCLM.continuous_iff.mpr continuous_subtypeVal
    exact (continuous_ultraweak_inner_rep τ hτ L Ω hinner hdense χ₁ χ₂).comp hsub
  let g_wot : B_uw → B_wot := fun A ↦
    ⟨ContinuousLinearMapWOT.ofCLM A.val.toCLM, by
      rcases A.property with ⟨T₀, hT₀, hA⟩; exact ⟨T₀, hT₀, by simp [← hA]⟩⟩
  have hg_bij : Function.Bijective g_wot :=
    ⟨fun _ _ h ↦ Subtype.ext (ContinuousLinearMapUltraweak.toCLM_injective
      (ContinuousLinearMapWOT.ofCLM_injective (Subtype.ext_iff.mp h))),
     by rintro ⟨_, T₀, hT₀, rfl⟩; exact ⟨⟨.ofCLM T₀, T₀, hT₀, rfl⟩, rfl⟩⟩
  have hg_ind : IsInducing g_wot := by
    rw [isInducing_iff_nhds]; intro A
    rw [isInducing_iff_nhds.mp hind_wot A,
      isInducing_iff_nhds.mp (IsInducing.subtypeVal (t := B_wot)) (g_wot A), Filter.comap_comap]
    rfl
  have hB_uw_cpt : IsCompact (Set.univ : Set B_uw) := by
    have : CompactSpace B_wot := isCompact_iff_compactSpace.mp hB_cpt
    have hce : IsClosedEmbedding g_wot :=
      ⟨⟨hg_ind, hg_bij.1⟩, hg_bij.2.range_eq.symm ▸ isClosed_univ⟩
    have : CompactSpace B_uw := hce.compactSpace
    exact isCompact_univ
  have himg_eq : ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1) = f_uw '' Set.univ := by
    ext Y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_univ, true_and,
      Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨x, rfl⟩, hx⟩, rfl⟩
      change ‖L x‖ ≤ 1 at hx
      rw [hL_norm] at hx
      have hx_ball : (x : H →L[ℂ] H) ∈ Metric.closedBall 0 1 := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      exact ⟨⟨.ofCLM x.val, x.val, ⟨x.property, hx_ball⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨_, T₀, ⟨hM, hn⟩, rfl⟩, rfl⟩
      have hn' : ‖(⟨T₀, hM⟩ : M)‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hn
      exact ⟨L ⟨T₀, hM⟩, ⟨⟨⟨T₀, hM⟩, rfl⟩, by rw [hL_norm]; exact hn'⟩, rfl⟩
  have hclosed_ball : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1)) :=
    himg_eq ▸ (hB_uw_cpt.image hf_cont).isClosed
  have hball_eq : ((S : Set (K →L[ℂ] K)).centralizer.centralizer ∩ Metric.closedBall 0 1) =
      ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1) := by
    have hcl := S.closure_image_ofCLM_inter_closedBall 1
    rw [hclosed_ball.closure_eq] at hcl
    exact (Set.image_injective.mpr ContinuousLinearMapWOT.ofCLM_injective) hcl.symm
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro T hT
  let r : ℝ := ‖T‖ + 1
  have hr : 0 < r := by positivity
  let rc : ℂ := r
  have hrc : rc ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let T₁ : K →L[ℂ] K := rc⁻¹ • T
  have hT₁_cc : T₁ ∈ (S : Set (K →L[ℂ] K)).centralizer.centralizer := fun W hW ↦ by
    simp only [T₁, smul_mul_assoc, mul_smul_comm, hT W hW]
  have hT₁_ball : T₁ ∈ Metric.closedBall (0 : K →L[ℂ] K) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
    linarith
  have hT₁_mem : T₁ ∈ S := (hball_eq ▸ Set.mem_inter hT₁_cc hT₁_ball).1
  have hT_eq : T = rc • T₁ := by
    dsimp [T₁]
    rw [smul_smul, mul_inv_cancel₀ hrc, one_smul]
  rw [hT_eq]
  exact SMulMemClass.smul_mem _ hT₁_mem

/-- **Tomita's bounded commutation theorem for ultraweakly continuous faithful tracial states**:
for any standard representation `(K, L, J, R, Ω)` of an ultraweakly continuous faithful tracial
state `τ : M →ₚ[ℂ] ℂ`, every bounded operator `T ∈ B(K)` commuting with `R b` for all `b : M`
belongs to `L(M)` for a unique element `a : M`. -/
theorem mem_range_of_commute_rightRep_of_isUltraweakContinuousFunctional
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (htr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ : M.IsUltraweakContinuousFunctional τ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : M → (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω))
    (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ a : M, ∀ ξ : K, R a ξ = J (L (star a) (J ξ)))
    {T : K →L[ℂ] K} (hT : ∀ b : M, Commute T (R b)) :
    ∃! a : M, L a = T := by
  have hJ_inv : ∀ ξ : K, J (J ξ) = ξ := fun ξ ↦ by
    refine hdense.induction ?_
      (isClosed_eq (J.continuous.comp J.continuous) continuous_id) ξ
    rintro _ ⟨a, rfl⟩
    rw [hJ_L, hJ_L, star_star]
  have hJ_inner : ∀ ξ η : K, ⟪J ξ, J η⟫_ℂ = ⟪η, ξ⟫_ℂ := fun ξ η ↦ by
    refine hdense.induction ?_
      (isClosed_eq (J.continuous.inner continuous_const) (continuous_const.inner continuous_id)) ξ
    rintro _ ⟨a, rfl⟩
    refine hdense.induction ?_
      (isClosed_eq (continuous_const.inner J.continuous) (continuous_id.inner continuous_const)) η
    rintro _ ⟨b, rfl⟩
    rw [hJ_L, hJ_L, hinner, hinner, star_star, htr.map_mul_comm]
  have hR_L : ∀ a b : M, R a (L b Ω) = L (b * a) Ω := fun a b ↦ by
    rw [hR_def, hJ_L, ← mul_apply_eq_comp, ← map_mul, hJ_L, star_mul, star_star, star_star]
  have hR_Ω : ∀ a : M, R a Ω = L a Ω := fun a ↦ by simpa [map_one] using hR_L a 1
  have hR_star : ∀ a : M, R (star a) = star (R a) := fun a ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    calc ⟪R (star a) ξ, η⟫_ℂ
        = ⟪J η, L a (J ξ)⟫_ℂ := by rw [hR_def, star_star, ← hJ_inner, hJ_inv]
      _ = ⟪L (star a) (J η), J ξ⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star]
      _ = ⟪ξ, R a η⟫_ℂ := by rw [hR_def, ← hJ_inner, hJ_inv]
  have hcomm_LR : ∀ a b : M, Commute (L a) (R b) := fun a b ↦ by
    rw [commute_iff_eq]; ext ξ
    refine hdense.induction ?_ (isClosed_eq (L a * R b).continuous (R b * L a).continuous) ξ
    rintro _ ⟨c, rfl⟩
    change L a (R b (L c Ω)) = R b (L a (L c Ω))
    rw [hR_L, show L a (L (c * b) Ω) = L (a * (c * b)) Ω by rw [map_mul L a (c * b)]; rfl,
      show L a (L c Ω) = L (a * c) Ω by rw [map_mul L a c]; rfl, hR_L, mul_assoc]
  have hJ_fix_R : ∀ A : K →L[ℂ] K, IsSelfAdjoint A → (∀ b : M, Commute A (R b)) →
      J (A Ω) = A Ω := fun A hAsa hAR ↦ by
    refine ext_inner_right ℂ fun ξ ↦ ?_
    refine hdense.induction ?_
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ξ
    rintro _ ⟨a, rfl⟩
    calc ⟪J (A Ω), L a Ω⟫_ℂ = ⟪R (star a) Ω, A Ω⟫_ℂ := by rw [← hJ_inner, hJ_inv, hJ_L, hR_Ω]
      _ = ⟪Ω, A (R a Ω)⟫_ℂ := by
          rw [hR_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          have hc := DFunLike.congr_fun (hAR a).eq Ω
          simpa [mul_apply_eq_comp] using congrArg (fun v ↦ ⟪Ω, v⟫_ℂ) hc.symm
      _ = ⟪A Ω, L a Ω⟫_ℂ := by
          rw [hR_Ω, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, hAsa.star_eq]
  have hJ_fix_L : ∀ B : K →L[ℂ] K, IsSelfAdjoint B → (∀ a : M, Commute B (L a)) →
      J (B Ω) = B Ω := fun B hBsa hBL ↦ by
    refine ext_inner_right ℂ fun ξ ↦ ?_
    refine hdense.induction ?_
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ξ
    rintro _ ⟨a, rfl⟩
    calc ⟪J (B Ω), L a Ω⟫_ℂ = ⟪L (star a) Ω, B Ω⟫_ℂ := by rw [← hJ_inner, hJ_inv, hJ_L]
      _ = ⟪Ω, B (L a Ω)⟫_ℂ := by
          rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          have hc := DFunLike.congr_fun (hBL a).eq Ω
          simpa [mul_apply_eq_comp] using congrArg (fun v ↦ ⟪Ω, v⟫_ℂ) hc.symm
      _ = ⟪B Ω, L a Ω⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hBsa.star_eq]
  have hcomm_vec_sa : ∀ A B : K →L[ℂ] K, IsSelfAdjoint A → IsSelfAdjoint B →
      (∀ b : M, Commute A (R b)) → (∀ a : M, Commute B (L a)) → B (A Ω) = A (B Ω) := by
    intro A B hAsa hBsa hAR hBL
    refine ext_inner_right ℂ fun ξ ↦ ?_
    refine hdense.induction ?_
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ξ
    rintro _ ⟨a, rfl⟩
    calc ⟪B (A Ω), L a Ω⟫_ℂ
        = ⟪A Ω, L a (B Ω)⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
              hBsa.star_eq]
            have hc := DFunLike.congr_fun (hBL a).eq Ω
            simpa [mul_apply_eq_comp] using congrArg (fun v ↦ ⟪A Ω, v⟫_ℂ) hc
      _ = ⟪R (star a) (B Ω), A Ω⟫_ℂ := by
            rw [← hJ_inner, hJ_fix_R A hAsa hAR, hR_def, star_star, hJ_fix_L B hBsa hBL]
      _ = ⟪A (B Ω), L a Ω⟫_ℂ := by
            rw [hR_star, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
            have hc := DFunLike.congr_fun (hAR a).eq Ω
            have hc' : ⟪B Ω, R a (A Ω)⟫_ℂ = ⟪B Ω, A (R a Ω)⟫_ℂ := by
              simpa [mul_apply_eq_comp] using congrArg (fun v ↦ ⟪B Ω, v⟫_ℂ) hc.symm
            rw [hc', hR_Ω, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, hAsa.star_eq]
  let half : ℂ := (2 : ℂ)⁻¹
  have hhalf_conj : starRingEnd ℂ half = half := by dsimp [half]; rw [map_inv₀, map_ofNat]
  have hsplit_sa : ∀ X : K →L[ℂ] K,
      ∃ X₁ X₂ : K →L[ℂ] K, IsSelfAdjoint X₁ ∧ IsSelfAdjoint X₂ ∧
        X₁ = half • (X + star X) ∧ X₂ = (-(half * Complex.I)) • (X - star X) ∧
        X = X₁ + Complex.I • X₂ := fun X ↦ by
    refine ⟨half • (X + star X), (-(half * Complex.I)) • (X - star X), ?_, ?_, rfl, rfl, ?_⟩
    · rw [IsSelfAdjoint, star_smul, RCLike.star_def, hhalf_conj, star_add, star_star, add_comm]
    · rw [IsSelfAdjoint, star_smul, RCLike.star_def, map_neg, map_mul, hhalf_conj,
        Complex.conj_I, star_sub, star_star, mul_neg, neg_neg, neg_smul, ← smul_neg, neg_sub]
    · have hc : Complex.I * (-(half * Complex.I)) = half := by
        rw [mul_neg, ← mul_assoc, mul_comm Complex.I half, mul_assoc, Complex.I_mul_I, mul_neg_one,
          neg_neg]
      have hh : half + half = 1 := by norm_num [half]
      calc X = (half + half) • X := by rw [hh, one_smul]
        _ = half • X + half • star X + (half • X - half • star X) := by rw [add_smul]; abel
        _ = half • (X + star X) + Complex.I • ((-(half * Complex.I)) • (X - star X)) := by
            rw [smul_smul, hc, smul_add, smul_sub]
  have hcomm_vec : ∀ A B : K →L[ℂ] K,
      (∀ b : M, Commute A (R b)) → (∀ a : M, Commute B (L a)) → B (A Ω) = A (B Ω) := by
    intro A B hAR hBL
    have hAR_star : ∀ b : M, Commute (star A) (R b) := fun b ↦ by
      have h := congrArg star (hAR (star b)).eq
      simpa [commute_iff_eq, star_mul, hR_star] using h.symm
    have hBL_star : ∀ a : M, Commute (star B) (L a) := fun a ↦ by
      have h := congrArg star (hBL (star a)).eq
      simpa [commute_iff_eq, star_mul, map_star] using h.symm
    obtain ⟨A₁, A₂, hA₁_sa, hA₂_sa, hA₁_def, hA₂_def, hA_eq⟩ := hsplit_sa A
    obtain ⟨B₁, B₂, hB₁_sa, hB₂_sa, hB₁_def, hB₂_def, hB_eq⟩ := hsplit_sa B
    have hA₁R : ∀ b : M, Commute A₁ (R b) := fun b ↦
      hA₁_def ▸ ((hAR b).add_left (hAR_star b)).smul_left _
    have hA₂R : ∀ b : M, Commute A₂ (R b) := fun b ↦
      hA₂_def ▸ ((hAR b).sub_left (hAR_star b)).smul_left _
    have hB₁L : ∀ a : M, Commute B₁ (L a) := fun a ↦
      hB₁_def ▸ ((hBL a).add_left (hBL_star a)).smul_left _
    have hB₂L : ∀ a : M, Commute B₂ (L a) := fun a ↦
      hB₂_def ▸ ((hBL a).sub_left (hBL_star a)).smul_left _
    rw [hA_eq, hB_eq]
    simp only [add_apply, smul_apply, map_add, map_smul,
      hcomm_vec_sa A₁ B₁ hA₁_sa hB₁_sa hA₁R hB₁L,
      hcomm_vec_sa A₁ B₂ hA₁_sa hB₂_sa hA₁R hB₂L,
      hcomm_vec_sa A₂ B₁ hA₂_sa hB₁_sa hA₂R hB₁L,
      hcomm_vec_sa A₂ B₂ hA₂_sa hB₂_sa hA₂R hB₂L]
    module
  have hT_cc : T ∈ (L.range : Set (K →L[ℂ] K)).centralizer.centralizer := by
    intro B hB
    have hBL : ∀ a : M, Commute B (L a) := fun a ↦ (hB (L a) ⟨a, rfl⟩).symm
    ext ξ
    refine hdense.induction ?_ (isClosed_eq (B * T).continuous (T * B).continuous) ξ
    rintro _ ⟨b, rfl⟩
    have hvec := hcomm_vec (T * L b) B (fun c ↦ (hT c).mul_left (hcomm_LR b c)) hBL
    have hBb := DFunLike.congr_fun (hBL b).eq Ω
    simp only [mul_apply_eq_comp] at hvec hBb ⊢
    calc B (T (L b Ω)) = T (L b (B Ω)) := hvec
      _ = T (B (L b Ω)) := by rw [← hBb]
  rw [leftRep_double_commutant_of_isUltraweakContinuousFunctional hfaith hτ L Ω hinner hdense]
    at hT_cc
  rcases hT_cc with ⟨a, ha⟩
  change L a = T at ha
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  change L b = T at hb
  have hsub : L (b - a) Ω = 0 := by rw [map_sub, hb, ha, sub_self, zero_apply]
  have h0 : τ (star (b - a) * (b - a)) = 0 := by
    rw [← hinner (b - a) (b - a), hsub, inner_zero_left]
  exact sub_eq_zero.mp (hfaith (b - a) h0)

end UltraweakAndTomita

section SubdiagonalDefsAndBimodule

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every positive linear map between $C^*$-algebras over `ℂ` commutes with `star`. -/
theorem _root_.PositiveLinearMap.map_star_cstar {A₁ A₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (f : A₁ →ₚ[ℂ] A₂) (x : A₁) :
    f (star x) = star (f x) := by
  obtain ⟨y, hy, -, rfl⟩ := CStarAlgebra.exists_sum_four_nonneg x
  simp only [star_sum, star_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(IsSelfAdjoint.of_nonneg (hy i)).star_eq,
    (IsSelfAdjoint.of_nonneg (map_nonneg f (hy i))).star_eq]

/-- A positive linear map `Φ : M →ₚ[ℂ] M` on a concrete von Neumann algebra `M` is a *faithful
normal projection* if `Φ 1 = 1`, `Φ ∘ Φ = Φ`, `Φ (star x * x) = 0 → x = 0`, and `Φ` is
ultraweakly continuous on `M`. -/
def IsFaithfulNormalProjection (M : VonNeumannAlgebra H) (Φ : M →ₚ[ℂ] M) : Prop :=
  Φ 1 = 1 ∧
    (∀ x : M, Φ (Φ x) = Φ x) ∧
    (∀ x : M, Φ (star x * x) = 0 → x = 0) ∧
    Continuous (fun x : Ultraweak M ↦ Ultraweak.ofElem (Φ x.toElem))

theorem isFaithfulNormalProjection_def (M : VonNeumannAlgebra H) (Φ : M →ₚ[ℂ] M) :
    M.IsFaithfulNormalProjection Φ =
      (Φ 1 = 1 ∧
        (∀ x : M, Φ (Φ x) = Φ x) ∧
        (∀ x : M, Φ (star x * x) = 0 → x = 0) ∧
        Continuous (fun x : Ultraweak M ↦ Ultraweak.ofElem (Φ x.toElem))) :=
  rfl

@[simp, grind =]
theorem isFaithfulNormalProjection_iff {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M} :
    M.IsFaithfulNormalProjection Φ ↔
      Φ 1 = 1 ∧
        (∀ x : M, Φ (Φ x) = Φ x) ∧
        (∀ x : M, Φ (star x * x) = 0 → x = 0) ∧
        Continuous (fun x : Ultraweak M ↦ Ultraweak.ofElem (Φ x.toElem)) :=
  Iff.rfl

/-- Push a $C^*$-conditional expectation `Φ : M → D` along `inclusion hD` forward to an ambient
positive linear map `M →ₚ[ℂ] M`. -/
noncomputable def expectationToPositiveLinearMap {M D : VonNeumannAlgebra H} (hD : D ≤ M)
    (Φ : CStarConditionalExpectation (inclusion hD)) : M →ₚ[ℂ] M :=
  PositiveLinearMap.mk₀ ((inclusion hD).toLinearMap.comp Φ.toLinearMap) fun x hx ↦ by
    have hy : 0 ≤ Φ x := map_nonneg Φ hx
    have hsq : Φ x = star (CFC.sqrt (Φ x)) * CFC.sqrt (Φ x) := by
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (Φ x))).star_eq,
        CFC.sqrt_mul_sqrt_self (Φ x)]
    change 0 ≤ inclusion hD (Φ x)
    rw [hsq, map_mul, map_star]
    exact star_mul_self_nonneg _

@[simp]
theorem expectationToPositiveLinearMap_apply {M D : VonNeumannAlgebra H} (hD : D ≤ M)
    (Φ : CStarConditionalExpectation (inclusion hD)) (x : M) :
    expectationToPositiveLinearMap hD Φ x = inclusion hD (Φ x) :=
  rfl

/-- Every faithful ultraweakly continuous $C^*$-conditional expectation `Φ` onto a von Neumann
subalgebra `D ≤ M` induces an `IsFaithfulNormalProjection` on `M`. -/
theorem IsFaithfulNormalProjection.of_isUltraweakContinuousExpectation
    {M D : VonNeumannAlgebra H} (hD : D ≤ M)
    (Φ : CStarConditionalExpectation (inclusion hD))
    (hfaith : Φ.IsFaithful) (hcont : M.IsUltraweakContinuousExpectation hD Φ) :
    M.IsFaithfulNormalProjection (expectationToPositiveLinearMap hD Φ) := by
  refine ⟨by simp, fun x ↦ by simp, fun x hx ↦ ?_, hcont⟩
  apply hfaith x
  have hinj : Function.Injective (inclusion hD) := fun a b hab ↦
    Subtype.ext (congrArg (Subtype.val : M → _) hab)
  exact hinj (by simpa using hx)

/-- Bridge from an ambient ultraweakly continuous functional `F : (H →L[ℂ] H) → ℂ` restricting to
`f : M → ℂ` on `M` to `IsUltraweakContinuousFunctional`. -/
theorem IsUltraweakContinuousFunctional.of_ambientUltraweak {M : VonNeumannAlgebra H}
    {f : M → ℂ} (F : (H →L[ℂ] H) → ℂ)
    (hF : Continuous (fun A : ContinuousLinearMapUltraweak ℂ H H ↦ F A.toCLM))
    (hres : ∀ x : M, f x = F (x : H →L[ℂ] H)) :
    M.IsUltraweakContinuousFunctional f := by
  have hcomp : Continuous (fun u : Ultraweak M ↦ F (u.toElem : H →L[ℂ] H)) :=
    hF.comp (Ultraweak.isInducing_toUltraweakCLM (M := M)).continuous
  exact hcomp.congr fun u ↦ (hres u.toElem).symm

/-- Bridge from an ambient ultraweakly continuous map `Ψ : (H →L[ℂ] H) → (H →L[ℂ] H)` restricting to
a unital idempotent faithful positive map `Φ : M →ₚ[ℂ] M` to `IsFaithfulNormalProjection`. -/
theorem IsFaithfulNormalProjection.of_ambientUltraweak {M : VonNeumannAlgebra H}
    {Φ : M →ₚ[ℂ] M} (Ψ : (H →L[ℂ] H) → (H →L[ℂ] H))
    (h1 : Φ 1 = 1) (hidem : ∀ x : M, Φ (Φ x) = Φ x)
    (hfaith : ∀ x : M, Φ (star x * x) = 0 → x = 0)
    (hΨ : Continuous (fun A : ContinuousLinearMapUltraweak ℂ H H ↦
      ContinuousLinearMapUltraweak.ofCLM (Ψ A.toCLM)))
    (hres : ∀ x : M, (Φ x : H →L[ℂ] H) = Ψ (x : H →L[ℂ] H)) :
    M.IsFaithfulNormalProjection Φ := by
  refine ⟨h1, hidem, hfaith,
    (Ultraweak.isInducing_toUltraweakCLM (M := M)).continuous_iff.mpr ?_⟩
  have hcomp : Continuous (fun u : Ultraweak M ↦
      ContinuousLinearMapUltraweak.ofCLM (Ψ (u.toElem : H →L[ℂ] H))) :=
    hΨ.comp (Ultraweak.isInducing_toUltraweakCLM (M := M)).continuous
  refine hcomp.congr fun u ↦ ?_
  change ContinuousLinearMapUltraweak.ofCLM (Ψ (u.toElem : H →L[ℂ] H)) =
    ContinuousLinearMapUltraweak.ofCLM (Φ u.toElem : H →L[ℂ] H)
  rw [hres]

/-- A unital subalgebra `A : Subalgebra ℂ M` is a *subdiagonal algebra* in `M` with respect to a
faithful normal projection `Φ : M →ₚ[ℂ] M` if:
1. `Φ` is a faithful normal projection on `M`,
2. `A + star A` is ultraweakly dense in `M`,
3. `Φ` is multiplicative on `A`: `Φ (a * b) = Φ a * Φ b` for all `a, b ∈ A`,
4. `Φ` maps `A` into the diagonal `A ∩ star A`: `Φ a ∈ A` and `star (Φ a) ∈ A` for all `a ∈ A`. -/
def IsSubdiagonalAlgebra (M : VonNeumannAlgebra H) (Φ : M →ₚ[ℂ] M)
    (A : Subalgebra ℂ M) : Prop :=
  M.IsFaithfulNormalProjection Φ ∧
    M.IsUltraweakDense {x : M | ∃ a ∈ A, ∃ b ∈ A, a + star b = x} ∧
    (∀ a ∈ A, ∀ b ∈ A, Φ (a * b) = Φ a * Φ b) ∧
    ∀ a ∈ A, Φ a ∈ A ∧ star (Φ a) ∈ A

theorem isSubdiagonalAlgebra_def (M : VonNeumannAlgebra H) (Φ : M →ₚ[ℂ] M)
    (A : Subalgebra ℂ M) :
    M.IsSubdiagonalAlgebra Φ A =
      (M.IsFaithfulNormalProjection Φ ∧
        M.IsUltraweakDense {x : M | ∃ a ∈ A, ∃ b ∈ A, a + star b = x} ∧
        (∀ a ∈ A, ∀ b ∈ A, Φ (a * b) = Φ a * Φ b) ∧
        ∀ a ∈ A, Φ a ∈ A ∧ star (Φ a) ∈ A) :=
  rfl

@[simp, grind =]
theorem isSubdiagonalAlgebra_iff {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M}
    {A : Subalgebra ℂ M} :
    M.IsSubdiagonalAlgebra Φ A ↔
      M.IsFaithfulNormalProjection Φ ∧
        M.IsUltraweakDense {x : M | ∃ a ∈ A, ∃ b ∈ A, a + star b = x} ∧
        (∀ a ∈ A, ∀ b ∈ A, Φ (a * b) = Φ a * Φ b) ∧
        ∀ a ∈ A, Φ a ∈ A ∧ star (Φ a) ∈ A :=
  Iff.rfl

/-- A subdiagonal algebra `(M, Φ, A)` is *finite* with respect to `τ : M →ₚ[ℂ] ℂ` if `τ` is a
faithful ultraweakly continuous tracial state on `M` preserving `Φ` (`τ (Φ x) = τ x` for all
`x : M`). -/
def IsFiniteSubdiagonalAlgebra (M : VonNeumannAlgebra H) (Φ : M →ₚ[ℂ] M)
    (τ : M →ₚ[ℂ] ℂ) (A : Subalgebra ℂ M) : Prop :=
  M.IsSubdiagonalAlgebra Φ A ∧
    τ.IsTracialState ∧
    τ.IsFaithful ∧
    M.IsUltraweakContinuousFunctional τ ∧
    ∀ x : M, τ (Φ x) = τ x

theorem isFiniteSubdiagonalAlgebra_def (M : VonNeumannAlgebra H) (Φ : M →ₚ[ℂ] M)
    (τ : M →ₚ[ℂ] ℂ) (A : Subalgebra ℂ M) :
    M.IsFiniteSubdiagonalAlgebra Φ τ A =
      (M.IsSubdiagonalAlgebra Φ A ∧
        τ.IsTracialState ∧
        τ.IsFaithful ∧
        M.IsUltraweakContinuousFunctional τ ∧
        ∀ x : M, τ (Φ x) = τ x) :=
  rfl

@[simp, grind =]
theorem isFiniteSubdiagonalAlgebra_iff {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M}
    {τ : M →ₚ[ℂ] ℂ} {A : Subalgebra ℂ M} :
    M.IsFiniteSubdiagonalAlgebra Φ τ A ↔
      M.IsSubdiagonalAlgebra Φ A ∧
        τ.IsTracialState ∧
        τ.IsFaithful ∧
        M.IsUltraweakContinuousFunctional τ ∧
        ∀ x : M, τ (Φ x) = τ x :=
  Iff.rfl

/-- A subdiagonal algebra `(M, Φ, A)` is *maximal* if every subdiagonal algebra `B` in `M` with
respect to the same projection `Φ` satisfying `A ≤ B` equals `A`. -/
def IsMaximalSubdiagonalAlgebra (M : VonNeumannAlgebra H) (Φ : M →ₚ[ℂ] M)
    (A : Subalgebra ℂ M) : Prop :=
  M.IsSubdiagonalAlgebra Φ A ∧ ∀ B : Subalgebra ℂ M, M.IsSubdiagonalAlgebra Φ B → A ≤ B → B = A

theorem isMaximalSubdiagonalAlgebra_def (M : VonNeumannAlgebra H) (Φ : M →ₚ[ℂ] M)
    (A : Subalgebra ℂ M) :
    M.IsMaximalSubdiagonalAlgebra Φ A =
      (M.IsSubdiagonalAlgebra Φ A ∧
        ∀ B : Subalgebra ℂ M, M.IsSubdiagonalAlgebra Φ B → A ≤ B → B = A) :=
  rfl

@[simp, grind =]
theorem isMaximalSubdiagonalAlgebra_iff {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M}
    {A : Subalgebra ℂ M} :
    M.IsMaximalSubdiagonalAlgebra Φ A ↔
      M.IsSubdiagonalAlgebra Φ A ∧
        ∀ B : Subalgebra ℂ M, M.IsSubdiagonalAlgebra Φ B → A ≤ B → B = A :=
  Iff.rfl

/-- `Φ` fixes every element of the diagonal `A ∩ star A`. -/
theorem IsSubdiagonalAlgebra.apply_eq_self_of_mem_diag {M : VonNeumannAlgebra H}
    {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M} (hA : M.IsSubdiagonalAlgebra Φ A)
    {d : M} (hd : d ∈ A) (hsd : star d ∈ A) :
    Φ d = d := by
  rcases hA with ⟨⟨_, hidem, hfaith, _⟩, _, hmul, hdiag⟩
  have hzA : d - Φ d ∈ A := sub_mem hd (hdiag d hd).1
  have hzsA : star (d - Φ d) ∈ A := by
    rw [star_sub, ← Φ.map_star_cstar]
    exact sub_mem hsd (hdiag (star d) hsd).1
  have hΦz : Φ (d - Φ d) = 0 := by rw [map_sub, hidem, sub_self]
  have hΦsz : Φ (star (d - Φ d)) = 0 := by rw [Φ.map_star_cstar, hΦz, star_zero]
  have hsq : Φ (star (d - Φ d) * (d - Φ d)) = 0 := by
    rw [hmul _ hzsA _ hzA, hΦsz, hΦz, mul_zero]
  exact (sub_eq_zero.mp (hfaith (d - Φ d) hsq)).symm

/-- Left bimodule property over the diagonal `A ∩ star A`: for all `d ∈ A` with `star d ∈ A` and
all `x : M`, `Φ (d * x) = d * Φ x`. -/
theorem IsSubdiagonalAlgebra.map_mul_of_mem_diag_left {M : VonNeumannAlgebra H}
    {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M} (hA : M.IsSubdiagonalAlgebra Φ A)
    {d : M} (hd : d ∈ A) (hsd : star d ∈ A) (x : M) :
    Φ (d * x) = d * Φ x := by
  have hd_fix : Φ d = d := hA.apply_eq_self_of_mem_diag hd hsd
  have hsd_fix : Φ (star d) = star d := hA.apply_eq_self_of_mem_diag hsd (by simpa using hd)
  rcases hA with ⟨⟨_, _, _, hcont⟩, hdense, hmul, _⟩
  let f₁ : Ultraweak M → Ultraweak M :=
    fun u ↦ Ultraweak.ofElem (Φ ((Ultraweak.ofElem d * u).toElem))
  let f₂ : Ultraweak M → Ultraweak M :=
    fun u ↦ Ultraweak.ofElem d * Ultraweak.ofElem (Φ u.toElem)
  have hf₁ : Continuous f₁ := hcont.comp (continuous_const_mul (Ultraweak.ofElem d))
  have hf₂ : Continuous f₂ := (continuous_const_mul (Ultraweak.ofElem d)).comp hcont
  have heq : f₁ (Ultraweak.ofElem x) = f₂ (Ultraweak.ofElem x) := by
    refine hdense.induction (P := fun u ↦ f₁ u = f₂ u) ?_ (isClosed_eq hf₁ hf₂)
      (Ultraweak.ofElem x)
    rintro u ⟨a, ha, b, hb, hab⟩
    apply congrArg Ultraweak.ofElem
    change Φ (d * u.toElem) = d * Φ u.toElem
    rw [← hab]
    have h₁ : Φ (d * a) = d * Φ a := by rw [hmul d hd a ha, hd_fix]
    have h₂ : Φ (d * star b) = d * Φ (star b) := by
      have hb' : Φ (b * star d) = Φ b * star d := by rw [hmul b hb (star d) hsd, hsd_fix]
      calc
        Φ (d * star b) = Φ (star (b * star d)) := by rw [star_mul, star_star]
        _ = star (Φ (b * star d)) := Φ.map_star_cstar _
        _ = star (Φ b * star d) := by rw [hb']
        _ = d * Φ (star b) := by rw [star_mul, star_star, ← Φ.map_star_cstar]
    rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
  exact congrArg Ultraweak.toElem heq

/-- Right bimodule property over the diagonal `A ∩ star A`: for all `d ∈ A` with `star d ∈ A` and
all `x : M`, `Φ (x * d) = Φ x * d`. -/
theorem IsSubdiagonalAlgebra.map_mul_of_mem_diag_right {M : VonNeumannAlgebra H}
    {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M} (hA : M.IsSubdiagonalAlgebra Φ A)
    {d : M} (hd : d ∈ A) (hsd : star d ∈ A) (x : M) :
    Φ (x * d) = Φ x * d := by
  calc
    Φ (x * d) = Φ (star (star d * star x)) := by rw [star_mul, star_star, star_star]
    _ = star (Φ (star d * star x)) := Φ.map_star_cstar _
    _ = star (star d * Φ (star x)) := by
      rw [hA.map_mul_of_mem_diag_left hsd (by simpa using hd) (star x)]
    _ = Φ x * d := by rw [star_mul, star_star, ← Φ.map_star_cstar, star_star]

/-- Every image `Φ x` (`x : M`) belongs to the ultraweak closure of the diagonal
`{d : M | d ∈ A ∧ star d ∈ A}`. -/
theorem IsSubdiagonalAlgebra.apply_mem_ultraweakClosure_diag {M : VonNeumannAlgebra H}
    {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M} (hA : M.IsSubdiagonalAlgebra Φ A) (x : M) :
    Ultraweak.ofElem (Φ x) ∈
      closure (Ultraweak.toElem ⁻¹' {d : M | d ∈ A ∧ star d ∈ A}) := by
  rcases hA with ⟨⟨_, _, _, hcont⟩, hdense, _, hdiag⟩
  let g : Ultraweak M → Ultraweak M := fun u ↦ Ultraweak.ofElem (Φ u.toElem)
  refine hdense.induction
    (P := fun u ↦ g u ∈ closure (Ultraweak.toElem ⁻¹' {d : M | d ∈ A ∧ star d ∈ A}))
    ?_ (isClosed_closure.preimage hcont) (Ultraweak.ofElem x)
  rintro u ⟨a, ha, b, hb, hab⟩
  refine subset_closure ?_
  change Φ u.toElem ∈ A ∧ star (Φ u.toElem) ∈ A
  rw [← hab, map_add, Φ.map_star_cstar]
  exact ⟨add_mem (hdiag a ha).1 (hdiag b hb).2,
    by rw [star_add, star_star]; exact add_mem (hdiag a ha).2 (hdiag b hb).1⟩

/-- Full right conditional-expectation bimodule identity `Φ (x * Φ y) = Φ x * Φ y` for all
`x, y : M`, deduced solely from Arveson's subdiagonal axioms. -/
theorem IsSubdiagonalAlgebra.map_mul_apply_right {M : VonNeumannAlgebra H}
    {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M} (hA : M.IsSubdiagonalAlgebra Φ A) (x y : M) :
    Φ (x * Φ y) = Φ x * Φ y := by
  have hcont := hA.1.2.2.2
  let f₁ : Ultraweak M → Ultraweak M :=
    fun u ↦ Ultraweak.ofElem (Φ ((Ultraweak.ofElem x * u).toElem))
  let f₂ : Ultraweak M → Ultraweak M :=
    fun u ↦ Ultraweak.ofElem (Φ x) * u
  have hf₁ : Continuous f₁ := hcont.comp (continuous_const_mul (Ultraweak.ofElem x))
  have hf₂ : Continuous f₂ := continuous_const_mul (Ultraweak.ofElem (Φ x))
  have hsub : Ultraweak.toElem ⁻¹' {d : M | d ∈ A ∧ star d ∈ A} ⊆ {u | f₁ u = f₂ u} :=
    fun u ⟨hd, hsd⟩ ↦ congrArg Ultraweak.ofElem (hA.map_mul_of_mem_diag_right hd hsd x)
  have hmem := closure_minimal hsub (isClosed_eq hf₁ hf₂) (hA.apply_mem_ultraweakClosure_diag y)
  exact congrArg Ultraweak.toElem hmem

/-- Full left conditional-expectation bimodule identity `Φ (Φ x * y) = Φ x * Φ y` for all
`x, y : M`, deduced solely from Arveson's subdiagonal axioms. -/
theorem IsSubdiagonalAlgebra.map_mul_apply_left {M : VonNeumannAlgebra H}
    {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M} (hA : M.IsSubdiagonalAlgebra Φ A) (x y : M) :
    Φ (Φ x * y) = Φ x * Φ y := by
  have hst : Φ x * y = star (star y * Φ (star x)) := by
    rw [star_mul, star_star, ← Φ.map_star_cstar, star_star]
  calc
    Φ (Φ x * y) = Φ (star (star y * Φ (star x))) := congrArg Φ hst
    _ = star (Φ (star y * Φ (star x))) := Φ.map_star_cstar _
    _ = star (Φ (star y) * Φ (star x)) := by rw [hA.map_mul_apply_right (star y) (star x)]
    _ = Φ x * Φ y := by
      rw [star_mul, ← Φ.map_star_cstar, ← Φ.map_star_cstar, star_star, star_star]

end SubdiagonalDefsAndBimodule

end VonNeumannAlgebra
