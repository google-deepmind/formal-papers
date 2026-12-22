/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FactorTrace
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Standard GNS Representation and Hypertrace for Injective Type $\mathrm{II}_1$ Factors

Given a concrete Type $\mathrm{II}_1$ factor `M : VonNeumannAlgebra H` with normal faithful
tracial state `τ : M →ₚ[ℂ] ℂ`, this file establishes the standard (GNS) von Neumann algebra
representation and constructs a hypertrace on $\mathcal{B}(L^2(M, \tau))$ when `M` is injective.

## Main definitions

* `VonNeumannAlgebra.gnsVonNeumannAlgebra`: the range of `τ.gnsStarAlgHom` as a concrete
  `VonNeumannAlgebra τ.GNS`, proved via WOT-compactness of the unit ball and Kaplansky's density
  theorem.
* `VonNeumannAlgebra.gnsStarAlgEquiv`: the canonical $*$-isomorphism
  `M ≃⋆ₐ[ℂ] gnsVonNeumannAlgebra`.

## Main theorems

* `VonNeumannAlgebra.separableSpace_gns`: separability of `H` implies separability of `τ.GNS`.
* `VonNeumannAlgebra.exists_hypertrace_of_isInjective`: every injective Type $\mathrm{II}_1$ factor
  admits a hypertrace $\Phi : \mathcal{B}(L^2(M, \tau)) \to_{\mathrm{p}} \mathbb{C}$ extending
  $\tau$ and centralizing $\pi_\tau(M)$.
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace InnerProduct ContinuousLinearMap
open TopologicalSpace

namespace VonNeumannAlgebra

section GNSBasics

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Action of the GNS representation on `τ.toGNS b`. -/
theorem gnsStarAlgHom_apply_toGNS (τ : A →ₚ[ℂ] ℂ) (a b : A) :
    τ.gnsStarAlgHom a (τ.toGNS b) = τ.toGNS (a * b) := by
  simp [PositiveLinearMap.toGNS_apply]

/-- Acting on `τ.gnsVector` produces `τ.toGNS a`. -/
theorem gnsStarAlgHom_apply_gnsVector (τ : A →ₚ[ℂ] ℂ) (a : A) :
    τ.gnsStarAlgHom a τ.gnsVector = τ.toGNS a := by
  simp [PositiveLinearMap.toGNS_apply]

/-- Inner product of GNS classes recovers `τ (star a * b)`. -/
theorem inner_toGNS (τ : A →ₚ[ℂ] ℂ) (a b : A) :
    ⟪τ.toGNS a, τ.toGNS b⟫_ℂ = τ (star a * b) := by
  rw [← gnsStarAlgHom_apply_gnsVector τ a, ← gnsStarAlgHom_apply_gnsVector τ b]
  exact τ.inner_gnsStarAlgHom_gnsVector a b

/-- Squared GNS norm equals `τ (star a * a)` in `ℂ`. -/
theorem norm_toGNS_sq (τ : A →ₚ[ℂ] ℂ) (a : A) :
    ((‖τ.toGNS a‖ ^ 2 : ℝ) : ℂ) = τ (star a * a) := by
  rw [← inner_toGNS τ a a, inner_self_eq_norm_sq_to_K]
  exact Complex.ofReal_pow ‖τ.toGNS a‖ 2

/-- Squared GNS norm equals `(τ (star a * a)).re`. -/
theorem norm_toGNS_sq_eq_re (τ : A →ₚ[ℂ] ℂ) (a : A) :
    ‖τ.toGNS a‖ ^ 2 = (τ (star a * a)).re := by
  have h := congrArg Complex.re (norm_toGNS_sq τ a)
  rw [Complex.ofReal_re] at h
  exact h

/-- For a tracial state `τ`, `star` is an isometry on `τ.toGNS`. -/
theorem norm_toGNS_star {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a : A) :
    ‖τ.toGNS (star a)‖ = ‖τ.toGNS a‖ := by
  have hsq : ‖τ.toGNS (star a)‖ ^ 2 = ‖τ.toGNS a‖ ^ 2 := by
    rw [norm_toGNS_sq_eq_re, norm_toGNS_sq_eq_re, star_star, hτ.2 a (star a)]
  nlinarith [norm_nonneg (τ.toGNS (star a)), norm_nonneg (τ.toGNS a)]

/-- For a state `τ`, the GNS norm is bounded by the operator norm. -/
theorem norm_toGNS_le {τ : A →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1) (a : A) :
    ‖τ.toGNS a‖ ≤ ‖a‖ := by
  rw [← gnsStarAlgHom_apply_gnsVector τ a]
  calc ‖τ.gnsStarAlgHom a τ.gnsVector‖
      ≤ ‖τ.gnsStarAlgHom a‖ * ‖τ.gnsVector‖ := (τ.gnsStarAlgHom a).le_opNorm _
    _ = ‖τ.gnsStarAlgHom a‖ := by rw [τ.norm_gnsVector hτ1, mul_one]
    _ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le _ a

/-- Left multiplication bound in GNS norm: `‖[a * b]‖ ≤ ‖a‖ * ‖[b]‖`. -/
theorem norm_toGNS_mul_le_left (τ : A →ₚ[ℂ] ℂ) (a b : A) :
    ‖τ.toGNS (a * b)‖ ≤ ‖a‖ * ‖τ.toGNS b‖ := by
  rw [← gnsStarAlgHom_apply_toGNS]
  exact ((τ.gnsStarAlgHom a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ a) (norm_nonneg _))

/-- Right multiplication bound in GNS norm for a tracial state:
`‖[a * b]‖ ≤ ‖[a]‖ * ‖b‖`. -/
theorem norm_toGNS_mul_le_right {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : A) :
    ‖τ.toGNS (a * b)‖ ≤ ‖τ.toGNS a‖ * ‖b‖ := by
  calc ‖τ.toGNS (a * b)‖ = ‖τ.toGNS (star (a * b))‖ := (norm_toGNS_star hτ _).symm
    _ = ‖τ.toGNS (star b * star a)‖ := by rw [star_mul]
    _ ≤ ‖star b‖ * ‖τ.toGNS (star a)‖ := norm_toGNS_mul_le_left τ (star b) (star a)
    _ = ‖τ.toGNS a‖ * ‖b‖ := by rw [norm_star, norm_toGNS_star hτ, mul_comm]

/-- A faithful positive functional has an injective GNS representation. -/
theorem gnsStarAlgHom_injective {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) :
    Function.Injective τ.gnsStarAlgHom := by
  intro a b hab
  have hsub : τ.gnsStarAlgHom (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hv : τ.toGNS (a - b) = 0 := by
    rw [← gnsStarAlgHom_apply_gnsVector τ (a - b), hsub, zero_apply]
  have hsq : τ (star (a - b) * (a - b)) = 0 := by
    rw [← norm_toGNS_sq τ (a - b), hv, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
  exact sub_eq_zero.mp (hfaith (a - b) hsq)

/-- A faithful GNS representation is isometric. -/
theorem isometry_gnsStarAlgHom {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) :
    Isometry τ.gnsStarAlgHom :=
  NonUnitalStarAlgHom.isometry τ.gnsStarAlgHom (gnsStarAlgHom_injective hfaith)

/-- A faithful GNS representation preserves the operator norm. -/
theorem norm_gnsStarAlgHom {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) (a : A) :
    ‖τ.gnsStarAlgHom a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map τ.gnsStarAlgHom (gnsStarAlgHom_injective hfaith) a

end GNSBasics

section GNSVonNeumannAlgebra

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {M : VonNeumannAlgebra H}

private lemma continuous_wot_left_right_mul (A B : H →L[ℂ] H) :
    Continuous (fun T : H →WOT[ℂ] H ↦
      ContinuousLinearMapWOT.ofCLM (A * ContinuousLinearMapWOT.toCLM T * B)) := by
  refine ContinuousLinearMapWOT.continuous_of_dual_apply_continuous fun x y ↦ ?_
  set u : H := (InnerProductSpace.toDual ℂ H).symm y
  have hrewrite : (fun T : H →WOT[ℂ] H ↦
      y ((ContinuousLinearMapWOT.ofCLM (A * ContinuousLinearMapWOT.toCLM T * B)) x)) =
      (fun T : H →WOT[ℂ] H ↦ (InnerProductSpace.toDual ℂ H ((A†) u)) (T (B x))) := by
    ext T
    have hy : ∀ v : H, y v = ⟪u, v⟫_ℂ := fun v ↦ by
      have h := (InnerProductSpace.toDual ℂ H).apply_symm_apply y
      exact (congrArg (fun f : StrongDual ℂ H ↦ f v) h).symm
    rw [hy, InnerProductSpace.toDual_apply_apply]
    change ⟪u, (A * ContinuousLinearMapWOT.toCLM T * B) x⟫_ℂ =
      ⟪(A†) u, (ContinuousLinearMapWOT.toCLM T) (B x)⟫_ℂ
    rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
  rw [hrewrite]
  exact ContinuousLinearMapWOT.continuous_dual_apply (B x)
    (InnerProductSpace.toDual ℂ H ((A†) u))

private lemma continuous_rep_wot_ball {τ : M →ₚ[ℂ] ℂ}
    (π : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : M →L[ℂ] K)
    (hπ_apply : ∀ a b : M, π a (ι b) = ι (a * b))
    (hinner : ∀ a b : M, ⟪ι a, ι b⟫_ℂ = τ (star a * b))
    (hdense : DenseRange ι)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤
        ε * ‖x‖) :
    Continuous (fun T : {T : H →WOT[ℂ] H // ContinuousLinearMapWOT.toCLM T ∈ M ∧
        ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} ↦
      ContinuousLinearMapWOT.ofCLM
        (π ⟨ContinuousLinearMapWOT.toCLM T.val, T.property.1⟩)) := by
  let B := {T : H →WOT[ℂ] H // ContinuousLinearMapWOT.toCLM T ∈ M ∧
    ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1}
  let πB : B → K →L[ℂ] K := fun T ↦ π ⟨ContinuousLinearMapWOT.toCLM T.val, T.property.1⟩
  have hπ_norm : ∀ T : B, ‖πB T‖ ≤ 1 := fun T ↦
    (NonUnitalStarAlgHom.norm_apply_le _ _).trans T.property.2
  have hcont_dense : ∀ a b : M,
      Continuous (fun T : B ↦ ⟪ι a, πB T (ι b)⟫_ℂ) := fun a b ↦ by
    let R : ℝ := ‖a‖ * ‖b‖
    let B' := {S : H →WOT[ℂ] H // ContinuousLinearMapWOT.toCLM S ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM S‖ ≤ R}
    let mulLR : B → B' := fun T ↦
      ⟨ContinuousLinearMapWOT.ofCLM
        ((star a : H →L[ℂ] H) * ContinuousLinearMapWOT.toCLM T.val * (b : H →L[ℂ] H)),
        ⟨M.mul_mem (M.mul_mem (star a).property T.property.1) b.property, by
          change ‖(star a : H →L[ℂ] H) *
            ContinuousLinearMapWOT.toCLM T.val * (b : H →L[ℂ] H)‖ ≤ R
          have hna : ‖(star a : H →L[ℂ] H)‖ = ‖a‖ := by
            change ‖star (a : H →L[ℂ] H)‖ = ‖(a : H →L[ℂ] H)‖
            exact norm_star _
          calc ‖(star a : H →L[ℂ] H) *
                ContinuousLinearMapWOT.toCLM T.val * (b : H →L[ℂ] H)‖
              ≤ ‖(star a : H →L[ℂ] H) * ContinuousLinearMapWOT.toCLM T.val‖ *
                  ‖(b : H →L[ℂ] H)‖ := norm_mul_le _ _
            _ ≤ (‖(star a : H →L[ℂ] H)‖ * ‖ContinuousLinearMapWOT.toCLM T.val‖) *
                  ‖(b : H →L[ℂ] H)‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ ≤ (‖a‖ * 1) * ‖b‖ := by
                rw [hna]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left T.property.2 (norm_nonneg _)) (norm_nonneg _)
            _ = R := by simp [R]⟩⟩
    have hmul_cont : Continuous mulLR :=
      Continuous.subtype_mk
        ((continuous_wot_left_right_mul (star a : H →L[ℂ] H) (b : H →L[ℂ] H)).comp
          continuous_subtypeVal) _
    have hτ_cont := continuous_wot_of_approx_vector_state τ happrox R
    have heq : (fun T : B ↦ ⟪ι a, πB T (ι b)⟫_ℂ) =
        (fun S : B' ↦ τ ⟨ContinuousLinearMapWOT.toCLM S.val, S.property.1⟩) ∘ mulLR := by
      ext T
      simp only [Function.comp_apply, πB, hπ_apply, hinner]
      exact congrArg τ (Subtype.ext (mul_assoc _ _ _).symm)
    rw [heq]
    exact hτ_cont.comp hmul_cont
  refine ContinuousLinearMapWOT.continuous_of_dual_apply_continuous fun v y ↦ ?_
  set u : K := (InnerProductSpace.toDual ℂ K).symm y
  have hy : ∀ w : K, y w = ⟪u, w⟫_ℂ := fun w ↦ by
    have h := (InnerProductSpace.toDual ℂ K).apply_symm_apply y
    exact (congrArg (fun f : StrongDual ℂ K ↦ f w) h).symm
  have hrewrite : (fun T : B ↦ y ((ContinuousLinearMapWOT.ofCLM (πB T)) v)) =
      (fun T : B ↦ ⟪u, πB T v⟫_ℂ) := by
    ext T; exact hy (πB T v)
  rw [hrewrite, continuous_iff_continuousAt]
  intro T₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε6 : 0 < ε / (6 * (‖v‖ + 1)) := by positivity
  obtain ⟨a, ha⟩ :=
    Metric.denseRange_iff.mp hdense u (ε / (6 * (‖v‖ + 1))) hε6
  have hε6' : 0 < ε / (6 * (‖ι a‖ + 1)) := by positivity
  obtain ⟨b, hb⟩ :=
    Metric.denseRange_iff.mp hdense v (ε / (6 * (‖ι a‖ + 1))) hε6'
  have hdiff : ∀ T : B,
      ‖⟪u, πB T v⟫_ℂ - ⟪ι a, πB T (ι b)⟫_ℂ‖ < ε / 3 := fun T ↦ by
    have hsplit : ⟪u, πB T v⟫_ℂ - ⟪ι a, πB T (ι b)⟫_ℂ =
        ⟪u - ι a, πB T v⟫_ℂ + ⟪ι a, πB T (v - ι b)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    rw [hsplit]
    have h1 : ‖⟪u - ι a, πB T v⟫_ℂ‖ < ε / 6 := by
      have ha' : ‖u - ι a‖ < ε / (6 * (‖v‖ + 1)) := by
        simpa [dist_eq_norm] using ha
      calc ‖⟪u - ι a, πB T v⟫_ℂ‖
          ≤ ‖u - ι a‖ * ‖πB T v‖ := norm_inner_le_norm _ _
        _ ≤ ‖u - ι a‖ * (‖πB T‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((πB T).le_opNorm v) (norm_nonneg _)
        _ ≤ ‖u - ι a‖ * (1 * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hπ_norm T) (norm_nonneg v)) (norm_nonneg _)
        _ ≤ ‖u - ι a‖ * (‖v‖ + 1) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (6 * (‖v‖ + 1))) * (‖v‖ + 1) :=
            mul_lt_mul_of_pos_right ha' (by positivity)
        _ = ε / 6 := by field_simp
    have h2 : ‖⟪ι a, πB T (v - ι b)⟫_ℂ‖ < ε / 6 := by
      have hb' : ‖v - ι b‖ < ε / (6 * (‖ι a‖ + 1)) := by
        simpa [dist_eq_norm] using hb
      calc ‖⟪ι a, πB T (v - ι b)⟫_ℂ‖
          ≤ ‖ι a‖ * ‖πB T (v - ι b)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ι a‖ * (‖πB T‖ * ‖v - ι b‖) :=
            mul_le_mul_of_nonneg_left ((πB T).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖ι a‖ * (1 * ‖v - ι b‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hπ_norm T) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ (‖ι a‖ + 1) * ‖v - ι b‖ := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖ι a‖ + 1) * (ε / (6 * (‖ι a‖ + 1))) :=
            mul_lt_mul_of_pos_left hb' (by positivity)
        _ = ε / 6 := by field_simp
    calc ‖⟪u - ι a, πB T v⟫_ℂ + ⟪ι a, πB T (v - ι b)⟫_ℂ‖
        ≤ ‖⟪u - ι a, πB T v⟫_ℂ‖ + ‖⟪ι a, πB T (v - ι b)⟫_ℂ‖ :=
          norm_add_le _ _
      _ < ε / 6 + ε / 6 := add_lt_add h1 h2
      _ = ε / 3 := by ring
  have hnbhd : ∀ᶠ T in nhds T₀,
      dist ⟪ι a, πB T (ι b)⟫_ℂ ⟪ι a, πB T₀ (ι b)⟫_ℂ < ε / 3 :=
    Metric.tendsto_nhds.mp ((hcont_dense a b).continuousAt (x := T₀)) (ε / 3) (by positivity)
  refine hnbhd.mono fun T hT ↦ ?_
  have hmid : ‖⟪ι a, πB T (ι b)⟫_ℂ - ⟪ι a, πB T₀ (ι b)⟫_ℂ‖ < ε / 3 := by
    simpa [dist_eq_norm] using hT
  rw [dist_eq_norm]
  calc ‖⟪u, πB T v⟫_ℂ - ⟪u, πB T₀ v⟫_ℂ‖
      = ‖(⟪u, πB T v⟫_ℂ - ⟪ι a, πB T (ι b)⟫_ℂ) +
          (⟪ι a, πB T (ι b)⟫_ℂ - ⟪ι a, πB T₀ (ι b)⟫_ℂ) -
          (⟪u, πB T₀ v⟫_ℂ - ⟪ι a, πB T₀ (ι b)⟫_ℂ)‖ := by ring_nf
    _ ≤ ‖(⟪u, πB T v⟫_ℂ - ⟪ι a, πB T (ι b)⟫_ℂ) +
          (⟪ι a, πB T (ι b)⟫_ℂ - ⟪ι a, πB T₀ (ι b)⟫_ℂ)‖ +
        ‖⟪u, πB T₀ v⟫_ℂ - ⟪ι a, πB T₀ (ι b)⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ (‖⟪u, πB T v⟫_ℂ - ⟪ι a, πB T (ι b)⟫_ℂ‖ +
          ‖⟪ι a, πB T (ι b)⟫_ℂ - ⟪ι a, πB T₀ (ι b)⟫_ℂ‖) +
        ‖⟪u, πB T₀ v⟫_ℂ - ⟪ι a, πB T₀ (ι b)⟫_ℂ‖ := by
        gcongr; exact norm_add_le _ _
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add (hdiff T) hmid) (hdiff T₀)
    _ = ε := by ring

private lemma centralizer_centralizer_rep_range {τ : M →ₚ[ℂ] ℂ}
    (π : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : M →L[ℂ] K)
    (hπ_norm : ∀ a : M, ‖π a‖ = ‖a‖)
    (hπ_apply : ∀ a b : M, π a (ι b) = ι (a * b))
    (hinner : ∀ a b : M, ⟪ι a, ι b⟫_ℂ = τ (star a * b))
    (hdense : DenseRange ι)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤
        ε * ‖x‖) :
    ((π.range : StarSubalgebra ℂ (K →L[ℂ] K)) :
        Set (K →L[ℂ] K)).centralizer.centralizer =
      (π.range : Set (K →L[ℂ] K)) := by
  set S : StarSubalgebra ℂ (K →L[ℂ] K) := π.range
  let Bset : Set (H →WOT[ℂ] H) :=
    ContinuousLinearMapWOT.ofCLM '' ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)
  have hBset_eq : Bset = {T : H →WOT[ℂ] H | ContinuousLinearMapWOT.toCLM T ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} := by
    ext T
    constructor
    · rintro ⟨A, ⟨hAM, hA1⟩, rfl⟩
      exact ⟨hAM, by simpa [Metric.mem_closedBall, dist_zero_right] using hA1⟩
    · rintro ⟨hTM, hT1⟩
      exact ⟨ContinuousLinearMapWOT.toCLM T,
        ⟨hTM, by simpa [Metric.mem_closedBall, dist_zero_right] using hT1⟩, rfl⟩
  have hB_compact : IsCompact {T : H →WOT[ℂ] H | ContinuousLinearMapWOT.toCLM T ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} := by
    rw [← hBset_eq]
    exact M.isCompact_image_ofCLM_inter_closedBall 0 1
  have : CompactSpace {T : H →WOT[ℂ] H // ContinuousLinearMapWOT.toCLM T ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} := isCompact_iff_compactSpace.mp hB_compact
  let F : {T : H →WOT[ℂ] H // ContinuousLinearMapWOT.toCLM T ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} → (K →WOT[ℂ] K) := fun T ↦
    ContinuousLinearMapWOT.ofCLM (π ⟨ContinuousLinearMapWOT.toCLM T.val, T.property.1⟩)
  have hF_range : Set.range F =
      ContinuousLinearMapWOT.ofCLM ''
        ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1) := by
    ext X
    constructor
    · rintro ⟨⟨T, hTM, hT1⟩, rfl⟩
      refine ⟨π ⟨ContinuousLinearMapWOT.toCLM T, hTM⟩,
        ⟨⟨⟨ContinuousLinearMapWOT.toCLM T, hTM⟩, rfl⟩, ?_⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, hπ_norm]
      exact hT1
    · rintro ⟨Y, ⟨⟨a, rfl⟩, hY1⟩, rfl⟩
      have ha1 : ‖(a : H →L[ℂ] H)‖ ≤ 1 := by
        have h : ‖π a‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hY1
        rw [hπ_norm] at h
        exact h
      exact ⟨⟨ContinuousLinearMapWOT.ofCLM (a : H →L[ℂ] H), a.property, ha1⟩, rfl⟩
  exact (S.double_commutant_iff_isCompact_image_ofCLM_inter_closedBall one_pos).mpr
    (hF_range ▸ isCompact_range (continuous_rep_wot_ball π ι hπ_apply hinner hdense happrox))

/-- The image of a concrete von Neumann algebra under the GNS representation of a faithful
vector-approximable state equals its own bicommutant. -/
theorem centralizer_centralizer_gnsStarAlgHom_range {τ : M →ₚ[ℂ] ℂ}
    (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤
        ε * ‖x‖) :
    ((τ.gnsStarAlgHom.range : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS)) :
        Set (τ.GNS →L[ℂ] τ.GNS)).centralizer.centralizer =
      (τ.gnsStarAlgHom.range : Set (τ.GNS →L[ℂ] τ.GNS)) :=
  centralizer_centralizer_rep_range τ.gnsStarAlgHom τ.toGNS
    (norm_gnsStarAlgHom hfaith) (gnsStarAlgHom_apply_toGNS τ)
    (inner_toGNS τ) τ.denseRange_toGNS happrox

/-- The image of `M` under the GNS representation of a faithful vector-approximable state `τ`
as a concrete `VonNeumannAlgebra τ.GNS`. -/
noncomputable def gnsVonNeumannAlgebra {τ : M →ₚ[ℂ] ℂ}
    (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤
        ε * ‖x‖) :
    VonNeumannAlgebra τ.GNS where
  toStarSubalgebra := τ.gnsStarAlgHom.range
  centralizer_centralizer' := centralizer_centralizer_gnsStarAlgHom_range hfaith happrox

/-- The canonical $*$-isomorphism `M ≃⋆ₐ[ℂ] gnsVonNeumannAlgebra hfaith happrox`. -/
noncomputable def gnsStarAlgEquiv {τ : M →ₚ[ℂ] ℂ}
    (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤
        ε * ‖x‖) :
    M ≃⋆ₐ[ℂ] gnsVonNeumannAlgebra hfaith happrox :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨τ.gnsStarAlgHom a, ⟨a, rfl⟩⟩
       map_one' := Subtype.ext (map_one τ.gnsStarAlgHom)
       map_mul' := fun a b ↦ Subtype.ext (map_mul τ.gnsStarAlgHom a b)
       map_zero' := Subtype.ext (map_zero τ.gnsStarAlgHom)
       map_add' := fun a b ↦ Subtype.ext (map_add τ.gnsStarAlgHom a b)
       commutes' := fun c ↦ Subtype.ext (τ.gnsStarAlgHom.commutes c)
       map_star' := fun a ↦ Subtype.ext (map_star τ.gnsStarAlgHom a) } :
      M →⋆ₐ[ℂ] gnsVonNeumannAlgebra hfaith happrox)
    ⟨fun _ _ h ↦ gnsStarAlgHom_injective hfaith (congrArg Subtype.val h),
     fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

@[simp]
theorem gnsStarAlgEquiv_apply {τ : M →ₚ[ℂ] ℂ}
    (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤
        ε * ‖x‖)
    (a : M) :
    ((gnsStarAlgEquiv hfaith happrox a : gnsVonNeumannAlgebra hfaith happrox) :
      τ.GNS →L[ℂ] τ.GNS) = τ.gnsStarAlgHom a := by
  simp [gnsStarAlgEquiv]

end GNSVonNeumannAlgebra

section Separability

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {M : VonNeumannAlgebra H}

omit [CompleteSpace K] in
private lemma separableSpace_of_dense_gns [SeparableSpace H] {τ : M →ₚ[ℂ] ℂ}
    (ι : M →L[ℂ] K)
    (hnorm_sq : ∀ a : M, ‖ι a‖ ^ 2 = (τ (star a * a)).re)
    (hdense : DenseRange ι)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤
        ε * ‖x‖) :
    SeparableSpace K := by
  choose Nn ηn hηn using fun n : ℕ ↦ happrox ((n + 1 : ℝ)⁻¹) (by positivity)
  let ι_idx := Σ n : ℕ, Fin (Nn n)
  let Φ : M → (ι_idx → H) := fun x p ↦ (x : H →L[ℂ] H) (ηn p.1 p.2)
  have hball_sep : ∀ k : ℕ, ∃ C : Set M, C.Countable ∧
      ∀ x : M, ‖x‖ ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ y ∈ C, ‖ι y - ι x‖ < ε := fun k ↦ by
    let Mk : Set M := {x : M | ‖x‖ ≤ k}
    let Sk : Set (ι_idx → H) := Φ '' Mk
    have : SecondCountableTopology (ι_idx → H) := inferInstance
    have : SeparableSpace Sk := inferInstance
    obtain ⟨Ds, hDs_cnt, hDs_dense⟩ := exists_countable_dense Sk
    have : Countable Ds := hDs_cnt.to_subtype
    choose pre hpre_mem hpre_eq using fun z : Ds ↦ z.val.property
    refine ⟨Set.range pre, Set.countable_range pre, fun x hx ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (k : ℝ)) ^ 2 / (ε ^ 2 / 2))
    have hn_err : ((n + 1 : ℝ)⁻¹) * (2 * (k : ℝ)) ^ 2 < ε ^ 2 / 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [inv_mul_lt_iff₀ hn_pos]
      have h1 : (2 * (k : ℝ)) ^ 2 < (ε ^ 2 / 2) * (n : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < ε ^ 2 / 2)).mp hn
        linarith
      nlinarith [sq_nonneg ε]
    set δ : ℝ := Real.sqrt ((ε ^ 2 / 2) / ((Nn n : ℝ) + 1))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    let U : Set (ι_idx → H) :=
      Set.pi (Finset.image (fun j : Fin (Nn n) ↦ (⟨n, j⟩ : ι_idx)) Finset.univ : Set ι_idx)
        (fun p ↦ Metric.ball (Φ x p) δ)
    have hU_open : IsOpen U :=
      isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ Metric.isOpen_ball
    have hU_mem : Φ x ∈ U := fun p _ ↦ Metric.mem_ball_self hδ_pos
    have hU_sub : IsOpen ((Subtype.val : Sk → ι_idx → H) ⁻¹' U) :=
      hU_open.preimage continuous_subtypeVal
    have hU_nonempty : ((Subtype.val : Sk → ι_idx → H) ⁻¹' U).Nonempty :=
      ⟨⟨Φ x, ⟨x, hx, rfl⟩⟩, hU_mem⟩
    obtain ⟨z, hzU, hzD⟩ := hDs_dense.inter_open_nonempty _ hU_sub hU_nonempty
    let y : M := pre ⟨z, hzD⟩
    have hyMk : y ∈ Mk := hpre_mem ⟨z, hzD⟩
    have hyΦ : Φ y = z.val := hpre_eq ⟨z, hzD⟩
    refine ⟨y, ⟨⟨z, hzD⟩, rfl⟩, ?_⟩
    have hdiff_norm : ‖y - x‖ ≤ 2 * (k : ℝ) := by
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ ≤ (k : ℝ) + (k : ℝ) := add_le_add hyMk hx
        _ = 2 * (k : ℝ) := by ring
    have hsq : ‖ι y - ι x‖ ^ 2 < ε ^ 2 := by
      rw [← map_sub, hnorm_sq]
      set d : M := y - x
      have hvec_eq : ∀ j : Fin (Nn n),
          (⟪ηn n j, ((star d * d : M) : H →L[ℂ] H) (ηn n j)⟫_ℂ).re =
            ‖(d : H →L[ℂ] H) (ηn n j)‖ ^ 2 := fun j ↦ by
        have h1 : ⟪ηn n j, ((star d * d : M) : H →L[ℂ] H) (ηn n j)⟫_ℂ =
            ((‖(d : H →L[ℂ] H) (ηn n j)‖ ^ 2 : ℝ) : ℂ) := by
          change ⟪ηn n j, (star (d : H →L[ℂ] H) * (d : H →L[ℂ] H)) (ηn n j)⟫_ℂ = _
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
          simp
        rw [h1, Complex.ofReal_re]
      have hap := hηn n (star d * d)
      have hre_le : (τ (star d * d)).re ≤
          (∑ j : Fin (Nn n), ‖(d : H →L[ℂ] H) (ηn n j)‖ ^ 2) +
            ((n + 1 : ℝ)⁻¹) * ‖star d * d‖ := by
        have hre1 : (τ (star d * d) -
            ∑ j : Fin (Nn n),
              ⟪ηn n j, ((star d * d : M) : H →L[ℂ] H) (ηn n j)⟫_ℂ).re ≤
              ((n + 1 : ℝ)⁻¹) * ‖star d * d‖ :=
          (Complex.re_le_norm _).trans hap
        rw [Complex.sub_re, Complex.re_sum] at hre1
        simp_rw [hvec_eq] at hre1
        linarith
      have hsum_lt : ∑ j : Fin (Nn n), ‖(d : H →L[ℂ] H) (ηn n j)‖ ^ 2 < ε ^ 2 / 2 := by
        have hterm : ∀ j : Fin (Nn n),
            ‖(d : H →L[ℂ] H) (ηn n j)‖ ^ 2 < δ ^ 2 := fun j ↦ by
          have hmem : (⟨n, j⟩ : ι_idx) ∈
              (Finset.image (fun j : Fin (Nn n) ↦ (⟨n, j⟩ : ι_idx)) Finset.univ :
                Set ι_idx) := by
            simp
          have hball : Φ y ⟨n, j⟩ ∈ Metric.ball (Φ x ⟨n, j⟩) δ := by
            rw [hyΦ]; exact hzU ⟨n, j⟩ hmem
          rw [Metric.mem_ball, dist_eq_norm] at hball
          have hsub : Φ y ⟨n, j⟩ - Φ x ⟨n, j⟩ = (d : H →L[ℂ] H) (ηn n j) := by
            change (y : H →L[ℂ] H) (ηn n j) - (x : H →L[ℂ] H) (ηn n j) =
              ((y : H →L[ℂ] H) - (x : H →L[ℂ] H)) (ηn n j)
            rw [sub_apply]
          rw [hsub] at hball
          exact sq_lt_sq' (by linarith [norm_nonneg ((d : H →L[ℂ] H) (ηn n j))]) hball
        calc ∑ j : Fin (Nn n), ‖(d : H →L[ℂ] H) (ηn n j)‖ ^ 2
            ≤ ∑ _j : Fin (Nn n), δ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ (hterm j).le
          _ = (Nn n : ℝ) * δ ^ 2 := by simp
          _ = (Nn n : ℝ) * ((ε ^ 2 / 2) / ((Nn n : ℝ) + 1)) := by
              rw [Real.sq_sqrt (by positivity)]
          _ < ((Nn n : ℝ) + 1) * ((ε ^ 2 / 2) / ((Nn n : ℝ) + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε ^ 2 / 2 := by field_simp
      have hnorm_d : ‖star d * d‖ ≤ (2 * (k : ℝ)) ^ 2 := by
        rw [CStarRing.norm_star_mul_self, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg d) hdiff_norm 2
      have herr_lt : ((n + 1 : ℝ)⁻¹) * ‖star d * d‖ < ε ^ 2 / 2 :=
        (mul_le_mul_of_nonneg_left hnorm_d (by positivity)).trans_lt hn_err
      linarith
    nlinarith [norm_nonneg (ι y - ι x)]
  choose Ck hCk_cnt hCk_dense using hball_sep
  refine ⟨⟨⋃ k : ℕ, ι '' Ck k,
    Set.countable_iUnion fun k ↦ (hCk_cnt k).image _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro w ε hε
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hdense w (ε / 2) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
  obtain ⟨y, hyC, hy⟩ := hCk_dense k x hk (ε / 2) (by linarith)
  refine ⟨ι y, ?_, Set.mem_iUnion.mpr ⟨k, ⟨y, hyC, rfl⟩⟩⟩
  rw [Metric.mem_ball]
  calc dist (ι y) w ≤ dist (ι y) (ι x) + dist (ι x) w := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_eq_norm]) (by rwa [dist_comm])
    _ = ε := add_halves ε

/-- If `H` is separable and `τ : M →ₚ[ℂ] ℂ` is norm-approximable by finite sums of vector
states, then the GNS Hilbert space `τ.GNS` is separable. -/
theorem separableSpace_gns [SeparableSpace H] {τ : M →ₚ[ℂ] ℂ}
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤
        ε * ‖x‖) :
    SeparableSpace τ.GNS :=
  separableSpace_of_dense_gns τ.toGNS (norm_toGNS_sq_eq_re τ) τ.denseRange_toGNS happrox

end Separability

section Hypertrace

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {M : VonNeumannAlgebra H}

/-- On a Type $\mathrm{II}_1$ factor, every nonzero projection `P ∈ M'` dominates the initial
projection of a nonzero `M`-equivariant partial isometry `V : H →L[ℂ] K`. -/
private lemma exists_equivariant_partialIsometry_under {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    (π : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : M →L[ℂ] K)
    (hπ_apply : ∀ a b : M, π a (ι b) = ι (a * b))
    (hnorm_sq : ∀ a : M, ‖ι a‖ ^ 2 = (τ (star a * a)).re)
    (hdense : DenseRange ι)
    (P : H →L[ℂ] H) (hPp : IsStarProjection P) (hPnz : P ≠ 0)
    (hPcomm : ∀ a : M, P * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * P) :
    ∃ V : H →L[ℂ] K,
      V ≠ 0 ∧ IsStarProjection (V† ∘L V) ∧
      P ∘L (V† ∘L V) = V† ∘L V ∧
      (∀ a : M, V ∘L (a : H →L[ℂ] H) = π a ∘L V) := by
  have ⟨v₀, hv₀⟩ : ∃ v₀ : H, P v₀ ≠ 0 := by
    by_contra h; push Not at h; exact hPnz (ContinuousLinearMap.ext h)
  set w₀ : H := P v₀
  set ξ : H := (‖w₀‖⁻¹ : ℂ) • w₀
  have hξ_norm : ‖ξ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hPξ : P ξ = ξ := by
    change P ((‖w₀‖⁻¹ : ℂ) • P v₀) = (‖w₀‖⁻¹ : ℂ) • P v₀
    rw [map_smul]
    congr 1
    exact congrArg (fun T : H →L[ℂ] H ↦ T v₀) hPp.isIdempotentElem.eq
  obtain ⟨N, hN_pos, e₁, c, he₁p, hDe₁, hc_pos, hosc⟩ :=
    exists_proj_oscillation_bound hT ξ hξ_norm one_pos
  have he₁_norm_pos : 0 < ‖(e₁ : H →L[ℂ] H) ξ‖ ^ 2 := by
    have h1 : (⟪ξ, (e₁ : H →L[ℂ] H) ξ⟫_ℂ).re =
        ‖(e₁ : H →L[ℂ] H) ξ‖ ^ 2 := by
      have hp' : IsStarProjection (e₁ : H →L[ℂ] H) := M.isStarProjection_coe he₁p
      have h2 : ⟪ξ, (e₁ : H →L[ℂ] H) ξ⟫_ℂ =
          ((‖(e₁ : H →L[ℂ] H) ξ‖ ^ 2 : ℝ) : ℂ) := by
        calc ⟪ξ, (e₁ : H →L[ℂ] H) ξ⟫_ℂ
            = ⟪ξ, ((e₁ : H →L[ℂ] H) * (e₁ : H →L[ℂ] H)) ξ⟫_ℂ := by
                rw [hp'.isIdempotentElem.eq]
          _ = ⟪((e₁ : H →L[ℂ] H)†) ξ, (e₁ : H →L[ℂ] H) ξ⟫_ℂ := by
                rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪(e₁ : H →L[ℂ] H) ξ, (e₁ : H →L[ℂ] H) ξ⟫_ℂ := by
                rw [← ContinuousLinearMap.star_eq_adjoint, hp'.isSelfAdjoint.star_eq]
          _ = ((‖(e₁ : H →L[ℂ] H) ξ‖ ^ 2 : ℝ) : ℂ) := by
                rw [inner_self_eq_norm_sq_to_K]; simp
      rw [h2, Complex.ofReal_re]
    rw [← h1]
    have hlo := (hosc e₁ he₁p (StarProjection.projLe_refl he₁p)).1
    have hDe1_pos : 0 < (D e₁).toReal := by
      rw [hDe₁, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      positivity
    linarith [mul_pos hc_pos hDe1_pos]
  have hbound_sq : ∀ x : M,
      ‖(x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)‖ ^ 2 ≤
        2 * c * ‖ι x‖ ^ 2 := fun x ↦ by
    set A : M := e₁ * (star x * x) * e₁
    have hA_eq : A = star (x * e₁) * (x * e₁) := by
      simp only [A, star_mul, he₁p.isSelfAdjoint.star_eq, mul_assoc]
    have hA : 0 ≤ A := hA_eq ▸ star_mul_self_nonneg (x * e₁)
    have he₁A : e₁ * A = A := by
      simp only [A, ← mul_assoc, he₁p.isIdempotentElem.eq]
    have hnorm_eq : ‖(x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)‖ ^ 2 =
        (⟪ξ, (A : H →L[ℂ] H) ξ⟫_ℂ).re := by
      have h1 : ⟪ξ, (A : H →L[ℂ] H) ξ⟫_ℂ =
          ((‖(x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hA_eq]
        change ⟪ξ, (star ((x * e₁ : M) : H →L[ℂ] H) *
          ((x * e₁ : M) : H →L[ℂ] H)) ξ⟫_ℂ = _
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        simp [mul_apply_eq_comp]
      rw [h1, Complex.ofReal_re]
    have hw_le_τA : (⟪ξ, (A : H →L[ℂ] H) ξ⟫_ℂ).re ≤ 2 * c * (τ A).re := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set C : ℝ := ‖A‖ + 1
      have hC : 0 < C := by positivity
      have hA_le : A ≤ (C : ℂ) • (1 : M) := by
        have h1 : A ≤ (‖A‖ : ℂ) • (1 : M) := by
          have := hA.isSelfAdjoint.le_algebraMap_norm_self
          simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using this
        have h2 : (‖A‖ : ℂ) • (1 : M) ≤ (C : ℂ) • (1 : M) := by
          have hsub : (0 : M) ≤ ((C - ‖A‖ : ℝ) : ℂ) • (1 : M) := by
            have hnn : 0 ≤ C - ‖A‖ := by linarith
            have hsq : ((C - ‖A‖ : ℝ) : ℂ) • (1 : M) =
                star ((Real.sqrt (C - ‖A‖) : ℂ) • (1 : M)) *
                  ((Real.sqrt (C - ‖A‖) : ℂ) • (1 : M)) := by
              rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
                smul_mul_smul, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
            rw [hsq]; exact star_mul_self_nonneg _
          have heq : (C : ℂ) • (1 : M) - (‖A‖ : ℂ) • (1 : M) =
              ((C - ‖A‖ : ℝ) : ℂ) • (1 : M) := by
            rw [← sub_smul, Complex.ofReal_sub]
          exact sub_nonneg.mp (heq ▸ hsub)
        exact h1.trans h2
      obtain ⟨Knat, hK_gt⟩ := exists_nat_gt (C / δ)
      have hK_pos : 0 < Knat := by
        by_contra h0
        have hK0 : Knat = 0 := Nat.eq_zero_of_not_pos h0
        rw [hK0, Nat.cast_zero] at hK_gt
        exact not_lt.mpr (by positivity : (0 : ℝ) ≤ C / δ) hK_gt
      have hCK_lt : C / (Knat : ℝ) < δ :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < Knat)).mpr
          (by have := (div_lt_iff₀ hδ).mp hK_gt; linarith)
      obtain ⟨hlo, hhi⟩ := spectral_sandwich hA hC hA_le hK_pos
      have hw_mono : ∀ {a b : M}, a ≤ b →
          (⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ).re ≤
            (⟪ξ, (b : H →L[ℂ] H) ξ⟫_ℂ).re := by
        intro a b hab
        have h0 : 0 ≤ ((b - a : M) : H →L[ℂ] H) :=
          Subtype.coe_le_coe.mpr (sub_nonneg.mpr hab)
        have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).inner_nonneg_right ξ
        have hre := (Complex.nonneg_iff.mp hpos).1
        change 0 ≤ (⟪ξ, ((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) ξ⟫_ℂ).re at hre
        rw [sub_apply, inner_sub_right, Complex.sub_re] at hre
        linarith
      have hτ_mono : ∀ {a b : M}, a ≤ b → (τ a).re ≤ (τ b).re := fun {a b} hab ↦ by
        have h0 := map_nonneg τ (sub_nonneg.mpr hab)
        rw [map_sub] at h0
        have hre := (Complex.nonneg_iff.mp h0).1
        rw [Complex.sub_re] at hre
        linarith
      let pStep : ℕ → M := fun m ↦ spectralProjGt A hA ((m : ℝ) * C / (Knat : ℝ))
      have hw_upper : (⟪ξ, (A : H →L[ℂ] H) ξ⟫_ℂ).re ≤
          C / (Knat : ℝ) + (C / (Knat : ℝ)) *
            ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re := by
        have h := hw_mono hhi
        have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → M),
            (⟪ξ, ((∑ m ∈ s, f m : M) : H →L[ℂ] H) ξ⟫_ℂ).re =
              ∑ m ∈ s, (⟪ξ, (f m : H →L[ℂ] H) ξ⟫_ℂ).re := fun s f ↦ by
          have hval : ((∑ m ∈ s, f m : M) : H →L[ℂ] H) =
              ∑ m ∈ s, (f m : H →L[ℂ] H) :=
            map_sum M.toStarSubalgebra.subtype f s
          rw [hval, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
        have hrhs : (⟪ξ, ((((C / (Knat : ℝ) : ℝ) : ℂ) •
            ∑ m ∈ Finset.range Knat, pStep m : M) : H →L[ℂ] H) ξ⟫_ℂ).re =
            (C / (Knat : ℝ)) *
              ∑ m ∈ Finset.range Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re := by
          change (⟪ξ, (((C / (Knat : ℝ) : ℝ) : ℂ) •
            ((∑ m ∈ Finset.range Knat, pStep m : M) : H →L[ℂ] H)) ξ⟫_ℂ).re = _
          rw [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hsum_apply]
        have hrange : Finset.range Knat = insert 0 (Finset.Ico 1 Knat) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have hsum_split :
            ∑ m ∈ Finset.range Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re =
            (⟪ξ, (pStep 0 : H →L[ℂ] H) ξ⟫_ℂ).re +
              ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re := by
          rw [hrange, Finset.sum_insert (by simp)]
        have hp0_le : (⟪ξ, (pStep 0 : H →L[ℂ] H) ξ⟫_ℂ).re ≤ 1 := by
          have h1 : (⟪ξ, (pStep 0 : H →L[ℂ] H) ξ⟫_ℂ).re ≤
              (⟪ξ, ((1 : M) : H →L[ℂ] H) ξ⟫_ℂ).re :=
            hw_mono (isStarProjection_spectralProjGt A hA
              ((0 : ℕ) * C / (Knat : ℝ))).le_one
          have h2 : (⟪ξ, ((1 : M) : H →L[ℂ] H) ξ⟫_ℂ).re = 1 := by
            change (⟪ξ, (1 : H →L[ℂ] H) ξ⟫_ℂ).re = 1
            rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ_norm]
            norm_num
          linarith
        have hstep1 : (⟪ξ, (A : H →L[ℂ] H) ξ⟫_ℂ).re ≤
            (C / (Knat : ℝ)) * ((⟪ξ, (pStep 0 : H →L[ℂ] H) ξ⟫_ℂ).re +
              ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re) := by
          rw [← hsum_split, ← hrhs]; exact h
        have hCK_nn : 0 ≤ C / (Knat : ℝ) := by positivity
        nlinarith
      have hsum_le :
          ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re ≤
          2 * c * ∑ m ∈ Finset.Ico 1 Knat, (τ (pStep m)).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have htm_pos : 0 < (m : ℝ) * C / (Knat : ℝ) := by
          have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
          positivity
        have hple := spectralProjGt_projLe_of_corner he₁p hA he₁A htm_pos
        have hpp := isStarProjection_spectralProjGt A hA ((m : ℝ) * C / (Knat : ℝ))
        have hhi_m := (hosc _ hpp hple).2
        rw [hτ_proj _ hpp, Complex.ofReal_re]
        linarith
      have hτ_lo : (C / (Knat : ℝ)) *
          ∑ m ∈ Finset.Ico 1 Knat, (τ (pStep m)).re ≤ (τ A).re := by
        have h := hτ_mono hlo
        rw [map_smul, map_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum] at h
        exact h
      have hstep : (C / (Knat : ℝ)) *
          ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re ≤
          2 * c * (τ A).re := by
        calc (C / (Knat : ℝ)) *
              ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re
            ≤ (C / (Knat : ℝ)) * (2 * c * ∑ m ∈ Finset.Ico 1 Knat, (τ (pStep m)).re) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 2 * c * ((C / (Knat : ℝ)) * ∑ m ∈ Finset.Ico 1 Knat, (τ (pStep m)).re) := by
              ring
          _ ≤ 2 * c * (τ A).re := mul_le_mul_of_nonneg_left hτ_lo (by linarith)
      linarith
    have hτA_le : (τ A).re ≤ ‖ι x‖ ^ 2 := by
      rw [hnorm_sq, hA_eq, hτ_tr.2 (star (x * e₁)) (x * e₁)]
      have hdiff_nn : 0 ≤ x * star x - (x * e₁) * star (x * e₁) := by
        have heq : x * star x - (x * e₁) * star (x * e₁) =
            x * (1 - e₁) * star x := by
          rw [star_mul, he₁p.isSelfAdjoint.star_eq]
          have h1 : x * e₁ * (e₁ * star x) = x * e₁ * star x := by
            rw [mul_assoc, ← mul_assoc e₁ e₁, he₁p.isIdempotentElem.eq, mul_assoc]
          rw [h1, mul_sub, sub_mul, mul_one]
        rw [heq]
        exact star_right_conjugate_nonneg he₁p.one_sub.nonneg x
      have h0 := map_nonneg τ hdiff_nn
      rw [map_sub, hτ_tr.2 x (star x)] at h0
      have hre := (Complex.nonneg_iff.mp h0).1
      rw [Complex.sub_re] at hre
      linarith
    rw [hnorm_eq]
    exact hw_le_τA.trans (mul_le_mul_of_nonneg_left hτA_le (by linarith))
  have hbound : ∀ x : M,
      ‖(x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)‖ ≤
        Real.sqrt (2 * c) * ‖ι x‖ := fun x ↦ by
    have hsq := hbound_sq x
    have hrhs : (Real.sqrt (2 * c) * ‖ι x‖) ^ 2 = 2 * c * ‖ι x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hle : ‖(x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)‖ ^ 2 ≤
        (Real.sqrt (2 * c) * ‖ι x‖) ^ 2 := hrhs ▸ hsq
    exact le_of_sq_le_sq hle (by positivity)
  let f : M →ₗ[ℂ] H :=
    { toFun := fun x ↦ (x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)
      map_add' := fun x y ↦ by
        change ((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) _ = _
        rw [add_apply]
      map_smul' := fun r x ↦ by
        change (r • (x : H →L[ℂ] H)) _ = _
        rw [smul_apply, RingHom.id_apply] }
  let T : K →L[ℂ] H := f.extendOfNorm ι.toLinearMap
  have hT_eq : ∀ x : M, T (ι x) = (x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ) := fun x ↦
    LinearMap.extendOfNorm_eq hdense ⟨Real.sqrt (2 * c), hbound⟩ x
  have hT_nz : T ≠ 0 := by
    intro h0
    have h1 := congrArg (fun S : K →L[ℂ] H ↦ S (ι 1)) h0
    rw [hT_eq 1, zero_apply] at h1
    change (e₁ : H →L[ℂ] H) ξ = 0 at h1
    rw [h1, norm_zero, zero_pow two_ne_zero] at he₁_norm_pos
    exact lt_irrefl 0 he₁_norm_pos
  have hT_equiv : ∀ a : M, T ∘L π a = (a : H →L[ℂ] H) ∘L T := fun a ↦ by
    ext z
    refine hdense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) z
    rintro _ ⟨x, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, hπ_apply, hT_eq]
    rfl
  have hPT : P ∘L T = T := by
    ext z
    refine hdense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) z
    rintro _ ⟨x, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, hT_eq]
    have h1 : P ((x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)) =
        (x : H →L[ℂ] H) (P ((e₁ : H →L[ℂ] H) ξ)) :=
      congrArg (fun S : H →L[ℂ] H ↦ S ((e₁ : H →L[ℂ] H) ξ)) (hPcomm x)
    have h2 : P ((e₁ : H →L[ℂ] H) ξ) = (e₁ : H →L[ℂ] H) (P ξ) :=
      congrArg (fun S : H →L[ℂ] H ↦ S ξ) (hPcomm e₁)
    rw [h1, h2, hPξ]
  set U : K →L[ℂ] H := T.polarFactor
  set V : H →L[ℂ] K := U†
  have hU_nz : U ≠ 0 := by
    intro h0
    have h1 : U ∘L T.modulus = T := T.polarFactor_comp_modulus
    rw [h0, ContinuousLinearMap.zero_comp] at h1
    exact hT_nz h1.symm
  have hV_nz : V ≠ 0 := fun h0 ↦
    hU_nz (by simpa [V] using congrArg ContinuousLinearMap.adjoint h0)
  have hV_proj : IsStarProjection (V† ∘L V) := by
    have heq : V† ∘L V = T.range.topologicalClosure.starProjection := by
      simpa [V, ContinuousLinearMap.adjoint_adjoint] using T.polarFactor_comp_adjoint_polarFactor
    rw [heq]
    exact _root_.isStarProjection_starProjection
  have hPV : P ∘L (V† ∘L V) = V† ∘L V := by
    have hPU : P ∘L U = U := by
      ext z
      have hz : U z ∈ T.range.topologicalClosure := by
        rw [← T.range_polarFactor]; exact ⟨z, rfl⟩
      have hclosed : IsClosed {y : H | P y = y} :=
        isClosed_eq P.continuous continuous_id
      have hsub : (T.range : Set H) ⊆ {y : H | P y = y} := by
        rintro _ ⟨w, rfl⟩
        exact congrArg (fun S : K →L[ℂ] H ↦ S w) hPT
      exact (hclosed.closure_subset_iff.mpr hsub) hz
    change P ∘L (U†† ∘L U†) = U†† ∘L U†
    rw [ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_assoc, hPU]
  have hU_equiv : ∀ a : M, U ∘L π a = (a : H →L[ℂ] H) ∘L U := fun a ↦ by
    have hTadj_equiv : ∀ b : M, T† ∘L (b : H →L[ℂ] H) = π b ∘L T† := fun b ↦ by
      have h := congrArg ContinuousLinearMap.adjoint (hT_equiv (star b))
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, star_star] at h
      have hsb : star ((star b : M) : H →L[ℂ] H) = (b : H →L[ℂ] H) := by
        change star (star (b : H →L[ℂ] H)) = (b : H →L[ℂ] H); exact star_star _
      rw [hsb] at h
      exact h.symm
    have hcomm_gram : Commute (π a) (T† ∘L T) := by
      change π a ∘L (T† ∘L T) = (T† ∘L T) ∘L π a
      rw [← ContinuousLinearMap.comp_assoc, ← hTadj_equiv a,
        ContinuousLinearMap.comp_assoc, ← hT_equiv a, ← ContinuousLinearMap.comp_assoc]
    have hcomm_mod : T.modulus ∘L π a = π a ∘L T.modulus :=
      (T.commute_modulus_of_commute hcomm_gram).symm
    have hon_ker : ∀ z ∈ T.ker,
        (U ∘L π a) z = ((a : H →L[ℂ] H) ∘L U) z := fun z hz ↦ by
      have haz : π a z ∈ T.ker := by
        rw [LinearMap.mem_ker] at hz ⊢
        change T z = 0 at hz
        change T (π a z) = 0
        have h := congrArg (fun S : K →L[ℂ] H ↦ S z) (hT_equiv a)
        simp only [ContinuousLinearMap.comp_apply] at h
        rw [h, hz, map_zero]
      simp only [ContinuousLinearMap.comp_apply, U, T.polarFactor_apply_of_mem_ker hz,
        T.polarFactor_apply_of_mem_ker haz, map_zero]
    have hon_orth : ∀ z ∈ T.kerᗮ, (U ∘L π a) z = ((a : H →L[ℂ] H) ∘L U) z := by
      have hclosed : IsClosed {z : K | (U ∘L π a) z = ((a : H →L[ℂ] H) ∘L U) z} :=
        isClosed_eq (by fun_prop) (by fun_prop)
      have hsub : (T.modulus.range : Set K) ⊆
          {z : K | (U ∘L π a) z = ((a : H →L[ℂ] H) ∘L U) z} := by
        rintro _ ⟨w, rfl⟩
        change U (π a (T.modulus w)) = (a : H →L[ℂ] H) (U (T.modulus w))
        have h1 : π a (T.modulus w) = T.modulus (π a w) :=
          congrArg (fun S : K →L[ℂ] K ↦ S w) hcomm_mod.symm
        rw [h1]
        have h2 : ∀ u : K, U (T.modulus u) = T u := fun u ↦
          congrArg (fun S : K →L[ℂ] H ↦ S u) T.polarFactor_comp_modulus
        rw [h2, h2]
        exact congrArg (fun S : K →L[ℂ] H ↦ S w) (hT_equiv a)
      intro z hz
      rw [← T.topologicalClosure_range_modulus] at hz
      exact (hclosed.closure_subset_iff.mpr hsub) hz
    ext z
    have hsplit : z = T.ker.starProjection z + (z - T.ker.starProjection z) := by abel
    have h1 : T.ker.starProjection z ∈ T.ker := Submodule.starProjection_apply_mem T.ker z
    have h2 : z - T.ker.starProjection z ∈ T.kerᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (K := T.ker) z
    rw [hsplit, map_add, map_add, hon_ker _ h1, hon_orth _ h2]
  have hV_equiv : ∀ a : M, V ∘L (a : H →L[ℂ] H) = π a ∘L V := fun a ↦ by
    have h := congrArg ContinuousLinearMap.adjoint (hU_equiv (star a))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, star_star] at h
    have hsa : star ((star a : M) : H →L[ℂ] H) = (a : H →L[ℂ] H) := by
      change star (star (a : H →L[ℂ] H)) = (a : H →L[ℂ] H); exact star_star _
    rw [hsa] at h
    exact h.symm
  exact ⟨V, hV_nz, hV_proj, hPV, hV_equiv⟩

/-- Zorn maximality produces a set of `M`-equivariant partial isometries `V : H →L[ℂ] K` whose
initial projections are pairwise orthogonal and resolve the identity strongly. -/
private lemma exists_equivariant_isometry_resolution {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    (π : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : M →L[ℂ] K)
    (hπ_apply : ∀ a b : M, π a (ι b) = ι (a * b))
    (hnorm_sq : ∀ a : M, ‖ι a‖ ^ 2 = (τ (star a * a)).re)
    (hdense : DenseRange ι) :
    ∃ s : Set (H →L[ℂ] K),
      (∀ V ∈ s, ∀ a : M, V ∘L (a : H →L[ℂ] H) = π a ∘L V) ∧
      (∀ x : H, HasSum (fun V : s ↦ ‖V.val x‖ ^ 2) (‖x‖ ^ 2)) ∧
      (∀ x : H, HasSum (fun V : s ↦ (V.val† ∘L V.val) x) x) := by
  let ℱ : Set (Set (H →L[ℂ] K)) :=
    {s | (∀ V ∈ s, V ≠ 0 ∧ IsStarProjection (V† ∘L V) ∧
            ∀ a : M, V ∘L (a : H →L[ℂ] H) = π a ∘L V) ∧
         (∀ V₁ ∈ s, ∀ V₂ ∈ s, V₁ ≠ V₂ →
            (V₁† ∘L V₁) ∘L (V₂† ∘L V₂) = 0)}
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c →
      ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := fun c hc hch ↦ by
    refine ⟨⋃₀ c, ⟨fun V ⟨s, hsc, hVs⟩ ↦ (hc hsc).1 V hVs,
      fun V₁ ⟨s₁, hs₁, hV₁⟩ V₂ ⟨s₂, hs₂, hV₂⟩ hne ↦ ?_⟩,
      fun s hsc ↦ Set.subset_sUnion_of_mem hsc⟩
    rcases hch.total hs₁ hs₂ with h12 | h21
    · exact (hc hs₂).2 V₁ (h12 hV₁) V₂ hV₂ hne
    · exact (hc hs₁).2 V₁ hV₁ V₂ (h21 hV₂) hne
  obtain ⟨s, hs_mem, hs_max⟩ := zorn_subset ℱ hchain
  have : DecidableEq s := Classical.decEq s
  set K₀ : Submodule ℂ H := ⨆ V ∈ s, (V† ∘L V).range
  set Ksub : Submodule ℂ H := K₀.topologicalClosure
  have hK_closed : IsClosed (Ksub : Set H) := K₀.isClosed_topologicalClosure
  have : CompleteSpace Ksub := hK_closed.completeSpace_coe
  set Q : H →L[ℂ] H := Ksub.starProjection
  set P : H →L[ℂ] H := 1 - Q
  have hQp : IsStarProjection Q := _root_.isStarProjection_starProjection
  have hPp : IsStarProjection P := hQp.one_sub
  have hcomm_V : ∀ V ∈ s, ∀ a : M,
      (V† ∘L V) * (a : H →L[ℂ] H) =
        (a : H →L[ℂ] H) * (V† ∘L V) := fun V hVs a ↦ by
    have heq := (hs_mem.1 V hVs).2.2 a
    have heq_adj : V† ∘L π a = (a : H →L[ℂ] H) ∘L V† := by
      have h := congrArg ContinuousLinearMap.adjoint ((hs_mem.1 V hVs).2.2 (star a))
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, star_star] at h
      have hsa : star ((star a : M) : H →L[ℂ] H) = (a : H →L[ℂ] H) := by
        change star (star (a : H →L[ℂ] H)) = (a : H →L[ℂ] H); exact star_star _
      rw [hsa] at h
      exact h.symm
    change (V† ∘L V) ∘L (a : H →L[ℂ] H) = (a : H →L[ℂ] H) ∘L (V† ∘L V)
    rw [ContinuousLinearMap.comp_assoc, heq, ← ContinuousLinearMap.comp_assoc,
      heq_adj, ContinuousLinearMap.comp_assoc]
  have hK_inv : ∀ a : M, ∀ y ∈ Ksub, (a : H →L[ℂ] H) y ∈ Ksub := fun a ↦ by
    have hclosed : IsClosed {y : H | (a : H →L[ℂ] H) y ∈ Ksub} :=
      hK_closed.preimage (a : H →L[ℂ] H).continuous
    have hK0 : (K₀ : Set H) ⊆ {y : H | (a : H →L[ℂ] H) y ∈ Ksub} := by
      have hsub : K₀ ≤ Submodule.comap (a : H →L[ℂ] H).toLinearMap Ksub := by
        refine iSup₂_le fun V hVs ↦ ?_
        rintro _ ⟨x, rfl⟩
        change (a : H →L[ℂ] H) ((V† ∘L V) x) ∈ Ksub
        have h1 : (a : H →L[ℂ] H) ((V† ∘L V) x) = (V† ∘L V) ((a : H →L[ℂ] H) x) :=
          (congrArg (fun S : H →L[ℂ] H ↦ S x) (hcomm_V V hVs a)).symm
        rw [h1]
        exact K₀.le_topologicalClosure (Submodule.mem_iSup_of_mem V
          (Submodule.mem_iSup_of_mem hVs ⟨(a : H →L[ℂ] H) x, rfl⟩))
      exact fun y hy ↦ hsub hy
    exact fun y hy ↦ (hclosed.closure_subset_iff.mpr hK0) hy
  have hQcomm : ∀ a : M, Q * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * Q := fun a ↦ by
    ext x
    change Q ((a : H →L[ℂ] H) x) = (a : H →L[ℂ] H) (Q x)
    have hsplit : x = Q x + (x - Q x) := by abel
    have hQx : Q x ∈ Ksub := Submodule.starProjection_apply_mem Ksub x
    have hQx_orth : x - Q x ∈ Ksubᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have haQx : (a : H →L[ℂ] H) (Q x) ∈ Ksub := hK_inv a (Q x) hQx
    have ha_orth : (a : H →L[ℂ] H) (x - Q x) ∈ Ksubᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu' : (star a : H →L[ℂ] H) u ∈ Ksub := hK_inv (star a) u hu
      have hadj : ⟪u, (a : H →L[ℂ] H) (x - Q x)⟫_ℂ =
          ⟪(star a : H →L[ℂ] H) u, x - Q x⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [hadj]
      exact (Submodule.mem_orthogonal Ksub _).mp hQx_orth _ hu'
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, Submodule.starProjection_eq_self_iff.mpr haQx,
      (Submodule.starProjection_apply_eq_zero_iff Ksub).mpr ha_orth, add_zero]
  have hPcomm : ∀ a : M, P * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * P := fun a ↦ by
    change (1 - Q) * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * (1 - Q)
    rw [sub_mul, mul_sub, one_mul, mul_one, hQcomm a]
  have hP0 : P = 0 := by
    by_contra hPnz
    obtain ⟨V₀, hV₀_nz, hV₀_proj, hPV₀, hV₀_equiv⟩ :=
      exists_equivariant_partialIsometry_under hT hτ_tr hτ_proj π ι hπ_apply hnorm_sq hdense
        P hPp hPnz hPcomm
    have hP_orth_s : ∀ V ∈ s, P ∘L (V† ∘L V) = 0 := fun V hVs ↦ by
      ext x
      have hxK : (V† ∘L V) x ∈ Ksub :=
        K₀.le_topologicalClosure (Submodule.mem_iSup_of_mem V
          (Submodule.mem_iSup_of_mem hVs ⟨x, rfl⟩))
      change (1 - Ksub.starProjection) ((V† ∘L V) x) = 0
      rw [sub_apply, one_apply_eq_self, Submodule.starProjection_eq_self_iff.mpr hxK, sub_self]
    have horth_left : ∀ V ∈ s, (V₀† ∘L V₀) ∘L (V† ∘L V) = 0 := fun V hVs ↦ by
      have hV₀P : (V₀† ∘L V₀) ∘L P = V₀† ∘L V₀ := by
        have h := congrArg ContinuousLinearMap.adjoint hPV₀
        rw [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.star_eq_adjoint, hPp.isSelfAdjoint.star_eq,
          hV₀_proj.isSelfAdjoint.star_eq] at h
        exact h
      calc (V₀† ∘L V₀) ∘L (V† ∘L V)
          = ((V₀† ∘L V₀) ∘L P) ∘L (V† ∘L V) := by rw [hV₀P]
        _ = (V₀† ∘L V₀) ∘L (P ∘L (V† ∘L V)) := by
            rw [ContinuousLinearMap.comp_assoc]
        _ = 0 := by rw [hP_orth_s V hVs, ContinuousLinearMap.comp_zero]
    have horth_right : ∀ V ∈ s, (V† ∘L V) ∘L (V₀† ∘L V₀) = 0 := fun V hVs ↦ by
      have h := congrArg ContinuousLinearMap.adjoint (horth_left V hVs)
      rw [ContinuousLinearMap.adjoint_comp, map_zero, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.star_eq_adjoint, hV₀_proj.isSelfAdjoint.star_eq,
        (hs_mem.1 V hVs).2.1.isSelfAdjoint.star_eq] at h
      exact h
    have hV₀_not_mem : V₀ ∉ s := fun hmem ↦ by
      have h0 := horth_left V₀ hmem
      have hidem : (V₀† ∘L V₀) ∘L (V₀† ∘L V₀) = V₀† ∘L V₀ :=
        hV₀_proj.isIdempotentElem.eq
      rw [hidem] at h0
      have hnorm : ‖V₀‖ ^ 2 = 0 := by
        rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, h0, norm_zero]
      exact hV₀_nz (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    have hins_mem : insert V₀ s ∈ ℱ := by
      refine ⟨?_, ?_⟩
      · rintro V (rfl | hVs)
        · exact ⟨hV₀_nz, hV₀_proj, hV₀_equiv⟩
        · exact hs_mem.1 V hVs
      · rintro V₁ (rfl | hV₁) V₂ (rfl | hV₂) hne
        · exact (hne rfl).elim
        · exact horth_left V₂ hV₂
        · exact horth_right V₁ hV₁
        · exact hs_mem.2 V₁ hV₁ V₂ hV₂ hne
    exact hV₀_not_mem (hs_max hins_mem (Set.subset_insert V₀ s) (Set.mem_insert V₀ s))
  have hQ1 : Q = 1 := (sub_eq_zero.mp hP0).symm
  have hK_top : Ksub = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := Submodule.starProjection_apply_mem Ksub x
    simpa [Q, hQ1] using hx
  have hQF_proj : ∀ F : Finset s,
      IsStarProjection (∑ V ∈ F, (V.val† ∘L V.val)) := fun F ↦ by
    refine ⟨?_, ?_⟩
    · change (∑ V ∈ F, (V.val† ∘L V.val)) * (∑ V ∈ F, (V.val† ∘L V.val)) =
        ∑ V ∈ F, (V.val† ∘L V.val)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun V hVF ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single V]
      · exact (hs_mem.1 V.val V.property).2.1.isIdempotentElem.eq
      · intro W _ hWV
        exact hs_mem.2 V.val V.property W.val W.property (fun h ↦ hWV (Subtype.ext h.symm))
      · intro h; exact (h hVF).elim
    · rw [IsSelfAdjoint, star_sum]
      exact Finset.sum_congr rfl fun V _ ↦ (hs_mem.1 V.val V.property).2.1.isSelfAdjoint.star_eq
  have hQF_vec : ∀ (F : Finset s) (x : H),
      ‖x - (∑ V ∈ F, (V.val† ∘L V.val)) x‖ ^ 2 =
        ‖x‖ ^ 2 - ∑ V ∈ F, ‖V.val x‖ ^ 2 := fun F x ↦ by
    set QF : H →L[ℂ] H := ∑ V ∈ F, (V.val† ∘L V.val)
    have hQpF : IsStarProjection QF := hQF_proj F
    have hre_sq : ∀ r : ℝ, ((RCLike.ofReal (K := ℂ) r) ^ 2).re = r ^ 2 := fun r ↦ by
      rw [← map_pow]; exact Complex.ofReal_re (r ^ 2)
    have h1 : ‖x - QF x‖ ^ 2 = ‖x‖ ^ 2 - (⟪x, QF x⟫_ℂ).re := by
      have h0 : ⟪x - QF x, x - QF x⟫_ℂ = ⟪x, x⟫_ℂ - ⟪x, QF x⟫_ℂ := by
        have hself : ⟪QF x, QF x⟫_ℂ = ⟪x, QF x⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            hQpF.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hQpF.isIdempotentElem.eq]
        have hsym : ⟪QF x, x⟫_ℂ = ⟪x, QF x⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            hQpF.isSelfAdjoint.star_eq]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hself, hsym]
        ring
      have hre := congrArg Complex.re h0
      simp only [inner_self_eq_norm_sq_to_K, Complex.sub_re, hre_sq] at hre
      exact hre
    have h2 : (⟪x, QF x⟫_ℂ).re = ∑ V ∈ F, ‖V.val x‖ ^ 2 := by
      simp only [QF, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      exact hre_sq ‖V.val x‖
    rw [h1, h2]
  have hK0_fin : ∀ y ∈ K₀, ∃ F₀ : Finset s,
      ∀ F : Finset s, F₀ ⊆ F → (∑ V ∈ F, (V.val† ∘L V.val)) y = y := by
    intro y hy
    have hmem : y ∈ Submodule.span ℂ (⋃ V ∈ s, ((V† ∘L V).range : Set H)) := by
      have hspan : K₀ ≤ Submodule.span ℂ (⋃ V ∈ s, ((V† ∘L V).range : Set H)) :=
        iSup₂_le fun V hVs _ hx ↦ Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨V, hVs, hx⟩)
      exact hspan hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro z hz
      rw [Set.mem_iUnion₂] at hz
      obtain ⟨V, hVs, x, rfl⟩ := hz
      refine ⟨{⟨V, hVs⟩}, fun F hF ↦ ?_⟩
      have hVF : (⟨V, hVs⟩ : s) ∈ F := hF (Finset.mem_singleton_self _)
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single ⟨V, hVs⟩]
      · exact congrArg (fun S : H →L[ℂ] H ↦ S x) (hs_mem.1 V hVs).2.1.isIdempotentElem.eq
      · intro W _ hWV
        exact congrArg (fun S : H →L[ℂ] H ↦ S x)
          (hs_mem.2 W.val W.property V hVs (fun h ↦ hWV (Subtype.ext h)))
      · intro h; exact (h hVF).elim
    · exact ⟨∅, fun F _ ↦ map_zero _⟩
    · rintro y₁ y₂ _ _ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
      refine ⟨F₁ ∪ F₂, fun F hF ↦ ?_⟩
      rw [map_add, hF₁ F (Finset.subset_union_left.trans hF),
        hF₂ F (Finset.subset_union_right.trans hF)]
    · rintro c y₁ _ ⟨F₁, hF₁⟩
      exact ⟨F₁, fun F hF ↦ by rw [map_smul, hF₁ F hF]⟩
  have hhasSum_vec : ∀ x : H, HasSum (fun V : s ↦ (V.val† ∘L V.val) x) x := fun x ↦ by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hx_mem : x ∈ closure (K₀ : Set H) := by
      have : x ∈ Ksub := hK_top ▸ Submodule.mem_top
      exact this
    rw [Metric.mem_closure_iff] at hx_mem
    obtain ⟨y, hyK0, hxy⟩ := hx_mem ε hε
    obtain ⟨F₀, hF₀⟩ := hK0_fin y hyK0
    refine ⟨F₀, fun F hF ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hsum_eq : ∑ V ∈ F, (V.val† ∘L V.val) x = (∑ V ∈ F, (V.val† ∘L V.val)) x := by
      rw [FunLike.coe_sum, Finset.sum_apply]
    rw [hsum_eq]
    have hdiff : x - (∑ V ∈ F, (V.val† ∘L V.val)) x =
        (1 - ∑ V ∈ F, (V.val† ∘L V.val)) (x - y) := by
      rw [sub_apply, one_apply_eq_self, map_sub, hF₀ F hF]
      abel
    rw [hdiff]
    have hPnorm : ‖(1 - ∑ V ∈ F, (V.val† ∘L V.val))‖ ≤ 1 := by
      have hp := (hQF_proj F).one_sub
      have hsq : ‖(1 - ∑ V ∈ F, (V.val† ∘L V.val))‖ ^ 2 = ‖(1 - ∑ V ∈ F, (V.val† ∘L V.val))‖ := by
        rw [sq, ← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
      nlinarith [norm_nonneg (1 - ∑ V ∈ F, (V.val† ∘L V.val))]
    calc ‖(1 - ∑ V ∈ F, (V.val† ∘L V.val)) (x - y)‖
        ≤ ‖(1 - ∑ V ∈ F, (V.val† ∘L V.val))‖ * ‖x - y‖ :=
          (1 - ∑ V ∈ F, (V.val† ∘L V.val)).le_opNorm _
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hPnorm (norm_nonneg _)
      _ = dist x y := by rw [one_mul, dist_eq_norm]
      _ < ε := hxy
  have hhasSum_norm : ∀ x : H,
      HasSum (fun V : s ↦ ‖V.val x‖ ^ 2) (‖x‖ ^ 2) := fun x ↦ by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hv := hhasSum_vec x
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hv
    obtain ⟨F₀, hF₀⟩ := hv (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨F₀, fun F hF ↦ ?_⟩
    have hdist : ‖x - (∑ V ∈ F, (V.val† ∘L V.val)) x‖ < Real.sqrt ε := by
      have h := hF₀ F hF
      rw [dist_eq_norm, norm_sub_rev] at h
      simpa [FunLike.coe_sum, Finset.sum_apply] using h
    have hdiff_eq := hQF_vec F x
    rw [Real.dist_eq, abs_sub_comm]
    have hnn : 0 ≤ ‖x‖ ^ 2 - ∑ V ∈ F, ‖V.val x‖ ^ 2 := by
      rw [← hdiff_eq]; positivity
    rw [abs_of_nonneg hnn, ← hdiff_eq]
    calc ‖x - (∑ V ∈ F, (V.val† ∘L V.val)) x‖ ^ 2
        < (Real.sqrt ε) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (x - (∑ V ∈ F, (V.val† ∘L V.val)) x)]) hdist
      _ = ε := Real.sq_sqrt hε.le
  exact ⟨s, fun V hV ↦ (hs_mem.1 V hV).2.2, hhasSum_norm, hhasSum_vec⟩

private lemma exists_hypertrace_of_rep {D : M → ℝ≥0∞}
    (hM : M.IsInjective) (hT : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    (π : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : M →L[ℂ] K)
    (hπ_apply : ∀ a b : M, π a (ι b) = ι (a * b))
    (hnorm_sq : ∀ a : M, ‖ι a‖ ^ 2 = (τ (star a * a)).re)
    (hdense : DenseRange ι) :
    ∃ Φ : (K →L[ℂ] K) →ₚ[ℂ] ℂ,
      Φ 1 = 1 ∧
      (∀ a : M, Φ (π a) = τ a) ∧
      (∀ (a : M) (S : K →L[ℂ] K), Φ (π a * S) = Φ (S * π a)) := by
  obtain ⟨s, hs_equiv, hs_norm, hs_vec⟩ :=
    exists_equivariant_isometry_resolution hT hτ_tr hτ_proj π ι hπ_apply hnorm_sq hdense
  have hs_summable : ∀ (S : K →L[ℂ] K) (x y : H),
      Summable (fun V : s ↦ ⟪S (V.val y), V.val x⟫_ℂ) := fun S x y ↦ by
    have hmaj : Summable (fun V : s ↦ (‖S‖ / 2) * (‖V.val y‖ ^ 2 + ‖V.val x‖ ^ 2)) :=
      ((hs_norm y).summable.add (hs_norm x).summable).mul_left (‖S‖ / 2)
    refine Summable.of_norm_bounded hmaj fun V ↦ ?_
    have hsq : ‖V.val y‖ * ‖V.val x‖ ≤ (‖V.val y‖ ^ 2 + ‖V.val x‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖V.val y‖ - ‖V.val x‖)]
    calc ‖⟪S (V.val y), V.val x⟫_ℂ‖
        ≤ ‖S (V.val y)‖ * ‖V.val x‖ := norm_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖V.val y‖) * ‖V.val x‖ :=
          mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
      _ = ‖S‖ * (‖V.val y‖ * ‖V.val x‖) := by ring
      _ ≤ ‖S‖ * ((‖V.val y‖ ^ 2 + ‖V.val x‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hsq (norm_nonneg S)
      _ = (‖S‖ / 2) * (‖V.val y‖ ^ 2 + ‖V.val x‖ ^ 2) := by ring
  have hs_bound : ∀ (S : K →L[ℂ] K) (x y : H),
      ‖∑' V : s, ⟪S (V.val y), V.val x⟫_ℂ‖ ≤
        ‖S‖ * ‖y‖ * ‖x‖ := fun S x y ↦ by
    refine le_of_tendsto (hs_summable S x y).hasSum.norm
      (Filter.Eventually.of_forall fun F ↦ ?_)
    have hcs : ∑ V ∈ F, ‖V.val y‖ * ‖V.val x‖ ≤
        Real.sqrt (∑ V ∈ F, ‖V.val y‖ ^ 2) * Real.sqrt (∑ V ∈ F, ‖V.val x‖ ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq F
        (fun V : s ↦ ‖V.val y‖) (fun V : s ↦ ‖V.val x‖)
      have hr : (Real.sqrt (∑ V ∈ F, ‖V.val y‖ ^ 2) *
          Real.sqrt (∑ V ∈ F, ‖V.val x‖ ^ 2)) ^ 2 =
          (∑ V ∈ F, ‖V.val y‖ ^ 2) * (∑ V ∈ F, ‖V.val x‖ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have h1 : (∑ V ∈ F, ‖V.val y‖ * ‖V.val x‖) ^ 2 ≤
          (Real.sqrt (∑ V ∈ F, ‖V.val y‖ ^ 2) *
            Real.sqrt (∑ V ∈ F, ‖V.val x‖ ^ 2)) ^ 2 :=
        hr.symm ▸ h
      exact le_of_sq_le_sq h1 (by positivity)
    have hFy : ∑ V ∈ F, ‖V.val y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← (hs_norm y).tsum_eq]
      exact (hs_norm y).summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
    have hFx : ∑ V ∈ F, ‖V.val x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← (hs_norm x).tsum_eq]
      exact (hs_norm x).summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
    calc ‖∑ V ∈ F, ⟪S (V.val y), V.val x⟫_ℂ‖
        ≤ ∑ V ∈ F, ‖⟪S (V.val y), V.val x⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ V ∈ F, ‖S‖ * (‖V.val y‖ * ‖V.val x‖) := Finset.sum_le_sum fun V _ ↦ by
          calc ‖⟪S (V.val y), V.val x⟫_ℂ‖
              ≤ ‖S (V.val y)‖ * ‖V.val x‖ := norm_inner_le_norm _ _
            _ ≤ (‖S‖ * ‖V.val y‖) * ‖V.val x‖ :=
                mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
            _ = ‖S‖ * (‖V.val y‖ * ‖V.val x‖) := by ring
      _ = ‖S‖ * ∑ V ∈ F, ‖V.val y‖ * ‖V.val x‖ := by rw [← Finset.mul_sum]
      _ ≤ ‖S‖ * (Real.sqrt (∑ V ∈ F, ‖V.val y‖ ^ 2) *
            Real.sqrt (∑ V ∈ F, ‖V.val x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (norm_nonneg S)
      _ ≤ ‖S‖ * (Real.sqrt (‖y‖ ^ 2) * Real.sqrt (‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt hFy) (Real.sqrt_le_sqrt hFx)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg S)
      _ = ‖S‖ * ‖y‖ * ‖x‖ := by
          rw [Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x)]; ring
  let φ_func : (K →L[ℂ] K) → H → StrongDual ℂ H := fun S y ↦
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∑' V : s, ⟪S (V.val y), V.val x⟫_ℂ
        map_add' := fun x₁ x₂ ↦ by
          simp_rw [map_add, inner_add_right]
          exact (hs_summable S x₁ y).tsum_add (hs_summable S x₂ y)
        map_smul' := fun c x ↦ by
          simp_rw [map_smul, inner_smul_right, RingHom.id_apply]
          exact tsum_mul_left }
      (‖S‖ * ‖y‖) (fun x ↦ hs_bound S x y)
  let Ψfun : (K →L[ℂ] K) → (H →L[ℂ] H) := fun S ↦
    LinearMap.mkContinuous
      { toFun := fun y ↦ (InnerProductSpace.toDual ℂ H).symm (φ_func S y)
        map_add' := fun y₁ y₂ ↦ by
          refine ext_inner_right ℂ fun x ↦ ?_
          rw [inner_add_left]
          have h : ∀ y : H, ⟪(InnerProductSpace.toDual ℂ H).symm (φ_func S y), x⟫_ℂ =
              ∑' V : s, ⟪S (V.val y), V.val x⟫_ℂ := fun y ↦ by
            have h0 := congrArg (fun f : StrongDual ℂ H ↦ f x)
              ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func S y))
            rw [InnerProductSpace.toDual_apply_apply] at h0
            exact h0
          rw [h, h, h]
          simp_rw [map_add, inner_add_left]
          exact (hs_summable S x y₁).tsum_add (hs_summable S x y₂)
        map_smul' := fun c y ↦ by
          refine ext_inner_right ℂ fun x ↦ ?_
          rw [RingHom.id_apply, inner_smul_left]
          have h : ∀ w : H, ⟪(InnerProductSpace.toDual ℂ H).symm (φ_func S w), x⟫_ℂ =
              ∑' V : s, ⟪S (V.val w), V.val x⟫_ℂ := fun w ↦ by
            have h0 := congrArg (fun f : StrongDual ℂ H ↦ f x)
              ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func S w))
            rw [InnerProductSpace.toDual_apply_apply] at h0
            exact h0
          rw [h, h]
          simp_rw [map_smul, inner_smul_left]
          exact tsum_mul_left }
      ‖S‖ (fun y ↦ by
        change ‖(InnerProductSpace.toDual ℂ H).symm (φ_func S y)‖ ≤ _
        rw [(InnerProductSpace.toDual ℂ H).symm.norm_map]
        exact LinearMap.mkContinuous_norm_le _ (by positivity) _)
  have hΨ_inner : ∀ (S : K →L[ℂ] K) (x y : H),
      ⟪x, Ψfun S y⟫_ℂ = ∑' V : s, ⟪V.val x, S (V.val y)⟫_ℂ := fun S x y ↦ by
    have h1 : ⟪Ψfun S y, x⟫_ℂ = ∑' V : s, ⟪S (V.val y), V.val x⟫_ℂ := by
      have h0 := congrArg (fun f : StrongDual ℂ H ↦ f x)
        ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func S y))
      rw [InnerProductSpace.toDual_apply_apply] at h0
      exact h0
    rw [← inner_conj_symm, h1]
    have hconj := (Complex.conjCLE.toContinuousLinearMap.map_tsum (hs_summable S x y))
    simpa [inner_conj_symm] using hconj
  have hΨ_summable_xy : ∀ (S : K →L[ℂ] K) (x y : H),
      Summable (fun V : s ↦ ⟪V.val x, S (V.val y)⟫_ℂ) := fun S x y ↦ by
    have h := ((hs_summable S x y).hasSum.map Complex.conjCLE.toLinearMap
      Complex.conjCLE.continuous).summable
    simpa [Function.comp_def, inner_conj_symm] using h
  let Ψ : (K →L[ℂ] K) →ₚ[ℂ] (H →L[ℂ] H) :=
    PositiveLinearMap.mk₀
      { toFun := Ψfun
        map_add' := fun S₁ S₂ ↦ by
          refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
          rw [add_apply, inner_add_right, hΨ_inner, hΨ_inner, hΨ_inner]
          simp_rw [add_apply, inner_add_right]
          exact (hΨ_summable_xy S₁ x y).tsum_add (hΨ_summable_xy S₂ x y)
        map_smul' := fun c S ↦ by
          refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
          rw [RingHom.id_apply, smul_apply, inner_smul_right, hΨ_inner, hΨ_inner]
          simp_rw [smul_apply, inner_smul_right]
          exact tsum_mul_left }
      (fun S hS ↦ by
        rw [ContinuousLinearMap.nonneg_iff_isPositive]
        have hSpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hS
        refine ⟨?_, fun x ↦ ?_⟩
        · intro x y
          change ⟪Ψfun S x, y⟫_ℂ = ⟪x, Ψfun S y⟫_ℂ
          rw [← inner_conj_symm (Ψfun S x) y, hΨ_inner, hΨ_inner]
          have hconj := Complex.conjCLE.toContinuousLinearMap.map_tsum (hΨ_summable_xy S y x)
          change Complex.conjCLE.toContinuousLinearMap (∑' V : s, ⟪V.val y, S (V.val x)⟫_ℂ) = _
          rw [hconj]
          refine tsum_congr fun V ↦ ?_
          change (starRingEnd ℂ) ⟪V.val y, S (V.val x)⟫_ℂ = ⟪V.val x, S (V.val y)⟫_ℂ
          rw [inner_conj_symm]
          exact hSpos.1 (V.val x) (V.val y)
        · change 0 ≤ (Ψfun S).reApplyInnerSelf x
          rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm,
            RCLike.conj_re, RCLike.re_eq_complex_re,
            hΨ_inner, ← Complex.reCLM_apply, Complex.reCLM.map_tsum (hΨ_summable_xy S x x)]
          refine tsum_nonneg fun V ↦ ?_
          have hV := hSpos.2 (V.val x)
          rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm,
            RCLike.conj_re, RCLike.re_eq_complex_re] at hV
          exact hV)
  have hΨ1 : Ψ 1 = 1 := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    change ⟪x, Ψfun 1 y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [hΨ_inner]
    have h1 : ∀ V : s, ⟪V.val x, (1 : K →L[ℂ] K) (V.val y)⟫_ℂ =
        ⟪x, (V.val† ∘L V.val) y⟫_ℂ := fun V ↦ by
      simp [ContinuousLinearMap.adjoint_inner_right]
    simp_rw [h1]
    have hinner := (InnerProductSpace.toDual ℂ H x).map_tsum (hs_vec y).summable
    rw [(hs_vec y).tsum_eq] at hinner
    simpa [InnerProductSpace.toDual_apply_apply] using hinner.symm
  have hΨ_left : ∀ (a : M) (S : K →L[ℂ] K),
      Ψ (π a * S) = (a : H →L[ℂ] H) * Ψ S := fun a S ↦ by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    change ⟪x, Ψfun (π a * S) y⟫_ℂ = ⟪x, ((a : H →L[ℂ] H) * Ψfun S) y⟫_ℂ
    rw [hΨ_inner, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hΨ_inner]
    refine tsum_congr fun V ↦ ?_
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    have heq := congrArg (fun T : H →L[ℂ] K ↦ T x) (hs_equiv V.val V.property (star a))
    simp only [ContinuousLinearMap.comp_apply] at heq
    rw [← heq]
    rfl
  have hΨ_right : ∀ (S : K →L[ℂ] K) (a : M),
      Ψ (S * π a) = Ψ S * (a : H →L[ℂ] H) := fun S a ↦ by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    change ⟪x, Ψfun (S * π a) y⟫_ℂ = ⟪x, (Ψfun S * (a : H →L[ℂ] H)) y⟫_ℂ
    rw [hΨ_inner, mul_apply_eq_comp, hΨ_inner]
    refine tsum_congr fun V ↦ ?_
    rw [mul_apply_eq_comp]
    have heq := congrArg (fun T : H →L[ℂ] K ↦ T y) (hs_equiv V.val V.property a)
    simp only [ContinuousLinearMap.comp_apply] at heq
    rw [← heq]
  obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp hM
  let Φ : (K →L[ℂ] K) →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun S ↦ τ (E (Ψ S))
        map_add' := fun S₁ S₂ ↦ by rw [map_add, map_add, map_add]
        map_smul' := fun c S ↦ by rw [map_smul, map_smul, map_smul, RingHom.id_apply] }
      (fun S hS ↦ map_nonneg τ (map_nonneg E (map_nonneg Ψ hS)))
  refine ⟨Φ, ?_, ?_, ?_⟩
  · change τ (E (Ψ 1)) = 1
    rw [hΨ1, map_one E, hτ_tr.1]
  · intro a
    change τ (E (Ψ (π a))) = τ a
    have h1 : Ψ (π a) = (a : H →L[ℂ] H) * Ψ 1 := by
      simpa using hΨ_left a 1
    rw [h1, hΨ1, mul_one]
    change τ (E (M.toStarSubalgebra.subtype a)) = τ a
    rw [E.map_inclusion a]
  · intro a S
    change τ (E (Ψ (π a * S))) = τ (E (Ψ (S * π a)))
    rw [hΨ_left a S, hΨ_right S a]
    change τ (E (M.toStarSubalgebra.subtype a * Ψ S)) =
      τ (E (Ψ S * M.toStarSubalgebra.subtype a))
    rw [E.map_mul_left a (Ψ S), E.map_mul_right (Ψ S) a, hτ_tr.2]

/-- **Existence of a hypertrace on an injective Type $\mathrm{II}_1$ factor**: if `M` is an
injective concrete Type $\mathrm{II}_1$ factor with normal faithful tracial state `τ`, then there
exists a positive linear functional $\Phi : \mathcal{B}(L^2(M, \tau)) \to_{\mathrm{p}} \mathbb{C}$
with $\Phi(1) = 1$, $\Phi(\pi_\tau(a)) = \tau(a)$, and
$\Phi(\pi_\tau(a) S) = \Phi(S \pi_\tau(a))$ for all $a \in M$ and
$S \in \mathcal{B}(L^2(M, \tau))$. -/
theorem exists_hypertrace_of_isInjective {D : M → ℝ≥0∞}
    (hM : M.IsInjective) (hT : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ)) :
    ∃ Φ : (τ.GNS →L[ℂ] τ.GNS) →ₚ[ℂ] ℂ,
      Φ 1 = 1 ∧
      (∀ a : M, Φ (τ.gnsStarAlgHom a) = τ a) ∧
      (∀ (a : M) (S : τ.GNS →L[ℂ] τ.GNS),
        Φ (τ.gnsStarAlgHom a * S) = Φ (S * τ.gnsStarAlgHom a)) :=
  exists_hypertrace_of_rep hM hT hτ_tr hτ_proj τ.gnsStarAlgHom τ.toGNS
    (gnsStarAlgHom_apply_toGNS τ) (norm_toGNS_sq_eq_re τ) τ.denseRange_toGNS

end Hypertrace

end VonNeumannAlgebra
