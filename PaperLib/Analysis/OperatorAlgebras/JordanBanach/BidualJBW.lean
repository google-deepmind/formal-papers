/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.BidualPreHilbert

import Mathlib.Tactic.Positivity

/-!
# The Bidual JBW-Algebra Structure (`JBAlgebra (Bidual A)`)

Following Hanche-Olsen and Størmer, *Jordan Operator Algebras* (Pitman, 1984), Theorem 4.4.3,
this module endows the Banach bidual `Bidual A` of any unital JB-algebra `A` with its canonical
separately weak*-continuous Jordan product, proving `JBAlgebra (Bidual A)` and constructing
the isometric unital Jordan embedding `toBidual : A →ⱼ[ℝ] Bidual A`.

## Main Results

* `bidualSq` and `instMulBidual`: Jordan square `φ^2(ρ) = ‖bidualEta hρ φ‖^2` and polarized
  Jordan product on `Bidual A`.
* `exists_mul_dual_functional`: separate weak*-continuity of multiplication in `Bidual A`.
* `bidual_jordan`: the full Jordan identity `((φ * φ) * ψ) * φ = (φ * φ) * (ψ * φ)` on `Bidual A`.
* `instJBAlgebraBidual`: `JBAlgebra (Bidual A)` (Hanche-Olsen and Størmer, Theorem 4.4.3).
* `toBidual` and `isometry_toBidual`: canonical isometric unital Jordan embedding
  `A →ⱼ[ℝ] Bidual A`.

## References

* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Monographs and Studies in
  Mathematics, Vol. 21, Pitman, Boston, 1984, Chapter 4 (Theorem 4.4.3).
-/

public section

noncomputable section

open Filter Topology PaperLib.CommJordan PaperLib.JordanBanach
open JBAlgebra.OrderStateCone
open scoped JordanAlgHom InnerProductSpace

namespace PaperLib.JBAlgebra.BidualJBW

section BidualJBStructure

variable {A : Type*} [JBAlgebra A]

/-- Affinity of `ρ ↦ ‖bidualEta hρ φ‖^2` on `K(A)`. -/
private lemma norm_bidualEta_sq_affine (φ : Bidual A)
    {ρ₁ ρ₂ : StrongDual ℝ A} (hρ₁ : IsJBState ρ₁) (hρ₂ : IsJBState ρ₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hρ : IsJBState (t • ρ₁ + (1 - t) • ρ₂)) :
    ‖bidualEta hρ φ‖ ^ 2 = t * ‖bidualEta hρ₁ φ‖ ^ 2 + (1 - t) * ‖bidualEta hρ₂ φ‖ ^ 2 := by
  let ρs : Fin 3 → StrongDual ℝ A := ![ρ₁, ρ₂, t • ρ₁ + (1 - t) • ρ₂]
  have hρs : ∀ i : Fin 3, IsJBState (ρs i) := fun i ↦ by fin_cases i <;> assumption
  have hclose : ∀ ε > 0, |‖bidualEta hρ φ‖ ^ 2 -
      (t * ‖bidualEta hρ₁ φ‖ ^ 2 + (1 - t) * ‖bidualEta hρ₂ φ‖ ^ 2)| < ε := by
    intro ε hε
    let M : ℝ := 2 * ‖φ‖ + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := min 1 (ε / (3 * M))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨a, ha, happrox⟩ := exists_strong_approx φ ρs hρs hδ
    have hdiff_sq : ∀ (i : Fin 3),
        |ρs i (a * a) - ‖bidualEta (hρs i) φ‖ ^ 2| ≤ M * δ := fun i ↦ by
      rw [← norm_stateEta_sq (hρs i) a]
      have h1 : |‖stateEta (hρs i) a‖ - ‖bidualEta (hρs i) φ‖| ≤
          ‖stateEta (hρs i) a - bidualEta (hρs i) φ‖ := abs_norm_sub_norm_le _ _
      have h2 : ‖stateEta (hρs i) a‖ + ‖bidualEta (hρs i) φ‖ ≤ M := by
        have ha1 := (norm_stateEta_le (hρs i) a).trans ha
        have hφ1 := norm_bidualEta_le (hρs i) φ
        linarith
      have hfac : ‖stateEta (hρs i) a‖ ^ 2 - ‖bidualEta (hρs i) φ‖ ^ 2 =
          (‖stateEta (hρs i) a‖ - ‖bidualEta (hρs i) φ‖) *
            (‖stateEta (hρs i) a‖ + ‖bidualEta (hρs i) φ‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc
        |‖stateEta (hρs i) a‖ - ‖bidualEta (hρs i) φ‖| *
            (‖stateEta (hρs i) a‖ + ‖bidualEta (hρs i) φ‖)
            ≤ δ * M := mul_le_mul (h1.trans (happrox i).le) h2
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ.le
        _ = M * δ := mul_comm _ _
    have hlin : ρs 2 (a * a) = t * ρs 0 (a * a) + (1 - t) * ρs 1 (a * a) := by
      simp [ρs]
    have hd0 := hdiff_sq 0
    have hd1 := hdiff_sq 1
    have hd2 := hdiff_sq 2
    have hMδ : M * δ ≤ ε / 3 := by
      have : δ ≤ ε / (3 * M) := min_le_right _ _
      calc
        M * δ ≤ M * (ε / (3 * M)) := mul_le_mul_of_nonneg_left this hM.le
        _ = ε / 3 := by field_simp [hM.ne']
    have h0' : |t * (ρs 0 (a * a) - ‖bidualEta hρ₁ φ‖ ^ 2)| ≤ t * (M * δ) := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left hd0 ht0
    have h1' : |(1 - t) * (ρs 1 (a * a) - ‖bidualEta hρ₂ φ‖ ^ 2)| ≤ (1 - t) * (M * δ) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hd1 (by linarith)
    have htri : |‖bidualEta hρ φ‖ ^ 2 -
        (t * ‖bidualEta hρ₁ φ‖ ^ 2 + (1 - t) * ‖bidualEta hρ₂ φ‖ ^ 2)| ≤ 2 * (M * δ) := by
      have heq2 : ‖bidualEta (hρs 2) φ‖ = ‖bidualEta hρ φ‖ := rfl
      have hid : ‖bidualEta hρ φ‖ ^ 2 -
          (t * ‖bidualEta hρ₁ φ‖ ^ 2 + (1 - t) * ‖bidualEta hρ₂ φ‖ ^ 2) =
          -(ρs 2 (a * a) - ‖bidualEta (hρs 2) φ‖ ^ 2) +
            t * (ρs 0 (a * a) - ‖bidualEta hρ₁ φ‖ ^ 2) +
            (1 - t) * (ρs 1 (a * a) - ‖bidualEta hρ₂ φ‖ ^ 2) := by
        rw [hlin, heq2]; ring
      rw [hid]
      calc
        |-(ρs 2 (a * a) - ‖bidualEta (hρs 2) φ‖ ^ 2) +
            t * (ρs 0 (a * a) - ‖bidualEta hρ₁ φ‖ ^ 2) +
            (1 - t) * (ρs 1 (a * a) - ‖bidualEta hρ₂ φ‖ ^ 2)|
            ≤ |-(ρs 2 (a * a) - ‖bidualEta (hρs 2) φ‖ ^ 2) +
                t * (ρs 0 (a * a) - ‖bidualEta hρ₁ φ‖ ^ 2)| +
              |(1 - t) * (ρs 1 (a * a) - ‖bidualEta hρ₂ φ‖ ^ 2)| := abs_add_le _ _
        _ ≤ |-(ρs 2 (a * a) - ‖bidualEta (hρs 2) φ‖ ^ 2)| +
              |t * (ρs 0 (a * a) - ‖bidualEta hρ₁ φ‖ ^ 2)| +
              |(1 - t) * (ρs 1 (a * a) - ‖bidualEta hρ₂ φ‖ ^ 2)| := by
                gcongr; exact abs_add_le _ _
        _ ≤ M * δ + t * (M * δ) + (1 - t) * (M * δ) := by
                rw [abs_neg]; gcongr
        _ = 2 * (M * δ) := by ring
    linarith
  by_contra hne
  have hpos : 0 < |‖bidualEta hρ φ‖ ^ 2 -
      (t * ‖bidualEta hρ₁ φ‖ ^ 2 + (1 - t) * ‖bidualEta hρ₂ φ‖ ^ 2)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  exact lt_irrefl _ (hclose _ hpos)

private lemma exists_bidualSq_aux [Nontrivial A] (φ : Bidual A) :
    ∃ ψ : Bidual A, ‖ψ‖ ≤ ‖φ‖ ^ 2 ∧
      ∀ ρ : StrongDual ℝ A, IsJBState ρ →
        ψ.toDual ρ = @dite ℝ (IsJBState ρ) (Classical.propDecidable _)
          (fun h ↦ ‖bidualEta h φ‖ ^ 2) (fun _ ↦ 0) :=
  Bidual.exists_bidual_of_affine_state
    (fun ρ ↦ @dite ℝ (IsJBState ρ) (Classical.propDecidable _)
      (fun h ↦ ‖bidualEta h φ‖ ^ 2) (fun _ ↦ 0))
    (‖φ‖ ^ 2) (sq_nonneg _)
    (fun ρ hρ ↦ by
      rw [dite_eq_left hρ, abs_of_nonneg (sq_nonneg _)]
      have := norm_bidualEta_le hρ φ
      nlinarith [norm_nonneg (bidualEta hρ φ)])
    (fun ρ₁ ρ₂ hρ₁ hρ₂ t ht0 ht1 ↦ by
      have hρ : IsJBState (t • ρ₁ + (1 - t) • ρ₂) := by
        rw [isJBState_iff]
        refine ⟨?_, fun a ha ↦ ?_⟩
        · simp [hρ₁.map_one, hρ₂.map_one]
        · simp only [add_apply, smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg ht0 (hρ₁.nonneg_of_isPos ha))
            (mul_nonneg (sub_nonneg.mpr ht1) (hρ₂.nonneg_of_isPos ha))
      rw [dite_eq_left hρ₁, dite_eq_left hρ₂, dite_eq_left hρ]
      exact norm_bidualEta_sq_affine φ hρ₁ hρ₂ ht0 ht1 hρ)

/-- The Jordan square `φ^2` in `Bidual A`, uniquely determined by `φ^2(ρ) = ‖bidualEta hρ φ‖^2`. -/
def bidualSq (φ : Bidual A) : Bidual A :=
  @dite (Bidual A) (Nontrivial A) (Classical.propDecidable _)
    (fun hnt ↦ (@exists_bidualSq_aux A _ hnt φ).choose)
    (fun _ ↦ 0)

theorem bidualSq_apply_state (φ : Bidual A) {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) :
    (bidualSq φ).toDual ρ = ‖bidualEta hρ φ‖ ^ 2 := by
  by_cases hnt : Nontrivial A
  · unfold bidualSq
    rw [dite_eq_left hnt]
    have hspec := (@exists_bidualSq_aux A _ hnt φ).choose_spec
    have h2 := hspec.2 ρ hρ
    rw [dite_eq_left hρ] at h2
    exact h2
  · exfalso
    have hsub : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    have h10 : (1 : A) = 0 := Subsingleton.elim 1 0
    have h0 := hρ.map_one
    rw [h10, map_zero] at h0
    exact zero_ne_one h0

/-- Polarized Jordan product on `Bidual A`: `φ * ψ = (1/4) ((φ + ψ)^2 - (φ - ψ)^2)`. -/
instance instMulBidual : Mul (Bidual A) where
  mul φ ψ := (4 : ℝ)⁻¹ • (bidualSq (φ + ψ) - bidualSq (φ - ψ))

/-- Multiplicative identity `1 = ofElem 1` in `Bidual A`. -/
instance instOneBidual : One (Bidual A) where
  one := Bidual.ofElem 1

theorem bidual_mul_apply_state (φ ψ : Bidual A) {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) :
    (φ * ψ).toDual ρ = ⟪bidualEta hρ φ, bidualEta hρ ψ⟫_ℝ := by
  change (4 : ℝ)⁻¹ * ((bidualSq (φ + ψ)).toDual ρ - (bidualSq (φ - ψ)).toDual ρ) = _
  rw [bidualSq_apply_state (φ + ψ) hρ, bidualSq_apply_state (φ - ψ) hρ,
    map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
  ring

theorem bidual_mul_self_eq_sq (φ : Bidual A) : φ * φ = bidualSq φ := by
  apply Bidual.ext_of_state
  intro ρ hρ
  rw [bidual_mul_apply_state φ φ hρ, bidualSq_apply_state φ hρ, real_inner_self_eq_norm_sq]

/-- **Separate weak*-continuity of multiplication in `Bidual A`:**
for every `φ : Bidual A` and JB state `ρ`,
`(φ * ψ)(ρ) = ψ(stateHilbertToDual hρ (bidualEta hρ φ))`. -/
theorem bidual_mul_apply_state_eq_eval (φ ψ : Bidual A) {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) :
    (φ * ψ).toDual ρ = ψ.toDual (stateHilbertToDual hρ (bidualEta hρ φ)) := by
  rw [bidual_mul_apply_state φ ψ hρ, real_inner_comm, inner_bidualEta_eq]

/-- **Separate weak*-continuity for arbitrary `ω : StrongDual ℝ A`**:
for fixed `φ : Bidual A` and `ω : StrongDual ℝ A`, there exists `ω' : StrongDual ℝ A` such that
`(φ * ψ)(ω) = ψ(ω')` for all `ψ : Bidual A`. -/
theorem exists_mul_dual_functional (φ : Bidual A) (ω : StrongDual ℝ A) :
    ∃ ω' : StrongDual ℝ A, ∀ ψ : Bidual A, (φ * ψ).toDual ω = ψ.toDual ω' := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨0, fun ψ ↦ ?_⟩
    have hω0 : ω = 0 := by ext a; exact (Subsingleton.elim a 0) ▸ map_zero ω
    simp [hω0]
  · by_cases hω0 : ‖ω‖ = 0
    · refine ⟨0, fun ψ ↦ ?_⟩
      simp [norm_eq_zero.mp hω0]
    · have hpos : 0 < ‖ω‖ := lt_of_le_of_ne (norm_nonneg ω) (Ne.symm hω0)
      let ω₁ : StrongDual ℝ A := (‖ω‖⁻¹) • ω
      have hω₁ : ‖ω₁‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hω0]
      obtain ⟨ρ₁, ρ₂, t, hρ₁, hρ₂, _, _, heq⟩ := exists_jbState_sub_of_norm_le_one hω₁
      refine ⟨(‖ω‖ * t) • stateHilbertToDual hρ₁ (bidualEta hρ₁ φ) -
        (‖ω‖ * (1 - t)) • stateHilbertToDual hρ₂ (bidualEta hρ₂ φ), fun ψ ↦ ?_⟩
      have hω_eq : ω = (‖ω‖ * t) • ρ₁ - (‖ω‖ * (1 - t)) • ρ₂ := by
        have h1 : ω = ‖ω‖ • ω₁ := by simp [ω₁, smul_smul, mul_inv_cancel₀ hω0]
        conv_lhs => rw [h1, heq, smul_sub, smul_smul, smul_smul]
      conv_lhs => rw [hω_eq]
      rw [map_sub, map_smul, map_smul, bidual_mul_apply_state_eq_eval φ ψ hρ₁,
        bidual_mul_apply_state_eq_eval φ ψ hρ₂, map_sub, map_smul, map_smul]

theorem bidual_mul_comm (φ ψ : Bidual A) : φ * ψ = ψ * φ := by
  apply Bidual.ext_of_state
  intro ρ hρ
  rw [bidual_mul_apply_state φ ψ hρ, bidual_mul_apply_state ψ φ hρ, real_inner_comm]

theorem bidual_one_mul (φ : Bidual A) : (1 : Bidual A) * φ = φ := by
  apply Bidual.ext_of_state
  intro ρ hρ
  rw [bidual_mul_apply_state 1 φ hρ]
  change ⟪bidualEta hρ (Bidual.ofElem 1), bidualEta hρ φ⟫_ℝ = φ.toDual ρ
  rw [bidualEta_ofElem, real_inner_comm, bidualEta_apply_one]

theorem bidual_mul_one (φ : Bidual A) : φ * (1 : Bidual A) = φ := by
  rw [bidual_mul_comm, bidual_one_mul]

theorem bidual_left_distrib (φ ψ χ : Bidual A) : φ * (ψ + χ) = φ * ψ + φ * χ := by
  apply Bidual.ext_of_state
  intro ρ hρ
  rw [Bidual.toDual_add, add_apply, bidual_mul_apply_state φ (ψ + χ) hρ,
    bidual_mul_apply_state φ ψ hρ, bidual_mul_apply_state φ χ hρ, map_add, inner_add_right]

theorem bidual_right_distrib (φ ψ χ : Bidual A) : (φ + ψ) * χ = φ * χ + ψ * χ := by
  rw [bidual_mul_comm, bidual_left_distrib, bidual_mul_comm χ φ, bidual_mul_comm χ ψ]

theorem bidual_smul_mul (r : ℝ) (φ ψ : Bidual A) : (r • φ) * ψ = r • (φ * ψ) := by
  apply Bidual.ext_of_state
  intro ρ hρ
  rw [Bidual.toDual_smul, smul_apply, smul_eq_mul, bidual_mul_apply_state (r • φ) ψ hρ,
    bidual_mul_apply_state φ ψ hρ, map_smul, real_inner_smul_left]

theorem bidual_mul_smul (r : ℝ) (φ ψ : Bidual A) : φ * (r • ψ) = r • (φ * ψ) := by
  rw [bidual_mul_comm, bidual_smul_mul, bidual_mul_comm]

theorem bidual_zero_mul (φ : Bidual A) : (0 : Bidual A) * φ = 0 := by
  have := bidual_smul_mul (0 : ℝ) (0 : Bidual A) φ
  simpa using this

theorem bidual_mul_zero (φ : Bidual A) : φ * (0 : Bidual A) = 0 := by
  rw [bidual_mul_comm, bidual_zero_mul]

theorem ofElem_mul (a b : A) : Bidual.ofElem (a * b) = Bidual.ofElem a * Bidual.ofElem b := by
  apply Bidual.ext_of_state
  intro ρ hρ
  rw [bidual_mul_apply_state _ _ hρ, bidualEta_ofElem, bidualEta_ofElem, inner_stateEta,
    Bidual.ofElem_apply]

theorem bidual_norm_mul_le (φ ψ : Bidual A) : ‖φ * ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  refine Bidual.norm_le_of_forall_state (mul_nonneg (norm_nonneg φ) (norm_nonneg ψ)) fun ρ hρ ↦ ?_
  rw [bidual_mul_apply_state φ ψ hρ]
  calc
    |⟪bidualEta hρ φ, bidualEta hρ ψ⟫_ℝ|
        ≤ ‖bidualEta hρ φ‖ * ‖bidualEta hρ ψ‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖φ‖ * ‖ψ‖ := mul_le_mul (norm_bidualEta_le hρ φ) (norm_bidualEta_le hρ ψ)
        (norm_nonneg _) (norm_nonneg φ)

theorem bidual_norm_mul_self (φ : Bidual A) : ‖φ * φ‖ = ‖φ‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · simpa only [sq] using bidual_norm_mul_le φ φ
  · have hle : ‖φ‖ ≤ Real.sqrt ‖φ * φ‖ := by
      refine Bidual.norm_le_of_forall_state (Real.sqrt_nonneg _) fun ρ hρ ↦ ?_
      have h1 : |φ.toDual ρ| ≤ ‖bidualEta hρ φ‖ := by
        rw [← bidualEta_apply_one hρ φ]
        calc
          |⟪bidualEta hρ φ, stateEta hρ 1⟫_ℝ|
              ≤ ‖bidualEta hρ φ‖ * ‖stateEta hρ 1‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖bidualEta hρ φ‖ * 1 := by
              gcongr
              exact (norm_stateEta_le hρ 1).trans JBAlgebra.norm_one_le
          _ = ‖bidualEta hρ φ‖ := mul_one _
      have h2 : ‖bidualEta hρ φ‖ ^ 2 ≤ ‖φ * φ‖ := by
        rw [← bidualSq_apply_state φ hρ, ← bidual_mul_self_eq_sq φ]
        calc
          (φ * φ).toDual ρ ≤ |(φ * φ).toDual ρ| := le_abs_self _
          _ = ‖(φ * φ).toDual ρ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(φ * φ).toDual‖ * ‖ρ‖ := (φ * φ).toDual.le_opNorm ρ
          _ ≤ ‖φ * φ‖ * 1 := mul_le_mul_of_nonneg_left hρ.norm_le_one (norm_nonneg _)
          _ = ‖φ * φ‖ := mul_one _
      calc
        |φ.toDual ρ| ≤ ‖bidualEta hρ φ‖ := h1
        _ = Real.sqrt (‖bidualEta hρ φ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ‖φ * φ‖ := Real.sqrt_le_sqrt h2
    have hsq := mul_self_le_mul_self (norm_nonneg φ) hle
    rw [Real.mul_self_sqrt (norm_nonneg _), ← sq] at hsq
    exact hsq

theorem bidual_norm_mul_self_le_add (φ ψ : Bidual A) : ‖φ * φ‖ ≤ ‖φ * φ + ψ * ψ‖ := by
  refine Bidual.norm_le_of_forall_state (norm_nonneg _) fun ρ hρ ↦ ?_
  have h1 : 0 ≤ (φ * φ).toDual ρ := by
    rw [bidual_mul_apply_state φ φ hρ, real_inner_self_eq_norm_sq]; positivity
  have h2 : 0 ≤ (ψ * ψ).toDual ρ := by
    rw [bidual_mul_apply_state ψ ψ hρ, real_inner_self_eq_norm_sq]; positivity
  rw [abs_of_nonneg h1]
  calc
    (φ * φ).toDual ρ ≤ (φ * φ).toDual ρ + (ψ * ψ).toDual ρ := by linarith
    _ = (φ * φ + ψ * ψ).toDual ρ := rfl
    _ ≤ |(φ * φ + ψ * ψ).toDual ρ| := le_abs_self _
    _ = ‖(φ * φ + ψ * ψ).toDual ρ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖(φ * φ + ψ * ψ).toDual‖ * ‖ρ‖ := (φ * φ + ψ * ψ).toDual.le_opNorm ρ
    _ ≤ ‖φ * φ + ψ * ψ‖ * 1 := mul_le_mul_of_nonneg_left hρ.norm_le_one (norm_nonneg _)
    _ = ‖φ * φ + ψ * ψ‖ := mul_one _

/-- Simultaneous strong approximation on `k` states and weak approximation on one functional. -/
private lemma exists_strong_approx_with_dual {k : ℕ} (φ : Bidual A)
    (ρs : Fin k → StrongDual ℝ A) (hρs : ∀ i, IsJBState (ρs i))
    (ψd : StrongDual ℝ A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a' : A, ‖a'‖ ≤ ‖φ‖ ∧
      (∀ i, ‖stateEta (hρs i) a' - bidualEta (hρs i) φ‖ < δ) ∧
      |ψd a' - φ.toDual ψd| < δ := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨0, by simp, ?_, ?_⟩
    · intro i
      have hφ0 : φ = 0 := by
        ext ψ; have : ψ = 0 := by ext x; exact (Subsingleton.elim x 0) ▸ map_zero ψ
        simp [this]
      simp [hφ0, hδ]
    · have hψ0 : ψd = 0 := by ext x; exact (Subsingleton.elim x 0) ▸ map_zero ψd
      simp [hψ0, hδ]
  · by_cases hψd0 : ‖ψd‖ = 0
    · obtain ⟨a', ha', hst⟩ := exists_strong_approx φ ρs hρs hδ
      exact ⟨a', ha', hst, by simp [norm_eq_zero.mp hψd0, hδ]⟩
    · have hpos : 0 < ‖ψd‖ := lt_of_le_of_ne (norm_nonneg ψd) (Ne.symm hψd0)
      let ψ₁ : StrongDual ℝ A := (‖ψd‖⁻¹) • ψd
      have hψ₁ : ‖ψ₁‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hψd0]
      obtain ⟨σ₁, σ₂, t, hσ₁, hσ₂, ht0, ht1, heq⟩ := exists_jbState_sub_of_norm_le_one hψ₁
      let ρs' : Fin (k + 2) → StrongDual ℝ A := fun i ↦
        if h : i.val < k then ρs ⟨i.val, h⟩ else if i.val = k then σ₁ else σ₂
      have hρs' : ∀ i : Fin (k + 2), IsJBState (ρs' i) := fun i ↦ by
        dsimp only [ρs']
        split_ifs with h1 h2
        · exact hρs ⟨i.val, h1⟩
        · exact hσ₁
        · exact hσ₂
      let δ' : ℝ := min δ (δ / (2 * ‖ψd‖ + 1))
      have hδ' : 0 < δ' := lt_min hδ (by positivity)
      obtain ⟨a', ha', hst⟩ := exists_strong_approx φ ρs' hρs' hδ'
      have hcongr : ∀ {σ τ : StrongDual ℝ A} (h : σ = τ) (hσ : IsJBState σ) (hτ : IsJBState τ),
          ‖stateEta hσ a' - bidualEta hσ φ‖ = ‖stateEta hτ a' - bidualEta hτ φ‖ := by
        intro σ τ h hσ hτ; subst h; rfl
      refine ⟨a', ha', fun i ↦ ?_, ?_⟩
      · have hi : ρs' ⟨i.val, by omega⟩ = ρs i := by simp [ρs', i.isLt]
        rw [← hcongr hi (hρs' ⟨i.val, by omega⟩) (hρs i)]
        exact (hst ⟨i.val, by omega⟩).trans_le (min_le_left _ _)
      · have hψ_rep : ψd = (‖ψd‖ * t) • σ₁ - (‖ψd‖ * (1 - t)) • σ₂ := by
          have h1 : ψd = ‖ψd‖ • ψ₁ := by simp [ψ₁, smul_smul, mul_inv_cancel₀ hψd0]
          conv_lhs => rw [h1, heq, smul_sub, smul_smul, smul_smul]
        have hdif : ∀ (i : Fin (k + 2)), |ρs' i a' - φ.toDual (ρs' i)| < δ' := fun i ↦ by
          rw [← Bidual.ofElem_apply a', ← bidualEta_apply_one (hρs' i),
            ← bidualEta_apply_one (hρs' i), bidualEta_ofElem, ← inner_sub_left]
          calc
            |⟪stateEta (hρs' i) a' - bidualEta (hρs' i) φ, stateEta (hρs' i) 1⟫_ℝ|
                ≤ ‖stateEta (hρs' i) a' - bidualEta (hρs' i) φ‖ * ‖stateEta (hρs' i) 1‖ :=
                  abs_real_inner_le_norm _ _
            _ ≤ ‖stateEta (hρs' i) a' - bidualEta (hρs' i) φ‖ * 1 := by
                  gcongr; exact (norm_stateEta_le (hρs' i) 1).trans JBAlgebra.norm_one_le
            _ = ‖stateEta (hρs' i) a' - bidualEta (hρs' i) φ‖ := mul_one _
            _ < δ' := hst i
        have hdif1 : |σ₁ a' - φ.toDual σ₁| ≤ δ' := by
          have hk : ρs' ⟨k, by omega⟩ = σ₁ := by simp [ρs']
          simpa only [hk] using (hdif ⟨k, by omega⟩).le
        have hdif2 : |σ₂ a' - φ.toDual σ₂| ≤ δ' := by
          have hk1 : ρs' ⟨k + 1, by omega⟩ = σ₂ := by simp [ρs']
          simpa only [hk1] using (hdif ⟨k + 1, by omega⟩).le
        conv_lhs => rw [hψ_rep]
        simp only [sub_apply, smul_apply, smul_eq_mul, map_sub, map_smul]
        calc
          |(‖ψd‖ * t * σ₁ a' - ‖ψd‖ * (1 - t) * σ₂ a') -
              (‖ψd‖ * t * φ.toDual σ₁ - ‖ψd‖ * (1 - t) * φ.toDual σ₂)|
              = |‖ψd‖ * t * (σ₁ a' - φ.toDual σ₁) -
                  ‖ψd‖ * (1 - t) * (σ₂ a' - φ.toDual σ₂)| := by ring_nf
          _ ≤ |‖ψd‖ * t * (σ₁ a' - φ.toDual σ₁)| +
                |‖ψd‖ * (1 - t) * (σ₂ a' - φ.toDual σ₂)| := abs_sub _ _
          _ = ‖ψd‖ * t * |σ₁ a' - φ.toDual σ₁| +
                ‖ψd‖ * (1 - t) * |σ₂ a' - φ.toDual σ₂| := by
                simp only [abs_mul, abs_of_nonneg hpos.le, abs_of_nonneg ht0,
                  abs_of_nonneg (sub_nonneg.mpr ht1)]
          _ ≤ ‖ψd‖ * t * δ' + ‖ψd‖ * (1 - t) * δ' := by gcongr
          _ = ‖ψd‖ * δ' := by ring
          _ ≤ ‖ψd‖ * (δ / (2 * ‖ψd‖ + 1)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
          _ < δ := by
                rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
                nlinarith

private lemma norm_stateEta_mul_sub_bidualEta_le_zero (φ : Bidual A) (b a : A)
    {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) (h0 : ρ (b * b) = 0) :
    ‖stateEta hρ (b * a) - bidualEta hρ (Bidual.ofElem b * φ)‖ ^ 2 ≤
      ‖b‖ ^ 2 * ‖stateEta hρ a - bidualEta hρ φ‖ ^ 2 := by
  have hub_zero : ∀ x : A, ρ (CommJordan.quadOp ℝ b (x * x)) = 0 := fun x ↦ by
    have h1 : 0 ≤ ρ (CommJordan.quadOp ℝ b (x * x)) :=
      hρ.nonneg_of_isPos (isPos_quadOp b (isPos_mul_self x))
    have h2 : ρ (CommJordan.quadOp ℝ b (x * x)) ≤ ‖x‖ ^ 2 * ρ (b * b) := by
      have hpos : IsPos ((‖x‖ ^ 2) • (b * b) - CommJordan.quadOp ℝ b (x * x)) := by
        have hq : CommJordan.quadOp ℝ b (1 : A) = b * b := by simp
        rw [← hq, ← map_smul, ← map_sub]
        refine isPos_quadOp b ?_
        simpa only [JBAlgebra.norm_mul_self] using isPos_norm_smul_one_sub (x * x)
      have := hρ.nonneg_of_isPos hpos
      rw [map_sub, map_smul, smul_eq_mul] at this
      linarith
    rw [h0, mul_zero] at h2
    linarith
  have hstep : ∀ c : A, ‖stateEta hρ (b * c)‖ ≤ ‖b‖ * ‖stateEta hρ c‖ := fun c ↦ by
    have hsq := state_apply_mul_sq_le hρ c b
    rw [mul_comm c b, hub_zero c, add_zero, ← norm_stateEta_sq hρ (b * c),
      ← norm_stateEta_sq hρ c, ← mul_pow] at hsq
    nlinarith [norm_nonneg (stateEta hρ (b * c)),
      mul_nonneg (norm_nonneg b) (norm_nonneg (stateEta hρ c))]
  let v := bidualEta hρ (Bidual.ofElem b * φ)
  have hle : ‖stateEta hρ (b * a) - v‖ ≤ ‖b‖ * ‖stateEta hρ a - bidualEta hρ φ‖ := by
    by_contra hlt
    push Not at hlt
    let u := stateEta hρ (b * a) - v
    let R : ℝ := ‖b‖ * ‖stateEta hρ a - bidualEta hρ φ‖
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hlt
    let gap : ℝ := ‖u‖ - R
    have hgap : 0 < gap := sub_pos.mpr hlt
    obtain ⟨_, ⟨d, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp
      (denseRange_stateEta hρ (‖u‖⁻¹ • u))
      (gap / (4 * (‖u‖ + R + 1))) (by positivity)
    rw [dist_eq_norm, norm_sub_rev] at hd
    obtain ⟨ψd, hψd⟩ := exists_mul_dual_functional (Bidual.ofElem b) (mulStateFunctional hρ d)
    let δ₀ : ℝ := gap / (8 * (‖b‖ * (‖stateEta hρ d‖ + 1) + 1))
    obtain ⟨a', _, ha'ρs, ha'ψ⟩ := exists_strong_approx_with_dual φ ![ρ]
      (fun i ↦ by fin_cases i; exact hρ) ψd (show 0 < δ₀ by positivity)
    have ha'ρ : ‖stateEta hρ a' - bidualEta hρ φ‖ < δ₀ := ha'ρs 0
    have hpair : ⟪stateEta hρ (b * a') - v, stateEta hρ d⟫_ℝ = ψd a' - φ.toDual ψd := by
      rw [inner_sub_left, inner_stateEta, inner_bidualEta_stateEta]
      have h1 : ρ (b * a' * d) = (Bidual.ofElem b * Bidual.ofElem a').toDual
          (mulStateFunctional hρ d) := by
        rw [← ofElem_mul, Bidual.ofElem_apply, mulStateFunctional_apply, mul_comm d]
      rw [h1, hψd (Bidual.ofElem a'), hψd φ, Bidual.ofElem_apply]
    have hinner_u : ⟪u, stateEta hρ d⟫_ℝ =
        ⟪stateEta hρ (b * (a - a')), stateEta hρ d⟫_ℝ + (ψd a' - φ.toDual ψd) := by
      have hdecomp : u = stateEta hρ (b * (a - a')) + (stateEta hρ (b * a') - v) := by
        simp [u, mul_sub]
      rw [hdecomp, inner_add_left, hpair]
    have hnd : ‖stateEta hρ d‖ ≤ 1 + gap / (4 * (‖u‖ + R + 1)) := by
      have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
          inv_mul_cancel₀ hu_pos.ne']
      have := norm_sub_norm_le (stateEta hρ d) (‖u‖⁻¹ • u)
      linarith
    have hlow : ‖u‖ - gap / 4 ≤ ⟪u, stateEta hρ d⟫_ℝ := by
      have hid : ⟪u, stateEta hρ d⟫_ℝ = ‖u‖ + ⟪u, stateEta hρ d - ‖u‖⁻¹ • u⟫_ℝ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have : ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by field_simp [hu_pos.ne']
        linarith
      have hdiff : |⟪u, stateEta hρ d - ‖u‖⁻¹ • u⟫_ℝ| ≤ gap / 4 := by
        calc
          |⟪u, stateEta hρ d - ‖u‖⁻¹ • u⟫_ℝ|
              ≤ ‖u‖ * ‖stateEta hρ d - ‖u‖⁻¹ • u‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u‖ * (gap / (4 * (‖u‖ + R + 1))) :=
              mul_le_mul_of_nonneg_left hd.le hu_pos.le
          _ ≤ gap / 4 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [show 0 ≤ R by positivity]
      linarith [(abs_le.mp hdiff).1]
    have hhigh : ⟪u, stateEta hρ d⟫_ℝ ≤ R + gap / 2 := by
      rw [hinner_u]
      have h1 : ⟪stateEta hρ (b * (a - a')), stateEta hρ d⟫_ℝ ≤
          (R + ‖b‖ * δ₀) * ‖stateEta hρ d‖ := by
        calc
          ⟪stateEta hρ (b * (a - a')), stateEta hρ d⟫_ℝ
              ≤ |⟪stateEta hρ (b * (a - a')), stateEta hρ d⟫_ℝ| := le_abs_self _
          _ ≤ ‖stateEta hρ (b * (a - a'))‖ * ‖stateEta hρ d‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖b‖ * ‖stateEta hρ (a - a')‖) * ‖stateEta hρ d‖ :=
              mul_le_mul_of_nonneg_right (hstep (a - a')) (norm_nonneg _)
          _ ≤ (‖b‖ * (‖stateEta hρ a - bidualEta hρ φ‖ + δ₀)) * ‖stateEta hρ d‖ := by
              gcongr
              have htri : stateEta hρ (a - a') =
                  (stateEta hρ a - bidualEta hρ φ) - (stateEta hρ a' - bidualEta hρ φ) := by
                rw [map_sub]; abel
              rw [htri]
              exact (norm_sub_le _ _).trans (add_le_add le_rfl ha'ρ.le)
          _ = (R + ‖b‖ * δ₀) * ‖stateEta hρ d‖ := by dsimp only [R]; ring
      have h2 : ψd a' - φ.toDual ψd ≤ δ₀ := (le_abs_self _).trans ha'ψ.le
      have h3 : R * (gap / (4 * (‖u‖ + R + 1))) ≤ gap / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg u, show 0 ≤ R by positivity]
      have h4 : (‖b‖ * ‖stateEta hρ d‖ + 1) * δ₀ ≤ gap / 8 := by
        dsimp only [δ₀]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg b, norm_nonneg (stateEta hρ d)]
      have hmul : R * ‖stateEta hρ d‖ ≤ R + gap / 4 := by
        have := mul_le_mul_of_nonneg_left hnd (show 0 ≤ R by positivity)
        linarith
      nlinarith
    linarith
  have hsq := mul_self_le_mul_self (norm_nonneg _) hle
  nlinarith

private lemma minkowski_sq_bound {nb x y r r2 δ₀ B C₀ : ℝ}
    (hnb : 0 ≤ nb) (hr : 0 ≤ r) (hr2 : r2 = r ^ 2) (hδ₀ : 0 ≤ δ₀) (hB : 0 ≤ B)
    (hB_sq : B ^ 2 = nb ^ 2 * x ^ 2 + r2 * y ^ 2) (hC₀ : C₀ = nb + r + 1) :
    nb ^ 2 * (x + δ₀) ^ 2 + r2 * (y + δ₀) ^ 2 ≤ (B + C₀ * δ₀) ^ 2 := by
  subst hr2
  have h1 : nb * x ≤ B := by
    have : (nb * x) ^ 2 ≤ B ^ 2 := by rw [hB_sq, mul_pow]; nlinarith [sq_nonneg (r * y)]
    nlinarith
  have h2 : r * y ≤ B := by
    have : (r * y) ^ 2 ≤ B ^ 2 := by rw [hB_sq, mul_pow]; nlinarith [sq_nonneg (nb * x)]
    nlinarith
  have h3 : nb ^ 2 + r ^ 2 ≤ C₀ ^ 2 := by rw [hC₀]; nlinarith
  have h4 : nb ^ 2 * x + r ^ 2 * y ≤ B * C₀ := by
    have ha1 : nb * (nb * x) ≤ nb * B := mul_le_mul_of_nonneg_left h1 hnb
    have ha2 : r * (r * y) ≤ r * B := mul_le_mul_of_nonneg_left h2 hr
    rw [hC₀]; nlinarith
  have hexp : nb ^ 2 * (x + δ₀) ^ 2 + r ^ 2 * (y + δ₀) ^ 2 =
      (nb ^ 2 * x ^ 2 + r ^ 2 * y ^ 2) + 2 * δ₀ * (nb ^ 2 * x + r ^ 2 * y) +
        (nb ^ 2 + r ^ 2) * δ₀ ^ 2 := by ring
  rw [hexp, ← hB_sq]
  nlinarith [sq_nonneg δ₀]

private lemma norm_stateEta_mul_sub_bidualEta_le_pos (φ : Bidual A) (b a : A)
    {ρ σ : StrongDual ℝ A} (hρ : IsJBState ρ) (h0 : ρ (b * b) ≠ 0) (hσ : IsJBState σ)
    (hσ_def : σ = (ρ (b * b))⁻¹ • (ρ.comp (PaperLib.JordanBanach.quadOpCLM ℝ b))) :
    ‖stateEta hρ (b * a) - bidualEta hρ (Bidual.ofElem b * φ)‖ ^ 2 ≤
      ‖b‖ ^ 2 * ‖stateEta hρ a - bidualEta hρ φ‖ ^ 2 +
        ρ (b * b) * ‖stateEta hσ a - bidualEta hσ φ‖ ^ 2 := by
  have hpos : 0 < ρ (b * b) := lt_of_le_of_ne (hρ.nonneg_mul_self b) (Ne.symm h0)
  have hstep : ∀ c : A, ‖stateEta hρ (b * c)‖ ^ 2 ≤
      ‖b‖ ^ 2 * ‖stateEta hρ c‖ ^ 2 + ρ (b * b) * ‖stateEta hσ c‖ ^ 2 := fun c ↦ by
    have hsq := state_apply_mul_sq_le hρ c b
    rw [mul_comm c b, ← norm_stateEta_sq hρ (b * c), ← norm_stateEta_sq hρ c] at hsq
    have hσc : ρ (b * b) * ‖stateEta hσ c‖ ^ 2 = ρ (CommJordan.quadOp ℝ b (c * c)) := by
      rw [norm_stateEta_sq hσ c, hσ_def]
      change ρ (b * b) * ((ρ (b * b))⁻¹ * ρ (CommJordan.quadOp ℝ b (c * c))) = _
      rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    linarith
  let v := bidualEta hρ (Bidual.ofElem b * φ)
  let u := stateEta hρ (b * a) - v
  let B : ℝ := Real.sqrt (‖b‖ ^ 2 * ‖stateEta hρ a - bidualEta hρ φ‖ ^ 2 +
      ρ (b * b) * ‖stateEta hσ a - bidualEta hσ φ‖ ^ 2)
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : B ^ 2 = ‖b‖ ^ 2 * ‖stateEta hρ a - bidualEta hρ φ‖ ^ 2 +
      ρ (b * b) * ‖stateEta hσ a - bidualEta hσ φ‖ ^ 2 := Real.sq_sqrt (by positivity)
  suffices hle : ‖u‖ ≤ B by
    have hsq := mul_self_le_mul_self (norm_nonneg u) hle
    nlinarith
  by_contra hlt
  push Not at hlt
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt hB_nonneg hlt
  let gap : ℝ := ‖u‖ - B
  have hgap : 0 < gap := sub_pos.mpr hlt
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp
    (denseRange_stateEta hρ (‖u‖⁻¹ • u))
    (gap / (4 * (‖u‖ + B + 1))) (by positivity)
  rw [dist_eq_norm, norm_sub_rev] at hd
  obtain ⟨ψd, hψd⟩ := exists_mul_dual_functional (Bidual.ofElem b) (mulStateFunctional hρ d)
  let C₀ : ℝ := ‖b‖ + Real.sqrt (ρ (b * b)) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let δ₀ : ℝ := gap / (8 * (C₀ * (‖stateEta hρ d‖ + 1) + 1))
  obtain ⟨a', _, ha'ρs, ha'ψ⟩ := exists_strong_approx_with_dual φ ![ρ, σ]
    (fun i ↦ by fin_cases i <;> assumption) ψd (show 0 < δ₀ by positivity)
  have ha'ρ : ‖stateEta hρ a' - bidualEta hρ φ‖ < δ₀ := ha'ρs 0
  have ha'σ : ‖stateEta hσ a' - bidualEta hσ φ‖ < δ₀ := ha'ρs 1
  have hpair : ⟪stateEta hρ (b * a') - v, stateEta hρ d⟫_ℝ = ψd a' - φ.toDual ψd := by
    rw [inner_sub_left, inner_stateEta, inner_bidualEta_stateEta]
    have h1 : ρ (b * a' * d) = (Bidual.ofElem b * Bidual.ofElem a').toDual
        (mulStateFunctional hρ d) := by
      rw [← ofElem_mul, Bidual.ofElem_apply, mulStateFunctional_apply, mul_comm d]
    rw [h1, hψd (Bidual.ofElem a'), hψd φ, Bidual.ofElem_apply]
  have hinner_u : ⟪u, stateEta hρ d⟫_ℝ =
      ⟪stateEta hρ (b * (a - a')), stateEta hρ d⟫_ℝ + (ψd a' - φ.toDual ψd) := by
    have hdecomp : u = stateEta hρ (b * (a - a')) + (stateEta hρ (b * a') - v) := by
      simp [u, mul_sub]
    rw [hdecomp, inner_add_left, hpair]
  have hnd : ‖stateEta hρ d‖ ≤ 1 + gap / (4 * (‖u‖ + B + 1)) := by
    have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
        inv_mul_cancel₀ hu_pos.ne']
    have := norm_sub_norm_le (stateEta hρ d) (‖u‖⁻¹ • u)
    linarith
  have hlow : ‖u‖ - gap / 4 ≤ ⟪u, stateEta hρ d⟫_ℝ := by
    have hid : ⟪u, stateEta hρ d⟫_ℝ = ‖u‖ + ⟪u, stateEta hρ d - ‖u‖⁻¹ • u⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have : ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by field_simp [hu_pos.ne']
      linarith
    have hdiff : |⟪u, stateEta hρ d - ‖u‖⁻¹ • u⟫_ℝ| ≤ gap / 4 := by
      calc
        |⟪u, stateEta hρ d - ‖u‖⁻¹ • u⟫_ℝ|
            ≤ ‖u‖ * ‖stateEta hρ d - ‖u‖⁻¹ • u‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * (gap / (4 * (‖u‖ + B + 1))) := mul_le_mul_of_nonneg_left hd.le hu_pos.le
        _ ≤ gap / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    linarith [(abs_le.mp hdiff).1]
  have hnorm_ba : ‖stateEta hρ (b * (a - a'))‖ ≤ B + C₀ * δ₀ := by
    have htri1 : ‖stateEta hρ (a - a')‖ ≤ ‖stateEta hρ a - bidualEta hρ φ‖ + δ₀ := by
      have : stateEta hρ (a - a') =
          (stateEta hρ a - bidualEta hρ φ) - (stateEta hρ a' - bidualEta hρ φ) := by
        rw [map_sub]; abel
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ha'ρ.le)
    have htri2 : ‖stateEta hσ (a - a')‖ ≤ ‖stateEta hσ a - bidualEta hσ φ‖ + δ₀ := by
      have : stateEta hσ (a - a') =
          (stateEta hσ a - bidualEta hσ φ) - (stateEta hσ a' - bidualEta hσ φ) := by
        rw [map_sub]; abel
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ha'σ.le)
    have hsq1 := hstep (a - a')
    have hmink : ‖b‖ ^ 2 * (‖stateEta hρ a - bidualEta hρ φ‖ + δ₀) ^ 2 +
        ρ (b * b) * (‖stateEta hσ a - bidualEta hσ φ‖ + δ₀) ^ 2 ≤ (B + C₀ * δ₀) ^ 2 :=
      minkowski_sq_bound (norm_nonneg b) (Real.sqrt_nonneg _)
        (Real.sq_sqrt hpos.le).symm (by positivity) hB_nonneg hB_sq rfl
    have hsq2 : ‖stateEta hρ (b * (a - a'))‖ ^ 2 ≤ (B + C₀ * δ₀) ^ 2 := by
      calc
        ‖stateEta hρ (b * (a - a'))‖ ^ 2
            ≤ ‖b‖ ^ 2 * ‖stateEta hρ (a - a')‖ ^ 2 + ρ (b * b) * ‖stateEta hσ (a - a')‖ ^ 2 :=
              hsq1
        _ ≤ ‖b‖ ^ 2 * (‖stateEta hρ a - bidualEta hρ φ‖ + δ₀) ^ 2 +
            ρ (b * b) * (‖stateEta hσ a - bidualEta hσ φ‖ + δ₀) ^ 2 := by
              gcongr
        _ ≤ (B + C₀ * δ₀) ^ 2 := hmink
    have hnonneg : 0 ≤ B + C₀ * δ₀ := by positivity
    exact le_of_sq_le_sq hsq2 hnonneg
  have hhigh : ⟪u, stateEta hρ d⟫_ℝ ≤ B + gap / 2 := by
    rw [hinner_u]
    have h1 : ⟪stateEta hρ (b * (a - a')), stateEta hρ d⟫_ℝ ≤
        (B + C₀ * δ₀) * ‖stateEta hρ d‖ := by
      calc
        ⟪stateEta hρ (b * (a - a')), stateEta hρ d⟫_ℝ
            ≤ |⟪stateEta hρ (b * (a - a')), stateEta hρ d⟫_ℝ| := le_abs_self _
        _ ≤ ‖stateEta hρ (b * (a - a'))‖ * ‖stateEta hρ d‖ := abs_real_inner_le_norm _ _
        _ ≤ (B + C₀ * δ₀) * ‖stateEta hρ d‖ :=
            mul_le_mul_of_nonneg_right hnorm_ba (norm_nonneg _)
    have h2 : ψd a' - φ.toDual ψd ≤ δ₀ := (le_abs_self _).trans ha'ψ.le
    have h3 : B * (gap / (4 * (‖u‖ + B + 1))) ≤ gap / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : (C₀ * ‖stateEta hρ d‖ + 1) * δ₀ ≤ gap / 8 := by
      dsimp only [δ₀]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg (stateEta hρ d)]
    have hmul : B * ‖stateEta hρ d‖ ≤ B + gap / 4 := by
      have := mul_le_mul_of_nonneg_left hnd hB_nonneg
      linarith
    nlinarith
  linarith

/-- **Strong-continuous multiplication by fixed `b : A` in `StateHilbert`:**
if `a` approximates `φ` strongly on `ρ` and on the positive functional `U_b^* ρ`, then
`b * a` approximates `ofElem b * φ` strongly on `ρ`. -/
private lemma norm_stateEta_mul_sub_bidualEta_le (φ : Bidual A) (b a : A)
    {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) :
    ‖stateEta hρ (b * a) - bidualEta hρ (Bidual.ofElem b * φ)‖ ^ 2 ≤
      ‖b‖ ^ 2 * ‖stateEta hρ a - bidualEta hρ φ‖ ^ 2 +
        if h0 : ρ (b * b) = 0 then 0 else
          ρ (b * b) * ‖stateEta (show IsJBState ((ρ (b * b))⁻¹ •
            (ρ.comp (PaperLib.JordanBanach.quadOpCLM ℝ b))) from by
              have hpos : 0 < ρ (b * b) := lt_of_le_of_ne (hρ.nonneg_mul_self b) (Ne.symm h0)
              refine ⟨?_, fun x hx ↦ ?_⟩
              · change (ρ (b * b))⁻¹ * ρ (CommJordan.quadOp ℝ b 1) = 1
                have hq : CommJordan.quadOp ℝ b (1 : A) = b * b := by simp
                rw [hq, inv_mul_cancel₀ h0]
              · change 0 ≤ (ρ (b * b))⁻¹ * ρ (CommJordan.quadOp ℝ b x)
                exact mul_nonneg (inv_nonneg.mpr hpos.le)
                  (hρ.nonneg_of_isPos (isPos_quadOp b hx)))
            a - bidualEta _ φ‖ ^ 2 := by
  by_cases h0 : ρ (b * b) = 0
  · simp only [h0, ↓reduceDIte, add_zero]
    exact norm_stateEta_mul_sub_bidualEta_le_zero φ b a hρ h0
  · simp only [h0, ↓reduceDIte]
    exact norm_stateEta_mul_sub_bidualEta_le_pos φ b a hρ h0 _ rfl

private lemma bidual_sq_sub_ofElem_state_le (φ : Bidual A) (a : A) {σ : StrongDual ℝ A}
    (hσ : IsJBState σ) {δ : ℝ} (hδ : 0 < δ) (ha : ‖a‖ ≤ ‖φ‖)
    (hst : ‖stateEta hσ a - bidualEta hσ φ‖ < δ) :
    |((φ * φ) - Bidual.ofElem (a * a)).toDual σ| ≤ (2 * ‖φ‖ + 1) * δ := by
  rw [Bidual.toDual_sub, sub_apply, bidual_mul_self_eq_sq,
    bidualSq_apply_state φ hσ, Bidual.ofElem_apply, ← norm_stateEta_sq hσ a]
  have hfac : ‖bidualEta hσ φ‖ ^ 2 - ‖stateEta hσ a‖ ^ 2 =
      (‖bidualEta hσ φ‖ - ‖stateEta hσ a‖) * (‖bidualEta hσ φ‖ + ‖stateEta hσ a‖) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    |‖bidualEta hσ φ‖ - ‖stateEta hσ a‖| * (‖bidualEta hσ φ‖ + ‖stateEta hσ a‖)
        ≤ δ * (2 * ‖φ‖ + 1) := by
          refine mul_le_mul ?_ ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ.le
          · exact (abs_norm_sub_norm_le _ _).trans (by rw [norm_sub_rev]; exact hst.le)
          · have := norm_bidualEta_le hσ φ
            have := (norm_stateEta_le hσ a).trans ha
            linarith
    _ = (2 * ‖φ‖ + 1) * δ := mul_comm _ _

private lemma bidual_jordan_elem_lhs_diff (φ : Bidual A) (b a : A)
    {ρ σ₁ σ₂ : StrongDual ℝ A} (hρ : IsJBState ρ) (hσ₁ : IsJBState σ₁) (hσ₂ : IsJBState σ₂)
    {ω₂ : StrongDual ℝ A} {c₁ c₂ δ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hδ : 0 < δ)
    (hω₂ : ∀ ψ : Bidual A, (Bidual.ofElem b * ψ).toDual (stateHilbertToDual hρ (bidualEta hρ φ)) =
      ψ.toDual ω₂)
    (hω₂_eq : ω₂ = c₁ • σ₁ - c₂ • σ₂) (ha : ‖a‖ ≤ ‖φ‖)
    (hstρ : ‖stateEta hρ a - bidualEta hρ φ‖ < δ)
    (hst₁ : ‖stateEta hσ₁ a - bidualEta hσ₁ φ‖ < δ)
    (hst₂ : ‖stateEta hσ₂ a - bidualEta hσ₂ φ‖ < δ) :
    |(((φ * φ) * Bidual.ofElem b) * φ).toDual ρ - ρ (((a * a) * b) * a)| ≤
      ‖φ‖ ^ 2 * ‖b‖ * δ + (c₁ + c₂) * (2 * ‖φ‖ + 1) * δ := by
  let ω₁ : StrongDual ℝ A := stateHilbertToDual hρ (bidualEta hρ φ)
  have h1 : ρ (((a * a) * b) * a) =
      ⟪stateEta hρ ((a * a) * b), stateEta hρ a⟫_ℝ := (inner_stateEta hρ _ _).symm
  have h2 : (((φ * φ) * Bidual.ofElem b) * φ).toDual ρ =
      ((φ * φ) * Bidual.ofElem b).toDual ω₁ := by
    rw [bidual_mul_comm, bidual_mul_apply_state_eq_eval φ _ hρ]
  have h3 : ⟪stateEta hρ ((a * a) * b), bidualEta hρ φ⟫_ℝ =
      (Bidual.ofElem ((a * a) * b)).toDual ω₁ := by
    have hcomm : (Bidual.ofElem ((a * a) * b) * φ).toDual ρ =
        ⟪stateEta hρ ((a * a) * b), bidualEta hρ φ⟫_ℝ := by
      rw [bidual_mul_apply_state _ _ hρ, bidualEta_ofElem]
    rw [← hcomm, bidual_mul_comm, bidual_mul_apply_state_eq_eval φ _ hρ]
  have hsplit : (((φ * φ) * Bidual.ofElem b) * φ).toDual ρ - ρ (((a * a) * b) * a) =
      ⟪stateEta hρ ((a * a) * b), bidualEta hρ φ - stateEta hρ a⟫_ℝ +
        ((φ * φ) - Bidual.ofElem (a * a)).toDual ω₂ := by
    rw [h1, h2, inner_sub_right, h3]
    have h4 : ((φ * φ) * Bidual.ofElem b).toDual ω₁ -
        (Bidual.ofElem ((a * a) * b)).toDual ω₁ =
        ((φ * φ) - Bidual.ofElem (a * a)).toDual ω₂ := by
      rw [ofElem_mul, bidual_mul_comm (φ * φ), bidual_mul_comm (Bidual.ofElem (a * a)),
        hω₂ (φ * φ), hω₂ (Bidual.ofElem (a * a)), Bidual.toDual_sub, sub_apply]
    linarith
  rw [hsplit]
  have ht1 : |⟪stateEta hρ ((a * a) * b), bidualEta hρ φ - stateEta hρ a⟫_ℝ| ≤
      ‖φ‖ ^ 2 * ‖b‖ * δ := by
    calc
      |⟪stateEta hρ ((a * a) * b), bidualEta hρ φ - stateEta hρ a⟫_ℝ|
          ≤ ‖stateEta hρ ((a * a) * b)‖ * ‖bidualEta hρ φ - stateEta hρ a‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ (‖φ‖ ^ 2 * ‖b‖) * δ := by
            refine mul_le_mul ?_ (by rw [norm_sub_rev]; exact hstρ.le)
              (norm_nonneg _) (by positivity)
            calc
              ‖stateEta hρ ((a * a) * b)‖ ≤ ‖(a * a) * b‖ := norm_stateEta_le hρ _
              _ ≤ ‖a * a‖ * ‖b‖ := JordanBanachAlgebra.norm_mul_le _ _
              _ = ‖a‖ ^ 2 * ‖b‖ := by rw [JBAlgebra.norm_mul_self]
              _ ≤ ‖φ‖ ^ 2 * ‖b‖ := by gcongr
  have ht2 : |((φ * φ) - Bidual.ofElem (a * a)).toDual ω₂| ≤
      (c₁ + c₂) * (2 * ‖φ‖ + 1) * δ := by
    rw [hω₂_eq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      |c₁ * ((φ * φ) - Bidual.ofElem (a * a)).toDual σ₁ -
          c₂ * ((φ * φ) - Bidual.ofElem (a * a)).toDual σ₂|
          ≤ |c₁ * ((φ * φ) - Bidual.ofElem (a * a)).toDual σ₁| +
            |c₂ * ((φ * φ) - Bidual.ofElem (a * a)).toDual σ₂| := abs_sub _ _
      _ = c₁ * |((φ * φ) - Bidual.ofElem (a * a)).toDual σ₁| +
          c₂ * |((φ * φ) - Bidual.ofElem (a * a)).toDual σ₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
      _ ≤ c₁ * ((2 * ‖φ‖ + 1) * δ) + c₂ * ((2 * ‖φ‖ + 1) * δ) := by
            gcongr
            · exact bidual_sq_sub_ofElem_state_le φ a hσ₁ hδ ha hst₁
            · exact bidual_sq_sub_ofElem_state_le φ a hσ₂ hδ ha hst₂
      _ = (c₁ + c₂) * (2 * ‖φ‖ + 1) * δ := by ring
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma bidual_jordan_elem_rhs_diff (φ : Bidual A) (b a : A)
    {ρ σb τ₁ τ₂ : StrongDual ℝ A} (hρ : IsJBState ρ) (hσb : IsJBState σb)
    (hτ₁ : IsJBState τ₁) (hτ₂ : IsJBState τ₂)
    (hσb_def : σb = if ρ (b * b) = 0 then ρ
      else (ρ (b * b))⁻¹ • (ρ.comp (PaperLib.JordanBanach.quadOpCLM ℝ b)))
    {d₁ d₂ δ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hδ : 0 < δ)
    (hω₃_eq : stateHilbertToDual hρ (bidualEta hρ (Bidual.ofElem b * φ)) = d₁ • τ₁ - d₂ • τ₂)
    (ha : ‖a‖ ≤ ‖φ‖)
    (hstρ : ‖stateEta hρ a - bidualEta hρ φ‖ < δ)
    (hstσb : ‖stateEta hσb a - bidualEta hσb φ‖ < δ)
    (hst₁ : ‖stateEta hτ₁ a - bidualEta hτ₁ φ‖ < δ)
    (hst₂ : ‖stateEta hτ₂ a - bidualEta hτ₂ φ‖ < δ) :
    |((φ * φ) * (Bidual.ofElem b * φ)).toDual ρ - ρ ((a * a) * (b * a))| ≤
      ‖φ‖ ^ 2 * (‖b‖ + Real.sqrt (ρ (b * b))) * δ + (d₁ + d₂) * (2 * ‖φ‖ + 1) * δ := by
  let ω₃ : StrongDual ℝ A := stateHilbertToDual hρ (bidualEta hρ (Bidual.ofElem b * φ))
  have h1 : ρ ((a * a) * (b * a)) =
      ⟪stateEta hρ (a * a), stateEta hρ (b * a)⟫_ℝ := (inner_stateEta hρ _ _).symm
  have h2 : ((φ * φ) * (Bidual.ofElem b * φ)).toDual ρ = (φ * φ).toDual ω₃ := by
    rw [bidual_mul_comm, bidual_mul_apply_state_eq_eval (Bidual.ofElem b * φ) _ hρ]
  have h3 : ⟪stateEta hρ (a * a), bidualEta hρ (Bidual.ofElem b * φ)⟫_ℝ =
      (Bidual.ofElem (a * a)).toDual ω₃ := by
    have hcomm : (Bidual.ofElem (a * a) * (Bidual.ofElem b * φ)).toDual ρ =
        ⟪stateEta hρ (a * a), bidualEta hρ (Bidual.ofElem b * φ)⟫_ℝ := by
      rw [bidual_mul_apply_state _ _ hρ, bidualEta_ofElem]
    rw [← hcomm, bidual_mul_comm, bidual_mul_apply_state_eq_eval (Bidual.ofElem b * φ) _ hρ]
  have hsplit : ((φ * φ) * (Bidual.ofElem b * φ)).toDual ρ - ρ ((a * a) * (b * a)) =
      ⟪stateEta hρ (a * a), bidualEta hρ (Bidual.ofElem b * φ) - stateEta hρ (b * a)⟫_ℝ +
        ((φ * φ) - Bidual.ofElem (a * a)).toDual ω₃ := by
    rw [h1, h2, inner_sub_right, h3, Bidual.toDual_sub, sub_apply]
    ring
  rw [hsplit]
  have hba_est : ‖stateEta hρ (b * a) - bidualEta hρ (Bidual.ofElem b * φ)‖ ≤
      (‖b‖ + Real.sqrt (ρ (b * b))) * δ := by
    have hsq := norm_stateEta_mul_sub_bidualEta_le φ b a hρ
    have h01 : ‖stateEta hρ a - bidualEta hρ φ‖ ^ 2 ≤ δ ^ 2 := by
      nlinarith [hstρ.le, norm_nonneg (stateEta hρ a - bidualEta hρ φ)]
    have h02 : ‖stateEta hσb a - bidualEta hσb φ‖ ^ 2 ≤ δ ^ 2 := by
      nlinarith [hstσb.le, norm_nonneg (stateEta hσb a - bidualEta hσb φ)]
    have hsq_le : ‖stateEta hρ (b * a) - bidualEta hρ (Bidual.ofElem b * φ)‖ ^ 2 ≤
        ((‖b‖ + Real.sqrt (ρ (b * b))) * δ) ^ 2 := by
      by_cases h0 : ρ (b * b) = 0
      · simp only [h0, ↓reduceDIte, add_zero] at hsq
        calc
          ‖stateEta hρ (b * a) - bidualEta hρ (Bidual.ofElem b * φ)‖ ^ 2
              ≤ ‖b‖ ^ 2 * δ ^ 2 := hsq.trans (mul_le_mul_of_nonneg_left h01 (sq_nonneg _))
          _ ≤ ((‖b‖ + Real.sqrt (ρ (b * b))) * δ) ^ 2 := by
              rw [h0, Real.sqrt_zero, add_zero, mul_pow]
      · simp only [h0, ↓reduceDIte] at hsq
        have hσb_eq : σb = (ρ (b * b))⁻¹ • (ρ.comp (PaperLib.JordanBanach.quadOpCLM ℝ b)) := by
          rw [hσb_def, ite_eq_right h0]
        have hcongr : ∀ {σ₁ σ₂ : StrongDual ℝ A} (heq : σ₁ = σ₂)
            (h₁ : IsJBState σ₁) (h₂ : IsJBState σ₂),
            ‖stateEta h₁ a - bidualEta h₁ φ‖ = ‖stateEta h₂ a - bidualEta h₂ φ‖ := by
          intro σ₁ σ₂ heq h₁ h₂; subst heq; rfl
        have hsq' : ‖stateEta hρ (b * a) - bidualEta hρ (Bidual.ofElem b * φ)‖ ^ 2 ≤
            ‖b‖ ^ 2 * δ ^ 2 + ρ (b * b) * δ ^ 2 := by
          rw [hcongr hσb_eq.symm _ hσb] at hsq
          exact hsq.trans (add_le_add
            (mul_le_mul_of_nonneg_left h01 (sq_nonneg _))
            (mul_le_mul_of_nonneg_left h02 (hρ.nonneg_mul_self b)))
        have hsqrt : (Real.sqrt (ρ (b * b))) ^ 2 = ρ (b * b) :=
          Real.sq_sqrt (hρ.nonneg_mul_self b)
        have hsq'' : ‖b‖ ^ 2 * δ ^ 2 + ρ (b * b) * δ ^ 2 ≤
            ((‖b‖ + Real.sqrt (ρ (b * b))) * δ) ^ 2 := by
          rw [mul_pow, add_sq, hsqrt]
          have hcross : 0 ≤ 2 * ‖b‖ * Real.sqrt (ρ (b * b)) * δ ^ 2 := by positivity
          linarith
        exact hsq'.trans hsq''
    nlinarith [norm_nonneg (stateEta hρ (b * a) - bidualEta hρ (Bidual.ofElem b * φ)),
      show 0 ≤ (‖b‖ + Real.sqrt (ρ (b * b))) * δ by positivity]
  have ht1 : |⟪stateEta hρ (a * a),
      bidualEta hρ (Bidual.ofElem b * φ) - stateEta hρ (b * a)⟫_ℝ| ≤
      ‖φ‖ ^ 2 * (‖b‖ + Real.sqrt (ρ (b * b))) * δ := by
    calc
      |⟪stateEta hρ (a * a), bidualEta hρ (Bidual.ofElem b * φ) - stateEta hρ (b * a)⟫_ℝ|
          ≤ ‖stateEta hρ (a * a)‖ *
              ‖bidualEta hρ (Bidual.ofElem b * φ) - stateEta hρ (b * a)‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ ‖φ‖ ^ 2 * ((‖b‖ + Real.sqrt (ρ (b * b))) * δ) := by
            refine mul_le_mul ?_ (by rw [norm_sub_rev]; exact hba_est)
              (norm_nonneg _) (by positivity)
            calc
              ‖stateEta hρ (a * a)‖ ≤ ‖a * a‖ := norm_stateEta_le hρ _
              _ = ‖a‖ ^ 2 := JBAlgebra.norm_mul_self a
              _ ≤ ‖φ‖ ^ 2 := by gcongr
      _ = ‖φ‖ ^ 2 * (‖b‖ + Real.sqrt (ρ (b * b))) * δ := by ring
  have ht2 : |((φ * φ) - Bidual.ofElem (a * a)).toDual ω₃| ≤
      (d₁ + d₂) * (2 * ‖φ‖ + 1) * δ := by
    rw [show ω₃ = d₁ • τ₁ - d₂ • τ₂ from hω₃_eq, map_sub, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    calc
      |d₁ * ((φ * φ) - Bidual.ofElem (a * a)).toDual τ₁ -
          d₂ * ((φ * φ) - Bidual.ofElem (a * a)).toDual τ₂|
          ≤ |d₁ * ((φ * φ) - Bidual.ofElem (a * a)).toDual τ₁| +
            |d₂ * ((φ * φ) - Bidual.ofElem (a * a)).toDual τ₂| := abs_sub _ _
      _ = d₁ * |((φ * φ) - Bidual.ofElem (a * a)).toDual τ₁| +
          d₂ * |((φ * φ) - Bidual.ofElem (a * a)).toDual τ₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hd₁, abs_of_nonneg hd₂]
      _ ≤ d₁ * ((2 * ‖φ‖ + 1) * δ) + d₂ * ((2 * ‖φ‖ + 1) * δ) := by
            gcongr
            · exact bidual_sq_sub_ofElem_state_le φ a hτ₁ hδ ha hst₁
            · exact bidual_sq_sub_ofElem_state_le φ a hτ₂ hδ ha hst₂
      _ = (d₁ + d₂) * (2 * ‖φ‖ + 1) * δ := by ring
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

/-- **Jordan identity for `φ : Bidual A` and `b : A`**:
`((φ * φ) * ofElem b) * φ = (φ * φ) * (ofElem b * φ)`. -/
private lemma bidual_jordan_elem (φ : Bidual A) (b : A) :
    ((φ * φ) * Bidual.ofElem b) * φ = (φ * φ) * (Bidual.ofElem b * φ) := by
  apply Bidual.ext_of_state
  intro ρ hρ
  suffices hclose : ∀ ε > 0,
      |(((φ * φ) * Bidual.ofElem b) * φ).toDual ρ -
        ((φ * φ) * (Bidual.ofElem b * φ)).toDual ρ| < ε by
    by_contra hne
    exact lt_irrefl _ (hclose _ (abs_pos.mpr (sub_ne_zero.mpr hne)))
  intro ε hε
  let ω₁ : StrongDual ℝ A := stateHilbertToDual hρ (bidualEta hρ φ)
  obtain ⟨ω₂, hω₂⟩ := exists_mul_dual_functional (Bidual.ofElem b) ω₁
  let ω₃ : StrongDual ℝ A := stateHilbertToDual hρ (bidualEta hρ (Bidual.ofElem b * φ))
  have hdecomp_fun : ∀ ω : StrongDual ℝ A, ∃ (c₁ c₂ : ℝ) (σ₁ σ₂ : StrongDual ℝ A),
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ IsJBState σ₁ ∧ IsJBState σ₂ ∧ ω = c₁ • σ₁ - c₂ • σ₂ := by
    intro ω
    by_cases hω0 : ‖ω‖ = 0
    · exact ⟨0, 0, ρ, ρ, le_rfl, le_rfl, hρ, hρ, by simp [norm_eq_zero.mp hω0]⟩
    · have hpos : 0 < ‖ω‖ := lt_of_le_of_ne (norm_nonneg ω) (Ne.symm hω0)
      have hnt : Nontrivial A := by
        by_contra hnot
        have hsub : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnot
        have h10 : (1 : A) = 0 := Subsingleton.elim 1 0
        have h0 := hρ.map_one
        rw [h10, map_zero] at h0
        exact zero_ne_one h0
      let ω' : StrongDual ℝ A := (‖ω‖⁻¹) • ω
      have hω' : ‖ω'‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hω0]
      obtain ⟨σ₁, σ₂, t, hσ₁, hσ₂, ht0, ht1, heq⟩ := exists_jbState_sub_of_norm_le_one hω'
      refine ⟨‖ω‖ * t, ‖ω‖ * (1 - t), σ₁, σ₂, mul_nonneg hpos.le ht0,
        mul_nonneg hpos.le (by linarith), hσ₁, hσ₂, ?_⟩
      have h1 : ω = ‖ω‖ • ω' := by simp [ω', smul_smul, mul_inv_cancel₀ hω0]
      conv_lhs => rw [h1, heq, smul_sub, smul_smul, smul_smul]
  obtain ⟨c₁, c₂, σ₁, σ₂, hc₁, hc₂, hσ₁, hσ₂, hω₂_eq⟩ := hdecomp_fun ω₂
  obtain ⟨d₁, d₂, τ₁, τ₂, hd₁, hd₂, hτ₁, hτ₂, hω₃_eq⟩ := hdecomp_fun ω₃
  let σb : StrongDual ℝ A :=
    if ρ (b * b) = 0 then ρ
    else (ρ (b * b))⁻¹ • (ρ.comp (PaperLib.JordanBanach.quadOpCLM ℝ b))
  have hσb : IsJBState σb := by
    by_cases h0 : ρ (b * b) = 0
    · simp only [σb, h0, ↓reduceIte]; exact hρ
    · simp only [σb, h0, ↓reduceIte]
      have hpos : 0 < ρ (b * b) := lt_of_le_of_ne (hρ.nonneg_mul_self b) (Ne.symm h0)
      refine ⟨?_, fun x hx ↦ ?_⟩
      · change (ρ (b * b))⁻¹ * ρ (CommJordan.quadOp ℝ b 1) = 1
        have hq : CommJordan.quadOp ℝ b (1 : A) = b * b := by simp
        rw [hq, inv_mul_cancel₀ h0]
      · change 0 ≤ (ρ (b * b))⁻¹ * ρ (CommJordan.quadOp ℝ b x)
        exact mul_nonneg (inv_nonneg.mpr hpos.le) (hρ.nonneg_of_isPos (isPos_quadOp b hx))
  let ρs : Fin 6 → StrongDual ℝ A := ![ρ, σb, σ₁, σ₂, τ₁, τ₂]
  have hρs : ∀ i : Fin 6, IsJBState (ρs i) := fun i ↦ by fin_cases i <;> assumption
  let K : ℝ := ‖φ‖ ^ 2 * ‖b‖ + ‖φ‖ ^ 2 * (‖b‖ + Real.sqrt (ρ (b * b))) +
      (c₁ + c₂ + d₁ + d₂) * (2 * ‖φ‖ + 1) + 1
  have hK : 0 < K := by positivity
  let δ : ℝ := min 1 (ε / (4 * K))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨a, ha, hst⟩ := exists_strong_approx φ ρs hρs hδ
  have hJ : ((a * a) * b) * a = (a * a) * (b * a) := by
    have h := IsCommJordan.lmul_comm_rmul_rmul a b
    rw [mul_comm ((a * a) * b) a, mul_comm (a * a) b, mul_comm (a * a) (b * a), mul_comm b a]
    exact h.symm
  have hLHS_diff := bidual_jordan_elem_lhs_diff φ b a hρ hσ₁ hσ₂ hc₁ hc₂ hδ hω₂ hω₂_eq ha
    (hst 0) (hst 2) (hst 3)
  have hRHS_diff := bidual_jordan_elem_rhs_diff φ b a hρ hσb hτ₁ hτ₂ rfl hd₁ hd₂ hδ hω₃_eq ha
    (hst 0) (hst 1) (hst 4) (hst 5)
  have htri : |(((φ * φ) * Bidual.ofElem b) * φ).toDual ρ -
      ((φ * φ) * (Bidual.ofElem b * φ)).toDual ρ| ≤ K * δ := by
    have hid : (((φ * φ) * Bidual.ofElem b) * φ).toDual ρ -
        ((φ * φ) * (Bidual.ofElem b * φ)).toDual ρ =
        ((((φ * φ) * Bidual.ofElem b) * φ).toDual ρ - ρ (((a * a) * b) * a)) -
          (((φ * φ) * (Bidual.ofElem b * φ)).toDual ρ - ρ ((a * a) * (b * a))) := by
      rw [hJ]; ring
    rw [hid]
    calc
      |((((φ * φ) * Bidual.ofElem b) * φ).toDual ρ - ρ (((a * a) * b) * a)) -
          (((φ * φ) * (Bidual.ofElem b * φ)).toDual ρ - ρ ((a * a) * (b * a)))|
          ≤ |(((φ * φ) * Bidual.ofElem b) * φ).toDual ρ - ρ (((a * a) * b) * a)| +
            |((φ * φ) * (Bidual.ofElem b * φ)).toDual ρ - ρ ((a * a) * (b * a))| := abs_sub _ _
      _ ≤ (‖φ‖ ^ 2 * ‖b‖ * δ + (c₁ + c₂) * (2 * ‖φ‖ + 1) * δ) +
          (‖φ‖ ^ 2 * (‖b‖ + Real.sqrt (ρ (b * b))) * δ + (d₁ + d₂) * (2 * ‖φ‖ + 1) * δ) :=
            add_le_add hLHS_diff hRHS_diff
      _ ≤ K * δ := by dsimp only [K]; nlinarith [hδ.le]
  have hKδ : K * δ ≤ ε / 4 := by
    calc
      K * δ ≤ K * (ε / (4 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = ε / 4 := by field_simp [hK.ne']
  linarith

/-- **Full Jordan identity on `Bidual A`**: `((φ * φ) * ψ) * φ = (φ * φ) * (ψ * φ)`. -/
theorem bidual_jordan (φ ψ : Bidual A) : ((φ * φ) * ψ) * φ = (φ * φ) * (ψ * φ) := by
  apply Bidual.ext_of_state
  intro ρ hρ
  obtain ⟨ω₁, hω₁⟩ := exists_mul_dual_functional φ ρ
  obtain ⟨ω₂, hω₂⟩ := exists_mul_dual_functional (φ * φ) ω₁
  obtain ⟨ω₃, hω₃⟩ := exists_mul_dual_functional (φ * φ) ρ
  obtain ⟨ω₄, hω₄⟩ := exists_mul_dual_functional φ ω₃
  have hLHS : ∀ χ : Bidual A, (((φ * φ) * χ) * φ).toDual ρ = χ.toDual ω₂ := fun χ ↦ by
    rw [bidual_mul_comm ((φ * φ) * χ), hω₁, hω₂]
  have hRHS : ∀ χ : Bidual A, ((φ * φ) * (χ * φ)).toDual ρ = χ.toDual ω₄ := fun χ ↦ by
    rw [hω₃, bidual_mul_comm χ φ, hω₄]
  have hω_eq : ω₂ = ω₄ := by
    ext b
    have h := congrArg (fun x : Bidual A ↦ x.toDual ρ) (bidual_jordan_elem φ b)
    rw [hLHS (Bidual.ofElem b), hRHS (Bidual.ofElem b), Bidual.ofElem_apply,
      Bidual.ofElem_apply] at h
    exact h
  rw [hLHS ψ, hRHS ψ, hω_eq]

instance instNonAssocCommRingBidual : NonAssocCommRing (Bidual A) where
  mul_comm := bidual_mul_comm
  one_mul := bidual_one_mul
  mul_one := bidual_mul_one
  left_distrib := bidual_left_distrib
  right_distrib := bidual_right_distrib
  zero_mul := bidual_zero_mul
  mul_zero := bidual_mul_zero

instance instSMulCommClassBidual : SMulCommClass ℝ (Bidual A) (Bidual A) where
  smul_comm r φ ψ := (bidual_mul_smul r φ ψ).symm

instance instIsScalarTowerBidual : IsScalarTower ℝ (Bidual A) (Bidual A) where
  smul_assoc := bidual_smul_mul

instance instIsCommJordanBidual : IsCommJordan (Bidual A) where
  lmul_comm_rmul_rmul φ ψ := by
    have h := bidual_jordan φ ψ
    rw [bidual_mul_comm ((φ * φ) * ψ) φ, bidual_mul_comm (φ * φ) ψ,
      bidual_mul_comm (φ * φ) (ψ * φ), bidual_mul_comm ψ φ] at h
    exact h.symm

instance instJordanBanachAlgebraBidual : JordanBanachAlgebra ℝ (Bidual A) where
  lmul_comm_rmul_rmul := instIsCommJordanBidual.lmul_comm_rmul_rmul
  norm_mul_le := bidual_norm_mul_le

/-- **Hanche-Olsen and Størmer, Theorem 4.4.3 (JB-algebra structure on the bidual):**
`Bidual A` is a unital JB-algebra. -/
instance instJBAlgebraBidual : JBAlgebra (Bidual A) where
  norm_mul_self := bidual_norm_mul_self
  norm_mul_self_le_add := bidual_norm_mul_self_le_add

end BidualJBStructure

/-- Canonical isometric unital Jordan embedding `A →ⱼ[ℝ] Bidual A`. -/
@[expose] def toBidual (A : Type*) [JBAlgebra A] : A →ⱼ[ℝ] Bidual A where
  toFun := Bidual.ofElem
  map_zero' := by ext ψ; simp
  map_one' := rfl
  map_add' a b := by ext ψ; simp
  map_mul' a b := ofElem_mul a b
  map_smul' r a := by ext ψ; simp

section ToBidualAPI

variable {A : Type*} [JBAlgebra A]

@[simp]
theorem toBidual_apply (a : A) : toBidual A a = Bidual.ofElem a := rfl

theorem isometry_toBidual : Isometry (toBidual A) :=
  AddMonoidHomClass.isometry_of_norm (toBidual A) Bidual.norm_ofElem

end ToBidualAPI

end PaperLib.JBAlgebra.BidualJBW

end
