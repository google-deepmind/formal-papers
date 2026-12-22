/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.JordanBanach.OrderStateCone
public import Mathlib.Analysis.InnerProductSpace.Completion

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Tactic.Positivity

/-!
# Quadratic Kadison–Schwarz, State Jordan Decomposition, and Bidual State Hilbert Spaces

Following Hanche-Olsen and Størmer, *Jordan Operator Algebras* (Pitman, 1984), Chapter 4
(§4.1–4.4), this module builds the Banach-space and Hilbert-space foundations for the JBW-algebra
structure on the bidual `Bidual A` of any unital JB-algebra `A`:

1. **Quadratic Kadison–Schwarz and strong continuity bound**: in any unital JB-algebra `A`,
   `(U_c a)^2 ≤ ‖c‖^2 U_c(a^2)` and `(a * b)^2 ≤ ‖b‖^2 a^2 + U_b(a^2)`.
2. **State-space Jordan decomposition**: the closed unit ball of `StrongDual ℝ A` equals
   `convexHull ℝ (jbStateSpace A ∪ -jbStateSpace A)`, yielding `‖φ‖ = sSup_{ρ ∈ K(A)} |φ ρ|`
   for every `φ : Bidual A` and extension of bounded affine functions on `K(A)` to `Bidual A`.
3. **State Hilbert spaces and bounded strong approximation**: for each JB state `ρ`, the
   completion `StateHilbert A ρ hρ` of `(A, ρ(a * b))` admits bounded maps
   `stateEta hρ : A →L[ℝ] H_ρ` and `bidualEta hρ : Bidual A →L[ℝ] H_ρ`; every `φ : Bidual A` is
   approximated strongly on any finite set of states by elements of `A` of norm `≤ ‖φ‖`.

## References

* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Monographs and Studies in
  Mathematics, Vol. 21, Pitman, Boston, 1984, §1.2, §3.5, and §4.4.
-/

public section

noncomputable section

open Filter Topology PaperLib.CommJordan PaperLib.JordanBanach
open JBAlgebra.OrderStateCone
open scoped JordanAlgHom InnerProductSpace

namespace PaperLib.JBAlgebra.BidualJBW

/-! ### 1. Quadratic Operator Kadison–Schwarz and Strong Multiplication Bound -/

section QuadKadisonSchwarz

variable {A : Type*} [JBAlgebra A]

/-- Quadratic operator Kadison–Schwarz inequality in any unital JB-algebra:
`(U_c a)^2 ≤ ‖c‖^2 U_c(a^2)`. -/
theorem isPos_quadOp_mul_self_sub (c a : A) :
    IsPos ((‖c‖ ^ 2) • CommJordan.quadOp ℝ c (a * a) -
      CommJordan.quadOp ℝ c a * CommJordan.quadOp ℝ c a) := by
  have h1 : CommJordan.quadOp ℝ c a * CommJordan.quadOp ℝ c a =
      CommJordan.quadOp ℝ c (CommJordan.quadOp ℝ a (c * c)) := by
    have hq1 : CommJordan.quadOp ℝ (CommJordan.quadOp ℝ c a) (1 : A) =
        CommJordan.quadOp ℝ c a * CommJordan.quadOp ℝ c a := by
      simp [CommJordan.quadOp_apply]
    have hq2 : CommJordan.quadOp ℝ c (1 : A) = c * c := by
      simp
    rw [← hq1, CommJordan.quadOp_quadOp_apply, hq2]
  have h2 : (‖c‖ ^ 2) • CommJordan.quadOp ℝ c (a * a) =
      CommJordan.quadOp ℝ c (CommJordan.quadOp ℝ a ((‖c‖ ^ 2) • (1 : A))) := by
    have ha1 : CommJordan.quadOp ℝ a (1 : A) = a * a := by
      simp
    rw [map_smul, map_smul, ha1]
  rw [h1, h2, ← map_sub, ← map_sub]
  refine isPos_quadOp c (isPos_quadOp a ?_)
  have hc : ‖c * c‖ = ‖c‖ ^ 2 := JBAlgebra.norm_mul_self c
  simpa only [hc] using isPos_norm_smul_one_sub (c * c)

/-- Elementary square-difference domination: `(x - y)^2 ≤ 2 x^2 + 2 y^2`. -/
theorem isPos_two_mul_sq_add_sub_sq_sub (x y : A) :
    IsPos ((2 : ℝ) • (x * x) + (2 : ℝ) • (y * y) - (x - y) * (x - y)) := by
  have h : (2 : ℝ) • (x * x) + (2 : ℝ) • (y * y) - (x - y) * (x - y) =
      (x + y) * (x + y) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, mul_comm y x]
    module
  rw [h]
  exact isPos_mul_self (x + y)

private lemma quadOp_one_add_smul (t : ℝ) (b a : A) :
    CommJordan.quadOp ℝ ((1 : A) + t • b) a =
      a + (2 * t) • (b * a) + (t ^ 2) • CommJordan.quadOp ℝ b a := by
  simp only [CommJordan.quadOp_apply, add_mul, mul_add, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, sq]
  module

/-- Strong continuity inequality for Jordan multiplication in any unital JB-algebra:
`(a * b)^2 ≤ ‖b‖^2 a^2 + U_b(a^2)`. -/
theorem isPos_norm_sq_smul_add_quadOp_sub_mul_sq (a b : A) :
    IsPos ((‖b‖ ^ 2) • (a * a) + CommJordan.quadOp ℝ b (a * a) - (a * b) * (a * b)) := by
  by_cases hb : ‖b‖ = 0
  · have hb0 : b = 0 := norm_eq_zero.mp hb
    subst hb0
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
      CommJordan.quadOp_zero, LinearMap.zero_apply, add_zero, mul_zero, sub_self] using
      (isPos_zero (A := A))
  · have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)
    let t : ℝ := ‖b‖⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hb_pos
    have htb : t * ‖b‖ = 1 := inv_mul_cancel₀ hb
    let c₁ : A := (1 : A) + t • b
    let c₂ : A := (1 : A) + (-t) • b
    have hnorm1 : ‖c₁‖ ≤ 2 := by
      calc
        ‖c₁‖ ≤ ‖(1 : A)‖ + ‖t • b‖ := norm_add_le _ _
        _ ≤ 1 + t * ‖b‖ := by
          gcongr
          · exact JBAlgebra.norm_one_le
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        _ = 2 := by rw [htb]; norm_num
    have hnorm2 : ‖c₂‖ ≤ 2 := by
      calc
        ‖c₂‖ ≤ ‖(1 : A)‖ + ‖(-t) • b‖ := norm_add_le _ _
        _ ≤ 1 + t * ‖b‖ := by
          gcongr
          · exact JBAlgebra.norm_one_le
          · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
        _ = 2 := by rw [htb]; norm_num
    have hdiff : CommJordan.quadOp ℝ c₁ a - CommJordan.quadOp ℝ c₂ a = (4 * t) • (a * b) := by
      rw [quadOp_one_add_smul, quadOp_one_add_smul, mul_comm b a]
      have hsq : (-t) ^ 2 = t ^ 2 := neg_sq t
      rw [hsq]
      module
    have hsum : CommJordan.quadOp ℝ c₁ (a * a) + CommJordan.quadOp ℝ c₂ (a * a) =
        (2 : ℝ) • (a * a) + (2 * t ^ 2) • CommJordan.quadOp ℝ b (a * a) := by
      rw [quadOp_one_add_smul, quadOp_one_add_smul]
      have hsq : (-t) ^ 2 = t ^ 2 := neg_sq t
      rw [hsq]
      module
    have hp1 : IsPos ((4 : ℝ) • CommJordan.quadOp ℝ c₁ (a * a) -
        CommJordan.quadOp ℝ c₁ a * CommJordan.quadOp ℝ c₁ a) := by
      have hsub : (4 : ℝ) • CommJordan.quadOp ℝ c₁ (a * a) -
          CommJordan.quadOp ℝ c₁ a * CommJordan.quadOp ℝ c₁ a =
          (4 - ‖c₁‖ ^ 2) • CommJordan.quadOp ℝ c₁ (a * a) +
          ((‖c₁‖ ^ 2) • CommJordan.quadOp ℝ c₁ (a * a) -
            CommJordan.quadOp ℝ c₁ a * CommJordan.quadOp ℝ c₁ a) := by module
      rw [hsub]
      exact isPos_add
        (isPos_smul (by nlinarith [norm_nonneg c₁]) (isPos_quadOp c₁ (isPos_mul_self a)))
        (isPos_quadOp_mul_self_sub c₁ a)
    have hp2 : IsPos ((4 : ℝ) • CommJordan.quadOp ℝ c₂ (a * a) -
        CommJordan.quadOp ℝ c₂ a * CommJordan.quadOp ℝ c₂ a) := by
      have hsub : (4 : ℝ) • CommJordan.quadOp ℝ c₂ (a * a) -
          CommJordan.quadOp ℝ c₂ a * CommJordan.quadOp ℝ c₂ a =
          (4 - ‖c₂‖ ^ 2) • CommJordan.quadOp ℝ c₂ (a * a) +
          ((‖c₂‖ ^ 2) • CommJordan.quadOp ℝ c₂ (a * a) -
            CommJordan.quadOp ℝ c₂ a * CommJordan.quadOp ℝ c₂ a) := by module
      rw [hsub]
      exact isPos_add
        (isPos_smul (by nlinarith [norm_nonneg c₂]) (isPos_quadOp c₂ (isPos_mul_self a)))
        (isPos_quadOp_mul_self_sub c₂ a)
    have hp3 := isPos_two_mul_sq_add_sub_sq_sub (CommJordan.quadOp ℝ c₁ a)
      (CommJordan.quadOp ℝ c₂ a)
    have hcomb : IsPos ((8 : ℝ) • (CommJordan.quadOp ℝ c₁ (a * a) +
          CommJordan.quadOp ℝ c₂ (a * a)) -
        (CommJordan.quadOp ℝ c₁ a - CommJordan.quadOp ℝ c₂ a) *
          (CommJordan.quadOp ℝ c₁ a - CommJordan.quadOp ℝ c₂ a)) := by
      have heq : (8 : ℝ) • (CommJordan.quadOp ℝ c₁ (a * a) + CommJordan.quadOp ℝ c₂ (a * a)) -
          (CommJordan.quadOp ℝ c₁ a - CommJordan.quadOp ℝ c₂ a) *
            (CommJordan.quadOp ℝ c₁ a - CommJordan.quadOp ℝ c₂ a) =
          (2 : ℝ) • ((4 : ℝ) • CommJordan.quadOp ℝ c₁ (a * a) -
            CommJordan.quadOp ℝ c₁ a * CommJordan.quadOp ℝ c₁ a) +
          (2 : ℝ) • ((4 : ℝ) • CommJordan.quadOp ℝ c₂ (a * a) -
            CommJordan.quadOp ℝ c₂ a * CommJordan.quadOp ℝ c₂ a) +
          ((2 : ℝ) • (CommJordan.quadOp ℝ c₁ a * CommJordan.quadOp ℝ c₁ a) +
            (2 : ℝ) • (CommJordan.quadOp ℝ c₂ a * CommJordan.quadOp ℝ c₂ a) -
            (CommJordan.quadOp ℝ c₁ a - CommJordan.quadOp ℝ c₂ a) *
              (CommJordan.quadOp ℝ c₁ a - CommJordan.quadOp ℝ c₂ a)) := by module
      rw [heq]
      exact isPos_add (isPos_add (isPos_smul (by positivity) hp1)
        (isPos_smul (by positivity) hp2)) hp3
    rw [hsum, hdiff, smul_mul_assoc, mul_smul_comm, smul_smul] at hcomb
    have hscale := isPos_smul (c := ‖b‖ ^ 2 / 16) (by positivity) hcomb
    have hfinal : (‖b‖ ^ 2 / 16) •
        ((8 : ℝ) • ((2 : ℝ) • (a * a) + (2 * t ^ 2) • CommJordan.quadOp ℝ b (a * a)) -
          (4 * t * (4 * t)) • (a * b * (a * b))) =
        (‖b‖ ^ 2) • (a * a) + CommJordan.quadOp ℝ b (a * a) - (a * b) * (a * b) := by
      have ht2 : ‖b‖ ^ 2 * t ^ 2 = 1 := by
        dsimp only [t]
        field_simp [hb]
      have hcoef1 : ‖b‖ ^ 2 / 16 * (8 * (2 : ℝ)) = ‖b‖ ^ 2 := by ring
      have hcoef2 : ‖b‖ ^ 2 / 16 * (8 * (2 * t ^ 2)) = 1 := by
        calc
          ‖b‖ ^ 2 / 16 * (8 * (2 * t ^ 2)) = ‖b‖ ^ 2 * t ^ 2 := by ring
          _ = 1 := ht2
      have hcoef3 : ‖b‖ ^ 2 / 16 * (4 * t * (4 * t)) = 1 := by
        calc
          ‖b‖ ^ 2 / 16 * (4 * t * (4 * t)) = ‖b‖ ^ 2 * t ^ 2 := by ring
          _ = 1 := ht2
      simp only [smul_sub, smul_add, smul_smul, hcoef1, hcoef2, hcoef3, one_smul]
    exact hfinal ▸ hscale

/-- State-level strong continuity bound: `ρ ((a * b)^2) ≤ ‖b‖^2 * ρ (a^2) + ρ (U_b (a^2))`. -/
theorem state_apply_mul_sq_le {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) (a b : A) :
    ρ ((a * b) * (a * b)) ≤ ‖b‖ ^ 2 * ρ (a * a) + ρ (CommJordan.quadOp ℝ b (a * a)) := by
  have h := hρ.nonneg_of_isPos (isPos_norm_sq_smul_add_quadOp_sub_mul_sq a b)
  rw [map_sub, map_add, map_smul, smul_eq_mul] at h
  linarith

end QuadKadisonSchwarz

/-! ### 2. State-Space Jordan Decomposition and Bidual Carrier -/

section JordanDecomposition

variable {A : Type*} [JBAlgebra A]

/-- Every continuous linear functional on `WeakDual ℝ A` is evaluation at some `a : A`. -/
private lemma exists_eval_eq_of_weakDual_dual (f : StrongDual ℝ (WeakDual ℝ A)) :
    ∃ a : A, ∀ φ : WeakDual ℝ A, f φ = φ a := by
  obtain ⟨a, ha⟩ := LinearMap.IsCompatibleDual.toStrongDual_surjective (WeakDual.pairing ℝ A) f
  refine ⟨a, fun φ ↦ ?_⟩
  have h := congrArg (fun g : StrongDual ℝ (WeakDual ℝ A) ↦ g φ) ha
  exact h.symm

/-- **State-space Jordan decomposition (Hanche-Olsen and Størmer, §3.5 / Proposition 1.2.4):**
every `ψ : StrongDual ℝ A` with `‖ψ‖ ≤ 1` on a nontrivial JB-algebra can be written as
`ψ = t • ρ₁ - (1 - t) • ρ₂` for JB states `ρ₁, ρ₂` and `t ∈ [0, 1]`. -/
theorem exists_jbState_sub_of_norm_le_one [Nontrivial A] {ψ : StrongDual ℝ A} (hψ : ‖ψ‖ ≤ 1) :
    ∃ (ρ₁ ρ₂ : StrongDual ℝ A) (t : ℝ),
      IsJBState ρ₁ ∧ IsJBState ρ₂ ∧ 0 ≤ t ∧ t ≤ 1 ∧
      ψ = t • ρ₁ - (1 - t) • ρ₂ := by
  let K : Set (WeakDual ℝ A) := jbStateSpace A
  have hK_cpt : IsCompact K := isCompact_jbStateSpace A
  have hK_conv : Convex ℝ K := convex_jbStateSpace A
  have hK_ne : K.Nonempty := by
    obtain ⟨ω, hω, _⟩ := exists_mem_extremePoints_jbStateSpace_abs_eq_norm (1 : A)
    exact ⟨ω, hω.1⟩
  let S : Set (WeakDual ℝ A) :=
    (fun p : ℝ × WeakDual ℝ A × WeakDual ℝ A ↦
      p.1 • p.2.1 - (1 - p.1) • p.2.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ K))
  have hS_cpt : IsCompact S := by
    refine (isCompact_Icc.prod (hK_cpt.prod hK_cpt)).image ?_
    fun_prop
  have hS_closed : IsClosed S := hS_cpt.isClosed
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨⟨t₁, ρ₁, σ₁⟩, ⟨⟨ht₁0, ht₁1⟩, hρ₁, hσ₁⟩, rfl⟩
      _ ⟨⟨t₂, ρ₂, σ₂⟩, ⟨⟨ht₂0, ht₂1⟩, hρ₂, hσ₂⟩, rfl⟩ u v hu hv huv
    let t : ℝ := u * t₁ + v * t₂
    have ht0 : 0 ≤ t := by nlinarith
    have ht1 : t ≤ 1 := by nlinarith
    have h1mt : 1 - t = u * (1 - t₁) + v * (1 - t₂) := by linarith
    obtain ⟨ρ₀, hρ₀⟩ := hK_ne
    let ρ : WeakDual ℝ A :=
      if h : t = 0 then ρ₀ else (u * t₁ / t) • ρ₁ + (v * t₂ / t) • ρ₂
    let σ : WeakDual ℝ A :=
      if h : 1 - t = 0 then ρ₀ else (u * (1 - t₁) / (1 - t)) • σ₁ + (v * (1 - t₂) / (1 - t)) • σ₂
    have hρ : ρ ∈ K := by
      by_cases ht_eq : t = 0
      · simp [ρ, ht_eq, hρ₀]
      · simp only [ρ, ht_eq, ↓reduceDIte]
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        refine hK_conv hρ₁ hρ₂ (div_nonneg (mul_nonneg hu ht₁0) ht_pos.le)
          (div_nonneg (mul_nonneg hv ht₂0) ht_pos.le) ?_
        rw [← add_div, div_self ht_eq]
    have hσ : σ ∈ K := by
      by_cases h1t_eq : 1 - t = 0
      · simp [σ, h1t_eq, hρ₀]
      · simp only [σ, h1t_eq, ↓reduceDIte]
        have h1t_pos : 0 < 1 - t := lt_of_le_of_ne (by linarith) (Ne.symm h1t_eq)
        refine hK_conv hσ₁ hσ₂ (div_nonneg (mul_nonneg hu (by linarith)) h1t_pos.le)
          (div_nonneg (mul_nonneg hv (by linarith)) h1t_pos.le) ?_
        rw [← add_div, ← h1mt, div_self h1t_eq]
    refine ⟨⟨t, ρ, σ⟩, ⟨⟨ht0, ht1⟩, hρ, hσ⟩, ?_⟩
    have hpart1 : t • ρ = (u * t₁) • ρ₁ + (v * t₂) • ρ₂ := by
      by_cases ht_eq : t = 0
      · have h1 : u * t₁ = 0 := by nlinarith
        have h2 : v * t₂ = 0 := by nlinarith
        simp [ht_eq, h1, h2]
      · simp only [ρ, ht_eq, ↓reduceDIte, smul_add, smul_smul]
        rw [mul_div_cancel₀ _ ht_eq, mul_div_cancel₀ _ ht_eq]
    have hpart2 : (1 - t) • σ = (u * (1 - t₁)) • σ₁ + (v * (1 - t₂)) • σ₂ := by
      by_cases h1t_eq : 1 - t = 0
      · have h1 : u * (1 - t₁) = 0 := by nlinarith
        have h2 : v * (1 - t₂) = 0 := by nlinarith
        simp [h1t_eq, h1, h2]
      · simp only [σ, h1t_eq, ↓reduceDIte, smul_add, smul_smul]
        rw [mul_div_cancel₀ _ h1t_eq, mul_div_cancel₀ _ h1t_eq]
    dsimp only
    rw [hpart1, hpart2]
    simp only [smul_sub, smul_smul]
    abel
  have hmem : StrongDual.toWeakDual ψ ∈ S := by
    by_contra hnot
    obtain ⟨f, u, hlt, hu⟩ :=
      @geometric_hahn_banach_closed_point (WeakBilin (topDualPairing ℝ A)) _ _ _ _ _
        (WeakBilin.instIsTopologicalAddGroup (topDualPairing ℝ A)) _
        (WeakBilin.locallyConvexSpace (B := topDualPairing ℝ A)) hS_conv hS_closed hnot
    obtain ⟨a, ha⟩ := exists_eval_eq_of_weakDual_dual f
    have hbound : ∀ ρ ∈ K, |ρ a| ≤ u := by
      intro ρ hρ
      have hpos : ρ ∈ S := ⟨⟨1, ρ, ρ⟩, ⟨⟨zero_le_one, le_rfl⟩, hρ, hρ⟩, by simp⟩
      have hneg : -ρ ∈ S := ⟨⟨0, ρ, ρ⟩, ⟨⟨le_rfl, zero_le_one⟩, hρ, hρ⟩, by simp⟩
      have h1 : ρ a < u := by
        have hlt1 : f ρ < u := hlt ρ hpos
        have heq1 : f ρ = ρ a := ha ρ
        linarith
      have h2 : -(ρ a) < u := by
        have hlt2 : f (-ρ) < u := hlt (-ρ) hneg
        have heq2 : f (-ρ) = (-ρ) a := ha (-ρ)
        have hneg2 : (-ρ) a = -(ρ a) := rfl
        linarith
      exact abs_le.mpr ⟨by linarith, h1.le⟩
    obtain ⟨ω, hω, habs⟩ := exists_mem_extremePoints_jbStateSpace_abs_eq_norm a
    have hnorm_le : ‖a‖ ≤ u := habs ▸ hbound ω hω.1
    have hψa : ψ a ≤ ‖a‖ := by
      calc
        ψ a ≤ |ψ a| := le_abs_self _
        _ = ‖ψ a‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * ‖a‖ := ψ.le_opNorm a
        _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hψ (norm_nonneg a)
        _ = ‖a‖ := one_mul _
    have hu_lt : u < ψ a := by
      have heq3 : f (StrongDual.toWeakDual ψ) = ψ a := ha (StrongDual.toWeakDual ψ)
      linarith
    linarith
  obtain ⟨⟨t, ρ₁, ρ₂⟩, ⟨⟨ht0, ht1⟩, hρ₁, hσ₂⟩, heq⟩ := hmem
  refine ⟨WeakDual.toStrongDual ρ₁, WeakDual.toStrongDual ρ₂, t,
    (mem_jbStateSpace_iff_isJBState ρ₁).mp hρ₁,
    (mem_jbStateSpace_iff_isJBState ρ₂).mp hσ₂, ht0, ht1, ?_⟩
  apply StrongDual.toWeakDual.injective
  rw [map_sub, map_smul, map_smul]
  have h1 : StrongDual.toWeakDual (WeakDual.toStrongDual ρ₁) = ρ₁ :=
    StrongDual.toWeakDual.apply_symm_apply ρ₁
  have h2 : StrongDual.toWeakDual (WeakDual.toStrongDual ρ₂) = ρ₂ :=
    StrongDual.toWeakDual.apply_symm_apply ρ₂
  rw [h1, h2]
  exact heq.symm

end JordanDecomposition

/-- The Banach bidual `A**` of a unital JB-algebra `A`, wrapped as a dedicated carrier so that
its JBW-algebra structure carries no orphan global instances on `StrongDual`. -/
structure Bidual (A : Type*) [JBAlgebra A] where
  /-- Underlying continuous linear functional on `StrongDual ℝ A`. -/
  toDual : StrongDual ℝ (StrongDual ℝ A)

namespace Bidual

variable {A : Type*} [JBAlgebra A]

@[ext]
theorem ext {φ ψ : Bidual A} (h : φ.toDual = ψ.toDual) : φ = ψ := by
  cases φ; cases ψ; congr

instance instNormedAddCommGroup : NormedAddCommGroup (Bidual A) where
  add φ ψ := ⟨φ.toDual + ψ.toDual⟩
  zero := ⟨0⟩
  neg φ := ⟨-φ.toDual⟩
  sub φ ψ := ⟨φ.toDual - ψ.toDual⟩
  nsmul n φ := ⟨n • φ.toDual⟩
  zsmul n φ := ⟨n • φ.toDual⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n φ := ext (by
    change ((n.succ : ℤ) • φ.toDual) = (n : ℤ) • φ.toDual + φ.toDual
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n φ := ext (by
    change Int.negSucc n • φ.toDual = -(((n + 1 : ℕ) : ℤ) • φ.toDual)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  norm φ := ‖φ.toDual‖
  dist φ ψ := dist φ.toDual ψ.toDual
  edist φ ψ := edist φ.toDual ψ.toDual
  dist_self φ := dist_self φ.toDual
  dist_comm φ ψ := dist_comm φ.toDual ψ.toDual
  dist_triangle φ ψ χ := dist_triangle φ.toDual ψ.toDual χ.toDual
  edist_dist φ ψ := edist_dist φ.toDual ψ.toDual
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)
  dist_eq φ ψ := by
    change dist φ.toDual ψ.toDual = ‖(-φ.toDual) + ψ.toDual‖
    rw [dist_eq_norm, norm_sub_rev, sub_eq_add_neg, add_comm]

instance instNormedSpace : NormedSpace ℝ (Bidual A) where
  smul r φ := ⟨r • φ.toDual⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)
  norm_smul_le r φ := norm_smul_le r φ.toDual

instance instCompleteSpace : CompleteSpace (Bidual A) := by
  let e : Bidual A ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ A) :=
    { toFun := Bidual.toDual
      invFun := Bidual.mk
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  exact (completeSpace_congr (e := e.toEquiv)
    (e.toEquiv.isUniformEmbedding e.isometry.uniformContinuous
      e.symm.isometry.uniformContinuous)).mpr inferInstance

@[simp] theorem toDual_zero : (0 : Bidual A).toDual = 0 := rfl

@[simp] theorem toDual_add (φ ψ : Bidual A) : (φ + ψ).toDual = φ.toDual + ψ.toDual := rfl

@[simp] theorem toDual_sub (φ ψ : Bidual A) : (φ - ψ).toDual = φ.toDual - ψ.toDual := rfl

@[simp] theorem toDual_neg (φ : Bidual A) : (-φ).toDual = -φ.toDual := rfl

@[simp] theorem toDual_smul (r : ℝ) (φ : Bidual A) : (r • φ).toDual = r • φ.toDual := rfl

theorem norm_def (φ : Bidual A) : ‖φ‖ = ‖φ.toDual‖ := rfl

/-- Canonical isometric embedding `A → Bidual A` given by evaluation. -/
def ofElem (a : A) : Bidual A :=
  ⟨({ toFun := fun ψ ↦ ψ a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } : StrongDual ℝ A →ₗ[ℝ] ℝ).mkContinuous ‖a‖ fun ψ ↦ by
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, mul_comm] using ψ.le_opNorm a⟩

@[simp]
theorem ofElem_apply (a : A) (ψ : StrongDual ℝ A) : (ofElem a).toDual ψ = ψ a := by
  simp [ofElem]

theorem norm_ofElem (a : A) : ‖ofElem a‖ = ‖a‖ := by
  rw [norm_def]
  refine le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg a) fun ψ ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, mul_comm] using ψ.le_opNorm a
  · rcases subsingleton_or_nontrivial A with hsub | hnt
    · have : a = 0 := Subsingleton.elim a 0
      simp [this]
    · obtain ⟨ρ, s, hρ, hs, hval⟩ := exists_isJBState_signed_eq_norm a
      have h1 : ‖a‖ = |(ofElem a).toDual ρ| := by
        rw [ofElem_apply, ← hval]
        rcases hs with rfl | rfl
        · simp [abs_of_nonneg (show 0 ≤ ρ a by linarith [norm_nonneg a])]
        · rw [abs_of_nonpos (show ρ a ≤ 0 by linarith [norm_nonneg a])]
          ring
      calc
        ‖a‖ = ‖(ofElem a).toDual ρ‖ := h1
        _ ≤ ‖(ofElem a).toDual‖ * ‖ρ‖ := (ofElem a).toDual.le_opNorm ρ
        _ ≤ ‖(ofElem a).toDual‖ * 1 := mul_le_mul_of_nonneg_left hρ.norm_le_one (norm_nonneg _)
        _ = ‖(ofElem a).toDual‖ := mul_one _

/-- **Bidual norm bound from states:** if `|φ.toDual ρ| ≤ C` for every JB state `ρ` (with `0 ≤ C`),
then `‖φ‖ ≤ C`. -/
theorem norm_le_of_forall_state {φ : Bidual A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ρ : StrongDual ℝ A, IsJBState ρ → |φ.toDual ρ| ≤ C) : ‖φ‖ ≤ C := by
  rw [norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ψ ↦ ?_
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · have hψ0 : ψ = 0 := by ext a; exact (Subsingleton.elim a 0) ▸ map_zero ψ
    simp [hψ0]
  · by_cases hψ0 : ‖ψ‖ = 0
    · have h0 : ψ = 0 := norm_eq_zero.mp hψ0
      simp [h0]
    · have hpos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ0)
      let ψ₁ : StrongDual ℝ A := (‖ψ‖⁻¹) • ψ
      have hψ₁ : ‖ψ₁‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hψ0]
      obtain ⟨ρ₁, ρ₂, t, hρ₁, hρ₂, ht0, ht1, heq⟩ := exists_jbState_sub_of_norm_le_one hψ₁
      have hle1 : |φ.toDual ψ₁| ≤ C := by
        rw [heq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc
          |t * φ.toDual ρ₁ - (1 - t) * φ.toDual ρ₂|
              ≤ |t * φ.toDual ρ₁| + |(1 - t) * φ.toDual ρ₂| := abs_sub _ _
          _ = t * |φ.toDual ρ₁| + (1 - t) * |φ.toDual ρ₂| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
          _ ≤ t * C + (1 - t) * C := by
              gcongr
              · exact h ρ₁ hρ₁
              · exact h ρ₂ hρ₂
          _ = C := by ring
      have hψ_eq : ψ = ‖ψ‖ • ψ₁ := by
        simp [ψ₁, smul_smul, mul_inv_cancel₀ hψ0]
      have hval : ‖φ.toDual ψ‖ = ‖ψ‖ * |φ.toDual ψ₁| := by
        conv_lhs => rw [hψ_eq]
        rw [map_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos hpos]
      rw [hval, mul_comm C]
      exact mul_le_mul_of_nonneg_left hle1 hpos.le

/-- Two bidual elements that agree on all JB states are equal. -/
theorem ext_of_state {φ ψ : Bidual A}
    (h : ∀ ρ : StrongDual ℝ A, IsJBState ρ → φ.toDual ρ = ψ.toDual ρ) : φ = ψ := by
  apply sub_eq_zero.mp
  rw [← norm_eq_zero]
  refine le_antisymm (norm_le_of_forall_state le_rfl fun ρ hρ ↦ ?_) (norm_nonneg _)
  rw [toDual_sub, sub_apply, h ρ hρ, sub_self, abs_zero]

/-- Extending a bounded affine function on JB states to `Bidual A`. -/
theorem exists_bidual_of_affine_state [Nontrivial A] (f : StrongDual ℝ A → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ ρ, IsJBState ρ → |f ρ| ≤ C)
    (haff : ∀ ρ₁ ρ₂, IsJBState ρ₁ → IsJBState ρ₂ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f (t • ρ₁ + (1 - t) • ρ₂) = t * f ρ₁ + (1 - t) * f ρ₂) :
    ∃ φ : Bidual A, ‖φ‖ ≤ C ∧ ∀ ρ, IsJBState ρ → φ.toDual ρ = f ρ := by
  have hwell : ∀ (a₁ b₁ a₂ b₂ : ℝ) (ρ₁ σ₁ ρ₂ σ₂ : StrongDual ℝ A),
      0 ≤ a₁ → 0 ≤ b₁ → 0 ≤ a₂ → 0 ≤ b₂ →
      IsJBState ρ₁ → IsJBState σ₁ → IsJBState ρ₂ → IsJBState σ₂ →
      a₁ • ρ₁ - b₁ • σ₁ = a₂ • ρ₂ - b₂ • σ₂ →
      a₁ * f ρ₁ - b₁ * f σ₁ = a₂ * f ρ₂ - b₂ * f σ₂ := by
    intro a₁ b₁ a₂ b₂ ρ₁ σ₁ ρ₂ σ₂ ha₁ hb₁ ha₂ hb₂ hρ₁ hσ₁ hρ₂ hσ₂ heq
    have hsum : a₁ • ρ₁ + b₂ • σ₂ = a₂ • ρ₂ + b₁ • σ₁ := by
      calc
        a₁ • ρ₁ + b₂ • σ₂ = (a₁ • ρ₁ - b₁ • σ₁) + b₁ • σ₁ + b₂ • σ₂ := by abel
        _ = (a₂ • ρ₂ - b₂ • σ₂) + b₁ • σ₁ + b₂ • σ₂ := by rw [heq]
        _ = a₂ • ρ₂ + b₁ • σ₁ := by abel
    have h1 := congrArg (fun ψ : StrongDual ℝ A ↦ ψ 1) hsum
    simp only [add_apply, smul_apply, smul_eq_mul,
      hρ₁.map_one, hσ₁.map_one, hρ₂.map_one, hσ₂.map_one, mul_one] at h1
    set S : ℝ := a₁ + b₂
    have hS : S = a₂ + b₁ := h1
    by_cases hS0 : S = 0
    · have ha₁0 : a₁ = 0 := by linarith
      have hb₂0 : b₂ = 0 := by linarith
      have ha₂0 : a₂ = 0 := by linarith
      have hb₁0 : b₁ = 0 := by linarith
      simp [ha₁0, hb₁0, ha₂0, hb₂0]
    · have hS_pos : 0 < S := lt_of_le_of_ne (by linarith) (Ne.symm hS0)
      have hstate_eq : (a₁ / S) • ρ₁ + (1 - a₁ / S) • σ₂ = (a₂ / S) • ρ₂ + (1 - a₂ / S) • σ₁ := by
        have h1m1 : 1 - a₁ / S = b₂ / S := by
          have : S = a₁ + b₂ := rfl; field_simp [hS0]; linarith
        have h1m2 : 1 - a₂ / S = b₁ / S := by
          field_simp [hS0]; linarith
        rw [h1m1, h1m2]
        have hdiv : S⁻¹ • (a₁ • ρ₁ + b₂ • σ₂) = S⁻¹ • (a₂ • ρ₂ + b₁ • σ₁) := by rw [hsum]
        simpa only [smul_add, smul_smul, div_eq_inv_mul] using hdiv
      have hf_eq := congrArg f hstate_eq
      rw [haff ρ₁ σ₂ hρ₁ hσ₂ (a₁ / S) (div_nonneg ha₁ hS_pos.le)
            ((div_le_one hS_pos).mpr (by linarith)),
          haff ρ₂ σ₁ hρ₂ hσ₁ (a₂ / S) (div_nonneg ha₂ hS_pos.le)
            ((div_le_one hS_pos).mpr (by linarith))] at hf_eq
      have h1m1 : 1 - a₁ / S = b₂ / S := by field_simp [hS0]; linarith
      have h1m2 : 1 - a₂ / S = b₁ / S := by field_simp [hS0]; linarith
      rw [h1m1, h1m2] at hf_eq
      have hmul := congrArg (fun r ↦ S * r) hf_eq
      field_simp [hS0] at hmul
      linarith
  have hdecomp : ∀ ψ : StrongDual ℝ A, ∃ (a b : ℝ) (ρ σ : StrongDual ℝ A),
      0 ≤ a ∧ 0 ≤ b ∧ a + b = ‖ψ‖ ∧ IsJBState ρ ∧ IsJBState σ ∧ ψ = a • ρ - b • σ := by
    intro ψ
    obtain ⟨ρ₀, _, hρ₀, _, _⟩ := exists_isJBState_signed_eq_norm (1 : A)
    by_cases hψ0 : ‖ψ‖ = 0
    · exact ⟨0, 0, ρ₀, ρ₀, le_rfl, le_rfl, by simp [hψ0], hρ₀, hρ₀, by simp [norm_eq_zero.mp hψ0]⟩
    · have hpos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ0)
      let ψ₁ : StrongDual ℝ A := (‖ψ‖⁻¹) • ψ
      have hψ₁ : ‖ψ₁‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hψ0]
      obtain ⟨ρ₁, ρ₂, t, hρ₁, hρ₂, ht0, ht1, heq⟩ := exists_jbState_sub_of_norm_le_one hψ₁
      refine ⟨‖ψ‖ * t, ‖ψ‖ * (1 - t), ρ₁, ρ₂, mul_nonneg hpos.le ht0,
        mul_nonneg hpos.le (by linarith), by ring, hρ₁, hρ₂, ?_⟩
      have hψ_eq : ψ = ‖ψ‖ • ψ₁ := by simp [ψ₁, smul_smul, mul_inv_cancel₀ hψ0]
      calc
        ψ = ‖ψ‖ • ψ₁ := hψ_eq
        _ = ‖ψ‖ • (t • ρ₁ - (1 - t) • ρ₂) := by rw [heq]
        _ = (‖ψ‖ * t) • ρ₁ - (‖ψ‖ * (1 - t)) • ρ₂ := by rw [smul_sub, smul_smul, smul_smul]
  choose a b ρ σ ha hb hab hρ hσ hrep using hdecomp
  let F : StrongDual ℝ A → ℝ := fun ψ ↦ a ψ * f (ρ ψ) - b ψ * f (σ ψ)
  have hF_eq : ∀ (x y : ℝ) (ρ₁ σ₁ : StrongDual ℝ A), 0 ≤ x → 0 ≤ y →
      IsJBState ρ₁ → IsJBState σ₁ → F (x • ρ₁ - y • σ₁) = x * f ρ₁ - y * f σ₁ := by
    intro x y ρ₁ σ₁ hx hy hρ₁ hσ₁
    exact hwell _ _ _ _ _ _ _ _ (ha _) (hb _) hx hy (hρ _) (hσ _) hρ₁ hσ₁ (hrep _).symm
  have hF_state : ∀ ρ₁, IsJBState ρ₁ → F ρ₁ = f ρ₁ := by
    intro ρ₁ hρ₁
    have h1 := hF_eq 1 0 ρ₁ ρ₁ zero_le_one le_rfl hρ₁ hρ₁
    simpa using h1
  have hF_add : ∀ ψ₁ ψ₂, F (ψ₁ + ψ₂) = F ψ₁ + F ψ₂ := by
    intro ψ₁ ψ₂
    obtain ⟨ρ₀, _, hρ₀, _, _⟩ := exists_isJBState_signed_eq_norm (1 : A)
    let A₁ := a ψ₁ + a ψ₂
    let B₁ := b ψ₁ + b ψ₂
    let ρ' : StrongDual ℝ A :=
      if h : A₁ = 0 then ρ₀ else (a ψ₁ / A₁) • ρ ψ₁ + (a ψ₂ / A₁) • ρ ψ₂
    let σ' : StrongDual ℝ A :=
      if h : B₁ = 0 then ρ₀ else (b ψ₁ / B₁) • σ ψ₁ + (b ψ₂ / B₁) • σ ψ₂
    have hρ' : IsJBState ρ' := by
      by_cases hA : A₁ = 0
      · simp only [ρ', hA, ↓reduceDIte]; exact hρ₀
      · simp only [ρ', hA, ↓reduceDIte]
        have hA_pos : 0 < A₁ := lt_of_le_of_ne (add_nonneg (ha ψ₁) (ha ψ₂)) (Ne.symm hA)
        have hc := convex_jbStateSpace A ((mem_jbStateSpace_iff_isJBState _).mpr (hρ ψ₁))
          ((mem_jbStateSpace_iff_isJBState _).mpr (hρ ψ₂))
          (div_nonneg (ha ψ₁) hA_pos.le) (div_nonneg (ha ψ₂) hA_pos.le)
          (by rw [← add_div, div_self hA])
        exact (mem_jbStateSpace_iff_isJBState _).mp hc
    have hσ' : IsJBState σ' := by
      by_cases hB : B₁ = 0
      · simp only [σ', hB, ↓reduceDIte]; exact hρ₀
      · simp only [σ', hB, ↓reduceDIte]
        have hB_pos : 0 < B₁ := lt_of_le_of_ne (add_nonneg (hb ψ₁) (hb ψ₂)) (Ne.symm hB)
        have hc := convex_jbStateSpace A ((mem_jbStateSpace_iff_isJBState _).mpr (hσ ψ₁))
          ((mem_jbStateSpace_iff_isJBState _).mpr (hσ ψ₂))
          (div_nonneg (hb ψ₁) hB_pos.le) (div_nonneg (hb ψ₂) hB_pos.le)
          (by rw [← add_div, div_self hB])
        exact (mem_jbStateSpace_iff_isJBState _).mp hc
    have hA_smul : A₁ • ρ' = a ψ₁ • ρ ψ₁ + a ψ₂ • ρ ψ₂ := by
      by_cases hA : A₁ = 0
      · have h1 : a ψ₁ = 0 := by linarith [ha ψ₁, ha ψ₂]
        have h2 : a ψ₂ = 0 := by linarith [ha ψ₁, ha ψ₂]
        simp [hA, h1, h2]
      · simp only [ρ', hA, ↓reduceDIte, smul_add, smul_smul, mul_div_cancel₀ _ hA]
    have hB_smul : B₁ • σ' = b ψ₁ • σ ψ₁ + b ψ₂ • σ ψ₂ := by
      by_cases hB : B₁ = 0
      · have h1 : b ψ₁ = 0 := by linarith [hb ψ₁, hb ψ₂]
        have h2 : b ψ₂ = 0 := by linarith [hb ψ₁, hb ψ₂]
        simp [hB, h1, h2]
      · simp only [σ', hB, ↓reduceDIte, smul_add, smul_smul, mul_div_cancel₀ _ hB]
    have hsum_rep : ψ₁ + ψ₂ = A₁ • ρ' - B₁ • σ' := by
      rw [hA_smul, hB_smul]
      conv_lhs => rw [hrep ψ₁, hrep ψ₂]
      abel
    have hfA : A₁ * f ρ' = a ψ₁ * f (ρ ψ₁) + a ψ₂ * f (ρ ψ₂) := by
      by_cases hA : A₁ = 0
      · have h1 : a ψ₁ = 0 := by linarith [ha ψ₁, ha ψ₂]
        have h2 : a ψ₂ = 0 := by linarith [ha ψ₁, ha ψ₂]
        simp [hA, h1, h2]
      · have hA_pos : 0 < A₁ := lt_of_le_of_ne (add_nonneg (ha ψ₁) (ha ψ₂)) (Ne.symm hA)
        have h1m : 1 - a ψ₁ / A₁ = a ψ₂ / A₁ := by field_simp [hA]; dsimp [A₁]; ring
        have hρ'_eq : ρ' = (a ψ₁ / A₁) • ρ ψ₁ + (1 - a ψ₁ / A₁) • ρ ψ₂ := by
          simp [ρ', hA, h1m]
        rw [hρ'_eq, haff _ _ (hρ ψ₁) (hρ ψ₂) (a ψ₁ / A₁) (div_nonneg (ha ψ₁) hA_pos.le)
          ((div_le_one hA_pos).mpr (by linarith [ha ψ₂])), h1m]
        field_simp [hA]
    have hfB : B₁ * f σ' = b ψ₁ * f (σ ψ₁) + b ψ₂ * f (σ ψ₂) := by
      by_cases hB : B₁ = 0
      · have h1 : b ψ₁ = 0 := by linarith [hb ψ₁, hb ψ₂]
        have h2 : b ψ₂ = 0 := by linarith [hb ψ₁, hb ψ₂]
        simp [hB, h1, h2]
      · have hB_pos : 0 < B₁ := lt_of_le_of_ne (add_nonneg (hb ψ₁) (hb ψ₂)) (Ne.symm hB)
        have h1m : 1 - b ψ₁ / B₁ = b ψ₂ / B₁ := by field_simp [hB]; dsimp [B₁]; ring
        have hσ'_eq : σ' = (b ψ₁ / B₁) • σ ψ₁ + (1 - b ψ₁ / B₁) • σ ψ₂ := by
          simp [σ', hB, h1m]
        rw [hσ'_eq, haff _ _ (hσ ψ₁) (hσ ψ₂) (b ψ₁ / B₁) (div_nonneg (hb ψ₁) hB_pos.le)
          ((div_le_one hB_pos).mpr (by linarith [hb ψ₂])), h1m]
        field_simp [hB]
    rw [hsum_rep, hF_eq A₁ B₁ ρ' σ' (add_nonneg (ha ψ₁) (ha ψ₂)) (add_nonneg (hb ψ₁) (hb ψ₂))
      hρ' hσ', hfA, hfB]
    dsimp only [F]
    ring
  have hF_smul : ∀ (r : ℝ) (ψ : StrongDual ℝ A), F (r • ψ) = r * F ψ := by
    intro r ψ
    by_cases hr : 0 ≤ r
    · have hrep' : r • ψ = (r * a ψ) • ρ ψ - (r * b ψ) • σ ψ := by
        conv_lhs => rw [hrep ψ]
        simp [smul_sub, smul_smul]
      rw [hrep', hF_eq _ _ _ _ (mul_nonneg hr (ha ψ)) (mul_nonneg hr (hb ψ)) (hρ ψ) (hσ ψ)]
      dsimp only [F]; ring
    · have hnr : 0 ≤ -r := by linarith
      have hrep' : r • ψ = ((-r) * b ψ) • σ ψ - ((-r) * a ψ) • ρ ψ := by
        conv_lhs => rw [hrep ψ]
        module
      rw [hrep', hF_eq _ _ _ _ (mul_nonneg hnr (hb ψ)) (mul_nonneg hnr (ha ψ)) (hσ ψ) (hρ ψ)]
      dsimp only [F]; ring
  let FL : StrongDual ℝ A →ₗ[ℝ] ℝ :=
    { toFun := F
      map_add' := hF_add
      map_smul' := hF_smul }
  have hFL_bound : ∀ ψ : StrongDual ℝ A, ‖FL ψ‖ ≤ C * ‖ψ‖ := fun ψ ↦ by
    change |a ψ * f (ρ ψ) - b ψ * f (σ ψ)| ≤ C * ‖ψ‖
    calc
      |a ψ * f (ρ ψ) - b ψ * f (σ ψ)|
          ≤ |a ψ * f (ρ ψ)| + |b ψ * f (σ ψ)| := abs_sub _ _
      _ = a ψ * |f (ρ ψ)| + b ψ * |f (σ ψ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (ha ψ), abs_of_nonneg (hb ψ)]
      _ ≤ a ψ * C + b ψ * C := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (hbound _ (hρ ψ)) (ha ψ)
          · exact mul_le_mul_of_nonneg_left (hbound _ (hσ ψ)) (hb ψ)
      _ = C * (a ψ + b ψ) := by ring
      _ = C * ‖ψ‖ := by rw [hab ψ]
  let φ : Bidual A := ⟨FL.mkContinuous C hFL_bound⟩
  refine ⟨φ, ?_, fun ρ₁ hρ₁ ↦ by simpa [φ, FL] using hF_state ρ₁ hρ₁⟩
  rw [norm_def]
  exact LinearMap.mkContinuous_norm_le FL hC hFL_bound

end Bidual

/-! ### 3. State Hilbert Spaces and Bounded Strong Approximation -/

section StateHilbertSpaces

/-- Wrapper type carrying the pre-Hilbert inner product `⟪a, b⟫_ρ = ρ (a * b)` for a state `ρ`. -/
structure StatePreHilbert (A : Type*) [JBAlgebra A] (ρ : StrongDual ℝ A) (hρ : IsJBState ρ) where
  /-- Underlying element of `A`. -/
  val : A

namespace StatePreHilbert

variable {A : Type*} [JBAlgebra A] {ρ : StrongDual ℝ A} {hρ : IsJBState ρ}

@[ext]
theorem ext {x y : StatePreHilbert A ρ hρ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instAddCommGroup : AddCommGroup (StatePreHilbert A ρ hρ) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change ((n.succ : ℤ) • x.val) = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

instance instModule : Module ℝ (StatePreHilbert A ρ hρ) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- The `PreInnerProductSpace.Core` induced by a JB state `ρ`. -/
@[instance_reducible]
def core (hρ : IsJBState ρ) : PreInnerProductSpace.Core ℝ (StatePreHilbert A ρ hρ) where
  inner x y := ρ (x.val * y.val)
  conj_inner_symm x y := by simp [mul_comm]
  re_inner_nonneg x := hρ.nonneg_mul_self x.val
  add_left x y z := by
    change ρ ((x.val + y.val) * z.val) = ρ (x.val * z.val) + ρ (y.val * z.val)
    rw [add_mul, map_add]
  smul_left x y r := by
    change ρ ((r • x.val) * y.val) = r * ρ (x.val * y.val)
    rw [smul_mul_assoc, map_smul, smul_eq_mul]

instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (StatePreHilbert A ρ hρ) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _ (core hρ)

instance instInnerProductSpace :
    InnerProductSpace ℝ (StatePreHilbert A ρ hρ) :=
  InnerProductSpace.ofCore (core hρ)

end StatePreHilbert

/-- The real Hilbert space completion `H_ρ` associated with a JB state `ρ` (`hρ : IsJBState ρ`). -/
abbrev StateHilbert (A : Type*) [JBAlgebra A] (ρ : StrongDual ℝ A) (hρ : IsJBState ρ) : Type _ :=
  UniformSpace.Completion (StatePreHilbert A ρ hρ)

section StateHilbertAPI

variable {A : Type*} [JBAlgebra A] {ρ : StrongDual ℝ A} (hρ : IsJBState ρ)

/-- Canonical contractive map `η_ρ : A →L[ℝ] StateHilbert A ρ hρ`. -/
def stateEta (hρ : IsJBState ρ) : A →L[ℝ] StateHilbert A ρ hρ :=
  ({ toFun := fun a ↦ (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ)
        (⟨a⟩ : StatePreHilbert A ρ hρ) : StateHilbert A ρ hρ)
     map_add' := fun a b ↦ by
       change UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ)
         ((⟨a⟩ : StatePreHilbert A ρ hρ) + ⟨b⟩) = _
       rw [map_add]
     map_smul' := fun r a ↦ by
       change UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ)
         (r • (⟨a⟩ : StatePreHilbert A ρ hρ)) = _
       rw [map_smul]; rfl } : A →ₗ[ℝ] StateHilbert A ρ hρ).mkContinuous 1 fun a ↦ by
    change ‖UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (⟨a⟩ : StatePreHilbert A ρ hρ)‖ ≤ 1 * ‖a‖
    rw [LinearIsometry.norm_map, one_mul]
    have hsq : ‖(⟨a⟩ : StatePreHilbert A ρ hρ)‖ ^ 2 = ρ (a * a) := by
      rw [← real_inner_self_eq_norm_sq]
      rfl
    have hle : ρ (a * a) ≤ ‖a‖ ^ 2 := by
      calc
        ρ (a * a) ≤ |ρ (a * a)| := le_abs_self _
        _ ≤ ‖a * a‖ := hρ.abs_apply_le_norm (a * a)
        _ = ‖a‖ ^ 2 := JBAlgebra.norm_mul_self a
    nlinarith [norm_nonneg (⟨a⟩ : StatePreHilbert A ρ hρ), norm_nonneg a]

theorem inner_stateEta (a b : A) :
    ⟪stateEta hρ a, stateEta hρ b⟫_ℝ = ρ (a * b) := by
  change ⟪(UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (⟨a⟩ : StatePreHilbert A ρ hρ)),
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (⟨b⟩ : StatePreHilbert A ρ hρ))⟫_ℝ = ρ (a * b)
  rw [LinearIsometry.inner_map_map]
  rfl

theorem norm_stateEta_sq (a : A) : ‖stateEta hρ a‖ ^ 2 = ρ (a * a) := by
  rw [← real_inner_self_eq_norm_sq, inner_stateEta]

theorem norm_stateEta_le (a : A) : ‖stateEta hρ a‖ ≤ ‖a‖ := by
  have hsq : ‖stateEta hρ a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [norm_stateEta_sq]
    calc
      ρ (a * a) ≤ |ρ (a * a)| := le_abs_self _
      _ ≤ ‖a * a‖ := hρ.abs_apply_le_norm (a * a)
      _ = ‖a‖ ^ 2 := JBAlgebra.norm_mul_self a
  nlinarith [norm_nonneg (stateEta hρ a), norm_nonneg a]

theorem denseRange_stateEta : DenseRange (stateEta hρ) := by
  have hsurj : Function.Surjective (fun a : A ↦ (⟨a⟩ : StatePreHilbert A ρ hρ)) :=
    fun ⟨a⟩ ↦ ⟨a, rfl⟩
  have hcomp : ((↑) : StatePreHilbert A ρ hρ → StateHilbert A ρ hρ) ∘
      (fun a : A ↦ (⟨a⟩ : StatePreHilbert A ρ hρ)) = stateEta hρ := by
    ext a; rfl
  rw [← hcomp]
  exact (UniformSpace.Completion.denseRange_coe (α := StatePreHilbert A ρ hρ)).comp
    hsurj.denseRange (UniformSpace.Completion.continuous_coe _)

/-- For a JB state `ρ` and `b : A`, the bounded functional `ρ_b(a) = ρ(b * a)` satisfies
`‖ρ_b‖ ≤ ‖stateEta hρ b‖`. -/
def mulStateFunctional (hρ : IsJBState ρ) (b : A) : StrongDual ℝ A :=
  ({ toFun := fun a ↦ ρ (b * a)
     map_add' := fun a₁ a₂ ↦ by rw [mul_add, map_add]
     map_smul' := fun r a ↦ by
       simp only [mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply] } :
    A →ₗ[ℝ] ℝ).mkContinuous ‖stateEta hρ b‖ fun a ↦ by
      change |ρ (b * a)| ≤ ‖stateEta hρ b‖ * ‖a‖
      rw [← inner_stateEta hρ b a]
      calc
        |⟪stateEta hρ b, stateEta hρ a⟫_ℝ|
            ≤ ‖stateEta hρ b‖ * ‖stateEta hρ a‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖stateEta hρ b‖ * ‖a‖ :=
            mul_le_mul_of_nonneg_left (norm_stateEta_le hρ a) (norm_nonneg _)

@[simp]
theorem mulStateFunctional_apply (b a : A) : mulStateFunctional hρ b a = ρ (b * a) := by
  simp [mulStateFunctional]

theorem norm_mulStateFunctional_le (b : A) :
    ‖mulStateFunctional hρ b‖ ≤ ‖stateEta hρ b‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) fun a ↦ by
    change |ρ (b * a)| ≤ ‖stateEta hρ b‖ * ‖a‖
    rw [← inner_stateEta hρ b a]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_stateEta_le hρ a) (norm_nonneg _))

theorem mulStateFunctional_sub (b₁ b₂ : A) :
    mulStateFunctional hρ (b₁ - b₂) = mulStateFunctional hρ b₁ - mulStateFunctional hρ b₂ := by
  ext a; simp [sub_mul]

private def mulStateFunctionalLM (hρ : IsJBState ρ) : A →ₗ[ℝ] StrongDual ℝ A where
  toFun := mulStateFunctional hρ
  map_add' b₁ b₂ := by ext a; simp [add_mul]
  map_smul' r b := by ext a; simp [smul_mul_assoc]

/-- The bounded linear map `H_ρ →L[ℝ] StrongDual ℝ A` extending `η_ρ b ↦ ρ_b`. -/
def stateHilbertToDual (hρ : IsJBState ρ) : StateHilbert A ρ hρ →L[ℝ] StrongDual ℝ A :=
  (mulStateFunctionalLM hρ).extendOfNorm (stateEta hρ).toLinearMap

theorem stateHilbertToDual_stateEta (b : A) :
    stateHilbertToDual hρ (stateEta hρ b) = mulStateFunctional hρ b := by
  refine LinearMap.extendOfNorm_eq (denseRange_stateEta hρ) ⟨1, fun x ↦ ?_⟩ b
  change ‖mulStateFunctional hρ x‖ ≤ 1 * ‖stateEta hρ x‖
  simpa only [one_mul] using norm_mulStateFunctional_le hρ x

theorem norm_stateHilbertToDual_le (v : StateHilbert A ρ hρ) :
    ‖stateHilbertToDual hρ v‖ ≤ ‖v‖ := by
  have h := LinearMap.norm_extendOfNorm_apply_le (denseRange_stateEta hρ) 1
    (f := mulStateFunctionalLM hρ)
    (fun x ↦ by
      change ‖mulStateFunctional hρ x‖ ≤ 1 * ‖stateEta hρ x‖
      simpa only [one_mul] using norm_mulStateFunctional_le hρ x) v
  dsimp only [stateHilbertToDual]
  simpa only [one_mul] using h

/-- For each JB state `ρ`, the canonical contractive map `η̃_ρ : Bidual A →L[ℝ] StateHilbert A ρ hρ`
characterized by `⟪η̃_ρ φ, η_ρ b⟫ = φ(ρ_b)`. -/
def bidualEta (hρ : IsJBState ρ) : Bidual A →L[ℝ] StateHilbert A ρ hρ :=
  ({ toFun := fun φ ↦
       (InnerProductSpace.toDual ℝ (StateHilbert A ρ hρ)).symm
         (φ.toDual.comp (stateHilbertToDual hρ))
     map_add' := fun φ ψ ↦ by
       have : (φ + ψ).toDual.comp (stateHilbertToDual hρ) =
           φ.toDual.comp (stateHilbertToDual hρ) + ψ.toDual.comp (stateHilbertToDual hρ) := by
         ext v; rfl
       rw [this, map_add]
     map_smul' := fun r φ ↦ by
       have : (r • φ).toDual.comp (stateHilbertToDual hρ) =
           r • (φ.toDual.comp (stateHilbertToDual hρ)) := by
         ext v; rfl
       rw [this, map_smul]; rfl } : Bidual A →ₗ[ℝ] StateHilbert A ρ hρ).mkContinuous 1 fun φ ↦ by
    rw [one_mul]
    change ‖(InnerProductSpace.toDual ℝ (StateHilbert A ρ hρ)).symm
      (φ.toDual.comp (stateHilbertToDual hρ))‖ ≤ ‖φ‖
    rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun v ↦ ?_
    calc
      ‖φ.toDual (stateHilbertToDual hρ v)‖
          ≤ ‖φ.toDual‖ * ‖stateHilbertToDual hρ v‖ := φ.toDual.le_opNorm _
      _ ≤ ‖φ‖ * ‖v‖ := mul_le_mul_of_nonneg_left (norm_stateHilbertToDual_le hρ v) (norm_nonneg φ)

theorem inner_bidualEta_stateEta (φ : Bidual A) (b : A) :
    ⟪bidualEta hρ φ, stateEta hρ b⟫_ℝ = φ.toDual (mulStateFunctional hρ b) := by
  change ⟪(InnerProductSpace.toDual ℝ (StateHilbert A ρ hρ)).symm
    (φ.toDual.comp (stateHilbertToDual hρ)), stateEta hρ b⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  change φ.toDual (stateHilbertToDual hρ (stateEta hρ b)) = _
  rw [stateHilbertToDual_stateEta]

theorem inner_bidualEta_eq (φ : Bidual A) (v : StateHilbert A ρ hρ) :
    ⟪bidualEta hρ φ, v⟫_ℝ = φ.toDual (stateHilbertToDual hρ v) := by
  change ⟪(InnerProductSpace.toDual ℝ (StateHilbert A ρ hρ)).symm
    (φ.toDual.comp (stateHilbertToDual hρ)), v⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem norm_bidualEta_le (φ : Bidual A) : ‖bidualEta hρ φ‖ ≤ ‖φ‖ := by
  change ‖(InnerProductSpace.toDual ℝ (StateHilbert A ρ hρ)).symm
    (φ.toDual.comp (stateHilbertToDual hρ))‖ ≤ ‖φ‖
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun v ↦ ?_
  calc
    ‖φ.toDual (stateHilbertToDual hρ v)‖
        ≤ ‖φ.toDual‖ * ‖stateHilbertToDual hρ v‖ := φ.toDual.le_opNorm _
    _ ≤ ‖φ‖ * ‖v‖ := mul_le_mul_of_nonneg_left (norm_stateHilbertToDual_le hρ v) (norm_nonneg φ)

theorem bidualEta_ofElem (a : A) : bidualEta hρ (Bidual.ofElem a) = stateEta hρ a := by
  apply ext_inner_right ℝ
  intro v
  have hcl : IsClosed {w : StateHilbert A ρ hρ |
      ⟪bidualEta hρ (Bidual.ofElem a), w⟫_ℝ = ⟪stateEta hρ a, w⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have hsub : Set.range (stateEta hρ) ⊆ {w |
      ⟪bidualEta hρ (Bidual.ofElem a), w⟫_ℝ = ⟪stateEta hρ a, w⟫_ℝ} := by
    rintro _ ⟨b, rfl⟩
    change ⟪bidualEta hρ (Bidual.ofElem a), stateEta hρ b⟫_ℝ = ⟪stateEta hρ a, stateEta hρ b⟫_ℝ
    rw [inner_bidualEta_stateEta, Bidual.ofElem_apply,
      mulStateFunctional_apply, inner_stateEta, mul_comm]
  exact closure_minimal hsub hcl (denseRange_stateEta hρ v)

theorem bidualEta_apply_one (φ : Bidual A) :
    ⟪bidualEta hρ φ, stateEta hρ 1⟫_ℝ = φ.toDual ρ := by
  rw [inner_bidualEta_stateEta]
  congr 1
  ext a
  simp

/-- **Bounded strong approximation (Goldstine–Mazur in finite state Hilbert products):**
for any `φ : Bidual A`, finite family of states `ρ : Fin n → StrongDual ℝ A`, and `ε > 0`,
there exists `a : A` with `‖a‖ ≤ ‖φ‖` such that `‖η_{ρ_i}(a) - η̃_{ρ_i}(φ)‖ < ε` for all `i`. -/
theorem exists_strong_approx (φ : Bidual A) {n : ℕ}
    (ρ : Fin n → StrongDual ℝ A) (hρ : ∀ i, IsJBState (ρ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ ‖φ‖ ∧ ∀ i : Fin n, ‖stateEta (hρ i) a - bidualEta (hρ i) φ‖ < ε := by
  let H := PiLp 2 fun i : Fin n ↦ StateHilbert A (ρ i) (hρ i)
  let Φ : A → H := fun a ↦ WithLp.toLp 2 fun i ↦ stateEta (hρ i) a
  let v : H := WithLp.toLp 2 fun i ↦ bidualEta (hρ i) φ
  let C : Set H := Φ '' Metric.closedBall (0 : A) ‖φ‖
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ u v hu hv huv
    refine ⟨u • a₁ + v • a₂, convex_closedBall (0 : A) ‖φ‖ ha₁ ha₂ hu hv huv, ?_⟩
    ext i
    simp only [Φ, map_add, map_smul]
    rfl
  have hv_mem : v ∈ closure C := by
    by_contra hnot
    obtain ⟨f, u, hlt, hu⟩ :=
      geometric_hahn_banach_closed_point hC_conv.closure isClosed_closure hnot
    let w : H := (InnerProductSpace.toDual ℝ H).symm f
    have hf : ∀ x : H, f x = ⟪w, x⟫_ℝ := fun x ↦ by
      rw [← InnerProductSpace.toDual_symm_apply]
    have hlt' : ∀ x ∈ C, ⟪w, x⟫_ℝ < u := fun x hx ↦ by
      rw [← hf]; exact hlt x (subset_closure hx)
    have hu' : u < ⟪w, v⟫_ℝ := by rw [← hf]; exact hu
    let δ : ℝ := ⟪w, v⟫_ℝ - u
    have hδ : 0 < δ := sub_pos.mpr hu'
    have hR : ∀ x ∈ C, ‖x‖ ≤ Real.sqrt n * ‖φ‖ := by
      rintro _ ⟨a, ha, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at ha
      have hsq : ‖Φ a‖ ^ 2 ≤ (n : ℝ) * ‖φ‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc
          ∑ i : Fin n, ‖stateEta (hρ i) a‖ ^ 2
              ≤ ∑ _i : Fin n, ‖φ‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have := (norm_stateEta_le (hρ i) a).trans ha
                nlinarith [norm_nonneg (stateEta (hρ i) a)]
          _ = (n : ℝ) * ‖φ‖ ^ 2 := by simp
      have hnonneg : 0 ≤ Real.sqrt n * ‖φ‖ := by positivity
      have hsq' : (Real.sqrt n * ‖φ‖) ^ 2 = (n : ℝ) * ‖φ‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      nlinarith [norm_nonneg (Φ a)]
    have hv_norm : ‖v‖ ≤ Real.sqrt n * ‖φ‖ := by
      have hsq : ‖v‖ ^ 2 ≤ (n : ℝ) * ‖φ‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc
          ∑ i : Fin n, ‖bidualEta (hρ i) φ‖ ^ 2
              ≤ ∑ _i : Fin n, ‖φ‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have := norm_bidualEta_le (hρ i) φ
                nlinarith [norm_nonneg (bidualEta (hρ i) φ)]
          _ = (n : ℝ) * ‖φ‖ ^ 2 := by simp
      have hnonneg : 0 ≤ Real.sqrt n * ‖φ‖ := by positivity
      have hsq' : (Real.sqrt n * ‖φ‖) ^ 2 = (n : ℝ) * ‖φ‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      nlinarith [norm_nonneg v]
    let M : ℝ := Real.sqrt n * ‖φ‖ + 1
    have hM_pos : 0 < M := by positivity
    have happrox : ∀ i : Fin n, ∃ b : A,
        ‖stateEta (hρ i) b - w i‖ < δ / (4 * M * (n + 1 : ℝ)) := by
      intro i
      have hd : DenseRange (stateEta (hρ i)) := denseRange_stateEta (hρ i)
      obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp (hd (w i))
        (δ / (4 * M * (n + 1 : ℝ))) (by positivity)
      exact ⟨b, by simpa only [dist_eq_norm, norm_sub_rev] using hb⟩
    choose b hb using happrox
    let wb : H := WithLp.toLp 2 fun i ↦ stateEta (hρ i) (b i)
    have hwb_dist : ‖wb - w‖ ≤ δ / (4 * M) := by
      have hsq : ‖wb - w‖ ^ 2 ≤ (δ / (4 * M)) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm : ∀ i : Fin n, ‖stateEta (hρ i) (b i) - w i‖ ^ 2 ≤
            (δ / (4 * M * (n + 1 : ℝ))) ^ 2 := fun i ↦ by
          have := (hb i).le
          nlinarith [norm_nonneg (stateEta (hρ i) (b i) - w i)]
        calc
          ∑ i : Fin n, ‖(wb - w) i‖ ^ 2
              ≤ ∑ _i : Fin n, (δ / (4 * M * (n + 1 : ℝ))) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (n : ℝ) * (δ / (4 * M * (n + 1 : ℝ))) ^ 2 := by simp
          _ ≤ (n + 1 : ℝ) ^ 2 * (δ / (4 * M * (n + 1 : ℝ))) ^ 2 := by
                gcongr
                nlinarith [Nat.cast_nonneg (α := ℝ) n]
          _ = (δ / (4 * M)) ^ 2 := by
                have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
                field_simp [hn1, hM_pos.ne']
      nlinarith [norm_nonneg (wb - w), div_nonneg hδ.le (show 0 ≤ 4 * M by positivity)]
    let ψ : StrongDual ℝ A := ∑ i : Fin n, mulStateFunctional (hρ i) (b i)
    have hψ_a : ∀ a : A, ψ a = ⟪wb, Φ a⟫_ℝ := fun a ↦ by
      rw [PiLp.inner_apply]
      simp only [ψ, FunLike.coe_sum, Finset.sum_apply, mulStateFunctional_apply, wb, Φ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_stateEta]
    have hψ_φ : φ.toDual ψ = ⟪wb, v⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp only [ψ, map_sum, wb, v]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm, inner_bidualEta_stateEta]
    have hφ_gt : u + δ / 2 < φ.toDual ψ := by
      rw [hψ_φ]
      have hdiff : |⟪wb - w, v⟫_ℝ| ≤ δ / 4 := by
        calc
          |⟪wb - w, v⟫_ℝ| ≤ ‖wb - w‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ (δ / (4 * M)) * M :=
              mul_le_mul hwb_dist (hv_norm.trans (by linarith)) (norm_nonneg v) (by positivity)
          _ = δ / 4 := by field_simp [hM_pos.ne']
      have hsub : ⟪wb, v⟫_ℝ = ⟪w, v⟫_ℝ + ⟪wb - w, v⟫_ℝ := by
        rw [inner_sub_left]; ring
      have := (abs_le.mp hdiff).1
      linarith
    have hψ_bound : ∀ a ∈ Metric.closedBall (0 : A) ‖φ‖, ψ a ≤ u + δ / 4 := by
      intro a ha
      rw [hψ_a]
      have h1 : ⟪w, Φ a⟫_ℝ < u := hlt' (Φ a) ⟨a, ha, rfl⟩
      have hdiff : |⟪wb - w, Φ a⟫_ℝ| ≤ δ / 4 := by
        calc
          |⟪wb - w, Φ a⟫_ℝ| ≤ ‖wb - w‖ * ‖Φ a‖ := abs_real_inner_le_norm _ _
          _ ≤ (δ / (4 * M)) * M :=
              mul_le_mul hwb_dist ((hR (Φ a) ⟨a, ha, rfl⟩).trans (by linarith))
                (norm_nonneg _) (by positivity)
          _ = δ / 4 := by field_simp [hM_pos.ne']
      have hsub : ⟪wb, Φ a⟫_ℝ = ⟪w, Φ a⟫_ℝ + ⟪wb - w, Φ a⟫_ℝ := by
        rw [inner_sub_left]; ring
      have := (abs_le.mp hdiff).2
      linarith
    have hφ_le : φ.toDual ψ ≤ u + δ / 4 := by
      by_cases hφ0 : ‖φ‖ = 0
      · have h0 : φ = 0 := norm_eq_zero.mp hφ0
        have h0C : (0 : H) ∈ C := ⟨0, by simp, by ext i; simp [Φ]⟩
        have h0lt : 0 < u := by simpa using hlt' 0 h0C
        rw [h0, Bidual.toDual_zero]
        simp only [zero_apply]
        linarith
      · have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
        have hψ_op : ‖ψ‖ ≤ (u + δ / 4) / ‖φ‖ := by
          have h0C : (0 : H) ∈ C := ⟨0, by simp, by ext i; simp [Φ]⟩
          have h0lt : 0 < u := by simpa using hlt' 0 h0C
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
          by_cases ha0 : ‖a‖ = 0
          · have ha : a = 0 := norm_eq_zero.mp ha0
            simp [ha]
          · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
            let a₁ : A := (‖φ‖ / ‖a‖) • a
            have ha₁ : a₁ ∈ Metric.closedBall (0 : A) ‖φ‖ := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (div_pos hφ_pos ha_pos), div_mul_cancel₀ _ ha0]
            have ha₂ : -a₁ ∈ Metric.closedBall (0 : A) ‖φ‖ := by
              rwa [Metric.mem_closedBall, dist_zero_right, norm_neg, ← dist_zero_right,
                ← Metric.mem_closedBall]
            have h1 := hψ_bound a₁ ha₁
            have h2 := hψ_bound (-a₁) ha₂
            rw [map_neg] at h2
            have habs : |ψ a₁| ≤ u + δ / 4 := abs_le.mpr ⟨by linarith, h1⟩
            rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (div_pos hφ_pos ha_pos)] at habs
            rw [Real.norm_eq_abs]
            have : |ψ a| * ‖φ‖ ≤ (u + δ / 4) * ‖a‖ := by
              have hmul := mul_le_mul_of_nonneg_right habs ha_pos.le
              have hsimp : ‖φ‖ / ‖a‖ * |ψ a| * ‖a‖ = |ψ a| * ‖φ‖ := by field_simp [ha0]
              linarith
            rw [div_mul_eq_mul_div, le_div_iff₀ hφ_pos]
            linarith
        calc
          φ.toDual ψ ≤ |φ.toDual ψ| := le_abs_self _
          _ = ‖φ.toDual ψ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖φ.toDual‖ * ‖ψ‖ := φ.toDual.le_opNorm ψ
          _ ≤ ‖φ‖ * ((u + δ / 4) / ‖φ‖) :=
              mul_le_mul_of_nonneg_left hψ_op (norm_nonneg φ)
          _ = u + δ / 4 := mul_div_cancel₀ _ hφ0
    linarith
  obtain ⟨x, hxC, hxdist⟩ := Metric.mem_closure_iff.mp hv_mem ε hε
  obtain ⟨a, ha, rfl⟩ := hxC
  rw [Metric.mem_closedBall, dist_zero_right] at ha
  refine ⟨a, ha, fun i ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev] at hxdist
  exact (PiLp.norm_apply_le (Φ a - v) i).trans_lt hxdist

end StateHilbertAPI

end StateHilbertSpaces

end PaperLib.JBAlgebra.BidualJBW
