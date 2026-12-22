/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.BidualOrder

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Central Covers, Type I Factor Compressions, and Mazur Exposed States

Following Hanche-Olsen and Størmer, *Jordan Operator Algebras* (Pitman, 1984), Chapters 4–5, and
Mazur (1933), this module establishes:

1. **Central cover and Type I factor compression**: the monotone infimum `z` of all central
   projections above a minimal projection `e` gives a Type I JBW-factor `FactorCompress A z hz`
   with unital Jordan homomorphism `factorHom A hz`, monotone completeness, and finite-dimensional
   collapse.
2. **Separability and Mazur's 1933 Gâteaux-differentiability theorem**: every two-generated closed
   JB-subalgebra is separable, and every nonzero element of a separable unital JB-algebra is
   separated by an exposed pure state and therefore by a Type I JBW-factor representation.

## References

* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Monographs and Studies in
  Mathematics, Vol. 21, Pitman, Boston, 1984, §4.5 and §5.1–5.3.
* S. Mazur, *Über konvexe Mengen in linearen normierten Räumen*, Studia Mathematica 4 (1933),
  70–84.
-/

public section

noncomputable section

open Filter Topology PaperLib.CommJordan PaperLib.JordanBanach
open JBAlgebra.OrderStateCone PaperLib.JBAlgebra.BidualJBW
open scoped JordanAlgHom InnerProductSpace

namespace PaperLib.JBAlgebra.BidualExposedFactor

/-! ### 3. Central Projections, Central Cover, and Factor Compression -/

section CentralCoverAndFactor

variable {A : Type*} [JBAlgebra A]

/-- A projection `w` in `Bidual A` is **central** if `w * w = w` and multiplication by `w`
associates with all products: `w * (φ * ψ) = (w * φ) * ψ`. -/
@[expose] def IsCentralProj (w : Bidual A) : Prop :=
  w * w = w ∧ ∀ φ ψ : Bidual A, w * (φ * ψ) = (w * φ) * ψ

theorem isCentralProj_one : IsCentralProj (1 : Bidual A) :=
  ⟨one_mul 1, fun _ _ ↦ by simp⟩

theorem isCentralProj_zero : IsCentralProj (0 : Bidual A) :=
  ⟨zero_mul 0, fun _ _ ↦ by simp⟩

theorem IsCentralProj.one_sub {w : Bidual A} (hw : IsCentralProj w) : IsCentralProj (1 - w) := by
  refine ⟨?_, fun φ ψ ↦ ?_⟩
  · rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hw.1]; abel
  · rw [sub_mul, sub_mul, sub_mul, one_mul, one_mul, hw.2 φ ψ]

theorem IsCentralProj.mul {w₁ w₂ : Bidual A} (h₁ : IsCentralProj w₁) (h₂ : IsCentralProj w₂) :
    IsCentralProj (w₁ * w₂) := by
  refine ⟨?_, fun φ ψ ↦ ?_⟩
  · rw [← h₁.2 w₂ (w₁ * w₂), h₂.2 w₁ w₂, mul_comm w₂ w₁, ← h₁.2 w₂ w₂, h₁.2 w₁ (w₂ * w₂),
      h₁.1, h₂.1]
  · rw [← h₁.2 w₂ (φ * ψ), h₂.2 φ ψ, h₁.2 (w₂ * φ) ψ, ← h₁.2 w₂ φ]

theorem IsCentralProj.quadOp_eq_mul {w : Bidual A} (hw : IsCentralProj w) (φ : Bidual A) :
    CommJordan.quadOp ℝ w φ = w * φ := by
  rw [CommJordan.quadOp_apply, hw.1, hw.2 w φ, hw.1, two_smul]; abel

theorem isPos_sub_of_mul_eq_self {w e : Bidual A} (hw : w * w = w) (he : e * e = e)
    (hwe : w * e = e) : IsPos (w - e) := by
  refine ⟨w - e, ?_⟩
  rw [sub_mul, mul_sub, mul_sub, hw, he, hwe, mul_comm e w, hwe]
  abel

/-- **Central cover of a projection**: the monotone infimum `z` of all central projections above
`e` is the smallest central projection satisfying `z * e = e`. -/
theorem exists_centralCover {e : Bidual A} (_he : e * e = e) :
    ∃ z : Bidual A,
      IsCentralProj z ∧ z * e = e ∧
      ∀ w : Bidual A, IsCentralProj w → w * e = e → IsPos (w - z) := by
  let S : Set (Bidual A) := {w : Bidual A | IsCentralProj w ∧ w * e = e}
  have hne : S.Nonempty := ⟨1, isCentralProj_one, one_mul e⟩
  have hdir : DirectedOn (fun x y : Bidual A ↦ IsPos (x - y)) S := by
    intro w₁ hw₁ w₂ hw₂
    refine ⟨w₁ * w₂, ⟨hw₁.1.mul hw₂.1, by rw [← hw₁.1.2 w₂ e, hw₂.2, hw₁.2]⟩, ?_, ?_⟩
    · refine isPos_sub_of_mul_eq_self hw₁.1.1 (hw₁.1.mul hw₂.1).1 ?_
      rw [hw₁.1.2 w₁ w₂, hw₁.1.1]
    · refine isPos_sub_of_mul_eq_self hw₂.1.1 (hw₁.1.mul hw₂.1).1 ?_
      rw [mul_comm w₁ w₂, hw₂.1.2 w₂ w₁, hw₂.1.1]
  have hbdd : ∀ w ∈ S, ‖w‖ ≤ 1 := by
    intro w hw
    have hsq := JBAlgebra.norm_mul_self w
    rw [hw.1.1] at hsq
    nlinarith [norm_nonneg w]
  obtain ⟨z, hlb, hglb, _, hstr⟩ := exists_monotone_inf hne hdir hbdd
  have hz_idem : z * z = z := by
    refine mul_self_eq_self_of_strong_approx (S := S) (fun {ρ} hρ {ε} hε ↦ ?_) (fun w hw ↦ hw.1.1)
    obtain ⟨w, hw, hwε⟩ := hstr hρ hε
    refine ⟨w, hw, ?_⟩
    have : z - w = -(w - z) := by abel
    rw [this, map_neg, norm_neg]
    exact hwε
  have hze : z * e = e := by
    have h0 : (z - 1) * e = 0 := by
      refine mul_eq_zero_of_strong_approx (S := (fun w ↦ w - 1) '' S) (fun {ρ} hρ {ε} hε ↦ ?_) ?_
      · obtain ⟨w, hw, hwε⟩ := hstr hρ hε
        refine ⟨w - 1, ⟨w, hw, rfl⟩, ?_⟩
        have : z - 1 - (w - 1) = -(w - z) := by abel
        rw [this, map_neg, norm_neg]; exact hwε
      · rintro _ ⟨w, hw, rfl⟩
        rw [sub_mul, one_mul, hw.2, sub_self]
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact h0
  have hz_cent : ∀ φ ψ : Bidual A, z * (φ * ψ) = (z * φ) * ψ := by
    intro φ ψ
    apply Bidual.ext_of_state
    intro ρ hρ
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq]
    obtain ⟨ω, hω⟩ := exists_mul_dual_functional ψ ρ
    have hdecomp : ∃ (c₁ c₂ : ℝ) (σ₁ σ₂ : StrongDual ℝ A),
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ IsJBState σ₁ ∧ IsJBState σ₂ ∧ ω = c₁ • σ₁ - c₂ • σ₂ := by
      by_cases hω0 : ‖ω‖ = 0
      · exact ⟨0, 0, ρ, ρ, le_rfl, le_rfl, hρ, hρ, by simp [norm_eq_zero.mp hω0]⟩
      · have hpos : 0 < ‖ω‖ := lt_of_le_of_ne (norm_nonneg ω) (Ne.symm hω0)
        have hnt : Nontrivial A := by
          by_contra hnot
          have hsub : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnot
          have h0 := hρ.map_one
          rw [Subsingleton.elim (1 : A) 0, map_zero] at h0
          exact zero_ne_one h0
        let ω₁ : StrongDual ℝ A := (‖ω‖⁻¹) • ω
        have hω₁ : ‖ω₁‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hω0]
        obtain ⟨σ₁, σ₂, t, hσ₁, hσ₂, ht0, ht1, heq⟩ := exists_jbState_sub_of_norm_le_one hω₁
        refine ⟨‖ω‖ * t, ‖ω‖ * (1 - t), σ₁, σ₂, mul_nonneg hpos.le ht0,
          mul_nonneg hpos.le (sub_nonneg.mpr ht1), hσ₁, hσ₂, ?_⟩
        have h1 : ω = ‖ω‖ • ω₁ := by simp [ω₁, smul_smul, mul_inv_cancel₀ hω0]
        conv_lhs => rw [h1, heq, smul_sub, smul_smul, smul_smul]
    obtain ⟨c₁, c₂, σ₁, σ₂, hc₁, hc₂, hσ₁, hσ₂, hω_eq⟩ := hdecomp
    let K : ℝ := ‖φ * ψ‖ + (c₁ + c₂) * ‖φ‖ + 1
    have hK : 0 < K := by positivity
    let η : ℝ := (ε / K) ^ 2 / 3
    have hη : 0 < η := by positivity
    have hpick : ∀ {σ : StrongDual ℝ A} (hσ : IsJBState σ),
        ∃ w ∈ S, (w - z).toDual σ < η := fun {σ} hσ ↦ by
      obtain ⟨w, hw, hwε⟩ := hstr hσ (show 0 < η by positivity)
      refine ⟨w, hw, ?_⟩
      have h1 : (w - z).toDual σ = ⟪bidualEta hσ (w - z), stateEta hσ 1⟫_ℝ :=
        (bidualEta_apply_one hσ (w - z)).symm
      rw [h1]
      calc
        ⟪bidualEta hσ (w - z), stateEta hσ 1⟫_ℝ
            ≤ |⟪bidualEta hσ (w - z), stateEta hσ 1⟫_ℝ| := le_abs_self _
        _ ≤ ‖bidualEta hσ (w - z)‖ * ‖stateEta hσ 1‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖bidualEta hσ (w - z)‖ * 1 :=
            mul_le_mul_of_nonneg_left ((norm_stateEta_le hσ 1).trans JBAlgebra.norm_one_le)
              (norm_nonneg _)
        _ = ‖bidualEta hσ (w - z)‖ := mul_one _
        _ < η := hwε
    obtain ⟨w₀, hw₀, h0⟩ := hpick hρ
    obtain ⟨w₁, hw₁, h1⟩ := hpick hσ₁
    obtain ⟨w₂, hw₂, h2⟩ := hpick hσ₂
    let w : Bidual A := (w₀ * w₁) * w₂
    have hwS : w ∈ S := by
      refine ⟨(hw₀.1.mul hw₁.1).mul hw₂.1, ?_⟩
      rw [← (hw₀.1.mul hw₁.1).2 w₂ e, hw₂.2, ← hw₀.1.2 w₁ e, hw₁.2, hw₀.2]
    have hle_w : ∀ {u : Bidual A}, u ∈ S → u * w = w → ∀ {σ : StrongDual ℝ A}, IsJBState σ →
        (w - z).toDual σ ≤ (u - z).toDual σ := fun {u} hu huw {σ} hσ ↦ by
      have hpos_uw : IsPos (u - w) := isPos_sub_of_mul_eq_self hu.1.1 hwS.1.1 huw
      have := (isPos_bidual_iff _).mp hpos_uw σ hσ
      rw [Bidual.toDual_sub, sub_apply] at this
      rw [Bidual.toDual_sub, Bidual.toDual_sub, sub_apply, sub_apply]; linarith
    have hw_eta : ∀ {σ : StrongDual ℝ A} (hσ : IsJBState σ), (w - z).toDual σ < η →
        ‖bidualEta hσ (w - z)‖ ≤ ε / K := fun {σ} hσ hlt ↦ by
      have hpos_wz : IsPos (w - z) := hlb w hwS
      have hle3 : IsPos ((3 : ℝ) • (1 : Bidual A) - (w - z)) := by
        rw [isPos_bidual_iff]
        intro τ hτ
        rw [Bidual.toDual_sub, Bidual.toDual_smul, Bidual.toDual_sub, sub_apply, smul_apply,
          smul_eq_mul, bidual_one_apply_state hτ, mul_one, sub_apply]
        have hw_le : w.toDual τ ≤ 1 := by
          calc
            w.toDual τ ≤ |w.toDual τ| := le_abs_self _
            _ = ‖w.toDual τ‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖w.toDual‖ * ‖τ‖ := w.toDual.le_opNorm τ
            _ ≤ 1 * 1 := mul_le_mul (hbdd w hwS) hτ.norm_le_one (norm_nonneg τ) zero_le_one
            _ = 1 := mul_one _
        have hz_nonneg : 0 ≤ z.toDual τ := (isPos_bidual_iff z).mp ⟨z, hz_idem.symm⟩ τ hτ
        linarith
      have hq := isPos_smul_sub_mul_self_of_le (by norm_num : (0 : ℝ) < 3) hpos_wz hle3
      have hqσ := (isPos_bidual_iff _).mp hq σ hσ
      rw [Bidual.toDual_sub, Bidual.toDual_smul, sub_apply, smul_apply, smul_eq_mul,
        bidual_mul_self_eq_sq, bidualSq_apply_state _ hσ] at hqσ
      have hsq : ‖bidualEta hσ (w - z)‖ ^ 2 ≤ (ε / K) ^ 2 := by
        have h3η : 3 * η = (ε / K) ^ 2 := by dsimp only [η]; ring
        linarith
      nlinarith [norm_nonneg (bidualEta hσ (w - z)), show 0 ≤ ε / K by positivity]
    have hw0_mul : w₀ * w = w := by
      dsimp only [w]; rw [hw₀.1.2 (w₀ * w₁) w₂, hw₀.1.2 w₀ w₁, hw₀.1.1]
    have hw1_mul : w₁ * w = w := by
      dsimp only [w]; rw [hw₁.1.2 (w₀ * w₁) w₂, mul_comm w₀ w₁, hw₁.1.2 w₁ w₀, hw₁.1.1,
        mul_comm w₁ w₀]
    have hw2_mul : w₂ * w = w := by
      dsimp only [w]; rw [mul_comm (w₀ * w₁) w₂, hw₂.1.2 w₂ (w₀ * w₁), hw₂.1.1, mul_comm w₂]
    have heta0 : ‖bidualEta hρ (w - z)‖ ≤ ε / K :=
      hw_eta hρ ((hle_w hw₀ hw0_mul hρ).trans_lt h0)
    have heta1 : ‖bidualEta hσ₁ (w - z)‖ ≤ ε / K :=
      hw_eta hσ₁ ((hle_w hw₁ hw1_mul hσ₁).trans_lt h1)
    have heta2 : ‖bidualEta hσ₂ (w - z)‖ ≤ ε / K :=
      hw_eta hσ₂ ((hle_w hw₂ hw2_mul hσ₂).trans_lt h2)
    have hdiff : (z * (φ * ψ)).toDual ρ - ((z * φ) * ψ).toDual ρ =
        -((w - z) * (φ * ψ)).toDual ρ + ((w - z) * φ).toDual ω := by
      have hcent_w : (w * (φ * ψ)).toDual ρ = ((w * φ) * ψ).toDual ρ := by rw [hwS.1.2]
      have hL : ((w - z) * (φ * ψ)).toDual ρ = (w * (φ * ψ)).toDual ρ - (z * (φ * ψ)).toDual ρ := by
        rw [sub_mul, Bidual.toDual_sub, sub_apply]
      have hR : ((w - z) * φ).toDual ω = ((w * φ) * ψ).toDual ρ - ((z * φ) * ψ).toDual ρ := by
        rw [sub_mul, Bidual.toDual_sub, sub_apply, ← hω (w * φ), ← hω (z * φ),
          mul_comm ψ, mul_comm ψ]
      linarith
    rw [hdiff]
    have ht1 : |((w - z) * (φ * ψ)).toDual ρ| ≤ ‖φ * ψ‖ * (ε / K) := by
      rw [bidual_mul_apply_state (w - z) (φ * ψ) hρ]
      calc
        |⟪bidualEta hρ (w - z), bidualEta hρ (φ * ψ)⟫_ℝ|
            ≤ ‖bidualEta hρ (w - z)‖ * ‖bidualEta hρ (φ * ψ)‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε / K) * ‖φ * ψ‖ :=
            mul_le_mul heta0 (norm_bidualEta_le hρ _) (norm_nonneg _) (by positivity)
        _ = ‖φ * ψ‖ * (ε / K) := mul_comm _ _
    have ht2 : |((w - z) * φ).toDual ω| ≤ (c₁ + c₂) * ‖φ‖ * (ε / K) := by
      rw [hω_eq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hs1 : |((w - z) * φ).toDual σ₁| ≤ ‖φ‖ * (ε / K) := by
        rw [bidual_mul_apply_state (w - z) φ hσ₁]
        calc
          |⟪bidualEta hσ₁ (w - z), bidualEta hσ₁ φ⟫_ℝ|
              ≤ ‖bidualEta hσ₁ (w - z)‖ * ‖bidualEta hσ₁ φ‖ := abs_real_inner_le_norm _ _
          _ ≤ (ε / K) * ‖φ‖ :=
              mul_le_mul heta1 (norm_bidualEta_le hσ₁ φ) (norm_nonneg _) (by positivity)
          _ = ‖φ‖ * (ε / K) := mul_comm _ _
      have hs2 : |((w - z) * φ).toDual σ₂| ≤ ‖φ‖ * (ε / K) := by
        rw [bidual_mul_apply_state (w - z) φ hσ₂]
        calc
          |⟪bidualEta hσ₂ (w - z), bidualEta hσ₂ φ⟫_ℝ|
              ≤ ‖bidualEta hσ₂ (w - z)‖ * ‖bidualEta hσ₂ φ‖ := abs_real_inner_le_norm _ _
          _ ≤ (ε / K) * ‖φ‖ :=
              mul_le_mul heta2 (norm_bidualEta_le hσ₂ φ) (norm_nonneg _) (by positivity)
          _ = ‖φ‖ * (ε / K) := mul_comm _ _
      calc
        |c₁ * ((w - z) * φ).toDual σ₁ - c₂ * ((w - z) * φ).toDual σ₂|
            ≤ |c₁ * ((w - z) * φ).toDual σ₁| + |c₂ * ((w - z) * φ).toDual σ₂| := abs_sub _ _
        _ = c₁ * |((w - z) * φ).toDual σ₁| + c₂ * |((w - z) * φ).toDual σ₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
        _ ≤ c₁ * (‖φ‖ * (ε / K)) + c₂ * (‖φ‖ * (ε / K)) := by gcongr
        _ = (c₁ + c₂) * ‖φ‖ * (ε / K) := by ring
    calc
      |-((w - z) * (φ * ψ)).toDual ρ + ((w - z) * φ).toDual ω|
          ≤ |-((w - z) * (φ * ψ)).toDual ρ| + |((w - z) * φ).toDual ω| := abs_add_le _ _
      _ = |((w - z) * (φ * ψ)).toDual ρ| + |((w - z) * φ).toDual ω| := by rw [abs_neg]
      _ ≤ ‖φ * ψ‖ * (ε / K) + (c₁ + c₂) * ‖φ‖ * (ε / K) := add_le_add ht1 ht2
      _ ≤ K * (ε / K) := by dsimp only [K]; nlinarith [show 0 ≤ ε / K by positivity]
      _ = ε := mul_div_cancel₀ _ hK.ne'
  exact ⟨z, ⟨hz_idem, hz_cent⟩, hze, fun w hw hwe ↦ hlb w ⟨hw, hwe⟩⟩

end CentralCoverAndFactor

/-- Compression `z • Bidual A = {φ : Bidual A // z * φ = φ}` of `Bidual A` by a central
projection `z`. -/
structure FactorCompress.{u} (A : Type u) [JBAlgebra A] (z : Bidual A) (_hz : IsCentralProj z) :
    Type u where
  /-- Underlying element of `Bidual A`. -/
  val : Bidual A
  /-- Invariance under multiplication by the central projection `z`. -/
  mul_val : z * val = val

namespace FactorCompress

section FactorCompressAlgebra

variable {A : Type*} [JBAlgebra A] {z : Bidual A} {hz : IsCentralProj z}

@[ext]
theorem ext {x y : FactorCompress A z hz} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

instance instOne : One (FactorCompress A z hz) := ⟨⟨z, hz.1⟩⟩

instance instMul : Mul (FactorCompress A z hz) :=
  ⟨fun x y ↦ ⟨x.val * y.val, by rw [hz.2, x.mul_val]⟩⟩

instance instNormedAddCommGroup : NormedAddCommGroup (FactorCompress A z hz) where
  zero := ⟨0, mul_zero z⟩
  add x y := ⟨x.val + y.val, by rw [mul_add, x.mul_val, y.mul_val]⟩
  neg x := ⟨-x.val, by rw [mul_neg, x.mul_val]⟩
  sub x y := ⟨x.val - y.val, by rw [mul_sub, x.mul_val, y.mul_val]⟩
  nsmul n x := ⟨n • x.val, by rw [← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm, x.mul_val]⟩
  zsmul n x := ⟨n • x.val, by rw [← Int.cast_smul_eq_zsmul ℝ, mul_smul_comm, x.mul_val]⟩
  add_assoc x y w := ext (add_assoc x.val y.val w.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (by
    change ((n.succ : ℤ) • x.val) = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n • x.val) = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel x := ext (neg_add_cancel x.val)
  add_comm x y := ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)
  norm x := ‖x.val‖
  dist x y := dist x.val y.val
  edist x y := edist x.val y.val
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y w := dist_triangle x.val y.val w.val
  edist_dist x y := edist_dist x.val y.val
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.val y.val = ‖-x.val + y.val‖
    rw [dist_eq_norm, norm_sub_rev, sub_eq_add_neg, add_comm]

instance instNormedSpace : NormedSpace ℝ (FactorCompress A z hz) where
  smul r x := ⟨r • x.val, by rw [mul_smul_comm, x.mul_val]⟩
  one_smul x := ext (one_smul ℝ x.val)
  mul_smul r s x := ext (mul_smul r s x.val)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.val y.val)
  add_smul r s x := ext (add_smul r s x.val)
  zero_smul x := ext (zero_smul ℝ x.val)
  norm_smul_le r x := norm_smul_le r x.val

@[simp] theorem val_zero : (0 : FactorCompress A z hz).val = 0 := rfl

@[simp] theorem val_one : (1 : FactorCompress A z hz).val = z := rfl

@[simp] theorem val_add (x y : FactorCompress A z hz) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : FactorCompress A z hz) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : FactorCompress A z hz) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_smul (r : ℝ) (x : FactorCompress A z hz) : (r • x).val = r • x.val := rfl

@[simp] theorem val_mul (x y : FactorCompress A z hz) : (x * y).val = x.val * y.val := rfl

theorem norm_def (x : FactorCompress A z hz) : ‖x‖ = ‖x.val‖ := rfl

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → FactorCompress A z hz) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]

instance instCompleteSpace : CompleteSpace (FactorCompress A z hz) := by
  have hcl : IsClosed {φ : Bidual A | z * φ = φ} :=
    isClosed_eq (continuous_const.mul continuous_id) continuous_id
  have hisom : Isometry (FactorCompress.val : FactorCompress A z hz → Bidual A) :=
    AddMonoidHomClass.isometry_of_norm
      ({ toFun := FactorCompress.val
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } : FactorCompress A z hz →+ Bidual A)
      (fun _ ↦ rfl)
  have hrange : Set.range (FactorCompress.val : FactorCompress A z hz → Bidual A) =
      {φ : Bidual A | z * φ = φ} := by
    ext φ
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.mul_val, fun h ↦ ⟨⟨φ, h⟩, rfl⟩⟩
  exact (completeSpace_iff_isComplete_range hisom.isUniformInducing).mpr
    (hrange.symm ▸ hcl.isComplete)

instance instNonAssocCommRing : NonAssocCommRing (FactorCompress A z hz) where
  mul_comm x y := ext (mul_comm x.val y.val)
  one_mul x := ext x.mul_val
  mul_one x := ext (by rw [val_mul, val_one, mul_comm, x.mul_val])
  left_distrib x y w := ext (left_distrib x.val y.val w.val)
  right_distrib x y w := ext (right_distrib x.val y.val w.val)
  zero_mul x := ext (zero_mul x.val)
  mul_zero x := ext (mul_zero x.val)

instance instSMulCommClass : SMulCommClass ℝ (FactorCompress A z hz) (FactorCompress A z hz) where
  smul_comm r x y := ext (mul_smul_comm r x.val y.val).symm

instance instIsScalarTower : IsScalarTower ℝ (FactorCompress A z hz) (FactorCompress A z hz) where
  smul_assoc r x y := ext (smul_mul_assoc r x.val y.val)

instance instIsCommJordan : IsCommJordan (FactorCompress A z hz) where
  lmul_comm_rmul_rmul x y := ext (IsCommJordan.lmul_comm_rmul_rmul x.val y.val)

instance instJordanBanachAlgebra : JordanBanachAlgebra ℝ (FactorCompress A z hz) where
  lmul_comm_rmul_rmul := instIsCommJordan.lmul_comm_rmul_rmul
  norm_mul_le x y := by
    rw [norm_def, norm_def, norm_def, val_mul]
    exact JordanBanachAlgebra.norm_mul_le (𝕜 := ℝ) x.val y.val

instance instJBAlgebra : JBAlgebra (FactorCompress A z hz) where
  norm_mul_self x := by
    rw [norm_def, norm_def, val_mul]
    exact JBAlgebra.norm_mul_self x.val
  norm_mul_self_le_add x y := by
    rw [norm_def, norm_def, val_add, val_mul, val_mul]
    exact JBAlgebra.norm_mul_self_le_add x.val y.val

theorem val_quadOp (x y : FactorCompress A z hz) :
    (CommJordan.quadOp ℝ x y).val = CommJordan.quadOp ℝ x.val y.val := by
  rw [CommJordan.quadOp_apply, CommJordan.quadOp_apply]; rfl

theorem isPos_iff (x : FactorCompress A z hz) : IsPos x ↔ IsPos x.val := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.val, by rw [← val_mul]; exact congrArg FactorCompress.val hy⟩,
    fun ⟨φ, hφ⟩ ↦ ?_⟩
  refine ⟨⟨z * φ, by rw [hz.2, hz.1]⟩, ext ?_⟩
  rw [val_mul]
  change x.val = (z * φ) * (z * φ)
  have h1 : (z * φ) * (z * φ) = z * (φ * (z * φ)) := (hz.2 φ (z * φ)).symm
  have h2 : φ * (z * φ) = z * (φ * φ) := by
    rw [mul_comm φ (z * φ), ← hz.2 φ φ]
  rw [h1, h2, hz.2 z (φ * φ), hz.1, ← hφ, x.mul_val]

end FactorCompressAlgebra

/-- Canonical unital Jordan homomorphism `A →ⱼ[ℝ] FactorCompress A z hz`, `a ↦ z * ofElem a`. -/
@[expose] def factorHom (A : Type*) [JBAlgebra A] {z : Bidual A} (hz : IsCentralProj z) :
    A →ⱼ[ℝ] FactorCompress A z hz where
  toFun a := ⟨z * toBidual A a, by rw [hz.2, hz.1]⟩
  map_zero' := ext (by rw [val_zero]; change z * toBidual A 0 = 0; rw [map_zero, mul_zero])
  map_one' := ext (by rw [val_one]; change z * toBidual A 1 = z; rw [map_one, mul_one])
  map_add' a b := ext (by
    rw [val_add]
    change z * toBidual A (a + b) = z * toBidual A a + z * toBidual A b
    rw [map_add, mul_add])
  map_mul' a b := ext (by
    rw [val_mul]
    change z * toBidual A (a * b) = (z * toBidual A a) * (z * toBidual A b)
    have h1 : (z * toBidual A a) * (z * toBidual A b) =
        z * (toBidual A a * (z * toBidual A b)) :=
      (hz.2 (toBidual A a) (z * toBidual A b)).symm
    have h2 : toBidual A a * (z * toBidual A b) = z * (toBidual A a * toBidual A b) := by
      rw [mul_comm (toBidual A a), ← hz.2 (toBidual A b) (toBidual A a), mul_comm (toBidual A b)]
    rw [map_mul, h1, h2, hz.2 z (toBidual A a * toBidual A b), hz.1])
  map_smul' r a := ext (by
    rw [val_smul]
    change z * toBidual A (r • a) = r • (z * toBidual A a)
    rw [map_smul, mul_smul_comm])

section FactorCompressTheorems

variable {A : Type*} [JBAlgebra A] {z : Bidual A} {hz : IsCentralProj z}

@[simp]
theorem factorHom_val (a : A) : (factorHom A hz a).val = z * toBidual A a := rfl

/-- Monotone completeness inside `FactorCompress A z hz` for bounded upward-directed sets of
projections, transferring idempotency and orthogonal annihilation to the supremum. -/
theorem exists_monotone_sup_proj {S : Set (FactorCompress A z hz)} (hne : S.Nonempty)
    (hdir : DirectedOn (fun x y : FactorCompress A z hz ↦ IsPos (y - x)) S)
    (hproj : ∀ p ∈ S, p * p = p) :
    ∃ s : FactorCompress A z hz,
      s * s = s ∧
      (∀ p ∈ S, IsPos (s - p)) ∧
      (∀ u : FactorCompress A z hz, (∀ p ∈ S, IsPos (u - p)) → IsPos (u - s)) ∧
      (∀ x : FactorCompress A z hz, (∀ p ∈ S, p * x = 0) → s * x = 0) := by
  let S' : Set (Bidual A) := FactorCompress.val '' S
  have hne' : S'.Nonempty := hne.image _
  have hdir' : DirectedOn (fun x y : Bidual A ↦ IsPos (y - x)) S' := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, hp1, hq1⟩ := hdir p hp q hq
    exact ⟨r.val, ⟨r, hr, rfl⟩, (isPos_iff _).mp hp1, (isPos_iff _).mp hq1⟩
  have hbdd' : ∀ x ∈ S', ‖x‖ ≤ 1 := by
    rintro _ ⟨p, hp, rfl⟩
    have hsq := JBAlgebra.norm_mul_self p.val
    have hp1 : p.val * p.val = p.val := congrArg FactorCompress.val (hproj p hp)
    rw [hp1] at hsq
    nlinarith [norm_nonneg p.val]
  obtain ⟨s₀, hub, hlub, _, _, hstr⟩ := exists_monotone_sup hne' hdir' hbdd'
  have hs_idem : s₀ * s₀ = s₀ :=
    mul_self_eq_self_of_strong_approx hstr (by
      rintro _ ⟨p, hp, rfl⟩; exact congrArg FactorCompress.val (hproj p hp))
  have hzs : z * s₀ = s₀ := by
    have h0 : s₀ * (z - 1) = 0 := by
      refine mul_eq_zero_of_strong_approx hstr ?_
      rintro _ ⟨p, _, rfl⟩
      rw [mul_sub, mul_one, mul_comm p.val z, p.mul_val, sub_self]
    rw [mul_sub, mul_one, mul_comm s₀ z, sub_eq_zero] at h0
    exact h0
  let s : FactorCompress A z hz := ⟨s₀, hzs⟩
  refine ⟨s, ext hs_idem, fun p hp ↦ (isPos_iff _).mpr (hub p.val ⟨p, hp, rfl⟩),
    fun u hu ↦ (isPos_iff _).mpr (hlub u.val (by
      rintro _ ⟨p, hp, rfl⟩; exact (isPos_iff _).mp (hu p hp))),
    fun x hx ↦ ext (mul_eq_zero_of_strong_approx hstr (by
      rintro _ ⟨p, hp, rfl⟩; exact congrArg FactorCompress.val (hx p hp)))⟩

/-- **Factor property of `FactorCompress A z hz`**: when `e` is a minimal projection
(`quadOp ℝ e φ = (φ.toDual ω) • e`, `e.toDual ω = 1`) and `z` is its central cover, the only
central projections of `FactorCompress A z hz` are `0` and `1`. -/
theorem isFactor_of_centralCover {e : Bidual A} {ω : StrongDual ℝ A}
    (he_idem : e * e = e) (he_ω : e.toDual ω = 1)
    (he_min : ∀ φ : Bidual A, CommJordan.quadOp ℝ e φ = (φ.toDual ω) • e)
    (hze : z * e = e)
    (hz_min : ∀ w : Bidual A, IsCentralProj w → w * e = e → IsPos (w - z))
    {w : FactorCompress A z hz} (hw_idem : w * w = w)
    (hw_cent : ∀ x y : FactorCompress A z hz, w * (x * y) = (w * x) * y) :
    w = 0 ∨ w = 1 := by
  have hw_big : IsCentralProj w.val := by
    refine ⟨congrArg FactorCompress.val hw_idem, fun φ ψ ↦ ?_⟩
    let φ' : FactorCompress A z hz := ⟨z * φ, by rw [hz.2, hz.1]⟩
    let ψ' : FactorCompress A z hz := ⟨z * ψ, by rw [hz.2, hz.1]⟩
    have h1 := congrArg FactorCompress.val (hw_cent φ' ψ')
    change w.val * ((z * φ) * (z * ψ)) = (w.val * (z * φ)) * (z * ψ) at h1
    have hL : w.val * ((z * φ) * (z * ψ)) = w.val * (φ * ψ) := by
      have hmul : (z * φ) * (z * ψ) = z * (φ * ψ) := by
        rw [← hz.2 φ (z * ψ), mul_comm φ (z * ψ), ← hz.2 ψ φ, mul_comm ψ φ, hz.2, hz.1]
      rw [hmul, mul_comm w.val (z * (φ * ψ)), ← hz.2 (φ * ψ) w.val, mul_comm (φ * ψ), hz.2 w.val
          (φ * ψ),
        w.mul_val]
    have hR : (w.val * (z * φ)) * (z * ψ) = (w.val * φ) * ψ := by
      have h1' : w.val * (z * φ) = w.val * φ := by
        rw [mul_comm w.val (z * φ), ← hz.2 φ w.val, mul_comm φ w.val, hz.2 w.val φ, w.mul_val]
      rw [h1', mul_comm (w.val * φ) (z * ψ), ← hz.2 ψ (w.val * φ), mul_comm ψ (w.val * φ),
        hz.2 (w.val * φ) ψ, hz.2 w.val φ, w.mul_val]
    rw [← hL, ← hR]; exact h1
  have hwe_eq : w.val * e = (w.val.toDual ω) • e := by
    have h1 := he_min w.val
    have h2 : CommJordan.quadOp ℝ e w.val = w.val * e := by
      rw [CommJordan.quadOp_apply, he_idem, mul_comm e w.val]
      have h3 : e * (w.val * e) = w.val * e := by
        rw [mul_comm e (w.val * e), ← hw_big.2 e e, he_idem]
      rw [h3, two_smul]; abel
    rw [← h2]; exact h1
  have hsq_lam : (w.val.toDual ω) ^ 2 = w.val.toDual ω := by
    have h1 : (w.val * e) * (w.val * e) = w.val * e := by
      rw [← hw_big.2 e (w.val * e), mul_comm e (w.val * e), ← hw_big.2 e e, he_idem,
        hw_big.2 w.val e, hw_big.1]
    rw [hwe_eq, smul_mul_assoc, mul_smul_comm, smul_smul, he_idem] at h1
    have h2 := congrArg (fun x : Bidual A ↦ x.toDual ω) h1
    rw [Bidual.toDual_smul, Bidual.toDual_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      he_ω, mul_one, mul_one, ← sq] at h2
    exact h2
  have h01 : w.val.toDual ω = 0 ∨ w.val.toDual ω = 1 := by
    have : w.val.toDual ω * (w.val.toDual ω - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · left
    rw [h0, zero_smul] at hwe_eq
    have hzw_cent : IsCentralProj (z - w.val) := by
      refine ⟨?_, fun φ ψ ↦ ?_⟩
      · rw [sub_mul, mul_sub, mul_sub, hz.1, w.mul_val, mul_comm w.val z, w.mul_val, hw_big.1]; abel
      · rw [sub_mul, sub_mul, sub_mul, hz.2, hw_big.2]
    have hzwe : (z - w.val) * e = e := by rw [sub_mul, hze, hwe_eq, sub_zero]
    have hpos1 : IsPos ((z - w.val) - z) := hz_min (z - w.val) hzw_cent hzwe
    have hneg : IsPos (-w.val) := by simpa using hpos1
    have hpos2 : IsPos w.val := ⟨w.val, hw_big.1.symm⟩
    exact ext ((isPos_antisymm hpos2 hneg).trans val_zero.symm)
  · right
    rw [h1, one_smul] at hwe_eq
    have hpos1 : IsPos (w.val - z) := hz_min w.val hw_big hwe_eq
    have hpos2 : IsPos (z - w.val) := isPos_sub_of_mul_eq_self hz.1 hw_big.1 w.mul_val
    have heq : z - w.val = 0 := isPos_antisymm hpos2 (by simpa using hpos1)
    exact ext ((sub_eq_zero.mp heq).symm.trans val_one.symm)

private lemma bidual_toDual_sum {ι : Type*} (s : Finset ι) (f : ι → Bidual A)
    (ψ : StrongDual ℝ A) : (∑ i ∈ s, f i).toDual ψ = ∑ i ∈ s, (f i).toDual ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bidual.toDual_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Bidual.toDual_add, add_apply, ih]

/-- **Finite-dimensional collapse lemma**: any finite-dimensional subspace `S` of
`FactorCompress A z hz` containing `factorHom A hz a` for all `a : A` must be all of
`FactorCompress A z hz`. -/
theorem eq_top_of_finiteDimensional_of_range_le
    {S : Submodule ℝ (FactorCompress A z hz)} [FiniteDimensional ℝ S]
    (hS : ∀ a : A, factorHom A hz a ∈ S) (x : FactorCompress A z hz) : x ∈ S := by
  by_contra hxS
  let b := Module.finBasis ℝ S
  let d : ℕ := Module.finrank ℝ S
  let L : StrongDual ℝ A →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ (b i).val.val.toDual ψ)
        (x.val.toDual ψ))
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      map_smul' := fun r ψ ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }
  let eLast : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.snoc (fun _ : Fin d ↦ (0 : ℝ)) 1)
  have heLast_mem : eLast ∈ LinearMap.range L := by
    by_contra hnot
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := LinearMap.range L
    have hW_closed : IsClosed (W : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
      Submodule.isClosed_of_finiteDimensional W
    obtain ⟨f, u, hlt, hu⟩ :=
      geometric_hahn_banach_closed_point W.convex hW_closed hnot
    have hf_zero : ∀ w ∈ W, f w = 0 := by
      intro w hw
      by_contra hne
      have hgt : u < f (((|u| + 1) / f w) • w) := by
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
        linarith [le_abs_self u]
      have := hlt _ (W.smul_mem ((|u| + 1) / f w) hw)
      linarith
    have hfu : f eLast ≠ 0 := by
      have h0 : f 0 = 0 := map_zero f
      have h0lt : 0 < u := by simpa [h0] using hlt 0 W.zero_mem
      linarith
    let c : EuclideanSpace ℝ (Fin (d + 1)) := (InnerProductSpace.toDual ℝ _).symm f
    have hc_eq : ∀ v, f v = ⟪c, v⟫_ℝ := fun v ↦ by
      rw [← InnerProductSpace.toDual_symm_apply]
    have hc_last : c.ofLp (Fin.last d) ≠ 0 := by
      have h1 : f eLast = c.ofLp (Fin.last d) := by
        rw [hc_eq, PiLp.inner_apply, Fin.sum_univ_castSucc]
        simp [eLast, Fin.snoc_castSucc, Fin.snoc_last]
      rw [← h1]; exact hfu
    have hlin : ∑ i : Fin d, c.ofLp (Fin.castSucc i) • (b i).val.val +
        c.ofLp (Fin.last d) • x.val = 0 := by
      apply Bidual.ext
      ext ψ
      have hzero := hf_zero (L ψ) ⟨ψ, rfl⟩
      rw [hc_eq, PiLp.inner_apply, Fin.sum_univ_castSucc] at hzero
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial,
        Fin.snoc_castSucc, Fin.snoc_last] at hzero
      rw [Bidual.toDual_zero, zero_apply, Bidual.toDual_add, add_apply, Bidual.toDual_smul,
        smul_apply, smul_eq_mul]
      have hsum : (∑ i : Fin d, c.ofLp (Fin.castSucc i) • (b i).val.val).toDual ψ =
          ∑ i : Fin d, (b i).val.val.toDual ψ * c.ofLp (Fin.castSucc i) := by
        rw [bidual_toDual_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Bidual.toDual_smul, smul_apply, smul_eq_mul, mul_comm]
      rw [hsum, mul_comm (c.ofLp (Fin.last d))]
      exact hzero
    have hx_eq : x = (-(c.ofLp (Fin.last d))⁻¹) •
        ∑ i : Fin d, c.ofLp (Fin.castSucc i) • (b i).val := by
      apply ext
      have h1 : c.ofLp (Fin.last d) • x.val =
          -(∑ i : Fin d, c.ofLp (Fin.castSucc i) • (b i).val.val) :=
              eq_neg_of_add_eq_zero_right hlin
      have h2 := congrArg (fun φ : Bidual A ↦ (c.ofLp (Fin.last d))⁻¹ • φ) h1
      dsimp only at h2
      rw [smul_smul, inv_mul_cancel₀ hc_last, one_smul, smul_neg, ← neg_smul] at h2
      rw [FactorCompress.val_smul, FactorCompress.val_sum, h2]
      rfl
    refine hxS ?_
    rw [hx_eq]
    exact S.smul_mem _ (S.sum_mem fun i _ ↦ S.smul_mem _ (b i).property)
  obtain ⟨ψ, hψ⟩ := heLast_mem
  have hxψ : x.val.toDual ψ = 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v.ofLp (Fin.last d)) hψ
    simpa [L, eLast, Fin.snoc_last] using this
  have hSψ : ∀ s ∈ S, s.val.toDual ψ = 0 := by
    intro s hs
    have hb_zero : ∀ i : Fin d, (b i).val.val.toDual ψ = 0 := fun i ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v.ofLp (Fin.castSucc i)) hψ
      simpa [L, eLast, Fin.snoc_castSucc] using this
    have hs_rep := b.sum_repr ⟨s, hs⟩
    have hval : s.val = ∑ i : Fin d, (b.repr ⟨s, hs⟩ i) • (b i).val.val := by
      have h1 : (∑ i : Fin d, (b.repr ⟨s, hs⟩ i) • (b i).val) = s := by
        have hsub : (∑ i : Fin d, (b.repr ⟨s, hs⟩ i) • b i).val = s := congrArg Subtype.val hs_rep
        rw [Submodule.coe_sum] at hsub
        simpa using hsub
      exact (congrArg FactorCompress.val h1).symm.trans (by rw [FactorCompress.val_sum]; rfl)
    rw [hval, bidual_toDual_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Bidual.toDual_smul, smul_apply, smul_eq_mul, hb_zero i, mul_zero]
  obtain ⟨ω', hω'⟩ := exists_mul_dual_functional z ψ
  have hω'_zero : ω' = 0 := by
    ext a
    have h1 := hω' (toBidual A a)
    have h2 : (z * toBidual A a).toDual ψ = 0 := hSψ (factorHom A hz a) (hS a)
    rw [h2, toBidual_apply, Bidual.ofElem_apply] at h1
    exact h1.symm
  have hcontra : x.val.toDual ψ = 0 := by
    rw [← x.mul_val, hω' x.val, hω'_zero, map_zero]
  linarith

end FactorCompressTheorems

end FactorCompress

/-! ### 4. Separability of `adjoinTwo` and Mazur's 1933 Exposed State Theorem -/

section SeparabilityAndMazur

/-- Every two-generated closed JB-subalgebra `ClosedJordanSubalgebra.adjoinTwo ℝ a b` is
separable. -/
theorem separableSpace_adjoinTwo {A : Type*} [JBAlgebra A] (a b : A) :
    TopologicalSpace.SeparableSpace (ClosedJordanSubalgebra.adjoinTwo ℝ a b) := by
  let S := ClosedJordanSubalgebra.adjoinTwo ℝ a b
  let a' : S := ⟨a, ClosedJordanSubalgebra.left_mem_adjoinTwo ℝ a b⟩
  let b' : S := ⟨b, ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ a b⟩
  let W : ℕ → Set S := Nat.rec {1, a', b'} fun _ prev ↦
    prev ∪
      (fun p : S × S ↦ p.1 + p.2) '' (prev ×ˢ prev) ∪
      (fun p : S × S ↦ p.1 * p.2) '' (prev ×ˢ prev) ∪
      (fun p : ℚ × S ↦ (p.1 : ℝ) • p.2) '' (Set.univ ×ˢ prev)
  have hW_cnt : ∀ n : ℕ, (W n).Countable := by
    intro n
    induction n with
    | zero => exact ((Set.finite_singleton (1 : S)).union
        ((Set.finite_singleton a').union (Set.finite_singleton b'))).countable
    | succ n ih =>
      refine (((ih.union ((ih.prod ih).image _)).union ((ih.prod ih).image _)).union ?_)
      exact ((Set.countable_univ.prod ih).image _)
  let D : Set S := ⋃ n : ℕ, W n
  have hD_cnt : D.Countable := Set.countable_iUnion hW_cnt
  have hW_mono : ∀ {m n : ℕ}, m ≤ n → W m ⊆ W n := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans (fun x hx ↦ Or.inl (Or.inl (Or.inl hx)))
  have hD_add : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D := by
    rintro x ⟨_, ⟨m, rfl⟩, hx⟩ y ⟨_, ⟨n, rfl⟩, hy⟩
    refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr ⟨(x, y),
      ⟨hW_mono (le_max_left m n) hx, hW_mono (le_max_right m n) hy⟩, rfl⟩))⟩
  have hD_mul : ∀ x ∈ D, ∀ y ∈ D, x * y ∈ D := by
    rintro x ⟨_, ⟨m, rfl⟩, hx⟩ y ⟨_, ⟨n, rfl⟩, hy⟩
    refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inr ⟨(x, y),
      ⟨hW_mono (le_max_left m n) hx, hW_mono (le_max_right m n) hy⟩, rfl⟩)⟩
  have hD_qsmul : ∀ (q : ℚ) {x : S}, x ∈ D → (q : ℝ) • x ∈ D := by
    rintro q x ⟨_, ⟨m, rfl⟩, hx⟩
    exact Set.mem_iUnion.mpr ⟨m + 1, Or.inr ⟨(q, x), ⟨trivial, hx⟩, rfl⟩⟩
  have h1D : (1 : S) ∈ D := Set.mem_iUnion.mpr ⟨0, by simp [W]⟩
  have haD : a' ∈ D := Set.mem_iUnion.mpr ⟨0, by simp [W]⟩
  have hbD : b' ∈ D := Set.mem_iUnion.mpr ⟨0, by simp [W]⟩
  have hcl_add : ∀ x ∈ closure D, ∀ y ∈ closure D, x + y ∈ closure D := by
    intro x hx y hy
    have hmem : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    have hsub : (fun p : S × S ↦ p.1 + p.2) '' (D ×ˢ D) ⊆ D := by
      rintro _ ⟨p, hp, rfl⟩; exact hD_add p.1 hp.1 p.2 hp.2
    exact closure_mono hsub
      (image_closure_subset_closure_image continuous_add ⟨(x, y), hmem, rfl⟩)
  have hcl_mul : ∀ x ∈ closure D, ∀ y ∈ closure D, x * y ∈ closure D := by
    intro x hx y hy
    have hmem : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    have hsub : (fun p : S × S ↦ p.1 * p.2) '' (D ×ˢ D) ⊆ D := by
      rintro _ ⟨p, hp, rfl⟩; exact hD_mul p.1 hp.1 p.2 hp.2
    exact closure_mono hsub
      (image_closure_subset_closure_image continuous_mul ⟨(x, y), hmem, rfl⟩)
  have hcl_smul : ∀ (r : ℝ) {x : S}, x ∈ closure D → r • x ∈ closure D := by
    intro r x hx
    have hq_dense : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    have hr : r ∈ closure (Set.range ((↑) : ℚ → ℝ)) := hq_dense r
    have hmem : (r, x) ∈ closure ((Set.range ((↑) : ℚ → ℝ)) ×ˢ D) := by
      rw [closure_prod_eq]; exact ⟨hr, hx⟩
    have hsub : (fun p : ℝ × S ↦ p.1 • p.2) '' ((Set.range ((↑) : ℚ → ℝ)) ×ˢ D) ⊆ D := by
      rintro _ ⟨⟨t, y⟩, ⟨⟨q, rfl⟩, hy⟩, rfl⟩; exact hD_qsmul q hy
    exact closure_mono hsub
      (image_closure_subset_closure_image continuous_smul ⟨(r, x), hmem, rfl⟩)
  have hcl_univ : closure D = Set.univ := by
    let T_set : Set A := Subtype.val '' closure D
    have hT_closed : IsClosed T_set := by
      have hisom : Isometry (Subtype.val : S → A) :=
        _root_.CommJordan.ClosedJordanSubalgebra.isometry_subtypeHom S
      exact hisom.isClosedEmbedding.isClosedMap _ isClosed_closure
    let T_sub : Submodule ℝ A :=
      { carrier := T_set
        zero_mem' := ⟨0, by simpa using hcl_smul (0 : ℝ) (subset_closure h1D), rfl⟩
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, hcl_add x hx y hy, rfl⟩
        smul_mem' := by
          rintro r _ ⟨x, hx, rfl⟩
          exact ⟨r • x, hcl_smul r hx, rfl⟩ }
    let T : ClosedJordanSubalgebra ℝ A :=
      ⟨T_sub, ⟨1, subset_closure h1D, rfl⟩,
        by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x * y, hcl_mul x hx y hy, rfl⟩,
        hT_closed⟩
    have hle : S ≤ T := ClosedJordanSubalgebra.adjoin_le ℝ (by
      rintro z (rfl | rfl)
      · exact ⟨a', subset_closure haD, rfl⟩
      · exact ⟨b', subset_closure hbD, rfl⟩)
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨y, hy, hyx⟩ := hle x.property
    exact Subtype.ext hyx ▸ hy
  exact ⟨⟨D, hD_cnt, dense_iff_closure_eq.mpr hcl_univ⟩⟩

/-- Support functional of the state space: `stateSupport y = sup_{ρ ∈ K(A)} ρ y`. -/
def stateSupport {A : Type*} [JBAlgebra A] (y : A) : ℝ :=
  sSup ((fun ω : WeakDual ℝ A ↦ ω y) '' jbStateSpace A)

theorem exists_state_eq_stateSupport {A : Type*} [JBAlgebra A] [Nontrivial A] (y : A) :
    ∃ ω : StrongDual ℝ A, IsJBState ω ∧ ω y = stateSupport y := by
  have hne : (jbStateSpace A).Nonempty := jbStateSpace_nonempty A
  have hcont : Continuous (fun ω : WeakDual ℝ A ↦ ω y) :=
    WeakDual.continuous_eval continuous_id y
  obtain ⟨ω, hω, hmax⟩ := (isCompact_jbStateSpace A).exists_isMaxOn hne hcont.continuousOn
  refine ⟨WeakDual.toStrongDual ω, (mem_jbStateSpace_iff_isJBState ω).mp hω, ?_⟩
  apply le_antisymm
  · exact le_csSup ((isCompact_jbStateSpace A).image hcont).bddAbove ⟨ω, hω, rfl⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hmax hρ

theorem apply_le_stateSupport {A : Type*} [JBAlgebra A]
    {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) (y : A) : ρ y ≤ stateSupport y := by
  have hcont : Continuous (fun ω : WeakDual ℝ A ↦ ω y) :=
    WeakDual.continuous_eval continuous_id y
  exact le_csSup ((isCompact_jbStateSpace A).image hcont).bddAbove
    ⟨StrongDual.toWeakDual ρ, (mem_jbStateSpace_iff_isJBState _).mpr hρ, rfl⟩

theorem stateSupport_sublinear {A : Type*} [JBAlgebra A] [Nontrivial A] (x y : A) :
    stateSupport (x + y) ≤ stateSupport x + stateSupport y := by
  obtain ⟨ω, hω, hω_eq⟩ := exists_state_eq_stateSupport (x + y)
  rw [← hω_eq, map_add]
  exact add_le_add (apply_le_stateSupport hω x) (apply_le_stateSupport hω y)

theorem stateSupport_smul_nonneg {A : Type*} [JBAlgebra A] [Nontrivial A] {t : ℝ} (ht : 0 ≤ t)
    (x : A) : stateSupport (t • x) = t * stateSupport x := by
  apply le_antisymm
  · obtain ⟨ω, hω, hω_eq⟩ := exists_state_eq_stateSupport (t • x)
    rw [← hω_eq, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (apply_le_stateSupport hω x) ht
  · obtain ⟨ω, hω, hω_eq⟩ := exists_state_eq_stateSupport x
    rw [← hω_eq, ← smul_eq_mul, ← map_smul]
    exact apply_le_stateSupport hω (t • x)

theorem abs_stateSupport_sub_le {A : Type*} [JBAlgebra A] [Nontrivial A] (x y : A) :
    |stateSupport x - stateSupport y| ≤ ‖x - y‖ := by
  have h1 : stateSupport x - stateSupport y ≤ ‖x - y‖ := by
    obtain ⟨ω, hω, hω_eq⟩ := exists_state_eq_stateSupport x
    have h2 : ω y ≤ stateSupport y := apply_le_stateSupport hω y
    have h3 : ω (x - y) ≤ ‖x - y‖ := (le_abs_self _).trans (hω.abs_apply_le_norm (x - y))
    rw [map_sub] at h3
    linarith
  have h2 : stateSupport y - stateSupport x ≤ ‖x - y‖ := by
    obtain ⟨ω, hω, hω_eq⟩ := exists_state_eq_stateSupport y
    have h1' : ω x ≤ stateSupport x := apply_le_stateSupport hω x
    have h3 : ω (y - x) ≤ ‖y - x‖ := (le_abs_self _).trans (hω.abs_apply_le_norm (y - x))
    rw [map_sub, norm_sub_rev] at h3
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem continuous_stateSupport {A : Type*} [JBAlgebra A] [Nontrivial A] :
    Continuous (stateSupport : A → ℝ) :=
  continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {y} hy ↦ by
      rw [Real.dist_eq]
      exact (abs_stateSupport_sub_le y x).trans_lt (by rwa [← dist_eq_norm])⟩

/-- **Mazur's 1933 Gâteaux-differentiability theorem (elementary Baire-category proof)**:
in any separable unital JB-algebra `A`, every nonzero element `x` is separated by a JB state `ω`
that is uniquely exposed by some `0 ≤ u ≤ 1` in `A`. -/
theorem exists_exposed_state_ne_zero {A : Type*} [JBAlgebra A]
    [TopologicalSpace.SeparableSpace A] {x : A} (hx : x ≠ 0) :
    ∃ (ω : StrongDual ℝ A) (u : A),
      IsJBState ω ∧ IsPos u ∧ IsPos (1 - u) ∧ ω u = 0 ∧
      (∀ ρ : StrongDual ℝ A, IsJBState ρ → ρ u = 0 → ρ = ω) ∧ ω x ≠ 0 := by
  have hnt : Nontrivial A := ⟨⟨x, 0, hx⟩⟩
  let p : A → ℝ := stateSupport
  let U : A → ℕ → Set A := fun v m ↦
    {y : A | ∃ t : ℝ, 0 < t ∧ (p (y + t • v) + p (y - t • v) - 2 * p y) / t < 1 / (m + 1 : ℝ)}
  have hU_open : ∀ v : A, ∀ m : ℕ, IsOpen (U v m) := by
    intro v m
    have hset : U v m = ⋃ (t : {t : ℝ // 0 < t}),
        {y : A | (p (y + t.val • v) + p (y - t.val • v) - 2 * p y) / t.val < 1 / (m + 1 : ℝ)} := by
      ext y; simp [U]
    rw [hset]
    refine isOpen_iUnion fun t ↦ isOpen_lt ?_ continuous_const
    exact (((continuous_stateSupport.comp (continuous_id.add continuous_const)).add
      (continuous_stateSupport.comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul continuous_stateSupport)).div_const t.val
  have hU_dense : ∀ v : A, ∀ m : ℕ, Dense (U v m) := by
    intro v m
    rw [Metric.dense_iff]
    intro y₀ δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖v‖ * (m + 1 : ℝ) + 1)
    have hN_pos : 0 < (N : ℝ) := by nlinarith [norm_nonneg v]
    let h : ℝ := δ / (2 * ((N : ℝ) + 2) * (‖v‖ + 1))
    have hh : 0 < h := by positivity
    let g : ℕ → ℝ := fun k ↦ p (y₀ + ((k : ℝ) * h) • v)
    have htele : ∀ M : ℕ, ∑ k ∈ Finset.range M, (g (k + 2) + g k - 2 * g (k + 1)) =
        (g (M + 1) - g M) - (g 1 - g 0) := by
      intro M
      induction M with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]; ring
    have hstep_le : ∀ k : ℕ, |g (k + 1) - g k| ≤ h * ‖v‖ := fun k ↦ by
      dsimp only [g]
      refine (abs_stateSupport_sub_le _ _).trans ?_
      have hdiff : (y₀ + (((k + 1 : ℕ) : ℝ) * h) • v) - (y₀ + ((k : ℝ) * h) • v) = h • v := by
        push_cast; rw [add_mul, one_mul, add_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have hsum_le : ∑ k ∈ Finset.range N, (g (k + 2) + g k - 2 * g (k + 1)) / h <
        (N : ℝ) * (1 / (m + 1 : ℝ)) := by
      rw [← Finset.sum_div, htele N]
      have htop : (g (N + 1) - g N) - (g 1 - g 0) ≤ 2 * (h * ‖v‖) := by
        have h1 := (abs_le.mp (hstep_le N)).2
        have h2 := (abs_le.mp (hstep_le 0)).1
        linarith
      calc
        ((g (N + 1) - g N) - (g 1 - g 0)) / h ≤ (2 * (h * ‖v‖)) / h :=
          div_le_div_of_nonneg_right htop hh.le
        _ = 2 * ‖v‖ := by field_simp [hh.ne']
        _ < (N : ℝ) * (1 / (m + 1 : ℝ)) := by
          rw [mul_one_div, lt_div_iff₀ (by positivity)]
          linarith
    have hex : ∃ k ∈ Finset.range N,
        (g (k + 2) + g k - 2 * g (k + 1)) / h < 1 / (m + 1 : ℝ) := by
      by_contra! hall
      have hge : (N : ℝ) * (1 / (m + 1 : ℝ)) ≤
          ∑ k ∈ Finset.range N, (g (k + 2) + g k - 2 * g (k + 1)) / h := by
        calc
          (N : ℝ) * (1 / (m + 1 : ℝ)) = ∑ _k ∈ Finset.range N, (1 / (m + 1 : ℝ)) := by simp
          _ ≤ ∑ k ∈ Finset.range N, (g (k + 2) + g k - 2 * g (k + 1)) / h :=
            Finset.sum_le_sum hall
      linarith
    obtain ⟨k, hk, hlt⟩ := hex
    let y : A := y₀ + (((k + 1 : ℕ) : ℝ) * h) • v
    refine ⟨y, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - y₀ = (((k + 1 : ℕ) : ℝ) * h) • v := by dsimp only [y]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
        have : k < N := Finset.mem_range.mp hk
        exact_mod_cast Nat.succ_le_succ this.le
      calc
        ((k + 1 : ℕ) : ℝ) * h * ‖v‖ ≤ ((N : ℝ) + 1) * h * (‖v‖ + 1) := by
          gcongr; linarith
        _ = ((N : ℝ) + 1) * (δ / (2 * ((N : ℝ) + 2))) := by
          dsimp only [h]
          field_simp [show ‖v‖ + 1 ≠ 0 by positivity, show (N : ℝ) + 2 ≠ 0 by positivity]
        _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
    · refine ⟨h, hh, ?_⟩
      have hplus : y + h • v = y₀ + (((k + 2 : ℕ) : ℝ) * h) • v := by
        have hsc : ((k + 2 : ℕ) : ℝ) * h = ((k + 1 : ℕ) : ℝ) * h + h := by push_cast; ring
        dsimp only [y]; rw [hsc, add_smul, ← add_assoc]
      have hminus : y - h • v = y₀ + ((k : ℝ) * h) • v := by
        dsimp only [y]; push_cast; rw [add_mul, one_mul, add_smul]; abel
      rw [hplus, hminus]
      exact hlt
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq A
  let G : Set A := ⋂ (q : ℕ × ℕ), U (seq q.1) q.2
  have hG_dense : Dense G :=
    dense_iInter_of_isOpen (fun q ↦ hU_open (seq q.1) q.2) (fun q ↦ hU_dense (seq q.1) q.2)
  obtain ⟨ρ₀, σ₀, hρ₀, hσ₀, hρ₀_eq⟩ := exists_isJBState_signed_eq_norm x
  let s : A := if ρ₀ x = ‖x‖ then x else -x
  have hs_norm : ‖s‖ = ‖x‖ := by
    by_cases h : ρ₀ x = ‖x‖ <;> simp [s, h]
  have hs_p : p s = ‖x‖ := by
    apply le_antisymm
    · obtain ⟨ω, hω, hω_eq⟩ := exists_state_eq_stateSupport s
      dsimp only [p]
      rw [← hω_eq]
      exact ((le_abs_self _).trans (hω.abs_apply_le_norm s)).trans_eq hs_norm
    · have hρ₀s : ρ₀ s = ‖x‖ := by
        by_cases h : ρ₀ x = ‖x‖
        · simp [s, h]
        · have hneg : ρ₀ x = -‖x‖ := by
            rcases hσ₀ with rfl | rfl
            · exfalso; exact h (by linarith)
            · linarith
          simp only [s, h, ↓reduceIte]
          rw [map_neg, hneg, neg_neg]
      rw [← hρ₀s]
      exact apply_le_stateSupport hρ₀ s
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨y, hy_ball, hyG⟩ := Metric.dense_iff.mp hG_dense s (‖x‖ / 4) (by positivity)
  obtain ⟨ω, hω, hωy⟩ := exists_state_eq_stateSupport y
  have huniq_y : ∀ ρ : StrongDual ℝ A, IsJBState ρ → ρ y = p y → ρ = ω := by
    intro ρ hρ hρy
    have hdiff_seq : ∀ n : ℕ, ρ (seq n) = ω (seq n) := by
      intro n
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      rw [Real.dist_eq]
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      have hyU : y ∈ U (seq n) m := (Set.mem_iInter.mp hyG) (n, m)
      obtain ⟨t, ht, hlt⟩ := hyU
      have h1 : (ρ (seq n) - ω (seq n)) * t ≤ p (y + t • seq n) + p (y - t • seq n) - 2 * p y := by
        have ha : ρ (y + t • seq n) ≤ p (y + t • seq n) := apply_le_stateSupport hρ _
        have hb : ω (y - t • seq n) ≤ p (y - t • seq n) := apply_le_stateSupport hω _
        rw [map_add, map_smul, smul_eq_mul, hρy] at ha
        rw [map_sub, map_smul, smul_eq_mul, hωy] at hb
        linarith
      have h2 : (ω (seq n) - ρ (seq n)) * t ≤ p (y + t • seq n) + p (y - t • seq n) - 2 * p y := by
        have ha : ω (y + t • seq n) ≤ p (y + t • seq n) := apply_le_stateSupport hω _
        have hb : ρ (y - t • seq n) ≤ p (y - t • seq n) := apply_le_stateSupport hρ _
        rw [map_add, map_smul, smul_eq_mul, hωy] at ha
        rw [map_sub, map_smul, smul_eq_mul, hρy] at hb
        linarith
      have habs : |ρ (seq n) - ω (seq n)| < 1 / (m + 1 : ℝ) := by
        have hlt' : p (y + t • seq n) + p (y - t • seq n) - 2 * p y <
            (1 / (m + 1 : ℝ)) * t := (div_lt_iff₀ ht).mp hlt
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · have h2' : (ω (seq n) - ρ (seq n)) * t < (1 / (m + 1 : ℝ)) * t := h2.trans_lt hlt'
          have h2'' : ω (seq n) - ρ (seq n) < 1 / (m + 1 : ℝ) :=
            lt_of_mul_lt_mul_right h2' ht.le
          linarith
        · have h1' : (ρ (seq n) - ω (seq n)) * t < (1 / (m + 1 : ℝ)) * t := h1.trans_lt hlt'
          exact lt_of_mul_lt_mul_right h1' ht.le
      have hm_le : 1 / (m + 1 : ℝ) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have h1m : 1 < ε * (m : ℝ) := by
          have := (div_lt_iff₀ hε).mp hm
          linarith
        nlinarith
      exact habs.le.trans hm_le
    ext z
    have hcl : IsClosed {w : A | ρ w = ω w} := isClosed_eq ρ.continuous ω.continuous
    have hsub : Set.range seq ⊆ {w : A | ρ w = ω w} := by
      rintro _ ⟨n, rfl⟩; exact hdiff_seq n
    exact closure_minimal hsub hcl (hseq_dense z)
  let c : ℝ := 2 * ‖y‖ + 1
  have hc : 0 < c := by positivity
  let u : A := c⁻¹ • (p y • (1 : A) - y)
  have hu0 : IsPos u := by
    refine isPos_smul (inv_nonneg.mpr hc.le) ?_
    rw [isPos_iff_forall_extremePoints_nonneg]
    intro τ hτ
    have hτ_st : IsJBState (WeakDual.toStrongDual τ) :=
      (mem_jbStateSpace_iff_isJBState τ).mp hτ.1
    change 0 ≤ (WeakDual.toStrongDual τ) (p y • (1 : A) - y)
    rw [map_sub, map_smul, smul_eq_mul, hτ_st.map_one, mul_one]
    exact sub_nonneg.mpr (apply_le_stateSupport hτ_st y)
  have hu1 : IsPos (1 - u) := by
    have hnorm_u : ‖u‖ ≤ 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      have hpy : |p y| ≤ ‖y‖ := by
        dsimp only [p]; rw [← hωy]; exact hω.abs_apply_le_norm y
      have h1 : ‖p y • (1 : A) - y‖ ≤ 2 * ‖y‖ := by
        calc
          ‖p y • (1 : A) - y‖ ≤ ‖p y • (1 : A)‖ + ‖y‖ := norm_sub_le _ _
          _ = |p y| * ‖(1 : A)‖ + ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖y‖ * 1 + ‖y‖ := by gcongr; exact JBAlgebra.norm_one_le
          _ = 2 * ‖y‖ := by ring
      rw [inv_mul_le_iff₀ hc]
      dsimp only [c]; linarith
    have h := isPos_norm_smul_one_sub u
    have hrem : IsPos ((1 - ‖u‖) • (1 : A)) := isPos_smul (sub_nonneg.mpr hnorm_u) (isPos_one A)
    have hsum := isPos_add h hrem
    have heq : ‖u‖ • (1 : A) - u + (1 - ‖u‖) • (1 : A) = 1 - u := by rw [sub_smul, one_smul]; abel
    rwa [heq] at hsum
  have hωu : ω u = 0 := by
    dsimp only [u]
    rw [map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul, hω.map_one, mul_one, hωy,
      sub_self, mul_zero]
  have huniq_u : ∀ ρ : StrongDual ℝ A, IsJBState ρ → ρ u = 0 → ρ = ω := by
    intro ρ hρ hρu
    dsimp only [u] at hρu
    rw [map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul, hρ.map_one, mul_one] at hρu
    have hsub0 : p y - ρ y = 0 := (mul_eq_zero.mp hρu).resolve_left (inv_ne_zero hc.ne')
    exact huniq_y ρ hρ (sub_eq_zero.mp hsub0).symm
  have hωx : ω x ≠ 0 := by
    have hdist : ‖y - s‖ < ‖x‖ / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hy_ball
    have hpy_ge : p s - ‖y - s‖ ≤ p y := by
      have := (abs_le.mp (abs_stateSupport_sub_le y s)).1; linarith
    have hωs_pos : 0 < ω s := by
      have hdiff : ω (s - y) ≥ -‖y - s‖ := by
        have := (abs_le.mp (hω.abs_apply_le_norm (s - y))).1
        rw [norm_sub_rev] at this; linarith
      rw [map_sub, hωy] at hdiff
      linarith [hs_p]
    by_cases h : ρ₀ x = ‖x‖
    · simp only [s, h, ↓reduceIte] at hωs_pos; exact hωs_pos.ne'
    · simp only [s, h, ↓reduceIte, map_neg] at hωs_pos; linarith
  exact ⟨ω, u, hω, hu0, hu1, hωu, huniq_u, hωx⟩

/-- **Headline Type I JBW-factor separation theorem for two-generated JB-algebras**:
for any `x ≠ 0` in `J := ClosedJordanSubalgebra.adjoinTwo ℝ a b`, there exist a central projection
`z` of `Bidual J` and a minimal projection `e : FactorCompress J z hz` such that
`FactorCompress J z hz` is a Type I JBW-factor and `factorHom J hz x ≠ 0`. -/
theorem exists_typeI_factor_rep_ne_zero.{u} {A : Type u} [JBAlgebra A] (a b : A)
    {x : ClosedJordanSubalgebra.adjoinTwo ℝ a b} (hx : x ≠ 0) :
    ∃ (z : Bidual (ClosedJordanSubalgebra.adjoinTwo ℝ a b)) (hz : IsCentralProj z)
      (e : FactorCompress (ClosedJordanSubalgebra.adjoinTwo ℝ a b) z hz),
      e * e = e ∧ e ≠ 0 ∧
      (∀ y : FactorCompress (ClosedJordanSubalgebra.adjoinTwo ℝ a b) z hz,
        ∃ r : ℝ, CommJordan.quadOp ℝ e y = r • e) ∧
      (∀ w : FactorCompress (ClosedJordanSubalgebra.adjoinTwo ℝ a b) z hz,
        w * w = w →
        (∀ u v : FactorCompress (ClosedJordanSubalgebra.adjoinTwo ℝ a b) z hz,
          w * (u * v) = (w * u) * v) →
        w = 0 ∨ w = 1) ∧
      FactorCompress.factorHom (ClosedJordanSubalgebra.adjoinTwo ℝ a b) hz x ≠ 0 := by
  let J := ClosedJordanSubalgebra.adjoinTwo ℝ a b
  obtain ⟨ω, u, hω, hu0, hu1, hωu, huniq, hωx⟩ :=
    @exists_exposed_state_ne_zero J _ (separableSpace_adjoinTwo a b) x hx
  obtain ⟨e₀, he_idem, he_ω, he_min⟩ :=
    @exists_minimal_proj_of_exposed J _ ⟨⟨x, 0, hx⟩⟩ ω hω u hu0 hu1 hωu huniq
  obtain ⟨z, hz, hze, hz_min⟩ := exists_centralCover he_idem
  let e : FactorCompress J z hz := ⟨e₀, hze⟩
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun φ : FactorCompress J z hz ↦ φ.val.toDual ω) h0
    dsimp only [e] at h1
    rw [he_ω, FactorCompress.val_zero, Bidual.toDual_zero, zero_apply] at h1
    exact one_ne_zero h1
  have hπx_ne : FactorCompress.factorHom J hz x ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun y : FactorCompress J z hz ↦ CommJordan.quadOp ℝ e y) h0
    rw [map_zero] at h1
    have hval : (CommJordan.quadOp ℝ e (FactorCompress.factorHom J hz x)).val =
        (ω x) • e₀ := by
      rw [FactorCompress.val_quadOp, FactorCompress.factorHom_val]
      have hzr (u v : Bidual J) : u * (z * v) = z * (u * v) := by
        rw [mul_comm u (z * v), ← hz.2 v u, mul_comm v u]
      have hcomm : CommJordan.quadOp ℝ e₀ (z * toBidual J x) =
          z * CommJordan.quadOp ℝ e₀ (toBidual J x) := by
        rw [CommJordan.quadOp_apply, CommJordan.quadOp_apply, mul_sub, mul_smul_comm,
          hzr e₀ (toBidual J x), hzr e₀ (e₀ * toBidual J x), hzr (e₀ * e₀) (toBidual J x)]
      exact hcomm.trans (by
        rw [he_min (toBidual J x), toBidual_apply, Bidual.ofElem_apply, mul_smul_comm, hze])
    have hval0 : (CommJordan.quadOp ℝ e (FactorCompress.factorHom J hz x)).val = 0 :=
      congrArg FactorCompress.val h1
    rw [hval] at hval0
    have h2 := congrArg (fun φ : Bidual J ↦ φ.toDual ω) hval0
    rw [Bidual.toDual_smul, smul_apply, smul_eq_mul, he_ω, mul_one, Bidual.toDual_zero,
      zero_apply] at h2
    exact hωx h2
  refine ⟨z, hz, e, FactorCompress.ext he_idem, he_ne, fun y ↦ ⟨y.val.toDual ω, ?_⟩,
    fun w hw_idem hw_cent ↦
      FactorCompress.isFactor_of_centralCover he_idem he_ω he_min hze hz_min hw_idem hw_cent,
    hπx_ne⟩
  exact FactorCompress.ext (by
    rw [FactorCompress.val_quadOp, FactorCompress.val_smul]
    exact he_min y.val)

end SeparabilityAndMazur

end PaperLib.JBAlgebra.BidualExposedFactor

end
