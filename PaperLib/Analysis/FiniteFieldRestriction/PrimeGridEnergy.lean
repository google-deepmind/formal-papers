module

public import PaperLib.Analysis.FiniteFieldRestriction.Bilinear

import PaperLib.Analysis.FiniteFieldRestriction.PrimeGridIncidences
import PaperLib.Combinatorics.FiniteFieldIncidence.StevensDeZeeuw
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Prime-Field Planar Grid Energy and Intermediate-Regime Restriction Estimate

Unconditional (under standard Lean axioms) prime-field intermediate-regime bound on
$\|\widehat{g}\|_{L^2(P_3, d\sigma)}$ over prime fields `ZMod p` in which `-1` is not a square
($p \equiv 3 \pmod{4}$). By combining the dyadic grid intersection estimate from
`PrimeGridIncidences` with the Stevens--de Zeeuw rich-line bound and Vinh's point--line incidence
bound, we prove the log-free `99 / 41` planar rectangle estimate on `|A| ≤ p ^ (26 / 21)` and
deduce the analytic intermediate-regime estimate for `ffFourier e g`.

## Main declarations

* `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_prime_regime_two`: unconditional
  intermediate prime-field bound on `paraboloidLpNorm 2 (ffFourier e g)` over `ZMod p` when
  `-1` is not a square.
* `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_zmod3_prime_regime_two`: active `ZMod 3`
  witness instantiating `paraboloidLpNorm_two_ffFourier_le_prime_regime_two`.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Finset FiniteFieldIncidence Real

namespace FiniteFieldRestriction

private lemma ringChar_ne_two_zmod {p : ℕ} [Fact p.Prime] (hns : ¬ IsSquare (-1 : ZMod p)) :
    ringChar (ZMod p) ≠ 2 := by
  intro h2
  rw [ZMod.ringChar_zmod_n] at h2
  subst h2
  exact hns ⟨1, by linear_combination -(CharP.cast_eq_zero (ZMod 2) 2)⟩

private lemma rpow_mul_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← rpow_add hx, h]

private lemma rpow_le_of_le_rpow {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (hab : a * b = 1) (h : x ≤ y ^ a) : x ^ b ≤ y := by
  have h1 := rpow_le_rpow hx h hb
  rwa [← rpow_mul hy, hab, rpow_one] at h1

/-! ### 1. Rectangle Decomposition and Prime-Field `99 / 41` Bound -/

section RectangleDecomposition

private abbrev Quad (F : Type*) := (F × F) × (F × F) × (F × F) × (F × F)

private def rectRot {F : Type*} (q : Quad F) : Quad F := (q.2.1, q.2.2.1, q.2.2.2, q.1)

private lemma isRectangle_rectRot {F : Type*} [Ring F] (q : Quad F) :
    IsRectangle (rectRot q) ↔ IsRectangle q := by
  rcases q with ⟨x₀, x₁, x₂, x₃⟩; simp only [rectRot, isRectangle_iff]; tauto

private def nondegRects {F : Type*} [Ring F] [DecidableEq F] (A : Finset (F × F)) :
    Finset (Quad F) := (rectangleFinset A).filter fun q ↦ q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1

private lemma nondegRects_props {F : Type*} [Field F] [DecidableEq F] (hns : ¬ IsSquare (-1 : F))
    {A : Finset (F × F)} {q : Quad F} (hq : q ∈ nondegRects A) :
    q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A ∧ IsRectangle q ∧
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧ q.2.2.2 ≠ q.1 ∧
      q.2.2.2 = q.1 + q.2.2.1 - q.2.1 := by
  rcases mem_filter.mp hq with ⟨hrect, h01, h12⟩
  rcases mem_rectangleFinset_iff.mp hrect with ⟨h0, h1, h2, h3, hr⟩
  have hq3 := eq_add_sub_of_isRectangle hns hr h01 h12
  exact ⟨h0, h1, h2, h3, hr, h01, h12,
    fun h ↦ h01 (sub_eq_zero.mp (by rw [← sub_self q.2.2.1]; nth_rw 2 [h]; rw [hq3]; abel)).symm,
    fun h ↦ h12 (sub_eq_zero.mp (by rw [← sub_self q.2.2.2]; nth_rw 2 [h]; rw [hq3]; abel)).symm,
    hq3⟩

private lemma nondegRects_eq_of_three {F : Type*} [Field F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) {A : Finset (F × F)} {q r : Quad F}
    (hq : q ∈ nondegRects A) (hr : r ∈ nondegRects A)
    (h0 : q.1 = r.1) (h1 : q.2.1 = r.2.1) (h2 : q.2.2.1 = r.2.2.1) : q = r := by
  have hq3 := (nondegRects_props hns hq).2.2.2.2.2.2.2.2.2
  have hr3 := (nondegRects_props hns hr).2.2.2.2.2.2.2.2.2
  rcases q with ⟨q0, q1, q2, q3⟩; rcases r with ⟨r0, r1, r2, r3⟩
  simp only at h0 h1 h2 hq3 hr3; subst h0; subst h1; subst h2; rw [hq3, hr3]

private lemma rectRot_mem_nondegRects {F : Type*} [Field F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) {A : Finset (F × F)} {q : Quad F} (hq : q ∈ nondegRects A) :
    rectRot q ∈ nondegRects A := by
  rcases nondegRects_props hns hq with ⟨h0, h1, h2, h3, hr, _, h12, h23, _, _⟩
  exact mem_filter.mpr ⟨mem_rectangleFinset_iff.mpr
    ⟨h1, h2, h3, h0, (isRectangle_rectRot q).mpr hr⟩, h12, h23⟩

private lemma rectRot_injective {F : Type*} : Function.Injective (rectRot (F := F)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simp only [rectRot, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma lineThrough_side2_eq_perpLineAt {F : Type*} [Field F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) {A : Finset (F × F)} {q : Quad F} (hq : q ∈ nondegRects A) :
    lineThrough q.2.1 q.2.2.1 = perpLineAt q.1 q.2.1 := by
  rcases nondegRects_props hns hq with ⟨_, _, _, _, hr, h01, h12, _, _, _⟩
  exact (eq_lineThrough_of_mem h12 (self_mem_perpLineAt_mem q.1 q.2.1)
    ((mem_perpLineAt_mem_iff h01).mpr (by
      rw [show q.1 - q.2.1 = -(q.2.1 - q.1) by abel, dotProd2_neg_left, neg_eq_zero]
      exact hr.1))).symm

private def sideRich {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (x y : F × F) : ℕ := (A ∩ lineFinset (lineThrough x y)).card

private lemma card_corner_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (A : Finset (F × F)) (j₁ j₂ : ℕ) (θ : Direction F)
    (R : Finset (Quad F))
    (hR : ∀ q ∈ R, q ∈ nondegRects A ∧ dirOfDiff q.1 q.2.1 = θ ∧
      j₁ ≤ sideRich A q.1 q.2.1 ∧ sideRich A q.1 q.2.1 < 2 * j₁ ∧
      j₂ ≤ sideRich A q.2.1 q.2.2.1 ∧ sideRich A q.2.1 q.2.2.1 < 2 * j₂) :
    R.card ≤ 4 * (gridInter A (dyadicLines A j₁ θ) (dyadicLines A j₂ θ.perp)).card * j₁ * j₂ := by
  let G := gridInter A (dyadicLines A j₁ θ) (dyadicLines A j₂ θ.perp)
  let target : Finset (Σ _ : F × F, (F × F) × (F × F)) :=
    G.sigma fun x₁ ↦ (A ∩ lineFinset (lineAtDir x₁ θ)) ×ˢ (A ∩ lineFinset (lineAtDir x₁ θ.perp))
  have htarget : target.card ≤ 4 * G.card * j₁ * j₂ := by
    rw [card_sigma]
    refine (sum_le_sum (g := fun _ ↦ 2 * j₁ * (2 * j₂)) fun x₁ hx₁ ↦ ?_).trans_eq
      (by rw [sum_const, smul_eq_mul]; ring)
    rw [card_product]
    rcases (mem_gridInter_iff.mp hx₁).2 with ⟨⟨ℓ₁, hℓ₁, hm₁⟩, ⟨ℓ₂, hℓ₂, hm₂⟩⟩
    have e₁ : lineAtDir x₁ θ = ℓ₁ := by
      rw [← (mem_dyadicLines_iff.mp hℓ₁).1, ← eq_lineAtDir_of_mem hm₁]
    have e₂ : lineAtDir x₁ θ.perp = ℓ₂ := by
      rw [← (mem_dyadicLines_iff.mp hℓ₂).1, ← eq_lineAtDir_of_mem hm₂]
    exact Nat.mul_le_mul (e₁ ▸ (mem_dyadicLines_iff.mp hℓ₁).2.2.le)
      (e₂ ▸ (mem_dyadicLines_iff.mp hℓ₂).2.2.le)
  refine (card_le_card_of_injOn (fun q ↦ (⟨q.2.1, (q.1, q.2.2.1)⟩ :
      Σ _ : F × F, (F × F) × (F × F))) ?_ ?_).trans htarget
  · intro q hq
    rcases hR q hq with ⟨hnd, hθ, hj1l, hj1u, hj2l, hj2u⟩
    rcases nondegRects_props hns hnd with ⟨h0, h1, h2, _, _, h01, _, _, _, _⟩
    have hd2 : dirOfDiff q.2.1 q.2.2.1 = θ.perp := by
      rw [← direction_lineThrough, lineThrough_side2_eq_perpLineAt hns hnd,
        direction_perpLineAt h01, hθ]
    have e₁ : lineAtDir q.2.1 θ = lineThrough q.1 q.2.1 := by
      rw [← hθ, ← direction_lineThrough, ← eq_lineAtDir_of_mem (right_mem_lineThrough q.1 q.2.1)]
    have e₂ : lineAtDir q.2.1 θ.perp = lineThrough q.2.1 q.2.2.1 := by
      rw [← hd2, ← direction_lineThrough,
        ← eq_lineAtDir_of_mem (left_mem_lineThrough q.2.1 q.2.2.1)]
    exact mem_coe.mpr (mem_sigma.mpr ⟨mem_gridInter_iff.mpr ⟨h1,
      ⟨lineThrough q.1 q.2.1, mem_dyadicLines_iff.mpr ⟨by rw [direction_lineThrough, hθ],
        hj1l, hj1u⟩, right_mem_lineThrough _ _⟩,
      ⟨lineThrough q.2.1 q.2.2.1, mem_dyadicLines_iff.mpr ⟨by rw [direction_lineThrough, hd2],
        hj2l, hj2u⟩, left_mem_lineThrough _ _⟩⟩, mem_product.mpr
      ⟨mem_inter.mpr ⟨h0, mem_lineFinset_iff.mpr (e₁ ▸ left_mem_lineThrough _ _)⟩,
       mem_inter.mpr ⟨h2, mem_lineFinset_iff.mpr (e₂ ▸ right_mem_lineThrough _ _)⟩⟩⟩)
  · intro q hq r hr heq
    have hp : ((q.1, q.2.2.1) : (F × F) × (F × F)) = (r.1, r.2.2.1) :=
      eq_of_heq (Sigma.mk.inj heq).2
    exact nondegRects_eq_of_three hns (hR q hq).1 (hR r hr).1
      (Prod.mk.inj hp).1 (congrArg Sigma.fst heq) (Prod.mk.inj hp).2

private lemma card_highRich_side1_le {C_rich : ℝ} (hC_rich : 0 < C_rich)
    (hRich : ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (L : Finset (AffineLine (ZMod p))) (k : ℕ), 2 ≤ k →
      (∀ ℓ ∈ L, k ≤ (P ∩ lineFinset ℓ).card) →
      (L.card : ℝ) ≤ C_rich * ((P.card : ℝ) ^ (11 / 4 : ℝ) * (k : ℝ) ^ (-15 / 4 : ℝ) +
        (P.card : ℝ) * (k : ℝ) ^ (-1 : ℝ) +
        (P.card : ℝ) ^ (13 / 2 : ℝ) * (p : ℝ) ^ (-15 / 2 : ℝ)))
    {p : ℕ} [Fact p.Prime] (hns : ¬ IsSquare (-1 : ZMod p)) (A : Finset (ZMod p × ZMod p))
    (h16 : (16 : ℝ) ≤ (A.card : ℝ)) (hAp : (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ)) :
    (((nondegRects A).filter fun q ↦ (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ (sideRich A q.1 q.2.1 : ℝ)).card :
      ℝ) ≤ 20 * C_rich * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) * (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  set n : ℝ := (A.card : ℝ); set pr : ℝ := (p : ℝ)
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hp0 : 0 < pr := by dsimp only [pr]; exact_mod_cast (Fact.out : p.Prime).pos
  let S := (nondegRects A).filter fun q ↦ n ^ (1 / 2 : ℝ) ≤ (sideRich A q.1 q.2.1 : ℝ)
  let fib : ℕ → Finset (Quad (ZMod p)) := fun m ↦
    S.filter fun q ↦ 2 ^ m ≤ sideRich A q.1 q.2.1 ∧ sideRich A q.1 q.2.1 < 2 * 2 ^ m
  have hSsub : S ⊆ (Finset.range (Nat.log 2 A.card + 1)).biUnion fib := fun q hq ↦ by
    obtain ⟨hm, hl, hu⟩ := mem_dyadic_log
      (by exact_mod_cast lt_of_lt_of_le (rpow_pos_of_pos hn0 _) (mem_filter.mp hq).2)
      (card_le_card inter_subset_left)
    exact mem_biUnion.mpr ⟨_, hm, mem_filter.mpr ⟨hq, hl, hu⟩⟩
  have hfib_le : ∀ m ∈ Finset.range (Nat.log 2 A.card + 1),
      ((fib m).card : ℝ) ≤ 20 * C_rich * n ^ (41 / 17 : ℝ) := fun m _ ↦ by
    by_cases hempty : (fib m).card = 0
    · rw [hempty, Nat.cast_zero]; positivity
    obtain ⟨q₀, hq₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hempty)
    set k : ℕ := 2 ^ m; set kr : ℝ := (k : ℝ)
    have hkr_lo : n ^ (1 / 2 : ℝ) / 2 ≤ kr := by
      have h1 := (mem_filter.mp (mem_filter.mp hq₀).1).2
      have h2 : (sideRich A q₀.1 q₀.2.1 : ℝ) ≤ 2 * kr := by
        dsimp only [kr, k]; exact_mod_cast (mem_filter.mp hq₀).2.2.le
      linarith
    have hk_ge2 : 2 ≤ k := by
      have h4 : (4 : ℝ) ≤ n ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      exact_mod_cast (by linarith : (2 : ℝ) ≤ (k : ℝ))
    have hk0 : 0 < kr := by dsimp only [kr]; exact_mod_cast (by omega : 0 < k)
    let L_k := Finset.univ.filter fun ℓ : AffineLine (ZMod p) ↦
      k ≤ (A ∩ lineFinset ℓ).card ∧ (A ∩ lineFinset ℓ).card < 2 * k
    have hcard_fib : (fib m).card ≤ L_k.card * (2 * k * A.card) := by
      have htarget : (L_k.sigma fun ℓ ↦ (A ∩ lineFinset ℓ) ×ˢ A).card ≤
          L_k.card * (2 * k * A.card) := by
        rw [card_sigma, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun ℓ hℓ ↦ by
          rw [card_product]; exact Nat.mul_le_mul_right _ (mem_filter.mp hℓ).2.2.le
      refine (card_le_card_of_injOn (fun q ↦ (⟨lineThrough q.1 q.2.1, (q.1, q.2.2.1)⟩ :
          Σ _ : AffineLine (ZMod p), (ZMod p × ZMod p) × (ZMod p × ZMod p))) ?_ ?_).trans htarget
      · intro q hq
        rcases nondegRects_props hns (mem_filter.mp (mem_filter.mp hq).1).1 with
          ⟨h0, _, h2, _, _, _, _, _, _, _⟩
        have hb := (mem_filter.mp hq).2
        exact mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hb.1, hb.2⟩,
          mem_product.mpr ⟨mem_inter.mpr ⟨h0, mem_lineFinset_iff.mpr (left_mem_lineThrough _ _)⟩,
            h2⟩⟩)
      · intro q hq r hr heq
        have hqnd := (mem_filter.mp (mem_filter.mp hq).1).1
        have hrnd := (mem_filter.mp (mem_filter.mp hr).1).1
        rcases nondegRects_props hns hqnd with ⟨_, _, _, _, hqr, hq01, _, _, _, _⟩
        rcases nondegRects_props hns hrnd with ⟨_, _, _, _, hrr, hr01, _, _, _, _⟩
        have hp : ((q.1, q.2.2.1) : (ZMod p × ZMod p) × (ZMod p × ZMod p)) = (r.1, r.2.2.1) :=
          eq_of_heq (Sigma.mk.inj heq).2
        have h0eq : q.1 = r.1 := (Prod.mk.inj hp).1
        have h2eq : q.2.2.1 = r.2.2.1 := (Prod.mk.inj hp).2
        have hℓeq : lineThrough q.1 q.2.1 = lineThrough r.1 r.2.1 := congrArg Sigma.fst heq
        have hperp_eq : perpLineAt q.1 q.2.1 = perpLineAt r.1 r.2.1 := by
          rw [eq_lineAtDir_of_mem (mem_lineFinset_iff.mp (hqr.1.mem_perpLineAt hq01)),
            eq_lineAtDir_of_mem (mem_lineFinset_iff.mp (hrr.1.mem_perpLineAt hr01)),
            h2eq, direction_perpLineAt hq01, direction_perpLineAt hr01,
            ← direction_lineThrough, ← direction_lineThrough, hℓeq]
        exact nondegRects_eq_of_three hns hqnd hrnd h0eq
          (perpLineAt_injOn_of_not_isSquare_neg_one hns q.1 (Ne.symm hq01)
            (h0eq ▸ Ne.symm hr01) (h0eq ▸ hperp_eq)) h2eq
    have hL_bound := hRich p A L_k k hk_ge2 (fun ℓ hℓ ↦ (mem_filter.mp hℓ).2.1)
    have hkp : kr ≤ pr := by
      dsimp only [kr, pr]
      exact_mod_cast (mem_filter.mp hq₀).2.1.trans
        ((card_le_card inter_subset_right).trans_eq (by rw [card_lineFinset, ZMod.card]))
    have h1 : n ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) * (2 * kr * n) ≤ 16 * n ^ (41 / 17 : ℝ) := by
      have hk_neg : kr ^ (-11 / 4 : ℝ) ≤ 8 * n ^ (-11 / 8 : ℝ) := by
        have h1' := rpow_le_rpow_of_nonpos (by positivity) hkr_lo (by norm_num : (-11 / 4 : ℝ) ≤ 0)
        rw [div_rpow (by positivity) (by norm_num), ← rpow_mul hn0.le,
          show (1 / 2 : ℝ) * (-11 / 4 : ℝ) = -11 / 8 by norm_num,
          show (-11 / 4 : ℝ) = -(11 / 4 : ℝ) by norm_num, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul] at h1'
        have h2pow : (2 : ℝ) ^ (11 / 4 : ℝ) ≤ 8 :=
          (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (11 / 4 : ℝ) ≤ (3 : ℕ))).trans_eq (by rw [rpow_natCast]; norm_num)
        rw [show (-11 / 4 : ℝ) = -(11 / 4 : ℝ) by norm_num]
        exact h1'.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2pow (by positivity))
      exact ((by
          rw [show n ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) * (2 * kr * n) =
            2 * ((n ^ (11 / 4 : ℝ) * n ^ (1 : ℝ)) * (kr ^ (-15 / 4 : ℝ) * kr ^ (1 : ℝ))) by
            rw [rpow_one, rpow_one]; ring,
            rpow_mul_rpow_eq hn0 (by norm_num : (11 / 4 : ℝ) + 1 = 15 / 4),
            rpow_mul_rpow_eq hk0 (by norm_num : (-15 / 4 : ℝ) + 1 = -11 / 4)] :
          _ = 2 * (n ^ (15 / 4 : ℝ) * kr ^ (-11 / 4 : ℝ))).trans_le
        ((by gcongr : _ ≤ 2 * (n ^ (15 / 4 : ℝ) * (8 * n ^ (-11 / 8 : ℝ)))).trans_eq
          ((by ring : _ = 16 * (n ^ (15 / 4 : ℝ) * n ^ (-11 / 8 : ℝ))).trans (by
            rw [rpow_mul_rpow_eq hn0 (by norm_num : (15 / 4 : ℝ) + -11 / 8 = 19 / 8)])))).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
    have h2 : n * kr ^ (-1 : ℝ) * (2 * kr * n) ≤ 2 * n ^ (41 / 17 : ℝ) :=
      (by rw [show n * kr ^ (-1 : ℝ) * (2 * kr * n) = 2 * n ^ 2 * (kr ^ (-1 : ℝ) * kr) by ring,
        rpow_neg_one, inv_mul_cancel₀ hk0.ne', mul_one, rpow_two] : _ = 2 * n ^ (2 : ℝ)).trans_le
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
    have h3 : n ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) * (2 * kr * n) ≤ 2 * n ^ (41 / 17 : ℝ) := by
      have hp_lo := rpow_le_of_le_rpow hn0.le hp0.le (by norm_num)
        (by norm_num : (41 / 34 : ℝ) * (34 / 41 : ℝ) = 1) hAp
      have hp_neg : pr ^ (-13 / 2 : ℝ) ≤ n ^ (-221 / 41 : ℝ) := by
        have h := rpow_le_rpow_of_nonpos (by positivity) hp_lo (by norm_num : (-13 / 2 : ℝ) ≤ 0)
        rwa [← rpow_mul hn0.le, show (34 / 41 : ℝ) * (-13 / 2 : ℝ) = -221 / 41 by norm_num] at h
      exact (((by gcongr : _ ≤ n ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) * (2 * pr * n)).trans_eq
          ((by rw [rpow_one, rpow_one]; ring :
              _ = 2 * ((n ^ (13 / 2 : ℝ) * n ^ (1 : ℝ)) *
                (pr ^ (-15 / 2 : ℝ) * pr ^ (1 : ℝ)))).trans (by
            rw [rpow_mul_rpow_eq hn0 (by norm_num : (13 / 2 : ℝ) + 1 = 15 / 2),
              rpow_mul_rpow_eq hp0 (by norm_num : (-15 / 2 : ℝ) + 1 = -13 / 2)]))).trans
        ((by gcongr : _ ≤ 2 * (n ^ (15 / 2 : ℝ) * n ^ (-221 / 41 : ℝ))).trans_eq
          (by rw [rpow_mul_rpow_eq hn0 (by norm_num : (15 / 2 : ℝ) + -221 / 41 = 173 / 82)]))).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
    exact (by dsimp only [kr, n]; exact_mod_cast hcard_fib :
      ((fib m).card : ℝ) ≤ (L_k.card : ℝ) * (2 * kr * n)).trans
      ((mul_le_mul_of_nonneg_right hL_bound (by positivity)).trans (by nlinarith [hC_rich]))
  exact (by exact_mod_cast (card_le_card hSsub).trans card_biUnion_le :
      (S.card : ℝ) ≤ ∑ m ∈ Finset.range (Nat.log 2 A.card + 1), ((fib m).card : ℝ)).trans
    ((sum_le_sum hfib_le).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]; ring))

private lemma card_lowRich_side2_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (A : Finset (F × F)) (hA : 1 ≤ A.card) :
    (((nondegRects A).filter fun q ↦
        (sideRich A q.2.1 q.2.2.1 : ℝ) ≤ (A.card : ℝ) ^ (7 / 17 : ℝ)).card : ℝ) ≤
      (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  set n : ℝ := (A.card : ℝ)
  have hn0 : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < A.card)
  let base := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2 ∧
    ((A ∩ lineFinset (perpLineAt p.1 p.2)).card : ℝ) ≤ n ^ (7 / 17 : ℝ)
  have hcard_le : ((nondegRects A).filter fun q ↦
      (sideRich A q.2.1 q.2.2.1 : ℝ) ≤ n ^ (7 / 17 : ℝ)).card ≤
      (base.sigma fun p ↦ A ∩ lineFinset (perpLineAt p.1 p.2)).card := by
    refine card_le_card_of_injOn (fun q ↦ (⟨(q.1, q.2.1), q.2.2.1⟩ :
        Σ _ : (F × F) × (F × F), F × F)) ?_ ?_
    · intro q hq
      rcases mem_filter.mp hq with ⟨hnd, hlow⟩
      rcases nondegRects_props hns hnd with ⟨h0, h1, h2, _, hr, h01, _, _, _, _⟩
      exact mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h0, h1⟩, h01,
        by simpa [sideRich, lineThrough_side2_eq_perpLineAt hns hnd] using hlow⟩,
        mem_inter.mpr ⟨h2, hr.1.mem_perpLineAt h01⟩⟩)
    · intro q hq r hr heq
      have hp := congrArg Sigma.fst heq
      exact nondegRects_eq_of_three hns (mem_filter.mp hq).1 (mem_filter.mp hr).1
        (Prod.mk.inj hp).1 (Prod.mk.inj hp).2 (eq_of_heq (Sigma.mk.inj heq).2)
  refine (Nat.cast_le.mpr hcard_le).trans ?_
  rw [card_sigma, Nat.cast_sum]
  have hbase : (base.card : ℝ) ≤ n ^ 2 := by
    dsimp only [n]
    exact_mod_cast ((card_filter_le _ _).trans_eq (by rw [card_product, sq]) :
      base.card ≤ A.card ^ 2)
  exact ((sum_le_sum fun p hp ↦ (mem_filter.mp hp).2.2).trans_eq
      (by rw [sum_const, nsmul_eq_mul])).trans
    ((mul_le_mul_of_nonneg_right hbase (by positivity)).trans_eq
      (by rw [← rpow_natCast n 2, rpow_mul_rpow_eq hn0
        (by norm_num : ((2 : ℕ) : ℝ) + 7 / 17 = 41 / 17)]))

private lemma card_mediumRich_nondegRects_le {N₀ C_class : ℝ} (hN₀_ge : 1024 ≤ N₀)
    (hCcl_pos : 0 < C_class)
    (h_grid : ∀ (p : ℕ) [Fact p.Prime], ¬ IsSquare (-1 : ZMod p) →
      ∀ A : Finset (ZMod p × ZMod p),
        N₀ ≤ (A.card : ℝ) → (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ) →
          ∀ {a b : ℕ},
            (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (a : ℝ) →
            (a : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) →
            (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (b : ℝ) →
            (b : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) →
              (∑ θ : Direction (ZMod p),
                  ((gridInter A (dyadicLines A a θ)
                    (dyadicLines A b θ.perp)).card : ℝ)) * (a : ℝ) * (b : ℝ) ≤
                C_class * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) ^ 2 *
                  (A.card : ℝ) ^ (41 / 17 : ℝ))
    {p : ℕ} [Fact p.Prime] (hns : ¬ IsSquare (-1 : ZMod p))
    (A : Finset (ZMod p × ZMod p)) (hN₀ : N₀ ≤ (A.card : ℝ))
    (hAp : (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ)) :
    (((nondegRects A).filter fun q ↦
        (A.card : ℝ) ^ (7 / 17 : ℝ) < (sideRich A q.1 q.2.1 : ℝ) ∧
        (sideRich A q.1 q.2.1 : ℝ) < (A.card : ℝ) ^ (1 / 2 : ℝ) ∧
        (A.card : ℝ) ^ (7 / 17 : ℝ) < (sideRich A q.2.1 q.2.2.1 : ℝ) ∧
        (sideRich A q.2.1 q.2.2.1 : ℝ) < (A.card : ℝ) ^ (1 / 2 : ℝ)).card : ℝ) ≤
      4 * C_class * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) ^ 4 * (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  set n : ℝ := (A.card : ℝ)
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) (hN₀_ge.trans hN₀)
  let M := (nondegRects A).filter fun q ↦
    n ^ (7 / 17 : ℝ) < (sideRich A q.1 q.2.1 : ℝ) ∧ (sideRich A q.1 q.2.1 : ℝ) < n ^ (1 / 2 : ℝ) ∧
    n ^ (7 / 17 : ℝ) < (sideRich A q.2.1 q.2.2.1 : ℝ) ∧
      (sideRich A q.2.1 q.2.2.1 : ℝ) < n ^ (1 / 2 : ℝ)
  let idx := Finset.range (Nat.log 2 A.card + 1)
  let I2 := idx ×ˢ idx
  let fib2 : ℕ × ℕ → Finset (Quad (ZMod p)) := fun m ↦
    M.filter fun q ↦
      2 ^ m.1 ≤ sideRich A q.1 q.2.1 ∧ sideRich A q.1 q.2.1 < 2 * 2 ^ m.1 ∧
      2 ^ m.2 ≤ sideRich A q.2.1 q.2.2.1 ∧ sideRich A q.2.1 q.2.2.1 < 2 * 2 ^ m.2
  have hMsub : M ⊆ I2.biUnion fib2 := fun q hq ↦ by
    have hm := (mem_filter.mp hq).2
    obtain ⟨h1m, h1l, h1u⟩ := mem_dyadic_log
      (by exact_mod_cast lt_trans (rpow_pos_of_pos hn0 _) hm.1) (card_le_card inter_subset_left)
    obtain ⟨h2m, h2l, h2u⟩ := mem_dyadic_log
      (by exact_mod_cast lt_trans (rpow_pos_of_pos hn0 _) hm.2.2.1) (card_le_card inter_subset_left)
    exact mem_biUnion.mpr ⟨(_, _), mem_product.mpr ⟨h1m, h2m⟩,
      mem_filter.mpr ⟨hq, h1l, h1u, h2l, h2u⟩⟩
  have hfib2_le : ∀ m ∈ I2, ((fib2 m).card : ℝ) ≤
      4 * C_class * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) ^ 2 * n ^ (41 / 17 : ℝ) := fun m _ ↦ by
    by_cases hempty : (fib2 m).card = 0
    · rw [hempty, Nat.cast_zero]; positivity
    obtain ⟨q₀, hq₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hempty)
    set j₁ := 2 ^ m.1
    set j₂ := 2 ^ m.2
    have hjm : ∀ {j r : ℕ}, n ^ (7 / 17 : ℝ) < (r : ℝ) → (r : ℝ) < n ^ (1 / 2 : ℝ) →
        j ≤ r → r < 2 * j → n ^ (7 / 17 : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ n ^ (1 / 2 : ℝ) :=
      fun {j r} hlo hhi hjl hju ↦
        ⟨by have hjuR : (r : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hju.le
            linarith,
         by linarith [Nat.cast_le (α := ℝ).mpr hjl]⟩
    have hm0 := (mem_filter.mp (mem_filter.mp hq₀).1).2
    have hb0 := (mem_filter.mp hq₀).2
    obtain ⟨hj1_lo, hj1_hi⟩ := hjm hm0.1 hm0.2.1 hb0.1 hb0.2.1
    obtain ⟨hj2_lo, hj2_hi⟩ := hjm hm0.2.2.1 hm0.2.2.2 hb0.2.2.1 hb0.2.2.2
    have hcard_le : (fib2 m).card ≤ ∑ θ : Direction (ZMod p),
        4 * (gridInter A (dyadicLines A j₁ θ) (dyadicLines A j₂ θ.perp)).card * j₁ * j₂ := by
      rw [card_eq_sum_card_fiberwise (f := fun q ↦ dirOfDiff q.1 q.2.1)
        (t := Finset.univ) (fun _ _ ↦ mem_univ _)]
      refine sum_le_sum fun θ _ ↦ card_corner_bound hns A j₁ j₂ θ _ fun q hq ↦ ?_
      rcases mem_filter.mp hq with ⟨hqf, hθ⟩
      have hfb := (mem_filter.mp hqf).2
      exact ⟨(mem_filter.mp (mem_filter.mp hqf).1).1, hθ, hfb.1, hfb.2.1, hfb.2.2.1, hfb.2.2.2⟩
    have hR : ((fib2 m).card : ℝ) ≤ 4 * ((∑ θ : Direction (ZMod p),
        ((gridInter A (dyadicLines A j₁ θ) (dyadicLines A j₂ θ.perp)).card : ℝ)) *
          (j₁ : ℝ) * (j₂ : ℝ)) :=
      (by exact_mod_cast hcard_le : ((fib2 m).card : ℝ) ≤ ∑ θ : Direction (ZMod p),
        4 * ((gridInter A (dyadicLines A j₁ θ) (dyadicLines A j₂ θ.perp)).card : ℝ) *
          (j₁ : ℝ) * (j₂ : ℝ)).trans_eq (by simp only [← mul_sum, ← sum_mul]; ring)
    linarith [h_grid p hns A hN₀ hAp hj1_lo hj1_hi hj2_lo hj2_hi]
  exact (by exact_mod_cast (card_le_card hMsub).trans card_biUnion_le :
      (M.card : ℝ) ≤ ∑ m ∈ I2, ((fib2 m).card : ℝ)).trans
    ((sum_le_sum hfib2_le).trans_eq
      (by rw [sum_const, nsmul_eq_mul, card_product, card_range]; push_cast; ring))

private lemma natLog_add_one_le_rpow {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (1 / (δ * Real.log 2) + 1) * (n : ℝ) ^ δ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hlog_rpow : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
    rw [← Real.log_rpow hn0]; linarith [Real.log_le_sub_one_of_pos (rpow_pos_of_pos hn0 δ)]
  have hlogn : (Nat.log 2 n : ℝ) ≤ 1 / (δ * Real.log 2) * (n : ℝ) ^ δ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos hδ hlog2),
      show (Nat.log 2 n : ℝ) * (δ * Real.log 2) = δ * ((Nat.log 2 n : ℝ) * Real.log 2) by ring]
    exact (mul_le_mul_of_nonneg_left hlog_le hδ.le).trans hlog_rpow
  push_cast; linarith [Real.one_le_rpow hn1 hδ.le]

private lemma exists_const_rectangleCount_le_rpow_41_17_aux :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ IsSquare (-1 : ZMod p) →
        ∀ A : Finset (ZMod p × ZMod p),
          (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ) →
            (rectangleCount A : ℝ) ≤ C * (A.card : ℝ) ^ (99 / 41 : ℝ) := by
  let ε : ℝ := 2 / 697
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨N₀, C_class, hN₀_ge, hCcl_pos, h_grid⟩ := exists_const_dyadicGridInter_sum_le
  obtain ⟨C_rich, hC_rich, hRich⟩ := exists_const_card_richLines_le_stevensDeZeeuw
  let C_log : ℝ := (1 / ((ε / 4) * Real.log 2) + 1) ^ 4
  let C_big : ℝ := (4 + 40 * C_rich + 4 * C_class) * C_log
  refine ⟨max (N₀ ^ 4) C_big, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun p _ hns A hAp ↦ ?_⟩
  set n : ℝ := (A.card : ℝ)
  by_cases hA0 : A.card = 0
  · rw [card_eq_zero.mp hA0, rectangleCount_empty, Nat.cast_zero]; positivity
  have hA1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hA0
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast hA1
  have hn0 : 0 < n := by linarith
  by_cases hsmall : n < N₀
  · have htriv : (rectangleCount A : ℝ) ≤ n ^ 4 := by
      rw [rectangleCount_def]
      have hc := card_le_card (filter_subset IsRectangle (A ×ˢ A ×ˢ A ×ˢ A))
      simp only [card_product] at hc
      exact (by dsimp only [n]; exact_mod_cast hc : _ ≤ n * (n * (n * n))).trans_eq (by ring)
    exact htriv.trans ((pow_le_pow_left₀ hn0.le hsmall.le 4).trans
      ((le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn1 (by positivity))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
  push Not at hsmall
  have hrect_split : rectangleCount A ≤ 2 * A.card ^ 2 + (nondegRects A).card := by
    rw [rectangleCount_def, nondegRects, ← card_filter_add_card_filter_not (s := rectangleFinset A)
      (p := fun q ↦ q.1 = q.2.1 ∨ q.2.1 = q.2.2.1)]
    exact Nat.add_le_add (card_degenerate_rectangles_le hns A)
      (card_le_card fun q hq ↦ by simp only [mem_filter, not_or] at hq ⊢; exact hq)
  let H1 := (nondegRects A).filter fun q ↦ (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ (sideRich A q.1 q.2.1 : ℝ)
  let H2 := (nondegRects A).filter fun q ↦
    (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ (sideRich A q.2.1 q.2.2.1 : ℝ)
  let L1 := (nondegRects A).filter fun q ↦ (sideRich A q.1 q.2.1 : ℝ) ≤ (A.card : ℝ) ^ (7 / 17 : ℝ)
  let L2 := (nondegRects A).filter fun q ↦
    (sideRich A q.2.1 q.2.2.1 : ℝ) ≤ (A.card : ℝ) ^ (7 / 17 : ℝ)
  let M := (nondegRects A).filter fun q ↦
    (A.card : ℝ) ^ (7 / 17 : ℝ) < (sideRich A q.1 q.2.1 : ℝ) ∧
    (sideRich A q.1 q.2.1 : ℝ) < (A.card : ℝ) ^ (1 / 2 : ℝ) ∧
    (A.card : ℝ) ^ (7 / 17 : ℝ) < (sideRich A q.2.1 q.2.2.1 : ℝ) ∧
    (sideRich A q.2.1 q.2.2.1 : ℝ) < (A.card : ℝ) ^ (1 / 2 : ℝ)
  have hH2 : H2.card ≤ H1.card := card_le_card_of_injOn rectRot
    (fun _ hq ↦ mem_coe.mpr (mem_filter.mpr
      ⟨rectRot_mem_nondegRects hns (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩))
    (fun _ _ _ _ h ↦ rectRot_injective h)
  have hL1 : L1.card ≤ L2.card := card_le_card_of_injOn (rectRot ∘ rectRot ∘ rectRot)
    (fun _ hq ↦ mem_coe.mpr (mem_filter.mpr ⟨rectRot_mem_nondegRects hns
      (rectRot_mem_nondegRects hns (rectRot_mem_nondegRects hns (mem_filter.mp hq).1)),
      (mem_filter.mp hq).2⟩))
    (fun _ _ _ _ h ↦ rectRot_injective (rectRot_injective (rectRot_injective h)))
  have hcov : nondegRects A ⊆ (((H1 ∪ H2) ∪ L1) ∪ L2) ∪ M := fun q hq ↦ by
    simp only [mem_union, mem_filter, H1, H2, L1, L2, M]
    rcases le_or_gt ((A.card : ℝ) ^ (1 / 2 : ℝ)) (sideRich A q.1 q.2.1 : ℝ) with h1 | h1
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hq, h1⟩)))
    rcases le_or_gt ((A.card : ℝ) ^ (1 / 2 : ℝ)) (sideRich A q.2.1 q.2.2.1 : ℝ) with h2 | h2
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, h2⟩)))
    rcases le_or_gt (sideRich A q.1 q.2.1 : ℝ) ((A.card : ℝ) ^ (7 / 17 : ℝ)) with h3 | h3
    · exact Or.inl (Or.inl (Or.inr ⟨hq, h3⟩))
    rcases le_or_gt (sideRich A q.2.1 q.2.2.1 : ℝ) ((A.card : ℝ) ^ (7 / 17 : ℝ)) with h4 | h4
    · exact Or.inl (Or.inr ⟨hq, h4⟩)
    exact Or.inr ⟨hq, h3, h1, h4, h2⟩
  have hnd_card : (nondegRects A).card ≤ 2 * H1.card + 2 * L2.card + M.card := by
    have := (card_le_card hcov).trans (card_union_le _ _)
    have := card_union_le ((H1 ∪ H2) ∪ L1) L2
    have := card_union_le (H1 ∪ H2) L1
    have := card_union_le H1 H2
    omega
  set Lg : ℝ := ((Nat.log 2 A.card + 1 : ℕ) : ℝ)
  have hLg1 : 1 ≤ Lg := by dsimp only [Lg]; exact_mod_cast Nat.succ_pos _
  have hlog4 : Lg ^ 4 ≤ C_log * n ^ ε := by
    have h1 := pow_le_pow_left₀ (by linarith)
      (natLog_add_one_le_rpow (δ := ε / 4) (by linarith) hA1) 4
    rwa [mul_pow, ← rpow_natCast (n ^ (ε / 4 : ℝ)) 4, ← rpow_mul hn0.le,
      show (ε / 4 : ℝ) * (4 : ℕ) = ε by ring] at h1
  have htot : (rectangleCount A : ℝ) ≤
      (4 + 40 * C_rich + 4 * C_class) * Lg ^ 4 * n ^ (41 / 17 : ℝ) := by
    have hH1 : (H1.card : ℝ) ≤ 20 * C_rich * Lg * n ^ (41 / 17 : ℝ) :=
      card_highRich_side1_le hC_rich hRich hns A (by linarith) hAp
    have hL2 : (L2.card : ℝ) ≤ n ^ (41 / 17 : ℝ) := card_lowRich_side2_le hns A hA1
    have hM : (M.card : ℝ) ≤ 4 * C_class * Lg ^ 4 * n ^ (41 / 17 : ℝ) :=
      card_mediumRich_nondegRects_le hN₀_ge hCcl_pos h_grid hns A hsmall hAp
    have hsq : n ^ 2 ≤ n ^ (41 / 17 : ℝ) := by
      rw [← rpow_natCast n 2]; exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hcast : (rectangleCount A : ℝ) ≤
        2 * n ^ 2 + 2 * (H1.card : ℝ) + 2 * (L2.card : ℝ) + (M.card : ℝ) := by
      dsimp only [n]; exact_mod_cast (by omega :
        rectangleCount A ≤ 2 * A.card ^ 2 + 2 * H1.card + 2 * L2.card + M.card)
    have hnn : 0 ≤ n ^ (41 / 17 : ℝ) := rpow_nonneg hn0.le _
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hLg1 : 1 ≤ Lg ^ 4) hnn,
      mul_le_mul_of_nonneg_right ((pow_one Lg).symm.trans_le
        (pow_le_pow_right₀ hLg1 (by norm_num)) : Lg ≤ Lg ^ 4) hnn,
      mul_pos hC_rich (rpow_pos_of_pos hn0 (41 / 17))]
  have hexp : n ^ (41 / 17 + ε) = n ^ (99 / 41 : ℝ) := by
    norm_num [ε]
  exact ((htot.trans (by gcongr : _ ≤ (4 + 40 * C_rich + 4 * C_class) * (C_log * n ^ ε) *
      n ^ (41 / 17 : ℝ))).trans_eq (by
        dsimp only [C_big]; rw [← hexp, rpow_add hn0]; ring)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma exists_const_rectangleCount_le_rpow_99_41_aux :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ IsSquare (-1 : ZMod p) →
        ∀ A : Finset (ZMod p × ZMod p),
          (A.card : ℝ) ≤ (p : ℝ) ^ (26 / 21 : ℝ) →
            (rectangleCount A : ℝ) ≤ C * (A.card : ℝ) ^ (99 / 41 : ℝ) := by
  obtain ⟨C₁, _, h41⟩ := exists_const_rectangleCount_le_rpow_41_17_aux
  refine ⟨max C₁ 4, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun p _ hns A hAp ↦ ?_⟩
  set n : ℝ := (A.card : ℝ); set pr : ℝ := (p : ℝ)
  by_cases hA0 : A.card = 0
  · rw [card_eq_zero.mp hA0, rectangleCount_empty, Nat.cast_zero]; positivity
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA0
  have hn0 : 0 < n := by linarith
  have hp0 : 0 < pr := by dsimp only [pr]; exact_mod_cast (Fact.out : p.Prime).pos
  by_cases hlow : n ≤ pr ^ (41 / 34 : ℝ)
  · exact (h41 p hns A hlow).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hlow
    have hvinh : (rectangleCount A : ℝ) ≤ pr⁻¹ * n ^ 3 + 3 * pr ^ (1 / 2 : ℝ) * n ^ 2 := by
      simpa [ZMod.card, n, pr] using rectangleCount_le_vinh hns A
    have hinv : pr⁻¹ ≤ n ^ (-21 / 26 : ℝ) := by
      rw [show (-21 / 26 : ℝ) = -(21 / 26 : ℝ) by norm_num, rpow_neg hn0.le]
      exact inv_anti₀ (by positivity) (rpow_le_of_le_rpow hn0.le hp0.le (by norm_num)
        (by norm_num : (26 / 21 : ℝ) * (21 / 26 : ℝ) = 1) hAp)
    have ht1 : pr⁻¹ * n ^ 3 ≤ n ^ (99 / 41 : ℝ) :=
      (mul_le_mul_of_nonneg_right hinv (by positivity)).trans
        ((by rw [← rpow_natCast n 3, rpow_mul_rpow_eq hn0
          (by norm_num : (-21 / 26 : ℝ) + (3 : ℕ) = 57 / 26)] :
          _ = n ^ (57 / 26 : ℝ)).trans_le (rpow_le_rpow_of_exponent_le hn1 (by norm_num)))
    have hp_hi : pr ^ (1 / 2 : ℝ) ≤ n ^ (17 / 41 : ℝ) := by
      have h := rpow_le_rpow (by positivity) hlow.le (by norm_num : (0 : ℝ) ≤ 17 / 41)
      rwa [← rpow_mul hp0.le, show (41 / 34 : ℝ) * (17 / 41 : ℝ) = 1 / 2 by norm_num] at h
    have ht2 : pr ^ (1 / 2 : ℝ) * n ^ 2 ≤ n ^ (99 / 41 : ℝ) :=
      (mul_le_mul_of_nonneg_right hp_hi (by positivity)).trans_eq
        (by rw [← rpow_natCast n 2, rpow_mul_rpow_eq hn0
          (by norm_num : (17 / 41 : ℝ) + (2 : ℕ) = 99 / 41)])
    exact (by linarith : (rectangleCount A : ℝ) ≤ 4 * n ^ (99 / 41 : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end RectangleDecomposition

/-! ### 2. Intermediate Prime-Field Analytic Estimate and `ZMod 3` Witness -/

section IntermediateRegime

private lemma rpow_half_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)]
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma rpow_one_fourth_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 4 : ℝ) ≤ a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ) := by
  have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
  rw [h14, Real.rpow_mul (add_nonneg ha hb), Real.rpow_mul ha, Real.rpow_mul hb]
  exact (Real.rpow_le_rpow (by positivity) (rpow_half_add_le' ha hb) (by positivity)).trans
    (rpow_half_add_le' (by positivity) (by positivity))

private lemma rectangleCount_le_prime_all {C : ℝ} (hC : 0 ≤ C) (p : ℕ) [Fact p.Prime]
    (hns : ¬ IsSquare (-1 : ZMod p))
    (h_rect : ∀ A : Finset (ZMod p × ZMod p),
      (A.card : ℝ) ≤ (p : ℝ) ^ (26 / 21 : ℝ) →
      (rectangleCount A : ℝ) ≤ C * (A.card : ℝ) ^ (99 / 41 : ℝ))
    (A : Finset (ZMod p × ZMod p)) :
    (rectangleCount A : ℝ) ≤
      (C + 3) * (A.card : ℝ) ^ (99 / 41 : ℝ) + (p : ℝ)⁻¹ * (A.card : ℝ) ^ 3 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rcases Nat.eq_zero_or_pos A.card with hA0 | hA_pos
  · rw [Finset.card_eq_zero.mp hA0]; simp
  set cA : ℝ := (A.card : ℝ)
  have hcA : 0 < cA := Nat.cast_pos.mpr hA_pos
  have hcA1 : 1 ≤ cA := Nat.one_le_cast.mpr hA_pos
  by_cases hcase : cA ≤ (p : ℝ) ^ (26 / 21 : ℝ)
  · have h1 := h_rect A hcase
    have hx1 : 0 ≤ 3 * cA ^ (99 / 41 : ℝ) := by positivity
    have hx2 : 0 ≤ (p : ℝ)⁻¹ * cA ^ 3 := by positivity
    linarith
  · have hv := rectangleCount_le_vinh hns A
    rw [ZMod.card] at hv
    have hp_le : (p : ℝ) ≤ cA ^ (21 / 26 : ℝ) := by
      calc
        (p : ℝ) = ((p : ℝ) ^ (26 / 21 : ℝ)) ^ (21 / 26 : ℝ) := by
          rw [← Real.rpow_mul hp_pos.le]; norm_num
        _ ≤ cA ^ (21 / 26 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (not_le.mp hcase).le (by positivity)
    have ht2 : (p : ℝ) ^ (1 / 2 : ℝ) * cA ^ 2 ≤ cA ^ (99 / 41 : ℝ) := by
      calc
        (p : ℝ) ^ (1 / 2 : ℝ) * cA ^ 2
          = (p : ℝ) ^ (1 / 2 : ℝ) * cA ^ (2 : ℝ) := by rw [← Real.rpow_natCast cA 2]; norm_num
        _ ≤ (cA ^ (21 / 26 : ℝ)) ^ (1 / 2 : ℝ) * cA ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp_pos.le hp_le (by positivity))
              (by positivity)
        _ = cA ^ (125 / 52 : ℝ) := by rw [← Real.rpow_mul hcA.le, ← Real.rpow_add hcA]; norm_num
        _ ≤ cA ^ (99 / 41 : ℝ) := Real.rpow_le_rpow_of_exponent_le hcA1 (by norm_num)
    have hx : 0 ≤ C * cA ^ (99 / 41 : ℝ) := by positivity
    linarith

/-- Unconditional analytic bound in the intermediate prime-field regime: there exists an absolute
constant `C > 0` such that over every prime field `ZMod p` where `-1` is not a square and for every
`g` supported on `G` with `‖g x‖ ≤ M`,
`‖ĝ‖_{L^2(P_3, dσ)} ≤ M |G|^(1/2) + C M (p^(3/41) |G|^(111/164)) + 2 M |G|^(17/24) +
M p^(1/8) |G|^(5/8)`. -/
theorem paraboloidLpNorm_two_ffFourier_le_prime_regime_two :
    ∃ C > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime],
      ¬ IsSquare (-1 : ZMod p) →
      ∀ {e : AddChar (ZMod p) ℂ}, e.IsPrimitive →
      ∀ {G : Finset ((Fin 2 → ZMod p) × ZMod p)} {M : ℝ}, 0 ≤ M →
      ∀ {g : (Fin 2 → ZMod p) × ZMod p → ℂ},
      (∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) →
      paraboloidLpNorm 2 (ffFourier e g) ≤
        M * (G.card : ℝ) ^ (1 / 2 : ℝ) +
          C * M * ((p : ℝ) ^ (3 / 41 : ℝ) * (G.card : ℝ) ^ (111 / 164 : ℝ)) +
          2 * M * (G.card : ℝ) ^ (17 / 24 : ℝ) +
          M * ((p : ℝ) ^ (1 / 8 : ℝ) * (G.card : ℝ) ^ (5 / 8 : ℝ)) := by
  obtain ⟨C, hC_pos, h_rect⟩ := exists_const_rectangleCount_le_rpow_99_41_aux
  refine ⟨2 * (C + 3) ^ (1 / 8 : ℝ), by positivity, fun p _ hns {e} he {G M} hM {g} hg ↦ ?_⟩
  have hF := ringChar_ne_two_zmod hns
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  set cG : ℝ := (G.card : ℝ)
  have hcG : 0 ≤ cG := Nat.cast_nonneg _
  have hbase := paraboloidLpNorm_two_ffFourier_le_sum_rectangleCount_rpow_one_fourth hF he hM hg
  rw [ZMod.card] at hbase
  have hslice : ∀ z : ZMod p,
      (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ) ≤
        (C + 3) ^ (1 / 4 : ℝ) * ((planarSliceSupport G z).card : ℝ) ^ (99 / 164 : ℝ) +
        (p : ℝ) ^ (-1 / 4 : ℝ) * ((planarSliceSupport G z).card : ℝ) ^ (3 / 4 : ℝ) := fun z ↦ by
    have hrect := rectangleCount_le_prime_all hC_pos.le p hns (h_rect p hns)
      (planarSliceSupport G z)
    set cz : ℝ := ((planarSliceSupport G z).card : ℝ)
    have hcz : 0 ≤ cz := Nat.cast_nonneg _
    have ht1 : ((C + 3) * cz ^ (99 / 41 : ℝ)) ^ (1 / 4 : ℝ) =
        (C + 3) ^ (1 / 4 : ℝ) * cz ^ (99 / 164 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hcz,
        show (99 / 41 : ℝ) * (1 / 4) = 99 / 164 by norm_num]
    have ht2 : ((p : ℝ)⁻¹ * cz ^ 3) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (-1 / 4 : ℝ) * cz ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one (p : ℝ),
        ← Real.rpow_mul hp.le, ← Real.rpow_natCast cz 3, ← Real.rpow_mul hcz]; norm_num
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hrect (by positivity)).trans
      ((rpow_one_fourth_add_le' (by positivity) (by positivity)).trans_eq (by rw [ht1, ht2]))
  have hsum :
      ∑ z : ZMod p, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ) ≤
        (C + 3) ^ (1 / 4 : ℝ) * ((p : ℝ) ^ (65 / 164 : ℝ) * cG ^ (99 / 164 : ℝ)) +
        cG ^ (3 / 4 : ℝ) := by
    have h1 := sum_rpow_card_planarSliceSupport_le (r := 99 / 164) (by norm_num) (by norm_num) G
    have h2 := sum_rpow_card_planarSliceSupport_le (r := 3 / 4) (by norm_num) (by norm_num) G
    rw [ZMod.card, show (1 : ℝ) - 99 / 164 = 65 / 164 by norm_num] at h1
    rw [ZMod.card, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at h2
    have hterm2 :
        (p : ℝ) ^ (-1 / 4 : ℝ) * ∑ z : ZMod p, ((planarSliceSupport G z).card : ℝ) ^ (3 / 4 : ℝ) ≤
          cG ^ (3 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by
        rw [← mul_assoc, ← Real.rpow_add hp, show (-1 / 4 : ℝ) + 1 / 4 = 0 by norm_num,
          Real.rpow_zero, one_mul])
    refine (Finset.sum_le_sum fun z _ ↦ hslice z).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) hterm2
  have hsqrt :
      (∑ z : ZMod p, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) ≤
        (C + 3) ^ (1 / 8 : ℝ) * ((p : ℝ) ^ (65 / 328 : ℝ) * cG ^ (99 / 328 : ℝ)) +
        cG ^ (3 / 8 : ℝ) := by
    have hs1 :
        ((C + 3) ^ (1 / 4 : ℝ) * ((p : ℝ) ^ (65 / 164 : ℝ) * cG ^ (99 / 164 : ℝ))) ^ (1 / 2 : ℝ) =
        (C + 3) ^ (1 / 8 : ℝ) * ((p : ℝ) ^ (65 / 328 : ℝ) * cG ^ (99 / 328 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hp.le, ← Real.rpow_mul hcG,
        show (1 / 4 : ℝ) * (1 / 2) = 1 / 8 by norm_num,
        show (65 / 164 : ℝ) * (1 / 2) = 65 / 328 by norm_num,
        show (99 / 164 : ℝ) * (1 / 2) = 99 / 328 by norm_num]
    have hs2 : (cG ^ (3 / 4 : ℝ)) ^ (1 / 2 : ℝ) = cG ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_mul hcG]; norm_num
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum (by positivity)).trans
      ((rpow_half_add_le' (by positivity) (by positivity)).trans_eq (by rw [hs1, hs2]))
  have hmul := mul_le_mul_of_nonneg_left hsqrt
    (by positivity : 0 ≤ 2 * M * cG ^ (3 / 8 : ℝ) * (p : ℝ) ^ (-1 / 8 : ℝ))
  have hexp :
      2 * M * cG ^ (3 / 8 : ℝ) * (p : ℝ) ^ (-1 / 8 : ℝ) *
        ((C + 3) ^ (1 / 8 : ℝ) * ((p : ℝ) ^ (65 / 328 : ℝ) * cG ^ (99 / 328 : ℝ)) +
          cG ^ (3 / 8 : ℝ)) =
        2 * (C + 3) ^ (1 / 8 : ℝ) * M * ((p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (111 / 164 : ℝ)) +
        2 * M * ((p : ℝ) ^ (-1 / 8 : ℝ) * cG ^ (3 / 4 : ℝ)) := by
    have hp_exp : (p : ℝ) ^ (-1 / 8 : ℝ) * (p : ℝ) ^ (65 / 328 : ℝ) = (p : ℝ) ^ (3 / 41 : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    have hc_exp : cG ^ (3 / 8 : ℝ) * cG ^ (99 / 328 : ℝ) = cG ^ (111 / 164 : ℝ) := by
      rw [← Real.rpow_add' hcG (by norm_num)]; norm_num
    have hc_exp2 : cG ^ (3 / 8 : ℝ) * cG ^ (3 / 8 : ℝ) = cG ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add' hcG (by norm_num)]; norm_num
    rw [← hp_exp, ← hc_exp, ← hc_exp2]; ring
  rw [hexp] at hmul
  have h1724 : (p : ℝ) ^ (-1 / 8 : ℝ) * cG ^ (3 / 4 : ℝ) ≤ cG ^ (17 / 24 : ℝ) := by
    have hcG_p3 : cG ≤ (p : ℝ) ^ (3 : ℝ) := by
      have hle : G.card ≤ Fintype.card ((Fin 2 → ZMod p) × ZMod p) := Finset.card_le_univ G
      have hcard3 : (Fintype.card ((Fin 2 → ZMod p) × ZMod p) : ℝ) = (p : ℝ) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simp [Fintype.card_prod, Fintype.card_pi]; ring
      exact hcard3 ▸ (Nat.cast_le (α := ℝ)).mpr hle
    have hcG_124 : cG ^ (1 / 24 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) :=
      (Real.rpow_le_rpow hcG hcG_p3 (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hp.le]; norm_num)
    calc
      (p : ℝ) ^ (-1 / 8 : ℝ) * cG ^ (3 / 4 : ℝ)
        = (p : ℝ) ^ (-1 / 8 : ℝ) * cG ^ (1 / 24 : ℝ) * cG ^ (17 / 24 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add' hcG (by norm_num)]; norm_num
      _ ≤ (p : ℝ) ^ (-1 / 8 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) * cG ^ (17 / 24 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcG_124 (by positivity))
            (by positivity)
      _ = cG ^ (17 / 24 : ℝ) := by
          rw [← Real.rpow_add hp, show (-1 / 8 : ℝ) + 1 / 8 = 0 by norm_num, Real.rpow_zero,
            one_mul]
  nlinarith

/-- Active witness instantiating `paraboloidLpNorm_two_ffFourier_le_prime_regime_two` on a
two-point support in `(Fin 2 → ZMod 3) × ZMod 3`. -/
theorem paraboloidLpNorm_two_ffFourier_zmod3_prime_regime_two :
    ∃ C > (0 : ℝ),
      let G : Finset ((Fin 2 → ZMod 3) × ZMod 3) := {(0, 0), (![1, 0], 1)}
      let g : (Fin 2 → ZMod 3) × ZMod 3 → ℂ := fun x ↦ if x ∈ G then 1 else 0
      paraboloidLpNorm 2 (ffFourier (ZMod.stdAddChar (N := 3)) g) ≤
        (2 : ℝ) ^ (1 / 2 : ℝ) +
          C * ((3 : ℝ) ^ (3 / 41 : ℝ) * (2 : ℝ) ^ (111 / 164 : ℝ)) +
          2 * (2 : ℝ) ^ (17 / 24 : ℝ) +
          ((3 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (5 / 8 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := paraboloidLpNorm_two_ffFourier_le_prime_regime_two
  refine ⟨C, hC, ?_⟩
  intro G g
  have hns : ¬ IsSquare (-1 : ZMod 3) := by
    rintro ⟨x, hx⟩
    revert hx; fin_cases x <;> decide
  have hcard : G.card = 2 := by decide
  have hg : ∀ x, ‖g x‖ ≤ if x ∈ G then (1 : ℝ) else 0 := fun x ↦ by
    dsimp only [g]; split_ifs <;> simp
  have hb := hbound 3 hns (ZMod.isPrimitive_stdAddChar 3) zero_le_one hg
  simpa [hcard] using hb

end IntermediateRegime

end FiniteFieldRestriction
