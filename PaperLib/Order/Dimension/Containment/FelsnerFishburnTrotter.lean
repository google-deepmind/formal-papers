module

public import PaperLib.Order.Dimension.Containment.Basic

import PaperLib.Order.Dimension.Containment.DualCertificate
import PaperLib.Order.Dimension.Containment.RamseyLex
import PaperLib.Order.Dimension.Containment.TwoLayerObstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Felsner–Fishburn–Trotter Non-Sphere-Order Theorem

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) the **Felsner–Fishburn–Trotter theorem** (1999, Theorem 2.1): there exists a
threshold `n₀ : ℕ` such that for every `n ≥ n₀`, the finite three-dimensional product of chains
`Fin n × Fin n × Fin n` is not a sphere order
(`¬ PaperLib.Order.IsSphereOrder (Fin n × Fin n × Fin n)`), resolving the Brightwell–Winkler
question (1989) in the negative.

Combining this theorem with the positive results in `PaperLib.Order.Dimension.Containment.Basic`
(`PaperLib.Order.isSphereOrder_fin_prod_three_of_le_two` and
`PaperLib.Order.posetDim_fin_prod_three`) yields:
- every threshold `n₀` in the theorem satisfies `3 ≤ n₀`
  (`PaperLib.Order.three_le_of_forall_not_isSphereOrder`);
- the strengthened existential with `3 ≤ n₀`, both on `Fin n × Fin n × Fin n`
  (`PaperLib.Order.exists_three_le_not_isSphereOrder_fin_prod_three`) and on `Fin 3 → Fin n`
  (`PaperLib.Order.exists_not_isSphereOrder_pi_fin_three`); and
- existence of a finite poset of exact Dushnik–Miller order dimension `3` that is not a sphere
  order (`PaperLib.Order.exists_finite_posetDim_eq_three_not_isSphereOrder` and
  `PaperLib.Order.exists_finite_orderDim_eq_three_not_isSphereOrder`).

## Main results

- `PaperLib.Order.exists_not_isSphereOrder_fin_prod_three`: existence of a threshold `n₀` beyond
  which `Fin n × Fin n × Fin n` is not a sphere order.
- `PaperLib.Order.three_le_of_forall_not_isSphereOrder`: lower bound `3 ≤ n₀` for any such
  threshold.
- `PaperLib.Order.exists_three_le_not_isSphereOrder_fin_prod_three`: strengthened threshold
  existence with `3 ≤ n₀`.
- `PaperLib.Order.exists_not_isSphereOrder_pi_fin_three`: function-space formulation on
  `Fin 3 → Fin n`.
- `PaperLib.Order.exists_finite_posetDim_eq_three_not_isSphereOrder`: finite poset of
  Dushnik–Miller dimension `posetDim P = 3` that is not a sphere order.
- `PaperLib.Order.exists_finite_orderDim_eq_three_not_isSphereOrder`: finite poset of extended
  Dushnik–Miller dimension `orderDim P = 3` that is not a sphere order.

## References

* S. Felsner, P. C. Fishburn, and W. T. Trotter, *Finite three dimensional partial orders which are
  not sphere orders*, Discrete Mathematics **201** (1999), no. 1–3, 101–132,
  doi:10.1016/s0012-365x(98)00314-8.
* G. Brightwell and P. M. Winkler, *Sphere orders*, Order **6** (1989), 235–240,
  doi:10.1007/bf00563524.
* Kira Adaricheva, Arav Agarwal, Na'ama Nevo, *Representation of convex geometries of convex
  dimension 3 by spheres*, arXiv:2308.07384 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Metric Set Order

namespace PaperLib.Order

/-! ### 1. Radius Separation Dichotomy -/

section RadiusReduction

private lemma bernoulli_decay_gap :
    (3000000 : ℝ) ≤ ((1500000 : ℝ) / 1499999) ^ 33000000 := by
  have h0 : (1 : ℝ) + 1 / 1500000 ≤ 1500000 / 1499999 := by norm_num
  have h1 : (2 : ℝ) ≤ (1 + (1 : ℝ) / 1500000) ^ 1500000 := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 1500000 by norm_num) 1500000
    have hmul : (1 : ℝ) + (1500000 : ℕ) * (1 / 1500000) = 2 := by norm_num
    exact hmul ▸ hb
  have h2 : (2 : ℝ) ^ 22 ≤ ((1 + (1 : ℝ) / 1500000) ^ 1500000) ^ 22 :=
    pow_le_pow_left₀ (by norm_num) h1 22
  have h3 : ((1 + (1 : ℝ) / 1500000) ^ 1500000) ^ 22 ≤
      ((1500000 : ℝ) / 1499999) ^ 33000000 := by
    rw [← pow_mul, show (1500000 : ℕ) * 22 = 33000000 by norm_num]
    exact pow_le_pow_left₀ (by positivity) h0 33000000
  have h22 : (3000000 : ℝ) ≤ (2 : ℝ) ^ 22 := by norm_num
  exact h22.trans (h2.trans h3)

private lemma lex_zero_le_layer {M : ℕ} [NeZero M] {r : Fin M × Fin M × Fin M → ℝ}
    (hlex : IsLexRad r) (i j k : Fin M) : r (0, 0, k) ≤ r (i, j, k) := by
  by_cases hij : (0 : Fin M) = i ∧ (0 : Fin M) = j
  · rw [← hij.1, ← hij.2]
  · refine (hlex.mono_poset (0, 0, k) (i, j, k) ?_).le
    rw [lt_iff_le_not_ge]
    exact ⟨⟨Fin.zero_le i, Fin.zero_le j, le_rfl⟩,
      fun hle ↦ hij ⟨le_antisymm (Fin.zero_le i) hle.1, le_antisymm (Fin.zero_le j) hle.2.1⟩⟩

private def twoLayerSliceEmb {M : ℕ} {k₀ k₁ : Fin M} (hk : k₀ < k₁) :
    Fin M × Fin M × Fin 2 ↪o Fin M × Fin M × Fin M where
  toFun p := (p.1, p.2.1, if p.2.2 = 0 then k₀ else k₁)
  inj' x y hxy := by
    rcases x with ⟨x₁, x₂, x₃⟩; rcases y with ⟨y₁, y₂, y₃⟩
    simp only [Prod.mk.injEq] at hxy
    have hb : x₃ = y₃ := by
      fin_cases x₃ <;> fin_cases y₃ <;> simp_all [hk.ne, hk.ne']
    exact Prod.ext hxy.1 (Prod.ext hxy.2.1 hb)
  map_rel_iff' := @fun x y ↦ by
    rcases x with ⟨x₁, x₂, x₃⟩; rcases y with ⟨y₁, y₂, y₃⟩
    change (x₁ ≤ y₁ ∧ x₂ ≤ y₂ ∧
        (if x₃ = 0 then k₀ else k₁) ≤ (if y₃ = 0 then k₀ else k₁)) ↔
      (x₁ ≤ y₁ ∧ x₂ ≤ y₂ ∧ x₃ ≤ y₃)
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    fin_cases x₃ <;> fin_cases y₃ <;> simp [hk.le, not_le_of_gt hk]

private def finProdThreeRevDualEmb (M : ℕ) :
    Fin M × Fin M × Fin M ↪o (Fin M × Fin M × Fin M)ᵒᵈ where
  toFun p := OrderDual.toDual (Fin.rev p.1, Fin.rev p.2.1, Fin.rev p.2.2)
  inj' x y hxy := by
    rcases x with ⟨x₁, x₂, x₃⟩; rcases y with ⟨y₁, y₂, y₃⟩
    have h' := congrArg OrderDual.ofDual hxy
    simp only [OrderDual.ofDual_toDual, Prod.mk.injEq, Fin.rev_inj] at h'
    exact Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2)
  map_rel_iff' := @fun x y ↦ by
    rcases x with ⟨x₁, x₂, x₃⟩; rcases y with ⟨y₁, y₂, y₃⟩
    change (Fin.rev y₁ ≤ Fin.rev x₁ ∧ Fin.rev y₂ ≤ Fin.rev x₂ ∧
        Fin.rev y₃ ≤ Fin.rev x₃) ↔
      (x₁ ≤ y₁ ∧ x₂ ≤ y₂ ∧ x₃ ≤ y₃)
    exact and_congr Fin.rev_le_rev (and_congr Fin.rev_le_rev Fin.rev_le_rev)

private lemma not_sphereRep_lex {k M Nj : ℕ} (hk : 1 ≤ k) (hM34 : 33000004 ≤ M)
    (hMN : Nj ≤ M) (hRj : Finset.IsHypergraphRamsey₂ 2 (Fin Nj) 60000001 60000001)
    {c : Fin M × Fin M × Fin M → EuclideanSpace ℝ (Fin k)}
    {r : Fin M × Fin M × Fin M → ℝ} (hrpos : ∀ x, 0 < r x)
    (hrep : IsInclusionRep (fun x ↦ closedBall (c x) (r x)))
    (hlex : IsLexRad r) : False := by
  have : NeZero M := ⟨by omega⟩
  let a : Fin M → ℝ := fun t ↦ r (0, 0, t)
  have ha_mono : StrictMono a := fun t₁ t₂ ht ↦ hlex.k_lt 0 0 0 0 t₁ t₂ ht
  let kLast : Fin M := ⟨M - 1, by omega⟩
  by_cases hex : ∃ k₀ : Fin (M - 1),
      (1500000 : ℝ) * (a ⟨k₀.val + 1, by omega⟩ - a ⟨k₀.val, by omega⟩) ≤
        a kLast - a ⟨k₀.val, by omega⟩
  · obtain ⟨k₀, hgap⟩ := hex
    let k₀M : Fin M := ⟨k₀.val, by omega⟩
    let D : ℝ := a ⟨k₀.val + 1, by omega⟩ - a k₀M
    have hD_pos : 0 < D := sub_pos.mpr (ha_mono (Fin.lt_def.mpr (by dsimp [k₀M]; omega)))
    let c₀ : ℝ := a k₀M - D / 2
    have hk0_last : k₀M < kLast := Fin.lt_def.mpr (by dsimp [k₀M, kLast]; omega)
    let e2 := twoLayerSliceEmb hk0_last
    have hc₀_le : ∀ p : Fin M × Fin M × Fin 2, c₀ + D / 2 ≤ r (e2 p) := by
      rintro ⟨i, j, b⟩
      fin_cases b
      · have h1 : a k₀M ≤ r (i, j, k₀M) := lex_zero_le_layer hlex i j k₀M
        change c₀ + D / 2 ≤ r (i, j, k₀M)
        dsimp only [c₀]; linarith only [h1]
      · have h1 : a kLast ≤ r (i, j, kLast) := lex_zero_le_layer hlex i j kLast
        have h2 : a k₀M < a kLast := ha_mono hk0_last
        change c₀ + D / 2 ≤ r (i, j, kLast)
        dsimp only [c₀]; linarith only [h1, h2]
    have hc₀_lt : ∀ p, 0 < r (e2 p) - c₀ := fun p ↦ by linarith only [hc₀_le p, hD_pos]
    have hrep2 := isInclusionRep_closedBall_sub hk (fun p ↦ (hrpos (e2 p)).le)
      (hrep.comp_orderEmbedding e2) c₀ (fun p ↦ sub_nonneg.mp (hc₀_lt p).le)
    have hlex2 : IsLexRadTwo (fun p ↦ r (e2 p) - c₀) :=
      ⟨fun x y hxy ↦ sub_lt_sub_right (hlex.mono_poset _ _ (e2.strictMono hxy)) c₀,
       fun i₁ j₁ i₂ j₂ ↦ sub_lt_sub_right (hlex.k_lt i₁ j₁ i₂ j₂ k₀M kLast hk0_last) c₀,
       fun i₁ i₂ j₁ j₂ b hj ↦ by
         fin_cases b
         · exact sub_lt_sub_right (hlex.j_lt i₁ i₂ j₁ j₂ k₀M hj) c₀
         · exact sub_lt_sub_right (hlex.j_lt i₁ i₂ j₁ j₂ kLast hj) c₀⟩
    refine not_sphereRep_of_lex_separated hk (by omega) hMN hRj hc₀_lt hrep2 hlex2 ?_
    intro i₁ j₁ i₂ j₂
    have hup : r (i₁, j₁, k₀M) < a ⟨k₀.val + 1, by omega⟩ :=
      hlex.k_lt i₁ j₁ 0 0 k₀M ⟨k₀.val + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp [k₀M]; omega))
    have hlo : a kLast ≤ r (i₂, j₂, kLast) := lex_zero_le_layer hlex i₂ j₂ kLast
    have h1 : r (e2 (i₁, j₁, 0)) - c₀ ≤ (3 / 2 : ℝ) * D := by
      change r (i₁, j₁, k₀M) - c₀ ≤ (3 / 2 : ℝ) * D
      dsimp only [c₀, D]; linarith only [hup]
    have h2 : (1500000 : ℝ) * D ≤ r (e2 (i₂, j₂, 1)) - c₀ := by
      change (1500000 : ℝ) * D ≤ r (i₂, j₂, kLast) - c₀
      dsimp only [c₀, D, k₀M] at hgap hD_pos ⊢; linarith only [hlo, hgap, hD_pos]
    linarith only [h1, h2, hD_pos]
  · push Not at hex
    have hstep_dec : ∀ t : ℕ, t ≤ M - 2 →
        ((1500000 : ℝ) / 1499999) ^ t * (a kLast - a ⟨M - 2, by omega⟩) ≤
          a kLast - a ⟨M - 2 - t, by omega⟩ := by
      intro t ht
      induction t with
      | zero => simp
      | succ m ih =>
        have hm : m ≤ M - 2 := by omega
        have ih' := ih hm
        have hlt := hex ⟨M - 2 - (m + 1), by omega⟩
        have hidx1 :
            (⟨(⟨M - 2 - (m + 1), by omega⟩ : Fin (M - 1)).val, by dsimp; omega⟩ : Fin M) =
              ⟨M - 2 - (m + 1), by omega⟩ := rfl
        have hidx2 :
            (⟨(⟨M - 2 - (m + 1), by omega⟩ : Fin (M - 1)).val + 1, by dsimp; omega⟩ : Fin M) =
              ⟨M - 2 - m, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx1, hidx2] at hlt
        have hmul : ((1500000 : ℝ) / 1499999) * (a kLast - a ⟨M - 2 - m, by omega⟩) ≤
            a kLast - a ⟨M - 2 - (m + 1), by omega⟩ := by
          linarith only [hlt]
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih' (by positivity)).trans hmul
    have hdec := hstep_dec 33000000 (by omega)
    let D : ℝ := a kLast - a ⟨M - 2, by omega⟩
    have hD_pos : 0 < D := sub_pos.mpr (ha_mono (Fin.lt_def.mpr (by dsimp [kLast]; omega)))
    have hbig : (3000000 : ℝ) * D ≤ a kLast - a ⟨M - 2 - 33000000, by omega⟩ := by
      have hmul := mul_le_mul_of_nonneg_right bernoulli_decay_gap hD_pos.le
      exact hmul.trans hdec
    let Rmax : ℝ := r (⟨M - 1, by omega⟩, ⟨M - 1, by omega⟩, kLast) + 1
    have hRmax : ∀ x : Fin M × Fin M × Fin M, r x ≤ Rmax := by
      intro x
      have hx : x ≤ (⟨M - 1, by omega⟩, ⟨M - 1, by omega⟩, kLast) := by
        rcases x with ⟨x₁, x₂, x₃⟩
        refine ⟨?_, ?_, ?_⟩ <;> exact Fin.le_def.mpr (by dsimp [kLast]; omega)
      rcases eq_or_lt_of_le hx with rfl | hlt
      · dsimp only [Rmax]; linarith only []
      · have := hlex.mono_poset _ _ hlt
        dsimp only [Rmax]; linarith only [this]
    have hrep_rev := (isInclusionRep_closedBall_orderDual hk (fun x ↦ (hrpos x).le)
      hrep Rmax hRmax).comp_orderEmbedding (finProdThreeRevDualEmb M)
    let revPt : Fin M × Fin M × Fin M → Fin M × Fin M × Fin M :=
      fun x ↦ (Fin.rev x.1, Fin.rev x.2.1, Fin.rev x.2.2)
    let rRev : Fin M × Fin M × Fin M → ℝ := fun x ↦ Rmax - r (revPt x)
    have hrRev_pos : ∀ x, 0 ≤ rRev x := fun x ↦ sub_nonneg.mpr (hRmax _)
    let kLo : Fin M := Fin.rev ⟨M - 2, by omega⟩
    let kHi : Fin M := Fin.rev ⟨M - 3 - 33000000, by omega⟩
    have hk_rev : kLo < kHi := by
      dsimp only [kLo, kHi]
      rw [Fin.rev_lt_rev]
      exact Fin.lt_def.mpr (by dsimp; omega)
    let e2 := twoLayerSliceEmb hk_rev
    let c₀ : ℝ := Rmax - a kLast - D / 2
    have hrev_lex : IsLexRad rRev := by
      refine ⟨fun x y hxy ↦ ?_, fun i₁ j₁ i₂ j₂ k₁ k₂ hk' ↦ ?_, fun i₁ i₂ j₁ j₂ k' hj ↦ ?_⟩
      · have hrev_lt : revPt y < revPt x := by
          rcases x with ⟨x₁, x₂, x₃⟩; rcases y with ⟨y₁, y₂, y₃⟩
          rw [lt_iff_le_not_ge] at hxy ⊢
          rcases hxy with ⟨⟨h1, h2, h3⟩, hnot⟩
          refine ⟨⟨Fin.rev_le_rev.mpr h1, Fin.rev_le_rev.mpr h2, Fin.rev_le_rev.mpr h3⟩, ?_⟩
          intro ⟨ha, hb, hc⟩
          exact hnot ⟨Fin.rev_le_rev.mp ha, Fin.rev_le_rev.mp hb, Fin.rev_le_rev.mp hc⟩
        exact sub_lt_sub_left (hlex.mono_poset _ _ hrev_lt) Rmax
      · exact sub_lt_sub_left (hlex.k_lt _ _ _ _ _ _ (Fin.rev_lt_rev.mpr hk')) Rmax
      · exact sub_lt_sub_left (hlex.j_lt _ _ _ _ _ (Fin.rev_lt_rev.mpr hj)) Rmax
    have hrev_lo_ge : ∀ i j : Fin M, rRev (i, j, kLo) > Rmax - a kLast := by
      intro i j
      have hlt : r (revPt (i, j, kLo)) < a kLast := by
        have hlt_k : Fin.rev kLo < kLast := by
          simp only [kLo, Fin.rev_rev]
          exact Fin.lt_def.mpr (by dsimp [kLast]; omega)
        exact hlex.k_lt _ _ 0 0 _ kLast hlt_k
      dsimp only [rRev]; linarith only [hlt]
    have hrev_lo_le : ∀ i j : Fin M, rRev (i, j, kLo) ≤ Rmax - a ⟨M - 2, by omega⟩ := by
      intro i j
      have hle : a ⟨M - 2, by omega⟩ ≤ r (revPt (i, j, kLo)) := by
        have heq : Fin.rev kLo = ⟨M - 2, by omega⟩ := by simp only [kLo, Fin.rev_rev]
        dsimp only [revPt]
        rw [heq]
        exact lex_zero_le_layer hlex _ _ _
      dsimp only [rRev]; linarith only [hle]
    have hrev_hi_ge : ∀ i j : Fin M,
        rRev (i, j, kHi) > Rmax - a ⟨M - 2 - 33000000, by omega⟩ := by
      intro i j
      have hlt : r (revPt (i, j, kHi)) < a ⟨M - 2 - 33000000, by omega⟩ := by
        have heq : Fin.rev kHi = ⟨M - 3 - 33000000, by omega⟩ := by simp only [kHi, Fin.rev_rev]
        have hlt_k : Fin.rev kHi < ⟨M - 2 - 33000000, by omega⟩ := by
          rw [heq]; exact Fin.lt_def.mpr (by dsimp; omega)
        exact hlex.k_lt _ _ 0 0 _ _ hlt_k
      dsimp only [rRev]; linarith only [hlt]
    have hc₀_lt : ∀ p, 0 < rRev (e2 p) - c₀ := by
      rintro ⟨i, j, b⟩
      fin_cases b
      · have h1 := hrev_lo_ge i j
        change 0 < rRev (i, j, kLo) - c₀
        dsimp only [c₀]; linarith only [h1, hD_pos]
      · have h1 := hrev_hi_ge i j
        change 0 < rRev (i, j, kHi) - c₀
        dsimp only [c₀]; linarith only [h1, hbig, hD_pos]
    have hrep2 := isInclusionRep_closedBall_sub hk (fun p ↦ hrRev_pos (e2 p))
      (hrep_rev.comp_orderEmbedding e2) c₀ (fun p ↦ sub_nonneg.mp (hc₀_lt p).le)
    have hlex2 : IsLexRadTwo (fun p ↦ rRev (e2 p) - c₀) :=
      ⟨fun x y hxy ↦ sub_lt_sub_right (hrev_lex.mono_poset _ _ (e2.strictMono hxy)) c₀,
       fun i₁ j₁ i₂ j₂ ↦ sub_lt_sub_right (hrev_lex.k_lt i₁ j₁ i₂ j₂ kLo kHi hk_rev) c₀,
       fun i₁ i₂ j₁ j₂ b hj ↦ by
         fin_cases b
         · exact sub_lt_sub_right (hrev_lex.j_lt i₁ i₂ j₁ j₂ kLo hj) c₀
         · exact sub_lt_sub_right (hrev_lex.j_lt i₁ i₂ j₁ j₂ kHi hj) c₀⟩
    refine not_sphereRep_of_lex_separated hk (by omega) hMN hRj hc₀_lt hrep2 hlex2 ?_
    intro i₁ j₁ i₂ j₂
    have h1 : rRev (e2 (i₁, j₁, 0)) - c₀ ≤ (3 / 2 : ℝ) * D := by
      have hlo := hrev_lo_le i₁ j₁
      change rRev (i₁, j₁, kLo) - c₀ ≤ (3 / 2 : ℝ) * D
      dsimp only [c₀, D]; linarith only [hlo]
    have h2 : (3000000 : ℝ) * D ≤ rRev (e2 (i₂, j₂, 1)) - c₀ := by
      have hhi := hrev_hi_ge i₂ j₂
      change (3000000 : ℝ) * D ≤ rRev (i₂, j₂, kHi) - c₀
      dsimp only [c₀]; linarith only [hhi, hbig, hD_pos]
    linarith only [h1, h2, hD_pos]

end RadiusReduction

/-! ### 2. Main Theorem and Brightwell–Winkler Corollaries -/

/-- **Felsner–Fishburn–Trotter Theorem** (Felsner, Fishburn, and Trotter, *Discrete Mathematics*
**201** (1999), no. 1–3, 101–132): there exists an integer `n₀ : ℕ` such that for every `n ≥ n₀`,
the three-fold product of finite chains `Fin n × Fin n × Fin n` is not a sphere order in any
Euclidean space `ℝ^k` (`k ≥ 1`). -/
theorem exists_not_isSphereOrder_fin_prod_three :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ¬ IsSphereOrder (Fin n × Fin n × Fin n) := by
  obtain ⟨Nj, hRj⟩ := Finset.exists_isHypergraphRamsey₂ 2 60000001 60000001
  let M : ℕ := max 33000004 Nj
  obtain ⟨n₀, hn₀⟩ := exists_lex_subgrid M (by omega)
  refine ⟨n₀, fun n hn hsphere ↦ ?_⟩
  have hbase : IsSphereOrder (Fin n₀ × Fin n₀ × Fin n₀) :=
    hsphere.of_orderEmbedding (finProdThreeCastLEOrderEmbedding hn)
  obtain ⟨k, hk, hin⟩ := isSphereOrder_iff.mp hbase
  rw [isSphereOrderIn_iff_exists_pos_radius hk] at hin
  rcases hin with ⟨c, r, hrpos, hrep⟩
  obtain ⟨c', r', hr'pos, hrep', hlex⟩ := hn₀ hk c r hrpos hrep
  exact not_sphereRep_lex hk (le_max_left _ _) (le_max_right _ _) hRj hr'pos hrep' hlex

/-- Sharpness of the threshold `n₀` (proved unconditionally under standard Lean axioms): any
`n₀ : ℕ` for which `Fin n × Fin n × Fin n` fails to be a sphere order for all `n ≥ n₀` must satisfy
`3 ≤ n₀`, because `Fin 2 × Fin 2 × Fin 2` is a sphere order in `ℝ³`. -/
theorem three_le_of_forall_not_isSphereOrder {n₀ : ℕ}
    (h : ∀ n ≥ n₀, ¬ IsSphereOrder (Fin n × Fin n × Fin n)) : 3 ≤ n₀ := by
  by_contra hlt
  have hle : n₀ ≤ 2 := by omega
  exact h 2 hle (isSphereOrder_fin_prod_three_of_le_two le_rfl)

/-- Strengthened Felsner–Fishburn–Trotter threshold with `3 ≤ n₀`. -/
theorem exists_three_le_not_isSphereOrder_fin_prod_three :
    ∃ n₀ ≥ 3, ∀ n ≥ n₀, ¬ IsSphereOrder (Fin n × Fin n × Fin n) := by
  obtain ⟨n₀, hn₀⟩ := exists_not_isSphereOrder_fin_prod_three
  exact ⟨n₀, three_le_of_forall_not_isSphereOrder hn₀, hn₀⟩

/-- Function-space formulation of the Felsner–Fishburn–Trotter theorem on `Fin 3 → Fin n`. -/
theorem exists_not_isSphereOrder_pi_fin_three :
    ∃ n₀ ≥ 3, ∀ n ≥ n₀, ¬ IsSphereOrder (Fin 3 → Fin n) := by
  obtain ⟨n₀, hn₀3, hn₀⟩ := exists_three_le_not_isSphereOrder_fin_prod_three
  refine ⟨n₀, hn₀3, fun n hn ↦ ?_⟩
  rw [PaperLib.OrderIso.isSphereOrder_iff (piFinThreeOrderIsoProd (Fin n))]
  exact hn₀ n hn

/-- **Negative resolution of the Brightwell–Winkler question** (1989): there exists a finite
partially ordered set of exact Dushnik–Miller order dimension `posetDim P = 3` that is not a sphere
order. -/
theorem exists_finite_posetDim_eq_three_not_isSphereOrder :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
      posetDim P = 3 ∧ ¬ IsSphereOrder P := by
  obtain ⟨n₀, hn₀3, hn₀⟩ := exists_three_le_not_isSphereOrder_fin_prod_three
  refine ⟨Fin n₀ × Fin n₀ × Fin n₀, inferInstance, inferInstance, ?_, hn₀ n₀ le_rfl⟩
  exact posetDim_fin_prod_three (by omega)

/-- **Negative resolution of the Brightwell–Winkler question** (`ℕ∞` extended dimension form): there
exists a finite partially ordered set with `orderDim P = 3` that is not a sphere order. -/
theorem exists_finite_orderDim_eq_three_not_isSphereOrder :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
      orderDim P = 3 ∧ ¬ IsSphereOrder P := by
  obtain ⟨n₀, hn₀3, hn₀⟩ := exists_three_le_not_isSphereOrder_fin_prod_three
  refine ⟨Fin n₀ × Fin n₀ × Fin n₀, inferInstance, inferInstance, ?_, hn₀ n₀ le_rfl⟩
  exact orderDim_fin_prod_three (by omega)

end PaperLib.Order
