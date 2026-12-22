module

public import PaperLib.Geometry.Euclidean.SlopeDirections
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ungar's Circular Sweep and the Even-Cardinality Slope Bound

Formalization of Peter Ungar's circular sweep argument (1982) for finite non-collinear point
configurations in `ℝ × ℝ` of even cardinality with pairwise distinct first coordinates.

## Main declarations

- `EuclideanGeometry.ungar_slope_even`: every finite non-collinear `Q : Finset (ℝ × ℝ)` with
  `Q.card = 2 * m` (`2 ≤ m`) and `Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))` determines at least
  `2 * m` distinct slope directions (proved under standard Lean axioms).

## References

* Mateusz Kula, *Intersections of vertical lines with non-vertical lines*, arXiv:2207.06230
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

/-! ### Rank ordering along linear projections -/

private noncomputable def ptRank (Q : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℕ :=
  by classical exact (Q.filter (fun q ↦ f q < f p)).card

private lemma ptRank_congr {Q : Finset (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : ∀ p ∈ Q, f p = g p) {p : ℝ × ℝ} (hp : p ∈ Q) : ptRank Q f p = ptRank Q g p := by
  classical
  dsimp [ptRank]; congr 1; ext q
  simp only [Finset.mem_filter, and_congr_right_iff]; intro hq; rw [h q hq, h p hp]

private lemma ptRank_lt_card (Q : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ Q) :
    ptRank Q f p < Q.card := by
  classical
  exact (Finset.card_le_card (fun q hq ↦ by
    rw [Finset.mem_filter] at hq
    exact Finset.mem_erase.mpr ⟨fun h ↦ lt_irrefl (f p) (h ▸ hq.2), hq.1⟩)).trans_lt
    (Finset.card_erase_lt_of_mem hp)

private lemma ptRank_strictMono (Q : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    {p q : ℝ × ℝ} (hp : p ∈ Q) (_hq : q ∈ Q) (hfpq : f p < f q) :
    ptRank Q f p < ptRank Q f q := by
  classical
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (fun x hx ↦ by rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hfpq⟩) |>.mpr
    ⟨p, Finset.mem_filter.mpr ⟨hp, hfpq⟩, by rw [Finset.mem_filter]; exact fun h ↦ lt_irrefl _ h.2⟩)

private lemma ptRank_injOn (Q : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : Set.InjOn f (Q : Set (ℝ × ℝ))) : Set.InjOn (ptRank Q f) (Q : Set (ℝ × ℝ)) := by
  intro p hp q hq heq; by_contra hpq
  rcases lt_trichotomy (f p) (f q) with hlt | heqf | hgt
  · exact (ptRank_strictMono Q f hp hq hlt).ne heq
  · exact hpq (hf hp hq heqf)
  · exact (ptRank_strictMono Q f hq hp hgt).ne heq.symm

private noncomputable def rankEquivMap (Q : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : Set.InjOn f (Q : Set (ℝ × ℝ))) {N : ℕ} (hN : Q.card = N) : Q ≃ Fin N := by
  classical
  exact Equiv.ofBijective
    (fun p : Q ↦ (⟨ptRank Q f p.val, hN ▸ ptRank_lt_card Q f p.property⟩ : Fin N))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun p q h ↦ Subtype.ext (ptRank_injOn Q f hf p.property q.property
          (Fin.mk.inj h)), by simp [hN]⟩)

private noncomputable def rankEquiv (Q : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : Set.InjOn f (Q : Set (ℝ × ℝ))) {N : ℕ} (hN : Q.card = N) : Fin N ≃ Q :=
  (rankEquivMap Q f hf hN).symm

private lemma ptRank_rankEquiv (Q : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : Set.InjOn f (Q : Set (ℝ × ℝ))) {N : ℕ} (hN : Q.card = N) (i : Fin N) :
    ptRank Q f (rankEquiv Q f hf hN i).val = i.val :=
  congrArg Fin.val ((rankEquivMap Q f hf hN).apply_symm_apply i)

private lemma rankEquiv_lt_iff (Q : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : Set.InjOn f (Q : Set (ℝ × ℝ))) {N : ℕ} (hN : Q.card = N) (i j : Fin N) :
    i < j ↔ f (rankEquiv Q f hf hN i).val < f (rankEquiv Q f hf hN j).val := by
  let p := rankEquiv Q f hf hN i; let q := rankEquiv Q f hf hN j
  have hpi : ptRank Q f p.val = i.val := ptRank_rankEquiv Q f hf hN i
  have hqj : ptRank Q f q.val = j.val := ptRank_rankEquiv Q f hf hN j
  constructor
  · intro hij; have hpq : p.val ≠ q.val := fun h ↦ hij.ne (Fin.ext (by rw [← hpi, ← hqj, h]))
    rcases lt_trichotomy (f p.val) (f q.val) with hlt | heq | hgt
    · exact hlt
    · exact False.elim (hpq (hf p.property q.property heq))
    · have := ptRank_strictMono Q f q.property p.property hgt; omega
  · intro hlt; have :=
      ptRank_strictMono Q f p.property q.property hlt; exact Fin.lt_def.mpr (by omega)

private lemma rankEquiv_neg (Q : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : Set.InjOn f (Q : Set (ℝ × ℝ))) (hneg : Set.InjOn (fun p ↦ -f p) (Q : Set (ℝ × ℝ)))
    {N : ℕ} (hN : Q.card = N) (i : Fin N) :
    (rankEquiv Q (fun p ↦ -f p) hneg hN i).val =
      (rankEquiv Q f hf hN ⟨N - 1 - i.val, by omega⟩).val := by
  classical
  let q := rankEquiv Q f hf hN ⟨N - 1 - i.val, by omega⟩
  have hq : ptRank Q f q.val = N - 1 - i.val := ptRank_rankEquiv Q f hf hN ⟨N - 1 - i.val, by omega⟩
  have hsum : ptRank Q f q.val + ptRank Q (fun p ↦ -f p) q.val = N - 1 := by
    have hf1 : (Q.erase q.val).filter (fun x ↦ f x < f q.val) =
        Q.filter (fun x ↦ f x < f q.val) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
      exact ⟨fun ⟨⟨_, hxQ⟩, hlt⟩ ↦ ⟨hxQ, hlt⟩,
        fun ⟨hxQ, hlt⟩ ↦ ⟨⟨fun h ↦ lt_irrefl (f q.val) (h ▸ hlt), hxQ⟩, hlt⟩⟩
    have hf2 : (Q.erase q.val).filter (fun x ↦ ¬ (f x < f q.val)) =
        Q.filter (fun x ↦ -f x < -f q.val) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, neg_lt_neg_iff]
      exact ⟨fun ⟨⟨hxq, hxQ⟩, hnlt⟩ ↦
          ⟨hxQ, lt_of_le_of_ne (not_lt.mp hnlt) (fun h ↦ hxq (hf hxQ q.property h.symm))⟩,
        fun ⟨hxQ, hgt⟩ ↦ ⟨⟨fun h ↦ lt_irrefl (f q.val) (h ▸ hgt), hxQ⟩, not_lt.mpr hgt.le⟩⟩
    have hpart := (Q.erase q.val).card_filter_add_card_filter_not (fun x ↦ f x < f q.val)
    rwa [hf1, hf2, Finset.card_erase_of_mem q.property, hN] at hpart
  have hi := ptRank_rankEquiv Q (fun p ↦ -f p) hneg hN i
  have hq_neg : ptRank Q (fun p ↦ -f p) q.val = i.val := by omega
  exact ptRank_injOn Q (fun p ↦ -f p) hneg (rankEquiv Q
      (fun p ↦ -f p) hneg hN i).property q.property
    (hi.trans hq_neg.symm)

/-! ### Critical slope sweep and single-step ordering -/

private structure SweepData (Q : Finset (ℝ × ℝ)) where
  M : ℕ
  hM : 2 ≤ M
  s : Fin M → ℝ
  hs_mono : StrictMono s
  mem_s : ∀ x ∈ slopeFinset Q, ∃ k : Fin M, s k = x
  u : Fin (M + 1) → ℝ
  hu_lt : ∀ k : Fin M, u k.castSucc < s k
  hlt_u : ∀ k : Fin M, s k < u k.succ

private noncomputable def mkSweepData (Q : Finset (ℝ × ℝ))
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ)))
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) : SweepData Q where
  M := (slopeFinset Q).card
  hM := two_le_card_slopeFinset hnc hx
  s := (slopeFinset Q).orderEmbOfFin rfl
  hs_mono := ((slopeFinset Q).orderEmbOfFin rfl).strictMono
  mem_s x hxS := by
    have hmem : x ∈ Set.range ((slopeFinset Q).orderEmbOfFin rfl) :=
      (Finset.range_orderEmbOfFin (slopeFinset Q) rfl).symm ▸ (Finset.mem_coe.mpr hxS)
    exact hmem
  u k :=
    let s := (slopeFinset Q).orderEmbOfFin rfl
    have hM : 2 ≤ (slopeFinset Q).card := two_le_card_slopeFinset hnc hx
    if hk0 : k.val = 0 then s ⟨0, by omega⟩ - 1
    else if hkM : k.val = (slopeFinset Q).card then s ⟨(slopeFinset Q).card - 1, by omega⟩ + 1
    else (s ⟨k.val - 1, by omega⟩ + s ⟨k.val, by omega⟩) / 2
  hu_lt k := by
    dsimp only
    have hM : 2 ≤ (slopeFinset Q).card := two_le_card_slopeFinset hnc hx
    split_ifs with h0 hM_eq
    · rw [show k = ⟨0, by omega⟩ from Fin.ext h0]; linarith
    · exact False.elim (k.isLt.ne hM_eq)
    · have hk0 : k.val ≠ 0 := by simpa [Fin.val_castSucc] using h0
      have hk_lt : k.val < (slopeFinset Q).card := k.isLt
      have hlt_pred : (⟨k.val - 1, by omega⟩ : Fin (slopeFinset Q).card) < k :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hlt' := ((slopeFinset Q).orderEmbOfFin rfl).strictMono hlt_pred
      have heq1 : (⟨↑k.castSucc - 1, by simp only [Fin.val_castSucc]; omega⟩ :
          Fin (slopeFinset Q).card) = ⟨k.val - 1, by omega⟩ := Fin.ext (by simp)
      have heq2 : (⟨↑k.castSucc, by simp [Fin.val_castSucc]⟩ :
          Fin (slopeFinset Q).card) = k := Fin.ext (by simp)
      have hsub1 : ((((slopeFinset Q).orderEmbOfFin rfl)
          ⟨↑k.castSucc - 1, by simp only [Fin.val_castSucc]; omega⟩ +
          ((slopeFinset Q).orderEmbOfFin rfl)
          ⟨↑k.castSucc, by simp [Fin.val_castSucc]⟩) / 2) =
          ((((slopeFinset Q).orderEmbOfFin rfl) ⟨k.val - 1, by omega⟩ +
          ((slopeFinset Q).orderEmbOfFin rfl) k) / 2) := by
        rw [heq1, heq2]
      have hgoal : ((((slopeFinset Q).orderEmbOfFin rfl) ⟨k.val - 1, by omega⟩ +
          ((slopeFinset Q).orderEmbOfFin rfl) k) / 2) <
          ((slopeFinset Q).orderEmbOfFin rfl) k := by linarith
      exact hsub1 ▸ hgoal
  hlt_u k := by
    dsimp only
    have hM : 2 ≤ (slopeFinset Q).card := two_le_card_slopeFinset hnc hx
    have hne0 : (k.succ : ℕ) ≠ 0 := Nat.succ_ne_zero k.val
    rw [dite_eq_right hne0]
    split_ifs with hM_eq
    · have hkv : k.val = (slopeFinset Q).card - 1 := by simp only [Fin.val_succ] at hM_eq; omega
      have hk_eq : k = ⟨(slopeFinset Q).card - 1, by omega⟩ := Fin.ext hkv
      rw [congrArg ((slopeFinset Q).orderEmbOfFin rfl) hk_eq]; linarith
    · have hk1 : k.val + 1 < (slopeFinset Q).card := by
        simp only [Fin.val_succ] at hM_eq; omega
      have hlt_succ : k < ⟨k.val + 1, hk1⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.val)
      have hlt := ((slopeFinset Q).orderEmbOfFin rfl).strictMono hlt_succ
      have heq1 : (⟨(k.succ : ℕ) - 1, by simp only [Fin.val_succ]; omega⟩ :
          Fin (slopeFinset Q).card) = k := Fin.ext (by simp)
      have heq2 : (⟨(k.succ : ℕ), by simp only [Fin.val_succ]; omega⟩ :
          Fin (slopeFinset Q).card) = ⟨k.val + 1, hk1⟩ := Fin.ext (by simp)
      rw [heq1, heq2]
      linarith

private lemma mkSweepData_M (Q : Finset (ℝ × ℝ))
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ)))
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) :
    (mkSweepData Q hnc hx).M = (slopeFinset Q).card := by
  unfold mkSweepData; rfl

private def sweepSgn {Q : Finset (ℝ × ℝ)} (sd : SweepData Q) (r : ℕ) : ℝ :=
  if (r / sd.M) % 2 = 0 then 1 else -1

private def sweepG {Q : Finset (ℝ × ℝ)} (sd : SweepData Q) (r : ℕ) (p : ℝ × ℝ) : ℝ :=
  let k : Fin sd.M := ⟨r % sd.M, Nat.mod_lt r (by have := sd.hM; omega)⟩
  sweepSgn sd r * (sd.u k.castSucc * p.1 + p.2)

private def sweepVal {Q : Finset (ℝ × ℝ)} (sd : SweepData Q) (r : ℕ) (p : ℝ × ℝ) : ℝ :=
  let k : Fin sd.M := ⟨r % sd.M, Nat.mod_lt r (by have := sd.hM; omega)⟩
  sweepSgn sd r * (sd.s k * p.1 + p.2)

private lemma sweepSgn_sq {Q : Finset (ℝ × ℝ)} (sd : SweepData Q) (r : ℕ) :
    sweepSgn sd r * sweepSgn sd r = 1 := by
  dsimp [sweepSgn]; split_ifs <;> norm_num

private lemma sweepSgn_mul_prod (s₁ s₂ d x y : ℝ) (hs : s₁ * s₂ = 1) :
    (s₁ * (d * x)) * (s₂ * (d * y)) = (d * d) * (x * y) := by
  calc (s₁ * (d * x)) * (s₂ * (d * y))
      = (s₁ * s₂) * ((d * d) * (x * y)) := by ring
    _ = (d * d) * (x * y) := by rw [hs, one_mul]

private lemma sweepG_add_M {Q : Finset (ℝ × ℝ)} (sd : SweepData Q) (r : ℕ) (p : ℝ × ℝ) :
    sweepG sd (r + sd.M) p = -sweepG sd r p := by
  have hMpos : 0 < sd.M := by have := sd.hM; omega
  dsimp [sweepG, sweepSgn]
  simp only [Nat.add_mod_right r sd.M, Nat.add_div_right r hMpos]
  rcases Nat.mod_two_eq_zero_or_one (r / sd.M) with hpar | hpar
  · have h1 : (r / sd.M + 1) % 2 = 1 := by omega
    simp [hpar, h1]
  · have h1 : (r / sd.M + 1) % 2 = 0 := by omega
    simp [hpar, h1]

private lemma sweepG_injOn {Q : Finset (ℝ × ℝ)} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (r : ℕ) :
    Set.InjOn (sweepG sd r) (Q : Set (ℝ × ℝ)) := by
  intro p hp q hq heq; by_contra hpq
  have hp1q1 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hpq (hx hp hq h)
  obtain ⟨j, hj⟩ := sd.mem_s (ptSlope p q) (mem_slopeFinset_of_ne hp hq hpq)
  let k : Fin sd.M := ⟨r % sd.M, Nat.mod_lt r (by have := sd.hM; omega)⟩
  have hsgn : sweepSgn sd r ≠ 0 := by dsimp [sweepSgn]; split_ifs <;> norm_num
  have hdiff : sd.u k.castSucc * p.1 + p.2 = sd.u k.castSucc * q.1 + q.2 :=
    mul_left_cancel₀ hsgn heq
  have hus : sd.u k.castSucc = sd.s j := sub_eq_zero.mp ((mul_eq_zero.mp (by
    rw [hj, ptSlope_apply]; field_simp [hp1q1]; linear_combination hdiff)).resolve_left hp1q1)
  have hu_mono : StrictMono sd.u :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ (sd.hu_lt i).trans (sd.hlt_u i)
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact lt_irrefl (sd.s j) ((sd.hlt_u j).trans_le
      ((hu_mono.monotone (Fin.mk_le_mk.mpr (by omega : j.val + 1 ≤ k.val))).trans_eq hus))
  · exact (sd.hu_lt k).ne hus
  · exact lt_asymm (sd.hs_mono hgt) (hus ▸ sd.hu_lt k)

private lemma sweepG_step_lt {Q : Finset (ℝ × ℝ)} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (r : ℕ)
    {p q : ℝ × ℝ} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) :
    (sweepVal sd r p ≠ sweepVal sd r q →
      (sweepG sd r p < sweepG sd r q ↔ sweepVal sd r p < sweepVal sd r q) ∧
      (sweepG sd (r + 1) p < sweepG sd (r + 1) q ↔ sweepVal sd r p < sweepVal sd r q)) ∧
    (sweepVal sd r p = sweepVal sd r q →
      (sweepG sd r p < sweepG sd r q ↔ ¬ (sweepG sd (r + 1) p < sweepG sd (r + 1) q))) := by
  have hMpos : 0 < sd.M := by have := sd.hM; omega
  have hp1q1 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hpq (hx hp hq h)
  let hp1sq : ℝ := (p.1 - q.1) * (p.1 - q.1)
  have hp1sq_pos : 0 < hp1sq := mul_self_pos.mpr hp1q1
  obtain ⟨j, hj⟩ := sd.mem_s (ptSlope p q) (mem_slopeFinset_of_ne hp hq hpq)
  let k : Fin sd.M := ⟨r % sd.M, Nat.mod_lt r hMpos⟩
  have hu_mono : StrictMono sd.u :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ (sd.hu_lt i).trans (sd.hlt_u i)
  have hlin : ∀ α : ℝ, (α * p.1 + p.2) - (α * q.1 + q.2) = (p.1 - q.1) * (α - sd.s j) := by
    intro α; rw [hj, ptSlope_apply]; field_simp [hp1q1]; ring
  have hG_diff : ∀ r' : ℕ, sweepG sd r' p - sweepG sd r' q =
      sweepSgn sd r' * ((p.1 - q.1) *
        (sd.u (⟨r' % sd.M, Nat.mod_lt r' hMpos⟩ : Fin sd.M).castSucc - sd.s j)) := by
    intro r'; dsimp [sweepG]; rw [← mul_sub, hlin]
  have hGV_prod : (sweepG sd r p - sweepG sd r q) * (sweepVal sd r p - sweepVal sd r q) =
      hp1sq * ((sd.u k.castSucc - sd.s j) * (sd.s k - sd.s j)) := by
    rw [hG_diff r]; dsimp [sweepVal]; rw [← mul_sub, hlin (sd.s k)]
    exact sweepSgn_mul_prod _ _ _ _ _ (sweepSgn_sq sd r)
  have hval_ne : sweepVal sd r p ≠ sweepVal sd r q ↔ j ≠ k := by
    rw [ne_eq, ← sub_eq_zero]; dsimp [sweepVal]; rw [← mul_sub, hlin (sd.s k)]
    have hsgn : sweepSgn sd r ≠ 0 := by dsimp [sweepSgn]; split_ifs <;> norm_num
    simp only [hsgn, hp1q1, mul_eq_zero, sub_eq_zero, false_or]
    rw [sd.hs_mono.injective.eq_iff, eq_comm]
  have hGV_pos : j ≠ k → 0 < (sweepG sd r p - sweepG sd r q) *
      (sweepVal sd r p - sweepVal sd r q) := by
    intro hjk; rw [hGV_prod]; refine mul_pos hp1sq_pos ?_
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact mul_pos (sub_pos.mpr ((sd.hlt_u j).trans_le
        (hu_mono.monotone (Fin.mk_le_mk.mpr (by omega))))) (sub_pos.mpr (sd.hs_mono hlt))
    · have h1 := (sd.hu_lt k).trans (sd.hs_mono hgt)
      exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr (sd.hs_mono hgt))
  have hex_b : ∃ b : ℝ,
      (sweepG sd r p - sweepG sd r q) * (sweepG sd (r + 1) p - sweepG sd (r + 1) q) =
        hp1sq * ((sd.u k.castSucc - sd.s j) * b) ∧
      (j ≠ k → 0 < (sd.u k.castSucc - sd.s j) * b) ∧
      (j = k → (sd.u k.castSucc - sd.s j) * b < 0) := by
    have hdiv_mod := Nat.div_add_mod r sd.M
    have hk_val : k.val = r % sd.M := rfl
    by_cases hk1 : k.val + 1 < sd.M
    · have hr1 : r + 1 = sd.M * (r / sd.M) + (k.val + 1) := by omega
      have hmod1 : (r + 1) % sd.M = k.val + 1 := by rw [hr1, Nat.mul_add_mod, Nat.mod_eq_of_lt hk1]
      have hdiv1 : (r + 1) / sd.M = r / sd.M := by
        rw [hr1, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hk1, add_zero]
      have hsgn1 : sweepSgn sd (r + 1) = sweepSgn sd r := by simp [sweepSgn, hdiv1]
      have hcast1 : (⟨(r + 1) % sd.M, Nat.mod_lt (r + 1) hMpos⟩ : Fin sd.M).castSucc = k.succ :=
        Fin.ext (by simp [hmod1])
      refine ⟨sd.u k.succ - sd.s j, ?_, fun hjk ↦ ?_, fun hjk ↦ ?_⟩
      · rw [hG_diff r, hG_diff (r + 1), hsgn1, hcast1]
        exact sweepSgn_mul_prod _ _ _ _ _ (sweepSgn_sq sd r)
      · rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hj1 : j.val + 1 ≤ k.val := Fin.lt_def.mp hlt
          have h1 := (sd.hlt_u j).trans_le
            (hu_mono.monotone (Fin.mk_le_mk.mpr hj1 : j.succ ≤ k.castSucc))
          exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr (h1.trans ((sd.hu_lt k).trans (sd.hlt_u k))))
        · let k₁ : Fin sd.M := ⟨k.val + 1, hk1⟩
          have h2 : sd.u k.succ < sd.s j := by
            rw [show k.succ = k₁.castSucc from Fin.ext rfl]
            exact (sd.hu_lt k₁).trans_le (sd.hs_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
          exact mul_pos_of_neg_of_neg (sub_neg.mpr (((sd.hu_lt k).trans (sd.hlt_u k)).trans h2))
            (sub_neg.mpr h2)
      · rcases hjk with rfl
        exact mul_neg_of_neg_of_pos (sub_neg.mpr (sd.hu_lt k)) (sub_pos.mpr (sd.hlt_u k))
    · have hkM' : k.val = sd.M - 1 := by omega
      have hr1 : r + 1 = (r / sd.M + 1) * sd.M := by
        rw [add_mul, one_mul, mul_comm (r / sd.M) sd.M]; omega
      have hmod1 : (r + 1) % sd.M = 0 := by rw [hr1, Nat.mul_mod_left]
      have hdiv1 : (r + 1) / sd.M = r / sd.M + 1 := by rw [hr1, Nat.mul_div_left _ hMpos]
      have hsgn1 : sweepSgn sd (r + 1) = -sweepSgn sd r := by
        rw [sweepSgn, sweepSgn, hdiv1]
        rcases Nat.mod_two_eq_zero_or_one (r / sd.M) with h | h <;> simp [h, Nat.add_mod]
      let z : Fin sd.M := ⟨0, hMpos⟩
      have hcast1 : (⟨(r + 1) % sd.M, Nat.mod_lt (r + 1) hMpos⟩ : Fin sd.M).castSucc =
          z.castSucc := Fin.ext (by simp [hmod1, z])
      have hb_pos : 0 < sd.s j - sd.u z.castSucc := sub_pos.mpr
        ((hu_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.val))).trans_lt (sd.hu_lt j))
      refine ⟨sd.s j - sd.u z.castSucc, ?_, fun hjk ↦ ?_, fun hjk ↦ ?_⟩
      · rw [hG_diff r, hG_diff (r + 1), hsgn1, hcast1,
          show sd.s j - sd.u z.castSucc = -(sd.u z.castSucc - sd.s j) by ring,
          show -sweepSgn sd r * ((p.1 - q.1) * (sd.u z.castSucc - sd.s j)) =
            sweepSgn sd r * ((p.1 - q.1) * -(sd.u z.castSucc - sd.s j)) by ring]
        exact sweepSgn_mul_prod _ _ _ _ _ (sweepSgn_sq sd r)
      · have hj2 := j.isLt; have hlt : j < k := lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) hjk
        exact mul_pos (sub_pos.mpr ((sd.hlt_u j).trans_le
          (hu_mono.monotone (Fin.mk_le_mk.mpr (by omega))))) hb_pos
      · rcases hjk with rfl; exact mul_neg_of_neg_of_pos (sub_neg.mpr (sd.hu_lt k)) hb_pos
  obtain ⟨b, hprod, hb_ne, hb_eq⟩ := hex_b
  have hpos_iff : ∀ a₁ b₁ a₂ b₂ : ℝ, 0 < (a₁ - b₁) * (a₂ - b₂) → (a₁ < b₁ ↔ a₂ < b₂) :=
    fun _ _ _ _ h ↦ by rcases mul_pos_iff.mp h with ⟨_, _⟩ | ⟨_,
      _⟩ <;> constructor <;> intro <;> linarith
  have hneg_iff : ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ - b₁) * (a₂ - b₂) < 0 → (a₁ < b₁ ↔ ¬ (a₂ < b₂)) :=
    fun _ _ _ _ h ↦ by rcases mul_neg_iff.mp h with ⟨_, _⟩ | ⟨_,
      _⟩ <;> constructor <;> intro <;> linarith
  refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
  · have hjk := hval_ne.mp hne; have h1 := hpos_iff _ _ _ _ (hGV_pos hjk)
    exact ⟨h1, (hpos_iff _ _ _ _ (hprod ▸ mul_pos hp1sq_pos (hb_ne hjk))).symm.trans h1⟩
  · have hjk : j = k := by_contra fun h ↦ (hval_ne.mpr h) heq
    exact hneg_iff _ _ _ _ (hprod ▸ mul_neg_of_pos_of_neg hp1sq_pos (hb_eq hjk))

/-! ### Block reversals, crossing widths, and the key gap lemma -/

private lemma card_fin_Ico (N lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ lo ≤ i.val ∧ i.val < hi)).card = hi - lo := by
  classical
  have hadd : lo + (hi - lo) = hi := Nat.add_sub_of_le hlo
  rw [← Finset.card_range (hi - lo)]
  refine Eq.symm (Finset.card_bij (s := Finset.range (hi - lo))
    (t := Finset.univ.filter (fun i : Fin N ↦ lo ≤ i.val ∧ i.val < hi))
    (fun x hx ↦ ⟨lo + x, by have := Finset.mem_range.mp hx; omega⟩)
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have hx' := Finset.mem_range.mp hx; dsimp; omega⟩)
    (fun x₁ _ x₂ _ h ↦ by have := Fin.mk.inj h; omega)
    (fun i hi' ↦ ?_))
  have hi2 := (Finset.mem_filter.mp hi').2
  exact ⟨i.val - lo, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩

private noncomputable def sweepPi {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (r : ℕ) : Fin (2 * m) ≃ Q :=
  rankEquiv Q (sweepG sd r) (sweepG_injOn sd hx r) hQ

private noncomputable def sweepSigma {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (r : ℕ) :
    Equiv.Perm (Fin (2 * m)) :=
  (sweepPi sd hx hQ r).trans (sweepPi sd hx hQ (r + 1)).symm

private noncomputable def sweepB {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) : ℝ :=
  sweepVal sd r (sweepPi sd hx hQ r i).val

private lemma sweepB_mono {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (r : ℕ) :
    Monotone (sweepB sd hx hQ r) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    have hne : sweepVal sd r (sweepPi sd hx hQ r i).val ≠
        sweepVal sd r (sweepPi sd hx hQ r j).val := ne_of_gt (not_le.mp hgt)
    have hpne : (sweepPi sd hx hQ r i).val ≠ (sweepPi sd hx hQ r j).val :=
      Subtype.coe_ne_coe.mpr ((sweepPi sd hx hQ r).injective.ne hlt.ne)
    have hltG := (rankEquiv_lt_iff Q (sweepG sd r) (sweepG_injOn sd hx r) hQ i j).mp hlt
    exact lt_asymm (not_le.mp hgt)
      (((sweepG_step_lt sd hx r (sweepPi sd hx hQ r i).property
        (sweepPi sd hx hQ r j).property hpne).1 hne).1.mp hltG)

private lemma sweepB_not_const {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) (r : ℕ) :
    ¬ ∀ i j : Fin (2 * m), sweepB sd hx hQ r i = sweepB sd hx hQ r j := by
  intro hconst
  have hm : 2 ≤ m := by have := three_le_card_of_not_collinear hnc; omega
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  apply hnc; rw [collinear_iff_exists_normal]
  let k : Fin sd.M := ⟨r % sd.M, Nat.mod_lt r (by have := sd.hM; omega)⟩
  have hval : ∀ p ∈ Q, sweepVal sd r p = sweepB sd hx hQ r i0 := fun p hp ↦ by
    have h := hconst ((sweepPi sd hx hQ r).symm ⟨p, hp⟩) i0
    simp only [sweepB, Equiv.apply_symm_apply] at h; exact h
  dsimp [sweepVal, sweepSgn] at hval
  split_ifs at hval
  · exact ⟨(sd.s k, 1), by simp, sweepB sd hx hQ r i0, fun p hp ↦ by simpa using hval p hp⟩
  · exact ⟨(sd.s k, 1), by simp, -sweepB sd hx hQ r i0, fun p hp ↦ by linarith [hval p hp]⟩

private noncomputable def sweepBlk {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) : Finset (Fin (2 * m)) := by
  classical exact Finset.univ.filter (fun j : Fin (2 * m) ↦ sweepB sd hx hQ r j =
    sweepB sd hx hQ r i)

private noncomputable def blkStart {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) : ℕ :=
  ((sweepBlk sd hx hQ r i).min'
    (by classical exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)).val

private noncomputable def blkEnd {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) : ℕ :=
  ((sweepBlk sd hx hQ r i).max'
    (by classical exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)).val

private lemma blkStart_le {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) : blkStart sd hx hQ r i ≤ i.val := by
  classical exact Fin.le_def.mp ((sweepBlk sd hx hQ r i).min'_le i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))

private lemma le_blkEnd {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) : i.val ≤ blkEnd sd hx hQ r i := by
  classical exact Fin.le_def.mp ((sweepBlk sd hx hQ r i).le_max' i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))

private lemma blkEnd_lt {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) : blkEnd sd hx hQ r i < 2 * m :=
  ((sweepBlk sd hx hQ r i).max' _).isLt

private lemma sweepB_eq_iff_mem_blk {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i j : Fin (2 * m)) :
    sweepB sd hx hQ r j = sweepB sd hx hQ r i ↔
      blkStart sd hx hQ r i ≤ j.val ∧ j.val ≤ blkEnd sd hx hQ r i := by
  classical
  have hS : (sweepBlk sd hx hQ r i).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  constructor
  · intro hj
    exact ⟨Fin.le_def.mp ((sweepBlk sd hx hQ r i).min'_le j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)),
      Fin.le_def.mp ((sweepBlk sd hx hQ r i).le_max' j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))⟩
  · rintro ⟨h1, h2⟩
    have hmin : sweepB sd hx hQ r ((sweepBlk sd hx hQ r i).min' hS) = sweepB sd hx hQ r i :=
      (Finset.mem_filter.mp ((sweepBlk sd hx hQ r i).min'_mem hS)).2
    have hmax : sweepB sd hx hQ r ((sweepBlk sd hx hQ r i).max' hS) = sweepB sd hx hQ r i :=
      (Finset.mem_filter.mp ((sweepBlk sd hx hQ r i).max'_mem hS)).2
    have hmin_le : (sweepBlk sd hx hQ r i).min' hS ≤ j := Fin.le_def.mpr h1
    have hj_le_max : j ≤ (sweepBlk sd hx hQ r i).max' hS := Fin.le_def.mpr h2
    have hle1 : sweepB sd hx hQ r i ≤ sweepB sd hx hQ r j := by
      calc sweepB sd hx hQ r i
          = sweepB sd hx hQ r ((sweepBlk sd hx hQ r i).min' hS) := hmin.symm
        _ ≤ sweepB sd hx hQ r j := sweepB_mono sd hx hQ r hmin_le
    have hle2 : sweepB sd hx hQ r j ≤ sweepB sd hx hQ r i := by
      calc sweepB sd hx hQ r j
          ≤ sweepB sd hx hQ r ((sweepBlk sd hx hQ r i).max' hS) := sweepB_mono sd hx hQ r hj_le_max
        _ = sweepB sd hx hQ r i := hmax
    exact le_antisymm hle2 hle1

private lemma blk_congr {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) {i j : Fin (2 * m)} (h : sweepB sd hx hQ r j = sweepB sd hx hQ r i) :
    blkStart sd hx hQ r j = blkStart sd hx hQ r i ∧
      blkEnd sd hx hQ r j = blkEnd sd hx hQ r i := by
  classical
  have hS : sweepBlk sd hx hQ r j = sweepBlk sd hx hQ r i := by ext x; simp [sweepBlk, h]
  simp only [blkStart, blkEnd, hS, and_self]

private lemma sweepSigma_val {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) :
    (sweepSigma sd hx hQ r i).val = blkStart sd hx hQ r i + blkEnd sd hx hQ r i - i.val := by
  classical
  let σ := sweepSigma sd hx hQ r
  have hico := card_fin_Ico (2 * m) 0 (σ i).val (Nat.zero_le _) (σ i).isLt.le
  rw [Nat.sub_zero] at hico
  have hcard_lt : (Finset.univ.filter (fun j : Fin (2 * m) ↦ σ j < σ i)).card = (σ i).val := by
    rw [← hico]
    exact Finset.card_bij
      (s := Finset.univ.filter (fun j : Fin (2 * m) ↦ σ j < σ i))
      (t := Finset.univ.filter (fun k : Fin (2 * m) ↦ 0 ≤ k.val ∧ k.val < (σ i).val))
      (fun j _ ↦ σ j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _,
        (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun k hk ↦ ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp only [Equiv.apply_symm_apply]; exact Fin.lt_def.mpr (Finset.mem_filter.mp hk).2.2⟩,
        σ.apply_symm_apply k⟩)
  have ha := blkStart_le sd hx hQ r i
  have hb := le_blkEnd sd hx hQ r i
  have hbm := blkEnd_lt sd hx hQ r i
  have hlt_iff : ∀ j : Fin (2 * m), σ j < σ i ↔
      (0 ≤ j.val ∧ j.val < blkStart sd hx hQ r i) ∨
      (i.val + 1 ≤ j.val ∧ j.val < blkEnd sd hx hQ r i + 1) := by
    intro j
    have hij : σ j < σ i ↔ sweepG sd (r + 1) (sweepPi sd hx hQ r j).val <
        sweepG sd (r + 1) (sweepPi sd hx hQ r i).val := by
      have h1 := rankEquiv_lt_iff Q (sweepG sd (r + 1)) (sweepG_injOn sd hx (r + 1)) hQ
        (σ j) (σ i)
      have hlj : (rankEquiv Q (sweepG sd (r + 1)) (sweepG_injOn sd hx (r + 1)) hQ (σ j)).val =
          (sweepPi sd hx hQ r j).val := by
        change (sweepPi sd hx hQ (r + 1) ((sweepPi sd hx hQ (r +
          1)).symm (sweepPi sd hx hQ r j))).val = _
        rw [Equiv.apply_symm_apply]
      have hli : (rankEquiv Q (sweepG sd (r + 1)) (sweepG_injOn sd hx (r + 1)) hQ (σ i)).val =
          (sweepPi sd hx hQ r i).val := by
        change (sweepPi sd hx hQ (r + 1) ((sweepPi sd hx hQ (r +
          1)).symm (sweepPi sd hx hQ r i))).val = _
        rw [Equiv.apply_symm_apply]
      rwa [hlj, hli] at h1
    rcases lt_trichotomy j i with hji | rfl | hij'
    · have hpne : (sweepPi sd hx hQ r j).val ≠ (sweepPi sd hx hQ r i).val :=
        Subtype.coe_ne_coe.mpr ((sweepPi sd hx hQ r).injective.ne hji.ne)
      have hGji := (rankEquiv_lt_iff Q (sweepG sd r) (sweepG_injOn sd hx r) hQ j i).mp hji
      by_cases hBeq : sweepB sd hx hQ r j = sweepB sd hx hQ r i
      · have hnot := ((sweepG_step_lt sd hx r (sweepPi sd hx hQ r j).property
          (sweepPi sd hx hQ r i).property hpne).2 hBeq).mp hGji
        have hle_sig : (σ i).val ≤ (σ j).val := Fin.not_lt.mp (fun h ↦ hnot (hij.mp h))
        have hmem := (sweepB_eq_iff_mem_blk sd hx hQ r i j).mp hBeq
        have hjlt : j.val < i.val := hji
        have hnsig : ¬ σ j < σ i := fun h ↦ absurd (Fin.lt_def.mp h) (by omega)
        simp only [hnsig, false_iff, not_or, not_and, not_lt]
        exact ⟨fun _ ↦ hmem.1, fun _ ↦ by omega⟩
      · have hstep := (sweepG_step_lt sd hx r (sweepPi sd hx hQ r j).property
          (sweepPi sd hx hQ r i).property hpne).1 hBeq
        have hlt_sig : σ j < σ i := hij.mpr (hstep.2.mpr (hstep.1.mp hGji))
        have hnmem : ¬ (blkStart sd hx hQ r i ≤ j.val ∧ j.val ≤ blkEnd sd hx hQ r i) :=
          mt (sweepB_eq_iff_mem_blk sd hx hQ r i j).mpr hBeq
        have hjlt : j.val < i.val := hji
        simp only [hlt_sig, true_iff]
        left; exact ⟨Nat.zero_le _, by omega⟩
    · simp only [lt_self_iff_false, false_iff, not_or, not_and, not_lt]; omega
    · have hpne : (sweepPi sd hx hQ r i).val ≠ (sweepPi sd hx hQ r j).val :=
        Subtype.coe_ne_coe.mpr ((sweepPi sd hx hQ r).injective.ne hij'.ne)
      have hGij := (rankEquiv_lt_iff Q (sweepG sd r) (sweepG_injOn sd hx r) hQ i j).mp hij'
      by_cases hBeq : sweepB sd hx hQ r j = sweepB sd hx hQ r i
      · have hrev := (sweepG_step_lt sd hx r (sweepPi sd hx hQ r i).property
          (sweepPi sd hx hQ r j).property hpne).2 hBeq.symm
        have hG1 : sweepG sd (r + 1) (sweepPi sd hx hQ r j).val <
            sweepG sd (r + 1) (sweepPi sd hx hQ r i).val :=
          lt_of_le_of_ne (not_lt.mp (hrev.mp hGij)) (fun h ↦ hpne
            (sweepG_injOn sd hx (r +
                1) (sweepPi sd hx hQ r i).property (sweepPi sd hx hQ r j).property h.symm))
        have hlt_sig : σ j < σ i := hij.mpr hG1
        have hmem := (sweepB_eq_iff_mem_blk sd hx hQ r i j).mp hBeq
        have hilt : i.val < j.val := hij'
        simp only [hlt_sig, true_iff]
        right; exact ⟨by omega, by omega⟩
      · have hstep := (sweepG_step_lt sd hx r (sweepPi sd hx hQ r i).property
          (sweepPi sd hx hQ r j).property hpne).1 (Ne.symm hBeq)
        have hnot := lt_asymm (hstep.2.mpr (hstep.1.mp hGij))
        have hnsig : ¬ σ j < σ i := fun h ↦ hnot (hij.mp h)
        have hnmem : ¬ (blkStart sd hx hQ r i ≤ j.val ∧ j.val ≤ blkEnd sd hx hQ r i) :=
          mt (sweepB_eq_iff_mem_blk sd hx hQ r i j).mpr hBeq
        have hilt : i.val < j.val := hij'
        simp only [hnsig, false_iff, not_or, not_and, not_lt]
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hsplit : (Finset.univ.filter (fun j : Fin (2 * m) ↦ σ j < σ i)) =
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ 0 ≤ j.val ∧ j.val < blkStart sd hx hQ r i)) ∪
      (Finset.univ.filter (fun j : Fin (2 * m) ↦
        i.val + 1 ≤ j.val ∧ j.val < blkEnd sd hx hQ r i + 1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]; exact hlt_iff j
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ 0 ≤ j.val ∧ j.val < blkStart sd hx hQ r i))
      (Finset.univ.filter (fun j : Fin (2 * m) ↦
        i.val + 1 ≤ j.val ∧ j.val < blkEnd sd hx hQ r i + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
  rw [← hcard_lt, hsplit, Finset.card_union_of_disjoint hdisj,
    card_fin_Ico _ 0 _ (by omega) (by omega), card_fin_Ico _ (i.val + 1) _ (by omega) (by omega)]
  omega

private lemma sweepPi_add_M {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) :
    (sweepPi sd hx hQ (r + sd.M) i).val =
        (sweepPi sd hx hQ r ⟨2 * m - 1 - i.val, by omega⟩).val := by
  have hneg : Set.InjOn (fun p ↦ -sweepG sd r p) (Q : Set (ℝ × ℝ)) := fun p hp q hq heq ↦
    sweepG_injOn sd hx r hp hq (neg_inj.mp heq)
  have hcongr : (sweepPi sd hx hQ (r + sd.M) i).val =
      (rankEquiv Q (fun p ↦ -sweepG sd r p) hneg hQ i).val := by
    apply ptRank_injOn Q (fun p ↦ -sweepG sd r p) hneg
      (sweepPi sd hx hQ (r +
          sd.M) i).property (rankEquiv Q (fun p ↦ -sweepG sd r p) hneg hQ i).property
    have h1 : ptRank Q (fun p ↦ -sweepG sd r p) (sweepPi sd hx hQ (r + sd.M) i).val =
        ptRank Q (sweepG sd (r + sd.M)) (sweepPi sd hx hQ (r + sd.M) i).val :=
      ptRank_congr (fun p _ ↦ (sweepG_add_M sd r p).symm) (sweepPi sd hx hQ (r + sd.M) i).property
    dsimp [sweepPi] at h1 ⊢
    rw [h1, ptRank_rankEquiv Q (sweepG sd (r + sd.M)) (sweepG_injOn sd hx (r + sd.M)) hQ i,
      ptRank_rankEquiv Q (fun p ↦ -sweepG sd r p) hneg hQ i]
  exact hcongr.trans (rankEquiv_neg Q (sweepG sd r) (sweepG_injOn sd hx r) hneg hQ i)

private def isCrossing {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (r : ℕ) : Prop :=
  ∃ i : Fin (2 * m), i.val < m ∧ m ≤ (sweepSigma sd hx hQ r i).val

private noncomputable def crossingWidth {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (r : ℕ) : ℕ := by
  classical exact (Finset.univ.filter (fun i : Fin (2 * m) ↦
    i.val < m ∧ m ≤ (sweepSigma sd hx hQ r i).val)).card

private lemma isCrossing_iff_width_pos {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (r : ℕ) :
    isCrossing sd hx hQ r ↔ 0 < crossingWidth sd hx hQ r := by
  classical
  dsimp [crossingWidth, isCrossing]
  rw [Finset.card_pos]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩⟩

private lemma sweepSigma_add_M {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) :
    (sweepSigma sd hx hQ (r + sd.M) i).val =
      2 * m - 1 - (sweepSigma sd hx hQ r ⟨2 * m - 1 - i.val, by omega⟩).val := by
  let rev : Fin (2 * m) → Fin (2 * m) := fun x ↦ ⟨2 * m - 1 - x.val, by omega⟩
  have hrev_val : ∀ x : Fin (2 * m), (rev x).val = 2 * m - 1 - x.val := fun _ ↦ rfl
  have h1 : sweepPi sd hx hQ (r + 1 + sd.M) (rev (sweepSigma sd hx hQ r (rev i))) =
      sweepPi sd hx hQ (r + sd.M) i := by
    ext1; rw [sweepPi_add_M, sweepPi_add_M]
    have hsig2 := (sweepSigma sd hx hQ r (rev i)).isLt
    have hrev2 : (⟨2 * m - 1 - (rev (sweepSigma sd hx hQ r (rev i))).val, by omega⟩ :
        Fin (2 * m)) = sweepSigma sd hx hQ r (rev i) := by
      ext1; dsimp; rw [hrev_val]; omega
    rw [hrev2]; change (sweepPi sd hx hQ (r + 1) (sweepSigma sd hx hQ r (rev i))).val =
      (sweepPi sd hx hQ r ⟨2 * m - 1 - i.val, _⟩).val
    simp only [sweepSigma, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
  have h2 : sweepSigma sd hx hQ (r + sd.M) i = rev (sweepSigma sd hx hQ r (rev i)) := by
    rw [sweepSigma, Equiv.trans_apply, Equiv.symm_apply_eq, show r + sd.M + 1 =
      r + 1 + sd.M by ring]
    exact h1.symm
  rw [h2, hrev_val]

private lemma sweepSigma_invol {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (r : ℕ) (i : Fin (2 * m)) :
    sweepSigma sd hx hQ r (sweepSigma sd hx hQ r i) = i := by
  have h1 : (sweepSigma sd hx hQ r i).val = blkStart sd hx hQ r i + blkEnd sd hx hQ r i - i.val :=
    sweepSigma_val sd hx hQ r i
  have hBeq : sweepB sd hx hQ r (sweepSigma sd hx hQ r i) = sweepB sd hx hQ r i := by
    have ha := blkStart_le sd hx hQ r i
    have hb := le_blkEnd sd hx hQ r i
    exact (sweepB_eq_iff_mem_blk sd hx hQ r i (sweepSigma sd hx hQ r i)).mpr
      ⟨by omega, by omega⟩
  obtain ⟨ha_eq, hb_eq⟩ := blk_congr sd hx hQ r hBeq
  have h2 := sweepSigma_val sd hx hQ r (sweepSigma sd hx hQ r i)
  have ha := blkStart_le sd hx hQ r i
  have hb := le_blkEnd sd hx hQ r i
  exact Fin.ext (by rw [h2, ha_eq, hb_eq, h1]; omega)

private lemma crossingWidth_add_M {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (r : ℕ) :
    crossingWidth sd hx hQ (r + sd.M) = crossingWidth sd hx hQ r := by
  classical
  let rev : Fin (2 * m) → Fin (2 * m) := fun x ↦ ⟨2 * m - 1 - x.val, by omega⟩
  have hrev_val : ∀ x : Fin (2 * m), (rev x).val = 2 * m - 1 - x.val := fun _ ↦ rfl
  have hinv := sweepSigma_invol sd hx hQ r
  refine Finset.card_bij (fun (i : Fin (2 * m)) _ ↦ sweepSigma sd hx hQ r (rev i)) ?_ ?_ ?_
  · intro i hi
    have hi2 := i.isLt; have hi' := (Finset.mem_filter.mp hi).2; have hsig :=
      sweepSigma_add_M sd hx hQ r i
    have hsig_val : (sweepSigma sd hx hQ r (rev i)).val =
        (sweepSigma sd hx hQ r ⟨2 * m - 1 - i.val, by omega⟩).val := rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hinv, hrev_val]; omega⟩
  · intro i₁ _ i₂ _ h
    have h1 := congrArg (sweepSigma sd hx hQ r) h; rw [hinv, hinv] at h1
    ext1; have := congrArg Fin.val h1; rw [hrev_val, hrev_val] at this; omega
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    let k := sweepSigma sd hx hQ r j; let i : Fin (2 * m) := rev k
    have hrev : rev i = k := by ext1; dsimp [i]; rw [hrev_val, hrev_val]; have := k.isLt; omega
    have hk : sweepSigma sd hx hQ r k = j := hinv j
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrev_val]; omega, ?_⟩, by rw [hrev,
      hk]⟩
    have hsig := sweepSigma_add_M sd hx hQ r i
    change (sweepSigma sd hx hQ (r + sd.M) i).val =
      2 * m - 1 - (sweepSigma sd hx hQ r (rev i)).val at hsig
    rw [hrev, hk] at hsig; omega

private lemma isCrossing_add_M {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (r : ℕ) :
    isCrossing sd hx hQ (r + sd.M) ↔ isCrossing sd hx hQ r := by
  rw [isCrossing_iff_width_pos, crossingWidth_add_M, ← isCrossing_iff_width_pos]

private lemma isCrossing_iff_sweepB_eq {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (hm : 2 ≤ m) (r : ℕ) :
    isCrossing sd hx hQ r ↔
      sweepB sd hx hQ r ⟨m - 1, by omega⟩ = sweepB sd hx hQ r ⟨m, by omega⟩ := by
  let im1 : Fin (2 * m) := ⟨m - 1, by omega⟩; let im : Fin (2 * m) := ⟨m, by omega⟩
  have him1 : im1.val = m - 1 := rfl; have him : im.val = m := rfl
  constructor
  · rintro ⟨i, him_i, hsig⟩; have hi2 := i.isLt; rw [sweepSigma_val] at hsig
    have ha := blkStart_le sd hx hQ r i; have hb := le_blkEnd sd hx hQ r i
    exact ((sweepB_eq_iff_mem_blk sd hx hQ r i im1).mpr ⟨by omega, by omega⟩).trans
      ((sweepB_eq_iff_mem_blk sd hx hQ r i im).mpr ⟨by omega, by omega⟩).symm
  · intro heq; have hm_blk := (sweepB_eq_iff_mem_blk sd hx hQ r im1 im).mp heq.symm
    rw [him] at hm_blk
    have ha : blkStart sd hx hQ r im1 ≤ m - 1 := him1 ▸ blkStart_le sd hx hQ r im1
    have hb : m ≤ blkEnd sd hx hQ r im1 := hm_blk.2
    let ia : Fin (2 * m) := ⟨blkStart sd hx hQ r im1, by omega⟩
    have hBeq_a : sweepB sd hx hQ r ia = sweepB sd hx hQ r im1 :=
      (sweepB_eq_iff_mem_blk sd hx hQ r im1 ia).mpr
        ⟨le_rfl, ha.trans (him1 ▸ le_blkEnd sd hx hQ r im1)⟩
    obtain ⟨ha_eq, hb_eq⟩ := blk_congr sd hx hQ r hBeq_a
    refine ⟨ia, by dsimp [ia]; omega, ?_⟩
    rw [sweepSigma_val, ha_eq, hb_eq]
    exact (by omega :
      m ≤ blkStart sd hx hQ r im1 + blkEnd sd hx hQ r im1 - blkStart sd hx hQ r im1)

private lemma crossingWidth_props {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (hm : 2 ≤ m) (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) (r : ℕ) :
    crossingWidth sd hx hQ r ≤ m - 1 ∧
    (isCrossing sd hx hQ r →
      let a := blkStart sd hx hQ r ⟨m - 1, by omega⟩
      let b := blkEnd sd hx hQ r ⟨m - 1, by omega⟩
      a < m ∧ m ≤ b ∧ crossingWidth sd hx hQ r ≤ m - a ∧ crossingWidth sd hx hQ r ≤ b - m + 1) := by
  classical
  let im1 : Fin (2 * m) := ⟨m - 1, by omega⟩; let im : Fin (2 * m) := ⟨m, by omega⟩
  have him1 : im1.val = m - 1 := rfl; have him : im.val = m := rfl
  let a := blkStart sd hx hQ r im1; let b := blkEnd sd hx hQ r im1
  have ha_le : a ≤ m - 1 := him1 ▸ blkStart_le sd hx hQ r im1
  have hb_lt : b < 2 * m := blkEnd_lt sd hx hQ r im1
  have hnot_full : ¬ (a = 0 ∧ b = 2 * m - 1) := by
    rintro ⟨ha, hb⟩; apply sweepB_not_const sd hx hQ hnc r; intro j₁ j₂
    exact ((sweepB_eq_iff_mem_blk sd hx hQ r im1 j₁).mpr
      ⟨by omega, by have := j₁.isLt; omega⟩).trans
      ((sweepB_eq_iff_mem_blk sd hx hQ r im1 j₂).mpr
        ⟨by omega, by have := j₂.isLt; omega⟩).symm
  by_cases hcross : isCrossing sd hx hQ r
  · have hBeq := (isCrossing_iff_sweepB_eq sd hx hQ hm r).mp hcross
    have hm_blk := (sweepB_eq_iff_mem_blk sd hx hQ r im1 im).mp hBeq.symm
    have hmb : m ≤ b := him ▸ hm_blk.2; have ham : a < m := by omega
    have hfilter_sub : ∀ i : Fin (2 * m), i.val < m ∧ m ≤ (sweepSigma sd hx hQ r i).val →
        a ≤ i.val ∧ i.val ≤ m - 1 ∧ m + i.val ≤ a + b := by
      intro i ⟨him_i, hsig⟩; rw [sweepSigma_val] at hsig
      have hai := blkStart_le sd hx hQ r i; have hbi := le_blkEnd sd hx hQ r i
      obtain ⟨ha_eq, hb_eq⟩ := blk_congr sd hx hQ r
        ((sweepB_eq_iff_mem_blk sd hx hQ r i im1).mpr ⟨by omega, by omega⟩)
      rw [← ha_eq, ← hb_eq] at hsig; omega
    have hw_le_ma : crossingWidth sd hx hQ r ≤ m - a := by
      rw [crossingWidth, ← card_fin_Ico (2 * m) a m (by omega) (by omega)]
      exact Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hfilter_sub i (Finset.mem_filter.mp hi).2).1,
          (Finset.mem_filter.mp hi).2.1⟩
    have hw_le_bm : crossingWidth sd hx hQ r ≤ b - m + 1 := by
      rw [crossingWidth, show b - m + 1 = a + b + 1 - m - a by omega,
        ← card_fin_Ico (2 * m) a (a + b + 1 - m) (by omega) (by omega)]
      exact Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfilter_sub i (Finset.mem_filter.mp hi).2).1, by
          have := (hfilter_sub i (Finset.mem_filter.mp hi).2).2.2; omega⟩
    exact ⟨by omega, fun _ ↦ ⟨ham, hmb, hw_le_ma, hw_le_bm⟩⟩
  · have hw0 : crossingWidth sd hx hQ r = 0 := by_contra fun hne ↦
      hcross ((isCrossing_iff_width_pos sd hx hQ r).mpr (Nat.pos_of_ne_zero hne))
    exact ⟨by omega, fun h ↦ False.elim (hcross h)⟩

private lemma exists_nat_step_false (P : ℕ → Prop) (a b : ℕ) (hab : a ≤ b)
    (ha : P a) (hb : ¬ P b) : ∃ r, a ≤ r ∧ r < b ∧ P r ∧ ¬ P (r + 1) := by
  have haux : ∀ k : ℕ, P a → ¬ P (a + k) → ∃ r, a ≤ r ∧ r < a + k ∧ P r ∧ ¬ P (r + 1) := by
    intro k; induction k with
    | zero => intro h1 h2; exact False.elim (h2 h1)
    | succ k ih =>
      intro h1 h2
      by_cases hk : P (a + k)
      · exact ⟨a + k, by omega, by omega, hk, h2⟩
      · obtain ⟨r, hr1, hr2, hpr, hnpr⟩ := ih h1 hk; exact ⟨r, hr1, by omega, hpr, hnpr⟩
  obtain ⟨r, hr1, hr2, hpr, hnpr⟩ := haux (b - a) ha (by rwa [show a + (b - a) = b by omega])
  exact ⟨r, hr1, by omega, hpr, hnpr⟩

private noncomputable def crossingFinset {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) : Finset ℕ :=
  by classical exact (Finset.range sd.M).filter (isCrossing sd hx hQ)

private lemma mem_crossingFinset_iff {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (r : ℕ) :
    r ∈ crossingFinset sd hx hQ ↔ r < sd.M ∧ isCrossing sd hx hQ r := by
  classical
  dsimp [crossingFinset]
  rw [Finset.mem_filter, Finset.mem_range]

private lemma m_le_sum_crossingWidth {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) :
    m ≤ ∑ r ∈ crossingFinset sd hx hQ, crossingWidth sd hx hQ r := by
  classical
  have hsum_all : (∑ r ∈ Finset.range sd.M, crossingWidth sd hx hQ r) =
      ∑ r ∈ crossingFinset sd hx hQ, crossingWidth sd hx hQ r := by
    have hfilt : crossingFinset sd hx hQ =
        (Finset.range sd.M).filter (isCrossing sd hx hQ) := by
      dsimp [crossingFinset]
    rw [hfilt, ← Finset.sum_filter_add_sum_filter_not (Finset.range sd.M) (isCrossing sd hx hQ)]
    have hzero : ∑ r ∈ (Finset.range sd.M).filter (fun r ↦ ¬ isCrossing sd hx hQ r),
        crossingWidth sd hx hQ r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by_contra fun hne ↦
        (Finset.mem_filter.mp hr).2
          ((isCrossing_iff_width_pos sd hx hQ r).mpr (Nat.pos_of_ne_zero hne))
    rw [hzero, add_zero]
  rw [← hsum_all]
  let S := (Finset.range sd.M).sigma (fun r ↦ Finset.univ.filter (fun i : Fin (2 * m) ↦
    i.val < m ∧ m ≤ (sweepSigma sd hx hQ r i).val))
  have hScard : S.card = ∑ r ∈ Finset.range sd.M, crossingWidth sd hx hQ r :=
    Finset.card_sigma (s := Finset.range sd.M)
      (t := fun r ↦ Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m ∧
        m ≤ (sweepSigma sd hx hQ r i).val))
  have hTcard : (Finset.univ.filter (fun i₀ : Fin (2 * m) ↦ 0 ≤ i₀.val ∧ i₀.val < m)).card = m := by
    have h := card_fin_Ico (2 * m) 0 m (Nat.zero_le m) (by omega); rwa [Nat.sub_zero] at h
  calc m = (Finset.univ.filter (fun i₀ : Fin (2 * m) ↦ 0 ≤ i₀.val ∧ i₀.val < m)).card := hTcard.symm
    _ ≤ S.card := by
      refine Finset.card_le_card_of_surjOn
        (fun ⟨r, i⟩ ↦ (sweepPi sd hx hQ 0).symm (sweepPi sd hx hQ r i)) ?_
      intro i₀ hi₀; have hi₀_lt : i₀.val < m := (Finset.mem_filter.mp hi₀).2.2
      let q := sweepPi sd hx hQ 0 i₀; let P : ℕ → Prop :=
        fun r ↦ m ≤ ((sweepPi sd hx hQ r).symm q).val
      have hPM : P sd.M := by
        dsimp [P]
        have hpiM : sweepPi sd hx hQ sd.M ⟨2 * m - 1 - i₀.val, by omega⟩ = q := by
          apply Subtype.ext
          rw [show sd.M = 0 + sd.M by ring, sweepPi_add_M]
          have hidx_eq : (⟨2 * m - 1 - (2 * m - 1 - i₀.val), by omega⟩ : Fin (2 * m)) = i₀ :=
            Fin.ext (by dsimp; omega)
          exact congrArg (fun k ↦ (sweepPi sd hx hQ 0 k).val) hidx_eq
        rw [(sweepPi sd hx hQ sd.M).symm_apply_eq.mpr hpiM.symm]
        have him_le : m ≤ 2 * m - 1 - i₀.val := by omega
        exact him_le
      have hP0 : ¬ P 0 := by dsimp [P, q]; simp [hi₀_lt]
      obtain ⟨r, _, hrM, hnr, hr1⟩ :=
        exists_nat_step_false (fun r ↦ ¬ P r) 0 sd.M (Nat.zero_le _) hP0 (not_not.mpr hPM)
      rw [not_not] at hr1
      let pos := (sweepPi sd hx hQ r).symm q
      have hsig : sweepSigma sd hx hQ r pos = (sweepPi sd hx hQ (r + 1)).symm q := by
        dsimp [sweepSigma, pos]; simp
      exact ⟨⟨r, pos⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hrM,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hnr, hsig ▸ hr1⟩⟩), by simp [pos, q]⟩
    _ = ∑ r ∈ Finset.range sd.M, crossingWidth sd hx hQ r := hScard

private lemma two_le_card_crossing {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (hm : 2 ≤ m) (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) :
    2 ≤ (crossingFinset sd hx hQ).card := by
  classical
  have hsum : m ≤ ∑ r ∈ crossingFinset sd hx hQ, crossingWidth sd hx hQ r :=
    m_le_sum_crossingWidth sd hx hQ
  by_contra hlt; have hle : (crossingFinset sd hx hQ).card ≤ 1 := by omega
  rcases (crossingFinset sd hx hQ).eq_empty_or_nonempty with h0 | ⟨r₀, hr₀⟩
  · rw [h0, Finset.sum_empty] at hsum; omega
  · have hsum1 : ∑ r ∈ crossingFinset sd hx hQ, crossingWidth sd hx hQ r ≤
        crossingWidth sd hx hQ r₀ :=
      (Finset.sum_le_sum_of_subset fun r hr ↦
        Finset.mem_singleton.mpr (Finset.card_le_one.mp hle r hr r₀ hr₀)).trans (by simp)
    have hw := (crossingWidth_props sd hx hQ hm hnc r₀).1; omega

/-! ### Inversions, barrier propagation, and the gap lemma -/

private noncomputable def sweepA {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (c r p : ℕ) : ℕ :=
  if hp : p < 2 * m then ((sweepPi sd hx hQ c).symm (sweepPi sd hx hQ r ⟨p, hp⟩)).val else p

private noncomputable def sweepBar {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (c r p : ℕ) : Prop :=
  sweepA sd hx hQ c r p < sweepA sd hx hQ c r (p - 1)

private lemma not_sweepBar_zero {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (c r : ℕ) :
    ¬ sweepBar sd hx hQ c r 0 := by
  dsimp [sweepBar]; exact lt_irrefl _

private lemma not_sweepBar_two_mul {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (hm : 1 ≤ m) (c r : ℕ) :
    ¬ sweepBar sd hx hQ c r (2 * m) := by
  dsimp [sweepBar, sweepA]
  rw [dite_eq_right (lt_irrefl (2 * m)),
    dite_eq_left (by omega : 2 * m - 1 < 2 * m)]
  have hlt := ((sweepPi sd hx hQ c).symm (sweepPi sd hx hQ r ⟨2 * m - 1, by omega⟩)).isLt
  omega

private noncomputable def maxPrefix (m : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact (((Finset.range (m + 1)).filter (fun ℓ ↦ ∀ d < ℓ, P d)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m),
      fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩⟩)

private lemma le_maxPrefix_iff (m : ℕ) (P : ℕ → Prop) (ℓ : ℕ) :
    ℓ ≤ maxPrefix m P ↔ ℓ ≤ m ∧ ∀ d < ℓ, P d := by
  classical
  let S := (Finset.range (m + 1)).filter (fun x ↦ ∀ d < x, P d)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m),
    fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩⟩
  change ℓ ≤ S.max' hS ↔ _
  exact ⟨fun hle ↦ have hm := Finset.mem_filter.mp (Finset.max'_mem S hS);
      ⟨hle.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)),
        fun d hd ↦ hm.2 d (hd.trans_le hle)⟩,
    fun ⟨_, hfor⟩ ↦ Finset.le_max' S ℓ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hfor⟩)⟩

private noncomputable def minHit (m : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  by_cases hm : 1 ≤ m
  · exact (((Finset.Icc 1 m).filter (fun d ↦ d = m ∨ P d)).min'
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, Or.inl rfl⟩⟩)
  · exact 1

private lemma minHit_spec (m : ℕ) (hm : 1 ≤ m) (P : ℕ → Prop) :
    1 ≤ minHit m P ∧ minHit m P ≤ m ∧ (minHit m P = m ∨ P (minHit m P)) := by
  classical
  let S := (Finset.Icc 1 m).filter (fun d ↦ d = m ∨ P d)
  have hS : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, Or.inl rfl⟩⟩
  have hdef : minHit m P = S.min' hS := by simp [minHit, hm, S]
  rw [hdef]
  have hmem := Finset.mem_filter.mp (Finset.min'_mem S hS)
  exact ⟨(Finset.mem_Icc.mp hmem.1).1, (Finset.mem_Icc.mp hmem.1).2, hmem.2⟩

private lemma minHit_le (m : ℕ) (hm : 1 ≤ m) (P : ℕ → Prop) (d : ℕ)
    (hd1 : 1 ≤ d) (hcond : d = m ∨ P d) : minHit m P ≤ d := by
  classical
  by_cases hdm : d ≤ m
  · let S := (Finset.Icc 1 m).filter (fun x ↦ x = m ∨ P x)
    have hS : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, Or.inl rfl⟩⟩
    have hdef : minHit m P = S.min' hS := by simp [minHit, hm, S]
    rw [hdef]
    exact Finset.min'_le S d (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdm⟩, hcond⟩)
  · have := (minHit_spec m hm P).2.1; omega

private lemma nat_step_le (f : ℕ → ℕ) (a b : ℕ) (hab : a ≤ b)
    (hstep : ∀ r, a ≤ r → r < b → f r - 1 ≤ f (r + 1)) : f a - (b - a) ≤ f b := by
  have haux : ∀ k : ℕ, a + k ≤ b → f a - k ≤ f (a + k) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have h1 := ih (by omega); have h2 := hstep (a + k) (by omega) (by omega)
      rw [show a + (k + 1) = (a + k) + 1 by omega]; omega
  have hp := haux (b - a) (by omega)
  rwa [show a + (b - a) = b by omega] at hp

private lemma sweepA_lt {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (c r : ℕ) (i : Fin (2 * m)) :
    sweepA sd hx hQ c r i.val = ((sweepPi sd hx hQ c).symm (sweepPi sd hx hQ r i)).val := by
  dsimp [sweepA]; exact dite_eq_left i.isLt

private lemma sweepA_succ {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (c r : ℕ) (i : Fin (2 * m)) :
    sweepA sd hx hQ c (r + 1) i.val = sweepA sd hx hQ c r (sweepSigma sd hx hQ r i).val := by
  rw [sweepA_lt, sweepA_lt]
  refine congrArg (fun x ↦ ((sweepPi sd hx hQ c).symm x).val) ?_
  have h1 : sweepPi sd hx hQ (r + 1) (sweepSigma sd hx hQ r (sweepSigma sd hx hQ r i)) =
      sweepPi sd hx hQ r (sweepSigma sd hx hQ r i) := by
    rw [sweepSigma, Equiv.trans_apply, Equiv.apply_symm_apply]
  rwa [sweepSigma_invol] at h1

private lemma sweepA_mono_of_sweepB_eq {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    {c c' : ℕ} (hspan : c' - c < sd.M) (r : ℕ) (hcr : c ≤ r) (hrc' : r ≤ c')
    (i j : Fin (2 * m)) (hij : i < j)
    (hBeq : sweepB sd hx hQ r i = sweepB sd hx hQ r j) :
    sweepA sd hx hQ c r i.val < sweepA sd hx hQ c r j.val := by
  have hcc'_lt : c' < c + sd.M := by omega
  rw [sweepA_lt, sweepA_lt, ← Fin.lt_def,
    rankEquiv_lt_iff Q (sweepG sd c) (sweepG_injOn sd hx c) hQ]
  have hpne : (sweepPi sd hx hQ r i).val ≠ (sweepPi sd hx hQ r j).val :=
    Subtype.coe_ne_coe.mpr ((sweepPi sd hx hQ r).injective.ne hij.ne)
  have hGr : sweepG sd r (sweepPi sd hx hQ r i).val <
      sweepG sd r (sweepPi sd hx hQ r j).val :=
    (rankEquiv_lt_iff Q (sweepG sd r) (sweepG_injOn sd hx r) hQ i j).mp hij
  have hp1q1 : (sweepPi sd hx hQ r i).val.1 - (sweepPi sd hx hQ r j).val.1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hpne (hx (sweepPi sd hx hQ r i).property
        (sweepPi sd hx hQ r j).property h)
  have hslope : ptSlope (sweepPi sd hx hQ r i).val (sweepPi sd hx hQ r j).val =
      sd.s ⟨r % sd.M, Nat.mod_lt r (by have := sd.hM; omega)⟩ := by
    have hBeq' : sweepVal sd r (sweepPi sd hx hQ r i).val =
        sweepVal sd r (sweepPi sd hx hQ r j).val := hBeq
    dsimp [sweepVal] at hBeq'
    have hsgn : sweepSgn sd r ≠ 0 := by dsimp [sweepSgn]; split_ifs <;> norm_num
    have hdiff : sd.s ⟨r % sd.M, Nat.mod_lt r (by have := sd.hM; omega)⟩ *
        (sweepPi sd hx hQ r i).val.1 + (sweepPi sd hx hQ r i).val.2 =
        sd.s ⟨r % sd.M, Nat.mod_lt r (by have := sd.hM; omega)⟩ *
        (sweepPi sd hx hQ r j).val.1 + (sweepPi sd hx hQ r j).val.2 :=
      mul_left_cancel₀ hsgn hBeq'
    rw [ptSlope_apply]; field_simp [hp1q1]; linear_combination -hdiff
  have hdown : ∀ k : ℕ, k ≤ r - c →
      sweepG sd (r - k) (sweepPi sd hx hQ r i).val <
        sweepG sd (r - k) (sweepPi sd hx hQ r j).val := by
    intro k; induction k with
    | zero => intro _; simpa using hGr
    | succ k ih =>
      intro hk
      have hlt_prev := ih (by omega)
      let t := r - (k + 1)
      rw [show r - k = t + 1 by omega] at hlt_prev
      have hmod_ne : t % sd.M ≠ r % sd.M := by
        intro hmod
        have h1 := Nat.div_add_mod t sd.M; have h2 := Nat.div_add_mod r sd.M
        have hdiv : t / sd.M < r / sd.M := by
          by_contra hle; push Not at hle; have : r ≤ t := by nlinarith
          omega
        have h1le : 1 ≤ r / sd.M - t / sd.M := by omega
        have hmul : sd.M ≤ sd.M * (r / sd.M - t / sd.M) := Nat.le_mul_of_pos_right sd.M h1le
        have hmul2 : sd.M * (r / sd.M - t / sd.M) = sd.M * (r / sd.M) - sd.M * (t / sd.M) :=
          Nat.mul_sub_left_distrib _ _ _
        omega
      have hval_ne : sweepVal sd t (sweepPi sd hx hQ r i).val ≠
          sweepVal sd t (sweepPi sd hx hQ r j).val := by
        have hs_ne : sd.s ⟨t % sd.M, Nat.mod_lt t (by have := sd.hM; omega)⟩ ≠
            ptSlope (sweepPi sd hx hQ r i).val (sweepPi sd hx hQ r j).val := by
          rw [hslope]; exact sd.hs_mono.injective.ne (Fin.ne_of_val_ne hmod_ne)
        dsimp [sweepVal]
        have hsgn : sweepSgn sd t ≠ 0 := by dsimp [sweepSgn]; split_ifs <;> norm_num
        intro h; apply hs_ne
        have h' := mul_left_cancel₀ hsgn h
        rw [ptSlope_apply]; field_simp [hp1q1]; linear_combination h'
      have hstep := ((sweepG_step_lt sd hx t (sweepPi sd hx hQ r i).property
        (sweepPi sd hx hQ r j).property hpne).1 hval_ne)
      exact hstep.1.mpr (hstep.2.mp hlt_prev)
  have hc_eq : r - (r - c) = c := by omega
  have hd_c := hdown (r - c) le_rfl
  rw [hc_eq] at hd_c
  change sweepG sd c ((sweepPi sd hx hQ c) ((sweepPi sd hx hQ c).symm (sweepPi sd hx hQ r i))).val <
    sweepG sd c ((sweepPi sd hx hQ c) ((sweepPi sd hx hQ c).symm (sweepPi sd hx hQ r j))).val
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma sweepBar_succ_of_sweepB_eq {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    {c c' : ℕ} (hspan : c' - c < sd.M) (r p : ℕ) (hcr : c ≤ r) (hrc' : r ≤ c')
    (hp1 : 1 ≤ p) (hpm : p < 2 * m)
    (hBeq : sweepB sd hx hQ r ⟨p - 1, by omega⟩ = sweepB sd hx hQ r ⟨p, hpm⟩) :
    sweepBar sd hx hQ c (r + 1) p := by
  let ip : Fin (2 * m) := ⟨p, hpm⟩; let ip1 : Fin (2 * m) := ⟨p - 1, by omega⟩
  have hip : ip.val = p := rfl; have hip1 : ip1.val = p - 1 := rfl
  let a := blkStart sd hx hQ r ip; let b := blkEnd sd hx hQ r ip
  have ha_eq : blkStart sd hx hQ r ip1 = a := (blk_congr sd hx hQ r hBeq).1
  have ha_le : a ≤ p - 1 := ha_eq ▸ hip1 ▸ blkStart_le sd hx hQ r ip1
  have hb_ge : p ≤ b := hip ▸ le_blkEnd sd hx hQ r ip
  have hb_lt : b < 2 * m := blkEnd_lt sd hx hQ r ip
  let u₁ : Fin (2 * m) := ⟨a + b - p, by omega⟩
  let u₂ : Fin (2 * m) := ⟨a + b - (p - 1), by omega⟩
  have hu1 : u₁.val = a + b - p := rfl; have hu2 : u₂.val = a + b - (p - 1) := rfl
  have hAu := sweepA_mono_of_sweepB_eq sd hx hQ hspan r hcr hrc' u₁ u₂
    (Fin.mk_lt_mk.mpr (by omega))
    (((sweepB_eq_iff_mem_blk sd hx hQ r ip u₁).mpr ⟨by omega, by omega⟩).trans
      ((sweepB_eq_iff_mem_blk sd hx hQ r ip u₂).mpr ⟨by omega, by omega⟩).symm)
  have hsig1 : sweepSigma sd hx hQ r ip = u₁ := by ext1; rw [sweepSigma_val, hip, hu1]
  have hsig2 : sweepSigma sd hx hQ r ip1 = u₂ := by
    ext1; rw [sweepSigma_val, hip1, hu2]
    obtain ⟨ha1, hb1⟩ := blk_congr sd hx hQ r hBeq; rw [ha1, hb1]
  change sweepA sd hx hQ c (r + 1) p < sweepA sd hx hQ c (r + 1) (p - 1)
  rw [← hip, sweepA_succ, hsig1, show ip.val - 1 = ip1.val by omega, sweepA_succ, hsig2]
  exact hAu

private lemma sweepBar_trichotomy {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    {c c' : ℕ} (hspan : c' - c < sd.M) (r p : ℕ) (hcr : c ≤ r) (hrc' : r ≤ c')
    (hp1 : 1 ≤ p) (hpm : p < 2 * m) (hBar : sweepBar sd hx hQ c r p) :
    sweepBar sd hx hQ c (r + 1) p ∨
    (∃ hp2 : 1 < p, sweepB sd hx hQ r ⟨p - 2, by omega⟩ = sweepB sd hx hQ r ⟨p - 1, by omega⟩ ∧
      ¬ sweepBar sd hx hQ c r (p - 1) ∧ sweepBar sd hx hQ c (r + 1) (p - 1)) ∨
    (∃ hp3 : p + 1 < 2 * m, sweepB sd hx hQ r ⟨p, hpm⟩ = sweepB sd hx hQ r ⟨p + 1, hp3⟩ ∧
      ¬ sweepBar sd hx hQ c r (p + 1) ∧ sweepBar sd hx hQ c (r + 1) (p + 1)) := by
  let ip : Fin (2 * m) := ⟨p, hpm⟩; let ip1 : Fin (2 * m) := ⟨p - 1, by omega⟩
  have hip : ip.val = p := rfl; have hip1 : ip1.val = p - 1 := rfl
  have hBne : sweepB sd hx hQ r ip1 ≠ sweepB sd hx hQ r ip := fun heq ↦
    (lt_asymm hBar) (sweepA_mono_of_sweepB_eq sd hx hQ hspan r hcr hrc'
      ip1 ip (Fin.mk_lt_mk.mpr (by omega)) heq)
  by_cases hL : ∃ hp2 : 1 < p, sweepB sd hx hQ r ⟨p - 2, by omega⟩ = sweepB sd hx hQ r ip1
  · obtain ⟨hp2, hBeq⟩ := hL
    exact Or.inr (Or.inl ⟨hp2, hBeq,
      lt_asymm (sweepA_mono_of_sweepB_eq sd hx hQ hspan r hcr hrc'
        ⟨p - 2, by omega⟩ ip1 (Fin.mk_lt_mk.mpr (by omega)) hBeq),
      sweepBar_succ_of_sweepB_eq sd hx hQ hspan r (p - 1) hcr hrc' (by omega) (by omega) hBeq⟩)
  · by_cases hR : ∃ hp3 : p + 1 < 2 * m, sweepB sd hx hQ r ip = sweepB sd hx hQ r ⟨p + 1, hp3⟩
    · obtain ⟨hp3, hBeq⟩ := hR
      exact Or.inr (Or.inr ⟨hp3, hBeq,
        lt_asymm (sweepA_mono_of_sweepB_eq sd hx hQ hspan r hcr hrc'
          ip ⟨p + 1, hp3⟩ (Fin.mk_lt_mk.mpr (by omega)) hBeq),
        sweepBar_succ_of_sweepB_eq sd hx hQ hspan r (p + 1) hcr hrc' (by omega) hp3 hBeq⟩)
    · left
      have hb1 : blkEnd sd hx hQ r ip1 = p - 1 := by
        have hle : p - 1 ≤ blkEnd sd hx hQ r ip1 := hip1 ▸ le_blkEnd sd hx hQ r ip1
        by_contra hne
        have ha1_le : blkStart sd hx hQ r ip1 ≤ p - 1 := hip1 ▸ blkStart_le sd hx hQ r ip1
        exact hBne.symm ((sweepB_eq_iff_mem_blk sd hx hQ r ip1 ip).mpr
          ⟨ha1_le.trans (by omega), by omega⟩)
      have ha1 : blkStart sd hx hQ r ip1 = p - 1 := by
        have hle : blkStart sd hx hQ r ip1 ≤ p - 1 := hip1 ▸ blkStart_le sd hx hQ r ip1
        by_contra hne
        have hp2 : 1 < p := by omega
        have hle_end : p - 2 ≤ blkEnd sd hx hQ r ip1 := by
          have := hip1 ▸ le_blkEnd sd hx hQ r ip1; omega
        exact hL ⟨hp2, (sweepB_eq_iff_mem_blk sd hx hQ r ip1 ⟨p - 2, by omega⟩).mpr
          ⟨by dsimp; omega, hle_end⟩⟩
      have ha2 : blkStart sd hx hQ r ip = p := by
        have hle : blkStart sd hx hQ r ip ≤ p := hip ▸ blkStart_le sd hx hQ r ip
        by_contra hne
        have hle_end : p - 1 ≤ blkEnd sd hx hQ r ip := by
          have := hip ▸ le_blkEnd sd hx hQ r ip; omega
        exact hBne ((sweepB_eq_iff_mem_blk sd hx hQ r ip ip1).mpr ⟨by omega, hle_end⟩)
      have hb2 : blkEnd sd hx hQ r ip = p := by
        have hle : p ≤ blkEnd sd hx hQ r ip := hip ▸ le_blkEnd sd hx hQ r ip
        have hlt := blkEnd_lt sd hx hQ r ip
        by_contra hne
        have hp3 : p + 1 < 2 * m := by omega
        have ha2_le : blkStart sd hx hQ r ip ≤ p := hip ▸ blkStart_le sd hx hQ r ip
        exact hR ⟨hp3, ((sweepB_eq_iff_mem_blk sd hx hQ r ip ⟨p + 1, hp3⟩).mpr
          ⟨ha2_le.trans (by dsimp; omega), by dsimp; omega⟩).symm⟩
      have hsig1 : sweepSigma sd hx hQ r ip1 = ip1 := by
        ext1; rw [sweepSigma_val, ha1, hb1, hip1]; omega
      have hsig2 : sweepSigma sd hx hQ r ip = ip := by
        ext1; rw [sweepSigma_val, ha2, hb2, hip]; omega
      change sweepA sd hx hQ c (r + 1) p < sweepA sd hx hQ c (r + 1) (p - 1)
      rw [← hip, sweepA_succ, hsig2, show ip.val - 1 = ip1.val by omega, sweepA_succ, hsig1]
      exact hBar

private lemma sweepB_pair_ne_m {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m) (hm : 2 ≤ m) (r : ℕ)
    (hncr : ¬ isCrossing sd hx hQ r) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 * m)
    (hBeq : sweepB sd hx hQ r ⟨k - 1, by omega⟩ = sweepB sd hx hQ r ⟨k, hk2⟩) : k ≠ m := by
  rintro rfl; exact hncr ((isCrossing_iff_sweepB_eq sd hx hQ hm r).mpr hBeq)

private lemma sweepBar_eq_iff {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (c r : ℕ) {p q : ℕ} (hpq : p = q) :
    sweepBar sd hx hQ c r p ↔ sweepBar sd hx hQ c r q := hpq ▸ Iff.rfl

private lemma gap_lemma {Q : Finset (ℝ × ℝ)} {m : ℕ} (sd : SweepData Q)
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) (hQ : Q.card = 2 * m)
    (hm : 2 ≤ m) (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ)))
    {c c' : ℕ} (hcc' : c < c') (hspan : c' - c < sd.M)
    (hc : isCrossing sd hx hQ c) (hc' : isCrossing sd hx hQ c')
    (hmid : ∀ r, c < r → r < c' → ¬ isCrossing sd hx hQ r) :
    crossingWidth sd hx hQ c + crossingWidth sd hx hQ c' ≤ c' - c := by
  classical
  have hm1 : 1 ≤ m := by omega
  let isBar := sweepBar sd hx hQ c
  let idx : Bool → ℕ → ℕ := fun left d ↦ if left then m - d else m + d
  let gapDir : Bool → ℕ → ℕ := fun left r ↦ maxPrefix m (fun d ↦ isBar r (idx left d))
  let distDir : Bool → ℕ → ℕ := fun left r ↦ minHit m (fun d ↦ isBar r (idx left d))
  let im1 : Fin (2 * m) := ⟨m - 1, by omega⟩
  have hidx_mem : ∀ r, isCrossing sd hx hQ r → ∀ left : Bool, ∀ d < crossingWidth sd hx hQ r,
      ∃ hp : idx left d < 2 * m, 1 ≤ idx left d ∧
        blkStart sd hx hQ r im1 ≤ idx left d - 1 ∧ idx left d ≤ blkEnd sd hx hQ r im1 := by
    intro r hcr left d hd
    obtain ⟨ham, hmb, hwL, hwR⟩ := (crossingWidth_props sd hx hQ hm hnc r).2 hcr
    change blkStart sd hx hQ r im1 < m at ham; change m ≤ blkEnd sd hx hQ r im1 at hmb
    change crossingWidth sd hx hQ r ≤ m - blkStart sd hx hQ r im1 at hwL
    change crossingWidth sd hx hQ r ≤ blkEnd sd hx hQ r im1 - m + 1 at hwR
    have hlt : idx left d < 2 * m := by cases left <;> dsimp [idx] <;> omega
    refine ⟨hlt, ?_, ?_, ?_⟩ <;> cases left <;> dsimp [idx] <;> omega
  have hB_blk : ∀ r (i j : Fin (2 * m)),
      blkStart sd hx hQ r im1 ≤ i.val → i.val ≤ blkEnd sd hx hQ r im1 →
      blkStart sd hx hQ r im1 ≤ j.val → j.val ≤ blkEnd sd hx hQ r im1 →
      sweepB sd hx hQ r i = sweepB sd hx hQ r j := fun r i j hi1 hi2 hj1 hj2 ↦
    ((sweepB_eq_iff_mem_blk sd hx hQ r im1 i).mpr ⟨hi1, hi2⟩).trans
      ((sweepB_eq_iff_mem_blk sd hx hQ r im1 j).mpr ⟨hj1, hj2⟩).symm
  have hStart : ∀ left : Bool, crossingWidth sd hx hQ c ≤ gapDir left (c + 1) := by
    intro left; rw [le_maxPrefix_iff]
    refine ⟨(crossingWidth_props sd hx hQ hm hnc c).1.trans (by omega), fun d hd ↦ ?_⟩
    obtain ⟨hp, hp1, hlo, hhi⟩ := hidx_mem c hc left d hd
    let ip : Fin (2 * m) := ⟨idx left d, hp⟩
    let ip1 : Fin (2 * m) := ⟨idx left d - 1, by omega⟩
    exact sweepBar_succ_of_sweepB_eq sd hx hQ hspan c (idx left d) le_rfl hcc'.le hp1 hp
      (hB_blk c ip1 ip hlo (by dsimp [ip1]; omega) (by dsimp [ip]; omega) hhi)
  have hnBar_c' : ∀ left : Bool, ∀ d < crossingWidth sd hx hQ c', ¬ isBar c' (idx left d) := by
    intro left d hd
    obtain ⟨hp, hp1, hlo, hhi⟩ := hidx_mem c' hc' left d hd
    let ip : Fin (2 * m) := ⟨idx left d, hp⟩
    let ip1 : Fin (2 * m) := ⟨idx left d - 1, by omega⟩
    exact lt_asymm (sweepA_mono_of_sweepB_eq sd hx hQ hspan c' hcc'.le le_rfl
      ip1 ip (Fin.mk_lt_mk.mpr (by omega))
      (hB_blk c' ip1 ip hlo (by dsimp [ip1]; omega) (by dsimp [ip]; omega) hhi))
  have hEnd : ∀ left : Bool, crossingWidth sd hx hQ c' ≤ distDir left c' := by
    intro left; obtain ⟨_, _, hcond⟩ := minHit_spec m hm1 (fun d ↦ isBar c' (idx left d))
    by_contra hlt; rcases hcond with h0 | hbar
    · change distDir left c' = m at h0; have := (crossingWidth_props sd hx hQ hm hnc c').1; omega
    · exact hnBar_c' left (distDir left c') (not_le.mp hlt) hbar
  have hw1_pos := (isCrossing_iff_width_pos sd hx hQ c).mp hc
  have hw2_pos := (isCrossing_iff_width_pos sd hx hQ c').mp hc'
  have hBar_c1 : isBar (c + 1) m := ((le_maxPrefix_iff _ _ _).mp (hStart true)).2 0 hw1_pos
  have hnBar_c'm : ¬ isBar c' m := hnBar_c' true 0 hw2_pos
  have hcc1 : c + 1 < c' := by
    by_contra hle; exact hnBar_c'm ((by omega : c + 1 = c') ▸ hBar_c1)
  obtain ⟨t₀, ht₀1, ht₀2, ht₀_bar, ht₀_nbar⟩ :=
    exists_nat_step_false (fun r ↦ isBar r m) (c + 1) c' hcc1.le hBar_c1 hnBar_c'm
  let F1 := (Finset.Ico (c + 1) c').filter (fun r ↦ isBar r m ∧ ¬ isBar (r + 1) m)
  have hex_t1 : F1.Nonempty := ⟨t₀, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨ht₀1, ht₀2⟩, ht₀_bar, ht₀_nbar⟩⟩
  let t₁ := F1.min' hex_t1
  have ht1_mem := Finset.mem_filter.mp (Finset.min'_mem F1 hex_t1)
  have ht1_bounds := Finset.mem_Ico.mp ht1_mem.1
  have ht1_bar : isBar t₁ m := ht1_mem.2.1
  have ht1_nbar : ¬ isBar (t₁ + 1) m := ht1_mem.2.2
  have hbefore_t1 : ∀ r, c + 1 ≤ r → r ≤ t₁ → isBar r m := by
    intro r hr1 hrt; by_contra hnbar
    obtain ⟨s, hs1, _, hbs, hnbs⟩ :=
      exists_nat_step_false (fun r ↦ isBar r m) (c + 1) r hr1 hBar_c1 hnbar
    have hle := Finset.min'_le F1 s (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hs1, by omega⟩, hbs, hnbs⟩)
    omega
  have hgap_step_dir : ∀ left : Bool, ∀ r, c + 1 ≤ r → r < t₁ →
      gapDir left r - 1 ≤ gapDir left (r + 1) := by
    intro left r hr1 hrt; rw [le_maxPrefix_iff]
    have hLr := (le_maxPrefix_iff m (fun d ↦ isBar r (idx left d)) (gapDir left r)).mp le_rfl
    refine ⟨by omega, fun d hd ↦ ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simpa [idx] using hbefore_t1 (r + 1) (by omega) hrt
    · have hp1 : 1 ≤ idx left d := by cases left <;> dsimp [idx] <;> omega
      have hpm : idx left d < 2 * m := by cases left <;> dsimp [idx] <;> omega
      have htri := sweepBar_trichotomy sd hx hQ hspan r (idx left d)
        (by omega) (by omega) hp1 hpm (hLr.2 d (by omega))
      rcases htri with h | ⟨_, _, hnB, _⟩ | ⟨_, _, hnB, _⟩
      · exact h
      · cases left
        · change ¬ sweepBar sd hx hQ c r (m + d - 1) at hnB
          have h1 := hLr.2 (d - 1) (by omega); dsimp [idx] at h1
          exact False.elim (hnB ((sweepBar_eq_iff sd hx hQ c r (by omega)).mpr h1))
        · change ¬ sweepBar sd hx hQ c r (m - d - 1) at hnB
          have h1 := hLr.2 (d + 1) (by omega); dsimp [idx] at h1
          exact False.elim (hnB ((sweepBar_eq_iff sd hx hQ c r (by omega)).mpr h1))
      · cases left
        · change ¬ sweepBar sd hx hQ c r (m + d + 1) at hnB
          have h1 := hLr.2 (d + 1) (by omega); dsimp [idx] at h1
          exact False.elim (hnB ((sweepBar_eq_iff sd hx hQ c r (by omega)).mpr h1))
        · change ¬ sweepBar sd hx hQ c r (m - d + 1) at hnB
          have h1 := hLr.2 (d - 1) (by omega); dsimp [idx] at h1
          exact False.elim (hnB ((sweepBar_eq_iff sd hx hQ c r (by omega)).mpr h1))
  have ht1_gap : min (gapDir true t₁) (gapDir false t₁) ≤ 1 := by
    by_contra hgt
    have hBm1 : isBar t₁ (m - 1) :=
      ((le_maxPrefix_iff _ _ (gapDir true t₁)).mp le_rfl).2 1 (by omega)
    have hBp1 : isBar t₁ (m + 1) :=
      ((le_maxPrefix_iff _ _ (gapDir false t₁)).mp le_rfl).2 1 (by omega)
    have htri := sweepBar_trichotomy sd hx hQ hspan t₁ m
      (by omega) (by omega) (by omega) (by omega) ht1_bar
    rcases htri with h | ⟨_, _, hnB, _⟩ | ⟨_, _, hnB, _⟩
    · exact ht1_nbar h
    · exact hnB hBm1
    · exact hnB hBp1
  have ht1_dist : min (distDir true (t₁ + 1)) (distDir false (t₁ + 1)) ≤ 1 := by
    have htri := sweepBar_trichotomy sd hx hQ hspan t₁ m
      (by omega) (by omega) (by omega) (by omega) ht1_bar
    rcases htri with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · exact False.elim (ht1_nbar h)
    · exact (min_le_left _ _).trans (minHit_le m hm1 _ 1 le_rfl (Or.inr h))
    · exact (min_le_right _ _).trans (minHit_le m hm1 _ 1 le_rfl (Or.inr h))
  have hdist_step_dir : ∀ left : Bool, ∀ r, c < r → r < c' →
      distDir left (r + 1) ≤ distDir left r + 1 := by
    intro left r hcr hrc'; set d := distDir left r
    have hdm1 : distDir left (r + 1) ≤ m :=
      (minHit_spec m hm1 (fun x ↦ isBar (r + 1) (idx left x))).2.1
    obtain ⟨hd1, hdm, hcond⟩ := minHit_spec m hm1 (fun x ↦ isBar r (idx left x))
    change 1 ≤ d at hd1; change d ≤ m at hdm
    rcases hcond with h0 | hbar
    · change d = m at h0; omega
    · change isBar r (idx left d) at hbar
      have hltm : d < m := lt_of_le_of_ne hdm (fun heq ↦ by
        rw [heq] at hbar; cases left <;> dsimp [idx] at hbar
        · rw [show m + m = 2 * m by omega] at hbar
          exact not_sweepBar_two_mul sd hx hQ hm1 c r hbar
        · rw [Nat.sub_self] at hbar
          exact not_sweepBar_zero sd hx hQ c r hbar)
      have hp1 : 1 ≤ idx left d := by cases left <;> dsimp [idx] <;> omega
      have hpm : idx left d < 2 * m := by cases left <;> dsimp [idx] <;> omega
      have htri := sweepBar_trichotomy sd hx hQ hspan r (idx left d)
        (by omega) (by omega) hp1 hpm hbar
      rcases htri with h | ⟨hp2, hBeq, _, h⟩ | ⟨hp3, hBeq, _, h⟩
      · exact (minHit_le m hm1 _ d hd1 (Or.inr h)).trans (by omega)
      · cases left
        · dsimp only [idx] at hp2 hBeq h
          let k := m + d - 1
          have hk1 : 1 ≤ k := by omega
          have hk2 : k < 2 * m := by omega
          have h1 : (⟨k - 1, by omega⟩ : Fin (2 * m)) = ⟨m + d - 2, by omega⟩ :=
            Fin.ext (by dsimp [k]; omega)
          have h2 : (⟨k, hk2⟩ : Fin (2 * m)) = ⟨m + d - 1, by omega⟩ := Fin.ext rfl
          have hBeq' : sweepB sd hx hQ r ⟨k - 1, by omega⟩ = sweepB sd hx hQ r ⟨k, hk2⟩ := by
            rw [h1, h2]; exact hBeq
          have hne_m := sweepB_pair_ne_m sd hx hQ hm r (hmid r hcr hrc') hk1 hk2 hBeq'
          have hidx_eq : m + d - 1 = idx false (d - 1) := by dsimp [idx]; omega
          exact (minHit_le m hm1 _ (d - 1) (by omega) (Or.inr
            ((sweepBar_eq_iff sd hx hQ c (r + 1) hidx_eq).mp h))).trans (by omega)
        · dsimp only [idx] at hp2 hBeq h
          have hidx_eq : m - d - 1 = idx true (d + 1) := by dsimp [idx]; omega
          exact minHit_le m hm1 _ (d + 1) (by omega) (Or.inr
            ((sweepBar_eq_iff sd hx hQ c (r + 1) hidx_eq).mp h))
      · cases left
        · dsimp only [idx] at hp3 hBeq h
          have hidx_eq : m + d + 1 = idx false (d + 1) := by dsimp [idx]; omega
          exact minHit_le m hm1 _ (d + 1) (by omega) (Or.inr
            ((sweepBar_eq_iff sd hx hQ c (r + 1) hidx_eq).mp h))
        · dsimp only [idx] at hp3 hBeq h
          let k := m - d + 1
          have hk1 : 1 ≤ k := by omega
          have hk2 : k < 2 * m := by omega
          have h1 : (⟨k - 1, by omega⟩ : Fin (2 * m)) = ⟨m - d, by omega⟩ :=
            Fin.ext (by dsimp [k])
          have h2 : (⟨k, hk2⟩ : Fin (2 * m)) = ⟨m - d + 1, hp3⟩ := Fin.ext rfl
          have hBeq' : sweepB sd hx hQ r ⟨k - 1, by omega⟩ = sweepB sd hx hQ r ⟨k, hk2⟩ := by
            rw [h1, h2]; exact hBeq
          have hne_m := sweepB_pair_ne_m sd hx hQ hm r (hmid r hcr hrc') hk1 hk2 hBeq'
          have hidx_eq : m - d + 1 = idx true (d - 1) := by dsimp [idx]; omega
          exact (minHit_le m hm1 _ (d - 1) (by omega) (Or.inr
            ((sweepBar_eq_iff sd hx hQ c (r + 1) hidx_eq).mp h))).trans (by omega)
  have hp1 := nat_step_le (fun r ↦ min (gapDir true r) (gapDir false r)) (c + 1) t₁
    ht1_bounds.1 (fun r hr1 hr2 ↦ by
      have hL := hgap_step_dir true r hr1 hr2; have hR := hgap_step_dir false r hr1 hr2; omega)
  have hp2 := nat_step_le (fun r ↦ 2 * m - min (distDir true r) (distDir false r)) (t₁ + 1) c'
    ht1_bounds.2 (fun r hr1 hr2 ↦ by
      have hL := hdist_step_dir true r (by omega) hr2; have hR :=
        hdist_step_dir false r (by omega) hr2
      have hdm : min (distDir true (r + 1)) (distDir false (r + 1)) ≤ m :=
        (min_le_left _ _).trans (minHit_spec m hm1 _).2.1
      omega)
  have hdm_c' : min (distDir true c') (distDir false c') ≤ m :=
    (min_le_left _ _).trans (minHit_spec m hm1 _).2.1
  have hS1 := hStart true; have hS2 := hStart false; have hE1 := hEnd true; have hE2 := hEnd false
  omega

/-- **Ungar's Circular Sweep Lemma (Even Case)**: every finite non-collinear configuration
`Q : Finset (ℝ × ℝ)` of even cardinality `2 * m` (`2 ≤ m`) with pairwise distinct first
coordinates determines at least `2 * m` distinct slope directions. -/
theorem ungar_slope_even {Q : Finset (ℝ × ℝ)} {m : ℕ} (hm : 2 ≤ m)
    (hQ : Q.card = 2 * m) (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ)))
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) :
    2 * m ≤ (determinedSlopeDirections Q).ncard := by
  classical
  rw [ncard_directions_eq_card_slopeFinset hx]
  let sd := mkSweepData Q hnc hx
  rw [← mkSweepData_M Q hnc hx]
  let F := crossingFinset sd hx hQ
  have hF2 : 2 ≤ F.card := two_le_card_crossing sd hx hQ hm hnc
  let e : Fin F.card ↪o ℕ := F.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin F.card, e j < sd.M ∧ isCrossing sd hx hQ (e j) := fun j ↦
    (mem_crossingFinset_iff sd hx hQ (e j)).mp (Finset.orderEmbOfFin_mem F rfl j)
  have hmem_F : ∀ r, r < sd.M → isCrossing sd hx hQ r → ∃ k : Fin F.card, e k = r := by
    intro r hr hcr
    have hrF : r ∈ F := (mem_crossingFinset_iff sd hx hQ r).mpr ⟨hr, hcr⟩
    have hmem : r ∈ Set.range e :=
      (Finset.range_orderEmbOfFin F rfl).symm ▸ (Finset.mem_coe.mpr hrF)
    exact hmem
  have he_no_between : ∀ (j₁ j₂ : Fin F.card), j₂.val = j₁.val + 1 →
      ∀ r, e j₁ < r → r < e j₂ → ¬ isCrossing sd hx hQ r := by
    intro j₁ j₂ hj12 r hr1 hr2 hcr
    obtain ⟨k, hk⟩ := hmem_F r (hr2.trans (he_mem j₂).1) hcr
    rw [← hk] at hr1 hr2
    have hk1 : j₁.val < k.val := Fin.lt_def.mp (e.lt_iff_lt.mp hr1)
    have hk2 : k.val < j₂.val := Fin.lt_def.mp (e.lt_iff_lt.mp hr2)
    omega
  let z0 : Fin F.card := ⟨0, by omega⟩
  let c : ℕ → ℕ := fun j ↦ if hj : j < F.card then e ⟨j, hj⟩ else e z0 + sd.M
  have hc_lt : ∀ {j : ℕ} (hj : j < F.card), c j = e ⟨j, hj⟩ := fun hj ↦ dite_eq_left hj
  have hc_ge : ∀ {j : ℕ} (hj : ¬ j < F.card), c j = e z0 + sd.M := fun hj ↦ dite_eq_right hj
  have hgap_j : ∀ j ∈ Finset.range F.card,
      (crossingWidth sd hx hQ (c j) : ℤ) + (crossingWidth sd hx hQ (c (j + 1)) : ℤ) ≤
        (c (j + 1) : ℤ) - (c j : ℤ) := by
    intro j hj; have hjlt : j < F.card := Finset.mem_range.mp hj
    rw [hc_lt hjlt]
    by_cases hj1 : j + 1 < F.card
    · rw [hc_lt hj1]
      have hfj : (⟨j, hjlt⟩ : Fin F.card) < ⟨j + 1, hj1⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)
      have hlt_e : e ⟨j, hjlt⟩ < e ⟨j + 1, hj1⟩ := e.strictMono hfj
      have hspan : e ⟨j + 1, hj1⟩ - e ⟨j, hjlt⟩ < sd.M := by
        have := (he_mem ⟨j + 1, hj1⟩).1; omega
      have hg := gap_lemma sd hx hQ hm hnc hlt_e hspan
        (he_mem ⟨j, hjlt⟩).2 (he_mem ⟨j + 1, hj1⟩).2
        (he_no_between ⟨j, hjlt⟩ ⟨j + 1, hj1⟩ rfl)
      omega
    · rw [hc_ge hj1]
      have h0j_lt : e z0 < e ⟨j, hjlt⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hfj_lt : e ⟨j, hjlt⟩ < sd.M := (he_mem ⟨j, hjlt⟩).1
      have hlt : e ⟨j, hjlt⟩ < e z0 + sd.M := by omega
      have hspan : (e z0 + sd.M) - e ⟨j, hjlt⟩ < sd.M := by omega
      have hcr1 : isCrossing sd hx hQ (e z0 + sd.M) :=
        (isCrossing_add_M sd hx hQ _).mpr (he_mem z0).2
      have hz0_lt : e z0 < sd.M := (he_mem z0).1
      have hg := gap_lemma sd hx hQ hm hnc hlt hspan
        (he_mem ⟨j, hjlt⟩).2 hcr1 (fun r hr1 hr2 hcr ↦ by
          by_cases hrM : r < sd.M
          · obtain ⟨k, hk⟩ := hmem_F r hrM hcr
            rw [← hk] at hr1
            have hkj : j < k.val := Fin.lt_def.mp (e.lt_iff_lt.mp hr1)
            have hk_lt : k.val < F.card := k.isLt
            omega
          · have hcr0 : isCrossing sd hx hQ (r - sd.M) :=
              (isCrossing_add_M sd hx hQ (r - sd.M)).mp
                (by rwa [show r - sd.M + sd.M = r by omega])
            obtain ⟨k, hk⟩ := hmem_F (r - sd.M) (by omega) hcr0
            have h0k : e z0 ≤ e k := e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val))
            omega)
      omega
  have hsum_ineq := Finset.sum_le_sum hgap_j
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun j ↦ (c j : ℤ)) F.card] at hsum_ineq
  have hshift : (∑ x ∈ Finset.range F.card, (crossingWidth sd hx hQ (c (x + 1)) : ℤ)) =
      ∑ x ∈ Finset.range F.card, (crossingWidth sd hx hQ (c x) : ℤ) := by
    have h1 := Finset.sum_range_succ' (fun x ↦ (crossingWidth sd hx hQ (c x) : ℤ)) F.card
    have h2 := Finset.sum_range_succ (fun x ↦ (crossingWidth sd hx hQ (c x) : ℤ)) F.card
    have hwrap : crossingWidth sd hx hQ (c F.card) = crossingWidth sd hx hQ (c 0) := by
      rw [hc_ge (lt_irrefl F.card), hc_lt (by omega : 0 < F.card), crossingWidth_add_M]
    omega
  have hsum_F : (∑ x ∈ Finset.range F.card, crossingWidth sd hx hQ (c x)) =
      ∑ r ∈ F, crossingWidth sd hx hQ r :=
    Finset.sum_bij (fun j hj ↦ e ⟨j, Finset.mem_range.mp hj⟩)
      (fun j hj ↦ Finset.orderEmbOfFin_mem F rfl ⟨j, Finset.mem_range.mp hj⟩)
      (fun j₁ _ j₂ _ heq ↦ Fin.mk.inj (e.injective heq))
      (fun r hr ↦ by
        obtain ⟨k, rfl⟩ := show r ∈ Set.range e from
          (Finset.range_orderEmbOfFin F rfl).symm ▸ (Finset.mem_coe.mpr hr)
        exact ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩)
      (fun j hj ↦ congrArg (crossingWidth sd hx hQ) (hc_lt (Finset.mem_range.mp hj)))
  have hm_sum : (m : ℤ) ≤ ∑ x ∈ Finset.range F.card, (crossingWidth sd hx hQ (c x) : ℤ) := by
    exact_mod_cast hsum_F ▸ m_le_sum_crossingWidth sd hx hQ
  have hc_sub : (c F.card : ℤ) - (c 0 : ℤ) = (sd.M : ℤ) := by
    rw [hc_ge (lt_irrefl F.card), hc_lt (by omega : 0 < F.card)]
    have hez : (e ⟨0, by omega⟩ : ℤ) = (e z0 : ℤ) := rfl
    rw [hez]; omega
  rw [hc_sub, hshift] at hsum_ineq
  have h2m : (2 * m : ℤ) ≤ (sd.M : ℤ) := by omega
  have h2m_nat : 2 * m ≤ sd.M := by exact_mod_cast h2m
  rwa [mkSweepData_M] at h2m_nat

end EuclideanGeometry

end
