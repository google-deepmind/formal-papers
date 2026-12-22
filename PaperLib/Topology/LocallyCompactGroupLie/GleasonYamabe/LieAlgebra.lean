/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.AdjointMap
public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.SmoothChart

import Mathlib.Topology.Sequences

/-!
# Exponential Chart and NSS-Implies-Lie Theorem

Given a locally compact Hausdorff topological group `G` equipped with a `GleasonLength` `L`, this
module proves local injectivity of `exp` (via uniqueness of small square roots), local surjectivity
of `exp` (via escape-scale subsequence extraction and quadratic commutator comparison), assembles
an `ExpChart`, and deduces the Gleason–Montgomery–Zippin NSS-implies-Lie theorem.

## Main Results

- `TopologicalGroup.OneParamSubgroup.exp_injOn_closedBall`: `exp` is injective on a closed ball
  around `0`.
- `TopologicalGroup.OneParamSubgroup.exp_closedBall_mem_nhds`: the image of every positive-radius
  closed ball under `exp` is a neighborhood of `1 : G`.
- `TopologicalGroup.OneParamSubgroup.exists_expChart_of_gleasonLength`: constructs an
  `ExpChart G (OneParamSubgroup L)` from any `GleasonLength G`.
- `TopologicalGroup.isFiniteDimRealLieGroup_of_hasNoSmallSubgroups`: every locally compact Hausdorff
  topological group with no small subgroups is a finite-dimensional smooth real Lie group.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped Pointwise Topology

namespace TopologicalGroup

namespace OneParamSubgroup

section LocalInjectivity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] {L : GleasonLength G}

/-- Safe radius for uniqueness of square roots. -/
noncomputable def sqRootRadius (L : GleasonLength G) : ℝ :=
  min (L.r₀ / 4) (min (L.c₀ / (8 * L.C₀ + 1)) (1 / (4 * L.C₀ + 1)))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem sqRootRadius_pos (L : GleasonLength G) : 0 < sqRootRadius L := by
  unfold sqRootRadius
  have h1 : 0 < L.r₀ / 4 := by linarith [L.hr₀_pos]
  have h2 : 0 < L.c₀ / (8 * L.C₀ + 1) := div_pos L.hc₀_pos (by linarith [L.hC₀_nonneg])
  have h3 : 0 < 1 / (4 * L.C₀ + 1) := one_div_pos.mpr (by linarith [L.hC₀_nonneg])
  exact lt_min h1 (lt_min h2 h3)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
/-- **Uniqueness of small square roots**: if `a ^ 2 = b ^ 2` and `a, b` lie in the `sqRootRadius`
ball, then `a = b`. -/
theorem eq_of_sq_eq_small {a b : G} (ha : L.len a ≤ sqRootRadius L)
    (hb : L.len b ≤ sqRootRadius L) (hsq : a ^ 2 = b ^ 2) : a = b := by
  have hr₀_a : L.len a ≤ L.r₀ / 4 := ha.trans (min_le_left _ _)
  have hr₀_b : L.len b ≤ L.r₀ / 4 := hb.trans (min_le_left _ _)
  have hc₀_b : L.len b ≤ L.c₀ / (8 * L.C₀ + 1) :=
    hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h1_b : L.len b ≤ 1 / (4 * L.C₀ + 1) :=
    hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  set c : G := a * b⁻¹
  have hc_le : L.len c ≤ L.r₀ / 2 := by
    calc L.len c ≤ L.len a + L.len b⁻¹ := L.len_mul_le a b⁻¹
      _ = L.len a + L.len b := by rw [L.len_inv]
      _ ≤ L.r₀ / 4 + L.r₀ / 4 := add_le_add hr₀_a hr₀_b
      _ = L.r₀ / 2 := by ring
  have hba : b⁻¹ * a = b * a⁻¹ := by
    have hmul : a * a = b * b := by simpa [sq] using hsq
    calc b⁻¹ * a = b⁻¹ * (a * a) * a⁻¹ := by group
      _ = b⁻¹ * (b * b) * a⁻¹ := by rw [hmul]
      _ = b * a⁻¹ := by group
  have hc_sq : c ^ 2 = c * b * c⁻¹ * b⁻¹ := by
    calc c ^ 2 = a * b⁻¹ * (a * b⁻¹) := by simp only [c, sq]
      _ = a * (b⁻¹ * a) * b⁻¹ := by group
      _ = a * (b * a⁻¹) * b⁻¹ := by rw [hba]
      _ = c * b * c⁻¹ * b⁻¹ := by simp only [c]; group
  have hcomm : L.len (c ^ 2) ≤ L.C₀ * L.len c * L.len b := by
    rw [hc_sq]
    exact L.commutator_le c b (hc_le.trans (half_le_self L.hr₀_pos.le))
      (hr₀_b.trans (by linarith [L.hr₀_pos]))
  suffices hc1 : c = 1 from mul_inv_eq_one.mp hc1
  by_contra hc_ne
  have hc_pos : 0 < L.len c :=
    lt_of_le_of_ne (L.len_nonneg c) (fun h ↦ hc_ne ((L.len_eq_zero_iff).mp h.symm))
  by_cases hCb : L.C₀ * L.len b = 0
  · have hc2_zero : L.len (c ^ 2) = 0 := by
      refine le_antisymm ?_ (L.len_nonneg _)
      have : L.C₀ * L.len c * L.len b = (L.C₀ * L.len b) * L.len c := by ring
      rw [this, hCb, zero_mul] at hcomm
      exact hcomm
    have hc2_one : c ^ 2 = 1 := (L.len_eq_zero_iff).mp hc2_zero
    have hpow_le : ∀ j : ℕ, L.len (c ^ j) ≤ L.r₀ := fun j ↦ by
      have hdecomp : c ^ j = (c ^ 2) ^ (j / 2) * c ^ (j % 2) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hdecomp, hc2_one, one_pow, one_mul]
      have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · rw [h0, pow_zero, L.len_one]; exact L.hr₀_pos.le
      · rw [h1, pow_one]; exact hc_le.trans (half_le_self L.hr₀_pos.le)
    obtain ⟨n, hn⟩ := exists_nat_gt (L.r₀ / (L.c₀ * L.len c))
    have hn_pos : 0 < n := by
      by_contra h0
      have : n = 0 := Nat.eq_zero_of_not_pos h0
      subst this
      linarith [div_pos L.hr₀_pos (mul_pos L.hc₀_pos hc_pos)]
    have hesc := L.escape c n hn_pos fun j _ ↦ hpow_le j
    have := (div_lt_iff₀ (mul_pos L.hc₀_pos hc_pos)).mp hn
    linarith
  · have hCb_pos : 0 < L.C₀ * L.len b :=
      lt_of_le_of_ne (mul_nonneg L.hC₀_nonneg (L.len_nonneg b)) (Ne.symm hCb)
    set s : ℝ := L.C₀ * L.len c * L.len b
    have hs_pos : 0 < s := by
      have : s = (L.C₀ * L.len b) * L.len c := by ring
      rw [this]; exact mul_pos hCb_pos hc_pos
    have hCb_lt : L.C₀ * L.len b < 1 / 4 := by
      have hden : (0 : ℝ) < 4 * L.C₀ + 1 := by linarith [L.hC₀_nonneg]
      calc L.C₀ * L.len b
          ≤ L.C₀ * (1 / (4 * L.C₀ + 1)) := mul_le_mul_of_nonneg_left h1_b L.hC₀_nonneg
        _ = L.C₀ / (4 * L.C₀ + 1) := by ring
        _ < 1 / 4 := by rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
    have hs_lt : s < L.r₀ / 8 := by
      have h1 : s = (L.C₀ * L.len b) * L.len c := by ring
      rw [h1]
      calc (L.C₀ * L.len b) * L.len c
          < (1 / 4) * L.len c := mul_lt_mul_of_pos_right hCb_lt hc_pos
        _ ≤ (1 / 4) * (L.r₀ / 2) := mul_le_mul_of_nonneg_left hc_le (by norm_num)
        _ = L.r₀ / 8 := by ring
    set k : ℕ := Nat.floor (L.r₀ / (2 * s))
    have hratio_gt : 4 < L.r₀ / (2 * s) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hk_ge4 : 4 ≤ k := Nat.le_floor hratio_gt.le
    have hk_pos : 0 < k := by omega
    have hk_le : (k : ℝ) ≤ L.r₀ / (2 * s) := Nat.floor_le (by positivity)
    have hk_ge : L.r₀ / (4 * s) ≤ (k : ℝ) := by
      have hlt : L.r₀ / (2 * s) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have h1 : L.r₀ / (2 * s) ≤ 2 * (k : ℝ) := by linarith
      have h2 : L.r₀ / (4 * s) = (L.r₀ / (2 * s)) / 2 := by ring
      linarith
    have hpow_le : ∀ j ≤ 2 * k, L.len (c ^ j) ≤ L.r₀ := fun j hj ↦ by
      have hdecomp : c ^ j = (c ^ 2) ^ (j / 2) * c ^ (j % 2) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hdecomp]
      have hq_le : j / 2 ≤ k := Nat.div_le_of_le_mul (by omega)
      have hmod_le : L.len (c ^ (j % 2)) ≤ L.r₀ / 2 := by
        have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · rw [h0, pow_zero, L.len_one]; exact (half_pos L.hr₀_pos).le
        · rw [h1, pow_one]; exact hc_le
      calc L.len ((c ^ 2) ^ (j / 2) * c ^ (j % 2))
          ≤ L.len ((c ^ 2) ^ (j / 2)) + L.len (c ^ (j % 2)) := L.len_mul_le _ _
        _ ≤ ((j / 2 : ℕ) : ℝ) * L.len (c ^ 2) + L.r₀ / 2 :=
            add_le_add (L.len_pow_le _ _) hmod_le
        _ ≤ (k : ℝ) * s + L.r₀ / 2 := by
            have hqR : ((j / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq_le
            have h1 := mul_le_mul hqR hcomm (L.len_nonneg _) (Nat.cast_nonneg k)
            linarith
        _ ≤ (L.r₀ / (2 * s)) * s + L.r₀ / 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hk_le hs_pos.le) le_rfl
        _ = L.r₀ := by field_simp [hs_pos.ne']; ring
    have hesc := L.escape c (2 * k) (by omega) hpow_le
    rw [Nat.cast_mul, Nat.cast_ofNat] at hesc
    have hlow : L.c₀ * (2 * (L.r₀ / (4 * s))) * L.len c ≤ L.r₀ :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_ge zero_le_two) L.hc₀_pos.le)
        hc_pos.le) hesc
    have hcancel : L.c₀ ≤ 2 * (L.C₀ * L.len b) := by
      have hrew : L.c₀ * (2 * (L.r₀ / (4 * s))) * L.len c =
          L.r₀ * L.c₀ / (2 * (L.C₀ * L.len b)) := by
        simp only [s]; field_simp [hCb_pos.ne', hc_pos.ne']; ring
      rw [hrew, div_le_iff₀ (mul_pos zero_lt_two hCb_pos)] at hlow
      nlinarith [L.hr₀_pos]
    have hupper : 2 * (L.C₀ * L.len b) < L.c₀ := by
      have hden : (0 : ℝ) < 8 * L.C₀ + 1 := by linarith [L.hC₀_nonneg]
      calc 2 * (L.C₀ * L.len b)
          ≤ 2 * (L.C₀ * (L.c₀ / (8 * L.C₀ + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc₀_b L.hC₀_nonneg) zero_le_two
        _ = (2 * L.C₀ / (8 * L.C₀ + 1)) * L.c₀ := by ring
        _ < 1 * L.c₀ := by
            refine mul_lt_mul_of_pos_right ?_ L.hc₀_pos
            rw [div_lt_one hden]; linarith [L.hC₀_nonneg]
        _ = L.c₀ := one_mul _
    linarith

/-- Local injectivity radius for `exp`. -/
noncomputable def injRadius (L : GleasonLength G) : ℝ :=
  min (sqRootRadius L / 2) (min (L.r₀ / 4) (L.bchRadius / 4))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem injRadius_pos (L : GleasonLength G) : 0 < injRadius L :=
  lt_min (half_pos (sqRootRadius_pos L))
    (lt_min (by linarith [L.hr₀_pos]) (by linarith [L.bchRadius_pos]))

/-- **Local injectivity of `exp`**: `exp` is injective on `Metric.closedBall 0 (injRadius L)`. -/
theorem exp_injOn_closedBall :
    Set.InjOn (exp (L := L)) (Metric.closedBall 0 (injRadius L)) := by
  intro X hX Y hY hXY
  rw [Metric.mem_closedBall, dist_zero_right] at hX hY
  have hR_sq : injRadius L ≤ sqRootRadius L :=
    (min_le_left _ _).trans (half_le_self (sqRootRadius_pos L).le)
  have hR_r₀ : injRadius L ≤ L.r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hR_bch : injRadius L ≤ L.bchRadius / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hdyadic : ∀ k : ℕ, exp ((1 / (2 : ℝ) ^ k) • X) = exp ((1 / (2 : ℝ) ^ k) • Y) := by
    intro k
    induction k with
    | zero => simpa using hXY
    | succ k ih =>
        have ha : L.len (exp ((1 / (2 : ℝ) ^ (k + 1)) • X)) ≤ sqRootRadius L := by
          calc L.len (exp ((1 / (2 : ℝ) ^ (k + 1)) • X))
              ≤ ‖(1 / (2 : ℝ) ^ (k + 1)) • X‖ := len_exp_le _
            _ = (1 / (2 : ℝ) ^ (k + 1)) * ‖X‖ := by
                rw [norm_smul', abs_of_pos (by positivity)]
            _ ≤ 1 * injRadius L := by
                refine mul_le_mul ?_ hX X.norm_nonneg' zero_le_one
                rw [div_le_one (by positivity)]
                exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
            _ ≤ sqRootRadius L := by rw [one_mul]; exact hR_sq
        have hb : L.len (exp ((1 / (2 : ℝ) ^ (k + 1)) • Y)) ≤ sqRootRadius L := by
          calc L.len (exp ((1 / (2 : ℝ) ^ (k + 1)) • Y))
              ≤ ‖(1 / (2 : ℝ) ^ (k + 1)) • Y‖ := len_exp_le _
            _ = (1 / (2 : ℝ) ^ (k + 1)) * ‖Y‖ := by
                rw [norm_smul', abs_of_pos (by positivity)]
            _ ≤ 1 * injRadius L := by
                refine mul_le_mul ?_ hY Y.norm_nonneg' zero_le_one
                rw [div_le_one (by positivity)]
                exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
            _ ≤ sqRootRadius L := by rw [one_mul]; exact hR_sq
        have hsq : exp ((1 / (2 : ℝ) ^ (k + 1)) • X) ^ 2 =
            exp ((1 / (2 : ℝ) ^ (k + 1)) • Y) ^ 2 := by
          have hx2 : exp ((1 / (2 : ℝ) ^ (k + 1)) • X) ^ 2 = exp ((1 / (2 : ℝ) ^ k) • X) := by
            rw [sq, ← exp_add_smul]; congr 1; congr 1; ring
          have hy2 : exp ((1 / (2 : ℝ) ^ (k + 1)) • Y) ^ 2 = exp ((1 / (2 : ℝ) ^ k) • Y) := by
            rw [sq, ← exp_add_smul]; congr 1; congr 1; ring
          rw [hx2, hy2, ih]
        exact eq_of_sq_eq_small ha hb hsq
  suffices hnorm0 : ‖X - Y‖ = 0 from sub_eq_zero.mp (eq_zero_of_norm_eq_zero hnorm0)
  have hbi_pos : 0 < biLipConst L := biLipConst_pos L
  refine le_antisymm ?_ (norm_nonneg _)
  suffices h0 : biLipConst L * ‖X - Y‖ ≤ 0 from
    nonpos_of_mul_nonpos_right h0 hbi_pos
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨k, hk⟩ := exists_nat_gt (L.bchConst * ‖X‖ * ‖Y‖ / ε)
  set t : ℝ := 1 / (2 : ℝ) ^ k
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hXY_norm : ‖t • (X - Y)‖ ≤ L.r₀ / 2 := by
    rw [norm_smul', abs_of_pos ht_pos]
    calc t * ‖X - Y‖ ≤ 1 * (‖X‖ + ‖Y‖) :=
          mul_le_mul ht_le1 (norm_sub_le X Y) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (L.r₀ / 4 + L.r₀ / 4) := by linarith
      _ = L.r₀ / 2 := by ring
  have hbi := biLipschitz_lower hXY_norm
  rw [norm_smul', abs_of_pos ht_pos] at hbi
  have hAB : ‖t • X‖ + ‖t • (-Y)‖ ≤ L.bchRadius / 2 := by
    rw [norm_smul', norm_smul', abs_of_pos ht_pos, norm_neg']
    calc t * ‖X‖ + t * ‖Y‖ ≤ 1 * ‖X‖ + 1 * ‖Y‖ :=
          add_le_add (mul_le_mul_of_nonneg_right ht_le1 X.norm_nonneg')
            (mul_le_mul_of_nonneg_right ht_le1 Y.norm_nonneg')
      _ ≤ L.bchRadius / 4 + L.bchRadius / 4 := by linarith
      _ = L.bchRadius / 2 := by ring
  have hbch := len_exp_mul_exp_mul_inv_exp_add_le hAB
  have hsmul_sub : t • X + t • (-Y) = t • (X - Y) := by
    rw [← smul_add]; rfl
  have hcancel : exp (t • X) * exp (t • (-Y)) = 1 := by
    rw [exp_smul, exp_smul, neg_apply, Y.map_neg, ← exp_smul t X, ← exp_smul t Y, hdyadic k,
      mul_inv_cancel]
  rw [hsmul_sub, hcancel, one_mul, L.len_inv, norm_smul', norm_smul', abs_of_pos ht_pos,
    norm_neg'] at hbch
  have h1 : t * (biLipConst L * ‖X - Y‖) ≤ t * (L.bchConst * t * ‖X‖ * ‖Y‖) := by
    have hbi' : t * (biLipConst L * ‖X - Y‖) ≤ L.len (exp (t • (X - Y))) := by
      simpa [exp_def] using (by linarith : t * (biLipConst L * ‖X - Y‖) ≤ L.len ((t • (X - Y)) 1))
    linarith
  have h2 : biLipConst L * ‖X - Y‖ ≤ L.bchConst * t * ‖X‖ * ‖Y‖ :=
    le_of_mul_le_mul_left h1 ht_pos
  have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by
    have hnat : k < 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have h3 : L.bchConst * t * ‖X‖ * ‖Y‖ ≤ ε := by
    have hnum_nn : 0 ≤ L.bchConst * ‖X‖ * ‖Y‖ :=
      mul_nonneg (mul_nonneg L.bchConst_nonneg X.norm_nonneg') Y.norm_nonneg'
    have hmul := (div_lt_iff₀ hε).mp (lt_trans hk hk_pow)
    have hrew : L.bchConst * t * ‖X‖ * ‖Y‖ = (L.bchConst * ‖X‖ * ‖Y‖) / (2 : ℝ) ^ k := by
      simp only [t]; ring
    rw [hrew, div_le_iff₀ (by positivity)]
    linarith
  exact h2.trans h3

end LocalInjectivity

section LocalSurjectivity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] {L : GleasonLength G}

private def compactPowSet (B : Set G) : ℕ → Set G
  | 0 => {1}
  | k + 1 => compactPowSet B k * B

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private theorem one_mem_compactPowSet {B : Set G} (h1B : (1 : G) ∈ B) :
    ∀ k : ℕ, (1 : G) ∈ compactPowSet B k
  | 0 => rfl
  | k + 1 => ⟨1, one_mem_compactPowSet h1B k, 1, h1B, mul_one 1⟩

omit [LocallyCompactSpace G] [T2Space G] in
private theorem isCompact_compactPowSet {B : Set G} (hB : IsCompact B) :
    ∀ k : ℕ, IsCompact (compactPowSet B k)
  | 0 => isCompact_singleton
  | k + 1 => (isCompact_compactPowSet hB k).mul hB

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private theorem zpow_mem_compactPowSet {B : Set G} (h1B : (1 : G) ∈ B)
    (hBinv : ∀ g ∈ B, g⁻¹ ∈ B) {h : G} {m : ℕ} (hpow : ∀ j ≤ m, h ^ j ∈ B) :
    ∀ (k : ℕ) (z : ℤ), |z| ≤ (k : ℤ) * (m : ℤ) → h ^ z ∈ compactPowSet B k := by
  intro k
  induction k with
  | zero =>
      intro z hz
      have hz0 : z = 0 := by
        simp only [Nat.cast_zero, zero_mul] at hz
        exact abs_nonpos_iff.mp hz
      subst hz0
      simp [compactPowSet]
  | succ k ih =>
      intro z hz
      by_cases hle : |z| ≤ (m : ℤ)
      · have hmemB : h ^ z ∈ B := by
          rcases le_or_gt 0 z with hz0 | hz0
          · lift z to ℕ using hz0
            have hzm : z ≤ m := by
              exact_mod_cast (by simpa [abs_of_nonneg (Int.natCast_nonneg z)] using hle)
            simpa using hpow z hzm
          · set n : ℕ := (-z).toNat
            have hzn : z = -(n : ℤ) := by omega
            have habs : |z| = (n : ℤ) := by rw [abs_of_neg hz0, hzn, neg_neg]
            have hnm : n ≤ m := by exact_mod_cast (habs ▸ hle)
            rw [hzn, zpow_neg, zpow_natCast]
            exact hBinv _ (hpow n hnm)
        exact ⟨1, one_mem_compactPowSet h1B k, h ^ z, hmemB, one_mul _⟩
      · push Not at hle
        rcases le_or_gt 0 z with hz0 | hz0
        · have hz' : |z - (m : ℤ)| ≤ (k : ℤ) * (m : ℤ) := by
            rw [abs_of_nonneg hz0] at hle hz
            rw [abs_of_nonneg (by omega)]
            push_cast at hz; linarith
          have h1 := ih (z - (m : ℤ)) hz'
          have h2 : h ^ (m : ℤ) ∈ B := by simpa using hpow m le_rfl
          refine ⟨h ^ (z - (m : ℤ)), h1, h ^ (m : ℤ), h2, ?_⟩
          dsimp only
          rw [← zpow_add, sub_add_cancel]
        · have hz' : |z + (m : ℤ)| ≤ (k : ℤ) * (m : ℤ) := by
            rw [abs_of_neg hz0] at hle hz
            rw [abs_of_nonpos (by omega)]
            push_cast at hz; linarith
          have h1 := ih (z + (m : ℤ)) hz'
          have h2 : h ^ (-(m : ℤ)) ∈ B := by
            rw [zpow_neg, zpow_natCast]; exact hBinv _ (hpow m le_rfl)
          refine ⟨h ^ (z + (m : ℤ)), h1, h ^ (-(m : ℤ)), h2, ?_⟩
          dsimp only
          rw [← zpow_add, add_neg_cancel_right]

/-- Extend a Lipschitz additive map `g : ℚ → G` to a continuous one-parameter subgroup. -/
private theorem exists_oneParamSubgroup_of_rat (g : ℚ → G) {M : ℝ} (hM_pos : 0 < M)
    (hg_zero : g 0 = 1) (hg_add : ∀ q₁ q₂ : ℚ, g (q₁ + q₂) = g q₁ * g q₂)
    (hg_lip : ∀ q₁ q₂ : ℚ, L.len (g q₁ * (g q₂)⁻¹) ≤ |(q₁ : ℝ) - (q₂ : ℝ)| * M) :
    ∃ Y : OneParamSubgroup L, ‖Y‖ ≤ M ∧ ∀ q : ℚ, Y (q : ℝ) = g q := by
  let qApprox (t : ℝ) (k : ℕ) : ℚ :=
    (Int.floor (((k + 1 : ℕ) : ℝ) * t) : ℚ) / ((k + 1 : ℕ) : ℚ)
  have hqApprox_dist :
      ∀ (t : ℝ) (k : ℕ), |(qApprox t k : ℝ) - t| ≤ 1 / ((k + 1 : ℕ) : ℝ) := fun t k ↦ by
    have hkR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hcast : (qApprox t k : ℝ) =
        (Int.floor (((k + 1 : ℕ) : ℝ) * t) : ℝ) / ((k + 1 : ℕ) : ℝ) := by simp [qApprox]
    rw [hcast]
    have hfl1 := Int.floor_le (((k + 1 : ℕ) : ℝ) * t)
    have hfl2 := Int.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * t)
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hkR]
      have : (-1 / ((k + 1 : ℕ) : ℝ) + t) * ((k + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * t - 1 := by field_simp [hkR.ne']; ring
      have h1 : -(1 / ((k + 1 : ℕ) : ℝ)) + t = -1 / ((k + 1 : ℕ) : ℝ) + t := by ring
      rw [h1, this]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hkR]
      have : (1 / ((k + 1 : ℕ) : ℝ) + t) * ((k + 1 : ℕ) : ℝ) =
          1 + ((k + 1 : ℕ) : ℝ) * t := by field_simp [hkR.ne']
      rw [this]; linarith
  have hex_Y : ∀ t : ℝ, ∃ a : G, Tendsto (fun k ↦ g (qApprox t k)) atTop (𝓝 a) := fun t ↦ by
    refine L.exists_tendsto_of_cauchy fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_gt : 2 * M / ε < ((m + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast; linarith
    have hn_gt : 2 * M / ε < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    have h1m : 1 / ((m + 1 : ℕ) : ℝ) < ε / (2 * M) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have := (div_lt_iff₀ hε).mp hm_gt; linarith
    have h1n : 1 / ((n + 1 : ℕ) : ℝ) < ε / (2 * M) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have := (div_lt_iff₀ hε).mp hn_gt; linarith
    have hdist : |(qApprox t m : ℝ) - (qApprox t n : ℝ)| ≤
        1 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by
      calc |(qApprox t m : ℝ) - (qApprox t n : ℝ)|
          = |((qApprox t m : ℝ) - t) + (t - (qApprox t n : ℝ))| := by ring_nf
        _ ≤ |(qApprox t m : ℝ) - t| + |t - (qApprox t n : ℝ)| := abs_add_le _ _
        _ = |(qApprox t m : ℝ) - t| + |(qApprox t n : ℝ) - t| := by
            rw [abs_sub_comm t (qApprox t n : ℝ)]
        _ ≤ 1 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) :=
            add_le_add (hqApprox_dist t m) (hqApprox_dist t n)
    calc L.len (g (qApprox t m) * (g (qApprox t n))⁻¹)
        ≤ |(qApprox t m : ℝ) - (qApprox t n : ℝ)| * M := hg_lip _ _
      _ ≤ (1 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)) * M :=
          mul_le_mul_of_nonneg_right hdist hM_pos.le
      _ < (ε / (2 * M) + ε / (2 * M)) * M :=
          mul_lt_mul_of_pos_right (add_lt_add h1m h1n) hM_pos
      _ = ε := by field_simp [hM_pos.ne']; ring
  let Yfun : ℝ → G := fun t ↦ (hex_Y t).choose
  have hYfun_tend : ∀ t : ℝ, Tendsto (fun k ↦ g (qApprox t k)) atTop (𝓝 (Yfun t)) := fun t ↦
    (hex_Y t).choose_spec
  have hYfun_lip : ∀ s t : ℝ, L.len (Yfun s * (Yfun t)⁻¹) ≤ |s - t| * M := fun s t ↦ by
    have hlen_t : Tendsto (fun k ↦ L.len (g (qApprox s k) * (g (qApprox t k))⁻¹)) atTop
        (𝓝 (L.len (Yfun s * (Yfun t)⁻¹))) :=
      L.continuous_len.continuousAt.tendsto.comp ((hYfun_tend s).mul (hYfun_tend t).inv)
    have hq_tend : ∀ u : ℝ, Tendsto (fun k ↦ (qApprox u k : ℝ)) atTop (𝓝 u) := fun u ↦ by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hk_gt : 1 / ε < ((k + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; linarith
      have hlt : 1 / ((k + 1 : ℕ) : ℝ) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hk_gt; linarith
      exact lt_of_le_of_lt (hqApprox_dist u k) hlt
    exact le_of_tendsto_of_tendsto hlen_t ((((hq_tend s).sub (hq_tend t)).abs).mul_const M)
      (Filter.Eventually.of_forall fun k ↦ hg_lip _ _)
  have hYfun_cont : Continuous Yfun := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, L.tendsto_iff, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds t₀ (div_pos hε hM_pos)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)]
    calc L.len (Yfun t * (Yfun t₀)⁻¹)
        ≤ |t - t₀| * M := hYfun_lip t t₀
      _ < (ε / M) * M := mul_lt_mul_of_pos_right ht hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have hYfun_rat : ∀ q : ℚ, Yfun (q : ℝ) = g q := fun q ↦ by
    have hlen0 : L.len (Yfun (q : ℝ) * (g q)⁻¹) = 0 := by
      have htend : Tendsto (fun k ↦ L.len (g (qApprox (q : ℝ) k) * (g q)⁻¹)) atTop
          (𝓝 (L.len (Yfun (q : ℝ) * (g q)⁻¹))) :=
        L.continuous_len.continuousAt.tendsto.comp ((hYfun_tend (q : ℝ)).mul_const _)
      refine le_antisymm (le_of_tendsto_of_tendsto htend
        (show Tendsto (fun k : ℕ ↦ (1 / ((k + 1 : ℕ) : ℝ)) * M) atTop (𝓝 0) by
          simpa [Function.comp_def] using
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const M)
        (Filter.Eventually.of_forall fun k ↦
          (hg_lip (qApprox (q : ℝ) k) q).trans
            (mul_le_mul_of_nonneg_right (hqApprox_dist (q : ℝ) k) hM_pos.le))) (L.len_nonneg _)
    exact mul_inv_eq_one.mp ((L.len_eq_zero_iff).mp hlen0)
  have hYfun_add : ∀ s t : ℝ, Yfun (s + t) = Yfun s * Yfun t := by
    have hdense : DenseRange (fun pq : ℚ × ℚ ↦ ((pq.1 : ℝ), (pq.2 : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have heq : (fun p : ℝ × ℝ ↦ Yfun (p.1 + p.2)) = fun p : ℝ × ℝ ↦ Yfun p.1 * Yfun p.2 :=
      hdense.equalizer (hYfun_cont.comp (continuous_fst.add continuous_snd))
        ((hYfun_cont.comp continuous_fst).mul (hYfun_cont.comp continuous_snd))
        (funext fun pq ↦ by
          dsimp only [Function.comp_apply]
          rw [← Rat.cast_add, hYfun_rat, hYfun_rat, hYfun_rat, hg_add])
    intro s t; exact congrFun heq (s, t)
  let Y : OneParamSubgroup L := ⟨Yfun, hYfun_add, hYfun_cont⟩
  have hY_norm : ‖Y‖ ≤ M := by
    refine norm_le_iff.mpr fun t ht ↦ ?_
    have h0 : Yfun 0 = 1 := by simpa [hg_zero] using hYfun_rat 0
    have hlip := hYfun_lip t 0
    rw [h0, inv_one, mul_one, sub_zero, abs_of_pos ht] at hlip
    exact hlip
  exact ⟨Y, hY_norm, hYfun_rat⟩

/-- Extract an escape-scale subsequence `φ` and limiting one-parameter subgroup `Y` from any
sequence `h n ≠ 1` with `L.len (h n) → 0`. -/
private theorem extract_escape_subseq {h : ℕ → G} (hh_pos : ∀ n : ℕ, 0 < L.len (h n))
    (hh_tend0 : Tendsto (fun n : ℕ ↦ L.len (h n)) atTop (𝓝 0)) :
    ∃ (r_s : ℝ) (m φ : ℕ → ℕ) (Y : OneParamSubgroup L),
      0 < r_s ∧
      (∀ n : ℕ, 0 < m (φ n)) ∧
      Tendsto (fun n : ℕ ↦ m (φ n)) atTop atTop ∧
      Tendsto φ atTop atTop ∧
      (∀ n : ℕ, r_s / 2 ≤ (m (φ n) : ℝ) * L.len (h (φ n))) ∧
      (∀ n : ℕ, (m (φ n) : ℝ) * L.len (h (φ n)) ≤ L.r₀ / L.c₀) ∧
      ‖Y‖ ≤ L.r₀ / L.c₀ ∧
      ∀ q : ℚ, Tendsto (fun n ↦ h (φ n) ^ Int.floor ((q : ℝ) * (m (φ n) : ℝ))) atTop (𝓝 (Y q)) := by
  obtain ⟨r_c, hr_c_pos, hr_c_le, hr_c_comp⟩ := L.exists_compact_closedBall
  set r_s : ℝ := min (r_c / 2) (L.bchRadius / 4)
  have hr_s_pos : 0 < r_s := lt_min (half_pos hr_c_pos) (by linarith [L.bchRadius_pos])
  have hr_s_rc : r_s ≤ r_c := (min_le_left _ _).trans (half_le_self hr_c_pos.le)
  have hr_s_r₀ : r_s ≤ L.r₀ := hr_s_rc.trans hr_c_le
  have hex_m : ∀ n : ℕ, ∃ m : ℕ, (∀ j ≤ m, L.len (h n ^ j) ≤ r_s) ∧
      r_s < L.len (h n ^ (m + 1)) := fun n ↦ by
    have hnotall : ∃ k : ℕ, r_s < L.len (h n ^ k) := by
      by_contra hall
      push Not at hall
      obtain ⟨k, hk⟩ := exists_nat_gt (L.r₀ / (L.c₀ * L.len (h n)))
      have hk_pos : 0 < k := by
        by_contra h0
        have : k = 0 := Nat.eq_zero_of_not_pos h0
        subst this
        linarith [div_pos L.hr₀_pos (mul_pos L.hc₀_pos (hh_pos n))]
      have hesc := L.escape (h n) k hk_pos fun j _ ↦ (hall j).trans hr_s_r₀
      have := (div_lt_iff₀ (mul_pos L.hc₀_pos (hh_pos n))).mp hk
      linarith
    let k₀ := Nat.find hnotall
    have hk₀_spec : r_s < L.len (h n ^ k₀) := Nat.find_spec hnotall
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, pow_zero, L.len_one] at hk₀_spec
      linarith
    refine ⟨k₀ - 1, fun j hj ↦ ?_, by rwa [Nat.sub_add_cancel hk₀_pos]⟩
    exact le_of_not_gt (Nat.find_min hnotall (by omega))
  choose m hm_le hm_gt using hex_m
  have hh_metric := Metric.tendsto_nhds.mp hh_tend0
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hh_metric (r_s / 2) (half_pos hr_s_pos))
  have hh_small : ∀ n ≥ N₀, L.len (h n) < r_s / 2 := fun n hn ↦ by
    have h1 := hN₀ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)] at h1
  have hm_pos : ∀ n ≥ N₀, 0 < m n := fun n hn ↦ by
    by_contra h0
    have hm0 : m n = 0 := Nat.eq_zero_of_not_pos h0
    have h1 := hm_gt n
    rw [hm0, zero_add, pow_one] at h1
    linarith [hh_small n hn]
  have hm_low : ∀ n ≥ N₀, r_s / 2 ≤ L.len (h n ^ m n) := fun n hn ↦ by
    have h1 := hm_gt n
    rw [pow_succ] at h1
    have h2 := L.len_mul_le (h n ^ m n) (h n)
    linarith [hh_small n hn]
  set M : ℝ := L.r₀ / L.c₀
  have hM_pos : 0 < M := div_pos L.hr₀_pos L.hc₀_pos
  have hm_prod_low : ∀ n ≥ N₀, r_s / 2 ≤ (m n : ℝ) * L.len (h n) := fun n hn ↦
    (hm_low n hn).trans (L.len_pow_le (h n) (m n))
  have hm_prod_high : ∀ n ≥ N₀, (m n : ℝ) * L.len (h n) ≤ M := fun n hn ↦ by
    have hesc := L.escape (h n) (m n) (hm_pos n hn) fun j hj ↦ (hm_le n j hj).trans hr_s_r₀
    rw [le_div_iff₀' L.hc₀_pos]
    linarith
  have hm_tendTop : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (hh_metric (r_s / (2 * ((b : ℝ) + 1))) (by positivity))
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have hsmall : L.len (h n) < r_s / (2 * ((b : ℝ) + 1)) := by
      have h1 := hN₁ n hn1
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)] at h1
    have hlow := hm_prod_low n hn0
    have hlt : (b : ℝ) < (m n : ℝ) := by
      by_contra hle
      push Not at hle
      have h1 : (m n : ℝ) * L.len (h n) ≤ (b : ℝ) * (r_s / (2 * ((b : ℝ) + 1))) :=
        mul_le_mul hle hsmall.le (L.len_nonneg _) (Nat.cast_nonneg b)
      have h2 : (b : ℝ) * (r_s / (2 * ((b : ℝ) + 1))) < r_s / 2 := by
        have hrew : (b : ℝ) * (r_s / (2 * ((b : ℝ) + 1))) =
            ((b : ℝ) / ((b : ℝ) + 1)) * (r_s / 2) := by
          have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hb1]
        rw [hrew]
        have hlt1 : (b : ℝ) / ((b : ℝ) + 1) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith [half_pos hr_s_pos]
      linarith
    exact le_of_lt (by exact_mod_cast hlt)
  obtain ⟨e, he_surj⟩ := exists_surjective_nat ℚ
  let B : Set G := {x : G | L.len x ≤ r_c}
  have h1B : (1 : G) ∈ B := by simpa [B, L.len_one] using hr_c_pos.le
  have hBinv : ∀ x ∈ B, x⁻¹ ∈ B := fun x hx ↦ by simpa [B, L.len_inv] using hx
  let k_q (i : ℕ) : ℕ := Nat.ceil |(e i : ℝ)| + 2
  let Kset (i : ℕ) : Set G := compactPowSet B (k_q i)
  have hK_comp : ∀ i : ℕ, IsCompact (Kset i) := fun i ↦ isCompact_compactPowSet hr_c_comp (k_q i)
  let seq (i n : ℕ) : G := h (n + N₀) ^ Int.floor ((e i : ℝ) * (m (n + N₀) : ℝ))
  have hseq_mem : ∀ i n : ℕ, seq i n ∈ Kset i := fun i n ↦ by
    have hn0 : N₀ ≤ n + N₀ := Nat.le_add_left N₀ n
    have hpowB : ∀ j ≤ m (n + N₀), h (n + N₀) ^ j ∈ B := fun j hj ↦
      (hm_le (n + N₀) j hj).trans hr_s_rc
    refine zpow_mem_compactPowSet h1B hBinv hpowB (k_q i) _ ?_
    have hm1 : (1 : ℝ) ≤ (m (n + N₀) : ℝ) := by exact_mod_cast hm_pos (n + N₀) hn0
    set z : ℤ := Int.floor ((e i : ℝ) * (m (n + N₀) : ℝ))
    have hzR : |(z : ℝ)| ≤ ((k_q i : ℕ) : ℝ) * (m (n + N₀) : ℝ) := by
      have h1 : (z : ℝ) ≤ (e i : ℝ) * (m (n + N₀) : ℝ) := Int.floor_le _
      have h2 : (e i : ℝ) * (m (n + N₀) : ℝ) < (z : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : |(z : ℝ)| ≤ |(e i : ℝ)| * (m (n + N₀) : ℝ) + 1 := by
        rw [abs_le]
        have habs := le_abs_self ((e i : ℝ) * (m (n + N₀) : ℝ))
        have hneg := neg_le_abs ((e i : ℝ) * (m (n + N₀) : ℝ))
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (m (n + N₀) : ℝ))] at habs hneg
        constructor <;> linarith
      have hceil : |(e i : ℝ)| ≤ (Nat.ceil |(e i : ℝ)| : ℝ) := Nat.le_ceil _
      have hcast : ((k_q i : ℕ) : ℝ) = (Nat.ceil |(e i : ℝ)| : ℝ) + 2 := by
        simp only [k_q, Nat.cast_add, Nat.cast_ofNat]
      rw [hcast]
      nlinarith
    exact_mod_cast
      (by simpa [Int.cast_abs] using hzR :
        ((|z| : ℤ) : ℝ) ≤ (((k_q i : ℤ) * (m (n + N₀) : ℤ)) : ℝ))
  obtain ⟨ψ, hψ_mono, hψ_conv⟩ := L.exists_diag_subseq hK_comp hseq_mem
  let φ : ℕ → ℕ := fun n ↦ ψ n + N₀
  have hφ_ge : ∀ n : ℕ, N₀ ≤ φ n := fun n ↦ Nat.le_add_left N₀ (ψ n)
  have hφ_tendTop : Tendsto φ atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop
  have hrat_lim : ∀ q : ℚ, ∃ a : G,
      Tendsto (fun n ↦ h (φ n) ^ Int.floor ((q : ℝ) * (m (φ n) : ℝ))) atTop (𝓝 a) := fun q ↦ by
    obtain ⟨i, hi⟩ := he_surj q
    obtain ⟨a, _, ha⟩ := hψ_conv i
    exact ⟨a, by simpa [seq, φ, hi] using ha⟩
  let g_lim : ℚ → G := fun q ↦ (hrat_lim q).choose
  have hg_lim_tend : ∀ q : ℚ,
      Tendsto (fun n ↦ h (φ n) ^ Int.floor ((q : ℝ) * (m (φ n) : ℝ))) atTop (𝓝 (g_lim q)) :=
    fun q ↦ (hrat_lim q).choose_spec
  have hg_lim_zero : g_lim 0 = 1 := by
    have h0 := hg_lim_tend 0
    simp only [Rat.cast_zero, zero_mul, Int.floor_zero, zpow_zero] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hg_lim_add : ∀ q₁ q₂ : ℚ, g_lim (q₁ + q₂) = g_lim q₁ * g_lim q₂ := fun q₁ q₂ ↦ by
    have hdiff_tend : Tendsto (fun n ↦
        L.len (h (φ n) ^ Int.floor (((q₁ + q₂ : ℚ) : ℝ) * (m (φ n) : ℝ)) *
          (h (φ n) ^ Int.floor ((q₁ : ℝ) * (m (φ n) : ℝ)) *
            h (φ n) ^ Int.floor ((q₂ : ℝ) * (m (φ n) : ℝ)))⁻¹)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ L.len_nonneg _) (fun n ↦ ?_) (hh_tend0.comp hφ_tendTop)
      rw [← zpow_add, ← zpow_sub]
      set d : ℤ := Int.floor (((q₁ + q₂ : ℚ) : ℝ) * (m (φ n) : ℝ)) -
          (Int.floor ((q₁ : ℝ) * (m (φ n) : ℝ)) + Int.floor ((q₂ : ℝ) * (m (φ n) : ℝ)))
      have hd_abs : |(d : ℝ)| ≤ 1 := by
        have h1 := Int.floor_le ((q₁ : ℝ) * (m (φ n) : ℝ))
        have h1' := Int.lt_floor_add_one ((q₁ : ℝ) * (m (φ n) : ℝ))
        have h2 := Int.floor_le ((q₂ : ℝ) * (m (φ n) : ℝ))
        have h2' := Int.lt_floor_add_one ((q₂ : ℝ) * (m (φ n) : ℝ))
        have h3 := Int.floor_le (((q₁ + q₂ : ℚ) : ℝ) * (m (φ n) : ℝ))
        have h3' := Int.lt_floor_add_one (((q₁ + q₂ : ℚ) : ℝ) * (m (φ n) : ℝ))
        rw [Rat.cast_add, add_mul] at h3 h3'
        have hd_int : d = 0 ∨ d = 1 := by
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := by
            have hlt : (-1 : ℝ) < (d : ℝ) := by
              simp only [d, Rat.cast_add, add_mul]; push_cast; linarith
            have : (-1 : ℤ) < d := by exact_mod_cast hlt
            exact_mod_cast (by omega : (0 : ℤ) ≤ d)
          have hd1 : (d : ℝ) < 2 := by
            simp only [d, Rat.cast_add, add_mul]; push_cast; linarith
          have : d < 2 := by exact_mod_cast hd1
          have : 0 ≤ d := by exact_mod_cast hd0
          omega
        rcases hd_int with h0 | h1''
        · simp [h0]
        · simp [h1'']
      calc L.len (h (φ n) ^ d)
          ≤ |(d : ℝ)| * L.len (h (φ n)) := L.len_zpow_le _ d
        _ ≤ 1 * L.len (h (φ n)) := mul_le_mul_of_nonneg_right hd_abs (L.len_nonneg _)
        _ = L.len (h (φ n)) := one_mul _
    have hlim : Tendsto (fun n ↦
        L.len (h (φ n) ^ Int.floor (((q₁ + q₂ : ℚ) : ℝ) * (m (φ n) : ℝ)) *
          (h (φ n) ^ Int.floor ((q₁ : ℝ) * (m (φ n) : ℝ)) *
            h (φ n) ^ Int.floor ((q₂ : ℝ) * (m (φ n) : ℝ)))⁻¹)) atTop
        (𝓝 (L.len (g_lim (q₁ + q₂) * (g_lim q₁ * g_lim q₂)⁻¹))) :=
      L.continuous_len.continuousAt.tendsto.comp
        ((hg_lim_tend (q₁ + q₂)).mul ((hg_lim_tend q₁).mul (hg_lim_tend q₂)).inv)
    have h0 : L.len (g_lim (q₁ + q₂) * (g_lim q₁ * g_lim q₂)⁻¹) = 0 :=
      tendsto_nhds_unique hlim hdiff_tend
    exact mul_inv_eq_one.mp ((L.len_eq_zero_iff).mp h0)
  have hg_lim_lip : ∀ q₁ q₂ : ℚ,
      L.len (g_lim q₁ * (g_lim q₂)⁻¹) ≤ |(q₁ : ℝ) - (q₂ : ℝ)| * M := fun q₁ q₂ ↦ by
    have hlim : Tendsto (fun n ↦
        L.len (h (φ n) ^ Int.floor ((q₁ : ℝ) * (m (φ n) : ℝ)) *
          (h (φ n) ^ Int.floor ((q₂ : ℝ) * (m (φ n) : ℝ)))⁻¹)) atTop
        (𝓝 (L.len (g_lim q₁ * (g_lim q₂)⁻¹))) :=
      L.continuous_len.continuousAt.tendsto.comp ((hg_lim_tend q₁).mul (hg_lim_tend q₂).inv)
    have hrhs_tend : Tendsto
        (fun n ↦ (|(q₁ : ℝ) - (q₂ : ℝ)| + 2 / (m (φ n) : ℝ)) * M) atTop
        (𝓝 (|(q₁ : ℝ) - (q₂ : ℝ)| * M)) := by
      have hm_sub : Tendsto (fun n ↦ (m (φ n) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (hm_tendTop.comp hφ_tendTop)
      have hdiv : Tendsto (fun n ↦ 2 / (m (φ n) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hm_sub
      simpa using (tendsto_const_nhds.add hdiv).mul_const M
    refine le_of_tendsto_of_tendsto hlim hrhs_tend (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [← zpow_sub]
    set z₁ : ℤ := Int.floor ((q₁ : ℝ) * (m (φ n) : ℝ))
    set z₂ : ℤ := Int.floor ((q₂ : ℝ) * (m (φ n) : ℝ))
    set dz : ℤ := z₁ - z₂
    have hm_posR : (0 : ℝ) < (m (φ n) : ℝ) := by exact_mod_cast hm_pos (φ n) (hφ_ge n)
    have hzd : |(dz : ℝ)| ≤ (|(q₁ : ℝ) - (q₂ : ℝ)| + 2 / (m (φ n) : ℝ)) * (m (φ n) : ℝ) := by
      have h1 := Int.floor_le ((q₁ : ℝ) * (m (φ n) : ℝ))
      have h1' := Int.lt_floor_add_one ((q₁ : ℝ) * (m (φ n) : ℝ))
      have h2 := Int.floor_le ((q₂ : ℝ) * (m (φ n) : ℝ))
      have h2' := Int.lt_floor_add_one ((q₂ : ℝ) * (m (φ n) : ℝ))
      have hrew : (|(q₁ : ℝ) - (q₂ : ℝ)| + 2 / (m (φ n) : ℝ)) * (m (φ n) : ℝ) =
          |(q₁ : ℝ) - (q₂ : ℝ)| * (m (φ n) : ℝ) + 2 := by field_simp [hm_posR.ne']
      rw [hrew, abs_le]
      have habs := le_abs_self ((q₁ : ℝ) - (q₂ : ℝ))
      have hneg := neg_le_abs ((q₁ : ℝ) - (q₂ : ℝ))
      simp only [dz]
      push_cast
      constructor <;> nlinarith
    calc L.len (h (φ n) ^ dz)
        ≤ |(dz : ℝ)| * L.len (h (φ n)) := L.len_zpow_le _ dz
      _ ≤ ((|(q₁ : ℝ) - (q₂ : ℝ)| + 2 / (m (φ n) : ℝ)) * (m (φ n) : ℝ)) * L.len (h (φ n)) :=
          mul_le_mul_of_nonneg_right hzd (L.len_nonneg _)
      _ = (|(q₁ : ℝ) - (q₂ : ℝ)| + 2 / (m (φ n) : ℝ)) * ((m (φ n) : ℝ) * L.len (h (φ n))) := by
          ring
      _ ≤ (|(q₁ : ℝ) - (q₂ : ℝ)| + 2 / (m (φ n) : ℝ)) * M :=
          mul_le_mul_of_nonneg_left (hm_prod_high (φ n) (hφ_ge n)) (by positivity)
  obtain ⟨Y, hY_norm, hY_rat⟩ :=
    exists_oneParamSubgroup_of_rat g_lim hM_pos hg_lim_zero hg_lim_add hg_lim_lip
  refine ⟨r_s, m, φ, Y, hr_s_pos, fun n ↦ hm_pos (φ n) (hφ_ge n), hm_tendTop.comp hφ_tendTop,
    hφ_tendTop, fun n ↦ hm_prod_low (φ n) (hφ_ge n), fun n ↦ hm_prod_high (φ n) (hφ_ge n),
    hY_norm, fun q ↦ ?_⟩
  rw [hY_rat q]
  exact hg_lim_tend q

omit [LocallyCompactSpace G] [T2Space G] in
/-- Quadratic-scaling commutator comparison: if `h n ^ ⌊q * m n⌋ → Y q` for every `q : ℚ` with
uniform bound `m n * L.len (h n) ≤ L.r₀ / L.c₀`, then `m n * L.len (h n * (Y (1 / m n))⁻¹) → 0`. -/
private theorem tendsto_mul_len_mul_inv_oneParam {h : ℕ → G} {m : ℕ → ℕ} {Y : OneParamSubgroup L}
    (hm_pos : ∀ n : ℕ, 0 < m n) (hm_tendTop : Tendsto m atTop atTop)
    (hm_high : ∀ n : ℕ, (m n : ℝ) * L.len (h n) ≤ L.r₀ / L.c₀)
    (hY_norm : ‖Y‖ ≤ L.r₀ / L.c₀)
    (hlim : ∀ q : ℚ, Tendsto (fun n ↦ h n ^ Int.floor ((q : ℝ) * (m n : ℝ))) atTop (𝓝 (Y q))) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) * L.len (h n * (Y (1 / (m n : ℝ)))⁻¹)) atTop (𝓝 0) := by
  set M : ℝ := L.r₀ / L.c₀
  have hM_pos : 0 < M := div_pos L.hr₀_pos L.hc₀_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C₁ : ℝ := L.conjConst * L.C₀ * M ^ 2
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg (mul_nonneg L.conjConst_pos.le L.hC₀_nonneg) (sq_nonneg M)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (8 * (C₁ + 1) / (L.c₀ * ε))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (M / min L.bchRadius (L.r₀ / 4))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 * (C₁ + 1) / L.r₀)
  set N : ℕ := max (max N₁ N₂) (max N₃ 1)
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one
    (le_trans (le_max_right N₃ 1) (le_max_right _ _))
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN1 : 8 * (C₁ + 1) / (L.c₀ * ε) < (N : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_left N₁ N₂) (le_max_left _ _))
  have hN2 : M / min L.bchRadius (L.r₀ / 4) < (N : ℝ) :=
    lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_max_right N₁ N₂) (le_max_left _ _))
  have hN3 : 4 * (C₁ + 1) / L.r₀ < (N : ℝ) :=
    lt_of_lt_of_le hN₃ (by exact_mod_cast le_trans (le_max_left N₃ 1) (le_max_right _ _))
  have hMN_bch : M / (N : ℝ) ≤ L.bchRadius := by
    have hmin_pos : 0 < min L.bchRadius (L.r₀ / 4) :=
      lt_min L.bchRadius_pos (by linarith [L.hr₀_pos])
    have h1 := (div_lt_iff₀ hmin_pos).mp hN2
    have h2 : M / (N : ℝ) ≤ min L.bchRadius (L.r₀ / 4) := (div_le_iff₀ hNR).mpr (by linarith)
    exact h2.trans (min_le_left _ _)
  have hMN_r₀ : M / (N : ℝ) ≤ L.r₀ / 4 := by
    have hmin_pos : 0 < min L.bchRadius (L.r₀ / 4) :=
      lt_min L.bchRadius_pos (by linarith [L.hr₀_pos])
    have h1 := (div_lt_iff₀ hmin_pos).mp hN2
    have h2 : M / (N : ℝ) ≤ min L.bchRadius (L.r₀ / 4) := (div_le_iff₀ hNR).mpr (by linarith)
    exact h2.trans (min_le_right _ _)
  set η : ℝ := (C₁ + 1) / (N : ℝ) ^ 2
  have hη_pos : 0 < η := div_pos (by linarith) (sq_pos_of_pos hNR)
  have hη_le : η ≤ L.r₀ / 4 := by
    have hN1_le : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have h1 := (div_lt_iff₀ L.hr₀_pos).mp hN3
    rw [div_le_div_iff₀ (sq_pos_of_pos hNR) (by norm_num)]
    nlinarith [L.hr₀_pos]
  set K : ℕ := Nat.floor ((L.r₀ / 2) / η)
  have hK_ratio : 2 ≤ (L.r₀ / 2) / η := by rw [le_div_iff₀ hη_pos]; linarith
  have hK_ge2 : 2 ≤ K := Nat.le_floor hK_ratio
  have hK_pos : 0 < K := by omega
  have hK_le : (K : ℝ) * η ≤ L.r₀ / 2 :=
    (le_div_iff₀ hη_pos).mp (Nat.floor_le (by positivity))
  have hK_ge : (L.r₀ / 4) / η ≤ (K : ℝ) := by
    have hlt : (L.r₀ / 2) / η < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    have h1 : (L.r₀ / 2) / η ≤ 2 * (K : ℝ) := by linarith
    have h2 : (L.r₀ / 4) / η = ((L.r₀ / 2) / η) / 2 := by ring
    linarith
  set qN : ℚ := (1 : ℚ) / (N : ℚ)
  have hqNR : (qN : ℝ) = 1 / (N : ℝ) := by simp [qN]
  have hfloor_div : ∀ n : ℕ, Int.floor ((qN : ℝ) * (m n : ℝ)) = ((m n / N : ℕ) : ℤ) := fun n ↦ by
    rw [hqNR, Int.floor_eq_iff]
    have h1 : (m n / N) * N ≤ m n := Nat.div_mul_le_self (m n) N
    have h2 : m n < (m n / N + 1) * N := by
      have := Nat.lt_div_mul_add hN_pos (a := m n)
      rw [add_mul, one_mul]; exact this
    have h1R : ((m n / N : ℕ) : ℝ) * (N : ℝ) ≤ (m n : ℝ) := by exact_mod_cast h1
    have h2R : (m n : ℝ) < (((m n / N : ℕ) : ℝ) + 1) * (N : ℝ) := by exact_mod_cast h2
    rw [show 1 / (N : ℝ) * (m n : ℝ) = (m n : ℝ) / (N : ℝ) by ring]
    exact ⟨(le_div_iff₀ hNR).mpr h1R, (div_lt_iff₀ hNR).mpr h2R⟩
  have hu_pow_tend : Tendsto (fun n : ℕ ↦ h n ^ (m n / N)) atTop (𝓝 (Y (1 / (N : ℝ)))) := by
    have h1 := hlim qN
    rw [hqNR] at h1
    refine h1.congr fun n ↦ ?_
    rw [← hqNR, hfloor_div n, zpow_natCast]
  have hv_pow_tend : Tendsto (fun n : ℕ ↦ (Y (1 / (m n : ℝ))) ^ (m n / N)) atTop
      (𝓝 (Y (1 / (N : ℝ)))) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((m n / N : ℕ) : ℝ) / (m n : ℝ)) atTop
        (𝓝 (1 / (N : ℝ))) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨B, hB⟩ := exists_nat_gt (1 / δ)
      filter_upwards [hm_tendTop.eventually_ge_atTop (max B 1)] with n hn
      have hm_posR : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm_pos n
      have h1 : ((m n / N : ℕ) : ℝ) * (N : ℝ) ≤ (m n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (m n) N
      have h2 : (m n : ℝ) < (((m n / N : ℕ) : ℝ) + 1) * (N : ℝ) := by
        have := Nat.lt_div_mul_add hN_pos (a := m n)
        exact_mod_cast (by rw [add_mul, one_mul]; exact this : m n < (m n / N + 1) * N)
      rw [Real.dist_eq, abs_lt]
      have hgt : 1 / δ < (m n : ℝ) :=
        lt_of_lt_of_le hB (by exact_mod_cast le_trans (le_max_left B 1) hn)
      have h1m : 1 / (m n : ℝ) < δ := by
        rw [div_lt_iff₀ hm_posR]; have := (div_lt_iff₀ hδ).mp hgt; linarith
      constructor
      · have hlow : 1 / (N : ℝ) - 1 / (m n : ℝ) < ((m n / N : ℕ) : ℝ) / (m n : ℝ) := by
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hNR]
          have : (((m n / N : ℕ) : ℝ) / (m n : ℝ) + 1 / (m n : ℝ)) * (N : ℝ) =
              ((((m n / N : ℕ) : ℝ) + 1) * (N : ℝ)) / (m n : ℝ) := by ring
          rw [this, one_lt_div hm_posR]
          exact h2
        linarith
      · have hhi : ((m n / N : ℕ) : ℝ) / (m n : ℝ) ≤ 1 / (N : ℝ) := by
          rw [div_le_div_iff₀ hm_posR hNR]; linarith
        linarith
    have hcomp := (Y.continuous_toFun.tendsto (1 / (N : ℝ))).comp hratio
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Y.map_nsmul, mul_one_div]
  have hdiff_tend : Tendsto (fun n : ℕ ↦
      L.len (h n ^ (m n / N) * ((Y (1 / (m n : ℝ))) ^ (m n / N))⁻¹)) atTop (𝓝 0) := by
    have h1 := L.continuous_len.continuousAt.tendsto.comp (hu_pow_tend.mul hv_pow_tend.inv)
    simpa [Function.comp_def, mul_inv_cancel, L.len_one] using h1
  rw [Metric.tendsto_nhds] at hdiff_tend
  filter_upwards [hdiff_tend (1 / (N : ℝ) ^ 2) (by positivity),
    hm_tendTop.eventually_ge_atTop (2 * N)] with n hdn hmn_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)] at hdn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (L.len_nonneg _))]
  set kn : ℕ := m n
  set jn : ℕ := kn / N
  set un : G := h n
  set vn : G := Y (1 / (kn : ℝ))
  have hkn_pos : 0 < kn := hm_pos n
  have hknR : (0 : ℝ) < (kn : ℝ) := by exact_mod_cast hkn_pos
  have hjn_pos : 0 < jn := Nat.div_pos (by omega) hN_pos
  have hjn_le : (jn : ℝ) ≤ (kn : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hNR]; exact_mod_cast Nat.div_mul_le_self kn N
  have hjn_ge : (kn : ℝ) / (2 * (N : ℝ)) ≤ (jn : ℝ) := by
    have h2 : kn < (jn + 1) * N := by
      have hlt := Nat.lt_div_mul_add hN_pos (a := kn)
      simp only [jn]
      rw [add_mul, one_mul]
      exact hlt
    have h2R : (kn : ℝ) < ((jn : ℝ) + 1) * (N : ℝ) := by exact_mod_cast h2
    have hj1 : (1 : ℝ) ≤ (jn : ℝ) := by exact_mod_cast hjn_pos
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hun_bound : (kn : ℝ) * L.len un ≤ M := hm_high n
  have hvn_bound : (kn : ℝ) * L.len vn ≤ M := by
    calc (kn : ℝ) * L.len vn
        ≤ (kn : ℝ) * (|1 / (kn : ℝ)| * ‖Y‖) :=
          mul_le_mul_of_nonneg_left (Y.len_apply_le _) hknR.le
      _ = ‖Y‖ := by rw [abs_of_pos (one_div_pos.mpr hknR)]; field_simp [hknR.ne']
      _ ≤ M := hY_norm
  have hjn_u : (jn : ℝ) * L.len un ≤ M / (N : ℝ) := by
    calc (jn : ℝ) * L.len un ≤ ((kn : ℝ) / (N : ℝ)) * L.len un :=
          mul_le_mul_of_nonneg_right hjn_le (L.len_nonneg _)
      _ = ((kn : ℝ) * L.len un) / (N : ℝ) := by ring
      _ ≤ M / (N : ℝ) := div_le_div_of_nonneg_right hun_bound hNR.le
  have hjn_v : (jn : ℝ) * L.len vn⁻¹ ≤ M / (N : ℝ) := by
    rw [L.len_inv]
    calc (jn : ℝ) * L.len vn ≤ ((kn : ℝ) / (N : ℝ)) * L.len vn :=
          mul_le_mul_of_nonneg_right hjn_le (L.len_nonneg _)
      _ = ((kn : ℝ) * L.len vn) / (N : ℝ) := by ring
      _ ≤ M / (N : ℝ) := div_le_div_of_nonneg_right hvn_bound hNR.le
  have hcomm := L.len_mul_pow_mul_inv_pow_le (a := un) (b := vn⁻¹) (n := jn)
    (hjn_u.trans hMN_bch) (hjn_v.trans hMN_bch)
  have huv_jn : L.len ((un * vn⁻¹) ^ jn) ≤ η := by
    have hrew : (un * vn⁻¹) ^ jn =
        ((un * vn⁻¹) ^ jn * ((vn⁻¹) ^ jn)⁻¹ * (un ^ jn)⁻¹) * (un ^ jn * (vn ^ jn)⁻¹) := by
      rw [inv_pow, inv_inv]; group
    rw [hrew]
    have hprod_le : L.conjConst * L.C₀ * ((jn : ℝ) * L.len un) * ((jn : ℝ) * L.len vn⁻¹) ≤
        C₁ / (N : ℝ) ^ 2 := by
      have h1 := mul_le_mul hjn_u hjn_v (mul_nonneg (Nat.cast_nonneg _) (L.len_nonneg _))
        (div_nonneg hM_pos.le hNR.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg L.conjConst_pos.le L.hC₀_nonneg)
      have hrew1 : L.conjConst * L.C₀ * (M / (N : ℝ) * (M / (N : ℝ))) = C₁ / (N : ℝ) ^ 2 := by
        simp only [C₁]; ring
      linarith
    calc L.len (((un * vn⁻¹) ^ jn * ((vn⁻¹) ^ jn)⁻¹ * (un ^ jn)⁻¹) * (un ^ jn * (vn ^ jn)⁻¹))
        ≤ L.len ((un * vn⁻¹) ^ jn * ((vn⁻¹) ^ jn)⁻¹ * (un ^ jn)⁻¹) +
            L.len (un ^ jn * (vn ^ jn)⁻¹) := L.len_mul_le _ _
      _ ≤ C₁ / (N : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2 := add_le_add (hcomm.trans hprod_le) hdn.le
      _ = η := by simp only [η]; ring
  have huv_rem : ∀ r < jn, L.len ((un * vn⁻¹) ^ r) ≤ L.r₀ / 2 := fun r hr ↦ by
    have hr_le : (r : ℝ) ≤ (jn : ℝ) := by exact_mod_cast hr.le
    calc L.len ((un * vn⁻¹) ^ r)
        ≤ (r : ℝ) * L.len (un * vn⁻¹) := L.len_pow_le _ r
      _ ≤ (jn : ℝ) * (L.len un + L.len vn⁻¹) :=
          mul_le_mul hr_le (L.len_mul_le _ _) (L.len_nonneg _) (Nat.cast_nonneg jn)
      _ = (jn : ℝ) * L.len un + (jn : ℝ) * L.len vn⁻¹ := by ring
      _ ≤ M / (N : ℝ) + M / (N : ℝ) := add_le_add hjn_u hjn_v
      _ ≤ L.r₀ / 4 + L.r₀ / 4 := add_le_add hMN_r₀ hMN_r₀
      _ = L.r₀ / 2 := by ring
  have huv_pow : ∀ l ≤ K * jn, L.len ((un * vn⁻¹) ^ l) ≤ L.r₀ := fun l hl ↦ by
    have hdecomp : (un * vn⁻¹) ^ l =
        ((un * vn⁻¹) ^ jn) ^ (l / jn) * (un * vn⁻¹) ^ (l % jn) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hdecomp]
    have hq_le : l / jn ≤ K := Nat.div_le_of_le_mul (by rwa [mul_comm])
    calc L.len (((un * vn⁻¹) ^ jn) ^ (l / jn) * (un * vn⁻¹) ^ (l % jn))
        ≤ L.len (((un * vn⁻¹) ^ jn) ^ (l / jn)) + L.len ((un * vn⁻¹) ^ (l % jn)) :=
          L.len_mul_le _ _
      _ ≤ ((l / jn : ℕ) : ℝ) * L.len ((un * vn⁻¹) ^ jn) + L.r₀ / 2 :=
          add_le_add (L.len_pow_le _ _) (huv_rem (l % jn) (Nat.mod_lt l hjn_pos))
      _ ≤ (K : ℝ) * η + L.r₀ / 2 :=
          add_le_add (mul_le_mul (by exact_mod_cast hq_le) huv_jn (L.len_nonneg _)
            (Nat.cast_nonneg K)) le_rfl
      _ ≤ L.r₀ / 2 + L.r₀ / 2 := add_le_add hK_le le_rfl
      _ = L.r₀ := by ring
  have hesc := L.escape (un * vn⁻¹) (K * jn) (Nat.mul_pos hK_pos hjn_pos) huv_pow
  rw [Nat.cast_mul] at hesc
  have hlow_Kj : (L.r₀ / 4) / η * ((kn : ℝ) / (2 * (N : ℝ))) ≤ (K : ℝ) * (jn : ℝ) :=
    mul_le_mul hK_ge hjn_ge (by positivity) (Nat.cast_nonneg K)
  have hbound : L.c₀ * ((L.r₀ / 4) / η * ((kn : ℝ) / (2 * (N : ℝ)))) * L.len (un * vn⁻¹) ≤
      L.r₀ :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow_Kj L.hc₀_pos.le)
      (L.len_nonneg _)) hesc
  have hrew : L.c₀ * ((L.r₀ / 4) / η * ((kn : ℝ) / (2 * (N : ℝ)))) * L.len (un * vn⁻¹) =
      L.r₀ * (L.c₀ * (N : ℝ) * ((kn : ℝ) * L.len (un * vn⁻¹))) / (8 * (C₁ + 1)) := by
    simp only [η]; field_simp [hNR.ne', (show (C₁ + 1 : ℝ) ≠ 0 by linarith)]; ring
  rw [hrew, div_le_iff₀ (by linarith)] at hbound
  have hcancel : L.c₀ * (N : ℝ) * ((kn : ℝ) * L.len (un * vn⁻¹)) ≤ 8 * (C₁ + 1) :=
    le_of_mul_le_mul_left hbound L.hr₀_pos
  have hlt_eps : 8 * (C₁ + 1) < L.c₀ * (N : ℝ) * ε := by
    have := (div_lt_iff₀ (mul_pos L.hc₀_pos hε)).mp hN1
    linarith
  have hlt_mul : L.c₀ * (N : ℝ) * ((kn : ℝ) * L.len (un * vn⁻¹)) < L.c₀ * (N : ℝ) * ε :=
    lt_of_le_of_lt hcancel hlt_eps
  exact lt_of_mul_lt_mul_left hlt_mul (mul_pos L.hc₀_pos hNR).le

/-- **Local surjectivity of `exp`**: `exp '' closedBall 0 (injRadius L)` is an identity
neighborhood in `G`. -/
theorem exp_closedBall_mem_nhds :
    exp '' Metric.closedBall (0 : OneParamSubgroup L) (injRadius L) ∈ 𝓝 (1 : G) := by
  by_contra hnot
  set R₁ : ℝ := injRadius L
  have hR₁_pos : 0 < R₁ := injRadius_pos L
  set R₂ : ℝ := R₁ / 2
  have hR₂_pos : 0 < R₂ := half_pos hR₁_pos
  have hR₂_le_R₁ : R₂ ≤ R₁ := half_le_self hR₁_pos.le
  have hR₂_r₀ : R₂ ≤ L.r₀ / 2 :=
    le_trans hR₂_le_R₁ (le_trans ((min_le_right _ _).trans (min_le_left _ _))
      (by linarith [L.hr₀_pos]))
  have hex_g : ∀ n : ℕ, ∃ g : G, L.len g < 1 / ((n + 1 : ℕ) : ℝ) ∧
      g ∉ exp '' Metric.closedBall (0 : OneParamSubgroup L) R₁ := fun n ↦ by
    have hopen : {g : G | L.len g < 1 / ((n + 1 : ℕ) : ℝ)} ∈ 𝓝 (1 : G) :=
      (isOpen_lt L.continuous_len continuous_const).mem_nhds
        (by simpa [L.len_one] using (by positivity : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ)))
    by_contra hall
    push Not at hall
    exact hnot (Filter.mem_of_superset hopen hall)
  choose g hg_len hg_notmem using hex_g
  have hcomp_B : IsCompact (Metric.closedBall (0 : OneParamSubgroup L) R₂) :=
    isCompact_closedBall 0 R₂
  have hne_B : (Metric.closedBall (0 : OneParamSubgroup L) R₂).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR₂_pos.le⟩
  have hex_X : ∀ n : ℕ, ∃ X ∈ Metric.closedBall (0 : OneParamSubgroup L) R₂,
      ∀ Z ∈ Metric.closedBall (0 : OneParamSubgroup L) R₂,
        L.len (g n * (exp X)⁻¹) ≤ L.len (g n * (exp Z)⁻¹) := fun n ↦ by
    have hcont : Continuous (fun X : OneParamSubgroup L ↦ L.len (g n * (exp X)⁻¹)) :=
      L.continuous_len.comp (continuous_const.mul continuous_exp.inv)
    obtain ⟨X, hXB, hmin⟩ := hcomp_B.exists_isMinOn hne_B hcont.continuousOn
    exact ⟨X, hXB, fun Z hZB ↦ hmin hZB⟩
  choose X hX_mem hX_min using hex_X
  let h : ℕ → G := fun n ↦ g n * (exp (X n))⁻¹
  have hh_ne : ∀ n : ℕ, h n ≠ 1 := fun n h1 ↦ by
    have hgx : g n = exp (X n) := mul_inv_eq_one.mp h1
    have hX_R₁ : X n ∈ Metric.closedBall (0 : OneParamSubgroup L) R₁ :=
      Metric.closedBall_subset_closedBall hR₂_le_R₁ (hX_mem n)
    exact hg_notmem n ⟨X n, hX_R₁, hgx.symm⟩
  have hh_pos : ∀ n : ℕ, 0 < L.len (h n) := fun n ↦
    lt_of_le_of_ne (L.len_nonneg _) (fun h0 ↦ hh_ne n ((L.len_eq_zero_iff).mp h0.symm))
  have hh_le_g : ∀ n : ℕ, L.len (h n) ≤ L.len (g n) := fun n ↦ by
    simpa [h, exp_zero] using hX_min n 0 (Metric.mem_closedBall_self hR₂_pos.le)
  have hh_tend0 : Tendsto (fun n : ℕ ↦ L.len (h n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ L.len_nonneg _) (fun n ↦ (hh_le_g n).trans (hg_len n).le) ?_
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hX_tend0 : Tendsto (fun n : ℕ ↦ ‖X n‖) atTop (𝓝 0) := by
    have hbi_pos : 0 < biLipConst L := biLipConst_pos L
    refine squeeze_zero (g := fun n : ℕ ↦ (2 / biLipConst L) / ((n + 1 : ℕ) : ℝ))
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have hX_r₀ : ‖X n‖ ≤ L.r₀ / 2 := by
        have h1 : ‖X n‖ ≤ R₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hX_mem n
        exact h1.trans hR₂_r₀
      have hbi := biLipschitz_lower hX_r₀
      have hexp_le : L.len (exp (X n)) ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
        have hrew : exp (X n) = (h n)⁻¹ * g n := by simp only [h]; group
        rw [hrew]
        calc L.len ((h n)⁻¹ * g n)
            ≤ L.len (h n)⁻¹ + L.len (g n) := L.len_mul_le _ _
          _ = L.len (h n) + L.len (g n) := by rw [L.len_inv]
          _ ≤ L.len (g n) + L.len (g n) := add_le_add (hh_le_g n) le_rfl
          _ ≤ 1 / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) :=
              add_le_add (hg_len n).le (hg_len n).le
          _ = 2 / ((n + 1 : ℕ) : ℝ) := by ring
      rw [show (2 / biLipConst L) / ((n + 1 : ℕ) : ℝ) =
          (2 / ((n + 1 : ℕ) : ℝ)) / biLipConst L by ring, le_div_iff₀' hbi_pos]
      exact hbi.trans hexp_le
    · simpa [Function.comp_def] using (tendsto_const_nhds (x := 2 / biLipConst L)).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨r_s, m, φ, Y, hr_s_pos, hm_pos, hm_tendTop, hφ_tendTop, hm_prod_low, hm_prod_high,
    hY_norm, hlim⟩ := extract_escape_subseq hh_pos hh_tend0
  have hcomp_tend := tendsto_mul_len_mul_inv_oneParam hm_pos hm_tendTop hm_prod_high hY_norm hlim
  have hRHS_tend : Tendsto (fun n : ℕ ↦
      (m (φ n) : ℝ) * L.len (h (φ n) * (Y (1 / (m (φ n) : ℝ)))⁻¹) +
        L.bchConst * ‖Y‖ * ‖X (φ n)‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ L.bchConst * ‖Y‖ * ‖X (φ n)‖) atTop (𝓝 0) := by
      simpa using (hX_tend0.comp hφ_tendTop).const_mul (L.bchConst * ‖Y‖)
    simpa using hcomp_tend.add h2
  have hXφ_small : ∀ᶠ n in atTop, ‖X (φ n)‖ ≤ min (R₂ / 2) (L.bchRadius / 4) := by
    have hpos : 0 < min (R₂ / 2) (L.bchRadius / 4) :=
      lt_min (half_pos hR₂_pos) (by linarith [L.bchRadius_pos])
    filter_upwards [(Metric.tendsto_nhds.mp (hX_tend0.comp hφ_tendTop)) _ hpos] with n hn
    dsimp only [Function.comp_apply] at hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    exact hn.le
  have hYφ_small : ∀ᶠ n in atTop,
      ‖(1 / (m (φ n) : ℝ)) • Y‖ ≤ min (R₂ / 2) (L.bchRadius / 4) := by
    have hpos : 0 < min (R₂ / 2) (L.bchRadius / 4) :=
      lt_min (half_pos hR₂_pos) (by linarith [L.bchRadius_pos])
    have ht : Tendsto (fun n : ℕ ↦ ‖(1 / (m (φ n) : ℝ)) • Y‖) atTop (𝓝 0) := by
      have hm_sub : Tendsto (fun n ↦ (m (φ n) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hm_tendTop
      have hdiv : Tendsto (fun n ↦ 1 / (m (φ n) : ℝ) * ‖Y‖) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hm_sub).mul_const ‖Y‖
      refine hdiv.congr fun n ↦ ?_
      have hm_posR : (0 : ℝ) < (m (φ n) : ℝ) := by exact_mod_cast hm_pos n
      rw [norm_smul', abs_of_pos (one_div_pos.mpr hm_posR)]
    filter_upwards [(Metric.tendsto_nhds.mp ht) _ hpos] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    exact hn.le
  have hlt_rs : ∀ᶠ n in atTop,
      (m (φ n) : ℝ) * L.len (h (φ n) * (Y (1 / (m (φ n) : ℝ)))⁻¹) +
        L.bchConst * ‖Y‖ * ‖X (φ n)‖ < r_s / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hRHS_tend) (r_s / 2) (half_pos hr_s_pos)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (L.len_nonneg _)) (mul_nonneg (mul_nonneg L.bchConst_nonneg Y.norm_nonneg')
        (norm_nonneg _)))] at hn
    exact hn
  obtain ⟨n, hXn, hYn, hlt⟩ := (hXφ_small.and (hYφ_small.and hlt_rs)).exists
  set kn : ℕ := m (φ n)
  have hknR : (0 : ℝ) < (kn : ℝ) := by exact_mod_cast hm_pos n
  set Z : OneParamSubgroup L := (1 / (kn : ℝ)) • Y + X (φ n)
  have hZ_mem : Z ∈ Metric.closedBall (0 : OneParamSubgroup L) R₂ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖Z‖ ≤ ‖(1 / (kn : ℝ)) • Y‖ + ‖X (φ n)‖ := norm_add_le _ _
      _ ≤ R₂ / 2 + R₂ / 2 := add_le_add (hYn.trans (min_le_left _ _)) (hXn.trans (min_le_left _ _))
      _ = R₂ := by ring
  have hAB : ‖(1 / (kn : ℝ)) • Y‖ + ‖X (φ n)‖ ≤ L.bchRadius / 2 := by
    calc ‖(1 / (kn : ℝ)) • Y‖ + ‖X (φ n)‖
        ≤ L.bchRadius / 4 + L.bchRadius / 4 :=
          add_le_add (hYn.trans (min_le_right _ _)) (hXn.trans (min_le_right _ _))
      _ = L.bchRadius / 2 := by ring
  have hbch := len_exp_mul_exp_mul_inv_exp_add_le hAB
  rw [exp_smul, norm_smul', abs_of_pos (one_div_pos.mpr hknR)] at hbch
  have hmin := hX_min (φ n) Z hZ_mem
  have hsplit : g (φ n) * (exp Z)⁻¹ =
      (h (φ n) * (Y (1 / (kn : ℝ)))⁻¹) *
        (Y (1 / (kn : ℝ)) * exp (X (φ n)) * (exp Z)⁻¹) := by
    simp only [h]; group
  have hle_min : L.len (h (φ n)) ≤
      L.len (h (φ n) * (Y (1 / (kn : ℝ)))⁻¹) +
        L.bchConst * (1 / (kn : ℝ) * ‖Y‖) * ‖X (φ n)‖ := by
    calc L.len (h (φ n))
        ≤ L.len (g (φ n) * (exp Z)⁻¹) := hmin
      _ = L.len ((h (φ n) * (Y (1 / (kn : ℝ)))⁻¹) *
            (Y (1 / (kn : ℝ)) * exp (X (φ n)) * (exp Z)⁻¹)) := by rw [hsplit]
      _ ≤ L.len (h (φ n) * (Y (1 / (kn : ℝ)))⁻¹) +
            L.len (Y (1 / (kn : ℝ)) * exp (X (φ n)) * (exp Z)⁻¹) := L.len_mul_le _ _
      _ ≤ L.len (h (φ n) * (Y (1 / (kn : ℝ)))⁻¹) +
            L.bchConst * (1 / (kn : ℝ) * ‖Y‖) * ‖X (φ n)‖ := add_le_add le_rfl hbch
  have hmul_kn := mul_le_mul_of_nonneg_left hle_min hknR.le
  have hrew : (kn : ℝ) * (L.len (h (φ n) * (Y (1 / (kn : ℝ)))⁻¹) +
        L.bchConst * (1 / (kn : ℝ) * ‖Y‖) * ‖X (φ n)‖) =
      (kn : ℝ) * L.len (h (φ n) * (Y (1 / (kn : ℝ)))⁻¹) +
        L.bchConst * ‖Y‖ * ‖X (φ n)‖ := by field_simp [hknR.ne']
  rw [hrew] at hmul_kn
  linarith [hm_prod_low n]

end LocalSurjectivity

section ExpChartAssembly

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- Every `GleasonLength G` induces a metric-and-exponential chart
`ExpChart G (OneParamSubgroup L)`. -/
theorem exists_expChart_of_gleasonLength (L : GleasonLength G) :
    Nonempty (ExpChart G (OneParamSubgroup L)) := by
  classical
  set R₁ : ℝ := injRadius L
  have hR₁_pos : 0 < R₁ := injRadius_pos L
  let K : Set (OneParamSubgroup L) := Metric.closedBall 0 R₁
  let S : Set G := exp '' K
  have hK_comp : IsCompact K := isCompact_closedBall 0 R₁
  have hS_nhds : S ∈ 𝓝 (1 : G) := exp_closedBall_mem_nhds
  have h1_int : (1 : G) ∈ interior S := mem_interior_iff_mem_nhds.mpr hS_nhds
  have hpre_nhds : exp ⁻¹' interior S ∈ 𝓝 (0 : OneParamSubgroup L) :=
    continuous_exp.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa [exp_zero] using h1_int))
  obtain ⟨R', hR'_pos, hR'_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  set R : ℝ := min (R₁ / 2) R'
  have hR_pos : 0 < R := lt_min (half_pos hR₁_pos) hR'_pos
  have hR_lt_R₁ : R < R₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₁_pos)
  have hball_K : Metric.ball (0 : OneParamSubgroup L) R ⊆ K := fun X hX ↦ by
    rw [Metric.mem_ball] at hX
    exact le_trans hX.le hR_lt_R₁.le
  have hball_int : exp '' Metric.ball (0 : OneParamSubgroup L) R ⊆ interior S := by
    rintro _ ⟨X, hX, rfl⟩
    exact hR'_sub (Metric.ball_subset_ball (min_le_right _ _) hX)
  -- Homeomorphism `K ≃ₜ S` from compact-to-T2 continuity + injectivity.
  let fK : K → S := fun x ↦ ⟨exp x.val, ⟨x.val, x.property, rfl⟩⟩
  have hfK_cont : Continuous fK :=
    (continuous_exp.comp continuous_subtypeVal).subtype_mk _
  have hfK_bij : Function.Bijective fK := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · exact Subtype.ext (exp_injOn_closedBall x.property y.property (congrArg Subtype.val hxy))
    · obtain ⟨X, hXK, hXy⟩ := y.property
      exact ⟨⟨X, hXK⟩, Subtype.ext hXy⟩
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let e : K ≃ₜ S := hfK_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fK hfK_bij)
  let V : Set G := exp '' Metric.ball (0 : OneParamSubgroup L) R
  have hV_sub_S : V ⊆ S := hball_int.trans interior_subset
  have hV_open : IsOpen V := by
    let U_K : Set K := Subtype.val ⁻¹' Metric.ball (0 : OneParamSubgroup L) R
    have hUK_open : IsOpen U_K := Metric.isOpen_ball.preimage continuous_subtypeVal
    have heUK_open : IsOpen (e '' U_K) := e.isOpenMap _ hUK_open
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp heUK_open
    have hV_eq : V = W ∩ interior S := by
      ext g
      constructor
      · rintro ⟨X, hXR, rfl⟩
        refine ⟨?_, hball_int ⟨X, hXR, rfl⟩⟩
        have hXK : X ∈ K := hball_K hXR
        have hmem : (⟨exp X, ⟨X, hXK, rfl⟩⟩ : S) ∈ e '' U_K :=
          ⟨⟨X, hXK⟩, hXR, rfl⟩
        rw [← hW_eq] at hmem
        exact hmem
      · rintro ⟨hgW, hgInt⟩
        have hgS : g ∈ S := interior_subset hgInt
        have hmem : (⟨g, hgS⟩ : S) ∈ e '' U_K := by
          rw [← hW_eq]; exact hgW
        obtain ⟨⟨X, hXK⟩, hXR, hXg⟩ := hmem
        exact ⟨X, hXR, congrArg Subtype.val hXg⟩
    rw [hV_eq]
    exact hW_open.inter isOpen_interior
  let log : G → OneParamSubgroup L := fun g ↦ if hg : g ∈ S then (e.symm ⟨g, hg⟩).val else 0
  have hlog_exp : ∀ X ∈ Metric.ball (0 : OneParamSubgroup L) R, log (exp X) = X := fun X hX ↦ by
    have hXK : X ∈ K := hball_K hX
    have hmem : exp X ∈ S := ⟨X, hXK, rfl⟩
    simp only [log, dite_eq_left hmem]
    have h1 : e ⟨X, hXK⟩ = ⟨exp X, hmem⟩ := rfl
    have h2 : e.symm ⟨exp X, hmem⟩ = ⟨X, hXK⟩ := by
      rw [← h1, e.symm_apply_apply]
    exact congrArg Subtype.val h2
  have hexp_log : ∀ g ∈ V, exp (log g) = g := fun g hg ↦ by
    obtain ⟨X, hXR, rfl⟩ := hg
    rw [hlog_exp X hXR]
  have hmaps_log : Set.MapsTo log V (Metric.ball 0 R) := fun g hg ↦ by
    obtain ⟨X, hXR, rfl⟩ := hg
    rwa [hlog_exp X hXR]
  have hcont_log : ContinuousOn log V := by
    have hS_cont : ContinuousOn log S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : S.domRestrict log = fun y : S ↦ (e.symm y).val := by
        funext y
        simp only [Set.domRestrict_apply, log, dite_eq_left y.property]
      rw [heq]
      exact continuous_subtypeVal.comp e.symm.continuous
    exact hS_cont.mono hV_sub_S
  have hR_r₀ : R ≤ L.r₀ / 2 :=
    le_trans hR_lt_R₁.le (le_trans ((min_le_right _ _).trans (min_le_left _ _))
      (by linarith [L.hr₀_pos]))
  have hR_bch : R ≤ L.bchRadius / 4 :=
    le_trans hR_lt_R₁.le ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨{
    len := L.len
    len_nonneg := L.len_nonneg
    len_one := L.len_one
    len_inv := L.len_inv
    len_mul_le := L.len_mul_le
    tendsto_len_nhds_one := L.tendsto_len_nhds_one
    continuous_len := L.continuous_len
    exp := exp
    continuous_exp := continuous_exp
    exp_zero := exp_zero
    exp_add_smul := exp_add_smul
    Ad := Ad
    ad := ad
    conj_exp := conj_exp
    Ad_exp := Ad_exp
    R := R
    hR_pos := hR_pos
    log := log
    V := V
    isOpen_V := hV_open
    one_mem_V := ⟨0, Metric.mem_ball_self hR_pos, exp_zero⟩
    continuousOn_log := hcont_log
    mapsTo_exp := fun X hX ↦ ⟨X, hX, rfl⟩
    mapsTo_log := hmaps_log
    log_exp := hlog_exp
    exp_log := hexp_log
    c₁ := biLipConst L
    hc₁_pos := biLipConst_pos L
    c₂ := 1
    hc₂_pos := zero_lt_one
    len_exp_lower := fun X hX ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hX
      exact biLipschitz_lower (le_trans hX.le hR_r₀)
    len_exp_upper := fun X _ ↦ by
      rw [one_mul]; exact len_exp_le X
    C := L.bchConst
    hC_nonneg := L.bchConst_nonneg
    bch_quad := fun A hA B hB ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hA hB
      exact len_exp_mul_exp_mul_inv_exp_add_le (by linarith)
  }⟩

end ExpChartAssembly

end OneParamSubgroup

/-- **Gleason–Montgomery–Zippin NSS-Implies-Lie Theorem**: every locally compact Hausdorff
topological group with no small subgroups is a finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_of_hasNoSmallSubgroups {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (hNSS : HasNoSmallSubgroups G) :
    IsFiniteDimRealLieGroup G := by
  obtain ⟨L⟩ := exists_gleasonLength_of_hasNoSmallSubgroups hNSS
  obtain ⟨chart⟩ := OneParamSubgroup.exists_expChart_of_gleasonLength L
  exact chart.isFiniteDimRealLieGroup

end TopologicalGroup
