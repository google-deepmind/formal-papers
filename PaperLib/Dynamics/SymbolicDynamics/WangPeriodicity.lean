/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.WangTiling

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

/-!
# Double Periodicity of Periodic Finite Wang Tile Sets

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
any finite Wang tile set `T : Set (WangTile I J)` admitting a periodic valid tiling of `ℤ × ℤ`
also admits a valid tiling with two linearly independent periods (equivalently, a valid tiling
invariant under both `(p, 0)` and `(0, p)` for some integer `p > 0`). Consequently, for finite
Wang tile sets, having no periodic tiling is equivalent to having no valid tiling with linearly
independent periods. We also construct the infinite vertical-counter Wang tile set
`Dynamics.infiniteVerticalCounterWangSet : Set (WangTile Unit ℤ)` showing that finiteness of `T`
cannot be dropped.

## Main definitions

* `Dynamics.infiniteVerticalCounterTile`: vertical-counter tile `⟨(), y + 1, (), y⟩` over
  horizontal color `Unit` and vertical color `ℤ`.
* `Dynamics.infiniteVerticalCounterWangSet`: infinite vertical-counter Wang tile set
  `{⟨(), y + 1, (), y⟩ | y : ℤ}`.
* `Dynamics.infiniteVerticalCounterConfig`: `(1, 0)`-periodic configuration
  `(x, y) ↦ ⟨(), y + 1, (), y⟩`.

## Main results

* `Dynamics.WangSet.exists_hasIndependentPeriods_of_hasPeriodicTiling`,
  `Dynamics.WangSet.exists_hasIndependentPeriods_of_finite`: every finite Wang tile set with a
  periodic valid tiling admits a valid tiling with linearly independent periods.
* `Dynamics.WangSet.hasPeriodicTiling_iff_exists_hasIndependentPeriods`,
  `Dynamics.WangSet.hasPeriodicTiling_iff_exists_pos_axis_periods`: equivalence between periodic
  tilings, tilings with linearly independent periods, and square-torus periodic tilings for finite
  Wang tile sets.
* `Dynamics.WangSet.hasNoPeriodicTiling_iff_forall_not_hasIndependentPeriods`,
  `Dynamics.WangSet.hasNoPeriodicTiling_of_forall_not_hasIndependentPeriods`,
  `Dynamics.WangSet.isAperiodic_iff_forall_not_hasIndependentPeriods`: characterizations of
  non-periodicity and aperiodicity of finite Wang tile sets via linearly independent periods.
* `Dynamics.infinite_infiniteVerticalCounterWangSet`,
  `Dynamics.isWangTiling_infiniteVerticalCounterConfig`,
  `Dynamics.hasPeriodicTiling_infiniteVerticalCounterWangSet`,
  `Dynamics.not_hasIndependentPeriods_infiniteVerticalCounterWangSet`,
  `Dynamics.not_exists_hasIndependentPeriods_infiniteVerticalCounterWangSet`: sharpness witness
  showing that an infinite Wang tile set can admit a `(1, 0)`-periodic valid tiling while admitting
  no valid tiling with linearly independent periods.

## References

* M. Baake and U. Grimm, *Aperiodic Order*, Vol. 1, Encyclopedia of Mathematics and Its
  Applications, Cambridge University Press, 2013, `doi:10.1017/cbo9781139025256`, Proposition 5.9.
* R. Berger, *The undecidability of the domino problem*, Mem. Amer. Math. Soc. **66** (1966),
  `doi:10.1090/memo/0066`.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer, 2010,
  `doi:10.1007/978-3-642-14034-1`.
* H. Wang, *Proving theorems by pattern recognition — II*, Bell System Tech. J. **40** (1961),
  1–41, `doi:10.1002/j.1538-7305.1961.tb03975.x`.

## Tags

symbolic dynamics, Wang tiling, double periodicity, aperiodicity, subshift of finite type
-/

public section

open Set SymbolicDynamics.FullShift

namespace Dynamics

/-! ### Euclidean division and remainder helpers for modular strip folding -/

private theorem ediv_emod_eq_of_decomp {z m q r : ℤ} (hm : 0 < m) (hr0 : 0 ≤ r) (hrm : r < m)
    (hz : z = m * q + r) : z / m = q ∧ z % m = r := by
  subst hz
  refine ⟨?_, ?_⟩
  · rw [Int.mul_add_ediv_left q r hm.ne', Int.ediv_eq_zero_of_lt hr0 hrm, add_zero]
  · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrm]

private theorem emod_eq_of_decomp {z m r : ℤ} (q : ℤ) (hm : 0 < m) (hr0 : 0 ≤ r) (hrm : r < m)
    (hz : z = m * q + r) : z % m = r :=
  (ediv_emod_eq_of_decomp hm hr0 hrm hz).2

private theorem ediv_add_right_self (z : ℤ) {m : ℤ} (hm : 0 < m) : (z + m) / m = z / m + 1 := by
  have h : z + m = z + m * 1 := by ring
  rw [h, Int.add_mul_ediv_left z 1 hm.ne']

private theorem ediv_emod_add_one_of_lt {z m : ℤ} (hm : 0 < m) (h : z % m < m - 1) :
    (z + 1) / m = z / m ∧ (z + 1) % m = z % m + 1 := by
  have hdiv : m * (z / m) + z % m = z := Int.mul_ediv_add_emod z m
  have h0 : 0 ≤ z % m := Int.emod_nonneg z hm.ne'
  refine ediv_emod_eq_of_decomp hm (by omega) (by omega) ?_
  calc
    z + 1 = (m * (z / m) + z % m) + 1 := by rw [hdiv]
    _ = m * (z / m) + (z % m + 1) := by ring

private theorem ediv_emod_add_one_of_eq {z m : ℤ} (hm : 0 < m) (h : z % m = m - 1) :
    (z + 1) / m = z / m + 1 ∧ (z + 1) % m = 0 := by
  have hdiv : m * (z / m) + z % m = z := Int.mul_ediv_add_emod z m
  refine ediv_emod_eq_of_decomp hm (le_refl 0) hm ?_
  calc
    z + 1 = (m * (z / m) + z % m) + 1 := by rw [hdiv]
    _ = m * (z / m) + (m - 1) + 1 := by rw [h]
    _ = m * (z / m + 1) + 0 := by ring

private theorem exists_lt_map_eq_of_finite {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ f k₁ = f k₂ := by
  obtain ⟨k₁, k₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨k₁, k₂, hlt, heq⟩
  · exact ⟨k₂, k₁, hgt, heq.symm⟩

/-! ### Double periodicity of periodic finite Wang tile sets -/

private theorem exists_hasIndependentPeriods_of_vert_period {I J : Type*}
    {T : Set (WangTile I J)} [Finite ↥T] {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling T w)
    {p : ℕ} (hp : 0 < p) (hper : shift (0, (p : ℤ)) w = w) :
    ∃ w' : ℤ × ℤ → WangTile I J, IsWangTiling T w' ∧ HasIndependentPeriods w' := by
  have hpz : 0 < (p : ℤ) := Int.natCast_pos.mpr hp
  -- Step 1: Reduce vertical coordinates modulo `p` and find two identical columns via pigeonhole.
  have hw_mod : ∀ x y : ℤ, w (x, y) = w (x, y % (p : ℤ)) := fun x y ↦ by
    have hmul := congrFun (shift_zsmul_eq hper (y / (p : ℤ))) (x, y % (p : ℤ))
    have hy : (y / (p : ℤ)) * (p : ℤ) + y % (p : ℤ) = y := by
      calc
        (y / (p : ℤ)) * (p : ℤ) + y % (p : ℤ) = (p : ℤ) * (y / (p : ℤ)) + y % (p : ℤ) := by ring
        _ = y := Int.mul_ediv_add_emod y (p : ℤ)
    have hsh : shift ((y / (p : ℤ)) • ((0 : ℤ), (p : ℤ))) w (x, y % (p : ℤ)) = w (x, y) := by
      simp [shift_apply, hy]
    exact hsh.symm.trans hmul
  let col : ℕ → Fin p → ↥T := fun k j ↦ ⟨w ((k : ℤ), (j.val : ℤ)), hw.mem _⟩
  obtain ⟨k₁, k₂, hklt, hcol⟩ := exists_lt_map_eq_of_finite col
  have hw_col : ∀ y : ℤ, w ((k₁ : ℤ), y) = w ((k₂ : ℤ), y) := fun y ↦ by
    have hr0 : 0 ≤ y % (p : ℤ) := Int.emod_nonneg y hpz.ne'
    have hrp : y % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos y hpz
    let j : Fin p := ⟨(y % (p : ℤ)).toNat, by omega⟩
    have hj : (j.val : ℤ) = y % (p : ℤ) := by dsimp only [j]; omega
    have hjeq : w ((k₁ : ℤ), (j.val : ℤ)) = w ((k₂ : ℤ), (j.val : ℤ)) :=
      congrArg Subtype.val (congrFun hcol j)
    rw [hw_mod (k₁ : ℤ) y, hw_mod (k₂ : ℤ) y, ← hj, hjeq]
  -- Step 2: Fold the horizontal strip `[k₁, k₂)` into a doubly periodic tiling `w'`.
  let q : ℤ := (k₂ : ℤ) - (k₁ : ℤ)
  have hq : 0 < q := by omega
  let w' : ℤ × ℤ → WangTile I J := fun n ↦ w ((k₁ : ℤ) + n.1 % q, n.2)
  have hcfg := isWangConfig_iff_int.mp hw.isWangConfig
  -- Step 3: Verify valid Wang tiling and linearly independent periods `(q, 0)` and `(0, p)`.
  refine ⟨w', isWangTiling_iff.mpr ⟨fun _ ↦ hw.mem _, isWangConfig_iff_int.mpr fun x y ↦ ?_⟩,
    hasIndependentPeriods_iff.mpr ⟨(q, 0), (0, (p : ℤ)), ?_, ?_, ?_⟩⟩
  · refine ⟨?_, (hcfg ((k₁ : ℤ) + x % q) y).2⟩
    have hrq : x % q < q := Int.emod_lt_of_pos x hq
    by_cases hlt : x % q < q - 1
    · have hstep := (ediv_emod_add_one_of_lt hq hlt).2
      have hidx : (k₁ : ℤ) + (x + 1) % q = (k₁ : ℤ) + x % q + 1 := by omega
      simpa only [w', hidx] using (hcfg ((k₁ : ℤ) + x % q) y).1
    · have heq : x % q = q - 1 := by omega
      have hstep := (ediv_emod_add_one_of_eq hq heq).2
      have hk2 : (k₁ : ℤ) + (q - 1) + 1 = (k₂ : ℤ) := by omega
      have hew := (hcfg ((k₁ : ℤ) + (q - 1)) y).1
      rw [hk2, ← hw_col y] at hew
      simpa only [w', heq, hstep, add_zero] using hew
  · refine funext fun ⟨x, y⟩ ↦ ?_
    have hqx : (q + x) % q = x % q := by
      rw [Int.add_comm]
      exact Int.add_emod_right x q
    simp [w', shift_apply, hqx]
  · refine funext fun ⟨x, y⟩ ↦ ?_
    simpa [w', shift_apply] using congrFun hper ((k₁ : ℤ) + x % q, y)
  · simpa using (Int.mul_pos hq hpz).ne'

private theorem foldedSeam_eq {I J : Type*} {w : ℤ × ℤ → WangTile I J}
    {s₁ P b s : ℤ} {B : ℕ} (hP : 0 < P) (hb : B = b.natAbs) (hBP : (B : ℤ) + 1 ≤ P)
    (hpatch0 : ∀ j : ℤ, -(B : ℤ) ≤ j → j ≤ (B : ℤ) → w (0, s₁ + j) = w (0, s₁ + P + j)) :
    w (0, s₁ + s % P - b) = w (0, s₁ + (s - b) % P) := by
  let u : ℤ := s % P
  have hu0 : 0 ≤ u := Int.emod_nonneg s hP.ne'
  have huP : u < P := Int.emod_lt_of_pos s hP
  have hdiv_s : P * (s / P) + u = s := Int.mul_ediv_add_emod s P
  have hB : -(B : ℤ) ≤ b ∧ b ≤ (B : ℤ) := by
    rcases Int.natAbs_eq b with h | h <;> omega
  by_cases hub0 : u - b < 0
  · let j : ℤ := u - b
    have hj1 : -(B : ℤ) ≤ j := by omega
    have hj2 : j ≤ (B : ℤ) := by omega
    have hrem : (s - b) % P = j + P := by
      refine emod_eq_of_decomp (s / P - 1) hP (by omega) (by omega) ?_
      calc
        s - b = (P * (s / P) + u) - b := by rw [hdiv_s]
        _ = P * (s / P - 1) + (j + P) := by dsimp only [j]; ring
    have hp0 := hpatch0 j hj1 hj2
    have hidx1 : s₁ + u - b = s₁ + j := by omega
    have hidx2 : s₁ + (j + P) = s₁ + P + j := by omega
    rw [hrem, hidx1, hidx2, hp0]
  · by_cases hubP : u - b < P
    · have hrem : (s - b) % P = u - b := by
        refine emod_eq_of_decomp (s / P) hP (by omega) hubP ?_
        calc
          s - b = (P * (s / P) + u) - b := by rw [hdiv_s]
          _ = P * (s / P) + (u - b) := by ring
      have hidx : s₁ + u - b = s₁ + (u - b) := by omega
      rw [hrem, hidx]
    · let j : ℤ := u - b - P
      have hj1 : -(B : ℤ) ≤ j := by omega
      have hj2 : j ≤ (B : ℤ) := by omega
      have hrem : (s - b) % P = j := by
        refine emod_eq_of_decomp (s / P + 1) hP (by omega) (by omega) ?_
        calc
          s - b = (P * (s / P) + u) - b := by rw [hdiv_s]
          _ = P * (s / P + 1) + j := by dsimp only [j]; ring
      have hp0 := (hpatch0 j hj1 hj2).symm
      have hidx : s₁ + u - b = s₁ + P + j := by omega
      rw [hrem, hidx, hp0]

private theorem exists_hasIndependentPeriods_of_pos_horiz_period {I J : Type*}
    {T : Set (WangTile I J)} [Finite ↥T] {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling T w)
    {a b : ℤ} (ha : 0 < a) (hper : shift (a, b) w = w) :
    ∃ w' : ℤ × ℤ → WangTile I J, IsWangTiling T w' ∧ HasIndependentPeriods w' := by
  -- Step 1: Extract the strip-boundary identity and find two matching rectangular patches.
  have hbase : ∀ s : ℤ, w (a, s) = w (0, s - b) := fun s ↦ by
    have h := congrFun hper (0, s - b)
    have hbs : b + (s - b) = s := by omega
    simpa [shift_apply, hbs] using h
  let B : ℕ := b.natAbs
  let aNat : ℕ := a.toNat
  let patch : ℕ → Fin aNat × Fin (2 * B + 1) → ↥T := fun k p ↦
    ⟨w ((p.1.val : ℤ), (k : ℤ) * ((B : ℤ) + 1) + (p.2.val : ℤ) - (B : ℤ)), hw.mem _⟩
  obtain ⟨k₁, k₂, hklt, hpeq⟩ := exists_lt_map_eq_of_finite patch
  let s₁ : ℤ := (k₁ : ℤ) * ((B : ℤ) + 1)
  let s₂ : ℤ := (k₂ : ℤ) * ((B : ℤ) + 1)
  let P : ℤ := s₂ - s₁
  have hBP : (B : ℤ) + 1 ≤ P := by
    have hk1 : (1 : ℤ) ≤ (k₂ : ℤ) - (k₁ : ℤ) := by omega
    have hmul : ((B : ℤ) + 1) * 1 ≤ ((B : ℤ) + 1) * ((k₂ : ℤ) - (k₁ : ℤ)) :=
      Int.mul_le_mul_of_nonneg_left hk1 (by omega)
    have hsub : ((B : ℤ) + 1) * ((k₂ : ℤ) - (k₁ : ℤ)) = P := by
      dsimp only [P, s₁, s₂]
      ring
    omega
  have hP : 0 < P := by omega
  have hpatch : ∀ r j : ℤ, 0 ≤ r → r < a → -(B : ℤ) ≤ j → j ≤ (B : ℤ) →
      w (r, s₁ + j) = w (r, s₁ + P + j) := fun r j hr0 hra hj1 hj2 ↦ by
    let ir : Fin aNat := ⟨r.toNat, by omega⟩
    let ij : Fin (2 * B + 1) := ⟨(j + (B : ℤ)).toNat, by omega⟩
    have hir : (ir.val : ℤ) = r := by dsimp only [ir]; omega
    have hij1 : s₁ + (ij.val : ℤ) - (B : ℤ) = s₁ + j := by dsimp only [ij]; omega
    have hij2 : s₂ + (ij.val : ℤ) - (B : ℤ) = s₁ + P + j := by dsimp only [ij]; omega
    have heval : w ((ir.val : ℤ), s₁ + (ij.val : ℤ) - (B : ℤ)) =
        w ((ir.val : ℤ), s₂ + (ij.val : ℤ) - (B : ℤ)) :=
      congrArg Subtype.val (congrFun hpeq (ir, ij))
    rwa [hir, hij1, hij2] at heval
  -- Step 2: Fold the strip `[0, a) × [s₁, s₁ + P)` across `ℤ × ℤ` via modular shear coordinates.
  let w' : ℤ × ℤ → WangTile I J := fun n ↦ w (n.1 % a, s₁ + (n.2 - (n.1 / a) * b) % P)
  have hcfg := isWangConfig_iff_int.mp hw.isWangConfig
  -- Step 3: Verify tile membership, horizontal/vertical edge matching, and periods `(a, b)`,
  -- `(0, P)`.
  refine ⟨w', isWangTiling_iff.mpr ⟨fun _ ↦ hw.mem _, isWangConfig_iff_int.mpr fun x y ↦ ?_⟩,
    hasIndependentPeriods_iff.mpr ⟨(a, b), (0, P), ?_, ?_, ?_⟩⟩
  · let r : ℤ := x % a
    let q : ℤ := x / a
    let s : ℤ := y - q * b
    let u : ℤ := s % P
    have hr0 : 0 ≤ r := Int.emod_nonneg x ha.ne'
    have hra : r < a := Int.emod_lt_of_pos x ha
    have huP : u < P := Int.emod_lt_of_pos s hP
    refine ⟨?_, ?_⟩
    · by_cases hrlt : r < a - 1
      · obtain ⟨hq1, hr1⟩ := ediv_emod_add_one_of_lt ha hrlt
        simpa only [w', r, q, s, u, hq1, hr1] using (hcfg r (s₁ + u)).1
      · have hreq : r = a - 1 := by omega
        obtain ⟨hq1, hr1⟩ := ediv_emod_add_one_of_eq ha hreq
        have hys : y - (q + 1) * b = s - b := by
          dsimp only [s]
          ring
        have hew : (w (a - 1, s₁ + u)).east = (w (0, s₁ + u - b)).west := by
          have h := (hcfg (a - 1) (s₁ + u)).1
          have ha1 : a - 1 + 1 = a := by omega
          rw [ha1, hbase (s₁ + u)] at h
          exact h
        have hseam := foldedSeam_eq hP rfl hBP (hpatch 0 · (le_refl 0) ha) (s := s)
        rw [hseam] at hew
        simpa only [w', r, q, s, u, hreq, hq1, hr1, hys] using hew
    · have hys : y + 1 - q * b = s + 1 := by omega
      by_cases hult : u < P - 1
      · have hu1 := (ediv_emod_add_one_of_lt hP hult).2
        have hidx : s₁ + (u + 1) = s₁ + u + 1 := by omega
        simpa only [w', r, q, s, u, hys, hu1, hidx] using (hcfg r (s₁ + u)).2
      · have hueq : u = P - 1 := by omega
        have hu1 := (ediv_emod_add_one_of_eq hP hueq).2
        have hp0 : w (r, s₁) = w (r, s₁ + P) := by
          simpa using hpatch r 0 hr0 hra (by omega) (by omega)
        have hns := (hcfg r (s₁ + (P - 1))).2
        have hidx : s₁ + (P - 1) + 1 = s₁ + P := by omega
        rw [hidx, ← hp0] at hns
        simpa only [w', r, q, s, u, hueq, hys, hu1, add_zero] using hns
  · refine funext fun ⟨x, y⟩ ↦ ?_
    have hax_mod : (a + x) % a = x % a := by
      rw [Int.add_comm]
      exact Int.add_emod_right x a
    have hax_div : (a + x) / a = x / a + 1 := by
      rw [Int.add_comm]
      exact ediv_add_right_self x ha
    have hby : b + y - (x / a + 1) * b = y - (x / a) * b := by ring
    simp [w', shift_apply, hax_mod, hax_div, hby]
  · refine funext fun ⟨x, y⟩ ↦ ?_
    have hPy : (P + y - (x / a) * b) % P = (y - (x / a) * b) % P := by
      have heq : P + y - (x / a) * b = y - (x / a) * b + P := by ring
      rw [heq]
      exact Int.add_emod_right _ P
    simp [w', shift_apply, hPy]
  · simpa using (Int.mul_pos ha hP).ne'

namespace WangSet

variable {I J : Type*}

/-- Every finite Wang tile set admitting a periodic valid tiling of `ℤ × ℤ` also admits a valid
tiling with two linearly independent periods. -/
theorem exists_hasIndependentPeriods_of_hasPeriodicTiling {T : Set (WangTile I J)} [Finite ↥T]
    (h : WangSet.HasPeriodicTiling T) :
    ∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w ∧ HasIndependentPeriods w := by
  rcases hasPeriodicTiling_iff.mp h with ⟨w, hw, hper⟩
  rcases isPeriodicConfig_iff.mp hper with ⟨⟨a, b⟩, hab0, hsh⟩
  rcases lt_trichotomy a 0 with haneg | rfl | hapos
  · have hsh_neg : shift (-a, -b) w = w := shift_neg_eq hsh
    exact exists_hasIndependentPeriods_of_pos_horiz_period hw (by omega) hsh_neg
  · have hb0 : b ≠ 0 := fun hb ↦ hab0 (by simp [hb])
    let p : ℕ := b.natAbs
    have hp : 0 < p := Int.natAbs_pos.mpr hb0
    rcases Int.natAbs_eq b with hb | hb
    · rw [hb] at hsh
      exact exists_hasIndependentPeriods_of_vert_period hw hp hsh
    · rw [hb] at hsh
      have hneg : -((0 : ℤ), -(p : ℤ)) = (0, (p : ℤ)) := by ext <;> simp
      have hsh_neg := shift_neg_eq hsh
      rw [hneg] at hsh_neg
      exact exists_hasIndependentPeriods_of_vert_period hw hp hsh_neg
  · exact exists_hasIndependentPeriods_of_pos_horiz_period hw hapos hsh

/-- `Set.Finite` variant of `Dynamics.WangSet.exists_hasIndependentPeriods_of_hasPeriodicTiling`.
-/
theorem exists_hasIndependentPeriods_of_finite {T : Set (WangTile I J)} (hTf : T.Finite)
    (h : WangSet.HasPeriodicTiling T) :
    ∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w ∧ HasIndependentPeriods w :=
  @exists_hasIndependentPeriods_of_hasPeriodicTiling I J T hTf.to_subtype h

/-- Over a finite Wang tile set `T`, admitting a periodic valid tiling is equivalent to admitting a
valid tiling with linearly independent periods. -/
theorem hasPeriodicTiling_iff_exists_hasIndependentPeriods {T : Set (WangTile I J)} [Finite ↥T] :
    WangSet.HasPeriodicTiling T ↔
      ∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w ∧ HasIndependentPeriods w :=
  ⟨exists_hasIndependentPeriods_of_hasPeriodicTiling,
    fun ⟨w, hw, hip⟩ ↦ hasPeriodicTiling_iff.mpr ⟨w, hw, hip.isPeriodicConfig⟩⟩

/-- Over a finite Wang tile set `T`, admitting a periodic valid tiling is equivalent to admitting a
valid tiling fixed by both `(p, 0)` and `(0, p)` for some positive integer `p > 0`. -/
theorem hasPeriodicTiling_iff_exists_pos_axis_periods {T : Set (WangTile I J)} [Finite ↥T] :
    WangSet.HasPeriodicTiling T ↔
      ∃ (p : ℕ) (w : ℤ × ℤ → WangTile I J), 0 < p ∧ IsWangTiling T w ∧
        SymbolicDynamics.FullShift.shift ((p : ℤ), (0 : ℤ)) w = w ∧
        SymbolicDynamics.FullShift.shift ((0 : ℤ), (p : ℤ)) w = w := by
  rw [hasPeriodicTiling_iff_exists_hasIndependentPeriods]
  constructor
  · rintro ⟨w, hw, hip⟩
    obtain ⟨p, hp, hp0, h0p⟩ := hasIndependentPeriods_iff_exists_pos_axis_periods.mp hip
    exact ⟨p, w, hp, hw, hp0, h0p⟩
  · rintro ⟨p, w, hp, hw, hp0, h0p⟩
    exact ⟨w, hw, hasIndependentPeriods_iff_exists_pos_axis_periods.mpr ⟨p, hp, hp0, h0p⟩⟩

/-- A finite Wang tile set `T` has no periodic tiling if and only if no valid `T`-tiling has
linearly independent periods. -/
theorem hasNoPeriodicTiling_iff_forall_not_hasIndependentPeriods
    {T : Set (WangTile I J)} [Finite ↥T] :
    WangSet.HasNoPeriodicTiling T ↔
      ∀ w : ℤ × ℤ → WangTile I J, IsWangTiling T w → ¬ HasIndependentPeriods w := by
  rw [hasNoPeriodicTiling_iff_not_hasPeriodicTiling,
    hasPeriodicTiling_iff_exists_hasIndependentPeriods]
  exact ⟨fun h w hw hip ↦ h ⟨w, hw, hip⟩, fun h ⟨w, hw, hip⟩ ↦ h w hw hip⟩

/-- `Set.Finite` criterion deducing `Dynamics.WangSet.HasNoPeriodicTiling T` from the absence of
valid `T`-tilings with linearly independent periods. -/
theorem hasNoPeriodicTiling_of_forall_not_hasIndependentPeriods {T : Set (WangTile I J)}
    (hTf : T.Finite)
    (h : ∀ w : ℤ × ℤ → WangTile I J, IsWangTiling T w → ¬ HasIndependentPeriods w) :
    WangSet.HasNoPeriodicTiling T :=
  (@hasNoPeriodicTiling_iff_forall_not_hasIndependentPeriods I J T hTf.to_subtype).mpr h

/-- A finite Wang tile set `T` is aperiodic if and only if it admits a valid tiling of `ℤ × ℤ` and
no valid `T`-tiling has linearly independent periods. -/
theorem isAperiodic_iff_forall_not_hasIndependentPeriods {T : Set (WangTile I J)} [Finite ↥T] :
    WangSet.IsAperiodic T ↔
      (∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w) ∧
        ∀ w : ℤ × ℤ → WangTile I J, IsWangTiling T w → ¬ HasIndependentPeriods w := by
  rw [isAperiodic_iff, hasNoPeriodicTiling_iff_forall_not_hasIndependentPeriods]

end WangSet

/-! ### Sharpness of finiteness: infinite vertical-counter Wang tile set -/

section InfiniteCounterSharpness

/-- Vertical-counter Wang tile `⟨(), y + 1, (), y⟩` over horizontal color `Unit` and vertical
color `ℤ`. -/
@[expose] def infiniteVerticalCounterTile (y : ℤ) : WangTile Unit ℤ := ⟨(), y + 1, (), y⟩

/-- Definitional unfolding of `Dynamics.infiniteVerticalCounterTile`. -/
theorem infiniteVerticalCounterTile_def (y : ℤ) :
    infiniteVerticalCounterTile y = ⟨(), y + 1, (), y⟩ := rfl

/-- East edge color of `Dynamics.infiniteVerticalCounterTile y`. -/
@[simp, grind =] theorem infiniteVerticalCounterTile_east (y : ℤ) :
    (infiniteVerticalCounterTile y).east = () := rfl

/-- North edge color of `Dynamics.infiniteVerticalCounterTile y`. -/
@[simp, grind =] theorem infiniteVerticalCounterTile_north (y : ℤ) :
    (infiniteVerticalCounterTile y).north = y + 1 := rfl

/-- West edge color of `Dynamics.infiniteVerticalCounterTile y`. -/
@[simp, grind =] theorem infiniteVerticalCounterTile_west (y : ℤ) :
    (infiniteVerticalCounterTile y).west = () := rfl

/-- South edge color of `Dynamics.infiniteVerticalCounterTile y`. -/
@[simp, grind =] theorem infiniteVerticalCounterTile_south (y : ℤ) :
    (infiniteVerticalCounterTile y).south = y := rfl

/-- Infinite vertical-counter Wang tile set `{⟨(), y + 1, (), y⟩ | y : ℤ}` over `Unit` and `ℤ`,
separating periodic tilings from doubly periodic tilings when `T` is infinite. -/
@[expose] def infiniteVerticalCounterWangSet : Set (WangTile Unit ℤ) :=
  range infiniteVerticalCounterTile

/-- Definitional unfolding of `Dynamics.infiniteVerticalCounterWangSet`. -/
theorem infiniteVerticalCounterWangSet_def :
    infiniteVerticalCounterWangSet = range infiniteVerticalCounterTile := rfl

/-- Membership characterization of `Dynamics.infiniteVerticalCounterWangSet`. -/
@[simp, grind =] theorem mem_infiniteVerticalCounterWangSet_iff {t : WangTile Unit ℤ} :
    t ∈ infiniteVerticalCounterWangSet ↔ ∃ y : ℤ, infiniteVerticalCounterTile y = t := Iff.rfl

/-- `infiniteVerticalCounterWangSet` is an infinite set of Wang tiles. -/
theorem infinite_infiniteVerticalCounterWangSet : infiniteVerticalCounterWangSet.Infinite :=
  infinite_range_of_injective fun _ _ h ↦ by simpa using congrArg WangTile.south h

/-- Horizontal-strip vertical-counter configuration `(x, y) ↦ ⟨(), y + 1, (), y⟩`. -/
@[expose] def infiniteVerticalCounterConfig (n : ℤ × ℤ) : WangTile Unit ℤ :=
  infiniteVerticalCounterTile n.2

/-- Definitional unfolding of `Dynamics.infiniteVerticalCounterConfig`. -/
theorem infiniteVerticalCounterConfig_def (n : ℤ × ℤ) :
    infiniteVerticalCounterConfig n = infiniteVerticalCounterTile n.2 := rfl

/-- Coordinate evaluation of `Dynamics.infiniteVerticalCounterConfig`. -/
@[simp, grind =] theorem infiniteVerticalCounterConfig_apply (n : ℤ × ℤ) :
    infiniteVerticalCounterConfig n = infiniteVerticalCounterTile n.2 := rfl

/-- `infiniteVerticalCounterConfig` is a valid Wang tiling by `infiniteVerticalCounterWangSet`. -/
theorem isWangTiling_infiniteVerticalCounterConfig :
    IsWangTiling infiniteVerticalCounterWangSet infiniteVerticalCounterConfig :=
  isWangTiling_iff.mpr ⟨fun n ↦ ⟨n.2, rfl⟩, isWangConfig_iff_int.mpr fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- `infiniteVerticalCounterWangSet` admits a `(1, 0)`-periodic valid Wang tiling. -/
theorem hasPeriodicTiling_infiniteVerticalCounterWangSet :
    WangSet.HasPeriodicTiling infiniteVerticalCounterWangSet := by
  refine WangSet.hasPeriodicTiling_iff.mpr
    ⟨infiniteVerticalCounterConfig, isWangTiling_infiniteVerticalCounterConfig, ?_⟩
  refine isPeriodicConfig_iff.mpr ⟨(1, 0), by decide, ?_⟩
  exact funext fun ⟨_, _⟩ ↦ by simp [shift_apply]

/-- No valid tiling of `infiniteVerticalCounterWangSet` has linearly independent periods. -/
theorem not_hasIndependentPeriods_infiniteVerticalCounterWangSet
    {w : ℤ × ℤ → WangTile Unit ℤ} (hw : IsWangTiling infiniteVerticalCounterWangSet w) :
    ¬ HasIndependentPeriods w := by
  intro hip
  obtain ⟨p, hp, _, h0p⟩ := hasIndependentPeriods_iff_exists_pos_axis_periods.mp hip
  have hcfg := isWangConfig_iff_int.mp hw.isWangConfig
  have hstep : ∀ y : ℤ, (w (0, y + 1)).south = (w (0, y)).south + 1 := fun y ↦ by
    obtain ⟨c, hc⟩ := mem_infiniteVerticalCounterWangSet_iff.mp (hw.mem (0, y))
    have hns := (hcfg 0 y).2
    rw [← hc] at hns ⊢
    simpa using hns.symm
  have hind : ∀ k : ℕ, (w (0, (k : ℤ))).south = (w (0, 0)).south + (k : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, hstep (k : ℤ), ih]
      omega
  have hfix : w (0, (p : ℤ)) = w (0, 0) := by
    simpa [shift_apply] using congrFun h0p (0, 0)
  have hsouth : (w (0, (p : ℤ))).south = (w (0, 0)).south := congrArg WangTile.south hfix
  have hp_south := hind p
  omega

/-- `infiniteVerticalCounterWangSet` admits no valid Wang tiling with linearly independent periods,
showing that `[Finite ↥T]` cannot be omitted from
`Dynamics.WangSet.exists_hasIndependentPeriods_of_hasPeriodicTiling`. -/
theorem not_exists_hasIndependentPeriods_infiniteVerticalCounterWangSet :
    ¬ ∃ w : ℤ × ℤ → WangTile Unit ℤ,
      IsWangTiling infiniteVerticalCounterWangSet w ∧ HasIndependentPeriods w :=
  fun ⟨_, hw, hip⟩ ↦ not_hasIndependentPeriods_infiniteVerticalCounterWangSet hw hip

end InfiniteCounterSharpness

end Dynamics
