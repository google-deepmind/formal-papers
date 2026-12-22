/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Data.Nat.Nth
import PaperLib.MeasureTheory.Geometric.CantorGap
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Hausdorff dimension from separated scales

Let `r` be a sequence of radii, `g` the gaps between children and `H` the cumulative
logarithmic growth obtained by adding `log (r / g)` at each step. Eventual covers
and nested intervals give complementary dimension estimates. Both estimates
allow fixed multiplicative losses per level because `-log (r k)` grows faster
than every affine function of `k`.

## Main definitions

* `Scales` specifies positive radii and gaps, their separation and logarithmic growth.
* `Scales.value` is the lower limit of growth divided by logarithmic contraction.
* `Scales.active` selects levels with room for at least four children at the
  prescribed branching scale. `Scales.branches` counts the children retained.
* `Scales.Exhausts` enumerates the selected levels in increasing order.
* `Scales.Tree` encodes nested families of separated intervals on these levels.

## Main results

* `Scales.dimH_le_value` bounds the Hausdorff dimension of any set of reals
  covered pointwise eventually by suitably separated nets.
* `Scales.value_le_dimH` gives the reverse bound from a tree of nested intervals
  with controlled gaps at every selected level.

## References

The two interior regimes of the following theorem motivate the estimates.

* D. H. Kim and L. Liao, *Dirichlet uniformly well-approximated numbers*,
  Int. Math. Res. Not. IMRN 2019 (24), 7691–7732, Theorem 1.
  See §3, Facts 9 and 10, for the interval and cover estimates. DOI 10.1093/imrn/rny015.
-/

public section

open Filter Function MeasureTheory Measure Metric Set Real TauCeti
open scoped ENNReal NNReal Topology

noncomputable section

namespace PaperLib.KimLiao

/-- Radii, gaps and logarithmic growth for a sequence of separated covers. -/
structure Scales (r g H : ℕ → ℝ) : Prop where
  /-- Positive radii. -/
  rad_pos : ∀ k, 0 < r k
  /-- Positive gaps. -/
  gap_pos : ∀ k, 0 < g k
  /-- The radii decay faster than any geometric progression. -/
  fast : ∀ a b : ℝ, ∀ᶠ k : ℕ in atTop, a * k + b < -log (r k)
  /-- The gap lies between successive radii up to fixed factors. -/
  sep : ∃ L : ℝ, 0 < L ∧ ∀ᶠ k in atTop, g k ≤ L * r k ∧ r (k + 1) ≤ L * g k
  /-- One refinement contributes the logarithm of the radius to gap ratio. -/
  step : ∀ k, H (k + 1) = H k + log (r k) - log (g k)

namespace Scales

variable {r g H : ℕ → ℝ} (D : Scales r g H)

/-- Lower limit of cumulative logarithmic growth divided by logarithmic contraction. -/
def value (r H : ℕ → ℝ) : ℝ≥0∞ :=
  liminf (fun k ↦ ENNReal.ofReal (H k / -log (r k))) atTop

/-- Lower limit of the nonnegative parts of the growth quotients. -/
theorem value_eq_liminf (r H : ℕ → ℝ) :
    value r H = liminf (fun k ↦ ENNReal.ofReal (H k / -log (r k))) atTop := Eq.refl _

include D in
private theorem absorb {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∀ᶠ k : ℕ in atTop, a * k + b < c * -log (r k) := by
  filter_upwards [D.fast (a / c) (b / c)] with k hk
  have h := mul_lt_mul_of_pos_left hk hc
  field_simp at h
  linarith

include D in
private theorem lower_rate {s : ℝ} (h : ENNReal.ofReal s < value r H) (a b : ℝ) :
    ∀ᶠ k : ℕ in atTop, a * k + b < H k + s * log (r k) := by
  rw [value_eq_liminf] at h
  obtain ⟨t, hst, ht⟩ := exists_between h
  have hf := ne_of_lt (ht.trans_le le_top)
  have hst' : s < t.toReal := by
    -- The real exponent may be negative, so use the strict comparison directly.
    rw [← ENNReal.ofReal_toReal hf] at hst
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hst).left
  filter_upwards [eventually_lt_of_lt_liminf ht, D.fast 0 0,
    D.absorb (sub_pos.mpr hst') a b] with k hk hp hb
  simp only [zero_mul, zero_add] at hp
  have hq := ENNReal.ofReal_pos.mp (bot_le.trans_lt hk)
  have hk' : t.toReal < H k / -log (r k) := by
    have := (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr hk
    simpa [ENNReal.toReal_ofReal hq.le] using this
  have he := (lt_div_iff₀ hp).mp hk'
  linarith

include D in
private theorem upper_rate {s : ℝ} (h : value r H < ENNReal.ofReal s) (a b : ℝ) :
    ∃ᶠ k : ℕ in atTop, H k + s * log (r k) + a * k + b < 0 := by
  rw [value_eq_liminf] at h
  obtain ⟨t, ht, hts⟩ := exists_between h
  have hf := (hts.trans ENNReal.ofReal_lt_top).ne
  have hts' : t.toReal < s := by
    have hs := ENNReal.ofReal_pos.mp (bot_le.trans_lt hts)
    have := (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr hts
    simpa [ENNReal.toReal_ofReal hs.le] using this
  have hfq := frequently_lt_of_liminf_lt (by isBoundedDefault) ht
  refine (hfq.and_eventually ((D.fast 0 0).and (D.absorb (sub_pos.mpr hts') a b))).mono ?_
  rintro k ⟨hk, hp, hb⟩
  simp only [zero_mul, zero_add] at hp
  -- The growth quotient can be negative, even when the liminf is finite.
  rw [← ENNReal.ofReal_toReal hf] at hk
  have he := (div_lt_iff₀ hp).mp (ENNReal.ofReal_lt_ofReal_iff'.mp hk).left
  linarith

private theorem slots (S : Set ℝ) {a l d : ℝ} (hl : 0 ≤ l) (hd : 0 < d)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ |x - y|) :
    ∃ t : Finset ℝ, (t.card : ℝ) ≤ l / d + 1 ∧ ∀ x ∈ S, a ≤ x → x ≤ a + l → x ∈ t := by
  classical
  let code (x : ℝ) := ⌊(x - a) / d⌋₊
  let p (n : ℕ) (x : ℝ) := x ∈ S ∧ a ≤ x ∧ code x = n
  let f (i : ℕ) := if h : ∃ x, p i x then h.choose else 0
  let I := Finset.range (⌊l / d⌋₊ + 1)
  refine ⟨I.image f, ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [I, Finset.card_range, Nat.cast_add, Nat.cast_one]
    gcongr
    exact Nat.floor_le (by positivity)
  intro x hx ha hb
  have hc : code x ≤ ⌊l / d⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  have he : ∃ y, p (code x) y := ⟨x, hx, ha, rfl⟩
  refine Finset.mem_image.mpr ⟨code x, Finset.mem_range.mpr (by omega), ?_⟩
  have hf : p (code x) (f (code x)) := by simp only [f, dite_eq_left he]; exact he.choose_spec
  set y := f (code x)
  obtain ⟨hy, hay, heq⟩ := hf
  by_contra hne
  have bound (z : ℝ) (hz : a ≤ z) (hc' : code z = code x) :
      (code x : ℝ) * d ≤ z - a ∧ z - a < ((code x : ℝ) + 1) * d := by
    rw [← hc']
    exact ⟨(le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hz) hd.le)),
      (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩
  have h₁ := bound x ha rfl
  have h₂ := bound y hay heq
  exact (hsep y hy x hx hne).not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-! ### Upper bound via separated covers -/

private def cost (C L : ℝ) := 2 * C + (2 * C * L + 1) * L

private theorem refine_cover {S T : Set ℝ} {s : Finset ℝ} {r d t C L : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hr : 0 < r) (hd : 0 < d) (ht : 0 < t)
    (hd' : d ≤ L * r) (ht' : t ≤ L * d)
    (cov : ∀ x ∈ S, ∃ y ∈ s, |x - y| ≤ C * r)
    (net : ∀ x ∈ S, ∃ y ∈ T, |x - y| ≤ C * t)
    (sep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d ≤ |x - y|) :
    ∃ u : Finset ℝ, (u.card : ℝ) ≤ s.card * (cost C L * r / d) ∧
      ∀ x ∈ S, ∃ y ∈ u, |x - y| ≤ C * t := by
  classical
  choose f hf using fun z : ℝ ↦ slots T (a := z - (C * r + C * t))
    (l := 2 * C * r + 2 * C * t) (by positivity) hd sep
  refine ⟨s.biUnion f, ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul s _ _ fun z _ ↦ (hf z).left.trans ?_
    unfold cost
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2 * C),
      mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 2 * C * L + 1)]
  intro x hx
  obtain ⟨z, hz, hz'⟩ := cov x hx
  obtain ⟨y, hy, hy'⟩ := net x hx
  have h₁ := abs_le.mp hz'
  have h₂ := abs_le.mp hy'
  exact ⟨y, Finset.mem_biUnion.mpr ⟨z, hz, (hf z).right y hy (by linarith) (by linarith)⟩, hy'⟩

include D in
/-- The radii eventually fall below any prescribed positive threshold. -/
theorem eventually_rad_lt (δ : ℝ) (hd : 0 < δ) : ∀ᶠ k in atTop, r k < δ := by
  filter_upwards [D.fast 0 (-log δ)] with k h
  exact (log_lt_log_iff (D.rad_pos _) hd).mp (by linarith)

include D in
private theorem exists_cover_bound {S : Set ℝ} {a C : ℝ} (hS : S ⊆ Ico a (a + 1))
    (hC : 0 < C) (T : ℕ → Set ℝ)
    (net : ∀ᶠ k in atTop, ∀ x ∈ S, ∃ y ∈ T k, |x - y| ≤ C * r k)
    (sep : ∀ᶠ k in atTop, ∀ x ∈ T (k + 1), ∀ y ∈ T (k + 1), x ≠ y → g k ≤ |x - y|) :
    ∃ b c : ℝ, ∀ᶠ k : ℕ in atTop, ∃ v : Finset ℝ,
      (v.card : ℝ) ≤ exp (H k + b * k + c) ∧ ∀ x ∈ S, ∃ y ∈ v, |x - y| ≤ C * r k := by
  obtain ⟨L, hL, hgap⟩ := D.sep
  have hM : 0 < cost C L := by unfold cost; positivity
  obtain ⟨i, hi⟩ := eventually_atTop.mp ((sep.and hgap).and net)
  let j := i + 1
  obtain ⟨⟨hsep, _⟩, _⟩ := hi i le_rfl
  obtain ⟨u, _, hu⟩ := slots (T j) (a := a - C * r j)
    (l := 1 + 2 * C * r j) (by have := D.rad_pos j; positivity) (D.gap_pos i) hsep
  let c := log (u.card + 1 : ℝ) - H j - log (cost C L) * j
  refine ⟨log (cost C L), c, eventually_atTop.mpr ⟨j, ?_⟩⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨u, ?_, fun x hx ↦ ?_⟩
    · have he : H j + log (cost C L) * j + c = log (u.card + 1 : ℝ) := by unfold c; ring
      rw [he, exp_log (by positivity)]
      linarith
    obtain ⟨y, hy, hb⟩ := (hi j i.le_succ).right x hx
    obtain ⟨hl, hr⟩ := hS hx
    have hd := abs_le.mp hb
    exact ⟨y, hu y hy (by linarith) (by linarith), hb⟩
  | succ k hk ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    obtain ⟨⟨hd, hd', ht⟩, _⟩ := hi k (i.le_succ.trans hk)
    obtain ⟨w, hw, hw'⟩ :=
      refine_cover hC hL (D.rad_pos k) (D.gap_pos k) (D.rad_pos (k + 1)) hd' ht hv'
        (hi _ (i.le_succ.trans (hk.trans k.le_succ))).right hd
    refine ⟨w, hw.trans ?_, hw'⟩
    have hp := D.rad_pos k
    have hg := D.gap_pos k
    have he : H (k + 1) + log (cost C L) * ((k + 1 : ℕ) : ℝ) + c =
        (H k + log (cost C L) * k + c) + log (cost C L * r k / g k) := by
      rw [D.step, Nat.cast_add, Nat.cast_one, log_div (by positivity) hg.ne',
        log_mul hM.ne' hp.ne']
      ring
    rw [he, exp_add, exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_right hv (by positivity)

include D in
private theorem dimH_le_value_of_uniform_cover {S : Set ℝ} {a C : ℝ} (hS : S ⊆ Ico a (a + 1))
    (hC : 0 < C) (T : ℕ → Set ℝ)
    (net : ∀ᶠ k in atTop, ∀ x ∈ S, ∃ y ∈ T k, |x - y| ≤ C * r k)
    (sep : ∀ᶠ k in atTop, ∀ x ∈ T (k + 1), ∀ y ∈ T (k + 1), x ≠ y → g k ≤ |x - y|) :
    dimH S ≤ value r H := by
  classical
  obtain ⟨A, c, bound⟩ := D.exists_cover_bound hS hC T net sep
  refine dimH_le fun s hs ↦ ?_
  by_contra! h
  have hlt : value r H < ENNReal.ofReal (s : ℝ) := by simpa using h
  have hz : μH[(s : ℝ)] S ≤ 0 := by
    refine hausdorffMeasure_le_of_forall_exists_closedBall_cover fun δ hδ ε hε ↦ ?_
    obtain ⟨b, _, hb, hbε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hb' := ENNReal.ofReal_pos.mp hb
    obtain ⟨k, hk, hsmall, v, hv, hv'⟩ := ((D.upper_rate hlt A
      (c + (s : ℝ) * log (2 * C) - log b)).and_eventually
        ((D.eventually_rad_lt (δ / C) (by positivity)).and bound)).exists
    have hr := (lt_div_iff₀ hC).mp hsmall
    refine ⟨↥v, inferInstance, Subtype.val, fun _ ↦ C * r k, fun _ ↦ by linarith, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hy'⟩ := hv' x hx
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, by rwa [mem_closedBall, Real.dist_eq]⟩
    · have hp := D.rad_pos k
      simp only [zero_add, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul]
      refine le_trans ?_ hbε.le
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by positivity),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (2 * (C*r k)) ^ (s : ℝ))).trans ?_
      apply (log_le_log_iff (by positivity) hb').mp
      rw [log_mul (by positivity) (by positivity), log_exp, log_rpow (by positivity),
        ← mul_assoc 2 C, log_mul (by positivity) hp.ne']
      linarith
  rw [hs] at hz
  exact ENNReal.zero_ne_top (le_antisymm bot_le hz)

include D in
/-- If every point of `S` is eventually within `C * r k` of `T k` and the centers at
level `k + 1` are eventually `g k`-separated, then `dimH S ≤ value r H`. -/
theorem dimH_le_value {S : Set ℝ} {C : ℝ} (hC : 0 < C) (T : ℕ → Set ℝ)
    (net : ∀ x ∈ S, ∀ᶠ k in atTop, ∃ y ∈ T k, |x - y| ≤ C * r k)
    (sep : ∀ᶠ k in atTop, ∀ x ∈ T (k + 1), ∀ y ∈ T (k + 1), x ≠ y → g k ≤ |x - y|) :
    dimH S ≤ value r H := by
  let E (n : ℤ) (m : ℕ) := {x ∈ Ico (n : ℝ) (n + 1) |
    ∀ k ≥ m, ∃ y ∈ T k, |x - y| ≤ C * r k}
  have sub : S ⊆ ⋃ n, ⋃ m, E n m := by
    intro x hx
    obtain ⟨m, hm⟩ := eventually_atTop.mp (net x hx)
    exact mem_iUnion.mpr ⟨⌊x⌋, mem_iUnion.mpr ⟨m, ⟨Int.floor_le x, Int.lt_floor_add_one x⟩, hm⟩⟩
  refine (dimH_mono sub).trans ?_
  simp only [dimH_iUnion, iSup_le_iff]
  intro n m
  refine D.dimH_le_value_of_uniform_cover (a := n) (fun _ hx ↦ hx.left) hC T ?_ sep
  filter_upwards [eventually_ge_atTop m] with k hk x hx
  exact hx.right k hk

/-! ### Restriction to levels with sufficient branching -/

variable {B W : ℝ}

/-- A level with `4 * B * g k ≤ r k`. For positive `B` and `g k` it retains at least
four children. -/
def active (B : ℝ) (r g : ℕ → ℝ) (k : ℕ) : Prop := 4 * B * g k ≤ r k

/-- The active levels are selected by a threshold on the radius relative to the gap. -/
theorem active_iff {k : ℕ} : active B r g k ↔ 4 * B * g k ≤ r k := Iff.rfl

/-- Number of children retained at an active level. -/
def branches (B : ℝ) (r g : ℕ → ℝ) (k : ℕ) : ℕ := ⌊r k / g k / B⌋₊

/-- The branching number rounds the scaled radius-to-gap ratio down. -/
theorem branches_eq_floor {k : ℕ} : branches B r g k = ⌊r k / g k / B⌋₊ := Eq.refl _

/-- At an active level with positive scale and gap, at least four children fit.
Their total gap length is comparable to the scaled radius. -/
theorem branches_bounds {k : ℕ} (hB : 0 < B) (hg : 0 < g k) (h : active B r g k) :
    4 ≤ branches B r g k ∧ (branches B r g k : ℝ) * g k ≤ r k / B ∧
    r k / (4 * B) ≤ (branches B r g k : ℝ) * (g k / 2) := by
  have h4 : 4 ≤ r k / g k / B :=
    (le_div_iff₀ hB).mpr ((le_div_iff₀ hg).mpr (active_iff.mp h))
  have h₁ := Nat.lt_floor_add_one (r k / g k / B)
  have h₂ := Nat.floor_le (by linarith : 0 ≤ r k / g k / B)
  rw [branches_eq_floor]
  refine ⟨Nat.le_floor (by push_cast; exact h4), ?_, ?_⟩
  · exact (le_div_iff₀ hg).mp (by rw [div_right_comm _ B]; exact h₂)
  · have h₃ : r k / g k / B ≤ 2 * (⌊r k / g k / B⌋₊ : ℝ) := by linarith
    have he := (div_le_iff₀ hg).mp ((div_le_iff₀ hB).mp h₃)
    apply (div_le_iff₀ (by positivity : 0 < 4 * B)).mpr
    linarith

include D in
private theorem inactive_bound (hB : 0 < B) {i j : ℕ} (h : i ≤ j)
    (hn : ∀ k, i ≤ k → k < j → ¬ active B r g k) :
    H j ≤ H i + ((j : ℝ) - i) * log (4 * B) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have old := ih fun k h₁ h₂ ↦ hn k h₁ (by omega)
    have hlt : r j < 4 * B * g j := lt_of_not_ge (hn j hj j.lt_succ_self)
    have hlog := log_lt_log (D.rad_pos j) hlt
    rw [log_mul (by positivity) (D.gap_pos _).ne'] at hlog
    rw [D.step, Nat.cast_add, Nat.cast_one]
    linarith

include D in
private theorem active_infinite (hB : 0 < B) {s : ℝ} (hs : 0 < s)
    (h : ENNReal.ofReal s < value r H) (N : ℕ) :
    {k | N ≤ k ∧ active B r g k}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  let i := max N (n + 1)
  obtain ⟨j, hj, hpos, hij⟩ := ((D.lower_rate h (log (4 * B))
    (H i - i * log (4 * B))).and ((D.fast 0 0).and (eventually_ge_atTop i))).exists
  by_contra! he
  have hh := D.inactive_bound hB hij fun k hk _ ha ↦
    (not_le.mpr (show n < k by unfold i at hk; omega)) (he k ⟨by unfold i at hk; omega, ha⟩)
  have hl : log (r j) < 0 := by linarith
  linarith [mul_neg_of_pos_of_neg hs hl]

/-- An increasing enumeration of all active levels from a given index onwards. -/
structure Exhausts (B : ℝ) (r g : ℕ → ℝ) (N : ℕ) (K : ℕ → ℕ) : Prop where
  /-- Selected levels are strictly increasing. -/
  strictMono : StrictMono K
  /-- The enumeration omits no active level at or after `N`. -/
  mem_iff : ∀ k, (∃ i, K i = k) ↔ N ≤ k ∧ active B r g k

variable {N : ℕ} {K : ℕ → ℕ}

/-- Every selected index lies in the active tail. -/
theorem Exhausts.mem (e : Exhausts B r g N K) (n : ℕ) : N ≤ K n ∧ active B r g (K n) :=
  (e.mem_iff _).mp ⟨n, rfl⟩

include D in
private theorem exists_exhausts (hB : 0 < B) {s : ℝ} (hs : 0 < s)
    (h : ENNReal.ofReal s < value r H) (N : ℕ) : ∃ K, Exhausts B r g N K := by
  classical
  let p := fun k ↦ N ≤ k ∧ active B r g k
  have hInf : (Set.ofPred p).Infinite := D.active_infinite hB hs h N
  refine ⟨Nat.nth p, Nat.nth_strictMono hInf, fun k ↦ ⟨?_, fun hk ↦
    ⟨Nat.count p k, Nat.nth_count (p := p) hk⟩⟩⟩
  rintro ⟨i, rfl⟩
  exact Nat.nth_mem_of_infinite hInf i

include D in
private theorem two_le_branches (hB : 0 < B) (e : Exhausts B r g N K) (k : ℕ) :
    2 ≤ branches B r g (K k) := by
  obtain ⟨h, _⟩ := branches_bounds hB (D.gap_pos _) (e.mem k).right
  exact le_trans (by decide : 2 ≤ 4) h

include D in
private theorem count_bound (hB : 0 < B) (e : Exhausts B r g N K) (n : ℕ) :
    H (K n) ≤ H (K 0) + ((K n : ℝ) - K 0) * log (4 * B) +
      log (∏ j ∈ Finset.range n, (branches B r g (K j) : ℝ)) := by
  have hp (k : ℕ) : (0 : ℝ) < branches B r g (K k) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (D.two_le_branches hB e k))
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := D.inactive_bound hB (i := K n + 1) (j := K (n + 1))
      (e.strictMono n.lt_succ_self) (by
        intro k hk hlt ha
        obtain ⟨j, rfl⟩ := (e.mem_iff k).mpr ⟨le_trans (e.mem n).left (by omega), ha⟩
        have := e.strictMono.lt_iff_lt.mp hlt
        have := e.strictMono.lt_iff_lt.mp (show K n < K j by omega)
        omega)
    obtain ⟨_, _, hsize⟩ := branches_bounds hB (D.gap_pos _) (e.mem n).right
    have h4 : 0 < 4 * B := by positivity
    have hc := log_le_log (D.rad_pos (K n))
      (show r (K n) ≤ 4 * B * (branches B r g (K n) : ℝ) * g (K n) by
        linarith [(div_le_iff₀ h4).mp hsize, D.rad_pos (K n)])
    rw [log_mul (by have := hp n; positivity) (D.gap_pos _).ne',
      log_mul h4.ne' (hp _).ne'] at hc
    rw [D.step, Nat.cast_add, Nat.cast_one] at hn
    rw [Finset.prod_range_succ, log_mul (Finset.prod_ne_zero_iff.mpr
      fun j _ ↦ (hp j).ne') (hp _).ne']
    linarith

include D in
private theorem eventually_le_branch_product (hB : 0 < B) (e : Exhausts B r g N K)
    {s : ℝ} (hs : 0 < s) (ht : ENNReal.ofReal s < value r H) :
    ∀ᶠ n in atTop, 1 ≤ (∏ i ∈ Finset.range n, (branches B r g (K i) : ℝ)) *
      ((branches B r g (K n) : ℝ) * (g (K n) / 2)) ^ s := by
  filter_upwards [e.strictMono.tendsto_atTop.eventually
    (D.lower_rate ht (log (4 * B))
      (H (K 0) - (K 0 : ℝ) * log (4 * B) + s * log (4 * B)))] with n hn
  have hp (k : ℕ) : (0 : ℝ) < branches B r g (K k) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (D.two_le_branches hB e k))
  obtain ⟨_, _, hgap⟩ := branches_bounds hB (D.gap_pos _) (e.mem n).right
  have hg := log_le_log (by have := D.rad_pos (K n); positivity) hgap
  rw [log_div (D.rad_pos _).ne' (by positivity)] at hg
  have hgp := lt_of_lt_of_le (by have := D.rad_pos (K n); positivity) hgap
  have hprod : 0 < ∏ i ∈ Finset.range n, (branches B r g (K i) : ℝ) :=
    Finset.prod_pos fun i _ ↦ hp i
  apply (log_le_log_iff zero_lt_one (mul_pos hprod (rpow_pos_of_pos hgp _))).mp
  rw [log_one, log_mul hprod.ne' (by positivity), log_rpow hgp]
  have hb := D.count_bound hB e n
  linarith [mul_le_mul_of_nonneg_left hg hs.le]

/-- A rooted family of intervals of radii `r (K n) / W` with separated children.
The set `S` contains every point surviving all levels. -/
@[ext] structure Tree (B W : ℝ) (S : Set ℝ) (r g : ℕ → ℝ) (K : ℕ → ℕ) where
  /-- Admissible centers at each selected level. -/
  node : ℕ → Set ℝ
  /-- An initial center exists. -/
  root : (node 0).Nonempty
  /-- Separated child intervals fit inside the parent interval. -/
  move : ∀ n, ∀ x ∈ node n, ∃ f : Fin (branches B r g (K n)) → ℝ,
    (∀ i, f i ∈ node (n + 1) ∧ |f i - x| + r (K (n + 1)) / W ≤ r (K n) / W) ∧
      ∀ i j, i ≠ j → g (K n) ≤ |f i - f j|
  /-- Every point surviving all refinements belongs to the target. -/
  inside : ∀ y : ℝ, (∀ n, ∃ x ∈ node n, |y - x| ≤ r (K n) / W) → y ∈ S

variable {S : Set ℝ}

/-- Enlarging the target preserves the tree and all its centers. -/
def Tree.mono {U : Set ℝ} (T : Tree B W S r g K) (h : S ⊆ U) : Tree B W U r g K where
  node := T.node
  root := T.root
  move := T.move
  inside y hy := h (T.inside y hy)

/-- Enlarging the target does not change any level. -/
@[simp] theorem Tree.mono_node {U : Set ℝ} (T : Tree B W S r g K) (h : S ⊆ U) :
    (T.mono h).node = T.node := Eq.refl _

/-! ### Nested intervals indexed by infinite paths -/

private abbrev Path (B : ℝ) (r g : ℕ → ℝ) (K : ℕ → ℕ) :=
  ∀ j, Fin (branches B r g (K j))

private theorem Tree.exists_centers (T : Tree B W S r g K) :
    ∃ x : ℕ → Path B r g K → ℝ,
      (∀ n ω, x n ω ∈ T.node n) ∧
      (∀ n ω η, (∀ j < n, ω j = η j) → x n ω = x n η) ∧
      (∀ n ω, |x (n + 1) ω - x n ω| + r (K (n + 1)) / W ≤ r (K n) / W) ∧
      ∀ n ω η, (∀ j < n, ω j = η j) → ω n ≠ η n → g (K n) ≤ |x (n + 1) ω - x (n + 1) η| := by
  classical
  obtain ⟨z, hz⟩ := T.root
  choose! f hf using T.move
  let x (n : ℕ) (ω : Path B r g K) := Nat.rec (motive := fun _ ↦ ℝ) z
    (fun k a ↦ f k a (ω k)) n
  have x_succ (n : ℕ) (ω : Path B r g K) : x (n + 1) ω = f n (x n ω) (ω n) := rfl
  have hx (n : ℕ) (ω : Path B r g K) : x n ω ∈ T.node n := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [x_succ]
      exact ((hf n _ ih).left _).left
  have dep (n : ℕ) (ω η : Path B r g K) (he : ∀ j < n, ω j = η j) : x n ω = x n η := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [x_succ, x_succ, he n n.lt_succ_self, ih fun j hj ↦ he j (by omega)]
  refine ⟨x, hx, dep, ?_, ?_⟩
  · intro n ω
    rw [x_succ]
    exact ((hf n _ (hx n ω)).left (ω n)).right
  intro n ω η he hne
  rw [x_succ, x_succ, ← dep _ ω η he]
  exact (hf n _ (hx n ω)).right _ _ hne

private theorem half_gap_le_abs_sub {u v p q d t : ℝ} (hj : d ≤ |p - q|)
    (ht : 4 * t ≤ d) (hu : u ∈ Icc (p - t) (p + t)) (hv : v ∈ Icc (q - t) (q + t)) :
    d / 2 ≤ |u - v| := by
  obtain ⟨hl, hr⟩ := hu
  obtain ⟨hl', hr'⟩ := hv
  rcases le_abs.mp hj with h | h
  · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inr (by linarith))

include D in
/-- Suppose gaps decrease along a tail and every later radius divided by `W` is at
most a quarter of the current gap. If every enumeration of the active tail supports a
tree inside `S` with positive branching scale `B`, then `value r H ≤ dimH S`. -/
theorem value_le_dimH (hB : 0 < B) (hW : 0 < W)
    (ga : ∀ i j, N ≤ i → i < j → g j ≤ g i ∧ 4 * r j ≤ W * g i)
    (build : ∀ K, Exhausts B r g N K → Nonempty (Tree B W S r g K)) :
    value r H ≤ dimH S := by
  by_contra! h
  obtain ⟨s, _, hs, ht⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hpos := ENNReal.ofReal_pos.mp (bot_le.trans_lt hs)
  obtain ⟨K, e⟩ := D.exists_exhausts hB hpos ht N
  obtain ⟨T⟩ := build K e
  obtain ⟨x, hx, dep, hn, sep⟩ := T.exists_centers
  have sg (n : ℕ) := ga _ _ (e.mem n).left (e.strictMono n.lt_succ_self)
  have hr (n : ℕ) : 0 < r (K n) / W := div_pos (D.rad_pos _) hW
  let a := fun n ω ↦ x n ω - r (K n) / W
  let b := fun n ω ↦ x n ω + r (K n) / W
  apply hs.not_ge
  refine ofReal_le_dimH_of_cantor_tree_gaps (a := a) (b := b) (ε := fun n ↦ g (K n) / 2)
    (D.two_le_branches hB e) ?_ ?_ ?_ ?_ ?_ (fun n ↦ half_pos (D.gap_pos _))
    (fun n ↦ div_le_div_of_nonneg_right (sg n).left (by norm_num)) ?_ ?_
    (D.eventually_le_branch_product hB e hpos ht)
  · intro n ω
    unfold a b
    linarith [hr n]
  · intro n ω
    unfold a
    linarith [hn n ω, neg_le_abs (x (n + 1) ω - x n ω)]
  · intro n ω
    unfold b
    linarith [hn n ω, le_abs_self (x (n + 1) ω - x n ω)]
  · intro n ω η he
    unfold a
    rw [dep _ ω η he]
  · intro n ω η he
    unfold b
    rw [dep _ ω η he]
  · intro n ω η he hne u hu v hv
    refine half_gap_le_abs_sub (t := r (K (n + 1)) / W) (sep n ω η he hne) ?_ hu hv
    rw [← mul_div_assoc, div_le_iff₀ hW, mul_comm _ W]
    exact (sg n).right
  intro ω y hy
  refine T.inside y fun n ↦ ⟨x n ω, hx n ω, abs_le.mpr ?_⟩
  obtain ⟨hl, hr'⟩ := hy n
  unfold a at hl
  unfold b at hr'
  constructor <;> linarith

/-! ### A non-degenerate family of separated intervals -/

-- A parent interval contains the children obtained by moving right by successive gaps.
private theorem nonempty_tree_Ico {r g : ℕ → ℝ} {K : ℕ → ℕ} (hg : ∀ k, 0 < g k)
    (hr : r (K 0) ≤ 1) (ha : ∀ n, active 1024 r g (K n))
    (hnext : ∀ n, r (K (n + 1)) ≤ g (K n)) :
    Nonempty (Tree 1024 64 (Ico 0 1) r g K) := by
  let P := fun n ↦ {x : ℝ | ∀ y, |y - x| ≤ r (K n) / 64 → y ∈ Ico (0 : ℝ) 1}
  refine ⟨⟨P, ?_, ?_, ?_⟩⟩
  · refine ⟨1 / 2, ?_⟩
    intro y hy
    obtain ⟨hl, hu⟩ := abs_le.mp hy
    constructor <;> linarith
  · intro n x hx
    have hp := hg (K n)
    have hc := active_iff.mp (ha n)
    obtain ⟨_, hb, _⟩ := branches_bounds (by norm_num) hp (ha n)
    refine ⟨fun j ↦ x + j.val * g (K n), ?_, ?_⟩
    · intro j
      have hj := mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ) |>.mpr j.isLt.le) hp.le
      have hm : |x + j.val * g (K n) - x| + r (K (n + 1)) / 64 ≤ r (K n) / 64 := by
        rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
        linarith [hnext n]
      refine ⟨?_, hm⟩
      intro y hy
      exact hx y ((abs_sub_le _ (x + j.val * g (K n)) _).trans (by linarith))
    · intro i j hij
      have step (a b : ℕ) (hab : a < b) :
          g (K n) ≤ (x + b * g (K n)) - (x + a * g (K n)) := by
        have h := mul_le_mul_of_nonneg_right
          (Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt hab)) hp.le
        push_cast at h
        linarith
      rcases lt_or_gt_of_ne hij with h | h
      · exact le_abs.mpr (Or.inr (by linarith [step i.val j.val h]))
      · exact le_abs.mpr (Or.inl (step j.val i.val h))
  · intro y hy
    obtain ⟨x, hx, h⟩ := hy 0
    exact hx y h

-- The logarithmic contraction is quadratic, with a linear gain at every step.
example :
    let r := fun k : ℕ ↦ exp (-2 * (k : ℝ) ^ 2)
    let g := fun k : ℕ ↦ exp (-2 * (k : ℝ) ^ 2 - 2 * k)
    let H := fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1)
    Scales r g H ∧ 0 < value r H ∧ (∀ k ≥ 9, active 1024 r g k) ∧
      Exhausts 1024 r g 9 (· + 9) ∧ Nonempty (Tree 1024 64 (Ico 0 1) r g (· + 9)) := by
  intro r g H
  have hstep (k : ℕ) : r (k + 1) ≤ g k := by
    simp only [r, g, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha (k : ℕ) (hk : 9 ≤ k) : active 1024 r g k := by
    have hk' : (9 : ℝ) ≤ k := by exact_mod_cast hk
    have h : 4 * 1024 ≤ exp (2 * (k : ℝ)) := by
      calc
        _ = (2 : ℝ) ^ 12 := by norm_num
        _ ≤ exp 1 ^ 12 := by gcongr; linarith [Real.add_one_le_exp 1]
        _ ≤ _ := by rw [← exp_natCast_mul, Real.exp_le_exp]; push_cast; linarith
    rw [active_iff]
    simp only [r, g]
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  refine ⟨⟨fun _ ↦ exp_pos _, fun _ ↦ exp_pos _, ?_, ?_, ?_⟩, ?_, ha, ?_, ?_⟩
  · intro a b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (a + 1),
      tendsto_natCast_atTop_atTop.eventually_gt_atTop b] with k ha' hb
    simp only [r, log_exp]
    nlinarith [mul_le_mul_of_nonneg_right ha'.le (Nat.cast_nonneg (α := ℝ) k)]
  · refine ⟨1, one_pos, Eventually.of_forall fun k ↦ ?_⟩
    simp only [one_mul]
    refine ⟨?_, hstep k⟩
    exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  · intro k
    simp only [H, r, g, log_exp, Nat.cast_add, Nat.cast_one]
    ring
  -- From the second level onward the quotient is at least one quarter.
  · refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)) ?_
    rw [value_eq_liminf]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [H, r, log_exp]
    apply (le_div_iff₀ (by nlinarith)).mpr
    nlinarith
  · refine ⟨fun _ _ h ↦ Nat.add_lt_add_right h _, fun k ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨n, rfl⟩
      exact ⟨by omega, ha _ (by omega)⟩
    · exact fun hk ↦ ⟨k - 9, by have := hk.left; omega⟩
  · refine nonempty_tree_Ico (fun _ ↦ exp_pos _) ?_ (fun n ↦ ha _ (by omega)) ?_
    · simp only [r, Real.exp_le_one_iff]
      norm_num
    · intro n
      simpa only [Nat.add_right_comm n 1 9] using hstep (n + 9)

end Scales

end PaperLib.KimLiao
