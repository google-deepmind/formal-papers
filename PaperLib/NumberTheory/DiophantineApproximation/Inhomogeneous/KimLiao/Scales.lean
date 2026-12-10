/-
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

Let r be a sequence of radii, g the gaps between children, and H the cumulative
logarithmic growth obtained by adding log (r / g) at each step. A bounded set
covered eventually by separated nets has dimension at most the lower limit of
H divided by −log r. A nested family with sufficiently many separated children
gives the reverse inequality via the Cantor gap theorem.

The lower bound uses only levels at which the radius is at least 4096 times
the gap. Skipping the other levels costs at most log 4096 per level. This linear
loss disappears because −log r grows faster than every affine function.

The two inner regimes of Kim and Liao, *Dirichlet uniformly well-approximated
numbers*, IMRN (2019), Theorem 1, use different nets but the same estimates.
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
  sep : ∀ᶠ k in atTop, g k ≤ 8 * r k ∧ r (k + 1) ≤ 8 * g k
  /-- One refinement contributes the logarithm of the radius to gap ratio. -/
  step : ∀ k, H (k + 1) = H k + log (r k) - log (g k)

namespace Scales

variable {r g H : ℕ → ℝ} (D : Scales r g H)

/-- Lower limit of cumulative logarithmic growth divided by logarithmic contraction. -/
@[expose] def value (r H : ℕ → ℝ) : ℝ≥0∞ :=
  liminf (fun k ↦ ENNReal.ofReal (H k / -log (r k))) atTop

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
  obtain ⟨t, hst, ht⟩ := exists_between h
  have hf := ne_of_lt (ht.trans_le le_top)
  have hst' : s < t.toReal := by
    rw [← ENNReal.ofReal_toReal hf] at hst
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hst).1
  filter_upwards [eventually_lt_of_lt_liminf ht, D.fast 0 0,
    D.absorb (sub_pos.mpr hst') a b] with k hk hp hb
  simp only [zero_mul, zero_add] at hp
  change t < ENNReal.ofReal (H k / -log (r k)) at hk
  rw [← ENNReal.ofReal_toReal hf] at hk
  have he := (lt_div_iff₀ hp).mp (ENNReal.ofReal_lt_ofReal_iff'.mp hk).1
  linarith

include D in
private theorem upper_rate {s : ℝ} (h : value r H < ENNReal.ofReal s) (a b : ℝ) :
    ∃ᶠ k : ℕ in atTop, H k + s * log (r k) + a * k + b < 0 := by
  obtain ⟨t, ht, hts⟩ := exists_between h
  have hf := (hts.trans ENNReal.ofReal_lt_top).ne
  have hts' : t.toReal < s := by
    rw [← ENNReal.ofReal_toReal hf] at hts
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hts).1
  have hfq := frequently_lt_of_liminf_lt (by isBoundedDefault) ht
  refine (hfq.and_eventually ((D.fast 0 0).and (D.absorb (sub_pos.mpr hts') a b))).mono ?_
  rintro k ⟨hk, hp, hb⟩
  simp only [zero_mul, zero_add] at hp
  change ENNReal.ofReal (H k / -log (r k)) < t at hk
  rw [← ENNReal.ofReal_toReal hf] at hk
  have he := (div_lt_iff₀ hp).mp (ENNReal.ofReal_lt_ofReal_iff'.mp hk).1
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

private theorem refine_cover {S T : Set ℝ} {s : Finset ℝ} {r d t : ℝ}
    (hr : 0 < r) (hd : 0 < d) (ht : 0 < t) (hd' : d ≤ 8 * r) (ht' : t ≤ 8 * d)
    (cov : ∀ x ∈ S, ∃ y ∈ s, |x - y| ≤ 4 * r)
    (net : ∀ x ∈ S, ∃ y ∈ T, |x - y| ≤ 4 * t)
    (sep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d ≤ |x - y|) :
    ∃ u : Finset ℝ, (u.card : ℝ) ≤ s.card * (600 * r / d) ∧
      ∀ x ∈ S, ∃ y ∈ u, |x - y| ≤ 4 * t := by
  classical
  choose f hf using fun z : ℝ ↦ slots T (a := z - (4 * r + 4 * t))
    (l := 8 * r + 8 * t) (by positivity) hd sep
  refine ⟨s.biUnion f, ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul s _ _ fun z _ ↦ (hf z).1.trans ?_
    field_simp
    linarith
  intro x hx
  obtain ⟨z, hz, hz'⟩ := cov x hx
  obtain ⟨y, hy, hy'⟩ := net x hx
  have h₁ := abs_le.mp hz'
  have h₂ := abs_le.mp hy'
  exact ⟨y, Finset.mem_biUnion.mpr ⟨z, hz, (hf z).2 y hy (by linarith) (by linarith)⟩, hy'⟩

include D in
/-- The radii eventually fall below any prescribed positive threshold. -/
theorem small (δ : ℝ) (hd : 0 < δ) : ∀ᶠ k in atTop, r k < δ := by
  filter_upwards [D.fast 0 (-log δ)] with k h
  exact (log_lt_log_iff (D.rad_pos _) hd).mp (by linarith)

include D in
/-- Eventual covers by separated nets give the dimension upper bound. -/
theorem upper {S : Set ℝ} (hS : S ⊆ Ico 0 1) (T : ℕ → Set ℝ)
    (net : ∀ x ∈ S, ∀ᶠ k in atTop, ∃ y ∈ T k, |x - y| ≤ 4 * r k)
    (sep : ∀ᶠ k in atTop, ∀ x ∈ T (k + 1), ∀ y ∈ T (k + 1), x ≠ y → g k ≤ |x - y|) :
    dimH S ≤ value r H := by
  classical
  let E (m : ℕ) := {x ∈ S | ∀ k ≥ m, ∃ y ∈ T k, |x - y| ≤ 4 * r k}
  have sub : S ⊆ ⋃ m, E m := fun x hx ↦ by
    obtain ⟨m, hm⟩ := eventually_atTop.mp (net x hx)
    exact mem_iUnion.mpr ⟨m, hx, hm⟩
  refine (dimH_mono sub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun m ↦ dimH_le fun s hs ↦ ?_
  by_contra! h
  have hlt : value r H < ENNReal.ofReal (s : ℝ) := by simpa using h
  obtain ⟨i, hi⟩ := eventually_atTop.mp ((sep.and D.sep).and (eventually_ge_atTop m))
  let j := i + 1
  have first : ∃ u : Finset ℝ, ∀ x ∈ E m, ∃ y ∈ u, |x - y| ≤ 4 * r j := by
    obtain ⟨u, _, hu⟩ := slots (T j) (a := -4 * r j)
      (l := 1 + 8 * r j) (by have := D.rad_pos j; positivity) (D.gap_pos i) (hi i le_rfl).1.1
    refine ⟨u, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hb⟩ := hx.2 j ((hi i le_rfl).2.trans i.le_succ)
    have hx' := hS hx.1
    have hd := abs_le.mp hb
    exact ⟨y, hu y hy (by linarith [hx'.1]) (by linarith [hx'.2]), hb⟩
  obtain ⟨u, hu⟩ := first
  let c := log (u.card + 1 : ℝ) - H j - log 600 * j
  have bound (k : ℕ) (hk : j ≤ k) :
      ∃ v : Finset ℝ, (v.card : ℝ) ≤ exp (H k + log 600 * k + c) ∧
        ∀ x ∈ E m, ∃ y ∈ v, |x - y| ≤ 4 * r k := by
    induction k, hk using Nat.le_induction with
    | base =>
      exact ⟨u, by rw [show H j + log 600 * j + c = log (u.card + 1 : ℝ) by unfold c; ring,
        exp_log (by positivity)]; linarith, hu⟩
    | succ k hk ih =>
      obtain ⟨v, hv, hv'⟩ := ih
      obtain ⟨⟨hd, hd', ht⟩, hm⟩ := hi k (i.le_succ.trans hk)
      obtain ⟨w, hw, hw'⟩ :=
        refine_cover (D.rad_pos k) (D.gap_pos k) (D.rad_pos (k + 1)) hd' ht hv'
        (fun x hx ↦ hx.2 _ (hm.trans k.le_succ)) hd
      refine ⟨w, hw.trans ?_, hw'⟩
      have hp := D.rad_pos k
      have hg := D.gap_pos k
      rw [D.step, Nat.cast_add, Nat.cast_one,
        show H k + log (r k) - log (g k) + log 600 * ((k : ℝ) + 1) + c =
          (H k + log 600 * k + c) + log (600 * r k / g k) by
          rw [log_div (by positivity) hg.ne', log_mul (by norm_num) hp.ne']; ring,
        exp_add, exp_log (by positivity)]
      exact mul_le_mul_of_nonneg_right hv (by positivity)
  have hz : μH[(s : ℝ)] (E m) ≤ 0 := by
    refine hausdorffMeasure_le_of_forall_exists_closedBall_cover fun δ hδ ε hε ↦ ?_
    obtain ⟨b, _, hb, hbε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hb' := ENNReal.ofReal_pos.mp hb
    obtain ⟨k, hk, hsmall, hkj⟩ := ((D.upper_rate hlt (log 600)
      (c + (s : ℝ) * log 8 - log b)).and_eventually
        ((D.small (δ / 4) (by positivity)).and (eventually_ge_atTop j))).exists
    obtain ⟨v, hv, hv'⟩ := bound k hkj
    refine ⟨↥v, inferInstance, Subtype.val, fun _ ↦ 4 * r k, fun _ ↦ by linarith, ?_, ?_⟩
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
      refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (2 * (4*r k)) ^ (s : ℝ))).trans ?_
      apply (log_le_log_iff (by positivity) hb').mp
      rw [log_mul (by positivity) (by positivity), log_exp,
        log_rpow (by positivity), show 2 * (4 * r k) = 8 * r k by ring,
        log_mul (by norm_num) hp.ne']
      linarith
  rw [hs] at hz
  exact ENNReal.zero_ne_top (le_antisymm bot_le hz)

/-! ### Restriction to levels with sufficient branching -/

/-- A level with enough room for at least two separated children. -/
@[expose] def active (r g : ℕ → ℝ) (k : ℕ) := 4096 * g k ≤ r k

/-- Number of children retained at an active level. -/
@[expose] def branches (r g : ℕ → ℝ) (k : ℕ) : ℕ := ⌊r k / g k / 1024⌋₊

variable (D : Scales r g H)

include D in
/-- The retained branching is comparable to the radius divided by the gap. -/
theorem branch_bounds {k : ℕ} (h : active r g k) :
    2 ≤ branches r g k ∧ (branches r g k : ℝ) * g k ≤ r k / 1024 ∧
    r k / 4096 ≤ (branches r g k : ℝ) * (g k / 2) := by
  have hp := D.gap_pos k
  have hr := D.rad_pos k
  unfold active at h
  have h4 := (le_div_iff₀ hp).mpr h
  have h₁ := Nat.lt_floor_add_one (r k / g k / 1024)
  have h₂ := Nat.floor_le (show 0 ≤ r k / g k / 1024 by positivity)
  unfold branches
  refine ⟨Nat.le_floor (by push_cast; linarith), ?_, ?_⟩
  · exact (le_div_iff₀ hp).mp (by rw [div_right_comm _ 1024]; exact h₂)
  · have he := (div_le_iff₀ hp).mp
      (show r k / g k ≤ (⌊r k / g k / 1024⌋₊ : ℝ) * 2048 by linarith)
    linarith

include D in
private theorem inactive_bound {i j : ℕ} (h : i ≤ j)
    (hn : ∀ k, i ≤ k → k < j → ¬ active r g k) :
    H j ≤ H i + ((j : ℝ) - i) * log 4096 := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have old := ih fun k h₁ h₂ ↦ hn k h₁ (by omega)
    have hlt : r j < 4096 * g j := lt_of_not_ge (hn j hj j.lt_succ_self)
    have hlog := log_lt_log (D.rad_pos j) hlt
    rw [log_mul (by norm_num) (D.gap_pos _).ne'] at hlog
    rw [D.step, Nat.cast_add, Nat.cast_one]
    linarith

include D in
private theorem active_infinite {s : ℝ} (hs : 0 < s)
    (h : ENNReal.ofReal s < value r H) (N : ℕ) :
    {k | N ≤ k ∧ active r g k}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  let i := max N (n + 1)
  obtain ⟨j, hj, hpos, hij⟩ := ((D.lower_rate h (log 4096)
    (H i - i * log 4096)).and ((D.fast 0 0).and (eventually_ge_atTop i))).exists
  by_contra! he
  have hh := D.inactive_bound hij fun k hk _ ha ↦
    (not_le.mpr (show n < k by unfold i at hk; omega)) (he k ⟨by unfold i at hk; omega, ha⟩)
  have hl : log (r j) < 0 := by linarith
  linarith [mul_neg_of_pos_of_neg hs hl]

/-- An increasing enumeration of all active levels from a given index onwards. -/
@[expose] def Exhausts (r g : ℕ → ℝ) (N : ℕ) (K : ℕ → ℕ) : Prop :=
  StrictMono K ∧ ∀ k, (∃ i, K i = k) ↔ N ≤ k ∧ active r g k

include D in
private theorem count_bound {N : ℕ} {K : ℕ → ℕ} (e : Exhausts r g N K) (n : ℕ) :
    H (K n) ≤ H (K 0) + (K n : ℝ) * log 4096 +
      log (∏ j ∈ Finset.range n, (branches r g (K j) : ℝ)) := by
  have step (k : ℕ) := (e.2 (K k) |>.mp ⟨k, rfl⟩)
  have hlog := log_nonneg (show (1 : ℝ) ≤ 4096 by norm_num)
  have hp (k : ℕ) : (0 : ℝ) < branches r g (K k) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (D.branch_bounds (step k).2).1)
  induction n with
  | zero => simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) (K 0)) hlog
  | succ n ih =>
    have hn := D.inactive_bound (i := K n + 1) (j := K (n + 1)) (e.1 n.lt_succ_self)
      (by
        intro k hk hlt ha
        obtain ⟨j, rfl⟩ := (e.2 k).mpr ⟨le_trans (step n).1 (by omega), ha⟩
        have := e.1.lt_iff_lt.mp hlt
        have := e.1.lt_iff_lt.mp (show K n < K j by omega)
        omega)
    have hsize := (D.branch_bounds (step n).2).2.2
    have hc := log_le_log (D.rad_pos (K n))
      (show r (K n) ≤ 4096 * (branches r g (K n) : ℝ) * g (K n) by linarith [D.rad_pos (K n)])
    rw [log_mul (by have := hp n; positivity) (D.gap_pos _).ne',
      log_mul (by norm_num) (hp _).ne'] at hc
    rw [D.step, Nat.cast_add, Nat.cast_one] at hn
    rw [Finset.prod_range_succ, log_mul (Finset.prod_ne_zero_iff.mpr
      fun j _ ↦ (hp j).ne') (hp _).ne']
    linarith

/-- At a selected scale a node has many separated children in its central interval. -/
structure Tree (S : Set ℝ) (r g : ℕ → ℝ) (K : ℕ → ℕ) where
  /-- Admissible centers at each selected level. -/
  node : ℕ → Set ℝ
  /-- An initial center exists. -/
  root : (node 0).Nonempty
  /-- Separated child intervals fit inside the parent interval. -/
  move : ∀ n, ∀ x ∈ node n, ∃ f : Fin (branches r g (K n)) → ℝ,
    (∀ i, f i ∈ node (n + 1) ∧ |f i - x| + r (K (n + 1)) / 64 ≤ r (K n) / 64) ∧
      ∀ i j, i ≠ j → g (K n) ≤ |f i - f j|
  /-- Every point surviving all refinements belongs to the target. -/
  inside : ∀ y : ℝ, (∀ n, ∃ x ∈ node n, |y - x| ≤ r (K n) / 64) → y ∈ S

include D in
/-- A tree on the active levels gives the dimension lower bound. -/
theorem lower {S : Set ℝ} {N : ℕ}
    (ga : ∀ i j, N ≤ i → i < j → g j ≤ g i ∧ r j ≤ 8 * g i)
    (build : ∀ K, Exhausts r g N K → Nonempty (Tree S r g K)) :
    value r H ≤ dimH S := by
  classical
  by_contra! h
  obtain ⟨s, _, hs, ht⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hpos := ENNReal.ofReal_pos.mp (bot_le.trans_lt hs)
  let p := fun k ↦ N ≤ k ∧ active r g k
  let K := Nat.nth p
  have hInf : (Set.ofPred p).Infinite := D.active_infinite hpos ht N
  have e : Exhausts r g N K := by
    refine ⟨Nat.nth_strictMono hInf, fun k ↦ ⟨?_, fun hk ↦
      ⟨Nat.count p k, Nat.nth_count (p := p) hk⟩⟩⟩
    rintro ⟨i, rfl⟩
    exact Nat.nth_mem_of_infinite hInf i
  obtain ⟨T⟩ := build K e
  let m := fun n ↦ branches r g (K n)
  have act (n) := (e.2 _).mp ⟨n, rfl⟩
  have hm (n) : 2 ≤ m n := (D.branch_bounds (act n).2).1
  have sg (n : ℕ) := ga _ _ (act n).1 (e.1 n.lt_succ_self)
  obtain ⟨z, hz⟩ := T.root
  choose! f hf using T.move
  let Ω := ∀ j, Fin (m j)
  let x (n : ℕ) (ω : Ω) := Nat.rec (motive := fun _ ↦ ℝ) z
    (fun k a ↦ f k a (ω k)) n
  have hx (n : ℕ) (ω : Ω) : x n ω ∈ T.node n := by
    induction n with
    | zero => exact hz
    | succ n ih => exact ((hf n _ ih).1 _).1
  have dep (n : ℕ) (ω η : Ω) (he : ∀ j < n, ω j = η j) : x n ω = x n η := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change f n (x n ω) (ω n) = f n (x n η) (η n)
      rw [he n n.lt_succ_self, ih fun j hj ↦ he j (by omega)]
  let a := fun n ω ↦ x n ω - r (K n) / 64
  let b := fun n ω ↦ x n ω + r (K n) / 64
  have hn (n : ℕ) (ω : Ω) :
      |x (n + 1) ω - x n ω| + r (K (n + 1)) / 64 ≤ r (K n) / 64 :=
    ((hf n _ (hx n ω)).1 (ω n)).2
  apply hs.not_ge
  refine ofReal_le_dimH_of_cantor_tree_gaps (a := a) (b := b) (ε := fun n ↦ g (K n) / 2)
    hm ?_ ?_ ?_ ?_ ?_ (fun n ↦ half_pos (D.gap_pos _))
    (fun n ↦ by exact div_le_div_of_nonneg_right (sg n).1 (by norm_num)) ?_ ?_ ?_
  · intro n ω
    unfold a b
    linarith [D.rad_pos (K n)]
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
    have hj : g (K n) ≤ |x (n + 1) ω - x (n + 1) η| := by
      change _ ≤ |f n (x n ω) (ω n) - f n (x n η) (η n)|
      rw [← dep _ ω η he]
      exact (hf n _ (hx n ω)).2 _ _ hne
    obtain ⟨hl, hr⟩ := hu
    obtain ⟨hl', hr'⟩ := hv
    unfold a at hl hl'
    unfold b at hr hr'
    rcases le_abs.mp hj with h | h
    · exact le_abs.mpr (Or.inl (by linarith [(sg n).2, D.gap_pos (K n)]))
    · exact le_abs.mpr (Or.inr (by linarith [(sg n).2, D.gap_pos (K n)]))
  · intro ω y hy
    refine T.inside y fun n ↦ ⟨x n ω, hx n ω, abs_le.mpr ?_⟩
    obtain ⟨hl, hr⟩ := hy n
    unfold a at hl
    unfold b at hr
    constructor <;> linarith
  · filter_upwards [e.1.tendsto_atTop.eventually
      (D.lower_rate ht (log 4096) (H (K 0) + s * log 4096))] with n hn'
    have hp (i) : 0 < (m i : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (hm i))
    have hgap : r (K n) / 4096 ≤ (m n : ℝ) * (g (K n) / 2) :=
      (D.branch_bounds (act n).2).2.2
    have hg := log_le_log (by have := D.rad_pos (K n); positivity) hgap
    rw [log_div (D.rad_pos _).ne' (by norm_num)] at hg
    have hgp := lt_of_lt_of_le (by have := D.rad_pos (K n); positivity) hgap
    have hprod : 0 < ∏ i ∈ Finset.range n, (m i : ℝ) :=
      Finset.prod_pos fun i _ ↦ hp i
    apply (log_le_log_iff zero_lt_one (mul_pos hprod (rpow_pos_of_pos hgp _))).mp
    rw [log_one, log_mul hprod.ne' (by positivity), log_rpow hgp]
    have hb := D.count_bound e n
    unfold m at hg ⊢
    linarith [mul_le_mul_of_nonneg_left hg hpos.le]

end Scales

end PaperLib.KimLiao
