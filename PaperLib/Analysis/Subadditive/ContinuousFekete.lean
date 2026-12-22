module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Continuous-Time Fekete's Lemma for Positive-Argument Subadditive Functions

For a real-valued function $f : \mathbb{R} \to \mathbb{R}$ that is subadditive on $(0, \infty)$,
$f(s + t) \le f(s) + f(t)$ for all $s, t > 0$, boundedness above on compact subintervals of
$(0, \infty)$ (or even merely on $[s, 2s]$ for each $s > 0$) suffices for Fekete convergence of
$f(t)/t$ as $t \to \infty$ to $\inf_{t > 0} f(t)/t$. No continuity or measurability assumption is
needed, and $f$ is permitted to take negative values.

This module extends `Mathlib.Analysis.Subadditive` and complements
`PaperLib.Analysis.Subadditive.PositiveFekete` with:

1. **Positive-argument subadditivity (`Subadditive.PosRealSubadditive`)**: closure under `0`,
   pointwise addition, nonnegative scalar multiplication, pointwise maxima, restriction of global
   `Subadditive` functions, and positive integer dilation $f(n s) \le n f(s)$.
2. **Continuous-time Fekete convergence**:
   - `Subadditive.tendsto_coe_div_atTop_continuousFeketeLim`: convergence in `EReal` of
     $(f(t)/t : \mathrm{EReal})$ to $\inf_{t > 0} (f(t)/t : \mathrm{EReal})$ under `BddAbove` on
     intervals $[s, 2s]$ (allowing $\inf = -\infty$).
   - `Subadditive.tendsto_div_atTop_csInf`,
     `Subadditive.tendsto_div_atTop_csInf_of_linear_lower`,
     `Subadditive.tendsto_div_atTop_csInf_of_nonneg`,
     `Subadditive.tendsto_div_atTop_csInf_of_continuous`: finite real convergence of $f(t)/t$ to
     $\inf_{t > 0} f(t)/t$ when $f(t)/t$ is bounded below on $(0, \infty)$ (in particular, when
     $c t \le f(t)$ or $0 \le f(t)$), including the compact-interval and continuous cases.
3. **Witnesses**: identity positive witness, quadratic negative witness, linear negative-valued
   witness $f(t) = -t$, and discontinuous witness $f(t) = \lceil t \rceil$ showing continuity and
   measurability hypotheses are unnecessary.

## Main declarations

* `Subadditive.PosRealSubadditive`, `Subadditive.posRealSubadditive_def`,
  `Subadditive.posRealSubadditive_iff`, `Subadditive.posRealSubadditive`.
* `Subadditive.PosRealSubadditive.zero`, `Subadditive.PosRealSubadditive.add`,
  `Subadditive.PosRealSubadditive.smul_of_nonneg`, `Subadditive.PosRealSubadditive.max`,
  `Subadditive.PosRealSubadditive.apply_nsmul_le`.
* `Subadditive.continuousFeketeLim`, `Subadditive.continuousFeketeLim_def`,
  `Subadditive.tendsto_coe_div_atTop_continuousFeketeLim`,
  `Subadditive.tendsto_div_atTop_csInf`, `Subadditive.tendsto_div_atTop_csInf_of_linear_lower`,
  `Subadditive.tendsto_div_atTop_csInf_of_nonneg`,
  `Subadditive.tendsto_div_atTop_csInf_of_continuous`.
* `Subadditive.id_posRealSubadditive_witness`, `Subadditive.not_posRealSubadditive_sq`,
  `Subadditive.neg_id_posRealSubadditive_witness`,
  `Subadditive.discontinuous_posRealSubadditive_witness`.

## References

* Eric B. Roon, Robert Sims, *On Quasi-Locality and Decay of Correlations for Long-Range Models
  of Open Quantum Spin Systems*, arXiv:2404.17577 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Subadditive

/-! ### 1. Positive-argument subadditivity and algebraic cone closure -/

section PosRealSubadditive

/-- A function $f : \alpha \to \beta$ is *positive-argument subadditive* if
$f(s + t) \le f(s) + f(t)$ for all strictly positive $s, t \in \alpha$. -/
@[expose] def PosRealSubadditive {α β : Type*} [Add α] [Zero α] [LT α] [Add β] [LE β]
    (f : α → β) : Prop :=
  ∀ s t : α, 0 < s → 0 < t → f (s + t) ≤ f s + f t

/-- Definitional equality expanding `Subadditive.PosRealSubadditive f`. -/
theorem posRealSubadditive_def {α β : Type*} [Add α] [Zero α] [LT α] [Add β] [LE β]
    (f : α → β) :
    PosRealSubadditive f = ∀ s t : α, 0 < s → 0 < t → f (s + t) ≤ f s + f t := rfl

/-- Characterization of `Subadditive.PosRealSubadditive f`. -/
@[simp, grind =]
theorem posRealSubadditive_iff {α β : Type*} [Add α] [Zero α] [LT α] [Add β] [LE β]
    {f : α → β} :
    PosRealSubadditive f ↔ ∀ s t : α, 0 < s → 0 < t → f (s + t) ≤ f s + f t := Iff.rfl

/-- Every globally subadditive function is positive-argument subadditive. -/
theorem posRealSubadditive {α β : Type*} [Add α] [Zero α] [LT α] [Add β] [LE β] {f : α → β}
    (hf : Subadditive f) : PosRealSubadditive f :=
  fun s t _ _ ↦ hf s t

/-- The identically zero map is positive-argument subadditive. -/
theorem PosRealSubadditive.zero {α β : Type*} [Add α] [Zero α] [LT α] [AddZeroClass β]
    [Preorder β] : PosRealSubadditive (0 : α → β) :=
  fun _ _ _ _ ↦ (add_zero (0 : β)).symm.le

/-- Pointwise sum of positive-argument subadditive maps is positive-argument subadditive. -/
theorem PosRealSubadditive.add {α β : Type*} [Add α] [Zero α] [LT α] [AddCommSemigroup β]
    [Preorder β] [AddLeftMono β] {f g : α → β} (hf : PosRealSubadditive f)
    (hg : PosRealSubadditive g) : PosRealSubadditive (f + g) :=
  fun s t hs ht ↦ by
    simpa only [Pi.add_apply, add_add_add_comm] using add_le_add (hf s t hs ht) (hg s t hs ht)

/-- Nonnegative scalar multiple of a positive-argument subadditive map is positive-argument
subadditive. -/
theorem PosRealSubadditive.smul_of_nonneg {R α β : Type*} [Semiring R] [PartialOrder R] [Add α]
    [Zero α] [LT α] [AddCommMonoid β] [Preorder β] [Module R β] [PosSMulMono R β]
    {f : α → β} (hf : PosRealSubadditive f) {c : R} (hc : 0 ≤ c) :
    PosRealSubadditive (c • f) :=
  fun s t hs ht ↦ by
    simpa only [Pi.smul_apply, smul_add] using smul_le_smul_of_nonneg_left (hf s t hs ht) hc

/-- Pointwise maximum of two positive-argument subadditive maps into a linear order is
positive-argument subadditive. -/
protected theorem PosRealSubadditive.max {α β : Type*} [Add α] [Zero α] [LT α]
    [AddCommSemigroup β] [LinearOrder β] [AddLeftMono β] {f g : α → β}
    (hf : PosRealSubadditive f) (hg : PosRealSubadditive g) :
    PosRealSubadditive (fun x ↦ max (f x) (g x)) :=
  fun s t hs ht ↦
    max_le ((hf s t hs ht).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hg s t hs ht).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Positive natural-multiple dilation bound $f(k s) \le k f(s)$ for $k \ge 1$, $s > 0$, and
positive-argument subadditive $f : \mathbb{R} \to \mathbb{R}$. -/
theorem PosRealSubadditive.apply_nsmul_le {f : ℝ → ℝ} (hf : PosRealSubadditive f) {k : ℕ}
    (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : f ((k : ℝ) * s) ≤ (k : ℝ) * f s := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hms : 0 < (m : ℝ) * s := mul_pos (Nat.cast_pos.mpr hm) hs
    calc f (((m + 1 : ℕ) : ℝ) * s) = f ((m : ℝ) * s + s) := by push_cast; ring_nf
      _ ≤ f ((m : ℝ) * s) + f s := hf _ s hms hs
      _ ≤ (m : ℝ) * f s + f s := by linarith
      _ = ((m + 1 : ℕ) : ℝ) * f s := by push_cast; ring

end PosRealSubadditive

/-! ### 2. Continuous-time Fekete convergence -/

section ContinuousFekete

/-- The extended-real infimum $\inf_{t > 0} f(t) / t \in [-\infty, +\infty]$ associated with
$f : \mathbb{R} \to \mathbb{R}$. -/
@[expose] def continuousFeketeLim (f : ℝ → ℝ) : EReal :=
  sInf ((fun t : ℝ ↦ ((f t / t : ℝ) : EReal)) '' Ioi 0)

theorem continuousFeketeLim_def (f : ℝ → ℝ) :
    continuousFeketeLim f = sInf ((fun t : ℝ ↦ ((f t / t : ℝ) : EReal)) '' Ioi 0) := rfl

/-- Core upper-bound step: fixing $s > 0$ and an upper bound $M$ for $f$ on $[s, 2s]$, for any
real $U > f(s)/s$ we eventually have $f(t)/t < U$ as $t \to \infty$. -/
private lemma eventually_div_lt_of_div_lt_aux {f : ℝ → ℝ} (hf : PosRealSubadditive f)
    {s : ℝ} (hs : 0 < s) (hbdd : BddAbove (f '' Icc s (2 * s))) {U : ℝ} (hU : f s / s < U) :
    ∀ᶠ t in atTop, f t / t < U := by
  obtain ⟨M, hM⟩ := hbdd
  have hM' : ∀ r ∈ Icc s (2 * s), f r ≤ M := fun r hr ↦ hM ⟨r, hr, rfl⟩
  let d : ℝ := U - f s / s
  have hd : 0 < d := sub_pos.mpr hU
  let T₀ : ℝ := max (2 * s) ((|M| + 2 * s * |f s / s| + 1) / d)
  filter_upwards [eventually_ge_atTop T₀] with t ht
  have ht2s : 2 * s ≤ t := (le_max_left _ _).trans ht
  have htd : (|M| + 2 * s * |f s / s| + 1) / d ≤ t := (le_max_right _ _).trans ht
  have htpos : 0 < t := lt_of_lt_of_le (by linarith) ht2s
  let q : ℤ := ⌊t / s⌋ - 1
  have hq_ge1 : (1 : ℤ) ≤ q := by
    have hts : 2 ≤ t / s := (le_div_iff₀ hs).mpr (by linarith)
    have : (2 : ℤ) ≤ ⌊t / s⌋ := Int.le_floor.mpr (by exact_mod_cast hts)
    omega
  let n : ℕ := q.toNat
  have hn1 : 1 ≤ n := by
    dsimp [n]
    omega
  have hn_cast : (n : ℝ) = (q : ℝ) := by
    have hq0 : 0 ≤ q := by omega
    exact_mod_cast Int.toNat_of_nonneg hq0
  let r : ℝ := t - (n : ℝ) * s
  have hq_le : (q : ℝ) ≤ t / s - 1 := by
    have hfl : (⌊t / s⌋ : ℝ) ≤ t / s := Int.floor_le (t / s)
    dsimp [q]
    push_cast
    linarith
  have hlt_q : t / s - 2 < (q : ℝ) := by
    have hfl : t / s - 1 < (⌊t / s⌋ : ℝ) := Int.sub_one_lt_floor (t / s)
    dsimp [q]
    push_cast
    linarith
  have hr_mem : r ∈ Icc s (2 * s) := by
    refine ⟨?_, ?_⟩
    · have hns : (n : ℝ) * s ≤ t - s := by
        rw [hn_cast]
        calc (q : ℝ) * s ≤ (t / s - 1) * s := mul_le_mul_of_nonneg_right hq_le hs.le
          _ = t - s := by field_simp [hs.ne']
      dsimp [r]; linarith
    · have hns : t - 2 * s < (n : ℝ) * s := by
        rw [hn_cast]
        calc t - 2 * s = (t / s - 2) * s := by field_simp [hs.ne']
          _ < (q : ℝ) * s := mul_lt_mul_of_pos_right hlt_q hs
      dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_lt_of_le hs hr_mem.1
  have hns_pos : 0 < (n : ℝ) * s := mul_pos (Nat.cast_pos.mpr hn1) hs
  have hft : f t ≤ (n : ℝ) * f s + M := by
    have hn_le := hf.apply_nsmul_le hn1 hs
    have hM_le := hM' r hr_mem
    have hadd := hf _ _ hns_pos hr_pos
    have htr : f ((n : ℝ) * s + r) = f t := by simp [r]
    linarith
  have h_err : (n : ℝ) * f s + M - U * t < 0 := by
    have h1 : (n : ℝ) * f s - (n : ℝ) * s * U = -((n : ℝ) * s * d) := by
      have hfs : f s = s * (f s / s) := (mul_div_cancel₀ _ hs.ne').symm
      rw [hfs]; dsimp [d]; ring
    have h2 : M - r * U = (M - r * (f s / s)) - r * d := by dsimp [d]; ring
    have ht_split : t = (n : ℝ) * s + r := by simp [r]
    have hsplit : (n : ℝ) * f s + M - U * t = (M - r * (f s / s)) - t * d := by
      rw [ht_split] at *
      linear_combination h1 + h2
    have hM_bound : M - r * (f s / s) ≤ |M| + 2 * s * |f s / s| := by
      have hMle : M ≤ |M| := le_abs_self M
      have hprod : -(r * (f s / s)) ≤ r * |f s / s| := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs (f s / s)) hr_pos.le
      have hprod2 : r * |f s / s| ≤ 2 * s * |f s / s| :=
        mul_le_mul_of_nonneg_right hr_mem.2 (abs_nonneg _)
      linarith
    have htd' : |M| + 2 * s * |f s / s| + 1 ≤ t * d := (div_le_iff₀ hd).mp htd
    linarith
  exact (div_lt_iff₀ htpos).mpr (by linarith)

/-- **Continuous-Time Fekete's Lemma in `EReal`**: if $f : \mathbb{R} \to \mathbb{R}$ is
positive-argument subadditive and bounded above on $[s, 2s]$ for every $s > 0$, then
$((f(t)/t : \mathbb{R}) : \mathrm{EReal})$ converges as $t \to \infty$ to
`continuousFeketeLim f = sInf ((fun t ↦ (f t / t : EReal)) '' Ioi 0)`. -/
theorem tendsto_coe_div_atTop_continuousFeketeLim {f : ℝ → ℝ} (hf : PosRealSubadditive f)
    (hbdd : ∀ s : ℝ, 0 < s → BddAbove (f '' Icc s (2 * s))) :
    Tendsto (fun t : ℝ ↦ ((f t / t : ℝ) : EReal)) atTop (𝓝 (continuousFeketeLim f)) := by
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun U hU ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hle : continuousFeketeLim f ≤ ((f t / t : ℝ) : EReal) :=
      sInf_le ⟨t, ht, rfl⟩
    exact lt_of_lt_of_le hl hle
  · cases U using EReal.rec with
    | bot =>
      exfalso
      exact not_lt_bot hU
    | top =>
      exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe u =>
      have hU' : sInf ((fun t : ℝ ↦ ((f t / t : ℝ) : EReal)) '' Ioi 0) < (u : EReal) := hU
      obtain ⟨y, ⟨s, hs, rfl⟩, hy⟩ := sInf_lt_iff.mp hU'
      have hsu : f s / s < u := EReal.coe_lt_coe_iff.mp hy
      exact (eventually_div_lt_of_div_lt_aux hf hs (hbdd s hs) hsu).mono fun t ht ↦
        EReal.coe_lt_coe_iff.mpr ht

/-- **Continuous-Time Fekete's Lemma (Real-Valued)**: if $f : \mathbb{R} \to \mathbb{R}$ is
positive-argument subadditive, bounded above on every $[s, 2s]$ ($s > 0$), and $t \mapsto f(t)/t$ is
bounded below on $(0, \infty)$, then $f(t)/t$ converges as $t \to \infty$ to
$\inf_{t > 0} f(t)/t$. -/
theorem tendsto_div_atTop_csInf {f : ℝ → ℝ} (hf : PosRealSubadditive f)
    (hbddAbove : ∀ s : ℝ, 0 < s → BddAbove (f '' Icc s (2 * s)))
    (hbddBelow : BddBelow ((fun t : ℝ ↦ f t / t) '' Ioi 0)) :
    Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 (sInf ((fun t : ℝ ↦ f t / t) '' Ioi 0))) := by
  let L : ℝ := sInf ((fun t : ℝ ↦ f t / t) '' Ioi 0)
  have hcoe : continuousFeketeLim f = (L : EReal) := by
    rw [continuousFeketeLim_def]
    refine le_antisymm ?_ ?_
    · rw [← not_lt]
      intro hlt
      obtain ⟨r, hLr, hrS⟩ := EReal.exists_between_coe_real hlt
      have hne : ((fun t : ℝ ↦ f t / t) '' Ioi 0).Nonempty := ⟨f 1 / 1, 1, one_pos, rfl⟩
      obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne (EReal.coe_lt_coe_iff.mp hLr)
      have hle : sInf ((fun t : ℝ ↦ ((f t / t : ℝ) : EReal)) '' Ioi 0) ≤
          ((f t / t : ℝ) : EReal) := sInf_le ⟨t, ht, rfl⟩
      exact absurd (hle.trans_lt (EReal.coe_lt_coe_iff.mpr hy)) (not_lt_of_ge hrS.le)
    · refine le_sInf ?_
      rintro _ ⟨t, ht, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (csInf_le hbddBelow ⟨t, ht, rfl⟩)
  have he := (tendsto_coe_div_atTop_continuousFeketeLim hf hbddAbove).congr fun _ ↦ rfl
  rw [hcoe] at he
  exact EReal.tendsto_coe.mp he

/-- **Continuous-Time Fekete's Lemma under a linear lower bound** $c t \le f(t)$ ($t > 0$):
no nonnegativity assumption is needed on $f$ (covering e.g. $f(t) = \log \|S_t\|$). -/
theorem tendsto_div_atTop_csInf_of_linear_lower {f : ℝ → ℝ} (hf : PosRealSubadditive f) {c : ℝ}
    (hlow : ∀ t : ℝ, 0 < t → c * t ≤ f t)
    (hbddAbove : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (f '' Icc a b)) :
    Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 (sInf ((fun t : ℝ ↦ f t / t) '' Ioi 0))) :=
  tendsto_div_atTop_csInf hf
    (fun s hs ↦ hbddAbove s (2 * s) hs (by linarith))
    ⟨c, by rintro _ ⟨t, ht, rfl⟩; exact (le_div_iff₀ ht).mpr (hlow t ht)⟩

/-- **Continuous-Time Fekete's Lemma for nonnegative functions** bounded above on compact
intervals of $(0, \infty)$: $\lim_{t \to \infty} f(t)/t = \inf_{t > 0} f(t)/t$. -/
theorem tendsto_div_atTop_csInf_of_nonneg {f : ℝ → ℝ} (hf : PosRealSubadditive f)
    (hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t)
    (hbddAbove : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (f '' Icc a b)) :
    Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 (sInf ((fun t : ℝ ↦ f t / t) '' Ioi 0))) :=
  tendsto_div_atTop_csInf_of_linear_lower hf (c := 0)
    (fun t ht ↦ by simpa only [zero_mul] using hnonneg t ht) hbddAbove

/-- **Continuous-Time Fekete's Lemma for continuous positive-argument subadditive functions**
with $t \mapsto f(t)/t$ bounded below on $(0, \infty)$. -/
theorem tendsto_div_atTop_csInf_of_continuous {f : ℝ → ℝ} (hf : PosRealSubadditive f)
    (hcont : ContinuousOn f (Ioi 0))
    (hbddBelow : BddBelow ((fun t : ℝ ↦ f t / t) '' Ioi 0)) :
    Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 (sInf ((fun t : ℝ ↦ f t / t) '' Ioi 0))) :=
  tendsto_div_atTop_csInf hf
    (fun _ hs ↦ isCompact_Icc.bddAbove_image (hcont.mono (fun _ hx ↦ lt_of_lt_of_le hs hx.1)))
    hbddBelow

end ContinuousFekete

/-! ### 3. Concrete positive, negative, sign-changing, and discontinuous witnesses -/

section Witnesses

/-- Positive witness: $f(t) = t$ is positive-argument subadditive, bounded above on every compact
interval $[a, b] \subset (0, \infty)$, nonnegative, and $f(t)/t \to 1 = \inf_{t > 0} f(t)/t$. -/
theorem id_posRealSubadditive_witness :
    PosRealSubadditive (id : ℝ → ℝ) ∧
      (∀ t : ℝ, 0 < t → 0 ≤ id t) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (id '' Icc a b)) ∧
      sInf ((fun t : ℝ ↦ id t / t) '' Ioi 0) = 1 ∧
      Tendsto (fun t : ℝ ↦ id t / t) atTop (𝓝 1) := by
  have hsub : PosRealSubadditive (id : ℝ → ℝ) := fun _ _ _ _ ↦ le_rfl
  have hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ id t := fun _ ht ↦ ht.le
  have hbdd : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (id '' Icc a b) := fun _ b _ _ ↦
    ⟨b, by rintro _ ⟨_, hx, rfl⟩; exact hx.2⟩
  have hset : ((fun t : ℝ ↦ id t / t) '' Ioi 0) = {1} := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      simp [ht.ne']
    · rintro rfl
      exact ⟨1, one_pos, by simp⟩
  have hinf : sInf ((fun t : ℝ ↦ id t / t) '' Ioi 0) = 1 := by rw [hset]; simp
  have htend := tendsto_div_atTop_csInf_of_nonneg hsub hnonneg hbdd
  rw [hinf] at htend
  exact ⟨hsub, hnonneg, hbdd, hinf, htend⟩

/-- Negative witness: $f(t) = t^2$ fails positive-argument subadditivity since
$(1 + 1)^2 = 4 > 1^2 + 1^2$. -/
theorem not_posRealSubadditive_sq : ¬ PosRealSubadditive (fun t : ℝ ↦ t ^ 2) := by
  intro h
  have := h 1 1 one_pos one_pos
  norm_num at this

/-- Negative-valued linear witness: $f(t) = -t$ is strictly negative on $(0, \infty)$,
positive-argument subadditive, obeys the linear lower bound $-t \le f(t)$, and converges via
`tendsto_div_atTop_csInf_of_linear_lower` to $-1$. -/
theorem neg_id_posRealSubadditive_witness :
    PosRealSubadditive (fun t : ℝ ↦ -t) ∧
      (∀ t : ℝ, 0 < t → (-1 : ℝ) * t ≤ -t) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → BddAbove ((fun t : ℝ ↦ -t) '' Icc a b)) ∧
      sInf ((fun t : ℝ ↦ (-t) / t) '' Ioi 0) = -1 ∧
      Tendsto (fun t : ℝ ↦ (-t) / t) atTop (𝓝 (-1)) := by
  have hsub : PosRealSubadditive (fun t : ℝ ↦ -t) := fun _ _ _ _ ↦ by linarith
  have hlow : ∀ t : ℝ, 0 < t → (-1 : ℝ) * t ≤ -t := fun _ _ ↦ by linarith
  have hbdd : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove ((fun t : ℝ ↦ -t) '' Icc a b) :=
    fun a _ _ _ ↦ ⟨-a, by rintro _ ⟨_, hx, rfl⟩; exact neg_le_neg hx.1⟩
  have hset : ((fun t : ℝ ↦ (-t) / t) '' Ioi 0) = {-1} := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      simp [ht.ne']
    · rintro rfl
      exact ⟨1, one_pos, by norm_num⟩
  have hinf : sInf ((fun t : ℝ ↦ (-t) / t) '' Ioi 0) = -1 := by rw [hset]; simp
  have htend := tendsto_div_atTop_csInf_of_linear_lower hsub hlow hbdd
  rw [hinf] at htend
  exact ⟨hsub, hlow, hbdd, hinf, htend⟩

/-- Discontinuous separation witness: the ceiling function $f(t) = \lceil t \rceil$ is
discontinuous at $t = 1$, nonnegative, positive-argument subadditive, and bounded above on compact
intervals, and still converges via `tendsto_div_atTop_csInf_of_nonneg` to
$\inf_{t > 0} \lceil t \rceil / t = 1$. -/
theorem discontinuous_posRealSubadditive_witness :
    let f : ℝ → ℝ := fun t ↦ (⌈t⌉ : ℝ)
    PosRealSubadditive f ∧
      (∀ t : ℝ, 0 < t → 0 ≤ f t) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (f '' Icc a b)) ∧
      ¬ ContinuousAt f 1 ∧
      sInf ((fun t : ℝ ↦ f t / t) '' Ioi 0) = 1 ∧
      Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 1) := by
  intro f
  have hsub : PosRealSubadditive f := fun s t _ _ ↦ by
    dsimp [f]
    exact_mod_cast Int.ceil_add_le s t
  have hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t := fun t ht ↦ by
    dsimp [f]
    exact_mod_cast (Int.ceil_pos.mpr ht).le
  have hbdd : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (f '' Icc a b) := fun _ b _ _ ↦
    ⟨(⌈b⌉ : ℝ), by
      rintro _ ⟨x, hx, rfl⟩
      dsimp [f]
      exact_mod_cast Int.ceil_mono hx.2⟩
  have hdisc : ¬ ContinuousAt f 1 := by
    intro hcont
    have hgt : ∀ᶠ t in 𝓝 (1 : ℝ), f t < (3 / 2 : ℝ) :=
      hcont.eventually (Iio_mem_nhds (by dsimp [f]; norm_num))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hgt
    have hhalf : dist (1 + min δ 1 / 2) 1 < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith [min_le_left δ 1]
    have hval := hδ hhalf
    have hceil2 : (2 : ℤ) ≤ ⌈1 + min δ 1 / 2⌉ := by
      refine Int.le_ceil_iff.mpr ?_
      have : (0 : ℝ) < min δ 1 := lt_min hδpos one_pos
      linarith
    have hceil2r : (2 : ℝ) ≤ f (1 + min δ 1 / 2) := by
      dsimp [f]
      exact_mod_cast hceil2
    linarith
  have hge1 : ∀ t : ℝ, 0 < t → 1 ≤ f t / t := fun t ht ↦
    (one_le_div ht).mpr (Int.le_ceil t)
  have hset_le : 1 ≤ sInf ((fun t : ℝ ↦ f t / t) '' Ioi 0) := by
    refine le_csInf ⟨f 1 / 1, 1, one_pos, rfl⟩ ?_
    intro y hy
    rcases hy with ⟨t, ht, rfl⟩
    exact hge1 t ht
  have hbb : BddBelow ((fun t : ℝ ↦ f t / t) '' Ioi 0) :=
    ⟨(1 : ℝ), by rintro _ ⟨t, ht, rfl⟩; exact hge1 t ht⟩
  have hinf_le : sInf ((fun t : ℝ ↦ f t / t) '' Ioi 0) ≤ 1 := by
    have hle := csInf_le hbb ⟨1, one_pos, rfl⟩
    dsimp [f] at hle
    simpa using hle
  have hinf : sInf ((fun t : ℝ ↦ f t / t) '' Ioi 0) = 1 := le_antisymm hinf_le hset_le
  have htend := tendsto_div_atTop_csInf_of_nonneg hsub hnonneg hbdd
  rw [hinf] at htend
  exact ⟨hsub, hnonneg, hbdd, hdisc, hinf, htend⟩

end Witnesses

end Subadditive
