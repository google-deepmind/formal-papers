module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# One-Dimensional Krasnoselskii Iterations, Hillam's Theorem, and Global Newton--Raphson Convergence

This module develops one-dimensional fixed-point convergence for lower-Lipschitz maps on real
intervals and the real line, together with endpoint derivative continuity and global convergence of
Newton--Raphson iteration:

- **Lower-Lipschitz maps (`IsLowerLipschitzOn`)**: one-sided difference-quotient lower bounds
  $-L(x - y) \le h(x) - h(y)$ for $y < x$, equivalences with monotonicity of $x \mapsto h(x) + L x$,
  embeddings from `LipschitzOnWith` and `MonotoneOn`, subset monotonicity, reflection invariance
  under $x \mapsto -h(-x)$, and monotonicity of `krasnoselskiiAvg t h` for $0 \le t$ and
  $t(1 + L) \le 1$.
- **Monotone convergence without self-mapping**: convergence of the midpoint iteration
  `krasnoselskiiAvg (1 / 2) h` for differentiable maps with $h' \ge -1$, and general
  `krasnoselskiiAvg t h` convergence on `[a, c]` and `[c, b]` for continuous lower-Lipschitz
  maps with no fixed points away from `c`.
- **Global dichotomies and Hillam's theorem**: monotone convergence to a fixed point or
  divergence to `±∞` on `ℝ`, monotone convergence or strict monotone exit on `[a, b]`, and
  Hillam's fixed-point theorem for continuous lower-Lipschitz and Lipschitz self-maps of compact
  intervals.
- **Endpoint derivative continuity and global Newton--Raphson convergence**: continuity of
  `derivWithin h (Icc a c)` at all points of `[a, c]` (including endpoints) when `deriv h` is
  monotone or antitone on `(a, c)`, and global convergence of Newton's method on `[a, c]` and
  `[c, b]` via monotonicity of the Newton map as a `t = 1, L = 0` Krasnoselskii iteration.
- **Witnesses and sharpness**: concrete non-contractive oscillating Hillam witness, concrete
  quadratic Newton witness, and a discontinuous monotone sharpness counterexample.

## Main declarations

- `IsLowerLipschitzOn`, `isLowerLipschitzOn_def`, `isLowerLipschitzOn_iff`,
  `isLowerLipschitzOn_iff_div`, `isLowerLipschitzOn_iff_monotoneOn`,
  `LipschitzOnWith.isLowerLipschitzOn`, `MonotoneOn.isLowerLipschitzOn`,
  `IsLowerLipschitzOn.mono`, `IsLowerLipschitzOn.neg_comp_neg`
- `monotoneOn_krasnoselskiiAvg_of_isLowerLipschitzOn`
- `tendsto_krasnoselskiiAvg_half_Icc_left`, `tendsto_krasnoselskiiAvg_half_Icc_right`
- `tendsto_krasnoselskiiAvg_Icc_left_of_isLowerLipschitzOn`,
  `tendsto_krasnoselskiiAvg_Icc_right_of_isLowerLipschitzOn`
- `krasnoselskiiAvg_real_dichotomy_of_isLowerLipschitzOn`,
  `krasnoselskiiAvg_Icc_dichotomy_of_isLowerLipschitzOn`,
  `hillam_tendsto_krasnoselskiiAvg_of_isLowerLipschitzOn`,
  `hillam_tendsto_krasnoselskiiAvg_of_lipschitzOnWith`
- `continuousOn_derivWithin_Icc_of_monotoneOn`, `continuousOn_derivWithin_Icc_of_antitoneOn`,
  `newton_tendsto_Icc_left`, `newton_tendsto_Icc_right`
- `hillam_witness_Icc`, `newton_witness_Icc_left`, `not_tendsto_fixedPt_of_not_continuousOn`

## References

* Hassan Khandani, *Some extensions of Krasnoselskii's fixed point result for real functions*,
  arXiv:2209.03247 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

section LowerLipschitz

/-- A real function $h : \mathbb{R} \to \mathbb{R}$ is $L$-lower Lipschitz on $s \subseteq
\mathbb{R}$ if $-L (x - y) \le h(x) - h(y)$ for all $x, y \in s$ with $y < x$. -/
def IsLowerLipschitzOn (L : ℝ) (s : Set ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → y < x → -L * (x - y) ≤ h x - h y

/-- Definitional equality for `IsLowerLipschitzOn`. -/
theorem isLowerLipschitzOn_def (L : ℝ) (s : Set ℝ) (h : ℝ → ℝ) :
    IsLowerLipschitzOn L s h =
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → y < x → -L * (x - y) ≤ h x - h y) := rfl

/-- Characterization of `IsLowerLipschitzOn` in terms of the one-sided lower bound
$-L (x - y) \le h(x) - h(y)$ for $y < x$. -/
@[simp, grind =]
theorem isLowerLipschitzOn_iff {L : ℝ} {s : Set ℝ} {h : ℝ → ℝ} :
    IsLowerLipschitzOn L s h ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → y < x → -L * (x - y) ≤ h x - h y := Iff.rfl

/-- Difference-quotient characterization of `IsLowerLipschitzOn`: $h$ is $L$-lower Lipschitz on $s$
if and only if $-L \le \frac{h(x) - h(y)}{x - y}$ for all $x, y \in s$ with $y < x$. -/
theorem isLowerLipschitzOn_iff_div {L : ℝ} {s : Set ℝ} {h : ℝ → ℝ} :
    IsLowerLipschitzOn L s h ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → y < x → -L ≤ (h x - h y) / (x - y) := by
  refine ⟨fun hh x hx y hy hyx ↦ ?_, fun hh x hx y hy hyx ↦ ?_⟩
  · exact (le_div_iff₀ (sub_pos.mpr hyx)).mpr (hh hx hy hyx)
  · exact (le_div_iff₀ (sub_pos.mpr hyx)).mp (hh hx hy hyx)

/-- Monotonicity characterization of `IsLowerLipschitzOn`: $h$ is $L$-lower Lipschitz on $s$ if and
only if $x \mapsto h(x) + L x$ is monotone on $s$. -/
theorem isLowerLipschitzOn_iff_monotoneOn {L : ℝ} {s : Set ℝ} {h : ℝ → ℝ} :
    IsLowerLipschitzOn L s h ↔ MonotoneOn (fun x ↦ h x + L * x) s := by
  refine ⟨fun hh y hy x hx hyx ↦ ?_, fun hh x hx y hy hyx ↦ ?_⟩
  · rcases hyx.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hle := hh hx hy hlt
      linarith
  · have hle := hh hy hx hyx.le
    linarith

/-- Every $K$-Lipschitz function on $s$ is $K$-lower Lipschitz on $s$. -/
theorem LipschitzOnWith.isLowerLipschitzOn {K : ℝ≥0} {s : Set ℝ} {h : ℝ → ℝ}
    (hh : LipschitzOnWith K h s) : IsLowerLipschitzOn (K : ℝ) s h := by
  intro x hx y hy hyx
  have hdist : dist (h y) (h x) ≤ (K : ℝ) * dist y x := hh.dist_le_mul y hy x hx
  rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)] at hdist
  have hle : h y - h x ≤ (K : ℝ) * (x - y) := (abs_le.mp hdist).2.trans (by ring_nf; rfl)
  linarith

/-- Every monotone function on $s$ is $0$-lower Lipschitz on $s$. -/
theorem MonotoneOn.isLowerLipschitzOn {s : Set ℝ} {h : ℝ → ℝ} (hh : MonotoneOn h s) :
    IsLowerLipschitzOn 0 s h := by
  intro x hx y hy hyx
  have hle := hh hy hx hyx.le
  linarith

/-- Subset monotonicity for `IsLowerLipschitzOn`. -/
theorem IsLowerLipschitzOn.mono {L : ℝ} {s t : Set ℝ} {h : ℝ → ℝ}
    (hh : IsLowerLipschitzOn L t h) (hst : s ⊆ t) : IsLowerLipschitzOn L s h :=
  fun _ hx _ hy hyx ↦ hh (hst hx) (hst hy) hyx

/-- Reflection invariance of `IsLowerLipschitzOn`: if $h$ is $L$-lower Lipschitz on $s$, then
$x \mapsto -h(-x)$ is $L$-lower Lipschitz on $-s$. -/
theorem IsLowerLipschitzOn.neg_comp_neg {L : ℝ} {s : Set ℝ} {h : ℝ → ℝ}
    (hh : IsLowerLipschitzOn L s h) : IsLowerLipschitzOn L (-s) (fun x ↦ -h (-x)) := by
  intro x hx y hy hyx
  have hle := hh hy hx (neg_lt_neg hyx)
  linarith

/-- If $h$ is continuous on $[a, b]$ and differentiable on $(a, b)$ with $h'(x) \ge -L$ on
$(a, b)$, then $h$ is $L$-lower Lipschitz on $[a, b]$. -/
private theorem isLowerLipschitzOn_Icc_of_deriv_ge {L a b : ℝ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b)) (hd : DifferentiableOn ℝ h (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, -L ≤ deriv h x) : IsLowerLipschitzOn L (Icc a b) h := by
  intro x hx y hy hyx
  have hyx_sub : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
  have hcyx : ContinuousOn h (Icc y x) := hc.mono hyx_sub
  have hdyx : DifferentiableOn ℝ h (Ioo y x) :=
    hd.mono (Ioo_subset_Ioo hy.1 hx.2)
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope h hyx hcyx hdyx
  have hξ_mem : ξ ∈ Ioo a b := Ioo_subset_Ioo hy.1 hx.2 hξ
  have hle : -L ≤ (h x - h y) / (x - y) := hslope ▸ hderiv ξ hξ_mem
  exact (le_div_iff₀ (sub_pos.mpr hyx)).mp hle

end LowerLipschitz

section KrasnoselskiiMonotonicity

/-- If $h$ is $L$-lower Lipschitz on $s \subseteq \mathbb{R}$, $0 \le t$, and $t(1 + L) \le 1$,
then the Krasnoselskii average `krasnoselskiiAvg t h` is monotone on $s$. -/
theorem monotoneOn_krasnoselskiiAvg_of_isLowerLipschitzOn {L : ℝ} {s : Set ℝ} {h : ℝ → ℝ}
    {t : ℝ} (hh : IsLowerLipschitzOn L s h) (ht0 : 0 ≤ t) (htL : t * (1 + L) ≤ 1) :
    MonotoneOn (krasnoselskiiAvg t h) s := by
  intro y hy x hx hyx
  rcases hyx.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hll := hh hx hy hlt
    have hmul : t * (-L * (x - y)) ≤ t * (h x - h y) := mul_le_mul_of_nonneg_left hll ht0
    have hgap : 0 ≤ (1 - t * (1 + L)) * (x - y) :=
      mul_nonneg (sub_nonneg.mpr htL) (sub_pos.mpr hlt).le
    simp only [krasnoselskiiAvg_apply, smul_eq_mul]
    linarith

end KrasnoselskiiMonotonicity

section IntervalConvergence

/-- Auxiliary helper: `krasnoselskiiAvg t (fun x ↦ -h (-x)) (-x) = - krasnoselskiiAvg t h x`. -/
private theorem krasnoselskiiAvg_neg_comp_neg (t : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    krasnoselskiiAvg t (fun y ↦ -h (-y)) (-x) = -krasnoselskiiAvg t h x := by
  simp only [krasnoselskiiAvg_apply, smul_eq_mul, neg_neg]
  ring

/-- Auxiliary helper: iterating `krasnoselskiiAvg t (fun y ↦ -h (-y))` from `-x₀` negates the
iterate of `krasnoselskiiAvg t h` from `x₀`. -/
private theorem iterate_krasnoselskiiAvg_neg_comp_neg (t : ℝ) (h : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    (krasnoselskiiAvg t (fun y ↦ -h (-y)))^[n] (-x₀) = -((krasnoselskiiAvg t h)^[n] x₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      krasnoselskiiAvg_neg_comp_neg]

/-- If $h$ is continuous on $[a, c]$, $L$-lower Lipschitz on $[a, c]$ with $L \ge 0$, satisfies
$x < h(x)$ on $[a, c)$ and $h(c) = c$, and $0 < t \le \frac{1}{1 + L}$, then for every
$x_0 \in [a, c]$ the Krasnoselskii iterates $T_t^n(x_0)$ form a monotone increasing sequence
converging to $c$. -/
theorem tendsto_krasnoselskiiAvg_Icc_left_of_isLowerLipschitzOn {L a c t x₀ : ℝ} {h : ℝ → ℝ}
    (hL : 0 ≤ L) (hac : a < c) (hc : ContinuousOn h (Icc a c))
    (hll : IsLowerLipschitzOn L (Icc a c) h) (hgt : ∀ x ∈ Ico a c, x < h x) (hfc : h c = c)
    (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L)) (hx₀ : x₀ ∈ Icc a c) :
    Monotone (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀) ∧
      Tendsto (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀) atTop (𝓝 c) := by
  set g := krasnoselskiiAvg t h
  have h1L : 0 < 1 + L := by linarith
  have ht_mul : t * (1 + L) ≤ 1 := (le_div_iff₀ h1L).mp htL
  have hg_mono : MonotoneOn g (Icc a c) :=
    monotoneOn_krasnoselskiiAvg_of_isLowerLipschitzOn hll ht0.le ht_mul
  have hgc : g c = c := by simp [g, krasnoselskiiAvg_apply, hfc]; ring
  have hstep : ∀ x ∈ Icc a c, x ≤ g x ∧ g x ≤ c := by
    intro x hx
    have hle_c : g x ≤ c := hgc ▸ hg_mono hx (right_mem_Icc.mpr hac.le) hx.2
    rcases hx.2.eq_or_lt with rfl | hxc
    · exact ⟨hgc.ge, hle_c⟩
    · have hlt : x < h x := hgt x ⟨hx.1, hxc⟩
      have hgx : x < g x := by
        have hdiff : g x - x = t * (h x - x) := by
          simpa [g, smul_eq_mul] using krasnoselskiiAvg_sub_self t h x
        linarith [mul_pos ht0 (sub_pos.mpr hlt)]
      exact ⟨hgx.le, hle_c⟩
  have hmem : ∀ n, g^[n] x₀ ∈ Icc a c := by
    intro n
    induction n with
    | zero => simpa using hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := hstep (g^[n] x₀) ih
      exact ⟨ih.1.trans h1, h2⟩
  have hmono : Monotone (fun n ↦ g^[n] x₀) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [Function.iterate_succ_apply']
    exact (hstep (g^[n] x₀) (hmem n)).1
  have hbdd : BddAbove (range fun n ↦ g^[n] x₀) :=
    ⟨c, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩
  set l := ⨆ n, g^[n] x₀
  have htend : Tendsto (fun n ↦ g^[n] x₀) atTop (𝓝 l) := tendsto_atTop_ciSup hmono hbdd
  have hl_mem : l ∈ Icc a c := by
    refine ⟨(hmem 0).1.trans (le_ciSup hbdd 0), ciSup_le fun n ↦ (hmem n).2⟩
  have hg_cont : ContinuousOn g (Icc a c) := by
    have heq : g = fun x ↦ (1 - t) * x + t * h x := by
      ext x; simp [g, krasnoselskiiAvg_apply, smul_eq_mul]
    rw [heq]
    exact ((continuous_const.mul continuous_id).continuousOn).add
      (continuousOn_const.mul hc)
  have htend_succ : Tendsto (fun n ↦ g (g^[n] x₀)) atTop (𝓝 (g l)) :=
    (hg_cont l hl_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall hmem))
  have htend_shift : Tendsto (fun n ↦ g (g^[n] x₀)) atTop (𝓝 l) := by
    simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr htend
  have hgl : g l = l := tendsto_nhds_unique htend_succ htend_shift
  have hhl : h l = l :=
    (isFixedPt_krasnoselskiiAvg_iff ht0.ne').mp hgl
  have hlc : l = c := by
    rcases hl_mem.2.eq_or_lt with hlc_eq | hlt
    · exact hlc_eq
    · exact absurd hhl (hgt l ⟨hl_mem.1, hlt⟩).ne'
  exact ⟨hmono, hlc ▸ htend⟩

/-- Mirror of `tendsto_krasnoselskiiAvg_Icc_left_of_isLowerLipschitzOn` on `[c, b]`: if $h$ is
continuous and $L$-lower Lipschitz on $[c, b]$ with $L \ge 0$, satisfies $h(x) < x$ on $(c, b]$
and $h(c) = c$, and $0 < t \le \frac{1}{1 + L}$, then for every $x_0 \in [c, b]$ the Krasnoselskii
iterates $T_t^n(x_0)$ form a monotone decreasing sequence converging to $c$. -/
theorem tendsto_krasnoselskiiAvg_Icc_right_of_isLowerLipschitzOn {L c b t x₀ : ℝ} {h : ℝ → ℝ}
    (hL : 0 ≤ L) (hcb : c < b) (hc : ContinuousOn h (Icc c b))
    (hll : IsLowerLipschitzOn L (Icc c b) h) (hlt : ∀ x ∈ Ioc c b, h x < x) (hfc : h c = c)
    (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L)) (hx₀ : x₀ ∈ Icc c b) :
    Antitone (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀) ∧
      Tendsto (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀) atTop (𝓝 c) := by
  let h' : ℝ → ℝ := fun y ↦ -h (-y)
  have hneg_mem : ∀ y ∈ Icc (-b) (-c), -y ∈ Icc c b :=
    fun y hy ↦ ⟨le_neg.mp hy.2, neg_le.mp hy.1⟩
  have hc' : ContinuousOn h' (Icc (-b) (-c)) :=
    (hc.comp continuous_neg.continuousOn hneg_mem).neg
  have hll' : IsLowerLipschitzOn L (Icc (-b) (-c)) h' := by
    simpa [h', Set.neg_Icc] using hll.neg_comp_neg
  have hgt' : ∀ y ∈ Ico (-b) (-c), y < h' y := by
    intro y hy
    have hmy : -y ∈ Ioc c b := ⟨lt_neg.mp hy.2, neg_le.mp hy.1⟩
    have := hlt (-y) hmy
    dsimp [h']
    linarith
  have hfc' : h' (-c) = -c := by simp [h', hfc]
  have hx₀' : -x₀ ∈ Icc (-b) (-c) := ⟨neg_le_neg hx₀.2, neg_le_neg hx₀.1⟩
  obtain ⟨hmono, htend⟩ := tendsto_krasnoselskiiAvg_Icc_left_of_isLowerLipschitzOn hL
    (neg_lt_neg hcb) hc' hll' hgt' hfc' ht0 htL hx₀'
  have hseq : ∀ n, (krasnoselskiiAvg t h')^[n] (-x₀) = -((krasnoselskiiAvg t h)^[n] x₀) :=
    iterate_krasnoselskiiAvg_neg_comp_neg t h x₀
  refine ⟨fun m n hmn ↦ ?_, ?_⟩
  · have hle := hmono hmn
    dsimp only at hle
    rw [hseq m, hseq n] at hle
    exact neg_le_neg_iff.mp hle
  · have htend' : Tendsto (fun n ↦ -((krasnoselskiiAvg t h)^[n] x₀)) atTop (𝓝 (-c)) :=
      htend.congr fun n ↦ hseq n
    simpa using htend'.neg

/-- If $h$ is continuous on $[a, c]$, differentiable on $(a, c)$ with $h'(x) \ge -1$ on $(a, c)$,
$x < h(x)$ on $[a, c)$, and $h(c) = c$, then for every $x_0 \in [a, c]$ the midpoint Krasnoselskii
iterates $T_{1/2}^n(x_0)$ form a monotone increasing sequence converging to $c$. -/
theorem tendsto_krasnoselskiiAvg_half_Icc_left {a c x₀ : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hc : ContinuousOn h (Icc a c)) (hd : DifferentiableOn ℝ h (Ioo a c))
    (hderiv : ∀ x ∈ Ioo a c, -1 ≤ deriv h x) (hgt : ∀ x ∈ Ico a c, x < h x) (hfc : h c = c)
    (hx₀ : x₀ ∈ Icc a c) :
    Monotone (fun n ↦ (krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] x₀) ∧
      Tendsto (fun n ↦ (krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] x₀) atTop (𝓝 c) :=
  tendsto_krasnoselskiiAvg_Icc_left_of_isLowerLipschitzOn zero_le_one hac hc
    (isLowerLipschitzOn_Icc_of_deriv_ge hc hd hderiv) hgt hfc (by norm_num) (by norm_num) hx₀

/-- Mirror of `tendsto_krasnoselskiiAvg_half_Icc_left` on $[c, b]$, deduced via $x \mapsto -h(-x)$:
if $h$ is continuous on $[c, b]$, differentiable on $(c, b)$ with $h'(x) \ge -1$ on $(c, b)$,
$h(x) < x$ on $(c, b]$, and $h(c) = c$, then for every $x_0 \in [c, b]$ the midpoint iterates
$T_{1/2}^n(x_0)$ form a monotone decreasing sequence converging to $c$. -/
theorem tendsto_krasnoselskiiAvg_half_Icc_right {c b x₀ : ℝ} {h : ℝ → ℝ} (hcb : c < b)
    (hc : ContinuousOn h (Icc c b)) (hd : DifferentiableOn ℝ h (Ioo c b))
    (hderiv : ∀ x ∈ Ioo c b, -1 ≤ deriv h x) (hlt : ∀ x ∈ Ioc c b, h x < x) (hfc : h c = c)
    (hx₀ : x₀ ∈ Icc c b) :
    Antitone (fun n ↦ (krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] x₀) ∧
      Tendsto (fun n ↦ (krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] x₀) atTop (𝓝 c) := by
  let h' : ℝ → ℝ := fun y ↦ -h (-y)
  have hneg_mem_Icc : ∀ y ∈ Icc (-b) (-c), -y ∈ Icc c b :=
    fun y hy ↦ ⟨le_neg.mp hy.2, neg_le.mp hy.1⟩
  have hneg_mem_Ioo : ∀ y ∈ Ioo (-b) (-c), -y ∈ Ioo c b :=
    fun y hy ↦ ⟨lt_neg.mp hy.2, neg_lt.mp hy.1⟩
  have hc' : ContinuousOn h' (Icc (-b) (-c)) :=
    (hc.comp continuous_neg.continuousOn hneg_mem_Icc).neg
  have hd' : DifferentiableOn ℝ h' (Ioo (-b) (-c)) := by
    intro y hy
    have hmy : -y ∈ Ioo c b := hneg_mem_Ioo y hy
    have hd_my : DifferentiableAt ℝ h (-y) :=
      (hd (-y) hmy).differentiableAt (Ioo_mem_nhds hmy.1 hmy.2)
    have hcomp : DifferentiableAt ℝ (fun z ↦ -h (-z)) y :=
      (hd_my.comp y differentiableAt_id.neg).neg
    exact hcomp.differentiableWithinAt
  have hderiv' : ∀ y ∈ Ioo (-b) (-c), -1 ≤ deriv h' y := by
    intro y hy
    have hmy : -y ∈ Ioo c b := hneg_mem_Ioo y hy
    have hd_my : DifferentiableAt ℝ h (-y) :=
      (hd (-y) hmy).differentiableAt (Ioo_mem_nhds hmy.1 hmy.2)
    have hchain : HasDerivAt h' (deriv h (-y)) y := by
      have hcomp := (hd_my.hasDerivAt.comp y (hasDerivAt_id' y).fun_neg).fun_neg
      simpa [h'] using hcomp
    rw [hchain.deriv]
    exact hderiv (-y) hmy
  have hgt' : ∀ y ∈ Ico (-b) (-c), y < h' y := by
    intro y hy
    have hmy : -y ∈ Ioc c b := ⟨lt_neg.mp hy.2, neg_le.mp hy.1⟩
    have := hlt (-y) hmy
    dsimp [h']
    linarith
  have hfc' : h' (-c) = -c := by simp [h', hfc]
  have hx₀' : -x₀ ∈ Icc (-b) (-c) := ⟨neg_le_neg hx₀.2, neg_le_neg hx₀.1⟩
  obtain ⟨hmono, htend⟩ := tendsto_krasnoselskiiAvg_half_Icc_left (neg_lt_neg hcb) hc' hd' hderiv'
    hgt' hfc' hx₀'
  have hseq : ∀ n, (krasnoselskiiAvg (1 / 2 : ℝ) h')^[n] (-x₀) =
      -((krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] x₀) :=
    iterate_krasnoselskiiAvg_neg_comp_neg (1 / 2 : ℝ) h x₀
  refine ⟨fun m n hmn ↦ ?_, ?_⟩
  · have hle := hmono hmn
    dsimp only at hle
    rw [hseq m, hseq n] at hle
    exact neg_le_neg_iff.mp hle
  · have htend' : Tendsto (fun n ↦ -((krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] x₀)) atTop (𝓝 (-c)) :=
      htend.congr fun n ↦ hseq n
    simpa using htend'.neg

end IntervalConvergence

section DichotomiesAndHillam

/-- Global dichotomy on $\mathbb{R}$ for Krasnoselskii iterations of continuous $L$-lower Lipschitz
maps ($L \ge 0$, $0 < t \le \frac{1}{1 + L}$): starting from any $e \in \mathbb{R}$, the iterate
sequence $x_n = T_t^n(e)$ is monotone or antitone, and either converges to a fixed point of $h$ or
diverges to $+\infty$ or $-\infty$. -/
theorem krasnoselskiiAvg_real_dichotomy_of_isLowerLipschitzOn {L t : ℝ} {h : ℝ → ℝ}
    (hL : 0 ≤ L) (hc : Continuous h) (hll : IsLowerLipschitzOn L univ h) (ht0 : 0 < t)
    (htL : t ≤ 1 / (1 + L)) (e : ℝ) :
    let x : ℕ → ℝ := fun n ↦ (krasnoselskiiAvg t h)^[n] e
    (Monotone x ∨ Antitone x) ∧
      ((∃ c, h c = c ∧ Tendsto x atTop (𝓝 c)) ∨
        Tendsto x atTop atTop ∨ Tendsto x atTop atBot) := by
  intro x
  set g := krasnoselskiiAvg t h
  have h1L : 0 < 1 + L := by linarith
  have ht_mul : t * (1 + L) ≤ 1 := (le_div_iff₀ h1L).mp htL
  have hg_mono : Monotone g :=
    monotoneOn_univ.mp (monotoneOn_krasnoselskiiAvg_of_isLowerLipschitzOn hll ht0.le ht_mul)
  have hg_cont : Continuous g := by
    have heq : g = fun u ↦ (1 - t) * u + t * h u := by
      ext u; simp [g, krasnoselskiiAvg_apply, smul_eq_mul]
    rw [heq]
    exact (continuous_const.mul continuous_id).add (continuous_const.mul hc)
  have hfixed_of_tendsto : ∀ c, Tendsto x atTop (𝓝 c) → h c = c := by
    intro c htend
    have htend_g : Tendsto (fun n ↦ g (x n)) atTop (𝓝 (g c)) := (hg_cont.tendsto c).comp htend
    have htend_s : Tendsto (fun n ↦ g (x n)) atTop (𝓝 c) := by
      simpa only [x, Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr htend
    have hgc : g c = c := tendsto_nhds_unique htend_g htend_s
    exact (isFixedPt_krasnoselskiiAvg_iff ht0.ne').mp hgc
  rcases le_total e (g e) with hge | hle
  · have hmono : Monotone x := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      induction n with
      | zero => exact hge
      | succ n ih =>
        rw [show x (n + 1) = g (x n) from Function.iterate_succ_apply' g n e,
          show x (n + 1 + 1) = g (x (n + 1)) from Function.iterate_succ_apply' g (n + 1) e]
        exact hg_mono ih
    refine ⟨Or.inl hmono, ?_⟩
    rcases tendsto_atTop_of_monotone hmono with htop | ⟨c, hc_lim⟩
    · exact Or.inr (Or.inl htop)
    · exact Or.inl ⟨c, hfixed_of_tendsto c hc_lim, hc_lim⟩
  · have hanti : Antitone x := by
      refine antitone_nat_of_succ_le fun n ↦ ?_
      induction n with
      | zero => exact hle
      | succ n ih =>
        rw [show x (n + 1) = g (x n) from Function.iterate_succ_apply' g n e,
          show x (n + 1 + 1) = g (x (n + 1)) from Function.iterate_succ_apply' g (n + 1) e]
        exact hg_mono ih
    refine ⟨Or.inr hanti, ?_⟩
    rcases tendsto_atTop_of_antitone hanti with hbot | ⟨c, hc_lim⟩
    · exact Or.inr (Or.inr hbot)
    · exact Or.inl ⟨c, hfixed_of_tendsto c hc_lim, hc_lim⟩

/-- Compact-interval dichotomy for Krasnoselskii iterations of continuous $L$-lower Lipschitz maps
on $[a, b]$ ($L \ge 0$, $0 < t \le \frac{1}{1 + L}$): any partial trajectory starting at
$e \in [a, b]$ with $x_{n+1} = T_t(x_n)$ whenever $x_n \in [a, b]$ either remains in $[a, b]$
forever and converges monotonically to a fixed point $c \in [a, b]$ of $h$, or exits $[a, b]$ at
some step $N + 1$ after a strictly monotone or strictly antitone prefix on $\{0, \dots, N + 1\}$. -/
theorem krasnoselskiiAvg_Icc_dichotomy_of_isLowerLipschitzOn {L a b t e : ℝ} {h : ℝ → ℝ}
    (hL : 0 ≤ L) (hc : ContinuousOn h (Icc a b))
    (hll : IsLowerLipschitzOn L (Icc a b) h) (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L))
    (he : e ∈ Icc a b) (x : ℕ → ℝ) (hx0 : x 0 = e)
    (hxstep : ∀ n, x n ∈ Icc a b → x (n + 1) = krasnoselskiiAvg t h (x n)) :
    ((∀ n, x n ∈ Icc a b) ∧ (Monotone x ∨ Antitone x) ∧
        ∃ c ∈ Icc a b, h c = c ∧ Tendsto x atTop (𝓝 c)) ∨
      (∃ N : ℕ, (∀ k ≤ N, x k ∈ Icc a b) ∧ x (N + 1) ∉ Icc a b ∧
        (StrictMonoOn x (Iic (N + 1)) ∨ StrictAntiOn x (Iic (N + 1)))) := by
  classical
  set g := krasnoselskiiAvg t h
  have h1L : 0 < 1 + L := by linarith
  have ht_mul : t * (1 + L) ≤ 1 := (le_div_iff₀ h1L).mp htL
  have hg_mono : MonotoneOn g (Icc a b) :=
    monotoneOn_krasnoselskiiAvg_of_isLowerLipschitzOn hll ht0.le ht_mul
  have hg_cont : ContinuousOn g (Icc a b) := by
    have heq : g = fun u ↦ (1 - t) * u + t * h u := by
      ext u; simp [g, krasnoselskiiAvg_apply, smul_eq_mul]
    rw [heq]
    exact ((continuous_const.mul continuous_id).continuousOn).add
      (continuousOn_const.mul hc)
  by_cases hall : ∀ n, x n ∈ Icc a b
  · refine Or.inl ⟨hall, ?_⟩
    have hx_eq : ∀ n, x (n + 1) = g (x n) := fun n ↦ hxstep n (hall n)
    have hfixed_of_tendsto : ∀ c ∈ Icc a b, Tendsto x atTop (𝓝 c) → h c = c := by
      intro c hc_mem htend
      have htend_g : Tendsto (fun n ↦ g (x n)) atTop (𝓝 (g c)) :=
        (hg_cont c hc_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
            (Eventually.of_forall hall))
      have htend_s : Tendsto (fun n ↦ g (x n)) atTop (𝓝 c) := by
        simpa only [← hx_eq] using (tendsto_add_atTop_iff_nat 1).mpr htend
      have hgc : g c = c := tendsto_nhds_unique htend_g htend_s
      exact (isFixedPt_krasnoselskiiAvg_iff ht0.ne').mp hgc
    rcases le_total (x 0) (x 1) with h01 | h10
    · have hmono : Monotone x := by
        refine monotone_nat_of_le_succ fun n ↦ ?_
        induction n with
        | zero => exact h01
        | succ n ih =>
          rw [hx_eq n, hx_eq (n + 1)]
          exact hg_mono (hall n) (hall (n + 1)) ih
      have hbdd : BddAbove (range x) := ⟨b, by rintro _ ⟨n, rfl⟩; exact (hall n).2⟩
      set c := ⨆ n, x n
      have htend : Tendsto x atTop (𝓝 c) := tendsto_atTop_ciSup hmono hbdd
      have hc_mem : c ∈ Icc a b := ⟨(hall 0).1.trans (le_ciSup hbdd 0), ciSup_le fun n ↦ (hall n).2⟩
      exact ⟨Or.inl hmono, c, hc_mem, hfixed_of_tendsto c hc_mem htend, htend⟩
    · have hanti : Antitone x := by
        refine antitone_nat_of_succ_le fun n ↦ ?_
        induction n with
        | zero => exact h10
        | succ n ih =>
          rw [hx_eq n, hx_eq (n + 1)]
          exact hg_mono (hall (n + 1)) (hall n) ih
      have hbdd : BddBelow (range x) := ⟨a, by rintro _ ⟨n, rfl⟩; exact (hall n).1⟩
      set c := ⨅ n, x n
      have htend : Tendsto x atTop (𝓝 c) := tendsto_atTop_ciInf hanti hbdd
      have hc_mem : c ∈ Icc a b := ⟨le_ciInf fun n ↦ (hall n).1, (ciInf_le hbdd 0).trans (hall 0).2⟩
      exact ⟨Or.inr hanti, c, hc_mem, hfixed_of_tendsto c hc_mem htend, htend⟩
  · push Not at hall
    let M : ℕ := Nat.find hall
    have hM_out : x M ∉ Icc a b := Nat.find_spec hall
    have hM_pos : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h0 | hpos
      · exact absurd (hx0 ▸ he) (h0 ▸ hM_out)
      · exact hpos
    obtain ⟨N, hMN⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
    have hleN : ∀ k ≤ N, x k ∈ Icc a b := fun k hk ↦ by
      have hkM : k < M := by omega
      exact by_contra fun hnot ↦ Nat.lt_le_asymm hkM (Nat.find_min' hall hnot)
    have hN1_out : x (N + 1) ∉ Icc a b := by
      change x N.succ ∉ Icc a b
      rw [← hMN]
      exact hM_out
    have hconst_tail : ∀ k ≤ N, x (k + 1) = x k → False := by
      intro k hk hkeq
      have hstay : ∀ m, k ≤ m → x m = x k := by
        intro m hkm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
        induction d with
        | zero => simp
        | succ d ih =>
          have hid : x (k + d) ∈ Icc a b := ih (by omega) ▸ hleN k hk
          rw [← add_assoc, hxstep (k + d) hid, ih (by omega), ← hxstep k (hleN k hk), hkeq]
      exact hN1_out (hstay (N + 1) (by omega) ▸ hleN k hk)
    refine Or.inr ⟨N, hleN, hN1_out, ?_⟩
    have h01_ne : x 0 ≠ x 1 := fun heq ↦ hconst_tail 0 (Nat.zero_le N) heq.symm
    rcases lt_or_gt_of_ne h01_ne with h01 | h10
    · refine Or.inl ?_
      have hstep_lt : ∀ k ≤ N, x k < x (k + 1) := by
        intro k hk
        induction k with
        | zero => exact h01
        | succ k ih =>
          have hkN : k ≤ N := by omega
          have hlt_k : x k < x (k + 1) := ih hkN
          have hle_next : x (k + 1) ≤ x (k + 2) := calc
            x (k + 1) = g (x k) := hxstep k (hleN k hkN)
            _ ≤ g (x (k + 1)) := hg_mono (hleN k hkN) (hleN (k + 1) hk) hlt_k.le
            _ = x (k + 2) := (hxstep (k + 1) (hleN (k + 1) hk)).symm
          rcases hle_next.eq_or_lt with heq | hlt
          · exact False.elim (hconst_tail (k + 1) hk heq.symm)
          · exact hlt
      have hmono_prefix : ∀ k ≤ N + 1, ∀ m < k, x m < x k := by
        intro k hk
        induction k with
        | zero => intro m hm; omega
        | succ k ih =>
          intro m hmk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with hlt | rfl
          · exact (ih (by omega) m hlt).trans (hstep_lt k (by omega))
          · exact hstep_lt m (by omega)
      intro i _ j hj hij
      exact hmono_prefix j hj i hij
    · refine Or.inr ?_
      have hstep_gt : ∀ k ≤ N, x (k + 1) < x k := by
        intro k hk
        induction k with
        | zero => exact h10
        | succ k ih =>
          have hkN : k ≤ N := by omega
          have hgt_k : x (k + 1) < x k := ih hkN
          have hle_next : x (k + 2) ≤ x (k + 1) := calc
            x (k + 2) = g (x (k + 1)) := hxstep (k + 1) (hleN (k + 1) hk)
            _ ≤ g (x k) := hg_mono (hleN (k + 1) hk) (hleN k hkN) hgt_k.le
            _ = x (k + 1) := (hxstep k (hleN k hkN)).symm
          rcases hle_next.eq_or_lt with heq | hlt
          · exact False.elim (hconst_tail (k + 1) hk heq)
          · exact hlt
      have hanti_prefix : ∀ k ≤ N + 1, ∀ m < k, x k < x m := by
        intro k hk
        induction k with
        | zero => intro m hm; omega
        | succ k ih =>
          intro m hmk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with hlt | rfl
          · exact (hstep_gt k (by omega)).trans (ih (by omega) m hlt)
          · exact hstep_gt m (by omega)
      intro i _ j hj hij
      exact hanti_prefix j hj i hij

/-- **Hillam's Theorem (lower-Lipschitz form)**: if $h : \mathbb{R} \to \mathbb{R}$ is continuous on
$[a, b]$, maps $[a, b]$ into $[a, b]$, and is $L$-lower Lipschitz on $[a, b]$ with $L \ge 0$, then
for any $0 < t \le \frac{1}{1 + L}$ and any $x_0 \in [a, b]$, the Krasnoselskii iterates
$T_t^n(x_0)$ converge monotonically to a fixed point $c \in [a, b]$ of $h$. -/
theorem hillam_tendsto_krasnoselskiiAvg_of_isLowerLipschitzOn {L a b t x₀ : ℝ} {h : ℝ → ℝ}
    (hL : 0 ≤ L) (hmaps : MapsTo h (Icc a b) (Icc a b)) (hc : ContinuousOn h (Icc a b))
    (hll : IsLowerLipschitzOn L (Icc a b) h) (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L))
    (hx₀ : x₀ ∈ Icc a b) :
    (Monotone (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀) ∨
        Antitone (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀)) ∧
      ∃ c ∈ Icc a b, h c = c ∧ Tendsto (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀) atTop (𝓝 c) := by
  have h1L : 0 < 1 + L := by linarith
  have ht1 : t ≤ 1 := htL.trans (div_le_one h1L |>.mpr (by linarith))
  have hmem : ∀ n, (krasnoselskiiAvg t h)^[n] x₀ ∈ Icc a b :=
    iterate_krasnoselskiiAvg_mem (convex_Icc a b) hmaps ⟨ht0.le, ht1⟩ hx₀
  have hstep : ∀ n, (krasnoselskiiAvg t h)^[n] x₀ ∈ Icc a b →
      (krasnoselskiiAvg t h)^[n + 1] x₀ =
        krasnoselskiiAvg t h ((krasnoselskiiAvg t h)^[n] x₀) :=
    fun n _ ↦ Function.iterate_succ_apply' _ n x₀
  rcases krasnoselskiiAvg_Icc_dichotomy_of_isLowerLipschitzOn hL hc hll ht0 htL hx₀
      (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀) rfl hstep with
    ⟨_, hmono_anti, c, hc_mem, hfc, htend⟩ | ⟨N, _, hN1, _⟩
  · exact ⟨hmono_anti, c, hc_mem, hfc, htend⟩
  · exact absurd (hmem (N + 1)) hN1

/-- **Hillam's Theorem (Lipschitz form)**: if $h : \mathbb{R} \to \mathbb{R}$ is $L$-Lipschitz on
$[a, b]$ and maps $[a, b]$ into $[a, b]$, then for any $0 < t \le \frac{1}{1 + L}$ and any
$x_0 \in [a, b]$, the Krasnoselskii iterates $T_t^n(x_0)$ converge monotonically to a fixed point
$c \in [a, b]$ of $h$. -/
theorem hillam_tendsto_krasnoselskiiAvg_of_lipschitzOnWith {L : ℝ≥0} {a b t x₀ : ℝ} {h : ℝ → ℝ}
    (hmaps : MapsTo h (Icc a b) (Icc a b)) (hlip : LipschitzOnWith L h (Icc a b)) (ht0 : 0 < t)
    (htL : t ≤ 1 / (1 + (L : ℝ))) (hx₀ : x₀ ∈ Icc a b) :
    (Monotone (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀) ∨
        Antitone (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀)) ∧
      ∃ c ∈ Icc a b, h c = c ∧ Tendsto (fun n ↦ (krasnoselskiiAvg t h)^[n] x₀) atTop (𝓝 c) :=
  hillam_tendsto_krasnoselskiiAvg_of_isLowerLipschitzOn L.coe_nonneg hmaps hlip.continuousOn
    hlip.isLowerLipschitzOn ht0 htL hx₀

end DichotomiesAndHillam

section EndpointDerivContinuity

/-- Auxiliary helper: on `[a, c]` with `a < c`,
`derivWithin h (Icc a c) a = derivWithin h (Ici a) a`. -/
private theorem derivWithin_Icc_left_eq_Ici {a c : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hd : DifferentiableWithinAt ℝ h (Icc a c) a) :
    derivWithin h (Icc a c) a = derivWithin h (Ici a) a := by
  have hmem : Icc a c ∈ 𝓝[Ici a] a := by
    rw [mem_nhdsWithin]
    exact ⟨Iio c, isOpen_Iio, hac, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (derivWithin_of_mem_nhdsWithin hmem (uniqueDiffWithinAt_Ici a) hd).symm

/-- Auxiliary helper: on `[a, c]` with `a < c`,
`derivWithin h (Icc a c) c = derivWithin h (Iic c) c`. -/
private theorem derivWithin_Icc_right_eq_Iic {a c : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hd : DifferentiableWithinAt ℝ h (Icc a c) c) :
    derivWithin h (Icc a c) c = derivWithin h (Iic c) c := by
  have hmem : Icc a c ∈ 𝓝[Iic c] c := by
    rw [mem_nhdsWithin]
    exact ⟨Ioi a, isOpen_Ioi, hac, fun x hx ↦ ⟨hx.1.le, hx.2⟩⟩
  exact (derivWithin_of_mem_nhdsWithin hmem (uniqueDiffWithinAt_Iic c) hd).symm

/-- Auxiliary helper: if `h` is differentiable on `[a, c]` (`a < c`) and `deriv h` is monotone on
`(a, c)`, then `derivWithin h (Icc a c) a ≤ deriv h x ≤ derivWithin h (Icc a c) c` for all
`x ∈ (a, c)`. -/
private theorem derivWithin_Icc_le_deriv_le_derivWithin_Icc {a c : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hd : DifferentiableOn ℝ h (Icc a c)) (hm : MonotoneOn (deriv h) (Ioo a c))
    {x : ℝ} (hx : x ∈ Ioo a c) :
    derivWithin h (Icc a c) a ≤ deriv h x ∧ deriv h x ≤ derivWithin h (Icc a c) c := by
  have hda : HasDerivWithinAt h (derivWithin h (Icc a c) a) (Icc a c) a :=
    (hd a (left_mem_Icc.mpr hac.le)).hasDerivWithinAt
  have hdc : HasDerivWithinAt h (derivWithin h (Icc a c) c) (Icc a c) c :=
    (hd c (right_mem_Icc.mpr hac.le)).hasDerivWithinAt
  have hslope_a : Tendsto (fun y ↦ (h y - h a) / (y - a)) (𝓝[Ioo a x] a)
      (𝓝 (derivWithin h (Icc a c) a)) := by
    have hsub : 𝓝[Ioo a x] a ≤ 𝓝[Icc a c \ {a}] a :=
      nhdsWithin_mono a (fun y hy ↦ ⟨⟨hy.1.le, (hy.2.trans hx.2).le⟩, hy.1.ne'⟩)
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hda).mono_left hsub
    exact hs.congr (fun y ↦ slope_def_field h a y)
  have hle_ax : ∀ᶠ y in 𝓝[Ioo a x] a, (h y - h a) / (y - a) ≤ deriv h x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hcy : ContinuousOn h (Icc a y) :=
      hd.continuousOn.mono (Icc_subset_Icc_right (hy.2.le.trans hx.2.le))
    have hdy : DifferentiableOn ℝ h (Ioo a y) :=
      hd.mono ((Ioo_subset_Ioo_right (hy.2.le.trans hx.2.le)).trans Ioo_subset_Icc_self)
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope h hy.1 hcy hdy
    rw [← hξ_eq]
    exact hm ⟨hξ.1, hξ.2.trans (hy.2.trans hx.2)⟩ hx (hξ.2.trans hy.2).le
  have hne_a : (𝓝[Ioo a x] a).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hx.1.ne]; exact left_mem_Icc.mpr hx.1.le)
  have h_left : derivWithin h (Icc a c) a ≤ deriv h x := le_of_tendsto hslope_a hle_ax
  have hslope_c : Tendsto (fun y ↦ (h y - h c) / (y - c)) (𝓝[Ioo x c] c)
      (𝓝 (derivWithin h (Icc a c) c)) := by
    have hsub : 𝓝[Ioo x c] c ≤ 𝓝[Icc a c \ {c}] c :=
      nhdsWithin_mono c (fun y hy ↦ ⟨⟨(hx.1.trans hy.1).le, hy.2.le⟩, hy.2.ne⟩)
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hdc).mono_left hsub
    exact hs.congr (fun y ↦ slope_def_field h c y)
  have hle_xc : ∀ᶠ y in 𝓝[Ioo x c] c, deriv h x ≤ (h y - h c) / (y - c) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hcy : ContinuousOn h (Icc y c) :=
      hd.continuousOn.mono (Icc_subset_Icc_left (hx.1.le.trans hy.1.le))
    have hdy : DifferentiableOn ℝ h (Ioo y c) :=
      hd.mono ((Ioo_subset_Ioo_left (hx.1.le.trans hy.1.le)).trans Ioo_subset_Icc_self)
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope h hy.2 hcy hdy
    have hsub_eq : (h y - h c) / (y - c) = (h c - h y) / (c - y) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr hy.2.ne) (sub_ne_zero.mpr hy.2.ne')]
      ring
    rw [hsub_eq, ← hξ_eq]
    exact hm hx ⟨hx.1.trans (hy.1.trans hξ.1), hξ.2⟩ (hy.1.le.trans hξ.1.le)
  have hne_c : (𝓝[Ioo x c] c).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hx.2.ne]; exact right_mem_Icc.mpr hx.2.le)
  have h_right : deriv h x ≤ derivWithin h (Icc a c) c := ge_of_tendsto hslope_c hle_xc
  exact ⟨h_left, h_right⟩

/-- If $h$ is differentiable on $[a, c]$ ($a < c$) and $h'$ is monotone increasing on $(a, c)$,
then the within-interval derivative `derivWithin h (Icc a c)` is continuous on all of $[a, c]$,
including at the endpoints $a$ and $c$. -/
theorem continuousOn_derivWithin_Icc_of_monotoneOn {a c : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hd : DifferentiableOn ℝ h (Icc a c)) (hm : MonotoneOn (deriv h) (Ioo a c)) :
    ContinuousOn (derivWithin h (Icc a c)) (Icc a c) := by
  have h_eq_Ioo : ∀ x ∈ Ioo a c, derivWithin h (Icc a c) x = deriv h x :=
    fun _ hx ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have h_mono_all : MonotoneOn (derivWithin h (Icc a c)) (Icc a c) := by
    intro y hy x hx hyx
    rcases hyx.eq_or_lt with rfl | hlt
    · exact le_rfl
    rcases hy.1.eq_or_lt with rfl | hay
    · rcases hx.2.eq_or_lt with hxc_eq | hxc
      · obtain ⟨m, hm_mem⟩ := nonempty_Ioo.mpr hlt
        obtain ⟨h1, h2⟩ := derivWithin_Icc_le_deriv_le_derivWithin_Icc (hxc_eq ▸ hlt)
          (hxc_eq ▸ hd) (hxc_eq ▸ hm) hm_mem
        simpa [hxc_eq] using h1.trans h2
      · rw [h_eq_Ioo x ⟨hlt, hxc⟩]
        exact (derivWithin_Icc_le_deriv_le_derivWithin_Icc hac hd hm ⟨hlt, hxc⟩).1
    · rcases hx.2.eq_or_lt with hxc_eq | hxc
      · rw [hxc_eq]
        rw [h_eq_Ioo y ⟨hay, hxc_eq ▸ hlt⟩]
        exact hxc_eq ▸ (derivWithin_Icc_le_deriv_le_derivWithin_Icc hac hd hm
          ⟨hay, hxc_eq ▸ hlt⟩).2
      · rw [h_eq_Ioo y ⟨hay, hlt.trans hxc⟩, h_eq_Ioo x ⟨hay.trans hlt, hxc⟩]
        exact hm ⟨hay, hlt.trans hxc⟩ ⟨hay.trans hlt, hxc⟩ hlt.le
  intro x₀ hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases hx₀.1.eq_or_lt with hx₀a | hax₀
  · rw [← hx₀a]
    have hda : HasDerivWithinAt h (derivWithin h (Icc a c) a) (Icc a c) a :=
      (hd a (left_mem_Icc.mpr hac.le)).hasDerivWithinAt
    have hslope : Tendsto (fun y ↦ (h y - h a) / (y - a)) (𝓝[Ioo a c] a)
        (𝓝 (derivWithin h (Icc a c) a)) := by
      have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hda).mono_left
        (nhdsWithin_mono a fun y hy ↦ ⟨Ioo_subset_Icc_self hy, hy.1.ne'⟩)
      exact hs.congr (fun y ↦ slope_def_field h a y)
    have hev : ∀ᶠ y in 𝓝[Ioo a c] a, (h y - h a) / (y - a) < derivWithin h (Icc a c) a + ε :=
      hslope.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_lt⟩ := hev
    set x₁ := a + min (δ / 2) ((c - a) / 2)
    have hx₁_mem : x₁ ∈ Ioo a c := by
      have hmin_pos : 0 < min (δ / 2) ((c - a) / 2) :=
        lt_min (half_pos hδ) (half_pos (sub_pos.mpr hac))
      exact ⟨lt_add_of_pos_right a hmin_pos,
        by linarith [min_le_right (δ / 2) ((c - a) / 2)]⟩
    have hx₁_dist : dist x₁ a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx₁_mem.1)]
      linarith [min_le_left (δ / 2) ((c - a) / 2)]
    have hslope_x₁ : (h x₁ - h a) / (x₁ - a) < derivWithin h (Icc a c) a + ε :=
      hδ_lt hx₁_dist hx₁_mem
    have hcy : ContinuousOn h (Icc a x₁) :=
      hd.continuousOn.mono (Icc_subset_Icc_right hx₁_mem.2.le)
    have hdy : DifferentiableOn ℝ h (Ioo a x₁) :=
      hd.mono ((Ioo_subset_Ioo_right hx₁_mem.2.le).trans Ioo_subset_Icc_self)
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope h hx₁_mem.1 hcy hdy
    have hξ_mem : ξ ∈ Icc a c := ⟨hξ.1.le, (hξ.2.trans hx₁_mem.2).le⟩
    have hξ_lt : derivWithin h (Icc a c) ξ < derivWithin h (Icc a c) a + ε := by
      rw [h_eq_Ioo ξ ⟨hξ.1, hξ.2.trans hx₁_mem.2⟩, hξ_eq]
      exact hslope_x₁
    refine ⟨ξ - a, sub_pos.mpr hξ.1, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hdist
    have h1 : derivWithin h (Icc a c) a ≤ derivWithin h (Icc a c) x :=
      h_mono_all (left_mem_Icc.mpr hac.le) hx hx.1
    have h2 : derivWithin h (Icc a c) x ≤ derivWithin h (Icc a c) ξ :=
      h_mono_all hx hξ_mem (by linarith)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rcases hx₀.2.eq_or_lt with hx₀c | hx₀c
    · rw [hx₀c]
      have hdc : HasDerivWithinAt h (derivWithin h (Icc a c) c) (Icc a c) c :=
        (hd c (right_mem_Icc.mpr hac.le)).hasDerivWithinAt
      have hslope : Tendsto (fun y ↦ (h y - h c) / (y - c)) (𝓝[Ioo a c] c)
          (𝓝 (derivWithin h (Icc a c) c)) := by
        have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hdc).mono_left
          (nhdsWithin_mono c fun y hy ↦ ⟨Ioo_subset_Icc_self hy, hy.2.ne⟩)
        exact hs.congr (fun y ↦ slope_def_field h c y)
      have hev : ∀ᶠ y in 𝓝[Ioo a c] c, derivWithin h (Icc a c) c - ε < (h y - h c) / (y - c) :=
        hslope.eventually (lt_mem_nhds (sub_lt_self _ hε))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_lt⟩ := hev
      set x₁ := c - min (δ / 2) ((c - a) / 2)
      have hx₁_mem : x₁ ∈ Ioo a c := by
        have hmin_pos : 0 < min (δ / 2) ((c - a) / 2) :=
          lt_min (half_pos hδ) (half_pos (sub_pos.mpr hac))
        exact ⟨by linarith [min_le_right (δ / 2) ((c - a) / 2)], sub_lt_self c hmin_pos⟩
      have hx₁_dist : dist x₁ c < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx₁_mem.2)]
        linarith [min_le_left (δ / 2) ((c - a) / 2)]
      have hslope_x₁ : derivWithin h (Icc a c) c - ε < (h x₁ - h c) / (x₁ - c) :=
        hδ_lt hx₁_dist hx₁_mem
      have hcy : ContinuousOn h (Icc x₁ c) :=
        hd.continuousOn.mono (Icc_subset_Icc_left hx₁_mem.1.le)
      have hdy : DifferentiableOn ℝ h (Ioo x₁ c) :=
        hd.mono ((Ioo_subset_Ioo_left hx₁_mem.1.le).trans Ioo_subset_Icc_self)
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope h hx₁_mem.2 hcy hdy
      have hξ_mem : ξ ∈ Icc a c := ⟨(hx₁_mem.1.trans hξ.1).le, hξ.2.le⟩
      have hsub_eq : (h x₁ - h c) / (x₁ - c) = (h c - h x₁) / (c - x₁) := by
        rw [div_eq_div_iff (sub_ne_zero.mpr hx₁_mem.2.ne) (sub_ne_zero.mpr hx₁_mem.2.ne')]
        ring
      have hξ_gt : derivWithin h (Icc a c) c - ε < derivWithin h (Icc a c) ξ := by
        rw [h_eq_Ioo ξ ⟨hx₁_mem.1.trans hξ.1, hξ.2⟩, hξ_eq, ← hsub_eq]
        exact hslope_x₁
      refine ⟨c - ξ, sub_pos.mpr hξ.2, fun x hx hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)] at hdist
      have h1 : derivWithin h (Icc a c) ξ ≤ derivWithin h (Icc a c) x :=
        h_mono_all hξ_mem hx (by linarith)
      have h2 : derivWithin h (Icc a c) x ≤ derivWithin h (Icc a c) c :=
        h_mono_all hx (right_mem_Icc.mpr hac.le) hx.2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · have hdx₀ : HasDerivAt h (deriv h x₀) x₀ :=
        ((hd x₀ hx₀).differentiableAt (Icc_mem_nhds hax₀ hx₀c)).hasDerivAt
      have hslope : Tendsto (fun y ↦ (h y - h x₀) / (y - x₀)) (𝓝[≠] x₀) (𝓝 (deriv h x₀)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdx₀).congr (fun y ↦ slope_def_field h x₀ y)
      have hev_r : ∀ᶠ y in 𝓝[Ioo x₀ c] x₀, (h y - h x₀) / (y - x₀) < deriv h x₀ + ε :=
        (hslope.mono_left (nhdsWithin_mono x₀ (s := Ioo x₀ c) (t := {x₀}ᶜ)
          (fun _ hy ↦ hy.1.ne'))).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
      have hev_l : ∀ᶠ y in 𝓝[Ioo a x₀] x₀, deriv h x₀ - ε < (h y - h x₀) / (y - x₀) :=
        (hslope.mono_left (nhdsWithin_mono x₀ (s := Ioo a x₀) (t := {x₀}ᶜ)
          (fun _ hy ↦ hy.2.ne))).eventually (lt_mem_nhds (sub_lt_self _ hε))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_r hev_l
      obtain ⟨δr, hδr, hδr_lt⟩ := hev_r
      obtain ⟨δl, hδl, hδl_lt⟩ := hev_l
      set xr := x₀ + min (δr / 2) ((c - x₀) / 2)
      set xl := x₀ - min (δl / 2) ((x₀ - a) / 2)
      have hxr_mem : xr ∈ Ioo x₀ c := by
        have hpos : 0 < min (δr / 2) ((c - x₀) / 2) :=
          lt_min (half_pos hδr) (half_pos (sub_pos.mpr hx₀c))
        exact ⟨lt_add_of_pos_right x₀ hpos, by linarith [min_le_right (δr / 2) ((c - x₀) / 2)]⟩
      have hxl_mem : xl ∈ Ioo a x₀ := by
        have hpos : 0 < min (δl / 2) ((x₀ - a) / 2) :=
          lt_min (half_pos hδl) (half_pos (sub_pos.mpr hax₀))
        exact ⟨by linarith [min_le_right (δl / 2) ((x₀ - a) / 2)], sub_lt_self x₀ hpos⟩
      have hxr_dist : dist xr x₀ < δr := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxr_mem.1)]
        linarith [min_le_left (δr / 2) ((c - x₀) / 2)]
      have hxl_dist : dist xl x₀ < δl := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxl_mem.2)]
        linarith [min_le_left (δl / 2) ((x₀ - a) / 2)]
      obtain ⟨ξr, hξr, hξr_eq⟩ := exists_deriv_eq_slope h hxr_mem.1
        (hd.continuousOn.mono (Icc_subset_Icc hax₀.le hxr_mem.2.le))
        (hd.mono ((Ioo_subset_Ioo hax₀.le hxr_mem.2.le).trans Ioo_subset_Icc_self))
      obtain ⟨ξl, hξl, hξl_eq⟩ := exists_deriv_eq_slope h hxl_mem.2
        (hd.continuousOn.mono (Icc_subset_Icc hxl_mem.1.le hx₀c.le))
        (hd.mono ((Ioo_subset_Ioo hxl_mem.1.le hx₀c.le).trans Ioo_subset_Icc_self))
      have hξr_mem : ξr ∈ Icc a c := ⟨(hax₀.trans hξr.1).le, (hξr.2.trans hxr_mem.2).le⟩
      have hξl_mem : ξl ∈ Icc a c := ⟨(hxl_mem.1.trans hξl.1).le, (hξl.2.trans hx₀c).le⟩
      have hξr_lt : derivWithin h (Icc a c) ξr < derivWithin h (Icc a c) x₀ + ε := by
        rw [h_eq_Ioo ξr ⟨hax₀.trans hξr.1, hξr.2.trans hxr_mem.2⟩,
          h_eq_Ioo x₀ ⟨hax₀, hx₀c⟩, hξr_eq]
        exact hδr_lt hxr_dist hxr_mem
      have hsub_l : (h xl - h x₀) / (xl - x₀) = (h x₀ - h xl) / (x₀ - xl) := by
        rw [div_eq_div_iff (sub_ne_zero.mpr hxl_mem.2.ne) (sub_ne_zero.mpr hxl_mem.2.ne')]
        ring
      have hξl_gt : derivWithin h (Icc a c) x₀ - ε < derivWithin h (Icc a c) ξl := by
        rw [h_eq_Ioo ξl ⟨hxl_mem.1.trans hξl.1, hξl.2.trans hx₀c⟩,
          h_eq_Ioo x₀ ⟨hax₀, hx₀c⟩, hξl_eq, ← hsub_l]
        exact hδl_lt hxl_dist hxl_mem
      refine ⟨min (ξr - x₀) (x₀ - ξl), lt_min (sub_pos.mpr hξr.1) (sub_pos.mpr hξl.2),
        fun x hx hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hx_gt : ξl ≤ x := by linarith [min_le_right (ξr - x₀) (x₀ - ξl)]
      have hx_lt : x ≤ ξr := by linarith [min_le_left (ξr - x₀) (x₀ - ξl)]
      have h1 : derivWithin h (Icc a c) ξl ≤ derivWithin h (Icc a c) x :=
        h_mono_all hξl_mem hx hx_gt
      have h2 : derivWithin h (Icc a c) x ≤ derivWithin h (Icc a c) ξr :=
        h_mono_all hx hξr_mem hx_lt
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩

/-- Mirror of `continuousOn_derivWithin_Icc_of_monotoneOn`: if $h$ is differentiable on $[a, c]$
($a < c$) and $h'$ is antitone on $(a, c)$, then `derivWithin h (Icc a c)` is continuous on
$[a, c]$. -/
theorem continuousOn_derivWithin_Icc_of_antitoneOn {a c : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hd : DifferentiableOn ℝ h (Icc a c)) (ha : AntitoneOn (deriv h) (Ioo a c)) :
    ContinuousOn (derivWithin h (Icc a c)) (Icc a c) := by
  have hneg_d : DifferentiableOn ℝ (-h) (Icc a c) := hd.neg
  have hneg_m : MonotoneOn (deriv (-h)) (Ioo a c) := by
    intro y hy x hx hyx
    have h1 := ha hy hx hyx
    change deriv (fun z ↦ -h z) y ≤ deriv (fun z ↦ -h z) x
    simpa [deriv.neg] using neg_le_neg h1
  have hcont_neg := continuousOn_derivWithin_Icc_of_monotoneOn hac hneg_d hneg_m
  have heq : EqOn (fun x ↦ -derivWithin (-h) (Icc a c) x) (derivWithin h (Icc a c)) (Icc a c) := by
    intro x hx
    have hdx := (hd x hx).hasDerivWithinAt
    have huniq := uniqueDiffOn_Icc hac x hx
    have hderiv_neg : derivWithin (-h) (Icc a c) x = -derivWithin h (Icc a c) x :=
      (hdx.neg.derivWithin huniq).trans (by rw [hdx.derivWithin huniq])
    linarith
  exact hcont_neg.neg.congr (fun x hx ↦ (heq hx).symm)

end EndpointDerivContinuity

section GlobalNewtonRaphson

/-- Positive-value reduction for `newton_tendsto_Icc_left`. -/
private theorem newton_tendsto_Icc_left_of_pos {a c : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hd : DifferentiableOn ℝ h (Icc a c)) (hd2 : DifferentiableOn ℝ (deriv h) (Ioo a c))
    (hc0 : h c = 0) (hpos : ∀ x ∈ Ico a c, 0 < h x)
    (h2 : ∀ x ∈ Ioo a c, 0 ≤ h x * deriv (deriv h) x)
    (h1 : ∀ x ∈ Ico a c, h x * derivWithin h (Icc a c) x < 0)
    (hd_ne : ∀ x ∈ Ioo a c, deriv h x ≠ 0) (hda : derivWithin h (Ici a) a ≠ 0)
    (hdc : derivWithin h (Iic c) c ≠ 0) (x : ℕ → ℝ) (hx0 : x 0 ∈ Icc a c)
    (hx : ∀ n, x n ∈ Icc a c → x (n + 1) = x n - h (x n) / derivWithin h (Icc a c) (x n)) :
    Tendsto x atTop (𝓝 c) := by
  set h' := derivWithin h (Icc a c)
  have hh'_neg_Ico : ∀ y ∈ Ico a c, h' y < 0 := by
    intro y hy
    by_contra hge
    push Not at hge
    have hmul : 0 ≤ h y * h' y := mul_nonneg (hpos y hy).le hge
    exact (h1 y hy).not_ge hmul
  have hderiv2_nonneg : ∀ y ∈ Ioo a c, 0 ≤ deriv (deriv h) y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    have hmul : h y * deriv (deriv h) y < 0 :=
      mul_neg_of_pos_of_neg (hpos y ⟨hy.1.le, hy.2⟩) hlt
    exact (h2 y hy).not_gt hmul
  have hderiv_mono : MonotoneOn (deriv h) (Ioo a c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a c) hd2.continuousOn ?_ ?_
    · rwa [interior_Ioo]
    · rwa [interior_Ioo]
  have hcont_h' : ContinuousOn h' (Icc a c) :=
    continuousOn_derivWithin_Icc_of_monotoneOn hac hd hderiv_mono
  have ha_ne : h' a ≠ 0 := by
    change derivWithin h (Icc a c) a ≠ 0
    rwa [derivWithin_Icc_left_eq_Ici hac (hd a (left_mem_Icc.mpr hac.le))]
  have hc_ne : h' c ≠ 0 := by
    change derivWithin h (Icc a c) c ≠ 0
    rwa [derivWithin_Icc_right_eq_Iic hac (hd c (right_mem_Icc.mpr hac.le))]
  have hh'_ne : ∀ y ∈ Icc a c, h' y ≠ 0 := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hay
    · exact ha_ne
    · rcases hy.2.eq_or_lt with rfl | hyc
      · exact hc_ne
      · change derivWithin h (Icc a c) y ≠ 0
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hay hyc)]
        exact hd_ne y ⟨hay, hyc⟩
  let N : ℝ → ℝ := fun y ↦ y - h y / h' y
  have hN_cont : ContinuousOn N (Icc a c) :=
    continuousOn_id.sub (hd.continuousOn.div hcont_h' hh'_ne)
  have hN_diff : DifferentiableOn ℝ N (Ioo a c) := by
    intro y hy
    have hdy : DifferentiableAt ℝ h y :=
      (hd y (Ioo_subset_Icc_self hy)).differentiableAt (Icc_mem_nhds hy.1 hy.2)
    have hd2y : DifferentiableAt ℝ (deriv h) y :=
      (hd2 y hy).differentiableAt (Ioo_mem_nhds hy.1 hy.2)
    have heq : N =ᶠ[𝓝 y] fun z ↦ z - h z / deriv h z := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      simp only [N, h', derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
    exact ((differentiableAt_id.sub (hdy.div hd2y (hd_ne y hy))).congr_of_eventuallyEq
      heq).differentiableWithinAt
  have hN_deriv_nonneg : ∀ y ∈ interior (Icc a c), 0 ≤ deriv N y := by
    intro y hy
    rw [interior_Icc] at hy
    have hdy : HasDerivAt h (deriv h y) y :=
      ((hd y (Ioo_subset_Icc_self hy)).differentiableAt (Icc_mem_nhds hy.1 hy.2)).hasDerivAt
    have hd2y : HasDerivAt (deriv h) (deriv (deriv h) y) y :=
      ((hd2 y hy).differentiableAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt
    have h'y_ne : deriv h y ≠ 0 := hd_ne y hy
    have heq : N =ᶠ[𝓝 y] fun z ↦ z - h z / deriv h z := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      simp only [N, h', derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
    have hdiv : HasDerivAt (fun z ↦ z - h z / deriv h z)
        (1 - (deriv h y * deriv h y - h y * deriv (deriv h) y) / deriv h y ^ 2) y :=
      (hasDerivAt_id y).sub (hdy.div hd2y h'y_ne)
    have hN_at : HasDerivAt N
        (1 - (deriv h y * deriv h y - h y * deriv (deriv h) y) / deriv h y ^ 2) y :=
      hdiv.congr_of_eventuallyEq heq
    rw [hN_at.deriv]
    have hsq : 0 < deriv h y ^ 2 := sq_pos_of_ne_zero h'y_ne
    have hsimp : 1 - (deriv h y * deriv h y - h y * deriv (deriv h) y) / deriv h y ^ 2 =
        (h y * deriv (deriv h) y) / deriv h y ^ 2 := by
      field_simp
      ring
    rw [hsimp]
    exact div_nonneg (h2 y hy) hsq.le
  have hN_mono : MonotoneOn N (Icc a c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a c) hN_cont (by rwa [interior_Icc]) hN_deriv_nonneg
  have hN_gt : ∀ y ∈ Ico a c, y < N y := by
    intro y hy
    have hy_pos : 0 < h y := hpos y hy
    have hy'_neg : h' y < 0 := hh'_neg_Ico y hy
    have hdiv_neg : h y / h' y < 0 := div_neg_of_pos_of_neg hy_pos hy'_neg
    dsimp [N]
    linarith
  have hN_c : N c = c := by simp [N, hc0]
  have hN_maps : ∀ y ∈ Icc a c, N y ∈ Icc a c := by
    intro y hy
    have hle_c : N y ≤ c := hN_c ▸ hN_mono hy (right_mem_Icc.mpr hac.le) hy.2
    rcases hy.2.eq_or_lt with hyc_eq | hyc
    · rw [hyc_eq, hN_c]
      exact right_mem_Icc.mpr hac.le
    · exact ⟨hy.1.trans (hN_gt y ⟨hy.1, hyc⟩).le, hle_c⟩
  have hx_mem : ∀ n, x n ∈ Icc a c := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hx n ih]
      exact hN_maps (x n) ih
  have hx_iter : ∀ n, x n = (krasnoselskiiAvg 1 N)^[n] (x 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hx n (hx_mem n), Function.iterate_succ_apply', krasnoselskiiAvg_one, ih,
        krasnoselskiiAvg_one]
  have htend := (tendsto_krasnoselskiiAvg_Icc_left_of_isLowerLipschitzOn le_rfl hac hN_cont
    hN_mono.isLowerLipschitzOn hN_gt hN_c zero_lt_one (by norm_num) hx0).2
  exact htend.congr fun n ↦ (hx_iter n).symm

/-- Internal version of `newton_tendsto_Icc_left` assuming the recurrence step only while
$x_n \in [a, c]$. -/
private theorem newton_tendsto_Icc_left_aux {a c : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hd : DifferentiableOn ℝ h (Icc a c)) (hd2 : DifferentiableOn ℝ (deriv h) (Ioo a c))
    (hc0 : h c = 0) (hne : ∀ x ∈ Ico a c, h x ≠ 0)
    (h2 : ∀ x ∈ Ioo a c, 0 ≤ h x * deriv (deriv h) x)
    (h1 : ∀ x ∈ Ico a c, h x * derivWithin h (Icc a c) x < 0)
    (hd_ne : ∀ x ∈ Ioo a c, deriv h x ≠ 0) (hda : derivWithin h (Ici a) a ≠ 0)
    (hdc : derivWithin h (Iic c) c ≠ 0) (x : ℕ → ℝ) (hx0 : x 0 ∈ Icc a c)
    (hx : ∀ n, x n ∈ Icc a c → x (n + 1) = x n - h (x n) / derivWithin h (Icc a c) (x n)) :
    Tendsto x atTop (𝓝 c) := by
  have ha_mem : a ∈ Ico a c := ⟨le_rfl, hac⟩
  rcases lt_or_gt_of_ne (hne a ha_mem) with ha_neg | ha_pos
  · have hneg_Ico : ∀ y ∈ Ico a c, h y < 0 := by
      intro y hy
      by_contra hge
      push Not at hge
      have hy_pos : 0 < h y := lt_of_le_of_ne hge (hne y hy).symm
      have hcy : ContinuousOn h (Icc a y) :=
        hd.continuousOn.mono (Icc_subset_Icc_right hy.2.le)
      obtain ⟨z, hz, hzc⟩ := intermediate_value_Icc hy.1 hcy ⟨ha_neg.le, hy_pos.le⟩
      exact hne z ⟨hz.1, hz.2.trans_lt hy.2⟩ hzc
    have hd_neg : DifferentiableOn ℝ (-h) (Icc a c) := hd.neg
    have hderiv_neg : deriv (-h) = fun z ↦ -deriv h z := by ext z; exact deriv.neg
    have hd2_neg : DifferentiableOn ℝ (deriv (-h)) (Ioo a c) := by
      rw [hderiv_neg]
      exact hd2.neg
    have hc0_neg : (-h) c = 0 := neg_eq_zero.mpr hc0
    have hpos_neg : ∀ y ∈ Ico a c, 0 < (-h) y := fun y hy ↦ neg_pos.mpr (hneg_Ico y hy)
    have h2_neg : ∀ y ∈ Ioo a c, 0 ≤ (-h) y * deriv (deriv (-h)) y := by
      intro y hy
      have hderiv2_neg : deriv (deriv (-h)) y = -deriv (deriv h) y := by
        rw [hderiv_neg]
        exact deriv.neg
      simpa [hderiv2_neg] using h2 y hy
    have hderivWithin_neg : ∀ y ∈ Icc a c,
        derivWithin (-h) (Icc a c) y = -derivWithin h (Icc a c) y := by
      intro y hy
      have hdy := (hd y hy).hasDerivWithinAt
      have huniq := uniqueDiffOn_Icc hac y hy
      exact (hdy.neg.derivWithin huniq).trans (by rw [hdy.derivWithin huniq])
    have h1_neg : ∀ y ∈ Ico a c, (-h) y * derivWithin (-h) (Icc a c) y < 0 := by
      intro y hy
      rw [Pi.neg_apply, hderivWithin_neg y (Ico_subset_Icc_self hy), neg_mul_neg]
      exact h1 y hy
    have hd_ne_neg : ∀ y ∈ Ioo a c, deriv (-h) y ≠ 0 := by
      intro y hy
      rw [hderiv_neg]
      exact neg_ne_zero.mpr (hd_ne y hy)
    have hda_neg : derivWithin (-h) (Ici a) a ≠ 0 := by
      have hda_diff : DifferentiableWithinAt ℝ h (Ici a) a :=
        (hd a (left_mem_Icc.mpr hac.le)).mono_of_mem_nhdsWithin
          (nhdsWithin_Icc_eq_nhdsGE hac ▸ self_mem_nhdsWithin)
      have hdw : derivWithin (-h) (Ici a) a = -derivWithin h (Ici a) a :=
        (hda_diff.hasDerivWithinAt.neg.derivWithin (uniqueDiffWithinAt_Ici a)).trans
          (by rw [hda_diff.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici a)])
      rw [hdw]
      exact neg_ne_zero.mpr hda
    have hdc_neg : derivWithin (-h) (Iic c) c ≠ 0 := by
      have hdc_diff : DifferentiableWithinAt ℝ h (Iic c) c :=
        (hd c (right_mem_Icc.mpr hac.le)).mono_of_mem_nhdsWithin
          (nhdsWithin_Icc_eq_nhdsLE hac ▸ self_mem_nhdsWithin)
      have hdw : derivWithin (-h) (Iic c) c = -derivWithin h (Iic c) c :=
        (hdc_diff.hasDerivWithinAt.neg.derivWithin (uniqueDiffWithinAt_Iic c)).trans
          (by rw [hdc_diff.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic c)])
      rw [hdw]
      exact neg_ne_zero.mpr hdc
    refine newton_tendsto_Icc_left_of_pos hac hd_neg hd2_neg hc0_neg hpos_neg h2_neg h1_neg
      hd_ne_neg hda_neg hdc_neg x hx0 fun n hn ↦ ?_
    rw [hx n hn, Pi.neg_apply, hderivWithin_neg (x n) hn, neg_div_neg_eq]
  · have hpos_Ico : ∀ y ∈ Ico a c, 0 < h y := by
      intro y hy
      by_contra hle
      push Not at hle
      have hy_neg : h y < 0 := lt_of_le_of_ne hle (hne y hy)
      have hcy : ContinuousOn h (Icc a y) :=
        hd.continuousOn.mono (Icc_subset_Icc_right hy.2.le)
      obtain ⟨z, hz, hzc⟩ := intermediate_value_Icc' hy.1 hcy ⟨hy_neg.le, ha_pos.le⟩
      exact hne z ⟨hz.1, hz.2.trans_lt hy.2⟩ hzc
    exact newton_tendsto_Icc_left_of_pos hac hd hd2 hc0 hpos_Ico h2 h1 hd_ne hda hdc x hx0 hx

/-- Global convergence of Newton--Raphson iteration on a left interval $[a, c]$ to a root
$c$ of $h$: if $h$ is differentiable on $[a, c]$ with $h''$ existing on $(a, c)$, $h(c) = 0$,
$h \neq 0$ on $[a, c)$, $h(x) h''(x) \ge 0$ on $(a, c)$, $h(x) h'(x) < 0$ on $[a, c)$, and
nonvanishing one-sided derivatives at $a$ and $c$, then Newton's iteration starting at any
$x_0 \in [a, c]$ converges to $c$. -/
theorem newton_tendsto_Icc_left {a c : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hd : DifferentiableOn ℝ h (Icc a c)) (hd2 : DifferentiableOn ℝ (deriv h) (Ioo a c))
    (hc0 : h c = 0) (hne : ∀ x ∈ Ico a c, h x ≠ 0)
    (h2 : ∀ x ∈ Ioo a c, 0 ≤ h x * deriv (deriv h) x)
    (h1 : ∀ x ∈ Ico a c, h x * derivWithin h (Icc a c) x < 0)
    (hd_ne : ∀ x ∈ Ioo a c, deriv h x ≠ 0) (hda : derivWithin h (Ici a) a ≠ 0)
    (hdc : derivWithin h (Iic c) c ≠ 0) (x : ℕ → ℝ) (hx0 : x 0 ∈ Icc a c)
    (hx : ∀ n, x (n + 1) = x n - h (x n) / derivWithin h (Icc a c) (x n)) :
    Tendsto x atTop (𝓝 c) :=
  newton_tendsto_Icc_left_aux hac hd hd2 hc0 hne h2 h1 hd_ne hda hdc x hx0 fun n _ ↦ hx n

/-- Global convergence of Newton--Raphson iteration on a right interval $[c, b]$ to a root
$c$ of $h$, deduced from `newton_tendsto_Icc_left` via $y \mapsto h(-y)$. -/
theorem newton_tendsto_Icc_right {c b : ℝ} {h : ℝ → ℝ} (hcb : c < b)
    (hd : DifferentiableOn ℝ h (Icc c b)) (hd2 : DifferentiableOn ℝ (deriv h) (Ioo c b))
    (hc0 : h c = 0) (hne : ∀ x ∈ Ioc c b, h x ≠ 0)
    (h2 : ∀ x ∈ Ioo c b, 0 ≤ h x * deriv (deriv h) x)
    (h1 : ∀ x ∈ Ioc c b, 0 < h x * derivWithin h (Icc c b) x)
    (hd_ne : ∀ x ∈ Ioo c b, deriv h x ≠ 0) (hdc : derivWithin h (Ici c) c ≠ 0)
    (hdb : derivWithin h (Iic b) b ≠ 0) (x : ℕ → ℝ) (hx0 : x 0 ∈ Icc c b)
    (hx : ∀ n, x (n + 1) = x n - h (x n) / derivWithin h (Icc c b) (x n)) :
    Tendsto x atTop (𝓝 c) := by
  let g : ℝ → ℝ := fun y ↦ h (-y)
  have hneg_mem_Icc : ∀ y ∈ Icc (-b) (-c), -y ∈ Icc c b :=
    fun y hy ↦ ⟨le_neg.mp hy.2, neg_le.mp hy.1⟩
  have hneg_mem_Ioo : ∀ y ∈ Ioo (-b) (-c), -y ∈ Ioo c b :=
    fun y hy ↦ ⟨lt_neg.mp hy.2, neg_lt.mp hy.1⟩
  have hd_g : DifferentiableOn ℝ g (Icc (-b) (-c)) := by
    intro y hy
    exact (hd (-y) (hneg_mem_Icc y hy)).comp y differentiableAt_id.neg.differentiableWithinAt
      hneg_mem_Icc
  have hderiv_g_Ioo : ∀ y ∈ Ioo (-b) (-c), deriv g y = -deriv h (-y) := by
    intro y hy
    have hmy := hneg_mem_Ioo y hy
    have hdy : HasDerivAt h (deriv h (-y)) (-y) :=
      ((hd (-y) (Ioo_subset_Icc_self hmy)).differentiableAt
        (Icc_mem_nhds hmy.1 hmy.2)).hasDerivAt
    have hcomp := (hdy.comp y (hasDerivAt_id' y).fun_neg).congr_deriv (mul_neg_one _)
    exact hcomp.deriv
  have hd2_g : DifferentiableOn ℝ (deriv g) (Ioo (-b) (-c)) := by
    intro y hy
    have hmy := hneg_mem_Ioo y hy
    have hd2y : DifferentiableAt ℝ (deriv h) (-y) :=
      (hd2 (-y) hmy).differentiableAt (Ioo_mem_nhds hmy.1 hmy.2)
    have hcomp : DifferentiableAt ℝ (fun z ↦ -deriv h (-z)) y :=
      (hd2y.comp y differentiableAt_id.neg).neg
    have heq : (fun z ↦ -deriv h (-z)) =ᶠ[𝓝 y] deriv g := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact (hderiv_g_Ioo z hz).symm
    exact (hcomp.congr_of_eventuallyEq heq.symm).differentiableWithinAt
  have hc0_g : g (-c) = 0 := by simp [g, hc0]
  have hne_g : ∀ y ∈ Ico (-b) (-c), g y ≠ 0 :=
    fun y hy ↦ hne (-y) ⟨lt_neg.mp hy.2, neg_le.mp hy.1⟩
  have h2_g : ∀ y ∈ Ioo (-b) (-c), 0 ≤ g y * deriv (deriv g) y := by
    intro y hy
    have hmy := hneg_mem_Ioo y hy
    have hd2y : HasDerivAt (deriv h) (deriv (deriv h) (-y)) (-y) :=
      ((hd2 (-y) hmy).differentiableAt (Ioo_mem_nhds hmy.1 hmy.2)).hasDerivAt
    have hcomp : HasDerivAt (fun z ↦ -deriv h (-z)) (deriv (deriv h) (-y)) y := by
      have hc := (hd2y.comp y (hasDerivAt_id' y).fun_neg).fun_neg
      simpa using hc
    have heq : deriv g =ᶠ[𝓝 y] fun z ↦ -deriv h (-z) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact hderiv_g_Ioo z hz
    have hdg2 : deriv (deriv g) y = deriv (deriv h) (-y) :=
      (hcomp.congr_of_eventuallyEq heq).deriv
    rw [hdg2]
    exact h2 (-y) hmy
  have hderivWithin_g : ∀ y ∈ Icc (-b) (-c),
      derivWithin g (Icc (-b) (-c)) y = -derivWithin h (Icc c b) (-y) := by
    intro y hy
    have hmy := hneg_mem_Icc y hy
    have hdy : HasDerivWithinAt h (derivWithin h (Icc c b) (-y)) (Icc c b) (-y) :=
      (hd (-y) hmy).hasDerivWithinAt
    have hcomp : HasDerivWithinAt g (-derivWithin h (Icc c b) (-y)) (Icc (-b) (-c)) y := by
      have hc := hdy.comp y (hasDerivAt_id' y).fun_neg.hasDerivWithinAt hneg_mem_Icc
      exact hc.congr_deriv (mul_neg_one _)
    exact hcomp.derivWithin (uniqueDiffOn_Icc (neg_lt_neg hcb) y hy)
  have h1_g : ∀ y ∈ Ico (-b) (-c), g y * derivWithin g (Icc (-b) (-c)) y < 0 := by
    intro y hy
    rw [hderivWithin_g y (Ico_subset_Icc_self hy)]
    have hmy : -y ∈ Ioc c b := ⟨lt_neg.mp hy.2, neg_le.mp hy.1⟩
    dsimp [g]
    rw [mul_neg, neg_lt_zero]
    exact h1 (-y) hmy
  have hd_ne_g : ∀ y ∈ Ioo (-b) (-c), deriv g y ≠ 0 := by
    intro y hy
    rw [hderiv_g_Ioo y hy]
    exact neg_ne_zero.mpr (hd_ne (-y) (hneg_mem_Ioo y hy))
  have hda_g : derivWithin g (Ici (-b)) (-b) ≠ 0 := by
    have hb_diff : DifferentiableWithinAt ℝ h (Iic b) b :=
      (hd b (right_mem_Icc.mpr hcb.le)).mono_of_mem_nhdsWithin
        (nhdsWithin_Icc_eq_nhdsLE hcb ▸ self_mem_nhdsWithin)
    have hcomp : HasDerivWithinAt g (-derivWithin h (Iic b) b) (Ici (-b)) (-b) := by
      have hmaps : ∀ z ∈ Ici (-b), -z ∈ Iic b := fun z (hz : -b ≤ z) ↦ (neg_le.mp hz : -z ≤ b)
      have hb_at : HasDerivWithinAt h (derivWithin h (Iic b) b) (Iic b) (- -b) := by
        simpa using hb_diff.hasDerivWithinAt
      have hc := hb_at.comp (-b) (hasDerivAt_id' (-b)).fun_neg.hasDerivWithinAt hmaps
      exact hc.congr_deriv (mul_neg_one _)
    rw [hcomp.derivWithin (uniqueDiffWithinAt_Ici (-b))]
    exact neg_ne_zero.mpr hdb
  have hdc_g : derivWithin g (Iic (-c)) (-c) ≠ 0 := by
    have hc_diff : DifferentiableWithinAt ℝ h (Ici c) c :=
      (hd c (left_mem_Icc.mpr hcb.le)).mono_of_mem_nhdsWithin
        (nhdsWithin_Icc_eq_nhdsGE hcb ▸ self_mem_nhdsWithin)
    have hcomp : HasDerivWithinAt g (-derivWithin h (Ici c) c) (Iic (-c)) (-c) := by
      have hmaps : ∀ z ∈ Iic (-c), -z ∈ Ici c := fun z (hz : z ≤ -c) ↦ (le_neg.mp hz : c ≤ -z)
      have hc_at : HasDerivWithinAt h (derivWithin h (Ici c) c) (Ici c) (- -c) := by
        simpa using hc_diff.hasDerivWithinAt
      have hc := hc_at.comp (-c) (hasDerivAt_id' (-c)).fun_neg.hasDerivWithinAt hmaps
      exact hc.congr_deriv (mul_neg_one _)
    rw [hcomp.derivWithin (uniqueDiffWithinAt_Iic (-c))]
    exact neg_ne_zero.mpr hdc
  let y : ℕ → ℝ := fun n ↦ -x n
  have hy0 : y 0 ∈ Icc (-b) (-c) := ⟨neg_le_neg hx0.2, neg_le_neg hx0.1⟩
  have hy_step : ∀ n, y n ∈ Icc (-b) (-c) →
      y (n + 1) = y n - g (y n) / derivWithin g (Icc (-b) (-c)) (y n) := by
    intro n hn
    dsimp [y]
    rw [hx n, hderivWithin_g (-x n) hn]
    simp only [g, neg_neg, div_neg, sub_neg_eq_add]
    ring
  have htend_y := newton_tendsto_Icc_left_aux (neg_lt_neg hcb) hd_g hd2_g hc0_g hne_g h2_g h1_g
    hd_ne_g hda_g hdc_g y hy0 hy_step
  simpa [y] using htend_y.neg

end GlobalNewtonRaphson

section Witnesses

/-- Concrete Hillam witness on `[0, 1]`: $h(x) = 1 - x^2$ maps $[0, 1]$ into $[0, 1]$ and is
$2$-Lipschitz (not a contraction, as Picard iterates from $0$ oscillate $0 \mapsto 1 \mapsto 0$),
yet its Krasnoselskii iteration with $t = 1/3$ from $0$ converges monotonically to a fixed point
$c \in [0, 1]$. -/
theorem hillam_witness_Icc :
    let h : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    MapsTo h (Icc 0 1) (Icc 0 1) ∧ LipschitzOnWith 2 h (Icc 0 1) ∧ h (h 0) = 0 ∧
      (Monotone (fun n ↦ (krasnoselskiiAvg (1 / 3 : ℝ) h)^[n] 0) ∨
        Antitone (fun n ↦ (krasnoselskiiAvg (1 / 3 : ℝ) h)^[n] 0)) ∧
      ∃ c ∈ Icc 0 1, h c = c ∧
        Tendsto (fun n ↦ (krasnoselskiiAvg (1 / 3 : ℝ) h)^[n] 0) atTop (𝓝 c) := by
  intro h
  have hmaps : MapsTo h (Icc 0 1) (Icc 0 1) := by
    intro x hx
    have hsq0 : 0 ≤ x ^ 2 := sq_nonneg x
    have hsq1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    exact ⟨by linarith, by linarith⟩
  have hlip : LipschitzOnWith 2 h (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    have hfac : h x - h y = -(x + y) * (x - y) := by dsimp [h]; ring
    have habs : |-(x + y)| ≤ (2 : ℝ) := by
      rw [abs_neg, abs_of_nonneg (by linarith [hx.1, hy.1])]
      linarith [hx.2, hy.2]
    rw [hfac, abs_mul]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hosc : h (h 0) = 0 := by norm_num [h]
  obtain ⟨hmono, c, hc_mem, hfc, htend⟩ :=
    hillam_tendsto_krasnoselskiiAvg_of_lipschitzOnWith (t := 1 / 3) hmaps hlip (by norm_num)
      (by norm_num) ⟨le_rfl, zero_le_one⟩
  exact ⟨hmaps, hlip, hosc, hmono, c, hc_mem, hfc, htend⟩

/-- Concrete global Newton--Raphson witness on $[-1, 0]$: for $h(x) = x - x^2$, Newton's method
starting at $x_0 = -1$ converges to $0$. -/
theorem newton_witness_Icc_left :
    let h : ℝ → ℝ := fun x ↦ x - x ^ 2
    let x : ℕ → ℝ := Nat.rec (-1) fun _ u ↦ u - h u / derivWithin h (Icc (-1) 0) u
    Tendsto x atTop (𝓝 0) := by
  intro h x
  have hd : DifferentiableOn ℝ h (Icc (-1) 0) :=
    (differentiable_id.sub (differentiable_pow 2)).differentiableOn
  have hderiv_eq : ∀ u, deriv h u = 1 - 2 * u := by
    intro u
    have hdu : HasDerivAt h (1 - 2 * u) u :=
      (hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 2 u).congr_deriv (by norm_num))
    exact hdu.deriv
  have hd2 : DifferentiableOn ℝ (deriv h) (Ioo (-1) 0) := by
    have heq : deriv h = fun u ↦ 1 - 2 * u := funext hderiv_eq
    rw [heq]
    exact ((differentiable_const 1).sub
      ((differentiable_const 2).mul differentiable_id)).differentiableOn
  have hderiv2_eq : ∀ u, deriv (deriv h) u = -2 := by
    intro u
    have heq : deriv h = fun z ↦ 1 - 2 * z := funext hderiv_eq
    rw [heq]
    have hdu : HasDerivAt (fun z : ℝ ↦ 1 - 2 * z) (-2) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).const_mul 2)
    exact hdu.deriv
  have hdw_eq : ∀ u ∈ Icc (-1 : ℝ) 0, derivWithin h (Icc (-1) 0) u = 1 - 2 * u := by
    intro u hu
    have hdu : HasDerivAt h (1 - 2 * u) u :=
      (hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 2 u).congr_deriv (by norm_num))
    exact hdu.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) u hu)
  have hx0_mem : x 0 ∈ Icc (-1 : ℝ) 0 := by dsimp [x]; norm_num
  refine newton_tendsto_Icc_left (a := -1) (c := 0) (by norm_num) hd hd2 (by norm_num [h])
    ?_ ?_ ?_ ?_ ?_ ?_ x hx0_mem (fun n ↦ rfl)
  · intro u hu
    have hmul : h u < 0 := by dsimp [h]; nlinarith [hu.1, hu.2]
    exact hmul.ne
  · intro u hu
    rw [hderiv2_eq u]
    dsimp [h]
    nlinarith [hu.1, hu.2]
  · intro u hu
    rw [hdw_eq u (Ico_subset_Icc_self hu)]
    dsimp [h]
    nlinarith [hu.1, hu.2]
  · intro u hu
    rw [hderiv_eq u]
    linarith [hu.2]
  · have hda := (hasDerivAt_id' (-1 : ℝ)).fun_sub (hasDerivAt_pow 2 (-1 : ℝ))
    norm_num at hda
    rw [hda.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (-1))]
    norm_num
  · have hdc := (hasDerivAt_id' (0 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))
    norm_num at hdc
    rw [hdc.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]
    norm_num

/-- Sharpness witness for continuity in Hillam's theorem: the discontinuous monotone self-map
$h(x) = \frac{1}{4} + \frac{x}{2}$ for $x < \frac{1}{2}$ and $h(x) = 1$ for $x \ge \frac{1}{2}$
maps $[0, 1]$ into $[0, 1]$ and is $0$-lower Lipschitz on $[0, 1]$, yet its Krasnoselskii
iterates with $t = \frac{1}{2}$ from $x_0 = 0$ converge to $\frac{1}{2}$, which is not a fixed
point of $h$. -/
theorem not_tendsto_fixedPt_of_not_continuousOn :
    let h : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 1 / 4 + x / 2 else 1
    MapsTo h (Icc 0 1) (Icc 0 1) ∧ IsLowerLipschitzOn 0 (Icc 0 1) h ∧
      ¬ ∃ c, h c = c ∧ Tendsto (fun n ↦ (krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] 0) atTop (𝓝 c) := by
  intro h
  have hmaps : MapsTo h (Icc 0 1) (Icc 0 1) := by
    intro x hx
    dsimp [h]
    split_ifs with hlt
    · exact ⟨by linarith [hx.1], by linarith [hlt]⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hmono : MonotoneOn h (Icc 0 1) := by
    intro y hy x hx hyx
    dsimp [h]
    split_ifs with hy1 hx1 hx2
    · linarith
    · linarith
    · exact absurd (hyx.trans_lt hx2) hy1
    · exact le_rfl
  have hll : IsLowerLipschitzOn 0 (Icc 0 1) h := hmono.isLowerLipschitzOn
  have hiter : ∀ n, (krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] 0 = 1 / 2 - (1 / 2) * (3 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, krasnoselskiiAvg_apply, smul_eq_mul]
      have hpos : (0 : ℝ) < (3 / 4 : ℝ) ^ n := by positivity
      have hlt : 1 / 2 - (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n < 1 / 2 := by linarith
      dsimp [h]
      split_ifs
      · ring
  have htend_half : Tendsto (fun n ↦ (krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] 0) atTop (𝓝 (1 / 2)) := by
    have hpow : Tendsto (fun n ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim : Tendsto (fun n ↦ 1 / 2 - (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n) atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow))
    exact hlim.congr fun n ↦ (hiter n).symm
  refine ⟨hmaps, hll, ?_⟩
  rintro ⟨c, hfc, htend_c⟩
  have hceq : c = 1 / 2 := tendsto_nhds_unique htend_c htend_half
  rw [hceq] at hfc
  norm_num [h] at hfc

end Witnesses

