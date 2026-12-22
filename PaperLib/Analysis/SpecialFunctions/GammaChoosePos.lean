module

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import PaperLib.Analysis.SpecialFunctions.Polygamma

/-!
# Truncated Nonnegative Gamma-Binomial Coefficient

This module defines the truncated nonnegative Gamma-binomial extension `Real.gammaChoosePos` and
establishes its integer agreement, Pascal recurrences, joint continuity on $\mathbb{R} \times
(0, \infty)$, strict monotonicity on $[b - 1, \infty)$, and convexity on $\mathbb{R}$ for $b \ge 1$.

For real parameters $a, b \in \mathbb{R}$, `Real.gammaChoosePos a b` sets
$$\binom{a}{b}_{\Gamma, +} := \begin{cases} 0 & \text{if } b < 0 \text{ or } a \le b - 1, \\
\binom{a}{b}_{\Gamma} & \text{otherwise.} \end{cases}$$
We prove that for $b > 0$, $a \mapsto \binom{a}{b}_{\Gamma, +}$ is continuous on $\mathbb{R}$ and
strictly increasing on $[b - 1, \infty)$ (while for $b = 0$ it is monotone on $\mathbb{R}$ with a
unit jump at $a = -1$), and for $b \ge 1$ it is convex on $\mathbb{R}$ via the integral-Tonelli
digamma--trigamma inequality $(\psi(u + s) - \psi(u))^2 \ge \psi^{(1)}(u) - \psi^{(1)}(u + s)$ for
$u > 0$ and $s \ge 1$.

## Main declarations

* `Real.gammaChoosePos`, `Real.gammaChoosePos_def`, `Real.gammaChoosePos_natCast`,
  `Real.gammaChoosePos_of_neg`, `Real.gammaChoosePos_of_le`, `Real.gammaChoosePos_eq_gammaChoose`,
  `Real.gammaChoosePos_pos`, `Real.gammaChoosePos_nonneg`, `Real.gammaChoosePos_zero_right`,
  `Real.gammaChoosePos_one_right`, `Real.gammaChoosePos_self`, `Real.gammaChoosePos_add_one_right`,
  `Real.gammaChoosePos_add_one_add_one`, `Real.gammaChoosePos_add_one_eq_add`,
  `Real.gammaChoosePos_add_one_eq_add_of_le`, `Real.gammaChoosePos_sub_one_eq_add_of_le`,
  `Real.gammaChoosePos_eq_add_sub_one`.
* `Real.continuousOn_gammaChoosePos_prod`, `Real.continuous_gammaChoosePos`,
  `Real.continuousOn_gammaChoosePos_Ioi`, `Real.strictMonoOn_gammaChoosePos`,
  `Real.monotone_gammaChoosePos`, `Real.sq_digamma_sub_digamma_ge_polygamma_sub`,
  `Real.convexOn_gammaChoosePos`.
* Sharpness witnesses: `Real.gammaChoosePos_neg_one_zero`,
  `Real.not_continuousAt_gammaChoosePos_zero`, `Real.not_convexOn_gammaChoosePos_one_half`.

## References

* Ciyuan Zhang, Su Wang, Vaneet Aggarwal, Borja Peleato, *Coded Caching with Heterogeneous User
  Profiles*, arXiv:2201.10646 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Nonnegative Gamma-binomial extension -/

/-- Nonnegative Gamma-binomial extension: vanishes when `b < 0` or `a ≤ b - 1`, and equals
`Real.gammaChoose a b` otherwise. -/
noncomputable def gammaChoosePos (a b : ℝ) : ℝ :=
  if b < 0 ∨ a ≤ b - 1 then 0 else gammaChoose a b

/-- Definitional unfolding of `Real.gammaChoosePos`. -/
theorem gammaChoosePos_def (a b : ℝ) :
    gammaChoosePos a b = if b < 0 ∨ a ≤ b - 1 then 0 else gammaChoose a b :=
  rfl

/-- Vanishing of `Real.gammaChoosePos` for negative lower index `b < 0`. -/
theorem gammaChoosePos_of_neg {a b : ℝ} (hb : b < 0) : gammaChoosePos a b = 0 := by
  rw [gammaChoosePos_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (Or.inl hb))

/-- Vanishing of `Real.gammaChoosePos` when `a ≤ b - 1`. -/
theorem gammaChoosePos_of_le {a b : ℝ} (hab : a ≤ b - 1) : gammaChoosePos a b = 0 := by
  rw [gammaChoosePos_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (Or.inr hab))

/-- Agreement of `Real.gammaChoosePos` with `Real.gammaChoose` on the regular domain `0 ≤ b` and
`b - 1 < a`. -/
theorem gammaChoosePos_eq_gammaChoose {a b : ℝ} (hb : 0 ≤ b) (hab : b - 1 < a) :
    gammaChoosePos a b = gammaChoose a b := by
  rw [gammaChoosePos_def]
  split_ifs with h
  · rcases h with h | h <;> linarith
  · rfl

/-- Compatibility with `Nat.choose`: for all `n k : ℕ` (including `n < k`),
`gammaChoosePos (n : ℝ) (k : ℝ) = (n.choose k : ℝ)`. -/
@[simp, grind =]
theorem gammaChoosePos_natCast (n k : ℕ) :
    gammaChoosePos (n : ℝ) (k : ℝ) = (n.choose k : ℝ) := by
  by_cases h : (n : ℝ) ≤ (k : ℝ) - 1
  · have hnk : n < k := by
      by_contra hle
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_not_lt hle
      linarith
    rw [gammaChoosePos_of_le h, Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero]
  · rw [gammaChoosePos_eq_gammaChoose (Nat.cast_nonneg k) (lt_of_not_ge h), gammaChoose_natCast]

/-- Strict positivity of `Real.gammaChoosePos a b` when `0 ≤ b` and `b - 1 < a`. -/
theorem gammaChoosePos_pos {a b : ℝ} (hb : 0 ≤ b) (hab : b - 1 < a) :
    0 < gammaChoosePos a b := by
  rw [gammaChoosePos_eq_gammaChoose hb hab]
  exact gammaChoose_pos (by linarith) (by linarith) (by linarith)

/-- Global nonnegativity of `Real.gammaChoosePos a b` for all `a, b : ℝ`. -/
theorem gammaChoosePos_nonneg (a b : ℝ) : 0 ≤ gammaChoosePos a b := by
  rw [gammaChoosePos_def]
  split_ifs with h
  · rfl
  · push Not at h
    exact (gammaChoose_pos (by linarith) (by linarith) (by linarith)).le

/-- Right-zero evaluation: `gammaChoosePos a 0 = 1` for `-1 < a`. -/
@[simp, grind =]
theorem gammaChoosePos_zero_right {a : ℝ} (ha : -1 < a) : gammaChoosePos a 0 = 1 := by
  rw [gammaChoosePos_eq_gammaChoose le_rfl (by linarith), gammaChoose_zero_right_of_lt ha]

/-- Right-one evaluation: `gammaChoosePos a 1 = a` for all `0 ≤ a` (including `a = 0`). -/
@[simp, grind =]
theorem gammaChoosePos_one_right {a : ℝ} (ha : 0 ≤ a) : gammaChoosePos a 1 = a := by
  rcases ha.eq_or_lt with rfl | _
  · exact gammaChoosePos_of_le (by norm_num)
  · rw [gammaChoosePos_eq_gammaChoose zero_le_one (by linarith), gammaChoose_one_right_of_nonneg ha]

/-- Diagonal evaluation: `gammaChoosePos a a = 1` for all `0 ≤ a`. -/
@[simp, grind =]
theorem gammaChoosePos_self {a : ℝ} (ha : 0 ≤ a) : gammaChoosePos a a = 1 := by
  rw [gammaChoosePos_eq_gammaChoose ha (by linarith), gammaChoose_self_of_lt (by linarith)]

/-- Lower-shift identity: for `0 ≤ b` and `b ≤ a`,
`gammaChoosePos a (b + 1) = (a - b) / (b + 1) * gammaChoosePos a b`. -/
theorem gammaChoosePos_add_one_right {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    gammaChoosePos a (b + 1) = (a - b) / (b + 1) * gammaChoosePos a b := by
  rcases hba.eq_or_lt with rfl | hlt
  · rw [gammaChoosePos_of_le (by linarith), sub_self, zero_div, zero_mul]
  · rw [gammaChoosePos_eq_gammaChoose (by linarith) (by linarith),
      gammaChoosePos_eq_gammaChoose hb (by linarith)]
    exact gammaChoose_add_one_right (by linarith) (by linarith)

/-- Absorption identity for `Real.gammaChoosePos`: for `0 ≤ b` and all `a : ℝ`,
`gammaChoosePos (a + 1) (b + 1) = (a + 1) / (b + 1) * gammaChoosePos a b`. -/
theorem gammaChoosePos_add_one_add_one {a b : ℝ} (hb : 0 ≤ b) :
    gammaChoosePos (a + 1) (b + 1) = (a + 1) / (b + 1) * gammaChoosePos a b := by
  by_cases hab : a ≤ b - 1
  · rw [gammaChoosePos_of_le (by linarith), gammaChoosePos_of_le hab, mul_zero]
  · push Not at hab
    rw [gammaChoosePos_eq_gammaChoose (by linarith) (by linarith),
      gammaChoosePos_eq_gammaChoose hb hab]
    exact gammaChoose_add_one_add_one (by linarith) (by linarith)

/-- Pascal identity for `Real.gammaChoosePos`: for `0 ≤ b` and `b < a`,
`gammaChoosePos (a + 1) (b + 1) = gammaChoosePos a b + gammaChoosePos a (b + 1)`. -/
theorem gammaChoosePos_add_one_eq_add {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    gammaChoosePos (a + 1) (b + 1) = gammaChoosePos a b + gammaChoosePos a (b + 1) := by
  rw [gammaChoosePos_eq_gammaChoose (by linarith) (by linarith),
    gammaChoosePos_eq_gammaChoose hb (by linarith),
    gammaChoosePos_eq_gammaChoose (by linarith) (by linarith)]
  exact gammaChoose_add_one_eq_add (by linarith) (by linarith) (by linarith)

/-- Extended Pascal identity for `Real.gammaChoosePos`: holds for `0 ≤ b` and `b ≤ a`. -/
theorem gammaChoosePos_add_one_eq_add_of_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    gammaChoosePos (a + 1) (b + 1) = gammaChoosePos a b + gammaChoosePos a (b + 1) := by
  rcases hba.eq_or_lt with rfl | hlt
  · rw [gammaChoosePos_self (by linarith), gammaChoosePos_self hb,
      gammaChoosePos_of_le (by linarith), add_zero]
  · exact gammaChoosePos_add_one_eq_add hb hlt

/-- Lower-zero Pascal identity for `Real.gammaChoosePos`: vanishes identically when `a ≤ b - 1`. -/
theorem gammaChoosePos_sub_one_eq_add_of_le {a b : ℝ} (hab : a ≤ b - 1) :
    gammaChoosePos a b = gammaChoosePos (a - 1) (b - 1) + gammaChoosePos (a - 1) b := by
  rw [gammaChoosePos_of_le hab, gammaChoosePos_of_le (by linarith),
    gammaChoosePos_of_le (by linarith), add_zero]

/-- Two-sided Pascal recurrence for `Real.gammaChoosePos`: holds whenever `1 ≤ b` and either
`b ≤ a` or `a ≤ b - 1`. -/
theorem gammaChoosePos_eq_add_sub_one {a b : ℝ} (hb : 1 ≤ b) (h : b ≤ a ∨ a ≤ b - 1) :
    gammaChoosePos a b = gammaChoosePos (a - 1) (b - 1) + gammaChoosePos (a - 1) b := by
  rcases h with hba | hab
  · simpa only [sub_add_cancel] using
      gammaChoosePos_add_one_eq_add_of_le (a := a - 1) (b := b - 1) (by linarith) (by linarith)
  · exact gammaChoosePos_sub_one_eq_add_of_le hab

/-! ### Continuity, monotonicity, and convexity of `gammaChoosePos` -/

private lemma continuousAt_Gamma_of_pos {z₀ : ℝ} (hz₀ : 0 < z₀) : ContinuousAt Gamma z₀ :=
  (differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt

/-- Joint continuity of `(a, b) ↦ gammaChoosePos a b` on `ℝ × (0, ∞)`. -/
theorem continuousOn_gammaChoosePos_prod :
    ContinuousOn (fun p : ℝ × ℝ ↦ gammaChoosePos p.1 p.2) (univ ×ˢ Ioi 0) := by
  intro ⟨a₀, b₀⟩ ⟨_, (hb₀ : 0 < b₀)⟩
  suffices ContinuousAt (fun p : ℝ × ℝ ↦ gammaChoosePos p.1 p.2) (a₀, b₀) from
    this.continuousWithinAt
  rcases lt_or_ge a₀ (b₀ - 1) with hlt | hge
  · have hopen : IsOpen {q : ℝ × ℝ | q.1 < q.2 - 1} :=
      isOpen_lt continuous_fst (continuous_snd.sub continuous_const)
    have hev : (fun p : ℝ × ℝ ↦ gammaChoosePos p.1 p.2) =ᶠ[𝓝 (a₀, b₀)] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hlt] with q (hq : q.1 < q.2 - 1)
      exact gammaChoosePos_of_le hq.le
    exact continuousAt_const.congr hev.symm
  · let W : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ -1 < q.1 ∧ q.2 - 2 < q.1}
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt (continuous_snd.sub continuous_const) continuous_fst))
    have hmem : (a₀, b₀) ∈ W := ⟨hb₀, by linarith, by linarith⟩
    let g : ℝ × ℝ → ℝ := fun q ↦
      max 0 (q.1 - q.2 + 1) * Gamma (q.1 + 1) / (Gamma (q.2 + 1) * Gamma (q.1 - q.2 + 2))
    have hev : g =ᶠ[𝓝 (a₀, b₀)] fun p : ℝ × ℝ ↦ gammaChoosePos p.1 p.2 := by
      filter_upwards [hW_open.mem_nhds hmem] with ⟨a, b⟩ ⟨hb, ha, hab2⟩
      dsimp only [g]
      rcases le_or_gt a (b - 1) with hle | hgt
      · rw [gammaChoosePos_of_le hle, max_eq_left (by linarith : a - b + 1 ≤ 0), zero_mul,
          zero_div]
      · rw [gammaChoosePos_eq_gammaChoose hb.le hgt, gammaChoose_def,
          max_eq_right (by linarith : 0 ≤ a - b + 1),
          show a - b + 2 = (a - b + 1) + 1 by ring,
          Gamma_add_one (s := a - b + 1) (by linarith)]
        have h1 : a - b + 1 ≠ 0 := by linarith
        have h2 : Gamma (b + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
        have h3 : Gamma (a - b + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
        field_simp [h1, h2, h3]
    have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ max (0 : ℝ) (q.1 - q.2 + 1)) (a₀, b₀) :=
      (continuous_const.max ((continuous_fst.sub continuous_snd).add continuous_const)).continuousAt
    have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ Gamma (q.1 + 1)) (a₀, b₀) :=
      (continuousAt_Gamma_of_pos (by linarith)).comp (f := fun q : ℝ × ℝ ↦ q.1 + 1)
        (continuous_fst.add continuous_const).continuousAt
    have hc3 : ContinuousAt (fun q : ℝ × ℝ ↦ Gamma (q.2 + 1)) (a₀, b₀) :=
      (continuousAt_Gamma_of_pos (by linarith)).comp (f := fun q : ℝ × ℝ ↦ q.2 + 1)
        (continuous_snd.add continuous_const).continuousAt
    have hc4 : ContinuousAt (fun q : ℝ × ℝ ↦ Gamma (q.1 - q.2 + 2)) (a₀, b₀) :=
      (continuousAt_Gamma_of_pos (by linarith)).comp (f := fun q : ℝ × ℝ ↦ q.1 - q.2 + 2)
        ((continuous_fst.sub continuous_snd).add continuous_const).continuousAt
    have hden : Gamma (b₀ + 1) * Gamma (a₀ - b₀ + 2) ≠ 0 :=
      mul_ne_zero (Gamma_pos_of_pos (by linarith)).ne' (Gamma_pos_of_pos (by linarith)).ne'
    exact ((hc1.mul hc2).div (hc3.mul hc4) hden).congr hev

/-- Global continuity of `fun a ↦ gammaChoosePos a b` on `ℝ` for `0 < b`. Strict positivity
`0 < b` is sharp because `fun a ↦ gammaChoosePos a 0` jumps from `0` to `1` at `a = -1`. -/
theorem continuous_gammaChoosePos {b : ℝ} (hb : 0 < b) :
    Continuous (fun a ↦ gammaChoosePos a b) := by
  rw [← continuousOn_univ]
  exact continuousOn_gammaChoosePos_prod.comp
    (by fun_prop : Continuous fun a : ℝ ↦ (a, b)).continuousOn fun _ _ ↦ ⟨trivial, hb⟩

/-- Continuity of `fun a ↦ gammaChoosePos a b` on `(b - 1, ∞)` for any `b ≥ 0`. -/
theorem continuousOn_gammaChoosePos_Ioi {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun a ↦ gammaChoosePos a b) (Ioi (b - 1)) := by
  rcases hb.eq_or_lt with rfl | hbpos
  · exact continuousOn_const.congr fun a (ha : 0 - 1 < a) ↦ gammaChoosePos_zero_right (by linarith)
  · exact (continuous_gammaChoosePos hbpos).continuousOn

private lemma hasDerivAt_gammaChoose {b a : ℝ} (hb : 0 ≤ b) (ha : b - 1 < a) :
    HasDerivAt (fun x ↦ gammaChoose x b)
      (gammaChoose a b * (digamma (a + 1) - digamma (a - b + 1))) a := by
  let L : ℝ → ℝ := fun x ↦ log (Gamma (x + 1)) - log (Gamma (b + 1)) - log (Gamma (x - b + 1))
  have h1 : HasDerivAt (fun x : ℝ ↦ log (Gamma (x + 1))) (digamma (a + 1)) a := by
    have hreg : ∀ m : ℕ, a + 1 ≠ -(m : ℝ) := fun m h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_log_Gamma hreg).comp a ((hasDerivAt_id' a).add_const 1)
  have h2 : HasDerivAt (fun x : ℝ ↦ log (Gamma (x - b + 1))) (digamma (a - b + 1)) a := by
    have hreg : ∀ m : ℕ, a - b + 1 ≠ -(m : ℝ) := fun m h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_log_Gamma hreg).comp a (((hasDerivAt_id' a).sub_const b).add_const 1)
  have hL : HasDerivAt L (digamma (a + 1) - digamma (a - b + 1)) a := by
    convert (h1.sub_const (log (Gamma (b + 1)))).sub h2 using 1
  have hexp_eq {x : ℝ} (hx : b - 1 < x) : exp (L x) = gammaChoose x b := by
    have hG1 : 0 < Gamma (x + 1) := Gamma_pos_of_pos (by linarith)
    have hGb : 0 < Gamma (b + 1) := Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Gamma (x - b + 1) := Gamma_pos_of_pos (by linarith)
    dsimp only [L]
    rw [sub_sub, exp_sub, exp_log hG1, exp_add, exp_log hGb, exp_log hG2, gammaChoose_def]
  have hev : (fun x ↦ exp (L x)) =ᶠ[𝓝 a] (fun x ↦ gammaChoose x b) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    exact hexp_eq hx
  simpa only [hexp_eq ha] using hL.exp.congr_of_eventuallyEq hev.symm

/-- Strict monotonicity of `fun a ↦ gammaChoosePos a b` on `[b - 1, ∞)` for `0 < b`. -/
theorem strictMonoOn_gammaChoosePos {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun a ↦ gammaChoosePos a b) (Ici (b - 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (b - 1))
    (continuous_gammaChoosePos hb).continuousOn fun a ha ↦ ?_
  rw [interior_Ici, mem_Ioi] at ha
  have hev : (fun x ↦ gammaChoosePos x b) =ᶠ[𝓝 a] (fun x ↦ gammaChoose x b) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    exact gammaChoosePos_eq_gammaChoose hb.le hx
  have hd : HasDerivAt (fun x ↦ gammaChoosePos x b)
      (gammaChoose a b * (digamma (a + 1) - digamma (a - b + 1))) a :=
    (hasDerivAt_gammaChoose hb.le ha).congr_of_eventuallyEq hev
  rw [hd.deriv]
  have hpos : 0 < gammaChoose a b := gammaChoose_pos (by linarith) (by linarith) (by linarith)
  have hdig : digamma (a - b + 1) < digamma (a + 1) :=
    strictMonoOn_digamma_Ioi (by linarith : (0 : ℝ) < a - b + 1) (by linarith : (0 : ℝ) < a + 1)
      (by linarith)
  exact mul_pos hpos (sub_pos.mpr hdig)

/-- Global monotonicity of `fun a ↦ gammaChoosePos a b` on `ℝ` for all `0 ≤ b` (including
`b = 0`). -/
theorem monotone_gammaChoosePos {b : ℝ} (hb : 0 ≤ b) :
    Monotone (fun a ↦ gammaChoosePos a b) := by
  rcases hb.eq_or_lt with rfl | hbpos
  · intro x y hxy
    dsimp only
    by_cases hx : x ≤ -1
    · rw [gammaChoosePos_of_le (by linarith)]
      exact gammaChoosePos_nonneg y 0
    · push Not at hx
      rw [gammaChoosePos_zero_right hx, gammaChoosePos_zero_right (by linarith)]
  · intro x y hxy
    dsimp only
    rcases le_or_gt y (b - 1) with hy | hy
    · rw [gammaChoosePos_of_le (hxy.trans hy), gammaChoosePos_of_le hy]
    · rcases le_or_gt x (b - 1) with hx | hx
      · rw [gammaChoosePos_of_le hx]
        exact gammaChoosePos_nonneg y b
      · exact (strictMonoOn_gammaChoosePos hbpos).monotoneOn hx.le hy.le hxy

/-! ### Digamma--trigamma inequality and convexity of `gammaChoosePos` -/

private lemma phi_ge_one {s t : ℝ} (hs : 1 ≤ s) (ht : 0 < t) :
    1 ≤ (1 - exp (-s * t)) / (1 - exp (-t)) := by
  have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  rw [one_le_div hden]
  have hexp : exp (-s * t) ≤ exp (-t) := exp_le_exp.mpr (by nlinarith)
  linarith

private lemma antitoneOn_phi {s : ℝ} (hs : 1 ≤ s) :
    AntitoneOn (fun t : ℝ ↦ (1 - exp (-s * t)) / (1 - exp (-t))) (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ fun t ht ↦ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t (ht : 0 < t) ↦ ?_
    exact (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  · rw [interior_Ioi]
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun t (ht : 0 < t) ↦ ?_
    exact (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  · rw [interior_Ioi, mem_Ioi] at ht
    have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - exp (-s * x)) (s * exp (-s * t)) t := by
      have h := ((hasDerivAt_id' t).const_mul (-s)).exp.const_sub 1
      simpa [mul_comm, neg_neg] using h
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - exp (-x)) (exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp.const_sub 1
    have hd : HasDerivAt (fun x : ℝ ↦ (1 - exp (-s * x)) / (1 - exp (-x)))
        ((s * exp (-s * t) * (1 - exp (-t)) - (1 - exp (-s * t)) * exp (-t)) /
          (1 - exp (-t)) ^ 2) t :=
      hd1.div hd2 hden.ne'
    rw [hd.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hsec : (exp (t * 1) - exp (t * 0)) / (1 - 0) ≤
        (exp (t * s) - exp (t * 0)) / (s - 0) := by
      have hconv : ConvexOn ℝ univ (fun r : ℝ ↦ exp (t * r)) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simpa only [smul_eq_mul, show t * (a * x + b * y) = a * (t * x) + b * (t * y) by ring] using
          convexOn_exp.2 (mem_univ (t * x)) (mem_univ (t * y)) ha hb hab
      rcases hs.eq_or_lt with rfl | _
      · rfl
      · exact hconv.secant_mono (mem_univ 0) (mem_univ 1) (mem_univ s) one_ne_zero
          (by linarith) hs
    simp only [mul_one, mul_zero, exp_zero, sub_zero, div_one] at hsec
    have hs_pos : 0 < s := by linarith
    have hmul : s * (exp t - 1) ≤ exp (s * t) - 1 := by
      have h := mul_le_mul_of_nonneg_left hsec hs_pos.le
      rw [mul_div_cancel₀ _ hs_pos.ne'] at h
      simpa only [mul_comm t s] using h
    have hpos : 0 < exp ((s + 1) * t) := exp_pos _
    suffices h : exp ((s + 1) * t) *
        (s * exp (-s * t) * (1 - exp (-t)) - (1 - exp (-s * t)) * exp (-t)) ≤ 0 by
      exact nonpos_of_mul_nonpos_right h hpos
    have h1 : exp ((s + 1) * t) * exp (-s * t) = exp t := by rw [← exp_add]; congr 1; ring
    have h2 : exp ((s + 1) * t) * (exp (-s * t) * exp (-t)) = 1 := by
      rw [← exp_add, ← exp_add]; convert exp_zero; ring
    have h3 : exp ((s + 1) * t) * exp (-t) = exp (s * t) := by rw [← exp_add]; congr 1; ring
    have hsimp : exp ((s + 1) * t) *
        (s * exp (-s * t) * (1 - exp (-t)) - (1 - exp (-s * t)) * exp (-t)) =
        s * (exp t - 1) - (exp (s * t) - 1) := by
      calc
        exp ((s + 1) * t) *
            (s * exp (-s * t) * (1 - exp (-t)) - (1 - exp (-s * t)) * exp (-t))
          = s * (exp ((s + 1) * t) * exp (-s * t)) -
              s * (exp ((s + 1) * t) * (exp (-s * t) * exp (-t))) -
              (exp ((s + 1) * t) * exp (-t) -
                exp ((s + 1) * t) * (exp (-s * t) * exp (-t))) := by ring
        _ = s * exp t - s * 1 - (exp (s * t) - 1) := by rw [h1, h2, h3]
        _ = s * (exp t - 1) - (exp (s * t) - 1) := by ring
    rw [hsimp]
    linarith

/-- Digamma--trigamma quadratic inequality: for all `u > 0` and `s ≥ 1`,
`polygamma 1 u - polygamma 1 (u + s) ≤ (digamma (u + s) - digamma u) ^ 2`. -/
theorem sq_digamma_sub_digamma_ge_polygamma_sub {u s : ℝ} (hu : 0 < u) (hs : 1 ≤ s) :
    polygamma 1 u - polygamma 1 (u + s) ≤ (digamma (u + s) - digamma u) ^ 2 := by
  let ratio : ℝ → ℝ := fun t ↦ (1 - exp (-s * t)) / (1 - exp (-t))
  let ker : ℝ → ℝ := fun t ↦ (exp (-u * t) - exp (-(u + s) * t)) / (1 - exp (-t))
  have hus : 0 < u + s := by linarith
  have hker_eq {t : ℝ} : ker t = exp (-u * t) * ratio t := by
    dsimp [ker, ratio]
    rw [show -(u + s) * t = -u * t + -s * t by ring, exp_add]
    ring
  have hker_nn {t : ℝ} (ht : 0 < t) : 0 ≤ ker t := by
    rw [hker_eq]
    have h1 := phi_ge_one hs ht
    positivity
  have hker_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ker (x + y) ≤ ker x * ker y := by
    have h_xy : ratio (x + y) ≤ ratio x :=
      (antitoneOn_phi hs) hx (by linarith : 0 < x + y) (by linarith)
    have h_y : 1 ≤ ratio y := phi_ge_one hs hy
    have h_x : 0 ≤ ratio x := le_trans zero_le_one (phi_ge_one hs hx)
    have h_prod : ratio (x + y) ≤ ratio x * ratio y := by
      calc
        ratio (x + y) ≤ ratio x := h_xy
        _ = ratio x * 1 := (mul_one _).symm
        _ ≤ ratio x * ratio y := mul_le_mul_of_nonneg_left h_y h_x
    rw [hker_eq, hker_eq, hker_eq]
    have hexp : exp (-u * (x + y)) = exp (-u * x) * exp (-u * y) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp]
    calc
      exp (-u * x) * exp (-u * y) * ratio (x + y)
        ≤ exp (-u * x) * exp (-u * y) * (ratio x * ratio y) := by gcongr
      _ = exp (-u * x) * ratio x * (exp (-u * y) * ratio y) := by ring
  let I₁ : ℝ := ∫ t in Ioi (0 : ℝ), ker t
  let I₂ : ℝ := ∫ t in Ioi (0 : ℝ), t * ker t
  have hI₁_eq : I₁ = digamma (u + s) - digamma u :=
    (digamma_sub_digamma_eq_integral hu hus).symm
  have hI₁_nn : 0 ≤ I₁ := by
    rw [hI₁_eq]
    exact sub_nonneg.mpr (strictMonoOn_digamma_Ioi.monotoneOn hu hus (by linarith))
  have hint1 := integrableOn_exp_sub_exp_div_one_sub_exp_Ioi hu hus
  have hint2_u := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (le_refl 1) hu
  have hint2_us := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (le_refl 1) hus
  have hI₂_eq : I₂ = polygamma 1 u - polygamma 1 (u + s) := by
    have hpu := neg_one_pow_mul_polygamma_eq_integral (le_refl 1) hu
    have hpus := neg_one_pow_mul_polygamma_eq_integral (le_refl 1) hus
    rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] at hpu hpus
    simp only [pow_one] at hint2_u hint2_us hpu hpus
    rw [hpu, hpus, ← integral_sub hint2_u hint2_us]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [ker]
    ring
  have hint2 : IntegrableOn (fun t : ℝ ↦ t * ker t) (Ioi 0) :=
    (hint2_u.sub hint2_us).congr_fun (fun t _ ↦ by dsimp [ker]; ring) measurableSet_Ioi
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hL₂ : ENNReal.ofReal I₂ = ∫⁻ w, ENNReal.ofReal (w * ker w) ∂μ := by
    refine ofReal_integral_eq_lintegral_ofReal hint2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    exact mul_nonneg hw.le (hker_nn hw)
  have hL₁ : ENNReal.ofReal I₁ = ∫⁻ x, ENNReal.ofReal (ker x) ∂μ := by
    refine ofReal_integral_eq_lintegral_ofReal hint1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact hker_nn hx
  have hprod : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (ker x) * ENNReal.ofReal (ker y) ∂μ) ∂μ =
      ENNReal.ofReal (I₁ ^ 2) := by
    have hinner (x : ℝ) :
        ∫⁻ y, ENNReal.ofReal (ker x) * ENNReal.ofReal (ker y) ∂μ =
          ENNReal.ofReal (ker x) * ENNReal.ofReal I₁ := by
      rw [lintegral_const_mul _ (by fun_prop), hL₁]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (by fun_prop), ← hL₁, sq, ENNReal.ofReal_mul hI₁_nn]
  have hswap : ∫⁻ w, ENNReal.ofReal (w * ker w) ∂μ =
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (ker (x + y)) ∂μ) ∂μ := by
    have hstep1 : ∫⁻ w, ENNReal.ofReal (w * ker w) ∂μ =
        ∫⁻ w, (∫⁻ x, (if x < w then ENNReal.ofReal (ker w) else 0) ∂μ) ∂μ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
      have hlen : ∫⁻ x, (Iio w).indicator (fun _ ↦ (1 : ENNReal)) x ∂μ = ENNReal.ofReal w := by
        rw [setLIntegral_indicator measurableSet_Iio, setLIntegral_const, Iio_inter_Ioi,
          Real.volume_Ioo, sub_zero, one_mul]
      have hcongr2 : (fun x : ℝ ↦ if x < w then ENNReal.ofReal (ker w) else 0) =
          fun x ↦ (Iio w).indicator (fun _ ↦ (1 : ENNReal)) x * ENNReal.ofReal (ker w) := by
        ext x
        by_cases hx : x < w <;> simp [Set.indicator, mem_Iio, hx]
      rw [hcongr2, lintegral_mul_const _ (measurable_const.indicator measurableSet_Iio), hlen,
        ← ENNReal.ofReal_mul hw.le, mul_comm]
    have hstep2 :
        ∫⁻ w, (∫⁻ x, (if x < w then ENNReal.ofReal (ker w) else 0) ∂μ) ∂μ =
          ∫⁻ x, (∫⁻ w, (if x < w then ENNReal.ofReal (ker w) else 0) ∂μ) ∂μ := by
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (ker p.1))) measurable_const
    have hstep3 :
        ∫⁻ x, (∫⁻ w, (if x < w then ENNReal.ofReal (ker w) else 0) ∂μ) ∂μ =
          ∫⁻ x, (∫⁻ y, ENNReal.ofReal (ker (x + y)) ∂μ) ∂μ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have h1 : ∫⁻ w, (if x < w then ENNReal.ofReal (ker w) else 0) ∂μ =
          ∫⁻ w, (Ioi x).indicator (fun w ↦ ENNReal.ofReal (ker w)) w := by
        rw [← lintegral_indicator measurableSet_Ioi]
        congr 1
        ext w
        by_cases hw0 : 0 < w <;> by_cases hxw : x < w <;>
          simp [Set.indicator, mem_Ioi, hw0, hxw]
        linarith
      have h2 : ∫⁻ w, (Ioi x).indicator (fun w ↦ ENNReal.ofReal (ker w)) w =
          ∫⁻ y, (Ioi x).indicator (fun w ↦ ENNReal.ofReal (ker w)) (x + y) :=
        (lintegral_add_left_eq_self (fun w ↦ (Ioi x).indicator (fun w ↦ ENNReal.ofReal (ker w)) w)
          x).symm
      have h3 : ∫⁻ y, (Ioi x).indicator (fun w ↦ ENNReal.ofReal (ker w)) (x + y) =
          ∫⁻ y, ENNReal.ofReal (ker (x + y)) ∂μ := by
        rw [← lintegral_indicator measurableSet_Ioi]
        congr 1
        ext y
        by_cases hy0 : 0 < y <;> simp [Set.indicator, mem_Ioi, hy0]
      rw [h1, h2, h3]
    rw [hstep1, hstep2, hstep3]
  have hle : ENNReal.ofReal I₂ ≤ ENNReal.ofReal (I₁ ^ 2) := by
    rw [hL₂, hswap, ← hprod]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
    refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
    rw [← ENNReal.ofReal_mul (hker_nn hx)]
    exact ENNReal.ofReal_le_ofReal (hker_mul hx hy)
  rw [← hI₁_eq, ← hI₂_eq]
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg I₁)).mp hle

private lemma hasDerivAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt digamma (polygamma 1 x) x := by
  have hreg : ∀ k : ℕ, x + k ≠ 0 := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiff : DifferentiableAt ℝ digamma x := by
    simpa only [funext polygamma_zero] using differentiableAt_polygamma 0 hreg
  simpa only [polygamma_one] using hdiff.hasDerivAt

private lemma convexOn_univ_of_Ici_zero {g : ℝ → ℝ} {c : ℝ}
    (hconv : ConvexOn ℝ (Ici c) g) (hzero : ∀ x ≤ c, g x = 0) (hnn : ∀ x, 0 ≤ g x) :
    ConvexOn ℝ univ g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y a b
  · have h := this y (mem_univ y) x (mem_univ x) b a hb ha (by linarith) (le_of_not_ge hxy)
    simpa only [smul_eq_mul, add_comm] using h
  have hconv_le (x y a b : ℝ) (ha : 0 ≤ a) (hab : a + b = 1) (hxy : x ≤ y) :
      a * x + b * y ≤ y := by
    have hle : a * x + b * y ≤ a * y + b * y := by nlinarith
    rw [← add_mul, hab, one_mul] at hle
    exact hle
  rcases le_or_gt y c with hyc | hyc
  · have hzc : a * x + b * y ≤ c := (hconv_le x y a b ha hab hxy).trans hyc
    simp only [smul_eq_mul]
    rw [hzero x (hxy.trans hyc), hzero y hyc, hzero _ hzc]
    norm_num
  · rcases le_or_gt c x with hcx | hcx
    · exact hconv.2 hcx (le_of_lt hyc) ha hb hab
    · set z := a * x + b * y
      rcases le_or_gt z c with hzc | hzc
      · simp only [smul_eq_mul]
        rw [hzero z hzc]
        exact add_nonneg (mul_nonneg ha (hnn x)) (mul_nonneg hb (hnn y))
      · have hxy_lt : x < y := hcx.trans hyc
        have hyc_pos : 0 < y - c := sub_pos.mpr hyc
        have hzy : z ≤ y := hconv_le x y a b ha hab hxy
        set s₂ := (z - c) / (y - c)
        set s₁ := 1 - s₂
        have hs₂_nn : 0 ≤ s₂ := div_nonneg (sub_nonneg.mpr hzc.le) hyc_pos.le
        have hs₂_le : s₂ ≤ b := by
          dsimp [s₂]
          rw [div_le_iff₀ hyc_pos]
          have hzb : z - x = b * (y - x) := by
            dsimp [z]
            linear_combination x * hab
          have hcross : (z - c) * (y - x) ≤ (z - x) * (y - c) := by
            have hid : (z - x) * (y - c) - (z - c) * (y - x) = (c - x) * (y - z) := by ring
            have hpos : 0 ≤ (c - x) * (y - z) :=
              mul_nonneg (sub_nonneg.mpr hcx.le) (sub_nonneg.mpr hzy)
            linarith
          rw [hzb] at hcross
          exact le_of_mul_le_mul_right (by linarith) (sub_pos.mpr hxy_lt)
        have hs₁_nn : 0 ≤ s₁ :=
          sub_nonneg.mpr (div_le_one_of_le₀ (sub_le_sub_right hzy c) hyc_pos.le)
        have hz_eq : s₁ * c + s₂ * y = z := by
          dsimp [s₁, s₂]
          field_simp [hyc_pos.ne']
          ring
        have hconv_zy := hconv.2 (le_refl c) hyc.le hs₁_nn hs₂_nn (by ring : s₁ + s₂ = 1)
        simp only [smul_eq_mul] at hconv_zy ⊢
        rw [hz_eq, hzero c (le_refl c), mul_zero, zero_add] at hconv_zy
        rw [hzero x hcx.le, mul_zero, zero_add]
        exact hconv_zy.trans (mul_le_mul_of_nonneg_right hs₂_le (hnn y))

/-- Convexity of `fun a ↦ gammaChoosePos a b` on all of `ℝ` for every `1 ≤ b`. -/
theorem convexOn_gammaChoosePos {b : ℝ} (hb : 1 ≤ b) :
    ConvexOn ℝ univ (fun a ↦ gammaChoosePos a b) := by
  have hb_pos : 0 < b := by linarith
  let f : ℝ → ℝ := fun a ↦ gammaChoosePos a b
  let h : ℝ → ℝ := fun a ↦ digamma (a + 1) - digamma (a - b + 1)
  let f' : ℝ → ℝ := fun a ↦ gammaChoose a b * h a
  let f'' : ℝ → ℝ := fun a ↦
    gammaChoose a b * ((h a) ^ 2 - (polygamma 1 (a - b + 1) - polygamma 1 (a + 1)))
  have hconv_Ici : ConvexOn ℝ (Ici (b - 1)) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici (b - 1))
      (continuous_gammaChoosePos hb_pos).continuousOn (f' := f') (f'' := f'') ?_ ?_ ?_
    · intro a ha
      rw [interior_Ici, mem_Ioi] at ha
      have hd := hasDerivAt_gammaChoose hb_pos.le ha
      have heq : EqOn f (fun x ↦ gammaChoose x b) (Ioi (b - 1)) :=
        fun x hx ↦ gammaChoosePos_eq_gammaChoose hb_pos.le hx
      rw [interior_Ici]
      exact hd.hasDerivWithinAt.congr heq (heq ha)
    · intro a ha
      rw [interior_Ici, mem_Ioi] at ha
      have hd1 := hasDerivAt_gammaChoose hb_pos.le ha
      have hd_dig1 : HasDerivAt (fun x ↦ digamma (x + 1)) (polygamma 1 (a + 1)) a := by
        simpa only [Function.comp_def, mul_one] using
          (hasDerivAt_digamma_of_pos (by linarith)).comp a ((hasDerivAt_id' a).add_const 1)
      have hd_dig2 : HasDerivAt (fun x ↦ digamma (x - b + 1)) (polygamma 1 (a - b + 1)) a := by
        simpa only [Function.comp_def, mul_one] using
          (hasDerivAt_digamma_of_pos (by linarith)).comp a
            (((hasDerivAt_id' a).sub_const b).add_const 1)
      have hmul : HasDerivAt f' (f'' a) a := by
        convert hd1.mul (hd_dig1.sub hd_dig2) using 1
        dsimp [f'', h]
        ring
      rw [interior_Ici]
      exact hmul.hasDerivWithinAt
    · intro a ha
      rw [interior_Ici, mem_Ioi] at ha
      have hgc : 0 < gammaChoose a b :=
        gammaChoose_pos (by linarith) (by linarith) (by linarith)
      have hineq := sq_digamma_sub_digamma_ge_polygamma_sub (u := a - b + 1) (s := b)
        (by linarith) hb
      rw [show a - b + 1 + b = a + 1 by ring] at hineq
      dsimp [f'', h]
      exact mul_nonneg hgc.le (sub_nonneg.mpr hineq)
  exact convexOn_univ_of_Ici_zero hconv_Ici (fun a ha ↦ gammaChoosePos_of_le ha)
    (fun a ↦ gammaChoosePos_nonneg a b)

/-! ### Non-vacuity and sharpness witnesses for `Real.gammaChoosePos` -/

/-- Sharpness witness for `Real.gammaChoosePos_zero_right`: at `a = -1`,
`gammaChoosePos (-1) 0 = 0`, matching the boundary convention `a ≤ b - 1`. -/
theorem gammaChoosePos_neg_one_zero : gammaChoosePos (-1) 0 = 0 :=
  gammaChoosePos_of_le (by norm_num)

/-- Sharpness witness for `Real.continuous_gammaChoosePos`: at `b = 0`,
`fun a ↦ gammaChoosePos a 0` is discontinuous at `a = -1`, jumping from `0` to `1`. -/
theorem not_continuousAt_gammaChoosePos_zero :
    ¬ ContinuousAt (fun a ↦ gammaChoosePos a 0) (-1) := by
  intro hc
  have htend : Tendsto (fun n : ℕ ↦ (-1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (-1)) := by
    have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa only [add_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hn).const_add (-1)
  have hlim : Tendsto (fun n : ℕ ↦ gammaChoosePos ((-1 : ℝ) + ((n : ℝ) + 1)⁻¹) 0) atTop
      (𝓝 (gammaChoosePos (-1) 0)) :=
    hc.tendsto.comp htend
  have hev : (fun n : ℕ ↦ gammaChoosePos ((-1 : ℝ) + ((n : ℝ) + 1)⁻¹) 0) = fun _ ↦ 1 := by
    ext n
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    exact gammaChoosePos_zero_right (by linarith)
  rw [hev, gammaChoosePos_neg_one_zero] at hlim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h10

/-- Sharpness witness for `Real.convexOn_gammaChoosePos`: for `b = 1 / 2 < 1`,
`fun a ↦ gammaChoosePos a (1 / 2)` fails convexity at `a₁ = 1 / 2`, `a₂ = 5 / 2`,
with midpoint `3 / 2`. -/
theorem not_convexOn_gammaChoosePos_one_half :
    ¬ ConvexOn ℝ univ (fun a ↦ gammaChoosePos a (1 / 2)) := by
  intro hconv
  have hmid := hconv.2 (mem_univ (1 / 2 : ℝ)) (mem_univ (5 / 2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul,
    show (1 / 2 : ℝ) * (1 / 2) + (1 / 2 : ℝ) * (5 / 2) = 3 / 2 by norm_num] at hmid
  have hG_pos : 0 < Gamma (3 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  have hv1 : gammaChoosePos (1 / 2 : ℝ) (1 / 2 : ℝ) = 1 :=
    gammaChoosePos_self (by norm_num)
  have hv2 : gammaChoosePos (3 / 2 : ℝ) (1 / 2 : ℝ) = 3 / 2 := by
    rw [gammaChoosePos_eq_gammaChoose (by norm_num) (by norm_num), gammaChoose_def,
      show (3 / 2 : ℝ) + 1 = (3 / 2 : ℝ) + 1 by rfl,
      show (1 / 2 : ℝ) + 1 = (3 / 2 : ℝ) by norm_num,
      show (3 / 2 : ℝ) - 1 / 2 + 1 = 2 by norm_num,
      Gamma_add_one (by norm_num), Gamma_two]
    field_simp [hG_pos.ne']
  have hv3 : gammaChoosePos (5 / 2 : ℝ) (1 / 2 : ℝ) = 15 / 8 := by
    rw [gammaChoosePos_eq_gammaChoose (by norm_num) (by norm_num), gammaChoose_def,
      show (5 / 2 : ℝ) + 1 = (5 / 2 : ℝ) + 1 by rfl,
      show (1 / 2 : ℝ) + 1 = (3 / 2 : ℝ) by norm_num,
      show (5 / 2 : ℝ) - 1 / 2 + 1 = 3 by norm_num,
      Gamma_add_one (by norm_num), show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num,
      Gamma_add_one (by norm_num),
      show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
    field_simp [hG_pos.ne']
    norm_num
  rw [hv1, hv2, hv3] at hmid
  norm_num at hmid

end Real
