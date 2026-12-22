module

public import PaperLib.Analysis.NormedSpace.BregmanDistance
public import PaperLib.Analysis.NormedSpace.UniformSmoothness

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# $q$-Uniform Convexity, $p$-Uniform Smoothness, and $2$-Convexity Bridge

This module develops modulus-based $q$-uniform convexity (`NormedSpace.IsQUniformlyConvex`,
`NormedSpace.IsQUniformlyConvexWith`) and $p$-uniform smoothness (`NormedSpace.IsPUniformlySmooth`,
`NormedSpace.IsPUniformlySmoothWith`) on real seminormed and normed spaces, together with:

* Qualitative implications: $q$-uniform convexity ($q \in \mathbb{R}$) implies
  `UniformConvexSpace`, and $p$-uniform smoothness ($1 < p$) implies `IsUniformlySmooth`.
* Quantitative $2$-uniform convexity bridge: every $2$-uniformly convex real seminormed space
  satisfies Xu's quadratic midpoint-deficit inequality and is $2$-convex
  (`NormedSpace.IsPConvex E 2`), yielding quadratic lower bounds for `NormedSpace.bregmanDist 2`
  on smooth spaces.
* Inner-product positive witnesses and $\ell^\infty_2$ sharpness witnesses.

## Main declarations

* `NormedSpace.IsQUniformlyConvexWith`, `NormedSpace.IsQUniformlyConvex`,
  `NormedSpace.IsQUniformlyConvexWith.uniformConvexSpace`,
  `NormedSpace.IsQUniformlyConvex.uniformConvexSpace`
* `NormedSpace.IsPUniformlySmoothWith`, `NormedSpace.IsPUniformlySmooth`,
  `NormedSpace.IsPUniformlySmoothWith.isUniformlySmooth`,
  `NormedSpace.IsPUniformlySmooth.isUniformlySmooth`
* `NormedSpace.IsQUniformlyConvexWith.norm_half_add_sq_add_mul_le`,
  `NormedSpace.IsQUniformlyConvexWith.isPConvexWith_two`,
  `NormedSpace.IsQUniformlyConvex.isPConvex_two`,
  `NormedSpace.IsQUniformlyConvex.exists_two_mul_bregmanDist_two_ge`
* `InnerProductSpace.isQUniformlyConvexWith_two`, `InnerProductSpace.isQUniformlyConvex_two`,
  `InnerProductSpace.isPUniformlySmoothWith`, `InnerProductSpace.isPUniformlySmooth`,
  `NormedSpace.not_isQUniformlyConvex_pi_fin_two`,
  `NormedSpace.not_isPUniformlySmooth_pi_fin_two`

## References

* Changchi Huang, Jigen Peng, Yuchao Tang, *Hölder property of the resolvent of a monotone
  operator in Banach spaces*, arXiv:2510.03774 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped InnerProductSpace

namespace NormedSpace

/-! ### $q$-uniform convexity and $p$-uniform smoothness -/

section ModulusDefinitions

section ConvexModulus

variable (E : Type*) [SeminormedAddCommGroup E]

/-- A real seminormed space `E` is **$q$-uniformly convex with constant `C`** if `0 < C` and
`C * ε ^ q ≤ TauCeti.modulusOfConvexity E ε` for all `ε ∈ (0, 2]`. -/
def IsQUniformlyConvexWith (q C : ℝ) : Prop :=
  0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → C * ε ^ q ≤ TauCeti.modulusOfConvexity E ε

/-- A real seminormed space `E` is **$q$-uniformly convex** if it is $q$-uniformly convex with some
constant `C > 0`. -/
def IsQUniformlyConvex (q : ℝ) : Prop :=
  ∃ C : ℝ, IsQUniformlyConvexWith E q C

variable {E}

/-- Definitional unfolding of `NormedSpace.IsQUniformlyConvexWith`. -/
theorem isQUniformlyConvexWith_def (q C : ℝ) :
    IsQUniformlyConvexWith E q C =
      (0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → C * ε ^ q ≤ TauCeti.modulusOfConvexity E ε) := by
  rw [IsQUniformlyConvexWith]

/-- Characterization of `NormedSpace.IsQUniformlyConvexWith`. -/
theorem isQUniformlyConvexWith_iff {q C : ℝ} :
    IsQUniformlyConvexWith E q C ↔
      0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → C * ε ^ q ≤ TauCeti.modulusOfConvexity E ε := by
  rw [IsQUniformlyConvexWith]

/-- Definitional unfolding of `NormedSpace.IsQUniformlyConvex`. -/
theorem isQUniformlyConvex_def (q : ℝ) :
    IsQUniformlyConvex E q = ∃ C : ℝ, IsQUniformlyConvexWith E q C := by
  rw [IsQUniformlyConvex]

/-- Characterization of `NormedSpace.IsQUniformlyConvex`. -/
theorem isQUniformlyConvex_iff {q : ℝ} :
    IsQUniformlyConvex E q ↔ ∃ C : ℝ, IsQUniformlyConvexWith E q C := by
  rw [IsQUniformlyConvex]

/-- Positivity of the constant in `NormedSpace.IsQUniformlyConvexWith`. -/
theorem IsQUniformlyConvexWith.pos {q C : ℝ} (h : IsQUniformlyConvexWith E q C) : 0 < C :=
  h.1

/-- Modulus lower bound extracted from `NormedSpace.IsQUniformlyConvexWith`. -/
theorem IsQUniformlyConvexWith.le {q C : ℝ} (h : IsQUniformlyConvexWith E q C) {ε : ℝ}
    (hε0 : 0 < ε) (hε2 : ε ≤ 2) : C * ε ^ q ≤ TauCeti.modulusOfConvexity E ε :=
  h.2 ε hε0 hε2

end ConvexModulus

section SmoothAndQualitative

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real seminormed space `E` is **$p$-uniformly smooth with constant `K`** if `0 < K` and
`modulusOfSmoothness E τ ≤ K * τ ^ p` for all `τ > 0`. -/
def IsPUniformlySmoothWith (p K : ℝ) : Prop :=
  0 < K ∧ ∀ τ : ℝ, 0 < τ → modulusOfSmoothness E τ ≤ K * τ ^ p

/-- A real seminormed space `E` is **$p$-uniformly smooth** if it is $p$-uniformly smooth with some
constant `K > 0`. -/
def IsPUniformlySmooth (p : ℝ) : Prop :=
  ∃ K : ℝ, IsPUniformlySmoothWith E p K

variable {E}

/-- Definitional unfolding of `NormedSpace.IsPUniformlySmoothWith`. -/
theorem isPUniformlySmoothWith_def (p K : ℝ) :
    IsPUniformlySmoothWith E p K =
      (0 < K ∧ ∀ τ : ℝ, 0 < τ → modulusOfSmoothness E τ ≤ K * τ ^ p) := by
  rw [IsPUniformlySmoothWith]

/-- Characterization of `NormedSpace.IsPUniformlySmoothWith`. -/
theorem isPUniformlySmoothWith_iff {p K : ℝ} :
    IsPUniformlySmoothWith E p K ↔
      0 < K ∧ ∀ τ : ℝ, 0 < τ → modulusOfSmoothness E τ ≤ K * τ ^ p := by
  rw [IsPUniformlySmoothWith]

/-- Definitional unfolding of `NormedSpace.IsPUniformlySmooth`. -/
theorem isPUniformlySmooth_def (p : ℝ) :
    IsPUniformlySmooth E p = ∃ K : ℝ, IsPUniformlySmoothWith E p K := by
  rw [IsPUniformlySmooth]

/-- Characterization of `NormedSpace.IsPUniformlySmooth`. -/
theorem isPUniformlySmooth_iff {p : ℝ} :
    IsPUniformlySmooth E p ↔ ∃ K : ℝ, IsPUniformlySmoothWith E p K := by
  rw [IsPUniformlySmooth]

/-- Positivity of the constant in `NormedSpace.IsPUniformlySmoothWith`. -/
theorem IsPUniformlySmoothWith.pos {p K : ℝ} (h : IsPUniformlySmoothWith E p K) : 0 < K :=
  h.1

/-- Modulus upper bound extracted from `NormedSpace.IsPUniformlySmoothWith`. -/
theorem IsPUniformlySmoothWith.le {p K : ℝ} (h : IsPUniformlySmoothWith E p K) {τ : ℝ}
    (hτ : 0 < τ) : modulusOfSmoothness E τ ≤ K * τ ^ p :=
  h.2 τ hτ

/-- In a subsingleton space, `IsPUniformlySmoothWith E p K` holds iff `0 < K`. -/
@[simp]
theorem isPUniformlySmoothWith_subsingleton_iff [Subsingleton E] (p K : ℝ) :
    IsPUniformlySmoothWith E p K ↔ 0 < K := by
  rw [isPUniformlySmoothWith_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hK
    refine ⟨hK, fun τ hτ ↦ ?_⟩
    rw [modulusOfSmoothness_eq_zero_of_subsingleton]
    exact mul_nonneg hK.le (Real.rpow_nonneg hτ.le p)

/-- Every $q$-uniformly convex real seminormed space is uniformly convex. -/
theorem IsQUniformlyConvexWith.uniformConvexSpace {q C : ℝ}
    (h : IsQUniformlyConvexWith E q C) : UniformConvexSpace E := by
  rw [TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
  intro ε hε
  rcases le_or_gt ε 2 with hε2 | hε2
  · have hpos : 0 < C * ε ^ q := mul_pos h.pos (Real.rpow_pos_of_pos hε q)
    exact lt_of_lt_of_le hpos (h.le hε hε2)
  · rw [TauCeti.modulusOfConvexity_eq_one_of_two_lt E hε2]
    exact zero_lt_one

/-- Every $q$-uniformly convex real seminormed space is uniformly convex. -/
theorem IsQUniformlyConvex.uniformConvexSpace {q : ℝ} (h : IsQUniformlyConvex E q) :
    UniformConvexSpace E :=
  let ⟨_, hC⟩ := h
  hC.uniformConvexSpace

/-- For `1 < p`, every $p$-uniformly smooth real seminormed space is uniformly smooth. -/
theorem IsPUniformlySmoothWith.isUniformlySmooth {p K : ℝ} (hp : 1 < p)
    (h : IsPUniformlySmoothWith E p K) : IsUniformlySmooth E := by
  rw [isUniformlySmooth_iff]
  intro η hη
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let τ₀ : ℝ := (η / K) ^ (1 / (p - 1))
  have hτ₀ : 0 < τ₀ := Real.rpow_pos_of_pos (div_pos hη h.pos) _
  refine ⟨τ₀, hτ₀, fun τ hτ_pos hτ_lt ↦ ?_⟩
  have hpow : τ ^ (p - 1) ≤ τ₀ ^ (p - 1) :=
    Real.rpow_le_rpow hτ_pos.le hτ_lt.le hp1.le
  have hτ₀_pow : τ₀ ^ (p - 1) = η / K := by
    dsimp [τ₀]
    rw [← Real.rpow_mul (div_pos hη h.pos).le, one_div_mul_cancel hp1.ne', Real.rpow_one]
  have hmul : K * τ ^ (p - 1) ≤ η := by
    have hK_mul := mul_le_mul_of_nonneg_left hpow h.pos.le
    rw [hτ₀_pow, mul_div_cancel₀ _ h.pos.ne'] at hK_mul
    exact hK_mul
  have hτ_eq : τ ^ p = τ ^ (p - 1) * τ := by
    calc
      τ ^ p = τ ^ ((p - 1) + 1) := by ring_nf
      _ = τ ^ (p - 1) * τ ^ (1 : ℝ) := Real.rpow_add hτ_pos (p - 1) 1
      _ = τ ^ (p - 1) * τ := by rw [Real.rpow_one]
  calc
    modulusOfSmoothness E τ ≤ K * τ ^ p := h.le hτ_pos
    _ = (K * τ ^ (p - 1)) * τ := by rw [hτ_eq, mul_assoc]
    _ ≤ η * τ := mul_le_mul_of_nonneg_right hmul hτ_pos.le

/-- For `1 < p`, every $p$-uniformly smooth real seminormed space is uniformly smooth. -/
theorem IsPUniformlySmooth.isUniformlySmooth {p : ℝ} (hp : 1 < p)
    (h : IsPUniformlySmooth E p) : IsUniformlySmooth E :=
  let ⟨_, hK⟩ := h
  hK.isUniformlySmooth hp

end SmoothAndQualitative

end ModulusDefinitions

/-! ### Quantitative $2$-uniform convexity to $2$-convexity bridge -/

section TwoUniformlyConvexBridge

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_half_add_sq_add_mul_le_of_norm_one {C : ℝ}
    (h : IsQUniformlyConvexWith E 2 C) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 + min (1 / 64 : ℝ) (9 * C / 32) * ‖u - v‖ ^ 2 ≤
      (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  set r : ℝ := ‖v‖
  set d : ℝ := ‖u - v‖
  set c : ℝ := min (1 / 64 : ℝ) (9 * C / 32)
  have hr_nonneg : 0 ≤ r := norm_nonneg v
  have hc_le1 : c ≤ 1 / 64 := min_le_left _ _
  have hc_le2 : c ≤ 9 * C / 32 := min_le_right _ _
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  rcases le_or_gt (d / 4) (1 - r) with hgap | hgap
  · have htri : ‖(1 / 2 : ℝ) • (u + v)‖ ≤ (1 + r) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hadd : ‖u + v‖ ≤ 1 + r := by
        simpa [hu] using norm_add_le u v
      linarith
    have hsq : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 ≤ ((1 + r) / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hd_sq : d ^ 2 / 64 ≤ (1 - r) ^ 2 / 4 := by
      have hmul : (d / 4) ^ 2 ≤ (1 - r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hgap 2
      linarith
    have hc_mul : c * d ^ 2 ≤ d ^ 2 / 64 := by
      have hm := mul_le_mul_of_nonneg_right hc_le1 (sq_nonneg d)
      linarith
    have halg : (1 + r ^ 2) / 2 - ((1 + r) / 2) ^ 2 = (1 - r) ^ 2 / 4 := by ring
    rw [hu, one_pow]
    linarith
  · have hd_le2 : d ≤ 2 := by
      calc
        d = ‖u - v‖ := rfl
        _ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
        _ ≤ 1 + 1 := add_le_add hu.le hv
        _ = 2 := by norm_num
    have hd_pos : 0 < d := by linarith
    have hr_gt_half : 1 / 2 < r := by linarith
    have hr_pos : 0 < r := by linarith
    let v' : E := r⁻¹ • v
    have hv' : ‖v'‖ = 1 := by
      dsimp [v']
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    have hdecomp : (1 / 2 : ℝ) • (u + v) =
        ((1 - r) / 2) • u + r • ((1 / 2 : ℝ) • (u + v')) := by
      have hv_eq : v = r • v' := by
        dsimp [v']
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      rw [hv_eq]
      module
    set ε : ℝ := ‖u - v'‖
    have hε_ge : 3 / 4 * d ≤ ε := by
      have hdiff : u - v = (u - v') + (1 - r) • v' := by
        have hv_eq : v = r • v' := by
          dsimp [v']
          rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        conv_lhs => rw [hv_eq]
        rw [sub_smul, one_smul]
        abel
      have htri : d ≤ ε + (1 - r) := by
        calc
          d = ‖(u - v') + (1 - r) • v'‖ := congrArg norm hdiff
          _ ≤ ‖u - v'‖ + ‖(1 - r) • v'‖ := norm_add_le _ _
          _ = ε + (1 - r) := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), hv', mul_one]
      linarith
    have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_ge
    have hε_le2 : ε ≤ 2 := by
      calc
        ε = ‖u - v'‖ := rfl
        _ ≤ ‖u‖ + ‖v'‖ := norm_sub_le u v'
        _ = 2 := by rw [hu, hv']; norm_num
    have hmod_le := TauCeti.modulusOfConvexity_le E hu.le hv'.le (le_refl ε)
    have huc := h.le hε_pos hε_le2
    rw [Real.rpow_two] at huc
    set δ : ℝ := 9 * C / 16 * d ^ 2
    have hδ_nonneg : 0 ≤ δ := by
      have hC := h.pos
      positivity
    have hδ_le_uc : δ ≤ C * ε ^ 2 := by
      have hC := h.pos
      have hsq : (3 / 4 * d) ^ 2 ≤ ε ^ 2 :=
        pow_le_pow_left₀ (by positivity) hε_ge 2
      have hm := mul_le_mul_of_nonneg_left hsq hC.le
      have hδ_eq : C * (3 / 4 * d) ^ 2 = δ := by dsimp [δ]; ring
      linarith
    have hδ_le1 : δ ≤ 1 :=
      hδ_le_uc.trans (huc.trans (TauCeti.modulusOfConvexity_le_one E ε))
    have huv'_norm : ‖(1 / 2 : ℝ) • (u + v')‖ ≤ 1 - δ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith
    have hmid_le : ‖(1 / 2 : ℝ) • (u + v)‖ ≤ (1 + r) / 2 - r * δ := by
      calc
        ‖(1 / 2 : ℝ) • (u + v)‖
            = ‖((1 - r) / 2) • u + r • ((1 / 2 : ℝ) • (u + v'))‖ := congrArg norm hdecomp
        _ ≤ ‖((1 - r) / 2) • u‖ + ‖r • ((1 / 2 : ℝ) • (u + v'))‖ := norm_add_le _ _
        _ = (1 - r) / 2 + r * ‖(1 / 2 : ℝ) • (u + v')‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one,
            norm_smul, Real.norm_of_nonneg hr_pos.le]
        _ ≤ (1 - r) / 2 + r * (1 - δ) := by
          gcongr
        _ = (1 + r) / 2 - r * δ := by ring
    have hrhs_nonneg : 0 ≤ (1 + r) / 2 - r * δ := by nlinarith
    have hmid_sq : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 ≤ ((1 + r) / 2 - r * δ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmid_le 2
    have hexpand : (1 + r ^ 2) / 2 - ((1 + r) / 2 - r * δ) ^ 2 =
        (1 - r) ^ 2 / 4 + r * δ * (1 + r * (1 - δ)) := by ring
    have hgap_ge : r * δ ≤ r * δ * (1 + r * (1 - δ)) := by
      have h1 : 0 ≤ r * (1 - δ) := mul_nonneg hr_pos.le (sub_nonneg.mpr hδ_le1)
      have h2 : 0 ≤ r * δ := mul_nonneg hr_pos.le hδ_nonneg
      nlinarith
    have hhalf_ge : δ / 2 ≤ r * δ := by nlinarith
    have hc_mul : c * d ^ 2 ≤ δ / 2 := by
      have hm := mul_le_mul_of_nonneg_right hc_le2 (sq_nonneg d)
      dsimp [δ]
      linarith
    rw [hu, one_pow]
    linarith [sq_nonneg (1 - r)]

/-- Every $2$-uniformly convex real seminormed space satisfies Xu's global quadratic
midpoint-deficit inequality with explicit constant `min (1 / 64) (9 * C / 32)`. -/
theorem IsQUniformlyConvexWith.norm_half_add_sq_add_mul_le {C : ℝ}
    (h : IsQUniformlyConvexWith E 2 C) (x y : E) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 + min (1 / 64 : ℝ) (9 * C / 32) * ‖x - y‖ ^ 2 ≤
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  have hsym : ∀ a b : E, ‖b‖ ≤ ‖a‖ →
      ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 + min (1 / 64 : ℝ) (9 * C / 32) * ‖a - b‖ ^ 2 ≤
        (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
    intro a b hab
    rcases eq_or_lt_of_le (norm_nonneg a) with ha0 | ha_pos
    · have hb0 : ‖b‖ = 0 := le_antisymm (ha0 ▸ hab) (norm_nonneg b)
      have hdiff0 : ‖a - b‖ = 0 := le_antisymm
        ((norm_sub_le a b).trans (by rw [← ha0, hb0, add_zero])) (norm_nonneg _)
      have hmid0 : ‖(1 / 2 : ℝ) • (a + b)‖ = 0 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hadd0 : ‖a + b‖ = 0 := le_antisymm
          ((norm_add_le a b).trans (by rw [← ha0, hb0, add_zero])) (norm_nonneg _)
        rw [hadd0, mul_zero]
      rw [← ha0, hb0, hdiff0, hmid0]
      norm_num
    · let u : E := ‖a‖⁻¹ • a
      let v : E := ‖a‖⁻¹ • b
      have hu : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
      have hv : ‖v‖ ≤ 1 := by
        dsimp [v]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_le_iff₀ ha_pos,
          mul_one]
        exact hab
      have hbase := norm_half_add_sq_add_mul_le_of_norm_one h hu hv
      have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg ‖a‖)
      have ha2 : 0 ≤ ‖a‖ := ha_pos.le
      have h1 : ‖a‖ ^ 2 * ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 = ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 := by
        rw [show (1 / 2 : ℝ) • (u + v) = ‖a‖⁻¹ • ((1 / 2 : ℝ) • (a + b)) by
            dsimp [u, v]
            rw [← smul_add, smul_comm],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha2), mul_pow, inv_pow, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 ha_pos.ne'), one_mul]
      have h2 : ‖a‖ ^ 2 * ‖u - v‖ ^ 2 = ‖a - b‖ ^ 2 := by
        have heq : ‖a‖ • (u - v) = a - b := by
          dsimp [u, v]
          rw [← smul_sub, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
        calc
          ‖a‖ ^ 2 * ‖u - v‖ ^ 2 = (‖a‖ * ‖u - v‖) ^ 2 := by ring
          _ = ‖‖a‖ • (u - v)‖ ^ 2 := by rw [norm_smul, Real.norm_of_nonneg ha2]
          _ = ‖a - b‖ ^ 2 := by rw [heq]
      have h3 : ‖a‖ ^ 2 * ‖u‖ ^ 2 = ‖a‖ ^ 2 := by rw [hu, one_pow, mul_one]
      have h4 : ‖a‖ ^ 2 * ‖v‖ ^ 2 = ‖b‖ ^ 2 := by
        dsimp [v]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha2), mul_pow, inv_pow, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 ha_pos.ne'), one_mul]
      have hlhs : ‖a‖ ^ 2 * (‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 +
            min (1 / 64 : ℝ) (9 * C / 32) * ‖u - v‖ ^ 2) =
          ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 + min (1 / 64 : ℝ) (9 * C / 32) * ‖a - b‖ ^ 2 := by
        calc
          ‖a‖ ^ 2 * (‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 +
              min (1 / 64 : ℝ) (9 * C / 32) * ‖u - v‖ ^ 2)
              = ‖a‖ ^ 2 * ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 +
                  min (1 / 64 : ℝ) (9 * C / 32) * (‖a‖ ^ 2 * ‖u - v‖ ^ 2) := by ring
          _ = ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 + min (1 / 64 : ℝ) (9 * C / 32) * ‖a - b‖ ^ 2 := by
              rw [h1, h2]
      have hrhs : ‖a‖ ^ 2 * ((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
        calc
          ‖a‖ ^ 2 * ((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2)
              = (‖a‖ ^ 2 * ‖u‖ ^ 2 + ‖a‖ ^ 2 * ‖v‖ ^ 2) / 2 := by ring
          _ = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by rw [h3, h4]
      rw [hlhs, hrhs] at hmul
      exact hmul
  rcases le_total ‖y‖ ‖x‖ with hxy | hyx
  · exact hsym x y hxy
  · have h := hsym y x hyx
    rwa [add_comm y x, norm_sub_rev y x, add_comm (‖y‖ ^ 2) (‖x‖ ^ 2)] at h

/-- Every $2$-uniformly convex real seminormed space is $2$-convex (`NormedSpace.IsPConvexWith E 2`)
with explicit constant `2 * min (1 / 64) (9 * C / 32)`. -/
theorem IsQUniformlyConvexWith.isPConvexWith_two {C : ℝ} (h : IsQUniformlyConvexWith E 2 C) :
    IsPConvexWith E 2 (2 * min (1 / 64 : ℝ) (9 * C / 32)) := by
  have hC := h.pos
  set c : ℝ := min (1 / 64 : ℝ) (9 * C / 32)
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  refine isPConvexWith_iff.mpr ⟨by positivity, fun x y j hj ↦ ?_⟩
  rw [dualitySetP_two_eq_dualitySet, TauCeti.mem_dualitySet_iff] at hj
  obtain ⟨hjx, hjn⟩ := hj
  let z : E := (1 / 2 : ℝ) • (x + (x - y))
  have hz_eq : z = x - (1 / 2 : ℝ) • y := by
    dsimp [z]
    module
  have hjx_real : j x = ‖x‖ ^ 2 := hjx
  have hjz : j z = ‖x‖ ^ 2 - (1 / 2 : ℝ) * j y := by
    rw [hz_eq, map_sub, map_smul, smul_eq_mul, hjx_real]
  have hjz_le : j z ≤ (‖x‖ ^ 2 + ‖z‖ ^ 2) / 2 := by
    have h1 : j z ≤ ‖j‖ * ‖z‖ := (le_abs_self _).trans (j.le_opNorm z)
    rw [hjn] at h1
    nlinarith [sq_nonneg (‖x‖ - ‖z‖)]
  have hmid := h.norm_half_add_sq_add_mul_le x (x - y)
  have hdiff : x - (x - y) = y := sub_sub_cancel x y
  rw [hdiff] at hmid
  change ‖z‖ ^ 2 + c * ‖y‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖x - y‖ ^ 2) / 2 at hmid
  rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
  linarith

/-- Every $2$-uniformly convex real seminormed space is $2$-convex (`NormedSpace.IsPConvex E 2`). -/
theorem IsQUniformlyConvex.isPConvex_two (h : IsQUniformlyConvex E 2) : IsPConvex E 2 :=
  let ⟨_, hC⟩ := h
  isPConvex_iff.mpr ⟨_, hC.isPConvexWith_two⟩

/-- In a smooth $2$-uniformly convex real seminormed space, there exists `μ ≥ 1` such that
`(1 / μ) * ‖x - y‖ ^ 2 ≤ 2 * bregmanDist 2 x y` for all `x, y : E`. -/
theorem IsQUniformlyConvex.exists_two_mul_bregmanDist_two_ge [IsSmoothNorm E]
    (h : IsQUniformlyConvex E 2) :
    ∃ μ : ℝ, 1 ≤ μ ∧ ∀ x y : E, (1 / μ) * ‖x - y‖ ^ 2 ≤ 2 * bregmanDist 2 x y := by
  obtain ⟨C, hC⟩ := isPConvex_iff.mp h.isPConvex_two
  have hC_pos : 0 < C := (isPConvexWith_iff.mp hC).1
  refine ⟨max 1 (1 / C), le_max_left 1 (1 / C), fun x y ↦ ?_⟩
  have hμ_pos : 0 < max 1 (1 / C) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 / C))
  have hinv_le : 1 / max 1 (1 / C) ≤ C := by
    rw [div_le_iff₀ hμ_pos]
    have h1C : 1 / C ≤ max 1 (1 / C) := le_max_right 1 (1 / C)
    have hm := mul_le_mul_of_nonneg_left h1C hC_pos.le
    rw [mul_one_div_cancel hC_pos.ne'] at hm
    linarith
  have hmul := mul_le_mul_of_nonneg_right hinv_le (sq_nonneg ‖x - y‖)
  have hbg := hC.bregmanDist_ge one_lt_two x y
  rw [Real.rpow_two] at hbg
  linarith

end TwoUniformlyConvexBridge

end NormedSpace

/-! ### Positive inner-product witnesses and $\ell^\infty_2$ sharpness witnesses -/

section Witnesses

/-- Every real inner product space is $2$-uniformly convex with constant `1 / 8`. -/
theorem InnerProductSpace.isQUniformlyConvexWith_two {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] :
    NormedSpace.IsQUniformlyConvexWith H 2 (1 / 8) := by
  refine ⟨by norm_num, fun ε hε0 hε2 ↦ ?_⟩
  rw [TauCeti.le_modulusOfConvexity_iff, Real.rpow_two]
  refine ⟨?_, fun x y hx hy hxy ↦ ?_⟩
  · have hsq : ε ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ hε0.le hε2 2
    have hmul : (1 / 8 : ℝ) * ε ^ 2 ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ 2 := by gcongr
    linarith
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    parallelogram_law_with_norm ℝ x y
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hxy2 : ε ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hε0.le hxy 2
  have hsum_sq : (‖x + y‖ / 2) ^ 2 ≤ 1 - ε ^ 2 / 4 := by linarith
  have hbound_sq : 1 - ε ^ 2 / 4 ≤ (1 - (1 / 8 : ℝ) * ε ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (ε ^ 2)]
  have h1eps : 0 ≤ 1 - (1 / 8 : ℝ) * ε ^ 2 := by nlinarith
  have hle : ‖x + y‖ / 2 ≤ 1 - (1 / 8 : ℝ) * ε ^ 2 :=
    le_of_sq_le_sq (hsum_sq.trans hbound_sq) h1eps
  linarith

/-- Every real inner product space is $2$-uniformly convex. -/
theorem InnerProductSpace.isQUniformlyConvex_two {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] :
    NormedSpace.IsQUniformlyConvex H 2 :=
  ⟨1 / 8, InnerProductSpace.isQUniformlyConvexWith_two⟩

/-- Every real inner product space is $p$-uniformly smooth with constant `1` for every
`1 < p ≤ 2`. -/
theorem InnerProductSpace.isPUniformlySmoothWith {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    NormedSpace.IsPUniformlySmoothWith H p 1 := by
  refine ⟨zero_lt_one, fun τ hτ ↦ ?_⟩
  have hmod := InnerProductSpace.modulusOfSmoothness_le ℝ (H := H) τ
  rw [one_mul]
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · have h1 : 1 ≤ Real.sqrt (1 + τ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg τ])
    have hsq : Real.sqrt (1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt (by positivity)
    have hprod : (Real.sqrt (1 + τ ^ 2) - 1) * (Real.sqrt (1 + τ ^ 2) + 1) = τ ^ 2 := by
      nlinarith
    have hle_tau2 : Real.sqrt (1 + τ ^ 2) - 1 ≤ τ ^ 2 := by
      have hm : (Real.sqrt (1 + τ ^ 2) - 1) * 1 ≤
          (Real.sqrt (1 + τ ^ 2) - 1) * (Real.sqrt (1 + τ ^ 2) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have htau2_le : τ ^ 2 ≤ τ ^ p := by
      have hrp := Real.rpow_le_rpow_of_exponent_ge hτ hτ1 hp2
      simpa [Real.rpow_two] using hrp
    exact hmod.trans (hle_tau2.trans htau2_le)
  · have hsqrt : Real.sqrt (1 + τ ^ 2) ≤ 1 + τ := by
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hτ.le]⟩
    have htau_le : τ ≤ τ ^ p := by
      have hrp := Real.rpow_le_rpow_of_exponent_le hτ1.le hp1.le
      simpa [Real.rpow_one] using hrp
    linarith

/-- Every real inner product space is $p$-uniformly smooth for every `1 < p ≤ 2`. -/
theorem InnerProductSpace.isPUniformlySmooth {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    NormedSpace.IsPUniformlySmooth H p :=
  ⟨1, InnerProductSpace.isPUniformlySmoothWith hp1 hp2⟩

namespace NormedSpace

/-- Negative sharpness witness: `Fin 2 → ℝ` with the supremum norm is not $q$-uniformly convex
for any exponent `q : ℝ`. -/
theorem not_isQUniformlyConvex_pi_fin_two (q : ℝ) : ¬ IsQUniformlyConvex (Fin 2 → ℝ) q := by
  intro h
  have huc : UniformConvexSpace (Fin 2 → ℝ) := h.uniformConvexSpace
  obtain ⟨δ, hδ, hball⟩ := UniformConvexSpace.uniform_convex (E := Fin 2 → ℝ) zero_lt_one
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by
    rw [Pi.norm_def]
    have h1 : (Finset.univ.sup fun i : Fin 2 ↦ ‖y i‖₊) = (1 : NNReal) := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [y]
      · exact le_trans (by simp [y])
          (Finset.le_sup (f := fun i : Fin 2 ↦ ‖y i‖₊) (Finset.mem_univ 0))
    simp [h1]
  have hsub : 1 ≤ ‖x - y‖ := by
    have h1 : (1 : ℝ) = ‖(x - y) 1‖ := by simp [x, y]
    rw [h1]
    exact norm_le_pi_norm (x - y) 1
  have hadd : 2 ≤ ‖x + y‖ := by
    have h0 : (2 : ℝ) = ‖(x + y) 0‖ := by simp [x, y]; norm_num
    rw [h0]
    exact norm_le_pi_norm (x + y) 0
  have hle := hball hx hy hsub
  linarith

/-- Negative sharpness witness: `Fin 2 → ℝ` with the supremum norm is not $p$-uniformly smooth
for any exponent `1 < p`. -/
theorem not_isPUniformlySmooth_pi_fin_two {p : ℝ} (hp : 1 < p) :
    ¬ IsPUniformlySmooth (Fin 2 → ℝ) p := by
  intro h
  exact not_isUniformlySmooth_pi_fin_two (h.isUniformlySmooth hp)

end NormedSpace

end Witnesses
