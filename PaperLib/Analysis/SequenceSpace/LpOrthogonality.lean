/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.Dual

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Birkhoff--James Orthogonality and Strict Norm Inclusion in `lp` Spaces

This module establishes the signed conjugate-power map on `RCLike` scalars and `lp` sequence
spaces, proves James's (1947) characterization of Birkhoff--James orthogonality in `ℓᵖ(ι, 𝕜)` for
`1 < p < ∞` over arbitrary index types `ι` and `𝕜 ∈ {ℝ, ℂ}`, and characterizes equality of norms
under strict exponent inclusions `ℓ^{p₁} ↪ ℓ^{p₂}` (`0 < p₁ < p₂ ≤ ∞`) in terms of singleton
supports.

## Main declarations

* `RCLike.conjPow`: signed conjugate power `‖α‖ ^ (s - 1) * star α`, with algebraic, norm,
  composition, and real-specialization APIs (`RCLike.conjPow_def`, `RCLike.conjPow_mul`,
  `RCLike.norm_conjPow`, `RCLike.conjPow_mul_self`, `RCLike.conjPow_conjPow`,
  `RCLike.conjPow_of_real_nonneg`).
* `Memℓp.conjPow`, `lp.conjPowMap`: nonlinear duality map `ℓᵖ(ι, 𝕜) → ℓ^q(ι, 𝕜)` for conjugate
  exponents `1 < p < ∞`, with norm and pairing identities (`lp.norm_conjPowMap`,
  `lp.tsum_conjPowMap_mul_self`, `lp.summable_conjPowMap_mul`, `lp.dualEquiv_conjPowMap`).
* `lp.isBirkhoffOrthogonal_iff`: James's Birkhoff--James orthogonality criterion in `ℓᵖ(ι, 𝕜)`.
* `lp.norm_lt_norm_of_exponent_lt`, `lp.norm_eq_norm_of_exponent_lt_iff`,
  `lp.norm_eq_norm_of_exponent_lt_iff_single`: strict norm decay and singleton-support
  characterization of norm equality for `0 < p₁ < p₂ ≤ ∞`.
* `lp.exists_exponent_lt_norm_lt`, `lp.exists_isBirkhoffOrthogonal_lp_and_not_symm`: nontrivial
  witnesses for strict exponent norm decay and asymmetry of Birkhoff--James orthogonality in `ℓ³`.

## References

* Raymond Cheng, Christopher Felder, *On the geometry of the multiplier space of $\ell_A^p$*,
  arXiv:2111.02558 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

/-! ### Section 1: Signed conjugate power on `RCLike` scalars -/

namespace RCLike

section ConjPow

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Signed conjugate power `((‖α‖ ^ (s - 1) : ℝ) : 𝕜) * star α` in an `RCLike` scalar field. -/
def conjPow (s : ℝ) (α : 𝕜) : 𝕜 :=
  ((‖α‖ ^ (s - 1) : ℝ) : 𝕜) * star α

/-- Defining functional identity for `RCLike.conjPow`. -/
theorem conjPow_def (s : ℝ) :
    conjPow (𝕜 := 𝕜) s = fun α ↦ ((‖α‖ ^ (s - 1) : ℝ) : 𝕜) * star α := by
  rfl

/-- Explicit expansion of `RCLike.conjPow s α` as a real power times the conjugate. -/
theorem conjPow_eq_rpow_mul_conj {s : ℝ} (α : 𝕜) :
    conjPow s α = ((‖α‖ ^ (s - 1) : ℝ) : 𝕜) * star α := by
  rfl

@[simp]
theorem conjPow_zero (s : ℝ) : conjPow s (0 : 𝕜) = 0 := by
  rw [conjPow_eq_rpow_mul_conj, star_zero, mul_zero]

@[simp]
theorem conjPow_one (s : ℝ) : conjPow s (1 : 𝕜) = 1 := by
  rw [conjPow_eq_rpow_mul_conj, norm_one, Real.one_rpow, RCLike.ofReal_one, star_one, mul_one]

@[simp]
theorem conjPow_one_exponent (α : 𝕜) : conjPow 1 α = star α := by
  rw [conjPow_eq_rpow_mul_conj, sub_self, Real.rpow_zero, RCLike.ofReal_one, one_mul]

@[simp]
theorem conjPow_eq_zero_iff {s : ℝ} {α : 𝕜} : conjPow s α = 0 ↔ α = 0 := by
  constructor
  · intro h
    by_contra hα
    have hnorm : 0 < ‖α‖ := norm_pos_iff.mpr hα
    have hpow : ((‖α‖ ^ (s - 1) : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hnorm (s - 1)).ne'
    have hstar : star α ≠ 0 := star_ne_zero.mpr hα
    exact mul_ne_zero hpow hstar (by simpa [conjPow_eq_rpow_mul_conj] using h)
  · rintro rfl
    exact conjPow_zero s

@[simp]
theorem conjPow_neg (s : ℝ) (α : 𝕜) : conjPow s (-α) = -conjPow s α := by
  rw [conjPow_eq_rpow_mul_conj, norm_neg, star_neg, mul_neg, conjPow_eq_rpow_mul_conj]

@[simp]
theorem conjPow_star (s : ℝ) (α : 𝕜) :
    conjPow s (starRingEnd 𝕜 α) = starRingEnd 𝕜 (conjPow s α) := by
  rw [conjPow_eq_rpow_mul_conj, conjPow_eq_rpow_mul_conj, ← RCLike.star_def, norm_star,
    RCLike.star_def, map_mul, RCLike.conj_ofReal, mul_comm]

@[simp]
theorem conjPow_mul (s : ℝ) (α β : 𝕜) : conjPow s (α * β) = conjPow s α * conjPow s β := by
  rw [conjPow_eq_rpow_mul_conj, norm_mul, Real.mul_rpow (norm_nonneg α) (norm_nonneg β),
    RCLike.ofReal_mul, star_mul, mul_comm (star β) (star α), conjPow_eq_rpow_mul_conj,
    conjPow_eq_rpow_mul_conj]
  ring

@[simp]
theorem conjPow_pow (s : ℝ) (α : 𝕜) (n : ℕ) : conjPow s (α ^ n) = conjPow s α ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, conjPow_mul, ih, pow_succ]

@[simp]
theorem norm_conjPow {s : ℝ} (hs : 0 < s) (α : 𝕜) : ‖conjPow s α‖ = ‖α‖ ^ s := by
  rcases eq_or_ne α 0 with rfl | hα
  · rw [conjPow_zero, norm_zero, Real.zero_rpow hs.ne']
  · have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    rw [conjPow_eq_rpow_mul_conj, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _), norm_star,
      ← Real.rpow_add_one hpos.ne' (s - 1), sub_add_cancel]

@[simp]
theorem conjPow_mul_self {s : ℝ} (hs : 0 ≤ s) (α : 𝕜) :
    conjPow s α * α = ((‖α‖ ^ (s + 1) : ℝ) : 𝕜) := by
  rcases eq_or_ne α 0 with rfl | hα
  · rw [conjPow_zero, zero_mul, norm_zero, Real.zero_rpow (by linarith), RCLike.ofReal_zero]
  · have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    rw [conjPow_eq_rpow_mul_conj, mul_assoc, RCLike.star_def, RCLike.conj_mul,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, ← Real.rpow_natCast ‖α‖ 2,
      ← Real.rpow_add hpos]
    congr 2
    norm_num
    ring

@[simp]
theorem self_mul_conjPow {s : ℝ} (hs : 0 ≤ s) (α : 𝕜) :
    α * conjPow s α = ((‖α‖ ^ (s + 1) : ℝ) : 𝕜) := by
  rw [mul_comm, conjPow_mul_self hs]

/-- Iterated conjugate-power composition identity holding unconditionally for all exponents. -/
theorem conjPow_conjPow_eq (s t : ℝ) (α : 𝕜) :
    conjPow t (conjPow s α) = ((‖α‖ ^ (s * t - 1) : ℝ) : 𝕜) * α := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    have hnorm : ‖conjPow s α‖ = ‖α‖ ^ s := by
      rw [conjPow_eq_rpow_mul_conj, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (Real.rpow_nonneg hpos.le _), norm_star,
        ← Real.rpow_add_one hpos.ne' (s - 1), sub_add_cancel]
    have hstar : star (conjPow s α) = α * ((‖α‖ ^ (s - 1) : ℝ) : 𝕜) := by
      rw [conjPow_eq_rpow_mul_conj, star_mul, star_star, RCLike.star_def, RCLike.conj_ofReal]
    rw [conjPow_eq_rpow_mul_conj, hnorm, hstar, ← Real.rpow_mul hpos.le, mul_comm α _,
      ← mul_assoc, ← RCLike.ofReal_mul, ← Real.rpow_add hpos,
      show s * (t - 1) + (s - 1) = s * t - 1 by ring]

@[simp]
theorem conjPow_conjPow {s t : ℝ} (hst : s * t = 1) (α : 𝕜) :
    conjPow t (conjPow s α) = α := by
  rw [conjPow_conjPow_eq, hst, sub_self, Real.rpow_zero, RCLike.ofReal_one, one_mul]

@[simp]
theorem conjPow_of_real_nonneg {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    conjPow s (x : 𝕜) = ((x ^ s : ℝ) : 𝕜) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [RCLike.ofReal_zero, conjPow_zero, Real.zero_rpow hs.ne', RCLike.ofReal_zero]
  · rw [conjPow_eq_rpow_mul_conj, RCLike.norm_of_nonneg hx, RCLike.star_def, RCLike.conj_ofReal,
      ← RCLike.ofReal_mul, ← Real.rpow_add_one hxpos.ne' (s - 1), sub_add_cancel]

/-- Real specialization of `RCLike.conjPow` for strictly positive real inputs and any exponent. -/
theorem conjPow_of_real_pos {s x : ℝ} (hx : 0 < x) :
    conjPow s (x : 𝕜) = ((x ^ s : ℝ) : 𝕜) := by
  rw [conjPow_eq_rpow_mul_conj, RCLike.norm_of_nonneg hx.le, RCLike.star_def, RCLike.conj_ofReal,
    ← RCLike.ofReal_mul, ← Real.rpow_add_one hx.ne' (s - 1), sub_add_cancel]

end ConjPow

end RCLike

/-! ### Section 2: `lp` conjugate-power map and James's orthogonality criterion -/

section MemLpConjPow

/-- If `f` lies in `ℓᵖ(ι, 𝕜)` with `1 < p < ∞` and `q` is Hölder conjugate to `p`, then
`i ↦ RCLike.conjPow (p.toReal - 1) (f i)` lies in `ℓ^q(ι, 𝕜)`. -/
theorem Memℓp.conjPow {ι 𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) {f : ι → 𝕜} (hf : Memℓp f p) :
    Memℓp (fun i ↦ RCLike.conjPow (p.toReal - 1) (f i)) q := by
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hp1
  rw [memℓp_gen_iff hpq.symm.pos]
  have hterm : ∀ i, ‖RCLike.conjPow (p.toReal - 1) (f i)‖ ^ q.toReal = ‖f i‖ ^ p.toReal := by
    intro i
    rw [RCLike.norm_conjPow (sub_pos.mpr hp1), ← Real.rpow_mul (norm_nonneg _),
      hpq.sub_one_mul_conj]
  simpa only [hterm] using hf.summable hpq.pos

end MemLpConjPow

namespace lp

section ConjPowMap

variable {ι 𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- For Hölder conjugate exponents `1 < p, q < ∞`, the nonlinear duality map
`ℓᵖ(ι, 𝕜) → ℓ^q(ι, 𝕜)` sending `f` to `i ↦ RCLike.conjPow (p.toReal - 1) (f i)`. -/
def conjPowMap (hp1 : 1 < p.toReal) (_hp_top : p ≠ ∞) (f : lp (fun _ : ι ↦ 𝕜) p) :
    lp (fun _ : ι ↦ 𝕜) q :=
  ⟨fun i ↦ RCLike.conjPow (p.toReal - 1) (f i), (lp.memℓp f).conjPow hp1⟩

/-- Defining formula for `lp.conjPowMap`. -/
theorem conjPowMap_def (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : lp (fun _ : ι ↦ 𝕜) p) :
    conjPowMap (q := q) hp1 hp_top f =
      ⟨fun i ↦ RCLike.conjPow (p.toReal - 1) (f i), (lp.memℓp f).conjPow hp1⟩ := by
  rfl

@[simp]
theorem coeFn_conjPowMap (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : lp (fun _ : ι ↦ 𝕜) p) :
    ⇑(conjPowMap (q := q) hp1 hp_top f) = fun i ↦ RCLike.conjPow (p.toReal - 1) (f i) := by
  rfl

@[simp]
theorem conjPowMap_apply (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : lp (fun _ : ι ↦ 𝕜) p)
    (i : ι) : conjPowMap (q := q) hp1 hp_top f i = RCLike.conjPow (p.toReal - 1) (f i) := by
  rfl

@[simp]
theorem conjPowMap_zero (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) :
    conjPowMap (q := q) hp1 hp_top (0 : lp (fun _ : ι ↦ 𝕜) p) = 0 := by
  ext i
  simp

@[simp]
theorem conjPowMap_neg (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : lp (fun _ : ι ↦ 𝕜) p) :
    conjPowMap (q := q) hp1 hp_top (-f) = -conjPowMap (q := q) hp1 hp_top f := by
  ext i
  simp only [conjPowMap_apply, FunLike.coe_neg, Pi.neg_apply, RCLike.conjPow_neg]

@[simp]
theorem conjPowMap_smul (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (c : 𝕜)
    (f : lp (fun _ : ι ↦ 𝕜) p) :
    conjPowMap (q := q) hp1 hp_top (c • f) =
      RCLike.conjPow (p.toReal - 1) c • conjPowMap (q := q) hp1 hp_top f := by
  ext i
  simp only [conjPowMap_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RCLike.conjPow_mul]

@[simp]
theorem norm_conjPowMap (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : lp (fun _ : ι ↦ 𝕜) p) :
    ‖conjPowMap (q := q) hp1 hp_top f‖ = ‖f‖ ^ (p.toReal - 1) := by
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hp1
  have hsum : ‖conjPowMap (q := q) hp1 hp_top f‖ ^ q.toReal = ‖f‖ ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hpq.symm.pos, lp.norm_rpow_eq_tsum hpq.pos]
    refine tsum_congr fun i ↦ ?_
    rw [conjPowMap_apply, RCLike.norm_conjPow (sub_pos.mpr hp1), ← Real.rpow_mul (norm_nonneg _),
      hpq.sub_one_mul_conj]
  have hexp : p.toReal * (1 / q.toReal) = p.toReal - 1 := by
    conv_lhs => rw [← hpq.sub_one_mul_conj]
    rw [mul_assoc, mul_one_div_cancel hpq.symm.pos.ne', mul_one]
  calc ‖conjPowMap (q := q) hp1 hp_top f‖
      = (‖conjPowMap (q := q) hp1 hp_top f‖ ^ q.toReal) ^ (1 / q.toReal) := by
          rw [← Real.rpow_mul (lp.norm_nonneg' (conjPowMap (q := q) hp1 hp_top f)),
            mul_one_div_cancel hpq.symm.pos.ne', Real.rpow_one]
    _ = (‖f‖ ^ p.toReal) ^ (1 / q.toReal) := by rw [hsum]
    _ = ‖f‖ ^ (p.toReal - 1) := by
          rw [← Real.rpow_mul (lp.norm_nonneg' f), hexp]

/-- Iterating `lp.conjPowMap` with the conjugate exponent recovers `f`. -/
theorem conjPowMap_conjPowMap (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞)
    (hq1 : 1 < q.toReal) (hq_top : q ≠ ∞) (f : lp (fun _ : ι ↦ 𝕜) p) :
    conjPowMap (p := q) (q := p) hq1 hq_top (conjPowMap (q := q) hp1 hp_top f) = f := by
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hp1
  have hmul : (p.toReal - 1) * (q.toReal - 1) = 1 := by
    have hinv : p.toReal⁻¹ + q.toReal⁻¹ = 1 := hpq.inv_add_inv_eq_one
    have hp0 : p.toReal ≠ 0 := hpq.pos.ne'
    have hq0 : q.toReal ≠ 0 := hpq.symm.pos.ne'
    field_simp at hinv
    linarith
  ext i
  exact RCLike.conjPow_conjPow hmul (f i)

/-- Norm-power pairing identity: `∑' i, conjPowMap f i * f i = ‖f‖ ^ p`. -/
theorem tsum_conjPowMap_mul_self (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞)
    (f : lp (fun _ : ι ↦ 𝕜) p) :
    ∑' i : ι, conjPowMap (q := q) hp1 hp_top f i * f i = ((‖f‖ ^ p.toReal : ℝ) : 𝕜) := by
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1
  have hterm : ∀ i : ι, conjPowMap (q := q) hp1 hp_top f i * f i =
      RCLike.ofRealCLM (‖f i‖ ^ p.toReal) := by
    intro i
    rw [conjPowMap_apply, RCLike.conjPow_mul_self (sub_pos.mpr hp1).le, sub_add_cancel]
    rfl
  simp_rw [hterm]
  exact ((lp.hasSum_norm hp_pos f).map RCLike.ofRealCLM RCLike.ofRealCLM.continuous).tsum_eq

/-- Evaluation of `lp.dualEquiv` at `lp.conjPowMap` as a coordinate series. -/
theorem dualEquiv_conjPowMap [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f g : lp (fun _ : ι ↦ 𝕜) p) :
    lp.dualEquiv 𝕜 ι q p hp_top (conjPowMap (q := q) hp1 hp_top f) g =
      ∑' i : ι, RCLike.conjPow (p.toReal - 1) (f i) * g i := by
  rw [lp.dualEquiv_apply]
  rfl

end ConjPowMap

section SummableAndBirkhoff

variable {ι 𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For `1 < p < ∞` and any `f g : lp (fun _ : ι ↦ 𝕜) p`, the conjugate-power pairing series
`i ↦ RCLike.conjPow (p.toReal - 1) (f i) * g i` is summable. -/
theorem summable_conjPowMap_mul (hp1 : 1 < p.toReal) (_hp_top : p ≠ ∞)
    (f g : lp (fun _ : ι ↦ 𝕜) p) :
    Summable fun i : ι ↦ RCLike.conjPow (p.toReal - 1) (f i) * g i := by
  let q := ENNReal.conjExponent p
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hp1
  have hf_mem : Memℓp (fun i ↦ RCLike.conjPow (p.toReal - 1) (f i)) q := (lp.memℓp f).conjPow hp1
  have hnorm : Summable fun i : ι ↦ ‖RCLike.conjPow (p.toReal - 1) (f i) * g i‖ := by
    simpa only [norm_mul, lp.coe_mk] using
      lp.summable_mul hpq.symm ⟨_, hf_mem⟩ g
  exact hnorm.of_norm

/-- Hölder bound for the conjugate-power pairing series on `lp (fun _ : ι ↦ 𝕜) p`. -/
theorem norm_tsum_conjPow_mul_le (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞)
    (f g : lp (fun _ : ι ↦ 𝕜) p) :
    ‖∑' i : ι, RCLike.conjPow (p.toReal - 1) (f i) * g i‖ ≤ ‖f‖ ^ (p.toReal - 1) * ‖g‖ := by
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : q.HolderConjugate p := (inferInstance : p.HolderConjugate q).symm
  let φ := conjPowMap (q := q) hp1 hp_top f
  let ψ := lp.dualEquiv 𝕜 ι q p hp_top φ
  have hψg : ψ g = ∑' i : ι, RCLike.conjPow (p.toReal - 1) (f i) * g i := by
    dsimp only [ψ, φ]
    rw [lp.dualEquiv_apply]
    rfl
  calc ‖∑' i : ι, RCLike.conjPow (p.toReal - 1) (f i) * g i‖
      = ‖ψ g‖ := by rw [hψg]
    _ ≤ ‖ψ‖ * ‖g‖ := ψ.le_opNorm g
    _ = ‖φ‖ * ‖g‖ := by rw [(lp.dualEquiv 𝕜 ι q p hp_top).norm_map φ]
    _ = ‖f‖ ^ (p.toReal - 1) * ‖g‖ := by rw [norm_conjPowMap (q := q) hp1 hp_top f]

/-- Directional derivative limit at `t = 0⁺` for `t ↦ ‖a + t • b‖ ^ r` with `1 < r`. -/
private lemma tendsto_rpow_norm_add_smul_sub_div {r : ℝ} (hr : 1 < r) (a b : 𝕜) :
    Tendsto (fun t : ℝ ↦ (‖a + t • b‖ ^ r - ‖a‖ ^ r) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (r * RCLike.re (RCLike.conjPow (r - 1) a * b))) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hzero : r * RCLike.re (RCLike.conjPow (r - 1) (0 : 𝕜) * b) = 0 := by simp
    rw [hzero]
    have hcongr : (fun t : ℝ ↦ (‖(0 : 𝕜) + t • b‖ ^ r - ‖(0 : 𝕜)‖ ^ r) / t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ t ^ (r - 1) * ‖b‖ ^ r := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h0 : ‖(0 : 𝕜)‖ = 0 := _root_.norm_zero
      rw [zero_add, h0, Real.zero_rpow (zero_lt_one.trans hr).ne', sub_zero,
        norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg b),
        mul_div_right_comm, ← Real.rpow_sub_one ht.ne']
    refine Filter.Tendsto.congr' hcongr.symm ?_
    have hpow : Tendsto (fun t : ℝ ↦ t ^ (r - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ (r - 1))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_id.rpow_const (Or.inr (sub_pos.mpr hr).le)).tendsto
    simpa [Real.zero_rpow (sub_pos.mpr hr).ne'] using hpow.mul tendsto_const_nhds
  · let Q : ℝ → ℝ := fun t ↦ ‖a‖ ^ 2 + 2 * RCLike.re (star a * b) * t + ‖b‖ ^ 2 * t ^ 2
    have hQ_eq : ∀ t : ℝ, ‖a + t • b‖ ^ 2 = Q t := by
      intro t
      have hre : RCLike.re (a * star ((t : 𝕜) * b)) = t * RCLike.re (star a * b) := by
        rw [star_mul, RCLike.star_def, RCLike.conj_ofReal, ← mul_assoc,
          mul_comm (a * starRingEnd 𝕜 b) (t : 𝕜), RCLike.re_ofReal_mul]
        congr 1
        rw [← RCLike.conj_re (a * starRingEnd 𝕜 b), map_mul, starRingEnd_self_apply, mul_comm,
          ← RCLike.star_def]
      rw [← RCLike.normSq_eq_def', RCLike.real_smul_eq_coe_mul, RCLike.normSq_add,
        RCLike.normSq_mul, RCLike.normSq_eq_def', RCLike.normSq_eq_def', RCLike.normSq_eq_def',
        RCLike.norm_ofReal, sq_abs, ← RCLike.star_def, hre]
      dsimp only [Q]
      ring
    have hQ_rpow : ∀ t : ℝ, ‖a + t • b‖ ^ r = (Q t) ^ (r / 2) := by
      intro t
      rw [← hQ_eq t, ← Real.rpow_natCast ‖a + t • b‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      ring
    have hQ_deriv : HasDerivAt Q (2 * RCLike.re (star a * b)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * RCLike.re (star a * b) * t)
          (2 * RCLike.re (star a * b)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * RCLike.re (star a * b))
      have h1 : HasDerivAt (fun t : ℝ ↦ ‖a‖ ^ 2 + 2 * RCLike.re (star a * b) * t)
          (2 * RCLike.re (star a * b)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (‖a‖ ^ 2)).fun_add hlin
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
        have hm := (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
        simpa [sq] using hm
      have h2 : HasDerivAt (fun t : ℝ ↦ ‖b‖ ^ 2 * t ^ 2) 0 0 := by
        simpa using hsq.const_mul (‖b‖ ^ 2)
      have h12 := h1.fun_add h2
      simpa only [Q, add_zero] using h12
    have hQ0_pos : 0 < Q 0 := by
      dsimp only [Q]
      simpa using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)
    have hderiv : HasDerivAt (fun t : ℝ ↦ (Q t) ^ (r / 2))
        (r * RCLike.re (RCLike.conjPow (r - 1) a * b)) 0 := by
      have hcomp := hQ_deriv.rpow_const (p := r / 2) (Or.inl hQ0_pos.ne')
      convert hcomp using 1
      have hQ0 : Q 0 = ‖a‖ ^ 2 := by simp [Q]
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [hQ0, ← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_mul ha_pos.le,
        RCLike.conjPow_eq_rpow_mul_conj, mul_assoc, RCLike.re_ofReal_mul]
      have hexp : ((2 : ℕ) : ℝ) * (r / 2 - 1) = r - 1 - 1 := by norm_num; ring
      rw [hexp]
      ring
    have hslope := hderiv.tendsto_slope_zero_right
    have hslope' : Tendsto (fun t : ℝ ↦ t⁻¹ * (Q t ^ (r / 2) - Q 0 ^ (r / 2))) (𝓝[>] (0 : ℝ))
        (𝓝 (r * RCLike.re (RCLike.conjPow (r - 1) a * b))) := by
      simpa only [smul_eq_mul, zero_add] using hslope
    simpa only [← div_eq_inv_mul, ← hQ_rpow, zero_smul, add_zero] using hslope'

/-- Uniform mean-value domination bound for difference quotients of `t ↦ ‖a + t • b‖ ^ r` on
`(0, 1]` when `1 < r`. -/
private lemma norm_rpow_norm_add_smul_sub_div_le {r : ℝ} (hr : 1 < r) (a b : 𝕜) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖(‖a + t • b‖ ^ r - ‖a‖ ^ r) / t‖ ≤ r * (‖a‖ + ‖b‖) ^ (r - 1) * ‖b‖ := by
  let s : Set ℝ := Set.Icc 0 (‖a‖ + ‖b‖)
  have hs : Convex ℝ s := convex_Icc _ _
  have hxa : ‖a‖ ∈ s := ⟨norm_nonneg a, le_add_of_nonneg_right (norm_nonneg b)⟩
  have hxb : ‖a + t • b‖ ∈ s := by
    refine ⟨norm_nonneg _, (norm_add_le a (t • b)).trans ?_⟩
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg b) ht1) ‖a‖
  have hmvt : ‖‖a + t • b‖ ^ r - ‖a‖ ^ r‖ ≤
      (r * (‖a‖ + ‖b‖) ^ (r - 1)) * ‖‖a + t • b‖ - ‖a‖‖ := by
    refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hr.le)).hasDerivWithinAt)
      (fun x hx ↦ ?_) hxa hxb
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.mpr hr.le)) (by linarith)
  have hnorm_diff : ‖‖a + t • b‖ - ‖a‖‖ ≤ t * ‖b‖ := by
    rw [Real.norm_eq_abs]
    calc |‖a + t • b‖ - ‖a‖| ≤ ‖(a + t • b) - a‖ := abs_norm_sub_norm_le _ _
      _ = t * ‖b‖ := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
  have hle : ‖‖a + t • b‖ ^ r - ‖a‖ ^ r‖ ≤ (r * (‖a‖ + ‖b‖) ^ (r - 1) * ‖b‖) * t :=
    calc ‖‖a + t • b‖ ^ r - ‖a‖ ^ r‖
        ≤ (r * (‖a‖ + ‖b‖) ^ (r - 1)) * (t * ‖b‖) :=
          hmvt.trans (mul_le_mul_of_nonneg_left hnorm_diff (by positivity))
      _ = (r * (‖a‖ + ‖b‖) ^ (r - 1) * ‖b‖) * t := by ring
  rw [norm_div, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
  exact hle

/-- **James's (1947) Birkhoff--James orthogonality criterion in `ℓᵖ`**: for `1 < p < ∞` over an
arbitrary index type `ι` and `𝕜 ∈ {ℝ, ℂ}`, `f` is Birkhoff--James orthogonal to `g` in `ℓᵖ(ι, 𝕜)`
if and only if `∑' i : ι, RCLike.conjPow (p.toReal - 1) (f i) * g i = 0`. -/
theorem isBirkhoffOrthogonal_iff (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞)
    (f g : lp (fun _ : ι ↦ 𝕜) p) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 f g ↔
      ∑' i : ι, RCLike.conjPow (p.toReal - 1) (f i) * g i = 0 := by
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp1
  constructor
  · intro horth
    let L : 𝕜 := ∑' i : ι, RCLike.conjPow (p.toReal - 1) (f i) * g i
    let u : 𝕜 := -star L
    let h : ι → 𝕜 := fun i ↦ u * g i
    let F : ℝ → ι → ℝ := fun t i ↦ (‖f i + t • h i‖ ^ p.toReal - ‖f i‖ ^ p.toReal) / t
    let G : ι → ℝ := fun i ↦ p.toReal * RCLike.re (RCLike.conjPow (p.toReal - 1) (f i) * h i)
    let bound : ι → ℝ := fun i ↦ p.toReal * (‖f i‖ + ‖h i‖) ^ (p.toReal - 1) * ‖h i‖
    have h_sum_bound : Summable bound := by
      let q := ENNReal.conjExponent p
      have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hp1
      have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
      let v : lp (fun _ : ι ↦ ℝ) p := lp.toNorm f + lp.toNorm (u • g)
      have hv_nonneg : ∀ i, 0 ≤ v i := fun i ↦ by
        change 0 ≤ ‖f i‖ + ‖u * g i‖
        positivity
      let vPow : lp (fun _ : ι ↦ ℝ) q := conjPowMap (q := q) hp1 hp_top v
      have hvPow_val : ∀ i, vPow i = (‖f i‖ + ‖h i‖) ^ (p.toReal - 1) := by
        intro i
        have hc : vPow i = RCLike.conjPow (p.toReal - 1) (v i) := conjPowMap_apply hp1 hp_top v i
        have hcr : RCLike.conjPow (p.toReal - 1) (v i) = (v i) ^ (p.toReal - 1) := by
          simpa using RCLike.conjPow_of_real_nonneg (𝕜 := ℝ) (sub_pos.mpr hp1) (hv_nonneg i)
        have hv_val : v i = ‖f i‖ + ‖u * g i‖ := rfl
        rw [hc, hcr, hv_val]
      have hsumm : Summable fun i : ι ↦ (‖f i‖ + ‖h i‖) ^ (p.toReal - 1) * ‖h i‖ := by
        have hs := lp.summable_mul hpq.symm vPow (lp.toNorm (u • g))
        refine Summable.congr hs fun i ↦ ?_
        rw [hvPow_val i, Real.norm_of_nonneg (by positivity)]
        change (‖f i‖ + ‖h i‖) ^ (p.toReal - 1) * ‖‖u * g i‖‖ = _
        rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa [bound, mul_assoc] using hsumm.mul_left p.toReal
    have h_lim : ∀ i : ι, Tendsto (F · i) (𝓝[>] (0 : ℝ)) (𝓝 (G i)) :=
      fun i ↦ tendsto_rpow_norm_add_smul_sub_div hp1 (f i) (h i)
    have h_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : ι, ‖F t i‖ ≤ bound i := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht i
      exact norm_rpow_norm_add_smul_sub_div_le hp1 (f i) (h i) ht.1 ht.2
    have h_tendsto : Tendsto (fun t ↦ ∑' i : ι, F t i) (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ι, G i)) :=
      tendsto_tsum_of_dominated_convergence h_sum_bound h_lim h_bound
    have h_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ∑' i : ι, F t i := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hle_norm : ‖f‖ ^ p.toReal ≤ ‖f + ((t : 𝕜) * u) • g‖ ^ p.toReal :=
        Real.rpow_le_rpow (norm_nonneg f)
          ((NormedSpace.isBirkhoffOrthogonal_def.mp horth) ((t : 𝕜) * u)) hp_pos.le
      have hf_sum : Summable fun i : ι ↦ ‖f i‖ ^ p.toReal := (lp.memℓp f).summable hp_pos
      have hfg_sum : Summable fun i : ι ↦ ‖f i + t • h i‖ ^ p.toReal := by
        have hmem := (lp.memℓp (f + ((t : 𝕜) * u) • g)).summable hp_pos
        refine hmem.congr fun i ↦ ?_
        rw [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp [h, RCLike.real_smul_eq_coe_mul, mul_assoc]
      rw [lp.norm_rpow_eq_tsum hp_pos f, lp.norm_rpow_eq_tsum hp_pos (f + ((t : 𝕜) * u) • g)]
        at hle_norm
      have hfg_eq : ∑' i : ι, ‖(f + ((t : 𝕜) * u) • g) i‖ ^ p.toReal =
          ∑' i : ι, ‖f i + t • h i‖ ^ p.toReal := by
        refine tsum_congr fun i ↦ ?_
        rw [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp [h, RCLike.real_smul_eq_coe_mul, mul_assoc]
      rw [hfg_eq] at hle_norm
      have htsum_eq : ∑' i : ι, F t i =
          (∑' i : ι, ‖f i + t • h i‖ ^ p.toReal - ∑' i : ι, ‖f i‖ ^ p.toReal) / t := by
        simp_rw [F, div_eq_mul_inv]
        rw [tsum_mul_right, hfg_sum.tsum_sub hf_sum]
      rw [htsum_eq]
      exact div_nonneg (sub_nonneg.mpr hle_norm) ht.le
    have hG_nonneg : 0 ≤ ∑' i : ι, G i := ge_of_tendsto h_tendsto h_nonneg
    have hL_sum : Summable fun i : ι ↦ RCLike.conjPow (p.toReal - 1) (f i) * g i :=
      summable_conjPowMap_mul hp1 hp_top f g
    have hG_eq : ∑' i : ι, G i = -(p.toReal * ‖L‖ ^ 2) := by
      have hmul_sum : Summable fun i : ι ↦
          u * (RCLike.conjPow (p.toReal - 1) (f i) * g i) := hL_sum.mul_left u
      have hG_rew : ∀ i : ι, G i =
          p.toReal * RCLike.reCLM (u * (RCLike.conjPow (p.toReal - 1) (f i) * g i)) := by
        intro i
        dsimp only [G, h]
        rw [mul_left_comm]
        rfl
      simp_rw [hG_rew, tsum_mul_left]
      have hre_tsum :
          ∑' i : ι, RCLike.reCLM (u * (RCLike.conjPow (p.toReal - 1) (f i) * g i)) =
            RCLike.reCLM (∑' i : ι, u * (RCLike.conjPow (p.toReal - 1) (f i) * g i)) := by
        simpa only [Function.comp_def] using
          (hmul_sum.hasSum.map RCLike.reCLM RCLike.reCLM.continuous).tsum_eq
      rw [hre_tsum, tsum_mul_left]
      have huL : u * L = -((‖L‖ ^ 2 : ℝ) : 𝕜) := by
        dsimp only [u]
        rw [neg_mul, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
      rw [huL, map_neg, RCLike.reCLM_apply, RCLike.ofReal_re]
      ring
    rw [hG_eq] at hG_nonneg
    have hL_sq : ‖L‖ ^ 2 ≤ 0 := by nlinarith
    have hL_norm : ‖L‖ = 0 := by nlinarith [norm_nonneg L]
    exact norm_eq_zero.mp hL_norm
  · rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro hsum c
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    · have hle : ‖f‖ ^ p.toReal ≤ ‖f‖ ^ (p.toReal - 1) * ‖f + c • g‖ := by
        let q := ENNReal.conjExponent p
        have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
        have : q.HolderConjugate p := (inferInstance : p.HolderConjugate q).symm
        let φ := conjPowMap (q := q) hp1 hp_top f
        let ψ := lp.dualEquiv 𝕜 ι q p hp_top φ
        have hψf : ψ f = ((‖f‖ ^ p.toReal : ℝ) : 𝕜) := by
          dsimp only [ψ]
          rw [lp.dualEquiv_apply]
          exact tsum_conjPowMap_mul_self hp1 hp_top f
        have hψg : ψ g = 0 := by
          dsimp only [ψ, φ]
          rw [lp.dualEquiv_apply]
          exact hsum
        have hval : ψ (f + c • g) = ((‖f‖ ^ p.toReal : ℝ) : 𝕜) := by
          rw [map_add, map_smul, smul_eq_mul, hψf, hψg, mul_zero, add_zero]
        have hop := ψ.le_opNorm (f + c • g)
        rw [hval, RCLike.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg f) _),
          (lp.dualEquiv 𝕜 ι q p hp_top).norm_map φ, norm_conjPowMap hp1 hp_top f] at hop
        exact hop
      have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
      have hpow_pos : 0 < ‖f‖ ^ (p.toReal - 1) := Real.rpow_pos_of_pos hf_pos _
      have hsplit : ‖f‖ ^ p.toReal = ‖f‖ ^ (p.toReal - 1) * ‖f‖ := by
        rw [← Real.rpow_add_one hf_pos.ne' (p.toReal - 1), sub_add_cancel]
      rw [hsplit] at hle
      exact le_of_mul_le_mul_left hle hpow_pos

/-- Equivalent formulation of `lp.isBirkhoffOrthogonal_iff` in terms of `lp.conjPowMap`. -/
theorem isBirkhoffOrthogonal_iff_conjPowMap {q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f g : lp (fun _ : ι ↦ 𝕜) p) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 f g ↔
      ∑' i : ι, conjPowMap (q := q) hp1 hp_top f i * g i = 0 :=
  isBirkhoffOrthogonal_iff hp1 hp_top f g

/-- In `ℓ²(ι, 𝕜)`, Birkhoff--James orthogonality coincides with `∑' i, star (f i) * g i = 0`. -/
theorem isBirkhoffOrthogonal_two_iff (f g : lp (fun _ : ι ↦ 𝕜) 2) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 f g ↔ ∑' i : ι, star (f i) * g i = 0 := by
  have hp1 : (1 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by simp
  rw [isBirkhoffOrthogonal_iff hp1 hp_top f g]
  have hsub : (2 : ℝ≥0∞).toReal - 1 = 1 := by norm_num
  simp only [hsub, RCLike.conjPow_one_exponent]

end SummableAndBirkhoff

/-! ### Section 3: Strict exponent inclusion norm comparison -/

section StrictExponentInclusion

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- When `0 < p₁ < ∞` and `f : lp E p₁` is nonzero at two distinct coordinates, every individual
coordinate norm `‖f k‖` is strictly less than `‖f‖`. -/
private lemma norm_apply_lt_norm_of_not_subsingleton {p₁ : ℝ≥0∞} (hp₁ : 0 < p₁)
    (hp₁_top : p₁ ≠ ∞) {f : lp E p₁} (hf : ¬ {i : ι | f i ≠ 0}.Subsingleton) (k : ι) :
    ‖f k‖ < ‖f‖ := by
  classical
  have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁.ne' hp₁_top
  rw [Set.Subsingleton] at hf
  push Not at hf
  obtain ⟨i, hi, j, hj, hij⟩ := hf
  simp only [Set.mem_ofPred_eq] at hi hj
  let m : ι := if k = i then j else i
  have hmk : m ≠ k := by
    by_cases hki : k = i
    · simpa [m, hki] using hij.symm
    · simp [m, hki, Ne.symm hki]
  have hm : f m ≠ 0 := by
    by_cases hki : k = i
    · have hm_eq : m = j := by dsimp only [m]; split_ifs; rfl
      rwa [hm_eq]
    · have hm_eq : m = i := by dsimp only [m]; split_ifs; rfl
      rwa [hm_eq]
  have hm_pos : 0 < ‖f m‖ ^ p₁.toReal := Real.rpow_pos_of_pos (norm_pos_iff.mpr hm) _
  have hsum_pair : ‖f k‖ ^ p₁.toReal + ‖f m‖ ^ p₁.toReal =
      ∑ x ∈ ({k, m} : Finset ι), ‖f x‖ ^ p₁.toReal := by
    rw [Finset.sum_pair hmk.symm]
  have hlt_rpow : ‖f k‖ ^ p₁.toReal < ‖f‖ ^ p₁.toReal := by
    calc ‖f k‖ ^ p₁.toReal < ‖f k‖ ^ p₁.toReal + ‖f m‖ ^ p₁.toReal := by linarith
      _ = ∑ x ∈ ({k, m} : Finset ι), ‖f x‖ ^ p₁.toReal := hsum_pair
      _ ≤ ‖f‖ ^ p₁.toReal := lp.sum_rpow_le_norm_rpow hp₁_pos f {k, m}
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) (norm_nonneg' _) hp₁_pos).mp hlt_rpow

/-- **Strict exponent norm decay**: for `0 < p₁ < p₂ ≤ ∞`, if `f ∈ lp E p₁` has at least two
nonzero coordinates, then its `lp E p₂` norm is strictly smaller than its `lp E p₁` norm. -/
theorem norm_lt_norm_of_exponent_lt {p₁ p₂ : ℝ≥0∞} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    {f : lp E p₁} {g : lp E p₂} (hfg : ∀ i, g i = f i)
    (hf : ¬ {i : ι | f i ≠ 0}.Subsingleton) :
    ‖g‖ < ‖f‖ := by
  classical
  have hp₁_top : p₁ ≠ ∞ := (hp₁₂.trans_le le_top).ne
  have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁.ne' hp₁_top
  have hcoord_lt : ∀ k : ι, ‖f k‖ < ‖f‖ :=
    norm_apply_lt_norm_of_not_subsingleton hp₁ hp₁_top hf
  have hsub_copy := hf
  rw [Set.Subsingleton] at hsub_copy
  push Not at hsub_copy
  obtain ⟨i₀, hi₀, _, _, _⟩ := hsub_copy
  simp only [Set.mem_ofPred_eq] at hi₀
  have hf_pos : 0 < ‖f‖ := (norm_nonneg _).trans_lt (hcoord_lt i₀)
  rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
  · let S : Set ι := {k : ι | ‖f‖ / 2 ≤ ‖f k‖}
    have hS_fin : S.Finite := by
      have hsumm : Summable fun k : ι ↦ ‖f k‖ ^ p₁.toReal := (lp.memℓp f).summable hp₁_pos
      have hlim := hsumm.tendsto_cofinite_zero
      have hpos_half : 0 < (‖f‖ / 2) ^ p₁.toReal := Real.rpow_pos_of_pos (by positivity) _
      have hev := hlim.eventually_lt_const hpos_half
      rw [Filter.eventually_cofinite] at hev
      refine hev.subset fun k hk ↦ ?_
      simp only [Set.mem_ofPred_eq, not_lt]
      exact Real.rpow_le_rpow (by positivity) hk hp₁_pos.le
    rcases S.eq_empty_or_nonempty with hS_empty | hS_nonempty
    · have hle_half : ∀ k : ι, ‖f k‖ ≤ ‖f‖ / 2 := by
        intro k
        by_contra! hgt
        have hkS : k ∈ S := hgt.le
        rw [hS_empty] at hkS
        exact hkS
      have hg_le : ‖g‖ ≤ ‖f‖ / 2 :=
        lp.norm_le_of_forall_le (by positivity) fun k ↦ (hfg k).symm ▸ hle_half k
      exact hg_le.trans_lt (by linarith)
    · let T : Finset ι := hS_fin.toFinset
      have hT_ne : T.Nonempty := (Set.Finite.toFinset_nonempty hS_fin).mpr hS_nonempty
      obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := T.exists_max_image (fun k ↦ ‖f k‖) hT_ne
      have hk₀_le : ∀ k : ι, ‖f k‖ ≤ ‖f k₀‖ := by
        intro k
        by_cases hk : k ∈ T
        · exact hk₀_max k hk
        · have hkS : k ∉ S := by simpa [T] using hk
          have hk_lt : ‖f k‖ < ‖f‖ / 2 := by simpa [S] using hkS
          have hk₀S : k₀ ∈ S := (hS_fin.mem_toFinset).mp hk₀_mem
          exact hk_lt.le.trans hk₀S
      have hg_le : ‖g‖ ≤ ‖f k₀‖ :=
        lp.norm_le_of_forall_le (norm_nonneg _) fun k ↦ (hfg k).symm ▸ hk₀_le k
      exact hg_le.trans_lt (hcoord_lt k₀)
  · have hp₂_pos : 0 < p₂.toReal := ENNReal.toReal_pos (hp₁.trans hp₁₂).ne' hp₂_top
    have hp_lt : p₁.toReal < p₂.toReal := ENNReal.toReal_strict_mono hp₂_top hp₁₂
    have hle_norm : ‖g‖ ≤ ‖f‖ :=
      lp.norm_le_norm_of_exponent_le hp₁.ne' hp₁₂.le fun i ↦ (congrArg norm (hfg i)).le
    refine lt_of_le_of_ne hle_norm ?_
    intro heq
    let a : ι → ℝ := fun k ↦ ‖f k‖ / ‖f‖
    have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ div_nonneg (norm_nonneg _) hf_pos.le
    have ha_lt_one : ∀ k, a k < 1 := fun k ↦ (div_lt_one hf_pos).mpr (hcoord_lt k)
    have ha_i0_pos : 0 < a i₀ := div_pos (norm_pos_iff.mpr hi₀) hf_pos
    have h_le : ∀ k, a k ^ p₂.toReal ≤ a k ^ p₁.toReal := fun k ↦
      Real.rpow_le_rpow_of_exponent_ge' (ha_nonneg k) (ha_lt_one k).le hp₁_pos.le hp_lt.le
    have h_lt : a i₀ ^ p₂.toReal < a i₀ ^ p₁.toReal :=
      Real.rpow_lt_rpow_of_exponent_gt ha_i0_pos (ha_lt_one i₀) hp_lt
    have hsum₁ : Summable fun k ↦ a k ^ p₁.toReal := by
      have h := ((lp.memℓp f).summable hp₁_pos).mul_right ((‖f‖ ^ p₁.toReal)⁻¹)
      refine h.congr fun k ↦ ?_
      dsimp only [a]
      rw [Real.div_rpow (norm_nonneg _) hf_pos.le, div_eq_mul_inv]
    have hsum₂ : Summable fun k ↦ a k ^ p₂.toReal := by
      have h := ((lp.memℓp g).summable hp₂_pos).mul_right ((‖f‖ ^ p₂.toReal)⁻¹)
      refine h.congr fun k ↦ ?_
      dsimp only [a]
      rw [← hfg k, Real.div_rpow (norm_nonneg _) hf_pos.le, div_eq_mul_inv]
    have htsum_lt := hsum₂.tsum_lt_tsum h_le h_lt hsum₁
    have hval₁ : ∑' k, a k ^ p₁.toReal = 1 := by
      have hrew : (fun k ↦ a k ^ p₁.toReal) = fun k ↦ ‖f k‖ ^ p₁.toReal * (‖f‖ ^ p₁.toReal)⁻¹ := by
        ext k
        dsimp only [a]
        rw [Real.div_rpow (norm_nonneg _) hf_pos.le, div_eq_mul_inv]
      rw [hrew, tsum_mul_right, ← lp.norm_rpow_eq_tsum hp₁_pos f,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hf_pos _).ne']
    have hval₂ : ∑' k, a k ^ p₂.toReal = 1 := by
      have hrew : (fun k ↦ a k ^ p₂.toReal) = fun k ↦ ‖g k‖ ^ p₂.toReal * (‖f‖ ^ p₂.toReal)⁻¹ := by
        ext k
        dsimp only [a]
        rw [hfg k, Real.div_rpow (norm_nonneg _) hf_pos.le, div_eq_mul_inv]
      rw [hrew, tsum_mul_right, ← lp.norm_rpow_eq_tsum hp₂_pos g, heq,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hf_pos _).ne']
    rw [hval₁, hval₂] at htsum_lt
    exact lt_irrefl 1 htsum_lt

/-- **Equality of norms under strict exponent inclusion**: for `0 < p₁ < p₂ ≤ ∞` over an arbitrary
index type `ι`, two representations `f : lp E p₁` and `g : lp E p₂` of the same sequence satisfy
`‖g‖ = ‖f‖` if and only if `f` is nonzero on at most one coordinate (`{i | f i ≠ 0}.Subsingleton`).
-/
theorem norm_eq_norm_of_exponent_lt_iff {p₁ p₂ : ℝ≥0∞} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    {f : lp E p₁} {g : lp E p₂} (hfg : ∀ i, g i = f i) :
    ‖g‖ = ‖f‖ ↔ {i : ι | f i ≠ 0}.Subsingleton := by
  classical
  constructor
  · intro heq
    by_contra hnot
    exact (norm_lt_norm_of_exponent_lt hp₁ hp₁₂ hfg hnot).ne heq
  · intro hsub
    by_cases hne : ∃ i₀ : ι, f i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hne
      have hzero : ∀ j : ι, j ≠ i₀ → f j = 0 := by
        intro j hj
        by_contra hfj
        exact hj (hsub hfj hi₀)
      have hf_eq : f = lp.single p₁ i₀ (f i₀) := by
        ext j
        by_cases hj : j = i₀
        · subst hj
          simp [lp.single_apply]
        · simp [lp.single_apply, hj, hzero j hj]
      have hg_eq : g = lp.single p₂ i₀ (f i₀) := by
        ext j
        rw [hfg j]
        by_cases hj : j = i₀
        · subst hj
          simp [lp.single_apply]
        · simp [lp.single_apply, hj, hzero j hj]
      rw [hf_eq, hg_eq, lp.norm_single hp₁, lp.norm_single (hp₁.trans hp₁₂)]
    · push Not at hne
      have hf0 : f = 0 := by ext i; exact hne i
      have hg0 : g = 0 := by ext i; rw [hfg i, hne i, FunLike.coe_zero, Pi.zero_apply]
      rw [hf0, hg0, lp.norm_zero, lp.norm_zero]

/-- Single-coordinate form of `lp.norm_eq_norm_of_exponent_lt_iff` for nonempty index types. -/
theorem norm_eq_norm_of_exponent_lt_iff_single [Nonempty ι] [DecidableEq ι] {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) {f : lp E p₁} {g : lp E p₂} (hfg : ∀ i, g i = f i) :
    ‖g‖ = ‖f‖ ↔ ∃ i : ι, f = lp.single p₁ i (f i) := by
  rw [norm_eq_norm_of_exponent_lt_iff hp₁ hp₁₂ hfg]
  constructor
  · intro hsub
    by_cases hne : ∃ i : ι, f i ≠ 0
    · obtain ⟨i, hi⟩ := hne
      refine ⟨i, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj
        simp [lp.single_apply]
      · have hfj : f j = 0 := by
          by_contra hnz
          exact hj (hsub hnz hi)
        simp [lp.single_apply, hj, hfj]
    · push Not at hne
      let i₀ := Classical.arbitrary ι
      refine ⟨i₀, ?_⟩
      ext j
      simp [hne]
  · rintro ⟨i, hfi⟩ j hj k hk
    rw [hfi] at hj hk
    have hji : j = i := by
      by_contra hne
      exact hj (lp.single_apply_ne p₁ i (f i) hne)
    have hki : k = i := by
      by_contra hne
      exact hk (lp.single_apply_ne p₁ i (f i) hne)
    exact hji.trans hki.symm

/-- Inclusion-map form of `lp.norm_eq_norm_of_exponent_lt_iff`. -/
theorem norm_inclusion_eq_norm_iff {p₁ p₂ : ℝ≥0∞} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (f : lp E p₁) :
    ‖lp.inclusion hp₁₂.le f‖ = ‖f‖ ↔ {i : ι | f i ≠ 0}.Subsingleton :=
  norm_eq_norm_of_exponent_lt_iff hp₁ hp₁₂ (lp.inclusion_apply hp₁₂.le f)

/-! #### Sharpness and asymmetry witnesses -/

/-- Explicit witness in `ℓ¹(ℕ, ℂ)` and `ℓ²(ℕ, ℂ)` illustrating strict norm decay when support has
cardinality two: `f = e₀ + e₁` has `‖f‖₁ = 2` and `‖f‖₂ = √2 < 2`. -/
theorem exists_exponent_lt_norm_lt :
    ∃ (f : lp (fun _ : ℕ ↦ ℂ) 1) (g : lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ n : ℕ, g n = f n) ∧ ‖g‖ < ‖f‖ ∧ ‖f‖ = 2 ∧ ‖g‖ = √2 := by
  let f : lp (fun _ : ℕ ↦ ℂ) 1 := lp.single 1 0 (1 : ℂ) + lp.single 1 1 (1 : ℂ)
  let g : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ) + lp.single 2 1 (1 : ℂ)
  have hfg : ∀ n : ℕ, g n = f n := by
    intro n
    simp only [f, g, FunLike.coe_add, Pi.add_apply, lp.single_apply, Pi.single_apply]
  have hf_norm : ‖f‖ = 2 := by
    have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
    have h := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) hp1 (fun _ : ℕ ↦ (1 : ℂ)) ({0, 1} : Finset ℕ)
    have hsum : (∑ i ∈ ({0, 1} : Finset ℕ), lp.single 1 i (1 : ℂ)) = f := by
      rw [Finset.sum_pair (by decide)]
    rw [hsum, ENNReal.toReal_one, Real.rpow_one] at h
    simpa using h
  have hg_norm : ‖g‖ = √2 := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have h := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) h2 (fun _ : ℕ ↦ (1 : ℂ)) ({0, 1} : Finset ℕ)
    have hsum : (∑ i ∈ ({0, 1} : Finset ℕ), lp.single 2 i (1 : ℂ)) = g := by
      rw [Finset.sum_pair (by decide)]
    rw [hsum, ENNReal.toReal_ofNat, Real.rpow_two] at h
    have hsq : ‖g‖ ^ 2 = 2 := by simpa using h
    calc ‖g‖ = √(‖g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg g)).symm
      _ = √2 := by rw [hsq]
  have hf_not_sub : ¬ {n : ℕ | f n ≠ 0}.Subsingleton := by
    intro hsub
    have h0 : f 0 ≠ 0 := by simp [f, lp.single_apply]
    have h1 : f 1 ≠ 0 := by simp [f, lp.single_apply]
    exact absurd (hsub h0 h1) (by decide)
  exact ⟨f, g, hfg, norm_lt_norm_of_exponent_lt zero_lt_one (by norm_num) hfg hf_not_sub,
    hf_norm, hg_norm⟩

section AsymmetryWitness

local instance instLpOrthogonalityFactOneLeThree : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-- On `ℓ³(Fin 2, ℝ)`, Birkhoff--James orthogonality is asymmetric: `f = (1, 2)` is
Birkhoff--James orthogonal to `g = (-4, 1)`, whereas `g` is not Birkhoff--James orthogonal to `f`.
-/
theorem exists_isBirkhoffOrthogonal_lp_and_not_symm :
    ∃ f g : lp (fun _ : Fin 2 ↦ ℝ) 3,
      NormedSpace.IsBirkhoffOrthogonal ℝ f g ∧ ¬ NormedSpace.IsBirkhoffOrthogonal ℝ g f := by
  let f : lp (fun _ : Fin 2 ↦ ℝ) 3 :=
    ⟨fun i ↦ if i = 0 then (1 : ℝ) else 2, Memℓp.all _⟩
  let g : lp (fun _ : Fin 2 ↦ ℝ) 3 :=
    ⟨fun i ↦ if i = 0 then (-4 : ℝ) else 1, Memℓp.all _⟩
  have hp1 : (1 : ℝ) < (3 : ℝ≥0∞).toReal := by norm_num
  have hp_top : (3 : ℝ≥0∞) ≠ ∞ := by simp
  have hf0 : f 0 = 1 := rfl
  have hf1 : f 1 = 2 := rfl
  have hg0 : g 0 = -4 := rfl
  have hg1 : g 1 = 1 := rfl
  refine ⟨f, g, ?_, ?_⟩
  · rw [isBirkhoffOrthogonal_iff hp1 hp_top, tsum_fintype, Fin.sum_univ_two,
      hf0, hf1, hg0, hg1, ENNReal.toReal_ofNat]
    norm_num [RCLike.conjPow_eq_rpow_mul_conj]
  · rw [isBirkhoffOrthogonal_iff hp1 hp_top, tsum_fintype, Fin.sum_univ_two,
      hf0, hf1, hg0, hg1, ENNReal.toReal_ofNat]
    norm_num [RCLike.conjPow_eq_rpow_mul_conj]

end AsymmetryWitness

end StrictExponentInclusion

end lp
