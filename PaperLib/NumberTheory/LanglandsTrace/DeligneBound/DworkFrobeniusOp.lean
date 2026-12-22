module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkSpace

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Dwork Frobenius Operators, Splitting Series, and Shifted Contractions

Construction (under standard Lean axioms) of the Frobenius radii, 1D Tate disk
pullbacks/contractions, multivariate
Frobenius pullbacks and shifted contractions, Dwork splitting series, and Frobenius operators on
`Dwork.DworkSpace p (m + 1) ρ`:

- **Radii & 1D Tate operators**: `dworkCQ`, `dworkRadiusQ`, `tateFrobRes`, `tateUShift`, and the
  `k`-component decomposition and convolution identities.
- **Multivariate Frobenius & contractions**: `dworkFrob`, `dworkUpShift`, `dworkUp`, and their
  intertwining with `eulerOp`, `tElem`, and `ofTateDisk`.
- **Dwork splitting series & Frobenius operators**: `dworkThetaSeries`, `dworkThetaSeriesQ`,
  `dworkAlphaPShift`, `dworkAlphaP`, `dworkAlphaQShift`, logarithmic derivative
  `eulerOp_dworkThetaSeries`, differential intertwining `dworkAlphaPShift_twistedOp` and
  `dworkAlphaP_twistedOp`, composition `dworkAlphaQShift_succ_comp`, and Frobenius semi-linearity.
-/

@[expose] public section

noncomputable section

namespace Dwork

open Filter Topology
open scoped BigOperators NNReal

/-! ### Part 1: Frobenius Radii and 1D Tate Disk Pullback / Shifted Contraction -/

section RadiiAndTate

variable {p : ℕ} [Fact p.Prime]

lemma dworkB_le_p_mul_dworkC : dworkB p ≤ (p : ℝ) * dworkC p := by
  linarith [dworkB_add_quarter_le_p_mul_dworkC (p := p)]

lemma dworkC_le_p_mul_dworkC : dworkC p ≤ (p : ℝ) * dworkC p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  nlinarith [dworkC_pos (p := p)]

lemma rho_lt_p_div_sub_one {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) :
    ρ < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact hρ.trans (div_lt_div_of_pos_right hp1 (by linarith))

lemma p_mul_rho_lt_p_div_sub_one {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) :
    (p : ℝ) * ρ < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h := mul_lt_mul_of_pos_left hρ hp_pos
  rwa [mul_one_div] at h

lemma one_lt_dworkRadius {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    1 < (dworkRadius p n ρ).val := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [dworkRadius_val]
  exact Real.one_lt_rpow hp1 (mul_pos (Nat.cast_pos.mpr hn) hρ)

lemma dworkRadius_mul (k n : ℕ) (ρ : ℝ) :
    (dworkRadius p n ((k : ℝ) * ρ)).val = (PosReal.pow (dworkRadius p n ρ) k).val := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  simp only [dworkRadius_val, PosReal.pow_val, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  congr 1; ring

end RadiiAndTate

section RadiiQ

lemma one_lt_dworkRadius_dworkC (p m : ℕ) [Fact p.Prime] :
    1 < (dworkRadius p (m + 1) (dworkC p)).val :=
  one_lt_dworkRadius (Nat.succ_pos m) dworkC_pos

lemma dworkRadius_pow_dworkC_le (p m : ℕ) [Fact p.Prime] :
    (PosReal.pow (dworkRadius p (m + 1) (dworkC p)) p).val ≤
      (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)).val :=
  le_of_eq (dworkRadius_mul p (m + 1) (dworkC p)).symm

lemma dworkRadius_dworkC_le_pow (p m : ℕ) [Fact p.Prime] :
    (dworkRadius p (m + 1) (dworkC p)).val ≤
      (PosReal.pow (dworkRadius p (m + 1) (dworkC p)) p).val := by
  rw [PosReal.pow_val]
  exact le_self_pow₀ (one_lt_dworkRadius_dworkC p m).le (Fact.out : p.Prime).ne_zero

/-- Weight exponent `c / p^(d - 1)` for the `p^d`-Frobenius matrix, equal to `dworkC p` at
`d = 0, 1`. -/
def dworkCQ (p : ℕ) : ℕ → ℝ
  | 0 => dworkC p
  | 1 => dworkC p
  | d + 2 => dworkC p / (p : ℝ) ^ (d + 1)

/-- Disk radius `p^{(m+1) c / p^(d - 1)}` for the `p^d`-Frobenius matrix. -/
def dworkRadiusQ (p : ℕ) [Fact p.Prime] (m d : ℕ) : PosReal :=
  dworkRadius p (m + 1) (dworkCQ p d)

@[simp] lemma dworkCQ_zero (p : ℕ) : dworkCQ p 0 = dworkC p := rfl

@[simp] lemma dworkCQ_one (p : ℕ) : dworkCQ p 1 = dworkC p := rfl

@[simp] lemma dworkRadiusQ_one (p m : ℕ) [Fact p.Prime] :
    dworkRadiusQ p m 1 = dworkRadius p (m + 1) (dworkC p) := rfl

lemma dworkCQ_succ_eq (p d : ℕ) : dworkCQ p (d + 1) = dworkC p / (p : ℝ) ^ d := by
  cases d <;> simp [dworkCQ]

lemma dworkCQ_pos (p d : ℕ) [Fact p.Prime] : 0 < dworkCQ p d := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  cases d with
  | zero => exact dworkC_pos
  | succ d => rw [dworkCQ_succ_eq]; exact div_pos dworkC_pos (pow_pos hp d)

lemma dworkCQ_le_dworkC (p d : ℕ) [Fact p.Prime] : dworkCQ p d ≤ dworkC p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  cases d with
  | zero => exact le_rfl
  | succ d => rw [dworkCQ_succ_eq]; exact div_le_self dworkC_pos.le (one_le_pow₀ hp1)

lemma dworkCQ_lt_inv_sub_one (p d : ℕ) [Fact p.Prime] : dworkCQ p d < 1 / ((p : ℝ) - 1) :=
  (dworkCQ_le_dworkC p d).trans_lt dworkC_lt_inv_sub_one

lemma dworkCQ_le_p_mul_dworkC (p d : ℕ) [Fact p.Prime] : dworkCQ p d ≤ (p : ℝ) * dworkC p :=
  (dworkCQ_le_dworkC p d).trans dworkC_le_p_mul_dworkC

lemma one_lt_dworkRadiusQ (p m d : ℕ) [Fact p.Prime] : 1 < (dworkRadiusQ p m d).val :=
  one_lt_dworkRadius (Nat.succ_pos m) (dworkCQ_pos p d)

lemma p_mul_dworkCQ_succ (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    (p : ℝ) * dworkCQ p (d + 1) = dworkCQ p d := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [dworkCQ_succ_eq, dworkCQ_succ_eq, pow_succ]; field_simp [hp]

lemma pow_mul_dworkCQ (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    ((p ^ d : ℕ) : ℝ) * dworkCQ p d = (p : ℝ) * dworkC p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [dworkCQ_succ_eq, Nat.cast_pow, pow_succ]; field_simp [hp]

lemma pow_mul_dworkCQ_add (p : ℕ) [Fact p.Prime] {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) :
    ((p ^ d₂ : ℕ) : ℝ) * dworkCQ p (d₁ + d₂) = dworkCQ p d₁ := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁ ≠ 0)
  rw [show k + 1 + d₂ = (k + d₂) + 1 by omega, dworkCQ_succ_eq, dworkCQ_succ_eq, Nat.cast_pow,
    pow_add]
  field_simp [hp]

lemma dworkCQ_antitone (p : ℕ) [Fact p.Prime] {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (h : d₁ ≤ d₂) :
    dworkCQ p d₂ ≤ dworkCQ p d₁ := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁ ≠ 0)
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
  rw [dworkCQ_succ_eq, dworkCQ_succ_eq]
  exact div_le_div_of_nonneg_left dworkC_pos.le (pow_pos (zero_lt_one.trans_le hp1) k₁)
    (pow_le_pow_right₀ hp1 (by omega))

lemma dworkRadiusQ_pow_eq (p m : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    (PosReal.pow (dworkRadiusQ p m d) (p ^ d)).val =
      (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)).val := by
  rw [dworkRadiusQ, ← dworkRadius_mul, pow_mul_dworkCQ p hd]

lemma dworkRadiusQ_pow_le (p m : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    (PosReal.pow (dworkRadiusQ p m d) (p ^ d)).val ≤
      (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)).val :=
  le_of_eq (dworkRadiusQ_pow_eq p m hd)

lemma dworkRadiusQ_succ_pow_le (p m : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    (PosReal.pow (dworkRadiusQ p m (d + 1)) p).val ≤ (dworkRadiusQ p m d).val := by
  rw [dworkRadiusQ, dworkRadiusQ, ← dworkRadius_mul, p_mul_dworkCQ_succ p hd]

lemma dworkRadiusQ_add_pow_le (p m : ℕ) [Fact p.Prime] {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) :
    (PosReal.pow (dworkRadiusQ p m (d₁ + d₂)) (p ^ d₂)).val ≤ (dworkRadiusQ p m d₁).val := by
  rw [dworkRadiusQ, dworkRadiusQ, ← dworkRadius_mul, pow_mul_dworkCQ_add p hd₁]

lemma dworkRadiusQ_le_one (p m d : ℕ) [Fact p.Prime] :
    (dworkRadiusQ p m d).val ≤ (dworkRadius p (m + 1) (dworkC p)).val :=
  dworkRadius_mono (p := p) (dworkCQ_le_dworkC p d)

lemma dworkRadiusQ_le_p_mul_dworkC (p m d : ℕ) [Fact p.Prime] :
    (dworkRadiusQ p m d).val ≤ (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)).val :=
  dworkRadius_mono (p := p) (dworkCQ_le_p_mul_dworkC p d)

lemma dworkRadiusQ_antitone (p m : ℕ) [Fact p.Prime] {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (h : d₁ ≤ d₂) :
    (dworkRadiusQ p m d₂).val ≤ (dworkRadiusQ p m d₁).val :=
  dworkRadius_mono (p := p) (dworkCQ_antitone p h1 h)

end RadiiQ

section TateOps

variable {p : ℕ} [Fact p.Prime]

/-- Frobenius pullback `f(T) ↦ f(T^k)` composed with radius restriction `r₁^k ≤ r₂`. -/
def tateFrobRes {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k) (h : (PosReal.pow r₁ k).val ≤ r₂.val) :
    TateDisk p r₂ →ₐ[ℂ_[p]] TateDisk p r₁ :=
  (TateDisk.frob k hk).comp (TateDisk.restrict h)

@[simp] lemma coeff_tateFrobRes {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k)
    (h : (PosReal.pow r₁ k).val ≤ r₂.val) (f : TateDisk p r₂) (n : ℕ) :
    (tateFrobRes k hk h f).coeff n = if k ∣ n then f.coeff (n / k) else 0 := rfl

lemma evalZero_tateFrobRes {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k)
    (h : (PosReal.pow r₁ k).val ≤ r₂.val) (f : TateDisk p r₂) :
    TateDisk.evalZero (tateFrobRes k hk h f) = TateDisk.evalZero f := by
  simp [TateDisk.evalZero_apply]

lemma eval_tateFrobRes {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k)
    (h : (PosReal.pow r₁ k).val ≤ r₂.val) (z : ℂ_[p]) (hz : ‖z‖ ≤ r₁.val) (f : TateDisk p r₂) :
    TateDisk.eval z hz (tateFrobRes k hk h f) =
      TateDisk.eval (z ^ k)
        ((show ‖z ^ k‖ ≤ (PosReal.pow r₁ k).val by
          rw [norm_pow, PosReal.pow_val]; exact pow_le_pow_left₀ (norm_nonneg z) hz k).trans h)
        f := by
  change ∑' n : ℕ, (tateFrobRes k hk h f).coeff n * z ^ n = ∑' q : ℕ, f.coeff q * (z ^ k) ^ q
  have hinj : Function.Injective (fun q : ℕ => k * q) :=
    fun _ _ hab => Nat.eq_of_mul_eq_mul_left hk hab
  rw [← hinj.tsum_eq (f := fun n : ℕ => (tateFrobRes k hk h f).coeff n * z ^ n)]
  · congr 1; ext q
    simp [coeff_tateFrobRes, Nat.mul_div_cancel_left q hk, pow_mul]
  · intro n hn
    by_cases hd : k ∣ n
    · obtain ⟨q, rfl⟩ := hd; exact ⟨q, rfl⟩
    · simp [coeff_tateFrobRes, hd] at hn

lemma D_tateFrobRes {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k)
    (h : (PosReal.pow r₁ k).val ≤ r₂.val) (f : TateDisk p r₂) :
    TateDisk.D (tateFrobRes k hk h f) = (k : ℂ_[p]) • tateFrobRes k hk h (TateDisk.D f) := by
  ext n; simp only [TateDisk.coeff_D, coeff_tateFrobRes, TateDisk.coeff_smul]
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd; rw [Nat.mul_div_cancel_left q hk, Nat.cast_mul]; ring
  · simp

lemma tateFrobRes_T {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k) (h : (PosReal.pow r₁ k).val ≤ r₂.val) :
    tateFrobRes k hk h (TateDisk.T : TateDisk p r₂) = (TateDisk.T : TateDisk p r₁) ^ k := by
  have hT : TateDisk.restrict h (TateDisk.T : TateDisk p r₂) = TateDisk.T :=
    TateDisk.ext fun _ => rfl
  rw [tateFrobRes, AlgHom.comp_apply, hT, TateDisk.frob_T]

lemma tateFrobRes_comp {r₁ r₂ r₃ : PosReal} {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁₂ : (PosReal.pow r₁ k₁).val ≤ r₂.val) (h₂₃ : (PosReal.pow r₂ k₂).val ≤ r₃.val)
    (h₁₃ : (PosReal.pow r₁ (k₁ * k₂)).val ≤ r₃.val) (f : TateDisk p r₃) :
    tateFrobRes k₁ hk₁ h₁₂ (tateFrobRes k₂ hk₂ h₂₃ f) =
      tateFrobRes (k₁ * k₂) (Nat.mul_pos hk₁ hk₂) h₁₃ f := by
  ext n; simp only [coeff_tateFrobRes]
  by_cases h12 : k₁ * k₂ ∣ n
  · obtain ⟨q, rfl⟩ := h12
    have hd1 : k₁ ∣ k₁ * k₂ * q := ⟨k₂ * q, by ring⟩
    have hdiv1 : k₁ * k₂ * q / k₁ = k₂ * q := by rw [mul_assoc, Nat.mul_div_cancel_left _ hk₁]
    simp [hd1, hdiv1, Nat.mul_div_cancel_left q hk₂,
      Nat.mul_div_cancel_left q (Nat.mul_pos hk₁ hk₂)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h12)]
    split_ifs with hd1 hd2
    · exfalso; apply h12
      obtain ⟨a, ha⟩ := hd1; rw [ha, Nat.mul_div_cancel_left a hk₁] at hd2
      obtain ⟨b, rfl⟩ := hd2; exact ⟨b, by rw [ha, mul_assoc]⟩
    · rfl
    · rfl

/-- Shifted 1D Dwork operator `(tateUShift k hk u f).coeff n = f.coeff (k * n + u)`. -/
def tateUShift {r : PosReal} (k : ℕ) (hk : 0 < k) (u : ℕ) :
    TateDisk p r →L[ℂ_[p]] TateDisk p (PosReal.pow r k) :=
  LinearMap.mkContinuous
    { toFun := fun f => TateDisk.ofFun (fun n => f.coeff (k * n + u)) <| by
        have hmul : Tendsto (fun n : ℕ => k * n + u) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn =>
            hn.trans ((Nat.le_mul_of_pos_left n hk).trans (Nat.le_add_right _ u))⟩
        have hpos : (0 : ℝ) < r.val ^ u := pow_pos r.property u
        have h := ((TateDisk.tendsto_coeff_zero f).comp hmul).mul_const (r.val ^ u)⁻¹
        rw [zero_mul] at h
        refine h.congr fun n => ?_
        simp only [Function.comp_apply, PosReal.pow_val, pow_add, pow_mul]
        field_simp [hpos.ne']
      map_add' := fun _ _ => TateDisk.ext fun _ => rfl
      map_smul' := fun _ _ => TateDisk.ext fun _ => rfl }
    (r.val ^ u)⁻¹
    fun f => (TateDisk.norm_le_iff
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg r.property.le u)) (norm_nonneg f))).mpr fun n => by
      change ‖f.coeff (k * n + u)‖ * (r.val ^ k) ^ n ≤ (r.val ^ u)⁻¹ * ‖f‖
      have hpos : 0 < r.val ^ u := pow_pos r.property u
      have h := TateDisk.term_le_norm f (k * n + u)
      rw [pow_add, pow_mul] at h
      calc ‖f.coeff (k * n + u)‖ * (r.val ^ k) ^ n
          = (r.val ^ u)⁻¹ * (‖f.coeff (k * n + u)‖ * ((r.val ^ k) ^ n * r.val ^ u)) := by
            field_simp [hpos.ne']
        _ ≤ (r.val ^ u)⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)

@[simp] lemma coeff_tateUShift {r : PosReal} (k : ℕ) (hk : 0 < k) (u : ℕ)
    (f : TateDisk p r) (n : ℕ) :
    (tateUShift k hk u f).coeff n = f.coeff (k * n + u) := rfl

/-- Exact `k`-component decomposition `a = ∑_{u < k} T^u * frob k (tateUShift k u a)`. -/
lemma tateDisk_eq_sum_frob_tateUShift {r : PosReal} (k : ℕ) (hk : 0 < k) (a : TateDisk p r) :
    a = ∑ u : Fin k, TateDisk.T ^ u.val * TateDisk.frob k hk (tateUShift k hk u.val a) := by
  ext n; rw [TateDisk.coeff_sum]
  let u₀ : Fin k := ⟨n % k, Nat.mod_lt n hk⟩
  rw [Finset.sum_eq_single u₀]
  · rw [TateDisk.coeff_mul, Finset.sum_eq_single (u₀.val, n - u₀.val)]
    · have hdiv : n - u₀.val = k * (n / k) := by
        have := Nat.div_add_mod n k; dsimp only [u₀]; omega
      simp [TateDisk.coeff_T_pow, TateDisk.coeff_frob, hdiv, Nat.mul_div_cancel_left _ hk,
        u₀, Nat.div_add_mod n k]
    · intro kl hkl hne
      have hsum := Finset.mem_antidiagonal.mp hkl
      have hne1 : kl.1 ≠ u₀.val := fun h1 => hne (Prod.ext h1 (by dsimp; omega))
      simp [TateDisk.coeff_T_pow, hne1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (Nat.mod_le n k))) hnot
  · intro u _ hu
    rw [TateDisk.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl => ?_
    have hsum := Finset.mem_antidiagonal.mp hkl
    by_cases h1 : kl.1 = u.val
    · rw [TateDisk.coeff_frob]; split_ifs with hd
      · exfalso; apply hu; apply Fin.ext; dsimp only [u₀]
        obtain ⟨q, hq⟩ := hd
        have hneq : n = u.val + k * q := by omega
        rw [hneq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
      · simp
    · simp [TateDisk.coeff_T_pow, h1]
  · exact fun hnot => absurd (Finset.mem_univ u₀) hnot

/-- Convolution identity linking `T^r * frob k` sums to multiplication in `TateDisk p r`. -/
lemma sum_T_pow_mul_frob_conv {r : PosReal} (k : ℕ) (hk : 0 < k)
    (a : TateDisk p r) (c : Fin k → TateDisk p (PosReal.pow r k)) :
    (∑ u : Fin k, TateDisk.T ^ u.val * TateDisk.frob k hk (tateUShift k hk u.val a)) *
      (∑ v : Fin k, TateDisk.T ^ v.val * TateDisk.frob k hk (c v)) =
    ∑ w : Fin k, TateDisk.T ^ w.val * TateDisk.frob k hk
      (∑ u : Fin k,
        if h : u.val ≤ w.val then
          tateUShift k hk u.val a * c ⟨w.val - u.val, by omega⟩
        else
          TateDisk.T * tateUShift k hk u.val a * c ⟨k + w.val - u.val, by omega⟩) := by
  have hrhs : ∀ w : Fin k,
      TateDisk.T ^ w.val * TateDisk.frob k hk
        (∑ u : Fin k,
          if h : u.val ≤ w.val then
            tateUShift k hk u.val a * c ⟨w.val - u.val, by omega⟩
          else
            TateDisk.T * tateUShift k hk u.val a * c ⟨k + w.val - u.val, by omega⟩) =
      ∑ u : Fin k,
        if h : u.val ≤ w.val then
          TateDisk.T ^ w.val * TateDisk.frob k hk (tateUShift k hk u.val a * c ⟨w.val -
              u.val, by omega⟩)
        else
          TateDisk.T ^ (w.val + k) *
            TateDisk.frob k hk (tateUShift k hk u.val a * c ⟨k + w.val - u.val, by omega⟩) := by
    intro w; rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with h
    · rfl
    · simp only [map_mul, TateDisk.frob_T, pow_add]; ring
  simp_rw [hrhs]; rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_nbij'
    (fun v : Fin k => ⟨(u.val + v.val) % k, Nat.mod_lt _ hk⟩)
    (fun w : Fin k =>
      if h : u.val ≤ w.val then ⟨w.val - u.val, by have := w.isLt; omega⟩
      else ⟨k + w.val - u.val, by have := u.isLt; have := w.isLt; omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro v _
    have hu := u.isLt; have hv := v.isLt
    by_cases hlt : u.val + v.val < k
    · have hm : (u.val + v.val) % k = u.val + v.val := Nat.mod_eq_of_lt hlt
      have hle : u.val ≤ (u.val + v.val) % k := by omega
      simp only [hle, ↓reduceDIte]; apply Fin.ext; dsimp; omega
    · have hm : (u.val + v.val) % k = u.val + v.val - k :=
        calc (u.val + v.val) % k = (k + (u.val + v.val - k)) % k := by congr 1; omega
          _ = (u.val + v.val - k) % k := Nat.add_mod_left _ _
          _ = u.val + v.val - k := Nat.mod_eq_of_lt (by omega)
      have hnot : ¬ u.val ≤ (u.val + v.val) % k := by omega
      simp only [hnot, ↓reduceDIte]; apply Fin.ext; dsimp; omega
  · intro w _
    have hu := u.isLt; have hw := w.isLt
    by_cases hle : u.val ≤ w.val
    · simp only [hle, ↓reduceDIte]; apply Fin.ext; dsimp
      rw [Nat.add_sub_of_le hle, Nat.mod_eq_of_lt hw]
    · simp only [hle, ↓reduceDIte]; apply Fin.ext; dsimp
      rw [show u.val + (k + w.val - u.val) =
          k + w.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hw]
  · intro v _
    have hu := u.isLt; have hv := v.isLt
    by_cases hlt : u.val + v.val < k
    · have hm : (u.val + v.val) % k = u.val + v.val := Nat.mod_eq_of_lt hlt
      have hle : u.val ≤ (u.val + v.val) % k := by omega
      dsimp only; simp only [hle, ↓reduceDIte]
      have hv' : (⟨(u.val + v.val) % k - u.val, by omega⟩ : Fin k) = v := Fin.ext (by dsimp; omega)
      rw [hv', hm, pow_add, map_mul]; ring
    · have hm : (u.val + v.val) % k = u.val + v.val - k :=
        calc (u.val + v.val) % k = (k + (u.val + v.val - k)) % k := by congr 1; omega
          _ = (u.val + v.val - k) % k := Nat.add_mod_left _ _
          _ = u.val + v.val - k := Nat.mod_eq_of_lt (by omega)
      have hnot : ¬ u.val ≤ (u.val + v.val) % k := by omega
      dsimp only; simp only [hnot, ↓reduceDIte]
      have hv' : (⟨k + (u.val + v.val) % k - u.val, by omega⟩ : Fin k) = v :=
          Fin.ext (by dsimp; omega)
      rw [hv', show (u.val + v.val) % k + k = u.val + v.val by omega, pow_add, map_mul]; ring

end TateOps

/-! ### Part 2: Multivariate `dworkFrob`, `dworkUpShift`, and `dworkUp` -/

section MultivariateOperators

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : ℝ}

private lemma dworkWeight_mul_pi (k : ℕ) (v : Fin n → ℕ) :
    (dworkWeight p n ρ (fun j => k * v j)).val = (dworkWeight p n ((k : ℝ) * ρ) v).val := by
  simp only [dworkWeight_val, Nat.cast_mul, ← Finset.mul_sum]; congr 1; ring

private lemma dworkWeight_mul_add_const (k r : ℕ) (v : Fin n → ℕ) :
    (dworkWeight p n ρ (fun j => k * v j + r)).val =
      (dworkWeight p n ((k : ℝ) * ρ) v).val * (dworkRadius p n ρ).val ^ r := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  simp only [dworkWeight_val, dworkRadius_val, Nat.cast_add, Nat.cast_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  congr 1; ring

/-- Multivariate Frobenius pullback `f(x_0, …, x_{n-1}) ↦ f(x_0^k, …, x_{n-1}^k)` from
`DworkSpace p n (k * ρ)` to `DworkSpace p n ρ`. -/
def dworkFrob (k : ℕ) (hk : 0 < k) :
    DworkSpace p n ((k : ℝ) * ρ) →ₐ[ℂ_[p]] DworkSpace p n ρ where
  toFun f := DworkSpace.ofFun
    (fun v => if ∀ j, k ∣ v j then f.coeff (fun j => v j / k) else 0) <| by
      classical
      rw [Metric.tendsto_nhds]; intro ε hε
      have hfin := WeightedC0.finite_ge_of_tendsto_zero f.toWeighted hε
      set S : Finset (Fin n → ℕ) := hfin.toFinset.image fun w j => k * w j
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (dworkWeight p n ρ v).property.le)]
      split_ifs with hdiv
      · set w : Fin n → ℕ := fun j => v j / k
        have hvw : v = fun j => k * w j := funext fun j => (Nat.mul_div_cancel' (hdiv j)).symm
        have hnot : w ∉ hfin.toFinset := fun hm =>
          hv (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hm, hvw.symm⟩))
        have hlt : ‖f.coeff w‖ * (dworkWeight p n ((k : ℝ) * ρ) w).val < ε :=
          lt_of_not_ge fun hge => hnot (hfin.mem_toFinset.mpr hge)
        rwa [hvw, dworkWeight_mul_pi]
      · simpa using hε
  map_one' := DworkSpace.ext fun v => by
    simp only [DworkSpace.coeff_ofFun, DworkSpace.coeff_one]
    by_cases hv : v = 0
    · subst hv; simp [Pi.zero_def]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
      split_ifs with hdiv h0
      · exfalso; apply hv; ext j
        have := congr_fun h0 j; dsimp at this
        rw [← Nat.mul_div_cancel' (hdiv j), this, mul_zero]; rfl
      · rfl
      · rfl
  map_mul' f g := DworkSpace.ext fun v => by
    simp only [DworkSpace.coeff_ofFun, DworkSpace.coeff_mul]
    split_ifs with hdiv
    · set w : Fin n → ℕ := fun j => v j / k
      have hvw : v = fun j => k * w j := funext fun j => (Nat.mul_div_cancel' (hdiv j)).symm
      symm
      rw [← Finset.sum_filter_of_ne (p := fun u : Fin n → ℕ => ∀ j, k ∣ u j)]
      · refine Finset.sum_nbij' (fun u j => u j / k) (fun z j => k * z j) ?_ ?_ ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter, mem_multiIic] at hu ⊢
          exact fun j => Nat.div_le_div_right (hu.1 j)
        · intro z hz; simp only [Finset.mem_filter, mem_multiIic] at hz ⊢
          exact ⟨fun j => by rw [hvw]; exact Nat.mul_le_mul_left k (hz j),
            fun j => dvd_mul_right k (z j)⟩
        · intro u hu; exact funext fun j => Nat.mul_div_cancel' ((Finset.mem_filter.mp hu).2 j)
        · intro z _; exact funext fun j => Nat.mul_div_cancel_left (z j) hk
        · intro u hu
          simp only [Finset.mem_filter, mem_multiIic] at hu
          have hsub_div : ∀ j, k ∣ v j - u j := fun j => Nat.dvd_sub (hdiv j) (hu.2 j)
          have hsub_eq : (fun j => (v j - u j) / k) = w - fun j => u j / k := funext fun j => by
            have h1 := Nat.mul_div_cancel' (hdiv j)
            have h2 := Nat.mul_div_cancel' (hu.2 j)
            have h3 := Nat.mul_div_cancel' (hsub_div j)
            exact Nat.eq_of_mul_eq_mul_left hk (by rw [h3, Pi.sub_apply, Nat.mul_sub, h1, h2])
          simp [hu.2, hsub_div, hsub_eq]
      · intro u _ hne; by_contra hnd; exact hne (by simp [hnd])
    · symm; refine Finset.sum_eq_zero fun u hu => ?_
      split_ifs with h1 h2
      · exfalso; apply hdiv; intro j
        exact Nat.add_sub_of_le (mem_multiIic.mp hu j) ▸ dvd_add (h1 j) (h2 j)
      · simp
      · simp
      · simp
  map_zero' := DworkSpace.ext fun _ => by simp
  map_add' _ _ := DworkSpace.ext fun _ => by
    simp only [DworkSpace.coeff_ofFun, DworkSpace.coeff_add]; split_ifs <;> simp
  commutes' c := DworkSpace.ext fun v => by
    simp only [DworkSpace.coeff_ofFun, DworkSpace.coeff_algebraMap]
    by_cases hv : v = 0
    · subst hv; simp [Pi.zero_def]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
      split_ifs with hdiv h0
      · exfalso; apply hv; ext j
        have := congr_fun h0 j; dsimp at this
        rw [← Nat.mul_div_cancel' (hdiv j), this, mul_zero]; rfl
      · rfl
      · rfl

@[simp] lemma coeff_dworkFrob (k : ℕ) (hk : 0 < k) (f : DworkSpace p n ((k : ℝ) * ρ))
    (v : Fin n → ℕ) :
    (dworkFrob k hk f).coeff v = if ∀ j, k ∣ v j then f.coeff (fun j => v j / k) else 0 := rfl

lemma norm_dworkFrob (k : ℕ) (hk : 0 < k) (f : DworkSpace p n ((k : ℝ) * ρ)) :
    ‖dworkFrob k hk f‖ = ‖f‖ :=
  le_antisymm ((DworkSpace.norm_le_iff (norm_nonneg f)).mpr fun v => by
    simp only [coeff_dworkFrob]; split_ifs with hdiv
    · set w : Fin n → ℕ := fun j => v j / k
      have hvw : v = fun j => k * w j := funext fun j => (Nat.mul_div_cancel' (hdiv j)).symm
      rw [hvw, dworkWeight_mul_pi]; exact DworkSpace.term_le_norm f w
    · simp [norm_nonneg f])
    ((DworkSpace.norm_le_iff (norm_nonneg _)).mpr fun w => by
      have h := DworkSpace.term_le_norm (dworkFrob k hk f) (fun j => k * w j)
      have hdiv : ∀ j, k ∣ k * w j := fun j => dvd_mul_right k (w j)
      have hsimp : (fun j => k * w j / k) = w := funext fun j => Nat.mul_div_cancel_left (w j) hk
      rw [coeff_dworkFrob, ite_eq_left_iff.mpr (fun hn => absurd hdiv hn), hsimp,
        dworkWeight_mul_pi] at h
      exact h)

lemma dworkFrob_ofTateDisk [NeZero n] (k : ℕ) (hk : 0 < k)
    (a : TateDisk p (dworkRadius p n ((k : ℝ) * ρ))) :
    dworkFrob k hk (DworkSpace.ofTateDisk a) =
      DworkSpace.ofTateDisk (tateFrobRes k hk (le_of_eq (dworkRadius_mul k n ρ).symm) a) := by
  ext v; simp only [coeff_dworkFrob, DworkSpace.coeff_ofTateDisk, coeff_tateFrobRes]
  by_cases hc : ∀ j, v j = v 0
  · by_cases hd0 : k ∣ v 0
    · have hd : ∀ j, k ∣ v j := fun j => hc j ▸ hd0
      simp [hc, hd]
    · simp [hc, hd0]
  · simp only [hc, ↓reduceIte]
    split_ifs with hd hq
    · exfalso; apply hc; intro j
      rw [← Nat.mul_div_cancel' (hd j), hq j, Nat.mul_div_cancel' (hd 0)]
    · rfl
    · rfl

lemma eval_dworkFrob (k : ℕ) (hk : 0 < k) (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ)
    (f : DworkSpace p n ((k : ℝ) * ρ)) :
    DworkSpace.eval x hx (dworkFrob k hk f) =
      DworkSpace.eval (fun j => x j ^ k) (fun j => by
        have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
        rw [norm_pow, mul_comm, Real.rpow_mul hp.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (norm_nonneg _) (hx j) k) f := by
  change ∑' v : Fin n → ℕ, (dworkFrob k hk f).coeff v * ∏ j, x j ^ v j =
    ∑' w : Fin n → ℕ, f.coeff w * ∏ j, (x j ^ k) ^ w j
  have hinj : Function.Injective (fun w : Fin n → ℕ => fun j => k * w j) :=
    fun _ _ h => funext fun j => Nat.eq_of_mul_eq_mul_left hk (congr_fun h j)
  rw [← hinj.tsum_eq (f := fun v : Fin n → ℕ => (dworkFrob k hk f).coeff v * ∏ j, x j ^ v j)]
  · congr 1; ext w
    have hdiv : ∀ j, k ∣ k * w j := fun j => dvd_mul_right k (w j)
    have hq : (fun j => k * w j / k) = w := funext fun j => Nat.mul_div_cancel_left (w j) hk
    simp [coeff_dworkFrob, hdiv, hq, pow_mul]
  · intro v hv
    by_cases hdiv : ∀ j, k ∣ v j
    · exact ⟨fun j => v j / k, funext fun j => Nat.mul_div_cancel' (hdiv j)⟩
    · simp [coeff_dworkFrob, hdiv] at hv

/-- Shifted multivariate Dwork contraction `U_{k, r} : DworkSpace p n ρ →L DworkSpace p n (k * ρ)`
sending `(U_{k, r} f).coeff v = f.coeff (fun j => k * v j + r)`. -/
def dworkUpShift (k : ℕ) (hk : 0 < k) (r : ℕ) :
    DworkSpace p n ρ →L[ℂ_[p]] DworkSpace p n ((k : ℝ) * ρ) :=
  LinearMap.mkContinuous
    { toFun := fun f => DworkSpace.ofFun (fun v => f.coeff (fun j => k * v j + r)) <| by
        have hinj : Function.Injective (fun v : Fin n → ℕ => fun j => k * v j + r) :=
          fun _ _ h => funext fun j =>
            Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel (congr_fun h j))
        have hpos : (0 : ℝ) < (dworkRadius p n ρ).val ^ r := pow_pos (dworkRadius p n ρ).property r
        have h := ((DworkSpace.tendsto_coeff_zero f).comp hinj.tendsto_cofinite).mul_const
          ((dworkRadius p n ρ).val ^ r)⁻¹
        rw [zero_mul] at h
        refine h.congr fun v => ?_
        simp only [Function.comp_apply, dworkWeight_mul_add_const]; field_simp [hpos.ne']
      map_add' := fun _ _ => DworkSpace.ext fun _ => rfl
      map_smul' := fun _ _ => DworkSpace.ext fun _ => rfl }
    ((dworkRadius p n ρ).val ^ r)⁻¹
    fun f => (DworkSpace.norm_le_iff
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg (dworkRadius p n ρ).property.le r))
            (norm_nonneg f))).mpr
      fun v => by
      change ‖f.coeff (fun j => k * v j + r)‖ * (dworkWeight p n ((k : ℝ) * ρ) v).val ≤ _
      have hpos : 0 < (dworkRadius p n ρ).val ^ r := pow_pos (dworkRadius p n ρ).property r
      have h := DworkSpace.term_le_norm f (fun j => k * v j + r)
      rw [dworkWeight_mul_add_const] at h
      calc ‖f.coeff (fun j => k * v j + r)‖ * (dworkWeight p n ((k : ℝ) * ρ) v).val
          = ((dworkRadius p n ρ).val ^ r)⁻¹ *
              (‖f.coeff (fun j => k * v j + r)‖ *
                ((dworkWeight p n ((k : ℝ) * ρ) v).val * (dworkRadius p n ρ).val ^ r)) := by
            field_simp [hpos.ne']
        _ ≤ ((dworkRadius p n ρ).val ^ r)⁻¹ * ‖f‖ :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)

/-- Standard multivariate Dwork contraction `U_k : DworkSpace p n ρ →L DworkSpace p n (k * ρ)`. -/
def dworkUp (k : ℕ) (hk : 0 < k) :
    DworkSpace p n ρ →L[ℂ_[p]] DworkSpace p n ((k : ℝ) * ρ) :=
  dworkUpShift k hk 0

@[simp] lemma coeff_dworkUpShift (k : ℕ) (hk : 0 < k) (r : ℕ) (f : DworkSpace p n ρ)
    (v : Fin n → ℕ) :
    (dworkUpShift k hk r f).coeff v = f.coeff (fun j => k * v j + r) := rfl

@[simp] lemma coeff_dworkUp (k : ℕ) (hk : 0 < k) (f : DworkSpace p n ρ) (v : Fin n → ℕ) :
    (dworkUp k hk f).coeff v = f.coeff (fun j => k * v j) := rfl

lemma norm_dworkUp_le (k : ℕ) (hk : 0 < k) (f : DworkSpace p n ρ) :
    ‖dworkUp k hk f‖ ≤ ‖f‖ :=
  (DworkSpace.norm_le_iff (norm_nonneg f)).mpr fun v => by
    simpa only [coeff_dworkUp, ← dworkWeight_mul_pi] using
      DworkSpace.term_le_norm f (fun j => k * v j)

lemma dworkUpShift_mul_dworkFrob {k r : ℕ} (hk : 0 < k) (hr : r < k)
    (f : DworkSpace p n ((k : ℝ) * ρ)) (g : DworkSpace p n ρ) :
    dworkUpShift k hk r (dworkFrob k hk f * g) = f * dworkUpShift k hk r g := by
  ext v; simp only [coeff_dworkUpShift, DworkSpace.coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun u : Fin n → ℕ => ∀ j, k ∣ u j)]
  · refine Finset.sum_nbij' (fun u j => u j / k) (fun w j => k * w j) ?_ ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, mem_multiIic] at hu ⊢; intro j
      have h1 : k * (u j / k) ≤ k * v j + r := by
        rw [Nat.mul_div_cancel' (hu.2 j)]; exact hu.1 j
      have hlt : k * (u j / k) < k * (v j + 1) := by rw [mul_add, mul_one]; omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
    · intro w hw; simp only [Finset.mem_filter, mem_multiIic] at hw ⊢
      exact ⟨fun j => (Nat.mul_le_mul_left k (hw j)).trans (Nat.le_add_right _ r),
        fun j => dvd_mul_right k (w j)⟩
    · intro u hu; exact funext fun j => Nat.mul_div_cancel' ((Finset.mem_filter.mp hu).2 j)
    · intro w _; exact funext fun j => Nat.mul_div_cancel_left (w j) hk
    · intro u hu
      simp only [Finset.mem_filter, mem_multiIic] at hu
      rw [coeff_dworkFrob, ite_eq_left_iff.mpr (fun h => absurd hu.2 h)]
      congr 2; ext j
      have h1 : k * (u j / k) = u j := Nat.mul_div_cancel' (hu.2 j)
      have hle : u j ≤ k * v j + r := hu.1 j
      have hlt : k * (u j / k) < k * (v j + 1) := by rw [h1, mul_add, mul_one]; omega
      have hle' : u j / k ≤ v j := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
      have hku : u j ≤ k * v j := by rw [← h1]; exact Nat.mul_le_mul_left k hle'
      simp only [Pi.sub_apply]
      rw [Nat.mul_sub, h1, Nat.sub_add_comm hku]
  · intro u _ hne; by_contra hnd; exact hne (by simp [coeff_dworkFrob, hnd])

lemma dworkUpShift_eulerOp (k : ℕ) (hk : 0 < k) (r : ℕ) (j : Fin n) (f : DworkSpace p n ρ) :
    dworkUpShift k hk r (DworkSpace.eulerOp j f) =
      (k : ℂ_[p]) • DworkSpace.eulerOp j (dworkUpShift k hk r f) +
        (r : ℂ_[p]) • dworkUpShift k hk r f := by
  ext v
  simp only [coeff_dworkUpShift, DworkSpace.coeff_eulerOp, DworkSpace.coeff_add,
    DworkSpace.coeff_smul, Nat.cast_add, Nat.cast_mul]
  ring

lemma dworkUp_eulerOp (k : ℕ) (hk : 0 < k) (j : Fin n) (f : DworkSpace p n ρ) :
    dworkUp k hk (DworkSpace.eulerOp j f) =
      (k : ℂ_[p]) • DworkSpace.eulerOp j (dworkUp k hk f) := by
  simpa [dworkUp] using dworkUpShift_eulerOp k hk 0 j f

lemma dworkUpShift_tElem_pow_mul_of_le {k r u : ℕ} (hk : 0 < k) (hur : u ≤ r)
    (g : DworkSpace p n ρ) :
    dworkUpShift k hk r ((DworkSpace.tElem : DworkSpace p n ρ) ^ u * g) =
      dworkUpShift k hk (r - u) g := by
  ext v; rw [coeff_dworkUpShift, coeff_dworkUpShift, DworkSpace.tElem_pow, DworkSpace.coeff_mul]
  rw [Finset.sum_eq_single (fun _ => u)]
  · rw [DworkSpace.coeff_monomial_same, one_mul]
    congr 1; ext j; simp only [Pi.sub_apply]; exact Nat.add_sub_assoc hur (k * v j)
  · intro w _ hw; rw [DworkSpace.coeff_monomial_ne hw, zero_mul]
  · intro hnot
    exact absurd (mem_multiIic.mpr fun j => hur.trans (Nat.le_add_left r (k * v j))) hnot

lemma dworkUpShift_tElem_pow_mul_of_gt {k r u : ℕ} (hk : 0 < k) (hru : r < u) (huk : u < k)
    (g : DworkSpace p n ρ) :
    dworkUpShift k hk r ((DworkSpace.tElem : DworkSpace p n ρ) ^ u * g) =
      DworkSpace.tElem * dworkUpShift k hk (k + r - u) g := by
  ext v
  rw [coeff_dworkUpShift, DworkSpace.tElem_pow, DworkSpace.coeff_mul,
    show (DworkSpace.tElem : DworkSpace p n ((k : ℝ) * ρ)) =
      DworkSpace.monomial (fun _ => 1) 1 from rfl, DworkSpace.coeff_mul]
  by_cases h1 : (fun _ : Fin n => 1) ≤ v
  · rw [Finset.sum_eq_single (fun _ => u), Finset.sum_eq_single (fun _ => 1)]
    · rw [DworkSpace.coeff_monomial_same, DworkSpace.coeff_monomial_same, one_mul, one_mul,
        coeff_dworkUpShift]
      congr 1; ext j
      have hvj : 1 ≤ v j := h1 j
      have hkj : k ≤ k * v j := Nat.le_mul_of_pos_right k hvj
      simp only [Pi.sub_apply]
      rw [Nat.mul_sub, mul_one]
      have hsub1 : k * v j - k + (k + r - u) = k * v j - k + k + r - u := by omega
      rw [hsub1, Nat.sub_add_cancel hkj]
    · intro w _ hw; rw [DworkSpace.coeff_monomial_ne hw, zero_mul]
    · exact fun hnot => absurd (mem_multiIic.mpr h1) hnot
    · intro w _ hw; rw [DworkSpace.coeff_monomial_ne hw, zero_mul]
    · exact fun hnot => absurd (mem_multiIic.mpr fun j => by
        have hkj : k ≤ k * v j := Nat.le_mul_of_pos_right k (h1 j)
        exact le_trans (le_of_lt huk) (hkj.trans (Nat.le_add_right _ r))) hnot
  · have hex : ∃ j : Fin n, v j = 0 := by
      by_contra hall; push Not at hall; exact h1 fun j => Nat.pos_of_ne_zero (hall j)
    obtain ⟨j₀, hj₀⟩ := hex
    have h0L : ∑ w ∈ multiIic (fun j => k * v j + r),
        (DworkSpace.monomial (fun _ => u) 1 : DworkSpace p n ρ).coeff w *
          g.coeff ((fun j => k * v j + r) - w) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have hne : w ≠ fun _ => u := fun heq => by
          have hle := mem_multiIic.mp hw j₀
          rw [heq, hj₀, mul_zero, zero_add] at hle; dsimp at hle; omega
        rw [DworkSpace.coeff_monomial_ne hne, zero_mul]
    have h0R : ∑ w ∈ multiIic v,
        (DworkSpace.monomial (fun _ => 1) 1 : DworkSpace p n ((k : ℝ) * ρ)).coeff w *
          (dworkUpShift k hk (k + r - u) g).coeff (v - w) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have hne : w ≠ fun _ => 1 := fun heq => h1 (heq ▸ mem_multiIic.mp hw)
        rw [DworkSpace.coeff_monomial_ne hne, zero_mul]
    rw [h0L, h0R]

lemma dworkUpShift_mul_ofTateDisk [NeZero n] {k r : ℕ} (hk : 0 < k) (hr : r < k)
    (a : TateDisk p (dworkRadius p n ρ)) (g : DworkSpace p n ρ) :
    dworkUpShift k hk r (DworkSpace.ofTateDisk a * g) =
      ∑ u : Fin k,
        if u.val ≤ r then
          DworkSpace.ofTateDisk (TateDisk.restrict (le_of_eq (dworkRadius_mul k n ρ))
            (tateUShift k hk u.val a)) * dworkUpShift k hk (r - u.val) g
        else
          DworkSpace.ofTateDisk (TateDisk.T * TateDisk.restrict (le_of_eq (dworkRadius_mul k n ρ))
            (tateUShift k hk u.val a)) * dworkUpShift k hk (k + r - u.val) g := by
  have ha := tateDisk_eq_sum_frob_tateUShift k hk a
  conv_lhs => rw [ha]
  rw [map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul (DworkSpace.ofTateDisk (p := p)), map_pow (DworkSpace.ofTateDisk (p := p)),
    DworkSpace.ofTateDisk_T]
  set b : TateDisk p (dworkRadius p n ((k : ℝ) * ρ)) :=
    TateDisk.restrict (le_of_eq (dworkRadius_mul k n ρ)) (tateUShift k hk u.val a)
  have hfrob : (DworkSpace.ofTateDisk (TateDisk.frob k hk (tateUShift k hk u.val a)) :
      DworkSpace p n ρ) = dworkFrob k hk (DworkSpace.ofTateDisk b) := by
    rw [dworkFrob_ofTateDisk]; congr 1
  rw [hfrob, show (DworkSpace.tElem : DworkSpace p n ρ) ^ u.val *
      dworkFrob k hk (DworkSpace.ofTateDisk b) * g =
      dworkFrob k hk (DworkSpace.ofTateDisk b) *
        ((DworkSpace.tElem : DworkSpace p n ρ) ^ u.val * g) by ring,
    dworkUpShift_mul_dworkFrob hk hr]
  split_ifs with h
  · rw [dworkUpShift_tElem_pow_mul_of_le hk h]
  · rw [dworkUpShift_tElem_pow_mul_of_gt hk (lt_of_not_ge h) u.isLt,
      map_mul (DworkSpace.ofTateDisk (p := p)), DworkSpace.ofTateDisk_T]
    ring

end MultivariateOperators

/-! ### Part 3: Splitting Series `dworkThetaSeries` and Dwork Operators -/

section SplittingCoeff

/-- Signed 1-variable Dwork splitting coefficient: `E_p(γ x)` for `s = 1`, `E_p(γ x)^{-1}` for
`s = -1`. -/
def dworkThetaCoeff (p : ℕ) [Fact p.Prime] (s : ℤˣ) (k : ℕ) : ℂ_[p] :=
  (if s = 1 then (artinHasseCoeff p k : ℂ_[p]) else (artinHasseInvCoeff p k : ℂ_[p])) *
    (dworkGamma p) ^ k

/-- Signed 1-variable splitting evaluation `θ_s(y) = E_p(γ y)^s`. -/
def dworkThetaSigned (p : ℕ) [Fact p.Prime] (s : ℤˣ) (y : ℂ_[p]) : ℂ_[p] :=
  if s = 1 then dworkTheta p y else dworkThetaInv p y

@[simp] lemma dworkThetaCoeff_zero (p : ℕ) [Fact p.Prime] (s : ℤˣ) :
    dworkThetaCoeff p s 0 = 1 := by simp [dworkThetaCoeff]

@[simp] lemma dworkThetaSigned_one (p : ℕ) [Fact p.Prime] (y : ℂ_[p]) :
    dworkThetaSigned p 1 y = dworkTheta p y := rfl

@[simp] lemma dworkThetaSigned_neg_one (p : ℕ) [Fact p.Prime] (y : ℂ_[p]) :
    dworkThetaSigned p (-1) y = dworkThetaInv p y := by simp [dworkThetaSigned]

lemma norm_dworkThetaCoeff_le (p : ℕ) [Fact p.Prime] (s : ℤˣ) (k : ℕ) :
    ‖dworkThetaCoeff p s k‖ ≤ (p : ℝ) ^ (-(k : ℝ) / ((p : ℝ) - 1)) := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [dworkThetaCoeff, norm_mul, norm_pow, norm_dworkGamma, ← Real.rpow_natCast,
    ← Real.rpow_mul hp.le]
  have h1 : ‖if s = 1 then (artinHasseCoeff p k : ℂ_[p]) else (artinHasseInvCoeff p k : ℂ_[p])‖ ≤
      1 := by
    split_ifs
    · exact norm_artinHasseCoeff_le_one k
    · exact norm_artinHasseInvCoeff_le_one k
  refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [one_mul]; congr 1; ring

private lemma mul_dworkThetaCoeff_eq (p : ℕ) [Fact p.Prime] (s : ℤˣ) (k : ℕ) :
    (k : ℂ_[p]) * dworkThetaCoeff p s k =
      ((s : ℤ) : ℂ_[p]) *
        ∑ ij ∈ Finset.antidiagonal k,
          (if ij.1 ≠ 0 ∧ p ^ Nat.log p ij.1 = ij.1 then (dworkGamma p) ^ ij.1 else 0) *
            dworkThetaCoeff p s ij.2 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hps : ∀ (f : PowerSeries ℚ) (c : ℚ),
      PowerSeries.X * PowerSeries.derivative f = (c • primePowIndicator p) * f →
      ((k : ℂ_[p]) * ((PowerSeries.coeff k f : ℚ) : ℂ_[p])) * (dworkGamma p) ^ k =
        (c : ℂ_[p]) * ∑ ij ∈ Finset.antidiagonal k,
          (if ij.1 ≠ 0 ∧ p ^ Nat.log p ij.1 = ij.1 then (dworkGamma p) ^ ij.1 else 0) *
            (((PowerSeries.coeff ij.2 f : ℚ) : ℂ_[p]) * (dworkGamma p) ^ ij.2) := by
    intro f c hf
    have hcoeff : (k : ℚ) * PowerSeries.coeff k f =
        c * PowerSeries.coeff k (primePowIndicator p * f) := by
      have h := congr_arg (PowerSeries.coeff k) hf
      rw [smul_mul_assoc, map_smul, smul_eq_mul] at h
      cases k with
      | zero => simp only [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_X_mul] at h ⊢; exact h
      | succ k =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
          push_cast; linear_combination h
    have hcast := congr_arg (fun q : ℚ => (q : ℂ_[p]) * (dworkGamma p) ^ k) hcoeff
    simp only [Rat.cast_mul, Rat.cast_natCast, PowerSeries.coeff_mul, Rat.cast_sum,
      Finset.sum_mul, Finset.mul_sum] at hcast
    rw [hcast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    rw [coeff_primePowIndicator]
    split_ifs
    · rw [Rat.cast_one, one_mul, ← hsum, pow_add]; ring
    · simp
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa [dworkThetaCoeff, mul_assoc] using
      hps (artinHasseSeries p) 1 (by simpa using X_mul_derivative_artinHasseSeries hp)
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simpa [dworkThetaCoeff, hne, mul_assoc] using
      hps (artinHasseInvSeries p) (-1)
        (by simpa [neg_smul] using X_mul_derivative_artinHasseInvSeries hp)

end SplittingCoeff

section SplittingSeries

variable {p : ℕ} [Fact p.Prime]

/-- Multivariate Dwork splitting series `Θ_s(x_0, …, x_{n-1}) = ∏_j E_p(γ x_j)^s` in
`DworkSpace p n ρ` (`ρ < 1 / (p - 1)`). -/
def dworkThetaSeries {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) (s : ℤˣ) :
    DworkSpace p n ρ :=
  DworkSpace.ofFun (fun v => ∏ j : Fin n, dworkThetaCoeff p s (v j)) <| by
    have hp : p.Prime := Fact.out
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    set δ : ℝ := 1 / ((p : ℝ) - 1) - ρ
    have hlt : (p : ℝ) ^ (-δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr (sub_pos.mpr hρ))
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp_pos.le _) hlt)) ε hε
    set S : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n => Finset.range N
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (dworkWeight p n ρ v).property.le)]
    have hge : N ≤ ∑ j : Fin n, v j := by
      by_contra hltN
      apply hv; rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j; rw [Finset.mem_range]
      exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        (lt_of_not_ge hltN)
    have hbd : ‖∏ j : Fin n, dworkThetaCoeff p s (v j)‖ * (dworkWeight p n ρ v).val ≤
        ((p : ℝ) ^ (-δ)) ^ (∑ j : Fin n, v j) := by
      rw [norm_prod, dworkWeight_val, Finset.mul_sum, Real.rpow_sum_of_pos hp_pos,
        ← Finset.prod_mul_distrib]
      calc ∏ j : Fin n, ‖dworkThetaCoeff p s (v j)‖ * (p : ℝ) ^ (ρ * (v j : ℝ))
          ≤ ∏ j : Fin n, (p : ℝ) ^ (-(v j : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ (ρ * (v j : ℝ)) :=
            Finset.prod_le_prod₀ (fun j _ => mul_nonneg (norm_nonneg _)
              (Real.rpow_nonneg hp_pos.le _))
              (fun j _ => mul_le_mul_of_nonneg_right (norm_dworkThetaCoeff_le p s (v j))
                (Real.rpow_nonneg hp_pos.le _))
        _ = ∏ j : Fin n, ((p : ℝ) ^ (-δ)) ^ (v j) := Finset.prod_congr rfl fun j _ => by
            rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
            congr 1; simp only [δ]; ring
        _ = ((p : ℝ) ^ (-δ)) ^ (∑ j : Fin n, v j) := by rw [Finset.prod_pow_eq_pow_sum]
    have hval := hN _ hge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hp_pos.le _) _)] at hval
    exact hbd.trans_lt hval

@[simp] lemma coeff_dworkThetaSeries {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) (s : ℤˣ)
    (v : Fin n → ℕ) :
    (dworkThetaSeries hρ s).coeff v = ∏ j : Fin n, dworkThetaCoeff p s (v j) := rfl

lemma dworkThetaSeries_mul_neg {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) (s : ℤˣ) :
    (dworkThetaSeries hρ s : DworkSpace p n ρ) * dworkThetaSeries hρ (-s) = 1 := by
  ext v; rw [DworkSpace.coeff_mul, DworkSpace.coeff_one]
  have h1 : ∀ k : ℕ, (∑ a ∈ Finset.Iic k, dworkThetaCoeff p s a * dworkThetaCoeff p (-s) (k - a)) =
      if k = 0 then 1 else 0 := fun k => by
    have hanti : (∑ a ∈ Finset.Iic k, dworkThetaCoeff p s a * dworkThetaCoeff p (-s) (k - a)) =
        ∑ ij ∈ Finset.antidiagonal k, dworkThetaCoeff p s ij.1 * dworkThetaCoeff p (-s) ij.2 :=
      Finset.sum_nbij' (fun a => (a, k - a)) Prod.fst
        (fun a ha => Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (Finset.mem_Iic.mp ha)))
        (fun ij hij => Finset.mem_Iic.mpr (by have := Finset.mem_antidiagonal.mp hij; omega))
        (fun _ _ => rfl)
        (fun ij hij => Prod.ext rfl (by have := Finset.mem_antidiagonal.mp hij; dsimp; omega))
        (fun _ _ => rfl)
    rw [hanti]
    have hprod : (∑ ij ∈ Finset.antidiagonal k,
        dworkThetaCoeff p s ij.1 * dworkThetaCoeff p (-s) ij.2) =
        ((PowerSeries.coeff k (artinHasseSeries p * artinHasseInvSeries p) : ℚ) : ℂ_[p]) *
          (dworkGamma p) ^ k := by
      rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      rcases Int.units_eq_one_or s with rfl | rfl
      · refine Finset.sum_congr rfl fun ij hij => ?_
        have hadd := Finset.mem_antidiagonal.mp hij
        simp only [dworkThetaCoeff, ↓reduceIte, hne, Rat.cast_mul, coeff_artinHasseSeries,
          coeff_artinHasseInvSeries]
        rw [← hadd, pow_add]; ring
      · refine Finset.sum_nbij' Prod.swap Prod.swap
          (fun ij hij => Finset.mem_antidiagonal.mpr
            (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hij))
          (fun ij hij => Finset.mem_antidiagonal.mpr
            (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hij))
          (fun _ _ => rfl) (fun _ _ => rfl) fun ij hij => ?_
        have hadd := Finset.mem_antidiagonal.mp hij
        simp only [dworkThetaCoeff, neg_neg, ↓reduceIte, hne, Rat.cast_mul,
          coeff_artinHasseSeries, coeff_artinHasseInvSeries, Prod.fst_swap, Prod.snd_swap]
        rw [← hadd, pow_add]; ring
    rw [hprod, artinHasseSeries_mul_inv, PowerSeries.coeff_one]
    split_ifs with hk0
    · subst hk0; simp
    · simp
  have hpi : ∑ u ∈ multiIic v, (∏ j : Fin n, dworkThetaCoeff p s (u j)) *
      (∏ j : Fin n, dworkThetaCoeff p (-s) ((v - u) j)) =
      ∏ j : Fin n, ∑ a ∈ Finset.Iic (v j),
        dworkThetaCoeff p s a * dworkThetaCoeff p (-s) (v j - a) := by
    rw [Finset.prod_univ_sum]
    simp_rw [← Finset.prod_mul_distrib]
    have hset : multiIic v = Fintype.piFinset (fun j => Finset.Iic (v j)) := by
      ext u
      simp only [mem_multiIic, Fintype.mem_piFinset, Finset.mem_Iic]
      exact Iff.rfl
    exact Finset.sum_congr hset fun u _ => rfl
  simp_rw [coeff_dworkThetaSeries]
  rw [hpi]; simp_rw [h1]
  by_cases hv : v = 0
  · subst hv; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
    have hex : ∃ j, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h => absurd h hj)

lemma eval_dworkThetaSeries {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) (s : ℤˣ)
    (x : Fin n → ℂ_[p]) (hx : ∀ l, ‖x l‖ ≤ (p : ℝ) ^ ρ) :
    DworkSpace.eval x hx (dworkThetaSeries hρ s) = ∏ j : Fin n, dworkThetaSigned p s (x j) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1d : ∀ y : ℂ_[p], ‖y‖ ≤ (p : ℝ) ^ ρ →
      (∑' k : ℕ, dworkThetaCoeff p s k * y ^ k) = dworkThetaSigned p s y := fun y hy => by
    have hterm : ∀ k : ℕ, dworkThetaCoeff p s k * y ^ k =
        (if s = 1 then (artinHasseCoeff p k : ℂ_[p]) else (artinHasseInvCoeff p k : ℂ_[p])) *
          (dworkGamma p * y) ^ k := fun k => by rw [dworkThetaCoeff, mul_pow, mul_assoc]
    simp_rw [hterm]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [dworkThetaSigned_one, dworkTheta_def]; simp
    · rw [dworkThetaSigned_neg_one]
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [hne, ↓reduceIte]; rfl
  have h1d_norm : ∀ y : ℂ_[p], ‖y‖ ≤ (p : ℝ) ^ ρ →
      Summable (fun k : ℕ => ‖dworkThetaCoeff p s k * y ^ k‖) := fun y hy => by
    set δ : ℝ := 1 / ((p : ℝ) - 1) - ρ
    have hlt : (p : ℝ) ^ (-δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr (sub_pos.mpr hρ))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (Real.rpow_nonneg hp_pos.le _) hlt)
    rw [norm_mul, norm_pow]
    calc ‖dworkThetaCoeff p s k‖ * ‖y‖ ^ k
        ≤ (p : ℝ) ^ (-(k : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) ^ ρ) ^ k :=
          mul_le_mul (norm_dworkThetaCoeff_le p s k)
            (pow_le_pow_left₀ (norm_nonneg y) hy k) (pow_nonneg (norm_nonneg y) k)
            (Real.rpow_nonneg hp_pos.le _)
      _ = ((p : ℝ) ^ (-δ)) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos,
            ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
          congr 1; simp only [δ]; ring
  have hmain : ∀ (m : ℕ) (y : Fin m → ℂ_[p]) (_hy : ∀ l, ‖y l‖ ≤ (p : ℝ) ^ ρ),
      Summable (fun v : Fin m → ℕ => ‖∏ j : Fin m, dworkThetaCoeff p s (v j) * y j ^ v j‖) ∧
      (∑' v : Fin m → ℕ, ∏ j : Fin m, dworkThetaCoeff p s (v j) * y j ^ v j) =
        ∏ j : Fin m, dworkThetaSigned p s (y j) := by
    intro m; induction m with
    | zero =>
        intro y _
        refine ⟨Summable.of_finite, ?_⟩
        rw [tsum_eq_single (0 : Fin 0 → ℕ) (fun v hv => absurd (Subsingleton.elim v 0) hv)]
        simp
    | succ m ih =>
        intro y hy
        let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
          { toFun := fun kw => Fin.cons kw.1 kw.2
            invFun := fun v => (v 0, fun j => v j.succ)
            left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
            right_inv := fun _ => funext fun j => Fin.cases rfl (fun _ => rfl) j }
        have hterm : ∀ kw : ℕ × (Fin m → ℕ),
            (∏ j : Fin (m + 1), dworkThetaCoeff p s (e kw j) * y j ^ e kw j) =
            (dworkThetaCoeff p s kw.1 * y 0 ^ kw.1) *
              (∏ j : Fin m, dworkThetaCoeff p s (kw.2 j) * y j.succ ^ kw.2 j) := fun kw => by
          rw [Fin.prod_univ_succ]; rfl
        have h1 := h1d_norm (y 0) (hy 0)
        have h2 := ih (fun j => y j.succ) (fun j => hy j.succ)
        constructor
        · rw [← e.summable_iff]
          exact (h1.mul_norm h2.1).congr fun kw => by dsimp only [Function.comp_apply]; rw [hterm]
        · rw [← e.tsum_eq]
          simp_rw [hterm]
          rw [← tsum_mul_tsum_of_summable_norm h1 h2.1, h1d (y 0) (hy 0), h2.2,
            Fin.prod_univ_succ]
  change ∑' v : Fin n → ℕ, (∏ j, dworkThetaCoeff p s (v j)) * ∏ j, x j ^ v j = _
  simp_rw [← Finset.prod_mul_distrib]
  exact (hmain n x hx).2

private lemma coeff_etaElem_eq {n : ℕ} {ρ : ℝ} (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1))
    (j : Fin n) (v : Fin n → ℕ) :
    (DworkSpace.etaElem hρ j).coeff v =
      if v = Pi.single j (v j) ∧ v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j then
        dworkEtaCoeff p (Nat.log p (v j))
      else 0 := by
  have hp : p.Prime := Fact.out
  have heta : DworkSpace.etaElem hρ j =
      ∑' k : ℕ, (DworkSpace.monomial (Pi.single j (p ^ k)) (dworkEtaCoeff p k) :
        DworkSpace p n ρ) := rfl
  rw [heta, ← DworkSpace.coordCLM_apply v,
    ContinuousLinearMap.map_tsum (DworkSpace.coordCLM v) (DworkSpace.summable_etaTerm hρ j)]
  split_ifs with h
  · obtain ⟨hs, _, hlog⟩ := h
    rw [tsum_eq_single (Nat.log p (v j))]
    · rw [DworkSpace.coordCLM_apply, hlog, ← hs, DworkSpace.coeff_monomial_same]
    · intro k hk
      have hne : v ≠ Pi.single j (p ^ k) := fun heq => hk <| by
        have := congr_fun heq j; simp only [Pi.single_eq_same] at this
        rw [this, Nat.log_pow hp.one_lt]
      simp [DworkSpace.coeff_monomial_ne hne]
  · have h0 : ∀ k : ℕ, DworkSpace.coordCLM v
        (DworkSpace.monomial (Pi.single j (p ^ k)) (dworkEtaCoeff p k) :
          DworkSpace p n ρ) = 0 := fun k => by
      have hne : v ≠ Pi.single j (p ^ k) := fun heq => h <| by
        have hvj : v j = p ^ k := by simpa using congr_fun heq j
        exact ⟨by rw [heq, Pi.single_eq_same], hvj ▸ (pow_pos hp.pos k).ne',
          by rw [hvj, Nat.log_pow hp.one_lt]⟩
      simp [DworkSpace.coeff_monomial_ne hne]
    simp_rw [h0]; exact tsum_zero

private lemma coeff_etaElem_sub_p_frob {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1))
    (j : Fin n) (v : Fin n → ℕ) :
    (DworkSpace.etaElem (rho_lt_p_div_sub_one hρ) j -
      (p : ℂ_[p]) • dworkFrob p (Fact.out : p.Prime).pos
        (DworkSpace.etaElem (p_mul_rho_lt_p_div_sub_one hρ) j)).coeff v =
      if v = Pi.single j (v j) ∧ v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j then
        (dworkGamma p) ^ (v j)
      else 0 := by
  have hp : p.Prime := Fact.out
  rw [DworkSpace.coeff_sub, DworkSpace.coeff_smul, coeff_etaElem_eq, coeff_dworkFrob]
  by_cases hs : v = Pi.single j (v j)
  · by_cases hpow : v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j
    · obtain ⟨hne0, hlog⟩ := hpow
      have hcond : v = Pi.single j (v j) ∧ v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j := ⟨hs, hne0, hlog⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
        ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      cases hL : Nat.log p (v j) with
      | zero =>
          have hv1 : v j = 1 := by rw [← hlog, hL, pow_zero]
          have hnd : ¬ ∀ l, p ∣ v l := fun h => by
            have := h j; rw [hv1] at this
            exact absurd (Nat.le_of_dvd one_pos this) (by have := hp.one_lt; omega)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnd), mul_zero, sub_zero,
            dworkEtaCoeff_zero, hv1, pow_one]
      | succ k =>
          have hvk : v j = p ^ (k + 1) := by rw [← hlog, hL]
          have hdiv : ∀ l, p ∣ v l := fun l => by
            by_cases hlj : l = j
            · subst hlj; rw [hvk]; exact dvd_pow_self p (Nat.succ_ne_zero k)
            · rw [hs, Pi.single_eq_of_ne hlj]; exact dvd_zero p
          rw [ite_eq_left_iff.mpr (fun h => absurd hdiv h), coeff_etaElem_eq]
          have hq : (fun l => v l / p) = Pi.single j (p ^ k) := funext fun l => by
            by_cases hlj : l = j
            · subst hlj; rw [hvk, pow_succ', Nat.mul_div_cancel_left _ hp.pos, Pi.single_eq_same]
            · rw [hs, Pi.single_eq_of_ne hlj, Nat.zero_div, Pi.single_eq_of_ne hlj]
          have hqj : v j / p = p ^ k := by simpa using congr_fun hq j
          have hqcond : (fun l => v l / p) = Pi.single j (v j / p) ∧
              v j / p ≠ 0 ∧ p ^ Nat.log p (v j / p) = v j / p :=
            ⟨by rw [hq, hqj], hqj ▸ (pow_pos hp.pos k).ne', by rw [hqj, Nat.log_pow hp.one_lt]⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hqcond h), hqj, Nat.log_pow hp.one_lt,
            dworkEtaCoeff_sub k, hvk]
    · have hnot : ¬ (v = Pi.single j (v j) ∧ v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j) :=
        fun h => hpow h.2
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
        ite_eq_right_iff.mpr (fun h => absurd h hnot)]
      split_ifs with hdiv
      · rw [coeff_etaElem_eq]; split_ifs with hq
        · exfalso; apply hpow
          have h1 : v j = p * (v j / p) := (Nat.mul_div_cancel' (hdiv j)).symm
          have h2 : p ^ (Nat.log p (v j / p) + 1) = v j := by rw [pow_succ', hq.2.2, ← h1]
          exact ⟨h2 ▸ (pow_pos hp.pos _).ne', by rw [← h2, Nat.log_pow hp.one_lt]⟩
        · simp
      · simp
  · have hnot : ¬ (v = Pi.single j (v j) ∧ v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j) :=
      fun h => hs h.1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
      ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    split_ifs with hdiv
    · rw [coeff_etaElem_eq]; split_ifs with hq
      · exfalso; apply hs; ext l
        by_cases hlj : l = j
        · subst hlj; simp
        · have hql := congr_fun hq.1 l
          simp only [Pi.single_eq_of_ne hlj] at hql
          rw [← Nat.mul_div_cancel' (hdiv l), hql, mul_zero, Pi.single_eq_of_ne hlj]
      · simp
    · simp

/-- Exact logarithmic derivative of `dworkThetaSeries`:
`eulerOp j Θ_s = (s • (η(x_j) - p • Φ_p(η(x_j)))) * Θ_s`. -/
lemma eulerOp_dworkThetaSeries {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) (s : ℤˣ)
    (j : Fin n) :
    DworkSpace.eulerOp j (dworkThetaSeries hρ s) =
      (((s : ℤ) : ℂ_[p]) •
        (DworkSpace.etaElem (rho_lt_p_div_sub_one hρ) j -
          (p : ℂ_[p]) • dworkFrob p (Fact.out : p.Prime).pos
            (DworkSpace.etaElem (p_mul_rho_lt_p_div_sub_one hρ) j))) *
        dworkThetaSeries hρ s := by
  ext v
  rw [DworkSpace.coeff_eulerOp, DworkSpace.coeff_mul, coeff_dworkThetaSeries]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc,
    mul_dworkThetaCoeff_eq p s (v j), mul_assoc, Finset.sum_mul]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun u : Fin n → ℕ => u = Pi.single j (u j))]
  · rw [show ∑ u ∈ (multiIic v).filter (fun u => u = Pi.single j (u j)),
        ((((s : ℤ) : ℂ_[p]) • (DworkSpace.etaElem (rho_lt_p_div_sub_one hρ) j -
          (p : ℂ_[p]) • dworkFrob p (Fact.out : p.Prime).pos
            (DworkSpace.etaElem (p_mul_rho_lt_p_div_sub_one hρ) j))).coeff u *
          (dworkThetaSeries hρ s).coeff (v - u)) =
      ((s : ℤ) : ℂ_[p]) * ∑ u ∈ (multiIic v).filter (fun u => u = Pi.single j (u j)),
        ((DworkSpace.etaElem (rho_lt_p_div_sub_one hρ) j -
          (p : ℂ_[p]) • dworkFrob p (Fact.out : p.Prime).pos
            (DworkSpace.etaElem (p_mul_rho_lt_p_div_sub_one hρ) j)).coeff u *
          (dworkThetaSeries hρ s).coeff (v - u)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
        rw [DworkSpace.coeff_smul, mul_assoc]]
    congr 1
    refine Finset.sum_nbij' (fun u => (u j, v j - u j)) (fun ij => Pi.single j ij.1)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, mem_multiIic] at hu
      exact Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (hu.1 j))
    · intro ij hij; have hadd := Finset.mem_antidiagonal.mp hij
      simp only [Finset.mem_filter, mem_multiIic]
      refine ⟨fun i => ?_, by ext l; by_cases hlj : l = j <;> simp [hlj]⟩
      by_cases hij' : i = j
      · subst hij'; simp; omega
      · simp [Pi.single_eq_of_ne hij']
    · intro u hu; exact (Finset.mem_filter.mp hu).2.symm
    · intro ij hij; have hadd := Finset.mem_antidiagonal.mp hij
      ext <;> simp; omega
    · intro u hu
      have hus : u = Pi.single j (u j) := (Finset.mem_filter.mp hu).2
      rw [coeff_etaElem_sub_p_frob hρ, coeff_dworkThetaSeries,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hprod_eq : ∏ l ∈ Finset.univ.erase j, dworkThetaCoeff p s ((v - u) l) =
          ∏ l ∈ Finset.univ.erase j, dworkThetaCoeff p s (v l) :=
        Finset.prod_congr rfl fun l hl => by
          have hlj : l ≠ j := Finset.ne_of_mem_erase hl
          have hul : u l = 0 := by rw [hus, Pi.single_eq_of_ne hlj]
          simp [Pi.sub_apply, hul]
      rw [hprod_eq, Pi.sub_apply, ← mul_assoc]
      congr 2
      by_cases hp2 : u j ≠ 0 ∧ p ^ Nat.log p (u j) = u j
      · have hp1 : u = Pi.single j (u j) ∧ u j ≠ 0 ∧ p ^ Nat.log p (u j) = u j := ⟨hus, hp2⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hp1 h),
          ite_eq_left_iff.mpr (fun h => absurd hp2 h)]
      · have hp1 : ¬ (u = Pi.single j (u j) ∧ u j ≠ 0 ∧ p ^ Nat.log p (u j) = u j) :=
          fun h => hp2 h.2
        rw [ite_eq_right_iff.mpr (fun h => absurd h hp1),
          ite_eq_right_iff.mpr (fun h => absurd h hp2)]
  · intro u _ hne; by_contra hns; apply hne
    rw [DworkSpace.coeff_smul, coeff_etaElem_sub_p_frob hρ,
      ite_eq_right_iff.mpr (fun h => absurd h.1 hns), mul_zero, zero_mul]

end SplittingSeries

section AlphaOps

/-- Iterated `d`-step splitting series `Θ_s^{(d)} = ∏_{r < d} Φ_{p^r}(Θ_s)` on radius
`dworkCQ p d`. -/
def dworkThetaSeriesQ (p n : ℕ) [Fact p.Prime] (s : ℤˣ) :
    (d : ℕ) → DworkSpace p n (dworkCQ p d)
  | 0 => 1
  | 1 => dworkThetaSeries dworkC_lt_inv_sub_one s
  | d + 2 =>
      dworkFrob p (Fact.out : p.Prime).pos
          (DworkSpace.restrict (le_of_eq (p_mul_dworkCQ_succ p (Nat.succ_pos d)))
            (dworkThetaSeriesQ p n s (d + 1))) *
        DworkSpace.restrict (dworkCQ_le_dworkC p (d + 2))
          (dworkThetaSeries dworkC_lt_inv_sub_one s)

@[simp] lemma dworkThetaSeriesQ_zero (p n : ℕ) [Fact p.Prime] (s : ℤˣ) :
    dworkThetaSeriesQ p n s 0 = 1 := rfl

@[simp] lemma dworkThetaSeriesQ_one (p n : ℕ) [Fact p.Prime] (s : ℤˣ) :
    dworkThetaSeriesQ p n s 1 = dworkThetaSeries dworkC_lt_inv_sub_one s := rfl

lemma dworkThetaSeriesQ_succ (p n : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d) :
    dworkThetaSeriesQ p n s (d + 1) =
      dworkFrob p (Fact.out : p.Prime).pos
          (DworkSpace.restrict (le_of_eq (p_mul_dworkCQ_succ p hd))
            (dworkThetaSeriesQ p n s d)) *
        DworkSpace.restrict (dworkCQ_le_dworkC p (d + 1))
          (dworkThetaSeries dworkC_lt_inv_sub_one s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); rfl

lemma eval_dworkThetaSeriesQ (p n : ℕ) [Fact p.Prime] (s : ℤˣ) (d : ℕ)
    (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ (dworkCQ p d)) :
    DworkSpace.eval x hx (dworkThetaSeriesQ p n s d) =
      ∏ r ∈ Finset.range d, ∏ j : Fin n, dworkThetaSigned p s (x j ^ (p ^ r)) := by
  induction d generalizing x with
  | zero => rw [dworkThetaSeriesQ_zero, map_one, Finset.range_zero, Finset.prod_empty]
  | succ d ih =>
      cases d with
      | zero =>
          have hx' : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ dworkC p := hx
          exact (eval_dworkThetaSeries dworkC_lt_inv_sub_one s x hx').trans (by simp)
      | succ d =>
          have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
          rw [dworkThetaSeriesQ_succ p n s (Nat.succ_pos d), map_mul, eval_dworkFrob]
          have hx' : ∀ j, ‖x j ^ p‖ ≤ (p : ℝ) ^ (dworkCQ p (d + 1)) := fun j => by
            rw [norm_pow, ← p_mul_dworkCQ_succ p (Nat.succ_pos d), mul_comm, Real.rpow_mul hp.le,
              Real.rpow_natCast]
            exact pow_le_pow_left₀ (norm_nonneg _) (hx j) p
          have hx0 : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ (dworkC p) := fun j =>
            (hx j).trans (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (dworkCQ_le_dworkC p (d + 2)))
          change DworkSpace.eval (fun j => x j ^ p) hx' (dworkThetaSeriesQ p n s (d + 1)) *
              DworkSpace.eval x hx0 (dworkThetaSeries dworkC_lt_inv_sub_one s) = _
          rw [ih (fun j => x j ^ p) hx', eval_dworkThetaSeries dworkC_lt_inv_sub_one s x hx0]
          symm
          rw [Finset.prod_range_succ']
          simp only [pow_zero, pow_one, ← pow_mul, ← pow_succ']

/-- Shifted Dwork `p`-Frobenius operator `α_{p, r}^s = U_{p, r} ∘ mul(Θ_s) ∘ restrict`. -/
def dworkAlphaPShift (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (r : ℕ) :
    DworkSpace p (m + 1) ((p : ℝ) * dworkC p) →L[ℂ_[p]]
      DworkSpace p (m + 1) ((p : ℝ) * dworkC p) :=
  (dworkUpShift p (Fact.out : p.Prime).pos r).comp
    ((DworkSpace.mulLeftCLM (dworkThetaSeries dworkC_lt_inv_sub_one s)).comp
      (DworkSpace.restrictCLM dworkC_le_p_mul_dworkC))

/-- Dwork `p`-Frobenius operator `α_p^s = U_p ∘ mul(Θ_s) ∘ restrict`. -/
def dworkAlphaP (p m : ℕ) [Fact p.Prime] (s : ℤˣ) :
    DworkSpace p (m + 1) ((p : ℝ) * dworkC p) →L[ℂ_[p]]
      DworkSpace p (m + 1) ((p : ℝ) * dworkC p) :=
  dworkAlphaPShift p m s 0

lemma dworkAlphaP_eq_shift_zero (p m : ℕ) [Fact p.Prime] (s : ℤˣ) :
    dworkAlphaP p m s = dworkAlphaPShift p m s 0 := rfl

@[simp] lemma dworkAlphaPShift_apply (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (r : ℕ)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaPShift p m s r f =
      dworkUpShift p (Fact.out : p.Prime).pos r
        (dworkThetaSeries dworkC_lt_inv_sub_one s *
          DworkSpace.restrict dworkC_le_p_mul_dworkC f) := rfl

@[simp] lemma dworkAlphaP_apply (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaP p m s f =
      dworkUp p (Fact.out : p.Prime).pos
        (dworkThetaSeries dworkC_lt_inv_sub_one s *
          DworkSpace.restrict dworkC_le_p_mul_dworkC f) := rfl

/-- Shifted `p^d`-Frobenius operator `α_{p^d, r}^s = U_{p^d, r} ∘ mul(Θ_s^{(d)}) ∘ restrict`
(`1 ≤ d`). -/
def dworkAlphaQShift (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    DworkSpace p (m + 1) ((p : ℝ) * dworkC p) →L[ℂ_[p]]
      DworkSpace p (m + 1) ((p : ℝ) * dworkC p) :=
  (DworkSpace.restrictCLM (le_of_eq (pow_mul_dworkCQ p hd).symm)).comp
    ((dworkUpShift (p ^ d) (Nat.pow_pos (Fact.out : p.Prime).pos) r).comp
      ((DworkSpace.mulLeftCLM (dworkThetaSeriesQ p (m + 1) s d)).comp
        (DworkSpace.restrictCLM (dworkCQ_le_p_mul_dworkC p d))))

@[simp] lemma coeff_dworkAlphaQShift (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d)
    (r : ℕ) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) (v : Fin (m + 1) → ℕ) :
    (dworkAlphaQShift p m s hd r f).coeff v =
      (dworkThetaSeriesQ p (m + 1) s d *
        DworkSpace.restrict (dworkCQ_le_p_mul_dworkC p d) f).coeff (fun j => p ^ d * v j + r) := rfl

lemma dworkAlphaQShift_one (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (r : ℕ) :
    dworkAlphaQShift p m s (le_refl 1) r = dworkAlphaPShift p m s r := by
  ext f v
  simp only [coeff_dworkAlphaQShift, dworkAlphaPShift_apply, coeff_dworkUpShift, pow_one,
    dworkThetaSeriesQ_one]
  rfl

/-- Composition law `α_{p^{d+1}, p v + u}^s = α_{p^d, v}^s ∘ α_{p, u}^s` for `u < p`. -/
lemma dworkAlphaQShift_succ_comp (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d)
    (v : ℕ) {u : ℕ} (hu : u < p) :
    dworkAlphaQShift p m s (Nat.le_succ_of_le hd) (p * v + u) =
      (dworkAlphaQShift p m s hd v).comp (dworkAlphaPShift p m s u) := by
  have hp : p.Prime := Fact.out
  ext f w
  simp only [ContinuousLinearMap.comp_apply, coeff_dworkAlphaQShift]
  rw [dworkThetaSeriesQ_succ p (m + 1) s hd, mul_assoc]
  set g : DworkSpace p (m + 1) (dworkC p) :=
    dworkThetaSeries dworkC_lt_inv_sub_one s * DworkSpace.restrict dworkC_le_p_mul_dworkC f
  have hres_g : DworkSpace.restrict (dworkCQ_le_dworkC p (d + 1))
        (dworkThetaSeries dworkC_lt_inv_sub_one s) *
      DworkSpace.restrict (dworkCQ_le_p_mul_dworkC p (d + 1)) f =
      DworkSpace.restrict (dworkCQ_le_dworkC p (d + 1)) g := DworkSpace.ext fun _ => rfl
  rw [hres_g, DworkSpace.coeff_mul, DworkSpace.coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun y : Fin (m + 1) → ℕ => ∀ j, p ∣ y j)]
  · refine Finset.sum_nbij' (fun y j => y j / p) (fun z j => p * z j) ?_ ?_ ?_ ?_ ?_
    · intro y hy; simp only [Finset.mem_filter, mem_multiIic] at hy ⊢; intro j
      have h1 : p * (y j / p) ≤ p ^ (d + 1) * w j + (p * v + u) := by
        rw [Nat.mul_div_cancel' (hy.2 j)]; exact hy.1 j
      have hlt : p * (y j / p) < p * (p ^ d * w j + v + 1) := by rw [pow_succ'] at h1; linarith
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
    · intro z hz; simp only [Finset.mem_filter, mem_multiIic] at hz ⊢
      refine ⟨fun j => ?_, fun j => dvd_mul_right p (z j)⟩
      have h1 := Nat.mul_le_mul_left p (hz j); dsimp only at h1 ⊢; rw [pow_succ']; linarith
    · intro y hy; exact funext fun j => Nat.mul_div_cancel' ((Finset.mem_filter.mp hy).2 j)
    · intro z _; exact funext fun j => Nat.mul_div_cancel_left (z j) hp.pos
    · intro y hy
      simp only [Finset.mem_filter, mem_multiIic] at hy
      rw [coeff_dworkFrob, ite_eq_left_iff.mpr (fun h => absurd hy.2 h), DworkSpace.coeff_restrict,
        DworkSpace.coeff_restrict, DworkSpace.coeff_restrict, dworkAlphaPShift_apply,
        coeff_dworkUpShift]
      congr 2; ext j
      have h1 : p * (y j / p) = y j := Nat.mul_div_cancel' (hy.2 j)
      have hle : y j ≤ p ^ (d + 1) * w j + (p * v + u) := hy.1 j
      have hlt : p * (y j / p) < p * (p ^ d * w j + v + 1) := by
        rw [h1, pow_succ'] at *; linarith
      have hle' : y j / p ≤ p ^ d * w j + v := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
      have hpy : y j ≤ p * (p ^ d * w j + v) := by
        rw [← h1]; exact Nat.mul_le_mul_left p hle'
      simp only [Pi.sub_apply]
      rw [Nat.mul_sub, h1, show p ^ (d + 1) * w j + (p * v + u) =
        p * (p ^ d * w j + v) + u by rw [pow_succ']; ring, Nat.sub_add_comm hpy]
  · intro y _ hne; by_contra hnd; exact hne (by simp [coeff_dworkFrob, hnd])

lemma dworkAlphaQShift_zero_eq_iterate (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaQShift p m s hd 0 f = (dworkAlphaP p m s)^[d] f := by
  induction d generalizing f with
  | zero => omega
  | succ d ih =>
      cases d with
      | zero =>
          change dworkAlphaQShift p m s (le_refl 1) 0 f = dworkAlphaPShift p m s 0 f
          exact congr_arg (fun L => L f) (dworkAlphaQShift_one p m s 0)
      | succ d =>
          have hcomp := congr_arg (fun L => L f)
            (dworkAlphaQShift_succ_comp p m s (Nat.succ_pos d) 0 (Fact.out : p.Prime).pos)
          simp only [mul_zero, add_zero, ContinuousLinearMap.comp_apply] at hcomp
          rw [hcomp, ih (Nat.succ_pos d) (dworkAlphaPShift p m s 0 f),
            ← dworkAlphaP_eq_shift_zero, ← Function.iterate_succ_apply (dworkAlphaP p m s)]

/-- Exact differential intertwining of `dworkAlphaPShift` with `twistedOp` for `r < p`. -/
theorem dworkAlphaPShift_twistedOp (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {r : ℕ} (hr : r < p)
    (j : Fin (m + 1)) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaPShift p m s r (DworkSpace.twistedOp DworkSpace.p_mul_dworkC_lt s j f) =
      (p : ℂ_[p]) • DworkSpace.twistedOp DworkSpace.p_mul_dworkC_lt s j
          (dworkAlphaPShift p m s r f) +
        (r : ℂ_[p]) • dworkAlphaPShift p m s r f := by
  have hp : p.Prime := Fact.out
  set Θ := dworkThetaSeries (n := m + 1) (p := p) dworkC_lt_inv_sub_one s
  set f' := DworkSpace.restrict dworkC_le_p_mul_dworkC f
  have hθ_eq : Θ * DworkSpace.twistedOp (rho_lt_p_div_sub_one dworkC_lt_inv_sub_one) s j f' =
      DworkSpace.eulerOp j (Θ * f') +
        (p : ℂ_[p]) • (dworkFrob p hp.pos
          (((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem DworkSpace.p_mul_dworkC_lt j) * (Θ * f')) := by
    have hmul := DworkSpace.eulerOp_mul j Θ f'
    rw [eulerOp_dworkThetaSeries (n := m + 1) (p := p) dworkC_lt_inv_sub_one s j] at hmul
    rw [DworkSpace.twistedOp_apply, mul_add, hmul, map_smul]
    set η₁ : DworkSpace p (m + 1) (dworkC p) :=
      DworkSpace.etaElem (rho_lt_p_div_sub_one dworkC_lt_inv_sub_one) j
    set η₂ : DworkSpace p (m + 1) (dworkC p) :=
      dworkFrob p hp.pos (DworkSpace.etaElem DworkSpace.p_mul_dworkC_lt j)
    have h1 : (((s : ℤ) : ℂ_[p]) • (η₁ - (p : ℂ_[p]) • η₂)) * Θ * f' =
        ((s : ℤ) : ℂ_[p]) • (η₁ * (Θ * f')) -
          ((p : ℂ_[p]) * ((s : ℤ) : ℂ_[p])) • (η₂ * (Θ * f')) := by
      rw [smul_sub, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_assoc, mul_assoc,
        mul_comm ((s : ℤ) : ℂ_[p])]
    have h2 : Θ * (((s : ℤ) : ℂ_[p]) • η₁ * f') = ((s : ℤ) : ℂ_[p]) • (η₁ * (Θ * f')) := by
      rw [smul_mul_assoc, mul_smul_comm]; congr 1; ring
    have h3 : (p : ℂ_[p]) • ((((s : ℤ) : ℂ_[p]) • η₂) * (Θ * f')) =
        ((p : ℂ_[p]) * ((s : ℤ) : ℂ_[p])) • (η₂ * (Θ * f')) := by
      rw [smul_mul_assoc, smul_smul]
    have h1' : (((s : ℤ) : ℂ_[p]) • (η₁ - (p : ℂ_[p]) •
        dworkFrob p hp.pos
          (DworkSpace.etaElem (p_mul_rho_lt_p_div_sub_one dworkC_lt_inv_sub_one) j))) *
        Θ * f' = ((s : ℤ) : ℂ_[p]) • (η₁ * (Θ * f')) -
          ((p : ℂ_[p]) * ((s : ℤ) : ℂ_[p])) • (η₂ * (Θ * f')) := h1
    rw [h1', h2, h3]; abel
  rw [dworkAlphaPShift_apply, DworkSpace.twistedOp_restrict]
  change dworkUpShift p hp.pos r
      (Θ * DworkSpace.twistedOp (rho_lt_p_div_sub_one dworkC_lt_inv_sub_one) s j f') = _
  rw [hθ_eq, map_add, map_smul, dworkUpShift_eulerOp p hp.pos r j,
    dworkUpShift_mul_dworkFrob hp.pos hr, DworkSpace.twistedOp_apply, smul_add]
  change (p : ℂ_[p]) • DworkSpace.eulerOp j (dworkAlphaPShift p m s r f) +
      (r : ℂ_[p]) • dworkAlphaPShift p m s r f +
      (p : ℂ_[p]) • (((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem DworkSpace.p_mul_dworkC_lt j *
        dworkAlphaPShift p m s r f) = _
  abel

/-- Exact differential intertwining `α_p^s ∘ D_{j, s} = p • D_{j, s} ∘ α_p^s`. -/
theorem dworkAlphaP_twistedOp (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (j : Fin (m + 1))
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaP p m s (DworkSpace.twistedOp DworkSpace.p_mul_dworkC_lt s j f) =
      (p : ℂ_[p]) • DworkSpace.twistedOp DworkSpace.p_mul_dworkC_lt s j
        (dworkAlphaP p m s f) := by
  simpa [dworkAlphaP] using dworkAlphaPShift_twistedOp p m s (Fact.out : p.Prime).pos j f

/-- Frobenius semi-linearity of `dworkAlphaP` with respect to `TateDisk.frob p`. -/
lemma dworkAlphaP_mul_ofTateDisk_frob (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    (a : TateDisk p (PosReal.pow (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)) p))
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaP p m s (DworkSpace.ofTateDisk (TateDisk.frob p (Fact.out : p.Prime).pos a) * f) =
      DworkSpace.ofTateDisk
          (TateDisk.restrict
            (by rw [PosReal.pow_val]
                exact le_self_pow₀
                  (one_lt_dworkRadius (Nat.succ_pos m)
                    (mul_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) dworkC_pos)).le
                  (Fact.out : p.Prime).ne_zero) a) *
        dworkAlphaP p m s f := by
  have hp : p.Prime := Fact.out
  set a' : TateDisk p (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)) :=
    TateDisk.restrict
      (by rw [PosReal.pow_val]
          exact le_self_pow₀
            (one_lt_dworkRadius (Nat.succ_pos m)
              (mul_pos (Nat.cast_pos.mpr hp.pos) dworkC_pos)).le hp.ne_zero) a
  rw [dworkAlphaP_apply, dworkAlphaP_apply, map_mul (DworkSpace.restrict _),
    DworkSpace.restrict_ofTateDisk]
  have hfrob : (DworkSpace.ofTateDisk
      (TateDisk.restrict (dworkRadius_mono (p := p) dworkC_le_p_mul_dworkC)
        (TateDisk.frob p hp.pos a)) : DworkSpace p (m + 1) (dworkC p)) =
      dworkFrob p hp.pos (DworkSpace.ofTateDisk a') := by
    rw [dworkFrob_ofTateDisk]; congr 1
  rw [hfrob, ← mul_assoc, mul_comm (dworkThetaSeries _ s), mul_assoc, dworkUp,
    dworkUpShift_mul_dworkFrob hp.pos hp.pos]

end AlphaOps

end Dwork

end
