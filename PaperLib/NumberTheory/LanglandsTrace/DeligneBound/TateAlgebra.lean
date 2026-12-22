module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.WeightedBanach
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Weierstrass Theorems, Nilpotent-Residue ODEs, and 1D Laurent Annulus Algebras over `ℂ_[p]`

Builds on `Dwork.WeightedBanach` to provide:

- Weierstrass division (`TateDisk.weierstrass_division`), unit criterion
  (`TateDisk.isUnit_of_weierstrassDeg_eq_zero`), and Weierstrass factorization
  (`TateDisk.weierstrass_factorization`) on `TateDisk p r`.
- Nilpotent-residue ODE regularity (`TateDisk.eq_zero_of_ode_evalZero_eq_zero` and
  `TateDisk.no_poles_of_nilpotent`).
- 1D Laurent annulus algebras `Dwork.TateAnnulus` for radii `r : Dwork.RadiusGtOne`, with
  `ofDisk`, `T`, `Tinv`, `D`, `U`, `restrict`, `eval`, and the super-exponential contraction
  lemma `TateAnnulus.mem_disk_of_U_eigenvec`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open Filter Topology
open scoped BigOperators NNReal

/-! ### Part 1: Weierstrass Division and Factorization on `TateDisk` -/

namespace TateDisk

variable {p : ℕ} [Fact p.Prime] {r : PosReal}

/-- Downward coefficient shift `(shiftDown d f).coeff k = f.coeff (k + d)`. -/
def shiftDown (d : ℕ) : TateDisk p r →L[ℂ_[p]] TateDisk p r :=
  LinearMap.mkContinuous
    { toFun := fun f => ofFun (fun k => f.coeff (k + d)) <| by
        have h := ((tendsto_coeff_zero f).comp (tendsto_add_atTop_nat d)).mul_const (r.val ^ d)⁻¹
        rw [zero_mul] at h
        exact h.congr fun k => by
          simp only [Function.comp_apply, pow_add]; field_simp [(pow_pos r.property d).ne']
      map_add' := fun _ _ => ext fun _ => rfl
      map_smul' := fun _ _ => ext fun _ => rfl }
    (r.val ^ d)⁻¹
    fun f => (norm_le_iff (mul_nonneg (inv_nonneg.mpr (pow_nonneg r.property.le d))
        (norm_nonneg f))).mpr
      fun k => by
        change ‖f.coeff (k + d)‖ * r.val ^ k ≤ (r.val ^ d)⁻¹ * ‖f‖
        have h := term_le_norm f (k + d); rw [pow_add] at h
        have hpos : 0 < r.val ^ d := pow_pos r.property d
        calc ‖f.coeff (k + d)‖ * r.val ^ k
            = (r.val ^ d)⁻¹ * (‖f.coeff (k + d)‖ * (r.val ^ k * r.val ^ d)) := by
                field_simp [hpos.ne']
          _ ≤ (r.val ^ d)⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)

@[simp] lemma coeff_shiftDown (d : ℕ) (f : TateDisk p r) (k : ℕ) :
    (shiftDown d f).coeff k = f.coeff (k + d) := rfl

lemma norm_shiftDown_mul_pow_le (d : ℕ) (f : TateDisk p r) :
    ‖shiftDown d f‖ * r.val ^ d ≤ ‖f‖ := by
  have hpos : 0 < r.val ^ d := pow_pos r.property d
  have h1 := ((shiftDown d).le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hpos.le) _) (norm_nonneg f))
  exact (mul_le_mul_of_nonneg_right h1 hpos.le).trans_eq (by field_simp [hpos.ne'])

/-- Polynomial truncation below degree `d`:
`(trunc d f).coeff k = if k < d then f.coeff k else 0`. -/
def trunc (d : ℕ) : TateDisk p r →L[ℂ_[p]] TateDisk p r :=
  LinearMap.mkContinuous
    { toFun := fun f => ofFun (fun k => if k < d then f.coeff k else 0) <| by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop d] with k hk; simp [not_lt.mpr hk]
      map_add' := fun _ _ => ext fun _ => by simp only [coeff_ofFun, coeff_add]; split_ifs <;> simp
      map_smul' := fun _ _ => ext fun _ => by
        simp only [coeff_ofFun, coeff_smul, RingHom.id_apply]; split_ifs <;> simp }
    1 fun f => by
      rw [one_mul]; refine (norm_le_iff (norm_nonneg f)).mpr fun k => ?_
      change ‖if k < d then f.coeff k else 0‖ * r.val ^ k ≤ ‖f‖
      split_ifs; exacts [term_le_norm f k, by simp [norm_nonneg f]]

@[simp] lemma coeff_trunc (d : ℕ) (f : TateDisk p r) (k : ℕ) :
    (trunc d f).coeff k = if k < d then f.coeff k else 0 := rfl

lemma norm_trunc_le (d : ℕ) (f : TateDisk p r) : ‖trunc d f‖ ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg f)).mpr fun k => by
    simp only [coeff_trunc]; split_ifs; exacts [term_le_norm f k, by simp [norm_nonneg f]]

lemma eq_shiftDown_mul_T_pow_add_trunc (d : ℕ) (f : TateDisk p r) :
    f = shiftDown d f * T ^ d + trunc d f := by
  ext k; rw [coeff_add, coeff_mul, coeff_trunc]
  by_cases hk : k < d
  · have h0 : ∑ kl ∈ Finset.antidiagonal k,
        (shiftDown d f).coeff kl.1 * ((T : TateDisk p r) ^ d).coeff kl.2 = 0 :=
      Finset.sum_eq_zero fun kl hkl => by
        have := Finset.mem_antidiagonal.mp hkl; simp [show kl.2 ≠ d by omega]
    rw [ite_eq_left_iff.mpr (fun h => absurd hk h), h0, zero_add]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), add_zero, Finset.sum_eq_single (k - d, d)]
    · simp [Nat.sub_add_cancel (not_lt.mp hk)]
    · intro kl hkl hne; have := Finset.mem_antidiagonal.mp hkl
      simp [show kl.2 ≠ d from fun hd => hne (Prod.ext (by dsimp; omega) hd)]
    · exact fun hnot =>
        absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel (not_lt.mp hk))) hnot

lemma trunc_eq_sum_fin (d : ℕ) (f : TateDisk p r) :
    trunc d f = ∑ i : Fin d, f.coeff i.val • (T : TateDisk p r) ^ i.val := by
  ext k; rw [coeff_trunc, coeff_sum]
  by_cases hk : k < d
  · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
    · simp
    · intro i _ hi; simp [show k ≠ i.val from fun h => hi (Fin.ext h.symm)]
    · exact fun hnot => absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    exact (Finset.sum_eq_zero fun i _ => by simp [show k ≠ i.val by omega]).symm

private def tailNorm (N : ℕ) (f : TateDisk p r) : ℝ := ‖shiftDown N f‖ * r.val ^ N

private lemma tailNorm_nonneg (N : ℕ) (f : TateDisk p r) : 0 ≤ tailNorm N f :=
  mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le N)

private lemma tailNorm_tendsto_zero (f : TateDisk p r) :
    Tendsto (fun N : ℕ => tailNorm N f) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_coeff_zero f)) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailNorm_nonneg N f), tailNorm]
  refine ((le_div_iff₀ (pow_pos r.property N)).mp <|
    (norm_le_iff (div_nonneg (half_pos hε).le
        (pow_nonneg r.property.le N))).mpr fun k => ?_).trans_lt
      (half_lt_self hε)
  rw [le_div_iff₀ (pow_pos r.property N), mul_assoc, ← pow_add, coeff_shiftDown]
  have h := hN₀ (k + N) (by omega)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _))] at h
  exact h.le

/-- Weierstrass division theorem on `TateDisk p r`. -/
theorem weierstrass_division (g : TateDisk p r) (hg : g ≠ 0) (f : TateDisk p r) :
    ∃ (q : TateDisk p r) (rem : Fin (weierstrassDeg g) → ℂ_[p]),
      f = q * g + ∑ i : Fin (weierstrassDeg g), rem i • (T : TateDisk p r) ^ i.val ∧
      ‖q‖ * ‖g‖ ≤ ‖f‖ ∧
      ∀ i : Fin (weierstrassDeg g), ‖rem i‖ * r.val ^ i.val ≤ ‖f‖ := by
  set d := weierstrassDeg g; set c := g.coeff d
  have hc : c ≠ 0 := coeff_weierstrassDeg_ne_zero hg
  have hcnorm : ‖c‖ * r.val ^ d = ‖g‖ := norm_coeff_weierstrassDeg hg
  have hcinv_norm : ‖c⁻¹‖ * ‖g‖ = r.val ^ d := by
    rw [norm_inv, ← hcnorm]; field_simp [(norm_pos_iff.mpr hc).ne']
  set gLow := trunc d g; set gLe := trunc (d + 1) g; set gHigh := g - gLe
  have hgLe_eq : gLe = c • T ^ d + gLow := ext fun k => by
    simp only [gLe, gLow, coeff_trunc, coeff_add, coeff_smul, coeff_T_pow]
    by_cases hlt : k < d
    · simp [hlt, show k < d + 1 by omega, hlt.ne]
    · by_cases heq : k = d
      · subst heq; simp [c]
      · simp [hlt, show ¬ k < d + 1 by omega, heq]
  have hgHigh_lt : ‖gHigh‖ < ‖g‖ := by
    by_cases h0 : gHigh = 0
    · rw [h0, norm_zero]; exact norm_pos_iff.mpr hg
    · obtain ⟨k, hk⟩ := exists_eq_norm h0
      have hgt : d < k := lt_of_not_ge fun hle => by
        have hc0 : gHigh.coeff k = 0 := by simp [gHigh, gLe, show k < d + 1 by omega]
        rw [hc0, norm_zero, zero_mul] at hk; exact (norm_pos_iff.mpr h0).ne' hk.symm
      rw [← hk, show gHigh.coeff k = g.coeff k by simp [gHigh, gLe, show ¬ k < d + 1 by omega]]
      exact norm_coeff_lt_of_gt_weierstrassDeg hg hgt
  let A : TateDisk p r →L[ℂ_[p]] TateDisk p r := LinearMap.mkContinuous
    ⟨⟨fun h => -(shiftDown d h * (c⁻¹ • gLow)),
      fun _ _ => by simp only [map_add, add_mul, neg_add]⟩,
      fun _ _ => by simp only [map_smul, smul_mul_assoc, smul_neg, RingHom.id_apply]⟩ 1 fun h => by
    change ‖-(shiftDown d h * (c⁻¹ • gLow))‖ ≤ 1 * ‖h‖
    rw [one_mul, norm_neg, norm_mul_eq, norm_smul]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_trunc_le d g) (norm_nonneg _)) (norm_nonneg _)).trans
      (by rw [hcinv_norm]; exact norm_shiftDown_mul_pow_le d h)
  have hA_tail : ∀ (N : ℕ) (h : TateDisk p r), tailNorm N (A h) ≤ tailNorm (N + 1) h :=
    fun N h => by
    rw [tailNorm, ← le_div_iff₀ (pow_pos r.property N),
      norm_le_iff (div_nonneg (tailNorm_nonneg (N + 1) h) (pow_nonneg r.property.le N))]
    intro k; rw [le_div_iff₀ (pow_pos r.property N), mul_assoc, ← pow_add, coeff_shiftDown]
    change ‖(-(shiftDown d h * (c⁻¹ • gLow))).coeff (k + N)‖ * r.val ^ (k + N) ≤ tailNorm (N + 1) h
    rw [coeff_neg, norm_neg, coeff_mul]
    refine norm_sum_mul_le (pow_pos r.property _) (tailNorm_nonneg (N + 1) h) fun kl hkl => ?_
    have hsum := Finset.mem_antidiagonal.mp hkl
    by_cases hlt : kl.2 < d
    · have hge : N + 1 ≤ kl.1 + d := by omega
      have ht_h : ‖h.coeff (kl.1 + d)‖ * r.val ^ (kl.1 + d) ≤ tailNorm (N + 1) h := by
        have ht := mul_le_mul_of_nonneg_right
          (term_le_norm (shiftDown (N + 1) h) (kl.1 + d - (N +
              1))) (pow_nonneg r.property.le (N + 1))
        simpa [coeff_shiftDown, mul_assoc, ← pow_add, Nat.sub_add_cancel hge, tailNorm] using ht
      have ht_g : ‖c⁻¹ * g.coeff kl.2‖ * r.val ^ kl.2 ≤ r.val ^ d := by
        rw [norm_mul, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (term_le_norm g kl.2) (norm_nonneg _)).trans_eq hcinv_norm
      have hposd : 0 < r.val ^ d := pow_pos r.property d
      rw [coeff_shiftDown, coeff_smul, coeff_trunc, ite_eq_left_iff.mpr (fun h' => absurd hlt h'),
        ← hsum, pow_add]
      calc ‖h.coeff (kl.1 + d) * (c⁻¹ * g.coeff kl.2)‖ * (r.val ^ kl.1 * r.val ^ kl.2)
          = (‖h.coeff (kl.1 + d)‖ * r.val ^ (kl.1 + d)) * (‖c⁻¹ * g.coeff kl.2‖ * r.val ^ kl.2) /
              r.val ^ d := by rw [norm_mul, pow_add]; field_simp [hposd.ne']
        _ ≤ tailNorm (N + 1) h * r.val ^ d / r.val ^ d :=
            div_le_div_of_nonneg_right (mul_le_mul ht_h ht_g
              (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _)) (tailNorm_nonneg (N + 1) h))
              hposd.le
        _ = tailNorm (N + 1) h := mul_div_cancel_right₀ _ hposd.ne'
    · simp [gLow, hlt, tailNorm_nonneg]
  have hA_pow_tail : ∀ (n N : ℕ) (h : TateDisk p r),
      tailNorm N ((A ^ n) h) ≤ tailNorm (N + n) h := by
    intro n; induction n with
    | zero => intro N h; simp
    | succ n ih =>
      intro N h; rw [show (A ^ (n + 1)) h = A ((A ^ n) h) by rw [pow_succ']; rfl]
      exact (hA_tail N _).trans (by simpa [add_assoc, add_comm 1 n] using ih (N + 1) h)
  have hA_sum : ∀ h : TateDisk p r, Summable (fun n : ℕ => (A ^ n) h) := fun h => by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
    refine squeeze_zero (g := fun n => tailNorm n h) (fun _ => norm_nonneg _) (fun n => ?_)
      (tailNorm_tendsto_zero h)
    have h0 : tailNorm 0 ((A ^ n) h) = ‖(A ^ n) h‖ := by
      simp only [tailNorm, pow_zero, mul_one]; congr 1
    simpa [h0] using hA_pow_tail n 0 h
  have hA_pow_le : ∀ (n : ℕ) (h : TateDisk p r), ‖(A ^ n) h‖ ≤ ‖h‖ := fun n => by
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h; rw [show (A ^ (n + 1)) h = A ((A ^ n) h) by rw [pow_succ']; rfl]
      exact ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _))).trans
        (by simpa using ih h)
  let Q₀ : TateDisk p r →L[ℂ_[p]] TateDisk p r := LinearMap.mkContinuous
    ⟨⟨fun h => ∑' n : ℕ, (A ^ n) h, fun h₁ h₂ => by
        simp only [map_add]; exact (hA_sum h₁).tsum_add (hA_sum h₂)⟩,
      fun a h => by simp only [map_smul]; exact (hA_sum h).tsum_const_smul a⟩ 1 fun h => by
    rw [one_mul]; exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg h)
      fun n => hA_pow_le n h
  have hQ₀_norm : ∀ h, ‖Q₀ h‖ ≤ ‖h‖ := fun h =>
    (Q₀.le_opNorm h).trans <| by
      simpa using mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg h)
  have hQ₀_id : ∀ h, Q₀ h - A (Q₀ h) = h := fun h => by
    have hshift : A (Q₀ h) = ∑' n : ℕ, (A ^ (n + 1)) h := by
      change A (∑' n, (A ^ n) h) = _; rw [ContinuousLinearMap.map_tsum A (hA_sum h)]
      congr 1; ext n; rw [pow_succ']; rfl
    have hsplit : Q₀ h = h + ∑' n : ℕ, (A ^ (n + 1)) h := (hA_sum h).tsum_eq_zero_add
    rw [hshift, hsplit]; abel
  let B : TateDisk p r →L[ℂ_[p]] TateDisk p r := LinearMap.mkContinuous
    ⟨⟨fun h => shiftDown d (Q₀ h) * (c⁻¹ • gHigh), fun _ _ => by simp only [map_add, add_mul]⟩,
      fun _ _ => by simp only [map_smul, smul_mul_assoc, RingHom.id_apply]⟩ (‖gHigh‖ / ‖g‖)
    fun h => by
    change ‖shiftDown d (Q₀ h) * (c⁻¹ • gHigh)‖ ≤ ‖gHigh‖ / ‖g‖ * ‖h‖
    have hposg : 0 < ‖g‖ := norm_pos_iff.mpr hg
    rw [norm_mul_eq, norm_smul, (eq_div_iff hposg.ne').mpr hcinv_norm]
    calc ‖shiftDown d (Q₀ h)‖ * (r.val ^ d / ‖g‖ * ‖gHigh‖)
        = (‖shiftDown d (Q₀ h)‖ * r.val ^ d) * (‖gHigh‖ / ‖g‖) := by ring
      _ ≤ ‖Q₀ h‖ * (‖gHigh‖ / ‖g‖) := mul_le_mul_of_nonneg_right (norm_shiftDown_mul_pow_le d _)
          (div_nonneg (norm_nonneg _) hposg.le)
      _ ≤ ‖h‖ * (‖gHigh‖ / ‖g‖) := mul_le_mul_of_nonneg_right (hQ₀_norm h)
          (div_nonneg (norm_nonneg _) hposg.le)
      _ = ‖gHigh‖ / ‖g‖ * ‖h‖ := mul_comm _ _
  have hB_lt : ‖B‖ < 1 :=
    (LinearMap.mkContinuous_norm_le _ (div_nonneg (norm_nonneg _) (norm_nonneg _)) _).trans_lt
      ((div_lt_one (norm_pos_iff.mpr hg)).mpr hgHigh_lt)
  obtain ⟨S, hS, _, hS_norm, _⟩ := neumann_isUnit_ultra B hB_lt norm_add_le_max
  set u := Q₀ (S.symm f)
  have hu_norm : ‖u‖ ≤ ‖f‖ := (hQ₀_norm _).trans (hS_norm f)
  have hu_eq : shiftDown d u * (c⁻¹ • g) + trunc d u = f := by
    have hSf' : S.symm f + B (S.symm f) = f := by
      simpa [S.apply_symm_apply f] using (congr_arg (fun L => L (S.symm f)) hS).symm
    have hQ : u + shiftDown d u * (c⁻¹ • gLow) = S.symm f := by
      simpa [A, sub_neg_eq_add] using hQ₀_id (S.symm f)
    have hg_split : c⁻¹ • g = T ^ d + c⁻¹ • gLow + c⁻¹ • gHigh := by
      rw [show g = gLe + gHigh by simp [gHigh], hgLe_eq, smul_add, smul_add, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
    calc shiftDown d u * (c⁻¹ • g) + trunc d u
        = (shiftDown d u * T ^ d + trunc d u) + shiftDown d u * (c⁻¹ • gLow) +
            shiftDown d u * (c⁻¹ • gHigh) := by rw [hg_split]; ring
      _ = (u + shiftDown d u * (c⁻¹ • gLow)) + B (S.symm f) := by
            rw [← eq_shiftDown_mul_T_pow_add_trunc d u]; rfl
      _ = f := by rw [hQ, hSf']
  refine ⟨c⁻¹ • shiftDown d u, fun i => u.coeff i.val, ?_, ?_,
    fun i => (term_le_norm u i.val).trans hu_norm⟩
  · rw [smul_mul_assoc, ← mul_smul_comm, ← trunc_eq_sum_fin d u]; exact hu_eq.symm
  · rw [norm_smul, mul_right_comm, hcinv_norm, mul_comm]
    exact (norm_shiftDown_mul_pow_le d u).trans hu_norm

/-- Any nonzero element of `TateDisk p r` with Weierstrass degree `0` is a unit. -/
theorem isUnit_of_weierstrassDeg_eq_zero {g : TateDisk p r} (hg : g ≠ 0)
    (hd : weierstrassDeg g = 0) : IsUnit g := by
  obtain ⟨q, rem, hdiv, _, _⟩ := weierstrass_division g hg 1
  have hsum : ∑ i : Fin (weierstrassDeg g), rem i • (T : TateDisk p r) ^ i.val = 0 :=
    Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
  rw [hsum, add_zero] at hdiv
  exact isUnit_iff_exists_inv.mpr ⟨q, by rw [mul_comm, ← hdiv]⟩

/-- Weierstrass factorization on `TateDisk p r`. -/
theorem weierstrass_factorization (g : TateDisk p r) (hg : g ≠ 0) :
    ∃ (u : (TateDisk p r)ˣ) (roots : Fin (weierstrassDeg g) → ℂ_[p]),
      (∀ i, ‖roots i‖ ≤ r.val) ∧
      g = (u : TateDisk p r) *
        ∏ i : Fin (weierstrassDeg g), (T - algebraMap ℂ_[p] (TateDisk p r) (roots i)) := by
  set d := weierstrassDeg g
  obtain ⟨q, rem, hdiv, _, hrem⟩ := weierstrass_division g hg (T ^ d)
  set P : TateDisk p r := T ^ d - ∑ i : Fin d, rem i • T ^ i.val
  have hP_eq : P = q * g := by change T ^ d - _ = q * g; rw [hdiv]; abel
  have hP_coeff : ∀ k : ℕ, P.coeff k =
      if k = d then 1 else if hk : k < d then -rem ⟨k, hk⟩ else 0 := fun k => by
    simp only [P, coeff_sub, coeff_T_pow, coeff_sum, coeff_smul, mul_ite, mul_one, mul_zero]
    by_cases heq : k = d
    · subst heq
      have h0 : ∑ i : Fin d, (if d = i.val then rem i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [i.isLt.ne']
      simp [h0]
    · by_cases hlt : k < d
      · have hs : ∑ i : Fin d, (if k = i.val then rem i else 0) = rem ⟨k, hlt⟩ := by
          rw [Finset.sum_eq_single (⟨k, hlt⟩ : Fin d)]
          · simp
          · intro i _ hi; simp [show k ≠ i.val from fun h => hi (Fin.ext h.symm)]
          · exact fun hnot => absurd (Finset.mem_univ _) hnot
        simp [heq, hlt, hs]
      · have h0 : ∑ i : Fin d, (if k = i.val then rem i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [show k ≠ i.val by omega]
        simp [heq, hlt, h0]
  have hP_norm : ‖P‖ = r.val ^ d :=
    le_antisymm ((norm_le_iff (pow_nonneg r.property.le d)).mpr fun k => by
      rw [hP_coeff k]; split_ifs with h1 h2
      · subst h1; simp
      · rw [norm_neg]; simpa [norm_T_pow] using hrem ⟨k, h2⟩
      · simp [pow_nonneg r.property.le d]) (by simpa [hP_coeff d] using term_le_norm P d)
  have hP_ne : P ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hP_norm; exact (pow_pos r.property d).ne' hP_norm.symm
  have hP_deg : weierstrassDeg P = d := weierstrassDeg_eq_of hP_ne
    (by simp [hP_coeff d, hP_norm]) fun k hk => by
      simp [hP_coeff k, hk.ne', show ¬ k < d by omega, hP_norm, pow_pos r.property d]
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, zero_mul] at hP_eq; exact hP_ne hP_eq
  have hq_deg : weierstrassDeg q = 0 := by
    have hmul := weierstrassDeg_mul hq_ne hg; rw [← hP_eq, hP_deg] at hmul; omega
  obtain ⟨u₀, hu₀⟩ := isUnit_of_weierstrassDeg_eq_zero hq_ne hq_deg
  let P_poly : Polynomial ℂ_[p] :=
    Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (rem i) * Polynomial.X ^ i.val
  have hrem_deg : (∑ i : Fin d, Polynomial.C (rem i) * Polynomial.X ^ i.val).degree <
      (Polynomial.X ^ d : Polynomial ℂ_[p]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ =>
        (Polynomial.degree_mul_le _ _).trans_lt ?_)
    calc (Polynomial.C (rem i)).degree + (Polynomial.X ^ i.val : Polynomial ℂ_[p]).degree
        ≤ 0 + (i.val : WithBot ℕ) := by
          rw [Polynomial.degree_X_pow]; exact add_le_add Polynomial.degree_C_le le_rfl
      _ = (i.val : WithBot ℕ) := zero_add _
      _ < (d : WithBot ℕ) := Nat.cast_lt.mpr i.isLt
  have hP_monic : P_poly.Monic := (Polynomial.monic_X_pow d).sub_of_left hrem_deg
  have hP_natDeg : P_poly.natDegree = d :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (by rw [Polynomial.degree_sub_eq_left_of_degree_lt hrem_deg, Polynomial.degree_X_pow])
  let L : List ℂ_[p] := P_poly.roots.toList
  have hL_len : L.length = d := by
    simpa [L, IsAlgClosed.card_roots_eq_natDegree] using hP_natDeg
  let roots : Fin d → ℂ_[p] := fun i => L[i.val]'(by omega)
  have hP_prod_poly : P_poly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (roots i)) := by
    rw [(IsAlgClosed.splits P_poly).eq_prod_roots_of_monic hP_monic,
      ← Multiset.coe_toList P_poly.roots, Multiset.map_coe, Multiset.prod_coe]
    have hL_ofFn : L = List.ofFn roots := List.ext_getElem (by simp [hL_len]) fun _ _ _ => by
      simp [roots]
    change (L.map fun x => Polynomial.X - Polynomial.C x).prod = _
    rw [hL_ofFn, List.map_ofFn, List.prod_ofFn]; rfl
  have hP_prod : P = ∏ i : Fin d, (T - algebraMap ℂ_[p] (TateDisk p r) (roots i)) := by
    have haeval : Polynomial.aeval (T : TateDisk p r) P_poly = P := by
      simp [P_poly, P, map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [← haeval, hP_prod_poly, map_prod]
    exact Finset.prod_congr rfl fun i _ => by simp [Polynomial.aeval_X, Polynomial.aeval_C]
  have hnorm_lin : ∀ α : ℂ_[p], ‖(T : TateDisk p r) - algebraMap ℂ_[p] (TateDisk p r) α‖ =
      max ‖α‖ r.val := fun α => le_antisymm
    ((norm_le_iff (le_max_of_le_right r.property.le)).mpr fun k => by
      cases k with
      | zero => simp [coeff_sub, coeff_T, coeff_algebraMap]
      | succ k =>
          cases k <;> simp [coeff_sub, coeff_T, coeff_algebraMap, le_max_of_le_right r.property.le])
    (max_le
      (by have h0 := term_le_norm (T - algebraMap ℂ_[p] (TateDisk p r) α) 0
          simp only [coeff_sub, coeff_T, coeff_algebraMap, pow_zero, mul_one, zero_ne_one,
            ite_false, ite_true, zero_sub, norm_neg] at h0; exact h0)
      (by have h1 := term_le_norm (T - algebraMap ℂ_[p] (TateDisk p r) α) 1
          simp only [coeff_sub, coeff_T, coeff_algebraMap, pow_one, one_ne_zero, ite_true,
            ite_false, sub_zero, norm_one, one_mul] at h1; exact h1))
  have hnorm_prod : ∀ s : Finset (Fin d),
      ‖∏ i ∈ s, ((T : TateDisk p r) - algebraMap ℂ_[p] (TateDisk p r) (roots i))‖ =
        ∏ i ∈ s, max ‖roots i‖ r.val := fun s => by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul_eq, hnorm_lin, ih]
  have hroots_le : ∀ i : Fin d, ‖roots i‖ ≤ r.val := fun i₀ => le_of_not_gt fun hgt => by
    have hprod_eq : ∏ i : Fin d, max ‖roots i‖ r.val = ∏ _i : Fin d, r.val := by
      rw [← hnorm_prod Finset.univ, ← hP_prod, hP_norm, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hlt_prod : ∏ _i : Fin d, r.val < ∏ i : Fin d, max ‖roots i‖ r.val := by
      rw [← Finset.mul_prod_erase Finset.univ (fun _ => r.val) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i => max ‖roots i‖ r.val) (Finset.mem_univ i₀)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (lt_max_of_lt_left hgt)
        (Finset.prod_le_prod₀ (f := fun _ => r.val) (g := fun i => max ‖roots i‖ r.val)
          (fun _ _ => r.property.le) (fun _ _ => le_max_right _ _))
        r.property.le (Finset.prod_pos fun _ _ => lt_max_of_lt_right r.property)
    exact hlt_prod.ne hprod_eq.symm
  refine ⟨u₀⁻¹, roots, hroots_le, ?_⟩
  rw [← hP_prod, hP_eq, ← hu₀]; simp [← mul_assoc]

/-! ### Part 2: Nilpotent-Residue ODE Regularity on `TateDisk` -/

private lemma matrix_pow_mulVec_of_eigen {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ_[p])
    (v : Fin m → ℂ_[p]) (c : ℂ_[p]) (h : M.mulVec v = c • v) :
    ∀ t : ℕ, (M ^ t).mulVec v = c ^ t • v
  | 0 => by simp
  | t + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, matrix_pow_mulVec_of_eigen M v c h t,
      Matrix.mulVec_smul, h, smul_smul, ← pow_succ]

/-- Evaluation injectivity at `0` for solutions of `D z + G z = 0` when `G(0)` is nilpotent. -/
theorem eq_zero_of_ode_evalZero_eq_zero {m : ℕ} (G : Matrix (Fin m) (Fin m) (TateDisk p r))
    (hGnil : (G.map evalZero) ^ m = 0) (z : Fin m → TateDisk p r)
    (hode : ∀ i, D (z i) + ∑ j, G i j * z j = 0)
    (hz0 : ∀ i, evalZero (z i) = 0) : z = 0 := by
  suffices hcoeff : ∀ k : ℕ, ∀ i : Fin m, (z i).coeff k = 0 by ext i k; exact hcoeff k i
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => intro i; simpa [evalZero_apply] using hz0 i
    | succ k =>
      let v : Fin m → ℂ_[p] := fun i => (z i).coeff (k + 1)
      have hv : (G.map evalZero).mulVec v = (-((k + 1 : ℕ) : ℂ_[p])) • v := by
        ext i; have hi := congr_arg (fun f => f.coeff (k + 1)) (hode i)
        simp only [coeff_add, coeff_D, coeff_sum, coeff_mul, coeff_zero] at hi
        have hsum : ∀ j : Fin m,
            ∑ kl ∈ Finset.antidiagonal (k + 1), (G i j).coeff kl.1 * (z j).coeff kl.2 =
              (G i j).coeff 0 * (z j).coeff (k + 1) := fun j => by
          rw [Finset.sum_eq_single (0, k + 1)]
          · intro kl hkl hne; have := Finset.mem_antidiagonal.mp hkl
            rw [ih kl.2 (lt_of_not_ge fun hge => hne (by ext <;> dsimp <;> omega)) j, mul_zero]
          · exact fun hnot => absurd (Finset.mem_antidiagonal.mpr (zero_add _)) hnot
        simp_rw [hsum] at hi
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, evalZero_apply, Pi.smul_apply,
          smul_eq_mul, v]
        linear_combination hi
      have hpow := matrix_pow_mulVec_of_eigen (G.map evalZero) v (-((k + 1 : ℕ) : ℂ_[p])) hv m
      rw [hGnil, Matrix.zero_mulVec] at hpow
      have hne : (-((k + 1 : ℕ) : ℂ_[p])) ^ m ≠ 0 :=
        pow_ne_zero m (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
      exact fun i => congr_fun ((smul_eq_zero.mp hpow.symm).resolve_left hne) i

private lemma dvd_T_sub_iff_eval_eq_zero (α : ℂ_[p]) (hα : ‖α‖ ≤ r.val) (f : TateDisk p r) :
    (T - algebraMap ℂ_[p] (TateDisk p r) α) ∣ f ↔ eval α hα f = 0 := by
  set L : TateDisk p r := T - algebraMap ℂ_[p] (TateDisk p r) α
  refine ⟨by rintro ⟨q, rfl⟩; simp [L], fun h0 => ?_⟩
  have hL_ne : L ≠ 0 := fun hL0 => by simpa [L] using congr_arg (fun g => g.coeff 1) hL0
  have hL_norm : ‖L‖ = r.val := le_antisymm
    ((norm_le_iff r.property.le).mpr fun k => by
      cases k with
      | zero => simpa [L] using hα
      | succ k => cases k <;> simp [L, r.property.le]) (by simpa [L] using term_le_norm L 1)
  have hL_deg : weierstrassDeg L = 1 := weierstrassDeg_eq_of hL_ne (by simp [L, hL_norm])
    fun k hk => by simp [L, show k ≠ 0 by omega, show k ≠ 1 by omega, hL_norm, r.property]
  obtain ⟨q, rem, hdiv, _, _⟩ := weierstrass_division L hL_ne f
  have hrem_eq : ∑ i : Fin (weierstrassDeg L), rem i • (T : TateDisk p r) ^ i.val =
      algebraMap ℂ_[p] (TateDisk p r) (rem ⟨0, by omega⟩) := by
    have h1 : ∀ (n : ℕ) (hn : n = 1) (v : Fin n → ℂ_[p]),
        ∑ i : Fin n, v i • (T : TateDisk p r) ^ i.val =
          algebraMap ℂ_[p] (TateDisk p r) (v ⟨0, by omega⟩) := fun n hn v => by
      subst hn; simp [Algebra.algebraMap_eq_smul_one]
    exact h1 (weierstrassDeg L) hL_deg rem
  rw [hrem_eq] at hdiv
  have hrem0 : rem ⟨0, by omega⟩ = 0 := by
    have hev := congr_arg (eval α hα) hdiv; simp [L, h0] at hev; exact hev.symm
  rw [hrem0, map_zero, add_zero] at hdiv
  exact ⟨q, by rw [mul_comm, ← hdiv]⟩

private lemma ode_cancel_factor {m : ℕ} (G : Matrix (Fin m) (Fin m) (TateDisk p r))
    (L h' : TateDisk p r) (hL : L ≠ 0) (y' : Fin m → TateDisk p r)
    (hode : ∀ i, (L * h') * D (L * y' i) - D (L * h') * (L * y' i) +
      (L * h') * ∑ j, G i j * (L * y' j) = 0) :
    ∀ i, h' * D (y' i) - D h' * y' i + h' * ∑ j, G i j * y' j = 0 := fun i => by
  have h1 := hode i
  have hsum : ∑ j, G i j * (L * y' j) = L * ∑ j, G i j * y' j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [D_mul, D_mul, hsum] at h1
  have hfac : (L * L) * (h' * D (y' i) - D h' * y' i + h' * ∑ j, G i j * y' j) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hL hL)

private lemma list_prod_filter_split {α : Type*} [CommMonoid α] (P : α → Bool) :
    ∀ l : List α, l.prod = (l.filter P).prod * (l.filter fun x => !P x).prod
  | [] => by simp
  | a :: l => by cases h : P a <;> simp [h, list_prod_filter_split P l, mul_assoc, mul_left_comm]

private lemma no_poles_aux {m : ℕ} (G : Matrix (Fin m) (Fin m) (TateDisk p r))
    (hGnil : (G.map evalZero) ^ m = 0) :
    ∀ (n : ℕ) (l : List ℂ_[p]), l.length = n → (∀ α ∈ l, ‖α‖ ≤ r.val) →
      ∀ (u : (TateDisk p r)ˣ) (y : Fin m → TateDisk p r),
        let h : TateDisk p r := (u : TateDisk p r) * (l.map fun α =>
          T - algebraMap ℂ_[p] (TateDisk p r) α).prod
        (∀ i, h * D (y i) - D h * y i + h * ∑ j, G i j * y j = 0) →
        ∃ z : Fin m → TateDisk p r, (∀ i, y i = h * z i) ∧
          (∀ i, D (z i) + ∑ j, G i j * z j = 0) := by
  intro n; induction n with
  | zero =>
    intro l hl _ u y h hode
    have hh : h = (u : TateDisk p r) := by simp [h, List.eq_nil_of_length_eq_zero hl]
    refine ⟨fun i => (u⁻¹ : (TateDisk p r)ˣ) * y i, fun i => by rw [hh, ← mul_assoc]; simp,
      fun i => ?_⟩
    simpa [D_one] using ode_cancel_factor G (u : TateDisk p r) 1 u.ne_zero
      (fun j => (u⁻¹ : (TateDisk p r)ˣ) * y j) (fun j => by
        have hj := hode j; rw [hh] at hj; simpa [← mul_assoc] using hj) i
  | succ n ih =>
    intro l hl hrad u y h hode
    cases l with
    | nil => simp at hl
    | cons α rest =>
      classical
      have hα : ‖α‖ ≤ r.val := hrad α List.mem_cons_self
      set L : TateDisk p r := T - algebraMap ℂ_[p] (TateDisk p r) α
      have hL_ne : L ≠ 0 := fun h0 => by simpa [L] using congr_arg (fun g => g.coeff 1) h0
      let f_lin : ℂ_[p] → TateDisk p r := fun β => T - algebraMap ℂ_[p] (TateDisk p r) β
      set same := (α :: rest).filter (fun β => decide (β = α))
      set others := (α :: rest).filter (fun β => !decide (β = α))
      have hk_pos : 0 < same.length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_cons_self, by simp⟩)
      set h₁ : TateDisk p r := (u : TateDisk p r) * (others.map f_lin).prod
      have hh_eq : h = L ^ same.length * h₁ := by
        have hsplit := list_prod_filter_split (fun x => decide (x = L)) ((α :: rest).map f_lin)
        have hinj : Function.Injective f_lin := fun a b hab => by
          have := congr_arg (fun g => g.coeff 0) hab; simpa [f_lin] using this
        have hfilt1 : ((α :: rest).map f_lin).filter (fun x => decide (x = L)) =
            same.map f_lin := by
          rw [List.filter_map]; congr 1; apply List.filter_congr
          intro β _; simp [f_lin, L, hinj.eq_iff]
        have hfilt2 : ((α :: rest).map f_lin).filter (fun x => !decide (x = L)) =
            others.map f_lin := by
          rw [List.filter_map]; congr 1; apply List.filter_congr
          intro β _; simp [f_lin, L, hinj.eq_iff]
        have hsame : (same.map f_lin).prod = L ^ same.length := by
          have hrep : same.map f_lin = List.replicate same.length L :=
            List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
              obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hx
              have hβα : β = α := by simpa [same] using (List.mem_filter.mp hβ).2
              simp [f_lin, L, hβα]⟩
          rw [hrep, List.prod_replicate]
        rw [hfilt1, hfilt2, hsame] at hsplit
        change (u : TateDisk p r) * ((α :: rest).map f_lin).prod = _
        rw [hsplit]; simp only [h₁]; ring
      have hh₁_eval : eval α hα h₁ ≠ 0 := by
        simp only [h₁, map_mul, map_list_prod]
        have hu_ne : eval α hα (u : TateDisk p r) ≠ 0 := fun hu0 => one_ne_zero <| by
          calc (1 : ℂ_[p]) = eval α hα ((u : TateDisk p r) * (u⁻¹ : (TateDisk p r)ˣ)) := by simp
            _ = 0 := by rw [map_mul, hu0, zero_mul]
        refine mul_ne_zero hu_ne (List.prod_ne_zero fun hmem => ?_)
        obtain ⟨x, hx, hev⟩ := List.mem_map.mp hmem
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hx
        have hne : β ≠ α := by simpa [others] using (List.mem_filter.mp hβ).2
        simp only [f_lin, map_sub, eval_T, AlgHom.commutes, Algebra.algebraMap_self,
          RingHom.id_apply] at hev
        exact hne (sub_eq_zero.mp hev).symm
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      rw [hk'] at hh_eq
      have hreduced : ∀ i, L * h₁ * D (y i) -
          (((k' + 1 : ℕ) : ℂ_[p]) • (T * h₁) + L * D h₁) * y i +
          L * h₁ * ∑ j, G i j * y j = 0 := fun i => by
        have hi := hode i
        rw [hh_eq, D_mul, D_pow L k', show D L = T by simp [L]] at hi
        have hsmul : ((k' + 1 : ℕ) : ℂ_[p]) • (L ^ k' * T) * h₁ =
            L ^ k' * (((k' + 1 : ℕ) : ℂ_[p]) • (T * h₁)) := by
          rw [smul_mul_assoc, mul_smul_comm, mul_assoc]
        rw [pow_succ L k', hsmul] at hi
        have hfac : L ^ k' * (L * h₁ * D (y i) -
            (((k' + 1 : ℕ) : ℂ_[p]) • (T * h₁) + L * D h₁) * y i +
            L * h₁ * ∑ j, G i j * y j) = 0 := by linear_combination hi
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero k' hL_ne)
      have hL_dvd : ∀ i, L ∣ y i := by
        by_cases hα0 : α = 0
        · subst hα0
          have hLT : L = T := by simp [L]
          have hcancel : ∀ i, h₁ * D (y i) - (((k' + 1 : ℕ) : ℂ_[p]) • h₁ + D h₁) * y i +
              h₁ * ∑ j, G i j * y j = 0 := fun i => by
            have hi := hreduced i
            have hsmul : ((k' + 1 : ℕ) : ℂ_[p]) • (T * h₁) =
                T * (((k' + 1 : ℕ) : ℂ_[p]) • h₁) := (mul_smul_comm _ _ _).symm
            rw [hLT, hsmul] at hi
            have hfac : T * (h₁ * D (y i) - (((k' + 1 : ℕ) : ℂ_[p]) • h₁ + D h₁) * y i +
                h₁ * ∑ j, G i j * y j) = 0 := by linear_combination hi
            exact (mul_eq_zero.mp hfac).resolve_left (hLT ▸ hL_ne)
          let v : Fin m → ℂ_[p] := fun i => evalZero (y i)
          have hv : (G.map evalZero).mulVec v = ((k' + 1 : ℕ) : ℂ_[p]) • v := by
            ext i; have hi := congr_arg evalZero (hcancel i)
            have hD0 : ∀ f : TateDisk p r, evalZero (D f) = 0 := fun _ => by simp [evalZero_apply]
            simp only [map_add, map_sub, map_mul, map_smul, map_sum, map_zero, hD0,
              mul_zero, zero_sub, add_zero] at hi
            have hfac : evalZero h₁ * (-(((k' + 1 : ℕ) : ℂ_[p]) * evalZero (y i)) +
                ∑ j, evalZero (G i j) * evalZero (y j)) = 0 := by linear_combination hi
            have hzero := (mul_eq_zero.mp hfac).resolve_left hh₁_eval
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, v]
            linear_combination hzero
          have hpow := matrix_pow_mulVec_of_eigen (G.map evalZero) v ((k' + 1 : ℕ) : ℂ_[p]) hv m
          rw [hGnil, Matrix.zero_mulVec] at hpow
          have hne : (((k' + 1 : ℕ) : ℂ_[p])) ^ m ≠ 0 :=
            pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k'))
          exact fun i => (dvd_T_sub_iff_eval_eq_zero 0 hα (y i)).mpr
            (congr_fun ((smul_eq_zero.mp hpow.symm).resolve_left hne) i)
        · intro i
          have hi := congr_arg (eval α hα) (hreduced i)
          have hL0 : eval α hα L = 0 := by simp [L]
          simp only [map_add, map_sub, map_mul, map_smul, map_zero, hL0,
            zero_mul, zero_sub, add_zero, eval_T, smul_eq_mul] at hi
          have hcoef_ne : -(((k' + 1 : ℕ) : ℂ_[p]) * (α * eval α hα h₁)) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k'))
              (mul_ne_zero hα0 hh₁_eval))
          rw [← neg_mul] at hi
          exact (dvd_T_sub_iff_eval_eq_zero α hα (y i)).mpr
            ((mul_eq_zero.mp hi).resolve_left hcoef_ne)
      choose y' hy' using hL_dvd
      set h' : TateDisk p r := (u : TateDisk p r) *
        (rest.map fun β => T - algebraMap ℂ_[p] (TateDisk p r) β).prod
      have hh_split : h = L * h' := by simp only [h, h', List.map_cons, List.prod_cons, L]; ring
      obtain ⟨z, hz_eq, hz_ode⟩ := ih rest (by simpa using hl)
        (fun β hβ => hrad β (List.mem_cons_of_mem α hβ)) u y'
        (ode_cancel_factor G L h' hL_ne y' fun i => by
          have hi := hode i; simp_rw [hh_split, hy'] at hi; exact hi)
      exact ⟨z, fun i => by rw [hy' i, hz_eq i, hh_split]; simp only [h']; ring, hz_ode⟩

/-- No-poles theorem for nilpotent-residue ODEs on `TateDisk p r`. -/
theorem no_poles_of_nilpotent {m : ℕ} (G : Matrix (Fin m) (Fin m) (TateDisk p r))
    (hGnil : (G.map evalZero) ^ m = 0) (h : TateDisk p r) (hh : h ≠ 0)
    (y : Fin m → TateDisk p r)
    (hode : ∀ i, h * D (y i) - D h * y i + h * ∑ j, G i j * y j = 0) :
    ∃ z : Fin m → TateDisk p r,
      (∀ i, y i = h * z i) ∧ (∀ i, D (z i) + ∑ j, G i j * z j = 0) := by
  obtain ⟨u, roots, hrad, hh_fac⟩ := weierstrass_factorization h hh
  let l : List ℂ_[p] := List.ofFn roots
  have hh_eq : h = (u : TateDisk p r) *
      (l.map fun α => T - algebraMap ℂ_[p] (TateDisk p r) α).prod := by
    rw [List.map_ofFn, List.prod_ofFn]; exact hh_fac
  rw [hh_eq] at hode ⊢
  exact no_poles_aux G hGnil l.length l rfl
    (fun α hα => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hα; exact hrad i) u y hode

end TateDisk

/-! ### Part 3: Annulus Radii and 1D Laurent Annulus Algebra `TateAnnulus` -/

/-- A real radius strictly greater than `1`, used for Laurent annulus algebras `TateAnnulus`. -/
structure RadiusGtOne where
  /-- Underlying real radius strictly greater than `1`. -/
  val : ℝ
  one_lt : 1 < val

namespace RadiusGtOne

lemma pos (r : RadiusGtOne) : 0 < r.val := zero_lt_one.trans r.one_lt

lemma one_le (r : RadiusGtOne) : 1 ≤ r.val := r.one_lt.le

/-- Coerce a radius `r > 1` to `PosReal`. -/
def toPosReal (r : RadiusGtOne) : PosReal := ⟨r.val, r.pos⟩

@[simp] lemma toPosReal_val (r : RadiusGtOne) : r.toPosReal.val = r.val := rfl

/-- Positive integer power `r ^ m` of a `RadiusGtOne`. -/
def pow (r : RadiusGtOne) (m : ℕ) (hm : 0 < m) : RadiusGtOne :=
  ⟨r.val ^ m, one_lt_pow₀ r.one_lt hm.ne'⟩

@[simp] lemma pow_val (r : RadiusGtOne) (m : ℕ) (hm : 0 < m) : (r.pow m hm).val = r.val ^ m := rfl

lemma le_pow (r : RadiusGtOne) (m : ℕ) (hm : 0 < m) : r.val ≤ (r.pow m hm).val :=
  le_self_pow₀ r.one_le hm.ne'

end RadiusGtOne

/-- 1D Laurent annulus algebra `A_r` over `ℂ_[p]` for `r > 1`: bilateral Laurent series
`∑_{k ∈ ℤ} a_k T^k` with `‖a_k‖ * r^{|k|} → 0` as `|k| → ∞`. -/
structure TateAnnulus (p : ℕ) [Fact p.Prime] (r : RadiusGtOne) where
  /-- Underlying weighted `c₀` sequence of Laurent coefficients. -/
  toWeighted : WeightedC0 p ℤ (fun k => PosReal.pow r.toPosReal k.natAbs)

namespace TateAnnulus

variable {p : ℕ} [Fact p.Prime] {r : RadiusGtOne}

/-- The `k`-th Laurent coefficient of `f : TateAnnulus p r`. -/
def coeff (f : TateAnnulus p r) (k : ℤ) : ℂ_[p] := f.toWeighted k

/-- Construct an element of `TateAnnulus p r` from coefficients with `‖a k‖ * r^{|k|} → 0`. -/
def ofFun (a : ℤ → ℂ_[p]) (ha : Tendsto (fun k : ℤ => ‖a k‖ * r.val ^ k.natAbs) cofinite (nhds 0)) :
    TateAnnulus p r :=
  ⟨⟨a, by simpa only [PosReal.pow_val, RadiusGtOne.toPosReal_val] using ha⟩⟩

@[simp] lemma coeff_mk (w : WeightedC0 p ℤ (fun k => PosReal.pow r.toPosReal k.natAbs)) (k : ℤ) :
    (⟨w⟩ : TateAnnulus p r).coeff k = w k := rfl

@[simp] lemma toWeighted_mk (w : WeightedC0 p ℤ (fun k => PosReal.pow r.toPosReal k.natAbs)) :
    (⟨w⟩ : TateAnnulus p r).toWeighted = w := rfl

@[simp] lemma coeff_ofFun (a : ℤ → ℂ_[p])
    (ha : Tendsto (fun k : ℤ => ‖a k‖ * r.val ^ k.natAbs) cofinite (nhds 0)) (k : ℤ) :
    (ofFun a ha).coeff k = a k := rfl

@[ext] lemma ext {f g : TateAnnulus p r} (h : ∀ k, f.coeff k = g.coeff k) : f = g := by
  cases f; cases g; congr; exact WeightedC0.ext h

lemma tendsto_coeff_zero (f : TateAnnulus p r) :
    Tendsto (fun k : ℤ => ‖f.coeff k‖ * r.val ^ k.natAbs) cofinite (nhds 0) := by
  simpa only [PosReal.pow_val, RadiusGtOne.toPosReal_val, WeightedC0.toFun_eq_coe, coeff] using
    f.toWeighted.tendsto_zero

private lemma r_pow_natAbs_add_le (r : RadiusGtOne) (a b : ℤ) :
    r.val ^ (a + b).natAbs ≤ r.val ^ a.natAbs * r.val ^ b.natAbs := by
  rw [← pow_add]; exact pow_le_pow_right₀ r.one_le (Int.natAbs_add_le a b)

lemma summable_mul_coeff (f g : TateAnnulus p r) (n : ℤ) :
    Summable (fun k : ℤ => f.coeff k * g.coeff (n - k)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (f := fun k => ‖f.coeff k * g.coeff (n - k)‖)
    (g := fun k => (‖f.coeff k‖ * r.val ^ k.natAbs) * ‖g.toWeighted‖)
    (fun _ => norm_nonneg _) (fun k => ?_) ?_
  · rw [norm_mul]
    have h1 : ‖f.coeff k‖ ≤ ‖f.coeff k‖ * r.val ^ k.natAbs :=
      le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r.one_le)
    have h2 : ‖g.coeff (n - k)‖ ≤ ‖g.toWeighted‖ :=
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r.one_le)).trans
        (WeightedC0.term_le_norm g.toWeighted (n - k))
    exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _))
  · simpa only [zero_mul] using (tendsto_coeff_zero f).mul_const ‖g.toWeighted‖

lemma mul_coeff_bound (f g : TateAnnulus p r) (n : ℤ) :
    ‖∑' k : ℤ, f.coeff k * g.coeff (n - k)‖ * r.val ^ n.natAbs ≤
      ‖f.toWeighted‖ * ‖g.toWeighted‖ :=
  norm_tsum_mul_le (pow_pos r.pos _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun k => by
    have hr := r_pow_natAbs_add_le r k (n - k); rw [add_sub_cancel] at hr
    rw [norm_mul]
    calc ‖f.coeff k‖ * ‖g.coeff (n - k)‖ * r.val ^ n.natAbs
        ≤ ‖f.coeff k‖ * ‖g.coeff (n - k)‖ * (r.val ^ k.natAbs * r.val ^ (n - k).natAbs) :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖f.coeff k‖ * r.val ^ k.natAbs) * (‖g.coeff (n - k)‖ * r.val ^ (n - k).natAbs) := by ring
      _ ≤ ‖f.toWeighted‖ * ‖g.toWeighted‖ :=
        mul_le_mul (WeightedC0.term_le_norm f.toWeighted k)
          (WeightedC0.term_le_norm g.toWeighted (n - k))
          (mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)) (norm_nonneg _)

lemma mul_tendsto_zero (f g : TateAnnulus p r) :
    Tendsto (fun n : ℤ => ‖∑' k : ℤ, f.coeff k * g.coeff (n - k)‖ * r.val ^ n.natAbs)
      cofinite (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set M := max ‖f.toWeighted‖ ‖g.toWeighted‖ + 1; have hM : 0 < M := by positivity
  have hfin1 := WeightedC0.finite_ge_of_tendsto_zero f.toWeighted (div_pos hε hM)
  have hfin2 := WeightedC0.finite_ge_of_tendsto_zero g.toWeighted (div_pos hε hM)
  set N : ℕ := (hfin1.toFinset ∪ hfin2.toFinset).sup Int.natAbs + 1
  have hfinB : ({ n : ℤ | n.natAbs < 2 * N } : Set ℤ).Finite :=
    (Finset.Icc (-(2 * N : ℤ)) (2 * N)).finite_toSet.subset fun n hn => by
      simp only [Finset.coe_Icc, Set.mem_Icc] at hn ⊢; change n.natAbs < 2 * N at hn; omega
  filter_upwards [hfinB.compl_mem_cofinite] with n hn
  have hn_ge : 2 * N ≤ n.natAbs := not_lt.mp hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _))]
  have hle : ‖∑' k : ℤ, f.coeff k * g.coeff (n - k)‖ * r.val ^ n.natAbs ≤
      (ε / M) * max ‖f.toWeighted‖ ‖g.toWeighted‖ :=
    norm_tsum_mul_le (pow_pos r.pos _) (by positivity) fun k => by
      have hr := r_pow_natAbs_add_le r k (n - k); rw [add_sub_cancel] at hr
      have htri : n.natAbs ≤ k.natAbs + (n - k).natAbs := by
        simpa [add_sub_cancel] using Int.natAbs_add_le k (n - k)
      have hstep : ‖f.coeff k * g.coeff (n - k)‖ * r.val ^ n.natAbs ≤
          (‖f.coeff k‖ * r.val ^ k.natAbs) * (‖g.coeff (n - k)‖ * r.val ^ (n - k).natAbs) := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left hr (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
          (by ring)
      refine hstep.trans ?_
      rcases (show N ≤ k.natAbs ∨ N ≤ (n - k).natAbs by omega) with h1 | h2
      · have hnot : k ∉ hfin1.toFinset := fun hm => by
          have := Finset.le_sup (f := Int.natAbs) (Finset.mem_union_left hfin2.toFinset hm); omega
        have hf1 : ‖f.coeff k‖ * r.val ^ k.natAbs < ε / M :=
          lt_of_not_ge fun hge => hnot (hfin1.mem_toFinset.mpr hge)
        exact mul_le_mul hf1.le
          ((WeightedC0.term_le_norm g.toWeighted (n - k)).trans (le_max_right _ _))
          (mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)) (div_pos hε hM).le
      · have hnot : n - k ∉ hfin2.toFinset := fun hm => by
          have := Finset.le_sup (f := Int.natAbs) (Finset.mem_union_right hfin1.toFinset hm); omega
        have hg2 : ‖g.coeff (n - k)‖ * r.val ^ (n - k).natAbs < ε / M :=
          lt_of_not_ge fun hge => hnot (hfin2.mem_toFinset.mpr hge)
        rw [mul_comm]
        exact mul_le_mul hg2.le ((WeightedC0.term_le_norm f.toWeighted k).trans (le_max_left _ _))
          (mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)) (div_pos hε hM).le
  exact hle.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
                         nlinarith [le_max_left ‖f.toWeighted‖ ‖g.toWeighted‖,
                           norm_nonneg f.toWeighted])

instance : Zero (TateAnnulus p r) := ⟨⟨0⟩⟩

instance : One (TateAnnulus p r) := ⟨⟨WeightedC0.single (0 : ℤ) 1⟩⟩

instance : Add (TateAnnulus p r) := ⟨fun f g => ⟨f.toWeighted + g.toWeighted⟩⟩

instance : Neg (TateAnnulus p r) := ⟨fun f => ⟨-f.toWeighted⟩⟩

instance : Sub (TateAnnulus p r) := ⟨fun f g => ⟨f.toWeighted - g.toWeighted⟩⟩

instance : Mul (TateAnnulus p r) :=
  ⟨fun f g => ofFun (fun n => ∑' k : ℤ, f.coeff k * g.coeff (n - k)) (mul_tendsto_zero f g)⟩

@[simp] lemma coeff_zero (k : ℤ) : (0 : TateAnnulus p r).coeff k = 0 := rfl

@[simp] lemma coeff_one (k : ℤ) : (1 : TateAnnulus p r).coeff k = if k = 0 then 1 else 0 :=
  WeightedC0.single_apply (0 : ℤ) k 1

@[simp] lemma coeff_add (f g : TateAnnulus p r) (k : ℤ) :
    (f + g).coeff k = f.coeff k + g.coeff k := rfl

@[simp] lemma coeff_neg (f : TateAnnulus p r) (k : ℤ) : (-f).coeff k = -f.coeff k := rfl

@[simp] lemma coeff_sub (f g : TateAnnulus p r) (k : ℤ) :
    (f - g).coeff k = f.coeff k - g.coeff k := rfl

@[simp] lemma coeff_mul (f g : TateAnnulus p r) (n : ℤ) :
    (f * g).coeff n = ∑' k : ℤ, f.coeff k * g.coeff (n - k) := rfl

private lemma summable_triple (f g h : TateAnnulus p r) (n : ℤ) :
    Summable (fun ab : ℤ × ℤ => f.coeff ab.1 * g.coeff ab.2 * h.coeff (n - ab.1 - ab.2)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero,
    Metric.tendsto_nhds]
  intro ε hε
  set M := (max ‖f.toWeighted‖ ‖g.toWeighted‖ + 1) * (‖h.toWeighted‖ + 1)
  have hM : 0 < M := by positivity
  have hfin1 := WeightedC0.finite_ge_of_tendsto_zero f.toWeighted (div_pos hε hM)
  have hfin2 := WeightedC0.finite_ge_of_tendsto_zero g.toWeighted (div_pos hε hM)
  filter_upwards [(hfin1.prod hfin2).compl_mem_cofinite] with ab hab
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
  have hf_le : ‖f.coeff ab.1‖ ≤ ‖f.coeff ab.1‖ * r.val ^ ab.1.natAbs :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r.one_le)
  have hg_le : ‖g.coeff ab.2‖ ≤ ‖g.coeff ab.2‖ * r.val ^ ab.2.natAbs :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r.one_le)
  have hh_le : ‖h.coeff (n - ab.1 - ab.2)‖ ≤ ‖h.toWeighted‖ :=
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r.one_le)).trans
      (WeightedC0.term_le_norm h.toWeighted _)
  have hn1 : 0 ≤ ‖f.coeff ab.1‖ * r.val ^ ab.1.natAbs :=
    mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)
  have hn2 : 0 ≤ ‖g.coeff ab.2‖ * r.val ^ ab.2.natAbs :=
    mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)
  have hle := mul_le_mul (mul_le_mul hf_le hg_le (norm_nonneg _) hn1) hh_le (norm_nonneg _)
    (mul_nonneg hn1 hn2)
  have hnot : ab.1 ∉ { k | ε / M ≤ ‖f.coeff k‖ * r.val ^ k.natAbs } ∨
      ab.2 ∉ { k | ε / M ≤ ‖g.coeff k‖ * r.val ^ k.natAbs } := by
    by_contra hboth; push Not at hboth; exact hab hboth
  refine hle.trans_lt ?_
  have hbound : (‖f.coeff ab.1‖ * r.val ^ ab.1.natAbs) * (‖g.coeff ab.2‖ * r.val ^ ab.2.natAbs) *
      ‖h.toWeighted‖ ≤ (ε / M) * (max ‖f.toWeighted‖ ‖g.toWeighted‖ * ‖h.toWeighted‖) := by
    rcases hnot with h1 | h2
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul (lt_of_not_ge h1).le
        ((WeightedC0.term_le_norm g.toWeighted ab.2).trans
          (le_max_right ‖f.toWeighted‖ ‖g.toWeighted‖)) hn2
        (div_pos hε hM).le) (norm_nonneg h.toWeighted)).trans_eq (mul_assoc _ _ _)
    · rw [mul_comm (‖f.coeff ab.1‖ * r.val ^ ab.1.natAbs)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (lt_of_not_ge h2).le
        ((WeightedC0.term_le_norm f.toWeighted ab.1).trans
          (le_max_left ‖f.toWeighted‖ ‖g.toWeighted‖)) hn1
        (div_pos hε hM).le) (norm_nonneg h.toWeighted)).trans_eq (mul_assoc _ _ _)
  exact hbound.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
                            nlinarith [le_max_left ‖f.toWeighted‖ ‖g.toWeighted‖,
                              norm_nonneg f.toWeighted, norm_nonneg h.toWeighted])

instance : CommRing (TateAnnulus p r) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  add_comm _ _ := ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc f g h := ext fun n => by
    simp only [coeff_mul]
    let F : ℤ × ℤ → ℂ_[p] := fun ab => f.coeff ab.1 * g.coeff ab.2 * h.coeff (n - ab.1 - ab.2)
    have hF : Summable F := summable_triple f g h n
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      ⟨fun ka => (ka.2, ka.1 - ka.2), fun ab => (ab.1 + ab.2, ab.1),
        fun ⟨k, a⟩ => by simp, fun ⟨a, b⟩ => by simp⟩
    have hFe : Summable (F ∘ e) := (e.summable_iff).mpr hF
    have hL : ∑' k : ℤ, (∑' a : ℤ, f.coeff a * g.coeff (k - a)) * h.coeff (n - k) = ∑' q, F q := by
      calc _ = ∑' k : ℤ, ∑' a : ℤ, (F ∘ e) (k, a) := by
            congr 1; ext k; rw [← tsum_mul_right]; congr 1; ext a
            simp only [Function.comp_apply, F, e, Equiv.coe_fn_mk]
            rw [show n - a - (k - a) = n - k by ring]
        _ = ∑' q : ℤ × ℤ, (F ∘ e) q := hFe.tsum_prod.symm
        _ = ∑' q : ℤ × ℤ, F q := e.tsum_eq F
    have hR : ∑' a : ℤ, f.coeff a * ∑' b : ℤ, g.coeff b * h.coeff (n - a - b) = ∑' q, F q := by
      calc _ = ∑' a : ℤ, ∑' b : ℤ, F (a, b) := by
            congr 1; ext a; rw [← tsum_mul_left]; congr 1; ext b; simp only [F]; ring
        _ = ∑' q : ℤ × ℤ, F q := hF.tsum_prod.symm
    rw [hL, ← hR]
  one_mul f := ext fun n => by
    rw [coeff_mul, tsum_eq_single (0 : ℤ)]
    · simp
    · intro k hk; simp [hk]
  mul_one f := ext fun n => by
    rw [coeff_mul, tsum_eq_single n]
    · simp
    · intro k hk; simp [sub_eq_zero.not.mpr hk.symm]
  left_distrib f g h := ext fun n => by
    simp only [coeff_mul, coeff_add, mul_add]
    exact (summable_mul_coeff f g n).tsum_add (summable_mul_coeff f h n)
  right_distrib f g h := ext fun n => by
    simp only [coeff_mul, coeff_add, add_mul]
    exact (summable_mul_coeff f h n).tsum_add (summable_mul_coeff g h n)
  zero_mul _ := ext fun _ => by simp
  mul_zero _ := ext fun _ => by simp
  mul_comm f g := ext fun n => by
    simp only [coeff_mul]
    simpa [mul_comm] using ((Equiv.subLeft n).tsum_eq fun k => f.coeff k * g.coeff (n - k)).symm

instance : NormedCommRing (TateAnnulus p r) where
  norm f := ‖f.toWeighted‖
  dist f g := dist f.toWeighted g.toWeighted
  dist_self f := dist_self f.toWeighted
  dist_comm f g := dist_comm f.toWeighted g.toWeighted
  dist_triangle f g h := dist_triangle f.toWeighted g.toWeighted h.toWeighted
  eq_of_dist_eq_zero h := ext fun k => congr_arg (fun w => w k) (eq_of_dist_eq_zero h)
  dist_eq f g := dist_eq_norm_neg_add f.toWeighted g.toWeighted
  norm_mul_le f g := (WeightedC0.norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    fun n => mul_coeff_bound f g n

@[simp] lemma norm_toWeighted (f : TateAnnulus p r) : ‖f.toWeighted‖ = ‖f‖ := rfl

lemma norm_le_iff {f : TateAnnulus p r} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ k : ℤ, ‖f.coeff k‖ * r.val ^ k.natAbs ≤ C := WeightedC0.norm_le_iff hC

lemma term_le_norm (f : TateAnnulus p r) (k : ℤ) : ‖f.coeff k‖ * r.val ^ k.natAbs ≤ ‖f‖ :=
  WeightedC0.term_le_norm f.toWeighted k

lemma norm_add_le_max (f g : TateAnnulus p r) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  WeightedC0.norm_add_le_max f.toWeighted g.toWeighted

lemma exists_eq_norm {f : TateAnnulus p r} (hf : f ≠ 0) :
    ∃ k : ℤ, ‖f.coeff k‖ * r.val ^ k.natAbs = ‖f‖ :=
  WeightedC0.exists_eq_norm (f := f.toWeighted) fun h =>
    hf (ext fun k => by change f.toWeighted k = (0 : WeightedC0 _ _ _) k; rw [h])

instance : IsUltrametricDist (TateAnnulus p r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm norm_add_le_max

instance : NormOneClass (TateAnnulus p r) where
  norm_one := by
    change ‖WeightedC0.single (p := p)
      (w := fun k : ℤ => PosReal.pow r.toPosReal k.natAbs) (0 : ℤ) 1‖ = 1
    simp [WeightedC0.norm_single]

instance : SMul ℂ_[p] (TateAnnulus p r) := ⟨fun c f => ⟨c • f.toWeighted⟩⟩

@[simp] lemma coeff_smul (c : ℂ_[p]) (f : TateAnnulus p r) (k : ℤ) :
    (c • f).coeff k = c * f.coeff k := rfl

@[simp] lemma coeff_sum {α : Type*} (s : Finset α) (f : α → TateAnnulus p r) (k : ℤ) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance : Module ℂ_[p] (TateAnnulus p r) where
  one_smul _ := ext fun _ => one_mul _
  mul_smul _ _ _ := ext fun _ => mul_assoc _ _ _
  smul_zero _ := ext fun _ => mul_zero _
  smul_add _ _ _ := ext fun _ => mul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_mul _ _ _
  zero_smul _ := ext fun _ => zero_mul _

instance : Algebra ℂ_[p] (TateAnnulus p r) where
  algebraMap :=
    { toFun := fun c => ⟨WeightedC0.single (0 : ℤ) c⟩
      map_one' := rfl
      map_mul' := fun a b => ext fun n => by
        rw [coeff_mul, tsum_eq_single (0 : ℤ)]
        · by_cases hn : n = 0
          · subst hn; simp
          · simp [hn]
        · intro k hk; simp [hk]
      map_zero' := ext fun _ => by
        simp only [coeff_mk, coeff_zero, WeightedC0.single_zero, WeightedC0.zero_apply]
      map_add' := fun a b => ext fun k => by
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk] }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := ext fun n => by
    simp only [coeff_smul, coeff_mul, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro k hk; simp [hk]

@[simp] lemma coeff_algebraMap (c : ℂ_[p]) (k : ℤ) :
    (algebraMap ℂ_[p] (TateAnnulus p r) c).coeff k = if k = 0 then c else 0 :=
  WeightedC0.single_apply (0 : ℤ) k c

instance : NormedAlgebra ℂ_[p] (TateAnnulus p r) where
  norm_smul_le c f := norm_smul_le c f.toWeighted

/-- Isometric equivalence `TateAnnulus p r ≃ᵢ WeightedC0 p ℤ ...`. -/
def toWeightedIsometry :
    TateAnnulus p r ≃ᵢ WeightedC0 p ℤ (fun k => PosReal.pow r.toPosReal k.natAbs) where
  toFun f := f.toWeighted
  invFun w := ⟨w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

instance : CompleteSpace (TateAnnulus p r) := toWeightedIsometry.completeSpace_iff.mpr inferInstance

/-! #### Disk Embedding, `T`/`Tinv`, Derivation `D`, Dwork Operator `U`, Restriction, Evaluation -/

/-- Isometric `ℂ_[p]`-algebra embedding `TateDisk p r.toPosReal →ₐ[ℂ_[p]] TateAnnulus p r`. -/
def ofDisk (r : RadiusGtOne) : TateDisk p r.toPosReal →ₐ[ℂ_[p]] TateAnnulus p r where
  toFun f := ofFun (fun k => match k with | Int.ofNat n => f.coeff n | Int.negSucc _ => 0) <| by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (TateDisk.tendsto_coeff_zero f)) ε hε
    have hfin : ({ k : ℤ | ∃ n < N, k = Int.ofNat n } : Set ℤ).Finite :=
      ((Set.finite_lt_nat N).image Int.ofNat).subset fun k ⟨n, hn, hkn⟩ => ⟨n, hn, hkn.symm⟩
    filter_upwards [hfin.compl_mem_cofinite] with k hk
    rw [Real.dist_eq, sub_zero]
    cases k with
    | ofNat n =>
      have hn : N ≤ n := not_lt.mp fun hlt => hk ⟨n, hlt, rfl⟩
      simpa [Real.dist_eq, RadiusGtOne.toPosReal_val] using hN n hn
    | negSucc n => simpa using hε
  map_one' := ext fun k => by cases k <;> simp [TateDisk.coeff_one]
  map_mul' f g := ext fun n => by
    cases n with
    | ofNat m =>
      simp only [coeff_ofFun, coeff_mul, TateDisk.coeff_mul]
      rw [tsum_eq_sum (s := (Finset.range (m + 1)).image Int.ofNat)]
      · rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)]
        refine Finset.sum_nbij' (fun kl => kl.1) (fun i => (i, m - i)) ?_ ?_ ?_ ?_ ?_
        · intro kl hkl; rw [Finset.mem_range, Nat.lt_succ_iff]
          have := Finset.mem_antidiagonal.mp hkl; omega
        · intro i hi; rw [Finset.mem_antidiagonal]
          exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        · intro kl hkl; have := Finset.mem_antidiagonal.mp hkl; exact Prod.ext rfl (by omega)
        · intro _ _; rfl
        · intro kl hkl
          have hsum := Finset.mem_antidiagonal.mp hkl
          have hsub : Int.ofNat m - Int.ofNat kl.1 = Int.ofNat kl.2 := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [hsub]
      · intro k hk
        cases k with
        | ofNat i =>
          have hgt : m < i := by
            by_contra hle; exact hk (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
          have hneg : Int.ofNat m - Int.ofNat i = Int.negSucc (i - m - 1) := by
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [hneg]; simp
        | negSucc _ => simp
    | negSucc m =>
      simp only [coeff_ofFun, coeff_mul]; symm
      have h0 : ∀ k : ℤ, (match k with | Int.ofNat n => f.coeff n | Int.negSucc _ => 0) *
          (match Int.negSucc m - k with | Int.ofNat n => g.coeff n | Int.negSucc _ => 0) = 0 := by
        intro k; cases k with
        | ofNat i =>
          have hneg : Int.negSucc m - Int.ofNat i = Int.negSucc (m + i) := by
            rw [Int.negSucc_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
          rw [hneg, mul_zero]
        | negSucc _ => rw [zero_mul]
      simp [h0]
  map_zero' := ext fun k => by cases k <;> simp
  map_add' f g := ext fun k => by cases k <;> simp
  commutes' c := ext fun k => by cases k <;> simp [TateDisk.coeff_algebraMap]

@[simp] lemma coeff_ofDisk_natCast (f : TateDisk p r.toPosReal) (n : ℕ) :
    (ofDisk r f).coeff (n : ℤ) = f.coeff n := rfl

@[simp] lemma coeff_ofDisk_negSucc (f : TateDisk p r.toPosReal) (n : ℕ) :
    (ofDisk r f).coeff (Int.negSucc n) = 0 := rfl

lemma norm_ofDisk (f : TateDisk p r.toPosReal) : ‖ofDisk r f‖ = ‖f‖ :=
  le_antisymm ((norm_le_iff (norm_nonneg f)).mpr fun k => by
    cases k with
    | ofNat n => simpa using TateDisk.term_le_norm f n
    | negSucc n => simp [norm_nonneg f])
    ((TateDisk.norm_le_iff (norm_nonneg _)).mpr fun n => by
      simpa using term_le_norm (ofDisk r f) (n : ℤ))

lemma ofDisk_injective : Function.Injective (ofDisk (p := p) r) := fun _ _ h =>
  TateDisk.ext fun n => congr_arg (fun a : TateAnnulus p r => a.coeff (n : ℤ)) h

/-- Coordinate `T` in `TateAnnulus p r`. -/
def T : TateAnnulus p r := ⟨WeightedC0.single (1 : ℤ) 1⟩

/-- Inverse coordinate `T⁻¹` in `TateAnnulus p r`. -/
def Tinv : TateAnnulus p r := ⟨WeightedC0.single (-1 : ℤ) 1⟩

@[simp] lemma coeff_T (k : ℤ) : (T : TateAnnulus p r).coeff k = if k = 1 then 1 else 0 :=
  WeightedC0.single_apply (1 : ℤ) k 1

@[simp] lemma coeff_Tinv (k : ℤ) : (Tinv : TateAnnulus p r).coeff k = if k = -1 then 1 else 0 :=
  WeightedC0.single_apply (-1 : ℤ) k 1

@[simp] lemma norm_T : ‖(T : TateAnnulus p r)‖ = r.val := by
  change ‖WeightedC0.single (p := p)
    (w := fun k : ℤ => PosReal.pow r.toPosReal k.natAbs) (1 : ℤ) 1‖ = r.val
  simp [WeightedC0.norm_single]

@[simp] lemma norm_Tinv : ‖(Tinv : TateAnnulus p r)‖ = r.val := by
  change ‖WeightedC0.single (p := p)
    (w := fun k : ℤ => PosReal.pow r.toPosReal k.natAbs) (-1 : ℤ) 1‖ = r.val
  simp [WeightedC0.norm_single]

@[simp] lemma T_mul_Tinv : (T : TateAnnulus p r) * Tinv = 1 := ext fun n => by
  rw [coeff_mul, tsum_eq_single (1 : ℤ)]
  · by_cases hn : n = 0 <;> simp [hn]
  · intro k hk; simp [hk]

@[simp] lemma Tinv_mul_T : (Tinv : TateAnnulus p r) * T = 1 := by rw [mul_comm, T_mul_Tinv]

@[simp] lemma ofDisk_T : ofDisk r (TateDisk.T : TateDisk p r.toPosReal) = T := ext fun k => by
  cases k with
  | ofNat n => simp [TateDisk.coeff_T]
  | negSucc n => simp

/-- Euler derivation `D = T d/dT` on `TateAnnulus p r`, `(D f).coeff k = k * f.coeff k`. -/
def D : TateAnnulus p r →L[ℂ_[p]] TateAnnulus p r :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨WeightedC0.diagCLM (fun k : ℤ => (k : ℂ_[p])) 1 zero_le_one
          (IsUltrametricDist.norm_intCast_le_one ℂ_[p]) f.toWeighted⟩
      map_add' := fun f g => ext fun k => by
        change (k : ℂ_[p]) * (f.coeff k + g.coeff k) =
          (k : ℂ_[p]) * f.coeff k + (k : ℂ_[p]) * g.coeff k
        exact mul_add _ _ _
      map_smul' := fun c f => ext fun k => by
        change (k : ℂ_[p]) * (c * f.coeff k) = c * ((k : ℂ_[p]) * f.coeff k)
        ring }
    1 fun f => by
      rw [one_mul]; refine (norm_le_iff (norm_nonneg f)).mpr fun k => ?_
      change ‖(k : ℂ_[p]) * f.coeff k‖ * r.val ^ k.natAbs ≤ ‖f‖; rw [norm_mul, mul_assoc]
      exact (mul_le_mul (IsUltrametricDist.norm_intCast_le_one ℂ_[p] k) (term_le_norm f k)
        (mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)) zero_le_one).trans_eq (one_mul _)

@[simp] lemma coeff_D (f : TateAnnulus p r) (k : ℤ) : (D f).coeff k = (k : ℂ_[p]) * f.coeff k := rfl

lemma norm_D_le (f : TateAnnulus p r) : ‖D f‖ ≤ ‖f‖ := (norm_le_iff (norm_nonneg f)).mpr fun k => by
  rw [coeff_D, norm_mul, mul_assoc]
  exact (mul_le_mul (IsUltrametricDist.norm_intCast_le_one ℂ_[p] k) (term_le_norm f k)
    (mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)) zero_le_one).trans_eq (one_mul _)

lemma D_mul (f g : TateAnnulus p r) : D (f * g) = D f * g + f * D g := ext fun n => by
  rw [coeff_D, coeff_add, coeff_mul, coeff_mul, coeff_mul,
    ← (summable_mul_coeff (D f) g n).tsum_add (summable_mul_coeff f (D g) n), ← tsum_mul_left]
  congr 1; ext k; simp only [coeff_D, Int.cast_sub]; ring

lemma D_ofDisk (f : TateDisk p r.toPosReal) : D (ofDisk r f) = ofDisk r (TateDisk.D f) :=
  ext fun k => by cases k <;> simp

/-- Dwork operator `U_m : TateAnnulus p r →L[ℂ_[p]] TateAnnulus p (r^m)`. -/
def U (m : ℕ) (hm : 0 < m) : TateAnnulus p r →L[ℂ_[p]] TateAnnulus p (r.pow m hm) :=
  LinearMap.mkContinuous
    { toFun := fun f => ofFun (fun k => f.coeff ((m : ℤ) * k)) <| by
        have hinj : Function.Injective (fun k : ℤ => (m : ℤ) * k) :=
          mul_right_injective₀ (Nat.cast_ne_zero.mpr hm.ne')
        exact ((tendsto_coeff_zero f).comp hinj.tendsto_cofinite).congr fun k => by
          simp only [Function.comp_apply, RadiusGtOne.pow_val, Int.natAbs_mul, Int.natAbs_natCast,
            pow_mul]
      map_add' := fun _ _ => ext fun _ => rfl
      map_smul' := fun _ _ => ext fun _ => rfl }
    1 fun f => by
      rw [one_mul]; refine (norm_le_iff (norm_nonneg f)).mpr fun k => ?_
      change ‖f.coeff ((m : ℤ) * k)‖ * (r.val ^ m) ^ k.natAbs ≤ ‖f‖
      simpa only [Int.natAbs_mul, Int.natAbs_natCast, pow_mul] using term_le_norm f ((m : ℤ) * k)

@[simp] lemma coeff_U (m : ℕ) (hm : 0 < m) (f : TateAnnulus p r) (k : ℤ) :
    (U m hm f).coeff k = f.coeff ((m : ℤ) * k) := rfl

lemma norm_U_le (m : ℕ) (hm : 0 < m) (f : TateAnnulus p r) : ‖U m hm f‖ ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg f)).mpr fun k => by
    simpa only [coeff_U, RadiusGtOne.pow_val, Int.natAbs_mul, Int.natAbs_natCast, pow_mul] using
      term_le_norm f ((m : ℤ) * k)

lemma D_U (m : ℕ) (hm : 0 < m) (f : TateAnnulus p r) :
    (m : ℂ_[p]) • D (U m hm f) = U m hm (D f) := ext fun _ => by simp [mul_assoc]

lemma U_ofDisk (m : ℕ) (hm : 0 < m) (f : TateDisk p r.toPosReal) :
    U m hm (ofDisk r f) = ofDisk (r.pow m hm) (TateDisk.U m hm f) := ext fun k => by
  cases k with
  | ofNat n =>
    have hmul : (m : ℤ) * (n : ℤ) = ((m * n : ℕ) : ℤ) := by push_cast; rfl
    rw [coeff_U, Int.ofNat_eq_natCast, hmul, coeff_ofDisk_natCast]; rfl
  | negSucc n =>
    have hneg : (m : ℤ) * Int.negSucc n = Int.negSucc (m * (n + 1) - 1) := by
      have hm1 : 1 ≤ m * (n + 1) := Nat.mul_pos hm (Nat.succ_pos n)
      rw [Int.negSucc_eq, Int.negSucc_eq, Nat.cast_sub hm1, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]; ring
    rw [coeff_U, hneg, coeff_ofDisk_negSucc]; rfl

/-- Restriction homomorphism `TateAnnulus p r₂ →ₐ[ℂ_[p]] TateAnnulus p r₁` for `r₁ ≤ r₂`. -/
def restrict {r₁ r₂ : RadiusGtOne} (h : r₁.val ≤ r₂.val) :
    TateAnnulus p r₂ →ₐ[ℂ_[p]] TateAnnulus p r₁ where
  toFun f := ofFun f.coeff <| squeeze_zero (f := fun k => ‖f.coeff k‖ * r₁.val ^ k.natAbs)
    (g := fun k => ‖f.coeff k‖ * r₂.val ^ k.natAbs)
    (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg r₁.pos.le _))
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r₁.pos.le h _) (norm_nonneg _))
    (tendsto_coeff_zero f)
  map_one' := ext fun k => by simp [coeff_one]
  map_mul' _ _ := ext fun _ => rfl
  map_zero' := ext fun _ => rfl
  map_add' _ _ := ext fun _ => rfl
  commutes' _ := ext fun k => by simp [coeff_algebraMap]

@[simp] lemma coeff_restrict {r₁ r₂ : RadiusGtOne} (h : r₁.val ≤ r₂.val)
    (f : TateAnnulus p r₂) (k : ℤ) : (restrict h f).coeff k = f.coeff k := rfl

lemma restrict_injective {r₁ r₂ : RadiusGtOne} (h : r₁.val ≤ r₂.val) :
    Function.Injective (restrict (p := p) h) :=
  fun _ _ heq => ext fun k => congr_arg (fun g => g.coeff k) heq

lemma norm_restrict_le {r₁ r₂ : RadiusGtOne} (h : r₁.val ≤ r₂.val) (f : TateAnnulus p r₂) :
    ‖restrict h f‖ ≤ ‖f‖ := (norm_le_iff (norm_nonneg f)).mpr fun k =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r₁.pos.le h _) (norm_nonneg _)).trans
    (term_le_norm f k)

lemma restrict_ofDisk {r₁ r₂ : RadiusGtOne} (h : r₁.val ≤ r₂.val) (f : TateDisk p r₂.toPosReal) :
    restrict h (ofDisk r₂ f) = ofDisk r₁ (TateDisk.restrict h f) := ext fun k => by cases k <;> rfl

private lemma norm_zpow_le_r_pow (z : ℂ_[p]) (hz1 : r.val⁻¹ ≤ ‖z‖) (hz2 : ‖z‖ ≤ r.val) (k : ℤ) :
    ‖z ^ k‖ ≤ r.val ^ k.natAbs := by
  cases k with
  | ofNat n => simpa using pow_le_pow_left₀ (norm_nonneg z) hz2 n
  | negSucc n =>
    rw [zpow_negSucc, norm_inv, norm_pow, Int.natAbs_negSucc]
    have hpos : 0 < r.val⁻¹ ^ (n + 1) := pow_pos (inv_pos.mpr r.pos) (n + 1)
    calc (‖z‖ ^ (n + 1))⁻¹ ≤ (r.val⁻¹ ^ (n + 1))⁻¹ :=
          inv_anti₀ hpos (pow_le_pow_left₀ (inv_nonneg.mpr r.pos.le) hz1 (n + 1))
      _ = r.val ^ (n + 1) := by rw [inv_pow, inv_inv]

lemma summable_eval (z : ℂ_[p]) (hz1 : r.val⁻¹ ≤ ‖z‖) (hz2 : ‖z‖ ≤ r.val) (f : TateAnnulus p r) :
    Summable (fun k : ℤ => f.coeff k * z ^ k) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (f := fun k => ‖f.coeff k * z ^ k‖)
    (g := fun k => ‖f.coeff k‖ * r.val ^ k.natAbs) (fun _ => norm_nonneg _)
    (fun k => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_zpow_le_r_pow z hz1 hz2 k) (norm_nonneg _))
    (tendsto_coeff_zero f)

/-- Evaluation `f ↦ f(z)` on the annulus `r⁻¹ ≤ ‖z‖ ≤ r` as a `ℂ_[p]`-algebra homomorphism. -/
def eval (z : ℂ_[p]) (hz1 : r.val⁻¹ ≤ ‖z‖) (hz2 : ‖z‖ ≤ r.val) :
    TateAnnulus p r →ₐ[ℂ_[p]] ℂ_[p] where
  toFun f := ∑' k : ℤ, f.coeff k * z ^ k
  map_one' := by simp only [coeff_one, ite_mul, one_mul, zero_mul, tsum_ite_eq, zpow_zero]
  map_mul' f g := by
    have hz0 : z ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr r.pos).trans_le hz1)
    have hf := summable_eval z hz1 hz2 f; have hg := summable_eval z hz1 hz2 g
    have hprod := summable_prod_mul hf hg (M := max ‖f‖ ‖g‖) (le_max_of_le_left (norm_nonneg f))
      (fun k => by
        rw [norm_mul]
        exact ((mul_le_mul_of_nonneg_left (norm_zpow_le_r_pow z hz1 hz2 k) (norm_nonneg _)).trans
          (term_le_norm f k)).trans (le_max_left _ _))
      (fun k => by
        rw [norm_mul]
        exact ((mul_le_mul_of_nonneg_left (norm_zpow_le_r_pow z hz1 hz2 k) (norm_nonneg _)).trans
          (term_le_norm g k)).trans (le_max_right _ _))
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      ⟨fun nk => (nk.2, nk.1 - nk.2), fun km => (km.1 + km.2, km.1),
        fun ⟨n, k⟩ => by simp, fun ⟨k, m⟩ => by simp⟩
    have hpe := (e.summable_iff).mpr hprod
    calc ∑' n : ℤ, (∑' k : ℤ, f.coeff k * g.coeff (n - k)) * z ^ n
        = ∑' n : ℤ, ∑' k : ℤ, (f.coeff k * z ^ k) * (g.coeff (n - k) * z ^ (n - k)) := by
            congr 1; ext n; rw [← tsum_mul_right]; congr 1; ext k
            rw [show z ^ n = z ^ k * z ^ (n - k) by rw [← zpow_add₀ hz0, add_sub_cancel]]; ring
      _ = ∑' q : ℤ × ℤ, (fun km : ℤ × ℤ => (f.coeff km.1 * z ^ km.1) * (g.coeff km.2 * z ^ km.2))
            (e q) := hpe.tsum_prod.symm
      _ = ∑' km : ℤ × ℤ, (f.coeff km.1 * z ^ km.1) * (g.coeff km.2 * z ^ km.2) :=
            e.tsum_eq (fun km : ℤ × ℤ => (f.coeff km.1 * z ^ km.1) * (g.coeff km.2 * z ^ km.2))
      _ = (∑' k : ℤ, f.coeff k * z ^ k) * (∑' m : ℤ, g.coeff m * z ^ m) :=
            (hf.hasSum.mul hg.hasSum hprod).tsum_eq
  map_zero' := by simp
  map_add' f g := by
    simp only [coeff_add, add_mul]
    exact (summable_eval z hz1 hz2 f).tsum_add (summable_eval z hz1 hz2 g)
  commutes' c := by
    simp only [coeff_algebraMap, ite_mul, zero_mul, tsum_ite_eq, zpow_zero, mul_one,
      Algebra.algebraMap_self, RingHom.id_apply]

lemma norm_eval_le (z : ℂ_[p]) (hz1 : r.val⁻¹ ≤ ‖z‖) (hz2 : ‖z‖ ≤ r.val) (f : TateAnnulus p r) :
    ‖eval z hz1 hz2 f‖ ≤ ‖f‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun k => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_zpow_le_r_pow z hz1 hz2 k) (norm_nonneg _)).trans
      (term_le_norm f k)

@[simp] lemma eval_ofDisk (z : ℂ_[p]) (hz1 : r.val⁻¹ ≤ ‖z‖) (hz2 : ‖z‖ ≤ r.val)
    (f : TateDisk p r.toPosReal) : eval z hz1 hz2 (ofDisk r f) = TateDisk.eval z hz2 f := by
  change ∑' k : ℤ, (ofDisk r f).coeff k * z ^ k = ∑' n : ℕ, f.coeff n * z ^ n
  rw [← (Int.ofNat_injective).tsum_eq (f := fun k : ℤ => (ofDisk r f).coeff k * z ^ k)]
  · simp only [Int.ofNat_eq_natCast, coeff_ofDisk_natCast, zpow_natCast]
  · intro k hk; cases k with
    | ofNat n => exact ⟨n, rfl⟩
    | negSucc n => simp at hk

@[simp] lemma eval_T (z : ℂ_[p]) (hz1 : r.val⁻¹ ≤ ‖z‖) (hz2 : ‖z‖ ≤ r.val) :
    eval z hz1 hz2 (T : TateAnnulus p r) = z := by
  change ∑' k : ℤ, (T : TateAnnulus p r).coeff k * z ^ k = z
  simp only [coeff_T, ite_mul, one_mul, zero_mul, tsum_ite_eq, zpow_one]

@[simp] lemma eval_Tinv (z : ℂ_[p]) (hz1 : r.val⁻¹ ≤ ‖z‖) (hz2 : ‖z‖ ≤ r.val) :
    eval z hz1 hz2 (Tinv : TateAnnulus p r) = z⁻¹ := by
  change ∑' k : ℤ, (Tinv : TateAnnulus p r).coeff k * z ^ k = z⁻¹
  simp only [coeff_Tinv, ite_mul, one_mul, zero_mul, tsum_ite_eq, zpow_neg_one]

/-! #### Super-Exponential Contraction Lemma -/

private lemma sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | n + 5, _ => by
    have ih := sq_le_two_pow (n + 4) (by omega)
    rw [pow_succ]; ring_nf at ih ⊢; nlinarith

/-- Super-exponential contraction lemma on `TateAnnulus p r`: any nonzero-eigenvalue
eigenvector `v : Fin m → TateAnnulus p r` of `f ↦ restrict (U_q (A * f))` with `q ≥ 2` and
holomorphic matrix `A` on the disk automatically lies in `ofDisk r (TateDisk p r.toPosReal)`. -/
theorem mem_disk_of_U_eigenvec {q m : ℕ} (hq : 2 ≤ q)
    (A : Matrix (Fin m) (Fin m) (TateDisk p r.toPosReal))
    (lam : ℂ_[p]) (hlam : lam ≠ 0) (v : Fin m → TateAnnulus p r)
    (heig : ∀ i, restrict (r.le_pow q (by omega))
      (U q (by omega) (∑ j, ofDisk r (A i j) * v j)) = lam • v i) :
    ∃ w : Fin m → TateDisk p r.toPosReal, ∀ i, v i = ofDisk r (w i) := by
  have hqpos : 0 < q := by omega
  set M : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖
  set V : ℝ := 1 + ∑ j : Fin m, ‖v j‖
  have hM_pos : 0 < M := by positivity
  have hV_pos : 0 < V := by positivity
  have hA_le : ∀ i j, ‖A i j‖ ≤ M := fun i j => by
    have h1 := Finset.single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  have hv_le : ∀ j, ‖v j‖ ≤ V := fun j => by
    have h1 := Finset.single_le_sum (f := fun j' => ‖v j'‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    linarith
  set K : ℝ := M / ‖lam‖
  have hK_pos : 0 < K := div_pos hM_pos (norm_pos_iff.mpr hlam)
  have hiter : ∀ (s : ℕ) (i : Fin m) (a : ℕ), 1 ≤ a →
      ‖(v i).coeff (-(a : ℤ))‖ * r.val ^ a ≤ V * K ^ s / r.val ^ (a * (q ^ s - 1)) := by
    intro s; induction s with
    | zero =>
      intro i a _; simp only [pow_zero, mul_one, Nat.sub_self, mul_zero, div_one]
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using (term_le_norm (v i) (-(a : ℤ))).trans
        (hv_le i)
    | succ s ih =>
      intro i a ha
      have hcoef := congr_arg (fun f : TateAnnulus p r => f.coeff (-(a : ℤ))) (heig i)
      simp only [coeff_restrict, coeff_U, coeff_sum, coeff_smul] at hcoef
      have hB_nn : 0 ≤ M * V * K ^ s / r.val ^ (a * (q ^ (s + 1) - 1)) :=
        div_nonneg (mul_nonneg (mul_nonneg hM_pos.le hV_pos.le) (pow_nonneg hK_pos.le s))
          (pow_nonneg r.pos.le _)
      have hbound : ‖lam * (v i).coeff (-(a : ℤ))‖ * r.val ^ a ≤
          M * V * K ^ s / r.val ^ (a * (q ^ (s + 1) - 1)) := by
        rw [← hcoef]
        refine norm_sum_mul_le (pow_pos r.pos a) hB_nn fun j _ => ?_
        rw [coeff_mul]
        refine norm_tsum_mul_le (pow_pos r.pos a) hB_nn fun t => ?_
        cases t with
        | negSucc _ => simp [hB_nn]
        | ofNat t =>
          set b : ℕ := q * a + t
          have hsub : (q : ℤ) * -(a : ℤ) - (t : ℤ) = -(b : ℤ) := by
            simp only [b, Nat.cast_add, Nat.cast_mul]; ring
          rw [Int.ofNat_eq_natCast, coeff_ofDisk_natCast, hsub, norm_mul]
          have hih' : ‖(v j).coeff (-(b : ℤ))‖ * r.val ^ b ≤
              V * K ^ s / r.val ^ (q * a * (q ^ s - 1)) :=
            (ih j b (by nlinarith)).trans (div_le_div_of_nonneg_left
              (mul_nonneg hV_pos.le (pow_nonneg hK_pos.le s)) (pow_pos r.pos _)
              (pow_le_pow_right₀ r.one_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
          have hAt : ‖(A i j).coeff t‖ ≤ M :=
            (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r.one_le)).trans
              ((TateDisk.term_le_norm (A i j) t).trans (hA_le i j))
          have hvb : ‖(v j).coeff (-(b : ℤ))‖ * r.val ^ a ≤
              (‖(v j).coeff (-(b : ℤ))‖ * r.val ^ b) / r.val ^ ((q - 1) * a) := by
            rw [le_div_iff₀ (pow_pos r.pos _), mul_assoc, ← pow_add]
            refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r.one_le ?_) (norm_nonneg _)
            have hq1 : a + (q - 1) * a = q * a := by
              calc a + (q - 1) * a = (1 + (q - 1)) * a := by ring
                _ = q * a := by rw [show 1 + (q - 1) = q by omega]
            omega
          have hexp : q * a * (q ^ s - 1) + (q - 1) * a = a * (q ^ (s + 1) - 1) := by
            zify [Nat.one_le_pow s q hqpos, Nat.one_le_pow (s + 1) q hqpos,
              show 1 ≤ q by omega]; rw [pow_succ]; ring
          calc ‖(A i j).coeff t‖ * ‖(v j).coeff (-(b : ℤ))‖ * r.val ^ a
              = ‖(A i j).coeff t‖ * (‖(v j).coeff (-(b : ℤ))‖ * r.val ^ a) := by ring
            _ ≤ M * ((‖(v j).coeff (-(b : ℤ))‖ * r.val ^ b) / r.val ^ ((q - 1) * a)) :=
                mul_le_mul hAt hvb (mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)) hM_pos.le
            _ ≤ M * ((V * K ^ s / r.val ^ (q * a * (q ^ s - 1))) / r.val ^ ((q - 1) * a)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hih' (pow_nonneg r.pos.le _))
                  hM_pos.le
            _ = M * V * K ^ s / r.val ^ (a * (q ^ (s + 1) - 1)) := by
                rw [div_div, ← pow_add, hexp]; ring
      rw [norm_mul, mul_assoc] at hbound
      have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
      calc ‖(v i).coeff (-(a : ℤ))‖ * r.val ^ a
          ≤ (M * V * K ^ s / r.val ^ (a * (q ^ (s + 1) - 1))) / ‖lam‖ :=
            (le_div_iff₀' hlam_pos).mpr hbound
        _ = V * K ^ (s + 1) / r.val ^ (a * (q ^ (s + 1) - 1)) := by
            simp only [K, pow_succ]; field_simp [hlam_pos.ne']
  have hneg_zero : ∀ (i : Fin m) (n : ℕ), (v i).coeff (Int.negSucc n) = 0 := fun i n => by
    have hle0 : ‖(v i).coeff (-((n + 1 : ℕ) : ℤ))‖ * r.val ^ (n + 1) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨N, hN⟩ :=
        ((tendsto_pow_atTop_atTop_of_one_lt r.one_lt).eventually_ge_atTop K).exists
      obtain ⟨c, hc⟩ :=
        ((tendsto_pow_atTop_atTop_of_one_lt r.one_lt).eventually_gt_atTop (V / ε)).exists
      set s : ℕ := max 4 (N + c + 1)
      have hs_exp : N * s + c ≤ (n + 1) * (q ^ s - 1) := by
        have h2s : s ^ 2 ≤ 2 ^ s := sq_le_two_pow s (le_max_left _ _)
        have hqs : 2 ^ s ≤ q ^ s := Nat.pow_le_pow_left hq s
        have hlin : N * s + c + 1 ≤ s ^ 2 := by
          have hs1 : 1 ≤ s := by omega
          have hsN : N + c + 1 ≤ s := le_max_right _ _; nlinarith
        exact (show N * s + c ≤ q ^ s - 1 by omega).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
      have hpow_le : K ^ s * r.val ^ c ≤ r.val ^ ((n + 1) * (q ^ s - 1)) := by
        calc K ^ s * r.val ^ c ≤ (r.val ^ N) ^ s * r.val ^ c :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hN s) (pow_nonneg r.pos.le c)
          _ = r.val ^ (N * s + c) := by rw [← pow_mul, ← pow_add]
          _ ≤ r.val ^ ((n + 1) * (q ^ s - 1)) := pow_le_pow_right₀ r.one_le hs_exp
      refine (hiter s i (n + 1) (Nat.succ_pos n)).trans ?_
      calc V * K ^ s / r.val ^ ((n + 1) * (q ^ s - 1))
          ≤ V * K ^ s / (K ^ s * r.val ^ c) := div_le_div_of_nonneg_left
            (mul_nonneg hV_pos.le (pow_nonneg hK_pos.le s))
            (mul_pos (pow_pos hK_pos s) (pow_pos r.pos c)) hpow_le
        _ = V / r.val ^ c := by field_simp [(pow_pos hK_pos s).ne']
        _ ≤ ε := ((div_lt_iff₀ (pow_pos r.pos c)).mpr (by rwa [div_lt_iff₀ hε, mul_comm] at hc)).le
    exact norm_eq_zero.mp <| le_antisymm
      (nonpos_of_mul_nonpos_left (by simpa [Int.negSucc_eq] using hle0) (pow_pos r.pos _))
      (norm_nonneg _)
  refine ⟨fun i => TateDisk.ofFun (fun k => (v i).coeff (k : ℤ)) ?_, fun i => ext fun k => ?_⟩
  · rw [← Nat.cofinite_eq_atTop]
    exact ((tendsto_coeff_zero (v i)).comp Int.ofNat_injective.tendsto_cofinite).congr fun k => by
      simp
  · cases k with
    | ofNat n => rfl
    | negSucc n => exact hneg_zero i n

end TateAnnulus

end Dwork
