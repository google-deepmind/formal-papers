module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DiskFrobenius
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkFrobeniusMatrix
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkTraceHomotopy
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.MomentZeta
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.NilpotentPurity
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.TeichmullerLift

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Dwork Trace Formula on Teichmüller Fibers and Moment Bridge

Proves the Dwork trace formula identifying the trace of the Frobenius matrix
`dworkFrobMatrixQ p m s (d * r)` evaluated at a Teichmüller lift `t₀ = teichLift p a` with
`(-1)^m` times the `(m + 1)`-dimensional hyper-Kloosterman sum over `FqSubfield p d r`, and
deduces the moment-sum identity for `2k`-fold tensor products of Dwork Frobenius matrices.

1. **Top-cohomology splitting** (`tateDivLinearCLM`,
   `nuclearTrace_koszulProj_dworkPsiQ_sub_dworkPhiQ`): division by `T - t₀` on
   `DiskVec p (m + 1) R` (`‖t₀‖ = 1 < R`) yields
   `Tr(koszulProj ∘ dworkPsiQ) - Tr(koszulProj ∘ dworkPhiQ) = Tr(A_q^s(t₀))`.
2. **Character-sum evaluation** (`sum_eval_dworkThetaSeriesQ_eq_trace_sub`): elementary
   geometric-series orthogonality identifies `(q - 1)^m * (Tr(dworkPsiQ) - Tr(dworkPhiQ))`
   with the sum of `Θ_s^{(D)}` over the Teichmüller torus fiber `H(t₀)`.
3. **Main trace formula & moment bridge** (`trace_dworkFrobMatrixQ_eval_teichLift`,
   `trace_dworkFrobMatrixQ_eval_teichLift_pow`, `frobMatIter_dworkFrobMatrixQ_eq`,
   `sum_trace_frobMatIter_tensor_eq_moment`).
-/

@[expose] public section

noncomputable section

namespace Dwork

open Filter Topology
open scoped BigOperators Matrix

/-! ### Part 1: Division by `T - t₀` on `TateDisk` and `DiskVec` -/

section TateDivision

variable {p : ℕ} [Fact p.Prime]

private lemma summable_tateDiv_term {R : PosReal} (hR : 1 < R.val)
    {t₀ : ℂ_[p]} (ht₀ : ‖t₀‖ ≤ 1) (f : TateDisk p R) (k : ℕ) :
    Summable fun j : ℕ => f.coeff (k + 1 + j) * t₀ ^ j := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  have htend : Tendsto (fun j : ℕ => ‖f‖ / R.val ^ (k + 1 + j)) atTop (nhds 0) := by
    have hinv : Tendsto (fun j : ℕ => R.val⁻¹ ^ j) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr R.property.le)
          (inv_lt_one_of_one_lt₀ hR)
    have hmul := hinv.const_mul (‖f‖ / R.val ^ (k + 1))
    rw [mul_zero] at hmul
    refine hmul.congr fun j => ?_
    rw [pow_add R.val (k + 1) j, inv_pow]; field_simp [R.property.ne']
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) htend
  rw [norm_mul, norm_pow]
  have h1 : ‖f.coeff (k + 1 + j)‖ ≤ ‖f‖ / R.val ^ (k + 1 + j) := by
    rw [le_div_iff₀ (pow_pos R.property _)]
    exact TateDisk.term_le_norm f (k + 1 + j)
  calc ‖f.coeff (k + 1 + j)‖ * ‖t₀‖ ^ j
      ≤ (‖f‖ / R.val ^ (k + 1 + j)) * 1 :=
        mul_le_mul h1 (pow_le_one₀ (norm_nonneg _) ht₀) (pow_nonneg (norm_nonneg _) _)
          (div_nonneg (norm_nonneg _) (pow_nonneg R.property.le _))
    _ = ‖f‖ / R.val ^ (k + 1 + j) := mul_one _

/-- Continuous linear division by `T - t₀` on `TateDisk p R` (`‖t₀‖ ≤ 1 < R`):
`(σ₀ f).coeff k = ∑' j, f.coeff (k + 1 + j) * t₀^j`. -/
def tateDivLinearCLM {R : PosReal} (hR : 1 < R.val) (t₀ : ℂ_[p]) (ht₀ : ‖t₀‖ ≤ 1) :
    TateDisk p R →L[ℂ_[p]] TateDisk p R :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        TateDisk.ofFun (fun k => ∑' j : ℕ, f.coeff (k + 1 + j) * t₀ ^ j) <| by
          rw [Metric.tendsto_nhds]; intro ε hε
          have hε' : 0 < (ε / 2) * R.val := by positivity
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (TateDisk.tendsto_coeff_zero f)) _ hε'
          rw [Filter.eventually_atTop]
          refine ⟨N, fun k hk => ?_⟩
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg R.property.le _))]
          have hbd : ‖∑' j : ℕ, f.coeff (k + 1 + j) * t₀ ^ j‖ ≤ (ε / 2) / R.val ^ k := by
            refine norm_tsum_le_of_forall_le (by positivity)
              (summable_tateDiv_term hR ht₀ f k) fun j => ?_
            have hlt := hN (k + 1 + j) (by omega)
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg R.property.le _))] at hlt
            have hRj : R.val ^ k * R.val ≤ R.val ^ (k + 1 + j) := by
              rw [pow_add, pow_add, pow_one]
              exact le_mul_of_one_le_right (mul_nonneg (pow_nonneg R.property.le k) R.property.le)
                (one_le_pow₀ hR.le)
            rw [norm_mul, norm_pow, le_div_iff₀ (pow_pos R.property k)]
            calc ‖f.coeff (k + 1 + j)‖ * ‖t₀‖ ^ j * R.val ^ k
                ≤ ‖f.coeff (k + 1 + j)‖ * 1 * R.val ^ k :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) ht₀) (norm_nonneg _))
                    (pow_nonneg R.property.le k)
              _ = ‖f.coeff (k + 1 + j)‖ * R.val ^ k := by ring
              _ = (‖f.coeff (k + 1 + j)‖ * (R.val ^ k * R.val)) / R.val := by
                  field_simp [R.property.ne']
              _ ≤ (‖f.coeff (k + 1 + j)‖ * R.val ^ (k + 1 + j)) / R.val :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRj
                      (norm_nonneg _)) R.property.le
              _ ≤ ((ε / 2) * R.val) / R.val := div_le_div_of_nonneg_right hlt.le R.property.le
              _ = ε / 2 := mul_div_cancel_right₀ _ R.property.ne'
          calc ‖∑' j : ℕ, f.coeff (k + 1 + j) * t₀ ^ j‖ * R.val ^ k
              ≤ ((ε / 2) / R.val ^ k) * R.val ^ k :=
                mul_le_mul_of_nonneg_right hbd (pow_nonneg R.property.le k)
            _ = ε / 2 := div_mul_cancel₀ _ (pow_ne_zero k R.property.ne')
            _ < ε := half_lt_self hε
      map_add' := fun f g => TateDisk.ext fun k => by
        simp only [TateDisk.coeff_ofFun, TateDisk.coeff_add, add_mul]
        exact (summable_tateDiv_term hR ht₀ f k).tsum_add (summable_tateDiv_term hR ht₀ g k)
      map_smul' := fun c f => TateDisk.ext fun k => by
        simp only [TateDisk.coeff_ofFun, TateDisk.coeff_smul, mul_assoc, RingHom.id_apply]
        exact tsum_mul_left }
    R.val⁻¹ fun f =>
      (TateDisk.norm_le_iff (mul_nonneg (inv_nonneg.mpr R.property.le)
          (norm_nonneg f))).mpr fun k => by
        change ‖∑' j : ℕ, f.coeff (k + 1 + j) * t₀ ^ j‖ * R.val ^ k ≤ R.val⁻¹ * ‖f‖
        have hbd : ‖∑' j : ℕ, f.coeff (k + 1 + j) * t₀ ^ j‖ ≤ ‖f‖ / R.val ^ (k + 1) := by
          refine norm_tsum_le_of_forall_le (div_nonneg (norm_nonneg _) (pow_nonneg R.property.le _))
            (summable_tateDiv_term hR ht₀ f k) fun j => ?_
          rw [norm_mul, norm_pow, le_div_iff₀ (pow_pos R.property (k + 1))]
          have hRj : R.val ^ (k + 1) ≤ R.val ^ (k + 1 + j) := by
            rw [pow_add R.val (k + 1) j]
            exact le_mul_of_one_le_right (pow_nonneg R.property.le _) (one_le_pow₀ hR.le)
          calc ‖f.coeff (k + 1 + j)‖ * ‖t₀‖ ^ j * R.val ^ (k + 1)
              ≤ ‖f.coeff (k + 1 + j)‖ * 1 * R.val ^ (k + 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) ht₀) (norm_nonneg _))
                  (pow_nonneg R.property.le _)
            _ = ‖f.coeff (k + 1 + j)‖ * R.val ^ (k + 1) := by ring
            _ ≤ ‖f.coeff (k + 1 + j)‖ * R.val ^ (k + 1 + j) :=
                mul_le_mul_of_nonneg_left hRj (norm_nonneg _)
            _ ≤ ‖f‖ := TateDisk.term_le_norm f (k + 1 + j)
        calc ‖∑' j : ℕ, f.coeff (k + 1 + j) * t₀ ^ j‖ * R.val ^ k
            ≤ (‖f‖ / R.val ^ (k + 1)) * R.val ^ k :=
              mul_le_mul_of_nonneg_right hbd (pow_nonneg R.property.le k)
          _ = R.val⁻¹ * ‖f‖ := by rw [pow_succ]; field_simp [R.property.ne']

private lemma coeff_T_sub_mul {R : PosReal} (t₀ : ℂ_[p]) (g : TateDisk p R) (k : ℕ) :
    ((TateDisk.T - t₀ • (1 : TateDisk p R)) * g).coeff k =
      (match k with | 0 => 0 | n + 1 => g.coeff n) - t₀ * g.coeff k := by
  rw [sub_mul, TateDisk.coeff_sub, smul_mul_assoc, one_mul, TateDisk.coeff_smul]
  congr 1
  rw [TateDisk.coeff_mul]
  cases k with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [TateDisk.coeff_T]
  | succ n =>
    rw [Finset.sum_eq_single (1, n)]
    · simp [TateDisk.coeff_T]
    · intro x hx hne
      have hx1 : x.1 ≠ 1 := fun h1 => hne (Prod.ext h1 (by
        have := Finset.mem_antidiagonal.mp hx; omega))
      simp [TateDisk.coeff_T, hx1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot

lemma tateDivLinearCLM_right_inv {R : PosReal} (hR : 1 < R.val) (t₀ : ℂ_[p]) (ht₀ : ‖t₀‖ ≤ 1)
    (f : TateDisk p R) :
    (TateDisk.T - t₀ • (1 : TateDisk p R)) * tateDivLinearCLM hR t₀ ht₀ f +
      TateDisk.eval t₀ (ht₀.trans hR.le) f • (1 : TateDisk p R) = f := by
  ext k
  rw [TateDisk.coeff_add, coeff_T_sub_mul, TateDisk.coeff_smul, TateDisk.coeff_one]
  cases k with
  | zero =>
    simp only [↓reduceIte, mul_one, zero_sub]
    change -(t₀ * ∑' j : ℕ, f.coeff (0 + 1 + j) * t₀ ^ j) +
        (∑' n : ℕ, f.coeff n * t₀ ^ n) = f.coeff 0
    rw [← tsum_mul_left, (TateDisk.summable_eval t₀ (ht₀.trans hR.le) f).tsum_eq_zero_add]
    have hshift : (∑' j : ℕ, t₀ * (f.coeff (0 + 1 + j) * t₀ ^ j)) =
        ∑' j : ℕ, f.coeff (j + 1) * t₀ ^ (j + 1) := by
      congr 1; funext j
      rw [show 0 + 1 + j = j + 1 by omega, pow_succ']; ring
    rw [hshift, pow_zero, mul_one]; ring
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
    change (∑' j : ℕ, f.coeff (n + 1 + j) * t₀ ^ j) -
        t₀ * (∑' j : ℕ, f.coeff (n + 1 + 1 + j) * t₀ ^ j) = f.coeff (n + 1)
    rw [(summable_tateDiv_term hR ht₀ f n).tsum_eq_zero_add, ← tsum_mul_left]
    have hshift : (∑' j : ℕ, t₀ * (f.coeff (n + 1 + 1 + j) * t₀ ^ j)) =
        ∑' j : ℕ, f.coeff (n + 1 + (j + 1)) * t₀ ^ (j + 1) := by
      congr 1; funext j
      rw [show n + 1 + 1 + j = n + 1 + (j + 1) by omega, pow_succ']; ring
    rw [hshift, add_zero, pow_zero, mul_one]; ring

lemma tateDivLinearCLM_left_inv {R : PosReal} (hR : 1 < R.val) (t₀ : ℂ_[p]) (ht₀ : ‖t₀‖ ≤ 1)
    (g : TateDisk p R) :
    tateDivLinearCLM hR t₀ ht₀ ((TateDisk.T - t₀ • (1 : TateDisk p R)) * g) = g := by
  ext k
  change (∑' j : ℕ, ((TateDisk.T - t₀ • (1 : TateDisk p R)) * g).coeff (k + 1 + j) * t₀ ^ j) =
    g.coeff k
  have hterm : ∀ j : ℕ, ((TateDisk.T - t₀ • (1 : TateDisk p R)) * g).coeff (k + 1 + j) * t₀ ^ j =
      g.coeff (k + j) * t₀ ^ j - g.coeff (k + (j + 1)) * t₀ ^ (j + 1) := fun j => by
    have hk : k + 1 + j = (k + j) + 1 := by omega
    rw [hk, coeff_T_sub_mul]
    simp only [show k + (j + 1) = k + j + 1 by omega, pow_succ']
    ring
  simp_rw [hterm]
  have hsum := (summable_tateDiv_term hR ht₀ ((TateDisk.T - t₀ • 1) * g) k).hasSum
  simp_rw [hterm] at hsum
  have htend_part : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
      (g.coeff (k + j) * t₀ ^ j - g.coeff (k + (j + 1)) * t₀ ^ (j + 1))) atTop
      (nhds (g.coeff k)) := by
    have htel : ∀ N : ℕ, ∑ j ∈ Finset.range N,
        (g.coeff (k + j) * t₀ ^ j - g.coeff (k + (j + 1)) * t₀ ^ (j + 1)) =
        g.coeff k - g.coeff (k + N) * t₀ ^ N := fun N => by
      have h := Finset.sum_range_sub' (fun j => g.coeff (k + j) * t₀ ^ j) N
      simpa only [add_zero, pow_zero, mul_one] using h
    simp_rw [htel]
    have htail : Tendsto (fun N : ℕ => g.coeff (k + N) * t₀ ^ N) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have htend0 : Tendsto (fun N : ℕ => ‖g‖ / R.val ^ (k + N)) atTop (nhds 0) := by
        have hinv : Tendsto (fun N : ℕ => R.val⁻¹ ^ N) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr R.property.le)
              (inv_lt_one_of_one_lt₀ hR)
        have hmul := hinv.const_mul (‖g‖ / R.val ^ k)
        rw [mul_zero] at hmul
        exact hmul.congr fun N => by rw [pow_add, inv_pow]; field_simp [R.property.ne']
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htend0
      rw [norm_mul, norm_pow]
      have h1 : ‖g.coeff (k + N)‖ ≤ ‖g‖ / R.val ^ (k + N) := by
        rw [le_div_iff₀ (pow_pos R.property _)]; exact TateDisk.term_le_norm g (k + N)
      calc ‖g.coeff (k + N)‖ * ‖t₀‖ ^ N
          ≤ (‖g‖ / R.val ^ (k + N)) * 1 :=
            mul_le_mul h1 (pow_le_one₀ (norm_nonneg _) ht₀) (pow_nonneg (norm_nonneg _) _)
              (div_nonneg (norm_nonneg _) (pow_nonneg R.property.le _))
        _ = ‖g‖ / R.val ^ (k + N) := mul_one _
    simpa only [sub_zero] using tendsto_const_nhds.sub htail
  have huniq := tendsto_nhds_unique hsum.tendsto_sum_nat htend_part
  exact hsum.tsum_eq.trans huniq

private def diskVecMulLinearCLM {N : ℕ} {R : PosReal} (t₀ : ℂ_[p]) :
    DiskVec p N R →L[ℂ_[p]] DiskVec p N R :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        diskVecEquiv.symm fun i => (TateDisk.T - t₀ • 1) * diskVecEquiv w i
      map_add' := fun _ _ => by
        apply diskVecEquiv.injective; ext i; simp [mul_add]
      map_smul' := fun _ _ => by
        apply diskVecEquiv.injective; ext i; simp }
    ‖(TateDisk.T - t₀ • (1 : TateDisk p R))‖ fun w =>
      norm_diskVecEquiv_symm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun i =>
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_diskVecEquiv_le w i) (norm_nonneg _))

private lemma diskVecEquiv_diskVecMulLinearCLM {N : ℕ} {R : PosReal} (t₀ : ℂ_[p])
    (w : DiskVec p N R) (i : Fin N) :
    diskVecEquiv (diskVecMulLinearCLM t₀ w) i = (TateDisk.T - t₀ • 1) * diskVecEquiv w i :=
  congrFun (diskVecEquiv.apply_symm_apply _) i

private def diskVecDivLinearCLM {N : ℕ} {R : PosReal} (hR : 1 < R.val) (t₀ : ℂ_[p])
    (ht₀ : ‖t₀‖ ≤ 1) : DiskVec p N R →L[ℂ_[p]] DiskVec p N R :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        diskVecEquiv.symm fun i => tateDivLinearCLM hR t₀ ht₀ (diskVecEquiv w i)
      map_add' := fun _ _ => by
        apply diskVecEquiv.injective; ext i; simp [map_add]
      map_smul' := fun _ _ => by
        apply diskVecEquiv.injective; ext i; simp [map_smul] }
    ‖tateDivLinearCLM (p := p) hR t₀ ht₀‖ fun w =>
      norm_diskVecEquiv_symm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun i =>
        ((tateDivLinearCLM hR t₀ ht₀).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_diskVecEquiv_le w i) (norm_nonneg _))

private lemma diskVecEquiv_diskVecDivLinearCLM {N : ℕ} {R : PosReal} (hR : 1 < R.val) (t₀ : ℂ_[p])
    (ht₀ : ‖t₀‖ ≤ 1) (w : DiskVec p N R) (i : Fin N) :
    diskVecEquiv (diskVecDivLinearCLM hR t₀ ht₀ w) i =
      tateDivLinearCLM hR t₀ ht₀ (diskVecEquiv w i) :=
  congrFun (diskVecEquiv.apply_symm_apply _) i

private def diskVecEvalCLM {N : ℕ} {R : PosReal} (hR : 1 < R.val) (t₀ : ℂ_[p]) (ht₀ : ‖t₀‖ ≤ 1) :
    DiskVec p N R →L[ℂ_[p]] WeightedC0 p (Fin N) (fun _ => (1 : PosReal)) :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        ⟨fun i => TateDisk.eval t₀ (ht₀.trans hR.le) (diskVecEquiv w i), by simp⟩
      map_add' := fun _ _ => WeightedC0.ext fun _ => by
        change TateDisk.eval t₀ (ht₀.trans hR.le) (diskVecEquiv (_ + _) _) = _
        simp [map_add]
      map_smul' := fun _ _ => WeightedC0.ext fun _ => by
        change TateDisk.eval t₀ (ht₀.trans hR.le) (diskVecEquiv (_ • _) _) = _
        simp [map_smul] }
    1 fun w => by
      rw [one_mul]
      refine (WeightedC0.norm_le_iff (norm_nonneg w)).mpr fun i => ?_
      change ‖TateDisk.eval t₀ (ht₀.trans hR.le) (diskVecEquiv w i)‖ * 1 ≤ ‖w‖
      rw [mul_one]
      exact (TateDisk.norm_eval_le t₀ (ht₀.trans hR.le) (diskVecEquiv w i)).trans
        (norm_diskVecEquiv_le w i)

private lemma diskVecEvalCLM_apply {N : ℕ} {R : PosReal} (hR : 1 < R.val) (t₀ : ℂ_[p])
    (ht₀ : ‖t₀‖ ≤ 1) (w : DiskVec p N R) (i : Fin N) :
    diskVecEvalCLM hR t₀ ht₀ w i = TateDisk.eval t₀ (ht₀.trans hR.le) (diskVecEquiv w i) := rfl

private def diskVecConstCLM {N : ℕ} {R : PosReal} :
    WeightedC0 p (Fin N) (fun _ => (1 : PosReal)) →L[ℂ_[p]] DiskVec p N R :=
  LinearMap.mkContinuous
    { toFun := fun v => diskVecEquiv.symm fun i => (v i) • (1 : TateDisk p R)
      map_add' := fun _ _ => by
        apply diskVecEquiv.injective; ext i; simp [add_smul]
      map_smul' := fun _ _ => by
        apply diskVecEquiv.injective; ext i; simp [smul_smul] }
    1 fun v => by
      rw [one_mul]
      refine norm_diskVecEquiv_symm_le _ (norm_nonneg v) fun i => ?_
      rw [norm_smul, norm_one, mul_one]
      have h1 := WeightedC0.term_le_norm v i
      change ‖v i‖ * (1 : ℝ) ≤ ‖v‖ at h1
      linarith

private lemma diskVecEquiv_diskVecConstCLM {N : ℕ} {R : PosReal}
    (v : WeightedC0 p (Fin N) (fun _ => (1 : PosReal))) (i : Fin N) :
    diskVecEquiv (diskVecConstCLM (R := R) v) i = (v i) • (1 : TateDisk p R) :=
  congrFun (diskVecEquiv.apply_symm_apply _) i

private lemma diskVec_split_id {N : ℕ} {R : PosReal} (hR : 1 < R.val) (t₀ : ℂ_[p])
    (ht₀ : ‖t₀‖ ≤ 1) :
    (diskVecMulLinearCLM (p := p) (N := N) (R := R) t₀).comp (diskVecDivLinearCLM hR t₀ ht₀) +
      diskVecConstCLM.comp (diskVecEvalCLM hR t₀ ht₀) = ContinuousLinearMap.id ℂ_[p] _ := by
  apply ContinuousLinearMap.ext; intro w
  apply diskVecEquiv.injective; funext i
  rw [add_apply, map_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, diskVecEquiv_diskVecMulLinearCLM,
    diskVecEquiv_diskVecDivLinearCLM, diskVecEquiv_diskVecConstCLM, diskVecEvalCLM_apply,
    tateDivLinearCLM_right_inv hR t₀ ht₀ (diskVecEquiv w i), ContinuousLinearMap.id_apply]

private lemma diskVec_div_comp_mul {N : ℕ} {R : PosReal} (hR : 1 < R.val) (t₀ : ℂ_[p])
    (ht₀ : ‖t₀‖ ≤ 1) :
    (diskVecDivLinearCLM (p := p) (N := N) (R := R) hR t₀ ht₀).comp
      (diskVecMulLinearCLM t₀) = ContinuousLinearMap.id ℂ_[p] _ := by
  apply ContinuousLinearMap.ext; intro w
  apply diskVecEquiv.injective; funext i
  rw [ContinuousLinearMap.comp_apply, diskVecEquiv_diskVecDivLinearCLM,
    diskVecEquiv_diskVecMulLinearCLM, tateDivLinearCLM_left_inv hR t₀ ht₀ (diskVecEquiv w i),
    ContinuousLinearMap.id_apply]

private lemma geom_sum_root_of_unity_ne {N : ℕ} {u : ℂ_[p]} (hu : u ^ N = 1) (h1 : u ≠ 1) :
    (∑ k : Fin N, u ^ k.val) = 0 := by
  have hmul : (u - 1) * ∑ k : Fin N, u ^ k.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul, hu, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1)

end TateDivision

/-! ### Part 2: Top-Cohomology Trace Difference and Character-Sum Evaluation -/

section TraceAndCharacterSum

lemma dworkPsiQ_relOp (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D) (t₀ : ℂ_[p])
    (i : Fin m) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkPsiQ p m s hD t₀ (relOp DworkSpace.p_mul_dworkC_lt s i f) =
      ((p ^ D : ℕ) : ℂ_[p]) • relOp DworkSpace.p_mul_dworkC_lt s i (dworkPsiQ p m s hD t₀ f) := by
  simp only [dworkPsiQ_apply, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [dworkAlphaQShift_relOp p m s hD r.isLt i f, smul_comm]

lemma dworkPhiQ_relOp (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {D : ℕ} (hD : 1 ≤ D)
    (i : Fin m) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkPhiQ p m s hD (relOp DworkSpace.p_mul_dworkC_lt s i f) =
      ((p ^ D : ℕ) : ℂ_[p]) • relOp DworkSpace.p_mul_dworkC_lt s i (dworkPhiQ p m s hD f) := by
  have hp : p.Prime := Fact.out
  exact dworkAlphaQShift_relOp p m s hD (Nat.sub_lt (Nat.pow_pos hp.pos) zero_lt_one) i f

/-- Top-cohomology trace difference on `DworkSpace`:
`Tr(koszulProj ∘ Ψ_{q, t₀}) - Tr(koszulProj ∘ Φ'_q) = Matrix.trace (A_q^s(t₀))`. -/
theorem nuclearTrace_koszulProj_dworkPsiQ_sub_dworkPhiQ (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {D : ℕ} (hD : 1 ≤ D) {t₀ : ℂ_[p]} (ht₀ : t₀ ^ (p ^ D) = t₀) (ht₀_norm : ‖t₀‖ ≤ 1) :
    nuclearTrace (dworkToWeightedOp
        ((koszulProj dworkB_le_p_mul_dworkC le_rfl s).comp (dworkPsiQ p m s hD t₀))) -
      nuclearTrace (dworkToWeightedOp
        ((koszulProj dworkB_le_p_mul_dworkC le_rfl s).comp (dworkPhiQ p m s hD))) =
      Matrix.trace ((dworkFrobMatrixQ p m s D).map
        (TateDisk.eval t₀ (ht₀_norm.trans (one_lt_dworkRadiusQ p m D).le))) := by
  have hp : p.Prime := Fact.out
  let hlo : dworkB p ≤ (p : ℝ) * dworkC p := dworkB_le_p_mul_dworkC
  let hhi : (p : ℝ) * dworkC p ≤ (p : ℝ) * dworkC p := le_rfl
  let R : PosReal := dworkRadius p (m + 1) ((p : ℝ) * dworkC p)
  have hR : 1 < R.val := one_lt_dworkRadius (Nat.succ_pos m)
    (mul_pos (Nat.cast_pos.mpr hp.pos) dworkC_pos)
  -- Coordinate extraction `E` and reconstruction `I` between `WeightedC0` and `DiskVec`
  let E : WeightedC0 p (Fin (m + 1) → ℕ) (dworkWeight p (m + 1) ((p : ℝ) * dworkC p)) →L[ℂ_[p]]
      DiskVec p (m + 1) R :=
    LinearMap.mkContinuous
      { toFun := fun w => diskVecEquiv.symm fun i => cyclicCoord hlo hhi s i ⟨w⟩
        map_add' := fun _ _ => WeightedC0.ext fun ik => by
          change (cyclicCoord hlo hhi s ik.1 (_ + _)).coeff ik.2 = _
          rw [map_add]; rfl
        map_smul' := fun c w => WeightedC0.ext fun ik => by
          change (cyclicCoord hlo hhi s ik.1 (c • _)).coeff ik.2 = _
          rw [map_smul]; rfl }
      (∑ i : Fin (m + 1), ‖cyclicCoord (m := m) hlo hhi s i‖) fun w =>
        norm_diskVecEquiv_symm_le _ (mul_nonneg
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)) fun i =>
          ((cyclicCoord hlo hhi s i).le_opNorm ⟨w⟩).trans (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _))
  let I : DiskVec p (m + 1) R →L[ℂ_[p]]
      WeightedC0 p (Fin (m + 1) → ℕ) (dworkWeight p (m + 1) ((p : ℝ) * dworkC p)) :=
    LinearMap.mkContinuous
      { toFun := fun w =>
          (∑ j : Fin (m + 1),
            DworkSpace.ofTateDisk (diskVecEquiv w j) * cyclicBasis hlo hhi s j).toWeighted
        map_add' := fun _ _ => by
          simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; rfl
        map_smul' := fun _ _ => by
          simp only [map_smul, Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum]; rfl }
      (∑ j : Fin (m + 1), ‖cyclicBasis (m := m) hlo hhi s j‖) fun w => by
        change ‖∑ j : Fin (m + 1),
            DworkSpace.ofTateDisk (diskVecEquiv w j) * cyclicBasis hlo hhi s j‖ ≤ _
        calc ‖∑ j : Fin (m + 1),
              DworkSpace.ofTateDisk (diskVecEquiv w j) * cyclicBasis hlo hhi s j‖
            ≤ ∑ j : Fin (m + 1),
              ‖DworkSpace.ofTateDisk (diskVecEquiv w j) * cyclicBasis hlo hhi s j‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j : Fin (m + 1), ‖w‖ * ‖cyclicBasis hlo hhi s j‖ :=
              Finset.sum_le_sum fun j _ => (norm_mul_le _ _).trans (by
                rw [DworkSpace.norm_ofTateDisk]
                exact mul_le_mul_of_nonneg_right (norm_diskVecEquiv_le w j) (norm_nonneg _))
          _ = (∑ j : Fin (m + 1), ‖cyclicBasis hlo hhi s j‖) * ‖w‖ := by
              rw [← Finset.mul_sum, mul_comm]
  have hE : ∀ w i, diskVecEquiv (E w) i = cyclicCoord hlo hhi s i ⟨w⟩ := fun w i =>
    congrFun (diskVecEquiv.apply_symm_apply _) i
  have hI : ∀ w, I w =
      (∑ j : Fin (m + 1),
        DworkSpace.ofTateDisk (diskVecEquiv w j) * cyclicBasis hlo hhi s j).toWeighted :=
    fun _ => rfl
  have hIE : I.comp E = dworkToWeightedOp (koszulProj hlo hhi s) := by
    apply ContinuousLinearMap.ext; intro w
    rw [ContinuousLinearMap.comp_apply, hI]
    simp_rw [hE]
    exact congrArg DworkSpace.toWeighted (koszulProj_eq_sum_cyclicBasis hlo hhi s ⟨w⟩).symm
  let L_t₀ : WeightedC0 p (Fin (m + 1) → ℕ) (dworkWeight p (m + 1) ((p : ℝ) * dworkC p)) →L[ℂ_[p]]
      WeightedC0 p (Fin (m + 1) → ℕ) (dworkWeight p (m + 1) ((p : ℝ) * dworkC p)) :=
    dworkToWeightedOp (DworkSpace.mulLeftCLM (DworkSpace.tElem - t₀ • 1))
  let M_t₀ : DiskVec p (m + 1) R →L[ℂ_[p]] DiskVec p (m + 1) R := diskVecMulLinearCLM t₀
  have hL : ∀ w, (⟨L_t₀ w⟩ : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) =
      (DworkSpace.tElem - t₀ • 1) * ⟨w⟩ := fun w =>
    DworkSpace.ext fun v => by
      rw [DworkSpace.coeff_mk, dworkToWeightedOp_apply, DworkSpace.mulLeftCLM_apply]
  have hofT : DworkSpace.ofTateDisk (TateDisk.T - t₀ • (1 : TateDisk p R)) =
      (DworkSpace.tElem - t₀ • 1 : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) := by
    rw [map_sub, map_smul, map_one, DworkSpace.ofTateDisk_T]
  have hEL : E.comp L_t₀ = M_t₀.comp E := by
    apply ContinuousLinearMap.ext; intro w
    apply diskVecEquiv.injective; funext i
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hE,
      diskVecEquiv_diskVecMulLinearCLM, hE, hL, ← hofT, cyclicCoord_mul_ofTateDisk]
  have hIM : I.comp M_t₀ = L_t₀.comp I := by
    apply ContinuousLinearMap.ext; intro w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hI]
    apply WeightedC0.ext; intro v
    rw [dworkToWeightedOp_apply, DworkSpace.mulLeftCLM_apply, hI]
    simp_rw [M_t₀, diskVecEquiv_diskVecMulLinearCLM]
    change (∑ j : Fin (m + 1),
        DworkSpace.ofTateDisk ((TateDisk.T - t₀ • 1) * diskVecEquiv w j) *
          cyclicBasis hlo hhi s j).coeff v =
      ((DworkSpace.tElem - t₀ • 1) * ∑ j : Fin (m + 1),
        DworkSpace.ofTateDisk (diskVecEquiv w j) * cyclicBasis hlo hhi s j).coeff v
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hofT, mul_assoc]
  let U : DiskVec p (m + 1) R →L[ℂ_[p]] DiskVec p (m + 1) R :=
    E.comp ((dworkToWeightedOp (dworkPsiQ p m s hD t₀)).comp I)
  let V : DiskVec p (m + 1) R →L[ℂ_[p]] DiskVec p (m + 1) R :=
    E.comp ((dworkToWeightedOp (dworkPhiQ p m s hD)).comp I)
  have hU_nuc : IsNuclear U :=
    ((isNuclear_dworkPsiQ p m s hD t₀).comp_right I).comp_left E
  have hV_nuc : IsNuclear V :=
    ((isNuclear_dworkPhiQ p m s hD).comp_right I).comp_left E
  have hUM : U.comp M_t₀ = M_t₀.comp V := by
    have htel : (dworkToWeightedOp (dworkPsiQ p m s hD t₀)).comp L_t₀ =
        L_t₀.comp (dworkToWeightedOp (dworkPhiQ p m s hD)) := by
      rw [← dworkToWeightedOp_comp, ← dworkToWeightedOp_comp, dworkPsiQ_comp_mul_sub p m s hD ht₀]
    calc U.comp M_t₀
        = E.comp ((dworkToWeightedOp (dworkPsiQ p m s hD t₀)).comp (I.comp M_t₀)) := rfl
      _ = E.comp (((dworkToWeightedOp (dworkPsiQ p m s hD t₀)).comp L_t₀).comp I) := by
          rw [hIM]; rfl
      _ = (E.comp L_t₀).comp ((dworkToWeightedOp (dworkPhiQ p m s hD)).comp I) := by
          rw [htel]; rfl
      _ = M_t₀.comp V := by rw [hEL]; rfl
  have hTrU : nuclearTrace U =
      nuclearTrace (dworkToWeightedOp
        ((koszulProj hlo hhi s).comp (dworkPsiQ p m s hD t₀))) := by
    dsimp only [U]
    rw [← nuclearTrace_comp_comm ((isNuclear_dworkPsiQ p m s hD t₀).comp_right I) E,
      ContinuousLinearMap.comp_assoc, hIE,
      nuclearTrace_comp_comm (isNuclear_dworkPsiQ p m s hD t₀) _, ← dworkToWeightedOp_comp]
  have hTrV : nuclearTrace V =
      nuclearTrace (dworkToWeightedOp
        ((koszulProj hlo hhi s).comp (dworkPhiQ p m s hD))) := by
    dsimp only [V]
    rw [← nuclearTrace_comp_comm ((isNuclear_dworkPhiQ p m s hD).comp_right I) E,
      ContinuousLinearMap.comp_assoc, hIE,
      nuclearTrace_comp_comm (isNuclear_dworkPhiQ p m s hD) _, ← dworkToWeightedOp_comp]
  rw [← hTrU, ← hTrV]
  let σ := diskVecDivLinearCLM (p := p) (N := m + 1) hR t₀ ht₀_norm
  let π := diskVecEvalCLM (p := p) (N := m + 1) hR t₀ ht₀_norm
  let ι := diskVecConstCLM (p := p) (N := m + 1) (R := R)
  have hU_split : U = (U.comp (M_t₀.comp σ)) + (U.comp (ι.comp π)) := by
    have h := congrArg (fun L => U.comp L) (diskVec_split_id (N := m + 1) hR t₀ ht₀_norm)
    simpa only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id] using h.symm
  have hTr_sub : nuclearTrace U - nuclearTrace V = nuclearTrace (π.comp (U.comp ι)) := by
    have h1 : nuclearTrace U = nuclearTrace (U.comp (M_t₀.comp σ)) +
        nuclearTrace (U.comp (ι.comp π)) := by
      conv_lhs => rw [hU_split]
      exact nuclearTrace_add (hU_nuc.comp_right _) (hU_nuc.comp_right _)
    have h2 : nuclearTrace (U.comp (M_t₀.comp σ)) = nuclearTrace V := by
      rw [← ContinuousLinearMap.comp_assoc, hUM, ContinuousLinearMap.comp_assoc,
        ← nuclearTrace_comp_comm (hV_nuc.comp_right σ) M_t₀, ContinuousLinearMap.comp_assoc,
        diskVec_div_comp_mul hR t₀ ht₀_norm, ContinuousLinearMap.comp_id]
    have h3 : nuclearTrace (U.comp (ι.comp π)) = nuclearTrace (π.comp (U.comp ι)) := by
      rw [← ContinuousLinearMap.comp_assoc, nuclearTrace_comp_comm (hU_nuc.comp_right ι) π]
    rw [h1, h2, h3]; ring
  rw [hTr_sub, nuclearTrace_def, tsum_fintype, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.map_apply, dworkFrobMatrixQ_eq_sum_cyclicCoord p m s hD i i,
    map_sum, map_mul, map_pow, TateDisk.eval_T, eval_tateFrobRes, ht₀]
  have hIι : I (ι (WeightedC0.single i 1)) = (cyclicBasis hlo hhi s i).toWeighted := by
    apply WeightedC0.ext; intro v
    change (∑ j : Fin (m + 1), DworkSpace.ofTateDisk
        ((WeightedC0.single i (1 : ℂ_[p]) j) • (1 : TateDisk p R)) *
        cyclicBasis hlo hhi s j).coeff v = (cyclicBasis hlo hhi s i).coeff v
    rw [Finset.sum_eq_single i]
    · rw [WeightedC0.single_apply_same, one_smul, map_one, one_mul]
    · intro j _ hji; rw [WeightedC0.single_apply_ne hji, zero_smul, map_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  change TateDisk.eval t₀ (ht₀_norm.trans hR.le)
      (diskVecEquiv (E (dworkToWeightedOp (dworkPsiQ p m s hD t₀)
        (I (ι (WeightedC0.single i 1))))) i) = _
  rw [hIι]
  change TateDisk.eval t₀ (ht₀_norm.trans hR.le)
      (cyclicCoord hlo hhi s i (dworkPsiQ p m s hD t₀ (cyclicBasis hlo hhi s i))) = _
  simp only [dworkPsiQ_apply, map_sum, map_smul, smul_eq_mul]

private lemma matrixEntry_dworkAlphaQShift_diag (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {D : ℕ} (hD : 1 ≤ D) (r : ℕ) (v : Fin (m + 1) → ℕ) :
    matrixEntry (dworkToWeightedOp (dworkAlphaQShift p m s hD r)) v v =
      (dworkThetaSeriesQ p (m + 1) s D).coeff (fun j => (p ^ D - 1) * v j + r) := by
  have hp : p.Prime := Fact.out
  have hq : 1 ≤ p ^ D := Nat.one_le_pow D p hp.pos
  change (dworkAlphaQShift p m s hD r (DworkSpace.monomial v 1)).coeff v = _
  rw [coeff_dworkAlphaQShift]
  have hres : DworkSpace.restrict (dworkCQ_le_p_mul_dworkC p D)
      (DworkSpace.monomial v (1 : ℂ_[p]) :
        DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) = DworkSpace.monomial v 1 := by
    ext w; simp [DworkSpace.coeff_monomial]
  rw [hres, DworkSpace.coeff_mul]
  set w : Fin (m + 1) → ℕ := fun j => p ^ D * v j + r
  set u₀ : Fin (m + 1) → ℕ := fun j => (p ^ D - 1) * v j + r
  have hu₀_le : u₀ ≤ w := fun j =>
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) r
  have hw_sub : w - u₀ = v := funext fun j => by
    change p ^ D * v j + r - ((p ^ D - 1) * v j + r) = v j
    have hmul : (p ^ D - 1) * v j + v j = p ^ D * v j := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
    omega
  rw [Finset.sum_eq_single u₀]
  · rw [hw_sub, DworkSpace.coeff_monomial_same, mul_one]
  · intro u hu hne
    have hne' : w - u ≠ v := fun heq => hne (funext fun j => by
      have hle : u j ≤ w j := (mem_multiIic.mp hu) j
      have h1 : w j - u j = v j := congr_fun heq j
      have h2 : w j - u₀ j = v j := congr_fun hw_sub j
      have hle0 : u₀ j ≤ w j := hu₀_le j
      omega)
    rw [DworkSpace.coeff_monomial_ne hne', mul_zero]
  · intro hnot; exact absurd (mem_multiIic.mpr hu₀_le) hnot

private lemma nuclearTrace_dworkPsiQ_sub_dworkPhiQ (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {D : ℕ} (hD : 1 ≤ D) {t₀ : ℂ_[p]} (ht₀_pow : t₀ ^ (p ^ D - 1) = 1) :
    nuclearTrace (dworkToWeightedOp (dworkPsiQ p m s hD t₀)) -
      nuclearTrace (dworkToWeightedOp (dworkPhiQ p m s hD)) =
      ∑' v : Fin (m + 1) → ℕ,
        ∑ r : Fin (p ^ D - 1),
          t₀ ^ r.val *
            (dworkThetaSeriesQ p (m + 1) s D).coeff (fun j => (p ^ D - 1) * v j + r.val) := by
  have hq : 2 ≤ p ^ D := two_le_prime_pow p hD
  rw [← nuclearTrace_sub (isNuclear_dworkPsiQ p m s hD t₀) (isNuclear_dworkPhiQ p m s hD),
    nuclearTrace_def]
  congr 1; funext v
  simp only [matrixEntry_def, sub_apply, WeightedC0.sub_apply,
    dworkPsiQ_def, dworkToWeightedOp_sum, FunLike.coe_sum, Finset.sum_apply,
    weightedC0_sum_apply, dworkToWeightedOp_smul, FunLike.coe_smul, Pi.smul_apply,
    WeightedC0.smul_apply]
  change (∑ r : Fin (p ^ D), t₀ ^ r.val *
      matrixEntry (dworkToWeightedOp (dworkAlphaQShift p m s hD r.val)) v v) -
    matrixEntry (dworkToWeightedOp (dworkPhiQ p m s hD)) v v = _
  simp_rw [matrixEntry_dworkAlphaQShift_diag p m s hD _ v]
  rw [Fin.sum_univ_eq_sum_range (fun r =>
      t₀ ^ r * (dworkThetaSeriesQ p (m + 1) s D).coeff (fun j => (p ^ D - 1) * v j + r)),
    Fin.sum_univ_eq_sum_range (fun r =>
      t₀ ^ r * (dworkThetaSeriesQ p (m + 1) s D).coeff (fun j => (p ^ D - 1) * v j + r))]
  rw [show Finset.range (p ^ D) = Finset.range ((p ^ D - 1) + 1) by congr 1; omega,
    Finset.sum_range_succ, ht₀_pow, one_mul, dworkPhiQ_def, matrixEntry_dworkAlphaQShift_diag]
  ring

/-- Every point on the Teichmüller torus fiber has norm `1 ≤ p ^ (dworkCQ p D)`. -/
lemma norm_fiber_le_dworkCQ (p m : ℕ) [Fact p.Prime] {D : ℕ} (hD : 1 ≤ D)
    {t₀ ζ : ℂ_[p]} (ht₀_pow : t₀ ^ (p ^ D - 1) = 1) (hζ : IsPrimitiveRoot ζ (p ^ D - 1))
    (c : Fin m → Fin (p ^ D - 1)) (j : Fin (m + 1)) :
    ‖Fin.snoc (α := fun _ => ℂ_[p]) (fun i : Fin m => ζ ^ (c i).val)
        (t₀ * (∏ i : Fin m, ζ ^ (c i).val)⁻¹) j‖ ≤ (p : ℝ) ^ (dworkCQ p D) := by
  have hp : p.Prime := Fact.out
  have hq : 2 ≤ p ^ D := two_le_prime_pow p hD
  have hN : 1 ≤ p ^ D - 1 := by omega
  have hζ_norm : ∀ k : ℕ, ‖ζ ^ k‖ = 1 := fun k => by
    have h1 : ‖ζ‖ = 1 := by
      have hpow : ‖ζ‖ ^ (p ^ D - 1) = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ (norm_nonneg _) hlt (by omega)).ne hpow
      · exact (one_lt_pow₀ hgt (by omega)).ne' hpow
    rw [norm_pow, h1, one_pow]
  have ht₀_norm : ‖t₀‖ = 1 := by
    have hpow : ‖t₀‖ ^ (p ^ D - 1) = 1 := by rw [← norm_pow, ht₀_pow, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (norm_nonneg _) hlt (by omega)).ne hpow
    · exact (one_lt_pow₀ hgt (by omega)).ne' hpow
  have hnorm_eq : ‖Fin.snoc (α := fun _ => ℂ_[p]) (fun i : Fin m => ζ ^ (c i).val)
      (t₀ * (∏ i : Fin m, ζ ^ (c i).val)⁻¹) j‖ = 1 := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last, norm_mul, norm_inv, ht₀_norm, one_mul, norm_prod,
        hζ_norm, Finset.prod_const_one, inv_one]
    · simp only [Fin.snoc_castSucc, hζ_norm]
  rw [hnorm_eq]
  exact Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) (dworkCQ_pos p D).le

/-- For `t₀` with `t₀^(p^D - 1) = 1` and any primitive `(p^D - 1)`-th root `ζ`, the sum of
`DworkSpace.eval x (Θ_s^{(D)})` over the torus fiber `x : Fin m → Fin (p^D - 1)` equals
`(p^D - 1)^m * (Tr(Ψ_{q, t₀}) - Tr(Φ'_q))`. -/
theorem sum_eval_dworkThetaSeriesQ_eq_trace_sub (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {D : ℕ} (hD : 1 ≤ D) {t₀ ζ : ℂ_[p]}
    (ht₀_pow : t₀ ^ (p ^ D - 1) = 1) (hζ : IsPrimitiveRoot ζ (p ^ D - 1)) :
    ∑ c : Fin m → Fin (p ^ D - 1),
        DworkSpace.eval
          (Fin.snoc (α := fun _ => ℂ_[p]) (fun i : Fin m => ζ ^ (c i).val)
            (t₀ * (∏ i : Fin m, ζ ^ (c i).val)⁻¹))
          (norm_fiber_le_dworkCQ p m hD ht₀_pow hζ c)
          (dworkThetaSeriesQ p (m + 1) s D) =
      (((p ^ D : ℕ) : ℂ_[p]) - 1) ^ m *
        (nuclearTrace (dworkToWeightedOp (dworkPsiQ p m s hD t₀)) -
          nuclearTrace (dworkToWeightedOp (dworkPhiQ p m s hD))) := by
  let N := p ^ D - 1
  let xFib : (Fin m → Fin N) → Fin (m + 1) → ℂ_[p] := fun c =>
    Fin.snoc (fun i : Fin m => ζ ^ (c i).val) (t₀ * (∏ i : Fin m, ζ ^ (c i).val)⁻¹)
  let hxFib := norm_fiber_le_dworkCQ p m hD ht₀_pow hζ
  have hq : 2 ≤ p ^ D := two_le_prime_pow p hD
  have hN : 1 ≤ N := by omega
  have hN_cast : (N : ℂ_[p]) = ((p ^ D : ℕ) : ℂ_[p]) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p ^ D), Nat.cast_one]
  set Θ := dworkThetaSeriesQ p (m + 1) s D
  have hsum_eval : ∑ c : Fin m → Fin N, DworkSpace.eval (xFib c) (hxFib c) Θ =
      ∑' w : Fin (m + 1) → ℕ, Θ.coeff w *
        ∑ c : Fin m → Fin N, ∏ j : Fin (m + 1), (xFib c j) ^ (w j) := by
    have h1 : ∀ c : Fin m → Fin N, DworkSpace.eval (xFib c) (hxFib c) Θ =
        ∑' w : Fin (m + 1) → ℕ, Θ.coeff w * ∏ j : Fin (m + 1), (xFib c j) ^ (w j) :=
      fun _ => rfl
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum (fun c _ => DworkSpace.summable_eval (xFib c) (hxFib c) Θ)]
    congr 1; funext w
    rw [Finset.mul_sum]
  rw [hsum_eval, nuclearTrace_dworkPsiQ_sub_dworkPhiQ p m s hD ht₀_pow, ← hN_cast]
  have hinner : ∀ w : Fin (m + 1) → ℕ,
      (∑ c : Fin m → Fin N, ∏ j : Fin (m + 1), (xFib c j) ^ (w j)) =
      if ∀ i : Fin m, w i.castSucc % N = w (Fin.last m) % N then
        (N : ℂ_[p]) ^ m * t₀ ^ (w (Fin.last m) % N)
      else 0 := by
    intro w
    have hprod : ∀ c : Fin m → Fin N,
        (∏ j : Fin (m + 1), (xFib c j) ^ (w j)) =
        t₀ ^ (w (Fin.last m)) *
          ∏ i : Fin m, (ζ ^ (w i.castSucc) * (ζ ^ (w (Fin.last m)))⁻¹) ^ (c i).val := by
      intro c
      rw [Fin.prod_univ_castSucc]
      simp only [xFib, Fin.snoc_castSucc, Fin.snoc_last, mul_pow, inv_pow, ← Finset.prod_pow]
      rw [mul_comm _ (t₀ ^ _ * _), mul_assoc, ← Finset.prod_inv_distrib,
        mul_comm (∏ x : Fin m, ((ζ ^ (c x).val) ^ w (Fin.last m))⁻¹), ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm (c i).val (w i.castSucc), mul_comm (c i).val (w (Fin.last m))]
    simp_rw [hprod, ← Finset.mul_sum]
    have hfactor : (∑ c : Fin m → Fin N,
        ∏ i : Fin m, (ζ ^ (w i.castSucc) * (ζ ^ (w (Fin.last m)))⁻¹) ^ (c i).val) =
        ∏ i : Fin m, ∑ k : Fin N,
          (ζ ^ (w i.castSucc) * (ζ ^ (w (Fin.last m)))⁻¹) ^ k.val := by
      simpa using (Fintype.prod_sum (fun (i : Fin m) (k : Fin N) =>
        (ζ ^ (w i.castSucc) * (ζ ^ (w (Fin.last m)))⁻¹) ^ k.val)).symm
    rw [hfactor]
    have hpow_one : ∀ i : Fin m, (ζ ^ (w i.castSucc) * (ζ ^ (w (Fin.last m)))⁻¹) ^ N = 1 :=
      fun i => by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ N, mul_comm _ N, pow_mul, pow_mul,
          hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    have heq_iff : ∀ i : Fin m,
        ζ ^ (w i.castSucc) * (ζ ^ (w (Fin.last m)))⁻¹ = 1 ↔
          w i.castSucc % N = w (Fin.last m) % N := fun i => by
      have hne : ζ ^ (w (Fin.last m)) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
      rw [mul_inv_eq_one₀ hne]
      have hmod : ∀ a : ℕ, ζ ^ a = ζ ^ (a % N) := fun a => by
        conv_lhs => rw [← Nat.div_add_mod a N]
        rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      rw [hmod (w i.castSucc), hmod (w (Fin.last m))]
      constructor
      · intro h
        exact hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))) h
      · intro h; rw [h]
    have hgeom : ∀ i : Fin m,
        (∑ k : Fin N, (ζ ^ (w i.castSucc) * (ζ ^ (w (Fin.last m)))⁻¹) ^ k.val) =
        if w i.castSucc % N = w (Fin.last m) % N then (N : ℂ_[p]) else 0 := fun i => by
      by_cases hmod : w i.castSucc % N = w (Fin.last m) % N
      · simp only [hmod, ↓reduceIte, (heq_iff i).mpr hmod, one_pow, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      · simp only [hmod, ↓reduceIte]
        exact geom_sum_root_of_unity_ne (hpow_one i) (fun h1 => hmod ((heq_iff i).mp h1))
    simp_rw [hgeom]
    by_cases hall : ∀ i : Fin m, w i.castSucc % N = w (Fin.last m) % N
    · simp only [hall, implies_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have ht₀_mod : t₀ ^ (w (Fin.last m)) = t₀ ^ (w (Fin.last m) % N) := by
        conv_lhs => rw [← Nat.div_add_mod (w (Fin.last m)) N]
        rw [pow_add, pow_mul, ht₀_pow, one_pow, one_mul]
      rw [ht₀_mod, mul_comm]
    · simp only [hall, ↓reduceIte]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
  simp_rw [hinner]
  let emb : (Fin (m + 1) → ℕ) × Fin N → (Fin (m + 1) → ℕ) :=
    fun vr j => N * vr.1 j + vr.2.val
  have hemb_inj : Function.Injective emb := by
    intro ⟨v₁, r₁⟩ ⟨v₂, r₂⟩ h
    have hlast := congr_fun h (Fin.last m)
    have hr : r₁ = r₂ := Fin.ext (by
      have h1 := congr_arg (· % N) hlast
      dsimp [emb] at h1
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt,
        Nat.mod_eq_of_lt r₂.isLt] at h1
      exact h1)
    subst hr
    refine Prod.ext (funext fun j => ?_) rfl
    have hj : N * v₁ j + r₁.val = N * v₂ j + r₁.val := congr_fun h j
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < N) (Nat.add_right_cancel hj)
  have hsupport : ∀ w : Fin (m + 1) → ℕ,
      w ∉ Set.range emb →
        Θ.coeff w * (if ∀ i : Fin m, w i.castSucc % N = w (Fin.last m) % N then
          (N : ℂ_[p]) ^ m * t₀ ^ (w (Fin.last m) % N) else 0) = 0 := by
    intro w hw
    by_cases hall : ∀ i : Fin m, w i.castSucc % N = w (Fin.last m) % N
    · exfalso; apply hw
      refine ⟨(fun j => w j / N, ⟨w (Fin.last m) % N, Nat.mod_lt _ (by omega)⟩), funext fun j => ?_⟩
      dsimp [emb]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact Nat.div_add_mod (w (Fin.last m)) N
      · rw [← hall i]; exact Nat.div_add_mod (w i.castSucc) N
    · simp [hall]
  have hemb_val : ∀ vr : (Fin (m + 1) → ℕ) × Fin N,
      Θ.coeff (emb vr) * (if ∀ i : Fin m, (emb vr) i.castSucc % N = (emb vr) (Fin.last m) % N then
          (N : ℂ_[p]) ^ m * t₀ ^ ((emb vr) (Fin.last m) % N) else 0) =
        (N : ℂ_[p]) ^ m * (t₀ ^ vr.2.val * Θ.coeff (emb vr)) := fun vr => by
    have hmod : ∀ j : Fin (m + 1), (emb vr) j % N = vr.2.val := fun j => by
      change (N * vr.1 j + vr.2.val) % N = vr.2.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt vr.2.isLt]
    simp only [hmod, implies_true, ↓reduceIte]
    ring
  have htsum_eq : (∑' w : Fin (m + 1) → ℕ, Θ.coeff w *
        (if ∀ i : Fin m, w i.castSucc % N = w (Fin.last m) % N then
          (N : ℂ_[p]) ^ m * t₀ ^ (w (Fin.last m) % N) else 0)) =
      ∑' vr : (Fin (m + 1) → ℕ) × Fin N,
        (N : ℂ_[p]) ^ m * (t₀ ^ vr.2.val * Θ.coeff (emb vr)) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun x => emb x.val)
      (fun _ _ h => Subtype.ext (hemb_inj h)) ?_ (fun ⟨vr, _⟩ => hemb_val vr)
    intro w hw
    have hmem : w ∈ Set.range emb := by
      by_contra hnot
      exact hw (hsupport w hnot)
    obtain ⟨vr, rfl⟩ := hmem
    refine ⟨⟨vr, ?_⟩, rfl⟩
    rw [Function.mem_support, ← hemb_val vr]
    exact hw
  have hsum_vr : Summable (fun vr : (Fin (m + 1) → ℕ) × Fin N =>
      (N : ℂ_[p]) ^ m * (t₀ ^ vr.2.val * Θ.coeff (emb vr))) := by
    have hsum_all : Summable (fun w : Fin (m + 1) → ℕ =>
        Θ.coeff w * (if ∀ i : Fin m, w i.castSucc % N = w (Fin.last m) % N then
          (N : ℂ_[p]) ^ m * t₀ ^ (w (Fin.last m) % N) else 0)) := by
      have h1 := DworkSpace.summable_eval (xFib (fun _ => ⟨0, hN⟩)) (hxFib (fun _ => ⟨0, hN⟩)) Θ
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
        tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
      have ht₀_norm : ‖t₀‖ ≤ 1 := by
        by_contra hgt; push Not at hgt
        have h1' : ‖t₀‖ ^ N = 1 := by rw [← norm_pow, ht₀_pow, norm_one]
        exact (one_lt_pow₀ hgt (by omega)).ne' h1'
      have hnorm_x : ∀ j, ‖xFib (fun _ => ⟨0, hN⟩) j‖ = 1 := fun j => by
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [xFib, Fin.snoc_last, pow_zero, Finset.prod_const_one, inv_one, mul_one]
          by_contra hne
          have h1' : ‖t₀‖ ^ N = 1 := by rw [← norm_pow, ht₀_pow, norm_one]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (pow_lt_one₀ (norm_nonneg _) hlt (by omega)).ne h1'
          · exact (one_lt_pow₀ hgt (by omega)).ne' h1'
        · simp [xFib]
      have hbound : ∀ w : Fin (m + 1) → ℕ,
          ‖Θ.coeff w * (if ∀ i : Fin m, w i.castSucc % N = w (Fin.last m) % N then
            (N : ℂ_[p]) ^ m * t₀ ^ (w (Fin.last m) % N) else 0)‖ ≤
          ‖Θ.coeff w * ∏ j : Fin (m + 1), (xFib (fun _ => ⟨0, hN⟩) j) ^ (w j)‖ := fun w => by
        rw [norm_mul, norm_mul, norm_prod]
        simp_rw [norm_pow, hnorm_x, one_pow, Finset.prod_const_one, mul_one]
        split_ifs
        · rw [norm_mul, norm_pow, norm_pow]
          have hN_le : ‖(N : ℂ_[p])‖ ≤ 1 := norm_natCast_padicComplex_le_one p N
          calc ‖Θ.coeff w‖ * (‖(N : ℂ_[p])‖ ^ m * ‖t₀‖ ^ (w (Fin.last m) % N))
              ≤ ‖Θ.coeff w‖ * (1 * 1) := mul_le_mul_of_nonneg_left
                (mul_le_mul (pow_le_one₀ (norm_nonneg _) hN_le)
                  (pow_le_one₀ (norm_nonneg _) ht₀_norm) (pow_nonneg (norm_nonneg _) _) zero_le_one)
                (norm_nonneg _)
            _ = ‖Θ.coeff w‖ := by ring
        · rw [norm_zero, mul_zero]; exact norm_nonneg _
      exact squeeze_zero (fun _ => norm_nonneg _) hbound h1
    exact (hsum_all.comp_injective hemb_inj).congr hemb_val
  rw [htsum_eq, Summable.tsum_prod' hsum_vr (fun v => hasSum_fintype _ |>.summable)]
  simp_rw [tsum_fintype, ← Finset.mul_sum, tsum_mul_left]
  rfl

private lemma dworkFrobMatrixQ_eval_congr (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {D₁ D₂ : ℕ} (hD : D₁ = D₂) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    (dworkFrobMatrixQ p m s D₁).map
        (TateDisk.eval z (hz.trans (one_lt_dworkRadiusQ p m D₁).le)) =
      (dworkFrobMatrixQ p m s D₂).map
        (TateDisk.eval z (hz.trans (one_lt_dworkRadiusQ p m D₂).le)) := by
  subst hD; rfl

/-- Evaluating `dworkFrobMatrixQ p m s (d * r)` at any `z : ℂ_[p]` with `‖z‖ ≤ 1` agrees with
the `r`-fold Frobenius iterate `frobMatIter` of `dworkFrobMatrixQ p m s d`. -/
lemma frobMatIter_dworkFrobMatrixQ_eq (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d)
    (r : ℕ) (hr : 1 ≤ r) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter (one_lt_dworkRadiusQ p m d) (p ^ d) (dworkFrobMatrixQ p m s d) r z hz =
      (dworkFrobMatrixQ p m s (d * r)).map
        (TateDisk.eval z (hz.trans (one_lt_dworkRadiusQ p m (d * r)).le)) := by
  have hp : p.Prime := Fact.out
  induction r, hr using Nat.le_induction generalizing z with
  | base =>
    rw [frobMatIter_succ, frobMatIter_zero, Matrix.mul_one,
      dworkFrobMatrixQ_eval_congr p m s (mul_one d) z hz]
    ext i j
    simp only [Matrix.map_apply, pow_zero, pow_one]
  | succ k hk ih =>
    rw [frobMatIter_succ_right, ih (z ^ (p ^ d)) (by
      rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg z) hz _).trans_eq (one_pow _))]
    have hmul : d * (k + 1) = d * k + d := by ring
    rw [dworkFrobMatrixQ_eval_congr p m s hmul z hz,
      dworkFrobMatrixQ_add p m s (Nat.mul_pos hd hk) hd]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eval_tateFrobRes]; rfl

end TraceAndCharacterSum

/-! ### Part 3: Main Trace Formula and Tensor-Product Moment Bridge -/

section MainTraceFormula

variable {p : ℕ} [Fact p.Prime]

lemma dworkThetaSigned_one_pow_p (s : ℤˣ) : (dworkThetaSigned p s 1) ^ p = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact dworkTheta_one_pow_p
  · rw [dworkThetaSigned_neg_one]; exact dworkThetaInv_one_pow_p

/-- **Dwork Trace Formula on Teichmüller Fibers**: for `1 ≤ m`, `s ∈ {±1}`, `1 ≤ d`, `1 ≤ r`,
and `a : (FqSubfield p d r)ˣ`, the trace of `dworkFrobMatrixQ p m s (d * r)` evaluated at
`teichLift p a` equals `(-1)^m * Kl_{m+1}^{(θ^s(1))}(a)`. -/
theorem trace_dworkFrobMatrixQ_eval_teichLift
    {m d r : ℕ} (hm : 1 ≤ m) (s : ℤˣ) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (a : (FqSubfield p d r)ˣ) :
    Matrix.trace ((dworkFrobMatrixQ p m s (d * r)).map
      (TateDisk.eval (teichLift p (a : FqSubfield p d r).val)
        ((norm_teichLift_le_one _).trans (one_lt_dworkRadiusQ p m (d * r)).le))) =
      (-1 : ℂ_[p]) ^ m *
        AddChar.hyperKloostermanSum
          (canonicalAddChar p d r (dworkThetaSigned p s 1) (dworkThetaSigned_one_pow_p s))
          (m + 1) a := by
  have hp : p.Prime := Fact.out
  set D := d * r
  have hD : 1 ≤ D := Nat.mul_pos hd hr
  set N := p ^ D - 1
  have hN : 1 ≤ N := by have := two_le_prime_pow p hD; omega
  set t₀ := teichLift p (a : FqSubfield p d r).val
  have ha_pow : (a : FqSubfield p d r).val ^ (p ^ D) = (a : FqSubfield p d r).val :=
    (mem_fqSubfield_of_pos hd hr).mp (a : FqSubfield p d r).property
  have ht₀_q : t₀ ^ (p ^ D) = t₀ := teichLift_pow_eq_self hD ha_pow
  have ha_ne : (a : FqSubfield p d r).val ≠ 0 := fun h0 => a.ne_zero (Subtype.ext h0)
  have ht₀_ne : t₀ ≠ 0 := fun h0 => ha_ne (teichLift_eq_zero_iff.mp h0)
  have ht₀_pow : t₀ ^ N = 1 := mul_right_cancel₀ ht₀_ne (by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), ht₀_q, one_mul])
  have ht₀_norm : ‖t₀‖ ≤ 1 := norm_teichLift_le_one _
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padicComplex (p := p) hN
  obtain ⟨eU, heU⟩ := exists_teichLift_units_equiv hd hr hζ
  have hK1 := koszul_homotopy_trace_eq hm s ((p ^ D : ℕ) : ℂ_[p]) (dworkPsiQ p m s hD t₀)
    (isNuclear_dworkPsiQ p m s hD t₀) (dworkPsiQ_relOp p m s hD t₀)
  have hK2 := koszul_homotopy_trace_eq hm s ((p ^ D : ℕ) : ℂ_[p]) (dworkPhiQ p m s hD)
    (isNuclear_dworkPhiQ p m s hD) (dworkPhiQ_relOp p m s hD)
  have htop := nuclearTrace_koszulProj_dworkPsiQ_sub_dworkPhiQ p m s hD ht₀_q ht₀_norm
  have hchar := sum_eval_dworkThetaSeriesQ_eq_trace_sub p m s hD ht₀_pow hζ
  have hsign : (-1 : ℂ_[p]) ^ m * (-1 : ℂ_[p]) ^ m = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have htr_eq : Matrix.trace ((dworkFrobMatrixQ p m s D).map
        (TateDisk.eval t₀ (ht₀_norm.trans (one_lt_dworkRadiusQ p m D).le))) =
      (-1 : ℂ_[p]) ^ m * ∑ c : Fin m → Fin N,
        DworkSpace.eval
          (Fin.snoc (α := fun _ => ℂ_[p]) (fun i : Fin m => ζ ^ (c i).val)
            (t₀ * (∏ i : Fin m, ζ ^ (c i).val)⁻¹))
          (norm_fiber_le_dworkCQ p m hD ht₀_pow hζ c)
          (dworkThetaSeriesQ p (m + 1) s D) := by
    rw [hchar]
    have hdiff : (((p ^ D : ℕ) : ℂ_[p]) - 1) ^ m *
        (nuclearTrace (dworkToWeightedOp (dworkPsiQ p m s hD t₀)) -
          nuclearTrace (dworkToWeightedOp (dworkPhiQ p m s hD))) =
        (-1 : ℂ_[p]) ^ m *
          (nuclearTrace (dworkToWeightedOp
            ((koszulProj dworkB_le_p_mul_dworkC le_rfl s).comp (dworkPsiQ p m s hD t₀))) -
          nuclearTrace (dworkToWeightedOp
            ((koszulProj dworkB_le_p_mul_dworkC le_rfl s).comp (dworkPhiQ p m s hD)))) := by
      rw [mul_sub, hK1, hK2, ← mul_sub]
    rw [hdiff, htop, ← mul_assoc, hsign, one_mul]
  rw [htr_eq]
  congr 1
  classical
  rw [AddChar.hyperKloostermanSum_def]
  let fibToHyp : (Fin m → Fin N) → (Fin (m + 1) → (FqSubfield p d r)ˣ) := fun c =>
    Fin.snoc (fun i : Fin m => eU.symm (c i)) (a * (∏ i : Fin m, eU.symm (c i))⁻¹)
  refine Finset.sum_nbij' fibToHyp (fun u i => eU (u i.castSucc))
    (fun c _ => by
      rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc]
      simp [fibToHyp])
    (fun _ _ => Finset.mem_univ _)
    (fun c _ => funext fun i => by simp [fibToHyp])
    (fun u hu => by
      have hprod : ∏ j : Fin (m + 1), u j = a := Units.mem_hyperbolaFinset.mp hu
      rw [Fin.prod_univ_castSucc] at hprod
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [fibToHyp, Fin.snoc_last, Equiv.symm_apply_apply]
        congr 2
        rw [← hprod, mul_right_comm, mul_inv_cancel, one_mul]
      · simp only [fibToHyp, Fin.snoc_castSucc, Equiv.symm_apply_apply])
    (fun c _ => ?_)
  rw [eval_dworkThetaSeriesQ, Finset.prod_comm]
  have hteich_snoc : ∀ j : Fin (m + 1),
      Fin.snoc (α := fun _ => ℂ_[p]) (fun i : Fin m => ζ ^ (c i).val)
        (t₀ * (∏ i : Fin m, ζ ^ (c i).val)⁻¹) j =
      teichLift p (fibToHyp c j : FqSubfield p d r).val := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [fibToHyp, Fin.snoc_last, Units.val_mul, Subfield.coe_mul, teichLift_mul]
      have hinv : teichLift p (((∏ i : Fin m, eU.symm (c i))⁻¹ : (FqSubfield p d r)ˣ) :
          FqSubfield p d r).val = (∏ i : Fin m, ζ ^ (c i).val)⁻¹ := by
        have hmul1 : (((∏ i : Fin m, eU.symm (c i)) : (FqSubfield p d r)ˣ) :
              FqSubfield p d r).val *
            (((∏ i : Fin m, eU.symm (c i))⁻¹ : (FqSubfield p d r)ˣ) :
              FqSubfield p d r).val = 1 := by
          rw [← Subfield.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            OneMemClass.coe_one]
        have htl := congr_arg (teichLift p) hmul1
        rw [teichLift_mul, teichLift_one] at htl
        have hprod_t : teichLift p (((∏ i : Fin m, eU.symm (c i)) : (FqSubfield p d r)ˣ) :
            FqSubfield p d r).val = ∏ i : Fin m, ζ ^ (c i).val := by
          have hval : (((∏ i : Fin m, eU.symm (c i)) : (FqSubfield p d r)ˣ) :
              FqSubfield p d r).val = ∏ i : Fin m, (eU.symm (c i) : FqSubfield p d r).val :=
            map_prod ((FqSubfield p d r).subtype.toMonoidHom.comp (Units.coeHom _)) _ _
          rw [hval, teichLift_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [heU, Equiv.apply_symm_apply]
        rw [hprod_t] at htl
        exact eq_inv_of_mul_eq_one_right htl
      change t₀ * (∏ i : Fin m, ζ ^ (c i).val)⁻¹ =
        t₀ * teichLift p (((∏ i : Fin m, eU.symm (c i))⁻¹ : (FqSubfield p d r)ˣ) :
          FqSubfield p d r).val
      rw [hinv]
    · simp only [fibToHyp, Fin.snoc_castSucc, heU, Equiv.apply_symm_apply]
  have hprod_char : ∀ j : Fin (m + 1),
      (∏ k ∈ Finset.range D,
        dworkThetaSigned p s ((teichLift p (fibToHyp c j : FqSubfield p d r).val) ^ (p ^ k))) =
      canonicalAddChar p d r (dworkThetaSigned p s 1) (dworkThetaSigned_one_pow_p s)
        (fibToHyp c j : FqSubfield p d r) := fun j => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact prod_dworkTheta_teichLift_eq_canonicalAddChar hd hr (fibToHyp c j : FqSubfield p d r)
    · simpa only [dworkThetaSigned_neg_one] using
        prod_dworkThetaInv_teichLift_eq_canonicalAddChar hd hr (fibToHyp c j : FqSubfield p d r)
  simp_rw [hteich_snoc, hprod_char]
  exact Finset.induction_on (Finset.univ : Finset (Fin (m + 1))) (by simp)
    (fun j S hj ih => by
      rw [Finset.prod_insert hj, Finset.sum_insert hj, AddChar.map_add_eq_mul, ih])

/-- Frobenius matrix powers at `a₀ : (FqSubfield p d 1)ˣ` compute hyper-Kloosterman sums over all
degree-`r` extensions `FqSubfield p d r` (`r ≥ 1`). -/
theorem trace_dworkFrobMatrixQ_eval_teichLift_pow
    {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (a₀ : (FqSubfield p d 1)ˣ) :
    let M₀ := (dworkFrobMatrixQ p m 1 d).map
      (TateDisk.eval (teichLift p (a₀ : FqSubfield p d 1).val)
        ((norm_teichLift_le_one _).trans (one_lt_dworkRadiusQ p m d).le))
    ∀ r : ℕ, 1 ≤ r →
      Matrix.trace (M₀ ^ r) =
        (-1 : ℂ_[p]) ^ m *
          AddChar.hyperKloostermanSum
            (canonicalAddChar p d r (dworkTheta p 1) (dworkTheta_one_pow_p (p := p)))
            (m + 1) (Units.map (fqSubfieldIncl p d r).toMonoidHom a₀) := by
  intro M₀ r hr
  have ht₀ : (teichLift p (a₀ : FqSubfield p d 1).val) ^ (p ^ d) =
      teichLift p (a₀ : FqSubfield p d 1).val := by
    have h1 : d * 1 = d := mul_one d
    have ha := (mem_fqSubfield_of_pos hd le_rfl).mp (a₀ : FqSubfield p d 1).property
    rw [h1] at ha
    exact teichLift_pow_eq_self hd ha
  have heval := dworkFrobMatrixQIter_eval_teichmuller p m 1 hd r ht₀ (norm_teichLift_le_one _)
  have hval : ((Units.map (fqSubfieldIncl p d r).toMonoidHom a₀ : (FqSubfield p d r)ˣ) :
      FqSubfield p d r).val = (a₀ : FqSubfield p d 1).val := rfl
  have htr := trace_dworkFrobMatrixQ_eval_teichLift hm 1 hd hr
    (Units.map (fqSubfieldIncl p d r).toMonoidHom a₀)
  rw [hval] at htr
  have htr' : Matrix.trace ((dworkFrobMatrixQIter p m 1 d r).map
      (TateDisk.eval (teichLift p (a₀ : FqSubfield p d 1).val)
        ((norm_teichLift_le_one _).trans (one_lt_dworkRadiusQ p m (d * r)).le))) =
      (-1 : ℂ_[p]) ^ m *
        AddChar.hyperKloostermanSum
          (canonicalAddChar p d r (dworkThetaSigned p 1 1) (dworkThetaSigned_one_pow_p 1))
          (m + 1) (Units.map (fqSubfieldIncl p d r).toMonoidHom a₀) := htr
  rw [heval] at htr'
  simpa only [dworkThetaSigned_one] using htr'

private lemma frobMatIter_tensorMatrixProd_reindex {N n M q : ℕ} {R : PosReal} (hR : 1 < R.val)
    (eIdx : (Fin M → Fin n) ≃ Fin N)
    (A : Fin M → Matrix (Fin n) (Fin n) (TateDisk p R)) (r : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hR q ((tensorMatrixProd A).reindex eIdx eIdx) r z hz =
      (tensorMatrixProd (fun i => frobMatIter hR q (A i) r z hz)).reindex eIdx eIdx := by
  induction r with
  | zero =>
    simp only [frobMatIter_zero, tensorMatrixProd_one]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  | succ r ih =>
    rw [frobMatIter_succ, ih]
    simp_rw [frobMatIter_succ]
    have hreidx_mul : ∀ X Y : Matrix (Fin M → Fin n) (Fin M → Fin n) ℂ_[p],
        (X * Y).reindex eIdx eIdx = X.reindex eIdx eIdx * Y.reindex eIdx eIdx := fun X Y => by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp eIdx.symm (fun k => X (eIdx.symm i) k * Y k (eIdx.symm j))).symm
    rw [← tensorMatrixProd_mul, hreidx_mul]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      tensorMatrixProd_apply, map_prod]

/-- **Tensor-Product Moment Trace Bridge**: for `1 ≤ m`, `1 ≤ d`, `1 ≤ k`, `r ≥ 1`, and any
primitive `((p^d)^r - 1)`-th root of unity `ζ : ℂ_[p]`, the sum over `t : Fin ((p^d)^r - 1)` of
`Matrix.trace (frobMatIter ... M_tot r (ζ^t))` equals
`(hyperKloostermanMoment p d (m + 1) k r : ℂ_[p])`. -/
theorem sum_trace_frobMatIter_tensor_eq_moment
    {m d k N : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (eIdx : (Fin (2 * k) → Fin (m + 1)) ≃ Fin N)
    (r : ℕ) (hr : 1 ≤ r)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ ((p ^ d) ^ r - 1)) :
    let sSign : Fin (2 * k) → ℤˣ := fun i => if i.val < k then 1 else -1
    let M_tot := (tensorMatrixProd (fun i : Fin (2 * k) =>
      dworkFrobMatrixQ p m (sSign i) d)).reindex eIdx eIdx
    ∑ t : Fin ((p ^ d) ^ r - 1),
      Matrix.trace (frobMatIter (one_lt_dworkRadiusQ p m d) (p ^ d) M_tot r (ζ ^ t.val)
        (norm_pow_le_one_of_isPrimitiveRoot (one_le_pow_sub_one
          (two_le_prime_pow p hd) hr) hζ t.val)) =
      (hyperKloostermanMoment p d (m + 1) k r : ℂ_[p]) := by
  intro sSign M_tot
  have _ := hk
  have hpow_eq : (p ^ d) ^ r = p ^ (d * r) := (pow_mul p d r).symm
  have hζ' : IsPrimitiveRoot ζ (p ^ (d * r) - 1) := by rwa [← hpow_eq]
  obtain ⟨eU, heU⟩ := exists_teichLift_units_equiv hd hr hζ'
  let eFin : (FqSubfield p d r)ˣ ≃ Fin ((p ^ d) ^ r - 1) :=
    eU.trans (finCongr (by rw [hpow_eq]))
  have heFin : ∀ a : (FqSubfield p d r)ˣ,
      ζ ^ (eFin a).val = teichLift p (a : FqSubfield p d r).val := fun a => by
    simp only [eFin, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    exact (heU a).symm
  rw [← Equiv.sum_comp eFin]
  rw [← sum_hyperKloostermanSum_pow_eq_moment (p := p) (d := d) (n := m + 1) (k := k) (m := r)
    (F := ℂ_[p]) (ω := dworkTheta p 1) dworkTheta_one_pow_p dworkTheta_one_ne_one hr]
  refine Finset.sum_congr rfl fun a _ => ?_
  have htr_reidx : ∀ X : Matrix (Fin (2 * k) → Fin (m + 1)) (Fin (2 * k) → Fin (m + 1)) ℂ_[p],
      Matrix.trace (X.reindex eIdx eIdx) = Matrix.trace X := fun X => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp eIdx.symm (fun u => X u u)
  rw [frobMatIter_tensorMatrixProd_reindex, htr_reidx, trace_tensorMatrixProd]
  have hfac : ∀ i : Fin (2 * k),
      Matrix.trace (frobMatIter (one_lt_dworkRadiusQ p m d) (p ^ d)
        (dworkFrobMatrixQ p m (sSign i) d) r (ζ ^ (eFin a).val)
        (norm_pow_le_one_of_isPrimitiveRoot (one_le_pow_sub_one
          (two_le_prime_pow p hd) hr) hζ (eFin a).val)) =
      (-1 : ℂ_[p]) ^ m *
        AddChar.hyperKloostermanSum
          (canonicalAddChar p d r (dworkThetaSigned p (sSign i) 1)
            (dworkThetaSigned_one_pow_p (sSign i)))
          (m + 1) a := fun i => by
    rw [frobMatIter_dworkFrobMatrixQ_eq p m (sSign i) hd r hr]
    simp_rw [heFin a]
    exact trace_dworkFrobMatrixQ_eval_teichLift hm (sSign i) hd hr a
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsign : ((-1 : ℂ_[p]) ^ m) ^ (2 * k) = 1 := by
    rw [← pow_mul, show m * (2 * k) = 2 * (m * k) by ring, pow_mul,
      show (-1 : ℂ_[p]) ^ 2 = 1 by ring, one_pow]
  rw [hsign, one_mul]
  let S₁ : Finset (Fin (2 * k)) := Finset.univ.filter (fun i : Fin (2 * k) => i.val < k)
  let S₂ : Finset (Fin (2 * k)) := Finset.univ.filter (fun i : Fin (2 * k) => ¬ i.val < k)
  have hsplit : (Finset.univ : Finset (Fin (2 * k))) = S₁ ∪ S₂ := by
    ext i; simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    exact em (i.val < k)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hsplit, Finset.prod_union hdisj]
  have hS1 : ∏ i ∈ S₁, AddChar.hyperKloostermanSum
      (canonicalAddChar p d r (dworkThetaSigned p (sSign i) 1)
        (dworkThetaSigned_one_pow_p (sSign i))) (m + 1) a =
      (AddChar.hyperKloostermanSum
        (canonicalAddChar p d r (dworkTheta p 1) (dworkTheta_one_pow_p (p := p)))
        (m + 1) a) ^ k := by
    have hcongr : ∀ i ∈ S₁, AddChar.hyperKloostermanSum
        (canonicalAddChar p d r (dworkThetaSigned p (sSign i) 1)
          (dworkThetaSigned_one_pow_p (sSign i))) (m + 1) a =
        AddChar.hyperKloostermanSum
          (canonicalAddChar p d r (dworkTheta p 1) (dworkTheta_one_pow_p (p := p))) (m + 1) a :=
      fun i hi => by
        have hlt : i.val < k := (Finset.mem_filter.mp hi).2
        have hs1 : sSign i = 1 := by simp only [sSign, hlt, ↓reduceIte]
        simp only [hs1, dworkThetaSigned_one]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    congr 1
    have : S₁ = Finset.univ.image (fun j : Fin k => (⟨j.val, by omega⟩ : Fin (2 * k))) := by
      ext i; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hS2 : ∏ i ∈ S₂, AddChar.hyperKloostermanSum
      (canonicalAddChar p d r (dworkThetaSigned p (sSign i) 1)
        (dworkThetaSigned_one_pow_p (sSign i))) (m + 1) a =
      (AddChar.hyperKloostermanSum
        (canonicalAddChar p d r (dworkTheta p 1)⁻¹ (by simp [dworkTheta_one_pow_p]))
        (m + 1) a) ^ k := by
    have hcongr : ∀ i ∈ S₂, AddChar.hyperKloostermanSum
        (canonicalAddChar p d r (dworkThetaSigned p (sSign i) 1)
          (dworkThetaSigned_one_pow_p (sSign i))) (m + 1) a =
        AddChar.hyperKloostermanSum
          (canonicalAddChar p d r (dworkTheta p 1)⁻¹ (by simp [dworkTheta_one_pow_p])) (m + 1) a :=
      fun i hi => by
        have hge : ¬ i.val < k := (Finset.mem_filter.mp hi).2
        have hs2 : sSign i = -1 := by simp only [sSign, hge, ↓reduceIte]
        have hinv : dworkThetaSigned p (sSign i) 1 = (dworkTheta p 1)⁻¹ := by
          rw [hs2, dworkThetaSigned_neg_one, dworkThetaInv_one_eq_inv]
        congr 1; ext x; simp [canonicalAddChar_apply, hinv]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    congr 1
    have : S₂ = Finset.univ.image (fun j : Fin k => (⟨k + j.val, by omega⟩ : Fin (2 * k))) := by
      ext i; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨i.val - k, by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨j, hj⟩ => by rw [← hj]; dsimp; omega⟩
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by
      have := Fin.mk.inj h; omega)), Finset.card_univ, Fintype.card_fin]
  rw [hS1, hS2]

end MainTraceFormula

end Dwork

end
