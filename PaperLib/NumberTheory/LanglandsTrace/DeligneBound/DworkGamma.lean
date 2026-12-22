module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.ArtinHasse
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Dwork's Artin–Hasse Root, $p$-Adic Exponential, and Splitting Functions

Construction (under standard Lean axioms) of:
- Dwork's uniformizer `dworkPi p` with $\pi^{p-1} = -p$ and Artin–Hasse root `dworkGamma p`
  solving $\sum_{m \ge 0} \gamma^{p^m} / p^m = 0$ via Banach's contraction principle;
- the $p$-adic exponential `padicExp` on the open disk $\|z\|_p < p^{-1/(p-1)}$;
- the unified Artin–Hasse splitting functions `dworkTheta p y = E_p(\gamma y)` and
  `dworkThetaInv p y = E_p(\gamma y)^{-1}`, together with the analytic identity
  $E_p(x) = \exp(\sum_{m \ge 0} x^{p^m}/p^m)$ on $\|x\|_p \le p^{-p/(p-1)}$.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators NNReal
open PowerSeries

section DworkGammaDefs

/-- A $(p - 1)$-st root $\pi \in \mathbb{C}_p$ of $-p$. -/
def dworkPi (p : ℕ) [Fact p.Prime] : ℂ_[p] :=
  have hp : p.Prime := Fact.out
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (-(p : ℂ_[p])) (Nat.sub_pos_of_lt hp.one_lt))

/-- Coefficient $c_m = \pi^{p^{m+2} - 1} / p^{m+2}$ in the Banach fixed-point equation for
$\gamma = \pi u^*$. -/
def dworkGammaCoeff (p : ℕ) [Fact p.Prime] (m : ℕ) : ℂ_[p] :=
  (dworkPi p) ^ (p ^ (m + 2) - 1) / (p : ℂ_[p]) ^ (m + 2)

/-- Contractive self-map on the closed ball $\overline{B}(1, p^{-1}) \subset \mathbb{C}_p$ whose
unique fixed point $u^*$ defines Dwork's root $\gamma = \pi u^*$. -/
def dworkGammaMap (p : ℕ) [Fact p.Prime] (u : ℂ_[p]) : ℂ_[p] :=
  u ^ p - ∑' m : ℕ, dworkGammaCoeff p m * u ^ (p ^ (m + 2))

end DworkGammaDefs

section DworkGammaLemmas

variable {p : ℕ} [Fact p.Prime]

lemma dworkPi_pow : (dworkPi p) ^ (p - 1) = -(p : ℂ_[p]) := by
  have hp : p.Prime := Fact.out
  exact Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq (-(p : ℂ_[p])) (Nat.sub_pos_of_lt hp.one_lt))

lemma norm_dworkPi : ‖dworkPi p‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hne : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
  refine (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _) hne).mp ?_
  rw [← norm_pow, dworkPi_pow, norm_neg, norm_p_padicComplex]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [hcast, div_mul_cancel₀ _ hp1.ne', Real.rpow_neg_one]

lemma norm_dworkGammaCoeff_le (m : ℕ) :
    ‖dworkGammaCoeff p m‖ ≤ ((p : ℝ)⁻¹) ^ (m + 1) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hsum_ge : (2 * m + 3 : ℝ) ≤ (Finset.range (m + 2)).sum fun j => (p : ℝ) ^ j := by
    induction m with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Nat.cast_zero, mul_zero]
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.sum_range_succ]
      have hpow2 : (2 : ℝ) ≤ (p : ℝ) ^ (k + 2) := by
        have h1 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        calc (2 : ℝ) ≤ (p : ℝ) := h1
          _ = (p : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℝ) ^ (k + 2) := pow_le_pow_right₀ hp1.le (by omega)
      push_cast at ih ⊢
      linarith
  have hgeom : ((p ^ (m + 2) - 1 : ℕ) : ℝ) / ((p : ℝ) - 1) =
      (Finset.range (m + 2)).sum fun j => (p : ℝ) ^ j := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one]
    exact (geom_sum_eq hp1.ne' (m + 2)).symm
  rw [dworkGammaCoeff, norm_div, norm_pow, norm_pow, norm_dworkPi, norm_p_padicComplex]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  have hexp_eq :
      (-(1 : ℝ) / ((p : ℝ) - 1)) * ((p ^ (m + 2) - 1 : ℕ) : ℝ) =
        -((Finset.range (m + 2)).sum fun j => (p : ℝ) ^ j) := by
    rw [← hgeom]; ring
  rw [hexp_eq]
  have hden : ((p : ℝ)⁻¹) ^ (m + 2) = (p : ℝ) ^ (-((m + 2 : ℕ) : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg hp_pos.le]
  have hrhs : ((p : ℝ)⁻¹) ^ (m + 1) = (p : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg hp_pos.le]
  rw [hden, hrhs, ← Real.rpow_sub hp_pos]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  push_cast
  linarith

lemma summable_dworkGammaCoeff_mul {u : ℂ_[p]} (hu : ‖u‖ ≤ 1) :
    Summable fun m : ℕ => dworkGammaCoeff p m * u ^ (p ^ (m + 2)) := by
  have hp : p.Prime := Fact.out
  refine summable_of_tendsto_zero ?_
  refine squeeze_zero_norm (a := fun m : ℕ => ((p : ℝ)⁻¹) ^ (m + 1)) (fun m => ?_) ?_
  · rw [norm_mul, norm_pow]
    calc
      ‖dworkGammaCoeff p m‖ * ‖u‖ ^ (p ^ (m + 2))
          ≤ ((p : ℝ)⁻¹) ^ (m + 1) * 1 := by
            refine mul_le_mul (norm_dworkGammaCoeff_le m) (pow_le_one₀ (norm_nonneg _) hu)
              (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = ((p : ℝ)⁻¹) ^ (m + 1) := mul_one _
  · have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    simpa [pow_succ] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).mul_const (p : ℝ)⁻¹

private lemma norm_pow_p_sub_pow_p_le {u v : ℂ_[p]} (_hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (huv : ‖u - v‖ ≤ (p : ℝ)⁻¹) :
    ‖u ^ p - v ^ p‖ ≤ (p : ℝ)⁻¹ * ‖u - v‖ := by
  have hp : p.Prime := Fact.out
  let d : ℂ_[p] := u - v
  have hexp : u ^ p - v ^ p =
      (Finset.Icc 1 p).sum fun r => (Nat.choose p r : ℂ_[p]) * v ^ (p - r) * d ^ r := by
    have hrange : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [show u = d + v by simp [d], add_pow, hrange, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_left]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hexp]
  refine norm_sum_le_of_forall_le _ _ (by positivity) fun r hr => ?_
  simp only [Finset.mem_Icc] at hr
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hv_le : ‖v‖ ^ (p - r) ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  by_cases hrp : r = p
  · rw [hrp, Nat.choose_self, Nat.cast_one, norm_one, Nat.sub_self, pow_zero, mul_one, one_mul]
    have hd_pow : ‖d‖ ^ p = ‖d‖ ^ (p - 1) * ‖d‖ := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    rw [hd_pow]
    have hle1 : ‖d‖ ^ (p - 1) ≤ (p : ℝ)⁻¹ := by
      have h1 : ‖d‖ ^ (p - 1) ≤ ((p : ℝ)⁻¹) ^ (p - 1) := pow_le_pow_left₀ (norm_nonneg _) huv _
      have h2 : ((p : ℝ)⁻¹) ^ (p - 1) ≤ (p : ℝ)⁻¹ := by
        have hlt : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
        calc ((p : ℝ)⁻¹) ^ (p - 1) ≤ ((p : ℝ)⁻¹) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) hlt (Nat.sub_pos_of_lt hp.one_lt)
          _ = (p : ℝ)⁻¹ := pow_one _
      exact le_trans h1 h2
    exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
  · have hlt : r < p := lt_of_le_of_ne hr.2 hrp
    have hdvd : p ∣ Nat.choose p r := Nat.Prime.dvd_choose_self hp (by omega) hlt
    obtain ⟨m, hm⟩ := hdvd
    have hch : ‖(Nat.choose p r : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      rw [hm, Nat.cast_mul, norm_mul, norm_p_padicComplex]
      have hm1 : ‖(m : ℂ_[p])‖ ≤ 1 := by
        simpa using norm_intCast_padicComplex_le_one (p := p) (m : ℤ)
      simpa using mul_le_mul_of_nonneg_left hm1 (inv_nonneg.mpr (Nat.cast_nonneg p))
    have hd_le : ‖d‖ ^ r ≤ ‖d‖ := by
      have h1 : ‖d‖ ≤ 1 := le_trans huv (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le))
      calc ‖d‖ ^ r ≤ ‖d‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) h1 hr.1
        _ = ‖d‖ := pow_one _
    calc
      ‖(Nat.choose p r : ℂ_[p])‖ * ‖v‖ ^ (p - r) * ‖d‖ ^ r
          ≤ ((p : ℝ)⁻¹ * 1) * ‖d‖ := by
            refine mul_le_mul ?_ hd_le (pow_nonneg (norm_nonneg _) _) (by positivity)
            exact mul_le_mul hch hv_le (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (p : ℝ)⁻¹ * ‖d‖ := by ring

private lemma norm_pow_sub_pow_le {u v : ℂ_[p]} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (k : ℕ) :
    ‖u ^ k - v ^ k‖ ≤ ‖u - v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : u ^ (k + 1) - v ^ (k + 1) = (u - v) * u ^ k + v * (u ^ k - v ^ k) := by ring
    rw [hsplit]
    refine le_trans (PadicComplex.isNonarchimedean p _ _) (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hu) (norm_nonneg _)
    · rw [norm_mul]
      calc ‖v‖ * ‖u ^ k - v ^ k‖ ≤ 1 * ‖u - v‖ :=
            mul_le_mul hv ih (norm_nonneg _) zero_le_one
        _ = ‖u - v‖ := one_mul _

private lemma dworkGammaMap_mapsTo :
    Set.MapsTo (dworkGammaMap p) (Metric.closedBall (1 : ℂ_[p]) (p : ℝ)⁻¹)
      (Metric.closedBall (1 : ℂ_[p]) (p : ℝ)⁻¹) := by
  have hp : p.Prime := Fact.out
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
  have hu1 : ‖u‖ ≤ 1 := by
    have hlt : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
    have h1 : u = 1 + (u - 1) := by ring
    rw [h1]
    exact le_trans (PadicComplex.isNonarchimedean p _ _) (max_le (by simp) (le_trans hu hlt))
  have hpow : ‖u ^ p - 1‖ ≤ (p : ℝ)⁻¹ := by
    have h := norm_pow_p_sub_pow_p_le (p := p) hu1 (by simp) hu
    rw [one_pow] at h
    have hlt : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
    exact le_trans h (by nlinarith [norm_nonneg (u - 1)])
  have hsum : ‖∑' m : ℕ, dworkGammaCoeff p m * u ^ (p ^ (m + 2))‖ ≤ (p : ℝ)⁻¹ := by
    refine norm_tsum_le_of_forall_le (by positivity) (summable_dworkGammaCoeff_mul hu1) fun m => ?_
    rw [norm_mul, norm_pow]
    have h1 : ‖dworkGammaCoeff p m‖ ≤ (p : ℝ)⁻¹ := by
      have hlt : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
      calc ‖dworkGammaCoeff p m‖ ≤ ((p : ℝ)⁻¹) ^ (m + 1) := norm_dworkGammaCoeff_le m
        _ ≤ ((p : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) hlt (by omega)
        _ = (p : ℝ)⁻¹ := pow_one _
    calc
      ‖dworkGammaCoeff p m‖ * ‖u‖ ^ (p ^ (m + 2))
          ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul h1 (pow_le_one₀ (norm_nonneg _) hu1)
            (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (p : ℝ)⁻¹ := mul_one _
  have hdiff : dworkGammaMap p u - 1 =
      (u ^ p - 1) - ∑' m : ℕ, dworkGammaCoeff p m * u ^ (p ^ (m + 2)) := by
    simp [dworkGammaMap]; ring
  rw [hdiff]
  exact le_trans (norm_sub_le_max_padicComplex _ _) (max_le hpow hsum)

private lemma dworkGammaMap_contracting :
    ContractingWith (p : ℝ≥0)⁻¹
      (dworkGammaMap_mapsTo.restrict (dworkGammaMap p)
        (Metric.closedBall (1 : ℂ_[p]) (p : ℝ)⁻¹)
        (Metric.closedBall (1 : ℂ_[p]) (p : ℝ)⁻¹)) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  · simp only [Set.MapsTo.val_restrict_apply, NNReal.coe_inv, NNReal.coe_natCast,
      Subtype.dist_eq, dist_eq_norm]
    have hu_mem : ‖u.val - 1‖ ≤ (p : ℝ)⁻¹ := by
      have h := u.property
      rwa [Metric.mem_closedBall, dist_eq_norm] at h
    have hv_mem : ‖v.val - 1‖ ≤ (p : ℝ)⁻¹ := by
      have h := v.property
      rwa [Metric.mem_closedBall, dist_eq_norm] at h
    have hlt1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
    have hu1 : ‖u.val‖ ≤ 1 := by
      rw [show u.val = 1 + (u.val - 1) by ring]
      exact le_trans (PadicComplex.isNonarchimedean p _ _) (max_le (by simp) (le_trans hu_mem hlt1))
    have hv1 : ‖v.val‖ ≤ 1 := by
      rw [show v.val = 1 + (v.val - 1) by ring]
      exact le_trans (PadicComplex.isNonarchimedean p _ _) (max_le (by simp) (le_trans hv_mem hlt1))
    have huv : ‖u.val - v.val‖ ≤ (p : ℝ)⁻¹ := by
      rw [show u.val - v.val = (u.val - 1) - (v.val - 1) by ring]
      exact le_trans (norm_sub_le_max_padicComplex _ _) (max_le hu_mem hv_mem)
    have hsu := summable_dworkGammaCoeff_mul hu1
    have hsv := summable_dworkGammaCoeff_mul hv1
    have hdiff : dworkGammaMap p u.val - dworkGammaMap p v.val =
        (u.val ^ p - v.val ^ p) -
          ∑' m : ℕ, dworkGammaCoeff p m * (u.val ^ (p ^ (m + 2)) - v.val ^ (p ^ (m + 2))) := by
      simp only [dworkGammaMap]
      have hts :
          (∑' m : ℕ, dworkGammaCoeff p m * u.val ^ (p ^ (m + 2))) -
            (∑' m : ℕ, dworkGammaCoeff p m * v.val ^ (p ^ (m + 2))) =
          ∑' m : ℕ, dworkGammaCoeff p m * (u.val ^ (p ^ (m + 2)) - v.val ^ (p ^ (m + 2))) := by
        rw [← hsu.tsum_sub hsv]
        refine tsum_congr fun m => by ring
      linear_combination -hts
    rw [hdiff]
    refine le_trans (norm_sub_le_max_padicComplex _ _) (max_le ?_ ?_)
    · exact norm_pow_p_sub_pow_p_le hu1 hv1 huv
    · have hsub_s : Summable fun m : ℕ =>
          dworkGammaCoeff p m * (u.val ^ (p ^ (m + 2)) - v.val ^ (p ^ (m + 2))) := by
        simpa [mul_sub] using hsu.sub hsv
      refine norm_tsum_le_of_forall_le (by positivity) hsub_s fun m => ?_
      rw [norm_mul]
      have h1 : ‖dworkGammaCoeff p m‖ ≤ (p : ℝ)⁻¹ := by
        calc ‖dworkGammaCoeff p m‖ ≤ ((p : ℝ)⁻¹) ^ (m + 1) := norm_dworkGammaCoeff_le m
          _ ≤ ((p : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) hlt1 (by omega)
          _ = (p : ℝ)⁻¹ := pow_one _
      exact mul_le_mul h1 (norm_pow_sub_pow_le hu1 hv1 _) (norm_nonneg _) (by positivity)

lemma exists_dworkGammaUnit :
    ∃ u ∈ Metric.closedBall (1 : ℂ_[p]) (p : ℝ)⁻¹, Function.IsFixedPt (dworkGammaMap p) u := by
  have h1 : (1 : ℂ_[p]) ∈ Metric.closedBall (1 : ℂ_[p]) (p : ℝ)⁻¹ :=
    Metric.mem_closedBall_self (by positivity)
  obtain ⟨u, hu, hfix, _, _⟩ :=
    dworkGammaMap_contracting.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete dworkGammaMap_mapsTo h1 (edist_ne_top _ _)
  exact ⟨u, hu, hfix⟩

end DworkGammaLemmas

section DworkGammaValueDefs

/-- Unique unit $u^* \in \overline{B}(1, p^{-1}) \subset \mathbb{C}_p$ such that
$\gamma = \pi u^*$ solves $\sum_{m \ge 0} \gamma^{p^m} / p^m = 0$. -/
def dworkGammaUnit (p : ℕ) [Fact p.Prime] : ℂ_[p] :=
  Classical.choose (exists_dworkGammaUnit (p := p))

/-- Dwork's Artin–Hasse root $\gamma = \pi u^* \in \mathbb{C}_p$ solving
$\sum_{m \ge 0} \gamma^{p^m} / p^m = 0$. -/
def dworkGamma (p : ℕ) [Fact p.Prime] : ℂ_[p] :=
  dworkPi p * dworkGammaUnit p

/-- The $p$-adic exponential $\exp(z) = \sum_{k \ge 0} z^k / k!$ on `ℂ_[p]`. -/
def padicExp {p : ℕ} [Fact p.Prime] (z : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, z ^ k / (k.factorial : ℂ_[p])

/-- Dwork's unified Artin–Hasse splitting function $\theta^+(y) = E_p(\gamma y)$. -/
def dworkTheta (p : ℕ) [Fact p.Prime] (y : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, (artinHasseCoeff p k : ℂ_[p]) * (dworkGamma p * y) ^ k

/-- Inverse splitting function $\theta^-(y) = E_p(\gamma y)^{-1}$. -/
def dworkThetaInv (p : ℕ) [Fact p.Prime] (y : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, (artinHasseInvCoeff p k : ℂ_[p]) * (dworkGamma p * y) ^ k

end DworkGammaValueDefs

section DworkGammaProperties

variable {p : ℕ} [Fact p.Prime]

lemma dworkGammaUnit_mem :
    dworkGammaUnit p ∈ Metric.closedBall (1 : ℂ_[p]) (p : ℝ)⁻¹ :=
  (Classical.choose_spec (exists_dworkGammaUnit (p := p))).1

lemma dworkGammaMap_dworkGammaUnit :
    dworkGammaMap p (dworkGammaUnit p) = dworkGammaUnit p :=
  (Classical.choose_spec (exists_dworkGammaUnit (p := p))).2

lemma norm_dworkGammaUnit : ‖dworkGammaUnit p‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hmem : ‖dworkGammaUnit p - 1‖ ≤ (p : ℝ)⁻¹ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using dworkGammaUnit_mem (p := p)
  have hlt : ‖dworkGammaUnit p - 1‖ < ‖(1 : ℂ_[p])‖ := by
    rw [norm_one]
    exact lt_of_le_of_lt hmem (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  rw [show dworkGammaUnit p = 1 + (dworkGammaUnit p - 1) by ring,
    norm_add_eq_of_norm_lt hlt, norm_one]

lemma dworkGamma_def : dworkGamma p = dworkPi p * dworkGammaUnit p := rfl

lemma norm_dworkGamma : ‖dworkGamma p‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
  rw [dworkGamma, norm_mul, norm_dworkPi, norm_dworkGammaUnit, mul_one]

lemma norm_dworkGamma_pow : ‖dworkGamma p‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  rw [dworkGamma, norm_mul, norm_dworkGammaUnit, mul_one, ← norm_pow, dworkPi_pow,
    norm_neg, norm_p_padicComplex]

lemma padicExp_def (z : ℂ_[p]) :
    padicExp z = ∑' k : ℕ, z ^ k / (k.factorial : ℂ_[p]) := rfl

lemma dworkTheta_def (y : ℂ_[p]) :
    dworkTheta p y = ∑' k : ℕ, (artinHasseCoeff p k : ℂ_[p]) * (dworkGamma p * y) ^ k := rfl

lemma norm_dworkGamma_lt_one : ‖dworkGamma p‖ < 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [norm_dworkGamma]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (div_neg_of_neg_of_pos (by norm_num) (by linarith))

lemma summable_dworkGamma_series :
    Summable fun m : ℕ => (dworkGamma p) ^ (p ^ m) / (p : ℂ_[p]) ^ m := by
  have hp : p.Prime := Fact.out
  have hu1 : ‖dworkGammaUnit p‖ ≤ 1 := (norm_dworkGammaUnit (p := p)).le
  have htail : Summable fun m : ℕ =>
      (dworkGamma p) ^ (p ^ (m + 2)) / (p : ℂ_[p]) ^ (m + 2) := by
    have h := (summable_dworkGammaCoeff_mul hu1).mul_left (dworkPi p)
    refine h.congr fun m => ?_
    rw [dworkGamma, dworkGammaCoeff, mul_pow]
    have hpow : dworkPi p * (dworkPi p) ^ (p ^ (m + 2) - 1) = (dworkPi p) ^ (p ^ (m + 2)) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
    calc
      dworkPi p *
          ((dworkPi p) ^ (p ^ (m + 2) - 1) / (p : ℂ_[p]) ^ (m + 2) *
            (dworkGammaUnit p) ^ (p ^ (m + 2)))
          = (dworkPi p * (dworkPi p) ^ (p ^ (m + 2) - 1)) *
              (dworkGammaUnit p) ^ (p ^ (m + 2)) / (p : ℂ_[p]) ^ (m + 2) := by ring
      _ = (dworkPi p) ^ (p ^ (m + 2)) * (dworkGammaUnit p) ^ (p ^ (m + 2)) /
            (p : ℂ_[p]) ^ (m + 2) := by rw [hpow]
  exact (summable_nat_add_iff 2).mp htail

/-- Fundamental equation $\sum_{m = 0}^{\infty} \gamma^{p^m} / p^m = 0$ in `ℂ_[p]`. -/
theorem tsum_dworkGamma_eq_zero :
    ∑' m : ℕ, (dworkGamma p) ^ (p ^ m) / (p : ℂ_[p]) ^ m = 0 := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hs := summable_dworkGamma_series (p := p)
  have hs0 : (∑' m : ℕ, (dworkGamma p) ^ (p ^ m) / (p : ℂ_[p]) ^ m) =
      (dworkGamma p) ^ (p ^ 0) / (p : ℂ_[p]) ^ 0 +
        ((dworkGamma p) ^ (p ^ 1) / (p : ℂ_[p]) ^ 1 +
          ∑' m : ℕ, (dworkGamma p) ^ (p ^ (m + 2)) / (p : ℂ_[p]) ^ (m + 2)) := by
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
  rw [hs0]
  simp only [pow_zero, pow_one, div_one]
  have h1 : (dworkGamma p) ^ p / (p : ℂ_[p]) = -(dworkPi p * (dworkGammaUnit p) ^ p) := by
    rw [dworkGamma, mul_pow]
    have hpi : (dworkPi p) ^ p = -(p : ℂ_[p]) * dworkPi p := by
      calc
        (dworkPi p) ^ p = (dworkPi p) ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_lt.le]
        _ = (dworkPi p) ^ (p - 1) * dworkPi p := pow_succ _ _
        _ = -(p : ℂ_[p]) * dworkPi p := by rw [dworkPi_pow]
    rw [hpi]
    field_simp [hp_ne]
  have htail :
      (∑' m : ℕ, (dworkGamma p) ^ (p ^ (m + 2)) / (p : ℂ_[p]) ^ (m + 2)) =
      dworkPi p * ∑' m : ℕ, dworkGammaCoeff p m * (dworkGammaUnit p) ^ (p ^ (m + 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [dworkGamma, dworkGammaCoeff, mul_pow]
    have hpow : dworkPi p * (dworkPi p) ^ (p ^ (m + 2) - 1) = (dworkPi p) ^ (p ^ (m + 2)) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
    calc
      (dworkPi p) ^ (p ^ (m + 2)) * (dworkGammaUnit p) ^ (p ^ (m + 2)) / (p : ℂ_[p]) ^ (m + 2)
          = (dworkPi p * (dworkPi p) ^ (p ^ (m + 2) - 1)) *
              (dworkGammaUnit p) ^ (p ^ (m + 2)) / (p : ℂ_[p]) ^ (m + 2) := by rw [hpow]
      _ = dworkPi p *
            ((dworkPi p) ^ (p ^ (m + 2) - 1) / (p : ℂ_[p]) ^ (m + 2) *
              (dworkGammaUnit p) ^ (p ^ (m + 2))) := by ring
  rw [h1, htail]
  have hfix := dworkGammaMap_dworkGammaUnit (p := p)
  simp only [dworkGammaMap] at hfix
  calc
    dworkGamma p + (-(dworkPi p * (dworkGammaUnit p) ^ p) +
        dworkPi p * ∑' m : ℕ, dworkGammaCoeff p m * (dworkGammaUnit p) ^ (p ^ (m + 2)))
        = dworkPi p * (dworkGammaUnit p -
            ((dworkGammaUnit p) ^ p -
              ∑' m : ℕ, dworkGammaCoeff p m * (dworkGammaUnit p) ^ (p ^ (m + 2)))) := by
          rw [dworkGamma]; ring
    _ = dworkPi p * (dworkGammaUnit p - dworkGammaUnit p) := by rw [hfix]
    _ = 0 := by ring

lemma norm_div_factorial_le (z : ℂ_[p]) (k : ℕ) :
    ‖z ^ k / (k.factorial : ℂ_[p])‖ ≤
      (‖z‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ k := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [norm_div, norm_pow, mul_pow,
    ← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))), ← Real.rpow_mul hp_pos.le]
  have hfac_norm : ‖(k.factorial : ℂ_[p])‖ = (p : ℝ) ^ (-(multiplicity p k.factorial : ℝ)) := by
    have h : (k.factorial : ℂ_[p]) = ((k.factorial : ℚ_[p]) : ℂ_[p]) := by
      change (k.factorial : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (k.factorial : ℚ_[p])
      rw [map_natCast]
    rw [h, PadicComplex.norm_extends']
    have hne : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_natCast]
    rw [← Real.rpow_intCast]
    simp
  rw [hfac_norm, div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, neg_neg]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1.le ?_) (by positivity)
  have hmult : ((p : ℝ) - 1) * (multiplicity p k.factorial : ℝ) ≤ (k : ℝ) := by
    by_cases hk : k = 0
    · subst hk; simp
    · have hlt := sub_one_mul_multiplicity_factorial_lt_of_ne_zero (p := p) (n := k) hk
      have hle : ((p - 1 : ℕ) : ℝ) * (multiplicity p k.factorial : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hlt.le
      rwa [Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hle
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀ hsub_pos).mpr (by linarith)

lemma summable_norm_padicExp {z : ℂ_[p]} (hz : ‖z‖ < ‖dworkGamma p‖) :
    Summable fun k : ℕ => ‖z ^ k / (k.factorial : ℂ_[p])‖ := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hprod_lt : ‖z‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) < 1 := by
    rw [norm_dworkGamma] at hz
    have hmul : (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) = 1 := by
      rw [← Real.rpow_add hp_pos]
      have : -(1 : ℝ) / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc
      ‖z‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))
          < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) :=
            mul_lt_mul_of_pos_right hz (Real.rpow_pos_of_pos hp_pos _)
      _ = 1 := hmul
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_div_factorial_le z) ?_
  exact summable_geometric_of_lt_one (by positivity) hprod_lt

@[simp]
lemma padicExp_zero : padicExp (0 : ℂ_[p]) = 1 := by
  rw [padicExp, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

lemma padicExp_add {a b : ℂ_[p]} (ha : ‖a‖ < ‖dworkGamma p‖) (hb : ‖b‖ < ‖dworkGamma p‖) :
    padicExp (a + b) = padicExp a * padicExp b := by
  have hsa := summable_norm_padicExp ha
  have hsb := summable_norm_padicExp hb
  rw [padicExp, padicExp, padicExp,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa hsb]
  refine tsum_congr fun n => ?_
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => a ^ i / (i.factorial : ℂ_[p]) * (b ^ j / (j.factorial : ℂ_[p])))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hchoose := Nat.choose_mul_factorial_mul_factorial hkn
  have hcast :
      (Nat.choose n k : ℂ_[p]) * (k.factorial : ℂ_[p]) * ((n - k).factorial : ℂ_[p]) =
      (n.factorial : ℂ_[p]) := by
    exact_mod_cast hchoose
  have h1 : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : ((n - k).factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have h3 : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2, h3]
  linear_combination a ^ k * b ^ (n - k) * hcast

lemma norm_padicExp_sub_one_le {w : ℂ_[p]} (hw : ‖w‖ < ‖dworkGamma p‖) :
    ‖padicExp w - 1‖ ≤ ‖w‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hs := (summable_norm_padicExp hw).of_norm
  have hsub : padicExp w - 1 = ∑' k : ℕ, w ^ (k + 1) / ((k + 1).factorial : ℂ_[p]) := by
    rw [padicExp, hs.tsum_eq_zero_add]
    simp
  rw [hsub]
  have hprod_lt : ‖w‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
    rw [norm_dworkGamma] at hw
    have hmul : (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) = 1 := by
      rw [← Real.rpow_add hp_pos]
      have : -(1 : ℝ) / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    exact le_trans (mul_le_mul_of_nonneg_right hw.le (Real.rpow_pos_of_pos hp_pos _).le) hmul.le
  refine norm_tsum_le_of_forall_le (by positivity) ((summable_nat_add_iff 1).mpr hs) fun k => ?_
  calc
    ‖w ^ (k + 1) / ((k + 1).factorial : ℂ_[p])‖
        ≤ (‖w‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ (k + 1) := norm_div_factorial_le w (k + 1)
    _ ≤ (‖w‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) hprod_lt (by omega)
    _ = ‖w‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := pow_one _

lemma norm_padicExp_sub_padicExp_le {a b : ℂ_[p]}
    (ha : ‖a‖ < ‖dworkGamma p‖) (hb : ‖b‖ < ‖dworkGamma p‖) :
    ‖padicExp a - padicExp b‖ ≤ ‖a - b‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by
  have hab : ‖a - b‖ < ‖dworkGamma p‖ :=
    lt_of_le_of_lt (norm_sub_le_max_padicComplex a b) (max_lt ha hb)
  have hsplit : padicExp a - padicExp b = padicExp b * (padicExp (a - b) - 1) := by
    have h := padicExp_add hb hab
    rw [show b + (a - b) = a by ring] at h
    rw [h]; ring
  have hb_norm : ‖padicExp b‖ ≤ 1 := by
    have hs := (summable_norm_padicExp hb).of_norm
    refine norm_tsum_le_of_forall_le zero_le_one hs fun k => ?_
    have hp : p.Prime := Fact.out
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hprod_le : ‖b‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
      rw [norm_dworkGamma] at hb
      have hmul :
          (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) = 1 := by
        rw [← Real.rpow_add hp_pos]
        have : -(1 : ℝ) / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) = 0 := by ring
        rw [this, Real.rpow_zero]
      exact le_trans (mul_le_mul_of_nonneg_right hb.le (Real.rpow_pos_of_pos hp_pos _).le) hmul.le
    exact le_trans (norm_div_factorial_le b k) (pow_le_one₀ (by positivity) hprod_le)
  rw [hsplit, norm_mul]
  calc
    ‖padicExp b‖ * ‖padicExp (a - b) - 1‖
        ≤ 1 * (‖a - b‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) :=
          mul_le_mul hb_norm (norm_padicExp_sub_one_le hab) (norm_nonneg _) zero_le_one
    _ = ‖a - b‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := one_mul _

lemma summable_norm_dworkTheta {y : ℂ_[p]} (hy : ‖dworkGamma p * y‖ < 1) :
    Summable fun k : ℕ => ‖(artinHasseCoeff p k : ℂ_[p]) * (dworkGamma p * y) ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg _) hy)
  rw [norm_mul, norm_pow]
  simpa using mul_le_mul_of_nonneg_right (norm_artinHasseCoeff_le_one (p := p) k)
    (pow_nonneg (norm_nonneg (dworkGamma p * y)) k)

lemma summable_norm_dworkThetaInv {y : ℂ_[p]} (hy : ‖dworkGamma p * y‖ < 1) :
    Summable fun k : ℕ => ‖(artinHasseInvCoeff p k : ℂ_[p]) * (dworkGamma p * y) ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg _) hy)
  rw [norm_mul, norm_pow]
  simpa using mul_le_mul_of_nonneg_right (norm_artinHasseInvCoeff_le_one (p := p) k)
    (pow_nonneg (norm_nonneg (dworkGamma p * y)) k)

@[simp]
lemma dworkTheta_zero : dworkTheta p 0 = 1 := by
  rw [dworkTheta, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

@[simp]
lemma dworkThetaInv_zero : dworkThetaInv p 0 = 1 := by
  rw [dworkThetaInv, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

lemma dworkTheta_mul_inv {y : ℂ_[p]} (hy : ‖dworkGamma p * y‖ < 1) :
    dworkTheta p y * dworkThetaInv p y = 1 := by
  rw [dworkTheta, dworkThetaInv,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_dworkTheta hy) (summable_norm_dworkThetaInv hy)]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have hfac :
        (Finset.antidiagonal n).sum (fun kl =>
          (artinHasseCoeff p kl.1 : ℂ_[p]) * (dworkGamma p * y) ^ kl.1 *
            ((artinHasseInvCoeff p kl.2 : ℂ_[p]) * (dworkGamma p * y) ^ kl.2)) =
        (((PowerSeries.coeff n (artinHasseSeries p * artinHasseInvSeries p) : ℚ) : ℂ_[p]) *
          (dworkGamma p * y) ^ n) := by
      rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [Finset.mem_antidiagonal] at hkl
      simp only [coeff_artinHasseSeries, coeff_artinHasseInvSeries, Rat.cast_mul]
      rw [← hkl, pow_add]; ring
    rw [hfac, artinHasseSeries_mul_inv, PowerSeries.coeff_one, ite_eq_right hn,
      Rat.cast_zero, zero_mul]

end DworkGammaProperties

section ArtinHasseTruncDefs

/-- Single formal exponential factor $\exp(X^{p^m} / p^m)$. -/
private def artinHasseFactor (p m : ℕ) [Fact p.Prime] : PowerSeries ℚ :=
  PowerSeries.expand (p ^ m) (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
    (PowerSeries.rescale (((p : ℚ) ^ m)⁻¹) (PowerSeries.exp ℚ))

/-- Truncated Artin–Hasse formal product $\prod_{m = 0}^{M} \exp(X^{p^m} / p^m)$. -/
private def artinHasseTrunc (p M : ℕ) [Fact p.Prime] : PowerSeries ℚ :=
  (Finset.range (M + 1)).prod fun m => artinHasseFactor p m

end ArtinHasseTruncDefs

section DworkGammaProperties

variable {p : ℕ} [Fact p.Prime]

private lemma artinHasseTrunc_succ (M : ℕ) :
    artinHasseTrunc p (M + 1) = artinHasseTrunc p M * artinHasseFactor p (M + 1) := by
  simp [artinHasseTrunc, Finset.prod_range_succ]

private lemma X_mul_derivative_artinHasseFactor (m : ℕ) :
    PowerSeries.X * PowerSeries.derivative (artinHasseFactor p m) =
      PowerSeries.X ^ (p ^ m) * artinHasseFactor p m := by
  have hp : p.Prime := Fact.out
  rw [artinHasseFactor, X_mul_derivative_expand (Nat.pow_pos hp.pos).ne', derivative_rescale_exp,
    mul_smul_comm, map_smul, map_mul, PowerSeries.expand_X, smul_smul]
  have hmul : ((p ^ m : ℕ) : ℚ) * ((p : ℚ) ^ m)⁻¹ = 1 := by
    rw [Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
  rw [hmul, one_smul]

private lemma X_mul_derivative_artinHasseTrunc (M : ℕ) :
    PowerSeries.X * PowerSeries.derivative (artinHasseTrunc p M) =
      ((Finset.range (M + 1)).sum fun m => PowerSeries.X ^ (p ^ m)) * artinHasseTrunc p M := by
  induction M with
  | zero =>
    simpa [artinHasseTrunc] using X_mul_derivative_artinHasseFactor (p := p) 0
  | succ M ih =>
    rw [artinHasseTrunc_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    have h1 : PowerSeries.X * (artinHasseFactor p (M + 1) *
          PowerSeries.derivative (artinHasseTrunc p M)) =
        ((Finset.range (M + 1)).sum fun m => PowerSeries.X ^ (p ^ m)) *
          (artinHasseTrunc p M * artinHasseFactor p (M + 1)) := by
      have hcomm : PowerSeries.X * (artinHasseFactor p (M + 1) *
            PowerSeries.derivative (artinHasseTrunc p M)) =
          artinHasseFactor p (M + 1) *
            (PowerSeries.X * PowerSeries.derivative (artinHasseTrunc p M)) := by ring
      rw [hcomm, ih]; ring
    have h3 : PowerSeries.X * (artinHasseTrunc p M *
          PowerSeries.derivative (artinHasseFactor p (M + 1))) =
        PowerSeries.X ^ (p ^ (M + 1)) *
          (artinHasseTrunc p M * artinHasseFactor p (M + 1)) := by
      have hcomm : PowerSeries.X * (artinHasseTrunc p M *
            PowerSeries.derivative (artinHasseFactor p (M + 1))) =
          artinHasseTrunc p M *
            (PowerSeries.X * PowerSeries.derivative (artinHasseFactor p (M + 1))) := by ring
      rw [hcomm, X_mul_derivative_artinHasseFactor]; ring
    rw [h1, h3, ← add_mul, add_comm, ← Finset.sum_range_succ]

private lemma artinHasseTrunc_coeff_eq {M k : ℕ} (hk : k < p ^ (M + 1)) :
    PowerSeries.coeff k (artinHasseTrunc p M) = artinHasseCoeff p k := by
  have hp : p.Prime := Fact.out
  have hA := X_mul_derivative_artinHasseTrunc (p := p) M
  have hconst : PowerSeries.constantCoeff (artinHasseTrunc p M) = 1 := by
    rw [artinHasseTrunc, map_prod]
    refine Finset.prod_eq_one fun m _ => ?_
    rw [artinHasseFactor, PowerSeries.constantCoeff_expand,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hconst, artinHasseCoeff_zero]
    | succ k =>
      have hfk : ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) (artinHasseTrunc p M) =
          PowerSeries.coeff (k + 1)
            (((Finset.range (M + 1)).sum fun m => PowerSeries.X ^ (p ^ m)) *
              artinHasseTrunc p M) := by
        have h := congr_arg (PowerSeries.coeff (k + 1)) hA
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
        simpa [mul_comm] using h
      have hgk : ((k + 1 : ℕ) : ℚ) * artinHasseCoeff p (k + 1) =
          PowerSeries.coeff (k + 1) (primePowIndicator p * artinHasseSeries p) :=
        mul_coeff_artinHasse_eq hp.one_lt (k + 1)
      have hsum_eq :
          PowerSeries.coeff (k + 1)
            (((Finset.range (M + 1)).sum fun m => PowerSeries.X ^ (p ^ m)) *
              artinHasseTrunc p M) =
          PowerSeries.coeff (k + 1) (primePowIndicator p * artinHasseSeries p) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ij hij => ?_
        rw [Finset.mem_antidiagonal] at hij
        by_cases hi : ij.1 = 0
        · rw [hi, coeff_primePowIndicator]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul]
          rw [map_sum]
          have h0 : (Finset.range (M + 1)).sum
              (fun m => PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℚ) ^ (p ^ m))) = 0 := by
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [PowerSeries.coeff_X_pow, ite_eq_right (Nat.pow_pos hp.pos).ne]
          rw [h0, zero_mul]
        · have hlt2 : ij.2 < k + 1 := by omega
          rw [ih ij.2 hlt2 (lt_trans hlt2 hk), coeff_artinHasseSeries]
          congr 1
          rw [map_sum, coeff_primePowIndicator]
          by_cases hpow : p ^ (Nat.log p ij.1) = ij.1
          · have hm_lt : Nat.log p ij.1 < M + 1 := by
              by_contra hge
              have hle : M + 1 ≤ Nat.log p ij.1 := by omega
              have h1 : p ^ (M + 1) ≤ p ^ (Nat.log p ij.1) := Nat.pow_le_pow_right hp.pos hle
              omega
            rw [ite_eq_left ⟨hi, hpow⟩]
            rw [Finset.sum_eq_single (Nat.log p ij.1)]
            · rw [PowerSeries.coeff_X_pow, ite_eq_left hpow.symm]
            · intro m _ hne
              rw [PowerSeries.coeff_X_pow]
              refine ite_eq_right fun heq => hne ?_
              have := Nat.log_pow hp.one_lt m
              rw [← heq] at this
              exact this.symm
            · intro hmem; exact absurd (Finset.mem_range.mpr hm_lt) hmem
          · rw [ite_eq_right fun h => hpow h.2]
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [PowerSeries.coeff_X_pow]
            refine ite_eq_right fun heq => hpow ?_
            rw [heq, Nat.log_pow hp.one_lt m]
      have heq : ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) (artinHasseTrunc p M) =
          ((k + 1 : ℕ) : ℚ) * artinHasseCoeff p (k + 1) := by
        rw [hfk, hsum_eq, ← hgk]
      exact mul_left_cancel₀ (by positivity) heq

private lemma norm_artinHasseFactor_coeff_mul_le {x : ℂ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1))) (m j : ℕ) :
    ‖((PowerSeries.coeff j (artinHasseFactor p m) : ℚ) : ℂ_[p]) * x ^ j‖ ≤ ((p : ℝ)⁻¹) ^ j := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [artinHasseFactor, PowerSeries.coeff_expand]
  split_ifs with hd
  · obtain ⟨r, rfl⟩ := hd
    have hdiv : p ^ m * r / p ^ m = r := Nat.mul_div_cancel_left r (Nat.pow_pos hp.pos)
    rw [hdiv, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, inv_pow, one_div]
    push_cast
    have hrew : (((p : ℂ_[p]) ^ m) ^ r)⁻¹ * (r.factorial : ℂ_[p])⁻¹ * x ^ (p ^ m * r) =
        (x ^ (p ^ m) / (p : ℂ_[p]) ^ m) ^ r / (r.factorial : ℂ_[p]) := by
      rw [div_pow, ← pow_mul]; ring
    rw [hrew]
    refine le_trans (norm_div_factorial_le _ r) ?_
    rw [norm_div, norm_pow, norm_pow, norm_p_padicComplex, inv_pow, div_inv_eq_mul]
    have hbase :
        ‖x‖ ^ (p ^ m) * (p : ℝ) ^ m * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) ≤
        ((p : ℝ)⁻¹) ^ (p ^ m) := by
      have hxpow : ‖x‖ ^ (p ^ m) ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) := by
        calc
          ‖x‖ ^ (p ^ m) ≤ ((p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1))) ^ (p ^ m) :=
            pow_le_pow_left₀ (norm_nonneg _) hx _
          _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * ((p ^ m : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
          _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) := by push_cast; rfl
      have hrhs : ((p : ℝ)⁻¹) ^ (p ^ m) = (p : ℝ) ^ (-(p ^ m : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg hp_pos.le]; push_cast; rfl
      rw [hrhs]
      calc
        ‖x‖ ^ (p ^ m) * (p : ℝ) ^ m * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))
            ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) *
                (p : ℝ) ^ m * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hxpow (by positivity)) (by positivity)
        _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ) +
              (1 : ℝ) / ((p : ℝ) - 1)) := by
              have hmul :
                  (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) * (p : ℝ) ^ m =
                  (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ)) := by
                rw [← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_add hp_pos]
              rw [hmul, ← Real.rpow_add hp_pos]
        _ ≤ (p : ℝ) ^ (-(p ^ m : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
              have hdiff :
                  -(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ) +
                    (1 : ℝ) / ((p : ℝ) - 1) - (-(p ^ m : ℝ)) =
                  (m : ℝ) - ((p ^ m : ℝ) - 1) / ((p : ℝ) - 1) := by
                field_simp [hsub_pos.ne']; ring
              have hgeom : (m : ℝ) ≤ ((p ^ m : ℝ) - 1) / ((p : ℝ) - 1) := by
                rw [← geom_sum_eq hp1.ne' m]
                have hle : (Finset.range m).sum (fun _ => (1 : ℝ)) ≤
                    (Finset.range m).sum (fun j => (p : ℝ) ^ j) :=
                  Finset.sum_le_sum fun j _ => one_le_pow₀ hp1.le
                simpa using hle
              linarith
    calc
      (‖x‖ ^ (p ^ m) * (p : ℝ) ^ m * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ r
          ≤ (((p : ℝ)⁻¹) ^ (p ^ m)) ^ r := pow_le_pow_left₀ (by positivity) hbase r
      _ = ((p : ℝ)⁻¹) ^ (p ^ m * r) := by rw [← pow_mul]
      _ = ((p : ℝ) ^ (p ^ m * r))⁻¹ := inv_pow _ _
  · simp

private lemma norm_artinHasseTrunc_coeff_mul_le {x : ℂ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1))) (M k : ℕ) :
    ‖((PowerSeries.coeff k (artinHasseTrunc p M) : ℚ) : ℂ_[p]) * x ^ k‖ ≤ ((p : ℝ)⁻¹) ^ k := by
  induction M generalizing k with
  | zero =>
    simpa [artinHasseTrunc] using norm_artinHasseFactor_coeff_mul_le hx 0 k
  | succ M ih =>
    rw [artinHasseTrunc_succ, PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine norm_sum_le_of_forall_le _ _ (by positivity) fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [Rat.cast_mul, ← hij, pow_add]
    have hrew :
        ((PowerSeries.coeff ij.1 (artinHasseTrunc p M) : ℚ) : ℂ_[p]) *
          ((PowerSeries.coeff ij.2 (artinHasseFactor p (M + 1)) : ℚ) : ℂ_[p]) *
          (x ^ ij.1 * x ^ ij.2) =
        (((PowerSeries.coeff ij.1 (artinHasseTrunc p M) : ℚ) : ℂ_[p]) * x ^ ij.1) *
          (((PowerSeries.coeff ij.2 (artinHasseFactor p (M + 1)) : ℚ) : ℂ_[p]) * x ^ ij.2) := by
      ring
    rw [hrew, norm_mul]
    exact le_trans
      (mul_le_mul (ih ij.1) (norm_artinHasseFactor_coeff_mul_le hx (M + 1) ij.2)
        (norm_nonneg _) (by positivity))
      (by rw [← pow_add])

private lemma tsum_artinHasseTrunc_eq_padicExp {x : ℂ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1))) (M : ℕ) :
    (∑' k : ℕ, ((PowerSeries.coeff k (artinHasseTrunc p M) : ℚ) : ℂ_[p]) * x ^ k) =
      padicExp ((Finset.range (M + 1)).sum fun m => x ^ (p ^ m) / (p : ℂ_[p]) ^ m) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hterm_lt : ∀ m : ℕ, ‖x ^ (p ^ m) / (p : ℂ_[p]) ^ m‖ < ‖dworkGamma p‖ := by
    intro m
    rw [norm_div, norm_pow, norm_pow, norm_p_padicComplex, inv_pow, div_inv_eq_mul, norm_dworkGamma]
    have hxpow : ‖x‖ ^ (p ^ m) ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) := by
      calc ‖x‖ ^ (p ^ m) ≤ ((p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1))) ^ (p ^ m) :=
            pow_le_pow_left₀ (norm_nonneg _) hx _
        _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; push_cast; rfl
    calc
      ‖x‖ ^ (p ^ m) * (p : ℝ) ^ m
          ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) * (p : ℝ) ^ (m : ℝ) := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_right hxpow (by positivity)
      _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ)) :=
            (Real.rpow_add hp_pos _ _).symm
      _ < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
            refine Real.rpow_lt_rpow_of_exponent_lt hp1 ?_
            have hdiff :
                -(1 : ℝ) / ((p : ℝ) - 1) -
                  (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ)) =
                ((p ^ (m + 1) : ℝ) - 1) / ((p : ℝ) - 1) - (m : ℝ) := by
              rw [pow_succ']
              field_simp [hsub_pos.ne']
              ring
            have hgeom : (m : ℝ) + 1 ≤ ((p ^ (m + 1) : ℝ) - 1) / ((p : ℝ) - 1) := by
              rw [← geom_sum_eq hp1.ne' (m + 1)]
              have hle : (Finset.range (m + 1)).sum (fun _ => (1 : ℝ)) ≤
                  (Finset.range (m + 1)).sum (fun j => (p : ℝ) ^ j) :=
                Finset.sum_le_sum fun j _ => one_le_pow₀ hp1.le
              simpa [Nat.cast_add, Nat.cast_one] using hle
            linarith
  have hsingle : ∀ m : ℕ,
      (∑' k : ℕ, ((PowerSeries.coeff k (artinHasseFactor p m) : ℚ) : ℂ_[p]) * x ^ k) =
        padicExp (x ^ (p ^ m) / (p : ℂ_[p]) ^ m) := by
    intro m
    rw [padicExp]
    refine tsum_eq_tsum_of_ne_zero_bij (fun r => p ^ m * r.val) ?_ ?_ ?_
    · intro r₁ r₂ h
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h)
    · intro k hk
      rw [Function.mem_support] at hk
      rw [artinHasseFactor, PowerSeries.coeff_expand] at hk
      by_cases hd : p ^ m ∣ k
      · obtain ⟨r, rfl⟩ := hd
        refine ⟨⟨r, ?_⟩, rfl⟩
        rw [Function.mem_support]
        intro h0
        apply hk
        rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left r (Nat.pow_pos hp.pos),
          PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, inv_pow, one_div]
        push_cast
        have hrew : (((p : ℂ_[p]) ^ m) ^ r)⁻¹ * (r.factorial : ℂ_[p])⁻¹ * x ^ (p ^ m * r) =
            (x ^ (p ^ m) / (p : ℂ_[p]) ^ m) ^ r / (r.factorial : ℂ_[p]) := by
          rw [div_pow, ← pow_mul]; ring
        rw [hrew, h0]
      · exfalso; apply hk; simp [hd]
    · intro ⟨r, _⟩
      rw [artinHasseFactor, PowerSeries.coeff_expand, ite_eq_left (dvd_mul_right _ _),
        Nat.mul_div_cancel_left r (Nat.pow_pos hp.pos),
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, inv_pow, one_div]
      push_cast
      rw [div_pow, ← pow_mul]
      ring
  induction M with
  | zero =>
    simpa [artinHasseTrunc] using hsingle 0
  | succ M ih =>
    have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hsM : Summable fun k : ℕ =>
        ‖((PowerSeries.coeff k (artinHasseTrunc p M) : ℚ) : ℂ_[p]) * x ^ k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (norm_artinHasseTrunc_coeff_mul_le hx M)
        (summable_geometric_of_lt_one (by positivity) hpinv_lt)
    have hs1 : Summable fun k : ℕ =>
        ‖((PowerSeries.coeff k (artinHasseFactor p (M + 1)) : ℚ) : ℂ_[p]) * x ^ k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (norm_artinHasseFactor_coeff_mul_le hx (M + 1))
        (summable_geometric_of_lt_one (by positivity) hpinv_lt)
    have hsum_lt :
        ‖(Finset.range (M + 1)).sum fun m => x ^ (p ^ m) / (p : ℂ_[p]) ^ m‖ <
          ‖dworkGamma p‖ := by
      have hmax : ∀ s : Finset ℕ,
          ‖s.sum fun m => x ^ (p ^ m) / (p : ℂ_[p]) ^ m‖ < ‖dworkGamma p‖ := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, norm_zero, norm_dworkGamma]
          exact Real.rpow_pos_of_pos hp_pos _
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha]
          exact lt_of_le_of_lt (PadicComplex.isNonarchimedean p _ _) (max_lt (hterm_lt a) ihs)
      exact hmax _
    rw [Finset.sum_range_succ, padicExp_add hsum_lt (hterm_lt (M + 1)), ← ih, ← hsingle (M + 1),
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsM hs1]
    refine tsum_congr fun k => ?_
    rw [artinHasseTrunc_succ, PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [Rat.cast_mul, ← hij, pow_add]; ring

lemma eval_artinHasseSeries_eq_padicExp {x : ℂ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1))) :
    (∑' k : ℕ, (artinHasseCoeff p k : ℂ_[p]) * x ^ k) =
      padicExp (∑' m : ℕ, x ^ (p ^ m) / (p : ℂ_[p]) ^ m) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hx_le_pinv : ‖x‖ ≤ (p : ℝ)⁻¹ := by
    refine le_trans hx ?_
    rw [← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
    rw [div_le_iff₀ hsub_pos]
    linarith
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hterm_le : ∀ m : ℕ,
      ‖x ^ (p ^ m) / (p : ℂ_[p]) ^ m‖ ≤ ((p : ℝ)⁻¹) ^ (p ^ m) := by
    intro m
    rw [norm_div, norm_pow, norm_pow, norm_p_padicComplex, inv_pow, div_inv_eq_mul]
    have hxpow : ‖x‖ ^ (p ^ m) ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) := by
      calc ‖x‖ ^ (p ^ m) ≤ ((p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1))) ^ (p ^ m) :=
            pow_le_pow_left₀ (norm_nonneg _) hx _
        _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; push_cast; rfl
    have hrhs : ((p : ℝ)⁻¹) ^ (p ^ m) = (p : ℝ) ^ (-(p ^ m : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg hp_pos.le]; push_cast; rfl
    rw [hrhs]
    calc
      ‖x‖ ^ (p ^ m) * (p : ℝ) ^ m
          ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) * (p : ℝ) ^ (m : ℝ) := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_right hxpow (by positivity)
      _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ)) :=
            (Real.rpow_add hp_pos _ _).symm
      _ ≤ (p : ℝ) ^ (-(p ^ m : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
            have hdiff :
                -(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ) - (-(p ^ m : ℝ)) =
                (m : ℝ) - (p ^ m : ℝ) / ((p : ℝ) - 1) := by
              field_simp [hsub_pos.ne']; ring
            have hgeom : (m : ℝ) ≤ (p ^ m : ℝ) / ((p : ℝ) - 1) := by
              have h1 : (m : ℝ) ≤ ((p ^ m : ℝ) - 1) / ((p : ℝ) - 1) := by
                rw [← geom_sum_eq hp1.ne' m]
                have hle : (Finset.range m).sum (fun _ => (1 : ℝ)) ≤
                    (Finset.range m).sum (fun j => (p : ℝ) ^ j) :=
                  Finset.sum_le_sum fun j _ => one_le_pow₀ hp1.le
                simpa using hle
              have h2 : ((p ^ m : ℝ) - 1) / ((p : ℝ) - 1) ≤ (p ^ m : ℝ) / ((p : ℝ) - 1) :=
                div_le_div_of_nonneg_right (by linarith) hsub_pos.le
              exact le_trans h1 h2
            linarith
  have hs_exp : Summable fun m : ℕ => x ^ (p ^ m) / (p : ℂ_[p]) ^ m := by
    refine summable_of_tendsto_zero ?_
    refine squeeze_zero_norm (a := fun m : ℕ => ((p : ℝ)⁻¹) ^ m) (fun m => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hpinv_lt)
    exact le_trans (hterm_le m)
      (pow_le_pow_of_le_one (by positivity) hpinv_lt.le (Nat.lt_pow_self hp.one_lt).le)
  have hlim_lhs :
      Filter.Tendsto
        (fun M : ℕ => ∑' k : ℕ, ((PowerSeries.coeff k (artinHasseTrunc p M) : ℚ) : ℂ_[p]) * x ^ k)
        Filter.atTop (nhds (∑' k : ℕ, (artinHasseCoeff p k : ℂ_[p]) * x ^ k)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend0 : Filter.Tendsto (fun M : ℕ => ((p : ℝ)⁻¹) ^ (p ^ (M + 1))) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hpinv_lt).comp
        (Filter.tendsto_atTop_mono (fun M => (Nat.lt_pow_self hp.one_lt).le)
          (Filter.tendsto_add_atTop_nat 1))
    rw [Metric.tendsto_atTop] at htend0
    obtain ⟨N, hN⟩ := htend0 ε hε
    refine ⟨N, fun M hM => ?_⟩
    rw [dist_eq_norm]
    have hs1 : Summable fun k : ℕ =>
        ((PowerSeries.coeff k (artinHasseTrunc p M) : ℚ) : ℂ_[p]) * x ^ k :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (norm_artinHasseTrunc_coeff_mul_le hx M)
        (summable_geometric_of_lt_one (by positivity) hpinv_lt)).of_norm
    have hs2 : Summable fun k : ℕ => (artinHasseCoeff p k : ℂ_[p]) * x ^ k := by
      refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_geometric_of_lt_one (by positivity) hpinv_lt)).of_norm
      rw [norm_mul, norm_pow]
      calc
        ‖(artinHasseCoeff p k : ℂ_[p])‖ * ‖x‖ ^ k
            ≤ 1 * ((p : ℝ)⁻¹) ^ k := mul_le_mul (norm_artinHasseCoeff_le_one k)
              (pow_le_pow_left₀ (norm_nonneg _) hx_le_pinv k) (by positivity) zero_le_one
        _ = ((p : ℝ)⁻¹) ^ k := one_mul _
    rw [← hs1.tsum_sub hs2]
    have hbd : ‖∑' k : ℕ,
        (((PowerSeries.coeff k (artinHasseTrunc p M) : ℚ) : ℂ_[p]) * x ^ k -
          (artinHasseCoeff p k : ℂ_[p]) * x ^ k)‖ ≤ ((p : ℝ)⁻¹) ^ (p ^ (M + 1)) := by
      refine norm_tsum_le_of_forall_le (by positivity) (hs1.sub hs2) fun k => ?_
      by_cases hk : k < p ^ (M + 1)
      · rw [artinHasseTrunc_coeff_eq hk, sub_self, norm_zero]
        positivity
      · have hge : p ^ (M + 1) ≤ k := by omega
        refine le_trans (norm_sub_le_max_padicComplex _ _) (max_le ?_ ?_)
        · exact le_trans (norm_artinHasseTrunc_coeff_mul_le hx M k)
            (pow_le_pow_of_le_one (by positivity) hpinv_lt.le hge)
        · rw [norm_mul, norm_pow]
          calc
            ‖(artinHasseCoeff p k : ℂ_[p])‖ * ‖x‖ ^ k
                ≤ 1 * ((p : ℝ)⁻¹) ^ k := mul_le_mul (norm_artinHasseCoeff_le_one k)
                  (pow_le_pow_left₀ (norm_nonneg _) hx_le_pinv k) (by positivity) zero_le_one
            _ = ((p : ℝ)⁻¹) ^ k := one_mul _
            _ ≤ ((p : ℝ)⁻¹) ^ (p ^ (M + 1)) :=
                  pow_le_pow_of_le_one (by positivity) hpinv_lt.le hge
    have hlt := hN M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt hbd hlt
  have hlim_rhs :
      Filter.Tendsto
        (fun M : ℕ => padicExp ((Finset.range (M + 1)).sum fun m => x ^ (p ^ m) / (p : ℂ_[p]) ^ m))
        Filter.atTop (nhds (padicExp (∑' m : ℕ, x ^ (p ^ m) / (p : ℂ_[p]) ^ m))) := by
    have hbound_strict : ∀ m : ℕ,
        ‖x ^ (p ^ m) / (p : ℂ_[p]) ^ m‖ ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1)) := by
      intro m
      rw [norm_div, norm_pow, norm_pow, norm_p_padicComplex, inv_pow, div_inv_eq_mul]
      have hxpow : ‖x‖ ^ (p ^ m) ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) := by
        calc ‖x‖ ^ (p ^ m) ≤ ((p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1))) ^ (p ^ m) :=
              pow_le_pow_left₀ (norm_nonneg _) hx _
          _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; push_cast; rfl
      calc
        ‖x‖ ^ (p ^ m) * (p : ℝ) ^ m
            ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ)) * (p : ℝ) ^ (m : ℝ) := by
              rw [Real.rpow_natCast]
              exact mul_le_mul_of_nonneg_right hxpow (by positivity)
        _ = (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ)) :=
              (Real.rpow_add hp_pos _ _).symm
        _ ≤ (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1)) := by
              refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
              have hdiff :
                  -(p : ℝ) / ((p : ℝ) - 1) -
                    (-(p : ℝ) / ((p : ℝ) - 1) * (p ^ m : ℝ) + (m : ℝ)) =
                  (p : ℝ) * (((p ^ m : ℝ) - 1) / ((p : ℝ) - 1)) - (m : ℝ) := by
                field_simp [hsub_pos.ne']
                ring
              have hgeom : (m : ℝ) ≤ ((p ^ m : ℝ) - 1) / ((p : ℝ) - 1) := by
                rw [← geom_sum_eq hp1.ne' m]
                have hle : (Finset.range m).sum (fun _ => (1 : ℝ)) ≤
                    (Finset.range m).sum (fun j => (p : ℝ) ^ j) :=
                  Finset.sum_le_sum fun j _ => one_le_pow₀ hp1.le
                simpa using hle
              nlinarith
    have hlt_disk : (p : ℝ) ^ (-(p : ℝ) / ((p : ℝ) - 1)) < ‖dworkGamma p‖ := by
      rw [norm_dworkGamma]
      refine Real.rpow_lt_rpow_of_exponent_lt hp1 ?_
      exact div_lt_div_of_pos_right (by linarith) hsub_pos
    have htsum_lt : ‖∑' m : ℕ, x ^ (p ^ m) / (p : ℂ_[p]) ^ m‖ < ‖dworkGamma p‖ :=
      lt_of_le_of_lt (norm_tsum_le_of_forall_le (by positivity) hs_exp hbound_strict) hlt_disk
    have hpart_lt : ∀ M : ℕ,
        ‖(Finset.range (M + 1)).sum fun m => x ^ (p ^ m) / (p : ℂ_[p]) ^ m‖ < ‖dworkGamma p‖ :=
      fun M => lt_of_le_of_lt
        (norm_sum_le_of_forall_le _ _ (by positivity) fun m _ => hbound_strict m) hlt_disk
    have htend_s : Filter.Tendsto
        (fun M : ℕ => (Finset.range (M + 1)).sum fun m => x ^ (p ^ m) / (p : ℂ_[p]) ^ m)
        Filter.atTop (nhds (∑' m : ℕ, x ^ (p ^ m) / (p : ℂ_[p]) ^ m)) :=
      hs_exp.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    rw [Metric.tendsto_atTop] at htend_s ⊢
    intro ε hε
    let C : ℝ := (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))
    have hCpos : 0 < C := Real.rpow_pos_of_pos hp_pos _
    obtain ⟨N, hN⟩ := htend_s (ε / C) (div_pos hε hCpos)
    refine ⟨N, fun M hM => ?_⟩
    rw [dist_eq_norm]
    have hlip := norm_padicExp_sub_padicExp_le (hpart_lt M) htsum_lt
    have hdist : ‖((Finset.range (M + 1)).sum fun m => x ^ (p ^ m) / (p : ℂ_[p]) ^ m) -
        (∑' m : ℕ, x ^ (p ^ m) / (p : ℂ_[p]) ^ m)‖ < ε / C := by
      simpa [dist_eq_norm] using hN M hM
    calc
      ‖padicExp ((Finset.range (M + 1)).sum fun m => x ^ (p ^ m) / (p : ℂ_[p]) ^ m) -
          padicExp (∑' m : ℕ, x ^ (p ^ m) / (p : ℂ_[p]) ^ m)‖
          ≤ ‖((Finset.range (M + 1)).sum fun m => x ^ (p ^ m) / (p : ℂ_[p]) ^ m) -
              (∑' m : ℕ, x ^ (p ^ m) / (p : ℂ_[p]) ^ m)‖ * C := hlip
      _ < (ε / C) * C := mul_lt_mul_of_pos_right hdist hCpos
      _ = ε := div_mul_cancel₀ ε hCpos.ne'
  have heq_fn :
      (fun M : ℕ => ∑' k : ℕ, ((PowerSeries.coeff k (artinHasseTrunc p M) : ℚ) : ℂ_[p]) * x ^ k) =
      (fun M : ℕ => padicExp ((Finset.range (M + 1)).sum fun m => x ^ (p ^ m) / (p : ℂ_[p]) ^ m)) :=
    funext (tsum_artinHasseTrunc_eq_padicExp hx)
  rw [heq_fn] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end DworkGammaProperties

end Dwork

end
